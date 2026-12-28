"""Hermetic exact computation for the palindrome deletion game (Draft 5).

The numbers for 1 <= L <= 2 * K_LOCAL + 1 are recomputed here and those
of the external runs are derived from their archived logs; both are emitted
through `Emitter`, and nothing is read from the manuscript. The terms of
OEIS A362368 quoted in Section 6 are not computed here. The script uses
only the Python standard library and reads only the declared archived
logs of external computations in `inputs/`:

* `census.out`: an independent NumPy census of every word of length
  L <= 25 (counts, profile classes and structural checks);
* `fig_census.out`: the archived odd-length table for L = 7..39 (losing
  counts, bounds, boundary class and one-move near-misses for L = 9 to 29);
* `u4_setsolve_3_43.out`, `u4_setsolve_45.out`: the set-based solver over
  canonical representatives for every odd L = 3..45 and even n = 2..44;
* `lowwt5_63.out`, `lowwt6_63.out`, `runs5_127.out`, `runs6_127.out`,
  `runs7_71.out`, `runs8_51.out`: closed low-weight and few-run subgames;
* `lemma19_mode2.out`: failures of a bounded-lookahead move rule.

It checks, live and exactly:

1. two independent solvers (memoized recursion on strings and a bottom-up
   bytearray DP) word for word on every length 2 <= L <= 2 * K_CROSS + 1;
2. the complete DP census for 1 <= L <= 2 * K_LOCAL + 1, with every
   structural statement of Theorems 1-3 and Proposition 4 that a finite
   census can test, and the odd band of Conjecture 6;
3. the six worked positions, the one-move near-misses, three negative
   mutation controls and the Section 1 Python box (line for line);
4. agreement of all three archived logs with the local census and with
   each other, and Table 1, the boundary shares, the near-miss line, the
   sibling-law failure, the subgames and the lookahead failures.

Run standalone (`python3 compute.py`), it writes `numbers.json` and prints
a deterministic summary ending in `ALL CHECKS PASSED`.
"""

# Standard Library
from functools import lru_cache
from math import comb
import re

# First Party
from ouropen_emit import Emitter
from ouropen_emit import format_tex_int

K_CROSS = 6  # dual-solver cross-check through L = 2 * 6 + 1
K_LEAN = 7  # Lean-pinned exhaustive range L <= 2 * 7 + 1
K_LOCAL = 8  # local census through L = 2 * 8 + 1
CORE = '0010001'
INPUT_DIR = 'inputs/'

# ---------------------------------------------------------------------------
# Section 1 Python box (verbatim, line for line)
# ---------------------------------------------------------------------------


def python_box():
    """Run the Section 1 Python box exactly as printed."""
    def pal(w): return w == w[::-1]
    @lru_cache(None)
    def win(w):
        return (not pal(w)) and any(pal(u) or not win(u)
                   for u in (w[:i] + w[i+1:] for i in range(len(w))))
    def prof(w):
        d = [0]
        for j in range(1, len(w) // 2 + 1):
            d.append(d[-1] + int(w[j-1]) - int(w[-j]))
        return d
    assert not win("0010001") and prof("0010001") == [0, -1, -1, 0]
    assert win("001100011") and prof("001100011") == [0, -1, -2, -1, 0]
    assert not win("0010100100001") and win("0010010000011")
    return True


# ---------------------------------------------------------------------------
# String solver
# ---------------------------------------------------------------------------


def is_pal(w):
    """Return True when w reads the same both ways."""
    return w == w[::-1]


def moves(w):
    """Map each distinct single-letter deletion of w to its 1-based positions."""
    out = {}
    for i in range(len(w)):
        out.setdefault(w[:i] + w[i + 1:], []).append(i + 1)
    return out


@lru_cache(maxsize=None)
def wins(w):
    """Return True when the player to move from w can force a win."""
    return (not is_pal(w)) and any(is_pal(u) or not wins(u) for u in moves(w))


def winning_moves(w):
    """Return the deletions of w that leave a palindrome or a losing word."""
    return {u: p for u, p in moves(w).items() if is_pal(u) or not wins(u)}


def profile(w):
    """Return the mirror-prefix profile d_0, ..., d_k of w (k = |w| // 2)."""
    d = [0]
    for j in range(1, len(w) // 2 + 1):
        d.append(d[-1] + int(w[j - 1]) - int(w[-j]))
    return d


def mismatches(w):
    """Return the number of mismatched mirror pairs of w."""
    return sum(w[i] != w[-1 - i] for i in range(len(w) // 2))


@lru_cache(maxsize=None)
def optimal_depth(w):
    """Return the length of optimal play from w (winner fastest, loser slowest)."""
    if wins(w):
        return 1 + min(0 if is_pal(u) else optimal_depth(u)
                       for u in winning_moves(w))
    return 1 + max(optimal_depth(u) for u in moves(w))


def best_play(w):
    """Return one optimal line of play from w as a list of words."""
    line = [w]
    cur = w
    while not is_pal(cur):
        cand = winning_moves(cur) if wins(cur) else moves(cur)
        target = optimal_depth(cur) - 1
        nxt = min((p[0], u) for u, p in cand.items()
                  if (0 if is_pal(u) else optimal_depth(u)) == target)[1]
        line.append(nxt)
        cur = nxt
    return line


def bits(x, length):
    """Return the binary word of length `length` encoded by integer x."""
    return format(x, 'b').zfill(length)


def v4_orbit(w):
    """Return the orbit of w under reversal and bit complement."""
    comp = w.translate(str.maketrans('01', '10'))
    return {w, w[::-1], comp, comp[::-1]}


# ---------------------------------------------------------------------------
# Bottom-up bytearray DP over integer-encoded words (MSB = letter 1)
# ---------------------------------------------------------------------------


def solve_dp(max_len):
    """Return {L: (pal, lose)} bytearrays for every 1 <= L <= max_len."""
    out = {}
    prev_good = bytearray()
    for L in range(1, max_len + 1):
        n = 1 << L
        rev = [0] * n
        for x in range(1, n):
            rev[x] = (rev[x >> 1] >> 1) | ((x & 1) << (L - 1))
        pal = bytearray(n)
        for x in range(n):
            if rev[x] == x:
                pal[x] = 1
        lose = bytearray(n)
        if L > 1:
            masks = [((1 << b) - 1, b) for b in range(L)]
            for x in range(n):
                if pal[x]:
                    continue
                for low, b in masks:
                    if prev_good[((x >> (b + 1)) << b) | (x & low)]:
                        break
                else:
                    lose[x] = 1
        out[L] = (pal, lose)
        prev_good = bytearray(p | q for p, q in zip(pal, lose))
    return out


def profile_stats(x, L):
    """Return (min d_j, max d_j, d_k, mismatches) of the word x of length L."""
    d = lo = hi = mism = 0
    for j in range(L // 2):
        step = ((x >> (L - 1 - j)) & 1) - ((x >> j) & 1)
        if step:
            mism += 1
            d += step
            lo = min(lo, d)
            hi = max(hi, d)
    return lo, hi, d, mism


def deletions(x, L):
    """Return the integer codes of the L single-letter deletions of x."""
    return [((x >> (b + 1)) << b) | (x & ((1 << b) - 1)) for b in range(L)]


# ---------------------------------------------------------------------------
# Archived logs
# ---------------------------------------------------------------------------


def read_input(name):
    """Return the text of one declared input."""
    with open(INPUT_DIR + name, encoding='utf-8') as fh:
        return fh.read()


def ints(text):
    """Return the comma-free integers in text."""
    return [int(t) for t in re.findall(r'\d+', text)]


def parse_census():
    """Parse census.out into {L: dict} (independent NumPy census, L <= 25)."""
    out = {}
    cur = None
    for line in read_input('census.out').splitlines():
        m = re.match(r'L=(\d+)\s+words (\d+)\s+palindromes (\d+)\s+'
                     r'losing P\(L\) (\d+)\s+winning (\d+)', line)
        if m:
            L, words, pal, lose, win = map(int, m.groups())
            cur = out[L] = {'words': words, 'pal': pal, 'P': lose, 'N': win}
            continue
        if cur is None:
            continue
        s = line.strip()
        if s.startswith('boundary class'):
            cur['bdry'] = int(re.search(r'\(-1,1\): (\d+)', s).group(1))
        elif s.startswith('Q(L) ='):
            cur['Q'] = ints(s)[0]
            cur['rec_ok'] = s.endswith('OK')
        elif s.startswith('most mismatched'):
            cur['mmax'] = ints(s)[0]
        elif re.match(r'claim \([A-Z]{2}\d{2}\)', s):
            cur['oob'] = ints(s)[-1]
        elif s.startswith('half-weight (odd)'):
            cur['hw_odd'] = ints(s)[-1]
        elif s.startswith('half-weight (even)'):
            cur['hw_even'], cur['hw_even_win'] = ints(s)[-2:]
        elif s.startswith('even companion'):
            cur['ec'], cur['ec_win'] = ints(s)[-2:]
        elif s.startswith('strip lemma'):
            cur['strip_diff'] = ints(s)[-1]
        elif s.startswith('shell theorem'):
            cur['shell'], cur['shell_win'] = ints(s)
    return out


def parse_fig_census():
    """Parse fig_census.out into {L: row} for odd L = 7..39."""
    lines = read_input('fig_census.out').splitlines()
    agree = any('all agree' in ln for ln in lines)
    out = {}
    for line in lines:
        parts = line.split()
        if not parts or not parts[0].isdigit():
            continue
        L = int(parts[0])
        out[L] = {
            'P': int(parts[1]), 'pal': int(parts[2]), 'low': int(parts[4]),
            'high': int(parts[5]), 'bdry': int(parts[6]),
            'share': parts[7], 'nm': int(parts[8]) if len(parts) > 8 else None,
        }
    return out, agree


def parse_setsolve():
    """Parse both set-solver logs into odd and even records."""
    odd, even = {}, {}
    for name in ('u4_setsolve_3_43.out', 'u4_setsolve_45.out'):
        cur = None
        exit_ok = False
        for line in read_input(name).splitlines():
            s = line.strip()
            m = re.match(r'L=(\d+) odd: P=(\d+) \(canonical (\d+), '
                         r'found with repeats (\d+)\) boundary\(-1,1\)=(\d+)',
                         s)
            if m:
                L, P, canon, rep, bdry = map(int, m.groups())
                cur = odd[L] = {'P': P, 'canon': canon, 'rep': rep,
                                'bdry': bdry}
                continue
            m = re.match(r'n=(\d+) even: N=(\d+) \(canonical (\d+)\)', s)
            if m:
                n, N, canon = map(int, m.groups())
                even[n] = {'N': N, 'canon': canon}
                continue
            if s.startswith('S2B violations'):
                n_last = max(even)
                even[n_last]['s2b'], even[n_last]['s4'] = [
                    int(t) for t in re.findall(r'\):\s*(\d+)', s)]
            elif cur is not None and s.startswith('P profile'):
                cur['classes'] = {
                    (int(a), int(b)): int(c) for a, b, c in
                    re.findall(r'\((-?\d+),(-?\d+)\):(\d+)', s)}
            elif cur is not None and s.startswith('mismatched pairs'):
                cur['mism'] = {
                    int(a): int(c) for a, c in
                    re.findall(r'(\d+):(\d+)', s.split(':', 1)[1])}
            elif cur is not None and s.startswith('S1 violations'):
                cur['s1'], cur['s2a'], cur['s3'] = [
                    int(t) for t in re.findall(r':\s*(\d+)', s)]
            elif s == 'exit=0':
                exit_ok = True
            elif s.startswith('TOTAL S1 violations'):
                tot = ints(s)
                if tot[-1] or tot[-2]:
                    raise AssertionError(f'{name}: {s}')
        if not exit_ok:
            raise AssertionError(f'{name}: missing exit=0')
    return odd, even


def parse_subgame(name, key):
    """Return (cap, last odd L, total P words, violators) for a subgame log."""
    cap = None
    last = 0
    viol = 0
    total = 0
    for line in read_input(name).splitlines():
        m = re.match(r'L=(\d+) ' + key + r'<=(\d+) .*P=(\d+) (.*)$', line)
        if not m:
            continue
        L, c, P = int(m.group(1)), int(m.group(2)), int(m.group(3))
        tail = m.group(4)
        cap = c if cap is None else cap
        if c != cap:
            raise AssertionError(f'{name}: mixed caps')
        bad = re.findall(r'(?:viol|[A-Z]{2}\d{2}_violators)=(\d+)', tail)
        dk = re.findall(r'dk!=0=(\d+)', tail)
        viol += sum(map(int, bad)) + sum(map(int, dk))
        total += P
        last = max(last, L)
    return cap, last, total, viol


# ---------------------------------------------------------------------------
# Formatting helpers
# ---------------------------------------------------------------------------


def sci_tex(n, digits=2, round_up=False):
    """Return the positive integer n as `a.bc \\times 10^{e}` (ceiling when round_up=True)."""
    exp = len(str(n)) - 1
    if round_up:
        scale = 10**digits
        step = 10**exp
        mant_int = (n * scale + step - 1) // step
        if mant_int >= 10 * scale:
            exp += 1
            step = 10**exp
            mant_int = (n * scale + step - 1) // step
        mant = mant_int / scale
    else:
        mant = round(n / 10**exp, digits)
    return f'{mant:.{digits}f} \\times 10^{{{exp}}}'


def num_tex(n, sci_from, round_up=False):
    """Return n grouped, or in scientific form once it reaches sci_from."""
    return (
        f'${sci_tex(n, round_up=round_up)}$'
        if n >= sci_from else f'${format_tex_int(n)}$'
    )


def pct(num, den):
    """Return 100 * num / den rounded to one decimal, as a string."""
    return f'{100 * num / den:.1f}'


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------


def run_worked_positions(e, log):
    """Check the six worked positions and the smallest lengths."""
    for L in range(2, 2 * 3 + 2):
        losers = [bits(x, L) for x in range(1 << L)
                  if not is_pal(bits(x, L)) and not wins(bits(x, L))]
        if L == 4:
            e.check('length4_losing_set', set(losers) == {'0011', '1100'})
        if L == 2 * 3 + 1:
            e.check('length7_losing_set', set(losers) == v4_orbit(CORE))
            e.emit('p7', len(losers), note='Number of losing words of length 7')
        if L in (2, 3, 5):
            e.check(f'no_losing_words_L{L}', not losers)

    # 0010001: four distinct moves, each answered by a palindrome.
    w = CORE
    e.check('core_losing', not is_pal(w) and not wins(w))
    e.check('core_profile', profile(w) == [0, -1, -1, 0])
    e.check('core_mismatches', mismatches(w) == 2)
    mv = moves(w)
    replies = {u: [q for v, q in moves(u).items() if is_pal(v)] for u in mv}
    e.check('core_replies', all(replies.values())
            and not any(is_pal(u) for u in mv))
    e.emit('core_moves', len(mv), note='Distinct first moves from 0010001')
    log.append(f'0010001: moves {sorted(mv.items(), key=lambda t: t[1])}')

    # 0000011: no immediate palindrome; deleting 1..5 leaves losing 000011.
    w = '0000011'
    wm = winning_moves(w)
    e.check('w0000011', wins(w) and profile(w) == [0, -1, -2, -2]
            and not any(is_pal(u) for u in moves(w))
            and list(wm) == ['000011'] and wm['000011'] == [1, 2, 3, 4, 5]
            and not wins('000011'))
    e.check('w000011_replies',
            moves('000011') == {'00011': [1, 2, 3, 4], '00001': [5, 6]}
            and not wins('0011') and is_pal('0000')
            and '0011' in moves('00011') and '0000' in moves('00001'))

    # 001100011: unique winning move to 00110011 (positions 5..7).
    w = '001100011'
    wm = winning_moves(w)
    e.check('w001100011', wins(w) and profile(w) == [0, -1, -2, -1, 0]
            and list(wm) == ['00110011'] and wm['00110011'] == [5, 6, 7])
    def balanced_out(n):
        return {bits(x, n) for x in range(1 << n)
                if profile(bits(x, n))[-1] == 0
                and max(map(abs, profile(bits(x, n)))) >= 2}

    e.check('l9_orbit', balanced_out(9) == v4_orbit(w)
            and not any(balanced_out(n) for n in (3, 5, 7)))

    # Length-13 pair.
    w = '0010100100001'
    e.check('w0010100100001', not wins(w) and not is_pal(w)
            and profile(w) == [0, -1, -1, 0, 0, 1, 0] and mismatches(w) == 4)
    w = '0010010000011'
    wm = winning_moves(w)
    e.check('w0010010000011', wins(w)
            and profile(w) == [0, -1, -2, -1, -1, -1, 0]
            and list(wm) == ['001010000011']
            and wm['001010000011'] == [4, 5])

    # Length-15 word and optimal play.
    w = '000100100000101'
    wm = winning_moves(w)
    e.check('w000100100000101', wins(w)
            and profile(w) == [0, -1, -1, -2, -1, -1, -1, 0]
            and list(wm) == ['00010100000101']
            and wm['00010100000101'] == [5, 6])
    line = best_play(w)
    e.check('opt_line', line[1] == '00010100000101' and line[-1] == '00')
    e.emit('opt_moves', len(line) - 1,
           note='Moves in optimal play from 000100100000101')
    log.append(f'000100100000101: optimal play {len(line) - 1} moves, '
               f'ends {line[-1]}')


def run_census(e, log):
    """Run the DP census, cross-check it, and test the structural results."""
    lmax = 2 * K_LOCAL + 1
    dp = solve_dp(lmax)

    # Dual-solver cross-check.
    cross = 0
    for L in range(2, 2 * K_CROSS + 2):
        pal, lose = dp[L]
        for x in range(1 << L):
            w = bits(x, L)
            ok = bool(pal[x]) == is_pal(w) and (
                pal[x] or bool(lose[x]) == (not wins(w)))
            if not ok:
                raise AssertionError(f'solver disagreement at {w}')
            cross += 1
    e.check('dual_solver_words', cross == sum(1 << L for L in
                                              range(2, 2 * K_CROSS + 2)))
    e.emit('cross_words', cross, note='Words cross-checked by both solvers')
    e.emit('cross_lmax', max(L for L in dp if L <= 2 * K_CROSS + 1),
           note='Largest length of the dual-solver cross-check')
    e.emit('lmax_local', max(dp), note='Largest length of the local census')
    e.emit('words_local', sum(len(dp[L][0]) for L in dp),
           note='Words solved by the local census')
    e.emit('odd_words_lean', sum(len(dp[L][0]) for L in dp
                                 if L % 2 and L <= 2 * K_LEAN + 1),
           note='Odd words of length at most 15')
    e.emit('words_lean', sum(len(dp[L][0]) for L in dp
                             if L <= 2 * K_LEAN + 1),
           note='Words of lengths 1 to 15', auxiliary=True)

    stats = {}
    for L in dp:
        pal, lose = dp[L]
        n = 1 << L
        k = L // 2
        P = sum(lose)
        npal = sum(pal)
        N = n - P - npal
        rec = {'P': P, 'N': N, 'pal': npal, 'Q': 0, 'bdry': 0, 'mmax': 0,
               'oob': 0, 'dk': 0, 'odd_m': 0, 'hw_even': 0, 'hw_even_win': 0,
               'ec': 0, 'ec_win': 0, 'one_sided_fail': 0}
        for x in range(n):
            if lose[x]:
                lo, hi, dk, mism = profile_stats(x, L)
                rec['Q'] += ((x >> (L - 1)) & 1) != (x & 1)
                rec['bdry'] += lo == -1 and hi == 1
                rec['mmax'] = max(rec['mmax'], mism)
                rec['oob'] += lo <= -2 or hi >= 2
                rec['dk'] += dk != 0
                rec['odd_m'] += mism % 2
            if L % 2 == 0 and not pal[x]:
                lo, hi, dk, _ = profile_stats(x, L)
                if abs(dk) >= 2:
                    rec['hw_even'] += 1
                    rec['hw_even_win'] += not lose[x]
                if lo <= -3 or hi >= 3 or (lo <= -2 and hi >= 2):
                    rec['ec'] += 1
                    rec['ec_win'] += not lose[x]
        # Theorem 2: a v a has the status of v, for every v. At L = 2 the
        # inner word is empty: a palindrome, neither winning nor losing.
        if L >= 2:
            pal2, lose2 = dp[L - 2] if L > 2 else ([1], [0])
            for v in range(1 << (L - 2)):
                for a in (0, 1):
                    x = (a << (L - 1)) | (v << 1) | a
                    if pal[x] != pal2[v] or lose[x] != lose2[v]:
                        raise AssertionError(f'strip fails at L={L}')
        if L % 2:
            e.check(f'band_L{L}', rec['oob'] == 0)
            e.check(f'half_weight_odd_L{L}', rec['dk'] == 0)
            e.check(f'mismatch_parity_L{L}', rec['odd_m'] == 0)
            e.check(f'upper_bound_L{L}',
                    P + (1 << (k + 1)) <= 2 * comb(2 * k, k))
            e.check(f'share_bound_L{L}',
                    P * P * (2 * k + 1) <= 1 << (2 * L))
        else:
            e.check(f'half_weight_even_L{L}', rec['hw_even_win'] == 0)
            e.check(f'even_companion_L{L}', rec['ec_win'] == 0)
            e.check(f'even_upper_L{L}', N <= 3 * comb(2 * k, k))
            e.check(f'even_share_L{L}', N * N * (2 * k + 1) <= 9 << (2 * L))
        if L >= 3:
            e.check(f'recurrence_L{L}', P == 2 * stats[L - 2]['P'] + rec['Q'])
        stats[L] = rec

    # Theorem 3: shells X c X^R around the four cores are losing.
    cores = sorted(v4_orbit(CORE))
    for L in range(2 * 3 + 1, lmax + 1, 2):
        k = L // 2
        lose = dp[L][1]
        shelled = set()
        for xb in range(1 << (k - 3)):
            X = bits(xb, k - 3) if k > 3 else ''
            for c in cores:
                shelled.add(int(X + c + X[::-1], 2))
        e.check(f'shell_L{L}', all(lose[x] for x in shelled)
                and len(shelled) == 1 << (k - 1) <= stats[L]['P'])

    # Telescoping identity of Theorem 2(1).
    for k in range(K_LOCAL + 1):
        tele = sum((1 << (k - j)) * stats[2 * j + 1]['Q'] for j in range(k + 1))
        e.check(f'telescope_k{k}', tele == stats[2 * k + 1]['P'])

    # Even losing words outnumber even winning words from L = 8.
    first = min(L for L in dp if L % 2 == 0 and stats[L]['P'] > stats[L]['N'])
    e.check('even_majority', all(stats[L]['P'] > stats[L]['N'] for L in dp
                                 if L % 2 == 0 and L >= first))
    e.emit('even_major_lo', first, note='First even L with P(L) > N(L)')
    e.emit('even_major_hi', max(L for L in dp if L % 2 == 0),
           note='Largest even L of the local census')
    e.emit('p_even_first', stats[first]['P'], note='P(8)')
    e.emit('n_even_first', stats[first]['N'], note='N(8)')

    log.append(f'dual-solver words: {cross}; census words: '
               f'{sum(len(dp[L][0]) for L in dp)}')
    for L in dp:
        r = stats[L]
        log.append(f'L={L:2d} P={r["P"]:6d} N={r["N"]:6d} Q={r["Q"]:5d} '
                   f'bdry={r["bdry"]:4d} mmax={r["mmax"]} '
                   f'hw_even={r["hw_even"]} ec={r["ec"]}')
    return dp, stats


def run_near_misses(e, dp, log):
    """Count balanced out-of-band words with one winning move (L = 9..17)."""
    out = {}
    for L in range(9, 2 * K_LOCAL + 2, 2):
        pal, lose = dp[L]
        pal1, lose1 = dp[L - 1]
        balanced = 0
        one = []
        for x in range(1 << L):
            if pal[x]:
                continue
            lo, hi, dk, _ = profile_stats(x, L)
            if dk or (lo > -2 and hi < 2):
                continue
            balanced += 1
            if lose[x]:
                raise AssertionError(f'out-of-band losing word at L={L}')
            targets = {u for u in deletions(x, L) if pal1[u] or lose1[u]}
            if len(targets) == 1:
                one.append(bits(x, L))
        e.check(f'near_miss_weight4_L{L}',
                all(4 in (w.count('1'), w.count('0')) for w in one))
        out[L] = (balanced, len(one))
    log.append(f'near-misses (balanced, one-move): {out}')
    return out


def run_controls(e, dp, stats):
    """Run the three negative-mutation controls."""
    @lru_cache(maxsize=None)
    def end_wins(w):
        return any(is_pal(u) or not end_wins(u) for u in (w[1:], w[:-1]))

    n_core = len(CORE)
    bad = [bits(x, n_core) for x in range(1 << n_core)
           if not is_pal(bits(x, n_core)) and not end_wins(bits(x, n_core))
           and max(map(abs, profile(bits(x, n_core)))) >= 2]
    e.check('control_endpoint', bad and profile(bad[0]) == [0, -1, -1, -2]
            and profile(bad[0])[-1] != 0)
    e.emit('ctrl_end_count', len(bad),
           note='Out-of-band losing words of length 7 under endpoint moves')
    e.emit('ctrl_end_first', bad[0], note='First such word')

    e.check('control_tight_cores',
            all(max(map(abs, profile(c))) == 1 for c in v4_orbit(CORE)))
    n_mid = 2 * 6 + 1
    lose = dp[n_mid][1]
    two_sided = sum(1 for x in range(1 << n_mid) if lose[x]
                    and profile_stats(x, n_mid)[0] == -1
                    and profile_stats(x, n_mid)[1] == 1)
    e.check('control_one_sided', two_sided == stats[n_mid]['bdry'] > 0)
    e.emit('ctrl_two_sided', two_sided,
           note='Losing words of length 13 touching both -1 and +1')
    e.check('control_parity', not wins('0011') and not wins('1100')
            and profile('0011') == [0, -1, -2] and profile('1100') == [0, 1, 2])


def run_external(e, dp, stats, near, log):
    """Cross-check the archived logs and emit Table 1 and the prose values."""
    census = parse_census()
    fig, agree = parse_fig_census()
    odd, even = parse_setsolve()
    lmax = 2 * K_LOCAL + 1

    # Overlap with the local census.
    for L in dp:
        c = census[L]
        r = stats[L]
        e.check(f'census_overlap_L{L}', (c['P'], c['N'], c['pal'])
                == (r['P'], r['N'], r['pal']))
        if L % 2 and L >= 3:
            e.check(f'census_odd_L{L}', (c['Q'], c['bdry'], c['oob'])
                    == (r['Q'], r['bdry'], 0) and c['rec_ok'])
        if L % 2 == 0 and L >= 4:
            e.check(f'census_even_L{L}', (c['hw_even'], c['ec'])
                    == (r['hw_even'], r['ec'])
                    and c['hw_even_win'] == c['ec_win'] == 0)
    for L, c in census.items():
        e.check(f'census_clean_L{L}', c.get('oob', 0) == c.get('hw_odd', 0)
                == c.get('hw_even_win', 0) == c.get('ec_win', 0)
                == c.get('strip_diff', 0) == c.get('shell_win', 0) == 0)
    e.check('fig_census_agrees', agree)
    e.emit('fig_lmax', max(fig), note='Largest L of the archived C table')
    e.check('census_even18_majority', census[18]['P'] > census[18]['N'])
    e.check('census_even20_22_majority',
            all(census[L]['P'] > census[L]['N'] for L in (20, 22)))
    e.check('even_threshold_k12', 6 * comb(24, 12) < 4 ** 12 - 2 ** 12)
    e.emit('p_even18', census[18]['P'], note='Archived even census P(18)')
    e.emit('n_even18', census[18]['N'], note='Archived even census N(18)')

    odd_ls = sorted(L for L in odd if L >= 2 * 3 + 1)
    for L in odd_ls:
        o = odd[L]
        k = L // 2
        e.check(f'setsolve_clean_L{L}', o['s1'] == o['s2a'] == o['s3'] == 0
                and o['P'] == 4 * o['canon'] == 4 * o['rep']
                and o['classes'].get((-1, 1), 0) == o['bdry']
                and sum(o['classes'].values()) == o['P']
                and sum(o['mism'].values()) == o['P']
                and set(o['classes']) <= {(-1, 0), (0, 1), (-1, 1)})
        if L in census:
            e.check(f'setsolve_vs_census_L{L}',
                    (o['P'], o['bdry']) == (census[L]['P'], census[L]['bdry']))
        if L in fig:
            f = fig[L]
            e.check(f'setsolve_vs_fig_L{L}', (o['P'], o['bdry'])
                    == (f['P'], f['bdry'])
                    and f['low'] == 1 << (k - 1)
                    and f['high'] == 2 * comb(2 * k, k)
                    and f['pal'] == 1 << (k + 1))
        if L <= lmax:
            e.check(f'setsolve_vs_local_L{L}', (o['P'], o['bdry'])
                    == (stats[L]['P'], stats[L]['bdry'])
                    and max(o['mism']) == stats[L]['mmax'])
        e.check(f'bracket_L{L}', 1 << (k - 1) <= o['P']
                <= 2 * comb(2 * k, k) - (1 << (k + 1))
                and o['P'] * o['P'] * L <= 1 << (2 * L))
    for n, ev in even.items():
        k = n // 2
        e.check(f'setsolve_even_n{n}', ev['s2b'] == ev['s4'] == 0
                and ev['N'] <= 3 * comb(2 * k, k))
        if n in stats:
            e.check(f'setsolve_even_vs_local_n{n}', ev['N'] == stats[n]['N'])
    e.emit('even_ext_max', max(even), note='Largest even length in set solver')
    e.check('setsolve_odd_complete',
            odd_ls == list(range(2 * 3 + 1, max(odd_ls) + 1, 2)))

    P = {L: odd[L]['P'] for L in odd_ls}
    lext = max(P)
    Q = {}
    for L in odd_ls:
        Q[L] = P[L] - 2 * P.get(L - 2, odd.get(L - 2, {'P': 0})['P'])
        if L in census:
            e.check(f'q_vs_census_L{L}', Q[L] == census[L]['Q'])
    e.emit('lmax_ext', lext, note='Largest odd length of the external census')
    e.emit('cum_p_ext', sum(P.values()),
           note='Losing words over all odd L = 7 to 45')
    e.emit('ratio_ext', f'{P[lext] / (1 << (lext // 2 + 1)):.2f}',
           note='P(45) / 2^23')
    e.emit('ratio_ext_exp', lext // 2 + 1, note='Exponent 23 = k + 1 at L = 45')

    # Near-misses.
    nm = {L: f['nm'] for L, f in fig.items() if f['nm'] is not None}
    for L, (_, cnt) in near.items():
        e.check(f'near_miss_local_vs_fig_L{L}', nm[L] == cnt)
    nm_ls = sorted(nm)
    # Line through the last two logged points, then its longest suffix.
    slope_l = (nm[nm_ls[-1]] - nm[nm_ls[-2]]) // (nm_ls[-1] - nm_ls[-2])
    icpt_l = slope_l * nm_ls[-1] - nm[nm_ls[-1]]
    on_line = [nm[L] == slope_l * L - icpt_l for L in nm_ls]
    start = len(on_line) - on_line[::-1].index(False)
    fit = nm_ls[start:]
    e.check('near_miss_fit', len(fit) >= 3 and all(on_line[start:])
            and not on_line[start - 1])
    e.emit('nm_lo', nm_ls[0], note='First near-miss length')
    e.emit('nm_hi', nm_ls[-1], note='Last near-miss length in the log')
    e.emit('nm_fit_lo', fit[0], note='First length on the near-miss line')
    e.emit('nm_fit_lo_k', fit[0] // 2, note='k at the first fitted length')
    e.emit('nm_fit_hi_k', nm_ls[-1] // 2, note='k at the last logged length')
    e.emit('nm_slope_l', slope_l, note='Slope of the near-miss line in L')
    e.emit('nm_icpt_l', icpt_l, note='Intercept of the near-miss line in L')
    e.emit('nm_slope_k', 2 * slope_l, note='Slope of the near-miss line in k')
    e.emit('nm_icpt_k', icpt_l - slope_l,
           note='Intercept of the near-miss line in k')
    e.emit('nm_list', ', '.join(str(nm[L]) for L in nm_ls),
           tex=', '.join(f'${nm[L]}$' for L in nm_ls),
           note='One-move near-miss counts for L = 9 to 29')
    e.emit('nm_local_hi', max(near), note='Largest locally replayed near-miss L')

    # Boundary class.
    share = {L: odd[L]['bdry'] / P[L] for L in odd_ls}
    first_b = min(L for L in odd_ls if odd[L]['bdry'])
    e.check('boundary_monotone', all(share[a] < share[b] for a, b in
                                     zip(odd_ls, odd_ls[1:]) if a >= first_b))
    e.emit('bdry_first_L', first_b, note='First odd L with a boundary word')
    e.emit('bdry_first', odd[first_b]['bdry'], note='Boundary words at L = 13')
    e.emit('p_bdry_first', P[first_b], note='P(13)')
    e.emit('share_first', pct(odd[first_b]['bdry'], P[first_b]),
           note='Boundary share at L = 13 (percent)')
    e.emit('share_local', pct(stats[lmax]['bdry'], stats[lmax]['P']),
           note='Boundary share at L = 17 (percent)')
    e.emit('bdry_local', stats[lmax]['bdry'], note='Boundary words at L = 17')
    e.emit('p_local', stats[lmax]['P'], note='P(17)')
    e.emit('share_ext', pct(odd[lext]['bdry'], P[lext]),
           note='Boundary share at L = 45 (percent)')
    e.emit('bdry_ext', odd[lext]['bdry'], note='Boundary words at L = 45')
    e.emit('p_ext', P[lext], note='P(45)')

    # Sibling law 2 * floor((L + 1) / 6) for the maximum mismatch count.
    mmax = {L: max(odd[L]['mism']) for L in odd_ls}
    pred = {L: 2 * ((L + 1) // 6) for L in odd_ls}
    hold = [L for L in odd_ls if mmax[L] == pred[L]]
    first_fail = min(L for L in odd_ls if mmax[L] != pred[L])
    e.check('sibling_prefix', hold[:hold.index(first_fail - 2) + 1]
            == list(range(2 * 3 + 1, first_fail, 2)))
    e.check('sibling_fail', mmax[first_fail] < pred[first_fail]
            and pred[first_fail] not in odd[first_fail]['mism']
            and all(m < pred[first_fail] for m in odd[first_fail]['mism']))
    back = [L for L in odd_ls if L > first_fail and mmax[L] == pred[L]]
    again = [L for L in odd_ls if L > back[-1] and mmax[L] != pred[L]]
    e.check('sibling_again', again == [L for L in odd_ls if L > back[-1]]
            and all(mmax[L] < pred[L] for L in again))
    e.emit('sib_hold_hi', first_fail - 2, note='Last L of the initial run')
    e.emit('sib_fail', first_fail, note='First failure of the sibling law')
    e.emit('sib_pred', pred[first_fail], note='Predicted maximum at L = 35')
    e.emit('sib_obs', mmax[first_fail], note='Observed maximum at L = 35')
    e.emit('sib_back_lo', back[0], note='First L where it holds again')
    e.emit('sib_back_hi', back[-1], note='Last L where it holds again')
    e.emit('sib_back_lo_n', odd[back[0]]['mism'][pred[back[0]]],
           note='Words reaching the predicted maximum at L = 37')
    e.emit('sib_back_hi_n', odd[back[-1]]['mism'][pred[back[-1]]],
           note='Words reaching the predicted maximum at L = 39')
    e.emit('sib_again_lo', again[0], note='First L of the second failure')
    e.emit('sib_again_pred', pred[again[0]], note='Predicted maximum at 41')
    e.emit('sib_again_obs', mmax[again[0]], note='Observed maximum at 41')
    e.check('sibling_again_flat', all(mmax[L] == mmax[again[0]]
                                      and pred[L] == pred[again[0]]
                                      for L in again))

    # Table 1.
    sci_from = 10**9
    rows = []
    for L in odd_ls:
        k = L // 2
        rec_mark = r'$^{\dagger}$' if L > max(census) else ''
        cells = [
            f'${L}$', num_tex(P[L], sci_from),
            num_tex(Q[L], sci_from) + rec_mark,
            num_tex(1 << (k - 1), sci_from),
            num_tex(2 * comb(2 * k, k), sci_from, round_up=True),
            num_tex(odd[L]['bdry'], sci_from),
            f'${pct(odd[L]["bdry"], P[L])}$',
            f'${nm[L]}$' if L in nm else '---',
            f'${mmax[L]}$',
        ]
        rows.append(' & '.join(cells) + r' \\')
        if L in (2 * K_LEAN + 1, lmax):
            rows.append(r'\midrule')
    e.emit_table('census_table', '\n'.join(rows))
    e.emit('q_census_hi', max(census), note='Largest L of the NumPy census')
    e.emit('tab_lo', odd_ls[0], note='First row of Table 1', auxiliary=True)

    # Closed subgames.
    sub = {}
    for name, key in (('lowwt5_63.out', 'weight'), ('lowwt6_63.out', 'weight'),
                      ('runs5_127.out', 'R'), ('runs6_127.out', 'R'),
                      ('runs7_71.out', 'R'), ('runs8_51.out', 'R')):
        cap, last, total, viol = parse_subgame(name, key)
        e.check(f'subgame_{name}', viol == 0 and total > 0)
        sub[(key, cap)] = last
    wt = sorted(c for k_, c in sub if k_ == 'weight')
    rn = sorted(c for k_, c in sub if k_ == 'R')
    for i, c in enumerate(wt):
        e.emit(f'sub_wt{i}', c, note='Weight cap of a low-weight subgame')
        e.emit(f'sub_wt{i}_L', sub[('weight', c)],
               note='Largest odd L of that subgame')
    for i, c in enumerate(rn):
        # A run family that stops inside the full census adds nothing new.
        inside = sub[('R', c)] <= lext
        e.emit(f'sub_run{i}', c, note='Run cap of a few-run subgame',
               auxiliary=inside)
        e.emit(f'sub_run{i}_L', sub[('R', c)],
               note='Largest odd L of that subgame', auxiliary=inside)

    # Bounded-lookahead rule.
    fails = {}
    for line in read_input('lemma19_mode2.out').splitlines():
        m = re.match(r'L=(\d+) .*lemma_fails=(\d+)', line)
        if m and int(m.group(2)):
            fails[int(m.group(1))] = int(m.group(2))
    fl = sorted(fails)
    e.check('lookahead_growth', all(fails[a] < fails[b]
                                    for a, b in zip(fl, fl[1:])))
    e.emit('la_first', fl[0], note='First L where the lookahead rule fails')
    e.emit('la_last', fl[-1], note='Last L of the lookahead log')
    e.emit('la_list', ', '.join(str(fails[L]) for L in fl),
           tex=', '.join(f'${format_tex_int(fails[L])}$' for L in fl),
           note='Lookahead failures at L = 11 to 19')

    log.append(f'external odd L {odd_ls[0]} to {lext}: cum P = '
               f'{sum(P.values())}; share({lext}) = {share[lext]:.4f}')
    log.append(f'sibling law: holds to {first_fail - 2}, fails at '
               f'{first_fail} ({mmax[first_fail]} < {pred[first_fail]}), '
               f'holds at {back}, fails at {again}')
    log.append(f'subgames: {sub}; lookahead failures: {fails}')


def main():
    e = Emitter()
    log = []
    e.check('python_box', python_box())
    run_worked_positions(e, log)
    dp, stats = run_census(e, log)
    near = run_near_misses(e, dp, log)
    run_controls(e, dp, stats)
    run_external(e, dp, stats, near, log)
    e.save()
    print('\n'.join(log))
    print(f'{len(e.checks)} checks, {len(e.values)} values')
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
