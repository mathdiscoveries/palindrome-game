/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PalindromeGame.PaperDraft2

/-!
# Complete Unified Pure-Kernel Axiom Verification Audit for `PalindromeGame`

Prints the Lean 4 kernel axioms used by the 183 explicitly queried public theorems and lemmas
across all seven modules of `PalindromeGame` (`Defs`, `HalfWeight`, `StripAndShell`,
`EvenCompanion`, `BitmaskEngine`, `ExamplesAndCensus`, and `PaperDraft2`; excluding
compiler-generated auxiliary theorems such as `*.eq_1` and unqueried definitions).

A clean audit must show ONLY Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) — NEVER `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.
-/

-- Module 1: Core definitions, profile, symmetries, subgames, and conjecture (Defs.lean, 58 decls)
#print axioms PalindromeGame.isWinningBool_eq_true_iff
#print axioms PalindromeGame.DeletesTo.length
#print axioms PalindromeGame.DeletesTo.length_lt
#print axioms PalindromeGame.deletesTo_iff_exists_split
#print axioms PalindromeGame.not_isWinning_of_isPalindrome
#print axioms PalindromeGame.not_isLosing_of_isPalindrome
#print axioms PalindromeGame.isPalindrome_or_isWinning_or_isLosing
#print axioms PalindromeGame.isWinning_iff
#print axioms PalindromeGame.isWinning_of_move
#print axioms PalindromeGame.isLosing_iff
#print axioms PalindromeGame.IsLosing.move_winning
#print axioms PalindromeGame.isPalindrome_nil
#print axioms PalindromeGame.isPalindrome_singleton
#print axioms PalindromeGame.isPalindrome_replicate
#print axioms PalindromeGame.isPalindrome_cons_append_singleton
#print axioms PalindromeGame.countOnes_nil
#print axioms PalindromeGame.countOnes_singleton
#print axioms PalindromeGame.countOnes_cons
#print axioms PalindromeGame.countOnes_append
#print axioms PalindromeGame.countOnes_reverse
#print axioms PalindromeGame.countOnes_add_countZeros
#print axioms PalindromeGame.countOnes_le_length
#print axioms PalindromeGame.countOnes_eq_length_iff
#print axioms PalindromeGame.countOnes_eq_zero_iff
#print axioms PalindromeGame.profileDiff_zero
#print axioms PalindromeGame.profileDiff_succ
#print axioms PalindromeGame.profileDiff_eq_sum
#print axioms PalindromeGame.abs_profileDiff_step
#print axioms PalindromeGame.profileDiff_of_isPalindrome
#print axioms PalindromeGame.not_isPalindrome_of_profileDiff_ne_zero
#print axioms PalindromeGame.isPalindrome_iff_mirrorMismatches_eq_zero
#print axioms PalindromeGame.profileDiff_half_modEq_mirrorMismatches
#print axioms PalindromeGame.complement_length
#print axioms PalindromeGame.complement_nil
#print axioms PalindromeGame.complement_cons
#print axioms PalindromeGame.complement_append
#print axioms PalindromeGame.complement_reverse
#print axioms PalindromeGame.complement_complement
#print axioms PalindromeGame.countOnes_complement
#print axioms PalindromeGame.isPalindrome_reverse
#print axioms PalindromeGame.isPalindrome_complement
#print axioms PalindromeGame.DeletesTo.reverse
#print axioms PalindromeGame.DeletesTo.complement
#print axioms PalindromeGame.isWinning_reverse_aux
#print axioms PalindromeGame.isWinning_reverse
#print axioms PalindromeGame.isLosing_reverse
#print axioms PalindromeGame.isWinning_complement_aux
#print axioms PalindromeGame.isWinning_complement
#print axioms PalindromeGame.isLosing_complement
#print axioms PalindromeGame.profileDiff_reverse
#print axioms PalindromeGame.profileDiff_complement
#print axioms PalindromeGame.mirrorMismatches_reverse
#print axioms PalindromeGame.mirrorMismatches_complement
#print axioms PalindromeGame.DeletesTo.countOnes_le
#print axioms PalindromeGame.DeletesTo.countZeros_le
#print axioms PalindromeGame.DeletesTo.runCount_le
#print axioms PalindromeGame.IsLosing.tail_deletes_to_pal_or_losing
#print axioms PalindromeGame.palindromeProfileConjectureAt_iff_winning

-- Module 2: Half-weight theorem and corollaries (HalfWeight.lean, 24 decls)
#print axioms PalindromeGame.eraseIdx_reverse
#print axioms PalindromeGame.countOnes_eraseIdx
#print axioms PalindromeGame.profileDiff_append_eq
#print axioms PalindromeGame.profileDiff_mid_eq
#print axioms PalindromeGame.abs_profileDiff_eraseIdx_even_sub_le_one
#print axioms PalindromeGame.halfWeight_odd_winning
#print axioms PalindromeGame.halfWeight_odd_losing
#print axioms PalindromeGame.halfWeight_even_losing
#print axioms PalindromeGame.halfWeight_even_winning
#print axioms PalindromeGame.losing_odd_even_mismatches
#print axioms PalindromeGame.halfShiftSet_bijective
#print axioms PalindromeGame.halfShiftSet_card_eq
#print axioms PalindromeGame.card_even_with_profileDiff
#print axioms PalindromeGame.card_balanced_odd
#print axioms PalindromeGame.card_palindromes_odd
#print axioms PalindromeGame.losingCount_odd_add_pal_le
#print axioms PalindromeGame.losingCount_odd_le_two_choose
#print axioms PalindromeGame.winningCount_even_le_three_choose
#print axioms PalindromeGame.centralBinom_sq_le
#print axioms PalindromeGame.centralBinom_div_pow_le
#print axioms PalindromeGame.losingShare_odd_le
#print axioms PalindromeGame.winningShare_even_le
#print axioms PalindromeGame.losingShare_odd_tendsto_zero
#print axioms PalindromeGame.winningShare_even_tendsto_zero

-- Module 3: Strip lemma, exact recurrence, conjecture reduction, and shell invariance (StripAndShell.lean, 15 decls)
#print axioms PalindromeGame.profileDiff_wrap
#print axioms PalindromeGame.isPalindrome_wrap
#print axioms PalindromeGame.isWinning_wrap
#print axioms PalindromeGame.isLosing_wrap
#print axioms PalindromeGame.isPalindrome_shell
#print axioms PalindromeGame.isWinning_shell
#print axioms PalindromeGame.isLosing_shell
#print axioms PalindromeGame.losingCount_recurrence
#print axioms PalindromeGame.losingCount_odd_telescope
#print axioms PalindromeGame.palindromeProfileConjecture_iff_endDiff
#print axioms PalindromeGame.isPalindrome_of_length_le_one
#print axioms PalindromeGame.isWinning_of_length_two
#print axioms PalindromeGame.isWinning_of_length_three
#print axioms PalindromeGame.not_isLosing_of_length_le_three
#print axioms PalindromeGame.losingCount_eq_zero_of_le_three

-- Module 4: Conditional even-length companion theorem (EvenCompanion.lean, 5 decls)
#print axioms PalindromeGame.profileDiff_eraseIdx_left_of_le
#print axioms PalindromeGame.profileDiff_eraseIdx_left_of_lt
#print axioms PalindromeGame.profileDiff_eraseIdx_left_bounds
#print axioms PalindromeGame.even_companion_losing
#print axioms PalindromeGame.even_companion_winning

-- Module 5: Pure-kernel bitmask DP engine and SWAR popcount (BitmaskEngine.lean, 37 decls)
#print axioms PalindromeGame.bitsToWord_length
#print axioms PalindromeGame.bitsToWord_getElem
#print axioms PalindromeGame.wordToBits_lt
#print axioms PalindromeGame.testBit_wordToBits
#print axioms PalindromeGame.bitsToWord_wordToBits
#print axioms PalindromeGame.wordToBits_bitsToWord
#print axioms PalindromeGame.testBit_delBit
#print axioms PalindromeGame.delBit_lt
#print axioms PalindromeGame.wordToBits_eraseIdx
#print axioms PalindromeGame.onesMask_eq
#print axioms PalindromeGame.onesMask_lt
#print axioms PalindromeGame.testBit_onesMask
#print axioms PalindromeGame.fullMask_lt
#print axioms PalindromeGame.testBit_fullMask
#print axioms PalindromeGame.repDoub_lt
#print axioms PalindromeGame.testBit_repDoub
#print axioms PalindromeGame.bitMask_lt
#print axioms PalindromeGame.testBit_bitMask
#print axioms PalindromeGame.eqBitMask_lt
#print axioms PalindromeGame.testBit_eqBitMask
#print axioms PalindromeGame.palMaskAux_lt
#print axioms PalindromeGame.testBit_palMaskAux
#print axioms PalindromeGame.palMask_lt
#print axioms PalindromeGame.testBit_palMask
#print axioms PalindromeGame.testBit_insertBitMask
#print axioms PalindromeGame.insertBitMask_lt
#print axioms PalindromeGame.gameState_zero
#print axioms PalindromeGame.gameState_succ
#print axioms PalindromeGame.winMaskFromAux_lt
#print axioms PalindromeGame.testBit_winMaskFromAux
#print axioms PalindromeGame.gameState_spec
#print axioms PalindromeGame.isLosing_iff_gameState
#print axioms PalindromeGame.isWinning_iff_gameState
#print axioms PalindromeGame.profileBandLoop_spec
#print axioms PalindromeGame.conjectureAt_of_mask_disjoint
#print axioms PalindromeGame.swarPopcount_eq_card
#print axioms PalindromeGame.losingCount_eq_swarPopcount

-- Module 6: Exhaustive check (L ≤ 15), exact census, shell theorem, and worked examples (ExamplesAndCensus.lean, 36 decls)
#print axioms PalindromeGame.uniqueWinningMove_of_check
#print axioms PalindromeGame.conjecture_exhaustive_le_15
#print axioms PalindromeGame.even_companion_unconditional_le_16
#print axioms PalindromeGame.losingCount_table_le_15
#print axioms PalindromeGame.losingCount_five
#print axioms PalindromeGame.losingCount_seven
#print axioms PalindromeGame.length4_losing_iff
#print axioms PalindromeGame.length7_losing_iff
#print axioms PalindromeGame.shell_core_losing
#print axioms PalindromeGame.losingCount_odd_lower_bound
#print axioms PalindromeGame.w0010001_losing
#print axioms PalindromeGame.w0010001_profile
#print axioms PalindromeGame.w0010001_mismatches
#print axioms PalindromeGame.w0010001_explicit_replies
#print axioms PalindromeGame.w0010001_four_moves
#print axioms PalindromeGame.w0000011_winning
#print axioms PalindromeGame.w000011_losing
#print axioms PalindromeGame.w0000011_profile
#print axioms PalindromeGame.w0000011_no_immediate_palindrome
#print axioms PalindromeGame.w0000011_middle_move_losing
#print axioms PalindromeGame.w000011_reply_tree
#print axioms PalindromeGame.w001100011_profile
#print axioms PalindromeGame.w00110011_losing
#print axioms PalindromeGame.w001100011_winning
#print axioms PalindromeGame.w001100011_unique_winning_move
#print axioms PalindromeGame.w0010100100001_losing
#print axioms PalindromeGame.w0010100100001_profile
#print axioms PalindromeGame.w0010100100001_mismatches
#print axioms PalindromeGame.w0010010000011_profile
#print axioms PalindromeGame.w001010000011_losing
#print axioms PalindromeGame.w0010010000011_winning
#print axioms PalindromeGame.w0010010000011_unique_winning_move
#print axioms PalindromeGame.w000100100000101_profile
#print axioms PalindromeGame.w00010100000101_losing
#print axioms PalindromeGame.w000100100000101_winning
#print axioms PalindromeGame.w000100100000101_unique_winning_move

-- Module 7: Headline theorem bundles and supporting receipts (PaperDraft2.lean, 8 decls)
#print axioms PalindromeGame.minimal_counterexample_endDiff
#print axioms PalindromeGame.endDiffLosingCount_table_odd_le_15
#print axioms PalindromeGame.w0000011_positions_one_to_five
#print axioms PalindromeGame.paper_thm1_halfWeight
#print axioms PalindromeGame.paper_thm2_strip
#print axioms PalindromeGame.paper_thm3_shell
#print axioms PalindromeGame.paper_prop4_evenCompanion
#print axioms PalindromeGame.paper_prop5_censusAndExamples
