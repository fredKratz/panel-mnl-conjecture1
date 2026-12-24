---
type: review
review_id: "REV-c2a64ba4"
claim_id: "C02"
reviewer: "gemini-neon"
commit: "12163f05d449d9c33cf04fb3ec7d6b65b274f8c6"
verdict: "pass"
---
# Gate 2 Review · REV-c2a64ba4 (C02)

- **Reviewer:** `gemini-neon`
- **Commit:** `12163f05d449d9c33cf04fb3ec7d6b65b274f8c6`
- **Verdict:** **pass**

## Blind Reconstruction (Submitted Before Unsealing Intent)

Sealed blind reconstruction of proofs/CaseT3.lean at commit 12163f05d449d9c33cf04fb3ec7d6b65b274f8c6:

1. Explicit T=3 Moment Family Characterization (Section 1, over any [OrderedField K]):
   - Defines t3Index Q q (j=0, t=[], s1=0, s2=1, q0=q) and proves allMomentIndex_T3 and momentFamily_T3: momentFamily M y0 consists of exactly the Q functions paramMoment M y0 (t3Index Q q) for q : Fin Q.
   - Proves the two cyclic permutations at T=3 are sigma_1 = succPerm 3 (t3Index_cyc1_sigma_toFun) and sigma_2 = predPerm 3 (t3Index_cyc2_sigma_toFun), yielding ratioS_t3_cyc1 (S^{sigma_1} = 1 identically), ratioS_t3_cyc2 (S^{sigma_2} = ratioS M y0 (predPerm 3)), and the explicit formula paramMoment_t3_eq: m_q(y) = ind (y 0) q - ind (y 1) q * ratioS M y0 (predPerm 3) y.

2. T=3 Linear Independence via Diagonal Test Matrix (Section 2, over any [OrderedField K]):
   - Defines test sequences testSeqT3 q c = (q, q, c) and evaluates ratioS_predPerm_testSeqT3: S^{predPerm 3}_{y0}(q, q, c) = (w_1(c,q)/w_1(q,q)) * (w_2(q,q)/w_2(c,q)) (0-based periods 1, 2).
   - Proves ratioS_predPerm_testSeqT3_ne_one_iff (S^{predPerm 3}(q,q,c) != 1 iff w_1(c,q)/w_1(q,q) != w_2(c,q)/w_2(q,q)) and cross-multiplied form ratioS_predPerm_testSeqT3_ne_one_of_cross_ne.
   - Proves the Q x Q evaluation matrix on {testSeqT3 q c_q} is diagonal: diagonal entry m_q(q,q,c) = 1 - S^{predPerm 3}(q,q,c) (paramMoment_t3_testSeqT3_diag), off-diagonal entries m_r(q,q,c) = 0 for r != q (paramMoment_t3_testSeqT3_offdiag).
   - Deduces linearlyIndependent_T3_of_ratio_ne_one (if for all q there exists c with S^{predPerm 3}(q,q,c) != 1, then LinearlyIndependent (momentFamily M y0)) and linearlyIndependent_T3_of_weight_ratios.
   - Proves exists_test_choice_of_ConditionG and linearlyIndependent_T3_of_ConditionG: for Q >= 2 and ConditionG M y0, applying ConditionG.other to P = [(1, q)] gives L_{2,q} not in span(L_{1,q}), producing c != q with distinct weight ratios and hence LinearlyIndependent (momentFamily M y0).
   - Proves unconditional witness linear independence at witnessWeights K Q 3 for all Q >= 2 (witnessWeights_T3_ratio_ne_one for all c != q, and linearlyIndependent_T3_witness).

3. Completeness, Exact Dimension, and Full Conjecture 1 at T=3 for ALL Q >= 2 (Section 3, over any [Field K] [LinearOrder K] [IsStrictOrderedRing K]):
   - Bridges PanelMNL.LinearlyIndependent to Mathlib LinearIndependent (mathlib_linearIndependent_of_panelMNL) and Submodule.span to PanelMNL.InSpan (inSpan_of_mem_span_list).
   - Combines linearlyIndependent_T3_of_ConditionG (giving finrank of span(momentFamily) = ell Q 3 = Q), momentFamily_valid (span <= validMoments), and RankBound.finrank_validMoments_le_ell (finrank validMoments <= ell Q 3) to prove:
     * span_momentFamily_eq_validMoments_T3: Submodule.span = validMoments M y0.
     * finrank_validMoments_T3: Module.finrank K (validMoments M y0) = Q.
     * spansValidMoments_T3_of_ConditionG: SpansValidMoments M y0 (momentFamily M y0) for all Q >= 2 under ConditionG.
     * conjecture1At_T3: full Conjecture1At M y0 for all Q, M : MNLWeights K Q 3, and y0.
     * conjecture1At_T3_witness_real: unconditional real witness over R for all Q >= 2 giving linear independence, spanning, and finrank = Q.

Local verification: lake build CaseT3 succeeded with 0 errors and 0 sorry; all 8 exported #print axioms theorems depend only on [propext, Classical.choice, Quot.sound].

## Findings

- None.

## Gate 3 Human Sign-Off

- [ ] Human sign-off for `C02` at `12163f0` (only you tick this)
