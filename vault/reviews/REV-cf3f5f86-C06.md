---
type: review
review_id: "REV-cf3f5f86"
claim_id: "C06"
reviewer: "claude-opus-5-6"
commit: "17603bdc77010349083172bb875f9bd32bfd49f1"
verdict: "pass_with_findings"
---
# Gate 2 Review · REV-cf3f5f86 (C06)

- **Reviewer:** `claude-opus-5-6`
- **Commit:** `17603bdc77010349083172bb875f9bd32bfd49f1`
- **Verdict:** **pass_with_findings**

## Blind Reconstruction (Submitted Before Unsealing Intent)

Blind reconstruction of proofs/RankBound.lean @ 17603bd (same-family fallback review: reviewer claude-opus-5-6, code by Claude; not cross-model). Disclosure: before reading the source I saw the start of a C06 handoff note, printed by `mathdesk bootstrap` itself ("part 1 done ... ell_recursion, ell_add_closedSum, ell_closed_form ... Left: the r..."). No vault, ci/, council, commit message or paper was opened.

SETTING. K is any linearly ordered field (Mathlib Field + LinearOrder + IsStrictOrderedRing, in Type 0; so Q, R). Q, T naturals. Weights w_t(q,r) in K, all strictly positive but otherwise arbitrary, t in Fin T, q current and r previous choice. eta in K_{>0}^Q. p(y|y0,eta) = prod_t w_t(y_t,y_{t-1}) eta_{y_t} / L_{t,y_{t-1}}(eta), L_{t,l}(eta) = sum_q w_t(q,l) eta_q, y_{-1}:=y0 (an element of Fin Q, so Q>=1 always).
validMoments M y0 = {m : (Fin Q)^T -> K | for all eta>0, sum_y m(y) p(y|y0,eta) = 0}, a K-subspace of K^(Q^T). likelihoodSpan M y0 = W = K-span of the Q^T functions eta |-> p(y|y0,eta) inside all functions K_{>0}^Q -> K. finrank is an honest dimension here (both finite-dimensional; W has an explicit instance).
ell(Q,T) = 0 for T<3, else sum_{j=0}^{T-3} C(T-1-(j-(Q-2)), min(Q-2,j)) (T-2-j) Q^{j+1}, truncated naturals: j-(Q-2) is max(j-(Q-2),0) for Q>=2; T-2-j>0 in range.
Condition (G): for every set P of (period,label) pairs, distinct periods among the 2nd..T-th, |P| <= Q-1: the forms L_{t,l}, (t,l) in P, are linearly independent, and their span contains neither L_{1,y0}, nor any other L_{t,l} with t>=2, nor any coordinate form eta_l.

THEOREMS.
(1) ell_recursion: Q>=2,T>=3: ell(Q,T)=Q ell(Q,T-1)+sum_{j<=min(Q-2,T-3)} C(T-2,j)(T-2-j)Q^{j+1}.
(2) ell_add_closedSum: Q>=2,T>=1: ell(Q,T)+sum_{k=0}^{Q-1} C(T-1,k) Q^k (Q-k) = Q^T in N (no truncation, k<Q). closedSum_le and ell_closed_form give the subtraction form; subtraction exact. T>=1, Q>=2 needed (at Q=1 ell(1,T)=C(T-1,2)-type positive values, so the identity fails).
(3) poleFn_mul_coord_mem_span: T>=1, NO genericity: for every labelled set P (any size) and v, prod_{(t,l) in P}(eta_l/L_{t,l}) * eta_v/L_{1,y0} lies in W. Proof: it is up to a nonzero constant a prefix marginal of a cyclically permuted chain, whose law is a y-dependent multiple of p.
(4) rank_lower_bound: T>=1 and (G): r(Q,T):=sum_{k=0}^{Q-1} C(T-1,k)Q^k(Q-k) <= dim W. Any Q>=1. A LOWER bound, not equality. Proof: for |P|<Q pick a complement of span(P.forms), of dim >= Q-|P|; the direct sum injects into W by lemmaA_complement of GeneralPosition.lean; count of P with k poles is C(T-1,k)Q^k.
(5) finrank_validMoments_add_finrank_span: dim validMoments + dim W = Q^T, no hypotheses.
(6) finrank_validMoments_le_ell: Q>=2,T>=1,(G): dim validMoments <= ell(Q,T). UPPER bound only.
(7) Over R, (G) holds at the explicit weights w_t(r,l)=X_{t,l}^r, X distinct powers of 2, for all Q>=2,T>=1,y0; so (4),(6) are not vacuous (exists_conditionG_real, bounds_witness_real).
Not stated: equality of dimensions, linear independence of the explicit moment family, Conjecture 1, that (G) is generic, or anything about w=exp(z).

EDGE CASES. T=1: r=Q, ell=0; W=span(eta_v/L_1). T=2: r=Q^2 (Q>=2), ell=0, so under (G) no nonzero valid moments. T-1<Q: terms k>T-1 vanish by C=0; ell need not vanish (Q=3,T=3: ell=3). T much larger than Q: sum has exactly Q terms, r=O(T^{Q-1}). Q=1: (4) reads 1<=dim W, true.

INSTANCES. orderedFieldOfMathlib turns Mathlib's structure into PanelMNL.OrderedField with the same +,*,/,<,0: checked defeq at reducible-and-instances transparency for generic K. On Q there are two candidate instances (ratOrderedField wins, priority 50 for the generic one); both are equal by rfl, and I checked that theorem (6) applies to statements elaborated with ratOrderedField. On R only orderedFieldOfMathlib is found. totalOrderedFieldOfMathlib is a def, extends the same instance. I restated jointProb and membership in validMoments over R with plain Mathlib products/sums and both check. No mismatch found.

BUILD: lake build RankBound succeeds; axioms of all nine printed declarations, and of lemmaA_complement and witness_satisfies_ConditionG: propext, Classical.choice, Quot.sound. No sorry/admit/axiom/native_decide/unsafe/implemented_by, no build-time IO.

## Findings

- **[medium]** Conditional on C05. rank_lower_bound and finrank_validMoments_le_ell depend on PanelMNL.lemmaA_complement (proofs/GeneralPosition.lean:1706), still under separate review. I checked its statement, its use and its axioms, and read part of its proof, but did not review C05. Recheck C06 if C05 changes. The note says this correctly.
- **[low]** RankBound is not a default Lake target and proofs/Proofs.lean:2-3 does not import it, so plain 'lake build' neither compiles nor checks this file (confirmed). At 17603bd ci/ holds only statement.txt, with no checker. Import it in Proofs.lean, or always run 'lake build RankBound'.
- **[info]** Docstring of prefixProb_mem_span (proofs/RankBound.lean:240) says 'first k + 1 generated periods'; the lemma is about the first m periods, m <= T.
- **[info]** Blind protocol: before I read the source, mathdesk bootstrap printed the start of a C06 handoff note naming ell_recursion, ell_add_closedSum and ell_closed_form as done. Disclosed in the reconstruction. No vault, ci, council or paper file was opened before submit-blind.

## Gate 3 Human Sign-Off

- [ ] Human sign-off for `C06` at `17603bd` (only you tick this)
