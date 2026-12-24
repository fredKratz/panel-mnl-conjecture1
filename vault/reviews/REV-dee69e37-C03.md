---
type: review
review_id: "REV-dee69e37"
claim_id: "C03"
reviewer: "claude-opus-5-6"
commit: "18bed483bb42e40516b5e56074319d65bf28d8d5"
verdict: "pass_with_findings"
---
# Gate 2 Review · REV-dee69e37 (C03)

- **Reviewer:** `claude-opus-5-6`
- **Commit:** `18bed483bb42e40516b5e56074319d65bf28d8d5`
- **Verdict:** **pass_with_findings**

## Blind Reconstruction (Submitted Before Unsealing Intent)

BLIND RECONSTRUCTION, C03 @ 18bed48. Reviewer claude-opus-5-6 (fresh subagent). SAME-FAMILY fallback review, not cross-model. Sources read: proofs/*.lean (LinearIndependence in full, relevant parts of PanelMNL, GeneralPosition, RankBound), lakefile, toolchain. Disclosure: the bootstrap output itself printed two handoff notes (candidate proof exists for all Q>=2,T>=3; an earlier same-family prose review found no error); I did not open what they point to.

SETTING. K is any Type-0 field with Mathlib Field + LinearOrder + IsStrictOrderedRing (R and Q included), turned into the project's class PanelMNL.OrderedField by the instance orderedFieldOfMathlib (same operations, same <). Weights w_t(r,l)>0 for t in Fin T, current choice r and previous choice l in Fin Q, otherwise arbitrary (no exp/linear-index structure). y0 in Fin Q arbitrary.

FAMILY. momentFamily M y0 = list, over an explicit enumeration of MomentIndex Q T, of functions (Fin T -> Fin Q) -> K. An index is (j,t,s1,s2,(q_1..q_j),q_0), 0<=j<=T-3; t strictly increasing of length j in {1..T-1} (paper numbering), with t_r=r for r<=j-(Q-2); s1 = least element of {1..T-1}\t; s2 any other element of {1..T-1}\t; labels free. The function is prod_l 1{y_{t_l}=q_l} * (1{y_{s1}=q_0} S^{sigma1}(y) - 1{y_{s2}=q_0} S^{sigma2}(y)), where sigma1, sigma2 are the T-cycles with generation orders (t,s1,s2,rest increasing,T), (t,s2,s1,rest,T), and S^sigma = prod_t w_t(y_{sigma(t-1)},y_{t-1})/w_t(y_t,y_{t-1}), sigma(0)=sigma(T). The enumeration is complete, duplicate-free, of length ell(Q,T) (separate theorems).

LINEAR INDEPENDENCE. For every coefficient list cs with length equal to that of the family, if sum_i cs_i m_i(y)=0 for every y then all entries of cs are 0. Coefficients are in K, positions are counted, so a repeated member makes the family dependent (I proved [m,m] is not independent): the conclusion includes that all ell(Q,T) functions are distinct. I derived Mathlib's LinearIndependent over R of idx -> paramMoment M y0 idx from coeff_eq_zero, so the list notion is the standard one.

HEADLINES. (1) momentFamily_linearlyIndependent: Q>=2, T>=3, ConditionG M y0 => the family is linearly independent. Nothing on spanning, dimension, or genericity. (2) ..._witness: for the weights w_t(r,l)=X^r, X=2^{(t+1)+l(T+1)} (0-based), the conclusion holds with no (G) hypothesis, for each y0, so (1) is not vacuous.

CONDITION (G). For each set P of at most Q-1 pairs (t,l) with t>=2 and at most one label per period, the forms L_{t,l}(eta)=sum_r w_t(r,l) eta_r in P are independent and their span contains neither L_{1,y0}, nor any other L_{t,l} with t>=2, nor any coordinate eta_l.

PROOF. Suppose sum c_idx m_idx=0. Strong induction on s1. Pair the relation with 1{y_x=b_x for x<=s} p(y|y0,eta), s=s1. Terms with larger s1 vanish because t then contains all of 1..s, so the indicator is constant on the support and validity applies; smaller s1 have c=0 by induction; same s1 but labels disagreeing with b before s1 vanish. For the others the prefix sums of p^sigma are Markov chain products, giving: nonzero common factor (depends on b,s1,eta only) * commonWeight>0 * [1{b_s=q0} u(A) - w_{s2+1}(b_s,q0) u(A+p)], with A the poles (t_i+1,q_i) for t_i>s1, p=(s2+1,q0), u(S)=prod eta_l/L_{t,l}. The prefix restriction gives |A|<=Q-2, so |A+p|<=Q-1. u(S), |S|<=Q-1, are independent under (G) (lemmaA_u_indep, C05, via clearing denominators and evaluating at a point of the kernel of a maximal P). Then compare the coefficient of u(S) from the largest |A| down: the u(A) terms at S=A0+p0 come from indices already known to have c=0, leaving sum_x g_x L_x=0 over x in S, so g=0 by the first clause of (G); (s1, labels before s1, A, p) determines the index. Induction is on s1 within one model, not on T.

EDGE CASES. Q=2: |A|=0, single poles only, (G) concerns at most one form. T=3: j=0 only, Q members. Q>T: no prefix restriction bites and poles are at most T-1. T>>Q: the prefix restriction is what keeps |A|<=Q-2. T<=2 excluded (empty family, trivially independent). hT is used only for T>0.

CHECKS. lake build LinearIndependence: success, 1596 jobs. Axioms of both headlines: propext, Classical.choice, Quot.sound. No sorry, admit, axiom, native_decide, unsafe, implemented_by. Own exact computation: full rank at random integer weights satisfying (G) for (Q,T)=(2..5,3),(2..4,4),(2,5),(2,6),(3,5). (G) is sufficient, not necessary: rank drops at all-equal weights (3 of 8 at Q=2,T=4) and time-invariant weights (6 of 8), but stays full at several other violations.

## Findings

- **[medium]** The claim's Statement says 'for generic (y0,x,theta0)'. momentFamily_linearlyIndependent (LinearIndependence.lean:930-932) assumes ConditionG instead, and nothing at 18bed48 proves that (G) holds for generic parameters. This matches ci/statement.txt section 6 Part II item 1, which assigns C03 only the implication from (G), and the note says so openly. C03 must not be cited as the generic result until the genericity part of C05 is proved; the Statement should be reworded to 'under Condition (G)' with human approval.
- **[medium]** The proof depends on lemmaA_u_indep (GeneralPosition.lean:1955) through poleIndependent_of_conditionG (LinearIndependence.lean:95). Its hypotheses are met: duplicate-free list, at most Q-1 poles, T>0, the same M and y0, and a trichotomous field via totalOrderedFieldOfMathlib. I read that proof, found no gap, and the kernel accepts it. But C05 at 73f34c2 has verdict changes_requested (for its null-set clause, not this lemma) and GeneralPosition.lean has uncommitted edits in the checkout. Rebuild C03 on the final C05 commit before Gate 3.
- **[low]** Metadata: title and Statement say Q>=3, T>=4, but the theorem covers all Q>=2, T>=3; depends_on lists C02, which is not used, and omits C05 and the RankBound.lean (C06) field bridge, which are; lean_decls is empty.
- **[low]** At 18bed48 proofs/Proofs.lean imports only PanelMNL and GeneralPosition, so the default lake build does not check LinearIndependence.lean. It must be built by name until it is registered.
- **[info]** Prose matches the Lean step by step and overstates nothing. One omission: in Step 3 the d_i are c_i times the positive factor kappa_i (commonWeight), so d_i=0 gives c_i=0 only by commonWeight_pos; the note does not say this.
- **[info]** The weights are arbitrary positive elements of a linearly ordered field. This includes the paper's w=exp(z) over the reals, but no exp or LinearSpec link is stated in Lean. Spanning is not addressed (C04).

## Gate 3 Human Sign-Off

- [ ] Human sign-off for `C03` at `18bed48` (only you tick this)
