---
type: prose-review
claims: ['[[C03]]', '[[C04]]', '[[C05]]', '[[C06]]']
reviewer: claude-opus-5-6 (fresh subagent, session claude-mnl-subreview-1)
date: 2026-12-23
gate2: false
---
# Prose review 1: C05, C03, C06, C04

**Same-family fresh subagent, prose review, not Gate 2.** Author and reviewer are both `claude-opus-5-6`, so this is not a cross-model check. No Lean was reviewed. It signs off nothing.

## Verdict

| Piece | Verdict |
| --- | --- |
| C05 (i) witness and genericity | correct |
| C05 (ii), corrected version | correct |
| C03 linear independence | correct; one inheritance step should be written out (N1) |
| C06 rank bound | correct |
| Closed form for l(Q,T) | correct; the citation "Pascal" is incomplete (N2) |
| C04 combination | correct |

I found no error in the corrected argument. It covers all Q>=2, T>=3, every y0, and (gamma, beta, x) off a null set, for (LinearSpec) with K>=1. The original "more generally" part of Lemma A is false, as the author says, and nothing uses it.

## Statement checked (from the paper)

For T>=3, Q>=2 and generic (y0,x,theta0): the l(Q,T) functions (MomentParameterized), with t_r=r for r<=max(0,j-(Q-2)), are linearly independent and span M = {m : sum_y m(y)p(y|y0,x,theta0,alpha)=0 for all alpha}. The paper takes "generic" as "outside a measure-zero subset". y0 is discrete, so I read this as: for every y0, off a Lebesgue-null set of (gamma,beta,x).

## Re-derived by hand

**C05 (i).** At the witness, L_{t,l} is evaluation at a node, and all nodes are distinct. Each product of linear factors has degree <= Q-1. For the coordinate forms, padding to Q-1 positive nodes gives a polynomial with no zero coefficient. (G) is a finite set of rank conditions on at most Q forms, each analytic and nonzero at the witness, so it fails only on a null set. The normalizations rescale the forms or the coordinates of eta and so do not affect (G).

**C05 (ii).** Maximality gives, for each other nonzero term, some t in P whose form is not a denominator of that term, so the term vanishes on V. The remaining denominators and the eta_{q_t} are not identically zero on V by (G). V has dimension >= 1 and need not meet eta>0, so extending the identity to all of R^Q is necessary, and it is done.

**C03.**
- *1 in t.* sigma(T)=1 cancels the t=1 factor of S. What remains is the (T-1)-family on times 2..T with initial condition q_1. t'_r=t_{r+1}-1 and j'=j-1 turn "r<=j-(Q-2)" into "r<=j'-(Q-2)"; at j=Q-1 the only condition is t_1=1, which holds, and none remains. The s_1 and s_2 choices match. Slices y_1=q_1 are disjoint.
- *1 not in t.* Then j<=Q-2 and s_1=1. Summing the two chains gives the stated formula for Phi with kappa=C/pi_1(q0,y0), including j=0. Phi kills the first part because the (T-1)-moments are valid.
- *Descent.* For |P|=k, the first terms have |t|=k and the second have |t|=k-1. Each (t,s,q,q0) with |t|=k-1 occurs in the second terms of exactly one (P,q). At k=min(Q-2,T-3)+1 there are no first terms. The forms L_{s+1,q_s}, s in P, are independent since k<=Q-1, and the slot scaling 1/pi_1(a,y0) is invertible. So level k-1 vanishes, down to k=1. For Q=2 only k=1 occurs. T=2 is the empty family.

**C06.** T is not in P, so a further time always exists: T itself if |P|=T-1, otherwise any other time, with T still last as a cyclic sigma requires. The marginal of p^sigma is const * u_{P,q} eta_v/L_1, and p^sigma=S p lies in W pointwise in y. C05 (ii) with dim C_{P,q}=Q-k gives the bound; terms with k>T-1 are zero.

**Closed form.** With r(T)=sum_{k<Q} C(T-1,k)Q^k(Q-k), Pascal gives r(T)-Q r(T-1) = -sum_{i=1}^{Q-1} i C(T-2,i)Q^i. The identity (j+1)C(T-2,j+1)=(T-2-j)C(T-2,j) turns this into minus the count of tuples with 1 not in t. Base: r(2)=Q^2.

**C04.** dim M = Q^T - dim W <= l, and M contains l independent elements (validity is the paper's Theorem 1), so they are a basis.

## Notes (none breaks the proof)

- **N1.** The induction must be stated for arbitrary positive weights satisfying (G) and any initial condition, not for one fixed model. The council posts do not say why (G) passes to the (T-1)-problem. It does: the new first form L_{2,q_1} is one of the "other L_{t,l}, t>=2", and all remaining conditions are a subset of (G). One sentence fixes this.
- **N2.** The recursion needs the absorption identity above as well as Pascal.
- **N3.** (G) suffices for every step I checked. The result is really "(G) implies the conjecture's conclusion" for any z_t.

## Numerical checks (own code, not the author's)

Code: `(author's scratch folder)/subreview/` (temporary; `rev.py`, `run.py`, `lem.py`, `phi.py`). Arithmetic is mod 2^31-1 at integer parameters with integer x. Each rank is a lower bound for the true rank at that parameter; since rank(family)+dim W = Q^T in every generic case, those values are exact there, given validity of the moments.

- rank(family)=l, dim W=r and validity at random eta: (2,3),(2,4),(2,5),(2,7),(2,8),(3,3),(3,4),(3,5),(3,6),(4,3),(4,4),(4,5),(5,3),(5,4),(6,3). In particular (3,4): 33, dim W 48, dim M 33. (4,5): 524, dim W 500, dim M 524.
- Same at the exact witness: (2,4),(3,3),(3,4),(4,4).
- (G) at the witness in exact rationals, every y0: (2,3),(2,5),(3,3),(3,4),(4,3),(4,4).
- C05 (ii) full rank: (2,3),(2,6),(3,3),(3,4),(3,5),(3,6),(4,4),(4,5),(5,4).
- Phi formula and killing, 0 mismatches: (2,3),(2,5),(3,3),(3,4),(3,5),(4,4),(4,5). Phi injective on the "1 not in t" part: (2,6),(3,4),(3,5),(3,6),(4,4),(4,5),(5,4).
- A first injectivity run gave too low a rank at (3,5) and (4,5), 54 of 63 and 243 of 300. Cause: too few eta samples (each gives only Q-1 independent rows). With enough samples the rank is full and stable.
- l = Q^T - r for 2<=Q<40, 1<=T<40. The paper's table matches its formula in all 56 entries.
- Attempts to break it: dropping the t_r restriction leaves the rank at l for (2,5),(3,5),(3,6). Allowing |P|=Q makes the u_{P,q} dependent, so the cutoff Q-1 is needed. Allowing all N in C05 (ii) gives rank 24 of 48 at (3,3), confirming the old version was false.

## Claim statements compared with the paper

1. C03/C04 say Q>=3, T>=4 and leave "generic" undefined. The paper says Q>=2, T>=3, and the proof covers all of it.
2. C03/C04 should require K>=1 with time-varying x. With x_t constant, at random parameters: (2,4) rank 6, dim M 8; (3,4) rank 27, dim M 51; (3,3) rank 3, dim M 9. The conjecture's conclusion fails there.
3. The witness is for (LinearSpec) only. For (EmpiricalSpec) with beta != 0 and freely varying x_{t,q}, I believe (G) also holds generically: the first-period row and rows from different times are independent generic positive vectors, and two rows of the same time with different lags are proportional only for special gamma. I sketched this by hand and checked (G) at one random point each for (2,5),(3,4),(4,4), plus ranks at (2,4),(2,5),(3,3),(3,4),(3,5),(4,4). It is not part of the candidate proof.
4. The recorded dependencies do not match the proof: C03 uses C05, not C02; C04 uses C03 and C06.

- reviewer · claude-opus-5-6 (same-family subagent) · 2026-12-23 · no commit: prose check of C05, C03, C06, C04. Open: cross-model or human check; N1 and N2 wording; Lean.
