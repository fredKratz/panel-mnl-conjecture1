# A proof of Conjecture 1 for the dynamic panel multinomial logit model

*Draft of 23 December 2026. It concerns Conjecture 1 (`conj:counting`) of "Dynamic Panel Multinomial Logit Models", arXiv:2610.17104, by Kevin Dano, Bo E. Honoré and Martin Weidner. Names in typewriter type, such as `LinearSpec`, are equation labels in the LaTeX source of that paper.*

**Status.** The proof below has been formalized in Lean 4 with Mathlib. The formal proof compiles and uses only Lean's three standard axioms. The argument and the formalization were produced with AI systems (Claude and Gemini). The formal files were checked by separate AI reviewers, mostly from the same model family as their authors. No human expert has reviewed the work yet. Section 9 says what the formal proof does and does not guarantee. Comments and corrections are welcome.

## 1. Result

**Theorem.** Let $Q\ge 2$, $T\ge 3$, and let there be at least one covariate. For Lebesgue-almost every normalized parameter $(\gamma,\beta,x)$ of the linear specification (`LinearSpec`), and for every $y_0\in\{1,\dots,Q\}$:

1. the $\ell(Q,T)$ moment functions in `MomentParameterized` are linearly independent;
2. every valid moment function is a linear combination of them.

So they form a basis, and the space of valid moment functions has dimension exactly $\ell(Q,T)$.

"Almost every" refers to $(\gamma,\beta,x)$ jointly. The proof gives more: an explicit condition (G), stated in Section 3, under which both conclusions hold for *any* index functions $z_t$, linear or not.

**What it does not say.** The theorem makes no claim about one particular value of $x$, about covariates with discrete support, or about restricted specifications (Section 8).

**The idea in brief.** Both halves come from one lemma about products of the ratios $\eta_l/L_{t,l}(\eta)$, which are the building blocks of the likelihood as a function of the fixed effects. The lemma shows that the likelihoods span a space of at least a certain dimension $r(Q,T)$, which bounds the number of moments from above. The same lemma shows that the constructed moments are independent. An identity, $\ell(Q,T)+r(Q,T)=Q^T$, says that the two bounds meet.

## 2. Notation

Fix $y_0$, $x$ and $\theta$. Write $\eta_q=e^{\alpha_q}>0$ and $w_t(q,r)=\exp z_t(q,r,x,\theta)>0$, where $r$ is the previous choice. Define the linear forms
$$L_{t,l}(\eta)=\sum_{r=1}^Q w_t(r,l)\,\eta_r,\qquad L_1:=L_{1,y_0}.$$
The likelihood is
$$p(y\mid\eta)=\frac{w_1(y_1,y_0)\,\eta_{y_1}}{L_1(\eta)}\prod_{t=2}^T\frac{w_t(y_t,y_{t-1})\,\eta_{y_t}}{L_{t,y_{t-1}}(\eta)} .$$

A **labelled set** $P$ is a set of pairs $(t,l)$ with $t\in\{1,\dots,T-1\}$ and $l\in\{1,\dots,Q\}$, containing at most one pair for each $t$. Its forms are the $L_{t+1,l}$ with $(t,l)\in P$, and
$$u_P(\eta)=\prod_{(t,l)\in P}\frac{\eta_l}{L_{t+1,l}(\eta)},\qquad u_\emptyset=1 .$$

Let $M$ be the space of valid moments, that is, functions $m$ of $y$ with $\sum_y m(y)\,p(y\mid\eta)=0$ for all $\eta>0$. Let $W$ be the span of the $Q^T$ functions $\eta\mapsto p(y\mid\eta)$. By rank–nullity,
$$\dim M=Q^T-\dim W. \tag{1}$$

For a cyclic permutation $\sigma$ with generation order $\tau$, the paper shows two things that are used throughout. First, $p^\sigma=S^\sigma p$ with $S^\sigma>0$ free of $\eta$. Second, $p^\sigma$ is a Markov chain that draws $y_{\tau(1)}$ from $y_0$ with the period-1 probabilities, and then $y_{\tau(k)}$ from $y_{\tau(k-1)}$ with the period-$(\tau(k-1)+1)$ probabilities.

## 3. Condition (G), and why it is generic

**Condition (G).** For every labelled set $P$ with $|P|\le Q-1$, the forms of $P$ are linearly independent, and their span contains none of: $L_1$; a form $L_{t+1,l}$ with $1\le t\le T-1$ and $(t,l)\notin P$; a coordinate $\eta_l$.

**Lemma 1.** With at least one covariate, (G) holds for every $y_0$ at Lebesgue-almost every normalized $(\gamma,\beta,x)$.

*Proof.* *One good point.* Take one covariate with $x_t=t$, and set $\beta_r=(r-1)\log 2$ and $\gamma_{rl}=(l-1)(T+1)\beta_r$. The normalizations hold. Any other covariates are set to 0. Then $w_t(r,l)=X_{t,l}^{\,r-1}$ with $X_{t,l}=2^{\,t+(l-1)(T+1)}$, and these nodes are distinct and positive. Identify $\eta\in\mathbb R^Q$ with the polynomial $f(X)=\sum_r\eta_rX^{r-1}$, so that $L_{t,l}(\eta)=f(X_{t,l})$. Let $X_1,\dots,X_k$ be the nodes of $P$, with $k\le Q-1$.

- The polynomial $\prod_{m\ne i}(X-X_m)$ vanishes at every node of $P$ except $X_i$. So the forms of $P$ are independent.
- The polynomial $\prod_i(X-X_i)$ has degree $k\le Q-1$ and vanishes at the nodes of $P$ and at no other node. So no other form $L_{t,l}$ is in the span.
- Add further positive nodes to make $Q-1$ in total. The coefficients of $\prod_{i=1}^{Q-1}(X-X_i)$ are, up to sign, elementary symmetric functions of positive numbers, so none is zero. The polynomial vanishes at the nodes of $P$, so no coordinate $\eta_l$ is in the span.

*Almost every point.* (G) is a finite list of statements that at most $Q$ given forms are linearly independent. Each says that a Gram determinant is nonzero. The determinant is a real-analytic function of $(\gamma,\beta,x)$, and it is nonzero at the point above. The zero set of a real-analytic function on $\mathbb R^n$ that is not identically zero has measure zero, and a finite union of null sets is null. $\square$

## 4. The key lemma

**Lemma 2.** Assume (G). For each labelled set $P$ with $|P|\le Q-1$ let $N_P$ be a linear form in $\eta$ that is either zero or outside the span of the forms of $P$. If
$$\sum_P u_P(\eta)\,\frac{N_P(\eta)}{L_1(\eta)}=0\qquad\text{for all }\eta>0, \tag{2}$$
then every $N_P$ is zero. In particular, the functions $u_P$ with $|P|\le Q-1$ are linearly independent.

*Proof.* Suppose some $N_P\neq0$, and choose such a $P$ with $|P|$ as large as possible. Let $V\subset\mathbb R^Q$ be the common zero space of the forms of $P$. By (G), $\dim V=Q-|P|\ge1$.

Multiply (2) by $\prod_{(t,l)\in P}L_{t+1,l}$. After clearing denominators, (2) is a polynomial identity on an open set, so it holds on all of $\mathbb R^Q$. The multiplied identity therefore holds at every point where the *remaining* denominators are nonzero. These are $L_1$ and forms $L_{t+1,l}$ with $(t,l)\notin P$. By (G) none of them vanishes identically on $V$, and neither does any $\eta_l$. So on a dense open subset $V^\circ$ of $V$ all of them are nonzero.

Evaluate on $V^\circ$. Consider $P'\ne P$ with $N_{P'}\ne0$. Since $|P'|\le|P|$, some $(t,l)\in P$ is not in $P'$. The factor $L_{t+1,l}$ then survives in the numerator of the term for $P'$, and it vanishes on $V$. So only the term for $P$ is left:
$$\Big(\prod_{(t,l)\in P}\eta_l\Big)\frac{N_P(\eta)}{L_1(\eta)}=0\qquad\text{on }V^\circ .$$
Hence $N_P=0$ on $V^\circ$, and by density on $V$. A linear form that vanishes on $V$ lies in the span of the forms of $P$. This contradicts the choice of $N_P$.

For the last claim, take $N_P=c_PL_1$. By (G) it is zero or outside the span. $\square$

*Remark.* The restriction on $N_P$ is needed. For $P=\{(t,l)\}$, the choice $N_P=L_{t+1,l}$ and $N_\emptyset=-\eta_l$ satisfies (2).

## 5. Upper bound on the number of moments

**Proposition 3.** Under (G), with $T\ge1$,
$$\dim W\ \ge\ r(Q,T):=\sum_{k=0}^{Q-1}\binom{T-1}{k}Q^k(Q-k).$$

*Proof.* *Step 1: for every labelled set $P$ and every $v$, the function $u_P\,\eta_v/L_1$ is in $W$.* Write $P=\{(t_1,l_1),\dots,(t_k,l_k)\}$. Choose a cyclic $\sigma$ whose generation order starts with $t_1,\dots,t_k$ and ends with $T$; since $k\le T-1$ there is a next period $t'$. For each $y$, $p^\sigma(y\mid\cdot)$ is a multiple of $p(y\mid\cdot)$, so it is in $W$. Sum it over all $y$ with $y_{t_i}=l_i$ for all $i$ and $y_{t'}=v$. By the Markov property the result is the probability of the first $k+1$ draws:
$$\frac{w_1(l_1,y_0)\,\eta_{l_1}}{L_1}\cdot\prod_{i=1}^{k-1}\frac{w_{t_i+1}(l_{i+1},l_i)\,\eta_{l_{i+1}}}{L_{t_i+1,l_i}}\cdot\frac{w_{t_k+1}(v,l_k)\,\eta_v}{L_{t_k+1,l_k}}=\text{const}\cdot u_P\,\frac{\eta_v}{L_1},$$
with a positive constant. (For $k=0$ it is $w_1(v,y_0)\,\eta_v/L_1$.)

*Step 2: counting.* By Step 1, $u_PN/L_1\in W$ for every linear form $N$. For each $P$ with $|P|\le Q-1$ let $C_P$ be a complement of the span of the forms of $P$, so that $\dim C_P=Q-|P|$. Every element of $C_P$ is zero or outside that span. By Lemma 2 the linear map $(N_P)_P\mapsto\sum_Pu_PN_P/L_1$ from $\prod_PC_P$ to $W$ is injective. There are $\binom{T-1}{k}Q^k$ labelled sets of size $k$. $\square$

**Proposition 4.** For $Q\ge2$ and $T\ge1$, $\ \ell(Q,T)+r(Q,T)=Q^T$.

*Proof.* Induct on $T$. For $T=1$, $\ell=0$ and $r=Q$. For $T=2$, $\ell=0$ and $r=Q^2$. Let $T\ge3$ and
$$D=\sum_{j=0}^{Q-2}\binom{T-2}{j}(T-2-j)\,Q^{j+1}$$
(terms with $j\ge T-2$ are zero). It is enough to show
$$\ell(Q,T)=Q\,\ell(Q,T-1)+D,\qquad r(Q,T)=Q\,r(Q,T-1)-D .$$

*First identity.* Compare the term $j=i+1$ of $\ell(Q,T)$ with $Q$ times the term $j=i$ of $\ell(Q,T-1)$. Both contain $(T-3-i)Q^{i+2}$. If $i\ge Q-2$, their binomial coefficients are equal. If $i<Q-2$, they are $\binom{T-1}{i+1}$ and $\binom{T-2}{i}$, which differ by $\binom{T-2}{i+1}$. That gives the term $j=i+1$ of $D$. The term $j=0$ of $\ell(Q,T)$ is the term $j=0$ of $D$.

*Second identity.* Let $n=T-2$. By Pascal's rule,
$$r(Q,T)=\sum_{k=0}^{Q-1}\binom nkQ^k(Q-k)+\sum_{k=0}^{Q-1}\binom nkQ^{k+1}(Q-k-1).$$
Therefore
$$Q\,r(Q,T-1)-r(Q,T)=\sum_{k=0}^{Q-1}\binom nk\big[Q^{k+1}-Q^k(Q-k)\big]=\sum_{k=1}^{Q-1}k\binom nkQ^k=\sum_{j=0}^{Q-2}(n-j)\binom njQ^{j+1}=D,$$
using $k\binom nk=(n-k+1)\binom n{k-1}$. $\square$

By (1) and Propositions 3 and 4, under (G)
$$\dim M\le\ell(Q,T). \tag{3}$$

## 6. The constructed moments are independent

An index $i=(j,\mathbf t,s_1,s_2,\mathbf q,q_0)$ is as in the paper: $s_1$ is the smallest period missing from $\mathbf t$, and $t_r=r$ for $r\le j-(Q-2)$. Attach to it
$$A_i=\{(t_a,q_a):t_a>s_1\},\qquad \pi_i=(s_2,q_0).$$
Since $s_1$ is the smallest missing period, $s_2>s_1$. Also $s_2\notin\mathbf t$, so $A_i\cup\{\pi_i\}$ is a labelled set. The periods of $\mathbf t$ below $s_1$ are $1,\dots,s_1-1$, and by the restriction on $\mathbf t$ there are at least $j-(Q-2)$ of them. So $|A_i|\le Q-2$ and $|A_i\cup\{\pi_i\}|\le Q-1$. This is exactly the range that Lemma 2 covers.

**Pairing.** For a period $s\le T-1$ and values $b=(b_1,\dots,b_s)$, put
$$\Lambda_{s,b}(m)(\eta)=\sum_{y:\ y_1=b_1,\dots,y_s=b_s}m(y)\,p(y\mid\eta).$$

**Lemma 5.** Let $m_i$ be the moment function with index $i$.

(a) If $s_1>s$, then $\Lambda_{s,b}(m_i)=0$.

(b) If $s_1=s$ and $(q_1,\dots,q_{s-1})\ne(b_1,\dots,b_{s-1})$, then $\Lambda_{s,b}(m_i)=0$.

(c) If $s_1=s$ and $(q_1,\dots,q_{s-1})=(b_1,\dots,b_{s-1})$, then
$$\Lambda_{s,b}(m_i)=\kappa_i\,E_b\,\Big(\mathbb 1\{b_s=q_0\}\,u_{A_i}-w_{s_2+1}(b_s,q_0)\,u_{A_i\cup\{\pi_i\}}\Big),\qquad E_b=\frac{\eta_{b_s}}{L_1}\prod_{t<s}\frac{\eta_{b_t}}{L_{t+1,b_t}},$$
where $\kappa_i>0$ does not depend on $\eta$ or $b_s$, and $E_b>0$ does not depend on $i$.

*Proof.* (a) Here $\mathbf t$ contains $1,\dots,s$, so $y_1,\dots,y_s$ are fixed on the support of $m_i$. The sum is either empty or equal to $\sum_ym_i(y)\,p(y\mid\eta)=0$. (b) The sum is over an empty part of the support.

(c) Use $S^{\sigma_1}p=p^{\sigma_1}$ and $S^{\sigma_2}p=p^{\sigma_2}$. The first term of $m_i$ gives $\mathbb 1\{b_s=q_0\}$ times the probability, under the chain with order $(\mathbf t,s_1,s_2,\dots)$, that $y_{\mathbf t}=\mathbf q$ and $y_{s_1}=b_s$. The second gives the probability, under the chain with order $(\mathbf t,s_2,s_1,\dots)$, that $y_{\mathbf t}=\mathbf q$, $y_{s_2}=q_0$ and $y_{s_1}=b_s$. Both are initial segments of a chain, so they can be written down as in Proposition 3. In the first, the denominators are $L_1$ and the $L_{t_a+1,q_a}$. The second has one more denominator, $L_{s_2+1,q_0}$, and one more weight, $w_{s_2+1}(b_s,q_0)$. All other weights agree, because in the first term $b_s=q_0$. Collect the pairs with $t_a<s$ into $E_b$ and those with $t_a>s$ into $u_{A_i}$. $\square$

**Proposition 6.** Under (G), with $Q\ge2$ and $T\ge3$, the $\ell(Q,T)$ moment functions $m_i$ are linearly independent.

*Proof.* Let $\sum_ic_im_i=0$. We show that $c_i=0$ by induction on $s_1$. Fix $s$, and suppose that $c_i=0$ for all indices with $s_1<s$. Fix $b_1,\dots,b_{s-1}$ and apply $\Lambda_{s,b}$ for each value $a$ of $b_s$. By Lemma 5 only the indices with $s_1=s$ that agree with $b_1,\dots,b_{s-1}$ remain. Call this set $I$. After dividing by $E_b$, with $d_i=\kappa_ic_i$,
$$\sum_{i\in I}d_i\Big(\mathbb 1\{a=q_0^i\}\,u_{A_i}-w_{s_2^i+1}(a,q_0^i)\,u_{A_i\cup\{\pi_i\}}\Big)=0\qquad\text{for all }a\text{ and all }\eta>0. \tag{4}$$

Suppose some $d_i\ne0$, and choose such an $i$ with $|A_i|$ as large as possible. Let $S=A_i\cup\{\pi_i\}$. By Lemma 2 the functions $u_P$ with $|P|\le Q-1$ are independent, so the coefficient of $u_S$ in (4) is zero. The first kind of term does not contribute to it, because $A_{i'}=S$ would mean $|A_{i'}|>|A_i|$. For $\pi\in S$ let $g_\pi$ be the sum of the $d_{i'}$ over $i'\in I$ with $\pi_{i'}=\pi$ and $A_{i'}=S\setminus\{\pi\}$. Then
$$\sum_{\pi=(t,l)\in S}g_\pi\,w_{t+1}(a,l)=0\quad\text{for all }a,\qquad\text{that is,}\qquad\sum_{(t,l)\in S}g_{(t,l)}\,L_{t+1,l}=0 .$$
By (G) the forms of $S$ are independent, so every $g_\pi$ is zero. Within $I$, the pair $(A_{i'},\pi_{i'})$ determines the index $i'$, so $g_{\pi_i}=d_i$. This contradicts $d_i\ne0$. Hence $c_i=0$ for all $i\in I$. The values $b_1,\dots,b_{s-1}$ were arbitrary, so the induction step is complete. $\square$

## 7. Conclusion

Assume (G). The $m_i$ are valid moments by the paper's main theorem (`th:MainTheorem`). There are $\ell(Q,T)$ of them, and by Proposition 6 they are independent. By (3), $\dim M\le\ell(Q,T)$. So they are a basis of $M$ and $\dim M=\ell(Q,T)$. By Lemma 1, (G) holds for almost every $(\gamma,\beta,x)$ and every $y_0$. This proves the theorem. $\blacksquare$

**Relation to the paper's appendix.** Strategy 1 there expands the likelihood in monomials, and the difficulty is to find the algebraic relations among the coefficients. Propositions 3 and 4 avoid this: they bound the rank from below with explicit functions $u_PN_P/L_1$ in place of monomials. For Strategy 2 the difficulty is the bookkeeping that combines slices of the outcome space. Here $\Lambda_{s,b}$ does the slicing, and the maximal-size argument in Proposition 6 does the bookkeeping.

## 8. Limits, and the empirical specification

**Time variation matters.** If $x_t$ does not vary with $t$, then $L_{t,l}$ does not depend on $t$ and (G) fails. The conclusion can then fail too. For example, at $(Q,T)=(3,4)$ with $x_t$ constant over time, numerical computation gives $\dim M=51$, while $\ell(3,4)=33$.

**At least one covariate is needed.** The paper does not state this assumption. Without covariates the index does not vary over time, and numerical computation shows that the conclusion fails at $(2,4)$, $(3,3)$ and $(3,4)$.

**(G) is sufficient, not necessary.** At some parameter values the moments are independent although (G) fails.

**The paper's empirical specification** (`EmpiricalSpec`) is
$$z_t(q,Y_{t-1},X,\theta)=\gamma_q\,\mathbb 1\{Y_{t-1}=q\}+X_{t,q}\,\beta .$$
It is a special case of the linear specification. The off-diagonal state-dependence terms are zero, and the alternative-specific covariates share one coefficient. These restrictions pick out a set of measure zero in the general parameter space, so a statement about almost every general parameter says nothing about it. Two facts carry over:

- The theorem under (G) applies to any weights. At any parameter of the empirical model where (G) holds, both conclusions hold.
- The second half of the proof of Lemma 1 works for any real-analytic parametrization with a connected parameter space. To get an "almost every" result for the empirical model, it is enough to find, for each $(Q,T)$ and $y_0$, *one* parameter of that model at which (G) holds. We have not proved that such a point exists for all $(Q,T)$. Numerical checks at six pairs $(Q,T)$ found no counterexample.

## 9. The formal proof

The Lean project uses Lean 4.33.1 and Mathlib v4.33.1. File names below refer to its folder `proofs/`; this note describes commit `599f878`.

**What to read.** `Statement.lean` states the theorem from scratch, in the paper's notation. Its Part A defines the model, valid moments, $S^\sigma$, the index set, the moment functions and $\ell(Q,T)$ using only Mathlib, and names the paper's label for each. The final theorem, `Statement.conjecture_counting`, refers only to those definitions. A reader who checks Part A and that theorem does not need to read the other files.

| Here | Lean declaration | File |
|---|---|---|
| Model, moments, $\ell(Q,T)$, (G) | `jointProb`, `IsValidMoment`, `momentFamily`, `ell`, `ConditionG` | `PanelMNL.lean` |
| Lemma 1 | `witness_satisfies_ConditionG`, `Genericity.ae_conditionG` | `GeneralPosition.lean`, `Genericity.lean` |
| Lemma 2 | `lemmaA_complement`, `lemmaA_u_indep` | `GeneralPosition.lean` |
| Proposition 3 | `RankBound.rank_lower_bound` | `RankBound.lean` |
| Proposition 4 | `RankBound.ell_add_closedSum` | `RankBound.lean` |
| Bound (3) | `RankBound.finrank_validMoments_le_ell` | `RankBound.lean` |
| Lemma 5 | `pairing_of_lt`, `pairing_of_not_agree`, `pairing_formula` | `LinearIndependence.lean` |
| Proposition 6 | `LinearIndependence.momentFamily_linearlyIndependent` | `LinearIndependence.lean` |
| Conclusion under (G) | `Completeness.conjecture1` | `Completeness.lean` |
| Theorem | `Completeness.ae_basis_linSpec`, `Completeness.ae_finrank_validMoments_linSpec` | `Completeness.lean` |
| Theorem, in the paper's notation | `Statement.conjecture_counting` | `Statement.lean` |

The proof of the second identity in Proposition 4 is written more directly here than in Lean. The statement is the same.

**What this guarantees.** Lean checks that the theorem follows from the definitions and the axioms `propext`, `Classical.choice` and `Quot.sound`. It does not check that the definitions are the paper's. For that, there are comparisons with the paper by separate AI reviewers and numerical tests against code written from the paper's formulas. The definitions and the final statement are the parts that most deserve an expert's attention.
