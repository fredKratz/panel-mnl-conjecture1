# A proof of Conjecture 1 for the dynamic panel multinomial logit model

*Draft of 23 December 2026. It concerns Conjecture 1 (`conj:counting`) of "Dynamic Panel Multinomial Logit Models", arXiv:2610.17104, by Kevin Dano, Bo E. Honoré and Martin Weidner. Names in typewriter type, such as `LinearSpec`, are equation labels in the LaTeX source of that paper.*

This is the text of the [PDF](paper/conjecture1-proof-note.pdf), with links from each step to the Lean code that proves it.

**Status.** The proof below has been formalized in Lean 4 with Mathlib. The formal proof compiles and uses only Lean's three standard axioms. The argument and the formalization were produced with AI systems (Claude and Gemini). The formal files were checked by separate AI reviewers, mostly from the same model family as their authors. No human expert has reviewed the work yet. Section 9 says what the formal proof does and does not guarantee. Comments and corrections are welcome.

## 1. Result

**Theorem.** Let $`Q\ge 2`$, $`T\ge 3`$, and let there be at least one covariate. For Lebesgue-almost every normalized parameter $`(\gamma,\beta,x)`$ of the linear specification (`LinearSpec`), and for every $`y_0\in\{1,\dots,Q\}`$:

1. the $`\ell(Q,T)`$ moment functions in `MomentParameterized` are linearly independent;
2. every valid moment function is a linear combination of them.

So they form a basis, and the space of valid moment functions has dimension exactly $`\ell(Q,T)`$.

> **Lean:** [`conjecture_counting`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L441-L461) is this theorem in the paper's notation. The same result in the project's own definitions: [`ae_basis_linSpec`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Completeness.lean#L132-L140), [`ae_finrank_validMoments_linSpec`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Completeness.lean#L142-L147).

"Almost every" refers to $`(\gamma,\beta,x)`$ jointly. The proof gives more: an explicit condition (G), stated in Section 3, under which both conclusions hold for *any* index functions $`z_t`$, linear or not.

> **Lean:** under (G), for any weights: [`conjecture1`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Completeness.lean#L111-L112).

**What it does not say.** The theorem makes no claim about one particular value of $`x`$, about covariates with discrete support, or about restricted specifications (Section 8).

**The idea in brief.** Both halves come from one lemma about products of the ratios $`\eta_l/L_{t,l}(\eta)`$, which are the building blocks of the likelihood as a function of the fixed effects. The lemma shows that the likelihoods span a space of at least a certain dimension $`r(Q,T)`$, which bounds the number of moments from above. The same lemma shows that the constructed moments are independent. An identity, $`\ell(Q,T)+r(Q,T)=Q^T`$, says that the two bounds meet.

## 2. Notation

Fix $`y_0`$, $`x`$ and $`\theta`$. Write $`\eta_q=e^{\alpha_q}>0`$ and $`w_t(q,r)=\exp z_t(q,r,x,\theta)>0`$, where $`r`$ is the previous choice. Define the linear forms

```math
L_{t,l}(\eta)=\sum_{r=1}^Q w_t(r,l)\,\eta_r,\qquad L_1:=L_{1,y_0}.
```

> **Lean:** weights [`MNLWeights`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/PanelMNL.lean#L595-L598), [`FixedEffect`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/PanelMNL.lean#L600-L603); the forms [`linForm`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/PanelMNL.lean#L2198-L2202), [`evalForm`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/PanelMNL.lean#L2193-L2196), and [`evalForm_linForm`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/PanelMNL.lean#L2204-L2207), which says that $`L_{t,l}`$ is the logit denominator. In the paper's notation: [`linearSpec`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L48-L52), [`choiceProb`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L54-L57).

The likelihood is

```math
p(y\mid\eta)=\frac{w_1(y_1,y_0)\,\eta_{y_1}}{L_1(\eta)}\prod_{t=2}^T\frac{w_t(y_t,y_{t-1})\,\eta_{y_t}}{L_{t,y_{t-1}}(\eta)} .
```

> **Lean:** [`jointProb`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/PanelMNL.lean#L638-L641); in the paper's notation [`jointProb`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L63-L66).

A **labelled set** $`P`$ is a set of pairs $`(t,l)`$ with $`t\in\{1,\dots,T-1\}`$ and $`l\in\{1,\dots,Q\}`$, containing at most one pair for each $`t`$. Its forms are the $`L_{t+1,l}`$ with $`(t,l)\in P`$, and

```math
u_P(\eta)=\prod_{(t,l)\in P}\frac{\eta_l}{L_{t+1,l}(\eta)},\qquad u_\emptyset=1 .
```

> **Lean:** [`LabelledSet`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/PanelMNL.lean#L2217-L2225) and its [`LabelledSet.forms`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/PanelMNL.lean#L2227-L2230); $`u_P`$ is [`poleFn`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/RankBound.lean#L173-L176).

Let $`M`$ be the space of valid moments, that is, functions $`m`$ of $`y`$ with $`\sum_y m(y)\,p(y\mid\eta)=0`$ for all $`\eta>0`$. Let $`W`$ be the span of the $`Q^T`$ functions $`\eta\mapsto p(y\mid\eta)`$. By rank–nullity,

```math
\dim M=Q^T-\dim W. \tag{1}
```

> **Lean:** $`M`$ is [`validMoments`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/RankBound.lean#L686-L691), in the paper's notation [`IsValid`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L68-L71); $`W`$ is [`likelihoodSpan`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/RankBound.lean#L282-L285); (1) is [`finrank_validMoments_add_finrank_span`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/RankBound.lean#L704-L711).

For a cyclic permutation $`\sigma`$ with generation order $`\tau`$, the paper shows two things that are used throughout. First, $`p^\sigma=S^\sigma p`$ with $`S^\sigma>0`$ free of $`\eta`$. Second, $`p^\sigma`$ is a Markov chain that draws $`y_{\tau(1)}`$ from $`y_0`$ with the period-1 probabilities, and then $`y_{\tau(k)}`$ from $`y_{\tau(k-1)}`$ with the period-$`(\tau(k-1)+1)`$ probabilities.

> **Lean:** [`transformedProb`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/PanelMNL.lean#L725-L729), [`ratioS`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/PanelMNL.lean#L739-L743), [`CyclicPerm`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/PanelMNL.lean#L788-L794); the first fact is [`lemma_SnoAlpha`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/PanelMNL.lean#L745-L779), the second [`transformedProb_markov`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/PanelMNL.lean#L895-L908).

## 3. Condition (G), and why it is generic

**Condition (G).** For every labelled set $`P`$ with $`|P|\le Q-1`$, the forms of $`P`$ are linearly independent, and their span contains none of: $`L_1`$; a form $`L_{t+1,l}`$ with $`1\le t\le T-1`$ and $`(t,l)\notin P`$; a coordinate $`\eta_l`$.

> **Lean:** [`ConditionG`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/PanelMNL.lean#L2232-L2248).

**Lemma 1.** With at least one covariate, (G) holds for every $`y_0`$ at Lebesgue-almost every normalized $`(\gamma,\beta,x)`$.

> **Lean:** [`ae_conditionG`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Genericity.lean#L413-L419); as a measure-zero set, [`volume_not_conditionG`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Genericity.lean#L421-L425). The parameters are [`Param`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Genericity.lean#L196-L199) and the model is [`linSpec`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Genericity.lean#L214-L218).

*Proof.* *One good point.* Take one covariate with $`x_t=t`$, and set $`\beta_r=(r-1)\log 2`$ and $`\gamma_{rl}=(l-1)(T+1)\beta_r`$. The normalizations hold. Any other covariates are set to 0. Then $`w_t(r,l)=X_{t,l}^{\,r-1}`$ with $`X_{t,l}=2^{\,t+(l-1)(T+1)}`$, and these nodes are distinct and positive. Identify $`\eta\in\mathbb R^Q`$ with the polynomial $`f(X)=\sum_r\eta_rX^{r-1}`$, so that $`L_{t,l}(\eta)=f(X_{t,l})`$. Let $`X_1,\dots,X_k`$ be the nodes of $`P`$, with $`k\le Q-1`$.

> **Lean:** nodes [`witnessNode`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/GeneralPosition.lean#L1123-L1128), [`witnessNode_inj`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/GeneralPosition.lean#L1134-L1155), weights [`witnessWeights`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/GeneralPosition.lean#L1157-L1160), evaluation as a polynomial [`evalForm_witness_polyToVec`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/GeneralPosition.lean#L1162-L1166). A normalized real parameter gives these weights: [`exists_param_witness`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Genericity.lean#L300-L331).

- The polynomial $`\prod_{m\ne i}(X-X_m)`$ vanishes at every node of $`P`$ except $`X_i`$. So the forms of $`P`$ are independent.
- The polynomial $`\prod_i(X-X_i)`$ has degree $`k\le Q-1`$ and vanishes at the nodes of $`P`$ and at no other node. So no other form $`L_{t,l}`$ is in the span.
- Add further positive nodes to make $`Q-1`$ in total. The coefficients of $`\prod_{i=1}^{Q-1}(X-X_i)`$ are, up to sign, elementary symmetric functions of positive numbers, so none is zero. The polynomial vanishes at the nodes of $`P`$, so no coordinate $`\eta_l`$ is in the span.

> **Lean:** all three points are in [`witness_satisfies_ConditionG`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/GeneralPosition.lean#L1186-L1450); the nonzero coefficients are [`polyOfRoots_coeff_ne_zero`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/GeneralPosition.lean#L531-L534). For the real parameter: [`exists_param_conditionG`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Genericity.lean#L333-L343).

*Almost every point.* (G) is a finite list of statements that at most $`Q`$ given forms are linearly independent. Each says that a Gram determinant is nonzero. The determinant is a real-analytic function of $`(\gamma,\beta,x)`$, and it is nonzero at the point above. The zero set of a real-analytic function on $`\mathbb R^n`$ that is not identically zero has measure zero, and a finite union of null sets is null. $`\square`$

> **Lean:** null zero sets [`ae_ne_zero_of_analytic`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Genericity.lean#L82-L100), Gram determinant [`ae_linearIndependent`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Genericity.lean#L104-L122), analyticity [`analytic_linSpec`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Genericity.lean#L273-L286), conclusion [`ae_conditionG_of_exists`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Genericity.lean#L383-L411).

## 4. The key lemma

**Lemma 2.** Assume (G). For each labelled set $`P`$ with $`|P|\le Q-1`$ let $`N_P`$ be a linear form in $`\eta`$ that is either zero or outside the span of the forms of $`P`$. If

```math
\sum_P u_P(\eta)\,\frac{N_P(\eta)}{L_1(\eta)}=0\qquad\text{for all }\eta>0, \tag{2}
```

then every $`N_P`$ is zero. In particular, the functions $`u_P`$ with $`|P|\le Q-1`$ are linearly independent.

> **Lean:** [`lemmaA_complement`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/GeneralPosition.lean#L1707-L1958); the last sentence is [`lemmaA_u_indep`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/GeneralPosition.lean#L1960-L2010).

*Proof.* Suppose some $`N_P\neq0`$, and choose such a $`P`$ with $`|P|`$ as large as possible. Let $`V\subset\mathbb R^Q`$ be the common zero space of the forms of $`P`$. By (G), $`\dim V=Q-|P|\ge1`$.

Multiply (2) by $`\prod_{(t,l)\in P}L_{t+1,l}`$. After clearing denominators, (2) is a polynomial identity on an open set, so it holds on all of $`\mathbb R^Q`$. The multiplied identity therefore holds at every point where the *remaining* denominators are nonzero. These are $`L_1`$ and forms $`L_{t+1,l}`$ with $`(t,l)\notin P`$. By (G) none of them vanishes identically on $`V`$, and neither does any $`\eta_l`$. So on a dense open subset $`V^\circ`$ of $`V`$ all of them are nonzero.

> **Lean:** clearing denominators [`clearedTerm_eq_poleFunc`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/GeneralPosition.lean#L1546-L1571); extension from $`\eta>0`$ to all $`\eta`$ [`clearedSum_eq_zero_all`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/GeneralPosition.lean#L1620-L1705); a point of $`V`$ where the other forms are nonzero [`exists_ker_avoiding_all`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/GeneralPosition.lean#L1002-L1113).

Evaluate on $`V^\circ`$. Consider $`P'\ne P`$ with $`N_{P'}\ne0`$. Since $`|P'|\le|P|`$, some $`(t,l)\in P`$ is not in $`P'`$. The factor $`L_{t+1,l}`$ then survives in the numerator of the term for $`P'`$, and it vanishes on $`V`$. So only the term for $`P`$ is left:

```math
\Big(\prod_{(t,l)\in P}\eta_l\Big)\frac{N_P(\eta)}{L_1(\eta)}=0\qquad\text{on }V^\circ .
```

Hence $`N_P=0`$ on $`V^\circ`$, and by density on $`V`$. A linear form that vanishes on $`V`$ lies in the span of the forms of $`P`$. This contradicts the choice of $`N_P`$.

> **Lean:** a form outside the span is nonzero somewhere on $`V`$: [`not_inSpan_exists_ker`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/GeneralPosition.lean#L787-L994).

For the last claim, take $`N_P=c_PL_1`$. By (G) it is zero or outside the span. $`\square`$

*Remark.* The restriction on $`N_P`$ is needed. For $`P=\{(t,l)\}`$, the choice $`N_P=L_{t+1,l}`$ and $`N_\emptyset=-\eta_l`$ satisfies (2).

## 5. Upper bound on the number of moments

**Proposition 3.** Under (G), with $`T\ge1`$,

```math
\dim W\ \ge\ r(Q,T):=\sum_{k=0}^{Q-1}\binom{T-1}{k}Q^k(Q-k).
```

> **Lean:** [`rank_lower_bound`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/RankBound.lean#L595-L676).

*Proof.* *Step 1: for every labelled set $`P`$ and every $`v`$, the function $`u_P\,\eta_v/L_1`$ is in $`W`$.* Write $`P=\{(t_1,l_1),\dots,(t_k,l_k)\}`$. Choose a cyclic $`\sigma`$ whose generation order starts with $`t_1,\dots,t_k`$ and ends with $`T`$; since $`k\le T-1`$ there is a next period $`t'`$. For each $`y`$, $`p^\sigma(y\mid\cdot)`$ is a multiple of $`p(y\mid\cdot)`$, so it is in $`W`$. Sum it over all $`y`$ with $`y_{t_i}=l_i`$ for all $`i`$ and $`y_{t'}=v`$. By the Markov property the result is the probability of the first $`k+1`$ draws:

```math
\frac{w_1(l_1,y_0)\,\eta_{l_1}}{L_1}\cdot\prod_{i=1}^{k-1}\frac{w_{t_i+1}(l_{i+1},l_i)\,\eta_{l_{i+1}}}{L_{t_i+1,l_i}}\cdot\frac{w_{t_k+1}(v,l_k)\,\eta_v}{L_{t_k+1,l_k}}=\text{const}\cdot u_P\,\frac{\eta_v}{L_1},
```

with a positive constant. (For $`k=0`$ it is $`w_1(v,y_0)\,\eta_v/L_1`$.)

> **Lean:** Step 1 is [`poleFn_mul_coord_mem_span`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/RankBound.lean#L423-L451). It uses the choice of $`\sigma`$ [`exists_cyclic`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/RankBound.lean#L364-L421), the sum over $`y`$ [`prefixProb_mem_span`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/RankBound.lean#L287-L318) and the displayed product [`prefixProb_logit`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/RankBound.lean#L320-L362).

*Step 2: counting.* By Step 1, $`u_PN/L_1\in W`$ for every linear form $`N`$. For each $`P`$ with $`|P|\le Q-1`$ let $`C_P`$ be a complement of the span of the forms of $`P`$, so that $`\dim C_P=Q-|P|`$. Every element of $`C_P`$ is zero or outside that span. By Lemma 2 the linear map $`(N_P)_P\mapsto\sum_Pu_PN_P/L_1`$ from $`\prod_PC_P`$ to $`W`$ is injective. There are $`\binom{T-1}{k}Q^k`$ labelled sets of size $`k`$. $`\square`$

> **Lean:** the complement $`C_P`$ [`formCompl`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/RankBound.lean#L546-L548) and its dimension [`le_finrank_formCompl`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/RankBound.lean#L553-L565); injectivity uses [`eq_zero_of_poleSum_eq_zero`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/RankBound.lean#L218-L232); the number of labelled sets [`sum_numLabelled`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/RankBound.lean#L471-L495).

**Proposition 4.** For $`Q\ge2`$ and $`T\ge1`$, $`\ \ell(Q,T)+r(Q,T)=Q^T`$.

> **Lean:** [`ell_add_closedSum`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/RankBound.lean#L121-L141); $`\ell(Q,T)`$ is [`ell`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/PanelMNL.lean#L1389-L1395).

*Proof.* Induct on $`T`$. For $`T=1`$, $`\ell=0`$ and $`r=Q`$. For $`T=2`$, $`\ell=0`$ and $`r=Q^2`$. Let $`T\ge3`$ and

```math
D=\sum_{j=0}^{Q-2}\binom{T-2}{j}(T-2-j)\,Q^{j+1}
```

(terms with $`j\ge T-2`$ are zero). It is enough to show

```math
\ell(Q,T)=Q\,\ell(Q,T-1)+D,\qquad r(Q,T)=Q\,r(Q,T-1)-D .
```

*First identity.* Compare the term $`j=i+1`$ of $`\ell(Q,T)`$ with $`Q`$ times the term $`j=i`$ of $`\ell(Q,T-1)`$. Both contain $`(T-3-i)Q^{i+2}`$. If $`i\ge Q-2`$, their binomial coefficients are equal. If $`i<Q-2`$, they are $`\binom{T-1}{i+1}`$ and $`\binom{T-2}{i}`$, which differ by $`\binom{T-2}{i+1}`$. That gives the term $`j=i+1`$ of $`D`$. The term $`j=0`$ of $`\ell(Q,T)`$ is the term $`j=0`$ of $`D`$.

> **Lean:** [`ell_recursion`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/RankBound.lean#L49-L81).

*Second identity.* Let $`n=T-2`$. By Pascal's rule,

```math
r(Q,T)=\sum_{k=0}^{Q-1}\binom nkQ^k(Q-k)+\sum_{k=0}^{Q-1}\binom nkQ^{k+1}(Q-k-1).
```

Therefore

```math
Q\,r(Q,T-1)-r(Q,T)=\sum_{k=0}^{Q-1}\binom nk\big[Q^{k+1}-Q^k(Q-k)\big]=\sum_{k=1}^{Q-1}k\binom nkQ^k=\sum_{j=0}^{Q-2}(n-j)\binom njQ^{j+1}=D,
```

using $`k\binom nk=(n-k+1)\binom n{k-1}`$. $`\square`$

> **Lean:** [`closedSum_recursion`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/RankBound.lean#L103-L119). The Lean proof is organised differently, through [`partial_sum_identity`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/RankBound.lean#L83-L101); the statement is the same.

By (1) and Propositions 3 and 4, under (G)

```math
\dim M\le\ell(Q,T). \tag{3}
```

> **Lean:** (3) is [`finrank_validMoments_le_ell`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/RankBound.lean#L713-L721).

## 6. The constructed moments are independent

An index $`i=(j,\mathbf t,s_1,s_2,\mathbf q,q_0)`$ is as in the paper: $`s_1`$ is the smallest period missing from $`\mathbf t`$, and $`t_r=r`$ for $`r\le j-(Q-2)`$. Attach to it

```math
A_i=\{(t_a,q_a):t_a>s_1\},\qquad \pi_i=(s_2,q_0).
```

> **Lean:** the index is [`MomentIndex`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/PanelMNL.lean#L1443-L1465), its moment [`paramMoment`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/PanelMNL.lean#L1676-L1686). $`A_i`$ is [`tailPoles`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/LinearIndependence.lean#L308-L310), $`\pi_i`$ is [`sPole`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/LinearIndependence.lean#L305-L306).

Since $`s_1`$ is the smallest missing period, $`s_2>s_1`$. Also $`s_2\notin\mathbf t`$, so $`A_i\cup\{\pi_i\}`$ is a labelled set. The periods of $`\mathbf t`$ below $`s_1`$ are $`1,\dots,s_1-1`$, and by the restriction on $`\mathbf t`$ there are at least $`j-(Q-2)`$ of them. So $`|A_i|\le Q-2`$ and $`|A_i\cup\{\pi_i\}|\le Q-1`$. This is exactly the range that Lemma 2 covers.

> **Lean:** [`s₁_lt_s₂`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/LinearIndependence.lean#L289-L292), [`card_tailPoles`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/LinearIndependence.lean#L315-L333), [`insert_mem_adm`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/LinearIndependence.lean#L351-L375).

**Pairing.** For a period $`s\le T-1`$ and values $`b=(b_1,\dots,b_s)`$, put

```math
\Lambda_{s,b}(m)(\eta)=\sum_{y:\ y_1=b_1,\dots,y_s=b_s}m(y)\,p(y\mid\eta).
```

> **Lean:** [`pairing`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/LinearIndependence.lean#L642-L646).

**Lemma 5.** Let $`m_i`$ be the moment function with index $`i`$.

(a) If $`s_1>s`$, then $`\Lambda_{s,b}(m_i)=0`$.

> **Lean:** [`pairing_of_lt`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/LinearIndependence.lean#L648-L674).

(b) If $`s_1=s`$ and $`(q_1,\dots,q_{s-1})\ne(b_1,\dots,b_{s-1})`$, then $`\Lambda_{s,b}(m_i)=0`$.

> **Lean:** [`pairing_of_not_agree`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/LinearIndependence.lean#L676-L685).

(c) If $`s_1=s`$ and $`(q_1,\dots,q_{s-1})=(b_1,\dots,b_{s-1})`$, then

```math
\Lambda_{s,b}(m_i)=\kappa_i\,E_b\,\Big(\mathbb 1\{b_s=q_0\}\,u_{A_i}-w_{s_2+1}(b_s,q_0)\,u_{A_i\cup\{\pi_i\}}\Big),\qquad E_b=\frac{\eta_{b_s}}{L_1}\prod_{t<s}\frac{\eta_{b_t}}{L_{t+1,b_t}},
```

where $`\kappa_i>0`$ does not depend on $`\eta`$ or $`b_s`$, and $`E_b>0`$ does not depend on $`i`$.

> **Lean:** [`pairing_formula`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/LinearIndependence.lean#L716-L755); $`\kappa_i`$ is [`commonWeight`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/LinearIndependence.lean#L508-L512), positive by [`commonWeight_pos`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/LinearIndependence.lean#L514-L516).

*Proof.* (a) Here $`\mathbf t`$ contains $`1,\dots,s`$, so $`y_1,\dots,y_s`$ are fixed on the support of $`m_i`$. The sum is either empty or equal to $`\sum_ym_i(y)\,p(y\mid\eta)=0`$. (b) The sum is over an empty part of the support.

(c) Use $`S^{\sigma_1}p=p^{\sigma_1}`$ and $`S^{\sigma_2}p=p^{\sigma_2}`$. The first term of $`m_i`$ gives $`\mathbb 1\{b_s=q_0\}`$ times the probability, under the chain with order $`(\mathbf t,s_1,s_2,\dots)`$, that $`y_{\mathbf t}=\mathbf q`$ and $`y_{s_1}=b_s`$. The second gives the probability, under the chain with order $`(\mathbf t,s_2,s_1,\dots)`$, that $`y_{\mathbf t}=\mathbf q`$, $`y_{s_2}=q_0`$ and $`y_{s_1}=b_s`$. Both are initial segments of a chain, so they can be written down as in Proposition 3. In the first, the denominators are $`L_1`$ and the $`L_{t_a+1,q_a}`$. The second has one more denominator, $`L_{s_2+1,q_0}`$, and one more weight, $`w_{s_2+1}(b_s,q_0)`$. All other weights agree, because in the first term $`b_s=q_0`$. Collect the pairs with $`t_a<s`$ into $`E_b`$ and those with $`t_a>s`$ into $`u_{A_i}`$. $`\square`$

> **Lean:** the first term [`sum_first`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/LinearIndependence.lean#L561-L577), the second [`sum_second`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/LinearIndependence.lean#L579-L625), combined in [`pairing_of_agree`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/LinearIndependence.lean#L687-L714).

**Proposition 6.** Under (G), with $`Q\ge2`$ and $`T\ge3`$, the $`\ell(Q,T)`$ moment functions $`m_i`$ are linearly independent.

> **Lean:** [`momentFamily_linearlyIndependent`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/LinearIndependence.lean#L929-L936).

*Proof.* Let $`\sum_ic_im_i=0`$. We show that $`c_i=0`$ by induction on $`s_1`$. Fix $`s`$, and suppose that $`c_i=0`$ for all indices with $`s_1<s`$. Fix $`b_1,\dots,b_{s-1}`$ and apply $`\Lambda_{s,b}`$ for each value $`a`$ of $`b_s`$. By Lemma 5 only the indices with $`s_1=s`$ that agree with $`b_1,\dots,b_{s-1}`$ remain. Call this set $`I`$. After dividing by $`E_b`$, with $`d_i=\kappa_ic_i`$,

```math
\sum_{i\in I}d_i\Big(\mathbb 1\{a=q_0^i\}\,u_{A_i}-w_{s_2^i+1}(a,q_0^i)\,u_{A_i\cup\{\pi_i\}}\Big)=0\qquad\text{for all }a\text{ and all }\eta>0. \tag{4}
```

> **Lean:** the induction on $`s_1`$ is [`coeff_eq_zero`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/LinearIndependence.lean#L815-L895).

Suppose some $`d_i\ne0`$, and choose such an $`i`$ with $`|A_i|`$ as large as possible. Let $`S=A_i\cup\{\pi_i\}`$. By Lemma 2 the functions $`u_P`$ with $`|P|\le Q-1`$ are independent, so the coefficient of $`u_S`$ in (4) is zero. The first kind of term does not contribute to it, because $`A_{i'}=S`$ would mean $`|A_{i'}|>|A_i|`$. For $`\pi\in S`$ let $`g_\pi`$ be the sum of the $`d_{i'}`$ over $`i'\in I`$ with $`\pi_{i'}=\pi`$ and $`A_{i'}=S\setminus\{\pi\}`$. Then

```math
\sum_{\pi=(t,l)\in S}g_\pi\,w_{t+1}(a,l)=0\quad\text{for all }a,\qquad\text{that is,}\qquad\sum_{(t,l)\in S}g_{(t,l)}\,L_{t+1,l}=0 .
```

By (G) the forms of $`S`$ are independent, so every $`g_\pi`$ is zero. Within $`I`$, the pair $`(A_{i'},\pi_{i'})`$ determines the index $`i'`$, so $`g_{\pi_i}=d_i`$. This contradicts $`d_i\ne0`$. Hence $`c_i=0`$ for all $`i\in I`$. The values $`b_1,\dots,b_{s-1}`$ were arbitrary, so the induction step is complete. $`\square`$

> **Lean:** this argument is [`descent`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/LinearIndependence.lean#L109-L191); the independence it uses is [`poleProd_indep`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/LinearIndependence.lean#L765-L789), [`forms_indep`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/LinearIndependence.lean#L791-L808); an index is determined by its poles, [`index_eq_of_poles`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/LinearIndependence.lean#L400-L432).

## 7. Conclusion

Assume (G). The $`m_i`$ are valid moments by the paper's main theorem (`th:MainTheorem`). There are $`\ell(Q,T)`$ of them, and by Proposition 6 they are independent. By (3), $`\dim M\le\ell(Q,T)`$. So they are a basis of $`M`$ and $`\dim M=\ell(Q,T)`$. By Lemma 1, (G) holds for almost every $`(\gamma,\beta,x)`$ and every $`y_0`$. This proves the theorem. $`\blacksquare`$

> **Lean:** validity [`momentFamily_valid`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/PanelMNL.lean#L2152-L2157), from the paper's main theorem [`theorem_MainTheorem`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/PanelMNL.lean#L1161-L1221); the count [`length_momentFamily`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/PanelMNL.lean#L2140-L2144); basis [`span_momentFamily`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Completeness.lean#L73-L87); dimension [`finrank_validMoments_eq_ell`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Completeness.lean#L89-L95); almost every parameter [`ae_basis_linSpec`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Completeness.lean#L132-L140). The translation to the paper's notation is [`moment_eq`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L350-L356), [`isValid_iff`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L195-L206), [`basis_of_conditionG`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L368-L398), ending in [`conjecture_counting`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L441-L461).

**Relation to the paper's appendix.** Strategy 1 there expands the likelihood in monomials, and the difficulty is to find the algebraic relations among the coefficients. Propositions 3 and 4 avoid this: they bound the rank from below with explicit functions $`u_PN_P/L_1`$ in place of monomials. For Strategy 2 the difficulty is the bookkeeping that combines slices of the outcome space. Here $`\Lambda_{s,b}`$ does the slicing, and the maximal-size argument in Proposition 6 does the bookkeeping.

## 8. Limits, and the empirical specification

**Time variation matters.** If $`x_t`$ does not vary with $`t`$, then $`L_{t,l}`$ does not depend on $`t`$ and (G) fails. The conclusion can then fail too. For example, at $`(Q,T)=(3,4)`$ with $`x_t`$ constant over time, numerical computation gives $`\dim M=51`$, while $`\ell(3,4)=33`$.

**At least one covariate is needed.** The paper does not state this assumption. Without covariates the index does not vary over time, and numerical computation shows that the conclusion fails at $`(2,4)`$, $`(3,3)`$ and $`(3,4)`$.

**(G) is sufficient, not necessary.** At some parameter values the moments are independent although (G) fails.

**The paper's empirical specification** (`EmpiricalSpec`) is

```math
z_t(q,Y_{t-1},X,\theta)=\gamma_q\,\mathbb 1\{Y_{t-1}=q\}+X_{t,q}\,\beta .
```

It is a special case of the linear specification. The off-diagonal state-dependence terms are zero, and the alternative-specific covariates share one coefficient. These restrictions pick out a set of measure zero in the general parameter space, so a statement about almost every general parameter says nothing about it. Two facts carry over:

- The theorem under (G) applies to any weights. At any parameter of the empirical model where (G) holds, both conclusions hold.
- The second half of the proof of Lemma 1 works for any real-analytic parametrization with a connected parameter space. To get an "almost every" result for the empirical model, it is enough to find, for each $`(Q,T)`$ and $`y_0`$, *one* parameter of that model at which (G) holds. We have not proved that such a point exists for all $`(Q,T)`$. Numerical checks at six pairs $`(Q,T)`$ found no counterexample.

## 9. The formal proof

Every **Lean** line above links to the exact lines of the declaration, at commit [`94b6fb3`](https://github.com/fredKratz/panel-mnl-conjecture1/tree/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs), so the links stay correct if the files change later.

**What to read.** [`Statement.lean`](proofs/Statement.lean) states the theorem from scratch, in the paper's notation. Its Part A defines the model, valid moments, $`S^\sigma`$, the index set, the moment functions and $`\ell(Q,T)`$ using only Mathlib, and names the paper's label for each. A reader who checks Part A and the final theorem does not need to read the other files.

| In the paper | Lean (Part A of `Statement.lean`) |
| --- | --- |
| Normalized parameters | [`gamma`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L38-L41), [`beta`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L43-L46) |
| Linear specification (`LinearSpec`) | [`linearSpec`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L48-L52) |
| Choice and joint probabilities | [`choiceProb`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L54-L57), [`jointProb`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L63-L66) |
| Valid moment functions | [`IsValid`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L68-L71), [`validMoments`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L73-L80) |
| $`S^\sigma`$ | [`S`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L89-L92) |
| Index set | [`Index`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L94-L113) |
| The permutations $`\sigma_1`$, $`\sigma_2`$ | [`Index.σ₁`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L121-L125), [`Index.σ₂`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L127-L130) |
| Moment functions (`MomentParameterized`) | [`moment`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L132-L138) |
| $`\ell(Q,T)`$ | [`ell`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L140-L145) |
| Conjecture 1 (`conj:counting`) | [`conjecture_counting`](https://github.com/fredKratz/panel-mnl-conjecture1/blob/94b6fb348e19a0c5b0b73210bead4cf184736ae2/proofs/Statement.lean#L441-L461) |

**What this guarantees.** Lean checks that the theorem follows from the definitions and the axioms `propext`, `Classical.choice` and `Quot.sound`. It does not check that the definitions are the paper's. For that, there are comparisons with the paper by separate AI reviewers and numerical tests against code written from the paper's formulas. The definitions and the final statement are the parts that most deserve an expert's attention.
