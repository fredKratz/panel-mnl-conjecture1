# Dynamic Panel Multinomial Logit Models — Conjecture 1 (Dano, Honoré & Weidner, 2026)

**Source:** Kevin Dano, Bo E. Honoré, and Martin Weidner, *"Dynamic Panel Multinomial Logit Models"*, [arXiv:2610.17104](https://arxiv.org/abs/2610.17104) (October 2026).
**Mode:** Research (Econometrics · Panel Data / Algebraic Identification)
**Goal:** Prove or refute **Conjecture 1** of `arXiv:2610.17104` in Lean 4 (and verify the exact moment-space dimension $\ell(Q, T)$).

## What Conjecture 1 Says
Consider a dynamic panel multinomial logit model with $Q \ge 2$ discrete choice alternatives, $T \ge 3$ time periods (after the initial condition $y_0$), covariates $x$, structural parameters $\theta_0$, and unrestricted individual-specific fixed effects $\alpha_i$.

Using cyclic permutation-based differencing of time indices, the authors construct an explicit family of $\ell(Q, T)$ fixed-effect-free moment functions.

**Conjecture 1 (`arXiv:2610.17104`):** For all $T \ge 3$ and $Q \ge 2$, and for generic $(y_0, x, \theta_0)$:
1. **Linear Independence:** The $\ell(Q, T)$ constructed moment functions are linearly independent (so $\dim \mathcal{M}(Q, T) \ge \ell(Q, T)$).
2. **Completeness (Spanning):** Every valid fixed-effect-free moment function at $\theta = \theta_0$ is a linear combination of these $\ell(Q, T)$ functions (so $\dim \mathcal{M}(Q, T) = \ell(Q, T)$).

## Known Cases (Do Not Re-Prove Without Extending)
- **$T \le 2$:** $\ell(Q, T) = 0$ (no valid fixed-effect-free moment functions exist for generic parameters).
- **$Q = 2$ (Binary Dynamic Logit):** Both linear independence and completeness are proved (Honoré & Weidner 2025; Dobronyi, Gu, Kim & Russell 2021; Dano 2023).
- **$T = 3$, any $Q \ge 2$:** Linear independence of the $\ell(Q, 3) = Q$ moment functions is proved analytically in the appendix of `arXiv:2610.17104`.
- **Small $(Q, T)$:** Verified numerically in `arXiv:2610.17104`, but **no analytical proof exists for $Q \ge 3, T \ge 4$** (neither general linear independence nor general completeness).

## First Step Before Formalizing
Download/inspect the exact definitions of the model, the permutation-differencing moment functions, and the counting formula $\ell(Q, T)$ from `https://arxiv.org/abs/2610.17104` and pin them in `ci/statement.txt` before proving `C01`–`C04`.
