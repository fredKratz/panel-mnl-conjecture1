# Conjecture 1 for the dynamic panel multinomial logit model

[![Lean proof](https://github.com/fredKratz/panel-mnl-conjecture1/actions/workflows/proof.yml/badge.svg?branch=main)](https://github.com/fredKratz/panel-mnl-conjecture1/actions/workflows/proof.yml)

A proof, formalized in Lean 4 with Mathlib, of Conjecture 1 in Kevin Dano, Bo E. Honoré and Martin Weidner, "Dynamic Panel Multinomial Logit Models" ([arXiv:2610.17104](https://arxiv.org/abs/2610.17104)), for the paper's linear specification with at least one covariate.

**Read the proof:** [PDF, 6 pages](paper/conjecture1-proof-note.pdf), or [`PROOF.md`](PROOF.md), the same text with links from each step to the Lean code that proves it.

## Core idea

1. As functions of the fixed effects, the likelihoods are built from ratios η_l / L_{t,l}(η); restricting to where chosen denominators vanish isolates one term at a time, so products of at most Q − 1 such ratios are linearly independent.
2. That one lemma bounds the rank of the likelihoods below by Q^T − ℓ(Q,T), so there are at most ℓ(Q,T) independent valid moments, and it also shows that the paper's ℓ(Q,T) moments are independent, so they form a basis.

## What is proved

For Q ≥ 2 alternatives, T ≥ 3 periods and at least one covariate, at Lebesgue-almost every normalized parameter (γ, β, x) and for every initial choice y₀, the paper's ℓ(Q,T) moment functions are linearly independent and span all valid moment functions.

The theorem is `PanelMNL.Statement.conjecture_counting` in [`proofs/Statement.lean`](proofs/Statement.lean). Part A of that file defines everything the theorem mentions, using only Mathlib.

It does not cover one fixed value of x, covariates with discrete support, or the paper's empirical specification. Section 8 of the PDF explains why.

## Status

- **Machine check:** the badge above shows the latest result. A pass means that Lean accepts the proof using only its three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Human review:** none yet. The argument and the Lean code were produced with AI systems (Claude and Gemini) and reviewed by AI agents, mostly from the same model family as the authors.
- **What Lean cannot check:** whether the definitions match the paper. That is the part that most needs an expert's eye, so please start with Part A of `Statement.lean`.

The paper's authors are not involved in this repository. Corrections are welcome as issues.

## Verify it yourself

You need git, Python 3.11 or later, [elan](https://github.com/leanprover/elan) (the Lean version manager), and several gigabytes of disk space for Mathlib.

```sh
git clone https://github.com/fredKratz/panel-mnl-conjecture1.git
cd panel-mnl-conjecture1
lake exe cache get
python3 ci/check.py
python3 ci/test.py
```

- `lake exe cache get` downloads the pinned Mathlib, already compiled.
- `ci/check.py` compiles every proof file from source, checks the exact theorem statements, definitions and axioms, and replays the proofs through Lean's kernel. The last line should contain `"verdict": "accepted"`.
- `ci/test.py` tests the checker: it makes bad changes, such as adding `sorry` or altering a definition, and confirms that each is rejected.

To see the theorem and its axioms directly:

```sh
lake build
printf 'import Statement\n#check @PanelMNL.Statement.conjecture_counting\n#print axioms PanelMNL.Statement.conjecture_counting\n' > /tmp/show.lean
lake env lean /tmp/show.lean
```

## Contents

| Path | What it is |
| --- | --- |
| [`PROOF.md`](PROOF.md) | The proof, with each step linked to its Lean code |
| [`paper/`](paper) | The proof as a PDF |
| [`proofs/`](proofs) | The Lean proof |
| [`ci/`](ci) | The checker, its tests, and the pinned statement and definitions |
| [`vault/`](vault) | The Obsidian working notes for this proof: claims, reviews and discussion |

Commit IDs cited in the PDF and notes are listed in [`vault/COMMITS.md`](vault/COMMITS.md).

## Licence

[Apache License 2.0](LICENSE). It covers the contents of this repository, not the paper by Dano, Honoré and Weidner, which belongs to its authors.
