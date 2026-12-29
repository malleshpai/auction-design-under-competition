# When Do Competing Sellers Run Standard Auctions?

Paper, Online Appendix, and Lean 4 formalization.

## Overview

Finitely many sellers of the same good compete for buyers with private values by announcing mechanisms: a reserve price, pools of values that are rationed at random, or a lottery over these. When do they all run the same standard auction, i.e. a second-price auction with a (possibly random) reserve?

The answer is in the marginal revenue of a Cournot oligopolist, `psi_m(v) = v - (1-F(v))/(m f(v))`, which takes the place of Myerson's virtual value.

- Its **slope** says whether they do. If it is nondecreasing, there is such an equilibrium, and essentially only one. Conversely, it has to be nondecreasing above the highest reserve (Theorem 1).
- Its **sign** says what the reserve looks like. If it is nonnegative everywhere, the reserve can be public and excludes nobody (Corollary 1). If it is negative at some values, the reserve has to be random and secret, because a public one that binds invites asking prices (Proposition 2, Theorem 1(iii)).

So competition alone is a reason for secret reserve prices (Section 4.3). There is a gap between the sufficient and the necessary condition below the highest reserve, which Proposition 3 narrows but does not close.

## Contents

| Path | What it is |
|---|---|
| `paper/auction-design-under-competition.tex`, `.pdf` | The paper, with the proofs of all numbered results in its appendix |
| `paper/online-appendix.tex`, `.pdf` | Side material, including the duopoly with different public reserves |
| `lean/` | Lean 4 formalization covering all theorems, propositions, corollaries, Example 1, and Remark 1. See [`lean/README.md`](lean/README.md) |

## Building

The paper and the Online Appendix (which reads the `.aux` file of the paper):

```bash
cd paper
pdflatex auction-design-under-competition.tex
pdflatex auction-design-under-competition.tex
pdflatex online-appendix.tex
pdflatex online-appendix.tex
```

The Lean proofs (requires `elan`):

```bash
cd lean && lake exe cache get && lake build && lake env lean AxiomCheck.lean
```
