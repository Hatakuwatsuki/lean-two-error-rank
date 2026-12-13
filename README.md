# Two-error rank bounds in Lean 4

[中文导读](docs/zh.md) · [Lean source](ArithmeticTensor.lean) · [Verification](scripts/README.md)

This project formalizes [Theorem 2.1 of *Arithmetic tensor geometry*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L457-L473) (OpenAI, December 11, 2026) for a product of shared indices **after fixing a cut**. It also proves the **two-site inequality** from [Theorem 1.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L267), including a pointwise supremum over any nonempty family of normalized, restriction-monotone matrix evaluations.

**Scope.** Existence of a compatible spectral system on the entire plane and the estimate for arbitrary planar configurations remain open in this codebase. The [upstream coverage note](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md#L24) describes the limits of the original Comparator statements. This independent, AI-assisted project makes no priority claim.

## The rank bound

Let $Y$ be the complex matrix obtained by grouping the slots on the two sides of a cut. Write $Y=Z+G+E$, where each entry of $Z$ is in $2^{-b}\mathbb Z$ and each entry of $G$ is in $2^q\mathbb Z$. Assume integers $b\ge 0$, $q\ge 1$ and $0\le\epsilon<1$ with $\lVert E\rVert_F\le\epsilon\lVert Y\rVert_F$. Then

$$
\operatorname{rank}(Z)\ \ge\ (1-\epsilon^2)\operatorname{rank}(Y)
\frac{q-\log_2(1+\epsilon/\sqrt{1-\epsilon^2})}{q+b}.
$$

There is no size bound on $G$. The lower bound can become negative for large $\epsilon$.

## From the paper to Lean

All declarations below are in the `TwoErrors` namespace.

| Declaration | What to inspect |
| --- | --- |
| [diagonalProduct](ArithmeticTensor.lean#L513) | Finite families A, B and J give left-only, right-only and crossing indices. P, Q, L and R list their occurrences. U, V and X give their value types. |
| [flatten and crossing_rank](ArithmeticTensor.lean#L537-L566) | Agreement of repeated labels produces embedded identity blocks. The rank is the product of the crossing dimensions. |
| [theorem_2_1](ArithmeticTensor.lean#L863-L872) | Complex rank bound for the explicit delta product. Integrality is written by clearing denominators. |
| [complex_cut_rank](ArithmeticTensor.lean#L819-L829) | More general form allowing row and column embeddings and extra zero rows or columns. |
| [spectral_stability](ArithmeticTensor.lean#L833-L847) | Two-site estimate for one matrix evaluation. |
| [residual_grid](ArithmeticTensor.lean#L881) | Each entry of the residual error is also in the dyadic grid. |
| [supremum_stability](ArithmeticTensor.lean#L924) | Two-site estimate for a nonempty family. Rank supplies a concrete evaluation. |

The cut is supplied as a partition of occurrences. Local and crossing indices have nonempty occurrence types on the sides where they appear. The local value types are nonempty. The theorem quantifies over these finite data directly. It does not formalize the geometry of choosing a cut.

**Proof idea.** Average the squared error to select a good identity block. Bound the dimension lost to the kernel using an orthonormal basis. Take a full-rank minor and bound its determinant from below by divisibility and from above by the arithmetic–geometric mean inequality on its Gram eigenvalues. Compare the bounds. The grid hypotheses force the complex decomposition to descend to real matrices. For two sites, restrictions in both directions between a matrix and a rank-sized identity force every allowed evaluation to agree on these matrices.

## Reproduce

Install [elan](https://github.com/leanprover/elan) and Python 3.11 or newer. From the repository root run

```sh
lake exe cache get
python3 scripts/shared/verify.py
```

The project pins Lean 4.34.1 and the Mathlib revision in [lakefile.toml](lakefile.toml). The script builds the library, checks a [separately written formula](Tests/Statement.lean), runs [concrete examples](Tests/Examples.lean) and checks [eight axiom lists](Tests/Axioms.lean). The expected dependencies are `propext`, `Classical.choice` and `Quot.sound`.

For a separate replay with **Nanoda** and **Lean's default kernel**, see [verification instructions](scripts/README.md). These check proof terms for the Lean statements. Correspondence with the paper still requires mathematical reading.
