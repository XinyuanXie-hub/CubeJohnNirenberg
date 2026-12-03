# The dimension-free John–Nirenberg inequality on cubes

This project formalizes the cube inequalities in Theorems 1 and 2 and the finite-termination conclusion of Theorem 5 in Xinyuan Xie’s research draft *The John–Nirenberg inequality is dimension-free*, November 29, 2026. [Research draft (PDF)](docs/john_nirenberg_dimension_independent.pdf) · [One-page exposition (PDF)](docs/john-nirenberg-exposition.pdf)

## Mathematical statements

Let $n\ge 1$ and let $Q\subset\mathbb{R}^n$ be a closed, axis-parallel cube of positive side length. Write $|A|$ for Lebesgue measure and $d_A(R)=|A\cap R|/|R|$ for the density of a measurable set $A$ in a cube $R$. For a real-valued integrable function $f$ on $Q$, write

```math
f_R=\frac{1}{|R|}\int_R f(x)\,dx,
\qquad
\|f\|_{\mathrm{BMO}(Q)}=
\sup_{R\subseteq Q}\frac{1}{|R|}\int_R |f(x)-f_R|\,dx.
```

The supremum ranges over all axis-parallel subcubes of positive side length, including $Q$.

<a name="theorem-1"></a>

**Theorem 1 (Dimension-free John–Nirenberg inequality on cubes).** For every such $Q$, every $f\in\mathrm{BMO}(Q)$ of positive seminorm, and every $t>0$,

```math
\frac{\bigl|\{x\in Q:|f(x)-f_Q|>t\}\bigr|}{|Q|}
\le 2\exp\!\left(-\frac{c_{\mathrm{JN}}\,t}{\|f\|_{\mathrm{BMO}(Q)}}\right),
\qquad c_{\mathrm{JN}}=\frac{2^{-759}}{43e}.
```

<a name="theorem-2"></a>

**Theorem 2 (Three-set inequality for cubes).** Fix $0<M<\infty$. Suppose that $E,F,G$ are Lebesgue-measurable, $Q=E\sqcup F\sqcup G$, $|E|,|F|>0$, and $|G|\le M\min\{|E|,|F|\}$. Then some subcube $W\subseteq Q$ of positive volume, with sides parallel to those of $Q$, satisfies

```math
\min\{|E\cap W|,|F\cap W|\}\ge\sigma(M)|W|,
\qquad \sigma(M)=2^{-759}(1+M)^{-43}.
```

<a name="finite-termination"></a>

**Finite termination of Algorithm C (Theorem 5).** Under the hypotheses of Theorem 2, Algorithm C terminates after finitely many stages and returns a subcube $W\subseteq Q$ with $\min\{d_E(W),d_F(W)\}\ge\sigma(M)$.

In Lean, this means there is a stage budget $K$ for which `AlgorithmC.run M Q E F G K = some W`.

## Algorithm C

- **Input.** A cube $Q$, a measurable partition $Q=E\sqcup F\sqcup G$, and $M>0$ satisfying the hypotheses of Theorem 2. The Lean entry point also takes a stage budget $K\in\mathbb{N}$.
- **Output.** A subcube $W\subseteq Q$ with $\min\{d_E(W),d_F(W)\}\ge\sigma(M)$. The Lean entry point returns `some W` on success or `none` if no such cube is found within the budget.
- **Description.** [Research draft, §2.1 (pp. 2–3)](docs/john_nirenberg_dimension_independent.pdf#page=2) and [Figure 1 (p. 4)](docs/john_nirenberg_dimension_independent.pdf#page=4). [Lean entry point](CubeJohnNirenberg/Algorithm.lean)

## Verification

The project pins Lean and Mathlib to version 4.35.0. Run `lake build Challenge Solution` to build the statements and proofs. [Lean toolchain](lean-toolchain) · [Package configuration](lakefile.toml)

Compare the declarations in [Challenge.lean](Challenge.lean) with the draft statements below, then check that `lake comparator` accepts the proofs in [Solution.lean](Solution.lean).

| Draft result | Lean declaration |
| --- | --- |
| [Theorem 1, p. 1](docs/john_nirenberg_dimension_independent.pdf#page=1) | `CubeJohnNirenberg.theorem1` |
| [Theorem 2, p. 1](docs/john_nirenberg_dimension_independent.pdf#page=1) | `CubeJohnNirenberg.theorem4` |
| [Finite termination in Theorem 5, p. 3](docs/john_nirenberg_dimension_independent.pdf#page=3) | `CubeJohnNirenberg.algorithmC_terminates` |

The results of `lake comparator` can be checked through the GitHub workflow provided by this project as follows:

1. Open the “Actions” tab on GitHub and select the latest Lean CI run on `main`.
2. Click “Verify the Challenge against Solution”, then expand “Run Comparator with Lean, NanoDa, and con-ron”.
3. Check that the log reports acceptance by con-ron, NanoDa, and Lean, followed by `Your solution is okay!`.


Note: Here, we use the [“gold standard”](https://lean-lang.org/doc/reference/latest/ValidatingProofs/#validating-comparator) for validating proofs in Lean, and we refer readers to [“Challenges and External Checkers”](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#lake-comparator) for details on how it works.
