# The dimension-free John–Nirenberg inequality on cubes

This project formalizes Theorems 1 and 2 and the finite-termination conclusion of Theorem 8 in Xinyuan Xie’s revised manuscript *The John–Nirenberg inequality is dimension-free*. [Revised manuscript (PDF)](https://xinyuanxie-hub.github.io/papers/john_nirenberg_dimension_independent_revised.pdf) · [Repository copy (PDF)](docs/john_nirenberg_dimension_independent_revised.pdf)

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

**Theorem 1 (Selection of a subcube).** Fix $0<M<\infty$. Suppose that $E,F,G$ are Lebesgue-measurable, $Q=E\sqcup F\sqcup G$, $|E|,|F|>0$, and $|G|\le M\min\{|E|,|F|\}$. Then some subcube $W\subseteq Q$ of positive volume, with sides parallel to those of $Q$, satisfies

```math
\min\{|E\cap W|,|F\cap W|\}\ge\sigma(M)|W|,
\qquad \sigma(M)=2^{-759}(1+M)^{-43}.
```

<a name="theorem-2"></a>

**Theorem 2 (Dimension-free John–Nirenberg inequality on cubes).** For every such $Q$, every $f\in\mathrm{BMO}(Q)$ of positive seminorm, and every $t>0$,

```math
\frac{\bigl|\{x\in Q:|f(x)-f_Q|>t\}\bigr|}{|Q|}
\le 2\exp\!\left(-\frac{c\,t}{\|f\|_{\mathrm{BMO}(Q)}}\right),
\qquad c=\frac{2^{-759}}{43e}.
```

<a name="finite-termination"></a>

**Finite termination of Algorithm C (Theorem 8).** Under the hypotheses of Theorem 1, Algorithm C terminates after finitely many stages and returns a subcube $W\subseteq Q$ with $\min\{d_E(W),d_F(W)\}\ge\sigma(M)$.

In Lean, this means there is a stage budget $K$ for which `AlgorithmC.run M Q E F G K = some W`.

**Remark.** We formalize the finite termination of Algorithm C, but do not formalize the explicit bound $K_*$ given in Theorem 8 of the manuscript.

## Algorithm C

- **Input.** A cube $Q$, a measurable partition $Q=E\sqcup F\sqcup G$, and $M>0$ satisfying the hypotheses of Theorem 1. The Lean entry point also takes a stage budget $K\in\mathbb{N}$.
- **Output.** A subcube $W\subseteq Q$ with $\min\{d_E(W),d_F(W)\}\ge\sigma(M)$. The Lean entry point returns `some W` on success or `none` if no such cube is found within the budget.
- **Description.** [Revised manuscript, §2.1 (p. 4)](https://xinyuanxie-hub.github.io/papers/john_nirenberg_dimension_independent_revised.pdf#page=4) and [Figure 1 (p. 5)](https://xinyuanxie-hub.github.io/papers/john_nirenberg_dimension_independent_revised.pdf#page=5). [Lean entry point](CubeJohnNirenberg/Algorithm.lean)

## Verification

The project pins Lean and Mathlib to version 4.35.0. Run `lake build Challenge Solution` to build the statements and proofs. [Lean toolchain](lean-toolchain) · [Package configuration](lakefile.toml)

Compare the declarations in [Challenge.lean](Challenge.lean) with the manuscript statements linked below, then check that `lake comparator` accepts the proofs in [Solution.lean](Solution.lean).

| Manuscript result | Lean declaration |
| --- | --- |
| [Theorem 1, p. 2](https://xinyuanxie-hub.github.io/papers/john_nirenberg_dimension_independent_revised.pdf#page=2) | `CubeJohnNirenberg.cube_selection` |
| [Theorem 2, p. 2](https://xinyuanxie-hub.github.io/papers/john_nirenberg_dimension_independent_revised.pdf#page=2) | `CubeJohnNirenberg.john_nirenberg` |
| [Finite termination in Theorem 8, p. 4](https://xinyuanxie-hub.github.io/papers/john_nirenberg_dimension_independent_revised.pdf#page=4) | `CubeJohnNirenberg.algorithmC_terminates` |

The results of `lake comparator` can be checked through the GitHub workflow provided by this project as follows:

1. Open the “Actions” tab on GitHub and select the latest Lean CI run on `main`.
2. Click “Verify the Challenge against Solution”, then expand “Run Comparator with Lean, NanoDa, and con-ron”.
3. Check that the log reports acceptance by con-ron, NanoDa, and Lean, followed by `Your solution is okay!`.


Note: Here, we use the [“gold standard”](https://lean-lang.org/doc/reference/latest/ValidatingProofs/#validating-comparator) for validating proofs in Lean, and we refer readers to [“Challenges and External Checkers”](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#lake-comparator) for details on how it works.

## References

The [original draft](https://github.com/XinyuanXie-hub/CubeJohnNirenberg/blob/d6436b287df8c88df735b2ae53d2067fbdb1c14f/docs/john_nirenberg_dimension_independent.pdf) was first made publicly available in this repository on December 3, 2026, at 09:43:08 UTC.

For citation, one may refer to the revised version on arXiv.

> Xinyuan Xie. *The John–Nirenberg inequality is dimension-free*. [arXiv:2612.49131](https://arxiv.org/abs/2612.49131), 2026.
