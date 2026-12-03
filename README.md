# The dimension-free John–Nirenberg inequality on cubes

This project formalizes **Theorem 1** (Dimension-free John–Nirenberg inequality on cubes), **Theorem 4** (Three-set inequality for cubes), and **finite termination of Algorithm C**. The statements and proofs come from three manuscripts.

> *The John–Nirenberg inequality on cubes and balls*, research draft, November 29, 2026. Theorems 1 and 4.
>
> *Cube selection on a 2,3,5,7 grid*. The three-set inequality and its proof.
>
> *Algorithm C. Selection of a subcube*. The subdivision rules, density tests, and search for the subcube.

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

<a name="theorem-4"></a>

**Theorem 4 (Three-set inequality for cubes).** Fix $0<M<\infty$. Suppose that $E,F,G$ are Lebesgue-measurable, $Q=E\sqcup F\sqcup G$, $|E|,|F|>0$, and $|G|\le M\min\{|E|,|F|\}$. Then some subcube $W\subseteq Q$ of positive volume, with sides parallel to those of $Q$, satisfies

```math
\min\{|E\cap W|,|F\cap W|\}\ge\sigma(M)|W|,
\qquad \sigma(M)=2^{-759}(1+M)^{-43}.
```

<a name="finite-termination"></a>

**Finite termination of Algorithm C.** Under the hypotheses of Theorem 4, there exist a finite stage budget $K$ and a cube $W$ for which `AlgorithmC.run M Q E F G K = some W`, $W\subseteq Q$, and $\min\{d_E(W),d_F(W)\}\ge\sigma(M)$.

Algorithm C uses exact volume comparisons. It tests $Q$, then tries stages $k=1,\ldots,K$. At each stage it first subdivides along all coordinates using the cycle $2,3,5,7$. For each eligible parent, it then tries every refinement obtained by dividing the first $k$ dyadic labels into three consecutive blocks in sorted order. The blocks receive the other three primes in increasing order, and the refinements use those primes in the original label order. The search returns the first cube meeting the two density bounds. [Algorithm C in Lean](CubeJohnNirenberg/Algorithm.lean) · [Algorithm C flowcharts (PDF)](docs/algorithm-c-flowchart.pdf)

The independent termination proof combines a second-moment estimate for the retained cubes with an energy estimate for the grouped rectangles. Theorem 4 extracts the returned cube and its certificate. Theorem 1 applies Theorem 4 to separated level sets and iterates the resulting tail inequality with $1+M=e^{1/43}$. [Second moment](CubeJohnNirenberg/SecondMoment.lean) · [Grouped energy](CubeJohnNirenberg/UpperEnergy.lean) · [Level-set argument](CubeJohnNirenberg/JohnNirenberg.lean) · [Public proofs](Solution.lean)

The project pins Lean and Mathlib to version 4.35.0. To build the statements and proofs locally, run `lake build Challenge Solution`. [Lean toolchain](lean-toolchain) · [Package configuration](lakefile.toml)

## Verification

To verify the correctness of the theorems in Lean, one only needs to check that the statements and definitions in [Challenge.lean](Challenge.lean) match [Theorem 1](#theorem-1), [Theorem 4](#theorem-4), and [finite termination of Algorithm C](#finite-termination) stated above, and confirm that `lake comparator` succeeds.

The results of `lake comparator` can be checked through the GitHub workflow provided by this project as follows:

1. Sign in to GitHub, open the “Actions” tab, then open the first workflow run listed there.
2. Click “Verify the Challenge against Solution”, then expand “Run Comparator with Lean, NanoDa, and con-ron”.
3. Check that the log (lines 198–203) reports acceptance by con-ron, NanoDa, and Lean, followed by `Your solution is okay!`.


Note: Here, we use the [“gold standard”](https://lean-lang.org/doc/reference/latest/ValidatingProofs/#validating-comparator) for validating proofs in Lean, and we refer readers to [“Challenges and External Checkers”](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#lake-comparator) for details on how it works.
