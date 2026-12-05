# The signed prime-row contour criterion in arithmetic form

The test below uses finite Dirichlet sums on two integration segments. It includes a condition on the modulus of the same finite sums that checks whether the upper edge is regular. The zeros enter the proof of the equivalence. **The remaining problem is to establish the signed upper bounds at unbounded heights.**

For a positive row count $n$ set $m=n^3$ and $Q=p_{3nm}$. Use the first $3nm$ primes in order. The middle third $C_j$ of row $j=0,\ldots,n-1$ consists of the primes with one-based indices $3jm+m+1$ through $3jm+2m$. Set
$$
K_j(s)=\frac1m\sum_{p\in C_j}\cosh((s-\tfrac12)\log p), \qquad
Z_Q(s)=\sum_{d=1}^Q d^{-s}+\frac{Q^{1-s}}{s-1}.
$$
In the logarithmic derivative of the [completed function](https://dlmf.nist.gov/25.4.E4), replace the zeta factor with $Z_Q$. The resulting integrand uses
$$
G_Q(s)=\frac1s+\frac1{s-1}-\frac{\log\pi}{2}
 +\frac12\frac{\Gamma'(s/2)}{\Gamma(s/2)}+\frac{Z_Q'(s)}{Z_Q(s)}.
$$
For a rational $H\ge1$ the signed reading is
$$
D_j(H,n)=\frac1\pi\left(\int_0^H \Re[K_j(2+it)G_Q(2+it)]\,dt
-\int_{1/2}^2 \Im[K_j(\sigma+iH)G_Q(\sigma+iH)]\,d\sigma\right).
$$

## The two inequalities

For arbitrarily large **fixed rational heights** $H\ge1$, seek a number $\delta_H>0$ and a finite number $B_H$. Require that for arbitrarily large $n$ both inequalities hold for that same $n$,
$$
\min_{1/2\le\sigma\le2}|Z_Q(\sigma+iH)|\ge\delta_H, \qquad
\max_{0\le j<n}D_j(H,n)\le B_H.
$$
This statement is equivalent to RH. The height, constants and subsequence of row counts can be selected afresh beyond each requested height. At a selected height the same constants work for all its chosen row counts. The second inequality is one-sided and uses the sign of the difference of integrals. It is the unresolved estimate. The first inequality already holds eventually at each fixed regular height.

## Why the finite sums work

1. Uniform convergence of $Z_Q$ on the half-top segment gives the first inequality eventually when $H$ is regular. Conversely, if $H$ is a zero ordinate, reflection puts a zero on the segment. Pointwise convergence there excludes a positive lower bound on any unbounded sequence. The right vertical segment is always zero-free for $\zeta$. Its finite approximants are nonzero there for sufficiently large $Q$.
2. Replace $G_Q$ by $\xi'/\xi$ and write $B_j(H,n)$ for the resulting exact reading. The weighted argument principle counts the zeros through $H$ with analytic multiplicity. Folding the rectangle by the functional equation gives exactly the two displayed terms and the factor $1/\pi$. Thus $B_j(H,n)=\sum_{0<\gamma\le H}m_\rho\Re K_j(\rho)$ over distinct nontrivial zeros.
3. On the two compact segments at a fixed regular height, [Euler summation](https://dlmf.nist.gov/25.2.E8) bounds the error in the zeta logarithmic derivative by $O_H((1+\log Q)Q^{-\sigma})$, with $\sigma=\Re s$. The row kernel has modulus at most $Q^{\sigma-1/2}$. Multiplying first preserves the cancellation of the variable exponent. Consequently $\max_j |D_j(H,n)-B_j(H,n)|=O_H((1+\log Q)/\sqrt Q)$ for all sufficiently large $n$. The error concerns the approximation of the signed contour. An upper bound for the contour itself requires an additional argument.
4. If every zero in this prefix is critical, $|B_j(H,n)|\le N(H)$ for all rows. If even one zero in this prefix is off the line, simultaneous phase alignment and the prime number theorem give a row in every sufficiently large array whose signed reading diverges with $n$. The approximation error tends to zero. This is the [fixed-height signed contour theorem](../Analysis/ReflectedFixedRowContour.lean). Applying it to unbounded heights accounts for every positive-height zero.

**Scope.** The two integrals are exact real integrals. The Dirichlet expressions in the integrands are finite, and the gamma factor is explicit. A floating-point evaluation at a single size would still need enclosures for quadrature and roundoff. The theorem makes no claim about a computable constant uniform in $H$. No sampled probability law or spacing hypothesis is needed.

## Lean sources

- [The exact weighted rectangle and two-edge identity](../Analysis/ReflectedXiRowContour.lean).
- [The corrected finite Dirichlet sum and derivative errors](../Analysis/EulerCorrectedZeta.lean).
- [Compact quotient estimates](../Analysis/EulerCorrectedQuotient.lean).
- [The bound on the row kernel and cancellation of the variable powers](../Analysis/XiRowKernelBounds.lean).
- [Arithmetic characterization of regular heights](../Analysis/EulerRegularRowHeight.lean).
- [Uniform row error and RH equivalence](../Analysis/EulerTwoEdgeRowContour.lean).
- [The original signed contour note](ReflectedRowContour.md) and [the interactive illustration](https://prime-zero-airy-atlas.dreamymeter1.chatgpt.site/reflected-row-contour).
