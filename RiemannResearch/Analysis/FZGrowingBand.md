# Fourier cutoffs for signed zeta ordinates

References: Ford–Zaharescu [Theorems 1, 4, 7](https://arxiv.org/abs/math/0405459);
Ford–Soundararajan–Zaharescu [Theorems 1–2 and Conjecture 1](https://arxiv.org/abs/0805.2745).

## Verified interfaces

Use the namespace RiemannResearch.Analysis.FZInterval.GrowingBand. For $a=2\pi|\alpha|>0$ take either
$u_j=\pm 2\pi\alpha(j+1)$. The sign can be chosen separately at each index but the
frequency sequence is fixed as $T$ varies. Write $D_T(j)$ for ordinateMode minus
mainMode at $u_j$. This is the actual multiplicity-weighted reading with its
arithmetic limit subtracted. Under Mathlib RH, growing proves
$$
 \sum_{0\le j<N(T)} |D_T(j)|\to0,\qquad
 aN(T)\le2\log T-4\log\log T-w(T),\quad w(T)\to\infty.
$$
The inequality is required only eventually. The conclusion does not require
that the cutoff increase monotonically or even diverge. Apply the theorem twice
for the two sides of the Fourier series. The zero mode cancels identically.

The proof uses a summable envelope measured from the first frequency and a
second geometric term measured backwards from the cutoff. The total second
term is at most $C_a e^{-w(T)/2}/(1-e^{-a/4})$. The first uses dominated
convergence with clipping. uniform_weights permits arbitrary complex weights
of modulus at most one on this entire range. For instance choose the phases
of a Dirichlet projection. Translations and interval endpoints can vary with
height. For a fixed Schwartz window with Fourier support in $[-1,1]$ the
periodization at width $h$ has coefficients $h\widehat\psi(hj)$ times a phase.
Thus the error is $o(h)$ uniformly if $1/h\le N(T)$, by scaling the weights.
The periodization calculation is an informal application.

## Sharp interval obstruction

For a Selberg polynomial of degree $J>N$, split its signed discrepancy at
$N$. The lower block is uniformly negligible. The exact high block is
$\sum_{N\le j<J} c_{j+1}D_T(j)$. The formal outer_cost inequality implies
$$
 \left|\sum_{N\le j<J}c_{j+1}D_T(j)\right|^2
 \le \frac{J-N}{(N+1)^2}\sum_{N\le j<J}|D_T(j)|^2
$$
when $|c_k|\le1/k$. Hence for $N\sim 2\log T/a$ and $J=\lfloor A\log T\rfloor$
with fixed $A>2/a$, a sufficient independent estimate is
$\sum_{N\le j<J}|D_T(j)|^2=o(\log T)$ for every such $A$.
This allows exceptional large modes. Applying both signs in the published
Selberg bracket argument leaves an error of size $O(1/A)$ from the constant
coefficient after height normalization. The bounded limiting density costs
$O(1/J)$ in the bracket. Take the height limit before sending $A$ to infinity.
The high-block estimate and the construction of the brackets are not proved here.
No conclusion of sharp-interval convergence is assumed.

FZExactRH and FZMovingTests contain the continuous interpolation results and
the uniform absolutely continuous test theorem with its profile and discrepancy
inputs. Smooth interpolation on a punctured circle and the multidimensional
convex translated-set argument remain separate from these Lean statements.
