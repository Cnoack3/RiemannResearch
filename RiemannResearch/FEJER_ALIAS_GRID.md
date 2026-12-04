# Fejér alias cells remove the diameter mesh restriction

This extends the finite collision resolution at
[December 3 commit c26e6005](https://github.com/Cnoack3/RiemannResearch/commit/c26e6005f8370ca58b1cceea875b00f356b218d1).
The quadrature estimate below is unconditional and counts analytic
multiplicities. The cofinal strict arithmetic certificate remains open.

## Exact energy and collision identities

Index the zeros with `0 < Im ρ ≤ T` by their analytic occurrences. Write
`N = Ncount 0 T`, `t_i = copyOrdinate T i`, and `d_ij = t_i - t_j`.
Different indices can have the same complex zero or the same ordinate.
Set

\[
w(d)=\frac4{4+d^2},\qquad
P_T(u)=\sum_{i,j}w(d_{ij})\cos(ud_{ij}),
\]

\[
W=R\log T,\quad h=W/M,\quad
G=\frac1{M^2}\sum_{a,b=0}^{M-1}P_T((a-b)h),\quad
E=\sum_{i,j}w(d_{ij})\operatorname{sinc}^2(Wd_{ij}/2).
\]

Here `T > 1`, `R > 0`, and `M` is a positive integer. The repository's exact
continuous normalization is

\[
E=\frac{T\log T}{2\pi}\operatorname{fejerFormFactor}(T,R).
\]

The existing regrouping theorem gives

\[
\Delta:=G-E=\sum_{i,j}w(d_{ij})
 \left[K_M(hd_{ij}/2)-\operatorname{sinc}^2(Wd_{ij}/2)\right]\ge0.
\]

The summand is nonnegative by the exact identity
`sinc²(Mx) = gridKernel(M,x) sinc²(x)`. At a tied ordinate, `d=0`, both
kernels are exactly one and the surplus is exactly zero.

For the collision decomposition, let

\[
A_T=\sum_{\rho}m_\rho^2,\qquad
C_T=\sum_{\tau}\left(\sum_{\rho:\,\Im\rho=\tau}m_\rho\right)^2,
\qquad K_T=C_T-A_T.
\]

Thus `A_T = analyticPairCount T` and `K_T = distinctZeroCollision T`.
The complete equality is

\[
G-A_T=K_T+S_T(R)+\Delta,
\]

where `S_T(R)` is the finite sum of continuous kernel terms over
different ordinates. All three terms on the right are nonnegative.

## Alias partition

Assign every difference to one half-open cell by

\[
k(d)=\left\lfloor\frac{hd}{2\pi}+\frac12\right\rfloor,\qquad
r(d)=d-\frac{2\pi k(d)}h.
\]

Then

\[
-\pi/h\le r(d)<\pi/h.
\]

The grid kernel has period `π`, so

\[
K_M(hd/2)=K_M(hr/2).
\]

The endpoint convention makes the partition disjoint, while all estimates
hold at both closed endpoints. This construction works for every `h > 0`,
including `M = 1`; no comparison between `M` and the ordinate diameter occurs.

## Central cell

For `k=0`, write `x=hd/2`, so `|x|≤π/2`. Jordan's inequality and the existing
quadratic sinc-defect estimate supply, respectively,

\[
\operatorname{sinc}x\ge\frac2\pi,\qquad
1-\operatorname{sinc}^2x\le\frac{x^2}{3}.
\]

The exact subdivision identity implies

\[
M^2x^2K_M(x)\le\frac{\pi^2}{4},\qquad
K_M(x)-\operatorname{sinc}^2(Mx)\le\frac{\pi^2}{12M^2}.
\]

The proof treats `x=0` directly. Consequently,

\[
\boxed{\Delta_{\mathrm{central}}
 \le\frac{\pi^2}{12M^2}P_T(0).}
\]

## Every noncentral cell

For `k≠0`, the reduced residual satisfies

\[
|d|\ge\frac{(2|k|-1)\pi}{h}\ge\frac{|k|\pi}{h},\qquad
w(d)\le\frac{4h^2}{\pi^2k^2}.
\]

The kernel bounds on the residual are

\[
0\le K_M(hr/2)\le1,\qquad
W^2r^2K_M(hr/2)\le\pi^2.
\]

For `r≠0`, these give the requested minimum envelope
`K_M(hr/2) ≤ min(1, π²/(W²r²))`. At `r=0`, use the exact value one.
This distinction matters at noncentral alias centers.

Suppose `W≥1`. The two inequalities imply

\[
(4+r^2)K_M(hr/2)\le4+\pi^2,
\quad
K_M(hr/2)\le\left(1+\frac{\pi^2}{4}\right)w(r).
\]

Let `L_T` be a uniform Cauchy row bound:

\[
\sum_jw(y-t_j)\le L_T\qquad\text{for every real }y.
\]

For fixed `i,k`, choose `y=t_i-2πk/h`. Dropping the cell restriction
from the resulting nonnegative Cauchy sum shows

\[
\sum_{j:\,k(d_{ij})=k}K_M(hr_{ij}/2)
 \le\left(1+\frac{\pi^2}{4}\right)L_T.
\]

This is the bound for each cell before multiplication by its Cauchy factor.
The existing `MontgomeryLocalMass.exists_actual_cauchy_row_bound` provides
`L_T=C_row log(T+3)` uniformly in the center, counting every analytic occurrence.
Its proved unit-cell occupancy argument is the local zero-count input.

## Summing aliases with explicit constants

For the Lean proof, reuse the existing envelope

\[
H(k)=\frac8{(1+|k|)^2},\qquad
\sum_{k\in\mathbb Z}H(k)\le32.
\]

For a nonzero integer `k`, `1/k²≤H(k)/2`. Sum over the finite image of the
alias map and interchange the finite occurrence sums. This proves

\[
\boxed{0\le\Delta\le
\frac{N L_T}{M^2}\left[
\frac{\pi^2}{12}+\frac{16(4+\pi^2)}{\pi^2}W^2\right].}
\]

This constant is deliberately conservative. It uses only the already proved
envelope estimate, rather than needing the exact Basel sum as a new dependency.
The explicit numerical factor is separate from the local-count constant
`C_row`, whose existence is proved by the existing repository provider.

With

\[
C_*:=\frac{\pi^2}{12}+16+\frac{64}{\pi^2},
\]

the condition `W≥1` gives

\[
\Delta\le C_*C_{\rm row}
 \frac{N\log(T+3)W^2}{M^2}.
\]

For `T≥9`, `log(T+3)≤2log T`. In particular this proves the requested
`O(N log T (1+W²)/M²)` estimate, uniformly in `M` and `W≥1`, and in fact
the displayed stronger `W²` version.

## Sufficient mesh and collision unit interval

Take `C=2C_*C_row`. For any `ε>0` and `T≥9`, it is sufficient that

\[
\boxed{M\ge W\sqrt{\frac{C N\log T}{\varepsilon}}.}
\]

A positive integer ceiling, enlarged by one if needed, gives a concrete
finite mesh. The `2M−1` signed frequencies of the arithmetic grid then have
absolute surplus at most `ε`. No condition `M≥WT/2` remains.

For comparison, the existing upper count `N=O(T log T)` makes this sufficient
mesh `O(W sqrt(T) log T / sqrt(ε))`. At fixed `ε`, its ratio to the former
diameter scale `WT` is `O(log T / sqrt(T))`. This is a sufficient scale,
without a claim of optimality.

The inverse-gap budget already proved in `MontgomeryFejerResolution` is

\[
B_T=\sum_{i,j:\,d_{ij}\ne0}
 \frac{4w(d_{ij})}{(\log T\,d_{ij})^2},\qquad
0\le S_T(R)\le B_T/R^2.
\]

If

\[
R\ge\sqrt{2(B_T+1)},\qquad
M\ge W\sqrt{2C N\log T},
\]

then `S_T(R)<1/2` and `Δ≤1/2`. The radius condition also implies `W≥1`
for `T≥9`. The exact energy identity therefore yields

\[
\boxed{K_T\le G-A_T<K_T+1.}
\]

There is no additional large-height requirement of the form `T>D`.
The radius still involves the finite inverse-gap budget `B_T`; this result
does not establish a useful uniform bound on that budget as the height grows.

## Averaging the physical bandwidth

Write \(\Delta(v,M)\) for the same signed surplus at radius \(v/\log T\).
For \(W\ge1\) and \(D=\pi M/(2W)\), every pair with \(|d|\le D\) stays
in the closed central half-period throughout \(v\in[W,2W]\). For the other
pairs the phase interval has length \(s=W|d|/(2M)>\pi/4\). The cosine
expansion gives the exact period integral \(\pi/M\). Positivity bounds the
integral on a length-\(s\) interval by \(\lceil s/\pi\rceil\pi/M\le5s/M\).

Every unit interval contains at most \(5L_T/4\) indexed occurrences.
For \(D\ge1\), the two unit shells at distances \((a,a+1]\), \(a=D+n\),
have combined weight at most
\(10L_T/a^2\le20L_T(1/a-1/(a+1))\). Their sum is at most \(20L_T/D\).
For \(D<1\) the full row bounds the tail by \(L_T\). The exact ordered-pair
expansion therefore gives

\[
\frac1W\int_W^{2W}\Delta(v,M)\,dv
\le \frac{N L_T}{M^2}\left(\frac{\pi^2}{12}+\frac{200}{\pi}W\right).
\]

The continuous surplus attains its minimum on the closed interval. At
\(T\ge9\), the local-count provider thus gives an absolute constant \(C\)
for which \(M\ge\sqrt{C N\log(T)\,W/\varepsilon}\) suffices at a selected
bandwidth. When \(W=R\log T\), every candidate radius is at least \(R\).
With \(R\ge\sqrt{2(B_T+1)}\) and \(\varepsilon=1/2\), the selected grid
energy minus \(A_T\) lies in \([K_T,K_T+1)\).

### Finite rational bandwidths

The cosine expansion, the integral representation
\(\operatorname{sinc}x=\int_0^1\cos(sx)\,ds\), and \(w(d)|d|\le1\) give
\[
|\Delta(u,M)-\Delta(v,M)|\le 2N^2|u-v|.
\]
For every positive integer \(q\), the integer numerators in
\([\lceil qW\rceil,\lfloor2qW\rfloor]\) give a \(1/q\)-net inside the
closed bandwidth interval. This also covers irrational endpoints. Rounding
a witness costs at most \(2N^2/q\) in absolute surplus. For a tolerance
\(\varepsilon+\eta\), reserve \(\varepsilon\) for the mean bound and take
\(q\ge2N^2/\eta\), \(q\ge1\). Taking a quarter unit for each error yields
the finite rational collision theorem with \(M\ge\sqrt{4CN\log(T)\,W}\)
and \(q\ge8N^2\). The rational quantity is the physical bandwidth \(k/q\).
The associated radius is \(k/(q\log T)\).

The cofinal strict inequality \(G_{T,R,M}<A_T+2\) remains open.

## What remains open

The interval identifies the integer `K_T`. It does not establish `K_T=0`.
An off-line zero and its reflected partner contribute at least two to
`K_T` once included. Mesh refinement leaves this tied-ordinate contribution
unchanged.

The existing `cofinal_fejerArithmeticGrid_lt_two_iff_RH` still identifies

\[
\forall H\;\exists T\ge H, R>0,M>0:
\quad G_{T,R,M}<A_T+2
\]

with RH. Finding arithmetic tap estimates that force this strict absolute
threshold remains **Open**. A strict continuous margin can be transferred
through the new mesh bound, but the margin is an explicit hypothesis. This
margin-transfer corollary is a **conditional research reduction** with the
strict continuous arithmetic margin still **Open**.
No RH, simplicity, GUE, PCC, or HMH assumption is used in the alias estimate.

## Formal declarations

- `FejerFrequencyGrid.lean`: half-period sinc bound, period-`π` identity,
  central surplus, and residual-coordinate kernel envelope.
- `FejerAliasCells.lean`: alias geometry, weighted cell estimates, finite
  envelope summation, and `grid_surplus_sum_le` for any finite ordinate family.
- `MontgomeryFejerAliasGrid.lean`: actual analytic-occurrence specialization,
  unconditional local-count provider, square-root mesh, and collision-unit interval.

Source of the alias-cell argument: user-provided continuation, December 3,
2026. The local-count input and continuous collision identities are linked
through the imported proved repository declarations. Publication requires
the managed full-project Bazel/BuildBuddy checkpoint.
