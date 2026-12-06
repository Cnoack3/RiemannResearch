# Burnol’s capacity, a determinantal process, and the sine kernel

## What the capacity measures

Let $C_*$ be the supremum of the normalized legal tail capacities. The
[Hardy range theorem](RH/BurnolNymanHardyRange.lean) gives
$$
 C_* = \|P_{\mathcal N}1\|^2
     = \prod_{\rho\in Z_+} q_\rho,\qquad
 q_\rho=\left|\frac{1-\rho}{\rho}\right|^{2m_\rho}.
$$
Here $Z_+$ contains every distinct nontrivial zero with
$\Re\rho>1/2$, including both signs of the ordinate, and $m_\rho$ is
its analytic multiplicity. The product converges and is strictly positive.
RH is equivalent to its value being one.

## A discrete gap with this exact probability

On the fixed set $Z_+$, select each site $\rho$ independently with
probability $p_\rho=1-q_\rho$. There is one site per distinct complex
zero. The exponent in $q_\rho$ accounts for its full order. This
grouping specifies the law whose trace and gap we compute.

The diagonal kernel $D(\rho,\sigma)=\mathbf 1_{\rho=\sigma}p_\rho$
defines a determinantal probability measure. Its expected total number of
selections is $\sum_\rho p_\rho<\infty$. The diagonal operator on
$\ell^2(Z_+)$ is therefore trace class. For every $w\in\mathbb C$
the spectral product is the limit of its finite matrix determinants,
$$
 F(w)=\det(I+wD)=\prod_{\rho\in Z_+}(1+w p_\rho).
$$
In particular
$$
 \mathbb P(X=\varnothing)=F(-1)=C_*,
 \qquad \mathrm{RH}\ \Longleftrightarrow\ C_*=1
              \ \Longleftrightarrow\ \sum_{\rho}p_\rho=0 .
$$
Selecting no site on a single draw gives no certificate of RH. In the
presence of a right zero the empty event still has strictly positive
probability, but its probability is strictly below one.

[BurnolDiagonalDPP](RH/BurnolDiagonalDPP.lean) constructs the probability
law, proves summability, and identifies the whole-space event by continuity
from above. The formal Fredholm determinant here uses the eigenvalue product
and limits of ordinary matrix determinants. It requires no general-purpose
operator determinant on arbitrary Hilbert spaces.

## The Hardy projection and the sine comparison

In Laplace coordinates $z=s-1/2$, write
$\Theta(z)=\mathcal B(z+1/2)$, where $\mathcal B$ is the normalized
Burnol product. The complementary evaluation vector at $z$ is
$h_z=(I-P_{U\mathcal N})k_z$, with $k_z(t)=e^{-\bar zt}$. For
$\Re z,\Re w>0$ the actual kernel is
$$
 \langle h_z,h_w\rangle
 =K_\Theta(z,w)
 =\frac{1-\Theta(z)\overline{\Theta(w)}}{z+\bar w}.
$$
All its finite Gram matrices are positive semidefinite. At any right zero
$\rho$, the row at $z=\rho-1/2$ equals the full Hardy row
$1/(z+\bar w)$, since $\Theta(z)=0$. At the distinguished
point $K_\Theta(1/2,1/2)=1-C_*$. RH makes $\Theta=1$ and kills the
entire kernel. A unit-intensity scaling of its interior diagonal would
therefore imply that RH fails. Positive semidefiniteness alone supplies no
point process on an arbitrarily chosen continuum of evaluation parameters.

Keep the same model-space formula and instead take the exponential inner
function $\Theta_0(z)=e^{-z}$. This is the Laplace multiplier for
translation by one time unit. Its complementary kernel is
$$
 K_0(z,w)=\int_0^1 e^{-(z+\bar w)t}\,dt.
$$
The integral supplies the diagonal and the boundary values at once.
At $z=2\pi ix,\ w=2\pi iy$ it equals
$$
 e^{-\pi i(x-y)}\frac{\sin\pi(x-y)}{\pi(x-y)}.
$$
The diagonal value is one. The phases cancel in every finite determinant,
giving the unit-intensity bulk sine correlation determinants. On a bounded
interval $J$, the classical sine-process gap is
$\det(I-\mathbf 1_J K_{\sin}\mathbf 1_J)$.
[BurnolModelKernel](RH/BurnolModelKernel.lean) proves the interior Gram
identity, its RH criterion, the boundary integral identity for the unit
delay and its finite determinants.

The arithmetic process samples right zeros from a fixed set. The sine
process models unfolded positions on the real line. The comparisons above
supply neither a sine limit for actual zeta ordinates nor an estimate
forcing the grouped trace to vanish. Establishing the latter would prove RH.

## Selected declarations

| Declaration | Conclusion |
| --- | --- |
| `capacity_eq_product`, `physical_hardy_range` | Capacity and the full physical Mellin range |
| `law_isDPP`, `whole_gap` | A probability law and its exact probability of selecting no zero |
| `fredholm_hasProd`, `finite_dets_tendsto_fredholm`, `fredholm_neg_one` | Complex spectral product, determinant convergence and value at the gap parameter |
| `whole_gap_eq_one_iff_RH`, `trace_zero_iff_RH` | Two equivalent RH conditions |
| `residual_inner`, `kernel_posSemidef`, `anchor_defect` | Two-variable formula, Gram positivity and the distinguished diagonal |
| `residual_inner_at_rightZero` | The full Cauchy row at an actual right zero |
| `kernel_zero_iff_RH`, `no_unit_diagonal_limit_of_RH` | Vanishing of the actual kernel and exclusion of unit intensity under RH |
| `delayGram_eq_model`, `delay_boundary`, `delay_boundary_det` | Unit delay and its exact boundary sine determinants |

## Sources

- J.-F. Burnol, [A note on Nyman’s equivalent formulation of the Riemann Hypothesis](https://arxiv.org/abs/math/9910055), Theorem 1.2 and Lemma 2.4.
- R. Lyons, [Determinantal probability measures](https://arxiv.org/abs/math/0204325), on discrete determinantal laws.
- A. Baranov, [Stability of bases and frames of reproducing kernels in model spaces](https://doi.org/10.5802/aif.2165), on the model-space setting.
- B. Fahs and I. Krasovsky, [Sine-kernel determinant on two large intervals](https://doi.org/10.1002/cpa.22147), on sine-process gaps in the GUE bulk limit.
- J. Arias de Reyna and B. Rodgers, [On convergence of points to limiting processes, with an application to zeta zeros](https://arxiv.org/abs/2311.13441), on equivalent formulations of the GUE hypothesis for ordinates.
