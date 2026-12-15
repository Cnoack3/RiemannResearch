# Fixed-fit adjacent-dilation cancellation

## Source

- Lean file: `RiemannResearch/RH/MixedPrimeCorrelationSeries.lean`
- Verification target: `//RiemannResearch/RH:MixedPrimeCorrelationSeries`
- Focused BuildBuddy verification:
  `https://app.buildbuddy.io/invocation/d6f84bff-dbec-4348-8baf-f55220823411`

## Kernel-checked declarations

- `fixedFitDilationPair` is the scalar pairing of the fixed finite fit
  `fixedTwoTrial B` with the `(m+1)`-st dilation of the mixed packet
  `ramanujanPacketHilbert q`.
- `fixed_fit_adjacent_telescoping` proves the exact translated-block identity
  [
  \sum_{j<N}(a_{M+j+1}-a_{M+j})=a_{M+N}-a_M.
  ]
- `fixed_fit_adjacent_tail_bound` proves that, when `q > 1` is mixed, there
  is `K >= 0` such that for every `M,N`,
  [
  \left|\sum_{j<N}(a_{M+j+1}-a_{M+j})\right|
  \le {K\lVert J_q\rVert\over M+N+1}
      +{K\lVert J_q\rVert\over M+1}.
  ]

The source contains a `#print axioms` guard. The theorem uses only
`propext`, `Classical.choice`, and `Quot.sound`.

## Mathematical status

This is an unconditional obstruction, not a proof of RH. A fixed-fit positive
lower bound for successive signed dilation numerators cannot accumulate on
late blocks: the complete translated-block sum is controlled by two
`O(1/m)` endpoints. Therefore the candidate block-gain route must use the
change of the fitted cutoff itself, or a different arithmetic mechanism.

## Moving-fit correction (December 15, 2026)

The same Lean file now kernel-checks the exact correction created by a moving
cutoff `B : ℕ → ℕ`:

- `adjacentDilationNumerator_eq` identifies the signed centered-residual
  numerator with `log 2` times a fixed-fit pairing increment.
- `fixedFitDilationPair_update` identifies the change from cutoff `B` to
  cutoff `L` with the signed pairing against the projection layer
  `(P_L - P_B) J_2`.
- `moving_fit_adjacent_telescoping` is the discrete Abel identity separating
  endpoint terms from fit-update terms.
- `moving_fit_projection_correction` substitutes the exact projection-layer
  formula.
- `moving_adjacent_numerator_identity` gives, for `1 < q` and
  `¬ IsPrimePow q`,
  [
  \\sum_{j<N} A_{B_{M+j},q,M+j}
  =
  \\log 2\\,(F_{B_{M+N},q,M+N}-F_{B_M,q,M})
  +\\sum_{j<N}\\langle D_{M+j+2}J_q,
    (P_{B_{M+j+1}}-P_{B_{M+j}})J_2\\rangle.
  ]

Focused Bazel/BuildBuddy verification:
`https://app.buildbuddy.io/invocation/f07c5c9f-09ae-4314-b053-732ba1ab01f8`.

This is an unconditional exact reduction, not an RH proof. The remaining
arithmetic obligation is now precise: prove a sufficiently strong signed lower
bound for the projection-layer sum (including the harmonic denominator in
`adjacent_dilation_block_gain`). Orthogonality controls the layer energies,
but does not determine their signs against the changing dilations.

<!--
+## Monotone-layer energy bound (December 15, 2026)

For a monotone cutoff sequence, define the newly captured layer
[
Delta_{M,j} =
  (P_{B(M+j+1)}-P_{B(M+j)})J_2.
]
The following additional declarations are kernel-checked:

- `moving_projection_layer_step` gives the exact one-step Pythagorean
  decomposition.
- `moving_projection_layer_energy` telescopes all layer energies while
  retaining the terminal residual:
  [
  sum_{j<N}|Delta_{M,j}|^2
  =|J_2-P_{B(M)}J_2|^2-|J_2-P_{B(M+N)}J_2|^2.
  ]
- `moving_projection_layer_energy_le_tail` bounds this by the initial
  unfitted tail (|P_MJ_2-P_{B(M)}J_2|^2), where (P_M) here denotes the
  full mixed-closure projection.
- `moving_projection_correction_sq_le_tail` combines the exact layer
  identity, the dilation norm and finite Cauchy--Schwarz:
  [
  left(sum_{j<N}langle D_{M+j+2}J_q,Delta_{M,j}angleight)^2
  le
  |J_q|^2left(sum_{j<N}(M+j+2)ight)
  |P_MJ_2-P_{B(M)}J_2|^2.
  ]

Focused Bazel/BuildBuddy verification:
`https://app.buildbuddy.io/invocation/9b597028-fa14-4daf-9709-27158e7c06bf`.

This identifies a quantitative limitation of the energy-only route. It gives
an absolute upper bound but no sign. To make the moving correction vanish on
a chosen family of blocks, it is sufficient to prove that the displayed
projection-tail energy is little-o of the reciprocal polynomial weight.
A positive lower bound for `adjacent_dilation_block_gain` still requires
genuine arithmetic phase information not supplied by Hilbert-space
orthogonality.
-->

## Monotone-layer energy bound (December 15, 2026)

For a monotone cutoff sequence, define the newly captured layer
\[
\Delta_{M,j} =
  (P_{B(M+j+1)}-P_{B(M+j)})J_2.
\]
The following additional declarations are kernel-checked:

- `moving_projection_layer_step` gives the exact one-step Pythagorean
  decomposition.
- `moving_projection_layer_energy` telescopes all layer energies while
  retaining the terminal residual:
  \[
  \sum_{j<N}\|\Delta_{M,j}\|^2
  =\|J_2-P_{B(M)}J_2\|^2-\|J_2-P_{B(M+N)}J_2\|^2.
  \]
- `moving_projection_layer_energy_le_tail` bounds this by the initial
  unfitted tail
  \(\|P_{\mathrm{mix}}J_2-P_{B(M)}J_2\|^2\), where
  \(P_{\mathrm{mix}}\) is the full mixed-closure projection.
- `moving_projection_correction_sq_le_tail` combines the exact layer
  identity, the dilation norm and finite Cauchy--Schwarz:
  \[
  \left(\sum_{j<N}\langle D_{M+j+2}J_q,\Delta_{M,j}\rangle\right)^2
  \le
  \|J_q\|^2\left(\sum_{j<N}(M+j+2)\right)
  \|P_{\mathrm{mix}}J_2-P_{B(M)}J_2\|^2.
  \]

Focused Bazel/BuildBuddy verification:
`https://app.buildbuddy.io/invocation/cec6be4f-4a68-4117-b20f-e969077cce54`.

This identifies a quantitative limitation of the energy-only route. It gives
an absolute upper bound but no sign. To make the moving correction vanish on
a chosen family of blocks, it is sufficient to prove that the displayed
projection-tail energy is little-o of the reciprocal polynomial weight.
A positive lower bound for `adjacent_dilation_block_gain` still requires
genuine arithmetic phase information not supplied by Hilbert-space
orthogonality.

## Moving fits, signed obstruction and exact compensation (December 15, 2026)

This extends the user-provided moving-fit argument and the projection identities above.
Lean module `RiemannResearch/RH/MovingAdjacentDilation.lean` in the
`PrimePowerSchur.CenteredMeanSnake` namespace. The [focused verification](https://app.buildbuddy.io/invocation/59543824-709c-4431-9335-a592adca100f) covers the named Lean results. The paper arguments below are separate.

### Finite bounds and limits in Lean

Fix a mixed $q>1$, meaning that at least two distinct primes divide $q$. Let $P_K$ project onto the
mixed packets with conductor at most $K$, $P_\infty$ onto their
closed span and $x=J_2-(\log 2)1$. Write
$$
 r_K=(I-P_K)x,\quad d_K=\|r_K\|^2,\quad
 R_K=(P_\infty-P_K)J_2,\quad
 E_M=\|R_{B(M)}\|^2,\quad Q=\|J_q\|.
$$
Here $B$ is nondecreasing and cofinal. The constant vector is
orthogonal to all mixed packets. Thus $r_K=R_K+r_\infty$, an orthogonal
sum, and $d_K=d_\infty+\|R_K\|^2$. In particular $E_M\to0$
unconditionally. The assertion $d_\infty=0$ is equivalent to RH.

Put $Y_m=(D_{m+2}-D_{m+1})J_q$, $A_m=\langle Y_m,r_{B(m)}\rangle$,
$U_m=\langle D_{m+1}J_q,r_{B(m)}\rangle$ and
$\Delta_m=(P_{B(m+1)}-P_{B(m)})J_2$. Every dilation here lies in the
mixed closure. Consequently
$$
 A_m=U_{m+1}-U_m+\langle D_{m+2}J_q,\Delta_m\rangle,\qquad
 |U_m|\le Q\sqrt{m+1}\sqrt{E_m}.
$$
The endpoint $U_m$ already includes the factor $\log 2$ of the
mean-one fit. The layers are orthogonal and
$\sum_{j<N}\|\Delta_{M+j}\|^2=E_M-E_{M+N}$.
Cauchy–Schwarz gives
$$
 \left|\sum_{j<N}\langle D_{M+j+2}J_q,\Delta_{M+j}\rangle\right|
 \le Q\sqrt{\frac{N(2M+N+3)}2}\sqrt{E_M-E_{M+N}}.
$$
For $N=M>0$, division by $M$ gives the requested factor
$\sqrt{(3M+3)/(2M)}$. The two endpoints divided by $M$
are $O_q(\sqrt{E_M/M})$. The exact weight sum also follows
by induction, with initial value zero and increment $M+N+2$.

For $S_N=\sum_{j<N}A_{M+j}$, uniformly over $0\le N\le M$,
$$
 |S_N| \le L_M :=
 Q\sqrt{E_M}\left(2\sqrt{2M+1}+\sqrt{M(3M+3)/2}\right)=o(M).
$$
Abel summation gives the equality
$$
 \sum_{j<N} A_{M+j}w_j=S_N w_N+
 \sum_{j<N} S_{j+1}(w_j-w_{j+1}).
$$
For nonnegative decreasing weights the absolute value is at most
$L_M w_0$. The divisor in a partial mean is the original $M$.
No claim about division by an arbitrarily short prefix length follows.

The key declarations are `mixedFitTail_step`, `mixedFitTail_tendsto`,
`moving_endpoint_le`, `moving_dilation_weight`, `moving_correction_bound`,
`moving_adjacent_prefix_bound`, `signed_prefix_abel`,
`signed_prefix_weight_bound`, `moving_adjacent_weighted_tendsto`,
`moving_adjacent_mean_tendsto` and `moving_adjacent_harmonic_tendsto`.

### Which lower bounds fail

The dilation parameter of `adjacent_dilation_block_gain` is $m+1$.
For $C>0$ with $|J_q(k)|\le C$, its majorant is
$$
 H_m=15C^2+\sum_{k=1}^{m+1}\frac{(J_q(k)-J_q(k-1))^2}{k}.
$$
This is `adjacentGainDenom`. It is positive and nondecreasing.
`moving_adjacent_gain_weight_tendsto` proves the third limit below.
For all three the convergence is uniform in $N\le M$.
$$
 \frac{S_N}{M}\to0,\qquad
 \sum_{j<N}\frac{A_{M+j}}{M+j+1}\to0,\qquad
 \frac{H_M}{M}\sum_{j<N}\frac{A_{M+j}}{H_{M+j}}\to0.
$$
Thus even a subsequence with a positive lower bound on the absolute
value of any displayed quantity is impossible. The same applies to the
projection correction alone by the finite bound and Abel. These
statements do not exclude a positive constant lower bound on
$\sum A_m/H_m$ without the prefactor, or a positive sum on every
block whose size decays to zero. They give no sign for an individual term.

By `ramanujanPacket_increment`, the increment is $-c_q(k)$.
`adjacentGainDenom_eq` gives the exact sum of the squares divided by $k$,
plus the stated remainder. The following **paper calculation** gives the scale.
If $\mathcal H_t=\sum_{j=1}^t1/j$, expanding the divisor formula gives
$$
 H_m-15C^2=\sum_{d,e\mid q}\mu(q/d)\mu(q/e)\gcd(d,e)\,
 \mathcal H_{\lfloor(m+1)/\operatorname{lcm}(d,e)\rfloor}.
$$
The coefficient of $\log(m+1)$ is
$\sum_{f\mid q}\varphi(f)(\sum_{f\mid d\mid q}\mu(q/d))^2=\varphi(q)$.
This proves $H_m=\varphi(q)\log(m+1)+O_{q,C}(1)$. In particular,
the third exclusion applies at order $M/\log M$.

### Squared scores and overlap

Assume $q(m+2)\le B(m+1)$ at every step. Enlarging to $B(m+1)$
can only increase the gain. `adjacent_score_le_gain`,
`adjacent_score_block_le` and `adjacent_scores_summable` give
$$
 0\le\frac{A_m^2}{H_m}
 \le d_{B(m)}-d_{B(m+1)}=E_m-E_{m+1},\qquad
 \sum_{j<N}\frac{A_{M+j}^2}{H_{M+j}}\le E_M-E_{M+N}.
$$
The inequality for the whole series is unconditional on such chains.
In particular a divergent absolute score series, a fixed positive
late-block mass, or disjoint block lower bounds with divergent sum are
impossible. Overshooting can make all tests zero. If
$B(m)\ge q(m+2)$, the whole direction is already fitted.

For the same covered chain `adjacent_weighted_sq_le` proves, for all real weights,
$$
 \left|\sum_{m=M}^{M+N-1}u_m A_m\right|^2\le
 (E_M-E_{M+N})\sum_{m=M}^{M+N-1}u_m^2 H_m.
$$
Choosing $u_m$ to be the sign of $A_m$ costs no additional factor.

**Paper consequences.** For any disjoint index blocks $I_k$ and real
weights $u_m$, Cauchy–Schwarz gives the precise energy test
$$
 \sum_k\frac{|\sum_{m\in I_k}u_m A_m|^2}
                  {\sum_{m\in I_k}u_m^2H_m}
 \le \sum_m A_m^2/H_m<\infty ,
$$
with zero terms for zero weights. One can replace each $A_m$ by
$|A_m|$ here. This is sharp for scalar data constrained only by the
score budget, by taking $A_m$ proportional to $u_mH_m$ on each block.
It is not an existence theorem for packet data. On dyadic blocks
$[M,2M)$ this yields
$\sum|A_m|=o(\sqrt{M\log M})$ and
$\sum|A_m|/H_m=o(\sqrt{M/\log M})$.
Persistent lower bounds of order $\sqrt M$ and
$\sqrt M/\log M$, respectively, are already impossible on every late
dyadic block since $\sum_k1/k$ diverges. A constant lower bound on
$\sum A_m/H_m$ survives the score test, as the scalar model
$A_m=H_m/(m+1)$ illustrates.

For overlapping tests, put $L_m=\max(B(m),q(m+2))$.
Each score is at most $\sum_{B(m)\le t<L_m}(d_t-d_{t+1})$.
If $v_m\ge0$ and $\sup_t\sum_{m:B(m)\le t<L_m}v_m\le D$,
summing with weights $v_m$ costs at most $D E_0$.
One cannot simply add the gains of arbitrarily overlapping windows.

### Compensation and RH

At step $K$ set $g_K=J_{K+1}$ for mixed $K+1$, zero otherwise,
and $z_K=(I-P_K)g_K$. The new space is the old one plus
$\mathbb R z_K$, orthogonally. Thus `mixedInnovation_gain` yields
$$
 d_K-d_{K+1}=\frac{\langle z_K,r_K\rangle^2}{\|z_K\|^2},
$$
with zero score for the zero direction. Each $d_K>0$. Dividing by
$d_K$ gives the exact fraction lost in this step. The finite product
of the retained fractions is $d_N/d_0$. The product tends to zero
exactly when the sum of the lost fractions diverges, since all fractions
are in $[0,1)$. Using the repository's proved natural approximation
equivalence, `riemannHypothesis_iff_mixedInnovation` gives
$$
 \mathrm{RH}\quad\Longleftrightarrow\quad
 \sum_{K\ge0}\frac{\langle z_K,r_K\rangle^2}{\|z_K\|^2 d_K}=\infty .
$$
This equivalence uses **all** conductors.

For mixed $q$, take $K+1=q(m+2)$. The divisor formula
$$
 D_b J_q=\sum_{\substack{d\mid b\\ \gcd(q,b/d)=1}}J_{qd}
$$
shows that the first dilation in $Y_m$ contributes exactly one new
packet and the second none. All other terms lie in the old mixed space.
Thus $(I-P_K)Y_m=z_K$ and
$$
 \frac{\langle Y_m,r_K\rangle^2}{\|z_K\|^2}=d_K-d_{K+1}.
$$
See `adjacent_residual_eq_innovation` and `adjacent_innovation_exact_gain`.
In particular the numerator is unchanged by residualizing and the
denominator is at most $\|Y_m\|^2\le H_m$.
For $q(m+1)\le B(m)<q(m+2)$, even if $K\ne B(m)$,
the same divisor argument gives $A_m=\langle J_{q(m+2)},r_{B(m)}\rangle$.
One must use the last cutoff $K$ above for the exact one-step formula.

**Paper extension to all mixed steps.** For a mixed integer $n$, take
two distinct prime divisors $p<r$. If $n>pr$, choose $q=pr$
and $m=n/q-2$. If $n=pr$, take $q=r$ and $m=p-2$.
Here the seed is prime. Both dilation factors $p,p-1$ are coprime
to $r$, so their pure $J_r$ terms cancel. The lower mixed terms are
already fitted at $n-1$. This realizes every nonzero term of the exact
criterion as a residualized adjacent contrast, with varying seeds.
The prime-seed argument uses the divisor identity directly. It does not
apply the mixed-seed theorem outside its hypotheses.

**A uniform floor on paper.** For mixed $n=K+1$, put $v(0)=0$ and
$$
 L_n(v)=-\frac1n\sum_{j\mid n}\mu(n/j)(v(j)-v(j-1)).
$$
Möbius inversion in the packet increment formula gives
$L_n(J_d)=\mathbf1_{n\mid d}\mu(d/n)$, read as zero when $n\nmid d$.
Hence $L_n(z_K)=1$. With $a_j=\mathbf1_{j\mid n}\mu(n/j)$,
the squared dual norm is
$$
 n^{-2}\sum_{j\ge1}j(j+1)(a_j-a_{j+1})^2
 \le 4n^{-2}\sum_{j\mid n}j^2\le4\zeta(2).
$$
Here the contributions of $a_j^2$ have weights
$2j(j+1)+2(j-1)j=4j^2$. Thus $\|z_K\|^2\ge1/(4\zeta(2))$.
At the matched cutoff the exact gain lies between $A_m^2/H_m$
and $4\zeta(2)A_m^2$. Residualization cannot create a singular
amplification through a vanishing innovation norm.

**Conditional research reduction.** For a fixed mixed seed on a covered
chain, `riemannHypothesis_of_adjacent_relative_scores` proves
$$
 \sum_m \frac{A_m^2}{H_m d_{B(m)}}=\infty\quad\Longrightarrow\quad\mathrm{RH}.
$$
Indeed $d_\infty>0$ would bound this series by $E_0/d_\infty$.
The same reasoning applies with the bounded-overlap weights above.
No converse is claimed for one seed.

**Open arithmetic target.** For example, take $B(m)=q(m+2)-1$.
It suffices to prove, for some $c>0$ and all sufficiently large $k$
(or on a set of $k$ with divergent reciprocal sum),
$$
 \sum_{m=2^k}^{2^{k+1}-1} A_m^2 \ge c\,d_{B(2^k)}.
$$
Indeed $H_m\ll_{q,C}k$ on that block and $d_{B(m)}\le d_{B(2^k)}$,
so the relative score is at least a constant times $1/k$.
This target survives the absolute budget precisely because the right
side can shrink. The stronger signed target
$|\sum A_m|\ge\sqrt{c\,2^k d_{B(2^k)}}$ would also suffice by
Cauchy–Schwarz. Neither target has been established. Replacing the
deficit by the capturable tail energy would lose the implication for RH.

### A stronger harmonic conclusion on paper

This section is an analytic proof, outside the Lean declarations. For
fixed mixed $q$ and **any** monotone $B$, including arbitrary overlap,
$$
 \sum_{M\le m<2M}|A_m|^2
 \ll_q \sqrt M\,\log^3(2M)\, E_M . \tag{1}
$$
It follows by dyadic summation that
$$
 \sum_{m\ge1}\frac{|A_m|}{m^\sigma}<\infty\quad(\sigma>3/4),
 \qquad
 \sum_{m\ge1}\frac{A_m^2}{m^\sigma}<\infty\quad(\sigma>1/2).
$$
In particular the harmonic series of numerators converges absolutely.
Convergence of individual dyadic sums to zero alone would not prove this.

**1. Mellin decay of the fixed packet.** Put $f(x)=J_q(\lfloor x\rfloor)$
on $x>0$. It is bounded and periodic with period $q$, and zero
on $(0,1)$. Integration against $dx/x^2$ realizes the Pareto norm
since a unit cell starting at $k\ge1$ has mass $1/(k(k+1))$.
The dilation is $D_n f(x)=n f(x/n)$. For $s=1/2+it$ put
$$
 F(t)=\int_0^\infty f(x)x^{-s-1}\,dx
     =s^{-1}\sum_{k\ge1} a_k k^{-s},\quad a_k=J_q(k)-J_q(k-1).
$$
The equality follows by integrating on cells and keeping the endpoint
until it tends to zero. The partial sums of $a_k$ are bounded.
We prove $|F(t)|\ll_q(1+|t|)^{-3/4}$.

Write $T=|t|\ge 2$. The series up to $\sqrt T$ costs $O_q(T^{1/4})$
by absolute values. Beyond $T^{3/2}$, partial summation costs
$O_q((1+T)(T^{3/2})^{-1/2})=O_q(T^{1/4})$.
On a dyadic interval of scale $X$ between those cutoffs, split by
residue class modulo $q$ so that $a_k$ is constant. Uniformly on
subintervals, the unweighted phase sum on each class is
$$
 \ll_q \sqrt T+X/\sqrt T.
$$
Here are details of this estimate. The successive phase increments
$-t\log(1+q/k)$ are monotone, of range $O_q(T/X)$, and successive
increments differ in magnitude by $\asymp_q T/X^2$ for $X\ge q$.
Take $\eta=\sqrt T/X\le 1$. The number within $\eta$ of
$2\pi\mathbb Z$ is $O_q((1+T/X)(1+\eta X^2/T))$.
The remaining indices split into $O_q(1+T/X)$ runs with increments in
one interval between adjacent multiples, at distance at least $\eta$
from both ends. Each run costs $O(1/\eta)$. Indeed, for phase values
$v_j$ of modulus one with $v_{j+1}=e^{i\theta_j}v_j$, telescope
$v_j=(v_j-v_{j+1})/(1-e^{i\theta_j})$. The reciprocal has endpoint
size and total variation $O(1/\eta)$ by the cotangent formula.
These estimates give the stated bound. Small $X<q$ is harmless by
the trivial estimate. Partial summation inserts $k^{-1/2}$ at cost
$O(X^{-1/2})$. The two resulting geometric sums over $X$ cost
$O_q(T^{1/4})$ together. Division by $|s|$ proves the decay.
For bounded $t$ use the integral directly.

**2. A bound for arbitrary linear combinations.** For $m\in[M,2M)$
write $n=m+1$. For $0\le u\le1$ and any interval $I$ of length
at most $2T$, expansion and integration give
$$
 \int_I\left|\sum_m b_m(n+u)^{-it}\right|^2dt
 \ll (T+M\log(2M))\sum_m |b_m|^2.
$$
Indeed an off-diagonal integral costs at most $O(M/|m-m'|)$.
Use $2|b_m b_{m'}|\le |b_m|^2+|b_{m'}|^2$ and sum the rows.

Under $x=e^v$, the Mellin transform here is the ordinary Fourier
transform of $e^{-v/2}f(e^v)$. By Plancherel the squared norm of
$\sum b_mY_m$ is the integral with measure $dt/(2\pi)$ of
$$
 |F(t)|^2\left|\sum_m b_m((n+1)^{1-s}-n^{1-s})\right|^2 .
$$
On $T\le |t|<2T$, $1\le T\le M$, use
$(1-s)\int_0^1(n+u)^{-s}du$ for the difference, Cauchy–Schwarz
in $u$, and the mean-square estimate with coefficients
$b_m(n+u)^{-1/2}$. The cost per band divided by $\sum|b_m|^2$
is $\ll_q T^{1/2}(T+M\log(2M))/M$. The band $|t|\le1$
satisfies the same bound with $T=1$. For $T>M$ separate the two
endpoints and use coefficients $b_m(n+u)^{1/2}$ at $u=0,1$.
The cost is $\ll_q M T^{-3/2}(T+M\log(2M))$.
Both dyadic sums are $O_q(\sqrt M\log(2M))$. By duality, for every $v$,
$$
 \sum_{M\le m<2M}|\langle Y_m,v\rangle|^2
 \ll_q \sqrt M\log(2M)\|v\|^2 . \tag{2}
$$

**3. Moving residuals.** We have
$A_m=\langle Y_m,R_{B(M)}-\sum_{M\le j<m}\Delta_j\rangle$.
Pad the block with zero layers to the next power of two. Each prefix
uses at most one interval per level in its binary partition. Apply
Cauchy–Schwarz to these terms and the initial vector, losing
$O(\log(2M))$. For each interval $I$ used at a given level, extend
its sum of squared pairings to all $m$ and apply (2) to
$v_I=\sum_{j\in I}\Delta_j$. The intervals at a level are disjoint,
so $\sum_I\|v_I\|^2\le E_M$ by orthogonality. The initial vector
has squared norm $E_M$. Summing over the $O(\log(2M))$ levels
proves (1). Since $E_M$ is bounded, Cauchy–Schwarz on each block gives
the two asserted convergence ranges. This proof requires no zero
distribution assumptions or experimental estimates.

### Sharper signed exclusions without coverage, on paper

For a dyadic $M=2^k$, let $e_M=E_M-E_{2M}$ and
$T_M=\max_{0\le N\le M}|S_N|$. For fixed $q$,
$$
 T_M\ll_q\sqrt{ME_M}+\sqrt{M(1+k)^3 e_M},
 \qquad
 \sum_{k\ge0}\frac{T_{2^k}^2}{2^k(1+k)^3}<\infty. \tag{3}
$$
In particular even without coverage a lower bound of order
$\sqrt M\log M$ for $T_M$, or $\sqrt M$ for the maximum
absolute signed prefix with weights $1/H_m$, is impossible on every
late dyadic block. For a single sequence of escaping dyadic blocks the
respective little-oh barriers are $\sqrt M\log^{3/2} M$ and
$\sqrt{M\log M}$. The distinction between persistent bounds and bounds
on sparse subsequences matters here.

For the proof let $X_m=D_{m+2}J_q$. For $n\asymp M,\ 1\le h\le M$,
$$
 \|D_{n+h}J_q-D_nJ_q\|^2\ll_q h(1+\log(M/h)).
$$
Indeed, write the difference as $h f(x/(n+h))+n(f(x/(n+h))-f(x/n))$ using the bounded step function $f$ above.
The first term has squared norm $O_q(h^2/M)$. The second is supported
on the union of $[jn,j(n+h))$ for $j\ge1$. Up to $j\le M/h$
these intervals have $dx/x^2$ mass at most $h/(jn^2)$ each.
The rest have total mass $O(h/M^2)$. Squaring and adding with a
factor two proves the estimate.

Approximate $X_m$ by its value at the left endpoint of each successive
dyadic subinterval of $[M,2M)$ containing $m$. This is an exact finite
telescoping expansion, starting at $X_M$ and ending at $X_m$.
At scale $h=M/2^\ell$ there are $M/h$ cells, each with a constant
change $v_I$ from the parent approximation. This change is either
zero or an increment of length $h$. Hence
$\sum_I\|v_I\|^2\ll_q M(1+\ell)$. For each cell choose signs making
all scalar products with $v_I$ nonnegative. Orthogonality gives
$$
 \sum_I\sum_{m\in I}|\langle v_I,\Delta_m\rangle|
 \le\left(\sum_I\|v_I\|^2\right)^{1/2}\sqrt{e_M}.
$$
The initial approximation costs $O_q(\sqrt{M e_M})$.
Summing scales and adding the two true endpoints proves the first
bound in (3). The second follows since $E_M$ is bounded and
$\sum_k e_{2^k}\le E_1$. Abel gives the claims for $1/H_m$.
