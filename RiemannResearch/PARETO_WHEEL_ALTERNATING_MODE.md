# One alternating Fourier mode for the gap-two covariance

This is the analytic follow-up recorded as **Mixed Research paper 2287**
under TP-02, paper 221. It uses the prime bits from
[ParetoWheelCovariance.lean](Analysis/ParetoWheelCovariance.lean).
The argument below is on paper. The off-diagonal estimate and obstruction
are outside the Lean file’s verified scope. See also the
[companion estimate](THEOREM_CATALOG_PARETO_WHEEL_COVARIANCE.md)
for the multiplicative large sieve and the version with fewer than
a logarithmic fraction of the modes removed. The sole additional AP
input needed here follows by averaging the GRH character estimate
cited there and using partial summation.

## Result

Take L=log X, H=2⌊L/32⌋, W=∏_{p≤H}p and let Q range uniformly over multiples of W in [U,V]=[X/H,(1+L⁻⁴)X/H]. Use H fixed for this whole average, even if some classes are shorter. Set I=(X,2X], P_j(n)=1_prime(n+j), f_j(x)=1/log(x+j), j=0,2. Write e(t)=exp(2πit) and
 Z_{j,a}(r)=Σ_{n∈I,n≡a mod Q} P_j(n)e(rn/(QH)),
 T_r(Q)=H⁻¹ Σ_{a mod Q} Z_{0,a}(r) conjugate(Z_{2,a}(r)).
Here the prime bits are the exact Pareto inverses, with N=2X+2 and the proper-power mask. Let N_X count dyadic twins and S_W=2∏_{2<p≤H}(1−(p−1)⁻²).

## Fourier identity

Claim under RH and Dirichlet GRH, uniformly for 0≤r<H:
 H·avg_Q T_r = N_X + S_W(H·1_{r=0}−1) I₀ + O(X/L³),
 I₀=∫_I f₀(x) f₂(x) dx.
Hence for every r≠0, H·avg_Q T_r = covariance(2261) + O(X/L³) since S_W−2C₂=O(1/H). This controls all contrasts between averaged nonzero modes. It does not control their common value.

## Proof

In the product write n−m=kQ. Only |k|<H occurs and k=0 gives N_X exactly. For k≠0 let b=|k|W. For a fixed lower-site prime n, the possible m+2 are the primes in the intersection of I+2 with n+2−k[U,V], in the class n+2 mod b. This counts each Q once because m=n−kQ. The class must be reduced since all primes exceed b. On subintervals of I+j and reduced classes mod b, the count equals the logarithmic integral divided by φ(b), with uniform error O(√X L) by GRH, character orthogonality and partial summation. Endpoint conventions cost O(1). The inner main term for reduced n+2 is
 |k|/φ(b) ∫_U^V 1_I(n−ku) f₂(n−ku) du.
Sum this over n prime with n+2 a unit. For fixed u, the domain is again an interval and partial summation with f₂(x−ku) costs error O(√X) per good class. Write g_b for the number of residues a with both a and a+2 units. The double main term after division by (V−U)/W is
 [b g_b/φ(b)²] avg_{u∈[U,V]} I_k(u),
 I_k(u)=∫_{x∈I,x−ku∈I} f₀(x) f₂(x−ku) dx.
The bracket equals S_W by CRT since all primes dividing k divide W. There are (V−U)/W+O(1) moduli, ≫X/(W L⁵), and W≤X^{1/8} eventually by PNT. Thus per k the first counting error after averaging is O(W√X L⁶), the second is O(b√X) using g_b≤φ(b), and rounding the divisor costs O(W L⁵). All are negligible even summed over k.

Freezing u to U costs O(X/L⁶) per k by interval displacement ≤X/L⁴ and the derivative bound for f₂. Now the sum over |k|<H of e(rk/H)I_k(U) equals the integral for 0<y≤U of the product
 [Σ_{i=0}^{H−1} f₀(X+y+iU)e(ri/H)] · [Σ_{j=0}^{H−1} f₂(X+y+jU)e(−rj/H)].
For r≠0 subtract 1/L from both factors' coefficients. Each sum is then O(H/L²), so the integral is O(HX/L⁴). At zero, subtract the separate sample means at each y. The product of sums differs from H times the diagonal sum by O(H²/L⁴) by the same oscillation bound on the coefficients. Its integral is H I₀+O(HX/L⁴). Remove I₀, multiply by S_W and restore the actual k=0 term. This proves the claim.

## Alternating specialization

At r=H/2 the phases alternate, so the two inner sums after freezing are O(1/L²) by monotonicity, pairing consecutive terms. Hence
 avg_Q Σ_{a=0}^{Q−1} D₀(a,Q) D₂(a,Q) = N_X − S_W I₀ + O(X/L⁵),
 D_j(a,Q)=Σ_{n∈I,n≡a mod Q}(−1)^((n−a)/Q) P_j(n).
Here one must keep S_W in the sharper error bound. Thus it suffices, and is necessary, to prove that the averaged signed product above is o(X/L²). The off-diagonal part at this frequency is determined with a power of log to spare, but k=0 remains. Analytic input as in paper-2286. The sign matters and a common bias survives every zero-sum frequency contrast. In particular summing H−1 individual errors of order X/(HL²) would not suffice. This is a paper argument, separate from the finite Lean identities in ParetoWheelCovariance.

## Why off-diagonal control alone cannot close the gap

On W-units in (X,2X+2] use Bernoulli marks with marginals C_W/log n, C_W=W/φ(W), zero elsewhere. Allowed edges n,n+2 form a matching because 3|W. On each edge set the joint hit probability to λ times the product of the marginals, λ∈{0,1,2}, feasible eventually since both marginals tend to zero. Use independent blocks for different edges and singles. For every tested k≠0, n and n−kQ+2 differ by neither 0 nor ±2, so their joint law is unchanged. Periodic summation yields expected count S_W I_k(Q)+O(C_W² W/L²), but the diagonal has expectation λ S_W I₀+O(C_W² W/L²). Each independent block affects ≤4 summands of any count. Bounded differences and a union bound give simultaneous O(√X L) deviations over all O(XH) choices for some realization. This example concerns the information in the off-diagonal estimates only. It does not model all prime or GRH constraints.

The bounded differences argument uses the independent blocks as
coordinates, with at most X+2 such blocks and coordinate oscillation
at most four. At deviation √X log X the failure probability in each
test is at most 2 exp(−c log² X), which absorbs the polynomial number
of tests. The zero-twin option λ=0 therefore works for the entire
family of off-diagonal tests at a fixed X. This is a finite model,
not a single sequence for all X. It gives no implication concerning
independence of RH, GRH or the Hardy–Littlewood conjecture.
