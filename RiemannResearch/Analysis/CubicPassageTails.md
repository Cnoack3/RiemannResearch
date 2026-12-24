# Compact Airy transport and the actual-prime tail condition

This extends [the original compact evaluation transfer](https://github.com/Cnoack3/RiemannResearch/commit/d427f290bea4ae795e25bf6e79f1bb24b0a5d490) and uses the subsequent [transport results](FourPrimeAiryTransport.md). All bounds below use supremum metrics on a fixed compact $K\subset\mathbb R^2$ and maxima over marks. Constants can depend on $K$. The new conclusions are a two-sided test of the actual tail condition, a more concentrated arithmetic coupling and a stretched-exponential upgrade for the specified cubic array. The last two are paper arguments.

## 1. Couplings and marginal moments

Use $B_n$ for centered Brownian passage, $S$ for the parabolic Airy sheet, $d_n=\|B_n-S\|_K$ and $X=\kappa d_n^{3/2}$. At each valid index on a probability coupling with the stated marginals,
$$
\varepsilon_n=E(e^X-1)=\kappa E d_n^{3/2}+E(e^X-1-X).
$$
Assume $\kappa>0$ is fixed, the exponential is integrable eventually and $\varepsilon_n\to0$. This is the compact error input of [Dauvergne, Ortmann and Virág, Theorem 1.3](https://arxiv.org/pdf/1812.00309#page=3), with $\kappa=\log a$. There is no required coupling across $n$.

For $0<p\le3/2$, monotonicity of moment roots and Jensen give
$$
\|d_n\|_p\le(E d_n^{3/2})^{2/3}
\le [\log(1+\varepsilon_n)/\kappa]^{2/3}
\le(\varepsilon_n/\kappa)^{2/3}.
$$
For $p\ge3/2$ and $k=\lceil 2p/3\rceil$, on $d_n\le1$ use $d_n^p\le X/\kappa$, and on $d_n>1$ use $d_n^p\le (X/\kappa)^k$. In both cases
$$
d_n^p\le C_p(e^X-1),\qquad
C_p=\max\{1/\kappa,k!/\kappa^k\},
$$
by retaining the constant term and the selected power in the exponential series. Thus $E d_n^p\le C_p\varepsilon_n$. Write $b_{p,n}$ for the log bound at low orders and $(C_p\varepsilon_n)^{1/p}$ above $3/2$.

For $1\le p<\infty$, any plan gives the upper bound $W_p\le\|d_n\|_p$ as an extended cost. For membership in $\mathcal P_p$ test the norm at zero. If either marginal has finite moment, Minkowski gives finiteness for the other and
$$
\big|\|\|B_n\|_K\|_p-\|\|S\|_K\|_p\big|\le\|d_n\|_p.
$$
One finite Brownian moment at one valid index therefore suffices for the whole tail. Check omitted indices separately. The discrepancy alone cannot guarantee this, as equal Cauchy random constant fields show.

For the actual Brownian law take one large fixed $n$ so the endpoints $2xn^{-1/3},1+2yn^{-1/3}$ are ordered in $[-1,2]$. Let $U_i=\sup_{[-1,2]}|W_i(t)-W_i(-1)|$, $L=\sup_K|y-x|$. The empty compact is trivial. Every path has one increment per row, hence
$$
\|B_n\|_K\le n^{1/6}(2\sum_i U_i+2\sqrt n+2Ln^{1/6}).
$$
Reflection gives $\Pr(U_i>t)\le4e^{-t^2/6}$. This fixed-$n$ bound gives all exponential moments of $\|B_n\|_K^{3/2}$. Since $(x+y)^{3/2}\le\sqrt2(x^{3/2}+y^{3/2})$ for nonnegative $x,y$, Cauchy–Schwarz first gives an exponential moment at some positive rate for $\|S\|_K^{3/2}$ and then a uniform one for all sufficiently late Brownian marginals.

Every list of evaluations, even with repeats and varying length, is a contraction. Push the same plan through both evaluation maps. Each resulting cost root is at most $b_{p,n}$, with no dimension factor. For moving lists the target law moves too. A joint list $(j_i,z_i)$ works identically on the marked product. Given per-mark estimates on one joint plan, take the minimum rate $\kappa$ and replace $\varepsilon_n$ by $\sum_j\varepsilon_{j,n}$ since the maximum of the nonnegative excesses is at most their sum. For a common discrepancy envelope use it directly. Separate plans cannot fix the joint law, as $(U,U)$ and $(U,-U)$ for a symmetric sign illustrate.

## 2. A two-sided tail test on the arithmetic plan

Take $n=\lfloor(\log\log T)^{1/5}\rfloor$, $m=n^3$, $D=3nm=3n^4$. The actual input is one uniformly sampled analytic copy of a zeta zero with $0<\gamma\le T$. The phase vector uses the first $D$ primes, once per cell. The Haar input is uniform on the full $D$-torus. Write $A_T,H_n$ for the resulting passage fields and $D_{AH}$ for their distance on a plan. A single row order is used throughout.

For any field $F$, put
$$
U_p(F,R)=E[(\|F\|_K-R)_+^p].
$$
For $R>0$, this lies between $2^{-p}E[\|F\|_K^p;\|F\|_K>2R]$ and $E[\|F\|_K^p;\|F\|_K>R]$. Thus decay of the excess in the iterated limit $R\to\infty$ after $\limsup_{T\to\infty}$ is exactly the required asymptotic uniform integrability. For any pair on a common plan,
$$
|U_p(F,R)^{1/p}-U_p(G,R)^{1/p}|\le\|\mathrm{dist}(F,G)\|_p
$$
by the 1-Lipschitz property and Minkowski. A direct version valid even for $0<p<1$ is
$$
U_p(F,R)\le 2^p(E\,\mathrm{dist}(F,G)^p+U_p(G,R))
$$
and the reverse with $F,G$ exchanged. This follows by bounding the sum by twice its larger summand before taking the power.

For the repository's [cubic plan](CubicMeshTransport.lean) use
$$
V_n=Cn^{13/3}e^{-4n/3},\quad B_n^*=6\sqrt2\,n^{5/3},\qquad
a_{p,n}=\begin{cases}V_n^{1/2}&p\le2,\\
((B_n^*)^{p-2} V_n)^{1/p}&p>2.\end{cases}
$$
Indeed, in radians the total squared phase discrepancy $Z$ satisfies $EZ\le C_0 D e^{-4n/3}$. The path weights are nonnegative, at most one, and sum to $m(b-a)\le3m$ across all rows and cells. With increments $\sqrt{2/m}\cos\theta$, Cauchy–Schwarz gives squared raw error at most $6Z$. Matching centerings cancel, and multiplication by $n^{1/6}$ gives $E D_{AH}^2\le V_n$ with $C=18C_0$. The path weights also give $D_{AH}\le B_n^*$, proving the high-order bound by factoring out $D_{AH}^{p-2}$. All fields are measurable by continuity of the finite passage maximum on a compact simplex and discreteness on the copy side.

Consequently the two excess moment roots differ by at most $a_{p,n}$ **simultaneously for all cutoffs**. The actual and Haar families have equivalent tail conditions at every fixed order. In the actual expectation each zero contributes its analytic multiplicity divided by $N(T)$. Under RH the original orbit, Pareto and Ingham views coincide. The four replaced cells lie in a single column of total path weight at most one. Their joint maximum perturbation is at most $2\sqrt2\,n^{-4/3}$ by the same bounded increments. The tail equivalence extends to this triple. GRH is unnecessary.

## 3. A stronger angular plan using the available bandwidth

The second moment and cap above suffice for all fixed orders. For exponential tails one can change the smoothing kernel. The following argument uses [uniform_character](PrimePassageSqrtBand.lean) and [character_budget and width_estimate](PrimePassageCubicCoupling.lean) for the original prime array. No independence of the actual phases is assumed.

Set $H=\lfloor e^{2n/3}/64\rfloor$. Write $\nu$ for the empirical phase law, $\lambda$ for Haar and $|x|_{\mathbb T}$ for distance to zero in turns. For all sufficiently large $T$,
$$
|\widehat\nu(k)|\le C/\log T\qquad (0<\|k\|_\infty\le 2H).
$$
For $j\ge1$ put $\ell_j=\lfloor H/(2j^2)\rfloor$ and use only positive $\ell_j$. On the circle form
$$
P_H(x)=\prod_j\left|\frac1{\ell_j}\sum_{a=0}^{\ell_j-1}e^{2\pi iax}\right|^2,\qquad
J_H=P_H/\int P_H.
$$
Each factor is between zero and one. The degree is at most $\sum\ell_j\le H$ since $\sum j^{-2}<2$. For $u=|x|_{\mathbb T}$ the deficit of a factor from one is the average of $1-\cos(2\pi(a-b)x)$ over $a,b$, at most $2\pi^2\ell_j^2 u^2$. Hence $1-P_H\le 2\pi^2 H^2 u^2$ and $\int P_H\ge c/H$. For each $j\le\sqrt{Hu/4}$ we have $\ell_j u\ge2-u\ge1$. The sine quotient bounds that factor by $(2\ell_j u)^{-2}\le1/4$. Consequently
$$
J_H(x)\le C H e^{-c\sqrt{Hu}},\qquad
\Pr(H|\xi|_{\mathbb T}>s)\le C'e^{-c'\sqrt s}
$$
for $\xi$ of density $J_H$, by integrating and absorbing the polynomial factor. These constants are absolute.

Start with the actual label, add independent copies of this noise to its phases, and maximally couple the resulting vector with Haar. This is legitimate by disintegration, preserving the label. With $g$ the smoothed density, Parseval and $\|\widehat J_H\|_\infty\le1$ give
$$
\Pr(\mathrm{mismatch})=\tfrac12\|g-1\|_1
\le C(4H+1)^{D/2}/\log T\le C e^{-3n^4/2}.
$$
The last inequality uses $4H+1\le e^{2n/3-1}$, $D=3n^4$ and $n^5\le\log\log T$. Keeping this slack matters.

Write $M=\max_i H|\xi_i|_{\mathbb T}$. The union bound gives $\Pr(M>s)\le\min(1,CD e^{-c\sqrt s})$. Integrating the tail of $\sqrt M$ beyond $c^{-1}\log(CD)$ yields $\|M\|_p=O_p((1+\log D)^2)$ for each fixed $p\ge1$. On a match, the angular Lipschitz inequality over the path weights gives $D_{AH}\le 6\pi\sqrt2\, n^{5/3} M/H$. Always $D_{AH}\le B_n^*$. Thus on this **one plan**
$$
\|D_{AH}\|_p\ll_p n^{5/3}(1+\log n)^2 e^{-2n/3}
+n^{5/3}e^{-3n^4/(2p)}.
$$
The exponential rate no longer deteriorates at large fixed $p$. Moreover, off an event of probability $O(e^{-c n^4})$ we have a match and $M\le n^8$, so $D_{AH}=o(1)$ deterministically there. On the exceptional event the cap costs at most $\exp(O_\lambda(n^{5/2}))$. This proves
$$
E\exp(\lambda D_{AH}^{3/2})\longrightarrow1\qquad\text{for every fixed }\lambda>0.
$$
The result concerns a newly constructed plan. It does not follow from a mean-square estimate alone.

## 4. Brownian comparison and uniform integrability

Here use the scalar KMT strong approximation with exponential tail for the centered unit-variance bounded reward $\sqrt2\cos(2\pi U)$, $U$ uniform. The precise assumption on the maximum raw prefix error $R_i$ of the $3m$ steps in one row is
$$
\Pr(R_i>C\log(3m)+t)\le C_1e^{-c_1t},\qquad t>0.
$$
This follows from [Komlós, Major and Tusnády, 1975, Theorem 1(i), (1.1)](https://doi.org/10.1007/BF00533093). The reward density is $1/(\pi\sqrt{2-x^2})$ on $|x|<\sqrt2$ and zero outside. Every fixed exponential tilt of that density belongs to $L^{4/3}$ since the endpoint singularity after taking the power has exponent $2/3<1$. Hausdorff–Young puts its Fourier transform in $L^4$, verifying the additional hypothesis of that version of KMT. Its constants depend only on this one reward distribution. Compare the [finite mesh formulation](FourPrimeWeakAiry.lean). Couple each row to i.i.d. standard Gaussian increments, interpolate the Gaussian walk by independent standard Brownian bridges and divide by $\sqrt m$. If $Q_i$ is the maximum of the $3m$ unscaled bridge suprema, reflection applied to $W(t)-tW(1)$ gives $\Pr(Q_i>u)\le 12m e^{-u^2/8}$. The resulting process is Brownian relative to time $-1$. Additive row constants cancel. Reversing i.i.d. rows gives the descending DOV convention. Both endpoints lie in $[-1,2]$ for large $n$, so the centered and scaled passage field has the Brownian marginal in Section 1.

Linear interpolation and the two endpoints per row give
$$
D_{HB}\le 2 n^{-4/3}\sum_{i=1}^n(R_i+Q_i).
$$
Tail integration and Minkowski give $\|D_{HB}\|_p\ll_p n^{-1/3}\log(2n)$, without independence of the errors. Equal intermediate laws on Polish spaces permit gluing. For the RH modified triple $F_T$ and a diagonal sheet this yields
$$
W_p(\mathcal L(F_T),\mathcal L(S,S,S))
\le 2\sqrt2\,n^{-4/3}+a_{p,n}+C_p' n^{-1/3}\log(2n)+b_{p,n}\longrightarrow0.
$$
One can replace $a_{p,n}$ by the stronger Section 3 bound. For the original orbit omit the first term and the diagonal. In particular, applying this at $p+1$ gives uniform integrability at $p$.

**A stronger conclusion for a product of scalar row couplings.** Take independent copies of the entire scalar construction, including bridges. This is permitted by the independent Haar cells and the i.i.d. Brownian rows. The two tail estimates imply $E\exp(\delta(R_i+Q_i))\le C n^C$ for some $\delta>0$ by integration and Cauchy–Schwarz within each row. Thus
$$
\Pr(D_{HB}>t)\le\exp(C' n\log(2n)-c n^{4/3} t).
$$
For $t\ge1$ and sufficiently large $n$ this is bounded by $\exp(-c' n^{4/3}t)$. The centered Haar field has a deterministic cap $\|H_n\|_K\le L_n=C_K n^{5/3}$ by the path weight sum and the centering. For $1\le t\le L_n$ we have $t^{1/2}\le C_K^{1/2}n^{5/6}$. Thus integrating the last tail against $(3\lambda/2)t^{1/2}e^{\lambda t^{3/2}}$ on $[1,L_n]$ gives $o(1)$ at any fixed $\lambda>0$. On $[0,1]$ use $D_{HB}\to0$ in probability and dominated convergence. It follows that
$$
E e^{\lambda\min(D_{HB},L_n)^{3/2}}\to1.
$$
The truncation is essential to this calculation. Since $\|H_n\|_K\le\|B_n\|_K+\min(D_{HB},L_n)$, Section 1 and Cauchy–Schwarz give a uniform stretched exponential moment for the Haar norm at some positive rate. Section 3 and the deterministic RH perturbation give the same conclusion for $Y_T=\max_j\|F_{T,j}\|_K$:
$$
\sup_{T\ge T_0}\frac1{N(T)}\sum_{0<\gamma\le T}m_\rho
     \exp(\eta Y_T(\rho)^{3/2})<\infty
$$
for some $\eta>0$, summing over distinct zeros with multiplicities $m_\rho$. The $p$-th moment tail is therefore $O_p(e^{-\eta R^{3/2}/2})$. On the glued coupling the actual-to-sheet maximum error tends to zero in probability. Its stretched exponential at a sufficiently small positive rate has bounded second moment by the two marginal bounds and Cauchy–Schwarz. Hence its expectation tends to one.

This conclusion applies to the specified cubic sampling and the identified passage law. For genuinely distinct prime marks one must match the joint phase vector, the use of shared cells, the marginal clocks and the joint Brownian limit. With joint weak convergence to a law in $\mathcal P_p$, the exact remaining condition is decay of the Section 2 tails of the joint maximum. Necessity follows by testing the 1-Lipschitz excess on near-optimal plans. Sufficiency follows by almost sure representation along arbitrary weakly convergent sequences and uniform integrability of the discrepancy powers. Finitely many markwise supremum tail tests suffice for the maximum. RH and GRH by themselves give no such joint construction in this argument.

## Formal scope

The repository's [moment bounds](PassageTransportCost.lean), [compact and marked transfers](FourPrimeAiryTransport.lean) and [cubic plan](CubicMeshTransport.lean) are the inputs. The companion Lean source treats the finite two-sided excess comparison of Section 2. The kernel construction, the product KMT argument, Brownian marginal identification and the exponential upgrade are paper proofs.
