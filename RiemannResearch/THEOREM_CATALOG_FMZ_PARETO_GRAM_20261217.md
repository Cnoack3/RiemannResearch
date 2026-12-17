# Auxiliary prime reconstruction of Pareto projections

## Established results

The input is the multiset of actual positive zeta ordinates with multiplicity.
All reconstruction statements below are unconditional. The zero estimate used
is the uniform rational FMZ remainder with the existing Selberg density provider
at exponent one.

### From a single prime to a Gram matrix

In `Analysis/AuxiliaryPrimeGram.lean`, `tagged_main` says that for a prime $p$
and positive integers $u,v$ both prime to $p$, the rational main term at $pu/v$
is $-\log p/(2\pi\sqrt p)$ if $u=v$ and zero otherwise. The factor $p$ cannot
cancel. If $pu/v$ is an integer prime power then its only prime factor is $p$
and its $p$-adic order is one, forcing $u=v$. Its reciprocal cannot be an integer.

`reading_sub` retains the signed finite-height double sum.
`entry_rate` and `reading_bound` bound the error. For finite distinct labels
avoiding $p$, `gram_limit` recovers $\sum a_j\overline{b_j}$.
`haar_gram_limit` and `label_phase` in `Analysis/ParetoOrdinateGram.lean`
identify these readings with the actual prime-torus Haar inner product and
the character values along the orbit. Lean puts the conjugated vector first.

For physical Pareto sequences $F,G$ write $w_k=1/(k(k+1))$ for $k\ge 1$ and set

$$
D_N(F;t)=\sum_{k=1}^N\sqrt{w_k}\,F(k)(2k-1)^{it},\qquad
S_{N,T}(F,G)=-\frac{2\pi\sqrt 2}{T\log 2}
  \sum_{0<\gamma\le T}2^{i\gamma}
       D_N(F;\gamma)\overline{D_N(G;\gamma)} .
$$

With $W_N=1+2\log(4N+1)$, `sample_bound` gives, for all sufficiently large
$T$, simultaneously in $N,F,G$,

$$
\left|S_{N,T}(F,G)-\sum_{k=1}^N w_k F(k)G(k)\right|
\le C\,\frac{N W_N^2}{\log T}\,\|F\|_P\|G\|_P .
$$

`sample_limit` permits any $T_N\to\infty$ with $NW_N^2=o(\log T_N)$.
`pareto_reconstruction` uses $T_N=\exp(NW_N^3)$ and recovers the full real
Pareto inner product for every pair of fixed square-integrable sequences.
The odd labels amount to a choice of isometric embedding. Only finite
polynomials are evaluated at the zeros. The theorem requires neither
pointwise evaluation of arbitrary Haar $L^2$ classes nor uniform convergence
of the omitted Pareto tails over the unit ball.

### Projection and distance

In `Analysis/ParetoOrdinateProjection.lean` let $B_N=\Re S_{N,T_N}$.
For a fixed finite family $v_i$ and target $f$, use $G_{N,ij}=B_N(v_i,v_j)$
and $b_{N,i}=B_N(v_i,f)$. The following limits are proved.

- `sampledGram_limit` and `determinant_limit` recover the entire matrix and its determinant even with dependent rows.
- For independent rows, `eventually_det_pos`, `sampledCoeff_limit` and `projection_limit` give eventual positive determinant and convergence of $G_N^{-1}b_N$ and its synthesis to the true coefficients and orthogonal projection.
- `sampledEnergy_limit` recovers $b^\top G^{-1}b$. By `distance_sq_limit` the difference $B_N(f,f)-b_N^\top G_N^{-1}b_N$ converges to the squared distance to the span.

### Applications to the residue dictionary and legal tails

In `RH/ParetoOrdinateCapacity.lean` take $f=1$, $r_d(k)=(k\bmod d)/d$,
and $v=(r_2,\ldots,r_{n+1})$. Write $E_{n,N}=b_N^\top G_N^{-1}b_N$ and

$$
g=\frac{\log 2}6+\frac{\log 3}{12}-\frac{\pi}{18\sqrt 3},
\qquad v_3=\frac{2\log 3}9-\frac{\pi}{27\sqrt 3}.
$$

- `covariance_two_three` reconstructs $g-(\log 2/2)(\log 3/3)$ from the three readings for $r_2,r_3$ and $1$.
- `parity_reading` and `two_generator_reading` give $\lim_N E_{1,N}=\log 2$ and $\lim_N E_{2,N}=\log 2+(\log 3/3-2g)^2/(v_3-g^2/(\log 2/4))$.
- `residueReading_limit` and `residueReading_loss` give the exact remaining difference $C_0-\lim_N E_{n,N}=\|P_V1-P_n1\|_P^2$ for every rank. Here $V$ is the closed residue span and $P_n$ projects onto the first $n$ generators.
- With $S_K$ the legal space vanishing on the first $K$ sites, $u_K=P_{S_K}1_{\{k>K\}}$ and $C_K=(K+1)\|u_K\|_P^2$, `tailScore_limit` and `tailScore_max` give, for each fixed $x\in S_K$,

$$
\lim_N (K+1)\big(2B_N(1,x)-B_N(x,x)\big)
= C_K-(K+1)\|u_K-x\|_P^2 .
$$

Thus $C_K$ is the maximum of the limits, attained at $u_K$.

## RH equivalence and open obligation

`frequent_residue_iff_RH` proves

$$
\mathrm{RH}\iff
\forall\varepsilon>0\ \exists n\ \forall M\ \exists N\ge M,\quad
 E_{n,N}>1-\varepsilon .
$$

**Open.** Establish the displayed lower bound independently. The rank may
depend on the tolerance but stays fixed while the observation cutoff grows.
The proof does not infer the criterion from a single finite-height overshoot,
a limit with freely varying ranks, or an exchange of maximum and limit.
