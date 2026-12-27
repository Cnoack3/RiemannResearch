# The zero-frequency filter, ordinate spacings and the prime Poisson coefficients

This follows the unsquared zeta Gram construction in [PrimeShift.md](PrimeShift.md).
The finite results below use no stochastic independence. The step that would
prove infinitude is identified in section 5 and is **open**.

## 1. Modular encoding by pairs of positive ordinates

Let $H=A X\log X$ and use all positive zeta ordinates through $H$,
repeated according to multiplicity. Put

$$
 c_H(n)=-\frac{2\pi\sqrt n}{H\log n},\qquad
 Z_H(n)=c_H(n)\sum_{0<\gamma\le H} e^{i\gamma\log n}.
$$

For some fixed $A>0$, under RH, uniformly for $2\le n\le X$ once $X$
is large, the complex estimate is

$$
 \left|Z_H(n)-\frac{\Lambda(n)}{\log n}\right|\le\frac1{16}.
$$

This follows by retaining the complex norm in the integer Landau estimate
of [PrimeSpectrumHeight.lean](PrimeSpectrumHeight.lean). We take the real
part **after** pairing. Write $d_n=\log(n+2)-\log n$,
$\ell_n=(\log n+\log(n+2))/2$. For an ordered pair $u,v$ the phase on
$\mathbb R/(2\pi\mathbb Z)$ is

$$
 \Theta_n(u,v)=(v-u)\ell_n+\tfrac{u+v}{2}d_n
              =v\log(n+2)-u\log n\pmod{2\pi}.
$$

Thus the commutator frequency is paired with the **mean** ordinate.
The spacing is paired with the **mean** log site. Both terms are needed.
The full double sum, including its diagonal, factors as

$$
 B_H(n)=c_H(n)c_H(n+2)\sum_{u,v}\cos\Theta_n(u,v)
       =\Re\!\left(\overline{Z_H(n)}Z_H(n+2)\right).
$$

In particular two single sums suffice for computation. With
$s(n)=\Lambda(n)/\log n$ the error in the product is bounded by
$(1/16)(17/16)+1/16=33/256$. The value of $s$ is $1$ at primes and
lies in $[0,1/2]$ elsewhere. Hence for $2\le n\le X-2$,

$$
 n,n+2\text{ prime}\ \Longrightarrow B_H(n)\ge223/256,\qquad
 \text{otherwise}\ B_H(n)\le161/256.
$$

The threshold $3/4$ has margin at least $31/256$ in both directions.
This is a collective encoding by actual ordinate pairs. There is no
selection of consecutive zeros, nor a requirement that a particular
gap recur. Discarding the center coordinate would change the formula.
See [PrimeShiftOrdinateSpacing.lean](PrimeShiftOrdinateSpacing.lean).

## 2. Putting Dirichlet GRH in the prime Poisson coefficients

In the existing finite prime torus, each prime $p$ has a circle of radius
parameter $r=p^{-1/2}$. Use the circle Poisson kernel
$P_r(\theta)=(1-r^2)/(1-2r\cos\theta+r^2)$, with normalized angular
measure. On a finite set of primes $F$ the signed field is

$$
 D_F(\theta)=\sum_{p\in F}\frac{\log p}{2\pi}\big(1-P_{p^{-1/2}}(\theta_p)\big).
$$

This is a centered harmonic observable, with Haar mean zero. Its sign
rules out using it directly as a probability intensity. Let $a(n)$ be
its Haar coefficient at the vector of prime exponents of $n$, with
$F$ containing its prime divisors. Extra unused circles integrate out.
The coefficient is zero if at least two exponents are nonzero. For a
single axis $n=p^k$, $k\ge1$, it is $-(\log p)/(2\pi p^{k/2})$.
Consequently the sequence read from the field is

$$
 M(n)=-2\pi\sqrt n\,\Re a(n)=\Lambda(n)\qquad(n\ge2).
$$

Set $M(0)=M(1)=0$. This identity follows from the existing
[prime-torus Haar integral](ActualPrimeTorusFMZPoisson.lean) and unique
factorization. It has no GRH hypothesis. Dirichlet GRH supplies a uniform
constraint on these coefficients when they are grouped by the additive
modular map $n\mapsto n\bmod q$. There is a single $c>0$ such that for
all $X\ge2$, $q\ge1$, $a\bmod q$ and $0\le h\le X$,

$$
 \left|
 \sum_{\substack{X<n\le2X\\n\equiv a\bmod q}}M(n+h)
 -\frac{X}{\varphi(q)}\mathbf1_{(a+h,q)=1}
 \right|
 \le 4c\sqrt X\log^2(6qX)+\log(3X).
$$

This includes $h=0,2$ with the same constant. At a prime power the
normalized mass is $1/k$. Thus the continuous mark
$b(n)=\min(1,\max(0,4M(n)/\log n-5/2))$ keeps exactly the first powers
for $n\ge2$. See [PrimeShiftPoissonMarks.lean](PrimeShiftPoissonMarks.lean).
Under RH and GRH, [PrimeShiftJointEncoding.lean](PrimeShiftJointEncoding.lean)
combines the progression bound with the simultaneous readout

$$
 \mathbf1_{B_H(n)>3/4}=b(n)b(n+2),\qquad
 Q_X=\sum_{\substack{2\le n\le X-2\\ B_H(n)>3/4}}
          \frac{X^2}{n(n+2)}\left(\frac{n}{n+2}\right)^X .
$$


### Which scale gives the sine kernel?

The supplied *Prime-power vector spaces, zeta-zero sampling, and the topology
of the RH obstruction* (16 September 2026), section 2, p. 3, fixes the
prime coordinates before taking $T\to\infty$. Unique factorization gives
independent Haar phases in that limit, while powers of one prime are
powers of the same phase. Section 4, pp. 5–6, explains the obstruction to
passing to arbitrary moving supports.

There are two related Gram matrices. For the first, take the column at
height $u$ to have entries $p^{iu}$. Weight the prime rows up to $Y$ by
$M(p)b(p)/(p\log Y)$. Center the Gram by $e^{-i\pi g}$, where
$g=(v-u)\log Y/(2\pi)$. Then
$$
 K_Y(g)=\sum_{p\le Y}\frac{\log p}{p\log Y}
         e^{2\pi i g(\log p/\log Y-1/2)}
 =\frac{\sin(\pi g)}{\pi g}+O\left(\frac{1+|g|}{\log Y}\right).
$$
The value at zero in the limit is one. See
[PrimeShiftPoissonSine.lean](PrimeShiftPoissonSine.lean) and
[PrimeOrdinatePhaseGram.lean](PrimeOrdinatePhaseGram.lean).
The exact identification and limiting determinants include the two-point
limit $1-\operatorname{sinc}^2(\pi g)$. Identifying actual correlation
measures of ordinates with these determinants is a separate step.

For the second Gram, average a pair of rows over zero occurrences through
$T$. The following moving-scale argument is on paper. Put
$d=\log(q/p)$ and suppose $Td\to c$. For $0<x\le1$ the zero-count
asymptotic gives $N(xT)/N(T)\to x$. Thus $\gamma/T$ under the empirical
law tends weakly to $U$ uniform on $[0,1]$. The phases converge uniformly
as functions of this scaled variable, so
$$
 \frac1{N(T)}\sum_{0<\gamma\le T}e^{i(\gamma-T/2)d}
 \longrightarrow \int_0^1 e^{ic(x-1/2)}\,dx
 =\operatorname{sinc}(c/2).
$$
For $q=p+2$ with $T/p\to\tau$ the limiting value is
$\operatorname{sinc}(\tau)$. More precisely the relative phase converges
in law to $e^{2i\tau U}$. The conclusion is conditional on the chosen
sequence of rows, and uses no primality. For example at $\tau=\pi$ the
relative phase is Haar, which alone does not imply independence of the
two coordinates. The distinction is essential for using this calculation
in a twin-prime argument.


A useful way to target the additive lag is to use a reference row $p+2$
whether or not it is prime. For $T_p=\pi p$ set
$$
 L_p(h)=\frac1{N(T_p)}\sum_{0<\gamma\le T_p}
       e^{i(\gamma-T_p/2)\log((p+h)/(p+2))}.
$$
For every fixed even $h\ge0$ the rescaled logarithm tends to
$\pi(h-2)$. The limit above gives $L_p(h)\to\mathbf1_{h=2}$.
The value for $h=2$ is exactly one whenever the sample is nonempty.
For any fixed finite set of possible even shifts containing 2 this gives
$$
 \sum_h b(p+h)L_p(h)=b(p+2)+o(1).
$$
Indeed the absolute error is at most the sum of $|L_p(h)|$ over the
finitely many other shifts. This makes the sine response a selective test
of the offset without presupposing a prime at the reference site.
It does not force that site to be occupied. This auxiliary cutoff
$T_p$ differs from the larger height used for simultaneous exact decoding.

### Character interpretation on paper

A Dirichlet character rotates each unramified circle by $\arg\chi(p)$.
On the $k$th positive character the multiplier is $\chi(p)^k$.
For $p\mid q$ omit that axis. Thus for $\Re s>1$ the Euler product
and an absolutely convergent geometric series give

$$
 \sum_{n\ge2}\chi(n) M(n)n^{-s}
 =\sum_{p\nmid q}\log p\,\frac{\chi(p)p^{-s}}{1-\chi(p)p^{-s}}
 =-\frac{L'}{L}(s,\chi).
$$

The corresponding prime Poisson series at $\sigma>1$ is

$$
 -\Re\frac{L'}{L}(\sigma+it,\chi)
 =\frac12\sum_{p\nmid q}\log p
     \big[P_{p^{-\sigma}}(\arg\chi(p)-t\log p)-1\big].
$$

This formula reconstructs the log derivative on its half-plane of
absolute convergence. The finite Haar coefficient at radius $p^{-1/2}$
makes no assertion that this infinite series converges at $\sigma=1/2$.

For fixed $q$, sum the modular estimate at $h=0$ against $\chi(a)$
and then over dyadic intervals. Taking integer parts drops at most one
endpoint of size $O(\log x)$ per interval, so

$$
 S_\chi(x)=\sum_{n\le x}\chi(n)M(n)
 =\delta_{\chi=\chi_0}x+O_q(\sqrt x\log^2(2x)).
$$

Conversely this last family of bounds suffices for GRH. Partial summation
on $\Re s>1$ yields

$$
 -\frac{L'}{L}(s,\chi)-\delta_{\chi=\chi_0}\frac{s}{s-1}
 =s\int_1^\infty (S_\chi(x)-\delta_{\chi=\chi_0}x)x^{-s-1}\,dx .
$$

The integral is locally normally convergent on $\Re s>1/2$.
By meromorphic continuation, an interior zero there would give a pole
with nonzero residue. For primitive characters the functional equation
and conjugate character exclude zeros on the other side of the line
inside the strip. The extra Euler factors of imprimitive characters
have their zeros on $\Re s=0$. This converse uses the usual analytic
continuation and functional equations of Dirichlet $L$-functions. The
Lean result here is the forward modular estimate and exact decoding.
The paper argument explains the sense in which this encodes GRH.

## 3. Inverse Mellin filtering at zero log-frequency

Write $\mathcal T_X=\{p:p,p+2\text{ prime},\ p+2\le X\}$,
$r_p=p/(p+2)=e^{-d_p}$ and $a_p=1/[p(p+2)]$.
The inverse Fourier measure is $\sum_{p\in\mathcal T_X}a_p\delta_{d_p}$.
It has no atom at zero, even if all finite cutoffs are removed. Its
transform at time zero is total mass. Zero belonging to the support
of the infinite measure would instead require positive frequencies
arbitrarily close to zero.

The point $d=0$ becomes $r=1$. Define finite Blaschke products and samples

$$
 F_N(r)=\prod_{j=1}^N\frac{r-r_j}{1-r_jr},\qquad
 A_{X,N}(k)=\sum_{p\in\mathcal T_X} a_p r_p^k F_N(r_p).
$$

At $N=0$ these are the original Mellin samples. We have $F_N(1)=1$.
On the grid, $F_N(r_p)=\prod_{j=1}^N (p-j)/(p+j+2)$. It vanishes
for $1\le p\le N$ and is strictly positive for $p>N$. No list of
known twins is needed to specify these factors.

There is an exact energy identity. Set $s=r_{N+1}$ and let $V_k$ be
the sum defining $A_{X,N}(k)$ with each summand divided by $1-sr_p$.
The input and output are $V_k-sV_{k+1}$ and $V_{k+1}-sV_k$. Hence

$$
 \sum_{k<K}\big(A_{X,N}(k)^2-A_{X,N+1}(k)^2\big)
 =(1-s^2)(V_0^2-V_K^2)\ge0 .
$$

The sign here uses the nonnegative input weights and the arithmetic grid.

For $c_n=(2n+3)(n^2+3n+1)$ and
$R_n(p)=F_n(r_p)(p+n+2)(p+n(n+2))$,
substitution gives $R_n(p)-R_{n+1}(p)=c_n F_n(r_p)$.
Since $a_p R_0(p)=1$, summation gives

$$
 \operatorname{rank} C_X
 =\sum_{n<N}c_n A_{X,n}(0)+\sum_{p\in\mathcal T_X}a_pR_N(p).
$$

The last sum is zero at $N=X$. For every $N$ it is between zero and

$$
 2X(N+3)\exp\left(-\frac{N(N+3)}{X+N+2}\right).
$$

This follows by bounding each surviving factor by
$\exp(-(2j+2)/(X+N+2))$. If the bound is less than $1/2$, rounding
recovers the rank. See [PrimeShiftBlaschke.lean](PrimeShiftBlaschke.lean).

## 4. Absolute error in replacing the probe

Let $t_N=N(N+3)/2=\sum_{j=1}^N(j+1)$. For any $t_N\le X$ set

$$
 \widetilde Q_{X,N}=X^2 A_{X,N}(X-t_N).
$$

The largest such $N$ is $\lfloor(\sqrt{8X+9}-3)/2\rfloor$. The residual
exponent then lies in $[0,N+2)$. There is a uniform one-sided estimate

$$
 0\le Q_X-\widetilde Q_{X,N}
 \le 400000\,\frac{\pi(X)}X=o(1).
$$

Here $\pi(X)$ counts primes. The constants are deliberately loose.
For the proof put $u_m=(p+1-m)/(p+1+m)$. The exact defect

$$
 r_pu_m-u_{m+1}
 =\frac{2m(m+1)}{(p+2)(p+1+m)(p+2+m)}
$$

starts at cubic order in $1/p$. Iteration gives
$0\le r_p^m-u_m\le 2m^3/p^3$. For $m\le p+1$ the relative error is at
most $64m^3/p^3$, using $u_m\ge1/2$ when $4m\le p$ and $u_m\ge0$
otherwise. The product estimate is
$0\le r_p^{t_N}-F_N(r_p)\le128t_N^2 r_p^{t_N}/p^3$.
The induction uses exact annihilation once $N\ge p$.
Now $(X/p)^5r_p^X\le3125$ for $p\ge2$ by $r_p\le e^{-1/p}$ and
$y\le 5e^{y/5}$ for $y\ge0$. Each weighted summand costs at most
$400000/X$. Counting at most $\pi(X)$ such starts and applying the
Chebyshev estimate proves the limit. This is an estimate for the change
of the Mellin multiplier. It does not estimate the signed arithmetic
correlation itself. See [PrimeShiftCompression.lean](PrimeShiftCompression.lean).

## 5. What remains to be proved

Take the maximal level $N=N(X)$ from section 4 and abbreviate
$\widetilde Q_X=\widetilde Q_{X,N(X)}$. The following are equivalent.

1. $\widetilde Q_{2^j}\ne0$ for arbitrarily large $j$.
2. $Q_{2^j}\ge e^{-8}$ for arbitrarily large $j$.
3. The prime-compressed shift has unbounded rank.
4. There are arbitrarily large twin starts.

Indeed (2) gives (1) by the absolute approximation. In (1) the positive
surviving atom is at $p>N(2^j)$, and the levels tend to infinity.
The earlier dyadic probe theorem gives the converse via (4). The same
index need not witness (1) and (2).

[PrimeShiftZeroFilter.lean](PrimeShiftZeroFilter.lean) expresses (1) using
the actual zero waves. A second choice $N=X$ in the section ending at
$2X+2$ tests precisely the shell $X<p\le2X$. Under RH and Dirichlet GRH,
nonvanishing for that shell is eventually equivalent to the finite affine
grid hit from [PrimeShiftGrid.lean](PrimeShiftGrid.lean).

**Open arithmetic input.** Prove (1) for the actual zero waves. The
Poisson coefficients are exact, and GRH controls their separate sums in
classes. A sign for the centered product of the two shifted prime rows
has not followed from those controls. If the set of twin starts is finite
then the new probe vanishes identically beyond a finite cutoff, even
though the unfiltered transform can have strictly positive total mass.
Uniqueness of inverse Mellin or Fourier recovery alone cannot rule out
this alternative.
