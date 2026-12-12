# Signed prime pairs and the zeros of Dirichlet beta

This note continues [the conductor-four development at 6d9eec26](https://github.com/Cnoack3/RiemannResearch/commit/6d9eec269daa67982d0cf4b4aac9ea40c0fa4dd2).
Write $L(s)=L(s,\chi_4)=\beta(s)$ for the primitive character with values
$0,1,0,-1$ on $0,1,2,3\bmod 4$. The conclusion concerns this one function.

**Conditional result in Lean.** For each $\delta>0$, allow a different constant
$C_\delta>0$ and, for each sufficiently large integer $N$, just one integer
$1\le H\le N$ such that

$$
 N\le H N^\delta,\qquad R(N,H)\le C_\delta N H N^\delta .
 \tag{1}
$$

Then every zero of $L$ in $0<\Re s<1$ has real part $1/2$.
The signed sum $R$ is defined below. The upper bound in (1) is **open**.
No lower bound or separate control of the two residue classes is required.

**Stronger paper result.** It suffices to find such an $H$ for arbitrarily
large $N$ for each $\delta$, with no bound on the gaps between those $N$.
The proof in §5 uses mean square prefixes and a kernel built from an individual
putative zero. It avoids passing from sparse endpoint values to a pointwise estimate.

## 1. Exact arithmetic

Put $a_n=\Lambda(n)\chi_4(n)$, $\psi(x)=\sum_{1\le n\le x}a_n$ and
$D_N=\sum_{n\le N}a_n^2$. Set $a_n=0$ outside $1\le n\le N$ when computing
the finite energy

$$
 V(N,H)=\sum_{m=1-H}^{N-1}\left(\sum_{m<n\le m+H}a_n\right)^2.
$$

In particular the first window includes $n=1$ and the last includes $n=N$.
For $1\le d\le H\le N$ define
$e_d=\chi_4(d+1)$, $w_d=H-d$,

$$
 C_N(d)=\sum_{1\le n\le N-d}\Lambda(n)\Lambda(n+d),\qquad
 E_N(d)=\sum_{\substack{1\le n\le N-d\\2\mid n}}\Lambda(n)\Lambda(n+d).
$$

Use the ordinary pair singular series $S(0)=0$, $S(d)=0$ for odd $d$ and
$S(d)=2C_2\prod_{p\mid d,\ p>2}(p-1)/(p-2)$ for positive even $d$, where
$C_2=\prod_{p>2}(1-(p-1)^{-2})$. Define

$$
\begin{aligned}
 R(N,H)&=\sum_{d=1}^H w_de_d\{C_N(d)-(N-d)S(d)\},\\
 M(N,H)&=\sum_{d=1}^H w_de_d(N-d)S(d),\\
 T(N,H)&=\sum_{d=1}^H w_de_d E_N(d).
\end{aligned}
$$

Counting ordered pairs in the full convolution and using
$\chi_4(n)\chi_4(n+d)=e_d\chi_4(n)^2$ gives

$$
 \boxed{V=HD_N+2M+2R-2T.} \tag{2}
$$

The diagonal includes exactly the odd prime powers. All prime powers remain
in $C_N$. No Hardy–Littlewood conjecture has been used.

**Prime two.** For even positive $d$, $E_N(d)$ is either $0$ or $(\log 2)^2$.
Odd $d$ contribute zero after twisting. This gives the Lean bound
$|T|\le H^2(\log 2)^2$. Summing over pairs gives a sharper paper estimate.
For $r=\lfloor\log_2 N\rfloor$ and $u_+=\max(u,0)$,

$$
 T=(\log 2)^2\sum_{1\le a<b\le r}
 (H-2^b+2^a)_+\,(1-2\,\mathbf{1}_{a=1}).
$$

Indeed the difference is $2\bmod4$ exactly for $a=1$. Thus
$|T|\le H\binom{r}{2}(\log 2)^2$ and
$-T\le H(r-1)_+(\log 2)^2$.
Using the full interval $n\le N$ in place of $n\le N-d$ also adds a strip
of $d$ pairs. Its direct absolute bound after weighting is
$(H^3-H)\log^2(2N)/6$. This is too expensive at long lengths, so (2)
keeps the actual truncated correlations.

## 2. What the triangular identity cancels

Let $F(x)=\sum_{d\ge1}(x-d)_+S(d)$ and $F_4$ its $e_d$-weighted version.
The identity $e_d S(d) = 2\,\mathbf{1}_{2\mid d}S(d/2)-S(d)$,
with the first term interpreted as zero for odd $d$, gives

$$
 F_4(x)=4F(x/2)-F(x).
$$

This is the committed identity at $x=2M$ and extends to real $x\ge0$ by the
same reindexing. With $U(y)=\sum_{1\le d\le y}S(d)$ the corresponding
unweighted prefix identity is
$\sum_{1\le d\le y} e_d S(d)=2U(y/2)-U(y)\le0$.
Indeed the Euler product expands as a positive combination of indicators
$2q\mid d$ for odd squarefree $q$, with weights
$2C_2\prod_{p\mid q}(p-2)^{-1}$. At each modulus,
$2\lfloor y/(4q)\rfloor\le\lfloor y/(2q)\rfloor$.
Summation by parts against the decreasing nonnegative weights
$(H-d)(N-d)$ gives **$M(N,H)\le0$**. This finite argument is in Lean.
It removes the need for an asymptotic in the forward implication.

For a more precise estimate on paper, the endpoint identity is

$$
 P(H)=\sum_{1\le d\le H}d(H-d)e_dS(d)
     =HF_4(H)-2\int_0^H F_4(t)\,dt,\qquad M=NF_4(H)-P(H).
$$

The integral is exact since each summand integrates to $(H-d)_+^2/2$.
[Goldston and Suriajaya, (1.8)](https://arxiv.org/pdf/2007.14616)
record the unconditional Cesàro estimate. With
$c=(1-\gamma-\log(2\pi))/2$ and $0<\eta<1/2$, it gives

$$
\begin{aligned}
 F(x)&=\tfrac12x^2-\tfrac12x\log x+cx+O_\eta(x^{1/2+\eta}),\\
 F_4(x)&=-\tfrac12x\log x+(c+\log2)x+O_\eta(x^{1/2+\eta}),\\
 P(H)&=-H^2/4+O_\eta(H^{3/2+\eta}).
\end{aligned}
$$

In particular the endpoint contributes **$+H^2/2$** to $V$ at leading order.
The prime number theorem with its classical error gives
$D_N=N\log N-N+o(N)$ by partial summation on primes. Higher powers contribute
$O(\sqrt N\log^2 N)$, since the number of exponents at a fixed prime is
at most $\log N/\log p$. Hence for $H\to\infty$, $H\le N$,

$$
 V=NH\left(\log(N/H)+\log(2/\pi)-\gamma\right)
    +H^2/2+2R+o(NH). \tag{3}
$$

At $H=N$, nonnegativity already forces

$$
 \liminf_{N\to\infty}\frac{R(N,N)}{N^2}
 \ge \frac{\gamma+\log(\pi/2)-1/2}{2}>0 .
$$

Thus asking for $R(N,N)=o(N^2)$ would be false in this normalization.
The sign and the scale of this obstruction depend on keeping $N-d$.

## 3. The exact one-sided threshold

For a desired bound $|\psi(N)|\le B_N$, the full-window Cauchy argument
uses $H^2|\psi(N)|^2\le (N+H-1)V$. By (2) the **exact** sufficient
threshold for that argument, for $N,H>0$, is

$$
 \boxed{2R\le \frac{H^2 B_N^2}{N+H-1}-HD_N-2M+2T.} \tag{4}
$$

The equivalence here is to the Cauchy budget on $V$. Cauchy–Schwarz may have slack. With $B_N=C_a N^a$ for each $a>1/2$ one may choose
a single admissible length separately at each cutoff. In particular for
$H\asymp N$, (3) makes the scale of the one-sided condition
$R\le C_\varepsilon N^{2+\varepsilon}$ for every $\varepsilon>0$.
In the normalization with weights $1-d/H$ the scale is
$C_\varepsilon N^{1+\varepsilon}$.

For an entirely finite route to (1), use $D_N\le N\log^2N$,
$M\le0$ and $|T|\le H^2(\log2)^2$. For $H\le N$ these imply

$$
 V\le NH\{\log^2 N+2(\log2)^2\}+2R.
$$

Under (1), $\log N\le N^\delta/\delta$ implies
$V\le K_\delta NH N^{2\delta}$, where
$K_\delta=\delta^{-2}+2(\log2)^2+2C_\delta$.
Consequently $|\psi(N)|^2\le2K_\delta N^{1+3\delta}$.
Choosing $\delta=(2a-1)/3$ gives the claimed growth.
For comparison, an estimate $V\le NH B$ with $H=N^\theta$ gives only
$|\psi(N)|\le \sqrt{2B}\,N^{1-\theta/2}$ by this argument.
One fixed $\theta<1$ and subpower $B$ leave a fixed exponent loss.

## 4. Ordered continuation and nonvanishing

The following argument is formalized for the actual character. Suppose
$|\psi(N)|\ll_a N^a$ for every $a>1/2$. For $s=\sigma+i\tau$ the finite
partial summation formula, including its endpoint, is

$$
 \sum_{n=1}^N a_n n^{-s}
 =\sum_{n=1}^N \psi(n)\left(n^{-s}-(n+1)^{-s}\right)+\psi(N)(N+1)^{-s}.
$$

On a compact subset of $\Re s>1/2$, take $1/2<a<b\le\sigma$ and $|s|\le U$.
The difference is $s\int_n^{n+1}t^{-s-1}\,dt$, so the transformed summands
are bounded by $C_a U n^{a-b-1}$, and the terminal term by $C_a N^{a-b}$.
Both estimates are uniform. The ordered Dirichlet polynomials converge locally
uniformly to a holomorphic function

$$
 F_\chi(s)=\sum_{n\ge1}\psi(n)(n^{-s}-(n+1)^{-s})
          = s\int_1^\infty\psi(t)t^{-s-1}\,dt .
$$

The integral description follows by grouping unit cells. Lean sums the
first-difference series absolutely throughout this half-plane and takes
the limit of the original series in increasing order.

On $\Re s>1$ the twisted von Mangoldt identity gives
$F_\chi=-L'/L$ and $L\ne0$. Primitivity at modulus four makes $L$ entire.
The identity theorem on the connected half-plane $\Re s>1/2$ thus gives

$$
 L'(s)+F_\chi(s)L(s)=0.
$$

This continues a holomorphic product. Division by $L$ was used only on the
initial zero-free domain. Since $L(2)\ne0$, any zero has finite order $m\ge1$.
The derivative would have order $m-1$ while $F_\chi L$ has order at least $m$.
This excludes zeros to the right. The primitive functional equation reflects
an open-strip zero to $1-\overline{s}$ for the same character, proving the
assertion on the remaining half of the strip.

### 4a. Mean-square and absolute-prefix alternatives

The continuation also follows from either of the following all-cutoff estimates:

$$
 E(N):=\sum_{n=1}^N|\psi(n)|^2\ll_a N^{2a+1}
 \quad\text{or}\quad
 A(N):=\sum_{n=1}^N|\psi(n)|\ll_a N^{a+1},
 \qquad a>1/2.
$$

The first implies the second by $A(N)^2\le N E(N)$.
For any $1/2<a<b$, partial summation on the nonnegative prefix coefficients
gives $\sum_{n\ge1}|\psi(n)|n^{-b-1}<\infty$. Combined with
$|n^{-s}-(n+1)^{-s}|\le |s|n^{-\Re s-1}$, this proves normal convergence
of the same $F_\chi$ on every compact subset of $\Re s>1/2$.

For the initial identification only, take $a=1$, so $|\psi(N)|\le A(N)=O(N^2)$.
The boundary in the exact Abel identity vanishes for $\Re s>2$.
Agreement with $-L'/L$ on that open region is sufficient to continue
$L'+F_\chi L=0$ throughout the larger half-plane. This route does not
require a pointwise square-root estimate or ordered convergence of the
original prime series throughout that half-plane.

The implications through beta GRH are formalized in
[ModFourMeanSquareGRH.lean](Analysis/ModFourMeanSquareGRH.lean).
The predicates **PrefixEnergyGrowth** and **AbsolutePrefixGrowth** remain open
arithmetic inputs. The window version allows one length $H>0$ and integer
covering factor $J$ per cutoff, with $N\le JH$ and
$J^2 V(N,H)\le C_aN^{2a+1}$; the existing prefix-energy inequality applies directly.

For a quantitative paper estimate, if $A(n)\le C n^{a+1}$ for $n\ge N\ge1$,
then for $|s|\le R$ and $\Re s\ge b>a$ the transformed tail is at most

$$
 R C\,\frac{b+1}{b-a}\,N^{a-b}.
$$

This explicit tail constant is a paper calculation; its local uniform
convergence consequence is formalized.

### 4b. The comparable-window condition has a converse

The exact formula for every zero-extended window is

$$
 W_{N,H}(k)
 =\psi(\min(N,k+1))-\psi(\min(N,k+1-H)).
$$

Thus a uniform $|\psi(n)|\le C n^a$ with $a\ge0$ gives

$$
 V(N,H)\le (N+H-1)(2CN^a)^2.
$$

After absorbing the finite initial segment into $C$, choosing $H=N$
gives $V(N,N)\le8C^2N^{1+2a}$. Taking $a=(1+\varepsilon)/2$ proves
**PsiGrowth** implies **LongWindows**. Together with the existing converse,
**psiGrowth_iff_longWindows** is now formalized. This equivalence compares
two arithmetic hypotheses; the reverse implication from beta GRH itself
still uses the explicit formula discussed in Section 5.

## 5. A criterion along arbitrarily sparse cutoffs

**Paper theorem.** For every $\varepsilon>0$ it suffices that for arbitrarily
large $N$ there exists $1\le H\le N$ with

$$
 V(N,H)\le H^2 N^\varepsilon . \tag{5}
$$

Equivalently, replace (4)'s fraction by $H^2N^\varepsilon$ and require
the resulting signed inequality at these cutoffs. This equivalence uses
(2) alone. In particular the pure remainder hypothesis (1) along arbitrarily
large cutoffs implies (5) by choosing $3\delta<\varepsilon$. No common
subsequence across exponents is needed.

### The finite step in Lean

Let $J=\lceil N/H\rceil$. Each $\psi(n)$, $n\le N$, is a sum of $J$
windows ending at $n,n-H,\ldots,n-(J-1)H$, with zero used at nonpositive
ends. Apply Cauchy–Schwarz to these $J$ terms, then sum over $n$. Each
translated sum of squares is at most $V$. Thus

$$
 \int_1^N |\psi(t)|^2\,dt\le \sum_{n=1}^N |\psi(n)|^2
 \le J^2 V(N,H)\le 4(N/H)^2 V(N,H). \tag{6}
$$

The middle inequality is proved for any integer $J$ with $N\le JH$ in
[ModFourPrefixEnergy.lean](Analysis/ModFourPrefixEnergy.lean).

### A fixed zero forces a lower bound at every large cutoff

This part is a paper proof. It does not assume a rightmost zero, simplicity,
a spacing estimate, or any distribution of zeros. Suppose $L$ has a zero
$\rho$ of order $m\ge1$ with $\sigma=\Re\rho>1/2$.
We prove that for every sufficiently large $X$,

$$
 \int_1^X|\psi(t)|^2\,dt\ \gg_\rho X^{1+2\sigma}. \tag{7}
$$

Use functions on $[1,\infty)$, with multiplicative convolution
$(f*g)(x)=\int_1^x f(t)g(x/t)\,dt/t$ and Mellin transform
$\widehat f(s)=\int_1^\infty f(t)t^{-s-1}\,dt$. Put

$$
 A(x)=\sum_{n\le x}\chi_4(n),\quad
 g(x)=x^{-1}\sum_{n\le x} n\chi_4(n),\quad
 D(x)=\sum_{n\le x}\chi_4(n)\log n,\quad B(x)=x^{-1}\int_1^xD(v)\,dv .
$$

Here $D(x)$ is distinct from the diagonal $D_N$. The function $A$ is
periodic of mean $1/2$. Partial summation gives $D(x)=O(\log(2x))$ and

$$
 g(x)=A(x)-x^{-1}\int_1^x A(v)\,dv=A(x)-1/2+O(x^{-1}).
$$

Hence $g$ is bounded and $G(x)=\int_1^x g(v)\,dv=O(\log(2x))$.
Finite convolution gives the exact identity

$$
 (\psi*g)(x)
 =\frac1x\sum_{n\le x}\chi_4(n)\int_n^x\psi(v/n)\,dv
 =B(x).
$$

The last equality follows by grouping $nk\le v$ and using
$\sum_{k\mid r}\Lambda(k)=\log r$ together with complete multiplicativity.
Initially for $\Re s>1$, then throughout $\Re s>0$ by analyticity,

$$
 \widehat g(s)=\frac{L(s)}{s+1},\qquad
 \widehat B(s)=\frac{-L'(s)}{s(s+1)} .
$$

The bounds just proved justify differentiating both transforms under the
integral on compact subsets. In particular their orders at $\rho$ are
$m$ and $m-1$, respectively.

Put $k(x)=x^\rho(\log x)^{m-1}/(m-1)!$ and $f=g*k$.
All moments of $g(t)t^{-\rho-1}$ against $(\log t)^j$ vanish for
$0\le j<m$. Consequently

$$
 f(x)=-\frac{x^\rho}{(m-1)!}
 \int_x^\infty g(t)t^{-\rho-1}(\log(x/t))^{m-1}\,dt .
$$

Integrate the tail by parts with primitive $G$. The boundary at infinity
vanishes and the lower boundary is $O_\rho(x^{-\sigma-1}\log(2x))$
before multiplication by $x^\rho$. The differentiated weight is bounded by
$C_\rho t^{-\sigma-2}(1+\log(t/x))^{m-1}$. Substituting $t=xu$
gives $f(x)=O_\rho(x^{-1}\log(2x))$, so $f\in L^2([1,\infty),dx)$.

Associativity on each finite integration triangle now gives
$\psi*f=B*k$. Extend the integral defining $B*k$ to infinity and expand
$(\log x-\log t)^{m-1}$. Only the derivative of order $m-1$ survives.
The omitted tail is $O_\rho(\log(2x))$ after multiplication by $x^\rho$,
using $B(t)=O(\log(2t))$. Thus

$$
 (\psi*f)(x)=
 -\frac{L^{(m)}(\rho)}{(m-1)!\,\rho(\rho+1)}\,x^\rho
 +O_\rho(\log(2x)).
$$

The leading coefficient is nonzero. There is no competing oscillatory term.
By Cauchy–Schwarz and the change of variables $u=x/t$,

$$
 |(\psi*f)(x)|^2
 \le \int_1^x|\psi(t)|^2\,dt \cdot
      \frac1x\int_1^x|f(u)|^2\,du .
$$

This proves (7). Combining (6) and (7) yields, simultaneously for **all**
$1\le H\le N$ and sufficiently large $N$,

$$
 \boxed{\frac{V(N,H)}{H^2}\gg_\rho N^{2\sigma-1}.}
$$

Choose $\varepsilon<2\sigma-1$ in (5) to get a contradiction. Reflection
again gives the full strip conclusion. In particular a putative off-line zero would force

$
 2R(N,H)\ \ge\ c_\rho H^2 N^{2\sigma-1}
     - NH\big(\log^2 N+2(\log 2)^2\big)
$

for all such lengths and sufficiently large $N$. This uses the entire
prefix energy, which contains much more information than the single value
$\psi(N)$.

One way of writing the sparse pure-remainder condition without choosing
lengths or constants in advance is

$
 \liminf_{N\to\infty}
 \frac{\log\left(\min_{1\le H\le N}
    \left\{N/H+\frac{\max(R(N,H),0)}{H^2}\right\}\right)}{\log N}=0.
$

The minimum is at least one. Along good cutoffs in (1) it is at most
$N^\delta+C_\delta N^{2\delta}$. Conversely, an upper bound $N^\delta$
on the minimum gives both inequalities in (1) at the minimizing length.

### Sharpness of the remaining hypothesis

In the other direction, GRH for this character gives
$\psi(x)\ll\sqrt{x}\log^2(2x)$ by the classical truncated explicit formula
for the individual primitive character. At a half-integer $x$ take height
comparable to $x$ and sum $1/|\rho|$ over the zeros up to that height using
$O(\log(2+T))$ zeros in a unit interval. The truncation error is
$O(\log^2(2x))$ at those cutoffs. This controls all integer cutoffs.
Each window is a difference of two prefixes, so $V(N,N)\ll N^2\log^4(2N)$.
Equation (3) gives $R(N,N)\ll N^2\log^4(2N)$. In particular (1) and (5)
both follow. These are equivalences on paper for this character alone.
See Davenport, *Multiplicative Number Theory*, 3rd ed., §§16–19, and
[Languasco and Zaccagnini, Lemma 4, case $j=0$](https://arxiv.org/pdf/1101.3489)
for explicit-formula background.

## 6. Comparison with unconditional estimates

- The singular-series estimates settle the **model**. The finite sign in
  §2 already suffices. They do not control the difference from the actual
  Mangoldt correlations.
- [Matomäki, Radziwiłł and Tao, Theorem 1.3(i)](https://arxiv.org/pdf/1707.01315)
  give errors $O_A(X\log^{-A} X)$ outside $O_A(H\log^{-A} X)$ exceptional
  shifts in a dyadic correlation with $X^{8/33+\nu}\le H\le X^{1-\nu}$
  for fixed admissible $\nu>0$. The starting interval differs from
  $n\le N-d$. Even granting this saving for all desired shifts with the
  right endpoints, summing absolute errors would yield
  $O_A(NH^2\log^{-A}N)$, too large by a power of $N$ at the lengths of (1).
  Even hypothetical pointwise square-root errors give only
  $O_\eta(H^2N^{1/2+\eta})$ by this procedure. Cancellation between the
  shifts $0$ and $2\bmod4$ is the missing information.
- The fixed-modulus [Siegel–Walfisz estimate](https://doi.org/10.1515/forum-2024-0292)
  applied to the difference of the classes $1$ and $3$ bounds
  $|\psi(x)|\ll x\exp(-c\sqrt{\log x})$. Taking differences of prefixes gives
  $V(N,N)\ll N^3\exp(-c'\sqrt{\log N})$. This upper estimate is still
  polynomially larger than the required $N^{2+o(1)}$.

The estimates reviewed here leave (1) and (5) open. The forward reduction
does not assume GRH. The converse explains the difficulty of the open
arithmetic estimate. Nothing here implies RH for zeta or GRH for other
characters.

## Lean declarations and scope

All names below are in `RiemannResearch.Analysis.ModFourPrimeVariance`.

| Module | Established implication or identity |
| --- | --- |
| [ModFourVarianceGRH](Analysis/ModFourVarianceGRH.lean) | `ordered_abel`, `ordered_locallyUniform`, `transform_analytic`, `ordered_tendsto_right`, `beta_ode`, `beta_ne_zero`, `beta_grh_of_variance`, `beta_grh_of_longWindows` |
| [ModFourSignedMain](Analysis/ModFourSignedMain.lean) | `signed_triangle_actual`, `signed_prefix_nonpos`, `signedModel_nonpos` |
| [ModFourSignedVariance](Analysis/ModFourSignedVariance.lean) | `variance_exact`, `primeTwo_bound`, `diagonal_bound`, `exact_remainder_iff`, `variance_upper`, `psiGrowth_of_signed`, `beta_grh_of_signed` |
| [ModFourPrefixEnergy](Analysis/ModFourPrefixEnergy.lean) | `window_prefix`, `prefixEnergy_le_variance`, `prefixEnergy_le_remainder`, `window_prefix_clipped`, `variance_le_uniform_prefix`, `psiGrowth_iff_longWindows` |
| [ModFourMeanSquareGRH](Analysis/ModFourMeanSquareGRH.lean) | `absolutePrefixGrowth_of_prefixEnergyGrowth`, `transform_analytic_of_absolutePrefixGrowth`, `beta_grh_of_absolutePrefixGrowth`, `beta_grh_of_prefixEnergyGrowth`, `beta_grh_of_meanSquareWindowBudget` |

The sharper global pair count for two, the second-order expansion (3),
the zero-dependent kernel argument for (7), the converse from GRH using the
explicit formula, and the literature comparison are mathematical arguments in this note. They are outside the
Lean claim. The analytic convergence argument in §4 assumes the indicated
growth, which the Lean reductions derive from each stated arithmetic bound.
