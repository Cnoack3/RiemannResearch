# Signed prime cancellation and the remaining pair count

**Positive-gap PCC remains open.** The three-width comparison below
uses all ordered occurrences with no rank parameter. Lean proves the
arithmetic cancellation, its sharp coefficient at shrinking widths,
and the equivalence of the remaining inequality with positive-gap PCC.

The [middle-interval lower test](MiddleIntervalPCC.md) now treats just
the positive pairs in the middle interval, with a separate large-width
endpoint supplied on paper by Fujii. It also gives a uniform Lean bound
on the total relative shortage along a doubling chain.

## 1. The signed shell inequality

Let $L=\log T$ and $D_T=TL/(2\pi)$. Use all zero occurrences with
$0<\gamma\le T$, repeated with analytic multiplicity. Write

$$
 P_T(r)=D_T^{-1}\#\{(i,j):0<L(\gamma_j-\gamma_i)/(2\pi)\le r\},
 \qquad G(r)=\int_0^r(1-\operatorname{sinc}^2(\pi x))\,dx.
$$

Here $\operatorname{sinc}(x)=\sin(x)/x$ with continuous value at zero.
Use the [finite prime-power probe](../Analysis/MontgomeryPrimeLogFourier.lean)

$$
 a_n=\frac{\Lambda(n)}{nL},\quad f_n=\frac{2\pi\log n}{L},
 \quad M_T=\sum_{n\le T}a_n,\quad
 B_T(r)=\int_0^r\left|\sum_{n\le T}a_n e^{i u f_n}\right|^2\,du .
$$

The exact arithmetic correction is
$$
 Q_T(r)=32B_T(r)-12B_T(2r)+B_T(4r)-12rM_T^2 .
$$

For every **fixed positive rational** $r$, the remaining target is

$$
 \boxed{11\,[P_T(2r)-P_T(r)]\ \ge\
 21P_T(r)+[P_T(4r)-P_T(2r)]+Q_T(r)-o(1).}
$$

[The Lean equivalence](../Analysis/MontgomeryPrimeQuinticContrast.lean)
uses an additive tolerance chosen before $T$ tends to infinity. This is
one inequality for three disjoint shells. There is no interchange of
limits in $r,T$ and no assumption on the proportion of ties. The count
on the left still requires a lower bound.

## 2. Why the arithmetic correction is quintic

For each individual pair of prime powers put $x=u(f_n-f_m)$. The
[exact response](../Analysis/MontgomeryPrimeFourthResponse.lean) is

$$
\begin{aligned}
 R(x)&=-32(1-\cos x)+24(1-\cos 2x)-4(1-\cos 4x)\\
     &=16(1-\cos x)^2\,[2(1+\cos x)^2-1],\\
 Q_T(r)&=\int_0^r \sum_{n,m\le T}a_n a_m R(u(f_n-f_m))\,du .
\end{aligned}
$$

The coefficients include the Jacobians from changing variables in the
two dilated integrals. The mass term uses the **finite** $M_T$. Replacing
$M_T$ by its limit prematurely introduces an error of order
$r|M_T^2-1|$ that can dominate $r^5$.

For all $T>1$ and $r\ge0$, $|Q_T(r)|\le (28/5)(2\pi)^4 M_T^2 r^5$.
When $2\pi r\le1$, every phase satisfies $|x|\le1$ and each summand
is nonnegative. The [Taylor bound](../Analysis/MontgomeryFourthTaylor.lean)
$0\le 28x^4-R(x)\le 21x^6$ gives the more precise
[finite estimate](../Analysis/MontgomeryShrinkingQuintic.lean)

$$
 \left|Q_T(r)-\frac{28}{5}W_T r^5\right|
 \le 3(2\pi)^6M_T^2r^7,\qquad
 W_T=\sum_{n,m\le T}a_n a_m(f_n-f_m)^4 .
$$

Write $\mu_k=\sum_{n\le T}a_n(\log n/L)^k$. The
[centered Mertens calculation](../Analysis/MontgomeryPrimeLogMoments.lean)
gives $\mu_k=1/(k+1)+O((1+k)/L)$ and

$$
 W_T=(2\pi)^4(2\mu_4\mu_0-8\mu_3\mu_1+6\mu_2^2)\to (2\pi)^4/15 .
$$

Consequently **for every eventually positive path $r(T)\to0$**,
$$
 \frac{Q_T(r(T))}{r(T)^5}\longrightarrow\frac{448\pi^4}{75}.
$$

This statement is unconditional and concerns the prime powers. At each
finite height one can also choose $r(T)$ so small that $P_T(4r(T))=0$.
On that path the shortfall in the boxed inequality divided by $r(T)^5$
has this same positive limit. Lean therefore
[rules out a uniform relative upper error](../Analysis/MontgomeryShellObstruction.lean)
$o(r^5)$ down to the first gap. This is consistent with an additive
$o(1)$ at each fixed width.

## 3. Why a single signed comparison suffices

Take either the sharp trace $F_T(r)$ given by the sampled argument
increment plus $B_T(r)$, or its twice-normalized Cesàro mean $Z_T(r)$.
The sharp trace is $P_T(r)-G(r)+o(1)$ at fixed
width. Each [trace has two endpoint bounds](../Analysis/MontgomerySignedDyadicBounds.lean)
for common constants $C,D$,

$$
 -D r^3-o(1)\le F_T(r),\qquad |F_T(r)|\le C(1+r)+o(1).
$$

The first uses positivity of the strict-gap count and the cubic upper
bound on $G$. The second uses the proved microscopic second moment.
The errors here are for each fixed width.

Put $K_T(r)=4 F_T(r)-F_T(2r)$ and
$H_T(r)=8K_T(r)-K_T(2r)=32F_T(r)-12F_T(2r)+F_T(4r)$.
The [iteration proof](../Analysis/SignedDyadicComparison.lean) gives
PCC from any of the following tests at each fixed positive rational $r$.

* $K_T(r)\le o(1)$.
* $H_T(r)\le o(1)$.
* $\min(8K_T(r),H_T(r))\le o(1)$. The choice may vary with height.

In the last case a positive step above the tolerance propagates at
factor eight on doubling. The linear envelope rules this out after
finitely many fixed doublings. Once the step has a vanishing upper
error, iteration in both directions bounds the trace above and below
by errors decreasing at least as fast as $2^{-n}$, plus the selected
tolerance. Conversely PCC makes both signed tests tend to zero.
For the sharp trace the third-width expression differs from the shell
shortfall by $o(1)$, by the fixed-width prime limit and $M_T\to1$.

## 4. An optional rank certificate

For the [adjacent windows](LocalPrimeRankComparison.md), let $A_{T,J}$
be the retained cross count, $A_T$ the full count and $A_*$ the model.
Put $e_T(r)=Z_T(r)+\operatorname{integratedGapDeficit}(T,r)$.
The [finite identity](../Analysis/MontgomerySignedRankCertificate.lean) is

$$
 A_*(r)+6r Z_T(r)-A_{T,J}(r)+2r[e_T(r)-e_T(2r)]
 =2r[4Z_T(r)-Z_T(2r)]+A_T(r)-A_{T,J}(r).
$$

The omitted sum is nonnegative for **every** cutoff. Thus it suffices
at each fixed positive rational $r$ and tolerance $\varepsilon>0$ that
for each sufficiently large height there exists one $J$ with

$$
 A_{T,J}(r)\ge A_*(r)+6r Z_T(r)-\varepsilon .
$$

Every larger cutoff then works at the same height. The converse follows
from PCC and the exponential omission estimate, which even allow a fixed
cutoff depending on $r,\varepsilon$. This changes the direction of the
comparison. The original clipped upper bound retains its original
proved range.

## 5. The full Selberg polynomial

The [off-diagonal estimate](../Analysis/FullPrimeIncrementSaving.lean)
uses the prime count inside the Montgomery–Vaughan bound. For all real
physical shifts $h$, $T>1$ and $Y\le2T$, the absolute difference of the
measured prime increment variance and its arithmetic diagonal is at most

$$
 \frac{104[2+4(\log 4+4)]}{\pi^2\log T}.
$$

The [signed covariance calculation](../Analysis/FullPrimeCancellation.lean)
keeps the endpoint error $E$, the signed Landau error $U$ and the
off-diagonal error $V$. The mixed term after subtracting the measured
horizontal trace is $E-U-V$. The full variance after subtracting the
arithmetic diagonal and the measured remainder is $2E-2U-V$.
After removing the displayed endpoint terms, both errors are
$o(\min(1,q^2))$ uniformly for all real $q$ and $1\le Y\le2T$.

For the actual unfolded shift $h=2\pi q/L$ with $0<h\le\delta$, the
error when using the continuum diagonal at width $q\log(Y)/L$
is at most $2Dq/\sqrt T+\varepsilon\min(1,q^2)+C(q/L)^2$ eventually
for every $1<Y\le2T$. The signed horizontal trace and the energy of the
Selberg remainder still occur in this comparison. Dropping either would
lose part of the required pair estimate.
