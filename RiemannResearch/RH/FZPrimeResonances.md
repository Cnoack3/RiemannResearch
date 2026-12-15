# Prime resonances in the prescribed Selberg trace

The finite identities below use the [prescribed trace normalization](FZPrescribedMass.md).
The argument in Sections 4–6 is a **paper proof for review**. In particular the
analytic moment theorem used in Section 5 has no Lean implementation here.

## 1. Two exact regroupings

Write $L=\log S$, $N=\lceil8SL\rceil$, $Y=4N$, $M=\lceil\delta L\rceil$,
$1<X\le\sqrt S$ integral, and $\mathrm e(v)=\exp(2\pi i v)$. We use
$b_d=\mu(d)\log(X/d)/\log X$ for $1\le d\le X$, zero otherwise. The
normalization $x=\alpha t$ gives the wave $\mathrm e(jv)e^{-it(2\pi\alpha j+\log n)}$.
The Euler multiplier is $1-4^{1-s}$, of modulus between 1 and 3 on the
critical line. Its finite section has two lists. First merge them and then
push the product $md$ to $n$ to obtain

$$
 a_m=1-4\mathbf{1}_{4\mid m},\qquad
 C_n=\sum_{\substack{d\mid n\\d\le X,\ n/d\le Y}}a_{n/d}b_d,\qquad
 c_{j,n}=\mathrm e(jv)C_n/\sqrt n.
$$

Here $1\le n\le YX$ and $0\le j<M$. The Euler coefficients on multiples
of four are $-3$. For every $n\ge1$ Möbius inversion gives
$\sum_{d\mid n}\mu(d)=\mathbf{1}_{n=1}$ and
$\sum_{d\mid n}\mu(d)\log d=-\Lambda(n)$. Thus for $n\le\min(X,Y)$

$$
 f(n)=\mathbf{1}_{n=1}+\Lambda(n)/\log X,\qquad
 C_n=f(n)-4\mathbf{1}_{4\mid n} f(n/4).
$$

The second term is understood as zero off the multiples of four.
Indeed $4\mid n/d$ selects the divisors of $n/4$ when $4\mid n$.
In particular $C_4=\log 2/\log X-4$ when $4\le\min(X,Y)$.
The signed identities are in [FZSectionCoefficients](../Analysis/FZSectionCoefficients.lean).
The functions representing critical-line amplitudes are complex exponentials,
with squared norm $1/n$.

For $2\pi\alpha=\log 2$ the integer label is $2^j n$. Its coefficient is

$$
 B_m(v)=\sum_{\substack{0\le j<M\\2^j\mid m\\m/2^j\le YX}}
 \mathrm e(jv) C_{m/2^j}/\sqrt{m/2^j}.
$$

For $2\pi\alpha=(a/q)\log p$, take any prime $p$ and positive integers
$a,q$. Write $n=p^e r$ with $p\nmid r$. For the key $z=(r,k)$ use

$$
 k=qe+aj,\qquad I_z=p^k r^q,\qquad
 B_z(v)=\sum_{\substack{0\le j<M,\ e\ge0\\qe+aj=k,\ p^e r\le YX}}
      \frac{\mathrm e(jv)C_{p^e r}}{\sqrt{p^e r}},\qquad
 \omega_z=-\frac{\log I_z}{q\alpha}.
$$

Equality of frequencies gives equality of the integers $I_z$, then equality
of the exponents by valuation and equality of $r$ by injectivity of the
$q$th power. No coprimality of $a,q$ is needed. The dyadic formula above
is $p=2,a=q=1$. For $p=2$, on the initial range one also has the two-step
difference $C_{2^e r}=f(2^e r)-4\mathbf{1}_{e\ge2} f(2^{e-2}r)$ for odd $r$.

## 2. What remains in the signed near sum

Let $Z$ be the finite image of the product indices and put
$u_{zw}=S^2\log^2(I_z/I_w)/(4q^2)$. For $S\ge1$ the exact formula is

$$
 G_{\rm near}(v)=D(v)+R_{\rm off}(v),\quad
 D(v)=\sum_{z\in Z}|B_z(v)|^2,\quad
 R_{\rm off}(v)=2\sum_{\substack{z<w\\u_{zw}\le9L}}
    e^{-u_{zw}}\Re(B_z(v)\overline{B_w(v)}).
$$

Any ordering works. Lean uses ordered pairs with the self-index erased.
Removing the restriction on $u$ gives the full Gaussian Gram sum.
Grouping is valid even at equality in the cutoff since the entire
kernel depends only on the two frequencies. See
[FZGroupedGram](../Analysis/FZGroupedGram.lean) and
[FZPrimeResonances](../Analysis/FZPrimeResonances.lean).
For the base-two label $m$, $u_{mn}=S^2\log^2(m/n)/4$. Thus the
distinct pairs satisfy $0<|\log(m/n)|\le6\sqrt L/S$.
The earlier error $|G-G_{\rm near}|\le32400(1+\delta)^2/S$ applies unchanged.

At fixed $z$ the phase indices in $B_z$ are distinct. Consequently

$$
 \int_0^1 D(v)\,dv=M\sum_{n\le YX}\frac{|C_n|^2}{n}.                 \tag{1}
$$

[FZPrimeDiagonal](../Analysis/FZPrimeDiagonal.lean) uses normalized circle
Haar measure. Equation (1) is an average. It is generally incorrect to
substitute its right hand side for $D(v)$ at a given phase.

## 3. Bounds and reductions in Lean

Assume $X\le Y$. The elementary estimate
$\sum_{d\le X}\Lambda(d)/d\le2\log X$ follows from
$X/d\le2\lfloor X/d\rfloor$ and
$\sum_{d\le X}\Lambda(d)\lfloor X/d\rfloor=\sum_{n\le X}\log n$.
Consequently

$$
 \sum_{n\le X}\frac{f(n)^2}{n}\le3,\qquad
 \sum_{n\le X}\frac{|C_n|^2}{n}\le 2\cdot3+8\cdot3=30.
$$

This bounds the initial **product** diagonal by $30M$ before phase collisions.
See [FZInitialEnergy](../Analysis/FZInitialEnergy.lean).

Let $R_\alpha(v)$ denote the complex retained trace. The exact Haar mean
is the zero mode $A_0$. Since the periodized Gaussian square is nonnegative
and differs from $R_\alpha$ by at most $B_\alpha$ in norm,
$|R_\alpha|\le\Re R_\alpha+2B_\alpha$. Thus for every fixed $\alpha>0$

$$
 \int_0^1 |R_\alpha(v)|\,dv
 \ll_\alpha S(1+\log S)^2(1+\log X)^2.
$$

This saves a logarithm in translation mean compared with the earlier
uniform estimate. [FZTraceMean](../Analysis/FZTraceMean.lean) integrates
any translate on the circle.

For the Gaussian sample sum $F_\alpha(v)$, splitting the integer samples
into residue classes gives exactly
$F_{d\alpha}(v)=\sum_{r=0}^{d-1} F_\alpha((v+r)/d)$, $d\ge1$.
The uniform bound passes both ways by positivity and the zero residue.
[FZTraceScaling](../Analysis/FZTraceScaling.lean) proves equivalence of
the signed criteria for $q\alpha=a\beta$ with both frequencies positive,
$a,q$ positive integers and upper length exponent at most one.
In particular only $\beta=(\log p)/(2\pi)$ needs an analytic estimate.
For the same $S,X$, a uniform upper bound $U$ on $\Re R_\beta$ implies
$|R_\alpha|\le aU+O_{\alpha,\beta,a}(1)$ by `trace_rational_bound`.

## 4. A sharp cutoff still forces signed cancellation (paper)

**Small indices after prime grouping.** Restrict the input to $n\le X$ before
forming the keys. For $f$ alone, every nonzero term away from powers of $p$
has $p\nmid n$ and $n>1$. Such terms have distinct keys and contribute at most
$2M$. The row $r=1$ contains $1$ and the $p$-powers. For each exponent $e$
its vector over $k$ has norm at most $\sqrt M p^{-e/2}$, by $f(p^e)\le1$
on this range. Summing norms costs at most
$\sqrt M/(1-p^{-1/2})$. This works unchanged on any shorter initial segment
with the **same** $f$. The $-4f(n/4)$ list has amplitude multiplier $-2$
after replacing $n$ by $4m$. Its integer labels are all multiplied by $4^q$,
an injective relabeling. Hence the squared norm after combining the lists
is at most $9(2+(1-2^{-1/2})^{-2})M<126M$.
This estimate does not include interference with the longer tail.

**Lower bound for the complete grouped diagonal.** In fact for $Y\ge X$,

$$
  \sum_{n\le YX}|C_n|^2/n \ \ge\ c\log X-O(1)                     \tag{2}
$$

with $c=(\log 3)/27$. It suffices to retain odd $n$. In the rest of this
section $d,e$ are odd and at most $X$, $g=(d,e)$, and $w_d=b_d/d$.
The odd contribution is exactly

$$
 \sum_{d,e}w_dw_e g
 \sum_{\substack{h\le Yg/\max(d,e)\\h\ {\rm odd}}}1/h.
$$

Indeed $n=[d,e]h$ and both Euler cutoffs must hold. The inner sum at $z\ge1$
is $(\log z+\gamma_E+\log 2)/2+O(1/z)$ by subtraction of the even terms.
The resulting total error is bounded by
$O(Y^{-1}\sum_{d,e}|b_db_e|/\min(d,e))=O(X/Y)$ since
$\sum_{d\le X}|b_d|\ll X/\log X$ by the integral test, and
$\sum_{e\le X}|b_e|/e\ll1+\log X$.
Writing $\log\max(d,e)=\log d+\log e-\log\min(d,e)$ yields twice the
odd contribution as

$$
 (\log Y+\gamma_E+\log 2)D_0+D_1-2D_2+W+O(X/Y),
$$

where $D_0,D_1,D_2,W$ are respectively the sums with common factor
$w_dw_e g$ and multipliers $1,\log g,\log d,\log\min(d,e)$.
The first two forms are nonnegative by the positive divisor expansions of
$g$ and $g\log g$ in [FZGcdLog](../Analysis/FZGcdLog.lean).
The estimate $|D_2|\ll1$ follows from the two row bounds in
[FZRationalForm](../Analysis/FZRationalForm.lean) with excluded set $\{2\}$.
Explicitly, the two sums of $w_d$ and $w_d\log d$ over multiples of $r$
are $O(P(2r)/(r\log X))$ and $O(P(2r)/r)$, where
$P(h)=\prod_{\ell\mid h,\ \ell\ {\rm prime}}(1-1/\ell)^{-1}$.
Expand $g=\sum_{r\mid g}\varphi(r)$ and use
$\sum_{r\le X}P(2r)^2/r\ll1+\log X$.

The identity below isolates the effect of the sharp cutoff.

$$
 W=\sum_{r\le X}\varphi(r)\int_1^X
       \left(\sum_{r\mid d,\ d\ge t} w_d\right)^2\frac{dt}{t}.
$$

For odd $r\le X/3$ set $V_r=\sum_{r\mid d}w_d$ with the odd restriction
still in force. On $r<t\le3r$ the inner sum is exactly $V_r-w_r$ since
the next odd multiple is $3r$. We have
$\sum_{r\le X}\varphi(r)|V_rw_r|\ll1$ by the first row bound above,
$|w_r|\le1/r$ and $P(2r)\le P(2r)^2$. Setting
$b(t)=(1-\log t/\log X)^2$ for $1\le t\le X$, we get

$$
 W\ge(\log 3)\sum_{\substack{r\le X/3\\r\ {\rm odd}}}
          \frac{b(r)}{r}\frac{\mu(r)^2\varphi(r)}r-O(1).
$$

For explicit constants let $J=\sum_{r\le X/3,\ r\ {\rm odd}} b(r)/r$.
The odd harmonic estimate and partial summation, or the integral test
on the odd lattice, give $J=(\log X)/6+O(1)$.
Now $\mu(r)^2\varphi(r)/r\ge1-\sum_{\ell\mid r}1/\ell-\sum_{\ell^2\mid r}1$
with prime sums. For any odd $d$, the total weight $b(r)/r$ on the
multiples of $d$ in $J$ is at most $J/d$ by monotonicity of $b$.
The two losses therefore total at most
$2J\sum_{k\ge1}(2k+1)^{-2}\le 2J(1/9+1/6)=5J/9$.
So $W\ge(4\log 3)J/9-O(1)$, which gives (2) after dividing by two.

By (1), a uniform bound $G_{\rm near}\le BM$ therefore requires
$\int_0^1 R_{\rm off}(v)\,dv\le -cM\log X+O_B(M)$, even **after all exact ties
are combined**. No pointwise lower bound for every $D(v)$ is being claimed.

## 5. A uniform bound at prime resonances (paper)

Here is an independent way around the cutoff obstruction, using a published
continuous mean square. It yields the following estimate as $S\to\infty$
for every fixed $2\pi\alpha=(a/q)\log p$, uniformly for all integers
$2\le X\le\sqrt S$ and each fixed $\delta>0$.

$$
 \sup_v|R_\alpha(v)|\ll_\alpha S\,\frac{\log S}{\log X},\qquad
 \sup_v G_{\rm near}(v)\ll_{\alpha,\delta} M\,\frac{\log S}{\log X}.
                                                                  \tag{3}
$$

The cutoff exponents below are fixed rational numbers. In particular (3) is
$O(S)$ and $O(M)$ respectively whenever $X\ge S^\ell$ with fixed $\ell>0$.
This argument does not use an assumed zero law.

### A short block at the fundamental frequency

Take $\beta=\log p/(2\pi)$ and $\delta_0=1/(1000\log p)$.
Set $K=\lceil\delta_0 L\rceil$, $H=K-1$, $P=p^H\le S^{1/1000}$.
The short block at $\beta$ is exactly $\beta$ times

$$
 \int_{\mathbb R} e^{-(t/S)^2}
   |\zeta(s)B_X(s)|^2
   \left|\sum_{j=0}^H \mathrm e(jv)p^{-ijt}\right|^2\,dt,\qquad s=1/2+it.
                                                                  \tag{4}
$$

We will show (4) is $\ll_p KS L/\log X$. At $p=2$ this is a polynomial
over consecutive powers of two. The proof below treats all primes together.

Set $U=S^{199/200}$. On $|t|\le 2U$, bound the squared block by $K^2$,
then use Cauchy–Schwarz, the zeta fourth moment and
[taper_fourth_interval](../Analysis/FZTaperFourthMoment.lean).
The cost is
$\ll K^2\sqrt{U(U+X^2)}(1+L)^4\ll K^2 S^{399/400}(1+L)^4=o(KS)$.
This step allows $X=\sqrt S$. For negative $t$ conjugation merely replaces
$v$ by $-v$.

### A continuous twisted second moment with bounded coefficients

Use [Bettin, Chandee and Radziwiłł, Theorem 1, p. 2](https://arxiv.org/pdf/1411.7764#page=2)
for the following step. Take a fixed nonnegative smooth $\phi$ supported
in $[1,2]$ and at least 1 on $[5/4,25/16]$. For $T\ge U$ put
$\theta=253/500<17/33$ and

$$
 A(s)=P^{-1/2}B_X(s)\sum_{j=0}^H \mathrm e(jv)p^{j/2}(p^j)^{-s}.
$$

The normalization matters. At frequency $n$, only
$j=\nu_p(n)$ or $\nu_p(n)-1$ can contribute, since $\mu(n/p^j)$
vanishes if $p^2\mid n/p^j$. Each summand has modulus at most 1.
Hence $A(s)=\sum A_n n^{-s}$ has $|A_n|\le2$ and length at most
$XP\le S^{501/1000}\le T^\theta$, uniformly in $v$.
[primeBlockCoeff_bound](../Analysis/FZPrimeBlockForm.lean) verifies this
coefficient bound for the explicit index set, including collisions.
The theorem of Bettin, Chandee and Radziwiłł evaluates the smooth integral of $|\zeta A|^2\phi(t/T)$
by integrating the main form

$$
 \sum_{d,e}\frac{A_d\overline{A_e}}{[d,e]}
  \left(\log\frac{t(d,e)^2}{2\pi de}+2\gamma_E\right)
$$

against the same weight. With $\epsilon=1/1000$, multiplying the theorem's
error by $P$ to restore the original integral costs

$$
 \ll P\left(T^{3/20+\epsilon+(33/20)\theta}
              +T^{1/3+\epsilon}\right)\ll T^{99/100}.
$$

Indeed $P\le T^{1/995}$ and
$3/20+1/1000+(33/20)(253/500)+1/995<99/100$.
The test function and coefficient bound in this application are independent
of $T,S,X,v$.

### Exact decomposition of the main form

Expand $P$ times the main form, setting
$d=p^{j+u}m,\ e=p^{k+w}n$, with $0\le j,k\le H$,
$u,w\in\{0,1\}$, $p\nmid mn$. Let $U_u=X/p^u$, $U_w=X/p^w$,
and omit terms with either cutoff below one. Write
$h=|j+u-k-w|$ and $c_h=(\log(t/(2\pi))+2\gamma_E-h\log p)/2$.
For these four indices the contribution is exactly

$$
 \frac{2\mathrm e((j-k)v)(-1)^{u+w}p^{-(h+u+w)/2}}{\log^2 X}
    \operatorname{rationalForm}(\{p\},U_u,U_w,c_h).                \tag{5}
$$

Indeed $[d,e]=p^{\max(j+u,k+w)}mn/(m,n)$,
$(d,e)^2/(de)=p^{-h}(m,n)^2/(mn)$, and $\mu(p^u m)=(-1)^u\mu(m)$.
The factor two multiplies the entire logarithmic form.
The individual gcd, logarithm and amplitude identities are formalized
in [FZPrimeBlockForm](../Analysis/FZPrimeBlockForm.lean). The existing
[rationalForm_bound](../Analysis/FZRationalForm.lean) gives

$$
 |\operatorname{rationalForm}|
 \ll (1-p^{-1})^{-2}(1+\log X)(|c_h|+2(1+\log X)).
$$

On the support of $\phi(t/T)$ we have $|c_h|\ll_p\log T$ because
$h\le H+1$. Since $h+u+w\ge |j-k|$, the sum of the absolute values
of (5) **after the signed divisor sums** is at most

$$
 \ll_p \frac{\log T}{\log X}\sum_{j,k<K}p^{-|j-k|/2}
 \le C_p \frac{\log T}{\log X}\,K
       \frac{1+p^{-1/2}}{1-p^{-1/2}} .
$$

The kernel-checked [primeForm_block_bound](../Analysis/FZPrimeBlockForm.lean)
also bounds the sum for each $u,w$ with $r=p^{-1/2}$ by summing
$(h+1)r^h$ and using that each shift $h$ occurs at most twice per row.
Its bound allows arbitrary $c$ in $c-h\log p/2$. The passage from the
continuous main form to (5) above remains a paper step.

This is where summability in the prime exponent replaces the crude
count of the retained harmonics. It bounds the smooth block integral
by $O_p(KT\log T/\log X)$ after restoring the factor $P$.

### Gaussian assembly and transfer

Take $T=U(5/4)^i$ for $i\ge0$. The plateau intervals cover $[5U/4,\infty)$.
Multiply each bound by $\exp(-(T/S)^2)$. Below $S$ sum the geometric
lengths. Above $S$ the remaining series is bounded by a constant times
$S\log S$ since $\sum_{m\ge0}(5/4)^m(1+m)\exp(-(5/4)^{2m})<\infty$.
Together with the low interval this proves the claimed estimate for (4).

The [Fejér compression](../Analysis/FZFejerCompression.lean) at $K$ gives
$\Re R_\beta(v)\ll_p S L/\log X$. The bounded periodization error gives
the same upper bound for $F_\beta(v)$ and conversely bounds the norm
of the complex trace by $F_\beta(v)+O_\beta(1)$.
Now $F_\alpha(v)\le F_{q\alpha}(qv)=F_{a\beta}(qv)\le a\sup_w F_\beta(w)$.
This proves the first part of (3).

For any fixed $\delta>0$ the block of length $M$ can be integrated
against the periodized nonnegative density on the circle, giving at most
$M\sup_v F_\alpha(v)$ by orthogonality. Equivalently, for sufficiently
small $\delta$ apply [twistBlock_le_of_trace](../Analysis/FZTraceConvolution.lean)
and cover a longer block by a bounded number of shorter blocks.
The [Euler comparison](../Analysis/FZEulerTwists.lean) costs $O_{\alpha,\delta}(MS)$,
and the full Gram normalization divides by $\sqrt\pi\alpha S$.
The prior far error then proves the second part of (3).

## 6. What the proof still needs in Lean

The new finite identities and the improvement in Haar mean use no
hypothesis about the distribution of zeros. The paper estimate (3) would
give both admissible taper bands for each prime resonance. The uniform conclusion
has **not** been established by the kernel. The main analytic input to formalize is
the smooth continuous twisted second moment on the short polynomial in
Section 5. A bound with a power saving sufficient after multiplication
by $P$ would work. One must also connect its main form to (5), sum the
Gaussian windows, and apply the existing block and trace transfers.
In the finite Euler formulation the missing uniform inequality is
$R_{\rm off}(v)\le BM-D(v)$ at admissible lengths. Equation (2) explains why
separate absolute estimates for the two terms will lose a logarithm.
The argument with prime powers does not cover arbitrary nonresonant
frequencies.
