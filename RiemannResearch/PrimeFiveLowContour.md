# How low can the prime-5 contour go?

For the original bump and coarse period \(Q=8\), the first conjugate pair is enough for 5% relative accuracy in the signed sum. Any height strictly above the first ordinate and at most 15 gives the same residues. The simple dyadic rational \(57/4=14.25\) works. Below the first ordinate the residue sum is empty. At \(Q=128\) the same first pair has the wrong sign. The required height depends on the period, the test function, and the accuracy sought.

A change of test function gives a different result. Two fixed bumps suffice to represent the complete period-20 arithmetic row for every \(Q\). After one calibration of the two bumps at the first zero, their **signed conjugate-pair sum at \(57/4\)** equals the complete arithmetic row exactly. The two calibration constants are independent of \(Q\) and of the coefficients. This representation preserves the complete signed sum. The residues of the original bump train have their own truncation errors.

## What was verified

| Statement | Evidence |
| --- | --- |
| Period-20 row as a linear combination of two channels, for every real input vector | Lean, [fold_row](Analysis/PrimeFiveLowContour.lean) |
| Two calibrated responses reproduce that row if their two denominators are nonzero | Lean, calibrated_pair, algebraic identity |
| A separate realization using the actual signed marked prime prefix through 15, with frequencies 0 and 1/8 and determinant greater than 1/2 | Lean, carrier_det and fixed_height_row, including the first-zero input |
| First pole of \(L(s,\chi_5)/\zeta(s)\), its two bump responses, calibration denominators and the five original signed ratios below | External integer interval calculation, [reproduction script](PrimeFiveLowContourReproduction.md), with the analytic justification below |
| Mellin inversion, derivative of the test, and the resulting quotient contour formulas | Mathematical derivations below, outside the Lean kernel |
| Sufficient asymptotic height for the original bump | Derivation below using the polynomial regular-height bound from the prime-5 note. Lean checks the power inequality original_power_budget |
| Divergence of the normalized gain series or density zero of anchored ties | Open |

The input is the dyadic Nyman prime-5 contour note, §§1–5. Write \(v_k\) for the coefficient of \(k\lfloor kx\rfloor\) in the folded optimum. Its arithmetic row and exact gain are
\[
 S_Q=\sum_{k=2}^Q [64\,\mathbf 1_{k\bmod 5\in\{2,3\}}-201\,\mathbf 1_{k\bmod4=2}]v_k,
 \qquad G_Q^{(5)}=\frac{S_Q^2}{9000 Q}.
\]
The code recovers \(v\) independently from the Gram system of the supplied note. The exact sum for \(Q=8\) is \(85176/2879\).

## The first pair with the original test

Let \(\psi(y)=\exp(1-(1-16y^2)^{-1})\) on \(|y|<1/4\), zero elsewhere, \(U(d)=\sum_{d\mid k,\,2\le k\le Q}v_k\), and
\[
 f_Q(x)=-\tfrac12\sum_{\substack{2\le d\le Q\\d\ne5}}
  (64-201\,\mathbf 1_{d\in\{2,4\}})U(d)\psi(x-d).
\]
Use the Mellin convention \(H(s)=\int f(x)x^{s-1}dx\). Write \(\rho=\tfrac12+i\gamma_1\), \(F=L(\rho,\chi_5)/\zeta'(\rho)\), and \(H_d\) for the transform of \(\psi(x-d)\). The first pair contributes \(Z_Q(15)=2\Re(F H_Q(\rho))\). The complete right integral is \(S_Q\) and the complete left integral vanishes by the support argument below. At a finite height the difference \(S_Q-Z_Q(T)\) includes both omitted vertical tails and both horizontal integrals with their orientations. These differences need not decrease in magnitude as \(T\) increases.

| \(Q\) | \(S_Q\) | \(Z_Q(15)\) | \(Z_Q(15)/S_Q\) |
| --- | --- | --- | --- |
| 8 | [29.585272, 29.585273] | [30.773409, 30.773661] | [1.040159, 1.040169] |
| 16 | [5.514077, 5.514078] | [12.074815, 12.074981] | [2.189815, 2.189846] |
| 32 | [11.455955, 11.455956] | [8.066445, 8.066551] | [0.704126, 0.704137] |
| 64 | [0.680069, 0.680070] | [3.090673, 3.090728] | [4.544642, 4.544722] |
| 128 | [−2.498475, −2.498474] | [0.988019, 0.988041] | [−0.395458, −0.395449] |

These are outward-rounded enclosures. The height \(57/4\) gives every entry in the table as well. For \(Q=8\) and a 5% tolerance, the infimum of successful regular heights is \(\gamma_1\). There is no minimum regular height. Neither the first row nor the last row determines the asymptotic behavior of the gain.

## Folding into two channels

Set \(V_r=\sum_{k\bmod5=r}v_k\). Define
\[
 a=-32 V_2+\tfrac{201}{2}U(2),\qquad
 b=-32 V_3-\tfrac{201}{2}U(4).
\]
Then \(S_Q=-2(a+b)\), since \(U(2)-U(4)\) selects \(k\equiv2\bmod4\). This holds term by term for arbitrary coefficients. In the Dirichlet series of \(A(s)=L(s,\chi_5)/\zeta(s)\) the coefficients at 2 and 3 are both \(-2\), from \(c=\mu*\chi_5\). Thus the folded function \(f=a\psi(x-2)+b\psi(x-3)\) has the same complete integral on the right. The functional equation \(A(s)=5^{1/2-s}A(1-s)\) makes the integral on the left \(\sqrt5\sum_{n\ge1}c(n)f(5/n)/n=0\). The points \(5,5/2,5/3,\ldots\) miss both supports. The same support argument applies to the original \(f_Q\) because its center at 5 is omitted.

Let \(z_d=F H_d(\rho)\), for \(d=2,3\). The determinant of these two complex responses viewed as real vectors lies in \([-0.371847,-0.371841]\). The **positive** residue \(a z_2+b z_3\) therefore determines \(a,b\) by a two-by-two real system. For the symmetric real contour the following calibration works directly.

Put \(D=x\,d/dx\), \(\psi_d(x)=\psi(x-d)\) and
\[
 \tau_d=\frac{\Re z_d+1}{\Re(\rho z_d)},\qquad
 \widetilde\psi_d=\psi_d+\tau_d D\psi_d .
\]
The denominators lie in \([-0.900886,-0.900842]\) and \([-6.705209,-6.705193]\), respectively. The values of \(\tau_2,\tau_3\) lie in \([-0.136004,-0.135992]\) and \([-0.045207,-0.045205]\). Use the **exact definitions** for the identity. Rounded coefficients introduce a \(Q\)-dependent error after multiplication by \(a,b\).

Since \(\psi'(0)=0\), the change leaves every integer value of each bump unchanged. The reflected evaluations still vanish. Integration by parts gives \(\mathcal M(D\psi_d)(s)=-sH_d(s)\), with zero boundary terms. Thus the first conjugate pair for \(\widetilde\psi_d\) contributes \(2\Re(z_d-\tau_d\rho z_d)=-2\). For the new test \(\widetilde f_Q=a\widetilde\psi_2+b\widetilde\psi_3\),
\[
 \widetilde Z_Q(57/4)=-2(a+b)=S_Q
\]
for every \(Q\). The calibration matches two known Dirichlet coefficients. No value of the optimizer or of \(S_Q\) enters either calibration constant. The remaining residues and contour corrections have zero **net** contribution to this matched reading. This exploits finite-dimensional interpolation. It gives no lower bound for \(a+b\), which can have either sign or vanish. In particular it supplies no independent information about growth of the Nyman gains, local sine statistics, or distant ties.

The separate Lean theorem fixed_height_row uses the signed logarithmic derivative of zeta in the marked prefix. At height 15 its two carriers are \(1\) and \(e^{i\gamma_1/8}\). The known bounds \(62/5<\gamma_1\le15\) put \(\gamma_1/8\) within \(1/2\) of \(\pi/2\). The determinant is greater than \(1/2\). This construction takes the two folded coefficients as inputs. The quotient \(L/\zeta\) and its derivatives are absent from this theorem.

## Uniform truncation for the unchanged test

Even for a general fixed smooth bump as in the supplied note, \(Q^{1+\delta}\) suffices in place of \(Q^2\) for every fixed \(\delta>0\). Indeed \(|H_Q(\sigma+it)|\ll_m Q^{9/2}(Q/|t|)^m\) for every fixed \(m\), uniformly on \([-1,2]\). Pick a regular rational \(T\in[Q^{1+\delta},Q^{1+\delta}+1]\) with \(\sup_\sigma|A(\sigma\pm iT)|\ll T^C\). This is the polynomial regular-height estimate from §4 of the supplied note, using the local logarithmic derivative and the unit-interval count. With \(p=\max(1,C)\) and \(m>p\), the two integrated tails and the two horizontal terms are \(O_m(Q^{9/2+m}/T^{m-p})\). For a target \(O(Q^{-b})\) choose \(m\) with \(\delta m\ge9/2+(1+\delta)p+b\). The choice of height works for every fixed \(b\).

For the specific exponential bump used above, a stronger bound follows from its derivative growth. Write \(v=\log x\), \(y=4(e^v-d)\), and \(\Delta=1-y^2>0\). On the complex disk \(|z-v|\le\Delta/(128d)\), the displacement of \(y\) is at most \(9\Delta/128\) for \(d\ge2\). The denominator \(1-[4(e^z-d)]^2\) differs from \(\Delta\) by less than \(\Delta/4\), so the real part of its reciprocal exceeds \(1/(3\Delta)\). Cauchy's derivative estimate gives
\[
 \left|\partial_v^m(e^{\sigma v}\psi(e^v-d))\right|
 \le C d^2 m! (128d/\Delta)^m e^{-1/(3\Delta)}
 \le C d^2(384d)^m(m!)^2 .
\]
Here \(u^m e^{-u}\le m!\) by the exponential series. The support length in \(v\) is \(O(1/d)\). Integrating by parts \(m\) times in \(v\) and using \(|U(d)|\le2Q^{5/2}\) from the supplied Gram estimate gives
\[
 |H_Q(\sigma+it)|\le C Q^{9/2}(384Q/|t|)^m(m!)^2
 \le C' Q^{9/2}\exp(-c\sqrt{|t|/Q}).
\]
For the last step take \(m=\lfloor\sqrt{|t|/(1536Q)}\rfloor\) and use \(m!\le m^m\) for \(m>0\). The constants preceding the exponential are independent of \(m\). The horizontal terms cost \(O(Q^{9/2}T^C e^{-c\sqrt{T/Q}})\) at a selected regular height, and the tails cost \(O(Q^{11/2}(1+\sqrt{T/Q}) e^{-c\sqrt{T/Q}})\) by integration. Consequently \(T\in[K_b Q(\log Q)^2,K_b Q(\log Q)^2+1]\) suffices for any prescribed \(O(Q^{-b})\) with sufficiently large \(K_b\). For one selection working for every \(b\), take the base height \(Q(\log Q)^2\log\log Q\) for large \(Q\). These are sufficient asymptotic scales. They do not give a minimum height for any particular period. This argument uses the analytic inputs of the note and is outside Lean.

## Reproducing the interval calculation

Save the code block in the [reproduction file](PrimeFiveLowContourReproduction.md) as `prime5_low_contour.py` and run `python3 prime5_low_contour.py`. It uses Python integers and rational fractions only. It performs no network calls. All rounded endpoints are multiples of \(2^{-120}\). The logarithm is range-reduced to \([1,2]\) and uses 48 terms of the atanh series with ratio at most \(1/9\). The real and imaginary exponentials are reduced by halving to argument magnitude at most \(1/4\) and use 24th degree Taylor polynomials with tail at most \(2(1/4)^{25}/25!<2^{-120}\). Repeated squaring is enclosed at each step. The imaginary exponential at the input midpoint has error at most the input radius in each component. For real arguments below \(-128\), the interval \([0,2^{-120}]\) suffices.

For the progression \(\sum_{j\ge0}(r+jh)^{-s}\) use Euler–Maclaurin after 64 terms, \(x=r+64h\), and Bernoulli numbers through \(B_{16}\). The tail approximation is
\[
 x^{-s}\left[\frac{x}{h(s-1)}+\frac12+
 \sum_{k=1}^8\frac{B_{2k}}{(2k)!}(s)_{2k-1}(h/x)^{2k-1}\right].
\]
On the disk of radius \(1/4\) around any input in the small box at the first zero, \(\sigma>0\) and \(|s+j|\le32\) for \(0\le j<16\). The periodic Bernoulli bound \(2\zeta(16)/(2\pi)^{16}<4/6^{16}\) gives remainder at most
\[
 \frac{4(x/h)x^{-\sigma}}{\sigma+15}
       \left(\frac{32h}{6x}\right)^{16}
 \le \frac{4\cdot65}{15}\left(\frac{32}{6\cdot64}\right)^{16}<10^{-14}.
\]
Cauchy's formula on the disk gives derivative remainder \(4\cdot10^{-14}\). Use \(h=r=1\) for zeta and the four signed progressions \(h=5\) for \(L\). With \(s_0=1/2+14.134725141734694\,i\) and \(r_0=10^{-11}\), the script checks \(\Re\zeta'(s_0)>1/2\) and \(|\zeta(s_0)|+r_0\sup|\zeta'(s)-\zeta'(s_0)|<r_0/2\) on a box containing the disk. Rouché gives one simple zero in the disk. [The Lean first-zero certificate](Analysis/XiFirstOrdinateCertificate.lean) identifies it as the only positive zero through 15. The box encloses all subsequent evaluations of \(L(\rho,\chi_5)\) and \(\zeta'(\rho)\).

To enclose \(H_d(\rho)\), use evenness of the bump and the binomial expansion of \((1+y/(4d))^{\rho-1}\) with the factor \(d^{\rho-1}/2\) and moments of \(y^j \exp(1-1/(1-y^2))\) on \([0,1]\) for even \(j\). The series is truncated at order 32. The absolute coefficient at order \(j\) is bounded by \(b_j=\prod_{\ell=1}^j(15+\ell)/(4d\ell)\). Past order 32 the ratio is at most \(1/4\), giving a tail bound \(b_{32}/3\). The moments use 8192 midpoint cells. For \(u=(1-y^2)^{-1}\), the inequality \(u^j e^{1-u}\le 3j!\) gives \(\sup|\psi_0'|\le12\), \(\sup|\psi_0''|\le444\) for \(\psi_0(y)=e^{1-u}\). Thus the midpoint error for the \(j\)-th moment is bounded by \((444+24j+j(j-1))/(24\cdot8192^2)\). The vanishing derivatives at the endpoint justify the closed-interval rule.

Finally the Gram matrix is obtained at the exact rational breakpoints of the floors. At a jump, the increment of each product is multiplied by the exact remaining mass of the folded weight from that point to 1. Integer elimination gives a rational solution, and the script rechecks the full normal equations. It also independently evaluates the period-20 weight and the two folded coefficients. This is an external reproducible interval certificate. The arithmetic program and the analytic enclosures it uses have not been translated into Lean.

References include [DLMF §25.11 on Euler–Maclaurin](https://dlmf.nist.gov/25.11), [DLMF §25.15 on Dirichlet L-functions](https://dlmf.nist.gov/25.15), and [Titchmarsh, Chapter IX](https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf) for the regular-height estimates.
