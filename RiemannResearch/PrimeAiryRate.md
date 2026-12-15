# Prime moments, an Airy grid and the largest horizontal displacement

Let \(s\ge3\) be an integer. Every entry of the initial data is a finite
prime sum. All randomness comes from an auxiliary Airy process.

## A rate formula on paper

With \(R_s=\sqrt{s(s-1)}\), set
\[
 \lambda_s=\max\left(\{0\}\cup
 \left\{\log\frac{R_s}{|s-\rho|}: |s-\rho|\le R_s\right\}\right),
 \qquad D=\sup_{\rho}\max(\Re\rho-\tfrac12,0)
\]
over the nontrivial zeros. In particular \(\lambda_s\) uses a finite set.
For \(j\ge1\) write
\[
 X_{s,j}=j\left(1+\left\lfloor(s/(s-2))^{j-1}\right\rfloor\right),
 \quad d_{s,j}= R_s^j\left((s-1)^{-j}-
 \frac{1}{(j-1)!}\sum_{p\le X_{s,j}}\frac{(\log p)^j}{p^s}\right).
\]
Here \(p\) runs over primes. This is the signed deficit at order \(j-1\).
Set \(h_s(0)=0\), \(h_s(j)=\log(1+[d_{s,j}]_+)-j^{2/3}\) for positive \(j\).
For \(n\ge1\) use \(x_j=j/n\) and let
\[
 M_{s,n}=\max_{0\le j\le n}h_s(j)/\sqrt n,\qquad
 Y_{s,n}=\max_{0\le j\le n}\{\mathcal A_2(x_j)-x_j^2+h_s(j)/\sqrt n\},
 \qquad p_{s,n}=\Pr(Y_{s,n}\le0).
\]
The normalization has \(\mathcal A_2(0)\sim F_2\), the GUE Tracy–Widom law.

**Rate formula.** For the standard Airy₂ process,
\[
 \boxed{\lim_{n\to\infty}\frac{-12\log p_{s,n}}{n^{3/2}}=\lambda_s^3},
 \qquad
 \boxed{\lim_{s\to\infty}s^3\lim_{n\to\infty}
       \frac{-12\log p_{s,n}}{n^{3/2}}=D^3}.
\]
The inner limit holds for each fixed center. No uniform control in \(s\) is
used. The event is exactly the finite-grid extended Airy-kernel Fredholm
determinant at thresholds \(x_j^2-h_s(j)/\sqrt n\). For the kernel and the
choice of projection, see [Corwin, Quastel and Remenik, equations (1.1)–(1.2)](https://arxiv.org/pdf/1106.2717).

## 1. Growth of the deterministic barrier

The [prime expansion](Analysis/PrimeMomentBlocks.lean) gives
\[
 d_{s,j}=e_{s,j}+\sum_{|s-\rho|\le R_s}m_\rho
       \Re\!\left[\left(\frac{R_s}{s-\rho}\right)^j\right],\qquad |e_{s,j}|\le C_s,
\]
where the real part is taken after raising the complex ratio to power \(j\).
Thus \(\log(1+[d_{s,j}]_+)\le j\lambda_s+O_s(1)\).
When \(\lambda_s>0\), choose a maximizing zero. The bounded-gap pole
excursion theorem at stride one supplies a \(j\in[n-L_s,n]\) with
\(d_{s,j}\ge e^{j\lambda_s}/2-C_s'\) for each sufficiently large \(n\).
Consequently
\[
 n\lambda_s-n^{2/3}-O_s(1)\le M_{s,n}\sqrt n
 \le n\lambda_s+O_s(1).
\]
If \(\lambda_s=0\), the pinned origin and the upper estimate give
\(0\le M_{s,n}\sqrt n=O_s(1)\). Either way \(M_{s,n}/\sqrt n\to\lambda_s\).

In the zero-rate case continuity on \([0,1]\) even gives
\(Y_{s,n}\to\mathcal A_2(0)\) almost surely. For every fixed \(\delta>0\)
the confinement term on \(x_j\ge\delta\) is at most
\(-\delta^{2/3} n^{1/6}\), while the origin remains available.
For positive rate, \(Y_{s,n}\to+\infty\) on every continuous path.

## 2. Recover the one-point constant over the whole grid

Fix \(s,n\) and write \(M=M_{s,n}\). For every \(\tau>0\) and \(r>0\),
\[
\begin{split}
F_2\left(-\frac{M+r}{(1+\tau)^{1/3}}\right)
 -(n+1) F_2\left(\frac{\tau^{-1}-r}{\tau^{1/3}}\right)
 &\le p_{s,n}\\
 &\le F_2(1-M).
\end{split}
\]

The upper bound tests the site maximizing the deterministic height.
For the lower bound, realize the first parabolic slice as
\(\mathcal L(0,0;x_j,1)=\mathcal A_2(x_j)-x_j^2\) in the directed landscape.
Take
\[
 B_j=\mathcal L(x_j,1;0,1+\tau),\qquad Z=\mathcal L(0,0;0,1+\tau).
\]
Metric composition gives \(\mathcal A_2(x_j)-x_j^2+B_j\le Z\).
Thus \(Z\le-(M+r)\) and \(B_j>-r\) for every \(j\) imply \(Y_{s,n}\le0\).
The law of \(Z\) is \((1+\tau)^{1/3}\chi_2\) and each \(B_j\) has the law
\(\tau^{1/3}\chi_2-x_j^2/\tau\), where \(\chi_2\sim F_2\).
Apply the union bound over all \(n+1\) sites and use \(x_j^2\le1\).
This argument allows arbitrary dependence among the error events.
See [Dauvergne, Ortmann and Virág, Definition 10.1, (100) and Lemma 10.2](https://arxiv.org/pdf/1812.00309).

For the rate, take \(r=\delta\sqrt n\), with \(\delta>0\) fixed. Choose and
then fix \(\tau>0\) small enough that
\[
 \frac{\delta^3}{\tau}>\frac{(\lambda_s+\delta)^3}{1+\tau}.
\]
The Tracy–Widom asymptotic \(\log F_2(-u)=-u^3/12+o(u^3)\) is given, for
example, in [Baik, Buckingham and DiFranco, equation (16)](https://arxiv.org/pdf/0704.3636).
The two terms of the lower bound have costs, on the scale \(n^{3/2}\),
\((\lambda_s+\delta)^3/(12(1+\tau))\) and \(\delta^3/(12\tau)\).
The factor \(n+1\) is negligible on this scale, so the ratio of the error to
the first term goes to zero. In particular \(p_{s,n}\) is eventually positive.
Now
\[
 \lambda_s^3 \le \liminf_n\frac{-12\log p_{s,n}}{n^{3/2}}
 \le \limsup_n\frac{-12\log p_{s,n}}{n^{3/2}}
 \le \frac{(\lambda_s+\delta)^3}{1+\tau}\le(\lambda_s+\delta)^3.
\]
For \(\lambda_s=0\), the leftmost inequality follows from \(p_{s,n}\le1\).
Send \(\delta\) down to zero. This proves the exact inner rate.

## 3. The large-center limit and the open estimate

For each fixed zero \(\rho=\beta+i\gamma\),
\[
 s\log\frac{R_s}{|s-\rho|}
 =\frac{s}{2}\left[\log(1-1/s)-
       \log(1-2\beta/s+|\rho|^2/s^2)\right]\longrightarrow\beta-\tfrac12.
\]
The positive part is bounded above by \(s\lambda_s\), so its lower limit
after taking all fixed zeros gives \(\liminf_s s\lambda_s\ge D\).
Conversely \(|s-\rho|\ge s-\tfrac12-D\) for every zero. Hence
\[
 0\le s\lambda_s\le s\left[\log\frac{\sqrt{s(s-1)}}{s-\tfrac12-D}\right]_+
   \longrightarrow D .
\]
This proves the outer rate. In particular the unconditional estimate
\[
 \lim_{n\to\infty}\frac{-\log p_{s,n}}{n^{3/2}}\le
 \frac{1}{96}\left(\log\frac{s}{s-1}\right)^3
\]
follows by \(D\le\tfrac12\). Just proving that the rate goes to zero
as \(s\to\infty\) is insufficient.

**Open arithmetic estimate.** For every \(\varepsilon>0\) and \(S\),
find one integer \(s\ge\max(3,S)\) for which arbitrarily large \(n\) satisfy
\[
 p_{s,n}>\exp(-\varepsilon n^{3/2}/s^3).
\]
Here \(s\) can depend on \(\varepsilon\), but it must be fixed before taking
\(n\) arbitrarily large. By the two limits this is equivalent to \(D=0\),
hence to RH by reflection, and to legal tail capacity saturation.
Deriving this bound from signed prime data without using zero locations remains
open. The Airy comparison has isolated the exact cost of an arithmetic defect.

## 4. What the spacing statistic detects

At a height \(T\), let \(N=N(T)\) count all occurrences and \(G_j\) denote the
chronologically unfolded adjacent gaps in the repository convention. For
\(k\ge0\) the score has the exact decomposition
\[
 \sum_{j=1}^{N-1}\frac{1}{1+kG_j^2}=
 (N-\#\{\rho\})+
 (\#\{\rho\}-\#\{\Im\rho\})+
 \sum_{\gamma_{j+1}\ne\gamma_j}\frac{1}{1+kG_j^2}.
\]
Here the sets count distinct complex zeros and distinct ordinates respectively,
for \(0<\Im\rho\le T\). Every physical tie survives unfolding. A score
strictly below one for arbitrarily large \(T\) forces RH and simplicity of
all nontrivial zeros, even with a different \(k\) at each \(T\).

At \(k=N^2\) the first Palm marginal with cubic small-gap mass gives a
reference score at most \(C/N\). Its expectation uses only the first marginal.
There is no independence assumption for adjacent gaps. Convergence in law
against fixed bounded tests alone does not bound the arithmetic score at a
moving scale. This missing comparison is independent of the proof of the
Airy-grid rate. A multiple zero on the critical line affects the tie count and can leave
all Airy rates equal to zero.

## Verification scope

[PrimeAiryGrid](RH/PrimeAiryGrid.lean) treats the deterministic path test,
the exact barrier speed, the one-threshold capacity test, both cubic-cost
criteria and the finite two-sided estimate.
In particular, `rh_of_scaledCost` uses only the uniform cubic marginal bound
and the proposed lower estimate. The converse uses continuity and the
non-atomic positive-mass hypothesis at the origin.
The probability results have explicit path or marginal hypotheses.
[FineGapResolvent](Analysis/FineGapResolvent.lean) treats the exact tie decomposition,
the score threshold, the first-marginal model estimate and its conditional use.
The directed landscape, its identification with the extended determinant,
the classical Tracy–Widom asymptotic and the two logarithmic limits in this
note are paper arguments. The open prime bound and the moving-scale spacing
comparison remain unproved.
