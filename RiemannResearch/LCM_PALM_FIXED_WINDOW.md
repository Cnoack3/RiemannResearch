# Which zeros can a fixed reduced-Palm window detect?

Write \(D_j=\mathrm{lcm}(1,\ldots,j+4)\), \(L_j=\log D_j\) and \(N_j=D_j-1\). The unfolded coordinate is \(x\), the angular Mellin frequency is \(\gamma+2\pi x/L_j\), and the Fourier frequency in the Plancherel convention is \(\gamma/(2\pi)+x/L_j\).

The [quantitative multiplicity test](LCM_PALM_MULTIPLICITY_THRESHOLDS.md) gives the explicit Lean thresholds and height conditions. Its separate paper argument estimates the full lost-mode contribution from below and isolates the remaining projection error.

## The first-site witness

Let \(f=e_1-P_Ve_1\), where \(V\) is the physical legal closure. A zero \(\rho=\beta+i\tau\) with \(\beta>1/2\) gives
\[
  \|f\|^2\ge(2\beta-1)|1-2^{-\rho}|^2/|\rho|^2>0.
\]
Plancherel gives the same total energy for its Fourier transform \(\widehat f\). If \(I\subset[-R,R]\), the Fourier footprint \(\gamma_j/(2\pi)+I/L_j\) has measure at most \(2R/L_j\). Absolute continuity of the integral of \(|\widehat f|^2\) shows its energy on that footprint tends to zero, for every choice of centers \(\gamma_j\). This argument applies to every fixed physical vector. The deficit operator varies with the stage. Its trace need not share the localization behavior of a fixed vector.

## A multiple zero at the anchor

Here is a direct estimate which avoids the log-divisor mesh. Write \(D=N+1\) and \(L=\log D\ge1\). A unit legal vector is represented by a periodic function \(f(n)\) on integers \(n\ge1\), having coefficients on the nonzero residue classes and zero value on the zero class. Give it Pareto weights \(1/[n(n+1)]\). Its physical lift \(v(y)=e^{-y/2}f(\lfloor e^y\rfloor)\), \(y\ge0\), has \(L^2(dy)\) norm one. At a critical zero of multiplicity at least two, the zeroth and first angular Mellin moments vanish for each legal trial.

On \([0,L]\), Cauchy–Schwarz gives \(\int y^2|v(y)|\,dy\le L^{5/2}/\sqrt5\). On the interval \(\log(qD)\le y<\log((q+1)D)\) with \(q\ge1\), substitution \(u=e^y\) gives weight \(u^{-3/2}du\). The squared-norm bound on the first period gives
\[
  \sum_{r=1}^{D-1}|f(r)|
  \le\Big(\sum_{r=1}^{D-1}r(r+1)\Big)^{1/2}\le D^{3/2}.
\]
The contribution from this interval is at most \(q^{-3/2}L^2(1+\log(q+1))^2\). Summing over \(q\) gives an absolute constant times \(L^2\). For \(h=2\pi x/L\), subtract the constant and linear terms of \(e^{-ihy}\) in the evaluation pairing. The real-variable Taylor estimate \(|e^{-ihy}-1+ihy|\le h^2 y^2/2\), together with the chart normalization \(L^{-1/2}\), bounds the modulus of the normalized evaluation by \(C x^2\), uniformly in \(N\) and in the choice of unit legal vector. Taking its squared supremum gives the quartic diagonal bound.

The reduced sine diagonal equals \(\pi^2x^2/3+O(x^4)\). Choose a fixed positive \(a\) sufficiently small that the reduced diagonal exceeds the quartic bound throughout \([a,2a]\). Convergence of the auxiliary window trace now gives an eventually positive lower bound for \(\Delta_{N_j,\gamma,[a,2a]}\). The interval can always be chosen inside \( [0,1/64] \). At a critical anchor the finite diagonal deficit is nonnegative. Enlarging the window therefore shows that the same prescribed window \( [0,1/64] \) detects every multiple critical zero, with an eventual lower bound at each such anchor. The proof applies at a hypothesized multiple zero on the critical line. It neither produces such a zero nor takes an off-line zero as its anchor.

## Remaining arithmetic estimates

The direct estimate addresses one implication at a multiple critical anchor. The converse requires a matching lower bound on legal trials at simple critical anchors. The proposed full polynomial-mode limit has that implication, but the finite divisor approximation and its uniform error must be established. An off-line zero yields the global first-site witness above. No argument here forces that zero to produce a multiple critical-line zero, or gives a separate positive trace lower bound on a fixed microscopic window.
