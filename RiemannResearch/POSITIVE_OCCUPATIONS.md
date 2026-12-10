# Positive Pareto occupations, exact prime fields, and the remaining arithmetic targets

**Source and verification:** The initial 26-module positive-occupation/core package passed the full project and integrated build and was committed and pushed at [7b0b359a1accd8ee09a9d62176001b32aba67cdd](https://github.com/Cnoack3/RiemannResearch/commit/7b0b359a1accd8ee09a9d62176001b32aba67cdd). [Integrated BuildBuddy receipt](https://app.buildbuddy.io/invocation/e6f1ffac-12f7-48da-8353-1247c6523cbc). The [theorem catalog](POSITIVE_OCCUPATION_THEOREMS.md) lists the exact source modules. Finite identities, actual operator theorems, conditional law transfers, paper DPP consequences, and open arithmetic hypotheses retain their distinct scopes.

**Follow-through verification:** The three follow-through modules `PositiveOccupationResolvent`, `MellinOccupationResolvent`, and `ParetoCoreBrownianGridTransfer` passed their [targeted check](https://app.buildbuddy.io/invocation/c3f2b626-0e8d-4aa5-8034-84443f02d11d) with exit code zero and no warnings. This is a module-check receipt, not a full-project or published-checkpoint receipt; the initial 26-module checkpoint above is separate evidence.

**Capacity and defect verification:** The `MellinCapacityResolvent` and `PositiveCompressionDefect` package passed its [targeted check](https://app.buildbuddy.io/invocation/6278e6b6-3b55-4b08-908f-be506d848dfe) with exit code zero and no warnings. This is module verification, not a full-project or published-checkpoint receipt.

**Fixed-occupation limit verification:** The fixed-occupation limit module passed its [targeted check](https://app.buildbuddy.io/invocation/4b58b482-e276-4c3e-8b88-1002ba62d8b4) with exit code zero and no warnings. This is a module receipt; the final publication checkpoint records whole-project validation separately.


## 1. The construction keeps every legal arithmetic coordinate

Use the Pareto Hilbert space with mass
\[
P(n)=\frac1{n(n+1)},\qquad n\ge1,
\]
and raw residues \(r_d(n)=(n\bmod d)/d\), \(d\ge2\). Let \(e_j\) be the conductor-ordered orthonormal modes: mode \(j\) first appears at conductor \(j+2\). Their Mellin images \(\phi_j\) are orthonormal for
\[
d\mu(t)=\frac{dt}{2\pi}.
\]
Write \(F=\overline{\operatorname{span}}\{\phi_j:j\ge0\}\) for the full legal Mellin feature space. This notation does not assume that \(F\) is the entire ambient frequency Hilbert space.

The change replaces a fixed sparse selector by occupations
\[
0<\theta_j\le1,
\qquad A_\theta=\sum_{j\ge0}\theta_j\,\phi_j\otimes\phi_j.
\]
The diagonal series defines a positive contraction in the strong operator sense. Strict positivity preserves the closed feature span:
\[
\ker A_\theta=F^\perp,
\qquad \overline{\operatorname{ran}A_\theta}=F.
\]
At the finite arithmetic level, the inverse coefficient \(1/\sqrt{\theta_j}\) recovers each original mode from its weighted copy. [MellinPositiveOccupations](RH/MellinPositiveOccupations.lean) records that physical-span equality and its detection-energy consequences.

Each labeled mode satisfies \(A_\theta\phi_j=\theta_j\phi_j\). This is an eigenpair identity. It must be distinguished from a description of the complete spectrum: the ambient complement can supply a zero eigenspace, and when infinitely many weights tend to zero, zero is a spectral accumulation point even if the feature span is complete.

The checked theorem `operator_eq_iff_occupations_eq` also says that two occupation operators on this same labeled orthonormal family are equal exactly when all their weights are equal. All positive schedules nevertheless recover the same native prime fields below. Those recovered fields, and any conditional Airy laws transported through their exact identities, therefore cannot identify the occupation operator or its spectrum.

Preserving the closure of the range does not give a uniformly bounded inverse. If \(\theta_j\to0\), inversion along \(\phi_j\) costs \(1/\theta_j\), while inversion of the weighted feature coordinate costs \(1/\sqrt{\theta_j}\). This applies to the fixed harmonic and geometric schedules. A unit prefix controls the finite coordinates needed for a chosen prime array without asserting a global inverse estimate.

The [bounded operator construction](Analysis/PositiveOccupationOperator.lean) uses \(0\le\theta_j\le1\), without requiring \(\sum_j\theta_j<\infty\). It constructs the positive contraction, its adjoint identity, the labeled eigenpairs, and the strict-positive nullspace/range-closure statements. Global nuclearity is a separate consequence when the occupations are summable. For a continuous restriction \(R\), local summability of \(\sum_j\|R(\sqrt{\theta_j}\phi_j)\|^2\) gives the exact nuclear norm of the compression and of each discarded positive tail.

[MellinOccupationCompression](RH/MellinOccupationCompression.lean) instantiates this operator on the actual angular-frequency \(L^2\) modes. For its restriction to a window \(B\),
\[
\|R_B(\sqrt{\theta_j}\phi_j)\|^2=\theta_jm_j(B),
\qquad
\|A_{\theta,B}-A_{\theta,B,N}\|_1
=\sum_{j\ge N}\theta_jm_j(B).
\]
The formal norm is the project's extended nonnegative nuclear norm, with real nonnegative sums embedded by `ENNReal.ofReal`. These statements concern actual operators. They do not construct a probability measure on infinite point configurations or identify a count generating function with an operator Fredholm determinant.

[PositiveCompressionDefect](Analysis/PositiveCompressionDefect.lean) records the corresponding correction to the projection-only compression algebra. For self-adjoint \(A\) and a self-adjoint idempotent \(M\), write \(C=MAM\) and \(L=(I-M)AM\). Then
\[
C-C^2=M(A-A^2)M+L^*L.
\]
The ambient operator is not assumed idempotent: its intrinsic defect \(A-A^2\) remains in addition to spatial leakage. If \(M\) commutes with \(A\), the leakage vanishes while the intrinsic term remains. These are star-ring identities. Positivity of the terms requires the appropriate positive-contraction operator hypotheses; taking traces requires suitable trace hypotheses. Interpreting \(\operatorname{Tr}(C-C^2)\) as a DPP count variance also requires the continuum probability law and its count identity. No variance theorem or probability construction is supplied by this algebraic module.

The new [MellinOccupationKernel](RH/MellinOccupationKernel.lean) source makes the legal kernel explicit:
\[
K_\theta(t,u)=\sum_j\theta_j\phi_j(t)\overline{\phi_j(u)}.
\]
With the stated pointwise square-summability hypotheses, the source gives joint Borel measurability, Hermitian symmetry, the diagonal series, and an almost-everywhere integral representation of the actual compression. The harmonic, budget, prefix-budget, and prefix-harmonic schedules satisfy these pointwise hypotheses; `prefixHarmonic_pointwiseSummable` supplies the last provider. Under local square-column summability, the diagonal integral equals the compressed nuclear norm. These declarations passed the targeted kernel check. They concern the legal features; they do not assert an infinite envelope-free core kernel at critical zeros.

## 2. The occupation schedules solve different analytic tasks

### Harmonic occupations

For \(\theta_j=1/(j+1)\), the global occupation sum diverges. The legal prefix bound is uniform in the frequency:
\[
\sum_{j<n}|\phi_j(t)|^2\le4\log(n+1)+256.
\]
Abel summation gives
\[
\sum_{j\ge0}\frac{|\phi_j(t)|^2}{j+1}
\le C,\qquad C=4\log2+260.
\]
Consequently, for a finite-measure window \(B\),
\[
\sum_{j\ge0}\frac{m_j(B)}{j+1}\le C\mu(B),
\qquad m_j(B)=\int_B|\phi_j(t)|^2\,d\mu(t).
\]
[HarmonicPrefixBound](Analysis/HarmonicPrefixBound.lean) isolates the Abel estimate; [MellinHarmonicOccupations](RH/MellinHarmonicOccupations.lean) specializes it to the actual modes and proves the shrinking-window mass implication. This schedule keeps all arithmetic modes while making every bounded-window compression trace class in the analytic operator construction.

[MellinHarmonicGlobalTrace](RH/MellinHarmonicGlobalTrace.lean) goes beyond divergence of the occupation series: its checked theorem `harmonicOperator_traceNorm_top` states that the actual global operator has extended nuclear norm \(\infty\). The argument uses finite orthonormal diagonal tests through `HilbertNuclearDiagonalBound` and `PositiveOccupationGlobalTrace`. It never interprets a nonsummable totalized real series as infinity. Global nonnuclearity and locally nuclear compressions coexist here.

### Explicit geometric budget

The weights
\[
\theta_j^{\mathrm{budget}}=
\frac{2^{-j}}{4\log(j+2)+256}
\]
give the simpler termwise bound \(\theta_j^{\mathrm{budget}}|\phi_j(t)|^2\le2^{-j}\). Hence the diagonal is at most two and
\[
\sum_{j\ge N}\theta_j^{\mathrm{budget}}m_j(B)
\le2^{1-N}\mu(B).
\]
The global occupations are summable, so this case fits the nuclear operator construction directly. [MellinBudgetOccupations](RH/MellinBudgetOccupations.lean) records the scalar diagonal, local tail, and preserved-span statements.

### A full prefix with a positive geometric tail

For a finite computation, use
\[
\theta_j^{(N)}=2^{-\max(j-N,0)}.
\]
All modes remain present; \(j\le N\) has occupation one; and \(\sum_j\theta_j^{(N)}=N+2\). Every prescribed complete finite conductor prefix eventually lies in the unit-occupation part. This removes inverse-weight amplification from that finite recovery while retaining a positive tail on all later modes.

At each fixed \(N\) the global operator is nuclear. As \(N\to\infty\), the occupations tend to one and recover the full projection. The full projection has the earlier infinite local-trace obstruction on positive-measure bounded windows. The finite-regularization and full-projection limits therefore have different Fredholm domains.

### Complete active prefixes with explicit local budgets

Two further schedules keep every working coordinate at occupation one and give a quantitative local bound:
\[
\theta_j^{\mathrm{pb},N}=
\begin{cases}
1,&j<N,\\
2^{-(j-N)}/[4\log(j+2)+256],&j\ge N,
\end{cases}
\qquad
\theta_j^{\mathrm{ph},N}=
\begin{cases}
1,&j<N,\\
1/(j+1),&j\ge N.
\end{cases}
\]
The prefix-budget schedule has finite global occupation sum. Its entire diagonal is at most \(4\log(N+1)+258\): the full head contributes at most \(4\log(N+1)+256\), and the normalized tail contributes at most two. [MellinPrefixBudget](RH/MellinPrefixBudget.lean) also gives the same local bound multiplied by \(\mu(B)\), and a vanishing-mass theorem for growing cutoffs whose actual local budgets tend to zero.

The prefix-harmonic schedule has infinite global occupation sum at every stage. Its exact local mass is the full prefix mass plus the remaining harmonic tail. The source bounds this by
\[
[4\log(N+1)+4\log2+516]\mu(B).
\]
[MellinPrefixHarmonicOccupations](RH/MellinPrefixHarmonicOccupations.lean) records these statements. This schedule combines infinite-particle eligibility with exact finite recovery on the active prefix. The continuum DPP law remains a separate construction.

The companion checked theorem `prefixHarmonicOperator_traceNorm_top` states that every such prefix-harmonic global operator has extended nuclear norm \(\infty\). This is a checked actual operator statement; it does not itself construct an infinite-particle probability law.

## 3. Exact prime recovery uses finite cores at every real height

Define the arithmetic core from its finite conductor formula:
\[
q_j(t)=\sum_{d=2}^{j+2}a_{jd}
\big(d^{-1}-d^{-1/2}e^{-it\log d}\big).
\]
Then \(\phi_j(t)=Z(t)q_j(t)\), where \(Z(t)=\zeta(1/2+it)/(1/2+it)\). For a prime \(p\), the complete finite mode expansion is
\[
r_p=\sum_{j<p-1}c_{p,j}e_j,
\qquad c_{p,j}=\langle e_j,r_p\rangle_P.
\]
Inverting the finite real coefficient matrix gives, for every real \(t\),
\[
\sum_{j<p-1}c_{p,j}q_j(t)
=p^{-1}-p^{-1/2}e^{-it\log p}.
\]
This identity is valid at an ordinate where \(\zeta(1/2+it)=0\). It evaluates the explicit finite cores and never divides a legal Mellin feature by its envelope. It also does not require an infinite core sum to converge at a zero.

The distinction is essential at the infinite level. The harmonic bound on \(\sum_j\theta_j|\phi_j(t)|^2\) controls the core sum after division by \(|Z(t)|^2\) only where \(Z(t)\ne0\). At a critical zero it gives no information on whether \(\sum_j\theta_j|q_j(t)|^2\) is finite. The legal weighted kernel still has a zero row. A previous sparse all-ordinate core-kernel statement therefore cannot be transferred to the full harmonic core family without another proof. Each prime recovery here uses only its complete finite labeled prefix.

With \(q_j^\theta=\sqrt{\theta_j}q_j\), the positive weights cancel inside that finite sum:
\[
\boxed{
\sqrt2\cos(t\log p)=\sqrt{2p}
\left[p^{-1}-\Re\sum_{j<p-1}
\frac{c_{p,j}}{\sqrt{\theta_j}}q_j^\theta(t)\right].
}
\]
[ParetoCorePrimeRecovery](RH/ParetoCorePrimeRecovery.lean) gives the raw-symbol, positive-sign complex phase, real reward, and occupation-independence identities.

[ParetoCoreCoordinates](RH/ParetoCoreCoordinates.lean) makes the labeling consistent across ranks. The triangular coefficient array proves that enlarging the enclosing conductor prefix leaves each already present mode symbol unchanged. The canonical \(q_j\) is defined at its first finite rank, and one common rank-\(N\) core vector supplies every raw-conductor reconstruction within that prefix. This is an identity between finite restrictions of a labeled family, not a random-series limit.

The input contains the labeled arithmetic basis and its coefficients. A DPP law alone does not specify this metadata: feature-basis changes and gauge transformations can preserve correlation laws. The sampled ordinate in the native construction also remains an actual zero occurrence from the original empirical law; it is not replaced by a random particle of the weighted DPP.

## 4. The existing finite fields and horizontal marks are preserved

Apply the prime identity in every original row-major prime cell. A common complete prefix must cover the largest prime: \(N\ge p_{\max}-1\). Counting prime slots alone does not determine this conductor rank.

The recovered cell equals the original \(\sqrt2\cos(\gamma\log p_{i,r})\) for every sampled occurrence ordinate \(\gamma\). [ParetoCorePassage](Analysis/ParetoCorePassage.lean) propagates this identity through the existing interpolation, switched-path scores, last-passage supremum, centered endpoint field, scalar coordinate, and empirical joint occurrence law. It preserves the row order, common clock, endpoints, and multiplicities.

The marked tracks retain the original horizontal displacement \(d=\Re\rho-1/2\). Their native amplitude is multiplied by the same recovered phase reward. [ParetoCoreMarkedPassage](Analysis/ParetoCoreMarkedPassage.lean) proves equality of the orbit, reflected-cosh, and signed-exponential observations and their complete signed differences. Phase recovery neither determines nor erases the horizontal mark.

[ParetoCoreAiryTransfer](Analysis/ParetoCoreAiryTransfer.lean) transfers the existing conditional weak limits. Its parameters `brownian` and `sheet` are law families; their names do not certify Brownian motion, independence, or an Airy law. The intended instantiation is genuine Brownian last passage and its DOV Airy-sheet limit. The marginal theorem assumes `CubicStrongRows` and convergence of `brownian` to `sheet`. The general joint theorem requires `ScheduleLimits`, convergence of the `brownian` field marginal, and all three `JointComparisons`. The existing cubic arithmetic transfer is supplied; the remaining coupling and law-identification inputs are not discharged by recovery. The exact finite bridge requires only strict positivity of the occupations and contributes zero reconstruction error. It proves neither an actual-zero sine–Palm law nor uniform integrability of marked first moments.

A further marginal interface, [ParetoCoreBrownianGridTransfer](Analysis/ParetoCoreBrownianGridTransfer.lean), makes the intended Brownian input explicit. `coreFieldLaw_tendsto_of_brownian_grid` assumes eventual scalar KMT row certificates with common constants, actual `BrownianRowsLaw` certificates, and convergence of the resulting Brownian field laws. The KMT and Brownian realizations may use separate probability spaces, depending on the integer row count. `coreFieldLaw_tendsto_of_scalar_kmt` instead takes a single `KMTTheoremOneAt μ Cells.rewardLaw` provider and obtains the finite cubic KMT grids from it. The Brownian row certificates include standard Brownian laws and independence of the whole rows; their provider and the Brownian-to-target weak limit remain inputs. The theorem retains the native decreasing row order and cubic mesh and applies to any height-dependent strictly positive occupations. Its conclusion is the recovered field marginal on a compact window. It supplies neither a new proof of the KMT or DOV theorem nor joint scalar/field independence, horizontal-mark tightness, or marked first-moment control.

For approximate readings, finite Parseval gives the coefficient cost
\[
\mathfrak c_p(\theta)=\sum_{j<p-1}\frac{|c_{p,j}|^2}{\theta_j}.
\]
If the occupation is one throughout this prefix, then
\[
\mathfrak c_p(\theta)=\|r_p\|_P^2\le\frac{\log p}{p},
\qquad
|\Delta X_p|^2\le2\log p\sum_{j<p-1}|\Delta q_j^\theta|^2.
\]
Harmonic weights instead give the paper specialization
\[
|\Delta X_p|^2\le2(p-1)\log p\sum_{j<p-1}|\Delta q_j^\theta|^2.
\]
The source modules [ParetoCoreRecoveryCost](RH/ParetoCoreRecoveryCost.lean) and [ParetoPrefixRecoveryCost](RH/ParetoPrefixRecoveryCost.lean) record the generic and unit-prefix costs. The generic unit-prefix theorem applies to geometric, budget, and harmonic tails alike; it places no condition on weights beyond the finite prime prefix. A local trace-norm tail does not provide these pointwise core errors at sampled zero ordinates.

For a marked cell, the original amplitude multiplies the recovered cosine reward. Its squared perturbation bound acquires the squared amplitude as well. The finite unit-prefix estimate controls phase reconstruction; it does not bound a possibly growing off-line cosh or exponential mark.

### An RH-sensitive endpoint is preserved exactly

The raw reflected origin is a different observable from the centered Airy field:
\[
R^\theta_{n,m}(d,\gamma)
=\frac{P(\text{recovered reflected rows};0,1)}{\sqrt m}.
\]
[ParetoCoreReflectedOrigin](Analysis/ParetoCoreReflectedOrigin.lean) identifies it exactly with the original native reflected origin. For \(n,m>0\), critical-line labels satisfy \(|R^\theta_{n,m}(0,\gamma)|\le\sqrt2\). For every fixed \(d\ne0\) and \(\gamma>0\), the cubic sequence \(R^{\theta_n}_{n,n^3}(d,\gamma)\) tends to \(+\infty\), using the existing prime-row visibility theorem. The weights may vary with \(n\), provided they stay positive.

The checked `coreMarkedObservation_origin` relates this raw observable to the same centered field, whenever the endpoint domain contains \((0,0)\) and \(m>0\):
\[
S^\theta_T(0,0)
=n^{1/6}\big(\sqrt m\,R^\theta_{n,m}(d,\gamma)-2\sqrt n\big),
\qquad n=\mathrm{rows}(T),\ m=\mathrm{mesh}(T).
\]
Thus the RH-sensitive detector is already present at an explicitly normalized endpoint of the recovered field. Its every-label upper-bound requirement remains stronger than a typical-law weak limit.

The transported RH criterion asks for a **single common upper bound**:
\[
\exists B\in\mathbb R\;\forall H\in\mathbb R\;\exists T\ge H\;
\forall\rho\in\mathcal Z_{\le T},\qquad
R^{\theta_T}_{\mathrm{rows}(T),\mathrm{mesh}(T)}
  (\Re\rho-1/2,\Im\rho)\le B.
\]
The source equates this statement with RH by exact transport of the existing criterion. It also preserves arbitrary finite weighted positive-excess sums without an averaging or absolute-value relaxation. Proving the common cofinal bound remains open. Typical-law or weak Airy convergence cannot replace this every-label assertion, which is designed to retain a fixed exceptional zero.

## 5. Uniform bounded density gives an empty microscopic DPP limit

Let \(I\) be a bounded measurable unfolded window and \(T>1\). Under
\[
t=c+\frac{2\pi x}{\log T},
\]
the kernel relative to \(dx\) acquires the factor \(1/\log T\), because the original reference measure is \(dt/(2\pi)\). Thus a physical diagonal bound by \(C\) gives
\[
\operatorname{Tr}A^{\mathrm{unf}}_{\theta,T,c,I}
\le\frac{C|I|}{\log T}\longrightarrow0,
\]
uniformly in \(c\). For the harmonic construction, \(C=4\log2+260\); for the budget construction, \(C=2\).

Once the corresponding continuum DPP law is supplied, its expected count equals this trace and
\[
\Pr\{X^{\mathrm{unf}}_{\theta,T,c}(I)>0\}
\le\frac{C|I|}{\log T}.
\]
Therefore fixed occupations of these types have an empty GUE-scale limit once that law is constructed. The underlying feature span and the recovered native prime field remain unchanged. The new [MellinOccupationUnfolding](RH/MellinOccupationUnfolding.lean) source gives the exact angular mass of \((c+2\pi a/\log T,c+2\pi b/\log T]\) as \((b-a)/\log T\), and the harmonic compression's actual nuclear-norm convergence for arbitrary moving centers and heights tending to infinity. The module passed the targeted package check. The empty-law consequence additionally uses the DPP probability bridge and must not be described as an infinite configuration-law theorem proved by the mass or compression modules.

The unit-prefix constructions allow the cutoff to grow while preserving the same conclusion. The budget and harmonic variants respectively give
\[
\frac{|I|[4\log(N(T)+1)+258]}{\log T},
\qquad
\frac{|I|[4\log(N(T)+1)+4\log2+516]}{\log T}
\]
as local upper bounds. Both tend to zero if \(\log(N(T)+1)/\log T\to0\). Exact native prime recovery holds at the same time whenever \(N(T)\ge p_{\max}(T)-1\).

The new [ParetoCoreNativeBudget](Analysis/ParetoCoreNativeBudget.lean) source supplies this schedule specialization. Set \(D=3nm\) and choose \(N=\operatorname{orderedPrime}(D)\), the first omitted prime in the zero-based native array. Every cell prime is below \(N\), so its full recovery prefix has occupation one. The module proves
\[
\log(N+1)\le D+2,
\qquad
\frac{\log(N(T)+1)}{\log T}\longrightarrow0
\]
under the existing `ScheduleLimits`. For the native cubic clock, the checked theorem `nativePrefixBudgetCompression_affine_traceNorm_tendsto_zero` in the unfolding module then gives convergence of the actual window-compression norm for every fixed interval and arbitrary moving center. No new arithmetic comparison premise is introduced, and the probability-law conclusion retains its separate bridge. These declarations passed the targeted package check.

The same diagonal budget yields a necessary growth constraint. If \(\log(N(T)+1)/\log T\to\alpha\) and the unfolded prefix-budget diagonal at the chosen centers tends to one, the checked theorem `quarter_le_log_rank_of_unit_diagonal` gives \(\alpha\ge1/4\). An interval trace tending to its positive length gives the same inequality by a paper limit argument. Neither statement claims sharpness or sufficiency for a sine limit. These bounds hold uniformly in the center and do not replace the existing stronger rank obstruction for uniformly averaged physical centers. The prior centered-sine and \([0,1]\)-band obstructions for the original prefix family retain their stated chart and operator gauge; they are not gauge-invariant DPP-law obstructions.

On paper the harmonic DPP still has infinitely many particles globally. Indeed, its bounded-window means tend to infinity along an exhaustion because the global occupation sum diverges. For a DPP, the count variance is at most its mean. Chebyshev's inequality then shows that the total count exceeds every fixed integer almost surely. This argument uses the DPP law; infinite expectation alone would not suffice for a general random count.

### Weighted probes in the specified Montgomery chart

The checked [MellinOccupationFourierBand](RH/MellinOccupationFourierBand.lean) module builds \(B_{\theta,T}\) from the actual public unfolded modes in the fixed chart \(t=T+2\pi x/\log T\), with its unchanged phase convention. For \(T>1\) and \(0\le\theta_j\le1\), it states
\[
\Re\langle w_+,B_{\theta,T}w_+\rangle\le\frac8{\log T},
\qquad \|B_{\theta,T}w_+\|^2\le\frac8{\log T},
\qquad B_{\theta,T}w_-=0,
\]
where \(w_+=\mathcal F\mathbf1_{[0,1]}\) and \(w_-=\mathcal F\mathbf1_{[-1/2,-1/4]}\), using negative-exponential Fourier synthesis. The positive-band and centered sine target projections respectively fix these probes. The declarations are `occupation_positiveBandProbe_quadratic_le`, `occupation_positiveBandProbe_energy_le`, and `occupationOperator_sineProbe`; no global summability of occupations is assumed. Their targeted verification passed in the weighted Fourier-band receipt above. These are probe statements in this chart and gauge, without an arbitrary-center extension or a gauge-invariant DPP-law no-go claim.

## 6. The RH capacity is preserved but remains an arithmetic target

Let \(\alpha_j=\langle e_j,\mathbf1\rangle_P\), and set
\[
\Delta_\infty=1-\sum_j|\alpha_j|^2,
\qquad C(\theta)=\sum_j\theta_j|\alpha_j|^2.
\]
The exact occupation-loss decomposition is
\[
1-C(\theta)=\Delta_\infty+
\sum_j(1-\theta_j)|\alpha_j|^2.
\]
For the prefix-geometric schedule, \(C(\theta^{(N)})\to1-\Delta_\infty\). The source theorem `riemannHypothesis_of_prefixGeometric_energy` assumes convergence to one and then invokes the existing mode-Parseval RH criterion. Constructing positive weights proves neither that limit value nor the vanishing of the original arithmetic residual.

The prefix-budget and prefix-harmonic schedules have exactly the same energy limit, by the general theorem for occupations in \([0,1]\) that equal one on increasingly long complete prefixes. Their conditional RH endpoints likewise retain saturation at one as the hypothesis. The tail choice changes the local analytic budget and total-particle regime, while the arithmetic residual is unchanged.

The capacity limit concerns one scalar observable. For a fixed window \(B\), every unit-prefix schedule satisfies
\[
\operatorname{Tr}A_{\theta^{(N)},B}\ge\sum_{j<N}m_j(B).
\]
Thus, whenever the full-prefix mass diverges on that window, the local traces of these stages diverge as well. At paper level, once the DPP laws are supplied, \(\operatorname{Var}X_N(B)\le\mathbb E X_N(B)\) and Chebyshev's inequality imply \(X_N(B)\to\infty\) in probability. There is then no locally finite fixed-window process limit. This leaves the scalar capacity convergence and the separately shrinking GUE-window conclusions intact; the prefix exhaustion does not itself define a single locally finite full-projection DPP.

[PositiveOccupationResolvent](Analysis/PositiveOccupationResolvent.lean) and its actual Mellin specialization [MellinOccupationResolvent](RH/MellinOccupationResolvent.lean) give an operator realization of regularized capacity. For occupations in \([0,1]\), \(\varepsilon>0\), and \(\eta_j=\theta_j/(\theta_j+\varepsilon)\), set
\[
Q=A_\eta,\qquad R=\varepsilon^{-1}(I-Q).
\]
The declarations `shiftedOperator_comp_regularizedInverse`, `regularizedInverse_comp_shiftedOperator`, and `operator_comp_regularizedInverse` prove
\[
(A_\theta+\varepsilon I)R=R(A_\theta+\varepsilon I)=I,
\qquad A_\theta R=Q.
\]
For every ambient vector \(f\), `resolvent_capacity` gives the convergent quadratic series
\[
\Re\langle f,A_\theta Rf\rangle
=\sum_j\frac{\theta_j}{\theta_j+\varepsilon}
|\langle\phi_j,f\rangle|^2.
\]
Neither global trace finiteness nor completeness of the legal mode span is assumed. On its orthogonal complement, \(R\) is explicitly \(\varepsilon^{-1}I\); the ambient identity has not been replaced by the legal-space projection. These fixed-\(\varepsilon\) results allow zero occupations.

[MellinCapacityResolvent](RH/MellinCapacityResolvent.lean) supplies the distinguished vector itself. The actual angular-frequency `capacityTarget` is represented by
\[
h(t)=\frac{1}{1/2+it}=\mathcal M\mathbf1(t),\qquad
\|h\|^2=1,\qquad
\langle\phi_j,h\rangle=\alpha_j=\texttt{modeAlpha}(j).
\]
The declarations `capacityTargetFeature_eq_mellin`, `capacityTarget_norm_sq`, and `capacityTarget_coefficient` establish these identities in the same ambient \(L^2(dt/(2\pi))\) used by the occupation operator. With \(\Delta_\infty=\texttt{limitEnergy}\), the exact resolvent defect is
\[
1-\Re\langle h,A_\theta(A_\theta+\varepsilon I)^{-1}h\rangle
=\Delta_\infty+
  \sum_j\frac{\varepsilon}{\theta_j+\varepsilon}\alpha_j^2.
\]
The complete regularization series is summable. The finite-\(\varepsilon\) identities allow zero occupations, which retain their full coefficient loss.

The conditional endpoint `riemannHypothesis_of_capacityTarget_resolvent_tendsto` fixes one occupation sequence \(0\le\theta_j\le1\) and assumes that its actual capacities tend to one along a sequence \(\varepsilon_n>0\); it then concludes RH through the existing residue Parseval criterion. It does not assume or prove \(\varepsilon_n\to0\), and it does not construct a sequence satisfying capacity saturation. The separate fixed-occupation limit below evaluates the regularization loss while retaining the arithmetic residual. Harmonic weights give factors \(1/[1+\varepsilon(j+1)]\). Saturation at one remains the arithmetic obligation. This resolvent regularizes the occupation operator and supplies no arithmetic identification with the spectrum of an unbounded Hilbert–Pólya Hamiltonian.

[MellinCapacityResolventLimit](RH/MellinCapacityResolventLimit.lean) fixes one strictly positive occupation sequence \(\theta_j>0\) and a positive sequence \(\varepsilon_n\to0\). The declaration `capacityTarget_regularization_tendsto_zero` gives
\[
\sum_j\frac{\varepsilon_n}{\theta_j+\varepsilon_n}\alpha_j^2\longrightarrow0.
\]
With \(\theta_j\le1\), `capacityTarget_resolvent_tendsto_capturedEnergy` then gives the actual operator-capacity limit
\[
\Re\langle h,A_\theta(A_\theta+\varepsilon_n I)^{-1}h\rangle
\longrightarrow1-\texttt{limitEnergy}.
\]
The proof uses summable coefficient squares and dominated convergence for series. It requires neither a uniform positive lower bound on \(\theta_j\) nor summability of the occupations. It supplies no convergence rate and does not make `limitEnergy` vanish. The occupation sequence is fixed: no simultaneous limit with a height-dependent prefix, interchange of growing-cutoff and epsilon limits, or strong-operator convergence is asserted.

There is a direct obstruction for the actual operator, independent of the chosen positive schedule. The checked module [MellinOccupationSpectralObstruction](RH/MellinOccupationSpectralObstruction.lean), `MellinOccupations.operator_cannot_cover_zeta_zeros`, specializes the existing bounded-operator theorem: for \(0\le\theta_j\le1\), \(A_\theta\) cannot have a nonzero eigenvector with eigenvalue \(-i(\rho-1/2)\) for every actual nontrivial zero \(\rho\). No RH assumption is used. This rules out the bounded occupation operator itself as an unscaled zero-spectrum Hamiltonian; it does not exclude a bounded resolvent transform of an independently constructed unbounded operator. The required domain and arithmetic spectral identity are not supplied by this specialization. The specialization passed the targeted package check.

For Hilbert–Pólya, the labeled eigenvalues of the occupation operator are chosen weights. On the closed feature span, the paper diagonal reciprocal model has harmonic eigenvalues \(j+1\), or geometric eigenvalues \(2^j\) for the fixed schedule \(\theta_j=2^{-j}\), with their corresponding diagonal domains. Their counting functions do not have the zeta asymptotic. Matching an asymptotic by a different chosen sequence would still supply no normalized completed-zeta identity.

The existing shifted-zeta seed, canonical-system, Jacobi-domain, resolvent-trace, central-moment, and exact-support routes remain the substantive arithmetic program. An independently specified self-adjoint operator and a normalization identifying every transformed nontrivial zero are still required.

## Appendix: the precise harmonic tail and the remaining law bridge

Let \(S_n(B)=\sum_{j<n}m_j(B)\), with \(S_n(B)\le\mu(B)[4\log(n+1)+256]\). Finite Abel summation followed by \(M\to\infty\) gives
\[
\sum_{j\ge N}\frac{m_j(B)}{j+1}
=-\frac{S_N(B)}{N+1}
  +\sum_{k\ge N+1}\frac{S_k(B)}{k(k+1)}.
\]
The terminal term tends to zero because \(S_n=O_B(\log(n+1))\). Drop the nonpositive first term and use
\[
\sum_{k\ge N+1}\frac1{k(k+1)}=\frac1{N+1},
\]
together with
\[
\sum_{k\ge N+1}\frac{\log(k+1)}{k(k+1)}
=\frac{\log(N+2)}{N+1}
 +\sum_{k\ge N+2}\frac{\log(1+1/k)}k
\le\frac{\log(N+2)+1}{N+1}.
\]
The final inequality uses \(\log(1+x)\le x\) and the integral comparison for \(\sum_{k\ge N+2}k^{-2}\). Therefore
\[
\sum_{j\ge N}\frac{m_j(B)}{j+1}
\le\mu(B)\frac{4\log(N+2)+260}{N+1}.
\]
The checked modules `Analysis/HarmonicTailBound.lean` and `RH/MellinHarmonicTail.lean` state this exact shifted rate. The latter has separate diagonal, local-mass, and actual compression-norm bounds: `harmonicDiagonal_tail_le`, `harmonicLocalMass_tail_le`, and `harmonicCompression_tail_bound`. These declarations passed the targeted package check.

There is also a useful paper consequence for the explicit legal kernel. Cauchy–Schwarz bounds its off-diagonal tail uniformly by
\[
\left|\sum_{j\ge N}\frac{\phi_j(t)\overline{\phi_j(u)}}{j+1}\right|
\le\frac{4\log(N+2)+260}{N+1},\qquad t,u\in\mathbb R.
\]
Since each finite feature sum is continuous, this gives a continuous harmonic legal kernel on \(\mathbb R^2\). That continuity is a paper corollary here. The continuum determinantal law, its uniqueness, and the operator-Fredholm generating-function identity still require the separately stated standard probability construction; none is newly formalized by these source modules. The local nuclear tail also gives no pointwise accuracy estimate for sampled envelope-free core coordinates.

## Published interfaces

The following sources provide the standard probabilistic interfaces used in this note. Their results are distinct from the specific all-mode Pareto estimates and exact finite core identities cataloged above. The new Lean modules do not import or re-prove these papers.

| Published source | Interface used here | Formalization boundary |
|---|---|---|
| Duncan Dauvergne, Janosch Ortmann, and Bálint Virág, [*The directed landscape*](https://arxiv.org/abs/1812.00309), *Acta Mathematica* **229** (2022), 201–285. | Brownian last passage converges to the directed landscape, including construction of the Airy sheet. This supplies the intended Brownian LPP-to-Airy-sheet limit. | The Lean transfer still takes the comparison laws, strong-row coupling, and law limit as explicit inputs. Naming parameters `brownian` and `sheet` does not identify them with these published objects. The separate-grid consumer also accepts genuine `BrownianRowsLaw` certificates explicitly; their existence and the published weak limit remain supplied hypotheses. |
| Alexander Soshnikov, [*Determinantal random point fields*](https://arxiv.org/abs/math/0002099). | Existence and weak-convergence criteria for determinantal fields in the Hermitian, locally trace-class positive-contraction setting. | This is the analytic bridge from the stated operator/kernel hypotheses to a continuum configuration law and its limit. The present modules do not construct that probability law or formalize the operator-Fredholm probability identity. |
| J. Ben Hough, Manjunath Krishnapur, Yuval Peres, and Bálint Virág, [*Determinantal Processes and Independence*](https://arxiv.org/abs/math/0503110), *Probability Surveys* **3** (2006), 206–229. | A window count has the distribution of a sum of independent Bernoulli variables whose parameters are the compressed-kernel eigenvalues. Thus \(\operatorname{Var}X(B)=\sum_j\lambda_j(1-\lambda_j)\le\sum_j\lambda_j=\mathbb EX(B)\). | The variance bound supports the paper count consequences after the DPP law is supplied. It does not replace the actual Pareto local-mass estimates, the marked first-moment hypotheses, or the every-label RH bound. |


### New fixed-dictionary arithmetic input

The source review of [b79c5432](https://github.com/Cnoack3/RiemannResearch/commit/b79c543274c41ad6513c7b48ab04653c4edd8bcd) identifies an unconditional finite integer-base critical FMZ endpoint and quantitative bounds uniform over the critical Sobolev unit ball. In [FMZPrimeAdaptiveRate.lean](https://github.com/Cnoack3/RiemannResearch/blob/b79c543274c41ad6513c7b48ab04653c4edd8bcd/RiemannResearch/Analysis/FMZPrimeAdaptiveRate.lean), the quantifiers fix the dimension and prime dictionary before choosing the constant and eventual height threshold. Uniformity in the test therefore permits height-dependent tests in that fixed coefficient space, but it does not by itself permit a growing prime dictionary.

Applying those estimates to the native array still requires an explicit budget for its dimension, largest primes, Fourier approximation or critical Sobolev norm, prime-power bias, and the conversion from height normalization to occurrence normalization. These are useful arithmetic inputs for that application. They do not discharge the strong Brownian-row coupling, the joint-law comparisons, or the every-label reflected-origin RH bound in this update. This paragraph records source scope at the cited revision; the new occupation package does not claim to re-prove the FMZ development.


## Provider and integration audits

The following source audits make the remaining interfaces concrete. They distinguish existing checked declarations, newly checked consumers, external analytic providers, and paper deductions. They do not introduce new assumptions into the Lean theorems.

| Note | Purpose |
|---|---|
| [Brownian providers and native calibration](BROWNIAN_DPP_PROVIDER_OBLIGATIONS.md) | Actual Brownian row certificates, cosine KMT coupling, DOV identification, and the native clock. |
| [Exact Brownian-grid transfer interface](BROWNIAN_GRID_FOLLOWTHROUGH.md) | The three precise marginal consumers, their probability spaces, hypotheses, and error normalization. |
| [Continuum DPP law providers](DPP_LAW_PROVIDER_OBLIGATIONS.md) | The smaller summable-occupation mixture task, harmonic spatial exhaustion, and the separate intrinsic operator determinant bridge. |
| [Integrated spectral and residue audit](INTEGRATED_SPECTRAL_RESIDUE_AUDIT.md) | The actual constant target, finite certificates, full-zero residual criteria, and fractional compression defect. |
| [Rational-rank FMZ and the native array](FMZ_RATIONAL_RANK_NATIVE_AUDIT.md) | Exact source constants and the explicitly unformalized growing-dictionary deduction; the other signed-row and observable costs remain. |
