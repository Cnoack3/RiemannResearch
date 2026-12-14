# Prime-transform verification, 14 December 2026

## Outcome and provenance

The analytic development requested from the 13 December starting point was already
published. This receipt records a follow-up verification of the existing source;
it adds no mathematical theorem and does not discharge the remaining RH estimate.

- Starting point: [280f9ffe](https://github.com/Cnoack3/RiemannResearch/commit/280f9ffe8c1f36d3390b95b149e12498ae6e6c76).
- Shifted Poisson and actual finite-reading germs:
  [9f864b17](https://github.com/Cnoack3/RiemannResearch/commit/9f864b178589d36d691dcbfa85fd7c24fc4e9805).
- Scalar endpoint and original-variable derivative:
  [d7d72a49](https://github.com/Cnoack3/RiemannResearch/commit/d7d72a49c3acbcc1791b7aa3802102fcd1b9b3fb).
- Checked mathematical source: [12e21f7c05cec44499b48259eab7edbefb0bf18a](https://github.com/Cnoack3/RiemannResearch/commit/12e21f7c05cec44499b48259eab7edbefb0bf18a).

## Exact mathematical scope

For real $A>0$ and $B>0$, the original integral satisfies
$$
\frac{\partial I}{\partial B}(A,B)
=\int_0^\infty -t^{-3/2}e^{-At-B/t}\,dt
=-\sqrt{A/B}\,I(A,B).
$$
The proof uses $t=x^2$, $B=b^2$, dominated differentiation, and
$x=b/(\sqrt A\,s)$, equivalent to $t=B/(As)$ in the original variable.
The Gaussian normalization is $I(A,0)=\sqrt{\pi}/\sqrt A$.
Holomorphic uniqueness extends the evaluated integral to $\Re A>0$:
$$
I(A,B)=\frac{\sqrt\pi}{\sqrt A}\exp(-2\sqrt A\sqrt B),\qquad B\ge0,
$$
using the principal square root. The $B$ derivative is asserted for $B>0$;
continuity, rather than differentiability, is asserted through $B=0$.
No Bessel-function identity is used.

| Stage | Owning module and principal declarations | Hypotheses |
| --- | --- | --- |
| Scalar integral and endpoint | [ReciprocalGaussian](Analysis/ReciprocalGaussian.lean): scalar_transform, scalar_integrable, real_scalar_transform, scalar_transform_zero | $\Re A>0$, $B\ge0$; real version $A>0$ |
| Differentiation and holomorphy | Same module: scalar_deriv_B, derivative_integral, scalar_deriv_under_integral, scalar_analytic_A, scalar_continuous_B | $A,B>0$ for the real derivative; $\Re A>0$, $B\ge0$ for the complex identity |
| Equation (6) | [PrimeHeatLaplace](Analysis/PrimeHeatLaplace.lean): laplace_heat_eq | $j,L>0$, $\Re u>0$ |
| Shifted Poisson | [PrimeHeatPoisson](Analysis/PrimeHeatPoisson.lean): heat_poisson | $j,h,L>0$, $0<a<1$, $\Re w>0$ |
| Absolute prime/sample interchange | [PrimeSampling](Analysis/PrimeSampling.lean): primeWave_summable, primePoint_summable, full_poisson | $j,h>0$, $0<a<1$, $\Re w>1/2+3/(16j)$ |
| Actual finite prime readings | [RunPrimeGerm](Analysis/RunPrimeGerm.lean): shiftedPrimeTransform_hasSum, primeTransform_hasSum | $j\ge4$, positive stride, interior shift; $0<|z|<e^{h(b-B_j)}$, $B_j=1/2+3/(16j)$ |
| Taylor germ including zero | Same module: shiftedPrimeTransform_series, primeTransform_series, primeRiseTransform_germ, primeRiseTransform_series | Corresponding lattice hypotheses; value at zero supplied by the actual constant coefficient |
| Remaining arithmetic equivalence | [RunRiseArithmetic](Analysis/RunRiseArithmetic.lean): log_theta_iff_RH | Proves an equivalence; does not prove its signed-decay side |

All declarations except the scalar ones are in namespace
RiemannResearch.Analysis.PrimeRuns; the scalar namespace is ReciprocalGaussian.

The transform is the geometric main term **plus** the prime-tail series **minus**
the full sampled prime transform. The positive tail correction restores the
finite cutoff $p\le e^{2t}$ used by runPrimeSum. The initial identity therefore
uses the actual finite readings. The Taylor-series theorems fill the logarithmic
formula at zero with sampleCoeff (or riseCoeff) at index zero.

## Verification evidence

- Backend: Bazel with `--config=buildbuddy`.
- Mathematical source SHA: `12e21f7c05cec44499b48259eab7edbefb0bf18a`.
- Job: `job_YdWPEMDmdFJVmZaxvVjmtT_4cbTr2gyr`; terminal state `succeeded`; `verified=true`, exit code 0.
- Target: `//RiemannResearch/Analysis:RunPrimeGerm` and transitive imports.
- Checked file SHA-256: `e7786a9ba0d6b475b3ed84a1f767c320e3dd909baf4c2da14aed73cfb5db02d9`.
- Server-reported verification duration: 86.053 seconds.
- [BuildBuddy invocation](https://app.buildbuddy.io/invocation/c3b42125-c30b-48ef-a55c-e2d529befd0d).
- Build output: 1,123 remote cache hits and one internal action. This was an incremental acceptance check of unchanged mathematical source.

The signature/printing snippet also succeeded:
- Job: `job_ynOIBDovHW1C0uiBYjD-TcpNFj-3dNic`; terminal state `succeeded`; `verified=true`, exit code 0.
- Code SHA-256: `498b47cbf380836861fd7b2e0fc5ae03e87104bf728c5260c289c951fbc09210`.
- Server-reported verification duration: 105.384 seconds.
- [BuildBuddy invocation](https://app.buildbuddy.io/invocation/933c10d6-168c-4b95-bdc2-8c8053d13693).
- Its build log did not return the text of `#print axioms`; no axiom classification is inferred from the missing output. The enforced audit below supplies that classification.

### Enforced axiom audit

- Job: `job_2rrFOWoIJjkm9f_mLBJtUfyN2tcrFDP_`; terminal state `succeeded`; `verified=true`, exit code 0.
- Code SHA-256: `5b9f895aa5b4abbfa83bbf76dbe84b76a8aede9169fe7efe30aa50daeb633a8b`.
- Server-reported verification duration: 77.662 seconds.
- [BuildBuddy invocation](https://app.buildbuddy.io/invocation/7c79ac5c-3be4-41cb-a39b-deb40b8f1fd9).
- The ephemeral source below inspected all 21 named declarations with `Lean.collectAxioms` and raised an error for any dependency outside `propext`, `Classical.choice`, and `Quot.sound`. Successful acceptance therefore establishes the stated axiom restriction, including absence of a project-specific axiom or an unfinished-proof axiom in these dependency closures.
- The three checks were submitted sequentially. Server idleness was observed before the two supplemental audits; other sessions could subsequently start jobs because the shared scheduler has five worker slots. No jobs or schedules belonging to other sessions were changed.

These durations are the server's verification measurements. Workspace opening, queue polling, and waiting for unrelated jobs are not included.

The file target checks RunPrimeGerm and its transitive imports. It is not a
whole-repository build. The later checkpoint publishing this documentation may
skip Lean compilation because it changes no Lean, dependency, or build input.
The mathematical SHA above remains the source snapshot certified by these jobs.

## Remaining RH arithmetic obligation

Define
$$
\mathcal I_j(t)=\int_{\mathbb R}
  (\Theta_t(u)-e^u)\,\partial_uK_j(t,u)\,du,\qquad
\Theta_t(u)=\sum_{\substack{p\le e^{2t}\\\log p<u}}\log p.
$$
This is signedThetaIntegral in the repository. It is the frozen full-line
integral, so both cutoff corrections are retained exactly:
$$
\mathcal I_j(t)=e^{t\Phi_j(1)}-P_j(t).
$$

The declaration log_theta_iff_RH proves
$$
\mathrm{RH}\iff
\text{for arbitrarily large }j,\quad
\forall v\in\operatorname{logTests}(j),\quad
\frac{\mathcal I_j(t_{v,r})}
{\exp((1/2+17/(16j))t_{v,r})}\longrightarrow0
\quad(r\to\infty).
$$
Each limit is taken at fixed $j,v$ along the prescribed progression.
The signed-decay assertion remains **Open**. Meromorphic continuation and
equality of the initial germ do not establish absence of poles throughout the
larger disk.

The separate Fourier-inversion proof of equation (6), the residue computation
directly from equation (5), and the quantitative tail/reflection estimates in
Section 7 of PRIME_RISE_GENERATING_FUNCTIONS.md are still classified there as
paper arguments. They are not claimed as newly verified by this receipt.

## Reproducible enforced axiom audit

The following ephemeral audit uses the pinned Lean 4.33.0-rc2 axiom collector.
It raises an elaboration error if any inspected declaration depends on an axiom
outside the three standard foundations. It does not add a theorem to the project.
The theorem types and their explicit local hypotheses were reviewed separately.

```lean
import RiemannResearch.Analysis.ReciprocalGaussian
import RiemannResearch.Analysis.PrimeHeatLaplace
import RiemannResearch.Analysis.PrimeHeatPoisson
import RiemannResearch.Analysis.PrimeSampling
import RiemannResearch.Analysis.RunPrimeGerm
import RiemannResearch.Analysis.RunRiseArithmetic
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let declarations : Array Name := #[
    ``ReciprocalGaussian.scalar_transform,
    ``ReciprocalGaussian.scalar_integrable,
    ``ReciprocalGaussian.real_scalar_transform,
    ``ReciprocalGaussian.scalar_deriv_B,
    ``ReciprocalGaussian.derivative_integral,
    ``ReciprocalGaussian.scalar_deriv_under_integral,
    ``ReciprocalGaussian.scalar_transform_zero,
    ``ReciprocalGaussian.scalar_analytic_A,
    ``ReciprocalGaussian.scalar_continuous_B,
    ``RiemannResearch.Analysis.PrimeRuns.laplace_heat_eq,
    ``RiemannResearch.Analysis.PrimeRuns.heat_poisson,
    ``RiemannResearch.Analysis.PrimeRuns.primeWave_summable,
    ``RiemannResearch.Analysis.PrimeRuns.primePoint_summable,
    ``RiemannResearch.Analysis.PrimeRuns.full_poisson,
    ``RiemannResearch.Analysis.PrimeRuns.shiftedPrimeTransform_hasSum,
    ``RiemannResearch.Analysis.PrimeRuns.shiftedPrimeTransform_series,
    ``RiemannResearch.Analysis.PrimeRuns.primeTransform_hasSum,
    ``RiemannResearch.Analysis.PrimeRuns.primeTransform_series,
    ``RiemannResearch.Analysis.PrimeRuns.primeRiseTransform_germ,
    ``RiemannResearch.Analysis.PrimeRuns.primeRiseTransform_series,
    ``RiemannResearch.Analysis.PrimeRuns.log_theta_iff_RH
  ]
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in declarations do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
```
