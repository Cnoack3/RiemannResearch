import RiemannResearch.Analysis.PrimeGramClusterIntegral
import RiemannResearch.Analysis.PrimeGramFactorialScan

/-! # Signed transfer of the physical cluster integral at shrinking widths -/
noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace RiemannResearch.Analysis.PrimeGramCurvature
open DyadicAnchoredSinePairs MontgomeryPositiveGap

def clusterExponent (n : ℕ) := n+n*(n+1)
def orderedCoefficient (n : ℕ) := confluentCoefficient (n+1)*(hilbertMoment 3 n).det

def dyadicStrictClusters (T : ℝ) (k : ℕ) (q : ℝ) : ℝ :=
  let x := fun a : Label (block T) ↦ unfoldingScale T*a.1.val.im
  ((univ.powersetCard k).filter (fun (s : Finset (Label (block T))) ↦ Set.InjOn x (s : Set _) ∧ labelSpan s x ≤ q)).card /
    (mass (block T):ℝ)

theorem shrinking_cluster_integral (n : ℕ) {q : ℝ → ℝ} (hq : Tendsto q atTop (𝓝 0))
    (hp : ∀ᶠ T in atTop, 0 < q T) :
    Tendsto (fun T ↦ anchoredClusterIntegral n T (q T)/(q T)^clusterExponent n)
      atTop (𝓝 (orderedCoefficient n)) := by
  let k := n+1
  let J := (hilbertMoment 3 n).det
  have he : Tendsto (fun T : ℝ ↦ phaseScale k*k.factorial*
      (k*(2/Real.log T)+2*Real.pi^2*k^2*(q T)^2)*J) atTop (𝓝 0) := by
    simpa using ((((Real.tendsto_log_atTop.const_div_atTop 2).const_mul (k:ℝ)).add
      ((hq.pow 2).const_mul (2*Real.pi^2*k^2))).const_mul (phaseScale k*k.factorial)).mul_const J
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm' _ he
  filter_upwards [hp,eventually_gt_atTop (1:ℝ)] with T hpos ht
  have hpow := pow_pos hpos (clusterExponent n)
  rw [Real.norm_eq_abs,div_sub' hpow.ne',abs_div,abs_of_pos hpow]
  apply (div_le_iff₀ hpow).mpr
  simpa only [k,J,orderedCoefficient,clusterExponent,mul_comm (q T ^ _)] using
    integrated_cluster_error n ht hpos.le

/-- Applies to either strict or inclusive dyadic counts, with each width and
normalization identical on both sides of the comparison. -/
theorem cluster_law_iff_signed (n : ℕ) (P : ℝ → ℝ → ℝ) {q : ℝ → ℝ}
    (hq : Tendsto q atTop (𝓝 0)) (hp : ∀ᶠ T in atTop, 0 < q T) :
    Tendsto (fun T ↦ P T (q T)/(q T)^clusterExponent n) atTop (𝓝 (orderedCoefficient n)) ↔
    Tendsto (fun T ↦ (P T (q T)-anchoredClusterIntegral n T (q T))/(q T)^clusterExponent n)
      atTop (𝓝 0) := by
  have hm := shrinking_cluster_integral n hq hp
  constructor
  · intro hc
    simpa only [sub_div,sub_self] using hc.sub hm
  · intro hs
    simpa only [Pi.add_apply,sub_div,sub_add_cancel,zero_add] using hs.add hm

theorem cluster_sharp_upper_iff_signed (n : ℕ) (P : ℝ → ℝ → ℝ) {q : ℝ → ℝ}
    (hq : Tendsto q atTop (𝓝 0)) (hp : ∀ᶠ T in atTop, 0 < q T) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
      P T (q T)/(q T)^clusterExponent n ≤ orderedCoefficient n+ε) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
      (P T (q T)-anchoredClusterIntegral n T (q T))/(q T)^clusterExponent n ≤ ε) := by
  have hm := shrinking_cluster_integral n hq hp
  simp only [sub_div]
  constructor
  · intro h ε he
    filter_upwards [h (ε/2) (by positivity), hm.eventually_const_lt
      (show orderedCoefficient n-ε/2 < orderedCoefficient n by linarith)] with T hc hi
    linarith
  · intro h ε he
    filter_upwards [h (ε/2) (by positivity), hm.eventually_lt_const
      (show orderedCoefficient n < orderedCoefficient n+ε/2 by linarith)] with T hc hi
    linarith

end RiemannResearch.Analysis.PrimeGramCurvature
