import RiemannResearch.Analysis.FZCappedPacket
import RiemannResearch.Analysis.BandFlatMixed
import RiemannResearch.Analysis.BandSpectral
import RiemannResearch.Analysis.BandGamma
import RiemannResearch.Analysis.BandFlatLimit
import Mathlib.Tactic

/-!
# The central mass and the sharp subunit spectral upper bound

On |x| ≤ 1/log² T the horizontal transform has a factor x log T.
Use Plancherel there, and integrate the flat reference term exactly
up to an upper bound of one. On the remaining interval the resonance
majorant gives the upper Riemann sums for the density 2x.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPrimeTrace

theorem central_identity (T B : ℝ) :
    (∫ x in (0:ℝ)..B, foldedZeroPower T x) =
      (∫ x in (-B)..B, ‖ordinateSum T (x * Real.log T)‖^2) / flatBandMass T := by
  let g := projectedZeroPower T
  have hg : Continuous g := by
    unfold g projectedZeroPower
    simp_rw [bandContour_amplitude_eq_ordinateSum]
    exact (flatProjected_continuous T).norm.pow 2
  unfold foldedZeroPower
  rw [intervalIntegral.integral_div,← fold_spectral_integral B g hg]
  simp only [g,projectedZeroPower,bandContour_amplitude_eq_ordinateSum,flatBandMass]

private theorem central_point {T K : ℝ} (ht : 1 < T)
    (hc : ∀ t ∈ Icc (1 : ℝ) T, |bandHorizontalPrefix t| ≤ K * Real.log T)
    {x : ℝ} (hx : x ∈ Icc (-(centerRadius T)) (centerRadius T)) :
    ‖ordinateSum T (x * Real.log T) - flatBandAmplitude T x‖^2 ≤
      3 * ((2*K*Real.log T)^2 + ‖bandPrefixTransform T x‖^2 / Real.log T^2 +
        ‖bandBulkFlatError T x‖^2) := by
  let L := Real.log T
  let p := ‖bandPrefixTransform T x‖
  let u := 2*K*L
  let v := p / L
  let w := ‖bandBulkFlatError T x‖
  have hl : 0 < L := Real.log_pos ht
  have h₁ := band_residual_norm_bound ht hc x
  have h₂ : |x| * L ≤ 1/L := by
    have hh : |x| ≤ 1 / L^2 := abs_le.mpr hx
    rw [le_div_iff₀ hl,mul_assoc,← sq]
    exact (le_div_iff₀ (sq_pos_of_pos hl)).mp hh
  have h₃ : p * (|x| * L) ≤ v := by
    simpa [v,div_eq_mul_inv] using mul_le_mul_of_nonneg_left h₂ (show 0 ≤ p from norm_nonneg _)
  have h₄ : ‖ordinateSum T (x * L) - flatBandAmplitude T x‖ ≤ u + v + w :=
    h₁.trans (add_le_add (add_le_add le_rfl h₃) le_rfl)
  refine (pow_le_pow_left₀ (norm_nonneg _) h₄ 2).trans ?_
  change (u+v+w)^2 ≤ 3 * (u^2 + p^2/L^2 + w^2)
  rw [← div_pow]
  change (u+v+w)^2 ≤ 3 * (u^2 + v^2 + w^2)
  nlinarith only [sq_nonneg (u-v),sq_nonneg (u-w),sq_nonneg (v-w)]

def centralResidual (T : ℝ) :=
  (∫ x in (-centerRadius T)..centerRadius T,
    ‖ordinateSum T (x*Real.log T) - flatBandAmplitude T x‖^2) / flatBandMass T

theorem centralResidual_zero : Tendsto centralResidual atTop (𝓝 0) := by
  obtain ⟨K,hK,hp⟩ := bandPrefixTransform_bounds
  obtain ⟨C,_,hb⟩ := bandBulkFlat_error_integral
  have hz := ((flatBandMass_atTop.const_div_atTop (8*K^2)).add
    (centerRadius_zero.const_mul ((2*Real.pi*K)^2 + C))).const_mul 3
  simp only [mul_zero,add_zero] at hz
  apply squeeze_zero_norm' _ hz
  filter_upwards [hp,eventually_gt_atTop (1:ℝ)] with T hh ht
  let L := Real.log T
  let B := centerRadius T
  let D := flatBandMass T
  let R := fun x => ‖ordinateSum T (x*L) - flatBandAmplitude T x‖^2
  let P := fun x => ‖bandPrefixTransform T x‖^2
  let E := fun x => ‖bandBulkFlatError T x‖^2
  have hl : 0 < L := Real.log_pos ht
  have hd : 0 < D := flatBandMass_pos ht
  have hB : 0 ≤ B := by unfold B centerRadius; positivity
  have hr : IntervalIntegrable R volume (-B) B :=
    Continuous.intervalIntegrable
      (((flatProjected_continuous T).sub (continuous_flatBandAmplitude T)).norm.pow 2) _ _
  have hi : IntervalIntegrable P volume (-B) B := (hh.2.1.norm.pow 2).intervalIntegrable _ _
  have he : IntervalIntegrable E volume (-B) B :=
    ((continuous_bandBulkFlatError T).norm.pow 2).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun _ : ℝ => (2*K*L)^2) volume (-B) B := intervalIntegrable_const
  have hu : (∫ x in (-B)..B, R x) ≤
      ∫ x in (-B)..B, 3*((2*K*L)^2 + P x/L^2 + E x) :=
    intervalIntegral.integral_mono_on (neg_le_self hB) hr
      (((hc.add (hi.div_const _)).add he).const_mul _) fun x hx => central_point ht hh.1 hx
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hc.add (hi.div_const _)) he,
    intervalIntegral.integral_add hc (hi.div_const _),intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_div] at hu
  have hval : (B - -B)*(2*K*L)^2 = 8*K^2 := by
    change (1 / L^2 - -(1 / L^2)) * _ = _
    field_simp
    ring
  rw [hval] at hu
  have hu' : (∫ x in (-B)..B, R x) ≤
      3 * (8*K^2 + (2*Real.pi*K)^2*D/L^2 + C/L^2*D) := by
    have hp' : (∫ x in (-B)..B, P x) ≤ (2*Real.pi*K)^2*D := hh.2.2 B hB
    have he' : (∫ x in (-B)..B, E x) ≤ C/L^2*D := (div_le_iff₀ hd).mp (hb ht hB)
    exact hu.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right hp' (sq_nonneg L))) he')
      (by norm_num))
  have hnn : 0 ≤ (∫ x in (-B)..B, R x) / D :=
    div_nonneg (intervalIntegral.integral_nonneg (neg_le_self hB) fun _ _ => sq_nonneg _) hd.le
  change ‖(∫ x in (-B)..B, R x) / D‖ ≤ 3*(8*K^2 / D + ((2*Real.pi*K)^2+C)*(1/L^2))
  rw [Real.norm_eq_abs,abs_of_nonneg hnn]
  refine (div_le_div_of_nonneg_right hu' hd.le).trans_eq ?_
  field_simp
  ring

theorem central_upper {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, (∫ x in (0:ℝ)..centerRadius T, foldedZeroPower T x) ≤ 1+ε := by
  let η := ε/2
  have hη : 0 < η := half_pos he
  have h := centralResidual_zero.const_mul (1+1/η)
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const hη,eventually_gt_atTop (1:ℝ)] with T hh ht
  let B := centerRadius T
  let F := flatBandAmplitude T
  let A := fun x => ordinateSum T (x*Real.log T)
  have hB : 0 ≤ B := by unfold B centerRadius; positivity
  have hD := flatBandMass_pos ht
  have hf : Continuous F := continuous_flatBandAmplitude T
  have ha : Continuous A := flatProjected_continuous T
  have hi : IntervalIntegrable (fun x => ‖F x‖^2) volume (-B) B :=
    (hf.norm.pow 2).intervalIntegrable _ _
  have hr : IntervalIntegrable (fun x => ‖A x - F x‖^2) volume (-B) B :=
    ((ha.sub hf).norm.pow 2).intervalIntegrable _ _
  have hu : (∫ x in (-B)..B, ‖A x‖^2) ≤
      ∫ x in (-B)..B, (1+η)*‖F x‖^2 + (1+1/η)*‖A x - F x‖^2 := by
    refine intervalIntegral.integral_mono_on (neg_le_self hB)
      ((ha.norm.pow 2).intervalIntegrable _ _) ((hi.const_mul _).add (hr.const_mul _)) ?_
    intro x _
    exact square_error hη (norm_nonneg _) (by
      simpa [add_comm] using norm_add_le (F x) (A x-F x)) le_rfl
  rw [intervalIntegral.integral_add (hi.const_mul _) (hr.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hu
  rw [central_identity]
  refine (div_le_div_of_nonneg_right hu hD.le).trans ?_
  rw [add_div, mul_div_assoc (1+η), mul_div_assoc (1+1/η)]
  have hflat := (div_le_one hD).mpr (flatBandAmplitude_energy_le ht hB)
  refine (add_le_add (mul_le_mul_of_nonneg_left hflat (by positivity : 0 ≤ 1+η)) hh).trans ?_
  unfold η
  linarith

private theorem upper_step (hRH : RiemannHypothesis) {a b ε : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b < 1) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, (∫ x in a..b, foldedZeroPower T x) ≤
      initialSpectralAtom a + 2*b*(b-a) + ε := by
  rcases eq_or_lt_of_le ha with h|h
  · subst a
    filter_upwards [central_upper (half_pos he),trimmed_upper hRH le_rfl hab hb
      (half_pos he)] with T hc hu
    have hB : 0 ≤ centerRadius T := by unfold centerRadius; positivity
    rw [max_eq_right hB] at hu
    rw [initialSpectralAtom, if_pos rfl]
    have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      ((folded_continuous T).intervalIntegrable 0 (centerRadius T))
      ((folded_continuous T).intervalIntegrable (centerRadius T) b)
    linarith only [h,hu,hc]
  filter_upwards [centerRadius_zero.eventually_le_const h,trimmed_upper hRH ha hab hb he]
    with T ht hu
  rw [max_eq_left ht] at hu
  simpa [initialSpectralAtom,h.ne'] using hu

private theorem upper_refine (hRH : RiemannHypothesis) (n : ℕ) :
    ∀ {a b ε : ℝ}, 0 ≤ a → a < b → b < 1 → 0 < ε →
    ∀ᶠ T : ℝ in atTop, (∫ x in a..b, foldedZeroPower T x) ≤
      initialSpectralAtom a + (b^2-a^2) + (1/2:ℝ)^n * (b-a)^2 + ε := by
  induction n with
  | zero =>
    intro a b ε ha hab hb he
    filter_upwards [upper_step hRH ha hab hb he] with T ht
    linarith only [ht]
  | succ n ih =>
    intro a b ε ha hab hb he
    let z := (a+b)/2
    have haz : a < z := by unfold z; linarith
    have hzb : z < b := by unfold z; linarith
    have hz := ha.trans_lt haz
    filter_upwards [ih ha haz (hzb.trans hb) (half_pos he),ih hz.le hzb hb (half_pos he)]
      with T hl hr
    rw [initialSpectralAtom, if_neg hz.ne'] at hr
    have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      ((folded_continuous T).intervalIntegrable a z) ((folded_continuous T).intervalIntegrable z b)
    rw [pow_succ (1/2:ℝ) n]
    dsimp only [z] at hl hr h
    linarith only [h,hl,hr]

/-- Sharp upper bound below frequency one. The atom at zero is charged once. -/
theorem subunit_of_RH (hRH : RiemannHypothesis) {B : ℝ} (hB : B < 1) :
    SpectralIntervalUpper 0 B (fun x => 2*x) := by
  intro a b ha hab hb ε he
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_const ((b-a)^2)
  rw [zero_mul] at h
  obtain ⟨n,hn⟩ := (h.eventually_lt_const (half_pos he)).exists
  filter_upwards [upper_refine hRH n ha hab (hb.trans_lt hB) (half_pos he)] with T ht
  rw [intervalIntegral.integral_const_mul,integral_id]
  linarith only [hn,ht]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.central_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms central_upper

/-- info: 'RiemannResearch.Analysis.AnnularPairs.subunit_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subunit_of_RH

end RiemannResearch.Analysis.AnnularPairs
