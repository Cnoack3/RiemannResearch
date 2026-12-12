import RiemannResearch.Analysis.ReflectedPassagePressure
import RiemannResearch.Analysis.ReflectedPassageTilt
import RiemannResearch.Analysis.ReflectedPassageMellinDetector
import RiemannResearch.Analysis.ActualInghamLittlewoodDensity
import RiemannResearch.Analysis.ActualZeroTailDensityTransfer
import RiemannResearch.Analysis.ActualZeroTailLayerCake
import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Beyond the central slope of the Ingham density estimate

The exact height exponent of Chourasiya and Simonič, Theorem 1,
https://arxiv.org/abs/2507.15184, gives a stronger decay rate once
the central strip is removed. For displacement t ≥ a the rate per
unit t is at least 2 / (3/2 − a). Applying this only to the upper
tail bounds the tilted passage mean uniformly in the number of rows.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Retain the full slope on the exterior of each fixed strip. -/
theorem exists_ingham_exterior_slope :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, max 2 (Real.exp 1) ≤ T →
      ∀ a ∈ Icc (0:ℝ) (1/2), ∀ t ∈ Icc a (1/2),
        strictTail T t ≤ D * T * (Real.log T)^3 *
          Real.exp (-(2 / (3/2-a) * Real.log T) * t) := by
  obtain ⟨D,hD,h⟩ := exists_ingham_littlewood_density_all_heights
  refine ⟨2*D,by positivity,?_⟩
  intro T hT a ha t ht
  have ht0 := ha.1.trans ht.1
  have hT2 := (le_max_left (2:ℝ) (Real.exp 1)).trans hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hT)
  let σ := 1/2+t
  let q := 3*(1-σ)/(2-σ)
  let Q := 2/(3/2-a)
  have hσ : σ ∈ Icc (1/2:ℝ) 1 := by
    dsimp [σ]
    exact ⟨by linarith, by linarith [ht.2]⟩
  have hQ : 0 < Q := div_pos (by norm_num) (by linarith [ha.2])
  have hs : 0 < 2-σ := by linarith [hσ.2]
  have hQ' : Q * (2-σ) ≤ 2 := by
    apply (le_div_iff₀ hs).mp
    exact div_le_div_of_nonneg_left (by norm_num) hs (by dsimp [σ]; linarith [ht.1])
  have hq : q ≤ 1-Q*t := by
    apply (div_le_iff₀ hs).mpr
    have hmul := mul_le_mul_of_nonneg_right hQ' ht0
    dsimp only [σ] at hmul ⊢
    nlinarith only [hmul]
  have hh : T^q ≤ T*Real.exp (-(Q*Real.log T)*t) := by
    calc
      _ ≤ T^(1-Q*t) := Real.rpow_le_rpow_of_exponent_le (by linarith) hq
      _ = _ := by
        rw [Real.rpow_def_of_pos hT0, show Real.log T*(1-Q*t) =
          Real.log T + -(Q*Real.log T)*t by ring, Real.exp_add, Real.exp_log hT0]
  have hl : (Real.log T)^(2+q) ≤ (Real.log T)^(3:ℕ) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hL
    norm_num
    linarith only [hq, mul_nonneg hQ.le ht0]
  have hraw := h T hT2 σ hσ
  change rightInclusiveCount T σ ≤ D * min (T*Real.log T) (T^q*(Real.log T)^(2+q)) at hraw
  calc
    _ ≤ 2*rightInclusiveCount T σ := strictTail_le_twice_inclusive T t ht0
    _ ≤ 2*(D*(T^q*(Real.log T)^(2+q))) :=
      mul_le_mul_of_nonneg_left (hraw.trans (mul_le_mul_of_nonneg_left
        (min_le_right _ _) hD.le)) (by norm_num)
    _ ≤ 2*(D*((T*Real.exp (-(Q*Real.log T)*t))*(Real.log T)^3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul hh hl (Real.rpow_nonneg (by linarith) _) (by positivity)) hD.le) (by norm_num)
    _ = _ := by dsimp only [Q]; ring

/-- The endpoint at displacement 1/2 is kept with its negative sign. -/
theorem badExp_exterior_bound {T a K q v : ℝ} (ha : a ≤ 1/2) (hv : 0 ≤ v) (hq : v < q)
    (ht : ∀ t ∈ Icc a (1/2), strictTail T t ≤ K * Real.exp (-q * t)) :
    badWeightedSum T a (fun t => Real.exp (v*t)) ≤ K *
      (q/(q-v) * Real.exp (-(q-v)*a) - v/(q-v) * Real.exp (-(q-v)*(1/2))) := by
  have hder : ∀ t : ℝ, HasDerivAt (fun x => Real.exp (v*x)) (v*Real.exp (v*t)) t := by
    intro t
    simpa only [Function.comp_def, mul_one, mul_comm] using
      (Real.hasDerivAt_exp (v*t)).comp t ((hasDerivAt_id t).const_mul v)
  have h := badWeightedSum_le_of_expTail T a K q (fun t => Real.exp (v*t))
    (fun t => v*Real.exp (v*t)) ha (by fun_prop) hder (Real.exp_pos _).le
    (fun t _ => mul_nonneg hv (Real.exp_pos _).le) ht
  have he : (fun t => Real.exp (-q*t) * (v*Real.exp (v*t))) =
      (fun t => v*Real.exp (-(q-v)*t)) := by
    funext t
    rw [mul_left_comm, ← Real.exp_add, show -q*t+v*t = -(q-v)*t by ring]
  have hp := sub_pos.mpr hq
  apply h.trans_eq
  rw [he, intervalIntegral.integral_const_mul, Real.integral_neg_exp a (1/2) (q-v) hp.ne',
    ← Real.exp_add, show v*a + -q*a = -(q-v)*a by ring]
  field_simp
  <;> ring

/-- The exterior exponential moment divided by height vanishes even
for slopes above 4/3, provided the strip is sufficiently wide. -/
theorem tendsto_badExp_exterior {a B : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2)
    (hB : 0 ≤ B) (hgap : B < 2/(3/2-a)) :
    Tendsto (fun T => badWeightedSum T a (fun t => Real.exp (B*Real.log T*t)) / T)
      atTop (𝓝 0) := by
  obtain ⟨D,hD,h⟩ := exists_ingham_exterior_slope
  let Q := 2/(3/2-a)
  have hg : 0 < Q-B := sub_pos.mpr hgap
  let c := (Q-B)*a
  have hc : 0 < c := mul_pos hg ha
  have h0 : Tendsto (fun T : ℝ => (Real.log T)^3 * Real.exp (-c*Real.log T))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((3:ℕ):ℝ) c hc).comp Real.tendsto_log_atTop
  have hlim := h0.const_mul (D*(Q/(Q-B)))
  rw [mul_zero] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    apply div_nonneg _ ht.le
    rw [badWeightedSum_eq_realSum]
    apply realSum_nonneg
    intro ρ _
    split <;> positivity
  filter_upwards [eventually_ge_atTop (max 2 (Real.exp 1))] with T ht
  have hT1 : 1 < T := by linarith [(le_max_left (2:ℝ) (Real.exp 1)).trans ht]
  have hT := zero_lt_one.trans hT1
  have hL := Real.log_pos hT1
  have hq := mul_lt_mul_of_pos_right hgap hL
  have hb := badExp_exterior_bound ha' (mul_nonneg hB hL.le) hq (h T ht a ⟨ha.le,ha'⟩)
  let L := Real.log T
  have hcoef : 0 ≤ D*T*L^3 := by dsimp [L]; positivity
  apply (div_le_div_of_nonneg_right hb hT.le).trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg (div_nonneg (mul_nonneg hB hL.le) (sub_pos.mpr hq).le)
      (Real.exp_pos _).le)) hcoef) hT.le).trans_eq
  change D*T*L^3 * (Q*L/(Q*L-B*L) * Real.exp (-(Q*L-B*L)*a)) / T =
    D*(Q/(Q-B)) * (L^3*Real.exp (-c*L))
  rw [show -(Q*L-B*L)*a = -c*L by dsimp only [c]; ring, ← sub_mul]
  change 0 < L at hL
  field_simp
  <;> ring

end RiemannResearch.Analysis.ActualZeroOrdinate

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate

/-- A finite charged tail bounds the tilted mean for every tilt up to V. -/
theorem edgeTiltMean_le_exterior (order : RowOrder) {n : ℕ} (hn : 0 < n)
    {T v V a : ℝ} (hT : 0 < T) (hN : T ≤ (Ncount 0 T : ℝ)) (ha : 0 ≤ a)
    (hv : 0 ≤ v) (hvV : v ≤ V) :
    edgeTiltMean order n T v ≤ a + badWeightedSum T a (fun t => Real.exp (V*t)) / T := by
  let d (c : Copies T) := passageDisplacement order n c.1.1
  let x (c : Copies T) := copyDisplacement T c
  let w (c : Copies T) := Real.exp (v*d c)
  let Z := edgePartition order n T v
  let A := badWeightedSum T a (fun t => Real.exp (V*t))
  have hZ : T ≤ Z := hN.trans (count_le_edgePartition order n T hv)
  have hA : 0 ≤ A := by
    unfold A
    rw [badWeightedSum_eq_realSum]
    apply realSum_nonneg
    intro ρ _
    split <;> positivity
  have hpt (c : Copies T) :
      w c*d c ≤ w c*a + (if a < x c then Real.exp (V*x c) else 0) := by
    have hd : d c ≤ x c := passageDisplacement_le order hn c.1.1
    have hw : 0 < w c := Real.exp_pos _
    split_ifs with hc
    · apply le_add_of_nonneg_of_le (mul_nonneg hw.le ha)
      have hl : d c ≤ 1 := (hd.trans (displacement_lt_half c.1.2).le).trans (by norm_num)
      exact (mul_le_of_le_one_right hw.le hl).trans
        (Real.exp_le_exp.mpr (mul_le_mul hvV hd (passageDisplacement_nonneg _ _ _) (hv.trans hvV)))
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_left (hd.trans (not_lt.mp hc)) hw.le
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun c _ => hpt c)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hs
  change (∑ c, w c*d c) ≤ Z*a + A at hs
  change (∑ c, w c*d c) / Z ≤ a + A / T
  apply (div_le_iff₀ (hT.trans_le hZ)).mpr
  rw [add_mul, mul_comm a]
  exact hs.trans (add_le_add le_rfl
    ((div_le_iff₀ (hT.trans_le hZ)).mp (div_le_div_of_nonneg_left hA hT hZ)))

/-- Uniform nonlinear Ingham profile. For instance B = 3/2 gives
limsup at most 1/6 and B = 8/5 gives limsup at most 1/4. -/
theorem eventually_edgeTiltMean_ingham_profile (order : RowOrder) {B b : ℝ}
    (hB : 0 < B) (hb : max 0 (3/2 - 2/B) < b) :
    ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, 0 < n → ∀ v : ℝ, 0 ≤ v → v ≤ B * Real.log T →
      edgeTiltMean order n T v < b := by
  obtain ⟨hb0,hb'⟩ := max_lt_iff.mp hb
  have haux : ∀ᶠ T : ℝ in atTop, 0 < T ∧ T ≤ (Ncount 0 T : ℝ) := by
    filter_upwards [eventually_gt_atTop (0:ℝ), eventually_count_pos,
      tendsto_height_div_count.eventually (gt_mem_nhds zero_lt_one)] with T ht hN hc
    exact ⟨ht, ((div_lt_one (Nat.cast_pos.mpr hN)).mp hc).le⟩
  by_cases hhalf : 1/2 < b
  · filter_upwards [haux] with T ht n hn v hv hV
    have hm := edgeTiltMean_le_exterior order hn ht.1 ht.2 (by norm_num : (0:ℝ) ≤ 1/2) hv hV
    rw [badWeightedSum_eq_zero_of_half_le _ _ _ le_rfl, zero_div, add_zero] at hm
    exact hm.trans_lt hhalf
  obtain ⟨a,ha,hab⟩ := exists_between hb
  have h0 := (le_max_left _ _).trans_lt ha
  have ha' := (le_max_right _ _).trans_lt ha
  have hhalf' := hab.le.trans (le_of_not_gt hhalf)
  have hgap : B < 2/(3/2-a) := by
    apply (lt_div_iff₀ (by linarith)).mpr
    have hh : 3/2-a < 2/B := by linarith
    nlinarith only [(lt_div_iff₀ hB).mp hh]
  have hh := tendsto_badExp_exterior h0 hhalf' hB.le hgap
  filter_upwards [haux, hh.eventually (gt_mem_nhds (sub_pos.mpr hab))] with T ht htail n hn v hv hV
  apply (edgeTiltMean_le_exterior order hn ht.1 ht.2 h0.le hv hV).trans_lt
  exact (add_lt_add_right htail a).trans_eq (by ring)

/-- A one-sided slope limit suffices, with no prescribed rate for the
approach to 4/3. The row schedule need only stay positive eventually. -/
theorem edgeTiltMean_ingham_limsup (order : RowOrder) {n : ℝ → ℕ}
    (hn : ∀ᶠ T in atTop, 0 < n T) (v : ℝ → ℝ)
    (hv : ∀ B : ℝ, 4/3 < B → ∀ᶠ T : ℝ in atTop, 0 ≤ v T ∧ v T ≤ B * Real.log T) :
    Tendsto (fun T => edgeTiltMean order (n T) T (v T)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun T => ha.trans_le (edgeTiltMean_nonneg order (n T) T (v T))
  · intro b hb
    obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hb (show (0:ℝ) < 1/2 by norm_num))
    have hab := ha'.trans_le (min_le_left _ _)
    have hden : 0 < 3/2-a := by linarith [ha'.trans_le (min_le_right _ _)]
    have hgap : 4/3 < 2/(3/2-a) := (lt_div_iff₀ hden).mpr (by linarith)
    obtain ⟨B,hB,hB'⟩ := exists_between hgap
    have hp : 0 < B := by linarith
    have hwidth : 3/2-a < 2/B := by
      apply (lt_div_iff₀ hp).mpr
      rw [mul_comm]
      exact (lt_div_iff₀ hden).mp hB'
    have hsmall : max 0 (3/2-2/B) < b := max_lt hb (by linarith)
    filter_upwards [hn, hv B hB, eventually_edgeTiltMean_ingham_profile order hp hsmall]
      with T hi hvT hT
    exact hT (n T) hi (v T) hvT.1 hvT.2

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
