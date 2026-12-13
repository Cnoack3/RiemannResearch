import RiemannResearch.Analysis.PeriodicWeightedTailIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp

/-! # Tail of a nonnegative periodic loss with reflection symmetry -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace RiemannResearch.Analysis.ReflectedPeriodTail

private def weight (s q x : ℝ) := ((s + x)⁻¹ ^ 2 + (s + q - x)⁻¹ ^ 2) / 2

private theorem weight_bounds {s q x : ℝ} (hs : 0 < s) (hq : 0 < q) (hx : x ∈ Icc 0 q) :
    (1 - q^2 / (2*s+q)^2) / (s*(s+q)) ≤ weight s q x ∧
    weight s q x ≤ (1 + q^2 / (2*s*(s+q))) / (s*(s+q)) := by
  have hx' := hx.1
  have hy : 0 ≤ q - x := sub_nonneg.mpr hx.2
  have h1 : 0 < s + x := by positivity
  have h2 : 0 < s + q - x := by linarith
  have h3 : 0 < 2*s + q := by positivity
  have h4 : 0 < s + q := by positivity
  have bot : weight s q x - (1 - q^2/(2*s+q)^2)/(s*(s+q)) =
      (q - 2*x)^2 * (q^2 + 6*q*s + 6*s^2 + 2*x*(q-x)) /
      (2*(2*s+q)^2*(s+q-x)^2*(s+x)^2) := by
    unfold weight
    field_simp
    <;> ring
  have top : (1 + q^2/(2*s*(s+q)))/(s*(s+q)) - weight s q x =
      (q-x)*x*(2*q^3*s + 8*q^2*s^2 + 12*q*s^3 + 6*s^4 +
        x*(q-x)*(q^2+2*q*s+2*s^2)) / (2*s^2*(s+q)^2*(s+q-x)^2*(s+x)^2) := by
    unfold weight
    field_simp
    <;> ring
  constructor <;> apply sub_nonneg.mp
  · rw [bot]
    positivity
  · rw [top]
    positivity

/-- One aligned cell, with its mean retained exactly. -/
theorem reflected_cell_bounds {d : ℝ → ℝ} {q s : ℝ} (hq : 0 < q) (hs : 0 < s)
    (hi : IntervalIntegrable d volume 0 q) (hn : ∀ x, 0 ≤ d x)
    (hr : ∀ᵐ x : ℝ, d (q-x) = d x) :
    (∫ x in (0:ℝ)..q, d x) * ((1-q^2/(2*s+q)^2)/(s*(s+q))) ≤
      (∫ x in (0:ℝ)..q, d x / (s+x)^2) ∧
    (∫ x in (0:ℝ)..q, d x / (s+x)^2) ≤
      (∫ x in (0:ℝ)..q, d x) * ((1+q^2/(2*s*(s+q)))/(s*(s+q))) := by
  let f (x : ℝ) := d x / (s+x)^2
  let g (x : ℝ) := d x / (s+q-x)^2
  have hf : IntervalIntegrable f volume 0 q := by
    change IntervalIntegrable (fun x => d x / (s+x)^2) volume 0 q
    simp only [div_eq_mul_inv]
    apply hi.mul_continuousOn
    apply ContinuousOn.inv₀
    · fun_prop
    · intro x hx
      rw [uIcc_of_le hq.le] at hx
      exact pow_ne_zero _ (by linarith [hx.1] : s+x ≠ 0)
  have hg : IntervalIntegrable g volume 0 q := by
    change IntervalIntegrable (fun x => d x / (s+q-x)^2) volume 0 q
    simp only [div_eq_mul_inv]
    apply hi.mul_continuousOn
    apply ContinuousOn.inv₀
    · fun_prop
    · intro x hx
      rw [uIcc_of_le hq.le] at hx
      exact pow_ne_zero _ (by linarith [hx.2] : s+q-x ≠ 0)
  have hr' : (∫ x in (0:ℝ)..q, g x) = ∫ x in (0:ℝ)..q, f x := by
    calc
      _ = ∫ x in (0:ℝ)..q, f (q-x) := by
        rw [intervalIntegral.integral_of_le hq.le, intervalIntegral.integral_of_le hq.le]
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hr] with x h
        simp only [f, g, h, add_sub_assoc]
      _ = _ := by rw [intervalIntegral.integral_comp_sub_left]; simp
  let w (x : ℝ) := d x * weight s q x
  have he : w = fun x => (f x + g x) * (1/2) := by
    funext x
    dsimp [w, weight, f, g]
    simp only [div_eq_mul_inv, inv_pow]
    ring
  have hw : IntervalIntegrable w volume 0 q := by rw [he]; exact (hf.add hg).mul_const _
  have hav : (∫ x in (0:ℝ)..q, w x) = ∫ x in (0:ℝ)..q, f x := by
    rw [he, intervalIntegral.integral_mul_const, intervalIntegral.integral_add hf hg, hr']
    ring
  change _ ≤ (∫ x in (0:ℝ)..q, f x) ∧ (∫ x in (0:ℝ)..q, f x) ≤ _
  rw [← hav, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
  exact ⟨intervalIntegral.integral_mono_on hq.le (hi.mul_const _) hw (fun x hx =>
      mul_le_mul_of_nonneg_left (weight_bounds hs hq hx).1 (hn x)),
    intervalIntegral.integral_mono_on hq.le hw (hi.mul_const _) (fun x hx =>
      mul_le_mul_of_nonneg_left (weight_bounds hs hq hx).2 (hn x))⟩

/-- The comparison summed over all complete cells. The origin is the
beginning of the periodic profile and the denominator starts at T. -/
theorem reflected_tail_bounds {d : ℝ → ℝ} {q T : ℝ} (hq : 0 < q) (hT : 0 < T)
    (hi : IntervalIntegrable d volume 0 q) (hn : ∀ x, 0 ≤ d x)
    (hp : Function.Periodic d q) (hr : ∀ᵐ x : ℝ, d (q-x) = d x)
    (hint : IntegrableOn (fun u => d (u-T) / u^2) (Ioi T)) :
    let V := (∫ x in (0:ℝ)..q, d x) / q
    (1-q^2/(2*T+q)^2) * (V/T) ≤ (∫ x in Ioi T, d (x-T) / x^2) ∧
    (∫ x in Ioi T, d (x-T) / x^2) ≤ (1+q^2/(2*T*(T+q))) * (V/T) := by
  let F (x : ℝ) := d (x-T) / x^2
  let V := (∫ x in (0:ℝ)..q, d x) / q
  let A := 1-q^2/(2*T+q)^2
  let B := 1+q^2/(2*T*(T+q))
  let z (k : ℕ) := (k:ℝ)*q
  have hz (k : ℕ) : 0 ≤ z k := by dsimp [z]; positivity
  have hsuc (k : ℕ) : z (k+1) = z k + q := by dsimp [z]; push_cast; ring
  have hV : 0 ≤ V := div_nonneg (intervalIntegral.integral_nonneg hq.le fun x _ => hn x) hq.le
  have step (k : ℕ) :
      A*V*((T+z k)⁻¹-(T+z (k+1))⁻¹) ≤ (∫ x in (T + z k)..(T + z (k+1)), F x) ∧
      (∫ x in (T + z k)..(T + z (k+1)), F x) ≤ B*V*((T+z k)⁻¹-(T+z (k+1))⁻¹) := by
    let s := T + z k
    have hTs : T ≤ s := le_add_of_nonneg_right (hz k)
    have hs := hT.trans_le hTs
    have he : (∫ x in (T + z k)..(T + z (k+1)), F x) = ∫ x in (0:ℝ)..q, d x / (s+x)^2 := by
      have h := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := q) F (T + z k)
      rw [zero_add, show q + (T + z k) = T + z (k+1) by rw [hsuc]; ring] at h
      rw [← h]
      apply intervalIntegral.integral_congr
      intro x _
      have hper := (hp.nsmul k) x
      rw [nsmul_eq_mul] at hper
      change d (x + (T + (k:ℝ)*q) - T) / (x + (T + (k:ℝ)*q))^2 = _
      rw [show x + (T + (k:ℝ)*q) - T = x + (k:ℝ)*q by ring, hper]
      dsimp [s, z]
      ring
    rw [he, hsuc, ← add_assoc T (z k) q]
    change A*V*(s⁻¹-(s+q)⁻¹) ≤ _ ∧ _ ≤ B*V*(s⁻¹-(s+q)⁻¹)
    have hb := reflected_cell_bounds hq hs hi hn hr
    let m := V*(s⁻¹-(s+q)⁻¹)
    have hm : m = (∫ x in (0:ℝ)..q, d x) / (s*(s+q)) := by
      dsimp [m, V]
      field_simp
      <;> ring
    have hm0 : 0 ≤ m := by
      rw [hm]
      exact div_nonneg (intervalIntegral.integral_nonneg hq.le fun x _ => hn x) (by positivity)
    have hbase : 0 < 2*T+q := by positivity
    have hden : (2*T+q)^2 ≤ (2*s+q)^2 := pow_le_pow_left₀ hbase.le (by linarith) _
    have hden' : 2*T*(T+q) ≤ 2*s*(s+q) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have hl : A ≤ 1-q^2/(2*s+q)^2 := by
      dsimp [A]
      apply sub_le_sub_left
      exact div_le_div_of_nonneg_left (sq_nonneg q) (by positivity) hden
    have hu : 1+q^2/(2*s*(s+q)) ≤ B := by
      dsimp [B]
      apply add_le_add_right
      exact div_le_div_of_nonneg_left (sq_nonneg q) (by positivity) hden'
    have hh1 := mul_le_mul_of_nonneg_right hl hm0
    have hh2 := mul_le_mul_of_nonneg_right hu hm0
    constructor
    · apply le_trans (b := (1-q^2/(2*s+q)^2)*m)
      · simpa only [m, mul_assoc] using hh1
      · rw [hm]
        calc
          _ = (∫ x in (0:ℝ)..q, d x) * ((1-q^2/(2*s+q)^2)/(s*(s+q))) := by ring
          _ ≤ _ := hb.1
    · apply le_trans (b := (1+q^2/(2*s*(s+q)))*m)
      · rw [hm]; exact hb.2.trans_eq (by ring)
      · simpa only [m, mul_assoc] using hh2
  have hloc {a b : ℝ} (ha : T ≤ a) (hab : a ≤ b) : IntervalIntegrable F volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hint.mono_set fun x hx => ha.trans_lt hx.1
  have partialBounds (k : ℕ) :
      A*V*(T⁻¹-(T+z k)⁻¹) ≤ (∫ x in T..T + z k, F x) ∧
      (∫ x in T..T + z k, F x) ≤ B*V*(T⁻¹-(T+z k)⁻¹) := by
    induction k with
    | zero => simp [z]
    | succ k ih =>
      have htk : T ≤ T + z k := le_add_of_nonneg_right (hz k)
      have hkl : T + z k ≤ T + z (k+1) := by rw [hsuc]; linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hloc le_rfl htk) (hloc htk hkl)]
      exact ⟨by linarith only [ih.1, (step k).1], by linarith only [ih.2, (step k).2]⟩
  have hzlim : Tendsto z atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hq
  have htz : Tendsto (fun k => T + z k) atTop atTop :=
    tendsto_atTop_add_const_left _ _ hzlim
  have hinv : Tendsto (fun k => (T+z k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htz
  have hi' := intervalIntegral_tendsto_integral_Ioi (f := F) T hint htz
  have hl (c : ℝ) : Tendsto (fun k => c*(T⁻¹ - (T+z k)⁻¹)) atTop (𝓝 (c*T⁻¹)) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hinv).const_mul c
  change A * (V/T) ≤ (∫ x in Ioi T, F x) ∧ (∫ x in Ioi T, F x) ≤ B * (V/T)
  constructor
  · simpa only [div_eq_mul_inv, mul_assoc] using
      le_of_tendsto_of_tendsto' (hl (A*V)) hi' (fun k => (partialBounds k).1)
  · simpa only [div_eq_mul_inv, mul_assoc] using
      le_of_tendsto_of_tendsto' hi' (hl (B*V)) (fun k => (partialBounds k).2)

/--
info: 'RiemannResearch.Analysis.ReflectedPeriodTail.reflected_cell_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reflected_cell_bounds

/--
info: 'RiemannResearch.Analysis.ReflectedPeriodTail.reflected_tail_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reflected_tail_bounds

end RiemannResearch.Analysis.ReflectedPeriodTail
