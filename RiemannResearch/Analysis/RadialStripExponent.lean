import RiemannResearch.Analysis.ActualRadialShortening
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The radial phase cost recovers the width of the actual zero strip

Source: the two-frequency argument in `RH/RadialOrdinateShortening.md`.
The reciprocal-height bound below uses the project's unconditional zero count.
All cutoffs are on the original positive ordinate and retain analytic multiplicity.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualRadialShortening
open ActualZeroOrdinate ZeroOrdinate

theorem shortening_eq_and_le {ρ : ℂ} (hg : 0 < ρ.im) :
    shortening ρ = |ρ.re - 1 / 2| ^ 2 / (radius ρ + ρ.im) ∧
    shortening ρ ≤ |ρ.re - 1 / 2| ^ 2 / (2 * ρ.im) := by
  have hr : ρ.im ≤ radius ρ := by
    unfold radius
    exact (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (ρ.re - 1 / 2)]))
  have he : shortening ρ = |ρ.re - 1 / 2| ^ 2 / (radius ρ + ρ.im) := by
    rw [eq_div_iff (by linarith : radius ρ + ρ.im ≠ 0), sq_abs, shortening_mul]
  refine ⟨he, ?_⟩
  rw [he]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)

private def recipHeight (T : ℝ) := realSum T (fun ρ => 1 / ρ.im)

private theorem cutoff_subset {A B : ℝ} (hab : A ≤ B) : cutoff A ⊆ cutoff B := by
  intro z hz
  obtain ⟨hz', hp, ha⟩ := mem_cutoff.mp hz
  exact mem_cutoff.mpr ⟨hz', hp, ha.trans hab⟩

private theorem recip_mono : Monotone recipHeight := by
  classical
  intro A B hab
  apply Finset.sum_le_sum_of_subset_of_nonneg (cutoff_subset hab)
  intro z hz _
  exact mul_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr (mem_cutoff.mp hz).2.1.le)

private theorem recip_step {A B : ℝ} (hA : 0 < A) (hab : A ≤ B) :
    recipHeight B ≤ recipHeight A + (Ncount 0 B : ℝ) / A := by
  classical
  have hsub := cutoff_subset hab
  let g := fun z : ℂ => (zeroMult z : ℝ) * (1 / z.im)
  have hs := Finset.sum_sdiff hsub (f := g)
  have hb : (∑ z ∈ cutoff B \ cutoff A, g z) ≤
      ∑ z ∈ cutoff B, (zeroMult z : ℝ) / A := by
    calc
      _ ≤ ∑ z ∈ cutoff B \ cutoff A, (zeroMult z : ℝ) / A := by
        apply Finset.sum_le_sum
        intro z hz
        obtain ⟨hb, ha⟩ := Finset.mem_sdiff.mp hz
        have hi : A < z.im := lt_of_not_ge fun hi =>
          ha (mem_cutoff.mpr ⟨(mem_cutoff.mp hb).1, (mem_cutoff.mp hb).2.1, hi⟩)
        simpa only [g, mul_one_div] using
          div_le_div_of_nonneg_left (Nat.cast_nonneg (zeroMult z)) hA hi.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun z _ _ => div_nonneg (Nat.cast_nonneg _) hA.le)
  rw [← Finset.sum_div] at hb
  rw [count_eq_sum, Nat.cast_sum]
  change (∑ z ∈ cutoff B, g z) ≤ (∑ z ∈ cutoff A, g z) + _
  linarith

/-- The classical reciprocal-height estimate, including any low ordinates. -/
theorem eventually_reciprocal_height_le_log_sq :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      realSum T (fun ρ => 1 / ρ.im) ≤ C * (Real.log T) ^ 2 := by
  obtain ⟨A, hA, hcount⟩ := exists_count_le_height_log
  let B := fun n : ℕ => 9 * Real.exp (n : ℝ)
  let K := max (|recipHeight 9| + 1) (A * Real.exp 1 * (Real.log 9 + 2))
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hn (n : ℕ) : recipHeight (B n) ≤ K * ((n : ℝ) + 1) ^ 2 := by
    induction n with
    | zero =>
      have hh := le_max_left (|recipHeight 9| + 1) (A * Real.exp 1 * (Real.log 9 + 2))
      have hb : recipHeight 9 ≤ K := by dsimp [K]; linarith [le_abs_self (recipHeight 9)]
      simpa [B] using hb
    | succ n ih =>
      have hb : 0 < B n := by dsimp [B]; positivity
      have hs : B (n + 1) = B n * Real.exp 1 := by simp [B, Real.exp_add, mul_assoc]
      have hmono : B n ≤ B (n + 1) := by
        dsimp [B]; gcongr; exact_mod_cast Nat.le_succ n
      have h9 : 9 ≤ B (n + 1) := by
        dsimp [B]; exact le_mul_of_one_le_right (by norm_num) (Real.one_le_exp (by positivity))
      have hlog : Real.log (B (n + 1)) = Real.log 9 + ((n : ℝ) + 1) := by
        simp [B, Real.log_mul (by norm_num : (9 : ℝ) ≠ 0) (Real.exp_pos _).ne']
      have hinc := (recip_step hb hmono).trans
        (add_le_add ih (div_le_div_of_nonneg_right (hcount _ h9) hb.le))
      rw [hlog, hs, show A * (B n * Real.exp 1) * (Real.log 9 + ((n : ℝ) + 1)) / B n =
        A * Real.exp 1 * (Real.log 9 + ((n : ℝ) + 1)) by field_simp] at hinc
      have ha : 0 ≤ A * Real.exp 1 := by positivity
      have hk' : A * Real.exp 1 * (Real.log 9 + 2) ≤ K := le_max_right _ _
      have hl : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
      have hk : A * Real.exp 1 ≤ K := by nlinarith [mul_nonneg ha hl]
      rw [← hs] at hinc
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr hk) (Nat.cast_nonneg n)]
  refine ⟨9 * K, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hT hL
  let n := ⌈Real.log T⌉₊
  have ha : Real.log T ≤ (n : ℝ) := Nat.le_ceil _
  have hb : (n : ℝ) < Real.log T + 1 := Nat.ceil_lt_add_one (by linarith)
  have hTB : T ≤ B n := calc
    T = Real.exp (Real.log T) := (Real.exp_log hT).symm
    _ ≤ Real.exp (n : ℝ) := Real.exp_le_exp.mpr ha
    _ ≤ B n := by dsimp [B]; linarith [Real.exp_pos (n : ℝ)]
  apply ((recip_mono hTB).trans (hn n)).trans
  have hh : ((n : ℝ) + 1) ^ 2 ≤ (3 * Real.log T) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  nlinarith [mul_le_mul_of_nonneg_left hh hK.le]

/-- A single frequency is blind to a prescribed nonzero shortening at each
integer multiple of its period in frequency. -/
theorem phase_at_resonant_frequency {h : ℝ} (hh : h ≠ 0) (k : ℤ) :
    phase ((k : ℝ) * (2 * Real.pi) / h) h = 1 := by
  unfold phase
  rw [div_mul_cancel₀ _ hh]
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I k using 2 <;> ring

/-- Exact chord lower bound at the two observation frequencies. -/
theorem two_frequency_sine_lower (u h : ℝ) :
    |Real.sin (h / 2)| ≤ max ‖phase u h - 1‖ ‖phase (u - 1) h - 1‖ := by
  have he : ‖phase 1 h - 1‖ = 2 * |Real.sin (h / 2)| := by
    simp only [phase, one_mul, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hp := two_frequency_phase_lower u h
  rw [he] at hp
  linarith

/-- Supremum over all positive-height zero occurrences. -/
def stripWidth : ℝ := sSup {d : ℝ | ∃ (H : ℝ) (ρ : ℂ), ρ ∈ cutoff H ∧ d = |ρ.re - 1 / 2|}

private theorem width_bdd :
    BddAbove {d : ℝ | ∃ (H : ℝ) (ρ : ℂ), ρ ∈ cutoff H ∧ d = |ρ.re - 1 / 2|} :=
  ⟨1 / 2, fun _ ⟨_, _, hz, e⟩ => e ▸ (displacement_lt_half hz).le⟩

theorem displacement_le_stripWidth {T : ℝ} {ρ : ℂ} (hz : ρ ∈ cutoff T) :
    |ρ.re - 1 / 2| ≤ stripWidth := le_csSup width_bdd ⟨T, ρ, hz, rfl⟩

/-- Normalized cost at two prescribed frequencies one unit apart. -/
def frequencyPairCost (T u : ℝ) : ℝ :=
  max (radialCost T u) (radialCost T (u - 1)) / T

theorem frequencyPairCost_eq_zero_iff {T : ℝ} (hT : 0 < T) (u : ℝ) :
    frequencyPairCost T u = 0 ↔ ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 := by
  simpa only [frequencyPairCost, div_eq_zero_iff, hT.ne', or_false] using
    (two_frequency_cost_zero_iff T u)

/-- Maximum of the two costs after the common ordinate cutoff and normalization. -/
def pairCost (T θ : ℝ) : ℝ :=
  frequencyPairCost T (θ * Real.log T)

private theorem radialCost_le {T u v : ℝ} (hvu : |v| ≤ u) :
    radialCost T v ≤ Real.exp (u * stripWidth) * u * recipHeight T := by
  let b := Real.exp (u * stripWidth) * u
  have h := realSum_mono T _ (fun ρ => (1 / ρ.im) * b) (fun ρ hz => by
    have hg := (mem_cutoff.mp hz).2.1
    have hD := displacement_le_stripWidth hz
    have hd := displacement_lt_half hz
    have hn := abs_nonneg (ρ.re - 1 / 2)
    have hu := (abs_nonneg v).trans hvu
    have hc : Real.cosh (v * |ρ.re - 1 / 2|) ≤ Real.exp (u * stripWidth) := by
      rw [Real.cosh_eq]
      have hmax := mul_le_mul hvu hD hn hu
      have hp := (mul_le_mul_of_nonneg_right (le_abs_self v) hn).trans hmax
      have hn' : -(v * |ρ.re - 1 / 2|) ≤ u * stripWidth := by
        simpa only [neg_mul] using (mul_le_mul_of_nonneg_right (neg_le_abs v) hn).trans hmax
      linarith [Real.exp_le_exp.mpr hp, Real.exp_le_exp.mpr hn']
    have hr : 0 ≤ shortening ρ := by
      rw [(shortening_eq_and_le hg).1]
      exact div_nonneg (sq_nonneg _) (by linarith [show 0 ≤ radius ρ from Real.sqrt_nonneg _])
    have hs : shortening ρ ≤ 1 / ρ.im := by
      apply (shortening_eq_and_le hg).2.trans
      rw [div_le_div_iff₀ (by linarith) hg]
      have hsq : |ρ.re - 1 / 2| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hn hd.le 2
      nlinarith [mul_le_mul_of_nonneg_right hsq hg.le]
    have hp : ‖phase v (radius ρ) - phase v ρ.im‖ ≤ u * (1 / ρ.im) := by
      have hl := OrdinateLagPhase.phase_norm_sub_le v (radius ρ) ρ.im
      have hl' : ‖phase v (radius ρ) - phase v ρ.im‖ ≤ |v| * |shortening ρ| := by
        simpa only [OrdinateLagPhase.phase, ZeroOrdinate.phase, mul_comm Complex.I,
          shortening] using hl
      rw [abs_of_nonneg hr] at hl'
      exact hl'.trans (mul_le_mul hvu hs hr hu)
    exact (mul_le_mul hc hp (norm_nonneg _) (Real.exp_pos _).le).trans_eq
      (by dsimp only [b]; ring))
  simpa only [radialCost, realSum_mul_const, recipHeight, b, mul_comm (realSum T _)] using h

private theorem width_witness (hD : 0 < stripWidth) {a : ℝ} (ha : a < stripWidth) :
    ∃ (H : ℝ) (ρ : ℂ), ρ ∈ cutoff H ∧ max 0 a < |ρ.re - 1 / 2| := by
  let s := {d : ℝ | ∃ (H : ℝ) (ρ : ℂ), ρ ∈ cutoff H ∧ d = |ρ.re - 1 / 2|}
  have hne : s.Nonempty := by
    by_contra h
    have he := Set.not_nonempty_iff_eq_empty.mp h
    change 0 < sSup s at hD
    simp [he] at hD
  obtain ⟨d, ⟨H, ρ, hρ, rfl⟩, hd⟩ := exists_lt_of_lt_csSup hne (max_lt hD ha)
  exact ⟨H, ρ, hρ, hd⟩

/-- A fixed off-line occurrence supplies a strictly positive lower coefficient
at its own exponent, independently of height after its inclusion. -/
theorem eventually_pairCost_lower {H : ℝ} {ρ : ℂ} (hz : ρ ∈ cutoff H)
    (hd : 0 < |ρ.re - 1 / 2|) (θ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop,
      c * Real.exp ((θ * |ρ.re - 1 / 2| - 1) * Real.log T) ≤ pairCost T θ := by
  let d := |ρ.re - 1 / 2|
  let v := ‖phase 1 (shortening ρ) - 1‖
  have hs := shortening_pos_lt_half hz (sub_ne_zero.mp (abs_pos.mp hd))
  have hv : 0 < v := unit_phase_defect_pos hs.1 hs.2
  refine ⟨Real.exp (-d) / 4 * v, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop H, eventually_gt_atTop (0 : ℝ)] with T hH hT
  apply (le_div_iff₀ hT).mpr
  have hb := two_frequency_cost_lower (cutoff_subset hH hz) (θ * Real.log T)
  apply le_trans (le_of_eq ?_) hb
  change Real.exp (-d) / 4 * v * Real.exp ((θ * d - 1) * Real.log T) * T =
    Real.exp ((θ * Real.log T - 1) * d) / 4 * v
  conv_lhs => rw [show T = Real.exp (Real.log T) from (Real.exp_log hT).symm]
  simp only [Real.log_exp]
  rw [show (θ * Real.log T - 1) * d = -d + ((θ * d - 1) * Real.log T + Real.log T) by ring,
    Real.exp_add, Real.exp_add]
  ring

private theorem eventually_pairCost_upper {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      pairCost T θ ≤ C * (Real.log T) ^ 3 * Real.exp ((θ * stripWidth - 1) * Real.log T) := by
  obtain ⟨A, hA, hrec⟩ := eventually_reciprocal_height_le_log_sq
  refine ⟨A * θ, by positivity, ?_⟩
  filter_upwards [hrec, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 / θ)] with T hR hT hL
  have hu : 1 ≤ θ * Real.log T := by linarith [(div_le_iff₀ hθ).mp hL]
  have hb := max_le
    (radialCost_le (T := T) (u := θ * Real.log T) (v := θ * Real.log T)
      (abs_of_nonneg (by linarith)).le)
    (radialCost_le (T := T) (u := θ * Real.log T) (v := θ * Real.log T - 1)
      (abs_le.mpr ⟨by linarith, by linarith⟩))
  have ht : 0 < T := by linarith
  apply (div_le_iff₀ ht).mpr
  apply (hb.trans (mul_le_mul_of_nonneg_left hR
    (mul_nonneg (Real.exp_pos _).le (by linarith)))).trans_eq
  rw [show (θ * stripWidth - 1) * Real.log T = (θ * Real.log T) * stripWidth - Real.log T by ring,
    Real.exp_sub, Real.exp_log ht]
  field_simp

/-- Exact growth exponent of the normalized two-frequency cost. The supremum
need not be attained. The positive-width assumption ensures eventual positivity. -/
theorem tendsto_log_pairCost_div_log {θ : ℝ} (hθ : 0 < θ) (hD : 0 < stripWidth) :
    Tendsto (fun T : ℝ => Real.log (pairCost T θ) / Real.log T) atTop
      (𝓝 (θ * stripWidth - 1)) := by
  have hcst (c : ℝ) : Tendsto (fun T : ℝ => c / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hth : (a + 1) / θ < stripWidth := (div_lt_iff₀ hθ).mpr (by linarith)
    obtain ⟨H, ρ, hz, hd⟩ := width_witness hD hth
    have hd0 := (le_max_left _ _).trans_lt hd
    have had := (div_lt_iff₀ hθ).mp ((le_max_right _ _).trans_lt hd)
    obtain ⟨c, hc, hb⟩ := eventually_pairCost_lower hz hd0 θ
    have hlim := (hcst (Real.log c)).eventually_const_lt
      (show a - (θ * |ρ.re - 1 / 2| - 1) < 0 by linarith)
    filter_upwards [hb, hlim, eventually_gt_atTop (1 : ℝ)] with T hb hl hT
    have hL := Real.log_pos hT
    have hh := Real.log_le_log (mul_pos hc (Real.exp_pos _)) hb
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hh
    exact (lt_div_iff₀ hL).mpr (by nlinarith [(lt_div_iff₀ hL).mp hl])
  · intro b hb
    obtain ⟨C, hC, hup⟩ := eventually_pairCost_upper hθ
    obtain ⟨H, ρ, hz, hd⟩ := width_witness hD hD
    obtain ⟨c, hc, hlo⟩ := eventually_pairCost_lower hz ((le_max_left _ _).trans_lt hd) θ
    have hlog : Tendsto (fun T : ℝ => Real.log (Real.log T) / Real.log T) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
    have herr : Tendsto (fun T : ℝ => Real.log C / Real.log T +
        3 * (Real.log (Real.log T) / Real.log T)) atTop (𝓝 0) := by
      simpa using (hcst (Real.log C)).add (hlog.const_mul 3)
    filter_upwards [hup, hlo, eventually_gt_atTop (1 : ℝ),
      herr.eventually_lt_const (sub_pos.mpr hb)] with T hup hlo hT he
    have hL := Real.log_pos hT
    have hp := (mul_pos hc (Real.exp_pos _)).trans_le hlo
    have hh := Real.log_le_log hp hup
    rw [Real.log_mul (mul_pos hC (pow_pos hL _)).ne' (Real.exp_pos _).ne',
      Real.log_mul hC.ne' (pow_pos hL _).ne', Real.log_pow, Real.log_exp] at hh
    have he' : (Real.log C + 3 * Real.log (Real.log T)) / Real.log T < b - (θ * stripWidth - 1) := by
      simpa only [add_div, mul_div_assoc] using he
    apply (div_lt_iff₀ hL).mpr
    push_cast at hh
    nlinarith [(div_lt_iff₀ hL).mp he']


private theorem le_radialBandCost {T U v : ℝ} (hT : 0 < T) (hv : |v| ≤ U) :
    radialCost T v / T ≤ radialBandCost T U := by
  let S := {c : ℝ | ∃ u : ℝ, |u| ≤ U ∧ c = radialCost T u / T}
  have hmem : radialCost T v / T ∈ S := ⟨v, hv, rfl⟩
  apply le_csSup _ hmem
  refine ⟨Real.exp (U * stripWidth) * U * recipHeight T / T, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact div_le_div_of_nonneg_right (radialCost_le hw) hT.le

/-- The last odd multiple of π gives the stated coefficient, including at threshold. -/
theorem eventually_radialBandCost_lower {H : ℝ} {ρ : ℂ} (hz : ρ ∈ cutoff H)
    (hoff : ρ.re ≠ 1 / 2) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ T : ℝ in atTop,
      Real.exp (-2 * Real.pi * |ρ.re - 1 / 2| / shortening ρ) *
        T ^ (θ * |ρ.re - 1 / 2| - 1) ≤ radialBandCost T (θ * Real.log T) := by
  let p := 2 * Real.pi / shortening ρ
  filter_upwards [eventually_ge_atTop H, eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (p / θ)] with T hH hT hL
  obtain ⟨v, hv, hb⟩ := exists_frequency_radial_lower (cutoff_subset hH hz) hoff
    (U := θ * Real.log T) (by linarith [(div_le_iff₀ hθ).mp hL])
  apply le_trans _ (le_radialBandCost hT hv)
  apply (le_div_iff₀ hT).mpr
  apply le_trans (le_of_eq ?_) hb
  rw [Real.rpow_sub hT, Real.rpow_one, Real.rpow_def_of_pos hT]
  rw [show (θ * Real.log T - 2 * Real.pi / shortening ρ) * |ρ.re - 1 / 2| =
    -2 * Real.pi * |ρ.re - 1 / 2| / shortening ρ + Real.log T * (θ * |ρ.re - 1 / 2|) by ring,
    Real.exp_add]
  field_simp

/-- Vanishing lower limit excludes equality at the threshold as well. Cofinal
small values express the lower limit in the extended nonnegative reals. -/
theorem displacement_lt_of_frequently_small_band {θ : ℝ} (hθ : 0 < θ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ T : ℝ in atTop, radialBandCost T (θ * Real.log T) < ε)
    {H : ℝ} {ρ : ℂ} (hz : ρ ∈ cutoff H) : |ρ.re - 1 / 2| < 1 / θ := by
  by_contra! hd
  have hd' := (div_le_iff₀ hθ).mp hd
  have hoff : ρ.re ≠ 1 / 2 := by
    intro he
    norm_num [he] at hd'
  let c := Real.exp (-2 * Real.pi * |ρ.re - 1 / 2| / shortening ρ)
  have hp := eventually_radialBandCost_lower hz hoff hθ
  obtain ⟨T, ht, hlow, hT⟩ := ((h c (Real.exp_pos _)).and_eventually
    (hp.and (eventually_ge_atTop (1 : ℝ)))).exists
  have hpow : 1 ≤ T ^ (θ * |ρ.re - 1 / 2| - 1) :=
    Real.one_le_rpow hT (by linarith)
  exact (not_lt_of_ge ((le_mul_of_one_le_right (Real.exp_pos _).le hpow).trans hlow)) ht

theorem riemannHypothesis_iff_unbounded_radialBandCost :
    RiemannHypothesis ↔ ∀ A : ℝ, ∃ θ : ℝ, A ≤ θ ∧ 0 < θ ∧
      ∀ ε : ℝ, 0 < ε → ∃ᶠ T : ℝ in atTop, radialBandCost T (θ * Real.log T) < ε := by
  have hcrit := MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH.symm.trans
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff
  constructor
  · intro h A
    let θ := max A 1
    have hθ : 0 < θ := zero_lt_one.trans_le (le_max_right _ _)
    refine ⟨θ, le_max_left _ _, hθ, ?_⟩
    intro ε hε
    apply Filter.Eventually.frequently
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact (radialBandCost_le (mul_nonneg hθ.le (Real.log_nonneg hT))
      (fun u _ => by simp [radialCost_eq_zero_of_rh h T u])).trans_lt hε
  · intro h
    apply hcrit.mpr
    intro H ρ hz
    by_contra hoff
    have hd := abs_pos.mpr (sub_ne_zero.mpr hoff)
    obtain ⟨θ, hbound, hθ, hsmall⟩ := h (1 / |ρ.re - 1 / 2|)
    have hlt := (lt_div_iff₀ hθ).mp (displacement_lt_of_frequently_small_band hθ hsmall hz)
    linarith [(div_le_iff₀ hd).mp hbound]

private theorem frequencyPairCost_lower {H : ℝ} {ρ : ℂ} (hz : ρ ∈ cutoff H)
    (hd : 0 < |ρ.re - 1 / 2|) :
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, H ≤ T → 0 < T → ∀ u : ℝ,
      c * Real.exp (u * |ρ.re - 1 / 2| - Real.log T) ≤ frequencyPairCost T u := by
  let d := |ρ.re - 1 / 2|
  let v := ‖phase 1 (shortening ρ) - 1‖
  obtain ⟨hl, hu⟩ := shortening_pos_lt_half hz (sub_ne_zero.mp (abs_pos.mp hd))
  have hv : 0 < v := unit_phase_defect_pos hl hu
  refine ⟨Real.exp (-d) / 4 * v, by positivity, ?_⟩
  intro T hH hT u
  apply (le_div_iff₀ hT).mpr
  apply le_trans (le_of_eq ?_) (two_frequency_cost_lower (cutoff_subset hH hz) u)
  change Real.exp (-d) / 4 * v * Real.exp (u * d - Real.log T) * T =
    Real.exp ((u - 1) * d) / 4 * v
  rw [Real.exp_sub, Real.exp_log hT, show (u - 1) * d = -d + u * d by ring, Real.exp_add]
  field_simp

theorem eventually_frequencyPairCost_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, 1 ≤ u →
      frequencyPairCost T u ≤ C * u * (Real.log T) ^ 2 * Real.exp (u * stripWidth) / T := by
  obtain ⟨C, hC, hr⟩ := eventually_reciprocal_height_le_log_sq
  refine ⟨C, hC, ?_⟩
  filter_upwards [hr, eventually_gt_atTop (0 : ℝ)] with T hR hT
  intro u hu
  apply div_le_div_of_nonneg_right _ hT.le
  have hh := max_le (radialCost_le (T := T) (u := u) (v := u) (by rw [abs_of_nonneg (by linarith)]))
    (radialCost_le (T := T) (u := u) (v := u-1) (abs_le.mpr ⟨by linarith, by linarith⟩))
  exact (hh.trans (mul_le_mul_of_nonneg_left hR (mul_nonneg (Real.exp_pos _).le
    (by linarith)))).trans_eq (by ring)

/-- On every schedule growing faster than log height the normalized log pair
cost recovers the full displacement supremum, even if it is unattained. -/
theorem tendsto_log_frequencyPairCost_div_schedule {u : ℝ → ℝ}
    (hu : Tendsto u atTop atTop)
    (hLu : Tendsto (fun T => Real.log T / u T) atTop (𝓝 0)) (hD : 0 < stripWidth) :
    Tendsto (fun T => Real.log (frequencyPairCost T (u T)) / u T) atTop (𝓝 stripWidth) := by
  have hconst (x : ℝ) : Tendsto (fun T => x / u T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hu
  have hlog : Tendsto (fun T => Real.log (u T) / u T) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hu
  have hll : Tendsto (fun T : ℝ => Real.log (Real.log T) / Real.log T) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hllu : Tendsto (fun T => Real.log (Real.log T) / u T) atTop (𝓝 0) := by
    apply (show Tendsto _ atTop (𝓝 (0 : ℝ)) from by simpa using hll.mul hLu).congr'
    filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hT
    field_simp
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨H, ρ, hz, hd⟩ := width_witness hD ha
    obtain ⟨c, hc, hb⟩ := frequencyPairCost_lower hz ((le_max_left _ _).trans_lt hd)
    have herr : Tendsto (fun T => Real.log c / u T - Real.log T / u T) atTop (𝓝 0) := by
      simpa using (hconst (Real.log c)).sub hLu
    have ham := (le_max_right _ _).trans_lt hd
    filter_upwards [eventually_ge_atTop H, eventually_gt_atTop (0 : ℝ), hu.eventually_gt_atTop 0,
      herr.eventually_const_lt (show a - |ρ.re - 1 / 2| < 0 by linarith)]
      with T hH hT hut he
    have hh := Real.log_le_log (mul_pos hc (Real.exp_pos _)) (hb T hH hT (u T))
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hh
    rw [← sub_div, lt_div_iff₀ hut] at he
    exact (lt_div_iff₀ hut).mpr (by linarith)
  · intro b hb
    obtain ⟨C, hC, hub⟩ := eventually_frequencyPairCost_upper
    obtain ⟨H, ρ, hz, hd⟩ := width_witness hD hD
    obtain ⟨c, hc, hlb⟩ := frequencyPairCost_lower hz ((le_max_left _ _).trans_lt hd)
    have herr : Tendsto (fun T => Real.log C / u T + Real.log (u T) / u T +
        2 * (Real.log (Real.log T) / u T) - Real.log T / u T) atTop (𝓝 0) := by
      simpa using (((hconst (Real.log C)).add hlog).add (hllu.const_mul 2)).sub hLu
    filter_upwards [hub, eventually_ge_atTop H, eventually_gt_atTop (1 : ℝ),
      hu.eventually_ge_atTop 1, herr.eventually_lt_const (sub_pos.mpr hb)] with T hup hH hT hU he
    have ht := zero_lt_one.trans hT
    have hut := zero_lt_one.trans_le hU
    have hL := Real.log_pos hT
    have hpos := (mul_pos hc (Real.exp_pos _)).trans_le (hlb T hH ht (u T))
    have hh := Real.log_le_log hpos (hup (u T) hU)
    rw [Real.log_div (by positivity) ht.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (pow_pos hL 2).ne', Real.log_mul hC.ne' hut.ne',
      Real.log_pow, Real.log_exp] at hh
    have he' : (Real.log C + Real.log (u T) + 2 * Real.log (Real.log T) - Real.log T) / u T <
        b - stripWidth := by simpa only [sub_div, add_div, mul_div_assoc] using he
    apply (div_lt_iff₀ hut).mpr
    push_cast at hh
    nlinarith [(div_lt_iff₀ hut).mp he']

private theorem logSq_schedule :
    Tendsto (fun T : ℝ => (Real.log T) ^ 2) atTop atTop ∧
    Tendsto (fun T : ℝ => Real.log T / (Real.log T) ^ 2) atTop (𝓝 0) := by
  constructor
  · exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Real.tendsto_log_atTop
  · apply (show Tendsto (fun T : ℝ => 1 / Real.log T) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).congr'
    filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hL
    field_simp

theorem tendsto_log_frequencyPairCost_div_log_sq (hD : 0 < stripWidth) :
    Tendsto (fun T : ℝ => Real.log (frequencyPairCost T ((Real.log T)^2)) / (Real.log T)^2)
      atTop (𝓝 stripWidth) :=
  tendsto_log_frequencyPairCost_div_schedule logSq_schedule.1 logSq_schedule.2 hD

theorem tendsto_frequencyPairCost_atTop_of_pos_width {u : ℝ → ℝ}
    (hu : Tendsto u atTop atTop)
    (hLu : Tendsto (fun T => Real.log T / u T) atTop (𝓝 0)) (hD : 0 < stripWidth) :
    Tendsto (fun T => frequencyPairCost T (u T)) atTop atTop := by
  have hlim := tendsto_log_frequencyPairCost_div_schedule hu hLu hD
  obtain ⟨H, ρ, hz, hd⟩ := width_witness hD hD
  obtain ⟨c, hc, hlo⟩ := frequencyPairCost_lower hz ((le_max_left _ _).trans_lt hd)
  apply tendsto_atTop.2
  intro B
  have hsmall : Tendsto (fun T => Real.log (max 1 B) / u T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hu
  filter_upwards [eventually_ge_atTop H, eventually_gt_atTop (0 : ℝ), hu.eventually_gt_atTop 0,
    hlim.eventually_const_lt (show stripWidth / 2 < stripWidth by linarith),
    hsmall.eventually_lt_const (show 0 < stripWidth / 2 by linarith)] with T hH hT hut hl hs
  have hp := (mul_pos hc (Real.exp_pos _)).trans_le (hlo T hH hT (u T))
  have hab := (div_lt_div_iff_of_pos_right hut).mp (hs.trans hl)
  have hlarge : max 1 B < frequencyPairCost T (u T) :=
    lt_of_not_ge fun h => (not_lt_of_ge (Real.log_le_log hp h)) hab
  exact (le_max_right 1 B).trans hlarge.le

/-- A single divergent sequence of heights with a common finite bound suffices. -/
theorem riemannHypothesis_iff_bounded_log_sq_pairCost :
    RiemannHypothesis ↔ ∃ (t : ℕ → ℝ) (B : ℝ), Tendsto t atTop atTop ∧
      ∀ n, 0 < t n ∧ frequencyPairCost (t n) ((Real.log (t n)) ^ 2) ≤ B := by
  constructor
  · intro h
    refine ⟨fun n => (n : ℝ) + 1, 0,
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop, ?_⟩
    intro n
    exact ⟨by positivity, by simp [frequencyPairCost, radialCost_eq_zero_of_rh h]⟩
  · rintro ⟨t, B, ht, hB⟩
    have hcrit := MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff
    apply hcrit.mpr
    intro H ρ hz
    by_contra hoff
    have hd := abs_pos.mpr (sub_ne_zero.mpr hoff)
    have hD := hd.trans_le (displacement_le_stripWidth hz)
    have hdiv := (tendsto_frequencyPairCost_atTop_of_pos_width
      logSq_schedule.1 logSq_schedule.2 hD).comp ht
    obtain ⟨n, hn⟩ := (hdiv.eventually_gt_atTop B).exists
    exact (not_lt_of_ge (hB n).2) hn

end RiemannResearch.Analysis.ActualRadialShortening
