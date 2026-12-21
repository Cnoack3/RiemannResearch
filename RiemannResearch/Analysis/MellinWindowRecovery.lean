import RiemannResearch.Analysis.MellinWindows
import RiemannResearch.Analysis.SineGaussianMoment
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Absolute recovery of a weighted twin count

Source: user-provided "Twin primes and zeta-zero simplicity through Mellin windows",
§§1.2–1.3, for the fourth-power kernel, unit threshold and power window.
We also analyze an iterated polynomial in the response on wider windows.
The polynomial acts separately on each pair before summation.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.TwinMellinWindow

theorem response_le_one (u : ℝ) : response u ≤ 1 := by
  let v := Real.pi / 2 * (u - 2)
  have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one v) 4
  rw [← abs_pow, one_pow] at h
  exact (le_abs_self _).trans h

/-- A global quadratic loss. No unspecified continuity radius is involved. -/
theorem response_loss {u η : ℝ} (hu : |u - 2| ≤ 2 * η) :
    1 - response u ≤ 7 * η ^ 2 := by
  let v := Real.pi / 2 * (u - 2)
  have hv : |v| ≤ Real.pi * η := by
    unfold v
    rw [abs_mul, abs_of_pos (half_pos Real.pi_pos)]
    exact (mul_le_mul_of_nonneg_left hu (half_pos Real.pi_pos).le).trans (le_of_eq (by ring))
  have hs := (sq_le_sq₀ (abs_nonneg v) ((abs_nonneg v).trans hv)).2 hv
  rw [sq_abs, mul_pow Real.pi η] at hs
  have hπ : Real.pi ^ 2 ≤ 10 := by
    nlinarith only [Real.pi_pos, Real.pi_lt_d20]
  change 1 - Real.sinc v ^ 4 ≤ _
  nlinarith only [GaussianGapTests.one_sub_sinc_sq_le v, sq_nonneg (1 - Real.sinc v ^ 2),
    hs, mul_le_mul_of_nonneg_right hπ (sq_nonneg η), sq_nonneg η]

theorem twin_loss {P : Finset ℕ} {X η : ℝ} (hw : PrimeWindow X η P)
    (hx : 0 < X) {p : ℕ} (hp : p ∈ P) (hq : p + 2 ∈ P) :
    1 - pairValue X p (p + 2) ≤ 7 * η ^ 2 := by
  have h := distortion hx (hw p hp).2.1 (hw p hp).2.2
    (hw (p + 2) hq).2.1 (hw (p + 2) hq).2.2
  rw [show ((↑(p + 2) : ℝ) - p) = 2 by push_cast; ring, abs_two, mul_comm η] at h
  exact response_loss h

/-- One pair gives energy strictly above two, throughout the original width range. -/
theorem twin_energy_gt_two {P : Finset ℕ} {X η : ℝ} (hw : PrimeWindow X η P)
    (hx : 2 < X) (hl : 2 ≤ Real.log X) (hη : 0 ≤ η) (he : η ≤ 1 / 4)
    (ht : ∃ p ∈ P, p + 2 ∈ P) : 2 < energy P X := by
  obtain ⟨p,hp,hq⟩ := ht
  have hx' : 0 < X := by linarith
  have hs : 1 / 2 < pairValue X p (p + 2) := by
    nlinarith only [twin_loss hw hx' hp hq, (sq_le_sq₀ hη (by norm_num : (0:ℝ) ≤ 1/4)).2 he]
  have hl' (q : ℕ) (hq : q ∈ P) : 2 ≤ Real.log q :=
    hl.trans (Real.log_le_log hx' (hw q hq).2.1)
  have hn (a : ℕ) (ha : a ∈ P) (b : ℕ) (hb : b ∈ P) :
      0 ≤ Real.log a * Real.log b * pairValue X a b :=
    mul_nonneg (mul_nonneg (by linarith [hl' a ha]) (by linarith [hl' b hb])) (response_nonneg _)
  have hm : 4 ≤ Real.log p * Real.log (p + 2 : ℕ) := by
    nlinarith [hl' p hp,hl' (p + 2) hq]
  have hy : 2 < Real.log p * Real.log (p + 2 : ℕ) * pairValue X p (p + 2) := by
    nlinarith
  apply hy.trans_le
  exact (Finset.single_le_sum (hn p hp) hq).trans (Finset.single_le_sum
    (fun a ha => Finset.sum_nonneg (hn a ha)) hp)

/-- The full finite equivalence at the fixed unit threshold. -/
theorem unit_threshold {P : Finset ℕ} {X η : ℝ} (hw : PrimeWindow X η P)
    (hx : 2 < X) (hl : 2 ≤ Real.log X) (hη : 0 ≤ η) (he : η ≤ 1 / 4)
    (hb : mass P ^ 2 * (4 * η) ^ 4 ≤ 1) :
    (mass P ^ 2 * (4 * η) ^ 4 < energy P X ↔ 1 < energy P X) ∧
    (1 < energy P X ↔ ∃ p ∈ P, p + 2 ∈ P) := by
  have h (ht : ∃ p ∈ P, p + 2 ∈ P) : 1 < energy P X :=
    lt_trans one_lt_two (twin_energy_gt_two hw hx hl hη he ht)
  exact ⟨⟨fun he' => h (detects hw hx hη he he'), hb.trans_lt⟩,
    ⟨fun he' => detects hw hx hη he (hb.trans_lt he'), h⟩⟩

/-- The weighted count, with neither a kernel nor a normalization. -/
def twinMass (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P, if q = p + 2 then Real.log p * Real.log q else 0

/-- The two signed terms are the leakage and the attenuation on actual twins. -/
theorem energy_error (P : Finset ℕ) (X : ℝ) :
    energy P X - twinMass P = leakage P X - (twinMass P - twins P X) := by
  rw [decomposition]
  ring

theorem attenuation {P : Finset ℕ} {X η L : ℝ} (hw : PrimeWindow X η P)
    (hx : 2 < X) (hL : ∀ p ∈ P, Real.log p ≤ L) :
    0 ≤ twinMass P - twins P X ∧
    twinMass P - twins P X ≤ P.card * (L ^ 2 * (7 * η ^ 2)) := by
  have hl (p : ℕ) (hp : p ∈ P) :=
    Real.log_nonneg ((show 1 ≤ X by linarith).trans (hw p hp).2.1)
  have ht : twinMass P - twins P X =
      ∑ p ∈ P, ∑ q ∈ P, if q = p + 2 then
        Real.log p * Real.log q * (1 - pairValue X p q) else 0 := by
    unfold twinMass twins
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split <;> ring
  rw [ht]
  constructor
  · refine Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun q hq => ?_
    split
    · exact mul_nonneg (mul_nonneg (hl p hp) (hl q hq)) (sub_nonneg.mpr (response_le_one _))
    · exact le_rfl
  · calc
      _ ≤ ∑ _p ∈ P, L ^ 2 * (7 * η ^ 2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.sum_ite_eq']
        split
        · rename_i hq
          have h := mul_le_mul (hL p hp) (hL (p+2) hq) (hl (p+2) hq) ((hl p hp).trans (hL p hp))
          rw [← sq] at h
          exact mul_le_mul h (twin_loss hw (by linarith) hp hq)
            (sub_nonneg.mpr (response_le_one _)) (sq_nonneg L)
        · positivity
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem mass_bound {P : Finset ℕ} {X η L : ℝ} (hw : PrimeWindow X η P)
    (hx : 2 < X) (hL : ∀ p ∈ P, Real.log p ≤ L) :
    0 ≤ mass P ∧ mass P ≤ P.card * L := by
  constructor
  · exact Finset.sum_nonneg fun p hp =>
      Real.log_nonneg ((show 1 ≤ X by linarith).trans (hw p hp).2.1)
  · exact (Finset.sum_le_sum hL).trans (by rw [Finset.sum_const, nsmul_eq_mul])

/-- In particular, attenuation costs one factor of the cardinality, not two. -/
theorem error_interval {P : Finset ℕ} {X η L : ℝ} (hw : PrimeWindow X η P)
    (hx : 2 < X) (hη : 0 ≤ η) (he : η ≤ 1 / 4) (hL : ∀ p ∈ P, Real.log p ≤ L) :
    -(P.card * (L ^ 2 * (7 * η ^ 2))) ≤ energy P X - twinMass P ∧
    energy P X - twinMass P ≤ mass P ^ 2 * (4 * η) ^ 4 := by
  rw [energy_error]
  have h := leakage_bounds hw hx hη he
  have a := attenuation hw hx hL
  constructor <;> linarith

/-- All primes in the closed real interval [X,X+Y]. -/
def fullWindow (X Y : ℝ) : Finset ℕ :=
  (Finset.Icc ⌈X⌉₊ ⌊X+Y⌋₊).filter Nat.Prime

theorem mem_fullWindow {X Y : ℝ} (h : 0 ≤ X + Y) {p : ℕ} :
    p ∈ fullWindow X Y ↔ p.Prime ∧ X ≤ p ∧ (p : ℝ) ≤ X + Y := by
  simp only [fullWindow, Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff h]
  tauto

theorem fullWindow_card {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ((fullWindow X Y).card : ℝ) ≤ Y + 1 := by
  have h : (fullWindow X Y).card ≤ (Finset.Icc ⌈X⌉₊ ⌊X + Y⌋₊).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [Nat.card_Icc] at h
  have hc : ⌈X⌉₊ ≤ ⌊X+Y⌋₊ + 1 := by
    rw [Nat.ceil_le, Nat.cast_add, Nat.cast_one]
    linarith [Nat.lt_floor_add_one (X+Y)]
  have h' : ((fullWindow X Y).card : ℝ) ≤ ((⌊X+Y⌋₊ + 1 - ⌈X⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_sub hc, Nat.cast_add, Nat.cast_one] at h'
  linarith [Nat.floor_le (add_nonneg hX hY), Nat.le_ceil X]

/-- Parameterizing X=t⁵ avoids rounding either endpoint of the real window. -/
theorem power_bounds {t : ℝ} (ht : 2 ≤ t) :
    let P := fullWindow (t ^ 5) (t ^ 3)
    PrimeWindow (t ^ 5) (1 / t ^ 2) P ∧
    mass P ^ 2 * (4 * (1 / t ^ 2)) ^ 4 ≤ 36864 * (Real.log t ^ 2 / t ^ 2) ∧
    -(504 * (Real.log t ^ 2 / t)) ≤ energy P (t ^ 5) - twinMass P ∧
    energy P (t ^ 5) - twinMass P ≤ 36864 * (Real.log t ^ 2 / t ^ 2) := by
  intro P
  have ht' : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have ht2 : 4 ≤ t ^ 2 := by nlinarith
  have hx : 2 < t ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) ht 5
    norm_num at this
    linarith
  have hw : PrimeWindow (t ^ 5) (1 / t ^ 2) P := by
    intro p hp
    rw [show t ^ 5 * (1 + 1 / t ^ 2) = t ^ 5 + t ^ 3 by field_simp]
    exact (mem_fullWindow (by positivity)).mp hp
  have he : 1 / t ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) ht2
  have hc : (P.card : ℝ) ≤ 2 * t ^ 3 := by
    refine (fullWindow_card (by positivity : 0 ≤ t ^ 5) (by positivity : 0 ≤ t ^ 3)).trans ?_
    linarith [one_le_pow₀ ht1 (n := 3)]
  have hl : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hL (p : ℕ) (hp : p ∈ P) : Real.log p ≤ 6 * Real.log t := by
    have ha := ((mem_fullWindow (by positivity : 0 ≤ t ^ 5 + t ^ 3)).mp hp).2.2
    have hb : (p : ℝ) ≤ t ^ 6 := by
      have h3 : t ^ 3 ≤ t ^ 5 := pow_le_pow_right₀ ht1 (by decide)
      nlinarith only [ha, h3, mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ t ^ 5)]
    have hp' : 0 < (p : ℝ) := lt_trans (by norm_num : (0:ℝ) < 2) (hx.trans_le (hw p hp).2.1)
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hp' hb
  obtain ⟨hm,hm'⟩ := mass_bound hw hx hL
  have hm'' := hm'.trans (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 6 * Real.log t))
  have hb : mass P ^ 2 * (4 * (1 / t ^ 2)) ^ 4 ≤ 36864 * (Real.log t ^ 2 / t ^ 2) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hm'' 2) (by positivity :
      0 ≤ (4 * (1 / t ^ 2)) ^ 4)).trans ?_
    exact le_of_eq (by field_simp; ring)
  obtain ⟨ha,ha'⟩ := error_interval hw hx (by positivity) he hL
  refine ⟨hw,hb,le_trans (neg_le_neg ?_) ha,ha'.trans hb⟩
  refine (mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ (6 * Real.log t) ^ 2 * (7 * (1 / t ^ 2) ^ 2))).trans ?_
  exact le_of_eq (by field_simp; ring)

def powerWindow (X : ℝ) := fullWindow X (X ^ (3 / 5 : ℝ))

private theorem root_window {X : ℝ} (hx : 0 < X) :
    (X ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = X ∧
    fullWindow ((X ^ (1 / 5 : ℝ)) ^ (5 : ℕ)) ((X ^ (1 / 5 : ℝ)) ^ (3 : ℕ)) = powerWindow X := by
  have h : (X ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = X := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  refine ⟨h,?_⟩
  rw [h, ← Real.rpow_mul_natCast hx.le]
  unfold powerWindow
  norm_num

private theorem log_scale_limit :
    Tendsto (fun t : ℝ => Real.log t ^ 2 / t) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp Real.tendsto_log_atTop
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Function.comp_def, Real.exp_neg, Real.exp_log ht, div_eq_mul_inv]

private theorem power_budget_limit :
    Tendsto (fun X : ℝ => 36864 * (Real.log (X ^ (1/5 : ℝ)) ^ 2 / (X ^ (1/5 : ℝ)) ^ 2))
      atTop (𝓝 0) := by
  have hh := ((log_scale_limit.div_atTop (tendsto_id : Tendsto (@id ℝ) atTop atTop)).const_mul
    (36864:ℝ)).comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/5))
  rw [mul_zero] at hh
  refine hh.congr' (Eventually.of_forall fun X => ?_)
  simp only [Function.comp_def, id_eq]
  ring

/-- The absolute error goes to zero before any division by the window length. -/
theorem power_error_tendsto :
    Tendsto (fun X : ℝ => energy (powerWindow X) X - twinMass (powerWindow X)) atTop (𝓝 0) := by
  have hr := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/5)
  have hlo := ((log_scale_limit.comp hr).const_mul (504 : ℝ)).neg
  rw [mul_zero, neg_zero] at hlo
  have h : ∀ᶠ X : ℝ in atTop,
      -(504 * (Real.log (X ^ (1/5 : ℝ)) ^ 2 / (X ^ (1/5 : ℝ)))) ≤
        energy (powerWindow X) X - twinMass (powerWindow X) ∧
      energy (powerWindow X) X - twinMass (powerWindow X) ≤
        36864 * (Real.log (X ^ (1/5 : ℝ)) ^ 2 / (X ^ (1/5 : ℝ)) ^ 2) := by
    filter_upwards [eventually_gt_atTop (0:ℝ), hr.eventually (eventually_ge_atTop 2)] with X hx ht
    have hh := (power_bounds ht).2.2
    rw [(root_window hx).2, (root_window hx).1] at hh
    exact hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo power_budget_limit
    (h.mono fun _ h' => h'.1) (h.mono fun _ h' => h'.2)

/-- Every sufficiently large real center gets the same threshold. -/
theorem power_detection :
    ∀ᶠ X : ℝ in atTop, 1 < energy (powerWindow X) X ↔
      ∃ p ∈ powerWindow X, p + 2 ∈ powerWindow X := by
  have hr := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/5)
  filter_upwards [eventually_gt_atTop (2:ℝ), hr.eventually (eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    power_budget_limit.eventually (gt_mem_nhds zero_lt_one)] with X hx ht hl hb
  have hx' : 0 < X := by linarith
  obtain ⟨hw, hB, _⟩ := power_bounds ht
  rw [(root_window hx').2, (root_window hx').1] at hw
  rw [(root_window hx').2] at hB
  have he : 1 / (X ^ (1/5 : ℝ)) ^ 2 ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  exact (unit_threshold hw hx hl (by positivity) he (hB.trans (le_of_lt hb))).2

/-- A fixed test on the actual full prime windows. Only cofinal success remains open. -/
theorem unbounded_iff_power :
    (∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime) ↔
    ∀ A : ℝ, ∃ X : ℝ, A < X ∧ 1 < energy (powerWindow X) X := by
  obtain ⟨U,hU⟩ := eventually_atTop.1 power_detection
  constructor
  · intro h A
    have hy := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/5)
    obtain ⟨V,hV⟩ := eventually_atTop.1 (hy.eventually (eventually_ge_atTop 2))
    obtain ⟨B,hB⟩ := exists_nat_gt (max A (max U V))
    obtain ⟨p,hp,hp',hq⟩ := h B
    have h₀ := hB.trans (show (B:ℝ) < p by exact_mod_cast hp)
    obtain ⟨ha,h₁⟩ := max_lt_iff.mp h₀
    obtain ⟨hu,hv⟩ := max_lt_iff.mp h₁
    have hy' : 2 ≤ (p:ℝ) ^ (3/5 : ℝ) := hV _ hv.le
    refine ⟨p,ha,(hU p hu.le).mpr ⟨p,?_,?_⟩⟩
    · exact (mem_fullWindow (by positivity)).mpr ⟨hp',le_rfl,by linarith⟩
    · exact (mem_fullWindow (by positivity)).mpr ⟨hq,by push_cast; linarith,by push_cast; linarith⟩
  · intro h B
    obtain ⟨X,hX,he⟩ := h (max B U)
    obtain ⟨hb,hu⟩ := max_lt_iff.mp hX
    obtain ⟨p,hp,hq⟩ := (hU X hu.le).mp he
    have hx : 0 < X := lt_of_le_of_lt (Nat.cast_nonneg B) hb
    have hw := (mem_fullWindow (by positivity : 0 ≤ X + X ^ (3/5 : ℝ)) (p := p)).mp hp
    exact ⟨p,by exact_mod_cast hb.trans_le hw.2.1,hw.1,
      ((mem_fullWindow (by positivity : 0 ≤ X + X ^ (3/5 : ℝ))).mp hq).1⟩

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.unit_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unit_threshold

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.power_error_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms power_error_tendsto

/-- info: 'RiemannResearch.Analysis.TwinMellinWindow.unbounded_iff_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unbounded_iff_power

end RiemannResearch.Analysis.TwinMellinWindow

end
