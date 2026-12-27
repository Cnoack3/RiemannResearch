import RiemannResearch.Analysis.TwinOccurrenceLimit
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The actual logarithmic taper and its support -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RiemannResearch.Analysis.TwinLogFilter
open CalibratedTwins

def taper (X x : ℝ) : ℝ :=
  Real.smoothTransition (x - ⌊X⌋₊) *
    Real.smoothTransition ((⌊3*X/2+2⌋₊ : ℝ) + 1 - x)

theorem taper_range (X x : ℝ) : taper X x ∈ Icc (0:ℝ) 1 := by
  unfold taper
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

theorem taper_one {X x : ℝ} (hl : (⌊X⌋₊ : ℝ) + 1 ≤ x)
    (hr : x ≤ (⌊3 * X / 2 + 2⌋₊ : ℝ)) : taper X x = 1 := by
  unfold taper
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x - ⌊X⌋₊),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem taper_support {X x : ℝ} (hx : 16 ≤ X) (h : taper X x ≠ 0) :
    X - 1 < x ∧ x < 3*X/2+3 := by
  have hl := Nat.lt_floor_add_one X
  have hr := Nat.floor_le (by linarith : 0 ≤ 3*X/2+2)
  constructor
  · by_contra! hh
    exact h (by rw [taper, Real.smoothTransition.zero_of_nonpos
      (by linarith : x - (⌊X⌋₊ : ℝ) ≤ 0), zero_mul])
  · by_contra! hh
    exact h (by rw [taper, Real.smoothTransition.zero_of_nonpos
      (by linarith : (⌊3 * X / 2 + 2⌋₊ : ℝ) + 1 - x ≤ 0), mul_zero])

theorem taper_integer (X : ℝ) (n : ℕ) :
    taper X n = if n ∈ labels X then 1 else 0 := by
  rw [labels]
  split
  · rename_i h
    obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp h
    exact taper_one (by exact_mod_cast Nat.succ_le_of_lt hl) (by exact_mod_cast hr)
  · rename_i h
    rw [Finset.mem_Ioc] at h
    rcases le_or_gt n ⌊X⌋₊ with hl|hl
    · have hu : (n:ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast hl
      rw [taper, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu), zero_mul]
    · have hu : ⌊3*X/2+2⌋₊ + 1 ≤ n := Nat.succ_le_of_lt (lt_of_not_ge (fun he => h ⟨hl,he⟩))
      have hh : (⌊3 * X / 2 + 2⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast hu
      rw [taper, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hh), mul_zero]

def logTaper (X t : ℝ) : ℂ := ↑(taper X (Real.exp t) * Real.exp (t/2) / t)

theorem logTaper_support {X t : ℝ} (hx : 16 ≤ X) (ht : logTaper X t ≠ 0) :
    Real.log (X-1) < t ∧ t < Real.log (3*X/2+3) := by
  obtain ⟨hl,hr⟩ := taper_support (x := Real.exp t) hx
    (fun h => ht (by simp [logTaper,h]))
  exact ⟨(Real.log_lt_iff_lt_exp (by linarith)).mpr hl,
    (Real.lt_log_iff_exp_lt (by linarith)).mpr hr⟩

theorem logTaper_diff {X : ℝ} {n : ℕ} (hx : 16 ≤ X) : ContDiff ℝ n (logTaper X) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (Real.log_pos (by linarith : 1 < X-1))] with t ht
    by_contra h
    exact (logTaper_support hx h).1.not_ge ht.le
  · have hw : ContDiff ℝ n (fun u => taper X (Real.exp u)) :=
      (Real.smoothTransition.contDiff.comp (Real.contDiff_exp.sub contDiff_const)).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub Real.contDiff_exp))
    have he : ContDiff ℝ n (fun u : ℝ => Real.exp (u/2)) := by fun_prop
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp t
      ((hw.mul he).contDiffAt.div contDiffAt_id ht)

theorem logTaper_admissible : AdmissibleFamily logTaper := by
  filter_upwards [eventually_ge_atTop (16:ℝ)] with X hx
  refine ⟨logTaper_diff (n := 2) hx, ?_, ?_⟩
  · refine HasCompactSupport.intro
      (isCompact_Icc (a := Real.log (X-1)) (b := Real.log (3*X/2+3))) ?_
    intro t ht
    by_contra hh
    exact ht (Ioo_subset_Icc_self (logTaper_support hx hh))
  · have hd : Real.log (3*X/2+3) < Real.log 2 + Real.log (X-1) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_lt_log (by linarith) (by linarith)
    intro x y hx' hy'
    obtain ⟨hx₁,hx₂⟩ := logTaper_support hx hx'
    obtain ⟨hy₁,hy₂⟩ := logTaper_support hx hy'
    rw [abs_lt]
    constructor <;> linarith

private theorem neg_sample {X : ℝ} (hx : 16 ≤ X) (v : ℝ) (n : ℕ) :
    modulated (logTaper X) v (-Real.log n) = 0 := by
  have hh : 0 ≤ Real.log n := by
    rcases n.eq_zero_or_pos with rfl|hp
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hp)
  have hz : logTaper X (-Real.log n) = 0 := by
    by_contra h
    linarith [(logTaper_support hx h).1, Real.log_pos (by linarith : 1 < X-1)]
  rw [modulated, hz, zero_mul]

private theorem prime_sample {X : ℝ} (hx : 16 ≤ X) (v : ℝ) (n : ℕ) :
    ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (modulated (logTaper X) v (Real.log n) + modulated (logTaper X) v (-Real.log n)) =
      if n ∈ labels X then (MellinPrimeResolvent.coeff n : ℂ) *
        Complex.exp (Complex.I * v * Real.log n) else 0 := by
  rw [neg_sample hx, add_zero, modulated]
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [labels]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq : Real.exp (Real.log n/2) = Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp]
    congr 1
    ring
  rw [logTaper, Real.exp_log hp, taper_integer, hq]
  split
  · rw [one_mul, ← mul_assoc, ← Complex.ofReal_mul, MellinPrimeResolvent.coeff]
    have hs := Real.sqrt_pos.mpr hp
    rw [show ArithmeticFunction.vonMangoldt n / Real.sqrt n * (Real.sqrt n / Real.log n) =
        ArithmeticFunction.vonMangoldt n / Real.log n by
          rw [← mul_div_assoc, div_mul_cancel₀ _ hs.ne']]
  · simp

/-- The Weil prime term at each modulation is exactly the finite
window polynomial, including all proper powers with their weights. -/
theorem prime_polynomial {X : ℝ} (hx : 16 ≤ X) (v : ℝ) :
    primeTerm (modulated (logTaper X) v) =
      ∑ n ∈ labels X, (MellinPrimeResolvent.coeff n : ℂ) *
        Complex.exp (Complex.I * v * Real.log n) := by
  unfold primeTerm
  simp_rw [prime_sample hx]
  rw [tsum_eq_sum (s := labels X) (fun n hn => if_neg hn)]
  exact Finset.sum_congr rfl (fun n hn => if_pos hn)

theorem taper_strict_iff (rh : RiemannHypothesis) (he : Comparison logTaper) :
    ((-c₀ : ℝ) : EReal) < upper (normOff logTaper) ↔ PositiveOrder :=
  strict_iff_order rh logTaper_admissible he

theorem taper_twins (rh : RiemannHypothesis) (he : Comparison logTaper)
    (hs : ((-c₀ : ℝ) : EReal) < upper (normOff logTaper)) : Twins :=
  twins_of_strict rh logTaper_admissible he hs

end RiemannResearch.Analysis.TwinLogFilter
