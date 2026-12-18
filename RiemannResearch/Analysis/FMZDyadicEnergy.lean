import RiemannResearch.Analysis.FMZDistinctLimit
import RiemannResearch.Analysis.FMZTwinDiagonal
import RiemannResearch.Analysis.FMZTwinFrequencies
import RiemannResearch.Analysis.PrimeWordTowerMoments
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Signed lower bounds over adaptive dyadic windows

FMZ · Haar · Primes, equal-heights. The square cutoff suffices for an
explicit tail estimate that is uniform in the number of blocks. The
positive counterpart remains an arithmetic problem.
-/
noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.FMZSampling
open PrimeWordSampling

def Q (j : ℕ) : ℝ := distinct (2^j) (((2^j:ℕ):ℝ)^2)
def B₂ (j : ℕ) : ℝ := twinCount (block (2^j))
def scale (j : ℕ) : ℝ := Real.log ((2^j:ℕ):ℝ)
def slow (j : ℕ) : ℝ := 1 + Real.log (Real.log (3*((2^j:ℕ):ℝ)))
def potential (j : ℕ) := slow j ^ 2 / scale j

private theorem step {L R R' a : ℝ} (ha : 0 < a) (hL : a ≤ L)
    (hR : 6 ≤ R) (hR' : 0 ≤ R') (h : R' ≤ R + a/L) :
    a/4 * (R/L)^2 ≤ R^2/L - R'^2/(L+a) := by
  have h0 := ha.trans_le hL
  have hb := (div_le_one h0).mpr hL
  have hc : R'^2 ≤ R^2 + (R^2/2)*(a/L) := by
    have hn : 2*R + a/L ≤ R^2/2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ a/L)
    nlinarith
  refine le_trans ?_ (sub_le_sub_left (div_le_div_of_nonneg_right hc
    (by positivity : 0 ≤ L+a)) (R^2/L))
  have hd : 0 ≤ a*(L-a) := by
    have : 0 ≤ L-a := sub_nonneg.mpr hL
    positivity
  field_simp
  linarith only [hd]

private theorem blocks_grow : Tendsto (fun j : ℕ => (2:ℕ)^j) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)

theorem potential_vanishes : Tendsto potential atTop (𝓝 0) :=
  potential_zero.comp (tendsto_natCast_atTop_atTop.comp blocks_grow)

theorem decay_step :
    ∀ᶠ j in atTop, Real.log 2 / 4 * (slow j / scale j)^2 ≤
      potential j - potential (j+1) := by
  have hs := Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp blocks_grow)
  filter_upwards [hs.eventually (eventually_ge_atTop (Real.log 2)),
    (Real.tendsto_log_atTop.comp hs).eventually (eventually_ge_atTop (5:ℝ))]
    with j hj hj'
  let x : ℝ := ((2^j:ℕ):ℝ)
  have hx : 0 < x := by unfold x; positivity
  have h2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hl : Real.log 2 ≤ Real.log x := hj
  have hv : Real.log x ≤ Real.log (3*x) := Real.log_le_log hx (by linarith)
  have h0 := h2.trans_le hl
  have hu := h0.trans_le hv
  have he : ((2^(j+1):ℕ):ℝ) = x*2 := by unfold x; rw [pow_succ]; push_cast; rfl
  have hi : scale (j+1) = scale j + Real.log 2 := by
    rw [scale,he,Real.log_mul hx.ne' (by norm_num)]
    rfl
  have hr : 6 ≤ slow j := by
    change (5:ℝ) ≤ Real.log (Real.log x) at hj'
    change 6 ≤ 1 + Real.log (Real.log (3*x))
    linarith [Real.log_le_log h0 hv]
  have hsr : slow (j+1) = 1 + Real.log (Real.log (3*x) + Real.log 2) := by
    rw [slow, he, ← mul_assoc, Real.log_mul (by positivity) (by norm_num)]
  unfold potential
  rw [hi]
  apply step (L:=scale j) (R:=slow j) (R':=slow (j+1)) h2 hl hr
  · rw [hsr]
    have hu' := Real.log_le_log hu (le_add_of_nonneg_right h2.le)
    change 6 ≤ 1 + Real.log (Real.log (3*x)) at hr
    linarith
  · rw [hsr]
    change _ ≤ 1 + Real.log (Real.log (3*x)) + Real.log 2 / Real.log x
    have ha := Real.log_le_sub_one_of_pos (show 0 <
      (Real.log (3*x) + Real.log 2) / Real.log (3*x) by positivity)
    rw [Real.log_div (by positivity) hu.ne',add_div,div_self hu.ne'] at ha
    linarith [div_le_div_of_nonneg_left h2.le h0 hv]

/-- Telescoping gives a uniform estimate even if the window length grows
arbitrarily quickly with its starting index. -/
theorem energy (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ m : ℕ in atTop, ∀ n ≥ m,
      (∑ j ∈ Ico m n, (Q j - B₂ j)^2) ≤ A * (potential m - potential n) := by
  obtain ⟨C,hC,he⟩ := square_decay rh
  let a := Real.log 2 / 4
  have ha : 0 < a := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let A := C^2/a
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,hA,?_⟩
  have hh : ∀ᶠ j in atTop, (Q j - B₂ j)^2 ≤ A * (potential j - potential (j+1)) := by
    filter_upwards [decay_step,blocks_grow.eventually he] with j hj h
    change |Q j - B₂ j| ≤ C * (slow j / scale j) at h
    calc
      (Q j - B₂ j)^2 = |Q j - B₂ j|^2 := (sq_abs _).symm
      _ ≤ (C * (slow j / scale j))^2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = A * (a * (slow j / scale j)^2) := by
        rw [mul_pow,← mul_assoc,show A * a = C^2 from div_mul_cancel₀ _ ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hj hA.le
  obtain ⟨M,hM⟩ := eventually_atTop.mp hh
  filter_upwards [eventually_ge_atTop M] with m hm
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn]
    linarith only [ih, hM n (hm.trans hn)]

theorem adaptive_error (rh : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n ≥ m, ∀ w : ℕ → ℝ,
      (∑ j ∈ Ico m n, w j ^ 2) ≤ 1 →
      |(∑ j ∈ Ico m n, w j * Q j) - ∑ j ∈ Ico m n, w j * B₂ j| < ε := by
  obtain ⟨A,hA,he⟩ := energy rh
  have h := potential_vanishes.const_mul A
  rw [mul_zero] at h
  filter_upwards [he,h.eventually (gt_mem_nhds (pow_pos hε 2))] with m hm hsmall
  intro n hn w hw
  have hpn : 0 ≤ potential n := div_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)
  have hlow := mul_le_mul_of_nonneg_left (sub_le_self (potential m) hpn) hA.le
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Ico m n) w (fun j => Q j - B₂ j)
  have ht := hc.trans (mul_le_of_le_one_left (sum_nonneg fun i _ => sq_nonneg _) hw)
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  have hf := lt_of_le_of_lt (ht.trans ((hm n hn).trans hlow)) hsmall
  exact (sq_lt_sq.mp hf).trans_eq (abs_of_pos hε)

/-- A signed lower bound over the entire tail, for adaptive nonnegative
weights in the Euclidean unit ball. It assumes no prime-pair lower bound. -/
theorem adaptive_lower (rh : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n ≥ m, ∀ w : ℕ → ℝ,
      (∀ j ∈ Ico m n, 0 ≤ w j) → (∑ j ∈ Ico m n, w j ^ 2) ≤ 1 →
      -ε < ∑ j ∈ Ico m n, w j * Q j := by
  filter_upwards [adaptive_error rh hε] with m hm
  intro n hn w hw hw'
  have hpos : 0 ≤ ∑ j ∈ Ico m n, w j * B₂ j :=
    sum_nonneg fun j hj => mul_nonneg (hw j hj) (Nat.cast_nonneg _)
  exact lt_of_lt_of_le (abs_lt.mp (hm n hn w hw')).1 (sub_le_self _ hpos)

/-- The positive obstruction can be tested on windows, without requiring
the selection of a single successful dyadic block in the hypothesis. -/
theorem twins_iff_window (rh : RiemannHypothesis) :
    Twins ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ m ≥ N, ∃ n ≥ m, ∃ w : ℕ → ℝ,
      (∀ j ∈ Ico m n, 0 ≤ w j) ∧ (∑ j ∈ Ico m n, w j ^ 2) ≤ 1 ∧
      ε < ∑ j ∈ Ico m n, w j * Q j := by
  rw [twins_iff_distinct rh]
  constructor
  · intro h
    refine ⟨1/2,by norm_num,?_⟩
    intro N
    obtain ⟨j,hj,hQ⟩ := h N
    refine ⟨j,hj,j+1,by omega,fun _ => 1,fun _ _ => zero_le_one,?_,?_⟩
    · simp
    · simpa using (show 1/2 < Q j from hQ)
  rintro ⟨ε,hε,h⟩ N
  obtain ⟨M,hM⟩ := eventually_atTop.mp (adaptive_error rh hε)
  have hq := ((recovery rh).comp blocks_grow).norm
  rw [norm_zero] at hq
  obtain ⟨P,hP⟩ := eventually_atTop.mp (hq.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  obtain ⟨m,hm,n,hn,w,_,hw,hpos⟩ := h (max N (max M P))
  have he := hM m (by omega) n hn w hw
  have hu : 0 < ∑ j ∈ Ico m n, w j * B₂ j := by linarith [(abs_lt.mp he).2]
  by_contra! hsmall
  have hz : (∑ j ∈ Ico m n, w j * B₂ j) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hj' := (mem_Ico.mp hj).1
    have hb := hP j (by omega)
    change ‖Q j - B₂ j‖ < 1/2 at hb
    rw [Real.norm_eq_abs] at hb
    have hQ : Q j ≤ 1/2 := hsmall j (by omega)
    have hB : B₂ j < 1 := by linarith [(abs_lt.mp hb).1]
    have hn0 : twinCount (block (2^j)) < 1 := by unfold B₂ at hB; exact_mod_cast hB
    simp [B₂,show twinCount (block (2^j)) = 0 by omega]
  exact (ne_of_gt hu) hz

end RiemannResearch.Analysis.FMZSampling
