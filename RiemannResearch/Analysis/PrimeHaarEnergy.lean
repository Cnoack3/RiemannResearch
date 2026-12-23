import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximum energy of a dyadic prefix

For a cut at fraction x of the padded row, the constant mode costs x².
With squared smoothing amplitudes proportional to the number of blocks,
the normalized wavelet costs are successive squared distances to the
nearest integer under doubling. See PrimeHaarPrefix.level_prefix and
Xiao, Wang and Gehrke, arXiv:0909.5530, Appendix B for interval cancellation.
Here we optimize the resulting scalar recurrence including the constant.
-/

noncomputable section
namespace RiemannResearch.Analysis.PrimeHaarEnergy

def grid (n : ℕ) (t : ℝ) : Prop := ∃ k : ℤ, (2 : ℝ)^n * t = k

def step (t : ℝ) : ℝ := min (2 * t) (1 - 2 * t)

def wave : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, t => t^2 + wave n (step t)

def cost (n : ℕ) (x : ℝ) : ℝ := x^2 + wave n (min x (1 - x))

def loss : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, t => max 0 (1 - 4 * t) + loss n (step t)

/-- Repeated upper inverse branch, starting at the terminal zero. -/
def apex : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 - apex n) / 2

/-- An odd multiple of the half-period lies at the unique midpoint modulo the
full dyadic period.  This is the arithmetic classifier used before the three
separate coarse-segment Haar energy cases. -/
theorem midpoint_mod
    (p h ell m : ℕ) (hh : h < p) (ho : Odd ell)
    (hm : m = ell * 2 ^ (p - h - 1)) :
    m % 2 ^ (p - h) = 2 ^ (p - h - 1) := by
  obtain ⟨q, hq⟩ := ho
  subst m
  have he : p - h = (p - h - 1) + 1 := by omega
  rw [he, pow_succ]
  let A : ℕ := 2 ^ (p - h - 1)
  change (ell * A) % (A * 2) = A
  rw [hq]
  have hsplit : (2 * q + 1) * A = q * (A * 2) + A := by ring
  rw [hsplit, Nat.add_mod, Nat.mul_mod]
  have hA : A < A * 2 := by
    have : 0 < A := by positivity
    omega
  simp [Nat.mod_eq_of_lt hA]

/-- Above the unique midpoint level, the coarse point is a block boundary. -/
theorem upper_boundary_dvd
    (p h j ell m : ℕ) (hh : h < p) (hj : h < j) (jp : j < p)
    (hm : m = ell * 2 ^ (p - h - 1)) :
    2 ^ (p - j) ∣ m := by
  subst m
  refine ⟨ell * 2 ^ (j - h - 1), ?_⟩
  have he : p - h - 1 = (p - j) + (j - h - 1) := by omega
  rw [he, pow_add]
  ring

/-- Below the unique midpoint level, every half-block breakpoint stays at
least one residual dyadic unit from the coarse point. -/
theorem lower_halfBlock_distance
    (p h j ell m : ℕ) (k : ℤ) (hh : h < p) (hj : j < h)
    (ho : Odd ell) (hm : m = ell * 2 ^ (p - h - 1)) :
    (2 : ℤ) ^ (p - h - 1) ≤
      |(m : ℤ) - k * (2 : ℤ) ^ (p - j - 1)| := by
  subst m
  have ha : 0 < h - j := by omega
  have he : p - j - 1 = (p - h - 1) + (h - j) := by omega
  have hfactor :
      ((ell * 2 ^ (p - h - 1) : ℕ) : ℤ) -
          k * (2 : ℤ) ^ (p - j - 1) =
        (2 : ℤ) ^ (p - h - 1) *
          ((ell : ℤ) - k * (2 : ℤ) ^ (h - j)) := by
    push_cast
    rw [he, pow_add]
    ring
  rw [hfactor, abs_mul, abs_of_nonneg (by positivity)]
  have hinner_ne :
      (ell : ℤ) - k * (2 : ℤ) ^ (h - j) ≠ 0 := by
    intro hz
    have heq : (ell : ℤ) = k * (2 : ℤ) ^ (h - j) := by linarith
    obtain ⟨q, hq⟩ := ho
    rw [hq] at heq
    have haeq : h - j = (h - j - 1) + 1 := by omega
    rw [haeq, pow_succ] at heq
    push_cast at heq
    ring_nf at heq
    omega
  have habs_pos :
      0 < |(ell : ℤ) - k * (2 : ℤ) ^ (h - j)| :=
    abs_pos.mpr hinner_ne
  have habs :
      1 ≤ |(ell : ℤ) - k * (2 : ℤ) ^ (h - j)| := by omega
  have hpow : 0 < (2 : ℤ) ^ (p - h - 1) := by positivity
  nlinarith

private theorem reflectGrid {n : ℕ} {t : ℝ} (ht : grid n t) : grid n (1 - t) := by
  obtain ⟨k,hk⟩ := ht
  refine ⟨(2 : ℤ)^n - k, ?_⟩
  push_cast
  rw [mul_sub, mul_one, hk]

private theorem halfGrid {n : ℕ} {t : ℝ} (ht : grid n t) : grid (n + 1) (t / 2) := by
  obtain ⟨k,hk⟩ := ht
  exact ⟨k, by rw [pow_succ]; linarith only [hk]⟩

private theorem stepGrid {n : ℕ} {t : ℝ} (ht : grid (n + 1) t) : grid n (step t) := by
  obtain ⟨k,hk⟩ := ht
  rw [pow_succ] at hk
  have h : grid n (2 * t) := ⟨k, by linarith only [hk]⟩
  unfold step
  rcases le_total (2 * t) (1 - 2 * t) with he | he
  · rwa [min_eq_left he]
  · rw [min_eq_right he]
    exact reflectGrid h

private theorem stepRange {t : ℝ} (h : 0 ≤ t) (u : t ≤ 1 / 2) :
    0 ≤ step t ∧ step t ≤ 1 / 2 := by
  unfold step
  constructor
  · exact le_min (by linarith) (by linarith)
  · rcases le_total t (1 / 4) with e | e
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)

private theorem gridZero {t : ℝ} (h : 0 ≤ t) (u : t ≤ 1 / 2) (g : grid 0 t) : t = 0 := by
  obtain ⟨k,hk⟩ := g
  rw [pow_zero, one_mul] at hk
  have hl : (0 : ℝ) ≤ k := by linarith
  have hr : (k : ℝ) < 1 := by linarith
  have h0 : 0 ≤ k := by exact_mod_cast hl
  have h1 : k < 1 := by exact_mod_cast hr
  rw [show k = 0 by omega, Int.cast_zero] at hk
  exact hk

private theorem balance (t : ℝ) :
    9 * t^2 + max 0 (1 - 4 * t) + (4 * step t - 3 * (step t)^2) = 1 + (4 * t - 3 * t^2) := by
  unfold step
  rcases le_total (2 * t) (1 - 2 * t) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith : 0 ≤ 1 - 4 * t)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith : 1 - 4 * t ≤ 0)]
    ring

/-- Telescoping identity with the full nonnegative correction. -/
theorem wave_identity (n : ℕ) (t : ℝ) (h : 0 ≤ t) (u : t ≤ 1 / 2) (g : grid n t) :
    9 * wave n t + loss n t = n + (4 * t - 3 * t^2) := by
  induction n generalizing t with
  | zero => simp [gridZero h u g, wave, loss]
  | succ n ih =>
    obtain ⟨hl,hr⟩ := stepRange h u
    rw [wave, loss, Nat.cast_succ]
    linarith only [balance t, ih (step t) hl hr (stepGrid g)]

theorem apex_spec (n : ℕ) :
    0 ≤ apex n ∧ apex n ≤ 1 / 2 ∧ grid n (apex n) ∧ loss n (apex n) = 0 := by
  induction n with
  | zero =>
    norm_num [apex, loss, grid]
    exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨hl,hr,hg,he⟩ := ih
    rw [apex]
    refine ⟨by linarith, by linarith, halfGrid (reflectGrid hg), ?_⟩
    have hs : step ((1 - apex n) / 2) = apex n := by
      unfold step
      rw [min_eq_right (by linarith : 1 - 2 * ((1 - apex n) / 2) ≤ 2 * ((1 - apex n) / 2))]
      ring
    rw [loss, hs, he, max_eq_left (by linarith : 1 - 4 * ((1 - apex n) / 2) ≤ 0), add_zero]

/-- The correction pays for departure from the upper inverse orbit. -/
theorem loss_distance (n : ℕ) (t : ℝ) (h : 0 ≤ t) (u : t ≤ 1 / 2) (g : grid n t) :
    2 * |apex n - t| ≤ loss n t := by
  induction n generalizing t with
  | zero => simp [gridZero h u g, apex, loss]
  | succ n ih =>
    obtain ⟨hl,hr⟩ := stepRange h u
    have hi := ih (step t) hl hr (stepGrid g)
    have hp := le_abs_self (apex n - step t)
    have hn := neg_le_abs (apex n - step t)
    have he : 2 * t + step t + max 0 (1 - 4 * t) = 1 := by
      unfold step
      rcases le_total (2 * t) (1 - 2 * t) with e | e
      · rw [min_eq_left e, max_eq_right (by linarith : 0 ≤ 1 - 4 * t)]
        ring
      · rw [min_eq_right e, max_eq_left (by linarith : 1 - 4 * t ≤ 0)]
        ring
    have htwo (v : ℝ) : 2 * |v| = |2 * v| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [apex, loss, htwo, abs_le]
    constructor <;> linarith only [hi,hp,hn,he,le_max_left (0 : ℝ) (1 - 4 * t)]

private theorem outer (t : ℝ) (h : 0 ≤ t) (u : t ≤ 1 / 2) :
    (1 - t)^2 + t^2 + (step t)^2 ≤
      1 - step (step t) / 2 + 3 * (step (step t))^2 / 8 := by
  have a : step t ≤ 2 * t := min_le_left _ _
  have b : step (step t) ≤ 2 * step t := min_le_left _ _
  have c : step (step t) ≤ 1 - 2 * step t := min_le_right _ _
  have d := (stepRange h u).2
  have e := mul_nonneg (show 0 ≤ 2 * t - step t by linarith)
    (show 0 ≤ 1 - t - step t / 2 by linarith)
  have f := mul_nonneg (show 0 ≤ step t - step (step t) / 2 by linarith)
    (show 0 ≤ 1 - 3 / 2 * (step t + step (step t) / 2) by linarith)
  linarith only [e,f]

def peak (n : ℕ) : ℝ := ((n : ℝ) + 9 - apex n / 2 + 3 * (apex n)^2 / 8) / 9

/-- Uniform over every dyadic cut, including the two endpoints. -/
theorem cost_le_peak (n : ℕ) (x : ℝ) (h : 0 ≤ x) (u : x ≤ 1) (g : grid (n + 2) x) :
    cost (n + 2) x ≤ peak n := by
  let t := min x (1 - x)
  have ht : 0 ≤ t := le_min h (by linarith)
  have a : t ≤ x := min_le_left _ _
  have b : t ≤ 1 - x := min_le_right _ _
  have ut : t ≤ 1 / 2 := by linarith
  have gt : grid (n + 2) t := by
    unfold t
    rcases le_total x (1 - x) with e | e
    · rwa [min_eq_left e]
    · rw [min_eq_right e]
      exact reflectGrid g
  let z := step (step t)
  have gz : grid n z := stepGrid (stepGrid gt)
  obtain ⟨hl,hr⟩ := stepRange ht ut
  obtain ⟨hz,uz⟩ := stepRange hl hr
  obtain ⟨ha,ua,_,_⟩ := apex_spec n
  have hd := loss_distance n z hz uz gz
  have hi := wave_identity n z hz uz gz
  have hc : 0 ≤ 1 / 2 - 3 / 8 * (apex n + z) := by unfold z; linarith
  have hf := mul_le_mul_of_nonneg_right (le_abs_self (apex n - z)) hc
  have hj := mul_le_mul_of_nonneg_left
    (show 1 / 2 - 3 / 8 * (apex n + z) ≤ 2 by unfold z; linarith) (abs_nonneg (apex n - z))
  have ho : x^2 + t^2 + (step t)^2 ≤ 1 - z / 2 + 3 * z^2 / 8 := by
    have hx := mul_nonneg (show 0 ≤ 1 - t - x by linarith) (show 0 ≤ 1 - t + x by linarith)
    unfold z
    linarith only [hx, outer t ht ut]
  change x^2 + wave (n + 2) t ≤ peak n
  rw [wave, wave]
  change x^2 + (t^2 + ((step t)^2 + wave n z)) ≤ peak n
  unfold peak
  linarith only [ho, hi, hd, hf, hj]

/-- The maximizing cut is computed explicitly, including the constant mode. -/
theorem peak_attained (n : ℕ) :
    let x := 1 - apex n / 4
    0 ≤ x ∧ x ≤ 1 ∧ grid (n + 2) x ∧ cost (n + 2) x = peak n := by
  obtain ⟨hl,hr,hg,he⟩ := apex_spec n
  dsimp only
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [show apex n / 4 = apex n / 2 / 2 by ring]
    exact reflectGrid (halfGrid (halfGrid hg))
  · have hm : min (1 - apex n / 4) (1 - (1 - apex n / 4)) = apex n / 4 := by
      rw [min_eq_right (by linarith : 1 - (1 - apex n / 4) ≤ 1 - apex n / 4)]
      ring
    have hs : ∀ v : ℝ, v ≤ 1 / 4 → step v = 2 * v := by
      intro v hv
      exact min_eq_left (by linarith)
    have hi := wave_identity n (apex n) hl hr hg
    rw [cost, hm, wave, hs _ (by linarith), show 2 * (apex n / 4) = apex n / 2 by ring,
      wave, hs _ (by linarith), show 2 * (apex n / 2) = apex n by ring]
    unfold peak
    linarith only [hi,he]

/--
info: 'RiemannResearch.Analysis.PrimeHaarEnergy.cost_le_peak' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cost_le_peak

/--
info: 'RiemannResearch.Analysis.PrimeHaarEnergy.peak_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms peak_attained

end RiemannResearch.Analysis.PrimeHaarEnergy
