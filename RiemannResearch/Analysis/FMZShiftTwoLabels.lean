import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed shift-two sums on zero occurrences

Source: user-supplied FMZ research agenda, §1, and FMZ Multi-Prime Limits,
§§25–26 (the normalization). See FMZShiftTwoLabels.md for the separate
analytic estimates. No injectivity of the ordinate map is assumed.
-/

noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.FMZShiftTwo
open ActualZeroOrdinate

/-- The discrete phase step, including all integer multiples of 2π. -/
def wave (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

def ratio (φ : ℕ → ℝ) (n : ℕ) := wave (φ (n+1) - φ n)

theorem ratio_mul (φ : ℕ → ℝ) (n : ℕ) :
    ratio φ n * wave (φ n) = wave (φ (n+1)) := by
  unfold ratio wave
  rw [← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring

/-- At a resonance the flux is zero and the original coefficient stays in
the next amplitude. No division by a small step is needed at exact aliases. -/
def flux (φ : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) := a n / (ratio φ n - 1)

def nextAmp (φ : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) :=
  flux φ a n - flux φ a (n+1) + if ratio φ n = 1 then a n else 0

theorem flux_step (φ : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) :
    a n * wave (φ n) =
      (flux φ a (n+1) * wave (φ (n+1)) - flux φ a n * wave (φ n)) +
        nextAmp φ a n * wave (φ (n+1)) := by
  rw [← ratio_mul, nextAmp]
  by_cases e : ratio φ n = 1
  · rw [if_pos e, e]
    ring
  · rw [if_neg e]
    have h : flux φ a n * (ratio φ n - 1) = a n :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr e)
    calc
      _ = (flux φ a n * (ratio φ n - 1)) * wave (φ n) := by rw [h]
      _ = _ := by ring

/-- An exact signed summation by parts, before taking norms. -/
theorem cancel_step (φ : ℕ → ℝ) (a : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ range N, a n * wave (φ n)) =
    (flux φ a N * wave (φ N) - flux φ a 0 * wave (φ 0)) +
      ∑ n ∈ range N, nextAmp φ a n * wave (φ (n+1)) := by
  calc
    _ = ∑ n ∈ range N, ((flux φ a (n+1) * wave (φ (n+1)) -
        flux φ a n * wave (φ n)) + nextAmp φ a n * wave (φ (n+1))) :=
      sum_congr rfl fun n _ => flux_step φ a n
    _ = _ := by
      rw [sum_add_distrib, sum_range_sub (fun n => flux φ a n * wave (φ n))]

/-- The iterated variation bound keeps both endpoints on every pass. -/
def cost (N : ℕ) : ℕ → (ℕ → ℝ) → (ℕ → ℂ) → ℝ
  | 0, _, a => ∑ n ∈ range N, ‖a n‖
  | k+1, φ, a => (‖flux φ a N‖ + ‖flux φ a 0‖) +
    cost N k (fun n => φ (n+1)) (nextAmp φ a)

theorem norm_wave (x : ℝ) : ‖wave x‖ = 1 := by
  simp [wave, Complex.norm_exp]

theorem cancel_bound (N k : ℕ) (φ : ℕ → ℝ) (a : ℕ → ℂ) :
    ‖∑ n ∈ range N, a n * wave (φ n)‖ ≤ cost N k φ a := by
  induction k generalizing φ a with
  | zero =>
    simpa only [cost, norm_mul, norm_wave, mul_one] using
      (norm_sum_le (range N) (fun n => a n * wave (φ n)))
  | succ k ih =>
    rw [cancel_step, cost]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih (fun n => φ (n+1)) (nextAmp φ a)))
    simpa only [norm_mul, norm_wave, mul_one] using
      norm_sub_le (flux φ a N * wave (φ N)) (flux φ a 0 * wave (φ 0))

/-- Every prime detector here uses sinc x = sin x / x. -/
def sinc (x : ℝ) := if x = 0 then 1 else Real.sin x / x
def height (X : ℕ) : ℝ := 2 * (X : ℝ) + 3
def lam (X n : ℕ) := Real.log n + (1 - (n : ℝ) / height X) / height X
def amplitude (X n : ℕ) (t : ℝ) : ℝ :=
  2 / Real.sqrt n * sinc (t / (2 * height X)) ^ 2
def detector (X n : ℕ) (t : ℝ) := amplitude X n t * Real.cos (t * lam X n)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def off (f : ι → ι → ℝ) := ∑ i, ∑ j ∈ univ.erase i, f i j

theorem off_diag (a b : ι → ℝ) :
    off (fun i j => a i * b j) + ∑ i, a i * b i = (∑ i, a i) * ∑ i, b i := by
  unfold off
  rw [← sum_add_distrib, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_erase_add _ _ (mem_univ i)

/-- The equality test is on labels. Distinct labels at equal ordinates remain. -/
def distinct (X : ℕ) (y : ι → ℝ) : ℝ :=
  (∑ n ∈ range X, off fun i j =>
    detector X (X+1+n) (y i) * detector X (X+1+n+2) (y j)) / (X : ℝ)

open scoped Classical in
def actual (X : ℕ) := distinct X (copyOrdinate (height X ^ 2))

def phase (X : ℕ) (s t : ℝ) (n : ℕ) :=
  s * lam X (X+1+n) + t * lam X (X+1+n+2)

def weight (X : ℕ) (s t : ℝ) (n : ℕ) :=
  amplitude X (X+1+n) s * amplitude X (X+1+n+2) t / 2

def branch (X : ℕ) (s t u : ℝ) :=
  ∑ n ∈ range X, weight X s t n * Real.cos (phase X s u n)

theorem two_phases (X : ℕ) (s t : ℝ) :
    (∑ n ∈ range X, detector X (X+1+n) s * detector X (X+1+n+2) t) =
    branch X s t (-t) + branch X s t t := by
  unfold branch
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  unfold detector weight phase
  rw [Real.cos_add, Real.cos_add, neg_mul, Real.cos_neg, Real.sin_neg]
  ring

theorem distinct_phases (X : ℕ) (y : ι → ℝ) :
    distinct X y = off (fun i j =>
      branch X (y i) (y j) (-y j) + branch X (y i) (y j) (y j)) / (X : ℝ) := by
  unfold distinct off
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => two_phases X (y i) (y j)

theorem branch_bound (X k : ℕ) (s t u : ℝ) :
    |branch X s t u| ≤ cost X k (phase X s u) (fun n => (weight X s t n : ℂ)) := by
  let z := ∑ n ∈ range X, (weight X s t n : ℂ) * wave (phase X s u n)
  have hz : z.re = branch X s t u := by
    simp [z, branch, Complex.re_sum, wave, Complex.mul_re, Complex.mul_im,
      Complex.exp_re]
  rw [← hz]
  exact (Complex.abs_re_le_norm z).trans (cancel_bound X k _ _)

/-- A signed comparison budget on an arbitrary set of distinct labels.
Choosing keep i j by ordinate separation still retains i ≠ j with y i = y j. -/
theorem trim_bound (X k : ℕ) (y : ι → ℝ) (keep : ι → ι → Prop)
    [DecidableRel keep] :
    let F := fun i j => branch X (y i) (y j) (-y j) + branch X (y i) (y j) (y j)
    let A := fun i j => fun n => (weight X (y i) (y j) n : ℂ)
    let B := fun i j => cost X k (phase X (y i) (-y j)) (A i j) +
                         cost X k (phase X (y i) (y j)) (A i j)
    |distinct X y - off (fun i j => if keep i j then F i j else 0) / (X : ℝ)| ≤
      off (fun i j => if keep i j then 0 else B i j) / (X : ℝ) := by
  intro F A B
  rw [distinct_phases, ← sub_div, abs_div,
    show |(X : ℝ)| = (X : ℝ) from abs_of_nonneg (Nat.cast_nonneg X)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  unfold off
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  change |F i j - (if keep i j then F i j else 0)| ≤ (if keep i j then 0 else B i j)
  by_cases h : keep i j
  · rw [if_pos h, if_pos h, sub_self, abs_zero]
  · rw [if_neg h, if_neg h, sub_zero]
    exact (abs_add_le _ _).trans (add_le_add
      (branch_bound X k (y i) (y j) (-y j)) (branch_bound X k (y i) (y j) (y j)))

/-- Signed phase kept after removing the parity mode. The cutoff selects
labels by distance but excludes only the same index. -/
def closePhase (y w v : ι → ℝ) (n : ℕ) (R : ℝ) (i j : ι) : ℝ :=
  if |y i - y j| ≤ R then
    w i * v j / 2 * Real.cos (y i * Real.log n - y j * Real.log ((n : ℝ)+2))
  else 0

def lostPhase (y w v : ι → ℝ) (n : ℕ) (R : ℝ) (i j : ι) : ℝ :=
  w i * v j / 2 * (Real.cos (y i * Real.log n + y j * Real.log ((n : ℝ)+2)) +
    if |y i - y j| ≤ R then 0
    else Real.cos (y i * Real.log n - y j * Real.log ((n : ℝ)+2)))

def pairRow (y w : ι → ℝ) (x : ℝ) (i : ι) := w i * Real.cos (y i * Real.log x)

theorem split_phase (y w v : ι → ℝ) (n : ℕ) (R : ℝ) :
    off (fun i j => pairRow y w n i * pairRow y v ((n : ℝ)+2) j) =
    off (closePhase y w v n R) + off (lostPhase y w v n R) := by
  unfold off
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold closePhase lostPhase pairRow
  by_cases e : |y i - y j| ≤ R
  · rw [if_pos e, if_pos e, Real.cos_add, Real.cos_sub]
    ring
  · rw [if_neg e, if_neg e, Real.cos_add, Real.cos_sub]
    ring

/-- Full signed parity correction. The input discrepancies e,f are defined
by differences of zero sums, with no arithmetic positivity hypothesis. -/
def correction (σ p q e f : ℝ) := σ*(p+q) + e*(q+σ) + f*(p+σ) + e*f

theorem parity_row (a b : ι → ℝ) (y w v : ι → ℝ) (n : ℕ) (R σ : ℝ)
    (hs : σ ^ 2 = 1) :
    let p := pairRow y w n
    let q := pairRow y v ((n : ℝ)+2)
    let P := ∑ i, p i
    let Q := ∑ i, q i
    off (fun i j => a i * b j) =
      1 + off (closePhase y w v n R) + off (lostPhase y w v n R) +
      (∑ i, p i * q i) - (∑ i, a i * b i) +
      correction σ P Q ((∑ i, a i) - P - σ) ((∑ i, b i) - Q - σ) := by
  intro p q P Q
  have hp : off (closePhase y w v n R) + off (lostPhase y w v n R) +
      (∑ i, p i * q i) = P * Q := by
    rw [← split_phase]
    exact off_diag p q
  unfold correction
  linarith only [off_diag a b, hp, hs]

/-- Cofinal fixed positive margin, avoiding real-valued limsup conventions
on unbounded sequences. -/
def Beats (f : ℕ → ℝ) (c : ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ X in atTop, c + δ < f X

private theorem move_margin {f g : ℕ → ℝ} {a b : ℝ}
    (h : Tendsto (fun X => f X - g X) atTop (𝓝 (a - b)))
    (hg : Beats g b) : Beats f a := by
  obtain ⟨δ, hδ, hg⟩ := hg
  have he := (tendsto_order.1 h).1 (a - b - δ/2) (by linarith)
  refine ⟨δ/2, by linarith, ?_⟩
  apply (hg.and_eventually he).mono
  intro X hX
  change b + δ < g X ∧ a - b - δ/2 < f X - g X at hX
  linarith [hX.1, hX.2]

/-- Analytic input remains explicit. In the parity reduction J denotes
Si(2π)/(2π) and the short sum contains only distinct near labels. -/
theorem near_margin_iff (near : ℕ → ℝ) (C J : ℝ)
    (h : Tendsto (fun X => actual X - near X) atTop (𝓝 (1 + C - J))) :
    Beats actual (C - 1) ↔ Beats near (J - 2) := by
  constructor
  · apply move_margin
    rw [show J - 2 - (C - 1) = -(1 + C - J) by ring]
    simpa only [neg_sub, Pi.neg_apply] using h.neg
  · apply move_margin
    rwa [show C - 1 - (J - 2) = 1 + C - J by ring]

/-- Calibrating a signed kernel against two moments. Here f, v and d
are the seed, auxiliary packet and translated difference, respectively.
The equality for the third coordinate keeps the signed residual intact. -/
theorem calibrate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (mass bg residual : E →ₗ[ℝ] ℝ) (f v d : E) (hv : mass v ≠ 0)
    (hd : mass d = 0) (hb : bg d ≠ 0) :
    let a := (1 - mass f) / mass v
    let b := (1 - bg f - a * bg v) / bg d
    let k := f + a • v + b • d
    mass k = 1 ∧ bg k = 1 ∧
      residual k = residual f + a * residual v + b * residual d := by
  intro a b k
  have ha : a * mass v = 1 - mass f := div_mul_cancel₀ _ hv
  have he : b * bg d = 1 - bg f - a * bg v := div_mul_cancel₀ _ hb
  change mass (f + a • v + b • d) = 1 ∧ bg (f + a • v + b • d) = 1 ∧
    residual (f + a • v + b • d) = residual f + a * residual v + b * residual d
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_add, map_smul, smul_eq_mul, hd, mul_zero, add_zero]
    linarith only [ha]
  · simp only [map_add, map_smul, smul_eq_mul]
    linarith only [he]
  · simp only [map_add, map_smul, smul_eq_mul]

/-- Fourier averaging can use non-even signed kernels. Only frequencies
with both cosine and sine coefficient zero may be dropped. -/
def filteredPhase (c s : ℝ → ℝ) (x t : ℝ) :=
  c t * Real.cos x - s t * Real.sin x

omit [DecidableEq ι] in
theorem average_phase (w u : ι → ℝ) (x t : ℝ) :
    (∑ i, w i * Real.cos (x + t * u i)) =
      filteredPhase (fun z => ∑ i, w i * Real.cos (z * u i))
        (fun z => ∑ i, w i * Real.sin (z * u i)) x t := by
  unfold filteredPhase
  rw [sum_mul, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.cos_add]
  ring

/-- The bandwidth cuts the difference of ordinates, never the equality
relation on labels. The matching-index term was removed by off. -/
theorem filter_support (c s : ℝ → ℝ) (R : ℝ)
    (h : ∀ t, R < |t| → c t = 0 ∧ s t = 0)
    (y : ι → ℝ) (z w : ι → ι → ℝ) :
    off (fun i j => w i j * filteredPhase c s (z i j) (y i - y j)) =
    off (fun i j => if |y i - y j| ≤ R then
      w i j * filteredPhase c s (z i j) (y i - y j) else 0) := by
  unfold off
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : |y i - y j| ≤ R
  · simp only [if_pos e]
  · obtain ⟨hc, hs⟩ := h _ (lt_of_not_ge e)
    simp [e, filteredPhase, hc, hs]

/-- Specialization to the continuously averaged detector. Its coefficient
on the prime pair term is one half. The comparison remains an input. -/
theorem shrinking_margin_iff (Q : ℕ → ℝ) (C J : ℝ)
    (h : Tendsto (fun X => actual X - 2 * Q X) atTop (𝓝 (1 + C - 2 * J))) :
    Beats actual (C - 1) ↔ Beats Q (J - 1) := by
  rw [near_margin_iff (fun X => 2 * Q X) C (2 * J) h]
  constructor
  · rintro ⟨δ, hδ, hQ⟩
    refine ⟨δ/2, by linarith, hQ.mono ?_⟩
    intro X hX
    change 2 * J - 2 + δ < 2 * Q X at hX
    linarith
  · rintro ⟨δ, hδ, hQ⟩
    refine ⟨2*δ, by linarith, hQ.mono ?_⟩
    intro X hX
    change 2 * J - 2 + 2 * δ < 2 * Q X
    linarith

end RiemannResearch.Analysis.FMZShiftTwo
