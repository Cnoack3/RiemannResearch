import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Exact logarithmic sampling for prime words

The RH explicit-formula application uses the coordinate A log (m/A) and
a smooth Fourier band away from zero. We isolate the sampling bound,
arithmetic separation and the precise remaining approximation premise.
No analytic estimate on zeta zeros is assumed globally.
-/

noncomputable section
open ArithmeticFunction
namespace RiemannResearch.Analysis.PrimeWordSampling

/-- The global log defect estimate needs no Taylor remainder or local cutoff. -/
theorem log_defect {x : ℝ} (hx : 0 < x) :
    |Real.log x - (x - 1)| ≤ |Real.log x| * |x - 1| := by
  have hu := Real.log_le_sub_one_of_pos hx
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at hl
  have hm := mul_le_mul_of_nonneg_left hl hx.le
  rw [mul_sub, mul_inv_cancel₀ hx.ne'] at hm
  rw [abs_of_nonpos (sub_nonpos.mpr hu), ← abs_mul]
  exact le_trans (by linarith : -(Real.log x - (x - 1)) ≤ Real.log x * (x - 1))
    (le_abs_self _)

theorem sine_distance (u : ℝ) (j : ℤ) :
    |Real.sin u| ≤ |u - j * Real.pi| := by
  have he : Real.sin u =
      Real.sin (u - j * Real.pi) * Real.cos (j * Real.pi) := by
    calc
      _ = Real.sin (u - j * Real.pi + j * Real.pi) := by rw [sub_add_cancel]
      _ = _ := by rw [Real.sin_add, Real.sin_int_mul_pi, mul_zero, add_zero]
  rw [he, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
    Real.abs_sin_le_abs

/-- Unnormalised sinc with its removable value supplied. -/
def sample (u : ℝ) : ℝ := if u = 0 then 1 else Real.sin u / u

theorem sample_zero : sample 0 = 1 := by simp [sample]

/-- A displacement by an integer gives a small sinc at logarithmic scale. -/
theorem log_sample {A x : ℝ} (hA : 0 < A) (hx : 0 < x) (hn : x ≠ 1)
    (j : ℤ) (hj : (j : ℝ) = A * (x - 1)) :
    |sample (Real.pi * A * Real.log x)| ≤ |x - 1| := by
  have hlog : Real.log x ≠ 0 := by
    intro h
    exact hn (by rw [← Real.exp_log hx, h, Real.exp_zero])
  have hp := Real.pi_pos
  have h0 : Real.pi * A * Real.log x ≠ 0 := by positivity
  rw [sample, if_neg h0, abs_div]
  apply (div_le_iff₀ (abs_pos.mpr h0)).2
  apply (sine_distance _ j).trans
  rw [hj, show Real.pi * A * Real.log x - A * (x - 1) * Real.pi =
      Real.pi * A * (Real.log x - (x - 1)) by ring, abs_mul, abs_mul (Real.pi * A)]
  calc
    _ ≤ |Real.pi * A| * (|Real.log x| * |x - 1|) :=
      mul_le_mul_of_nonneg_left (log_defect hx) (abs_nonneg _)
    _ = _ := by ring

/-- Leakage at every noncentral lattice point, simultaneously at every order. -/
theorem sampling_power {A m : ℕ} (hA : 0 < A) (hm : 0 < m) (hne : m ≠ A) (r : ℕ) :
    |sample (Real.pi * A * Real.log ((m : ℝ) / A)) ^ r| ≤
      (|(m : ℝ) - A| / A) ^ r := by
  have ha : (0 : ℝ) < A := by exact_mod_cast hA
  have hx : (0 : ℝ) < (m : ℝ) / A := by positivity
  have hn : (m : ℝ) / A ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq ha.ne']
    exact_mod_cast hne
  have he : (m : ℝ) / A - 1 = ((m : ℝ) - A) / A := by field_simp
  have hj : (((m : ℤ) - A : ℤ) : ℝ) = (A : ℝ) * ((m : ℝ) / A - 1) := by
    push_cast
    rw [he, mul_div_cancel₀ _ ha.ne']
  have h := log_sample ha hx hn _ hj
  rw [he, abs_div, abs_of_pos ha] at h
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h r

/-- The contribution of a nonprime is at most half the logarithm. -/
theorem nonprime_half {m : ℕ} (hm : 1 < m) (hn : ¬ m.Prime) :
    2 * Λ m ≤ Real.log (m : ℝ) := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  rw [vonMangoldt_apply]
  split
  · have hs : (m.minFac : ℝ)^2 ≤ (m : ℝ) := by
      exact_mod_cast Nat.minFac_sq_le_self (by omega : 0 < m) hn
    have hp : (0 : ℝ) < m.minFac := by exact_mod_cast Nat.minFac_pos m
    have h := Real.log_le_log (by positivity) hs
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  · simpa using (Real.log_pos hm').le

def score (m : ℕ) : ℝ := Λ m / Real.log (m : ℝ)

/-- A fixed margin isolates true primes, even in the presence of prime squares. -/
theorem decode {m : ℕ} (hm : 1 < m) {s : ℝ} (hs : |s - score m| < 1/4) :
    3/4 < s ↔ m.Prime := by
  have hl := Real.log_pos (show (1 : ℝ) < m by exact_mod_cast hm)
  constructor
  · intro ht
    by_contra hn
    have hu : score m ≤ 1/2 := (div_le_iff₀ hl).2 (by linarith [nonprime_half hm hn])
    linarith [(abs_lt.mp hs).2]
  · intro hp
    rw [score, vonMangoldt_apply_prime hp, div_self hl.ne'] at hs
    linarith [(abs_lt.mp hs).1]

def Twins : Prop := ∀ N : ℕ, ∃ p ≥ N, p.Prime ∧ (p+2).Prime

/-- Both sites use the same sequence, without a prime filter. -/
theorem twins_iff_detector (S : ℕ → ℝ) (N₀ : ℕ)
    (h : ∀ m ≥ N₀, |S m - score m| < 1/4) :
    Twins ↔ ∀ N : ℕ, ∃ p ≥ N, 3/4 < min (S p) (S (p+2)) := by
  constructor
  · intro ht N
    obtain ⟨p, hp, h₁, h₂⟩ := ht (N + N₀ + 2)
    exact ⟨p, by omega, lt_min
      ((decode (by omega) (h p (by omega))).2 h₁)
      ((decode (by omega) (h (p+2) (by omega))).2 h₂)⟩
  · intro ht N
    obtain ⟨p, hp, hs⟩ := ht (N + N₀ + 2)
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
    exact ⟨p, by omega, (decode (by omega) (h p (by omega))).1 h₁,
      (decode (by omega) (h (p+2) (by omega))).1 h₂⟩

/-- Every finite set of candidate sites has the exact twin count once the
pointwise error is in the separation gap. -/
theorem count_eq (S : ℕ → ℝ) (I : Finset ℕ)
    (h : ∀ p ∈ I, 1 < p ∧ |S p - score p| < 1/4 ∧
                         |S (p+2) - score (p+2)| < 1/4) :
    (I.filter fun p => 3/4 < min (S p) (S (p+2))).card =
    (I.filter fun p => p.Prime ∧ (p+2).Prime).card := by
  apply congrArg Finset.card
  refine Finset.filter_congr ?_
  intro p hp
  obtain ⟨h₀,h₁,h₂⟩ := h p hp
  rw [lt_min_iff, decode h₀ h₁, decode (by omega) h₂]

/-- A sampling kernel with polynomially small side lobes. -/
def tap (A m r : ℕ) (w : ℕ → ℝ) : ℝ :=
  w m * sample (Real.pi * A * Real.log ((m : ℝ) / A)) ^ r

theorem tap_center {A : ℕ} (ha : 0 < A) (r : ℕ) (w : ℕ → ℝ) (hw : w A = 1) :
    tap A A r w = 1 := by
  have hp : (A : ℝ) ≠ 0 := by positivity
  simp [tap, hw, div_self hp, sample_zero]

/-- The error is a signed sum over precisely the noncentral sites. -/
theorem tap_residual (I : Finset ℕ) {A : ℕ} (ha : 0 < A) (hI : A ∈ I)
    (r : ℕ) (w : ℕ → ℝ) (hw : w A = 1) :
    (∑ m ∈ I, Λ m * tap A m r w) - Λ A =
    ∑ m ∈ I.erase A, Λ m * tap A m r w := by
  rw [← Finset.add_sum_erase I (fun m => Λ m * tap A m r w) hI,
    tap_center ha r w hw, mul_one]
  ring

theorem tap_error (I : Finset ℕ) {A : ℕ} (ha : 0 < A) (hI : A ∈ I)
    (hpos : ∀ m ∈ I, 0 < m) (r : ℕ) (w : ℕ → ℝ) (hw : w A = 1) :
    |(∑ m ∈ I, Λ m * tap A m r w) - Λ A| ≤
      ∑ m ∈ I.erase A, Λ m * (|w m| * (|(m : ℝ) - A| / A) ^ r) := by
  rw [tap_residual I ha hI r w hw]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hm
  rw [tap, abs_mul, abs_of_nonneg vonMangoldt_nonneg, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sampling_power ha (hpos m hmem) hne r) (abs_nonneg _))
    vonMangoldt_nonneg

/-- Strict sign test, keeping the analytic residual explicit. -/
theorem diagonal_gain {D R e C : ℝ} (he : C = D + R + e)
    (hD : 9/40 < D) (hR : -(9/40) ≤ R)
    (herr : |e| ≤ (D - 9/40)/2) : (D - 9/40)/2 ≤ C ∧ 0 < C := by
  constructor <;> linarith [(abs_le.mp herr).1]

/-- Rational certificate for four integrated odd logarithm terms.
The analytic comparison to those terms is a separate input. -/
theorem diagonal_certificate {D : ℝ}
    (h : let a : ℝ := 3141 / 1000
         let b : ℝ := 3142 / 1000
         2/(3*b) + 8*(a^2-6)/(81*b^3) + 32*(a^4-20*b^2+120)/(1215*b^5) +
           128*(a^6-42*b^4+840*a^2-5040)/(15309*b^7) - 9/(2000*a) ≤ D) :
    9/40 < D := by
  refine lt_of_lt_of_le ?_ h
  norm_num

/-- A nonnegative approximation that also removes higher powers. -/
def gate (x : ℝ) : ℝ := max (2*x - 1) 0

theorem gate_exact {m : ℕ} (hm : 1 < m) :
    gate (score m) = if m.Prime then 1 else 0 := by
  have hl := Real.log_pos (show (1 : ℝ) < m by exact_mod_cast hm)
  by_cases h : m.Prime
  · rw [if_pos h, gate, score, vonMangoldt_apply_prime h, div_self hl.ne']
    norm_num
  · have hu : score m ≤ 1/2 := (div_le_iff₀ hl).2 (by linarith [nonprime_half hm h])
    rw [if_neg h, gate, max_eq_right (by linarith : 2 * score m - 1 ≤ 0)]

theorem gate_lipschitz (x y : ℝ) : |gate x - gate y| ≤ 2*|x-y| := by
  have h₁ := le_abs_self (x-y)
  have h₂ := neg_le_abs (x-y)
  unfold gate
  rw [abs_le]
  constructor
  · suffices hh : max (2*y-1) 0 ≤ max (2*x-1) 0 + 2*|x-y| by linarith
    apply max_le
    · linarith [le_max_left (2*x-1) (0:ℝ)]
    · linarith [le_max_right (2*x-1) (0:ℝ)]
  · rw [sub_le_iff_le_add]
    apply max_le
    · linarith [le_max_left (2*y-1) (0:ℝ)]
    · linarith [le_max_right (2*y-1) (0:ℝ)]

theorem gate_pair_error {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    {x y e : ℝ} (hx : |x - score a| ≤ e) (hy : |y - score b| ≤ e) :
    |gate x * gate y - (if a.Prime ∧ b.Prime then 1 else 0)| ≤ 4*e + 4*e^2 := by
  have he := (abs_nonneg _).trans hx
  have hu : |gate x - gate (score a)| ≤ 2*e :=
    (gate_lipschitz _ _).trans (by linarith)
  have hv : |gate y - gate (score b)| ≤ 2*e :=
    (gate_lipschitz _ _).trans (by linarith)
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  have hw : |(gate x - gate (score a)) * (gate y - gate (score b))| ≤ (2*e)*(2*e) := by
    rw [abs_mul]
    exact mul_le_mul hu hv (abs_nonneg _) (by positivity)
  rw [gate_exact ha] at hu' hw
  rw [gate_exact hb] at hv' hw
  replace hw := abs_le.mp hw
  by_cases h₁ : a.Prime <;> by_cases h₂ : b.Prime <;>
    simp only [h₁,h₂, if_true, if_false, and_self, and_false, false_and] at hu' hv' hw ⊢ <;>
    rw [abs_le] <;> constructor <;> linarith

/-- Uniform stability of the unweighted, unfiltered count. -/
theorem block_error (S : ℕ → ℝ) (I : Finset ℕ) {e : ℝ}
    (h : ∀ p ∈ I, 1 < p ∧ |S p - score p| ≤ e ∧
                         |S (p+2) - score (p+2)| ≤ e) :
    |(∑ p ∈ I, gate (S p) * gate (S (p+2))) -
      ((I.filter fun p => p.Prime ∧ (p+2).Prime).card : ℝ)| ≤
      (I.card : ℝ) * (4*e + 4*e^2) := by
  have hid : ((I.filter fun p => p.Prime ∧ (p+2).Prime).card : ℝ) =
      ∑ p ∈ I, if p.Prime ∧ (p+2).Prime then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [hid, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨h₀,h₁,h₂⟩ := h p hp
  exact gate_pair_error h₀ (by omega) h₁ h₂

/-- Real part of the positive-height RH sum. Indexing by labels retains ties. -/
def band (g : ℝ → ℝ) (γ : ℕ → ℝ) (J : ℕ → Finset ℕ) (A : ℕ) : ℝ :=
  -(∑ j ∈ J A, Real.cos (γ j * Real.log A) * g (γ j / A)) / Real.sqrt A

/-- A local analytic error, kept separate from the arithmetic side lobes. -/
theorem band_error (I : Finset ℕ) {A : ℕ} (ha : 1 < A) (hI : A ∈ I)
    (hpos : ∀ m ∈ I, 0 < m) (r : ℕ) (w : ℕ → ℝ) (hw : w A = 1)
    (g : ℝ → ℝ) (γ : ℕ → ℝ) (J : ℕ → Finset ℕ) {e : ℝ}
    (h : |band g γ J A - ∑ m ∈ I, Λ m * tap A m r w| +
      (∑ m ∈ I.erase A, Λ m * (|w m| * (|(m : ℝ) - A| / A) ^ r)) ≤
        e * Real.log A) :
    |band g γ J A / Real.log A - score A| ≤ e := by
  have hl := Real.log_pos (show (1 : ℝ) < A by exact_mod_cast ha)
  rw [score, ← sub_div, abs_div, abs_of_pos hl]
  apply (div_le_iff₀ hl).2
  apply (abs_sub_le (band g γ J A) (∑ m ∈ I, Λ m * tap A m r w) (Λ A)).trans
  exact (add_le_add le_rfl (tap_error I (by omega) hI hpos r w hw)).trans h

/-- A sufficient budget for normalized prime extraction. Only the first term
requires an explicit formula. The other is a finite moment of the cut-off. -/
def SampleBudget (r : ℕ) (g : ℝ → ℝ) (γ : ℕ → ℝ) (J : ℕ → Finset ℕ)
    (A : ℕ) (e : ℝ) : Prop :=
  ∃ (I : Finset ℕ) (w : ℕ → ℝ), A ∈ I ∧ (∀ m ∈ I, 0 < m) ∧ w A = 1 ∧
    |band g γ J A - ∑ m ∈ I, Λ m * tap A m r w| +
    (∑ m ∈ I.erase A, Λ m * (|w m| * (|(m : ℝ) - A| / A) ^ r)) ≤ e * Real.log A

def reading (g : ℝ → ℝ) (γ : ℕ → ℝ) (J : ℕ → Finset ℕ) (A : ℕ) : ℝ :=
  band g γ J A / Real.log A

theorem SampleBudget.accurate {r : ℕ} {g : ℝ → ℝ} {γ : ℕ → ℝ}
    {J : ℕ → Finset ℕ} {A : ℕ} {e : ℝ}
    (h : SampleBudget r g γ J A e) (ha : 1 < A) :
    |reading g γ J A - score A| ≤ e := by
  obtain ⟨I,w,hI,hpos,hw,hb⟩ := h
  exact band_error I ha hI hpos r w hw g γ J hb

/-- Conditional only on the sampling budget. There is no existence assertion
about bands attaining simultaneous large values. -/
theorem twins_iff_band {r : ℕ} {g : ℝ → ℝ} {γ : ℕ → ℝ} {J : ℕ → Finset ℕ}
    {M : ℕ} (h : ∀ A ≥ M, SampleBudget r g γ J A (1/8)) :
    Twins ↔ ∀ N : ℕ, ∃ p ≥ N, 3/4 < min (reading g γ J p) (reading g γ J (p+2)) := by
  apply twins_iff_detector _ (M+2)
  intro m hm
  exact lt_of_le_of_lt ((h m (by omega)).accurate (by omega)) (by norm_num)

/-- The endpoint identity for the first harmonic on a complete period. -/
theorem period_cancellation (a : ℝ) :
    Real.sin (2*(a+Real.pi)) - Real.sin (2*a) = 0 := by
  rw [mul_add, Real.sin_add_two_pi, sub_self]

/-- Two bands that recover the same statistic must offset their diagonal
change in the remaining terms, up to the two specified remainders. -/
theorem shift_balance {C D₁ D₂ R₁ R₂ e₁ e₂ : ℝ} (h₁ : C = D₁ + R₁ + e₁)
    (h₂ : C = D₂ + R₂ + e₂) :
    R₂ - R₁ = -(D₂ - D₁) + (e₁ - e₂) := by linarith


/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.sampling_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampling_power

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.tap_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tap_error

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.nonprime_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonprime_half

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.twins_iff_detector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twins_iff_detector

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.count_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms count_eq

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.gate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gate_exact

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.gate_pair_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gate_pair_error

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.block_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_error

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.band_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_error

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.diagonal_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diagonal_certificate

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.diagonal_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diagonal_gain

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.twins_iff_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twins_iff_band

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.period_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms period_cancellation

/-- info: 'RiemannResearch.Analysis.PrimeWordSampling.shift_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shift_balance


end RiemannResearch.Analysis.PrimeWordSampling
