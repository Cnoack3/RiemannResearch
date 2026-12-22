import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
A positive multiplier for the dyadic sine taper. On the circle use distances in
cycles and the first character. The tent omits the common factor b⁻², which
cancels in the normalized response. The mass bound is an explicit input.
-/

noncomputable section

open MeasureTheory Finset

namespace RiemannResearch.Analysis.DyadicTentMultiplier

variable {α : Type*} [MetricSpace α]

def kernel (χ : α → ℂ) (M d : ℕ) (z : α) : ℝ :=
  (‖∑ j ∈ range M, χ z ^ j‖ / (M : ℝ)) ^ (2 * d)

def tent (b : ℝ) (x z : α) : ℝ := max 0 (b - dist x z)

theorem kernel_bound {χ : α → ℂ} {M d : ℕ} {o z : α} {C : ℝ}
    (hM : 0 < M) (hu : ‖χ z‖ = 1) (hc : 4 * dist o z ≤ ‖χ z - 1‖)
    (hC : 0 < C) (hz : C ≤ 2 * M * dist o z) :
    kernel χ M d z ≤ (1 / C) ^ (2 * d) := by
  let A := ‖∑ j ∈ range M, χ z ^ j‖
  have hA : 0 ≤ A := norm_nonneg _
  have h : A * ‖χ z - 1‖ ≤ 2 := by
    unfold A
    rw [← norm_mul, geom_sum_mul]
    have ht := norm_sub_le (χ z ^ M) (1 : ℂ)
    rw [norm_pow, hu, one_pow, norm_one] at ht
    linarith
  have ha : A * (2 * dist o z) ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left hc hA]
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  unfold kernel
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ hm hC]
  linarith [mul_le_mul_of_nonneg_left hz hA, mul_le_mul_of_nonneg_left ha hm.le]

variable [MeasurableSpace α] (μ : Measure α)

def response (K : α → ℝ) (b : ℝ) (x : α) : ℝ := ∫ z, K z * tent b x z ∂μ

variable [CompactSpace α] [BorelSpace α] [IsProbabilityMeasure μ]
    {K : α → ℝ} {b ε η N : ℝ} {o x : α}

theorem integrable_tent (hK : Continuous K) (b : ℝ) (x : α) :
    Integrable (fun z => K z * tent b x z) μ := by
  have ht : Continuous (fun z => K z * tent b x z) := by
    unfold tent
    fun_prop
  exact ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem inner_mass (hK : Continuous K) (hk : ∀ z, 0 ≤ K z)
    (he : 0 ≤ ε) (ht : ∀ z, b / 4 ≤ dist o z → K z ≤ ε)
    {c : ℝ} (hc : 0 ≤ c) (hx : dist o x + b / 4 + c ≤ b) :
    c * ((∫ z, K z ∂μ) - ε) ≤ response μ K b x := by
  have hI : Integrable K μ :=
    hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono ((hI.sub (integrable_const ε)).const_mul c)
    (integrable_tent μ hK b x) (by
      intro z
      change c * (K z - ε) ≤ K z * tent b x z
      by_cases hz : b / 4 ≤ dist o z
      · exact (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr (ht z hz))).trans
          (mul_nonneg (hk z) (le_max_left _ _))
      · have hl : c ≤ tent b x z := by
          apply le_max_of_le_right
          linarith [dist_triangle x o z, dist_comm x o]
        calc
          _ ≤ c * K z := mul_le_mul_of_nonneg_left (sub_le_self _ he) hc
          _ = K z * c := mul_comm _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hl (hk z))
  change (∫ z, c * (K z - ε) ∂μ) ≤ response μ K b x at h
  rw [integral_const_mul, integral_sub hI (integrable_const ε)] at h
  simpa using h

theorem outer_mass (hK : Continuous K) (hb : 0 < b) (he : 0 ≤ η)
    (ht : ∀ z, b ≤ dist o z → K z ≤ η)
    (hs : ∀ z, 3 * b / 2 ≤ dist o z → K z ≤ η / 2)
    (hx : 2 * b ≤ dist o x) : response μ K b x ≤ η * (b / 2) := by
  have h := integral_mono (integrable_tent μ hK b x)
    (integrable_const (η * (b / 2))) (by
      intro z
      change K z * tent b x z ≤ η * (b / 2)
      have hd := dist_triangle o z x
      rw [dist_comm z x] at hd
      have hn : 0 ≤ tent b x z := le_max_left _ _
      by_cases hz : b ≤ dist x z
      · rw [tent, max_eq_left (sub_nonpos.mpr hz), mul_zero]
        positivity
      by_cases hz' : b / 2 ≤ dist x z
      · exact mul_le_mul (ht z (by linarith)) (max_le (by linarith) (by linarith)) hn he
      calc
        _ ≤ η / 2 * b := mul_le_mul (hs z (by linarith))
          (max_le hb.le (sub_le_self _ dist_nonneg)) hn (by positivity)
        _ = _ := by ring)
  simpa [response] using h

theorem normalized_bounds {χ : α → ℂ} {M d : ℕ}
    (hχ : Continuous χ) (hu : ∀ z, ‖χ z‖ = 1)
    (hc : ∀ z, 4 * dist o z ≤ ‖χ z - 1‖)
    (hM : 0 < M) (hd : 0 < d) (hb : 0 < b) (hm : 4 ≤ M * b)
    (hN : 0 < N) (hI : 1 ≤ N * ∫ z, kernel χ M d z ∂μ)
    (he : 3 * (N * (1 / 2) ^ (2 * d)) ≤ 1) :
    let V := response μ (kernel χ M d) b
    0 < V o ∧ (∀ x, dist o x ≤ b / 2 → 1 / 6 ≤ V x / V o) ∧
      (∀ x, 2 * b ≤ dist o x → V x / V o ≤ N * (1 / 8) ^ (2 * d)) := by
  let K := kernel χ M d
  let I := ∫ z, K z ∂μ
  let e : ℝ := (1 / 2) ^ (2 * d)
  let t : ℝ := (1 / 8) ^ (2 * d)
  have hK : Continuous K := by
    unfold K kernel
    fun_prop
  have hk : ∀ z, 0 ≤ K z := by
    intro z
    unfold K kernel
    positivity
  have hi : 0 < I := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hI) hN.le
  have heI : 3 * e ≤ I := by
    apply le_of_mul_le_mul_left _ hN
    change 1 ≤ N * I at hI
    change 3 * (N * e) ≤ 1 at he
    linarith
  have ht : ∀ z, b / 4 ≤ dist o z → K z ≤ e := by
    intro z hz
    apply kernel_bound hM (hu z) (hc z) (by norm_num : (0 : ℝ) < 2)
    linarith [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  let V := response μ K b
  have low : b * I / 2 ≤ V o := by
    have h := inner_mass μ hK hk (show 0 ≤ e by unfold e; positivity) ht
      (show 0 ≤ 3 * b / 4 by positivity) (x := o) (by rw [dist_self]; linarith)
    change 3 * b / 4 * (I - e) ≤ V o at h
    linarith [mul_le_mul_of_nonneg_left heI hb.le]
  have high : V o ≤ b * I := by
    have h := integral_mono (integrable_tent μ hK b o)
      ((hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        (μ := μ)).const_mul b) (by
        intro z
        change K z * tent b o z ≤ b * K z
        rw [mul_comm b]
        exact mul_le_mul_of_nonneg_left (max_le hb.le (sub_le_self _ dist_nonneg)) (hk z))
    change V o ≤ ∫ z, b * K z ∂μ at h
    rw [integral_const_mul] at h
    exact h
  have hp : 0 < V o := lt_of_lt_of_le (by positivity) low
  refine ⟨hp, ?_, ?_⟩
  · intro x hx
    apply (le_div_iff₀ hp).mpr
    have h := inner_mass μ hK hk (show 0 ≤ e by unfold e; positivity) ht
      (show 0 ≤ b / 4 by positivity) (x := x) (by linarith)
    change b / 4 * (I - e) ≤ V x at h
    change 1 / 6 * V o ≤ V x
    linarith [mul_le_mul_of_nonneg_left heI hb.le]
  · intro x hx
    have h₁ : ∀ z, b ≤ dist o z → K z ≤ t := by
      intro z hz
      apply kernel_bound hM (hu z) (hc z) (by norm_num : (0 : ℝ) < 8)
      linarith [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    have h₂ : ∀ z, 3 * b / 2 ≤ dist o z → K z ≤ t / 2 := by
      intro z hz
      have hpow : (2 / 3 : ℝ) ^ (2 * d) ≤ 1 / 2 := by
        exact (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
          (by norm_num) (show 2 ≤ 2 * d by omega)).trans (by norm_num)
      calc
        K z ≤ (1 / 12 : ℝ) ^ (2 * d) := kernel_bound hM (hu z) (hc z) (by norm_num)
          (by linarith [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
        _ = t * (2 / 3) ^ (2 * d) := by
          unfold t
          rw [← mul_pow]
          norm_num
        _ ≤ t * (1 / 2) := mul_le_mul_of_nonneg_left hpow (by unfold t; positivity)
        _ = _ := by ring
    apply (div_le_iff₀ hp).mpr
    refine (outer_mass μ hK hb (show 0 ≤ t by unfold t; positivity) h₁ h₂ hx).trans ?_
    change t * (b / 2) ≤ N * t * V o
    change 1 ≤ N * I at hI
    calc
      _ ≤ t * (b / 2) * (N * I) := le_mul_of_one_le_right (by unfold t; positivity) hI
      _ = N * t * (b * I / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left low (by unfold t; positivity)

/--
info: 'RiemannResearch.Analysis.DyadicTentMultiplier.kernel_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kernel_bound

/--
info: 'RiemannResearch.Analysis.DyadicTentMultiplier.integrable_tent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_tent

/--
info: 'RiemannResearch.Analysis.DyadicTentMultiplier.inner_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_mass

/--
info: 'RiemannResearch.Analysis.DyadicTentMultiplier.outer_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms outer_mass

/--
info: 'RiemannResearch.Analysis.DyadicTentMultiplier.normalized_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalized_bounds

end RiemannResearch.Analysis.DyadicTentMultiplier
