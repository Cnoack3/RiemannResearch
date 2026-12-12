import RiemannResearch.Analysis.CriticalSignDefect
import RiemannResearch.Analysis.HardyZContourSign

/-!
# A bounded first-moment detector for density-one simplicity

Each interval carries at most one unit of sign evidence. Endpoint values
can be multiplied by independent nonnegative weights, including magnitudes
of mollifiers. The trial values may have either sign. Their absolute errors
are charged in the bound. No assumption on the spacing of distinct zeros
or the limiting distribution of gaps enters the finite argument.
-/

noncomputable section
open Filter Zeta23 Zeta23.RvM
open Zeta23.XiPrime (hardyZ)
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.CriticalSignDetector
open ActualZeroOrdinate ActualZeroCollisionCertificate FixedRankContour

theorem reversals_mono : Monotone reversals := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ρ h
    obtain ⟨hρ,h₀,h₁⟩ := mem_cutoff.mp h
    exact mem_cutoff.mpr ⟨hρ,h₀,h₁.trans hab⟩
  · exact fun _ _ _ => Nat.zero_le _

theorem sign_eq (a : ℝ) : criticalSign a = (-1 : ℝ) ^ reversals a := by
  simp [criticalSign, prefix_pairs, pow_add, pow_mul]

/-- A sign measurement on the interval (a,b]. -/
def pulse (a b : ℝ) : ℝ := (1 - criticalSign a * criticalSign b) / 2

/-- An even number of reversals within the same cell is lost exactly. -/
theorem pulse_pairs {a b : ℝ} (h : a ≤ b) :
    (reversals b : ℝ) - reversals a =
      pulse a b + 2 * (↑((reversals b - reversals a) / 2) : ℝ) := by
  let m := reversals b - reversals a
  have hm : reversals b = reversals a + m := by
    have := reversals_mono h
    dsimp [m]
    omega
  have he : criticalSign a * criticalSign b = (-1 : ℝ) ^ (m % 2) := by
    rw [sign_eq, sign_eq, hm, ← pow_add,
      show reversals a + (reversals a + m) =
        2 * (reversals a + m / 2) + m % 2 by omega, pow_add, pow_mul]
    norm_num
  rw [pulse, he, ← Nat.cast_sub (reversals_mono h)]
  change (m : ℝ) = _ + 2 * (↑(m / 2) : ℝ)
  rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h₀|h₁
  · have hh : (m : ℝ) = 2 * (↑(m / 2) : ℝ) := by
      exact_mod_cast (show m = 2 * (m / 2) by omega)
    rw [h₀]; norm_num; linarith
  · have hh : (m : ℝ) = 2 * (↑(m / 2) : ℝ) + 1 := by
      exact_mod_cast (show m = 2 * (m / 2) + 1 by omega)
    rw [h₁]; norm_num; linarith

/-- The triangle defect is zero for like signs and the smaller absolute
value for opposite signs. Subtract its unit stop-loss to cap the charge. -/
def overlap (x y : ℝ) : ℝ := (|x| + |y| - |x+y|) / 2

def score (x y : ℝ) : ℝ := overlap x y - max (overlap x y - 1) 0

theorem score_eq (x y : ℝ) : score x y = min 1 (overlap x y) := by
  unfold score
  rcases le_total (overlap x y) 1 with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_right h, sub_zero]
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_left h]; ring

theorem score_nonneg (x y : ℝ) : 0 ≤ score x y := by
  rw [score_eq]
  exact le_min zero_le_one (div_nonneg (sub_nonneg.mpr (abs_add_le x y)) (by norm_num))

theorem score_same {x y : ℝ} (h : 0 ≤ x * y) : score x y = 0 := by
  have he : |x| + |y| = |x+y| := by
    rcases mul_nonneg_iff.mp h with ⟨hx,hy⟩|⟨hx,hy⟩
    · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (add_nonneg hx hy)]
    · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (add_nonpos hx hy)]; ring
  simp [score_eq, overlap, he]

/-- Error for trials which need not preserve any signs. -/
theorem score_le_perturb (x y u v : ℝ) :
    score x y ≤ score u v + |x-u| + |y-v| := by
  have hu : |x| ≤ |x-u| + |u| := by simpa using abs_add_le (x-u) u
  have hv : |y| ≤ |y-v| + |v| := by simpa using abs_add_le (y-v) v
  have hw : |u+v| ≤ |x+y| + (|x-u| + |y-v|) := by
    calc
      _ = |(x+y) + ((u-x)+(v-y))| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl (by
        rw [abs_sub_comm x u, abs_sub_comm y v]
        exact abs_add_le _ _))
  rw [score_eq, score_eq]
  rcases le_total 1 (overlap u v) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by linarith [abs_nonneg (x-u), abs_nonneg (y-v)])
  · rw [min_eq_right h]
    apply (min_le_right _ _).trans
    unfold overlap
    linarith only [hu,hv,hw]

theorem score_le_pulse {a b u v : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hga : GoodHeight a) (hgb : GoodHeight b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    score (u * hardyZ a) (v * hardyZ b) ≤ pulse a b := by
  have he := hardyZ_joint ha hab hga hgb
  have ht : |criticalSign a * criticalSign b| = 1 := by simp [abs_mul,criticalSign]
  unfold pulse
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ht with h|h
  · have hp : 0 ≤ hardyZ a * hardyZ b := by
      rw [h, div_mul_div_comm] at he
      by_contra! hh
      have hd : 0 < |hardyZ a| * |hardyZ b| := by
        rw [← abs_mul]; exact abs_pos.mpr hh.ne
      exact (not_lt_of_ge (by rw [he]; norm_num : 0 ≤
        hardyZ a * hardyZ b / (|hardyZ a| * |hardyZ b|))) (div_neg_of_neg_of_pos hh hd)
    rw [score_same (by rw [mul_mul_mul_comm]; exact mul_nonneg (mul_nonneg hu hv) hp), h]
    norm_num
  · rw [h,score_eq]
    exact (min_le_left _ _).trans (by norm_num)

/-- A sequence of sampling nodes ending no later than T. -/
structure Grid (T : ℝ) where
  n : ℕ
  t : ℕ → ℝ
  last : t n ≤ T
  step : ∀ i < n, t i < t (i+1)
  first : 1 ≤ t 0
  good : ∀ i ≤ n, GoodHeight (t i)

variable {T : ℝ}

def Grid.observed (G : Grid T) : ℝ :=
  ∑ i ∈ Finset.range G.n, pulse (G.t i) (G.t (i+1))

def Grid.missed (G : Grid T) : ℕ :=
  ∑ i ∈ Finset.range G.n, (reversals (G.t (i+1)) - reversals (G.t i)) / 2

theorem Grid.first_le (G : Grid T) (i : ℕ) (hi : i ≤ G.n) : 1 ≤ G.t i := by
  induction i with
  | zero => exact G.first
  | succ i ih => exact (ih (by omega)).trans (G.step i hi).le

/-- Retain the two unobserved endpoints, the skipped pairs inside cells,
the right-half count, and the critical pairs separately. -/
theorem Grid.accounting (G : Grid T) :
    (Ncount 0 T : ℝ) - G.observed =
      2 * (rightStrictTail T 0 + criticalPairs T) + reversals (G.t 0) +
      ((reversals T : ℝ) - reversals (G.t G.n)) + 2 * G.missed := by
  have he := Finset.sum_congr (s₁ := Finset.range G.n) rfl
    (fun i hi => pulse_pairs (G.step i (Finset.mem_range.mp hi)).le)
  rw [Finset.sum_range_sub (fun i => (reversals (G.t i) : ℝ)), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Nat.cast_sum] at he
  change _ = G.observed + 2 * (G.missed : ℝ) at he
  linarith only [he, defect_eq T]

theorem Grid.observed_le (G : Grid T) : G.observed ≤ reversals T := by
  have h : (reversals (G.t G.n) : ℝ) ≤ reversals T := by exact_mod_cast reversals_mono G.last
  linarith only [G.accounting, defect_eq T, h, Nat.cast_nonneg (α := ℝ) (reversals (G.t 0)),
    Nat.cast_nonneg (α := ℝ) G.missed]

/-- Absolute errors at the two endpoints are charged separately. -/
def Grid.test (G : Grid T) (w x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range G.n, (score (x i) (x (i+1)) -
    |x i - w i * hardyZ (G.t i)| - |x (i+1) - w (i+1) * hardyZ (G.t (i+1))|)

theorem Grid.test_le (G : Grid T) {w : ℕ → ℝ} (hw : ∀ i ≤ G.n, 0 ≤ w i) (x : ℕ → ℝ) :
    G.test w x ≤ G.observed := by
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.mem_range.mp hi
  have h₁ := score_le_pulse (G.first_le i h.le) (G.step i h) (G.good i h.le)
    (G.good (i+1) h) (hw i h.le) (hw (i+1) h)
  have h₂ := score_le_perturb (x i) (x (i+1)) (w i * hardyZ (G.t i))
    (w (i+1) * hardyZ (G.t (i+1)))
  linarith only [h₁,h₂]

/-- The bounded response is also at most half the increment. -/
theorem score_increment (x y : ℝ) : 2 * score x y ≤ |x-y| := by
  have h₁ := abs_add_le (x+y) (x-y)
  have h₂ := abs_add_le (x+y) (y-x)
  rw [show x+y+(x-y) = 2*x by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h₁
  rw [show x+y+(y-x) = 2*y by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_sub_comm y x] at h₂
  rw [score_eq]
  have h := min_le_right (1 : ℝ) (overlap x y)
  unfold overlap at h ⊢
  linarith only [h₁,h₂,h]

theorem pulse_binary (a b : ℝ) : pulse a b = 0 ∨ pulse a b = 1 := by
  have ht : |criticalSign a * criticalSign b| = 1 := by simp [abs_mul,criticalSign]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ht with h|h <;> norm_num [pulse,h]

def Grid.response (G : Grid T) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range G.n, score (x i) (x (i+1))

def Grid.energy (G : Grid T) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range G.n, (x i - x (i+1)) ^ 2

/-- A necessary energy budget for an actual weighted sample. Unlike the
number of grid edges, the first factor cannot exceed the odd-root count. -/
theorem Grid.energy_bound (G : Grid T) {w : ℕ → ℝ} (hw : ∀ i ≤ G.n, 0 ≤ w i) :
    let x := fun i => w i * hardyZ (G.t i)
    (2 * G.response x)^2 ≤ G.observed * G.energy x := by
  intro x
  unfold response observed energy
  rw [Finset.mul_sum]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    rcases pulse_binary (G.t i) (G.t (i+1)) with h|h <;> rw [h] <;> norm_num
  · exact fun _ _ => sq_nonneg _
  intro i hi
  have h := Finset.mem_range.mp hi
  have hp : score (x i) (x (i+1)) ≤ pulse (G.t i) (G.t (i+1)) :=
    score_le_pulse (G.first_le i h.le) (G.step i h) (G.good i h.le)
      (G.good (i+1) h) (hw i h.le) (hw (i+1) h)
  rcases pulse_binary (G.t i) (G.t (i+1)) with he|he
  · rw [he] at hp
    rw [le_antisymm hp (score_nonneg _ _), he]
    norm_num
  · rw [he, one_mul, ← sq_abs (x i - x (i+1))]
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (score_nonneg _ _))
      (score_increment _ _) 2

/-- A one-sided first-moment condition. The height threshold may depend
on the accuracy. No formula for a positive gap is required. -/
def TestLower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    ∃ (G : Grid T) (w x : ℕ → ℝ), (∀ i ≤ G.n, 0 ≤ w i) ∧
      (1 - ε) * (Ncount 0 T : ℝ) ≤ G.test w x

theorem reversals_of_test (h : TestLower) : ReversalDensity := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [h ((1-a)/2) (by linarith), eventually_count_pos] with T he hn
    obtain ⟨G,w,x,hw,hg⟩ := he
    have hp : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hn
    apply (lt_div_iff₀ hp).mpr
    exact (mul_lt_mul_of_pos_right (show a < 1 - (1-a)/2 by linarith) hp).trans_le
      (hg.trans ((G.test_le hw x).trans G.observed_le))
  · intro b hb
    filter_upwards [eventually_count_pos] with T hn
    have hp : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hn
    exact lt_of_le_of_lt ((div_le_one hp).mpr
      (by exact_mod_cast (reversal_sandwich T).2.1)) hb

theorem density_of_test (h : TestLower) :
    SimpleDensity ∧ Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) :=
  ⟨simple_iff_reversals.mpr (reversals_of_test h), line_of_reversals (reversals_of_test h)⟩

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Grid.accounting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Grid.accounting

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Grid.test_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Grid.test_le

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Grid.energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Grid.energy_bound

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.density_of_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms density_of_test

end RiemannResearch.Analysis.CriticalSignDetector
