import RiemannResearch.RH.ParetoReflectedTransport
import RiemannResearch.Analysis.TwoPrimeCompactCollision
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import RiemannResearch.Analysis.PrimePhaseTorus
import RiemannResearch.Analysis.ZetaVerticalCurvature
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.RH.ParetoWeights
import Mathlib.Tactic.LinearCombination

/-!
# Gram projection and uniqueness of Pareto transport of zeta occurrences

Source for the problem, formula and two-prime interpolation strategy:
Christian Noack's Compact Orbit project, *Compact Orbit Pareto Rows*, §02,
“The original Gram matrix counts multiplicity”, and the associated transport
question. We use the counting-mass couplings of ParetoReflectedTransport.
The support test below keeps every occurrence of a multiple zero.
-/

noncomputable section
open scoped BigOperators ENNReal ComplexConjugate Matrix
open Filter Zeta23
namespace RiemannResearch.RH.Pareto.GramTransport
open RiemannResearch.Analysis ActualZeroOrdinate TwoPrimeCompactCollision
open ReflectedTransport

section Plans
variable {ι : Type*} [Fintype ι]

/-- Optimality for identical phase marginals, with labels retained. -/
def Optimal (z : ι → ℕ → ℂ) (π : Coupling ι) : Prop :=
  couplingCost (fun _ _ => 1) z π =
    ⨅ ν : Coupling ι, couplingCost (fun _ _ => 1) z ν

theorem phase_cost_zero {z w : ℕ → ℂ} :
    transportCost (fun _ => 1) z w = 0 ↔ z = w := by
  constructor
  · intro h
    funext n
    by_contra hn
    have hp := ENNReal.ofReal_pos.mpr (mul_pos (paretoWeight_pos n)
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))))
    have hle : ENNReal.ofReal (paretoWeight n * ‖z n - w n‖ ^ 2) ≤
        ∑' k, ENNReal.ofReal (paretoWeight k * ‖z k - w k‖ ^ 2) :=
      ENNReal.le_tsum (f := fun k => ENNReal.ofReal (paretoWeight k * ‖z k - w k‖ ^ 2)) n
    simp only [transportCost, Complex.ofReal_one, one_mul] at h
    exact (hp.trans_le hle).ne h.symm
  · rintro rfl
    simp [transportCost]

/-- Every optimal plan is supported on pairs of equal phase rows. -/
theorem optimal_iff (z : ι → ℕ → ℂ) (π : Coupling ι) :
    Optimal z π ↔ ∀ i j, π.mass i j ≠ 0 → z i = z j := by
  classical
  have hd : couplingCost (fun _ _ => 1) z (diagonal ι) = 0 := by
    simp [couplingCost, diagonal, ite_mul, phase_cost_zero.mpr (Eq.refl _)]
  have hi : (⨅ ν : Coupling ι, couplingCost (fun _ _ => 1) z ν) = 0 :=
    le_antisymm ((iInf_le _ (diagonal ι)).trans_eq hd) bot_le
  rw [Optimal, hi, couplingCost]
  constructor
  · intro h i j hij
    have hle : π.mass i j * transportCost (fun _ => 1) (z i) (z j) ≤
        ∑ x, ∑ y, π.mass x y * transportCost (fun _ => 1) (z x) (z y) :=
      (Finset.single_le_sum (f := fun y =>
        π.mass i y * transportCost (fun _ => 1) (z i) (z y))
        (fun _ _ => bot_le) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun x =>
          ∑ y, π.mass x y * transportCost (fun _ => 1) (z x) (z y))
          (fun _ _ => bot_le) (Finset.mem_univ i))
    exact phase_cost_zero.mp ((mul_eq_zero.mp
      (le_antisymm (hle.trans_eq h) bot_le)).resolve_left hij)
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : π.mass i j = 0
    · rw [hij, zero_mul]
    · rw [phase_cost_zero.mpr (h i j hij), mul_zero]

def permPlan [DecidableEq ι] (σ : Equiv.Perm ι) : Coupling ι where
  mass i j := if σ i = j then 1 else 0
  row i := by simp
  column j := by
    change ∑ i, (fun k => if k = j then (1 : ℝ≥0∞) else 0) (σ i) = 1
    rw [Equiv.sum_comp σ (fun k => if k = j then (1 : ℝ≥0∞) else 0)]
    simp

theorem diagonal_optimal [DecidableEq ι] (z : ι → ℕ → ℂ) :
    Optimal z (diagonal ι) := by
  rw [optimal_iff]
  intro i j h
  by_cases he : i = j
  · rw [he]
  · simp [diagonal, he] at h

/-- An actual second minimizer from any two different labels at the same row. -/
theorem swap_optimal [DecidableEq ι] {z : ι → ℕ → ℂ} {i j : ι}
    (hne : i ≠ j) (hz : z i = z j) :
    Optimal z (permPlan (Equiv.swap i j)) ∧ permPlan (Equiv.swap i j) ≠ diagonal ι := by
  constructor
  · rw [optimal_iff]
    intro k l h
    have hkl : Equiv.swap i j k = l := by
      by_contra hn
      simp [permPlan, hn] at h
    subst l
    by_cases hki : k = i
    · simpa [hki] using hz
    by_cases hkj : k = j
    · simpa [hkj] using hz.symm
    rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  · intro he
    have hm := congrArg (fun ν : Coupling ι => ν.mass i j) he
    simp [diagonal, permPlan, hne] at hm

theorem unique_iff_injective (z : ι → ℕ → ℂ) :
    (∃! π : Coupling ι, Optimal z π) ↔ Function.Injective z := by
  classical
  constructor
  · intro hu i j hij
    by_contra hn
    obtain ⟨hs, hd⟩ := swap_optimal hn hij
    exact hd (hu.unique hs (diagonal_optimal z))
  · intro hz
    refine ⟨diagonal ι, diagonal_optimal z, ?_⟩
    intro π hπ
    have hoff (i j : ι) (hne : i ≠ j) : π.mass i j = 0 := by
      by_contra hn
      exact hne (hz ((optimal_iff z π).mp hπ i j hn))
    have he : π.mass = (diagonal ι).mass := by
      funext i j
      by_cases hij : i = j
      · subst j
        have hr := π.row i
        rw [Finset.sum_eq_single i (fun j _ hj => hoff i j (Ne.symm hj))
          (by simp)] at hr
        simpa [diagonal] using hr
      · simp [diagonal, hij, hoff i j hij]
    exact (by
      have ext (p q : Coupling ι) (h : p.mass = q.mass) : p = q := by
        cases p
        cases q
        simp_all
      exact ext _ _ he)

end Plans

/-- The two designated physical sites separate all ordinates. -/
theorem phase_eq_iff {ρ σ : ℂ} : rootPhase ρ = rootPhase σ ↔ ρ.im = σ.im := by
  constructor
  · intro h
    apply (unitPhase_eq_iff Nat.prime_two Nat.prime_three (by decide) ρ.im σ.im).mp
    simp only [unitPhase, PrimePhaseTorus.fourier_primePhase, Int.cast_one, one_mul,
      mul_comm Complex.I]
    have h₁ := congrFun h 1
    have h₂ := congrFun h 2
    norm_num [rootPhase, ZeroOrdinate.phase] at h₁ h₂ ⊢
    exact ⟨h₁, h₂⟩
  · intro h
    funext n
    simp [rootPhase, h]

abbrev Roots (T : ℝ) := {ρ : ℂ // ρ ∈ cutoff T}

variable {T : ℝ}

/-- The reflected cost of the original labelled sample. -/
def cost (T : ℝ) := couplingCost (fun i : Copies T => rootAmplitude i.1.1)
  (fun i => rootPhase i.1.1)

def Unique (T : ℝ) : Prop :=
  ∃! π : Coupling (Copies T), cost T π = ⨅ ν, cost T ν

theorem amplitude_one (rh : RiemannHypothesis) (T : ℝ) :
    (fun i : Copies T => rootAmplitude i.1.1) = (fun _ _ => 1) := by
  funext i n
  simp [rootAmplitude, RH_implies_on_line rh (mem_cutoff.mp i.1.property).1]

theorem unique_iff (rh : RiemannHypothesis) (T : ℝ) :
    Unique T ↔ ∀ ρ ∈ cutoff T, zeroMult ρ = 1 := by
  unfold Unique cost
  rw [amplitude_one rh T]
  change (∃! π, Optimal (fun i : Copies T => rootPhase i.1.1) π) ↔ _
  rw [unique_iff_injective]
  have hi : Function.Injective (fun i : Copies T => rootPhase i.1.1) ↔
      Function.Injective (copyOrdinate T) :=
    ⟨fun h _ _ he => h (phase_eq_iff.mpr he), fun h _ _ he => h (phase_eq_iff.mp he)⟩
  rw [hi, copyOrdinate_injective_iff]
  exact ⟨fun h ρ hρ => (h ρ hρ).2,
    fun h ρ hρ => ⟨RH_implies_on_line rh (mem_cutoff.mp hρ).1, h ρ hρ⟩⟩

/-- Eliminate one atom, at the cost of one degree in the moment data. -/
private theorem lower_degree {α : Type*} (s : Finset α) (r : α)
    (v x y : α → ℂ)
    (h : ∀ a b : ℕ, a + b < s.card + 1 →
      v r * x r ^ a * y r ^ b + ∑ i ∈ s, v i * x i ^ a * y i ^ b = 0)
    (a b : ℕ) (hab : a + b < s.card) :
    ∑ i ∈ s, v i * (x i - x r) * x i ^ a * y i ^ b = 0 := by
  have h₀ := h a b (by omega)
  have h₁ := h (a+1) b (by omega)
  calc
    _ = (∑ i ∈ s, v i * x i ^ (a+1) * y i ^ b) -
          (∑ i ∈ s, v i * x i ^ a * y i ^ b) * x r := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    _ = 0 := by
      rw [pow_succ] at h₁
      linear_combination h₁ - x r * h₀

/-- Bivariate moments of total degree strictly below the support size
determine every complex atom. No separation constant is required. -/
theorem two_site_independence {α : Type*} (x y : α → ℂ)
    (hxy : Function.Injective (fun i => (x i, y i)))
    (s : Finset α) (v : α → ℂ)
    (h : ∀ a b : ℕ, a + b < s.card → ∑ i ∈ s, v i * x i ^ a * y i ^ b = 0) :
    ∀ i ∈ s, v i = 0 := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | @insert r s hr ih =>
    simp only [Finset.sum_insert hr, Finset.card_insert_of_notMem hr] at h
    have hx := ih (fun i => v i * (x i - x r)) (lower_degree s r v x y h)
    have hy : ∀ i ∈ s, v i * (y i - y r) = 0 := by
      apply ih (fun i => v i * (y i - y r))
      intro a b hab
      have h' : ∀ a b : ℕ, a + b < s.card + 1 →
          v r * y r ^ a * x r ^ b + ∑ i ∈ s, v i * y i ^ a * x i ^ b = 0 := by
        intro c d hcd
        simpa only [mul_right_comm _ (x _ ^ d) (y _ ^ c)] using h d c (by omega)
      simpa only [mul_right_comm _ (y _ ^ b) (x _ ^ a)] using
        lower_degree s r v y x h' b a (by omega)
    have hv : ∀ i ∈ s, v i = 0 := by
      intro i hi
      by_contra hn
      have he : i = r := hxy (Prod.ext
        (sub_eq_zero.mp ((mul_eq_zero.mp (hx i hi)).resolve_left hn))
        (sub_eq_zero.mp ((mul_eq_zero.mp (hy i hi)).resolve_left hn)))
      exact hr (he ▸ hi)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa [Finset.sum_eq_zero hv] using h 0 0 (by omega)
    · exact hv i hi

def word (a b : ℕ) : ℕ := 2^a * 3^b - 1

theorem phase_word (ρ : ℂ) (a b : ℕ) :
    rootPhase ρ (word a b) = unitPhase 2 ρ.im ^ a * unitPhase 3 ρ.im ^ b := by
  have hw : ((word a b : ℕ) : ℝ) + 1 = (2 : ℝ)^a * 3^b := by
    have hpos : 0 < (2 : ℕ)^a * 3^b := by positivity
    unfold word
    exact_mod_cast (Nat.sub_add_cancel hpos)
  rw [rootPhase, hw, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  simp only [unitPhase, PrimePhaseTorus.fourier_primePhase, Int.cast_one, one_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_add, ZeroOrdinate.phase]
  congr 1
  push_cast
  ring

theorem atoms_injective (rh : RiemannHypothesis) (T : ℝ) :
    Function.Injective (fun r : Roots T => rootPhase r.val) := by
  intro i j hij
  apply Subtype.ext
  exact Complex.ext ((RH_implies_on_line rh (mem_cutoff.mp i.property).1).trans
    (RH_implies_on_line rh (mem_cutoff.mp j.property).1).symm) (phase_eq_iff.mp hij)

theorem unique_on_distinct_roots (rh : RiemannHypothesis) (T : ℝ) :
    ∃! π : Coupling (Roots T), Optimal (fun i => rootPhase i.val) π :=
  (unique_iff_injective _).mpr (atoms_injective rh T)

/-- The synthesis map uses the original unit phases at every Pareto site. -/
def synth (v : Copies T → ℂ) (n : ℕ) := ∑ i, v i * rootPhase i.1.1 n

def total (v : Copies T → ℂ) (r : Roots T) := ∑ k, v ⟨r, k⟩

theorem synth_by_root (v : Copies T → ℂ) (n : ℕ) :
    synth v n = ∑ r : Roots T, total v r * rootPhase r.1 n := by
  simp only [synth, Fintype.sum_sigma, total, Finset.sum_mul]

/-- A finite triangular set of sites suffices, even for the full Gram kernel. -/
theorem word_test (rh : RiemannHypothesis) (v : Copies T → ℂ) :
    (∀ a b : ℕ, a + b < Fintype.card (Roots T) → synth v (word a b) = 0) ↔
      ∀ r, total v r = 0 := by
  constructor
  · intro h
    have hinj : Function.Injective (fun r : Roots T =>
        (unitPhase 2 r.val.im, unitPhase 3 r.val.im)) := by
      intro i j hij
      apply atoms_injective rh T
      exact phase_eq_iff.mpr ((unitPhase_eq_iff Nat.prime_two Nat.prime_three
        (by decide) _ _).mp (Prod.mk.inj hij))
    intro r
    apply two_site_independence (fun i : Roots T => unitPhase 2 i.val.im)
      (fun i : Roots T => unitPhase 3 i.val.im) hinj Finset.univ (total v) _ r
      (Finset.mem_univ _)
    intro a b hab
    simpa only [synth_by_root, phase_word, mul_assoc] using h a b (by simpa using hab)
  · intro h a b _
    simp [synth_by_root, h]

/-- The actual complex Pareto Gram matrix on occurrences. -/
def gram (T : ℝ) : Matrix (Copies T) (Copies T) ℂ := Matrix.of fun i j =>
  ∑' n, (paretoWeight n : ℂ) * conj (rootPhase i.1.1 n) * rootPhase j.1.1 n

theorem gram_hasSum (i j : Copies T) :
    HasSum (fun n => (paretoWeight n : ℂ) * conj (rootPhase i.1.1 n) *
      rootPhase j.1.1 n) (gram T i j) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded paretoWeight_hasSum.summable
  intro n
  simp [rootPhase, abs_of_pos (paretoWeight_pos n)]

private theorem sum_series {α : Type*} (s : Finset α)
    (f : α → ℕ → ℂ) (g : α → ℂ) (h : ∀ i, HasSum (f i) (g i)) :
    HasSum (fun n => ∑ i ∈ s, f i n) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact hasSum_zero
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i).add ih

theorem gram_action (v : Copies T → ℂ) (i : Copies T) :
    HasSum (fun n => (paretoWeight n : ℂ) * conj (rootPhase i.1.1 n) * synth v n)
      ((gram T *ᵥ v) i) := by
  have hs := sum_series Finset.univ
    (fun j : Copies T => fun n => (paretoWeight n : ℂ) * conj (rootPhase i.1.1 n) *
      rootPhase j.1.1 n * v j) (fun j => gram T i j * v j)
    (fun j => (gram_hasSum i j).mul_right (v j))
  simpa only [synth, Finset.mul_sum, Matrix.mulVec, dotProduct, mul_assoc,
    mul_comm, mul_left_comm] using hs

/-- The quadratic form is a convergent positive series over all sites. -/
theorem gram_energy (v : Copies T → ℂ) :
    HasSum (fun n => paretoWeight n * ‖synth v n‖ ^ 2)
      (∑ i, conj (v i) * (gram T *ᵥ v) i).re := by
  have hs := sum_series Finset.univ
    (fun i : Copies T => fun n => conj (v i) * ((paretoWeight n : ℂ) *
      conj (rootPhase i.1.1 n) * synth v n))
    (fun i => conj (v i) * (gram T *ᵥ v) i)
    (fun i => (gram_action v i).mul_left (conj (v i)))
  have hid (n : ℕ) : (∑ i, conj (v i) * ((paretoWeight n : ℂ) *
      conj (rootPhase i.1.1 n) * synth v n)) =
        (paretoWeight n : ℂ) * (conj (synth v n) * synth v n) := by
    conv_rhs => enter [2, 1]; unfold synth; rw [map_sum]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul]
    ring
  have hcc (z : ℂ) : conj z * z = (‖z‖ ^ 2 : ℝ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hid, hcc, ← Complex.ofReal_mul] at hs
  exact Complex.reCLM.hasSum hs

theorem gram_null_iff_sites (v : Copies T → ℂ) :
    gram T *ᵥ v = 0 ↔ ∀ n, synth v n = 0 := by
  constructor
  · intro hv n
    have hs := gram_energy v
    rw [hv] at hs
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Complex.zero_re] at hs
    have hn := hs.summable.le_tsum n
      (fun k _ => mul_nonneg (paretoWeight_pos k).le (sq_nonneg _))
    rw [hs.tsum_eq] at hn
    by_contra h
    exact (mul_pos (paretoWeight_pos n) (sq_pos_of_pos (norm_pos_iff.mpr h))).not_ge hn
  · intro h
    funext i
    simpa [h] using (gram_action v i).tsum_eq.symm

/-- RH separates the distinct roots. The only null directions are centered
redistributions of coefficients between copies of the very same root. -/
theorem gram_null_iff (rh : RiemannHypothesis) (v : Copies T → ℂ) :
    gram T *ᵥ v = 0 ↔ ∀ r, total v r = 0 := by
  rw [gram_null_iff_sites]
  exact ⟨fun h => (word_test rh v).mp (fun a b _ => h _),
    fun h n => by simp [synth_by_root, h]⟩

/-- Within each root subtract the mean of its labels. -/
def project (v : Copies T → ℂ) (i : Copies T) : ℂ :=
  v i - total v i.1 / (zeroMult i.1.1 : ℂ)

theorem project_total (v : Copies T → ℂ) (r : Roots T) :
    total (project v) r = 0 := by
  have hn : (zeroMult r.1 : ℂ) ≠ 0 := by exact_mod_cast (multiplicity_pos r.property).ne'
  unfold total
  simp only [project, Finset.sum_sub_distrib]
  change total v r - (∑ _ : Fin (zeroMult r.1), total v r / (zeroMult r.1 : ℂ)) = 0
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hn, sub_self]

theorem project_fixed (rh : RiemannHypothesis) {v : Copies T → ℂ} :
    project v = v ↔ gram T *ᵥ v = 0 := by
  constructor
  · intro h
    rw [← h]
    exact (gram_null_iff rh _).mpr (project_total v)
  · intro h
    funext i
    simp [project, (gram_null_iff rh _).mp h]

/-- Both characterizing properties of the orthogonal projection on the Gram kernel. -/
theorem orthogonal_projection (rh : RiemannHypothesis) (v : Copies T → ℂ) :
    gram T *ᵥ project v = 0 ∧
    ∀ w : Copies T → ℂ, gram T *ᵥ w = 0 →
      ∑ i, conj (w i) * (v i - project v i) = 0 := by
  refine ⟨(gram_null_iff rh _).mpr (project_total v), ?_⟩
  intro w hw
  rw [Fintype.sum_sigma]
  apply Finset.sum_eq_zero
  intro r _
  simp only [project, sub_sub_cancel, ← Finset.sum_mul, ← map_sum]
  have hz := (gram_null_iff rh w).mp hw r
  unfold total at hz
  rw [hz, map_zero, zero_mul]

open scoped Classical in
def basis (i j : Copies T) : ℂ := if i = j then 1 else 0

def diag (i : Copies T) : ℝ := (project (basis i) i).re

theorem basis_total (i : Copies T) : total (basis i) i.1 = 1 := by
  classical
  rcases i with ⟨r,k⟩
  simp [total, basis]

theorem diag_eq (i : Copies T) :
    diag i = 1 - 1 / (zeroMult i.1.1 : ℝ) := by
  have h : project (basis i) i = ((1 - 1 / (zeroMult i.1.1 : ℝ) : ℝ) : ℂ) := by
    rw [project, basis_total]
    simp [basis]
  rw [diag, h, Complex.ofReal_re]

/-- Recover the analytic multiplicity from one diagonal entry. -/
theorem gram_multiplicity (i : Copies T) :
    (zeroMult i.1.1 : ℝ) = 1 / (1 - diag i) := by
  rw [diag_eq, sub_sub_cancel, one_div, one_div, inv_inv]

theorem diag_lt_half (i : Copies T) :
    diag i < 1 / 2 ↔ zeroMult i.1.1 = 1 := by
  rw [diag_eq]
  have hm := multiplicity_pos i.1.property
  constructor
  · intro h
    have hlt : (zeroMult i.1.1 : ℝ) < 2 := by
      have hh : 1 / 2 < 1 / (zeroMult i.1.1 : ℝ) := by linarith
      by_contra! htwo
      exact hh.not_ge (one_div_le_one_div_of_le (by norm_num) htwo)
    have h' : zeroMult i.1.1 < 2 := by exact_mod_cast hlt
    omega
  · intro he
    norm_num [he]

theorem unique_iff_diagonal (rh : RiemannHypothesis) (T : ℝ) :
    Unique T ↔ ∀ i : Copies T, diag i < 1 / 2 := by
  rw [unique_iff rh]
  constructor
  · exact fun h i => (diag_lt_half i).mpr (h _ i.1.property)
  · intro h ρ hρ
    let i : Copies T := ⟨⟨ρ, hρ⟩, ⟨0, multiplicity_pos hρ⟩⟩
    exact (diag_lt_half i).mp (h i)

/-- The trace counts the number of redundant labels exactly. -/
theorem trace_eq (T : ℝ) :
    ∑ i : Copies T, diag i = (Ncount 0 T : ℝ) - Fintype.card (Roots T) := by
  rw [← card_copies]
  simp only [diag_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  congr 1
  rw [Fintype.sum_sigma]
  have he (r : Roots T) : (∑ _k : Fin (zeroMult r.1), (1 : ℝ) / zeroMult r.1) = 1 := by
    have hn : (zeroMult r.1 : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos r.property).ne'
    simp [hn]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

theorem unique_iff_trace (rh : RiemannHypothesis) (T : ℝ) :
    Unique T ↔ ∑ i : Copies T, diag i < 1 := by
  rw [unique_iff rh]
  constructor
  · intro h
    have he (i : Copies T) : diag i = 0 := by simp [diag_eq, h _ i.1.property]
    simp [he]
  · intro h ρ hρ
    rw [trace_eq, ← card_copies, Fintype.card_sigma] at h
    have hle : (∑ r : Roots T, Fintype.card (Fin (zeroMult r.val))) ≤
        Fintype.card (Roots T) := by
      have hh := sub_lt_iff_lt_add.mp h
      have hn : (∑ r : Roots T, Fintype.card (Fin (zeroMult r.val))) <
          1 + Fintype.card (Roots T) := by exact_mod_cast hh
      omega
    by_contra hn
    have hlt : (∑ _ : Roots T, 1) <
        ∑ r : Roots T, Fintype.card (Fin (zeroMult r.val)) := by
      apply Finset.sum_lt_sum
      · intro r _
        rw [Fintype.card_fin]
        exact multiplicity_pos r.property
      · refine ⟨⟨ρ, hρ⟩, Finset.mem_univ _, ?_⟩
        rw [Fintype.card_fin]
        change 1 < zeroMult ρ
        have := multiplicity_pos hρ
        omega
    exact hle.not_gt (by simpa using hlt)

theorem unique_iff_curvature (rh : RiemannHypothesis) (T : ℝ) :
    Unique T ↔ ∀ ρ ∈ cutoff T, 0 < deriv (deriv ZeroCurvature.density) ρ.im := by
  rw [unique_iff rh]
  exact forall_congr' fun ρ => forall_congr' fun hρ =>
    ZeroCurvature.simple_iff_positive rh (mem_cutoff.mp hρ).1

/-- A cofinal test suffices, including for zeros below the real axis. -/
theorem cofinal_unique_iff_simple (rh : RiemannHypothesis) :
    (∃ᶠ T : ℝ in atTop, Unique T) ↔
      ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  rw [frequently_atTop]
  constructor
  · intro h
    have hall : ∀ H, ∀ ρ ∈ cutoff H, ρ.re = 1 / 2 ∧ zeroMult ρ = 1 := by
      intro H ρ hρ
      obtain ⟨T,hHT,hu⟩ := h H
      obtain ⟨hz,hp,hle⟩ := mem_cutoff.mp hρ
      exact ⟨RH_implies_on_line rh hz, (unique_iff rh T).mp hu ρ
        (mem_cutoff.mpr ⟨hz,hp,hle.trans hHT⟩)⟩
    exact (MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global.mp hall).2
  · intro h H
    exact ⟨H, le_rfl, (unique_iff rh H).mpr fun ρ hρ => h ρ (mem_cutoff.mp hρ).1⟩

theorem cofinal_trace_iff_simple (rh : RiemannHypothesis) :
    (∃ᶠ T : ℝ in atTop, ∑ i : Copies T, diag i < 1) ↔
      ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  rw [← cofinal_unique_iff_simple rh]
  exact frequently_congr (Eventually.of_forall fun T => (unique_iff_trace rh T).symm)

end RiemannResearch.RH.Pareto.GramTransport
