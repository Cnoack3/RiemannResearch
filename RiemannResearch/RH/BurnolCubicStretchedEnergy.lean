import RiemannResearch.RH.BurnolCubicRowTruncation
import RiemannResearch.RH.CanonicalMobiusStretchedEnergy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Stretched-exponential bounds for the cubic Möbius trial

The complete single-row Mertens estimate transfers to the actual cubic
average and to the absolute Gram sum of a prescribed band of row cutoffs.
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
open RiemannResearch.RH.Pareto RiemannResearch.Analysis

/-- Convexity of the squared norm for the actual cutoff distribution. -/
theorem complete_error_le_row_average {N : ℕ} (hN : 0 < N) :
    ‖hilbertOne-trial N‖^2 ≤ ∑ y ∈ rowCutoffs N,
      rowMass N y * ‖hilbertOne-canonicalMobiusHilbert y‖^2 := by
  have hs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (rowCutoffs N)
    (r := fun y => ‖weightedResidual N y‖) (f := rowMass N)
    (g := fun y => rowMass N y * ‖hilbertOne-canonicalMobiusHilbert y‖^2)
    (fun y hy => rowMass_nonneg hN hy)
    (fun y hy => mul_nonneg (rowMass_nonneg hN hy) (sq_nonneg _)) (by
      intro y hy
      rw [weightedResidual,norm_smul,Real.norm_eq_abs,abs_of_nonneg (rowMass_nonneg hN hy)]
      exact le_of_eq (by ring))
  rw [sum_rowMass hN,one_mul] at hs
  rw [← sum_weightedResidual hN]
  exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
    (norm_sum_le ..)).trans hs

/-- The profile used by the repository's unconditional Mertens estimate. -/
def cubicMertensProfile (N : ℕ) : ℝ :=
  logProductPower (1/11) (6+Real.log (N:ℝ))

private theorem profile_mono {N y : ℕ} (hN : 0 < N) (hy : N ≤ y) :
    cubicMertensProfile N ≤ cubicMertensProfile y := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hry : (N:ℝ) ≤ y := by exact_mod_cast hy
  apply logProductPower_mono (1/11) (by norm_num)
  · linarith [Real.log_nonneg h1]
  · linarith only [Real.log_le_log (Nat.cast_pos.mpr hN) hry]

private theorem cutoff_index_ge {N y : ℕ} (hy : y ∈ rowCutoffs N) : N ≤ y := by
  rcases Finset.mem_insert.mp hy with rfl | hy
  · cases N <;> nlinarith
  · exact (Finset.mem_Ico.mp hy).1

/-- The full squared error has an explicit sublinear arithmetic rate. The
same constants permit a deterministic bound at every row-separation width. -/
theorem cubic_stretched_energy_and_band :
    ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ‖hilbertOne-trial N‖^2 ≤ 8 + 2*C*(N:ℝ)*Real.exp (-a*cubicMertensProfile N) ∧
      ∀ h : ℕ, bandMass N h ≤ ((2*h+1:ℕ):ℝ) *
        (16/(N:ℝ)+2*C*Real.exp (-a*cubicMertensProfile N)) := by
  obtain ⟨a,ha,C,hC,hr⟩ := canonicalMobiusResidual_eventual_stretched_energy
  obtain ⟨L,hL⟩ := eventually_atTop.mp hr
  refine ⟨a,ha,C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (max L 1)] with N hN
  have hN1 : 0 < N := (le_max_right L 1).trans hN
  have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr hN1
  let E := C*Real.exp (-a*cubicMertensProfile N)
  have hE : 0 ≤ E := mul_nonneg hC (Real.exp_pos _).le
  have hrow (y : ℕ) (hy : y ∈ rowCutoffs N) :
      ‖hilbertOne-canonicalMobiusHilbert y‖^2 ≤ 8+E*(y:ℝ) := by
    have hNy := cutoff_index_ge hy
    have hraw := hL y (((le_max_left L 1).trans hN).trans hNy)
    have hexp := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (profile_mono hN1 hNy) (neg_nonpos.mpr ha.le))
    change ‖hilbertOne-canonicalMobiusHilbert y‖^2 ≤
      8 + C*(y:ℝ)*Real.exp (-a*cubicMertensProfile y) at hraw
    dsimp only [E]
    linarith only [hraw,mul_le_mul_of_nonneg_left hexp (mul_nonneg hC (Nat.cast_nonneg y))]
  constructor
  · have hnn : N ≤ N^2 := by cases N <;> nlinarith
    have hm : (∑ y ∈ rowCutoffs N, rowMass N y * (y:ℝ)) ≤ 2*(N:ℝ) := by
      change (∑ y ∈ upperRows N N, rowMass N y * (y:ℝ)) ≤ _
      rw [upper_first_moment hN1 hnn]
      apply (sub_le_self _ (by positivity)).trans
      apply (div_le_iff₀ (by positivity)).mpr
      ring_nf <;> rfl
    have hv := (complete_error_le_row_average hN1).trans (Finset.sum_le_sum
      (fun y hy => mul_le_mul_of_nonneg_left (hrow y hy) (rowMass_nonneg hN1 hy)))
    have heq : (∑ y ∈ rowCutoffs N, rowMass N y * (8+E*(y:ℝ))) =
        8+E*(∑ y ∈ rowCutoffs N, rowMass N y * (y:ℝ)) := by
      simp_rw [show ∀ y : ℕ, rowMass N y * (8+E*(y:ℝ)) =
        rowMass N y * 8 + E*(rowMass N y*(y:ℝ)) by intro y; ring]
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,sum_rowMass hN1,one_mul]
    rw [heq] at hv
    change ‖hilbertOne-trial N‖^2 ≤ 8+2*C*(N:ℝ)*Real.exp (-a*cubicMertensProfile N)
    have hh := mul_le_mul_of_nonneg_left hm hE
    dsimp only [E] at hh hv
    linarith only [hv,hh]
  · have hδ : 0 ≤ 8/(N:ℝ)+E := add_nonneg (div_nonneg (by norm_num) hNr.le) hE
    have hd := diagonalEnergy_le hN1 hδ
      (fun y hy => by
        have hNy : (N:ℝ) ≤ y := by exact_mod_cast cutoff_index_ge hy
        have h8 : (8:ℝ) ≤ (8/(N:ℝ))*(y:ℝ) := by
          have hb := mul_le_mul_of_nonneg_left hNy (show 0 ≤ 8/(N:ℝ) by positivity)
          simpa only [div_mul_cancel₀ _ hNr.ne'] using hb
        linarith only [hrow y hy,h8])
    intro h
    apply (bandMass_le N h).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    dsimp only [E] at hd
    exact hd.trans_eq (by ring)

#print axioms cubic_stretched_energy_and_band
end RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
