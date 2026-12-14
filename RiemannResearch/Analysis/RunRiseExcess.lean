import RiemannResearch.Analysis.RunRiseSaving
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunIncrementBudget
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunTwoPositions
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Second-order savings in the upward prime-jump tests

Subtract the asymptotic linear part of the saving. Below any fixed
ceiling, only finitely many zero ordinates can contribute. Eventually
only zeros on the right edge can do so. This determines the strict
endpoint for the prescribed progressions, including the equality case.
-/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

/-- Exact height contribution to the saving. -/
def riseIntercept (z : ℂ) : ℝ := (z.im^2 + 1/4 - z.re^2)/4

/-- Saving beyond the asymptotic linear term. -/
def riseExcess (j : ℕ) : ℝ :=
  riseSaving j - (1/2 - maximalDisplacement) * j

theorem savingLine_centered (z : ℂ) (j : ℕ) :
    savingLine z j - (1/2 - maximalDisplacement) * j =
      (maximalDisplacement - (z.re - 1/2)) * j + riseIntercept z := by
  unfold savingLine riseIntercept
  ring

/-- The verified even grid gives a strict intercept floor for every
nonnegative modal rate, whether or not the mode maximizes. -/
theorem riseIntercept_gt_of_nonneg_rate {j : ℕ} (hj : 4 ≤ j) {z : ℂ} (hz : z ∈ modes j)
    (h : 0 ≤ rate j z) : 1012174/10000 < riseIntercept z := by
  have hδ := h.trans_lt (rate_lt hj hz)
  obtain ⟨hx,hi,_⟩ := mem_cutoff.mp hz
  have hγ : 1007 / 50 ≤ z.im := by
    by_contra! hlt
    rw [checkedBelow_evenGrid z hx hi hlt, sub_self] at hδ
    exact lt_irrefl _ hδ
  have hi' : 1012174/10000 < riseIntercept z := by
    obtain ⟨_,hl,hr⟩ := hx
    unfold riseIntercept
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1007/50) hγ 2,
      mul_pos (sub_pos.mpr hr) (show 0 < 1 + z.re by positivity)]
  exact hi'

/-- The even grid gives a simultaneous saving relative to the actual
displacement at every slope. Clipping at zero keeps the exponent legal. -/
theorem rate_lt_clipped {j : ℕ} (hj : 4 ≤ j) {z : ℂ} (hz : z ∈ modes j) :
    rate j z < max 0 (maximalDisplacement - (1012174/10000) / (j : ℝ)) := by
  rcases lt_or_ge (rate j z) 0 with h | h
  · exact h.trans_le (le_max_left _ _)
  have hi' := riseIntercept_gt_of_nonneg_rate hj hz h
  have hd := (le_abs_self _).trans (displacement_le_maximal hz)
  have hp : 0 < j := by omega
  have hp' : 0 < (j : ℝ) := by positivity
  apply lt_of_lt_of_le _ (le_max_right _ _)
  rw [lt_sub_comm, div_lt_iff₀ hp']
  linarith only [hi', savingLine_centered z j, savingLine_eq z hp,
    mul_nonneg (sub_nonneg.mpr hd) hp'.le]

theorem sparseRises_clipped {j : ℕ} (hj : 4 ≤ j) :
    SparseRises j (max 0 (maximalDisplacement - (1012174/10000) / (j : ℝ))) :=
  (sparse_rises_iff_rates hj (le_max_left _ _)).mpr fun _ hz => rate_lt_clipped hj hz

theorem expBandPairs_clipped {M : ℕ} (hM : 4 ≤ M) :
    expBandPairs (max 0 (maximalDisplacement - (1012174/10000) / (M:ℝ)^2)) M =
      Finset.Icc M (M^2) := by
  apply expBandPairs_full (le_max_left _ _) hM
  intro j hj z hz
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
  have hp : 0 < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  refine (rate_lt_clipped (hM.trans hl) hz).trans_le (max_le_max le_rfl (sub_le_sub_left ?_ _))
  exact div_le_div_of_nonneg_left (by norm_num) hp (by exact_mod_cast hu)

theorem riseExcess_le_intercept {j : ℕ} (hj : 4 ≤ j) {T : ℝ} {z : ℂ}
    (hz : z ∈ cutoff T) (he : z.re - 1/2 = maximalDisplacement) :
    riseExcess j ≤ riseIntercept z := by
  have h := savingLine_centered z j
  rw [he,sub_self,zero_mul,zero_add] at h
  unfold riseExcess
  linarith only [riseSaving_le_line hj hz,h]

private theorem low_nonedge (T A : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ z ∈ cutoff T, z.re - 1/2 ≠ maximalDisplacement →
      A < (maximalDisplacement - (z.re - 1/2)) * j + riseIntercept z := by
  classical
  have aux (S : Finset ℂ) (hS : S ⊆ cutoff T) :
      ∀ᶠ j : ℕ in atTop, ∀ z ∈ S, z.re - 1/2 ≠ maximalDisplacement →
        A < (maximalDisplacement - (z.re - 1/2)) * j + riseIntercept z := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert z S _ ih =>
      have hs := ih (fun _ hw => hS (Finset.mem_insert_of_mem hw))
      by_cases he : z.re - 1/2 = maximalDisplacement
      · filter_upwards [hs] with j hj
        intro w hw hn
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact (hn he).elim
        · exact hj w hw hn
      have hz := hS (Finset.mem_insert_self z S)
      have hd := lt_of_le_of_ne ((le_abs_self _).trans (displacement_le_maximal hz)) he
      have ht : Tendsto (fun j : ℕ => (maximalDisplacement - (z.re - 1/2)) * (j : ℝ))
          atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hd)
      filter_upwards [hs, ht.eventually (eventually_gt_atTop (A - riseIntercept z))] with j hj h
      intro w hw hn
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact sub_lt_iff_lt_add.mp h
      · exact hj w hw hn
  exact aux _ (Finset.Subset.refl _)

/-- Under any fixed ceiling, the excess is eventually realized by a
rightmost zero from a fixed finite height window. -/
theorem riseExcess_localize (hd : 0 < maximalDisplacement) (A : ℝ) :
    ∀ᶠ j : ℕ in atTop, riseExcess j ≤ A →
      ∃ z ∈ cutoff (|A|+4), z.re - 1/2 = maximalDisplacement ∧
        riseExcess j = riseIntercept z := by
  let T := |A| + 4
  have ht : Tendsto (fun j : ℕ => maximalDisplacement * (j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hd
  filter_upwards [low_nonedge T A, ht.eventually (eventually_gt_atTop A)] with j hl hj
  intro ha
  unfold riseExcess at ha
  rcases riseSaving_attained j with he | ⟨z,hz,he⟩
  · change A < maximalDisplacement * (j : ℝ) at hj
    linarith
  rw [he,savingLine_centered] at ha
  obtain ⟨hx,hi,_⟩ := mem_cutoff.mp hz
  have hT : z.im ≤ T := by
    by_contra! h
    have hs := pow_le_pow_left₀ (by unfold T; positivity : 0 ≤ T) h.le 2
    have hb := (le_abs_self _).trans (displacement_le_maximal hz)
    obtain ⟨_,h₀,h₁⟩ := hx
    unfold T at hs
    unfold riseIntercept at ha
    nlinarith only [ha,hs,le_abs_self A,abs_nonneg A,sq_nonneg |A|,
      mul_nonneg (sub_nonneg.mpr hb) (Nat.cast_nonneg (α := ℝ) j),
      mul_nonneg (sub_nonneg.mpr h₁.le) (show 0 ≤ 1 + z.re by linarith)]
  have hz' : z ∈ cutoff T := mem_cutoff.mpr ⟨hx,hi,hT⟩
  have hδ : z.re - 1/2 = maximalDisplacement := by
    by_contra hn
    exact (hl z hz' hn).not_ge ha
  refine ⟨z,hz',hδ,?_⟩
  unfold riseExcess
  rw [he,savingLine_centered,hδ,sub_self,zero_mul,zero_add]

/-- Attainment forces exact eventual affinity. The intercept is the
smallest among all positive-ordinate zeros on the right edge. -/
theorem riseExcess_stabilizes (hd : 0 < maximalDisplacement) {T : ℝ} {z : ℂ}
    (hz : z ∈ cutoff T) (he : z.re - 1/2 = maximalDisplacement) :
    ∃ w ∈ cutoff (|riseIntercept z|+4), w.re - 1/2 = maximalDisplacement ∧
      (∀ U : ℝ, ∀ y ∈ cutoff U, y.re - 1/2 = maximalDisplacement →
        riseIntercept w ≤ riseIntercept y) ∧
      ∀ᶠ j : ℕ in atTop, riseExcess j = riseIntercept w := by
  have ht := (eventually_ge_atTop (4 : ℕ)).and (riseExcess_localize hd (riseIntercept z))
  obtain ⟨i,hi,hl⟩ := ht.exists
  obtain ⟨w,hw,hwe,hwi⟩ := hl (riseExcess_le_intercept hi hz he)
  have hmin (U : ℝ) (y : ℂ) (hy : y ∈ cutoff U) (hye : y.re - 1/2 = maximalDisplacement) :
      riseIntercept w ≤ riseIntercept y :=
    hwi.symm.trans_le (riseExcess_le_intercept hi hy hye)
  refine ⟨w,hw,hwe,hmin,?_⟩
  filter_upwards [ht] with j hj
  obtain ⟨y,hy,hye,hyj⟩ := hj.2 (riseExcess_le_intercept hj.1 hz he)
  exact le_antisymm (riseExcess_le_intercept hj.1 hw hwe) ((hmin _ y hy hye).trans_eq hyj.symm)

/-- Without a rightmost zero the second-order saving itself diverges. -/
theorem riseExcess_atTop (hd : 0 < maximalDisplacement)
    (hn : ∀ T : ℝ, ∀ z ∈ cutoff T, z.re - 1/2 ≠ maximalDisplacement) :
    Tendsto riseExcess atTop atTop := by
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [riseExcess_localize hd A] with j hj
  by_contra! h
  obtain ⟨z,hz,he,_⟩ := hj h.le
  exact hn _ z hz he

/-- For positive displacement, a finite test decides the eventual
prescribed sparse upward jumps at exponent D - A/j. Equality fails. -/
theorem sparseRises_edge_iff (hd : 0 < maximalDisplacement) (A : ℝ) :
    ∀ᶠ j : ℕ in atTop, SparseRises j (maximalDisplacement - A / j) ↔
      ∀ z ∈ cutoff (|A|+4), z.re - 1/2 = maximalDisplacement → A < riseIntercept z := by
  have ht : Tendsto (fun j : ℕ => maximalDisplacement * (j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hd
  filter_upwards [eventually_ge_atTop (4 : ℕ), ht.eventually (eventually_gt_atTop A),
    riseExcess_localize hd A] with j hj ha hl
  change A < maximalDisplacement * (j : ℝ) at ha
  let B := (1/2 - maximalDisplacement) * j + A
  have hb : B < (j : ℝ) / 2 := by unfold B; linarith
  have hp : 0 < j := by omega
  have he : maximalDisplacement - A / j = 1/2 - B / j := by
    unfold B
    field_simp
    <;> ring
  have htest := sparseRises_iff_lt_saving hj (A := B)
  rw [and_iff_right hb] at htest
  rw [he,htest]
  have he' : B < riseSaving j ↔ A < riseExcess j := by
    unfold B riseExcess
    constructor <;> intro h <;> linarith
  rw [he']
  constructor
  · exact fun h _ hz hz' => h.trans_le (riseExcess_le_intercept hj hz hz')
  · intro h
    by_contra! hn
    obtain ⟨z,hz,hδ,heq⟩ := hl hn
    exact (h z hz hδ).not_ge (heq.symm.trans_le hn)

#print axioms sparseRises_clipped
#print axioms expBandPairs_clipped
#print axioms riseExcess_stabilizes
#print axioms riseExcess_atTop
#print axioms sparseRises_edge_iff

end RiemannResearch.Analysis.PrimeRuns
