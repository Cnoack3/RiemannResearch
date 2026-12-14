import RiemannResearch.Analysis.RunTwoPositions
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The saving in the exponential allowance for upward prime jumps

At slope j the exponent is 1/2 - A/j. The strict positive-exponent
test has a finite threshold in A. Each positive-ordinate zero gives
an affine upper bound on the threshold, including zeros outside the
current cutoff. The slopes of the supporting lines control successive
differences. Finite low zeros and the quadratic height term together
force the threshold to grow without bound.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

/-- The contribution from one zero after clearing the slope denominator. -/
def savingLine (z : ℂ) (j : ℕ) : ℝ :=
  (1 - z.re) * j + (z.im ^ 2 + 1/4 - z.re ^ 2) / 4

theorem savingLine_eq (z : ℂ) {j : ℕ} (hj : 0 < j) :
    savingLine z j = (1/2 - rate j z) * j := by
  unfold savingLine rate
  field_simp
  <;> ring

private def savingValues (j : ℕ) : Finset ℝ :=
  insert ((j : ℝ) / 2) ((modes j).image fun z => savingLine z j)

/-- Upper endpoint for savings with strictly positive allowance exponent. -/
def riseSaving (j : ℕ) : ℝ :=
  (savingValues j).min' ⟨_, Finset.mem_insert_self _ _⟩

theorem riseSaving_cap (j : ℕ) : riseSaving j ≤ (j : ℝ) / 2 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem riseSaving_attained (j : ℕ) :
    riseSaving j = (j : ℝ) / 2 ∨ ∃ z ∈ modes j, riseSaving j = savingLine z j := by
  have h : riseSaving j ∈ savingValues j := Finset.min'_mem _ _
  rcases Finset.mem_insert.mp h with he | hm
  · exact Or.inl he
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hm
  exact Or.inr ⟨z,hz,he.symm⟩

/-- A zero outside the finite cutoff contributes a line above the cap. -/
theorem riseSaving_le_line {j : ℕ} (hj : 4 ≤ j) {T : ℝ} {z : ℂ} (hz : z ∈ cutoff T) :
    riseSaving j ≤ savingLine z j := by
  by_cases hm : z ∈ modes j
  · exact Finset.min'_le (savingValues j) _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨z,hm,rfl⟩))
  obtain ⟨hzero,hi,_⟩ := mem_cutoff.mp hz
  have ht : 2 * (j : ℝ) < z.im := lt_of_not_ge fun h =>
    hm (mem_cutoff.mpr ⟨hzero,hi,h⟩)
  obtain ⟨_,hl,hu⟩ := hzero
  have hj' : (4 : ℝ) ≤ j := by exact_mod_cast hj
  apply (riseSaving_cap j).trans
  unfold savingLine
  nlinarith [mul_nonneg (sub_nonneg.mpr hu.le) (Nat.cast_nonneg (α := ℝ) j),
    mul_nonneg (sub_nonneg.mpr hu.le) (show 0 ≤ 1 + z.re by linarith),
    mul_pos (sub_pos.mpr ht) (show 0 < z.im + 2 * (j : ℝ) by linarith)]

/-- The prime-only test determines the whole open interval below the endpoint. -/
theorem sparseRises_iff_lt_saving {j : ℕ} (hj : 4 ≤ j) {A : ℝ} :
    (A < (j : ℝ) / 2 ∧ SparseRises j (1/2 - A / j)) ↔ A < riseSaving j := by
  have hp : 0 < j := by omega
  have hp' : 0 < (j : ℝ) := by positivity
  have pos (ha : A < (j : ℝ) / 2) : 0 ≤ 1/2 - A / j := by
    rw [sub_nonneg, div_le_iff₀ hp']
    linarith
  have conv (z : ℂ) : rate j z < 1/2 - A / j ↔ A < savingLine z j := by
    rw [savingLine_eq z hp, lt_sub_comm, div_lt_iff₀ hp']
  constructor
  · rintro ⟨ha,h⟩
    rcases riseSaving_attained j with he | ⟨z,hz,he⟩
    · exact ha.trans_eq he.symm
    · rw [he]
      exact (conv z).mp ((sparse_rises_iff_rates hj (pos ha)).mp h z hz)
  · intro h
    have ha := h.trans_le (riseSaving_cap j)
    refine ⟨ha,(sparse_rises_iff_rates hj (pos ha)).mpr ?_⟩
    exact fun z hz => (conv z).mpr (h.trans_le (riseSaving_le_line hj hz))

/-- A supporting line at every slope, with slope at least 1/2 - D
and nonnegative intercept. -/
theorem riseSaving_support {j : ℕ} (hj : 4 ≤ j) :
    ∃ p q : ℝ, 1/2 - maximalDisplacement ≤ p ∧ 0 ≤ q ∧
      riseSaving j = p * j + q ∧ ∀ i : ℕ, 4 ≤ i → riseSaving i ≤ p * i + q := by
  rcases riseSaving_attained j with he | ⟨z,hz,he⟩
  · refine ⟨1/2,0,by linarith [maximalDisplacement_nonneg],le_rfl,by linarith,?_⟩
    intro i _
    linarith [riseSaving_cap i]
  · refine ⟨1-z.re,(z.im ^ 2 + 1/4 - z.re ^ 2) / 4,?_,?_,he,?_⟩
    · linarith only [(le_abs_self _).trans (displacement_le_maximal hz)]
    · have h := rate_lt hj hz
      rw [← sub_pos] at h
      have hm := mul_pos h (show 0 < (j : ℝ) by exact_mod_cast (by omega : 0 < j))
      have hl := savingLine_eq z (by omega : 0 < j)
      unfold savingLine at hl
      linarith only [hm,hl]
    · exact fun i hi => riseSaving_le_line hi hz

theorem riseSaving_concave {j : ℕ} (hj : 4 ≤ j) :
    riseSaving (j+2) - riseSaving (j+1) ≤ riseSaving (j+1) - riseSaving j := by
  obtain ⟨p,q,_,_,he,h⟩ := riseSaving_support (show 4 ≤ j+1 by omega)
  have h₁ := h j hj
  have h₂ := h (j+2) (by omega)
  push_cast at he h₂
  linarith

theorem riseSaving_gain_bounds {j : ℕ} (hj : 4 ≤ j) :
    1/2 - maximalDisplacement ≤ riseSaving (j+1) - riseSaving j ∧
    riseSaving (j+1) - riseSaving j ≤ riseSaving j / (j : ℝ) := by
  constructor
  · obtain ⟨p,q,hp,_,he,h⟩ := riseSaving_support (show 4 ≤ j+1 by omega)
    push_cast at he
    linarith only [he,h j hj,hp]
  · obtain ⟨p,q,_,hq,he,h⟩ := riseSaving_support hj
    have h₁ := h (j+1) (by omega)
    push_cast at h₁
    apply le_trans (show riseSaving (j+1) - riseSaving j ≤ p by linarith)
    rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < j) : 0 < (j : ℝ))]
    linarith

theorem riseSaving_ratio_limit :
    Tendsto (fun j : ℕ => riseSaving j / (j : ℝ)) atTop
      (𝓝 (1/2 - maximalDisplacement)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with j hj
    exact ha.trans_le ((riseSaving_gain_bounds hj).1.trans (riseSaving_gain_bounds hj).2)
  · intro a ha
    by_cases h : 1/2 < a
    · filter_upwards [eventually_ge_atTop (4 : ℕ)] with j hj
      rw [div_lt_iff₀ (by exact_mod_cast (by omega : 0 < j) : 0 < (j : ℝ))]
      have := mul_lt_mul_of_pos_right h (show 0 < (j : ℝ) by exact_mod_cast (by omega : 0 < j))
      linarith [riseSaving_cap j]
    obtain ⟨i,hi,d,hd,⟨z,hz⟩,_⟩ := leading_above (show 0 ≤ 1/2-a by linarith)
      (by linarith : 1/2-a < maximalDisplacement)
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
    have hg := (hd.trans_eq he.symm).trans (rate_lt hi hm)
    filter_upwards [eventually_ge_atTop (4 : ℕ), fixed_mode_above hm hg] with j hj hh
    have hp : 0 < j := by omega
    have hp' : 0 < (j : ℝ) := by positivity
    rw [div_lt_iff₀ hp']
    apply (riseSaving_le_line hj hm).trans_lt
    rw [savingLine_eq z hp]
    exact mul_lt_mul_of_pos_right (by linarith only [hh.2]) hp'

theorem riseSaving_gain_limit :
    Tendsto (fun j : ℕ => riseSaving (j+1) - riseSaving j) atTop
      (𝓝 (1/2 - maximalDisplacement)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    riseSaving_ratio_limit ?_ ?_
  · filter_upwards [eventually_ge_atTop (4 : ℕ)] with j hj using (riseSaving_gain_bounds hj).1
  · filter_upwards [eventually_ge_atTop (4 : ℕ)] with j hj using (riseSaving_gain_bounds hj).2

private theorem low_lines (T A : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ z ∈ cutoff T, A < savingLine z j := by
  classical
  have aux (S : Finset ℂ) (hS : S ⊆ cutoff T) :
      ∀ᶠ j : ℕ in atTop, ∀ z ∈ S, A < savingLine z j := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert z S _ ih =>
      have hz := hS (Finset.mem_insert_self z S)
      have hu := (mem_cutoff.mp hz).1.2.2
      have ht : Tendsto (fun j : ℕ => (1-z.re) * (j : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hu)
      filter_upwards [ih (fun _ hw => hS (Finset.mem_insert_of_mem hw)),
        ht.eventually (eventually_gt_atTop (A - (z.im^2+1/4-z.re^2)/4))] with j hj h
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact sub_lt_iff_lt_add.mp h
      · exact hj w hw
  exact aux _ (Finset.Subset.refl _)

/-- Unbounded savings even if zeros approach the line Re s = 1.
No quantitative zero-free region is needed. -/
theorem riseSaving_atTop : Tendsto riseSaving atTop atTop := by
  refine tendsto_atTop.2 fun A => ?_
  let T := |A| + 4
  filter_upwards [low_lines T A, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*A)]
    with j hl hj
  rcases riseSaving_attained j with he | ⟨z,hz,he⟩
  · linarith
  rw [he]
  obtain ⟨hzero,hpos,_⟩ := mem_cutoff.mp hz
  rcases le_or_gt z.im T with h | h
  · exact (hl z (mem_cutoff.mpr ⟨hzero,hpos,h⟩)).le
  obtain ⟨_,h₀,h₁⟩ := hzero
  have hs := pow_le_pow_left₀ (by unfold T; positivity : 0 ≤ T) h.le 2
  unfold T at hs
  unfold savingLine
  nlinarith only [hs, le_abs_self A, abs_nonneg A, sq_nonneg |A|,
    mul_nonneg (sub_nonneg.mpr h₁.le) (Nat.cast_nonneg (α := ℝ) j),
    mul_nonneg (sub_nonneg.mpr h₁.le) (show 0 ≤ 1 + z.re by linarith)]

/-- Every fixed saving works eventually for the prescribed prime tests. -/
theorem sparseRises_fixed_saving (A : ℝ) :
    ∀ᶠ j : ℕ in atTop, SparseRises j (1/2 - A / j) := by
  filter_upwards [eventually_ge_atTop (4 : ℕ), riseSaving_atTop.eventually
    (eventually_gt_atTop A)] with j hj h
  exact ((sparseRises_iff_lt_saving hj).mpr h).2

/-- The largest slope determines sufficiency for the entire band. -/
theorem expBandPairs_of_saving {M : ℕ} (hM : 4 ≤ M) {A : ℝ}
    (h : A < riseSaving (M^2)) :
    expBandPairs (1/2 - A / (M : ℝ)^2) M = Finset.Icc M (M^2) := by
  have hM₂ : 4 ≤ M^2 := by nlinarith
  have hMp : 0 < M := by omega
  have hpos : 0 < (M : ℝ)^2 := by positivity
  obtain ⟨ha,hs⟩ := (sparseRises_iff_lt_saving hM₂).mpr h
  rw [Nat.cast_pow] at ha hs
  have hu : 0 ≤ 1/2 - A / (M : ℝ)^2 := by
    rw [sub_nonneg,div_le_iff₀ hpos]
    linarith
  apply expBandPairs_full hu hM
  intro j hj z hz
  obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hj
  have hz' : z ∈ modes (M^2) := by
    obtain ⟨hx,hi,ht⟩ := mem_cutoff.mp hz
    exact mem_cutoff.mpr ⟨hx,hi,ht.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by norm_num))⟩
  apply lt_of_le_of_lt _ ((sparse_rises_iff_rates hM₂ hu).mp hs z hz')
  have hn := rate_lt (hM.trans hl) hz
  unfold rate at hn ⊢
  have hp : 0 < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hn' : z.re^2-z.im^2-1/4 < 0 := by
    have hneg : (z.re^2-z.im^2-1/4) / (4*(j:ℝ)) < 0 := by linarith only [hn]
    rw [div_lt_iff₀ (by positivity)] at hneg
    simpa using hneg
  apply add_le_add_right
  have hM₂p : 0 < M^2 := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh)
    (by norm_num)) hn'.le

theorem expBandPairs_fixed_saving (A : ℝ) :
    ∀ᶠ M : ℕ in atTop, expBandPairs (1/2 - A / (M : ℝ)^2) M = Finset.Icc M (M^2) := by
  have ht : Tendsto (fun M : ℕ => M^2) atTop atTop :=
    tendsto_atTop_mono (fun M => by nlinarith : ∀ M : ℕ, M ≤ M^2) tendsto_id
  filter_upwards [eventually_ge_atTop (4 : ℕ),
    (riseSaving_atTop.comp ht).eventually (eventually_gt_atTop A)] with M hM h
  exact expBandPairs_of_saving hM h

#print axioms sparseRises_iff_lt_saving
#print axioms riseSaving_concave
#print axioms riseSaving_gain_limit
#print axioms riseSaving_atTop
#print axioms expBandPairs_fixed_saving

end RiemannResearch.Analysis.PrimeRuns
