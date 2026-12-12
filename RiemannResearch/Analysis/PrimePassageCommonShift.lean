import RiemannResearch.Analysis.PrimePassageMeshInterpolation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Exact passage on a mesh by common random rounding

The common shift proof in the user - supplied supplement
`PrimePhaseTracyWidomProof.tex`, section “The mesh maximum and its arithmetic input”,
works for every real reward array, independently of any probabilistic comparison.
-/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.Cells

/-- Use the same shift in every row, even for repeated cuts. -/
def shiftedTick (m : ℕ) (t : unitInterval) (v : ℝ) : ℕ :=
  ⌊(m : ℝ) * (t : ℝ) + v⌋₊

theorem shiftedTick_cuts {n m : ℕ} {s : Fin (n + 1) → unitInterval} (hs : s ∈ cuts n)
    {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) :
    let k := fun i => shiftedTick m (s i) v
    k 0 = 0 ∧ k (Fin.last n) = m ∧ Monotone k := by
  dsimp only [shiftedTick]
  refine ⟨?_, ?_, fun i j hij => Nat.floor_mono
    (add_le_add_left (mul_le_mul_of_nonneg_left (show (s i : ℝ) ≤ s j from hs.2.2 hij)
      (Nat.cast_nonneg m)) v)⟩
  · simp [hs.1, Nat.floor_eq_zero.mpr hv.2]
  · rw [hs.2.1]
    change ⌊(m : ℝ) * 1 + v⌋₊ = m
    rw [mul_one]
    exact (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) hv.1)).mpr
      ⟨by linarith [hv.1], by linarith [hv.2]⟩

/-- Lebesgue measure of the shift interval is one. -/
private def shifts : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)

private instance : IsProbabilityMeasure shifts := by
  constructor
  simp [shifts, Real.volume_Ico]

private theorem shift_mem : ∀ᵐ v ∂shifts, v ∈ Ico (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ico

/-- Expectation of one evaluation, valid also when the evaluation is at a tick. -/
private theorem shift_eval {n m : ℕ} (hm : 0 < m) (X : Fin n → ℕ → ℝ)
    (i : Fin n) (t : unitInterval) :
    let f := fun v => row m X i ((shiftedTick m t v : ℝ) / m)
    Integrable f shifts ∧ (∫ v, f v ∂shifts) = row m X i t := by
  let k := ⌊(m : ℝ) * (t : ℝ)⌋₊
  let u := (m : ℝ) * (t : ℝ) - k
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hu : u ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg hp.le t.2.1)),
     by dsimp [u, k]; linarith [Nat.lt_floor_add_one ((m : ℝ) * (t : ℝ))]⟩
  let E := Ico (1 - u) (1 : ℝ)
  have hE : MeasurableSet E := measurableSet_Ico
  let a := row m X i ((k : ℝ) / m)
  let b := row m X i (((k + 1 : ℕ) : ℝ) / m)
  have hval : (fun v => row m X i ((shiftedTick m t v : ℝ) / m)) =ᵐ[shifts]
      fun v => a + E.indicator (fun _ => b - a) v := by
    filter_upwards [shift_mem] with v hv
    have hx : 0 ≤ (m : ℝ) * (t : ℝ) + v := add_nonneg (mul_nonneg hp.le t.property.1) hv.1
    have he : (m : ℝ) * (t : ℝ) = k + u := by dsimp [u]; ring
    by_cases h : 1 - u ≤ v
    · have ht : shiftedTick m t v = k + 1 := by
        apply (Nat.floor_eq_iff hx).mpr
        push_cast
        constructor <;> linarith [hu.2, hv.2]
      rw [ht, Set.indicator_of_mem (show v ∈ E from ⟨h, hv.2⟩)]
      change b = a + (b - a)
      ring
    · have ht : shiftedTick m t v = k := by
        apply (Nat.floor_eq_iff hx).mpr
        constructor <;> linarith [hu.1, hv.1]
      rw [ht, Set.indicator_of_notMem (show v ∉ E from fun hv' => h hv'.1), add_zero]
  have hi : Integrable (E.indicator (fun _ => b - a)) shifts :=
    (integrable_const _).indicator hE
  refine ⟨((integrable_const a).add hi).congr hval.symm, ?_⟩
  have he : shifts.real E = u := by
    have hsub : E ⊆ Ico (0 : ℝ) 1 := fun v hv => ⟨by linarith [hu.2, hv.1], hv.2⟩
    rw [Measure.real, shifts, Measure.restrict_apply hE, inter_eq_left.mpr hsub,
      Real.volume_Ico, ENNReal.toReal_ofReal (by linarith [hu.1])]
    ring
  have tick (j : ℕ) : meshTime m (m + j) = (j : ℝ) / m := by
    rw [meshTime, Nat.cast_add]
    field_simp
    ring
  have ht : (t : ℝ) = meshPoint m (m + k) u := by
    unfold meshPoint u
    push_cast
    field_simp
    ring
  rw [integral_congr_ae hval, integral_add (integrable_const _) hi, integral_indicator hE,
    setIntegral_const, he, smul_eq_mul, integral_const, probReal_univ, one_smul, ht,
    row_meshPoint hm X i _ ⟨hu.1, hu.2.le⟩, Nat.add_assoc, tick, tick]
  change a + u * (b - a) = blend u a b
  unfold blend
  ring

/-- Integer cuts, allowing a row to receive no increments. -/
def legalTicks (n m : ℕ) : Set (Fin (n + 1) → ℕ) :=
  {k | k 0 = 0 ∧ k (Fin.last n) = m ∧ Monotone k}

/-- Column numbers start at zero. Only the middle block contributes. -/
def meshReward {n : ℕ} (m : ℕ) (X : Fin n → ℕ → ℝ) (k : Fin (n + 1) → ℕ) : ℝ :=
  ∑ i : Fin n, ∑ r ∈ Finset.Ico (m + k i.castSucc) (m + k i.succ), X i r

private theorem row_tick {n m : ℕ} (hm : 0 < m) (X : Fin n → ℕ → ℝ)
    (i : Fin n) {k : ℕ} (hk : k ≤ m) :
    row m X i ((k : ℝ) / m) = (∑ r ∈ Finset.range (m + k), X i r) / Real.sqrt m := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have ht : (k : ℝ) / m = meshTime m (m + k) := by
    rw [meshTime, Nat.cast_add]
    field_simp
    ring
  have he (r : ℕ) : X i r * overlap m r (meshTime m (m + k)) =
      if r < m + k then X i r else 0 := by
    rw [← meshPoint_zero m (m + k), overlap_meshPoint hm r (m + k) ⟨le_rfl, zero_le_one⟩]
    by_cases h : r < m + k <;> simp [h]
  unfold row
  rw [ht]
  simp_rw [he]
  have hh : (Finset.range (3 * m)).filter (fun r => r < m + k) = Finset.range (m + k) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hh]

private theorem meshReward_eq {n m : ℕ} (hm : 0 < m) (X : Fin n → ℕ → ℝ)
    {k : Fin (n + 1) → ℕ} (hk : k ∈ legalTicks n m) :
    meshReward m X k / Real.sqrt m =
      ∑ i : Fin n, (row m X i ((k i.succ : ℝ) / m) - row m X i ((k i.castSucc : ℝ) / m)) := by
  have le (j : Fin (n + 1)) : k j ≤ m := (hk.2.2 (Fin.le_last j)).trans_eq hk.2.1
  rw [meshReward, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [row_tick hm X i (le _), row_tick hm X i (le _), ← sub_div,
    Finset.sum_Ico_eq_sub _ (add_le_add le_rfl (hk.2.2 (Fin.castSucc_le_succ i)))]

/-- The same uniform shift rounds all cuts. The integral is the original score. -/
theorem meshReward_average {n m : ℕ} (hm : 0 < m) (X : Fin n → ℕ → ℝ)
    {s : Fin (n + 1) → unitInterval} (hs : s ∈ cuts n) :
    let f := fun v => meshReward m X (fun i => shiftedTick m (s i) v) / Real.sqrt m
    Integrable f (volume.restrict (Ico (0 : ℝ) 1)) ∧
      (∫ v in Ico (0 : ℝ) 1, f v) = score (row m X) 0 1 s := by
  let g := fun (i : Fin n) (j : Fin (n + 1)) (v : ℝ) =>
    row m X i ((shiftedTick m (s j) v : ℝ) / m)
  let d := fun (i : Fin n) (v : ℝ) => g i i.succ v - g i i.castSucc v
  have hi (i : Fin n) : Integrable (d i) shifts :=
    (shift_eval hm X i (s i.succ)).1.sub (shift_eval hm X i (s i.castSucc)).1
  have he : (fun v => meshReward m X (fun i => shiftedTick m (s i) v) / Real.sqrt m)
      =ᵐ[shifts] fun v => ∑ i, d i v := by
    filter_upwards [shift_mem] with v hv
    exact meshReward_eq hm X (k := fun i => shiftedTick m (s i) v) (shiftedTick_cuts hs hv)
  refine ⟨(integrable_finsetSum _ fun i _ => hi i).congr he.symm, ?_⟩
  refine (integral_congr_ae he).trans ?_
  rw [integral_finsetSum _ (fun i _ => hi i)]
  unfold score
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [d, g]
  rw [integral_sub (shift_eval hm X i (s i.succ)).1 (shift_eval hm X i (s i.castSucc)).1,
    (shift_eval hm X i (s i.succ)).2, (shift_eval hm X i (s i.castSucc)).2]
  simp [cutTime]

/-- Every optimizer stays optimal for almost every common shift.
Consequently there is an optimal mesh path, including when several cuts coincide. -/
theorem all_rank_mesh_max {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (X : Fin n → ℕ → ℝ) :
    IsGreatest (meshReward m X '' legalTicks n m)
      (Real.sqrt m * passage (row m X) 0 1) := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hr := Real.sqrt_pos.mpr hp
  obtain ⟨s, hs, hmax, hdom⟩ := exists_max_score hn _ (continuous_row m X) 0 1
  have upper (k : Fin (n + 1) → ℕ) (hk : k ∈ legalTicks n m) :
      meshReward m X k / Real.sqrt m ≤ passage (row m X) 0 1 := by
    have hle (j : Fin (n + 1)) : (k j : ℝ) ≤ m := by
      exact_mod_cast (hk.2.2 (Fin.le_last j)).trans_eq hk.2.1
    let t : Fin (n + 1) → unitInterval := fun j =>
      ⟨(k j : ℝ) / m, div_nonneg (Nat.cast_nonneg _) hp.le, (div_le_one hp).mpr (hle j)⟩
    have ht : t ∈ cuts n := by
      refine ⟨Subtype.ext ?_, Subtype.ext ?_, ?_⟩
      · simp [t, hk.1]
      · simp [t, hk.2.1, hp.ne']
      · intro i j hij
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hk.2.2 hij)) hp.le
    rw [meshReward_eq hm X hk, hmax]
    simpa only [score, cutTime, t, sub_zero, one_mul, zero_add] using hdom t ht
  refine ⟨?_, ?_⟩
  · let f := fun v => meshReward m X (fun i => shiftedTick m (s i) v) / Real.sqrt m
    let M := passage (row m X) 0 1
    have hi : Integrable f shifts := (meshReward_average hm X hs).1
    have havg : (∫ v, f v ∂shifts) = M := (meshReward_average hm X hs).2.trans hmax.symm
    have hnon : 0 ≤ᵐ[shifts] (fun v => M - f v) := by
      filter_upwards [shift_mem] with v hv
      exact sub_nonneg.mpr (upper _ (shiftedTick_cuts hs hv))
    have hzero : (∫ v, M - f v ∂shifts) = 0 := by
      rw [integral_sub (integrable_const M) hi, havg, integral_const,
        probReal_univ, one_smul, sub_self]
    have he := (integral_eq_zero_iff_of_nonneg_ae hnon ((integrable_const M).sub hi)).mp hzero
    obtain ⟨v, hv, heq⟩ := (shift_mem.and he).exists
    exact ⟨fun i => shiftedTick m (s i) v, shiftedTick_cuts hs hv, ((div_eq_iff hr.ne').mp
      (sub_eq_zero.mp (show M - f v = 0 from heq)).symm).trans (mul_comm _ _)⟩
  · rintro _ ⟨k, hk, rfl⟩
    rw [mul_comm]
    exact (div_le_iff₀ hr).mp (upper k hk)

/-- In particular all rows of the prime array use one and the same ordinate. -/
theorem prime_mesh_max {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (γ : ℝ) (o : RowOrder) :
    IsGreatest (meshReward m (fun (i : Fin n) r => primeStep m (o.index i) r γ) '' legalTicks n m)
      (Real.sqrt m * passage (fun i : Fin n => primeRow m γ (o.index i)) 0 1) :=
  all_rank_mesh_max hn hm (fun i r => primeStep m (o.index i) r γ)


/-- In the site-path convention the entering column counts in every row.
The additional column on the left has the existing array index m−1. -/
def siteReward {n : ℕ} (m : ℕ) (X : Fin n → ℕ → ℝ) (k : Fin (n + 1) → ℕ) : ℝ :=
  ∑ i : Fin n, ∑ r ∈ Finset.Ico (m - 1 + k i.castSucc) (m + k i.succ), X i r

/-- Exact correction for the site-path convention, even at repeated cuts.
Compare Bodineau and Martin, *A universality property for last - passage
percolation paths close to the axis*, Theorem 1 (path convention only). -/
theorem siteReward_eq {n m : ℕ} (hm : 0 < m) (X : Fin n → ℕ → ℝ)
    {k : Fin (n + 1) → ℕ} (hk : k ∈ legalTicks n m) :
    siteReward m X k = meshReward m X k + ∑ i : Fin n, X i (m - 1 + k i.castSucc) := by
  unfold siteReward meshReward
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : k i.castSucc ≤ k i.succ := hk.2.2 (Fin.castSucc_le_succ i)
  rw [Finset.sum_Ico_eq_sub _ (by omega), Finset.sum_Ico_eq_sub _ (by omega),
    show m + k i.castSucc = m - 1 + k i.castSucc + 1 by omega, Finset.sum_range_succ]
  ring

/-- The maxima may occur at different partitions. -/
theorem site_passage_error {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (X : Fin n → ℕ → ℝ) {b : ℝ} (hb : ∀ i r, |X i r| ≤ b) :
    |sSup (siteReward m X '' legalTicks n m) - Real.sqrt m * passage (row m X) 0 1| ≤ n * b := by
  let M := Real.sqrt m * passage (row m X) 0 1
  have herr (k) (hk : k ∈ legalTicks n m) :
      |siteReward m X k - meshReward m X k| ≤ n * b := by
    rw [siteReward_eq hm X hk, add_sub_cancel_left]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun i _ => hb i (m - 1 + k i.castSucc))).trans_eq (by simp))
  obtain ⟨⟨k, hk, hval⟩, hub⟩ := all_rank_mesh_max hn hm X
  let S := siteReward m X '' legalTicks n m
  have hmem : siteReward m X k ∈ S := ⟨k, hk, rfl⟩
  have hu : M + n * b ∈ upperBounds S := by
    rintro _ ⟨j, hj, rfl⟩
    have hl : meshReward m X j ≤ M := hub ⟨j, hj, rfl⟩
    linarith only [hl, (abs_le.mp (herr j hj)).2]
  have hlo := le_csSup (show BddAbove S from ⟨_, hu⟩) hmem
  have hhi := csSup_le (show S.Nonempty from ⟨_, hmem⟩) hu
  have he : meshReward m X k = M := hval
  change |sSup S - M| ≤ n * b
  rw [abs_le]
  constructor <;> linarith only [he, hlo, hhi, (abs_le.mp (herr k hk)).1]

end RiemannResearch.Analysis.PrimePhasePassage.Cells
