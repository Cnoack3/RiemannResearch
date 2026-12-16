import RiemannResearch.Analysis.FiniteWienerStack
import RiemannResearch.RH.PrimeAiryBrownianClock
import RiemannResearch.RH.PrimeAiryFiniteBounds
import RiemannResearch.RH.PrimeAiryGrid
import RiemannResearch.RH.PrimeAirySelectedReturn
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A return selected on the first block of Wiener rows

The disjoint-time property in Dauvergne, Ortmann and Virág, *The directed
landscape*, arXiv:1812.00309, Definition 10.1 motivates the construction.
Here disjoint-block independence is proved under the countable product
of Wiener laws at finite rank. The first violation is chosen before inspecting
the second block. No asymptotic law of the largest eigenvalue is used.
-/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open RiemannResearch.Analysis.PrimePhasePassage.FiniteStack
namespace RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian

private def mask (I : Finset ℕ) (ω : Stack) : Stack :=
  fun i => if i ∈ I then ω i else 0

private def fill (I : Finset ℕ) (v : ↥I → Row) : Stack :=
  fun i => if h : i ∈ I then v ⟨i,h⟩ else 0

private theorem fill_meas (I : Finset ℕ) : Measurable (fill I) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i ∈ I
  · simp only [fill, dif_pos h]
    exact measurable_pi_apply _
  · simp only [fill, dif_neg h]
    exact measurable_const

private theorem mask_indep {I J : Finset ℕ} (hd : Disjoint I J) :
    IndepFun (mask I) (mask J) law := by
  have h := iid_rows.indepFun_finset I J hd (fun i => measurable_pi_apply i)
  have eq (S : Finset ℕ) :
      mask S = fill S ∘ (fun (ω : Stack) (i : ↥S) => ω i.val) := by
    funext ω i
    by_cases hi : i ∈ S <;> simp [mask, fill, hi]
  rw [eq I, eq J]
  exact h.comp (fill_meas I) (fill_meas J)

/-- An event supported on each of two disjoint finite row sets is independent
of the other event. Only the rows in each set can affect its event. -/
theorem indep_restricted_events {I J : Finset ℕ} (hd : Disjoint I J)
    {A B : Set Stack} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (ha' : ∀ ω ω' : Stack, (∀ i ∈ I, ω i = ω' i) → (ω ∈ A ↔ ω' ∈ A))
    (hb' : ∀ ω ω' : Stack, (∀ i ∈ J, ω i = ω' i) → (ω ∈ B ↔ ω' ∈ B)) :
    IndepSet A B law := by
  have ea : mask I ⁻¹' A = A := Set.ext fun ω =>
    ha' (mask I ω) ω (fun i hi => by simp [mask,hi])
  have eb : mask J ⁻¹' B = B := Set.ext fun ω =>
    hb' (mask J ω) ω (fun i hi => by simp [mask,hi])
  have h := (mask_indep hd).measure_inter_preimage_eq_mul A B ha hb
  rw [ea,eb] at h
  exact (indepSet_iff_measure_inter_eq_mul ha hb law).mpr h

/-- A centered passage depends only on the indicated interval of row indices. -/
theorem centered_local {r i k : ℕ} {ω ω' : Stack} (a z : ℝ)
    (he : ∀ t, i ≤ t → t < i + k → ω t = ω' t) :
    centered r i k a z ω = centered r i k a z ω' := by
  have hv : (fun j : Fin k => rows ω (i + j.val)) =
      (fun j : Fin k => rows ω' (i + j.val)) := by
    funext j
    unfold rows
    rw [he _ (by omega) (by omega)]
  have hb : block i k a (a + duration r k z) ω = block i k a (a + duration r k z) ω' :=
    congrArg (fun w => RiemannResearch.Analysis.PrimePhasePassage.passage w a
      (a + duration r k z)) hv
  unfold centered
  rw [hb]

/-- The first failed constraint can use the entire first block. The
continuation is independent of that selection even at finite rank. -/
theorem firstMiss_indep_return (s n r l j : ℕ) (x a : ℝ) :
    IndepSet (firstMiss (fun ω => score s n (first r ω)) j)
      {ω | lastBlock r l x ω ≤ a} law := by
  have hd : Disjoint (Finset.range r) (Finset.Ico r (r + l)) := by
    rw [Finset.disjoint_left]
    exact fun t ht ht' => (Finset.mem_range.mp ht).not_ge (Finset.mem_Ico.mp ht').1
  refine indep_restricted_events hd ?_ ?_ ?_ ?_
  · have hm (t : ℕ) : Measurable (fun ω => score s n (first r ω) t) :=
      ((first_meas r _).sub measurable_const).add measurable_const
    simp only [firstMiss, Set.ofPred_and, Set.ofPred_forall]
    exact (measurableSet_lt measurable_const (hm j)).inter
      (MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
        measurableSet_le (hm t) measurable_const)
  · exact measurableSet_le (centered_meas _ _ _ _ _) measurable_const
  · intro ω ω' he
    have eq : first r ω = first r ω' := by
      funext z
      unfold first
      rw [centered_local (r := r) (i := 0) (k := r) (ω := ω) (ω' := ω') 0 z
        (fun t _ ht => he t (Finset.mem_range.mpr (by omega)))]
    simp only [firstMiss, Set.mem_ofPred_eq,eq]
  · intro ω ω' he
    have eq : lastBlock r l x ω = lastBlock r l x ω' :=
      centered_local _ _ (fun t ht ht' => he t (Finset.mem_Ico.mpr ⟨ht,ht'⟩))
    simp only [Set.mem_ofPred_eq,eq]

/-- An exact finite-rank comparison, charging the return price only on
failed grids. There is no factor equal to the number of sites. -/
theorem finite_selected (s n : ℕ) {r l : ℕ} (hr : 0 < r) (hl : 0 < l)
    (hroom : 2 * offset r 1 ≤ ratio r l) (a q : ℝ)
    (hq : ∀ x ∈ Icc (0 : ℝ) 1, law.real {ω | lastBlock r l x ω ≤ -a} ≤ q) :
    law.real {ω | whole r l ω ≤ -(barrier s n + a)} ≤
      finiteCDF s n r + (1 - finiteCDF s n r) * q := by
  have hx (j : ℕ) (hj : j ≤ n) : (j : ℝ) / n ∈ Icc (0 : ℝ) 1 := by
    by_cases hn : n = 0
    · simp [hn]
    exact ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < n)).mpr
      (Nat.cast_le.mpr hj)⟩
  refine selected_prime_grid law (first r) s n
    (fun ω j => lastBlock r l ((j : ℝ) / n) ω) (whole r l) a q (first_meas r)
    (fun j _ => firstMiss_indep_return s n r l j _ _) ?_
    (fun j hj => hq _ (hx j hj))
  intro ω j hj
  have he : offset r ((j : ℝ) / n) ≤ offset r 1 :=
    div_le_div_of_nonneg_right (hx j hj).2 (sq_nonneg _)
  exact finite_comparison hr hl (by unfold offset; positivity) (by linarith) ω

/-- The largest possible correction is bounded at the far edge of the
interval. The denominator here is the exact rationalized denominator. -/
theorem correction_return_le {r l : ℕ} (hr : 0 < r) (hl : 0 < l)
    (hroom : 2 * offset r 1 < ratio r l) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    correction r l (-x) ≤ correction r l (-1) := by
  have hd : 0 < ratio r l := by unfold ratio; positivity
  have ho : offset r (-1) ≤ offset r (-x) :=
    div_le_div_of_nonneg_right (neg_le_neg hx.2) (sq_nonneg _)
  have ht : duration r l (-1) ≤ duration r l (-x) := by unfold duration; linarith
  have hm := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht)
    (Real.sqrt_nonneg (ratio r l))
  have hs : offset r (-1) = -offset r 1 := neg_div _ _
  have hp : 0 < Real.sqrt (ratio r l) * Real.sqrt (duration r l (-1)) +
      ratio r l + offset r (-1) := by
    linarith [mul_nonneg (Real.sqrt_nonneg (ratio r l))
      (Real.sqrt_nonneg (duration r l (-1)))]
  unfold correction
  refine div_le_div₀ (by positivity) ?_ hp (by linarith)
  nlinarith [hx.1,hx.2]

/-- All returns can be charged at one scalar CDF. The sign condition lets
the numerator and the reciprocal slope be estimated separately. -/
theorem uniform_return {r l : ℕ} (hr : 0 < r) (hl : 0 < l)
    (hroom : 2 * offset r 1 < ratio r l) {a : ℝ} (ha : correction r l (-1) ≤ a)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    law.real {ω | lastBlock r l x ω ≤ -a} ≤
      law.real {ω | chi l ω ≤ (-a + correction r l (-1)) / slope r l 0} := by
  have hx0 := hx.1
  have ho : offset r x ≤ offset r 1 := div_le_div_of_nonneg_right hx.2 (sq_nonneg _)
  have hp : 0 ≤ offset r x := by unfold offset; positivity
  have hn : offset r (-x) = -offset r x := neg_div _ _
  have hc : 0 < duration r l (-x) := by unfold duration; linarith
  have hd : 0 < ratio r l := by unfold ratio; positivity
  have hs : 0 < slope r l (-x) := by unfold slope sixth; positivity
  have ht : slope r l (-x) ≤ slope r l 0 := by
    have hz : offset r 0 = 0 := zero_div _
    unfold slope
    refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by unfold sixth; positivity)
    unfold duration
    linarith
  unfold lastBlock
  rw [centered_cdf hr hl r (by linarith) hc]
  refine measureReal_mono ?_
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine le_trans hω ?_
  refine (div_le_div_of_nonneg_right
    (add_le_add le_rfl (correction_return_le hr hl hroom hx)) hs.le).trans ?_
  rw [div_le_div_iff₀ hs (hs.trans_le ht)]
  exact mul_le_mul_of_nonpos_left ht (by linarith)

/-- One explicit scalar return works simultaneously at every center and mesh. -/
theorem one_return_bound (s n : ℕ) {r l : ℕ} (hr : 0 < r) (hl : 0 < l)
    (hroom : 2 * offset r 1 < ratio r l) {a : ℝ} (ha : correction r l (-1) ≤ a) :
    law.real {ω | whole r l ω ≤ -(barrier s n + a)} ≤
      finiteCDF s n r + (1 - finiteCDF s n r) *
        law.real {ω | chi l ω ≤ (-a + correction r l (-1)) / slope r l 0} :=
  finite_selected s n hr hl hroom.le a _ (fun _ hx => uniform_return hr hl hroom ha hx)

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.indep_restricted_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms indep_restricted_events
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.firstMiss_indep_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstMiss_indep_return
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.finite_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_selected
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.uniform_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_return
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.one_return_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms one_return_bound

end RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian
