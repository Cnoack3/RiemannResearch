/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinKernelExcess
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.OneOrdinateTwinCriterion
import RiemannResearch.Analysis.PrimeWordTowerMoments
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Modular pair constraints for signed column cuts

Source: user-provided argument for the disjoint blocks and collision price.
We keep the two endpoints of a forced pair in the matching. Its rebate
is exactly the price of one collision. Clipped pairs have no rebate.
-/

noncomputable section
open Filter Finset Real
namespace RiemannResearch.Analysis.OneOrdinate
open PrimeWordSampling

/-- Internal pairs only. The exception starting at 3 is treated separately. -/
def pairStarts (U : Finset ℕ) := U.filter fun p => p % 6 = 5 ∧ p+2 ∈ U

theorem pairStarts_mono {Z U : Finset ℕ} (h : Z ⊆ U) : pairStarts Z ⊆ pairStarts U := by
  intro p hp
  obtain ⟨hm,hr,hn⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨h hm,hr,h hn⟩

theorem prime_residue {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 2 hd with h'|h' <;> omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 3 hd with h'|h' <;> omega
  omega

/-- The two endpoint sums use each missing column at most once. -/
theorem endpoint_sum_le (U : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ s, 0 ≤ w s) :
    (∑ p ∈ pairStarts U, (w p + w (p+2))) ≤ ∑ s ∈ U, w s := by
  let E := pairStarts U
  let R := E.image (fun p => p+2)
  have hd : Disjoint E R := by
    rw [Finset.disjoint_left]
    intro p hp hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    have ha := (mem_filter.mp hp).2.1
    have hb := (mem_filter.mp hq).2.1
    omega
  have hu : E ∪ R ⊆ U := by
    intro s hs
    rcases mem_union.mp hs with h|h
    · exact (mem_filter.mp h).1
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hp).2.2
  have hh := sum_le_sum_of_subset_of_nonneg (f := w) hu (fun i _ _ => hw i)
  rw [sum_union hd, show R = E.image (fun p => p+2) from rfl,
    sum_image (by intro a _ b _ hab; exact Nat.add_right_cancel hab)] at hh
  rw [sum_add_distrib]
  exact hh

/-- Missing this endpoint would cost at least this much, up to the price z.
A forced endpoint cannot be omitted. -/
def endpointPrice (F : Finset ℕ) (v : ℕ → ℝ) (t z : ℝ) (s : ℕ) :=
  if s ∈ F then z else min z (max (v s - t) 0)

def rebate (F D : Finset ℕ) (v : ℕ → ℝ) (t z : ℝ) :=
  ∑ p ∈ pairStarts (F ∪ D),
    min (endpointPrice F v t z p) (endpointPrice F v t z (p+2))

/-- k counts optional columns and m counts all internal pairs including forced ones. -/
def blockCut (F D : Finset ℕ) (k m : ℕ) (v : ℕ → ℝ) (t z : ℝ) :=
  (∑ s ∈ F, v s) + cutSum D k v t + m*z - rebate F D v t z

theorem blockCut_zero (F D : Finset ℕ) (k m : ℕ) (v : ℕ → ℝ) (t : ℝ) :
    blockCut F D k m v t 0 = (∑ s ∈ F, v s) + cutSum D k v t := by
  have h (s : ℕ) : endpointPrice F v t 0 s = 0 := by
    simp [endpointPrice]
  simp [blockCut,rebate,h]

theorem free_pair_formula (a b t z : ℝ) (hz : 0 ≤ z) :
    max (a-t) 0 + max (b-t) 0 - min (min z (max (a-t) 0)) (min z (max (b-t) 0)) =
      max 0 (max (max a b - t) (a+b-2*t-z)) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h, min_eq_left (min_le_min le_rfl
      (max_le_max (sub_le_sub h (le_refl t)) le_rfl))]
    simp only [max_def,min_def]
    split_ifs <;> linarith
  · rw [max_eq_left h, min_eq_right (min_le_min le_rfl
      (max_le_max (sub_le_sub h (le_refl t)) le_rfl))]
    simp only [max_def,min_def]
    split_ifs <;> linarith

theorem rebate_le_missing {F D Z : Finset ℕ} (hf : F ⊆ Z) (hu : Z ⊆ F ∪ D)
    (v : ℕ → ℝ) (t z : ℝ) (hz : 0 ≤ z) :
    rebate F D v t z ≤ (pairStarts Z).card*z + ∑ s ∈ D \ Z, max (v s - t) 0 := by
  let w := fun s => if s ∈ Z then (0 : ℝ) else max (v s - t) 0
  have hw (s : ℕ) : 0 ≤ w s := by
    unfold w
    split
    · exact le_rfl
    · exact le_max_right _ _
  have hmiss (s : ℕ) (hs : s ∉ Z) : endpointPrice F v t z s ≤ w s := by
    rw [endpointPrice,if_neg (fun h => hs (hf h)),show w s = _ from if_neg hs]
    exact min_le_right _ _
  have he : ∑ s ∈ F ∪ D, w s = ∑ s ∈ D \ Z, max (v s - t) 0 := by
    have hset : (F ∪ D) \ Z = D \ Z := by
      apply Finset.ext
      intro s
      constructor
      · intro h
        obtain ⟨hu',hz'⟩ := Finset.mem_sdiff.mp h
        exact Finset.mem_sdiff.mpr ⟨(mem_union.mp hu').resolve_left (fun a => hz' (hf a)),hz'⟩
      · intro h
        obtain ⟨hd',hz'⟩ := Finset.mem_sdiff.mp h
        exact Finset.mem_sdiff.mpr ⟨mem_union.mpr (Or.inr hd'),hz'⟩
    rw [← hset,sdiff_eq_filter,sum_filter]
    apply sum_congr rfl
    intro s _
    simp [w,ite_not]
  have hprice : (∑ p ∈ pairStarts (F ∪ D), if p ∈ pairStarts Z then z else 0) =
      (pairStarts Z).card*z := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (pairStarts_mono hu),
      sum_const,nsmul_eq_mul]
  rw [← he,← hprice]
  refine le_trans ?_ (add_le_add le_rfl (endpoint_sum_le (F ∪ D) w hw))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  by_cases h : p ∈ pairStarts Z
  · rw [if_pos h]
    refine (min_le_left _ _).trans (le_add_of_le_of_nonneg ?_ (add_nonneg (hw p) (hw _)))
    unfold endpointPrice
    split
    · exact le_rfl
    · exact min_le_left _ _
  rw [if_neg h, zero_add]
  by_cases h1 : p ∈ Z
  · have h2 : p+2 ∉ Z := fun h2 => h (mem_filter.mpr ⟨h1,(mem_filter.mp hp).2.1,h2⟩)
    exact (min_le_right _ _).trans (le_add_of_nonneg_of_le (hw p) (hmiss _ h2))
  · exact (min_le_left _ _).trans (le_add_of_le_of_nonneg (hmiss _ h1) (hw _))

theorem blockCut_bound {F D Z : Finset ℕ} (hf : F ⊆ Z) (hd : Disjoint F D)
    (hu : Z ⊆ F ∪ D) {m : ℕ} (hm : (pairStarts Z).card ≤ m)
    (v : ℕ → ℝ) (t z : ℝ) (hz : 0 ≤ z) :
    (∑ s ∈ Z, v s) + (∑ s ∈ Z \ F, max (t - v s) 0) ≤
      blockCut F D (Z.card - F.card) m v t z := by
  have hs : Z \ F ⊆ D := fun _ h =>
    (mem_union.mp (hu (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2
  have he : D \ (Z \ F) = D \ Z := by
    ext s
    by_cases h : s ∈ D
    · have hn : s ∉ F := fun hh => disjoint_left.mp hd hh h
      simp [h,hn]
    · simp [h]
  have hc := cutSum_slack hs v t
  rw [he,card_sdiff_of_subset hf,sum_sdiff_eq_sub hf] at hc
  have hm' : ((pairStarts Z).card:ℝ)*z ≤ (m:ℝ)*z :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hz
  unfold blockCut
  linarith only [hc,hm',rebate_le_missing hf hu v t z hz]

theorem sum_le_blockCut {F D Z : Finset ℕ} (hf : F ⊆ Z) (hd : Disjoint F D)
    (hu : Z ⊆ F ∪ D) {m : ℕ} (hm : (pairStarts Z).card ≤ m)
    (v : ℕ → ℝ) (t z : ℝ) (hz : 0 ≤ z) :
    (∑ s ∈ Z, v s) ≤ blockCut F D (Z.card - F.card) m v t z :=
  (le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_right _ _)).trans
    (blockCut_bound hf hd hu hm v t z hz)

/-- The exact primal optimization. An empty family means infeasibility. -/
def columnFamily (F D : Finset ℕ) (n m : ℕ) :=
  ((F ∪ D).powersetCard n).filter fun Z => F ⊆ Z ∧ (pairStarts Z).card ≤ m

theorem mem_columnFamily {F D Z : Finset ℕ} {n m : ℕ} :
    Z ∈ columnFamily F D n m ↔
      (Z ⊆ F ∪ D ∧ Z.card = n) ∧ F ⊆ Z ∧ (pairStarts Z).card ≤ m := by
  simp only [columnFamily,mem_filter,mem_powersetCard]

theorem optimal_columns {F D : Finset ℕ} {n m : ℕ} (hd : Disjoint F D)
    (h : (columnFamily F D n m).Nonempty) (v : ℕ → ℝ) :
    ∃ Z ∈ columnFamily F D n m,
      (∀ Y ∈ columnFamily F D n m, (∑ s ∈ Y, v s) ≤ ∑ s ∈ Z, v s) ∧
      ∀ t z : ℝ, 0 ≤ z → (∑ s ∈ Z, v s) ≤ blockCut F D (n - F.card) m v t z := by
  obtain ⟨Z,hz,hmax⟩ := exists_max_image _ (fun Z => ∑ s ∈ Z, v s) h
  obtain ⟨⟨hu,he⟩,hf,hm⟩ := mem_columnFamily.mp hz
  refine ⟨Z,hz,hmax,fun t z hzz => ?_⟩
  rw [← he]
  exact sum_le_blockCut hf hd hu hm v t z hzz

/-- The least collision allowance compatible with a certified score is
attained. All smaller allowances fail, including infeasible ones. -/
theorem least_allowance {F D Z : Finset ℕ} (hf : F ⊆ Z) (hu : Z ⊆ F ∪ D)
    (v : ℕ → ℝ) {L : ℝ} (hl : L ≤ ∑ s ∈ Z, v s) :
    ∃ Y ∈ columnFamily F D Z.card (pairStarts Z).card,
      L ≤ (∑ s ∈ Y, v s) ∧
      ∀ m : ℕ, (∃ X ∈ columnFamily F D Z.card m, L ≤ ∑ s ∈ X, v s) ↔
        (pairStarts Y).card ≤ m := by
  let C := ((F ∪ D).powersetCard Z.card).filter fun X =>
    F ⊆ X ∧ L ≤ ∑ s ∈ X, v s
  have hz : Z ∈ C := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hu,rfl⟩,hf,hl⟩
  obtain ⟨Y,hy,hmin⟩ := exists_min_image C (fun X => (pairStarts X).card) ⟨Z,hz⟩
  obtain ⟨ha,hb,hc⟩ := mem_filter.mp hy
  refine ⟨Y,mem_columnFamily.mpr ⟨mem_powersetCard.mp ha,hb,hmin Z hz⟩,hc,fun m => ⟨?_,?_⟩⟩
  · rintro ⟨X,hx,hL⟩
    obtain ⟨h1,h2,h3⟩ := mem_columnFamily.mp hx
    exact (hmin X (mem_filter.mpr ⟨mem_powersetCard.mpr h1,h2,hL⟩)).trans h3
  · exact fun hm => ⟨Y,mem_columnFamily.mpr ⟨mem_powersetCard.mp ha,hb,hm⟩,hc⟩

/-- Exact right correction for windows above 3. -/
theorem internal_boundary {x : ℝ} (hx : 3 ≤ x) :
    twins (2*x) - twins x =
      ((pairStarts (primeRows x)).card : ℝ) + ∑ p ∈ primeRows x, boundaryBit x p := by
  have h0 : 0 ≤ x := by linarith
  have he : twins (2*x) - twins x = ∑ p ∈ primeRows x, primeBit (p+2) := by
    rw [block_exact h0,primeRows,sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases h : p.Prime <;> simp [primeBit,h]
  rw [he,pairStarts,← sum_boole,← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hw,hp'⟩ := mem_filter.mp hp
  have h3 : 3 < p := lt_of_le_of_lt (Nat.le_floor (show (3:ℕ) ≤ x by simpa using hx))
    (mem_Ioc.mp hw).1
  by_cases hh : (p+2).Prime
  · have hr := prime_residue hp' h3
    have hs := prime_residue hh (by omega)
    have hm : p % 6 = 5 := by omega
    by_cases hb : p+2 ∈ window x <;> simp [hm,primeRows,hh,boundaryBit,hb,primeBit]
  · simp [primeRows,hh,boundaryBit,primeBit]

variable (b : Experiment) (labels : ℝ → Finset ℕ)

def columnScore (x : ℝ) (S : Finset ℕ) (s : ℕ) :=
  ∑ p ∈ S, lagKernel b labels x p s

def clipLoss (y : ℕ → ℝ) (S : Finset ℕ) := ∑ p ∈ S, max (y p - 1) 0

/-- Sum rows before applying any column relaxation. -/
theorem joint_exact {x : ℝ} (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x)
    (S : Finset ℕ) :
    (∑ p ∈ S, (readRow b labels x p - primeBit (p+2))) + (∑ p ∈ S, boundaryBit x p) =
      ∑ s ∈ primeRows x, columnScore b labels x S s := by
  rw [← sum_add_distrib]
  unfold columnScore
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [lagKernel_exact b labels hw,sub_add_cancel]

/-- The raw cap subtracts the selected outgoing boundary bits exactly. -/
theorem cost_le_block {x : ℝ} (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x) :
    ∃ S ⊆ primeRows x, ∀ m : ℕ, (pairStarts (primeRows x)).card ≤ m →
      ∀ t z : ℝ, 0 ≤ z →
      cost x (readRow b labels x) + (∑ p ∈ S, boundaryBit x p) ≤
        blockCut S (window x \ S) ((primeRows x).card - S.card) m
          (columnScore b labels x S) t z := by
  let e := fun p => readRow b labels x p - primeBit (p+2)
  let S := (primeRows x).filter fun p => 0 < e p
  have hs : S ⊆ primeRows x := filter_subset _ _
  have hc : cost x (readRow b labels x) = ∑ p ∈ S, e p := by
    unfold S cost
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    change max (e p) 0 = _
    split
    next h => exact max_eq_left h.le
    next h => exact max_eq_right (le_of_not_gt h)
  refine ⟨S,hs,fun m hm t z hz => ?_⟩
  rw [hc]
  refine (joint_exact b labels hw S).le.trans (sum_le_blockCut hs ?_ ?_ hm _ t z hz)
  · exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  · intro s h
    by_cases ha : s ∈ S
    · exact mem_union.mpr (Or.inl ha)
    exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨(mem_filter.mp h).1,ha⟩))

/-- The observable row set, before removing hits. -/
def activeRows (x : ℝ) (y : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (a : ℝ) :=
  (primeRows x).filter fun p => a < towerReading f (p+2) ∧ 0 < y p

/-- Exact screened witness. Rows outside S that pass the screen force
the shifted column if it belongs to the window. -/
theorem screened_witness {x : ℝ} (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x)
    (f : ℕ → ℕ → ℝ) (a : ℝ) :
    let y := readRow b labels x
    let O := activeRows x y f a
    ∃ S ⊆ O, (∀ p ∈ S, p+2 ∉ S) ∧
      (∀ p ∈ O \ S, (p+2).Prime) ∧
      primeRows x ⊆ S ∪ freeColumns x S ∧
      cost x (screened y f a) = (∑ p ∈ S, min (y p) 1) ∧
      cost x (screened y f a) + clipLoss y S =
        ∑ s ∈ primeRows x, columnScore b labels x S s := by
  intro y O
  let S := (primeRows x).filter fun p =>
    ¬ (p+2).Prime ∧ a < towerReading f (p+2) ∧ 0 < y p
  have hs : S ⊆ primeRows x := filter_subset _ _
  have hn (p : ℕ) (hp : p ∈ S) : ¬ (p+2).Prime := (mem_filter.mp hp).2.1
  have hc : cost x (screened y f a) = ∑ p ∈ S, min (y p) 1 := by
    unfold cost S
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases h : (p+2).Prime
    · have hu : screened y f a p ≤ 1 := by
        unfold screened capRow
        split
        · exact max_le (min_le_right _ _) zero_le_one
        · exact zero_le_one
      simp [excess,primeBit,h,max_eq_right (sub_nonpos.mpr hu)]
    rw [excess,primeBit,if_neg h,sub_zero]
    by_cases ha : a < towerReading f (p+2)
    · by_cases hy : 0 < y p
      · have hpos := le_min hy.le (zero_le_one : (0:ℝ) ≤ 1)
        simp [screened,capRow,h,ha,hy,max_eq_left hpos]
      · have hz : min (y p) 1 ≤ 0 := (min_le_left _ _).trans (le_of_not_gt hy)
        simp [screened,capRow,h,ha,hy,max_eq_right hz]
    · simp [screened,ha]
  refine ⟨S,?_,?_,?_,?_,hc,?_⟩
  · intro p hp
    exact mem_filter.mpr ⟨hs hp,(mem_filter.mp hp).2.2⟩
  · exact fun p hp h => hn p hp (mem_filter.mp (hs h)).2
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    obtain ⟨ha,hb⟩ := mem_filter.mp h1
    by_contra h
    exact h2 (mem_filter.mpr ⟨ha,h,hb⟩)
  · intro s h
    by_cases ha : s ∈ S
    · exact mem_union.mpr (Or.inl ha)
    obtain ⟨hw',hprime⟩ := mem_filter.mp h
    refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hw',ha⟩,?_⟩))
    intro p hp he
    exact hn p hp (he ▸ hprime)
  rw [hc,clipLoss,← joint_exact b labels hw S,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  change min (y p) 1 + max (y p - 1) 0 = y p - primeBit (p+2) + boundaryBit x p
  rcases le_total (y p) 1 with h|h
  · simp [min_eq_left h,max_eq_right (sub_nonpos.mpr h),boundaryBit,primeBit,hn p hp]
  · simp [min_eq_right h,max_eq_left (sub_nonneg.mpr h),boundaryBit,primeBit,hn p hp]
    <;> ring

/-- Any additional certified columns can be forced, and any known
composites can be removed, with the same false-positive set at every cut. -/
theorem screened_cost_block {x : ℝ} (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x)
    (f : ℕ → ℕ → ℝ) (a : ℝ) :
    let y := readRow b labels x
    let O := activeRows x y f a
    ∃ S ⊆ O, (∀ p ∈ S, p+2 ∉ S) ∧ (∀ p ∈ O \ S, (p+2).Prime) ∧
      primeRows x ⊆ S ∪ freeColumns x S ∧
      ∀ F D : Finset ℕ, F ⊆ primeRows x → Disjoint F D → primeRows x ⊆ F ∪ D →
      ∀ m : ℕ, (pairStarts (primeRows x)).card ≤ m →
      ∀ t z : ℝ, 0 ≤ z →
      cost x (screened y f a) ≤ min (∑ p ∈ S, min (y p) 1)
        (blockCut F D ((primeRows x).card - F.card) m (columnScore b labels x S) t z -
          clipLoss y S) := by
  intro y O
  obtain ⟨S,hs,hi,hp,hu,he,hc⟩ := screened_witness b labels hw f a
  refine ⟨S,hs,hi,hp,hu,fun F D hf hd hD m hm t z hz => le_min he.le ?_⟩
  exact le_sub_iff_add_le.mpr (hc.le.trans (sum_le_blockCut hf hd hD hm _ t z hz))

theorem screened_block_centered {x : ℝ} (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x)
    (f : ℕ → ℕ → ℝ) (a : ℝ) :
    let y := readRow b labels x
    let O := activeRows x y f a
    ∃ S ⊆ O, (∀ p ∈ S, p+2 ∉ S) ∧ (∀ p ∈ O \ S, (p+2).Prime) ∧
      primeRows x ⊆ S ∪ freeColumns x S ∧
      ∀ F D : Finset ℕ, F ⊆ primeRows x → Disjoint F D → primeRows x ⊆ F ∪ D →
      let k := (primeRows x).card - F.card
      let v := columnScore b labels x S
      ∀ m : ℕ, (pairStarts (primeRows x)).card ≤ m →
      ∀ c q r z : ℝ, 0 < r → 0 ≤ z → (D.card : ℝ) * q = k →
      (∑ s ∈ D, (v s - c)) = 0 →
      let t := c + (1-2*q)*r
      4*r * (cost x (screened y f a) + clipLoss y S - (∑ s ∈ F, v s) - k*c +
        rebate F D v t z - m*z) + (∑ s ∈ D, (|v s - t| - r)^2) ≤
        (∑ s ∈ D, (v s-c)^2) + 4*(k:ℝ)*(1-q)*r^2 := by
  intro y O
  obtain ⟨S,hs,hi,hp,hu,h⟩ := screened_cost_block b labels hw f a
  refine ⟨S,hs,hi,hp,hu,?_⟩
  intro F D hf hd hD k v m hm c q r z hr hz hq hc t
  rw [← cutSum_centered_exact D k v c q r hq hc]
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hr.le)
  have he : cost x (screened y f a) ≤ blockCut F D k m v t z - clipLoss y S :=
    (h F D hf hd hD m hm t z hz).trans (min_le_right _ _)
  unfold blockCut at he
  change _ ≤ cutSum D k v t - k*c
  linarith only [he]

/-- All observed starts, and also the internal partners of observed hits,
are known columns on this branch. -/
def forcedHits (x : ℝ) (O S : Finset ℕ) :=
  O ∪ (((O \ S).image fun p => p+2) ∩ window x)

def optionalHits (x : ℝ) (O S : Finset ℕ) :=
  (freeColumns x S \ forcedHits x O S).filter fun s => s % 6 = 1 ∨ s % 6 = 5

/-- A finite obstruction using the actual aggregated signed score. The
test includes the feasibility check, so an impossible branch costs nothing. -/
def screenTest (x : ℝ) (f : ℕ → ℕ → ℝ) (a : ℝ) (m : ℕ) : Prop :=
  let y := readRow b labels x
  let O := activeRows x y f a
  ∀ S ⊆ O, (∀ p ∈ S, p+2 ∉ S) →
    let F := forcedHits x O S
    let D := optionalHits x O S
    (columnFamily F D (primeRows x).card m).Nonempty →
    ∃ t z : ℝ, 0 ≤ z ∧
      blockCut F D ((primeRows x).card - F.card) m (columnScore b labels x S) t z <
        ∑ p ∈ S, y p

theorem internal_gt_of_screenTest {x : ℝ} (hx : 3 ≤ x)
    (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x) (f : ℕ → ℕ → ℝ) (a : ℝ)
    {m : ℕ} (ht : screenTest b labels x f a m) : m < (pairStarts (primeRows x)).card := by
  by_contra! hm
  let y := readRow b labels x
  let O := activeRows x y f a
  obtain ⟨S,hs,hi,hp,hu,he,hc⟩ := screened_witness b labels hw f a
  let F := forcedHits x O S
  let D := optionalHits x O S
  have hf : F ⊆ primeRows x := by
    intro s h
    rcases mem_union.mp h with h1|h1
    · exact (mem_filter.mp h1).1
    obtain ⟨hm',hw'⟩ := mem_inter.mp h1
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hm'
    exact mem_filter.mpr ⟨hw',hp p hp'⟩
  have hd : Disjoint F D :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (mem_filter.mp h').1).2 h
  have hU : primeRows x ⊆ F ∪ D := by
    intro p h
    by_cases h1 : p ∈ F
    · exact mem_union.mpr (Or.inl h1)
    have h2 : p ∉ S := fun hh => h1 (mem_union.mpr (Or.inl (hs hh)))
    have h3 : 3 < p := lt_of_le_of_lt (Nat.le_floor (show (3:ℕ) ≤ x by simpa using hx))
      (mem_Ioc.mp (mem_filter.mp h).1).1
    exact mem_union.mpr (Or.inr (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨(mem_union.mp (hu h)).resolve_left h2,h1⟩,
        prime_residue (mem_filter.mp h).2 h3⟩))
  have hh : primeRows x ∈ columnFamily F D (primeRows x).card m :=
    mem_columnFamily.mpr ⟨⟨hU,rfl⟩,hf,hm⟩
  obtain ⟨t,z,hz,hlt⟩ := ht S hs hi ⟨primeRows x,hh⟩
  apply (not_le.mpr hlt)
  refine le_trans ?_ (sum_le_blockCut hf hd hU hm _ t z hz)
  rw [← hc,he,clipLoss,← sum_add_distrib]
  apply sum_le_sum
  intro p _
  change y p ≤ min (y p) 1 + max (y p - 1) 0
  rcases le_total (y p) 1 with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (le_max_right _ _)
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
    linarith

theorem frequent_screenTest (f : ℝ → ℕ → ℕ → ℝ) (a : ℝ → ℝ)
    (ht : ∃ᶠ x in atTop, (∀ i ∈ labels x, (b x i).sites ⊆ window x) ∧
      screenTest b labels x (f x) (a x) 0) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime := by
  intro N
  obtain ⟨x,⟨hw,h⟩,hx⟩ := (ht.and_eventually (eventually_ge_atTop (max 3 (N:ℝ)))).exists
  have hm := internal_gt_of_screenTest b labels (le_trans (le_max_left _ _) hx) hw _ _ h
  obtain ⟨p,hp⟩ := card_pos.mp hm
  obtain ⟨h1,_,h2⟩ := mem_filter.mp hp
  have hn : N ≤ ⌊x⌋₊ := Nat.le_floor (le_trans (le_max_right _ _) hx)
  exact ⟨p,lt_of_le_of_lt hn (mem_Ioc.mp (mem_filter.mp h1).1).1,
    (mem_filter.mp h1).2,(mem_filter.mp h2).2⟩

/-- Exact transfer for the oriented kernel. Only a forward edge on a
complete candidate pair survives. The choice of readings is explicit
in the separate pair interpolation result and the accompanying note. -/
def oriented (x : ℝ) :=
  ∀ p ∈ primeRows x, ∀ s ∈ window x,
    (∑ i ∈ labels x, (b x i).edgeCos p s) =
      if p % 6 = 5 ∧ s = p+2 then (1:ℝ) else 0

theorem oriented_nonpos {x : ℝ} (ho : oriented b labels x)
    {p s : ℕ} (hp : p ∈ primeRows x) (hs : s ∈ window x) :
    lagKernel b labels x p s ≤ 0 := by
  rw [lagKernel,ho p hp s hs]
  by_cases h : s = p+2
  · by_cases hr : p % 6 = 5 <;> simp [h,hr]
  · simp [h]

theorem oriented_block {x : ℝ} (ho : oriented b labels x)
    {S F D : Finset ℕ} (hs : S ⊆ primeRows x) (hf : F ⊆ window x)
    (hd : D ⊆ window x) (k m : ℕ) :
    blockCut F D k m (columnScore b labels x S) 0 0 ≤ 0 := by
  have hn (s : ℕ) (h : s ∈ window x) : columnScore b labels x S s ≤ 0 :=
    sum_nonpos fun p hp => oriented_nonpos b labels ho (hs hp) h
  have he : (∑ s ∈ D, max (columnScore b labels x S s - 0) 0) = 0 := by
    apply sum_eq_zero
    intro s h
    rw [sub_zero,max_eq_right (hn s (hd h))]
  rw [blockCut_zero,cutSum,he,mul_zero,zero_add,add_zero]
  exact sum_nonpos fun s h => hn s (hf h)

theorem oriented_recovery {x : ℝ} (hx : 0 ≤ x)
    (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x) (ho : oriented b labels x) :
    cost x (readRow b labels x) = 0 ∧
      moment b labels x = ((pairStarts (primeRows x)).card : ℝ) := by
  have he (p : ℕ) (hp : p ∈ primeRows x) :
      readRow b labels x p =
        if p % 6 = 5 ∧ p+2 ∈ primeRows x then (1:ℝ) else 0 := by
    have hr : readRow b labels x p =
        ∑ i ∈ labels x, ∑ s ∈ primeRows x, (b x i).edgeCos p s :=
      sum_congr rfl fun i hi => (b x i).rowValue_edges (hw i hi) p
    rw [hr,sum_comm]
    refine Eq.trans (sum_congr rfl fun s hs => ho p hp s (mem_filter.mp hs).1) ?_
    by_cases hm : p % 6 = 5 <;> simp [hm]
  constructor
  · apply sum_eq_zero
    intro p hp
    rw [excess,he p hp]
    apply max_eq_right
    apply sub_nonpos.mpr
    split
    next h => simp [primeBit,(mem_filter.mp h.2).2]
    next => unfold primeBit; split <;> norm_num
  rw [← credit_eq_moment b labels hx hw,credit,pairStarts,← sum_boole]
  exact sum_congr rfl he
#print axioms oriented_recovery
#print axioms oriented_block
#print axioms blockCut_bound
#print axioms least_allowance
#print axioms internal_boundary
#print axioms screened_block_centered
#print axioms frequent_screenTest

end RiemannResearch.Analysis.OneOrdinate
