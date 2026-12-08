import RiemannResearch.Analysis.DyadicSineFirstIntensity
import RiemannResearch.Analysis.MontgomeryPolynomialRankTail
import RiemannResearch.Analysis.MontgomeryLocalMass
import RiemannResearch.Analysis.TranslatedZeroWindow
import RiemannResearch.Analysis.DyadicAnchoredSinePairs

/-!
# Simple critical zeros and the physical GUE correlations

We use the same uniformly random height and the same unfolded scale as
Arias de Reyna and Rodgers, Theorem 2(i), https://arxiv.org/abs/2311.13441.
The simple-critical population retains the actual occurrence labels.
The known first intensity identifies the mean number of omitted occurrences
in each fixed window. Fujii's short-window moments control the effect of
these omissions on arbitrary fixed factorial orders.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.AriasRodgersHeight

open ActualZeroOrdinate ActualZeroCollisionCertificate ThreePrimeFirstGap
open MontgomeryPositiveGap TranslatedZeroWindow
open MicroscopicRankCover

private def sortedCopies (U : ℝ) : List (Copies U) :=
  ((Finset.univ : Finset (Copies U)).toList).mergeSort
    (fun c d => copyOrdinate U c ≤ copyOrdinate U d)

private theorem sortedCopies_map (U : ℝ) :
    (sortedCopies U).map (copyOrdinate U) = chronologicalList U := by
  unfold sortedCopies chronologicalList
  exact List.map_mergeSort (fun _ _ _ _ => rfl)

private theorem sortedCopies_length (U : ℝ) : (sortedCopies U).length = Ncount 0 U := by
  simpa only [List.length_map, chronologicalList_length] using
    congrArg List.length (sortedCopies_map U)

private theorem sortedCopies_nodup (U : ℝ) : (sortedCopies U).Nodup := by
  unfold sortedCopies
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

private def rankCopy (U : ℝ) : Fin (Ncount 0 U) ≃ Copies U := by
  let f := fun j : Fin (Ncount 0 U) => (sortedCopies U).get
    ⟨j.val, by rw [sortedCopies_length]; exact j.isLt⟩
  refine Equiv.ofBijective f ⟨fun i j hij => ?_, fun c => ?_⟩
  · apply Fin.ext
    have he := (List.nodup_iff_injective_get.mp (sortedCopies_nodup U)) hij
    exact congrArg (fun n : Fin (sortedCopies U).length => n.val) he
  · have hc : c ∈ sortedCopies U := by
      unfold sortedCopies
      rw [(List.mergeSort_perm _ _).mem_iff]
      simp
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hc
    exact ⟨⟨j, by simpa only [sortedCopies_length] using j.isLt⟩, hj⟩

private theorem rankCopy_height (U : ℝ) (j : Fin (Ncount 0 U)) :
    copyOrdinate U (rankCopy U j) = ordinate j := by
  rw [ordinate_eq_cutoff j.isLt, cutoffOrdinate_eq_get (by simpa only [chronologicalList_length]
    using j.isLt)]
  have hmap := sortedCopies_map U
  change copyOrdinate U ((sortedCopies U).get _) = _
  have h := congrArg (fun l : List ℝ => l[j.val]?) hmap
  have hj₁ : j.val < ((sortedCopies U).map (copyOrdinate U)).length := by
    simpa only [List.length_map, sortedCopies_length] using j.isLt
  have hj₂ : j.val < (chronologicalList U).length := by
    simpa only [chronologicalList_length] using j.isLt
  simp only [List.get_eq_getElem]
  simpa only [List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂,
    List.getElem_map, Option.some.injEq] using h

private def copyRank (U : ℝ) : Copies U ↪ ℤ where
  toFun i := Int.ofNat ((rankCopy U).symm i).val
  inj' := fun _i _j h => (rankCopy U).symm.injective (Fin.ext (Int.ofNat_injective h))

private theorem copyRank_height (U : ℝ) (i : Copies U) :
    signedOrdinate (copyRank U i) = copyOrdinate U i := by
  change ordinate ((rankCopy U).symm i) = _
  rw [← rankCopy_height U ((rankCopy U).symm i), Equiv.apply_symm_apply]

private theorem mem_copyRank_range {U : ℝ} {j : ℤ} (hj : 0 < signedOrdinate j)
    (hu : signedOrdinate j ≤ U) : j ∈ Set.range (copyRank U) := by
  cases j with
  | ofNat j =>
    have h : j < Ncount 0 U := (ordinate_le_iff_count j U).mp hu
    refine ⟨rankCopy U ⟨j, h⟩, ?_⟩
    change Int.ofNat (((rankCopy U).symm (rankCopy U ⟨j, h⟩)).val) = _
    rw [Equiv.symm_apply_apply]
  | negSucc j =>
    obtain ⟨V, hv, he⟩ := exists_cutoff_ordinate j
    have hp := (cutoffOrdinate_bounds hv).1
    rw [← he] at hp
    change 0 < -ordinate j at hj
    linarith

private def testedTuples {ι : Type*} [Fintype ι] (K : Finset ι) (k : ℕ) :
    Finset (Fin (k + 1) ↪ ι) := by
  classical
  exact Finset.univ.filter (fun e => ∀ j, e j ∈ K)

private theorem mem_testedTuples {ι : Type*} [Fintype ι] {K : Finset ι} {k : ℕ}
    {e : Fin (k + 1) ↪ ι} : e ∈ testedTuples K k ↔ ∀ j, e j ∈ K := by
  classical
  simp [testedTuples]

private theorem testedTuples_univ {ι : Type*} [Fintype ι] (k : ℕ) :
    testedTuples (Finset.univ : Finset ι) k = Finset.univ := by
  classical
  ext e
  simp [mem_testedTuples]

/-- The translated factorial statistic on a finite set of occurrence labels. -/
def finiteHeightTest {ι : Type*} [Fintype ι] (K : Finset ι) (p : ι → ℝ)
    (L : ℝ) {k : ℕ} (f : (Fin (k + 1) → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∑ e ∈ testedTuples K k, f (fun j => L * (p (e j) - t))

private theorem continuous_finiteHeightTest {ι : Type*} [Fintype ι] (K : Finset ι)
    (p : ι → ℝ) (L : ℝ) {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ} (hc : Continuous f) :
    Continuous (finiteHeightTest K p L f) := by
  classical
  apply continuous_finsetSum
  intro e _
  exact hc.comp (continuous_pi (fun _ => continuous_const.mul (continuous_const.sub continuous_id)))

/-- Simple critical-line zeros, sampled with the ordinary all-zero unfolding. -/
def simpleCriticalHeightTest {k : ℕ} (f : (Fin (k + 1) → ℝ) → ℝ) (T t : ℝ) : ℝ :=
  finiteHeightTest (simpleCriticalCopies (3 * T)) (copyOrdinate (3 * T)) (unfoldingScale T) f t

/-- The unit-intensity physical GUE condition for the simple critical-line population. -/
def SimpleCriticalConditionI : Prop :=
  ∀ (k : ℕ) (f : (Fin (k + 1) → ℝ) → ℝ), Continuous f → HasCompactSupport f →
    Tendsto (fun T => ∫ t, simpleCriticalHeightTest f T t ∂heightMeasure T)
      atTop (𝓝 (sineIntegral f))

/-- The first-order restriction of the simple-critical height law. -/
def SimpleCriticalFirstIntensity : Prop :=
  ∀ (f : (Fin 1 → ℝ) → ℝ), Continuous f → HasCompactSupport f →
    Tendsto (fun T => ∫ t, simpleCriticalHeightTest f T t ∂heightMeasure T)
      atTop (𝓝 (sineIntegral f))

private theorem box_bound_of_compact {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    (hf : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R := by
  obtain ⟨C, hC⟩ := hf.isBounded.exists_norm_le
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro x hx i
  have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
  exact hi.trans ((hC x (subset_closure hx)).trans (le_max_left _ _))

private theorem abs_bound_of_continuous_compact {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    (hc : Continuous f) (hf : HasCompactSupport f) : ∃ M : ℝ, 0 < M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨C, hC⟩ := (hf.image hc).isBounded.exists_norm_le
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro x
  by_cases hx : f x = 0
  · simpa only [hx, abs_zero] using (zero_le_one.trans (le_max_right C 1))
  · have hm : f x ∈ f '' tsupport f := ⟨x, subset_closure hx, rfl⟩
    simpa only [Real.norm_eq_abs] using (hC _ hm).trans (le_max_left C 1)

private theorem physical_eq_finiteHeight {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    {R T t : ℝ} (hbox : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R)
    (hT : 1 < T) (hr : R / unfoldingScale T < T) (ht : t ∈ Icc T (2 * T)) :
    physicalTest f T t = finiteHeightTest Finset.univ (copyOrdinate (3 * T))
      (unfoldingScale T) f t := by
  classical
  let U := 3 * T
  let L := unfoldingScale T
  let F := fun (e : Fin (k + 1) ↪ ℤ) => f (fun j => scaledPosition T t (e j))
  let q := fun (e : Fin (k + 1) ↪ Copies U) => e.trans (copyRank U)
  have hq : Function.Injective q := by
    intro e e' h
    apply Function.Embedding.ext
    intro i
    apply (copyRank U).injective
    exact congrArg (fun u : Fin (k + 1) ↪ ℤ => u i) h
  have hs : Function.support F ⊆ Set.range q := by
    intro e he
    have hL : 0 < L := div_pos (Real.log_pos hT) (by positivity)
    have hex (i : Fin (k + 1)) : e i ∈ Set.range (copyRank U) := by
      have hb := hbox _ he i
      have hh : |signedOrdinate (e i) - t| ≤ R / L := (le_div_iff₀ hL).mpr
        (by simpa only [scaledPosition, abs_mul, abs_of_pos (show 0 < unfoldingScale T from hL),
          mul_comm, L] using hb)
      have hlow := (abs_le.mp hh).1
      have hupp := (abs_le.mp hh).2
      change R / L < T at hr
      exact mem_copyRank_range (by linarith [ht.1]) (by dsimp [U]; linarith [ht.2])
    choose j hj using hex
    refine ⟨⟨j, fun a b hab => e.injective ?_⟩, ?_⟩
    · rw [← hj a, ← hj b, hab]
    · ext a
      exact hj a
  have he := hq.tsum_eq (f := F) hs
  change (∑' e, F e) = _
  rw [← he, tsum_fintype]
  unfold finiteHeightTest
  rw [testedTuples_univ]
  apply Finset.sum_congr rfl
  intro e _
  simp only [F, q, Function.Embedding.trans_apply, scaledPosition, copyRank_height, U]

private def fullWindowCount (T R t : ℝ) : ℝ :=
  windowCount (copyOrdinate (3 * T)) Finset.univ
    (-(R / unfoldingScale T)) (R / unfoldingScale T) t

private def lostWindowCount (T R t : ℝ) : ℝ := by
  classical
  exact windowCount (copyOrdinate (3 * T)) (Finset.univ \ simpleCriticalCopies (3 * T))
    (-(R / unfoldingScale T)) (R / unfoldingScale T) t

private theorem nonneg_windowCount {ι : Type*} (p : ι → ℝ) (S : Finset ι) (a b t : ℝ) :
    0 ≤ windowCount p S a b t := by
  rw [windowCount_eq_card]
  positivity

private theorem count_windowTuples {ι : Type*} {k : ℕ} (W : Finset ι)
    (D : Finset (Fin (k + 1) ↪ ι)) (hD : ∀ e ∈ D, ∀ j, e j ∈ W) :
    D.card ≤ W.card ^ (k + 1) := by
  classical
  let g : D → (Fin (k + 1) → W) := fun e i => ⟨e.1 i, hD e.1 e.2 i⟩
  have hg : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    ext i
    exact congrArg (fun x : Fin (k + 1) → W => (x i).val) h
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective g hg

private theorem window_tuples_deletion {T R M a : ℝ} {k : ℕ}
    {f : (Fin (k + 1) → ℝ) → ℝ} (hbox : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R)
    (hM : 0 ≤ M) (hb : ∀ x, |f x| ≤ M) (ha : 0 < a)
    (hT : 1 < T) (hr : R / unfoldingScale T < T) {t : ℝ} (ht : t ∈ Icc T (2 * T)) :
    |physicalTest f T t - simpleCriticalHeightTest f T t| ≤
      M * (fullWindowCount T R t ^ (2 * (k + 1)) / a + a * lostWindowCount T R t) := by
  classical
  let U := 3 * T
  let L := unfoldingScale T
  let K := simpleCriticalCopies U
  let q := fun (e : Fin (k + 1) ↪ Copies U) => f (fun j => L * (copyOrdinate U (e j) - t))
  let B := testedTuples K k
  let E := (Finset.univ : Finset (Fin (k + 1) ↪ Copies U)) \ B
  let W := windowLabels (copyOrdinate U) Finset.univ (-(R/L)) (R/L) t
  let Wbad := windowLabels (copyOrdinate U) (Finset.univ \ K) (-(R/L)) (R/L) t
  let D := E.filter fun e => ∀ j, e j ∈ W
  rw [physical_eq_finiteHeight hbox hT hr ht]
  have hs : (∑ e : Fin (k + 1) ↪ Copies U, q e) - (∑ e ∈ B, q e) = ∑ e ∈ E, q e := by
    have h := Finset.sum_sdiff (Finset.subset_univ B) (f := q)
    linarith only [show (∑ e ∈ E, q e) + (∑ e ∈ B, q e) = ∑ e, q e from h]
  have hL : 0 < L := div_pos (Real.log_pos hT) (by positivity)
  have hW (e : Fin (k + 1) ↪ Copies U) (he : q e ≠ 0) (j : Fin (k + 1)) : e j ∈ W := by
    have hh := abs_le.mp (hbox _ he j)
    have hu := (le_div_iff₀ hL).mpr
      (show (copyOrdinate U (e j) - t) * L ≤ R from by nlinarith [hh.2])
    have hlow := (div_le_iff₀ hL).mpr
      (show -R ≤ (copyOrdinate U (e j) - t) * L from by nlinarith [hh.1])
    apply (mem_windowLabels_iff _ _ _ _ _ _).mpr
    rw [neg_div] at hlow
    exact ⟨Finset.mem_univ _, by constructor <;> linarith⟩
  have hz : (∑ e ∈ E, q e) = ∑ e ∈ D, q e := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e he hn
    by_contra hne
    exact hn (Finset.mem_filter.mpr ⟨he, hW e hne⟩)
  simp only [simpleCriticalHeightTest, finiteHeightTest, testedTuples_univ]
  change |(∑ e : Fin (k + 1) ↪ Copies U, q e) - (∑ e ∈ B, q e)| ≤ _
  rw [hs, hz]
  have hfull : fullWindowCount T R t = (W.card : ℝ) := windowCount_eq_card _ _ _ _ _
  have hlost : lostWindowCount T R t = (Wbad.card : ℝ) := windowCount_eq_card _ _ _ _ _
  rw [hfull, hlost]
  by_cases hD : D.Nonempty
  · obtain ⟨e, he⟩ := hD
    have he' := Finset.mem_filter.mp he
    have hnot : ¬ ∀ j, e j ∈ K := by
      intro h
      exact (Finset.mem_sdiff.mp he'.1).2 (mem_testedTuples.mpr h)
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    have hwi := (mem_windowLabels_iff _ _ _ _ _ _).mp (he'.2 i)
    have hwbad : e i ∈ Wbad := (mem_windowLabels_iff _ _ _ _ _ _).mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩, hwi.2⟩
    have hpos : (1 : ℝ) ≤ Wbad.card := by
      exact_mod_cast Finset.card_pos.mpr ⟨e i, hwbad⟩
    have hcard : (D.card : ℝ) ≤ (W.card : ℝ) ^ (k + 1) := by
      exact_mod_cast count_windowTuples W D (fun j hj => (Finset.mem_filter.mp hj).2)
    let z : ℝ := (W.card : ℝ) ^ (k + 1)
    have hz' : z ≤ z ^ 2 / a + a * (Wbad.card : ℝ) := by
      have hm : a ^ 2 ≤ (a * (Wbad.card : ℝ)) * a := by
        nlinarith only [mul_le_mul_of_nonneg_left hpos (sq_nonneg a)]
      rw [← mul_le_mul_iff_of_pos_right ha, add_mul, div_mul_cancel₀ _ ha.ne']
      nlinarith [sq_nonneg (z - a)]
    calc
      _ ≤ ∑ i ∈ D, |q i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ D, M := Finset.sum_le_sum fun i _ => hb _
      _ = M * (D.card : ℝ) := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ M * z := mul_le_mul_of_nonneg_left hcard hM
      _ ≤ M * (z ^ 2 / a + a * (Wbad.card : ℝ)) := mul_le_mul_of_nonneg_left hz' hM
      _ = _ := by simp only [z, ← pow_mul, Nat.mul_comm (k + 1) 2]
  · have hE : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
    rw [hE, Finset.sum_empty, abs_zero]
    positivity

open ActualZeroWindowVariance OrdinateWindowVariance

private theorem integral_height_eq_Ioc {T : ℝ} (hT : 0 < T) (F : ℝ → ℝ) :
    (∫ t, F t ∂heightMeasure T) = (∫ t in Ioc T (2 * T), F t) / T := by
  rw [expected_eq_intervalMean hT, intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]

private theorem eventually_radius_inside {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ T : ℝ in atTop, 1 < T ∧ R / unfoldingScale T < T := by
  filter_upwards [eventually_gt_atTop (max 1 R),
    DyadicAnchoredSinePairs.scale_grow.eventually_ge_atTop 1] with T hT hL
  exact ⟨(le_max_left _ _).trans_lt hT, (div_le_self hR hL).trans_lt
    ((le_max_right _ _).trans_lt hT)⟩

private theorem windowPower_integrableOn {ι : Type*} (p : ι → ℝ) (K : Finset ι)
    (a b u v : ℝ) (q : ℕ) :
    IntegrableOn (fun t => windowCount p K a b t ^ q) (Ioc u v) := by
  refine (integrableOn_const (by simp) : IntegrableOn
    (fun _ : ℝ => (K.card : ℝ) ^ q) (Ioc u v)).mono'
    ((measurable_windowCount p K a b).pow_const q).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (nonneg_windowCount _ _ _ _ _) _)]
  apply pow_le_pow_left₀ (nonneg_windowCount _ _ _ _ _) _ q
  rw [windowCount_eq_card]
  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

private theorem finiteHeight_integrableOn {ι : Type*} [Fintype ι]
    (K : Finset ι) (p : ι → ℝ) (L u v : ℝ) {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    (hc : Continuous f) : IntegrableOn (finiteHeightTest K p L f) (Ioc u v) :=
  ((continuous_finiteHeightTest K p L hc).intervalIntegrable u v).1

private theorem integral_physical_eq_finiteHeight {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ}
    {R T : ℝ} (hbox : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R)
    (hT : 1 < T) (hr : R / unfoldingScale T < T) :
    (∫ t, physicalTest f T t ∂heightMeasure T) =
      ∫ t, finiteHeightTest Finset.univ (copyOrdinate (3 * T)) (unfoldingScale T) f t
        ∂heightMeasure T := by
  have hp : 0 < T := zero_lt_one.trans hT
  simp only [expected_eq_intervalMean hp]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by linarith : T ≤ 2 * T)]
  exact fun t ht => physical_eq_finiteHeight hbox hT hr ht

private theorem symmetricCount_le_prefixCount {R T t : ℝ} (hR : 0 < R) (hT : 3 ≤ T)
    (hw : (R + 1) / unfoldingScale T < T) (ht : t ∈ Icc T (2 * T)) :
    fullWindowCount T R t ≤
      actualWindowCount (3 * T) ((4 * (R + 1)) / unfoldingScale (3 * T))
        (t - (R + 1) / unfoldingScale T) := by
  classical
  let U := 3 * T
  let L := unfoldingScale T
  let V := unfoldingScale U
  let b := (R + 1) / L
  let H := (4 * (R + 1)) / V
  have hT1 : 1 < T := by linarith
  have hU1 : 1 < U := by dsimp [U]; linarith
  have hL : 0 < L := DyadicAnchoredSinePairs.scale_pos hT1
  have hV : 0 < V := DyadicAnchoredSinePairs.scale_pos hU1
  have hlog : Real.log U ≤ 2 * Real.log T := by
    calc
      _ ≤ Real.log (T * T) := Real.log_le_log (by dsimp [U]; positivity) (by dsimp [U]; nlinarith)
      _ = _ := by rw [Real.log_mul (by linarith : T ≠ 0) (by linarith : T ≠ 0)]; ring
  have hscale : V ≤ 2 * L := by
    dsimp only [V, L, unfoldingScale]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlog (by positivity)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbH : 2 * b ≤ H := by
    apply (le_div_iff₀ hV).mpr
    calc
      _ ≤ (2 * b) * (2 * L) := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = _ := by dsimp only [b]; field_simp <;> norm_num
  change b < T at hw
  unfold fullWindowCount TranslatedZeroWindow.windowCount
  change (∑ i : Copies U, (Icc (copyOrdinate U i - R / L)
    (copyOrdinate U i - -(R / L))).indicator (fun _ : ℝ => (1 : ℝ)) t) ≤
      ∑ i : Copies U, windowPulse U H i.1.1.im (t - b)
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : t ∈ Icc (copyOrdinate U i - R / L) (copyOrdinate U i - -(R / L))
  · let γ := copyOrdinate U i
    have hlo : γ - R / L ≤ t := hi.1
    have hhi : t ≤ γ - -(R / L) := hi.2
    have hb' : R / L < b := by
      dsimp only [b]
      exact div_lt_div_of_pos_right (by linarith) hL
    have ha : t - b ∈ Ioc (max 0 (γ - H)) (min U γ) := by
      exact ⟨max_lt (by linarith [ht.1]) (by linarith),
        le_min (by linarith [ht.2, show U = 3 * T from rfl]) (by linarith)⟩
    change (Icc (γ - R / L) (γ - -(R / L))).indicator (fun _ => (1 : ℝ)) t ≤
      windowPulse U H γ (t - b)
    simp only [windowPulse, pulse, indicator_of_mem ha, Set.indicator_apply]
    split_ifs <;> norm_num
  · rw [indicator_of_notMem hi]
    simp only [windowPulse, pulse, Set.indicator_apply]
    split_ifs <;> norm_num

private theorem heightWindowPower_bound
    (hwin : ∀ r : ℝ, 0 < r → ∀ p : ℕ, BoundedRankWindowMoment r p)
    {R : ℝ} (hR : 0 < R) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      (∫ t, fullWindowCount T R t ^ (2 * (k + 1)) ∂heightMeasure T) ≤ C := by
  let A := 4 * (R + 1)
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨C, hC, hc⟩ := hwin A hA (2 * k)
  have htend : Tendsto (fun T : ℝ => 3 * T) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop (b / 3)).mono fun _ h => by linarith
  refine ⟨3 * C, by positivity, ?_⟩
  filter_upwards [htend.eventually hc, eventually_ge_atTop (3 : ℝ),
    eventually_radius_inside (show 0 ≤ R + 1 by linarith)]
    with T hCT hT hRad
  let U := 3 * T
  let b := (R + 1) / unfoldingScale T
  let H := A / unfoldingScale U
  let q := 2 * (k + 1)
  let G := fun t : ℝ => actualWindowCount U H t ^ q
  have hp : 0 < T := by linarith
  have hU : 0 < U := by dsimp [U]; positivity
  have hpow : q = 2 * k + 2 := by dsimp [q]; omega
  have hagg : Integrable G := by
    dsimp only [G]
    rw [hpow]
    exact actual_window_pow_add_two_integrable U H (2 * k)
  have hshift : Integrable (fun t => G (t - b)) := hagg.comp_sub_right b
  have h1 : IntegrableOn (fun t => fullWindowCount T R t ^ q) (Ioc T (2 * T)) :=
    windowPower_integrableOn _ _ _ _ _ _ _
  have hW : (∫ t in Ioc T (2 * T), fullWindowCount T R t ^ q) ≤ ∫ t, G t := by
    calc
      _ ≤ ∫ t in Ioc T (2 * T), G (t - b) := by
        apply integral_mono_ae h1 hshift.integrableOn
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        apply pow_le_pow_left₀ (nonneg_windowCount _ _ _ _ _) _ q
        exact symmetricCount_le_prefixCount hR hT hRad.2 (Ioc_subset_Icc_self ht)
      _ ≤ ∫ t, G (t - b) := by
        exact setIntegral_le_integral hshift (ae_of_all _ fun t =>
          pow_nonneg (actual_window_nonneg _ _ _) _)
      _ = _ := integral_sub_right_eq_self G b
  rw [integral_height_eq_Ioc hp]
  apply (div_le_iff₀ hp).mpr
  change (∫ t, actualWindowCount U H t ^ (2 * k + 2)) / U ≤ C at hCT
  dsimp only [G] at hW
  rw [hpow] at hW
  exact (hW.trans ((div_le_iff₀ hU).mp hCT)).trans_eq (by dsimp [U]; ring)

private def singletonEmbEquiv (ι : Type*) : ι ≃ (Fin 1 ↪ ι) where
  toFun c := ⟨fun _ => c, fun _ _ _ => Subsingleton.elim _ _⟩
  invFun e := e 0
  left_inv _ := rfl
  right_inv e := by ext i; exact congrArg e (Subsingleton.elim 0 i)

private theorem singletonEmb_apply {ι : Type*} (c : ι) (j : Fin 1) :
    ((singletonEmbEquiv ι) c) j = c := rfl

private theorem finiteHeightTest_singleton {ι : Type*} [Fintype ι]
    (K : Finset ι) (p : ι → ℝ) (L t : ℝ) (g : ℝ → ℝ) :
    finiteHeightTest (k := 0) K p L (fun x => g (x 0)) t =
      ∑ i ∈ K, g (L * (p i - t)) := by
  classical
  unfold finiteHeightTest testedTuples
  rw [Finset.sum_filter, ← (singletonEmbEquiv ι).sum_comp]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp [singletonEmb_apply]

private def windowBump (R x : ℝ) : ℝ := max 0 (min 1 (R + 1 - |x|))

private theorem windowBump_continuous (R : ℝ) : Continuous (windowBump R) := by
  unfold windowBump
  fun_prop

private theorem windowBump_nonneg (R x : ℝ) : 0 ≤ windowBump R x :=
  le_max_left _ _

private theorem windowBump_one {R x : ℝ} (h : |x| ≤ R) : windowBump R x = 1 := by
  unfold windowBump
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

private theorem windowBump_box {R x : ℝ} (hx : windowBump R x ≠ 0) : |x| ≤ R + 1 := by
  by_contra! h
  exact hx (max_eq_left ((min_le_right _ _).trans (by linarith)))

private theorem windowBump_compact (R : ℝ) : HasCompactSupport (windowBump R) := by
  have hs : Function.support (windowBump R) ⊆ Icc (-(R + 1)) (R + 1) :=
    fun _ h => abs_le.mp (windowBump_box h)
  exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hs isClosed_Icc)

private theorem lostCount_le_firstDifference {R T t : ℝ} (hT : 1 < T)
    (hr : (R + 1) / unfoldingScale T < T) (ht : t ∈ Icc T (2 * T)) :
    lostWindowCount T R t ≤ physicalTest (k := 0) (fun x => windowBump R (x 0)) T t -
      simpleCriticalHeightTest (k := 0) (fun x => windowBump R (x 0)) T t := by
  classical
  have hL : 0 < unfoldingScale T := DyadicAnchoredSinePairs.scale_pos hT
  have hbox (x : Fin 1 → ℝ) (hx : windowBump R (x 0) ≠ 0) (j : Fin 1) :
      |x j| ≤ R + 1 := by
    rw [Subsingleton.elim j (0 : Fin 1)]
    exact windowBump_box hx
  rw [physical_eq_finiteHeight hbox hT hr ht]
  unfold simpleCriticalHeightTest
  rw [finiteHeightTest_singleton, finiteHeightTest_singleton]
  let U := 3 * T
  let K := simpleCriticalCopies U
  let g := fun i : Copies U => windowBump R (unfoldingScale T * (copyOrdinate U i - t))
  have hs := Finset.sum_sdiff (Finset.subset_univ K) (f := g)
  have he : (∑ i : Copies U, g i) - (∑ i ∈ K, g i) = ∑ i ∈ Finset.univ \ K, g i := by
    linarith only [hs]
  change lostWindowCount T R t ≤ (∑ i : Copies U, g i) - (∑ i ∈ K, g i)
  rw [he]
  unfold lostWindowCount TranslatedZeroWindow.windowCount
  apply Finset.sum_le_sum
  intro i _
  let y := copyOrdinate U i - t
  by_cases hm : t ∈ Icc (copyOrdinate U i - R / unfoldingScale T)
      (copyOrdinate U i - -(R / unfoldingScale T))
  · have hy : |y| ≤ R / unfoldingScale T := by
      apply abs_le.mpr
      dsimp only [y]
      exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
    have hg : |unfoldingScale T * y| ≤ R := by
      rw [abs_mul, abs_of_pos hL, mul_comm]
      exact (le_div_iff₀ hL).mp hy
    rw [indicator_of_mem hm]
    exact (windowBump_one hg).symm.le
  · rw [indicator_of_notMem hm]
    exact windowBump_nonneg _ _

private theorem lostWindowMean_tendsto_zero (h : SimpleCriticalFirstIntensity)
    {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun T => ∫ t, lostWindowCount T R t ∂heightMeasure T) atTop (𝓝 0) := by
  let f := fun x : Fin 1 → ℝ => windowBump R (x 0)
  let e := Homeomorph.funUnique (Fin 1) ℝ
  have hf : Continuous f := (windowBump_continuous R).comp (continuous_apply 0)
  have hs : HasCompactSupport f := (windowBump_compact R).comp_homeomorph e
  have hfull := first_factorial_mean_tendsto_integral (windowBump R)
    (windowBump_continuous R) (windowBump_compact R)
  have hgood := h f hf hs
  rw [sineIntegral_singleton] at hgood
  have hdiff := hfull.sub hgood
  rw [sub_self] at hdiff
  apply squeeze_zero' _ _ hdiff
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    apply integral_nonneg
    intro t
    exact nonneg_windowCount _ _ _ _ _
  · filter_upwards [eventually_radius_inside (show 0 ≤ R + 1 by linarith)]
      with T hT
    have hp : 0 < T := zero_lt_one.trans hT.1
    have hL := DyadicAnchoredSinePairs.scale_pos hT.1
    have h1 : IntegrableOn (lostWindowCount T R) (Ioc T (2 * T)) := by
      unfold lostWindowCount
      simpa only [pow_one] using
        windowPower_integrableOn (copyOrdinate (3 * T))
          (Finset.univ \ simpleCriticalCopies (3 * T)) (-(R / unfoldingScale T))
          (R / unfoldingScale T) T (2 * T) 1
    have h2 : IntegrableOn (physicalTest f T) (Ioc T (2 * T)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : T ≤ 2 * T)).mp
        (physicalTest_intervalIntegrable hf hs hT.1)
    have h3 : IntegrableOn (simpleCriticalHeightTest f T) (Ioc T (2 * T)) :=
      finiteHeight_integrableOn _ _ _ _ _ hf
    rw [integral_height_eq_Ioc hp, integral_height_eq_Ioc hp, integral_height_eq_Ioc hp,
      ← sub_div, ← integral_sub h2 h3]
    apply div_le_div_of_nonneg_right _ hp.le
    apply integral_mono_ae h1 (h2.sub h3)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact lostCount_le_firstDifference hT.1 hT.2 (Ioc_subset_Icc_self ht)

private theorem height_test_difference_tendsto_zero (h : SimpleCriticalConditionI)
    (hwin : ∀ r : ℝ, 0 < r → ∀ p : ℕ, BoundedRankWindowMoment r p)
    {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun T => (∫ t, physicalTest f T t ∂heightMeasure T) -
      ∫ t, simpleCriticalHeightTest f T t ∂heightMeasure T) atTop (𝓝 0) := by
  obtain ⟨R, hR, hbox⟩ := box_bound_of_compact hs
  obtain ⟨M, hM, hb⟩ := abs_bound_of_continuous_compact hf hs
  obtain ⟨C, hC, hP⟩ := heightWindowPower_bound hwin hR k
  have hBad := lostWindowMean_tendsto_zero (h 0) hR.le
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let a := 1 + 4 * M * C / ε
  have ha : 0 < a := by dsimp [a]; positivity
  have haε : M * (C / a) < ε / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ ha]
    have he : (ε / 2) * a = ε / 2 + 2 * M * C := by
      dsimp only [a]
      field_simp [hε.ne']
      ring
    rw [he]
    nlinarith only [mul_nonneg hM.le hC, hε]
  filter_upwards [eventually_radius_inside hR.le, hP,
    hBad.eventually_lt_const (show 0 < ε / (2 * M * a) by positivity)] with T hT hPow hLost
  have hp : 0 < T := zero_lt_one.trans hT.1
  have h1 : IntegrableOn (physicalTest f T) (Ioc T (2 * T)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : T ≤ 2 * T)).mp
      (physicalTest_intervalIntegrable hf hs hT.1)
  have h2 : IntegrableOn (simpleCriticalHeightTest f T) (Ioc T (2 * T)) :=
    finiteHeight_integrableOn _ _ _ _ _ hf
  have hpow : IntegrableOn (fun t => fullWindowCount T R t ^ (2 * (k + 1))) (Ioc T (2 * T)) :=
    windowPower_integrableOn _ _ _ _ _ _ _
  have hbI : IntegrableOn (lostWindowCount T R) (Ioc T (2 * T)) := by
    classical
    unfold lostWindowCount
    simpa only [pow_one] using
      windowPower_integrableOn (copyOrdinate (3 * T))
        (Finset.univ \ simpleCriticalCopies (3 * T)) (-(R / unfoldingScale T))
        (R / unfoldingScale T) T (2 * T) 1
  have hbound : |(∫ t, physicalTest f T t ∂heightMeasure T) -
      ∫ t, simpleCriticalHeightTest f T t ∂heightMeasure T| ≤
      M * ((∫ t, fullWindowCount T R t ^ (2 * (k + 1)) ∂heightMeasure T) / a +
        a * (∫ t, lostWindowCount T R t ∂heightMeasure T)) := by
    simp only [integral_height_eq_Ioc hp]
    rw [← sub_div, abs_div, abs_of_pos hp, ← integral_sub h1 h2]
    calc
      _ ≤ (∫ t in Ioc T (2 * T), |physicalTest f T t - simpleCriticalHeightTest f T t|) / T :=
        div_le_div_of_nonneg_right (abs_integral_le_integral_abs) hp.le
      _ ≤ (∫ t in Ioc T (2 * T), M *
          (fullWindowCount T R t ^ (2 * (k + 1)) / a + a * lostWindowCount T R t)) / T := by
        apply div_le_div_of_nonneg_right _ hp.le
        apply integral_mono_ae (h1.sub h2).abs
          (((hpow.div_const a).add (hbI.const_mul a)).const_mul M)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact window_tuples_deletion hbox hM.le hb ha hT.1 hT.2 (Ioc_subset_Icc_self ht)
      _ = _ := by
        rw [integral_const_mul, integral_add (hpow.div_const a) (hbI.const_mul a),
          integral_div, integral_const_mul]
        ring
  have hsmall : M * (a * (∫ t, lostWindowCount T R t ∂heightMeasure T)) < ε / 2 := by
    have ht := (lt_div_iff₀ (show 0 < 2 * M * a by positivity)).mp hLost
    nlinarith only [ht]
  rw [Real.dist_eq, sub_zero]
  calc
    _ ≤ _ := hbound
    _ ≤ M * (C / a + a * (∫ t, lostWindowCount T R t ∂heightMeasure T)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (div_le_div_of_nonneg_right hPow ha.le) le_rfl) hM.le
    _ < _ := by
      rw [mul_add]
      linarith only [haε, hsmall]

/-- Full fixed-order physical GUE follows from its simple-critical restriction
at the ordinary zero density and the published fixed-width moment inputs. -/
theorem conditionI_of_simpleCriticalConditionI (h : SimpleCriticalConditionI)
    (hwin : ∀ r : ℝ, 0 < r → ∀ p : ℕ, BoundedRankWindowMoment r p) : ConditionI := by
  intro k f hf hs
  have hd := height_test_difference_tendsto_zero h hwin hf hs
  simpa only [sub_add_cancel, zero_add] using hd.add (h k f hf hs)

open MontgomeryLocalMass

private def dyadicHeightCopies (T : ℝ) : Finset (Copies (3 * T)) :=
  Finset.univ.filter (fun i => T < copyOrdinate (3 * T) i ∧ copyOrdinate (3 * T) i ≤ 2 * T)

/-- Simple critical-line occurrences among the actual dyadic labels. -/
def dyadicSimpleCriticalHeightCount (T : ℝ) : ℕ := by
  classical
  exact (dyadicHeightCopies T ∩ simpleCriticalCopies (3 * T)).card

private def dyadicLostCopies (T : ℝ) : Finset (Copies (3 * T)) := by
  classical
  exact dyadicHeightCopies T \ simpleCriticalCopies (3 * T)

private theorem card_dyadicHeightCopies {T : ℝ} (hT : 0 ≤ T) :
    (dyadicHeightCopies T).card = Ncount T (2 * T) := by
  classical
  let D := dyadicHeightCopies T
  let e : D ≃ WindowCopies T (2 * T) :=
    { toFun := fun i =>
        ⟨⟨i.1.1.1, by
          have hi := (Finset.mem_filter.mp i.2).2
          rw [Set.Finite.mem_toFinset]
          exact ⟨(mem_cutoff.mp i.1.1.2).1, hi⟩⟩, i.1.2⟩
      invFun := fun i =>
        let hi := (Set.Finite.mem_toFinset _).mp i.1.2
        ⟨⟨⟨i.1.1, mem_cutoff.mpr ⟨hi.1, hT.trans_lt hi.2.1, by linarith [hi.2.2]⟩⟩, i.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← card_windowCopies T (2 * T)]
  simpa only [Fintype.card_coe, D] using Fintype.card_congr e

private theorem card_dyadic_partition {T : ℝ} (hT : 0 ≤ T) :
    dyadicSimpleCriticalHeightCount T + (dyadicLostCopies T).card = Ncount T (2 * T) := by
  classical
  let D := dyadicHeightCopies T
  let K := simpleCriticalCopies (3 * T)
  have hsub : D ∩ K ⊆ D := Finset.inter_subset_left
  have h : (D \ K).card = D.card - (D ∩ K).card := by
    rw [Finset.card_sdiff, Finset.inter_comm]
  have hd : (D ∩ K).card ≤ D.card := Finset.card_le_card hsub
  change (D ∩ K).card + (D \ K).card = Ncount T (2 * T)
  rw [← card_dyadicHeightCopies hT]
  change (D ∩ K).card + (D \ K).card = D.card
  omega

private theorem one_label_window_integral_lower {T γ w : ℝ} (hw : 0 ≤ w) (hwT : w ≤ T)
    (hγ : γ ∈ Icc T (2 * T)) :
    w ≤ ∫ t in Ioc T (2 * T), (Icc (γ - w) (γ + w)).indicator (fun _ => (1 : ℝ)) t := by
  let s := max T (γ - w)
  have hsT : T ≤ s := le_max_left _ _
  have hsγ : s ≤ γ := max_le hγ.1 (sub_le_self _ hw)
  have hs₂ : s ≤ 2 * T - w := max_le (by linarith) (by linarith [hγ.2])
  have hsub : Ioc s (s + w) ⊆ Icc (γ - w) (γ + w) ∩ Ioc T (2 * T) := by
    intro t ht
    exact ⟨⟨(le_max_right T (γ - w)).trans ht.1.le, by linarith [ht.2]⟩,
      ⟨hsT.trans_lt ht.1, by linarith [ht.2]⟩⟩
  change w ≤ ∫ t in Ioc T (2 * T), (Icc (γ - w) (γ + w)).indicator (1 : ℝ → ℝ) t
  rw [integral_indicator_one measurableSet_Icc, measureReal_restrict_apply measurableSet_Icc]
  calc
    _ = volume.real (Ioc s (s + w)) := by
      rw [Real.volume_real_Ioc, show s + w - s = w by ring, max_eq_left hw]
    _ ≤ _ := measureReal_mono hsub
      (ne_top_of_le_ne_top (by simp : volume (Icc (γ - w) (γ + w)) ≠ ⊤)
        (measure_mono inter_subset_left))

private theorem lost_dyadic_fraction_le_windowMean {T : ℝ} (hT : 1 < T)
    (hw : 1 / unfoldingScale T ≤ T) :
    ((dyadicLostCopies T).card : ℝ) / (T * unfoldingScale T) ≤
      ∫ t, lostWindowCount T 1 t ∂heightMeasure T := by
  classical
  let U := 3 * T
  let K := simpleCriticalCopies U
  let L := unfoldingScale T
  let w := 1 / L
  let pulse (i : Copies U) := (Icc (copyOrdinate U i - w) (copyOrdinate U i - -w)).indicator
    (fun _ : ℝ => (1 : ℝ))
  have hp : 0 < T := zero_lt_one.trans hT
  have hL : 0 < L := DyadicAnchoredSinePairs.scale_pos hT
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hi (i : Copies U) : IntegrableOn (pulse i) (Ioc T (2 * T)) := by
    exact (integrableOn_const (by simp)).indicator measurableSet_Icc
  have hsub : dyadicLostCopies T ⊆ Finset.univ \ K := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩
  rw [integral_height_eq_Ioc hp]
  change ((dyadicLostCopies T).card : ℝ) / (T * L) ≤
    (∫ t in Ioc T (2 * T), ∑ i ∈ Finset.univ \ K, pulse i t) / T
  rw [integral_finsetSum _ (fun i _ => hi i)]
  calc
    _ = (∑ _i ∈ dyadicLostCopies T, w) / T := by
      simp only [Finset.sum_const, nsmul_eq_mul, w]
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hp.le
      calc
        _ ≤ ∑ i ∈ dyadicLostCopies T, ∫ t in Ioc T (2 * T), pulse i t := by
          apply Finset.sum_le_sum
          intro i hi
          have hγ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
          simpa only [pulse, sub_neg_eq_add] using
            one_label_window_integral_lower hw0 hw (show copyOrdinate U i ∈ Icc T (2 * T)
              from ⟨hγ.1.le, hγ.2⟩)
        _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro i _ _
          apply integral_nonneg
          intro t
          simp only [pulse, Set.indicator_apply, Pi.zero_apply]
          split_ifs <;> norm_num

/-- The first simple-critical sine intensity forces dyadic density one. -/
theorem dyadic_simpleCritical_density_of_firstIntensity (h : SimpleCriticalFirstIntensity) :
    Tendsto (fun T => (dyadicSimpleCriticalHeightCount T : ℝ) / (Ncount T (2 * T) : ℝ))
      atTop (𝓝 1) := by
  have hD : Tendsto (fun T => (Ncount T (2 * T) : ℝ) / (T * unfoldingScale T)) atTop (𝓝 1) := by
    apply DyadicAnchoredSinePairs.anchor_intensity_one.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [DyadicAnchoredSinePairs.block_mass hT]
  have ht := lostWindowMean_tendsto_zero h (show (0 : ℝ) ≤ 1 by norm_num)
  have hbad : Tendsto (fun T => ((dyadicLostCopies T).card : ℝ) / (T * unfoldingScale T))
      atTop (𝓝 0) := by
    apply squeeze_zero' _ _ ht
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
      exact div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (zero_lt_one.trans hT).le (DyadicAnchoredSinePairs.scale_pos hT).le)
    · filter_upwards [eventually_radius_inside (show (0 : ℝ) ≤ 1 by norm_num)] with T hT
      exact lost_dyadic_fraction_le_windowMean hT.1 hT.2.le
  have hlim := (hD.sub hbad).div hD one_ne_zero
  simp only [sub_zero, div_one] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), DyadicAnchoredSinePairs.block_mass_pos] with T hT hD'
  rw [DyadicAnchoredSinePairs.block_mass (zero_lt_one.trans hT).le] at hD'
  have hp : T * unfoldingScale T ≠ 0 :=
    (mul_pos (zero_lt_one.trans hT) (DyadicAnchoredSinePairs.scale_pos hT)).ne'
  have hc : (dyadicSimpleCriticalHeightCount T : ℝ) + ((dyadicLostCopies T).card : ℝ) =
      (Ncount T (2 * T) : ℝ) := by exact_mod_cast card_dyadic_partition (zero_lt_one.trans hT).le
  change (((Ncount T (2 * T) : ℝ) / (T * unfoldingScale T)) -
      ((dyadicLostCopies T).card : ℝ) / (T * unfoldingScale T)) /
        ((Ncount T (2 * T) : ℝ) / (T * unfoldingScale T)) = _
  rw [← sub_div, show (Ncount T (2 * T) : ℝ) - ((dyadicLostCopies T).card : ℝ) =
    (dyadicSimpleCriticalHeightCount T : ℝ) by linarith only [hc]]
  field_simp [hp, hD'.ne', (DyadicAnchoredSinePairs.scale_pos hT).ne']

#print axioms conditionI_of_simpleCriticalConditionI
#print axioms dyadic_simpleCritical_density_of_firstIntensity

end RiemannResearch.Analysis.AriasRodgersHeight
