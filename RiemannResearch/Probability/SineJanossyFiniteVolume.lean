import RiemannResearch.Probability.JanossyInsertion
import RiemannResearch.Probability.SineJanossyPositionLaw
import Mathlib.Data.List.FinRange
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! # Restricting sine Janossy densities

The exponential of insertion against minus the restricted Lebesgue measure
is the Janossy inclusion–exclusion expansion. Integrating out an exterior
shell cancels its negative insertion. This gives the pointwise restriction
formula and the mass of every bounded window, including null windows.
For the analytic interpretation see Soshnikov, *Determinantal random point
fields*, Theorem 3 and (1.36)–(1.39), https://arxiv.org/abs/math/0002099.
-/
noncomputable section
open Set MeasureTheory Function
open scoped Topology BigOperators BoundedContinuousFunction ENNReal NNReal
namespace RiemannResearch.Probability.OrderedPalm.Janossy
open RiemannResearch.Probability.JanossyInsertion
open RiemannResearch.Analysis.DysonFourPoint

private def gramValue (s : Bag) : ℝ := by
  classical
  let a : Multiset ℝ := s
  exact if a.Nodup then (sineGram (fun i : a.toFinset => i.val)).det else 0

private theorem gram_pack {n : ℕ} (x : Fin n → ℝ) : gramValue (pack x) = (sineGram x).det := by
  classical
  let a : Multiset ℝ := pack x
  have hn : a.Nodup ↔ Injective x := List.nodup_ofFn
  have hm (v : ℝ) : v ∈ a.toFinset ↔ ∃ i, x i = v := by simp [a,pack,List.mem_ofFn]
  by_cases hx : Injective x
  · let e : Fin n ≃ ↥a.toFinset := Equiv.ofBijective
      (fun i => ⟨x i,(hm _).2 ⟨i,rfl⟩⟩) ⟨fun _ _ h => hx (congrArg Subtype.val h),
        fun v => by obtain ⟨i,hi⟩ := (hm _).1 v.property; exact ⟨i,Subtype.ext hi⟩⟩
    change (if a.Nodup then _ else _) = _
    rw [if_pos (hn.2 hx)]
    exact (Matrix.det_submatrix_equiv_self e (sineGram (fun i : a.toFinset => i.val))).symm
  · change (if a.Nodup then _ else _) = _
    rw [if_neg (fun h => hx (hn.1 h))]
    unfold Injective at hx
    push Not at hx
    obtain ⟨i,j,hij,hne⟩ := hx
    exact (Matrix.det_zero_of_row_eq hne (funext fun k => by simp [sineGram,hij])).symm

private def gram : Tests :=
  BoundedContinuousFunction.ofNormedAddCommGroup gramValue (by
    apply continuous_on_bags
    intro n
    simp_rw [gram_pack]
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact Real.continuous_sinc.comp (continuous_const.mul ((continuous_apply i).sub (continuous_apply j))))
    1 (fun s => by obtain ⟨n,x,rfl⟩ := exists_pack s; rw [gram_pack]; exact norm_sineGram_det_le_one x)

private theorem extend_pack {k j : ℕ} (x : Fin k → ℝ) (y : Fin j → ℝ) :
    insertTuple (pack x) y = pack (Fin.append x y) := by
  change (pack y : Multiset ℝ) + pack x = _
  rw [add_comm]
  simp [pack,List.ofFn_fin_append]

private theorem gram_extend {k j : ℕ} (x : Fin k → ℝ) (y : Fin j → ℝ) :
    gram (insertTuple (pack x) y) = (sineGram (Sum.elim x y)).det := by
  change gramValue _ = _
  rw [extend_pack,gram_pack]
  let e : Fin k ⊕ Fin j ≃ Fin (k+j) := finSumFinEquiv
  have he : sineGram (Sum.elim x y) = (sineGram (Fin.append x y)).submatrix e e := by
    ext a b
    cases a <;> cases b <;> simp [sineGram,e,Matrix.submatrix]
  rw [he,Matrix.det_submatrix_equiv_self]

private def ins (W : Window) := W.length • op (W.uniform : Measure ℝ)

private theorem ins_apply (W : Window) (f : Tests) (s : Bag) :
    ins W f s = ∫ y in W.carrier, f (JanossyInsertion.insert y s) := by
  let M : FiniteMeasure ℝ := ⟨volume.restrict W.carrier, ⟨by
    rw [Measure.restrict_apply_univ]
    obtain ⟨l,u,hw⟩ := W.bounded
    exact (measure_mono hw).trans_lt (measure_Icc_lt_top (μ := volume))⟩⟩
  have h := congrArg (fun m : FiniteMeasure ℝ => (m : Measure ℝ)) M.self_eq_mass_smul_normalize
  change _ = ∫ y, f (JanossyInsertion.insert y s) ∂(M : Measure ℝ)
  rw [h]
  change _ = ∫ y, f (JanossyInsertion.insert y s) ∂((M.mass : ℝ≥0∞) • (W.uniform : Measure ℝ))
  rw [integral_smul_measure]
  change W.length * _ = (M.mass : ℝ) * _
  have hm : (M.mass : ℝ) = W.length := by
    change ((volume.restrict W.carrier) univ).toReal = volume.real W.carrier
    rw [Measure.restrict_apply_univ]; rfl
  rw [← hm]
  rfl

private theorem ins_decompose (A D B : Window)
    (hd : Disjoint A.carrier D.carrier) (hu : A.carrier ∪ D.carrier = B.carrier) :
    ins B = ins A + ins D := by
  ext f s
  change ins B f s = ins A f s + ins D f s
  simp only [ins_apply, ← hu, Measure.restrict_union hd D.measurable]
  apply integral_add_measure
  all_goals
    apply Integrable.mono' (g := fun _ => ‖f‖)
    · apply integrableOn_const
      · first | obtain ⟨l,u,hw⟩ := A.bounded; exact ((measure_mono hw).trans_lt (measure_Icc_lt_top (μ := volume))).ne
              | obtain ⟨l,u,hw⟩ := D.bounded; exact ((measure_mono hw).trans_lt (measure_Icc_lt_top (μ := volume))).ne
      · simp
    · exact (f.continuous.comp (continuous_insert_point s)).aestronglyMeasurable
    · exact ae_of_all _ fun _ => f.norm_coe_le_norm _

def janossyTest (W : Window) : Tests := NormedSpace.exp (-ins W) gram

theorem janossyTest_pack {k : ℕ} (W : Window) (x : Fin k → ℝ) :
    janossyTest W (pack x) = density W x := by
  unfold janossyTest ins
  rw [← neg_smul, exp_op_apply]
  simp only [density, gram_extend]

/-- Pointwise Janossy consistency, in the normalized window coordinates
used by the trajectory. The exterior volume factor converts the integral
back to Lebesgue measure on the shell. -/
theorem density_restrict (A D B : Window) (hd : Disjoint A.carrier D.carrier)
    (hu : A.carrier ∪ D.carrier = B.carrier) {k : ℕ} (x : Fin k → ℝ) :
    density A x = ∑' l : ℕ, (D.length^l / l.factorial) *
      ∫ y : Fin l → ℝ, density B (Fin.append x y)
        ∂Measure.pi (fun _ : Fin l => (D.uniform : Measure ℝ)) := by
  have hc : Commute (ins D) (ins A) :=
    ((op_commute (D.uniform : Measure ℝ) (A.uniform : Measure ℝ)).smul_left _).smul_right _
  have he : NormedSpace.exp (ins D) * NormedSpace.exp (-ins B) = NormedSpace.exp (-ins A) := by
    rw [ins_decompose A D B hd hu, ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)]
    · congr 1
      abel
    · exact (hc.add_right (Commute.refl _)).neg_right
    all_goals rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _
  rw [← janossyTest_pack]
  change NormedSpace.exp (-ins A) gram (pack x) = _
  rw [← he, mul_apply_eq_comp]
  change NormedSpace.exp (D.length • op (D.uniform : Measure ℝ)) (janossyTest B) (pack x) = _
  rw [exp_op_apply]
  simp only [extend_pack,janossyTest_pack]

/-- Total finite-volume Janossy mass, summed over all particle numbers. -/
theorem density_normalization (W : Window) :
    (∑' k : ℕ, (W.length^k / k.factorial) *
      ∫ y : Fin k → ℝ, density W y ∂Measure.pi (fun _ : Fin k => (W.uniform : Measure ℝ))) = 1 := by
  let A : Window := ⟨∅,MeasurableSet.empty,0,0,empty_subset _⟩
  let x : Fin 0 → ℝ := Fin.elim0
  have h := density_restrict A W W (by simp [A]) (by simp [A]) x
  have hzero : density A x = 1 := by
    have ha : A.length = 0 := by simp [Window.length,A,Measure.real]
    unfold density
    rw [tsum_eq_single 0]
    · simp
    · intro b hb
      simp [ha, zero_pow hb]
  have he {k : ℕ} (y : Fin k → ℝ) : density W (Fin.append x y) = density W y := by
    rw [← janossyTest_pack, ← janossyTest_pack, ← extend_pack]
    congr 1
    simp [insertTuple,pack,x]
  simpa only [hzero,he] using h.symm

theorem continuous_density (W : Window) (k : ℕ) :
    Continuous (fun x : Fin k → ℝ => density W x) := by
  simp_rw [← janossyTest_pack]
  exact (janossyTest W).continuous.comp (continuous_pack k)

theorem density_uniform_bound (W : Window) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k (x : Fin k → ℝ), ‖density W x‖ ≤ C := by
  exact ⟨‖janossyTest W‖, norm_nonneg _, fun k x =>
    janossyTest_pack W x ▸ (janossyTest W).norm_coe_le_norm _⟩

theorem density_zero_of_collision {k : ℕ} (W : Window) {x : Fin k → ℝ}
    {i j : Fin k} (hij : i ≠ j) (h : x i = x j) : density W x = 0 := by
  unfold density
  have hd (n : ℕ) (y : Fin n → ℝ) : (sineGram (Sum.elim x y)).det = 0 := by
    apply Matrix.det_zero_of_row_eq (i := Sum.inl i) (j := Sum.inl j)
    · exact fun he => hij (Sum.inl.inj he)
    · funext b
      simp [sineGram,h]
  simp [hd]

/-- Spectral data used in the finite-window Janossy formula of Soshnikov
(1.36). The same resolvent kernel occurs at every order. The factorization
and the spectral bounds are the external operator-theoretic inputs. -/
structure ResolventFormula (W : Window) where
  eigenvalue : ℕ → ℝ
  eigenvalue_mem : ∀ i, eigenvalue i ∈ Icc (0:ℝ) 1
  product_converges : Multipliable (fun i : ℕ => 1 - eigenvalue i)
  kernel : ℝ → ℝ → ℝ
  minors (k : ℕ) : ∀ᵐ x : Fin k → ℝ ∂Measure.pi (fun _ => (W.uniform : Measure ℝ)),
    (Matrix.of (fun i j => kernel (x i) (x j))).PosSemidef ∧
    density W x = (∏' i : ℕ, (1 - eigenvalue i)) * (Matrix.of (fun i j => kernel (x i) (x j))).det

/-- Positivity of the signed expansion follows from the local Fredholm
minor formula without a probability on configurations. -/
theorem ResolventFormula.density_nonnegative {W : Window} (h : ResolventFormula W) (k : ℕ) :
    ∀ᵐ x : Fin k → ℝ ∂Measure.pi (fun _ => (W.uniform : Measure ℝ)), 0 ≤ density W x := by
  filter_upwards [h.minors k] with x hx
  rw [hx.2]
  apply mul_nonneg _ hx.1.det_nonneg
  exact ge_of_tendsto' h.product_converges.hasProd (fun _ => Finset.prod_nonneg fun i _ => sub_nonneg.mpr (h.eigenvalue_mem i).2)


def mass (W : Window) (f : Tests) : ℝ := NormedSpace.exp (ins W) f 0

theorem mass_series (W : Window) (f : Tests) :
    mass W f = ∑' k : ℕ, (W.length^k / k.factorial) *
       ∫ x : Fin k → ℝ, f (pack x) ∂Measure.pi (fun _ => (W.uniform : Measure ℝ)) := by
  unfold mass ins
  rw [exp_op_apply]
  simp only [insertTuple,add_zero]

theorem mass_restrict (A D W : Window) (hd : Disjoint A.carrier D.carrier)
    (hu : A.carrier ∪ D.carrier = W.carrier) :
    mass D (janossyTest W) = windowSeries A.uniform A.length := by
  rw [mass_series, ← density_zero A (Fin.elim0 : Fin 0 → ℝ),density_restrict A D W hd hu]
  apply tsum_congr
  intro k
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro y
  change janossyTest W (pack y) = density W (Fin.append (Fin.elim0 : Fin 0 → ℝ) y)
  rw [← janossyTest_pack, ← extend_pack]
  simp [insertTuple,pack]

/-- The signed mass of the sector containing exactly n particles. -/
def countMass (W : Window) (n : ℕ) : ℝ := W.length^n / n.factorial *
  ∫ x : Fin n → ℝ, density W x ∂Measure.pi (fun _ => (W.uniform : Measure ℝ))

private theorem countMass_power (W : Window) (n : ℕ) : countMass W n =
    (n.factorial : ℝ)⁻¹ * ((ins W ^ n) (janossyTest W)) 0 := by
  rw [show ins W ^ n = W.length^n • (op (W.uniform : Measure ℝ)^n) from smul_pow ..]
  change _ = (n.factorial : ℝ)⁻¹ * (W.length^n * ((op (W.uniform : Measure ℝ)^n) (janossyTest W)) 0)
  rw [op_pow_apply]
  simp only [insertTuple,add_zero,janossyTest_pack,countMass]
  ring

private theorem exp_cancel_window (W : Window) :
    NormedSpace.exp (ins W) * NormedSpace.exp (-ins W) = 1 := by
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) ((Commute.refl (ins W)).neg_right),
    add_neg_cancel, NormedSpace.exp_zero]
  all_goals rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _

/-- All factorial count moments of a single finite window follow from the
signed Janossy expansion itself. The identity does not use a global field. -/
theorem countMass_binomial (W : Window) (r : ℕ) :
    HasSum (fun n => (n.choose r : ℝ) * countMass W n)
      (W.length^r / r.factorial * windowMean W.uniform r) := by
  let A := ins W
  let L : (Tests →L[ℝ] Tests) →L[ℝ] ℝ :=
    (BoundedContinuousFunction.evalCLM ℝ 0).comp ((A^r).comp (ContinuousLinearMap.apply ℝ Tests (janossyTest W)))
  have hs := L.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have hstop : L (NormedSpace.exp A) = W.length^r * windowMean W.uniform r := by
    change ((ins W)^r) ((NormedSpace.exp (ins W) * NormedSpace.exp (-ins W)) gram) 0 = _
    rw [exp_cancel_window]
    change ((ins W)^r) gram 0 = _
    rw [show ins W ^ r = W.length^r • (op (W.uniform : Measure ℝ)^r) from smul_pow ..]
    change W.length^r * ((op (W.uniform : Measure ℝ)^r) gram) 0 = _
    rw [op_pow_apply]
    simp only [insertTuple,add_zero]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x => gram_pack x)
  rw [hstop] at hs
  apply (hasSum_nat_add_iff' r).1
  have hsmall : (∑ i ∈ Finset.range r, (i.choose r : ℝ) * countMass W i) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
  rw [hsmall,sub_zero]
  have h := hs.mul_left ((r.factorial : ℝ)⁻¹)
  rw [show W.length^r / r.factorial * windowMean W.uniform r =
    (r.factorial : ℝ)⁻¹ * (W.length^r * windowMean W.uniform r) by ring]
  suffices hfun : (fun n : ℕ => ((n+r).choose r : ℝ) * countMass W (n+r)) =
      (fun k : ℕ => (r.factorial : ℝ)⁻¹ * L ((k.factorial : ℝ)⁻¹ • A^k)) by
    rw [hfun]
    exact h
  funext k
  rw [countMass_power,Nat.cast_choose ℝ (by omega : r ≤ k+r),Nat.add_sub_cancel]
  have hl (T : Tests →L[ℝ] Tests) : L T = ((A^r) (T (janossyTest W))) 0 := rfl
  rw [hl,ContinuousLinearMap.smul_apply, map_smul]
  change _ = (r.factorial : ℝ)⁻¹ * ((k.factorial : ℝ)⁻¹ * ((A^r * A^k) (janossyTest W)) 0)
  rw [← pow_add, Nat.add_comm r k]
  dsimp only [A]
  field_simp


/-- info: 'RiemannResearch.Probability.OrderedPalm.Janossy.density_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms density_restrict

/-- info: 'RiemannResearch.Probability.OrderedPalm.Janossy.density_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms density_normalization

end RiemannResearch.Probability.OrderedPalm.Janossy
