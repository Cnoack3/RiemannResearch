import RiemannResearch.RH.ParetoSparseCrossGram
import RiemannResearch.RH.ParetoStepIsometry
import RiemannResearch.RH.QCovarianceInvertibility
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The continuum Gram of the rescaled Pareto divisor columns
The mesh cells line up with all the jumps. The coordinate error is exactly the
same sawtooth divided by the conductor. We integrate on the whole positive
half-line. The density is absorbed into the two factors.
Source: the sparse composite construction in `COMPOSITE_PARETO_PALM.md`.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.SparseComposite
open ArithmeticCumulative
open CRTCarryArithmetic (residueFraction_nonneg residueFraction_lt_one
  residueFraction_eq_div_sub_quotient)

def continuumRow (d : ℕ) (x : ℝ) := Int.fract (x/d) / x
def meshRow (p d : ℕ) (x : ℝ) := residueFraction (p*d) ⌊(p:ℝ)*x⌋₊ / x

def continuumGramEntry (d e : ℕ) : ℝ :=
  ∫ x in Ioi (0:ℝ), continuumRow d x * continuumRow e x

/-- Exact discrepancy at every point, including a discontinuity of either row. -/
theorem mesh_residue_exact {p d : ℕ} (hp : 0 < p) (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    Int.fract (x / d) = residueFraction (p*d) ⌊(p:ℝ)*x⌋₊ +
      Int.fract ((p:ℝ)*x) / ((p:ℝ)*d) := by
  have hp' : (p:ℝ) ≠ 0 := by positivity
  have hd' : (d:ℝ) ≠ 0 := by positivity
  have hpx : 0 ≤ (p:ℝ)*x := mul_nonneg (Nat.cast_nonneg _) hx
  have he : (p:ℝ)*x / ((p*d:ℕ):ℝ) = x/d := by push_cast; field_simp
  have hfl : ⌊x / (d:ℝ)⌋ = ((⌊(p:ℝ)*x⌋₊ / (p*d) : ℕ) : ℤ) := by
    rw [← he, Int.floor_div_natCast, ← Int.natCast_floor_eq_floor hpx]
    norm_cast
  rw [residueFraction_eq_div_sub_quotient _ _ (Nat.mul_pos hp hd)]
  simp only [Int.fract, hfl, Int.cast_natCast, Nat.cast_mul,
    ← natCast_floor_eq_intCast_floor hpx]
  field_simp [hp',hd']; ring

private theorem measurable_continuumRow (d : ℕ) : Measurable (continuumRow d) :=
  (measurable_id.div_const (d:ℝ)).fract.div measurable_id

private theorem measurable_meshRow (p d : ℕ) : Measurable (meshRow p d) := by
  apply Measurable.div _ measurable_id
  exact (measurable_of_countable (f := residueFraction (p*d))).comp
    (Nat.measurable_floor.comp (measurable_const.mul measurable_id))

private theorem row_bound {y x : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hyx : y ≤ x) :
    |y/x| ≤ 2/(x+1) := by
  rw [abs_of_nonneg (div_nonneg hy hx.le), div_le_div_iff₀ hx (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hy1 hx.le]

private theorem continuum_num_le {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    Int.fract (x/d) ≤ x := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hf := Int.floor_nonneg.mpr (div_nonneg hx (Nat.cast_nonneg d))
  have hfr : 0 ≤ ((⌊x/(d:ℝ)⌋ : ℤ):ℝ) := by exact_mod_cast hf
  have : x/(d:ℝ) ≤ x := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  simp only [Int.fract]
  linarith

private theorem continuum_bound {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 < x) :
    |continuumRow d x| ≤ 2/(x+1) :=
  row_bound hx (Int.fract_nonneg _) (Int.fract_lt_one _).le (continuum_num_le hd hx.le)

private theorem mesh_bound {p d : ℕ} (hp : 0 < p) (hd : 0 < d) {x : ℝ} (hx : 0 < x) :
    |meshRow p d x| ≤ 2/(x+1) := by
  apply row_bound hx (residueFraction_nonneg _ _)
    (residueFraction_lt_one _ _ (Nat.mul_pos hp hd)).le
  have hh := mesh_residue_exact hp hd hx.le
  have hz : 0 ≤ Int.fract ((p:ℝ)*x) / ((p:ℝ)*d) :=
    div_nonneg (Int.fract_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  linarith [continuum_num_le hd hx.le]

private theorem envelope_integrable :
    IntegrableOn (fun x : ℝ => (2/(x+1))^2) (Ioi 0) := by
  have h : IntegrableOn (fun x : ℝ => 4 * (x+1)^(-2:ℝ)) (Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt (m:=1) (c:=0)
    (a:=(-2:ℝ)) (by norm_num) (by norm_num)).const_mul (4:ℝ)
  apply h.congr_fun _ measurableSet_Ioi
  intro x hx
  have hx' : 0 ≤ x+1 := by linarith [mem_Ioi.mp hx]
  change 4 * (x+1)^(-(2:ℝ)) = (2/(x+1))^2
  calc
    _ = 4 * ((x+1)^2)⁻¹ := congrArg (fun a : ℝ => 4*a)
      ((Real.rpow_neg hx' 2).trans (congrArg Inv.inv (Real.rpow_two (x+1))))
    _ = _ := by rw [div_pow]; norm_num [div_eq_mul_inv]

private theorem product_bound {a b r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) :
    ‖a*b‖ ≤ r^2 := by
  rw [Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem continuum_product_integrable {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    IntegrableOn (fun x => continuumRow d x * continuumRow e x) (Ioi 0) := by
  apply envelope_integrable.mono' ((measurable_continuumRow d).mul
    (measurable_continuumRow e)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  exact product_bound (continuum_bound hd hx) (continuum_bound he hx)

private theorem mesh_product_integrable {p d e : ℕ} (hp : 0 < p) (hd : 0 < d) (he : 0 < e) :
    IntegrableOn (fun x => meshRow p d x * meshRow p e x) (Ioi 0) := by
  apply envelope_integrable.mono' ((measurable_meshRow p d).mul
    (measurable_meshRow p e)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  exact product_bound (mesh_bound hp hd hx) (mesh_bound hp he hx)

/-- The change of variable from a physical Pareto column to its mesh on the
positive half-line. Its first cell contributes zero. -/
theorem mesh_energy_eq {p : ℕ} (hp : 0 < p) (f : ThresholdHilbert) :
    (∫ x in Ioi (0:ℝ), (hilbertSequence f ⌊(p:ℝ)*x⌋₊ / x)^2) = (p:ℝ)*‖f‖^2 := by
  let g := fun y : ℝ => hilbertSequence f ⌊y⌋₊ ^ 2 / y ^ 2
  have hs : (∫ y in Ioi (0:ℝ), g y) = ‖f‖^2 := by
    have hu : Ioi (0:ℝ) = Ici 1 ∪ Ioo 0 1 := by
      ext y; simp only [mem_Ioi,mem_Ici,mem_union,mem_Ioo]; constructor <;> intro h
      · by_cases hy : 1 ≤ y
        · exact Or.inl hy
        · exact Or.inr ⟨h,lt_of_not_ge hy⟩
      · rcases h with h|h
        · linarith
        · exact h.1
    rw [hu, integral_union_eq_left_of_forall measurableSet_Ioo (fun y hy => by
      simp [g, Nat.floor_eq_zero.mpr hy.2, hilbertSequence_zero]), integral_Ici_eq_integral_Ioi]
    exact (paretoStep_energy_identity _ (hilbertSequence_square_summable f)).trans
      (hilbert_norm_weighted_sq f).symm
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hh := integral_comp_mul_left_Ioi g 0 hp'
  simp only [mul_zero, smul_eq_mul, hs] at hh
  calc
    _ = ∫ x in Ioi (0:ℝ), (p:ℝ)^2 * g ((p:ℝ)*x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp [g]
      field_simp [hp'.ne', (mem_Ioi.mp hx).ne']
    _ = _ := by rw [integral_const_mul, hh]; field_simp [hp'.ne']

/-- Exact polarized energy, before passing to the limit. -/
theorem mesh_gram_eq {p d e : ℕ} (hp : 0 < p) (hd : 0 < d) (he : 0 < e) :
    (∫ x in Ioi (0:ℝ), meshRow p d x * meshRow p e x) =
      (p:ℝ) * inner ℝ (actualPrimeGenerator (p*d)) (actualPrimeGenerator (p*e)) := by
  let f := actualPrimeGenerator (p*d)
  let g := actualPrimeGenerator (p*e)
  let D := meshRow p d
  let E := meshRow p e
  have hD : IntegrableOn (fun x => D x*D x) (Ioi (0:ℝ)) := mesh_product_integrable hp hd hd
  have hE : IntegrableOn (fun x => E x*E x) (Ioi (0:ℝ)) := mesh_product_integrable hp he he
  have hDE : IntegrableOn (fun x => 2*(D x*E x)) (Ioi (0:ℝ)) :=
    (mesh_product_integrable hp hd he).const_mul (2:ℝ)
  have hAdd : IntegrableOn (fun x => D x*D x+2*(D x*E x)) (Ioi (0:ℝ)) := hD.add hDE
  have h1 : (∫ x in Ioi (0:ℝ), D x * D x) = (p:ℝ)*‖f‖^2 := by
    simpa only [D,meshRow,f,actualPrimeGenerator_sequence, sq] using mesh_energy_eq hp f
  have h2 : (∫ x in Ioi (0:ℝ), E x * E x) = (p:ℝ)*‖g‖^2 := by
    simpa only [E,meshRow,g,actualPrimeGenerator_sequence, sq] using mesh_energy_eq hp g
  have h3 : (∫ x in Ioi (0:ℝ), (D x*D x + 2*(D x*E x)) + E x*E x) =
      (p:ℝ)*‖f+g‖^2 := by
    rw [← mesh_energy_eq hp (f+g)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    simp only [f,g,D,E,meshRow,hilbertSequence_add, Pi.add_apply,actualPrimeGenerator_sequence]
    ring
  rw [integral_add hAdd hE, integral_add hD hDE, integral_const_mul, h1, h2,
    norm_add_sq_real] at h3
  change (∫ x in Ioi (0:ℝ), D x * E x) = (p:ℝ)*inner ℝ f g
  linarith only [h3]

theorem meshRow_tendsto {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun p : ℕ => meshRow p d x) atTop (𝓝 (continuumRow d x)) := by
  have hn : Tendsto (fun p : ℕ => (p:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun p : ℕ => (1 / (p:ℝ)) / d / x) atTop (𝓝 0) := by
    simpa only [zero_div] using ((tendsto_const_nhds.div_atTop hn :
      Tendsto (fun p : ℕ => (1:ℝ) / p) atTop (𝓝 0)).div_const (d:ℝ)).div_const x
  have herr : Tendsto (fun p : ℕ => continuumRow d x - meshRow p d x) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hsmall
    all_goals filter_upwards [eventually_ge_atTop 1] with p hp
    all_goals have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p from hp)
    all_goals simp only [continuumRow,meshRow,mesh_residue_exact hp hd hx.le,add_div,
      add_sub_cancel_left,← div_div]
    · exact div_nonneg
        (div_nonneg (div_nonneg (Int.fract_nonneg _) hp'.le) (Nat.cast_nonneg _)) hx.le
    · gcongr; exact (Int.fract_lt_one _).le
  simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds.sub herr :
    Tendsto (fun p : ℕ => continuumRow d x - (continuumRow d x - meshRow p d x))
      atTop (𝓝 (continuumRow d x - 0)))

/-- The complete rescaled Gram converges for all positive integer scales. -/
theorem rescaled_gram_tendsto {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    Tendsto (fun p : ℕ => (p:ℝ) * inner ℝ (actualPrimeGenerator (p*d))
      (actualPrimeGenerator (p*e))) atTop (𝓝 (continuumGramEntry d e)) := by
  have h : Tendsto (fun p : ℕ => ∫ x in Ioi (0:ℝ), meshRow p d x * meshRow p e x)
      atTop (𝓝 (continuumGramEntry d e)) := by
    apply tendsto_integral_of_dominated_convergence (fun x : ℝ => (2/(x+1))^2)
    · intro p
      exact ((measurable_meshRow p d).mul (measurable_meshRow p e)).aestronglyMeasurable
    · exact envelope_integrable
    · intro p
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
      rcases eq_or_ne p 0 with rfl|hp
      · simpa [meshRow, residueFraction] using sq_nonneg (2 / (x + 1))
      · exact product_bound (mesh_bound (Nat.pos_of_ne_zero hp) hd hx)
          (mesh_bound (Nat.pos_of_ne_zero hp) he hx)
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
      exact (meshRow_tendsto hd hx).mul (meshRow_tendsto he hx)
  exact h.congr' ((eventually_ge_atTop 1).mono fun p hp => mesh_gram_eq hp hd he)

end RiemannResearch.RH.Pareto.SparseComposite
