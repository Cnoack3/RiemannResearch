import RiemannResearch.Analysis.RoundedFourierCellParseval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Transferring linear mesh weights to nearest-node weights

On a cell of width δ, linear interpolation minus nearest-node interpolation
is the slope of a piecewise quadratic primitive times the node increment.
The primitive vanishes at both ends and is at most δ/8. Thus its pairing
with a differentiable Fourier weight gains a derivative of the weight.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Interval Topology
namespace RiemannResearch.Analysis.RoundedFourierCellParseval

/-- The signed integral of the linear-minus-nearest weight on a single cell,
before multiplication by the adjacent spectral node difference. -/
def hatBoxCell (w : ℝ → ℝ) (a δ : ℝ) : ℝ :=
  (∫ x in a..a + δ / 2, ((x - a) / δ) * w x) +
  (∫ x in a + δ / 2..a + δ, ((x - (a + δ)) / δ) * w x)

/-- The two half-cell derivative transfers share the same primitive value
at the common midpoint. -/
theorem hatBoxCell_eq_derivative {w w' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt w (w' x) x) (hc : Continuous w') (a δ : ℝ) (hδ : 0 < δ) :
    hatBoxCell w a δ =
    -((∫ x in a..a + δ / 2, ((x - a) ^ 2 / (2 * δ)) * w' x) +
      (∫ x in a + δ / 2..a + δ, ((x - (a + δ)) ^ 2 / (2 * δ)) * w' x)) := by
  have hw : Continuous w := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have ip (l u c : ℝ) :
      (∫ x in l..u, ((x - c) / δ) * w x) + (∫ x in l..u, ((x - c) ^ 2 / (2 * δ)) * w' x) =
        ((u - c) ^ 2 / (2 * δ)) * w u - ((l - c) ^ 2 / (2 * δ)) * w l := by
    have hder (x : ℝ) : HasDerivAt (fun y : ℝ => (y - c) ^ 2 / (2 * δ)) ((x - c) / δ) x := by
      have he : (x - c) / δ = (2 : ℝ) * (x - c) ^ 1 * 1 / (2 * δ) := by
        field_simp [hδ.ne'] <;> ring
      rw [he]
      exact (((hasDerivAt_id x).sub_const c).pow 2).div_const (2 * δ)
    rw [← intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun x => ((x - c) / δ) * w x)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun x => ((x - c) ^ 2 / (2 * δ)) * w' x)).intervalIntegrable _ _)]
    exact intervalIntegral.integral_deriv_mul_eq_sub (fun x _ => hder x) (fun x _ => hd x)
      ((by fun_prop : Continuous (fun x : ℝ => (x - c) / δ)).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  have hl := ip a (a + δ / 2) a
  have hr := ip (a + δ / 2) (a + δ) (a + δ)
  have hmid : (a + δ / 2 - a) ^ 2 / (2 * δ) = (a + δ / 2 - (a + δ)) ^ 2 / (2 * δ) := by ring
  rw [hmid] at hl
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, zero_mul, sub_zero, zero_sub] at hl hr
  unfold hatBoxCell
  linarith only [hl, hr]

private theorem halfVariation {w' : ℝ → ℝ} (hc : Continuous w') {l u c δ : ℝ}
    (hlu : l ≤ u) (hδ : 0 < δ) (h : ∀ x ∈ Icc l u, |x - c| ≤ δ / 2) :
    |∫ x in l..u, ((x - c) ^ 2 / (2 * δ)) * w' x| ≤ (δ / 8) * ∫ x in l..u, |w' x| := by
  rw [← intervalIntegral.integral_const_mul]
  calc
    _ ≤ ∫ x in l..u, |((x - c) ^ 2 / (2 * δ)) * w' x| := by
      exact intervalIntegral.norm_integral_le_integral_norm
        (f := fun x : ℝ => ((x - c) ^ 2 / (2 * δ)) * w' x) (μ := volume) hlu
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hlu
        ((by fun_prop : Continuous (fun x : ℝ =>
          |((x - c) ^ 2 / (2 * δ)) * w' x|)).intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun x : ℝ => δ / 8 * |w' x|)).intervalIntegrable _ _)
      intro x hx
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (x - c) ^ 2 / (2 * δ))]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply (div_le_iff₀ (by positivity : 0 < 2 * δ)).mpr
      have hs := pow_le_pow_left₀ (abs_nonneg (x - c)) (h x hx) 2
      rw [sq_abs] at hs
      nlinarith only [hs]

/-- Sharp cell-primitive uniform bound. Summing over a mesh replaces
the local right - hand side by the L¹ norm of the derivative. -/
theorem abs_hatBoxCell_le {w w' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt w (w' x) x) (hc : Continuous w') (a δ : ℝ) (hδ : 0 < δ) :
    |hatBoxCell w a δ| ≤ (δ / 8) * ∫ x in a..a + δ, |w' x| := by
  have h1 := halfVariation hc (l := a) (u := a + δ / 2) (c := a) (by linarith) hδ
    (fun x hx => abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have h2 := halfVariation hc (l := a + δ / 2) (u := a + δ) (c := a + δ) (by linarith) hδ
    (fun x hx => abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  rw [hatBoxCell_eq_derivative hd hc a δ hδ, abs_neg]
  apply (abs_add_le ..).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
    (hc.abs.intervalIntegrable _ _) (hc.abs.intervalIntegrable _ _)]

/-- The complete signed series of linear-minus-nearest cell corrections is
bounded by δ / 8 times the uniform node increment and the total variation of
the Fourier weight. There is no finite - frequency truncation. -/
theorem tsum_hatBoxCell_nodeDifferences_le {w w' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt w (w' x) x) (hc : Continuous w') (hi : Integrable w')
    (A : ℤ → ℝ) {B δ : ℝ} (hB : ∀ k, |A (k + 1) - A k| ≤ B) (hδ : 0 < δ) :
    Summable (fun k : ℤ => (A (k + 1) - A k) * hatBoxCell w ((k : ℝ) * δ) δ) ∧
    |∑' k : ℤ, (A (k + 1) - A k) * hatBoxCell w ((k : ℝ) * δ) δ| ≤
      B * (δ / 8) * (∫ x, |w' x|) := by
  let S := fun k : ℤ => Ioc ((k : ℝ) * δ) (((k : ℝ) + 1) * δ)
  have hm (k : ℤ) : MeasurableSet (S k) := measurableSet_Ioc
  have hdj : Pairwise (fun k l => Disjoint (S k) (S l)) := by
    intro k l hkl
    rcases lt_or_gt_of_ne hkl with h | h
    · apply Set.disjoint_left.mpr
      intro x hx hy
      have hk : (k : ℝ) + 1 ≤ l := by exact_mod_cast (show k + 1 ≤ l by omega)
      exact (not_lt_of_ge (hx.2.trans (mul_le_mul_of_nonneg_right hk hδ.le))) hy.1
    · apply Set.disjoint_left.mpr
      intro x hx hy
      have hl : (l : ℝ) + 1 ≤ k := by exact_mod_cast (show l + 1 ≤ k by omega)
      exact (not_lt_of_ge (hy.2.trans (mul_le_mul_of_nonneg_right hl hδ.le))) hx.1
  have hcover : (⋃ k, S k) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    refine ⟨⌈x / δ⌉ - 1, ?_⟩
    change (((⌈x / δ⌉ - 1 : ℤ) : ℝ) * δ < x) ∧ x ≤ ((((⌈x / δ⌉ - 1 : ℤ) : ℝ) + 1) * δ)
    push_cast
    constructor
    · apply (lt_div_iff₀ hδ).mp
      linarith [Int.ceil_lt_add_one (x / δ)]
    · rw [sub_add_cancel]
      exact (div_le_iff₀ hδ).mp (Int.le_ceil _)
  let M := fun k => ∫ x in S k, |w' x|
  have hmSum : HasSum M (∫ x, |w' x|) := by
    have h := hasSum_integral_iUnion hm hdj (f := fun x => |w' x|)
      (by simpa only [hcover, integrableOn_univ] using hi.abs)
    simpa only [hcover, setIntegral_univ, M] using h
  have hmajor := hmSum.mul_left (B * (δ / 8))
  let E := fun k : ℤ => (A (k + 1) - A k) * hatBoxCell w ((k : ℝ) * δ) δ
  have hB0 := (abs_nonneg (A (0 + 1) - A 0)).trans (hB 0)
  have he (k : ℤ) : |E k| ≤ B * (δ / 8) * M k := by
    have h := abs_hatBoxCell_le hd hc ((k : ℝ) * δ) δ hδ
    rw [intervalIntegral.integral_of_le (by linarith : (k : ℝ) * δ ≤ (k : ℝ) * δ + δ)] at h
    change |(A (k + 1) - A k) * _| ≤ _
    rw [abs_mul, mul_assoc]
    apply mul_le_mul (hB k) _ (abs_nonneg _) hB0
    simpa only [M, S, add_mul, one_mul] using h
  have hE : Summable E := Summable.of_norm_bounded hmajor.summable
    (fun k => by simpa only [Real.norm_eq_abs] using he k)
  refine ⟨hE, ?_⟩
  change |∑' k, E k| ≤ _
  calc
    _ ≤ ∑' k, |E k| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hE.norm
    _ ≤ ∑' k, B * (δ / 8) * M k := hE.abs.tsum_le_tsum he hmajor.summable
    _ = _ := hmajor.tsum_eq


/-- Linear interpolation between surrounding nodes minus nearest-node
sampling, at a dimensionless mesh coordinate. -/
def linearMinusNearest (A : ℤ → ℝ) (z : ℝ) : ℝ :=
  (1 - (z - (⌊z⌋ : ℝ))) * A ⌊z⌋ + (z - (⌊z⌋ : ℝ)) * A (⌊z⌋+1) - A (round z)

private theorem linearMinusNearest_cell (A : ℤ → ℝ) (k : ℤ) {z : ℝ}
    (hz : (k : ℝ) ≤ z ∧ z < (k : ℝ) + 1) :
    linearMinusNearest A z = (A (k + 1) - A k) *
      (if z < (k : ℝ) + 1 / 2 then z - (k : ℝ) else z - ((k : ℝ) + 1)) := by
  have hk : ⌊z⌋ = k := Int.floor_eq_iff.mpr hz
  by_cases hm : z < (k : ℝ) + 1 / 2
  · have hr : round z = k := round_eq_iff.mpr ⟨by linarith [hz.1],hm⟩
    simp only [linearMinusNearest, hk, hr, if_pos hm]; ring
  · have hr : round z = k + 1 := round_eq_iff.mpr (by
      push_cast; exact ⟨by linarith, by linarith [hz.2]⟩)
    simp only [linearMinusNearest, hk, hr, if_neg hm]; ring

private theorem linearMinusNearest_measurable (A : ℤ → ℝ) : Measurable (linearMinusNearest A) := by
  have m : Measurable (Int.floor : ℝ → ℤ) := Int.measurable_floor
  have ma := measurable_of_countable A
  have mz := (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp m
  have mh := measurable_id.sub mz
  have mr : Measurable (fun x : ℝ => round x) := by
    simp_rw [round_eq]
    exact m.comp (measurable_id.add_const _)
  exact (((measurable_const.sub mh).mul (ma.comp m)).add
    (mh.mul (ma.comp (m.add_const 1)))).sub (ma.comp mr)

private theorem linearMinusNearest_bound (A : ℤ → ℝ) {B : ℝ}
    (hB : ∀ k, |A (k + 1) - A k| ≤ B) (z : ℝ) : |linearMinusNearest A z| ≤ B := by
  let k := ⌊z⌋
  have hz : (k : ℝ) ≤ z ∧ z < (k : ℝ) + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  rw [linearMinusNearest_cell A k hz, abs_mul]
  have h : |if z < (k : ℝ) + 1 / 2 then z - (k : ℝ) else z - ((k : ℝ) + 1)| ≤ 1 := by
    split_ifs <;> exact abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (by simpa using hB k)

/-- The integrated difference of the linear and nearest-node rules is
exactly the signed sum of cell corrections. This identity includes all
mesh nodes and both orientations. -/
theorem integral_linearMinusNearest_eq {w : ℝ → ℝ} (hw : Integrable w)
    (A : ℤ → ℝ) {B δ : ℝ} (hB : ∀ k, |A (k + 1) - A k| ≤ B) (hδ : 0 < δ) :
    (∫ x, w x * linearMinusNearest A (x / δ)) =
      ∑' k : ℤ, (A (k + 1) - A k) * hatBoxCell w ((k : ℝ) * δ) δ := by
  let F := fun x : ℝ => w x * linearMinusNearest A (x / δ)
  let J := fun x : ℝ => ⌊x / δ⌋
  have hJ : Measurable J := Int.measurable_floor.comp (measurable_id.div_const _)
  have hi : Integrable F := hw.mul_bdd
    ((linearMinusNearest_measurable A).comp (measurable_id.div_const _)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using linearMinusNearest_bound A hB (x / δ))
  have hsum := hasSum_cells hJ hi (fun _ => (1 : ℝ)) (B := 1) (by simp)
  have hcell (k : ℤ) : cellMass J F k = (A (k + 1) - A k) * hatBoxCell w ((k : ℝ) * δ) δ := by
    let a := (k : ℝ) * δ
    let b := a + δ
    let m := a + δ / 2
    have hs : J ⁻¹' {k} = Ico a b := by
      ext x
      change ⌊x / δ⌋=k ↔ a ≤ x ∧ x < b
      rw [Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ]
      simp only [a, b, add_mul, one_mul]
    have ham : a ≤ m := by dsimp [m]; linarith
    have hmb : m ≤ b := by dsimp [m, b]; linarith
    have hleft (x : ℝ) (hx : x ∈ Ioo a m) :
        F x = (A (k + 1) - A k) * (((x - a) / δ) * w x) := by
      have hz : (k : ℝ) ≤ x / δ ∧ x / δ < (k : ℝ) + 1 := by
        constructor
        · exact (le_div_iff₀ hδ).mpr hx.1.le
        · apply (div_lt_iff₀ hδ).mpr
          change x < ((k : ℝ) + 1) * δ
          have hv := hx.2; dsimp [m, a] at hv; linarith
      have hm : x / δ < (k : ℝ) + 1 / 2 := (div_lt_iff₀ hδ).mpr (by
        have hv := hx.2; dsimp [m, a] at hv; linarith)
      dsimp only [F]
      rw [linearMinusNearest_cell A k hz, if_pos hm]
      dsimp [a]; field_simp
    have hright (x : ℝ) (hx : x ∈ Ioo m b) :
        F x = (A (k + 1) - A k) * (((x - b) / δ) * w x) := by
      have hz : (k : ℝ) ≤ x / δ ∧ x / δ < (k : ℝ) + 1 := by
        constructor
        · exact (le_div_iff₀ hδ).mpr (ham.trans hx.1.le)
        · apply (div_lt_iff₀ hδ).mpr
          simpa only [b, a, add_mul, one_mul] using hx.2
      have hm : ¬x / δ < (k : ℝ) + 1 / 2 := not_lt.mpr ((le_div_iff₀ hδ).mpr (by
        have hv := hx.1; dsimp [m, a] at hv; linarith))
      dsimp only [F]
      rw [linearMinusNearest_cell A k hz, if_neg hm]
      dsimp [a, b]; field_simp
    rw [cellMass, hs, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (ham.trans hmb),
      ← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (a := a) (b := m))
        (hi.intervalIntegrable (a := m) (b := b)),
      intervalIntegral.integral_congr_Ioo_of_le ham hleft,
      intervalIntegral.integral_congr_Ioo_of_le hmb hright,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← mul_add]
    rfl
  have q := hsum.tsum_eq
  simp only [mul_one, hcell] at q
  exact q.symm

/-- Nearest-box and triangular mesh weights are interchangeable to first
order in the *Fourier-variable* mesh width, independent of the number of nodes. -/
theorem abs_integral_linearMinusNearest_le {w w' : ℝ → ℝ} (hw : Integrable w)
    (hd : ∀ x, HasDerivAt w (w' x) x) (hc : Continuous w') (hi : Integrable w')
    (A : ℤ → ℝ) {B δ : ℝ} (hB : ∀ k, |A (k + 1) - A k| ≤ B) (hδ : 0 < δ) :
    |∫ x, w x * linearMinusNearest A (x / δ)| ≤ B * (δ / 8) * (∫ x, |w' x|) := by
  rw [integral_linearMinusNearest_eq hw A hB hδ]
  exact (tsum_hatBoxCell_nodeDifferences_le hd hc hi A hB hδ).2

/-- Difference between the interpolated Fourier energy and its nearest-node
sum. The empirical powers lie in [0, N²], so the forward atom cancels from
every mesh increment. -/
theorem actual_linearMinusNearest_le {T h : ℝ} (hT : 1 < T) (hh : 0 < h)
    {w w' : ℝ → ℝ} (hw : Integrable w)
    (hd : ∀ v, HasDerivAt w (w' v) v) (hc : Continuous w') (hi : Integrable w') :
    let D := T * Real.log T / (2 * Real.pi)
    |(∫ v, w v * linearMinusNearest
      (fun k : ℤ => ‖ActualZeroOrdinate.ordinateSum T ((k : ℝ) * h)‖^2)
      (Real.log T * v / h)) / (2 * D)| ≤
      min ((Zeta23.Ncount 0 T : ℝ) ^ 2)
        ((Zeta23.Ncount 0 T : ℝ) * ((Zeta23.Ncount 0 T - 1 : ℕ) : ℝ) * (T * h)) *
          (h / Real.log T) * (∫ v, |w' v|) / (16 * D) := by
  intro D
  let A := fun k : ℤ => ‖ActualZeroOrdinate.ordinateSum T ((k : ℝ) * h)‖^2
  have hA (k : ℤ) : 0 ≤ A k ∧ A k ≤ (Zeta23.Ncount 0 T : ℝ) ^ 2 := by
    exact ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _)
      (ActualZeroOrdinate.norm_ordinateSum_le_count T _) 2⟩
  have hB (k : ℤ) : |A (k + 1) - A k| ≤ (Zeta23.Ncount 0 T : ℝ) ^ 2 := by
    exact abs_le.mpr ⟨by linarith [(hA k).2, (hA (k + 1)).1],
      by linarith [(hA k).1, (hA (k + 1)).2]⟩
  have hdiam (i j : ActualZeroOrdinate.Copies T) :
      |ActualZeroOrdinate.copyOrdinate T i - ActualZeroOrdinate.copyOrdinate T j| ≤ T := by
    have hi := (ActualZeroOrdinate.mem_cutoff.mp i.1.property).2
    have hj := (ActualZeroOrdinate.mem_cutoff.mp j.1.property).2
    dsimp [ActualZeroOrdinate.copyOrdinate]
    exact abs_le.mpr ⟨by linarith [hi.1, hj.2], by linarith [hi.2, hj.1]⟩
  have hB' (k : ℤ) : |A (k + 1) - A k| ≤
      (Zeta23.Ncount 0 T : ℝ) * ((Zeta23.Ncount 0 T - 1 : ℕ) : ℝ) * (T * h) := by
    have hv := MontgomeryAllPairWordRounding.normSq_frequency_error
      (ActualZeroOrdinate.copyOrdinate T) hdiam (((k + 1 : ℤ) : ℝ) * h) ((k : ℝ) * h)
    have hnode : (((k + 1 : ℤ) : ℝ) * h) - (k : ℝ) * h = h := by push_cast; ring
    simpa only [A, ActualZeroOrdinate.card_copies,
      ActualZeroCollisionCertificate.actual_occurrenceAmplitude,
      Complex.normSq_eq_norm_sq, hnode, abs_of_pos hh] using hv
  have hL := Real.log_pos hT
  have hD : 0 < D := div_pos (mul_pos (zero_lt_one.trans hT) hL) (by positivity)
  have hb := abs_integral_linearMinusNearest_le hw hd hc hi A
    (fun k => le_min (hB k) (hB' k)) (div_pos hh hL)
  have hvar (v : ℝ) : v / (h / Real.log T) = Real.log T * v / h := by field_simp [hL.ne', hh.ne']
  simp_rw [hvar] at hb
  rw [abs_div, abs_of_pos (show 0 < 2 * D by positivity)]
  exact (div_le_div_of_nonneg_right hb (by positivity : 0 ≤ 2 * D)).trans_eq (by ring)

end RiemannResearch.Analysis.RoundedFourierCellParseval
