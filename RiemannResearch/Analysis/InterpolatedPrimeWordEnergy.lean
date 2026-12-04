import RiemannResearch.Analysis.MontgomeryThreePrimeFMZResidual
import RiemannResearch.Analysis.MontgomeryAllPairWordLimit
import Mathlib.Analysis.Convex.Deriv

/-!
# Linear frequency interpolation for the positive-gap Fourier energy

The ordinate power is a finite cosine sum with frequencies bounded by the
height. Interpolating it at the two surrounding mesh points cancels the
first-order error. All equal ordinates carry the same collision subtraction
at both endpoints. On a three-prime mesh its noncentral endpoints are exact
mixed FMZ residual squares.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.MontgomeryAllPairWordRounding
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open ActualInfinitePrimeTorus

/-- Linear interpolation between two values, parametrized on the unit interval. -/
def blend (t x y : ℝ) : ℝ := (1 - t) * x + t * y

/-- Adding half the square to either sign of cosine produces a convex function.
The quadratic Jensen gap at two nodes is exactly the interpolation remainder bound. -/
private theorem convex_quadratic_cos (c : ℝ) (hc : ∀ z : ℝ, c * Real.cos z ≤ 1) :
    ConvexOn ℝ Set.univ (fun z : ℝ => z ^ 2 / 2 + c * Real.cos z) := by
  have hfirst (z : ℝ) :
      HasDerivAt (fun u : ℝ => u ^ 2 / 2 + c * Real.cos u) (z - c * Real.sin z) z := by
    have hp : HasDerivAt (fun u : ℝ => u ^ 2) (2 * z) z := by
      simpa using! hasDerivAt_pow 2 z
    rw [show z - c * Real.sin z = (2 * z) / 2 + c * (-Real.sin z) by ring]
    simpa only [Pi.add_def] using! (hp.div_const 2).add ((Real.hasDerivAt_cos z).const_mul c)
  have hsecond (z : ℝ) :
      HasDerivAt (fun u : ℝ => u - c * Real.sin u) (1 - c * Real.cos z) z :=
    (hasDerivAt_id z).sub ((Real.hasDerivAt_sin z).const_mul c)
  exact convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (continuous_iff_continuousAt.mpr (fun z => (hfirst z).continuousAt)).continuousOn
    (fun z _ => (hfirst z).hasDerivWithinAt) (fun z _ => (hsecond z).hasDerivWithinAt)
    (fun z _ => sub_nonneg.mpr (hc z))

/-- Logarithmic barycentric interpolation of a single cosine has the sharp
uniform error constant one eighth, including both endpoints. -/
theorem cos_barycentric_error (d a b θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    |Real.cos (d * (a + θ * (b - a))) -
      ((1 - θ) * Real.cos (d * a) + θ * Real.cos (d * b))| ≤ d ^ 2 * (b - a) ^ 2 / 8 := by
  have hgap (c : ℝ) (hc : ∀ z : ℝ, c * Real.cos z ≤ 1) :
      c * (Real.cos (d * (a + θ * (b - a))) -
        ((1 - θ) * Real.cos (d * a) + θ * Real.cos (d * b))) ≤
      θ * (1 - θ) * (d * (b - a)) ^ 2 / 2 := by
    have h := (convex_quadratic_cos c hc).2 (Set.mem_univ (d * a)) (Set.mem_univ (d * b))
      (sub_nonneg.mpr h1) h0 (by ring : (1 - θ) + θ = 1)
    simp only [smul_eq_mul] at h
    rw [show (1 - θ) * (d * a) + θ * (d * b) = d * (a + θ * (b - a)) by ring] at h
    linarith only [h]
  have hquarter : θ * (1 - θ) ≤ (1 / 4 : ℝ) := by nlinarith [sq_nonneg (θ - 1 / 2)]
  have hupper : θ * (1 - θ) * (d * (b - a)) ^ 2 / 2 ≤ d ^ 2 * (b - a) ^ 2 / 8 := calc
    _ ≤ (1 / 4 : ℝ) * (d * (b - a)) ^ 2 / 2 := by gcongr
    _ = _ := by ring
  have hp := (hgap 1 (fun z => by simpa using Real.cos_le_one z)).trans hupper
  have hm := (hgap (-1) (fun z => by linarith [Real.neg_one_le_cos z])).trans hupper
  exact abs_le.mpr ⟨by linarith only [hm], by linarith only [hp]⟩

/-- The lower mesh index and fractional cell position use the floor convention. -/
def lowerIndex (h u : ℝ) : ℤ := ⌊u / h⌋
def cellFraction (h u : ℝ) : ℝ := u / h - (lowerIndex h u : ℝ)

theorem cellFraction_bounds (h u : ℝ) : 0 ≤ cellFraction h u ∧ cellFraction h u ≤ 1 :=
  ⟨sub_nonneg.mpr (Int.floor_le _), by
    have hh := Int.lt_floor_add_one (u / h)
    change u / h - (⌊u / h⌋ : ℝ) ≤ 1
    linarith only [hh]⟩

def meshBlend (h : ℝ) (A : ℤ → ℝ) (u : ℝ) : ℝ :=
  blend (cellFraction h u) (A (lowerIndex h u)) (A (lowerIndex h u + 1))

theorem meshBlend_measurable (h : ℝ) (A : ℤ → ℝ) : Measurable (meshBlend h A) := by
  have hI : Measurable (lowerIndex h) := Int.measurable_floor.comp (measurable_id.div_const h)
  have hF : Measurable (cellFraction h) := (measurable_id.div_const h).sub
    ((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp hI)
  exact ((measurable_const.sub hF).mul ((measurable_of_countable A).comp hI)).add
    (hF.mul ((measurable_of_countable A).comp (hI.add_const 1)))

private theorem cosine_grid_error (d u : ℝ) {h : ℝ} (hh : 0 < h) :
    |Real.cos (d * u) - meshBlend h (fun k => Real.cos (d * ((k : ℝ) * h))) u| ≤ (d * h) ^ 2 / 4 := by
  let k := lowerIndex h u
  let t := cellFraction h u
  have ht := cellFraction_bounds h u
  have he : d * ((k : ℝ) * h) + t * (d * h)=d * u := by
    dsimp [t, cellFraction, k]
    field_simp [hh.ne']; ring
  have he' : d * ((k : ℝ) * h) + d * h=d * (((k + 1 : ℤ) : ℝ) * h) := by push_cast; ring
  let z := d * ((k : ℝ) * h)
  let Δ := d * h
  have hc := cos_barycentric_error 1 z (z + Δ) t ht.1 ht.2
  have heq : z + Δ - z = Δ := by ring
  simp only [one_mul, one_pow, heq] at hc
  change |Real.cos (d * u) - blend t (Real.cos z)
    (Real.cos (d * (((k + 1 : ℤ) : ℝ) * h)))| ≤ Δ ^ 2 / 4
  rw [← he, ← he']
  exact hc.trans (by linarith [sq_nonneg Δ])

/-- The exact number of ordered unequal-ordinate pairs controls the
interpolation error. Every tie has zero curvature. -/
theorem power_meshBlend_error {ι : Type*} [Fintype ι] (y : ι → ℝ) {T h : ℝ}
    (hy : ∀ i j, |y i - y j| ≤ T) (hh : 0 < h) (u : ℝ) :
    |Complex.normSq (occurrenceAmplitude y u) -
      meshBlend h (fun k => Complex.normSq (occurrenceAmplitude y ((k : ℝ) * h))) u| ≤
      ((Fintype.card ι : ℝ) ^ 2 - (occurrenceCollision y : ℝ)) * (T * h) ^ 2 / 4 := by
  classical
  let e (i j : ι) := Real.cos ((y i - y j) * u) -
    meshBlend h (fun k => Real.cos ((y i - y j) * ((k : ℝ) * h))) u
  let K := (T * h) ^ 2 / 4
  have he (i j : ι) : |e i j| ≤ (1 - (if y i = y j then 1 else 0)) * K := by
    by_cases hij : y i = y j
    · simp [e, hij, meshBlend, blend]
    · simp only [if_neg hij, sub_zero, one_mul]
      apply (cosine_grid_error (y i - y j) u hh).trans
      have hd := mul_le_mul_of_nonneg_right (hy i j) hh.le
      have hs := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hh.le) hd 2
      rw [mul_pow, sq_abs, ← mul_pow] at hs
      exact div_le_div_of_nonneg_right hs (by norm_num)
  have hsplit : Complex.normSq (occurrenceAmplitude y u) -
      meshBlend h (fun k => Complex.normSq (occurrenceAmplitude y ((k : ℝ) * h))) u =
      ∑ i, ∑ j, e i j := by
    simp only [e, meshBlend, blend, occurrenceAmplitude_normSq, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsplit]
  calc
    _ ≤ ∑ i, ∑ j, |e i j| := (Finset.abs_sum_le_sum_abs ..).trans
      (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs ..)
    _ ≤ ∑ i, ∑ j, (1 - (if y i=y j then 1 else 0)) * K :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j
    _ = _ := by
      have hc : (occurrenceCollision y : ℝ) = ∑ i, ∑ j, if y i=y j then (1 : ℝ) else 0 := by
        simp [occurrenceCollision]
      rw [hc]
      simp only [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, K]
      ring

/-- A linear frequency interpolant retains the exact collision subtraction.
Its mass against any integrable test is controlled by the unequal-pair
count and the square of the mesh width. -/
theorem actual_integrated_meshBlend_error {T h : ℝ} (hT : 1 < T) (hh : 0 < h)
    {w f : ℝ → ℝ} (hw : Integrable w)
    (hinv : ∀ d, f (Real.log T / (2 * Real.pi) * d) =
      ∫ v, w v * Real.cos (d * (Real.log T * v))) :
    let D := T * Real.log T / (2 * Real.pi)
    |actualPositiveTest T f - (∫ v, w v *
      (meshBlend h (fun k => ‖ordinateSum T ((k : ℝ) * h)‖ ^ 2) (Real.log T * v) -
        (actualCollision T : ℝ))) / (2 * D)| ≤
      (∫ v, |w v|) * ((Ncount 0 T : ℝ) ^ 2 - (actualCollision T : ℝ)) * (T * h) ^ 2 / (8 * D) := by
  intro D
  let y := copyOrdinate T
  let B (u : ℝ) := Complex.normSq (occurrenceAmplitude y u)
  let φ (v : ℝ) := Real.log T * v
  let I (u : ℝ) := meshBlend h (fun k => B ((k : ℝ) * h)) u
  let C := (actualCollision T : ℝ)
  let K := ((Ncount 0 T : ℝ) ^ 2 - C) * (T * h) ^ 2 / 4
  have hD : 0 < D := div_pos (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity)
  have hφ : Measurable φ := measurable_const.mul measurable_id
  have hB (u : ℝ) : B u = ‖ordinateSum T u‖ ^ 2 := by
    simp only [B, y, actual_occurrenceAmplitude, Complex.normSq_eq_norm_sq]
  have hy (i j : Copies T) : |y i - y j| ≤ T := by
    have hi := (mem_cutoff.mp i.1.property).2
    have hj := (mem_cutoff.mp j.1.property).2
    dsimp [y, copyOrdinate]
    exact abs_le.mpr ⟨by linarith [hi.1, hj.2], by linarith [hi.2, hj.1]⟩
  have hK (u : ℝ) : |B u - I u| ≤ K := by
    simpa only [B, I, K, C, y, card_copies, actualCollision] using power_meshBlend_error y hy hh u
  have hBmeas : Measurable B := by
    simp_rw [show B = fun u => ∑ i : Copies T, ∑ j : Copies T, Real.cos ((y i - y j) * u) from
      funext (fun u => occurrenceAmplitude_normSq y u)]
    fun_prop
  have hImeas : Measurable I := meshBlend_measurable _ _
  have hExact := integrated_normSq_sub_collision y hw hφ
  rw [← funext hinv] at hExact
  have hBm (u : ℝ) : |B u - C| ≤ (Ncount 0 T : ℝ) ^ 2 + |C| := by
    have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_ordinateSum_le_count T u) 2
    apply (abs_sub _ _).trans
    rw [hB, abs_of_nonneg (sq_nonneg _)]
    exact add_le_add hn le_rfl
  have hIm (u : ℝ) : |I u - C| ≤ K + ((Ncount 0 T : ℝ) ^ 2 + |C|) := by
    rw [show I u - C = (I u - B u) + (B u - C) by ring]
    exact (abs_add_le ..).trans (add_le_add (by simpa only [abs_sub_comm] using hK u) (hBm u))
  have h1 : Integrable (fun v => w v * (B (φ v) - C)) := hw.mul_bdd
    ((hBmeas.comp hφ).sub_const C).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => by simpa only [Real.norm_eq_abs] using hBm (φ v))
  have h2 : Integrable (fun v => w v * (I (φ v) - C)) := hw.mul_bdd
    ((hImeas.comp hφ).sub_const C).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => by simpa only [Real.norm_eq_abs] using hIm (φ v))
  have hd : |(∫ v, w v * (B (φ v) - C)) - ∫ v, w v * (I (φ v) - C)| ≤ (∫ v, |w v|) * K := by
    rw [← integral_sub h1 h2, ← integral_mul_const]
    apply (show |∫ v, w v * (B (φ v) - C) - w v * (I (φ v) - C)| ≤
        ∫ v, |w v * (B (φ v) - C) - w v * (I (φ v) - C)| from by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun v : ℝ => w v * (B (φ v) - C) - w v * (I (φ v) - C))).trans
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (hw.abs.mul_const K) (Filter.Eventually.of_forall fun v => by
        change |w v * (B (φ v) - C) - w v * (I (φ v) - C)| ≤ |w v| * K
        rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul]
        exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg _))
  change (∫ v, w v * (B (φ v) - C)) = _ at hExact
  rw [hExact] at hd
  have hb := div_le_div_of_nonneg_right hd (by positivity : 0 ≤ 2 * D)
  have hi (u : ℝ) : meshBlend h (fun k => ‖ordinateSum T ((k : ℝ) * h)‖ ^ 2) u = I u := by
    simp only [I, meshBlend, hB]
  simp_rw [hi]
  unfold actualPositiveTest
  change |positiveTestSum y _ / D - (∫ v, w v * (I (φ v) - C)) / (2 * D)| ≤ _
  rw [show ∀ x z : ℝ, x / D - z / (2 * D)=(2 * x - z) / (2 * D) from fun x z => by field_simp]
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * D)]
  exact hb.trans_eq (by dsimp only [K, C]; ring)

/-- The actual three-prime mesh interpolates two exact FMZ squares, including
the count-square at index zero. This is valid at every physical frequency. -/
theorem threePrime_meshBlend_square {p q r : Nat.Primes}
    (hpq : (p : ℕ) < q) (hqr : (q : ℕ) < r) {a b : ℤ}
    (hh : wordFrequency (ratioWord p q a ++ ratioWord q r b) ≠ 0)
    {T : ℝ} (hT : T ≠ 0) (u : ℝ) :
    let h := wordFrequency (ratioWord p q a ++ ratioWord q r b)
    meshBlend h (fun k => ‖ordinateSum T ((k : ℝ) * h)‖ ^ 2) u =
      meshBlend h (fun k => if k = 0 then (Ncount 0 T : ℝ) ^ 2 else T ^ 2 *
        ‖wordRemainder T (ratioWord p q (k * a) ++ ratioWord q r (k * b))‖ ^ 2) u := by
  intro h
  exact congrArg (fun A => meshBlend h A u)
    (funext (threePrimeMesh_ordinateSum_norm_sq hpq hqr hh hT))

/-- The coefficient of the zero node is the central triangular mesh weight. -/
def meshZeroWeight (h u : ℝ) : ℝ := meshBlend h (fun k => if k = 0 then 1 else 0) u

theorem meshZeroWeight_bounds (h u : ℝ) :
    0 ≤ meshZeroWeight h u ∧ meshZeroWeight h u ≤ 1 := by
  have ht := cellFraction_bounds h u
  simp only [meshZeroWeight, meshBlend, blend]
  split_ifs <;> constructor <;> linarith only [ht.1, ht.2]

private theorem meshZeroWeight_eq_zero {h u : ℝ} (hh : 0 < h) (hu : h < |u|) :
    meshZeroWeight h u = 0 := by
  have H := Int.floor_le (u / h)
  have H' := Int.lt_floor_add_one (u / h)
  have hneq : lowerIndex h u ≠ 0 := by
    intro he
    change ⌊u / h⌋ = 0 at he
    rw [he] at H H'
    norm_num at H H'
    have hu0 : 0 ≤ u := by simpa only [zero_mul] using (le_div_iff₀ hh).mp H
    rw [abs_of_nonneg hu0] at hu
    linarith [(div_lt_iff₀ hh).mp H']
  have hneq' : lowerIndex h u + 1 ≠ 0 := by
    intro he
    have hk : ⌊u / h⌋ = -1 := by change ⌊u / h⌋ + 1 = 0 at he; omega
    rw [hk] at H H'
    norm_num at H H'
    have hu0 : u < 0 := by simpa only [zero_mul] using (div_lt_iff₀ hh).mp H'
    rw [abs_of_neg hu0] at hu
    linarith [(le_div_iff₀ hh).mp H]
  simp [meshZeroWeight, meshBlend, blend, hneq, hneq']

/-- At finite height, deleting the zero mesh node costs at most the weight
supremum times the width of its two adjacent cells, before normalization. -/
theorem central_meshZeroWeight_integral_le {T h : ℝ} (hT : 1 < T) (hh : 0 < h)
    (w : ℝ → ℝ) {B : ℝ} (hb : ∀ v, |w v| ≤ B) :
    |∫ v, w v * meshZeroWeight h (Real.log T * v)| ≤ B * (2 * h / Real.log T) := by
  let s := Set.Icc (-h / Real.log T) (h / Real.log T)
  let F := fun v : ℝ => w v * meshZeroWeight h (Real.log T * v)
  have hL := Real.log_pos hT
  have hB := (abs_nonneg (w 0)).trans (hb 0)
  have hlen : h / Real.log T - (-h / Real.log T) = 2 * h / Real.log T := by ring
  have hab : -h / Real.log T ≤ h / Real.log T := by gcongr; linarith
  have he : s.indicator F = F := by
    funext v
    by_cases hv : v ∈ s
    · simp [hv]
    · have huv : h < |Real.log T * v| := by
        by_contra! hy
        rw [abs_le] at hy
        exact hv ⟨(div_le_iff₀ hL).mpr (by linarith [hy.1]),
          (le_div_iff₀ hL).mpr (by linarith [hy.2])⟩
      simp [hv, F, meshZeroWeight_eq_zero hh huv]
  change |∫ v, F v| ≤ _
  rw [← he, integral_indicator measurableSet_Icc]
  have hbound := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := F)
    (s := s) (by dsimp [s]; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    (fun v _ => by
      change ‖w v * meshZeroWeight h (Real.log T * v)‖ ≤ B
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (meshZeroWeight_bounds _ _).1]
      simpa only [mul_one] using mul_le_mul (hb v) (meshZeroWeight_bounds _ _).2
        (meshZeroWeight_bounds _ _).1 hB)
  simpa only [s, Real.volume_real_Icc_of_le hab, hlen, Real.norm_eq_abs] using hbound

/-- At mesh width T⁻³ the interpolated physical statistic has error at most
the L¹ norm of the Fourier weight times (log T)/(4π T³), eventually. -/
theorem eventually_integrated_meshBlend_le {h : ℝ → ℝ}
    (hh : ∀ᶠ T in Filter.atTop, 0 < h T ∧ h T ≤ 1 / T ^ 3)
    {w f : ℝ → ℝ} (hw : Integrable w)
    (hinv : ∀ T d, f (Real.log T / (2 * Real.pi) * d) =
      ∫ v, w v * Real.cos (d * (Real.log T * v))) :
    ∀ᶠ T in Filter.atTop, |actualPositiveTest T f - (∫ v, w v *
      (meshBlend (h T) (fun k => ‖ordinateSum T ((k : ℝ) * h T)‖ ^ 2) (Real.log T * v) -
        (actualCollision T : ℝ))) / (2 * (T * Real.log T / (2 * Real.pi)))| ≤
        ((∫ v, |w v|) / (4 * Real.pi)) * (Real.log T / T ^ 3) := by
  have hcount := tendsto_count_div_mainTerm.eventually
    (eventually_lt_nhds (show (1 : ℝ) < 2 by norm_num))
  filter_upwards [hh, hcount, Filter.eventually_gt_atTop (1 : ℝ)] with T hm hc hT
  let D := T * Real.log T / (2 * Real.pi)
  let W := ∫ v, |w v|
  have hW : 0 ≤ W := integral_nonneg fun _ => abs_nonneg _
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  have hD : 0 < D := by dsimp [D]; positivity
  have hN : (Ncount 0 T : ℝ) ≤ 2 * D := ((div_lt_iff₀ hD).mp hc).le
  have hC : (Ncount 0 T : ℝ) ^ 2 - (actualCollision T : ℝ) ≤ (2 * D) ^ 2 :=
    (sub_le_self _ (Nat.cast_nonneg _)).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2)
  calc
    _ ≤ W * ((Ncount 0 T : ℝ) ^ 2 - (actualCollision T : ℝ)) * (T * h T) ^ 2 / (8 * D) :=
      actual_integrated_meshBlend_error hT hm.1 hw (hinv T)
    _ ≤ W * (2 * D) ^ 2 * (T * (1 / T ^ 3)) ^ 2 / (8 * D) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul (mul_le_mul_of_nonneg_left hC hW) _ (sq_nonneg _) (by positivity)
      exact pow_le_pow_left₀ (mul_nonneg ht.le hm.1.le) (mul_le_mul_of_nonneg_left hm.2 ht.le) 2
    _ = _ := by dsimp [W, D]; field_simp; ring

end RiemannResearch.Analysis.MontgomeryAllPairWordRounding
