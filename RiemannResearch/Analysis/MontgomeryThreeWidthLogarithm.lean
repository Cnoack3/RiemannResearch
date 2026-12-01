import RiemannResearch.Analysis.MontgomerySharpMesoscopicGap

/-! # The logarithmic term in signed sharp positive-gap averages

The weights 3, −3, 1 at the widths q, 2q, 3q cancel the equal-ordinate
term of the exact triangle identity, as well as its quadratic bulk term.
The finite estimate uses GLSS (6.1), https://doi.org/10.1112/mtk.70127.
-/
noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open ActualZeroOrdinate ActualZeroCollisionCertificate ActualZeroWindowVariance

/-- A signed combination of all observed strictly positive gap counts.
The zero-gap occurrences do not enter any of these integrals. -/
def threeWidthGapAverage (P : ℝ → ℝ) (q : ℝ) : ℝ :=
  2*(3*(∫ u in (0:ℝ)..q, P u) - 3*(∫ u in (0:ℝ)..(2*q), P u) +
    ∫ u in (0:ℝ)..(3*q), P u)

theorem threeWidthGapAverage_eq_triangles {T q : ℝ} (hT : 1<T) (hq : 0≤q) :
    threeWidthGapAverage (positiveGapMass T) q = 3*unfoldedWindowEnergy T q -
      3*unfoldedWindowEnergy T (2*q) + unfoldedWindowEnergy T (3*q) := by
  unfold threeWidthGapAverage unfoldedWindowEnergy
  rw [physicalTriangle_eq_collision_add_positive_gaps hT hq,
    physicalTriangle_eq_collision_add_positive_gaps hT (show 0≤2*q by linarith),
    physicalTriangle_eq_collision_add_positive_gaps hT (show 0≤3*q by linarith)]
  ring

/-- GLSS's unconditional published triangle estimate is an explicit analytic
premise. The constant seven is the sum of the absolute three-scale weights. -/
theorem threeWidthGapAverage_log_error {T q A : ℝ}
    (hT : 1<T) (hq : 0<q) (hA : 0≤A)
    (hwidth : 9*q^2 ≤ Real.log T/(2*Real.pi))
    (hGLSS : ∀ v : ℝ, 0<v → v^2 ≤ Real.log T/(2*Real.pi) →
      |unfoldedWindowEnergy T v-v^2-Real.log (2+v)/Real.pi^2| ≤
        A*Real.sqrt (Real.log (2+v))) :
    |threeWidthGapAverage (positiveGapMass T) q -
      (3*Real.log (2+q)-3*Real.log (2+2*q)+Real.log (2+3*q))/Real.pi^2| ≤
      7*A*Real.sqrt (Real.log (2+3*q)) := by
  let r (v : ℝ) := unfoldedWindowEnergy T v-v^2-Real.log (2+v)/Real.pi^2
  let M := A*Real.sqrt (Real.log (2+3*q))
  have hbound (v : ℝ) (hv : 0<v) (hle : v ≤ 3*q) : |r v|≤M := by
    have hs : v^2 ≤ (3*q)^2 := (sq_le_sq₀ hv.le (by positivity)).2 hle
    have hs' : v^2 ≤ Real.log T/(2*Real.pi) :=
      hs.trans (by nlinarith only [hwidth])
    have hl : Real.log (2+v) ≤ Real.log (2+3*q) :=
      Real.log_le_log (by linarith) (by linarith)
    exact (hGLSS v hv hs').trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl) hA)
  have b₁ := abs_le.mp (hbound q hq (by linarith))
  have b₂ := abs_le.mp (hbound (2*q) (by linarith) (by linarith))
  have b₃ := abs_le.mp (hbound (3*q) (by linarith) le_rfl)
  have hsub : threeWidthGapAverage (positiveGapMass T) q -
      (3*Real.log (2+q)-3*Real.log (2+2*q)+Real.log (2+3*q))/Real.pi^2 =
      3*r q-3*r (2*q)+r (3*q) := by
    rw [threeWidthGapAverage_eq_triangles hT hq.le]
    dsimp [r]
    ring
  rw [hsub,show 7*A*Real.sqrt (Real.log (2+3*q)) = 7*M by dsimp [M]; ring]
  exact abs_le.mpr ⟨by linarith only [b₁.1,b₂.2,b₃.1],by linarith only [b₁.2,b₂.1,b₃.2]⟩

private theorem log_affine_width_ratio {q : ℝ → ℝ} (hq : Tendsto q atTop atTop)
    {k : ℝ} (hk : 1≤k) :
    Tendsto (fun T => Real.log (2+k*q T)/Real.log (q T)) atTop (𝓝 1) := by
  have hi : Tendsto (fun T => (Real.log (q T))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hq)
  have hu : Tendsto (fun T => 1 + Real.log (2+k)*(Real.log (q T))⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero,add_zero] using
      (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℝ))).add (hi.const_mul (Real.log (2+k)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [hq.eventually_gt_atTop 1] with T ht
    apply (le_div_iff₀ (Real.log_pos ht)).2
    rw [one_mul]
    apply Real.log_le_log (zero_lt_one.trans ht)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (zero_lt_one.trans ht).le]
  · filter_upwards [hq.eventually_gt_atTop 1] with T ht
    have ht0 := zero_lt_one.trans ht
    have hk0 : 0≤k := by linarith
    have hlog := Real.log_le_log (by positivity : 0<2+k*q T)
      (show 2+k*q T≤(2+k)*q T by linarith)
    rw [Real.log_mul (by linarith : 2+k≠0) ht0.ne'] at hlog
    apply (div_le_iff₀ (Real.log_pos ht)).2
    calc
      _ ≤ Real.log (2+k) + Real.log (q T) := hlog
      _ = (1 + Real.log (2+k)*(Real.log (q T))⁻¹)*Real.log (q T) := by
        field_simp [(Real.log_pos ht).ne'] <;> ring

/-- The diagonal-free strict actual gap observable detects the full coefficient
of the sine model's logarithmic number variance on diverging widths. -/
theorem threeWidthGapAverage_div_log_tendsto
    {q : ℝ→ℝ} (hq : Tendsto q atTop atTop)
    (hwidth : ∀ᶠ T : ℝ in atTop, 9*(q T)^2≤Real.log T/(2*Real.pi))
    (hGLSS : ∃ A : ℝ, 0≤A ∧ ∀ᶠ T : ℝ in atTop, ∀ v : ℝ,
      0<v → v^2 ≤ Real.log T/(2*Real.pi) →
      |unfoldedWindowEnergy T v-v^2-Real.log (2+v)/Real.pi^2| ≤
        A*Real.sqrt (Real.log (2+v))) :
    Tendsto (fun T => threeWidthGapAverage (positiveGapMass T) (q T)/Real.log (q T))
      atTop (𝓝 (1/Real.pi^2)) := by
  obtain ⟨A,hA,hr⟩ := hGLSS
  let m (T : ℝ) := (3*Real.log (2+q T)-3*Real.log (2+2*q T)+Real.log (2+3*q T))/Real.pi^2
  let b (T : ℝ) := threeWidthGapAverage (positiveGapMass T) (q T)
  let l (T : ℝ) := Real.log (q T)
  have h1 := log_affine_width_ratio hq (k:=1) (by norm_num)
  have h2 := log_affine_width_ratio hq (k:=2) (by norm_num)
  have h3 := log_affine_width_ratio hq (k:=3) (by norm_num)
  have hm : Tendsto (fun T => m T/l T) atTop (𝓝 (1/Real.pi^2)) := by
    rw [one_div]
    have hw := (((h1.const_mul 3).sub (h2.const_mul 3)).add h3).const_mul (Real.pi^2)⁻¹
    norm_num at hw
    apply hw.congr
    intro T
    dsimp [m,l]
    ring
  have hinv : Tendsto (fun T => (Real.sqrt (l T))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hq))
  have hu : Tendsto (fun T => 7*A*(Real.sqrt (Real.log (2+3*q T))/l T)) atTop (𝓝 0) := by
    have htemp := (h3.sqrt.mul hinv).const_mul (7*A)
    simp only [mul_zero] at htemp
    apply htemp.congr'
    filter_upwards [hq.eventually_gt_atTop 1] with T ht
    have hl : 0<l T := Real.log_pos ht
    have hx : 0≤Real.log (2+3*q T) := Real.log_nonneg (by linarith)
    change 7*A*(Real.sqrt (Real.log (2+3*q T)/l T)*(Real.sqrt (l T))⁻¹) =
      7*A*(Real.sqrt (Real.log (2+3*q T))/l T)
    rw [Real.sqrt_div hx]
    congr 1
    rw [←div_eq_mul_inv,div_div,←sq,Real.sq_sqrt hl.le]
  have hb : ∀ᶠ T : ℝ in atTop, |b T/l T - m T/l T| ≤
      7*A*(Real.sqrt (Real.log (2+3*q T))/l T) := by
    filter_upwards [eventually_gt_atTop (1:ℝ), hq.eventually_gt_atTop 1, hr, hwidth] with T ht hqt hrT hw
    have hb := threeWidthGapAverage_log_error ht (zero_lt_one.trans hqt) hA hw hrT
    rw [←sub_div,abs_div,abs_of_pos (show 0<l T from Real.log_pos hqt)]
    calc
      _ ≤ (7*A*Real.sqrt (Real.log (2+3*q T)))/l T :=
        div_le_div_of_nonneg_right hb (Real.log_pos hqt).le
      _ = _ := by ring
  have hz : Tendsto (fun T => b T/l T - m T/l T) atTop (𝓝 0) := by
    have hn : Tendsto (fun T => -(7*A*(Real.sqrt (Real.log (2+3*q T))/l T))) atTop (𝓝 0) := by
      simpa only [neg_zero] using hu.neg
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hn hu
    · exact hb.mono (fun T h => (abs_le.mp h).1)
    · exact hb.mono (fun T h => (abs_le.mp h).2)
  simpa only [sub_add_cancel,zero_add] using hz.add hm

end RiemannResearch.Analysis.MontgomeryPositiveGap
