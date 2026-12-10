import RiemannResearch.RH.ParetoPrimePalmMovingCenter
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Uniform auxiliary residue and reduced-Palm kernels on unfolded windows

The phase of the fixed-center chart is retained. The bound also applies when
the center is sublogarithmic in the modulus. The quantitative Schur estimate
uses only the error on the window enlarged to contain the origin.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.RH.Pareto.ResidueMellin
open SpectralObstruction

/-- The ordinary sine kernel in the phase convention of the residue features. -/
def residueSine (x y : ℝ) : ℂ := logPhaseKernel (2 * Real.pi * (x-y))

private theorem norm_residueSine_le_one (x y : ℝ) : ‖residueSine x y‖ ≤ 1 := by
  by_cases h : 2 * Real.pi * (x-y) = 0
  · simp [residueSine, h]
  · exact (norm_logPhaseKernel_lt_one h).le

@[simp] theorem residueSine_diag (x : ℝ) : residueSine x x = 1 := by simp [residueSine]

/-- A single finite-stage error on the entire square of radius R. -/
def residueWindowError (N : ℕ) (c R : ℝ) : ℝ :=
  criticalHeightConstant * (1 + (|c| + 2 * Real.pi * R)) / Real.log ((N : ℝ) + 1)

theorem unfoldedResidue_window_error {N : ℕ} {c R x y : ℝ}
    (hL : 1 ≤ Real.log ((N : ℝ) + 1)) (hx : |x| ≤ R) (hy : |y| ≤ R) :
    ‖unfoldedResidueKernel N c x y - residueSine x y‖ ≤ residueWindowError N c R := by
  let L := Real.log ((N : ℝ) + 1)
  let t := fun a : ℝ => c + 2 * Real.pi * a / L
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hN : 0 < N := by
    by_contra! hn
    have : N = 0 := Nat.eq_zero_of_le_zero hn
    norm_num [this] at hL
  have hR := (abs_nonneg x).trans hx
  have ht (a : ℝ) (ha : |a| ≤ R) : |t a| ≤ |c| + 2 * Real.pi * R := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_div, abs_of_pos hLpos]
    refine (div_le_self (abs_nonneg _) hL).trans ?_
    rw [abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  have he : (t x - t y) * L = 2 * Real.pi * (x-y) := by
    dsimp only [t]
    field_simp [hLpos.ne']
    ring
  have hk := phaseStrippedCross_sub_logPhaseKernel_le (t x) (t y) N hN
  change ‖phaseStrippedCross (t x) (t y) N - logPhaseKernel ((t x-t y)*L)‖ ≤ _ at hk
  rw [he] at hk
  exact hk.trans (div_le_div_of_nonneg_right
    (microscopicCrossBudget_height_le _ _ _ (by positivity) (ht x hx) (ht y hy)) hLpos.le)

/-- Stability of a Schur deletion with normalized model pivot. -/
private theorem schur_error {a b d A B : ℂ} {e : ℝ} (he : e ≤ 1 / 2)
    (ha : ‖a - A‖ ≤ e) (hb : ‖b - B‖ ≤ e) (hd : ‖d - 1‖ ≤ e)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖a*b/d - A*B‖ ≤ 7*e := by
  have h0 := (norm_nonneg _).trans hd
  have h1 : 1 ≤ ‖d‖ + ‖d - 1‖ := by
    simpa only [norm_one] using (norm_le_norm_add_norm_sub d (1 : ℂ))
  have hdpos : 0 < ‖d‖ := by linarith
  have hhalf : 1 / 2 ≤ ‖d‖ := by linarith
  have hdn := norm_pos_iff.mp hdpos
  have hbn : ‖b‖ ≤ 1 + e := (norm_le_norm_add_norm_sub B b).trans (add_le_add hB (by simpa only [norm_sub_rev B b] using hb))
  have hab : ‖A*B‖ ≤ 1 := by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul hA hB (norm_nonneg _) zero_le_one
  have hn : ‖(a-A)*b + A*(b-B) - A*B*(d-1)‖ ≤ e*(1+e) + e + e := by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul ha hbn (norm_nonneg _) h0)
        (by simpa using mul_le_mul hA hb (norm_nonneg _) zero_le_one)
    · rw [norm_mul]
      simpa using mul_le_mul hab hd (norm_nonneg _) zero_le_one
  rw [show a*b/d - A*B = ((a-A)*b + A*(b-B) - A*B*(d-1))/d by field_simp [hdn] <;> ring,
    norm_div, div_le_iff₀ hdpos]
  refine hn.trans ?_
  nlinarith only [mul_nonneg h0 (sub_nonneg.mpr he), mul_nonneg h0 (sub_nonneg.mpr hhalf)]

/-- Simultaneous quantitative ordinary and reduced-Palm comparison. -/
theorem unfoldedPalm_window_error {N : ℕ} {c R x y : ℝ}
    (hL : 1 ≤ Real.log ((N : ℝ) + 1)) (hx : |x| ≤ R) (hy : |y| ≤ R)
    (he : residueWindowError N c R ≤ 1 / 2) :
    ‖palmAtOrigin (unfoldedResidueKernel N c) x y - palmAtOrigin residueSine x y‖ ≤
      8 * residueWindowError N c R := by
  have h0 : |(0 : ℝ)| ≤ R := by simpa using (abs_nonneg x).trans hx
  have hp := schur_error he (unfoldedResidue_window_error hL hx h0)
    (unfoldedResidue_window_error hL h0 hy)
    (by simpa only [residueSine_diag] using unfoldedResidue_window_error (c := c) hL h0 h0)
    (norm_residueSine_le_one x 0) (norm_residueSine_le_one 0 y)
  have hh := unfoldedResidue_window_error (c := c) hL hx hy
  unfold palmAtOrigin
  rw [residueSine_diag, div_one, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add hh hp).trans_eq (by ring))

theorem unfoldedResidue_origin_eventually_positive {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {c : ℕ → ℝ} (hc : Tendsto (fun n => (1 + |c n|) / Real.log ((N n : ℝ) + 1)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0 < (unfoldedResidueKernel (N n) (c n) 0 0).re := by
  have h : Tendsto (fun n => (unfoldedResidueKernel (N n) (c n) 0 0).re) atTop (𝓝 1) := by
    have ht := (Complex.continuous_re.tendsto _).comp
      (unfoldedResidueKernel_slowCenter_tendsto N hN c hc 0 0)
    change Tendsto (fun j => (unfoldedResidueKernel (N j) (c j) 0 0).re) atTop
      (𝓝 (residueSine 0 0).re) at ht
    simpa only [residueSine_diag, Complex.one_re] using ht
  exact h.eventually (lt_mem_nhds zero_lt_one)

theorem fixedCenter_sublog {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (c : ℝ) :
    Tendsto (fun n => (1 + |c|) / Real.log ((N n : ℝ)+1)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact Real.tendsto_log_atTop.comp (tendsto_atTop_mono (f := fun n => (N n : ℝ))
    (g := fun n => (N n : ℝ) + 1) (fun n => by change (N n : ℝ) ≤ (N n : ℝ) + 1; linarith)
    (tendsto_natCast_atTop_atTop.comp hN))

theorem residueWindowError_tendsto {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {c : ℕ → ℝ}
    (hc : Tendsto (fun j => (1 + |c j|) / Real.log ((N j : ℝ) + 1)) atTop (𝓝 0)) (R : ℝ) :
    Tendsto (fun j => residueWindowError (N j) (c j) R) atTop (𝓝 0) := by
  have hNat := tendsto_atTop_mono (f := (fun j => (N j : ℝ)))
    (g := (fun j => (N j : ℝ) + 1)) (fun j => by change (N j : ℝ) ≤ (N j : ℝ) + 1; linarith) (tendsto_natCast_atTop_atTop.comp hN)
  have hD : Tendsto (fun j => (2*Real.pi*R)/Real.log ((N j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hNat)
  convert (hc.add hD).const_mul criticalHeightConstant using 1
  · funext j
    unfold residueWindowError
    ring
  · ring_nf

theorem unfoldedResidue_and_palm_uniform {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {c : ℕ → ℝ}
    (hc : Tendsto (fun j => (1 + |c j|) / Real.log ((N j : ℝ) + 1)) atTop (𝓝 0)) (R : ℝ) :
    let W := Icc (-R) R ×ˢ Icc (-R) R
    TendstoUniformlyOn (fun j (p : ℝ × ℝ) => unfoldedResidueKernel (N j) (c j) p.1 p.2)
        (fun p => residueSine p.1 p.2) atTop W ∧
    TendstoUniformlyOn (fun j (p : ℝ × ℝ) => palmAtOrigin (unfoldedResidueKernel (N j) (c j)) p.1 p.2)
        (fun p => palmAtOrigin residueSine p.1 p.2) atTop W := by
  dsimp only
  have hNat := tendsto_atTop_mono (f := (fun j => (N j : ℝ)))
    (g := (fun j => (N j : ℝ) + 1)) (fun j => by change (N j : ℝ) ≤ (N j : ℝ) + 1; linarith) (tendsto_natCast_atTop_atTop.comp hN)
  have hL := (Real.tendsto_log_atTop.comp hNat).eventually (eventually_ge_atTop (1 : ℝ))
  have hE := residueWindowError_tendsto hN hc R
  have h8 : Tendsto (fun j => 8 * residueWindowError (N j) (c j) R) atTop (𝓝 0) := by
    simpa using hE.const_mul 8
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hL, hE.eventually (gt_mem_nhds hε)] with j hj he
    intro p hp
    rw [dist_comm, dist_eq_norm]
    exact (unfoldedResidue_window_error hj (abs_le.mpr hp.1) (abs_le.mpr hp.2)).trans_lt he
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hL, hE.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h8.eventually (gt_mem_nhds hε)] with j hj hsmall he
    intro p hp
    rw [dist_comm, dist_eq_norm]
    exact (unfoldedPalm_window_error hj (abs_le.mpr hp.1) (abs_le.mpr hp.2) hsmall.le).trans_lt he

end RiemannResearch.RH.Pareto.ResidueMellin
