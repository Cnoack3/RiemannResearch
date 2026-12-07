import RiemannResearch.RH.BurnolCubicRowCorrelations
import RiemannResearch.RH.QuadraticWindowClassicalMertens

/-!
# First physical window beyond the fitted cubic Möbius head

The PNT bounds each individual row in its first relative window. At a site
N+r, only cutoffs below the site contribute to the residual. Their count and
the actual Pareto mass give vanishing unnormalised energy on m² physical sites
beyond the fitted head N=m³.
-/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
open RiemannResearch.RH.Pareto

/-- Energy of the first r physical sites strictly beyond the fitted head. -/
def firstPhysicalWindow (N r : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico (N+1) (N+r+1), loss N j

private theorem row_average_sum (N : ℕ) (f : ℕ → ℝ) :
    ∑ y ∈ rowCutoffs N, rowMass N y * f y = avg N f := by
  rw [rowCutoffs,Finset.sum_insert (by simp)]
  simp only [avg,rowMass,if_pos rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro y hy
  rw [if_neg (Finset.mem_Ico.mp hy).2.ne]

private theorem site_defect_sum {N : ℕ} (hN : 0 < N) (j : ℕ) :
    1-value N j = ∑ y ∈ rowCutoffs N, rowMass N y*(1-canonicalMobiusHead y j) := by
  simp_rw [mul_sub,mul_one]
  rw [Finset.sum_sub_distrib,sum_rowMass hN,row_average_sum]
  rfl

private theorem active_window_cutoffs_le (N r j : ℕ) (hj : j ≤ N+r) :
    ((rowCutoffs N).filter (· < j)).card ≤ r := by
  have hsub : (rowCutoffs N).filter (· < j) ⊆ Finset.Ico N (N+r) := by
    intro y hy
    obtain ⟨hy,hyj⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_Ico.mpr ⟨?_,hyj.trans_le hj⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · cases N <;> nlinarith
    · exact (Finset.mem_Ico.mp hy).1
  simpa [Nat.card_Ico] using Finset.card_le_card hsub

private theorem site_defect_window_bound {N r j : ℕ} (hN : 0 < N) (hj0 : 0 < j) (hj : j ≤ N+r)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hrow : ∀ y ∈ rowCutoffs N, y < j → |1-canonicalMobiusHead y j| ≤ δ*(y:ℝ)) :
    |1-value N j| ≤ (r:ℝ)*(2*δ) := by
  rw [site_defect_sum hN]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    (∑ y ∈ rowCutoffs N, |rowMass N y*(1-canonicalMobiusHead y j)|) ≤
        ∑ y ∈ rowCutoffs N, if y < j then 2*δ else 0 := by
      apply Finset.sum_le_sum
      intro y hy
      rw [abs_mul,abs_of_nonneg (rowMass_nonneg hN hy)]
      by_cases h : y < j
      · rw [if_pos h]
        have he := mul_le_mul_of_nonneg_left (hrow y hy h) (rowMass_nonneg hN hy)
        have hm := mul_le_mul_of_nonneg_right (rowMass_mul_index_le hN hy) hδ
        linarith only [he,hm]
      · rw [if_neg h]
        rw [canonicalMobiusHead_exact y j hj0 (le_of_not_gt h)]
        simp
    _ = (((rowCutoffs N).filter (· < j)).card:ℝ)*(2*δ) := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast active_window_cutoffs_le N r j hj)
      (by positivity)

private theorem first_window_energy_le {N r : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 ≤ δ)
    (hrow : ∀ j ∈ Finset.Ico (N+1) (N+r+1), ∀ y ∈ rowCutoffs N,
      y < j → |1-canonicalMobiusHead y j| ≤ δ*(y:ℝ)) :
    firstPhysicalWindow N r ≤ ((r:ℝ)*(2*δ))^2 * ((r:ℝ)/(N:ℝ)^2) := by
  let W := Finset.Ico (N+1) (N+r+1)
  let M := (r:ℝ)*(2*δ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hsum := Finset.sum_le_sum (s := W) (f := loss N)
    (g := fun j => positiveWeight j*M^2) (by
      intro j hj
      have hb := site_defect_window_bound hN (r := r) (j := j)
        ((Nat.succ_pos N).trans_le (Finset.mem_Ico.mp hj).1)
        (by have := (Finset.mem_Ico.mp hj).2; omega) hδ (hrow j hj)
      have hsq := (sq_le_sq₀ (abs_nonneg _) hM).mpr hb
      rw [sq_abs] at hsq
      exact mul_le_mul_of_nonneg_left hsq (positiveWeight_nonneg j))
  rw [← Finset.sum_mul] at hsum
  have hw : (∑ j ∈ W, positiveWeight j) ≤ (r:ℝ)/(N:ℝ)^2 := by
    dsimp [W]
    rw [positiveWeight_interval _ _ (Nat.succ_pos _) (by omega)]
    push_cast
    have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
    have hr : 0 ≤ (r:ℝ) := Nat.cast_nonneg r
    have hd : (N:ℝ)^2 ≤ ((N:ℝ)+1)*((N:ℝ)+r+1) := by
      nlinarith only [hn,hr,mul_nonneg hn.le hr]
    calc
      1/((N:ℝ)+1)-1/((N:ℝ)+r+1) = (r:ℝ)/(((N:ℝ)+1)*((N:ℝ)+r+1)) := by
        field_simp <;> ring
      _ ≤ _ := div_le_div_of_nonneg_left hr (sq_pos_of_pos hn) hd
  change (∑ j ∈ W, loss N j) ≤ M^2*((r:ℝ)/(N:ℝ)^2)
  exact hsum.trans ((mul_le_mul_of_nonneg_right hw (sq_nonneg M)).trans_eq (mul_comm _ _))

/-- The first d sites cost at most 36 d³/N². The bound is uniform in d
and uses only the pointwise bound on a single Möbius row. -/
theorem firstPhysicalWindow_le_width {N : ℕ} (hN : 0 < N) (d : ℕ) :
    firstPhysicalWindow N d ≤ 36*((d:ℝ)^3/(N:ℝ)^2) := by
  have he := first_window_energy_le (N := N) (r := d) hN (δ := 3) (by norm_num) (by
    intro j _ y hy _
    have hypos : 0 < y := by
      rcases Finset.mem_insert.mp hy with he | he
      · rw [he]; exact pow_pos hN _
      · exact hN.trans_le (Finset.mem_Ico.mp he).1
    have hy1 : (1:ℝ) ≤ y := by exact_mod_cast hypos
    have hab := canonicalMobiusHead_abs_le_two_mul y hypos j
    have htri : |1-canonicalMobiusHead y j| ≤ 1+|canonicalMobiusHead y j| := by
      simpa only [sub_eq_add_neg, abs_neg, abs_one] using
        abs_add_le (1:ℝ) (-canonicalMobiusHead y j)
    linarith)
  exact he.trans_eq (by ring)

/-- For any growing fitted-head schedule, bounded r³/N² suffices to make
the energy of the first r physical sites vanish. -/
theorem first_physical_window_tendsto_zero (N r : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hr : ∀ᶠ k in atTop, r k ≤ N k) {B : ℝ} (hB : 0 ≤ B)
    (hscale : ∀ᶠ k in atTop, (r k:ℝ)^3/(N k:ℝ)^2 ≤ B) :
    Tendsto (fun k => firstPhysicalWindow (N k) (r k)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ : ℝ := min 1 (ε/(8*(B+1)))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hsmall : 4*δ^2*B < ε := by
    have h1 : δ ≤ 1 := min_le_left _ _
    have h2 : δ*(8*(B+1)) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp (min_le_right 1 (ε/(8*(B+1))))
    have hsq : δ^2 ≤ δ := by nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr h1)]
    nlinarith only [mul_le_mul_of_nonneg_right hsq hB,h2,hδ,hε]
  have hwin := canonicalMobiusHead_windows_of_mobius_cancellation
    (mobius_sum_div_tendsto_zero_of_reciprocal_tendsto mobiusReciprocalSum_tendsto_zero)
    mobiusReciprocalSum_tendsto_zero 2 (by decide) (δ/2) (by positivity)
  obtain ⟨L,hL⟩ := eventually_atTop.mp hwin
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
      (show 0 < δ/2 by positivity))
  apply eventually_atTop.mp
  filter_upwards [hN.eventually (eventually_ge_atTop (max (max L A) 1)),hr,hscale]
    with k hk hrel hsk
  have hn : 0 < N k := (le_max_right _ _).trans hk
  have hv := first_window_energy_le (N := N k) (r := r k) hn hδ.le (by
    intro j hj y hy hyj
    have hNy : N k ≤ y := by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (show ∀ n : ℕ, n ≤ n^2 by intro n; cases n <;> nlinarith) _
      · exact (Finset.mem_Ico.mp hy).1
    have hbound : j ≤ 2*y := by
      have hj' := (Finset.mem_Ico.mp hj).2
      omega
    have hLy : L ≤ y := (le_max_left L A).trans
      ((le_max_left (max L A) 1).trans (hk.trans hNy))
    have hAy : A ≤ y := (le_max_right L A).trans
      ((le_max_left (max L A) 1).trans (hk.trans hNy))
    have hyr : 0 < (y:ℝ) := Nat.cast_pos.mpr (hn.trans_le hNy)
    have hscalar := (div_lt_iff₀ hyr).mp (hA y hAy)
    have hh := hL y hLy j hyj hbound
    have htri : |1-canonicalMobiusHead y j| ≤ 1+|canonicalMobiusHead y j| := by
      simpa only [sub_eq_add_neg,abs_neg,abs_one] using abs_add_le (1:ℝ) (-canonicalMobiusHead y j)
    linarith only [hscalar,hh,htri])
  have hfactor : ((r k:ℝ)*(2*δ))^2 * ((r k:ℝ)/(N k:ℝ)^2) =
      4*δ^2*((r k:ℝ)^3/(N k:ℝ)^2) := by ring
  rw [hfactor] at hv
  have hnonneg : 0 ≤ firstPhysicalWindow (N k) (r k) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (positiveWeight_nonneg j) (sq_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnonneg]
  exact (hv.trans (mul_le_mul_of_nonneg_left hsk (by positivity))).trans_lt hsmall

/-- The power boundary is attained on the cube schedule. -/
theorem first_physical_window_cube_tendsto_zero :
    Tendsto (fun m : ℕ => firstPhysicalWindow (m^3) (m^2)) atTop (𝓝 0) := by
  have hp (m : ℕ) (hm : 0 < m) : m^2 ≤ m^3 := by
    calc m^2 = m^2*1 := by simp
         _ ≤ m^2*m := Nat.mul_le_mul_left _ hm
         _ = m^3 := by ring
  have hN : Tendsto (fun m : ℕ => m^3) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro m
    cases m with
    | zero => simp
    | succ m => exact (show m+1 ≤ (m+1)^2 by nlinarith).trans (hp _ (Nat.succ_pos _))
  have hr : ∀ᶠ m : ℕ in atTop, m^2 ≤ m^3 :=
    (eventually_ge_atTop (1:ℕ)).mono (fun m hm => hp m hm)
  have hscale : ∀ᶠ m : ℕ in atTop, ((m^2:ℕ):ℝ)^3 / ((m^3:ℕ):ℝ)^2 ≤ 1 := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    have hmr : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
    push_cast
    have hid : ((m:ℝ)^2)^3 = ((m:ℝ)^3)^2 := by ring
    rw [hid,div_self (by positivity)]
  exact first_physical_window_tendsto_zero (fun m => m^3) (fun m => m^2) hN hr (B := 1)
    (by norm_num) hscale

/-- The classical square-root logarithmic contour controls every first
physical window of width at most N simultaneously. -/
theorem first_window_classical_contour (c : ℝ) (hc : 0 < c)
    (he : c < RiemannResearch.NumberTheory.PrimeNumberTheorem.Quantitative.MobiusContour.contourEndpoint) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ r ≤ N,
      firstPhysicalWindow N r ≤ 4 *
        (2/(N:ℝ)+16*C*Real.exp (-c*Real.sqrt (Real.log (N:ℝ))))^2 *
        ((r:ℝ)^3/(N:ℝ)^2) := by
  obtain ⟨C,hC,hraw⟩ := mobius_quadratic_window_rates_of_classical_contour c hc he
  obtain ⟨L,hL⟩ := eventually_atTop.mp hraw
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (max L 1)] with N hN
  have hNpos : 0 < N := (le_max_right _ _).trans hN
  have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr hNpos
  let E := C*Real.exp (-c*Real.sqrt (Real.log (N:ℝ)))
  have hE : 0 ≤ E := mul_nonneg hC (Real.exp_pos _).le
  intro r hr
  have hb := first_window_energy_le (N := N) (r := r) hNpos
    (show 0 ≤ 2/(N:ℝ)+16*E by positivity) (by
      intro j hj y hy hyj
      have hNy : N ≤ y := by
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact (show ∀ n : ℕ, n ≤ n^2 by intro n; cases n <;> nlinarith) N
        · exact (Finset.mem_Ico.mp hy).1
      have hyr : (N:ℝ) ≤ y := by exact_mod_cast hNy
      have hy1 : 1 ≤ (y:ℝ) := by exact_mod_cast hNpos.trans_le hNy
      have hMN := (hL N ((le_max_left L 1).trans hN)).1
      have hmy := (hL y (((le_max_left L 1).trans hN).trans hNy)).2
      have hmono := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt (Real.log_le_log hNr hyr)) (neg_nonpos.mpr hc.le))) hC
      have hj2 : j ≤ 2*(y+1) := by have := (Finset.mem_Ico.mp hj).2; omega
      have hs := canonicalMobiusHead_window_bound y j 2 E hE hyj hj2
        (fun t hyt => hMN t (hNy.trans hyt)) (hmy.trans hmono)
      push_cast at hs
      have htri : |1-canonicalMobiusHead y j| ≤ 1+|canonicalMobiusHead y j| := by
        simpa only [sub_eq_add_neg,abs_neg,abs_one] using abs_add_le (1:ℝ) (-canonicalMobiusHead y j)
      have htwo : 2 ≤ (2/(N:ℝ))*(y:ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hyr (show 0 ≤ 2/(N:ℝ) by positivity)
        simpa only [div_mul_cancel₀ _ hNr.ne'] using hm
      linarith only [htri,hs,htwo,mul_le_mul_of_nonneg_left hy1 hE])
  dsimp only [E] at hb
  exact hb.trans_eq (by ring)

#print axioms first_window_classical_contour

#print axioms first_physical_window_tendsto_zero
#print axioms first_physical_window_cube_tendsto_zero
end RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
