import RiemannResearch.Analysis.HardyZSignStopLoss
import RiemannResearch.Analysis.HardyZClusterSlopes

/-!
# A finite lower bound on simple critical roots from mollified endpoint data

The error term comes from a third derivative integral. A sign change
without a simple root forces an odd critical root of order at least three.
The correction is inside the positive part so cells with no evidence
incur no charge. No upper bound on any moment is assumed.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23 Zeta23.RvM
open Zeta23.XiPrime (sline sline_ne_one sline_re sline_im hardyZ ZC hardyZ_eq
  hasDerivAt_zeta_sline hasDerivAt_sline norm_ephase)
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.CriticalSignDetector
open ActualZeroOrdinate ActualZeroCollisionCertificate FixedRankContour

private theorem simple_sum (T : ℝ) : simpleCriticalCount T =
    ∑ ρ ∈ cutoff T, if ρ.re = 1 / 2 ∧ zeroMult ρ = 1 then 1 else 0 := by
  apply Nat.add_right_cancel (m := oddMultiple T)
  rw [← reversals_split, reversals, oddMultiple, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  by_cases h : ρ.re = 1 / 2 <;> by_cases hk : zeroMult ρ = 1 <;> simp [h,hk]

theorem simple_mono : Monotone simpleCriticalCount := by
  intro a b hab
  rw [simple_sum,simple_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact fun ρ h => mem_cutoff.mpr
      ⟨(mem_cutoff.mp h).1,(mem_cutoff.mp h).2.1,(mem_cutoff.mp h).2.2.trans hab⟩
  · exact fun _ _ _ => Nat.zero_le _

theorem triple_of_pulse {a b : ℝ} (hab : a ≤ b) (hp : pulse a b = 1)
    (hs : simpleCriticalCount a = simpleCriticalCount b) :
    ∃ r ∈ Ioc a b, 3 ≤ zeroMult (sline r) := by
  have h := pulse_pairs hab
  rw [hp,reversals_split,reversals_split,hs] at h
  have hm : oddMultiple a < oddMultiple b := by
    by_contra! hn
    have hh : (oddMultiple b : ℝ) ≤ oddMultiple a := by exact_mod_cast hn
    push_cast at h
    linarith [show 0 ≤ (↑((reversals b - reversals a) / 2) : ℝ) by positivity]
  by_contra! hn
  have hsub : cutoff a ⊆ cutoff b := fun ρ hρ => mem_cutoff.mpr
    ⟨(mem_cutoff.mp hρ).1,(mem_cutoff.mp hρ).2.1,(mem_cutoff.mp hρ).2.2.trans hab⟩
  apply hm.ne
  unfold oddMultiple
  apply Finset.sum_subset hsub
  intro ρ hρ hnot
  obtain ⟨hz,hp',ht⟩ := mem_cutoff.mp hρ
  have hl : a < ρ.im := lt_of_not_ge fun hle => hnot (mem_cutoff.mpr ⟨hz,hp',hle⟩)
  split_ifs with hc
  · have he : sline ρ.im = ρ := Complex.ext ((sline_re _).trans hc.1.symm) (sline_im _)
    have hh := hn ρ.im ⟨hl,ht⟩
    rw [he] at hh
    have := hc.2
    omega
  · rfl

private theorem zeta_regular (r : ℝ) : AnalyticAt ℂ riemannZeta (sline r) := by
  have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun _ h => (differentiableAt_riemannZeta h).differentiableWithinAt
  exact hd.analyticAt (isOpen_compl_singleton.mem_nhds (sline_ne_one r))

/-- The multiplier may be complex valued. Only the norm enters the
real sign test. Keep the actual three derivatives in the data. -/
structure Weight where
  m : ℝ → ℂ
  m₁ : ℝ → ℂ
  m₂ : ℝ → ℂ
  dm : ∀ r, HasDerivAt m (m₁ r) r
  dm₁ : ∀ r, HasDerivAt m₁ (m₂ r) r
  v : ℝ → ℂ
  w : ℝ → ℂ
  z : ℝ → ℂ
  df : ∀ r, HasDerivAt (fun t => riemannZeta (sline t) * m t) (v r) r
  dv : ∀ r, HasDerivAt v (w r) r
  dw : ∀ r, HasDerivAt w (z r) r
  continuous : Continuous z

def Weight.F (W : Weight) (t : ℝ) := riemannZeta (sline t) * W.m t

theorem Weight.triple (W : Weight) {r : ℝ} (hr : 3 ≤ zeroMult (sline r)) :
    W.F r = 0 ∧ W.v r = 0 ∧ W.w r = 0 := by
  have ho : ((3 : ℕ) : ℕ∞) ≤ analyticOrderAt riemannZeta (sline r) :=
    by
      by_cases hh : analyticOrderAt riemannZeta (sline r) = ⊤
      · rw [hh]; exact le_top
      · calc
          _ ≤ (↑(zeroMult (sline r)) : ℕ∞) := Nat.cast_le.mpr hr
          _ = _ := ENat.natCast_toNat hh
  have hj := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (zeta_regular r)).mp ho
  have h₀ : riemannZeta (sline r) = 0 := by simpa using hj 0 (by decide)
  have h₁ : deriv riemannZeta (sline r) = 0 := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hj 1 (by decide)
  have h₂ : deriv (deriv riemannZeta) (sline r) = 0 := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hj 2 (by decide)
  let g := fun t => deriv riemannZeta (sline t) * Complex.I
  have he : W.v = fun t => g t * W.m t + riemannZeta (sline t) * W.m₁ t := by
    funext t
    exact (W.df t).unique ((hasDerivAt_zeta_sline t).fun_mul (W.dm t))
  have hg : HasDerivAt g (deriv (deriv riemannZeta) (sline r) * Complex.I * Complex.I) r :=
    (((zeta_regular r).deriv.differentiableAt.hasDerivAt.comp r
      (hasDerivAt_sline r))).mul_const Complex.I
  have hh := W.dv r
  rw [he] at hh
  have h₂' := hh.unique ((hg.fun_mul (W.dm r)).add
    ((hasDerivAt_zeta_sline r).fun_mul (W.dm₁ r)))
  exact ⟨by simp [Weight.F,h₀], by simp [he,g,h₀,h₁], by simpa [g,h₀,h₁,h₂] using h₂'⟩

theorem score_right (x y : ℝ) : score x y ≤ |y| := by
  rw [score_eq]
  apply (min_le_right _ _).trans
  have h : |x| ≤ |x+y| + |y| := by simpa using abs_sub_le (x+y) 0 y
  unfold overlap
  linarith only [h]

def Weight.value (W : Weight) (c t : ℝ) : ℝ := (c * ‖W.m t‖) * hardyZ t

theorem Weight.value_abs (W : Weight) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    |W.value c t| = c * ‖W.F t‖ := by
  have h : |hardyZ t| = ‖riemannZeta (sline t)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hardyZ_eq, ZC, norm_mul, norm_ephase, one_mul]
  rw [Weight.value, abs_mul, abs_of_nonneg (by positivity), h, Weight.F, norm_mul]
  ring

/-- The positive part retains only the evidence left after paying for a
possible multiple odd zero. -/
def Weight.cell (W : Weight) (c a b : ℝ) : ℝ :=
  max 0 (score (W.value c a) (W.value c b) -
    c * ((b-a)^2 * ∫ t in a..b, ‖W.z t‖))

/-- Directly counts simple critical roots, with coefficient one. -/
theorem Weight.cell_le (W : Weight) {a b c : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hga : GoodHeight a) (hgb : GoodHeight b) (hc : 0 ≤ c) :
    W.cell c a b ≤ (simpleCriticalCount b : ℝ) - simpleCriticalCount a := by
  have hlo : (simpleCriticalCount a : ℝ) ≤ simpleCriticalCount b := by
    exact_mod_cast simple_mono hab.le
  have hnon : 0 ≤ ∫ t in a..b, ‖W.z t‖ :=
    intervalIntegral.integral_nonneg hab.le (fun t _ => norm_nonneg _)
  have hsc : score (W.value c a) (W.value c b) ≤ pulse a b :=
    score_le_pulse ha hab hga hgb (mul_nonneg hc (norm_nonneg _))
      (mul_nonneg hc (norm_nonneg _))
  unfold cell
  refine max_le (sub_nonneg.mpr hlo) ?_
  rcases pulse_binary a b with hp|hp
  · rw [hp] at hsc
    exact (sub_le_self _ (by positivity)).trans (hsc.trans (sub_nonneg.mpr hlo))
  rw [hp] at hsc
  rcases (simple_mono hab.le).eq_or_lt with he|he
  · obtain ⟨r,hr,hm⟩ := triple_of_pulse hab.le hp he
    obtain ⟨h₀,h₁,h₂⟩ := W.triple hm
    have hb := triple_endpoint_le W.df W.dv W.dw W.continuous hr.2 h₀ h₁ h₂
    have hi : (∫ t in r..b, ‖W.z t‖) ≤ ∫ t in a..b, ‖W.z t‖ :=
      intervalIntegral.integral_mono_interval hr.1.le hr.2 le_rfl
        (Eventually.of_forall fun t => norm_nonneg _) (W.continuous.norm.intervalIntegrable a b)
    rw [he, sub_self, sub_nonpos]
    apply (score_right _ _).trans
    rw [W.value_abs hc]
    apply mul_le_mul_of_nonneg_left _ hc
    apply hb.trans
    apply mul_le_mul _ hi
      (intervalIntegral.integral_nonneg hr.2 (fun t _ => norm_nonneg _)) (sq_nonneg _)
    exact pow_le_pow_left₀ (sub_nonneg.mpr hr.2) (sub_le_sub_left hr.1.le b) 2
  · have h₁ : (simpleCriticalCount a : ℝ) + 1 ≤ simpleCriticalCount b := by
      exact_mod_cast (show simpleCriticalCount a + 1 ≤ simpleCriticalCount b from he)
    exact (sub_le_self _ (by positivity)).trans (hsc.trans (by linarith only [h₁]))

/-- Vary both multiplier and gain from cell to cell. -/
theorem Grid.simple_certificate {T : ℝ} (G : Grid T) (W : ℕ → Weight)
    (c : ℕ → ℝ) (hc : ∀ i < G.n, 0 ≤ c i) :
    (∑ i ∈ Finset.range G.n, (W i).cell (c i) (G.t i) (G.t (i+1))) ≤
      (simpleCriticalCount (G.t G.n) : ℝ) - simpleCriticalCount (G.t 0) := by
  rw [← Finset.sum_range_sub (fun i => (simpleCriticalCount (G.t i) : ℝ))]
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.mem_range.mp hi
  exact (W i).cell_le (G.first_le i h.le) (G.step i h) (G.good i h.le)
    (G.good (i+1) h) (hc i h)

/-- Every C³ multiplier supplies the derivative data. -/
def Weight.ofC3 (m : ℝ → ℂ) (hm : ContDiff ℝ 3 m) : Weight := by
  have hs : ContDiff ℝ 3 sline := by
    have ht : ContDiff ℝ 3 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    exact contDiff_const.add (ht.mul contDiff_const)
  have hz : ContDiff ℝ 3 (fun t => riemannZeta (sline t)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    exact ((zeta_regular t).contDiffAt.restrict_scalars ℝ).comp t hs.contDiffAt
  let f := fun t => riemannZeta (sline t) * m t
  have hf : ContDiff ℝ 3 f := hz.mul hm
  have hm' : ContDiff ℝ 2 (deriv m) := ContDiff.deriv' (n := 2) hm
  have hv : ContDiff ℝ 2 (deriv f) := ContDiff.deriv' (n := 2) hf
  have hw : ContDiff ℝ 1 (deriv (deriv f)) := ContDiff.deriv' (n := 1) hv
  exact {
    m := m
    m₁ := deriv m
    m₂ := deriv (deriv m)
    dm := fun r => (hm.differentiable (by norm_num) r).hasDerivAt
    dm₁ := fun r => (hm'.differentiable (by norm_num) r).hasDerivAt
    v := deriv f
    w := deriv (deriv f)
    z := deriv (deriv (deriv f))
    df := fun r => (hf.differentiable (by norm_num) r).hasDerivAt
    dv := fun r => (hv.differentiable (by norm_num) r).hasDerivAt
    dw := fun r => (hw.differentiable (by norm_num) r).hasDerivAt
    continuous := hw.continuous_deriv_one }

/-- No multiplier or extra regularity premise in this specialization. -/
theorem simple_cell {a b c : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hga : GoodHeight a) (hgb : GoodHeight b) (hc : 0 ≤ c) :
    max 0 (score (c * hardyZ a) (c * hardyZ b) -
      c * ((b-a)^2 * ∫ t in a..b, ‖deriv (deriv (deriv
        (fun x => riemannZeta (sline x)))) t‖)) ≤
      (simpleCriticalCount b : ℝ) - simpleCriticalCount a := by
  simpa only [Weight.cell, Weight.value, Weight.ofC3, norm_one, mul_one] using
    (Weight.ofC3 (fun _ => 1) contDiff_const).cell_le ha hab hga hgb hc

/-- Only a lower estimate on these explicit real quantities is needed.
No distribution of positive gaps is required. -/
def CertificateLower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    ∃ (G : Grid T) (W : ℕ → Weight) (c : ℕ → ℝ), (∀ i < G.n, 0 ≤ c i) ∧
      (1 - ε) * (Ncount 0 T : ℝ) ≤
        ∑ i ∈ Finset.range G.n, (W i).cell (c i) (G.t i) (G.t (i+1))

theorem density_of_certificate (h : CertificateLower) :
    SimpleDensity ∧ Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  suffices hs : SimpleDensity from
    ⟨hs,(simpleCriticalDensity_iff_criticalDensity_and_nonsimpleCritical.mp hs).1⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [h ((1-a)/2) (by linarith), eventually_count_pos] with T he hn
    obtain ⟨G,W,c,hc,hg⟩ := he
    have hp : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hn
    apply (lt_div_iff₀ hp).mpr
    have hm : (simpleCriticalCount (G.t G.n) : ℝ) ≤ simpleCriticalCount T := by
      exact_mod_cast simple_mono G.last
    exact (mul_lt_mul_of_pos_right (show a < 1 - (1-a)/2 by linarith) hp).trans_le
      (hg.trans ((G.simple_certificate W c hc).trans
        ((sub_le_self _ (Nat.cast_nonneg _)).trans hm)))
  · intro b hb
    filter_upwards [eventually_count_pos] with T hn
    have hp : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hn
    have hm := (simpleCriticalCount_le_criticalLineCount T).trans (criticalLineCount_le_count T)
    exact lt_of_le_of_lt ((div_le_one hp).mpr (by exact_mod_cast hm)) hb

/-- The signal before capping, and the cost for unit gain. -/
def Weight.signal (W : Weight) (a b : ℝ) :=
  overlap (W.value 1 a) (W.value 1 b)

def Weight.cost (W : Weight) (a b : ℝ) :=
  (b-a)^2 * ∫ t in a..b, ‖W.z t‖

theorem Weight.signal_nonneg (W : Weight) (a b : ℝ) : 0 ≤ W.signal a b :=
  div_nonneg (sub_nonneg.mpr (abs_add_le _ _)) (by norm_num)

theorem Weight.cell_formula (W : Weight) {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    W.cell c a b = max 0 (min 1 (c * W.signal a b) - c * W.cost a b) := by
  have hv (x : ℝ) : W.value c x = c * W.value 1 x := by unfold value; ring
  have ho : overlap (W.value c a) (W.value c b) = c * W.signal a b := by
    rw [hv a, hv b, signal, overlap, overlap, ← mul_add, abs_mul, abs_mul,
      abs_mul, abs_of_nonneg hc]
    ring
  rw [cell, score_eq, ho, cost]

/-- Exact best nonnegative gain for this bound. Use Lean's total inverse
at zero signal, in which case every gain returns zero. -/
theorem Weight.cell_optimal (W : Weight) {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) :
    W.cell c a b ≤ W.cell (W.signal a b)⁻¹ a b := by
  have hs := W.signal_nonneg a b
  have ht : 0 ≤ W.cost a b := mul_nonneg (sq_nonneg _)
    (intervalIntegral.integral_nonneg hab (fun t _ => norm_nonneg _))
  rw [W.cell_formula hc, W.cell_formula (inv_nonneg.mpr hs)]
  apply max_le (le_max_left _ _)
  rcases hs.eq_or_lt with hz|hp
  · rw [← hz, mul_zero, min_eq_right zero_le_one]
    exact (sub_nonpos.mpr (mul_nonneg hc ht)).trans (le_max_left _ _)
  rw [inv_mul_cancel₀ hp.ne', min_self]
  rcases le_total c (W.signal a b)⁻¹ with hl|hl
  · have hu : c * W.signal a b ≤ 1 :=
      (mul_le_mul_of_nonneg_right hl hs).trans_eq (inv_mul_cancel₀ hp.ne')
    rw [min_eq_right hu]
    have he : c * W.signal a b - c * W.cost a b =
        (c * W.signal a b) * (1 - (W.signal a b)⁻¹ * W.cost a b) := by
      field_simp
    rw [he]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hc hs)).trans
      (mul_le_of_le_one_left (le_max_left _ _) hu)
  · exact (sub_le_sub (min_le_left _ _) (mul_le_mul_of_nonneg_right hl ht)).trans
      (le_max_right _ _)

theorem Weight.best_cell {a b : ℝ} (W : Weight) (hp : 0 < W.signal a b) :
    W.cell (W.signal a b)⁻¹ a b = max 0 (1 - W.cost a b / W.signal a b) := by
  rw [W.cell_formula (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne', min_self, div_eq_inv_mul]

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.triple_of_pulse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms triple_of_pulse

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Weight.triple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Weight.triple

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Weight.cell_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Weight.cell_le

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Grid.simple_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Grid.simple_certificate

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.simple_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simple_cell

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.density_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms density_of_certificate

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Weight.cell_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Weight.cell_optimal

end RiemannResearch.Analysis.CriticalSignDetector
