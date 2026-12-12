import RiemannResearch.Analysis.SignedPrimeCesaro
import RiemannResearch.RH.RiemannHypothesisStrip
import RiemannResearch.RH.WeilExplicitFormula.ZetaReflect
import RiemannResearch.Analysis.PowerSumCutoff
import RiemannResearch.RH.WeilExplicitFormula.ThmE.SeamL
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicity forces harmonic growth of signed prime-power mass

The Mellin weight can approach the boundary from the right as the test
point does. The factor between their distances is 1+t and tends to one.
Consequently a prefix bound by B + c H_N must pay the full multiplicity
in the coefficient c. H_N here denotes the N-th harmonic number.

For the local pole calculation see the repository's
`ReciprocalLogDerivOrder.zeta_logDeriv_residue` proof, adapted to a general
analytic germ. The arithmetic part uses only finite summation by parts and
the elementary integral comparison `PowerSumCutoff.mass_bounds`.
-/

noncomputable section
open Filter Set Asymptotics
open scoped Topology
namespace RiemannResearch.Analysis.SignedPrimeCesaro

/-- Decreasing reweighting preserves every uniform upper bound on signed prefixes.
The strengthened induction statement contains the final unsummed term. -/
private theorem weighted_prefix_upper {a w : ℕ → ℝ} {B : ℝ}
    (ha : ∀ N, ∑ n ∈ Finset.range N, a n ≤ B)
    (hw : ∀ n, 0 ≤ w n) (hd : ∀ n, w (n + 1) ≤ w n) (h0 : w 0 = 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, w n * a n ≤ B := by
  have h (K : ℕ) :
      (∑ n ∈ Finset.range K, w n * a n) +
        w K * (B - ∑ n ∈ Finset.range K, a n) ≤ B := by
    induction K with
    | zero => simp [h0]
    | succ k ih =>
      apply le_trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (hd k) (sub_nonneg.mpr (ha (k+1)))))
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  exact (le_add_of_nonneg_right (mul_nonneg (hw N) (sub_nonneg.mpr (ha N)))).trans (h N)

variable {D : Source} {b B c : ℝ}

/-- A harmonic upper bound on finite prefixes gives a sharp Abelian upper bound. -/
theorem weighted_of_harmonic_prefix (hc : 0 ≤ c)
    (h : ∀ N, ∑ n ∈ Finset.range N, massTerm D b n ≤
      B + c * ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹)
    {t : ℝ} (ht : 0 < t) :
    Weighted D (b+t) ∧ (∑' n, massTerm D (b+t) n) ≤ B + c * (1 + 1/t) := by
  let w (n : ℕ) := ((n : ℝ) + 1) ^ (-t)
  let a (n : ℕ) := massTerm D b n - c * ((n : ℝ) + 1)⁻¹
  have ha (N : ℕ) : ∑ n ∈ Finset.range N, a n ≤ B := by
    unfold a
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith [h N]
  have hd (n : ℕ) : w (n+1) ≤ w n := by
    unfold w
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
  have he (n : ℕ) :
      w n * a n = massTerm D (b+t) n - c * ((n : ℝ) + 1) ^ (-1 - t) := by
    unfold w a massTerm
    rw [Nat.cast_succ, show -(b+t)-1 = -t+(-b-1) by ring,
      show -1-t = -t+(-1) by ring, Real.rpow_add (by positivity : 0 < (n:ℝ)+1),
      Real.rpow_add (by positivity : 0 < (n:ℝ)+1)]
    simp only [Real.rpow_neg_one]
    ring
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-1 - t)) := by
    simpa only [Nat.cast_succ] using (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith : -1 - t < -1))
  have hprefix (N : ℕ) : ∑ n ∈ Finset.range N, massTerm D (b+t) n ≤ B + c * (1 + 1/t) := by
    have hu := weighted_prefix_upper (w := w) ha
      (fun n => by unfold w; positivity) hd (by simp [w]) N
    simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum] at hu
    have hh := (hs.sum_le_tsum (Finset.range N) (fun n _ => by positivity)).trans
      (PowerSumCutoff.mass_bounds ht).2
    linarith [mul_le_mul_of_nonneg_left hh hc]
  have hm : Summable (massTerm D (b+t)) :=
    summable_of_sum_range_le (fun n => by unfold massTerm; positivity) hprefix
  exact ⟨hm, le_of_tendsto hm.hasSum.tendsto_sum_nat (Eventually.of_forall hprefix)⟩

private theorem scaled_logDeriv_limit {f : ℂ → ℂ} {ρ : ℂ}
    (ha : AnalyticAt ℂ f ρ) (hfin : analyticOrderAt f ρ ≠ ⊤) :
    Tendsto (fun z => (z-ρ) * logDeriv f z) (𝓝[≠] ρ)
      (𝓝 (analyticOrderNatAt f ρ : ℂ)) := by
  let m := analyticOrderNatAt f ρ
  obtain ⟨g, hg, hg₀, hfac⟩ := ha.analyticOrderAt_ne_top.mp hfin
  have hfactor : f =ᶠ[𝓝 ρ] (fun z => (z-ρ)^m * g z) := hfac
  have hreg : ContinuousAt (fun z => logDeriv g z) ρ :=
    hg.deriv.continuousAt.div hg.continuousAt hg₀
  have hlim : Tendsto (fun z => (m:ℂ) + (z-ρ)*logDeriv g z) (𝓝[≠] ρ) (𝓝 (m:ℂ)) := by
    have hcont : ContinuousAt (fun z => (m:ℂ) + (z-ρ)*logDeriv g z) ρ :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hreg)
    simpa only [sub_self, zero_mul, add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hfactor.eventually_nhds,
    mem_nhdsWithin_of_mem_nhds (hg.continuousAt.eventually_ne hg₀),
    mem_nhdsWithin_of_mem_nhds hg.eventually_analyticAt] with z hz hfz hgz hagz
  have hzr : z-ρ ≠ 0 := sub_ne_zero.mpr (by simpa using hz)
  have hh : f =ᶠ[𝓝 z] (fun u : ℂ => (u-ρ)^m * g u) := hfz
  have he : logDeriv f z = logDeriv (fun u : ℂ => (u-ρ)^m * g u) z := by
    simp only [logDeriv_apply, hh.deriv_eq, hh.self_of_nhds]
  have hw : logDeriv (fun u : ℂ => (u-ρ)^m) z = (m:ℂ)/(z-ρ) := by
    rw [show (fun u : ℂ => (u-ρ)^m) = (fun u : ℂ => u^m) ∘ (fun u => u-ρ) from rfl,
      logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]
    simp
  rw [he, logDeriv_mul (f := fun u : ℂ => (u-ρ)^m) (g := g) z
    (pow_ne_zero _ hzr) hgz (by fun_prop) hagz.differentiableAt, hw]
  field_simp [hzr]

/-- A uniform harmonic envelope bounds the actual analytic multiplicity.
The finite additive constant B disappears in the limit. -/
theorem multiplicity_le_harmonic_slope {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hc : 0 ≤ c)
    (h : ∀ N, ∑ n ∈ Finset.range N, massTerm D ρ.re n ≤
      B + c * ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹) :
    (analyticOrderNatAt D.L ρ : ℝ) ≤ ‖ρ * (ρ+1)‖ * c := by
  have hρ : ρ ∈ ({1}ᶜ : Set ℂ) := by
    intro he
    change ρ = 1 at he
    simp [he] at h1
  have hfin := finite_order D h1
  let z (t : ℝ) := ρ + ((t * (1+t) : ℝ) : ℂ)
  have hzc : Continuous z := by unfold z; fun_prop
  have hzt : Tendsto z (𝓝[>] 0) (𝓝[≠] ρ) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa [z] using (hzc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      have hne : t * (1+t) ≠ 0 := by positivity
      change ρ + ((t * (1+t) : ℝ) : ℂ) ≠ ρ
      simpa only [ne_eq, add_eq_left, Complex.ofReal_eq_zero] using hne
  have hl : Tendsto (fun t => ‖(z t-ρ)*logDeriv D.L (z t)‖)
      (𝓝[>] (0:ℝ)) (𝓝 (analyticOrderNatAt D.L ρ : ℝ)) := by
    simpa only [Function.comp_def, Complex.norm_natCast] using
      ((scaled_logDeriv_limit (D.analytic ρ hρ) hfin).comp hzt).norm
  let F (t : ℝ) := (1+t) * ‖z t * (z t + 1)‖ * (B*t + c*(t+1))
  have hF : Continuous F := by unfold F; fun_prop
  have hu : Tendsto F (𝓝[>] 0) (𝓝 (‖ρ * (ρ+1)‖ * c)) := by
    simpa [F, z] using (hF.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have he : Tendsto (fun t => t * (1+t) * ‖D.regular (z t)‖)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc0 : ContinuousAt (fun t => t * (1+t) * ‖D.regular (z t)‖) 0 := by
      have hreg : ContinuousAt D.regular (z 0) := by
        simpa [z] using (D.correction ρ hρ).continuousAt
      exact (continuousAt_id.mul (continuousAt_const.add continuousAt_id)).mul
        (hreg.comp hzc.continuousAt).norm
    simpa only [zero_mul] using hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hu' := hu.add he
  rw [add_zero] at hu'
  apply le_of_tendsto_of_tendsto hl hu'
  have hright : ∀ᶠ t in 𝓝[>] (0:ℝ), (z t).re < 1 :=
    (hzt.mono_right nhdsWithin_le_nhds).eventually
      ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds h1)
  filter_upwards [self_mem_nhdsWithin, hright] with t ht ht'
  change 0 < t at ht
  have hz : ρ.re + t < (z t).re := by
    simp only [z, Complex.add_re, Complex.ofReal_re]
    nlinarith [sq_pos_of_pos ht]
  obtain ⟨hw,hup⟩ := weighted_of_harmonic_prefix hc h ht
  have hd := logDeriv_bound (by linarith : 0 < ρ.re + t) hw hz ht'
  rw [norm_mul, show z t - ρ = ((t * (1+t) : ℝ) : ℂ) by unfold z; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc
    _ ≤ t * (1+t) * (‖z t * (z t+1)‖ * (B + c * (1 + 1/t)) + ‖D.regular (z t)‖) :=
      mul_le_mul_of_nonneg_left (hd.trans (add_le_add
        (mul_le_mul_of_nonneg_left hup (norm_nonneg _)) le_rfl)) (by positivity)
    _ = F t + t * (1+t) * ‖D.regular (z t)‖ := by unfold F; field_simp

/-- For every c below the multiplicity threshold, the excess over c H_N
is unbounded above. This is stronger than mere nonsummability. -/
theorem unbounded_harmonic_excess {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hc : 0 ≤ c)
    (hsmall : ‖ρ * (ρ + 1)‖ * c < (analyticOrderNatAt D.L ρ : ℝ)) (K : ℝ) :
    ∃ N, K + c * (∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹) <
      ∑ n ∈ Finset.range N, massTerm D ρ.re n := by
  by_contra! h
  exact hsmall.not_ge (multiplicity_le_harmonic_slope h0 h1 hc h)

/-- A zero on the damping line prevents absolute summability there. -/
theorem not_weighted_of_zero {ρ : ℂ} (hz : D.L ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : ¬ Weighted D ρ.re := by
  intro hw
  have hs : Summable (massTerm D ρ.re) := hw
  have hρ : ρ ∈ ({1}ᶜ : Set ℂ) := by
    intro he
    change ρ = 1 at he
    simp [he] at h1
  have hm : analyticOrderNatAt D.L ρ ≠ 0 := by
    intro he
    have hn : analyticOrderAt D.L ρ ≠ 0 := (D.analytic ρ hρ).analyticOrderAt_ne_zero.mpr hz
    rw [← Nat.cast_analyticOrderNatAt (finite_order D h1), he, Nat.cast_zero] at hn
    exact hn rfl
  have hp : 0 < (analyticOrderNatAt D.L ρ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  obtain ⟨N, hN⟩ := unbounded_harmonic_excess (D := D) h0 h1
    (le_refl (0:ℝ)) (by simpa using hp) (∑' n, massTerm D ρ.re n)
  rw [zero_mul, add_zero] at hN
  exact hN.not_ge (hs.sum_le_tsum _ (fun n _ => by unfold massTerm; positivity))

/-- Each exponent is tested separately, after signed averaging. -/
def MeanMass (D : Source) : Prop :=
  ∀ a : ℝ, 1/2 < a →
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, ‖signedMean D n‖)
      =O[atTop] fun N : ℕ => (N : ℝ) ^ (a + 1)

theorem no_right_zero (h : MeanMass D) {ρ : ℂ} (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1) :
    D.L ρ ≠ 0 := by
  obtain ⟨a, ha, haρ⟩ := exists_between h0
  exact fun hz => not_weighted_of_zero hz (by linarith) h1
    (weighted_of_mean_mass (by linarith) haρ (h a ha))

/-- The signed mass estimate for the centered sequence Λ−1 remains open. -/
theorem riemannHypothesis_of_mean_mass (h : MeanMass zeta) : RiemannHypothesis := by
  apply RiemannResearch.RH.riemannHypothesis_iff_strip_zeros_on_line.mpr
  intro ρ hz h0 h1
  apply le_antisymm
  · exact le_of_not_gt fun he => no_right_zero h he h1 hz
  · by_contra! he
    have hr := Zeta23.zeta_reflect_zero ρ ⟨hz, h0, h1⟩
    apply no_right_zero h _ hr.2.2 hr.1
    simp [Zeta23.reflect]
    linarith

/-- The same signed mass estimate for χΛ implies criticality at every primitive
conductor q > 1, including complex characters. The upper bound remains open. -/
theorem character_critical_of_mean_mass {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : 1 < q) (hp : χ.IsPrimitive)
    (h : MeanMass (character χ (Zeta23.ThmE.ne_one_of_primitive hq hp)))
    {ρ : ℂ} (hz : χ.LFunction ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    ρ.re = 1/2 := by
  apply le_antisymm
  · exact le_of_not_gt fun he => no_right_zero h he h1 hz
  · by_contra! he
    have hr := Zeta23.ThmE.L_reflect_zero hq hp ρ ⟨hz, h0, h1⟩
    apply no_right_zero h _ hr.2.2 hr.1
    simp [Zeta23.reflect]
    linarith

#print axioms unbounded_harmonic_excess
#print axioms riemannHypothesis_of_mean_mass
#print axioms character_critical_of_mean_mass

end RiemannResearch.Analysis.SignedPrimeCesaro
