import RiemannResearch.Analysis.JacobiMinorEnergy
import RiemannResearch.Analysis.FourierL1L2Plancherel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms
import RiemannResearch.RH.RamanujanOrdinatePhases
import RiemannResearch.RH.ParetoPacketGreenGram
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Major-arc capture from a fixed-frequency Mellin limit

Source: user's Jacobi question, JacobiMinorEnergy (cffd7194) and the accompanying
JacobiFixedCapture.md. The arithmetic approximation of the actual arc is a
separate analytic input. No assertion about minor-arc savings is used here.
-/
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped Topology
namespace RiemannResearch.Analysis.JacobiGap

/-- The fixed-frequency Mellin profile, with the sign from the two real channels. -/
def dyadicProfile (t : ℝ) : ℂ :=
  ∫ u in Set.Icc (1 : ℝ) 2, Complex.exp (Complex.I * t * Real.log u)

def logDensity : ℝ → ℂ :=
  (Set.Icc (0 : ℝ) (Real.log 2)).indicator (fun x => (Real.exp x : ℂ))

private theorem density_norm :
    (∫ x, ‖logDensity x‖^2) = 3 / 2 := by
  have he : (fun x => ‖logDensity x‖^2) =
      (Set.Icc (0 : ℝ) (Real.log 2)).indicator (fun x => Real.exp (2*x)) := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) (Real.log 2)
    · simp [logDensity,hx,two_mul,Real.exp_add,pow_two]
    · simp [logDensity,hx]
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [he, integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h2,
    intervalIntegral.integral_comp_mul_left _ (by norm_num : (2:ℝ) ≠ 0),
    integral_exp]
  rw [two_mul,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

def normalizedMajor (R : ℕ → ℕ → ℝ) (Q : ℕ → ℕ) (X : ℕ) (t : ℝ) : ℂ :=
  (massScale X : ℂ) * arc X (R X) (mellinTest X t) (majorSet X (Q X))

private theorem normalized_energy (R : ℕ → ℕ → ℝ) (Q : ℕ → ℕ) (X : ℕ) (H : ℝ) :
    (∫ t in Set.Icc (-H) H, ‖normalizedMajor R Q X t‖^2) =
      scaledArc X (R X) (majorSet X (Q X)) H := by
  simp only [normalizedMajor, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, integral_const_mul, scaledArc, arcEnergy]

theorem profile_fourier (t : ℝ) :
    dyadicProfile t = 𝓕 logDensity (t / (-(2 * Real.pi))) := by
  let g := fun u : ℝ => Complex.exp (Complex.I * t * Real.log u)
  have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a := 0) (b := Real.log 2) (f := Real.exp) (f' := Real.exp) (g := g)
    Real.continuous_exp.continuousOn (fun x _ => Real.hasDerivAt_exp x)
    (fun x _ => (Real.exp_pos x).le)
  rw [Real.exp_zero, Real.exp_log (by norm_num : (0:ℝ) < 2),
      intervalIntegral.integral_of_le (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
      intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at h
  change (∫ u in Set.Icc (1 : ℝ) 2, g u) = _
  rw [← h, Real.fourier_real_eq_integral_exp_smul, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ Set.Icc (0 : ℝ) (Real.log 2)
  · have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have he : -2 * Real.pi * x * (t / (-(2 * Real.pi))) = x*t := by field_simp
    simp only [Set.indicator_of_mem hx, logDensity, g, Function.comp_apply,
      Real.log_exp, Complex.real_smul, smul_eq_mul, he, Complex.ofReal_mul]
    rw [show Complex.I * (t : ℂ) * x = (x : ℂ) * t * Complex.I by ring, mul_comm]
  · simp [logDensity, hx]

/-- Total energy of the limiting profile, with angular Mellin frequency. -/
theorem profile_energy (S : ℝ) :
    (∫ t, ‖(S : ℂ) * dyadicProfile t‖^2) = 3 * Real.pi * S^2 := by
  have hi : Integrable logDensity := by
    unfold logDensity
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    exact (Complex.continuous_ofReal.comp Real.continuous_exp).integrableOn_Icc
  have h2 : MemLp logDensity 2 := by
    apply (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr
    by_contra h
    have he := density_norm
    rw [integral_undef h] at he
    norm_num at he
  have he := integral_norm_sq_fourier_of_integrable hi h2
  rw [density_norm] at he
  have hsc := Measure.integral_comp_div (fun ξ : ℝ => ‖𝓕 logDensity ξ‖^2) (-(2 * Real.pi))
  rw [he, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi), smul_eq_mul] at hsc
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    integral_const_mul, profile_fourier]
  rw [hsc]
  ring

open scoped ComplexConjugate

/-- The numerator average costs exactly q. The unit restriction may subsequently
be imposed by discarding nonnegative terms. -/
theorem numerator_parseval {q : ℕ} [NeZero q] (u : ZMod q → ℂ) :
    (∑ a, ‖ZMod.dft u a‖^2) = (q : ℝ) * ∑ r, ‖u r‖^2 := by
  have hconj (j : ZMod q) : conj (ZMod.stdAddChar j) = ZMod.stdAddChar (-j) := by
    rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply]
    exact (Complex.inv_eq_conj (Circle.norm_coe (ZMod.toCircle j))).symm
  have hn (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_sum]
  simp_rw [hn]
  have hi (r : ZMod q) :
      (∑ a, ZMod.dft u a * conj (ZMod.stdAddChar (-(r*a)))) = (q : ℂ) * u r := by
    have h := congrFun (ZMod.dft_dft u) (-r)
    rw [ZMod.dft_apply, neg_neg, smul_eq_mul] at h
    simpa only [hconj, neg_neg, mul_neg, smul_eq_mul, mul_comm] using h
  calc
    _ = ∑ a, ∑ r, ZMod.dft u a * conj (ZMod.stdAddChar (-(r*a))) * conj (u r) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_lhs => rhs; rw [ZMod.dft_apply, map_sum]
      simp only [smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hi, mul_assoc, Finset.mul_sum]

open RiemannResearch.RH.Pareto ActualZeroOrdinate Zeta23

/-- The lag enters with a minus sign before summation over reduced centers. -/
theorem signed_centers (q : ℕ) (hq : 0 < q) :
    (∑ a ∈ reducedResidues q, conj (ZeroOrdinate.phase (2 : ℕ) (residueAngle q a))) =
      (ramanujanSum q 2 : ℂ) := by
  rw [← map_sum, ← ramanujanSum_eq_reduced_phases q 2 hq, Complex.conj_ofReal]

def lagCoefficient (q : ℕ) : ℝ :=
  (ArithmeticFunction.moebius q : ℝ)^2 * ramanujanSum q 2 / (q.totient : ℝ)^2

theorem lagCoefficient_prime {p : ℕ} (hp : p.Prime) :
    lagCoefficient p = if p = 2 then 1 else -1 / ((p : ℝ) - 1)^2 := by
  have hn : 1 ∉ ({p} : Finset ℕ) := by
    simp [Ne.symm hp.ne_one]
  rw [lagCoefficient, ramanujanSum, hp.divisors, Finset.sum_insert hn,
    Finset.sum_singleton, Nat.div_one, Nat.div_self hp.pos,
    ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp,
    Nat.cast_sub hp.one_le]
  by_cases he : p = 2
  · subst p
    norm_num
  · have hnd : ¬ p ∣ 2 := fun h => he (le_antisymm
      (Nat.le_of_dvd (by decide) h) hp.two_le)
    simp [he, hnd]

/-- After collecting the numerators with their signs, the denominator sum
requires only pointwise convergence for each fixed denominator. J is extended
by zero past the moving cutoff. -/
theorem signed_profile {d : ℕ → ℂ} {J : ℕ → ℕ → ℂ} {S z : ℂ} {K : ℝ}
    (hd : HasSum d S) (hb : ∀ᶠ X in atTop, ∀ q, ‖J X q‖ ≤ K)
    (hj : ∀ q, Tendsto (fun X => J X q) atTop (𝓝 z)) :
    Tendsto (fun X => ∑' q, d q * J X q) atTop (𝓝 (S * z)) := by
  rw [← (hd.mul_right z).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (hd.summable.norm.mul_right K)
    (fun q => tendsto_const_nhds.mul (hj q)) ?_
  filter_upwards [hb] with X hX q
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hX q) (norm_nonneg _)

/-- Plancherel bound for one residue discrepancy. The last hypothesis is the
triangle inequality after Abel summation, with either orientation absorbed
by reflecting the spatial discrepancy if necessary. -/
theorem integrated_residue {D U : ℝ → ℂ} {B A : ℝ} (hB : 0 ≤ B)
    (h1 : Integrable D) (h2 : MemLp D 2)
    (hU : ∀ v ∈ Set.Icc (-B) B, ‖U v‖ ≤ A + 2 * Real.pi * |v| * ‖𝓕 D v‖) :
    (∫ v in Set.Icc (-B) B, ‖U v‖^2) ≤
      4*B*A^2 + 8*Real.pi^2*B^2 * ∫ x, ‖D x‖^2 := by
  have hf : MemLp (𝓕 D) 2 :=
    (Lp.memLp (𝓕 (h2.toLp D) : Lp ℂ 2 (volume : Measure ℝ))).ae_eq
      (fourier_toLp_ae_eq_of_integrable h1 h2)
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  let C := 8 * Real.pi^2 * B^2
  have hc : IntegrableOn (fun _ => 2*A^2) (Set.Icc (-B) B) :=
    continuous_const.integrableOn_Icc
  have hf' : IntegrableOn (fun v => C * ‖𝓕 D v‖^2) (Set.Icc (-B) B) :=
    (hi.const_mul C).integrableOn
  calc
    _ ≤ ∫ v in Set.Icc (-B) B, 2*A^2 + C * ‖𝓕 D v‖^2 := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hc.add hf') ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      have hle := (hU v hv).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_le.mpr hv)
          (by positivity : 0 ≤ 2 * Real.pi)) (norm_nonneg _)))
      have hs := pow_le_pow_left₀ (norm_nonneg _) hle 2
      change ‖U v‖^2 ≤ 2*A^2 + C * ‖𝓕 D v‖^2
      dsimp [C]
      nlinarith only [hs, sq_nonneg (A - 2 * Real.pi * B * ‖𝓕 D v‖)]
    _ ≤ _ := by
      rw [integral_add hc hf', setIntegral_const, Real.volume_real_Icc,
        max_eq_left (by linarith : 0 ≤ B - -B), smul_eq_mul, integral_const_mul,
        ← integral_norm_sq_fourier_of_integrable h1 h2]
      have hm := integral_mono_measure (Measure.restrict_le_self (μ := volume)
        (s := Set.Icc (-B) B)) (ae_of_all _ fun v => sq_nonneg ‖𝓕 D v‖) hi
      exact add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hm (by unfold C; positivity))

/-- An integrated bound for each residue gives the q² factor for all
numerators together. This applies to each denominator before summation. -/
theorem integrated_numerators {q : ℕ} [NeZero q] {B M : ℝ}
    (u : ℝ → ZMod q → ℂ)
    (hi : ∀ r, IntegrableOn (fun v => ‖u v r‖ ^ 2) (Set.Icc (-B) B))
    (hb : ∀ r, (∫ v in Set.Icc (-B) B, ‖u v r‖ ^ 2) ≤ M) :
    (∫ v in Set.Icc (-B) B, ∑ a, ‖ZMod.dft (u v) a‖^2) ≤ (q : ℝ)^2 * M := by
  simp_rw [numerator_parseval, integral_const_mul]
  rw [integral_finsetSum _ (fun r _ => hi r)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hb r)
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h
  rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

/-- Summing the two contributions from the integrated estimate costs Q³. -/
theorem integrated_budget (Q : ℕ) (E : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ q ∈ Finset.Icc 1 Q, E q ≤ K * ((q : ℝ) * Q + (Q : ℝ) ^ 2)) :
    ∑ q ∈ Finset.Icc 1 Q, E q ≤ 2 * K * (Q : ℝ)^3 := by
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, K * ((Q : ℝ) * Q + (Q : ℝ)^2) := by
      refine Finset.sum_le_sum fun q hq => (h q hq).trans ?_
      have hle : (q : ℝ) ≤ Q := by exact_mod_cast (Finset.mem_Icc.mp hq).2
      gcongr
    _ = _ := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      ring

/-- Pointwise convergence suffices. Truncating the approximants by the limiting
density avoids any global uniform integrability requirement on the major arcs. -/
theorem fixedCapture_of_profile {R : ℕ → ℕ → ℝ} {Q : ℕ → ℕ} {S : ℝ}
    (h : ∀ t, Tendsto (fun X => normalizedMajor R Q X t) atTop
      (𝓝 ((S : ℂ) * dyadicProfile t))) :
    FixedCapture R Q (3 * Real.pi * S^2) := by
  let g := fun t => ‖(S : ℂ) * dyadicProfile t‖^2
  have he : (∫ t, g t) = 3 * Real.pi * S^2 := profile_energy S
  intro b hb
  by_cases hS : S = 0
  · rw [hS, zero_pow (by decide : 2 ≠ 0), mul_zero] at hb
    exact ⟨1, 0, one_pos, hb, Eventually.of_forall fun _ => scaledArc_nonneg _ _ _ _⟩
  have hg : Integrable g := by
    by_contra hng
    have : (∫ t, g t) ≠ 0 := by rw [he]; positivity
    exact this (integral_undef hng)
  have hn (t : ℝ) : 0 ≤ g t := sq_nonneg _
  have ht : Tendsto (fun H : ℝ => ∫ t in Set.Icc (-H) H, g t) atTop
      (𝓝 (3 * Real.pi * S^2)) := by
    rw [← he]
    have hu : (⋃ H : ℝ, Set.Icc (-H) H) = Set.univ := by
      ext x
      exact iff_of_true (Set.mem_iUnion.mpr ⟨|x|, abs_le.mp le_rfl⟩) (Set.mem_univ _)
    have hs := tendsto_setIntegral_of_monotone (s := fun H : ℝ => Set.Icc (-H) H)
      (fun _ => measurableSet_Icc) (fun _ _ hle => Set.Icc_subset_Icc (neg_le_neg hle) hle)
      hg.integrableOn
    rw [hu, setIntegral_univ] at hs
    exact hs
  obtain ⟨H, hH, hbH⟩ := ((eventually_gt_atTop 0).and (ht.eventually (Ioi_mem_nhds hb))).exists
  obtain ⟨m, hbm, hm⟩ := exists_between (show b < ∫ t in Set.Icc (-H) H, g t from hbH)
  refine ⟨H, m, hH, hbm, ?_⟩
  let f := fun X t => ‖normalizedMajor R Q X t‖^2
  have hf (X : ℕ) : Continuous (f X) :=
    (continuous_const.mul (arc_continuous X (R X) (majorSet X (Q X)))).norm.pow 2
  have hi : IntegrableOn g (Set.Icc (-H) H) := hg.integrableOn
  have hc : Tendsto (fun X => ∫ t in Set.Icc (-H) H, min (f X t) (g t)) atTop
      (𝓝 (∫ t in Set.Icc (-H) H, g t)) := by
    apply tendsto_integral_filter_of_dominated_convergence g
    · exact Eventually.of_forall fun X =>
        ((hf X).aestronglyMeasurable.inf hi.aestronglyMeasurable)
    · refine Eventually.of_forall fun X => ae_of_all _ fun t => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (hn t))]
      exact min_le_right _ _
    · exact hi
    · refine ae_of_all _ fun t => ?_
      simpa only [g, f, min_self] using (((h t).norm.pow 2).min
        (tendsto_const_nhds (x := g t) (f := (atTop : Filter ℕ))))
  filter_upwards [hc.eventually (Ioi_mem_nhds hm)] with X hX
  rw [← normalized_energy]
  have hfi : IntegrableOn (f X) (Set.Icc (-H) H) := (hf X).integrableOn_Icc
  exact le_trans (le_of_lt hX) (integral_mono (hfi.inf hi) hfi fun _ => min_le_left _ _)

def quarterCut (X : ℕ) : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊

/-- Quantitative version at the fourth-root cutoff. The rate allows both
terms from the Cauchy–Schwarz estimate in the paper. -/
theorem quarter_profile {R : ℕ → ℕ → ℝ} {S t K C : ℝ} {J : ℕ → ℕ → ℂ}
    (hd : HasSum (fun q => (lagCoefficient q : ℂ)) (S : ℂ))
    (hb : ∀ᶠ X in atTop, ∀ q, ‖J X q‖ ≤ K)
    (hj : ∀ q, Tendsto (fun X => J X q) atTop (𝓝 (dyadicProfile t)))
    (he : ∀ᶠ X in atTop, ‖normalizedMajor R quarterCut X t -
      ∑' q, (lagCoefficient q : ℂ) * J X q‖ ≤
        C * (Real.log X ^ 4 / (X : ℝ) ^ (1 / 8 : ℝ))) :
    Tendsto (fun X => normalizedMajor R quarterCut X t) atTop
      (𝓝 ((S : ℂ) * dyadicProfile t)) := by
  have h0 : Tendsto (fun X : ℕ => C * (Real.log X ^ 4 / (X : ℝ) ^ (1 / 8 : ℝ)))
      atTop (𝓝 0) := by
    have ht := (isLittleO_log_rpow_rpow_atTop ((4:ℕ) : ℝ)
      (by norm_num : (0:ℝ) < 1 / 8)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, Real.rpow_natCast, mul_zero] using ht.const_mul C
  have hr : Tendsto (fun X => normalizedMajor R quarterCut X t -
      ∑' q, (lagCoefficient q : ℂ) * J X q) atTop (𝓝 0) :=
    squeeze_zero_norm' he h0
  simpa only [sub_add_cancel, zero_add] using hr.add (signed_profile hd hb hj)

/-- Signed model plus a vanishing normalized remainder. No sign or lower
bound on the complementary arc is required. -/
theorem capture_of_signed_model {R : ℕ → ℕ → ℝ} {Q : ℕ → ℕ} {S : ℝ}
    {J : ℝ → ℕ → ℕ → ℂ} (hd : HasSum (fun q => (lagCoefficient q : ℂ)) (S : ℂ))
    (hb : ∀ t, ∃ K : ℝ, ∀ᶠ X in atTop, ∀ q, ‖J t X q‖ ≤ K)
    (hj : ∀ t q, Tendsto (fun X => J t X q) atTop (𝓝 (dyadicProfile t)))
    (herr : ∀ t, Tendsto (fun X => normalizedMajor R Q X t - ∑' q, (lagCoefficient q : ℂ) * J t X q)
      atTop (𝓝 0)) :
    FixedCapture R Q (3 * Real.pi * S^2) := by
  apply fixedCapture_of_profile
  intro t
  obtain ⟨K, hK⟩ := hb t
  simpa only [sub_add_cancel, zero_add] using
    (herr t).add (signed_profile hd hK (hj t))

run_cmd do
  for decl in [``profile_fourier, ``profile_energy, ``numerator_parseval,
      ``signed_centers, ``lagCoefficient_prime, ``signed_profile,
      ``integrated_residue, ``integrated_numerators, ``integrated_budget,
      ``fixedCapture_of_profile, ``quarter_profile, ``capture_of_signed_model] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.JacobiGap
end
