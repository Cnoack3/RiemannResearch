import RiemannResearch.RH.ParetoResidueClassMellin
import RiemannResearch.RH.ParetoBoundedMellinLinearity
import RiemannResearch.RH.ParetoAtomMellinSignature
import RiemannResearch.RH.ParetoShiftedZetaCompactWindow
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.Ring

/-! # Zeta multiplicity in every physical full-divisor trial

The finite trial has a holomorphic quotient by zeta near each point of the
open positive half-plane away from the pole. This includes the critical
line, where the full Hilbert-space Mellin evaluation need not be bounded.
The application is the extra polynomial moment constraint at a multiple
critical anchor of the running-LCM Palm problem.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.RH.Pareto.ResidueMellin
open RiemannResearch.RH.ParetoAtomMellinSignature

private theorem trial_bounded_for_jets {N : ℕ} {f : ThresholdHilbert}
    (hf : f ∈ trialSpace (N + 1)) :
    ∃ C : ℝ, ∀ n, |hilbertSequence f n| ≤ C := by
  refine ⟨∑ r : Fin (N + 1), |hilbertSequence f r.val|, ?_⟩
  intro n
  rw [← trial_sequence_mod hf n]
  let r : Fin (N + 1) := ⟨n % (N + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  exact Finset.single_le_sum (f := fun i : Fin (N + 1) => |hilbertSequence f i.val|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ r)

theorem trial_mellin_zeta_germ {N : ℕ} {f : ThresholdHilbert}
    (hf : f ∈ trialSpace (N + 1)) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ paretoMellin f =ᶠ[𝓝 s] riemannZeta * g := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hh : ∀ᶠ z : ℂ in 𝓝 s, 0 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨d,rfl⟩ := hy
    have hd := Nat.pos_of_mem_divisors d.property
    have hd0 : (d.val : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    refine ⟨fun z => (1 / (d.val : ℂ) - (d.val : ℂ) ^ (-z)) / z, ?_, ?_⟩
    · apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
      filter_upwards [eventually_ne_nhds hs0] with z hz
      simp_rw [Complex.cpow_def_of_ne_zero hd0]
      fun_prop (disch := assumption)
    · filter_upwards [hh, eventually_ne_nhds hs1] with z hz hz1
      rw [Pi.mul_apply, paretoMellin_normalizedResidue_zeta d.val hd z hz hz1]
      ring
  | zero =>
    refine ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun z => ?_⟩
    simpa only [zero_smul, Pi.mul_apply, mul_zero] using
      paretoMellin_smul 0 (0 : ThresholdHilbert) z
  | add u v hu hv ihu ihv =>
    obtain ⟨g,hg,hgu⟩ := ihu
    obtain ⟨k,hk,hkv⟩ := ihv
    obtain ⟨_, hbu⟩ := trial_bounded_for_jets hu
    obtain ⟨_, hbv⟩ := trial_bounded_for_jets hv
    refine ⟨g + k, hg.add hk, ?_⟩
    filter_upwards [hh, hgu, hkv] with z hz h1 h2
    rw [paretoMellin_add_of_bounded u v hbu hbv z hz, h1, h2]
    simp only [Pi.mul_apply, Pi.add_apply, mul_add]
  | smul a u _ ihu =>
    obtain ⟨g,hg,hgu⟩ := ihu
    refine ⟨fun z => (a : ℂ) * g z, analyticAt_const.mul hg, ?_⟩
    filter_upwards [hgu] with z hz
    rw [paretoMellin_smul, Complex.real_smul, hz]
    simp only [Pi.mul_apply]
    ring

theorem trial_mellin_zero_jets {N : ℕ} {f : ThresholdHilbert}
    (hf : f ∈ trialSpace (N + 1)) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    {m : ℕ} (hm : m ≤ analyticOrderAt riemannZeta s) :
    ∀ j : ℕ, j < m → iteratedDeriv j (paretoMellin f) s = 0 := by
  obtain ⟨g,hg,he⟩ := trial_mellin_zeta_germ hf hs hs1
  have hz := Zeta23.riemannZeta_analyticOnNhd_compl_one s hs1
  have ha : AnalyticAt ℂ (paretoMellin f) s := (hz.mul hg).congr he.symm
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp
  rw [analyticOrderAt_congr he, analyticOrderAt_mul hz hg]
  exact hm.trans le_self_add

end RiemannResearch.RH.Pareto.ResidueMellin
