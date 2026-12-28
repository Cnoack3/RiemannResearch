import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Dedekind zeta over the prime ideals

The proof of convergence and the sieve are adapted from OpenAI, Apache-2.0,
https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P1/Dedekind.lean.
A copy of the Apache License 2.0 is included in KSZ-APACHE-LICENSE.md
in this directory. This adaptation replaces the original place indexing.
We work directly over Mathlib's height-one spectrum, with no auxiliary places
or Artin representation. The finite products sieve the absolutely convergent
ideal series. In the limit only the unit ideal survives.
-/

noncomputable section

open NumberField Ideal Filter Topology Complex IsDedekindDomain
namespace RiemannResearch.Analysis.AllConductorPrimorial

variable (K : Type*) [Field K] [NumberField K]

private theorem dedekind_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}) s := by
  have h := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
  obtain ⟨x, hx, hxs⟩ := (h.and ((gt_mem_nhds hs).filter_mono nhdsWithin_le_nhds)).exists
  apply LSeriesSummable.of_re_le_re (s := (x : ℂ)) (by exact hxs.le)
  by_contra h'
  have hz : dedekindZeta K x = 0 := tsum_eq_zero_of_not_summable h'
  exact hx (by rw [hz, mul_zero])

private theorem dedekind_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 K) => (I.absNorm : ℂ)^(-s)) (dedekindZeta K s) := by
  let F (n : ℕ) := {I : Ideal (𝓞 K) // I.absNorm = n}
  let myFt (n) : Fintype (F n) := (_root_.Ideal.finite_setOfPred_absNorm_eq n).fintype
  let u (n : ℕ) := (n : ℂ)^(-s)
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h : HasSum (fun n => (Fintype.card (F n) : ℂ) * u n) (dedekindZeta K s) := by
    apply (dedekind_summable K hs).hasSum.congr_fun
    intro n
    rw [LSeries.term_def]
    split
    · subst n; simp [u, hs0]
    · simp [u, cpow_neg, div_eq_mul_inv, F, Nat.card_eq_fintype_card]
  apply (Equiv.sigmaFiberEquiv (absNorm (S := 𝓞 K))).hasSum_iff.mp
  suffices hh : HasSum (fun p : Σ n, F n => u p.1) (dedekindZeta K s) from
    hh.congr_fun (fun ⟨_, I, rfl⟩ => rfl)
  apply h.sigma_of_hasSum
  · intro n
    simpa using hasSum_fintype (fun _ : F n => u n)
  · apply Summable.of_norm
    rw [summable_sigma_of_nonneg (by intro; positivity)]
    exact ⟨fun _ => (hasSum_fintype _).summable,
      h.summable.norm.congr fun n => by simp [tsum_fintype]⟩

variable {K}

open scoped Classical in
private def idealSift (f : Ideal (𝓞 K) → ℂ) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Ideal (𝓞 K)) :=
  if ∀ v ∈ s, ¬ I ≤ v.asIdeal then f I else 0

variable {f : Ideal (𝓞 K) → ℂ}

private lemma idealSift_mul (hmul : ∀ I J, f (I * J) = f I * f J)
    {s} {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ s) (I : Ideal (𝓞 K)) :
    idealSift f s (v.asIdeal * I) = f v.asIdeal * idealSift f s I := by
  have h (w) (hw : w ∈ s) : v.asIdeal * I ≤ w.asIdeal ↔ I ≤ w.asIdeal := by
    have hne : ¬ v.asIdeal ≤ w.asIdeal := by
      intro hle
      have he := v.isMaximal.eq_of_le w.isPrime.ne_top hle
      have : v = w := HeightOneSpectrum.ext he
      subst w; contradiction
    rw [w.isPrime.mul_le, or_iff_right hne]
  unfold idealSift
  have he : (∀ w ∈ s, ¬ v.asIdeal * I ≤ w.asIdeal) ↔ (∀ w ∈ s, ¬ I ≤ w.asIdeal) :=
    ⟨fun g w hw => mt (h w hw).mpr (g w hw), fun g w hw => mt (h w hw).mp (g w hw)⟩
  by_cases h : ∀ w ∈ s, ¬ I ≤ w.asIdeal
  · rw [if_pos (he.mpr h), if_pos h, hmul]
  · rw [if_neg (mt he.mp h), if_neg h, mul_zero]

private lemma idealSift_sum (hmul : ∀ I J, f (I * J) = f I * f J)
    {c} (hf : HasSum f c) (s) :
    HasSum (idealSift f s) ((∏ v ∈ s, (1 - f v.asIdeal)) * c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, one_mul]
    exact hf.congr_fun fun _ => by simp [idealSift]
  | insert v s hv ih =>
    have hinj := mul_right_injective₀ (show v.asIdeal ≠ 0 from v.ne_bot)
    rw [Finset.prod_insert hv, mul_assoc, sub_mul, one_mul]
    refine (ih.sub (f := idealSift f s) (g := fun I => if I ≤ v.asIdeal then idealSift f s I else 0)
      ?_).congr_fun ?_
    · apply (hinj.hasSum_iff ?_).mp
      · exact (ih.mul_left (f v.asIdeal)).congr_fun fun I => by
          have hle : v.asIdeal * I ≤ v.asIdeal := dvd_iff_le.mp ⟨I,rfl⟩
          simp [hle, idealSift_mul hmul hv]
      · intro I hI
        refine if_neg fun h => hI ?_
        obtain ⟨J,rfl⟩ := dvd_iff_le.mpr h
        exact ⟨J,rfl⟩
    · intro I
      by_cases h : I ≤ v.asIdeal <;> simp [idealSift, h]

omit [NumberField K] in
private lemma idealSift_limit (h0 : f 0 = 0) (hf : Summable f) :
    Tendsto (fun s : Finset (HeightOneSpectrum (𝓞 K)) => ∑' I, idealSift f s I)
      atTop (𝓝 (f 1)) := by
  classical
  have he : f 1 = ∑' I : Ideal (𝓞 K), if I = 1 then f 1 else 0 := by simp
  rw [he]
  refine tendsto_tsum_of_dominated_convergence hf.norm ?_ ?_
  · intro I
    by_cases h1 : I = 1
    · subst I
      have h (v : HeightOneSpectrum (𝓞 K)) : v.asIdeal ≠ ⊤ := v.isPrime.ne_top
      simp [idealSift,h]
    rw [if_neg h1]
    by_cases h : I = 0
    · subst I
      simp [idealSift, show f ⊥ = 0 by simpa using h0]
    obtain ⟨M,hM,hle⟩ := exists_le_maximal I (by simpa using h1)
    have hm : M ≠ ⊥ := by rintro rfl; exact h (by simpa using bot_unique hle)
    let v : HeightOneSpectrum (𝓞 K) := ⟨M, hM.isPrime, hm⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({v} : Finset (HeightOneSpectrum (𝓞 K)))] with s hs
    exact Eq.symm (if_neg fun hw => hw v (hs (by simp)) hle)
  · exact Eventually.of_forall fun s I => by unfold idealSift; split <;> simp

/-- Sieve argument for the Euler product. -/
private theorem hasProd_ideal (hmul : ∀ I J, f (I * J) = f I * f J)
    (h0 : f 0 = 0) (h1 : f 1 = 1) {c} (hf : HasSum f c) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) => (1 - f v.asIdeal)⁻¹) c := by
  have hlim := idealSift_limit (K := K) h0 hf.summable
  simp_rw [fun s => (idealSift_sum hmul hf s).tsum_eq, h1] at hlim
  have hc : c ≠ 0 := by
    rintro rfl
    have hl := tendsto_nhds_unique hlim (show Tendsto _ _ (𝓝 0) by simp)
    exact one_ne_zero hl
  have he := (hlim.inv₀ one_ne_zero).mul_const c
  simp_rw [mul_inv, mul_assoc, inv_mul_cancel₀ hc, mul_one, inv_one, one_mul,
    ← Finset.prod_inv_distrib] at he
  exact he

/-- The inverse local factors differ from one by an absolutely summable family. -/
theorem dedekindZeta_summable_ideal (K : Type*) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) :
    Summable (fun v : HeightOneSpectrum (𝓞 K) =>
      ‖(1 - (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹ - 1‖) := by
  let a (v : HeightOneSpectrum (𝓞 K)) := (v.asIdeal.absNorm : ℂ) ^ (-s)
  have ha : Summable a :=
    (dedekind_hasSum K hs).summable.comp_injective HeightOneSpectrum.asIdeal_injective
  have h : Tendsto (fun v => 1 - a v) cofinite (𝓝 1) := by
    simpa using ha.tendsto_cofinite_zero.const_sub 1
  have h' : Tendsto (fun v => ‖(1 - a v)⁻¹‖) cofinite (𝓝 1) := by
    simpa using (h.inv₀ one_ne_zero).norm
  apply Summable.norm
  apply Summable.of_norm_bounded_eventually (ha.norm.mul_left 2)
  filter_upwards [h.eventually_ne one_ne_zero,
    h'.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with v hv hv'
  change ‖(1 - a v)⁻¹ - 1‖ ≤ 2 * ‖a v‖
  have he : (1 - a v)⁻¹ - 1 = (1 - a v)⁻¹ * a v := by
    have hx := inv_mul_cancel₀ hv
    rw [mul_sub, mul_one] at hx
    rw [sub_eq_iff_eq_add, add_comm]
    exact sub_eq_iff_eq_add.mp hx
  rw [he, norm_mul]
  exact mul_le_mul_of_nonneg_right hv'.le (norm_nonneg _)

/-- Euler product over all nonzero prime ideals, in the half-plane of absolute convergence. -/
theorem dedekindZeta_hasProd_ideal (K : Type*) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) => (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹)
      (NumberField.dedekindZeta K s) := by
  refine hasProd_ideal (K := K) (f := fun I => (I.absNorm : ℂ) ^ (-s)) ?_ ?_ ?_
    (dedekind_hasSum K hs)
  · intro I J
    rw [map_mul, Nat.cast_mul, natCast_mul_natCast_cpow]
  · have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    simp [hs0]
  · simp

end RiemannResearch.Analysis.AllConductorPrimorial
