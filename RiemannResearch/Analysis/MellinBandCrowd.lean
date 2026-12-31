import RiemannResearch.Analysis.MellinBandTransfer
import RiemannResearch.Analysis.MellinBandTrace
import RiemannResearch.Analysis.MellinSampleRodgersPrimes
import RiemannResearch.Analysis.MellinSampleDyadic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import RiemannResearch.Analysis.MellinBandDefs
import RiemannResearch.Analysis.MellinSampleRodgers
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.XiPoissonJoint
import RiemannResearch.Analysis.PrimeDirichletHighMoment

/-! # The uniform Rodgers bound, including the low height range

The high-moment order is chosen before the height. Below the threshold
for applying the mean-value bound, the fixed-width Cauchy estimate puts
the entire crowd below the selected cutoff.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open LiCriterion (NontrivialZero)
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight

open PoissonWindow XiOverlap MontgomeryPositiveGap

private theorem uniform_small (rh : RiemannHypothesis) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n : ℕ, 2 ≤ n → ∀ T : ℝ, 2 ≤ T →
    Real.log T ≤ 4*n + 4*Real.log 52 → ∀ t ∈ Icc T (2*T), rodgersLoad T t ≤ D*n := by
  let a := Real.log 2 / (2 * Real.pi)
  have hp : 0 < a := div_pos (Real.log_pos (by norm_num)) (by positivity)
  let B := 1 + 1/a^2
  have hb : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  let D := 5 + 4*Real.log 52 + budget
  have hd : 1 ≤ D := by
    unfold D
    linarith [budget_ge,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 52)]
  refine ⟨B*D,one_le_mul_of_one_le_of_one_le hb hd,?_⟩
  intro n hn T ht hs t h
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hT : 1 < T := by linarith
  have hl : a ≤ unfoldingScale T := div_le_div_of_nonneg_right
    (Real.log_le_log (by norm_num) ht) (by positivity)
  have hL : 1 ≤ B * (unfoldingScale T)^2 := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hl 2) (by linarith : 0 ≤ B)
    apply le_trans _ hh
    unfold B
    field_simp
    <;> nlinarith
  have h1 := summable_poisson_band rh (hp.trans_le hl) t
  have h2 := (unit_load rh t).summable.mul_left B
  have hu : rodgersLoad T t ≤ B * (Real.log t / 2 + budget) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (unit_upper rh (hT.le.trans h.1)) (by linarith : 0 ≤ B))
    rw [← tsum_mul_left]
    apply h1.tsum_le_tsum _ h2
    intro ρ
    rw [mul_left_comm B, ← mul_div_assoc B, mul_one]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (zeroMult ρ.val))
    change 1/(1+(unfoldingScale T*(ρ.val.im-t))^2) ≤ _
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg (ρ.val.im-t))]
  refine hu.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have hlog := Real.log_le_log (show 0 < t by linarith [h.1]) h.2
  rw [Real.log_mul (by norm_num) (by linarith : T ≠ 0)] at hlog
  have hb' := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ n by linarith)
    (show 0 ≤ 4*Real.log 52 + budget by
      linarith [budget_ge,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 52)])
  unfold D
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2), budget_ge,
    Real.log_nonneg (by norm_num : (1:ℝ) ≤ 52)]

private theorem closed_eq {T : ℝ} (ht : 0 < T) (K : ℝ) :
    volume.real {t | t ∈ Icc T (2*T) ∧ K ≤ rodgersLoad T t} / T =
      (heightMeasure T).real {t | K ≤ rodgersLoad T t} := by
  rw [measureReal_def, measureReal_def, heightMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_congr_set (show Ioo T (2*T) =ᵐ[volume] Icc T (2*T) from Ioo_ae_eq_Icc),
    Measure.restrict_apply' measurableSet_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le), inter_comm, div_eq_inv_mul]
  rfl

theorem uniform_of_majorant (rh : RiemannHypothesis) (hm : UniformMajorant) :
    UniformCrowd := by
  obtain ⟨C,hC,hm⟩ := hm
  obtain ⟨D,hD,hd⟩ := uniform_small rh
  let H := C+D
  let B := 16*H
  let b := 1/(16*H)
  have hp : 1 ≤ H := by unfold H; linarith
  have hh : 0 < H := by linarith
  have hb : 0 < b := by unfold b; positivity
  refine ⟨2 + Real.exp (b*(B * Real.log B)), b, by positivity, hb, ?_⟩
  intro K T hK hT
  have ht : 0 < T := by linarith
  have hk : 0 < K := by linarith
  letI := heightMeasure_probability ht
  rw [closed_eq ht]
  rcases le_total K B with hKB|hKB
  · have hu : K * Real.log K ≤ B * Real.log B :=
      mul_le_mul hKB (Real.log_le_log hk hKB) (Real.log_nonneg (by linarith)) (by linarith)
    have he : (heightMeasure T).real {t | K ≤ rodgersLoad T t} ≤ 1 := by
      simpa [measureReal_def] using (measureReal_mono (μ := heightMeasure T)
        (subset_univ {t | K ≤ rodgersLoad T t}))
    refine he.trans ?_
    rw [add_mul]
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith [mul_le_mul_of_nonneg_left hu hb.le]
  · change 16*H ≤ K at hKB
    let n := ⌊K/(4*H)⌋₊
    have hn : 2 ≤ n := Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (by push_cast; linarith))
    have hhi : H * n ≤ K/4 := by
      have hh : (n:ℝ) ≤ K/(4*H) := Nat.floor_le (by positivity)
      linarith [(le_div_iff₀ (by positivity)).mp hh]
    have hlo : K/(8*H) ≤ n := by
      have hh : K/(4*H) < n + (1:ℝ) := Nat.lt_floor_add_one _
      rw [div_le_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ (by positivity)).mp hh]
    have hl : Real.log (4/K) ≤ -(Real.log K/2) := by
      have hl := Real.log_le_log (by norm_num : (0:ℝ) < 4^2) (show (4:ℝ)^2 ≤ K by linarith)
      rw [Real.log_pow, Nat.cast_ofNat] at hl
      rw [Real.log_div (by norm_num) hk.ne']
      linarith
    have he : (4/K)^n ≤ Real.exp (-b * (K * Real.log K)) := by
      rw [← Real.exp_log (show 0 < 4/K by positivity), ← Real.exp_nat_mul, Real.exp_le_exp]
      apply (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)).trans
      have hlog := Real.log_nonneg (show 1 ≤ K by linarith)
      apply (mul_le_mul_of_nonpos_right hlo (by linarith : -(Real.log K / 2) ≤ 0)).trans_eq
      unfold b
      field_simp
      <;> ring

    rcases le_total (4*n + 4*Real.log 52) (Real.log T) with hlong|hshort
    · obtain ⟨N,X,p,a,hp',hi,hx,hlen,hM,hdom⟩ := hm n hn T hT hlong
      have hcn : C * n ≤ K/2/2 := by
        have hv : C ≤ H := by unfold H; linarith
        linarith [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) n)]
      apply (measureReal_mono (μ := heightMeasure T)
        (show {t | K ≤ rodgersLoad T t} ⊆ {t | K/2 < rodgersLoad T t} from
          fun t h => lt_of_lt_of_le (show K/2 < K by linarith) h)).trans
      have hh' := prime_majorant_tail ht hp' hi hx hlen hM hdom (by positivity) hcn
      rw [show 2/(K/2) = 4/K by ring] at hh'
      exact hh'.trans (mul_le_mul (le_add_of_nonneg_right (Real.exp_pos _).le) he
        (by positivity) (by positivity))
    · rw [← closed_eq ht]
      have hv : D ≤ H := by unfold H; linarith
      have he' : {t | t ∈ Icc T (2*T) ∧ K ≤ rodgersLoad T t} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro t h
        exact (not_lt.mpr h.2) ((hd n hn T hT hshort t h.1).trans_lt (by
          linarith [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) n)]))
      rw [he', measureReal_empty, zero_div]
      positivity

end RiemannResearch.Analysis.UnitProbe.MellinSampling
