import RiemannResearch.RH.ParetoGramParity
import RiemannResearch.RH.ParetoPrimeFeatureFiniteOrderRate
import RiemannResearch.RH.CriticalLineZeros
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-! # Multiplicity from the local energy of the modulo-two generator

Source: the user's question about cubic and quintic Palm windows.
We use one actual modulo atom at fixed scale. The leading factor depends
on the anchor and there is no assumption on a limiting point process.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.RH.Pareto.ModuloSimplicity
open MellinFrequency (criticalPoint criticalPoint_ne_zero criticalPoint_ne_one)

/-- Modulus before division by the physical norm of the atom. -/
def amp (t : ℝ) := ‖paretoMellin (actualPrimeGenerator 2) (criticalPoint t)‖

theorem amp_eq (t : ℝ) :
    amp t = ‖twoSymbol t‖ * ‖actualMellinZetaQuotient (criticalPoint t)‖ := by
  have he : paretoMellin (actualPrimeGenerator 2) (criticalPoint t) =
      twoSymbol t * actualMellinZetaQuotient (criticalPoint t) := by
    apply mul_left_cancel₀ (criticalPoint_ne_zero t)
    rw [actualPrimeGenerator_mellin_zeta 2 (by decide) _ (by simp) (criticalPoint_ne_one t)]
    push_cast
    unfold twoSymbol actualMellinZetaQuotient
    field_simp [criticalPoint_ne_zero t]
  rw [amp, he, norm_mul]

def order (c : ℝ) : ℕ := (analyticOrderAt riemannZeta (criticalPoint c)).toNat

theorem order_cast (c : ℝ) :
    (order c : ℕ∞) = analyticOrderAt riemannZeta (criticalPoint c) :=
  ENat.natCast_toNat (Zeta23.analyticOrderAt_riemannZeta_ne_top (criticalPoint_ne_one c))

theorem amp_factor (c : ℝ) :
    ∃ V : ℝ → ℝ, ContinuousAt V c ∧ 0 < V c ∧
      ∀ᶠ t in 𝓝 c, amp t = |t-c| ^ order c * V t := by
  obtain ⟨g,hg,hgn,_,he⟩ := actualMellinZetaQuotient_factor c (order c)
    (by rw [actualMellinZetaQuotient_analyticOrderAt, order_cast])
  have hc : Continuous criticalPoint := by unfold criticalPoint; fun_prop
  have hd : Continuous twoSymbol := by
    unfold twoSymbol
    fun_prop (disch := first | norm_num | exact Or.inl (by norm_num))
  refine ⟨fun t => ‖twoSymbol t‖ * ‖g (criticalPoint t)‖,
    hd.continuousAt.norm.mul (hg.continuousAt.comp hc.continuousAt).norm,
    mul_pos (norm_pos_iff.mpr (twoSymbol_ne _)) (norm_pos_iff.mpr hgn), ?_⟩
  filter_upwards [(hc.tendsto c).eventually he] with t ht
  have hh : criticalPoint t - criticalPoint c = (↑(t-c) : ℂ) * Complex.I := by
    unfold criticalPoint
    push_cast
    ring
  rw [amp_eq, ht, hh, norm_mul, norm_pow, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  ring

/-- Two-sided exact order on a real neighborhood. -/
theorem amp_bounds (c : ℝ) :
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∀ᶠ t in 𝓝 c,
      a * |t-c| ^ order c ≤ amp t ∧ amp t ≤ b * |t-c| ^ order c := by
  obtain ⟨V,hv,hp,he⟩ := amp_factor c
  refine ⟨V c / 2, half_pos hp, V c + 1, by linarith, ?_⟩
  filter_upwards [he, hv.eventually (lt_mem_nhds (show V c / 2 < V c by linarith)),
    hv.eventually (gt_mem_nhds (show V c < V c + 1 by linarith))] with t ht hlo hhi
  rw [ht, mul_comm (|t-c| ^ order c)]
  exact ⟨mul_le_mul_of_nonneg_right hlo.le (by positivity),
    mul_le_mul_of_nonneg_right hhi.le (by positivity)⟩

/-- At any point of order at most one, two samples a distance r² apart
cannot both have amplitude of order r³. -/
theorem local_pair {c : ℝ} (hc : order c ≤ 1) (K : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (c,0), K * |p.2| ^ 3 ≤ amp p.1 + amp (p.1 + p.2^2) := by
  obtain ⟨a,ha,b,_,hb⟩ := amp_bounds c
  have he : ∀ᶠ t in 𝓝 c, a * |t-c| ≤ amp t := by
    filter_upwards [hb, Metric.ball_mem_nhds c (show (0:ℝ) < 1 by norm_num)] with t ht hn
    rw [Metric.mem_ball, Real.dist_eq] at hn
    apply le_trans _ ht.1
    exact mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_of_le_one (abs_nonneg (t-c)) hn.le hc) ha.le
  have ht : Tendsto (fun p : ℝ × ℝ => p.1 + p.2^2) (𝓝 (c,0)) (𝓝 c) := by
    have hh : Continuous (fun p : ℝ × ℝ => p.1 + p.2 ^ 2) := by fun_prop
    simpa using hh.tendsto (c,(0:ℝ))
  have hk : Tendsto (fun p : ℝ × ℝ => K * |p.2|) (𝓝 (c,0)) (𝓝 0) := by
    have hh : Continuous (fun p : ℝ × ℝ => K * |p.2|) := by fun_prop
    simpa using hh.tendsto (c,(0:ℝ))
  filter_upwards [(continuous_fst.tendsto (c,(0:ℝ))).eventually he, ht.eventually he,
    hk.eventually (gt_mem_nhds ha)] with p h₁ h₂ h₃
  have hd := abs_sub_le (p.1 + p.2^2) c p.1
  rw [add_sub_cancel_left, abs_of_nonneg (sq_nonneg _), abs_sub_comm c p.1] at hd
  calc
    _ = (K * |p.2|) * p.2^2 := by rw [pow_succ, sq_abs]; ring
    _ ≤ a * p.2^2 := mul_le_mul_of_nonneg_right h₃.le (sq_nonneg _)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hd ha.le]


theorem continuous_amp : Continuous amp := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [funext amp_eq]
  have hc : Continuous criticalPoint := by unfold criticalPoint; fun_prop
  have hd : Continuous twoSymbol := by
    unfold twoSymbol
    fun_prop (disch := first | norm_num | exact Or.inl (by norm_num))
  exact hd.continuousAt.norm.mul
    ((actualMellinZetaQuotient_analyticAt t).continuousAt.comp hc.continuousAt).norm

/-- One-sided unnormalized energy in angular coordinates. -/
def energy (c h : ℝ) := ∫ x in Ioc (0:ℝ) h, amp (c+x)^2

theorem energy_bounds (c : ℝ) :
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ),
      a * h ^ (2 * order c + 1) ≤ energy c h ∧
      energy c h ≤ b * h ^ (2 * order c + 1) := by
  obtain ⟨a,ha,b,hb,he⟩ := amp_bounds c
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp he
  let p := 2 * order c
  refine ⟨a^2 / ((p:ℝ)+1), by positivity, b^2 / ((p:ℝ)+1), by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hδ)] with h hh hδh
  change 0 < h at hh
  have hs (k : ℝ) : (∫ x in Ioc (0:ℝ) h, k^2 * x^p) =
      k^2 / ((p:ℝ)+1) * h^(p+1) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hh.le, integral_pow,
      zero_pow (Nat.succ_ne_zero p), sub_zero]
    ring
  have hg (x : ℝ) (hx : x ∈ Ioc (0:ℝ) h) :
      a^2*x^p ≤ amp (c+x)^2 ∧ amp (c+x)^2 ≤ b^2*x^p := by
    have hₓ := hx.1
    have hm : c+x ∈ Metric.ball c δ := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hₓ]
      exact hx.2.trans_lt hδh
    obtain ⟨hl,hu⟩ := hball hm
    rw [add_sub_cancel_left, abs_of_pos hₓ] at hl hu
    have hl' := pow_le_pow_left₀ (by positivity) hl 2
    have hu' := pow_le_pow_left₀ (show 0 ≤ amp (c+x) from norm_nonneg _) hu 2
    rw [mul_pow, ← pow_mul, Nat.mul_comm (order c) 2] at hl' hu'
    exact ⟨hl',hu'⟩
  have hf : IntegrableOn (fun x => amp (c+x)^2) (Ioc (0:ℝ) h) :=
    by
      have hu : Continuous (fun x => amp (c+x)^2) :=
        (continuous_amp.comp (continuous_const.add continuous_id)).pow 2
      exact hu.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hk (k : ℝ) : IntegrableOn (fun x => k^2 * x^p) (Ioc (0:ℝ) h) :=
    (show Continuous (fun x : ℝ => k^2 * x^p) by fun_prop).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  change a^2 / ((p:ℝ)+1) * h^(p+1) ≤ _ ∧ _ ≤ b^2 / ((p:ℝ)+1) * h^(p+1)
  rw [← hs, ← hs]
  exact ⟨setIntegral_mono_on (hk a) hf measurableSet_Ioc (fun x hx => (hg x hx).1),
    setIntegral_mono_on hf (hk b) measurableSet_Ioc (fun x hx => (hg x hx).2)⟩


theorem energy_test (c : ℝ) :
    order c ≤ 1 ↔ ∃ᶠ h in 𝓝[>] (0:ℝ), h^4 < energy c h := by
  obtain ⟨a,ha,b,hb,he⟩ := energy_bounds c
  constructor
  · intro hm
    apply Eventually.frequently
    filter_upwards [he, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds ha), eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
      with h hh hp h₁ h₂
    change 0 < h at hp
    have hle := pow_le_pow_of_le_one hp.le h₂.le (show 2 * order c + 1 ≤ 3 by omega)
    have hs := mul_lt_mul_of_pos_right h₁ (pow_pos hp 3)
    exact lt_of_lt_of_le (by linarith : h^4 < a*h^3)
      ((mul_le_mul_of_nonneg_left hle ha.le).trans hh.1)
  · intro h
    by_contra! hm
    apply h
    filter_upwards [he, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (inv_pos.mpr hb)), eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds zero_lt_one)] with x hx hp h₁ h₂
    change 0 < x at hp
    have hle := pow_le_pow_of_le_one hp.le h₂.le (show 5 ≤ 2 * order c + 1 by omega)
    have hxb : x*b < 1 := (lt_div_iff₀ hb).mp (by rwa [one_div])
    have hs := mul_lt_mul_of_pos_right hxb (pow_pos hp 4)
    exact not_lt.mpr (hx.2.trans ((mul_le_mul_of_nonneg_left hle hb.le).trans (by linarith)))


end RiemannResearch.RH.Pareto.ModuloSimplicity
