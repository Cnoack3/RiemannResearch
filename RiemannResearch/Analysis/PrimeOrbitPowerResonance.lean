import RiemannResearch.Analysis.EmpiricalPrimeWordFMZ
import RiemannResearch.Analysis.InfiniteDiagonalFMZ
import RiemannResearch.Analysis.ActualPrimeTorusFMZInterpolation

/-! # Failure of uniform empirical Haar convergence over the powers of one prime -/
noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.Z07EmpiricalFMZ
open ActualInfinitePrimeTorus ActualZeroOrdinate CompactCharacter CompactGaugeOrbitLaw

/-- At arbitrarily large positive powers, a finite family of circle phases
returns simultaneously to the identity. -/
theorem finite_phase_power_return {ι : Type*} [Finite ι] (z : ι → Circle) :
    ∃ k : ℕ → ℕ, (∀ n, n < k n) ∧ Tendsto (fun n i => z i ^ k n) atTop (𝓝 1) := by
  obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => z^n)
  let b := fun n => φ n + n + 1
  have hb : Tendsto b atTop atTop := tendsto_atTop_mono (f := id) (fun n => by change n ≤ φ n+n+1; omega) tendsto_id
  let k := fun n => φ (b n) - φ n
  have hgap (n : ℕ) : n < k n := by
    have he : b n ≤ φ (b n) := hφ.id_le (b n)
    dsimp only [k,b] at he ⊢
    omega
  refine ⟨k,hgap,?_⟩
  have h := (ha.comp hb).mul ((continuous_inv.tendsto a).comp ha)
  rw [mul_inv_cancel] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  funext i
  change z i ^ φ (b n) * (z i ^ φ n)⁻¹ = z i ^ (φ (b n) - φ n)
  have hn : φ n ≤ φ (b n) := by have := hgap n; dsimp [k] at this; omega
  rw [← div_eq_mul_inv]
  symm
  apply (eq_div_iff_mul_eq').mpr
  rw [← pow_add, Nat.sub_add_cancel hn]

/-- Fix a prime and a nonempty actual zero sample. A sequence of unbounded
powers has empirical moments tending to one, although all its Haar moments vanish. -/
theorem fixed_height_high_power_resonance (p : Nat.Primes) (T : ℝ) (hN : 0 < Ncount 0 T) :
    ∃ k : ℕ → ℕ, (∀ n, n < k n) ∧ (∀ n, haarMoment [(p,(k n:ℤ))] = 0) ∧
      Tendsto (fun n => empiricalMoment [(p,(k n:ℤ))] T) atTop (𝓝 1) := by
  classical
  let z : Copies T → Circle := fun c => phasePoint c.1.1.im p
  obtain ⟨k,hk,hm⟩ := finite_phase_power_return z
  refine ⟨k,hk,?_,?_⟩
  · intro n
    have hp : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
    have hk' : (0:ℝ) < k n := by exact_mod_cast (Nat.zero_le n).trans_lt (hk n)
    rw [haarMoment_frequency]
    simp [wordFrequency,ne_of_gt hp,ne_of_gt hk']
  · have hpoint (c : Copies T) : Tendsto (fun n => ((z c ^ k n : Circle):ℂ)) atTop (𝓝 1) := by
      exact (continuous_subtype_val.tendsto (1:Circle)).comp ((tendsto_pi_nhds.mp hm) c)
    have hs := (tendsto_finsetSum Finset.univ (fun c _ => hpoint c)).div_const (Ncount 0 T:ℂ)
    have hn : (Ncount 0 T:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [Finset.sum_const,Finset.card_univ,card_copies,nsmul_eq_mul,mul_one,div_self hn] at hs
    apply hs.congr'
    apply Eventually.of_forall
    intro n
    change (∑ c : Copies T, ((z c ^ k n : Circle):ℂ))/(Ncount 0 T:ℂ) = empiricalMoment [(p,(k n:ℤ))] T
    unfold empiricalMoment
    rw [integral_empiricalProbability T hN,sum_eq_copies]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    simp [z,character,coordinatePower]

/-- Even with an externally prescribed lower cutoff on the exponent and an
arbitrarily small positive error tolerance, a single prime supplies a moving
schedule whose moments tend to one at the actual zero heights. -/
theorem moving_power_resonance (p : Nat.Primes) (K : ℝ → ℕ) (ε : ℝ → ℝ)
    (hε : ∀ T, 0 < ε T) (hlim : Tendsto ε atTop (𝓝 0)) :
    ∃ k : ℝ → ℕ, (∀ T, K T < k T) ∧ (∀ T, haarMoment [(p,(k T:ℤ))] = 0) ∧
      Tendsto (fun T => empiricalMoment [(p,(k T:ℤ))] T) atTop (𝓝 1) := by
  classical
  have hex (T : ℝ) : ∃ j : ℕ, K T < j ∧ haarMoment [(p,(j:ℤ))] = 0 ∧
      (0 < Ncount 0 T → ‖empiricalMoment [(p,(j:ℤ))] T - 1‖ < ε T) := by
    by_cases hn : 0 < Ncount 0 T
    · obtain ⟨k,hk,hh,hm⟩ := fixed_height_high_power_resonance p T hn
      have hv := (Metric.tendsto_nhds.mp hm) (ε T) (hε T)
      obtain ⟨n,hl,hg⟩ := (hv.and (eventually_ge_atTop (K T))).exists
      exact ⟨k n,hg.trans_lt (hk n),hh n,fun _ => by simpa only [dist_eq_norm] using hl⟩
    · refine ⟨K T+1,Nat.lt_succ_self _,?_,fun h => (hn h).elim⟩
      have hp : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
      rw [haarMoment_frequency]
      simp [wordFrequency,ne_of_gt hp] <;> positivity
  choose k hk hh he using hex
  refine ⟨k,hk,hh,tendsto_sub_nhds_zero_iff.mp ?_⟩
  exact squeeze_zero_norm' (eventually_count_pos.mono (fun T hT => (he T hT).le)) hlim

/-- For every prescribed lower cutoff, a moving power has signed FMZ error
asymptotic to the full count-per-height scale. This rules out uniformity of
the fixed-word main term on the powers of even one prime. -/
theorem moving_power_signed_FMZ_obstruction (p : Nat.Primes) (K : ℝ → ℕ) :
    ∃ k : ℝ → ℕ, (∀ T, K T < k T) ∧
      Tendsto (fun T : ℝ =>
        ((T:ℂ)/(Ncount 0 T:ℂ)) *
          (((Ncount 0 T:ℂ)/(T:ℂ)) * (empiricalMoment [(p,(k T:ℤ))] T -
            haarMoment [(p,(k T:ℤ))]) - fmzCoefficient [(p,(k T:ℤ))])) atTop (𝓝 1) := by
  let ε := fun T : ℝ => (1+|T|)⁻¹
  have hε : Tendsto ε atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    apply tendsto_atTop_mono (f := id) _ tendsto_id
    intro T
    change T ≤ 1+|T|
    linarith [le_abs_self T]
  obtain ⟨k,hk,hh,hm⟩ := moving_power_resonance p K ε (fun T => by dsimp [ε]; positivity) hε
  let w := fun T : ℝ => [(p,(k T:ℤ))]
  have hz : Tendsto (fun T : ℝ => ((T:ℂ)/(Ncount 0 T:ℂ))*fmzCoefficient (w T)) atTop (𝓝 0) := by
    have hc : Tendsto (fun T : ℝ => ‖(T:ℂ)/(Ncount 0 T:ℂ)‖ * (1/(Real.pi*Real.exp 1))) atTop (𝓝 0) := by
      simpa only [norm_zero,zero_mul] using
        (tendsto_complex_height_div_count.norm.mul_const (1/(Real.pi*Real.exp 1)))
    apply squeeze_zero_norm' ?_ hc
    apply Eventually.of_forall
    intro T
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (rationalFMZMain_norm_le_exp_constant (wordNumerator_one_le (w T)) (wordDenominator_one_le (w T))) (norm_nonneg _)
  refine ⟨k,hk,?_⟩
  have h := hm.sub hz
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_count_pos,eventually_gt_atTop (0:ℝ)] with T hN hT
  have hn : (Ncount 0 T:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have ht : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  dsimp only [w]
  rw [hh T,sub_zero,mul_sub]
  field_simp

/-- The discrepancy can be arbitrarily close to one at every nonempty height,
with the prime fixed and the exponent exceeding any prescribed bound. -/
theorem empirical_power_discrepancy_lower (p : Nat.Primes) (T : ℝ) (hN : 0 < Ncount 0 T)
    (K : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, K < k ∧
    1-ε < ‖empiricalMoment [(p,(k:ℤ))] T - haarMoment [(p,(k:ℤ))]‖ := by
  obtain ⟨k,hk,hh,hm⟩ := fixed_height_high_power_resonance p T hN
  have ht : ∀ᶠ n in atTop, 1-ε < ‖empiricalMoment [(p,(k n:ℤ))] T‖ :=
    (tendsto_order.mp hm.norm).1 _ (by simpa using (show 1-ε < (1:ℝ) by linarith))
  obtain ⟨n,hn,hv⟩ := (ht.and (eventually_ge_atTop K)).exists
  exact ⟨k n,hv.trans_lt (hk n),by simpa only [hh,sub_zero] using hn⟩

end RiemannResearch.Analysis.Z07EmpiricalFMZ
