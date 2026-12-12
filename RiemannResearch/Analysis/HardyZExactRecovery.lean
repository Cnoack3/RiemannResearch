import RiemannResearch.Analysis.HardyZQuadraticMesh

/-!
# Finite recovery of all simple critical roots

The height is held fixed. A positive slope cap exists by finiteness and
analytic order. The energy inequality and integrality give equality on
every sufficiently fine grid. No uniform slope bound in height is asserted.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23 Zeta23.RvM
open Zeta23.XiPrime (sline sline_ne_one sline_re sline_im hardyZ hasDerivAt_zeta_sline)
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.CriticalSignDetector
open ActualZeroOrdinate ActualZeroCollisionCertificate FixedRankContour

variable {a b B T : ℝ}

def simpleRows (T : ℝ) : Finset ℂ :=
  (cutoff T).filter fun ρ => ρ.re = 1 / 2 ∧ zeroMult ρ = 1

theorem simpleRows_card (T : ℝ) : (simpleRows T).card = simpleCriticalCount T := by
  apply Nat.add_right_cancel (m := oddMultiple T)
  rw [← reversals_split, simpleRows, Finset.card_filter, reversals, oddMultiple,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  by_cases h : ρ.re = 1 / 2 <;> by_cases hk : zeroMult ρ = 1 <;> simp [h, hk]

theorem simpleCount_N0simple (T : ℝ) : simpleCriticalCount T = N0simple 0 T := by
  have he : (↑(simpleRows T) : Set ℂ) =
      zerosIn 0 T ∩ {ρ | ρ.re = 1 / 2} ∩ {ρ | zeroMult ρ = 1} := by
    ext ρ
    simp only [simpleRows, Finset.mem_coe, Finset.mem_filter, mem_cutoff,
      mem_inter_iff, mem_ofPred_eq, zerosIn, and_assoc]
  rw [← simpleRows_card, N0simple, ← he, Set.ncard_coe_finset]

theorem Weight.mass_simple (W : Weight) (B T : ℝ) :
    W.slopeMass B T = ∑ ρ ∈ simpleRows T, W.capped B ρ.im := by
  symm
  apply Finset.sum_subset
  · intro ρ hρ
    obtain ⟨hm, hc, hs⟩ := Finset.mem_filter.mp hρ
    exact Finset.mem_filter.mpr ⟨hm, hc, by rw [hs]⟩
  · intro ρ hρ hn
    obtain ⟨hm, hc, hs⟩ := Finset.mem_filter.mp hρ
    have hm' : zeroMult ρ ≠ 1 := fun h => hn (Finset.mem_filter.mpr ⟨hm, hc, h⟩)
    have he : sline ρ.im = ρ := Complex.ext ((sline_re _).trans hc.symm) (sline_im _)
    have hv := (W.triple (r := ρ.im) (by rw [he]; omega)).2.1
    rw [capped, hv, norm_zero, zero_pow (by decide : 2 ≠ 0), min_eq_right (sq_nonneg _)]

/-- The uncaptured part is a sum of positive parts over simple critical
roots. A multiplier zero at such a root costs a full unit of squared cap. -/
theorem Weight.slope_stopLoss (W : Weight) (B T : ℝ) :
    B ^ 2 * (simpleCriticalCount T : ℝ) - W.slopeMass B T =
      ∑ ρ ∈ simpleRows T, max 0 (B ^ 2 - ‖W.v ρ.im‖ ^ 2) := by
  rw [W.mass_simple, ← simpleRows_card, mul_comm, ← nsmul_eq_mul,
    ← Finset.sum_const, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ρ _
  unfold capped
  rcases le_total (B ^ 2) (‖W.v ρ.im‖ ^ 2) with h|h
  · rw [min_eq_left h, sub_self, max_eq_left (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]

theorem Weight.mass_le (W : Weight) (B T : ℝ) :
    W.slopeMass B T ≤ B ^ 2 * (simpleCriticalCount T : ℝ) := by
  rw [← sub_nonneg, W.slope_stopLoss]
  exact Finset.sum_nonneg fun _ _ => le_max_left _ _

def raw : Weight := Weight.ofC3 (fun _ => 1) contDiff_const

theorem raw_slope (t : ℝ) : raw.v t = deriv riemannZeta (sline t) * Complex.I := by
  have hd : HasDerivAt (fun u => riemannZeta (sline u)) (raw.v t) t := by
    have he : ∀ u, raw.m u = 1 := fun _ => rfl
    simpa only [he, mul_one] using raw.df t
  exact hd.unique (hasDerivAt_zeta_sline t)

theorem raw_slope_ne {ρ : ℂ} (hρ : ρ ∈ simpleRows T) : raw.v ρ.im ≠ 0 := by
  obtain ⟨hm, hc, hs⟩ := Finset.mem_filter.mp hρ
  have he : sline ρ.im = ρ := Complex.ext ((sline_re _).trans hc.symm) (sline_im _)
  have ha : AnalyticAt ℂ riemannZeta ρ := by
    have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
      fun _ h => (differentiableAt_riemannZeta h).differentiableWithinAt
    exact hd.analyticAt (isOpen_compl_singleton.mem_nhds (show ρ ≠ 1 from he ▸ sline_ne_one ρ.im))
  have ho : analyticOrderAt riemannZeta ρ = ((1 : ℕ) : ℕ∞) := by
    unfold zeroMult at hs
    have ht : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
      intro h
      rw [h] at hs
      simp at hs
    exact (ENat.natCast_toNat ht).symm.trans (congrArg Nat.cast hs)
  have hd := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha).mp ho).2
  rw [raw_slope, he]
  exact mul_ne_zero (by simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hd)
    Complex.I_ne_zero

theorem raw_cap (T : ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ b ≤ T,
    raw.slopeMass B b = B ^ 2 * (simpleCriticalCount b : ℝ) := by
  have hs : ∀ᶠ B : ℝ in 𝓝[>] 0, ∀ ρ ∈ simpleRows T, B < ‖raw.v ρ.im‖ := by
    apply (simpleRows T).eventually_all.mpr
    intro ρ hρ
    exact (eventually_lt_nhds (norm_pos_iff.mpr (raw_slope_ne hρ))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨B, hb, hp⟩ := (hs.and (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi 0)).exists
  refine ⟨B, hp, fun b h => ?_⟩
  rw [eq_comm, ← sub_eq_zero, raw.slope_stopLoss]
  refine Finset.sum_eq_zero fun ρ hρ => max_eq_left (sub_nonpos.mpr ?_)
  obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hρ
  obtain ⟨hz, h₀, ht⟩ := mem_cutoff.mp hm
  exact pow_le_pow_left₀ (le_of_lt hp)
    (hb ρ (Finset.mem_filter.mpr ⟨mem_cutoff.mpr ⟨hz, h₀, ht.trans h⟩, hc⟩)).le 2

/-- All good grids inside [1,T] with the stated mesh recover exactly
the simple critical roots between their own endpoints. -/
theorem exact_mesh {h B : ℝ}
    (hcap : ∀ b ≤ T, raw.slopeMass B b = B ^ 2 * (simpleCriticalCount b : ℝ))
    (hh : 0 ≤ h) (hu : h ≤ 1)
    (hc : h * (∫ t in (1 : ℝ)..T, (raw.errorDensity 1 t) ^ 2) < B ^ 2)
    (G : Grid T) (hm : ∀ i < G.n, G.t (i + 1) - G.t i ≤ h) :
    G.hits raw = (simpleCriticalCount (G.t G.n) : ℝ) - simpleCriticalCount (G.t 0) := by
  have hi (r : ℝ) : Continuous (fun u => (raw.errorDensity r u) ^ 2) :=
    (raw.cont_error r).pow 2
  have h0 := G.ordered (Nat.zero_le G.n) le_rfl
  have he : (∫ t in G.t 0..G.t G.n, (raw.errorDensity h t) ^ 2) ≤
      ∫ t in (1 : ℝ)..T, (raw.errorDensity 1 t) ^ 2 := by
    apply le_trans _ (intervalIntegral.integral_mono_interval G.first h0 G.last
      (Eventually.of_forall fun t => sq_nonneg (raw.errorDensity 1 t))
      ((hi 1).intervalIntegrable _ _))
    apply intervalIntegral.integral_mono_on h0 ((hi h).intervalIntegrable _ _)
      ((hi 1).intervalIntegrable _ _)
    intro t _
    unfold Weight.errorDensity
    exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) 2
  have hm' := G.slope_bound raw B hm
  rw [hcap _ G.last, hcap _ (h0.trans G.last)] at hm'
  apply le_antisymm (G.hits_le raw)
  obtain ⟨n, hn⟩ := G.hits_nat raw
  rw [hn] at hm' ⊢
  have hs : (simpleCriticalCount (G.t G.n) : ℝ) <
      (n : ℝ) + simpleCriticalCount (G.t 0) + 1 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg B)
    linarith only [hm', (mul_le_mul_of_nonneg_left he hh).trans_lt hc]
  have hn' : simpleCriticalCount (G.t G.n) < n + simpleCriticalCount (G.t 0) + 1 :=
    by exact_mod_cast hs
  rw [sub_le_iff_le_add]
  exact_mod_cast (show simpleCriticalCount (G.t G.n) ≤ n + simpleCriticalCount (G.t 0)
    from Nat.le_of_lt_succ hn')

theorem fine_recovery (T : ℝ) (hT : 1 ≤ T) :
    ∃ h : ℝ, 0 < h ∧ ∀ G : Grid T, (∀ i < G.n, G.t (i + 1) - G.t i ≤ h) →
      G.hits raw = (simpleCriticalCount (G.t G.n) : ℝ) - simpleCriticalCount (G.t 0) := by
  obtain ⟨B, hb, hcap⟩ := raw_cap T
  let E := ∫ t in (1 : ℝ)..T, (raw.errorDensity 1 t) ^ 2
  have he : 0 ≤ E := intervalIntegral.integral_nonneg hT (fun _ _ => sq_nonneg _)
  let h := min 1 (B ^ 2 / (E + 1))
  have hh : 0 < h := by unfold h; positivity
  have hm : h * (E + 1) ≤ B ^ 2 :=
    (le_div_iff₀ (by positivity : 0 < E + 1)).mp (min_le_right _ _)
  have hc : h * E < B ^ 2 := by linarith
  exact ⟨h, hh, exact_mesh hcap hh.le (min_le_left _ _) hc⟩

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.simpleCount_N0simple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simpleCount_N0simple

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.Weight.slope_stopLoss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Weight.slope_stopLoss

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.raw_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms raw_cap

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.exact_mesh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exact_mesh

/--
info: 'RiemannResearch.Analysis.CriticalSignDetector.fine_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fine_recovery

end RiemannResearch.Analysis.CriticalSignDetector
