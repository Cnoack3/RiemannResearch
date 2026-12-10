import RiemannResearch.Analysis.FMZRealUniformCriterion
import RiemannResearch.Analysis.FMZPrimeVectorArithmetic

/-!
# Inverse mass from exponential arithmetic spacing

A linear exponential floor separates the lattice points in each punctured
small-frequency set. The inverse critical mass decays to order X^(-(d+2))
for an injective d-dimensional frequency. For integer logarithms with exact
relations the exponent uses the rational rank of the frequency vector.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.FMZEndpointArithmetic
open GeneralFrequencyFMZ

/-- Packing at scale proportional to X for injective frequencies with
a linear exponential lower bound. The constant is independent of X. -/
theorem inverseMass_of_linear_spacing {d : ℕ} (v : Lattice d →+ ℝ)
    (hv : Function.Injective v) {M : ℝ} (hM : 0 < M)
    (hf : ∀ k, v k ≠ 0 → Real.exp (-(M * ‖k‖)) ≤ |v k|) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, X ^ (d + 2) * smallFrequencyInverseMass v X ≤ C := by
  classical
  let S := ∑' k : Lattice d, (weight k)⁻¹
  have hS : 0 ≤ S := tsum_nonneg (fun k => by unfold weight; positivity)
  let C := (4 * M) ^ (d + 2) * ((3 : ℝ) ^ (d + 2) * S) + 1
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (2 * Real.log 2 + 1)] with X hX
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX0 : 0 < X := by linarith
  let b := X / (4 * M)
  have h4 : 0 < 4 * M := by positivity
  have hb : 0 < b := div_pos hX0 h4
  let P := fun k : Lattice d => 0 < |v k| ∧ |v k| ≤ Real.exp (-X)
  have hsep {k l : Lattice d} (hk : |v k| ≤ Real.exp (-X))
      (hl : |v l| ≤ Real.exp (-X)) (hne : k ≠ l) : b < ‖k - l‖ := by
    have hne' : v (k - l) ≠ 0 := by
      intro he
      exact hne (sub_eq_zero.mp (hv (he.trans v.map_zero.symm)))
    have ht : |v (k - l)| ≤ 2 * Real.exp (-X) := by
      rw [map_sub]
      have hh := norm_sub_le (v k) (v l)
      simp only [Real.norm_eq_abs] at hh
      linarith
    have he := (hf _ hne').trans ht
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add] at he
    have h := Real.exp_le_exp.mp he
    apply (div_lt_iff₀ h4).2
    linarith only [h, hX, hlog]
  have hr {k : Lattice d} (hk : P k) : b ≤ ‖k‖ := by
    have hn : k ≠ 0 := by intro he; simpa [he] using hk.1
    simpa only [sub_zero] using (hsep (l := 0) hk.2 (by simpa only [map_zero, abs_zero] using (Real.exp_pos (-X)).le) hn).le
  have hpack : b ^ (d + 2) * smallFrequencyInverseMass v X ≤ (3 : ℝ) ^ (d + 2) * S := by
    change b ^ (d + 2) * (∑' k, if P k then (weight k)⁻¹ else 0) ≤ _
    rw [← tsum_mul_left]
    apply Real.tsum_le_of_sum_le
    · intro k
      apply mul_nonneg (pow_nonneg hb.le _)
      split_ifs <;> first | exact le_rfl | unfold weight; positivity
    · intro s
      let t := s.filter P
      have hh := separated_inverse_mass hb t (fun _ hk => hr (Finset.mem_filter.mp hk).2)
        (fun i hi j hj hne => hsep (Finset.mem_filter.mp hi).2.2 (Finset.mem_filter.mp hj).2.2 hne)
      rw [← Finset.mul_sum]
      simpa only [t, Finset.sum_filter, S] using hh
  have heq : X = (4 * M) * b := by dsimp only [b]; field_simp [hM.ne'] <;> ring
  calc
    _ = (4 * M) ^ (d + 2) * (b ^ (d + 2) * smallFrequencyInverseMass v X) := by
      conv_lhs => arg 1; rw [heq, mul_pow]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hpack (pow_nonneg h4.le _)).trans (by dsimp [C]; linarith)

end RiemannResearch.Analysis.FMZEndpointArithmetic

namespace RiemannResearch.Analysis.FMZQuantitativeEndpoint
open GeneralFrequencyFMZ FMZEndpointQuotient

/-- For distinct prime logarithms the arithmetic inverse mass has order
O(X^(-(d+2))), directly from rational spacing and lattice packing. -/
theorem distinct_prime_inverseMass_power_bound {d : ℕ} (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      X ^ (d + 2) * smallFrequencyInverseMass (primeHom p) X ≤ C := by
  let M := ∑ i, Real.log (p i : ℝ)
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => Real.log_nonneg (by exact_mod_cast (hp i).one_le)
  have hi : Function.Injective (primeHom p) := by
    intro i j hij
    apply sub_eq_zero.mp
    exact (primeHom_eq_zero_iff p hp hinj _).mp (by rw [map_sub, hij, sub_self])
  apply FMZEndpointArithmetic.inverseMass_of_linear_spacing (primeHom p) hi (M := 1 + M) (by linarith)
  intro k hk
  exact (Real.exp_le_exp.mpr (by nlinarith only [norm_nonneg k] :
    -((1 + M) * ‖k‖) ≤ -(M * ‖k‖))).trans (prime_angular_spacing p (fun i => (hp i).pos) k hk)

/-- A linear exponential floor gives decay with the rational rank of the
direction. All exact relations are included in the change of coordinates. -/
theorem real_inverseMass_rank_bound_of_linear_spacing {d : ℕ} (α : Fin d → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ k, angularHom α k ≠ 0 →
      Real.exp (-(M * ‖k‖)) ≤ |angularHom α k|) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      X ^ (Module.finrank ℚ (Submodule.span ℚ (Set.range α)) + 2) *
        smallFrequencyInverseMass (angularHom α) X ≤ C := by
  obtain ⟨m, q, hdim, hrank, e, w, hinj, hfreq, _⟩ := quotient_diophantine_criterion α
  rw [← hrank]
  let F : Mode m →ₗ[ℤ] Mode d := e.toLinearMap.comp (LinearMap.inl ..)
  obtain ⟨A, hA, hF⟩ := linear_norm_bound F
  have hmap (l : Mode m) : angularHom α (F l) = w l := hfreq (l, 0)
  have hfloor (l : Mode m) (hl : w l ≠ 0) :
      Real.exp (-((1 + M * A) * ‖l‖)) ≤ |w l| := by
    have hactive : angularHom α (F l) ≠ 0 := by rwa [hmap l]
    have he := hf (F l) hactive
    rw [hmap l] at he
    refine (Real.exp_le_exp.mpr (neg_le_neg ?_)).trans he
    exact (mul_le_mul_of_nonneg_left (hF l) hM).trans (by nlinarith only [norm_nonneg l])
  obtain ⟨K, hK, he⟩ := FMZEndpointArithmetic.inverseMass_of_linear_spacing
    w hinj (by positivity : 0 < 1 + M * A) hfloor
  obtain ⟨_, B, _, hB, hcomp⟩ := compare_inverse_masses hdim (angularHom α) w e hfreq
  refine ⟨B * K, mul_pos hB hK, ?_⟩
  filter_upwards [he, eventually_ge_atTop (0 : ℝ)] with X hx hX
  calc
    _ ≤ X ^ (m + 2) * (B * smallFrequencyInverseMass w X) :=
      mul_le_mul_of_nonneg_left (hcomp X).2 (pow_nonneg hX _)
    _ = B * (X ^ (m + 2) * smallFrequencyInverseMass w X) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx hB.le

/-- Under a linear exponential floor on all nonzero modes the full critical
unit ball converges uniformly, including directions with exact relations. -/
theorem uniform_critical_tests_of_linear_spacing {d : ℕ} (α : Fin d → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ k, angularHom α k ≠ 0 →
      Real.exp (-(M * ‖k‖)) ≤ |angularHom α k|) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ,
      Summable (FMZCriticalSobolev.energy a) → energyNorm a ≤ 1 →
        ‖signedError T (angularHom α) a‖ < ε := by
  apply (uniform_critical_tests_iff_vanishing_small_inverse_mass α).2
  let m := Module.finrank ℚ (Submodule.span ℚ (Set.range α))
  by_cases h0 : m = 0
  · obtain ⟨r, q, _, hr, e, w, _, hfreq, _⟩ := quotient_diophantine_criterion α
    change r = m at hr
    rw [h0] at hr
    subst r
    have hz (k : Mode d) : angularHom α k = 0 := by
      obtain ⟨z, rfl⟩ := e.surjective k
      exact (hfreq z).trans ((congrArg w (Subsingleton.elim z.1 0)).trans w.map_zero)
    simp [smallFrequencyInverseMass, nearZeroMass, hz, tendsto_const_nhds]
  · have hm : 1 ≤ m := by omega
    let D := fun X => smallFrequencyInverseMass (angularHom α) X
    have hn (X : ℝ) : 0 ≤ D X := by
      change 0 ≤ ∑' k : Mode d, if 0 < |angularHom α k| ∧ |angularHom α k| ≤ Real.exp (-X)
        then ((1 + ‖k‖) ^ (d + 2))⁻¹ else 0
      exact tsum_nonneg fun k => by split_ifs <;> positivity
    obtain ⟨C, _, he⟩ := real_inverseMass_rank_bound_of_linear_spacing α hM hf
    have hlim : Tendsto (fun X : ℝ => C / X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    apply squeeze_zero' (Eventually.of_forall (fun X => mul_nonneg (sq_nonneg X) (hn X))) _ hlim
    filter_upwards [he, eventually_ge_atTop (1 : ℝ)] with X hbound hX
    have hpow := pow_le_pow_right₀ hX (show 3 ≤ m + 2 by omega)
    apply (le_div_iff₀ (zero_lt_one.trans_le hX)).2
    calc
      _ = X ^ 3 * D X := by ring
      _ ≤ X ^ (m + 2) * D X := mul_le_mul_of_nonneg_right hpow (hn X)
      _ ≤ _ := hbound

/-- For any fixed vector of positive integer bases the inverse mass is
O(X^(-(m+2))), where m is the rational rank of the normalized logarithms. -/
theorem integer_base_inverseMass_rank_bound {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, 0 < p i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      X ^ (Module.finrank ℚ (Submodule.span ℚ (Set.range
        (fun i => Real.log (p i : ℝ) / (2 * Real.pi)))) + 2) *
        smallFrequencyInverseMass (primeHom p) X ≤ C := by
  have hsum : 0 ≤ ∑ i, Real.log (p i : ℝ) :=
    Finset.sum_nonneg fun i _ => Real.log_nonneg (by exact_mod_cast hp i)
  exact real_inverseMass_rank_bound_of_linear_spacing
    (fun i => Real.log (p i : ℝ) / (2 * Real.pi)) hsum (prime_angular_spacing p hp)

/-- info: 'RiemannResearch.Analysis.FMZQuantitativeEndpoint.integer_base_inverseMass_rank_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integer_base_inverseMass_rank_bound

end RiemannResearch.Analysis.FMZQuantitativeEndpoint
