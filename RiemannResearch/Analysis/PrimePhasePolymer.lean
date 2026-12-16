import RiemannResearch.Analysis.PrimePhaseTensorFejer

/-!
A finite log-partition estimate for positive-temperature prime phase polymers.
The paths, their log weights and the endpoint family are arbitrary. Each path
uses a set of distinct cells. The deterministic weights may encode walk
probabilities, the normalizer and an initial profile.

The stochastic identification is separate. See Alberts, Khanin and Quastel,
arXiv:1202.4398, (21) and Theorem 2.7, for the iid model and its scaling.
-/
noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.Polymer
open PrimeTorusHaar ActualPrimeTorusFMZ PrimeOrbitCosine TensorFejer

variable {ι : Type} {P : Finset ℕ}

/-- Log of a nonempty finite sum of exponentials. -/
def logPart (paths : Finset ι) (a : ι → ℝ) : ℝ :=
  Real.log (∑ i ∈ paths, Real.exp (a i))

theorem logPart_le {paths : Finset ι} (hp : paths.Nonempty) {a b : ι → ℝ}
    {r : ℝ} (h : ∀ i ∈ paths, a i ≤ b i + r) :
    logPart paths a ≤ logPart paths b + r := by
  have hpos (g : ι → ℝ) : 0 < ∑ i ∈ paths, Real.exp (g i) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) hp
  have hsum : (∑ i ∈ paths, Real.exp (a i)) ≤
      (∑ i ∈ paths, Real.exp (b i)) * Real.exp r := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (h i hi)
  have ht := Real.log_le_log (hpos a) hsum
  rw [Real.log_mul (hpos b).ne' (Real.exp_pos r).ne', Real.log_exp] at ht
  exact ht

theorem logPart_stable {paths : Finset ι} (hp : paths.Nonempty) {a b : ι → ℝ}
    {r : ℝ} (h : ∀ i ∈ paths, |a i - b i| ≤ r) :
    |logPart paths a - logPart paths b| ≤ r := by
  have h₁ : logPart paths a ≤ logPart paths b + r := logPart_le hp
    (fun i hi => by linarith [(abs_le.mp (h i hi)).2])
  have h₂ : logPart paths b ≤ logPart paths a + r := logPart_le hp
    (fun i hi => by linarith [(abs_le.mp (h i hi)).1])
  rw [abs_le]
  constructor <;> linarith

/-- A finite path with distinct prime sites, in the variance-one convention. -/
def energy (b w : ℝ) (S : Finset P) (x : Torus P) : ℝ :=
  w + ∑ p ∈ S, b * (Real.sqrt 2 * (fourier 1 (x p)).re)

theorem energy_stable (b w : ℝ) (S : Finset P) (x y : Torus P) :
    |energy b w S x - energy b w S y| ≤
      ∑ p : P, (|b| * Real.sqrt 2) * chord (x p - y p) := by
  unfold energy
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsub : S ⊆ Finset.univ := Finset.subset_univ _
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun p : P => (|b| * Real.sqrt 2) * chord (x p - y p))
    (fun p _ _ => by unfold chord; positivity))
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (scaled_cosine_difference (x p) (y p)) (abs_nonneg b)

def freeEnergy (b : ℝ) (paths : Finset ι) (w : ι → ℝ) (S : ι → Finset P)
    (x : Torus P) : ℝ := logPart paths (fun i => energy b (w i) (S i) x)

theorem freeEnergy_stable (b : ℝ) {paths : Finset ι} (hp : paths.Nonempty)
    (w : ι → ℝ) (S : ι → Finset P) (x y : Torus P) :
    |freeEnergy b paths w S x - freeEnergy b paths w S y| ≤
      ∑ p : P, (|b| * Real.sqrt 2) * chord (x p - y p) :=
  logPart_stable hp (fun i _ => energy_stable b (w i) (S i) x y)

/-- A simultaneous estimate for any continuous test which is nonexpansive
in the sup norm of the log partition values. No factor counts paths or endpoints. -/
theorem polymer_comparison {α δ : ℝ} (hα : 0 < α) (hδ : 2 ≤ δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      let n := rowCount α T
      let m := powerMesh δ n
      let P := firstPrimes (dimension n m)
      let W : ℝ := ((cutoff n + 1 : ℕ) : ℝ)
      ∀ (E I : Type) (b : ℝ) (paths : E → Finset I) (w : E → I → ℝ)
        (S : E → I → Finset P) (f : C(Torus P, ℂ)),
        (∀ e, (paths e).Nonempty) →
        (∀ x y : Torus P, ∀ r : ℝ, 0 ≤ r →
          (∀ e, |freeEnergy b (paths e) (w e) (S e) x -
                 freeEnergy b (paths e) (w e) (S e) y| ≤ r) → ‖f x - f y‖ ≤ r) →
      ‖((Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P)) f‖ ≤
        2 * (((dimension n m : ℝ) * (|b| * Real.sqrt 2)) *
          (6 * Real.log (1 + W / 2) / W)) + ‖f‖ * C * modeError n m T := by
  obtain ⟨C, hC, h⟩ := eventually_coordinate_test_comparison hα hδ
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with T hT
  dsimp only
  intro E I b paths w S f hp hf
  let n := rowCount α T
  let m := powerMesh δ n
  let P := firstPrimes (dimension n m)
  have hcard : (∑ _p : P, |b| * Real.sqrt 2) =
      (dimension n m : ℝ) * (|b| * Real.sqrt 2) := by
    simp [P, (firstPrimes_spec (dimension n m)).1]
  have hcoord : ∀ x y : Torus P, ‖f x - f y‖ ≤
      ∑ p : P, (|b| * Real.sqrt 2) * chord (x p - y p) := by
    intro x y
    refine hf x y _ (Finset.sum_nonneg (fun p _ => by unfold chord; positivity)) ?_
    exact fun e => freeEnergy_stable b (hp e) (w e) (S e) x y
  have ht := hT f (fun _ => |b| * Real.sqrt 2) (fun _ => by positivity) hcoord
  rw [hcard] at ht
  exact ht

/-- The Fourier box uses 3n³ prime coordinates.  The walk may
ignore unused coordinates. The comparison is uniform in all |b| ≤ 1. -/
theorem polymer_transfer {α ε : ℝ} (hα : 0 < α) (hroom : 3 * α < 1)
    (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      let n := rowCount α T
      let P := firstPrimes (dimension n (powerMesh 2 n))
      ∀ (E I : Type) (b : ℝ) (paths : E → Finset I) (w : E → I → ℝ)
        (S : E → I → Finset P) (f : C(Torus P, ℂ)),
        |b| ≤ 1 → ‖f‖ ≤ 1 → (∀ e, (paths e).Nonempty) →
        (∀ x y : Torus P, ∀ r : ℝ, 0 ≤ r →
          (∀ e, |freeEnergy b (paths e) (w e) (S e) x -
                 freeEnergy b (paths e) (w e) (S e) y| ≤ r) → ‖f x - f y‖ ≤ r) →
      ‖((Ncount 0 T : ℂ)⁻¹ • sampleFunctional P T - haarIntegral (ι := P)) f‖ < ε := by
  obtain ⟨C, hC, h⟩ := polymer_comparison hα (le_refl (2 : ℝ))
  have hn := rowCount_tendsto hα
  have hx := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have hlog : Tendsto (fun T => Real.log (rowCount α T) / (rowCount α T : ℝ))
      atTop (𝓝 0) := by
    have ht := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < 1 by norm_num))
      |>.tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.rpow_one] using ht.comp hx
  have hm := fejer_mode_count_tendsto_zero hα (le_refl (2 : ℝ)) (by linarith)
  have hlim := (hlog.const_mul (144 * Real.sqrt 2)).add (hm.const_mul C)
  simp only [mul_zero, add_zero] at hlim
  filter_upwards [h, hn.eventually_ge_atTop 2, Real.tendsto_log_atTop.eventually_gt_atTop 0,
    hlim.eventually_lt_const hε] with T hT hn2 hT0 hsmall
  dsimp only
  intro E I b paths w S f hb hf hp htest
  refine (hT E I b paths w S f hp htest).trans_lt (lt_of_le_of_lt ?_ hsmall)
  let n := rowCount α T
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hd : (dimension n (powerMesh 2 n) : ℝ) = 3 * (n : ℝ)^3 := by
    simp [dimension, powerMesh]
    <;> ring
  have hw : ((cutoff n + 1 : ℕ) : ℝ) = (n : ℝ)^4 + 1 := by
    simp [cutoff]
  have h4 : (2 : ℝ)^4 ≤ (n : ℝ)^4 := by gcongr
  have hu : Real.log (1 + ((n : ℝ)^4 + 1) / 2) ≤ 4 * Real.log n := by
    have ht := Real.log_le_log (by positivity : 0 < 1 + ((n : ℝ)^4 + 1) / 2)
      (show 1 + ((n : ℝ)^4 + 1) / 2 ≤ (n : ℝ)^4 by linarith)
    simpa only [Real.log_pow, Nat.cast_ofNat] using ht
  have hl : 0 ≤ Real.log (1 + ((n : ℝ)^4 + 1) / 2) :=
    Real.log_nonneg (by linarith)
  have hln : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hmode : 0 ≤ modeError n (powerMesh 2 n) T := by unfold modeError; positivity
  refine add_le_add ?_ ?_
  · rw [hd, hw]
    calc
      _ ≤ 2 * ((3 * (n : ℝ)^3 * (1 * Real.sqrt 2)) *
          (6 * (4 * Real.log n) / (n : ℝ)^4)) := by
            have hden : (n : ℝ)^4 ≤ (n : ℝ)^4 + 1 := by linarith
            gcongr
      _ = 144 * Real.sqrt 2 * (Real.log n / (n : ℝ)) := by
        field_simp
        <;> ring
  · simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf hC.le) hmode)

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.logPart_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms logPart_stable
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.freeEnergy_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms freeEnergy_stable
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.polymer_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms polymer_comparison
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.polymer_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms polymer_transfer
end RiemannResearch.Analysis.PrimePhasePassage.Polymer
