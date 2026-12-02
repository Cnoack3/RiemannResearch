import RiemannResearch.Analysis.ActualPrimeChronologicalHaar
import RiemannResearch.Analysis.ProductFrequencyDispersion

/-! # Prime-power Parseval for consecutive zeta-zero occurrences

The two ordinate slots coalesce under diagonal Haar. Terms with exponent
difference `a-b` then coincide, so their complex coefficients must be summed
before taking squared norms. At finite height the average uses the genuine
`N(T)-1` consecutive pairs in increasing ordinate order, retaining all copies
with analytic multiplicity. The proof specializes the project's two-torus
chronological limit and countable diagonal Parseval identity to finite support.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.ConsecutivePrimePowerParseval
open ActualInfinitePrimeTorus ActualZeroOrdinate CompactGaugeOrbitLaw CompactCharacter
open RiemannResearch.Fourier

local instance : MeasurableSpace PrimeTorus := borel PrimeTorus
local instance : BorelSpace PrimeTorus := ⟨rfl⟩
local instance : MeasurableSpace (PrimeTorus × PrimeTorus) := borel _
local instance : BorelSpace (PrimeTorus × PrimeTorus) := ⟨rfl⟩

/-- Signed exponent after restricting both phase slots to the diagonal. -/
def exponentDifference (ab : ℕ × ℕ) : ℤ := (ab.1 : ℤ) - ab.2

/-- The complex prime-power polynomial on the two actual phase slots. -/
def pairPolynomial (p : Nat.Primes) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) :
    C(PrimeTorus × PrimeTorus, ℂ) :=
  ⟨fun z => ∑ ab ∈ S, c ab * (((z.1 p ^ ab.1 : Circle) : ℂ) *
      conj ((z.2 p ^ ab.2 : Circle) : ℂ)), by fun_prop⟩

private theorem pairPolynomial_diagonal (p : Nat.Primes)
    (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (z : PrimeTorus) :
    pairPolynomial p S c (z,z) =
      ∑ d ∈ S.image exponentDifference, finiteFiberCoefficient S exponentDifference c d *
        pairWord [(p,d)] [] (z,z) := by
  classical
  let mode := fun d : ℤ => pairWord [(p,d)] [] (z,z)
  have he (ab : ℕ × ℕ) :
      ((z p ^ ab.1 : Circle) : ℂ) * conj ((z p ^ ab.2 : Circle) : ℂ) =
        mode (exponentDifference ab) := by
    change _ = ((((z p) ^ ((ab.1 : ℤ) - ab.2) : Circle) : ℂ) * 1) * 1
    rw [mul_one, mul_one, zpow_sub, Circle.coe_mul,
      Circle.coe_inv_eq_conj, zpow_natCast, zpow_natCast]
  change (∑ ab ∈ S, c ab * (((z p ^ ab.1 : Circle) : ℂ) *
    conj ((z p ^ ab.2 : Circle) : ℂ))) = _
  simp_rw [he]
  rw [← Finset.sum_fiberwise_of_maps_to (t := S.image exponentDifference)
    (g := exponentDifference) (fun ab hab => Finset.mem_image_of_mem _ hab)
    (fun ab => c ab * mode (exponentDifference ab))]
  apply Finset.sum_congr rfl
  intro d _
  rw [finiteFiberCoefficient, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ab hab
  rw [(Finset.mem_filter.mp hab).2]

private def energy (F : C(PrimeTorus × PrimeTorus, ℂ)) :
    C(PrimeTorus × PrimeTorus, ℂ) := ⟨fun z => ((‖F z‖^2 : ℝ) : ℂ), by fun_prop⟩

private theorem integral_energy (F : C(PrimeTorus × PrimeTorus, ℂ)) :
    (∫ z, energy F z ∂diagonalHaar) =
      ((‖F.toLp 2 (diagonalHaar : Measure (PrimeTorus × PrimeTorus)) ℂ‖^2 : ℝ) : ℂ) := by
  let v := F.toLp 2 (diagonalHaar : Measure (PrimeTorus × PrimeTorus)) ℂ
  symm
  calc
    _ = inner ℂ v v := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    _ = _ := by
      dsimp only [v]
      rw [ContinuousMap.inner_toLp]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        simp only [energy, ContinuousMap.coe_mk, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem grouped_energy (p : Nat.Primes) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) :
    (∫ z, energy (pairPolynomial p S c) z ∂diagonalHaar) =
      ((∑ d ∈ S.image exponentDifference,
        ‖finiteFiberCoefficient S exponentDifference c d‖^2 : ℝ) : ℂ) := by
  classical
  let D := S.image exponentDifference
  let A := finiteFiberCoefficient S exponentDifference c
  let w := fun d : D => ([(p,d.val)] : PrimeWord)
  let g : C(PrimeTorus × PrimeTorus, ℂ) := ∑ d : D, A d.val • pairWord (w d) []
  have hg (z : PrimeTorus) : g (z,z) = pairPolynomial p S c (z,z) := by
    rw [pairPolynomial_diagonal]
    simp only [g, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    exact Finset.sum_attach D (fun d => A d * pairWord [(p,d)] [] (z,z))
  have hinj : Function.Injective (fun d : D => wordFrequency (w d ++ [])) := by
    intro i j hij
    have hlog : Real.log (p : ℕ) ≠ 0 := (Real.log_pos (by exact_mod_cast p.property.one_lt)).ne'
    simp only [w, List.append_nil, wordFrequency, add_zero] at hij
    apply Subtype.ext
    exact_mod_cast (mul_right_cancel₀ hlog hij)
  have hparse := (diagonalHaar_parseval w (fun _ => []) hinj (fun d => A d.val)
    ((hasSum_fintype _).summable)).2
  have hLp : g.toLp 2 (diagonalHaar : Measure (PrimeTorus × PrimeTorus)) ℂ =
      ∑ d : D, A d.val • pairWordL2 (w d) [] := by
    simp [g, pairWordL2, map_sum, map_smul]
  calc
    _ = ∫ z, energy g z ∂diagonalHaar := by
      rw [diagonalHaar_integral, diagonalHaar_integral]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simp [energy, hg])
    _ = _ := by
      rw [integral_energy, hLp]
      rw [tsum_fintype, tsum_fintype] at hparse
      rw [hparse]
      exact congrArg ((↑) : ℝ → ℂ) (Finset.sum_attach D (fun d => ‖A d‖^2))

/-- Mean squared prime-power amplitude for a uniformly sampled genuine consecutive pair.
The zero-based range omits the last rank and counts analytic multiplicities. -/
def consecutiveEnergy (p : Nat.Primes) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (T : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (Ncount 0 T - 1),
    ‖pairPolynomial p S c (phasePoint (cutoffOrdinate T k),
      phasePoint (cutoffOrdinate T (k+1)))‖^2) / ((Ncount 0 T - 1 : ℕ) : ℝ)

/-- Parseval for the actual consecutive pair at a fixed prime and arbitrary
finite coefficient support. The sum over a fiber is complex and retains signs. -/
theorem tendsto_consecutive_primePower_parseval (p : Nat.Primes)
    (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) :
    Tendsto (consecutiveEnergy p S c) atTop
      (𝓝 (∑ d ∈ S.image exponentDifference,
        ‖finiteFiberCoefficient S exponentDifference c d‖^2)) := by
  let F := pairPolynomial p S c
  let L := ∑ d ∈ S.image exponentDifference, ‖finiteFiberCoefficient S exponentDifference c d‖^2
  have hlag : Tendsto (fun T : ℝ => ((1 : ℕ) : ℝ) / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hE := tendsto_chronologicalPairAverage (fun _ => 1) hlag (energy F)
  have hM := tendsto_chronologicalPairAverage (fun _ => 1) hlag (1 : C(PrimeTorus × PrimeTorus, ℂ))
  rw [show (∫ z, energy F z ∂diagonalHaar) = (L : ℂ) from grouped_energy p S c] at hE
  simp only [ContinuousMap.one_apply, integral_const, probReal_univ, one_smul] at hM
  have hquot := hE.div hM (by norm_num)
  rw [div_one] at hquot
  have h : Tendsto (fun T => ((consecutiveEnergy p S c T : ℝ) : ℂ)) atTop (𝓝 (L : ℂ)) := by
    apply hquot.congr'
    filter_upwards [eventually_count_pos] with T hn
    have hn' : (Ncount 0 T : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Pi.div_apply, chronologicalPairAverage, energy, ContinuousMap.coe_mk,
      ContinuousMap.one_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      consecutiveEnergy, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum, F]
    exact div_div_div_cancel_right₀ hn' _ _
  simpa only [Function.comp_def, Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp h

/--
info: 'RiemannResearch.Analysis.ConsecutivePrimePowerParseval.tendsto_consecutive_primePower_parseval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_consecutive_primePower_parseval

end RiemannResearch.Analysis.ConsecutivePrimePowerParseval
