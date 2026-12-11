import RiemannResearch.RH.ParetoPalmDerivativeWitness
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds
import RiemannResearch.RH.ParetoResidueMovingGrowth

/-! The unrestricted finite residue row on a complex strip of width
comparable to the reciprocal log period. Its norm divided by the square root
of the log period stays bounded independently of the stage and the center. -/

noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace RiemannResearch.RH.Pareto.ResidueMellin
open MellinFrequency (criticalPoint)
open RiemannResearch.Analysis.Cesaro (mellinFirst mellinFirst_norm_le)

def complexFeature (N : ℕ) (r : Fin N) (s : ℂ) : ℂ :=
  classMellin N s r.castSucc / (s * (Real.sqrt (classWeight N r.castSucc) : ℂ))

def complexClassRow (N : ℕ) (s : ℂ) : ClassFiber N :=
  WithLp.toLp 2 (fun r => star (complexFeature N r s))

theorem complexFeature_differentiableAt (N : ℕ) (r : Fin N) {s : ℂ}
    (hs : 1 / 4 < s.re) : DifferentiableAt ℂ (complexFeature N r) s := by
  let m := fun k : ℕ => r.val + (N + 1) * k + 1
  let F := fun (k : ℕ) (s : ℂ) => mellinFirst s (m k) / s
  let U := {s : ℂ | 1 / 4 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hm (k : ℕ) : 0 < m k := Nat.succ_pos _
  have hk (k : ℕ) : k + 1 ≤ m k := by
    dsimp [m]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hsum : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(5/4 : ℝ))) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  have hF : DifferentiableOn ℂ (fun s : ℂ => ∑' k, F k s) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum ?_ hU ?_
    · intro k s hs
      have hs0 : s ≠ 0 := by
        intro h; subst s; norm_num [U] at hs
      have hm0 : (m k : ℂ) ≠ 0 := by exact_mod_cast (hm k).ne'
      have hm1 : (((m k + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (Nat.succ_pos (m k)).ne'
      apply DifferentiableAt.differentiableWithinAt
      dsimp only [F, mellinFirst]
      simp_rw [Complex.cpow_def_of_ne_zero hm0, Complex.cpow_def_of_ne_zero hm1]
      fun_prop (disch := assumption)
    · intro k s hs
      change 1 / 4 < s.re at hs
      have hs0 : s ≠ 0 := by intro h; subst s; norm_num at hs
      have hpos : 0 < s.re := by linarith
      have hbase : ((k + 1 : ℕ) : ℝ) ≤ (m k : ℝ) := by exact_mod_cast hk k
      have hone : 1 ≤ (m k : ℝ) := by exact_mod_cast hm k
      have h1 := mellinFirst_norm_le s hpos (m k) (hm k)
      have h2 := Real.rpow_le_rpow_of_exponent_le hone
        (show -s.re - 1 ≤ -(5 / 4 : ℝ) by linarith)
      have h3 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ((k+1 : ℕ) : ℝ))
        hbase (by norm_num : -(5 / 4 : ℝ) ≤ 0)
      change ‖mellinFirst s (m k) / s‖ ≤ _
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hs0), mul_comm]
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (norm_nonneg _))
  have he : complexFeature N r = fun z =>
      (∑' k, F k z) / (Real.sqrt (classWeight N r.castSucc) : ℂ) := by
    funext z
    simp only [F, tsum_div_const, div_div]
    rfl
  rw [he]
  exact (hF.differentiableAt (hU.mem_nhds hs)).div_const _

private def stripTail (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))

private theorem stripTail_summable : Summable stripTail :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))

private def stripConstant : ℝ := Real.exp 1 * ∑' k, stripTail k

private theorem stripConstant_nonneg : 0 ≤ stripConstant :=
  mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun k => by unfold stripTail; positivity)

private theorem cell_power_le {N : ℕ} {a b : ℝ}
    (ha : 1 ≤ a) (haN : a ≤ (N : ℝ) + 1) (hb : (1 / 2 - b) * Real.log ((N : ℝ) + 1) ≤ 1) :
    a ^ (-b - 1) ≤ Real.exp 1 * a ^ (-(3 / 2 : ℝ)) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hl : 0 ≤ Real.log a := Real.log_nonneg ha
  have hs : (1 / 2 - b) * Real.log a ≤ 1 := by
    rcases le_total 0 (1 / 2 - b) with hh|hh
    · exact (mul_le_mul_of_nonneg_left (Real.log_le_log ha0 haN) hh).trans hb
    · exact (mul_nonpos_of_nonpos_of_nonneg hh hl).trans (by norm_num)
  rw [Real.rpow_def_of_pos ha0, Real.rpow_def_of_pos ha0, ← Real.exp_add, Real.exp_le_exp]
  nlinarith only [hs]

private theorem classMellin_strip_bound {N : ℕ} (r : Fin N) {s : ℂ}
    (hs : 1 / 4 < s.re)
    (hb : (1/2 - s.re) * Real.log ((N : ℝ)+1) ≤ 1) :
    ‖classMellin N s r.castSucc / s‖ ≤ stripConstant * ((r.val + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  let a := r.val + 1
  let n := fun k : ℕ => r.val + (N + 1)*k + 1
  let F := fun k : ℕ => mellinFirst s (n k) / s
  have ha : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (Nat.succ_pos r.val)
  have ha0 : 0 < (a : ℝ) := zero_lt_one.trans_le ha
  have haN : a ≤ N+1 := by dsimp [a]; omega
  have has : (a : ℝ) ≤ (N : ℝ)+1 := by exact_mod_cast haN
  have hs0 : s ≠ 0 := by intro h; subst s; norm_num at hs
  have hsre : 0 < s.re := by linarith
  let A := Real.exp 1 * (a : ℝ) ^ (-(3 / 2 : ℝ))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have major (k : ℕ) : ‖F k‖ ≤ A * stripTail k := by
    have hn : a * (k+1) ≤ n k := by
      calc
        a*(k+1) = a*k+a := by ring
        _ ≤ (N+1)*k+a := Nat.add_le_add_right (Nat.mul_le_mul_right k haN) _
        _ = n k := by dsimp [a,n]; omega
    have hkn : (a : ℝ) * ((k+1 : ℕ) : ℝ) ≤ (n k : ℝ) := by exact_mod_cast hn
    have hm := mellinFirst_norm_le s hsre (n k) (Nat.succ_pos _)
    have hexp := Real.rpow_le_rpow_of_nonpos
      (by positivity : 0 < (a : ℝ)*((k+1 : ℕ):ℝ)) hkn (show -s.re - 1 ≤ 0 by linarith)
    rw [Real.mul_rpow ha0.le (by positivity)] at hexp
    have ht : ((k+1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ stripTail k :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.succ_pos k))
        (show -s.re - 1 ≤ -(5/4 : ℝ) by linarith)
    have hh := hexp.trans (mul_le_mul (cell_power_le ha has hb) ht (by positivity) hA)
    change ‖mellinFirst s (n k) / s‖ ≤ _
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hs0), mul_comm]
    exact hm.trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
  have hsum : Summable (fun k => ‖F k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) major (stripTail_summable.mul_left A)
  have h := (norm_tsum_le_tsum_norm hsum).trans
    (Summable.tsum_le_tsum major hsum (stripTail_summable.mul_left A))
  rw [tsum_mul_left] at h
  change ‖(∑' k, mellinFirst s (n k)) / s‖ ≤ _
  rw [← tsum_div_const]
  simpa only [F, A, a, stripConstant, mul_assoc, mul_left_comm, mul_comm] using h

private theorem complexFeature_strip_bound {N : ℕ} (r : Fin N) {s : ℂ}
    (hs : 1 / 4 < s.re) (hb : (1/2 - s.re)*Real.log ((N:ℝ)+1) ≤ 1) :
    ‖complexFeature N r s‖ ^ 2 ≤ 2 * stripConstant ^ 2 / ((r.val + 1 : ℕ) : ℝ) := by
  let a : ℝ := ((r.val+1 : ℕ) : ℝ)
  let w := classWeight N r.castSucc
  have ha : 1 ≤ a := by
    dsimp only [a]
    exact_mod_cast (show 1 ≤ r.val + 1 by omega)
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hw : 0 < w := classWeight_pos _ _
  have hfirst := positiveWeight_le_progressionWeight (N + 1) (r.val + 1) (Nat.succ_pos N)
  rw [positiveWeight_succ] at hfirst
  have hwlow : 1 / (a*(a+1)) ≤ w := by
    simpa only [a,w,classWeight,paretoWeight,Nat.cast_add,Nat.cast_one,Fin.val_castSucc,add_assoc,one_add_one_eq_two] using hfirst
  have hpower : (a ^ (-(3 / 2 : ℝ))) ^ 2 = 1 / a ^ 3 := by
    rw [← Real.rpow_natCast (a ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul ha0.le]
    norm_num [Real.rpow_neg ha0.le, one_div]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (classMellin_strip_bound r hs hb) 2
  change ‖classMellin N s r.castSucc / s‖ ^ 2 ≤ (stripConstant * a ^ (-(3/2 : ℝ)))^2 at hsq
  rw [mul_pow, hpower] at hsq
  rw [complexFeature, ← div_div, norm_div, div_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hw.le]
  change ‖classMellin N s r.castSucc / s‖ ^ 2 / w ≤ 2 * stripConstant ^ 2 / a
  apply (div_le_iff₀ hw).mpr
  calc
    _ ≤ stripConstant ^ 2 * (1 / a^3) := hsq
    _ ≤ 2 * stripConstant ^ 2 / a * (1 / (a*(a+1))) := by
      have ha1 : a + 1 ≠ 0 := by positivity
      calc
        _ = (stripConstant ^ 2 / (a^3*(a+1))) * (a+1) := by field_simp [ha0.ne',ha1] <;> ring
        _ ≤ (stripConstant ^ 2 / (a^3*(a+1))) * (2*a) :=
          mul_le_mul_of_nonneg_left (show a+1 ≤ 2*a by linarith) (by positivity)
        _ = _ := by field_simp [ha0.ne',ha1] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hwlow (by positivity)

private theorem shifted_rpow_sum_le {a : ℝ} (ha : a < -1) :
    (∑' k : ℕ, ((k+1 : ℕ) : ℝ) ^ a) ≤ 1 + (-1) / (a+1) := by
  have hs : Summable (fun k : ℕ => ((k+1 : ℕ) : ℝ) ^ a) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr ha)
  have hi : AntitoneOn (fun x : ℝ => x ^ a) (Ici ((1 : ℕ) : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hx) hxy (by linarith)
  have h := AntitoneOn.tsum_comp_add_le_integral 1 hi
    (integrableOn_Ioi_rpow_of_lt ha (by norm_num))
    (fun t ht => Real.rpow_nonneg (le_of_lt (lt_trans (by norm_num) ht)) _)
  rw [integral_Ioi_rpow_of_lt ha (by norm_num)] at h
  rw [hs.tsum_eq_zero_add]
  simpa only [Nat.zero_add, Nat.cast_one, Real.one_rpow, add_le_add_iff_left] using
    add_le_add (le_refl (1 : ℝ)) h

/-- Numerical upper bound for the coefficient of the finite window error. -/
theorem criticalHeightConstant_le : criticalHeightConstant ≤ 45 := by
  have h₁ : criticalTailMass ≤ 3 := by
    have h := shifted_rpow_sum_le (show -(3/2 : ℝ) < -1 by norm_num)
    have hpow (k : ℕ) : ((k+1 : ℕ) : ℝ) ^ (-(3/2 : ℝ)) =
        criticalScale ((k+1 : ℕ) : ℝ) := by
      rw [criticalScale, Real.rpow_neg (by positivity),
        show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
    simp_rw [hpow] at h
    exact h.trans (by norm_num)
  have h₂ : SpectralObstruction.reciprocalSquareMass ≤ 2 := by
    have h := shifted_rpow_sum_le (show -(2 : ℝ) < -1 by norm_num)
    have hpow (k : ℕ) : ((k+1 : ℕ) : ℝ) ^ (-(2 : ℝ)) = 1 / ((k : ℝ)+1)^2 := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two, one_div, Nat.cast_add, Nat.cast_one]
    simp_rw [hpow] at h
    exact h.trans (by norm_num)
  have hn : 0 ≤ criticalTailMass :=
    tsum_nonneg fun _ => by unfold criticalScale; positivity
  unfold criticalHeightConstant
  nlinarith

private theorem stripConstant_le : stripConstant ≤ 14 := by
  have h : (∑' k, stripTail k) ≤ 5 :=
    (shifted_rpow_sum_le (show -(5/4 : ℝ) < -1 by norm_num)).trans (by norm_num)
  exact (mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le).trans
    (by linarith [Real.exp_one_lt_d9])

/-- Uniform bound on the complexified, normalized class row throughout a
strip whose width is proportional to the inverse log period. -/
theorem complexClassRow_le_28 {N : ℕ} {s : ℂ} :
    1 ≤ Real.log ((N:ℝ)+1) →
      1 / 4 < s.re → (1/2 - s.re)*Real.log ((N:ℝ)+1) ≤ 1 →
      ‖complexClassRow N s‖ / Real.sqrt (Real.log ((N:ℝ)+1)) ≤ 28 := by
  intro hL hs hb
  let L := Real.log ((N:ℝ)+1)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hN : 0 < N := by
    by_contra! hn
    have h0 : N = 0 := Nat.eq_zero_of_le_zero hn
    norm_num [h0] at hL
  have hharm : (∑ r : Fin N, (((r.val + 1 : ℕ) : ℝ))⁻¹) = (harmonic N : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (((k + 1 : ℕ) : ℝ))⁻¹), harmonic, Rat.cast_sum]
    simp
  have hhi : (harmonic N : ℝ) ≤ 2*L := by
    have hh := harmonic_le_one_add_log N
    have hlog := Real.log_le_log (by exact_mod_cast hN : (0 : ℝ) < (N : ℝ))
      (show (N : ℝ) ≤ (N : ℝ)+1 by linarith)
    dsimp [L]; linarith only [hlog,hh,hL]
  have hnorm : ‖complexClassRow N s‖ ^ 2 ≤ 4 * stripConstant ^ 2 * L := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ r : Fin N, (2*stripConstant ^ 2) * (((r.val+1 : ℕ):ℝ))⁻¹ := by
        apply Finset.sum_le_sum
        intro r _
        change ‖star (complexFeature N r s)‖ ^ 2 ≤ _
        simpa only [norm_star,div_eq_mul_inv] using complexFeature_strip_bound r hs hb
      _ = 2*stripConstant^2 * (harmonic N : ℝ) := by rw [← Finset.mul_sum, hharm]
      _ ≤ 2*stripConstant^2 * (2*L) := mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = _ := by ring
  have hbound : ‖complexClassRow N s‖ ≤ 2*stripConstant*Real.sqrt L := by
    have hm : 0 ≤ 2*stripConstant*Real.sqrt L :=
      mul_nonneg (mul_nonneg (by norm_num) stripConstant_nonneg) (Real.sqrt_nonneg L)
    apply (sq_le_sq₀ (norm_nonneg _) hm).mp
    rw [mul_pow, Real.sq_sqrt hL0.le]; nlinarith only [hnorm]
  exact ((div_le_iff₀ (Real.sqrt_pos.mpr hL0)).mpr hbound).trans (by linarith [stripConstant_le])

/-- The center-independent strip bound, with a numerical witness. -/
theorem complexClassRow_bound :
    ∃ M > (0:ℝ), ∀ {N : ℕ} {s : ℂ}, 1 ≤ Real.log ((N:ℝ)+1) →
      1 / 4 < s.re → (1/2 - s.re)*Real.log ((N:ℝ)+1) ≤ 1 →
      ‖complexClassRow N s‖ / Real.sqrt (Real.log ((N:ℝ)+1)) ≤ M :=
  ⟨28, by norm_num, fun hL hs hb => complexClassRow_le_28 hL hs hb⟩

end RiemannResearch.RH.Pareto.ResidueMellin
