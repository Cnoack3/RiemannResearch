import RiemannResearch.Analysis.PrimeMellinWindowEnergy
import RiemannResearch.Analysis.StopLossExteriorPairs
import RiemannResearch.Analysis.ReflectedFejerMultiplicity
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.PrimeMellinJumps
import RiemannResearch.Analysis.ActualZeroCoshMass
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Exterior reflected pairs and the moving Mellin energy

Source: user-provided argument, Prime Windows and Fixed Zeros, §1.
One reflected partner is retained in each exterior row. This accounts
for both orientations without a choice of representatives.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeMellinWindowEnergy
open ActualZeroOrdinate ActualZeroCoshMass PrimeMellinJumps MontgomeryFormFactor
open PrimeCountingWindow ActualZeroCollisionCertificate

open scoped Classical in
def exteriorSquares (T d : ℝ) : ℕ :=
  ∑ z ∈ cutoff T, if z ∈ outsideStrip d then (zeroMult z)^2 else 0

private theorem exterior_ne {z : ℂ} {d : ℝ} (hd : 0 ≤ d) (he : z ∈ outsideStrip d) :
    z ≠ reflect z := by
  intro h
  have hr := congrArg Complex.re h
  rw [reflect_re] at hr
  change d < |z.re-1/2| at he
  exact (abs_pos.mp (hd.trans_lt he)) (by linarith)

open scoped Classical in
theorem omitted_eq_exterior_add_remainder (T : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    omittedCollisions T (outsideStrip d) = exteriorSquares T d +
      ∑ z ∈ cutoff T, ∑ w ∈ cutoff T,
        if (z ∈ outsideStrip d ∨ w ∈ outsideStrip d) ∧ w ≠ reflect z then
          distinctZeroPairWeight z w else 0 := by
  rw [omittedCollisions,exteriorSquares,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  have href : reflect z ∈ outsideStrip d ↔ z ∈ outsideStrip d := by
    change d < |(reflect z).re-1/2| ↔ d < |z.re-1/2|
    rw [reflect_re,show 1-z.re-1/2 = -(z.re-1/2) by ring,abs_neg]
  let f := fun w => if z ∈ outsideStrip d ∨ w ∈ outsideStrip d then
      distinctZeroPairWeight z w else 0
  have hm : (if z ∈ outsideStrip d then (zeroMult z)^2 else 0) =
      ∑ w ∈ cutoff T, if w = reflect z then f w else 0 := by
    have he : (∑ w ∈ cutoff T, if w = reflect z then f w else 0) = f (reflect z) :=
      by simp [reflect_mem hz]
    rw [he]
    by_cases h : z ∈ outsideStrip d
    · simp [f,h,distinctZeroPairWeight,reflect_im,exterior_ne hd h,
        zetaSeam.mult_reflect z (mem_cutoff.mp hz).1,pow_two]
    · simp [f,href,h]
  rw [hm,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : w = reflect z <;> simp [hw,f]

theorem exterior_fejer {T R d : ℝ} (hT : 1 < T) (hR : 0 < R) (hd : 0 ≤ d) :
    exteriorSquares T d ≤ omittedCollisions T (outsideStrip d) ∧
    (omittedCollisions T (outsideStrip d) : ℝ) ≤
      (T*Real.log T/(2*Real.pi))*fejerFormFactor T R - analyticPairCount T := by
  constructor
  · rw [omitted_eq_exterior_add_remainder T hd]
    exact Nat.le_add_right _ _
  · rw [normalized_fejer_sub_analytic_eq hT hR,
      distinctZeroCollision_eq_retained_add_omitted T (outsideStrip d),Nat.cast_add]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (fejerNonzeroGapRemainder_nonneg _ _)

theorem exterior_pair_floor {T d : ℝ} (hd : 0 ≤ d) {z : ℂ} (hz : z ∈ cutoff T)
    (he : z ∈ outsideStrip d) : 2 * (zeroMult z)^2 ≤ exteriorSquares T d := by
  classical
  let f := fun w => if w ∈ outsideStrip d then (zeroMult w)^2 else 0
  have href : reflect z ∈ outsideStrip d := by
    change d < |(reflect z).re-1/2|
    rw [reflect_re,show 1-z.re-1/2 = -(z.re-1/2) by ring,abs_neg]
    exact he
  have hsub : ({z,reflect z} : Finset ℂ) ⊆ cutoff T := by
    simp [Finset.insert_subset_iff,hz,reflect_mem hz]
  have hpair : (∑ w ∈ ({z,reflect z} : Finset ℂ), f w) = 2*(zeroMult z)^2 := by
    rw [Finset.sum_pair (exterior_ne hd he)]
    simp [f,he,href,zetaSeam.mult_reflect z (mem_cutoff.mp hz).1,two_mul]
  rw [← hpair]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _

private theorem double_charge {t d : ℝ} (hd : 0 ≤ d) (u : ℝ) {z : ℂ}
    (hz : z ∈ ordinateFiber t) (he : z ∈ outsideStrip d) :
    2 * singleCharge u z ≤ ∑ w ∈ ordinateFiber t, singleCharge u w := by
  have hm := zetaSeam.mult_reflect z (mem_cutoff.mp (Finset.mem_filter.mp hz).1).1
  have hsub : ({z,reflect z} : Finset ℂ) ⊆ ordinateFiber t := by
    simp [Finset.insert_subset_iff,hz,reflect_mem_fiber hz]
  have heq : singleCharge u (reflect z) = singleCharge u z := by
    rw [singleCharge,singleCharge,hm,coshDefect,coshDefect,reflect_re,
      show u*(1-z.re-1/2) = -(u*(z.re-1/2)) by ring,Real.cosh_neg]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f:=singleCharge u) hsub
    (fun w _ _ => singleCharge_nonneg u w))
  rw [Finset.sum_pair (exterior_ne hd he),heq,two_mul]

open scoped Classical in
theorem exterior_fiber_energy {A d t : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hd : 0 ≤ d) (u : ℝ) :
    2 * (Real.cosh (u*d)-1)^2 *
      (∑ z ∈ ordinateFiber t, if z ∈ outsideStrip d then (zeroMult z:ℝ)^2 else 0)
    ≤ (jumpExcess A u t)^2 := by
  rw [jumpExcess,prime_jump_excess_eq hA hb,pow_two (∑ z ∈ ordinateFiber t, _),
    Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  split
  next he =>
    have hc : (zeroMult z:ℝ) * (Real.cosh (u*d)-1) ≤ singleCharge u z := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      unfold coshDefect
      refine sub_le_sub ?_ le_rfl
      apply Real.cosh_le_cosh.mpr
      rw [abs_mul,abs_mul,abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_left (le_of_lt he) (abs_nonneg _)
    have hn : 0 ≤ Real.cosh (u*d)-1 := sub_nonneg.mpr (Real.one_le_cosh _)
    calc
      _ = 2 * ((zeroMult z:ℝ)*(Real.cosh (u*d)-1))^2 := by ring
      _ ≤ 2 * (singleCharge u z)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 2) (by norm_num)
      _ = singleCharge u z * (2*singleCharge u z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (double_charge hd u hz he) (singleCharge_nonneg u z)
  next =>
    rw [mul_zero]
    exact mul_nonneg (singleCharge_nonneg u z)
      (Finset.sum_nonneg fun w _ => singleCharge_nonneg u w)

def prefixHeights (T : ℝ) := (cutoff T).image Complex.im

theorem prefix_fibers (T : ℝ) (f : ℂ → ℝ) :
    (∑ z ∈ cutoff T, f z) = ∑ t : ↥(prefixHeights T), ∑ z ∈ ordinateFiber t, f z := by
  rw [← Finset.sum_fiberwise_of_maps_to (s:=cutoff T) (t:=prefixHeights T) (g:=Complex.im)
    (fun z hz => Finset.mem_image_of_mem _ hz) f]
  rw [← Finset.sum_attach (prefixHeights T)]
  apply Finset.sum_congr rfl
  intro t _
  have ht : t.val ≤ T := by
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp t.property
    exact he ▸ (mem_cutoff.mp hz).2.2
  have he : (cutoff T).filter (fun z => z.im = t.val) = ordinateFiber t.val := by
    ext z
    simp only [ordinateFiber,Finset.mem_filter,mem_cutoff]
    constructor
    · rintro ⟨⟨h₁,h₂,_⟩,h₃⟩
      exact ⟨⟨h₁,h₂,h₃.le⟩,h₃⟩
    · rintro ⟨⟨h₁,h₂,h₄⟩,h₃⟩
      exact ⟨⟨h₁,h₂,h₄.trans ht⟩,h₃⟩
  simp only [he]

theorem exterior_energy {A d R : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hd : 0 ≤ d) (hR : 0 < R) (T u : ℝ) :
    2 * (Real.cosh (u*d)-1)^2 * (exteriorSquares T d : ℝ) ≤
      windowEnergy (prefixHeights T) (jumpExcess A u) R := by
  unfold exteriorSquares
  push_cast
  rw [prefix_fibers,Finset.mul_sum]
  exact (Finset.sum_le_sum (fun t _ => exterior_fiber_energy hA hb hd u)).trans
    (diagonal_le_windowEnergy _ _ (fun t _ => jumpExcess_nonneg hA hb u t) hR)

/-- No rate of shrinkage, lower bound on the bandwidth, or simplicity
assumption is needed. The frequency may also vary with the cutoff. -/
theorem cofinal_exterior_energy_iff_RH {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    {T d u : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hd : Tendsto d atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < d n ∧ u n ≠ 0) :
    (∃ᶠ n in atTop, ∃ R : ℝ, 0 < R ∧
       windowEnergy (prefixHeights (T n)) (jumpExcess A (u n)) R <
         4 * (Real.cosh (u n*d n)-1)^2) ↔ RiemannHypothesis := by
  have hcrit := cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH
  rw [← hcrit]
  constructor
  · intro hf H z hz
    by_contra hoff
    have hh := mem_cutoff.mp hz
    obtain ⟨n,⟨R,hR,he⟩,⟨hn,_⟩,ht,hs⟩ := (hf.and_eventually (hp.and
      ((hT.eventually_ge_atTop z.im).and (hd.eventually_lt_const
        (abs_pos.mpr (sub_ne_zero.mpr hoff)))))).exists
    have hfloor := exterior_pair_floor hn.le
      (mem_cutoff.mpr ⟨hh.1,hh.2.1,ht⟩) hs
    have hm : 1 ≤ zeroMult z ^ 2 := Nat.succ_le_of_lt (pow_pos (multiplicity_pos hz) 2)
    have h2 : (2:ℝ) ≤ exteriorSquares (T n) (d n) := by
      exact_mod_cast (show 2 ≤ exteriorSquares (T n) (d n) by omega)
    have hl := (exterior_energy hA hb hn.le hR (T n) (u n)).trans_lt he
    nlinarith only [hl,mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.cosh (u n*d n)-1))]
  · intro hall
    apply Eventually.frequently
    filter_upwards [hp] with n hn
    refine ⟨1,one_pos,?_⟩
    rw [(windowEnergy_zero_iff hA hb hn.2 one_pos _).mpr
      (fun t _ z hz => hall t z (Finset.mem_filter.mp hz).1)]
    have hh := sub_pos.mpr (Real.one_lt_cosh.mpr (mul_ne_zero hn.2 hn.1.ne'))
    positivity

theorem three_loglog_energy_iff_RH {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    (∃ᶠ n in atTop, ∃ R : ℝ, 0 < R ∧
      windowEnergy (prefixHeights (T n)) (jumpExcess A (Real.log (T n))) R <
        4 * (Real.cosh (3*Real.log (Real.log (T n)))-1)^2) ↔ RiemannHypothesis := by
  let L := fun n => Real.log (T n)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hT
  let d := fun n => 3 * Real.log (L n) / L n
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero,mul_div_assoc,d] using
      (Real.log_div_self_tendsto_zero.comp hL).const_mul (3:ℝ)
  have hp : ∀ᶠ n in atTop, 0 < d n ∧ L n ≠ 0 := by
    filter_upwards [hL.eventually_gt_atTop 1] with n hn
    have h₁ := Real.log_pos hn
    have h₂ := zero_lt_one.trans hn
    exact ⟨div_pos (mul_pos (by norm_num) h₁) h₂,h₂.ne'⟩
  rw [← cofinal_exterior_energy_iff_RH hA hb hT hd hp]
  apply Filter.frequently_congr
  filter_upwards [hp] with n hn
  rw [show L n*d n = 3*Real.log (L n) by unfold d; field_simp [hn.2]]

end RiemannResearch.Analysis.PrimeMellinWindowEnergy
