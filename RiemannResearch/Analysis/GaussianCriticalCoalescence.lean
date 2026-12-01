import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Data.Fintype.Option

/-!
# Moving one critical-line occurrence onto another

The identities compare finite configurations at the same total count. They
quantify the response of an even gap kernel to a single coalescence and the
invariance of the centered Landau-to-ordinate discrepancy. They make no
assertion that the modified configuration is the zero set of zeta.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.OrdinateCollisionCertificate

variable {ι : Type*} [Fintype ι]

/-- Add one labelled occurrence at the specified ordinate. -/
def extendHeight (x : ℝ) (γ : ι → ℝ) : Option ι → ℝ
  | none => x
  | some i => γ i

/-- The self-pair and both orientations of every new pair. -/
theorem kernelEnergy_extendHeight (K : ℝ → ℝ) (hK : ∀ z, K (-z) = K z)
    (x : ℝ) (γ : ι → ℝ) :
    kernelEnergy (extendHeight x γ) K =
      kernelEnergy γ K + K 0 + 2 * ∑ i, K (x - γ i) := by
  have hswap (i : ι) : K (γ i - x) = K (x - γ i) := by
    rw [← neg_sub x (γ i), hK]
  simp only [kernelEnergy, Fintype.sum_option, extendHeight, sub_self,
    Finset.sum_add_distrib, hswap]
  ring

/-- Move the label at s onto t, preserving all remaining labels and the total count. -/
theorem kernelEnergy_coalescence_eq (K : ℝ → ℝ) (hK : ∀ z, K (-z) = K z)
    (hzero : K 0 = 1) (s t : ℝ) (γ : ι → ℝ) :
    kernelEnergy (extendHeight t (extendHeight t γ)) K -
        kernelEnergy (extendHeight s (extendHeight t γ)) K =
      2 * (1 - K (s - t)) + 2 * ∑ i, (K (t - γ i) - K (s - γ i)) := by
  rw [kernelEnergy_extendHeight K hK t (extendHeight t γ),
    kernelEnergy_extendHeight K hK s (extendHeight t γ)]
  simp only [Fintype.sum_option, extendHeight, sub_self, hzero, Finset.sum_sub_distrib]
  ring

/-- When the original mixed terms are in [0, ε], the visible jump is two up
to 2 (N−1) ε, with N the common total number of labels. -/
theorem kernelEnergy_coalescence_error (K : ℝ → ℝ) (hK : ∀ z, K (-z) = K z)
    (hzero : K 0 = 1) (s t : ℝ) (γ : ι → ℝ) {ε : ℝ}
    (hst : 0 ≤ K (s - t) ∧ K (s - t) ≤ ε)
    (hs : ∀ i, 0 ≤ K (s - γ i) ∧ K (s - γ i) ≤ ε)
    (ht : ∀ i, 0 ≤ K (t - γ i) ∧ K (t - γ i) ≤ ε) :
    |kernelEnergy (extendHeight t (extendHeight t γ)) K -
        kernelEnergy (extendHeight s (extendHeight t γ)) K - 2| ≤
      2 * ((Fintype.card ι : ℝ) + 1) * ε := by
  rw [kernelEnergy_coalescence_eq K hK hzero]
  have h₁ (i : ι) : -ε ≤ K (t - γ i) - K (s - γ i) := by
    linarith only [(ht i).1, (hs i).2]
  have h₂ (i : ι) : K (t - γ i) - K (s - γ i) ≤ ε := by
    linarith only [(hs i).1, (ht i).2]
  have hlow := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => h₁ i)
  have hhigh := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => h₂ i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg] at hlow hhigh
  have hε := hst.1.trans hst.2
  exact abs_le.mpr ⟨by linarith only [hlow, hst.2], by linarith only [hhigh, hst.1, hε]⟩

/-- At the usual least-gap bandwidth, coalescing two singleton heights changes
the unnormalized Gaussian energy by two up to (N−1) / (4N²). The same precision
is used for both configurations. -/
theorem gaussian_coalescence_inverse_count (s t : ℝ) (γ : ι → ℝ) {a d : ℝ}
    (ha : 0 ≤ a) (hd : 0 < d) (hst : d ≤ |s - t|)
    (hs : ∀ i, d ≤ |s - γ i|) (ht : ∀ i, d ≤ |t - γ i|)
    (hprec : Real.log (8 * ((Fintype.card ι : ℝ) + 2) ^ 2) / d ^ 2 ≤ a) :
    let N : ℝ := (Fintype.card ι : ℝ) + 2
    let K : ℝ → ℝ := fun z => Real.exp (-a * z ^ 2)
    |kernelEnergy (extendHeight t (extendHeight t γ)) K -
        kernelEnergy (extendHeight s (extendHeight t γ)) K - 2| ≤ (N - 1) / (4 * N ^ 2) := by
  let N : ℝ := (Fintype.card ι : ℝ) + 2
  let K : ℝ → ℝ := fun z => Real.exp (-a * z ^ 2)
  have hN : 0 < N := by dsimp [N]; positivity
  have hlog : Real.log (8 * N ^ 2) ≤ a * d ^ 2 := (div_le_iff₀ (sq_pos_of_pos hd)).mp hprec
  have hsmall (z : ℝ) (hz : d ≤ |z|) : 0 ≤ K z ∧ K z ≤ (8 * N ^ 2)⁻¹ := by
    have hsq : d ^ 2 ≤ z ^ 2 := by
      simpa only [sq_abs] using (pow_le_pow_left₀ hd.le hz 2)
    refine ⟨(Real.exp_pos _).le, ?_⟩
    change Real.exp (-a * z ^ 2) ≤ _
    rw [← Real.exp_log (by positivity : 0 < 8 * N ^ 2), ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    linarith only [hlog, mul_le_mul_of_nonneg_left hsq ha]
  have he := kernelEnergy_coalescence_error K (fun z => by simp [K]) (by simp [K]) s t γ
    (hsmall _ hst) (fun i => hsmall _ (hs i)) (fun i => hsmall _ (ht i))
  apply he.trans_eq
  change 2 * ((Fintype.card ι : ℝ) + 1) * (8 * N ^ 2)⁻¹ = (N - 1) / (4 * N ^ 2)
  field_simp [hN.ne']
  dsimp only [N]
  ring

end RiemannResearch.Analysis.OrdinateCollisionCertificate
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ZeroOrdinate

/-- Replacing one critical-line occurrence by another adds exactly the same
phasor difference to the two actual sums, at every physical frequency. -/
theorem landau_sub_ordinate_critical_move (T u : ℝ) {p q : ℂ}
    (hp : p.re = 1 / 2) (hq : q.re = 1 / 2) :
    (landauSum T u - Complex.exp ((u : ℂ) * (p - 1 / 2)) +
        Complex.exp ((u : ℂ) * (q - 1 / 2))) -
      (ordinateSum T u - phase u p.im + phase u q.im) =
        landauSum T u - ordinateSum T u := by
  simp only [exp_centered_eq, hp, hq, sub_self, mul_zero, Real.exp_zero,
    Complex.ofReal_one, mul_one]
  ring

/-- A main term for the Landau sum is unchanged up to an additive error two
when one critical-line occurrence is moved, uniformly at every frequency. -/
theorem landau_critical_move_cost (u : ℝ) {p q : ℂ} (hp : p.re = 1 / 2)
    (hq : q.re = 1 / 2) :
    ‖Complex.exp ((u : ℂ) * (q - 1 / 2)) - Complex.exp ((u : ℂ) * (p - 1 / 2))‖ ≤ 2 := by
  simp only [exp_centered_eq, hp, hq, sub_self, mul_zero, Real.exp_zero,
    Complex.ofReal_one, mul_one]
  calc
    _ ≤ ‖phase u q.im‖ + ‖phase u p.im‖ := norm_sub_le _ _
    _ = 2 := by rw [phase_norm, phase_norm]; norm_num

/-- Every Selberg right-strip count with abscissa strictly above the critical
line gives zero weight to both the removed occurrence and the inserted one. -/
theorem right_strip_critical_move {p q : ℂ} (hp : p.re = 1 / 2) (hq : q.re = 1 / 2)
    {σ : ℝ} (hσ : 1 / 2 < σ) :
    (if σ ≤ p.re then 1 else 0 : ℕ) = 0 ∧ (if σ ≤ q.re then 1 else 0 : ℕ) = 0 := by
  simp only [hp, hq, if_neg (not_le.mpr hσ), and_self]

end RiemannResearch.Analysis.ActualZeroOrdinate
