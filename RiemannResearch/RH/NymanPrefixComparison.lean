import RiemannResearch.RH.NymanPeriodCertificates

/-! # Certified comparisons from finite reciprocal periods -/

noncomputable section
open Set
namespace RiemannResearch.RH.Burnol.ContinuousNyman

/-- The finite interval from a reciprocal prefix to its certified upper endpoint
contains the actual squared error, independently of coefficient size. -/
theorem rationalTrial_prefix_enclosure {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (c : ι → ℂ) (Q n : ℕ) (hQ : 3 ≤ Q)
    (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) :
    ‖unitVector - ∑ i ∈ S, c i • generator (a i)‖ ^ 2 ∈
      Icc (periodLoss S a c (n*Q))
        (periodLoss S a c (n*Q) + 2 * periodLoss S a c Q / (n+1)) := by
  refine ⟨periodLoss_le_full_error S a c (n*Q), ?_⟩
  simpa only [periodLoss, Nat.cast_mul] using rationalTrial_prefix_upper S a c Q n hQ hp

/-- Every strict comparison between two rational trials can be certified by
finite reciprocal prefixes. The periods and both dictionaries may differ. -/
theorem rationalTrial_lt_iff_prefix {ι κ : Type*} (S : Finset ι) (a : ι → ℝ) (c : ι → ℂ)
    (T : Finset κ) (b : κ → ℝ) (f : κ → ℂ) (Q R : ℕ) (hQ : 3 ≤ Q) (hR : 3 ≤ R)
    (hp : ∀ i ∈ S, ∃ z : ℤ, a i * Q = z) (hr : ∀ i ∈ T, ∃ z : ℤ, b i * R = z) :
    ‖unitVector - ∑ i ∈ S, c i • generator (a i)‖ ^ 2 <
      ‖unitVector - ∑ i ∈ T, f i • generator (b i)‖ ^ 2 ↔
    ∃ n : ℕ, periodLoss S a c (n*Q) + 2 * periodLoss S a c Q / (n+1) <
      periodLoss T b f (n*R) := by
  let E := ‖unitVector - ∑ i ∈ S, c i • generator (a i)‖ ^ 2
  let F := ‖unitVector - ∑ i ∈ T, f i • generator (b i)‖ ^ 2
  change E < F ↔ _
  constructor
  · intro h
    have hg : 0 < F - E := sub_pos.mpr h
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 * periodLoss S a c Q + 2 * periodLoss T b f R) / (F-E))
    have hn' := (div_lt_iff₀ hg).mp hn
    have hd : (0 : ℝ) < n + 1 := by positivity
    have hsum : (2 * periodLoss S a c Q + 2 * periodLoss T b f R) / (n+1) < F-E := by
      apply (div_lt_iff₀ hd).mpr
      nlinarith only [hg, hn']
    rw [add_div] at hsum
    have h₁ : periodLoss S a c (n*Q) ≤ E := (rationalTrial_prefix_enclosure S a c Q n hQ hp).1
    have h₂ : F ≤ _ := (rationalTrial_prefix_enclosure T b f R n hR hr).2
    exact ⟨n, by linarith only [hsum, h₁, h₂]⟩
  · rintro ⟨n, hn⟩
    exact lt_of_le_of_lt (rationalTrial_prefix_enclosure S a c Q n hQ hp).2
      (lt_of_lt_of_le hn (rationalTrial_prefix_enclosure T b f R n hR hr).1)

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.rationalTrial_prefix_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rationalTrial_prefix_enclosure

/--
info: 'RiemannResearch.RH.Burnol.ContinuousNyman.rationalTrial_lt_iff_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rationalTrial_lt_iff_prefix

end RiemannResearch.RH.Burnol.ContinuousNyman
