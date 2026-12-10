import RiemannResearch.Analysis.InterlacingPhase

/-!
# The signed deficit of a Fourier minor

The median of the nodes minimizes the sum of absolute deviations.
Section 3 of `PRIME_ORDINATE_GRAM_CURVATURE.md` uses the resulting sharp
diameter factor before integrating the squared minors.
-/
noncomputable section
open Matrix Finset Set
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature

theorem exists_center_sum_abs_le {n : ℕ} (u : Fin n → ℝ) {l h : ℝ}
    (hu : ∀ i, u i ∈ Set.Icc l (l+h)) :
    ∃ a : ℝ, ∑ i, |u i-a| ≤ (n/2 : ℕ)*h := by
  classical
  cases n with
  | zero => exact ⟨0,by simp⟩
  | succ n =>
    let k := n+1
    let m : Fin k := ⟨k/2, by dsimp [k]; omega⟩
    let σ := Tuple.sort u
    let v := u ∘ σ
    let a := v m
    have hv : Monotone v := Tuple.monotone_sort u
    have hvb (j : Fin k) : v j ∈ Set.Icc l (l+h) := hu (σ j)
    have hl : 0 ≤ a-l := sub_nonneg.mpr (hvb m).1
    have hh : 0 ≤ l+h-a := sub_nonneg.mpr (hvb m).2
    have point (i : Fin k) : |v i-a| ≤
        (if i < m then a-l else 0) + (if m < i then l+h-a else 0) := by
      rcases lt_trichotomy i m with hi | rfl | hi
      · rw [if_pos hi, if_neg hi.not_gt, add_zero, abs_of_nonpos (sub_nonpos.mpr (hv hi.le))]
        dsimp only [a]
        linarith only [(hvb i).1]
      · simp [a]
      · rw [if_neg hi.not_gt, if_pos hi, zero_add, abs_of_nonneg (sub_nonneg.mpr (hv hi.le))]
        dsimp only [a]
        linarith only [(hvb i).2]
    have counts : ((Finset.Ioi m).card : ℝ) ≤ (k/2:ℕ) := by
      rw [Fin.card_Ioi]
      exact_mod_cast (show k-1-m.val ≤ k/2 by dsimp [m,k]; omega)
    refine ⟨a,?_⟩
    calc
      ∑ i, |u i-a| = ∑ i : Fin k, |v i-a| := (Equiv.sum_comp σ (fun t ↦ |u t-a|)).symm
      _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ point i)
      _ = ((Finset.Iio m).card:ℝ)*(a-l) + ((Finset.Ioi m).card:ℝ)*(l+h-a) := by
        rw [Finset.sum_add_distrib]
        have h₁ : univ.filter (fun i : Fin k ↦ i < m) = Finset.Iio m := by ext; simp
        have h₂ : univ.filter (fun i : Fin k ↦ m < i) = Finset.Ioi m := by ext; simp
        rw [← Finset.sum_filter, ← Finset.sum_filter, h₁, h₂]
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k/2:ℕ)*(a-l) + (k/2:ℕ)*(l+h-a) := by
        rw [Fin.card_Iio]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right counts hh)
      _ = _ := by dsimp only [k]; ring

/-- The squared magnitude of the complete-coalescence minor for these very frequencies. -/
def coalescentMinor {n : ℕ} (c : ℝ) (x u : Fin n → ℝ) : ℝ :=
  ‖alternantScale c u‖^2 * (dividedAlternant x)^2

private theorem fourier_minor_sorted {n : ℕ} (x u : Fin n → ℝ) (hx : Monotone x)
    {w : ℝ} (hw : 0 ≤ w) (hx' : ∀ i, |x i| ≤ w / 2) {l h : ℝ} (hh : 0 ≤ h) (hu : ∀ i, u i ∈ Set.Icc l (l+h)) :
    coalescentMinor (2*Real.pi) x u - ‖fourierAlternant (2*Real.pi) x u‖^2 ∈
      Set.Icc 0 (coalescentMinor (2*Real.pi) x u * min 1 (Real.pi^2*((n/2:ℕ):ℝ)^2*h^2*w^2 : ℝ)) := by
  classical
  let c := 2*Real.pi
  by_cases hi : Function.Injective u
  · obtain ⟨a,ha⟩ := exists_center_sum_abs_le u hu
    let v := fun j ↦ u j-a
    have hv : Function.Injective v := fun i j hij ↦ hi (sub_left_inj.mp hij)
    have H := interlacing_phaseBound (c:=c) (by dsimp [c]; positivity) (show 0 ≤ w/2 by positivity)
      x v hx hx' hv
    have hr : |c| * (w/2)*(∑ j, |v j|) ≤ Real.pi*(n/2:ℕ)*h*w := by
      dsimp [c,v]
      rw [abs_of_pos (by positivity : 0 < 2*Real.pi)]
      nlinarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg Real.pi_pos.le hw)]
    have H' := (H.radius_mono (by positivity) hr).square_loss
    have hS : alternantScale c v = alternantScale c u := by simp [alternantScale,v]
    have hE : ‖fourierAlternant c x v‖ = ‖fourierAlternant c x u‖ := by
      simpa [v,sub_eq_add_neg,norm_mul] using congrArg norm (fourierAlternant_shift c x u (-a))
    rw [norm_div,hS,hE, div_pow] at H'
    have hne := norm_ne_zero_iff.mpr (alternantScale_ne_zero (c:=c) (by dsimp [c]; positivity) hi)
    let s := ‖alternantScale c u‖^2
    have hs : 0 < s := sq_pos_of_ne_zero hne
    have hid : coalescentMinor c x u - ‖fourierAlternant c x u‖^2 =
        s*((dividedAlternant x)^2 - ‖fourierAlternant c x u‖^2/s) := by
      unfold coalescentMinor
      dsimp [s]
      field_simp
    have hpow : (Real.pi*(n/2:ℕ)*h*w)^2 = Real.pi^2*((n/2:ℕ):ℝ)^2*h^2*w^2 := by ring
    rw [hpow] at H'
    change 0 ≤ coalescentMinor c x u - _ ∧ coalescentMinor c x u - _ ≤ _
    rw [hid]
    refine ⟨mul_nonneg hs.le H'.1, (mul_le_mul_of_nonneg_left H'.2 hs.le).trans_eq ?_⟩
    dsimp [coalescentMinor, s, c]
    push_cast
    ring
  · unfold Function.Injective at hi
    push Not at hi
    obtain ⟨i,j,hval,hij⟩ := hi
    have hE : fourierAlternant c x u = 0 := by
      apply Matrix.det_zero_of_column_eq hij
      intro t
      simp [hval]
    have hs : alternantScale c u = 0 := by
      rw [alternantScale, Matrix.det_vandermonde_eq_zero_iff.mpr ⟨i,j,hval,hij⟩]
      simp
    change coalescentMinor c x u - ‖fourierAlternant c x u‖^2 ∈ Set.Icc 0 (coalescentMinor c x u * _)
    simp [coalescentMinor,hs,hE]

private theorem fourier_minor_centered {n : ℕ} (x u : Fin n → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (hx : ∀ i, |x i| ≤ w/2)
    {l h : ℝ} (hh : 0 ≤ h) (hu : ∀ i, u i ∈ Set.Icc l (l+h)) :
    coalescentMinor (2*Real.pi) x u - ‖fourierAlternant (2*Real.pi) x u‖^2 ∈
      Set.Icc 0 (coalescentMinor (2*Real.pi) x u * min 1 (Real.pi^2*((n/2:ℕ):ℝ)^2*h^2*w^2)) := by
  classical
  let σ := Tuple.sort x
  let c := 2*Real.pi
  have H := fourier_minor_sorted (x ∘ σ) u (Tuple.monotone_sort x) hw (fun i ↦ hx _) hh hu
  have hE : fourierAlternant c (x ∘ σ) u = (Equiv.Perm.sign σ : ℤ) * fourierAlternant c x u :=
    Matrix.det_permute σ (Matrix.of fun i j ↦ wave c (u j) (x i))
  have hB : dividedAlternant (x ∘ σ) = (Equiv.Perm.sign σ : ℤ) * dividedAlternant x :=
    Matrix.det_permute σ (Matrix.of fun i (j : Fin n) ↦ (x i)^j.val/(j.val.factorial:ℝ))
  change coalescentMinor c (x ∘ σ) u - ‖fourierAlternant c (x ∘ σ) u‖^2 ∈ _ at H
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he <;>
    simpa [coalescentMinor, hE, hB, he, c, Nat.cast_pow] using H

theorem fourier_minor_signed_loss {n : ℕ} (x u : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1/2)
    {l h : ℝ} (hh : 0 ≤ h) (hu : ∀ i, u i ∈ Set.Icc l (l+h)) :
    coalescentMinor (2*Real.pi) x u - ‖fourierAlternant (2*Real.pi) x u‖^2 ∈
      Set.Icc 0 (coalescentMinor (2*Real.pi) x u * min 1 (Real.pi^2*((n/2:ℕ):ℝ)^2*h^2)) := by
  simpa using fourier_minor_centered x u (w := 1) zero_le_one hx hh hu

/-- Each frequency tuple retains its own squared span inside the integral
over minors. Either interval may have length zero. -/
theorem fourier_minor_two_diameters {n : ℕ} (x u : Fin n → ℝ) {a w l h : ℝ}
    (hw : 0 ≤ w) (hx : ∀ i, x i ∈ Set.Icc a (a + w))
    (hh : 0 ≤ h) (hu : ∀ i, u i ∈ Set.Icc l (l + h)) :
    coalescentMinor (2*Real.pi) x u - ‖fourierAlternant (2*Real.pi) x u‖^2 ∈
      Set.Icc 0 (coalescentMinor (2*Real.pi) x u * min 1 (Real.pi^2*((n/2:ℕ):ℝ)^2*h^2*w^2)) := by
  let c := 2 * Real.pi
  let b := a + w / 2
  let y i := x i - b
  have hy (i) : |y i| ≤ w / 2 := by
    dsimp [y, b]
    exact abs_le.mpr ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  have H := fourier_minor_centered y u hw hy hh hu
  have hbase : coalescentMinor c y u = coalescentMinor c x u := by
    simp only [coalescentMinor, dividedAlternant_eq, y, Matrix.det_vandermonde_sub]
  have hphase : ‖fourierAlternant c y u‖ = ‖fourierAlternant c x u‖ := by
    rw [fourierAlternant_swap c y u, fourierAlternant_swap c x u]
    simpa [y, sub_eq_add_neg, norm_mul] using congrArg norm (fourierAlternant_shift c u x (-b))
  change coalescentMinor c y u - ‖fourierAlternant c y u‖^2 ∈ _ at H
  rwa [hbase, hphase] at H

end RiemannResearch.Analysis.PrimeGramCurvature
