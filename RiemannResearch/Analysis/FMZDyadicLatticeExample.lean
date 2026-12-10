import RiemannResearch.Analysis.FMZDyadicShells

/-! The one-prime shell example in §2 of `FMZ_Sobolev_Endpoint.md`, on the
same integer lattice and with the same strict Fourier tail used by FMZ. -/
noncomputable section
open Filter Function Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FMZDyadicShells
open RiemannResearch.Fourier FMZCriticalSobolev

private def rad (j : ℕ) : ℕ := 2^(j+1)
private abbrev ShellSite := Σ j : ℕ, Fin (rad j)
private abbrev Lattice := Fin 1 → ℤ
private def siteNumber (x : ShellSite) : ℕ := rad x.1 + x.2.val + 1
private def site (x : ShellSite) : Lattice := fun _ => (siteNumber x : ℤ)

private theorem rad_pos (j : ℕ) : 0 < rad j := by dsimp [rad]; positivity
private theorem rad_mono {j k : ℕ} (h : j ≤ k) : rad j ≤ rad k :=
  Nat.pow_le_pow_right (by decide) (by omega)
private theorem rad_sep {j k : ℕ} (h : j < k) : 2*rad j ≤ rad k := by
  calc
    2*rad j = rad (j+1) := by simp [rad, pow_succ, Nat.mul_comm]
    _ ≤ rad k := rad_mono h

private theorem site_bounds (x : ShellSite) :
    rad x.1 < siteNumber x ∧ siteNumber x ≤ 2*rad x.1 := by
  have h := x.2.isLt
  dsimp [siteNumber]
  omega

private theorem site_norm (x : ShellSite) : ‖site x‖ = (siteNumber x : ℝ) := by
  change ‖fun _ : Fin 1 => (siteNumber x : ℤ)‖ = (siteNumber x : ℝ)
  calc
    _ = ‖(siteNumber x : ℤ)‖ := pi_norm_const _
    _ = _ := by simp [Int.norm_eq_abs]

private theorem site_injective : Injective site := by
  rintro ⟨j, a⟩ ⟨k, b⟩ e
  have hn : siteNumber ⟨j,a⟩ = siteNumber ⟨k,b⟩ := by
    have he := congrFun e (0 : Fin 1)
    change (siteNumber ⟨j,a⟩ : ℤ) = (siteNumber ⟨k,b⟩ : ℤ) at he
    exact_mod_cast he
  have hd : j = k := by
    rcases lt_trichotomy j k with h|h|h
    · have hab : siteNumber ⟨j,a⟩ < siteNumber ⟨k,b⟩ :=
        ((site_bounds ⟨j,a⟩).2.trans (rad_sep h)).trans_lt (site_bounds ⟨k,b⟩).1
      exact (hab.ne hn).elim
    · exact h
    · have hab : siteNumber ⟨k,b⟩ < siteNumber ⟨j,a⟩ :=
        ((site_bounds ⟨k,b⟩).2.trans (rad_sep h)).trans_lt (site_bounds ⟨j,a⟩).1
      exact (hab.ne hn.symm).elim
  subst k
  dsimp [siteNumber] at hn
  have hab : a = b := Fin.ext (by omega)
  subst b
  rfl

private def amp (j : ℕ) : ℝ := 1 / (((j : ℝ) + 1) * (rad j : ℝ)^2)
private theorem amp_nonneg (j : ℕ) : 0 ≤ amp j := by dsimp [amp]; positivity

/-- Positive integers in `(2^m,2^(m+1)]` receive coefficient `1/(m·2^(2m))`,
for `m ≥ 1`. All remaining lattice coefficients vanish. -/
def dyadicTest : (Fin 1 → ℤ) → ℂ :=
  Function.extend site (fun x => ((amp x.1 : ℝ) : ℂ)) 0

private theorem coeff_norm_on (x : ShellSite) : ‖dyadicTest (site x)‖ = amp x.1 := by
  rw [dyadicTest, site_injective.extend_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (amp_nonneg _)]

private theorem coeff_off {k : Lattice} (hk : k ∉ range site) : dyadicTest k = 0 :=
  Function.extend_apply' _ _ _ hk

theorem dyadicTest_zero_of_nonpos {k : Fin 1 → ℤ} (hk : k 0 ≤ 0) : dyadicTest k = 0 := by
  apply coeff_off
  rintro ⟨x, rfl⟩
  have h : 0 < siteNumber x := (Nat.zero_le _).trans_lt (site_bounds x).1
  change (siteNumber x : ℤ) ≤ 0 at hk
  exact (not_le_of_gt (show (0 : ℤ) < (siteNumber x : ℤ) by exact_mod_cast h)) hk

theorem dyadicTest_star (k : Fin 1 → ℤ) : star (dyadicTest k) = dyadicTest k := by
  by_cases hk : k ∈ range site
  · obtain ⟨x,rfl⟩ := hk
    rw [dyadicTest, site_injective.extend_apply]
    simp
  · simp [coeff_off hk]

theorem dyadicTest_energy : Summable (energy dyadicTest) := by
  apply (site_injective.summable_iff (f := energy dyadicTest) (fun k hk => by
    simp [energy, coeff_off hk])).1
  apply (summable_sigma_of_nonneg (fun x => by dsimp [Function.comp, energy]; positivity)).2
  constructor
  · exact fun _ => (hasSum_fintype _).summable
  · apply (summable_box_bound 1).of_norm_bounded
    intro j
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun i => by
      dsimp [Function.comp, energy]; positivity), tsum_fintype]
    have hr : 0 < (rad j : ℝ) := by exact_mod_cast rad_pos j
    have hR : 1 ≤ (rad j : ℝ) := by exact_mod_cast rad_pos j
    calc
      _ ≤ ∑ _i : Fin (rad j), (amp j)^2 * (3*(rad j : ℝ))^3 := by
        apply Finset.sum_le_sum
        intro i _
        change ‖dyadicTest (site ⟨j,i⟩)‖^2 * (1 + ‖site ⟨j,i⟩‖)^3 ≤ _
        rw [coeff_norm_on, site_norm]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        have H : (siteNumber ⟨j,i⟩ : ℝ) ≤ 2*(rad j : ℝ) := by exact_mod_cast (site_bounds ⟨j,i⟩).2
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = (3 : ℝ)^(1+2) / ((j : ℝ)+1)^2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, amp]
        have hj : (j : ℝ)+1 ≠ 0 := by positivity
        field_simp

private theorem shell_cutoff {j : ℕ} (x : ShellSite) :
    rad j < siteNumber x ↔ j ≤ x.1 := by
  constructor
  · intro hx
    by_contra! h
    exact (not_lt_of_ge ((site_bounds x).2.trans (rad_sep h))) hx
  · intro h
    exact (rad_mono h).trans_lt (site_bounds x).1

theorem dyadicTest_tail {c : ℝ} (hc : 0 < c) (j : ℕ) :
    modeTail dyadicTest (fun k => c*‖k‖) (c*2^(j+1)) = tailMass j := by
  let G := fun k : Lattice => if c*(rad j : ℝ) < c*‖k‖ then ‖dyadicTest k‖ else 0
  have hG : Summable G := modeTail_summable (summable_norm_of_energy dyadicTest_energy) _ _
  have hoff (k : Lattice) (hk : k ∉ range site) : G k = 0 := by simp [G, coeff_off hk]
  have hs : Summable (G ∘ site) := (site_injective.summable_iff hoff).2 hG
  have hrow (i : ℕ) : (∑' y : Fin (rad i), (G ∘ site) ⟨i, y⟩) =
      if j ≤ i then shellMass i else 0 := by
    have hpoint (y : Fin (rad i)) : (G ∘ site) ⟨i, y⟩ = if j ≤ i then amp i else 0 := by
      simp only [Function.comp_apply, G, site_norm, coeff_norm_on, mul_lt_mul_iff_right₀ hc,
        Nat.cast_lt, shell_cutoff]
    simp_rw [hpoint]
    rw [tsum_fintype]
    split_ifs with h
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, amp, shellMass]
      have hr : (rad i : ℝ) ≠ 0 := by exact_mod_cast (rad_pos i).ne'
      have he : (rad i : ℝ) = (2 : ℝ)^(i+1) := by simp [rad]
      rw [← he]
      have hi : (i : ℝ)+1 ≠ 0 := by positivity
      field_simp
    · simp
  have hsum : Summable (fun i : ℕ => if j ≤ i then shellMass i else 0) := by
    exact hs.sigma.congr hrow
  change (∑' k, if c * 2^(j+1) < c*‖k‖ then ‖dyadicTest k‖ else 0) = _
  have he : (2:ℝ)^(j+1) = (rad j : ℝ) := by simp [rad]
  rw [he]
  change ∑' k, G k = _
  rw [← site_injective.tsum_eq (support_subset_iff'.2 hoff)]
  change (∑' x, (G ∘ site) x) = _
  rw [hs.tsum_sigma]
  simp_rw [hrow]
  rw [← hsum.sum_add_tsum_nat_add j]
  have hp : (∑ i ∈ Finset.range j, if j ≤ i then shellMass i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => if_neg (not_le.mpr (Finset.mem_range.mp hi))
  simp [hp, tailMass, Nat.add_comm]

/-- Full one-prime sharpness witness at the critical energy exponent. -/
theorem dyadicTest_logarithmic_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun j : ℕ => c*2^(j+1) * Real.log (2*c*2^(j+1)) *
      modeTail dyadicTest (fun k => c*‖k‖) (c*2^(j+1)))
      atTop (𝓝 (2*c*Real.log 2)) := by
  simpa only [dyadicTest_tail hc] using (logarithmic_tail_tendsto hc)

end RiemannResearch.Analysis.FMZDyadicShells
