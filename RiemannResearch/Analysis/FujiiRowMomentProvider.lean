import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.ActualMontgomeryExceptionalPairs
import RiemannResearch.Analysis.SelbergShortWindowFourthMoment
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Actual Cauchy row moments from translated count moments

This is the real-variable part of Lamzouri, *The distribution of small gaps
between zeros of the Riemann zeta function*, Lemma 2.3 and (2.3)–(2.6).
Use bins of physical length 1/log T and windows of twice that length.
The input for row power q is a single translated count moment of order q+1.
All occurrence labels, including equal heights, remain in the sums.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualMontgomeryExceptionalPairs
open ActualZeroOrdinate ActualZeroWindowVariance OrdinateWindowVariance
open MontgomeryExceptionalPairs MicroscopicRankCover MontgomeryPositiveGap

private def latticeWeight (n : ℤ) : ℝ :=
  (if n = 0 then 1 else 0) + 1 / (n : ℝ)^2

private theorem latticeWeight_nonneg (n : ℤ) : 0 ≤ latticeWeight n := by
  unfold latticeWeight
  split_ifs <;> positivity

private theorem latticeWeight_summable : Summable latticeWeight := by
  have h : Summable (fun n : ℤ => if n = 0 then (1:ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by
      intro n hn
      have hne : n ≠ 0 := by simpa using hn
      simp [hne])
  exact h.add (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2))

private def latticeConstant : ℝ := 1 + ∑' n : ℤ, latticeWeight n

private theorem one_le_latticeConstant : 1 ≤ latticeConstant :=
  le_add_of_nonneg_right (tsum_nonneg latticeWeight_nonneg)

private theorem lattice_sum_le (B : Finset ℤ) (f : ℤ → ℤ) (hf : Function.Injective f) :
    (∑ b ∈ B, latticeWeight (f b)) ≤ latticeConstant := by
  classical
  calc
    _ = ∑ n ∈ B.image f, latticeWeight n :=
      (Finset.sum_image (fun _ _ _ _ he => hf he)).symm
    _ ≤ ∑' n, latticeWeight n :=
      latticeWeight_summable.sum_le_tsum _ (fun n _ => latticeWeight_nonneg n)
    _ ≤ latticeConstant := le_add_of_nonneg_left zero_le_one

private theorem cauchy_le_lattice (x y : ℝ) :
    1/(1+(x-y)^2) ≤ 3*latticeWeight (⌊x⌋-⌊y⌋) := by
  have hx := Int.floor_le x
  have hx' := Int.lt_floor_add_one x
  have hy := Int.floor_le y
  have hy' := Int.lt_floor_add_one y
  let d := ((⌊x⌋ : ℤ) : ℝ) - ((⌊y⌋ : ℤ) : ℝ)
  have hd₁ : 0 ≤ 1+(x-y)-d := by dsimp [d]; linarith
  have hd₂ : 0 ≤ 1-(x-y)+d := by dsimp [d]; linarith
  have hsq : d^2 ≤ 3*(1+(x-y)^2) := by
    nlinarith [mul_nonneg hd₁ hd₂, sq_nonneg (d-2*(x-y)), sq_nonneg (x-y)]
  by_cases hz : ⌊x⌋-⌊y⌋ = 0
  · have hzero : latticeWeight (⌊x⌋-⌊y⌋) = 1 := by simp [hz,latticeWeight]
    rw [hzero,mul_one]
    apply (div_le_iff₀ (by positivity : 0 < 1+(x-y)^2)).mpr
    nlinarith [sq_nonneg (x-y)]
  · have hd : d ≠ 0 := by
      change ((⌊x⌋ : ℤ) : ℝ) - ((⌊y⌋ : ℤ) : ℝ) ≠ 0
      exact_mod_cast hz
    simp only [latticeWeight, if_neg hz, zero_add, Int.cast_sub]
    change 1 / (1+(x-y)^2) ≤ 3 * (1 / d^2)
    rw [← mul_div_assoc, mul_one]
    exact (div_le_div_iff₀ (by positivity) (sq_pos_of_ne_zero hd)).mpr (by simpa using hsq)

private theorem normalized_lattice_jensen (B : Finset ℤ) (a : ℤ) (n : ℤ → ℝ)
    (hn : ∀ b, 0 ≤ n b) (p : ℕ) :
    ((∑ b ∈ B, latticeWeight (a-b)*n b) / latticeConstant) ^ (p+1) ≤
      ∑ b ∈ B, latticeWeight (a-b)*(n b)^(p+1) := by
  have hW : 0 < latticeConstant := zero_lt_one.trans_le one_le_latticeConstant
  let w := fun b : ℤ => latticeWeight (a-b) / latticeConstant
  have hw b : 0 ≤ w b := div_nonneg (latticeWeight_nonneg _) hW.le
  have hws : ∑ b ∈ B, w b ≤ 1 := by
    change (∑ b ∈ B, latticeWeight (a-b)/latticeConstant) ≤ 1
    rw [← Finset.sum_div, div_le_one hW]
    exact lattice_sum_le B _ (fun b c he => by omega)
  have hcv : ConvexOn ℝ (Ici (0:ℝ)) (fun u : ℝ => u^(p+1)) := by
    simpa only [Real.rpow_natCast] using
      (convexOn_rpow (p := ((p+1 : ℕ) : ℝ)) (by exact_mod_cast Nat.le_add_left 1 p))
  have hJ := hcv.map_add_sum_le (t := B) (w := w) (p := n)
    (v := 1 - ∑ b ∈ B, w b) (q := (0:ℝ)) (fun i _ => hw i) (by ring)
    (fun i _ => hn i) (sub_nonneg.mpr hws) (by simp)
  simp only [smul_eq_mul, mul_zero, zero_add, zero_pow (Nat.succ_ne_zero _)] at hJ
  have hsum : (∑ b ∈ B, latticeWeight (a-b)*n b) / latticeConstant =
      ∑ b ∈ B, w b * n b := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [w]
    ring
  rw [hsum]
  refine hJ.trans (Finset.sum_le_sum fun b _ => ?_)
  exact mul_le_mul_of_nonneg_right
    (div_le_self (latticeWeight_nonneg _) one_le_latticeConstant)
    (pow_nonneg (hn _) _)

private def binMass {ι : Type*} [Fintype ι] (b : ι → ℤ) (k : ℤ) : ℝ :=
  ∑ i, if b i = k then 1 else 0

private theorem binMass_nonneg {ι : Type*} [Fintype ι] (b : ι → ℤ) (k : ℤ) :
    0 ≤ binMass b k := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs <;> norm_num

private theorem binMass_sum {ι : Type*} [Fintype ι] (b : ι → ℤ) (g : ℤ → ℝ) :
    ∑ k ∈ Finset.univ.image b, binMass b k * g k = ∑ i, g (b i) := by
  classical
  simp only [binMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i))]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]

private theorem bin_cross_le (B : Finset ℤ) (n : ℤ → ℝ) (hn : ∀ b, 0 ≤ n b) (p : ℕ) :
    (∑ a ∈ B, n a * ∑ b ∈ B, latticeWeight (a-b) * n b^(p+1)) ≤
      2 * latticeConstant * ∑ a ∈ B, n a^(p+2) := by
  have hcross (a b : ℤ) : n a * n b^(p+1) ≤ n a^(p+2) + n b^(p+2) := by
    by_cases h : n a ≤ n b
    · calc
        _ ≤ n b * n b^(p+1) := mul_le_mul_of_nonneg_right h (pow_nonneg (hn _) _)
        _ = n b^(p+2) := by ring
        _ ≤ _ := le_add_of_nonneg_left (pow_nonneg (hn _) _)
    · calc
        _ ≤ n a * n a^(p+1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn _) (le_of_not_ge h) _) (hn _)
        _ = n a^(p+2) := by ring
        _ ≤ _ := le_add_of_nonneg_right (pow_nonneg (hn _) _)
  have hA : (∑ a ∈ B, ∑ b ∈ B, latticeWeight (a-b)*n a^(p+2)) ≤
      latticeConstant * ∑ a ∈ B, n a^(p+2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (lattice_sum_le B _ (fun b k he => by omega)) (pow_nonneg (hn _) _)
  have hB : (∑ a ∈ B, ∑ b ∈ B, latticeWeight (a-b)*n b^(p+2)) ≤
      latticeConstant * ∑ b ∈ B, n b^(p+2) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (lattice_sum_le B _ (fun a k he => by omega)) (pow_nonneg (hn _) _)
  calc
    _ ≤ ∑ a ∈ B, ∑ b ∈ B, (latticeWeight (a-b)*n a^(p+2) +
        latticeWeight (a-b)*n b^(p+2)) := by
      apply Finset.sum_le_sum
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro b _
      have hh := mul_le_mul_of_nonneg_left (hcross a b) (latticeWeight_nonneg (a-b))
      linarith only [hh]
    _ ≤ _ := by simp only [Finset.sum_add_distrib]; linarith only [hA,hB]

/-- Finite bin estimate. Each occurrence remains a separate row. -/
private theorem lattice_row_bound {ι : Type*} [Fintype ι] (z : ι → ℝ) (p : ℕ) :
    (∑ i, (∑ j, 1 / (1+(z i-z j)^2))^(p+1)) ≤
      (3*latticeConstant)^(p+1)*(2*latticeConstant) *
        ∑ a ∈ Finset.univ.image (fun i => ⌊z i⌋),
          binMass (fun i => ⌊z i⌋) a ^ (p+2) := by
  classical
  let b := fun i => ⌊z i⌋
  let B := Finset.univ.image b
  let n := binMass b
  let W := latticeConstant
  let u := fun a => ∑ k ∈ B, latticeWeight (a-k)*n k
  let v := fun a => ∑ k ∈ B, latticeWeight (a-k)*(n k)^(p+1)
  have hW : 0 < W := zero_lt_one.trans_le one_le_latticeConstant
  have hu a : u a / W * W = u a := div_mul_cancel₀ _ hW.ne'
  have hrow (i : ι) : (∑ j, 1 / (1+(z i-z j)^2)) ≤ 3 * u (b i) := by
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
      (fun j _ => cauchy_le_lattice (z i) (z j))
    apply hle.trans_eq
    rw [← Finset.mul_sum]
    congr 1
    rw [← binMass_sum b (fun k => latticeWeight (b i-k))]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  have hpow (i : ι) :
      (∑ j, 1/(1+(z i-z j)^2))^(p+1) ≤ (3*W)^(p+1)*v (b i) := by
    have H := normalized_lattice_jensen B (b i) n (binMass_nonneg b) p
    calc
      _ ≤ (3*u (b i))^(p+1) :=
        pow_le_pow_left₀ (Finset.sum_nonneg (fun j _ => by positivity)) (hrow i) _
      _ = (3*W)^(p+1)*(u (b i)/W)^(p+1) := by rw [← mul_pow]; congr 1; field_simp [hW.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left H (by positivity)
  calc
    _ ≤ ∑ i, (3*W)^(p+1)*v (b i) := Finset.sum_le_sum (fun i _ => hpow i)
    _ = (3*W)^(p+1) * (∑ a ∈ B, n a * v a) := by rw [← Finset.mul_sum, binMass_sum b v]
    _ ≤ (3*W)^(p+1) * (2*W*∑ a ∈ B, n a^(p+2)) :=
      mul_le_mul_of_nonneg_left (bin_cross_le B n (binMass_nonneg b) p) (by positivity)
    _ = _ := by dsimp only [b,B,n,W]; ring

/-- Each occupied bin lies in the translated double-width window for every
starting point in the preceding bin. These starting intervals are disjoint. -/
private theorem bin_moment_integral_bound {T L : ℝ} (hL : 0 < L)
    (hfirst : ∀ i : Copies T, 2/L ≤ i.1.1.im) (p : ℕ) :
    (∑ a ∈ Finset.univ.image (fun i : Copies T => ⌊i.1.1.im*L⌋),
      binMass (fun i : Copies T => ⌊i.1.1.im*L⌋) a^(p+2)) ≤
      L * (∫ t : ℝ, (actualWindowCount T (2/L) t)^(p+2)) := by
  classical
  let b := fun i : Copies T => ⌊i.1.1.im*L⌋
  let B := Finset.univ.image b
  let n := binMass b
  let cell := fun (a : ℤ) => pulse (((a:ℝ)-1)/L) ((a:ℝ)/L)
  have hc (a : ℤ) : (∫ t : ℝ, cell a t) = 1/L := by
    dsimp only [cell]
    rw [integral_pulse, show (a:ℝ)/L - ((a:ℝ)-1)/L = 1/L by ring]
    exact max_eq_left (by positivity)
  have hi (a : ℤ) : Integrable (fun t => (n a)^(p+2)*cell a t) :=
    (pulse_integrable _ _).const_mul _
  have hintegral : (∫ t : ℝ, ∑ a ∈ B, (n a)^(p+2)*cell a t) =
      (∑ a ∈ B, (n a)^(p+2)) / L := by
    rw [integral_finsetSum B (fun a _ => hi a), Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    rw [integral_const_mul, hc]
    ring
  have his (a : ℤ) (t : ℝ) :
      t ∈ Ioc (((a:ℝ)-1)/L) ((a:ℝ)/L) ↔ ⌈t*L⌉ = a := by
    rw [Int.ceil_eq_iff]
    exact and_congr (div_lt_iff₀ hL) (le_div_iff₀ hL)
  have hdom (t : ℝ) : (∑ a ∈ B, (n a)^(p+2)*cell a t) ≤
      (actualWindowCount T (2/L) t)^(p+2) := by
    let k := ⌈t*L⌉
    have hz (a : ℤ) (hne : a ≠ k) : cell a t = 0 := by
      have hmem : t ∉ Ioc (((a:ℝ)-1)/L) ((a:ℝ)/L) := fun h => hne ((his a t).mp h).symm
      exact indicator_of_notMem hmem _
    by_cases hk : k ∈ B
    · rw [Finset.sum_eq_single_of_mem k hk (fun a _ hne => by rw [hz a hne,mul_zero])]
      have hcell := (his k t).mpr rfl
      have hone : cell k t = 1 := indicator_of_mem hcell _
      rw [hone,mul_one]
      apply pow_le_pow_left₀ (binMass_nonneg b k) _ (p+2)
      change (∑ i : Copies T, if b i = k then 1 else 0) ≤
        ∑ i : Copies T, windowPulse T (2/L) i.1.1.im t
      apply Finset.sum_le_sum
      intro i _
      by_cases hbi : b i = k
      · have hfloor := Int.floor_le (i.1.1.im*L)
        have hfloor' := Int.lt_floor_add_one (i.1.1.im*L)
        change (b i : ℝ) ≤ i.1.1.im*L at hfloor
        change i.1.1.im*L < (b i : ℝ)+1 at hfloor'
        rw [hbi] at hfloor hfloor'
        have htlow := (div_lt_iff₀ hL).mp hcell.1
        have hthi := (le_div_iff₀ hL).mp hcell.2
        have hfi := (div_le_iff₀ hL).mp (hfirst i)
        have htL : 0 < t*L := by linarith
        have h0 : 0 < t := (mul_pos_iff_of_pos_right hL).mp htL
        have hxy : i.1.1.im - 2/L < t := by
          have h : (i.1.1.im - t)*L < 2 := by nlinarith only [htlow,hfloor']
          linarith only [(lt_div_iff₀ hL).mpr h]
        have htx : t ≤ i.1.1.im := (le_div_iff₀ hL).mpr (hthi.trans hfloor) |>.trans_eq
          (mul_div_cancel_right₀ _ hL.ne')
        have htT : i.1.1.im ≤ T := (mem_cutoff.mp i.1.2).2.2
        have hwin : t ∈ Ioc (max 0 (i.1.1.im-2/L)) (min T i.1.1.im) :=
          ⟨max_lt h0 hxy, le_min (htx.trans htT) htx⟩
        simp [hbi,windowPulse,pulse,indicator_of_mem hwin]
      · simp only [if_neg hbi]
        unfold windowPulse pulse
        by_cases hm : t ∈ Ioc (max 0 (i.1.1.im-2/L)) (min T i.1.1.im) <;> simp [hm]
    · rw [Finset.sum_eq_zero (fun a ha => by
          rw [hz a (fun he => hk (he ▸ ha)),mul_zero])]
      exact pow_nonneg (actual_window_nonneg _ _ _) _
  have h := integral_mono (integrable_finsetSum B (fun a _ => hi a))
    (actual_window_pow_add_two_integrable T (2/L) p) hdom
  rw [hintegral] at h
  exact ((div_le_iff₀ hL).mp h).trans_eq (mul_comm _ _)

/-- The fixed unfolded width 1/π and the translated count moment of order
p+2 control the actual Cauchy row moment of order p+1. -/
theorem microscopic_rowMoment_of_windowMoment (p : ℕ)
    (hwin : BoundedRankWindowMoment (1 / Real.pi) p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      (∑ i : Copies T, (Ncount 0 T : ℝ)⁻¹ *
        (rowMass Finset.univ (gapWeight T) i)^(p+1)) ≤ C := by
  obtain ⟨V,hV,hW⟩ := hwin
  obtain ⟨A,hA,_,hbase⟩ := exists_empty_lower_landau_cutoff
  let U := (3*latticeConstant)^(p+1)*(2*latticeConstant)
  have hK : 0 < latticeConstant := zero_lt_one.trans_le one_le_latticeConstant
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  refine ⟨16*Real.pi*U*V,by positivity,?_⟩
  filter_upwards [hW,eventually_count_ge_log,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2/A)] with T hW hN hT hf
  let L := Real.log T
  let N : ℝ := Ncount 0 T
  have hL : 0 < L := Real.log_pos hT
  have hpos : 0 < T := zero_lt_one.trans hT
  have hcut : 2/L ≤ A :=
    (div_le_iff₀ hL).mpr (((div_le_iff₀ hA).mp hf).trans_eq (mul_comm _ _))
  have hfloor := PrimeCountingWindow.width_below_copies (T := T) hbase hcut
  have H := bin_moment_integral_bound hL hfloor p
  have J := lattice_row_bound (fun i : Copies T => i.1.1.im*L) p
  have hwidth : (1 / Real.pi)/(Real.log T/(2*Real.pi)) = 2/L := by
    dsimp only [L]
    field_simp [Real.pi_ne_zero,hL.ne']
  change (∫ t : ℝ, (actualWindowCount T _ t)^(p+2))/T ≤ V at hW
  rw [hwidth] at hW
  have hraw := (div_le_iff₀ hpos).mp hW
  have hNL : 0 < (1/(16*Real.pi))*T*L := by positivity
  have hNp : 0 < N := hNL.trans_le hN
  have hTL : T*L ≤ (16*Real.pi)*N := by
    have he : (16*Real.pi)*((1/(16*Real.pi))*T*L) = T*L := by field_simp
    rw [← he]
    exact mul_le_mul_of_nonneg_left hN (by positivity)
  have hsum : (∑ i : Copies T, rowMass Finset.univ (gapWeight T) i ^ (p+1)) ≤
      (16*Real.pi*U*V)*N := by
    have hident (i j : Copies T) : gapWeight T i j =
        1/(1+(i.1.1.im*L-j.1.1.im*L)^2) := by unfold gapWeight; dsimp only [L]; ring
    simp only [rowMass,hident]
    calc
      _ ≤ _ := J
      _ ≤ U*(L*(∫ t : ℝ, (actualWindowCount T (2/L) t)^(p+2))) :=
        mul_le_mul_of_nonneg_left H hU
      _ ≤ U*(L*(V*T)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hraw hL.le) hU
      _ = (U*V)*(T*L) := by ring
      _ ≤ (U*V)*((16*Real.pi)*N) := mul_le_mul_of_nonneg_left hTL (mul_nonneg hU hV)
      _ = _ := by ring
  rw [← Finset.mul_sum]
  change N⁻¹ * _ ≤ _
  calc
    _ ≤ N⁻¹*((16*Real.pi*U*V)*N) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNp.le)
    _ = _ := by field_simp [hNp.ne']

/-- All integer microscopic row moments follow from count moments at a
single unfolded width. The remaining hypothesis is the translated count estimate. -/
theorem fujiiMicroscopicRowMoments_of_fixedWidth
    (h : ∀ p : ℕ, BoundedRankWindowMoment (1 / Real.pi) p) :
    FujiiMicroscopicRowMoments := by
  intro k hk
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact microscopic_rowMoment_of_windowMoment p (h p)

/-- Selberg's unshifted fourth approximation moment controls all three
positive integer microscopic row moments up to cubic order. -/
theorem microscopic_rowMoments_through_three_of_selberg
    (hs : UnshiftedSelbergFourthMoment) {q : ℕ} (_hq : 1 ≤ q) (hq' : q ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      (∑ i : Copies T, (Ncount 0 T : ℝ)⁻¹ *
        (rowMass Finset.univ (gapWeight T) i)^q) ≤ C := by
  obtain ⟨C,hC,hcub⟩ := microscopic_rowMoment_of_windowMoment 2
    (boundedRankWindowMoment_of_unshifted_fourth (r := 1/Real.pi) (by positivity) hs)
  refine ⟨C,hC, hcub.mono fun T h => ?_⟩
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_gap_row T i) hq') (by positivity)

/--
info: 'RiemannResearch.Analysis.ActualMontgomeryExceptionalPairs.fujiiMicroscopicRowMoments_of_fixedWidth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fujiiMicroscopicRowMoments_of_fixedWidth

/--
info: 'RiemannResearch.Analysis.ActualMontgomeryExceptionalPairs.microscopic_rowMoments_through_three_of_selberg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms microscopic_rowMoments_through_three_of_selberg

end RiemannResearch.Analysis.ActualMontgomeryExceptionalPairs
