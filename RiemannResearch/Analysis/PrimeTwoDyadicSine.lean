/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GeometricDyadicSineError
import RiemannResearch.Analysis.PrimeTwoCollisionWindow
import RiemannResearch.Analysis.ConsecutiveOrdinateAiryTransfer

/-!
# The first prime of the passage array at two consecutive anchors

Use the relative phase at the prime two at adjacent contour ranks, with the
existing normalized Fejér kernel on its integer powers. At dyadic height
2^k a width (k+1)2^l gives the sinc square at dilation 2^l of the actual
unfolded gap, up to a nonnegative pointwise error at most 65/width².
This uses the unconditional eight-unit gap bound and linear chord bound
from PrimeTwoCollisionWindow. It requires no growing list of primes and
no lower bound on a positive gap. By contrast, at widths little-o of k+1
the mean of the same Fejér kernel tends to one. This includes the width
of the cubic passage Fourier box. Sources are GeometricDyadicSineError,
PurePrimePowerCollision, PrimeTwoCollisionWindow, and the cubic schedule
in ConsecutiveOrdinateAiryTransfer. The small signed trace required at
larger widths for density one remains an explicit arithmetic condition.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeTwoDyadicSine
open ActualZeroOrdinate ActualZeroCollisionCertificate ThreePrimeFirstGap AnchoredPrimeStopLoss
open GeometricPrimeGUERows ConsecutiveTwoPrimeCollision TwoPrimeCompactCollision

def physical (j : ℕ) : ℝ := contourOrdinate 1 (j+1) - contourOrdinate 1 j

theorem phase_pair (j : ℕ) :
    unitPhase 2 (physical j) =
      unitPhase 2 (ordinate (j+1)) * star (unitPhase 2 (ordinate j)) := by
  rw [physical, contourOrdinate_eq zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty,
    contourOrdinate_eq zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty,
    ConsecutiveTwoPrimeCollision.unitPhase_sub]

theorem physical_bounds (j : ℕ) : 0 ≤ physical j ∧ physical j ≤ 8 := by
  obtain ⟨T,hT,_⟩ := exists_cutoff_ordinate (j+1)
  have he : physical j = cutoffGap T j := by
    rw [physical, contourOrdinate_eq zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty,
      contourOrdinate_eq zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty,
      ordinate_eq_cutoff hT, ordinate_eq_cutoff ((Nat.lt_succ_self j).trans hT),cutoffGap]
  rw [he]
  exact ⟨cutoffGap_nonneg _ _, PurePrimePowerCollision.actual_gap_le_eight T hT⟩

private theorem phase (d : ℝ) :
    unitPhase 2 d = Complex.exp (Complex.I * ((Real.log 2 * d : ℝ) : ℂ)) := by
  simp only [unitPhase, PrimePhaseTorus.fourier_primePhase, Int.cast_one, one_mul, Nat.cast_ofNat]

theorem packet_zero {H : ℕ} (hH : 0 < H) : primeKernel 2 H 0 = 1 := by
  have hn : (H:ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  simp [primeKernel, phase, hn]

/-- Identity valid even at zero and full turns. -/
theorem packet_mul_sinc {H : ℕ} (hH : 0 < H) (d : ℝ) :
    primeKernel 2 H d * Real.sinc (Real.log 2 * d / 2)^2 =
      Real.sinc ((H:ℝ) * (Real.log 2 * d / 2))^2 := by
  let z := unitPhase 2 d
  let A := ∑ a ∈ Finset.range H, z ^ a
  let y := Real.log 2 * d
  have he : z = Complex.exp (Complex.I * (y:ℂ)) := phase d
  have hn : (H:ℝ) ≠ 0 := (Nat.cast_pos.mpr hH).ne'
  by_cases hz : d = 0
  · subst d
    simp [packet_zero hH]
  have hy : y ≠ 0 := mul_ne_zero (Real.log_pos (by norm_num)).ne' hz
  have hp : z^H = Complex.exp (Complex.I * (((H:ℝ)*y:ℝ):ℂ)) := by
    rw [he, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hgeom := congrArg norm (geom_sum_mul z H)
  change ‖A * (z - 1)‖ = ‖z ^ H - 1‖ at hgeom
  rw [norm_mul, hp, he, Complex.norm_exp_I_mul_ofReal_sub_one,
    Complex.norm_exp_I_mul_ofReal_sub_one] at hgeom
  have hs := congrArg (fun r : ℝ => r^2) hgeom
  simp only [Real.norm_eq_abs, mul_pow, sq_abs] at hs
  change Complex.normSq (A / (H:ℂ)) * Real.sinc (y/2)^2 = Real.sinc ((H:ℝ)*(y/2))^2
  rw [Complex.normSq_eq_norm_sq, norm_div,Complex.norm_natCast,
    Real.sinc_of_ne_zero (by exact div_ne_zero hy (by norm_num)),
    Real.sinc_of_ne_zero (by exact mul_ne_zero hn (div_ne_zero hy (by norm_num))), ← mul_div_assoc]
  field_simp
  nlinarith only [hs]

theorem packet_error {H : ℕ} (hH : 0 < H) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 8) :
    let S := Real.sinc ((H:ℝ)*(Real.log 2*d/2))^2
    S ≤ primeKernel 2 H d ∧ primeKernel 2 H d ≤ S + 65/(H:ℝ)^2 := by
  dsimp only
  rw [← packet_mul_sinc hH]
  let K := primeKernel 2 H d
  let t := Real.log 2*d/2
  change K * Real.sinc t ^ 2 ≤ K ∧ K ≤ K * Real.sinc t ^ 2 + _
  have hk : 0 ≤ K := Complex.normSq_nonneg _
  have hb : Real.sinc t ^ 2 ≤ 1 := by
    have hs := abs_le.mp (Real.abs_sinc_le_one t)
    nlinarith
  refine ⟨mul_le_of_le_one_right hk hb, ?_⟩
  have hch : (d/20)^2 ≤ ‖unitPhase 2 d - 1‖^2 :=
    pow_le_pow_left₀ (by positivity) (PurePrimePowerCollision.two_chord_ge_twentieth hd hu) 2
  have hn := primeKernel_chord_bound 2 H hH d
  have hm := mul_le_mul_of_nonneg_left hch (mul_nonneg hk (sq_nonneg (H:ℝ)))
  have h1 : K*(H:ℝ)^2 * d^2 ≤ 1600 := by nlinarith only [hm, hn]
  have hl : (Real.log 2)^2 ≤ 39/80 := by nlinarith [Real.log_two_lt_d9,Real.log_two_gt_d9]
  have hpos : 0 < (H:ℝ)^2 := by positivity
  have hh : K*(1 - Real.sinc t ^ 2) ≤ 65/(H:ℝ)^2 := by
    apply (le_div_iff₀ hpos).mpr
    calc
      _ ≤ K * (t^2/3) * (H:ℝ)^2 := by
        gcongr
        exact GaussianGapTests.one_sub_sinc_sq_le t
      _ = (K*(H:ℝ)^2*d^2) * ((Real.log 2)^2/12) := by dsimp [t]; ring
      _ ≤ 1600 * ((39/80)/12) := by gcongr
      _ = _ := by norm_num
  linarith

def modes (k l : ℕ) : ℕ := (k+1)*2^l
theorem modes_pos (k l : ℕ) : 0 < modes k l := by unfold modes; positivity

theorem physical_angle (k j : ℕ) : (k+1:ℕ)*(Real.log 2 * physical j/2) = Real.pi*gap k j := by
  rw [gap,Real.log_pow]
  unfold physical
  field_simp

theorem dyadic_packet_error (k l j : ℕ) :
    let S := Real.sinc (Real.pi*((2:ℝ)^l * gap k j))^2
    S ≤ primeKernel 2 (modes k l) (physical j) ∧
      primeKernel 2 (modes k l) (physical j) ≤ S + 65/(modes k l:ℝ)^2 := by
  have he : (modes k l:ℝ)*(Real.log 2*physical j/2) = Real.pi*((2:ℝ)^l * gap k j) := by
    simp only [modes,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [mul_comm (↑(k+1):ℝ),mul_assoc,physical_angle]
    ring
  simpa only [he] using packet_error (modes_pos k l) (physical_bounds j).1 (physical_bounds j).2

def trace (k H : ℕ) := ∑ i ∈ Finset.range (size k), primeKernel 2 H (physical (start k+i))

theorem signed_formula (k H : ℕ) : trace k H =
    (∑ i ∈ Finset.range (size k), ∑ a : Fin H, ∑ b : Fin H,
      Real.cos (((a.val:ℝ)-b.val)*Real.log 2*physical (start k+i))) / (H:ℝ)^2 := by
  simp only [trace, PurePrimePowerCollision.primeKernel_cosine, Nat.cast_ofNat,Finset.sum_div]

theorem trace_bounds (k l : ℕ) : sineEnergy k l ≤ trace k (modes k l) ∧
    trace k (modes k l) ≤ sineEnergy k l + (size k:ℝ)*(65/(modes k l:ℝ)^2) := by
  constructor
  · exact Finset.sum_le_sum (fun i _ => (dyadic_packet_error k l (start k+i)).1)
  · calc
      _ ≤ ∑ i ∈ Finset.range (size k), (Real.sinc (Real.pi*((2:ℝ)^l * gap k (start k+i)))^2
          + 65/(modes k l:ℝ)^2) := Finset.sum_le_sum (fun i _ => (dyadic_packet_error k l _).2)
      _ = _ := by simp [Finset.sum_add_distrib, sineEnergy]

theorem ties_le_trace {H : ℕ} (hH : 0 < H) (k : ℕ) : (ties k:ℝ) ≤ trace k H := by
  simp only [ties,AnchoredPrimeStopLoss.block,Nat.cast_sum,trace]
  apply Finset.sum_le_sum
  intro i _
  rw [mark_eq]
  by_cases h : start k+i+1 < endRank (start k+i)
  · have he : physical (start k+i) = 0 := by
      unfold physical
      rw [contourOrdinate_eq zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty,
        contourOrdinate_eq zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty,
        zero_gap_of_skipped h,sub_self]
    simp [h,he,packet_zero hH]
  · simp only [if_neg h,Nat.cast_zero]
    exact Complex.normSq_nonneg _

theorem dyadic_trace_limit (k : ℕ) :
    Tendsto (fun l => trace k (modes k l)) atTop (𝓝 (ties k:ℝ)) := by
  have hp : Tendsto (fun l : ℕ => (2:ℝ)^l) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h1 : Tendsto (fun l => 1/(modes k l:ℝ)) atTop (𝓝 0) := by
    simpa only [modes,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_div] using
      hp.const_div_atTop (1/(↑(k+1):ℝ))
  have h2 : Tendsto (fun l => sineEnergy k l + (size k:ℝ)*(65/(modes k l:ℝ)^2))
      atTop (𝓝 (ties k:ℝ)) := by
    simpa [div_eq_mul_inv, mul_assoc] using
      (sineEnergy_limit k).add ((h1.pow 2).const_mul ((size k:ℝ)*65))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (sineEnergy_limit k) h2
    (Eventually.of_forall (fun l => (trace_bounds k l).1))
    (Eventually.of_forall (fun l => (trace_bounds k l).2))

def Budget := ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∃ l, trace k (modes k l) ≤ ε * size k

theorem budget_iff_tie : Budget ↔ CoarseTieBudget := by
  constructor
  · intro h ε he
    filter_upwards [h ε he] with k hk
    obtain ⟨l,hl⟩ := hk
    exact (ties_le_trace (modes_pos k l) k).trans hl
  · intro h ε he
    filter_upwards [h (ε/2) (half_pos he),size_top.eventually_gt_atTop 0] with k hk hn
    have hp : (0:ℝ) < size k := Nat.cast_pos.mpr hn
    have ht := hk.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) hp)
    obtain ⟨l,hl⟩ := ((dyadic_trace_limit k).eventually (gt_mem_nhds ht)).exists
    exact ⟨l,hl.le⟩

theorem budget_iff_band (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) : Budget ↔
    Tendsto (fun T : ℝ => (bandTies T (g T):ℝ) / Ncount 0 T) atTop (𝓝 0) :=
  budget_iff_tie.trans (coarse_ties_iff_loss.trans (anchoredLoss_zero_iff_band g hg))

theorem budget_iff_simple : Budget ↔
    Tendsto (fun T : ℝ => (simpleCriticalCount T:ℝ) / Ncount 0 T) atTop (𝓝 1) :=
  budget_iff_tie.trans (coarse_ties_iff_loss.trans anchoredLoss_zero_iff_simple)

private theorem linear_sinc (t : ℝ) (ht : 0 ≤ t) : 1-Real.sinc t ^ 2 ≤ t := by
  by_cases h : t ≤ 1
  · nlinarith [GaussianGapTests.one_sub_sinc_sq_le t]
  · nlinarith [sq_nonneg (Real.sinc t)]

theorem small_width_deficit (k j H : ℕ) (hH : 0 < H) :
    1-primeKernel 2 H (physical j) ≤ (H:ℝ)/(↑(k+1):ℝ) * (Real.pi * |gap k j|) := by
  let t := (H:ℝ) * (Real.log 2 * physical j/2)
  have hh := physical_bounds j
  have ht : 0 ≤ t := by
    dsimp [t]
    have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have := hh.1
    positivity
  have hs := (packet_error hH hh.1 hh.2).1
  have he : t = (H:ℝ)/(↑(k+1):ℝ) * (Real.pi * gap k j) := by
    rw [← physical_angle]
    dsimp [t]
    field_simp
  exact (sub_le_sub_left hs 1).trans ((linear_sinc t ht).trans (by
    rw [he]; gcongr; exact le_abs_self _))

/-- A packet of width much smaller than log height gives mean one on
the actual adjacent differences, independently of the tie density. -/
theorem small_width_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ H : ℕ, 0 < H →
      0 ≤ 1-trace k H / size k ∧ 1-trace k H / size k ≤ C * ((H:ℝ)/(↑(k+1):ℝ)) := by
  obtain ⟨B,hB,hgap⟩ := eventual_gap_bound
  refine ⟨Real.pi*B, by positivity, ?_⟩
  filter_upwards [hgap,size_top.eventually_gt_atTop 0] with k hk hsize H hH
  have hp : (0:ℝ) < size k := Nat.cast_pos.mpr hsize
  have he : 1-trace k H / size k = (∑ i ∈ Finset.range (size k),
      (1-primeKernel 2 H (physical (start k+i)))) / size k := by
    simp [Finset.sum_sub_distrib,trace,sub_div,hp.ne']
  rw [he]
  refine ⟨div_nonneg (Finset.sum_nonneg (fun _ _ => sub_nonneg.mpr
    (primeKernel_le_one 2 H hH _))) hp.le,(div_le_iff₀ hp).mpr ?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range (size k), (H:ℝ)/(↑(k+1):ℝ)*(Real.pi*|gap k (start k+i)|) :=
      Finset.sum_le_sum fun _ _ => small_width_deficit k _ H hH
    _ ≤ (H:ℝ)/(↑(k+1):ℝ)*(Real.pi*(B * size k)) := by
      simp_rw [← Finset.mul_sum]
      gcongr
    _ = _ := by ring

theorem small_width_limit (H : ℕ → ℕ) (hpos : ∀ᶠ k in atTop, 0 < H k)
    (hw : Tendsto (fun k => (H k:ℝ)/(↑(k+1):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun k => trace k (H k) / size k) atTop (𝓝 1) := by
  obtain ⟨C,_,hc⟩ := small_width_bound
  have hz : Tendsto (fun k => 1-trace k (H k) / size k) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (by simpa only [mul_zero] using hw.const_mul C)
    · filter_upwards [hc,hpos] with k hk hK using (hk (H k) hK).1
    · filter_upwards [hc,hpos] with k hk hK using (hk (H k) hK).2
  simpa using hz.const_sub 1

open PrimePhasePassage PrimePhasePassage.SharedArray

def height (k : ℕ) := (2:ℝ)^(k+1)
def passageWidth (k : ℕ) := (rows (height k))^4+1

private theorem height_top : Tendsto height atTop atTop := by
  have ht : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact ht.comp (tendsto_add_atTop_nat 1)

theorem passage_width_small :
    Tendsto (fun k => (passageWidth k:ℝ)/(↑(k+1):ℝ)) atTop (𝓝 0) := by
  have ht := (((loglog_power_over_log 4).comp height_top).const_mul (2*Real.log 2))
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ (by
    simpa only [mul_zero,Function.comp_apply] using ht)
  filter_upwards [((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp height_top).eventually_ge_atTop 1]
    with k hk
  let X := Real.log (Real.log (height k))
  have hx : 1 ≤ X := hk
  have he : Real.log (height k) = (↑(k+1):ℝ)*Real.log 2 := Real.log_pow _ _
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : (rows (height k):ℝ) ≤ X :=
    (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hx) (1/5:ℝ))).trans
      (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/5:ℝ) ≤ 1))
  have hP : (passageWidth k:ℝ) ≤ 2*X^4 := by
    simp only [passageWidth, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg (rows (height k))) hr 4, one_le_pow₀ hx (n:=4)]
  calc
    _ ≤ 2*X^4/(↑(k+1):ℝ) := div_le_div_of_nonneg_right hP (by positivity)
    _ = 2*Real.log 2*(X^4/Real.log (height k)) := by rw [he]; field_simp

theorem passage_width_limit :
    Tendsto (fun k => trace k (passageWidth k) / size k) atTop (𝓝 1) :=
  small_width_limit passageWidth (Eventually.of_forall (fun _ => Nat.zero_lt_succ _))
    passage_width_small

private theorem sinc_double (x : ℝ) : Real.sinc (2*x) = Real.sinc x * Real.cos x := by
  by_cases h : x=0
  · subst x; simp
  rw [Real.sinc_of_ne_zero (mul_ne_zero two_ne_zero h), Real.sinc_of_ne_zero h, Real.sin_two_mul]
  ring

private theorem positive_factor (j : ℕ) : 0 < Real.sinc (Real.log 2*physical j/2) := by
  let t := Real.log 2*physical j/2
  change 0 < Real.sinc t
  by_cases h : t=0
  · simp [h]
  have hh := physical_bounds j
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 < t := lt_of_le_of_ne (div_nonneg (mul_nonneg hp.le hh.1) (by norm_num)) (Ne.symm h)
  have hu : t < Real.pi := by
    dsimp [t]
    linarith [mul_le_mul_of_nonneg_left hh.2 hp.le,Real.log_two_lt_d9,Real.pi_gt_three]
  rw [Real.sinc_of_ne_zero h]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi ht hu) ht

theorem double_width (j H : ℕ) (hH : 0 < H) :
    primeKernel 2 (2*H) (physical j) = primeKernel 2 H (physical j) *
      Real.cos ((H:ℝ)*(Real.log 2*physical j/2))^2 := by
  let t := Real.log 2*physical j/2
  apply mul_right_cancel₀ (pow_ne_zero 2 (positive_factor j).ne')
  calc
    _ = Real.sinc (2*((H:ℝ)*t))^2 := by
      rw [packet_mul_sinc (by positivity), Nat.cast_mul, Nat.cast_ofNat,mul_assoc]
    _ = Real.sinc ((H:ℝ)*t)^2 * Real.cos ((H:ℝ)*t)^2 := by rw [sinc_double, mul_pow]
    _ = _ := by dsimp [t]; rw [← packet_mul_sinc hH]; ring

def loss (k l : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (size k), primeKernel 2 (modes k l) (physical (start k+i)) *
    Real.sin ((modes k l:ℝ)*(Real.log 2*physical (start k+i)/2))^2

theorem loss_nonneg (k l : ℕ) : 0 ≤ loss k l :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))

theorem one_step (k l : ℕ) :
    trace k (modes k (l+1)) + loss k l = trace k (modes k l) := by
  have hm : modes k (l+1) = 2 * modes k l := by unfold modes; rw [pow_succ]; ring
  rw [hm,trace,loss,trace,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [double_width _ _ (modes_pos _ _),← mul_add,Real.cos_sq_add_sin_sq, mul_one]

theorem accumulated_loss (k l : ℕ) :
    trace k (modes k l) + ∑ i ∈ Finset.range l, loss k i = trace k (modes k 0) := by
  induction l with
  | zero => simp
  | succ l ih => rw [Finset.sum_range_succ]; linarith [one_step k l]

theorem antitone_trace (k : ℕ) : Antitone (fun l => trace k (modes k l)) := by
  apply antitone_nat_of_succ_le
  intro l
  linarith [one_step k l, loss_nonneg k l]

/-- Physical frequency v can be any prime word frequency in the passage
smoothing box. This is its real character on two consecutive labels. -/
def cosineDeficit (k : ℕ) (v : ℝ) :=
  ∑ i ∈ Finset.range (size k), (1-Real.cos (v*physical (start k+i)))

theorem cosine_deficit_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ v : ℝ,
      0 ≤ cosineDeficit k v / size k ∧
        cosineDeficit k v / size k ≤ C * |v| / Real.log (height k) := by
  obtain ⟨B,hB,hgap⟩ := eventual_gap_bound
  refine ⟨(2*Real.pi)*B, by positivity, ?_⟩
  filter_upwards [hgap,size_top.eventually_gt_atTop 0] with k hk hsize v
  have hp : (0:ℝ) < size k := Nat.cast_pos.mpr hsize
  have ht : 0 < Real.log (height k) :=
    Real.log_pos (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k))
  let b := |v| * (2*Real.pi) / Real.log (height k)
  have hv (j : ℕ) : 1-Real.cos (v*physical j) ≤ b*|gap k j| := by
    have he : |Real.cos 0 - Real.cos (v*physical j)| ≤ |v*physical j| := by
      simpa using Real.abs_cos_sub_cos_le 0 (v*physical j)
    rw [Real.cos_zero] at he
    apply ((le_abs_self _).trans he).trans_eq
    change |v*physical j| = b*|(Real.log (height k)/(2*Real.pi))*physical j|
    simp only [abs_mul,abs_of_pos (show 0 < Real.log (height k)/(2*Real.pi) by positivity)]
    dsimp only [b]
    field_simp
  unfold cosineDeficit
  refine ⟨div_nonneg (Finset.sum_nonneg (fun _ _ => sub_nonneg.mpr
    (Real.cos_le_one _))) hp.le,(div_le_iff₀ hp).mpr ?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range (size k), b*|gap k (start k+i)| :=
      Finset.sum_le_sum fun _ _ => hv _
    _ ≤ b*(B * size k) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hk (by dsimp [b]; positivity)
    _ = _ := by dsimp [b]; ring

/-- The frequency budget quoted in the field proof. At both anchors
the same prime character is used. -/
theorem passage_frequency_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ v : ℝ, |v| ≤ Real.sqrt (Real.log (height k)) →
      0 ≤ cosineDeficit k v / size k ∧
        cosineDeficit k v / size k ≤ C / Real.sqrt (Real.log (height k)) := by
  obtain ⟨C,hc,hb⟩ := cosine_deficit_bound
  refine ⟨C,hc,?_⟩
  filter_upwards [hb] with k hk v hv
  have ht : 0 < Real.log (height k) :=
    Real.log_pos (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k))
  refine ⟨(hk v).1, (hk v).2.trans ?_⟩
  apply (div_le_div_iff₀ ht (Real.sqrt_pos.mpr ht)).mpr
  calc
    _ ≤ C * Real.sqrt (Real.log (height k)) * Real.sqrt (Real.log (height k)) := by gcongr
    _ = _ := by rw [mul_assoc,← pow_two, Real.sq_sqrt ht.le]

/-- info: 'RiemannResearch.Analysis.PrimeTwoDyadicSine.phase_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phase_pair

/-- info: 'RiemannResearch.Analysis.PrimeTwoDyadicSine.packet_mul_sinc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packet_mul_sinc

/-- info: 'RiemannResearch.Analysis.PrimeTwoDyadicSine.dyadic_packet_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_packet_error

/-- info: 'RiemannResearch.Analysis.PrimeTwoDyadicSine.signed_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_formula

/-- info: 'RiemannResearch.Analysis.PrimeTwoDyadicSine.dyadic_trace_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_trace_limit

/-- info: 'RiemannResearch.Analysis.PrimeTwoDyadicSine.budget_iff_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms budget_iff_band

/-- info: 'RiemannResearch.Analysis.PrimeTwoDyadicSine.budget_iff_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms budget_iff_simple

/-- info: 'RiemannResearch.Analysis.PrimeTwoDyadicSine.small_width_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms small_width_bound

/-- info: 'RiemannResearch.Analysis.PrimeTwoDyadicSine.passage_width_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms passage_width_limit

/-- info: 'RiemannResearch.Analysis.PrimeTwoDyadicSine.double_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms double_width

/-- info: 'RiemannResearch.Analysis.PrimeTwoDyadicSine.accumulated_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accumulated_loss

/-- info: 'RiemannResearch.Analysis.PrimeTwoDyadicSine.antitone_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms antitone_trace

/-- info: 'RiemannResearch.Analysis.PrimeTwoDyadicSine.passage_frequency_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms passage_frequency_bound

end RiemannResearch.Analysis.PrimeTwoDyadicSine
