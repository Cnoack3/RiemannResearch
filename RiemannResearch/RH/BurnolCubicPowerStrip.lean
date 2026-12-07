import RiemannResearch.RH.BurnolCubicSubpowerWindow
import RiemannResearch.RH.BurnolCubicFirstPhysicalWindow
import RiemannResearch.RH.ZetaStripReflection
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fixed powers in the trimmed cubic Möbius stop-loss

Source: the user-provided Burnol research agenda (7 December 2026).
A fixed right zero forces growth on the specified physical sites after
removing the first cube-root window. Different exponents may use different
cofinal cutoffs in the resulting arithmetic strip criterion.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
open RiemannResearch.RH.Pareto

/-- Integer floor of the cube root of N²; all comparisons use natural powers. -/
def cubeRootWidth (N : ℕ) : ℕ := Nat.findGreatest (fun k => k ^ 3 ≤ N ^ 2) N

/-- Rounded upper divisor and the integer strike of the fixed-power window. -/
def powerWindowDivisor (N : ℕ) (t : ℝ) : ℕ := ⌈((N : ℝ) + 1) ^ t⌉₊

def powerWindowStrike (N : ℕ) : ℕ := ⌈Real.sqrt ((N : ℝ) + 1)⌉₊

def powerWindowSites (N d : ℕ) (t : ℝ) : Finset ℕ :=
  (Finset.Ico (N + 1) (subpowerWindowEnd N (powerWindowDivisor N t))).filter (N + d < ·)

def powerWindowExcess (N d : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ powerWindowSites N d t,
    positiveWeight j * (max (|1 - value N j| - powerWindowStrike N) 0) ^ 2

/-- Testing the rounded upper cutoff needs only a natural-power comparison. -/
theorem powerWindowDivisor_le_iff (N k : ℕ) {q : ℕ} (hq : q ≠ 0) :
    powerWindowDivisor N (q : ℝ)⁻¹ ≤ k ↔ N + 1 ≤ k ^ q := by
  rw [powerWindowDivisor, Nat.ceil_le]
  have hR : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  constructor
  · intro h
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg hR _) h q
    rw [Real.rpow_inv_natCast_pow hR hq] at hp
    exact_mod_cast hp
  · intro h
    have hh : (N : ℝ) + 1 ≤ (k : ℝ) ^ q := by exact_mod_cast h
    exact (Real.rpow_le_rpow hR hh (by positivity)).trans_eq
      (Real.pow_rpow_inv_natCast (Nat.cast_nonneg k) hq)

/-- The rounded strike has an integer comparison even at a perfect square. -/
theorem powerWindowStrike_le_iff (N k : ℕ) :
    powerWindowStrike N ≤ k ↔ N + 1 ≤ k ^ 2 := by
  rw [powerWindowStrike, Nat.ceil_le, Real.sqrt_le_iff]
  simp only [Nat.cast_nonneg, true_and]
  exact_mod_cast Iff.rfl

/-- Both endpoints of the arithmetic window are strict, also for perfect powers. -/
theorem mem_powerWindowSites_iff (N d j : ℕ) (t : ℝ) :
    j ∈ powerWindowSites N d t ↔ N + d < j ∧ j * powerWindowDivisor N t < N ^ 2 := by
  have hp : 0 < (powerWindowDivisor N t : ℝ) :=
    (Real.rpow_pos_of_pos (by positivity : 0 < (N : ℝ) + 1) t).trans_le (Nat.le_ceil _)
  rw [powerWindowSites, Finset.mem_filter, mem_subpowerWindow_iff, lt_div_iff₀ hp]
  have hcast : (j : ℝ) * (powerWindowDivisor N t : ℝ) < (N : ℝ) ^ 2 ↔
      j * powerWindowDivisor N t < N ^ 2 := by norm_cast
  rw [hcast]
  omega

theorem cubeRootWidth_energy_tendsto :
    Tendsto (fun N => firstPhysicalWindow N (cubeRootWidth N)) atTop (𝓝 0) := by
  apply first_physical_window_tendsto_zero id cubeRootWidth tendsto_id
    (.of_forall fun N => Nat.findGreatest_le N) (B := 1) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hc : (cubeRootWidth N) ^ 3 ≤ N ^ 2 :=
    Nat.findGreatest_spec (P := fun k => k ^ 3 ≤ N ^ 2) (Nat.zero_le N) (by simp : (0 : ℕ) ^ 3 ≤ N ^ 2)
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
  rw [one_mul]
  exact_mod_cast hc

private theorem powerWindowExcess_nonneg (N d : ℕ) (t : ℝ) : 0 ≤ powerWindowExcess N d t :=
  Finset.sum_nonneg fun j _ => mul_nonneg (positiveWeight_nonneg j) (sq_nonneg _)

/-- Largest width at most N with d^(3q) ≤ N^(2q)(N+1).
At q=2 this removes the first N^(5/6)-scale sites past the fitted head. -/
def integerPowerWidth (N q : ℕ) : ℕ :=
  Nat.findGreatest (fun d => (d ^ 3) ^ q ≤ (N ^ 2) ^ q * (N + 1)) N

theorem cubeRootWidth_le_integerPowerWidth (N q : ℕ) :
    cubeRootWidth N ≤ integerPowerWidth N q := by
  apply Nat.le_findGreatest (Nat.findGreatest_le N)
  have h : (cubeRootWidth N) ^ 3 ≤ N ^ 2 :=
    Nat.findGreatest_spec (P := fun k => k ^ 3 ≤ N ^ 2) (Nat.zero_le N) (by simp)
  exact (Nat.pow_le_pow_left h q).trans (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((N ^ 2) ^ q) (Nat.succ_pos N))

private theorem integerPowerWidth_scale (N : ℕ) {q : ℕ} (hq : q ≠ 0) :
    (integerPowerWidth N q : ℝ) ^ 3 ≤ (N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ ((q : ℝ)⁻¹) := by
  let d := integerPowerWidth N q
  have h : (d ^ 3) ^ q ≤ (N ^ 2) ^ q * (N + 1) := Nat.findGreatest_spec
    (P := fun k => (k ^ 3) ^ q ≤ (N ^ 2) ^ q * (N + 1)) (Nat.zero_le N) (by simp [hq])
  have hcast : ((d : ℝ) ^ 3) ^ q ≤ ((N : ℝ) ^ 2) ^ q * ((N : ℝ) + 1) := by exact_mod_cast h
  calc
    (d : ℝ) ^ 3 = (((d : ℝ) ^ 3) ^ q) ^ ((q : ℝ)⁻¹) :=
      (Real.pow_rpow_inv_natCast (by positivity) hq).symm
    _ ≤ ((((N : ℝ) ^ 2) ^ q) * ((N : ℝ) + 1)) ^ ((q : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity) hcast (by positivity)
    _ = (N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ ((q : ℝ)⁻¹) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.pow_rpow_inv_natCast (sq_nonneg _) hq]

/-- Enlarging the omitted prefix can only decrease the arithmetic obligation. -/
theorem powerWindowExcess_antitone_width (N : ℕ) (t : ℝ) :
    Antitone (fun d => powerWindowExcess N d t) := by
  intro d e hde
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun j _ _ =>
    mul_nonneg (positiveWeight_nonneg j) (sq_nonneg _))
  intro j hj
  rw [mem_powerWindowSites_iff] at hj ⊢
  exact ⟨by omega, hj.2⟩

/-- Exact split before replacing the removed stop-loss by its first-window energy. -/
theorem powerWindow_partition (N d : ℕ) (t : ℝ) :
    subpowerWindowStopLoss N (powerWindowDivisor N t) (powerWindowStrike N) =
      powerWindowExcess N d t +
        ∑ j ∈ (Finset.Ico (N + 1) (subpowerWindowEnd N (powerWindowDivisor N t))).filter
          (fun j => ¬ N + d < j),
          positiveWeight j * (max (|1 - value N j| - powerWindowStrike N) 0) ^ 2 :=
  by
    unfold subpowerWindowStopLoss stopLossStrip powerWindowExcess powerWindowSites
    exact (Finset.sum_filter_add_sum_filter_not _ (N + d < ·) _).symm

private theorem removed_powerWindow_le (N d : ℕ) (t : ℝ) :
    subpowerWindowStopLoss N (powerWindowDivisor N t) (powerWindowStrike N) ≤
      powerWindowExcess N d t + firstPhysicalWindow N d := by
  rw [powerWindow_partition N d t]
  apply add_le_add le_rfl
  let S := (Finset.Ico (N + 1) (subpowerWindowEnd N (powerWindowDivisor N t))).filter
    (fun j => ¬ N + d < j)
  have hs : S ⊆ Finset.Ico (N + 1) (N + d + 1) := by
    intro j hj
    obtain ⟨hj', hj''⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj').1, by omega⟩
  have he (j : ℕ) : positiveWeight j * (max (|1 - value N j| - powerWindowStrike N) 0) ^ 2
      ≤ loss N j := by
    have hstrike : (0 : ℝ) ≤ powerWindowStrike N := Nat.cast_nonneg _
    have hb : max (|1 - value N j| - powerWindowStrike N) 0 ≤ |1 - value N j| :=
      max_le (sub_le_self _ hstrike) (abs_nonneg _)
    have hsq := (sq_le_sq₀ (le_max_right _ _) (abs_nonneg _)).mpr hb
    rw [sq_abs] at hsq
    exact mul_le_mul_of_nonneg_left hsq (positiveWeight_nonneg j)
  exact (Finset.sum_le_sum (s := S) (fun j _ => he j)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ =>
      mul_nonneg (positiveWeight_nonneg j) (sq_nonneg _)))

/-- Explicit lower bound for the rounded strike and upper cutoff. The
removed energy is kept at the actual first d sites. -/
theorem powerWindow_mellin_bound {N : ℕ} (hN : 2 ≤ N) (d : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) (hz : riemannZeta s = 0) :
    ((2 * s.re - 1)/‖s‖^2) / 2 * ((N : ℝ) + 1) ^ (2 * s.re - 1) ≤
      powerWindowExcess N d t + firstPhysicalWindow N d + 16 * ((N : ℝ) + 1) ^ t + 20 := by
  let R := (N : ℝ) + 1
  let H : ℝ := powerWindowStrike N
  let L : ℝ := powerWindowDivisor N t
  have hR : 1 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hX := Real.one_le_rpow hR ht
  have hL : 1 ≤ L := hX.trans (Nat.le_ceil _)
  have hLu : L ≤ R ^ t + 1 := (Nat.ceil_lt_add_one (zero_le_one.trans hX)).le
  have hroot : 1 ≤ Real.sqrt R := by simpa using Real.sqrt_le_sqrt hR
  have hroot' := zero_lt_one.trans_le hroot
  have hH : 0 ≤ H := Nat.cast_nonneg _
  have hHr : H ≤ Real.sqrt R + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg R)).le
  have hB : H / Real.sqrt R ≤ 2 := (div_le_iff₀ hroot').mpr (by linarith only [hHr, hroot])
  have hB0 := div_nonneg hH hroot'.le
  have hBsq : (H / Real.sqrt R) ^ 2 ≤ 4 := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using (sq_le_sq₀ hB0 (by norm_num)).mpr hB
  have h := localized_subpowerWindow_floor (N := N) hN hB0 hL hs hs1 hz
  change ((2 * s.re - 1)/‖s‖^2 * R ^ (2 * s.re - 1)) / 2 - (H / Real.sqrt R) ^ 2 - 16 * L + 8 / (N : ℝ) ≤
    subpowerWindowStopLoss N L (H / Real.sqrt R * Real.sqrt R) at h
  rw [div_mul_cancel₀ _ hroot'.ne'] at h
  have hu := removed_powerWindow_le N d t
  change subpowerWindowStopLoss N L H ≤ _ at hu
  change _ * R ^ _ ≤ _ + _ + 16 * R ^ t + 20
  linarith only [h, hu, hBsq, hLu, show 0 ≤ 8 / (N : ℝ) by positivity]

/-- For any normalization power b below the zero's exponent and at least
the cutoff power t, the normalized excess tends to infinity at all cutoffs. -/
theorem powerWindow_normalized_atTop_of_zero (d : ℕ → ℕ) {s : ℂ} (hs : (1 / 2 : ℝ) < s.re)
    (hs1 : s ≠ 1) (hz : riemannZeta s = 0) {t b : ℝ} (ht : 0 ≤ t)
    (htb : t ≤ b) (hgap : b < 2 * s.re - 1)
    (hd : ∀ᶠ N : ℕ in atTop, (d N : ℝ) ^ 3 ≤ (N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ b) :
    Tendsto (fun N : ℕ => powerWindowExcess N (d N) t / ((N : ℝ) + 1) ^ b)
      atTop atTop := by
  let c := ((2 * s.re - 1)/‖s‖^2) / 2
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs; norm_num at hs
  have hc : 0 < c := div_pos (div_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr hs0)))
    (by norm_num)
  have hRlim : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => by linarith) tendsto_natCast_atTop_atTop
  have hbig := (tendsto_rpow_atTop (sub_pos.mpr hgap)).comp hRlim
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [hbig.eventually_ge_atTop ((M + 72) / c), hd,
    eventually_ge_atTop (2 : ℕ)] with N hlarge hscale hN
  let R := (N : ℝ) + 1
  have hR : 1 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hp := zero_lt_one.trans_le hR
  have hY1 := Real.one_le_rpow hR (ht.trans htb)
  have hY := zero_lt_one.trans_le hY1
  have hX := Real.rpow_le_rpow_of_exponent_le hR htb
  have hfac : R ^ (2 * s.re - 1) = R ^ (2 * s.re - 1 - b) * R ^ b := by
    rw [← Real.rpow_add hp]; congr 1; ring
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsmall : firstPhysicalWindow N (d N) ≤ 36 * R ^ b := by
    apply (firstPhysicalWindow_le_width (N := N) (by omega) (d N)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
    simpa only [mul_comm] using hscale
  have hm : M + 72 ≤ R ^ (2 * s.re - 1 - b) * c := (div_le_iff₀ hc).mp hlarge
  have hmul := mul_le_mul_of_nonneg_right hm hY.le
  have hlow := powerWindow_mellin_bound hN (d N) ht hs hs1 hz
  change c * R ^ (2 * s.re - 1) ≤ _ + _ + 16 * R ^ t + 20 at hlow
  rw [hfac] at hlow
  change M ≤ powerWindowExcess N (d N) t / R ^ b
  apply (le_div_iff₀ hY).mpr
  nlinarith only [hmul, hlow, hsmall, hX, hY1]

/-- Conditional strip criterion with arbitrary subpower slack. Each
normalization exponent has its own constant and its own cofinal cutoffs. -/
theorem strip_of_cofinal_powerWindow (d : ℕ → ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ᶠ N : ℕ in atTop, (d N : ℝ) ^ 3 ≤ (N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ t)
    (h : ∀ b > t, ∃ C : ℝ, ∃ᶠ N : ℕ in atTop,
      powerWindowExcess N (d N) t ≤ C * ((N : ℝ) + 1) ^ b)
    {s : ℂ} (hz : riemannZeta s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) :
    |s.re - 1 / 2| ≤ t / 2 := by
  have upper (z : ℂ) (hz' : riemannZeta z = 0) (hz1 : z.re < 1) : 2 * z.re - 1 ≤ t := by
    by_contra! hgap
    let b := (t + (2 * z.re - 1)) / 2
    have hb : t < b := by dsimp [b]; linarith
    have hb' : b < 2 * z.re - 1 := by dsimp [b]; linarith
    have hzhalf : (1 / 2 : ℝ) < z.re := by linarith
    have hne : z ≠ 1 := by intro he; simp [he] at hz1
    have hdiv := powerWindow_normalized_atTop_of_zero d hzhalf hne hz' ht hb.le hb' (hd.mono
      fun N hn => hn.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) N]) hb.le)
        (sq_nonneg _)))
    obtain ⟨C, hC⟩ := h b hb
    obtain ⟨N, hsmall, hlarge⟩ := (hC.and_eventually (hdiv.eventually_gt_atTop C)).exists
    have hp := Real.rpow_pos_of_pos (by positivity : 0 < (N : ℝ) + 1) b
    exact (not_lt_of_ge ((div_le_iff₀ hp).mpr hsmall)) hlarge
  have hr := upper s hz h1
  have hl := upper (1 - s) (RiemannResearch.RH.riemannZeta_one_sub_eq_zero_of_strip hz h0 h1)
    (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  simp only [Complex.sub_re, Complex.one_re] at hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The agenda's individual integer-power obligation implies the all-height
closed strip. All zero and cutoff quantifiers occur in the theorem type. -/
theorem strip_of_cofinal_integer_powerWindow (q : ℕ) (hq : 2 ≤ q)
    (h : ∃ᶠ N : ℕ in atTop,
      powerWindowExcess N (integerPowerWidth N q) (q : ℝ)⁻¹ ^ q ≤ (N : ℝ) + 1)
    {s : ℂ} (hz : riemannZeta s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) :
    |s.re - 1 / 2| ≤ (q : ℝ)⁻¹ / 2 := by
  apply strip_of_cofinal_powerWindow (fun N => integerPowerWidth N q) (t := (q : ℝ)⁻¹)
    (by positivity) (.of_forall fun N => integerPowerWidth_scale N (by omega)) _ hz h0 h1
  intro b hb
  refine ⟨1, h.mono ?_⟩
  intro N hN
  let E := powerWindowExcess N (integerPowerWidth N q) (q : ℝ)⁻¹
  have hp := powerWindowExcess_nonneg N (integerPowerWidth N q) (q : ℝ)⁻¹
  have hbase : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  calc
    E = (E ^ q) ^ ((q : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hp (by omega : q ≠ 0)).symm
    _ ≤ ((N : ℝ) + 1) ^ ((q : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg hp _) hN (by positivity)
    _ ≤ 1 * ((N : ℝ) + 1) ^ b := by
      rw [one_mul]
      exact Real.rpow_le_rpow_of_exponent_le hbase hb.le

/-- The original cube-root trimming in the agenda implies the criterion
with the larger omitted prefix. -/
theorem strip_of_cofinal_cubeRoot_powerWindow (q : ℕ) (hq : 2 ≤ q)
    (h : ∃ᶠ N : ℕ in atTop,
      powerWindowExcess N (cubeRootWidth N) (q : ℝ)⁻¹ ^ q ≤ (N : ℝ) + 1)
    {s : ℂ} (hz : riemannZeta s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) :
    |s.re - 1 / 2| ≤ (q : ℝ)⁻¹ / 2 := by
  apply strip_of_cofinal_integer_powerWindow q hq _ hz h0 h1
  apply h.mono
  intro N hN
  apply le_trans _ hN
  exact pow_le_pow_left₀ (powerWindowExcess_nonneg _ _ _)
    (powerWindowExcess_antitone_width N _ (cubeRootWidth_le_integerPowerWidth N q)) q

/-- An unbounded set of successful q's suffices. Their cutoff sequences
are independent. -/
theorem rh_of_unbounded_integer_powerWindow
    (h : ∀ k : ℕ, ∃ q : ℕ, max 2 k ≤ q ∧ ∃ᶠ N : ℕ in atTop,
      powerWindowExcess N (integerPowerWidth N q) (q : ℝ)⁻¹ ^ q ≤ (N : ℝ) + 1) :
    RiemannHypothesis := by
  apply RiemannResearch.RH.riemannHypothesis_iff_right_half_strip_zero_free.mpr
  intro s hs h1 hz
  have ha : 0 < 2 * s.re - 1 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * s.re - 1))
  obtain ⟨q, hq, hE⟩ := h k
  have hq2 := (le_max_left 2 k).trans hq
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hgt : 1 / (2 * s.re - 1) < q := hk.trans_le (Nat.cast_le.mpr ((le_max_right 2 k).trans hq))
  have hsmall : (q : ℝ)⁻¹ < 2 * s.re - 1 := by
    rw [← one_div, div_lt_iff₀ hqr]
    simpa only [mul_comm] using (div_lt_iff₀ ha).mp hgt
  have hstrip := strip_of_cofinal_integer_powerWindow q hq2 hE hz (by linarith) h1
  linarith only [hstrip, le_abs_self (s.re - 1 / 2), hsmall]

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.powerWindow_normalized_atTop_of_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms powerWindow_normalized_atTop_of_zero
#print axioms strip_of_cofinal_integer_powerWindow
/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.rh_of_unbounded_integer_powerWindow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rh_of_unbounded_integer_powerWindow
end RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
