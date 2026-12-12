import RiemannResearch.Analysis.OccupiedWindowParity
import RiemannResearch.Analysis.FixedRankContour
import RiemannResearch.Analysis.SignedOccurrenceSlidingDetector
import Mathlib.MeasureTheory.Group.Integral
import RiemannResearch.Analysis.JointSignGrid

/-!
# Expansion of the clipped parity grid in critical-line signs

Source: user-provided argument. A right endpoint with zero-based index j
is at t+(j+1)d. Keep the two clipping boundaries even at exceptional starts.
-/

noncomputable section
open MeasureTheory Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.FixedRankContour
open ActualZeroOrdinate MontgomeryPositiveGap

/-- Freeze the sign outside the dyadic block, including starts beyond its right edge. -/
def blockSign (T t : ℝ) := criticalSign (max T (min t (2*T)))

theorem blockSign_cases (T t : ℝ) : blockSign T t = 1 ∨ blockSign T t = -1 :=
  neg_one_pow_eq_or ℝ _

theorem pulse_blockSign {T h : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h) (t : ℝ) :
    parityPulse (population T h t) = (1 - blockSign T t * blockSign T (t+h)) / 2 := by
  rw [parityPulse_eq_sign ht]
  dsimp only [blockSign]
  rcases le_total t (2*T) with hl|hl
  · have he : max (max t T) (min (t+h) (2*T)) = max T (min (t+h) (2*T)) := by
      have e : t ≤ min (t+h) (2 * T) := le_min (by linarith) hl
      rw [max_comm t T, max_assoc, max_eq_right e]
    rw [min_eq_left hl, he, max_comm t T, mul_comm]
  · rw [max_eq_left (by linarith : T ≤ t), max_eq_left (le_trans (min_le_right _ _) hl),
      min_eq_right hl, min_eq_right (by linarith : 2*T ≤ t+h)]
    have e (u : ℝ) : criticalSign u * criticalSign u = 1 := by
      rw [← sq, criticalSign, ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [e,e]

def endpointSigns (T t d : ℝ) (j : ℕ) := blockSign T (t + j*d)

private theorem endpoints_split (T t d : ℝ) (k : ℕ) :
    (∀ j ≤ k+k, endpointSigns T t d j = endpointSigns T t d 0) ↔
      (∀ j ≤ k, endpointSigns T t d j = endpointSigns T t d 0) ∧
      (∀ j ≤ k, endpointSigns T (t+k*d) d j = endpointSigns T (t+k*d) d 0) := by
  have e (j : ℕ) : endpointSigns T (t+k*d) d j = endpointSigns T t d (k+j) := by
    unfold endpointSigns
    push_cast
    ring_nf
  simp only [e, Nat.add_zero]
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), fun j hj =>
      (h (k+j) (by omega)).trans (h k (by omega)).symm⟩
  · rintro ⟨ha,hb⟩ j hj
    rcases le_total j k with he|he
    · exact ha _ he
    · have h := hb (j-k) (by omega)
      rw [Nat.add_sub_of_le he] at h
      exact h.trans (ha k le_rfl)

theorem grid_eq_signGrid {T d : ℝ} (ht : 0 ≤ T) (hd : 0 ≤ d) (n : ℕ) (t : ℝ) :
    grid n T (2^n * d) t = signGrid (2^n) (endpointSigns T t d) := by
  have hs (x : ℝ) (j : ℕ) :
      endpointSigns T x d j = 1 ∨ endpointSigns T x d j = -1 := blockSign_cases _ _
  induction n generalizing t with
  | zero =>
    rw [grid, pow_zero, one_mul, pulse_blockSign ht hd]
    simp [signGrid, endpointSigns]
    ring
  | succ n ih =>
    rw [grid, show (2:ℝ)^(n+1)*d/2 = 2^n*d by ring, ih, ih, signGrid_eq _ _ (hs _),
      signGrid_eq _ _ (hs _), signGrid_eq _ _ (hs _), pow_succ, mul_two]
    simp only [endpoints_split, Nat.cast_pow, Nat.cast_ofNat]
    split_ifs <;> norm_num <;> tauto

/-- A cosine of a sum of signed contour counts. All prefix endpoints are
clipped. This is the even product of signs, including the base sign for
odd cardinalities. -/
def jointSign (T d : ℝ) (A : Finset ℕ) (t : ℝ) : ℝ :=
  ∏ j ∈ A, endpointSigns T t d 0 * endpointSigns T t d (j+1)

theorem jointSign_even (T d : ℝ) (A : Finset ℕ) (t : ℝ) :
    jointSign T d A t = blockSign T t ^ A.card * ∏ j ∈ A, endpointSigns T t d (j+1) := by
  simp [jointSign, Finset.prod_mul_distrib, endpointSigns]

theorem jointSign_contour {T d : ℝ} (ht : 0 ≤ T) (hd : 0 ≤ d) (A : Finset ℕ) (t : ℝ) :
    jointSign T d A t = Real.cos ((∑ j ∈ A, population T ((↑(j+1 : ℕ) : ℝ)*d) t) * Real.pi) := by
  have h (j : ℕ) : endpointSigns T t d 0 * endpointSigns T t d (j+1) =
      Real.cos (population T ((↑(j+1 : ℕ) : ℝ)*d) t * Real.pi) := by
    have he := pulse_blockSign ht (show 0 ≤ (↑(j+1 : ℕ) : ℝ)*d by positivity) t
    simp only [endpointSigns, Nat.cast_zero, zero_mul, add_zero]
    unfold parityPulse at he
    linarith
  choose f hf using fun j : ℕ => population_nat ht ((↑(j+1 : ℕ) : ℝ)*d) t
  simp only [jointSign, h, hf, Real.cos_nat_mul_pi, ← Nat.cast_sum, Finset.prod_pow_eq_pow_sum]

theorem jointSign_abs (T d : ℝ) (A : Finset ℕ) (t : ℝ) : |jointSign T d A t| = 1 := by
  have h (j : ℕ) : |endpointSigns T t d j| = 1 := by
    unfold endpointSigns
    rcases blockSign_cases T (t+j*d) with e|e <;> norm_num [e]
  simp [jointSign, Finset.abs_prod, abs_mul, h]

theorem jointSign_bound {T d : ℝ} (ht : 0 ≤ T) (hd : 0 ≤ d)
    {n : ℕ} {A : Finset ℕ} (ha : A ⊆ Finset.range (2 ^ n)) (t : ℝ) :
    0 ≤ 1 - jointSign T d A t ∧
    1 - jointSign T d A t ≤ 2 * grid n T (2^n*d) t := by
  obtain ⟨hl,hu⟩ := abs_le.mp (jointSign_abs T d A t).le
  refine ⟨sub_nonneg.mpr hu, ?_⟩
  rw [grid_eq_signGrid ht hd, signGrid_eq _ (endpointSigns T t d) (fun _ => blockSign_cases _ _)]
  split
  · rename_i hs
    have e : jointSign T d A t = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      rw [hs (j+1) (Finset.mem_range.mp (ha hj))]
      have h : endpointSigns T t d 0 = 1 ∨ endpointSigns T t d 0 = -1 := blockSign_cases _ _
      rcases h with h|h <;> norm_num [h]
    simp [e]
  · linarith

theorem integrable_jointSign_defect {T d : ℝ} (ht : 0 ≤ T) (hd : 0 ≤ d)
    {n : ℕ} {A : Finset ℕ} (ha : A ⊆ Finset.range (2 ^ n)) :
    Integrable (fun t => 1 - jointSign T d A t) := by
  have hi := integrable_finsetSum A (fun j _ =>
    integrable_population T ((↑(j+1 : ℕ) : ℝ)*d))
  have hc : Continuous (fun x : ℝ => 1 - Real.cos (x * Real.pi)) := by fun_prop
  apply ((integrable_hit ht (2^n*d)).const_mul 2).mono'
  · simp_rw [jointSign_contour ht hd]
    exact hc.comp_aestronglyMeasurable hi.aestronglyMeasurable
  · apply ae_of_all
    intro t
    obtain ⟨hl,hu⟩ := jointSign_bound ht hd ha t
    rw [Real.norm_eq_abs, abs_of_nonneg hl]
    exact hu.trans (mul_le_mul_of_nonneg_left (grid_bounds n ht (by positivity) t).2 (by norm_num))

/-- Integrate the defect, since a bare sign product has infinite constant
background on the whole line. There is no factor 1/2 inside the defect. -/
def jointDefect (T d : ℝ) (A : Finset ℕ) : ℝ :=
  unfoldingScale T * (∫ t, 1 - jointSign T d A t) / (Ncount T (2 * T) : ℝ)

def meshStep (T q : ℝ) (n : ℕ) := (q / unfoldingScale T) / 2^n

theorem parityMass_joint {T q : ℝ} (ht : 1 < T) (hq : 0 ≤ q) (n : ℕ) :
    parityMass T q n =
      (∑ A ∈ (Finset.range (2 ^ n)).powerset, jointDefect T (meshStep T q n) A) / 2^(2^n : ℕ) := by
  have ht0 := (zero_lt_one.trans ht).le
  have hs := DyadicAnchoredSinePairs.scale_pos ht
  let d := meshStep T q n
  have hd : 0 ≤ d := by unfold d meshStep; positivity
  have he (t : ℝ) : grid n T (q / unfoldingScale T) t =
      (∑ A ∈ (Finset.range (2 ^ n)).powerset, (1 - jointSign T d A t)) / 2^(2^n : ℕ) := by
    have h := grid_eq_signGrid ht0 hd n t
    rw [show (2:ℝ)^n*d = q / unfoldingScale T from mul_div_cancel₀ _ (by positivity),
      signGrid_expand] at h
    exact h
  simp only [parityMass, he, integral_div, jointDefect]
  rw [integral_finsetSum _ (fun A ha =>
    integrable_jointSign_defect ht0 hd (n := n) (Finset.mem_powerset.mp ha)),
    ← Finset.sum_div, ← Finset.mul_sum]
  unfold d
  ring

/-- Each of the three possible endpoint pairs is tested. Exactly two
pairs disagree on every detected start. -/
theorem grid_one_pairs {T h : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h) (t : ℝ) :
    grid 1 T h t =
      (grid 0 T (h/2) t + grid 0 T (h/2) (t+h/2) + grid 0 T h t) / 2 := by
  have hp := div_nonneg hh (by norm_num : (0:ℝ) ≤ 2)
  simp only [grid, pulse_blockSign ht hp, pulse_blockSign ht hh,
    show t+h/2+h/2 = t+h by ring]
  rcases blockSign_cases T t with a|a <;>
    rcases blockSign_cases T (t+h/2) with b|b <;>
    rcases blockSign_cases T (t+h) with c|c <;> norm_num [a,b,c]

private theorem integrable_pulse {T h : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h) :
    Integrable (grid 0 T h) := by
  have hi := integrable_jointSign_defect ht hh (n := 0) (A := {0}) (by simp)
  have he : grid 0 T h = fun t => (1 - jointSign T h {0} t) / 2 := by
    funext t
    rw [grid, pulse_blockSign ht hh]
    simp [jointSign, endpointSigns]
  rw [he]
  exact hi.div_const _

/-- At two cells all correlations are two-point correlations. -/
theorem parityMass_one {T q : ℝ} (ht : 1 < T) (hq : 0 ≤ q) :
    parityMass T q 1 = parityMass T (q/2) 0 + parityMass T q 0 / 2 := by
  have ht0 := (zero_lt_one.trans ht).le
  have hh := div_nonneg hq (DyadicAnchoredSinePairs.scale_pos ht).le
  have hi := integrable_pulse ht0 (div_nonneg hh (by norm_num : (0:ℝ) ≤ 2))
  have hj := hi.comp_add_right (q / unfoldingScale T / 2)
  have hk : Integrable (fun t => grid 0 T (q / unfoldingScale T / 2) t +
      grid 0 T (q / unfoldingScale T / 2) (t + q / unfoldingScale T / 2)) := hi.add hj
  simp only [parityMass, grid_one_pairs ht0 hh]
  rw [integral_div, integral_add hk (integrable_pulse ht0 hh), integral_add hi hj,
    integral_add_right_eq_self, div_right_comm q 2]
  ring

/-- At every fixed or moving lag the unweighted sign defect lies in
[0,2q], and the two-sided error from 2q is exactly controlled by the
strike-one loss up to a factor two. -/
theorem pair_defect_bounds {T q : ℝ} (ht : 1 < T) (hq : 0 ≤ q)
    (hm : 0 < (Ncount T (2 * T) : ℝ)) :
    let J := jointDefect T (q / unfoldingScale T) {0}
    0 ≤ J ∧ 2 * potential 1 T 1 q ≤ 2*q-J ∧ 2*q-J ≤ 4 * potential 1 T 1 q := by
  have h0 := (zero_lt_one.trans ht).le
  have hs := DyadicAnchoredSinePairs.scale_pos ht
  have hd := div_nonneg hq hs.le
  have hi := jointSign_bound h0 hd (n := 0) (A := {0}) (by simp)
  have he : jointDefect T (q / unfoldingScale T) {0} = 2 * parityMass T q 0 := by
    have hf (t) : 1 - jointSign T (q / unfoldingScale T) {0} t =
        2 * grid 0 T (q / unfoldingScale T) t := by
      rw [grid, pulse_blockSign h0 hd]
      simp [jointSign, endpointSigns]
      ring
    simp only [jointDefect, hf, integral_const_mul, parityMass]
    ring
  have hb := parity_sandwich ht hq 0
  rw [occupiedMass, potential_zeroStrike zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty
    ht hm hq, pow_zero, one_mul, div_one] at hb
  refine ⟨div_nonneg (mul_nonneg hs.le (integral_nonneg fun t => (hi t).1)) hm.le, ?_⟩
  rw [he]
  constructor <;> linarith [hb.1, hb.2]

theorem parityMass_subadd {T q r : ℝ} (ht : 1 < T) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    parityMass T (q+r) 0 ≤ parityMass T q 0 + parityMass T r 0 := by
  have ht0 := (zero_lt_one.trans ht).le
  have hs := (DyadicAnchoredSinePairs.scale_pos ht).le
  let a := q / unfoldingScale T
  let b := r / unfoldingScale T
  have ha : 0 ≤ a := div_nonneg hq hs
  have hb : 0 ≤ b := div_nonneg hr hs
  have h (t : ℝ) : grid 0 T (a+b) t ≤ grid 0 T a t + grid 0 T b (t+a) := by
    rw [grid, grid, grid, pulse_blockSign ht0 (add_nonneg ha hb), pulse_blockSign ht0 ha,
      pulse_blockSign ht0 hb, ← add_assoc]
    rcases blockSign_cases T t with e|e <;>
      rcases blockSign_cases T (t+a) with f|f <;>
      rcases blockSign_cases T (t+a+b) with g|g <;> norm_num [e,f,g]
  have hi := integrable_pulse ht0 ha
  have hj := (integrable_pulse ht0 hb).comp_add_right a
  have hm := integral_mono (integrable_pulse ht0 (add_nonneg ha hb)) (hi.add hj) h
  change (∫ t, grid 0 T (a+b) t) ≤ ∫ t, grid 0 T a t + grid 0 T b (t+a) at hm
  rw [integral_add hi hj, integral_add_right_eq_self] at hm
  simp only [parityMass]
  rw [add_div q r]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hs)
    (Nat.cast_nonneg (Ncount T (2*T)))).trans_eq ?_
  rw [mul_add, add_div]

theorem parityMass_bounds {T q : ℝ} (ht : 1 < T) (hm : 0 < (Ncount T (2 * T) : ℝ))
    (hq : 0 ≤ q) : 0 ≤ parityMass T q 0 ∧ parityMass T q 0 ≤ q := by
  have hs := (DyadicAnchoredSinePairs.scale_pos ht).le
  have hb := (parity_sandwich ht hq 0).1
  rw [occupiedMass, potential_zeroStrike zero_lt_one
    ActualZeroReciprocalConstant.cutoff_one_empty ht hm hq] at hb
  refine ⟨?_, hb.trans (sub_le_self _ (potential_nonneg _ _ _ _ ht))⟩
  exact div_nonneg (mul_nonneg hs (integral_nonneg fun t =>
    (grid_bounds 0 (zero_lt_one.trans ht).le (div_nonneg hq hs) t).1)) hm.le

/-- A single detected lag u ≤ Q controls every smaller test lag q.
The loss q is just the residual interval after floor(u/q) steps. -/
theorem parityMass_transfer {T q u Q : ℝ} (ht : 1 < T)
    (hm : 0 < (Ncount T (2 * T) : ℝ)) (hq : 0 < q) (hu : 0 ≤ u) (hQ : u ≤ Q) :
    q * (parityMass T u 0 - q) ≤ Q * parityMass T q 0 := by
  have hn (k : ℕ) : parityMass T (k*q) 0 ≤ k * parityMass T q 0 := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      exact (parityMass_bounds ht hm le_rfl).2
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
      exact (parityMass_subadd ht (q := (k:ℝ)*q) (by positivity) hq.le).trans
        (add_le_add ih le_rfl)
  let k := ⌊u / q⌋₊
  have h1 : (k:ℝ)*q ≤ u := (le_div_iff₀ hq).mp (Nat.floor_le (div_nonneg hu hq.le))
  have h2 : u < ((k:ℝ)+1)*q := (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one _)
  have hd := sub_nonneg.mpr h1
  have h := parityMass_subadd ht (show 0 ≤ (k:ℝ)*q by positivity) hd
  rw [show (k:ℝ)*q + (u-k*q) = u by ring] at h
  calc
    _ ≤ q * (k * parityMass T q 0) := by
      apply mul_le_mul_of_nonneg_left _ hq.le
      linarith only [h,hn k,(parityMass_bounds ht hm hd).2,h2]
    _ = (k*q) * parityMass T q 0 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h1.trans hQ) (parityMass_bounds ht hm hq.le).1

/-- Young's inequality at a free scale, integrated without discarding
the two sign classes. The weight can be supported inside the dyadic block. -/
theorem weighted_pulse_bound {T h : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h)
    (w : ℝ → ℝ) (hw : Integrable (fun t => w t ^ 2))
    (hwp : Integrable (fun t => 2 * w t * grid 0 T h t)) (b : ℝ) :
    b * (∫ t, 2 * w t * grid 0 T h t) ≤
      (∫ t, w t ^ 2) + b^2 * ∫ t, grid 0 T h t := by
  have hp := integrable_pulse ht hh
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hw (hp.const_mul _)]
  apply integral_mono (hwp.const_mul _) (hw.add (hp.const_mul _))
  intro t
  change b * (2 * w t * grid 0 T h t) ≤ w t ^ 2 + b^2 * grid 0 T h t
  rw [grid, pulse_blockSign ht hh]
  rcases blockSign_cases T t with a|a <;> rcases blockSign_cases T (t+h) with c|c <;>
    rw [a,c] <;> nlinarith [sq_nonneg (w t - b),sq_nonneg (w t)]

/-- A mollified sign disagreement of size A and second moment at most
B force a sign-change set of measure at least A²/(4B). -/
theorem weighted_pulse_lower {T h A B : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h)
    (w : ℝ → ℝ) (hw : Integrable (fun t => w t ^ 2))
    (hwp : Integrable (fun t => 2 * w t * grid 0 T h t)) (ha : 0 < A) (hb : 0 < B)
    (hA : A ≤ ∫ t, 2 * w t * grid 0 T h t) (hB : (∫ t, w t ^ 2) ≤ B) :
    A^2 / (4*B) ≤ ∫ t, grid 0 T h t := by
  have he := (mul_le_mul_of_nonneg_left hA (show 0 ≤ 2*B/A by positivity)).trans
    (weighted_pulse_bound ht hh w hw hwp (2*B/A))
  have h' := he.trans (add_le_add hB le_rfl)
  field_simp at h' ⊢
  linarith

end RiemannResearch.Analysis.FixedRankContour
