import RiemannResearch.Analysis.PrimeWordTowerMoments
import RiemannResearch.NumberTheory.PrimePairEulerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# One-ordinate lag-two trace

Formalizes the reduction in the Prime Pair Correlation notebook, entry
kpz-hour-20261217-03, following *Prime deletions and the signed Haar test*,
pp. 5–6, 12–13. The explicit-formula estimates are hypotheses.
A label represents a block and one occurrence of a zero, allowing repeats.
-/

noncomputable section
open Filter Finset Real
open scoped Topology
namespace RiemannResearch.Analysis.OneOrdinate
open PrimeWordSampling
open RiemannResearch.NumberTheory.PrimePairEulerProduct

/-- Include p+2 even if it lies just beyond the upper endpoint. -/
def twins (x : ℝ) : ℝ := twinCount (Icc 1 ⌊x⌋₊)

def scale (x : ℝ) : ℝ := x / (log x)^2

private theorem double_up : Tendsto (fun x : ℝ => 2 * x) atTop atTop := by
  exact tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)

private theorem scale_ratio :
    Tendsto (fun x => scale (2 * x) / scale x) atTop (𝓝 2) := by
  have h := (tendsto_const_nhds (x := log 2)).div_atTop Real.tendsto_log_atTop
  have g := (tendsto_const_nhds (x := (2:ℝ))).div
    ((h.add (tendsto_const_nhds (x := (1:ℝ)))).pow 2) (by norm_num)
  norm_num at g
  apply g.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx' : 0 < x := by linarith
  have hl := log_pos hx
  change 2 / (log 2 / log x + 1)^2 = _
  unfold scale
  rw [log_mul (by norm_num) hx'.ne']
  have ht : 0 < log 2 + log x := add_pos (log_pos (by norm_num)) hl
  field_simp

private theorem twins_mono : Monotone twins := by
  intro x y h
  unfold twins twinCount
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_Icc] at hi ⊢
  exact ⟨⟨hi.1.1, hi.1.2.trans (Nat.floor_mono h)⟩, hi.2⟩

private theorem inv_scale :
    Tendsto (fun x => (scale x)⁻¹) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp Real.tendsto_log_atTop
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp [scale, exp_neg, exp_log hx, div_eq_mul_inv]


private theorem from_blocks {c : ℝ}
    (h : Tendsto (fun x => (twins (2 * x) - twins x) / scale x) atTop (𝓝 c)) :
    Tendsto (fun x => twins x / scale x) atTop (𝓝 c) := by
  let e := fun x => twins x - c * scale x
  have hstep : Tendsto (fun x => (e (2 * x) - e x) / scale x) atTop (𝓝 0) := by
    have hh := h.sub (tendsto_const_nhds (x := c) |>.mul
      (scale_ratio.sub (tendsto_const_nhds (x := (1:ℝ)))))
    rw [show c - c * (2-1) = 0 by ring] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have hs : 0 < scale x := div_pos (by linarith) (pow_pos (log_pos hx) _)
    dsimp [e]
    field_simp
    ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (((eventually_ge_atTop (2:ℝ)).and
    (scale_ratio.eventually (Ioi_mem_nhds (by norm_num : (3:ℝ)/2 < 2)))).and
      (Metric.tendsto_nhds.1 hstep (ε/4) (by positivity)))
  have hN2 : 2 ≤ N := (hN N le_rfl).1.1
  have hp : ∀ x ≥ N, 0 < scale x := by
    intro x hx
    exact div_pos (by linarith) (pow_pos (log_pos (by linarith)) _)
  let C := twins (2 * N) + |c| * (2 * N / (log 2)^2)
  have hb : ∀ m : ℕ, ∀ x : ℝ, N ≤ x → x ≤ m → |e x| ≤ C + ε/2 * scale x := by
    intro m
    induction m with
    | zero =>
      intro x hx hm
      norm_num at hm
      linarith
    | succ m ih =>
      intro x hx hm
      push_cast at hm
      by_cases hu : x ≤ 2 * N
      · have hs : scale x ≤ 2 * N / (log 2)^2 := by
          have h₂ : 0 < log 2 := log_pos (by norm_num)
          unfold scale
          gcongr
          linarith
        have ht : 0 ≤ twins x := by unfold twins; positivity
        apply le_trans (abs_sub _ _)
        rw [abs_of_nonneg ht, abs_mul, abs_of_pos (hp x hx)]
        exact (add_le_add (twins_mono hu) (mul_le_mul_of_nonneg_left hs (abs_nonneg c))).trans
          (le_add_of_nonneg_right (mul_nonneg (by positivity) (hp x hx).le))
      · let y := x/2
        have hy : N ≤ y := by dsimp [y]; linarith
        have hi := ih y hy (by dsimp [y]; linarith)
        have hr : 3/2 < scale (2 * y) / scale y := (hN y hy).1.2
        have hd := (hN y hy).2
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (hp y hy)] at hd
        have he := (div_lt_iff₀ (hp y hy)).mp hd
        have hg := (lt_div_iff₀ (hp y hy)).mp hr
        rw [← show 2 * y=x by dsimp [y]; ring]
        calc
          _ ≤ |e (2 * y) - e y| + |e y| := by simpa using abs_add_le (e (2 * y) - e y) (e y)
          _ ≤ _ := by nlinarith [mul_lt_mul_of_pos_left hg hε]
  have hc := (tendsto_const_nhds (x := C)).mul inv_scale
  rw [mul_zero] at hc
  filter_upwards [eventually_ge_atTop N, hc.eventually (Iio_mem_nhds (show 0 < ε/2 by positivity))]
    with x hx hc'
  obtain ⟨m,hm⟩ := exists_nat_gt x
  have hc'' : C / scale x < ε/2 := by simpa only [div_eq_mul_inv] using hc'
  rw [Real.dist_eq, div_sub' (hp x hx).ne', mul_comm (scale x) c, abs_div, abs_of_pos (hp x hx)]
  apply (div_lt_iff₀ (hp x hx)).mpr
  have bound := hb m x hx hm.le
  unfold e at bound
  linarith [(div_lt_iff₀ (hp x hx)).mp hc'']

theorem blocks_iff {c : ℝ} :
    Tendsto (fun x => (twins (2 * x) - twins x) / scale x) atTop (𝓝 c) ↔
    Tendsto (fun x => twins x / scale x) atTop (𝓝 c) := by
  refine ⟨from_blocks, fun h => ?_⟩
  have h' := ((h.comp double_up).mul scale_ratio).sub h
  rw [show c * 2-c=c by ring] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hp : 0 < scale (2 * x) := div_pos (by linarith) (pow_pos (log_pos (by linarith)) _)
  change twins (2 * x) / scale (2 * x) * (scale (2 * x) / scale x) - twins x / scale x = _
  rw [sub_div]
  congr 1
  rw [← mul_div_assoc, div_mul_cancel₀ _ hp.ne']

/-- The two competing scores are the distinguished row and the best of all others. -/
def response (u v before after : ℝ) : ℝ :=
  if max (u+before) v > max (u+after) v then 1 else 0

theorem response_eq {u v before after : ℝ} {r : ℕ}
    (win : v < u) (ha : 0 ≤ after) (hb : after ≤ before)
    (step : after < before ↔ r.Prime) :
    response u v before after = primeBit r := by
  unfold response primeBit
  rw [max_eq_left (show v ≤ u + before by linarith),
      max_eq_left (show v ≤ u + after by linarith)]
  simp only [gt_iff_lt, add_lt_add_iff_left, step]

/-- A block and a zero occurrence. The base weight includes the Haar window,
    row gate and density correction. Zero weights require no winning condition. -/
structure Reading where
  sites : Finset ℕ
  gamma : ℝ
  anchor : ℝ
  weight : ℝ
  row : ℝ
  other : ℝ
  before : ℕ → ℝ
  after : ℕ → ℝ
  nonneg : 0 ≤ weight
  win : weight ≠ 0 → other < row
  cut : ∀ r ∈ sites, 0 ≤ after r ∧ after r ≤ before r ∧ (after r < before r ↔ r.Prime)

def Reading.mark (b : Reading) (r : ℕ) :=
  response b.row b.other (b.before r) (b.after r)

def Reading.power (b : Reading) (f : ℕ → ℝ) : ℝ :=
  (∑ r ∈ b.sites, f r * cos (b.gamma * log r))^2 +
  (∑ r ∈ b.sites, f r * sin (b.gamma * log r))^2

def Reading.mass (b : Reading) := b.weight * b.power b.mark

def Reading.angle (b : Reading) := 2 * b.gamma/b.anchor

theorem Reading.mass_eq (b : Reading) : b.mass = b.weight * b.power primeBit := by
  by_cases h : b.weight = 0
  · simp [Reading.mass, h]
  have hs : ∀ r ∈ b.sites, b.mark r = primeBit r := by
    intro r hr
    obtain ⟨ha,hb,hc⟩ := b.cut r hr
    exact response_eq (b.win h) ha hb hc
  unfold Reading.mass Reading.power
  congr 1
  apply congrArg₂ (· + ·)
  · exact congrArg (fun z : ℝ => z^2) (sum_congr rfl fun r hr => by rw [hs r hr])
  · exact congrArg (fun z : ℝ => z^2) (sum_congr rfl fun r hr => by rw [hs r hr])

theorem Reading.mass_nonneg (b : Reading) : 0 ≤ b.mass :=
  mul_nonneg b.nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Finite list indices preserve repeated ordinates. -/
abbrev Experiment := ℝ → ℕ → Reading

variable (b : Experiment) (labels : ℝ → Finset ℕ)

def total (x : ℝ) := ∑ i ∈ labels x, (b x i).mass

def moment (x : ℝ) :=
  ∑ i ∈ labels x, (b x i).mass * cos (b x i).angle

def scaledCos (x : ℝ) := log x * (moment b labels x / total b labels x)

/-- Oriented Haar character. The sine cross terms cancel only after summation. -/
def Reading.rowValue (u : Reading) (r : ℕ) : ℝ :=
  if r ∈ u.sites then
    ∑ s ∈ u.sites, u.weight * primeBit s *
      cos (u.angle + (u.gamma * log r - u.gamma * log s))
  else 0

theorem Reading.expand (u : Reading) :
    u.mass * cos u.angle = ∑ r ∈ u.sites, primeBit r * u.rowValue r := by
  rw [u.mass_eq]
  let C := ∑ r ∈ u.sites, primeBit r * cos (u.gamma * log r)
  let S := ∑ r ∈ u.sites, primeBit r * sin (u.gamma * log r)
  have inner : ∀ r ∈ u.sites, u.rowValue r =
      u.weight * (cos u.angle * (cos (u.gamma * log r) * C + sin (u.gamma * log r) * S) -
      sin u.angle * (sin (u.gamma * log r) * C - cos (u.gamma * log r) * S)) := by
    intro r hr
    rw [Reading.rowValue, if_pos hr]
    dsimp [C,S]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    rw [Real.cos_add, Real.cos_sub, Real.sin_sub]
    ring
  let a := u.weight * (cos u.angle * C + sin u.angle * S)
  let d := u.weight * (cos u.angle * S - sin u.angle * C)
  calc
    _ = C * a + S * d := by
      change u.weight * (C^2 + S^2) * _ = _
      dsimp only [a,d]
      ring
    _ = _ := by
      unfold C S
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro r hr
      rw [inner r hr]
      dsimp only [a,d]
      ring

def window (x : ℝ) := Ioc ⌊x⌋₊ ⌊2 * x⌋₊

theorem block_exact {x : ℝ} (hx : 0 ≤ x) :
    twins (2 * x) - twins x = ∑ r ∈ window x, primeBit r * primeBit (r + 2) := by
  have hsub : Icc 1 ⌊x⌋₊ ⊆ Icc 1 ⌊2 * x⌋₊ := by
    intro r hr
    simp only [mem_Icc] at hr ⊢
    exact ⟨hr.1, hr.2.trans (Nat.floor_mono (by linarith : x ≤ 2 * x))⟩
  have he : ∀ y : ℝ, twins y = ∑ r ∈ Icc 1 ⌊y⌋₊, primeBit r * primeBit (r + 2) := by
    intro y
    unfold twins twinCount
    rw [← sum_boole]
    apply sum_congr rfl
    intro r _
    simp [primeBit, ← ite_and, and_comm]
  have hw : Icc 1 ⌊2 * x⌋₊ \ Icc 1 ⌊x⌋₊ = window x := by
    ext i
    simp only [Finset.mem_sdiff, mem_Icc, window, mem_Ioc]
    omega
  rw [he, he, ← sum_sdiff_eq_sub hsub, hw]

/-- Signed row residual including missing partners at all block boundaries. -/
def rowError (x : ℝ) (r : ℕ) :=
  (∑ i ∈ labels x, (b x i).rowValue r) - primeBit (r + 2)

theorem moment_exact {x : ℝ} (hx : 0 ≤ x)
    (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x) :
    moment b labels x - (twins (2 * x) - twins x) =
      ∑ r ∈ window x, primeBit r * rowError b labels x r := by
  have ee : moment b labels x = ∑ i ∈ labels x,
      ∑ r ∈ window x, primeBit r * (b x i).rowValue r := by
    apply sum_congr rfl
    intro i hi
    rw [Reading.expand]
    apply sum_subset (hw i hi)
    intro r _ hr
    simp [Reading.rowValue, hr]
  rw [ee, sum_comm, block_exact hx, ← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  rw [rowError, mul_sub, mul_sum]

/-- The two signs are kept separate after the sum over labels. A missing
right-hand partner can cost a unit of deficit. -/
def rowExcess (x : ℝ) : ℝ :=
  ∑ r ∈ window x, primeBit r * max (rowError b labels x r) 0

def rowDeficit (x : ℝ) : ℝ :=
  ∑ r ∈ window x, primeBit r * max (-rowError b labels x r) 0

/-- Exact signed error, including the last two sites of every block. -/
theorem moment_balance {x : ℝ} (hx : 0 ≤ x)
    (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x) :
    moment b labels x - (twins (2 * x) - twins x) =
      rowExcess b labels x - rowDeficit b labels x := by
  rw [moment_exact b labels hx hw, rowExcess, rowDeficit, ← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  rw [← mul_sub]
  congr 1
  rcases le_total 0 (rowError b labels x r) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

/-- A threshold between the signed error and that error plus one separates
empty dyadic blocks from occupied ones. Take `cut j = 1/2` for rounding,
or `cut j = rowExcess b labels (2^j)` when the deficit is below one.
The upper bound may be attained because the crossing is strict. -/
theorem twins_iff_dyadic_threshold {M : ℕ} {cut : ℕ → ℝ}
    (hw : ∀ j ≥ M, ∀ i ∈ labels (2^j), (b (2^j) i).sites ⊆ window (2^j))
    (he : ∀ j ≥ M,
      let e := rowExcess b labels (2^j) - rowDeficit b labels (2^j)
      cut j - 1 < e ∧ e ≤ cut j) :
    Twins ↔ ∀ N : ℕ, ∃ j ≥ N, cut j < moment b labels (2^j) := by
  let t : ℕ → ℝ := fun j => twinCount (dyadic j)
  have ht : Twins ↔ ∀ N : ℕ, ∃ j ≥ N, 1 / 2 < t j :=
    twins_iff_moments (M := M) (z := t) (by intro j _; norm_num [t])
  have same : ∀ j ≥ M, 1 / 2 < t j ↔ cut j < moment b labels (2^j) := by
    intro j hj
    have hwj : window ((2 : ℝ)^j) = dyadic j := by
      have hp : (2 : ℝ)^j = ↑((2 : ℕ)^j) := by norm_cast
      rw [window, hp, mul_comm, dyadic, Nat.floor_natCast]
      rw [show (↑((2 : ℕ)^j) : ℝ) * 2 = ↑((2 : ℕ)^j * 2) by norm_cast,
        Nat.floor_natCast]
    have hx : 0 ≤ (2 : ℝ)^j := by positivity
    have h := moment_balance b labels hx (hw j hj)
    rw [block_exact hx, hwj, ← count_bits] at h
    obtain ⟨hl, hu⟩ := he j hj
    dsimp [t]
    by_cases hz : twinCount (dyadic j) = 0
    · rw [hz, Nat.cast_zero] at h ⊢
      constructor <;> intro hlt <;> linarith
    · have hone : 1 ≤ (twinCount (dyadic j) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      constructor <;> intro hlt <;> linarith
  rw [ht]
  constructor
  · intro h N
    obtain ⟨j,hj,hc⟩ := h (max N M)
    exact ⟨j,(max_le_iff.mp hj).1,(same j (max_le_iff.mp hj).2).mp hc⟩
  · intro h N
    obtain ⟨j,hj,hc⟩ := h (max N M)
    exact ⟨j,(max_le_iff.mp hj).1,(same j (max_le_iff.mp hj).2).mpr hc⟩

/-- A finite budget for a uniform per-row approximation away from cut edges.
The exception set can include the last two sites of each block. -/
theorem moment_bound {x δ : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ δ)
    (hw : ∀ i ∈ labels x, (b x i).sites ⊆ window x)
    (edge : Finset ℕ)
    (he : ∀ r ∈ window x, r.Prime →
      |rowError b labels x r| ≤ δ + if r ∈ edge then 1 else 0) :
    |moment b labels x - (twins (2 * x) - twins x)| ≤
      ((window x).card : ℝ) * δ + (edge.card : ℝ) := by
  rw [moment_exact b labels hx hw]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ window x, (δ + if r ∈ edge then (1:ℝ) else 0) := by
      apply sum_le_sum
      intro r hr
      by_cases hp : r.Prime
      · rw [primeBit, if_pos hp, one_mul]
        exact he r hr hp
      · simp only [primeBit, if_neg hp, zero_mul, abs_zero]
        exact add_nonneg hd (by split <;> norm_num)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole]
      apply add_le_add le_rfl
      apply Nat.cast_le.mpr
      exact card_le_card fun r hr => (mem_filter.mp hr).2

/-- The two estimates still needed from analysis. The first includes the
prime number theorem. The second measures the signed reconstruction error. -/
structure Estimates : Prop where
  zero_lag : Tendsto (fun x => total b labels x * log x / x) atTop (𝓝 1)
  two_lag : Tendsto (fun x => (moment b labels x - (twins (2 * x) - twins x)) / scale x)
    atTop (𝓝 0)

theorem eventually_positive (h : Estimates b labels) :
    ∀ᶠ x in atTop, 0 < total b labels x := by
  filter_upwards [eventually_gt_atTop (1:ℝ), h.zero_lag.eventually
    (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))] with x hx ht
  have hs : 0 < total b labels x * log x / x := ht
  have hh := (div_pos_iff_of_pos_right (by linarith : 0 < x)).mp hs
  exact (mul_pos_iff_of_pos_right (log_pos hx)).mp hh

/-- A sufficient input formulated entirely as a zero-lag normalization
and a signed Fourier remainder, without a twin asymptotic. -/
theorem estimates_of_rows
    (hw : ∀ᶠ x in atTop, ∀ i ∈ labels x, (b x i).sites ⊆ window x)
    (hz : Tendsto (fun x => total b labels x * log x / x) atTop (𝓝 1))
    (he : Tendsto (fun x => (∑ r ∈ window x, primeBit r * rowError b labels x r) /
      scale x) atTop (𝓝 0)) : Estimates b labels := by
  refine ⟨hz, he.congr' ?_⟩
  filter_upwards [hw, eventually_ge_atTop (0:ℝ)] with x hs hx
  rw [moment_exact b labels hx hs]

/-- The unweighted Hardy–Littlewood count with the actual singular series. -/
def HardyLittlewoodTwo : Prop :=
  Tendsto (fun x => twins x / scale x) atTop (𝓝 (2 * twinPrimeConstant))

theorem cosine_iff (h : Estimates b labels) :
    Tendsto (scaledCos b labels) atTop (𝓝 (2 * twinPrimeConstant)) ↔ HardyLittlewoodTwo := by
  unfold HardyLittlewoodTwo
  rw [← blocks_iff]
  have ident : ∀ᶠ x in atTop, scaledCos b labels x * (total b labels x * log x / x) =
      moment b labels x / scale x := by
    filter_upwards [eventually_positive b labels h, eventually_gt_atTop (1:ℝ)] with x ht hx
    have hx' : 0 < x := by linarith
    have hl := log_pos hx
    unfold scaledCos scale
    field_simp
  constructor
  · intro ha
    have hg := (ha.mul h.zero_lag).sub h.two_lag
    rw [mul_one, sub_zero] at hg
    apply hg.congr'
    filter_upwards [ident] with x hi
    rw [hi, sub_div]
    ring
  · intro ha
    have hg := (h.two_lag.add ha).div h.zero_lag one_ne_zero
    rw [zero_add, div_one] at hg
    apply hg.congr'
    filter_upwards [ident, eventually_positive b labels h,
      eventually_gt_atTop (1:ℝ)] with x hi ht hx
    have hx' : 0 < x := by linarith
    have hl := log_pos hx
    change ((_ - _) / scale x + _ / scale x) / _ = _
    rw [← add_div, sub_add_cancel, ← hi, mul_div_cancel_right₀ _ (by positivity)]

/-- Only overcounting needs an upper bound. The bound and its strict
crossing must hold on the same unbounded set of blocks. -/
theorem unbounded_twins_of_margin {z upper : ℝ → ℝ}
    (rise : ∃ᶠ x in atTop, z x - (twins (2 * x) - twins x) ≤ upper x ∧ upper x < z x) :
    ∀ N : ℕ, ∃ p > N, Nat.Prime p ∧ Nat.Prime (p + 2) := by
  intro N
  obtain ⟨x,hx,he,hr⟩ := frequently_atTop.mp rise (N : ℝ)
  rw [block_exact ((Nat.cast_nonneg N).trans hx), ← count_bits] at he
  have hpos : 0 < (twinCount (window x) : ℝ) := by linarith
  have hc : 0 < twinCount (window x) := by exact_mod_cast hpos
  obtain ⟨p,hp⟩ := card_pos.mp hc
  obtain ⟨hm,hp,hq⟩ := mem_filter.mp hp
  exact ⟨p,lt_of_le_of_lt (Nat.le_floor hx) (mem_Ioc.mp hm).1,hp,hq⟩

/-- No normalization, limit, fixed gain or control of negative errors is needed. -/
theorem unbounded_twins_of_row_surplus
    (rise : ∃ᶠ x in atTop, (∀ i ∈ labels x, (b x i).sites ⊆ window x) ∧
      rowExcess b labels x < moment b labels x) :
    ∀ N : ℕ, ∃ p > N, Nat.Prime p ∧ Nat.Prime (p + 2) := by
  apply unbounded_twins_of_margin (z := moment b labels) (upper := rowExcess b labels)
  rw [frequently_atTop]
  intro a
  obtain ⟨x,hx,hw,hr⟩ := frequently_atTop.mp rise (max a 0)
  obtain ⟨ha,h0⟩ := max_le_iff.mp hx
  refine ⟨x,ha,?_,hr⟩
  rw [moment_balance b labels h0 hw]
  apply sub_le_self
  apply sum_nonneg
  intro r _
  exact mul_nonneg (by unfold primeBit; split <;> norm_num) (le_max_right _ _)

/-- The normalized criterion follows by using half of the fixed gain
as a one-sided error budget on the scale of the count. -/
theorem unbounded_twins (h : Estimates b labels) {δ : ℝ} (hd : 0 < δ)
    (rise : ∃ᶠ x in atTop, δ ≤ scaledCos b labels x) :
    ∀ N : ℕ, ∃ p > N, Nat.Prime p ∧ Nat.Prime (p + 2) := by
  apply unbounded_twins_of_margin (z := moment b labels) (upper := fun x => δ/2 * scale x)
  rw [frequently_atTop]
  intro a
  obtain ⟨x,hr,ha,hx,ht,hz,he⟩ := (rise.and_eventually
    ((eventually_ge_atTop a).and ((eventually_gt_atTop (1:ℝ)).and
      ((eventually_positive b labels h).and
        ((h.zero_lag.eventually (Ioi_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))).and
          (h.two_lag.eventually (Iio_mem_nhds (show (0:ℝ) < δ/2 by positivity)))))))).exists
  have hl := log_pos hx
  have hp : 0 < x := by linarith
  have hs : 0 < scale x := div_pos hp (pow_pos hl _)
  have hz' : 1/2 < total b labels x * log x / x := hz
  have he' : (moment b labels x - (twins (2 * x) - twins x)) / scale x < δ/2 := he
  refine ⟨x,ha,((div_lt_iff₀ hs).mp he').le,(lt_div_iff₀ hs).mp ?_⟩
  have hid : moment b labels x / scale x =
      scaledCos b labels x * (total b labels x * log x / x) := by
    unfold scaledCos scale
    field_simp
  rw [hid]
  nlinarith

end RiemannResearch.Analysis.OneOrdinate
