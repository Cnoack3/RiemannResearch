import RiemannResearch.RH.BurnolTraceMobiusWindow

/-!
# A cubic cutoff for finite legal Möbius trials

The first fitted site range, last row cutoff and far-tail cutoff have sizes
N, N² and N³. The finite distribution of row cutoffs is specified by its
survival function. Its first moment gives the unconditional 16/N tail bound.
The unnormalised Mellin obstruction applies to every fixed right zero. This
is a deterministic Pareto estimate. No edge or passage law is assumed.
-/

noncomputable section
open Filter
open scoped Topology BigOperators

namespace RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow
open RiemannResearch.RH.Pareto
open CoefficientStabilization PrimePowerSchur

def survival (N y : ℕ) : ℝ :=
  ((N:ℝ)*((N:ℝ)+1)) / ((y:ℝ)*((y:ℝ)+1))

def weight (N y : ℕ) : ℝ := survival N y - survival N (y+1)

def avg (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  survival N (N^2)*f (N^2) + ∑ y ∈ Finset.Ico N (N^2), weight N y * f y

private theorem head_le_cap (N : ℕ) : N ≤ N^2 := by cases N <;> nlinarith

private theorem survival_nonneg (N y : ℕ) : 0 ≤ survival N y := by
  unfold survival
  positivity

private theorem weight_formula (N y : ℕ) (hy : 0 < y) :
    weight N y = 2*((N:ℝ)*((N:ℝ)+1)) /
      ((y:ℝ)*((y:ℝ)+1)*((y:ℝ)+2)) := by
  have hy' : (0:ℝ) < y := Nat.cast_pos.mpr hy
  unfold weight survival
  push_cast
  field_simp
  ring

private theorem weight_nonneg (N y : ℕ) (hy : 0 < y) : 0 ≤ weight N y := by
  rw [weight_formula N y hy]
  positivity

private theorem telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ y ∈ Finset.Ico a b, (f y - f (y+1))) = f a - f b := by
  simpa only [neg_sub_neg] using Finset.sum_Ico_sub (fun y => -f y) hab

theorem avg_one {N : ℕ} (hN : 0 < N) : avg N (fun _ => 1) = 1 := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  simp only [avg,mul_one,weight,telescope (survival N) (head_le_cap N)]
  have h : survival N N = 1 := div_self (by positivity)
  linarith

/-- The last row receives the whole survival probability at the cap. -/
theorem avg_index {N : ℕ} (hN : 0 < N) :
    avg N (fun y => (y:ℝ)) = 2*(N:ℝ)-(N:ℝ)*((N:ℝ)+1)/((N:ℝ)^2+1) := by
  let A := (N:ℝ)*((N:ℝ)+1)
  let f := fun y : ℕ => 2*A/((y:ℝ)+1)
  have hi : (∑ y ∈ Finset.Ico N (N^2), weight N y * (y:ℝ)) = f N - f (N^2) := by
    rw [← telescope f (head_le_cap N)]
    apply Finset.sum_congr rfl
    intro y hy
    have h := hN.trans_le (Finset.mem_Ico.mp hy).1
    have hr : (0:ℝ) < y := Nat.cast_pos.mpr h
    rw [weight_formula N y h]
    dsimp [f,A]
    push_cast
    field_simp
    ring
  unfold avg
  rw [hi]
  dsimp [f,A,survival]
  push_cast
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  field_simp
  ring

def trial (N : ℕ) : ThresholdHilbert :=
  survival N (N^2) • canonicalMobiusHilbert (N^2) +
    ∑ y ∈ Finset.Ico N (N^2), weight N y • canonicalMobiusHilbert y

def value (N j : ℕ) : ℝ := avg N fun y => canonicalMobiusHead y j

theorem trial_legal (N : ℕ) : trial N ∈ CoefficientStabilization.closedSpace := by
  exact closedSpace.add_mem (closedSpace.smul_mem _ (canonicalMobiusHilbert_mem_closedSpace _))
    (closedSpace.sum_mem fun y _ =>
      closedSpace.smul_mem _ (canonicalMobiusHilbert_mem_closedSpace y))

theorem trial_value (N j : ℕ) : hilbertSequence (trial N) j = value N j := by
  change hilbertSequenceLinear (trial N) j = _
  have he (y : ℕ) : hilbertSequenceLinear (canonicalMobiusHilbert y) j = canonicalMobiusHead y j :=
    congrFun (canonicalMobiusHilbert_sequence y) j
  simp only [trial, value, avg, map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, he]

theorem value_head {N j : ℕ} (hN : 0 < N) (hj : 0 < j) (hle : j ≤ N) : value N j = 1 := by
  rw [← avg_one hN]
  simp only [value, avg]
  rw [canonicalMobiusHead_exact _ _ hj (hle.trans (head_le_cap N))]
  congr 1
  apply Finset.sum_congr rfl
  intro y hy
  rw [canonicalMobiusHead_exact _ _ hj (hle.trans (Finset.mem_Ico.mp hy).1)]

private theorem value_bound {N : ℕ} (hN : 0 < N) (j : ℕ) :
    |value N j| ≤ 2 * avg N (fun y => (y:ℝ)) := by
  have hy (y : ℕ) (h : 0 < y) (a : ℝ) (ha : 0 ≤ a) :
      |a * canonicalMobiusHead y j| ≤ 2*(a*(y:ℝ)) := by
    rw [abs_mul, abs_of_nonneg ha]
    have hh := mul_le_mul_of_nonneg_left (canonicalMobiusHead_abs_le_two_mul y h j) ha
    linarith only [hh]
  unfold value avg
  apply (abs_add_le ..).trans
  have hh := hy (N^2) (pow_pos hN 2) _ (survival_nonneg N (N^2))
  have ht : |∑ y ∈ Finset.Ico N (N^2), weight N y*canonicalMobiusHead y j| ≤
      2 * ∑ y ∈ Finset.Ico N (N^2), weight N y*(y:ℝ) := by
    rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro y h
    have h' := hN.trans_le (Finset.mem_Ico.mp h).1
    exact hy y h' _ (weight_nonneg N y h')
  linarith only [hh,ht]

theorem defect_bound {N : ℕ} (hN : 0 < N) (j : ℕ) :
    |1-value N j| ≤ 4*(N:ℝ) := by
  have ht : |1-value N j| ≤ 1 + |value N j| := by
    simpa only [sub_eq_add_neg, abs_neg, abs_one] using (abs_add_le (1:ℝ) (-value N j))
  have h := value_bound hN j
  rw [avg_index hN] at h
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hN)
  have hq : (1:ℝ) ≤ (N:ℝ)*((N:ℝ)+1)/((N:ℝ)^2+1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [h1]
  linarith only [ht,h,hq]

def loss (N j : ℕ) : ℝ := positiveWeight j * (1-value N j)^2

def interior (N : ℕ) : ℝ := ∑ j ∈ Finset.Ioo N (N^3), loss N j

def far (N : ℕ) : ℝ := ∑' k : ℕ, loss N (k+N^3)

private theorem loss_eq (N j : ℕ) :
    positiveWeight j * (hilbertSequence (hilbertOne - trial N) j)^2 = loss N j := by
  by_cases hj : j = 0
  · simp [hj, loss, positiveWeight]
  · change positiveWeight j * (hilbertSequenceLinear (hilbertOne-trial N) j)^2 = _
    rw [map_sub]
    change positiveWeight j * (hilbertSequence hilbertOne j - hilbertSequence (trial N) j)^2 = _
    simp [loss, hilbertOne_sequence, zeroAnchor, hj, trial_value]

private theorem loss_summable (N : ℕ) : Summable (loss N) :=
  (hilbertSequence_square_summable (hilbertOne-trial N)).congr (loss_eq N)

theorem error_split {N : ℕ} (hN : 0 < N) :
    ‖hilbertOne-trial N‖^2 = interior N + far N := by
  have he : (∑ j ∈ Finset.range (N^3), loss N j) = interior N := by
    symm
    apply Finset.sum_subset
    · intro j hj
      exact Finset.mem_range.mpr (Finset.mem_Ioo.mp hj).2
    · intro j hj hnot
      have hu := Finset.mem_range.mp hj
      have hl : j ≤ N := by
        by_contra! h
        exact hnot (Finset.mem_Ioo.mpr ⟨h,hu⟩)
      by_cases h : j = 0
      · simp [h,loss,positiveWeight]
      · simp [loss,value_head hN (Nat.pos_of_ne_zero h) hl]
  rw [hilbert_norm_weighted_sq, tsum_congr (loss_eq N),
    ← (loss_summable N).sum_add_tsum_nat_add (N^3), he, far]

theorem far_le {N : ℕ} (hN : 0 < N) : far N ≤ 16/(N:ℝ) := by
  have ht := (summable_nat_add_iff (N^3)).mpr (loss_summable N)
  have hw := (summable_nat_add_iff (N^3)).mpr positiveWeight_summable
  let B := 4*(N:ℝ)
  calc
    far N ≤ ∑' k : ℕ, positiveWeight (k+N^3) * B^2 := by
      apply ht.tsum_le_tsum _ (hw.mul_right (B^2))
      intro k
      apply mul_le_mul_of_nonneg_left _ (positiveWeight_nonneg _)
      have h := mul_self_le_mul_self (abs_nonneg (1-value N (k+N^3))) (defect_bound hN (k+N^3))
      simpa only [← pow_two, sq_abs] using h
    _ = (1/((N^3:ℕ):ℝ))*B^2 := by rw [tsum_mul_right, positiveWeight_tail_tsum _ (pow_pos hN 3)]
    _ = _ := by
      have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
      dsimp [B]
      push_cast
      field_simp
      ring

theorem far_tendsto_zero : Tendsto far atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => 16/(N:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (16:ℝ)
  apply squeeze_zero' (Filter.Eventually.of_forall fun N =>
    tsum_nonneg fun k => mul_nonneg (positiveWeight_nonneg (k+N^3)) (sq_nonneg _)) _ h
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  exact far_le hN

theorem stage_deficit_le {N : ℕ} (hN : 0 < N) (K : ℕ) :
    1-normalizedLegalTailMeanCapacity K ≤ interior N + 16/(N:ℝ) := by
  have h := stage_deficit_le_legal_trial K (trial_legal N)
  rw [error_split hN] at h
  linarith only [h,far_le hN]

theorem trace_le {N : ℕ} (hN : 0 < N) :
    totalTrace ≤ (100/99 : ℝ)*(interior N + 16/(N:ℝ)) :=
  (totalTrace_le_stage_deficit N).trans
    (mul_le_mul_of_nonneg_left (stage_deficit_le hN N) (by norm_num))

theorem right_zero_floor {N : ℕ} (hN : 0 < N) (r : RightZero) :
    inclusion r - 16/(N:ℝ) ≤ interior N := by
  have h := (stage_capacity_le_product N).trans (productSq_le_weightedFactorSq r)
  unfold inclusion
  linarith only [h,stage_deficit_le hN N]

theorem mellin_floor {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : (1 / 2 : ℝ) < s.re)
    (hs1 : s ≠ 1) (hz : riemannZeta s = 0) :
    (2*s.re-1)/‖s‖^2 - 16/(N:ℝ) ≤ interior N := by
  have h : normalizedLegalTailMeanCapacity N ≤ 1-(2*s.re-1)/‖s‖^2 :=
    legalTailMeanCapacity_zero_gap N s hs hs1 hz
  linarith only [h,stage_deficit_le hN N]

/-- Cofinal decay of the signed trial error in just the cubic interior would suffice. -/
theorem trace_zero_of_interior_subsequence {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop)
    (he : Tendsto (fun k => interior (ν k)) atTop (𝓝 0)) : totalTrace = 0 := by
  have h0 : Tendsto (fun N : ℕ => 16/(N:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (16:ℝ)
  have hlim : Tendsto (fun k => (100/99 : ℝ)*(interior (ν k) + 16/(ν k:ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_zero, mul_zero] using
      (he.add (h0.comp hν)).const_mul (100/99:ℝ)
  apply le_antisymm _ totalTrace_nonneg
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [hν.eventually (Filter.eventually_ge_atTop 1)] with k hk
  exact trace_le hk

/-- Exact discrepancy probability for applying a deterministic map to the trial
at a single Pareto-sampled site, compared with applying it to the fitted value. -/
def disagreementMass (N : ℕ) (G : ℝ → ℝ) : ℝ :=
  ∑' j : ℕ, if G (value N j) = G 1 then 0 else positiveWeight j

theorem disagreementMass_le {N : ℕ} (hN : 0 < N) (G : ℝ → ℝ) :
    disagreementMass N G ≤ 1/((N:ℝ)+1) := by
  let f := fun j => if G (value N j) = G 1 then 0 else positiveWeight j
  have hn (j : ℕ) : 0 ≤ f j := by dsimp [f]; split <;> simp [positiveWeight_nonneg]
  have hb (j : ℕ) : f j ≤ positiveWeight j := by dsimp [f]; split <;> simp [positiveWeight_nonneg]
  have hs := Summable.of_nonneg_of_le hn hb positiveWeight_summable
  have hh : (∑ j ∈ Finset.range (N+1), f j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjN := Finset.mem_range.mp hj
    by_cases h : j = 0
    · simp [h,f,positiveWeight]
    · simp [f,value_head hN (Nat.pos_of_ne_zero h) (by omega : j ≤ N)]
  change (∑' j, f j) ≤ _
  rw [← hs.sum_add_tsum_nat_add (N+1),hh,zero_add]
  calc
    _ ≤ ∑' k : ℕ, positiveWeight (k+(N+1)) :=
      ((summable_nat_add_iff (N+1)).mpr hs).tsum_le_tsum (fun k => hb (k+(N+1)))
        ((summable_nat_add_iff (N+1)).mpr positiveWeight_summable)
    _ = _ := by rw [positiveWeight_tail_tsum _ (Nat.succ_pos _)]; norm_cast

/-- This applies to all rank-dependent affine centerings and scalings. The
sampled trial law has vanishing total variation distance to the corresponding
Dirac mass, regardless of the behavior of its unbounded second moments. -/
theorem disagreementMass_tendsto_zero (G : ℕ → ℝ → ℝ) :
    Tendsto (fun N => disagreementMass N (G N)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · exact Filter.Eventually.of_forall fun N => tsum_nonneg fun j => by
      split <;> simp [positiveWeight_nonneg]
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact disagreementMass_le hN (G N)

/-- Interior energy carried by amplitudes strictly larger than H. -/
def largeInterior (N : ℕ) (H : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ioo N (N^3), if H < |1-value N j| then loss N j else 0

private theorem interior_mass_le (N : ℕ) :
    (∑ j ∈ Finset.Ioo N (N^3), positiveWeight j) ≤ 1/((N:ℝ)+1) := by
  let b := N^3+(N+1)
  have hsub : Finset.Ioo N (N^3) ⊆ Finset.Ico (N+1) b := by
    intro j hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioo.mp hj
    exact Finset.mem_Ico.mpr ⟨h₁, h₂.trans_le (by dsimp [b]; omega)⟩
  have hm := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j _ _ => positiveWeight_nonneg j)
  rw [positiveWeight_interval _ _ (Nat.succ_pos _) (by dsimp [b]; omega)] at hm
  simpa using hm.trans (sub_le_self _ (by positivity))

theorem interior_le_large_add (N : ℕ) (H : ℝ) :
    interior N ≤ largeInterior N H + H^2/((N:ℝ)+1) := by
  let s := Finset.Ioo N (N^3)
  have hsplit : interior N ≤ largeInterior N H + ∑ j ∈ s, positiveWeight j * H^2 := by
    simp only [interior,largeInterior,s]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    split
    · exact le_add_of_nonneg_right (mul_nonneg (positiveWeight_nonneg _) (sq_nonneg _))
    · rename_i h
      rw [zero_add]
      apply mul_le_mul_of_nonneg_left _ (positiveWeight_nonneg _)
      have hh := mul_self_le_mul_self (abs_nonneg (1-value N j)) (le_of_not_gt h)
      simpa only [← pow_two,sq_abs] using hh
  rw [← Finset.sum_mul] at hsplit
  apply hsplit.trans
  apply add_le_add_right
  calc
    _ ≤ (1/((N:ℝ)+1))*H^2 := mul_le_mul_of_nonneg_right (interior_mass_le N) (sq_nonneg _)
    _ = _ := by ring

/-- A right zero forces energy onto the rare large-amplitude sites. -/
theorem right_zero_large_interior {N : ℕ} (hN : 0 < N) (H : ℝ)
    (r : RightZero) :
    inclusion r - 16/(N:ℝ) - H^2/((N:ℝ)+1) ≤ largeInterior N H := by
  linarith only [right_zero_floor hN r, interior_le_large_add N H]

/-- The square schedule leaves just one rare-event energy beyond explicit
terms of order 1/m. Both the physical site and row scales are deterministic. -/
theorem square_trace_le_large {m : ℕ} (hm : 0 < m) :
    totalTrace ≤ (100/99 : ℝ) * (largeInterior (m^2) (Real.sqrt (m:ℝ)) +
      (m:ℝ)/((m:ℝ)^2+1) + 16/(m:ℝ)^2) := by
  have h := trace_le (pow_pos hm 2)
  have hi := interior_le_large_add (m^2) (Real.sqrt (m:ℝ))
  simp only [Real.sq_sqrt (Nat.cast_nonneg m), Nat.cast_pow] at hi
  rw [Nat.cast_pow] at h
  linarith only [h,hi]

/-- A threshold may vary with the subsequence. Only its square divided by
the fitted-head size and the energy strictly above it have to vanish. -/
theorem trace_zero_of_large_interior_subsequence {ν : ℕ → ℕ}
    (hν : Tendsto ν atTop atTop) (H : ℕ → ℝ)
    (hH : Tendsto (fun k => (H k)^2/((ν k:ℝ)+1)) atTop (𝓝 0))
    (hbig : Tendsto (fun k => largeInterior (ν k) (H k)) atTop (𝓝 0)) :
    totalTrace = 0 := by
  apply trace_zero_of_interior_subsequence hν
  apply squeeze_zero _ (fun k => interior_le_large_add (ν k) (H k))
    (by simpa only [add_zero] using hbig.add hH)
  exact fun k => Finset.sum_nonneg fun j _ =>
    mul_nonneg (positiveWeight_nonneg j) (sq_nonneg _)

end RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.avg_index'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.avg_index

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.error_split'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.error_split

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.far_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.far_le

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.trace_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.trace_le

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.mellin_floor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.mellin_floor

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.right_zero_floor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.right_zero_floor

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.trace_zero_of_interior_subsequence'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.trace_zero_of_interior_subsequence

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.disagreementMass_tendsto_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.disagreementMass_tendsto_zero

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.right_zero_large_interior'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.right_zero_large_interior

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.square_trace_le_large'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.square_trace_le_large

/--
info: 'RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.trace_zero_of_large_interior_subsequence'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  RiemannResearch.RH.Burnol.DiagonalDPP.CubicWindow.trace_zero_of_large_interior_subsequence
