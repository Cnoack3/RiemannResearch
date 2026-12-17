import RiemannResearch.Analysis.FMZRealCriticalEndpoint
import RiemannResearch.Analysis.FMZSplitFrequencyTails
import RiemannResearch.Analysis.FMZRealFrequencyEnvelope
import RiemannResearch.Analysis.FMZSmallFrequencySufficiency
import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.FMZCriticalWiener
import RiemannResearch.Analysis.CriticalSobolevOrdinateLaw
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import RiemannResearch.Analysis.FMZFractionalSobolev
import RiemannResearch.Analysis.FMZRealAxisTail
import RiemannResearch.Analysis.FourierBoxTranslation
import RiemannResearch.Analysis.FourierWeightedDuality
import RiemannResearch.Analysis.PrimeTorusFourierDecay
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fractional estimates from translated lines

Source: user-provided endpoint question (December 17, 2026) for the target.
Keep the translated square estimate outside twice the line radius. The
summability slack is now spent on the shifted lattice, before Cauchy–Schwarz.
-/
noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate FMZQuantitativeEndpoint FMZCriticalSobolev
variable {d : ℕ}

def slackMass (d : ℕ) (s q : ℝ) :=
  ∑' k : Mode d, (1 + ‖k‖) ^ (2*q - ((d : ℝ) + 2*s))

theorem slack_summable {s q : ℝ} (hqs : q < s) :
    Summable fun k : Mode d => (1 + ‖k‖) ^ (2*q - ((d : ℝ) + 2*s)) :=
  ActualPrimeTorusFMZ.summable_pi_int_one_add_norm_rpow
    (ι := Fin d) _ (by simp only [Fintype.card_fin]; linarith)

theorem slack_nonneg (d : ℕ) (s q : ℝ) : 0 ≤ slackMass d s q :=
  tsum_nonneg fun _ => by positivity

private theorem slack_bound {q D H : ℝ} (hH : 0 < H) (hq : 0 ≤ q)
    (S : Finset (Mode d)) (hS : ∀ k ∈ S, H < ‖k‖)
    (hs : Summable fun k : Mode d => (1 + ‖k‖) ^ (2*q - D)) :
    (∑ k ∈ S, ((1 + ‖k‖)^D)⁻¹) ≤
      (∑' k : Mode d, (1 + ‖k‖) ^ (2*q - D)) / (H^q)^2 := by
  rw [le_div_iff₀ (by positivity), Finset.sum_mul]
  refine (Finset.sum_le_sum fun k hk => ?_).trans (hs.sum_le_tsum S (fun _ _ => by positivity))
  rw [Real.rpow_sub (by positivity), mul_comm (2:ℝ) q, Real.rpow_mul (by positivity),
    Real.rpow_two, div_eq_mul_inv, mul_comm ((1 + ‖k‖)^D)⁻¹]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by positivity)
    (Real.rpow_le_rpow hH.le (show H ≤ 1+‖k‖ by linarith [hS k hk]) hq) 2

/-- Average over every shift before discarding the tail. -/
theorem fractional_block_tail {h : ℕ} (hh : 1 ≤ h) (C : Finset (Mode d))
    (hc : C.Nonempty) (hC : ∀ j ∈ C, ‖j‖ ≤ (h : ℝ))
    (f : Mode d → ℝ) (hf : ∀ k, 0 ≤ f k)
    {s q B : ℝ} (hq : 0 ≤ q) (hqs : q < s)
    (hblock : ∀ x, ∑ j ∈ C, f (x + j) ≤ B * C.card)
    (t : Finset (Mode d)) (ht : ∀ k ∈ t, 2 * (h : ℝ) < ‖k‖) :
    (∑ k ∈ t, f k / (1 + ‖k‖)^((d:ℝ)+2*s)) ≤
      2^((d:ℝ)+2*s) * (B * (slackMass d s q / ((h:ℝ)^q)^2)) := by
  classical
  let D := (d:ℝ)+2*s
  have hD : 0 ≤ D := by unfold D; linarith [Nat.cast_nonneg (α := ℝ) d]
  let w := fun k : Mode d => (1 + ‖k‖)^D
  have hw' (k) : 0 < w k := by unfold w; positivity
  have hcard : 0 < (C.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hc
  have hr : 0 < (h:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hh)
  apply (mul_le_mul_iff_right₀ hcard).mp
  let S := (t.product C).image (fun x => x.1 - x.2)
  let K := (2 : ℝ)^D
  have hK : 0 ≤ K := by unfold K; positivity
  have hB : 0 ≤ B * C.card := (Finset.sum_nonneg (fun j _ => hf (0 + j))).trans (hblock 0)
  have memS {k j : Mode d} (hk : k ∈ t) (hj : j ∈ C) : k - j ∈ S :=
    Finset.mem_image.mpr ⟨(k, j), Finset.mem_product.mpr ⟨hk, hj⟩, rfl⟩
  have hi := slack_bound (D:=D) hr hq S (by
    intro q hq
    obtain ⟨⟨k, j⟩, hkj, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hk, hj⟩ := Finset.mem_product.mp hkj
    have hn : ‖k‖ ≤ ‖k - j‖ + ‖j‖ := by
      simpa only [sub_add_cancel] using norm_add_le (k - j) j
    change (h : ℝ) < ‖k - j‖
    linarith [ht k hk, hC j hj]) (slack_summable hqs)
  have hsum (j : Mode d) (hj : j ∈ C) :
      (∑ k ∈ t, f k / w k) ≤ K * ∑ q ∈ S, f (q + j) / w q := by
    calc
      _ ≤ ∑ k ∈ t, K * (f ((k - j) + j) / w (k - j)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hw : w (k - j) ≤ K * w k := by
          change (1 + ‖k - j‖) ^ D ≤ (2 : ℝ) ^ D * (1 + ‖k‖) ^ D
          rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
          apply Real.rpow_le_rpow (by positivity) _ hD
          linarith [norm_sub_le k j, hC j hj, ht k hk, Nat.cast_nonneg (α := ℝ) h]
        rw [sub_add_cancel, ← mul_div_assoc, div_le_div_iff₀ (hw' _) (hw' _)]
        nlinarith only [mul_le_mul_of_nonneg_left hw (hf k)]
      _ = K * ∑ k ∈ t, f ((k - j) + j) / w (k - j) := (Finset.mul_sum ..).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hK
        simpa only [sub_eq_add_neg] using sum_add_le_of_mapsTo t S
          (fun q => f (q + j) / w q) (fun q => div_nonneg (hf _) (hw' _).le)
          (-j) (fun k hk => by simpa only [sub_eq_add_neg] using memS hk hj)
  calc
    _ = ∑ _j ∈ C, ∑ k ∈ t, f k / w k := by simp [w,D]
    _ ≤ ∑ j ∈ C, K * ∑ q ∈ S, f (q + j) / w q := Finset.sum_le_sum hsum
    _ = K * ∑ q ∈ S, (∑ j ∈ C, f (q + j)) / w q := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.sum_div]
    _ ≤ K * ((B * C.card) * ∑ q ∈ S, (w q)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ hK
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro q _
      simpa only [div_eq_mul_inv] using
        div_le_div_of_nonneg_right (hblock q) (hw' q).le
    _ ≤ K * ((B * C.card) * (slackMass d s q / ((h:ℝ)^q)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hB) hK
    _ = _ := by dsimp only [K,D]; ring

private theorem axis_square {d h : ℕ} (hh : 1 ≤ h) (v : Mode d →+ ℝ) (i : Fin d)
    {T V : ℝ} (hT : 0 < T)
    (hcount : ‖rawMode T 0‖ ^ 2 ≤ V ^ 2 * (h : ℝ) ^ 3)
    (hbias : 1 / (Real.pi * Real.exp 1) ≤ V * h)
    (haxis : ∀ j ∈ lineSegment (axisLine i) (4 * h), j ≠ 0 → ‖rawMode T (v j)‖ ≤ V * h)
    (x : Mode d) :
    (∑ j ∈ lineSegment (axisLine i) h, ‖signedMode T (v (x+j))‖ ^ 2) ≤
      42 * (V * (h:ℝ))^2 * (lineSegment (axisLine i) h).card := by
  classical
  let r := (h : ℝ)
  have hr : 1 ≤ r := by dsimp only [r]; exact_mod_cast hh
  have hr0 := zero_le_one.trans hr
  let C := lineSegment (axisLine i) h
  let D := lineSegment (axisLine i) (4 * h)
  have hz : (0 : Mode d) ∈ D := mem_lineSegment.mpr ⟨0, by omega, by omega, map_zero _⟩
  have hrow (j : Mode d) (hj : j ∈ D) :
      ‖rawMode T (v j)‖ ^ 2 ≤ (if j = 0 then ‖rawMode T 0‖ ^ 2 else 0) + (V * r) ^ 2 := by
    by_cases hj0 : j = 0
    · simp [hj0, sq_nonneg]
    · rw [if_neg hj0, zero_add]
      exact pow_le_pow_left₀ (norm_nonneg _) (haxis j hj hj0) 2
  have hblock (q : Mode d) : (∑ j ∈ C, ‖rawMode T (v (q + j))‖ ^ 2) ≤
      20 * V ^ 2 * r ^ 2 * C.card := by
    refine (actual_translated_line_bound hT v (axisLine i) (axisLine_injective i) h q).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrow) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', hz, if_true, Finset.sum_const, nsmul_eq_mul, C, D,
      card_lineSegment _ (axisLine_injective i), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
    change 2 * (‖rawMode T 0‖ ^ 2 + (2 * (4 * r) + 1) * (V * r) ^ 2) ≤
      20 * V ^ 2 * r ^ 2 * (2 * r + 1)
    change ‖rawMode T 0‖ ^ 2 ≤ V ^ 2 * r ^ 3 at hcount
    nlinarith only [hcount, mul_nonneg (sq_nonneg V) (sq_nonneg r),
      mul_nonneg (sq_nonneg V) (pow_nonneg hr0 3)]
  calc
    _ ≤ ∑ j ∈ C, 2 * (‖rawMode T (v (x+j))‖ ^ 2 + (V*r)^2) := by
      apply Finset.sum_le_sum
      intro j _
      have he := pow_le_pow_left₀ (norm_nonneg _) ((norm_signedMode_le_raw T (v (x+j))).trans
        (add_le_add le_rfl hbias)) 2
      change _ ≤ (‖rawMode T (v (x+j))‖ + V*r)^2 at he
      nlinarith only [he, sq_nonneg (‖rawMode T (v (x+j))‖ - V*r)]
    _ ≤ 42 * (V*r)^2 * C.card := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith only [hblock x]

def lineFactor (d : ℕ) (s q : ℝ) : ℝ :=
  9 * Real.sqrt (slackMass d s q) +
    Real.sqrt (2^((d:ℝ)+2*s) * 42 * slackMass d s q)

theorem lineFactor_nonneg (d : ℕ) (s q : ℝ) : 0 ≤ lineFactor d s q := by
  unfold lineFactor
  positivity

private theorem head_scale {r u q E V : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hur : u ≤ 3 * r) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hE : 0 ≤ E) (hV : 0 ≤ V) (hEV : E * r ≤ V) :
    E*u^2 ≤ 9 * (V*r/r^q) * u^q := by
  have hpow : u^(1-q) ≤ 3 * (r/r^q) := by
    refine (Real.rpow_le_rpow hu.le hur (sub_nonneg.mpr hq')).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hr.le, Real.rpow_sub hr, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
          (show 1-q ≤ 1 by linarith)) (by positivity)
  have he : E*u ≤ 3*V := by linarith only [mul_le_mul_of_nonneg_left hur hE,hEV]
  calc
    _ = E*u * u^(1-q) * u^q := by
      rw [mul_assoc (E*u), ← Real.rpow_add hu, sub_add_cancel, Real.rpow_one]; ring
    _ ≤ 3*V * (3*(r/r^q)) * u^q :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul he hpow (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

theorem fractional_axis_envelope {h : ℕ} (hh : 1 ≤ h) (v : Mode d →+ ℝ) (i : Fin d)
    {T E V s q : ℝ} (hT : 0 < T) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hqs : q < s)
    (hcount : ‖rawMode T 0‖ ^ 2 ≤ V ^ 2 * (h : ℝ) ^ 3)
    (hbias : 1 / (Real.pi * Real.exp 1) ≤ V * h)
    (hEV : E * (h : ℝ) ≤ V)
    (haxis : ∀ j ∈ lineSegment (axisLine i) (4 * h), j ≠ 0 → ‖rawMode T (v j)‖ ≤ V * h)
    (a : Mode d → ℂ) (ha : Summable (sobolevDensity s a)) (Z : Mode d → ℝ)
    (hZ : ∀ k, 0 ≤ Z k) (hZs : Summable fun k => ‖a k‖ * Z k)
    (hhead : ∀ k, ‖signedMode T (v k)‖ ≤ Z k + E * (1 + ‖k‖) ^ 2) :
    ‖signedError T v a‖ ≤ (∑' k, ‖a k‖ * Z k) +
      lineFactor d s q * Real.sqrt (∑' k, sobolevDensity s a k) *
        (V * h / (h:ℝ)^q) := by
  classical
  let r := (h:ℝ)
  have hr1 : 1 ≤ r := by dsimp only [r]; exact_mod_cast hh
  have hr := zero_lt_one.trans_le hr1
  let D := (d:ℝ)+2*s
  let w := fun k : Mode d => (1+‖k‖)^D
  have hw k : 0 < w k := by unfold w; positivity
  let R := V*r/r^q
  have hR : 0 ≤ R := by unfold R; positivity
  let F := Real.sqrt (∑' k, sobolevDensity s a k)
  let M := slackMass d s q
  have hM : 0 ≤ M := slack_nonneg ..
  have ha' : Summable (fun k => ‖a k‖) := by
    simpa using summable_sobolev_moment (show 0 < s by linarith) ha
  rw [signedError_eq_tsum hT _ _ ha']
  have hab := summable_signed_residual v a ha' hT
  refine (tsum_of_norm_bounded hab.hasSum (fun k => (norm_mul _ _).le)).trans ?_
  apply Real.tsum_le_of_sum_le (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro t
  let P := fun k : Mode d => ‖k‖ ≤ 2*r
  let low := t.filter P
  let high := t.filter (fun k => ¬P k)
  have hsum (u : Finset (Mode d)) :
      (∑ k ∈ u, ‖a k‖ ^ 2 * w k) ≤ ∑' k, sobolevDensity s a k :=
    ha.sum_le_tsum u (fun k _ => mul_nonneg (sq_nonneg _) (hw k).le)
  have hm : ∑ k ∈ low, ‖a k‖ * (1 + ‖k‖)^q ≤ F * Real.sqrt M := by
    refine (weighted_finset_bound low (fun k => ‖a k‖) (fun k => (1 + ‖k‖)^q)
      w hw (fun _ _ => by positivity)).trans (mul_le_mul
        (Real.sqrt_le_sqrt (hsum low)) (Real.sqrt_le_sqrt ?_)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    refine (Finset.sum_le_sum fun k _ => ?_).trans
      ((slack_summable hqs).sum_le_tsum low (fun _ _ => by positivity))
    dsimp only [w,D]
    rw [Real.rpow_sub (by positivity), mul_comm (2:ℝ) q, Real.rpow_mul (by positivity),
      Real.rpow_two]
  have hl : (∑ k ∈ low, ‖a k‖ * ‖signedMode T (v k)‖) ≤
      (∑' k, ‖a k‖ * Z k) + 9*R * (F * Real.sqrt M) := by
    calc
      _ ≤ ∑ k ∈ low, (‖a k‖ * Z k + 9*R * (‖a k‖ * (1 + ‖k‖)^q)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' : ‖k‖ ≤ 2*r := (Finset.mem_filter.mp hk).2
        have hu := head_scale hr (show 0 < 1+‖k‖ by positivity)
          (by linarith) hq hq' hE hV hEV
        exact (mul_le_mul_of_nonneg_left ((hhead k).trans (add_le_add le_rfl hu))
          (norm_nonneg (a k))).trans_eq (by dsimp only [R]; ring)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add (hZs.sum_le_tsum low (fun k _ => mul_nonneg (norm_nonneg _) (hZ k)))
          (mul_le_mul_of_nonneg_left hm (by positivity))
  let C := lineSegment (axisLine i) h
  have hc : C.Nonempty := ⟨0, mem_lineSegment.mpr ⟨0, by omega, by omega, map_zero _⟩⟩
  have ht := fractional_block_tail hh C hc (fun _ hk => norm_mem_axisLine i hk)
    (fun k => ‖signedMode T (v k)‖^2) (fun _ => sq_nonneg _) hq hqs
    (axis_square hh v i hT hcount hbias haxis) high
    (fun k hk => lt_of_not_ge (Finset.mem_filter.mp hk).2)
  have hh' : ∑ k ∈ high, ‖a k‖ * ‖signedMode T (v k)‖ ≤
      F * (Real.sqrt (2^D * 42 * M) * R) := by
    refine (weighted_finset_bound high (fun k => ‖a k‖) (fun k => ‖signedMode T (v k)‖)
      w hw (fun _ _ => by positivity)).trans (mul_le_mul
        (Real.sqrt_le_sqrt (hsum high)) ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [← Real.sqrt_sq hR, ← Real.sqrt_mul (by positivity : 0 ≤ (2:ℝ)^D * 42 * M)]
    apply Real.sqrt_le_sqrt
    exact ht.trans_eq (by dsimp only [R,r,M,D]; ring)
  rw [← Finset.sum_filter_add_sum_filter_not t P]
  exact (add_le_add hl hh').trans_eq (by dsimp only [lineFactor,F,M,D,R,r]; ring)

theorem fractional_axis_fifth {s q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hqs : q < s) (v : Mode d →+ ℝ) (i : Fin d)
    {T L A Q b : ℝ} (hb : 1 / (Real.pi * Real.exp 1) ≤ b)
    (hT : 0 < T) (hL : 1 ≤ L) (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hcount : ‖rawMode T 0‖ ≤ A * L)
    (haxis : ∀ j : Mode d, (∃ n : ℤ, n ≠ 0 ∧ axisLine i n = j) →
      ‖rawMode T (v j)‖ ≤ b+(Q/L)*(1+‖j‖)^2)
    (a : Mode d → ℂ) (ha : Summable (sobolevDensity s a))
    (Z : Mode d → ℝ) (hZ : ∀ k, 0 ≤ Z k) (hZs : Summable fun k => ‖a k‖*Z k)
    (herr : ∀ k, ‖signedMode T (v k)‖ ≤ Z k+(Q/L)*(1+‖k‖)^2) :
    ‖signedError T v a‖ ≤ (∑' k, ‖a k‖*Z k) +
      lineFactor d s q * Real.sqrt (∑' k, sobolevDensity s a k) *
      (2 * (A + b + 50 * Q) / L ^ ((4*q-3)/5)) := by
  let x := L ^ (1 / 5 : ℝ)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hx : 1 ≤ x := Real.one_le_rpow hL (by norm_num)
  have hx0 := zero_lt_one.trans_le hx
  have hpow : x ^ 5 = L := by
    change (L ^ (1 / 5 : ℝ)) ^ 5 = L
    rw [← Real.rpow_natCast (L ^ (1 / 5 : ℝ)) 5, ← Real.rpow_mul hL0.le]
    norm_num
  let h := ⌊x ^ 4⌋₊ + 1
  have hh : 1 ≤ h := Nat.le_add_left 1 _
  have hl : x ^ 4 ≤ (h : ℝ) := by
    dsimp only [h]
    push_cast
    exact (Nat.lt_floor_add_one (x ^ (4 : ℕ))).le
  have hu : (h : ℝ) ≤ 2 * x ^ 4 := by
    change ((⌊x ^ 4⌋₊ + 1 : ℕ) : ℝ) ≤ _
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ x ^ 4), one_le_pow₀ hx (n := 4)]
  have hb0 : 0 ≤ b := (show 0 ≤ 1/(Real.pi*Real.exp 1) by positivity).trans hb
  have hE := div_nonneg hQ hL0.le
  have H := fifth_scale hx hA hb0 hQ hE (norm_nonneg (rawMode T 0))
    (by simpa only [hpow] using hcount) (by rw [hpow, div_mul_cancel₀ _ hL0.ne']) hl hu
  let V := (A + b + 50 * Q) / x
  have hV : 0 ≤ V := by unfold V; positivity
  have hr : 0 < (h : ℝ) := lt_of_lt_of_le (by positivity) hl
  have hbV : b ≤ V * h := (le_add_of_nonneg_right
    (mul_nonneg hE (sq_nonneg _))).trans H.2
  have hEV : Q / L * (h:ℝ) ≤ V := by
    apply (mul_le_mul_iff_left₀ hr).mp
    have hsmall := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le
      (show (h:ℝ) ≤ 1 + 4 * (h:ℝ) by linarith) 2) hE
    have H' : b + Q/L * (1+4*(h:ℝ))^2 ≤ V * h := H.2
    nlinarith only [hsmall, H', hb0]
  have hax (j) (hj : j ∈ lineSegment (axisLine i) (4*h)) (hne : j ≠ 0) :
      ‖rawMode T (v j)‖ ≤ V*h := by
    obtain ⟨n,_,_,hn⟩ := mem_lineSegment.mp hj
    have hn0 : n ≠ 0 := by rintro rfl; exact hne (hn.symm.trans (map_zero _))
    have hrad : ‖j‖ ≤ 4*(h:ℝ) := by simpa using norm_mem_axisLine i hj
    apply le_trans _ H.2
    exact (haxis j ⟨n,hn0,hn⟩).trans (add_le_add (le_refl b) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖j‖) (by linarith : 1+‖j‖ ≤ 1+4*(h:ℝ)) 2) hE))
  refine (fractional_axis_envelope hh v i hT hE hV hq hq' hqs H.1 (hb.trans hbV) hEV hax
    a ha Z hZ hZs herr).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (lineFactor_nonneg ..) (Real.sqrt_nonneg _))))
  calc
    _ ≤ V * (2*x^4) / (x^4)^q := (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu hV) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (Real.rpow_le_rpow (by positivity) hl hq))
    _ = _ := by
      have hd : L ^ ((4*q-3)/5) = (x^4)^q / x^3 := by
        rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast x 3,
          ← Real.rpow_sub hx0]
        unfold x
        rw [← Real.rpow_mul hL0.le]
        congr 1
        push_cast
        ring
      rw [hd, div_div_eq_mul_div]
      unfold V
      field_simp

def amplifiedRate (q T : ℝ) : ℝ :=
  (1 + Real.log (Real.log T)^2) / (Real.log T)^((4*q-3)/5)

theorem amplifiedRate_zero {q : ℝ} (hq : 3 / 4 < q) :
    Tendsto (amplifiedRate q) atTop (𝓝 0) := by
  have hp : 0 < (4*q-3)/5 := by linarith
  have h₀ := (isLittleO_log_rpow_rpow_atTop (0 : ℝ) hp).tendsto_div_nhds_zero.comp
    Real.tendsto_log_atTop
  have h₂ := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hp).tendsto_div_nhds_zero.comp
    Real.tendsto_log_atTop
  unfold amplifiedRate
  simpa only [Function.comp_def, add_div, Real.rpow_two, Real.rpow_zero,
    add_zero] using h₀.add h₂

/-- Uniform power saving for every positive integer base list, including relations. -/
theorem prime_amplified_estimate (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    {s q : ℝ} (hq : 3 / 4 < q) (hq' : q ≤ 1) (hqs : q < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ, Summable (sobolevDensity s a) →
      ‖signedError T (primeHom p) a‖ ≤ C * Real.sqrt (∑' k, sobolevDensity s a k) *
        amplifiedRate q T := by
  have hF := lineFactor_nonneg d s q
  classical
  by_cases hactive : ∃ i, 1 < p i
  · obtain ⟨i, hi⟩ := hactive
    obtain ⟨A, hA, hcount⟩ := exists_normalized_ordinate_bound
    obtain ⟨K, hK, hbound⟩ := eventually_prime_mode_loglog p hp
    let b := 1 / (Real.pi * Real.exp 1)
    have hb : 0 ≤ b := by dsimp [b]; positivity
    refine ⟨2 * lineFactor d s q * (A + b + 50 * K) + 1, by positivity, ?_⟩
    filter_upwards [hbound, eventually_ge_atTop (9 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1]
      with T hmode hT hL a ha
    let l := Real.log (Real.log T)
    have hs (k : Mode d) : ‖signedMode T (primeHom p k)‖ ≤
        (K * l ^ 2 / Real.log T) * (1 + ‖k‖) ^ 2 := by
      let u := angularFrequency (fun i => Real.log (p i : ℝ) / (2 * Real.pi)) k
      change ‖ordinateMode T u - mainMode u‖ ≤ _
      simpa only [horizontalLogRate, l, u, mul_div_assoc] using hmode k
    have hax (j : Mode d) (hj : ∃ n : ℤ, n ≠ 0 ∧ axisLine i n = j) :
        ‖rawMode T (primeHom p j)‖ ≤ b + (K*l^2/Real.log T)*(1+‖j‖)^2 := by
      obtain ⟨n,hn,rfl⟩ := hj
      have hv : primeHom p (axisLine i n) ≠ 0 := by
        rw [primeHom_axis]
        exact mul_ne_zero (Int.cast_ne_zero.mpr hn) (Real.log_pos (by exact_mod_cast hi)).ne'
      rw [rawMode_eq_of_ne hv T, add_comm b]
      exact (norm_add_le _ _).trans (add_le_add (hs _) (norm_mainMode_le _))
    have h := fractional_axis_fifth (by linarith : 0 ≤ q) hq' hqs (primeHom p) i
      (le_refl b) (by linarith : 0 < T) hL hA.le (mul_nonneg hK.le (sq_nonneg l))
      (hcount T 0 hT) hax a ha (fun _ => 0) (fun _ => le_rfl) (by simp)
      (fun k => by simpa only [zero_add] using hs k)
    simp only [mul_zero, tsum_zero, zero_add] at h
    have hcoef : A + b + 50 * (K * l ^ 2) ≤ (A + b + 50 * K) * (1 + l ^ 2) := by
      nlinarith only [hK.le, mul_nonneg (add_nonneg hA.le hb) (sq_nonneg l)]
    have hL0 := zero_lt_one.trans_le hL
    refine h.trans (le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef (by norm_num : (0:ℝ) ≤ 2))
        (by positivity)) (by positivity)) ?_)
    unfold amplifiedRate
    dsimp only [l]
    calc
      _ = 2 * lineFactor d s q * (A + b + 50 * K) *
          Real.sqrt (∑' k, sobolevDensity s a k) *
          ((1 + Real.log (Real.log T)^2) / (Real.log T)^((4*q-3)/5)) := by ring
      _ ≤ _ := by gcongr; linarith
  · have hone (i) : p i = 1 := by have := hp i; have := not_lt.mp (not_exists.mp hactive i); omega
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hL a ha
    rw [signedError_all_one p hone, norm_zero]
    have hL0 := zero_lt_one.trans_le hL
    unfold amplifiedRate
    positivity

/-- Exact polynomial and logarithmic weight in the endpoint question. -/
def endpointWeight (b : ℝ) (k : Mode d) : ℝ :=
  (1+‖k‖)^((d:ℝ)+5/3) * (Real.log (2 + (1+‖k‖)))^(2*b)

theorem endpointWeight_ge {b : ℝ} (hb : 0 ≤ b) (k : Mode d) :
    (1+‖k‖)^((d:ℝ)+2*(5 / 6:ℝ)) ≤ endpointWeight b k := by
  have hl : 1 ≤ Real.log (2+(1+‖k‖)) :=
    (show 1 ≤ Real.log 3 by linarith [Real.log_three_gt_d9]).trans
      (Real.log_le_log (by norm_num) (by linarith [norm_nonneg k]))
  rw [show 2*(5 / 6:ℝ) = 5/3 by ring]
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hl (by linarith))

theorem endpoint_embedding {b : ℝ} (hb : 0 ≤ b) {a : Mode d → ℂ}
    (ha : Summable fun k => ‖a k‖ ^ 2 * endpointWeight b k) :
    Summable (sobolevDensity (5 / 6) a) ∧
    (∑' k, sobolevDensity (5 / 6) a k) ≤ ∑' k, ‖a k‖ ^ 2 * endpointWeight b k := by
  have he k : sobolevDensity (5 / 6) a k ≤ ‖a k‖ ^ 2 * endpointWeight b k :=
    mul_le_mul_of_nonneg_left (endpointWeight_ge hb k) (sq_nonneg _)
  have hs := Summable.of_nonneg_of_le
    (fun k => show 0 ≤ sobolevDensity (5 / 6) a k by unfold sobolevDensity; positivity) he ha
  exact ⟨hs,hs.tsum_le_tsum he ha⟩

/-- A single constant works for all nonnegative logarithmic corrections. -/
theorem prime_log_endpoint_estimate (p : Fin d → ℕ) (hp : ∀ i, 0 < p i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ b : ℝ, 0 ≤ b → ∀ a : Mode d → ℂ,
      (Summable fun k => ‖a k‖ ^ 2 * endpointWeight b k) →
      ‖signedError T (primeHom p) a‖ ≤ C * Real.sqrt (∑' k, ‖a k‖ ^ 2 * endpointWeight b k) *
        ((1 + Real.log (Real.log T)^2) / (Real.log T)^(1 / 30:ℝ)) := by
  obtain ⟨C,hC,h⟩ := prime_amplified_estimate p hp
    (by norm_num : (3:ℝ)/4 < 19 / 24) (by norm_num) (by norm_num : (19:ℝ)/24 < 5 / 6)
  refine ⟨C,hC,?_⟩
  filter_upwards [h, Real.tendsto_log_atTop.eventually_gt_atTop 0] with T ht hL b hb a ha
  obtain ⟨hs,he⟩ := endpoint_embedding hb ha
  have hu := ht a hs
  rw [amplifiedRate, show (4*(19 / 24:ℝ)-3)/5 = 1 / 30 by ring] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) hC.le) (by positivity))

theorem prime_log_endpoint_unit_ball (p : Fin d → ℕ) (hp : ∀ i, 0 < p i) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ b : ℝ, 0 ≤ b → ∀ a : Mode d → ℂ,
      (Summable fun k => ‖a k‖ ^ 2 * endpointWeight b k) →
      (∑' k, ‖a k‖ ^ 2 * endpointWeight b k) ≤ 1 →
      ‖signedError T (primeHom p) a‖ < ε := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := prime_log_endpoint_estimate p hp
  have hl := (amplifiedRate_zero (by norm_num : (3:ℝ)/4 < 19 / 24)).const_mul C
  rw [mul_zero] at hl
  filter_upwards [h, hl.eventually (gt_mem_nhds hε),
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with T ht hu hL b hb a ha he
  change C * amplifiedRate (19 / 24) T < ε at hu
  rw [amplifiedRate, show (4*(19 / 24:ℝ)-3)/5 = 1 / 30 by ring] at hu
  refine lt_of_le_of_lt ((ht b hb a ha).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hC.le ?_) (by positivity))) hu
  simpa using Real.sqrt_le_sqrt he

theorem prime_amplified_limit (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    {s : ℝ} (hs : 3 / 4 < s) (a : Mode d → ℂ) (ha : Summable (sobolevDensity s a)) :
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T (fun ρ =>
      centeredOrbitTest a (primeHom p) ρ.im) / (T : ℂ))
      atTop (𝓝 (∑' k, a k * mainMode (primeHom p k))) := by
  obtain ⟨q,hq,h⟩ := exists_between (lt_min hs (by norm_num : (3:ℝ)/4 < 1))
  obtain ⟨C,_,he⟩ := prime_amplified_estimate p hp hq (lt_min_iff.mp h).2.le
    (lt_min_iff.mp h).1
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm' (he.mono fun _ ht => ht a ha)
  simpa only [mul_zero] using (amplifiedRate_zero hq).const_mul
    (C * Real.sqrt (∑' k, sobolevDensity s a k))

theorem prime_log_endpoint_limit (p : Fin d → ℕ) (hp : ∀ i, 0 < p i)
    {b : ℝ} (hb : 0 ≤ b) (a : Mode d → ℂ)
    (ha : Summable fun k => ‖a k‖ ^ 2 * endpointWeight b k) :
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T (fun ρ =>
      centeredOrbitTest a (primeHom p) ρ.im) / (T : ℂ))
      atTop (𝓝 (∑' k, a k * mainMode (primeHom p k))) :=
  prime_amplified_limit p hp (by norm_num : (3:ℝ)/4 < 5 / 6) a (endpoint_embedding hb ha).1

/-- The threshold and all constants precede the vector, the separated coordinate,
and the fractional-energy test. The other coordinates may have arbitrary relations. -/
theorem eventually_amplified_real_FMZ {s q : ℝ}
    (hq : 3 / 4 < q) (hq' : q ≤ 1) (hqs : q < s) (M g : ℝ) (hM : 0 ≤ M) (hg : 0 < g) :
    ∃ b A C : ℝ, 0 ≤ b ∧ 0 ≤ A ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ (α : Fin d → ℝ) (i : Fin d), (2*Real.pi)*∑ j, |α j| ≤ M →
      g ≤ |(2*Real.pi)*α i| → ∀ a : Mode d → ℂ, Summable (sobolevDensity s a) →
      ‖signedError T (angularHom α) a‖ ≤
        (clippedMass a (angularHom α) b T + (A*Real.log T) *
          nearZeroMass (angularHom α) (fun k => ‖a k‖) (Real.log T/4)) +
          (C*Real.sqrt (∑' k, sobolevDensity s a k))*amplifiedRate q T := by
  classical
  obtain ⟨b,A,K,hb,hA,hK,hmode⟩ := eventually_signedMode_split_frequency
  obtain ⟨N,hN,hcount⟩ := exists_normalized_ordinate_bound
  let F := K*M^2
  have hF : 0 ≤ F := mul_nonneg hK (sq_nonneg _)
  let b₀ := b+1/(Real.pi*Real.exp 1)
  have hb₀ : 1/(Real.pi*Real.exp 1) ≤ b₀ := by dsimp [b₀]; linarith
  have hbp : 0 ≤ b₀ := by dsimp [b₀]; positivity
  have hfac := lineFactor_nonneg d s q
  let C := 2*lineFactor d s q*(N+b₀+50*F)+1
  refine ⟨b,A,C,hb,hA,by unfold C; positivity,?_⟩
  filter_upwards [hmode,eventually_ge_atTop (9:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_gt_atTop (-4*Real.log g)]
    with T hTmode hT hL hgT α i hα hgap a ha
  let v := angularHom α
  have has : Summable (fun k => ‖a k‖) := by
    simpa using summable_sobolev_moment (show 0 < s by linarith) ha
  let L := Real.log T
  let l := Real.log L
  let J := L/(16*l)
  let Q := F*l^2
  let Z := centralEnvelope v b (A*L) (L/4) T
  have hL0 : 0 < L := by change 2 ≤ L at hL; linarith
  have hl : 0 < l := Real.log_pos (show 1 < L by linarith)
  have hJ : 0 ≤ J := div_nonneg hL0.le (by positivity)
  have hQ : 0 ≤ Q := mul_nonneg hF (sq_nonneg _)
  have hgexp : Real.exp (-(L/4)) < g := by
    rw [← Real.exp_log hg]
    exact Real.exp_lt_exp.mpr (by change -4*Real.log g < L at hgT; linarith)
  have hZ (k) : 0 ≤ Z k := centralEnvelope_nonneg v hb (mul_nonneg hA hL0.le) _ _ _
  obtain ⟨hZs,hZeq⟩ := centralEnvelope_mass v a has (H:=A*L) hb (L/4) T
  change (∑' k, ‖a k‖*Z k) = clippedMass a v b T +
    (A*L)*nearZeroMass v (fun k => ‖a k‖) (L/4) at hZeq
  have hB (k : Mode d) : ‖signedMode T (v k)‖ ≤ Z k+(Q/L)*(1+‖k‖)^2 := by
    have h := hTmode (v k)
    change _ ≤ Z k + K*horizontalLogRate T*(min |v k| J)^2 at h
    have hr : min |v k| J ≤ M*(1+‖k‖) := (min_le_left _ _).trans
      (((angularFrequency_bound α k).trans (mul_le_mul_of_nonneg_right hα (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (by linarith) hM))
    have hs := pow_le_pow_left₀ (le_min (abs_nonneg _) hJ) hr 2
    apply h.trans
    apply add_le_add (le_refl _)
    have hrate : 0 ≤ horizontalLogRate T := div_nonneg (sq_nonneg _) hL0.le
    exact (mul_le_mul_of_nonneg_left hs (mul_nonneg hK hrate)).trans_eq (by
      dsimp only [horizontalLogRate,Q,F,L,l]; ring)
  have haxis (j : Mode d) (hj : ∃ n : ℤ, n ≠ 0 ∧ axisLine i n = j) :
      ‖rawMode T (v j)‖ ≤ b₀+(Q/L)*(1+‖j‖)^2 := by
    obtain ⟨n,hn,rfl⟩ := hj
    have hv : g ≤ |v (axisLine i n)| := by
      apply hgap.trans
      rw [show v (axisLine i n) = (n:ℝ)*((2*Real.pi)*α i) from angularHom_axis α i n,
        abs_mul (n:ℝ) ((2*Real.pi)*α i)]
      apply le_mul_of_one_le_left (abs_nonneg _)
      have hnabs : (0:ℤ) < |n| := abs_pos.mpr hn
      exact_mod_cast (show (1:ℤ) ≤ |n| by omega)
    have hz : v (axisLine i n) ≠ 0 := abs_pos.mp (hg.trans_le hv)
    have hd : ¬ (0 < |v (axisLine i n)| ∧ |v (axisLine i n)| ≤ Real.exp (-(L/4))) :=
      fun h => (not_le.mpr (hgexp.trans_le hv)) h.2
    have hzb : Z (axisLine i n) ≤ b := by
      dsimp only [Z,centralEnvelope]
      simp only [if_neg hd,add_zero]
      exact min_le_right _ _
    rw [rawMode_eq_of_ne hz T]
    exact (norm_add_le _ _).trans (by
      dsimp only [b₀]; linarith only [hB (axisLine i n),hzb,norm_mainMode_le (v (axisLine i n))])
  have h := fractional_axis_fifth (by linarith : 0 ≤ q) hq' hqs v i hb₀ (show 0 < T by linarith)
    (show 1 ≤ L by linarith) hN.le hQ (hcount T 0 hT) haxis a ha Z hZ hZs hB
  rw [hZeq] at h
  apply h.trans
  apply add_le_add (le_refl _)
  have hcoef : N+b₀+50*Q ≤ (N+b₀+50*F)*(1+l^2) := by
    dsimp only [Q]; nlinarith only [hF,mul_nonneg (add_nonneg hN.le hbp) (sq_nonneg l)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef (by norm_num : (0:ℝ) ≤ 2))
      (by positivity)) (by positivity)) ?_
  change _ ≤ C * Real.sqrt (∑' k, sobolevDensity s a k) *
    ((1 + l^2) / L^((4*q-3)/5))
  calc
    _ = 2 * lineFactor d s q * (N + b₀ + 50 * F) *
        Real.sqrt (∑' k, sobolevDensity s a k) * ((1+l^2) / L^((4*q-3)/5)) := by ring
    _ ≤ _ := by unfold C; gcongr; linarith

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.prime_log_endpoint_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_log_endpoint_estimate

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.prime_log_endpoint_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_log_endpoint_limit

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.prime_log_endpoint_unit_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_log_endpoint_unit_ball

end RiemannResearch.Analysis.GeneralFrequencyFMZ
