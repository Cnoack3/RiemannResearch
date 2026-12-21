import RiemannResearch.Analysis.FMZPrimeFilter
import Mathlib.Analysis.Normed.Group.Tannery
import RiemannResearch.Analysis.FMZPrimeBlocks
import Mathlib.Data.ZMod.Basic

/-!
# A sieve for balanced semiprime partners
The multiplier may vary arbitrarily among primes escaping to infinity.
Only the fixed-modulus prime number theorem is needed.
-/
noncomputable section
set_option autoImplicit false
open Finset Filter
open scoped Topology

namespace RiemannResearch.Analysis.FMZPrimeBlocks.Balanced

def flag (a h q p : ℕ) : ℝ := if q ∣ a*p-h then 1 else 0

variable {a : ℕ → ℕ} {h : ℕ}

theorem flag_limit (ha : Tendsto a atTop atTop) (pa : ∀ X, (a X).Prime)
    {q : ℕ} (hq : 1 ≤ q) (hc : h.Coprime q) :
    Tendsto (fun X => mass X (flag (a X) h q)) atTop (𝓝 (density q)) := by
  haveI : NeZero q := ⟨by omega⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu : ∀ᶠ X in atTop, ∀ b ∈ unitsBelow q,
      dist (mass X (cls q b)) (density q) < ε := by
    apply (eventually_all_finset _).mpr
    intro b hb
    obtain ⟨hb,bc⟩ := mem_filter.mp hb
    exact Metric.tendsto_nhds.mp (class_limit hq bc (mem_range.mp hb)) ε hε
  filter_upwards [hu,ha.eventually (eventually_gt_atTop q),eventually_ge_atTop h] with X hx haX hh
  have ac : (a X).Coprime q :=
    (pa X).coprime_iff_not_dvd.mpr (fun d => haX.not_ge (Nat.le_of_dvd hq d))
  let u := ZMod.unitOfCoprime (a X) ac
  let v := u⁻¹ * ZMod.unitOfCoprime h hc
  let b := (v.val).val
  have bv : (b : ZMod q) = v.val := ZMod.natCast_zmod_val _
  have bc : b.Coprime q := by
    rw [← ZMod.isUnit_iff_coprime, bv]
    exact v.isUnit
  have be : (a X : ZMod q) * b = h := by
    rw [bv]
    change u.val * (u⁻¹ * ZMod.unitOfCoprime h hc).val = _
    rw [← Units.val_mul, mul_inv_cancel_left]
    rfl
  have he : mass X (flag (a X) h q) = mass X (cls q b) := by
    unfold mass
    congr 1
    apply sum_congr rfl
    intro p hp
    have hpX := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hle : h ≤ a X * p := le_trans (by omega : h ≤ p)
      (Nat.le_mul_of_pos_left p (pa X).pos)
    have hd : q ∣ a X*p-h ↔ p % q = b := by
      rw [← Nat.modEq_iff_dvd' hle, ← ZMod.natCast_eq_natCast_iff,
        Nat.cast_mul, ← be]
      have hi : IsUnit (a X : ZMod q) := u.isUnit
      rw [hi.mul_right_inj, ZMod.natCast_eq_natCast_iff]
      change b % q = p % q ↔ _
      rw [Nat.mod_eq_of_lt (show b < q from ZMod.val_lt _),eq_comm]
    simp only [flag,cls,hd]
  rw [he]
  exact hx b (mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),bc⟩)

def delta (a h q p : ℕ) := flag a h q p - density q
def ballot (a h : ℕ) (T : Finset ℕ) (p : ℕ) := ∑ q ∈ T, delta a h q p

theorem joint (ha : Tendsto a atTop atTop) (pa : ∀ X, (a X).Prime)
    {q r : ℕ} (hh : 0 < h) (hq : h < q) (hr : h < r)
    (pq : q.Prime) (pr : r.Prime) :
    Tendsto (fun X => mass X (fun p => delta (a X) h q p * delta (a X) h r p)) atTop
      (𝓝 (if q = r then density q * (1 - density q) else 0)) := by
  have cq := (pq.coprime_iff_not_dvd.mpr (fun d => hq.not_ge (Nat.le_of_dvd hh d))).symm
  have cr := (pr.coprime_iff_not_dvd.mpr (fun d => hr.not_ge (Nat.le_of_dvd hh d))).symm
  have h1 := flag_limit ha pa pq.pos cq
  have h2 := flag_limit ha pa pr.pos cr
  have hu : Tendsto (fun X => mass X (fun p => flag (a X) h q p * flag (a X) h r p)) atTop
      (𝓝 (if q = r then density q else density q * density r)) := by
    split_ifs with e
    · subst r
      refine h1.congr fun X => ?_
      congr 1
      funext p
      unfold flag
      split <;> simp
    · have co := (Nat.coprime_primes pq pr).mpr e
      have hd : density (q*r) = density q * density r := by
        simp [density, Nat.totient_mul co, mul_comm]
      rw [← hd]
      refine (flag_limit ha pa (Nat.mul_pos pq.pos pr.pos) (cq.mul_right cr)).congr fun X => ?_
      congr 1
      funext p
      have hv : q*r ∣ a X*p-h ↔ q ∣ a X*p-h ∧ r ∣ a X*p-h :=
        ⟨fun d => ⟨dvd_trans (dvd_mul_right _ _) d,dvd_trans (dvd_mul_left _ _) d⟩,
          fun d => co.mul_dvd_of_dvd_of_dvd d.1 d.2⟩
      simp only [flag,hv]
      by_cases hu : q ∣ a X*p-h <;> by_cases hw : r ∣ a X*p-h <;> simp [hu,hw]
  have ht := ((hu.sub (h1.mul_const (density r))).sub (h2.mul_const (density q))).add
    (mass_one.mul_const (density q * density r))
  have he : (if q = r then density q else density q * density r) -
      density q * density r - density r * density q + 1 * (density q * density r) =
      (if q = r then density q * (1 - density q) else 0) := by
    split_ifs with e
    · subst r; ring
    · ring
  rw [he] at ht
  refine ht.congr fun X => ?_
  have add (f g : ℕ → ℝ) : mass X f + mass X g = mass X (fun p => f p + g p) := by
    simp [mass,sum_add_distrib,mul_add]
  rw [← mass_right,← mass_right,← mass_right,← mass_sub,← mass_sub,add]
  congr 1
  funext p
  unfold delta
  ring

theorem variance (ha : Tendsto a atTop atTop) (pa : ∀ X, (a X).Prime) {h : ℕ} (hh : 0 < h) (T : Finset ℕ)
    (hT : ∀ q ∈ T, h < q ∧ q.Prime) :
    Tendsto (fun X => mass X (fun p => ballot (a X) h T p ^ 2)) atTop
      (𝓝 (∑ q ∈ T, density q * (1 - density q))) := by
  have ht : Tendsto (fun X => ∑ q ∈ T, ∑ r ∈ T,
      mass X (fun p => delta (a X) h q p * delta (a X) h r p)) atTop
      (𝓝 (∑ q ∈ T, ∑ r ∈ T, if q = r then density q * (1-density q) else 0)) := by
    apply tendsto_finsetSum
    intro q hq
    apply tendsto_finsetSum
    intro r hr
    exact joint ha pa hh (hT q hq).1 (hT r hr).1 (hT q hq).2 (hT r hr).2
  have he (q) (hq : q ∈ T) :
      (∑ r ∈ T, if q = r then density q * (1-density q) else 0) =
        density q * (1-density q) := by simp [hq]
  rw [sum_congr rfl he] at ht
  refine ht.congr fun X => ?_
  simp only [ballot, sq, sum_mul, mul_sum, mass_sum]
  rw [sum_comm]

def starts (X a h : ℕ) := (P X).filter fun p => X < a*p-h ∧ (a*p-h).Prime

def row (X a h : ℕ) : ℝ := scale X * ((starts X a h).card:ℝ)

theorem row_upper {X : ℕ} (a h : ℕ) (T : Finset ℕ) (hT : ∀ q ∈ T, q ≤ X ∧ q.Prime) :
    row X a h * (∑ q ∈ T, density q)^2 ≤ mass X (fun p => ballot a h T p ^ 2) := by
  unfold row mass
  rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine mul_le_mul_of_nonneg_left ?_ (scale_nonneg X)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show starts X a h ⊆ P X from filter_subset _ _) (fun _ _ _ => sq_nonneg _))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_,hxp,hpr⟩ := mem_filter.mp hp
  have he (q) (hq : q ∈ T) : delta a h q p = -density q := by
    have hd : ¬q ∣ a*p-h := by
      intro d
      rcases (Nat.dvd_prime hpr).mp d with e|e
      · exact (hT q hq).2.ne_one e
      · have := (hT q hq).1
        omega
    simp [delta,flag,hd]
  unfold ballot
  rw [sum_congr rfl he, sum_neg_distrib, neg_sq]

theorem sparse_row (ha : Tendsto a atTop atTop) (pa : ∀ X, (a X).Prime) {h : ℕ} (hh : 0 < h) :
    Tendsto (fun X => row X (a X) h) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨T,hT,hB⟩ := large_sieve_set h (1/ε)
  let D := ∑ q ∈ T, density q
  have hD : 0 < D := lt_trans (by positivity : 0 < 1/ε) hB
  have hv : (∑ q ∈ T, density q * (1-density q)) < ε * D^2 := by
    have hd : 1 < ε * D := by
      rw [mul_comm]
      exact (div_lt_iff₀ hε).mp hB
    refine lt_of_le_of_lt (show _ ≤ D from sum_le_sum fun q _ => by
      nlinarith [sq_nonneg (density q)]) ?_
    nlinarith [mul_lt_mul_of_pos_right hd hD]
  filter_upwards [(variance ha pa hh T hT).eventually (gt_mem_nhds hv),
      eventually_ge_atTop (T.sup id)] with X hx hu
  have ht (q) (hq : q ∈ T) : q ≤ X ∧ q.Prime :=
    ⟨le_trans (le_sup (f := id) hq) hu,(hT q hq).2⟩
  have hp : 0 ≤ row X (a X) h := mul_nonneg (scale_nonneg X) (Nat.cast_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]
  exact lt_of_mul_lt_mul_right ((row_upper (a X) h T ht).trans_lt hx) (sq_nonneg D)

/-- Both factors are prime. X and Y X are the lower ends of the two
factor intervals. No relative growth condition is imposed. -/
def rectangle (X Y h : ℕ) :=
  mass Y (fun r => row X r h)

theorem sparse_rectangle {Y : ℕ → ℕ} (hy : Tendsto Y atTop atTop) (hh : 0 < h) :
    Tendsto (fun X => rectangle X (Y X) h) atTop (𝓝 0) := by
  have hm (X : ℕ) : ∃ r : ℕ, r.Prime ∧ Y X ≤ r ∧
      ∀ s ∈ P (Y X), row X s h ≤ row X r h := by
    by_cases hn : (P (Y X)).Nonempty
    · obtain ⟨r,hr,hmax⟩ := exists_max_image (P (Y X)) (fun s => row X s h) hn
      obtain ⟨hi,hp⟩ := mem_filter.mp hr
      exact ⟨r,hp,(mem_Ioc.mp hi).1.le,hmax⟩
    obtain ⟨r,hr,hp⟩ := Nat.exists_infinite_primes (Y X)
    exact ⟨r,hp,hr,fun s hs => (hn ⟨s,hs⟩).elim⟩
  choose r pr hr hmax using hm
  have ht := (mass_one.comp hy).mul (sparse_row (tendsto_atTop_mono hr hy) pr hh)
  rw [mul_zero] at ht
  refine squeeze_zero (fun X => ?_) (fun X => ?_) ht
  · exact mul_nonneg (scale_nonneg _) (sum_nonneg fun _ _ =>
      mul_nonneg (scale_nonneg _) (Nat.cast_nonneg _))
  · change rectangle X (Y X) h ≤ mass (Y X) (fun _ => 1) * row X (r X) h
    rw [← mass_right]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun s hs => by
      simpa only [one_mul] using hmax X s hs) (scale_nonneg _)

/-- Uniformly bounded signed weights can depend on both factors and the scale.
The estimate still holds after cutting out any subset of the rectangle. -/
theorem signed_rectangle {Y : ℕ → ℕ} (hy : Tendsto Y atTop atTop) (hh : 0 < h)
    (w : ℕ → ℕ → ℕ → ℝ) (C : ℝ)
    (hw : ∀ᶠ X in atTop, ∀ r ∈ P (Y X), ∀ p ∈ starts X r h, |w X r p| ≤ C) :
    Tendsto (fun X => mass (Y X) (fun r =>
      scale X * ∑ p ∈ starts X r h, w X r p)) atTop (𝓝 0) := by
  have ht := (sparse_rectangle hy hh).mul_const C
  rw [zero_mul] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hw] with X hx
  rw [Real.norm_eq_abs,rectangle,← mass_right]
  unfold mass
  rw [abs_mul,abs_of_nonneg (scale_nonneg (Y X))]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun r hr => ?_)) (scale_nonneg _)
  rw [abs_mul,abs_of_nonneg (scale_nonneg X),row,mul_assoc,← nsmul_eq_mul,← sum_const]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun p hp => hx r hr p hp)) (scale_nonneg _)


theorem rectangle_le (X Y h : ℕ) :
    rectangle X Y h ≤ mass Y (fun _ => 1) * mass X (fun _ => 1) := by
  rw [← mass_right]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => ?_) (scale_nonneg _)
  rw [one_mul]
  unfold row mass
  apply mul_le_mul_of_nonneg_left _ (scale_nonneg _)
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))

/-- The entire absolute cost from the competing shifts vanishes.
Any subset, even a moving prefix, is allowed. -/
theorem competing {Y : ℕ → ℕ} (hy : Tendsto Y atTop atTop)
    (w : ℕ → ℕ → ℝ) (hw : ∀ X n, |w X n| ≤ rectangle X (Y X) (gap n)) :
    Tendsto (fun X => ∑' n, ell n * w X n) atTop (𝓝 0) := by
  have ht : Tendsto (fun X => ∑' n, ell n * w X n) atTop
      (𝓝 (∑' _n : ℕ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((arith_sum.div_const denom).mul_right 4) ?_ ?_
    · intro n
      have hz : Tendsto (fun X => w X n) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun X => ?_) (sparse_rectangle hy
          (show 0 < gap n by unfold gap; omega))
        rw [Real.norm_eq_abs]
        exact hw X n
      simpa using hz.const_mul (ell n)
    · have hm := (mass_one.comp hy).mul mass_one
      filter_upwards [hm.eventually (gt_mem_nhds (show (1:ℝ)*1 < 4 by norm_num))]
        with X hx n
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ell_nonneg _)]
      exact mul_le_mul (ell_le n) ((hw X n).trans ((rectangle_le _ _ _).trans hx.le))
        (abs_nonneg _) ((ell_nonneg _).trans (ell_le n))
  simpa using ht

end RiemannResearch.Analysis.FMZPrimeBlocks.Balanced
