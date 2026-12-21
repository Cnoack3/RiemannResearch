import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import RiemannResearch.NumberTheory.PrimeNumberTheorem.Consequences
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Prime blocks for the FMZ signed test. All moduli in the AP limits are fixed.
The starting primes of pairs at any positive even gap lie in (X, 2X].
-/
noncomputable section
set_option autoImplicit false
open Finset Filter Asymptotics
open scoped Topology
open RiemannResearch.NumberTheory.PrimeNumberTheorem

namespace RiemannResearch.Analysis.FMZPrimeBlocks

def P (X : ℕ) := (Ioc X (2*X)).filter Nat.Prime
def scale (X : ℕ) : ℝ := Real.log X / X
def mass (X : ℕ) (f : ℕ → ℝ) : ℝ := scale X * ∑ p ∈ P X, f p
def density (q : ℕ) : ℝ := 1 / (q.totient : ℝ)
def cls (q a p : ℕ) : ℝ := if p % q = a then 1 else 0

theorem scale_nonneg (X : ℕ) : 0 ≤ scale X := by
  rcases X with _|X
  · simp [scale]
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos X)) (by positivity)

def theta (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime, if p % q = a then Real.log p else 0

theorem theta_limit {q a : ℕ} (hq : 1 ≤ q) (ha : a.Coprime q) (hlt : a < q)
    {y : ℝ} (hy : 1 ≤ y) :
    Tendsto (fun X : ℕ => theta q a (y * X) / (X : ℝ)) atTop (𝓝 (y * density q)) := by
  have ht : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hn : ∀ᶠ x : ℝ in atTop, x / (q.totient : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with x hx
    exact div_ne_zero (by linarith) ht.ne'
  have h := (isEquivalent_iff_tendsto_one hn).mp (chebyshev_asymptotic_pnt hq ha hlt)
  have hy' : 0 < y := by linarith
  have hu : Tendsto (fun X : ℕ => y * (X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hy'
  have he := (h.comp hu).mul_const (y * density q)
  rw [one_mul] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  change theta q a (y * X) / (y * X / (q.totient:ℝ)) * (y * density q) = _
  unfold density
  field_simp

def segment (X q a : ℕ) (y : ℝ) :=
  (P X).filter (fun p => p % q = a ∧ (p:ℝ) ≤ y * X)

theorem theta_block (X q a : ℕ) {y : ℝ} (hy : 1 ≤ y) (hy' : y ≤ 2) :
    theta q a (y * X) - theta q a X = ∑ p ∈ segment X q a y, Real.log p := by
  have hX : X ≤ ⌊y * (X:ℝ)⌋₊ := Nat.le_floor (by nlinarith)
  have hsub : (Iic X).filter Nat.Prime ⊆ (Iic ⌊y * (X:ℝ)⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Iic] at hp ⊢
    exact ⟨hp.1.trans hX,hp.2⟩
  have he : segment X q a y =
      (((Iic ⌊y * (X:ℝ)⌋₊).filter Nat.Prime) \ ((Iic X).filter Nat.Prime)).filter
        (fun p => p % q = a) := by
    ext p
    have hn : 0 ≤ y * X := mul_nonneg (by linarith) (Nat.cast_nonneg X)
    constructor
    · intro hp
      obtain ⟨hp,he,hb⟩ := mem_filter.mp hp
      obtain ⟨hp,hpr⟩ := mem_filter.mp hp
      have hxp := (mem_Ioc.mp hp).1
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_Iic.mpr (Nat.le_floor hb),hpr⟩, fun h =>
          hxp.not_ge (mem_Iic.mp (mem_filter.mp h).1)⟩,he⟩
    · intro hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hp,hout⟩ := mem_sdiff.mp hp
      obtain ⟨hp,hpr⟩ := mem_filter.mp hp
      have hb := (Nat.le_floor_iff hn).mp (mem_Iic.mp hp)
      have hxp : X < p := lt_of_not_ge fun h => hout (mem_filter.mpr ⟨mem_Iic.mpr h,hpr⟩)
      have hu : p ≤ 2*X := by
        exact_mod_cast hb.trans (show y * X ≤ 2 * (X:ℝ) by gcongr)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hxp,hu⟩,hpr⟩,he,hb⟩
  unfold theta
  rw [Nat.floor_natCast, ← sum_sdiff hsub, add_sub_cancel_right, he, sum_filter]

theorem segment_limit {q a : ℕ} (hq : 1 ≤ q) (ha : a.Coprime q) (hlt : a < q)
    {y : ℝ} (hy : 1 ≤ y) (hy' : y ≤ 2) :
    Tendsto (fun X => scale X * ((segment X q a y).card : ℝ)) atTop
      (𝓝 ((y-1) * density q)) := by
  have ht := (theta_limit hq ha hlt hy).sub (theta_limit hq ha hlt (le_refl (1:ℝ)))
  simp only [one_mul, ← sub_div, theta_block _ _ _ hy hy'] at ht
  rw [show y * density q - density q = (y-1) * density q by ring] at ht
  have hl : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let r (X : ℕ) := Real.log X / (Real.log 2 + Real.log X)
  have hr : Tendsto r atTop (𝓝 1) := by
    have hz := tendsto_const_nhds (x := (1:ℝ)) |>.sub
      (tendsto_const_nhds (x := Real.log 2) |>.div_atTop
        (tendsto_atTop_mono (f := fun X : ℕ => Real.log X)
        (g := fun X => Real.log 2 + Real.log X)
        (fun X => le_add_of_nonneg_left (Real.log_nonneg (by norm_num))) hl))
    rw [sub_zero] at hz
    refine hz.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with X hX
    have hx : 1 < (X:ℝ) := by exact_mod_cast hX
    have hpos := Real.log_pos hx
    unfold r
    field_simp
    ring
  have hlo := hr.mul ht
  rw [one_mul] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo ht ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have hx : 1 < (X:ℝ) := by exact_mod_cast hX
    have hpos := Real.log_pos hx
    have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    simp only [scale, ← mul_div_assoc, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_sum, mul_comm (Real.log _), ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    have hu := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
    have hb : Real.log p ≤ Real.log 2 + Real.log X := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2.pos)
        (by exact_mod_cast hu)
    unfold r
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hb hpos.le
  · filter_upwards [eventually_ge_atTop 2] with X hX
    simp only [scale, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_comm (Real.log _), ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    exact Real.log_le_log (by exact_mod_cast (show 0 < X by omega))
      (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1.le)

theorem class_limit {q a : ℕ} (hq : 1 ≤ q) (ha : a.Coprime q) (hlt : a < q) :
    Tendsto (fun X => mass X (cls q a)) atTop (𝓝 (density q)) := by
  have h := segment_limit hq ha hlt (by norm_num : (1:ℝ) ≤ 2) le_rfl
  norm_num at h
  refine h.congr fun X => ?_
  have he : segment X q a 2 = (P X).filter (fun p => p % q = a) := by
    ext p
    simp only [segment, P, mem_filter, mem_Ioc]
    constructor
    · exact fun h => ⟨h.1,h.2.1⟩
    · exact fun h => ⟨h.1,h.2,by exact_mod_cast h.1.1.2⟩
  simp [he,mass,cls]

theorem mass_one : Tendsto (fun X => mass X (fun _ => 1)) atTop (𝓝 1) := by
  have he : cls 1 0 = fun _ => 1 := by funext p; simp [cls,Nat.mod_one]
  simpa [he,density] using class_limit (q := 1) (a := 0) le_rfl (by simp) (by decide)


/-- Mark the obstruction q ∣ p+h. For a prime partner larger than q this vanishes. -/
def hit (h q p : ℕ) : ℝ := if q ∣ p+h then 1 else 0

theorem hit_limit {h q : ℕ} (hh : 0 < h) (hq : h < q) (hc : h.Coprime q) :
    Tendsto (fun X => mass X (hit h q)) atTop (𝓝 (density q)) := by
  have ht := class_limit (q := q) (a := q-h) (by omega)
    ((Nat.coprime_self_sub_left hq.le).mpr hc) (by omega)
  have he : hit h q = cls q (q-h) := by
    funext p
    have hm := Nat.mod_lt p (show 0 < q by omega)
    have hd : q ∣ p+h ↔ p%q = q-h := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt hq]
      by_cases hx : p%q+h < q
      · rw [Nat.mod_eq_of_lt hx]; omega
      · rw [Nat.mod_eq_sub_mod (by omega : q ≤ p%q+h), Nat.mod_eq_of_lt (by omega)]
        omega
    simp only [hit, cls, hd]
  rwa [he]

def centered (h q p : ℕ) := hit h q p - density q

theorem mass_sub (X : ℕ) (f g : ℕ → ℝ) :
    mass X (fun p => f p - g p) = mass X f - mass X g := by
  simp only [mass, sum_sub_distrib, mul_sub]

theorem mass_right (X : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    mass X (fun p => f p * c) = mass X f * c := by
  simp only [mass, ← sum_mul, mul_assoc]

theorem centered_limit {h q : ℕ} (hh : 0 < h) (hq : h < q) (hc : h.Coprime q) :
    Tendsto (fun X => mass X (centered h q)) atTop (𝓝 0) := by
  have ht := (hit_limit hh hq hc).sub (mass_one.mul_const (density q))
  simp only [one_mul, sub_self] at ht
  refine ht.congr fun X => ?_
  rw [← mass_right, ← mass_sub]
  simp only [one_mul]
  rfl

theorem covariance {h q r : ℕ} (hh : 0 < h) (hq : h < q) (hr : h < r)
    (pq : q.Prime) (pr : r.Prime) :
    Tendsto (fun X => mass X (fun p => centered h q p * centered h r p)) atTop
      (𝓝 (if q = r then density q * (1 - density q) else 0)) := by
  have cq := (pq.coprime_iff_not_dvd.mpr (fun d => hq.not_ge (Nat.le_of_dvd hh d))).symm
  have cr := (pr.coprime_iff_not_dvd.mpr (fun d => hr.not_ge (Nat.le_of_dvd hh d))).symm
  have hu : Tendsto (fun X => mass X (fun p => hit h q p * hit h r p)) atTop
      (𝓝 (if q = r then density q else density q * density r)) := by
    split_ifs with e
    · subst r
      refine (hit_limit hh hq cq).congr fun X => ?_
      congr 1
      funext p
      unfold hit
      split <;> simp
    · have co := (Nat.coprime_primes pq pr).mpr e
      have hd : density (q*r) = density q * density r := by
        simp [density, Nat.totient_mul co, mul_comm]
      rw [← hd]
      refine (hit_limit hh (hq.trans_le (Nat.le_mul_of_pos_right q pr.pos))
        (cq.mul_right cr)).congr fun X => ?_
      congr 1
      funext p
      have hv : q*r ∣ p+h ↔ q ∣ p+h ∧ r ∣ p+h :=
        ⟨fun d => ⟨dvd_trans (dvd_mul_right _ _) d,dvd_trans (dvd_mul_left _ _) d⟩,
          fun d => co.mul_dvd_of_dvd_of_dvd d.1 d.2⟩
      simp only [hit,hv]
      by_cases hu : q ∣ p+h <;> by_cases hw : r ∣ p+h <;> simp [hu,hw]
  have ht := (hu.sub ((hit_limit hh hq cq).mul_const (density r))).sub
    ((centered_limit hh hr cr).mul_const (density q))
  have he : (if q = r then density q else density q * density r) -
      density q * density r - 0 * density q =
      (if q = r then density q * (1 - density q) else 0) := by
    split_ifs with e
    · subst r; ring
    · ring
  rw [he] at ht
  refine ht.congr fun X => ?_
  rw [← mass_right, ← mass_right, ← mass_sub, ← mass_sub]
  congr 1
  funext p
  unfold centered
  ring

def shiftSet (X h : ℕ) := (P X).filter fun p => (p+h).Prime ∧ p+h ≤ 2*X+2

def pairMass (X h : ℕ) := scale X * ((shiftSet X h).card:ℝ)
def score (T : Finset ℕ) (h p : ℕ) : ℝ := ∑ q ∈ T, centered h q p

theorem mass_sum (X : ℕ) (T : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    mass X (fun p => ∑ q ∈ T, f q p) = ∑ q ∈ T, mass X (f q) := by
  unfold mass
  rw [sum_comm, mul_sum]

theorem score_variance {h : ℕ} (hh : 0 < h) (T : Finset ℕ)
    (hT : ∀ q ∈ T, h < q ∧ q.Prime) :
    Tendsto (fun X => mass X (fun p => score T h p ^ 2)) atTop
      (𝓝 (∑ q ∈ T, density q * (1 - density q))) := by
  have ht : Tendsto (fun X => ∑ q ∈ T, ∑ r ∈ T,
      mass X (fun p => centered h q p * centered h r p)) atTop
      (𝓝 (∑ q ∈ T, ∑ r ∈ T, if q = r then density q * (1-density q) else 0)) := by
    apply tendsto_finsetSum
    intro q hq
    apply tendsto_finsetSum
    intro r hr
    exact covariance hh (hT q hq).1 (hT r hr).1 (hT q hq).2 (hT r hr).2
  have he (q) (hq : q ∈ T) :
      (∑ r ∈ T, if q = r then density q * (1-density q) else 0) =
        density q * (1-density q) := by simp [hq]
  rw [sum_congr rfl he] at ht
  refine ht.congr fun X => ?_
  simp only [score, sq, sum_mul, mul_sum, mass_sum]
  rw [sum_comm]

theorem sieve_upper {X h : ℕ} (T : Finset ℕ) (hT : ∀ q ∈ T, q ≤ X ∧ q.Prime) :
    pairMass X h * (∑ q ∈ T, density q)^2 ≤ mass X (fun p => score T h p ^ 2) := by
  unfold pairMass mass
  rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine mul_le_mul_of_nonneg_left ?_ (scale_nonneg X)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show shiftSet X h ⊆ P X from filter_subset _ _) (fun _ _ _ => sq_nonneg _))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp,hpr,_⟩ := mem_filter.mp hp
  have hxp := (mem_Ioc.mp (mem_filter.mp hp).1).1
  have he (q) (hq : q ∈ T) : centered h q p = -density q := by
    have hd : ¬q ∣ p+h := by
      intro d
      rcases (Nat.dvd_prime hpr).mp d with e|e
      · exact (hT q hq).2.ne_one e
      · have := (hT q hq).1
        omega
    simp [centered,hit,hd]
  unfold score
  rw [sum_congr rfl he, sum_neg_distrib, neg_sq]

theorem large_sieve_set (h : ℕ) (B : ℝ) :
    ∃ T : Finset ℕ, (∀ q ∈ T, h < q ∧ q.Prime) ∧ B < ∑ q ∈ T, density q := by
  by_contra! hx
  let f := Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ)/n)
  apply not_summable_one_div_on_primes
  change Summable f
  have hf (i : ℕ) : 0 ≤ f i := by
    unfold f
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
  refine summable_of_sum_range_le hf (c := (∑ i ∈ range (h+1), f i) + B) ?_
  intro n
  let T := (range n).filter fun p => h < p ∧ p.Prime
  have hs (p) (hp : p ∈ T) := (mem_filter.mp hp).2
  calc
    _ ≤ ∑ i ∈ range (h+1) ∪ T, f i := by
      rw [← sum_filter_of_ne (s := range n) (p := fun i : ℕ => i.Prime)
        (by intro i _ hi; by_contra hn; exact hi (Set.indicator_of_notMem hn _))]
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hf i)
      intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      rcases le_or_gt i h with hle|hlt
      · exact mem_union_left _ (mem_range.mpr (by omega))
      exact mem_union_right _ (mem_filter.mpr ⟨hi,hlt,hp⟩)
    _ = (∑ i ∈ range (h+1), f i) + ∑ i ∈ T, f i := by
      apply sum_union
      exact disjoint_left.mpr fun i hi hi' => (hs i hi').1.not_ge
        (Nat.le_of_lt_succ (mem_range.mp hi))
    _ ≤ _ := by
      refine add_le_add le_rfl (le_trans (sum_le_sum ?_) (hx T hs))
      intro p hp
      have pp := (hs p hp).2
      have ht : 0 < (p.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr pp.pos)
      unfold f density
      rw [Set.indicator_of_mem (show p ∈ {p : ℕ | p.Prime} from pp)]
      exact one_div_le_one_div_of_le ht (by exact_mod_cast Nat.totient_le p)

/-- Every fixed positive shift contributes o(X/log X) pairs, unconditionally.
This is weaker than an upper sieve on the X/log² X scale. -/
theorem sparse_pairs {h : ℕ} (hh : 0 < h) :
    Tendsto (fun X => pairMass X h) atTop (𝓝 0) := by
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
  filter_upwards [(score_variance hh T hT).eventually (gt_mem_nhds hv),
      eventually_ge_atTop (T.sup id)] with X hx hu
  have ht (q) (hq : q ∈ T) : q ≤ X ∧ q.Prime :=
    ⟨le_trans (le_sup (f := id) hq) hu,(hT q hq).2⟩
  have hp : 0 ≤ pairMass X h := mul_nonneg (scale_nonneg X) (Nat.cast_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]
  exact lt_of_mul_lt_mul_right ((sieve_upper (h := h) T ht).trans_lt hx) (sq_nonneg D)
open Finset MeasureTheory Filter
open scoped Topology

def pref (S : Finset ℕ) (y : ℕ → ℝ) (t : ℝ) : ℝ := ((S.filter fun p => y p ≤ t).card : ℝ)

theorem pref_abel (S : Finset ℕ) (y : ℕ → ℝ) (hy : ∀ p ∈ S, y p ∈ Set.Ioc (1 : ℝ) 2)
    {f g : ℝ → ℂ} (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) :
    (∑ p ∈ S, f (y p)) = (S.card:ℂ) * f 2 - ∫ t in Set.Ioc (1 : ℝ) 2, (pref S y t : ℂ) * g t := by
  have e (t : ℝ) : (pref S y t : ℂ) * g t = ∑ p ∈ S, (Set.Ici (y p)).indicator g t := by
    simp only [Set.indicator, Set.mem_Ici, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      pref, Complex.ofReal_natCast]
  have hi : IntegrableOn g (Set.Ioc (1 : ℝ) 2) :=
    hg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  simp_rw [e]
  rw [integral_finsetSum S (f := fun p => (Set.Ici (y p)).indicator g)
    (fun p _ => hi.indicator measurableSet_Ici)]
  have et (p : ℕ) (hp : p ∈ S) :
      (∫ t in Set.Ioc (1 : ℝ) 2, (Set.Ici (y p)).indicator g t) = f 2 - f (y p) := by
    have h := hy p hp
    have hs : Set.Ioc (1 : ℝ) 2 ∩ Set.Ici (y p) = Set.Icc (y p) 2 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      constructor
      · exact fun H => ⟨H.2,H.1.2⟩
      · exact fun H => ⟨⟨h.1.trans_le H.1,H.2⟩,H.1⟩
    rw [setIntegral_indicator measurableSet_Ici, hs, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h.2]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hg.intervalIntegrable _ _)
  rw [sum_congr rfl et, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_sub_cancel]

theorem pref_limit (S : ℕ → Finset ℕ) (y : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (c : ℝ)
    (hy : ∀ᶠ n in atTop, ∀ p ∈ S n, y n p ∈ Set.Ioc (1 : ℝ) 2)
    (hw : ∀ᶠ n in atTop, 0 ≤ w n)
    (hl : ∀ t ∈ Set.Ioc (1 : ℝ) 2,
      Tendsto (fun n => w n * pref (S n) (y n) t) atTop (𝓝 (c * (t - 1))))
    {f g : ℝ → ℂ} (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) :
    Tendsto (fun n => (w n : ℂ) * ∑ p ∈ S n, f (y n p)) atTop
      (𝓝 ((c:ℂ) * ∫ t in (1:ℝ)..2, f t)) := by
  have hc : Tendsto (fun n => w n * ((S n).card:ℝ)) atTop (𝓝 c) := by
    have H := hl 2 (by constructor <;> norm_num)
    norm_num at H
    refine H.congr' ?_
    filter_upwards [hy] with n hn
    have hs : ((S n).filter fun p => y n p ≤ 2) = S n :=
      filter_true_of_mem (fun p hp => (hn p hp).2)
    simp only [pref, hs]
  let F (n : ℕ) (t : ℝ) := ((w n * pref (S n) (y n) t : ℝ) : ℂ) * g t
  have I : Tendsto (fun n => ∫ t in Set.Ioc (1 : ℝ) 2, F n t) atTop
      (𝓝 (∫ t in Set.Ioc (1 : ℝ) 2, ((c*(t-1) : ℝ):ℂ) * g t)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t => (c+1) * ‖g t‖) ?_ ?_
      ((continuous_const.mul hg.norm).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) ?_
    · apply Eventually.of_forall
      intro n
      have hm : Monotone (pref (S n) (y n)) := by
        intro u v huv
        unfold pref
        apply Nat.cast_le.mpr
        apply card_le_card
        intro p hp
        obtain ⟨hp,h⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨hp,h.trans huv⟩
      have hmeas : Measurable (fun t => w n * pref (S n) (y n) t) :=
        measurable_const.mul hm.measurable
      exact ((Complex.continuous_ofReal.measurable.comp hmeas).mul
        hg.measurable).aestronglyMeasurable
    · filter_upwards [hw, hc.eventually (gt_mem_nhds (show c < c+1 by linarith))] with n hn hC
      apply ae_of_all
      intro t
      have h0 : 0 ≤ pref (S n) (y n) t := Nat.cast_nonneg _
      have ht : pref (S n) (y n) t ≤ ((S n).card:ℝ) :=
        Nat.cast_le.mpr (card_le_card (filter_subset _ _))
      unfold F
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn h0)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left ht hn).trans hC.le) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact ((Complex.continuous_ofReal.tendsto _).comp (hl t ht)).mul tendsto_const_nhds
  have ib := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (1:ℝ)) (b := 2) (u := fun x : ℝ => (x:ℂ)-1) (u' := fun _ => (1:ℂ))
    (v := f) (v' := g)
    (fun x _ => by simpa using ((hasDerivAt_id' x).ofReal_comp.sub_const (1:ℂ)))
    (fun x _ => hd x) (continuous_const.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  norm_num at ib
  have J := (((Complex.continuous_ofReal.tendsto _).comp hc).mul
    (tendsto_const_nhds (x := f 2))).sub I
  have eq : (∫ t in Set.Ioc (1 : ℝ) 2, ((c*(t-1) : ℝ):ℂ) * g t) =
      (c:ℂ) * (f 2 - ∫ t in (1:ℝ)..2, f t) := by
    simp_rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, mul_assoc]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2), ib]
  rw [eq, show (c:ℂ)*f 2 - (c:ℂ)*(f 2 - ∫ t in (1:ℝ)..2, f t) =
    (c:ℂ)*(∫ t in (1:ℝ)..2, f t) by ring] at J
  refine J.congr' ?_
  filter_upwards [hy] with n hn
  simp only [Function.comp_apply, pref_abel (S n) (y n) hn hd hg, F, Complex.ofReal_mul,
    Complex.ofReal_natCast, mul_sub, mul_assoc, integral_const_mul]

theorem fixed_AP_test {q a : ℕ} (hq : 1 ≤ q) (ha : a.Coprime q) (hlt : a < q)
    {f g : ℝ → ℂ} (hd : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) :
    Tendsto (fun X : ℕ => (scale X : ℂ) * ∑ p ∈ (P X).filter (fun p => p % q = a),
      f ((p:ℝ)/X)) atTop (𝓝 ((density q:ℂ) * ∫ t in (1:ℝ)..2, f t)) := by
  refine pref_limit (fun X => (P X).filter (fun p => p % q = a))
    (fun X p => (p:ℝ)/X) scale (density q) ?_ (Eventually.of_forall scale_nonneg) ?_ hd hg
  · filter_upwards [eventually_ge_atTop 1] with X hX
    intro p hp
    have hpos : (0:ℝ) < X := Nat.cast_pos.mpr hX
    obtain ⟨hp1,hp2⟩ := Finset.mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1
    constructor
    · rw [lt_div_iff₀ hpos, one_mul]
      exact_mod_cast hp1
    · rw [div_le_iff₀ hpos]
      exact_mod_cast hp2
  · intro t ht
    rw [mul_comm (density q)]
    refine (segment_limit hq ha hlt ht.1.le ht.2).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX
    have hpos : (0:ℝ) < X := Nat.cast_pos.mpr hX
    simp only [pref, segment, Finset.filter_filter, div_le_iff₀ hpos]

theorem fixed_AP_exp {q a : ℕ} (hq : 1 ≤ q) (ha : a.Coprime q) (hlt : a < q) (z : ℂ) :
    Tendsto (fun X : ℕ => (scale X : ℂ) * ∑ p ∈ (P X).filter (fun p => p % q = a),
      Complex.exp (((p:ℝ)/X : ℝ) * z)) atTop
      (𝓝 ((density q:ℂ) * ∫ t in (1:ℝ)..2, Complex.exp ((t:ℂ)*z))) := by
  refine fixed_AP_test hq ha hlt (f := fun t : ℝ => Complex.exp ((t:ℂ)*z))
    (g := fun t : ℝ => Complex.exp ((t:ℂ)*z)*z) ?_ (by fun_prop)
  intro t
  simpa using (((hasDerivAt_id' t).ofReal_comp.mul_const z).cexp)

def unitsBelow (q : ℕ) := (range q).filter fun a => a.Coprime q

def kernel (s t : ℝ) := Complex.exp ((t:ℂ) * ((s:ℂ) * Complex.I))

/-- Rational phase w on the residue classes, with displacement s/X in radians. -/
def wave (X q : ℕ) (w : ℕ → ℂ) (s : ℝ) :=
  (scale X : ℂ) * ∑ p ∈ P X, w (p%q) * kernel s ((p:ℝ)/X)

def profile (q : ℕ) (w : ℕ → ℂ) (s : ℝ) :=
  (∑ a ∈ unitsBelow q, w a) * (density q : ℂ) * ∫ t in (1:ℝ)..2, kernel s t

theorem wave_limit {q : ℕ} (hq : 1 ≤ q) (w : ℕ → ℂ) (s : ℝ) :
    Tendsto (fun X => wave X q w s) atTop (𝓝 (profile q w s)) := by
  let z := (s:ℂ) * Complex.I
  have ht : Tendsto (fun X : ℕ => ∑ a ∈ unitsBelow q,
      w a * ((scale X:ℂ) * ∑ p ∈ (P X).filter (fun p => p % q = a), kernel s ((p:ℝ)/X)))
      atTop (𝓝 (profile q w s)) := by
    unfold profile
    rw [sum_mul, sum_mul]
    apply tendsto_finsetSum
    intro a ha
    obtain ⟨ha,hc⟩ := mem_filter.mp ha
    rw [mul_assoc]
    exact (fixed_AP_exp hq hc (mem_range.mp ha) z).const_mul (w a)
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop q] with X hx
  unfold wave
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hp,pr⟩ := mem_filter.mp hp
  have hu := (mem_Ioc.mp hp).1
  have hc : Nat.Coprime (p%q) q := by
    have h := pr.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd hq d; omega)
    unfold Nat.Coprime at *
    rw [← Nat.gcd_rec q p, Nat.gcd_comm]
    exact h
  have hmem : p%q ∈ unitsBelow q := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),hc⟩
  simp only [sum_ite_eq, if_pos hmem]
  ring

theorem wave_bound {q : ℕ} {w : ℕ → ℂ} (hw : ∀ a, ‖w a‖ ≤ 1) (X : ℕ) (s : ℝ) :
    ‖wave X q w s‖ ≤ mass X (fun _ => 1) := by
  unfold wave mass
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (scale_nonneg X)]
  apply mul_le_mul_of_nonneg_left _ (scale_nonneg X)
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  have hk (t : ℝ) : ‖kernel s t‖ = 1 := by
    simp [kernel,Complex.norm_exp]
  rw [norm_mul,hk,mul_one]
  exact hw _


def fullP (X : ℕ) := (Ioc X (2*X+2)).filter Nat.Prime

def fullWave (X q : ℕ) (w : ℕ → ℂ) (s : ℝ) :=
  (scale X : ℂ) * ∑ p ∈ fullP X, w (p%q) * kernel s ((p:ℝ)/X)

theorem root_phase {q : ℕ} {ζ : ℂ} (hz : ζ ^ q = 1) (X : ℕ) (s : ℝ) :
    fullWave X q (fun a => ζ^a) s =
      (scale X : ℂ) * ∑ p ∈ fullP X, ζ^p * kernel s ((p:ℝ)/X) := by
  unfold fullWave
  refine congrArg _ (sum_congr rfl fun p _ => ?_)
  have he : ζ^(p%q) = ζ^p := by
    calc
      _ = ζ^(p%q + q*(p/q)) := by rw [pow_add, pow_mul, hz, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  exact congrArg (fun z => z * kernel s ((p:ℝ)/X)) he

theorem scale_limit : Tendsto scale atTop (𝓝 0) := by
  refine (x_log_x_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop.congr ?_
  intro X
  simp [scale, inv_div]

theorem endpoint_error {q : ℕ} {w : ℕ → ℂ} (hw : ∀ a, ‖w a‖ ≤ 1) (X : ℕ) (s : ℝ) :
    ‖fullWave X q w s - wave X q w s‖ ≤ scale X * 2 := by
  have hs : P X ⊆ fullP X := by
    intro p hp
    simp only [P, fullP, mem_filter, mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  have he : fullP X \ P X ⊆ Ioc (2*X) (2*X+2) := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    obtain ⟨hp,hpr⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hp
    exact mem_Ioc.mpr ⟨lt_of_not_ge (fun hm =>
      hn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1,hm⟩,hpr⟩)),h2⟩
  unfold fullWave wave
  rw [← mul_sub, ← sum_sdiff hs, add_sub_cancel_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (scale_nonneg X)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (scale_nonneg X)
  calc
    _ ≤ ∑ _p ∈ fullP X \ P X, (1:ℝ) := by
      refine sum_le_sum fun p _ => ?_
      have hk (t : ℝ) : ‖kernel s t‖ = 1 := by simp [kernel,Complex.norm_exp]
      rw [norm_mul,hk,mul_one]
      exact hw _
    _ ≤ 2 := by
      have hcard := card_le_card he
      rw [Nat.card_Ioc] at hcard
      simp only [sum_const, nsmul_eq_mul,mul_one]
      exact_mod_cast (show (fullP X \ P X).card ≤ 2 by omega)

theorem full_wave_limit {q : ℕ} (hq : 1 ≤ q) {w : ℕ → ℂ} (hw : ∀ a, ‖w a‖ ≤ 1)
    (s : ℝ) : Tendsto (fun X => fullWave X q w s) atTop (𝓝 (profile q w s)) := by
  have hz := scale_limit.mul_const 2
  rw [zero_mul] at hz
  have ht : Tendsto (fun X => fullWave X q w s - wave X q w s) atTop (𝓝 0) :=
    squeeze_zero_norm (fun X => endpoint_error hw X s) hz
  simpa using ht.add (wave_limit hq w s)

theorem full_bound {q : ℕ} {w : ℕ → ℂ} (hw : ∀ a, ‖w a‖ ≤ 1) (X : ℕ) (s : ℝ) :
    ‖fullWave X q w s‖ ≤ scale X * 2 + mass X (fun _ => 1) := by
  exact (norm_le_norm_sub_add (fullWave X q w s) (wave X q w s)).trans
    (add_le_add (endpoint_error hw X s) (wave_bound hw X s))

/-- Local major-arc integral after changing variables to s = X times the
angular displacement. F includes the signed test translated to the center. -/
def arc (X q : ℕ) (w : ℕ → ℂ) (F : ℝ → ℝ) (R : ℝ) :=
  ∫ s in Set.Ioc (-R) R, F (s/X) * ‖fullWave X q w s‖^2

theorem fixed_arc_limit {q : ℕ} (hq : 1 ≤ q) {w : ℕ → ℂ} (hw : ∀ a, ‖w a‖ ≤ 1)
    {F : ℝ → ℝ} (hf : Continuous F) {C : ℝ} (hb : ∀ s, |F s| ≤ C) (R : ℝ) :
    Tendsto (fun X => arc X q w F R) atTop
      (𝓝 (F 0 * ∫ s in Set.Ioc (-R) R, ‖profile q w s‖^2)) := by
  rw [← integral_const_mul]
  unfold arc
  apply MeasureTheory.tendsto_integral_filter_of_norm_le_const
  · apply Eventually.of_forall
    intro X
    apply Continuous.aestronglyMeasurable
    unfold fullWave kernel
    fun_prop
  · refine ⟨C * 2^2, ?_⟩
    filter_upwards [show ∀ᶠ X in atTop, scale X * 2 + mass X (fun _ => 1) < 2 from
      (show Tendsto (fun X => scale X * 2 + mass X (fun _ => 1)) atTop (𝓝 1) by
        simpa using (scale_limit.mul_const 2).add mass_one).eventually
          (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with X hx
    apply ae_of_all
    intro s
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖fullWave X q w s‖)]
    exact mul_le_mul (hb _) (pow_le_pow_left₀ (norm_nonneg _)
      ((full_bound (q := q) hw X s).trans hx.le) 2) (sq_nonneg _) ((abs_nonneg _).trans (hb 0))
  · apply ae_of_all
    intro s
    have ht : Tendsto (fun X : ℕ => s/(X:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact ((hf.tendsto 0).comp ht).mul ((full_wave_limit hq hw s).norm.pow 2)

/-- A block of rational centers, with independent translated test functions.
The a/q phase is supplied by w. The displacement variable is in radians. -/
theorem finite_arc_limit (D : Finset ℕ) (q : ℕ → ℕ) (w : ℕ → ℕ → ℂ)
    (F : ℕ → ℝ → ℝ) (R : ℝ) (hq : ∀ i ∈ D, 1 ≤ q i)
    (hw : ∀ i ∈ D, ∀ a, ‖w i a‖ ≤ 1) (hf : ∀ i ∈ D, Continuous (F i))
    (hb : ∀ i ∈ D, ∃ C, ∀ s, |F i s| ≤ C) :
    Tendsto (fun X => ∑ i ∈ D, arc X (q i) (w i) (F i) R) atTop
      (𝓝 (∑ i ∈ D, F i 0 * ∫ s in Set.Ioc (-R) R, ‖profile (q i) (w i) s‖^2)) := by
  apply tendsto_finsetSum
  intro i hi
  obtain ⟨C,hC⟩ := hb i hi
  exact fixed_arc_limit (hq i hi) (hw i hi) (hf i hi) hC R

/-- The signed remainder uses the same weights at both endpoints. -/
def countAt (x h d : ℕ) : ℝ := ∑ p ∈ (Iic x).filter Nat.Prime, hit h d p

def remainder (x h d : ℕ) (Y : ℕ → ℝ) := countAt x h d - Y x * density d

theorem sieve_linear {X h : ℕ} (D : Finset ℕ) (w : ℕ → ℝ) (Y : ℕ → ℝ)
    (h1 : 1 ∈ D) (hw : w 1 = 1) (hD : ∀ d ∈ D, d ≤ X)
    (hplus : ∀ p ∈ P X, 0 ≤ ∑ d ∈ D, w d * hit h d p) :
    ((shiftSet X h).card:ℝ) ≤
      (Y (2*X) - Y X) * (∑ d ∈ D, w d * density d) +
      ∑ d ∈ D, w d * (remainder (2*X) h d Y - remainder X h d Y) := by
  have eq (d : ℕ) : (∑ p ∈ P X, hit h d p) = countAt (2*X) h d - countAt X h d := by
    have hs : (Iic X).filter Nat.Prime ⊆ (Iic (2*X)).filter Nat.Prime := by
      intro i hi
      simp only [mem_filter, mem_Iic] at hi ⊢
      exact ⟨by omega,hi.2⟩
    unfold countAt
    rw [← sum_sdiff hs, add_sub_cancel_right]
    congr 1
    ext p
    simp only [P,mem_filter,mem_Ioc]
    grind
  calc
    _ = ∑ p ∈ shiftSet X h, (1:ℝ) := by simp
    _ ≤ ∑ p ∈ shiftSet X h, ∑ d ∈ D, w d * hit h d p := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp,hpr,_⟩ := mem_filter.mp hp
      have hxp := (mem_Ioc.mp (mem_filter.mp hp).1).1
      rw [sum_eq_single_of_mem 1 h1]
      · simp [hit,hw]
      · intro d hd hn
        have he : ¬d ∣ p+h := by
          intro hu
          have := (Nat.dvd_prime hpr).mp hu
          have := hD d hd
          omega
        simp [hit,he]
    _ ≤ ∑ p ∈ P X, ∑ d ∈ D, w d * hit h d p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p hp _ => hplus p hp)
    _ = _ := by
      rw [sum_comm, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      rw [← mul_sum,eq]
      unfold remainder
      ring

/-- A growing family of arcs can be exhausted slowly, without a uniform PNT.
No logarithmic rate is asserted. -/
theorem slow_exhaustion (A : ℕ → ℕ → ℝ) (B : ℕ → ℝ)
    (h : ∀ m, Tendsto (fun X => A m X) atTop (𝓝 (B m))) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
      Tendsto (fun X => A (r X) X - B (r X)) atTop (𝓝 0) := by
  classical
  let good (X m : ℕ) := |A m X - B m| < 1 / ((m:ℝ)+1)
  let r (X : ℕ) := Nat.findGreatest (good X) X
  have he (m : ℕ) : ∀ᶠ X in atTop, good X m := by
    simpa only [good,Real.dist_eq] using
      (Metric.tendsto_nhds.mp (h m) (1/((m:ℝ)+1)) (by positivity))
  have hr : Tendsto r atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [he m,eventually_ge_atTop m] with X hx hm
    exact Nat.le_findGreatest hm hx
  refine ⟨r,hr,?_⟩
  have hz : Tendsto (fun X => 1/((r X:ℝ)+1)) atTop (𝓝 0) := by
    have ht : Tendsto (fun X => (r X:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (f := fun X => (r X:ℝ)) (fun _ => by linarith)
        (tendsto_natCast_atTop_atTop.comp hr)
    exact tendsto_const_nhds.div_atTop ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he 0, hz.eventually (gt_mem_nhds hε)] with X hX hx
  have hu : good X (r X) := Nat.findGreatest_spec (Nat.zero_le X) hX
  rw [Real.dist_eq, sub_zero]
  exact lt_trans hu hx

end RiemannResearch.Analysis.FMZPrimeBlocks
