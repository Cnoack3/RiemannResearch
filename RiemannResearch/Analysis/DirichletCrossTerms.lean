import RiemannResearch.Analysis.DirichletHeightOne
import RiemannResearch.Analysis.DirichletBlockGram
import RiemannResearch.Analysis.ParetoCharacterTrace
import RiemannResearch.Analysis.TwinJointGram
import RiemannResearch.NumberTheory.GRHProgressions.Growth
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Signed character pairs at height one

Mixed TP-06 paper-4473. We separate the character terms before powering.
The removed set can depend on the site. The spectral bound uses the actual
regularized L-function zeros. The final transfer uses the explicit formula
hypothesis of DirichletHeightOne. No cofinal crossing is assumed or asserted.
-/

noncomputable section
open Finset Filter
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.DirichletCrossTerms
open RiemannResearch.NumberTheory.GRHProgressions.Goldbach
open DirichletHeightOne DirichletBlockGram ParetoCharacterTrace TwinJointGram

theorem inside (R L t : ℝ) (ht : |t| ≤ 1) : ‖kernel R L t‖ ≤ 1 := by
  have hr := Real.cosh_pos R
  have hh : Real.cosh (R * Real.sqrt (1-t^2)) ≤ Real.cosh R := by
    rw [Real.cosh_le_cosh, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.sqrt_le_one.mpr (by nlinarith))
  have hs : |if t = 0 then (1 : ℝ) else Real.sin t / t| ≤ 1 := by
    split
    · norm_num
    · rename_i h
      rw [abs_div, div_le_iff₀ (abs_pos.mpr h),one_mul]
      exact Real.abs_sin_le_abs
  rw [kernel, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, taper, if_pos ht, abs_mul, abs_pow, abs_pow]
  have hc : |Real.cosh (R * Real.sqrt (1-t^2)) / Real.cosh R| ≤ 1 := by
    rw [abs_div, abs_of_pos (Real.cosh_pos _), abs_of_pos hr, div_le_iff₀ hr, one_mul]
    exact hh
  calc
    _ ≤ (1 : ℝ) ^ 2 * 1^4 := by gcongr
    _ = _ := by norm_num

/-- Uniform in the level, modulation and radius. Multiplicity is retained. -/
theorem low_bound (grh : GRH) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : Char q) (R L : ℝ),
      ‖low R L χ‖ ≤ K * Real.log (4 * q) := by
  classical
  obtain ⟨K,hK,h⟩ := uniform_dirichlet_zero_slice grh
  refine ⟨K,hK,?_⟩
  intro q _ χ R L
  obtain ⟨hf,hb⟩ := h q χ 0
  let S := criticalZeroSlice (regularizedL χ) 0
  let m (z : ℂ) : ℝ := analyticOrderNatAt (regularizedL χ) z
  have hs {α : Type} [Zero α] (f : ℂ → α) :
      Function.support (S.indicator f) ⊆ (hf.toFinset : Set ℂ) := by
    intro z hz
    apply hf.mem_toFinset.mpr
    by_contra hn
    exact hz (Set.indicator_of_notMem hn _)
  change (∑ᶠ z, S.indicator m z) ≤ _ at hb
  rw [finsum_eq_sum_of_support_subset _ (hs m), abs_zero,
    show 2 * (q : ℝ) * (2 + 0) = 4 * q by ring] at hb
  unfold low
  rw [finsum_eq_sum_of_support_subset _ (hs (atom R L χ))]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hb)
  intro z hz
  have hz' := hf.mem_toFinset.mp hz
  have ht : |z.im| ≤ 1 := by simpa using hz'.2.2.1
  rw [Set.indicator_of_mem hz',Set.indicator_of_mem hz',atom,norm_mul,Complex.norm_natCast]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (inside R L _ ht)

variable {q : ℕ}

def coeff (Z : Char q → ℂ) (b : ℕ → ℝ) (n : ℕ) (χ : Char q) : ℝ :=
  (((χ⁻¹ (-(n : ZMod q)) - χ⁻¹ n) * Z χ) / (q.totient : ℂ)).re /
    (b n * Real.log n)

def rowSum (Z : Char q → ℂ) (b : ℕ → ℝ) (n : ℕ) : ℝ := ∑ χ, coeff Z b n χ

theorem sum_coeff (Z : Char q → ℂ) (b : ℕ → ℝ) (n : ℕ) :
    rowSum Z b n = (oddRead (n : ZMod q) Z).re / (b n * Real.log n) := by
  simp only [rowSum,coeff,oddRead,Finset.sum_div,Complex.re_sum]

theorem abs_row (Z : Char q → ℂ) (b : ℕ → ℝ) (n : ℕ) :
    |rowSum Z b n| = amp Z b n := by rw [sum_coeff]; rfl

def ceilingCoeff (q : ℕ) (R : ℝ) : ℝ :=
  Real.cosh R ^ 2 / (8 * (q.totient : ℝ))

theorem coeff_bound [NeZero q] {Z : Char q → ℂ} {b : ℕ → ℝ} {n : ℕ}
    {K R : ℝ} (hu : IsUnit (n : ZMod q)) (hp : 0 < b n * Real.log n)
    (he : error K q R ≤ b n * Real.log n / 16)
    (χ : Char q) (hl : ‖Z χ‖ ≤ K * Real.log (4 * q)) :
    |coeff Z b n χ| ≤ ceilingCoeff q R := by
  have hv {x : ZMod q} (hx : IsUnit x) : ‖χ⁻¹ x‖ = 1 := by
    obtain ⟨u,rfl⟩ := hx
    simp
  have hd : ‖χ⁻¹ (-(n : ZMod q)) - χ⁻¹ n‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hv hu.neg,hv hu]
    norm_num
  have ht : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hc := Real.cosh_pos R
  unfold error at he
  rw [div_le_iff₀ (by positivity)] at he
  rw [coeff,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, Complex.norm_natCast, norm_mul, div_le_iff₀ ht]
  apply le_trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  unfold ceilingCoeff
  field_simp
  linarith only [hl,he]

def BlockControl (X : ℕ) (R : ℝ) (Z : Char q → ℂ) (b : ℕ → ℝ) : Prop :=
  3 ≤ X ∧ Accurate X Z b ∧
    ∀ n ∈ support X, ∀ χ : Char q, |coeff Z b n χ| ≤ ceilingCoeff q R

/-- The stronger of the two calibration demands is imposed uniformly.
No per-character upper estimate is an input. -/
theorem control (grh : GRH) :
    ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (M d : ℕ), bandFormula q M X →
      (X : ℝ) * (4 / 5 : ℝ) ^ d < 1 →
      BlockControl X (radius X) (low (radius X) (Real.log X) : Char q → ℂ)
        (weight (radius X) (Real.log X)) := by
  obtain ⟨D,hD,hr⟩ := readout grh
  obtain ⟨K,hK,hk⟩ := low_bound grh
  filter_upwards [calibrated hD,calibrated hK] with X h₁ h₂
  intro q _ M d hf hd
  obtain ⟨hq,hx,hm,hl,he,hR,ha,ht,hs,hp,hE,_⟩ := h₁ q M d hf hd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hE',_⟩ := h₂ q M d hf hd
  have hb := margin hx hR ha ht hs hp hE
  have hb' := margin hx hR ha ht hs hp hE'
  refine ⟨hx,fun n hn => ⟨(hb n hn).1,
    (hr q M X _ _ _ hq hx hm hl he n hn).trans (hb n hn).2⟩,?_⟩
  intro n hn χ
  have hu := (sites hq hx hm (by omega) (weight (radius X) (Real.log X)) hn).1
  have := (mem_Ioc.mp hn).1
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  exact coeff_bound hu (mul_pos (hb n hn).1 hlog) (hb' n hn).2 χ (hk q χ _ _)

abbrev Links (q : ℕ) := Finset (Char q × Char q)

def link (Z : Char q → ℂ) (b : ℕ → ℝ) (n : ℕ) (p : Char q × Char q) : ℝ :=
  coeff Z b n p.1 * coeff Z b (n + 2) p.2

def removed (Z : Char q → ℂ) (b : ℕ → ℝ) (n : ℕ) (B : Links q) :=
  ∑ p ∈ B, link Z b n p

open scoped Classical in
def cross (Z : Char q → ℂ) (b : ℕ → ℝ) (n : ℕ) (B : Links q) :=
  ∑ p ∈ Bᶜ, link Z b n p

theorem split_pairs (Z : Char q → ℂ) (b : ℕ → ℝ) (n : ℕ) (B : Links q) :
    removed Z b n B + cross Z b n B = rowSum Z b n * rowSum Z b (n + 2) := by
  classical
  unfold removed cross rowSum
  rw [sum_add_sum_compl B, Fintype.sum_prod_type, sum_mul_sum]
  rfl

def cost (R : ℝ) (B : Links q) := (B.card : ℝ) * ceilingCoeff q R ^ 2

theorem endpoints {X n : ℕ} (hn : n ∈ Ioc X (2 * X)) :
    n ∈ support X ∧ n + 2 ∈ support X := by
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
  exact ⟨mem_Ioc.mpr ⟨hl,by omega⟩,mem_Ioc.mpr ⟨by omega,by omega⟩⟩

variable {Z : Char q → ℂ} {b : ℕ → ℝ} {X n : ℕ} {R : ℝ}

theorem sparse_bound (hc : BlockControl X R Z b) (hn : n ∈ Ioc X (2 * X)) (B : Links q) :
    |removed Z b n B| ≤ cost R B := by
  obtain ⟨h₁,h₂⟩ := endpoints hn
  have h0 : 0 ≤ ceilingCoeff q R := by unfold ceilingCoeff; positivity
  unfold removed cost
  calc
    _ ≤ ∑ p ∈ B, |link Z b n p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ B, ceilingCoeff q R ^ 2 := by
      refine sum_le_sum fun p _ => ?_
      rw [link,abs_mul,sq]
      exact mul_le_mul (hc.2.2 n h₁ _) (hc.2.2 _ h₂ _) (abs_nonneg _) h0
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem budget [NeZero q] (B : Links q)
    (hb : 8 * (B.card : ℝ) * Real.cosh R ^ 4 ≤ (q.totient : ℝ) ^ 2) :
    cost R B ≤ 1 / 512 := by
  have ht : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  unfold cost ceilingCoeff
  field_simp
  linarith only [hb]

open scoped Classical in
/-- A same-character pairing or an inverse-character pairing. -/
def graph (f : Char q → Char q) : Links q := univ.image (fun χ => (χ,f χ))

theorem graph_size [NeZero q] (f : Char q → Char q) :
    (graph f).card ≤ q.totient := by
  classical
  have ha := orth (isUnit_one : IsUnit (1 : ZMod q)) 1
  simp only [map_one, if_true, sum_const, nsmul_eq_mul, mul_one] at ha
  have hh : (univ : Finset (Char q)).card = q.totient := by exact_mod_cast ha
  exact card_image_le.trans hh.le


theorem prime_lower (hc : BlockControl X R Z b) (hn : n ∈ support X) (hp : n.Prime) :
    15/16 ≤ rowSum Z b n := by
  obtain ⟨hb,he⟩ := hc.2.1 n hn
  have hl := Real.log_pos (by exact_mod_cast hp.one_lt : (1 : ℝ) < n)
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at he
  rw [sum_coeff, le_div_iff₀ (mul_pos hb hl)]
  linarith only [(abs_le.mp he).1]

theorem row_lower (hc : BlockControl X R Z b) (hn : n ∈ support X) :
    -(1 / 16) ≤ rowSum Z b n := by
  obtain ⟨hb,he⟩ := hc.2.1 n hn
  have := (mem_Ioc.mp hn).1
  have hx := hc.1
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have h0 : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  rw [sum_coeff, le_div_iff₀ (mul_pos hb hl)]
  linarith only [(abs_le.mp he).1,mul_nonneg hb.le h0]

theorem product_floor {x y : ℝ}
    (hx : -(1 / 16) ≤ x) (hy : -(1 / 16) ≤ y) (hx' : |x| ≤ 17 / 16) (hy' : |y| ≤ 17 / 16) :
    -(17/256) ≤ x*y := by
  rcases le_total 0 x with h | h
  · linarith only [mul_le_mul_of_nonneg_left hy h,(abs_le.mp hx').2]
  · linarith only [mul_le_mul_of_nonpos_left (abs_le.mp hy').2 h, hx]

theorem signed_floor (hc : BlockControl X R Z b) (hn : n ∈ Ioc X (2 * X)) (B : Links q) :
    -(17/256) - cost R B ≤ cross Z b n B := by
  obtain ⟨h₁,h₂⟩ := endpoints hn
  have hm (m : ℕ) (hh : m ∈ support X) : |rowSum Z b m| ≤ 17 / 16 :=
    (abs_row _ _ _).trans_le (bounds hc.1 hc.2.1 hh).2.1
  have hp := product_floor (row_lower hc h₁) (row_lower hc h₂) (hm _ h₁) (hm _ h₂)
  linarith only [hp, split_pairs Z b n B, (abs_le.mp (sparse_bound hc hn B)).2]

theorem nontwin_product (hc : BlockControl X R Z b) (hn : n ∈ Ioc X (2 * X))
    (h : ¬(n.Prime ∧ (n + 2).Prime)) :
    |rowSum Z b n * rowSum Z b (n + 2)| ≤ 153/256 := by
  obtain ⟨h₁,h₂⟩ := endpoints hn
  obtain ⟨hp,hu,_,hv⟩ := bounds hc.1 hc.2.1 h₁
  obtain ⟨hp',hu',_,hv'⟩ := bounds hc.1 hc.2.1 h₂
  rw [abs_mul,abs_row,abs_row]
  by_cases ha : n.Prime
  · have := hv' (fun h' => h ⟨ha,h'⟩)
    exact (mul_le_mul hu this hp' (by norm_num)).trans (by norm_num)
  · exact (mul_le_mul (hv ha) hu' hp' (by norm_num)).trans (by norm_num)

/-- At a true twin start the signed sum is positive, with no absolute
value on the lower bound. Away from twins both signs are controlled. -/
theorem signed_gap (hc : BlockControl X R Z b) (hn : n ∈ Ioc X (2 * X))
    (B : Links q) (hb : cost R B ≤ 1 / 512) :
    (n.Prime ∧ (n + 2).Prime → 449/512 ≤ cross Z b n B) ∧
    (¬(n.Prime ∧ (n + 2).Prime) → |cross Z b n B| ≤ 307/512) := by
  obtain ⟨h₁,h₂⟩ := endpoints hn
  have he := split_pairs Z b n B
  obtain ⟨hl,hr⟩ := abs_le.mp ((sparse_bound hc hn B).trans hb)
  constructor
  · rintro ⟨hp,hq⟩
    have hv := prime_lower hc h₁ hp
    have hw := prime_lower hc h₂ hq
    have hprod := mul_le_mul hv hw (by norm_num : (0 : ℝ) ≤ 15/16) (by linarith only [hv])
    linarith only [he,hr,hprod]
  · intro hp
    obtain ⟨ha,hd⟩ := abs_le.mp (nontwin_product hc hn hp)
    exact abs_le.mpr ⟨by linarith only [he,hr,ha],by linarith only [he,hl,hd]⟩

theorem signed_iff (hc : BlockControl X R Z b) (hn : n ∈ Ioc X (2 * X))
    (B : Links q) (hb : cost R B ≤ 1 / 512) :
    3 / 4 < cross Z b n B ↔ n.Prime ∧ (n + 2).Prime := by
  obtain ⟨hy,hn'⟩ := signed_gap hc hn B hb
  constructor
  · intro ht
    by_contra h
    linarith only [ht,(abs_le.mp (hn' h)).2]
  · intro hp
    linarith only [hy hp]

/-- Discard the selected pairings in each of the d factors. Reuse
between different factors remains allowed. This keeps the signs inside
each sum. At even degree the exterior absolute value is immaterial. -/
def reduced (X d : ℕ) (Z : Char q → ℂ) (b : ℕ → ℝ) (B : ℕ → Links q) : ℝ :=
  ∑ n ∈ Ioc X (2 * X), (4/3 * |cross Z b n (B n)|) ^ d

theorem power_diff {u v a r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : u ≤ a)
    (hr : 0 ≤ r) (he : |u - v| ≤ r * a) (d : ℕ) :
    |u ^ d - v ^ d| ≤ ((1+r) ^ d - 1) * a ^ d := by
  have ha0 := hu.trans ha
  have hv' : v ≤ (1+r)*a := by linarith only [ha,(abs_le.mp he).1]
  induction d with
  | zero => simp
  | succ d ih =>
    have h0 : 0 ≤ (1+r) ^ d - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    calc
      _ = |(u ^ d-v ^ d)*v + u ^ d*(u-v)| := by congr 1; ring
      _ ≤ |(u ^ d-v ^ d)*v| + |u ^ d*(u-v)| := abs_add_le _ _
      _ = |u ^ d-v ^ d| * v + u ^ d * |u-v| := by
        rw [abs_mul,abs_of_nonneg hv,abs_mul,abs_of_nonneg (pow_nonneg hu _)]
      _ ≤ ((1+r) ^ d - 1) * a ^ d * ((1+r)*a) + a ^ d * (r*a) := by
        exact add_le_add (mul_le_mul ih hv' hv (by positivity))
          (mul_le_mul (pow_le_pow_left₀ hu ha d) he (abs_nonneg _) (by positivity))
      _ = _ := by ring

theorem local_error (hc : BlockControl X R Z b) (hn : n ∈ Ioc X (2 * X))
    (B : Links q) {η : ℝ} (hb : cost R B ≤ η) (d : ℕ) :
    |(4/3 * amp Z b n * amp Z b (n + 2)) ^ d - (4/3 * |cross Z b n B|) ^ d| ≤
      ((1 + 2*η) ^ d - 1) * ((4/3 * amp Z b n * amp Z b (n + 2)) ^ d + (2/3) ^ d) := by
  let x := rowSum Z b n * rowSum Z b (n + 2)
  let y := cross Z b n B
  let u := (4/3 : ℝ) * |x|
  let v := (4/3 : ℝ) * |y|
  let a := max u (2/3)
  have hxy : |x-y| ≤ η := by
    have he : x-y = removed Z b n B := by
      unfold x y
      linarith only [split_pairs Z b n B]
    rw [he]
    exact (sparse_bound hc hn B).trans hb
  have hη : 0 ≤ η := (abs_nonneg _).trans hxy
  have h0 : 0 ≤ u := by unfold u; positivity
  have he : |u-v| ≤ 2*η*a := by
    unfold u v
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4/3)]
    calc
      _ ≤ (4/3 : ℝ) * η := by
        exact mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le _ _).trans hxy) (by norm_num)
      _ ≤ _ := by
        have h : 2/3 ≤ a := le_max_right _ _
        linarith only [mul_le_mul_of_nonneg_left h hη]
  have hp : a ^ d ≤ u ^ d + (2/3) ^ d := by
    rcases le_total u (2/3) with h|h
    · unfold a
      rw [max_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
    · unfold a
      rw [max_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
  have hs : 4/3 * amp Z b n * amp Z b (n + 2) = u := by
    unfold u x
    rw [abs_mul,abs_row,abs_row,mul_assoc]
  rw [hs]
  exact (power_diff h0 (show 0 ≤ v by unfold v; positivity) (le_max_left _ _)
    (by positivity) he d).trans (mul_le_mul_of_nonneg_left hp
      (sub_nonneg.mpr (one_le_pow₀ (by linarith))))

theorem moment_error (hc : BlockControl X R Z b) (B : ℕ → Links q)
    {η : ℝ} (hb : ∀ n ∈ Ioc X (2 * X), cost R (B n) ≤ η) (d : ℕ) :
    |pairMoment X d Z b - reduced X d Z b B| ≤
      ((1 + 2*η) ^ d - 1) * (pairMoment X d Z b + X * (2/3 : ℝ) ^ d) := by
  unfold pairMoment reduced
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun n hn => local_error hc hn (B n) (hb n hn) d).trans_eq ?_
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Ioc,
    show 2 * X-X = X by omega]

def cutoff (X : ℕ) : ℕ := Nat.floor (Real.exp (7 * Real.log X / 4))

def allowance (X : ℕ) : ℝ := 1 / (32 * Real.exp (Real.log X / 4))

/-- The paper-4417 choice of modulus supplies room for two arbitrary
matchings, including equality and conjugacy. -/
theorem level_room {q X : ℕ} (hX : 8 ≤ Real.log X) (hq : q.Prime)
    (hm : 2 * cutoff X < q) :
    Real.exp (Real.log X / 4) * Real.cosh (radius X)^4 ≤ (q.totient : ℝ) := by
  let L := Real.log X
  have hl : 8 ≤ L := hX
  have hr : 0 ≤ radius X := by change 0 ≤ 3 * L / 8 - 2; linarith
  have hc : Real.cosh (radius X) ≤ Real.exp (radius X) := by
    rw [Real.cosh_eq]
    have he : Real.exp (-radius X) ≤ Real.exp (radius X) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hf : 1 ≤ cutoff X := by
    exact (Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr (by linarith))
  have ht : 2 * cutoff X ≤ q.totient := by rw [Nat.totient_prime hq]; omega
  calc
    _ ≤ Real.exp (L/4) * Real.exp (radius X)^4 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.cosh_pos _).le hc _) (by positivity)
    _ ≤ Real.exp (7 * L / 4) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      change L/4 + (4:ℕ) * (3 * L / 8 - 2) ≤ 7 * L / 4
      push_cast
      linarith
    _ ≤ (cutoff X : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    _ ≤ (q.totient : ℝ) := by exact_mod_cast (show cutoff X + 1 ≤ q.totient by omega)

theorem allowance_small (hX : 64 ≤ Real.log X) : allowance X ≤ 1 / 512 := by
  unfold allowance
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hX, Real.add_one_le_exp (Real.log X/4)]

theorem graph_cost [NeZero q] (B : Links q) (hB : B.card ≤ 2 * q.totient)
    (hX : 8 ≤ Real.log X) (hq : q.Prime) (hm : 2 * cutoff X < q) :
    cost (radius X) B ≤ allowance X := by
  have ht : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hsize : (B.card : ℝ) ≤ 2 * (q.totient : ℝ) := by exact_mod_cast hB
  have hh := level_room hX hq hm
  have hv := mul_le_mul hsize hh (by positivity) (by positivity)
  unfold cost ceilingCoeff allowance
  generalize Real.cosh (radius X) = t at hv ⊢
  generalize he : Real.exp (Real.log X / 4) = e at hv ⊢
  have h0 : 0 < e := he ▸ Real.exp_pos _
  field_simp
  linarith only [hv]

theorem reduced_gap (hc : BlockControl X R Z b) (B : ℕ → Links q)
    (hb : ∀ n ∈ Ioc X (2 * X), cost R (B n) ≤ 1 / 512) (d : ℕ) :
    ((∃ p ∈ Ioc X (2 * X), p.Prime ∧ (p + 2).Prime) →
      (449/384 : ℝ) ^ d ≤ reduced X d Z b B) ∧
    (¬(∃ p ∈ Ioc X (2 * X), p.Prime ∧ (p + 2).Prime) →
      reduced X d Z b B ≤ X * (4 / 5 : ℝ) ^ d) := by
  unfold reduced
  constructor
  · rintro ⟨p,hp,ht⟩
    have he := (signed_gap hc hp (B p) (hb p hp)).1 ht
    refine le_trans ?_ (Finset.single_le_sum (f:=fun m => (4/3 * |cross Z b m (B m)|) ^ d)
      (fun _ _ => by positivity) hp)
    apply pow_le_pow_left₀ (by norm_num)
    linarith only [he,le_abs_self (cross Z b p (B p))]
  · intro h
    calc
      _ ≤ ∑ _p ∈ Ioc X (2 * X), (4 / 5 : ℝ) ^ d := by
        refine sum_le_sum fun p hp => ?_
        have he := (signed_gap hc hp (B p) (hb p hp)).2 (fun hh => h ⟨p,hp,hh⟩)
        exact pow_le_pow_left₀ (by positivity) (by linarith only [he]) _
      _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2 * X-X = X by omega]

theorem transfer (hc : BlockControl X R Z b) (B : ℕ → Links q)
    (hb : ∀ n ∈ Ioc X (2 * X), cost R (B n) ≤ 1 / 512) {d : ℕ}
    (hd : (X : ℝ) * (4 / 5 : ℝ) ^ d < 1) :
    (1 ≤ pairMoment X d Z b ↔ 1 ≤ reduced X d Z b B) ∧
    (1 ≤ reduced X d Z b B ↔ ∃ n ∈ Ioc X (2 * X), 3 / 4 < cross Z b n (B n)) ∧
    ((∃ n ∈ Ioc X (2 * X), 3 / 4 < cross Z b n (B n)) ↔
      ∃ n ∈ Ioc X (2 * X), n.Prime ∧ (n + 2).Prime) := by
  have hv : (∃ n ∈ Ioc X (2 * X), 3 / 4 < cross Z b n (B n)) ↔
      ∃ n ∈ Ioc X (2 * X), n.Prime ∧ (n + 2).Prime := by
    constructor
    · rintro ⟨n,hn,h⟩
      exact ⟨n,hn,(signed_iff hc hn (B n) (hb n hn)).mp h⟩
    · rintro ⟨n,hn,h⟩
      exact ⟨n,hn,(signed_iff hc hn (B n) (hb n hn)).mpr h⟩
  obtain ⟨h₁,h₂⟩ := reduced_gap hc B hb d
  have he : 1 ≤ reduced X d Z b B ↔
      ∃ n ∈ Ioc X (2 * X), n.Prime ∧ (n + 2).Prime := by
    constructor
    · intro h
      by_contra h'
      exact (not_lt_of_ge h) ((h₂ h').trans_lt hd)
    · exact fun h => (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 449/384)).trans (h₁ h)
  refine ⟨?_,he.trans hv.symm,hv⟩
  have hg := moment_gap hc.1 hc.2.1 d
  rw [recover hc.1 hc.2.1 0 (by decide) 2 le_rfl, prime_entry_iff] at hg
  rw [he]
  constructor
  · intro h
    by_contra h'
    exact (not_lt_of_ge h) ((hg.2 h').trans_lt hd)
  · exact fun h => (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 75/64)).trans (hg.1 h)

def readings (q X : ℕ) [NeZero q] : Char q → ℂ := low (radius X) (Real.log X)

def weights (X : ℕ) := weight (radius X) (Real.log X)

/-- At the original conductor the same degree works after arbitrary
deletions of at most twice the number of characters at each site. -/
theorem robust_moment (grh : GRH) :
    ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (d : ℕ) (B : ℕ → Links q),
      bandFormula q (cutoff X) X → (X : ℝ) * (4 / 5 : ℝ) ^ d < 1 →
      (∀ n ∈ Ioc X (2 * X), (B n).card ≤ 2 * q.totient) →
      (|moment q X d (radius X) - reduced X d (readings q X) (weights X) B| ≤
        ((1 + 2 * allowance X) ^ d - 1) * (moment q X d (radius X) + X * (2/3 : ℝ) ^ d)) ∧
      (1 ≤ moment q X d (radius X) ↔ 1 ≤ reduced X d (readings q X) (weights X) B) ∧
      (1 ≤ reduced X d (readings q X) (weights X) B ↔
        ∃ n ∈ Ioc X (2 * X), 3 / 4 < cross (readings q X) (weights X) n (B n)) ∧
      ((∃ n ∈ Ioc X (2 * X), 3 / 4 < cross (readings q X) (weights X) n (B n)) ↔
        ∃ n ∈ Ioc X (2 * X), n.Prime ∧ (n + 2).Prime) := by
  have ht : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [control grh,ht.eventually (eventually_ge_atTop 64)] with X hc hx
  intro q _ d B hf hd hb
  have hh := hc q (cutoff X) d hf hd
  have he (n : ℕ) (hn : n ∈ Ioc X (2 * X)) : cost (radius X) (B n) ≤ allowance X :=
    graph_cost _ (hb n hn) (le_trans (by norm_num) hx) hf.1 hf.2.2.1
  exact ⟨moment_error hh B he d,transfer hh B
    (fun n hn => (he n hn).trans (allowance_small hx)) hd⟩


/-! ## Excluding every repeated character in the full expansion -/

section Distinct
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Ordered sum with no index used twice. -/
def distinctSum (s : Finset ι) : List (ι → ℝ) → ℝ
  | [] => 1
  | f :: w => ∑ i ∈ s, f i * distinctSum (s.erase i) w

def unrestricted (w : List (ι → ℝ)) : ℝ :=
  (w.map fun f => ∑ i, f i).prod

omit [Fintype ι] in
/-- Exact expansion according to the unique slot occupied by i. -/
theorem erase_expansion (s : Finset ι) {i : ι} (hi : i ∈ s) (w : List (ι → ℝ)) :
    distinctSum s w - distinctSum (s.erase i) w =
      ∑ j : Fin w.length, w[j] i * distinctSum (s.erase i) (w.eraseIdx j.val) := by
  induction w generalizing s with
  | nil => simp [distinctSum]
  | cons f w ih =>
    rw [distinctSum,distinctSum,← add_sum_erase _ _ hi, add_sub_assoc, ← sum_sub_distrib]
    change _ = ∑ j : Fin (w.length + 1),
      ((f::w)[j.val]'(by simpa using j.isLt)) i * distinctSum (s.erase i) ((f::w).eraseIdx j.val)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.eraseIdx_zero, List.tail_cons,
      Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ]
    apply congrArg (f i * distinctSum (s.erase i) w + ·)
    simp only [distinctSum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    have hai := (mem_erase.mp ha).1
    have hi' : i ∈ s.erase a := mem_erase.mpr ⟨Ne.symm hai,hi⟩
    rw [← mul_sub, Finset.erase_right_comm, ih _ hi', mul_sum]
    refine sum_congr rfl fun j _ => ?_
    exact mul_left_comm (f a) (w[j] i)
      (distinctSum ((s.erase a).erase i) (w.eraseIdx j.val))

def loss (ι : Type) [Fintype ι] (m : ℕ) (t : ℝ) : ℝ :=
  2 * m * (t + Fintype.card ι * t^2)

/-- Every row has small individual coefficients. Its signed total is
controlled, even if its absolute sum is large. -/
def Normalized (t : ℝ) (w : List (ι → ℝ)) : Prop :=
  ∀ f ∈ w, |∑ i, f i| ≤ 1 ∧ ∀ i, |f i| ≤ t

omit [DecidableEq ι] in
theorem product_le_one {w : List (ι → ℝ)} {t : ℝ} (hw : Normalized t w) :
    |unrestricted w| ≤ 1 := by
  induction w with
  | nil => simp [unrestricted]
  | cons f w ih =>
    have hv := (hw f (by simp)).1
    have he := ih (fun g h => hw g (List.mem_cons_of_mem _ h))
    change |(∑ i, f i) * unrestricted w| ≤ 1
    rw [abs_mul]
    exact (mul_le_mul hv he (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

omit [DecidableEq ι] in
theorem off_sum {m : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {s : Finset ι} (hs : Fintype.card ι ≤ s.card + m) {f : ι → ℝ}
    (hf : ∀ i, |f i| ≤ t) : |(∑ i ∈ s, f i) - ∑ i, f i| ≤ (m:ℝ) * t := by
  classical
  rw [← sum_add_sum_compl s f, show (∑ i ∈ s, f i) - ((∑ i ∈ s, f i) +
    ∑ i ∈ sᶜ, f i) = -(∑ i ∈ sᶜ, f i) by ring, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun i _ => hf i).trans ?_
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ ht
  exact_mod_cast (show sᶜ.card ≤ m by rw [card_compl]; omega)

theorem distinct_error {m : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hm : loss ι m t * m ≤ 1)
    (w : List (ι → ℝ)) (hw : Normalized t w) (s : Finset ι)
    (hs : Fintype.card ι + w.length ≤ s.card + m) :
    |distinctSum s w - unrestricted w| ≤ loss ι m t * w.length ∧
    |distinctSum s w| ≤ 2 := by
  have h0 : 0 ≤ loss ι m t := by unfold loss; positivity
  suffices aux : ∀ k : ℕ, ∀ l : List (ι → ℝ), l.length = k → Normalized t l →
      ∀ a : Finset ι, Fintype.card ι + l.length ≤ a.card + m →
      |distinctSum a l - unrestricted l| ≤ loss ι m t * l.length ∧
      |distinctSum a l| ≤ 2 by exact aux w.length w rfl hw s hs
  clear hs hw w s
  intro k
  induction k using Nat.strong_induction_on with
  | h k hrec =>
    rintro w rfl hw s hs
    have ih (l : List (ι → ℝ)) (hl : l.length < w.length) := hrec l.length hl l rfl
    have hwlen : w.length ≤ m := by have := card_le_univ s; omega
    suffices he : |distinctSum s w - unrestricted w| ≤ loss ι m t * w.length by
      refine ⟨he,?_⟩
      have hu := he.trans ((mul_le_mul_of_nonneg_left
        (by exact_mod_cast hwlen : (w.length:ℝ) ≤ m) h0).trans hm)
      have hprod := product_le_one hw
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hu).1,(abs_le.mp hprod).1],
        by linarith [(abs_le.mp hu).2,(abs_le.mp hprod).2]⟩
    cases w with
    | nil => simp [distinctSum,unrestricted]
    | cons f w =>
      rw [List.length_cons] at hs hwlen ⊢
      obtain ⟨hf,hft⟩ := hw f (by simp)
      have hw' : Normalized t w := fun g h => hw g (List.mem_cons_of_mem _ h)
      obtain ⟨hi,hi'⟩ := ih w (by simp) hw' s (by omega)
      have hdel (i : ι) (hi : i ∈ s) :
          |distinctSum (s.erase i) w - distinctSum s w| ≤ (m:ℝ) * (t*2) := by
        rw [abs_sub_comm, erase_expansion s hi w]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ _j : Fin w.length, t*2 := by
            refine sum_le_sum fun j _ => ?_
            have hnorm : Normalized t (w.eraseIdx j.val) :=
              fun g hg => hw' g (List.mem_of_mem_eraseIdx hg)
            have hlength := List.length_eraseIdx_le w j.val
            have hsize := card_erase_of_mem hi
            have hlt : (w.eraseIdx j.val).length < (f::w).length := by
              simp only [List.length_cons]
              omega
            have hsub := (ih _ hlt hnorm (s.erase i) (by omega)).2
            rw [abs_mul]
            exact mul_le_mul ((hw' _ (List.getElem_mem j.isLt)).2 i) hsub (abs_nonneg _) ht
          _ ≤ _ := by
            rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast (show w.length ≤ m by omega)) (by positivity)
      let diff (i : ι) := f i * (distinctSum (s.erase i) w - distinctSum s w)
      have hdiff : |∑ i ∈ s, diff i| ≤ Fintype.card ι * (t * (m * (t*2))) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ _i ∈ s, t * (m * (t*2)) := by
            refine sum_le_sum fun i hi => ?_
            unfold diff
            rw [abs_mul]
            exact mul_le_mul (hft i) (hdel i hi) (abs_nonneg _) ht
          _ ≤ _ := by
            rw [sum_const,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ s) (by positivity)
      have hoff := off_sum ht (s:=s) (m:=m) (by omega) hft
      have he : distinctSum s (f::w) - unrestricted (f::w) =
          (∑ i ∈ s, diff i) + ((∑ i ∈ s, f i) - ∑ i, f i) * distinctSum s w +
          (∑ i, f i) * (distinctSum s w - unrestricted w) := by
        change (∑ i ∈ s, f i * distinctSum (s.erase i) w) - (∑ i, f i) * unrestricted w = _
        simp only [diff,mul_sub,sum_sub_distrib,← sum_mul]
        ring
      rw [he]
      have ho : |((∑ i ∈ s, f i) - ∑ i, f i) * distinctSum s w| ≤
          ((m:ℝ) * t) * 2 := by
        rw [abs_mul]
        exact mul_le_mul hoff hi' (abs_nonneg _) (by positivity)
      have hn : |(∑ i, f i) * (distinctSum s w - unrestricted w)| ≤
          1 * (loss ι m t * w.length) := by
        rw [abs_mul]
        exact mul_le_mul hf hi (abs_nonneg _) zero_le_one
      refine (abs_add_le _ _).trans ((add_le_add
        ((abs_add_le _ _).trans (add_le_add hdiff ho)) hn).trans ?_)
      unfold loss
      push_cast
      exact le_of_eq (by ring)
end Distinct

def scale (Z : Char q → ℂ) (b : ℕ → ℝ) (n : ℕ) := max (1/2) (amp Z b n)

def slot (Z : Char q → ℂ) (b : ℕ → ℝ) (n : ℕ) (χ : Char q) :=
  coeff Z b n χ / scale Z b n

def slots (Z : Char q → ℂ) (b : ℕ → ℝ) (n d : ℕ) :=
  List.replicate d (slot Z b n) ++ List.replicate d (slot Z b (n + 2))

def multiplier (Z : Char q → ℂ) (b : ℕ → ℝ) (n : ℕ) :=
  4/3 * scale Z b n * scale Z b (n + 2)

theorem scale_pos (Z : Char q → ℂ) (b : ℕ → ℝ) (n : ℕ) : 0 < scale Z b n :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (le_max_left _ _)

theorem normal_slot (hc : BlockControl X R Z b) (hn : n ∈ support X) :
    |∑ χ, slot Z b n χ| ≤ 1 ∧ ∀ χ, |slot Z b n χ| ≤ 2 * ceilingCoeff q R := by
  have hp := scale_pos Z b n
  have hl : 1/2 ≤ scale Z b n := le_max_left _ _
  have ht : 0 ≤ ceilingCoeff q R := by unfold ceilingCoeff; positivity
  constructor
  · simp only [slot, ← sum_div, abs_div, abs_of_pos hp]
    rw [div_le_iff₀ hp,one_mul]
    exact (abs_row Z b n).trans_le (le_max_right _ _)
  · intro χ
    rw [slot,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact (hc.2.2 n hn χ).trans
      (by linarith only [mul_le_mul_of_nonneg_left hl ht])

theorem normal_slots (hc : BlockControl X R Z b) (hn : n ∈ Ioc X (2 * X)) (d : ℕ) :
    Normalized (2 * ceilingCoeff q R) (slots Z b n d) := by
  intro f hf
  obtain ⟨h₁,h₂⟩ := endpoints hn
  rcases List.mem_append.mp hf with h|h
  · rw [(List.mem_replicate.mp h).2]
    exact normal_slot hc h₁
  · rw [(List.mem_replicate.mp h).2]
    exact normal_slot hc h₂

theorem unrestricted_eq (Z : Char q → ℂ) (b : ℕ → ℝ) (n d : ℕ) (hd : Even d) :
    multiplier Z b n ^ d * unrestricted (slots Z b n d) =
      (4/3 * amp Z b n * amp Z b (n + 2)) ^ d := by
  have h₁ := (scale_pos Z b n).ne'
  have h₂ := (scale_pos Z b (n + 2)).ne'
  have hsum (m : ℕ) : ∑ χ, slot Z b m χ = rowSum Z b m / scale Z b m := by
    simp only [slot,rowSum,sum_div]
  simp only [unrestricted,slots,List.map_append,List.map_replicate,List.prod_append,
    List.prod_replicate,hsum,← mul_pow]
  have he : multiplier Z b n * (rowSum Z b n / scale Z b n *
      (rowSum Z b (n + 2) / scale Z b (n + 2))) = 4/3 * rowSum Z b n * rowSum Z b (n + 2) := by
    unfold multiplier
    field_simp
  rw [he,← abs_row,← abs_row Z b (n + 2)]
  simp only [mul_pow, hd.pow_abs]

theorem multiplier_error (hc : BlockControl X R Z b) (hn : n ∈ Ioc X (2 * X)) (d : ℕ) :
    multiplier Z b n ^ d ≤ (4/3 * amp Z b n * amp Z b (n + 2)) ^ d + (4 / 5 : ℝ) ^ d := by
  obtain ⟨h₁,h₂⟩ := endpoints hn
  obtain ⟨hp,hu,_⟩ := bounds hc.1 hc.2.1 h₁
  obtain ⟨hp',hu',_⟩ := bounds hc.1 hc.2.1 h₂
  by_cases h : 1/2 ≤ amp Z b n ∧ 1/2 ≤ amp Z b (n + 2)
  · unfold multiplier scale
    rw [max_eq_right h.1,max_eq_right h.2]
    exact le_add_of_nonneg_right (by positivity)
  · apply le_add_of_nonneg_of_le (by positivity)
    have hv : scale Z b n ≤ 17 / 16 := max_le (by norm_num) hu
    have hv' : scale Z b (n + 2) ≤ 17 / 16 := max_le (by norm_num) hu'
    have ht := scale_pos Z b n
    have ht' := scale_pos Z b (n + 2)
    unfold multiplier
    apply pow_le_pow_left₀ (by positivity)
    by_cases hw : 1/2 ≤ amp Z b n
    · rw [show scale Z b (n + 2) = 1/2 from max_eq_left
        (le_of_not_ge (fun h' => h ⟨hw,h'⟩))]
      linarith only [hv]
    · rw [show scale Z b n = 1/2 from max_eq_left (le_of_not_ge hw)]
      linarith only [hv']

def penalty (q : ℕ) (R : ℝ) (d : ℕ) :=
  loss (Char q) (2 * d) (2 * ceilingCoeff q R) * (2 * d : ℕ)

open scoped Classical in
/-- This expression is signed. Each ordered tuple uses 2d distinct
characters. The two row normalizations cancel the multiplier. -/
def distinctMoment (X d : ℕ) (Z : Char q → ℂ) (b : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Ioc X (2 * X), multiplier Z b n ^ d * distinctSum univ (slots Z b n d)

theorem collision_error (hc : BlockControl X R Z b) {d : ℕ} (hd : Even d)
    (hδ : penalty q R d ≤ 1) :
    |distinctMoment X d Z b - pairMoment X d Z b| ≤
      penalty q R d * (pairMoment X d Z b + X * (4 / 5 : ℝ) ^ d) := by
  classical
  have h0 : 0 ≤ 2 * ceilingCoeff q R := by unfold ceilingCoeff; positivity
  have hp : 0 ≤ penalty q R d := by unfold penalty loss; positivity
  unfold distinctMoment pairMoment
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hs (n : ℕ) (hn : n ∈ Ioc X (2 * X)) :
      |multiplier Z b n ^ d * distinctSum univ (slots Z b n d) -
        (4/3 * amp Z b n * amp Z b (n + 2)) ^ d| ≤
        penalty q R d * ((4/3 * amp Z b n * amp Z b (n + 2)) ^ d + (4 / 5 : ℝ) ^ d) := by
    have hl : (slots Z b n d).length = 2 * d := by simp [slots,two_mul]
    have h := (distinct_error (ι:=Char q) (m:=2 * d) h0 hδ _ (normal_slots hc hn d)
      univ (by rw [card_univ,hl])).1
    rw [hl] at h
    have hm : 0 ≤ multiplier Z b n := by
      have := scale_pos Z b n
      have h' := scale_pos Z b (n + 2)
      unfold multiplier
      positivity
    rw [← unrestricted_eq Z b n d hd, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hm _)]
    rw [unrestricted_eq Z b n d hd, mul_comm (multiplier Z b n ^ d)]
    exact mul_le_mul h (multiplier_error hc hn d) (pow_nonneg hm _) hp
  refine (sum_le_sum hs).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2 * X-X = X by omega]

theorem collision_gap (hc : BlockControl X R Z b) {d : ℕ} (hd : Even d) (hd' : 6 ≤ d)
    (he : (X : ℝ) * (4 / 5 : ℝ) ^ d ≤ 1 / 4) (hδ : penalty q R d ≤ 1 / 4) :
    (1 ≤ distinctMoment X d Z b ↔ 1 ≤ pairMoment X d Z b) ∧
    (1 ≤ distinctMoment X d Z b ↔ ∃ p ∈ Ioc X (2 * X), p.Prime ∧ (p + 2).Prime) := by
  have ht := collision_error hc hd (hδ.trans (by norm_num))
  have h0 : 0 ≤ pairMoment X d Z b := by
    unfold pairMoment amp
    exact sum_nonneg fun _ _ => by positivity
  have hb := ht.trans (mul_le_mul_of_nonneg_right hδ (by positivity))
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  have hg := moment_gap hc.1 hc.2.1 d
  rw [recover hc.1 hc.2.1 0 (by decide) 2 le_rfl, prime_entry_iff] at hg
  by_cases h : ∃ p ∈ Ioc X (2 * X), p.Prime ∧ (p + 2).Prime
  · have hp : 2 ≤ pairMoment X d Z b :=
      le_trans (by norm_num : (2 : ℝ) ≤ (75/64 : ℝ)^6)
        ((pow_le_pow_right₀ (by norm_num) hd').trans (hg.1 h))
    have hs : 1 ≤ distinctMoment X d Z b := by linarith only [hl,hp,he]
    exact ⟨iff_of_true hs (by linarith only [hp]),iff_of_true hs h⟩
  · have hp := hg.2 h
    have hs : ¬1 ≤ distinctMoment X d Z b := by linarith only [hu,hp,he]
    exact ⟨iff_of_false hs (by linarith only [hp,he]),iff_of_false hs h⟩

theorem penalty_estimate [NeZero q] (hX : 8 ≤ Real.log X) (hq : q.Prime)
    (hm : 2 * cutoff X < q) (d : ℕ) :
    penalty q (radius X) d ≤ 5 * (d : ℝ) ^ 2 / (2 * Real.exp (Real.log X / 4)) := by
  have ht : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hcard : Fintype.card (Char q) = q.totient := by
    have ha := orth (isUnit_one : IsUnit (1 : ZMod q)) 1
    simp only [map_one,if_true,sum_const,card_univ,nsmul_eq_mul,mul_one] at ha
    exact_mod_cast ha
  have h4 := level_room hX hq hm
  have h2 : Real.exp (Real.log X / 4) * Real.cosh (radius X)^2 ≤ (q.totient : ℝ) := by
    have hh : 1 ≤ Real.cosh (radius X) := Real.one_le_cosh _
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hh (by decide : 2 ≤ 4)) (by positivity)) h4
  unfold penalty loss ceilingCoeff
  rw [hcard]
  have hy := Real.exp_pos (Real.log X / 4)
  generalize Real.cosh (radius X) = c at h4 h2 ⊢
  generalize Real.exp (Real.log X / 4) = y at h4 h2 hy ⊢
  push_cast
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h4 (sq_nonneg (d : ℝ)),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg (d : ℝ)),h4,h2]

def degree (X : ℕ) := 2 * Nat.ceil (3 * Real.log X)

theorem degree_bounds (hx : 0 < X) (hX : 64 ≤ Real.log X) :
    Even (degree X) ∧ 6 ≤ degree X ∧ (degree X : ℝ) ≤ 8 * Real.log X ∧
    (X : ℝ) * (4 / 5 : ℝ)^(degree X) ≤ 1 / 4 := by
  have h0 : 0 ≤ Real.log X := by linarith
  have hl : 6 * Real.log X ≤ (degree X : ℝ) := by
    unfold degree
    push_cast
    linarith [Nat.le_ceil (3 * Real.log X)]
  refine ⟨even_two_mul _,?_,?_,?_⟩
  · exact_mod_cast (show (6 : ℝ) ≤ degree X by linarith)
  · unfold degree
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 3 * Real.log X by positivity)]
  · have hx' : 0 < (X : ℝ) := by exact_mod_cast hx
    have hh : (4 / 5 : ℝ) ≤ Real.exp (-(1/5)) := by
      linarith only [Real.add_one_le_exp (-(1/5))]
    calc
      _ ≤ (X : ℝ) * Real.exp (-(1/5))^(degree X) := by gcongr
      _ = Real.exp (Real.log X + (degree X : ℝ) * (-(1/5))) := by
        rw [Real.exp_add,Real.exp_log hx',Real.exp_nat_mul]
      _ ≤ Real.exp (-(Real.log X/5)) := by rw [Real.exp_le_exp]; linarith
      _ ≤ _ := by
        rw [Real.exp_neg,inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num)
          (by linarith only [Real.add_one_le_exp (Real.log X/5),hX])

theorem small_penalty [NeZero q] (hx : 0 < X) (hX : 1200000 ≤ Real.log X)
    (hq : q.Prime) (hm : 2 * cutoff X < q) :
    penalty q (radius X) (degree X) ≤ 1 / 4 := by
  let L := Real.log X
  have h : 1200000 ≤ L := hX
  have hp : 0 < L := by linarith
  have hb := (degree_bounds hx (by linarith)).2.2.1
  have he : (L/12)^3 ≤ Real.exp (L/4) := by
    rw [show L/4 = (3:ℕ) * (L/12) by push_cast; ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (L/12)]) _
  refine (penalty_estimate (by linarith) hq hm _).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hs : (degree X : ℝ) ^ 2 ≤ (8*L)^2 := pow_le_pow_left₀ (by positivity) hb 2
  change _ ≤ 1 * (2 * Real.exp (L/4))
  linarith only [hs,he,mul_le_mul_of_nonneg_right h (sq_nonneg L),sq_nonneg L]

/-- The fully distinct signed sum uses no tuple with even one repeated
character, including within the first or second group of d factors. -/
theorem distinct_iff (grh : GRH) :
    ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q], bandFormula q (cutoff X) X →
      (1 ≤ distinctMoment X (degree X) (readings q X) (weights X) ↔
        1 ≤ moment q X (degree X) (radius X)) ∧
      (1 ≤ distinctMoment X (degree X) (readings q X) (weights X) ↔
        ∃ p ∈ Ioc X (2 * X), p.Prime ∧ (p + 2).Prime) := by
  have ht : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [control grh,ht.eventually (eventually_ge_atTop 1200000),
    eventually_gt_atTop 0] with X hc hx h0
  intro q _ hf
  have hx' : 1200000 ≤ Real.log X := hx
  obtain ⟨hd,hd',_,he⟩ := degree_bounds h0 (by linarith)
  exact collision_gap (hc q _ _ hf (he.trans_lt (by norm_num))) hd hd' he
    (small_penalty h0 hx' hf.1 hf.2.2.1)

/-- One signed sum with every repeated character removed. -/
def signed (q X : ℕ) [NeZero q] :=
  distinctMoment X (degree X) (readings q X) (weights X)

/-- The lower bound must still be proved on an unbounded sequence. -/
theorem cofinal_distinct (grh : GRH)
    (hf : ∀ᶠ X : ℕ in atTop, ∃ (q : ℕ) (h : NeZero q), @bandFormula q h (cutoff X) X) :
    (∀ N : ℕ, ∃ X ≥ N, ∃ (q : ℕ) (h : NeZero q),
      @bandFormula q h (cutoff X) X ∧ 1 ≤ @signed q X h) ↔
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (hf.and (distinct_iff grh))
  constructor
  · intro ht N
    obtain ⟨X,hX,q,hq,hc,hm⟩ := ht (B+N)
    obtain ⟨p,hp,hp'⟩ := ((hB X (by omega)).2 q hc).2.mp hm
    exact ⟨p,by have := (mem_Ioc.mp hp).1; omega,hp'⟩
  · intro ht N
    obtain ⟨p,hp,h₁,h₂⟩ := ht (B+N+3)
    obtain ⟨⟨q,hq,hc⟩,hs⟩ := hB (p-1) (by omega)
    exact ⟨p-1,by omega,q,hq,hc,(hs q hc).2.mpr
      ⟨p,mem_Ioc.mpr ⟨by omega,by omega⟩,h₁,h₂⟩⟩

#print axioms robust_moment
#print axioms distinct_error
#print axioms collision_error
#print axioms small_penalty
#print axioms distinct_iff
#print axioms cofinal_distinct

run_cmd do
  for decl in [``inside,
      ``low_bound,
      ``sum_coeff,
      ``abs_row,
      ``coeff_bound,
      ``control,
      ``split_pairs,
      ``endpoints,
      ``sparse_bound,
      ``budget,
      ``graph_size,
      ``prime_lower,
      ``row_lower,
      ``product_floor,
      ``signed_floor,
      ``nontwin_product,
      ``signed_gap,
      ``signed_iff,
      ``power_diff,
      ``local_error,
      ``moment_error,
      ``level_room,
      ``allowance_small,
      ``graph_cost,
      ``reduced_gap,
      ``transfer,
      ``robust_moment,
      ``erase_expansion,
      ``product_le_one,
      ``off_sum,
      ``distinct_error,
      ``scale_pos,
      ``normal_slot,
      ``normal_slots,
      ``unrestricted_eq,
      ``multiplier_error,
      ``collision_error,
      ``collision_gap,
      ``penalty_estimate,
      ``degree_bounds,
      ``small_penalty,
      ``distinct_iff,
      ``cofinal_distinct] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.DirichletCrossTerms
end
