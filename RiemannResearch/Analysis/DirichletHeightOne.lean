import RiemannResearch.Analysis.DirichletBlockGram
import RiemannResearch.NumberTheory.GRHProgressions.ZeroSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Lean.Util.CollectAxioms

/-!
# Height-one Dirichlet readings and the shifted prime Gram matrix

Source: Mixed TP-06 paper-4417. The bucket argument is adapted from
Goldbach.uniform_smoothed_dirichlet_residues in GRHProgressions.ZeroSum.
The zeros and their multiplicities below belong to the regularized Dirichlet
L-function. The explicit formula for this particular window is a separate input.
-/

noncomputable section
open Finset Filter
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.DirichletHeightOne
open RiemannResearch.NumberTheory.GRHProgressions.Goldbach
open DirichletBlockGram ParetoCharacterTrace TwinJointGram

def taper (R t : ℝ) : ℝ :=
  ((if |t| ≤ 1 then Real.cosh (R * Real.sqrt (1 - t^2))
    else Real.cos (R * Real.sqrt (t^2 - 1))) / Real.cosh R)^2 *
    (if t = 0 then 1 else Real.sin t / t)^4

def kernel (R L t : ℝ) : ℂ :=
  taper R t * Complex.exp (↑(L * t) * Complex.I)

def band (t : ℝ) := Nat.floor |t|

theorem kernel_bound (R L t : ℝ) (ht : 1 < |t|) :
    ‖kernel R L t‖ ≤ (4 / Real.cosh R ^ 2) / ((band t : ℝ) + 1)^2 := by
  have hn : t ≠ 0 := by intro e; norm_num [e] at ht
  have hp : 0 < |t| := by linarith
  have hc := Real.cosh_pos R
  have hb : (band t : ℝ) + 1 ≤ 2 * |t| := by
    unfold band
    linarith [Nat.floor_le (abs_nonneg t)]
  have hs : |Real.sin t / t| ≤ 1 / |t| := by
    rw [abs_div]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hp.le
  have hj : |Real.cos (R * Real.sqrt (t^2 - 1)) / Real.cosh R| ≤ 1 / Real.cosh R := by
    rw [abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hc.le
  rw [kernel, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, taper, if_neg (not_le_of_gt ht), if_neg hn, abs_mul, abs_pow, abs_pow]
  calc
    _ ≤ (1 / Real.cosh R)^2 * (1 / |t|)^4 := by gcongr
    _ ≤ (1 / Real.cosh R)^2 * (1 / |t|)^2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact pow_le_pow_of_le_one (by positivity) (by rw [div_le_iff₀ hp]; linarith) (by decide)
    _ = (4 / Real.cosh R ^ 2) / (2 * |t|)^2 := by field_simp; ring
    _ ≤ _ := by gcongr

variable {q : ℕ} [NeZero q]

def atom (R L : ℝ) (χ : Char q) (z : ℂ) : ℂ :=
  (analyticOrderNatAt (regularizedL χ) z : ℂ) * kernel R L z.im

def low (R L : ℝ) (χ : Char q) : ℂ :=
  ∑ᶠ z : ℂ, (criticalZeroSlice (regularizedL χ) 0).indicator (atom R L χ) z

def high (R L : ℝ) (χ : Char q) (z : ℂ) : ℂ :=
  if 0 < z.re ∧ regularizedL χ z = 0 ∧ 1 < |z.im| then atom R L χ z else 0

def error (D : ℝ) (q : ℕ) (R : ℝ) : ℝ :=
  D * Real.log (4 * (q : ℝ)) / Real.cosh R ^ 2

/-- A common tail estimate for windows dominated in unit ordinate intervals. -/
theorem finite_envelope (hGRH : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : Char q) (N : ℕ) (A : ℝ)
      (g : ℝ → ℂ) (S : Finset ℂ), 1 ≤ N → 0 ≤ A →
      (∀ ρ ∈ S, 0 < ρ.re ∧ regularizedL χ ρ = 0) →
      (∀ ρ ∈ S, N ≤ band ρ.im) →
      (∀ ρ ∈ S, ‖g ρ.im‖ ≤ A / ((band ρ.im : ℝ) + 1)^2) →
      (∑ ρ ∈ S, ‖(analyticOrderNatAt (regularizedL χ) ρ : ℂ) * g ρ.im‖) ≤
        A * (D * Real.log (2 * q * ((N : ℝ) + 1)) / ((N : ℝ) + 1)) := by
  classical
  obtain ⟨K, hK, hCount⟩ := uniform_dirichlet_zero_slice hGRH
  refine ⟨24*K, by positivity, ?_⟩
  intro q _ χ N A g S hN ha hS hHigh hbound
  let F := regularizedL χ
  let m (z : ℂ) : ℝ := analyticOrderNatAt F z
  have hm (z : ℂ) : 0 ≤ m z := by dsimp [m]; positivity
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hLine : ∀ ρ ∈ S, ρ.re = 1 / 2 := fun ρ hρ =>
    regularizedL_zero_line χ hGRH (hS ρ hρ).1 (hS ρ hρ).2
  have hCount' (t : ℝ) :
      (∑ ρ ∈ S.filter (fun ρ => ρ ∈ criticalZeroSlice F t), m ρ) ≤
        K * Real.log (2 * (q : ℝ) * (2 + |t|)) := by
    obtain ⟨hfin, hbound⟩ := hCount q χ t
    let zeros := hfin.toFinset
    have hSub : S.filter (fun ρ => ρ ∈ criticalZeroSlice F t) ⊆ zeros := by
      intro ρ hρ
      exact hfin.mem_toFinset.mpr (Finset.mem_filter.mp hρ).2
    have hSupp : Function.support ((criticalZeroSlice F t).indicator m) ⊆ (zeros : Set ℂ) := by
      intro ρ hρ
      apply hfin.mem_toFinset.mpr
      by_contra hn
      exact hρ (Set.indicator_of_notMem hn _)
    have hEq : (∑ᶠ ρ : ℂ, (criticalZeroSlice F t).indicator m ρ) = ∑ ρ ∈ zeros, m ρ := by
      rw [finsum_eq_sum_of_support_subset _ hSupp]
      exact Finset.sum_congr rfl fun ρ hρ => Set.indicator_of_mem (hfin.mem_toFinset.mp hρ) _
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun ρ _ _ => hm ρ)).trans
      (hEq.symm.le.trans hbound)
  have hBucket (k : ℕ) : (∑ ρ ∈ S.filter (fun ρ => Nat.floor |ρ.im| = k), m ρ) ≤
      (4 * K) * Real.log (2 * (q : ℝ) * ((k : ℝ) + 2)) := by
    let t : ℝ := (k : ℝ) + 1 / 2
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hincl (ρ : ℂ) (hρ : ρ ∈ S) (hk : Nat.floor |ρ.im| = k) :
        ρ ∈ criticalZeroSlice F t ∨ ρ ∈ criticalZeroSlice F (-t) := by
      have hlo := Nat.floor_le (abs_nonneg ρ.im)
      have hhi := Nat.lt_floor_add_one |ρ.im|
      rw [hk] at hlo hhi
      have hre := hLine ρ hρ
      have hpos := (hS ρ hρ).1
      have hlt : ρ.re < 1 := by linarith
      have hz := (hS ρ hρ).2
      by_cases hsign : 0 ≤ ρ.im
      · left
        rw [abs_of_nonneg hsign] at hlo hhi
        exact ⟨hpos, hlt, abs_le.mpr ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, hz⟩
      · right
        rw [abs_of_neg (lt_of_not_ge hsign)] at hlo hhi
        exact ⟨hpos, hlt, abs_le.mpr ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, hz⟩
    have hsplit : (∑ ρ ∈ S.filter (fun ρ => Nat.floor |ρ.im| = k), m ρ) ≤
        (∑ ρ ∈ S.filter (fun ρ => ρ ∈ criticalZeroSlice F t), m ρ) +
        (∑ ρ ∈ S.filter (fun ρ => ρ ∈ criticalZeroSlice F (-t)), m ρ) := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      have hnneg (p : Prop) [Decidable p] : 0 ≤ (if p then m ρ else 0) := by
        split
        · exact hm ρ
        · exact le_rfl
      by_cases hk : Nat.floor |ρ.im| = k
      · rcases hincl ρ hρ hk with hp | hn
        · simp only [hk, ite_true, hp]
          exact le_add_of_nonneg_right (hnneg _)
        · simp only [hk, ite_true, hn]
          exact le_add_of_nonneg_left (hnneg _)
      · simp only [hk, ite_false]
        exact add_nonneg (hnneg _) (hnneg _)
    let U : ℝ := 2 * (q : ℝ) * ((k : ℝ) + 2)
    have hU : 2 ≤ U := by
      have k0 : (0 : ℝ) ≤ k := by positivity
      calc
        _ ≤ 2 * (1 : ℝ) * ((k : ℝ) + 2) := by linarith
        _ ≤ _ := by dsimp [U]; gcongr
    have hArg : 2 * (q : ℝ) * (2 + |t|) ≤ U ^ 2 := by
      rw [abs_of_nonneg ht]
      have h0 : 2 + t ≤ 2 * ((k : ℝ) + 2) := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
      calc
        _ ≤ 2 * (q : ℝ) * (2 * ((k : ℝ) + 2)) := by gcongr
        _ = 2 * U := by dsimp [U]; ring
        _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ U by linarith) (show 0 ≤ U - 2 by linarith)]
    have hlog := Real.log_le_log (show 0 < 2 * (q : ℝ) * (2 + |t|) by positivity) hArg
    rw [Real.log_pow] at hlog
    norm_num at hlog
    have hs := hsplit.trans (add_le_add (hCount' t) (hCount' (-t)))
    rw [abs_neg] at hs
    change _ ≤ (4 * K) * Real.log U
    have htBound := mul_le_mul_of_nonneg_left hlog hK.le
    exact hs.trans ((add_le_add htBound htBound).trans_eq (by ring))
  let h (ρ : ℂ) := band ρ.im
  let M := max N (S.sup h)
  let w (k : ℕ) := ∑ ρ ∈ S.filter (fun ρ => h ρ = k), m ρ
  have hMaps : ∀ ρ ∈ S, h ρ ∈ Finset.Icc N M := by
    intro ρ hρ
    exact mem_Icc.mpr ⟨hHigh ρ hρ,
      (Finset.le_sup (f := h) hρ).trans (le_max_right _ _)⟩
  have ht := weighted_log_tail_Icc_le hq (show 0 ≤ 4*K by positivity)
    N M hN (le_max_left _ _) w (fun k _ => hBucket k)
  calc
    _ ≤ ∑ ρ ∈ S, m ρ * (A / ((h ρ : ℝ) + 1)^2) := by
      refine Finset.sum_le_sum fun ρ hρ => ?_
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hbound ρ hρ) (hm ρ)
    _ = ∑ k ∈ Finset.Icc N M, ∑ ρ ∈ S.filter (fun ρ => h ρ = k),
        m ρ * (A / ((h ρ : ℝ) + 1)^2) :=
      (Finset.sum_fiberwise_of_maps_to hMaps (fun ρ => m ρ * (A / ((h ρ : ℝ) + 1)^2))).symm
    _ = A * ∑ k ∈ Finset.Icc N M, w k / ((k : ℝ) + 1)^2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold w
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ρ hρ => by rw [(mem_filter.mp hρ).2]; ring
    _ ≤ A * _ := mul_le_mul_of_nonneg_left ht ha
    _ = _ := by ring

/-- Uniform in the conductor, window and modulation, including multiplicities. -/
theorem finite_tail (hGRH : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : Char q) (R L : ℝ)
      (S : Finset ℂ), (∀ ρ ∈ S, 0 < ρ.re ∧ regularizedL χ ρ = 0) →
      (∀ ρ ∈ S, 1 < |ρ.im|) →
      (∑ ρ ∈ S, ‖atom R L χ ρ‖) ≤ error D q R := by
  obtain ⟨D,hD,h⟩ := finite_envelope hGRH
  refine ⟨2*D, by positivity, ?_⟩
  intro q _ χ R L S hS hHigh
  refine (h q χ 1 (4 / Real.cosh R ^ 2) (kernel R L) S le_rfl (by positivity) hS
    (fun ρ hρ => (Nat.one_le_floor_iff _).mpr (hHigh ρ hρ).le)
    (fun ρ hρ => kernel_bound R L _ (hHigh ρ hρ))).trans_eq ?_
  unfold error
  rw [show 2 * (q : ℝ) * ((1 : ℕ) + 1 : ℝ) = 4 * q by push_cast; ring]
  push_cast
  ring

theorem uniform_tail (grh : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : Char q) (R L : ℝ),
      Summable (high R L χ) ∧ ‖∑' z : ℂ, high R L χ z‖ ≤ error D q R := by
  classical
  obtain ⟨D,hD,h⟩ := finite_tail grh
  refine ⟨D,hD,?_⟩
  intro q _ χ R L
  have hb (S : Finset ℂ) : (∑ z ∈ S, ‖high R L χ z‖) ≤ error D q R := by
    let P (z : ℂ) := 0 < z.re ∧ regularizedL χ z = 0 ∧ 1 < |z.im|
    have he := h q χ R L (S.filter P) (fun z hz =>
      ⟨(mem_filter.mp hz).2.1,(mem_filter.mp hz).2.2.1⟩) (fun z hz => (mem_filter.mp hz).2.2.2)
    simpa only [high, sum_filter, P, apply_ite norm, norm_zero] using he
  have hs : Summable (fun z : ℂ => ‖high R L χ z‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hb
  exact ⟨hs.of_norm, (norm_tsum_le_tsum_norm hs).trans (le_of_tendsto hs.hasSum
    (Eventually.of_forall hb))⟩

/-- The absolute weights in a normalized odd row sum to one. -/
theorem row_mass {x : ZMod q} (hu : IsUnit x) (hne : (1 : ZMod q) ≠ -1) :
    ∑ χ : Char q, ‖χ⁻¹ (-x) - χ⁻¹ x‖ = (q.totient : ℝ) := by
  have ha := orth (isUnit_one : IsUnit (1 : ZMod q)) 1
  have hb := orth (isUnit_one : IsUnit (1 : ZMod q)) (-1)
  simp only [map_one, one_mul, if_true, if_neg hne] at ha hb
  have hc : ∑ χ : Char q, ((1 : ℂ) - χ (-1)) = (q.totient : ℂ) := by
    rw [sum_sub_distrib, ha, hb, sub_zero]
  have hh := congrArg Complex.re hc
  rw [Complex.re_sum, Complex.natCast_re] at hh
  refine Eq.trans (sum_congr rfl ?_) hh
  intro χ _
  have hv : ‖χ⁻¹ x‖ = 1 := by obtain ⟨u,rfl⟩ := hu; simp
  rw [← neg_one_mul x, map_mul, inv_conj χ (-1)]
  rcases sign_square χ with h | h
  · simp [h]
  · rw [h, map_neg, map_one, neg_one_mul, show -χ⁻¹ x - χ⁻¹ x = (-2:ℂ) * χ⁻¹ x by ring,
      norm_mul, hv]
    norm_num

theorem odd_stability {x : ZMod q} (hu : IsUnit x) (hne : (1 : ZMod q) ≠ -1)
    (Z W : Char q → ℂ) {E : ℝ} (h : ∀ χ : Char q, ‖Z χ - W χ‖ ≤ E) :
    |(oddRead x Z).re - (oddRead x W).re| ≤ E := by
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold oddRead
  rw [← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q) :
    (0 : ℝ) < q.totient)).mpr
  refine (norm_sum_le _ _).trans ?_
  rw [mul_comm E, ← row_mass hu hne, sum_mul]
  refine sum_le_sum fun χ _ => ?_
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (h χ) (norm_nonneg _)

omit [NeZero q] in
theorem no_alias {m n : ℕ} (h : 0 < m + n) (h' : m + n < q) :
    -(m : ZMod q) ≠ n := by
  intro he
  have hz : ((m+n : ℕ) : ZMod q) = 0 := by rw [Nat.cast_add, ← he, add_neg_cancel]
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt h', ZMod.val_zero] at hv
  omega

def indices (q M : ℕ) : Finset (ZMod q) := (Icc 2 M).image (fun m : ℕ => (m : ZMod q))

def mass (b : ℕ → ℝ) (x : ZMod q) : ℂ := ↑(b x.val * Λ x.val)

omit [NeZero q] in
theorem sites {M X : ℕ} (hq : q.Prime) (hx : 3 ≤ X) (hm : 2 * X + 2 ≤ M)
    (hd : M + (2 * X + 2) < q) (b : ℕ → ℝ) {n : ℕ} (hn : n ∈ support X) :
    IsUnit (n : ZMod q) ∧ (n : ZMod q) ∈ indices q M ∧
    -(n : ZMod q) ∉ indices q M ∧ (n : ZMod q) ≠ 1 ∧ -(n : ZMod q) ≠ 1 ∧
    (mass b (n : ZMod q)).re = b n * Λ n := by
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
  have hval := ZMod.val_natCast_of_lt (show n < q by omega)
  refine ⟨?_, mem_image.mpr ⟨n,mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩,?_,?_,?_,?_⟩
  · rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm]
    exact hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  · intro he
    obtain ⟨m,hm',he'⟩ := mem_image.mp he
    obtain ⟨_,hm''⟩ := mem_Icc.mp hm'
    exact no_alias (m:=n) (n:=m) (q:=q) (by omega) (by omega) he'.symm
  · intro he
    have hv := congrArg ZMod.val he
    have ho : ZMod.val (1 : ZMod q) = 1 := by
      simpa using ZMod.val_natCast_of_lt (show 1 < q by omega)
    rw [hval, ho] at hv
    omega
  · simpa using no_alias (m:=n) (n:=1) (q:=q) (by omega) (by omega)
  · simp [mass,hval]

def full (R L : ℝ) (χ : Char q) := low R L χ + ∑' z : ℂ, high R L χ z

def Formula (q M : ℕ) [NeZero q] (R L : ℝ) (b : ℕ → ℝ) : Prop :=
  ∃ c : ℂ, ∀ χ : Char q, χ (-1) = -1 →
    full R L χ = c - ∑ y ∈ indices q M, χ y * mass b y

/-- The analytic formula is the input here. GRH supplies the omitted-zero
bound simultaneously at every site, with no factor of the conductor. -/
theorem readout (grh : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (M X : ℕ) (R L : ℝ) (b : ℕ → ℝ),
      q.Prime → 3 ≤ X → 2 * X + 2 ≤ M → 2 * M < q → Formula q M R L b →
      ∀ n ∈ support X, |(oddRead (n : ZMod q) (low R L)).re - b n * Λ n| ≤ error D q R := by
  obtain ⟨D,hD,ht⟩ := uniform_tail grh
  refine ⟨D,hD,?_⟩
  rintro q _ M X R L b hq hx hm hd ⟨c,hc⟩ n hn
  obtain ⟨hu,hi,ha,h₁,h₂,hf⟩ := sites hq hx hm (by omega) b hn
  have hne : (1 : ZMod q) ≠ -1 := by
    simpa using (no_alias (m:=1) (n:=1) (q:=q) (by omega) (by omega)).symm
  have he := odd_stability hu hne (low R L) (full R L)
    (E := error D q R) (fun χ => by simpa [full] using (ht q χ R L).2)
  rwa [odd_inversion _ _ hu hi ha h₁ h₂ _ c hc, hf] at he

/-- A nonnegative raw Mellin reading. No prime or perfect power mask. -/
def amp (Z : Char q → ℂ) (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  |(oddRead (n : ZMod q) Z).re / (b n * Real.log n)|

def pairMoment (X d : ℕ) (Z : Char q → ℂ) (b : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Ioc X (2*X), (4/3 * amp Z b n * amp Z b (n+2)) ^ d

def Accurate (X : ℕ) (Z : Char q → ℂ) (b : ℕ → ℝ) : Prop :=
  ∀ n ∈ support X, 0 < b n ∧
    |(oddRead (n : ZMod q) Z).re - b n * Λ n| ≤ b n * Real.log n / 16

omit [NeZero q] in
theorem bounds {X n : ℕ} {Z : Char q → ℂ} {b : ℕ → ℝ} (hx : 3 ≤ X)
    (ha : Accurate X Z b) (hn : n ∈ support X) :
    0 ≤ amp Z b n ∧ amp Z b n ≤ 17/16 ∧
    (n.Prime → 15/16 ≤ amp Z b n) ∧ (¬n.Prime → amp Z b n ≤ 9/16) := by
  obtain ⟨hp,he⟩ := ha n hn
  have := (mem_Ioc.mp hn).1
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hm := mul_pos hp hl
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  unfold amp
  have hc (hc : ¬ n.Prime) : (oddRead (n : ZMod q) Z).re / (b n * Real.log n) ≤ 9/16 := by
    apply (div_le_iff₀ hm).mpr
    linarith only [h₂,mul_le_mul_of_nonneg_left (composite_bound (by omega) hc) hp.le]
  have hlb : -(1/16 : ℝ) ≤ (oddRead (n : ZMod q) Z).re / (b n * Real.log n) := by
    apply (le_div_iff₀ hm).mpr
    have hv : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    linarith only [h₁,mul_nonneg hp.le hv]
  refine ⟨abs_nonneg _, abs_le.mpr ⟨le_trans (by norm_num) hlb,?_⟩, ?_,
    fun h => abs_le.mpr ⟨le_trans (by norm_num) hlb,hc h⟩⟩
  · by_cases h : n.Prime
    · rw [ArithmeticFunction.vonMangoldt_apply_prime h] at h₂
      exact (div_le_iff₀ hm).mpr (by linarith only [h₂])
    · exact (hc h).trans (by norm_num)
  · intro h
    rw [ArithmeticFunction.vonMangoldt_apply_prime h] at h₁
    exact le_trans ((le_div_iff₀ hm).mpr (by linarith only [h₁])) (le_abs_self _)

omit [NeZero q] in
theorem recover {X : ℕ} {Z : Char q → ℂ} {b : ℕ → ℝ} (hx : 3 ≤ X)
    (ha : Accurate X Z b) :
    ∀ r ≤ 2, ∀ s ≤ 2, oddGram X Z b r s = entry X (mask r) (mask s) := by
  have hb (n : ℕ) (hn : n ∈ support X) : gramBit Z b n = mask 0 n := by
    obtain ⟨hp,he⟩ := ha n hn
    have := (mem_Ioc.mp hn).1
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    exact gramBit_correct Z b (by omega) hp (he.trans_lt (by linarith only [mul_pos hp hl]))
  intro r hr s hs
  unfold oddGram entry
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  change gramBit Z b (n+r) * gramBit Z b (n+s) = mask r n * mask s n
  rw [hb (n+r) (mem_Ioc.mpr ⟨by omega,by omega⟩),
    hb (n+s) (mem_Ioc.mpr ⟨by omega,by omega⟩)]
  simp [mask]

omit [NeZero q] in
/-- A gap between the two cases for the same mixed moment of raw readings. -/
theorem moment_gap {X : ℕ} {Z : Char q → ℂ} {b : ℕ → ℝ} (hx : 3 ≤ X)
    (ha : Accurate X Z b) (d : ℕ) :
    (0 < oddGram X Z b 0 2 → (75/64 : ℝ)^d ≤ pairMoment X d Z b) ∧
    (¬0 < oddGram X Z b 0 2 → pairMoment X d Z b ≤ X * (4/5 : ℝ)^d) := by
  rw [recover hx ha 0 (by decide) 2 le_rfl, prime_entry_iff]
  have hh (n : ℕ) (hn : n ∈ Ioc X (2*X)) : n ∈ support X ∧ n+2 ∈ support X := by
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
    exact ⟨mem_Ioc.mpr ⟨hl,by omega⟩,mem_Ioc.mpr ⟨by omega,by omega⟩⟩
  have hnng (n : ℕ) : 0 ≤ amp Z b n := abs_nonneg _
  unfold pairMoment
  constructor
  · rintro ⟨n,hn,hp,hq⟩
    refine le_trans ?_ (Finset.single_le_sum (f:= fun m => (4/3 * amp Z b m * amp Z b (m+2))^d)
      (fun m _ => pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hnng m)) (hnng _)) _) hn)
    apply pow_le_pow_left₀ (by norm_num)
    have h₁ := (bounds hx ha (hh n hn).1).2.2.1 hp
    have h₂ := (bounds hx ha (hh n hn).2).2.2.1 hq
    calc
      _ = (4/3 : ℝ) * (15/16) * (15/16) := by norm_num
      _ ≤ _ := by gcongr
  · intro h
    calc
      _ ≤ ∑ _n ∈ Ioc X (2*X), (4/5 : ℝ)^d := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨h₁,h₂,_,h₃⟩ := bounds hx ha (hh n hn).1
        obtain ⟨h₄,h₅,_,h₆⟩ := bounds hx ha (hh n hn).2
        apply pow_le_pow_left₀ (by positivity)
        by_cases hp : n.Prime
        · have hq := h₆ (fun hq => h ⟨n,hn,hp,hq⟩)
          calc
            _ ≤ (4/3 : ℝ) * (17/16) * (9/16) := by gcongr
            _ ≤ _ := by norm_num
        · have hp' := h₃ hp
          calc
            _ ≤ (4/3 : ℝ) * (9/16) * (17/16) := by gcongr
            _ ≤ _ := by norm_num
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, show 2*X-X = X by omega]

/-! The real cosine transform on the positive half-line. We factor out
the common cosh squared before comparing the central interval and tail. -/

open MeasureTheory

def center (R u t : ℝ) : ℝ :=
  Real.cosh (R * Real.sqrt (1-t^2)) ^ 2 * (Real.sin t / t)^4 * Real.cos (u*t)

def outer (R u t : ℝ) : ℝ :=
  Real.cos (R * Real.sqrt (t^2-1)) ^ 2 * (Real.sin t / t)^4 * Real.cos (u*t)

def integralScore (R u : ℝ) : ℝ :=
  (∫ t in Set.Ioc (0 : ℝ) 1, center R u t) + ∫ t in Set.Ioi (1 : ℝ), outer R u t

def weight (R L : ℝ) (n : ℕ) : ℝ :=
  integralScore R (Real.log n - L) / (Real.pi * Real.cosh R ^ 2 * Real.sqrt n)

theorem cos_lower {u t : ℝ} (hu : |u| ≤ 6 / 5) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    1/4 ≤ Real.cos (u*t) := by
  have h : |u*t| ≤ 6 / 5 := by
    rw [abs_mul, abs_of_pos ht.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans hu
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  linarith only [hh, Real.one_sub_sq_div_two_le_cos (x:=u*t)]

theorem center_bounds {R u t : ℝ} (hu : |u| ≤ 6 / 5) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ center R u t ∧ ‖center R u t‖ ≤ Real.cosh R ^ 2 := by
  have hp := ht.1
  have ht' := ht.2
  have hc : 0 ≤ Real.cos (u*t) := by linarith only [cos_lower hu ht]
  have hs : |Real.sin t / t| ≤ 1 := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    exact Real.abs_sin_le_abs.trans_eq (abs_of_pos hp)
  have he : Real.cosh (R * Real.sqrt (1-t^2)) ≤ Real.cosh R := by
    rw [Real.cosh_le_cosh, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.sqrt_le_one.mpr (by nlinarith))
  unfold center
  refine ⟨by positivity,?_⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (Real.cosh_pos _)]
  calc
    _ ≤ Real.cosh R ^ 2 * (1 : ℝ)^4 * 1 := by
      have hc' := Real.abs_cos_le_one (u*t)
      have := Real.cosh_pos (R * Real.sqrt (1-t^2))
      gcongr
    _ = _ := by ring

theorem central_lower {R u a : ℝ} (hR : 1 ≤ R) (hu : |u| ≤ 6 / 5) (ha : 0 < a)
    (ha' : a ≤ 1) (hh : R * a ^ 2 ≤ 1) :
    a * (Real.cosh (R - 1) ^ 2 / 64) ≤ ∫ t in Set.Ioc (0 : ℝ) 1, center R u t := by
  have hi : IntegrableOn (center R u) (Set.Ioc (0 : ℝ) 1) := by
    refine (integrableOn_const (C := Real.cosh R ^ 2) (by simp :
      volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤)).mono' ?_ ?_
    · have hmc : Measurable (center R u) := by unfold center; fun_prop
      exact hmc.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using (center_bounds hu ht).2
  have hsub : Set.Ioc 0 a ⊆ Set.Ioc (0 : ℝ) 1 := Set.Ioc_subset_Ioc le_rfl ha'
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] center R u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using (center_bounds hu ht).1
  refine le_trans ?_ (setIntegral_mono_set hi hn (s:=Set.Ioc 0 a)
    (Eventually.of_forall fun _ hv => hsub hv))
  rw [← show (∫ _t in Set.Ioc 0 a, Real.cosh (R - 1) ^ 2 / 64) =
    a * (Real.cosh (R - 1) ^ 2 / 64) by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le ha.le, sub_zero, smul_eq_mul]]
  refine setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set hsub)
    measurableSet_Ioc ?_
  intro t ht
  have hp := ht.1
  have ht' := ht.2
  have ht1 := ht'.trans ha'
  have hr : 0 ≤ R := by linarith
  have hs : 1/2 ≤ Real.sin t / t := by
    rw [le_div_iff₀ hp]
    have h3 : t^3 ≤ t := by
      simpa using pow_le_pow_of_le_one hp.le ht1 (show 1 ≤ 3 by decide)
    linarith [Real.sin_ge_sub_cube hp.le]
  have hrt : R*t^2 ≤ 1 := le_trans (by gcongr) hh
  have hv : 1-t^2 ≤ Real.sqrt (1-t^2) := by
    have h0 : 0 ≤ 1-t^2 := by nlinarith
    rw [Real.le_sqrt h0 h0]
    nlinarith [mul_nonneg h0 (sq_nonneg t)]
  have hcosh : Real.cosh (R - 1) ≤ Real.cosh (R * Real.sqrt (1-t^2)) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (sub_nonneg.mpr hR), abs_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hv hr]
  have hc := cos_lower hu (hsub ht)
  have h0 := Real.cosh_pos (R - 1)
  unfold center
  calc
    _ = Real.cosh (R - 1) ^ 2 * (1/2 : ℝ)^4 * (1/4) := by ring
    _ ≤ _ := by gcongr

theorem outer_bound (R u : ℝ) :
    |∫ t in Set.Ioi (1 : ℝ), outer R u t| ≤ 1 := by
  let g (t : ℝ) := t ^ (-2 : ℝ)
  have hg : IntegrableOn g (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have h (t : ℝ) (ht : 1 < t) : ‖outer R u t‖ ≤ g t := by
    have hp : 0 < t := by linarith
    have hs : |Real.sin t / t| ≤ 1 / t := by
      rw [abs_div, abs_of_pos hp]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hp.le
    have hc := Real.abs_cos_le_one (R * Real.sqrt (t^2-1))
    have hc' := Real.abs_cos_le_one (u*t)
    unfold outer g
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, Real.rpow_neg hp.le, Real.rpow_two]
    calc
      _ ≤ (1 : ℝ)^2 * (1/t)^4 * 1 := by gcongr
      _ ≤ (1/t)^2 := by
        rw [one_pow, one_mul, mul_one]
        exact pow_le_pow_of_le_one (by positivity) (by rw [div_le_iff₀ hp]; linarith) (by decide)
      _ = _ := by rw [div_pow, one_pow, one_div]
  have hm : ∀ᵐ t ∂volume.restrict (Set.Ioi (1 : ℝ)), ‖outer R u t‖ ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using h t ht
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (show Integrable g (volume.restrict (Set.Ioi (1 : ℝ))) from hg) hm).trans ?_
  unfold g
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) zero_lt_one]
  norm_num

theorem weight_lower {R L a : ℝ} {n : ℕ} (hn : 0 < n) (hR : 1 ≤ R)
    (hu : |Real.log n - L| ≤ 6 / 5) (ha : 0 < a) (ha' : a ≤ 1) (hh : R * a ^ 2 ≤ 1) :
    (a * (Real.cosh (R - 1) ^ 2 / 64) - 1) / (Real.pi * Real.cosh R ^ 2 * Real.sqrt n)
      ≤ weight R L n := by
  unfold weight
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold integralScore
  linarith only [central_lower hR hu ha ha' hh,
    (abs_le.mp (outer_bound R (Real.log n - L))).1]

theorem frequency {X n : ℕ} (hx : 3 ≤ X) (hn : n ∈ support X) :
    |Real.log n - Real.log X| ≤ 6 / 5 := by
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
  have hp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hm : (X : ℝ) < n := by exact_mod_cast hl
  have he : Real.log 3 ≤ 6 / 5 := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 3)).mpr
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3/20 + 1)
      (Real.add_one_le_exp (3/20)) 8
    rw [← Real.exp_nat_mul, show (8:ℕ) * (3/20 : ℝ) = 6 / 5 by norm_num] at h
    exact le_trans (by norm_num) h
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp hm.le)),
    ← Real.log_div (hp.trans hm).ne' hp.ne']
  exact (Real.log_le_log (div_pos (hp.trans hm) hp) ((div_le_iff₀ hp).mpr
    (by exact_mod_cast (show n ≤ 3 * X by omega)))).trans he

def floorWeight (X : ℕ) (R a : ℝ) :=
  (a * (Real.cosh (R - 1) ^ 2 / 64) - 1) /
    (Real.pi * Real.cosh R ^ 2 * Real.sqrt ((2 * X + 2 : ℕ) : ℝ))

theorem margin {D R a : ℝ} {X q : ℕ} (hx : 3 ≤ X)
    (hR : 1 ≤ R) (ha : 0 < a) (ha' : a ≤ 1) (hh : R * a ^ 2 ≤ 1)
    (hp : 1 < a * (Real.cosh (R - 1) ^ 2 / 64))
    (he : error D q R ≤ floorWeight X R a * Real.log X / 16) :
    ∀ n ∈ support X, 0 < weight R (Real.log X) n ∧
      error D q R ≤ weight R (Real.log X) n * Real.log n / 16 := by
  intro n hn
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
  have h0 : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have h1 : (X : ℝ) < n := by exact_mod_cast hl
  have hv := sub_pos.mpr hp
  have h2 := h0.trans h1
  have hpos : 0 < floorWeight X R a := by unfold floorWeight; positivity
  have hle : floorWeight X R a ≤ weight R (Real.log X) n := by
    refine le_trans ?_ (weight_lower (by omega : 0 < n) hR (frequency hx hn) ha ha' hh)
    unfold floorWeight
    gcongr
  have hlog := Real.log_le_log h0 h1.le
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  refine ⟨hpos.trans_le hle,he.trans ?_⟩
  exact div_le_div_of_nonneg_right (mul_le_mul hle hlog hlog0 (hpos.trans_le hle).le)
    (by norm_num)

def conditions (D : ℝ) (q : ℕ) [NeZero q] (M X d : ℕ) (R a : ℝ) : Prop :=
  q.Prime ∧ 3 ≤ X ∧ 2 * X + 2 ≤ M ∧ 2 * M < q ∧
  Formula q M R (Real.log X) (weight R (Real.log X)) ∧
  1 ≤ R ∧ 0 < a ∧ a ≤ 1 ∧ R * a ^ 2 ≤ 1 ∧ 1 < a * (Real.cosh (R - 1) ^ 2 / 64) ∧
  error D q R ≤ floorWeight X R a * Real.log X / 16 ∧ (X : ℝ) * (4 / 5 : ℝ)^d < 1

def moment (q : ℕ) [NeZero q] (X d : ℕ) (R : ℝ) :=
  pairMoment X d (low R (Real.log X) : Char q → ℂ) (weight R (Real.log X))

/-- The window formula and scalar inequalities are explicit inputs.
The existence of large blocks in the high-moment case is a separate question. -/
theorem height_one (grh : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (M X d : ℕ) (R a : ℝ),
      conditions D q M X d R a →
      (∀ r ≤ 2, ∀ s ≤ 2,
        oddGram X (low R (Real.log X) : Char q → ℂ) (weight R (Real.log X)) r s =
          entry X (mask r) (mask s)) ∧
      (1 ≤ moment q X d R ↔ ∃ p ∈ Ioc X (2 * X), p.Prime ∧ (p + 2).Prime) := by
  obtain ⟨D,hD,ht⟩ := readout grh
  refine ⟨D,hD,?_⟩
  rintro q _ M X d R a ⟨hq,hx,hm,hd,hf,hR,ha,ha',hh,hp,hE,hk⟩
  have hb := margin hx hR ha ha' hh hp hE
  have hac : Accurate X (low R (Real.log X) : Char q → ℂ) (weight R (Real.log X)) :=
    fun n hn => ⟨(hb n hn).1,(ht q M X R _ _ hq hx hm hd hf n hn).trans (hb n hn).2⟩
  have he := recover hx hac
  refine ⟨he,?_⟩
  rw [← prime_entry_iff, ← he 0 (by decide) 2 le_rfl]
  obtain ⟨hy,hn⟩ := moment_gap hx hac d
  constructor
  · intro h
    by_contra h'
    exact (not_lt_of_ge h) ((hn h').trans_lt hk)
  · exact fun h => (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 75/64)).trans (hy h)


def radius (X : ℕ) : ℝ := 3 * Real.log X / 8 - 2

/-- An elementary, deliberately coarse constant makes the loss from
dividing by the signal smaller than a sixteenth of a log unit. -/
theorem signal_growth {L D : ℝ} (hD : 0 < D) (hl : 8 ≤ L)
    (hb : 16384 * Real.exp 6 * (1 + 96 * D * Real.pi) < L) :
    1 + 96 * D * Real.pi * Real.exp (L/2) <
      (1/L) * (Real.cosh (3*L/8-2-1)^2 / 64) := by
  have h0 : 0 < L := by linarith
  have h1 : 1 ≤ Real.exp (L/2) := Real.one_le_exp_iff.mpr (by linarith)
  have he : (L/8)^2 ≤ Real.exp (L/4) := by
    rw [show L/4 = L/8 + L/8 by ring, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (L/8)]) 2
  have hc : Real.exp (3*L/8-2-1) ≤ 2 * Real.cosh (3*L/8-2-1) := by
    rw [Real.cosh_eq]
    linarith only [Real.exp_pos (-(3*L/8-2-1))]
  have hx : Real.exp (L/2) * (L/8)^2 ≤
      (2 * Real.cosh (3*L/8-2-1))^2 * Real.exp 6 := by
    calc
      _ ≤ Real.exp (L/2) * Real.exp (L/4) := by gcongr
      _ = Real.exp (3*L/8-2-1)^2 * Real.exp 6 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ Real.exp (L/2) * (1 + 96 * D * Real.pi) := by linarith only [h1]
    _ < Real.exp (L/2) * (L / (16384 * Real.exp 6)) := by
      apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
      rw [lt_div_iff₀ (by positivity),mul_comm]
      exact hb
    _ ≤ _ := by
      generalize Real.cosh (3*L/8-2-1) = v at hx ⊢
      field_simp
      linarith only [hx]

/-- Actual prime conductor and the explicit formula at the prescribed radius.
There is no hypothesis about prime indicators, the tail or a crossing. -/
def bandFormula (q : ℕ) [NeZero q] (M X : ℕ) : Prop :=
  q.Prime ∧ 2 * X + 2 ≤ M ∧ 2 * M < q ∧ Real.log (4 * (q : ℝ)) ≤ 3 * Real.log X ∧
    Formula q M (radius X) (Real.log X) (weight (radius X) (Real.log X))

theorem calibrated {D : ℝ} (hD : 0 < D) :
    ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (M d : ℕ), bandFormula q M X →
      (X : ℝ) * (4 / 5 : ℝ)^d < 1 → conditions D q M X d (radius X) (1 / Real.log X) := by
  have ht : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3,ht.eventually (eventually_ge_atTop 8),
    ht.eventually (eventually_gt_atTop (16384 * Real.exp 6 * (1 + 96 * D * Real.pi)))]
      with X hx hl hb
  rintro q _ M d ⟨hq,hm,hd,hlog,hf⟩ hk
  let L := Real.log X
  have hl' : 8 ≤ L := hl
  have h0 : 0 < L := by linarith
  have hg : 1 + 96 * D * Real.pi * Real.exp (L/2) <
      (1/L) * (Real.cosh (radius X - 1)^2 / 64) := signal_growth hD hl' hb
  have hr : 1 ≤ radius X := by change 1 ≤ 3 * L / 8 - 2; linarith
  have ha : radius X * (1/L)^2 ≤ 1 := by
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    change 3 * L / 8 - 2 ≤ 1 * L^2
    nlinarith
  have hpos : 0 < 96 * D * Real.pi * Real.exp (L/2) := by positivity
  refine ⟨hq,hx,hm,hd,hf,hr,one_div_pos.mpr h0,
    (div_le_iff₀ h0).mpr (by linarith only [hl']),ha,by linarith only [hg,hpos],?_,hk⟩
  have hx' : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hs : Real.sqrt ((2 * X + 2 : ℕ) : ℝ) ≤ 2 * Real.exp (L/2) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    have he : Real.exp L = X := Real.exp_log (by linarith)
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves, he]
    push_cast
    linarith
  have hh : 16 * D * Real.log (4 * (q : ℝ)) * Real.pi * Real.sqrt ((2*X+2 : ℕ) : ℝ) ≤
      ((1/L) * (Real.cosh (radius X - 1)^2 / 64) - 1) * L := by
    calc
      _ ≤ 16 * D * (3*L) * Real.pi * (2 * Real.exp (L/2)) := by
        apply mul_le_mul _ hs (by positivity) (by positivity)
        gcongr
      _ = (96 * D * Real.pi * Real.exp (L/2)) * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hg]) h0.le
  have hc := Real.cosh_pos (radius X)
  unfold error floorWeight
  change _ ≤ ((1/L) * (Real.cosh (radius X - 1)^2 / 64) - 1) /
    (Real.pi * Real.cosh (radius X)^2 * Real.sqrt ((2*X+2 : ℕ) : ℝ)) * L / 16
  generalize (1/L) * (Real.cosh (radius X - 1)^2 / 64) - 1 = y at hh ⊢
  field_simp
  linarith only [hh]

/-- The only family input beyond GRH is the explicit formula in the
prescribed band. The cofinal moment inequality itself is left open. -/
theorem cofinal_moment (grh : GRH)
    (hF : ∀ᶠ X : ℕ in atTop, ∃ (q : ℕ) (h : NeZero q) (M : ℕ), @bandFormula q h M X) :
    (∀ N : ℕ, ∃ X ≥ N, ∃ (q : ℕ) (h : NeZero q) (M d : ℕ),
      @bandFormula q h M X ∧ (X : ℝ) * (4 / 5 : ℝ)^d < 1 ∧ 1 ≤ @moment q h X d (radius X)) ↔
    ∀ B : ℕ, ∃ p > B, p.Prime ∧ (p + 2).Prime := by
  obtain ⟨D,hD,h⟩ := height_one grh
  obtain ⟨B,hB⟩ := eventually_atTop.1 (hF.and (calibrated hD))
  constructor
  · intro hf N
    obtain ⟨X,hX,q,hq,M,d,hc,hk,hm⟩ := hf (B+N)
    have he := (hB X (by omega)).2 q M d hc hk
    obtain ⟨p,hp,hp'⟩ := (h q M X d _ _ he).2.mp hm
    exact ⟨p,by have := (mem_Ioc.mp hp).1; omega,hp'⟩
  · intro ht N
    obtain ⟨p,hp,h₁,h₂⟩ := ht (B+N+3)
    obtain ⟨⟨q,hq,M,hc⟩,hs⟩ := hB (p-1) (by omega)
    have hz : Tendsto (fun d : ℕ => ((p-1 : ℕ) : ℝ) * (4 / 5 : ℝ)^d) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4/5)
        (by norm_num)).const_mul ((p-1 : ℕ) : ℝ)
    obtain ⟨d,hd⟩ := (hz.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
    exact ⟨p-1,by omega,q,hq,M,d,hc,hd,(h q M _ d _ _ (hs q M d hc hd)).2.mpr
      ⟨p,mem_Ioc.mpr ⟨by omega,by omega⟩,h₁,h₂⟩⟩

#print axioms uniform_tail
#print axioms moment_gap
#print axioms height_one
#print axioms signal_growth
#print axioms calibrated
#print axioms cofinal_moment

run_cmd do
  for decl in [``kernel_bound,
      ``finite_envelope,
      ``finite_tail,
      ``uniform_tail,
      ``row_mass,
      ``odd_stability,
      ``no_alias,
      ``sites,
      ``readout,
      ``bounds,
      ``recover,
      ``moment_gap,
      ``cos_lower,
      ``center_bounds,
      ``central_lower,
      ``outer_bound,
      ``weight_lower,
      ``frequency,
      ``margin,
      ``height_one,
      ``signal_growth,
      ``calibrated,
      ``cofinal_moment] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.DirichletHeightOne
end
