/- Ford–Zaharescu, arXiv:math/0405459, Theorem 7 motivates continuous interpolation.
Frequency estimates use Ford–Soundararajan–Zaharescu, arXiv:0805.2745, (1.6). -/
import RiemannResearch.Analysis.FordZaharescuVariation
import RiemannResearch.Analysis.FZLandauDecay
import RiemannResearch.RH.HorizontalEnergyCriterion
import Mathlib.Tactic

noncomputable section
open Filter Set
open scoped Topology
namespace FZExact

private theorem hit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (x : E) (b δ : ℝ) (hd : 0 < δ)
    (h : |b - L x| < δ * ‖L‖) :
    ∃ y, dist y x < δ ∧ L y = b := by
  obtain ⟨v, hv⟩ : ∃ v : E, (|b - L x| / δ) * ‖v‖ < ‖L v‖ := by
    by_contra! hn
    have he := L.opNorm_le_bound (div_nonneg (abs_nonneg _) hd.le) hn
    exact (not_le_of_gt h) (by rw [mul_comm]; exact (le_div_iff₀ hd).mp he)
  rw [Real.norm_eq_abs] at hv
  have hp := (mul_nonneg (div_nonneg (abs_nonneg (b - L x)) hd.le)
    (norm_nonneg v)).trans_lt hv
  refine ⟨x + ((b - L x) / L v) • v, ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div,
      div_mul_eq_mul_div, div_lt_iff₀ hp]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd] at hv
    exact hv.trans_eq (mul_comm _ _)
  · rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ (abs_pos.mp hp)]
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : Type*} {L : I → ℕ → E →L[ℝ] ℝ}

structure Stage (L : I → ℕ → E →L[ℝ] ℝ) where
  x : E
  P : E →L[ℝ] E
  room : ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ ‖(L i n).comp P‖

def fixed (s : Stage L) (A : E →L[ℝ] ℝ) (a : ℝ) :=
  A s.x = a ∧ ∀ y, A (s.P y) = 0

theorem step (weak : ∀ i x, Tendsto (fun n => L i n x) atTop (𝓝 0))
    (s : Stage L) (i : I) (k : ℕ) (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∃ t : Stage L, dist t.x s.x ≤ ε ∧
      (∀ A a, fixed s A a → fixed t A a) ∧ ∃ n ≥ k, fixed t (L i n) (b n) := by
  obtain ⟨c,hc,h⟩ := s.room i
  let δ := ε / (‖s.P‖ + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have ht := (hb.sub (weak i s.x)).abs
  rw [sub_zero, abs_zero] at ht
  obtain ⟨n,hn,hl,hu⟩ := ((eventually_ge_atTop k).and
    (h.and (ht.eventually (gt_mem_nhds (mul_pos hd hc))))).exists
  let A := (L i n).comp s.P
  have ha : 0 < ‖A‖ := hc.trans_le hl
  obtain ⟨u,hu1,hu2⟩ := hit A 0 (b n - L i n s.x) δ hd (by
    rw [map_zero, sub_zero]
    exact lt_of_lt_of_le hu (mul_le_mul_of_nonneg_left hl hd.le))
  obtain ⟨v,_,hv⟩ := hit A 0 1 (2 / ‖A‖) (by positivity) (by
    rw [map_zero, sub_zero, abs_one, div_mul_cancel₀ _ ha.ne']; norm_num)
  let Q := s.P - A.smulRight (s.P v)
  have hq (y : E) : Q y = s.P y - A y • s.P v := rfl
  have room : ∀ j, ∃ d : ℝ, 0 < d ∧ ∀ᶠ m in atTop, d ≤ ‖(L j m).comp Q‖ := by
    intro j
    obtain ⟨d,hd',hj⟩ := s.room j
    refine ⟨d/2, half_pos hd', ?_⟩
    have ht' := (weak j (s.P v)).norm.mul_const ‖A‖
    rw [norm_zero,zero_mul] at ht'
    filter_upwards [hj,ht'.eventually (gt_mem_nhds (half_pos hd'))] with m hm hm'
    have eq : (L j m).comp s.P = (L j m).comp Q + L j m (s.P v) • A := by
      ext y
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        smul_apply,hq,map_sub,map_smul,smul_eq_mul]
      ring
    rw [eq] at hm
    have hle := hm.trans (norm_add_le _ _)
    rw [norm_smul] at hle
    change ‖L j m (s.P v)‖ * ‖A‖ < d/2 at hm'
    linarith
  refine ⟨⟨s.x + s.P u,Q,room⟩, ?_, ?_, n,hn, ?_⟩
  · change dist (s.x + s.P u) s.x ≤ ε
    rw [dist_eq_norm, add_sub_cancel_left]
    rw [dist_zero_right] at hu1
    apply (s.P.le_opNorm u).trans
    have hh := (lt_div_iff₀ (by positivity : 0 < ‖s.P‖ + 1)).mp hu1
    nlinarith [norm_nonneg u]
  · rintro B a ⟨hx,hp⟩
    change B (s.x + s.P u) = a ∧ ∀ y, B (Q y) = 0
    simp [hq,map_add,map_sub,map_smul,hp,hx]
  · change L i n (s.x + s.P u) = b n ∧ ∀ y, L i n (Q y) = 0
    change L i n (s.P u) = _ at hu2
    change L i n (s.P v) = _ at hv
    simp [hq,A,map_add,map_sub,map_smul,hu2,hv]


set_option maxHeartbeats 1200000 in
-- The dependent stage recursion and the Cauchy estimate elaborate together.
theorem interpolate [CompleteSpace E]
    (weak : ∀ i x, Tendsto (fun n => L i n x) atTop (𝓝 0))
    (room : ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ ‖L i n‖)
    (b : I → ℕ → ℝ) (hb : ∀ i, Tendsto (b i) atTop (𝓝 0))
    (σ : ℕ → I × ℕ) (hs : Function.Surjective σ) :
    ∃ x : E, ∀ i k, ∃ n ≥ k, L i n x = b i n := by
  choose advance hn using fun (k : ℕ) (s : Stage L) =>
    step weak s (σ k).1 (σ k).2 _ (hb (σ k).1)
      (show 0 < (1/2 : ℝ)^k by positivity)
  let init : Stage L := ⟨0,ContinuousLinearMap.id ℝ E,by simpa using room⟩
  let S : ℕ → Stage L := Nat.rec init advance
  have hc : CauchySeq (fun n => (S n).x) := by
    apply cauchySeq_of_summable_dist
    apply Summable.of_nonneg_of_le (fun n => dist_nonneg) _
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    intro k
    change dist (S k).x (S (k+1)).x ≤ (1/2 : ℝ)^k
    rw [dist_comm]
    exact (hn k (S k)).1
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x,fun i k => ?_⟩
  obtain ⟨j,hj⟩ := hs (i,k)
  have h : ∃ n ≥ k, fixed (S (j+1)) (L i n) (b i n) := by
    have h' := (hn j (S j)).2.2
    rw [hj] at h'
    exact h'
  obtain ⟨n,hn',hfix⟩ := h
  refine ⟨n,hn',?_⟩
  have hp : ∀ m ≥ j+1, fixed (S m) (L i n) (b i n) := by
    intro m hm
    induction m,hm using Nat.le_induction with
    | base => exact hfix
    | succ m _ ih => exact (hn m (S m)).2.1 _ _ ih
  apply tendsto_nhds_unique ((L i n).continuous.continuousAt.tendsto.comp hx)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (j+1)] with m hm
  exact (hp m hm).1.symm

open RiemannResearch.Analysis.FordZaharescuVariation

theorem exact_zeta [Countable I] [Nonempty I] (α : I → ℝ) (ha : ∀ i, α i ≠ 0)
    (T b : I → ℕ → ℝ) (ht : ∀ i, Tendsto (T i) atTop atTop)
    (hb : ∀ i, Tendsto (fun n => b i n / Real.log (T i n)) atTop (𝓝 0)) :
    ∃ f : C(UnitAddCircle, ℝ), ∀ i k, ∃ n ≥ k, pairing (α i) (T i n) f = b i n := by
  let L := fun i n => (Real.log (T i n))⁻¹ • pairing (α i) (T i n)
  have weak : ∀ i x, Tendsto (fun n => L i n x) atTop (𝓝 0) := by
    intro i x
    simpa [Function.comp_def,L,div_eq_inv_mul] using
      (pairing_div_log_tendsto_zero (ha i) x).comp (ht i)
  have room : ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ ‖L i n‖ := by
    intro i
    have hpi : 0 < 1 / Real.pi := by positivity
    refine ⟨_,half_pos hpi,?_⟩
    filter_upwards [((pairing_norm_div_log_tendsto (α i)).comp (ht i)).eventually
      (lt_mem_nhds (half_lt_self hpi)), (ht i).eventually (eventually_gt_atTop (1:ℝ))]
      with n hn hn'
    unfold L
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.log_pos hn').le),← div_eq_inv_mul]
    exact le_of_lt hn
  obtain ⟨σ,hσ⟩ := exists_surjective_nat (I × ℕ)
  obtain ⟨f,hf⟩ := interpolate weak room _ hb σ hσ
  refine ⟨f,fun i k => ?_⟩
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((ht i).eventually (eventually_gt_atTop (1:ℝ)))
  obtain ⟨n,hn,he⟩ := hf i (max k m)
  refine ⟨n,le_trans (le_max_left _ _) hn,?_⟩
  change (Real.log (T i n))⁻¹ * pairing (α i) (T i n) f = _ at he
  rw [← div_eq_inv_mul] at he
  exact (div_left_inj' (Real.log_pos (hm n (le_trans (le_max_right _ _) hn))).ne').mp he

#print axioms exact_zeta
end FZExact

namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Zeta23

theorem rh_exact (rh : RiemannHypothesis) (T u : ℝ) :
    ordinateSum T u = landauSum T u := by
  rw [landauSum_eq_cosh,ordinateSum]
  unfold ActualZeroOrdinate.sum
  refine Finset.sum_congr rfl fun z hz => ?_
  have h := RH_implies_on_line rh (mem_cutoff.mp hz).1
  simp [h]

open GeneralFrequencyFMZ ZeroOrdinate
open scoped ArithmeticFunction ComplexConjugate
theorem nearest_linear {v : ℝ} (hv : 0 < v) {n : ℕ}
    (hn : PrimePowerIndex n) (hd : |Real.exp v - (n : ℝ)| ≤ |Real.exp v - 2|) :
    (Λ n : ℝ) / (2 * Real.pi) ≤ 3 + v := by
  have hexp := Real.exp_pos v
  have hone : 1 ≤ Real.exp v := Real.one_le_exp_iff.mpr hv.le
  have hnpos : 0 < (n : ℝ) := by
    obtain ⟨p,k,hp,_,rfl⟩ := hn
    exact_mod_cast pow_pos hp.pos k
  have hneg : (n : ℝ) - Real.exp v ≤ |Real.exp v - n| := by
    rw [abs_sub_comm]; exact le_abs_self _
  have htwo : |Real.exp v - 2| ≤ Real.exp v + 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hnexp : (n : ℝ) ≤ 4 * Real.exp v := by linarith
  have hx : Real.log (n : ℝ) ≤ Real.log 4 + v := by
    simpa only [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hexp.ne', Real.log_exp] using
      Real.log_le_log hnpos hnexp
  have hlog : Real.log 4 ≤ 3 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  calc
    _ ≤ (Λ n : ℝ) := div_le_self ArithmeticFunction.vonMangoldt_nonneg
      (by linarith [Real.pi_gt_three])
    _ ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    _ ≤ 3 + v := by linarith

theorem landau_sharp_band {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ T v : ℝ, 1 < T → a ≤ |v| →
      Real.exp |v| * (Real.log 2 + |v| + Real.log T)^2 ≤ 64*T →
      ‖landauSum T v‖ ≤ (C+|v|)*T * Real.exp (-|v|/2) := by
  obtain ⟨n,hn,B,hB,hf⟩ := fmzRealLandauFormula_unconditional
  let D := B * (64 + 1/a)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D+3,by positivity,?_⟩
  intro T u hT hlo hhi
  have hnrm : ‖landauSum T u‖ = ‖landauSum T |u|‖ := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu,landau_conj,RCLike.norm_conj]
  rw [hnrm]
  let v := |u|
  have hv := ha.trans_le hlo
  have ht : 0 < T := by linarith
  obtain ⟨hp,hd⟩ := hn v hv
  have htwo : PrimePowerIndex 2 := ⟨2,1,by decide,by decide,by norm_num⟩
  let c := (Λ (n v) : ℝ)/(2*Real.pi)
  let k := finitePhaseKernel 0 T (v - Real.log (n v : ℝ))
  have hc : 0 ≤ c := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hm : c ≤ 3+v := nearest_linear hv hp (by simpa using hd 2 htwo)
  have hk' (q : ℝ) : ‖finitePhaseKernel 0 T q‖ ≤ T := by
    rw [← integral_phase_eq_finitePhaseKernel]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (C := 1) (f := fun x : ℝ =>
        Complex.exp (((q : ℂ) * Complex.I) * (x : ℂ)))
      (fun x _ => by rw [Complex.norm_exp]; simp)
    simpa [abs_of_pos ht] using h
  have hk : ‖k‖ ≤ T := hk' _
  have hb : ‖(c : ℂ)*k‖ ≤ (3+v)*T := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
    exact mul_le_mul hm hk (norm_nonneg _) (by positivity)
  have he0 : Real.exp v * (Real.log 2 + v + Real.log T)^2 +
      (Real.log 2 + Real.log T)/v ≤ (64 + 1/a)*T := by
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have h0 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    have hL := Real.log_pos hT
    have h2' : (Real.log 2 + Real.log T) / v ≤ T / a :=
      div_le_div₀ (by linarith) (by linarith [Real.log_le_sub_one_of_pos ht]) ha hlo
    rw [add_mul,div_mul_eq_mul_div,one_mul]
    exact add_le_add hhi h2'
  have he := (hf T hT v hv).trans (mul_le_mul_of_nonneg_left
    he0 hB)
  have hraw : ‖(Real.exp (v/2) : ℂ) * landauSum T v‖ ≤
      (D+3+v)*T := by
    let z := (Real.exp (v/2) : ℂ) * landauSum T v
    have he' : ‖z + (c:ℂ)*k‖ ≤ D*T := by
      exact he.trans_eq (by unfold D;ring)
    have hh := (norm_sub_le (z+(c:ℂ)*k) ((c:ℂ)*k)).trans (add_le_add he' hb)
    rw [add_sub_cancel_right] at hh
    exact hh.trans_eq (by ring)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hraw
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (v/2))).mp
  refine hraw.trans_eq ?_
  change _ = _ * (_ * Real.exp (-v/2))
  rw [mul_left_comm,← Real.exp_add,show v/2 + -v/2 = 0 by ring,Real.exp_zero,mul_one]


theorem rh_packet (rh : RiemannHypothesis) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 < T →
      ∀ (s : Finset ℕ) (w : ℕ → ℂ) (u : ℕ → ℝ),
      (∀ j ∈ s, a ≤ |u j| ∧ Real.exp |u j| * (Real.log 2 + |u j| + Real.log T)^2 ≤ 64*T) →
      ‖∑ j ∈ s, w j * ordinateSum T (u j)‖ ≤
        T * ∑ j ∈ s, ‖w j‖ * (C+|u j|) * Real.exp (-|u j|/2) := by
  obtain ⟨C,hC,H⟩ := landau_sharp_band ha
  refine ⟨C,hC,fun T ht s w u hu => ?_⟩
  rw [Finset.mul_sum]
  refine (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_mul,rh_exact rh]
  exact (mul_le_mul_of_nonneg_left (H T _ ht (hu j hj).1 (hu j hj).2)
    (norm_nonneg (w j))).trans_eq (by ring)

def cost (B T v : ℝ) :=
  (B * (Real.exp v * (Real.log 2 + v + Real.log T)^2 +
    (Real.log 2 + Real.log T)/v) + (3+v)*T) * Real.exp (-v/2)

theorem all_frequencies (rh : RiemannHypothesis) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T v : ℝ, 1 < T → v ≠ 0 →
      ‖ordinateSum T v‖ ≤ cost B T |v| := by
  obtain ⟨n,hn,B,hB,hf⟩ := fmzRealLandauFormula_unconditional
  refine ⟨B,hB,?_⟩
  intro T u hT hu
  rw [rh_exact rh]
  unfold cost
  have hnrm : ‖landauSum T u‖ = ‖landauSum T |u|‖ := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu,landau_conj,RCLike.norm_conj]
  rw [hnrm]
  let v := |u|
  have hv := abs_pos.mpr hu
  have ht : 0 < T := by linarith
  obtain ⟨hp,hd⟩ := hn v hv
  have htwo : PrimePowerIndex 2 := ⟨2,1,by decide,by decide,by norm_num⟩
  let c := (Λ (n v) : ℝ)/(2*Real.pi)
  let k := finitePhaseKernel 0 T (v - Real.log (n v : ℝ))
  have hc : 0 ≤ c := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hm : c ≤ 3+v := nearest_linear hv hp (by simpa using hd 2 htwo)
  have hk' (q : ℝ) : ‖finitePhaseKernel 0 T q‖ ≤ T := by
    rw [← integral_phase_eq_finitePhaseKernel]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (C := 1) (f := fun x : ℝ =>
        Complex.exp (((q : ℂ) * Complex.I) * (x : ℂ)))
      (fun x _ => by rw [Complex.norm_exp]; simp)
    simpa [abs_of_pos ht] using h
  have hk : ‖k‖ ≤ T := hk' _
  have hb : ‖(c : ℂ)*k‖ ≤ (3+v)*T := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
    exact mul_le_mul hm hk (norm_nonneg _) (by positivity)
  have he := hf T hT v hv
  have hraw := (norm_sub_le ((Real.exp (v/2) : ℂ) * landauSum T v + (c:ℂ)*k)
    ((c:ℂ)*k)).trans (add_le_add he hb)
  rw [add_sub_cancel_right] at hraw
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hraw
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (v/2))).mp
  refine hraw.trans_eq ?_
  rw [mul_left_comm,← Real.exp_add,show v/2 + -v/2 = 0 by ring,Real.exp_zero,mul_one]



#print axioms all_frequencies
#print axioms rh_packet
end RiemannResearch.Analysis.FZInterval
