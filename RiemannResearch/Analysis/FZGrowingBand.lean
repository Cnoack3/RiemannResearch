import RiemannResearch.Analysis.FZExactRH
import RiemannResearch.Analysis.FMZGeneralFrequencyAssembly

/-! Growing cutoff for the Ford–Soundararajan–Zaharescu interval problem,
arXiv:0805.2745, Theorem 2 and equation (1.6). See FZGrowingBand.md. -/
noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.FZInterval.GrowingBand
open ActualZeroOrdinate GeneralFrequencyFMZ

def err (T u : ℝ) := ‖ordinateMode T u - mainMode u‖

theorem mode_norm {T u : ℝ} (ht : 0 < T) (hu : u ≠ 0) :
    ‖ordinateMode T u‖ = ‖ordinateSum T u‖ / T := by
  rw [ordinateMode_eq,if_neg hu,sub_zero,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ht]

theorem envelope (rh : RiemannHypothesis) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ T v u : ℝ, 1 ≤ Real.log T → 0 < T → a ≤ v →
      |u| = v → v ≤ 2 * Real.log T →
      err T u ≤ C * Real.exp (-v/4) +
        C * (Real.log T)^2 * Real.exp (v/2) / T := by
  obtain ⟨B,hB,H⟩ := all_frequencies rh
  obtain ⟨D,hD,F⟩ := landau_exp_band ha
  let C := D + 4 + B*(16 + 2/a)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro T v u hL ht hav hu hv
  have hpos := ha.trans_le hav
  have hne := abs_pos.mp (hu.symm ▸ hpos : 0 < |u|)
  have hm : ‖mainMode u‖ ≤ D * Real.exp (-v/4) := by
    apply le_of_tendsto (ordinateMode_limit u).norm
    filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (4*v))] with t ht' hl
    have hp : 0 < t := by linarith
    rw [mode_norm hp hne,rh_exact rh,div_le_iff₀ hp]
    simpa only [hu,mul_right_comm] using F t u ht' (hu.symm ▸ hav) (by rw [hu];linarith)
  unfold err
  apply (norm_sub_le _ _).trans
  rw [mode_norm ht hne]
  have hh := H T u (by
    by_contra! hn
    linarith [Real.log_nonpos ht.le hn]) hne
  rw [hu] at hh
  refine (add_le_add (div_le_div_of_nonneg_right hh ht.le) hm).trans ?_
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h0 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hlog : 0 < Real.log T := by linarith
  have hsq : (Real.log 2 + v + Real.log T)^2 ≤ 16*(Real.log T)^2 := by
    refine (pow_le_pow_left₀ (by linarith : 0 ≤ Real.log 2 + v + Real.log T)
      (show Real.log 2 + v + Real.log T ≤ 4*Real.log T by linarith) 2).trans_eq (by ring)
  have hd : (Real.log 2 + Real.log T)/v ≤ 2/a*(Real.log T)^2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (by nlinarith) ha hav
  have he : 3+v ≤ 4*Real.exp (v/4) := by linarith [Real.add_one_le_exp (v/4)]
  have hx : Real.exp v * (Real.log 2 + v + Real.log T)^2 +
      (Real.log 2 + Real.log T)/v ≤ Real.exp v * ((16+2/a)*(Real.log T)^2) := by
    rw [add_mul, mul_add (Real.exp v)]
    exact add_le_add (mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le)
      (hd.trans (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr hpos.le)))
  unfold cost
  have hbound := mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hx hB) (mul_le_mul_of_nonneg_right he ht.le))
      (Real.exp_pos (-v/2)).le
  refine (add_le_add (div_le_div_of_nonneg_right hbound ht.le) (le_refl _)).trans ?_
  have e1 : Real.exp v * Real.exp (-v/2) = Real.exp (v/2) := by rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (v/4) * Real.exp (-v/2) = Real.exp (-v/4) := by rw [← Real.exp_add]; ring_nf
  have h1 : 4+D ≤ C := by unfold C; linarith [show 0 ≤ B*(16+2/a) by positivity]
  have h2' : B*(16+2/a) ≤ C := by unfold C; linarith
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2' (sq_nonneg _)) (Real.exp_pos _).le) ht.le))
  rw [← e1,← e2]
  apply le_of_eq
  field_simp
  ring

theorem growing (rh : RiemannHypothesis) {a : ℝ} (ha : 0 < a)
    (u : ℕ → ℝ) (hu : ∀ j, |u j| = a*((j:ℝ)+1))
    (N : ℝ → ℕ) (w : ℝ → ℝ) (hw : Tendsto w atTop atTop)
    (hN : ∀ᶠ T in atTop, a*(N T:ℝ) ≤
      2*Real.log T - 4*Real.log (Real.log T) - w T) :
    Tendsto (fun T => ∑ j ∈ Finset.range (N T), err T (u j)) atTop (𝓝 0) := by
  obtain ⟨C,hC,H⟩ := envelope rh ha
  let q := Real.exp (-a/4)
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs := summable_geometric_of_lt_one hq.le hq'
  let g := fun T j => min (err T (u j)) (C*q^j)
  have hg (T : ℝ) (j : ℕ) : 0 ≤ g T j := le_min (norm_nonneg _) (by positivity)
  have hd (T : ℝ) (j : ℕ) : ‖g T j‖ ≤ C*q^j := by
    rw [Real.norm_of_nonneg (hg T j)]
    exact min_le_right _ _
  have ht : Tendsto (fun T => ∑' j, g T j) atTop (𝓝 0) := by
    rw [← show (∑' _ : ℕ, (0:ℝ)) = 0 by simp]
    apply tendsto_tsum_of_dominated_convergence (hs.mul_left C)
    · intro j
      have h := ((ordinateMode_limit (u j)).sub_const (mainMode (u j))).norm
      rw [sub_self,norm_zero] at h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun T => hg T j) (fun T => min_le_left _ _)
    · exact Eventually.of_forall hd
  have he : Tendsto (fun T => Real.exp (-(w T / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hw.atTop_div_const (by norm_num : (0:ℝ)<2)))
  have ht' := ht.add ((he.const_mul C).mul_const (∑' j : ℕ, q^j))
  rw [mul_zero,zero_mul,add_zero] at ht'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
  · exact Eventually.of_forall fun T => Finset.sum_nonneg fun _ _ => norm_nonneg _
  filter_upwards [hN,hw.eventually (eventually_ge_atTop 0),eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T hn hwt ht0 hl
  have hl' := Real.log_nonneg hl
  have hlog : 0 < Real.log T := by linarith
  let D := C * Real.exp (-(w T / 2))
  have hD : 0 ≤ D := by unfold D; positivity
  have hsum : Summable (g T) := Summable.of_norm_bounded (hs.mul_left C) (hd T)
  refine le_trans ?_ (add_le_add (hsum.sum_le_tsum (Finset.range (N T)) (fun j _ => hg T j))
    (mul_le_mul_of_nonneg_left (hs.sum_le_tsum (Finset.range (N T))
      (fun j _ => pow_nonneg hq.le j)) hD))
  change _ ≤ _ + D * ∑ j ∈ Finset.range (N T), q^j
  rw [Finset.mul_sum,← Finset.sum_range_reflect (fun j => D*q^j),← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have hjr : (j:ℝ)+1 ≤ (N T:ℝ) := by exact_mod_cast hj'
  have hv := mul_le_mul_of_nonneg_left hjr ha.le
  let v := a*((j:ℝ)+1)
  have h := H T v (u j) hl ht0 (by unfold v; nlinarith) (hu j) (by unfold v; linarith)
  have h1 : C * Real.exp (-v/4) ≤ C*q^j := by
    unfold q v
    rw [← Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC.le
    linarith
  have h2 : C * (Real.log T)^2 * Real.exp (v/2) / T ≤ D*q^(N T - 1 - j) := by
    unfold D q
    rw [← Real.exp_nat_mul,div_le_iff₀ ht0]
    have hk : ((N T - 1 - j : ℕ) : ℝ) = (N T : ℝ)-1-j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega),Nat.cast_one]
    have hpow : (Real.log T)^2 = Real.exp (2*Real.log (Real.log T)) := by
      rw [two_mul,Real.exp_add, Real.exp_log hlog,pow_two]
    rw [hk,hpow,mul_assoc C,mul_assoc C,← Real.exp_add,← Real.exp_add]
    conv_rhs => rhs; rw [← Real.exp_log ht0]
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC.le
    unfold v
    linarith
  unfold g
  rcases le_total (err T (u j)) (C*q^j) with hh|hh
  · rw [min_eq_left hh]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right hh]
    exact h.trans (add_le_add h1 h2)


def gap (T u : ℝ) := ordinateMode T u - mainMode u

/-- The weighting may depend on both endpoints and the height. -/
theorem uniform_weights (rh : RiemannHypothesis) {a : ℝ} (ha : 0 < a)
    (u : ℕ → ℝ) (hu : ∀ j, |u j| = a*((j:ℝ)+1))
    (N : ℝ → ℕ) (w : ℝ → ℝ) (hw : Tendsto w atTop atTop)
    (hN : ∀ᶠ T in atTop, a*(N T:ℝ) ≤
      2*Real.log T - 4*Real.log (Real.log T) - w T)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ c : ℕ → ℂ, (∀ j < N T, ‖c j‖ ≤ 1) →
      ‖∑ j ∈ Finset.range (N T), c j * gap T (u j)‖ < ε := by
  filter_upwards [(growing rh ha u hu N w hw hN).eventually_lt_const he] with T h
  intro c hc
  refine lt_of_le_of_lt ((_root_.norm_sum_le _ _).trans (Finset.sum_le_sum ?_)) h
  intro j hj
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hc j (Finset.mem_range.mp hj))

/-- For the 1/j coefficients of the Selberg interval brackets it suffices
to control mean square error above the cutoff. No maximum bound there. -/
theorem outer_cost (T : ℝ) (u : ℕ → ℝ) (s : Finset ℕ) (c : ℕ → ℂ)
    {M : ℝ} (hm : 0 < M) (hc : ∀ j ∈ s, ‖c j‖ ≤ 1/M) :
    ‖∑ j ∈ s, c j * gap T (u j)‖ ^ 2 ≤
    (s.card : ℝ) * (∑ j ∈ s, err T (u j)^2) / M^2 := by
  have h : ‖∑ j ∈ s, c j * gap T (u j)‖ ≤
      (∑ j ∈ s, err T (u j)) / M := by
    rw [Finset.sum_div]
    refine (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hc j hj) (norm_nonneg _)).trans_eq
      (by unfold gap err; ring)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun j => err T (u j))

#print axioms uniform_weights
#print axioms outer_cost

#print axioms growing
end RiemannResearch.Analysis.FZInterval.GrowingBand
