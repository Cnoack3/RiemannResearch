import RiemannResearch.Analysis.PrimeAiryTwoSource
import RiemannResearch.Analysis.PrimeAirySpecialization
import RiemannResearch.Analysis.PrimeAiryBrownian
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A concrete choice of the short slab and all intermediate layers

For convenience we round the cube root of the cut time upwards. This
has the same asymptotics as the cut on p. 1 of KPZ_Simultaneous_Scaling.
The layers double up to the last step, whose ratio lies in [2,4].
-/

open Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory Set
noncomputable section
namespace RiemannResearch.Analysis.PrimeAiryLattice
open KSZ KSZ.Model RiemannResearch.Analysis PrimeAiryCorrection PrimeAiryWindows

theorem layers (H T : ℕ) (hh : 0 < H) (ht : 2 * H ≤ T) :
    ∃ (J : ℕ) (L : ℕ → ℕ), L 0 = H ∧ L J = T ∧
      ∀ i, H ≤ L i ∧ 2 * L i ≤ L (i + 1) ∧ L (i + 1) ≤ 4 * L i := by
  by_cases h : T ≤ 4 * H
  · refine ⟨1,(fun i => match i with | 0 => H | l + 1 => 2 ^ l * T),rfl,by simp,?_⟩
    intro i
    cases i with
    | zero => change H ≤ H ∧ 2 * H ≤ 2 ^ 0 * T ∧ 2 ^ 0 * T ≤ 4 * H; simpa using And.intro ht h
    | succ i =>
      have u : T ≤ 2 ^ i * T := Nat.le_mul_of_pos_left _ (by positivity)
      change H ≤ 2 ^ i * T ∧ 2 * (2 ^ i * T) ≤ 2 ^ (i + 1) * T ∧ 2 ^ (i + 1) * T ≤ 4 * (2 ^ i * T)
      rw [pow_succ,mul_right_comm (2 ^ i) 2 T]
      omega
  obtain ⟨J,L,e,f,g⟩ := layers (2 * H) T (by omega) (by omega)
  refine ⟨J + 1,(fun i => match i with | 0 => H | l + 1 => L l),rfl,f,?_⟩
  intro i
  cases i with
  | zero => change H ≤ H ∧ 2 * H ≤ L 0 ∧ L 0 ≤ 4 * H; omega
  | succ i => exact ⟨le_trans (by omega) (g i).1,(g i).2⟩
termination_by T - H
decreasing_by omega

def cube (x : ℝ) := x ^ (1 / 3 : ℝ)

theorem cube_pow {x : ℝ} (hx : 0 ≤ x) : cube x ^ 3 = x := by
  unfold cube
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem cube_two {x : ℝ} (hx : 0 ≤ x) : cube x ^ 2 = x ^ (2 / 3 : ℝ) := by
  unfold cube
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem cube_mono : MonotoneOn cube (Ici 0) :=
  fun _ hx _ _ h => Real.rpow_le_rpow hx h (by norm_num)

def step (h t : ℕ) (hh : 0 < h) (hl : 2 * h ≤ t) (hu : t ≤ 4 * h) : Step where
  H := h
  T := t
  t := cube t
  l := (h : ℝ) / t
  R := cube (((h : ℝ) / t) ^ 2)
  ht := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ t)) (by norm_num)
  cube := by rw [Int.cast_natCast,cube_pow (by positivity)]
  split := by
    have hp : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    rw [Int.cast_natCast,cube_pow hp.le,div_mul_cancel₀ _ hp.ne']
  hl := by
    have hp : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    rw [div_le_div_iff₀ (by norm_num) hp]
    linarith [show (t : ℝ) ≤ 4 * h by exact_mod_cast hu]
  hi := by
    have hp : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    rw [div_le_div_iff₀ hp (by norm_num)]
    linarith [show 2 * (h : ℝ) ≤ t by exact_mod_cast hl]
  hr := cube_pow (sq_nonneg _)

variable {b : Scales} {r : Rule} {e : Environment} {K : ℝ} {n j : ℕ} {d : ℤ}
  {I : Type*} [TopologicalSpace I] {y : I → ℝ}

theorem Npos (n : ℕ) : 0 < N n := by unfold N; positivity

theorem reach_window (_hk : 0 ≤ K)
    (h : b.β * (K + 2) ≤ min b.v (1 - b.v) * cube (N n))
    (hd : |(d : ℝ)| ≤ 2 * space b n) {z : ℤ} (hz : |coord b (layer n) z| < K) :
    Feasible 0 0 (layer n) z ∧ Feasible 0 d (layer n) z := by
  have hn := Npos n
  have hge : 0 ≤ cube (N n) := Real.rpow_nonneg hn.le _
  have hp : space b n * (K + 2) ≤ min b.v (1 - b.v) * N n := by
    have h₁ := mul_le_mul_of_nonneg_right h (sq_nonneg (cube (N n)))
    rw [mul_assoc (min _ _),← pow_succ',cube_pow hn.le,cube_two hn.le] at h₁
    unfold space
    linarith
  unfold coord movingPos at hz
  rw [layer_real] at hz
  change |((z : ℝ) - b.v * N n) / space b n| < K at hz
  rw [abs_div,abs_of_pos (space_pos b n)] at hz
  have hw := (div_lt_iff₀ (space_pos b n)).mp hz
  have h₁ := hp.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le)
  have h₂ := hp.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le)
  obtain ⟨lo,hi⟩ := abs_lt.mp hw
  obtain ⟨d₁,d₂⟩ := abs_le.mp hd
  have hp' := space_pos b n
  have hz₁ : (0 : ℝ) ≤ z := by linarith
  have hz₂ : (d : ℝ) ≤ z := by linarith
  have hz₃ : (z : ℝ) ≤ (layer n : ℝ) := by rw [layer_real]; linarith
  have hz₄ : (z : ℝ) ≤ (layer n : ℝ) + d := by rw [layer_real]; linarith
  have a : 0 ≤ z := by exact_mod_cast hz₁
  have b' : d ≤ z := by exact_mod_cast hz₂
  have c : z ≤ layer n := by exact_mod_cast hz₃
  have d' : z ≤ layer n + d := by exact_mod_cast hz₄
  unfold Feasible
  omega

omit [TopologicalSpace I] in
theorem target_coord (hy : ∀ i, |y i| + 1 < K)
    (hs : 1 ≤ space b n) {z : ℤ} (h : near b n y z) :
    |coord b (layer n) z| < K := by
  obtain ⟨i,hi⟩ := h
  let x := station b n (layer n) (y i)
  have h₁ : |(z : ℝ) - x| ≤ 1 := by
    have a := Int.floor_le x
    have g := Int.lt_floor_add_one x
    change z = ⌊x⌋ ∨ z = ⌊x⌋+1 at hi
    rcases hi with rfl|rfl <;> push_cast <;> apply abs_le.mpr <;> constructor <;> linarith
  have h₂ := mul_lt_mul_of_pos_right (hy i) (space_pos b n)
  have h₃ := mul_le_mul_of_nonneg_right (le_abs_self (y i)) (space_pos b n).le
  have h₄ := mul_le_mul_of_nonneg_right (neg_le_abs (y i)) (space_pos b n).le
  unfold coord movingPos
  change |((z : ℝ) - b.v * layer n) / _| < _
  rw [show b.β * (layer n : ℝ) ^ (2 / 3 : ℝ) = space b n by rw [layer_real]; rfl,
    abs_div,abs_of_pos (space_pos b n),div_lt_iff₀ (space_pos b n)]
  unfold x station at h₁
  rw [abs_le] at h₁
  apply abs_lt.mpr
  constructor <;> linarith

omit [TopologicalSpace I] in
theorem geometry (D : LAT11 r e b) (hk : 0 ≤ K) (hy : ∀ i, |y i| + 1 < K)
    (hs : 1 ≤ space b n) (ht : 2 * (j + 1) ≤ n + 1)
    (hd : |(d : ℝ)| ≤ 2 * space b j)
    (h : b.β * (K + 2) ≤ min b.v (1 - b.v) * cube (N j))
    (big : b.β * (K ^ 3 / cube (N j)) < D.η) :
    Geometry D K j n d y := by
  obtain ⟨J,L,h₀,hJ,hL⟩ := layers (j + 1) (n + 1) (by omega) ht
  let S := fun i => step (L i) (L (i + 1)) (by have := (hL i).1; omega)
    (hL i).2.1 (hL i).2.2
  have hn : N j ≤ N n := by
    have h' : (j : ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
    unfold N
    linarith
  have ht' (i : ℕ) : N j ≤ (L i : ℝ) := by
    simpa [N] using (show ((j + 1 : ℕ) : ℝ) ≤ (L i : ℝ) by exact_mod_cast (hL i).1)
  have hpos := Npos j
  have hct : 0 < cube (N j) := Real.rpow_pos_of_pos hpos _
  have hm (i : ℕ) : cube (N j) ≤ (S i).t :=
    cube_mono hpos.le (hpos.le.trans (ht' _)) (ht' (i + 1))
  have hb := b.hb
  have hsrc (i : ℕ) : |(S i).z b 0 d| ≤ 2 := by
    have hp : 0 < b.β * (S i).t ^ 2 := by have := hct.trans_le (hm i); positivity
    simp only [Step.z,movingPos,Int.cast_zero,mul_zero,sub_zero,abs_div,abs_of_pos hp]
    rw [div_le_iff₀ hp]
    apply hd.trans
    unfold space
    rw [← cube_two hpos.le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hct.le (hm i) 2) hb.le) (by norm_num)
  refine ⟨S,J,⟨⟨⟨(fun i => (L i : ℤ)),?_,?_,fun _ _ => rfl,fun _ _ => rfl⟩,
    fun i _ => hsrc i,fun _ hz => reach_window hk h hd hz⟩⟩,?_,?_,?_⟩
  · rw [h₀]; rfl
  · rw [hJ]; rfl
  · intro i _
    rw [← (S i).cube,← (S (i + 1)).cube]
    change 2 * ((L (i + 1) : ℤ) : ℝ) ≤ ((L (i + 1 + 1) : ℤ) : ℝ)
    exact_mod_cast (hL (i + 1)).2.1
  · refine lt_of_le_of_lt ?_ big
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) hct (hm 0)) hb.le
  intro z hz
  have hz' := target_coord hy hs hz
  have m := cube_mono (show N j ∈ Ici (0 : ℝ) from hpos.le)
    (show N n ∈ Ici (0 : ℝ) from (Npos n).le) hn
  have h' := h.trans (mul_le_mul_of_nonneg_left m
    (le_min b.hv.1.le (sub_nonneg.mpr b.hv.2.le)))
  have hd' : |(d : ℝ)| ≤ 2 * space b n := by
    apply hd.trans
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hpos.le hn (by norm_num)) hb.le) (by norm_num)
  exact ⟨hz'.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _)),reach_window hk h' hd' hz'⟩

theorem N_top : Tendsto N atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

theorem cube_top : Tendsto cube atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)

theorem space_top (b : Scales) : Tendsto (space b) atTop atTop :=
  ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp N_top).const_mul_atTop b.hb

omit [TopologicalSpace I] in
theorem ready (D : LAT11 r e b) (hk : 0 ≤ K) (hy : ∀ i, |y i| + 1 < K)
    {j : ℕ → ℕ} {d : ℕ → ℤ} {k : ℕ}
    (grow : Tendsto j atTop atTop)
    (small : Tendsto (fun n => N (j n) / N n) atTop (𝓝 0))
    (lim : Tendsto (fun n => (d n : ℝ) / space b (j n)) atTop (𝓝 ((k : ℝ) + 1)⁻¹)) :
    ∀ᶠ n in atTop, Geometry D K (j n) n (d n) y := by
  have h := cube_top.comp (N_top.comp grow)
  have hv := h.const_mul_atTop (lt_min b.hv.1 (sub_pos.mpr b.hv.2))
  have hd := (tendsto_const_nhds (x := K ^ 3)).div_atTop h
  have hv' : Tendsto (fun n => b.β * (K ^ 3 / cube (N (j n)))) atTop (𝓝 0) := by
    simpa using hd.const_mul b.β
  have hk' : |((k : ℝ) + 1)⁻¹| < 2 := by
    rw [abs_of_pos (by positivity),← one_div,div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  filter_upwards [(space_top b).eventually (eventually_ge_atTop 1),
    small.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    lim.abs.eventually (gt_mem_nhds hk'),hv.eventually (eventually_ge_atTop (b.β * (K + 2))),
    hv'.eventually (gt_mem_nhds D.eta)] with n hs ht hx hh he
  refine geometry D hk hy hs ?_ ?_ hh he
  · have h' := (div_lt_iff₀ (Npos n)).mp ht
    have eq : 2 * ((j n : ℝ) + 1) ≤ (n : ℝ) + 1 := by unfold N at h'; linarith
    exact_mod_cast eq
  · rw [abs_div,abs_of_pos (space_pos b _)] at hx
    exact (div_lt_iff₀ (space_pos b _)).mp hx |>.le

def width (m : ℕ → ℕ) (n : ℕ) := cube (N n) / Real.sqrt (m n)
def magnify (b : Scales) (γ : ℝ) (m : ℕ → ℕ) (n : ℕ) :=
  Real.sqrt (m n) / (γ * vertical b n)

variable {m : ℕ → ℕ} {γ : ℝ}

theorem width_sq (m : ℕ → ℕ) (n : ℕ) :
    width m n ^ 2 = N n ^ (2 / 3 : ℝ) / m n := by
  rw [width,div_pow,cube_two (Npos n).le, Real.sq_sqrt (by positivity)]

theorem width_top (hm : Tendsto m atTop atTop)
    (rate : Tendsto (fun n => (m n : ℝ) / N n ^ (2 / 3 : ℝ)) atTop (𝓝 0)) :
    Tendsto (width m) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [hm.eventually (eventually_gt_atTop 0),
    rate.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (B ^ 2 + 1) by positivity))] with n hn h
  have hn' : 0 < (m n : ℝ) := by exact_mod_cast hn
  have h' := (div_lt_div_iff₀ (Real.rpow_pos_of_pos (Npos n) _) (by positivity)).mp h
  have h₁ : B ^ 2 < width m n ^ 2 := by
    rw [width_sq,lt_div_iff₀ hn']
    linarith
  have h₂ : 0 ≤ width m n := div_nonneg (Real.rpow_nonneg (Npos n).le _) (Real.sqrt_nonneg _)
  by_contra! he
  nlinarith

theorem magnify_limit (b : Scales) (γ : ℝ) (hw : Tendsto (width m) atTop atTop) :
    Tendsto (magnify b γ m) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp hw).div_const (γ * b.α)
  rw [zero_div] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change (width m n)⁻¹ / (γ * b.α) = _
  rw [width, inv_div, magnify, vertical]
  unfold cube
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def root (m : ℕ → ℕ) (n k : ℕ) := ⌊scale k * width m n⌋₊ + 1
def cutIndex (m : ℕ → ℕ) (n k : ℕ) := root m n k ^ 3 - 1

theorem cut_N (m : ℕ → ℕ) (n k : ℕ) :
    N (cutIndex m n k) = (root m n k : ℝ) ^ 3 := by
  have hp : 0 < root m n k := Nat.succ_pos _
  have h : cutIndex m n k + 1 = root m n k ^ 3 := Nat.sub_add_cancel
    (show 1 ≤ root m n k ^ 3 from pow_pos hp 3)
  simpa [N] using congrArg (fun t : ℕ => (t : ℝ)) h

theorem cut_cube (m : ℕ → ℕ) (n k : ℕ) :
    cube (N (cutIndex m n k)) = (root m n k : ℝ) := by
  unfold cube
  rw [cut_N,← Real.rpow_natCast_mul (by positivity)]
  norm_num

theorem root_ratio (hw : Tendsto (width m) atTop atTop) (k : ℕ) :
    Tendsto (fun n => (root m n k : ℝ) / width m n) atTop (𝓝 (scale k)) := by
  have h := (tendsto_const_nhds (x := scale k)).add (tendsto_const_nhds.div_atTop (a := (1 : ℝ)) hw)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [hw.eventually (eventually_gt_atTop 0)] with n hn
    rw [le_div_iff₀ hn,root,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  · filter_upwards [hw.eventually (eventually_gt_atTop 0)] with n hn
    have hp : 0 < scale k := by unfold scale; positivity
    rw [div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne',root,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (mul_pos hp hn).le]

theorem cut_grow (hw : Tendsto (width m) atTop atTop) (k : ℕ) :
    Tendsto (fun n => cutIndex m n k) atTop atTop := by
  have hs : 0 < scale k := by unfold scale; positivity
  have h := hw.const_mul_atTop hs
  apply tendsto_atTop.2
  intro B
  filter_upwards [h.eventually (eventually_ge_atTop (B : ℝ))] with n hn
  have h₁ : B ≤ ⌊scale k * width m n⌋₊ := Nat.le_floor hn
  have h₂ : root m n k ≤ root m n k ^ 3 :=
    Nat.le_self_pow (by decide : 3 ≠ 0) _
  unfold cutIndex
  unfold root at h₂ ⊢
  omega

theorem cut_small (hm : Tendsto m atTop atTop) (hw : Tendsto (width m) atTop atTop) (k : ℕ) :
    Tendsto (fun n => N (cutIndex m n k) / N n) atTop (𝓝 0) := by
  have hp := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  have h := ((root_ratio hw k).div_atTop hp).pow 3
  rw [zero_pow (by decide : 3 ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0)] with n hn
  have hj : 0 < Real.sqrt (m n) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hc : 0 < cube (N n) := Real.rpow_pos_of_pos (Npos n) _
  change ((root m n k : ℝ) / width m n / Real.sqrt (m n)) ^ 3 = _
  rw [width,cut_N,show (root m n k : ℝ) / (cube (N n) / Real.sqrt (m n)) / Real.sqrt (m n) =
    (root m n k : ℝ) / cube (N n) by field_simp,div_pow,cube_pow (Npos n).le]

theorem args_limit {d : ℕ → ℤ} (hg : 0 < γ)
    (hm : Tendsto m atTop atTop) (hw : Tendsto (width m) atTop atTop)
    (hd : ∀ᶠ n in atTop, |(d n : ℝ) - space b n / m n| ≤ 1) (k : ℕ) :
    Tendsto (fun n => argsAt b γ (magnify b γ m n) (cutIndex m n k) (d n))
      atTop (𝓝 (parameters k)) := by
  have hs : 0 < scale k := by unfold scale; positivity
  have rr := root_ratio hw k
  have h₀ : Tendsto (fun n => (d n : ℝ) / space b (cutIndex m n k) -
      space b n / m n / space b (cutIndex m n k)) atTop (𝓝 0) := by
    have t := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop ((space_top b).comp (cut_grow hw k))
    refine squeeze_zero_norm' ?_ t
    filter_upwards [hd] with n hn
    rw [Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos (space_pos b _)]
    exact div_le_div_of_nonneg_right hn (space_pos _ _).le
  have h₁ : Tendsto (fun n => space b n / m n / space b (cutIndex m n k))
      atTop (𝓝 ((k : ℝ) + 1)⁻¹) := by
    have t := (rr.pow 2).inv₀ (by positivity)
    rw [show scale k ^ 2 = (k : ℝ) + 1 from Real.sq_sqrt (by positivity)] at t
    refine t.congr' (Eventually.of_forall fun n => ?_)
    have hb := b.hb
    rw [div_pow,width_sq,← cut_cube,cube_two (Npos _).le, inv_div]
    unfold space
    dsimp only
    rw [mul_div_assoc b.β]
    exact (mul_div_mul_left _ _ hb.ne').symm
  have h₂ := h₀.add h₁
  simp only [sub_add_cancel,zero_add] at h₂
  refine h₂.prodMk_nhds ?_
  refine rr.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0)] with n hn
  have ha := b.ha
  have hj : 0 < Real.sqrt (m n) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hc : 0 < cube (N n) := Real.rpow_pos_of_pos (Npos n) _
  change (root m n k : ℝ) / width m n = magnify b γ m n * (γ * vertical b (cutIndex m n k))
  rw [width,magnify,← cut_cube]
  change _ = Real.sqrt (m n) / (γ * (b.α * cube (N n))) * (γ * (b.α * cube (N (cutIndex m n k))))
  field_simp

local instance : MetricSpace Kernel := metrizableSpaceMetric Kernel
local instance : MetricSpace Sheet := metrizableSpaceMetric Sheet
local instance : MetricSpace PrimeAiryBrownian.Trace :=
  metrizableSpaceMetric PrimeAiryBrownian.Trace

variable [CompactSpace I] [MeasurableSpace C(I, ℝ)] [BorelSpace C(I, ℝ)]
    [SecondCountableTopology C(I, ℝ)] {P : Law}

/-- Simultaneous scaling on the concrete KSZ point field, under the
listed marginal, raw-tail, local PC, joint-output and sheet inputs.
The cut times, their geometry, the probability bounds, and independence
of the correction from the full limiting kernel are conclusions. -/
theorem simultaneous_lattice [(P : Measure Kernel).InnerRegularCompactLTTop]
    (conv : Tendsto (laws r b e) atTop (𝓝 P))
    (comp : ∀ᵐ K ∂(P : Measure Kernel), Composes K)
    (D : LAT11 r e b) {γ : ℝ} (hg : 0 < γ)
    (ord : ∀ᵐ S ∂(sheetLaw P : Measure Sheet), Ordered S)
    (shift : ∀ K : ℝ, 0 ≤ K → MeasurePreserving (shear (2 * K))
      (sheetLaw P : Measure Sheet) (sheetLaw P : Measure Sheet))
    (ac : (sheetLaw P : Measure Sheet).map pinned ≪ PrimeAiryBrownian.W)
    (hm : Tendsto m atTop atTop)
    (rate : Tendsto (fun n => (m n : ℝ) / N n ^ (2 / 3 : ℝ)) atTop (𝓝 0))
    {d : ℕ → ℤ} (hd : ∀ᶠ n in atTop, |(d n : ℝ) - space b n / m n| ≤ 1)
    (pc : ∀ᵐ ω ∂(e.law : Measure Noise), Supports (weight r b γ ω))
    {a M : ℝ} (hy : ∀ i, |y i| ≤ M)
    {H : ℕ → Noise → C(I, ℝ)} (hH : ∀ n, Measurable (H n))
    (out : ∀ᶠ n in atTop, ∀ᵐ ω ∂(e.law : Measure Noise),
      Output r b γ (magnify b γ m n) a n (d n) y ω (H n ω)) :
    Tendsto (fun n => lawOf (e.law : Measure Noise) ((field_meas r b n).prodMk (hH n))) atTop
      (𝓝 (independent (pairLaw P) measurable_fst (continuous_common I a).measurable)) := by
  have hw := width_top hm rate
  have hp := args_limit hg hm hw hd
  refine two_source_limit conv comp D hg ord shift ac (cut_grow hw) (cut_small hm hw)
    ?_ (magnify_limit b γ hw) (minK := max 0 (M + 2)) hH hp pc ?_ out
  · filter_upwards [hm.eventually (eventually_gt_atTop 0)] with n hn
    have hb := b.ha
    have ht := Npos n
    unfold magnify vertical
    positivity
  intro K hK k
  have hys : ∀ i, |y i| + 1 < K := fun i => by
    linarith [hy i,le_max_right 0 (M + 2)]
  have hfst : Tendsto (fun n => (d n : ℝ) / space b (cutIndex m n k)) atTop (𝓝 ((k : ℝ) + 1)⁻¹) :=
    (continuous_fst.tendsto (parameters k)).comp (hp k)
  exact ready D (k := k) (j := fun n => cutIndex m n k) (d := d)
    ((le_max_left _ _).trans hK) hys (cut_grow hw k) (cut_small hm hw k) hfst

end RiemannResearch.Analysis.PrimeAiryLattice
