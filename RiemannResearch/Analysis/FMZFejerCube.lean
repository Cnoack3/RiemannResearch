import RiemannResearch.Analysis.FMZFejerReflection
import RiemannResearch.Analysis.FMZFejerEndpoint
import RiemannResearch.Analysis.FMZFractionalDyadic
import RiemannResearch.Analysis.FMZFractionalAmplification
import RiemannResearch.Analysis.FMZFractionalSobolev
import RiemannResearch.Analysis.FMZPrimeLandauBand
import RiemannResearch.Analysis.FMZPrimeCriticalEndpoint
import RiemannResearch.Analysis.FMZPrimeAxisBlock
import RiemannResearch.Analysis.FMZPrimeQuantitativeEndpoint
import RiemannResearch.Analysis.FMZPrimeVectorArithmetic
import RiemannResearch.Analysis.FMZAdaptiveMark
import RiemannResearch.Analysis.FMZPrimeAdaptiveRate
import RiemannResearch.Analysis.FMZOrdinateBlock
import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.FMZCriticalWiener
import RiemannResearch.Analysis.FMZCriticalSobolev
import RiemannResearch.Analysis.CriticalSobolevOrdinateLaw
import RiemannResearch.Analysis.PrimeTorusFourierDecay
import RiemannResearch.Analysis.FourierWeightedDuality
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Reflected cubes for independent logarithms

A further application of the Fejér argument for the user-provided FMZ
endpoint question. A cube with at least two independent directions pays
the diagonal count out of its area. All bounds are unconditional.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate FMZCriticalSobolev FMZQuantitativeEndpoint
variable {d : ℕ}

def CubeControl (T : ℝ) (v : Mode d →+ ℝ) (H K : ℝ) : Prop :=
  ∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ H →
    (∑ k ∈ latticeCube d h, ‖signedMode T (v k)‖^2) ≤
      K * (Real.log T)^2 / H^4 * (h:ℝ)^(d+2) ∧
    ∀ x, (∑ k ∈ latticeCube d h, ‖signedMode T (v (x+k))‖^2) ≤
      (K * (Real.log T)^2 / (h:ℝ)^2) * (latticeCube d h).card

private theorem sq_triangle (x y : ℂ) {B : ℝ} (h : ‖x‖ ≤ B + ‖y‖) :
    ‖x‖^2 ≤ 2 * (B^2 + ‖y‖^2) := by
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (B - ‖y‖)]

set_option maxHeartbeats 1000000 in
theorem eventually_cube_control (hd : 2 ≤ d) (p : Fin d → ℕ)
    (hp : ∀ j, 0 < p j) (hinj : ∀ k, primeHom p k = 0 → k = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop,
      CubeControl T (primeHom p) (lineRadius (baseSize p) T) K := by
  classical
  let M := baseSize p
  have hM : 1 ≤ M := baseSize_one p hp
  have hm : (∑ j, Real.log (p j : ℝ)) ≤ M := by unfold M baseSize; linarith
  let v := primeHom p
  have hv (k) : |v k| ≤ M * ‖k‖ := prime_frequency_bound p hp hm k
  obtain ⟨N,hN,hcount⟩ := exists_normalized_ordinate_bound
  obtain ⟨G,hG,hland⟩ := eventually_prime_landau_band p hp
  obtain ⟨D,hD,hsplit⟩ := eventually_taylorMark_split
  let c := 1 / (Real.pi*Real.exp 1)
  let C := G+c
  let F : ℝ := 10 * 2^d * (N^2 + 5^d*(C^2 + D^2))
  let K : ℝ := 2 * (F + 3^d * G^2 + c^2)
  have hF : 0 < F := by unfold F; positivity
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (9:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hland,hsplit,eventually_effectiveHeight_scale] with T hT hL hl hs hscale
  intro h hh hrad
  let H := lineRadius M T
  let L := Real.log T
  let r := (h:ℝ)
  let S := latticeCube d h
  let A := latticeCube d (2*h)
  let Z := L^2 / r^2 * r^d
  have ht : 0 < T := by linarith
  have hr : 1 ≤ r := by dsimp [r]; exact_mod_cast hh
  have hr0 := zero_lt_one.trans_le hr
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hM0 := zero_lt_one.trans_le hM
  have ha : 0 < fejerTilt T :=
    div_pos (div_pos hL0 (zero_lt_one.trans_le hscale.1)) (by norm_num)
  have hH0 : 0 < H := hr0.trans_le hrad
  have haa : fejerTilt T ≤ L := by
    have he : effectiveHeight T ≤ L := div_le_self hL0.le hscale.1
    unfold fejerTilt; linarith
  have hMH : M * H = fejerTilt T / 32 := by unfold H lineRadius; field_simp
  have hH : H ≤ L := by nlinarith only [hMH,haa,hL0,le_mul_of_one_le_left hH0.le hM]
  have hrL : r ≤ L := le_trans hrad hH
  have hcard : (S.card:ℝ) = (2*r+1)^d := by simp [S,r,latticeCube_card]
  have haCard : (A.card:ℝ) = (4*r+1)^d := by
    unfold A r; rw [latticeCube_card]; push_cast; ring
  have hsub : r^d ≤ (S.card:ℝ) := by
    rw [hcard]; exact pow_le_pow_left₀ hr0.le (by linarith) _
  have hc3 : (S.card:ℝ) ≤ 3^d * r^d := by
    rw [hcard,← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hac : (A.card:ℝ) ≤ 2^d * (S.card:ℝ) := by
    rw [haCard,hcard,← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hZ : L^2 ≤ Z := by
    unfold Z
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hd) (sq_nonneg L)
  have hz : r^d ≤ Z := le_mul_of_one_le_left (by positivity)
    ((one_le_div (by positivity)).mpr (pow_le_pow_left₀ hr0.le hrL 2))
  have hc5 : (A.card:ℝ) ≤ 5^d * Z := by
    rw [haCard]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (5:ℝ)^d))
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hdiff (j) (hj : j ∈ A) (l) (hl : l ∈ A) : ‖j-l‖ ≤ 4*r := by
    have h1 := norm_le_of_mem_latticeCube hj
    have h2 := norm_le_of_mem_latticeCube hl
    push_cast at h1 h2
    dsimp only [r]; linarith [norm_sub_le j l]
  have hb (k) (hk : ‖k‖ ≤ 4*r) : ‖centeredLandauMode T (v k) - mainMode (v k)‖ ≤ G/L := by
    apply hl k
    exact (mul_le_mul hm hk (norm_nonneg _) hM0.le).trans (by
      change r ≤ H at hrad
      change _ ≤ L / 8
      nlinarith only [hMH,haa,mul_le_mul_of_nonneg_left hrad hM0.le])
  have hax (j) (hj : j ∈ A) (l) (hl : l ∈ A) (hne : l ≠ j) :
      ‖landauSum T (v (j-l)) / (T:ℂ)‖ ≤ C := by
    have hne' : v (j-l) ≠ 0 := fun hv' => hne (sub_eq_zero.mp (hinj _ hv')).symm
    have h' := hb _ (hdiff j hj l hl)
    rw [centeredLandauMode,if_neg hne'] at h'
    have hu := h'.trans (div_le_self hG.le hL)
    have ht' := (norm_add_le _ _).trans (add_le_add hu (norm_mainMode_le (v (j-l))))
    rwa [sub_add_cancel] at ht'
  have hlower := fejer_lower_sets S A (by
      intro k hk
      apply mem_latticeCube
      push_cast; linarith [norm_le_of_mem_latticeCube hk,Nat.cast_nonneg (α:=ℝ) h])
    (by
      intro k hk l hl
      apply mem_latticeCube
      push_cast
      linarith [norm_add_le k l,norm_le_of_mem_latticeCube hk,norm_le_of_mem_latticeCube hl])
  have hbase : (A.card:ℝ) * ((N*L)^2 + (A.card:ℝ)*(C^2+D^2)) ≤
      (S.card:ℝ) * (F * Z / 10) := by
    rw [mul_pow N L]
    refine (mul_le_mul hac (add_le_add (mul_le_mul_of_nonneg_left hZ (sq_nonneg N))
      (mul_le_mul_of_nonneg_right hc5 (by positivity))) (by positivity) (by positivity)).trans_eq ?_
    unfold F
    ring
  have hbox := fejer_box_control v hM hv ht ha (hcount T 0 hT) hs hr0 hrad S A
    (lt_of_lt_of_le (by positivity) hsub) hdiff hax hlower hbase
  rw [show 10 * (F * Z / 10) = F * Z by ring] at hbox

  constructor
  · have hsq k (hk : k ∈ S) : ‖signedMode T (v k)‖^2 ≤
        2 * ((G/L)^2 + ‖reflectedMode T (v k)‖^2) := by
      apply sq_triangle
      rw [signedMode_eq_landau_sub]
      exact (norm_sub_le _ _).trans (add_le_add
        (hb _ ((norm_le_of_mem_latticeCube hk).trans (by change r ≤ 4*r; linarith))) le_rfl)
    have hc := (hbox 0).2 (by rw [norm_zero]; positivity)
    simp only [zero_add] at hc
    have hscale : (G/L)^2 ≤ G^2 * L^2 / H^4 * r^2 := by
      have hu : H^4 ≤ L^4 * r^2 := (pow_le_pow_left₀ hH0.le hH 4).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr))
      field_simp
      exact hu
    refine (Finset.sum_le_sum hsq).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul hc3 hscale (by positivity) (by positivity)) hc) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    change 2 * (3^d * r^d * (G^2 * L^2 / H^4 * r^2) + F * Z * (r/H)^4) ≤
      K * L^2 / H^4 * r^(d+2)
    unfold Z K
    rw [pow_add]
    field_simp
    nlinarith only [sq_nonneg c]
  · intro x
    have hsq k : ‖signedMode T (v (x+k))‖^2 ≤
        2 * (c^2 + ‖rawMode T (v (x+k))‖^2) :=
      sq_triangle _ _ ((norm_signedMode_le_raw _ _).trans_eq (add_comm ..))
    refine (Finset.sum_le_sum (fun k _ => hsq k)).trans ?_
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    have h1 : (S.card:ℝ)*c^2 ≤ (S.card:ℝ)*c^2*(L^2/r^2) :=
      le_mul_of_one_le_right (by positivity)
        ((one_le_div (by positivity)).mpr (pow_le_pow_left₀ hr0.le hrL 2))
    have hz' : Z ≤ L^2 / r^2 * (S.card:ℝ) :=
      mul_le_mul_of_nonneg_left hsub (by positivity)
    have h2 := (hbox x).1.trans (mul_le_mul_of_nonneg_left hz' hF.le)
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    change 2 * _ ≤ K * L^2 / r^2 * (S.card:ℝ)
    have hk : 2 * (F + c^2) ≤ K := by
      unfold K; linarith [show 0 ≤ (3:ℝ)^d * G^2 by positivity]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk (sq_nonneg L)) (sq_nonneg r)) (Nat.cast_nonneg _))

def cubeFactor (d : ℕ) (s e : ℝ) :=
  2 * 2^((d : ℝ)+e) + 2^((d : ℝ)+2*s) * slackMass d s (e/2) * 6^(e+2)

theorem CubeControl.dual {T H K s e : ℝ} {v : Mode d →+ ℝ}
    (h : CubeControl T v H K) (hH : 6 ≤ H) (hK : 0 < K)
    (he : 0 < e) (he' : e ≤ 1) (hes : e < 2*s) (t : Finset (Mode d)) :
    (∑ k ∈ t, ‖signedMode T (v k)‖^2 / (1 + ‖k‖)^((d : ℝ)+2*s)) ≤
      cubeFactor d s e * K * ((Real.log T)^2 / H^(e+2)) := by
  classical
  let u := ⌊H/3⌋₊
  let r := (u:ℝ)
  let L := Real.log T
  let p := fun k : Mode d => ‖k‖ ≤ 2*r
  let f := fun k => ‖signedMode T (v k)‖^2
  have hf (k) : 0 ≤ f k := sq_nonneg _
  have hu : 1 ≤ u := Nat.le_floor (by norm_num; linarith)
  have hr : 1 ≤ r := by dsimp [r]; exact_mod_cast hu
  have hr0 := zero_lt_one.trans_le hr
  have hH0 : 0 < H := by linarith
  have hrH : r ≤ H / 3 := Nat.floor_le (by positivity)
  have hHr : H ≤ 6*r := by
    have hx : H/3 < r+1 := Nat.lt_floor_add_one _
    linarith
  have head := dyadic_head_power (by positivity : 0 ≤ (d : ℝ)+e)
    (by linarith : 1 ≤ 2-e) (by positivity : 0 ≤ K * L^2 / H^4)
    (by linarith : 1 ≤ H) f hf (by
      intro R hR hRH w hw
      have hr' := zero_lt_one.trans_le hR
      have hfloor := Nat.floor_le hr'.le
      have hsub : w ⊆ latticeCube d ⌊R⌋₊ := by
        intro k hk
        apply Fintype.mem_piFinset.mpr
        intro i
        have h' := (norm_le_pi_norm k i).trans (hw k hk)
        rw [Int.norm_eq_abs] at h'
        have ha : (k i).natAbs ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using h')
        apply Finset.mem_Icc.mpr
        omega
      have hc := (h ⌊R⌋₊ (Nat.le_floor (by simpa using hR)) (hfloor.trans hRH)).1
      refine ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hf k)).trans
        hc).trans ?_
      have hpow : R^((d : ℝ)+e) * R^(2-e) = R^(d+2) := by
        rw [← Real.rpow_add hr',show (d : ℝ)+e+(2-e) = ((d+2:ℕ):ℝ) by push_cast; ring,
          Real.rpow_natCast]
      rw [mul_assoc (K * L^2 / H^4),hpow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfloor _)
        (by positivity))
    (t.filter p) (fun k hk => by
      have hh : ‖k‖ ≤ 2*r := (Finset.mem_filter.mp hk).2
      linarith)
  have hlow : (∑ k ∈ t.filter p, f k / (1 + ‖k‖)^((d : ℝ)+2*s)) ≤
      2 * 2^((d : ℝ)+e) * K * (L^2 / H^(e+2)) := by
    refine le_trans (Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_left (hf k)
      (by positivity) (Real.rpow_le_rpow_of_exponent_le (by simp : 1 ≤ 1 + ‖k‖)
        (add_le_add_right hes.le (d : ℝ)))) (head.trans_eq ?_)
    rw [Real.rpow_sub hH0,Real.rpow_add hH0,Real.rpow_two]
    field_simp
  have htail := fractional_block_tail hu (latticeCube d u)
    ⟨0,mem_latticeCube _ (by simp)⟩ (fun _ hk => norm_le_of_mem_latticeCube hk)
    f hf (by positivity : 0 ≤ e/2) (by linarith : e/2 < s)
    (h u hu (hrH.trans (by linarith))).2 (t.filter (fun k => ¬p k))
    (fun k hk => lt_of_not_ge (Finset.mem_filter.mp hk).2)
  let M := slackMass d s (e/2)
  have hm : 0 ≤ M := slack_nonneg ..
  have hhigh : (∑ k ∈ t.filter (fun k => ¬p k), f k / (1 + ‖k‖)^((d : ℝ)+2*s)) ≤
      2^((d : ℝ)+2*s) * M * 6^(e+2) * K * (L^2 / H^(e+2)) := by
    have hsq : (r^(e/2))^2 = r^e := by
      rw [← Real.rpow_two, ← Real.rpow_mul hr0.le,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have hpow := Real.rpow_le_rpow hH0.le hHr (by positivity : 0 ≤ e+2)
    rw [Real.mul_rpow (by norm_num) hr0.le] at hpow
    refine htail.trans ?_
    change 2^((d : ℝ)+2*s) * (K * L^2 / r^2 * (M / (r^(e/2))^2)) ≤ _
    rw [hsq]
    let D := (2:ℝ)^((d : ℝ)+2*s) * M * K * L^2
    calc
      _ = D / r^(e+2) := by
        dsimp only [D]
        rw [Real.rpow_add hr0,Real.rpow_two]
        field_simp
      _ ≤ D * 6^(e+2) / H^(e+2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact (mul_le_mul_of_nonneg_left hpow (by dsimp [D]; positivity)).trans_eq
          (mul_assoc ..).symm
      _ = _ := by dsimp only [D]; ring
  rw [← Finset.sum_filter_add_sum_filter_not t p]
  exact (add_le_add hlow hhigh).trans_eq (by dsimp only [cubeFactor,M,L]; ring)

/-- The parameter e here is an auxiliary exponent below 2s. -/
theorem independent_fejer_rate (hd : 2 ≤ d) (p : Fin d → ℕ)
    (hp : ∀ j, 0 < p j) (hinj : ∀ k, primeHom p k = 0 → k = 0)
    {s e : ℝ} (he : 0 < e) (he' : e ≤ 1) (hes : e < 2*s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ,
      Summable (sobolevDensity s a) →
      ‖signedError T (primeHom p) a‖ ≤ Real.sqrt (∑' k, sobolevDensity s a k) *
        Real.sqrt (C * fejerRate (baseSize p) (e+1) 0 T) := by
  obtain ⟨K,hK,hh⟩ := eventually_cube_control hd p hp hinj
  have hF : 0 < cubeFactor d s e := by
    have := slack_nonneg d s (e/2)
    unfold cubeFactor
    positivity
  refine ⟨cubeFactor d s e * K,by positivity,?_⟩
  filter_upwards [hh,(lineRadius_tendsto (baseSize_one p hp)).eventually_ge_atTop 6,
    eventually_gt_atTop (0:ℝ)] with T h hH hT a ha
  have ha' : Summable (fun k => ‖a k‖) := by
    simpa using summable_sobolev_moment (by linarith : (0:ℝ)<s) ha
  rw [signedError_eq_tsum hT (primeHom p) a ha']
  refine (tsum_of_norm_bounded (summable_signed_residual _ _ ha' hT).hasSum
    (fun k => (norm_mul _ _).le)).trans ?_
  apply Real.tsum_le_of_sum_le (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro t
  have hq := h.dual hH hK he he' hes t
  unfold fejerRate
  rw [show e+1+1=e+2 by ring, mul_zero,Real.rpow_zero,mul_one]
  exact (weighted_finset_bound t (fun k => ‖a k‖) (fun k => ‖signedMode T (primeHom p k)‖)
    (fun k => (1 + ‖k‖)^((d : ℝ)+2*s)) (fun _ => by positivity) (fun _ _ => by positivity)).trans
    (mul_le_mul (Real.sqrt_le_sqrt (ha.sum_le_tsum t (fun k _ => by positivity))) (Real.sqrt_le_sqrt hq)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem independent_fejer_unit_ball (hd : 2 ≤ d) (p : Fin d → ℕ)
    (hp : ∀ j, 0 < p j) (hinj : ∀ k, primeHom p k = 0 → k = 0)
    {s : ℝ} (hs : 0 < s) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ a : Mode d → ℂ,
      Summable (sobolevDensity s a) → (∑' k, sobolevDensity s a k) ≤ 1 →
      ‖signedError T (primeHom p) a‖ < ε := by
  have he : 0 < min 1 s := lt_min zero_lt_one hs
  obtain ⟨C,_,h⟩ := independent_fejer_rate hd p hp hinj he (min_le_left ..)
    ((min_le_right ..).trans_lt (by linarith : s < 2*s))
  have ht := ((fejerRate_zero (baseSize_one p hp) (by linarith : 1 ≤ min 1 s + 1)
    (le_refl 0) (Or.inl (by linarith))).const_mul C).sqrt
  rw [mul_zero,Real.sqrt_zero] at ht
  intro ε hε
  filter_upwards [h,ht.eventually_lt_const hε] with T hT hεT a ha ha'
  exact lt_of_le_of_lt ((hT a ha).trans
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt ha'))) hεT

theorem distinct_prime_fejer_limit (hd : 2 ≤ d) (p : Fin d → ℕ)
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p)
    {s : ℝ} (hs : 0 < s) (a : Mode d → ℂ) (ha : Summable (sobolevDensity s a)) :
    Tendsto (fun T : ℝ => ActualZeroOrdinate.sum T (fun ρ =>
      centeredOrbitTest a (primeHom p) ρ.im) / (T : ℂ))
      atTop (𝓝 (∑' k, a k * mainMode (primeHom p k))) := by
  have hp' (j) := (hp j).pos
  have he : 0 < min 1 s := lt_min zero_lt_one hs
  obtain ⟨C,_,h⟩ := independent_fejer_rate hd p hp'
    (fun k => (primeHom_eq_zero_iff p hp hinj k).mp) he (min_le_left ..)
    ((min_le_right ..).trans_lt (by linarith : s < 2*s))
  have ht := ((fejerRate_zero (baseSize_one p hp') (by linarith : 1 ≤ min 1 s + 1)
    (le_refl 0) (Or.inl (by linarith))).const_mul C).sqrt
  rw [mul_zero,Real.sqrt_zero] at ht
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm' (h.mono fun _ hT => hT a ha)
  simpa only [mul_zero] using ht.const_mul (Real.sqrt (∑' k, sobolevDensity s a k))

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.independent_fejer_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms independent_fejer_rate

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.independent_fejer_unit_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms independent_fejer_unit_ball

/-- info: 'RiemannResearch.Analysis.GeneralFrequencyFMZ.distinct_prime_fejer_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms distinct_prime_fejer_limit

end RiemannResearch.Analysis.GeneralFrequencyFMZ
