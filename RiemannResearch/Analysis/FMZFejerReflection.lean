import RiemannResearch.Analysis.ReflectedFourierBessel
import RiemannResearch.Analysis.FMZOrdinateBlock
import RiemannResearch.Analysis.FMZAdaptiveMark
import RiemannResearch.Analysis.FMZPrimeAdaptiveRate
import RiemannResearch.Analysis.ActualSelbergCriticalExponentialMoment
import RiemannResearch.Analysis.ActualZeroCountUpper
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.FiniteFourierModulation
import RiemannResearch.Analysis.FMZRealBandContour
import RiemannResearch.Analysis.FMZRealAxisTail
import RiemannResearch.Analysis.FMZPrimeAxisBlock
import RiemannResearch.Analysis.FMZPrimeQuantitativeEndpoint
import RiemannResearch.Analysis.FMZCriticalSobolev
import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.FourierBoxTranslation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Horizontal reflection inside a Fejér difference sum

Source: user-provided endpoint question and translated-line strategy, 17 December 2026.
The Taylor expansion is applied on the same ordered pairs of shifts as the raw
energy. The small part of each Taylor mark is a contraction for this energy.
The large part costs bounded total variation by the fixed-tilt density estimate.
Absorption at the center yields a line of length comparable to log T / log log T.
-/

noncomputable section
open Filter Zeta23 RiemannResearch.Fourier
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open ActualZeroOrdinate FMZCriticalSobolev FMZQuantitativeEndpoint
open ActualMontgomeryExceptionalPairs ZeroOrdinate
variable {d : ℕ}

/-- Tilt small enough that every Taylor mark is a bounded multiplier
plus a remainder of uniformly bounded height-normalized total variation. -/
def fejerTilt (T : ℝ) := effectiveHeight T / 64

def taylorMark (T : ℝ) (n : ℕ) (c : Copies T) : ℂ :=
  (((fejerTilt T * (c.1.1.re - 1/2) : ℝ) : ℂ) ^ n / (Nat.factorial n : ℂ))

theorem eventually_taylorMark_split :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, ∃ z : Copies T → ℂ,
      (∀ c, ‖z c‖ ≤ 1) ∧ (∑ c, ‖taylorMark T n c - z c‖) ≤ D * T := by
  have hd : UniformLogLossDensity (4 / 3) (1 + (2 : ℝ)) := by
    norm_num
    exact ingham_tangent_density_log_loss
  obtain ⟨K,hK,he⟩ := exponential_moment_of_logLoss hd (b:=1/8)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨A,hA,hcnt⟩ := exists_count_le_height_log
  refine ⟨A * (K+1), by positivity, ?_⟩
  filter_upwards [he, eventually_ge_atTop (9:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_effectiveHeight_scale]
    with T hm hT hL hfac n
  let L := Real.log T
  let a := fejerTilt T
  let x := fun c : Copies T => (1/8:ℝ) * mark T c
  let N : ℝ := Ncount 0 T
  have ht : 0 < T := by linarith
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hg := hfac.1
  have ha : 0 < a := by
    have hg' := zero_lt_one.trans_le hg
    dsimp [a,fejerTilt,effectiveHeight]
    exact div_pos (div_pos hl hg') (by norm_num)
  have hm' : (∑ c : Copies T, Real.exp (x c)) ≤ N * (K * L^2) := by
    by_cases hzero : Ncount 0 T = 0
    · have : IsEmpty (Copies T) := Fintype.card_eq_zero_iff.mp ((card_copies T).trans hzero)
      simp [N,hzero]
    · have hn : 0 < N := by dsimp [N]; exact_mod_cast Nat.pos_of_ne_zero hzero
      rw [← Finset.mul_sum, Real.rpow_two] at hm
      have h := mul_le_mul_of_nonneg_left hm hn.le
      change N * (N⁻¹ * (∑ i, Real.exp (x i))) ≤ _ at h
      rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at h
  let y := fun c : Copies T => a * |c.1.1.re - 1/2|
  let z := fun c => if y c ≤ 1 then taylorMark T n c else 0
  have hn (c) : ‖taylorMark T n c‖ = y c ^ n / (n.factorial : ℝ) := by
    change ‖(((a * (c.1.1.re - 1/2) : ℝ) : ℂ) ^ n / (Nat.factorial n : ℂ))‖ = _
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos ha]
    simp [y]
  have hy c : 0 ≤ y c := mul_nonneg ha.le (abs_nonneg _)
  refine ⟨z, ?_, ?_⟩
  · intro c
    dsimp only [z]
    split_ifs with h
    · rw [hn]
      exact (div_le_one (by positivity : (0:ℝ) < n.factorial)).2
        ((pow_le_one₀ (hy c) h).trans (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)))
    · simp
  have hu (c) : ‖taylorMark T n c - z c‖ ≤ Real.exp (x c) / L^3 := by
    dsimp only [z]
    split_ifs with h
    · rw [sub_self,norm_zero]; positivity
    rw [sub_zero,hn]
    have hx : x c = 8 * horizontalLoss T * y c := by
      unfold x mark copyDisplacement y a fejerTilt
      rw [← hfac.2]
      ring
    have hxy : y c + 3 * Real.log L ≤ x c := by
      rw [hx]
      have he : horizontalLoss T = 1 + Real.log L := rfl
      nlinarith only [he, hg, le_of_not_ge h, mul_nonneg (sub_nonneg.mpr hg)
        (sub_nonneg.mpr (le_of_not_ge h))]
    refine (Real.pow_div_factorial_le_exp _ (hy c) n).trans ((le_div_iff₀ (by positivity)).2 ?_)
    have hs := Real.exp_le_exp.mpr hxy
    rwa [Real.exp_add, show (3:ℝ) * Real.log L = (3:ℕ) * Real.log L by norm_num,
      Real.exp_nat_mul, Real.exp_log hl] at hs
  refine (Finset.sum_le_sum (fun c _ => hu c)).trans ?_
  rw [← Finset.sum_div]
  have hc : N ≤ A * T * L := hcnt T hT
  refine (div_le_div_of_nonneg_right (hm'.trans
    (mul_le_mul_of_nonneg_right hc (by positivity))) (by positivity)).trans ?_
  field_simp
  nlinarith [mul_pos hA ht]


def reflectedMode (T u : ℝ) := (landauSum T u - ordinateSum T u) / (T : ℂ)

/-- Use the same difference energy on both sides. No enlargement of
the central set occurs, which permits absorption at the center. -/
theorem reflected_difference_energy {T D q : ℝ} (hT : 0 < T)
    (ha : 0 < fejerTilt T) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hs : ∀ n : ℕ, ∃ z : Copies T → ℂ,
      (∀ c, ‖z c‖ ≤ 1) ∧ (∑ c, ‖taylorMark T n c - z c‖) ≤ D * T)
    (v : Mode d →+ ℝ) (A : Finset (Mode d)) (x : Mode d)
    (hu : ∀ j ∈ A, ∀ l ∈ A, |v (x + (j-l))| ≤ q * fejerTilt T) :
    (∑ j ∈ A, ∑ l ∈ A, ‖reflectedMode T (v (x + (j-l)))‖ ^ 2) ≤
      4 * q^4 * (2 * ((∑ j ∈ A, ∑ l ∈ A, ‖rawMode T (v (j-l))‖ ^ 2) +
        (A.card:ℝ)^2 * D^2)) := by
  classical
  let S := A ×ˢ A
  let u := fun i : S => v (x + (i.val.1 - i.val.2))
  let t := fun c : Copies T => c.1.1.im
  let δ := fun c : Copies T => c.1.1.re - 1/2
  let F := fun (i : S) (c : Copies T) => phase (u i) (t c) / (T:ℂ)
  let P := fun (c : Copies T) (j : Mode d) => phase (v j) (t c)
  let E := ∑ j ∈ A, ∑ l ∈ A, ‖rawMode T (v (j-l))‖ ^ 2
  have hE : 0 ≤ E := by unfold E; positivity
  have hph (a b r : ℝ) : phase (a+b) r = phase a r * phase b r := by
    simp [phase,add_mul,Complex.exp_add]
  have hdiff (j l : Mode d) c :
      P c j * star (P c l) = phase (v (j-l)) (t c) := by
    rw [map_sub, sub_eq_add_neg, hph, phase_neg]
  have hplain : differenceEnergy Finset.univ A P (fun _ => 1) / T^2 = E := by
    simp only [differenceEnergy,one_mul,hdiff,E,rawMode,ordinateSum,sum_eq_copies,
      norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT,t]
    simp only [Finset.sum_div]
  have hco (f : Mode d → Mode d → ℝ) :
      (∑ i : S, f i.val.1 i.val.2) = ∑ j ∈ A, ∑ l ∈ A, f j l := by
    rw [Finset.sum_coe_sort S (fun p => f p.1 p.2), Finset.sum_product]
  have hmod (z : Copies T → ℂ) (hz : ∀ c, ‖z c‖ ≤ 1) :
      (∑ i : S, ‖∑ c, F i c * z c‖ ^ 2) ≤ E := by
    let b := fun c => phase (v x) (t c) * z c
    have hb (c) : ‖b c‖ ≤ 1 := by simpa [b,norm_mul] using hz c
    have h := differenceEnergy_modulation_le Finset.univ A P b (fun c _ => hb c)
    refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right h (sq_nonneg T)).trans_eq hplain)
    unfold F u
    rw [hco (fun j l => ‖∑ c, phase (v (x+(j-l))) (t c) / (T:ℂ) * z c‖ ^ 2)]
    unfold differenceEnergy
    simp only [Finset.sum_div, hdiff]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    have hn (z : ℂ) : ‖z‖ / T = ‖z / (T:ℂ)‖ := by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT]
    rw [← div_pow, hn]
    congr 2
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro c _
    rw [map_add,hph]
    dsimp only [b]
    ring
  have hmass (n : ℕ) :
      (∑ i : S, ‖∑ c, F i c * taylorMark T n c‖ ^ 2) ≤
        2 * (E + (A.card:ℝ)^2 * D^2) := by
    obtain ⟨z,hz,ht⟩ := hs n
    have hrow (i : S) : ‖∑ c, F i c * taylorMark T n c‖ ^ 2 ≤
        2 * (‖∑ c, F i c * z c‖ ^ 2 + D^2) := by
      have htail : ‖(∑ c, F i c * taylorMark T n c) - ∑ c, F i c * z c‖ ≤ D := by
        rw [← Finset.sum_sub_distrib]
        refine (_root_.norm_sum_le _ _).trans ?_
        simp only [← mul_sub, norm_mul,F,norm_div,phase_norm,Complex.norm_real,Real.norm_eq_abs,
          abs_of_pos hT, one_div, ← Finset.mul_sum]
        exact (inv_mul_le_iff₀ hT).mpr (ht.trans_eq (mul_comm ..))
      have hle : ‖∑ c, F i c * taylorMark T n c‖ ≤ D + ‖∑ c, F i c * z c‖ :=
        (le_trans (le_of_eq (congrArg norm (sub_add_cancel _ _).symm))
          ((norm_add_le _ _).trans (add_le_add htail le_rfl)))
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hle 2,
        sq_nonneg (D - ‖∑ c, F i c * z c‖)]
    refine (Finset.sum_le_sum (fun i _ => hrow i)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_coe, Finset.card_product, Nat.cast_mul, ← sq]
    exact mul_le_mul_of_nonneg_left (add_le_add (hmod z hz) le_rfl) (by norm_num)
  have huu (i : S) : |u i| ≤ q * fejerTilt T := by
    obtain ⟨hj,hl⟩ := Finset.mem_product.mp i.property
    exact hu _ hj _ hl
  have h := reflected_fourier_of_moments F u δ ha hq hq' huu
    (by positivity : 0 ≤ 2 * (E + (A.card:ℝ)^2 * D^2)) hmass
  have heq (i : S) : ∑ c, F i c * ((Real.cosh (u i * δ c) : ℂ) - 1) =
      reflectedMode T (u i) := by
    rw [reflectedMode, landauSum_eq_cosh, ordinateSum, sum_eq_copies, sum_eq_copies,
      ← Finset.sum_sub_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro c _
    dsimp only [F,t,δ]
    ring
  simp only [heq,u] at h
  rw [hco (fun j l => ‖reflectedMode T (v (x+(j-l)))‖ ^ 2)] at h
  exact h


/-- Two square estimates with one constant. The first allows arbitrary
translations. In the second, the reflected part gains four radius powers. -/
def LineControl (T : ℝ) (v : Mode d →+ ℝ) (i : Fin d) (H B : ℝ) : Prop :=
  ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ H → ∀ x : Mode d,
    (∑ j ∈ lineSegment (axisLine i) h, ‖rawMode T (v (x+j))‖^2) ≤ B ∧
    (‖x‖ ≤ 3 * (h:ℝ) →
      (∑ j ∈ lineSegment (axisLine i) h, ‖reflectedMode T (v (x+j))‖^2) ≤
        B * ((h:ℝ) / H)^4)

theorem fejer_lower_sets (C A : Finset (Mode d)) (hC : C ⊆ A)
    (hadd : ∀ k ∈ C, ∀ l ∈ C, k+l ∈ A) (f : Mode d → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (C.card : ℝ) * (∑ k ∈ C, f k) ≤ ∑ j ∈ A, ∑ l ∈ A, f (j-l) := by
  rw [Finset.sum_comm (s := A) (t := A)]
  calc
    _ = ∑ l ∈ C, ∑ k ∈ C, f ((k+l)-l) := by simp
    _ ≤ ∑ l ∈ C, ∑ j ∈ A, f (j-l) := Finset.sum_le_sum fun l hl =>
      sum_add_le_of_mapsTo C A (fun j => f (j-l)) (fun _ => hf _) l (fun k hk => hadd k hk l hl)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hC fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => hf _

private theorem fejer_lower (i : Fin d) (h : ℕ) (f : Mode d → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ((lineSegment (axisLine i) h).card:ℝ) * (∑ k ∈ lineSegment (axisLine i) h, f k) ≤
      ∑ j ∈ lineSegment (axisLine i) (2*h), ∑ l ∈ lineSegment (axisLine i) (2*h), f (j-l) := by
  let C := lineSegment (axisLine i) h
  let A := lineSegment (axisLine i) (2*h)
  have hC : C ⊆ A := by
    intro j hj
    obtain ⟨b,hl,hu,rfl⟩ := mem_lineSegment.mp hj
    exact mem_lineSegment.mpr ⟨b,by omega,by omega,rfl⟩
  have hadd (k) (hk : k ∈ C) (l) (hl : l ∈ C) : k+l ∈ A := by
    obtain ⟨b,hb,hb',rfl⟩ := mem_lineSegment.mp hk
    obtain ⟨a,ha,ha',rfl⟩ := mem_lineSegment.mp hl
    exact mem_lineSegment.mpr ⟨b+a,by omega,by omega,map_add ..⟩
  exact fejer_lower_sets C A hC hadd f hf

def lineRadius (M T : ℝ) := fejerTilt T / (32 * M)

/- Same-set absorption for a general difference set. W includes both
the diagonal count and the exceptional part of every Taylor mark. -/
set_option maxHeartbeats 800000 in
theorem fejer_box_control {M T N D C r B : ℝ} (v : Mode d →+ ℝ)
    (hM : 1 ≤ M) (hv : ∀ k, |v k| ≤ M * ‖k‖)
    (hT : 0 < T) (ha : 0 < fejerTilt T)
    (hc : ‖rawMode T 0‖ ≤ N * Real.log T)
    (hs : ∀ n : ℕ, ∃ z : Copies T → ℂ,
      (∀ c, ‖z c‖ ≤ 1) ∧ (∑ c, ‖taylorMark T n c - z c‖) ≤ D * T)
    (hr0 : 0 < r) (hr : r ≤ lineRadius M T)
    (S A : Finset (Mode d)) (hb0 : 0 < (S.card : ℝ))
    (hjl : ∀ j ∈ A, ∀ l ∈ A, ‖j-l‖ ≤ 4*r)
    (hax : ∀ j ∈ A, ∀ l ∈ A, l ≠ j → ‖landauSum T (v (j-l)) / (T:ℂ)‖ ≤ C)
    (hlower : ∀ f : Mode d → ℝ, (∀ k, 0 ≤ f k) →
      (S.card:ℝ) * (∑ k ∈ S, f k) ≤ ∑ j ∈ A, ∑ l ∈ A, f (j-l))
    (hbase : (A.card:ℝ) * ((N * Real.log T)^2 + (A.card:ℝ)*(C^2+D^2)) ≤
      (S.card:ℝ) * B) (x : Mode d) :
    (∑ j ∈ S, ‖rawMode T (v (x+j))‖^2) ≤ 10 * B ∧
    (‖x‖ ≤ 3*r → (∑ j ∈ S, ‖reflectedMode T (v (x+j))‖^2) ≤
      10 * B * (r / lineRadius M T)^4) := by
  classical
  let H := lineRadius M T
  let L := Real.log T
  let m := (A.card : ℝ)
  let b := (S.card:ℝ)
  let W := m * ((N*L)^2 + m*(C^2 + D^2))
  let E := ∑ j ∈ A, ∑ l ∈ A, ‖rawMode T (v (j-l))‖^2
  let F := fun y => ∑ j ∈ A, ∑ l ∈ A, ‖reflectedMode T (v (y+(j-l)))‖^2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hW : 0 ≤ W := by dsimp [W,m]; positivity
  have hM0 := zero_lt_one.trans_le hM
  have hH0 : 0 < H := hr0.trans_le hr
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  change W ≤ b * B at hbase
  let q := r / H / 4
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1/4 := by
    unfold q; linarith [(div_le_one hH0).2 (show r ≤ H from hr)]
  have hF (y) (hy : ‖y‖ ≤ 3*r) : F y ≤ 4*q^4*(2*(E + m^2*D^2)) := by
    apply reflected_difference_energy hT ha hq (by linarith) hs v A y
    intro j jh l lh
    have hqa : q * fejerTilt T = 8 * M * r := by
      unfold q H lineRadius; field_simp; ring
    rw [hqa]
    exact (hv _).trans ((mul_le_mul_of_nonneg_left (by
      linarith [norm_add_le y (j-l),hjl j jh l lh] : ‖y+(j-l)‖ ≤ 8*r) hM0.le).trans_eq (by ring))
  have hcentral : E ≤ 2 * (m*(N*L)^2 + m^2*C^2 + F 0) := by
    have hh' (j) (hj : j ∈ A) (l) (hl : l ∈ A) :
        ‖rawMode T (v (j-l))‖^2 ≤
          2 * ((if l=j then (N*L)^2 else 0) + C^2 + ‖reflectedMode T (v (0+(j-l)))‖^2) := by
      by_cases he : l = j
      · subst l
        simp only [sub_self,map_zero,if_true,zero_add]
        have hh0 := pow_le_pow_left₀ (norm_nonneg _) hc 2
        change ‖rawMode T 0‖ ^ 2 ≤ (N*L)^2 at hh0
        nlinarith only [hh0,sq_nonneg C,sq_nonneg (N*L),sq_nonneg ‖reflectedMode T 0‖]
      rw [if_neg he,zero_add,zero_add]
      have hland := hax j hj l hl he
      let u := v (j-l)
      have heq : rawMode T u = landauSum T u / (T:ℂ) - reflectedMode T u := by
        unfold rawMode reflectedMode; ring
      have hz := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add hland (le_refl ‖reflectedMode T u‖))) 2
      change ‖rawMode T u‖^2 ≤ 2 * (C^2 + ‖reflectedMode T u‖^2)
      rw [heq]
      nlinarith only [hz, sq_nonneg (C - ‖reflectedMode T u‖)]
    refine (Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (hh' j hj))).trans ?_
    simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_const,
      nsmul_eq_mul,F,m]
    have he : (∑ j ∈ A, if j ∈ A then (N*L)^2 else 0) = ∑ _j ∈ A, (N*L)^2 :=
      Finset.sum_congr rfl fun j hj => if_pos hj
    rw [he]
    rw [Finset.sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)
  have hsmall := (hF 0 (by rw [norm_zero]; positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hq' 4)
      (by norm_num : (0:ℝ) ≤ 4)) (by positivity))
  have hE' : E ≤ 4*W := by
    dsimp only [W]; nlinarith only [hcentral,hsmall,hE,mul_nonneg hm0 (sq_nonneg (N*L)),
      sq_nonneg (m*C),sq_nonneg (m*D)]
  constructor
  · apply (mul_le_mul_iff_right₀ hb0).mp
    have h := hlower (fun k => ‖rawMode T (v (x+k))‖ ^ 2) (fun k => sq_nonneg _)
    exact (h.trans (actual_difference_shift_le hT v A x)).trans (hE'.trans (by
      change 4 * W ≤ b * (10 * B)
      nlinarith only [hbase,hW]))
  · intro hx
    have hD : m^2 * D^2 ≤ W := by
      dsimp only [W]; nlinarith only [mul_nonneg hm0 (sq_nonneg (N*L)), sq_nonneg (m*C)]
    apply (mul_le_mul_iff_right₀ hb0).mp
    have hlower := hlower (fun k => ‖reflectedMode T (v (x+k))‖ ^ 2)
      (fun k => sq_nonneg _)
    refine (hlower.trans (hF x hx)).trans ?_
    change 4*q^4*(2*(E+m^2*D^2)) ≤ b * (10 * B * (r/H)^4)
    dsimp only [q]
    rw [div_pow (r/H)]
    nlinarith only [mul_le_mul_of_nonneg_right hE' (pow_nonneg (div_nonneg hr0.le hH0.le) 4),
      mul_le_mul_of_nonneg_right hD (pow_nonneg (div_nonneg hr0.le hH0.le) 4),
      mul_le_mul_of_nonneg_right hbase (pow_nonneg (div_nonneg hr0.le hH0.le) 4),
      mul_nonneg hW (pow_nonneg (div_nonneg hr0.le hH0.le) 4)]

set_option maxHeartbeats 800000 in
theorem fejer_line_control {M T N D C : ℝ} (v : Mode d →+ ℝ) (i : Fin d)
    (hM : 1 ≤ M) (hv : ∀ k, |v k| ≤ M * ‖k‖)
    (hT : 0 < T) (hL : 1 ≤ Real.log T) (ha : 0 < fejerTilt T)
    (hH : lineRadius M T ≤ Real.log T)
    (hc : ‖rawMode T 0‖ ≤ N * Real.log T)
    (hs : ∀ n : ℕ, ∃ z : Copies T → ℂ,
      (∀ c, ‖z c‖ ≤ 1) ∧ (∑ c, ‖taylorMark T n c - z c‖) ≤ D * T)
    (hax : ∀ k, ‖k‖ ≤ 4 * lineRadius M T → k ≠ 0 →
      (∃ n : ℤ, axisLine i n = k) → ‖landauSum T (v k) / (T:ℂ)‖ ≤ C) :
    LineControl T v i (lineRadius M T)
      ((20 * (N^2 + 5 * (C^2 + D^2))) * (Real.log T)^2) := by
  classical
  intro h hh hr x
  let L := Real.log T
  let r := (h:ℝ)
  let A := lineSegment (axisLine i) (2*h)
  let m := (A.card : ℝ)
  let b := ((lineSegment (axisLine i) h).card:ℝ)
  let W := m * ((N*L)^2 + m*(C^2 + D^2))
  have hr1 : 1 ≤ r := by dsimp only [r]; exact_mod_cast hh
  have hm : m = 4*r+1 := by
    dsimp [m,A,r]; rw [card_lineSegment _ (axisLine_injective i)]; push_cast; ring
  have hb : b = 2*r+1 := by
    dsimp [b,r]; rw [card_lineSegment _ (axisLine_injective i)]; push_cast; ring
  have hb0 : 0 < b := by rw [hb]; positivity
  have hjl (j) (hj : j ∈ A) (l) (hl : l ∈ A) : ‖j-l‖ ≤ 4*r := by
    have hj' := norm_mem_axisLine i hj
    have hl' := norm_mem_axisLine i hl
    push_cast at hj' hl'
    dsimp only [r]; linarith [norm_sub_le j l]
  have hbase : W ≤ 2*b*((N^2+5*(C^2+D^2))*L^2) := by
    have hL' : 1 ≤ L := hL
    have hmL : m ≤ 5 * L^2 := by
      have h1 : r ≤ L := le_trans hr hH
      nlinarith only [hm,h1,hL',sq_nonneg (L-1)]
    refine (mul_le_mul (show m ≤ 2*b by linarith) (add_le_add (le_refl ((N*L)^2))
      (mul_le_mul_of_nonneg_right hmL (add_nonneg (sq_nonneg C) (sq_nonneg D))))
      (by positivity) (by positivity)).trans_eq ?_
    ring
  let V := (N^2+5*(C^2+D^2))*L^2
  have hax' (j) (hj : j ∈ A) (l) (hl : l ∈ A) (he : l ≠ j) :
      ‖landauSum T (v (j-l)) / (T:ℂ)‖ ≤ C :=
    hax (j-l) ((hjl j hj l hl).trans (mul_le_mul_of_nonneg_left hr (by norm_num)))
      (sub_ne_zero.mpr (Ne.symm he)) (by
        obtain ⟨a,_,_,rfl⟩ := mem_lineSegment.mp hj
        obtain ⟨b',_,_,rfl⟩ := mem_lineSegment.mp hl
        exact ⟨a-b',map_sub ..⟩)
  have hbase' : W ≤ b * (2 * V) := hbase.trans_eq (by unfold V; ring)
  have hf := fejer_box_control v hM hv hT ha hc hs (zero_lt_one.trans_le hr1) hr
    (lineSegment (axisLine i) h) A hb0 hjl hax' (fejer_lower i h) hbase' x
  rwa [show (20 * (N^2 + 5 * (C^2+D^2))) * (Real.log T)^2 = 10 * (2*V) by
    unfold V L; ring]


theorem lineRadius_tendsto {M : ℝ} (hM : 1 ≤ M) :
    Tendsto (lineRadius M) atTop atTop :=
  (effectiveHeight_tendsto_atTop.atTop_div_const (by norm_num : (0:ℝ) < 64)).atTop_div_const
    (mul_pos (by norm_num) (zero_lt_one.trans_le hM))

theorem eventually_line_control (α : Fin d → ℝ) (i : Fin d) (hi : α i ≠ 0)
    {M : ℝ} (hM : 1 ≤ M) (hv : ∀ k, |angularHom α k| ≤ M * ‖k‖) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop,
      LineControl T (angularHom α) i (lineRadius M T) (B * (Real.log T)^2) ∧
      M * lineRadius M T ≤ Real.log T / 8 := by
  obtain ⟨N,hN,hcount⟩ := exists_normalized_ordinate_bound
  obtain ⟨C,hC,hland⟩ := realLandauBand_unconditional
  obtain ⟨D,hD,hsplit⟩ := eventually_taylorMark_split
  let g := |(2*Real.pi) * α i|
  have hg : 0 < g := abs_pos.mpr (mul_ne_zero (by positivity) hi)
  refine ⟨20 * (N^2 + 5*(C^2+D^2)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (9:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_gt_atTop (-4 * Real.log g),
    hland,hsplit,eventually_effectiveHeight_scale] with T hT hL hgT hl hs hscale
  have hM0 := zero_lt_one.trans_le hM
  have hL0 := zero_lt_one.trans_le hL
  have ha : 0 < fejerTilt T :=
    div_pos (div_pos hL0 (zero_lt_one.trans_le hscale.1)) (by norm_num)
  have hH0 : 0 < lineRadius M T := div_pos ha (by positivity)
  have haa : fejerTilt T ≤ Real.log T := by
    have hh : effectiveHeight T ≤ Real.log T := div_le_self hL0.le hscale.1
    unfold fejerTilt; linarith
  have he : M * lineRadius M T = fejerTilt T / 32 := by
    unfold lineRadius; field_simp
  have hH : lineRadius M T ≤ Real.log T := by
    nlinarith only [he,haa,hL0,le_mul_of_one_le_left hH0.le hM]
  refine ⟨fejer_line_control _ _ hM hv (by linarith) hL ha hH (hcount T 0 hT) hs ?_,
    by linarith⟩
  rintro k hk hne ⟨n,rfl⟩
  have hn : n ≠ 0 := by rintro rfl; exact hne (map_zero _)
  let u := angularHom α (axisLine i n)
  have hlow : Real.exp (-(Real.log T) / 4) ≤ |u| := by
    have hsmall : Real.exp (-(Real.log T) / 4) ≤ g := by
      rw [← Real.exp_log hg]
      exact Real.exp_le_exp.mpr (by linarith)
    apply hsmall.trans
    dsimp only [u,g]
    rw [angularHom_axis,abs_mul (n:ℝ)]
    apply le_mul_of_one_le_left (abs_nonneg _)
    have hnabs := abs_pos.mpr hn
    exact_mod_cast (show (1:ℤ) ≤ |n| by omega)
  have hhigh : |u| ≤ Real.log T/8 :=
    (hv _).trans ((mul_le_mul_of_nonneg_left hk hM0.le).trans (by linarith))
  have hpos := hl |u| hlow hhigh
  change ‖landauSum T u / (T:ℂ)‖ ≤ C
  by_cases h : 0 ≤ u
  · simpa only [abs_of_nonneg h] using hpos
  rw [abs_of_neg (lt_of_not_ge h),landauSum_neg,norm_div,norm_star] at hpos
  simpa only [norm_div] using hpos

end RiemannResearch.Analysis.GeneralFrequencyFMZ
