import RiemannResearch.Analysis.PrimeAiryBoxTails
import RiemannResearch.Analysis.PrimeAiryWindows
import RiemannResearch.Analysis.PrimeAirySpecialization
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct propagation of a lattice comparison

The supporting-form property corresponds to KSZ.Model.Evaluates on
single sources, after conjugating by the common centering plane.
See the AI-generated work prompted by Kołodziejek, Sorensen and Zeng
https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/tree/73720f858a73670f0093dbc481926fa3c3893da9/Lean/KSZ
(Evaluate.lean and FiniteSources.lean). We propagate an inequality
through the update, charging the contributions from outside stations
directly. No conditional path probability is used.
-/

open Filter Topology MeasureTheory Set
noncomputable section
namespace RiemannResearch.Analysis.PrimeAiryLattice
open KSZ.Model RiemannResearch.Analysis.PrimeAiryWindows

abbrev Weights := ℤ → ℤ → ℤ → ℤ → ℝ

def logScore (r : Rule) (b : Scales) (γ : ℝ) (ω : Noise) (k i l j : ℤ) :=
  γ * (raw r ω k i l j - (b.mx * ((j-i : ℤ) : ℝ) + b.my * ((l-j-(k-i) : ℤ) : ℝ)))

open scoped Classical in
def weight (r : Rule) (b : Scales) (γ : ℝ) (ω : Noise) : Weights :=
  fun k i l j => if Feasible k i l j then Real.exp (logScore r b γ ω k i l j) else 0

variable {r : Rule} {b : Scales} {γ : ℝ} {ω : Noise}

theorem weight_nn (k i l j : ℤ) : 0 ≤ weight r b γ ω k i l j := by
  unfold weight
  split <;> positivity

theorem weight_self (k i : ℤ) : weight r b γ ω k i k i = 1 := by
  simp [weight, Feasible, logScore, raw, height]

/-- One local support for each single-source evaluation. It works as a
minorant at *all* other single sources, including the cone edges. -/
def Supports (W : Weights) :=
  ∀ (l j k i : ℤ), k ≤ l → ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
    W k i (l+1) j = x * W k i l (j-1) + y * W k i l j ∧
    ∀ h z : ℤ, h ≤ l → x * W h z l (j-1) + y * W h z l j ≤ W h z (l+1) j

theorem propagate {W : Weights} (pc : Supports W) {H : ℤ} (hh : 0 ≤ H)
    (i d : ℤ) {q a : ℝ} (ha : 0 ≤ a) (s : Finset ℤ) (c : ℤ → ℝ) (hc : ∀ z, 0 ≤ c z)
    (start : ∀ j, q * W 0 i H j ≤ a * W 0 d H j + ∑ z ∈ s, c z * W H z H j)
    (T : ℤ) (ht : H ≤ T) :
    ∀ j, q * W 0 i T j ≤ a * W 0 d T j + ∑ z ∈ s, c z * W H z T j := by
  induction T, ht using Int.le_induction with
  | base => exact start
  | succ l hl ih =>
    intro j
    obtain ⟨x,y,hx,hy,eq,minor⟩ := pc l j 0 i (hh.trans hl)
    rw [eq]
    calc
      _ = x * (q * W 0 i l (j-1)) + y * (q * W 0 i l j) := by ring
      _ ≤ x * (a * W 0 d l (j-1) + ∑ z ∈ s, c z * W H z l (j-1)) +
          y * (a * W 0 d l j + ∑ z ∈ s, c z * W H z l j) :=
        add_le_add (mul_le_mul_of_nonneg_left (ih _) hx) (mul_le_mul_of_nonneg_left (ih _) hy)
      _ = a * (x * W 0 d l (j-1) + y * W 0 d l j) +
          ∑ z ∈ s, c z * (x * W H z l (j-1) + y * W H z l j) := by
        rw [mul_add,mul_add y,add_add_add_comm,Finset.mul_sum,Finset.mul_sum,
          ← Finset.sum_add_distrib]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (minor _ _ (hh.trans hl)) ha)
        (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (minor _ _ hl) (hc z))

theorem split_weight {H T i z j : ℤ} (h : Feasible 0 i H z) (g : Feasible H z T j) {D : ℝ}
    (gap : D ≤ γ * (raw r ω 0 i T j - raw r ω 0 i H z - raw r ω H z T j)) :
    weight r b γ ω 0 i H z * weight r b γ ω H z T j ≤
      Real.exp (-D) * weight r b γ ω 0 i T j := by
  have t : Feasible 0 i T j := by unfold Feasible at *; omega
  simp only [weight,if_pos h,if_pos g,if_pos t,← Real.exp_add,Real.exp_le_exp,logScore]
  push_cast
  linarith

theorem compare_step (pc : Supports (weight r b γ ω))
    (s : Step) {i d : ℤ} {a q B c : ℝ} (ha : 0 ≤ a) (hq : q ≤ 1)
    (hb : 1 ≤ B) (hc : 0 < c) (hi : |s.z b 0 i| ≤ 2)
    (start : ∀ z, |s.z b s.H z| < s.R * B →
      q * weight r b γ ω 0 i s.H z ≤ a * weight r b γ ω 0 d s.H z)
    (j : ℤ)
    (safe : ∀ z, s.ok b i z j → s.R * B ≤ |s.z b s.H z| →
      c / 6400 * s.t * B ^ 2 ≤ γ *
        (raw r ω 0 i s.T j - raw r ω 0 i s.H z - raw r ω s.H z s.T j)) :
    (q - bill (pathCost c) B) * weight r b γ ω 0 i s.T j ≤
      a * weight r b γ ω 0 d s.T j := by
  classical
  let W := weight r b γ ω
  have hh : 0 ≤ s.H := by exact_mod_cast s.time_range.1
  have ht : s.H ≤ s.T := by exact_mod_cast s.time_range.2
  let F := (Finset.Icc i (i + s.H)).filter (fun z => s.R * B ≤ |s.z b s.H z|)
  have bad (z) (hz : z ∈ F) : Feasible 0 i s.H z ∧ s.R * B ≤ |s.z b s.H z| := by
    obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
    rw [Finset.mem_Icc] at hz
    exact ⟨by unfold Feasible; omega,hz'⟩
  have first (y : ℤ) :
      q * W 0 i s.H y ≤ a * W 0 d s.H y + ∑ z ∈ F, W 0 i s.H z * W s.H z s.H y := by
    have hn (z : ℤ) (_ : z ∈ F) : 0 ≤ W 0 i s.H z * W s.H z s.H y :=
      mul_nonneg (weight_nn _ _ _ _) (weight_nn _ _ _ _)
    rcases lt_or_ge |s.z b s.H y| (s.R * B) with hy | hy
    · exact (start y hy).trans (le_add_of_nonneg_right (Finset.sum_nonneg hn))
    refine le_add_of_nonneg_of_le (mul_nonneg ha (weight_nn _ _ _ _)) ?_
    by_cases h : Feasible 0 i s.H y
    · have mem : y ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        (by unfold Feasible at h; omega),hy⟩
      have h1 := Finset.single_le_sum hn mem
      rw [show W s.H y s.H y = 1 from weight_self _ _,mul_one] at h1
      exact (mul_le_of_le_one_left (weight_nn _ _ _ _) hq).trans h1
    · rw [show W 0 i s.H y = 0 by simp [W,weight,h],mul_zero]
      exact Finset.sum_nonneg hn
  have pass := propagate pc hh i d ha F (W 0 i s.H) (fun _ => weight_nn _ _ _ _) first s.T ht j
  have card : (F.card : ℝ) ≤ 2 * s.t ^ 3 := by
    have h := Finset.card_le_card (Finset.filter_subset
      (fun z => s.R * B ≤ |s.z b s.H z|) (Finset.Icc i (i + s.H)))
    rw [Int.card_Icc] at h
    have hh' : (F.card : ℤ) ≤ s.H + 1 := by unfold F; omega
    have hz : (F.card : ℝ) ≤ (s.H : ℝ) + 1 := by exact_mod_cast hh'
    linarith [s.time_range.2,s.cube,s.big]
  let L := Real.exp (-(c / 6400 * s.t * B ^ 2))
  have pay : (F.card : ℝ) * L ≤ bill (pathCost c) B :=
    (mul_le_mul_of_nonneg_right card (Real.exp_pos _).le).trans
      (pay_path hb s.ht (by positivity : 0 < c / 6400))
  have bound : (∑ z ∈ F, W 0 i s.H z * W s.H z s.T j) ≤
      bill (pathCost c) B * W 0 i s.T j := by
    calc
      _ ≤ ∑ _z ∈ F, L * W 0 i s.T j := by
        refine Finset.sum_le_sum fun z hz => ?_
        obtain ⟨h,h'⟩ := bad z hz
        by_cases g : Feasible s.H z s.T j
        · exact split_weight h g (safe z ⟨hi,h,g⟩ h')
        · rw [show W s.H z s.T j = 0 by simp [W,weight,g],mul_zero]
          exact mul_nonneg (Real.exp_pos _).le (weight_nn _ _ _ _)
      _ = ((F.card : ℝ) * L) * W 0 i s.T j := by simp [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right pay (weight_nn _ _ _ _)
  rw [sub_mul,sub_le_iff_le_add]
  exact pass.trans (by gcongr)

def coord (b : Scales) (l i : ℤ) :=
  movingPos b.v l i / (b.β * (l : ℝ) ^ (2 / 3 : ℝ))

theorem Step.target (s : Step) (b : Scales) (i : ℤ) :
    coord b s.T i = s.z b s.T i := by rw [coord,s.twoThird]; rfl

theorem Step.early (s : Step) (b : Scales) (i : ℤ) (B : ℝ) :
    |s.z b s.H i| < s.R * B ↔ |coord b s.H i| < B := by
  have hr : 0 < s.R := by
    by_contra! h
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s.R) h
    nlinarith [s.hr,s.hl]
  have he : (s.H : ℝ) ^ (2 / 3 : ℝ) = s.R * s.t ^ 2 := by
    have eq : ((s.H : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (s.R * s.t ^ 2) ^ 3 := by
      rw [← Real.rpow_mul_natCast s.time_range.1,mul_pow,s.hr,s.split]
      norm_num
      <;> ring
    have hi : 0 < s.t := by linarith [s.ht]
    have hn : 0 ≤ (s.H : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg s.time_range.1 _
    rcases lt_trichotomy ((s.H : ℝ) ^ (2 / 3 : ℝ)) (s.R * s.t ^ 2) with h | h | h
    · exact False.elim ((pow_lt_pow_left₀ h hn (by decide : 3 ≠ 0)).ne eq)
    · exact h
    · exact False.elim ((pow_lt_pow_left₀ h (by positivity) (by decide : 3 ≠ 0)).ne eq.symm)
  have eq : s.z b s.H i = s.R * coord b s.H i := by
    unfold z coord
    rw [he]
    have ht : 0 < s.t := by linarith [s.ht]
    have hb := b.hb
    field_simp
  rw [eq,abs_mul,abs_of_pos hr,mul_lt_mul_iff_right₀ hr]

/-- Purely deterministic indexing. The first and last layers may be
chosen independently, and J may depend on the lattice size. -/
structure Chain (S : ℕ → Step) (J : ℕ) (H T : ℤ) where
  L : ℕ → ℤ
  first : L 0 = H
  last : L J = T
  left : ∀ i < J, (S i).H = L i
  right : ∀ i < J, (S i).T = L (i+1)

variable {S : ℕ → Step} {J : ℕ} {H T : ℤ} {c C K : ℝ}

theorem propagate_chain (pc : Supports (weight r b γ ω))
    (chain : Chain S J H T) (hw : Wide C c K) (hc : 0 < c)
    (safe : Safe r b γ (c / 6400) K S J ω) {i d : ℤ} {a : ℝ} (ha : 0 ≤ a)
    (src : ∀ l < J, |(S l).z b 0 i| ≤ 2)
    (start : ∀ z, |coord b H z| < K →
      weight r b γ ω 0 i H z ≤ a * weight r b γ ω 0 d H z)
    {j : ℤ} (endpt : |coord b T j| < radius K J) :
    weight r b γ ω 0 i T j ≤ 2 * (a * weight r b γ ω 0 d T j) := by
  let W := weight r b γ ω
  let q (l : ℕ) := 1 - ∑ m ∈ Finset.range l, bill (pathCost c) (radius K m)
  have hk : 0 < K := by linarith [hw.1.1]
  have hA : 0 ≤ pathCost c := by unfold pathCost; positivity
  have hq (l : ℕ) : q l ≤ 1 := by
    unfold q
    rw [telescope]
    refine sub_le_self _ (mul_nonneg hA (sub_nonneg.mpr ?_))
    exact one_div_le_one_div_of_le hk (by simp)
  have aux (l : ℕ) (hl : l ≤ J) :
      ∀ z, |coord b (chain.L l) z| < radius K l →
        q l * W 0 i (chain.L l) z ≤ a * W 0 d (chain.L l) z := by
    induction l with
    | zero => simpa [q,chain.first,radius,W] using start
    | succ l ih =>
      have hl' : l < J := hl
      intro z hz
      have eq : q (l+1) = q l - bill (pathCost c) (radius K l) := by
        simp only [q,Finset.sum_range_succ,sub_add_eq_sub_sub]
      rw [eq,← chain.right l hl']
      rw [← chain.right l hl',(S l).target] at hz
      refine compare_step pc (S l) ha (hq l) (by linarith [(hw.atRadius hc l).1])
        hc (src l hl') ?_ z ?_
      · intro w hw'
        rw [(S l).early,chain.left l hl'] at hw'
        rw [chain.left l hl']
        exact ih hl'.le w hw'
      · exact fun w h h' => safe l hl' i w z h
          (by simpa [radius,add_assoc] using hz.le) h'
  have h := aux J le_rfl j
  rw [chain.last] at h
  have hq' : 1 / 2 ≤ q J := by unfold q; linarith [paid hA hk J,hw.2]
  have ht := (mul_le_mul_of_nonneg_right hq' (show 0 ≤ W 0 i T j from weight_nn _ _ _ _)).trans (h endpt)
  change W 0 i T j ≤ 2 * (a * W 0 d T j)
  linarith

theorem score_upper (pc : Supports (weight r b γ ω))
    (chain : Chain S J H T) (hw : Wide C c K) (hc : 0 < c)
    (safe : Safe r b γ (c / 6400) K S J ω) {i d j : ℤ} {a : ℝ}
    (src : ∀ l < J, |(S l).z b 0 i| ≤ 2)
    (reach : ∀ z, |coord b H z| < K → Feasible 0 d H z)
    (start : ∀ z, |coord b H z| < K →
      logScore r b γ ω 0 i H z - logScore r b γ ω 0 d H z ≤ a)
    (endpt : |coord b T j| < radius K J) (hi : Feasible 0 i T j) (hd : Feasible 0 d T j) :
    logScore r b γ ω 0 i T j - logScore r b γ ω 0 d T j ≤ a + Real.log 2 := by
  have h := propagate_chain pc chain hw hc safe (d := d) (Real.exp_pos a).le src
    (fun z hz => show weight r b γ ω 0 i H z ≤ Real.exp a * weight r b γ ω 0 d H z by
      rw [weight,weight,if_pos (reach z hz),← Real.exp_add]
      split
      · exact Real.exp_le_exp.mpr (by linarith [start z hz])
      · exact (Real.exp_pos _).le) endpt
  simp only [weight,if_pos hi,if_pos hd] at h
  rw [← Real.exp_add,← Real.exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_add,Real.exp_le_exp] at h
  linarith

end RiemannResearch.Analysis.PrimeAiryLattice
