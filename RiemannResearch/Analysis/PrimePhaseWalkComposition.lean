import RiemannResearch.Analysis.PrimePhaseWalkKernel
import RiemannResearch.Analysis.PrimePhasePolymer
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact composition of the prime-phase walk kernels

The lattice normalization is that of Alberts, Khanin and Quastel,
*The intermediate disorder regime for directed polymers in dimension 1+1*,
arXiv:1202.4398, equation (21). We work entirely within the finite parity box.
The switch belongs to both subpaths but its reward belongs only to the first.
The proof is pointwise in the phase array and uses no probabilistic independence.
-/
noncomputable section
open Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.Polymer
open PrimeTorusHaar ActualPrimeTorusFMZ PrimeOrbitCosine TensorFejer

variable {m : ℕ} {P : Finset ℕ}

theorem mem_paths {e : Bridge m} {u : Walk m} :
    u ∈ paths e ↔ Valid e.i e.j e.z e.w u := by
  classical
  simp [paths]

def cutLeft (h : Fin (m + 1)) (u : Walk m) : Walk m :=
  fun t => if t ≤ h then u t else 0

def cutRight (h : Fin (m + 1)) (u : Walk m) : Walk m :=
  fun t => if h ≤ t then u t else 0

def joinAt (h : Fin (m + 1)) (u v : Walk m) : Walk m :=
  fun t => if t ≤ h then u t else v t

variable {i h j : Fin (m + 1)} {z y w : ℤ} {u v : Walk m}

private theorem pos_eq {t : Fin (m + 1)} (hu : u t = v t) :
    position u t = position v t := by simp [position, hu]

theorem valid_cut (hu : Valid i j z w u) (hi : i < h) (hj : h < j)
    (hy : position u h = y) :
    Valid i h z y (cutLeft h u) ∧ Valid h j y w (cutRight h u) := by
  have l (t : Fin (m + 1)) (ht : t ≤ h) : position (cutLeft h u) t = position u t :=
    pos_eq (if_pos ht)
  have r (t : Fin (m + 1)) (ht : h ≤ t) : position (cutRight h u) t = position u t :=
    pos_eq (if_pos ht)
  obtain ⟨h₁,h₂,hpad,hbox,hstep⟩ := hu
  refine ⟨⟨(l i hi.le).trans h₁, (l h le_rfl).trans hy, ?_, ?_, ?_⟩,
    ⟨(r h le_rfl).trans hy, (r j hj.le).trans h₂, ?_, ?_, ?_⟩⟩
  · rintro t (ht | ht)
    · exact (if_pos (ht.trans hi).le).trans (hpad t (Or.inl ht))
    · exact if_neg (not_le.mpr ht)
  · intro t h₁ h₂
    rw [l t h₂]
    exact hbox t h₁ (h₂.trans hj.le)
  · intro t h₁ h₂
    have et : t.succ.val = t.castSucc.val + 1 := rfl
    rw [l _ h₂, l _ (by omega)]
    exact hstep t h₁ (h₂.trans hj.le)
  · rintro t (ht | ht)
    · exact if_neg (not_le.mpr ht)
    · exact (if_pos (hj.trans ht).le).trans (hpad t (Or.inr ht))
  · intro t h₁ h₂
    rw [r t h₁]
    exact hbox t (hi.le.trans h₁) h₂
  · intro t h₁ h₂
    have et : t.succ.val = t.castSucc.val + 1 := rfl
    rw [r _ (by omega), r _ h₁]
    exact hstep t (hi.le.trans h₁) h₂

theorem valid_join (hu : Valid i h z y u) (hv : Valid h j y w v)
    (hi : i < h) (hj : h < j) :
    Valid i j z w (joinAt h u v) ∧ position (joinAt h u v) h = y ∧
    cutLeft h (joinAt h u v) = u ∧ cutRight h (joinAt h u v) = v := by
  obtain ⟨hz,hy,lp,lb,ls⟩ := hu
  obtain ⟨hy',hw,rp,rb,rs⟩ := hv
  have same : u h = v h := by
    apply Fin.ext
    unfold position at hy hy'
    omega
  have l (t : Fin (m + 1)) (ht : t ≤ h) : joinAt h u v t = u t := if_pos ht
  have r (t : Fin (m + 1)) (ht : h ≤ t) : joinAt h u v t = v t := by
    rcases ht.eq_or_lt with rfl | hlt
    · exact (l _ le_rfl).trans same
    · exact if_neg (not_le.mpr hlt)
  refine ⟨⟨(pos_eq (l i hi.le)).trans hz, (pos_eq (r j hj.le)).trans hw, ?_, ?_, ?_⟩,
    (pos_eq (l h le_rfl)).trans hy, ?_, ?_⟩
  · rintro t (ht | ht)
    · exact (l t (ht.trans hi).le).trans (lp _ (Or.inl ht))
    · exact (r t (hj.trans ht).le).trans (rp _ (Or.inr ht))
  · intro t h₁ h₂
    rcases le_total t h with ht | ht
    · rw [pos_eq (l t ht)]
      exact lb _ h₁ ht
    · rw [pos_eq (r t ht)]
      exact rb _ ht h₂
  · intro t h₁ h₂
    have et : t.succ.val = t.castSucc.val + 1 := rfl
    by_cases ht : t.succ ≤ h
    · rw [pos_eq (l _ ht), pos_eq (l _ (by omega))]
      exact ls _ h₁ ht
    · rw [pos_eq (r _ (by omega)), pos_eq (r _ (by omega))]
      exact rs _ (by omega) h₂
  · funext t
    by_cases ht : t ≤ h
    · simp only [cutLeft, if_pos ht, l _ ht]
    · simp only [cutLeft, if_neg ht, lp _ (Or.inr (not_le.mp ht))]
  · funext t
    by_cases ht : h ≤ t
    · simp only [cutRight, if_pos ht, r _ ht]
    · simp only [cutRight, if_neg ht, rp _ (Or.inl (not_le.mp ht))]

/-- Use exactly the reachable switches. This also avoids taking logs of zeros. -/
def switches (e : Bridge m) (h : Fin (m + 1)) : Finset ℤ :=
  (paths e).image (fun u => position u h)

variable (e : Bridge m) (hi : e.i < h) (hj : h < e.j)

include hi hj in
theorem switch_paths (a : ↥(switches e h)) :
    (∃ u, Valid e.i h e.z a u) ∧ (∃ v, Valid h e.j a e.w v) := by
  obtain ⟨u,hu,hy⟩ := Finset.mem_image.mp a.property
  obtain ⟨hl,hr⟩ := valid_cut (mem_paths.mp hu) hi hj hy
  exact ⟨⟨_,hl⟩,⟨_,hr⟩⟩

def leftBridge (hi : e.i < h) (hj : h < e.j) (a : ↥(switches e h)) : Bridge m :=
  ⟨e.i,h,hi,e.z,a,(switch_paths e hi hj a).1⟩

def rightBridge (hi : e.i < h) (hj : h < e.j) (a : ↥(switches e h)) : Bridge m :=
  ⟨h,e.j,hj,a,e.w,(switch_paths e hi hj a).2⟩

/-- The two shorter walks have one additional density normalizer in total. -/
theorem energy_cut (hi : e.i < h) (hj : h < e.j)
    (a : ↥(switches e h)) (u : Walk m) (p : Cells m ↪ P) (b c : ℝ) (x : Torus P) :
    energy b (walkWeight c (leftBridge e hi hj a))
      (sites p (leftBridge e hi hj a) (cutLeft h u)) x +
    energy b (walkWeight c (rightBridge e hi hj a))
      (sites p (rightBridge e hi hj a) (cutRight h u)) x =
    Real.log (Real.sqrt m / 2) + energy b (walkWeight c e) (sites p e u) x := by
  let L := leftBridge e hi hj a
  let R := rightBridge e hi hj a
  have hd : Disjoint (steps L) (steps R) := by
    rw [Finset.disjoint_left]
    intro t ht hv
    have et : t.succ.val = t.castSucc.val + 1 := rfl
    simp only [steps, L, R, leftBridge, rightBridge, Finset.mem_filter, Finset.mem_univ,
      true_and] at ht hv
    omega
  have he : steps e = steps L ∪ steps R := by
    ext t
    have et : t.succ.val = t.castSucc.val + 1 := rfl
    simp only [steps, L, R, leftBridge, rightBridge, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    omega
  have hs (g : P → ℝ) : ∑ q ∈ sites p e u, g q =
      ∑ q ∈ sites p L (cutLeft h u), g q + ∑ q ∈ sites p R (cutRight h u), g q := by
    rw [sites_sum, sites_sum, sites_sum, he, Finset.sum_union hd]
    congr 1
    · apply Finset.sum_congr rfl
      intro t ht
      have ht' : t.succ ≤ h := (Finset.mem_filter.mp ht).2.2
      simp only [cutLeft, if_pos ht']
    · apply Finset.sum_congr rfl
      intro t ht
      have et : t.succ.val = t.castSucc.val + 1 := rfl
      have ht' : h ≤ t.castSucc := (Finset.mem_filter.mp ht).2.1
      simp only [cutRight, if_pos (show h ≤ t.succ by omega)]
  have hc : stepsCount e = stepsCount L + stepsCount R := by
    simp only [stepsCount, L, R, leftBridge, rightBridge]
    omega
  unfold energy walkWeight
  rw [hs, hc, Nat.cast_add]
  dsimp only [L, R]
  ring

/-- A bridge decomposes into pairs of shorter bridges, with no multiplicity
from padding. This holds for any additive target and any test of a full walk. -/
theorem sum_switches {M : Type*} [AddCommMonoid M] (hi : e.i < h) (hj : h < e.j)
    (f : Walk m → M) :
    ∑ u ∈ paths e, f u =
      ∑ a : ↥(switches e h), ∑ u ∈ paths (leftBridge e hi hj a),
        ∑ v ∈ paths (rightBridge e hi hj a), f (joinAt h u v) := by
  classical
  have hm : ∀ u ∈ paths e, position u h ∈ switches e h :=
    fun u hu => Finset.mem_image_of_mem _ hu
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => position u h) hm f,
    ← Finset.sum_attach]
  apply Finset.sum_congr (show (switches e h).attach = Finset.univ from Finset.attach_eq_univ)
  intro a _
  rw [← Finset.sum_product' (f := fun u v => f (joinAt h u v))]
  have inverse (u : Walk m) : joinAt h (cutLeft h u) (cutRight h u) = u := by
    funext t
    by_cases ht : t ≤ h
    · simp [joinAt,cutLeft,ht]
    · simp [joinAt,cutRight,ht,(not_le.mp ht).le]
  refine Finset.sum_bij' (fun u _ => (cutLeft h u,cutRight h u))
    (fun uv _ => joinAt h uv.1 uv.2) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hp,hy⟩ := Finset.mem_filter.mp hu
    obtain ⟨hl,hr⟩ := valid_cut (mem_paths.mp hp) hi hj hy
    exact Finset.mem_product.mpr ⟨mem_paths.mpr hl,mem_paths.mpr hr⟩
  · rintro ⟨u,v⟩ huv
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp huv
    obtain ⟨hg,hy,_⟩ := valid_join (mem_paths.mp hl) (mem_paths.mp hr) hi hj
    exact Finset.mem_filter.mpr ⟨mem_paths.mpr hg,hy⟩
  · exact fun u _ => inverse u
  · rintro ⟨u,v⟩ huv
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp huv
    obtain ⟨_,_,hl',hr'⟩ := valid_join (mem_paths.mp hl) (mem_paths.mp hr) hi hj
    exact Prod.ext hl' hr'
  · exact fun u _ => congrArg f (inverse u).symm

/-- Chapman–Kolmogorov for the actual arithmetic parity kernel. Exactly one
factor of the parity mesh survives, independently of the switching time. -/
theorem kernel_composition (hi : e.i < h) (hj : h < e.j)
    (p : Cells m ↪ P) (b c : ℝ) (x : Torus P) :
    kernel p b c e x = 2 / Real.sqrt m * ∑ a : ↥(switches e h),
      kernel p b c (leftBridge e hi hj a) x * kernel p b c (rightBridge e hi hj a) x := by
  have hm : 0 < m := by omega
  have hs : 0 < Real.sqrt (m : ℝ) := by positivity
  rw [kernel_identity hm, sum_switches e hi hj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [kernel_identity hm, kernel_identity hm, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨_,_,hl,hr⟩ := valid_join (mem_paths.mp hu) (mem_paths.mp hv) hi hj
  have he := energy_cut e hi hj a (joinAt h u v) p b c x
  change cutLeft h (joinAt h u v) = u at hl
  change cutRight h (joinAt h u v) = v at hr
  rw [hl,hr] at he
  rw [← Real.exp_add, he, Real.exp_add, Real.exp_log (by positivity)]
  field_simp

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.valid_cut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valid_cut
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.valid_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valid_join
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.energy_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energy_cut
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.sum_switches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_switches
/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Polymer.kernel_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernel_composition

end RiemannResearch.Analysis.PrimePhasePassage.Polymer
