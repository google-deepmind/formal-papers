module

public import PaperLib.Data.Fin.MonomialCalculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Multi-Variable Jet Coordinate Spaces and Total Derivatives

Coordinate-level jet spaces and total derivative operators on $\mathbb{R}^m \times \mathbb{R}^n$,
with independent variables $x \in \mathbb{R}^m$ and dependent variables $u \in \mathbb{R}^n$:

1. **Multi-variable jet coordinate spaces**: bounded-order multi-indices `Manifold.JetMultiIndex`,
   finite-dimensional jet spaces `Manifold.JetPoint m n r`, continuous linear truncation and
   extension maps (`Manifold.truncJet`, `Manifold.jetExtend`), coordinate shift maps
   `Manifold.jetShift`, and jet prolongations `Manifold.jetLift` of smooth functions
   `u : (Fin m → ℝ) → (Fin n → ℝ)`.
2. **Total derivative operator**: `Manifold.totalDeriv`, algebraic and Leibniz rules, evaluation
   on base and jet coordinates, lifting of base functions `Manifold.liftBase` (first-, second-, and
   third-order formulas), iterated total derivatives `Manifold.totalDerivList` with permutation
   invariance, chain rule `Manifold.coordDeriv_comp_jetLift` along smooth functions, and Schwarz
   commutativity `Manifold.totalDeriv_comm`.

## Main declarations

- `Manifold.JetMultiIndex`, `Manifold.JetMultiIndex.order`, `Manifold.JetMultiIndex.zero`,
  `Manifold.JetMultiIndex.single`, `Manifold.JetMultiIndex.addSingle`,
  `Manifold.JetMultiIndex.castLe`, `Manifold.JetMultiIndex.firstPosIndex`,
  `Manifold.JetMultiIndex.peelSingle`.
- `Manifold.JetPoint`, `Manifold.finiteDimensional_jetPoint`, `Manifold.truncJet`,
  `Manifold.jetExtend`, `Manifold.jetShift`, `Manifold.jetLift`, `Manifold.truncJet_jetLift`,
  `Manifold.jetShift_jetLift`, `Manifold.contDiff_iteratedCoordDeriv`,
  `Manifold.iteratedCoordDeriv_add_single`.
- `Manifold.totalDeriv`, `Manifold.liftBase`, `Manifold.totalDeriv_liftBase`,
  `Manifold.coordDeriv_comp_jetLift`, `Manifold.totalDeriv_comm`,
  `Manifold.totalDeriv_totalDeriv_liftBase`, `Manifold.totalDeriv_totalDeriv_totalDeriv_liftBase`,
  `Manifold.totalDerivList`, `Manifold.contDiff_totalDerivList`, `Manifold.totalDerivList_perm`.

## References

* Yadollah AryaNejad, Nishteman Zandi, *2D viscoelastic equation from the perspective of Lie
  groups*, arXiv:2110.06849 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Topology
open ContinuousLinearMap (comp_apply flip_apply proj_apply coe_fst' coe_snd')
open scoped ContDiff

namespace Manifold

/-! ### 1. Multi-variable jet multi-indices and jet coordinate spaces -/

section JetMultiIndex

/-- Multi-indices `α : Fin m → ℕ` of total order `∑ i, α i ≤ r` indexing `r`-jet coordinates. -/
structure JetMultiIndex (m r : ℕ) : Type where
  /-- Underlying multi-index exponent vector. -/
  val : Fin m → ℕ
  /-- Total order bound `∑ i, val i ≤ r`. -/
  property : ∑ i, val i ≤ r

namespace JetMultiIndex

instance instCoeFun (m r : ℕ) : CoeFun (JetMultiIndex m r) (fun _ ↦ Fin m → ℕ) :=
  ⟨JetMultiIndex.val⟩

@[simp] theorem coe_mk {m r : ℕ} (α : Fin m → ℕ) (h : ∑ i, α i ≤ r) :
    ((⟨α, h⟩ : JetMultiIndex m r) : Fin m → ℕ) = α := rfl

@[ext] theorem ext {m r : ℕ} {J K : JetMultiIndex m r} (h : ∀ i, J i = K i) : J = K := by
  cases J; cases K; congr; exact funext h

/-- Total order `∑ i, J i` of a jet multi-index `J`. -/
def order {m r : ℕ} (J : JetMultiIndex m r) : ℕ := ∑ i, J i

/-- Defining formula for `JetMultiIndex.order`. -/
theorem order_def {m r : ℕ} (J : JetMultiIndex m r) : J.order = ∑ i, J i := rfl

/-- Total order of `J : JetMultiIndex m r` is bounded by `r`. -/
theorem order_le {m r : ℕ} (J : JetMultiIndex m r) : J.order ≤ r := J.property

instance instFintype (m r : ℕ) : Fintype (JetMultiIndex m r) :=
  let e : JetMultiIndex m r ≃ { f : Fin m → Fin (r + 1) // ∑ i, (f i).val ≤ r } :=
    { toFun := fun J ↦ ⟨fun i ↦
        ⟨J i, Nat.lt_succ_of_le
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)).trans J.property)⟩,
        J.property⟩
      invFun := fun f ↦ ⟨fun i ↦ (f.val i).val, f.property⟩
      left_inv := fun _ ↦ by ext i; rfl
      right_inv := fun _ ↦ by ext i; rfl }
  Fintype.ofEquiv _ e.symm

/-- The zero jet multi-index `(0, ..., 0)` of order `0`. -/
def zero {m r : ℕ} : JetMultiIndex m r := ⟨0, by simp⟩

instance instZero (m r : ℕ) : Zero (JetMultiIndex m r) := ⟨zero⟩

instance instInhabited (m r : ℕ) : Inhabited (JetMultiIndex m r) := ⟨zero⟩

@[simp] theorem coe_zero {m r : ℕ} : ((0 : JetMultiIndex m r) : Fin m → ℕ) = 0 := rfl

/-- Defining equality between `JetMultiIndex.zero` and `0`. -/
theorem zero_def {m r : ℕ} : (zero : JetMultiIndex m r) = 0 := rfl

@[simp] theorem order_zero {m r : ℕ} : (0 : JetMultiIndex m r).order = 0 := by simp [order_def]

/-- Unit coordinate jet multi-index `e_i` of order `1` in `JetMultiIndex m (r + 1)`. -/
def single {m r : ℕ} (i : Fin m) : JetMultiIndex m (r + 1) := ⟨Pi.single i 1, by simp⟩

@[simp] theorem coe_single {m r : ℕ} (i : Fin m) :
    ((single (r := r) i : JetMultiIndex m (r + 1)) : Fin m → ℕ) = Pi.single i 1 := rfl

@[simp] theorem order_single {m r : ℕ} (i : Fin m) : (single (r := r) i).order = 1 := by
  simp [order_def]

/-- Increment a jet multi-index `J` by one derivative in coordinate `i`. -/
def addSingle {m r : ℕ} (J : JetMultiIndex m r) (i : Fin m) : JetMultiIndex m (r + 1) :=
  ⟨J.val + Pi.single i 1, by
    simpa [Finset.sum_add_distrib] using Nat.add_le_add J.property (le_refl 1)⟩

@[simp] theorem coe_addSingle {m r : ℕ} (J : JetMultiIndex m r) (i : Fin m) :
    ((J.addSingle i : JetMultiIndex m (r + 1)) : Fin m → ℕ) = J.val + Pi.single i 1 := rfl

@[simp] theorem order_addSingle {m r : ℕ} (J : JetMultiIndex m r) (i : Fin m) :
    (J.addSingle i).order = J.order + 1 := by simp [order_def, Finset.sum_add_distrib]

@[simp] theorem zero_addSingle {m r : ℕ} (i : Fin m) :
    (0 : JetMultiIndex m r).addSingle i = single i := by ext k; simp

/-- Commutativity of successive coordinate increments on `JetMultiIndex`. -/
theorem addSingle_comm {m r : ℕ} (J : JetMultiIndex m r) (i j : Fin m) :
    (J.addSingle i).addSingle j = (J.addSingle j).addSingle i := by
  ext k; simp [add_right_comm]

/-- Inclusion of jet multi-indices of order `≤ r` into order `≤ s` for `r ≤ s`. -/
def castLe {m r s : ℕ} (hrs : r ≤ s) (J : JetMultiIndex m r) : JetMultiIndex m s :=
  ⟨J.val, J.property.trans hrs⟩

@[simp] theorem coe_castLe {m r s : ℕ} (hrs : r ≤ s) (J : JetMultiIndex m r) :
    ((J.castLe hrs : JetMultiIndex m s) : Fin m → ℕ) = J.val := rfl

@[simp] theorem order_castLe {m r s : ℕ} (hrs : r ≤ s) (J : JetMultiIndex m r) :
    (J.castLe hrs).order = J.order := rfl

@[simp] theorem castLe_rfl {m r : ℕ} (J : JetMultiIndex m r) : J.castLe le_rfl = J := by
  ext i; rfl

@[simp] theorem castLe_castLe {m r s t : ℕ} (hrs : r ≤ s) (hst : s ≤ t) (J : JetMultiIndex m r) :
    (J.castLe hrs).castLe hst = J.castLe (hrs.trans hst) := rfl

@[simp] theorem castLe_zero {m r s : ℕ} (hrs : r ≤ s) :
    (0 : JetMultiIndex m r).castLe hrs = 0 := by ext i; rfl

@[simp] theorem castLe_single {m r s : ℕ} (hrs : r + 1 ≤ s + 1) (i : Fin m) :
    (single (r := r) i).castLe hrs = single i := by ext k; rfl

@[simp] theorem castLe_addSingle {m r s : ℕ} (hrs : r + 1 ≤ s + 1) (J : JetMultiIndex m r)
    (i : Fin m) :
    (J.addSingle i).castLe hrs = (J.castLe (Nat.le_of_add_le_add_right hrs)).addSingle i := by
  ext k; rfl

/-- Any jet multi-index of order `0` equals `0`. -/
theorem eq_zero_of_order_eq_zero {m r : ℕ} {J : JetMultiIndex m r} (h : J.order = 0) :
    J = 0 := by
  ext i
  exact Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h.le)

/-- Every `0`-jet multi-index equals `0`. -/
theorem eq_zero_of_zero {m : ℕ} (J : JetMultiIndex m 0) : J = 0 :=
  eq_zero_of_order_eq_zero (Nat.eq_zero_of_le_zero J.property)

/-- Unit coordinate jet multi-indices are nonzero. -/
theorem single_ne_zero {m r : ℕ} (i : Fin m) :
    (single (r := r) i : JetMultiIndex m (r + 1)) ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun K : JetMultiIndex m (r + 1) ↦ K i) h; simp at h0

/-- Unit coordinate jet multi-indices are injective in the coordinate index. -/
theorem single_inj {m r : ℕ} {i j : Fin m}
    (h : (single (r := r) i : JetMultiIndex m (r + 1)) = single j) : i = j := by
  have hi := congrArg (fun K : JetMultiIndex m (r + 1) ↦ K i) h
  by_contra hij; simp [hij] at hi

/-- Least coordinate index where a nonzero multi-index `J` is positive. -/
def firstPosIndex {m r : ℕ} (J : JetMultiIndex m (r + 1)) (h : 0 < J.order) : Fin m :=
  (Finset.univ.filter (fun k : Fin m ↦ 0 < J k)).min' (by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have hz : J.order = 0 :=
      Finset.sum_eq_zero fun k _ ↦ Nat.eq_zero_of_not_pos (hne (Finset.mem_univ k))
    omega)

/-- Positivity of `J` at `firstPosIndex J h`. -/
theorem firstPosIndex_pos {m r : ℕ} (J : JetMultiIndex m (r + 1)) (h : 0 < J.order) :
    0 < J (firstPosIndex J h) :=
  (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter (fun k : Fin m ↦ 0 < J k)) _)).2

/-- Decrement `J : JetMultiIndex m (r + 1)` at a positive coordinate `i` to obtain a multi-index
of order `≤ r`. -/
def peelSingle {m r : ℕ} (J : JetMultiIndex m (r + 1)) (i : Fin m) (hi : 0 < J i) :
    JetMultiIndex m r :=
  ⟨fun k ↦ if k = i then J i - 1 else J k, by
    have h1 : (if i = i then J i - 1 else J i) = J i - 1 := by simp
    have her : ∑ k ∈ Finset.univ.erase i, (if k = i then J i - 1 else J k) =
        ∑ k ∈ Finset.univ.erase i, J k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
    have hsum : (∑ k : Fin m, if k = i then J i - 1 else J k) + 1 = J.order := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h1, her, add_right_comm,
        Nat.sub_add_cancel hi, Finset.add_sum_erase _ _ (Finset.mem_univ i)]; rfl
    have hle : (∑ k : Fin m, if k = i then J i - 1 else J k) + 1 ≤ r + 1 :=
      hsum.symm ▸ J.order_le
    exact Nat.le_of_add_le_add_right hle⟩

/-- Re-adding coordinate `i` after `peelSingle J i hi` recovers `J`. -/
theorem addSingle_peelSingle {m r : ℕ} (J : JetMultiIndex m (r + 1)) (i : Fin m)
    (hi : 0 < J i) : (peelSingle J i hi).addSingle i = J := by
  ext k; by_cases hk : k = i
  · subst hk; simp [peelSingle, Nat.sub_add_cancel hi]
  · simp [peelSingle, hk]

/-- `firstPosIndex` of the unit multi-index `single i` is `i`. -/
theorem firstPosIndex_single {m : ℕ} (i : Fin m)
    (h : 0 < (single (r := 0) i).order) : firstPosIndex (single (r := 0) i) h = i := by
  have hm := firstPosIndex_pos (single (r := 0) i) h
  by_contra hne; simp [hne] at hm

end JetMultiIndex

end JetMultiIndex

section JetPointAndLift

/-- Coordinate space `J^r(ℝᵐ, ℝⁿ) ≃ ℝᵐ × (JetMultiIndex m r → ℝⁿ)` of `r`-jets. -/
abbrev JetPoint (m n r : ℕ) : Type := (Fin m → ℝ) × (JetMultiIndex m r → (Fin n → ℝ))

/-- Every jet coordinate space `JetPoint m n r` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_jetPoint (m n r : ℕ) : FiniteDimensional ℝ (JetPoint m n r) :=
  inferInstance

/-- Continuous linear projection extracting the `ℝⁿ` jet vector at multi-index `J`. -/
def jetVecCLM {m n r : ℕ} (J : JetMultiIndex m r) : JetPoint m n r →L[ℝ] (Fin n → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetMultiIndex m r ↦ Fin n → ℝ) J).comp
    (ContinuousLinearMap.snd ℝ (Fin m → ℝ) _)

@[simp] theorem jetVecCLM_apply {m n r : ℕ} (J : JetMultiIndex m r) (w : JetPoint m n r) :
    jetVecCLM J w = w.2 J := rfl

/-- Continuous linear projection extracting the scalar jet coordinate `u^α_J`. -/
def jetCoordCLM {m n r : ℕ} (J : JetMultiIndex m r) (α : Fin n) : JetPoint m n r →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) α).comp (jetVecCLM J)

@[simp] theorem jetCoordCLM_apply {m n r : ℕ} (J : JetMultiIndex m r) (α : Fin n)
    (w : JetPoint m n r) : jetCoordCLM J α w = w.2 J α := rfl

/-- Continuous linear projection `JetPoint m n r →L[ℝ] ℝᵐ × ℝⁿ` onto base and value
coordinates `(w.1, w.2 0)`. -/
def baseProj {m n r : ℕ} : JetPoint m n r →L[ℝ] (Fin m → ℝ) × (Fin n → ℝ) :=
  (ContinuousLinearMap.fst ℝ (Fin m → ℝ) _).prod (jetVecCLM (0 : JetMultiIndex m r))

@[simp] theorem baseProj_apply {m n r : ℕ} (w : JetPoint m n r) :
    baseProj w = (w.1, w.2 0) := rfl

/-- Continuous linear truncation `JetPoint m n s →L[ℝ] JetPoint m n r` for `r ≤ s`. -/
def truncJet {m n r s : ℕ} (hrs : r ≤ s) : JetPoint m n s →L[ℝ] JetPoint m n r :=
  (ContinuousLinearMap.fst ℝ (Fin m → ℝ) _).prod
    (ContinuousLinearMap.pi fun J : JetMultiIndex m r ↦
      (ContinuousLinearMap.proj (R := ℝ) (J.castLe hrs)).comp
        (ContinuousLinearMap.snd ℝ (Fin m → ℝ) _))

/-- Defining coordinate formula for `truncJet`. -/
theorem truncJet_def {m n r s : ℕ} (hrs : r ≤ s) (w : JetPoint m n s) :
    truncJet hrs w = (w.1, fun J ↦ w.2 (J.castLe hrs)) := rfl

@[simp] theorem truncJet_fst {m n r s : ℕ} (hrs : r ≤ s) (w : JetPoint m n s) :
    (truncJet hrs w).1 = w.1 := rfl

@[simp] theorem truncJet_snd_apply {m n r s : ℕ} (hrs : r ≤ s) (w : JetPoint m n s)
    (J : JetMultiIndex m r) : (truncJet hrs w).2 J = w.2 (J.castLe hrs) := rfl

@[simp] theorem truncJet_rfl {m n r : ℕ} (w : JetPoint m n r) :
    truncJet (n := n) (le_refl r) w = w := by ext <;> simp

@[simp] theorem truncJet_truncJet {m n r s t : ℕ} (hrs : r ≤ s) (hst : s ≤ t)
    (w : JetPoint m n t) :
    truncJet hrs (truncJet hst w) = truncJet (hrs.trans hst) w := by ext <;> simp

/-- Continuous linear zero-padding section `JetPoint m n r →L[ℝ] JetPoint m n s` of
`truncJet hrs` for `r ≤ s`. -/
def jetExtend {m n r s : ℕ} (_hrs : r ≤ s) : JetPoint m n r →L[ℝ] JetPoint m n s :=
  (ContinuousLinearMap.fst ℝ (Fin m → ℝ) _).prod
    (ContinuousLinearMap.pi fun J : JetMultiIndex m s ↦
      if h : ∑ i, J.val i ≤ r then jetVecCLM ⟨J.val, h⟩ else 0)

@[simp] theorem jetExtend_fst {m n r s : ℕ} (hrs : r ≤ s) (w : JetPoint m n r) :
    (jetExtend hrs w).1 = w.1 := rfl

@[simp] theorem jetExtend_snd_zero {m n r s : ℕ} (hrs : r ≤ s) (w : JetPoint m n r) :
    (jetExtend hrs w).2 0 = w.2 0 := by
  simp only [jetExtend, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
  split_ifs with h
  · rfl
  · simp at h

/-- `jetExtend` is a right inverse to `truncJet`. -/
theorem truncJet_jetExtend {m n r s : ℕ} (hrs : r ≤ s) (w : JetPoint m n r) :
    truncJet hrs (jetExtend hrs w) = w := by
  ext
  · rfl
  · rename_i J α
    simp only [truncJet_snd_apply, jetExtend, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.pi_apply]
    split_ifs with h
    · rfl
    · exact absurd J.property h

/-- Continuous linear coordinate shift `w ↦ fun J α ↦ w.2 (J.addSingle i) α`. -/
def jetShift {m n r : ℕ} (i : Fin m) :
    JetPoint m n (r + 1) →L[ℝ] (JetMultiIndex m r → (Fin n → ℝ)) :=
  ContinuousLinearMap.pi fun J : JetMultiIndex m r ↦
    (ContinuousLinearMap.proj (R := ℝ) (J.addSingle i)).comp
      (ContinuousLinearMap.snd ℝ (Fin m → ℝ) _)

/-- Defining coordinate formula for `jetShift`. -/
theorem jetShift_def {m n r : ℕ} (i : Fin m) (w : JetPoint m n (r + 1)) :
    jetShift i w = fun J α ↦ w.2 (J.addSingle i) α := rfl

@[simp] theorem jetShift_apply {m n r : ℕ} (i : Fin m) (w : JetPoint m n (r + 1))
    (J : JetMultiIndex m r) (α : Fin n) : jetShift i w J α = w.2 (J.addSingle i) α := rfl

/-- Canonical list of coordinate directions representing a multi-index `β : MultiIndex m`. -/
def multiIndexToList {m : ℕ} (β : MultiIndex m) : List (Fin m) :=
  (List.finRange m).flatMap fun i ↦ List.replicate (β i) i

/-- Defining formula for `multiIndexToList`. -/
theorem multiIndexToList_def {m : ℕ} (β : MultiIndex m) :
    multiIndexToList β = (List.finRange m).flatMap fun i ↦ List.replicate (β i) i := rfl

private theorem length_flatMap_replicate {m : ℕ} (β : MultiIndex m) :
    ∀ l : List (Fin m), (l.flatMap fun i ↦ List.replicate (β i) i).length = (l.map β).sum
  | [] => by simp
  | a :: l => by simp [List.flatMap_cons, length_flatMap_replicate β l]

/-- Length of `multiIndexToList β` equals `MultiIndex.degree β`. -/
theorem length_multiIndexToList {m : ℕ} (β : MultiIndex m) :
    (multiIndexToList β).length = MultiIndex.degree β := by
  rw [multiIndexToList, length_flatMap_replicate, MultiIndex.degree_def, Fin.sum_univ_def]

@[simp] theorem multiIndexToList_zero {m : ℕ} :
    multiIndexToList (0 : MultiIndex m) = [] := by
  rw [multiIndexToList, List.flatMap_eq_nil_iff]
  intro i _; simp

private theorem count_flatMap_replicate {m : ℕ} (β : MultiIndex m) (j : Fin m) :
    ∀ l : List (Fin m), l.Nodup →
      List.count j (l.flatMap fun i ↦ List.replicate (β i) i) = if j ∈ l then β j else 0
  | [], _ => by simp
  | a :: l, hl => by
    rcases List.nodup_cons.mp hl with ⟨ha, htl⟩
    rw [List.flatMap_cons, List.count_append, List.count_replicate,
      count_flatMap_replicate β j l htl]
    rcases eq_or_ne j a with rfl | hja
    · simp [ha]
    · simp [hja, hja.symm, List.mem_cons]

/-- Prepending coordinate `i` to `multiIndexToList β` is a permutation of
`multiIndexToList (β + Pi.single i 1)`. -/
theorem perm_cons_multiIndexToList {m : ℕ} (β : MultiIndex m) (i : Fin m) :
    (i :: multiIndexToList β).Perm (multiIndexToList (β + Pi.single i 1)) := by
  rw [List.perm_iff_count]; intro j
  rw [List.count_cons, multiIndexToList, multiIndexToList,
    count_flatMap_replicate β j (List.finRange m) (List.nodup_finRange m),
    count_flatMap_replicate (β + Pi.single i 1) j (List.finRange m) (List.nodup_finRange m)]
  simp only [List.mem_finRange, ↓reduceIte, Pi.add_apply, Pi.single_apply, beq_iff_eq]
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simp [hji, hji.symm]

/-- Expresses `MultiIndex.iteratedCoordDeriv ℝ β f` as `TauCeti.iteratedFDerivAlong` along
`multiIndexToList β`. -/
theorem iteratedCoordDeriv_eq_iteratedFDerivAlong {m : ℕ} (β : MultiIndex m)
    (f : (Fin m → ℝ) → ℝ) :
    MultiIndex.iteratedCoordDeriv ℝ β f =
      TauCeti.iteratedFDerivAlong ℝ ((multiIndexToList β).map fun i ↦ Pi.single i (1 : ℝ)) f := by
  have hiter : ∀ (i : Fin m) (k : ℕ) (g : (Fin m → ℝ) → ℝ),
      (MultiIndex.coordDeriv ℝ i)^[k] g =
        TauCeti.iteratedFDerivAlong ℝ (List.replicate k (Pi.single i (1 : ℝ))) g := by
    intro i k g; induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, List.replicate_succ]
      funext x
      rw [MultiIndex.coordDeriv_apply, TauCeti.iteratedFDerivAlong_cons_apply]
  rw [MultiIndex.iteratedCoordDeriv_def, multiIndexToList]
  suffices ∀ l : List (Fin m),
      l.foldr (fun i g ↦ (MultiIndex.coordDeriv ℝ i)^[β i] g) f =
        TauCeti.iteratedFDerivAlong ℝ
          ((l.flatMap fun i ↦ List.replicate (β i) i).map fun i ↦ Pi.single i (1 : ℝ)) f from
    this (List.finRange m)
  intro l; induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.foldr_cons, ih, hiter, List.flatMap_cons, List.map_append,
      TauCeti.iteratedFDerivAlong_append, List.map_replicate]

/-- Smoothness preservation for `MultiIndex.iteratedCoordDeriv`: if `f` is `C^N` and
`k + |β| ≤ N`, then `∂^β f` is `C^k`. -/
theorem contDiff_iteratedCoordDeriv {m : ℕ} {N k : ℕ∞ω} {f : (Fin m → ℝ) → ℝ}
    (hf : ContDiff ℝ N f) (β : MultiIndex m) (hk : k + MultiIndex.degree β ≤ N) :
    ContDiff ℝ k (MultiIndex.iteratedCoordDeriv ℝ β f) := by
  rw [iteratedCoordDeriv_eq_iteratedFDerivAlong]
  refine hf.iteratedFDerivAlong _ ?_
  simpa [List.length_map, length_multiIndexToList] using hk

/-- Differentiating `MultiIndex.iteratedCoordDeriv ℝ β f` along coordinate `i` equals
`MultiIndex.iteratedCoordDeriv ℝ (β + Pi.single i 1) f` for `C^{|β|+1}` maps `f`. -/
theorem iteratedCoordDeriv_add_single {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (β : MultiIndex m) (i : Fin m)
    (hf : ContDiff ℝ ((MultiIndex.degree β + 1 : ℕ) : ℕ∞ω) f) (x : Fin m → ℝ) :
    MultiIndex.iteratedCoordDeriv ℝ (β + Pi.single i 1) f x =
      MultiIndex.coordDeriv ℝ i (MultiIndex.iteratedCoordDeriv ℝ β f) x := by
  rw [iteratedCoordDeriv_eq_iteratedFDerivAlong, iteratedCoordDeriv_eq_iteratedFDerivAlong]
  have hp : ((i :: multiIndexToList β).map fun j ↦ Pi.single j (1 : ℝ)).Perm
      ((multiIndexToList (β + Pi.single i 1)).map fun j ↦ Pi.single j (1 : ℝ)) :=
    (perm_cons_multiIndexToList β i).map _
  have hlen : ((i :: multiIndexToList β).map fun j ↦ Pi.single j (1 : ℝ)).length ≤
      ((MultiIndex.degree β + 1 : ℕ) : ℕ∞ω) := by simp [length_multiIndexToList]
  have heq := (hp.iteratedFDerivAlong_eq hf hlen).symm
  simpa [TauCeti.iteratedFDerivAlong_cons_apply, MultiIndex.coordDeriv_apply] using congrFun heq x

/-- `r`-jet prolongation `j^r u(x) = (x, (∂^J u^α(x))_{|J| ≤ r})` of `u : ℝᵐ → ℝⁿ`. -/
noncomputable def jetLift (m n r : ℕ) (u : (Fin m → ℝ) → (Fin n → ℝ))
    (x : Fin m → ℝ) : JetPoint m n r :=
  (x, fun J α ↦ MultiIndex.iteratedCoordDeriv ℝ J.val (fun y ↦ u y α) x)

/-- Defining formula for `jetLift`. -/
theorem jetLift_def (m n r : ℕ) (u : (Fin m → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) :
    jetLift m n r u x =
      (x, fun J α ↦ MultiIndex.iteratedCoordDeriv ℝ J.val (fun y ↦ u y α) x) := rfl

@[simp] theorem jetLift_fst (m n r : ℕ) (u : (Fin m → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) :
    (jetLift m n r u x).1 = x := rfl

@[simp] theorem jetLift_snd (m n r : ℕ) (u : (Fin m → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ)
    (J : JetMultiIndex m r) (α : Fin n) :
    (jetLift m n r u x).2 J α = MultiIndex.iteratedCoordDeriv ℝ J.val (fun y ↦ u y α) x := rfl

/-- Order-`0` jet coordinates of `jetLift` evaluate to `u x`. -/
theorem jetLift_zero (m n r : ℕ) (u : (Fin m → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) :
    (jetLift m n r u x).2 0 = u x := by ext α; simp

@[simp] theorem truncJet_jetLift {m n r s : ℕ} (hrs : r ≤ s)
    (u : (Fin m → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) :
    truncJet hrs (jetLift m n s u x) = jetLift m n r u x := by ext <;> simp

/-- Shift compatibility along `jetLift`: for `C^{r+1}` maps `u`, `jetShift i (j^{r+1} u(x))`
equals the `i`-th coordinate partial derivative of `j^r u`. -/
theorem jetShift_jetLift {m n r : ℕ} {u : (Fin m → ℝ) → (Fin n → ℝ)}
    (hu : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞ω) u) (i : Fin m) (x : Fin m → ℝ)
    (J : JetMultiIndex m r) (α : Fin n) :
    jetShift i (jetLift m n (r + 1) u x) J α =
      MultiIndex.coordDeriv ℝ i (fun y ↦ (jetLift m n r u y).2 J α) x := by
  have hcomp : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞ω) (fun y ↦ u y α) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) α).contDiff.comp hu
  have hdeg : MultiIndex.degree J.val + 1 ≤ r + 1 := by
    rw [MultiIndex.degree_def]; exact Nat.add_le_add_right J.property 1
  simp only [jetShift_apply, jetLift_snd, JetMultiIndex.coe_addSingle]
  exact iteratedCoordDeriv_add_single J.val i (hcomp.of_le (by exact_mod_cast hdeg)) x

end JetPointAndLift

/-! ### 2. Total derivative operator `totalDeriv` -/

section TotalDeriv

private abbrev shiftVecCLM {m n r : ℕ} (j : Fin m) :
    JetPoint m n (r + 1) →L[ℝ] JetPoint m n r :=
  (0 : JetPoint m n (r + 1) →L[ℝ] (Fin m → ℝ)).prod (jetShift j)

private theorem truncJet_shiftDir {m n r : ℕ} (i : Fin m) (w : JetPoint m n (r + 2)) :
    truncJet (Nat.le_succ r) (Pi.single i (1 : ℝ), jetShift i w) =
      (Pi.single i (1 : ℝ), jetShift i (truncJet (Nat.le_succ (r + 1)) w)) := by ext <;> simp

/-- Coordinate expansion of the Fréchet derivative on `(Fin m → ℝ) × (Fin n → ℝ)`. -/
theorem fderiv_prod_coord_sum {m n : ℕ} (F : (Fin m → ℝ) × (Fin n → ℝ) → ℝ)
    (x δx : Fin m → ℝ) (u δu : Fin n → ℝ) :
    fderiv ℝ F (x, u) (δx, δu) =
      ∑ i : Fin m, fderiv ℝ F (x, u) (Pi.single i 1, 0) * δx i +
        ∑ α : Fin n, fderiv ℝ F (x, u) (0, Pi.single α 1) * δu α := by
  have hdec : (δx, δu) =
      (∑ i : Fin m, δx i • ((Pi.single i 1 : Fin m → ℝ), (0 : Fin n → ℝ))) +
        ∑ α : Fin n, δu α • ((0 : Fin m → ℝ), (Pi.single α 1 : Fin n → ℝ)) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hdec, map_add, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

/-- Total derivative operator `D_i F(w) = dF_{π(w)}(e_i, σ_i(w))` on `JetPoint m n (r + 1)`. -/
noncomputable def totalDeriv {m n r : ℕ} (i : Fin m) (F : JetPoint m n r → ℝ)
    (w : JetPoint m n (r + 1)) : ℝ :=
  fderiv ℝ F (truncJet (Nat.le_succ r) w) (Pi.single i 1, jetShift i w)

/-- Defining formula for `totalDeriv`. -/
theorem totalDeriv_def {m n r : ℕ} (i : Fin m) (F : JetPoint m n r → ℝ)
    (w : JetPoint m n (r + 1)) :
    totalDeriv i F w =
      fderiv ℝ F (truncJet (Nat.le_succ r) w) (Pi.single i 1, jetShift i w) := rfl

section TotalDerivSimp

variable {m n r : ℕ} (i : Fin m) (c : ℝ) (F : JetPoint m n r → ℝ) (w : JetPoint m n (r + 1))

@[simp] theorem totalDeriv_zero : totalDeriv i (0 : JetPoint m n r → ℝ) w = 0 := by
  simp [totalDeriv_def]

@[simp] theorem totalDeriv_const : totalDeriv i (fun _ : JetPoint m n r ↦ c) w = 0 := by
  simp [totalDeriv_def]

/-- Point-free version of `totalDeriv_zero`. -/
theorem totalDeriv_zero_fun :
    totalDeriv (m := m) (n := n) (r := r) i (0 : JetPoint m n r → ℝ) = fun _ ↦ 0 :=
  funext fun _ ↦ totalDeriv_zero i _

/-- Point-free version of `totalDeriv_const`. -/
theorem totalDeriv_const_fun :
    totalDeriv (m := m) (n := n) (r := r) i (fun _ : JetPoint m n r ↦ c) = fun _ ↦ 0 :=
  funext fun _ ↦ totalDeriv_const i c _

@[simp] theorem totalDeriv_neg : totalDeriv i (fun z ↦ -F z) w = -totalDeriv i F w := by
  simp [totalDeriv_def]

@[simp] theorem totalDeriv_const_mul : totalDeriv i (fun z ↦ c * F z) w = c * totalDeriv i F w := by
  rw [totalDeriv_def, totalDeriv_def]
  simp only [← smul_eq_mul, ← Pi.smul_def, fderiv_const_smul_field, Pi.smul_apply, smul_apply]

@[simp] theorem totalDeriv_base_coord (k : Fin m) :
    totalDeriv i (fun z : JetPoint m n r ↦ z.1 k) w = if k = i then 1 else 0 := by
  let L : JetPoint m n r →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k).comp
      (ContinuousLinearMap.fst ℝ (Fin m → ℝ) _)
  rw [totalDeriv_def, show (fun z : JetPoint m n r ↦ z.1 k) = L from rfl, L.fderiv]
  simp [L, Pi.single_apply]

@[simp] theorem totalDeriv_jet_coord (J : JetMultiIndex m r) (α : Fin n) :
    totalDeriv i (fun z : JetPoint m n r ↦ z.2 J α) w = w.2 (J.addSingle i) α := by
  rw [totalDeriv_def, show (fun z : JetPoint m n r ↦ z.2 J α) = jetCoordCLM J α from rfl,
    (jetCoordCLM J α).fderiv]
  simp

end TotalDerivSimp

section TotalDerivOps

variable {m n r : ℕ} {i : Fin m} {F G : JetPoint m n r → ℝ} {w : JetPoint m n (r + 1)}

/-- Additivity of `totalDeriv` for functions differentiable at the truncated jet. -/
theorem totalDeriv_add (hF : DifferentiableAt ℝ F (truncJet (Nat.le_succ r) w))
    (hG : DifferentiableAt ℝ G (truncJet (Nat.le_succ r) w)) :
    totalDeriv i (fun z ↦ F z + G z) w = totalDeriv i F w + totalDeriv i G w := by
  rw [totalDeriv_def, fderiv_fun_add hF hG, add_apply]; rfl

/-- Subtraction rule for `totalDeriv` for functions differentiable at the truncated jet. -/
theorem totalDeriv_sub (hF : DifferentiableAt ℝ F (truncJet (Nat.le_succ r) w))
    (hG : DifferentiableAt ℝ G (truncJet (Nat.le_succ r) w)) :
    totalDeriv i (fun z ↦ F z - G z) w = totalDeriv i F w - totalDeriv i G w := by
  rw [totalDeriv_def, fderiv_fun_sub hF hG, sub_apply]; rfl

/-- Leibniz product rule for `totalDeriv`. -/
theorem totalDeriv_mul (hF : DifferentiableAt ℝ F (truncJet (Nat.le_succ r) w))
    (hG : DifferentiableAt ℝ G (truncJet (Nat.le_succ r) w)) :
    totalDeriv i (fun z ↦ F z * G z) w =
      totalDeriv i F w * G (truncJet (Nat.le_succ r) w) +
        F (truncJet (Nat.le_succ r) w) * totalDeriv i G w := by
  rw [totalDeriv_def, fderiv_fun_mul hF hG]; simp [totalDeriv_def]; ring

/-- Finite-sum linearity of `totalDeriv`. -/
theorem totalDeriv_sum {ι : Type*} (s : Finset ι) (F : ι → JetPoint m n r → ℝ)
    (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) (truncJet (Nat.le_succ r) w)) :
    totalDeriv i (fun z ↦ ∑ k ∈ s, F k z) w = ∑ k ∈ s, totalDeriv i (F k) w := by
  rw [totalDeriv_def, fderiv_fun_sum hF, sum_apply]; rfl

/-- Germ congruence of `totalDeriv` at the truncated jet point. -/
theorem totalDeriv_congr_nhds (h : F =ᶠ[𝓝 (truncJet (Nat.le_succ r) w)] G) :
    totalDeriv i F w = totalDeriv i G w := by
  simp only [totalDeriv_def, h.fderiv_eq]

/-- Truncation compatibility of `totalDeriv` along `truncJet`. -/
theorem totalDeriv_comp_truncJet {s : ℕ} (hrs : r ≤ s) (F : JetPoint m n r → ℝ)
    (w' : JetPoint m n (s + 1)) :
    totalDeriv i (fun z : JetPoint m n s ↦ F (truncJet hrs z)) w' =
      totalDeriv i F (truncJet (Nat.add_le_add_right hrs 1) w') := by
  let L := truncJet (m := m) (n := n) hrs
  let R := jetExtend (m := m) (n := n) hrs
  let z := truncJet (Nat.le_succ s) w'
  have hcomp : ∀ z' : JetPoint m n s, fderiv ℝ (fun y ↦ F (L y)) z' = (fderiv ℝ F (L z')).comp L :=
    fun z' ↦ by
      by_cases hFd : DifferentiableAt ℝ F (L z')
      · exact (hFd.hasFDerivAt.comp z' L.hasFDerivAt).fderiv
      · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ F (L y)) z' := fun hFL ↦ by
          let g : JetPoint m n r → JetPoint m n s := fun y ↦ z' + R (y - L z')
          have hg0 : g (L z') = z' := by simp [g]
          have hLg : ∀ y, L (g y) = y := fun y ↦ by
            simp only [g, map_add, map_sub]
            rw [truncJet_jetExtend hrs, truncJet_jetExtend hrs]; abel
          have hFg : (fun y ↦ F (L (g y))) = F := funext fun y ↦ congrArg F (hLg y)
          have hdg : DifferentiableAt ℝ g (L z') :=
            (differentiableAt_const z').add
              (R.differentiableAt.comp _ (differentiableAt_id.sub (differentiableAt_const _)))
          exact hFd (hFg ▸ (hg0 ▸ hFL).comp (L z') hdg)
        rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hFd]
        simp only [ContinuousLinearMap.zero_comp]
  rw [totalDeriv_def, totalDeriv_def, hcomp z, comp_apply]
  have hpt : L z = truncJet (Nat.le_succ r) (truncJet (Nat.add_le_add_right hrs 1) w') := by
    ext <;> simp [L, z]
  have hdir : L (Pi.single i (1 : ℝ), jetShift i w') =
      (Pi.single i (1 : ℝ), jetShift i (truncJet (Nat.add_le_add_right hrs 1) w')) := by
    ext <;> simp [L]
  rw [hpt, hdir]

/-- Smoothness preservation for `totalDeriv`: if `F` is `C^{k+1}` at `truncJet (Nat.le_succ r) z`,
then `totalDeriv i F` is `C^k` at `z`. -/
theorem contDiffAt_totalDeriv {k : ℕ∞ω} {z : JetPoint m n (r + 1)}
    (hF : ContDiffAt ℝ (k + 1) F (truncJet (Nat.le_succ r) z)) :
    ContDiffAt ℝ k (totalDeriv i F) z :=
  ((hF.fderiv_right le_rfl).comp z (truncJet (Nat.le_succ r)).contDiff.contDiffAt).clm_apply
    (contDiffAt_const.prodMk (jetShift i).contDiff.contDiffAt)

/-- Differentiability of `totalDeriv i F` at `z` whenever `F` is `C^2` at `truncJet _ z`. -/
theorem differentiableAt_totalDeriv {z : JetPoint m n (r + 1)}
    (hF : ContDiffAt ℝ 2 F (truncJet (Nat.le_succ r) z)) :
    DifferentiableAt ℝ (totalDeriv i F) z :=
  (contDiffAt_totalDeriv (k := 1) hF).differentiableAt one_ne_zero

/-- Global differentiability of `totalDeriv i F` when `F` is `C^2`. -/
theorem differentiable_totalDeriv {F : JetPoint m n r → ℝ}
    (hF : ContDiff ℝ 2 F) : Differentiable ℝ (totalDeriv (m := m) (n := n) i F) :=
  fun _ ↦ differentiableAt_totalDeriv hF.contDiffAt

private theorem hasFDerivAt_totalDeriv (j : Fin m) {z : JetPoint m n (r + 1)}
    (hF : ContDiffAt ℝ 2 F (truncJet (Nat.le_succ r) z)) :
    HasFDerivAt (totalDeriv j F)
      ((fderiv ℝ F (truncJet (Nat.le_succ r) z)).comp (shiftVecCLM j) +
        ((fderiv ℝ (fderiv ℝ F) (truncJet (Nat.le_succ r) z)).comp
          (truncJet (Nat.le_succ r))).flip (Pi.single j (1 : ℝ), jetShift j z)) z := by
  have h1 : HasFDerivAt (fun y : JetPoint m n (r + 1) ↦
      fderiv ℝ F (truncJet (Nat.le_succ r) y))
      ((fderiv ℝ (fderiv ℝ F) (truncJet (Nat.le_succ r) z)).comp (truncJet (Nat.le_succ r))) z :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp z
      (truncJet (Nat.le_succ r)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : JetPoint m n (r + 1) ↦
      ((Pi.single j 1 : Fin m → ℝ), jetShift j y)) (shiftVecCLM j) z :=
    (hasFDerivAt_const (Pi.single j 1 : Fin m → ℝ) z).prodMk (jetShift j).hasFDerivAt
  exact h1.clm_apply h2

/-- **Schwarz commutativity** of total derivatives: for `F` of class `C^2` at `truncJet _ w`,
`D_i (D_j F)(w) = D_j (D_i F)(w)`. -/
theorem totalDeriv_comm (i j : Fin m) (F : JetPoint m n r → ℝ) (w : JetPoint m n (r + 2))
    (hF : ContDiffAt ℝ 2 F (truncJet (Nat.le_add_right r 2) w)) :
    totalDeriv i (totalDeriv j F) w = totalDeriv j (totalDeriv i F) w := by
  let z := truncJet (Nat.le_succ (r + 1)) w
  have hz : truncJet (Nat.le_succ r) z = truncJet (Nat.le_add_right r 2) w := by simp [z]
  have hFz : ContDiffAt ℝ 2 F (truncJet (Nat.le_succ r) z) := hz ▸ hF
  rw [totalDeriv_def, (hasFDerivAt_totalDeriv j hFz).fderiv,
    totalDeriv_def, (hasFDerivAt_totalDeriv i hFz).fderiv]
  simp only [add_apply, comp_apply, flip_apply, truncJet_shiftDir]
  have hsymm : fderiv ℝ (fderiv ℝ F) (truncJet (Nat.le_succ r) z)
      (Pi.single i (1 : ℝ), jetShift i z) (Pi.single j (1 : ℝ), jetShift j z) =
      fderiv ℝ (fderiv ℝ F) (truncJet (Nat.le_succ r) z)
        (Pi.single j (1 : ℝ), jetShift j z) (Pi.single i (1 : ℝ), jetShift i z) :=
    hFz.isSymmSndFDerivAt (by simp) _ _
  have hshift : shiftVecCLM j (Pi.single i (1 : ℝ), jetShift i w) =
      shiftVecCLM i (Pi.single j (1 : ℝ), jetShift j w) := by
    ext <;> simp [shiftVecCLM, JetMultiIndex.addSingle_comm]
  rw [hsymm, hshift, add_comm]

/-- **Chain rule along a smooth function `u`**: `∂_i (F ∘ j^r u)(x) = (D_i F)(j^{r+1} u(x))`. -/
theorem coordDeriv_comp_jetLift {u : (Fin m → ℝ) → (Fin n → ℝ)}
    (hu : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞ω) u) (x : Fin m → ℝ)
    (hF : DifferentiableAt ℝ F (jetLift m n r u x)) :
    MultiIndex.coordDeriv ℝ i (fun y ↦ F (jetLift m n r u y)) x =
      totalDeriv i F (jetLift m n (r + 1) u x) := by
  have hcoord : ∀ J : JetMultiIndex m r, ∀ α : Fin n,
      HasFDerivAt (fun y ↦ (jetLift m n r u y).2 J α)
        (fderiv ℝ (fun y ↦ (jetLift m n r u y).2 J α) x) x := fun J α ↦ by
    have hcomp : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞ω) (fun y ↦ u y α) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) α).contDiff.comp hu
    have hk : 1 + MultiIndex.degree J.val ≤ r + 1 := by
      rw [MultiIndex.degree_def]; have := J.property; omega
    exact ((contDiff_iteratedCoordDeriv hcomp J.val (by exact_mod_cast hk)).differentiable
      one_ne_zero x).hasFDerivAt
  have hlift : HasFDerivAt (jetLift m n r u)
      ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod
        (ContinuousLinearMap.pi fun J ↦ ContinuousLinearMap.pi fun α ↦
          fderiv ℝ (fun y ↦ (jetLift m n r u y).2 J α) x)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_pi'' fun J ↦ hasFDerivAt_pi'' fun α ↦ hcoord J α)
  have hcomp : fderiv ℝ (fun y ↦ F (jetLift m n r u y)) x =
      (fderiv ℝ F (jetLift m n r u x)).comp
        ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod
          (ContinuousLinearMap.pi fun J ↦ ContinuousLinearMap.pi fun α ↦
            fderiv ℝ (fun y ↦ (jetLift m n r u y).2 J α) x)) :=
    (hF.hasFDerivAt.comp x hlift).fderiv
  rw [MultiIndex.coordDeriv_apply, totalDeriv_def, truncJet_jetLift, hcomp, comp_apply]
  congr 1; ext
  · simp
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.pi_apply]
    exact (jetShift_jetLift hu i x _ _).symm

/-- Iterated total derivative `D_{i_1} ... D_{i_k} F` along a list `l : List (Fin m)`. -/
noncomputable def totalDerivList {m n : ℕ} :
    (l : List (Fin m)) → (JetPoint m n 1 → ℝ) → (JetPoint m n (l.length + 1) → ℝ)
  | [], F => F
  | i :: is, F => totalDeriv i (totalDerivList is F)

@[simp] theorem totalDerivList_nil {m n : ℕ} (F : JetPoint m n 1 → ℝ) (w : JetPoint m n 1) :
    totalDerivList ([] : List (Fin m)) F w = F w := rfl

@[simp] theorem totalDerivList_cons {m n : ℕ} (i : Fin m) (is : List (Fin m))
    (F : JetPoint m n 1 → ℝ) (w : JetPoint m n ((i :: is).length + 1)) :
    totalDerivList (i :: is) F w = totalDeriv i (totalDerivList is F) w := rfl

/-- Evaluating `totalDerivList l F` on a truncated jet when `l = []`. -/
theorem totalDerivList_eq_of_eq_nil {m n : ℕ} {l : List (Fin m)} (hl : l = [])
    (F : JetPoint m n 1 → ℝ) (hle : l.length + 1 ≤ 1) (w' : JetPoint m n 1) :
    totalDerivList l F (truncJet hle w') = F w' := by
  subst hl; simp

/-- Smoothness preservation for `totalDerivList`. -/
theorem contDiff_totalDerivList {m n k : ℕ} {F : JetPoint m n 1 → ℝ}
    (hF : ContDiff ℝ (k : ℕ∞ω) F) (l : List (Fin m)) (hl : l.length ≤ k) :
    ContDiff ℝ ((k - l.length : ℕ) : ℕ∞ω) (totalDerivList l F) := by
  induction l with
  | nil => simpa [totalDerivList] using hF
  | cons i is ih =>
    have hstep : ContDiff ℝ (((k - (is.length + 1) : ℕ) + 1 : ℕ) : ℕ∞ω)
        (totalDerivList is F) := by
      have heq : (k - (is.length + 1) : ℕ) + 1 = k - is.length := by
        simp only [List.length_cons] at hl; omega
      rw [heq]; exact ih ((Nat.le_succ _).trans hl)
    rw [contDiff_iff_contDiffAt]; intro z
    exact contDiffAt_totalDeriv ((hstep.contDiffAt).of_le (by push_cast; rfl))

/-- Additivity of `totalDerivList` on `C^{|l|}` functions. -/
theorem totalDerivList_add {m n k : ℕ} {F G : JetPoint m n 1 → ℝ}
    (hF : ContDiff ℝ (k : ℕ∞ω) F) (hG : ContDiff ℝ (k : ℕ∞ω) G)
    (l : List (Fin m)) (hl : l.length ≤ k) (w : JetPoint m n (l.length + 1)) :
    totalDerivList l (fun z ↦ F z + G z) w = totalDerivList l F w + totalDerivList l G w := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    have hlen : is.length ≤ k := (Nat.le_succ _).trans hl
    have hd : ∀ {H : JetPoint m n 1 → ℝ}, ContDiff ℝ (k : ℕ∞ω) H →
        Differentiable ℝ (totalDerivList is H) := fun hH ↦
      ((contDiff_totalDerivList hH is hlen).of_le
        (by exact_mod_cast (by simp only [List.length_cons] at hl; omega :
          1 ≤ k - is.length))).differentiable one_ne_zero
    have hfun : totalDerivList is (fun z ↦ F z + G z) =
        fun z ↦ totalDerivList is F z + totalDerivList is G z := funext fun z ↦ ih hlen z
    change totalDeriv i (totalDerivList is (fun z ↦ F z + G z)) w = _
    rw [hfun, totalDeriv_add (hd hF _) (hd hG _)]; rfl

/-- Permutation invariance of `totalDerivList` on `C^{|l|}` functions. -/
theorem totalDerivList_perm {m n k : ℕ} {l₁ l₂ : List (Fin m)} (hp : l₁.Perm l₂)
    {F : JetPoint m n 1 → ℝ} (hF : ContDiff ℝ (k : ℕ∞ω) F) (hk : l₁.length ≤ k)
    (w : JetPoint m n (l₁.length + 1)) :
    totalDerivList l₁ F w = totalDerivList l₂ F (hp.length_eq ▸ w) := by
  induction hp generalizing k with
  | nil => rfl
  | @cons x l₁ l₂ hp' ih =>
    have hstep : ∀ {a b : ℕ} (hab : a = b) (G₁ : JetPoint m n (a + 1) → ℝ)
        (G₂ : JetPoint m n (b + 1) → ℝ), (∀ z, G₁ z = G₂ (hab ▸ z)) →
        ∀ (y : JetPoint m n ((a + 1) + 1)),
          totalDeriv x G₁ y = totalDeriv x G₂ (congrArg (· + 1) hab ▸ y) := by
      rintro a _ rfl G₁ G₂ hG y; rw [show G₁ = G₂ from funext hG]
    exact hstep hp'.length_eq (totalDerivList l₁ F) (totalDerivList l₂ F)
      (fun z ↦ ih hF ((Nat.le_succ _).trans hk) z) w
  | @swap x y l =>
    have hl2 : l.length + 2 ≤ k := by simpa [List.length_cons, Nat.add_assoc] using hk
    have hcd : ContDiff ℝ 2 (totalDerivList l F) :=
      (contDiff_totalDerivList hF l (by omega)).of_le
        (by exact_mod_cast (by omega : 2 ≤ k - l.length))
    exact totalDeriv_comm y x (totalDerivList l F) w hcd.contDiffAt
  | @trans l₁ l₂ l₃ hp₁₂ hp₂₃ ih₁ ih₂ =>
    have htrans := (ih₁ hF hk w).trans (ih₂ hF (hp₁₂.length_eq ▸ hk) (hp₁₂.length_eq ▸ w))
    have hcast : ∀ {a b c : ℕ} (hab : a = b) (hbc : b = c) (z : JetPoint m n (a + 1)),
        hbc ▸ (hab ▸ z) = (hab.trans hbc) ▸ z := by rintro a _ _ rfl rfl z; rfl
    simpa [hcast] using htrans

end TotalDerivOps

section LiftBase

/-- Lift a base-and-value function `g : ℝᵐ × ℝⁿ → ℝ` to any jet space `JetPoint m n r`. -/
def liftBase {m n r : ℕ} (g : (Fin m → ℝ) × (Fin n → ℝ) → ℝ) (w : JetPoint m n r) : ℝ :=
  g (w.1, w.2 0)

/-- Defining formula for `liftBase`. -/
theorem liftBase_def {m n r : ℕ} (g : (Fin m → ℝ) × (Fin n → ℝ) → ℝ) (w : JetPoint m n r) :
    liftBase g w = g (w.1, w.2 0) := rfl

@[simp] theorem liftBase_zero {m n r : ℕ} (w : JetPoint m n r) :
    liftBase (0 : (Fin m → ℝ) × (Fin n → ℝ) → ℝ) w = 0 := rfl

@[simp] theorem liftBase_const {m n r : ℕ} (c : ℝ) (w : JetPoint m n r) :
    liftBase (fun _ : (Fin m → ℝ) × (Fin n → ℝ) ↦ c) w = c := rfl

/-- Point-free version of `liftBase_zero`. -/
theorem liftBase_zero_fun {m n r : ℕ} :
    liftBase (m := m) (n := n) (r := r) (0 : (Fin m → ℝ) × (Fin n → ℝ) → ℝ) = fun _ ↦ 0 := rfl

/-- Point-free version of `liftBase_const`. -/
theorem liftBase_const_fun {m n r : ℕ} (c : ℝ) :
    liftBase (m := m) (n := n) (r := r) (fun _ ↦ c) = fun _ ↦ c := rfl

@[simp] theorem liftBase_truncJet {m n r s : ℕ} (hrs : r ≤ s)
    (g : (Fin m → ℝ) × (Fin n → ℝ) → ℝ) (w : JetPoint m n s) :
    liftBase g (truncJet hrs w) = liftBase g w := by simp [liftBase_def]

@[simp] theorem liftBase_jetLift {m n r : ℕ} (g : (Fin m → ℝ) × (Fin n → ℝ) → ℝ)
    (u : (Fin m → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) :
    liftBase g (jetLift m n r u x) = g (x, u x) := by simp [liftBase_def, jetLift_zero]

/-- Smoothness transfer along `liftBase`. -/
theorem contDiffAt_liftBase {m n r : ℕ} {k : ℕ∞ω}
    {g : (Fin m → ℝ) × (Fin n → ℝ) → ℝ} {w : JetPoint m n r}
    (hg : ContDiffAt ℝ k g (w.1, w.2 0)) :
    ContDiffAt ℝ k (liftBase g) w :=
  hg.comp w (baseProj (m := m) (n := n) (r := r)).contDiff.contDiffAt

/-- Smoothness of the lifted coordinate `p ↦ f p c`. -/
theorem contDiff_liftBase_coord {m n r d : ℕ} {k : ℕ∞ω}
    {f : (Fin m → ℝ) × (Fin n → ℝ) → Fin d → ℝ} (hf : ContDiff ℝ k f) (c : Fin d) :
    ContDiff ℝ k (liftBase (m := m) (n := n) (r := r) (fun p ↦ f p c)) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) c).contDiff.comp hf).comp
    baseProj.contDiff

/-- First-order total derivative of `liftBase g`:
`D_i(liftBase g)(w) = dg_{(w.1, w.2 0)}(e_i, u_{e_i})`. -/
theorem totalDeriv_liftBase {m n r : ℕ} (i : Fin m)
    {g : (Fin m → ℝ) × (Fin n → ℝ) → ℝ} {w : JetPoint m n (r + 1)}
    (hg : DifferentiableAt ℝ g (w.1, w.2 0)) :
    totalDeriv i (liftBase g) w =
      fderiv ℝ g (w.1, w.2 0) (Pi.single i 1, w.2 (JetMultiIndex.single i)) := by
  rw [totalDeriv_def]
  have hpi : baseProj (truncJet (Nat.le_succ r) w) = (w.1, w.2 0) := by ext <;> simp
  have hder := ((hpi ▸ hg).hasFDerivAt.comp (truncJet (Nat.le_succ r) w)
    (baseProj (m := m) (n := n) (r := r)).hasFDerivAt).fderiv
  rw [hpi] at hder
  change fderiv ℝ (g ∘ baseProj) (truncJet (Nat.le_succ r) w) _ = _
  rw [hder, comp_apply]; congr 1; ext <;> simp

/-- Coordinate expansion of `totalDeriv i (liftBase g) w` in independent and dependent
partial derivatives. -/
theorem totalDeriv_liftBase_eq_sum {m n r : ℕ} (i : Fin m)
    {g : (Fin m → ℝ) × (Fin n → ℝ) → ℝ} {w : JetPoint m n (r + 1)}
    (hg : DifferentiableAt ℝ g (w.1, w.2 0)) :
    totalDeriv i (liftBase g) w =
      fderiv ℝ g (w.1, w.2 0) (Pi.single i 1, 0) +
        ∑ α : Fin n, w.2 (JetMultiIndex.single i) α *
          fderiv ℝ g (w.1, w.2 0) (0, Pi.single α 1) := by
  rw [totalDeriv_liftBase i hg, fderiv_prod_coord_sum]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  congr 1; exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _

/-- Second-order total derivative `D_i D_j (liftBase g)` for `C^2` base functions `g`. -/
theorem totalDeriv_totalDeriv_liftBase {m n r : ℕ} (i j : Fin m)
    {g : (Fin m → ℝ) × (Fin n → ℝ) → ℝ} {w : JetPoint m n (r + 2)}
    (hg : ContDiffAt ℝ 2 g (w.1, w.2 0)) :
    totalDeriv i (totalDeriv j (liftBase g)) w =
      fderiv ℝ (fderiv ℝ g) (w.1, w.2 0)
          (Pi.single i 1, w.2 (JetMultiIndex.single i))
          (Pi.single j 1, w.2 (JetMultiIndex.single j)) +
        fderiv ℝ g (w.1, w.2 0) (0, w.2 ((JetMultiIndex.single j).addSingle i)) := by
  let z := truncJet (Nat.le_succ (r + 1)) w
  have hz0 : baseProj z = (w.1, w.2 0) := by simp [z]
  have hev : totalDeriv j (liftBase (r := r) g) =ᶠ[𝓝 z]
      fun y : JetPoint m n (r + 1) ↦
        fderiv ℝ g (baseProj y) (Pi.single j 1, y.2 (JetMultiIndex.single j)) :=
    ((baseProj (m := m) (n := n) (r := r + 1)).continuous.continuousAt.tendsto.eventually
      (hz0 ▸ hg.eventually (by norm_num))).mono fun y hy ↦
        totalDeriv_liftBase j (hy.differentiableAt (by norm_num))
  have h1 : HasFDerivAt (fun y : JetPoint m n (r + 1) ↦ fderiv ℝ g (baseProj y))
      ((fderiv ℝ (fderiv ℝ g) (w.1, w.2 0)).comp baseProj) z := by
    simpa [Function.comp_def] using
      (hz0 ▸ ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasFDerivAt).comp z (baseProj (m := m) (n := n) (r := r + 1)).hasFDerivAt
  let L₁ : JetPoint m n (r + 1) →L[ℝ] (Fin m → ℝ) × (Fin n → ℝ) :=
    (0 : JetPoint m n (r + 1) →L[ℝ] (Fin m → ℝ)).prod (jetVecCLM (JetMultiIndex.single j))
  have h2 : HasFDerivAt (fun y : JetPoint m n (r + 1) ↦
      ((Pi.single j 1 : Fin m → ℝ), y.2 (JetMultiIndex.single j))) L₁ z :=
    (hasFDerivAt_const (Pi.single j 1 : Fin m → ℝ) z).prodMk
      (jetVecCLM (JetMultiIndex.single j)).hasFDerivAt
  rw [totalDeriv_def, hev.fderiv_eq, (h1.clm_apply h2).fderiv]
  simp only [add_apply, comp_apply, flip_apply, hz0]
  have hb1 : baseProj (Pi.single i (1 : ℝ), jetShift i w) =
      (Pi.single i (1 : ℝ), w.2 (JetMultiIndex.single i)) := by ext <;> simp
  have hL1 : L₁ (Pi.single i (1 : ℝ), jetShift i w) =
      ((0 : Fin m → ℝ), w.2 ((JetMultiIndex.single j).addSingle i)) := by ext <;> simp [L₁]
  have hz1 : z.2 (JetMultiIndex.single j) = w.2 (JetMultiIndex.single j) := by simp [z]
  rw [hb1, hL1, hz1, add_comm]

/-- Third-order total derivative `D_i D_j D_k (liftBase g)` for `C^3` base functions `g`. -/
theorem totalDeriv_totalDeriv_totalDeriv_liftBase {m n r : ℕ} (i j k : Fin m)
    {g : (Fin m → ℝ) × (Fin n → ℝ) → ℝ} {w : JetPoint m n (r + 3)}
    (hg : ContDiffAt ℝ 3 g (w.1, w.2 0)) :
    totalDeriv i (totalDeriv j (totalDeriv k (liftBase g))) w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (w.1, w.2 0)
          (Pi.single i 1, w.2 (JetMultiIndex.single i))
          (Pi.single j 1, w.2 (JetMultiIndex.single j))
          (Pi.single k 1, w.2 (JetMultiIndex.single k)) +
        fderiv ℝ (fderiv ℝ g) (w.1, w.2 0)
          (Pi.single k 1, w.2 (JetMultiIndex.single k))
          (0, w.2 ((JetMultiIndex.single i).addSingle j)) +
        fderiv ℝ (fderiv ℝ g) (w.1, w.2 0)
          (Pi.single j 1, w.2 (JetMultiIndex.single j))
          (0, w.2 ((JetMultiIndex.single i).addSingle k)) +
        fderiv ℝ (fderiv ℝ g) (w.1, w.2 0)
          (Pi.single i 1, w.2 (JetMultiIndex.single i))
          (0, w.2 ((JetMultiIndex.single j).addSingle k)) +
        fderiv ℝ g (w.1, w.2 0)
          (0, w.2 (((JetMultiIndex.single k).addSingle j).addSingle i)) := by
  let z := truncJet (Nat.le_succ (r + 2)) w
  have hz0 : baseProj z = (w.1, w.2 0) := by simp [z]
  let P₁ (c : Fin m) : JetPoint m n (r + 2) →L[ℝ] (Fin m → ℝ) × (Fin n → ℝ) :=
    (0 : JetPoint m n (r + 2) →L[ℝ] (Fin m → ℝ)).prod (jetVecCLM (JetMultiIndex.single c))
  let P₂ : JetPoint m n (r + 2) →L[ℝ] (Fin m → ℝ) × (Fin n → ℝ) :=
    (0 : JetPoint m n (r + 2) →L[ℝ] (Fin m → ℝ)).prod
      (jetVecCLM ((JetMultiIndex.single k).addSingle j))
  have hev : totalDeriv j (totalDeriv k (liftBase (r := r) g)) =ᶠ[𝓝 z]
      fun y : JetPoint m n (r + 2) ↦
        fderiv ℝ (fderiv ℝ g) (baseProj y)
            (Pi.single j 1, y.2 (JetMultiIndex.single j))
            (Pi.single k 1, y.2 (JetMultiIndex.single k)) +
          fderiv ℝ g (baseProj y) (P₂ y) :=
    ((baseProj (m := m) (n := n) (r := r + 2)).continuous.continuousAt.tendsto.eventually
      (hz0 ▸ hg.eventually (by norm_num))).mono fun y hy ↦
        totalDeriv_totalDeriv_liftBase j k (hy.of_le (by norm_num))
  have hDg1 : ContDiffAt ℝ 2 (fderiv ℝ g) (w.1, w.2 0) := hg.fderiv_right (m := 2) (by norm_num)
  have hD2 : HasFDerivAt (fun y : JetPoint m n (r + 2) ↦ fderiv ℝ (fderiv ℝ g) (baseProj y))
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (w.1, w.2 0)).comp baseProj) z := by
    simpa [Function.comp_def] using
      (hz0 ▸ ((hDg1.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasFDerivAt).comp z (baseProj (m := m) (n := n) (r := r + 2)).hasFDerivAt
  have hD1 : HasFDerivAt (fun y : JetPoint m n (r + 2) ↦ fderiv ℝ g (baseProj y))
      ((fderiv ℝ (fderiv ℝ g) (w.1, w.2 0)).comp baseProj) z := by
    simpa [Function.comp_def] using
      (hz0 ▸ (hDg1.differentiableAt (by norm_num)).hasFDerivAt).comp z
        (baseProj (m := m) (n := n) (r := r + 2)).hasFDerivAt
  have hV (c : Fin m) : HasFDerivAt (fun y : JetPoint m n (r + 2) ↦
      ((Pi.single c 1 : Fin m → ℝ), y.2 (JetMultiIndex.single c))) (P₁ c) z :=
    (hasFDerivAt_const (Pi.single c 1 : Fin m → ℝ) z).prodMk
      (jetVecCLM (JetMultiIndex.single c)).hasFDerivAt
  have htot := ((hD2.clm_apply (hV j)).clm_apply (hV k)).fun_add (hD1.clm_apply P₂.hasFDerivAt)
  rw [totalDeriv_def, hev.fderiv_eq, htot.fderiv]
  simp only [add_apply, comp_apply, flip_apply, hz0]
  have hb1 : baseProj (Pi.single i (1 : ℝ), jetShift i w) =
      (Pi.single i (1 : ℝ), w.2 (JetMultiIndex.single i)) := by ext <;> simp
  have hP1 (c : Fin m) : P₁ c (Pi.single i (1 : ℝ), jetShift i w) =
      ((0 : Fin m → ℝ), w.2 ((JetMultiIndex.single c).addSingle i)) := by ext <;> simp [P₁]
  have hP2 : P₂ (Pi.single i (1 : ℝ), jetShift i w) =
      ((0 : Fin m → ℝ), w.2 (((JetMultiIndex.single k).addSingle j).addSingle i)) := by
    ext <;> simp [P₂]
  have hz1 (c : Fin m) : z.2 (JetMultiIndex.single c) = w.2 (JetMultiIndex.single c) := by simp [z]
  have hz2 : P₂ z = ((0 : Fin m → ℝ), w.2 ((JetMultiIndex.single k).addSingle j)) := by
    ext <;> simp [P₂, z]
  rw [hb1, hP1 j, hP1 k, hP2, hz1 j, hz1 k, hz2]
  have hcomm : ∀ (a b : Fin m),
      (JetMultiIndex.single (m := m) (r := r + 1) a).addSingle b =
        (JetMultiIndex.single (m := m) (r := r + 1) b).addSingle a := fun a b ↦ by
    ext t; simp [add_comm]
  have hs1 : fderiv ℝ (fderiv ℝ g) (w.1, w.2 0)
      ((0 : Fin m → ℝ), w.2 ((JetMultiIndex.single j).addSingle i))
      (Pi.single k 1, w.2 (JetMultiIndex.single k)) =
      fderiv ℝ (fderiv ℝ g) (w.1, w.2 0)
        (Pi.single k 1, w.2 (JetMultiIndex.single k))
        ((0 : Fin m → ℝ), w.2 ((JetMultiIndex.single i).addSingle j)) := by
    rw [hg.isSymmSndFDerivAt (by norm_num), hcomm j i]
  rw [hs1, hcomm k j, hcomm k i]; ring

/-- Total derivative of a weighted sum `∑ k, u^α_{J k} * H k` along coordinate `i`. -/
theorem totalDeriv_sum_jet_mul {m n r : ℕ} (i : Fin m) (α : Fin n)
    (J : Fin m → JetMultiIndex m r) (H : Fin m → JetPoint m n r → ℝ)
    (w : JetPoint m n (r + 1))
    (hH : ∀ k, DifferentiableAt ℝ (H k) (truncJet (Nat.le_succ r) w)) :
    totalDeriv i (fun z ↦ ∑ k : Fin m, z.2 (J k) α * H k z) w =
      ∑ k : Fin m, w.2 ((J k).addSingle i) α * H k (truncJet (Nat.le_succ r) w) +
        ∑ k : Fin m, w.2 ((J k).castLe (Nat.le_succ r)) α * totalDeriv i (H k) w := by
  have hd : ∀ k : Fin m, DifferentiableAt ℝ (fun z : JetPoint m n r ↦ z.2 (J k) α * H k z)
      (truncJet (Nat.le_succ r) w) := fun k ↦
    (show DifferentiableAt ℝ (fun z : JetPoint m n r ↦ z.2 (J k) α) _ from
      (jetCoordCLM (J k) α).differentiableAt).fun_mul (hH k)
  rw [totalDeriv_sum Finset.univ _ (fun k _ ↦ hd k)]
  have hterm : ∀ k : Fin m,
      totalDeriv i (fun z : JetPoint m n r ↦ z.2 (J k) α * H k z) w =
      w.2 ((J k).addSingle i) α * H k (truncJet (Nat.le_succ r) w) +
        w.2 ((J k).castLe (Nat.le_succ r)) α * totalDeriv i (H k) w := fun k ↦ by
    change totalDeriv i (fun z ↦ jetCoordCLM (J k) α z * H k z) w = _
    rw [totalDeriv_mul (jetCoordCLM (J k) α).differentiableAt (hH k)]
    change totalDeriv i (fun z ↦ z.2 (J k) α) w * H k (truncJet (Nat.le_succ r) w) +
      w.2 ((J k).castLe (Nat.le_succ r)) α * totalDeriv i (H k) w = _
    rw [totalDeriv_jet_coord]
  simp_rw [hterm, Finset.sum_add_distrib]

end LiftBase

end TotalDeriv

end Manifold
