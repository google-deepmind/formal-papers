module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import TauCeti.Order.Lattice.Submodular

import PaperLib.Optimization.Combinatorial.Greedy
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Signed Integer Base Polymatroids, Tight Lattices, and Herzog–Hibi Exchange

This module develops signed integer base polymatroids `BasePolymatroid α` on finite ground sets
`E : Finset α` without requiring `[DecidableEq α]` on the carrier or core operations:

* **Signed rank functions and constructors**: `BasePolymatroid`, `BasePolymatroid.ext`,
  `BasePolymatroid.ofFinsetRank`, `BasePolymatroid.ofClassicalRank`, `BasePolymatroid.empty`, and
  `BasePolymatroid.uniformTop`.
* **Integer bases, tight sets, and greedy rank recovery**: `BasePolymatroid.IsBase`,
  `BasePolymatroid.minCoord`, `BasePolymatroid.maxCoord`, `BasePolymatroid.coordRange`,
  `BasePolymatroid.basesFinset`, `BasePolymatroid.IsTight`, uncrossing (`IsTight.union`,
  `IsTight.inter`), chain-tight base existence (`exists_isBase_isTight_chain`), and rank recovery
  `BasePolymatroid.rk_eq_sup'_sum`.
* **Elementary steps, Kálmán's step lemma, and Herzog–Hibi exchange**:
  `BasePolymatroid.elemStep`, `BasePolymatroid.exists_elemStep_of_not_isTight`,
  `BasePolymatroid.exists_isBase_apply_eq_iff_mem_coordRange`,
  `BasePolymatroid.IsBasePolymatroidSet`, `BasePolymatroid.isBasePolymatroidSet_basesFinset`, and
  `BasePolymatroid.ofBaseSet`.
* **Symmetries**: translation `BasePolymatroid.translate`, duality (`Neg`, `InvolutiveNeg`), and
  coordinate pushforward `BasePolymatroid.mapEquiv`.

Coordinate slices, upper truncations, deletion/contraction minors, and bridges from nonnegative
`Polymatroid` and `Matroid` are developed in `PaperLib.Combinatorics.Polymatroid.Slice`.

## Main declarations

* `BasePolymatroid`, `BasePolymatroid.ext`, `BasePolymatroid.ofFinsetRank`,
  `BasePolymatroid.ofClassicalRank`, `BasePolymatroid.empty`, `BasePolymatroid.uniformTop`.
* `BasePolymatroid.IsBase`, `BasePolymatroid.minCoord`, `BasePolymatroid.maxCoord`,
  `BasePolymatroid.coordRange`, `BasePolymatroid.basesFinset`, `BasePolymatroid.IsTight`,
  `BasePolymatroid.IsTight.union`, `BasePolymatroid.IsTight.inter`,
  `BasePolymatroid.exists_isBase_isTight_chain`, `BasePolymatroid.rk_eq_sup'_sum`,
  `BasePolymatroid.ext_basesFinset`.
* `BasePolymatroid.elemStep`, `BasePolymatroid.isBase_elemStep_iff`,
  `BasePolymatroid.exists_elemStep_of_not_isTight`,
  `BasePolymatroid.exists_isBase_apply_eq_iff_mem_coordRange`,
  `BasePolymatroid.IsBasePolymatroidSet`, `BasePolymatroid.isBasePolymatroidSet_basesFinset`,
  `BasePolymatroid.ofBaseSet`, `BasePolymatroid.exists_basePolymatroid_iff_isBasePolymatroidSet`.
* `BasePolymatroid.translate`, `BasePolymatroid.instNeg`, `BasePolymatroid.instInvolutiveNeg`,
  `BasePolymatroid.mapEquiv`.

## References

* Xiaxia Guan, Xian'an Jin, Tamás Kálmán, *A deletion-contraction formula and monotonicity
  properties for the polymatroid Tutte polynomial*, arXiv:2309.13639 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

/-- A signed integer base polymatroid on finite ground set `E : Finset α`, equipped with a
normalized submodular rank function `rk : Finset α → ℤ` depending only on `E`-intersections. -/
structure BasePolymatroid (α : Type*) where
  /-- Finite ground set of the signed base polymatroid. -/
  E : Finset α
  /-- Signed integer rank function on finite subsets of `α`, local to `E`. -/
  rk : Finset α → ℤ
  /-- The empty set has rank `0`. -/
  rk_empty : rk ∅ = 0
  /-- Rank depends only on membership in the ground set `E`. -/
  rk_eq_of_inter_eq : ∀ ⦃X Y : Finset α⦄, (∀ e ∈ E, e ∈ X ↔ e ∈ Y) → rk X = rk Y
  /-- Submodularity on subsets of `E`, phrased membership-wise without `[DecidableEq α]`. -/
  rk_submod' : ∀ ⦃X Y I U : Finset α⦄, X ⊆ E → Y ⊆ E →
    (∀ e, e ∈ I ↔ e ∈ X ∧ e ∈ Y) → (∀ e, e ∈ U ↔ e ∈ X ∨ e ∈ Y) →
    rk I + rk U ≤ rk X + rk Y

attribute [simp, grind =] BasePolymatroid.rk_empty

namespace BasePolymatroid

/-! ### 1. Core Rank API and Canonical Constructors -/

section Basic
variable {α : Type*}

/-- Extensionality for signed base polymatroids: equal ground sets and equal rank on subsets of the
ground set. -/
@[ext] theorem ext {P Q : BasePolymatroid α} (hE : P.E = Q.E)
    (hrk : ∀ X ⊆ P.E, P.rk X = Q.rk X) : P = Q := by
  cases P with | mk EP rkP h0P hintP hsubP =>
  cases Q with | mk EQ rkQ h0Q hintQ hsubQ =>
  dsimp only at hE hrk
  subst hE
  congr
  funext X
  classical
  have hXP : rkP X = rkP (X ∩ EP) := hintP fun e he ↦ by simp [he]
  have hXQ : rkQ X = rkQ (X ∩ EP) := hintQ fun e he ↦ by simp [he]
  rw [hXP, hXQ]
  exact hrk (X ∩ EP) Finset.inter_subset_right

/-- Construct a `BasePolymatroid α` under `[DecidableEq α]` from a normalized submodular function
`f : Finset α → ℤ` on subsets of `E`, clamping off-ground elements via `X ∩ E`. -/
def ofFinsetRank [DecidableEq α] (E : Finset α) (f : Finset α → ℤ) (hf_empty : f ∅ = 0)
    (hf_submod : ∀ ⦃X Y⦄, X ⊆ E → Y ⊆ E → f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y) :
    BasePolymatroid α where
  E := E
  rk := fun X ↦ f (X ∩ E)
  rk_empty := by simp [hf_empty]
  rk_eq_of_inter_eq := fun X Y hXY ↦ congrArg f (by ext e; simp only [Finset.mem_inter]; grind)
  rk_submod' := fun X Y I U hXE hYE hI hU ↦ by
    obtain rfl : I = X ∩ Y := by ext e; simp [hI]
    obtain rfl : U = X ∪ Y := by ext e; simp [hU]
    rw [Finset.inter_eq_left.mpr (Finset.inter_subset_left.trans hXE),
      Finset.inter_eq_left.mpr (Finset.union_subset hXE hYE),
      Finset.inter_eq_left.mpr hXE, Finset.inter_eq_left.mpr hYE]
    exact hf_submod hXE hYE

/-- Ground set of `ofFinsetRank`. -/
@[simp, grind =] theorem ofFinsetRank_E [DecidableEq α] (E : Finset α) (f : Finset α → ℤ)
    (hf_empty : f ∅ = 0)
    (hf_submod : ∀ ⦃X Y⦄, X ⊆ E → Y ⊆ E → f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y) :
    (ofFinsetRank E f hf_empty hf_submod).E = E := rfl

/-- Clamped rank evaluation of `ofFinsetRank`. -/
@[simp, grind =] theorem ofFinsetRank_rk [DecidableEq α] (E : Finset α) (f : Finset α → ℤ)
    (hf_empty : f ∅ = 0)
    (hf_submod : ∀ ⦃X Y⦄, X ⊆ E → Y ⊆ E → f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y)
    (X : Finset α) :
    (ofFinsetRank E f hf_empty hf_submod).rk X = f (X ∩ E) := rfl

/-- Rank evaluation of `ofFinsetRank` on subsets of `E`. -/
theorem ofFinsetRank_rk_of_subset [DecidableEq α] (E : Finset α) (f : Finset α → ℤ)
    (hf_empty : f ∅ = 0)
    (hf_submod : ∀ ⦃X Y⦄, X ⊆ E → Y ⊆ E → f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y)
    {X : Finset α} (hX : X ⊆ E) :
    (ofFinsetRank E f hf_empty hf_submod).rk X = f X := by
  rw [ofFinsetRank_rk, Finset.inter_eq_left.mpr hX]

/-- Construct a `BasePolymatroid α` without `[DecidableEq α]` from a normalized
membership-submodular function `f : Finset α → ℤ` on subsets of `E`. -/
noncomputable def ofClassicalRank (E : Finset α) (f : Finset α → ℤ) (hf_empty : f ∅ = 0)
    (hf_submod : ∀ ⦃X Y I U : Finset α⦄, X ⊆ E → Y ⊆ E →
      (∀ e, e ∈ I ↔ e ∈ X ∧ e ∈ Y) → (∀ e, e ∈ U ↔ e ∈ X ∨ e ∈ Y) →
      f I + f U ≤ f X + f Y) : BasePolymatroid α where
  E := E
  rk := fun X ↦ f (E.filter (fun e ↦ @Decidable.decide (e ∈ X) (Classical.dec _)))
  rk_empty := by simp [hf_empty]
  rk_eq_of_inter_eq := fun X Y hXY ↦ congrArg f <| Finset.filter_congr fun e he ↦ by
    simp [hXY e he]
  rk_submod' := fun X Y I U hXE hYE hI hU ↦ by
    have hflt : ∀ {S : Finset α}, S ⊆ E →
        E.filter (fun e ↦ @Decidable.decide (e ∈ S) (Classical.dec _)) = S := fun {S} hSE ↦ by
      ext e
      simp only [Finset.mem_filter, decide_eq_true_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hSE h, h⟩⟩
    rw [hflt (fun e he ↦ hXE ((hI e).mp he).1),
      hflt (fun e he ↦ ((hU e).mp he).elim (fun h ↦ hXE h) (fun h ↦ hYE h)),
      hflt hXE, hflt hYE]
    exact hf_submod hXE hYE hI hU

/-- Ground set of `ofClassicalRank`. -/
@[simp, grind =] theorem ofClassicalRank_E (E : Finset α) (f : Finset α → ℤ) (hf_empty : f ∅ = 0)
    (hf_submod : ∀ ⦃X Y I U : Finset α⦄, X ⊆ E → Y ⊆ E →
      (∀ e, e ∈ I ↔ e ∈ X ∧ e ∈ Y) → (∀ e, e ∈ U ↔ e ∈ X ∨ e ∈ Y) →
      f I + f U ≤ f X + f Y) :
    (ofClassicalRank E f hf_empty hf_submod).E = E := rfl

/-- Clamped rank evaluation of `ofClassicalRank` under `[DecidableEq α]`. -/
@[simp, grind =] theorem ofClassicalRank_rk [DecidableEq α] (E : Finset α) (f : Finset α → ℤ)
    (hf_empty : f ∅ = 0)
    (hf_submod : ∀ ⦃X Y I U : Finset α⦄, X ⊆ E → Y ⊆ E →
      (∀ e, e ∈ I ↔ e ∈ X ∧ e ∈ Y) → (∀ e, e ∈ U ↔ e ∈ X ∨ e ∈ Y) →
      f I + f U ≤ f X + f Y) (X : Finset α) :
    (ofClassicalRank E f hf_empty hf_submod).rk X = f (X ∩ E) := by
  change f (E.filter (fun e ↦ @Decidable.decide (e ∈ X) (Classical.dec _))) = f (X ∩ E)
  congr 1
  ext e
  simp [and_comm]

/-- Rank evaluation of `ofClassicalRank` on subsets of `E` (requiring no `[DecidableEq α]`). -/
theorem ofClassicalRank_rk_of_subset (E : Finset α) (f : Finset α → ℤ) (hf_empty : f ∅ = 0)
    (hf_submod : ∀ ⦃X Y I U : Finset α⦄, X ⊆ E → Y ⊆ E →
      (∀ e, e ∈ I ↔ e ∈ X ∧ e ∈ Y) → (∀ e, e ∈ U ↔ e ∈ X ∨ e ∈ Y) →
      f I + f U ≤ f X + f Y) {X : Finset α} (hX : X ⊆ E) :
    (ofClassicalRank E f hf_empty hf_submod).rk X = f X := by
  classical rw [ofClassicalRank_rk, Finset.inter_eq_left.mpr hX]

/-- Intersecting with the ground set on the right preserves `rk`. -/
@[simp, grind =] theorem rk_inter_E [DecidableEq α] (P : BasePolymatroid α) (X : Finset α) :
    P.rk (X ∩ P.E) = P.rk X :=
  P.rk_eq_of_inter_eq fun e he ↦ by simp [he]

/-- Intersecting with the ground set on the left preserves `rk`. -/
@[simp, grind =] theorem rk_E_inter [DecidableEq α] (P : BasePolymatroid α) (X : Finset α) :
    P.rk (P.E ∩ X) = P.rk X :=
  P.rk_eq_of_inter_eq fun e he ↦ by simp [he]

/-- Any set disjoint from `P.E` has rank `0`. -/
theorem rk_eq_zero_of_disjoint (P : BasePolymatroid α) {X : Finset α} (hX : Disjoint X P.E) :
    P.rk X = 0 := by
  rw [P.rk_eq_of_inter_eq (Y := ∅) fun e he ↦ ?_, P.rk_empty]
  simp [Finset.disjoint_right.mp hX he]

/-- Unconditional submodularity of `P.rk` across all finite subsets `X, Y : Finset α`. -/
theorem rk_submod [DecidableEq α] (P : BasePolymatroid α) (X Y : Finset α) :
    P.rk (X ∩ Y) + P.rk (X ∪ Y) ≤ P.rk X + P.rk Y := by
  have h := P.rk_submod' (X := X ∩ P.E) (Y := Y ∩ P.E)
    (I := (X ∩ Y) ∩ P.E) (U := (X ∪ Y) ∩ P.E)
    Finset.inter_subset_right Finset.inter_subset_right
    (fun e ↦ by simp only [Finset.mem_inter]; tauto)
    (fun e ↦ by simp only [Finset.mem_inter, Finset.mem_union]; tauto)
  simpa only [rk_inter_E] using h

/-- `P.rk` satisfies `TauCeti.IsSubmodular` on the lattice `Finset α`. -/
theorem isSubmodular_rk [DecidableEq α] (P : BasePolymatroid α) : TauCeti.IsSubmodular P.rk :=
  (TauCeti.isSubmodular_def P.rk).mpr fun X Y ↦ (add_comm _ _).trans_le (P.rk_submod X Y)

/-- Disjoint subadditivity of `P.rk` (without assuming monotonicity or nonnegativity). -/
theorem rk_union_le_add [DecidableEq α] (P : BasePolymatroid α) {X Y : Finset α}
    (hXY : Disjoint X Y) : P.rk (X ∪ Y) ≤ P.rk X + P.rk Y :=
  submodular_union_le_add_of_disjoint P.rk_empty P.isSubmodular_rk hXY

/-- Singleton sum upper bound `P.rk X ≤ ∑ e ∈ X, P.rk {e}` for all `X : Finset α`. -/
theorem rk_le_sum_singleton (P : BasePolymatroid α) (X : Finset α) :
    P.rk X ≤ ∑ e ∈ X, P.rk {e} := by
  classical exact submodular_le_sum_singleton P.rk_empty P.isSubmodular_rk X

/-- The empty base polymatroid on `α`, with `E = ∅` and identically zero rank. -/
def empty (α : Type*) : BasePolymatroid α where
  E := ∅
  rk := fun _ ↦ 0
  rk_empty := rfl
  rk_eq_of_inter_eq := fun _ _ _ ↦ rfl
  rk_submod' := fun _ _ _ _ _ _ _ _ ↦ by simp

/-- Ground set of `empty α`. -/
@[simp, grind =] theorem empty_E : (empty α).E = ∅ := rfl

/-- Rank function of `empty α`. -/
@[simp, grind =] theorem empty_rk (X : Finset α) : (empty α).rk X = 0 := rfl

/-- The uniform-cap top base polymatroid on `E` of nonnegative height `d`, with `rk ∅ = 0` and
`rk I = d` whenever `I` meets `E`. -/
noncomputable def uniformTop (E : Finset α) (d : ℤ) (hd : 0 ≤ d) : BasePolymatroid α where
  E := E
  rk := fun I ↦ @ite ℤ (∃ e ∈ E, e ∈ I) (Classical.dec _) d 0
  rk_empty := by simp
  rk_eq_of_inter_eq := fun X Y hXY ↦ by
    have hiff : (∃ e ∈ E, e ∈ X) ↔ (∃ e ∈ E, e ∈ Y) :=
      ⟨fun ⟨e, heE, heX⟩ ↦ ⟨e, heE, (hXY e heE).mp heX⟩,
        fun ⟨e, heE, heY⟩ ↦ ⟨e, heE, (hXY e heE).mpr heY⟩⟩
    by_cases hX : ∃ e ∈ E, e ∈ X
    · have hY : ∃ e ∈ E, e ∈ Y := hiff.mp hX
      simp [hX, hY]
    · have hY : ¬ ∃ e ∈ E, e ∈ Y := mt hiff.mpr hX
      simp [hX, hY]
  rk_submod' := fun X Y I U _ _ hI hU ↦ by
    classical
    by_cases hI' : ∃ e ∈ E, e ∈ I
    · rcases hI' with ⟨e, heE, heI⟩
      have heX := ((hI e).mp heI).1
      have heY := ((hI e).mp heI).2
      have hU' : ∃ e ∈ E, e ∈ U := ⟨e, heE, (hU e).mpr (Or.inl heX)⟩
      have hX' : ∃ e ∈ E, e ∈ X := ⟨e, heE, heX⟩
      have hY' : ∃ e ∈ E, e ∈ Y := ⟨e, heE, heY⟩
      have hI'' : ∃ e ∈ E, e ∈ I := ⟨e, heE, heI⟩
      simp [hI'', hU', hX', hY']
    · split_ifs
      all_goals try omega
      obtain ⟨e, heE, heU⟩ : ∃ e ∈ E, e ∈ U := by assumption
      rcases (hU e).mp heU with heX | heY
      · have : ∃ e ∈ E, e ∈ X := ⟨e, heE, heX⟩; tauto
      · have : ∃ e ∈ E, e ∈ Y := ⟨e, heE, heY⟩; tauto

/-- Ground set of `uniformTop E d hd`. -/
@[simp, grind =] theorem uniformTop_E (E : Finset α) (d : ℤ) (hd : 0 ≤ d) :
    (uniformTop E d hd).E = E := rfl

/-- Rank of `uniformTop E d hd` when `I` meets `E`. -/
theorem uniformTop_rk_of_exists {E : Finset α} {d : ℤ} (hd : 0 ≤ d) {I : Finset α}
    (hI : ∃ e ∈ E, e ∈ I) : (uniformTop E d hd).rk I = d := by
  change @ite ℤ (∃ e ∈ E, e ∈ I) (Classical.dec _) d 0 = d
  simp [hI]

/-- Rank of `uniformTop E d hd` on a singleton `{e}` with `e ∈ E`. -/
@[simp] theorem uniformTop_rk_singleton {E : Finset α} {d : ℤ} (hd : 0 ≤ d) {e : α} (he : e ∈ E) :
    (uniformTop E d hd).rk {e} = d :=
  uniformTop_rk_of_exists hd ⟨e, he, Finset.mem_singleton_self e⟩

end Basic

/-! ### 2. Integer Bases, Tight Sets, and Greedy Rank Recovery -/

section BasesAndTight
variable {α : Type*}

/-- `a : α → ℤ` is an integer *base* of `P` if it vanishes outside `P.E`, satisfies
`∑ e ∈ I, a e ≤ P.rk I` on all subsets `I ⊆ P.E`, and saturates `∑ e ∈ P.E, a e = P.rk P.E`. -/
def IsBase (P : BasePolymatroid α) (a : α → ℤ) : Prop :=
  (∀ e ∉ P.E, a e = 0) ∧ (∀ I ⊆ P.E, ∑ e ∈ I, a e ≤ P.rk I) ∧ ∑ e ∈ P.E, a e = P.rk P.E

/-- Definitional unfolding of `IsBase`. -/
theorem isBase_def (P : BasePolymatroid α) (a : α → ℤ) :
    P.IsBase a ↔
      (∀ e ∉ P.E, a e = 0) ∧ (∀ I ⊆ P.E, ∑ e ∈ I, a e ≤ P.rk I) ∧ ∑ e ∈ P.E, a e = P.rk P.E :=
  Iff.rfl

/-- Every base of `P` vanishes outside `P.E`. -/
theorem IsBase.apply_eq_zero_of_notMem {P : BasePolymatroid α} {a : α → ℤ} (ha : P.IsBase a)
    {e : α} (he : e ∉ P.E) : a e = 0 := ha.1 e he

/-- Subset rank bound `∑ e ∈ I, a e ≤ P.rk I` for `I ⊆ P.E`. -/
theorem IsBase.sum_le_rk_of_subset {P : BasePolymatroid α} {a : α → ℤ} (ha : P.IsBase a)
    {I : Finset α} (hI : I ⊆ P.E) : ∑ e ∈ I, a e ≤ P.rk I := ha.2.1 I hI

/-- Unconditional subset rank bound `∑ e ∈ I, a e ≤ P.rk I` for all `I : Finset α`. -/
theorem IsBase.sum_le_rk {P : BasePolymatroid α} {a : α → ℤ} (ha : P.IsBase a) (I : Finset α) :
    ∑ e ∈ I, a e ≤ P.rk I := by
  classical
  have hsum : ∑ e ∈ I, a e = ∑ e ∈ I ∩ P.E, a e :=
    (Finset.sum_subset Finset.inter_subset_left fun e heI heIE ↦
      ha.apply_eq_zero_of_notMem fun heE ↦ heIE (Finset.mem_inter.mpr ⟨heI, heE⟩)).symm
  rw [hsum, ← P.rk_inter_E I]
  exact ha.sum_le_rk_of_subset Finset.inter_subset_right

/-- Ground-set saturation `∑ e ∈ P.E, a e = P.rk P.E` for any base `a` of `P`. -/
theorem IsBase.sum_ground_eq_rk {P : BasePolymatroid α} {a : α → ℤ} (ha : P.IsBase a) :
    ∑ e ∈ P.E, a e = P.rk P.E := ha.2.2

/-- Lower coordinate bound `α_t = P.rk P.E - P.rk (P.E \ {t})` at `t`. -/
noncomputable def minCoord (P : BasePolymatroid α) (t : α) : ℤ :=
  P.rk P.E - P.rk (@Finset.erase α (Classical.decEq α) P.E t)

/-- Definitional unfolding of `minCoord`. -/
theorem minCoord_def (P : BasePolymatroid α) (t : α) :
    P.minCoord t = P.rk P.E - P.rk (@Finset.erase α (Classical.decEq α) P.E t) := rfl

/-- `[DecidableEq α]` formula for `minCoord`. -/
@[simp, grind =] theorem minCoord_eq [DecidableEq α] (P : BasePolymatroid α) (t : α) :
    P.minCoord t = P.rk P.E - P.rk (P.E.erase t) := by
  rw [minCoord_def, Subsingleton.elim (Classical.decEq α) inferInstance]

/-- Upper coordinate bound `β_t = P.rk {t}` at `t`. -/
def maxCoord (P : BasePolymatroid α) (t : α) : ℤ := P.rk {t}

/-- Definitional unfolding of `maxCoord`. -/
theorem maxCoord_def (P : BasePolymatroid α) (t : α) : P.maxCoord t = P.rk {t} := rfl

/-- Evaluation of `maxCoord`. -/
@[simp, grind =] theorem maxCoord_apply (P : BasePolymatroid α) (t : α) :
    P.maxCoord t = P.rk {t} := rfl

/-- Integer coordinate interval `T_t = [α_t, β_t]` of `P` at `t`. -/
noncomputable def coordRange (P : BasePolymatroid α) (t : α) : Finset ℤ :=
  Finset.Icc (P.minCoord t) (P.maxCoord t)

/-- Definitional unfolding of `coordRange`. -/
theorem coordRange_def (P : BasePolymatroid α) (t : α) :
    P.coordRange t = Finset.Icc (P.minCoord t) (P.maxCoord t) := rfl

/-- Membership characterization for `coordRange`. -/
@[simp, grind =] theorem mem_coordRange_iff {P : BasePolymatroid α} {t : α} {j : ℤ} :
    j ∈ P.coordRange t ↔ P.minCoord t ≤ j ∧ j ≤ P.maxCoord t := Finset.mem_Icc

/-- Every base coordinate at `t ∈ P.E` is bounded below by `P.minCoord t`. -/
theorem IsBase.minCoord_le {P : BasePolymatroid α} {a : α → ℤ} (ha : P.IsBase a) {t : α}
    (ht : t ∈ P.E) : P.minCoord t ≤ a t := by
  classical
  rw [minCoord_eq, ← ha.sum_ground_eq_rk, ← Finset.add_sum_erase P.E a ht]
  have hle := ha.sum_le_rk_of_subset (Finset.erase_subset t P.E)
  omega

/-- Every base coordinate at `t` is bounded above by `P.maxCoord t`. -/
theorem IsBase.le_maxCoord {P : BasePolymatroid α} {a : α → ℤ} (ha : P.IsBase a) (t : α) :
    a t ≤ P.maxCoord t := by
  simpa [maxCoord_def] using ha.sum_le_rk {t}

/-- Every base coordinate at `t ∈ P.E` lies in `P.coordRange t`. -/
theorem IsBase.mem_coordRange {P : BasePolymatroid α} {a : α → ℤ} (ha : P.IsBase a) {t : α}
    (ht : t ∈ P.E) : a t ∈ P.coordRange t :=
  mem_coordRange_iff.mpr ⟨ha.minCoord_le ht, ha.le_maxCoord t⟩

/-- Finite set of all integer bases of `P`. -/
noncomputable def basesFinset (P : BasePolymatroid α) : Finset (α → ℤ) :=
  let extFun : (P.E → ℤ) → α → ℤ := fun g e ↦
    @dite _ (e ∈ P.E) (Classical.dec _) (fun he ↦ g ⟨e, he⟩) (fun _ ↦ 0)
  have hext_inj : Function.Injective extFun := fun g₁ g₂ h ↦ by
    ext ⟨e, he⟩; have heq := congrFun h e; dsimp only [extFun] at heq; split_ifs at heq; exact heq
  let box : Finset (P.E → ℤ) := @Fintype.piFinset P.E (Classical.decEq P.E) _
    (fun _ ↦ ℤ) (fun e ↦ P.coordRange e.val)
  @Finset.filter (α → ℤ) P.IsBase (Classical.decPred _) (box.map ⟨extFun, hext_inj⟩)

/-- Definitional unfolding of `basesFinset`. -/
theorem basesFinset_def (P : BasePolymatroid α) : P.basesFinset =
    let extFun : (P.E → ℤ) → α → ℤ := fun g e ↦
      @dite _ (e ∈ P.E) (Classical.dec _) (fun he ↦ g ⟨e, he⟩) (fun _ ↦ 0)
    let box : Finset (P.E → ℤ) := @Fintype.piFinset P.E (Classical.decEq P.E) _
      (fun _ ↦ ℤ) (fun e ↦ P.coordRange e.val)
    @Finset.filter (α → ℤ) P.IsBase (Classical.decPred _)
      (box.map ⟨extFun, fun g₁ g₂ h ↦ by
        ext ⟨e, he⟩; have heq := congrFun h e; dsimp only [extFun] at heq; split_ifs at heq
        exact heq⟩) := rfl

/-- Membership characterization for `P.basesFinset`. -/
@[simp, grind =] theorem mem_basesFinset_iff {P : BasePolymatroid α} {a : α → ℤ} :
    a ∈ P.basesFinset ↔ P.IsBase a := by
  rw [basesFinset_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  refine ⟨fun h ↦ h.2, fun ha ↦ ⟨Finset.mem_map.mpr ⟨fun e ↦ a e.val, ?_, ?_⟩, ha⟩⟩
  · rw [@Fintype.mem_piFinset P.E (Classical.decEq P.E)]
    exact fun e ↦ ha.mem_coordRange e.property
  · ext e
    change @dite _ (e ∈ P.E) (Classical.dec _) (fun _ ↦ a e) (fun _ ↦ 0) = a e
    split_ifs with he <;> [rfl; exact (ha.apply_eq_zero_of_notMem he).symm]

/-- The empty base polymatroid has unique integer base `0`. -/
@[simp, grind =] theorem empty_basesFinset : (empty α).basesFinset = {0} := by
  ext a
  simp only [mem_basesFinset_iff, isBase_def, empty_E, Finset.notMem_empty, not_false_eq_true,
    forall_const, Finset.subset_empty, forall_eq, Finset.sum_empty, empty_rk, le_refl, and_self,
    and_true, Finset.mem_singleton, funext_iff, Pi.zero_apply]

/-- A subset `I` is *tight* (`I ∈ ℐ_P(a)`) for `a` if `I ⊆ P.E` and `∑ e ∈ I, a e = P.rk I`. -/
def IsTight (P : BasePolymatroid α) (a : α → ℤ) (I : Finset α) : Prop :=
  I ⊆ P.E ∧ ∑ e ∈ I, a e = P.rk I

/-- Definitional unfolding of `IsTight`. -/
theorem isTight_def (P : BasePolymatroid α) (a : α → ℤ) (I : Finset α) :
    P.IsTight a I ↔ I ⊆ P.E ∧ ∑ e ∈ I, a e = P.rk I := Iff.rfl

/-- The empty set is tight for every vector `a`. -/
@[simp] theorem isTight_empty (P : BasePolymatroid α) (a : α → ℤ) : P.IsTight a ∅ :=
  ⟨Finset.empty_subset _, by simp⟩

/-- The ground set `P.E` is tight for every base `a` of `P`. -/
theorem IsBase.isTight_ground {P : BasePolymatroid α} {a : α → ℤ} (ha : P.IsBase a) :
    P.IsTight a P.E :=
  ⟨Finset.Subset.refl _, ha.sum_ground_eq_rk⟩

/-- For any base `a` of `P`, tight sets are closed under binary union. -/
theorem IsTight.union [DecidableEq α] {P : BasePolymatroid α} {a : α → ℤ} (ha : P.IsBase a)
    {I J : Finset α} (hI : P.IsTight a I) (hJ : P.IsTight a J) : P.IsTight a (I ∪ J) :=
  ⟨Finset.union_subset hI.1 hJ.1, isTightSet_iff.mp <|
    (isTightSet_iff.mpr hI.2).union P.isSubmodular_rk
      (mem_extendedPolymatroid_iff.mpr ha.sum_le_rk) (isTightSet_iff.mpr hJ.2)⟩

/-- For any base `a` of `P`, tight sets are closed under binary intersection. -/
theorem IsTight.inter [DecidableEq α] {P : BasePolymatroid α} {a : α → ℤ} (ha : P.IsBase a)
    {I J : Finset α} (hI : P.IsTight a I) (hJ : P.IsTight a J) : P.IsTight a (I ∩ J) :=
  ⟨Finset.inter_subset_left.trans hI.1, isTightSet_iff.mp <|
    (isTightSet_iff.mpr hI.2).inter P.isSubmodular_rk
      (mem_extendedPolymatroid_iff.mpr ha.sum_le_rk) (isTightSet_iff.mpr hJ.2)⟩

private lemma isTight_biUnion [DecidableEq α] {ι : Type*} {P : BasePolymatroid α} {a : α → ℤ}
    (ha : P.IsBase a) (S : Finset ι) (F : ι → Finset α)
    (hF : ∀ x ∈ S, P.IsTight a (F x)) : P.IsTight a (S.biUnion F) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S' hxS ih =>
    rw [Finset.biUnion_insert]
    exact (hF x (Finset.mem_insert_self x S')).union ha
      (ih fun y hy ↦ hF y (Finset.mem_insert_of_mem hy))

private lemma isTight_inf' [DecidableEq α] {ι : Type*} {P : BasePolymatroid α} {a : α → ℤ}
    (ha : P.IsBase a) {S : Finset ι} (hS : S.Nonempty) (F : ι → Finset α)
    (hF : ∀ x ∈ S, P.IsTight a (F x)) : P.IsTight a (S.inf' hS F) := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton x => simpa using hF x (Finset.mem_singleton_self x)
  | cons x S' hxS hne ih =>
    rw [Finset.inf'_cons hne]
    exact (hF x (Finset.mem_cons_self x S')).inter ha
      (ih fun y hy ↦ hF y (Finset.mem_cons_of_mem hy))

private lemma mem_inf'_finset [DecidableEq α] {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    (F : ι → Finset α) {e : α} : e ∈ S.inf' hS F ↔ ∀ x ∈ S, e ∈ F x := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton x => simp
  | cons x S' hxS hne ih =>
    rw [Finset.inf'_cons hne]
    exact ⟨fun h y hy ↦ (Finset.mem_cons.mp hy).elim (fun hyx ↦ hyx ▸ (Finset.mem_inter.mp h).1)
        fun hyS ↦ ih.mp (Finset.mem_inter.mp h).2 y hyS,
      fun h ↦ Finset.mem_inter.mpr ⟨h x (Finset.mem_cons_self x S'),
        ih.mpr fun y hy ↦ h y (Finset.mem_cons_of_mem hy)⟩⟩

/-- For any nested pair `I ⊆ J ⊆ P.E`, Edmonds' greedy algorithm produces an integer base `a` of `P`
for which both `I` and `J` are simultaneously tight. -/
theorem exists_isBase_isTight_chain (P : BasePolymatroid α) {I J : Finset α}
    (hIJ : I ⊆ J) (hJE : J ⊆ P.E) :
    ∃ a ∈ P.basesFinset, P.IsTight a I ∧ P.IsTight a J := by
  classical
  let emb : ↥P.E ↪ α := Function.Embedding.subtype (· ∈ P.E)
  let f' : Finset ↥P.E → ℤ := fun S ↦ P.rk (S.map emb)
  have hf'0 : f' ∅ = 0 := by simp [f']
  have hf'sub : TauCeti.IsSubmodular f' := by
    rw [TauCeti.isSubmodular_def]
    intro S T
    change P.rk ((S ∪ T).map emb) + P.rk ((S ∩ T).map emb) ≤ P.rk (S.map emb) + P.rk (T.map emb)
    rw [Finset.map_union, Finset.map_inter, add_comm]
    exact P.rk_submod _ _
  let w : ↥P.E → ℤ := fun x ↦ (if x.val ∈ I then 1 else 0) + (if x.val ∈ J then 1 else 0)
  obtain ⟨σ, hwσ⟩ := exists_equiv_antitone w
  let g := greedyVec f' σ
  have hgB : g ∈ basePolyhedron f' := greedyVec_mem_basePolyhedron hf'0 hf'sub σ
  let toSub : Finset α → Finset ↥P.E := fun S ↦ Finset.univ.filter (fun x : ↥P.E ↦ x.val ∈ S)
  have hmap : ∀ {S : Finset α}, S ⊆ P.E → (toSub S).map emb = S := fun {S} hSE ↦ by
    ext e
    simp only [toSub, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
      Function.Embedding.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨x, _, hxS, hxe⟩ ↦ hxe ▸ hxS, fun heS ↦ ⟨e, hSE heS, heS, rfl⟩⟩
  let a : α → ℤ := fun e ↦ if he : e ∈ P.E then g ⟨e, he⟩ else 0
  have hsum_eq : ∀ {S : Finset α}, S ⊆ P.E → ∑ e ∈ S, a e = ∑ x ∈ toSub S, g x := by
    intro S hSE
    conv_lhs => rw [← hmap hSE, Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [a, emb, x.property]
  have haBase : P.IsBase a := by
    refine ⟨fun e he ↦ by simp [a, he], fun S hSE ↦ ?_, ?_⟩
    · rw [hsum_eq hSE]
      exact (mem_extendedPolymatroid_iff.mp (mem_basePolyhedron_iff.mp hgB).1 (toSub S)).trans_eq
        (by simp [f', hmap hSE])
    · have huniv : toSub P.E = Finset.univ := by ext x; simp [toSub]
      rw [hsum_eq (Finset.Subset.refl P.E), huniv, (mem_basePolyhedron_iff.mp hgB).2]
      simp [f', ← huniv, hmap (Finset.Subset.refl P.E)]
  obtain ⟨hkI, hpreI⟩ := chainPrefix_eq_of_gt σ w hwσ (toSub I) fun x hx y hy ↦ by
    simp only [toSub, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have hxJ : x.val ∈ J := hIJ hx
    by_cases hyJ : y.val ∈ J <;> simp [w, hx, hxJ, hy, hyJ]
  obtain ⟨hkJ, hpreJ⟩ := chainPrefix_eq_of_gt σ w hwσ (toSub J) fun x hx y hy ↦ by
    simp only [toSub, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have hyI : y.val ∉ I := fun h ↦ hy (hIJ h)
    by_cases hxI : x.val ∈ I <;> simp [w, hx, hxI, hy, hyI]
  have htI : P.IsTight a I := by
    refine ⟨hIJ.trans hJE, ?_⟩
    have h1 := isTightSet_iff.mp (isTightSet_greedyVec_chainPrefix hf'0 σ ⟨(toSub I).card, hkI⟩)
    rw [hpreI] at h1
    rw [hsum_eq (hIJ.trans hJE), h1]
    simp [f', hmap (hIJ.trans hJE)]
  have htJ : P.IsTight a J := by
    refine ⟨hJE, ?_⟩
    have h1 := isTightSet_iff.mp (isTightSet_greedyVec_chainPrefix hf'0 σ ⟨(toSub J).card, hkJ⟩)
    rw [hpreJ] at h1
    rw [hsum_eq hJE, h1]
    simp [f', hmap hJE]
  exact ⟨a, mem_basesFinset_iff.mpr haBase, htI, htJ⟩

/-- Every subset `I ⊆ P.E` is tight for at least one integer base `a ∈ P.basesFinset`. -/
theorem exists_isBase_isTight (P : BasePolymatroid α) {I : Finset α} (hI : I ⊆ P.E) :
    ∃ a ∈ P.basesFinset, P.IsTight a I := by
  obtain ⟨a, ha, htI, _⟩ := P.exists_isBase_isTight_chain (Finset.Subset.refl I) hI
  exact ⟨a, ha, htI⟩

/-- Every signed integer base polymatroid has at least one integer base. -/
theorem basesFinset_nonempty (P : BasePolymatroid α) : P.basesFinset.Nonempty := by
  obtain ⟨a, ha, _⟩ := P.exists_isBase_isTight (Finset.empty_subset P.E)
  exact ⟨a, ha⟩

/-- **Rank Recovery Formula**: on `I ⊆ P.E`, `P.rk I = max_{a ∈ P} ∑_{e ∈ I} a e`. -/
theorem rk_eq_sup'_sum (P : BasePolymatroid α) {I : Finset α} (hI : I ⊆ P.E) :
    P.rk I = P.basesFinset.sup' P.basesFinset_nonempty (fun a ↦ ∑ e ∈ I, a e) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun a ha ↦
    (mem_basesFinset_iff.mp ha).sum_le_rk_of_subset hI)
  obtain ⟨a, ha, ht⟩ := P.exists_isBase_isTight hI
  exact ht.2.symm.trans_le (Finset.le_sup' (fun b : α → ℤ ↦ ∑ e ∈ I, b e) ha)

/-- Two base polymatroids on the same ground set with the same integer bases are equal. -/
theorem ext_basesFinset {P Q : BasePolymatroid α} (hE : P.E = Q.E)
    (hB : P.basesFinset = Q.basesFinset) : P = Q := by
  refine ext hE fun I hI ↦ ?_
  rw [P.rk_eq_sup'_sum hI, Q.rk_eq_sup'_sum (hE ▸ hI)]
  exact Finset.sup'_congr P.basesFinset_nonempty hB fun _ _ ↦ rfl

/-- Inclusion of integer base sets on a shared ground set is equivalent to equal ground rank and
pointwise rank dominance. -/
theorem basesFinset_subset_iff {P' P : BasePolymatroid α} (hE : P'.E = P.E) :
    P'.basesFinset ⊆ P.basesFinset ↔
      P'.rk P.E = P.rk P.E ∧ ∀ I ⊆ P.E, P'.rk I ≤ P.rk I := by
  refine ⟨fun hsub ↦ ⟨?_, fun I hI ↦ ?_⟩, fun ⟨hrkE, hrk⟩ a ha ↦ ?_⟩
  · obtain ⟨a, ha⟩ := P'.basesFinset_nonempty
    have haP := mem_basesFinset_iff.mp (hsub ha)
    have haP' := mem_basesFinset_iff.mp ha
    rw [← hE, ← haP'.sum_ground_eq_rk, hE, haP.sum_ground_eq_rk]
  · obtain ⟨a, ha, ht⟩ := P'.exists_isBase_isTight (hE.symm ▸ hI)
    exact ht.2.symm.trans_le ((mem_basesFinset_iff.mp (hsub ha)).sum_le_rk_of_subset hI)
  · have ha' := mem_basesFinset_iff.mp ha
    refine mem_basesFinset_iff.mpr ⟨fun e he ↦ ha'.apply_eq_zero_of_notMem (hE ▸ he),
      fun I hI ↦ (ha'.sum_le_rk_of_subset (hE.symm ▸ hI)).trans (hrk I hI), ?_⟩
    rw [← hE, ha'.sum_ground_eq_rk, hE, hrkE]

/-- When all integer bases of `P` are coordinatewise nonnegative on `P.E`, `P.rk` is monotone on
subsets of `P.E`. -/
theorem rk_mono_of_bases_nonneg {P : BasePolymatroid α}
    (hnn : ∀ a ∈ P.basesFinset, ∀ e ∈ P.E, 0 ≤ a e) {I J : Finset α}
    (hIJ : I ⊆ J) (hJE : J ⊆ P.E) : P.rk I ≤ P.rk J := by
  obtain ⟨a, ha, htI⟩ := P.exists_isBase_isTight (hIJ.trans hJE)
  calc
    P.rk I = ∑ e ∈ I, a e := htI.2.symm
    _ ≤ ∑ e ∈ J, a e :=
      Finset.sum_le_sum_of_subset_of_nonneg hIJ fun e heJ _ ↦ hnn a ha e (hJE heJ)
    _ ≤ P.rk J := (mem_basesFinset_iff.mp ha).sum_le_rk_of_subset hJE

/-- For every `t ∈ P.E`, `P.minCoord t ≤ P.maxCoord t`. -/
theorem minCoord_le_maxCoord (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) :
    P.minCoord t ≤ P.maxCoord t := by
  obtain ⟨a, ha⟩ := P.basesFinset_nonempty
  have haB := mem_basesFinset_iff.mp ha
  exact (haB.minCoord_le ht).trans (haB.le_maxCoord t)

/-- For every `t ∈ P.E`, the integer coordinate interval `P.coordRange t` is nonempty. -/
theorem coordRange_nonempty (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) :
    (P.coordRange t).Nonempty :=
  Finset.nonempty_Icc.mpr (P.minCoord_le_maxCoord ht)

end BasesAndTight

/-! ### 3. Elementary Steps, Kálmán's Lemma, and Herzog–Hibi Symmetric Exchange -/

section Exchange
variable {α : Type*}

/-- Elementary integer step `a - e_i + e_j` on `α → ℤ`. -/
noncomputable def elemStep (a : α → ℤ) (i j : α) : α → ℤ :=
  fun k ↦ a k - @ite ℤ (k = i) (Classical.decEq α k i) 1 0 +
    @ite ℤ (k = j) (Classical.decEq α k j) 1 0

/-- Definitional unfolding of `elemStep`. -/
theorem elemStep_def (a : α → ℤ) (i j : α) :
    elemStep a i j = fun k ↦ a k - @ite ℤ (k = i) (Classical.decEq α k i) 1 0 +
      @ite ℤ (k = j) (Classical.decEq α k j) 1 0 := rfl

/-- `[DecidableEq α]` pointwise evaluation of `elemStep`. -/
@[simp, grind =] theorem elemStep_apply [DecidableEq α] (a : α → ℤ) (i j k : α) :
    elemStep a i j k = a k - (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
  rw [elemStep_def]
  dsimp only
  rw [Subsingleton.elim (Classical.decEq α) inferInstance]

/-- Stepping from `i` to `i` leaves `a` unchanged. -/
@[simp, grind =] theorem elemStep_self (a : α → ℤ) (i : α) : elemStep a i i = a := by
  classical ext k; simp

/-- Reversing an elementary step recovers the original vector. -/
@[simp] theorem elemStep_cancel (a : α → ℤ) (i j : α) :
    elemStep (elemStep a i j) j i = a := by
  classical ext k; simp

/-- Evaluation of `elemStep a i j` at `i` when `i ≠ j`. -/
theorem elemStep_apply_left (a : α → ℤ) {i j : α} (hij : i ≠ j) :
    elemStep a i j i = a i - 1 := by
  classical simp [hij]

/-- Evaluation of `elemStep a i j` at `j` when `i ≠ j`. -/
theorem elemStep_apply_right (a : α → ℤ) {i j : α} (hij : i ≠ j) :
    elemStep a i j j = a j + 1 := by
  classical simp [hij.symm]

/-- Evaluation of `elemStep a i j` away from `i` and `j`. -/
theorem elemStep_apply_of_ne (a : α → ℤ) {i j k : α} (hki : k ≠ i) (hkj : k ≠ j) :
    elemStep a i j k = a k := by
  classical simp [hki, hkj]

/-- Sum of `elemStep a i j` over a finite set `S`. -/
theorem sum_elemStep [DecidableEq α] (a : α → ℤ) (i j : α) (S : Finset α) :
    ∑ e ∈ S, elemStep a i j e =
      ∑ e ∈ S, a e - (if i ∈ S then 1 else 0) + (if j ∈ S then 1 else 0) := by
  simp only [elemStep_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']

/-- Tightness criterion for elementary steps: for `a ∈ P` and `i, j ∈ P.E`, `a - e_i + e_j ∈ P` if
and only if every `a`-tight set containing `j` also contains `i`. -/
theorem isBase_elemStep_iff {P : BasePolymatroid α} {a : α → ℤ} (ha : P.IsBase a)
    {i j : α} (hi : i ∈ P.E) (hj : j ∈ P.E) :
    P.IsBase (elemStep a i j) ↔ ∀ I, P.IsTight a I → j ∈ I → i ∈ I := by
  classical
  refine ⟨fun hstep I hI hjI ↦ by_contra fun hiI ↦ ?_, fun h ↦ ?_⟩
  · have hle := hstep.sum_le_rk_of_subset hI.1
    rw [sum_elemStep, hI.2] at hle
    simp only [hiI, hjI, ↓reduceIte] at hle
    omega
  · refine ⟨fun e he ↦ ?_, fun I hIE ↦ ?_, ?_⟩
    · rw [elemStep_apply_of_ne a (fun (h1 : e = i) ↦ he (h1 ▸ hi))
        (fun (h2 : e = j) ↦ he (h2 ▸ hj))]
      exact ha.apply_eq_zero_of_notMem he
    · rw [sum_elemStep]
      have hle := ha.sum_le_rk_of_subset hIE
      by_cases hjI : j ∈ I
      · by_cases hiI : i ∈ I
        · simp [hjI, hiI, hle]
        · have hnt : ¬ P.IsTight a I := fun ht ↦ hiI (h I ht hjI)
          have hne : ∑ e ∈ I, a e ≠ P.rk I := fun heq ↦ hnt ⟨hIE, heq⟩
          simp only [hiI, ↓reduceIte, sub_zero, hjI]
          omega
      · by_cases hiI : i ∈ I <;> simp only [hjI, hiI, ↓reduceIte] <;> omega
    · rw [sum_elemStep, ha.sum_ground_eq_rk]
      simp [hi, hj]

/-- **Kálmán's Elementary Step Lemma**: if `a` is a base of `P` and `I ⊆ P.E` is not `a`-tight,
then there exist `j ∈ I` and `k ∈ P.E \ I` such that `a - e_k + e_j` is a base of `P`. -/
theorem exists_elemStep_of_not_isTight [DecidableEq α] {P : BasePolymatroid α} {a : α → ℤ}
    (ha : P.IsBase a) {I : Finset α} (hIE : I ⊆ P.E) (hnt : ¬ P.IsTight a I) :
    ∃ j ∈ I, ∃ k ∈ P.E \ I, P.IsBase (elemStep a k j) := by
  classical
  by_contra! hno
  have hex : ∀ j ∈ I, ∃ S : Finset α, P.IsTight a S ∧ j ∈ S ∧ S ⊆ I := by
    intro j hjI
    let fam := P.E.powerset.filter (fun T ↦ P.IsTight a T ∧ j ∈ T)
    have hPE : P.E ∈ fam := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.refl P.E), ha.isTight_ground, hIE hjI⟩
    let S := fam.inf' ⟨P.E, hPE⟩ id
    have hStight : P.IsTight a S :=
      isTight_inf' ha ⟨P.E, hPE⟩ id fun T hT ↦ (Finset.mem_filter.mp hT).2.1
    refine ⟨S, hStight, ?_, fun k hkS ↦ by_contra fun hkI ↦ ?_⟩
    · exact (mem_inf'_finset ⟨P.E, hPE⟩ id).mpr fun T hT ↦ (Finset.mem_filter.mp hT).2.2
    · have hkdiff : k ∈ P.E \ I := Finset.mem_sdiff.mpr ⟨hStight.1 hkS, hkI⟩
      have hnot := (isBase_elemStep_iff ha (hStight.1 hkS) (hIE hjI)).not.mp (hno j hjI k hkdiff)
      push Not at hnot
      obtain ⟨T, hT, hjT, hkT⟩ := hnot
      have hTmem : T ∈ fam := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hT.1, hT, hjT⟩
      exact hkT ((mem_inf'_finset ⟨P.E, hPE⟩ id).mp hkS T hTmem)
  choose S hStight hjS hSI using hex
  have hU : P.IsTight a (I.attach.biUnion fun j ↦ S j.val j.property) :=
    isTight_biUnion ha I.attach (fun j ↦ S j.val j.property) fun j _ ↦ hStight j.val j.property
  have hUI : (I.attach.biUnion fun j ↦ S j.val j.property) = I := by
    refine Finset.Subset.antisymm
        (Finset.biUnion_subset.mpr fun j _ ↦ hSI j.val j.property) fun j hjI ↦ ?_
    exact Finset.mem_biUnion.mpr ⟨⟨j, hjI⟩, Finset.mem_attach _ _, hjS j hjI⟩
  exact hnt (hUI ▸ hU)

/-- For `t ∈ P.E`, an integer `j` occurs as `a t` for some base `a ∈ P.basesFinset` if and only if
`j ∈ P.coordRange t`. -/
theorem exists_isBase_apply_eq_iff_mem_coordRange (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E)
    (j : ℤ) : (∃ a ∈ P.basesFinset, a t = j) ↔ j ∈ P.coordRange t := by
  refine ⟨fun ⟨a, ha, hat⟩ ↦ hat ▸ (mem_basesFinset_iff.mp ha).mem_coordRange ht, fun hj ↦ ?_⟩
  classical
  rw [mem_coordRange_iff] at hj
  obtain ⟨b, hbB, hbtight⟩ := P.exists_isBase_isTight (Finset.singleton_subset_iff.mpr ht)
  have hbt : b t = P.maxCoord t := by simpa [maxCoord_def] using hbtight.2
  have hstep : ∀ (m : ℕ) (d : α → ℤ), d ∈ P.basesFinset → d t - j = m →
      ∃ a ∈ P.basesFinset, a t = j := by
    intro m
    induction m with
    | zero =>
      intro d hd hdj
      exact ⟨d, hd, by omega⟩
    | succ m ih =>
      intro d hd hdj
      have hdB := mem_basesFinset_iff.mp hd
      have hnt : ¬ P.IsTight d (P.E.erase t) := by
        rintro ⟨_, hsum⟩
        have htot := hdB.sum_ground_eq_rk
        rw [← Finset.add_sum_erase P.E d ht, hsum] at htot
        have hmin : P.minCoord t = P.rk P.E - P.rk (P.E.erase t) := minCoord_eq P t
        omega
      obtain ⟨u, hu, k, hk, hkB⟩ :=
        exists_elemStep_of_not_isTight hdB (Finset.erase_subset t P.E) hnt
      have hkt : k = t := by
        rcases Finset.mem_sdiff.mp hk with ⟨hkE, hkErase⟩
        by_contra hne
        exact hkErase (Finset.mem_erase.mpr ⟨hne, hkE⟩)
      rw [hkt] at hkB
      have hut : u ≠ t := (Finset.mem_erase.mp hu).1
      refine ih (elemStep d t u) (mem_basesFinset_iff.mpr hkB) ?_
      rw [elemStep_apply_left d hut.symm]
      omega
  exact hstep (b t - j).toNat b hbB (Int.toNat_of_nonneg (by omega)).symm

/-- Herzog–Hibi symmetric exchange axioms characterizing the finite set of integer bases of a
signed base polymatroid on ground set `E`. -/
structure IsBasePolymatroidSet (E : Finset α) (B : Finset (α → ℤ)) : Prop where
  /-- `B` is nonempty. -/
  nonempty : B.Nonempty
  /-- Every vector in `B` vanishes outside `E`. -/
  support : ∀ a ∈ B, ∀ e ∉ E, a e = 0
  /-- All vectors in `B` have the same coordinate sum on `E`. -/
  sum_eq : ∀ a ∈ B, ∀ b ∈ B, ∑ e ∈ E, a e = ∑ e ∈ E, b e
  /-- Symmetric exchange axiom: if `b i < a i` for `i ∈ E`, there exists `j ∈ E` with `a j < b j`
  such that both `a - e_i + e_j` and `b - e_j + e_i` belong to `B`. -/
  exchange : ∀ a ∈ B, ∀ b ∈ B, ∀ i ∈ E, b i < a i →
    ∃ j ∈ E, a j < b j ∧ elemStep a i j ∈ B ∧ elemStep b j i ∈ B

/-- **Herzog–Hibi Theorem (Necessity)**: the integer base set `P.basesFinset` of any signed base
polymatroid `P` satisfies `IsBasePolymatroidSet P.E P.basesFinset`. -/
theorem isBasePolymatroidSet_basesFinset (P : BasePolymatroid α) :
    IsBasePolymatroidSet P.E P.basesFinset where
  nonempty := P.basesFinset_nonempty
  support := fun _ ha _ he ↦ (mem_basesFinset_iff.mp ha).apply_eq_zero_of_notMem he
  sum_eq := fun _ ha _ hb ↦
    (mem_basesFinset_iff.mp ha).sum_ground_eq_rk.trans
      (mem_basesFinset_iff.mp hb).sum_ground_eq_rk.symm
  exchange := fun a ha b hb i hi hbi ↦ by
    classical
    have haB := mem_basesFinset_iff.mp ha
    have hbB := mem_basesFinset_iff.mp hb
    let famA := P.E.powerset.filter (fun S ↦ P.IsTight a S ∧ i ∉ S)
    let Ua := famA.biUnion id
    have hUa : P.IsTight a Ua :=
      isTight_biUnion haB famA id fun S hS ↦ (Finset.mem_filter.mp hS).2.1
    have hiUa : i ∉ Ua := fun hmem ↦ by
      rcases Finset.mem_biUnion.mp hmem with ⟨S, hS, hiS⟩
      exact (Finset.mem_filter.mp hS).2.2 hiS
    let famB := P.E.powerset.filter (fun S ↦ P.IsTight b S ∧ i ∈ S)
    have hPE : P.E ∈ famB := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.refl P.E), hbB.isTight_ground, hi⟩
    let Lb := famB.inf' ⟨P.E, hPE⟩ id
    have hLb : P.IsTight b Lb :=
      isTight_inf' hbB ⟨P.E, hPE⟩ id fun S hS ↦ (Finset.mem_filter.mp hS).2.1
    have hiLb : i ∈ Lb :=
      (mem_inf'_finset ⟨P.E, hPE⟩ id).mpr fun S hS ↦ (Finset.mem_filter.mp hS).2.2
    let D := Lb \ Ua
    have hiD : i ∈ D := Finset.mem_sdiff.mpr ⟨hiLb, hiUa⟩
    have hsumD : ∑ e ∈ D, a e ≤ ∑ e ∈ D, b e := by
      have haU : ∑ e ∈ Ua ∪ Lb, a e ≤ P.rk (Ua ∪ Lb) :=
        haB.sum_le_rk_of_subset (Finset.union_subset hUa.1 hLb.1)
      have hbI : ∑ e ∈ Ua ∩ Lb, b e ≤ P.rk (Ua ∩ Lb) :=
        hbB.sum_le_rk_of_subset (Finset.inter_subset_left.trans hUa.1)
      have hsub := P.rk_submod Ua Lb
      have haSplit : ∑ e ∈ Ua ∪ Lb, a e = ∑ e ∈ Ua, a e + ∑ e ∈ D, a e := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
      have hbSplit : ∑ e ∈ Lb, b e = ∑ e ∈ Ua ∩ Lb, b e + ∑ e ∈ D, b e := by
        have h1 : (Ua ∩ Lb) ∪ D = Lb := by ext e; simp [D]; tauto
        have h2 : Disjoint (Ua ∩ Lb) D := by
          rw [Finset.disjoint_left]
          exact fun e he1 he2 ↦ (Finset.mem_sdiff.mp he2).2 (Finset.mem_inter.mp he1).1
        rw [← Finset.sum_union h2, h1]
      have hUa_eq := hUa.2
      have hLb_eq := hLb.2
      omega
    have hexD : ∃ j ∈ D, a j < b j := by
      by_contra! hge
      have hlt : ∑ e ∈ D.erase i, b e ≤ ∑ e ∈ D.erase i, a e :=
        Finset.sum_le_sum fun e he ↦ hge e (Finset.erase_subset i D he)
      have hDa := Finset.add_sum_erase D a hiD
      have hDb := Finset.add_sum_erase D b hiD
      omega
    obtain ⟨j, hjD, haj⟩ := hexD
    have hjLb : j ∈ Lb := (Finset.mem_sdiff.mp hjD).1
    have hjUa : j ∉ Ua := (Finset.mem_sdiff.mp hjD).2
    have hjE : j ∈ P.E := hLb.1 hjLb
    refine ⟨j, hjE, haj, mem_basesFinset_iff.mpr ?_, mem_basesFinset_iff.mpr ?_⟩
    · rw [isBase_elemStep_iff haB hi hjE]
      intro S hS hjS
      by_contra hiS
      have hSmem : S ∈ famA := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS.1, hS, hiS⟩
      exact hjUa (Finset.subset_biUnion_of_mem id hSmem hjS)
    · rw [isBase_elemStep_iff hbB hjE hi]
      intro S hS hiS
      have hSmem : S ∈ famB := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS.1, hS, hiS⟩
      exact (mem_inf'_finset ⟨P.E, hPE⟩ id).mp hjLb S hSmem

private lemma sum_natAbs_sub_elemStep {E : Finset α} {x y : α → ℤ}
    {p q : α} (hp : p ∈ E) (hq : q ∈ E) (hxp : x p < y p) (hyq : y q < x q) :
    (∑ e ∈ E, (x e - elemStep y p q e).natAbs) + 2 = ∑ e ∈ E, (x e - y e).natAbs := by
  classical
  have hpq : p ≠ q := fun h ↦ by subst h; omega
  have hq' : q ∈ E.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  rw [← Finset.add_sum_erase E (fun e ↦ (x e - elemStep y p q e).natAbs) hp,
    ← Finset.add_sum_erase (E.erase p) (fun e ↦ (x e - elemStep y p q e).natAbs) hq',
    ← Finset.add_sum_erase E (fun e ↦ (x e - y e).natAbs) hp,
    ← Finset.add_sum_erase (E.erase p) (fun e ↦ (x e - y e).natAbs) hq']
  have hrest : ∑ e ∈ (E.erase p).erase q, (x e - elemStep y p q e).natAbs =
      ∑ e ∈ (E.erase p).erase q, (x e - y e).natAbs :=
    Finset.sum_congr rfl fun e he ↦ by
      have heq : e ≠ q := (Finset.mem_erase.mp he).1
      have hep : e ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
      rw [elemStep_apply_of_ne y hep heq]
  rw [hrest, elemStep_apply_left y hpq, elemStep_apply_right y hpq]
  omega

private lemma isBasePolymatroidSet_sup_submod [DecidableEq α] {E : Finset α} {B : Finset (α → ℤ)}
    (hB : IsBasePolymatroidSet E B) {X Y : Finset α} (hXE : X ⊆ E) (hYE : Y ⊆ E) :
    B.sup' hB.nonempty (fun a ↦ ∑ e ∈ X ∩ Y, a e) +
      B.sup' hB.nonempty (fun a ↦ ∑ e ∈ X ∪ Y, a e) ≤
    B.sup' hB.nonempty (fun a ↦ ∑ e ∈ X, a e) +
      B.sup' hB.nonempty (fun a ↦ ∑ e ∈ Y, a e) := by
  obtain ⟨a, haB, haI⟩ := B.exists_mem_eq_sup' hB.nonempty (fun c ↦ ∑ e ∈ X ∩ Y, c e)
  obtain ⟨b₀, hb₀B, hb₀U⟩ := B.exists_mem_eq_sup' hB.nonempty (fun c ↦ ∑ e ∈ X ∪ Y, c e)
  let BU := B.filter (fun b ↦ ∑ e ∈ X ∪ Y, b e = B.sup' hB.nonempty (fun c ↦ ∑ e ∈ X ∪ Y, c e))
  have hBU : BU.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨hb₀B, hb₀U.symm⟩⟩
  obtain ⟨b, hbBU, hbmin⟩ := BU.exists_min_image (fun b ↦ ∑ e ∈ E, (a e - b e).natAbs) hBU
  obtain ⟨hbB, hbU⟩ := Finset.mem_filter.mp hbBU
  have hbI : ∑ e ∈ X ∩ Y, b e = B.sup' hB.nonempty (fun c ↦ ∑ e ∈ X ∩ Y, c e) := by
    refine le_antisymm (Finset.le_sup' (fun c : α → ℤ ↦ ∑ e ∈ X ∩ Y, c e) hbB) ?_
    rw [haI]
    by_contra! hlt
    obtain ⟨i, hiXY, hbi⟩ := Finset.exists_lt_of_sum_lt hlt
    have hiU : i ∈ X ∪ Y := Finset.mem_union_left Y (Finset.mem_inter.mp hiXY).1
    have hiE : i ∈ E := (Finset.union_subset hXE hYE) hiU
    obtain ⟨j, hjE, haj, _, hb'B⟩ := hB.exchange a haB b hbB i hiE hbi
    have hjU : j ∈ X ∪ Y := by
      by_contra hjU
      have hle := Finset.le_sup' (fun c : α → ℤ ↦ ∑ e ∈ X ∪ Y, c e) hb'B
      rw [sum_elemStep, hbU] at hle
      simp only [hjU, hiU, ↓reduceIte] at hle
      omega
    have hb'BU : elemStep b j i ∈ BU := Finset.mem_filter.mpr ⟨hb'B, by
      rw [sum_elemStep]; simp only [hjU, hiU, ↓reduceIte]; omega⟩
    have hmin := hbmin (elemStep b j i) hb'BU
    have hdec := sum_natAbs_sub_elemStep hjE hiE haj hbi
    omega
  calc
    B.sup' hB.nonempty (fun c ↦ ∑ e ∈ X ∩ Y, c e) +
        B.sup' hB.nonempty (fun c ↦ ∑ e ∈ X ∪ Y, c e)
      = ∑ e ∈ X ∩ Y, b e + ∑ e ∈ X ∪ Y, b e := by rw [← hbI, ← hbU]
    _ = ∑ e ∈ X, b e + ∑ e ∈ Y, b e := by rw [add_comm, Finset.sum_union_inter]
    _ ≤ B.sup' hB.nonempty (fun c ↦ ∑ e ∈ X, c e) +
        B.sup' hB.nonempty (fun c ↦ ∑ e ∈ Y, c e) :=
      add_le_add (Finset.le_sup' (fun c : α → ℤ ↦ ∑ e ∈ X, c e) hbB)
        (Finset.le_sup' (fun c : α → ℤ ↦ ∑ e ∈ Y, c e) hbB)

private lemma elemStep_trans_of_isBasePolymatroidSet {E : Finset α} {B : Finset (α → ℤ)}
    (hB : IsBasePolymatroidSet E B) {a : α → ℤ} (ha : a ∈ B) {u v w : α}
    (hv : v ∈ E) (hw : w ∈ E)
    (huv : elemStep a u v ∈ B) (hvw : elemStep a v w ∈ B) :
    elemStep a u w ∈ B := by
  classical
  by_cases huw : u = w
  · subst huw; simpa using ha
  by_cases huv_eq : u = v
  · subst huv_eq; exact hvw
  by_cases hvw_eq : v = w
  · subst hvw_eq; exact huv
  have hlt : elemStep a u v w < elemStep a v w w := by
    rw [elemStep_apply_of_ne a (Ne.symm huw) (Ne.symm hvw_eq),
      elemStep_apply_right a hvw_eq]
    omega
  obtain ⟨z, _, hzlt, _, hstep⟩ := hB.exchange (elemStep a v w) hvw (elemStep a u v) huv w hw hlt
  have hzv : z = v := by
    by_contra hzv
    by_cases hzw : z = w
    · rw [hzw] at hzlt; omega
    by_cases hzu : z = u
    · rw [hzu, elemStep_apply_of_ne a huv_eq huw, elemStep_apply_left a huv_eq] at hzlt
      omega
    · rw [elemStep_apply_of_ne a hzv hzw, elemStep_apply_of_ne a hzu hzv] at hzlt
      omega
  rw [hzv] at hstep
  have heq : elemStep (elemStep a u v) v w = elemStep a u w := by
    ext k; simp only [elemStep_apply]; omega
  rwa [heq] at hstep

/-- **Herzog–Hibi Theorem (Sufficiency Constructor)**: construct a signed base polymatroid on `E`
from any finite set `B` satisfying `IsBasePolymatroidSet E B`. -/
noncomputable def ofBaseSet (E : Finset α) (B : Finset (α → ℤ))
    (hB : IsBasePolymatroidSet E B) : BasePolymatroid α :=
  ofClassicalRank E (fun I ↦ B.sup' hB.nonempty (fun a ↦ ∑ e ∈ I, a e)) (by simp)
    fun X Y I U hXE hYE hI hU ↦ by
      classical
      obtain rfl : I = X ∩ Y := by ext e; simp [hI]
      obtain rfl : U = X ∪ Y := by ext e; simp [hU]
      exact isBasePolymatroidSet_sup_submod hB hXE hYE

/-- Ground set of `ofBaseSet E B hB`. -/
@[simp, grind =] theorem ofBaseSet_E (E : Finset α) (B : Finset (α → ℤ))
    (hB : IsBasePolymatroidSet E B) : (ofBaseSet E B hB).E = E := rfl

/-- Rank of `ofBaseSet E B hB` on subsets `I ⊆ E`. -/
theorem ofBaseSet_rk_of_subset (E : Finset α) (B : Finset (α → ℤ))
    (hB : IsBasePolymatroidSet E B) {I : Finset α} (hI : I ⊆ E) :
    (ofBaseSet E B hB).rk I = B.sup' hB.nonempty (fun a ↦ ∑ e ∈ I, a e) :=
  ofClassicalRank_rk_of_subset E _ _ _ hI

/-- **Herzog–Hibi Theorem (Sufficiency Base Recovery)**: the integer base set of
`ofBaseSet E B hB` is `B` itself. -/
@[simp, grind =] theorem ofBaseSet_basesFinset (E : Finset α) (B : Finset (α → ℤ))
    (hB : IsBasePolymatroidSet E B) : (ofBaseSet E B hB).basesFinset = B := by
  classical
  let P := ofBaseSet E B hB
  have hsub : B ⊆ P.basesFinset := fun a ha ↦ mem_basesFinset_iff.mpr
    ⟨hB.support a ha,
      fun I hI ↦ (ofBaseSet_rk_of_subset E B hB hI).symm ▸
        Finset.le_sup' (fun b : α → ℤ ↦ ∑ e ∈ I, b e) ha,
      by
        rw [ofBaseSet_E, ofBaseSet_rk_of_subset E B hB (Finset.Subset.refl E)]
        refine le_antisymm (Finset.le_sup' (fun b : α → ℤ ↦ ∑ e ∈ E, b e) ha)
          (Finset.sup'_le _ _ fun b hb ↦ (hB.sum_eq b hb a ha).le)⟩
  have hstep_mem : ∀ {a : α → ℤ} (ha : a ∈ B) {i j : α} (hi : i ∈ E) (hj : j ∈ E),
      P.IsBase (elemStep a i j) → elemStep a i j ∈ B := by
    intro a ha i j hi hj hstep
    by_cases hij : i = j
    · subst hij; simpa using ha
    let K := E.filter (fun u ↦ u = j ∨ elemStep a u j ∈ B)
    have hKE : K ⊆ E := Finset.filter_subset _ E
    have hjK : j ∈ K := Finset.mem_filter.mpr ⟨hj, Or.inl rfl⟩
    by_contra hijB
    have hiK : i ∉ K := fun h ↦
      (Finset.mem_filter.mp h).2.elim hij hijB
    have hnt : ¬ P.IsTight a K := fun ht ↦
      hiK (((isBase_elemStep_iff (mem_basesFinset_iff.mp (hsub ha)) hi hj).mp hstep) K ht hjK)
    have haK_lt : ∑ e ∈ K, a e < P.rk K :=
      lt_of_le_of_ne ((mem_basesFinset_iff.mp (hsub ha)).sum_le_rk_of_subset hKE)
        fun heq ↦ hnt ⟨hKE, heq⟩
    rw [ofBaseSet_rk_of_subset E B hB hKE] at haK_lt
    obtain ⟨b₀, hb₀B, hb₀K⟩ := B.exists_mem_eq_sup' hB.nonempty (fun c ↦ ∑ e ∈ K, c e)
    let BK := B.filter (fun b ↦ ∑ e ∈ K, b e = B.sup' hB.nonempty (fun c ↦ ∑ e ∈ K, c e))
    obtain ⟨b, hbBK, hbmin⟩ :=
      BK.exists_min_image (fun b ↦ ∑ e ∈ E, (a e - b e).natAbs)
        ⟨b₀, Finset.mem_filter.mpr ⟨hb₀B, hb₀K.symm⟩⟩
    obtain ⟨hbB, hbK⟩ := Finset.mem_filter.mp hbBK
    rw [← hbK] at haK_lt
    obtain ⟨v, hvK, hav⟩ := Finset.exists_lt_of_sum_lt haK_lt
    obtain ⟨u, huE, hbu, hb'B, ha'B⟩ := hB.exchange b hbB a ha v (hKE hvK) hav
    have huK : u ∈ K := Finset.mem_filter.mpr ⟨huE, Or.inr <|
      (Finset.mem_filter.mp hvK).2.elim (fun hvj ↦ hvj ▸ ha'B) fun hvB ↦
        elemStep_trans_of_isBasePolymatroidSet hB ha (hKE hvK) hj ha'B hvB⟩
    have hb'BK : elemStep b v u ∈ BK := Finset.mem_filter.mpr ⟨hb'B, by
      rw [sum_elemStep]; simp only [hvK, huK, ↓reduceIte]; omega⟩
    have hmin := hbmin (elemStep b v u) hb'BK
    have hdec := sum_natAbs_sub_elemStep (hKE hvK) huE hav hbu
    omega
  refine Finset.Subset.antisymm (fun x hxP ↦ ?_) hsub
  obtain ⟨a, haB, hamin⟩ :=
    B.exists_min_image (fun a ↦ ∑ e ∈ E, (x e - a e).natAbs) hB.nonempty
  by_cases hEq : ∀ e ∈ E, x e = a e
  · convert haB using 1
    ext e
    by_cases he : e ∈ E
    · exact hEq e he
    · rw [(mem_basesFinset_iff.mp hxP).apply_eq_zero_of_notMem he, hB.support a haB e he]
  · push Not at hEq
    obtain ⟨e₀, he₀E, hne₀⟩ := hEq
    have hsum_eq : ∑ e ∈ E, x e = ∑ e ∈ E, a e :=
      (mem_basesFinset_iff.mp hxP).sum_ground_eq_rk.trans
        (mem_basesFinset_iff.mp (hsub haB)).sum_ground_eq_rk.symm
    have hex_lt : ∃ i ∈ E, x i < a i := by
      by_contra! hle
      have hlt_e : a e₀ < x e₀ := lt_of_le_of_ne (hle e₀ he₀E) hne₀.symm
      have hlt_sum := Finset.sum_lt_sum hle ⟨e₀, he₀E, hlt_e⟩
      omega
    obtain ⟨i, hiE, hxi⟩ := hex_lt
    obtain ⟨j, hjE, haj, ha'P, _⟩ :=
      P.isBasePolymatroidSet_basesFinset.exchange a (hsub haB) x hxP i hiE hxi
    have ha'B : elemStep a i j ∈ B :=
      hstep_mem haB hiE hjE (mem_basesFinset_iff.mp ha'P)
    have hmin := hamin (elemStep a i j) ha'B
    have hdec := sum_natAbs_sub_elemStep hiE hjE hxi haj
    omega

/-- **Herzog–Hibi Characterization**: a finite subset `B ⊆ α → ℤ` is the base set of a signed base
polymatroid on `E` if and only if `IsBasePolymatroidSet E B`. -/
theorem exists_basePolymatroid_iff_isBasePolymatroidSet (E : Finset α) (B : Finset (α → ℤ)) :
    (∃ P : BasePolymatroid α, P.E = E ∧ P.basesFinset = B) ↔ IsBasePolymatroidSet E B :=
  ⟨fun ⟨P, hE, hB⟩ ↦ hE ▸ hB ▸ P.isBasePolymatroidSet_basesFinset,
    fun hB ↦ ⟨ofBaseSet E B hB, ofBaseSet_E E B hB, ofBaseSet_basesFinset E B hB⟩⟩

end Exchange

/-! ### 4. Symmetries: Translation, Duality, and Coordinate Equivalence -/

section Symmetries
variable {α β : Type*}

/-- Translation `P + c` of `P` by `c : α → ℤ`, with rank `I ↦ P.rk I + ∑ e ∈ I ∩ P.E, c e`. -/
noncomputable def translate (P : BasePolymatroid α) (c : α → ℤ) : BasePolymatroid α :=
  ofClassicalRank P.E (fun I ↦ P.rk I + ∑ e ∈ I, c e) (by simp)
    fun X Y I U hXE hYE hI hU ↦ by
      classical
      obtain rfl : I = X ∩ Y := by ext e; simp [hI]
      obtain rfl : U = X ∪ Y := by ext e; simp [hU]
      have hsub := P.rk_submod X Y
      have hsum : ∑ e ∈ X ∩ Y, c e + ∑ e ∈ X ∪ Y, c e = ∑ e ∈ X, c e + ∑ e ∈ Y, c e := by
        rw [add_comm, Finset.sum_union_inter]
      omega

/-- Ground set of `P.translate c`. -/
@[simp, grind =] theorem translate_E (P : BasePolymatroid α) (c : α → ℤ) :
    (P.translate c).E = P.E := rfl

/-- Rank of `P.translate c` on `I ⊆ P.E`. -/
theorem translate_rk_of_subset (P : BasePolymatroid α) (c : α → ℤ) {I : Finset α} (hI : I ⊆ P.E) :
    (P.translate c).rk I = P.rk I + ∑ e ∈ I, c e :=
  ofClassicalRank_rk_of_subset P.E _ _ _ hI

/-- Clamped rank evaluation of `P.translate c`. -/
@[simp, grind =] theorem translate_rk [DecidableEq α] (P : BasePolymatroid α) (c : α → ℤ)
    (X : Finset α) : (P.translate c).rk X = P.rk X + ∑ e ∈ X ∩ P.E, c e := by
  rw [translate, ofClassicalRank_rk, P.rk_inter_E]

/-- Base characterization for `P.translate c` when `c` vanishes outside `P.E`. -/
theorem isBase_translate_iff {P : BasePolymatroid α} {c a : α → ℤ}
    (hc : ∀ e ∉ P.E, c e = 0) : (P.translate c).IsBase a ↔ P.IsBase (a - c) := by
  refine ⟨fun ha ↦ ⟨fun e he ↦ by simp [ha.apply_eq_zero_of_notMem he, hc e he],
    fun I hI ↦ ?_, ?_⟩, fun ha ↦ ⟨fun e he ↦ ?_, fun I hI ↦ ?_, ?_⟩⟩
  · have hle := ha.sum_le_rk_of_subset hI
    rw [translate_rk_of_subset P c hI] at hle
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]; omega
  · have heq := ha.sum_ground_eq_rk
    rw [translate_E, translate_rk_of_subset P c (Finset.Subset.refl P.E)] at heq
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]; omega
  · have hsub := ha.apply_eq_zero_of_notMem he
    simp only [Pi.sub_apply, hc e he, sub_zero] at hsub; exact hsub
  · rw [translate_rk_of_subset P c hI]
    have hle := ha.sum_le_rk_of_subset hI
    simp only [Pi.sub_apply, Finset.sum_sub_distrib] at hle; omega
  · rw [translate_E, translate_rk_of_subset P c (Finset.Subset.refl P.E)]
    have heq := ha.sum_ground_eq_rk
    simp only [Pi.sub_apply, Finset.sum_sub_distrib] at heq; omega

/-- Tight-set preservation under translation. -/
theorem isTight_translate_iff {P : BasePolymatroid α} {c a : α → ℤ} {I : Finset α} :
    (P.translate c).IsTight (a + c) I ↔ P.IsTight a I := by
  refine ⟨fun ⟨hIE, hsum⟩ ↦ ⟨hIE, ?_⟩, fun ⟨hIE, hsum⟩ ↦ ⟨hIE, ?_⟩⟩
  · rw [translate_rk_of_subset P c hIE] at hsum
    simp only [Pi.add_apply, Finset.sum_add_distrib] at hsum; omega
  · rw [translate_rk_of_subset P c hIE]
    simp only [Pi.add_apply, Finset.sum_add_distrib, hsum]

/-- Integer base finset of `P.translate c` when `c` vanishes outside `P.E`. -/
theorem translate_basesFinset {P : BasePolymatroid α} {c : α → ℤ} (hc : ∀ e ∉ P.E, c e = 0) :
    (P.translate c).basesFinset =
      P.basesFinset.map ⟨(· + c), fun _ _ h ↦ add_right_cancel h⟩ := by
  ext a
  simp only [mem_basesFinset_iff, isBase_translate_iff hc, Finset.mem_map]
  exact ⟨fun h ↦ ⟨a - c, h, sub_add_cancel a c⟩, fun ⟨b, hb, hbc⟩ ↦ by
    change b + c = a at hbc; subst hbc; simpa using hb⟩

/-- Translating by `0` is the identity. -/
@[simp, grind =] theorem translate_zero (P : BasePolymatroid α) : P.translate 0 = P :=
  ext rfl fun I hI ↦ by simp [translate_rk_of_subset P 0 hI]

/-- Composition of translations. -/
@[simp] theorem translate_translate (P : BasePolymatroid α) (c₁ c₂ : α → ℤ) :
    (P.translate c₁).translate c₂ = P.translate (c₁ + c₂) :=
  ext rfl fun I hI ↦ by
    rw [translate_rk_of_subset (P.translate c₁) c₂ hI, translate_rk_of_subset P c₁ hI,
      translate_rk_of_subset P (c₁ + c₂) hI]
    simp only [Pi.add_apply, Finset.sum_add_distrib, add_assoc]

/-- Dual signed base polymatroid `-P` on `P.E`, with rank `I ↦ P.rk (P.E \ I) - P.rk P.E`. -/
noncomputable instance instNeg : Neg (BasePolymatroid α) where
  neg P := ofClassicalRank P.E
    (fun I ↦ P.rk (P.E.filter (fun e ↦ @Decidable.decide (e ∉ I) (Classical.dec _))) - P.rk P.E)
    (by simp)
    fun X Y I U hXE hYE hI hU ↦ by
      classical
      obtain rfl : I = X ∩ Y := by ext e; simp [hI]
      obtain rfl : U = X ∪ Y := by ext e; simp [hU]
      have hsdiff : ∀ S : Finset α,
          P.E.filter (fun e ↦ @Decidable.decide (e ∉ S) (Classical.dec _)) = P.E \ S := fun S ↦ by
        ext e; simp
      rw [hsdiff, hsdiff, hsdiff, hsdiff]
      have h1 : P.E \ (X ∩ Y) = (P.E \ X) ∪ (P.E \ Y) := by ext e; simp; tauto
      have h2 : P.E \ (X ∪ Y) = (P.E \ X) ∩ (P.E \ Y) := by ext e; simp; tauto
      rw [h1, h2]
      have hsub := P.rk_submod (P.E \ X) (P.E \ Y)
      omega

/-- Ground set of `-P`. -/
@[simp, grind =] theorem neg_E (P : BasePolymatroid α) : (-P).E = P.E := rfl

/-- Rank of `-P` on `I ⊆ P.E`. -/
theorem neg_rk_of_subset [DecidableEq α] (P : BasePolymatroid α) {I : Finset α} (hI : I ⊆ P.E) :
    (-P).rk I = P.rk (P.E \ I) - P.rk P.E := by
  change (ofClassicalRank P.E _ _ _).rk I = _
  rw [ofClassicalRank_rk_of_subset _ _ _ _ hI]
  congr 2; ext e; simp

/-- Clamped rank evaluation of `-P`. -/
@[simp, grind =] theorem neg_rk [DecidableEq α] (P : BasePolymatroid α) (X : Finset α) :
    (-P).rk X = P.rk (P.E \ X) - P.rk P.E := by
  rw [← (-P).rk_inter_E X, neg_E, neg_rk_of_subset P Finset.inter_subset_right,
    Finset.sdiff_inter_self_right]

/-- Involutive duality `-(-P) = P`. -/
noncomputable instance instInvolutiveNeg : InvolutiveNeg (BasePolymatroid α) where
  neg_neg P := by
    classical
    refine ext rfl fun I hI ↦ ?_
    have hIE : I ⊆ P.E := hI
    rw [neg_rk, neg_E, neg_rk, neg_rk, Finset.sdiff_self, P.rk_empty,
      Finset.sdiff_sdiff_eq_self hIE]
    omega

/-- Base characterization for `-P`: `(-P).IsBase a ↔ P.IsBase (-a)`. -/
@[simp, grind =] theorem isBase_neg_iff {P : BasePolymatroid α} {a : α → ℤ} :
    (-P).IsBase a ↔ P.IsBase (-a) := by
  classical
  refine ⟨fun ha ↦ ⟨fun e he ↦ by simp [ha.apply_eq_zero_of_notMem he], fun I hI ↦ ?_, ?_⟩,
    fun ha ↦ ⟨fun e he ↦ ?_, fun I hI ↦ ?_, ?_⟩⟩
  · have hle := ha.sum_le_rk_of_subset (Finset.sdiff_subset : P.E \ I ⊆ (-P).E)
    have htot := ha.sum_ground_eq_rk
    rw [neg_E, neg_rk, Finset.sdiff_self, P.rk_empty] at htot
    rw [neg_rk, Finset.sdiff_sdiff_eq_self hI] at hle
    have hsplit := Finset.sum_sdiff_eq_sub hI (f := a)
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]; omega
  · have htot := ha.sum_ground_eq_rk
    rw [neg_E, neg_rk, Finset.sdiff_self, P.rk_empty] at htot
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]; omega
  · have h0 := ha.apply_eq_zero_of_notMem he
    simp only [Pi.neg_apply, neg_eq_zero] at h0; exact h0
  · rw [neg_rk]
    have hIE : I ⊆ P.E := hI
    have hle := ha.sum_le_rk_of_subset (Finset.sdiff_subset : P.E \ I ⊆ P.E)
    have htot := ha.sum_ground_eq_rk
    simp only [Pi.neg_apply, Finset.sum_neg_distrib] at hle htot
    have hsplit := Finset.sum_sdiff_eq_sub hIE (f := a)
    omega
  · rw [neg_E, neg_rk, Finset.sdiff_self, P.rk_empty]
    have htot := ha.sum_ground_eq_rk
    simp only [Pi.neg_apply, Finset.sum_neg_distrib] at htot; omega

/-- Tight-set complementation under duality: `(-P).IsTight (-a) I ↔ P.IsTight a (P.E \ I)` for
`I ⊆ P.E` and `P.IsBase a`. -/
theorem isTight_neg_iff [DecidableEq α] {P : BasePolymatroid α} {a : α → ℤ} (ha : P.IsBase a)
    {I : Finset α} (hI : I ⊆ P.E) :
    (-P).IsTight (-a) I ↔ P.IsTight a (P.E \ I) := by
  rw [isTight_def, isTight_def, neg_E, neg_rk, and_iff_right hI,
    and_iff_right Finset.sdiff_subset]
  simp only [Pi.neg_apply, Finset.sum_neg_distrib]
  have htot := ha.sum_ground_eq_rk
  have hsplit := Finset.sum_sdiff_eq_sub hI (f := a)
  omega

/-- Integer base finset of `-P`. -/
@[simp] theorem neg_basesFinset (P : BasePolymatroid α) :
    (-P).basesFinset = P.basesFinset.map ⟨Neg.neg, neg_injective⟩ := by
  ext a
  simp only [mem_basesFinset_iff, isBase_neg_iff, Finset.mem_map]
  exact ⟨fun h ↦ ⟨-a, h, neg_neg a⟩, fun ⟨b, hb, hba⟩ ↦ by
    change -b = a at hba; subst hba; simpa using hb⟩

/-- Lower coordinate bound of `-P`: `(-P).minCoord t = -P.maxCoord t` for `t ∈ P.E`. -/
@[simp] theorem neg_minCoord (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) :
    (-P).minCoord t = -P.maxCoord t := by
  classical
  have hsdiff : P.E \ P.E.erase t = {t} := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨fun ⟨heE, hn⟩ ↦ by_contra fun het ↦ hn ⟨het, heE⟩,
      fun h ↦ ⟨h.symm ▸ ht, fun ⟨hne, _⟩ ↦ hne h⟩⟩
  rw [minCoord_eq, neg_E, neg_rk, neg_rk, Finset.sdiff_self, P.rk_empty, hsdiff, maxCoord_def]
  omega

/-- Upper coordinate bound of `-P`: `(-P).maxCoord t = -P.minCoord t`. -/
theorem neg_maxCoord (P : BasePolymatroid α) (t : α) :
    (-P).maxCoord t = -P.minCoord t := by
  classical
  rw [maxCoord_def, minCoord_eq, neg_rk, Finset.sdiff_singleton_eq_erase]
  omega

/-- Pushforward `w(P)` of `P` along a type equivalence `e : α ≃ β`, with rank
`J ↦ P.rk (J.map e.symm.toEmbedding)` and bases `a ∘ e.symm`. -/
def mapEquiv (P : BasePolymatroid α) (e : α ≃ β) : BasePolymatroid β where
  E := P.E.map e.toEmbedding
  rk := fun J ↦ P.rk (J.map e.symm.toEmbedding)
  rk_empty := by simp
  rk_eq_of_inter_eq := fun X Y hXY ↦ P.rk_eq_of_inter_eq fun a ha ↦ by
    simpa using hXY (e a) (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
  rk_submod' := fun X Y I U hXE hYE hI hU ↦
    P.rk_submod'
      (fun a ha ↦ by
        rcases Finset.mem_map.mp ha with ⟨b, hbX, rfl⟩
        simpa using hXE hbX)
      (fun a ha ↦ by
        rcases Finset.mem_map.mp ha with ⟨b, hbY, rfl⟩
        simpa using hYE hbY)
      (fun a ↦ by simp [Finset.mem_map_equiv, hI (e a)])
      (fun a ↦ by simp [Finset.mem_map_equiv, hU (e a)])

/-- Ground set of `P.mapEquiv e`. -/
@[simp, grind =] theorem mapEquiv_E (P : BasePolymatroid α) (e : α ≃ β) :
    (P.mapEquiv e).E = P.E.map e.toEmbedding := rfl

/-- Rank function of `P.mapEquiv e`. -/
@[simp, grind =] theorem mapEquiv_rk (P : BasePolymatroid α) (e : α ≃ β) (J : Finset β) :
    (P.mapEquiv e).rk J = P.rk (J.map e.symm.toEmbedding) := rfl

/-- Base characterization for `P.mapEquiv e`. -/
@[simp, grind =] theorem isBase_mapEquiv_iff {P : BasePolymatroid α} {e : α ≃ β} {b : β → ℤ} :
    (P.mapEquiv e).IsBase b ↔ P.IsBase (b ∘ e) := by
  refine ⟨fun hb ↦ ⟨fun a ha ↦
      hb.apply_eq_zero_of_notMem (by simpa [Finset.mem_map_equiv] using ha),
      fun I hI ↦ ?_, ?_⟩,
    fun hb ↦ ⟨fun x hx ↦ ?_, fun J hJ ↦ ?_, ?_⟩⟩
  · have hJ : I.map e.toEmbedding ⊆ (P.mapEquiv e).E := Finset.map_subset_map.mpr hI
    have hle := hb.sum_le_rk_of_subset hJ
    simpa [Finset.sum_map, Finset.map_map] using hle
  · simpa [Finset.sum_map, Finset.map_map] using hb.sum_ground_eq_rk
  · have ha : e.symm x ∉ P.E := fun h ↦ hx (by simpa [Finset.mem_map_equiv] using h)
    simpa [Function.comp_apply] using hb.apply_eq_zero_of_notMem ha
  · have hI : J.map e.symm.toEmbedding ⊆ P.E := fun a ha ↦ by
      rcases Finset.mem_map.mp ha with ⟨y, hyJ, rfl⟩
      simpa [Finset.mem_map_equiv] using hJ hyJ
    have hle := hb.sum_le_rk_of_subset hI
    have hsum : ∑ y ∈ J, b y = ∑ a ∈ J.map e.symm.toEmbedding, b (e a) := by
      rw [Finset.sum_map]; simp
    exact hsum.trans_le hle
  · rw [mapEquiv_E, mapEquiv_rk, Finset.sum_map]
    have hmap : (P.E.map e.toEmbedding).map e.symm.toEmbedding = P.E := by
      ext a; simp [Finset.mem_map_equiv]
    rw [hmap]
    exact hb.sum_ground_eq_rk

/-- Integer base finset of `P.mapEquiv e`. -/
theorem mapEquiv_basesFinset (P : BasePolymatroid α) (e : α ≃ β) :
    (P.mapEquiv e).basesFinset =
      P.basesFinset.map ⟨fun a ↦ a ∘ e.symm, fun a₁ a₂ h ↦ by
        ext x; simpa using congrFun h (e x)⟩ := by
  ext b
  simp only [mem_basesFinset_iff, isBase_mapEquiv_iff, Finset.mem_map]
  exact ⟨fun h ↦ ⟨b ∘ e, h, funext fun y ↦ congrArg b (e.apply_symm_apply y)⟩,
    fun ⟨a, ha, hab⟩ ↦ by
      change a ∘ e.symm = b at hab
      subst hab
      convert ha; ext x; exact congrArg a (e.symm_apply_apply x)⟩

/-- Mapping along `Equiv.refl α` is the identity. -/
@[simp, grind =] theorem mapEquiv_refl (P : BasePolymatroid α) :
    P.mapEquiv (Equiv.refl α) = P :=
  ext (by simp) fun I _ ↦ by simp

/-- Composition of coordinate equivalences. -/
@[simp] theorem mapEquiv_trans (P : BasePolymatroid α) {γ : Type*} (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    (P.mapEquiv e₁).mapEquiv e₂ = P.mapEquiv (e₁.trans e₂) :=
  ext (by simp [Finset.map_map]) fun K _ ↦ by simp [Finset.map_map]

end Symmetries

/-! ### 5. Nontriviality and Separating Witnesses -/

section Witnesses
variable {α : Type*}

/-- On any `[Nontrivial α]`, `BasePolymatroid α` is nontrivial (`empty α ≠ uniformTop {x} 1`). -/
instance instNontrivial [Nontrivial α] : Nontrivial (BasePolymatroid α) := by
  obtain ⟨x, _⟩ := exists_pair_ne α
  refine ⟨⟨empty α, uniformTop {x} 1 zero_le_one, fun h ↦ ?_⟩⟩
  have hE : (empty α).E = (uniformTop {x} 1 zero_le_one).E := congrArg E h
  exact (Finset.singleton_nonempty x).ne_empty hE.symm

/-- Positive witness on `[Nontrivial α]` of a signed base polymatroid with strictly negative rank
and non-monotone rank function (`translate (uniformTop {x} 0) (-2)` on `{x}`). -/
theorem exists_signed_neg_rk [Nontrivial α] :
    ∃ (P : BasePolymatroid α) (a : α → ℤ) (e : α),
      e ∈ P.E ∧ P.IsBase a ∧ a e < 0 ∧ P.rk {e} < P.rk ∅ := by
  obtain ⟨x, _⟩ := exists_pair_ne α
  classical
  let c : α → ℤ := fun u ↦ if u = x then -2 else 0
  let P := (uniformTop {x} 0 le_rfl).translate c
  refine ⟨P, c, x, by simp [P], ?_, by simp [c], ?_⟩
  · have hc0 : ∀ u ∉ (uniformTop {x} 0 le_rfl).E, c u = 0 := fun u hu ↦
      ite_eq_right_iff.mpr fun hux ↦ (hu (Finset.mem_singleton.mpr hux)).elim
    rw [isBase_translate_iff hc0]
    simp only [sub_self]
    refine ⟨fun _ _ ↦ rfl, fun I hI ↦ ?_, by simp [uniformTop]⟩
    rcases Finset.subset_singleton_iff.mp hI with rfl | rfl
    · simp
    · simp [uniformTop_rk_singleton le_rfl (Finset.mem_singleton_self x)]
  · simp [P, c]

/-- Negative witness on `[Nontrivial α]` for `IsBase`, `IsTight`, and `IsBasePolymatroidSet`. -/
theorem exists_non_isBase_and_non_isBasePolymatroidSet [Nontrivial α] :
    ∃ (P : BasePolymatroid α) (b : α → ℤ) (I : Finset α) (B : Finset (α → ℤ)),
      ¬ P.IsBase b ∧ I ⊆ P.E ∧ ¬ P.IsTight b I ∧
      B.Nonempty ∧ ¬ IsBasePolymatroidSet P.E B := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  classical
  let P := uniformTop ({x, y} : Finset α) 1 zero_le_one
  let a₁ : α → ℤ := fun u ↦ if u = x then 2 else 0
  let a₂ : α → ℤ := fun u ↦ if u = y then 2 else 0
  have hrkP : P.rk {x, y} = 1 := uniformTop_rk_of_exists zero_le_one
    ⟨x, Finset.mem_insert_self x {y}, Finset.mem_insert_self x {y}⟩
  refine ⟨P, fun _ ↦ 1, {x, y}, {a₁, a₂}, ?_, Finset.Subset.rfl, ?_, by simp, ?_⟩
  · intro hb
    have htot := hb.sum_ground_eq_rk
    change ∑ _ ∈ ({x, y} : Finset α), (1 : ℤ) = P.rk {x, y} at htot
    rw [Finset.sum_pair hxy, hrkP] at htot
    omega
  · rintro ⟨_, hsum⟩
    rw [Finset.sum_pair hxy, hrkP] at hsum
    omega
  · intro hBP
    obtain ⟨j, hjE, haj, hstep, _⟩ := hBP.exchange a₁ (by simp) a₂ (by simp) x
      (by simp [P]) (by simp [a₁, a₂, hxy])
    have hjy : j = y := by
      rcases Finset.mem_insert.mp hjE with rfl | hjy
      · simp [a₁, a₂, hxy] at haj
      · exact Finset.mem_singleton.mp hjy
    subst hjy
    have hmem : elemStep a₁ x j = a₁ ∨ elemStep a₁ x j = a₂ := by simpa using hstep
    rcases hmem with h1 | h2
    · have hx := congrFun h1 x
      simp [a₁, hxy] at hx
    · have hx := congrFun h2 x
      simp [a₁, a₂, hxy] at hx

end Witnesses

end BasePolymatroid


