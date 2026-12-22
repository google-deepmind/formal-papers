module

public import PaperLib.Combinatorics.Matroid.Intersection

import Mathlib.Tactic.TautoSet

/-!
# Polymatroids, Minors, Direct Sums, and Isomorphisms

Finite integer polymatroids `Polymatroid α` on finite ground sets, `k`-polymatroids, canonical
constructors (and the `1`-polymatroid / finite matroid equivalence), minors (`restrict`, `delete`,
`contract`, `IsMinor`), direct sums, isomorphisms, minor-closed classes, and excluded minors.

## Main declarations

- `Polymatroid`, `Polymatroid.ext`, `Polymatroid.r`, `Polymatroid.rk_mono`,
  `Polymatroid.rk_submod`, `Polymatroid.ofSetRank`, `Polymatroid.intRk`, `Polymatroid.ofIntRank`:
  finite integer polymatroids, core rank API, and integer-rank bridge.
- `Polymatroid.IsKPolymatroid`, `Polymatroid.IsKPolymatroid.rk_le_mul_ncard`: `k`-polymatroids
  and cardinality rank bounds.
- `Polymatroid.emptyOn`, `Polymatroid.singleton`, `Polymatroid.uniformOn`,
  `Polymatroid.ofMatroid`, `Polymatroid.toMatroid`, `Polymatroid.ofMatroid_toMatroid`,
  `Polymatroid.toMatroid_ofMatroid`, `Polymatroid.isKPolymatroid_one_iff`: canonical constructors
  and the equivalence between `1`-polymatroids and finite matroids.
- `Polymatroid.restrict`, `Polymatroid.delete`, `Polymatroid.contract`,
  `Polymatroid.delete_contract_comm`, `Polymatroid.IsMinor`,
  `Polymatroid.IsMinor.exists_delete_or_contract_of_ne`: minors, deletion/contraction
  commutation, and single-element proper-minor reduction.
- `Polymatroid.disjointSum`, `Polymatroid.sum`: internal and external direct sums.
- `Polymatroid.Iso`, `Polymatroid.IsIso`, `Polymatroid.HasIsoMinor`, `Polymatroid.IsMinorClosed`,
  `Polymatroid.IsExcludedMinor`, `Polymatroid.isExcludedMinor_iff_forall_elem`: isomorphisms,
  isomorphic minors, minor-closed classes, and excluded minors.
-/

@[expose] public section

open Set Function Set.Notation

/-- A finite integer polymatroid on ambient type `α`: a finite ground set `E : Set α` equipped
with a normalized, monotone, submodular rank function `rk : Set α → ℕ` depending only on
intersections with `E`. -/
structure Polymatroid (α : Type*) where
  /-- Ground set of the polymatroid. -/
  E : Set α
  /-- Rank function `rk : Set α → ℕ`, normalized off the ground set via `rk_inter_ground`. -/
  rk : Set α → ℕ
  /-- The ground set `E` is finite. -/
  finite_ground : E.Finite
  /-- The empty set has rank `0`. -/
  rk_empty : rk ∅ = 0
  /-- Rank depends only on the intersection with the ground set `E`. -/
  rk_inter_ground : ∀ X, rk (X ∩ E) = rk X
  /-- Monotonicity of `rk` on subsets of the ground set `E`. -/
  rk_mono' : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E → rk X ≤ rk Y
  /-- Submodularity of `rk` on subsets of the ground set `E`. -/
  rk_submod' : ∀ ⦃X Y⦄, X ⊆ E → Y ⊆ E → rk (X ∩ Y) + rk (X ∪ Y) ≤ rk X + rk Y

attribute [simp] Polymatroid.rk_empty Polymatroid.rk_inter_ground

namespace Polymatroid

/-! ### 1. Core Rank API and Integer-Rank Bridge -/

section Basic
variable {α : Type*} {P Q : Polymatroid α} {X Y S : Set α} {e : α}

/-- Extensionality for polymatroids: equal ground sets and equal rank on ground subsets. -/
@[ext] theorem ext {P Q : Polymatroid α} (hE : P.E = Q.E) (hrk : ∀ X ⊆ P.E, P.rk X = Q.rk X) :
    P = Q := by
  cases P; cases Q; dsimp only at hE hrk; subst hE; congr; funext X
  rename_i _ _ _ hintP _ _ _ _ _ hintQ _ _
  rw [← hintP X, ← hintQ X]; exact hrk (X ∩ _) inter_subset_right

/-- Total rank of a polymatroid `P`, equal to `P.rk P.E`. -/
def r (P : Polymatroid α) : ℕ := P.rk P.E

/-- Unfolded definition of `Polymatroid.r`. -/
lemma r_def (P : Polymatroid α) : P.r = P.rk P.E := rfl

/-- The rank of the ground set `P.E` equals `P.r`. -/
@[simp] lemma rk_ground (P : Polymatroid α) : P.rk P.E = P.r := rfl

/-- Unconditional monotonicity of the polymatroid rank function `P.rk`. -/
lemma rk_mono (P : Polymatroid α) : Monotone P.rk := fun X Y hXY ↦ by
  rw [← P.rk_inter_ground X, ← P.rk_inter_ground Y]
  exact P.rk_mono' (inter_subset_inter_left P.E hXY) inter_subset_right

/-- Unconditional submodularity of the polymatroid rank function `P.rk`. -/
theorem rk_submod (P : Polymatroid α) (X Y : Set α) :
    P.rk (X ∩ Y) + P.rk (X ∪ Y) ≤ P.rk X + P.rk Y := by
  have h := P.rk_submod' (X := X ∩ P.E) (Y := Y ∩ P.E) inter_subset_right inter_subset_right
  have h1 : (X ∩ P.E) ∩ (Y ∩ P.E) = (X ∩ Y) ∩ P.E := by tauto_set
  have h2 : (X ∩ P.E) ∪ (Y ∩ P.E) = (X ∪ Y) ∩ P.E := by tauto_set
  rwa [h1, h2, P.rk_inter_ground, P.rk_inter_ground, P.rk_inter_ground, P.rk_inter_ground] at h

/-- The rank function `P.rk : Set α → ℕ` satisfies `TauCeti.IsSubmodular`. -/
theorem isSubmodular_rk (P : Polymatroid α) : TauCeti.IsSubmodular P.rk :=
  (TauCeti.isSubmodular_def P.rk).mpr fun X Y ↦
    (add_comm (P.rk (X ∪ Y)) (P.rk (X ∩ Y))).trans_le (P.rk_submod X Y)

/-- Every set has rank at most the total rank `P.r`. -/
lemma rk_le_r (P : Polymatroid α) (X : Set α) : P.rk X ≤ P.r := by
  rw [← P.rk_ground, ← P.rk_inter_ground]; exact P.rk_mono inter_subset_right

/-- Subadditivity of `P.rk` under binary union. -/
lemma rk_union_le_add (P : Polymatroid α) (X Y : Set α) : P.rk (X ∪ Y) ≤ P.rk X + P.rk Y :=
  (Nat.le_add_left _ _).trans (P.rk_submod X Y)

/-- Subadditivity of `P.rk` over any finite set: `P.rk S ≤ ∑ e ∈ hS.toFinset, P.rk {e}`. -/
lemma rk_le_sum_singleton (P : Polymatroid α) {S : Set α} (hS : S.Finite) :
    P.rk S ≤ ∑ e ∈ hS.toFinset, P.rk {e} := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty => simp
  | @insert a s has hs ih =>
    have hto : (hs.insert a).toFinset = insert a hs.toFinset := by ext x; simp
    rw [hto, Finset.sum_insert (by simpa using has), ← singleton_union]
    exact (P.rk_union_le_add {a} s).trans (Nat.add_le_add_left ih (P.rk {a}))

/-- Removing elements from a set cannot increase its rank. -/
lemma rk_sdiff_le (P : Polymatroid α) (X Y : Set α) : P.rk (X \ Y) ≤ P.rk X :=
  P.rk_mono sdiff_subset

lemma rk_eq_zero_of_disjoint (P : Polymatroid α) (h : Disjoint X P.E) : P.rk X = 0 := by
  rw [← P.rk_inter_ground, h.inter_eq, P.rk_empty]

lemma rk_singleton_eq_zero_of_notMem (P : Polymatroid α) (he : e ∉ P.E) : P.rk {e} = 0 :=
  P.rk_eq_zero_of_disjoint (disjoint_singleton_left.mpr he)

/-- Construct a `Polymatroid α` on finite `E` from any normalized, monotone, submodular function
`ρ : Set α → ℕ` on subsets of `E`, clamping off-ground sets via `X ∩ E`. -/
def ofSetRank (E : Set α) (hE : E.Finite) (ρ : Set α → ℕ) (h0 : ρ ∅ = 0)
    (hm : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E → ρ X ≤ ρ Y)
    (hs : ∀ ⦃X Y⦄, X ⊆ E → Y ⊆ E → ρ (X ∩ Y) + ρ (X ∪ Y) ≤ ρ X + ρ Y) : Polymatroid α where
  E := E; rk := fun X ↦ ρ (X ∩ E); finite_ground := hE; rk_empty := by simp [h0]
  rk_inter_ground := fun _ ↦ by rw [inter_assoc, inter_self]
  rk_mono' := fun _ _ hXY hYE ↦ by
    simpa [inter_eq_self_of_subset_left (hXY.trans hYE), inter_eq_self_of_subset_left hYE] using
      hm hXY hYE
  rk_submod' := fun _ _ hXE hYE ↦ by
    simpa [inter_eq_self_of_subset_left (inter_subset_left.trans hXE),
      inter_eq_self_of_subset_left (union_subset hXE hYE),
      inter_eq_self_of_subset_left hXE, inter_eq_self_of_subset_left hYE] using hs hXE hYE

section RankBridge
variable (E : Set α) (hE : E.Finite) (ρ : Set α → ℕ) (h0 : ρ ∅ = 0)
  (hm : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E → ρ X ≤ ρ Y)
  (hs : ∀ ⦃X Y⦄, X ⊆ E → Y ⊆ E → ρ (X ∩ Y) + ρ (X ∪ Y) ≤ ρ X + ρ Y)
@[simp] lemma ofSetRank_ground : (ofSetRank E hE ρ h0 hm hs).E = E := rfl

@[simp] lemma ofSetRank_rk (X : Set α) : (ofSetRank E hE ρ h0 hm hs).rk X = ρ (X ∩ E) := rfl
end RankBridge

/-- Integer-valued rank function `intRk P X = (P.rk X : ℤ)`. -/
def intRk (P : Polymatroid α) (X : Set α) : ℤ := (P.rk X : ℤ)

lemma intRk_def (P : Polymatroid α) (X : Set α) : P.intRk X = (P.rk X : ℤ) := rfl

@[simp] lemma intRk_empty (P : Polymatroid α) : P.intRk ∅ = 0 := by simp [intRk_def]

@[simp] lemma intRk_inter_ground (P : Polymatroid α) (X : Set α) :
    P.intRk (X ∩ P.E) = P.intRk X := by simp [intRk_def]

lemma intRk_nonneg (P : Polymatroid α) (X : Set α) : 0 ≤ P.intRk X := Int.natCast_nonneg _

lemma intRk_mono (P : Polymatroid α) : Monotone P.intRk :=
  fun _ _ h ↦ Int.ofNat_le.mpr (P.rk_mono h)

lemma intRk_submod (P : Polymatroid α) (X Y : Set α) :
    P.intRk (X ∩ Y) + P.intRk (X ∪ Y) ≤ P.intRk X + P.intRk Y := by
  simp only [intRk_def, ← Int.natCast_add, Int.ofNat_le]; exact P.rk_submod X Y

/-- Construct a `Polymatroid α` on finite `E` from an integer-valued normalized, monotone,
submodular function `ρ : Set α → ℤ` (deducing `0 ≤ ρ X` automatically). -/
def ofIntRank (E : Set α) (hE : E.Finite) (ρ : Set α → ℤ) (h0 : ρ ∅ = 0)
    (hm : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E → ρ X ≤ ρ Y)
    (hs : ∀ ⦃X Y⦄, X ⊆ E → Y ⊆ E → ρ (X ∩ Y) + ρ (X ∪ Y) ≤ ρ X + ρ Y) : Polymatroid α :=
  have hnn : ∀ ⦃X⦄, X ⊆ E → ((ρ X).toNat : ℤ) = ρ X :=
    fun _ hXE ↦ Int.toNat_of_nonneg (h0 ▸ hm (empty_subset _) hXE)
  ofSetRank E hE (fun X ↦ (ρ X).toNat) (by rw [h0]; rfl)
    (fun _ _ hXY hYE ↦ by
      have := hnn (hXY.trans hYE); have := hnn hYE; have := hm hXY hYE; omega)
    (fun X Y hXE hYE ↦ by
      have := hnn (inter_subset_left.trans hXE : X ∩ Y ⊆ E); have := hnn (union_subset hXE hYE)
      have := hnn hXE; have := hnn hYE; have := hs hXE hYE; omega)

section IntRankBridge
variable (E : Set α) (hE : E.Finite) (ρ : Set α → ℤ) (h0 : ρ ∅ = 0)
  (hm : ∀ ⦃X Y⦄, X ⊆ Y → Y ⊆ E → ρ X ≤ ρ Y)
  (hs : ∀ ⦃X Y⦄, X ⊆ E → Y ⊆ E → ρ (X ∩ Y) + ρ (X ∪ Y) ≤ ρ X + ρ Y)
@[simp] lemma ofIntRank_ground : (ofIntRank E hE ρ h0 hm hs).E = E := rfl

@[simp] lemma ofIntRank_intRk (X : Set α) : (ofIntRank E hE ρ h0 hm hs).intRk X = ρ (X ∩ E) :=
  Int.toNat_of_nonneg (h0 ▸ hm (empty_subset _) inter_subset_right)
end IntRankBridge
end Basic

/-! ### 2. `k`-Polymatroids -/

section KPolymatroid
variable {α : Type*} {P : Polymatroid α} {k l : ℕ} {X Y : Set α}

/-- A polymatroid `P` is a `k`-polymatroid if every element of `P.E` has rank at most `k`. -/
def IsKPolymatroid (k : ℕ) (P : Polymatroid α) : Prop := ∀ e ∈ P.E, P.rk {e} ≤ k

/-- Unfolded definition of `Polymatroid.IsKPolymatroid`. -/
lemma isKPolymatroid_def (k : ℕ) (P : Polymatroid α) :
    P.IsKPolymatroid k ↔ ∀ e ∈ P.E, P.rk {e} ≤ k := Iff.rfl

/-- Unconditional characterization of `IsKPolymatroid` over all elements `e : α`. -/
lemma isKPolymatroid_iff (k : ℕ) (P : Polymatroid α) :
    P.IsKPolymatroid k ↔ ∀ e : α, P.rk {e} ≤ k :=
  ⟨fun h e ↦ (em (e ∈ P.E)).elim (h e) fun he ↦
      (P.rk_singleton_eq_zero_of_notMem he).le.trans (Nat.zero_le k), fun h e _ ↦ h e⟩

/-- Monotonicity of `IsKPolymatroid` in the bound `k`. -/
lemma IsKPolymatroid.mono (hP : P.IsKPolymatroid k) (hkl : k ≤ l) : P.IsKPolymatroid l :=
  fun e he ↦ (hP e he).trans hkl

lemma isKPolymatroid_r (P : Polymatroid α) : P.IsKPolymatroid P.r := fun e _ ↦ P.rk_le_r {e}

lemma IsKPolymatroid.rk_insert_le (hP : P.IsKPolymatroid k) (X : Set α) (e : α) :
    P.rk (insert e X) ≤ P.rk X + k :=
  (singleton_union ▸ P.rk_union_le_add {e} X).trans <| by
    have := (isKPolymatroid_iff k P).mp hP e; omega

/-- Relative cardinality bound: for `X ⊆ Y ⊆ P.E`, `P.rk Y ≤ P.rk X + k * (Y \ X).ncard`. -/
lemma IsKPolymatroid.rk_union_le_add_mul_ncard_sdiff (hP : P.IsKPolymatroid k)
    (hXY : X ⊆ Y) (hYE : Y ⊆ P.E) : P.rk Y ≤ P.rk X + k * (Y \ X).ncard := by
  suffices ∀ D : Set α, D.Finite → P.rk (X ∪ D) ≤ P.rk X + k * D.ncard by
    simpa [union_sdiff_cancel hXY] using
      this (Y \ X) (P.finite_ground.subset (sdiff_subset.trans hYE))
  intro D hD
  induction D, hD using Set.Finite.induction_on with
  | empty => simp
  | @insert a s has hs ih =>
    rw [union_insert, ncard_insert_of_notMem has hs]
    exact (hP.rk_insert_le (X ∪ s) a).trans <| by
      rw [Nat.mul_add, mul_one, ← add_assoc]; exact Nat.add_le_add_right ih k

/-- Cardinality bound in a `k`-polymatroid: `P.rk X ≤ k * (X ∩ P.E).ncard`. -/
lemma IsKPolymatroid.rk_le_mul_ncard (hP : P.IsKPolymatroid k) (X : Set α) :
    P.rk X ≤ k * (X ∩ P.E).ncard := by
  rw [← P.rk_inter_ground X]
  simpa using hP.rk_union_le_add_mul_ncard_sdiff (empty_subset (X ∩ P.E)) inter_subset_right

/-- Total rank bound in a `k`-polymatroid: `P.r ≤ k * P.E.ncard`. -/
lemma IsKPolymatroid.r_le_mul_ncard (hP : P.IsKPolymatroid k) : P.r ≤ k * P.E.ncard := by
  simpa using hP.rk_le_mul_ncard P.E
end KPolymatroid

/-! ### 3. Canonical Constructors and Equivalence with Finite Matroids -/

section Constructors
variable {α : Type*}

/-- The empty polymatroid on `α`. -/
def emptyOn (α : Type*) : Polymatroid α :=
  ofSetRank ∅ finite_empty (fun _ ↦ 0) rfl (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ le_rfl)

@[simp] lemma emptyOn_ground : (emptyOn α).E = ∅ := rfl

@[simp] lemma emptyOn_rk (X : Set α) : (emptyOn α).rk X = 0 := rfl

@[simp] lemma emptyOn_r : (emptyOn α).r = 0 := rfl

@[simp] lemma isKPolymatroid_emptyOn (k : ℕ) : (emptyOn α).IsKPolymatroid k := fun _ h ↦ h.elim

/-- The single-element polymatroid on `{e}` assigning rank `m` when `e ∈ X` and `0` otherwise. -/
noncomputable def singleton (e : α) (m : ℕ) : Polymatroid α := by
  classical
  exact ofSetRank {e} (finite_singleton e) (fun X ↦ if e ∈ X then m else 0) (by simp)
    (fun X Y hXY _ ↦ by
      split_ifs with h1 h2 <;> [exact le_rfl; exact (h2 (hXY h1)).elim; exact Nat.zero_le m; rfl])
    (fun X Y _ _ ↦ by by_cases hX : e ∈ X <;> by_cases hY : e ∈ Y <;> simp [hX, hY])

@[simp] lemma singleton_ground (e : α) (m : ℕ) : (singleton e m).E = {e} := rfl

lemma singleton_rk_of_mem {e : α} {m : ℕ} {X : Set α} (he : e ∈ X) :
    (singleton e m).rk X = m := by classical simp [singleton, he]

lemma singleton_rk_of_notMem {e : α} {m : ℕ} {X : Set α} (he : e ∉ X) :
    (singleton e m).rk X = 0 := by classical simp [singleton, he]

@[simp] lemma singleton_rk_self (e : α) (m : ℕ) : (singleton e m).rk {e} = m :=
  singleton_rk_of_mem (mem_singleton e)

@[simp] lemma singleton_r (e : α) (m : ℕ) : (singleton e m).r = m := singleton_rk_self e m

@[simp] lemma isKPolymatroid_singleton_iff (k : ℕ) (e : α) (m : ℕ) :
    (singleton e m).IsKPolymatroid k ↔ m ≤ k := by simp [isKPolymatroid_def]

/-- The uniform `(k, r)`-polymatroid on finite `E`, with rank `min (k * (X ∩ E).ncard) r`. -/
noncomputable def uniformOn (E : Set α) (hE : E.Finite) (k r : ℕ) : Polymatroid α :=
  ofSetRank E hE (fun X ↦ min (k * X.ncard) r) (by simp)
    (fun _ _ hXY hYE ↦ min_le_min_right r <| Nat.mul_le_mul_left k <|
      ncard_le_ncard hXY (hE.subset hYE))
    (fun X Y hXE hYE ↦ by
      have hX := hE.subset hXE; have hY := hE.subset hYE
      have hmul : k * (X ∪ Y).ncard + k * (X ∩ Y).ncard = k * X.ncard + k * Y.ncard := by
        rw [← Nat.mul_add, ncard_union_add_ncard_inter X Y hX hY, Nat.mul_add]
      have := Nat.mul_le_mul_left k (ncard_le_ncard (inter_subset_left : X ∩ Y ⊆ X) hX)
      have := Nat.mul_le_mul_left k (ncard_le_ncard (inter_subset_right : X ∩ Y ⊆ Y) hY)
      omega)

@[simp] lemma uniformOn_ground (E : Set α) (hE : E.Finite) (k r : ℕ) :
    (uniformOn E hE k r).E = E := rfl

@[simp] lemma uniformOn_rk (E : Set α) (hE : E.Finite) (k r : ℕ) (X : Set α) :
    (uniformOn E hE k r).rk X = min (k * (X ∩ E).ncard) r := rfl

lemma uniformOn_rk_of_subset {E : Set α} (hE : E.Finite) (k r : ℕ) {X : Set α} (hX : X ⊆ E) :
    (uniformOn E hE k r).rk X = min (k * X.ncard) r := by
  rw [uniformOn_rk, inter_eq_self_of_subset_left hX]

@[simp] lemma uniformOn_r (E : Set α) (hE : E.Finite) (k r : ℕ) :
    (uniformOn E hE k r).r = min (k * E.ncard) r := by
  rw [r_def, uniformOn_ground, uniformOn_rk_of_subset hE k r Subset.rfl]

lemma uniformOn_isKPolymatroid (E : Set α) (hE : E.Finite) (k r : ℕ) :
    (uniformOn E hE k r).IsKPolymatroid k := fun e he ↦ by
  rw [uniformOn_rk_of_subset hE k r (singleton_subset_iff.mpr he), ncard_singleton, mul_one]
  exact min_le_left k r

/-- View any finite matroid `M` as a `1`-polymatroid via its rank function `M.rk`. -/
noncomputable def ofMatroid (M : Matroid α) [M.Finite] : Polymatroid α where
  E := M.E; rk := M.rk; finite_ground := M.ground_finite; rk_empty := M.rk_empty
  rk_inter_ground := M.rk_inter_ground; rk_mono' := fun _ _ hXY _ ↦ M.rk_mono hXY
  rk_submod' := fun X Y _ _ ↦ M.rk_submod X Y

@[simp] lemma ofMatroid_ground (M : Matroid α) [M.Finite] : (ofMatroid M).E = M.E := rfl

@[simp] lemma ofMatroid_rk (M : Matroid α) [M.Finite] (X : Set α) :
    (ofMatroid M).rk X = M.rk X := rfl

@[simp] lemma ofMatroid_r (M : Matroid α) [M.Finite] : (ofMatroid M).r = M.rank := M.rk_ground

lemma ofMatroid_isKPolymatroid_one (M : Matroid α) [M.Finite] :
    (ofMatroid M).IsKPolymatroid 1 := fun e _ ↦ by
  rw [ofMatroid_rk]; exact (Matroid.rk_le_ncard (finite_singleton e)).trans_eq (ncard_singleton e)

lemma IsKPolymatroid.isMatroidRankOn {P : Polymatroid α} (hP : P.IsKPolymatroid 1) :
    Matroid.IsMatroidRankOn P.E P.rk :=
  ⟨P.rk_empty, fun X _ e _ ↦ ⟨P.rk_mono (subset_insert e X), hP.rk_insert_le X e⟩,
    fun X _ Y _ ↦ P.rk_submod X Y⟩

/-- Construct the finite matroid associated with a `1`-polymatroid `P` via
`Matroid.ofSubmodularRank`. -/
def toMatroid (P : Polymatroid α) (hP : P.IsKPolymatroid 1) : Matroid α :=
  Matroid.ofSubmodularRank P.finite_ground P.rk hP.isMatroidRankOn

/-- The matroid `P.toMatroid hP` of a `1`-polymatroid `P` is finite. -/
instance instFiniteToMatroid (P : Polymatroid α) (hP : P.IsKPolymatroid 1) :
    (P.toMatroid hP).Finite := ⟨P.finite_ground⟩

@[simp] lemma toMatroid_ground (P : Polymatroid α) (hP : P.IsKPolymatroid 1) :
    (P.toMatroid hP).E = P.E := rfl

@[simp] lemma toMatroid_rk (P : Polymatroid α) (hP : P.IsKPolymatroid 1) (X : Set α) :
    (P.toMatroid hP).rk X = P.rk X := by
  rw [toMatroid, Matroid.ofSubmodularRank_rk_eq', P.rk_inter_ground]

@[simp] lemma toMatroid_rank (P : Polymatroid α) (hP : P.IsKPolymatroid 1) :
    (P.toMatroid hP).rank = P.r := by
  rw [← Matroid.rk_ground, toMatroid_ground, toMatroid_rk, rk_ground]

/-- Converting a `1`-polymatroid to a matroid and back recovers the original polymatroid. -/
@[simp] theorem ofMatroid_toMatroid (P : Polymatroid α) (hP : P.IsKPolymatroid 1) :
    ofMatroid (P.toMatroid hP) = P := ext rfl fun _ _ ↦ by simp

/-- Converting a finite matroid to a `1`-polymatroid and back recovers the original matroid. -/
@[simp] theorem toMatroid_ofMatroid (M : Matroid α) [M.Finite] :
    (ofMatroid M).toMatroid (ofMatroid_isKPolymatroid_one M) = M :=
  (Matroid.eq_ofSubmodularRank M).symm

/-- A polymatroid is a `1`-polymatroid iff it arises from a finite matroid. -/
theorem isKPolymatroid_one_iff (P : Polymatroid α) :
    P.IsKPolymatroid 1 ↔ ∃ (M : Matroid α) (_ : M.Finite), P = ofMatroid M :=
  ⟨fun hP ↦ ⟨P.toMatroid hP, inferInstance, (ofMatroid_toMatroid P hP).symm⟩,
    fun ⟨M, _, h⟩ ↦ h ▸ ofMatroid_isKPolymatroid_one M⟩
end Constructors

/-! ### 4. Minors: Restriction, Deletion, Contraction, and `IsMinor` -/

section Minors
variable {α : Type*} {P Q R : Polymatroid α} {C D X : Set α} {k : ℕ}

/-- Restriction of `P` to `R : Set α`, with ground `P.E ∩ R` and restricted rank. -/
def restrict (P : Polymatroid α) (R : Set α) : Polymatroid α :=
  ofSetRank (P.E ∩ R) (P.finite_ground.inter_of_left R) P.rk P.rk_empty
    (fun _ _ hXY _ ↦ P.rk_mono hXY) (fun X Y _ _ ↦ P.rk_submod X Y)

@[simp] lemma restrict_ground (P : Polymatroid α) (R : Set α) :
    (P.restrict R).E = P.E ∩ R := rfl

@[simp] lemma restrict_rk (P : Polymatroid α) (R X : Set α) :
    (P.restrict R).rk X = P.rk (X ∩ (P.E ∩ R)) := rfl

lemma restrict_rk_of_subset (P : Polymatroid α) {R X : Set α} (hX : X ⊆ P.E ∩ R) :
    (P.restrict R).rk X = P.rk X := by rw [restrict_rk, inter_eq_self_of_subset_left hX]

@[simp] lemma restrict_ground_eq (P : Polymatroid α) : P.restrict P.E = P :=
  ext (inter_self P.E) fun _ hX ↦ by
    rw [restrict_rk, inter_self, inter_eq_self_of_subset_left (by simpa using hX)]

@[simp] lemma restrict_restrict (P : Polymatroid α) (R₁ R₂ : Set α) :
    (P.restrict R₁).restrict R₂ = P.restrict (R₁ ∩ R₂) :=
  ext (by simp [inter_assoc]) fun _ _ ↦ by
    simp only [restrict_rk, restrict_ground]; congr 1; tauto_set

lemma IsKPolymatroid.restrict (hP : P.IsKPolymatroid k) (R : Set α) :
    (P.restrict R).IsKPolymatroid k := fun e he ↦ by
  rw [restrict_rk_of_subset P (singleton_subset_iff.mpr he)]; exact hP e he.1

/-- Deletion of `D : Set α` from `P`, defined as `P.restrict (P.E \ D)`. -/
def delete (P : Polymatroid α) (D : Set α) : Polymatroid α := P.restrict (P.E \ D)

@[simp] lemma delete_ground (P : Polymatroid α) (D : Set α) :
    (P.delete D).E = P.E \ D := inter_eq_right.mpr sdiff_subset

@[simp] lemma delete_rk (P : Polymatroid α) (D X : Set α) :
    (P.delete D).rk X = P.rk (X ∩ (P.E \ D)) := by
  rw [delete, restrict_rk, inter_eq_right.mpr sdiff_subset]

lemma delete_rk_eq_sdiff (P : Polymatroid α) (D X : Set α) :
    (P.delete D).rk X = P.rk (X \ D) := by
  rw [delete_rk, show X ∩ (P.E \ D) = (X \ D) ∩ P.E by tauto_set, P.rk_inter_ground]

lemma delete_rk_of_subset (P : Polymatroid α) {D X : Set α} (hX : X ⊆ P.E \ D) :
    (P.delete D).rk X = P.rk X := by rw [delete_rk, inter_eq_self_of_subset_left hX]

@[simp] lemma delete_empty (P : Polymatroid α) : P.delete ∅ = P := by simp [delete]

@[simp] lemma delete_delete (P : Polymatroid α) (D₁ D₂ : Set α) :
    (P.delete D₁).delete D₂ = P.delete (D₁ ∪ D₂) :=
  ext (by simp [sdiff_sdiff]) fun _ _ ↦ by
    rw [delete_rk_eq_sdiff, delete_rk_eq_sdiff, delete_rk_eq_sdiff, sdiff_sdiff, union_comm]

lemma delete_inter_ground (P : Polymatroid α) (D : Set α) : P.delete (D ∩ P.E) = P.delete D :=
  ext (by ext x; simp) fun X _ ↦ by
    rw [delete_rk, delete_rk, show X ∩ (P.E \ (D ∩ P.E)) = X ∩ (P.E \ D) by tauto_set]

lemma IsKPolymatroid.delete (hP : P.IsKPolymatroid k) (D : Set α) :
    (P.delete D).IsKPolymatroid k := hP.restrict (P.E \ D)

/-- Contraction of `C : Set α` in `P`, with ground set `P.E \ C` and rank
`X ↦ P.rk ((X ∩ (P.E \ C)) ∪ (C ∩ P.E)) - P.rk (C ∩ P.E)`. -/
def contract (P : Polymatroid α) (C : Set α) : Polymatroid α :=
  ofSetRank (P.E \ C) P.finite_ground.sdiff (fun X ↦ P.rk (X ∪ (C ∩ P.E)) - P.rk (C ∩ P.E))
    (by simp) (fun _ _ h _ ↦ Nat.sub_le_sub_right (P.rk_mono (union_subset_union_left _ h)) _)
    (fun X Y _ _ ↦ by
      have h1 : (X ∩ Y) ∪ (C ∩ P.E) = (X ∪ (C ∩ P.E)) ∩ (Y ∪ (C ∩ P.E)) := by tauto_set
      have h2 : (X ∪ Y) ∪ (C ∩ P.E) = (X ∪ (C ∩ P.E)) ∪ (Y ∪ (C ∩ P.E)) := by tauto_set
      rw [h1, h2]
      have := P.rk_mono (subset_union_right : C ∩ P.E ⊆ X ∪ (C ∩ P.E))
      have := P.rk_mono (subset_union_right : C ∩ P.E ⊆ Y ∪ (C ∩ P.E))
      have := P.rk_mono (h1 ▸ subset_union_right : C ∩ P.E ⊆ (X ∪ (C ∩ P.E)) ∩ (Y ∪ (C ∩ P.E)))
      have := P.rk_mono (h2 ▸ subset_union_right : C ∩ P.E ⊆ (X ∪ (C ∩ P.E)) ∪ (Y ∪ (C ∩ P.E)))
      have := P.rk_submod (X ∪ (C ∩ P.E)) (Y ∪ (C ∩ P.E)); omega)

@[simp] lemma contract_ground (P : Polymatroid α) (C : Set α) : (P.contract C).E = P.E \ C := rfl

@[simp] lemma contract_rk (P : Polymatroid α) (C X : Set α) :
    (P.contract C).rk X = P.rk (X ∪ C) - P.rk C := by
  change P.rk ((X ∩ (P.E \ C)) ∪ (C ∩ P.E)) - P.rk (C ∩ P.E) = P.rk (X ∪ C) - P.rk C
  rw [show (X ∩ (P.E \ C)) ∪ (C ∩ P.E) = (X ∪ C) ∩ P.E by tauto_set,
    P.rk_inter_ground, P.rk_inter_ground]

lemma contract_rk_add_rk (P : Polymatroid α) (C X : Set α) :
    (P.contract C).rk X + P.rk C = P.rk (X ∪ C) := by
  have := P.rk_mono (subset_union_right : C ⊆ X ∪ C); rw [contract_rk]; omega

@[simp] lemma contract_empty (P : Polymatroid α) : P.contract ∅ = P :=
  ext sdiff_empty fun _ _ ↦ by simp

@[simp] lemma contract_contract (P : Polymatroid α) (C₁ C₂ : Set α) :
    (P.contract C₁).contract C₂ = P.contract (C₁ ∪ C₂) :=
  ext (by simp [sdiff_sdiff]) fun X _ ↦ by
    have := P.rk_mono (subset_union_left : C₁ ⊆ C₁ ∪ C₂)
    have := P.rk_mono (subset_union_right : C₁ ∪ C₂ ⊆ X ∪ (C₁ ∪ C₂))
    have hu : (X ∪ C₂) ∪ C₁ = X ∪ (C₁ ∪ C₂) := by tauto_set
    simp only [contract_rk, hu, union_comm C₂ C₁]; omega

lemma contract_inter_ground (P : Polymatroid α) (C : Set α) :
    P.contract (C ∩ P.E) = P.contract C :=
  ext (by ext x; simp) fun X _ ↦ by
    rw [contract_rk, contract_rk, ← P.rk_inter_ground (X ∪ (C ∩ P.E)),
      show (X ∪ (C ∩ P.E)) ∩ P.E = (X ∪ C) ∩ P.E by tauto_set, P.rk_inter_ground,
      P.rk_inter_ground]

lemma IsKPolymatroid.contract (hP : P.IsKPolymatroid k) (C : Set α) :
    (P.contract C).IsKPolymatroid k := fun e he ↦ by
  have := P.contract_rk_add_rk C {e}; have := P.rk_union_le_add {e} C; have := hP e he.1; omega

/-- Deletion and contraction commute on disjoint sets `D` and `C`. -/
theorem delete_contract_comm (P : Polymatroid α) {D C : Set α} (h : Disjoint D C) :
    (P.delete D).contract C = (P.contract C).delete D := by
  refine ext (by ext x; simp only [contract_ground, delete_ground, mem_sdiff]; tauto) ?_
  intro X hX; rw [contract_ground, delete_ground] at hX
  rw [contract_rk, delete_rk_eq_sdiff, delete_rk_eq_sdiff, delete_rk_eq_sdiff, contract_rk,
    union_sdiff_distrib, sdiff_eq_left.mpr (disjoint_sdiff_left.mono_left (hX.trans sdiff_subset)),
    sdiff_eq_left.mpr h.symm]

/-- `Q` is a minor of `P` if `Q = (P.delete D).contract C` for disjoint subsets `C, D ⊆ P.E`. -/
def IsMinor (Q P : Polymatroid α) : Prop :=
  ∃ C D, C ⊆ P.E ∧ D ⊆ P.E ∧ Disjoint C D ∧ Q = (P.delete D).contract C

/-- Unfolded definition of `Polymatroid.IsMinor`. -/
lemma isMinor_def (Q P : Polymatroid α) :
    Q.IsMinor P ↔
      ∃ C D, C ⊆ P.E ∧ D ⊆ P.E ∧ Disjoint C D ∧ Q = (P.delete D).contract C := Iff.rfl

/-- Every polymatroid is a minor of itself. -/
@[refl] lemma isMinor_refl (P : Polymatroid α) : P.IsMinor P :=
  ⟨∅, ∅, empty_subset _, empty_subset _, disjoint_bot_left, by simp⟩

/-- Deleting any set yields a minor. -/
lemma delete_isMinor (P : Polymatroid α) (D : Set α) : (P.delete D).IsMinor P :=
  ⟨∅, D ∩ P.E, empty_subset _, inter_subset_right, disjoint_bot_left,
    by rw [delete_inter_ground, contract_empty]⟩

/-- Contracting any set yields a minor. -/
lemma contract_isMinor (P : Polymatroid α) (C : Set α) : (P.contract C).IsMinor P :=
  ⟨C ∩ P.E, ∅, inter_subset_right, empty_subset _, disjoint_bot_right,
    by rw [delete_empty, contract_inter_ground]⟩

/-- Restricting to any set yields a minor. -/
lemma restrict_isMinor (P : Polymatroid α) (R : Set α) : (P.restrict R).IsMinor P := by
  have h : P.restrict R = P.delete (P.E \ R) := ext (by ext x; simp) fun X _ ↦ by
    rw [restrict_rk, delete_rk, show X ∩ (P.E \ (P.E \ R)) = X ∩ (P.E ∩ R) by tauto_set]
  exact h ▸ P.delete_isMinor (P.E \ R)

/-- Transitivity of the polymatroid minor relation. -/
@[trans] theorem IsMinor.trans (hRQ : R.IsMinor Q) (hQP : Q.IsMinor P) : R.IsMinor P := by
  obtain ⟨C₁, D₁, hC₁, hD₁, hCD₁, rfl⟩ := hQP
  obtain ⟨C₂, D₂, hC₂, hD₂, hCD₂, rfl⟩ := hRQ
  rw [contract_ground, delete_ground] at hC₂ hD₂
  have hD₂C₁ : Disjoint D₂ C₁ := disjoint_left.mpr fun _ hD hC ↦ (hD₂ hD).2 hC
  have hC₂D₁ : Disjoint C₂ D₁ := disjoint_left.mpr fun _ hC hD ↦ (hC₂ hC).1.2 hD
  have hsub : (P.E \ D₁) \ C₁ ⊆ P.E := sdiff_subset.trans sdiff_subset
  refine ⟨C₁ ∪ C₂, D₁ ∪ D₂, union_subset hC₁ (hC₂.trans hsub), union_subset hD₁ (hD₂.trans hsub),
    ?_, by rw [← delete_contract_comm (P.delete D₁) hD₂C₁, delete_delete, contract_contract]⟩
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  exact ⟨⟨hCD₁, hD₂C₁.symm⟩, ⟨hC₂D₁, hCD₂⟩⟩

/-- The ground set of a minor is contained in the ambient ground set. -/
lemma IsMinor.subset_ground (h : Q.IsMinor P) : Q.E ⊆ P.E := by
  obtain ⟨_, D, _, _, _, rfl⟩ := h
  exact sdiff_subset.trans (delete_ground P D ▸ sdiff_subset)

/-- Minors of a `k`-polymatroid are `k`-polymatroids. -/
lemma IsMinor.isKPolymatroid (h : Q.IsMinor P) (hP : P.IsKPolymatroid k) :
    Q.IsKPolymatroid k := by obtain ⟨C, D, _, _, _, rfl⟩ := h; exact (hP.delete D).contract C

/-- Taking a minor cannot increase the total rank `r`. -/
lemma IsMinor.r_le (h : Q.IsMinor P) : Q.r ≤ P.r := by
  obtain ⟨C, D, _, _, _, rfl⟩ := h
  rw [r_def, contract_ground, contract_rk, delete_rk_eq_sdiff]
  exact (Nat.sub_le _ _).trans (P.rk_le_r _)

/-- A minor having the same ground set as `P` equals `P`. -/
lemma IsMinor.eq_of_ground_eq (h : Q.IsMinor P) (hE : Q.E = P.E) : Q = P := by
  obtain ⟨C, D, hCE, hDE, _, rfl⟩ := h; rw [contract_ground, delete_ground] at hE
  have hD : D = ∅ := eq_empty_iff_forall_notMem.mpr fun e h ↦
    ((hE.symm ▸ hDE h : e ∈ (P.E \ D) \ C).1.2 h)
  have hC : C = ∅ := eq_empty_iff_forall_notMem.mpr fun e h ↦
    ((hE.symm ▸ hCE h : e ∈ (P.E \ D) \ C).2 h)
  simp [hD, hC]

lemma IsMinor.antisymm (h₁ : Q.IsMinor P) (h₂ : P.IsMinor Q) : Q = P :=
  h₁.eq_of_ground_eq (Subset.antisymm h₁.subset_ground h₂.subset_ground)

/-- Every proper minor `Q` of `P` is a minor of `P.delete {e}` or `P.contract {e}` for some
`e ∈ P.E`. -/
theorem IsMinor.exists_delete_or_contract_of_ne (h : Q.IsMinor P) (hne : Q ≠ P) :
    ∃ e ∈ P.E, Q.IsMinor (P.delete {e}) ∨ Q.IsMinor (P.contract {e}) := by
  obtain ⟨C, D, hCE, hDE, hCD, rfl⟩ := h
  by_cases hD : D.Nonempty
  · obtain ⟨e, heD⟩ := hD
    have hC' : C ⊆ (P.delete {e}).E :=
      delete_ground P {e} ▸ fun _ hC ↦ ⟨hCE hC, fun hxe ↦ hCD.le_bot ⟨hC, hxe ▸ heD⟩⟩
    exact ⟨e, hDE heD, Or.inl ⟨C, D \ {e}, hC', delete_ground P {e} ▸ sdiff_subset_sdiff_left hDE,
      hCD.mono_right sdiff_subset,
      by rw [delete_delete, singleton_union, insert_sdiff_singleton, insert_eq_of_mem heD]⟩⟩
  · obtain rfl : D = ∅ := not_nonempty_iff_eq_empty.mp hD
    obtain ⟨e, heC⟩ : C.Nonempty := by
      by_contra hC; exact hne (by simp [not_nonempty_iff_eq_empty.mp hC])
    exact ⟨e, hCE heC, Or.inr ⟨C \ {e}, ∅,
      contract_ground P {e} ▸ sdiff_subset_sdiff_left hCE, empty_subset _, disjoint_bot_right, by
        rw [delete_empty, delete_empty, contract_contract, singleton_union, insert_sdiff_singleton,
          insert_eq_of_mem heC]⟩⟩
end Minors

/-! ### 5. Direct Sums -/

section DirectSum
variable {α β : Type*} {k : ℕ}

/-- Internal direct sum `P₁.disjointSum P₂ h` of polymatroids with disjoint ground sets. -/
def disjointSum (P₁ P₂ : Polymatroid α) (h : Disjoint P₁.E P₂.E) : Polymatroid α where
  E := P₁.E ∪ P₂.E; rk := fun X ↦ P₁.rk X + P₂.rk X
  finite_ground := P₁.finite_ground.union P₂.finite_ground; rk_empty := by simp
  rk_inter_ground := fun X ↦ by
    rw [← P₁.rk_inter_ground (X ∩ _), ← P₂.rk_inter_ground (X ∩ _),
      show (X ∩ (P₁.E ∪ P₂.E)) ∩ P₁.E = X ∩ P₁.E by tauto_set,
      show (X ∩ (P₁.E ∪ P₂.E)) ∩ P₂.E = X ∩ P₂.E by tauto_set,
      P₁.rk_inter_ground, P₂.rk_inter_ground]
  rk_mono' := fun _ _ hXY _ ↦ add_le_add (P₁.rk_mono hXY) (P₂.rk_mono hXY)
  rk_submod' := fun X Y _ _ ↦ by have := P₁.rk_submod X Y; have := P₂.rk_submod X Y; omega

@[simp] lemma disjointSum_ground (P₁ P₂ : Polymatroid α) (h : Disjoint P₁.E P₂.E) :
    (P₁.disjointSum P₂ h).E = P₁.E ∪ P₂.E := rfl

@[simp] lemma disjointSum_rk (P₁ P₂ : Polymatroid α) (h : Disjoint P₁.E P₂.E) (X : Set α) :
    (P₁.disjointSum P₂ h).rk X = P₁.rk X + P₂.rk X := rfl

@[simp] lemma disjointSum_r (P₁ P₂ : Polymatroid α) (h : Disjoint P₁.E P₂.E) :
    (P₁.disjointSum P₂ h).r = P₁.r + P₂.r := by
  rw [r_def, disjointSum_ground, disjointSum_rk, ← P₁.rk_inter_ground (P₁.E ∪ P₂.E),
    ← P₂.rk_inter_ground (P₁.E ∪ P₂.E), inter_eq_right.mpr subset_union_left,
    inter_eq_right.mpr subset_union_right, rk_ground, rk_ground]

lemma disjointSum_comm (P₁ P₂ : Polymatroid α) (h : Disjoint P₁.E P₂.E) :
    P₁.disjointSum P₂ h = P₂.disjointSum P₁ h.symm :=
  ext (union_comm _ _) fun _ _ ↦ add_comm _ _

lemma IsKPolymatroid.disjointSum {P₁ P₂ : Polymatroid α} (h₁ : P₁.IsKPolymatroid k)
    (h₂ : P₂.IsKPolymatroid k) (h : Disjoint P₁.E P₂.E) :
    (P₁.disjointSum P₂ h).IsKPolymatroid k := by
  rintro e (he₁ | he₂)
  · simpa [P₂.rk_singleton_eq_zero_of_notMem (disjoint_left.mp h he₁)] using h₁ e he₁
  · simpa [P₁.rk_singleton_eq_zero_of_notMem (disjoint_right.mp h he₂)] using h₂ e he₂

lemma disjointSum_delete (P₁ P₂ : Polymatroid α) (h : Disjoint P₁.E P₂.E) (D : Set α) :
    (P₁.disjointSum P₂ h).delete D = (P₁.delete D).disjointSum (P₂.delete D)
      (h.mono (delete_ground P₁ D ▸ sdiff_subset) (delete_ground P₂ D ▸ sdiff_subset)) :=
  ext (by simp [union_sdiff_distrib]) fun _ _ ↦ by simp only [delete_rk_eq_sdiff, disjointSum_rk]

lemma disjointSum_contract (P₁ P₂ : Polymatroid α) (h : Disjoint P₁.E P₂.E) (C : Set α) :
    (P₁.disjointSum P₂ h).contract C =
      (P₁.contract C).disjointSum (P₂.contract C) (h.mono sdiff_subset sdiff_subset) :=
  ext (by simp [union_sdiff_distrib]) fun X _ ↦ by
    have := P₁.rk_mono (subset_union_right : C ⊆ X ∪ C)
    have := P₂.rk_mono (subset_union_right : C ⊆ X ∪ C)
    simp only [contract_rk, disjointSum_rk]; omega

private lemma delete_contract_union_disjoint (P : Polymatroid α) {C₁ C₂ D₁ D₂ : Set α}
    (hC₁ : C₁ ⊆ P.E) (hD₁ : D₁ ⊆ P.E) (hCD₁ : Disjoint C₁ D₁)
    (hC₂ : Disjoint P.E C₂) (hD₂ : Disjoint P.E D₂) :
    (P.delete (D₁ ∪ D₂)).contract (C₁ ∪ C₂) = (P.delete D₁).contract C₁ := by
  have hd : (D₁ ∪ D₂) ∩ P.E = D₁ := by
    rw [union_inter_distrib_right, hD₂.symm.inter_eq, union_empty, inter_eq_left.mpr hD₁]
  have hsub : C₁ ⊆ P.E \ D₁ := fun _ hx ↦ ⟨hC₁ hx, fun hD ↦ hCD₁.le_bot ⟨hx, hD⟩⟩
  have hc : (C₁ ∪ C₂) ∩ (P.E \ D₁) = C₁ := by
    rw [union_inter_distrib_right, (hC₂.mono_left sdiff_subset).symm.inter_eq, union_empty,
      inter_eq_left.mpr hsub]
  rw [← delete_inter_ground P (D₁ ∪ D₂), hd,
    ← contract_inter_ground (P.delete D₁) (C₁ ∪ C₂), delete_ground, hc]

lemma IsMinor.disjointSum {Q₁ Q₂ P₁ P₂ : Polymatroid α} (h₁ : Q₁.IsMinor P₁)
    (h₂ : Q₂.IsMinor P₂) (hP : Disjoint P₁.E P₂.E) :
    (Q₁.disjointSum Q₂ (hP.mono h₁.subset_ground h₂.subset_ground)).IsMinor
      (P₁.disjointSum P₂ hP) := by
  obtain ⟨C₁, D₁, hC₁, hD₁, hCD₁, rfl⟩ := h₁
  obtain ⟨C₂, D₂, hC₂, hD₂, hCD₂, rfl⟩ := h₂
  refine ⟨C₁ ∪ C₂, D₁ ∪ D₂, union_subset_union hC₁ hC₂,
    union_subset_union hD₁ hD₂, ?_, ?_⟩
  · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hCD₁, hP.mono hC₁ hD₂⟩, ⟨hP.symm.mono hC₂ hD₁, hCD₂⟩⟩
  · rw [disjointSum_delete, disjointSum_contract]; congr 1
    · exact (delete_contract_union_disjoint P₁ hC₁ hD₁ hCD₁ (hP.mono_right hC₂)
        (hP.mono_right hD₂)).symm
    · rw [union_comm D₁ D₂, union_comm C₁ C₂]
      exact (delete_contract_union_disjoint P₂ hC₂ hD₂ hCD₂ (hP.symm.mono_right hC₁)
        (hP.symm.mono_right hD₁)).symm

lemma isMinor_disjointSum_left (P₁ P₂ : Polymatroid α) (h : Disjoint P₁.E P₂.E) :
    P₁.IsMinor (P₁.disjointSum P₂ h) := by
  refine ⟨∅, P₂.E, empty_subset _, subset_union_right, disjoint_bot_left, ?_⟩
  rw [contract_empty]
  refine ext (by rw [delete_ground, disjointSum_ground, union_sdiff_right, h.sdiff_eq_left])
    fun X hX ↦ ?_
  rw [delete_rk_eq_sdiff, disjointSum_rk, sdiff_eq_left.mpr (h.mono_left hX),
    P₂.rk_eq_zero_of_disjoint (h.mono_left hX), add_zero]

lemma isMinor_disjointSum_right (P₁ P₂ : Polymatroid α) (h : Disjoint P₁.E P₂.E) :
    P₂.IsMinor (P₁.disjointSum P₂ h) := by
  rw [disjointSum_comm]; exact isMinor_disjointSum_left P₂ P₁ h.symm

/-- External direct sum `P₁.sum P₂` of polymatroids on `α ⊕ β`. -/
def sum (P₁ : Polymatroid α) (P₂ : Polymatroid β) : Polymatroid (α ⊕ β) where
  E := Sum.inl '' P₁.E ∪ Sum.inr '' P₂.E
  rk := fun X ↦ P₁.rk (Sum.inl ⁻¹' X) + P₂.rk (Sum.inr ⁻¹' X)
  finite_ground := (P₁.finite_ground.image Sum.inl).union (P₂.finite_ground.image Sum.inr)
  rk_empty := by simp
  rk_inter_ground := fun X ↦ by
    have h1 : Sum.inl ⁻¹' (X ∩ (Sum.inl '' P₁.E ∪ Sum.inr '' P₂.E)) =
        Sum.inl ⁻¹' X ∩ P₁.E := by ext a; simp
    have h2 : Sum.inr ⁻¹' (X ∩ (Sum.inl '' P₁.E ∪ Sum.inr '' P₂.E)) =
        Sum.inr ⁻¹' X ∩ P₂.E := by ext b; simp
    rw [h1, h2, P₁.rk_inter_ground, P₂.rk_inter_ground]
  rk_mono' := fun _ _ hXY _ ↦
    add_le_add (P₁.rk_mono (preimage_mono hXY)) (P₂.rk_mono (preimage_mono hXY))
  rk_submod' := fun X Y _ _ ↦ by
    have := P₁.rk_submod (Sum.inl ⁻¹' X) (Sum.inl ⁻¹' Y)
    have := P₂.rk_submod (Sum.inr ⁻¹' X) (Sum.inr ⁻¹' Y)
    rw [preimage_inter, preimage_inter, preimage_union, preimage_union]; omega

@[simp] lemma sum_ground (P₁ : Polymatroid α) (P₂ : Polymatroid β) :
    (P₁.sum P₂).E = Sum.inl '' P₁.E ∪ Sum.inr '' P₂.E := rfl

@[simp] lemma sum_rk (P₁ : Polymatroid α) (P₂ : Polymatroid β) (X : Set (α ⊕ β)) :
    (P₁.sum P₂).rk X = P₁.rk (Sum.inl ⁻¹' X) + P₂.rk (Sum.inr ⁻¹' X) := rfl

@[simp] lemma sum_r (P₁ : Polymatroid α) (P₂ : Polymatroid β) :
    (P₁.sum P₂).r = P₁.r + P₂.r := by
  have h1 : Sum.inl ⁻¹' (Sum.inl '' P₁.E ∪ Sum.inr '' P₂.E) = P₁.E := by ext a; simp
  have h2 : Sum.inr ⁻¹' (Sum.inl '' P₁.E ∪ Sum.inr '' P₂.E) = P₂.E := by ext b; simp
  rw [r_def, sum_ground, sum_rk, h1, h2, rk_ground, rk_ground]

lemma IsKPolymatroid.sum {P₁ : Polymatroid α} {P₂ : Polymatroid β}
    (h₁ : P₁.IsKPolymatroid k) (h₂ : P₂.IsKPolymatroid k) :
    (P₁.sum P₂).IsKPolymatroid k := by
  rintro x (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
  · rw [sum_rk, show Sum.inl ⁻¹' ({Sum.inl a} : Set (α ⊕ β)) = {a} by ext z; simp,
      show Sum.inr ⁻¹' ({Sum.inl a} : Set (α ⊕ β)) = ∅ by ext z; simp]
    simpa using h₁ a ha
  · rw [sum_rk, show Sum.inl ⁻¹' ({Sum.inr b} : Set (α ⊕ β)) = ∅ by ext z; simp,
      show Sum.inr ⁻¹' ({Sum.inr b} : Set (α ⊕ β)) = {b} by ext z; simp]
    simpa using h₂ b hb

lemma sum_delete (P₁ : Polymatroid α) (P₂ : Polymatroid β) (D : Set (α ⊕ β)) :
    (P₁.sum P₂).delete D =
      (P₁.delete (Sum.inl ⁻¹' D)).sum (P₂.delete (Sum.inr ⁻¹' D)) :=
  ext (by ext (a | b) <;> simp) fun _ _ ↦ by
    simp only [delete_rk_eq_sdiff, sum_rk, preimage_sdiff]

lemma sum_contract (P₁ : Polymatroid α) (P₂ : Polymatroid β) (C : Set (α ⊕ β)) :
    (P₁.sum P₂).contract C =
      (P₁.contract (Sum.inl ⁻¹' C)).sum (P₂.contract (Sum.inr ⁻¹' C)) := by
  refine ext (by ext (a | b) <;> simp) fun X _ ↦ ?_
  have := P₁.rk_mono (subset_union_right : Sum.inl ⁻¹' C ⊆ Sum.inl ⁻¹' X ∪ Sum.inl ⁻¹' C)
  have := P₂.rk_mono (subset_union_right : Sum.inr ⁻¹' C ⊆ Sum.inr ⁻¹' X ∪ Sum.inr ⁻¹' C)
  simp only [contract_rk, sum_rk, preimage_union]; omega

lemma IsMinor.sum {Q₁ P₁ : Polymatroid α} {Q₂ P₂ : Polymatroid β}
    (h₁ : Q₁.IsMinor P₁) (h₂ : Q₂.IsMinor P₂) :
    (Q₁.sum Q₂).IsMinor (P₁.sum P₂) := by
  obtain ⟨C₁, D₁, hC₁, hD₁, hCD₁, rfl⟩ := h₁
  obtain ⟨C₂, D₂, hC₂, hD₂, hCD₂, rfl⟩ := h₂
  refine ⟨Sum.inl '' C₁ ∪ Sum.inr '' C₂, Sum.inl '' D₁ ∪ Sum.inr '' D₂,
    union_subset_union (image_mono hC₁) (image_mono hC₂),
    union_subset_union (image_mono hD₁) (image_mono hD₂), ?_, ?_⟩
  · rw [disjoint_left]; rintro (a | b) ha hb
    · exact hCD₁.le_bot ⟨by simpa using ha, by simpa using hb⟩
    · exact hCD₂.le_bot ⟨by simpa using ha, by simpa using hb⟩
  · rw [sum_delete, sum_contract,
      show Sum.inl ⁻¹' (Sum.inl '' D₁ ∪ Sum.inr '' D₂) = D₁ by ext a; simp,
      show Sum.inr ⁻¹' (Sum.inl '' D₁ ∪ Sum.inr '' D₂) = D₂ by ext b; simp,
      show Sum.inl ⁻¹' (Sum.inl '' C₁ ∪ Sum.inr '' C₂) = C₁ by ext a; simp,
      show Sum.inr ⁻¹' (Sum.inl '' C₁ ∪ Sum.inr '' C₂) = C₂ by ext b; simp]
end DirectSum

/-! ### 6. Isomorphisms, Minor-Closed Classes, and Excluded Minors -/

section Isomorphism
variable {α β γ : Type*} {P : Polymatroid α} {Q : Polymatroid β} {R : Polymatroid γ}

/-- A bundled isomorphism between polymatroids `P` and `Q`: an equivalence `P.E ≃ Q.E`
preserving `rk` on subsets of `P.E`. -/
@[ext] structure Iso (P : Polymatroid α) (Q : Polymatroid β) where
  /-- Ground-set equivalence between `P.E` and `Q.E`. -/
  toEquiv : P.E ≃ Q.E
  /-- Rank preservation on subsets of the ground set `P.E`. -/
  rk_image' : ∀ X ⊆ P.E, Q.rk ((↑) '' (toEquiv '' (P.E ↓∩ X))) = P.rk X

namespace Iso

/-- Image of a set `X : Set α` in `Set β` along `e : P.Iso Q`. -/
def image (e : P.Iso Q) (X : Set α) : Set β := (↑) '' (e.toEquiv '' (P.E ↓∩ X))

lemma image_def (e : P.Iso Q) (X : Set α) :
    e.image X = (↑) '' (e.toEquiv '' (P.E ↓∩ X)) := rfl

@[simp] lemma image_subset_ground (e : P.Iso Q) (X : Set α) : e.image X ⊆ Q.E := by
  rintro _ ⟨⟨_, hy⟩, _, rfl⟩; exact hy

lemma image_inter_ground (e : P.Iso Q) (X : Set α) : e.image (X ∩ P.E) = e.image X := by
  ext y; simp [image_def]

@[simp] lemma image_empty (e : P.Iso Q) : e.image ∅ = ∅ := by simp [image_def]

@[simp] lemma image_ground (e : P.Iso Q) : e.image P.E = Q.E := by
  ext y; simp only [image_def, mem_image, Subtype.exists]
  exact ⟨fun ⟨_, h, _, rfl⟩ ↦ h, fun hy ↦ ⟨y, hy, ⟨(e.toEquiv.symm ⟨y, hy⟩).val,
    (e.toEquiv.symm ⟨y, hy⟩).property, (e.toEquiv.symm ⟨y, hy⟩).property, by simp⟩, rfl⟩⟩

@[simp] lemma image_union (e : P.Iso Q) (X Y : Set α) :
    e.image (X ∪ Y) = e.image X ∪ e.image Y := by
  rw [image_def, preimage_union, Set.image_union, Set.image_union, ← image_def, ← image_def]

@[simp] lemma image_inter (e : P.Iso Q) (X Y : Set α) :
    e.image (X ∩ Y) = e.image X ∩ e.image Y := by
  rw [image_def, preimage_inter, Set.image_inter e.toEquiv.injective,
    Set.image_inter Subtype.val_injective, ← image_def, ← image_def]

@[simp] lemma image_sdiff (e : P.Iso Q) (X Y : Set α) :
    e.image (X \ Y) = e.image X \ e.image Y := by
  rw [image_def, preimage_sdiff, Set.image_sdiff e.toEquiv.injective,
    Set.image_sdiff Subtype.val_injective, ← image_def, ← image_def]

lemma image_mono (e : P.Iso Q) {X Y : Set α} (hXY : X ⊆ Y) : e.image X ⊆ e.image Y :=
  Set.image_mono (Set.image_mono (preimage_mono hXY))

lemma image_singleton (e : P.Iso Q) {x : α} (hx : x ∈ P.E) :
    e.image {x} = {(e.toEquiv ⟨x, hx⟩ : β)} := by
  ext y; simp only [image_def, mem_image, mem_preimage, mem_singleton_iff, Subtype.exists]
  exact ⟨fun ⟨_, _, ⟨_, _, rfl, hab⟩, rfl⟩ ↦ congr_arg Subtype.val hab.symm,
    fun h ↦ h ▸ ⟨_, (e.toEquiv ⟨x, hx⟩).property, ⟨x, hx, rfl, rfl⟩, rfl⟩⟩

private lemma preimage_image_eq (e : P.Iso Q) (X : Set α) :
    Q.E ↓∩ e.image X = e.toEquiv '' (P.E ↓∩ X) := Subtype.val_injective.preimage_image _

@[simp] lemma ncard_image (e : P.Iso Q) {X : Set α} (hX : X ⊆ P.E) :
    (e.image X).ncard = X.ncard := by
  rw [image_def, ncard_image_of_injective _ Subtype.val_injective,
    ncard_image_of_injective _ e.toEquiv.injective,
    ← ncard_image_of_injective _ Subtype.val_injective, Subtype.image_preimage_coe,
    inter_eq_self_of_subset_right hX]

@[simp] lemma rk_image (e : P.Iso Q) (X : Set α) : Q.rk (e.image X) = P.rk X := by
  rw [← e.image_inter_ground X, ← P.rk_inter_ground X]
  exact e.rk_image' (X ∩ P.E) inter_subset_right

/-- Isomorphic polymatroids have equal total rank `r`. -/
lemma r_eq (e : P.Iso Q) : P.r = Q.r := by rw [r_def, r_def, ← e.image_ground, e.rk_image P.E]

/-- Isomorphic polymatroids have ground sets of equal cardinality. -/
lemma ncard_ground_eq (e : P.Iso Q) : P.E.ncard = Q.E.ncard := by
  rw [← e.image_ground, e.ncard_image Subset.rfl]

/-- Identity isomorphism on a polymatroid `P`. -/
protected def refl (P : Polymatroid α) : P.Iso P where
  toEquiv := Equiv.refl P.E
  rk_image' := fun X hX ↦ by
    rw [show ((↑) '' ((Equiv.refl P.E) '' (P.E ↓∩ X)) : Set α) = X by
      simp [Subtype.image_preimage_coe, inter_eq_self_of_subset_right hX]]

@[simp] lemma refl_image {X : Set α} (hX : X ⊆ P.E) : (Iso.refl P).image X = X := by
  simp [image_def, Iso.refl, Subtype.image_preimage_coe, inter_eq_self_of_subset_right hX]

/-- Inverse of a polymatroid isomorphism `e : P.Iso Q`. -/
protected def symm (e : P.Iso Q) : Q.Iso P where
  toEquiv := e.toEquiv.symm
  rk_image' := fun Y hY ↦ by
    let X : Set α := (↑) '' (e.toEquiv.symm '' (Q.E ↓∩ Y))
    have hX : X ⊆ P.E := by rintro _ ⟨⟨_, hx⟩, _, rfl⟩; exact hx
    have himg : e.image X = Y := by
      rw [image_def, Subtype.val_injective.preimage_image, e.toEquiv.image_symm_image,
        Subtype.image_preimage_coe, inter_eq_self_of_subset_right hY]
    exact (e.rk_image' X hX).symm.trans (by rw [← image_def, himg])

@[simp] lemma symm_symm (e : P.Iso Q) : e.symm.symm = e := by ext x; rfl

@[simp] lemma symm_image_image (e : P.Iso Q) {X : Set α} (hX : X ⊆ P.E) :
    e.symm.image (e.image X) = X := by
  rw [image_def, e.preimage_image_eq, Iso.symm, e.toEquiv.symm_image_image,
    Subtype.image_preimage_coe, inter_eq_self_of_subset_right hX]

@[simp] lemma image_symm_image (e : P.Iso Q) {Y : Set β} (hY : Y ⊆ Q.E) :
    e.image (e.symm.image Y) = Y := e.symm.symm_image_image hY

/-- Composition of polymatroid isomorphisms `P.Iso Q` and `Q.Iso R`. -/
protected def trans (e₁ : P.Iso Q) (e₂ : Q.Iso R) : P.Iso R where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  rk_image' := fun X _ ↦ by
    have h : ((↑) '' ((e₁.toEquiv.trans e₂.toEquiv) '' (P.E ↓∩ X)) : Set γ) =
        e₂.image (e₁.image X) := by
      rw [e₂.image_def, e₁.preimage_image_eq, Equiv.coe_trans, Set.image_comp]
    rw [h, e₂.rk_image, e₁.rk_image]

@[simp] lemma trans_image (e₁ : P.Iso Q) (e₂ : Q.Iso R) (X : Set α) :
    (e₁.trans e₂).image X = e₂.image (e₁.image X) := by
  rw [e₂.image_def, e₁.preimage_image_eq, image_def, Iso.trans, Equiv.coe_trans, Set.image_comp]

/-- Isomorphic polymatroids agree on `IsKPolymatroid k`. -/
lemma isKPolymatroid_iff (e : P.Iso Q) (k : ℕ) : P.IsKPolymatroid k ↔ Q.IsKPolymatroid k := by
  refine ⟨fun hP y hy ↦ ?_, fun hQ x hx ↦ ?_⟩
  · rw [show y = (e.toEquiv (e.toEquiv.symm ⟨y, hy⟩) : β) by simp,
      ← e.image_singleton (e.toEquiv.symm ⟨y, hy⟩).property, e.rk_image]
    exact hP _ (e.toEquiv.symm ⟨y, hy⟩).property
  · rw [← e.rk_image {x}, e.image_singleton hx]; exact hQ _ (e.toEquiv ⟨x, hx⟩).property

/-- Construct an isomorphism from `f : α ≃ β` mapping `P.E` onto `Q.E` and preserving `rk`. -/
def ofEquiv (f : α ≃ β) (hE : f '' P.E = Q.E)
    (hrk : ∀ X ⊆ P.E, Q.rk (f '' X) = P.rk X) : P.Iso Q :=
  let hmem : ∀ x, x ∈ P.E ↔ f x ∈ Q.E := fun x ↦ by
    rw [← hE]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨_, ha, hfa⟩ ↦ f.injective hfa ▸ ha⟩
  { toEquiv := f.subtypeEquiv hmem
    rk_image' := fun X hX ↦ by
      have himg : ((↑) '' ((f.subtypeEquiv hmem) '' (P.E ↓∩ X)) : Set β) = f '' X := by
        ext y; constructor
        · rintro ⟨_, ⟨⟨a, _⟩, haX, rfl⟩, rfl⟩; exact ⟨a, haX, rfl⟩
        · rintro ⟨a, haX, rfl⟩
          exact ⟨⟨f a, (hmem a).mp (hX haX)⟩, ⟨⟨a, hX haX⟩, haX, rfl⟩, rfl⟩
      rw [himg, hrk X hX] }

/-- Construct an isomorphism from `f : α ≃ β` when both ground sets equal `Set.univ`. -/
def ofEquivUniv (f : α ≃ β) (hP : P.E = univ) (hQ : Q.E = univ)
    (hrk : ∀ X, Q.rk (f '' X) = P.rk X) : P.Iso Q :=
  ofEquiv f (by rw [hP, hQ, image_univ, Equiv.range_eq_univ]) fun X _ ↦ hrk X

/-- Induced equivalence between `E₀ ⊆ P.E` and `E₁ = e.image E₀` along `e : P.Iso Q`. -/
def subEquiv (e : P.Iso Q) {E₀ : Set α} {E₁ : Set β} (h₀ : E₀ ⊆ P.E)
    (h₁ : E₁ = e.image E₀) : E₀ ≃ E₁ where
  toFun x := ⟨(e.toEquiv ⟨x.val, h₀ x.property⟩).val,
    h₁.symm ▸ ⟨e.toEquiv ⟨x.val, h₀ x.property⟩, ⟨⟨x.val, h₀ x.property⟩, x.property, rfl⟩, rfl⟩⟩
  invFun y := ⟨(e.toEquiv.symm ⟨y.val, e.image_subset_ground E₀ (h₁ ▸ y.property)⟩).val, by
    have hy : y.val ∈ e.image E₀ := h₁ ▸ y.property
    obtain ⟨_, ⟨z, hz, rfl⟩, hv⟩ := hy
    have hze : (⟨y.val, e.image_subset_ground E₀ (h₁ ▸ y.property)⟩ : Q.E) = e.toEquiv z :=
      Subtype.ext hv.symm
    rwa [hze, Equiv.symm_apply_apply]⟩
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp

private lemma subEquiv_image (e : P.Iso Q) {E₀ : Set α} {E₁ : Set β} (h₀ : E₀ ⊆ P.E)
    (h₁ : E₁ = e.image E₀) (X : Set α) (hX : X ⊆ E₀) :
    ((↑) '' ((subEquiv e h₀ h₁) '' (E₀ ↓∩ X)) : Set β) = e.image X := by
  ext b; constructor
  · rintro ⟨_, ⟨⟨a, ha⟩, haX, rfl⟩, rfl⟩
    exact ⟨e.toEquiv ⟨a, h₀ ha⟩, ⟨⟨a, h₀ ha⟩, haX, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨a, _⟩, haX, rfl⟩, rfl⟩
    exact ⟨subEquiv e h₀ h₁ ⟨a, hX haX⟩, ⟨⟨a, hX haX⟩, haX, rfl⟩, rfl⟩

/-- Restriction isomorphism `(P.restrict R).Iso (Q.restrict (e.image R))`. -/
def restrict (e : P.Iso Q) (R : Set α) : (P.restrict R).Iso (Q.restrict (e.image R)) where
  toEquiv := subEquiv e (restrict_ground P R ▸ inter_subset_left) (by
    rw [restrict_ground, restrict_ground, e.image_inter, e.image_ground])
  rk_image' := fun X hX ↦ by
    have hsub : e.image X ⊆ Q.E ∩ e.image R :=
      subset_inter (e.image_subset_ground X) (e.image_mono (hX.trans inter_subset_right))
    rw [subEquiv_image e _ _ X hX, restrict_rk_of_subset P hX, restrict_rk_of_subset Q hsub,
      e.rk_image]

/-- Deletion isomorphism `(P.delete D).Iso (Q.delete (e.image D))`. -/
def delete (e : P.Iso Q) (D : Set α) : (P.delete D).Iso (Q.delete (e.image D)) where
  toEquiv := subEquiv e (delete_ground P D ▸ sdiff_subset) (by
    rw [delete_ground, delete_ground, e.image_sdiff, e.image_ground])
  rk_image' := fun X hX ↦ by
    have hX' : X ⊆ P.E \ D := by simpa [delete_ground] using hX
    have hsub : e.image X ⊆ Q.E \ e.image D := by
      rw [← e.image_ground, ← e.image_sdiff]; exact e.image_mono hX'
    rw [subEquiv_image e _ _ X hX, delete_rk_of_subset P hX', delete_rk_of_subset Q hsub,
      e.rk_image]

@[simp] lemma delete_image (e : P.Iso Q) (D : Set α) {X : Set α} (hX : X ⊆ P.E \ D) :
    (e.delete D).image X = e.image X :=
  subEquiv_image e (delete_ground P D ▸ sdiff_subset)
    (by rw [delete_ground, delete_ground, e.image_sdiff, e.image_ground]) X
    ((delete_ground P D).symm ▸ hX)

/-- Contraction isomorphism `(P.contract C).Iso (Q.contract (e.image C))`. -/
def contract (e : P.Iso Q) (C : Set α) : (P.contract C).Iso (Q.contract (e.image C)) where
  toEquiv := subEquiv e (contract_ground P C ▸ sdiff_subset) (by
    rw [contract_ground, contract_ground, e.image_sdiff, e.image_ground])
  rk_image' := fun X hX ↦ by
    rw [subEquiv_image e _ _ X hX, contract_rk, contract_rk, ← e.image_union,
      e.rk_image, e.rk_image]
end Iso

/-- Propositional existence of an isomorphism between polymatroids `P` and `Q`. -/
def IsIso (P : Polymatroid α) (Q : Polymatroid β) : Prop := Nonempty (P.Iso Q)

/-- Unfolded definition of `Polymatroid.IsIso`. -/
lemma isIso_def (P : Polymatroid α) (Q : Polymatroid β) :
    P.IsIso Q ↔ Nonempty (P.Iso Q) := Iff.rfl

/-- Reflexivity of `Polymatroid.IsIso`. -/
@[refl] lemma isIso_refl (P : Polymatroid α) : P.IsIso P := ⟨Iso.refl P⟩

/-- Symmetry of `Polymatroid.IsIso`. -/
@[symm] lemma IsIso.symm (h : P.IsIso Q) : Q.IsIso P := h.map Iso.symm

/-- Transitivity of `Polymatroid.IsIso`. -/
@[trans] lemma IsIso.trans (h₁ : P.IsIso Q) (h₂ : Q.IsIso R) : P.IsIso R :=
  Nonempty.map2 Iso.trans h₁ h₂

lemma IsIso.r_eq (h : P.IsIso Q) : P.r = Q.r := let ⟨e⟩ := h; e.r_eq

lemma IsIso.ncard_ground_eq (h : P.IsIso Q) : P.E.ncard = Q.E.ncard :=
  let ⟨e⟩ := h; e.ncard_ground_eq

lemma IsIso.isKPolymatroid_iff (h : P.IsIso Q) (k : ℕ) :
    P.IsKPolymatroid k ↔ Q.IsKPolymatroid k := let ⟨e⟩ := h; e.isKPolymatroid_iff k

/-- `P` has a minor isomorphic to `Q` (`HasIsoMinor P Q`). -/
def HasIsoMinor (P : Polymatroid α) (Q : Polymatroid β) : Prop :=
  ∃ P' : Polymatroid α, P'.IsMinor P ∧ P'.IsIso Q

/-- Unfolded definition of `Polymatroid.HasIsoMinor`. -/
lemma hasIsoMinor_def (P : Polymatroid α) (Q : Polymatroid β) :
    P.HasIsoMinor Q ↔ ∃ P' : Polymatroid α, P'.IsMinor P ∧ P'.IsIso Q := Iff.rfl

private lemma exists_isMinor_isIso_of_iso (e : P.Iso Q) {Q' : Polymatroid β} (hQ' : Q'.IsMinor Q) :
    ∃ P' : Polymatroid α, P'.IsMinor P ∧ P'.IsIso Q' := by
  obtain ⟨C, D, hCQ, hDQ, hCD, rfl⟩ := hQ'
  let C' := e.symm.image C; let D' := e.symm.image D
  have hC' : C' ⊆ P.E := e.symm.image_subset_ground C
  have hC'D' : Disjoint C' D' := by
    rw [disjoint_iff_inter_eq_empty, ← e.symm.image_inter, hCD.inter_eq, e.symm.image_empty]
  refine ⟨(P.delete D').contract C',
    ⟨C', D', hC', e.symm.image_subset_ground D, hC'D', rfl⟩, ?_⟩
  have hsub : C' ⊆ P.E \ D' :=
    fun _ hx ↦ ⟨hC' hx, fun hxD ↦ hC'D'.le_bot ⟨hx, hxD⟩⟩
  have heD : e.image D' = D := e.image_symm_image hDQ
  have heC : (e.delete D').image C' = C := by rw [e.delete_image D' hsub, e.image_symm_image hCQ]
  have hiso := (e.delete D').contract C'
  rw [← heD, ← heC]; exact ⟨hiso⟩

/-- Transitivity of `HasIsoMinor` across distinct ambient types. -/
theorem HasIsoMinor.trans (h₁ : P.HasIsoMinor Q) (h₂ : Q.HasIsoMinor R) : P.HasIsoMinor R := by
  obtain ⟨P₁, hP₁, ⟨e₁⟩⟩ := h₁; obtain ⟨Q₁, hQ₁, hQ₁R⟩ := h₂
  obtain ⟨P₂, hP₂, hP₂Q₁⟩ := exists_isMinor_isIso_of_iso e₁ hQ₁
  exact ⟨P₂, hP₂.trans hP₁, hP₂Q₁.trans hQ₁R⟩

/-- A class `C` of polymatroids on `α` is minor-closed if every minor of a member lies in `C`. -/
def IsMinorClosed (C : Polymatroid α → Prop) : Prop :=
  ∀ ⦃P Q : Polymatroid α⦄, Q.IsMinor P → C P → C Q

/-- Unfolded definition of `Polymatroid.IsMinorClosed`. -/
lemma isMinorClosed_def (C : Polymatroid α → Prop) :
    IsMinorClosed C ↔ ∀ ⦃P Q : Polymatroid α⦄, Q.IsMinor P → C P → C Q := Iff.rfl

lemma isMinorClosed_isKPolymatroid (k : ℕ) : IsMinorClosed (α := α) (IsKPolymatroid k) :=
  fun _ _ hQP hP ↦ hQP.isKPolymatroid hP

/-- `P` is an excluded minor for `C` if `P ∉ C` while every proper minor of `P` lies in `C`. -/
def IsExcludedMinor (C : Polymatroid α → Prop) (P : Polymatroid α) : Prop :=
  ¬ C P ∧ ∀ ⦃Q : Polymatroid α⦄, Q.IsMinor P → Q ≠ P → C Q

/-- Unfolded definition of `Polymatroid.IsExcludedMinor`. -/
lemma isExcludedMinor_def (C : Polymatroid α → Prop) (P : Polymatroid α) :
    IsExcludedMinor C P ↔
      ¬ C P ∧ ∀ ⦃Q : Polymatroid α⦄, Q.IsMinor P → Q ≠ P → C Q := Iff.rfl

/-- For a minor-closed class `C`, `P` is an excluded minor iff `¬ C P` and every single-element
deletion and single-element contraction of `P` lies in `C`. -/
theorem isExcludedMinor_iff_forall_elem {C : Polymatroid α → Prop} (hC : IsMinorClosed C)
    (P : Polymatroid α) :
    IsExcludedMinor C P ↔ ¬ C P ∧ ∀ e ∈ P.E, C (P.delete {e}) ∧ C (P.contract {e}) := by
  refine ⟨fun ⟨hnot, hmin⟩ ↦ ⟨hnot, fun e he ↦ ⟨hmin (P.delete_isMinor {e}) ?_,
      hmin (P.contract_isMinor {e}) ?_⟩⟩,
    fun ⟨hnot, helem⟩ ↦ ⟨hnot, fun Q hQP hne ↦ ?_⟩⟩
  · intro heq; exact (delete_ground P {e} ▸ heq.symm ▸ he : e ∈ P.E \ {e}).2 rfl
  · intro heq; exact (contract_ground P {e} ▸ heq.symm ▸ he : e ∈ P.E \ {e}).2 rfl
  · obtain ⟨e, heE, hdel | hcon⟩ := hQP.exists_delete_or_contract_of_ne hne
    · exact hC hdel (helem e heE).1
    · exact hC hcon (helem e heE).2

/-- Isomorphism transfer of `IsExcludedMinor` across types for isomorphism-invariant classes. -/
theorem IsIso.isExcludedMinor_iff.{u} {α β : Type u}
    {C : ∀ {γ : Type u}, Polymatroid γ → Prop}
    (hIso : ∀ {γ δ : Type u} {R : Polymatroid γ} {S : Polymatroid δ},
      R.IsIso S → (C R ↔ C S))
    {P : Polymatroid α} {Q : Polymatroid β} (hPQ : P.IsIso Q) :
    IsExcludedMinor C P ↔ IsExcludedMinor C Q := by
  suffices ∀ {γ δ : Type u} {R : Polymatroid γ} {S : Polymatroid δ},
      R.IsIso S → IsExcludedMinor C R → IsExcludedMinor C S from ⟨this hPQ, this hPQ.symm⟩
  intro γ δ R S ⟨e⟩ ⟨hnotR, hminR⟩
  refine ⟨fun hS ↦ hnotR ((hIso ⟨e⟩).mpr hS), fun S' hS' hne ↦ ?_⟩
  obtain ⟨R', hR', hR'S'⟩ := exists_isMinor_isIso_of_iso e hS'
  have hR'ne : R' ≠ R := fun heq ↦ hne <| hS'.eq_of_ground_eq <|
    eq_of_subset_of_ncard_le hS'.subset_ground
      (by rw [← hR'S'.ncard_ground_eq, heq, e.ncard_ground_eq]) S.finite_ground
  exact (hIso hR'S').mp (hminR hR' hR'ne)
end Isomorphism

/-! ### 7. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Non-vacuity witness for `IsKPolymatroid` on any nontrivial carrier `α`. -/
theorem exists_isKPolymatroid_nonempty (α : Type*) [Nontrivial α] (k : ℕ) :
    ∃ P : Polymatroid α, P.E.Nonempty ∧ P.r = k ∧ P.IsKPolymatroid k := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  exact ⟨singleton a k, ⟨a, mem_singleton a⟩, singleton_r a k,
    (isKPolymatroid_singleton_iff k a k).mpr le_rfl⟩

/-- Non-tautology witness for `IsKPolymatroid` on any nontrivial carrier `α`. -/
theorem exists_not_isKPolymatroid (α : Type*) [Nontrivial α] (k : ℕ) :
    ∃ P : Polymatroid α, P.E.Nonempty ∧ ¬ P.IsKPolymatroid k := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  exact ⟨singleton a (k + 1), ⟨a, mem_singleton a⟩,
    by rw [isKPolymatroid_singleton_iff]; omega⟩

/-- Non-vacuity witness for strict minors (`Q.IsMinor P` with `Q ≠ P` and `Q.E.Nonempty`). -/
theorem exists_isMinor_ne (α : Type*) [Nontrivial α] :
    ∃ Q P : Polymatroid α, Q.E.Nonempty ∧ Q ≠ P ∧ Q.IsMinor P := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let P : Polymatroid α := uniformOn {a, b} ((finite_singleton b).insert a) 1 2
  exact ⟨P.delete {b}, P, ⟨a, delete_ground P {b} ▸ ⟨mem_insert a {b}, hab⟩⟩,
    fun heq ↦ (delete_ground P {b} ▸ heq.symm ▸ mem_insert_of_mem a (mem_singleton b) :
      b ∈ P.E \ {b}).2 rfl, P.delete_isMinor {b}⟩

/-- Non-tautology witness for `IsMinor` on the same nonempty ground set. -/
theorem exists_not_isMinor (α : Type*) [Nontrivial α] :
    ∃ Q P : Polymatroid α, Q.E = P.E ∧ Q.E.Nonempty ∧ ¬ Q.IsMinor P := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  exact ⟨singleton a 1, singleton a 2, rfl, ⟨a, mem_singleton a⟩, fun hmin ↦ by
    have := congr_arg Polymatroid.r (hmin.eq_of_ground_eq rfl); simp only [singleton_r] at this
    omega⟩

/-- Non-vacuity witness for distinct isomorphic polymatroids (`P ≠ Q ∧ P.IsIso Q`). -/
theorem exists_isIso_ne (α : Type*) [Nontrivial α] :
    ∃ P Q : Polymatroid α, P.E.Nonempty ∧ P ≠ Q ∧ P.IsIso Q := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨singleton a 2, singleton b 2, ⟨a, mem_singleton a⟩,
    fun h ↦ hab (singleton_eq_singleton_iff.mp (congr_arg Polymatroid.E h)),
    ⟨Iso.ofEquiv (Equiv.swap a b) (by simp) fun X _ ↦ ?_⟩⟩
  by_cases ha : a ∈ X
  · have hb : b ∈ Equiv.swap a b '' X := ⟨a, ha, Equiv.swap_apply_left a b⟩
    rw [singleton_rk_of_mem ha, singleton_rk_of_mem hb]
  · refine (singleton_rk_of_notMem ?_).trans (singleton_rk_of_notMem ha).symm
    rintro ⟨x, hxX, hx⟩
    exact ha <| (Equiv.swap a b).injective (hx.trans (Equiv.swap_apply_left a b).symm) ▸ hxX

/-- Non-tautology witness for `IsIso` on the same nonempty ground set. -/
theorem exists_not_isIso_same_ground (α : Type*) [Nontrivial α] :
    ∃ P Q : Polymatroid α, P.E = Q.E ∧ P.E.Nonempty ∧ ¬ P.IsIso Q := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  exact ⟨singleton a 1, singleton a 2, rfl, ⟨a, mem_singleton a⟩, fun h ↦ by
    have := h.r_eq; simp only [singleton_r] at this; omega⟩

/-- Non-vacuity witness for `IsExcludedMinor`: `singleton a (k + 1)` is an excluded minor for the
class of `k`-polymatroids. -/
theorem exists_isExcludedMinor (α : Type*) [Nontrivial α] (k : ℕ) :
    ∃ P : Polymatroid α, P.E.Nonempty ∧ IsExcludedMinor (IsKPolymatroid k) P := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  refine ⟨singleton a (k + 1), ⟨a, mem_singleton a⟩, ?_⟩
  rw [isExcludedMinor_iff_forall_elem (isMinorClosed_isKPolymatroid k)]
  refine ⟨by rw [isKPolymatroid_singleton_iff]; omega, fun e he ↦ ?_⟩
  obtain rfl : e = a := mem_singleton_iff.mp he
  exact ⟨fun _ hx ↦ by simp at hx, fun _ hx ↦ by simp at hx⟩

/-- Non-tautology witness for `IsExcludedMinor` on any nontrivial carrier `α`. -/
theorem exists_not_isExcludedMinor (α : Type*) [Nontrivial α] (k : ℕ) :
    ∃ P : Polymatroid α, P.E.Nonempty ∧ ¬ IsExcludedMinor (IsKPolymatroid k) P := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  exact ⟨singleton a k, ⟨a, mem_singleton a⟩,
    fun h ↦ h.1 (by rw [isKPolymatroid_singleton_iff])⟩

end Witnesses

end Polymatroid
