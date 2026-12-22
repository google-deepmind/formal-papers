module

public import PaperLib.Combinatorics.Matroid.Rank
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Defs

import PaperLib.Combinatorics.Matroid.Intersection
import Mathlib.Combinatorics.Matroid.Constructions
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Semimatroids, Minors, Flats, Pointed Matroids, and Rank Properties
Introduces finite semimatroids `(E, C, rk)` following Ardila (2007), Kawahara (2004), and
Wachs–Walker (1986): a finite ground set `E : Finset α`, a nonempty downward-closed collection
`C : Finset (Finset α)` of central sets contained in `E`, and a rank function `rk : Finset α → ℕ`
satisfying the five semimatroid axioms (SR1)–(SR5) and normalized to `0` off `C`.

## Main declarations
- `Matroid.Semimatroid`: finite semimatroid structure `(E, C, rk)` with axioms (SR1)–(SR5).
- `Matroid.Semimatroid.ext`, `Matroid.Semimatroid.emptyOn`: extensionality and empty semimatroid.
- `Matroid.Semimatroid.totalRank`: common rank of all maximal central sets (`r(C)`).
- `Matroid.Semimatroid.IsIndep`, `Matroid.Semimatroid.IsDep`, `Matroid.Semimatroid.IsBase`,
  `Matroid.Semimatroid.bases`, `Matroid.Semimatroid.IsCircuit`, `Matroid.Semimatroid.IsLoop`,
  `Matroid.Semimatroid.IsIsthmus`, `Matroid.Semimatroid.Loopless`,
  `Matroid.Semimatroid.IsthmusFree`: independence, bases, circuits, loops, and isthmuses.
- `Matroid.Semimatroid.closure`, `Matroid.Semimatroid.IsFlat`, `Matroid.Semimatroid.flats`,
  `Matroid.Semimatroid.Flat`, `Matroid.Semimatroid.IsCyclicFlat`,
  `Matroid.Semimatroid.cyclicFlats`: closure operator, flat poset, and cyclic flats.
- `Matroid.Semimatroid.restrict`, `Matroid.Semimatroid.delete`, `Matroid.Semimatroid.deleteElem`,
  `Matroid.Semimatroid.contract`, `Matroid.Semimatroid.contractElem`: restriction, deletion, and
  contraction minors.
- `Matroid.Semimatroid.toMatroid`, `Matroid.Semimatroid.ofMatroid`,
  `Matroid.Semimatroid.pointedMatroid`: associated matroid, matroid embedding, and pointed lift.
- `Matroid.Semimatroid.affineLineExample`: a concrete non-matroid semimatroid on `Fin 3` arising
  from two parallel affine lines and one transverse line.

## References
* Houshan Fu, *Multivariate Tutte polynomials of semimatroids*, arXiv:2508.00561 (2025) (source
  licensed under CC BY 4.0). -/

public section

open Finset

namespace Matroid

/-- A finite semimatroid `(E, C, rk)` on ambient type `α`: a finite ground set `E : Finset α`,
a nonempty downward-closed collection `C : Finset (Finset α)` of central subsets of `E`, and a
rank function `rk : Finset α → ℕ` satisfying Ardila's axioms (SR1)–(SR5) and normalized to `0`
outside `C`. -/
structure Semimatroid (α : Type*) [DecidableEq α] where
  /-- The finite ground set `E`. -/
  E : Finset α
  /-- The collection `C` of central sets. -/
  C : Finset (Finset α)
  /-- The rank function `rk : Finset α → ℕ` (normalized to `0` off `C`). -/
  rk : Finset α → ℕ
  /-- The collection of central sets is nonempty. -/
  nonempty_C : C.Nonempty
  /-- Every central set is a subset of the ground set `E`. -/
  subset_ground' : ∀ ⦃X⦄, X ∈ C → X ⊆ E
  /-- `C` is downward closed (forms an abstract simplicial complex). -/
  lower_C : ∀ ⦃X Y⦄, Y ∈ C → X ⊆ Y → X ∈ C
  /-- Normalization: `rk X = 0` for non-central sets `X ∉ C`. -/
  rk_eq_zero_of_notMem : ∀ ⦃X⦄, X ∉ C → rk X = 0
  /-- (SR1) For every `X ∈ C`, `rk X ≤ X.card`. -/
  rk_le_card' : ∀ ⦃X⦄, X ∈ C → rk X ≤ X.card
  /-- (SR2) Monotonicity: if `X ⊆ Y` with `X, Y ∈ C`, then `rk X ≤ rk Y`. -/
  rk_mono' : ∀ ⦃X Y⦄, X ∈ C → Y ∈ C → X ⊆ Y → rk X ≤ rk Y
  /-- (SR3) Submodularity: if `X, Y, X ∪ Y ∈ C`, then `rk(X ∩ Y) + rk(X ∪ Y) ≤ rk X + rk Y`. -/
  rk_submod' : ∀ ⦃X Y⦄, X ∈ C → Y ∈ C → X ∪ Y ∈ C → rk (X ∩ Y) + rk (X ∪ Y) ≤ rk X + rk Y
  /-- (SR4) Closure under union when rank is preserved on the intersection:
  if `X, Y ∈ C` and `rk X = rk (X ∩ Y)`, then `X ∪ Y ∈ C`. -/
  union_mem_of_rk_eq' : ∀ ⦃X Y⦄, X ∈ C → Y ∈ C → rk X = rk (X ∩ Y) → X ∪ Y ∈ C
  /-- (SR5) Augmentation: if `X, Y ∈ C` and `rk X < rk Y`, then `insert e X ∈ C` for some
  `e ∈ Y \ X`. -/
  exists_insert_mem_of_rk_lt' :
    ∀ ⦃X Y⦄, X ∈ C → Y ∈ C → rk X < rk Y → ∃ e ∈ Y \ X, insert e X ∈ C

namespace Semimatroid

section Basic

variable {α : Type*} [DecidableEq α] {S T : Semimatroid α} {X Y Z I B K : Finset α} {e : α}

/-- Extensionality for semimatroids: equal ground sets, equal central-set collections, and equal
rank functions on central sets. -/
@[ext]
theorem ext {S T : Semimatroid α} (hE : S.E = T.E) (hC : S.C = T.C)
    (hrk : ∀ X ∈ S.C, S.rk X = T.rk X) : S = T := by
  cases S with
  | mk E₁ C₁ rk₁ _ _ _ h0S _ _ _ _ _ =>
    cases T with
    | mk E₂ C₂ rk₂ _ _ _ h0T _ _ _ _ _ =>
      dsimp only at hE hC hrk
      subst hE hC
      congr
      funext X
      by_cases hX : X ∈ C₁
      · exact hrk X hX
      · rw [h0S hX, h0T hX]

private def mk' (E : Finset α) (C : Finset (Finset α)) (f : Finset α → ℕ) (hne : C.Nonempty)
    (hE : ∀ ⦃X⦄, X ∈ C → X ⊆ E) (hsub : ∀ ⦃X Y⦄, Y ∈ C → X ⊆ Y → X ∈ C)
    (hle : ∀ ⦃X⦄, X ∈ C → f X ≤ X.card) (hmono : ∀ ⦃X Y⦄, X ∈ C → Y ∈ C → X ⊆ Y → f X ≤ f Y)
    (hsm : ∀ ⦃X Y⦄, X ∈ C → Y ∈ C → X ∪ Y ∈ C → f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y)
    (huni : ∀ ⦃X Y⦄, X ∈ C → Y ∈ C → f X = f (X ∩ Y) → X ∪ Y ∈ C)
    (haug : ∀ ⦃X Y⦄, X ∈ C → Y ∈ C → f X < f Y → ∃ e ∈ Y \ X, insert e X ∈ C) :
    Semimatroid α where
  E := E; C := C; rk X := if X ∈ C then f X else 0; nonempty_C := hne
  subset_ground' := hE; lower_C := hsub; rk_eq_zero_of_notMem _ hX := by simp [hX]
  rk_le_card' X hX := by simp [hX, hle hX]
  rk_mono' X Y hX hY hXY := by simp [hX, hY, hmono hX hY hXY]
  rk_submod' X Y hX hY hXY := by
    simp [hsub hX inter_subset_left, hX, hY, hXY, hsm hX hY hXY]
  union_mem_of_rk_eq' X Y hX hY hr := by
    simp only [hX, hsub hX inter_subset_left, ↓reduceIte] at hr; exact huni hX hY hr
  exists_insert_mem_of_rk_lt' X Y hX hY hr := by
    simp only [hX, hY, ↓reduceIte] at hr; exact haug hX hY hr

/-- The empty semimatroid on `α`, with `E = ∅`, `C = {∅}`, and `rk = 0`. -/
def emptyOn (α : Type*) [DecidableEq α] : Semimatroid α where
  E := ∅; C := {∅}; rk _ := 0; nonempty_C := ⟨∅, mem_singleton_self ∅⟩
  subset_ground' _ h := mem_singleton.mp h ▸ Subset.rfl
  lower_C _ _ hY hXY := mem_singleton.mpr (subset_empty.mp (hXY.trans (mem_singleton.mp hY).subset))
  rk_eq_zero_of_notMem _ _ := rfl; rk_le_card' _ _ := Nat.zero_le _
  rk_mono' _ _ _ _ _ := le_rfl; rk_submod' _ _ _ _ _ := le_rfl
  union_mem_of_rk_eq' _ _ hX hY _ := by
    rw [mem_singleton.mp hX, mem_singleton.mp hY, union_empty]; exact mem_singleton_self ∅
  exists_insert_mem_of_rk_lt' _ _ _ _ hlt := absurd hlt (lt_irrefl 0)

@[simp] lemma emptyOn_E (α : Type*) [DecidableEq α] : (emptyOn α).E = ∅ := by rfl
@[simp] lemma emptyOn_C (α : Type*) [DecidableEq α] : (emptyOn α).C = {∅} := by rfl
@[simp] lemma emptyOn_rk (X : Finset α) : (emptyOn α).rk X = 0 := by rfl

/-- Any semimatroid with empty ground set equals `emptyOn α`. -/
theorem eq_emptyOn_of_E_eq_empty (hE : S.E = ∅) : S = emptyOn α := by
  refine Semimatroid.ext (hE.trans (emptyOn_E α).symm) ?_ fun X hX ↦ ?_
  · ext X; rw [emptyOn_C, mem_singleton]
    refine ⟨fun hX ↦ subset_empty.mp ((S.subset_ground' hX).trans hE.subset), fun hX ↦ ?_⟩
    subst hX; obtain ⟨Y, hY⟩ := S.nonempty_C; exact S.lower_C hY (empty_subset Y)
  · obtain rfl : X = ∅ := subset_empty.mp ((S.subset_ground' hX).trans hE.subset)
    simpa [emptyOn_rk] using S.rk_le_card' hX

/-- Every central set is a subset of `S.E`. -/
lemma subset_ground (hX : X ∈ S.C) : X ⊆ S.E := S.subset_ground' hX

/-- The empty set is always central. -/
@[simp] lemma empty_mem (S : Semimatroid α) : ∅ ∈ S.C :=
  let ⟨Y, hY⟩ := S.nonempty_C; S.lower_C hY (empty_subset Y)

/-- The rank of the empty set is `0`. -/
@[simp] lemma rk_empty (S : Semimatroid α) : S.rk ∅ = 0 := by
  have h := S.rk_le_card' S.empty_mem; simpa using h

/-- (SR1) `S.rk X ≤ X.card` for every `X : Finset α`. -/
lemma rk_le_card (S : Semimatroid α) (X : Finset α) : S.rk X ≤ X.card := by
  by_cases hX : X ∈ S.C
  · exact S.rk_le_card' hX
  · rw [S.rk_eq_zero_of_notMem hX]; exact Nat.zero_le _

/-- (SR2) Monotonicity of rank on central sets. -/
lemma rk_mono (hX : X ∈ S.C) (hY : Y ∈ S.C) (hXY : X ⊆ Y) : S.rk X ≤ S.rk Y :=
  S.rk_mono' hX hY hXY

/-- (SR3) Submodularity of rank on central sets whose union is central. -/
lemma rk_submod (hX : X ∈ S.C) (hY : Y ∈ S.C) (hXY : X ∪ Y ∈ S.C) :
    S.rk (X ∩ Y) + S.rk (X ∪ Y) ≤ S.rk X + S.rk Y := S.rk_submod' hX hY hXY

/-- (SR4) If `X, Y ∈ S.C` and `S.rk X = S.rk (X ∩ Y)`, then `X ∪ Y ∈ S.C`. -/
lemma union_mem_of_rk_eq (hX : X ∈ S.C) (hY : Y ∈ S.C) (hr : S.rk X = S.rk (X ∩ Y)) :
    X ∪ Y ∈ S.C := S.union_mem_of_rk_eq' hX hY hr

/-- (SR5) If `X, Y ∈ S.C` and `S.rk X < S.rk Y`, then `insert e X ∈ S.C` for some `e ∈ Y \ X`. -/
lemma exists_insert_mem_of_rk_lt (hX : X ∈ S.C) (hY : Y ∈ S.C) (hr : S.rk X < S.rk Y) :
    ∃ e ∈ Y \ X, insert e X ∈ S.C := S.exists_insert_mem_of_rk_lt' hX hY hr

/-- Adding a single element increases rank by at most `1`. -/
lemma rk_insert_le (hX : X ∈ S.C) (heX : insert e X ∈ S.C) : S.rk (insert e X) ≤ S.rk X + 1 := by
  have he : {e} ∈ S.C := S.lower_C heX (singleton_subset_iff.mpr (mem_insert_self e X))
  have hsub := S.rk_submod he hX (by simpa [union_comm] using heX)
  have h1 : S.rk {e} ≤ 1 := by simpa using S.rk_le_card {e}
  rw [show {e} ∪ X = insert e X by ext x; simp] at hsub; omega

/-- Adding a single element does not decrease rank. -/
lemma rk_le_rk_insert (hX : X ∈ S.C) (heX : insert e X ∈ S.C) : S.rk X ≤ S.rk (insert e X) :=
  S.rk_mono hX heX (subset_insert e X)

/-- Stronger augmentation (Ardila, Proposition 2.2): if `X, Y ∈ S.C` and `S.rk X < S.rk Y`, then
there exists `e ∈ Y \ X` such that `insert e X ∈ S.C` and `S.rk (insert e X) = S.rk X + 1`. -/
lemma exists_insert_rk_eq_add_one {X Y : Finset α} (hX : X ∈ S.C) (hY : Y ∈ S.C)
    (hr : S.rk X < S.rk Y) : ∃ e ∈ Y \ X, insert e X ∈ S.C ∧ S.rk (insert e X) = S.rk X + 1 := by
  obtain ⟨e, he, heX⟩ := S.exists_insert_mem_of_rk_lt hX hY hr
  have hle := S.rk_insert_le hX heX; have hge := S.rk_le_rk_insert hX heX
  by_cases heq : S.rk (insert e X) = S.rk X + 1
  · exact ⟨e, he, heX, heq⟩
  · have hr' : S.rk (insert e X) = S.rk X := by omega
    obtain ⟨f, hf, hf_mem, hf_rk⟩ := exists_insert_rk_eq_add_one heX hY (hr'.symm ▸ hr)
    obtain ⟨hfY, hf_not⟩ := mem_sdiff.mp hf
    have hfe : f ≠ e := fun h ↦ hf_not (h ▸ mem_insert_self e X)
    have hfX : insert f X ∈ S.C := S.lower_C hf_mem (insert_subset_insert f (subset_insert e X))
    have hu : insert e X ∪ insert f X = insert f (insert e X) := by ext x; simp [or_left_comm]
    have hi : insert e X ∩ insert f X = X := by
      ext x; simp only [mem_inter, mem_insert]
      exact ⟨fun ⟨hx1, hx2⟩ ↦ hx1.elim (fun hxe ↦ hx2.elim (fun hxf ↦
        (hfe (hxf.symm.trans hxe)).elim) id) id, fun hx ↦ ⟨Or.inr hx, Or.inr hx⟩⟩
    have hsub := S.rk_submod heX hfX (hu ▸ hf_mem); rw [hi, hu, hf_rk, hr'] at hsub
    have hf_le := S.rk_insert_le hX hfX
    exact ⟨f, mem_sdiff.mpr ⟨hfY, fun h ↦ hf_not (mem_insert_of_mem h)⟩, hfX, by omega⟩
termination_by (Y \ X).card
decreasing_by
  exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨sdiff_subset_sdiff Subset.rfl (subset_insert e X),
      fun h ↦ by have : e ∈ Y \ insert e X := h ▸ he; simp at this⟩)

/-- If `X, Y ∈ S.C` and `X ⊆ Y` with `S.rk X = S.rk Y`, and `Z ∈ S.C` has `X ⊆ Z`, then
`Y ∪ Z ∈ S.C` and `S.rk (Y ∪ Z) = S.rk Z`. -/
lemma union_mem_and_rk_eq_of_rk_eq (hX : X ∈ S.C) (hY : Y ∈ S.C) (hZ : Z ∈ S.C)
    (hXY : X ⊆ Y) (hXZ : X ⊆ Z) (hr : S.rk X = S.rk Y) :
    Y ∪ Z ∈ S.C ∧ S.rk (Y ∪ Z) = S.rk Z := by
  have hintC := S.lower_C hY (inter_subset_left (s₂ := Z))
  have h1 := S.rk_mono hX hintC (subset_inter hXY hXZ)
  have h2 := S.rk_mono hintC hY inter_subset_left
  have huC := S.union_mem_of_rk_eq hY hZ (by omega)
  have hsub := S.rk_submod hY hZ huC; have hmono := S.rk_mono hZ huC subset_union_right
  exact ⟨huC, by omega⟩

/-! ### Total Rank, Independence, Bases, Circuits, Loops, and Isthmuses -/

/-- The rank `r(C)` of the semimatroid `S`: maximum rank over all central sets. -/
def totalRank (S : Semimatroid α) : ℕ := S.C.sup S.rk
lemma totalRank_def (S : Semimatroid α) : S.totalRank = S.C.sup S.rk := by rfl
@[simp] lemma emptyOn_totalRank (α : Type*) [DecidableEq α] : (emptyOn α).totalRank = 0 := by
  simp [totalRank_def]
lemma rk_le_totalRank (S : Semimatroid α) (X : Finset α) : S.rk X ≤ S.totalRank := by
  by_cases hX : X ∈ S.C
  · exact le_sup (f := S.rk) hX
  · rw [S.rk_eq_zero_of_notMem hX]; exact Nat.zero_le _

lemma exists_central_rk_eq_totalRank (S : Semimatroid α) : ∃ X ∈ S.C, S.rk X = S.totalRank :=
  let ⟨X, hX, hmax⟩ := exists_max_image S.C S.rk S.nonempty_C
  ⟨X, hX, le_antisymm (S.rk_le_totalRank X) (Finset.sup_le hmax)⟩

theorem rk_eq_totalRank_of_maximal (hX : X ∈ S.C) (hmax : ∀ Y ∈ S.C, X ⊆ Y → Y = X) :
    S.rk X = S.totalRank := by
  refine le_antisymm (S.rk_le_totalRank X) ?_; by_contra hlt; push Not at hlt
  obtain ⟨Y, hY, _⟩ := S.exists_central_rk_eq_totalRank
  obtain ⟨e, he, heX⟩ := S.exists_insert_mem_of_rk_lt hX hY (by omega)
  exact (mem_sdiff.mp he).2 (hmax (insert e X) heX (subset_insert e X) ▸ mem_insert_self e X)

/-- A set `X` is *independent* in `S` if `X ∈ S.C` and `S.rk X = X.card`. -/
def IsIndep (S : Semimatroid α) (X : Finset α) : Prop := X ∈ S.C ∧ S.rk X = X.card
lemma isIndep_def (S : Semimatroid α) (X : Finset α) :
    S.IsIndep X ↔ X ∈ S.C ∧ S.rk X = X.card := Iff.rfl
lemma IsIndep.mem_C (hX : S.IsIndep X) : X ∈ S.C := hX.1
lemma IsIndep.rk_eq_card (hX : S.IsIndep X) : S.rk X = X.card := hX.2
@[simp] lemma isIndep_empty (S : Semimatroid α) : S.IsIndep ∅ := ⟨S.empty_mem, by simp⟩

private lemma rk_le_add_card_sdiff (hY : Y ∈ S.C) (hXY : X ⊆ Y) :
    S.rk Y ≤ S.rk X + (Y \ X).card := by
  suffices ∀ D ⊆ Y \ X, S.rk (X ∪ D) ≤ S.rk X + D.card by
    simpa [union_sdiff_of_subset hXY] using this (Y \ X) Subset.rfl
  intro D hD; induction D using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hs := (subset_insert a s).trans hD
    have huC : insert a (X ∪ s) ∈ S.C :=
      S.lower_C hY (by rw [← union_insert]; exact union_subset hXY (hD.trans sdiff_subset))
    have hstep := S.rk_insert_le (S.lower_C huC (subset_insert a _)) huC
    have hih := ih hs; rw [union_insert, card_insert_of_notMem has]; omega

/-- Every subset of an independent set is independent. -/
lemma IsIndep.subset (hY : S.IsIndep Y) (hXY : X ⊆ Y) : S.IsIndep X := by
  have hX := S.lower_C hY.1 hXY; have h1 := S.rk_le_add_card_sdiff hY.1 hXY
  have h2 := card_sdiff_add_card_eq_card hXY; have h3 := S.rk_le_card X
  rw [hY.2] at h1; exact ⟨hX, by omega⟩

/-- A set `X` is *dependent* in `S` if `X ∈ S.C` and `¬ S.IsIndep X`. -/
def IsDep (S : Semimatroid α) (X : Finset α) : Prop := X ∈ S.C ∧ S.rk X < X.card
lemma isDep_def (S : Semimatroid α) (X : Finset α) :
    S.IsDep X ↔ X ∈ S.C ∧ S.rk X < X.card := Iff.rfl
lemma IsDep.mem_C (hX : S.IsDep X) : X ∈ S.C := hX.1
lemma IsDep.rk_lt_card (hX : S.IsDep X) : S.rk X < X.card := hX.2
lemma isDep_iff_not_isIndep (hX : X ∈ S.C) : S.IsDep X ↔ ¬ S.IsIndep X := by
  have hle := S.rk_le_card X; rw [isDep_def, isIndep_def]
  exact ⟨fun ⟨_, hlt⟩ ⟨_, heq⟩ ↦ by omega, fun h ↦ ⟨hX, lt_of_le_of_ne hle fun heq ↦ h ⟨hX, heq⟩⟩⟩

/-- Every central set `X` contains an independent subset `I ⊆ X` with `I.card = S.rk X`. -/
lemma exists_isIndep_subset_card_eq_rk (hX : X ∈ S.C) :
    ∃ I ⊆ X, S.IsIndep I ∧ I.card = S.rk X := by
  suffices ∀ k ≤ S.rk X, ∃ I ⊆ X, S.IsIndep I ∧ I.card = k from this (S.rk X) le_rfl
  intro k; induction k with
  | zero => intro _; exact ⟨∅, empty_subset X, S.isIndep_empty, card_empty⟩
  | succ k ih =>
    intro hk; obtain ⟨I, hIX, hI, hIcard⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨e, he, heI, hr_eq⟩ :=
      S.exists_insert_rk_eq_add_one hI.1 hX (by rw [hI.2, hIcard]; omega)
    obtain ⟨heX, henI⟩ := mem_sdiff.mp he
    exact ⟨insert e I, insert_subset heX hIX,
      ⟨heI, by rw [hr_eq, hI.2, card_insert_of_notMem henI]⟩,
      by rw [card_insert_of_notMem henI, hIcard]⟩

/-- Every independent set `I` extends to a maximal independent set of size `S.totalRank`. -/
lemma exists_isIndep_superset_card_eq_totalRank {I : Finset α} (hI : S.IsIndep I) :
    ∃ B, I ⊆ B ∧ S.IsIndep B ∧ B.card = S.totalRank := by
  by_cases h : I.card = S.totalRank
  · exact ⟨I, Subset.rfl, hI, h⟩
  · have hlt : S.rk I < S.totalRank := by have := S.rk_le_totalRank I; rw [hI.2] at this ⊢; omega
    obtain ⟨Y, hY, hrY⟩ := S.exists_central_rk_eq_totalRank
    obtain ⟨e, he, heI, hr_eq⟩ := S.exists_insert_rk_eq_add_one hI.1 hY (hrY.symm ▸ hlt)
    have henI := (mem_sdiff.mp he).2
    have hI' : S.IsIndep (insert e I) := ⟨heI, by rw [hr_eq, hI.2, card_insert_of_notMem henI]⟩
    obtain ⟨B, hIB, hB, hBcard⟩ := exists_isIndep_superset_card_eq_totalRank hI'
    exact ⟨B, (subset_insert e I).trans hIB, hB, hBcard⟩
termination_by S.totalRank - I.card
decreasing_by
  have := S.rk_le_totalRank I; rw [hI.2] at this; rw [card_insert_of_notMem henI]; omega

/-- A *basis* of `S` is a maximal independent set of `S`. -/
def IsBase (S : Semimatroid α) (B : Finset α) : Prop :=
  S.IsIndep B ∧ ∀ Y, S.IsIndep Y → B ⊆ Y → Y = B
lemma isBase_def (S : Semimatroid α) (B : Finset α) :
    S.IsBase B ↔ S.IsIndep B ∧ ∀ Y, S.IsIndep Y → B ⊆ Y → Y = B := Iff.rfl

/-- Characterization of bases: `B` is a basis iff `B` is independent and `B.card = S.totalRank`. -/
theorem isBase_iff_isIndep_card_eq_totalRank : S.IsBase B ↔ S.IsIndep B ∧ B.card = S.totalRank := by
  refine ⟨fun ⟨hB, hmax⟩ ↦ ?_, fun ⟨hB, hcard⟩ ↦ ⟨hB, fun Y hY hBY ↦ ?_⟩⟩
  · obtain ⟨B', hBB', hB', hcard⟩ := S.exists_isIndep_superset_card_eq_totalRank hB
    exact ⟨hB, hmax B' hB' hBB' ▸ hcard⟩
  · have := hY.2 ▸ S.rk_le_totalRank Y; exact (eq_of_subset_of_card_le hBY (by omega)).symm

lemma IsBase.isIndep (hB : S.IsBase B) : S.IsIndep B := hB.1
lemma IsBase.mem_C (hB : S.IsBase B) : B ∈ S.C := hB.1.1
lemma IsBase.card_eq_totalRank (hB : S.IsBase B) : B.card = S.totalRank :=
  (isBase_iff_isIndep_card_eq_totalRank.mp hB).2
lemma IsBase.rk_eq_totalRank (hB : S.IsBase B) : S.rk B = S.totalRank := by
  rw [hB.1.2, hB.card_eq_totalRank]
lemma IsBase.eq_of_isIndep_subset (hB : S.IsBase B) (hY : S.IsIndep Y) (hBY : B ⊆ Y) : Y = B :=
  hB.2 Y hY hBY

/-- Every independent set is contained in a basis. -/
lemma exists_isBase_superset_of_isIndep (hI : S.IsIndep I) : ∃ B, I ⊆ B ∧ S.IsBase B :=
  let ⟨B, hIB, hB, hcard⟩ := S.exists_isIndep_superset_card_eq_totalRank hI
  ⟨B, hIB, isBase_iff_isIndep_card_eq_totalRank.mpr ⟨hB, hcard⟩⟩

lemma exists_isBase (S : Semimatroid α) : ∃ B, S.IsBase B :=
  let ⟨B, _, hB⟩ := S.exists_isBase_superset_of_isIndep S.isIndep_empty; ⟨B, hB⟩

/-- Basis exchange axiom for semimatroids (Ardila, Theorem 3.3). -/
lemma IsBase.exchange {B₁ B₂ : Finset α} (hB₁ : S.IsBase B₁) (hB₂ : S.IsBase B₂)
    (he : e ∈ B₁ \ B₂) : ∃ f ∈ B₂ \ B₁, S.IsBase (insert f (B₁.erase e)) := by
  have heB₁ := (mem_sdiff.mp he).1; have hI := hB₁.isIndep.subset (erase_subset e B₁)
  have hpos : 0 < B₁.card := card_pos.mpr ⟨e, heB₁⟩
  have hrlt : S.rk (B₁.erase e) < S.rk B₂ := by
    rw [hI.2, card_erase_of_mem heB₁, hB₂.rk_eq_totalRank, ← hB₁.card_eq_totalRank]; omega
  obtain ⟨f, hf, hf_mem, hf_rk⟩ := S.exists_insert_rk_eq_add_one hI.1 hB₂.mem_C hrlt
  obtain ⟨hfB₂, hfn⟩ := mem_sdiff.mp hf
  have hfe : f ≠ e := fun h ↦ (mem_sdiff.mp he).2 (h ▸ hfB₂)
  refine ⟨f, mem_sdiff.mpr ⟨hfB₂, fun h ↦ hfn (mem_erase.mpr ⟨hfe, h⟩)⟩,
    isBase_iff_isIndep_card_eq_totalRank.mpr ⟨⟨hf_mem, ?_⟩, ?_⟩⟩
  · rw [hf_rk, hI.2, card_insert_of_notMem hfn]
  · rw [card_insert_of_notMem hfn, card_erase_of_mem heB₁, ← hB₁.card_eq_totalRank]; omega

/-- The finite collection `B(C)` of all bases of `S`. -/
def bases (S : Semimatroid α) : Finset (Finset α) :=
  S.C.filter fun B ↦ S.rk B = B.card ∧ B.card = S.totalRank
@[simp] lemma mem_bases_iff {B : Finset α} : B ∈ S.bases ↔ S.IsBase B := by
  rw [bases, mem_filter, isBase_iff_isIndep_card_eq_totalRank, isIndep_def, and_assoc]
lemma bases_nonempty (S : Semimatroid α) : S.bases.Nonempty :=
  let ⟨B, hB⟩ := S.exists_isBase; ⟨B, mem_bases_iff.mpr hB⟩

/-- A *circuit* of `S` is a minimal dependent set. -/
def IsCircuit (S : Semimatroid α) (K : Finset α) : Prop :=
  S.IsDep K ∧ ∀ Y, S.IsDep Y → Y ⊆ K → Y = K
lemma isCircuit_def (S : Semimatroid α) (K : Finset α) :
    S.IsCircuit K ↔ S.IsDep K ∧ ∀ Y, S.IsDep Y → Y ⊆ K → Y = K := Iff.rfl
lemma IsCircuit.isDep (hK : S.IsCircuit K) : S.IsDep K := hK.1
lemma IsCircuit.mem_C (hK : S.IsCircuit K) : K ∈ S.C := hK.1.1
lemma IsCircuit.eq_of_isDep_subset (hK : S.IsCircuit K) (hY : S.IsDep Y) (hYK : Y ⊆ K) : Y = K :=
  hK.2 Y hY hYK

/-- Every dependent set contains a circuit. -/
lemma exists_isCircuit_subset {X : Finset α} (hX : S.IsDep X) : ∃ K ⊆ X, S.IsCircuit K := by
  by_cases hmin : ∀ Y, S.IsDep Y → Y ⊆ X → Y = X
  · exact ⟨X, Subset.rfl, hX, hmin⟩
  · push Not at hmin; obtain ⟨Y, hY, hYA, hne⟩ := hmin
    have hlt : Y.card < X.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hYA, hne⟩)
    obtain ⟨K, hKY, hK⟩ := exists_isCircuit_subset hY; exact ⟨K, hKY.trans hYA, hK⟩
termination_by X.card

lemma IsCircuit.isIndep_of_ssubset (hK : S.IsCircuit K) (hYK : Y ⊂ K) : S.IsIndep Y := by
  have hYC := S.lower_C hK.1.1 hYK.subset; by_contra hnot
  exact hYK.ne (hK.2 Y ((isDep_iff_not_isIndep hYC).mpr hnot) hYK.subset)

lemma IsCircuit.nonempty (hK : S.IsCircuit K) : K.Nonempty := by
  by_contra h; rw [not_nonempty_iff_eq_empty] at h; subst h; have := hK.1.2; simp at this

lemma IsCircuit.rk_eq (hK : S.IsCircuit K) : S.rk K = K.card - 1 := by
  obtain ⟨e, heK⟩ := hK.nonempty; have hI := hK.isIndep_of_ssubset (erase_ssubset heK)
  have hge := S.rk_mono hI.1 hK.1.1 (erase_subset e K)
  have hlt := hK.1.2; rw [hI.2, card_erase_of_mem heK] at hge; omega

/-- An element `e` is a *loop* of `S` if `{e}` is a circuit (equivalently `{e} ∈ S.C` and
`S.rk {e} = 0`). -/
def IsLoop (S : Semimatroid α) (e : α) : Prop := S.IsCircuit {e}

/-- Definitional unfolding of `Semimatroid.IsLoop`. -/
lemma isLoop_def (S : Semimatroid α) (e : α) : S.IsLoop e ↔ S.IsCircuit {e} := Iff.rfl

/-- `e` is a loop iff `{e} ∈ S.C` and `S.rk {e} = 0`. -/
theorem isLoop_iff : S.IsLoop e ↔ {e} ∈ S.C ∧ S.rk {e} = 0 := by
  rw [isLoop_def, isCircuit_def, isDep_def, card_singleton]
  refine ⟨fun ⟨⟨hC, hlt⟩, _⟩ ↦ ⟨hC, by omega⟩, fun ⟨hC, hr0⟩ ↦ ⟨⟨hC, by omega⟩, fun Y hY hYs ↦ ?_⟩⟩
  rcases subset_singleton_iff.mp hYs with rfl | rfl
  · exact absurd hY.2 (by simp)
  · rfl

lemma IsLoop.mem_C (he : S.IsLoop e) : {e} ∈ S.C := (isLoop_iff.mp he).1
lemma IsLoop.rk_eq_zero (he : S.IsLoop e) : S.rk {e} = 0 := (isLoop_iff.mp he).2
lemma IsLoop.mem_ground (he : S.IsLoop e) : e ∈ S.E :=
  singleton_subset_iff.mp (S.subset_ground he.mem_C)

/-- A loop can be inserted into any central set without leaving `S.C` or changing rank. -/
lemma IsLoop.insert_mem_and_rk_eq (he : S.IsLoop e) (hX : X ∈ S.C) :
    insert e X ∈ S.C ∧ S.rk (insert e X) = S.rk X := by
  simpa using S.union_mem_and_rk_eq_of_rk_eq S.empty_mem he.mem_C hX (empty_subset _)
    (empty_subset _) (by simp [he.rk_eq_zero])

/-- An element `e` is an *isthmus* of `S` if `{e} ∈ S.C` and `e` belongs to every basis of `S`. -/
def IsIsthmus (S : Semimatroid α) (e : α) : Prop := {e} ∈ S.C ∧ ∀ B, S.IsBase B → e ∈ B

/-- Definitional unfolding of `Semimatroid.IsIsthmus`. -/
lemma isIsthmus_def (S : Semimatroid α) (e : α) :
    S.IsIsthmus e ↔ {e} ∈ S.C ∧ ∀ B, S.IsBase B → e ∈ B := Iff.rfl
lemma IsIsthmus.mem_C (he : S.IsIsthmus e) : {e} ∈ S.C := he.1
lemma IsIsthmus.mem_ground (he : S.IsIsthmus e) : e ∈ S.E :=
  singleton_subset_iff.mp (S.subset_ground he.mem_C)

lemma IsIsthmus.not_isLoop (he : S.IsIsthmus e) : ¬ S.IsLoop e := fun hl ↦ by
  obtain ⟨B, hB⟩ := S.exists_isBase
  have h1 := (hB.isIndep.subset (singleton_subset_iff.mpr (he.2 B hB))).2
  rw [hl.rk_eq_zero, card_singleton] at h1; omega

lemma IsIsthmus.rk_singleton (he : S.IsIsthmus e) : S.rk {e} = 1 := by
  have hle : S.rk {e} ≤ 1 := by simpa using S.rk_le_card {e}
  have hne : S.rk {e} ≠ 0 := fun h0 ↦ he.not_isLoop (isLoop_iff.mpr ⟨he.mem_C, h0⟩); omega

/-- An isthmus can be inserted into any central set `X`, and if `e ∉ X` then
`S.rk (insert e X) = S.rk X + 1`. -/
lemma IsIsthmus.insert_mem_and_rk_eq (he : S.IsIsthmus e) (hX : X ∈ S.C) (heX : e ∉ X) :
    insert e X ∈ S.C ∧ S.rk (insert e X) = S.rk X + 1 := by
  obtain ⟨I, hIX, hI, hIcard⟩ := S.exists_isIndep_subset_card_eq_rk hX
  obtain ⟨B, hIB, hB⟩ := S.exists_isBase_superset_of_isIndep hI
  have hI_ins := hB.isIndep.subset (insert_subset (he.2 B hB) hIB)
  have heI : e ∉ I := fun h ↦ heX (hIX h)
  have h_res := S.union_mem_and_rk_eq_of_rk_eq hI.1 hX hI_ins.1 hIX (subset_insert e I)
    (by rw [hI.2, hIcard])
  have hu : X ∪ insert e I = insert e X := by rw [union_insert, union_eq_left.mpr hIX]
  rw [hu, hI_ins.2, card_insert_of_notMem heI, hIcard] at h_res; exact h_res

/-- An element `e ∈ S.E` with `{e} ∈ S.C` is an isthmus iff `e` is not contained in any central
set of rank `S.totalRank` missing `e`. -/
lemma isIsthmus_iff_forall_notMem_rk_lt (he : {e} ∈ S.C) :
    S.IsIsthmus e ↔ ∀ X ∈ S.C, e ∉ X → S.rk X < S.totalRank := by
  constructor
  · intro his X hX heX
    have := his.insert_mem_and_rk_eq hX heX; have := S.rk_le_totalRank (insert e X); omega
  · intro h; refine ⟨he, fun B hB ↦ ?_⟩; by_contra heB
    have hlt := h B hB.mem_C heB; rw [hB.rk_eq_totalRank] at hlt; omega

/-- A semimatroid is *loopless* if it has no loops. -/
def Loopless (S : Semimatroid α) : Prop := ∀ e, ¬ S.IsLoop e
lemma loopless_def (S : Semimatroid α) : S.Loopless ↔ ∀ e, ¬ S.IsLoop e := Iff.rfl

/-- A semimatroid is *isthmus-free* if it has no isthmuses. -/
def IsthmusFree (S : Semimatroid α) : Prop := ∀ e, ¬ S.IsIsthmus e
lemma isthmusFree_def (S : Semimatroid α) : S.IsthmusFree ↔ ∀ e, ¬ S.IsIsthmus e := Iff.rfl

/-! ### Closure, Flats, and Cyclic Flats -/

/-- The closure `cl_C(X)` of a set `X` in `S`: all `e ∈ S.E` with `insert e X ∈ S.C` and
`S.rk (insert e X) = S.rk X`. -/
def closure (S : Semimatroid α) (X : Finset α) : Finset α :=
  S.E.filter fun e ↦ insert e X ∈ S.C ∧ S.rk (insert e X) = S.rk X

/-- Membership characterization for `Semimatroid.closure`. -/
lemma mem_closure_iff {X : Finset α} {e : α} :
    e ∈ S.closure X ↔ e ∈ S.E ∧ insert e X ∈ S.C ∧ S.rk (insert e X) = S.rk X := by
  rw [closure, mem_filter]

/-- Every central set is contained in its closure. -/
lemma subset_closure (hX : X ∈ S.C) : X ⊆ S.closure X := fun e he ↦ by
  rw [mem_closure_iff, insert_eq_of_mem he]; exact ⟨S.subset_ground hX he, hX, rfl⟩

/-- The closure of a central set is central and has the same rank (Ardila, Proposition 2.4). -/
theorem closure_mem_and_rk_eq (hX : X ∈ S.C) :
    S.closure X ∈ S.C ∧ S.rk (S.closure X) = S.rk X := by
  suffices ∀ D ⊆ S.closure X \ X, X ∪ D ∈ S.C ∧ S.rk (X ∪ D) = S.rk X by
    simpa [union_sdiff_of_subset (S.subset_closure hX)] using this (S.closure X \ X) Subset.rfl
  intro D hD; induction D using Finset.induction_on with
  | empty => simp [hX]
  | @insert a s has ih =>
    obtain ⟨hsC, hsrk⟩ := ih ((subset_insert a s).trans hD)
    obtain ⟨_, haC, hark⟩ := mem_closure_iff.mp (mem_sdiff.mp (hD (mem_insert_self a s))).1
    have hres := S.union_mem_and_rk_eq_of_rk_eq hX haC hsC (subset_insert a X) subset_union_left
      hark.symm
    have hu : insert a X ∪ (X ∪ s) = X ∪ insert a s := by ext x; simp
    rw [hu, hsrk] at hres; exact hres

lemma closure_mem (hX : X ∈ S.C) : S.closure X ∈ S.C := (S.closure_mem_and_rk_eq hX).1
lemma rk_closure (hX : X ∈ S.C) : S.rk (S.closure X) = S.rk X := (S.closure_mem_and_rk_eq hX).2

/-- Maximality of `S.closure X` among central supersets of `X` of rank `S.rk X`. -/
theorem subset_closure_of_rk_eq (hZ : Z ∈ S.C) (hXZ : X ⊆ Z) (hrk : S.rk Z = S.rk X) :
    Z ⊆ S.closure X := fun z hz ↦ by
  have hzC := S.lower_C hZ (insert_subset hz hXZ); have hX := S.lower_C hZ hXZ
  exact mem_closure_iff.mpr ⟨S.subset_ground hZ hz, hzC, le_antisymm
    ((S.rk_mono hzC hZ (insert_subset hz hXZ)).trans hrk.le) (S.rk_mono hX hzC (subset_insert z X))⟩

/-- Closure is idempotent on central sets. -/
@[simp] theorem closure_idem (hX : X ∈ S.C) : S.closure (S.closure X) = S.closure X := by
  have hcl := S.closure_mem hX
  exact Subset.antisymm (subset_closure_of_rk_eq (S.closure_mem hcl)
    ((S.subset_closure hX).trans (S.subset_closure hcl)) ((S.rk_closure hcl).trans
      (S.rk_closure hX))) (S.subset_closure hcl)

/-- Monotonicity of closure across central sets `X ⊆ Y`. -/
theorem closure_mono (hX : X ∈ S.C) (hY : Y ∈ S.C) (hXY : X ⊆ Y) :
    S.closure X ⊆ S.closure Y := by
  have hclX := S.closure_mem hX
  have hinterC := S.lower_C hclX (inter_subset_left (s₂ := Y))
  have hinter_rk : S.rk (S.closure X ∩ Y) = S.rk X :=
    le_antisymm ((S.rk_mono hinterC hclX inter_subset_left).trans (S.rk_closure hX).le)
      (S.rk_mono hX hinterC (subset_inter (S.subset_closure hX) hXY))
  have huC := S.union_mem_of_rk_eq hclX hY ((S.rk_closure hX).trans hinter_rk.symm)
  have hsub := S.rk_submod hclX hY huC; rw [hinter_rk, S.rk_closure hX] at hsub
  exact subset_union_left.trans (subset_closure_of_rk_eq huC subset_union_right
    (le_antisymm (by omega) (S.rk_mono hY huC subset_union_right)))

/-- A central set `X` is a *flat* of `S` if `S.closure X = X`. -/
def IsFlat (S : Semimatroid α) (X : Finset α) : Prop := X ∈ S.C ∧ S.closure X = X

/-- Definitional unfolding of `Semimatroid.IsFlat`. -/
lemma isFlat_def (S : Semimatroid α) (X : Finset α) :
    S.IsFlat X ↔ X ∈ S.C ∧ S.closure X = X := Iff.rfl

lemma IsFlat.mem_C (hX : S.IsFlat X) : X ∈ S.C := hX.1
lemma IsFlat.closure_eq (hX : S.IsFlat X) : S.closure X = X := hX.2

/-- The finite collection `L(C)` of all flats of `S`. -/
def flats (S : Semimatroid α) : Finset (Finset α) := S.C.filter fun X ↦ S.closure X = X

/-- Membership in `S.flats` is equivalent to `S.IsFlat`. -/
@[simp] lemma mem_flats_iff {X : Finset α} : X ∈ S.flats ↔ S.IsFlat X := by
  rw [flats, mem_filter, isFlat_def]

/-- For every central set `X`, `S.closure X` is a flat of `S`. -/
theorem isFlat_closure (hX : X ∈ S.C) : S.IsFlat (S.closure X) :=
  ⟨S.closure_mem hX, S.closure_idem hX⟩

/-- `∅` is a flat of `S` iff `S` is loopless. -/
theorem isFlat_empty_iff_loopless : S.IsFlat ∅ ↔ S.Loopless := by
  rw [isFlat_def, and_iff_right S.empty_mem, eq_empty_iff_forall_notMem, loopless_def]
  refine forall_congr' fun e ↦ not_congr ?_
  rw [S.mem_closure_iff, insert_empty_eq, S.rk_empty, isLoop_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨singleton_subset_iff.mp (S.subset_ground h.1), h⟩⟩

/-- Bundled flat of a semimatroid `S`: a central finset fixed by `S.closure`. -/
structure Flat (S : Semimatroid α) where
  /-- Underlying central closed finset of `S.E`. -/
  carrier : Finset α
  /-- Proof that `carrier` is a flat of `S`. -/
  isFlat : S.IsFlat carrier

namespace Flat

/-- `SetLike` instance viewing `S.Flat` as subsets of `α`. -/
instance instSetLike : SetLike S.Flat α where
  coe F := (F.carrier : Set α)
  coe_injective F₁ F₂ h := by cases F₁; cases F₂; congr; exact Finset.coe_injective h

@[ext] theorem ext {F₁ F₂ : S.Flat} (h : ∀ e, e ∈ F₁ ↔ e ∈ F₂) : F₁ = F₂ := SetLike.ext h
@[simp] lemma coe_mk (F : Finset α) (hF : S.IsFlat F) :
    ((⟨F, hF⟩ : S.Flat) : Set α) = (F : Set α) := rfl
lemma coe_isFlat (F : S.Flat) : S.IsFlat F.carrier := F.isFlat
lemma coe_mem_C (F : S.Flat) : F.carrier ∈ S.C := F.isFlat.1
@[simp] lemma closure_coe (F : S.Flat) : S.closure F.carrier = F.carrier := F.isFlat.2

/-- Partial order on `S.Flat` induced by set inclusion. -/
instance instPartialOrder : PartialOrder S.Flat := .ofSetLike S.Flat

lemma le_iff_subset {F₁ F₂ : S.Flat} : F₁ ≤ F₂ ↔ F₁.carrier ⊆ F₂.carrier := Finset.coe_subset

/-- Bottom flat `⊥ = S.closure ∅` of `S.Flat`. -/
instance instOrderBot : OrderBot S.Flat where
  bot := ⟨S.closure ∅, S.isFlat_closure S.empty_mem⟩
  bot_le F := le_iff_subset.mpr
    (F.closure_coe ▸ S.closure_mono S.empty_mem F.coe_mem_C (empty_subset _))

@[simp] lemma bot_carrier (S : Semimatroid α) : (⊥ : S.Flat).carrier = S.closure ∅ := rfl

/-- When `S` is loopless, `(⊥ : S.Flat).carrier = ∅`. -/
theorem bot_carrier_eq_empty_of_loopless (h : S.Loopless) : (⊥ : S.Flat).carrier = ∅ :=
  (S.isFlat_empty_iff_loopless.mpr h).2

/-- Finiteness of `S.Flat`. -/
instance instFinite : Finite S.Flat :=
  Finite.of_injective (fun F : S.Flat ↦ (⟨F.carrier, F.coe_mem_C⟩ : S.C)) fun F₁ F₂ h ↦ by
    cases F₁; cases F₂; simp_all

/-- Local finiteness of `S.Flat`. -/
noncomputable instance instLocallyFiniteOrder : LocallyFiniteOrder S.Flat :=
  LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _

/-- Bundled flat generated by a central set `X`. -/
def ofClosure (S : Semimatroid α) (X : Finset α) (hX : X ∈ S.C) : S.Flat :=
  ⟨S.closure X, S.isFlat_closure hX⟩

@[simp] lemma ofClosure_carrier (hX : X ∈ S.C) :
    (ofClosure S X hX).carrier = S.closure X := by rfl

/-- Galois insertion characterization of `Flat.ofClosure`. -/
theorem subset_carrier_iff_ofClosure_le (hX : X ∈ S.C) (F : S.Flat) :
    X ⊆ F.carrier ↔ ofClosure S X hX ≤ F := by
  rw [le_iff_subset, ofClosure_carrier]
  exact ⟨fun h ↦ F.closure_coe ▸ S.closure_mono hX F.coe_mem_C h, (S.subset_closure hX).trans⟩

lemma ofClosure_le_iff (hX : X ∈ S.C) {F : S.Flat} :
    ofClosure S X hX ≤ F ↔ X ⊆ F.carrier := (subset_carrier_iff_ofClosure_le hX F).symm

/-- Equality of `S.closure X` with `F.carrier` iff `Flat.ofClosure S X hX = F`. -/
theorem closure_eq_carrier_iff_ofClosure_eq (hX : X ∈ S.C) (F : S.Flat) :
    S.closure X = F.carrier ↔ ofClosure S X hX = F :=
  ⟨fun h ↦ by ext e; simp [ofClosure, h], fun h ↦ by rw [← h]; rfl⟩

end Flat

/-! ### Restriction, Deletion, and Contraction Minors -/

/-- The restriction `S | X` of `S` to a subset `X ⊆ S.E`. -/
def restrict (S : Semimatroid α) (X : Finset α) : Semimatroid α :=
  mk' (X ∩ S.E) (S.C.filter fun Y ↦ Y ⊆ X) S.rk
    ⟨∅, mem_filter.mpr ⟨S.empty_mem, empty_subset X⟩⟩
    (fun _ hY ↦ subset_inter (mem_filter.mp hY).2 (S.subset_ground (mem_filter.mp hY).1))
    (fun _ _ hB hAB ↦ mem_filter.mpr ⟨S.lower_C (mem_filter.mp hB).1 hAB,
      hAB.trans (mem_filter.mp hB).2⟩)
    (fun _ hY ↦ S.rk_le_card' (mem_filter.mp hY).1)
    (fun _ _ hA hB hAB ↦ S.rk_mono (mem_filter.mp hA).1 (mem_filter.mp hB).1 hAB)
    (fun _ _ hA hB hAB ↦
      S.rk_submod (mem_filter.mp hA).1 (mem_filter.mp hB).1 (mem_filter.mp hAB).1)
    (fun _ _ hA hB hr ↦ mem_filter.mpr ⟨S.union_mem_of_rk_eq (mem_filter.mp hA).1
      (mem_filter.mp hB).1 hr, union_subset (mem_filter.mp hA).2 (mem_filter.mp hB).2⟩)
    (fun _ _ hA hB hr ↦
      let ⟨e, he, heA⟩ := S.exists_insert_mem_of_rk_lt (mem_filter.mp hA).1
        (mem_filter.mp hB).1 hr
      ⟨e, he, mem_filter.mpr ⟨heA, insert_subset ((mem_filter.mp hB).2 (mem_sdiff.mp he).1)
        (mem_filter.mp hA).2⟩⟩)

@[simp] lemma restrict_E (S : Semimatroid α) (X : Finset α) : (S.restrict X).E = X ∩ S.E := by rfl
lemma restrict_E_of_subset (hX : X ⊆ S.E) : (S.restrict X).E = X := by
  rw [restrict_E, inter_eq_left.mpr hX]
@[simp] lemma mem_restrict_C_iff : Y ∈ (S.restrict X).C ↔ Y ∈ S.C ∧ Y ⊆ X := by
  dsimp [restrict, mk']; rw [mem_filter]
lemma restrict_rk_of_subset (hYX : Y ⊆ X) : (S.restrict X).rk Y = S.rk Y := by
  by_cases hYC : Y ∈ S.C
  · dsimp [restrict, mk']; simp [hYC, hYX]
  · rw [rk_eq_zero_of_notMem _ (mt mem_restrict_C_iff.mp fun h ↦ hYC h.1),
      S.rk_eq_zero_of_notMem hYC]
lemma restrict_C_eq_powerset (hX : X ∈ S.C) : (S.restrict X).C = X.powerset := by
  ext Y; simp only [mem_restrict_C_iff, mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨S.lower_C hX h, h⟩⟩
lemma restrict_totalRank_of_mem (hX : X ∈ S.C) : (S.restrict X).totalRank = S.rk X := by
  refine le_antisymm (by
    rw [totalRank_def]; refine Finset.sup_le fun Y hY ↦ ?_
    rw [mem_restrict_C_iff] at hY; rw [restrict_rk_of_subset hY.2]; exact S.rk_mono hY.1 hX hY.2) ?_
  calc S.rk X = (S.restrict X).rk X := (restrict_rk_of_subset Subset.rfl).symm
    _ ≤ (S.restrict X).totalRank := (S.restrict X).rk_le_totalRank X

/-- A flat `T` of `S` is a *cyclic flat* if `S.restrict T` has no isthmuses. -/
def IsCyclicFlat (S : Semimatroid α) (T : Finset α) : Prop :=
  S.IsFlat T ∧ ∀ e, ¬ (S.restrict T).IsIsthmus e
lemma isCyclicFlat_def (S : Semimatroid α) (T : Finset α) :
    S.IsCyclicFlat T ↔ S.IsFlat T ∧ ∀ e, ¬ (S.restrict T).IsIsthmus e := Iff.rfl
lemma IsCyclicFlat.isFlat (hX : S.IsCyclicFlat X) : S.IsFlat X := hX.1
lemma IsCyclicFlat.mem_C (hX : S.IsCyclicFlat X) : X ∈ S.C := hX.1.1

/-- The finite collection of all cyclic flats of `S`. -/
noncomputable def cyclicFlats (S : Semimatroid α) : Finset (Finset α) :=
  @Finset.filter _ (fun T ↦ ∀ e, ¬ (S.restrict T).IsIsthmus e) (Classical.decPred _) S.flats
@[simp] lemma mem_cyclicFlats_iff {T : Finset α} : T ∈ S.cyclicFlats ↔ S.IsCyclicFlat T := by
  classical simp [cyclicFlats, isCyclicFlat_def]

/-- The deletion `S \ D` of a subset `D` from `S`, defined as `S.restrict (S.E \ D)`. -/
def delete (S : Semimatroid α) (D : Finset α) : Semimatroid α := S.restrict (S.E \ D)
lemma delete_eq_restrict (S : Semimatroid α) (D : Finset α) :
    S.delete D = S.restrict (S.E \ D) := by rfl
/-- Single-element deletion `S \ e`. -/
def deleteElem (S : Semimatroid α) (e : α) : Semimatroid α := S.delete {e}
lemma deleteElem_eq_delete (S : Semimatroid α) (e : α) : S.deleteElem e = S.delete {e} := by rfl
@[simp] lemma delete_E (S : Semimatroid α) (D : Finset α) : (S.delete D).E = S.E \ D :=
  S.restrict_E_of_subset sdiff_subset
@[simp] lemma deleteElem_E (S : Semimatroid α) (e : α) : (S.deleteElem e).E = S.E.erase e := by
  rw [deleteElem, delete_E, sdiff_singleton_eq_erase]
@[simp] lemma mem_deleteElem_C_iff : Y ∈ (S.deleteElem e).C ↔ Y ∈ S.C ∧ e ∉ Y := by
  rw [deleteElem, delete, mem_restrict_C_iff]
  refine ⟨fun ⟨hY, hsub⟩ ↦ ⟨hY, fun heY ↦ (mem_sdiff.mp (hsub heY)).2 (mem_singleton_self e)⟩,
    fun ⟨hY, heY⟩ ↦ ⟨hY, fun x hx ↦ mem_sdiff.mpr ⟨S.subset_ground hY hx, ?_⟩⟩⟩
  rw [mem_singleton]; rintro rfl; exact heY hx
lemma deleteElem_rk_of_notMem (heY : e ∉ Y) (hY : Y ∈ S.C) :
    (S.deleteElem e).rk Y = S.rk Y := by
  refine restrict_rk_of_subset fun x hx ↦ mem_sdiff.mpr ⟨S.subset_ground hY hx, ?_⟩
  rw [mem_singleton]; rintro rfl; exact heY hx

/-- The contraction `S / X` of a central set `X ∈ S.C` from `S`. -/
def contract (S : Semimatroid α) (X : Finset α) (hX : X ∈ S.C) : Semimatroid α :=
  mk' (S.E \ X) ((S.E \ X).powerset.filter fun Y ↦ Y ∪ X ∈ S.C) (fun Y ↦ S.rk (Y ∪ X) - S.rk X)
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simpa using hX⟩⟩
    (fun _ hY ↦ mem_powerset.mp (mem_filter.mp hY).1)
    (fun _ _ hB hAB ↦ have hB' := mem_filter.mp hB
      mem_filter.mpr ⟨mem_powerset.mpr (hAB.trans (mem_powerset.mp hB'.1)),
        S.lower_C hB'.2 (union_subset_union_left hAB)⟩)
    (fun Y hY ↦ by
      have hY' := mem_filter.mp hY; have hb := S.rk_le_add_card_sdiff hY'.2 subset_union_right
      have hdisj : Disjoint Y X :=
        disjoint_left.mpr fun _ haY haX ↦ (mem_sdiff.mp (mem_powerset.mp hY'.1 haY)).2 haX
      rw [union_sdiff_cancel_right hdisj] at hb; omega)
    (fun _ _ hA hB hAB ↦ Nat.sub_le_sub_right
      (S.rk_mono (mem_filter.mp hA).2 (mem_filter.mp hB).2 (union_subset_union_left hAB)) _)
    (fun A B hA hB hAB ↦ by
      have hA' := mem_filter.mp hA; have hB' := mem_filter.mp hB; have hAB' := mem_filter.mp hAB
      have hintC : (A ∩ B) ∪ X ∈ S.C := S.lower_C hA'.2 (union_subset_union_left inter_subset_left)
      have heq_i : (A ∪ X) ∩ (B ∪ X) = (A ∩ B) ∪ X := by ext x; simp; tauto
      have heq_u : (A ∪ X) ∪ (B ∪ X) = (A ∪ B) ∪ X := by ext x; simp
      have hsub := S.rk_submod hA'.2 hB'.2 (heq_u ▸ hAB'.2); rw [heq_i, heq_u] at hsub
      have := S.rk_mono hX hA'.2 subset_union_right; have := S.rk_mono hX hB'.2 subset_union_right
      have := S.rk_mono hX hintC subset_union_right; have := S.rk_mono hX hAB'.2 subset_union_right
      omega)
    (fun A B hA hB hr ↦ by
      have hA' := mem_filter.mp hA; have hB' := mem_filter.mp hB
      have hintC : (A ∩ B) ∪ X ∈ S.C := S.lower_C hA'.2 (union_subset_union_left inter_subset_left)
      have heq_i : (A ∪ X) ∩ (B ∪ X) = (A ∩ B) ∪ X := by ext x; simp; tauto
      have heq_u : (A ∪ X) ∪ (B ∪ X) = (A ∪ B) ∪ X := by ext x; simp
      have := S.rk_mono hX hA'.2 subset_union_right; have := S.rk_mono hX hintC subset_union_right
      exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp hA'.1)
        (mem_powerset.mp hB'.1)), heq_u ▸ S.union_mem_of_rk_eq hA'.2 hB'.2 (by rw [heq_i]; omega)⟩)
    (fun A B hA hB hr ↦ by
      have hA' := mem_filter.mp hA; have hB' := mem_filter.mp hB
      obtain ⟨e, he, he_mem⟩ := S.exists_insert_mem_of_rk_lt hA'.2 hB'.2 (by omega)
      obtain ⟨heBX, henAX⟩ := mem_sdiff.mp he
      have heB : e ∈ B := (mem_union.mp heBX).elim id fun h ↦ (henAX (mem_union_right A h)).elim
      exact ⟨e, mem_sdiff.mpr ⟨heB, fun h ↦ henAX (mem_union_left X h)⟩,
        mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_powerset.mp hB'.1 heB)
          (mem_powerset.mp hA'.1)), insert_union e A X ▸ he_mem⟩⟩)

/-- Single-element contraction `S / e` for `{e} ∈ S.C`. -/
def contractElem (S : Semimatroid α) (e : α) (he : {e} ∈ S.C) : Semimatroid α := S.contract {e} he
lemma contractElem_eq_contract (S : Semimatroid α) (e : α) (he : {e} ∈ S.C) :
    S.contractElem e he = S.contract {e} he := by rfl
@[simp] lemma contract_E (S : Semimatroid α) (X : Finset α) (hX : X ∈ S.C) :
    (S.contract X hX).E = S.E \ X := by rfl
@[simp] lemma mem_contract_C_iff {hX : X ∈ S.C} :
    Y ∈ (S.contract X hX).C ↔ Disjoint Y X ∧ Y ∪ X ∈ S.C := by
  dsimp [contract, mk']; rw [mem_filter, mem_powerset]
  exact ⟨fun ⟨hsub, hYX⟩ ↦ ⟨disjoint_left.mpr fun a haY haX ↦ (mem_sdiff.mp (hsub haY)).2 haX,
    hYX⟩, fun ⟨hdisj, hYX⟩ ↦ ⟨fun a haY ↦ mem_sdiff.mpr
      ⟨S.subset_ground hYX (mem_union_left X haY), disjoint_left.mp hdisj haY⟩, hYX⟩⟩
lemma contract_rk_of_mem {hX : X ∈ S.C} (hY : Y ∈ (S.contract X hX).C) :
    (S.contract X hX).rk Y = S.rk (Y ∪ X) - S.rk X := by
  obtain ⟨hd, hYX⟩ := mem_contract_C_iff.mp hY
  dsimp [contract, mk']; split_ifs with h
  · rfl
  · exact absurd (mem_filter.mpr ⟨mem_powerset.mpr
      (subset_sdiff.mpr ⟨subset_union_left.trans (S.subset_ground hYX), hd⟩), hYX⟩) h
@[simp] lemma mem_contractElem_C_iff {he : {e} ∈ S.C} :
    Y ∈ (S.contractElem e he).C ↔ e ∉ Y ∧ insert e Y ∈ S.C := by
  rw [contractElem, mem_contract_C_iff, disjoint_singleton_right, union_singleton]
lemma contractElem_rk_of_mem {he : {e} ∈ S.C} (hY : Y ∈ (S.contractElem e he).C) :
    (S.contractElem e he).rk Y = S.rk (insert e Y) - S.rk {e} := by
  rw [contractElem, contract_rk_of_mem hY, union_singleton]

/-- Rank additivity under contraction: `S.rk X + (S.contract X hX).totalRank = S.totalRank`. -/
theorem totalRank_contract_add (hX : X ∈ S.C) :
    S.rk X + (S.contract X hX).totalRank = S.totalRank := by
  obtain ⟨Y, hY, hrY⟩ := (S.contract X hX).exists_central_rk_eq_totalRank
  have hY' := mem_contract_C_iff.mp hY
  have hle1 : S.rk X + (S.contract X hX).totalRank ≤ S.totalRank := by
    rw [← hrY, contract_rk_of_mem hY]
    have := S.rk_mono hX hY'.2 subset_union_right; have := S.rk_le_totalRank (Y ∪ X); omega
  refine le_antisymm hle1 ?_
  obtain ⟨I, hIX, hI, hIcard⟩ := S.exists_isIndep_subset_card_eq_rk hX
  obtain ⟨B, hIB, hB⟩ := S.exists_isBase_superset_of_isIndep hI
  have hu := S.union_mem_and_rk_eq_of_rk_eq hI.1 hX hB.mem_C hIX hIB (by rw [hI.2, hIcard])
  have heq : (B \ X) ∪ X = X ∪ B := by ext a; simp; tauto
  have hBX_mem : B \ X ∈ (S.contract X hX).C := mem_contract_C_iff.mpr ⟨sdiff_disjoint, heq ▸ hu.1⟩
  have hle2 := (S.contract X hX).rk_le_totalRank (B \ X)
  rw [contract_rk_of_mem hBX_mem, heq, hu.2, hB.rk_eq_totalRank] at hle2
  have := S.rk_le_totalRank X; omega

/-- Loops in a contraction `S / X` correspond precisely to elements of `S.closure X \ X`. -/
theorem isLoop_contract_iff (hX : X ∈ S.C) :
    (S.contract X hX).IsLoop e ↔ e ∈ S.closure X \ X := by
  rw [isLoop_iff, mem_contract_C_iff, disjoint_singleton_left, singleton_union]
  constructor
  · rintro ⟨⟨heX, heXC⟩, hr0⟩
    have hY : {e} ∈ (S.contract X hX).C :=
      mem_contract_C_iff.mpr ⟨disjoint_singleton_left.mpr heX, by simpa using heXC⟩
    rw [contract_rk_of_mem hY, singleton_union] at hr0; have := S.rk_le_rk_insert hX heXC
    exact mem_sdiff.mpr ⟨mem_closure_iff.mpr
      ⟨S.subset_ground heXC (mem_insert_self e X), heXC, by omega⟩, heX⟩
  · intro he; rw [mem_sdiff, mem_closure_iff] at he; obtain ⟨⟨_, heXC, hr_eq⟩, heX⟩ := he
    have hY : {e} ∈ (S.contract X hX).C :=
      mem_contract_C_iff.mpr ⟨disjoint_singleton_left.mpr heX, by simpa using heXC⟩
    refine ⟨⟨heX, heXC⟩, ?_⟩
    rw [contract_rk_of_mem hY, singleton_union, hr_eq, Nat.sub_self]

/-- A central set `X ∈ S.C` is a flat iff `S.contract X hX` has no loops (Fu 2025, Lemma 3.6). -/
theorem isFlat_iff_contract_loopless (hX : X ∈ S.C) :
    S.IsFlat X ↔ ∀ e, ¬ (S.contract X hX).IsLoop e := by
  rw [isFlat_def, and_iff_right hX]
  refine ⟨fun hcl e hl ↦ notMem_empty e (by simpa [hcl] using (S.isLoop_contract_iff hX).mp hl),
    fun hno ↦ Subset.antisymm (fun e he ↦ ?_) (S.subset_closure hX)⟩
  by_contra heX; exact hno e ((S.isLoop_contract_iff hX).mpr (mem_sdiff.mpr ⟨he, heX⟩))

lemma totalRank_deleteElem_of_isIsthmus (he : S.IsIsthmus e) :
    (S.deleteElem e).totalRank + 1 = S.totalRank := by
  obtain ⟨B, hB⟩ := S.exists_isBase; have heB := he.2 B hB
  have hBe_ind := hB.isIndep.subset (erase_subset e B)
  have hge : S.totalRank - 1 ≤ (S.deleteElem e).totalRank := by
    have h1 := (S.deleteElem e).rk_le_totalRank (B.erase e)
    rwa [deleteElem_rk_of_notMem (notMem_erase e B) hBe_ind.1, hBe_ind.2,
      card_erase_of_mem heB, hB.card_eq_totalRank] at h1
  have hle : (S.deleteElem e).totalRank < S.totalRank := by
    obtain ⟨Y, hY, hrY⟩ := (S.deleteElem e).exists_central_rk_eq_totalRank
    rw [mem_deleteElem_C_iff] at hY; rw [← hrY, deleteElem_rk_of_notMem hY.2 hY.1]
    exact (S.isIsthmus_iff_forall_notMem_rk_lt he.mem_C).mp he Y hY.1 hY.2
  omega

lemma totalRank_deleteElem_of_not_isIsthmus (he : ¬ S.IsIsthmus e) :
    (S.deleteElem e).totalRank = S.totalRank := by
  refine le_antisymm ?_ ?_
  · rw [totalRank_def]; refine Finset.sup_le fun Y hY ↦ ?_
    rw [mem_deleteElem_C_iff] at hY; rw [deleteElem_rk_of_notMem hY.2 hY.1]
    exact S.rk_le_totalRank Y
  · obtain ⟨B, hB, heB⟩ : ∃ B, S.IsBase B ∧ e ∉ B := by
      by_cases heC : {e} ∈ S.C
      · rw [isIsthmus_def, not_and_or] at he
        have hnot := he.resolve_left (not_not.mpr heC); push Not at hnot; exact hnot
      · obtain ⟨B, hB⟩ := S.exists_isBase
        exact ⟨B, hB, fun h ↦ heC (S.lower_C hB.mem_C (singleton_subset_iff.mpr h))⟩
    have hle := (S.deleteElem e).rk_le_totalRank B
    rwa [deleteElem_rk_of_notMem heB hB.mem_C, hB.rk_eq_totalRank] at hle

lemma rk_singleton_of_not_isLoop (he : {e} ∈ S.C) (hnl : ¬ S.IsLoop e) : S.rk {e} = 1 := by
  have hle : S.rk {e} ≤ 1 := by simpa using S.rk_le_card {e}
  have hne : S.rk {e} ≠ 0 := fun h0 ↦ hnl (isLoop_iff.mpr ⟨he, h0⟩); omega
lemma totalRank_contractElem_of_not_isLoop (he : {e} ∈ S.C) (hnl : ¬ S.IsLoop e) :
    (S.contractElem e he).totalRank + 1 = S.totalRank := by
  have h := S.totalRank_contract_add he; rw [S.rk_singleton_of_not_isLoop he hnl] at h
  rw [contractElem]; omega
lemma IsLoop.not_isIsthmus (he : S.IsLoop e) : ¬ S.IsIsthmus e := fun his ↦ his.not_isLoop he
lemma IsIsthmus.one_le_totalRank (he : S.IsIsthmus e) : 1 ≤ S.totalRank := by
  have := S.totalRank_deleteElem_of_isIsthmus he; omega

private lemma delete_rk_eq_iff (D : Finset α) (P : ℕ → ℕ → Prop) :
    (X ∈ (S.delete D).C ∧ P ((S.delete D).rk X) X.card) ↔
      Disjoint X D ∧ X ∈ S.C ∧ P (S.rk X) X.card := by
  rw [delete, mem_restrict_C_iff]
  refine ⟨fun ⟨⟨hXC, hXD⟩, hP⟩ ↦ ⟨disjoint_left.mpr fun _ hx hxd ↦ (mem_sdiff.mp (hXD hx)).2 hxd,
    hXC, by rwa [← restrict_rk_of_subset hXD]⟩, fun ⟨hd, hXC, hP⟩ ↦ ?_⟩
  have hXD := subset_sdiff.mpr ⟨S.subset_ground hXC, hd⟩
  exact ⟨⟨hXC, hXD⟩, by rwa [restrict_rk_of_subset hXD]⟩

theorem delete_isIndep_iff {D : Finset α} :
    (S.delete D).IsIndep I ↔ Disjoint I D ∧ S.IsIndep I := by
  rw [isIndep_def, isIndep_def]; exact S.delete_rk_eq_iff D (· = ·)

theorem delete_isCircuit_iff {D : Finset α} :
    (S.delete D).IsCircuit K ↔ Disjoint K D ∧ S.IsCircuit K := by
  have hd : ∀ X, (S.delete D).IsDep X ↔ Disjoint X D ∧ S.IsDep X := fun X ↦ by
    rw [isDep_def, isDep_def]; exact S.delete_rk_eq_iff D (· < ·)
  rw [isCircuit_def, isCircuit_def]
  refine ⟨fun hK ↦ ?_, fun ⟨hdisj, hK⟩ ↦
    ⟨(hd K).mpr ⟨hdisj, hK.1⟩, fun _ hY hYK ↦ hK.2 _ ((hd _).mp hY).2 hYK⟩⟩
  obtain ⟨hdisj, hKD⟩ := (hd K).mp hK.1
  exact ⟨hdisj, hKD, fun _ hY hYK ↦ hK.2 _ ((hd _).mpr ⟨hdisj.mono_left hYK, hY⟩) hYK⟩

theorem delete_isLoop_iff {D : Finset α} : (S.delete D).IsLoop e ↔ e ∉ D ∧ S.IsLoop e := by
  rw [isLoop_def, isLoop_def, delete_isCircuit_iff, disjoint_singleton_left]
theorem delete_loopless (hl : S.Loopless) (D : Finset α) : (S.delete D).Loopless :=
  fun _ he ↦ hl _ (delete_isLoop_iff.mp he).2
theorem IsIsthmus.delete (he : S.IsIsthmus e) {D : Finset α} (hed : e ∉ D) :
    (S.delete D).IsIsthmus e := by
  refine ⟨by rw [Semimatroid.delete, mem_restrict_C_iff]; exact ⟨he.1, singleton_subset_iff.mpr
    (mem_sdiff.mpr ⟨he.mem_ground, hed⟩)⟩, fun B hB ↦ ?_⟩
  obtain ⟨hdisj, hBind⟩ := delete_isIndep_iff.mp hB.isIndep
  obtain ⟨B', hBB', hB'⟩ := S.exists_isBase_superset_of_isIndep hBind
  have hBins : (S.delete D).IsIndep (insert e B) := delete_isIndep_iff.mpr
    ⟨disjoint_insert_left.mpr ⟨hed, hdisj⟩, hB'.isIndep.subset (insert_subset (he.2 B' hB') hBB')⟩
  exact hB.eq_of_isIndep_subset hBins (subset_insert e B) ▸ mem_insert_self e B
theorem IsIsthmus.deleteElem (he : S.IsIsthmus e) {d : α} (hne : e ≠ d) :
    (S.deleteElem d).IsIsthmus e := he.delete (by simpa using hne)

theorem deleteElem_isIsthmus_iff_of_isIsthmus {e d : α} (hne : e ≠ d) (hd : S.IsIsthmus d) :
    (S.deleteElem d).IsIsthmus e ↔ S.IsIsthmus e := by
  refine ⟨fun he ↦ ⟨(mem_deleteElem_C_iff.mp he.1).1, fun B hB ↦ ?_⟩, fun he ↦ he.deleteElem hne⟩
  have hdB := hd.2 B hB
  have hBe : (S.deleteElem d).IsBase (B.erase d) := by
    have htr := S.totalRank_deleteElem_of_isIsthmus hd
    rw [isBase_iff_isIndep_card_eq_totalRank, deleteElem, delete_isIndep_iff]
    refine ⟨⟨disjoint_singleton_right.mpr (notMem_erase d B), hB.isIndep.subset (erase_subset d B)⟩,
      ?_⟩
    rw [← deleteElem, card_erase_of_mem hdB, hB.card_eq_totalRank]; omega
  exact (erase_subset d B) (he.2 (B.erase d) hBe)

theorem IsIsthmus.insert_mem_C_of_mem_deleteElem (he : S.IsIsthmus e)
    (hY : Y ∈ (S.deleteElem e).C) : insert e Y ∈ S.C :=
  (he.insert_mem_and_rk_eq (mem_deleteElem_C_iff.mp hY).1 (mem_deleteElem_C_iff.mp hY).2).1
theorem IsIsthmus.rk_insert_of_mem_deleteElem (he : S.IsIsthmus e)
    (hY : Y ∈ (S.deleteElem e).C) : S.rk (insert e Y) = S.rk Y + 1 :=
  (he.insert_mem_and_rk_eq (mem_deleteElem_C_iff.mp hY).1 (mem_deleteElem_C_iff.mp hY).2).2
theorem restrict_eq_delete_sdiff (hX : X ∈ S.C) : S.restrict X = S.delete (S.E \ X) := by
  rw [delete, sdiff_sdiff_self_left, inter_eq_right.mpr (S.subset_ground hX)]

theorem restrict_isIndep_iff : (S.restrict X).IsIndep I ↔ I ⊆ X ∧ S.IsIndep I := by
  rw [isIndep_def, isIndep_def, mem_restrict_C_iff]
  exact ⟨fun ⟨⟨hIC, hIX⟩, _⟩ ↦ ⟨hIX, hIC, by rwa [← restrict_rk_of_subset hIX]⟩,
    fun ⟨hIX, hIC, _⟩ ↦ ⟨⟨hIC, hIX⟩, by rwa [restrict_rk_of_subset hIX]⟩⟩

theorem restrict_isCircuit_iff : (S.restrict X).IsCircuit K ↔ K ⊆ X ∧ S.IsCircuit K := by
  have hd : ∀ Y, (S.restrict X).IsDep Y ↔ Y ⊆ X ∧ S.IsDep Y := fun Y ↦ by
    rw [isDep_def, isDep_def, mem_restrict_C_iff]
    exact ⟨fun ⟨⟨hYC, hYX⟩, _⟩ ↦ ⟨hYX, hYC, by rwa [← restrict_rk_of_subset hYX]⟩,
      fun ⟨hYX, hYC, _⟩ ↦ ⟨⟨hYC, hYX⟩, by rwa [restrict_rk_of_subset hYX]⟩⟩
  rw [isCircuit_def, isCircuit_def]
  refine ⟨fun hK ↦ ?_, fun ⟨hKX, hK⟩ ↦
    ⟨(hd K).mpr ⟨hKX, hK.1⟩, fun _ hY hYK ↦ hK.2 _ ((hd _).mp hY).2 hYK⟩⟩
  obtain ⟨hKX, hKD⟩ := (hd K).mp hK.1
  exact ⟨hKX, hKD, fun _ hY hYK ↦ hK.2 _ ((hd _).mpr ⟨hYK.trans hKX, hY⟩) hYK⟩

theorem restrict_isLoop_iff : (S.restrict X).IsLoop e ↔ e ∈ X ∧ S.IsLoop e := by
  rw [isLoop_def, isLoop_def, restrict_isCircuit_iff, singleton_subset_iff]
theorem restrict_loopless (hl : S.Loopless) (X : Finset α) : (S.restrict X).Loopless :=
  fun _ he ↦ hl _ (restrict_isLoop_iff.mp he).2

theorem contract_isIndep_iff (hX : X ∈ S.C) :
    (S.contract X hX).IsIndep I ↔
      Disjoint I X ∧ I ∪ X ∈ S.C ∧ S.rk (I ∪ X) = S.rk X + I.card := by
  rw [isIndep_def, mem_contract_C_iff]
  refine ⟨fun ⟨⟨hdisj, hIC⟩, hrk⟩ ↦ ?_, fun ⟨hdisj, hIC, hrk⟩ ↦ ?_⟩
  · rw [contract_rk_of_mem (mem_contract_C_iff.mpr ⟨hdisj, hIC⟩)] at hrk
    have := S.rk_mono hX hIC subset_union_right; exact ⟨hdisj, hIC, by omega⟩
  · exact ⟨⟨hdisj, hIC⟩, by
      rw [contract_rk_of_mem (mem_contract_C_iff.mpr ⟨hdisj, hIC⟩), hrk, Nat.add_sub_cancel_left]⟩

theorem contract_isIndep_iff_of_isIndep (hX : X ∈ S.C) (hB : S.IsIndep B)
    (hBX : B ⊆ X) (hBrk : B.card = S.rk X) :
    (S.contract X hX).IsIndep I ↔ I ⊆ S.E \ X ∧ S.IsIndep (I ∪ B) := by
  rw [contract_isIndep_iff hX]
  refine ⟨fun ⟨hdisj, hIC, hrk⟩ ↦ ?_, fun ⟨hIE, hIB⟩ ↦ ?_⟩
  · have hIBC := S.lower_C hIC (union_subset_union_right hBX)
    have hsub := S.rk_submod hIBC hX (by rwa [union_assoc, union_eq_right.mpr hBX])
    have hi : (I ∪ B) ∩ X = B := by
      rw [union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj, empty_union,
        inter_eq_left.mpr hBX]
    rw [hi, union_assoc, union_eq_right.mpr hBX, hrk, hB.2, hBrk] at hsub
    have hcard := card_union_of_disjoint (hdisj.mono_right hBX); have := S.rk_le_card (I ∪ B)
    exact ⟨subset_sdiff.mpr ⟨subset_union_left.trans (S.subset_ground hIC), hdisj⟩, hIBC, by omega⟩
  · have hdisj : Disjoint I X := disjoint_left.mpr fun _ hxI hxX ↦ (mem_sdiff.mp (hIE hxI)).2 hxX
    have hinter : (I ∪ B) ∩ X = B := by
      rw [union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj, empty_union,
        inter_eq_left.mpr hBX]
    have hIC : I ∪ X ∈ S.C := by
      have hu := S.union_mem_of_rk_eq hX hIB.1 (by rw [inter_comm, hinter, hB.2, hBrk])
      rwa [union_comm X (I ∪ B), union_assoc, union_eq_right.mpr hBX] at hu
    have hsub := S.rk_submod hIB.1 hX (by rwa [union_assoc, union_eq_right.mpr hBX])
    have hmono := S.rk_mono hIB.1 hIC (union_subset_union_right hBX)
    have hcard := card_union_of_disjoint (hdisj.mono_right hBX)
    rw [hinter, union_assoc, union_eq_right.mpr hBX, hIB.2, hB.2, hcard, ← hBrk] at hsub
    rw [hIB.2, hcard] at hmono; rw [← hBrk]; exact ⟨hdisj, hIC, by omega⟩

theorem contractElem_eq_deleteElem_of_isLoop (he : S.IsLoop e) :
    S.contractElem e he.mem_C = S.deleteElem e := by
  refine Semimatroid.ext (by rw [contractElem, contract_E, deleteElem_E, sdiff_singleton_eq_erase])
    (Finset.ext fun Y ↦ by
      rw [mem_contractElem_C_iff, mem_deleteElem_C_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨S.lower_C h2 (subset_insert e Y), h1⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h2, (he.insert_mem_and_rk_eq h1).1⟩⟩) fun Y hY ↦ ?_
  obtain ⟨heY, hYi⟩ := mem_contractElem_C_iff.mp hY
  have hYc := S.lower_C hYi (subset_insert e Y)
  rw [contractElem_rk_of_mem hY, deleteElem_rk_of_notMem heY hYc, he.rk_eq_zero,
    (he.insert_mem_and_rk_eq hYc).2, Nat.sub_zero]

theorem IsIsthmus.contractElem_eq_deleteElem (he : S.IsIsthmus e) :
    S.contractElem e he.mem_C = S.deleteElem e := by
  refine Semimatroid.ext (by rw [contractElem, contract_E, deleteElem_E, sdiff_singleton_eq_erase])
    (Finset.ext fun Y ↦ by
      rw [mem_contractElem_C_iff, mem_deleteElem_C_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨S.lower_C h2 (subset_insert e Y), h1⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h2, (he.insert_mem_and_rk_eq h1 h2).1⟩⟩) fun Y hY ↦ ?_
  obtain ⟨heY, hYi⟩ := mem_contractElem_C_iff.mp hY
  have hYc := S.lower_C hYi (subset_insert e Y)
  rw [contractElem_rk_of_mem hY, deleteElem_rk_of_notMem heY hYc,
    (he.insert_mem_and_rk_eq hYc heY).2, he.rk_singleton, Nat.add_sub_cancel]

private lemma exists_isBase_subset_union_aux (hB : S.IsBase B) (hI : S.IsIndep I)
    (J : Finset α) (hJ : S.IsIndep J) (hJsub : J ⊆ I ∪ B) :
    ∃ B', S.IsBase B' ∧ J ⊆ B' ∧ B' ⊆ I ∪ B := by
  by_cases hcard : J.card = S.totalRank
  · exact ⟨J, isBase_iff_isIndep_card_eq_totalRank.mpr ⟨hJ, hcard⟩, Subset.rfl, hJsub⟩
  · have hlt : S.rk J < S.rk B := by
      have := S.rk_le_totalRank J; rw [hB.rk_eq_totalRank, hJ.2]; rw [hJ.2] at this; omega
    obtain ⟨x, hx, hxC, hxrk⟩ := S.exists_insert_rk_eq_add_one hJ.1 hB.mem_C hlt
    have hxJ : x ∉ J := (mem_sdiff.mp hx).2
    have hJ' : S.IsIndep (insert x J) := ⟨hxC, by rw [hxrk, hJ.2, card_insert_of_notMem hxJ]⟩
    obtain ⟨B', hB', hJB', hB'sub⟩ := exists_isBase_subset_union_aux hB hI (insert x J) hJ'
      (insert_subset (mem_union_right I (mem_sdiff.mp hx).1) hJsub)
    exact ⟨B', hB', (subset_insert x J).trans hJB', hB'sub⟩
termination_by S.totalRank - J.card
decreasing_by
  have := S.rk_le_totalRank J; rw [hJ.2] at this; rw [card_insert_of_notMem hxJ]; omega

theorem contractElem_isIsthmus_iff {e d : α} (hC : {d} ∈ S.C) (hne : e ≠ d) :
    (S.contractElem d hC).IsIsthmus e ↔ S.IsIsthmus e := by
  by_cases hd : S.IsLoop d
  · rw [contractElem_eq_deleteElem_of_isLoop hd]
    refine ⟨fun he ↦ ⟨(mem_deleteElem_C_iff.mp he.1).1, fun B hB ↦ ?_⟩, fun he ↦ he.deleteElem hne⟩
    have hdB : d ∉ B := fun h ↦ by
      have h1 := (hB.isIndep.subset (singleton_subset_iff.mpr h)).2
      rw [card_singleton, hd.rk_eq_zero] at h1; omega
    exact he.2 B (isBase_iff_isIndep_card_eq_totalRank.mpr
      ⟨delete_isIndep_iff.mpr ⟨disjoint_singleton_right.mpr hdB, hB.isIndep⟩,
        by rw [totalRank_deleteElem_of_not_isIsthmus hd.not_isIsthmus, hB.card_eq_totalRank]⟩)
  · have hrk1 := S.rk_singleton_of_not_isLoop hC hd
    have hd_ind : S.IsIndep {d} := ⟨hC, by rw [card_singleton, hrk1]⟩
    refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
    · refine ⟨S.lower_C (mem_contractElem_C_iff.mp he.1).2 (subset_insert d {e}), fun B hB ↦ ?_⟩
      obtain ⟨B', hB', hdB', hB'sub⟩ :=
        exists_isBase_subset_union_aux hB hd_ind {d} hd_ind subset_union_left
      have hB'd : d ∈ B' := hdB' (mem_singleton_self d)
      have hconB : (S.contractElem d hC).IsBase (B'.erase d) := by
        rw [isBase_iff_isIndep_card_eq_totalRank, contractElem, contract_isIndep_iff hC]
        have := S.totalRank_contractElem_of_not_isLoop hC hd
        have hu : B'.erase d ∪ {d} = B' := by rw [union_singleton, insert_erase hB'd]
        have hpos : 0 < B'.card := card_pos.mpr ⟨d, hB'd⟩
        refine ⟨⟨disjoint_singleton_right.mpr (notMem_erase d B'), by rw [hu]; exact hB'.mem_C,
          ?_⟩, ?_⟩
        · rw [hu, hB'.rk_eq_totalRank, card_erase_of_mem hB'd, hB'.card_eq_totalRank, hrk1]; omega
        · rw [← contractElem, card_erase_of_mem hB'd, hB'.card_eq_totalRank]; omega
      exact (mem_union.mp (hB'sub ((erase_subset d B') (he.2 _ hconB)))).elim
        (fun h ↦ (hne (mem_singleton.mp h)).elim) id
    · obtain ⟨B₀, hdB₀, hB₀⟩ := S.exists_isBase_superset_of_isIndep hd_ind
      refine ⟨mem_contractElem_C_iff.mpr ⟨by simpa using hne.symm,
        S.lower_C hB₀.mem_C (insert_subset (hdB₀ (mem_singleton_self d))
          (singleton_subset_iff.mpr (he.2 B₀ hB₀)))⟩, fun B hB ↦ ?_⟩
      have hBi := hB.isIndep; rw [contractElem, contract_isIndep_iff hC] at hBi
      obtain ⟨hdisj, hBC, hrk⟩ := hBi
      have hed : d ∉ B := disjoint_singleton_right.mp hdisj
      have hcard : (insert d B).card = B.card + 1 := card_insert_of_notMem hed
      have := S.totalRank_contractElem_of_not_isLoop hC hd
      rw [hB.card_eq_totalRank] at hcard hrk; rw [union_singleton] at hrk
      have hB' : S.IsBase (insert d B) := isBase_iff_isIndep_card_eq_totalRank.mpr
        ⟨⟨by rw [← union_singleton (s := B)]; exact hBC,
          by rw [hrk, hrk1, hcard, Nat.add_comm]⟩, by omega⟩
      exact (mem_insert.mp (he.2 (insert d B) hB')).elim (fun h ↦ (hne h).elim) id

/-! ### Associated Matroid, Matroid Embedding, Pointed Lift, and Non-Matroid Example -/

/-- Associated finite matroid `S.toMatroid` on `(S.E : Set α)` with independent sets `S.IsIndep`. -/
noncomputable def toMatroid (S : Semimatroid α) : Matroid α :=
  (IndepMatroid.ofFinite (Finset.finite_toSet S.E)
    (fun I ↦ ∃ I' : Finset α, (I' : Set α) = I ∧ S.IsIndep I')
    ⟨∅, Finset.coe_empty, S.isIndep_empty⟩
    (fun I _ ⟨J', hJ', hJind⟩ hIJ ↦
      have hIfin : I.Finite := J'.finite_toSet.subset (hJ' ▸ hIJ)
      ⟨hIfin.toFinset, hIfin.coe_toFinset,
        hJind.subset (Finset.coe_subset.mp (by rw [hIfin.coe_toFinset, hJ']; exact hIJ))⟩)
    (fun _ _ ⟨I', hI', hIind⟩ ⟨J', hJ', hJind⟩ hlt ↦ by
      rw [← hI', ← hJ', Set.ncard_coe_finset, Set.ncard_coe_finset] at hlt
      obtain ⟨e, he, heC, herk⟩ := S.exists_insert_rk_eq_add_one hIind.1 hJind.1
        (by rw [hIind.2, hJind.2]; exact hlt)
      obtain ⟨heJ, heI⟩ := mem_sdiff.mp he
      exact ⟨e, hJ' ▸ heJ, hI' ▸ heI, insert e I', hI' ▸ Finset.coe_insert e I',
        heC, by rw [herk, hIind.2, card_insert_of_notMem heI]⟩)
    (fun _ ⟨I', hI', hIind⟩ ↦ hI' ▸ Finset.coe_subset.mpr (S.subset_ground hIind.1))).matroid

@[simp] theorem toMatroid_ground (S : Semimatroid α) : S.toMatroid.E = (S.E : Set α) := by rfl
instance instFiniteToMatroid (S : Semimatroid α) : S.toMatroid.Finite :=
  ⟨by rw [toMatroid_ground]; exact Finset.finite_toSet S.E⟩
theorem toMatroid_indep_coe_iff {I : Set α} :
    S.toMatroid.Indep I ↔ ∃ I' : Finset α, (I' : Set α) = I ∧ S.IsIndep I' := by rfl
@[simp] theorem toMatroid_indep_iff {I : Finset α} :
    S.toMatroid.Indep (I : Set α) ↔ S.IsIndep I := by
  rw [toMatroid_indep_coe_iff]
  exact ⟨fun ⟨I', hI', hI⟩ ↦ Finset.coe_injective hI' ▸ hI, fun hI ↦ ⟨I, rfl, hI⟩⟩

theorem toMatroid_isBase_iff {B : Finset α} : S.toMatroid.IsBase (B : Set α) ↔ S.IsBase B := by
  rw [Matroid.isBase_iff_maximal_indep, isBase_def, maximal_iff, toMatroid_indep_iff]
  refine and_congr_right fun _ ↦ ⟨fun h Y hY hBY ↦ ?_, fun h Y hY hBY ↦ ?_⟩
  · exact (Finset.coe_injective (h (toMatroid_indep_iff.mpr hY) (Finset.coe_subset.mpr hBY))).symm
  · obtain ⟨Y', rfl, hY'⟩ := toMatroid_indep_coe_iff.mp hY
    exact Finset.coe_inj.mpr (h Y' hY' (Finset.coe_subset.mp hBY)).symm

theorem toMatroid_isColoop_iff : S.toMatroid.IsColoop e ↔ S.IsIsthmus e := by
  rw [Matroid.isColoop_iff_forall_mem_isBase, isIsthmus_def]
  refine ⟨fun h ↦ ?_, fun ⟨_, heB⟩ B hB ↦ ?_⟩
  · obtain ⟨B, hB⟩ := S.exists_isBase; have heB := h (toMatroid_isBase_iff.mpr hB)
    exact ⟨S.lower_C hB.mem_C (singleton_subset_iff.mpr heB),
      fun B' hB' ↦ h (toMatroid_isBase_iff.mpr hB')⟩
  · obtain ⟨B', rfl, _⟩ := toMatroid_indep_coe_iff.mp hB.indep
    exact heB B' (toMatroid_isBase_iff.mp hB)

theorem toMatroid_rk_eq (S : Semimatroid α) (X : Set α) :
    S.toMatroid.rk X = sSup (S.rk '' {Y : Finset α | (Y : Set α) ⊆ X ∧ Y ∈ S.C}) := by
  obtain ⟨I, hI⟩ := S.toMatroid.exists_isBasis (X ∩ S.toMatroid.E)
  obtain ⟨I', hI', hIind⟩ := toMatroid_indep_coe_iff.mp hI.indep
  have hrkI : S.toMatroid.rk X = S.rk I' := by
    rw [← Matroid.rk_inter_ground, hI.rk_eq_ncard, ← hI', Set.ncard_coe_finset, hIind.2]
  exact (IsGreatest.csSup_eq (⟨⟨I', ⟨hI' ▸ hI.subset.trans Set.inter_subset_left, hIind.1⟩,
    hrkI.symm⟩, by
      rintro _ ⟨Y, ⟨hYX, hYC⟩, rfl⟩
      obtain ⟨J, hJY, hJind, hJcard⟩ := S.exists_isIndep_subset_card_eq_rk hYC
      rw [← hJcard, ← Set.ncard_coe_finset J, ← (toMatroid_indep_iff.mpr hJind).rk_eq_ncard]
      exact S.toMatroid.rk_mono ((Finset.coe_subset.mpr hJY).trans hYX)⟩ :
    IsGreatest (S.rk '' {Y : Finset α | (Y : Set α) ⊆ X ∧ Y ∈ S.C}) (S.toMatroid.rk X))).symm

theorem toMatroid_rk_of_mem_C (hX : X ∈ S.C) : S.toMatroid.rk (X : Set α) = S.rk X := by
  rw [toMatroid_rk_eq]; exact IsGreatest.csSup_eq ⟨⟨X, ⟨Set.Subset.rfl, hX⟩, rfl⟩,
    fun _ ⟨_, ⟨hYX, hYC⟩, hYeq⟩ ↦ hYeq ▸ S.rk_mono hYC hX (Finset.coe_subset.mp hYX)⟩

@[simp] theorem toMatroid_rank (S : Semimatroid α) : S.toMatroid.rank = S.totalRank := by
  rw [← Matroid.rk_ground, toMatroid_ground, toMatroid_rk_eq]
  obtain ⟨X, hX, hXrk⟩ := S.exists_central_rk_eq_totalRank
  exact IsGreatest.csSup_eq ⟨⟨X, ⟨Finset.coe_subset.mpr (S.subset_ground hX), hX⟩, hXrk⟩,
    fun _ ⟨Y, ⟨_, hYC⟩, hYeq⟩ ↦ hYeq ▸ S.rk_le_totalRank Y⟩

theorem isCircuit_iff_toMatroid_isCircuit_and_mem_C :
    S.IsCircuit K ↔ S.toMatroid.IsCircuit (K : Set α) ∧ K ∈ S.C := by
  refine ⟨fun hK ↦ ⟨?_, hK.mem_C⟩, fun ⟨hKM, hKC⟩ ↦ ?_⟩
  · rw [Matroid.isCircuit_iff_minimal_not_indep
      (by rw [toMatroid_ground]; exact Finset.coe_subset.mpr (S.subset_ground hK.mem_C))]
    refine ⟨mt toMatroid_indep_iff.mp ((isDep_iff_not_isIndep hK.mem_C).mp hK.1), fun D hD hDK ↦ ?_⟩
    have hDfin : D.Finite := K.finite_toSet.subset hDK
    have hD' : hDfin.toFinset ∈ S.C := S.lower_C hK.mem_C
      (Finset.coe_subset.mp (by rw [hDfin.coe_toFinset]; exact hDK))
    have hDdep : S.IsDep hDfin.toFinset := (isDep_iff_not_isIndep hD').mpr fun hi ↦
      hD (by simpa [hDfin.coe_toFinset] using toMatroid_indep_iff.mpr hi)
    have heq := hK.2 hDfin.toFinset hDdep
      (Finset.coe_subset.mp (by rw [hDfin.coe_toFinset]; exact hDK))
    rw [← hDfin.coe_toFinset, heq]
  · rw [Matroid.isCircuit_iff_minimal_not_indep
      (by rw [toMatroid_ground]; exact Finset.coe_subset.mpr (S.subset_ground hKC))] at hKM
    exact ⟨(isDep_iff_not_isIndep hKC).mpr (mt toMatroid_indep_iff.mpr hKM.1), fun Y hY hYK ↦
      Subset.antisymm hYK (Finset.coe_subset.mp (hKM.2 (mt toMatroid_indep_iff.mp
        ((isDep_iff_not_isIndep hY.1).mp hY)) (Finset.coe_subset.mpr hYK)))⟩

theorem toMatroid_loopless_iff :
    S.toMatroid.Loopless ↔ S.Loopless ∧ ∀ e ∈ S.E, {e} ∈ S.C := by
  rw [Matroid.loopless_iff_forall_isNonloop, loopless_def]
  refine ⟨fun h ↦ ⟨fun e he ↦ ?_, fun e heE ↦ ?_⟩, fun ⟨hl, hc⟩ e heE ↦ ?_⟩
  · obtain ⟨I, hI, hIind⟩ := toMatroid_indep_coe_iff.mp
      (h e (by rw [toMatroid_ground]; exact Finset.mem_coe.mpr he.mem_ground)).indep
    have h1 := hIind.2
    rw [(Finset.coe_injective (by simpa using hI) : I = {e}), he.rk_eq_zero, card_singleton] at h1
    omega
  · obtain ⟨I, hI, hIind⟩ := toMatroid_indep_coe_iff.mp
      (h e (by rw [toMatroid_ground]; exact Finset.mem_coe.mpr heE)).indep
    exact (Finset.coe_injective (by simpa using hI) : I = {e}) ▸ hIind.1
  · rw [← Matroid.indep_singleton, ← Finset.coe_singleton, toMatroid_indep_iff, isIndep_def,
      card_singleton]
    have heC := hc e (by rw [toMatroid_ground] at heE; exact Finset.mem_coe.mp heE)
    exact ⟨heC, by have := S.rk_singleton_of_not_isLoop heC (hl e); omega⟩

/-- Canonical embedding of a finite `Matroid α` as a `Semimatroid α`. -/
noncomputable def ofMatroid (M : Matroid α) [M.Finite] : Semimatroid α :=
  mk' M.ground_finite.toFinset M.ground_finite.toFinset.powerset (fun X ↦ M.rk (X : Set α))
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩ (fun _ hX ↦ mem_powerset.mp hX)
    (fun _ _ hY hXY ↦ mem_powerset.mpr (hXY.trans (mem_powerset.mp hY)))
    (fun X _ ↦ by have h := M.rk_le_ncard (Finset.finite_toSet X); rwa [Set.ncard_coe_finset] at h)
    (fun _ _ _ _ hXY ↦ M.rk_mono (Finset.coe_subset.mpr hXY))
    (fun X Y _ _ _ ↦ by simpa only [coe_inter, coe_union] using M.rk_submod (X : Set α) (Y : Set α))
    (fun X Y hX hY _ ↦ mem_powerset.mpr (union_subset (mem_powerset.mp hX) (mem_powerset.mp hY)))
    (fun X Y hX hY hr ↦ by
      have hnot : ¬ Y ⊆ X := fun hYX ↦ absurd (M.rk_mono (Finset.coe_subset.mpr hYX)) hr.not_ge
      obtain ⟨e, heY, heX⟩ := Finset.not_subset.mp hnot
      exact ⟨e, mem_sdiff.mpr ⟨heY, heX⟩, mem_powerset.mpr (insert_subset (mem_powerset.mp hY heY)
        (mem_powerset.mp hX))⟩)

@[simp] lemma ofMatroid_E (M : Matroid α) [M.Finite] :
    (ofMatroid M).E = M.ground_finite.toFinset := by rfl
@[simp] lemma mem_ofMatroid_C_iff (M : Matroid α) [M.Finite] {X : Finset α} :
    X ∈ (ofMatroid M).C ↔ (X : Set α) ⊆ M.E := by
  dsimp [ofMatroid, mk']; rw [mem_powerset, Finset.subset_iff, Set.subset_def]
  simp only [Set.Finite.mem_toFinset, Finset.mem_coe]
lemma ofMatroid_rk (M : Matroid α) [M.Finite] {X : Finset α} (hX : (X : Set α) ⊆ M.E) :
    (ofMatroid M).rk X = M.rk (X : Set α) := by
  dsimp [ofMatroid, mk']; split_ifs with h
  · rfl
  · exact absurd (mem_powerset.mpr fun x hx ↦
      M.ground_finite.mem_toFinset.mpr (hX (Finset.mem_coe.mpr hx))) h

theorem ofMatroid_isIndep_iff {M : Matroid α} [M.Finite] {I : Finset α} :
    (ofMatroid M).IsIndep I ↔ M.Indep (I : Set α) := by
  rw [isIndep_def, mem_ofMatroid_C_iff]
  refine ⟨fun ⟨hIE, hrk⟩ ↦ ?_, fun hI ↦ ⟨hI.subset_ground,
    (ofMatroid_rk M hI.subset_ground).trans (by rw [hI.rk_eq_ncard, Set.ncard_coe_finset])⟩⟩
  rw [ofMatroid_rk M hIE] at hrk; obtain ⟨B, hB⟩ := M.exists_isBasis (I : Set α) hIE
  have hcard : B.ncard = (I : Set α).ncard := by rw [← hB.rk_eq_ncard, hrk, Set.ncard_coe_finset]
  exact (Set.eq_of_subset_of_ncard_le hB.subset hcard.ge (Finset.finite_toSet I)) ▸ hB.indep

@[simp] theorem toMatroid_ofMatroid (M : Matroid α) [M.Finite] : (ofMatroid M).toMatroid = M := by
  refine Matroid.ext_indep (by simp) fun I hIE ↦ ?_; rw [toMatroid_indep_coe_iff]
  have hIfin : I.Finite := M.ground_finite.subset (by simpa using hIE)
  exact ⟨fun ⟨I', hI', hIind⟩ ↦ hI' ▸ ofMatroid_isIndep_iff.mp hIind, fun hI ↦
    ⟨hIfin.toFinset, hIfin.coe_toFinset, ofMatroid_isIndep_iff.mpr (by rwa [hIfin.coe_toFinset])⟩⟩

@[simp] theorem ofMatroid_totalRank (M : Matroid α) [M.Finite] :
    (ofMatroid M).totalRank = M.rank := by rw [← toMatroid_rank, toMatroid_ofMatroid]
theorem ofMatroid_isBase_iff {M : Matroid α} [M.Finite] {B : Finset α} :
    (ofMatroid M).IsBase B ↔ M.IsBase (B : Set α) := by
  rw [← toMatroid_isBase_iff, toMatroid_ofMatroid]
theorem ofMatroid_isCircuit_iff {M : Matroid α} [M.Finite] {K : Finset α} :
    (ofMatroid M).IsCircuit K ↔ M.IsCircuit (K : Set α) := by
  rw [isCircuit_iff_toMatroid_isCircuit_and_mem_C, toMatroid_ofMatroid, mem_ofMatroid_C_iff]
  exact and_iff_left_of_imp Matroid.IsCircuit.subset_ground
theorem ofMatroid_isLoop_iff {M : Matroid α} [M.Finite] : (ofMatroid M).IsLoop e ↔ M.IsLoop e := by
  rw [isLoop_def, ofMatroid_isCircuit_iff, Finset.coe_singleton, Matroid.singleton_isCircuit]
theorem ofMatroid_isIsthmus_iff {M : Matroid α} [M.Finite] :
    (ofMatroid M).IsIsthmus e ↔ M.IsColoop e := by
  rw [← toMatroid_isColoop_iff, toMatroid_ofMatroid]
theorem ofMatroid_loopless_iff {M : Matroid α} [M.Finite] :
    (ofMatroid M).Loopless ↔ M.Loopless := by
  rw [loopless_def, Matroid.loopless_iff_forall_not_isLoop]; simp only [ofMatroid_isLoop_iff]
  exact ⟨fun h e _ ↦ h e, fun h e he ↦ h e he.mem_ground he⟩

/-! ### Pointed Matroid Lift -/

private noncomputable def pointedDelta (S : Semimatroid α) (T : Set (Option α)) : ℕ := by
  classical exact if h : (none ∉ T ∧ (Option.some ⁻¹' T).Finite) then
    if h.2.toFinset ∈ S.C then 0 else 1 else 1
private noncomputable def pointedRk (S : Semimatroid α) (T : Set (Option α)) : ℕ :=
  S.toMatroid.rk (Option.some ⁻¹' T) + S.pointedDelta T
private lemma pointedDelta_eq_zero_iff {T : Set (Option α)} :
    S.pointedDelta T = 0 ↔ none ∉ T ∧ ∃ X ∈ S.C, (X : Set α) = Option.some ⁻¹' T := by
  classical simp only [pointedDelta]; split_ifs with h1 h2
  · exact iff_of_true rfl ⟨h1.1, h1.2.toFinset, h2, h1.2.coe_toFinset⟩
  · refine ⟨fun h ↦ by simp at h, fun ⟨_, X, hXC, hX⟩ ↦ False.elim <| h2 ?_⟩
    rwa [show h1.2.toFinset = X from Finset.coe_injective (by rw [h1.2.coe_toFinset, hX])]
  · exact ⟨fun h ↦ by simp at h, fun ⟨hn, X, _, hX⟩ ↦ False.elim <| h1 ⟨hn, hX ▸ X.finite_toSet⟩⟩
private lemma pointedDelta_le_one (S : Semimatroid α) (T : Set (Option α)) :
    S.pointedDelta T ≤ 1 := by classical dsimp [pointedDelta]; split_ifs <;> omega
private lemma pointedDelta_mono (S : Semimatroid α) {A B : Set (Option α)} (hAB : A ⊆ B) :
    S.pointedDelta A ≤ S.pointedDelta B := by
  by_cases hB : S.pointedDelta B = 0
  · obtain ⟨hnB, X, hXC, hX⟩ := pointedDelta_eq_zero_iff.mp hB
    have hAfin : (Option.some ⁻¹' A).Finite := (hX ▸ X.finite_toSet).subset (Set.preimage_mono hAB)
    have hsub : hAfin.toFinset ⊆ X :=
      Finset.coe_subset.mp (by rw [hAfin.coe_toFinset, hX]; exact Set.preimage_mono hAB)
    rw [hB, pointedDelta_eq_zero_iff.mpr
      ⟨fun h ↦ hnB (hAB h), hAfin.toFinset, S.lower_C hXC hsub, hAfin.coe_toFinset⟩]
  · have := S.pointedDelta_le_one A; have := S.pointedDelta_le_one B; omega
private lemma pointedRk_eq_iff {A B : Set (Option α)} (hAB : A ⊆ B) :
    S.pointedRk B = S.pointedRk A ↔ S.toMatroid.rk (Option.some ⁻¹' B) =
      S.toMatroid.rk (Option.some ⁻¹' A) ∧ S.pointedDelta B = S.pointedDelta A := by
  have := S.toMatroid.rk_mono (Set.preimage_mono (f := Option.some) hAB)
  have := S.pointedDelta_mono hAB; dsimp [pointedRk]; omega

private lemma isMatroidRankOn_of_local_submod {β : Type*} {E : Set β} (hE : E.Finite)
    {g : Set β → ℕ} (h0 : g ∅ = 0)
    (hins : ∀ U ⊆ E, ∀ u ∈ E, g U ≤ g (insert u U) ∧ g (insert u U) ≤ g U + 1)
    (hloc : ∀ U ⊆ E, ∀ a ∈ E, ∀ b ∈ E,
      g (insert a U) = g U → g (insert b U) = g U → g (insert a (insert b U)) = g U) :
    IsMatroidRankOn E g := by
  have h2 (U) (hU : U ⊆ E) (a) (ha : a ∈ E) (b) (hb : b ∈ E) :
      g (insert a (insert b U)) + g U ≤ g (insert a U) + g (insert b U) := by
    obtain ⟨_, _⟩ := hins U hU a ha; obtain ⟨_, _⟩ := hins U hU b hb
    have := (hins _ (Set.insert_subset hb hU) a ha).2
    have := Set.insert_comm a b U ▸ (hins _ (Set.insert_subset ha hU) b hb).2
    by_cases hga : g (insert a U) = g U <;> by_cases hgb : g (insert b U) = g U
    · rw [hloc U hU a ha b hb hga hgb, hga, hgb]
    all_goals omega
  have hdim (A) (hAE : A ⊆ E) (B) (hBE : B ⊆ E) (hAB : A ⊆ B) (u) (hu : u ∈ E) :
      g (insert u B) + g A ≤ g B + g (insert u A) := by
    suffices ∀ D ⊆ B \ A, g (insert u (A ∪ D)) + g A ≤ g (A ∪ D) + g (insert u A) by
      simpa [Set.union_sdiff_cancel hAB] using this (B \ A) Set.Subset.rfl
    intro D hD; induction D, ((hE.subset hBE).sdiff.subset hD) using Set.Finite.induction_on with
    | empty => simp; omega
    | @insert b s _ _ ih =>
      have hs := (Set.subset_insert b s).trans hD; have := ih hs
      have := h2 (A ∪ s) (Set.union_subset hAE (hs.trans (Set.sdiff_subset.trans hBE))) u hu b
        (hBE (hD (Set.mem_insert b s)).1); rw [Set.union_insert]; omega
  refine ⟨h0, hins, fun X hXE Y hYE ↦ ?_⟩
  suffices ∀ D ⊆ Y \ X, g (X ∩ Y) + g (X ∪ D) ≤ g X + g ((X ∩ Y) ∪ D) by
    have h := this (Y \ X) Set.Subset.rfl
    rwa [Set.union_sdiff_self, show (X ∩ Y) ∪ (Y \ X) = Y by
      rw [Set.inter_comm, Set.inter_union_sdiff]] at h
  intro D hD; induction D, ((hE.subset hYE).sdiff.subset hD) using Set.Finite.induction_on with
  | empty => simp; omega
  | @insert u s _ _ ih =>
    have hs := (Set.subset_insert u s).trans hD; have hsE := hs.trans (Set.sdiff_subset.trans hYE)
    have := ih hs
    have := hdim ((X ∩ Y) ∪ s) (Set.union_subset (Set.inter_subset_left.trans hXE) hsE)
      (X ∪ s) (Set.union_subset hXE hsE) (Set.union_subset_union_left s Set.inter_subset_left) u
      (hYE (hD (Set.mem_insert u s)).1); rw [Set.union_insert, Set.union_insert]; omega

private lemma isMatroidRankOn_pointedRk (S : Semimatroid α) :
    IsMatroidRankOn (insert none (Option.some '' (S.E : Set α))) S.pointedRk := by
  refine isMatroidRankOn_of_local_submod (((Finset.finite_toSet S.E).image Option.some).insert none)
    (by rw [pointedRk, pointedDelta_eq_zero_iff.mpr
      ⟨Set.notMem_empty _, ∅, S.empty_mem, Finset.coe_empty⟩]; simp) ?_ ?_
  · intro U _ u huE
    refine ⟨Nat.add_le_add (S.toMatroid.rk_mono (Set.preimage_mono (Set.subset_insert u U)))
      (S.pointedDelta_mono (Set.subset_insert u U)), ?_⟩
    rcases huE with rfl | ⟨e, _, rfl⟩
    · have := S.pointedDelta_le_one (insert none U)
      simp only [pointedRk, show Option.some ⁻¹' insert none U = Option.some ⁻¹' U by ext; simp]
      omega
    · have hpre : Option.some ⁻¹' insert (some e) U = insert e (Option.some ⁻¹' U) := by
        ext x; simp [eq_comm]
      have := Matroid.rk_insert_le (S.toMatroid.isRkFinite_set (Option.some ⁻¹' U)) e
      have := S.pointedDelta_le_one (insert (some e) U); have := S.pointedDelta_le_one U
      by_cases hU0 : S.pointedDelta U = 0
      · by_cases hUe0 : S.pointedDelta (insert (some e) U) = 0
        · simp only [pointedRk, hpre, hU0, hUe0]; omega
        · obtain ⟨hnU, X, hXC, hX⟩ := pointedDelta_eq_zero_iff.mp hU0
          have hnotC : insert e X ∉ S.C := fun hC ↦ hUe0 (pointedDelta_eq_zero_iff.mpr
            ⟨by simp [hnU], insert e X, hC, by rw [Finset.coe_insert, hX, hpre]⟩)
          have hrk_eq : S.toMatroid.rk (insert e (Option.some ⁻¹' U)) =
              S.toMatroid.rk (Option.some ⁻¹' U) := by
            refine le_antisymm ?_ (S.toMatroid.rk_mono (Set.subset_insert e _))
            rw [toMatroid_rk_eq, ← hX, toMatroid_rk_of_mem_C hXC]
            refine csSup_le ⟨0, ∅, ⟨Finset.coe_empty.symm ▸ Set.empty_subset _, S.empty_mem⟩,
              S.rk_empty⟩ ?_
            rintro _ ⟨Y, ⟨hYsub, hYC⟩, rfl⟩; by_contra! hlt
            obtain ⟨a, ha, haC⟩ := S.exists_insert_mem_of_rk_lt hXC hYC hlt
            have hae : a = e := (Set.mem_insert_iff.mp (hYsub
              (Finset.mem_coe.mpr (mem_sdiff.mp ha).1))).resolve_right
                fun h ↦ (mem_sdiff.mp ha).2 (Finset.mem_coe.mp h)
            exact hnotC (hae ▸ haC)
          simp only [pointedRk, hpre, hrk_eq]; omega
      · simp only [pointedRk, hpre, show S.pointedDelta U = 1 by omega]; omega
  · intro U _ a _ b _ ha hb
    obtain ⟨hrmA, hdA⟩ := (S.pointedRk_eq_iff (Set.subset_insert a U)).mp ha
    obtain ⟨hrmB, hdB⟩ := (S.pointedRk_eq_iff (Set.subset_insert b U)).mp hb
    have hAB : insert a (insert b U) = insert a U ∪ insert b U := by ext; simp; tauto
    have := S.toMatroid.rk_submod (Option.some ⁻¹' insert a U) (Option.some ⁻¹' insert b U)
    have := S.toMatroid.rk_mono (Set.subset_inter (Set.preimage_mono (f := Option.some)
      (Set.subset_insert a U)) (Set.preimage_mono (f := Option.some) (Set.subset_insert b U)))
    have := S.toMatroid.rk_mono ((Set.preimage_mono (f := Option.some)
      (Set.subset_insert a U)).trans (Set.subset_union_left (t := Option.some ⁻¹' insert b U)))
    refine (S.pointedRk_eq_iff ((Set.subset_insert b U).trans (Set.subset_insert a _))).mpr
      ⟨by rw [hAB, Set.preimage_union]; omega, ?_⟩
    by_cases hdU : S.pointedDelta U = 0
    · obtain ⟨hnA, A', hAC, hA⟩ := pointedDelta_eq_zero_iff.mp (hdA.trans hdU)
      obtain ⟨hnB, B', hBC, hB⟩ := pointedDelta_eq_zero_iff.mp (hdB.trans hdU)
      have hIntC : A' ∩ B' ∈ S.C := S.lower_C hAC inter_subset_left
      have hrkI : S.rk A' = S.rk (A' ∩ B') := by
        rw [← toMatroid_rk_of_mem_C hAC, ← toMatroid_rk_of_mem_C hIntC, Finset.coe_inter, hA, hB]
        have := S.toMatroid.rk_mono (Set.inter_subset_left (s := Option.some ⁻¹' insert a U)
          (t := Option.some ⁻¹' insert b U)); omega
      exact hdU.symm ▸ pointedDelta_eq_zero_iff.mpr ⟨by rw [hAB]; exact fun h ↦ h.elim hnA hnB,
        A' ∪ B', S.union_mem_of_rk_eq hAC hBC hrkI,
        by rw [Finset.coe_union, hA, hB, hAB, Set.preimage_union]⟩
    · have := S.pointedDelta_le_one U; have := S.pointedDelta_le_one (insert a (insert b U))
      have := S.pointedDelta_mono ((Set.subset_insert b U).trans
        (Set.subset_insert a (insert b U))); omega

/-- Pointed matroid lift `S.pointedMatroid` on `insert none (Option.some '' S.E)`. -/
noncomputable def pointedMatroid (S : Semimatroid α) : Matroid (Option α) :=
  ofSubmodularRank (((Finset.finite_toSet S.E).image Option.some).insert none) S.pointedRk
    S.isMatroidRankOn_pointedRk
@[simp] theorem pointedMatroid_ground (S : Semimatroid α) :
    S.pointedMatroid.E = insert none (Option.some '' (S.E : Set α)) := by rfl
instance instFinitePointedMatroid (S : Semimatroid α) : S.pointedMatroid.Finite :=
  ⟨by rw [pointedMatroid_ground]; exact ((Finset.finite_toSet S.E).image Option.some).insert none⟩

theorem pointedMatroid_not_isLoop_none (S : Semimatroid α) : ¬ S.pointedMatroid.IsLoop none := by
  rw [← Matroid.singleton_not_indep (by simp [pointedMatroid_ground]), not_not, pointedMatroid,
    ofSubmodularRank_indep_iff]
  refine ⟨Set.singleton_subset_iff.mpr (Set.mem_insert none _), ?_⟩
  have hp0 : S.pointedDelta {none} = 1 := by
    by_contra h
    have h0 : S.pointedDelta {none} = 0 := by have := S.pointedDelta_le_one {none}; omega
    exact (pointedDelta_eq_zero_iff.mp h0).1 rfl
  simp [pointedRk, hp0, show Option.some ⁻¹' ({none} : Set (Option α)) = ∅ by ext; simp]

theorem pointedMatroid_rk_insert_none {X : Set α} (hXE : X ⊆ (S.E : Set α)) :
    S.pointedMatroid.rk (insert none (Option.some '' X)) = S.toMatroid.rk X + 1 := by
  rw [pointedMatroid, ofSubmodularRank_rk_eq (Set.insert_subset_insert (Set.image_mono hXE))]
  have hp : S.pointedDelta (insert none (Option.some '' X)) = 1 := by
    by_contra h
    have h0 : S.pointedDelta (insert none (Option.some '' X)) = 0 := by
      have := S.pointedDelta_le_one (insert none (Option.some '' X)); omega
    exact (pointedDelta_eq_zero_iff.mp h0).1 (Set.mem_insert _ _)
  simp [pointedRk, hp, show Option.some ⁻¹' insert none (Option.some '' X) = X by ext; simp]

theorem pointedMatroid_rk_some_of_mem_C (hX : X ∈ S.C) :
    S.pointedMatroid.rk (Option.some '' (X : Set α)) = S.rk X := by
  have hsub : Option.some '' (X : Set α) ⊆ insert none (Option.some '' (S.E : Set α)) :=
    (Set.image_mono (Finset.coe_subset.mpr (S.subset_ground hX))).trans (Set.subset_insert none _)
  rw [pointedMatroid, ofSubmodularRank_rk_eq hsub]
  have hp : S.pointedDelta (Option.some '' (X : Set α)) = 0 := pointedDelta_eq_zero_iff.mpr
    ⟨by simp, X, hX, (Set.preimage_image_eq _ (Option.some_injective α)).symm⟩
  simp [pointedRk, hp, Set.preimage_image_eq _ (Option.some_injective α), toMatroid_rk_of_mem_C hX]

theorem pointedMatroid_rk_some_of_notMem_C (hXE : X ⊆ S.E) (hX : X ∉ S.C) :
    S.pointedMatroid.rk (Option.some '' (X : Set α)) = S.toMatroid.rk (X : Set α) + 1 := by
  have hsub : Option.some '' (X : Set α) ⊆ insert none (Option.some '' (S.E : Set α)) :=
    (Set.image_mono (Finset.coe_subset.mpr hXE)).trans (Set.subset_insert none _)
  rw [pointedMatroid, ofSubmodularRank_rk_eq hsub]
  have hp : S.pointedDelta (Option.some '' (X : Set α)) = 1 := by
    by_contra h
    have h0 : S.pointedDelta (Option.some '' (X : Set α)) = 0 := by
      have := S.pointedDelta_le_one (Option.some '' (X : Set α)); omega
    obtain ⟨_, Y, hYC, hY⟩ := pointedDelta_eq_zero_iff.mp h0
    rw [Set.preimage_image_eq _ (Option.some_injective α)] at hY
    exact hX (Finset.coe_injective hY ▸ hYC)
  simp [pointedRk, hp, Set.preimage_image_eq _ (Option.some_injective α)]

theorem mem_C_iff_notMem_pointedMatroid_closure :
    X ∈ S.C ↔ X ⊆ S.E ∧ none ∉ S.pointedMatroid.closure (Option.some '' (X : Set α)) := by
  have hcl := Matroid.mem_closure_iff_rk_insert_eq
    (S.pointedMatroid.isRkFinite_set (Option.some '' (X : Set α)))
    (by simp [pointedMatroid_ground] : none ∈ S.pointedMatroid.E)
  refine ⟨fun hX ↦ ⟨S.subset_ground hX, ?_⟩, fun ⟨hXE, hnot⟩ ↦ ?_⟩
  · rw [hcl, pointedMatroid_rk_insert_none (Finset.coe_subset.mpr (S.subset_ground hX)),
      pointedMatroid_rk_some_of_mem_C hX, toMatroid_rk_of_mem_C hX]; omega
  · by_contra hnc; apply hnot
    rw [hcl, pointedMatroid_rk_insert_none (Finset.coe_subset.mpr hXE),
      pointedMatroid_rk_some_of_notMem_C hXE hnc]

@[simp] theorem pointedMatroid_rank (S : Semimatroid α) :
    S.pointedMatroid.rank = S.totalRank + 1 := by
  rw [← Matroid.rk_ground, pointedMatroid_ground, pointedMatroid_rk_insert_none Set.Subset.rfl,
    ← S.toMatroid_ground, Matroid.rk_ground, toMatroid_rank]

theorem pointedMatroid_loopless_iff : S.pointedMatroid.Loopless ↔ S.Loopless := by
  rw [Matroid.loopless_iff_forall_not_isLoop, loopless_def]
  refine ⟨fun h e he ↦ ?_, fun h u huE huL ↦ ?_⟩
  · have heE : some e ∈ S.pointedMatroid.E :=
      Set.mem_insert_of_mem none ⟨e, Finset.mem_coe.mpr he.mem_ground, rfl⟩
    refine h (some e) heE ((Matroid.singleton_not_indep heE).mp fun hind ↦ ?_)
    have h1 := hind.rk_eq_ncard
    rw [show ({some e} : Set (Option α)) = Option.some '' (({e} : Finset α) : Set α) by simp,
      pointedMatroid_rk_some_of_mem_C he.mem_C, he.rk_eq_zero,
      Set.ncard_image_of_injective _ (Option.some_injective α), Finset.coe_singleton,
      Set.ncard_singleton] at h1; omega
  · rw [pointedMatroid_ground] at huE; rcases huE with rfl | ⟨e, heE, rfl⟩
    · exact S.pointedMatroid_not_isLoop_none huL
    · have hrk0 : S.pointedMatroid.rk (Option.some '' (({e} : Finset α) : Set α)) = 0 := by
        rw [Finset.coe_singleton, Set.image_singleton, Matroid.rk_def, huL.eRk_eq]; rfl
      by_cases heC : {e} ∈ S.C
      · rw [pointedMatroid_rk_some_of_mem_C heC] at hrk0; exact h e (isLoop_iff.mpr ⟨heC, hrk0⟩)
      · rw [pointedMatroid_rk_some_of_notMem_C
          (singleton_subset_iff.mpr (Finset.mem_coe.mp heE)) heC] at hrk0; omega

/-- Non-matroid semimatroid on `Fin 3` representing two parallel lines (`Finset.univ` off `C`). -/
def affineLineExample : Semimatroid (Fin 3) where
  E := Finset.univ; C := Finset.univ.powerset.filter fun X ↦ ¬ ({0, 1} ⊆ X)
  rk X := if ¬ ({0, 1} ⊆ X) then X.card else 0; nonempty_C := ⟨∅, by decide⟩
  subset_ground' _ _ := subset_univ _
  lower_C X Y hY hXY := by
    simp only [mem_filter, mem_powerset, subset_univ, true_and] at hY ⊢
    exact fun h ↦ hY (h.trans hXY)
  rk_eq_zero_of_notMem X hX := by
    simp only [mem_filter, mem_powerset, subset_univ, true_and, not_not] at hX; simp [hX]
  rk_le_card' X hX := by
    simp only [mem_filter, mem_powerset, subset_univ, true_and] at hX; simp [hX]
  rk_mono' X Y hX hY hXY := by
    simp only [mem_filter, mem_powerset, subset_univ, true_and] at hX hY
    rw [ite_eq_left hX, ite_eq_left hY]; exact card_le_card hXY
  rk_submod' X Y hX hY hXY := by
    simp only [mem_filter, mem_powerset, subset_univ, true_and] at hX hY hXY
    have hint : ¬ ({0, 1} ⊆ X ∩ Y) := fun h ↦ hX (h.trans inter_subset_left)
    rw [ite_eq_left hX, ite_eq_left hY, ite_eq_left hXY, ite_eq_left hint]
    have := card_union_add_card_inter X Y; omega
  union_mem_of_rk_eq' X Y hX hY hr := by
    simp only [mem_filter, mem_powerset, subset_univ, true_and] at hX hY ⊢
    have hint : ¬ ({0, 1} ⊆ X ∩ Y) := fun h ↦ hX (h.trans inter_subset_left)
    rw [ite_eq_left hX, ite_eq_left hint] at hr
    have hsub : X ⊆ Y :=
      (eq_of_subset_of_card_le (inter_subset_left (s₂ := Y)) hr.le) ▸ inter_subset_right
    rwa [union_eq_right.mpr hsub]
  exists_insert_mem_of_rk_lt' X Y hX hY hr := by
    simp only [mem_filter, mem_powerset, subset_univ, true_and] at hX hY ⊢
    rw [ite_eq_left hX, ite_eq_left hY] at hr; revert X Y hX hY hr; decide

@[simp] lemma affineLineExample_E : affineLineExample.E = Finset.univ := by rfl
@[simp] lemma affineLineExample_C :
    affineLineExample.C = Finset.univ.powerset.filter fun X ↦ ¬ ({0, 1} ⊆ X) := by rfl
@[simp] lemma affineLineExample_rk (X : Finset (Fin 3)) :
    affineLineExample.rk X = if ¬ ({0, 1} ⊆ X) then X.card else 0 := by rfl
theorem affineLineExample_ground_notMem : affineLineExample.E ∉ affineLineExample.C := by decide
theorem affineLineExample_totalRank : affineLineExample.totalRank = 2 := by decide
end Basic
end Semimatroid
end Matroid
