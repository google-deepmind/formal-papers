/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Category.Locale

import Mathlib.CategoryTheory.Limits.Opposites

/-!
# Saturated Word Sets, Small Colimits in Frames, and Small Limits in Locales

This module constructs all small colimits in the category `Frm` ($\mathbf{Frm}$) of frames via
saturated sets of formal finite-meet words over a small diagram $D : \mathcal{J} \to \mathbf{Frm}$
and the associated saturation closure operator `Frm.frmColimitCl` ($\mathrm{cl}_D$), and deduces
by categorical duality that the category `Locale` ($\mathbf{Loc} = \mathbf{Frm}^{\mathrm{op}}$) of
locales has all small limits. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Frm.FrmColimitWord`, `Frm.IsFrmColimitSaturated`, `Frm.shiftWordSet`, `Frm.frmColimitCl`,
  `Frm.frmColimitClosureOperator`: formal finite-meet words over a diagram of frames, saturated
  word sets, right-shifted word sets, and the saturation closure operator.
- `Frm.FrmColimitCarrier`, `Frm.FrmColimitCarrier.instCompleteLattice`,
  `Frm.FrmColimitCarrier.instFrame`, `Frm.FrmColimitCarrier.singleWordCarrier`,
  `Frm.FrmColimitCarrier.injHom`: the colimit frame of saturated word sets, principal single-word
  generators, and cocone injection frame homomorphisms.
- `Frm.frmColimitCocone`, `Frm.evalFrmColimitWord`, `Frm.frmCoconeDescHom`: the canonical
  colimit cocone, recursive word evaluation, and universal cocone-descent frame homomorphism.

## Main results

- `Frm.IsFrmColimitSaturated.shiftWordSet`,
  `Frm.IsFrmColimitSaturated.append_mem_of_mem_frmColimitCl`,
  `Frm.FrmColimitCarrier.inf_frmColimitCl_le_of_append_mem`: right-shift invariance and the
  multiplicative closure law powering the infinite distributive law in `Frm.FrmColimitCarrier`.
- `Frm.FrmColimitCarrier.eq_iSup_singleWordCarrier`,
  `Frm.isFrmColimitSaturated_evalFrmColimitWord_le`, `Frm.frmCoconeDescHom_singleWordCarrier`,
  `Frm.isColimitFrmColimitCocone`: presentation by single-word generators and the universal
  colimit property of `Frm.frmColimitCocone`.
- `Frm.instHasColimitsOfShape`, `Frm.instHasColimits`, `Locale.instHasLimitsOfShape`,
  `Locale.instHasLimits`: existence of all small colimits in `Frm` and all small limits in
  `Locale`.
- `Frm.exists_isFrmColimitSaturated`, `Frm.exists_not_isFrmColimitSaturated`: non-vacuity
  witnesses showing both saturated and non-saturated word sets exist over the discrete power-set
  diagram.

## References

- Jorge Picado and Aleš Pultr, *Frames and Locales: Topology without Points*, Frontiers in
  Mathematics, Birkhäuser, Basel, 2011, `doi:10.1007/978-3-0348-0154-6`.
- C. H. Dowker and Dona Strauss, *Products and sums in the category of frames*, Categorical
  Topology, Lecture Notes in Mathematics, vol. 540, Springer-Verlag, Berlin, 1976,
  `doi:10.1007/bfb0080860`.
- Saunders Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics,
  vol. 5, Springer-Verlag, New York, 1978, `doi:10.1007/978-1-4757-4721-8`.
* Partha Pratim Ghosh, *Internal Neighbourhood Structures III: Finite Sum of Subobjects*,
  arXiv:2012.03125 (2020) (source licensed under CC BY 4.0).

## Tags

frame, locale, colimit, limit, saturated word
-/

public section

open CategoryTheory Limits Opposite Order

/- Explicit universe parameters `v` and `u` for diagrams `D : J ⥤ Frm.{u}` indexed by `J : Type u`
with `[Category.{v} J]` so that `FrmColimitCarrier D` lands in `Frm.{u}`. -/
universe v u

namespace Frm

section Diagram

variable {J : Type u} [Category.{v} J]

/-- Formal words of diagram elements `List (Σ j : J, D.obj j)` representing formal finite meets in
the colimit of a diagram of frames $D : \mathcal{J} \to \mathbf{Frm}$. -/
abbrev FrmColimitWord (D : J ⥤ Frm.{u}) : Type u := List (Σ j : J, D.obj j)

/-- A set $S \subseteq \mathcal{W}(D)$ of formal words over $D : \mathcal{J} \to \mathbf{Frm}$ is
*saturated* (`IsFrmColimitSaturated D S`) if it is upward-closed under entrywise word containment
and closed under the head frame relations for $\top$, binary meets, arbitrary joins, and diagram
morphisms. -/
@[expose] def IsFrmColimitSaturated (D : J ⥤ Frm.{u}) (S : Set (FrmColimitWord D)) : Prop :=
  (∀ ⦃w₁ w₂ : FrmColimitWord D⦄, (∀ p ∈ w₁, p ∈ w₂) → w₁ ∈ S → w₂ ∈ S) ∧
    (∀ (j : J) (w : FrmColimitWord D), (⟨j, ⊤⟩ :: w) ∈ S ↔ w ∈ S) ∧
    (∀ (j : J) (a b : D.obj j) (w : FrmColimitWord D),
      (⟨j, a ⊓ b⟩ :: w) ∈ S ↔ (⟨j, a⟩ :: ⟨j, b⟩ :: w) ∈ S) ∧
    (∀ (j : J) (A : Set (D.obj j)) (w : FrmColimitWord D),
      (∀ a ∈ A, (⟨j, a⟩ :: w) ∈ S) → (⟨j, sSup A⟩ :: w) ∈ S) ∧
    ∀ {j k : J} (f : j ⟶ k) (a : D.obj j) (w : FrmColimitWord D),
      (⟨k, (D.map f).hom a⟩ :: w) ∈ S ↔ (⟨j, a⟩ :: w) ∈ S

/-- Definitional equality for `IsFrmColimitSaturated`. -/
lemma isFrmColimitSaturated_def (D : J ⥤ Frm.{u}) (S : Set (FrmColimitWord D)) :
    IsFrmColimitSaturated D S =
      ((∀ ⦃w₁ w₂ : FrmColimitWord D⦄, (∀ p ∈ w₁, p ∈ w₂) → w₁ ∈ S → w₂ ∈ S) ∧
        (∀ (j : J) (w : FrmColimitWord D), (⟨j, ⊤⟩ :: w) ∈ S ↔ w ∈ S) ∧
        (∀ (j : J) (a b : D.obj j) (w : FrmColimitWord D),
          (⟨j, a ⊓ b⟩ :: w) ∈ S ↔ (⟨j, a⟩ :: ⟨j, b⟩ :: w) ∈ S) ∧
        (∀ (j : J) (A : Set (D.obj j)) (w : FrmColimitWord D),
          (∀ a ∈ A, (⟨j, a⟩ :: w) ∈ S) → (⟨j, sSup A⟩ :: w) ∈ S) ∧
        ∀ {j k : J} (f : j ⟶ k) (a : D.obj j) (w : FrmColimitWord D),
          (⟨k, (D.map f).hom a⟩ :: w) ∈ S ↔ (⟨j, a⟩ :: w) ∈ S) := rfl

/-- Characterization of `IsFrmColimitSaturated` in terms of its five defining clauses. -/
@[simp, grind =]
lemma isFrmColimitSaturated_iff (D : J ⥤ Frm.{u}) (S : Set (FrmColimitWord D)) :
    IsFrmColimitSaturated D S ↔
      (∀ ⦃w₁ w₂ : FrmColimitWord D⦄, (∀ p ∈ w₁, p ∈ w₂) → w₁ ∈ S → w₂ ∈ S) ∧
        (∀ (j : J) (w : FrmColimitWord D), (⟨j, ⊤⟩ :: w) ∈ S ↔ w ∈ S) ∧
        (∀ (j : J) (a b : D.obj j) (w : FrmColimitWord D),
          (⟨j, a ⊓ b⟩ :: w) ∈ S ↔ (⟨j, a⟩ :: ⟨j, b⟩ :: w) ∈ S) ∧
        (∀ (j : J) (A : Set (D.obj j)) (w : FrmColimitWord D),
          (∀ a ∈ A, (⟨j, a⟩ :: w) ∈ S) → (⟨j, sSup A⟩ :: w) ∈ S) ∧
        ∀ {j k : J} (f : j ⟶ k) (a : D.obj j) (w : FrmColimitWord D),
          (⟨k, (D.map f).hom a⟩ :: w) ∈ S ↔ (⟨j, a⟩ :: w) ∈ S := Iff.rfl

/-- Upward closure of a saturated word set under entrywise word containment. -/
lemma IsFrmColimitSaturated.mono_mem {D : J ⥤ Frm.{u}} {S : Set (FrmColimitWord D)}
    (hS : IsFrmColimitSaturated D S) {w₁ w₂ : FrmColimitWord D}
    (h : ∀ p ∈ w₁, p ∈ w₂) (hw₁ : w₁ ∈ S) : w₂ ∈ S :=
  hS.1 h hw₁

/-- Prepending `⟨j, ⊤⟩` preserves and reflects membership in a saturated word set. -/
lemma IsFrmColimitSaturated.top_mem {D : J ⥤ Frm.{u}} {S : Set (FrmColimitWord D)}
    (hS : IsFrmColimitSaturated D S) (j : J) (w : FrmColimitWord D) :
    (⟨j, ⊤⟩ :: w) ∈ S ↔ w ∈ S :=
  hS.2.1 j w

/-- Prepending `⟨j, a ⊓ b⟩` is equivalent in a saturated word set to prepending `⟨j, a⟩` and
`⟨j, b⟩`. -/
lemma IsFrmColimitSaturated.inf_mem {D : J ⥤ Frm.{u}} {S : Set (FrmColimitWord D)}
    (hS : IsFrmColimitSaturated D S) (j : J) (a b : D.obj j) (w : FrmColimitWord D) :
    (⟨j, a ⊓ b⟩ :: w) ∈ S ↔ (⟨j, a⟩ :: ⟨j, b⟩ :: w) ∈ S :=
  hS.2.2.1 j a b w

/-- Closure of a saturated word set under arbitrary suprema in the head entry. -/
lemma IsFrmColimitSaturated.sSup_mem {D : J ⥤ Frm.{u}} {S : Set (FrmColimitWord D)}
    (hS : IsFrmColimitSaturated D S) (j : J) (A : Set (D.obj j)) (w : FrmColimitWord D)
    (hA : ∀ a ∈ A, (⟨j, a⟩ :: w) ∈ S) : (⟨j, sSup A⟩ :: w) ∈ S :=
  hS.2.2.2.1 j A w hA

/-- Invariance of membership in a saturated word set under diagram morphisms in the head entry. -/
lemma IsFrmColimitSaturated.map_mem {D : J ⥤ Frm.{u}} {S : Set (FrmColimitWord D)}
    (hS : IsFrmColimitSaturated D S) {j k : J} (f : j ⟶ k) (a : D.obj j) (w : FrmColimitWord D) :
    (⟨k, (D.map f).hom a⟩ :: w) ∈ S ↔ (⟨j, a⟩ :: w) ∈ S :=
  hS.2.2.2.2 f a w

/-- Right-appending a word preserves membership in a saturated word set. -/
lemma IsFrmColimitSaturated.append_left {D : J ⥤ Frm.{u}} {S : Set (FrmColimitWord D)}
    (hS : IsFrmColimitSaturated D S) {w₁ : FrmColimitWord D} (w₂ : FrmColimitWord D)
    (hw₁ : w₁ ∈ S) : (w₁ ++ w₂) ∈ S :=
  hS.mono_mem (fun _ hp ↦ List.mem_append_left w₂ hp) hw₁

/-- Left-appending a word preserves membership in a saturated word set. -/
lemma IsFrmColimitSaturated.append_right {D : J ⥤ Frm.{u}} {S : Set (FrmColimitWord D)}
    (hS : IsFrmColimitSaturated D S) (w₁ : FrmColimitWord D) {w₂ : FrmColimitWord D}
    (hw₂ : w₂ ∈ S) : (w₁ ++ w₂) ∈ S :=
  hS.mono_mem (fun _ hp ↦ List.mem_append_right w₁ hp) hw₂

/-- Word concatenation commutes with respect to membership in a saturated word set. -/
lemma IsFrmColimitSaturated.append_comm {D : J ⥤ Frm.{u}} {S : Set (FrmColimitWord D)}
    (hS : IsFrmColimitSaturated D S) {w₁ w₂ : FrmColimitWord D}
    (hw : (w₁ ++ w₂) ∈ S) : (w₂ ++ w₁) ∈ S :=
  hS.mono_mem (fun _ hp ↦ List.mem_append.mpr (List.mem_append.mp hp).symm) hw

/-- Symmetric equivalence of word concatenation in a saturated word set. -/
lemma IsFrmColimitSaturated.append_comm_iff {D : J ⥤ Frm.{u}} {S : Set (FrmColimitWord D)}
    (hS : IsFrmColimitSaturated D S) (w₁ w₂ : FrmColimitWord D) :
    (w₁ ++ w₂) ∈ S ↔ (w₂ ++ w₁) ∈ S :=
  ⟨hS.append_comm, hS.append_comm⟩

/-- Idempotence of word concatenation with respect to membership in a saturated word set. -/
lemma IsFrmColimitSaturated.append_self_iff {D : J ⥤ Frm.{u}} {S : Set (FrmColimitWord D)}
    (hS : IsFrmColimitSaturated D S) (w : FrmColimitWord D) :
    (w ++ w) ∈ S ↔ w ∈ S :=
  ⟨hS.mono_mem fun _ hp ↦ (List.mem_append.mp hp).elim id id, hS.append_left w⟩

/-- Every word starting with `⟨j, ⊥⟩` belongs to any saturated word set. -/
lemma IsFrmColimitSaturated.bot_mem {D : J ⥤ Frm.{u}} {S : Set (FrmColimitWord D)}
    (hS : IsFrmColimitSaturated D S) (j : J) (w : FrmColimitWord D) :
    (⟨j, ⊥⟩ :: w) ∈ S := by
  simpa only [sSup_empty] using hS.sSup_mem j ∅ w fun _ ha ↦ ha.elim

/-- Downward closure in the head frame element for membership in a saturated word set. -/
lemma IsFrmColimitSaturated.le_mem {D : J ⥤ Frm.{u}} {S : Set (FrmColimitWord D)}
    (hS : IsFrmColimitSaturated D S) {j : J} {a b : D.obj j} {w : FrmColimitWord D}
    (hab : a ≤ b) (hb : (⟨j, b⟩ :: w) ∈ S) : (⟨j, a⟩ :: w) ∈ S := by
  have h2 := (hS.inf_mem j a b w).mpr (hS.mono_mem (fun _ hp ↦ List.mem_cons_of_mem _ hp) hb)
  rwa [inf_eq_left.mpr hab] at h2

/-- Right-shift $S / w_0$ of a set of words $S$ by a fixed suffix $w_0$, consisting of all words
$w \in \mathcal{W}(D)$ such that $w \mathbin{+\!+} w_0 \in S$. -/
@[expose] def shiftWordSet {D : J ⥤ Frm.{u}} (S : Set (FrmColimitWord D))
    (w₀ : FrmColimitWord D) : Set (FrmColimitWord D) :=
  { w : FrmColimitWord D | (w ++ w₀) ∈ S }

/-- Definitional equality for `shiftWordSet`. -/
lemma shiftWordSet_def {D : J ⥤ Frm.{u}} (S : Set (FrmColimitWord D))
    (w₀ : FrmColimitWord D) :
    shiftWordSet S w₀ = { w : FrmColimitWord D | (w ++ w₀) ∈ S } := rfl

/-- Membership characterization for `shiftWordSet S w₀`. -/
@[simp, grind =]
lemma mem_shiftWordSet_iff {D : J ⥤ Frm.{u}} (S : Set (FrmColimitWord D))
    (w₀ w : FrmColimitWord D) : w ∈ shiftWordSet S w₀ ↔ (w ++ w₀) ∈ S := Iff.rfl

/-- Because all saturation clauses act at the front of a word, `shiftWordSet S w₀` is saturated
whenever `S` is saturated. -/
lemma IsFrmColimitSaturated.shiftWordSet {D : J ⥤ Frm.{u}} {S : Set (FrmColimitWord D)}
    (hS : IsFrmColimitSaturated D S) (w₀ : FrmColimitWord D) :
    IsFrmColimitSaturated D (shiftWordSet S w₀) := by
  refine ⟨fun w₁ w₂ h hw₁ ↦ hS.mono_mem (fun p hp ↦ ?_) hw₁,
    fun j w ↦ hS.top_mem j (w ++ w₀),
    fun j a b w ↦ hS.inf_mem j a b (w ++ w₀),
    fun j A w hA ↦ hS.sSup_mem j A (w ++ w₀) hA,
    fun f a w ↦ hS.map_mem f a (w ++ w₀)⟩
  rcases List.mem_append.mp hp with hp₁ | hp₀
  · exact List.mem_append_left w₀ (h p hp₁)
  · exact List.mem_append_right w₂ hp₀

/-- The full set $\mathcal{W}(D)$ of formal words is saturated. -/
lemma isFrmColimitSaturated_univ (D : J ⥤ Frm.{u}) : IsFrmColimitSaturated D Set.univ := by
  simp

/-- Any intersection of saturated word sets is saturated. -/
lemma isFrmColimitSaturated_sInter {D : J ⥤ Frm.{u}} (𝒜 : Set (Set (FrmColimitWord D)))
    (h𝒜 : ∀ S ∈ 𝒜, IsFrmColimitSaturated D S) :
    IsFrmColimitSaturated D (⋂₀ 𝒜) :=
  ⟨fun _ _ h hw S hS ↦ (h𝒜 S hS).mono_mem h (hw S hS),
    fun j w ↦ ⟨fun h S hS ↦ ((h𝒜 S hS).top_mem j w).mp (h S hS),
      fun h S hS ↦ ((h𝒜 S hS).top_mem j w).mpr (h S hS)⟩,
    fun j a b w ↦ ⟨fun h S hS ↦ ((h𝒜 S hS).inf_mem j a b w).mp (h S hS),
      fun h S hS ↦ ((h𝒜 S hS).inf_mem j a b w).mpr (h S hS)⟩,
    fun j A w hA S hS ↦ (h𝒜 S hS).sSup_mem j A w (fun a ha ↦ hA a ha S hS),
    fun f a w ↦ ⟨fun h S hS ↦ ((h𝒜 S hS).map_mem f a w).mp (h S hS),
      fun h S hS ↦ ((h𝒜 S hS).map_mem f a w).mpr (h S hS)⟩⟩

/-- Saturation closure `frmColimitCl D A` ($\mathrm{cl}_D(A)$), defined as the intersection of all
saturated word sets containing $A$. -/
@[expose] def frmColimitCl (D : J ⥤ Frm.{u}) (A : Set (FrmColimitWord D)) :
    Set (FrmColimitWord D) :=
  ⋂₀ { S : Set (FrmColimitWord D) | A ⊆ S ∧ IsFrmColimitSaturated D S }

/-- Definitional equality for `frmColimitCl`. -/
lemma frmColimitCl_def (D : J ⥤ Frm.{u}) (A : Set (FrmColimitWord D)) :
    frmColimitCl D A = ⋂₀ { S : Set (FrmColimitWord D) | A ⊆ S ∧ IsFrmColimitSaturated D S } := rfl

/-- Every word set `A` is contained in its saturation closure `frmColimitCl D A`. -/
lemma subset_frmColimitCl (D : J ⥤ Frm.{u}) (A : Set (FrmColimitWord D)) :
    A ⊆ frmColimitCl D A :=
  fun _ ha _ hS ↦ hS.1 ha

/-- The saturation closure `frmColimitCl D A` is always saturated. -/
lemma isFrmColimitSaturated_frmColimitCl (D : J ⥤ Frm.{u}) (A : Set (FrmColimitWord D)) :
    IsFrmColimitSaturated D (frmColimitCl D A) :=
  isFrmColimitSaturated_sInter _ fun _ hS ↦ hS.2

/-- `frmColimitCl D A` is the least saturated word set containing `A`. -/
lemma frmColimitCl_minimal {D : J ⥤ Frm.{u}} {A S : Set (FrmColimitWord D)}
    (hAS : A ⊆ S) (hS : IsFrmColimitSaturated D S) :
    frmColimitCl D A ⊆ S :=
  fun _ hw ↦ hw S ⟨hAS, hS⟩

/-- Monotonicity of saturation closure `frmColimitCl D`. -/
lemma frmColimitCl_mono (D : J ⥤ Frm.{u}) : Monotone (frmColimitCl D) :=
  fun _ B hAB ↦ frmColimitCl_minimal (hAB.trans (subset_frmColimitCl D B))
    (isFrmColimitSaturated_frmColimitCl D B)

/-- The saturation closure of an already saturated word set `S` equals `S`. -/
lemma IsFrmColimitSaturated.frmColimitCl_eq {D : J ⥤ Frm.{u}} {S : Set (FrmColimitWord D)}
    (hS : IsFrmColimitSaturated D S) : frmColimitCl D S = S :=
  Set.Subset.antisymm (frmColimitCl_minimal Set.Subset.rfl hS) (subset_frmColimitCl D S)

/-- A word set is a fixed point of `frmColimitCl D` if and only if it is saturated. -/
lemma frmColimitCl_eq_self_iff {D : J ⥤ Frm.{u}} {S : Set (FrmColimitWord D)} :
    frmColimitCl D S = S ↔ IsFrmColimitSaturated D S :=
  ⟨fun h ↦ h ▸ isFrmColimitSaturated_frmColimitCl D S, IsFrmColimitSaturated.frmColimitCl_eq⟩

/-- Saturation closure `frmColimitCl D` is idempotent. -/
@[simp, grind =]
lemma frmColimitCl_idem (D : J ⥤ Frm.{u}) (A : Set (FrmColimitWord D)) :
    frmColimitCl D (frmColimitCl D A) = frmColimitCl D A :=
  (isFrmColimitSaturated_frmColimitCl D A).frmColimitCl_eq

/-- Saturation closure of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
lemma frmColimitCl_univ (D : J ⥤ Frm.{u}) : frmColimitCl D Set.univ = Set.univ :=
  (isFrmColimitSaturated_univ D).frmColimitCl_eq

/-- `frmColimitCl D` bundled as a `ClosureOperator` on `Set (FrmColimitWord D)`. -/
@[expose] def frmColimitClosureOperator (D : J ⥤ Frm.{u}) :
    ClosureOperator (Set (FrmColimitWord D)) :=
  ClosureOperator.mk₂ (frmColimitCl D) (subset_frmColimitCl D)
    (fun _ _ h ↦ frmColimitCl_minimal h (isFrmColimitSaturated_frmColimitCl D _))

/-- Definitional equality for `frmColimitClosureOperator`. -/
lemma frmColimitClosureOperator_def (D : J ⥤ Frm.{u}) :
    frmColimitClosureOperator D =
      ClosureOperator.mk₂ (frmColimitCl D) (subset_frmColimitCl D)
        (fun _ _ h ↦ frmColimitCl_minimal h (isFrmColimitSaturated_frmColimitCl D _)) := rfl

/-- Evaluating `frmColimitClosureOperator D` at `A` recovers `frmColimitCl D A`. -/
@[simp, grind =]
lemma frmColimitClosureOperator_apply (D : J ⥤ Frm.{u}) (A : Set (FrmColimitWord D)) :
    frmColimitClosureOperator D A = frmColimitCl D A := rfl

/-- Multiplicative closure law for concatenation: if $u \mathbin{+\!+} v \in S$ for all $u \in A$
and $v \in B$ with $S$ saturated, then $u \mathbin{+\!+} v \in S$ for all $u \in \mathrm{cl}_D(A)$
and $v \in \mathrm{cl}_D(B)$. -/
lemma IsFrmColimitSaturated.append_mem_of_mem_frmColimitCl {D : J ⥤ Frm.{u}}
    {A B S : Set (FrmColimitWord D)} (hS : IsFrmColimitSaturated D S)
    (hAB : ∀ u ∈ A, ∀ v ∈ B, (u ++ v) ∈ S) {u v : FrmColimitWord D}
    (hu : u ∈ frmColimitCl D A) (hv : v ∈ frmColimitCl D B) :
    (u ++ v) ∈ S := by
  have hStep₁ : ∀ v' ∈ B, frmColimitCl D A ⊆ Frm.shiftWordSet S v' := fun v' hv' ↦
    frmColimitCl_minimal (fun u' hu' ↦ hAB u' hu' v' hv') (hS.shiftWordSet v')
  have hStep₂ : frmColimitCl D B ⊆ Frm.shiftWordSet S u :=
    frmColimitCl_minimal (fun v' hv' ↦ hS.append_comm (hStep₁ v' hv' hu)) (hS.shiftWordSet u)
  exact hS.append_comm (hStep₂ hv)

/-- `FrmColimitCarrier D` ($\mathcal{C}(D)$) is the subtype of saturated word sets over
$D : \mathcal{J} \to \mathbf{Frm}$, forming the carrier of the colimit frame of $D$. -/
@[expose] def FrmColimitCarrier (D : J ⥤ Frm.{u}) : Type u :=
  { S : Set (FrmColimitWord D) // IsFrmColimitSaturated D S }

namespace FrmColimitCarrier

variable (D : J ⥤ Frm.{u})

/-- Complete lattice structure on `FrmColimitCarrier D`. -/
instance instCompleteLattice : CompleteLattice (FrmColimitCarrier D) where
  le S T := S.val ⊆ T.val
  lt S T := S.val ⊆ T.val ∧ ¬ T.val ⊆ S.val
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁ h₂ := Subtype.ext (Set.Subset.antisymm h₁ h₂)
  lt_iff_le_not_ge _ _ := Iff.rfl
  sSup 𝒜 := ⟨frmColimitCl D (⋃ s ∈ 𝒜, s.val), isFrmColimitSaturated_frmColimitCl D _⟩
  isLUB_sSup _ :=
    ⟨fun _ hs ↦
      le_trans (Set.subset_biUnion_of_mem (u := Subtype.val) hs) (subset_frmColimitCl D _),
      fun b hb ↦ frmColimitCl_minimal (Set.iUnion₂_subset hb) b.property⟩
  sInf 𝒜 :=
    ⟨⋂₀ (Subtype.val '' 𝒜),
      isFrmColimitSaturated_sInter _ (by rintro _ ⟨s, _, rfl⟩; exact s.property)⟩
  isGLB_sInf _ :=
    ⟨fun s hs _ hw ↦ hw s.val ⟨s, hs, rfl⟩,
      fun _ hb _ hx _ ↦ by rintro ⟨_, hs, rfl⟩; exact hb hs hx⟩
  sup x y := ⟨frmColimitCl D (x.val ∪ y.val), isFrmColimitSaturated_frmColimitCl D _⟩
  le_sup_left _ _ := le_trans Set.subset_union_left (subset_frmColimitCl D _)
  le_sup_right _ _ := le_trans Set.subset_union_right (subset_frmColimitCl D _)
  sup_le _ _ z h₁ h₂ := frmColimitCl_minimal (Set.union_subset h₁ h₂) z.property
  inf x y :=
    ⟨x.val ∩ y.val, ⟨fun _ _ h hw ↦ ⟨x.property.mono_mem h hw.1, y.property.mono_mem h hw.2⟩,
        fun j w ↦ and_congr (x.property.top_mem j w) (y.property.top_mem j w),
        fun j a b w ↦ and_congr (x.property.inf_mem j a b w) (y.property.inf_mem j a b w),
        fun j A w hA ↦ ⟨x.property.sSup_mem j A w (fun a ha ↦ (hA a ha).1),
          y.property.sSup_mem j A w (fun a ha ↦ (hA a ha).2)⟩,
        fun f a w ↦ and_congr (x.property.map_mem f a w) (y.property.map_mem f a w)⟩⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂
  top := ⟨Set.univ, isFrmColimitSaturated_univ D⟩
  le_top _ := Set.subset_univ _
  bot := ⟨frmColimitCl D ∅, isFrmColimitSaturated_frmColimitCl D ∅⟩
  bot_le x := frmColimitCl_minimal (Set.empty_subset _) x.property

/-- If every concatenation $u \mathbin{+\!+} v$ with $u \in A$ and $v \in B$ belongs to a
saturated set $S \in \mathcal{C}(D)$, then $\mathrm{cl}_D(A) \cap \mathrm{cl}_D(B) \subseteq S$. -/
lemma inf_frmColimitCl_le_of_append_mem {D : J ⥤ Frm.{u}} {A B : Set (FrmColimitWord D)}
    {S : FrmColimitCarrier D} (hAB : ∀ u ∈ A, ∀ v ∈ B, (u ++ v) ∈ S.val) :
    frmColimitCl D A ∩ frmColimitCl D B ⊆ S.val := by
  rintro w ⟨hwA, hwB⟩
  exact (S.property.append_self_iff w).mp
    (S.property.append_mem_of_mem_frmColimitCl hAB hwA hwB)

/-- Frame structure on `FrmColimitCarrier D`. -/
instance instFrame : Order.Frame (FrmColimitCarrier D) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun T 𝒜 ↦ by
        have hle := inf_frmColimitCl_le_of_append_mem (D := D)
          (A := T.val) (B := ⋃ s ∈ 𝒜, s.val) (S := ⨆ s ∈ 𝒜, T ⊓ s) ?_
        · intro w ⟨hwT, hwB⟩
          exact hle ⟨by rwa [T.property.frmColimitCl_eq], hwB⟩
        · intro u hu v hv
          rcases Set.mem_iUnion₂.mp hv with ⟨s, hs, hvs⟩
          exact (le_iSup₂ (f := fun s (_ : s ∈ 𝒜) ↦ T ⊓ s) s hs)
            ⟨T.property.append_left v hu, s.property.append_right u hvs⟩ }

/-- Extensionality for elements of `FrmColimitCarrier D`. -/
@[ext]
lemma ext {D : J ⥤ Frm.{u}} {x y : FrmColimitCarrier D} (h : x.val = y.val) : x = y :=
  Subtype.ext h

/-- Order comparison in `FrmColimitCarrier D` is set inclusion of underlying word sets. -/
lemma le_def {D : J ⥤ Frm.{u}} (x y : FrmColimitCarrier D) : x ≤ y ↔ x.val ⊆ y.val := Iff.rfl

/-- Underlying word set of `⊤ : FrmColimitCarrier D` is `Set.univ`. -/
@[simp]
lemma val_top : (⊤ : FrmColimitCarrier D).val = Set.univ := rfl

/-- Underlying word set of `⊥ : FrmColimitCarrier D` is `frmColimitCl D ∅`. -/
@[simp]
lemma val_bot : (⊥ : FrmColimitCarrier D).val = frmColimitCl D ∅ := rfl

/-- Underlying word set of a binary join in `FrmColimitCarrier D` is the saturation closure of set
union. -/
@[simp, grind =]
lemma val_sup (x y : FrmColimitCarrier D) : (x ⊔ y).val = frmColimitCl D (x.val ∪ y.val) := rfl

/-- Underlying word set of a binary meet in `FrmColimitCarrier D` is set intersection. -/
@[simp, grind =]
lemma val_inf (x y : FrmColimitCarrier D) : (x ⊓ y).val = x.val ∩ y.val := rfl

/-- Underlying word set of a supremum in `FrmColimitCarrier D` is the saturation closure of the
union. -/
@[simp, grind =]
lemma val_sSup (𝒜 : Set (FrmColimitCarrier D)) :
    (sSup 𝒜).val = frmColimitCl D (⋃ s ∈ 𝒜, s.val) := rfl

/-- Underlying word set of an infimum in `FrmColimitCarrier D` is set intersection. -/
@[simp, grind =]
lemma val_sInf (𝒜 : Set (FrmColimitCarrier D)) : (sInf 𝒜).val = ⋂₀ (Subtype.val '' 𝒜) := rfl

/-- The principal saturated word set $\langle w \rangle_D = \mathrm{cl}_D(\{w\})$ generated by a
single formal word $w \in \mathcal{W}(D)$. -/
@[expose] def singleWordCarrier (w : FrmColimitWord D) : FrmColimitCarrier D :=
  ⟨frmColimitCl D {w}, isFrmColimitSaturated_frmColimitCl D {w}⟩

/-- Definitional equality for `singleWordCarrier`. -/
lemma singleWordCarrier_def (w : FrmColimitWord D) :
    singleWordCarrier D w = ⟨frmColimitCl D {w}, isFrmColimitSaturated_frmColimitCl D {w}⟩ := rfl

/-- Underlying word set of `singleWordCarrier D w`. -/
@[simp, grind =]
lemma val_singleWordCarrier (w : FrmColimitWord D) :
    (singleWordCarrier D w).val = frmColimitCl D {w} := rfl

/-- Every formal word `w` belongs to `singleWordCarrier D w`. -/
lemma mem_singleWordCarrier_self (w : FrmColimitWord D) :
    w ∈ (singleWordCarrier D w).val :=
  subset_frmColimitCl D {w} (Set.mem_singleton w)

/-- Order comparison `singleWordCarrier D w ≤ S` is equivalent to `w ∈ S.val`. -/
@[simp, grind =]
lemma singleWordCarrier_le_iff (w : FrmColimitWord D) (S : FrmColimitCarrier D) :
    singleWordCarrier D w ≤ S ↔ w ∈ S.val :=
  ⟨fun h ↦ h (mem_singleWordCarrier_self D w),
    fun hw ↦ frmColimitCl_minimal (Set.singleton_subset_iff.mpr hw) S.property⟩

/-- The saturated word set generated by the empty word `[]` is `⊤`. -/
@[simp, grind =]
lemma singleWordCarrier_nil : singleWordCarrier D [] = ⊤ :=
  le_antisymm le_top fun _ _ ↦
    (singleWordCarrier D []).property.mono_mem (by intro _ hp; cases hp)
      (mem_singleWordCarrier_self D [])

/-- Word concatenation maps to binary meet under `singleWordCarrier D`. -/
@[simp, grind =]
lemma singleWordCarrier_append (w₁ w₂ : FrmColimitWord D) :
    singleWordCarrier D (w₁ ++ w₂) = singleWordCarrier D w₁ ⊓ singleWordCarrier D w₂ := by
  refine le_antisymm (le_inf ?_ ?_) (inf_frmColimitCl_le_of_append_mem fun u hu v hv ↦ ?_)
  · rw [singleWordCarrier_le_iff]
    exact (singleWordCarrier D w₁).property.append_left w₂ (mem_singleWordCarrier_self D w₁)
  · rw [singleWordCarrier_le_iff]
    exact (singleWordCarrier D w₂).property.append_right w₁ (mem_singleWordCarrier_self D w₂)
  · rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv]
    exact mem_singleWordCarrier_self D (w₁ ++ w₂)

/-- Prepending a letter `p` corresponds to meeting with `singleWordCarrier D [p]`. -/
lemma singleWordCarrier_cons (p : Σ j : J, D.obj j) (w : FrmColimitWord D) :
    singleWordCarrier D (p :: w) = singleWordCarrier D [p] ⊓ singleWordCarrier D w :=
  singleWordCarrier_append D [p] w

/-- Every saturated word set is the join of the principal generators of its member words. -/
lemma eq_iSup_singleWordCarrier (S : FrmColimitCarrier D) :
    S = ⨆ w ∈ S.val, singleWordCarrier D w :=
  le_antisymm
    (fun w hw ↦ (le_iSup₂ (f := fun w (_ : w ∈ S.val) ↦ singleWordCarrier D w) w hw)
      (mem_singleWordCarrier_self D w))
    (iSup₂_le fun w hw ↦ (singleWordCarrier_le_iff D w S).mpr hw)

private lemma singleWordCarrier_singleton_mono {j : J} {a b : D.obj j} (hab : a ≤ b) :
    singleWordCarrier D [⟨j, a⟩] ≤ singleWordCarrier D [⟨j, b⟩] :=
  (singleWordCarrier_le_iff D _ _).mpr <|
    (singleWordCarrier D [⟨j, b⟩]).property.le_mem hab (mem_singleWordCarrier_self D [⟨j, b⟩])

/-- The $j$-th cocone injection frame homomorphism $\iota_j : D(j) \to \mathcal{C}(D)$. -/
@[expose] def injHom (j : J) : FrameHom (D.obj j) (FrmColimitCarrier D) where
  toFun a := singleWordCarrier D [⟨j, a⟩]
  map_inf' a b := by
    refine le_antisymm
      (le_inf (singleWordCarrier_singleton_mono D inf_le_left)
        (singleWordCarrier_singleton_mono D inf_le_right)) ?_
    rw [← singleWordCarrier_cons, singleWordCarrier_le_iff]
    exact ((singleWordCarrier D [⟨j, a ⊓ b⟩]).property.inf_mem j a b []).mp
      (mem_singleWordCarrier_self D [⟨j, a ⊓ b⟩])
  map_top' := by
    refine le_antisymm le_top ?_
    rw [← singleWordCarrier_nil D, singleWordCarrier_le_iff]
    exact ((singleWordCarrier D [⟨j, ⊤⟩]).property.top_mem j []).mp
      (mem_singleWordCarrier_self D [⟨j, ⊤⟩])
  map_sSup' A := by
    refine le_antisymm ?_ (sSup_le ?_)
    · rw [singleWordCarrier_le_iff]
      refine (sSup ((fun a ↦ singleWordCarrier D [⟨j, a⟩]) '' A)).property.sSup_mem j A []
        fun a ha ↦ (singleWordCarrier_le_iff D _ _).mp (le_sSup (Set.mem_image_of_mem _ ha))
    · rintro _ ⟨a, ha, rfl⟩
      exact singleWordCarrier_singleton_mono D (le_sSup ha)

/-- Underlying function of `injHom D j`. -/
lemma injHom_def (j : J) :
    ⇑(injHom D j) = fun a ↦ singleWordCarrier D [⟨j, a⟩] := rfl

/-- Applying `injHom D j` to `a : D.obj j` sends `a` to `singleWordCarrier D [⟨j, a⟩]`. -/
@[simp, grind =]
lemma injHom_apply (j : J) (a : D.obj j) : injHom D j a = singleWordCarrier D [⟨j, a⟩] := rfl

end FrmColimitCarrier

/-- The explicit colimit cocone of a diagram $D : \mathcal{J} \to \mathbf{Frm}$ with nadir
`Frm.of (FrmColimitCarrier D)`. -/
@[expose, simps]
def frmColimitCocone (D : J ⥤ Frm.{u}) : Cocone D where
  pt := Frm.of (FrmColimitCarrier D)
  ι :=
    { app := fun j ↦ Frm.ofHom (FrmColimitCarrier.injHom D j)
      naturality := fun j k f ↦
        Frm.hom_ext (FrameHom.ext fun a ↦ le_antisymm
          ((FrmColimitCarrier.singleWordCarrier_le_iff D _ _).mpr
            (((FrmColimitCarrier.injHom D j a).property.map_mem f a []).mpr
              (FrmColimitCarrier.mem_singleWordCarrier_self D [⟨j, a⟩])))
          ((FrmColimitCarrier.singleWordCarrier_le_iff D _ _).mpr
            (((FrmColimitCarrier.injHom D k ((D.map f).hom a)).property.map_mem f a []).mp
              (FrmColimitCarrier.mem_singleWordCarrier_self D [⟨k, (D.map f).hom a⟩])))) }

/-- Recursive evaluation $\mathrm{eval}_c : \mathcal{W}(D) \to M$ of a formal word in the nadir
$M$ (`c.pt`) of a cocone `c` of $D : \mathcal{J} \to \mathbf{Frm}$. -/
@[expose] def evalFrmColimitWord {D : J ⥤ Frm.{u}} (c : Cocone D) : FrmColimitWord D → c.pt
  | [] => ⊤
  | p :: w => (c.ι.app p.1).hom p.2 ⊓ evalFrmColimitWord c w

/-- Evaluating the empty word in a cocone yields `⊤`. -/
@[simp, grind =]
lemma evalFrmColimitWord_nil {D : J ⥤ Frm.{u}} (c : Cocone D) :
    evalFrmColimitWord c [] = ⊤ := rfl

/-- Evaluating a non-empty word `p :: w` meets the head evaluation with the tail evaluation. -/
@[simp, grind =]
lemma evalFrmColimitWord_cons {D : J ⥤ Frm.{u}} (c : Cocone D)
    (p : Σ j : J, D.obj j) (w : FrmColimitWord D) :
    evalFrmColimitWord c (p :: w) = (c.ι.app p.1).hom p.2 ⊓ evalFrmColimitWord c w := rfl

/-- Evaluating a word starting with `⟨j, a⟩` meets `(c.ι.app j).hom a` with the tail evaluation. -/
lemma evalFrmColimitWord_cons_mk {D : J ⥤ Frm.{u}} (c : Cocone D)
    (j : J) (a : D.obj j) (w : FrmColimitWord D) :
    evalFrmColimitWord c (⟨j, a⟩ :: w) = (c.ι.app j).hom a ⊓ evalFrmColimitWord c w := rfl

/-- `evalFrmColimitWord c` sends word concatenation to binary meet. -/
@[simp, grind =]
lemma evalFrmColimitWord_append {D : J ⥤ Frm.{u}} (c : Cocone D) (w₁ w₂ : FrmColimitWord D) :
    evalFrmColimitWord c (w₁ ++ w₂) = evalFrmColimitWord c w₁ ⊓ evalFrmColimitWord c w₂ := by
  induction w₁ with
  | nil => simp
  | cons p u ih => simp only [List.cons_append, evalFrmColimitWord_cons, ih, inf_assoc]

/-- For any element `m` in the nadir of a cocone `c`, the sublevel word set
$E_c(m) = \{w \in \mathcal{W}(D) \mid \mathrm{eval}_c(w) \le m\}$ is saturated. -/
lemma isFrmColimitSaturated_evalFrmColimitWord_le {D : J ⥤ Frm.{u}} (c : Cocone D) (m : c.pt) :
    IsFrmColimitSaturated D { w : FrmColimitWord D | evalFrmColimitWord c w ≤ m } := by
  have hmem : ∀ {p : Σ j : J, D.obj j} {w : FrmColimitWord D},
      p ∈ w → evalFrmColimitWord c w ≤ (c.ι.app p.1).hom p.2 := by
    intro p w hp
    induction w with
    | nil => cases hp
    | cons q u ih =>
      rcases List.mem_cons.mp hp with rfl | hpu
      · exact inf_le_left
      · exact le_trans inf_le_right (ih hpu)
  have hmono : ∀ {w₁ w₂ : FrmColimitWord D},
      (∀ p ∈ w₁, p ∈ w₂) → evalFrmColimitWord c w₂ ≤ evalFrmColimitWord c w₁ := by
    intro w₁ w₂ h
    induction w₁ with
    | nil => exact le_top
    | cons p u ih =>
      exact le_inf (hmem (h p List.mem_cons_self))
        (ih fun q hq ↦ h q (List.mem_cons_of_mem p hq))
  refine ⟨fun w₁ w₂ h hw₁ ↦ le_trans (hmono h) hw₁,
    fun j w ↦ ?_, fun j a b w ↦ ?_, fun j A w hA ↦ ?_, fun {j k} f a w ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, evalFrmColimitWord_cons_mk, map_top, top_inf_eq]
  · simp only [Set.mem_ofPred_eq, evalFrmColimitWord_cons_mk, map_inf, inf_assoc]
  · simp only [Set.mem_ofPred_eq, evalFrmColimitWord_cons_mk, map_sSup, sSup_image, iSup_inf_eq]
    exact iSup₂_le hA
  · have hfg : (c.ι.app k).hom ((D.map f).hom a) = (c.ι.app j).hom a :=
      congr_arg (fun g : D.obj j ⟶ c.pt ↦ g.hom a) (c.w f)
    simp only [Set.mem_ofPred_eq, evalFrmColimitWord_cons_mk, hfg]

/-- Cocone-descent frame homomorphism $\Phi_c : \mathcal{C}(D) \to M$ into `c.pt` sending
$S \mapsto \bigvee_{w \in S} \mathrm{eval}_c(w)$. -/
@[expose] def frmCoconeDescHom {D : J ⥤ Frm.{u}} (c : Cocone D) :
    FrameHom (FrmColimitCarrier D) c.pt where
  toFun S := ⨆ w ∈ S.val, evalFrmColimitWord c w
  map_inf' S₁ S₂ := by
    refine le_antisymm (le_inf ?_ ?_) ?_
    · refine iSup₂_le fun w hw ↦ ?_
      rw [FrmColimitCarrier.val_inf] at hw
      exact le_iSup₂_of_le w hw.1 le_rfl
    · refine iSup₂_le fun w hw ↦ ?_
      rw [FrmColimitCarrier.val_inf] at hw
      exact le_iSup₂_of_le w hw.2 le_rfl
    · rw [iSup₂_inf_eq]
      refine iSup₂_le fun w₁ hw₁ ↦ ?_
      rw [inf_iSup₂_eq]
      refine iSup₂_le fun w₂ hw₂ ↦ ?_
      rw [← evalFrmColimitWord_append]
      exact le_iSup₂_of_le (w₁ ++ w₂)
        ⟨S₁.property.append_left w₂ hw₁, S₂.property.append_right w₁ hw₂⟩ le_rfl
  map_top' := le_antisymm le_top (le_iSup₂_of_le [] (Set.mem_univ []) le_rfl)
  map_sSup' 𝒜 := by
    refine le_antisymm (iSup₂_le fun w hw ↦ ?_) (sSup_le ?_)
    · have hle : sSup 𝒜 ≤
          (⟨{ u : FrmColimitWord D | evalFrmColimitWord c u ≤
              sSup ((fun S : FrmColimitCarrier D ↦ ⨆ u ∈ S.val, evalFrmColimitWord c u) '' 𝒜) },
            isFrmColimitSaturated_evalFrmColimitWord_le c _⟩ : FrmColimitCarrier D) :=
        sSup_le fun S hS u hu ↦ le_trans
          (le_iSup₂ (f := fun v (_ : v ∈ S.val) ↦ evalFrmColimitWord c v) u hu)
          (le_sSup (Set.mem_image_of_mem _ hS))
      exact hle hw
    · rintro _ ⟨S, hS, rfl⟩
      exact iSup₂_le fun w hw ↦ le_iSup₂_of_le w (le_sSup hS hw) le_rfl

/-- Underlying function of `frmCoconeDescHom c`. -/
lemma frmCoconeDescHom_def {D : J ⥤ Frm.{u}} (c : Cocone D) :
    ⇑(frmCoconeDescHom c) = fun S ↦ ⨆ w ∈ S.val, evalFrmColimitWord c w := rfl

/-- Definitional formula for `frmCoconeDescHom c S` as a supremum over words in `S.val`. -/
@[grind =]
lemma frmCoconeDescHom_apply {D : J ⥤ Frm.{u}} (c : Cocone D) (S : FrmColimitCarrier D) :
    frmCoconeDescHom c S = ⨆ w ∈ S.val, evalFrmColimitWord c w := rfl

/-- Adjunction characterization for `frmCoconeDescHom c`: `frmCoconeDescHom c S ≤ m` holds if and
only if every word in `S` evaluates below `m`. -/
lemma frmCoconeDescHom_le_iff {D : J ⥤ Frm.{u}} (c : Cocone D) (S : FrmColimitCarrier D)
    (m : c.pt) :
    frmCoconeDescHom c S ≤ m ↔ ∀ w ∈ S.val, evalFrmColimitWord c w ≤ m :=
  iSup₂_le_iff

/-- `frmCoconeDescHom c` evaluates `singleWordCarrier D w` to `evalFrmColimitWord c w`. -/
@[simp, grind =]
lemma frmCoconeDescHom_singleWordCarrier {D : J ⥤ Frm.{u}} (c : Cocone D) (w : FrmColimitWord D) :
    frmCoconeDescHom c (FrmColimitCarrier.singleWordCarrier D w) = evalFrmColimitWord c w :=
  le_antisymm
    (iSup₂_le fun _ hu ↦
      frmColimitCl_minimal
        (S := { v : FrmColimitWord D | evalFrmColimitWord c v ≤ evalFrmColimitWord c w })
        (Set.singleton_subset_iff.mpr le_rfl)
        (isFrmColimitSaturated_evalFrmColimitWord_le c _) hu)
    (le_iSup₂_of_le w (FrmColimitCarrier.mem_singleWordCarrier_self D w) le_rfl)

/-- `frmColimitCocone D` is a colimit cocone of $D : \mathcal{J} \to \mathbf{Frm}$. -/
@[expose] def isColimitFrmColimitCocone (D : J ⥤ Frm.{u}) : IsColimit (frmColimitCocone D) where
  desc c := Frm.ofHom (frmCoconeDescHom c)
  fac c j := Frm.hom_ext (FrameHom.ext fun a ↦
    (frmCoconeDescHom_singleWordCarrier c [⟨j, a⟩]).trans (inf_top_eq _))
  uniq c m hm := Frm.hom_ext (FrameHom.ext fun S ↦ by
    let f : FrameHom (FrmColimitCarrier D) c.pt := m.hom
    have hm' : ∀ (j : J) (a : D.obj j),
        f (FrmColimitCarrier.singleWordCarrier D [⟨j, a⟩]) = (c.ι.app j).hom a :=
      fun j a ↦ congr_arg (fun g : D.obj j ⟶ c.pt ↦ g.hom a) (hm j)
    have hword : ∀ w : FrmColimitWord D,
        f (FrmColimitCarrier.singleWordCarrier D w) = evalFrmColimitWord c w := by
      intro w
      induction w with
      | nil => rw [FrmColimitCarrier.singleWordCarrier_nil, map_top, evalFrmColimitWord_nil]
      | cons p u ih =>
        rw [FrmColimitCarrier.singleWordCarrier_cons, map_inf, ih, evalFrmColimitWord_cons,
          hm' p.1 p.2]
    calc f S
        = f (⨆ w ∈ S.val, FrmColimitCarrier.singleWordCarrier D w) :=
          congr_arg f (FrmColimitCarrier.eq_iSup_singleWordCarrier D S)
      _ = ⨆ w ∈ S.val, f (FrmColimitCarrier.singleWordCarrier D w) := map_iSup₂ f _
      _ = ⨆ w ∈ S.val, evalFrmColimitWord c w :=
        iSup_congr fun w ↦ iSup_congr fun _ ↦ hword w)

/-- The descended morphism of `isColimitFrmColimitCocone D` on a cocone `c` is
`Frm.ofHom (frmCoconeDescHom c)`. -/
@[simp, grind =]
lemma isColimitFrmColimitCocone_desc (D : J ⥤ Frm.{u}) (c : Cocone D) :
    (isColimitFrmColimitCocone D).desc c = Frm.ofHom (frmCoconeDescHom c) := rfl

end Diagram

/-- The category `Frm` ($\mathbf{Frm}$) of frames has colimits of shape $\mathcal{J}$ for every
small category $\mathcal{J}$. -/
instance instHasColimitsOfShape (J : Type u) [Category.{v} J] : HasColimitsOfShape J Frm.{u} where
  has_colimit D := ⟨⟨⟨frmColimitCocone D, isColimitFrmColimitCocone D⟩⟩⟩

/-- The category `Frm` ($\mathbf{Frm}$) of frames has all small colimits. -/
instance instHasColimits : HasColimits Frm.{u} where
  has_colimits_of_shape J _ := instHasColimitsOfShape J

/-- For the constant diagram on the discrete category $\mathbb{N}$ taking value the power-set frame
$\mathcal{P}(\mathbb{N})$, there exists a saturated set of formal words. -/
theorem exists_isFrmColimitSaturated :
    ∃ S : Set (FrmColimitWord
      ((Functor.const (Discrete (ULift.{u} ℕ))).obj (Frm.of (Set (ULift.{u} ℕ))))),
      IsFrmColimitSaturated
        ((Functor.const (Discrete (ULift.{u} ℕ))).obj (Frm.of (Set (ULift.{u} ℕ)))) S :=
  ⟨frmColimitCl _ ∅, isFrmColimitSaturated_frmColimitCl _ ∅⟩

/-- For the constant diagram on the discrete category $\mathbb{N}$ taking value the power-set frame
$\mathcal{P}(\mathbb{N})$, there exists a set of formal words that is not saturated. -/
theorem exists_not_isFrmColimitSaturated :
    ∃ S : Set (FrmColimitWord
      ((Functor.const (Discrete (ULift.{u} ℕ))).obj (Frm.of (Set (ULift.{u} ℕ))))),
      ¬ IsFrmColimitSaturated
        ((Functor.const (Discrete (ULift.{u} ℕ))).obj (Frm.of (Set (ULift.{u} ℕ)))) S :=
  ⟨{[]}, fun h ↦ by cases Set.mem_singleton_iff.mp ((h.top_mem ⟨ULift.up 0⟩ []).mpr rfl)⟩

end Frm

namespace Locale

/-- The category `Locale` ($\mathbf{Loc} = \mathbf{Frm}^{\mathrm{op}}$) of locales has limits of
shape $\mathcal{J}$ for every small category $\mathcal{J}$. -/
instance instHasLimitsOfShape (J : Type u) [Category.{v} J] : HasLimitsOfShape J Locale.{u} :=
  show HasLimitsOfShape J Frm.{u}ᵒᵖ from hasLimitsOfShape_op_of_hasColimitsOfShape

/-- The category `Locale` ($\mathbf{Loc} = \mathbf{Frm}^{\mathrm{op}}$) of locales has all small
limits. -/
instance instHasLimits : HasLimits Locale.{u} :=
  show HasLimits Frm.{u}ᵒᵖ from inferInstance

end Locale
