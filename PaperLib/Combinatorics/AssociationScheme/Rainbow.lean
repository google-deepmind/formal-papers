module

public import PaperLib.Combinatorics.AssociationScheme.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Reindex

import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Rainbows and Rainbow Algebras

Relational and linear-algebraic theory of finite rainbows and rainbow algebras over a field:
1. Binary relations (`relNbhd`, `relTranspose`, `relComp`, `diagRel`, `fullDiagRel`),
   regularity (`IsRegularRel`, `relValency`), thinness (`IsThinRel`), and permutation graphs.
2. Rainbows (`IsRelRainbow`, `relAt`, `rainbowRank`, symmetry/homogeneity/regularity/thinness,
   discrete and trivial rainbows) and field-general `{0, 1}`-matrix partition lemmas.
3. `RainbowAlgebra` over `[Field F]`, `pairSetoid`, `relSet`, Hadamard interpolation,
   `rainbowAlgebra`, and the standard-basis bijection `rainbowEquiv`.

## Main declarations

* `relNbhd`, `relTranspose`, `relComp`, `diagRel`, `fullDiagRel`, `IsRegularRel`, `relValency`,
  `IsThinRel`, `IsThinRel.existsUnique_perm_of_isRegularRel`.
* `IsRelRainbow`, `relAt`, `rainbowRank`, `IsSymmetricRelRainbow`, `IsHomogeneousRelRainbow`,
  `IsRegularRelRainbow`, `IsThinRelRainbow`, `discreteRelRainbow`, `IsDiscreteRelRainbow`,
  `trivialRelRainbow`, `IsTrivialRelRainbow`.
* `RainbowAlgebra`, `RainbowAlgebra.relSet`, `rainbowAlgebra`, `rainbowEquiv`.

## References

* Mikhail Muzychuk, Christian Pech, Andrew Woldar, *Classification of thin Jordan schemes*,
  arXiv:2509.04068 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix
namespace AssociationScheme

/-! ### Section 1: Binary Relations, Operations, Regularity, and Thinness -/

section RelationOps
universe u
variable {X : Type u}

/-- The out-neighborhood $x s = \{y \in X \mid (x, y) \in s\}$ of $x$ under relation $s$. -/
@[expose] def relNbhd (s : Set (X × X)) (x : X) : Set X := {y : X | (x, y) ∈ s}

lemma relNbhd_def (s : Set (X × X)) (x : X) : relNbhd s x = {y : X | (x, y) ∈ s} := rfl

@[simp, grind =] lemma mem_relNbhd_iff {s : Set (X × X)} {x y : X} :
    y ∈ relNbhd s x ↔ (x, y) ∈ s := Iff.rfl

/-- The converse (transpose) relation $s^{\mathsf{T}} = \{(x, y) \mid (y, x) \in s\}$. -/
@[expose] def relTranspose (s : Set (X × X)) : Set (X × X) := Prod.swap ⁻¹' s

lemma relTranspose_def (s : Set (X × X)) : relTranspose s = Prod.swap ⁻¹' s := rfl

@[simp, grind =] lemma mem_relTranspose_iff {s : Set (X × X)} {x y : X} :
    (x, y) ∈ relTranspose s ↔ (y, x) ∈ s := Iff.rfl

@[simp] lemma relTranspose_relTranspose (s : Set (X × X)) :
    relTranspose (relTranspose s) = s := by ext ⟨x, y⟩; rfl

lemma relTranspose_involutive : Function.Involutive (relTranspose (X := X)) :=
  relTranspose_relTranspose

@[simp] lemma relTranspose_empty : relTranspose (∅ : Set (X × X)) = ∅ := rfl

@[simp] lemma relTranspose_univ : relTranspose (Set.univ : Set (X × X)) = Set.univ := rfl

lemma transpose_relAdjMatrix_eq (R : Type*) [Zero R] [One R] (s : Set (X × X)) :
    (relAdjMatrix R s)ᵀ = relAdjMatrix R (relTranspose s) := rfl

/-- Relative composition $s \cdot r = \{(x, y) \mid \exists z, (x, z) \in s \wedge (z, y) \in r\}$.
-/
@[expose] def relComp (s r : Set (X × X)) : Set (X × X) :=
  {p : X × X | ∃ z, (p.1, z) ∈ s ∧ (z, p.2) ∈ r}

lemma relComp_def (s r : Set (X × X)) :
    relComp s r = {p : X × X | ∃ z, (p.1, z) ∈ s ∧ (z, p.2) ∈ r} := rfl

@[simp, grind =] lemma mem_relComp_iff {s r : Set (X × X)} {x y : X} :
    (x, y) ∈ relComp s r ↔ ∃ z, (x, z) ∈ s ∧ (z, y) ∈ r := Iff.rfl

lemma relComp_assoc (s r t : Set (X × X)) :
    relComp (relComp s r) t = relComp s (relComp r t) := by
  ext ⟨x, y⟩; exact ⟨fun ⟨w, ⟨z, h1, h2⟩, h3⟩ ↦ ⟨z, h1, w, h2, h3⟩,
    fun ⟨z, h1, w, h2, h3⟩ ↦ ⟨w, ⟨z, h1, h2⟩, h3⟩⟩

lemma relTranspose_relComp (s r : Set (X × X)) :
    relTranspose (relComp s r) = relComp (relTranspose r) (relTranspose s) := by
  ext ⟨x, y⟩; exact ⟨fun ⟨z, h1, h2⟩ ↦ ⟨z, h2, h1⟩, fun ⟨z, h1, h2⟩ ↦ ⟨z, h2, h1⟩⟩

/-- The diagonal relation $1_\Delta = \{(x, x) \mid x \in \Delta\}$ supported on $\Delta$. -/
@[expose] def diagRel (Δ : Set X) : Set (X × X) := {p : X × X | p.1 = p.2 ∧ p.1 ∈ Δ}

lemma diagRel_def (Δ : Set X) : diagRel Δ = {p : X × X | p.1 = p.2 ∧ p.1 ∈ Δ} := rfl

@[simp, grind =] lemma mem_diagRel_iff {Δ : Set X} {x y : X} :
    (x, y) ∈ diagRel Δ ↔ x = y ∧ x ∈ Δ := Iff.rfl

@[simp] lemma relTranspose_diagRel (Δ : Set X) : relTranspose (diagRel Δ) = diagRel Δ := by
  ext ⟨x, y⟩; simp only [mem_relTranspose_iff, mem_diagRel_iff]
  exact ⟨fun ⟨h, hy⟩ ↦ ⟨h.symm, h ▸ hy⟩, fun ⟨h, hx⟩ ↦ ⟨h.symm, h.symm ▸ hx⟩⟩

/-- The full diagonal relation $1_X = \{(x, x) \mid x \in X\}$. -/
@[expose] def fullDiagRel (X : Type*) : Set (X × X) := diagRel (Set.univ : Set X)

lemma fullDiagRel_def (X : Type*) : fullDiagRel X = diagRel (Set.univ : Set X) := rfl

@[simp, grind =] lemma mem_fullDiagRel_iff {x y : X} : (x, y) ∈ fullDiagRel X ↔ x = y := by
  simp [fullDiagRel_def]

@[simp] lemma relTranspose_fullDiagRel (X : Type*) :
    relTranspose (fullDiagRel X) = fullDiagRel X := relTranspose_diagRel Set.univ

@[simp] lemma relComp_fullDiagRel (s : Set (X × X)) : relComp s (fullDiagRel X) = s := by
  ext ⟨x, y⟩; simp

@[simp] lemma fullDiagRel_relComp (s : Set (X × X)) : relComp (fullDiagRel X) s = s := by
  ext ⟨x, y⟩; simp

@[simp] lemma relAdjMatrix_fullDiagRel (R : Type*) [Zero R] [One R] [DecidableEq X] :
    relAdjMatrix R (fullDiagRel X) = 1 := Matrix.ext fun x y ↦ by
  by_cases h : x = y <;> simp [Matrix.one_apply, h]
end RelationOps

section RegularAndThin
universe u
variable {X : Type u} {s : Set (X × X)}

/-- A relation $s \subseteq X \times X$ is *regular* if $(x s).\mathrm{ncard}$ is constant. -/
@[expose] def IsRegularRel (s : Set (X × X)) : Prop := ∃ n : ℕ, ∀ x : X, (relNbhd s x).ncard = n

lemma isRegularRel_def (s : Set (X × X)) :
    IsRegularRel s = (∃ n : ℕ, ∀ x : X, (relNbhd s x).ncard = n) := rfl

@[simp, grind =] lemma isRegularRel_iff {s : Set (X × X)} :
    IsRegularRel s ↔ ∃ n : ℕ, ∀ x : X, (relNbhd s x).ncard = n := Iff.rfl

/-- Canonical valency of a relation: $(x s).\mathrm{ncard}$ at a point if $X$ is nonempty,
and $0$ otherwise. -/
@[expose] noncomputable def relValency (s : Set (X × X)) : ℕ :=
  @dite _ (Nonempty X) (Classical.propDecidable _)
    (fun h ↦ (relNbhd s (Classical.choice h)).ncard) (fun _ ↦ 0)

lemma relValency_def (s : Set (X × X)) :
    relValency s = @dite _ (Nonempty X) (Classical.propDecidable _)
      (fun h ↦ (relNbhd s (Classical.choice h)).ncard) (fun _ ↦ 0) := rfl

lemma IsRegularRel.ncard_relNbhd_eq (hs : IsRegularRel s) (x : X) :
    (relNbhd s x).ncard = relValency s := by
  obtain ⟨n, hn⟩ := hs; rw [relValency_def]; split_ifs with hne
  · exact (hn x).trans (hn _).symm
  · exact False.elim (hne ⟨x⟩)

/-- Cardinality of the filtered neighborhood `{y | (x, y) ∈ s}` equals `(relNbhd s x).ncard`. -/
lemma card_filter_eq_ncard_relNbhd [Fintype X] (s : Set (X × X)) (x : X)
    [DecidablePred fun y ↦ (x, y) ∈ s] :
    (Finset.univ.filter fun y ↦ (x, y) ∈ s).card = (relNbhd s x).ncard := by
  rw [← Set.ncard_coe_finset]; congr 1; ext y; simp

lemma isRegularRel_iff_finset_card [Fintype X] [∀ x : X, DecidablePred fun y ↦ (x, y) ∈ s] :
    IsRegularRel s ↔ ∃ n : ℕ, ∀ x : X, (Finset.univ.filter fun y ↦ (x, y) ∈ s).card = n :=
  exists_congr fun _ ↦ forall_congr' fun x ↦ by rw [card_filter_eq_ncard_relNbhd]

lemma IsRegularRel.card_relNbhd_eq [Fintype X] (hs : IsRegularRel s) (x : X)
    [DecidablePred fun y ↦ (x, y) ∈ s] :
    (Finset.univ.filter fun y ↦ (x, y) ∈ s).card = relValency s := by
  rw [card_filter_eq_ncard_relNbhd, hs.ncard_relNbhd_eq x]

lemma isRegularRel_empty : IsRegularRel (∅ : Set (X × X)) := ⟨0, fun x ↦ by simp [relNbhd_def]⟩

lemma isRegularRel_fullDiagRel : IsRegularRel (fullDiagRel X) := ⟨1, fun x ↦ by
  rw [show relNbhd (fullDiagRel X) x = {x} from by ext y; simp [eq_comm], Set.ncard_singleton]⟩

@[simp] lemma relValency_fullDiagRel [Nonempty X] : relValency (fullDiagRel X) = 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [← isRegularRel_fullDiagRel.ncard_relNbhd_eq x,
    show relNbhd (fullDiagRel X) x = {x} from by ext y; simp [eq_comm], Set.ncard_singleton]

lemma IsRegularRel.relValency_pos [Finite X] (hs : IsRegularRel s) (hne : s.Nonempty) :
    0 < relValency s := by
  obtain ⟨⟨x, _⟩, hxy⟩ := hne; rw [← hs.ncard_relNbhd_eq x]
  exact Nat.pos_of_ne_zero (Set.ncard_ne_zero_of_mem hxy)

lemma relValency_relTranspose_eq [Finite X] (hs : IsRegularRel s)
    (hst : IsRegularRel (relTranspose s)) : relValency (relTranspose s) = relValency s := by
  cases nonempty_fintype X; classical
  by_cases hne : Nonempty X
  · have hsum : ∑ x : X, (Finset.univ.filter fun y : X ↦ (x, y) ∈ relTranspose s).card =
        ∑ x : X, (Finset.univ.filter fun y : X ↦ (x, y) ∈ s).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; rfl
    simp_rw [hst.card_relNbhd_eq, hs.card_relNbhd_eq, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at hsum
    exact Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.mpr hne) hsum
  · rw [relValency_def, relValency_def]; split_ifs; rfl

/-- A binary relation $s \subseteq X \times X$ is *thin* if every $x \in X$ has at most one
out-neighbor and at most one in-neighbor in $s$. -/
@[expose] def IsThinRel (s : Set (X × X)) : Prop :=
  ∀ x : X, (relNbhd s x).Subsingleton ∧ (relNbhd (relTranspose s) x).Subsingleton

lemma isThinRel_def (s : Set (X × X)) : IsThinRel s =
    (∀ x : X, (relNbhd s x).Subsingleton ∧ (relNbhd (relTranspose s) x).Subsingleton) := rfl

@[simp, grind =] lemma isThinRel_iff {s : Set (X × X)} : IsThinRel s ↔
    ∀ x : X, (relNbhd s x).Subsingleton ∧ (relNbhd (relTranspose s) x).Subsingleton := Iff.rfl

lemma isThinRel_iff_ncard_le_one [Finite X] :
    IsThinRel s ↔ ∀ x : X, (relNbhd s x).ncard ≤ 1 ∧ (relNbhd (relTranspose s) x).ncard ≤ 1 :=
  forall_congr' fun _ ↦ and_congr Set.ncard_le_one_iff_subsingleton.symm
    Set.ncard_le_one_iff_subsingleton.symm

lemma IsThinRel.relTranspose (ht : IsThinRel s) : IsThinRel (relTranspose s) := fun x ↦ by
  rw [relTranspose_relTranspose]; exact ⟨(ht x).2, (ht x).1⟩

lemma IsRegularRel.relValency_eq_one_of_isThinRel (hs : IsRegularRel s) (ht : IsThinRel s)
    (hne : s.Nonempty) : relValency s = 1 := by
  obtain ⟨⟨x, _⟩, hxy⟩ := hne
  rw [← hs.ncard_relNbhd_eq x, (ht x).1.eq_singleton_of_mem hxy, Set.ncard_singleton]

private lemma unique_mem_of_ncard_eq_one {α : Type*} {t : Set α} (ht : t.ncard = 1) :
    ∃! a : α, a ∈ t := by
  obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp ht; exact ⟨a, rfl, fun _ h ↦ h⟩

private lemma existsUnique_perm_of_bij_rel
    (hout : ∀ x : X, ∃! y : X, (x, y) ∈ s) (hin : ∀ y : X, ∃! x : X, (x, y) ∈ s) :
    ∃! σ : Equiv.Perm X, s = {p : X × X | σ p.1 = p.2} := by
  choose f hf using fun x ↦ (hout x).exists
  have hfinj : Function.Injective f := fun x₁ x₂ heq ↦ (hin (f x₂)).unique (heq ▸ hf x₁) (hf x₂)
  have hfsurj : Function.Surjective f := fun y ↦
    let ⟨x, hx⟩ := (hin y).exists; ⟨x, (hout x).unique (hf x) hx⟩
  refine ⟨Equiv.ofBijective f ⟨hfinj, hfsurj⟩, ?_, fun τ hτ ↦ Equiv.ext fun x ↦ ?_⟩
  · ext ⟨x, y⟩; exact ⟨fun hxy ↦ (hout x).unique (hf x) hxy, fun hσ ↦ (show f x = y from hσ) ▸ hf x⟩
  · exact (hout x).unique (hτ.symm ▸ (rfl : (x, τ x) ∈ {p : X × X | τ p.1 = p.2})) (hf x)

/-- On a finite set, a nonempty regular thin relation is the graph of a unique permutation. -/
theorem IsThinRel.existsUnique_perm_of_isRegularRel [Finite X] (hs : IsRegularRel s)
    (ht : IsThinRel s) (hne : s.Nonempty) :
    ∃! σ : Equiv.Perm X, s = {p : X × X | σ p.1 = p.2} := by
  have hout : ∀ x : X, ∃! y : X, (x, y) ∈ s := fun x ↦ unique_mem_of_ncard_eq_one
    ((hs.ncard_relNbhd_eq x).trans (hs.relValency_eq_one_of_isThinRel ht hne))
  choose f hf using fun x ↦ (hout x).exists
  have hf_inj : Function.Injective f := fun x₁ x₂ heq ↦ (ht (f x₂)).2 (heq ▸ hf x₁) (hf x₂)
  exact existsUnique_perm_of_bij_rel hout fun y ↦
    let ⟨x, hx⟩ := Finite.injective_iff_surjective.mp hf_inj y
    ⟨x, hx ▸ hf x, fun x' hx' ↦ (ht y).2 hx' (hx ▸ hf x)⟩

/-- On a finite set, a relation regular of valency `1` alongside its transpose is the graph of a
unique permutation. -/
theorem existsUnique_perm_of_isRegularRel_valency_one [Finite X] (hs : IsRegularRel s)
    (hst : IsRegularRel (relTranspose s)) (h1 : relValency s = 1) :
    ∃! σ : Equiv.Perm X, s = {p : X × X | σ p.1 = p.2} :=
  existsUnique_perm_of_bij_rel
    (fun x ↦ unique_mem_of_ncard_eq_one ((hs.ncard_relNbhd_eq x).trans h1))
    (fun y ↦ unique_mem_of_ncard_eq_one
      ((hst.ncard_relNbhd_eq y).trans ((relValency_relTranspose_eq hs hst).trans h1)))

@[simp] lemma relAdjMatrix_graph_perm [DecidableEq X] (R : Type*) [Zero R] [One R]
    (σ : Equiv.Perm X) : relAdjMatrix R {p : X × X | σ p.1 = p.2} = σ.permMatrix R := by
  ext x y; by_cases h : σ x = y <;>
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, h]
end RegularAndThin

/-! ### Section 2: Rainbows and Field-General Partition Matrices -/

section RainbowDefs
universe u
variable {X : Type u} {S : Set (Set (X × X))}

/-- A set $S$ of binary relations on $X$ is a *rainbow* if its elements are nonempty, partition
$X \times X$, partition $1_X$ via a subset $D \subseteq S$, and are closed under transposition. -/
@[expose] def IsRelRainbow (S : Set (Set (X × X))) : Prop :=
  (∀ s ∈ S, s.Nonempty) ∧ (∀ x y : X, ∃! s ∈ S, (x, y) ∈ s) ∧
  (∃ D ⊆ S, ⋃₀ D = fullDiagRel X) ∧ (∀ s ∈ S, relTranspose s ∈ S)

lemma isRelRainbow_def (S : Set (Set (X × X))) : IsRelRainbow S =
    ((∀ s ∈ S, s.Nonempty) ∧ (∀ x y : X, ∃! s ∈ S, (x, y) ∈ s) ∧
    (∃ D ⊆ S, ⋃₀ D = fullDiagRel X) ∧ (∀ s ∈ S, relTranspose s ∈ S)) := rfl

@[simp, grind =] lemma isRelRainbow_iff {S : Set (Set (X × X))} :
    IsRelRainbow S ↔ (∀ s ∈ S, s.Nonempty) ∧ (∀ x y : X, ∃! s ∈ S, (x, y) ∈ s) ∧
      (∃ D ⊆ S, ⋃₀ D = fullDiagRel X) ∧ (∀ s ∈ S, relTranspose s ∈ S) := Iff.rfl

/-- Equivalent formulation of `IsRelRainbow` where each basis relation is either contained in the
diagonal $1_X$ or disjoint from it. -/
theorem isRelRainbow_iff_diag_disjoint {S : Set (Set (X × X))} :
    IsRelRainbow S ↔ (∀ s ∈ S, s.Nonempty) ∧ (∀ x y : X, ∃! s ∈ S, (x, y) ∈ s) ∧
      (∀ s ∈ S, s ⊆ fullDiagRel X ∨ Disjoint s (fullDiagRel X)) ∧
      (∀ s ∈ S, relTranspose s ∈ S) := by
  refine ⟨fun ⟨hne, hpart, ⟨D, hDS, hDU⟩, htr⟩ ↦ ⟨hne, hpart, fun s hs ↦ ?_, htr⟩,
    fun ⟨hne, hpart, hsplit, htr⟩ ↦ ⟨hne, hpart, ?_, htr⟩⟩
  · by_cases hsD : s ∈ D
    · exact Or.inl (hDU ▸ Set.subset_sUnion_of_mem hsD)
    · refine Or.inr (Set.disjoint_left.mpr fun ⟨x, y⟩ hxs hxd ↦ ?_)
      obtain ⟨d, hdD, hxd'⟩ := hDU ▸ hxd; obtain ⟨_, _, huniq⟩ := hpart x y
      exact hsD ((huniq s ⟨hs, hxs⟩).trans (huniq d ⟨hDS hdD, hxd'⟩).symm ▸ hdD)
  · refine ⟨{s ∈ S | s ⊆ fullDiagRel X}, fun _ h ↦ h.1, Set.Subset.antisymm
      (Set.sUnion_subset fun _ h ↦ h.2) fun ⟨x, y⟩ hdiag ↦ ?_⟩
    obtain ⟨s, ⟨hs, hxs⟩, _⟩ := hpart x y
    rcases hsplit s hs with hsub | hdisj
    · exact Set.mem_sUnion.mpr ⟨s, ⟨hs, hsub⟩, hxs⟩
    · exact False.elim (Set.disjoint_left.mp hdisj hxs hdiag)

namespace IsRelRainbow
lemma nonempty (hS : IsRelRainbow S) {s : Set (X × X)} (hs : s ∈ S) : s.Nonempty := hS.1 s hs

lemma existsUnique_mem (hS : IsRelRainbow S) (x y : X) : ∃! s ∈ S, (x, y) ∈ s := hS.2.1 x y

lemma exists_diag_subset (hS : IsRelRainbow S) : ∃ D ⊆ S, ⋃₀ D = fullDiagRel X := hS.2.2.1

lemma relTranspose_mem (hS : IsRelRainbow S) {s : Set (X × X)} (hs : s ∈ S) :
    relTranspose s ∈ S := hS.2.2.2 s hs

lemma diag_subset_or_disjoint (hS : IsRelRainbow S) {s : Set (X × X)} (hs : s ∈ S) :
    s ⊆ fullDiagRel X ∨ Disjoint s (fullDiagRel X) :=
  (isRelRainbow_iff_diag_disjoint.mp hS).2.2.1 s hs

lemma eq_of_mem (hS : IsRelRainbow S) {s₁ s₂ : Set (X × X)} (h₁ : s₁ ∈ S) (h₂ : s₂ ∈ S)
    {p : X × X} (hp₁ : p ∈ s₁) (hp₂ : p ∈ s₂) : s₁ = s₂ := by
  obtain ⟨_, _, huniq⟩ := hS.existsUnique_mem p.1 p.2
  exact (huniq s₁ ⟨h₁, hp₁⟩).trans (huniq s₂ ⟨h₂, hp₂⟩).symm

lemma pairwiseDisjoint (hS : IsRelRainbow S) : S.PairwiseDisjoint id := fun _ h₁ _ h₂ hne ↦
  Set.disjoint_left.mpr fun _ hp₁ hp₂ ↦ hne (hS.eq_of_mem h₁ h₂ hp₁ hp₂)

lemma finite [Finite X] (hS : IsRelRainbow S) : S.Finite := by
  let f : S → X × X := fun s ↦ (hS.nonempty s.property).some
  refine Finite.of_injective f fun s₁ s₂ heq ↦ Subtype.ext <|
    hS.eq_of_mem s₁.property s₂.property (hS.nonempty s₁.property).some_mem ?_
  change f s₁ ∈ s₂.val; rw [heq]; exact (hS.nonempty s₂.property).some_mem
end IsRelRainbow

/-- The unique relation in $S$ containing $(x, y)$, defaulting to $\emptyset$ outside $S$. -/
@[expose] noncomputable def relAt (S : Set (Set (X × X))) (x y : X) : Set (X × X) :=
  @dite _ (∃ s ∈ S, (x, y) ∈ s) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ ∅)

lemma relAt_def (S : Set (Set (X × X))) (x y : X) : relAt S x y =
    @dite _ (∃ s ∈ S, (x, y) ∈ s) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ ∅) := rfl

namespace IsRelRainbow
lemma relAt_mem (hS : IsRelRainbow S) (x y : X) : relAt S x y ∈ S := by
  rw [relAt_def]; split_ifs with h
  · exact h.choose_spec.1
  · exact False.elim (h (let ⟨s, hs, _⟩ := hS.existsUnique_mem x y; ⟨s, hs⟩))

lemma mem_relAt (hS : IsRelRainbow S) (x y : X) : (x, y) ∈ relAt S x y := by
  rw [relAt_def]; split_ifs with h
  · exact h.choose_spec.2
  · exact False.elim (h (let ⟨s, hs, _⟩ := hS.existsUnique_mem x y; ⟨s, hs⟩))

lemma relAt_unique (hS : IsRelRainbow S) {s : Set (X × X)} (hs : s ∈ S) {x y : X}
    (hxy : (x, y) ∈ s) : s = relAt S x y :=
  hS.eq_of_mem hs (hS.relAt_mem x y) hxy (hS.mem_relAt x y)

lemma relAt_eq_iff (hS : IsRelRainbow S) {s : Set (X × X)} (hs : s ∈ S) {x y : X} :
    relAt S x y = s ↔ (x, y) ∈ s :=
  ⟨fun h ↦ h ▸ hS.mem_relAt x y, fun h ↦ (hS.relAt_unique hs h).symm⟩

lemma relAt_swap (hS : IsRelRainbow S) (x y : X) : relAt S y x = relTranspose (relAt S x y) :=
  (hS.relAt_unique (hS.relTranspose_mem (hS.relAt_mem x y)) (hS.mem_relAt x y)).symm
end IsRelRainbow

/-- The *rank* of a rainbow $S$, defined as its cardinality `S.ncard`. -/
@[expose] noncomputable def rainbowRank (S : Set (Set (X × X))) : ℕ := S.ncard

lemma rainbowRank_def (S : Set (Set (X × X))) : rainbowRank S = S.ncard := rfl

lemma rainbowRank_eq_card (S : Set (Set (X × X))) [Fintype S] : rainbowRank S = Fintype.card S := by
  rw [rainbowRank_def, Set.ncard_eq_toFinset_card', Set.toFinset_card]

/-- A rainbow is *symmetric* if every basis relation equals its transpose. -/
@[expose] def IsSymmetricRelRainbow (S : Set (Set (X × X))) : Prop := ∀ s ∈ S, relTranspose s = s

lemma isSymmetricRelRainbow_def (S : Set (Set (X × X))) :
    IsSymmetricRelRainbow S = (∀ s ∈ S, relTranspose s = s) := rfl

@[simp, grind =] lemma isSymmetricRelRainbow_iff {S : Set (Set (X × X))} :
    IsSymmetricRelRainbow S ↔ ∀ s ∈ S, relTranspose s = s := Iff.rfl

/-- A rainbow is *homogeneous* if the full diagonal $1_X$ is a single basis relation. -/
@[expose] def IsHomogeneousRelRainbow (S : Set (Set (X × X))) : Prop := fullDiagRel X ∈ S

lemma isHomogeneousRelRainbow_def (S : Set (Set (X × X))) :
    IsHomogeneousRelRainbow S = (fullDiagRel X ∈ S) := rfl

@[simp, grind =] lemma isHomogeneousRelRainbow_iff {S : Set (Set (X × X))} :
    IsHomogeneousRelRainbow S ↔ fullDiagRel X ∈ S := Iff.rfl

/-- A rainbow is *regular* if every basis relation is regular. -/
@[expose] def IsRegularRelRainbow (S : Set (Set (X × X))) : Prop := ∀ s ∈ S, IsRegularRel s

lemma isRegularRelRainbow_def (S : Set (Set (X × X))) :
    IsRegularRelRainbow S = (∀ s ∈ S, IsRegularRel s) := rfl

@[simp, grind =] lemma isRegularRelRainbow_iff {S : Set (Set (X × X))} :
    IsRegularRelRainbow S ↔ ∀ s ∈ S, IsRegularRel s := Iff.rfl

/-- A rainbow is *thin* if every basis relation is thin. -/
@[expose] def IsThinRelRainbow (S : Set (Set (X × X))) : Prop := ∀ s ∈ S, IsThinRel s

lemma isThinRelRainbow_def (S : Set (Set (X × X))) :
    IsThinRelRainbow S = (∀ s ∈ S, IsThinRel s) := rfl

@[simp, grind =] lemma isThinRelRainbow_iff {S : Set (Set (X × X))} :
    IsThinRelRainbow S ↔ ∀ s ∈ S, IsThinRel s := Iff.rfl

/-- The *discrete rainbow* on $X$, consisting of all singleton relations $\{(x, y)\}$. -/
@[expose] def discreteRelRainbow (X : Type*) : Set (Set (X × X)) :=
  Set.range fun p : X × X ↦ ({p} : Set (X × X))

lemma discreteRelRainbow_def (X : Type*) :
    discreteRelRainbow X = Set.range fun p : X × X ↦ ({p} : Set (X × X)) := rfl

@[simp, grind =] lemma mem_discreteRelRainbow_iff {s : Set (X × X)} :
    s ∈ discreteRelRainbow X ↔ ∃ p : X × X, ({p} : Set (X × X)) = s := Iff.rfl

/-- Predicate asserting that $S$ is the discrete rainbow on $X$. -/
@[expose] def IsDiscreteRelRainbow (S : Set (Set (X × X))) : Prop := S = discreteRelRainbow X

lemma isDiscreteRelRainbow_def (S : Set (Set (X × X))) :
    IsDiscreteRelRainbow S = (S = discreteRelRainbow X) := rfl

@[simp, grind =] lemma isDiscreteRelRainbow_iff {S : Set (Set (X × X))} :
    IsDiscreteRelRainbow S ↔ S = discreteRelRainbow X := Iff.rfl

lemma isDiscreteRelRainbow_iff_subsingleton (hS : IsRelRainbow S) :
    IsDiscreteRelRainbow S ↔ ∀ s ∈ S, s.Subsingleton := by
  refine ⟨fun h s hs ↦ ?_, fun hsub ↦ Set.Subset.antisymm ?_ ?_⟩
  · obtain ⟨p, rfl⟩ := h ▸ hs; exact Set.subsingleton_singleton
  · exact fun s hs ↦ let ⟨p, hp⟩ := hS.nonempty hs; ⟨p, ((hsub s hs).eq_singleton_of_mem hp).symm⟩
  · rintro _ ⟨⟨x, y⟩, rfl⟩; change ({(x, y)} : Set (X × X)) ∈ S
    rw [← (hsub _ (hS.relAt_mem x y)).eq_singleton_of_mem (hS.mem_relAt x y)]
    exact hS.relAt_mem x y

/-- The *trivial rainbow* on $X$, consisting of the nonempty members of $\{1_X, 1_X^c\}$. -/
@[expose] def trivialRelRainbow (X : Type*) : Set (Set (X × X)) :=
  {s : Set (X × X) | s.Nonempty ∧ (s = fullDiagRel X ∨ s = (fullDiagRel X)ᶜ)}

lemma trivialRelRainbow_def (X : Type*) : trivialRelRainbow X =
    {s : Set (X × X) | s.Nonempty ∧ (s = fullDiagRel X ∨ s = (fullDiagRel X)ᶜ)} := rfl

@[simp, grind =] lemma mem_trivialRelRainbow_iff {s : Set (X × X)} :
    s ∈ trivialRelRainbow X ↔ s.Nonempty ∧ (s = fullDiagRel X ∨ s = (fullDiagRel X)ᶜ) := Iff.rfl

lemma trivialRelRainbow_eq_pair [Nontrivial X] :
    trivialRelRainbow X = {fullDiagRel X, (fullDiagRel X)ᶜ} := by
  ext s; simp only [mem_trivialRelRainbow_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  rcases h with rfl | rfl
  · exact ⟨(x, x), mem_fullDiagRel_iff.mpr rfl⟩
  · exact ⟨(x, y), by simp [hxy]⟩

/-- Predicate asserting that $S$ is the trivial rainbow on $X$. -/
@[expose] def IsTrivialRelRainbow (S : Set (Set (X × X))) : Prop := S = trivialRelRainbow X

lemma isTrivialRelRainbow_def (S : Set (Set (X × X))) :
    IsTrivialRelRainbow S = (S = trivialRelRainbow X) := rfl

@[simp, grind =] lemma isTrivialRelRainbow_iff {S : Set (Set (X × X))} :
    IsTrivialRelRainbow S ↔ S = trivialRelRainbow X := Iff.rfl

/-- A rainbow in which every diagonal pair `(x, x)` belongs to `relAt S x₀ x₀` is homogeneous.
-/
lemma diag_eq_of_forall_mem (hS : IsRelRainbow S) (x₀ : X)
    (hdiag : ∀ x : X, (x, x) ∈ relAt S x₀ x₀) : IsHomogeneousRelRainbow S := by
  have hs₀ := hS.relAt_mem x₀ x₀
  have hsub : relAt S x₀ x₀ ⊆ fullDiagRel X := (hS.diag_subset_or_disjoint hs₀).resolve_right
    fun hdisj ↦ Set.disjoint_left.mp hdisj (hS.mem_relAt x₀ x₀) (mem_fullDiagRel_iff.mpr rfl)
  have hsup : fullDiagRel X ⊆ relAt S x₀ x₀ := by
    rintro ⟨x, y⟩ hxy; obtain rfl : x = y := mem_fullDiagRel_iff.mp hxy; exact hdiag x
  rwa [isHomogeneousRelRainbow_iff, ← Set.Subset.antisymm hsub hsup]

/-- Every regular rainbow on a nonempty set is homogeneous. -/
theorem IsRegularRelRainbow.isHomogeneous [Nonempty X] (hS : IsRelRainbow S)
    (hreg : IsRegularRelRainbow S) : IsHomogeneousRelRainbow S := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; let s₀ := relAt S x₀ x₀; have hs₀ := hS.relAt_mem x₀ x₀
  have hsub : s₀ ⊆ fullDiagRel X := (hS.diag_subset_or_disjoint hs₀).resolve_right
    fun hdisj ↦ Set.disjoint_left.mp hdisj (hS.mem_relAt x₀ x₀) (mem_fullDiagRel_iff.mpr rfl)
  have hnbhd₀ : relNbhd s₀ x₀ = {x₀} := Set.Subset.antisymm
    (fun y hy ↦ (mem_fullDiagRel_iff.mp (hsub hy)).symm)
    (Set.singleton_subset_iff.mpr (hS.mem_relAt x₀ x₀))
  have hval : relValency s₀ = 1 := by
    rw [← (hreg s₀ hs₀).ncard_relNbhd_eq x₀, hnbhd₀, Set.ncard_singleton]
  refine diag_eq_of_forall_mem hS x₀ fun x ↦ ?_
  obtain ⟨z, hz⟩ := Set.nonempty_of_ncard_ne_zero <| by
    rw [(hreg s₀ hs₀).ncard_relNbhd_eq x, hval]; exact one_ne_zero
  obtain rfl : x = z := mem_fullDiagRel_iff.mp (hsub hz); exact hz
end RainbowDefs

section FieldPartitionLemmas
variable {X I F : Type*}

lemma IsZeroOneMatrix.exists_apply_eq_one [Zero F] [One F]
    {M : Matrix X X F} (hzo : IsZeroOneMatrix M) (hne : M ≠ 0) : ∃ x y, M x y = 1 := by
  by_contra! hall; exact hne (Matrix.ext fun x y ↦ (hzo x y).resolve_right (hall x y))

private lemma nat_eq_of_cast_eq_of_char [Field F] {n : ℕ}
    (hchar : n < ringChar F ∨ ringChar F = 0) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (heq : (a : F) = (b : F)) : a = b := by
  rcases hchar with hlt | hz
  · have hord : ∀ x y : ℕ, x ≤ y → y < ringChar F → (x : F) = (y : F) → x = y := by
      intro x y hxy hylt hc
      have hdvd := ringChar.dvd (by rw [Nat.cast_sub hxy, hc, sub_self] : ((y - x : ℕ) : F) = 0)
      rcases Nat.eq_zero_or_pos (y - x) with h0 | hpos
      · omega
      · exact False.elim ((Nat.le_of_dvd hpos hdvd).not_gt (by omega))
    rcases le_total a b with h | h
    · exact hord a b h (hb.trans_lt hlt) heq
    · exact (hord b a h (ha.trans_lt hlt) heq.symm).symm
  · have : CharZero F := (@CharP.ringChar_zero_iff_CharZero F _).mp hz
    exact Nat.cast_injective heq

/-- Over an arbitrary field `F`, nonzero $\{0, 1\}$-matrices with pairwise zero Hadamard
products are linearly independent. -/
theorem linearIndependent_of_hadamard_zero [Finite I] [Field F] {A : I → Matrix X X F}
    (hzo : ∀ i, IsZeroOneMatrix (A i)) (hne : ∀ i, A i ≠ 0)
    (hhad : ∀ i j, i ≠ j → Matrix.hadamard (A i) (A j) = 0) : LinearIndependent F A := by
  cases nonempty_fintype I; rw [Fintype.linearIndependent_iff]; intro c hc i
  obtain ⟨x, y, hxy⟩ := (hzo i).exists_apply_eq_one (hne i)
  have heval := congr_fun (congr_fun hc x) y; rw [Matrix.sum_apply, Finset.sum_eq_single i] at heval
  · simpa [hxy] using heval
  · exact fun m _ hmi ↦ by
      have hm0 : A m x y = 0 := (hzo m x y).resolve_right fun hm1 ↦ by
        have h0 := congr_fun (congr_fun (hhad m i hmi) x) y
        simp [Matrix.hadamard_apply, hm1, hxy] at h0
      simp [hm0]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ i))

/-- Over an arbitrary field `F`, pairwise Hadamard-orthogonal $\{0, 1\}$-matrices summing to
$J_X$ put a unique `1` in each coordinate $(x, y)$. -/
theorem existsUnique_apply_eq_one_of_sum_allOnes_of_hadamard [Fintype I] [Field F]
    {A : I → Matrix X X F} (hzo : ∀ i, IsZeroOneMatrix (A i))
    (hhad : ∀ i j, i ≠ j → Matrix.hadamard (A i) (A j) = 0) (hsum : ∑ i, A i = allOnes X F)
    (x y : X) : ∃! i, A i x y = 1 := by
  have hex : ∃ i, A i x y = 1 := by
    by_contra! hall
    have hs := congr_fun (congr_fun hsum x) y
    simp [Matrix.sum_apply, fun i ↦ (hzo i x y).resolve_right (hall i)] at hs
  obtain ⟨i, hi⟩ := hex; refine ⟨i, hi, fun j hj ↦ ?_⟩; by_contra hji
  have h0 := congr_fun (congr_fun (hhad j i hji) x) y; simp [Matrix.hadamard_apply, hj, hi] at h0

/-- When `Fintype.card I < ringChar F` or `ringChar F = 0`, any $\{0, 1\}$-matrix family summing
to $J_X$ puts a unique `1` in each coordinate $(x, y)$. -/
theorem existsUnique_apply_eq_one_of_sum_allOnes_of_char [Fintype I] [Field F]
    (hchar : Fintype.card I < ringChar F ∨ ringChar F = 0) {A : I → Matrix X X F}
    (hzo : ∀ i, IsZeroOneMatrix (A i)) (hsum : ∑ i, A i = allOnes X F) (x y : X) :
    ∃! i, A i x y = 1 := by
  classical
  let s := Finset.univ.filter fun i : I ↦ A i x y = 1
  have hval : ∀ i : I, A i x y = ((if i ∈ s then 1 else 0 : ℕ) : F) := fun i ↦ by
    rcases hzo i x y with h0 | h1 <;> simp [s, *]
  have h1 : ((s.card : ℕ) : F) = ((1 : ℕ) : F) := by
    simpa [hval, Matrix.sum_apply] using congr_fun (congr_fun hsum x) y
  have hpos : 1 ≤ Fintype.card I := by
    by_contra h0; simp only [Nat.not_le, Nat.lt_one_iff] at h0
    have hs := congr_fun (congr_fun hsum x) y
    simp [Fintype.card_eq_zero_iff.mp h0, Matrix.sum_apply] at hs
  obtain ⟨i₁, hi₁⟩ := Finset.card_eq_one.mp
    (nat_eq_of_cast_eq_of_char hchar (Finset.card_le_univ s) hpos h1)
  have hmem : ∀ j, A j x y = 1 ↔ j = i₁ := fun j ↦ by simpa [s] using Finset.ext_iff.mp hi₁ j
  exact ⟨i₁, (hmem i₁).mpr rfl, fun j hj ↦ (hmem j).mp hj⟩

lemma apply_eq_zero_of_ne_of_sum_allOnes_of_char [Fintype I] [Field F]
    (hchar : Fintype.card I < ringChar F ∨ ringChar F = 0) {A : I → Matrix X X F}
    (hzo : ∀ i, IsZeroOneMatrix (A i)) (hsum : ∑ i, A i = allOnes X F) {i j : I} {x y : X}
    (hi : A i x y = 1) (hne : j ≠ i) : A j x y = 0 := by
  obtain ⟨_, _, hk⟩ := existsUnique_apply_eq_one_of_sum_allOnes_of_char hchar hzo hsum x y
  exact (hzo j x y).resolve_right fun h1 ↦ hne ((hk j h1).trans (hk i hi).symm)

lemma hadamard_eq_of_sum_allOnes_of_char [Fintype I] [DecidableEq I] [Field F]
    (hchar : Fintype.card I < ringChar F ∨ ringChar F = 0) {A : I → Matrix X X F}
    (hzo : ∀ i, IsZeroOneMatrix (A i)) (hsum : ∑ i, A i = allOnes X F) (i j : I) :
    Matrix.hadamard (A i) (A j) = if i = j then A i else 0 := Matrix.ext fun x y ↦ by
  by_cases hij : i = j
  · subst hij; simpa [Matrix.hadamard_apply] using (hzo i).mul_self_entry x y
  · simp only [hij, ↓reduceIte, Matrix.hadamard_apply, Matrix.zero_apply]
    rcases hzo i x y with h0 | h1
    · simp [h0]
    · simp [apply_eq_zero_of_ne_of_sum_allOnes_of_char hchar hzo hsum h1 (Ne.symm hij)]

theorem linearIndependent_of_sum_allOnes_of_char [Fintype I] [Field F]
    (hchar : Fintype.card I < ringChar F ∨ ringChar F = 0) {A : I → Matrix X X F}
    (hzo : ∀ i, IsZeroOneMatrix (A i)) (hne : ∀ i, A i ≠ 0) (hsum : ∑ i, A i = allOnes X F) :
    LinearIndependent F A := by
  classical
  exact linearIndependent_of_hadamard_zero hzo hne fun i j hij ↦ by
    rw [hadamard_eq_of_sum_allOnes_of_char hchar hzo hsum i j,
      ite_eq_right_iff.mpr fun h ↦ absurd h hij]

lemma existsUnique_apply_eq_one_of_sum_allOnes_field [Fintype I] [Field F] [CharZero F]
    {A : I → Matrix X X F} (hzo : ∀ i, IsZeroOneMatrix (A i)) (hsum : ∑ i, A i = allOnes X F)
    (x y : X) : ∃! i, A i x y = 1 :=
  existsUnique_apply_eq_one_of_sum_allOnes_of_char (Or.inr ringChar.eq_zero) hzo hsum x y

lemma hadamard_eq_of_sum_allOnes_field [Fintype I] [DecidableEq I] [Field F] [CharZero F]
    {A : I → Matrix X X F} (hzo : ∀ i, IsZeroOneMatrix (A i)) (hsum : ∑ i, A i = allOnes X F)
    (i j : I) : Matrix.hadamard (A i) (A j) = if i = j then A i else 0 :=
  hadamard_eq_of_sum_allOnes_of_char (Or.inr ringChar.eq_zero) hzo hsum i j

theorem linearIndependent_of_sum_allOnes_field [Fintype I] [Field F] [CharZero F]
    {A : I → Matrix X X F} (hzo : ∀ i, IsZeroOneMatrix (A i)) (hne : ∀ i, A i ≠ 0)
    (hsum : ∑ i, A i = allOnes X F) : LinearIndependent F A :=
  linearIndependent_of_sum_allOnes_of_char (Or.inr ringChar.eq_zero) hzo hne hsum

lemma sum_relAdjMatrix_eq_allOnes_field [Fintype I] (R : Type*) [AddCommMonoid R] [One R]
    {r : I → Set (X × X)} (hpart : ∀ x y : X, ∃! i, (x, y) ∈ r i) :
    ∑ i : I, relAdjMatrix R (r i) = allOnes X R := Matrix.ext fun x y ↦ by
  obtain ⟨k, hk, huniq⟩ := hpart x y; rw [Matrix.sum_apply, allOnes_apply, Finset.sum_eq_single k]
  · exact relAdjMatrix_apply_of_mem hk
  · exact fun m _ hmk ↦ relAdjMatrix_apply_of_notMem fun hm ↦ hmk (huniq m hm)
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ k))

lemma hadamard_relAdjMatrix_eq [DecidableEq I] (R : Type*) [MulZeroOneClass R]
    {r : I → Set (X × X)} (hpart : ∀ x y : X, ∃! i, (x, y) ∈ r i) (i j : I) :
    Matrix.hadamard (relAdjMatrix R (r i)) (relAdjMatrix R (r j)) =
      if i = j then relAdjMatrix R (r i) else 0 := Matrix.ext fun x y ↦ by
  by_cases hij : i = j
  · subst hij; simpa [Matrix.hadamard_apply] using
      (isZeroOneMatrix_relAdjMatrix (R := R) (r i)).mul_self_entry x y
  · simp only [hij, ↓reduceIte, Matrix.hadamard_apply, Matrix.zero_apply]
    by_cases hi : (x, y) ∈ r i
    · have hj : (x, y) ∉ r j := fun hj' ↦
        let ⟨_, _, huniq⟩ := hpart x y; hij ((huniq i hi).trans (huniq j hj').symm)
      simp [relAdjMatrix_apply_of_mem hi, relAdjMatrix_apply_of_notMem hj]
    · simp [relAdjMatrix_apply_of_notMem hi]

theorem linearIndependent_relAdjMatrix_field [Finite I] [Field F] {r : I → Set (X × X)}
    (hne : ∀ i, (r i).Nonempty) (hpart : ∀ x y : X, ∃! i, (x, y) ∈ r i) :
    LinearIndependent F (fun i ↦ relAdjMatrix F (r i)) := by
  classical
  refine linearIndependent_of_hadamard_zero (fun i ↦ isZeroOneMatrix_relAdjMatrix (r i))
    (fun i h0 ↦ ?_) (fun i j hij ↦ by
      rw [hadamard_relAdjMatrix_eq F hpart i j, ite_eq_right_iff.mpr fun h ↦ absurd h hij])
  obtain ⟨⟨x, y⟩, hxy⟩ := hne i
  exact one_ne_zero ((relAdjMatrix_apply_of_mem hxy).symm.trans (congr_fun (congr_fun h0 x) y))
end FieldPartitionLemmas

/-! ### Section 3: Rainbow Algebras and the Standard Basis Bijection -/

section RainbowAlgebraSection

/-- A *rainbow algebra* on $X$ over a field $F$ is an $F$-subspace of $\mathrm{Mat}_{X \times X}(F)$
containing $I_X$ and $J_X$ and closed under transposition and Hadamard multiplication. -/
@[ext]
structure RainbowAlgebra (X F : Type*) [Fintype X] [DecidableEq X] [Field F] where
  /-- The underlying $F$-subspace of matrices. -/
  toSubmodule : Submodule F (Matrix X X F)
  /-- Closure under containing the identity matrix $I_X$. -/
  one_mem' : (1 : Matrix X X F) ∈ toSubmodule
  /-- Closure under containing the all-ones matrix $J_X$. -/
  allOnes_mem' : allOnes X F ∈ toSubmodule
  /-- Closure under matrix transposition. -/
  transpose_mem' : ∀ M ∈ toSubmodule, Mᵀ ∈ toSubmodule
  /-- Closure under entrywise Hadamard multiplication. -/
  hadamard_mem' : ∀ M ∈ toSubmodule, ∀ N ∈ toSubmodule, Matrix.hadamard M N ∈ toSubmodule

namespace RainbowAlgebra
universe u v
variable {X : Type u} {F : Type v} [Fintype X] [DecidableEq X] [Field F]

instance : SetLike (RainbowAlgebra X F) (Matrix X X F) where
  coe A := (A.toSubmodule : Set (Matrix X X F))
  coe_injective _ _ h := RainbowAlgebra.ext (SetLike.coe_injective h)

@[simp, grind =] lemma mem_toSubmodule {A : RainbowAlgebra X F} {M : Matrix X X F} :
    M ∈ A.toSubmodule ↔ M ∈ A := Iff.rfl

lemma one_mem (A : RainbowAlgebra X F) : (1 : Matrix X X F) ∈ A := A.one_mem'

lemma zero_mem (A : RainbowAlgebra X F) : (0 : Matrix X X F) ∈ A := A.toSubmodule.zero_mem

lemma add_mem {A : RainbowAlgebra X F} {M N : Matrix X X F} (hM : M ∈ A) (hN : N ∈ A) :
    M + N ∈ A := A.toSubmodule.add_mem hM hN

lemma sub_mem {A : RainbowAlgebra X F} {M N : Matrix X X F} (hM : M ∈ A) (hN : N ∈ A) :
    M - N ∈ A := A.toSubmodule.sub_mem hM hN

lemma smul_mem {A : RainbowAlgebra X F} (c : F) {M : Matrix X X F} (hM : M ∈ A) :
    c • M ∈ A := A.toSubmodule.smul_mem c hM

lemma allOnes_mem (A : RainbowAlgebra X F) : allOnes X F ∈ A := A.allOnes_mem'

lemma transpose_mem {A : RainbowAlgebra X F} {M : Matrix X X F} (hM : M ∈ A) :
    Mᵀ ∈ A := A.transpose_mem' M hM

lemma hadamard_mem {A : RainbowAlgebra X F} {M N : Matrix X X F} (hM : M ∈ A) (hN : N ∈ A) :
    Matrix.hadamard M N ∈ A := A.hadamard_mem' M hM N hN

instance : PartialOrder (RainbowAlgebra X F) :=
  PartialOrder.lift toSubmodule fun _ _ ↦ RainbowAlgebra.ext

lemma le_iff {A₁ A₂ : RainbowAlgebra X F} : A₁ ≤ A₂ ↔ ∀ M ∈ A₁, M ∈ A₂ := Iff.rfl

instance : Top (RainbowAlgebra X F) where
  top := ⟨⊤, trivial, trivial, fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

@[simp] lemma mem_top (M : Matrix X X F) : M ∈ (⊤ : RainbowAlgebra X F) := trivial

instance : OrderTop (RainbowAlgebra X F) where le_top _ _ _ := trivial

instance : InfSet (RainbowAlgebra X F) where
  sInf S :=
    { toSubmodule := sInf (toSubmodule '' S)
      one_mem' := Submodule.mem_sInf.mpr fun _ ⟨A, _, hA⟩ ↦ hA ▸ A.one_mem
      allOnes_mem' := Submodule.mem_sInf.mpr fun _ ⟨A, _, hA⟩ ↦ hA ▸ A.allOnes_mem
      transpose_mem' := fun _ hM ↦ Submodule.mem_sInf.mpr fun _ ⟨A, hA, hsub⟩ ↦
        hsub ▸ A.transpose_mem (Submodule.mem_sInf.mp hM _ ⟨A, hA, rfl⟩)
      hadamard_mem' := fun _ hM _ hN ↦ Submodule.mem_sInf.mpr fun _ ⟨A, hA, hsub⟩ ↦
        hsub ▸ A.hadamard_mem (Submodule.mem_sInf.mp hM _ ⟨A, hA, rfl⟩)
          (Submodule.mem_sInf.mp hN _ ⟨A, hA, rfl⟩) }

@[simp] lemma mem_sInf {S : Set (RainbowAlgebra X F)} {M : Matrix X X F} :
    M ∈ sInf S ↔ ∀ A ∈ S, M ∈ A := by
  change M ∈ sInf (toSubmodule '' S) ↔ _; simp [Submodule.mem_sInf]

/-- The pair equivalence relation on $X \times X$ induced by a rainbow algebra $A$. -/
@[expose] def pairSetoid (A : RainbowAlgebra X F) : Setoid (X × X) where
  r p q := ∀ M ∈ A, M p.1 p.2 = M q.1 q.2
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h M hM ↦ (h M hM).symm, fun h1 h2 M hM ↦ (h1 M hM).trans (h2 M hM)⟩

lemma pairSetoid_def (A : RainbowAlgebra X F) (p q : X × X) :
    A.pairSetoid.r p q = (∀ M ∈ A, M p.1 p.2 = M q.1 q.2) := rfl

/-- The set of equivalence classes of `A.pairSetoid` on $X \times X$. -/
@[expose] def basisClasses (A : RainbowAlgebra X F) : Set (Set (X × X)) :=
  Set.range fun p : X × X ↦ {q : X × X | A.pairSetoid.r p q}

lemma basisClasses_def (A : RainbowAlgebra X F) :
    A.basisClasses = Set.range fun p : X × X ↦ {q : X × X | A.pairSetoid.r p q} := rfl

/-- The canonical rainbow of pair equivalence classes of `A`. -/
@[expose] def relSet (A : RainbowAlgebra X F) : Set (Set (X × X)) := A.basisClasses

lemma relSet_def (A : RainbowAlgebra X F) : A.relSet = A.basisClasses := rfl

@[simp, grind =] lemma mem_relSet_iff {A : RainbowAlgebra X F} {s : Set (X × X)} :
    s ∈ A.relSet ↔ ∃ p : X × X, {q : X × X | A.pairSetoid.r p q} = s := Iff.rfl

private lemma pairSetoid_of_mem_relSet {A : RainbowAlgebra X F} {c : Set (X × X)}
    (hc : c ∈ A.relSet) {p q : X × X} (hp : p ∈ c) (hq : q ∈ c) :
    ∀ M ∈ A, M p.1 p.2 = M q.1 q.2 := by
  obtain ⟨r, rfl⟩ := hc; exact fun M hM ↦ (hp M hM).symm.trans (hq M hM)

theorem isRelRainbow_relSet (A : RainbowAlgebra X F) : IsRelRainbow A.relSet := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩; exact ⟨p, fun _ _ ↦ rfl⟩
  · intro x y; refine ⟨{q | A.pairSetoid.r (x, y) q}, ⟨⟨(x, y), rfl⟩, fun _ _ ↦ rfl⟩, ?_⟩
    rintro s ⟨⟨p, rfl⟩, hp⟩; ext q
    exact ⟨fun h M hM ↦ (hp M hM).symm.trans (h M hM), fun h M hM ↦ (hp M hM).trans (h M hM)⟩
  · refine ⟨{s ∈ A.relSet | s ⊆ fullDiagRel X}, fun _ h ↦ h.1, Set.Subset.antisymm
      (Set.sUnion_subset fun _ h ↦ h.2) fun ⟨x, y⟩ hxy ↦ ?_⟩
    obtain rfl : x = y := mem_fullDiagRel_iff.mp hxy
    refine Set.mem_sUnion.mpr ⟨{q | A.pairSetoid.r (x, x) q}, ⟨⟨(x, x), rfl⟩, ?_⟩, fun _ _ ↦ rfl⟩
    rintro ⟨u, v⟩ huv; have h1 := huv 1 A.one_mem; rw [Matrix.one_apply_eq] at h1
    by_contra hne; rw [Matrix.one_apply_ne (mt mem_fullDiagRel_iff.mpr hne)] at h1
    exact one_ne_zero h1
  · rintro _ ⟨⟨x, y⟩, rfl⟩; refine ⟨(y, x), Set.ext fun ⟨u, v⟩ ↦ ?_⟩
    exact ⟨fun h M hM ↦ by simpa [Matrix.transpose_apply] using h Mᵀ (A.transpose_mem hM),
      fun h M hM ↦ by simpa [Matrix.transpose_apply] using h Mᵀ (A.transpose_mem hM)⟩

private lemma hadamard_list_mem (A : RainbowAlgebra X F) (L : List (Matrix X X F))
    (hL : ∀ M ∈ L, M ∈ A) : L.foldr Matrix.hadamard (allOnes X F) ∈ A := by
  induction L with
  | nil => exact A.allOnes_mem
  | cons a t ih =>
    exact A.hadamard_mem (hL a List.mem_cons_self) (ih fun M hM ↦ hL M (List.mem_cons_of_mem a hM))

/-- For every class $c \in A.\mathrm{relSet}$, its indicator matrix `relAdjMatrix F c` lies in `A`.
-/
theorem relAdjMatrix_mem_of_mem_relSet (A : RainbowAlgebra X F) {c : Set (X × X)}
    (hc : c ∈ A.relSet) : relAdjMatrix F c ∈ A := by
  classical
  have hS := A.isRelRainbow_relSet; have hfin := hS.finite; let Sfin := hfin.toFinset
  obtain ⟨p₀, hp₀⟩ := hS.nonempty hc
  let rep (d : {d // d ∈ Sfin.erase c}) : X × X :=
    (hS.nonempty (hfin.mem_toFinset.mp (Finset.mem_erase.mp d.property).2)).some
  have hrep (d : {d // d ∈ Sfin.erase c}) : rep d ∈ d.val :=
    (hS.nonempty (hfin.mem_toFinset.mp (Finset.mem_erase.mp d.property).2)).some_mem
  have hsep : ∀ d : {d // d ∈ Sfin.erase c}, ∃ M ∈ A, M p₀.1 p₀.2 ≠ M (rep d).1 (rep d).2 := by
    intro d; by_contra! hall
    exact (Finset.mem_erase.mp d.property).1 (hS.eq_of_mem
      (hfin.mem_toFinset.mp (Finset.mem_erase.mp d.property).2) hc (hrep d)
      (by obtain ⟨r, rfl⟩ := hc; exact fun M hM ↦ (hp₀ M hM).trans (hall M hM)))
  choose f hfA hfne using hsep
  let L := (Sfin.erase c).attach.toList
  let fac (d : {d // d ∈ Sfin.erase c}) : Matrix X X F :=
    (f d p₀.1 p₀.2 - f d (rep d).1 (rep d).2)⁻¹ • (f d - f d (rep d).1 (rep d).2 • allOnes X F)
  have hfold_mem : (L.map fac).foldr Matrix.hadamard (allOnes X F) ∈ A :=
    hadamard_list_mem A _ fun M hM ↦ by
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hM
      exact A.smul_mem _ (A.sub_mem (hfA d) (A.smul_mem _ A.allOnes_mem))
  have happ : ∀ (K : List (Matrix X X F)) (x y : X),
      (K.foldr Matrix.hadamard (allOnes X F)) x y = (K.map fun M ↦ M x y).prod := by
    intro K x y; induction K with | nil => simp | cons a t ih => simp [Matrix.hadamard_apply, ih]
  have hfold_eq : (L.map fac).foldr Matrix.hadamard (allOnes X F) = relAdjMatrix F c := by
    ext x y; rw [happ, List.map_map]; by_cases hxy : (x, y) ∈ c
    · rw [relAdjMatrix_apply_of_mem hxy]; refine List.prod_eq_one fun z hz ↦ ?_
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hz
      have hev := (pairSetoid_of_mem_relSet hc hxy hp₀) (f d) (hfA d)
      simp only [Function.comp_apply, fac, Matrix.smul_apply, Matrix.sub_apply, allOnes_apply,
        smul_eq_mul, mul_one, hev]; exact inv_mul_cancel₀ (sub_ne_zero.mpr (hfne d))
    · rw [relAdjMatrix_apply_of_notMem hxy]; let dxy := relAt A.relSet x y
      let d₀ : {d // d ∈ Sfin.erase c} := ⟨dxy, Finset.mem_erase.mpr
        ⟨fun h ↦ hxy (h ▸ hS.mem_relAt x y), hfin.mem_toFinset.mpr (hS.relAt_mem x y)⟩⟩
      refine List.prod_eq_zero (List.mem_map.mpr
        ⟨d₀, Finset.mem_toList.mpr (Finset.mem_attach _ _), ?_⟩)
      have hev := (pairSetoid_of_mem_relSet (hS.relAt_mem x y) (hS.mem_relAt x y) (hrep d₀))
        (f d₀) (hfA d₀)
      simp [fac, hev]
  exact hfold_eq ▸ hfold_mem

/-- The $\{0, 1\}$-adjacency matrices `relAdjMatrix F '' A.relSet` span `A.toSubmodule`. -/
theorem span_relAdjMatrix_relSet (A : RainbowAlgebra X F) :
    Submodule.span F (relAdjMatrix F '' A.relSet) = A.toSubmodule := by
  classical
  have hS := A.isRelRainbow_relSet; have : Fintype A.relSet := hS.finite.fintype
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨c, hc, hce⟩ ↦
    hce ▸ A.relAdjMatrix_mem_of_mem_relSet hc) fun M hM ↦ ?_
  have hsp : Submodule.span F (relAdjMatrix F '' A.relSet) =
      Submodule.span F (Set.range fun c : A.relSet ↦ relAdjMatrix F c.val) := by
    congr 1; ext N; simp [Set.mem_image]
  rw [hsp, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun c ↦ M (hS.nonempty c.property).some.1
      (hS.nonempty c.property).some.2, Matrix.ext fun x y ↦ ?_⟩
  let cxy : A.relSet := ⟨relAt A.relSet x y, hS.relAt_mem x y⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single cxy]
  · rw [Matrix.smul_apply, smul_eq_mul, relAdjMatrix_apply_of_mem (hS.mem_relAt x y), mul_one]
    exact (pairSetoid_of_mem_relSet cxy.property (hS.nonempty cxy.property).some_mem
        (hS.mem_relAt x y)) M hM
  · intro d _ hd; rw [Matrix.smul_apply, relAdjMatrix_apply_of_notMem fun hmem ↦
      hd (Subtype.ext (hS.relAt_unique d.property hmem)), smul_zero]
  · simp

lemma finrank_eq_rainbowRank (A : RainbowAlgebra X F) :
    Module.finrank F A.toSubmodule = rainbowRank A.relSet := by
  classical
  have hS := A.isRelRainbow_relSet; have : Fintype A.relSet := hS.finite.fintype
  have hlin : LinearIndependent F (fun c : A.relSet ↦ relAdjMatrix F c.val) :=
    linearIndependent_relAdjMatrix_field (fun c ↦ hS.nonempty c.property) fun x y ↦
      ⟨⟨relAt A.relSet x y, hS.relAt_mem x y⟩, hS.mem_relAt x y, fun d hd ↦
        Subtype.ext (hS.relAt_unique d.property hd)⟩
  have hsp : Submodule.span F (Set.range fun c : A.relSet ↦ relAdjMatrix F c.val) =
      A.toSubmodule := by
    rw [← A.span_relAdjMatrix_relSet]; congr 1; ext N; simp [Set.mem_image]
  rw [← hsp, Module.finrank_eq_card_basis (Module.Basis.span hlin), rainbowRank_eq_card]

end RainbowAlgebra
end RainbowAlgebraSection

private lemma hadamard_mem_span_of_gens {X F : Type*} [Field F] {S : Set (Matrix X X F)}
    {U : Submodule F (Matrix X X F)} (h : ∀ A ∈ S, ∀ B ∈ S, Matrix.hadamard A B ∈ U) :
    ∀ A ∈ Submodule.span F S, ∀ B ∈ Submodule.span F S, Matrix.hadamard A B ∈ U := fun A hA B hB ↦
  Submodule.span_induction (p := fun A _ ↦ Matrix.hadamard A B ∈ U)
    (fun _ hA₀ ↦ Submodule.span_induction (p := fun B _ ↦ Matrix.hadamard _ B ∈ U)
      (fun _ hB₀ ↦ h _ hA₀ _ hB₀) (by rw [Matrix.hadamard_zero]; exact U.zero_mem)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.hadamard_add]; exact U.add_mem h₁ h₂)
      (fun c _ _ h₀ ↦ by rw [Matrix.hadamard_smul]; exact U.smul_mem c h₀) hB)
    (by rw [Matrix.zero_hadamard]; exact U.zero_mem)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.add_hadamard]; exact U.add_mem h₁ h₂)
    (fun c _ _ h₀ ↦ by rw [Matrix.smul_hadamard]; exact U.smul_mem c h₀) hA

section RainbowAlgebraEquivSection
universe u v
variable {X : Type u}

/-- Any matrix in the span of `relAdjMatrix F '' S` is constant on pairs sharing `relAt S`. -/
lemma pairSetoid_span_relAdj (F : Type v) [Field F] {S : Set (Set (X × X))}
    (hS : IsRelRainbow S) {p q : X × X} (hpq : relAt S p.1 p.2 = relAt S q.1 q.2) :
    ∀ M ∈ Submodule.span F (relAdjMatrix F '' S), M p.1 p.2 = M q.1 q.2 := fun M hM ↦
  Submodule.span_induction (by
    rintro _ ⟨t, ht, rfl⟩; by_cases hpt : p ∈ t
    · have hqt : q ∈ t := (hS.relAt_unique ht hpt).symm ▸ (hpq ▸ hS.mem_relAt q.1 q.2)
      rw [relAdjMatrix_apply_of_mem hpt, relAdjMatrix_apply_of_mem hqt]
    · have hqt : q ∉ t := fun hq ↦
        hpt ((hS.relAt_unique ht hq).symm ▸ (hpq.symm ▸ hS.mem_relAt p.1 p.2))
      rw [relAdjMatrix_apply_of_notMem hpt, relAdjMatrix_apply_of_notMem hqt])
    rfl (fun _ _ _ _ hA hB ↦ by simp [hA, hB]) (fun c _ _ hA ↦ by simp [hA]) hM

section FiniteX
variable [Fintype X] [DecidableEq X]

/-- The rainbow algebra over $F$ spanned by the $\{0, 1\}$-adjacency matrices of a rainbow $S$. -/
noncomputable def rainbowAlgebra (F : Type v) [Field F] {S : Set (Set (X × X))}
    (hS : IsRelRainbow S) : RainbowAlgebra X F where
  toSubmodule := Submodule.span F (relAdjMatrix F '' S)
  one_mem' := by
    classical
    obtain ⟨D, hDS, hDU⟩ := hS.exists_diag_subset; have hfinD : D.Finite := hS.finite.subset hDS
    have hsum : ∑ d ∈ hfinD.toFinset, relAdjMatrix F d = (1 : Matrix X X F) := by
      ext x y; rw [Matrix.sum_apply]; by_cases hxy : x = y
      · subst hxy
        obtain ⟨d₀, hd₀D, hxd₀⟩ := Set.mem_sUnion.mp (hDU.symm ▸ mem_fullDiagRel_iff.mpr rfl)
        rw [Matrix.one_apply_eq, Finset.sum_eq_single d₀]
        · exact relAdjMatrix_apply_of_mem hxd₀
        · exact fun d hd hne ↦ relAdjMatrix_apply_of_notMem fun hxd ↦
            hne (hS.eq_of_mem (hDS (hfinD.mem_toFinset.mp hd)) (hDS hd₀D) hxd hxd₀)
        · exact fun hnot ↦ False.elim (hnot (hfinD.mem_toFinset.mpr hd₀D))
      · rw [Matrix.one_apply_ne hxy]; exact Finset.sum_eq_zero fun d hd ↦
          relAdjMatrix_apply_of_notMem fun hxd ↦ hxy (mem_fullDiagRel_iff.mp
            (hDU ▸ Set.mem_sUnion.mpr ⟨d, hfinD.mem_toFinset.mp hd, hxd⟩))
    rw [← hsum]; exact Submodule.sum_mem _ fun d hd ↦
      Submodule.subset_span ⟨d, hDS (hfinD.mem_toFinset.mp hd), rfl⟩
  allOnes_mem' := by
    classical
    have : Fintype S := hS.finite.fintype
    have hsum := sum_relAdjMatrix_eq_allOnes_field (X := X) F (r := fun s : S ↦ s.val) fun x y ↦
      ⟨⟨relAt S x y, hS.relAt_mem x y⟩, hS.mem_relAt x y, fun d hd ↦
        Subtype.ext (hS.relAt_unique d.property hd)⟩
    rw [← hsum]; exact Submodule.sum_mem _ fun s _ ↦ Submodule.subset_span ⟨s.val, s.property, rfl⟩
  transpose_mem' := fun M hM ↦ Submodule.span_induction (by
    rintro _ ⟨s, hs, rfl⟩; rw [transpose_relAdjMatrix_eq]
    exact Submodule.subset_span ⟨relTranspose s, hS.relTranspose_mem hs, rfl⟩)
    (by rw [Matrix.transpose_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hA hB ↦ by rw [Matrix.transpose_add]; exact Submodule.add_mem _ hA hB)
    (fun c _ _ hA ↦ by rw [Matrix.transpose_smul]; exact Submodule.smul_mem _ c hA) hM
  hadamard_mem' := fun M hM N hN ↦ hadamard_mem_span_of_gens (by
    classical
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    have hpart : ∀ x y : X, ∃! s : S, (x, y) ∈ s.val := fun x y ↦
      ⟨⟨relAt S x y, hS.relAt_mem x y⟩, hS.mem_relAt x y, fun d hd ↦
        Subtype.ext (hS.relAt_unique d.property hd)⟩
    rw [hadamard_relAdjMatrix_eq (r := fun s : S ↦ s.val) F hpart ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩]
    split_ifs
    · exact Submodule.subset_span ⟨s₁, hs₁, rfl⟩
    · exact Submodule.zero_mem _) M hM N hN

lemma rainbowAlgebra_def (F : Type v) [Field F] {S : Set (Set (X × X))} (hS : IsRelRainbow S) :
    (rainbowAlgebra F hS).toSubmodule = Submodule.span F (relAdjMatrix F '' S) := by rfl

@[simp, grind =] lemma mem_rainbowAlgebra_iff (F : Type v) [Field F] {S : Set (Set (X × X))}
    (hS : IsRelRainbow S) {M : Matrix X X F} :
    M ∈ rainbowAlgebra F hS ↔ M ∈ Submodule.span F (relAdjMatrix F '' S) := by rfl

lemma relAdjMatrix_mem_rainbowAlgebra (F : Type v) [Field F] {S : Set (Set (X × X))}
    (hS : IsRelRainbow S) {s : Set (X × X)} (hs : s ∈ S) :
    relAdjMatrix F s ∈ rainbowAlgebra F hS := Submodule.subset_span ⟨s, hs, rfl⟩

/-- Extracting `relSet` from `rainbowAlgebra F hS` recovers `S`. -/
@[simp] theorem relSet_rainbowAlgebra (F : Type v) [Field F] {S : Set (Set (X × X))}
    (hS : IsRelRainbow S) : (rainbowAlgebra F hS).relSet = S := by
  ext s; simp only [RainbowAlgebra.mem_relSet_iff]; refine ⟨?_, fun hs ↦ ?_⟩
  · rintro ⟨p, rfl⟩
    have hsp : {q : X × X | (rainbowAlgebra F hS).pairSetoid.r p q} = relAt S p.1 p.2 := by
      ext q; refine ⟨fun hq ↦ ?_, fun hq ↦ pairSetoid_span_relAdj F hS
        (hS.relAt_unique (hS.relAt_mem p.1 p.2) hq)⟩
      have hmat := hq (relAdjMatrix F (relAt S p.1 p.2))
        (relAdjMatrix_mem_rainbowAlgebra F hS (hS.relAt_mem p.1 p.2))
      rw [relAdjMatrix_apply_of_mem (hS.mem_relAt p.1 p.2)] at hmat
      by_contra hnot; rw [relAdjMatrix_apply_of_notMem hnot] at hmat; exact one_ne_zero hmat
    rw [hsp]; exact hS.relAt_mem p.1 p.2
  · obtain ⟨p, hp⟩ := hS.nonempty hs; refine ⟨p, Set.Subset.antisymm ?_ ?_⟩
    · intro q hq
      have hmat := hq (relAdjMatrix F s) (relAdjMatrix_mem_rainbowAlgebra F hS hs)
      rw [relAdjMatrix_apply_of_mem hp] at hmat
      by_contra hnot; rw [relAdjMatrix_apply_of_notMem hnot] at hmat; exact one_ne_zero hmat
    · exact fun q hq ↦ pairSetoid_span_relAdj F hS
        ((hS.relAt_unique hs hp).symm.trans (hS.relAt_unique hs hq))

@[simp] theorem rainbowAlgebra_relSet {F : Type v} [Field F] (A : RainbowAlgebra X F) :
    rainbowAlgebra F A.isRelRainbow_relSet = A := RainbowAlgebra.ext A.span_relAdjMatrix_relSet

@[simp] lemma finrank_rainbowAlgebra (F : Type v) [Field F] {S : Set (Set (X × X))}
    (hS : IsRelRainbow S) : Module.finrank F (rainbowAlgebra F hS).toSubmodule = rainbowRank S := by
  rw [(rainbowAlgebra F hS).finrank_eq_rainbowRank, relSet_rainbowAlgebra]

end FiniteX

/-- The canonical 1-to-1 bijection between rainbow algebras on $X$ over $F$ and rainbows on $X$. -/
noncomputable def rainbowEquiv (X : Type u) (F : Type v) [Fintype X] [DecidableEq X] [Field F] :
    RainbowAlgebra X F ≃ {S : Set (Set (X × X)) // IsRelRainbow S} where
  toFun A := ⟨A.relSet, A.isRelRainbow_relSet⟩
  invFun S := rainbowAlgebra F S.property
  left_inv A := rainbowAlgebra_relSet A
  right_inv S := Subtype.ext (relSet_rainbowAlgebra F S.property)

@[simp, grind =] lemma rainbowEquiv_apply [Fintype X] [DecidableEq X] {F : Type v} [Field F]
    (A : RainbowAlgebra X F) :
    (rainbowEquiv X F A : Set (Set (X × X))) = A.relSet := by rfl

@[simp, grind =] lemma rainbowEquiv_symm_apply [Fintype X] [DecidableEq X] {F : Type v} [Field F]
    (S : {S : Set (Set (X × X)) // IsRelRainbow S}) :
    (rainbowEquiv X F).symm S = rainbowAlgebra F S.property := by rfl

end RainbowAlgebraEquivSection

end AssociationScheme
