/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Sets.CechClosure

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Kuratowski Interior Operators and the Interior-Topology Correspondence

Under standard Lean axioms, this module develops Kuratowski interior operators on the power set
$\mathcal{P}(X)$ of an arbitrary type $X$, establishes complement duality
(`PaperLib.TopologicalSpace.dualSetOp`) with Kuratowski closure operators
(`TopologicalSpace.IsKuratowskiClosureOp`), constructs the induced topology of $\iota$-open sets
(`PaperLib.TopologicalSpace.kuratowskiInteriorTopology`), proves Kuratowski's interior recovery
and order isomorphism with `(TopologicalSpace X)ᵒᵈ`, and provides `[Nontrivial]` separation
witnesses on $\mathbb{R}$ and $\mathbb{Z}$.

## Main definitions

- `PaperLib.TopologicalSpace.IsKuratowskiInteriorOp`: Kuratowski interior operators
  ($\iota(X) = X$, $\iota(P) \subseteq P$, $\iota(\iota(P)) = \iota(P)$,
  $\iota(P \cap Q) = \iota(P) \cap \iota(Q)$) on `Set X`.
- `PaperLib.TopologicalSpace.dualSetOp`: complement duality $f^\#(s) := (f(s^c))^c$ on
  `Set X → Set X`.
- `PaperLib.TopologicalSpace.kuratowskiInteriorTopology`: topology of $\iota$-open sets
  $\{s \subseteq X \mid \iota(s) = s\}$.
- `PaperLib.TopologicalSpace.kuratowskiInteriorOrderIso`,
  `PaperLib.TopologicalSpace.kuratowskiInteriorClosureOrderIso`: order isomorphisms between
  Kuratowski interior operators on $X$ ordered pointwise by inclusion, `(TopologicalSpace X)ᵒᵈ`,
  and `{γ : Set X → Set X // TopologicalSpace.IsKuratowskiClosureOp γ}ᵒᵈ`.

## Main results

- `PaperLib.TopologicalSpace.IsKuratowskiInteriorOp.mono`,
  `PaperLib.TopologicalSpace.IsKuratowskiInteriorOp.biInter_finset`,
  `PaperLib.TopologicalSpace.IsKuratowskiInteriorOp.iInter_of_finite`,
  `PaperLib.TopologicalSpace.isKuratowskiInteriorOp_interior`,
  `PaperLib.TopologicalSpace.isKuratowskiInteriorOp_id`: monotonicity, finite-intersection
  preservation, interior-maximality equivalences, and instances for topological `interior` and
  `id`.
- `PaperLib.TopologicalSpace.isKuratowskiClosureOp_dualSetOp_iff`,
  `PaperLib.TopologicalSpace.isKuratowskiInteriorOp_dualSetOp_iff`: complement duality between
  Kuratowski interior and closure operators.
- `PaperLib.TopologicalSpace.kuratowskiInteriorTopology_eq_cechClosureTopology`,
  `PaperLib.TopologicalSpace.interior_kuratowskiInteriorTopology_eq`,
  `PaperLib.TopologicalSpace.kuratowskiInteriorTopology_interior`: compatibility with
  `TopologicalSpace.cechClosureTopology` and interior-topology recovery identities.
- `PaperLib.TopologicalSpace.exists_nontrivial_isKuratowskiInteriorOp`,
  `PaperLib.TopologicalSpace.exists_nontrivial_not_isKuratowskiInteriorOp`: non-degenerate
  separation witnesses on `ℝ` and `ℤ`.

## References

* R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN 3-88538-006-4 (Zbl 0684.54001).
* N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann, Paris;
  Addison-Wesley, Reading, Mass., 1966 (Zbl 0301.54001).
* Siddharth Namachivayam, *Topological Semantics for Common Inductive Knowledge*,
  arXiv:2602.06927 (2026) (source licensed under CC BY 4.0).

## Tags

Kuratowski interior operator, Kuratowski closure operator, topology, order isomorphism
-/

public section

open TopologicalSpace Set
open scoped Topology

namespace PaperLib.TopologicalSpace

/-! ### Kuratowski interior operators -/

section InteriorOperators

variable {X : Type*}

/-- A set operator $\iota : \mathcal{P}(X) \to \mathcal{P}(X)$ is a **Kuratowski interior
operator** if $\iota(X) = X$, $\iota(P) \subseteq P$ for every $P \subseteq X$,
$\iota(\iota(P)) = \iota(P)$ for every $P \subseteq X$, and
$\iota(P \cap Q) = \iota(P) \cap \iota(Q)$ for all $P, Q \subseteq X$. -/
def IsKuratowskiInteriorOp (ι : Set X → Set X) : Prop :=
  ι Set.univ = Set.univ ∧ (∀ P : Set X, ι P ⊆ P) ∧ (∀ P : Set X, ι (ι P) = ι P) ∧
    ∀ P Q : Set X, ι (P ∩ Q) = ι P ∩ ι Q

/-- Definitional equality unfolding `PaperLib.TopologicalSpace.IsKuratowskiInteriorOp`. -/
lemma isKuratowskiInteriorOp_def (ι : Set X → Set X) :
    IsKuratowskiInteriorOp ι =
      (ι Set.univ = Set.univ ∧ (∀ P : Set X, ι P ⊆ P) ∧ (∀ P : Set X, ι (ι P) = ι P) ∧
        ∀ P Q : Set X, ι (P ∩ Q) = ι P ∩ ι Q) := by rfl

/-- Unfolding iff characterization of `PaperLib.TopologicalSpace.IsKuratowskiInteriorOp`. -/
@[grind =]
lemma isKuratowskiInteriorOp_iff {ι : Set X → Set X} :
    IsKuratowskiInteriorOp ι ↔
      ι Set.univ = Set.univ ∧ (∀ P : Set X, ι P ⊆ P) ∧ (∀ P : Set X, ι (ι P) = ι P) ∧
        ∀ P Q : Set X, ι (P ∩ Q) = ι P ∩ ι Q := Iff.rfl

/-- Preservation of the ambient space by a Kuratowski interior operator: $\iota(X) = X$. -/
lemma IsKuratowskiInteriorOp.univ {ι : Set X → Set X} (hι : IsKuratowskiInteriorOp ι) :
    ι Set.univ = Set.univ := hι.1

/-- Contractivity of a Kuratowski interior operator: $\iota(P) \subseteq P$. -/
lemma IsKuratowskiInteriorOp.subset {ι : Set X → Set X} (hι : IsKuratowskiInteriorOp ι)
    (P : Set X) : ι P ⊆ P := hι.2.1 P

/-- Idempotence of a Kuratowski interior operator: $\iota(\iota(P)) = \iota(P)$. -/
lemma IsKuratowskiInteriorOp.idempotent {ι : Set X → Set X} (hι : IsKuratowskiInteriorOp ι)
    (P : Set X) : ι (ι P) = ι P := hι.2.2.1 P

/-- Binary intersection preservation of a Kuratowski interior operator:
$\iota(P \cap Q) = \iota(P) \cap \iota(Q)$. -/
lemma IsKuratowskiInteriorOp.inter {ι : Set X → Set X} (hι : IsKuratowskiInteriorOp ι)
    (P Q : Set X) : ι (P ∩ Q) = ι P ∩ ι Q := hι.2.2.2 P Q

/-- Every Kuratowski interior operator on $X$ is monotone with respect to inclusion. -/
lemma IsKuratowskiInteriorOp.mono {ι : Set X → Set X} (hι : IsKuratowskiInteriorOp ι) :
    Monotone ι :=
  fun P Q hPQ ↦ by
    have hi := hι.inter P Q
    rw [inter_eq_self_of_subset_left hPQ] at hi
    exact hi ▸ inter_subset_right

/-- Every Kuratowski interior operator fixes the empty set: $\iota(\emptyset) = \emptyset$. -/
lemma IsKuratowskiInteriorOp.empty {ι : Set X → Set X} (hι : IsKuratowskiInteriorOp ι) :
    ι ∅ = ∅ :=
  subset_empty_iff.mp (hι.subset ∅)

/-- Under a Kuratowski interior operator, $\iota(P) = X$ if and only if $P = X$. -/
lemma IsKuratowskiInteriorOp.eq_univ_iff {ι : Set X → Set X} (hι : IsKuratowskiInteriorOp ι)
    {P : Set X} : ι P = Set.univ ↔ P = Set.univ :=
  ⟨fun h ↦ univ_subset_iff.mp (h ▸ hι.subset P), fun h ↦ h ▸ hι.univ⟩

/-- Binary union superadditivity: $\iota(P) \cup \iota(Q) \subseteq \iota(P \cup Q)$. -/
lemma IsKuratowskiInteriorOp.subset_union {ι : Set X → Set X} (hι : IsKuratowskiInteriorOp ι)
    (P Q : Set X) : ι P ∪ ι Q ⊆ ι (P ∪ Q) :=
  union_subset (hι.mono subset_union_left) (hι.mono subset_union_right)

/-- Interior-maximality equivalence: $\iota(P) \subseteq Q \iff \iota(P) \subseteq \iota(Q)$. -/
lemma IsKuratowskiInteriorOp.subset_iff {ι : Set X → Set X} (hι : IsKuratowskiInteriorOp ι)
    {P Q : Set X} : ι P ⊆ Q ↔ ι P ⊆ ι Q :=
  ⟨fun h ↦ hι.idempotent P ▸ hι.mono h, fun h ↦ h.trans (hι.subset Q)⟩

/-- Whenever $\iota(O) = O$, one has $O \subseteq \iota(P) \iff O \subseteq P$. -/
lemma IsKuratowskiInteriorOp.subset_interior_iff {ι : Set X → Set X}
    (hι : IsKuratowskiInteriorOp ι) {O P : Set X} (hO : ι O = O) :
    O ⊆ ι P ↔ O ⊆ P :=
  ⟨fun h ↦ h.trans (hι.subset P), fun h ↦ hO ▸ hι.mono h⟩

/-- Every Kuratowski interior operator commutes with `Finset`-indexed intersections. -/
lemma IsKuratowskiInteriorOp.biInter_finset {α : Type*} {ι : Set X → Set X}
    (hι : IsKuratowskiInteriorOp ι) (s : Finset α) (f : α → Set X) :
    ι (⋂ i ∈ s, f i) = ⋂ i ∈ s, ι (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hι.univ]
  | insert a s _ ih => simp [hι.inter, ih]

/-- Every Kuratowski interior operator commutes with intersections indexed by a finite type
or sort. -/
lemma IsKuratowskiInteriorOp.iInter_of_finite {α : Sort*} [Finite α] {ι : Set X → Set X}
    (hι : IsKuratowskiInteriorOp ι) (f : α → Set X) :
    ι (⋂ i, f i) = ⋂ i, ι (f i) := by
  cases nonempty_fintype (PLift α)
  have h1 : ∀ g : α → Set X, (⋂ i, g i) = ⋂ x ∈ (Finset.univ : Finset (PLift α)), g x.down :=
    fun g ↦ by ext y; simp [PLift.forall]
  rw [h1 f, hι.biInter_finset, h1 (fun i ↦ ι (f i))]

/-- In any topological space $X$, topological `interior` is a Kuratowski interior operator. -/
theorem isKuratowskiInteriorOp_interior [TopologicalSpace X] :
    IsKuratowskiInteriorOp (interior : Set X → Set X) :=
  ⟨interior_univ, fun _ ↦ interior_subset, fun _ ↦ interior_interior, fun _ _ ↦ interior_inter⟩

/-- On any type $X$, the identity operator on $\mathcal{P}(X)$ is a Kuratowski interior
operator. -/
lemma isKuratowskiInteriorOp_id : IsKuratowskiInteriorOp (id : Set X → Set X) :=
  ⟨rfl, fun _ ↦ Subset.rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

end InteriorOperators

/-! ### Complement duality with Kuratowski closure operators -/

section Duality

variable {X : Type*}

/-- Complement dual of a set operator $f : \mathcal{P}(X) \to \mathcal{P}(X)$, defined by
$f^\#(s) := (f(s^c))^c$. -/
def dualSetOp (f : Set X → Set X) (s : Set X) : Set X :=
  (f sᶜ)ᶜ

/-- Definitional equality unfolding `PaperLib.TopologicalSpace.dualSetOp`. -/
lemma dualSetOp_def :
    (dualSetOp : (Set X → Set X) → Set X → Set X) = fun f s ↦ (f sᶜ)ᶜ := by rfl

/-- Pointwise evaluation of `PaperLib.TopologicalSpace.dualSetOp`. -/
lemma dualSetOp_apply (f : Set X → Set X) (s : Set X) :
    dualSetOp f s = (f sᶜ)ᶜ := by rfl

/-- Complement duality is an involution on $\mathcal{P}(X) \to \mathcal{P}(X)$. -/
@[simp]
lemma dualSetOp_dualSetOp (f : Set X → Set X) :
    dualSetOp (dualSetOp f) = f := by
  funext s
  simp [dualSetOp_apply]

/-- `PaperLib.TopologicalSpace.dualSetOp` is an involutive map on `Set X → Set X`. -/
lemma dualSetOp_involutive :
    Function.Involutive (dualSetOp : (Set X → Set X) → Set X → Set X) :=
  dualSetOp_dualSetOp

/-- `PaperLib.TopologicalSpace.dualSetOp` is injective on `Set X → Set X`. -/
lemma dualSetOp_injective :
    Function.Injective (dualSetOp : (Set X → Set X) → Set X → Set X) :=
  dualSetOp_involutive.injective

/-- Equality of complement duals is equivalent to equality of the underlying operators. -/
@[simp]
lemma dualSetOp_eq_iff {f g : Set X → Set X} :
    dualSetOp f = dualSetOp g ↔ f = g :=
  dualSetOp_injective.eq_iff

/-- The complement dual of the identity operator is the identity operator. -/
@[simp]
lemma dualSetOp_id : dualSetOp (id : Set X → Set X) = id := by
  funext s
  simp [dualSetOp_apply]

/-- In any topological space $X$, the complement dual of `interior` is `closure`. -/
lemma dualSetOp_interior [TopologicalSpace X] :
    dualSetOp (interior : Set X → Set X) = closure := by
  funext s
  rw [dualSetOp_apply, interior_compl, compl_compl]

/-- In any topological space $X$, the complement dual of `closure` is `interior`. -/
lemma dualSetOp_closure [TopologicalSpace X] :
    dualSetOp (closure : Set X → Set X) = interior := by
  funext s
  rw [dualSetOp_apply, closure_compl, compl_compl]

/-- Complement duality reverses the pointwise inclusion order on `Set X → Set X`. -/
lemma dualSetOp_le_iff {f g : Set X → Set X} :
    dualSetOp f ≤ dualSetOp g ↔ g ≤ f := by
  constructor
  · intro h s
    have hs := compl_subset_compl.mp (h sᶜ)
    simpa only [compl_compl] using hs
  · intro h s
    exact compl_subset_compl.mpr (h sᶜ)

/-- A set operator $\iota$ is a Kuratowski interior operator if and only if its complement dual
`dualSetOp ι` is a Kuratowski closure operator. -/
theorem isKuratowskiClosureOp_dualSetOp_iff {ι : Set X → Set X} :
    IsKuratowskiClosureOp (dualSetOp ι) ↔ IsKuratowskiInteriorOp ι := by
  rw [isKuratowskiClosureOp_iff, isCechClosureOp_iff, isKuratowskiInteriorOp_iff]
  simp only [dualSetOp_apply]
  constructor
  · rintro ⟨⟨huniv, hsub, hunion⟩, hidem⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [compl_empty] at huniv
      exact compl_empty_iff.mp huniv
    · intro P
      simpa [compl_compl] using compl_subset_compl.mpr (hsub Pᶜ)
    · intro P
      have h := congrArg compl (hidem Pᶜ)
      simpa [compl_compl] using h
    · intro P Q
      have h := congrArg compl (hunion Pᶜ Qᶜ)
      simpa [compl_union, compl_inter, compl_compl] using h
  · rintro ⟨huniv, hsub, hidem, hinter⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [compl_empty, huniv, compl_univ]
    · intro A
      exact subset_compl_comm.mp (hsub Aᶜ)
    · intro A B
      rw [compl_union, hinter, compl_inter]
    · intro A
      rw [compl_compl, hidem Aᶜ]

/-- A set operator $\gamma$ is a Kuratowski closure operator if and only if its complement dual
`dualSetOp γ` is a Kuratowski interior operator. -/
theorem isKuratowskiInteriorOp_dualSetOp_iff {γ : Set X → Set X} :
    IsKuratowskiInteriorOp (dualSetOp γ) ↔ IsKuratowskiClosureOp γ := by
  rw [← isKuratowskiClosureOp_dualSetOp_iff, dualSetOp_dualSetOp]

/-- The complement dual of a Kuratowski interior operator is a Kuratowski closure operator. -/
lemma IsKuratowskiInteriorOp.dualSetOp {ι : Set X → Set X} (hι : IsKuratowskiInteriorOp ι) :
    IsKuratowskiClosureOp (PaperLib.TopologicalSpace.dualSetOp ι) :=
  isKuratowskiClosureOp_dualSetOp_iff.mpr hι

/-- The complement dual of a Kuratowski closure operator is a Kuratowski interior operator. -/
lemma IsKuratowskiClosureOp.dualSetOp {γ : Set X → Set X} (hγ : IsKuratowskiClosureOp γ) :
    IsKuratowskiInteriorOp (PaperLib.TopologicalSpace.dualSetOp γ) :=
  isKuratowskiInteriorOp_dualSetOp_iff.mpr hγ

end Duality

/-! ### Induced topology and Kuratowski's interior-topology order isomorphism -/

section InducedTopologyAndOrderIso

variable {X : Type*}

/-- Given a Kuratowski interior operator $\iota : \mathcal{P}(X) \to \mathcal{P}(X)$,
`kuratowskiInteriorTopology ι hι` is the topology on $X$ whose open sets are the $\iota$-open
subsets $\{s \subseteq X \mid \iota(s) = s\}$. -/
@[instance_reducible]
def kuratowskiInteriorTopology (ι : Set X → Set X) (hι : IsKuratowskiInteriorOp ι) :
    TopologicalSpace X where
  IsOpen s := ι s = s
  isOpen_univ := hι.univ
  isOpen_inter _ _ hs ht := (hι.inter _ _).trans (congrArg₂ (· ∩ ·) hs ht)
  isOpen_sUnion S hS := Subset.antisymm (hι.subset (⋃₀ S))
    (sUnion_subset fun s hs ↦ (hS s hs) ▸ hι.mono (subset_sUnion_of_mem hs))

/-- Definitional equality unfolding `PaperLib.TopologicalSpace.kuratowskiInteriorTopology`. -/
lemma kuratowskiInteriorTopology_def (ι : Set X → Set X) (hι : IsKuratowskiInteriorOp ι) :
    kuratowskiInteriorTopology ι hι =
      { IsOpen := fun s ↦ ι s = s
        isOpen_univ := hι.univ
        isOpen_inter := fun _ _ hs ht ↦ (hι.inter _ _).trans (congrArg₂ (· ∩ ·) hs ht)
        isOpen_sUnion := fun S hS ↦ Subset.antisymm (hι.subset (⋃₀ S))
          (sUnion_subset fun s hs ↦ (hS s hs) ▸ hι.mono (subset_sUnion_of_mem hs)) } := by rfl

/-- A subset $s \subseteq X$ is open in `kuratowskiInteriorTopology ι hι` iff $\iota(s) = s$. -/
@[simp]
lemma isOpen_kuratowskiInteriorTopology_iff {ι : Set X → Set X}
    (hι : IsKuratowskiInteriorOp ι) (s : Set X) :
    @IsOpen X (kuratowskiInteriorTopology ι hι) s ↔ ι s = s := by rfl

/-- A subset $s \subseteq X$ is open in `kuratowskiInteriorTopology ι hι` iff
$s \subseteq \iota(s)$. -/
lemma isOpen_kuratowskiInteriorTopology_iff_subset {ι : Set X → Set X}
    (hι : IsKuratowskiInteriorOp ι) (s : Set X) :
    @IsOpen X (kuratowskiInteriorTopology ι hι) s ↔ s ⊆ ι s := by
  rw [isOpen_kuratowskiInteriorTopology_iff]
  exact ⟨fun h ↦ h.symm.subset, fun h ↦ Subset.antisymm (hι.subset s) h⟩

/-- A subset $s \subseteq X$ is closed in `kuratowskiInteriorTopology ι hι` iff
$\iota(s^c) = s^c$. -/
lemma isClosed_kuratowskiInteriorTopology_iff {ι : Set X → Set X}
    (hι : IsKuratowskiInteriorOp ι) (s : Set X) :
    @IsClosed X (kuratowskiInteriorTopology ι hι) s ↔ ι sᶜ = sᶜ := by
  let _ : TopologicalSpace X := kuratowskiInteriorTopology ι hι
  rw [← isOpen_compl_iff, isOpen_kuratowskiInteriorTopology_iff]

/-- The topology induced by a Kuratowski interior operator $\iota$ equals the Čech/Kuratowski
closure topology induced by its complement dual `dualSetOp ι`. -/
theorem kuratowskiInteriorTopology_eq_cechClosureTopology {ι : Set X → Set X}
    (hι : IsKuratowskiInteriorOp ι) :
    kuratowskiInteriorTopology ι hι =
      cechClosureTopology (dualSetOp ι) hι.dualSetOp.isCechClosureOp := by
  rw [_root_.TopologicalSpace.ext_iff]
  intro s
  rw [isOpen_kuratowskiInteriorTopology_iff, isOpen_cechClosureTopology_iff, dualSetOp_apply,
    compl_compl, compl_inj_iff]

/-- Pointwise dominance $\iota_1 \le \iota_2$ between Kuratowski interior operators reverses the
refinement order on induced topologies:
`kuratowskiInteriorTopology ι₂ hι₂ ≤ kuratowskiInteriorTopology ι₁ hι₁`. -/
lemma kuratowskiInteriorTopology_antitone {ι₁ ι₂ : Set X → Set X}
    (hι₁ : IsKuratowskiInteriorOp ι₁) (hι₂ : IsKuratowskiInteriorOp ι₂)
    (hle : ∀ P : Set X, ι₁ P ⊆ ι₂ P) :
    kuratowskiInteriorTopology ι₂ hι₂ ≤ kuratowskiInteriorTopology ι₁ hι₁ := by
  intro U hU
  rw [isOpen_kuratowskiInteriorTopology_iff] at hU ⊢
  exact Subset.antisymm (hι₂.subset U) (hU.symm.subset.trans (hle U))

/-- **Kuratowski's interior-topology theorem**: if $\iota$ is a Kuratowski interior operator on
$X$, then topological interior in `kuratowskiInteriorTopology ι hι` coincides with $\iota$. -/
theorem interior_kuratowskiInteriorTopology_eq {ι : Set X → Set X}
    (hι : IsKuratowskiInteriorOp ι) (P : Set X) :
    @interior X (kuratowskiInteriorTopology ι hι) P = ι P := by
  let _ : TopologicalSpace X := kuratowskiInteriorTopology ι hι
  refine Subset.antisymm ?_ ?_
  · have hopen : IsOpen (interior P) := isOpen_interior
    rw [isOpen_kuratowskiInteriorTopology_iff] at hopen
    exact hopen ▸ hι.mono interior_subset
  · exact interior_maximal (hι.subset P)
      ((isOpen_kuratowskiInteriorTopology_iff hι _).mpr (hι.idempotent P))

/-- **Kuratowski's interior-topology recovery**: on any topological space $(X, t)$, the topology
`kuratowskiInteriorTopology` induced by the topological interior operator of $t$ equals $t$. -/
theorem kuratowskiInteriorTopology_interior (t : TopologicalSpace X) :
    kuratowskiInteriorTopology (@interior X t) (@isKuratowskiInteriorOp_interior X t) = t := by
  rw [_root_.TopologicalSpace.ext_iff]
  intro s
  rw [isOpen_kuratowskiInteriorTopology_iff, @interior_eq_iff_isOpen X t]

/-- **Kuratowski's interior-topology order isomorphism**: Kuratowski interior operators on $X$
ordered pointwise by inclusion (`ι₁ ≤ ι₂` iff `∀ P, ι₁ P ⊆ ι₂ P`) correspond order-isomorphically
to `(TopologicalSpace X)ᵒᵈ`, i.e., topologies on $X$ ordered by inverse refinement (`t₁` is
coarser than `t₂` iff every `t₁`-open set is `t₂`-open). -/
def kuratowskiInteriorOrderIso (X : Type*) :
    {ι : Set X → Set X // IsKuratowskiInteriorOp ι} ≃o (TopologicalSpace X)ᵒᵈ where
  toFun ι := OrderDual.toDual (kuratowskiInteriorTopology ι.val ι.property)
  invFun t :=
    ⟨@interior X (OrderDual.ofDual t), @isKuratowskiInteriorOp_interior X (OrderDual.ofDual t)⟩
  left_inv := fun ⟨_, hι⟩ ↦ Subtype.ext (funext (interior_kuratowskiInteriorTopology_eq hι))
  right_inv t := kuratowskiInteriorTopology_interior (OrderDual.ofDual t)
  map_rel_iff' {ι₁ ι₂} := ⟨fun h P ↦ by
      have hopen : @IsOpen X (kuratowskiInteriorTopology ι₂.val ι₂.property) (ι₁.val P) :=
        h (ι₁.val P) ((isOpen_kuratowskiInteriorTopology_iff ι₁.property _).mpr
            (ι₁.property.idempotent P))
      rw [isOpen_kuratowskiInteriorTopology_iff] at hopen
      exact hopen ▸ ι₂.property.mono (ι₁.property.subset P),
    fun h ↦ kuratowskiInteriorTopology_antitone ι₁.property ι₂.property h⟩

/-- Definitional unfolding of `PaperLib.TopologicalSpace.kuratowskiInteriorOrderIso`. -/
lemma kuratowskiInteriorOrderIso_def (X : Type*) :
    (kuratowskiInteriorOrderIso X :
      {ι : Set X → Set X // IsKuratowskiInteriorOp ι} → (TopologicalSpace X)ᵒᵈ) =
      fun ι ↦ OrderDual.toDual (kuratowskiInteriorTopology ι.val ι.property) := by rfl

/-- Forward evaluation of `PaperLib.TopologicalSpace.kuratowskiInteriorOrderIso`. -/
@[simp]
lemma kuratowskiInteriorOrderIso_apply (ι : {ι : Set X → Set X // IsKuratowskiInteriorOp ι}) :
    kuratowskiInteriorOrderIso X ι =
        OrderDual.toDual (kuratowskiInteriorTopology ι.val ι.property) := by
  rfl

/-- Inverse evaluation of `PaperLib.TopologicalSpace.kuratowskiInteriorOrderIso` as a subtype
element. -/
lemma kuratowskiInteriorOrderIso_symm_apply (t : (TopologicalSpace X)ᵒᵈ) :
    (kuratowskiInteriorOrderIso X).symm t =
      ⟨@interior X (OrderDual.ofDual t),
        @isKuratowskiInteriorOp_interior X (OrderDual.ofDual t)⟩ := by rfl

/-- Underlying interior operator of
`(PaperLib.TopologicalSpace.kuratowskiInteriorOrderIso X).symm t`. -/
@[simp]
lemma coe_kuratowskiInteriorOrderIso_symm_apply (t : (TopologicalSpace X)ᵒᵈ) :
    ((kuratowskiInteriorOrderIso X).symm t : Set X → Set X) =
      @interior X (OrderDual.ofDual t) := by rfl

/-- **Kuratowski's interior-closure duality order isomorphism**: complement duality `dualSetOp`
forms an order isomorphism between Kuratowski interior operators on $X$ and the order dual of
Kuratowski closure operators on $X$. -/
def kuratowskiInteriorClosureOrderIso (X : Type*) :
    {ι : Set X → Set X // IsKuratowskiInteriorOp ι} ≃o
      {γ : Set X → Set X // IsKuratowskiClosureOp γ}ᵒᵈ where
  toFun ι := OrderDual.toDual ⟨dualSetOp ι.val, ι.property.dualSetOp⟩
  invFun γ :=
    ⟨dualSetOp (OrderDual.ofDual γ).val, IsKuratowskiClosureOp.dualSetOp
        (OrderDual.ofDual γ).property⟩
  left_inv := fun ⟨ι, _⟩ ↦ Subtype.ext (dualSetOp_dualSetOp ι)
  right_inv := fun γ ↦ Subtype.ext (dualSetOp_dualSetOp (OrderDual.ofDual γ).val)
  map_rel_iff' {ι₁ ι₂} := by
    change dualSetOp ι₂.val ≤ dualSetOp ι₁.val ↔ ι₁.val ≤ ι₂.val
    exact dualSetOp_le_iff

/-- Definitional unfolding of `PaperLib.TopologicalSpace.kuratowskiInteriorClosureOrderIso`. -/
lemma kuratowskiInteriorClosureOrderIso_def (X : Type*) :
    (kuratowskiInteriorClosureOrderIso X :
      {ι : Set X → Set X // IsKuratowskiInteriorOp ι} →
        {γ : Set X → Set X // IsKuratowskiClosureOp γ}ᵒᵈ) =
      fun ι ↦ OrderDual.toDual ⟨dualSetOp ι.val, ι.property.dualSetOp⟩ := by rfl

/-- Forward evaluation of `PaperLib.TopologicalSpace.kuratowskiInteriorClosureOrderIso`. -/
@[simp]
lemma kuratowskiInteriorClosureOrderIso_apply
    (ι : {ι : Set X → Set X // IsKuratowskiInteriorOp ι}) :
    kuratowskiInteriorClosureOrderIso X ι =
      OrderDual.toDual ⟨dualSetOp ι.val, ι.property.dualSetOp⟩ := by rfl

/-- Inverse evaluation of `PaperLib.TopologicalSpace.kuratowskiInteriorClosureOrderIso`. -/
lemma kuratowskiInteriorClosureOrderIso_symm_apply
    (γ : {γ : Set X → Set X // IsKuratowskiClosureOp γ}ᵒᵈ) :
    (kuratowskiInteriorClosureOrderIso X).symm γ =
      ⟨dualSetOp (OrderDual.ofDual γ).val,
        IsKuratowskiClosureOp.dualSetOp (OrderDual.ofDual γ).property⟩ := by rfl

/-- Underlying interior operator of
`(PaperLib.TopologicalSpace.kuratowskiInteriorClosureOrderIso X).symm γ`. -/
@[simp]
lemma coe_kuratowskiInteriorClosureOrderIso_symm_apply
    (γ : {γ : Set X → Set X // IsKuratowskiClosureOp γ}ᵒᵈ) :
    ((kuratowskiInteriorClosureOrderIso X).symm γ : Set X → Set X) =
      dualSetOp (OrderDual.ofDual γ).val := by rfl

end InducedTopologyAndOrderIso

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

private def intStepShrinking (P : Set ℤ) : Set ℤ :=
  {k : ℤ | k ∈ P ∧ k - 1 ∈ P ∧ k + 1 ∈ P}

private lemma not_isKuratowskiInteriorOp_intStepShrinking :
    ¬ IsKuratowskiInteriorOp intStepShrinking := fun h ↦ by
  let S : Set ℤ := Icc (-1 : ℤ) 1
  have h0 : (0 : ℤ) ∈ intStepShrinking S := by
    simp [intStepShrinking, S]
  have hm1 : (-1 : ℤ) ∉ intStepShrinking S := by
    simp [intStepShrinking, S]
  have h00 : (0 : ℤ) ∉ intStepShrinking (intStepShrinking S) := fun hmem ↦
    hm1 (by simpa [intStepShrinking] using hmem.2.1)
  rw [h.idempotent] at h00
  exact h00 h0

/-- There exists a nontrivial carrier $X$ and a Kuratowski interior operator on $X$ distinct from
the identity operator (namely Euclidean `interior` on $\mathbb{R}$, where
$0 \in [0, 1] \setminus \mathrm{int}([0, 1])$). -/
theorem exists_nontrivial_isKuratowskiInteriorOp :
    ∃ (X : Type) (_ : Nontrivial X) (ι : Set X → Set X),
      IsKuratowskiInteriorOp ι ∧ ι ≠ id := by
  refine ⟨ℝ, inferInstance, interior, isKuratowskiInteriorOp_interior, fun h ↦ ?_⟩
  have hmem : (0 : ℝ) ∈ interior (Icc (0 : ℝ) 1) := by
    rw [h]
    exact left_mem_Icc.mpr zero_le_one
  rw [interior_Icc] at hmem
  exact lt_irrefl (0 : ℝ) hmem.1

/-- There exists a nontrivial carrier $X$ and a set operator on $X$ that is not a Kuratowski
interior operator (namely unit-step shrinking on $\mathbb{Z}$, which satisfies
$\iota(\mathbb{Z}) = \mathbb{Z}$, $\iota(P) \subseteq P$, and binary intersection preservation
while failing idempotence). -/
theorem exists_nontrivial_not_isKuratowskiInteriorOp :
    ∃ (X : Type) (_ : Nontrivial X) (ι : Set X → Set X), ¬ IsKuratowskiInteriorOp ι :=
  ⟨ℤ, inferInstance, intStepShrinking, not_isKuratowskiInteriorOp_intStepShrinking⟩

end Witnesses

end PaperLib.TopologicalSpace
