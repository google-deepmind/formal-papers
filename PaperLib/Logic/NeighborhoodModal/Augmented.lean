module

public import PaperLib.Logic.NeighborhoodModal.Defs
public import Mathlib.Order.Antichain

import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Minimal

/-!
# Augmented Neighborhood Frames, Non-Monotonic Cores, and Relational Representation

This module develops the Scott–Montague, Chellas, and Pacuit theory of local neighborhood cores,
closure conditions, augmented frames, non-monotonic cores, core-completeness, and the canonical
equivalence between augmented neighborhood frames and relational Kripke frames (`SetRel W W`):

- **Local neighborhood cores**: for any neighborhood frame $F = (W, \bm{\Box})$ and world $w \in W$,
  `NeighborhoodFrame.core F w` is the intersection $\bigcap N_F(w)$ of all neighborhoods of $w$,
  satisfying $v \in c_F(w) \iff \forall X \subseteq W,\; w \in \bm{\Box} X \to v \in X$ and
  transporting naturally along bijections `e : W₁ ≃ W₂`.
- **Closure properties and augmented frames**: binary and nonempty finite union closure
  (`NeighborhoodFrame.IsUnionClosed`), complement closure (`NeighborhoodFrame.IsComplClosed`),
  core containment (`NeighborhoodFrame.ContainsCore`) together with automatic core containment on
  finite regular frames validating $\Box \top$ (`NeighborhoodFrame.ContainsCore.of_finite`), and
  augmented frames (`NeighborhoodFrame.IsAugmented`) characterized by
  $w \in \bm{\Box} X \iff c_F(w) \subseteq X$.
- **Non-monotonic cores and core-completeness**: Pacuit's minimal-neighborhood core
  `NeighborhoodFrame.nonMonotonicCore F w` consisting of the $\subseteq$-minimal elements of
  $N_F(w)$, its $\subseteq$-antichain property (`NeighborhoodFrame.isAntichain_nonMonotonicCore`),
  collapse to `{F.core w}` under core containment, and `NeighborhoodFrame.IsCoreComplete` (holding
  for all finite frames and all augmented frames).
- **Relational equivalence and modal invariance**: the core-induced accessibility relation
  `NeighborhoodFrame.toSetRel`, the bijection `NeighborhoodFrame.equivAugmentedSetRel` between
  `{F : NeighborhoodFrame W // F.IsAugmented}` and `SetRel W W`, relational reflexivity and
  transitivity preservation, and truth-set / satisfaction coincidence
  (`NeighborhoodFrame.IsAugmented.nbhdTruthSet_eq_truthSet`,
  `NeighborhoodFrame.IsAugmented.nbhdSatisfies_iff_satisfies`).
- **Sharpness on infinite carriers**: the cofinite neighborhood frame
  `NeighborhoodFrame.cofiniteFrame` on $\mathbb{N}$ is monotonic, regular, and union-closed with
  $\bm{\Box} \mathbb{N} = \mathbb{N}$, yet fails core containment, augmentedness, and
  core-completeness, showing that `[Finite W]` in `ContainsCore.of_finite` and
  `isCoreComplete_of_finite` cannot be omitted.

## Main declarations

- `NeighborhoodFrame.core`, `NeighborhoodFrame.mem_core_iff`,
  `NeighborhoodFrame.core_subset_of_mem_box`, `NeighborhoodFrame.core_mapEquiv`: local neighborhood
  core and basic properties.
- `NeighborhoodFrame.IsUnionClosed`, `NeighborhoodFrame.IsComplClosed`,
  `NeighborhoodFrame.ContainsCore`, `NeighborhoodFrame.ContainsCore.of_finite`,
  `NeighborhoodFrame.IsAugmented`, `NeighborhoodFrame.IsAugmented.mem_box_iff_core_subset`,
  `NeighborhoodFrame.isAugmented_iff_forall_mem_box_iff_core_subset`: closure conditions and
  augmented frames.
- `NeighborhoodFrame.nonMonotonicCore`, `NeighborhoodFrame.isAntichain_nonMonotonicCore`,
  `NeighborhoodFrame.IsAugmented.nonMonotonicCore_eq_singleton_core`,
  `NeighborhoodFrame.IsCoreComplete`, `NeighborhoodFrame.isCoreComplete_of_finite`,
  `NeighborhoodFrame.IsAugmented.isCoreComplete`: non-monotonic cores and core-completeness.
- `NeighborhoodFrame.toSetRel`, `NeighborhoodFrame.equivAugmentedSetRel`,
  `NeighborhoodFrame.IsAugmented.nbhdTruthSet_eq_truthSet`,
  `NeighborhoodFrame.IsAugmented.nbhdSatisfies_iff_satisfies`: Chellas–Pacuit equivalence between
  augmented neighborhood frames and binary accessibility relations.
- `NeighborhoodFrame.cofiniteFrame`, `NeighborhoodFrame.not_containsCore_cofiniteFrame`,
  `NeighborhoodFrame.not_isAugmented_cofiniteFrame`,
  `NeighborhoodFrame.not_isCoreComplete_cofiniteFrame`: infinite cofinite sharpness counterexample.

## References

* Nino Guallart, *Modal Semantics for Reasoning with Probability and Uncertainty*,
  arXiv:2404.15461 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u w

namespace NeighborhoodFrame

variable {W : Type w}

/-! ### Local Neighborhood Core -/

/-- The local neighborhood core $c_F(w) = \bigcap N_F(w)$ of a world `w` in a neighborhood frame
`F`, equal to the intersection of all neighborhoods of `w`. -/
def core (F : NeighborhoodFrame W) (w : W) : Set W := ⋂₀ F.toLocal w

/-- Definitional expansion of `NeighborhoodFrame.core`. -/
lemma core_def (F : NeighborhoodFrame W) (w : W) : F.core w = ⋂₀ F.toLocal w := rfl

/-- A world `v` belongs to `F.core w` if and only if `v ∈ X` for every subset `X` with
`w ∈ F.box X`. -/
@[simp, grind =] theorem mem_core_iff {F : NeighborhoodFrame W} {w v : W} :
    v ∈ F.core w ↔ ∀ X : Set W, w ∈ F.box X → v ∈ X := by
  simp [core]

/-- Every subset `X` satisfying `w ∈ F.box X` contains `F.core w`. -/
theorem core_subset_of_mem_box {F : NeighborhoodFrame W} {w : W} {X : Set W}
    (hw : w ∈ F.box X) : F.core w ⊆ X :=
  fun _ hv ↦ mem_core_iff.mp hv X hw

/-- Every local neighborhood `X ∈ F.toLocal w` contains `F.core w`. -/
theorem core_subset_of_mem_toLocal {F : NeighborhoodFrame W} {w : W} {X : Set W}
    (hw : X ∈ F.toLocal w) : F.core w ⊆ X :=
  core_subset_of_mem_box (mem_toLocal_iff.mp hw)

/-- Transport of the local neighborhood core along a bijection `e : W₁ ≃ W₂`. -/
theorem core_mapEquiv {W₁ W₂ : Type*} (e : W₁ ≃ W₂) (F : NeighborhoodFrame W₁) (w : W₂) :
    (F.mapEquiv e).core w = e '' F.core (e.symm w) := by
  ext v
  simp only [mem_core_iff, mem_mapEquiv_box_iff, Set.mem_image]
  constructor
  · intro h
    refine ⟨e.symm v, fun Y hY ↦ ?_, e.apply_symm_apply v⟩
    have hv : v ∈ e '' Y := h (e '' Y) (by simpa [Set.preimage_image_eq _ e.injective] using hY)
    rcases hv with ⟨u, hu, huv⟩
    have heq : u = e.symm v := by
      apply e.injective
      rw [huv, e.apply_symm_apply]
    exact heq ▸ hu
  · rintro ⟨u, hu, rfl⟩ X hX
    exact hu (e ⁻¹' X) hX

/-! ### Closure Properties and Augmented Frames -/

/-- A neighborhood frame $(W, \bm{\Box})$ is *union-closed* if $\bm{\Box} X \cap \bm{\Box} Y
\subseteq \bm{\Box}(X \cup Y)$ for all $X, Y \subseteq W$. -/
def IsUnionClosed (F : NeighborhoodFrame W) : Prop :=
  ∀ X Y : Set W, F.box X ∩ F.box Y ⊆ F.box (X ∪ Y)

/-- Definitional expansion of `NeighborhoodFrame.IsUnionClosed`. -/
lemma isUnionClosed_def (F : NeighborhoodFrame W) :
    F.IsUnionClosed = ∀ X Y : Set W, F.box X ∩ F.box Y ⊆ F.box (X ∪ Y) := rfl

/-- Characterization of `NeighborhoodFrame.IsUnionClosed`. -/
@[simp, grind =] theorem isUnionClosed_iff {F : NeighborhoodFrame W} :
    F.IsUnionClosed ↔ ∀ X Y : Set W, F.box X ∩ F.box Y ⊆ F.box (X ∪ Y) := Iff.rfl

/-- Union closure extends to every nonempty finite family of subsets:
$\bigcap_{i \in s} \bm{\Box} X_i \subseteq \bm{\Box}(\bigcup_{i \in s} X_i)$ for nonempty
`s : Finset ι`. -/
theorem IsUnionClosed.biUnion_subset {ι : Type*} {F : NeighborhoodFrame W} (hu : F.IsUnionClosed)
    {s : Finset ι} (hs : s.Nonempty) (X : ι → Set W) :
    (⋂ i ∈ s, F.box (X i)) ⊆ F.box (⋃ i ∈ s, X i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro w hw
    have hset : (⋃ i ∈ ({a} : Finset ι), X i) = X a := by ext u; simp
    rw [hset]
    simp only [Set.mem_iInter] at hw
    exact hw a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    intro w hw
    have hset : (⋃ i ∈ Finset.cons a t ha, X i) = X a ∪ ⋃ i ∈ t, X i := by
      ext u
      simp only [Set.mem_iUnion, Finset.mem_cons, Set.mem_union]
      exact ⟨fun ⟨i, hi, hu⟩ ↦ hi.elim (fun e ↦ Or.inl (e ▸ hu)) (fun hit ↦ Or.inr ⟨i, hit, hu⟩),
        fun h ↦ h.elim (fun h1 ↦ ⟨a, Or.inl rfl, h1⟩)
          (fun ⟨i, hit, h2⟩ ↦ ⟨i, Or.inr hit, h2⟩)⟩
    rw [hset]
    simp only [Set.mem_iInter] at hw
    have hwa : w ∈ F.box (X a) := hw a (Finset.mem_cons_self a t)
    have hwt : w ∈ ⋂ i ∈ t, F.box (X i) := by
      simp only [Set.mem_iInter]
      exact fun i hi ↦ hw i (Finset.mem_cons_of_mem hi)
    exact hu (X a) (⋃ i ∈ t, X i) ⟨hwa, ih hwt⟩

/-- Every monotonic neighborhood frame is union-closed. -/
theorem IsMonotonic.isUnionClosed {F : NeighborhoodFrame W} (hmon : F.IsMonotonic) :
    F.IsUnionClosed :=
  fun _ _ _ hw ↦ hmon Set.subset_union_left hw.1

/-- Transport of union closure along a bijection `e : W₁ ≃ W₂`. -/
theorem isUnionClosed_mapEquiv_iff {W₁ W₂ : Type*} (e : W₁ ≃ W₂) (F : NeighborhoodFrame W₁) :
    (F.mapEquiv e).IsUnionClosed ↔ F.IsUnionClosed := by
  constructor
  · intro h X Y w ⟨hwX, hwY⟩
    have hmem : e w ∈ (F.mapEquiv e).box (e '' X ∪ e '' Y) := h (e '' X) (e '' Y)
      ⟨by rw [mem_mapEquiv_box_iff]; simpa [Set.preimage_image_eq _ e.injective] using hwX,
       by rw [mem_mapEquiv_box_iff]; simpa [Set.preimage_image_eq _ e.injective] using hwY⟩
    rw [mem_mapEquiv_box_iff, Set.preimage_union, Set.preimage_image_eq _ e.injective,
      Set.preimage_image_eq _ e.injective] at hmem
    simpa using hmem
  · intro h X Y w ⟨hwX, hwY⟩
    rw [mem_mapEquiv_box_iff] at hwX hwY ⊢
    exact h (e ⁻¹' X) (e ⁻¹' Y) ⟨hwX, hwY⟩

/-- Modal frame correspondence for union closure:
$F \models (\Box p \land \Box q) \to \Box(p \lor q) \iff F$ is union-closed (for $p \ne q$). -/
theorem isUnionClosed_iff_valid {K : Type u} {p q : K} (hpq : p ≠ q) (F : NeighborhoodFrame W) :
    (((ModalFormula.var p).box.and (ModalFormula.var q).box).nbhdImp
      ((ModalFormula.var p).or (ModalFormula.var q)).box).NbhdValidOnFrame F ↔
      F.IsUnionClosed := by
  classical
  constructor
  · intro h X Y w ⟨hwX, hwY⟩
    let V : K → Set W := fun k ↦ if k = p then X else Y
    have hVp : V p = X := by simp [V]
    have hVq : V q = Y := by simp [V, hpq.symm]
    have hv := ModalFormula.nbhdSatisfies_nbhdImp.mp (h V w)
    simp only [ModalFormula.nbhdSatisfies_and, ModalFormula.nbhdSatisfies_box,
      ModalFormula.nbhdTruthSet_or, ModalFormula.nbhdTruthSet_var, hVp, hVq] at hv
    exact hv ⟨hwX, hwY⟩
  · intro h V w
    rw [ModalFormula.nbhdSatisfies_nbhdImp]
    intro hw
    simp only [ModalFormula.nbhdSatisfies_and, ModalFormula.nbhdSatisfies_box,
      ModalFormula.nbhdTruthSet_or, ModalFormula.nbhdTruthSet_var] at hw ⊢
    exact h (V p) (V q) hw

/-- A neighborhood frame $(W, \bm{\Box})$ is *complement-closed* if $\bm{\Box} X \subseteq
\bm{\Box} X^c$ for all $X \subseteq W$. -/
def IsComplClosed (F : NeighborhoodFrame W) : Prop :=
  ∀ X : Set W, F.box X ⊆ F.box Xᶜ

/-- Definitional expansion of `NeighborhoodFrame.IsComplClosed`. -/
lemma isComplClosed_def (F : NeighborhoodFrame W) :
    F.IsComplClosed = ∀ X : Set W, F.box X ⊆ F.box Xᶜ := rfl

/-- Characterization of `NeighborhoodFrame.IsComplClosed`. -/
@[simp, grind =] theorem isComplClosed_iff {F : NeighborhoodFrame W} :
    F.IsComplClosed ↔ ∀ X : Set W, F.box X ⊆ F.box Xᶜ := Iff.rfl

/-- In a complement-closed neighborhood frame, $\bm{\Box} X^c = \bm{\Box} X$ for every subset
$X \subseteq W$. -/
theorem IsComplClosed.box_compl_eq {F : NeighborhoodFrame W} (hc : F.IsComplClosed) (X : Set W) :
    F.box Xᶜ = F.box X := by
  apply Set.Subset.antisymm
  · simpa only [compl_compl] using hc Xᶜ
  · exact hc X

/-- Transport of complement closure along a bijection `e : W₁ ≃ W₂`. -/
theorem isComplClosed_mapEquiv_iff {W₁ W₂ : Type*} (e : W₁ ≃ W₂) (F : NeighborhoodFrame W₁) :
    (F.mapEquiv e).IsComplClosed ↔ F.IsComplClosed := by
  constructor
  · intro h X w hw
    have hmem : e w ∈ (F.mapEquiv e).box (e '' X)ᶜ := h (e '' X)
      (by rw [mem_mapEquiv_box_iff]; simpa [Set.preimage_image_eq _ e.injective] using hw)
    rw [mem_mapEquiv_box_iff, Set.preimage_compl, Set.preimage_image_eq _ e.injective] at hmem
    simpa using hmem
  · intro h X w hw
    rw [mem_mapEquiv_box_iff] at hw ⊢
    exact h (e ⁻¹' X) hw

/-- Modal frame correspondence for complement closure:
$F \models \Box p \to \Box \neg p \iff F$ is complement-closed. -/
theorem isComplClosed_iff_valid {K : Type u} (p : K) (F : NeighborhoodFrame W) :
    ((ModalFormula.var p).box.nbhdImp (ModalFormula.var p).neg.box).NbhdValidOnFrame F ↔
      F.IsComplClosed := by
  constructor
  · intro h X w hw
    exact (ModalFormula.nbhdSatisfies_nbhdImp.mp (h (fun _ ↦ X) w)) hw
  · intro h V w
    rw [ModalFormula.nbhdSatisfies_nbhdImp]
    intro hw
    exact h (V p) hw

/-- A neighborhood frame $(W, \bm{\Box})$ *contains its cores* if $w \in \bm{\Box}(c_F(w))$
(equivalently $c_F(w) \in N_F(w)$) for every world $w \in W$. -/
def ContainsCore (F : NeighborhoodFrame W) : Prop :=
  ∀ w : W, w ∈ F.box (F.core w)

/-- Definitional expansion of `NeighborhoodFrame.ContainsCore`. -/
lemma containsCore_def (F : NeighborhoodFrame W) :
    F.ContainsCore = ∀ w : W, w ∈ F.box (F.core w) := rfl

/-- Characterization of `NeighborhoodFrame.ContainsCore`. -/
@[simp, grind =] theorem containsCore_iff {F : NeighborhoodFrame W} :
    F.ContainsCore ↔ ∀ w : W, w ∈ F.box (F.core w) := Iff.rfl

/-- In a core-containing frame, `F.core w` belongs to the local neighborhood collection
`F.toLocal w` at every world `w`. -/
theorem ContainsCore.core_mem_toLocal {F : NeighborhoodFrame W} (hc : F.ContainsCore) (w : W) :
    F.core w ∈ F.toLocal w :=
  mem_toLocal_iff.mpr (hc w)

/-- On a finite world carrier `W`, every regular neighborhood frame in which `Set.univ` is a
neighborhood of every world contains its cores. -/
theorem ContainsCore.of_finite [Finite W] {F : NeighborhoodFrame W} (hreg : F.IsRegular)
    (huniv : ∀ w : W, w ∈ F.box Set.univ) : F.ContainsCore := by
  intro w
  let s : Finset (Set W) := (Set.toFinite (F.toLocal w)).toFinset
  have hs_mem : ∀ X : Set W, X ∈ s ↔ X ∈ F.toLocal w := fun _ ↦ Set.Finite.mem_toFinset _
  have hs : s.Nonempty := ⟨Set.univ, (hs_mem Set.univ).mpr (mem_toLocal_iff.mpr (huniv w))⟩
  have hinter : (⋂ X ∈ s, X) = F.core w := by
    ext v
    simp [hs_mem]
  rw [← hinter]
  apply hreg.biInter_subset hs id
  simp only [Set.mem_iInter, id_eq, hs_mem, mem_toLocal_iff]
  exact fun _ h ↦ h

/-- Transport of `ContainsCore` along a bijection `e : W₁ ≃ W₂`. -/
theorem containsCore_mapEquiv_iff {W₁ W₂ : Type*} (e : W₁ ≃ W₂) (F : NeighborhoodFrame W₁) :
    (F.mapEquiv e).ContainsCore ↔ F.ContainsCore := by
  constructor
  · intro h u
    have hmem := h (e u)
    rw [core_mapEquiv, mem_mapEquiv_box_iff, e.symm_apply_apply,
      Set.preimage_image_eq _ e.injective] at hmem
    exact hmem
  · intro h w
    rw [core_mapEquiv, mem_mapEquiv_box_iff, Set.preimage_image_eq _ e.injective]
    exact h (e.symm w)

/-- A neighborhood frame $(W, \bm{\Box})$ is *augmented* (in the sense of Chellas and Pacuit) if
it is monotonic and contains its local cores. -/
def IsAugmented (F : NeighborhoodFrame W) : Prop :=
  F.IsMonotonic ∧ F.ContainsCore

/-- Definitional expansion of `NeighborhoodFrame.IsAugmented`. -/
lemma isAugmented_def (F : NeighborhoodFrame W) :
    F.IsAugmented = (F.IsMonotonic ∧ F.ContainsCore) := rfl

/-- Characterization of `NeighborhoodFrame.IsAugmented`. -/
@[simp, grind =] theorem isAugmented_iff {F : NeighborhoodFrame W} :
    F.IsAugmented ↔ F.IsMonotonic ∧ F.ContainsCore := Iff.rfl

/-- Every augmented neighborhood frame is monotonic. -/
theorem IsAugmented.isMonotonic {F : NeighborhoodFrame W} (hF : F.IsAugmented) : F.IsMonotonic :=
  hF.1

/-- Every augmented neighborhood frame contains its local cores. -/
theorem IsAugmented.containsCore {F : NeighborhoodFrame W} (hF : F.IsAugmented) : F.ContainsCore :=
  hF.2

/-- In an augmented neighborhood frame, $w \in \bm{\Box} X$ if and only if $c_F(w) \subseteq X$. -/
theorem IsAugmented.mem_box_iff_core_subset {F : NeighborhoodFrame W} (hF : F.IsAugmented)
    {w : W} {X : Set W} : w ∈ F.box X ↔ F.core w ⊆ X :=
  ⟨core_subset_of_mem_box, fun hsub ↦ hF.isMonotonic hsub (hF.containsCore w)⟩

/-- In an augmented neighborhood frame, $X \in N_F(w)$ if and only if $c_F(w) \subseteq X$. -/
theorem IsAugmented.mem_toLocal_iff_core_subset {F : NeighborhoodFrame W} (hF : F.IsAugmented)
    {w : W} {X : Set W} : X ∈ F.toLocal w ↔ F.core w ⊆ X :=
  mem_toLocal_iff.trans hF.mem_box_iff_core_subset

/-- A neighborhood frame is augmented if and only if $w \in \bm{\Box} X \iff c_F(w) \subseteq X$
for all worlds $w \in W$ and subsets $X \subseteq W$. -/
theorem isAugmented_iff_forall_mem_box_iff_core_subset {F : NeighborhoodFrame W} :
    F.IsAugmented ↔ ∀ (w : W) (X : Set W), w ∈ F.box X ↔ F.core w ⊆ X := by
  refine ⟨fun hF _ _ ↦ hF.mem_box_iff_core_subset, fun h ↦ ⟨?_, ?_⟩⟩
  · intro X Y hXY w hw
    exact (h w Y).mpr (((h w X).mp hw).trans hXY)
  · intro w
    exact (h w (F.core w)).mpr Set.Subset.rfl

/-- Every augmented neighborhood frame is regular. -/
theorem IsAugmented.isRegular {F : NeighborhoodFrame W} (hF : F.IsAugmented) : F.IsRegular := by
  intro X Y w hw
  rw [hF.mem_box_iff_core_subset]
  exact Set.subset_inter (core_subset_of_mem_box hw.1) (core_subset_of_mem_box hw.2)

/-- Every augmented neighborhood frame is union-closed. -/
theorem IsAugmented.isUnionClosed {F : NeighborhoodFrame W} (hF : F.IsAugmented) :
    F.IsUnionClosed :=
  hF.isMonotonic.isUnionClosed

/-- Every augmented neighborhood frame satisfies $\bm{\Box} W = W$. -/
theorem IsAugmented.univ_mem_box {F : NeighborhoodFrame W} (hF : F.IsAugmented) :
    F.box Set.univ = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun _ ↦ hF.mem_box_iff_core_subset.mpr (Set.subset_univ _)

/-- Transport of augmentedness along a bijection `e : W₁ ≃ W₂`. -/
theorem isAugmented_mapEquiv_iff {W₁ W₂ : Type*} (e : W₁ ≃ W₂) (F : NeighborhoodFrame W₁) :
    (F.mapEquiv e).IsAugmented ↔ F.IsAugmented :=
  and_congr (isMonotonic_mapEquiv_iff e F) (containsCore_mapEquiv_iff e F)

/-! ### Pacuit's Non-Monotonic Core and Core-Completeness -/

/-- Pacuit's non-monotonic core $N_F^{\min}(w)$ of a neighborhood frame `F` at world `w`,
consisting of all $\subseteq$-minimal neighborhoods in `F.toLocal w`. -/
def nonMonotonicCore (F : NeighborhoodFrame W) (w : W) : Set (Set W) :=
  {X : Set W | Minimal (fun Y ↦ Y ∈ F.toLocal w) X}

/-- Definitional expansion of `NeighborhoodFrame.nonMonotonicCore`. -/
lemma nonMonotonicCore_def (F : NeighborhoodFrame W) (w : W) :
    F.nonMonotonicCore w = {X : Set W | Minimal (fun Y ↦ Y ∈ F.toLocal w) X} := rfl

/-- A subset `X` belongs to `F.nonMonotonicCore w` if and only if `X ∈ F.toLocal w` and no proper
subset `Y ⊂ X` belongs to `F.toLocal w`. -/
@[simp, grind =] theorem mem_nonMonotonicCore_iff {F : NeighborhoodFrame W} {w : W} {X : Set W} :
    X ∈ F.nonMonotonicCore w ↔ X ∈ F.toLocal w ∧ ∀ Y : Set W, Y ⊂ X → Y ∉ F.toLocal w := by
  change Minimal (fun Y ↦ Y ∈ F.toLocal w) X ↔ _
  rw [Set.minimal_iff_forall_ssubset]

/-- Every element of `F.nonMonotonicCore w` is a local neighborhood of `w`. -/
theorem nonMonotonicCore_subset_toLocal (F : NeighborhoodFrame W) (w : W) :
    F.nonMonotonicCore w ⊆ F.toLocal w :=
  fun _ hX ↦ hX.1

/-- The non-monotonic core `F.nonMonotonicCore w` forms an antichain under set inclusion `⊆`. -/
theorem isAntichain_nonMonotonicCore (F : NeighborhoodFrame W) (w : W) :
    IsAntichain (· ⊆ ·) (F.nonMonotonicCore w) := by
  intro X hX Y hY hne (hsub : X ⊆ Y)
  exact (mem_nonMonotonicCore_iff.mp hY).2 X (ssubset_of_subset_of_ne hsub hne)
    (nonMonotonicCore_subset_toLocal F w hX)

/-- Whenever `F` contains its cores, the non-monotonic core at `w` collapses to the singleton
`{F.core w}`. -/
theorem ContainsCore.nonMonotonicCore_eq_singleton_core {F : NeighborhoodFrame W}
    (hc : F.ContainsCore) (w : W) : F.nonMonotonicCore w = {F.core w} := by
  ext X
  exact minimal_iff_eq (hc.core_mem_toLocal w) fun _ hY ↦ core_subset_of_mem_toLocal hY

/-- In an augmented neighborhood frame, `F.nonMonotonicCore w = {F.core w}` at every world `w`. -/
theorem IsAugmented.nonMonotonicCore_eq_singleton_core {F : NeighborhoodFrame W}
    (hF : F.IsAugmented) (w : W) : F.nonMonotonicCore w = {F.core w} :=
  hF.containsCore.nonMonotonicCore_eq_singleton_core w

/-- A neighborhood frame `F` is *core-complete* (in the sense of Pacuit) if every neighborhood
`X ∈ F.toLocal w` contains a minimal neighborhood `Y ∈ F.nonMonotonicCore w`. -/
def IsCoreComplete (F : NeighborhoodFrame W) : Prop :=
  ∀ (w : W) ⦃X : Set W⦄, X ∈ F.toLocal w → ∃ Y ∈ F.nonMonotonicCore w, Y ⊆ X

/-- Definitional expansion of `NeighborhoodFrame.IsCoreComplete`. -/
lemma isCoreComplete_def (F : NeighborhoodFrame W) :
    F.IsCoreComplete = ∀ (w : W) ⦃X : Set W⦄, X ∈ F.toLocal w →
      ∃ Y ∈ F.nonMonotonicCore w, Y ⊆ X := rfl

/-- Characterization of `NeighborhoodFrame.IsCoreComplete`. -/
@[simp, grind =] theorem isCoreComplete_iff {F : NeighborhoodFrame W} :
    F.IsCoreComplete ↔ ∀ (w : W) ⦃X : Set W⦄, X ∈ F.toLocal w →
      ∃ Y ∈ F.nonMonotonicCore w, Y ⊆ X := Iff.rfl

/-- Every neighborhood frame on a finite world carrier `W` is core-complete. -/
theorem isCoreComplete_of_finite [Finite W] (F : NeighborhoodFrame W) : F.IsCoreComplete := by
  intro w X hX
  obtain ⟨Y, hYX, hYmin⟩ := exists_minimal_le_of_wellFoundedLT (fun Y : Set W ↦ Y ∈ F.toLocal w)
    X hX
  exact ⟨Y, hYmin, hYX⟩

/-- Every augmented neighborhood frame is core-complete. -/
theorem IsAugmented.isCoreComplete {F : NeighborhoodFrame W} (hF : F.IsAugmented) :
    F.IsCoreComplete := by
  intro w X hX
  refine ⟨F.core w, ?_, core_subset_of_mem_toLocal hX⟩
  rw [hF.nonMonotonicCore_eq_singleton_core w]
  exact Set.mem_singleton _

/-- A neighborhood frame is both monotonic and core-complete if and only if local neighborhoods at
every world are generated upward by `F.nonMonotonicCore w`. -/
theorem isMonotonic_and_isCoreComplete_iff {F : NeighborhoodFrame W} :
    F.IsMonotonic ∧ F.IsCoreComplete ↔
      ∀ (w : W) (X : Set W), X ∈ F.toLocal w ↔ ∃ Y ∈ F.nonMonotonicCore w, Y ⊆ X := by
  constructor
  · rintro ⟨hmon, hcc⟩ w X
    exact ⟨fun hX ↦ hcc w hX, fun ⟨Y, hY, hYX⟩ ↦
      mem_toLocal_iff.mpr (hmon hYX (mem_toLocal_iff.mp (nonMonotonicCore_subset_toLocal F w hY)))⟩
  · intro h
    refine ⟨fun X Z hXZ w hw ↦ ?_, fun w X hX ↦ (h w X).mp hX⟩
    rcases (h w X).mp (mem_toLocal_iff.mpr hw) with ⟨Y, hY, hYX⟩
    exact mem_toLocal_iff.mp ((h w Z).mpr ⟨Y, hY, hYX.trans hXZ⟩)

/-! ### Chellas–Pacuit Relational Equivalence -/

/-- Binary accessibility relation `R_F : SetRel W W` induced by the local neighborhood cores of `F`,
relating `(w, v)` if and only if `v ∈ F.core w`. -/
def toSetRel (F : NeighborhoodFrame W) : SetRel W W :=
  {p : W × W | p.2 ∈ F.core p.1}

/-- Definitional expansion of `NeighborhoodFrame.toSetRel`. -/
lemma toSetRel_def (F : NeighborhoodFrame W) :
    F.toSetRel = {p : W × W | p.2 ∈ F.core p.1} := rfl

/-- Membership characterization for `NeighborhoodFrame.toSetRel`. -/
@[simp, grind =] theorem mem_toSetRel_iff {F : NeighborhoodFrame W} {w v : W} :
    (w, v) ∈ F.toSetRel ↔ v ∈ F.core w := Iff.rfl

/-- The `F.toSetRel`-successor set of `w` coincides with the local core `F.core w`. -/
@[simp] theorem succ_toSetRel (F : NeighborhoodFrame W) (w : W) :
    F.toSetRel.succ w = F.core w := by
  ext v
  rw [SetRel.mem_succ_iff, mem_toSetRel_iff]

/-- The local neighborhood core of `ofSetRel R` at `w` equals the relational successor set
`R.succ w`. -/
@[simp] theorem core_ofSetRel (R : SetRel W W) (w : W) :
    (ofSetRel R).core w = R.succ w := by
  ext v
  rw [mem_core_iff, SetRel.mem_succ_iff]
  constructor
  · intro h
    have hw : w ∈ (ofSetRel R).box (R.succ w) :=
      mem_ofSetRel_box_iff.mpr fun _ hu ↦ SetRel.mem_succ_iff.mpr hu
    exact SetRel.mem_succ_iff.mp (h (R.succ w) hw)
  · intro hwv X hwX
    exact mem_ofSetRel_box_iff.mp hwX v hwv

/-- The neighborhood frame `ofSetRel R` induced by any binary relation `R : SetRel W W` is
monotonic. -/
theorem isMonotonic_ofSetRel (R : SetRel W W) : (ofSetRel R).IsMonotonic := by
  intro X Y hXY w hw
  rw [mem_ofSetRel_box_iff] at hw ⊢
  exact fun v hv ↦ hXY (hw v hv)

/-- The neighborhood frame `ofSetRel R` induced by any binary relation `R : SetRel W W` contains
its local cores. -/
theorem containsCore_ofSetRel (R : SetRel W W) : (ofSetRel R).ContainsCore := by
  intro w
  rw [core_ofSetRel, mem_ofSetRel_box_iff]
  exact fun _ hv ↦ SetRel.mem_succ_iff.mpr hv

/-- The neighborhood frame `ofSetRel R` induced by any binary relation `R : SetRel W W` is
augmented. -/
theorem isAugmented_ofSetRel (R : SetRel W W) : (ofSetRel R).IsAugmented :=
  ⟨isMonotonic_ofSetRel R, containsCore_ofSetRel R⟩

/-- Recovering a binary relation from `ofSetRel R` via `toSetRel` yields `R`. -/
@[simp] theorem toSetRel_ofSetRel (R : SetRel W W) : (ofSetRel R).toSetRel = R := by
  ext ⟨w, v⟩
  rw [mem_toSetRel_iff, core_ofSetRel, SetRel.mem_succ_iff]

/-- Every augmented neighborhood frame `F` is recovered as `ofSetRel F.toSetRel`. -/
theorem IsAugmented.ofSetRel_toSetRel {F : NeighborhoodFrame W} (hF : F.IsAugmented) :
    ofSetRel F.toSetRel = F := by
  ext X w
  rw [mem_ofSetRel_box_iff, hF.mem_box_iff_core_subset]
  simp only [mem_toSetRel_iff]
  exact ⟨fun h _ hv ↦ h _ hv, fun h _ hv ↦ h hv⟩

/-- Canonical Chellas–Pacuit equivalence between augmented neighborhood frames on `W` and binary
accessibility relations `SetRel W W`. -/
def equivAugmentedSetRel (W : Type w) :
    {F : NeighborhoodFrame W // F.IsAugmented} ≃ SetRel W W where
  toFun F := F.val.toSetRel
  invFun R := ⟨ofSetRel R, isAugmented_ofSetRel R⟩
  left_inv F := Subtype.ext F.property.ofSetRel_toSetRel
  right_inv := toSetRel_ofSetRel

/-- Forward application of `NeighborhoodFrame.equivAugmentedSetRel`. -/
@[simp, grind =] theorem equivAugmentedSetRel_apply
    (F : {F : NeighborhoodFrame W // F.IsAugmented}) :
    equivAugmentedSetRel W F = F.val.toSetRel := rfl

/-- Inverse application of `NeighborhoodFrame.equivAugmentedSetRel`. -/
@[simp, grind =] theorem equivAugmentedSetRel_symm_apply (R : SetRel W W) :
    (equivAugmentedSetRel W).symm R = ⟨ofSetRel R, isAugmented_ofSetRel R⟩ := rfl

/-- The relational neighborhood frame `ofSetRel R` is neighborhood-reflexive if and only if `R` is
reflexive (`R.IsRefl`). -/
theorem isReflexive_ofSetRel_iff (R : SetRel W W) :
    (ofSetRel R).IsReflexive ↔ R.IsRefl := by
  constructor
  · intro hrefl
    refine ⟨fun w ↦ ?_⟩
    have hw : w ∈ (ofSetRel R).box (R.succ w) := by
      rw [← core_ofSetRel]
      exact containsCore_ofSetRel R w
    exact SetRel.mem_succ_iff.mp (hrefl (R.succ w) hw)
  · intro hrefl X w hw
    exact mem_ofSetRel_box_iff.mp hw w (hrefl.refl w)

/-- The relational neighborhood frame `ofSetRel R` is neighborhood-transitive if and only if `R` is
transitive (`R.IsTrans`). -/
theorem isTransitive_ofSetRel_iff (R : SetRel W W) :
    (ofSetRel R).IsTransitive ↔ R.IsTrans := by
  constructor
  · intro htrans
    refine ⟨fun w v u hwv hvu ↦ ?_⟩
    have hw : w ∈ (ofSetRel R).box (R.succ w) := by
      rw [← core_ofSetRel]
      exact containsCore_ofSetRel R w
    have hv : v ∈ (ofSetRel R).box (R.succ w) :=
      mem_ofSetRel_box_iff.mp (htrans (R.succ w) hw) v hwv
    exact SetRel.mem_succ_iff.mp (mem_ofSetRel_box_iff.mp hv u hvu)
  · intro htrans X w hw
    rw [mem_ofSetRel_box_iff] at hw ⊢
    intro v hwv
    rw [mem_ofSetRel_box_iff]
    exact fun u hvu ↦ hw u (htrans.trans _ _ _ hwv hvu)

/-- On an augmented neighborhood frame `F`, the neighborhood truth set of every modal formula
coincides with its Kripke truth set on `F.toSetRel`. -/
theorem IsAugmented.nbhdTruthSet_eq_truthSet {K : Type u} {F : NeighborhoodFrame W}
    (hF : F.IsAugmented) (V : K → Set W) (φ : ModalFormula K) :
    φ.nbhdTruthSet F V = φ.truthSet F.toSetRel V := by
  conv_lhs => rw [← hF.ofSetRel_toSetRel]
  exact ModalFormula.nbhdTruthSet_ofSetRel F.toSetRel V φ

/-- On an augmented neighborhood frame `F`, pointwise neighborhood satisfaction coincides with
pointwise Kripke satisfaction on `F.toSetRel`. -/
theorem IsAugmented.nbhdSatisfies_iff_satisfies {K : Type u} {F : NeighborhoodFrame W}
    (hF : F.IsAugmented) (V : K → Set W) (w : W) (φ : ModalFormula K) :
    φ.NbhdSatisfies F V w ↔ φ.Satisfies F.toSetRel V w := by
  rw [ModalFormula.nbhdSatisfies_iff, ModalFormula.satisfies_iff, hF.nbhdTruthSet_eq_truthSet]

/-! ### Non-Vacuity and Infinite Cofinite Counterexample -/

/-- The cofinite neighborhood frame on `ℕ`, in which a subset `X : Set ℕ` is necessary at every
world if and only if its complement `Xᶜ` is finite. -/
def cofiniteFrame : NeighborhoodFrame ℕ where
  box X := Set.ofPred (Function.const ℕ Xᶜ.Finite)

/-- Definitional expansion of `NeighborhoodFrame.cofiniteFrame`. -/
lemma cofiniteFrame_def :
    cofiniteFrame = ⟨fun X ↦ Set.ofPred (Function.const ℕ Xᶜ.Finite)⟩ := rfl

/-- Membership characterization for `cofiniteFrame.box`. -/
@[simp, grind =] theorem mem_cofiniteFrame_box_iff {X : Set ℕ} {w : ℕ} :
    w ∈ cofiniteFrame.box X ↔ Xᶜ.Finite := Iff.rfl

/-- Membership characterization for `cofiniteFrame.toLocal`. -/
@[grind =] theorem mem_cofiniteFrame_toLocal_iff {X : Set ℕ} {w : ℕ} :
    X ∈ cofiniteFrame.toLocal w ↔ Xᶜ.Finite := Iff.rfl

/-- `Set.univ` is a global necessity in `cofiniteFrame`. -/
@[simp] theorem cofiniteFrame_box_univ : cofiniteFrame.box Set.univ = Set.univ := by
  ext w
  simp

/-- The cofinite neighborhood frame on `ℕ` is monotonic. -/
theorem isMonotonic_cofiniteFrame : cofiniteFrame.IsMonotonic :=
  fun _ _ hXY _ hw ↦ hw.subset (Set.compl_subset_compl.mpr hXY)

/-- The cofinite neighborhood frame on `ℕ` is regular. -/
theorem isRegular_cofiniteFrame : cofiniteFrame.IsRegular := by
  intro X Y w ⟨hwX, hwY⟩
  rw [mem_cofiniteFrame_box_iff, Set.compl_inter]
  exact hwX.union hwY

/-- The cofinite neighborhood frame on `ℕ` is union-closed. -/
theorem isUnionClosed_cofiniteFrame : cofiniteFrame.IsUnionClosed :=
  isMonotonic_cofiniteFrame.isUnionClosed

/-- Every world in `cofiniteFrame` has empty local core, since every singleton complement `{n}ᶜ`
is cofinite. -/
@[simp] theorem core_cofiniteFrame (w : ℕ) : cofiniteFrame.core w = ∅ := by
  ext n
  simp only [mem_core_iff, mem_cofiniteFrame_box_iff, Set.mem_empty_iff_false, iff_false]
  intro h
  have hmem : n ∈ ({n} : Set ℕ)ᶜ := h ({n})ᶜ (by simp)
  exact hmem (Set.mem_singleton n)

/-- The cofinite neighborhood frame on `ℕ` does not contain its local cores, demonstrating that
`[Finite W]` cannot be dropped in `ContainsCore.of_finite`. -/
theorem not_containsCore_cofiniteFrame : ¬ cofiniteFrame.ContainsCore := by
  intro hc
  have h0 : (∅ : Set ℕ)ᶜ.Finite := by simpa using hc 0
  rw [Set.compl_empty] at h0
  exact Set.infinite_univ h0

/-- The cofinite neighborhood frame on `ℕ` is not augmented, despite being monotonic and regular
with `cofiniteFrame.box Set.univ = Set.univ`. -/
theorem not_isAugmented_cofiniteFrame : ¬ cofiniteFrame.IsAugmented :=
  fun h ↦ not_containsCore_cofiniteFrame h.containsCore

/-- Every world in `cofiniteFrame` has empty non-monotonic core, since removing a point from any
cofinite subset of `ℕ` yields a strictly smaller cofinite subset. -/
@[simp] theorem nonMonotonicCore_cofiniteFrame (w : ℕ) :
    cofiniteFrame.nonMonotonicCore w = ∅ := by
  ext X
  simp only [mem_nonMonotonicCore_iff, mem_cofiniteFrame_toLocal_iff, Set.mem_empty_iff_false,
    iff_false, not_and, not_forall, Classical.not_not]
  intro hX
  have hXinf : X.Infinite := fun hfin ↦ Set.infinite_univ (by simpa using hfin.union hX)
  obtain ⟨n, hn⟩ := hXinf.nonempty
  refine ⟨X \ {n}, ⟨Set.sdiff_subset, fun hsub ↦ (hsub hn).2 (Set.mem_singleton n)⟩, ?_⟩
  have hcompl : (X \ {n})ᶜ = Xᶜ ∪ {n} := by
    ext m
    by_cases hm : m = n <;> simp [hm]
  rw [hcompl]
  exact hX.union (Set.finite_singleton n)

/-- The cofinite neighborhood frame on `ℕ` is not core-complete, demonstrating that `[Finite W]`
cannot be dropped in `isCoreComplete_of_finite`. -/
theorem not_isCoreComplete_cofiniteFrame : ¬ cofiniteFrame.IsCoreComplete := by
  intro hcc
  have huniv : (Set.univ : Set ℕ) ∈ cofiniteFrame.toLocal 0 := by simp
  obtain ⟨Y, hY, -⟩ := hcc 0 huniv
  rw [nonMonotonicCore_cofiniteFrame 0] at hY
  exact hY

/-- Non-vacuity witness on a two-world carrier: there exists a nontrivial neighborhood frame that
is both complement-closed and core-complete, has a two-element minimal neighborhood antichain, and
is neither monotonic nor core-containing. -/
theorem exists_complClosed_coreComplete_not_monotonic :
    ∃ (F : NeighborhoodFrame Bool),
      F.IsComplClosed ∧ F.IsCoreComplete ∧ ¬ F.IsMonotonic ∧ ¬ F.ContainsCore ∧
        F.nonMonotonicCore true = {{true}, {false}} := by
  let F : NeighborhoodFrame Bool :=
    ⟨fun X ↦ Set.ofPred (Function.const Bool (X = {true} ∨ X = {false}))⟩
  have hcompl_true : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
  have hcompl_false : ({false} : Set Bool)ᶜ = {true} := by ext b; cases b <;> simp
  have hnot_univ : ¬ ((Set.univ : Set Bool) = {true} ∨ (Set.univ : Set Bool) = {false}) := by
    rintro (h | h)
    · have : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ false; simp at this
    · have : true ∈ ({false} : Set Bool) := h ▸ Set.mem_univ true; simp at this
  have hnot_empty : ¬ ((∅ : Set Bool) = {true} ∨ (∅ : Set Bool) = {false}) := by
    rintro (h | h)
    · have : true ∈ (∅ : Set Bool) := h ▸ Set.mem_singleton true; exact this
    · have : false ∈ (∅ : Set Bool) := h ▸ Set.mem_singleton false; exact this
  refine ⟨F, ?_, isCoreComplete_of_finite F, ?_, ?_, ?_⟩
  · intro X w hw
    rcases hw with rfl | rfl
    · right; exact hcompl_true
    · left; exact hcompl_false
  · intro hmon
    have hmem : true ∈ F.box Set.univ := hmon (Set.subset_univ {true}) (Or.inl rfl)
    exact hnot_univ hmem
  · intro hc
    have hcore : F.core true = ∅ := by
      ext b
      simp only [mem_core_iff, Set.mem_empty_iff_false, iff_false]
      intro hb
      cases b
      · have : false ∈ ({true} : Set Bool) := hb {true} (Or.inl rfl); simp at this
      · have : true ∈ ({false} : Set Bool) := hb {false} (Or.inr rfl); simp at this
    have hmem : true ∈ F.box ∅ := hcore ▸ hc true
    exact hnot_empty hmem
  · ext X
    simp only [mem_nonMonotonicCore_iff, mem_toLocal_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun h ↦ h.1, ?_⟩
    rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, fun Y hY ↦ ?_⟩
      have hYeq : Y = ∅ := Set.ssubset_singleton_iff.mp hY
      rw [hYeq]; exact hnot_empty
    · refine ⟨Or.inr rfl, fun Y hY ↦ ?_⟩
      have hYeq : Y = ∅ := Set.ssubset_singleton_iff.mp hY
      rw [hYeq]; exact hnot_empty

end NeighborhoodFrame
