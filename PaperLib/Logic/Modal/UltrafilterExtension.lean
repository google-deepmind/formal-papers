/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Modal.Correspondence
public import Mathlib.ModelTheory.Graph
public import Mathlib.Order.Filter.Ultrafilter.Defs

import PaperLib.Logic.Modal.Bisimulation
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Ultrafilter Extensions of Relational Kripke Frames and First-Order Graphs

This module develops canonical Kripke ultrafilter extensions directly on Mathlib's binary-relation
carrier `SetRel`, directed-graph carrier `Digraph`, and first-order graph language
`FirstOrder.Language.graph`, together with modal frame logics, finite variable support, the
ultrafilter truth lemma, and concrete benchmark witnesses on $\mathbb{N}$. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `SetRel.pred`, `SetRel.ultrafilterExtension`, `Digraph.ultrafilterExtension`: relational
  predecessor operator and canonical ultrafilter extensions on `SetRel` and `Digraph`.
* `ModalFormula.varsSet`, `ModalFormula.frameLogic`, `Ultrafilter.modalVal`: finite propositional
  variable support, modal frame logic, and canonical ultrafilter atomic valuation.
* `SetRel.toGraphStructure`, `FirstOrder.Language.graphRelSet`, `Ultrafilter.instGraphStructure`,
  `Ultrafilter.pureGraphEmbedding`, `Ultrafilter.mapGraphEmbedding`,
  `FirstOrder.Language.Equiv.ultrafilterGraphEquiv`: first-order graph structures on
  `Ultrafilter W`, principal and functorial embeddings, and functorial graph isomorphisms.

## Main results

* `SetRel.mem_ultrafilterExtension_iff_image`, `SetRel.exists_ultrafilterExtension_and_mem_iff`,
  `SetRel.forall_ultrafilterExtension_mem_iff`: image duality and Jónsson–Tarski diamond and box
  witness characterizations.
* `SetRel.map_mem_ultrafilterExtension_iff`, `SetRel.isRefl_ultrafilterExtension_iff`,
  `SetRel.isSymm_ultrafilterExtension_iff`, `SetRel.isTrans_ultrafilterExtension_iff`,
  `SetRel.ultrafilterExtension_total_iff`: functoriality and two-way preservation of reflexivity,
  symmetry, transitivity, and connectedness.
* `ModalFormula.finite_varsSet`, `ModalFormula.satisfies_congr_varsSet`,
  `ModalFormula.frameLogic_subset_of_forall_valuation_bisimulation`,
  `ModalFormula.frameLogic_eq_of_forall_valuation_bisimulation`: finite variable support and
  finite-support valuation-bisimulation criteria for frame logics.
* `Ultrafilter.satisfies_ultrafilterExtension_modalVal_iff`, `Ultrafilter.modalEquiv_pure`,
  `ModalFormula.frameLogic_ultrafilterExtension_subset`: the ultrafilter truth lemma, pointwise
  modal equivalence with `pure w`, and frame-logic anti-inclusion.
* `FirstOrder.Language.Equiv.frameLogic_graphRelSet_eq`,
  `ModalFormula.exists_nontrivial_frameLogic_strict_subset_nat`: graph-isomorphism invariance of
  frame logics and strict inclusion via Löb's formula on $(\mathbb{N}, >)$.

## References

* J. van Benthem, *Canonical modal logics and ultrafilter extensions*, Journal of Symbolic Logic
  44 (1979), no. 1, 1–8, doi:10.2307/2273696.
* R. I. Goldblatt and S. K. Thomason, *Axiomatic classes in propositional modal logic*, in
  *Algebra and Logic*, Lecture Notes in Math. 450, Springer, 1975, pp. 163–173,
  doi:10.1007/bfb0062855.
* K. Fine, *Some connections between elementary and modal logic*, in *Proceedings of the Third
  Scandinavian Logic Symposium*, Stud. Logic Found. Math. 82, North-Holland, 1975, pp. 15–31,
  doi:10.1016/s0049-237x(08)70723-7.
* P. Blackburn, M. de Rijke, and Y. Venema, *Modal Logic*, Cambridge Tracts in Theoretical Computer
  Science 53, Cambridge University Press, 2001, doi:10.1017/cbo9781107050884.
* Zalán Molnár, *Notes on ultrafilter extensions of almost bounded structures*, arXiv:2502.09451
  (2025) (source licensed under CC BY 4.0).

## Tags

modal logic, ultrafilter extension, Kripke frame, Jonsson-Tarski, frame logic, first-order graph
-/

public section

section PredecessorAndUltrafilterExtension
universe w w₁ w₂
namespace SetRel
variable {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Relational predecessor
$\langle R \rangle(X) = \{w \in W \mid \exists s \in X,\, (w, s) \in R\}$. -/
@[expose] def pred (R : SetRel W W) (X : Set W) : Set W := {w : W | ∃ s ∈ X, (w, s) ∈ R}

/-- Definitional expansion of `SetRel.pred`. -/
lemma pred_def (R : SetRel W W) (X : Set W) :
    R.pred X = {w : W | ∃ s ∈ X, (w, s) ∈ R} := rfl

/-- Membership characterization for `SetRel.pred`. -/
@[simp, grind =] theorem mem_pred_iff {R : SetRel W W} {X : Set W} {w : W} :
    w ∈ R.pred X ↔ ∃ s ∈ X, (w, s) ∈ R := Iff.rfl

/-- `SetRel.pred` agrees definitionally with `SetRel.preimage`. -/
theorem pred_eq_preimage (R : SetRel W W) (X : Set W) : R.pred X = R.preimage X := rfl

/-- The predecessor along `R.inv` coincides with `R.image`. -/
theorem pred_inv_eq_image (R : SetRel W W) (X : Set W) : R.inv.pred X = R.image X := rfl

/-- Relational core `R.core X` is `(R.pred Xᶜ)ᶜ`. -/
theorem core_eq_compl_pred_compl (R : SetRel W W) (X : Set W) : R.core X = (R.pred Xᶜ)ᶜ := by
  classical
  ext w; simp only [SetRel.mem_core, Set.mem_compl_iff, mem_pred_iff, not_exists, not_and]
  exact ⟨fun h x hx hwx ↦ hx (h hwx), fun h b hwb ↦ by_contra fun hb ↦ h b hb hwb⟩

/-- The predecessor of `∅` is empty. -/
@[simp] theorem pred_empty (R : SetRel W W) : R.pred ∅ = ∅ := by ext w; simp

/-- The predecessor under `∅ : SetRel W W` is empty. -/
@[simp] theorem empty_pred (X : Set W) : SetRel.pred (∅ : SetRel W W) X = ∅ := by ext w; simp

/-- The predecessor of `Set.univ` under $R$ equals `R.dom`. -/
theorem pred_univ (R : SetRel W W) : R.pred Set.univ = R.dom := by ext w; simp [SetRel.mem_dom]

/-- Under `Set.univ`, the predecessor of any nonempty set $X$ is `Set.univ`. -/
theorem univ_pred {X : Set W} (hX : X.Nonempty) : SetRel.pred Set.univ X = Set.univ := by
  ext w; exact ⟨fun _ ↦ trivial, fun _ ↦ hX.imp fun s hs ↦ ⟨hs, trivial⟩⟩

/-- The predecessor of `{s}` consists of all worlds accessing $s$. -/
theorem pred_singleton (R : SetRel W W) (s : W) : R.pred {s} = {w : W | (w, s) ∈ R} := by
  ext w; simp

/-- `SetRel.pred` distributes over binary unions of subsets. -/
@[simp] theorem pred_union (R : SetRel W W) (X Y : Set W) :
    R.pred (X ∪ Y) = R.pred X ∪ R.pred Y :=
  R.preimage_union X Y

/-- `SetRel.pred` distributes over binary unions of relations. -/
theorem union_pred (R₁ R₂ : SetRel W W) (X : Set W) :
    (R₁ ∪ R₂).pred X = R₁.pred X ∪ R₂.pred X := by
  ext w; simp only [mem_pred_iff, Set.mem_union]
  exact ⟨fun ⟨s, hs, h⟩ ↦ h.elim (fun h₁ ↦ Or.inl ⟨s, hs, h₁⟩) (fun h₂ ↦ Or.inr ⟨s, hs, h₂⟩),
    fun h ↦ h.elim (fun ⟨s, hs, h₁⟩ ↦ ⟨s, hs, Or.inl h₁⟩)
      (fun ⟨s, hs, h₂⟩ ↦ ⟨s, hs, Or.inr h₂⟩)⟩

/-- `SetRel.pred` is monotone in the subset argument. -/
@[gcongr] theorem pred_mono {R : SetRel W W} {X Y : Set W} (h : X ⊆ Y) : R.pred X ⊆ R.pred Y :=
  SetRel.preimage_mono h

/-- `SetRel.pred` is monotone in the accessibility relation. -/
@[gcongr] theorem pred_mono_left {R₁ R₂ : SetRel W W} (h : R₁ ⊆ R₂) (X : Set W) :
    R₁.pred X ⊆ R₂.pred X := fun _ ⟨s, hs, hws⟩ ↦ ⟨s, hs, h hws⟩

/-- Membership in `R.pred X` is equivalent to `(R.succ w ∩ X).Nonempty`. -/
theorem mem_pred_iff_succ_inter_nonempty {R : SetRel W W} {X : Set W} {w : W} :
    w ∈ R.pred X ↔ (R.succ w ∩ X).Nonempty :=
  ⟨fun ⟨s, hs, hws⟩ ↦ ⟨s, hws, hs⟩, fun ⟨s, hws, hs⟩ ↦ ⟨s, hs, hws⟩⟩

/-- Canonical Kripke ultrafilter extension $R^{\mathrm{ue}}$ on `Ultrafilter W`: $(u, v) \in
R^{\mathrm{ue}}$ iff $\langle R \rangle(X) \in u$ for every $X \in v$. -/
@[expose] def ultrafilterExtension (R : SetRel W W) : SetRel (Ultrafilter W) (Ultrafilter W) :=
  {p | ∀ X ∈ p.2, R.pred X ∈ p.1}

/-- Definitional expansion of `SetRel.ultrafilterExtension`. -/
lemma ultrafilterExtension_def (R : SetRel W W) :
    R.ultrafilterExtension = {p : Ultrafilter W × Ultrafilter W | ∀ X ∈ p.2, R.pred X ∈ p.1} :=
  rfl

/-- Membership characterization for `SetRel.ultrafilterExtension`. -/
@[simp, grind =] theorem mem_ultrafilterExtension_iff {R : SetRel W W} {u v : Ultrafilter W} :
    (u, v) ∈ R.ultrafilterExtension ↔ ∀ X ∈ v, R.pred X ∈ u := Iff.rfl

/-- Dual relational-image characterization: $(u, v) \in R^{\mathrm{ue}}$ iff $R[X] \in v$ for
every $X \in u$. -/
theorem mem_ultrafilterExtension_iff_image {R : SetRel W W} {u v : Ultrafilter W} :
    (u, v) ∈ R.ultrafilterExtension ↔ ∀ X ∈ u, R.image X ∈ v := by
  refine ⟨fun h X hX ↦ ?_, fun h Y hY ↦ ?_⟩
  · by_contra hnot
    obtain ⟨w, hwX, s, hs, hws⟩ := Ultrafilter.nonempty_of_mem
      (Filter.inter_mem hX (h _ (Ultrafilter.compl_mem_iff_notMem.mpr hnot)))
    exact hs ⟨w, hwX, hws⟩
  · by_contra hnot
    obtain ⟨s, hsY, w, hw, hws⟩ := Ultrafilter.nonempty_of_mem
      (Filter.inter_mem hY (h _ (Ultrafilter.compl_mem_iff_notMem.mpr hnot)))
    exact hw ⟨s, hsY, hws⟩

/-- `SetRel.ultrafilterExtension` is monotone with respect to relation inclusion. -/
@[gcongr] theorem ultrafilterExtension_mono {R₁ R₂ : SetRel W W} (h : R₁ ⊆ R₂) :
    R₁.ultrafilterExtension ⊆ R₂.ultrafilterExtension :=
  fun _ huv X hX ↦ Filter.mem_of_superset (huv X hX) (pred_mono_left h X)

/-- The ultrafilter extension of the empty relation is empty. -/
@[simp] theorem ultrafilterExtension_empty : SetRel.ultrafilterExtension (∅ : SetRel W W) = ∅ := by
  ext ⟨u, v⟩; simp only [mem_ultrafilterExtension_iff, empty_pred, Set.mem_empty_iff_false,
    iff_false, not_forall]
  exact ⟨Set.univ, Filter.univ_mem, Ultrafilter.empty_notMem⟩

/-- The ultrafilter extension of the universal relation is universal. -/
@[simp] theorem ultrafilterExtension_univ :
    SetRel.ultrafilterExtension (Set.univ : SetRel W W) = Set.univ := by
  ext ⟨u, v⟩; simp only [mem_ultrafilterExtension_iff, Set.mem_univ, iff_true]
  intro X hX; rw [univ_pred (Ultrafilter.nonempty_of_mem hX)]; exact Filter.univ_mem

/-- `SetRel.ultrafilterExtension` commutes with binary unions of relations. -/
@[simp] theorem ultrafilterExtension_union (R₁ R₂ : SetRel W W) :
    (R₁ ∪ R₂).ultrafilterExtension = R₁.ultrafilterExtension ∪ R₂.ultrafilterExtension := by
  ext ⟨u, v⟩; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    simp only [Set.mem_union, not_or, mem_ultrafilterExtension_iff, not_forall] at hnot
    obtain ⟨⟨X₁, hX₁, h₁⟩, ⟨X₂, hX₂, h₂⟩⟩ := hnot
    have h12 : (R₁ ∪ R₂).pred (X₁ ∩ X₂) ∈ u := h _ (Filter.inter_mem hX₁ hX₂)
    rw [union_pred, Ultrafilter.union_mem_iff] at h12
    rcases h12 with hu₁ | hu₂
    · exact h₁ (Filter.mem_of_superset hu₁ (pred_mono Set.inter_subset_left))
    · exact h₂ (Filter.mem_of_superset hu₂ (pred_mono Set.inter_subset_right))
  · exact h.elim (fun h₁ ↦ ultrafilterExtension_mono Set.subset_union_left h₁)
      (fun h₂ ↦ ultrafilterExtension_mono Set.subset_union_right h₂)

/-- `SetRel.ultrafilterExtension` commutes with relational inversion `SetRel.inv`. -/
theorem ultrafilterExtension_inv (R : SetRel W W) :
    R.inv.ultrafilterExtension = R.ultrafilterExtension.inv := by
  ext ⟨u, v⟩
  simp only [SetRel.mem_inv, mem_ultrafilterExtension_iff, pred_inv_eq_image,
    ← mem_ultrafilterExtension_iff_image]

/-- An ultrafilter $u$ accesses `pure v` in $R^{\mathrm{ue}}$ iff `R.pred {v} ∈ u`. -/
theorem mem_ultrafilterExtension_pure_right {R : SetRel W W} {u : Ultrafilter W} {v : W} :
    (u, pure v) ∈ R.ultrafilterExtension ↔ R.pred {v} ∈ u :=
  ⟨fun h ↦ h {v} (Set.mem_singleton v), fun h _ hX ↦
    Filter.mem_of_superset h (pred_mono (Set.singleton_subset_iff.mpr hX))⟩

/-- A principal ultrafilter `pure w` accesses $v$ in $R^{\mathrm{ue}}$ iff `R.succ w ∈ v`. -/
theorem mem_ultrafilterExtension_pure_left {R : SetRel W W} {w : W} {v : Ultrafilter W} :
    (pure w, v) ∈ R.ultrafilterExtension ↔ R.succ w ∈ v := by
  rw [mem_ultrafilterExtension_iff_image]
  refine ⟨fun h ↦ ?_, fun h X hX ↦ ?_⟩
  · simpa [succ_eq_image_singleton] using h {w} (Set.mem_singleton w)
  · have hsub : R.succ w ⊆ R.image X := by
      rw [succ_eq_image_singleton]
      exact SetRel.image_subset_image (Set.singleton_subset_iff.mpr hX)
    exact Filter.mem_of_superset h hsub

/-- `(pure w, pure v) ∈ R.ultrafilterExtension ↔ (w, v) ∈ R`. -/
theorem pure_mem_ultrafilterExtension_iff {R : SetRel W W} {w v : W} :
    (pure w, pure v) ∈ R.ultrafilterExtension ↔ (w, v) ∈ R := by
  rw [mem_ultrafilterExtension_pure_left]; exact Iff.rfl

/-- Jónsson–Tarski diamond witness equivalence:
`(∃ v : Ultrafilter W, (u, v) ∈ R.ultrafilterExtension ∧ X ∈ v) ↔ R.pred X ∈ u`. -/
theorem exists_ultrafilterExtension_and_mem_iff {R : SetRel W W} {u : Ultrafilter W} {X : Set W} :
    (∃ v : Ultrafilter W, (u, v) ∈ R.ultrafilterExtension ∧ X ∈ v) ↔ R.pred X ∈ u := by
  refine ⟨fun ⟨_, huv, hX⟩ ↦ huv X hX, fun hpred ↦ ?_⟩
  -- Step 1: Build the core prefilter `{Y | R.core Y ∈ u}` and check consistency with `X`.
  let f₀ : Filter W :=
    { sets := {Y : Set W | R.core Y ∈ u}
      univ_sets := by change R.core Set.univ ∈ (u : Filter W); simp [Filter.univ_mem]
      sets_of_superset := fun {Y₁ Y₂} hY₁ hsub ↦
        Filter.mem_of_superset hY₁ (SetRel.core_subset_core hsub)
      inter_sets := fun {Y₁ Y₂} hY₁ hY₂ ↦ by
        change R.core (Y₁ ∩ Y₂) ∈ (u : Filter W); rw [SetRel.core_inter]
        exact Filter.inter_mem hY₁ hY₂ }
  have hne : Filter.NeBot (f₀ ⊓ Filter.principal X) := by
    rw [Filter.neBot_iff]; intro hbot
    obtain ⟨Y, hY, Z, hZ, hsub⟩ := Filter.mem_inf_iff.mp (hbot ▸ Filter.mem_bot : (∅ : Set W) ∈ _)
    obtain ⟨w, ⟨s, hsX, hws⟩, hwcore⟩ :=
      Ultrafilter.nonempty_of_mem (Filter.inter_mem (f := (u : Filter W)) hpred hY)
    exact Set.eq_empty_iff_forall_notMem.mp hsub.symm s ⟨hwcore hws, Filter.mem_principal.mp hZ hsX⟩
  -- Step 2: Extend `f₀ ⊓ principal X` to an ultrafilter `v` and verify `(u, v) ∈ R^ue`.
  obtain ⟨v, hvle⟩ := Ultrafilter.exists_le (f₀ ⊓ Filter.principal X)
  refine ⟨v, fun Z hZ ↦ ?_, hvle (Filter.mem_inf_of_right (Filter.mem_principal_self X))⟩
  by_contra hnot
  have hcore : R.core Zᶜ ∈ u := by
    have heq : R.core Zᶜ = (R.pred Z)ᶜ := by rw [core_eq_compl_pred_compl, compl_compl]
    exact heq ▸ Ultrafilter.compl_mem_iff_notMem.mpr hnot
  exact Filter.compl_notMem hZ (hvle (Filter.mem_inf_of_left hcore))

/-- Dual Jónsson–Tarski box witness equivalence:
`(∀ v : Ultrafilter W, (u, v) ∈ R.ultrafilterExtension → X ∈ v) ↔ R.core X ∈ u`. -/
theorem forall_ultrafilterExtension_mem_iff {R : SetRel W W} {u : Ultrafilter W} {X : Set W} :
    (∀ v : Ultrafilter W, (u, v) ∈ R.ultrafilterExtension → X ∈ v) ↔ R.core X ∈ u := by
  have hnot : (∀ v : Ultrafilter W, (u, v) ∈ R.ultrafilterExtension → X ∈ v) ↔
      ¬ ∃ v : Ultrafilter W, (u, v) ∈ R.ultrafilterExtension ∧ Xᶜ ∈ v := by
    simp only [Ultrafilter.compl_mem_iff_notMem]; push Not; rfl
  rw [hnot, exists_ultrafilterExtension_and_mem_iff, ← Ultrafilter.compl_mem_iff_notMem,
    ← core_eq_compl_pred_compl]

/-- Forward functoriality of `SetRel.ultrafilterExtension` along a relational homomorphism. -/
theorem map_mem_ultrafilterExtension_of_hom {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂} {f : W₁ → W₂}
    (hf : ∀ x y : W₁, (x, y) ∈ R₁ → (f x, f y) ∈ R₂) {u v : Ultrafilter W₁}
    (huv : (u, v) ∈ R₁.ultrafilterExtension) :
    (Ultrafilter.map f u, Ultrafilter.map f v) ∈ R₂.ultrafilterExtension := fun Y hY ↦
  Filter.mem_of_superset (f := (u : Filter W₁)) (huv (f ⁻¹' Y) hY)
    fun x ⟨y, hy, hxy⟩ ↦ ⟨f y, hy, hf x y hxy⟩

/-- Functorial equivalence of `SetRel.ultrafilterExtension` along an injective relational
embedding preserving and reflecting accessibility. -/
theorem map_mem_ultrafilterExtension_iff {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂} {f : W₁ → W₂}
    (hf_inj : Function.Injective f) (hf_rel : ∀ x y : W₁, (f x, f y) ∈ R₂ ↔ (x, y) ∈ R₁)
    (u v : Ultrafilter W₁) :
    (Ultrafilter.map f u, Ultrafilter.map f v) ∈ R₂.ultrafilterExtension ↔
      (u, v) ∈ R₁.ultrafilterExtension := by
  refine ⟨fun h X hX ↦ ?_, map_mem_ultrafilterExtension_of_hom fun x y ↦ (hf_rel x y).mpr⟩
  have himg : f '' X ∈ Ultrafilter.map f v := by
    rwa [Ultrafilter.mem_map, Set.preimage_image_eq X hf_inj]
  have hpre : f ⁻¹' R₂.pred (f '' X) ∈ u := h (f '' X) himg
  have heq : f ⁻¹' R₂.pred (f '' X) = R₁.pred X := by
    ext x; simp only [Set.mem_preimage, mem_pred_iff, Set.mem_image]
    exact ⟨fun ⟨_, ⟨y, hy, hfy⟩, hfx⟩ ↦ ⟨y, hy, (hf_rel x y).mp (hfy ▸ hfx)⟩,
      fun ⟨y, hy, hxy⟩ ↦ ⟨f y, ⟨y, hy, rfl⟩, (hf_rel x y).mpr hxy⟩⟩
  rwa [heq] at hpre

/-- Reflexivity is preserved by `SetRel.ultrafilterExtension`. -/
instance instIsReflUltrafilterExtension (R : SetRel W W) [R.IsRefl] :
    R.ultrafilterExtension.IsRefl where
  refl _ _ hX := Filter.mem_of_superset hX fun x hx ↦ ⟨x, hx, R.refl x⟩

/-- `R.ultrafilterExtension` is reflexive iff $R$ is reflexive. -/
theorem isRefl_ultrafilterExtension_iff (R : SetRel W W) :
    R.ultrafilterExtension.IsRefl ↔ R.IsRefl :=
  ⟨fun h ↦ ⟨fun w ↦ pure_mem_ultrafilterExtension_iff.mp (h.refl (pure w))⟩,
    fun h ↦ @instIsReflUltrafilterExtension W R h⟩

/-- Symmetry is preserved by `SetRel.ultrafilterExtension`. -/
instance instIsSymmUltrafilterExtension (R : SetRel W W) [R.IsSymm] :
    R.ultrafilterExtension.IsSymm where
  symm _ _ huv := by rw [← SetRel.inv_eq_self (R := R), ultrafilterExtension_inv] at huv; exact huv

/-- `R.ultrafilterExtension` is symmetric iff $R$ is symmetric. -/
theorem isSymm_ultrafilterExtension_iff (R : SetRel W W) :
    R.ultrafilterExtension.IsSymm ↔ R.IsSymm :=
  ⟨fun h ↦ ⟨fun w v hwv ↦ pure_mem_ultrafilterExtension_iff.mp
      (h.symm (pure w) (pure v) (pure_mem_ultrafilterExtension_iff.mpr hwv))⟩,
    fun h ↦ @instIsSymmUltrafilterExtension W R h⟩

/-- Transitivity is preserved by `SetRel.ultrafilterExtension`. -/
instance instIsTransUltrafilterExtension (R : SetRel W W) [R.IsTrans] :
    R.ultrafilterExtension.IsTrans where
  trans _ _ _ huv hvt _ hX :=
    Filter.mem_of_superset (huv (R.pred _) (hvt _ hX))
      fun _ ⟨_, ⟨z, hz, hyz⟩, hxy⟩ ↦ ⟨z, hz, R.trans hxy hyz⟩

/-- `R.ultrafilterExtension` is transitive iff $R$ is transitive. -/
theorem isTrans_ultrafilterExtension_iff (R : SetRel W W) :
    R.ultrafilterExtension.IsTrans ↔ R.IsTrans :=
  ⟨fun h ↦ ⟨fun w v t hwv hvt ↦ pure_mem_ultrafilterExtension_iff.mp
      (h.trans (pure w) (pure v) (pure t) (pure_mem_ultrafilterExtension_iff.mpr hwv)
        (pure_mem_ultrafilterExtension_iff.mpr hvt))⟩,
    fun h ↦ @instIsTransUltrafilterExtension W R h⟩

/-- Totality (connectedness) is preserved by `SetRel.ultrafilterExtension`. -/
theorem ultrafilterExtension_total {R : SetRel W W}
    (hR : ∀ x y : W, (x, y) ∈ R ∨ (y, x) ∈ R) :
    ∀ u v : Ultrafilter W, (u, v) ∈ R.ultrafilterExtension ∨ (v, u) ∈ R.ultrafilterExtension := by
  intro u v; by_contra hnot
  simp only [not_or, mem_ultrafilterExtension_iff, not_forall] at hnot
  obtain ⟨⟨X, hXv, hX⟩, ⟨Y, hYu, hY⟩⟩ := hnot
  obtain ⟨x, hxY, hxnot⟩ :=
    Ultrafilter.nonempty_of_mem (Filter.inter_mem hYu (Ultrafilter.compl_mem_iff_notMem.mpr hX))
  obtain ⟨y, hyX, hynot⟩ :=
    Ultrafilter.nonempty_of_mem (Filter.inter_mem hXv (Ultrafilter.compl_mem_iff_notMem.mpr hY))
  exact (hR x y).elim (fun hxy ↦ hxnot ⟨y, hyX, hxy⟩) (fun hyx ↦ hynot ⟨x, hxY, hyx⟩)

/-- `R.ultrafilterExtension` is total (connected) iff $R$ is total (connected). -/
theorem ultrafilterExtension_total_iff (R : SetRel W W) :
    (∀ u v : Ultrafilter W, (u, v) ∈ R.ultrafilterExtension ∨ (v, u) ∈ R.ultrafilterExtension) ↔
      (∀ x y : W, (x, y) ∈ R ∨ (y, x) ∈ R) :=
  ⟨fun h x y ↦ by simpa only [pure_mem_ultrafilterExtension_iff] using h (pure x) (pure y),
    ultrafilterExtension_total⟩

end SetRel

namespace Digraph
variable {W : Type w}

/-- Canonical ultrafilter extension `G.ultrafilterExtension : Digraph (Ultrafilter W)`. -/
@[expose] def ultrafilterExtension (G : Digraph W) : Digraph (Ultrafilter W) :=
  Digraph.ofSetRel G.toSetRel.ultrafilterExtension

/-- Definitional expansion of `Digraph.ultrafilterExtension`. -/
lemma ultrafilterExtension_def (G : Digraph W) :
    G.ultrafilterExtension = Digraph.ofSetRel G.toSetRel.ultrafilterExtension := rfl

/-- Converting `G.ultrafilterExtension` via `Digraph.toSetRel` yields
`G.toSetRel.ultrafilterExtension`. -/
@[simp, grind =] theorem toSetRel_ultrafilterExtension (G : Digraph W) :
    G.ultrafilterExtension.toSetRel = G.toSetRel.ultrafilterExtension := rfl

/-- Adjacency characterization for `Digraph.ultrafilterExtension`. -/
@[simp, grind =] theorem ultrafilterExtension_adj {G : Digraph W} {u v : Ultrafilter W} :
    G.ultrafilterExtension.Adj u v ↔ ∀ X ∈ v, G.toSetRel.pred X ∈ u := Iff.rfl

end Digraph
end PredecessorAndUltrafilterExtension

section VariableSupportFrameLogicAndTruthLemma
universe u w w₁ w₂
namespace ModalFormula
variable {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- The finite set $\mathrm{Var}(\varphi) \subseteq K$ of propositional variables in $\varphi$. -/
@[expose, simp, grind =] def varsSet : ModalFormula K → Set K
  | .var k => {k} | .top => ∅ | .bot => ∅
  | .and φ ψ => φ.varsSet ∪ ψ.varsSet | .or φ ψ => φ.varsSet ∪ ψ.varsSet
  | .neg φ => φ.varsSet | .box φ => φ.varsSet | .dia φ => φ.varsSet

/-- Structural match expansion of `ModalFormula.varsSet`. -/
lemma varsSet_def (φ : ModalFormula K) :
    φ.varsSet = match φ with
      | .var k => {k} | .top => ∅ | .bot => ∅
      | .and ψ χ => ψ.varsSet ∪ χ.varsSet | .or ψ χ => ψ.varsSet ∪ χ.varsSet
      | .neg ψ => ψ.varsSet | .box ψ => ψ.varsSet | .dia ψ => ψ.varsSet := by
  cases φ <;> rfl

/-- Every modal formula $\varphi$ has finite variable support `φ.varsSet`. -/
theorem finite_varsSet (φ : ModalFormula K) : φ.varsSet.Finite := by
  induction φ with
  | var k => exact Set.finite_singleton k
  | top | bot => exact Set.finite_empty
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | neg _ ih | box _ ih | dia _ ih => exact ih

/-- Truth sets depend only on the atomic valuation restricted to `φ.varsSet`. -/
theorem truthSet_congr_varsSet {R : SetRel W W} {V₁ V₂ : K → Set W} {φ : ModalFormula K}
    (hV : ∀ k ∈ φ.varsSet, V₁ k = V₂ k) : φ.truthSet R V₁ = φ.truthSet R V₂ := by
  induction φ with
  | var k => exact hV k (Set.mem_singleton k)
  | top | bot => rfl
  | and φ ψ ihφ ihψ =>
    simp [ihφ fun k hk ↦ hV k (Set.mem_union_left _ hk),
      ihψ fun k hk ↦ hV k (Set.mem_union_right _ hk)]
  | or φ ψ ihφ ihψ =>
    simp [ihφ fun k hk ↦ hV k (Set.mem_union_left _ hk),
      ihψ fun k hk ↦ hV k (Set.mem_union_right _ hk)]
  | neg φ ih => simp [ih hV]
  | box φ ih => simp [ih hV]
  | dia φ ih => simp [ih hV]

/-- Modal satisfaction of $\varphi$ depends only on the valuation on `φ.varsSet`. -/
theorem satisfies_congr_varsSet {R : SetRel W W} {V₁ V₂ : K → Set W} {w : W} {φ : ModalFormula K}
    (hV : ∀ k ∈ φ.varsSet, V₁ k = V₂ k) : φ.Satisfies R V₁ w ↔ φ.Satisfies R V₂ w := by
  rw [satisfies_iff, satisfies_iff, φ.truthSet_congr_varsSet hV]

/-- The modal frame logic $\Lambda_{\mathrm{fr}}(K, R) = \{\varphi \mid R \models \varphi\}$. -/
@[expose] def frameLogic (K : Type u) (R : SetRel W W) : Set (ModalFormula K) :=
  {φ | φ.ValidOnFrame R}

/-- Definitional expansion of `ModalFormula.frameLogic`. -/
lemma frameLogic_def (K : Type u) (R : SetRel W W) :
    frameLogic K R = {φ : ModalFormula K | φ.ValidOnFrame R} := rfl

/-- Membership characterization for `ModalFormula.frameLogic`. -/
@[simp, grind =] theorem mem_frameLogic_iff {R : SetRel W W} {φ : ModalFormula K} :
    φ ∈ frameLogic K R ↔ φ.ValidOnFrame R := Iff.rfl

end ModalFormula

namespace SetRel
variable {K : Type u} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Surjective frame bounded morphisms preserve frame validity, yielding
`ModalFormula.frameLogic K R₁ ⊆ ModalFormula.frameLogic K R₂`. -/
theorem IsFrameBoundedMorphism.frameLogic_subset_of_surjective
    {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂} {f : W₁ → W₂}
    (hf : R₁.IsFrameBoundedMorphism R₂ f) (hsurj : Function.Surjective f) :
    ModalFormula.frameLogic K R₁ ⊆ ModalFormula.frameLogic K R₂ :=
  fun _ hφ ↦ hf.validOnFrame_of_surjective hsurj hφ

end SetRel

namespace ModalFormula
variable {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Frame-logic inclusion via finite-support valuation bisimulations: if for every finite variable
set $S \subseteq K$ and valuation $V_2$ on $W_2$ there exist a valuation $V_1$ on $W_1$ and a
surjective-on-$W_2$ bisimulation $Z$ for $S$-atoms, then
`ModalFormula.frameLogic K R₁ ⊆ ModalFormula.frameLogic K R₂`. -/
theorem frameLogic_subset_of_forall_valuation_bisimulation
    {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    (h : ∀ (S : Set K), S.Finite → ∀ V₂ : K → Set W₂, ∃ (V₁ : K → Set W₁) (Z : SetRel W₁ W₂),
      (∀ z₁ z₂, (z₁, z₂) ∈ Z → (∀ k ∈ S, z₁ ∈ V₁ k ↔ z₂ ∈ V₂ k) ∧
        (∀ w₁', (z₁, w₁') ∈ R₁ → ∃ w₂', (z₂, w₂') ∈ R₂ ∧ (w₁', w₂') ∈ Z) ∧
        (∀ w₂', (z₂, w₂') ∈ R₂ → ∃ w₁', (z₁, w₁') ∈ R₁ ∧ (w₁', w₂') ∈ Z)) ∧
      ∀ w₂ : W₂, ∃ w₁ : W₁, (w₁, w₂) ∈ Z) :
    frameLogic K R₁ ⊆ frameLogic K R₂ := by
  classical
  intro φ hφ V₂ w₂
  obtain ⟨V₁, Z, hZ, hsurj⟩ := h φ.varsSet φ.finite_varsSet V₂
  obtain ⟨w₁, hw⟩ := hsurj w₂
  let V₁' : K → Set W₁ := fun k ↦ if k ∈ φ.varsSet then V₁ k else ∅
  let V₂' : K → Set W₂ := fun k ↦ if k ∈ φ.varsSet then V₂ k else ∅
  have hbisim : R₁.IsBisimulationBetween V₁' R₂ V₂' Z := by
    rw [SetRel.isBisimulationBetween_iff]; intro z₁ z₂ hz
    obtain ⟨hat, hzig, hzag⟩ := hZ z₁ z₂ hz
    refine ⟨fun k ↦ ?_, hzig, hzag⟩
    simp only [V₁', V₂']
    split_ifs with hk
    · exact hat k hk
    · rfl
  have hcongr₁ : ∀ k ∈ φ.varsSet, V₁' k = V₁ k := fun k hk ↦ by dsimp [V₁']; split_ifs; rfl
  have hcongr₂ : ∀ k ∈ φ.varsSet, V₂' k = V₂ k := fun k hk ↦ by dsimp [V₂']; split_ifs; rfl
  have hsat₁ : φ.Satisfies R₁ V₁' w₁ := (φ.satisfies_congr_varsSet hcongr₁).mpr (hφ V₁ w₁)
  exact (φ.satisfies_congr_varsSet hcongr₂).mp ((hbisim.satisfies_iff hw φ).mp hsat₁)

/-- Symmetric frame-logic equality criterion via finite-support valuation bisimulations in both
directions. -/
theorem frameLogic_eq_of_forall_valuation_bisimulation
    {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    (h₁₂ : ∀ (S : Set K), S.Finite → ∀ V₂ : K → Set W₂, ∃ (V₁ : K → Set W₁) (Z : SetRel W₁ W₂),
      (∀ z₁ z₂, (z₁, z₂) ∈ Z → (∀ k ∈ S, z₁ ∈ V₁ k ↔ z₂ ∈ V₂ k) ∧
        (∀ w₁', (z₁, w₁') ∈ R₁ → ∃ w₂', (z₂, w₂') ∈ R₂ ∧ (w₁', w₂') ∈ Z) ∧
        (∀ w₂', (z₂, w₂') ∈ R₂ → ∃ w₁', (z₁, w₁') ∈ R₁ ∧ (w₁', w₂') ∈ Z)) ∧
      ∀ w₂ : W₂, ∃ w₁ : W₁, (w₁, w₂) ∈ Z)
    (h₂₁ : ∀ (S : Set K), S.Finite → ∀ V₁ : K → Set W₁, ∃ (V₂ : K → Set W₂) (Z : SetRel W₂ W₁),
      (∀ z₂ z₁, (z₂, z₁) ∈ Z → (∀ k ∈ S, z₂ ∈ V₂ k ↔ z₁ ∈ V₁ k) ∧
        (∀ w₂', (z₂, w₂') ∈ R₂ → ∃ w₁', (z₁, w₁') ∈ R₁ ∧ (w₂', w₁') ∈ Z) ∧
        (∀ w₁', (z₁, w₁') ∈ R₁ → ∃ w₂', (z₂, w₂') ∈ R₂ ∧ (w₂', w₁') ∈ Z)) ∧
      ∀ w₁ : W₁, ∃ w₂ : W₂, (w₂, w₁) ∈ Z) :
    frameLogic K R₁ = frameLogic K R₂ :=
  Set.Subset.antisymm (frameLogic_subset_of_forall_valuation_bisimulation h₁₂)
    (frameLogic_subset_of_forall_valuation_bisimulation h₂₁)

end ModalFormula

namespace Ultrafilter
variable {K : Type u} {W : Type w}

/-- Canonical atomic valuation `Ultrafilter.modalVal V` on `Ultrafilter W`. -/
@[expose] def modalVal (V : K → Set W) (k : K) : Set (Ultrafilter W) := {u | V k ∈ u}

/-- Definitional expansion of `Ultrafilter.modalVal`. -/
lemma modalVal_def (V : K → Set W) (k : K) :
    modalVal V k = {u : Ultrafilter W | V k ∈ u} := rfl

/-- Membership characterization for `Ultrafilter.modalVal`. -/
@[simp, grind =] theorem mem_modalVal_iff {V : K → Set W} {k : K} {u : Ultrafilter W} :
    u ∈ modalVal V k ↔ V k ∈ u := Iff.rfl

/-- Ultrafilter Truth Lemma: an ultrafilter $u \in \mathrm{Ultrafilter}\, W$ satisfies $\varphi$
in `(R.ultrafilterExtension, modalVal V)` iff `φ.truthSet R V ∈ u`. -/
theorem satisfies_ultrafilterExtension_modalVal_iff (R : SetRel W W) (V : K → Set W)
    (u : Ultrafilter W) (φ : ModalFormula K) :
    φ.Satisfies R.ultrafilterExtension (modalVal V) u ↔ φ.truthSet R V ∈ u := by
  induction φ generalizing u with
  | var k => simp [ModalFormula.satisfies_var]
  | top =>
    rw [ModalFormula.truthSet_def]; simp only [ModalFormula.satisfies_top, true_iff]
    exact Filter.univ_mem
  | bot => simp
  | and φ ψ ihφ ihψ =>
    rw [ModalFormula.truthSet_def]; simp only [ModalFormula.satisfies_and, ihφ u, ihψ u]
    exact Filter.inter_mem_iff.symm
  | or φ ψ ihφ ihψ =>
    rw [ModalFormula.truthSet_def]
    simp only [ModalFormula.satisfies_or, ihφ u, ihψ u, Ultrafilter.union_mem_iff]
  | neg φ ih =>
    rw [ModalFormula.truthSet_def]
    simp only [ModalFormula.satisfies_neg, ih u, Ultrafilter.compl_mem_iff_notMem]
  | box φ ih =>
    simp only [ModalFormula.satisfies_box, ih, SetRel.forall_ultrafilterExtension_mem_iff,
      ModalFormula.truthSet_box_eq_core]
  | dia φ ih =>
    simp only [ModalFormula.satisfies_dia, ih, SetRel.exists_ultrafilterExtension_and_mem_iff,
      SetRel.pred_eq_preimage, ModalFormula.truthSet_dia_eq_preimage]

/-- Truth set of $\varphi$ in `(R.ultrafilterExtension, modalVal V)` equals
`{u | φ.truthSet R V ∈ u}`. -/
theorem truthSet_ultrafilterExtension_modalVal (R : SetRel W W) (V : K → Set W)
    (φ : ModalFormula K) :
    φ.truthSet R.ultrafilterExtension (modalVal V) = {u : Ultrafilter W | φ.truthSet R V ∈ u} := by
  ext u
  rw [← ModalFormula.satisfies_iff, satisfies_ultrafilterExtension_modalVal_iff, Set.mem_ofPred_eq]

/-- Specialization of the ultrafilter truth lemma to principal ultrafilters `pure w`. -/
theorem satisfies_ultrafilterExtension_modalVal_pure_iff (R : SetRel W W) (V : K → Set W)
    (w : W) (φ : ModalFormula K) :
    φ.Satisfies R.ultrafilterExtension (modalVal V) (pure w) ↔ φ.Satisfies R V w := by
  rw [satisfies_ultrafilterExtension_modalVal_iff, Ultrafilter.mem_pure,
    ← ModalFormula.satisfies_iff]

/-- Every world $w \in W$ is modally equivalent to `pure w` in
`(R.ultrafilterExtension, modalVal V)`. -/
theorem modalEquiv_pure (R : SetRel W W) (V : K → Set W) (w : W) :
    ModalFormula.ModalEquiv R V w R.ultrafilterExtension (modalVal V) (pure w) :=
  fun φ ↦ (satisfies_ultrafilterExtension_modalVal_pure_iff R V w φ).symm

end Ultrafilter

namespace ModalFormula
variable {K : Type u} {W : Type w}

/-- Every modal formula valid on `R.ultrafilterExtension` is valid on the base frame $R$. -/
theorem frameLogic_ultrafilterExtension_subset (R : SetRel W W) :
    frameLogic K R.ultrafilterExtension ⊆ frameLogic K R :=
  fun φ hφ V w ↦ (Ultrafilter.modalEquiv_pure R V w φ).mpr (hφ (Ultrafilter.modalVal V) (pure w))

end ModalFormula
end VariableSupportFrameLogicAndTruthLemma

section FirstOrderGraphBridge
universe u w w₁ w₂
namespace SetRel
variable {W : Type w}

/-- First-order structure on `W` in `FirstOrder.Language.graph` induced by `R : SetRel W W`. -/
@[expose, instance_reducible] def toGraphStructure (R : SetRel W W) :
    FirstOrder.Language.graph.Structure W where
  RelMap | .adj => fun x ↦ (x 0, x 1) ∈ R

end SetRel

namespace FirstOrder.Language
open Structure

/-- Homogeneous binary relation `SetRel W W` extracted from any
`FirstOrder.Language.graph.Structure` on $W$. -/
@[expose] def graphRelSet (W : Type w) [FirstOrder.Language.graph.Structure W] : SetRel W W :=
  {p | RelMap adj ![p.1, p.2]}

/-- Definitional expansion of `FirstOrder.Language.graphRelSet`. -/
lemma graphRelSet_def (W : Type w) [FirstOrder.Language.graph.Structure W] :
    graphRelSet W = {p : W × W | RelMap adj ![p.1, p.2]} := rfl

/-- Membership characterization for `FirstOrder.Language.graphRelSet`. -/
@[simp, grind =] theorem mem_graphRelSet_iff {W : Type w} [FirstOrder.Language.graph.Structure W]
    {x y : W} : (x, y) ∈ graphRelSet W ↔ RelMap adj ![x, y] := Iff.rfl

/-- Recovering a relation from `R.toGraphStructure` via `FirstOrder.Language.graphRelSet` yields
$R$. -/
@[simp] theorem graphRelSet_toGraphStructure {W : Type w} (R : SetRel W W) :
    @graphRelSet W R.toGraphStructure = R := by ext ⟨x, y⟩; rfl

/-- Reconstructing a `FirstOrder.Language.graph.Structure` from `FirstOrder.Language.graphRelSet W`
recovers the original structure. -/
@[simp] theorem toGraphStructure_graphRelSet {W : Type w}
    [S : FirstOrder.Language.graph.Structure W] : (graphRelSet W).toGraphStructure = S := by
  ext
  case funMap n f xs => exact isEmptyElim f
  case RelMap n r xs =>
    match n, r with
    | 2, .adj =>
      rw [iff_eq_eq]; change ((xs 0, xs 1) ∈ graphRelSet W) = RelMap adj xs
      rw [mem_graphRelSet_iff]; refine congr rfl (funext ?_); simp [Fin.forall_fin_two]

end FirstOrder.Language

namespace Ultrafilter
open FirstOrder FirstOrder.Language Structure

/-- Canonical `FirstOrder.Language.graph.Structure` on `Ultrafilter W` induced by
`(FirstOrder.Language.graphRelSet W).ultrafilterExtension`. -/
instance instGraphStructure {W : Type w} [FirstOrder.Language.graph.Structure W] :
    FirstOrder.Language.graph.Structure (Ultrafilter W) :=
  (FirstOrder.Language.graphRelSet W).ultrafilterExtension.toGraphStructure

/-- The binary relation extracted from `Ultrafilter.instGraphStructure` equals
`(FirstOrder.Language.graphRelSet W).ultrafilterExtension`. -/
theorem graphRelSet_eq (W : Type w) [FirstOrder.Language.graph.Structure W] :
    FirstOrder.Language.graphRelSet (Ultrafilter W) =
      (FirstOrder.Language.graphRelSet W).ultrafilterExtension :=
  FirstOrder.Language.graphRelSet_toGraphStructure _

/-- Adjacency in `Ultrafilter.instGraphStructure` holds iff the pair belongs to
`(FirstOrder.Language.graphRelSet W).ultrafilterExtension`. -/
@[simp] theorem relMap_adj_iff {W : Type w} [FirstOrder.Language.graph.Structure W]
    (x : Fin 2 → Ultrafilter W) :
    RelMap adj x ↔ (x 0, x 1) ∈ (FirstOrder.Language.graphRelSet W).ultrafilterExtension :=
  Iff.rfl

/-- Canonical first-order graph embedding `pure : W ↪[FirstOrder.Language.graph] Ultrafilter W`. -/
@[expose] def pureGraphEmbedding (W : Type w) [FirstOrder.Language.graph.Structure W] :
    W ↪[FirstOrder.Language.graph] Ultrafilter W where
  toFun := pure
  inj' := Ultrafilter.pure_injective
  map_fun' := fun {n} f ↦ isEmptyElim f
  map_rel' := fun {n} r x ↦ by
    match n, r with
    | 2, .adj =>
      have hvec : ![x 0, x 1] = x := funext fun i ↦ by match i with | 0 => rfl | 1 => rfl
      simp only [relMap_adj_iff, Function.comp_apply, SetRel.pure_mem_ultrafilterExtension_iff,
        mem_graphRelSet_iff, hvec]

/-- Evaluating `Ultrafilter.pureGraphEmbedding` on $w$ yields `pure w`. -/
@[simp] theorem pureGraphEmbedding_apply (W : Type w) [FirstOrder.Language.graph.Structure W]
    (w : W) : pureGraphEmbedding W w = pure w := rfl

/-- Functorial lift of a first-order graph embedding $W_1 \hookrightarrow W_2$ to
$\mathrm{Ultrafilter}\, W_1 \hookrightarrow \mathrm{Ultrafilter}\, W_2$. -/
@[expose] def mapGraphEmbedding {W₁ : Type w₁} {W₂ : Type w₂}
    [FirstOrder.Language.graph.Structure W₁] [FirstOrder.Language.graph.Structure W₂]
    (f : W₁ ↪[FirstOrder.Language.graph] W₂) :
    Ultrafilter W₁ ↪[FirstOrder.Language.graph] Ultrafilter W₂ where
  toFun := Ultrafilter.map f
  inj' _ _ h :=
    Ultrafilter.coe_injective (Filter.map_injective f.injective (congrArg Ultrafilter.toFilter h))
  map_fun' := fun {n} fn ↦ isEmptyElim fn
  map_rel' := fun {n} r x ↦ by
    match n, r with
    | 2, .adj =>
      simp only [relMap_adj_iff, Function.comp_apply]
      refine SetRel.map_mem_ultrafilterExtension_iff f.injective (fun a b ↦ ?_) (x 0) (x 1)
      have hcomp : ![f a, f b] = (f ∘ ![a, b]) :=
        funext fun i ↦ by match i with | 0 => rfl | 1 => rfl
      simp only [mem_graphRelSet_iff, hcomp, f.map_rel]

/-- Evaluating `Ultrafilter.mapGraphEmbedding` on $u$ yields `Ultrafilter.map f u`. -/
@[simp] theorem mapGraphEmbedding_apply {W₁ : Type w₁} {W₂ : Type w₂}
    [FirstOrder.Language.graph.Structure W₁] [FirstOrder.Language.graph.Structure W₂]
    (f : W₁ ↪[FirstOrder.Language.graph] W₂) (u : Ultrafilter W₁) :
    mapGraphEmbedding f u = Ultrafilter.map f u := rfl

/-- `Ultrafilter.mapGraphEmbedding` preserves identity embeddings. -/
@[simp] theorem mapGraphEmbedding_refl (W : Type w) [FirstOrder.Language.graph.Structure W] :
    mapGraphEmbedding (Embedding.refl FirstOrder.Language.graph W) =
      Embedding.refl FirstOrder.Language.graph (Ultrafilter W) := by ext u s; rfl

/-- `Ultrafilter.mapGraphEmbedding` preserves composition of graph embeddings. -/
@[simp] theorem mapGraphEmbedding_comp {W₁ : Type w₁} {W₂ : Type w₂} {W₃ : Type*}
    [FirstOrder.Language.graph.Structure W₁] [FirstOrder.Language.graph.Structure W₂]
    [FirstOrder.Language.graph.Structure W₃]
    (g : W₂ ↪[FirstOrder.Language.graph] W₃) (f : W₁ ↪[FirstOrder.Language.graph] W₂) :
    mapGraphEmbedding (g.comp f) = (mapGraphEmbedding g).comp (mapGraphEmbedding f) := by
  ext u s; rfl

end Ultrafilter

namespace FirstOrder.Language.Equiv
open Structure

/-- Functorial lift of a first-order graph isomorphism $e : W_1 \simeq[\mathrm{graph}] W_2$ to
$\mathrm{Ultrafilter}\, W_1 \simeq[\mathrm{graph}] \mathrm{Ultrafilter}\, W_2$. -/
@[expose] def ultrafilterGraphEquiv {W₁ : Type w₁} {W₂ : Type w₂}
    [FirstOrder.Language.graph.Structure W₁] [FirstOrder.Language.graph.Structure W₂]
    (e : W₁ ≃[FirstOrder.Language.graph] W₂) :
    Ultrafilter W₁ ≃[FirstOrder.Language.graph] Ultrafilter W₂ where
  toFun := Ultrafilter.map e
  invFun := Ultrafilter.map e.symm
  left_inv u := by
    rw [Ultrafilter.map_map]
    have hid : ((e.symm : W₂ → W₁) ∘ (e : W₁ → W₂)) = id := funext e.symm_apply_apply
    rw [hid, Ultrafilter.map_id]
  right_inv v := by
    rw [Ultrafilter.map_map]
    have hid : ((e : W₁ → W₂) ∘ (e.symm : W₂ → W₁)) = id := funext e.apply_symm_apply
    rw [hid, Ultrafilter.map_id]
  map_fun' := fun {n} fn ↦ isEmptyElim fn
  map_rel' := fun {n} r x ↦ (Ultrafilter.mapGraphEmbedding e.toEmbedding).map_rel' r x

/-- Evaluating `FirstOrder.Language.Equiv.ultrafilterGraphEquiv` yields `Ultrafilter.map e u`. -/
@[simp] theorem ultrafilterGraphEquiv_apply {W₁ : Type w₁} {W₂ : Type w₂}
    [FirstOrder.Language.graph.Structure W₁] [FirstOrder.Language.graph.Structure W₂]
    (e : W₁ ≃[FirstOrder.Language.graph] W₂) (u : Ultrafilter W₁) :
    e.ultrafilterGraphEquiv u = Ultrafilter.map e u := rfl

/-- `FirstOrder.Language.Equiv.ultrafilterGraphEquiv` commutes with equivalence inversion. -/
@[simp] theorem ultrafilterGraphEquiv_symm {W₁ : Type w₁} {W₂ : Type w₂}
    [FirstOrder.Language.graph.Structure W₁] [FirstOrder.Language.graph.Structure W₂]
    (e : W₁ ≃[FirstOrder.Language.graph] W₂) :
    e.ultrafilterGraphEquiv.symm = e.symm.ultrafilterGraphEquiv := rfl

/-- `FirstOrder.Language.Equiv.ultrafilterGraphEquiv` preserves identity equivalences. -/
@[simp] theorem ultrafilterGraphEquiv_refl (W : Type w) [FirstOrder.Language.graph.Structure W] :
    (Equiv.refl FirstOrder.Language.graph W).ultrafilterGraphEquiv =
      Equiv.refl FirstOrder.Language.graph (Ultrafilter W) := by ext u s; rfl

/-- `FirstOrder.Language.Equiv.ultrafilterGraphEquiv` preserves composition of equivalences. -/
theorem ultrafilterGraphEquiv_comp {W₁ : Type w₁} {W₂ : Type w₂} {W₃ : Type*}
    [FirstOrder.Language.graph.Structure W₁] [FirstOrder.Language.graph.Structure W₂]
    [FirstOrder.Language.graph.Structure W₃]
    (e₂ : W₂ ≃[FirstOrder.Language.graph] W₃) (e₁ : W₁ ≃[FirstOrder.Language.graph] W₂) :
    (e₂.comp e₁).ultrafilterGraphEquiv =
      e₂.ultrafilterGraphEquiv.comp e₁.ultrafilterGraphEquiv := by ext u s; rfl

private lemma isFrameBoundedMorphism_of_graphEquiv {W₁ : Type w₁} {W₂ : Type w₂}
    [FirstOrder.Language.graph.Structure W₁] [FirstOrder.Language.graph.Structure W₂]
    (e : W₁ ≃[FirstOrder.Language.graph] W₂) :
    (FirstOrder.Language.graphRelSet W₁).IsFrameBoundedMorphism
      (FirstOrder.Language.graphRelSet W₂) e := by
  rw [SetRel.isFrameBoundedMorphism_iff]
  have hrel : ∀ x y : W₁, (e x, e y) ∈ FirstOrder.Language.graphRelSet W₂ ↔
      (x, y) ∈ FirstOrder.Language.graphRelSet W₁ := fun x y ↦ by
    have hcomp : ![e x, e y] = (e ∘ ![x, y]) :=
      funext fun i ↦ by match i with | 0 => rfl | 1 => rfl
    simp only [FirstOrder.Language.mem_graphRelSet_iff, hcomp, e.map_rel]
  refine ⟨fun x y hxy ↦ (hrel x y).mpr hxy, fun x z hxz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩⟩
  exact (hrel x (e.symm z)).mp (by simpa only [e.apply_symm_apply] using hxz)

/-- Every first-order graph equivalence $W_1 \simeq[\mathrm{graph}] W_2$ preserves modal frame
logics identically. -/
theorem frameLogic_graphRelSet_eq {K : Type u} {W₁ : Type w₁} {W₂ : Type w₂}
    [FirstOrder.Language.graph.Structure W₁] [FirstOrder.Language.graph.Structure W₂]
    (e : W₁ ≃[FirstOrder.Language.graph] W₂) :
    ModalFormula.frameLogic K (FirstOrder.Language.graphRelSet W₁) =
      ModalFormula.frameLogic K (FirstOrder.Language.graphRelSet W₂) :=
  Set.Subset.antisymm
    ((isFrameBoundedMorphism_of_graphEquiv e).frameLogic_subset_of_surjective e.surjective)
    ((isFrameBoundedMorphism_of_graphEquiv e.symm).frameLogic_subset_of_surjective
      e.symm.surjective)

end FirstOrder.Language.Equiv
end FirstOrderGraphBridge

section BenchmarkWitnesses
namespace SetRel

/-- Any ultrafilter on $\mathbb{N}$ containing the complement of every finite subset is
nonprincipal (`u ≠ pure n` for every `n : ℕ`). -/
theorem ne_pure_of_compl_finite_mem {u : Ultrafilter ℕ} (hu : ∀ s : Set ℕ, s.Finite → sᶜ ∈ u)
    (n : ℕ) : u ≠ pure n := by
  intro hnp
  have hmem : {n} ∈ (u : Filter ℕ) := by rw [hnp]; exact Set.mem_singleton n
  exact Filter.compl_notMem hmem (hu {n} (Set.finite_singleton n))

/-- Every ultrafilter $u$ on $\mathbb{N}$ containing the complement of every finite subset has a
self-loop in $R_{>}^{\mathrm{ue}}$ for $R_{>} = \{(n, m) \mid m < n\}$. -/
theorem self_mem_ultrafilterExtension_gt_of_compl_finite_mem {u : Ultrafilter ℕ}
    (hu : ∀ s : Set ℕ, s.Finite → sᶜ ∈ u) :
    (u, u) ∈ SetRel.ultrafilterExtension ({p : ℕ × ℕ | p.2 < p.1} : SetRel ℕ ℕ) := by
  intro X hX; obtain ⟨m, hmX⟩ := Ultrafilter.nonempty_of_mem hX
  refine Filter.mem_of_superset (hu _ (Finset.finite_toSet (Finset.range (m + 1))))
    fun n hn ↦ ⟨m, hmX, ?_⟩
  simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt] at hn; exact hn

/-- Existence of a nonprincipal ultrafilter on $\mathbb{N}$ with a self-loop in
$R_{>}^{\mathrm{ue}}$ for $R_{>} = \{(n, m) \mid m < n\}$. -/
theorem exists_nonprincipal_self_mem_ultrafilterExtension_gt :
    ∃ u : Ultrafilter ℕ, (∀ n : ℕ, u ≠ pure n) ∧
      (u, u) ∈ SetRel.ultrafilterExtension ({p : ℕ × ℕ | p.2 < p.1} : SetRel ℕ ℕ) :=
  ⟨Filter.hyperfilter ℕ,
    ne_pure_of_compl_finite_mem (fun _ hs ↦ Filter.compl_mem_hyperfilter_of_finite hs),
    self_mem_ultrafilterExtension_gt_of_compl_finite_mem
      (fun _ hs ↦ Filter.compl_mem_hyperfilter_of_finite hs)⟩

/-- Non-vacuity positive witness on $\mathbb{N}$: under $R_{\mathrm{succ}} = \{(n, n + 1)\}$,
`Filter.hyperfilter ℕ` is nonprincipal and distinct from its shift yet accesses it in
`R_succ.ultrafilterExtension`, and `(pure 0, pure 1) ∈ R_succ.ultrafilterExtension`. -/
theorem exists_nontrivial_mem_ultrafilterExtension_nat :
    ∃ (R : SetRel ℕ ℕ) (u v : Ultrafilter ℕ),
      (∀ n : ℕ, u ≠ pure n) ∧ u ≠ v ∧ (u, v) ∈ R.ultrafilterExtension ∧
        (pure 0, pure 1) ∈ R.ultrafilterExtension := by
  let R : SetRel ℕ ℕ := {p : ℕ × ℕ | p.2 = p.1 + 1}
  let u : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let v : Ultrafilter ℕ := u.map (· + 1)
  refine ⟨R, u, v,
    ne_pure_of_compl_finite_mem (fun _ hs ↦ Filter.compl_mem_hyperfilter_of_finite hs),
    fun huv ↦ ?_, fun X hX ↦ ?_, ?_⟩
  · let even : Set ℕ := {n : ℕ | n % 2 = 0}
    have hpre : (· + 1) ⁻¹' even = evenᶜ := by
      ext n; simp only [Set.mem_preimage, Set.mem_compl_iff, even, Set.mem_ofPred_eq]; omega
    rcases u.mem_or_compl_mem even with heven | hevenc
    · have hvin : even ∈ v := huv ▸ heven
      rw [Ultrafilter.mem_map, hpre] at hvin
      exact Filter.compl_notMem heven hvin
    · have hvnot : even ∉ v := huv ▸ (Ultrafilter.compl_mem_iff_notMem.mp hevenc)
      rw [Ultrafilter.mem_map, hpre] at hvnot
      exact hvnot hevenc
  · rw [Ultrafilter.mem_map] at hX
    exact Filter.mem_of_superset hX fun n hn ↦ ⟨n + 1, hn, rfl⟩
  · rw [pure_mem_ultrafilterExtension_iff]; rfl

/-- Non-tautology negative witness on $\mathbb{N}$: `(pure 0, pure 2) ∉ R_succ.ultrafilterExtension`
for the successor relation on $\mathbb{N}$. -/
theorem exists_nontrivial_not_mem_ultrafilterExtension_nat :
    ∃ (R : SetRel ℕ ℕ) (u v : Ultrafilter ℕ), (u, v) ∉ R.ultrafilterExtension :=
  ⟨{p : ℕ × ℕ | p.2 = p.1 + 1}, pure 0, pure 2, fun h ↦ by
    have h02 : ((0 : ℕ), (2 : ℕ)) ∈ ({p : ℕ × ℕ | p.2 = p.1 + 1} : SetRel ℕ ℕ) :=
      pure_mem_ultrafilterExtension_iff.mp h
    simp only [Set.mem_ofPred_eq] at h02; omega⟩

end SetRel

namespace ModalFormula

/-- Non-vacuity and sharpness witness on $\mathbb{N}$: for $R_{>} = \{(n, m) \mid m < n\}$,
Löb's formula $\Box(\Box p_0 \to p_0) \to \Box p_0$ belongs to `frameLogic ℕ R` but not to
`frameLogic ℕ R.ultrafilterExtension`, witnessing strict inclusion
`frameLogic ℕ R.ultrafilterExtension ⊂ frameLogic ℕ R`. -/
theorem exists_nontrivial_frameLogic_strict_subset_nat :
    ∃ (R : SetRel ℕ ℕ) (φ : ModalFormula ℕ),
      R.Nonempty ∧
        frameLogic ℕ R.ultrafilterExtension ⊆ frameLogic ℕ R ∧
        φ ∈ frameLogic ℕ R ∧ φ ∉ frameLogic ℕ R.ultrafilterExtension := by
  let R : SetRel ℕ ℕ := {p : ℕ × ℕ | p.2 < p.1}
  let p₀ : ModalFormula ℕ := var 0
  let φ : ModalFormula ℕ := (p₀.box.imp p₀).box.imp p₀.box
  refine ⟨R, φ, ⟨(1, 0), Nat.zero_lt_one⟩, frameLogic_ultrafilterExtension_subset R, ?_, ?_⟩
  · intro V n
    rw [satisfies_imp, satisfies_box, satisfies_box]
    intro hlob m hm
    have hind : ∀ k : ℕ, (∀ j ≤ k, (p₀.box.imp p₀).Satisfies R V j) → k ∈ V 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        have hbox : p₀.box.Satisfies R V k := fun j hkj ↦
          ih j hkj fun i hij ↦ hk i (Nat.le_trans hij (Nat.le_of_lt hkj))
        exact satisfies_var.mp ((satisfies_imp.mp (hk k (Nat.le_refl k))) hbox)
    exact hind m fun j hj ↦ hlob j (Nat.lt_of_le_of_lt hj hm)
  · intro hvalid
    obtain ⟨u, _, huu⟩ := SetRel.exists_nonprincipal_self_mem_ultrafilterExtension_gt
    let V : ℕ → Set (Ultrafilter ℕ) := fun _ ↦ {v : Ultrafilter ℕ | v ≠ u}
    have hsat := satisfies_imp.mp (hvalid V u)
    have hprem : (p₀.box.imp p₀).box.Satisfies R.ultrafilterExtension V u := by
      intro v _; rw [← satisfies_iff, satisfies_imp]; intro hvbox
      by_cases hvu : v = u
      · subst v; exact False.elim ((hvbox u huu) rfl)
      · exact hvu
    exact (hsat hprem u huu) rfl

end ModalFormula

namespace FirstOrder.Language

/-- Positive non-vacuity witness on $\mathbb{N}$: swapping $0$ and $1$ defines a non-identity
first-order graph isomorphism between two distinct graph structures on $\mathbb{N}$, lifting to a
non-identity `ultrafilterGraphEquiv` and equating their modal frame logics. -/
theorem Equiv.exists_nontrivial_ultrafilterGraphEquiv_nat :
    ∃ (S₁ S₂ : Language.graph.Structure ℕ) (e : @Language.Equiv Language.graph ℕ ℕ S₁ S₂),
      S₁ ≠ S₂ ∧
        @Language.Equiv.ultrafilterGraphEquiv ℕ ℕ S₁ S₂ e (pure 0) ≠ pure 0 ∧
        ModalFormula.frameLogic ℕ (@graphRelSet ℕ S₁) =
          ModalFormula.frameLogic ℕ (@graphRelSet ℕ S₂) := by
  let s : _root_.Equiv ℕ ℕ := _root_.Equiv.swap 0 1
  let R₁ : SetRel ℕ ℕ := {p : ℕ × ℕ | p.2 = p.1 + 1}
  let R₂ : SetRel ℕ ℕ := {p : ℕ × ℕ | s.symm p.2 = s.symm p.1 + 1}
  let S₁ : Language.graph.Structure ℕ := R₁.toGraphStructure
  let S₂ : Language.graph.Structure ℕ := R₂.toGraphStructure
  let e : @Language.Equiv Language.graph ℕ ℕ S₁ S₂ :=
    @Language.Equiv.mk Language.graph ℕ ℕ S₁ S₂ s (fun {n} f ↦ isEmptyElim f) fun {n} r x ↦ by
      match n, r with
      | 2, .adj =>
        change (s (x 0), s (x 1)) ∈ R₂ ↔ (x 0, x 1) ∈ R₁
        simp [R₁, R₂]
  refine ⟨S₁, S₂, e, fun hS ↦ ?_, fun hp0 ↦ ?_,
    @Language.Equiv.frameLogic_graphRelSet_eq ℕ ℕ ℕ S₁ S₂ e⟩
  · have h12 : @Structure.RelMap Language.graph ℕ S₁ 2 Language.adj ![1, 2] := by
      change ((1 : ℕ), (2 : ℕ)) ∈ R₁; rfl
    have h12' : @Structure.RelMap Language.graph ℕ S₂ 2 Language.adj ![1, 2] := hS ▸ h12
    change s.symm 2 = s.symm 1 + 1 at h12'
    have hs2 : s.symm 2 = 2 := _root_.Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    have hs1 : s.symm 1 = 0 := _root_.Equiv.swap_apply_right 0 1
    omega
  · have he0 : e 0 = 1 := by change s 0 = 1; exact _root_.Equiv.swap_apply_left 0 1
    have hp0' : (pure (e 0) : Ultrafilter ℕ) = pure 0 := hp0
    rw [he0] at hp0'
    have h10 : (1 : ℕ) = 0 := Ultrafilter.pure_injective hp0'
    omega

/-- Negative non-tautology witness on $\mathbb{N}$: under $R_{\mathrm{succ}} = \{(n, n + 1)\}$,
no first-order graph embedding equals `_root_.Equiv.swap 0 1`. -/
theorem exists_nontrivial_not_graphEmbedding_nat :
    ∃ (S : Language.graph.Structure ℕ) (f : ℕ → ℕ),
      ¬ ∃ e : @Language.Embedding Language.graph ℕ ℕ S S, (e : ℕ → ℕ) = f := by
  let R : SetRel ℕ ℕ := {p : ℕ × ℕ | p.2 = p.1 + 1}
  let S : Language.graph.Structure ℕ := R.toGraphStructure
  refine ⟨S, _root_.Equiv.swap (0 : ℕ) 1, fun ⟨e, he⟩ ↦ ?_⟩
  have h12 : @Structure.RelMap Language.graph ℕ S 2 Language.adj ![1, 2] := by
    change ((1 : ℕ), (2 : ℕ)) ∈ R; rfl
  have hmap : @Structure.RelMap Language.graph ℕ S 2 Language.adj (e ∘ ![1, 2]) :=
    (e.map_rel Language.adj ![1, 2]).mpr h12
  have he1 : e 1 = 0 := by rw [he]; exact _root_.Equiv.swap_apply_right 0 1
  have he2 : e 2 = 2 := by rw [he]; exact _root_.Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have h02 : ((0 : ℕ), (2 : ℕ)) ∈ R := by change (e 1, e 2) ∈ R at hmap; rwa [he1, he2] at hmap
  simp only [R, Set.mem_ofPred_eq] at h02; omega

end FirstOrder.Language
end BenchmarkWitnesses
