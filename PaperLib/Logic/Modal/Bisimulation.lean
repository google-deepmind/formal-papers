module

public import PaperLib.Logic.Modal.Defs
public import PaperLib.Logic.NeighborhoodModal.Semantics

/-!
# Unimodal and Multimodal Kripke Bisimulations, Group Bisimilarity, and Modal Invariance

This module develops Kripke bisimulations and bisimilarity both for unimodal relational Kripke
structures on Mathlib's binary-relation carrier `SetRel` and directed-graph carrier `Digraph`
over `ModalFormula K`, and for multimodal relational Kripke structures
$(R : I \to \mathrm{SetRel}\, W\, W, V : P \to \mathcal{P}(W))$ over `MultiModal.Formula I P`:
- Single-frame unimodal Kripke bisimulations (`SetRel.IsBisimulation`, `Digraph.IsBisimulation`),
  closure under the diagonal (`SetRel.isBisimulation_id`), relational inverse
  (`SetRel.IsBisimulation.inv`), coordinate swap (`SetRel.IsBisimulation.swap`), binary,
  set-theoretic, and indexed unions (`SetRel.IsBisimulation.union`, `SetRel.isBisimulation_sUnion`,
  `SetRel.isBisimulation_iUnion`), symmetrization (`SetRel.IsBisimulation.union_inv`,
  `SetRel.IsBisimulation.union_swap`), and relational composition (`SetRel.IsBisimulation.comp`).
- Single-frame unimodal bisimilarity (`SetRel.Bisimilar`, `Digraph.Bisimilar`), its symmetrized
  bisimulation characterization (`SetRel.bisimilar_iff_exists_symm`), equivalence-relation
  structure (`SetRel.equivalence_bisimilar`, `Digraph.equivalence_bisimilar`), and characterization
  as the greatest Kripke bisimulation under inclusion (`SetRel.isBisimulation_bisimilar`,
  `SetRel.isGreatest_isBisimulation_bisimilar`).
- Cross-frame unimodal Kripke bisimulations and bisimilarity (`SetRel.IsBisimulationBetween`,
  `SetRel.BisimilarBetween`), closure under converse and relational composition, graph bridges from
  bounded morphisms (`SetRel.IsBoundedMorphism.isBisimulationBetween_graph`,
  `SetRel.IsBoundedMorphism.bisimilarBetween`), and exact reduction to single-frame bisimilarity on
  the disjoint union (`SetRel.bisimilarBetween_iff_disjUnion_bisimilar`).
- Cross-frame multimodal Kripke bisimulations (`MultiModal.IsBisimulationBetween`), pointed
  bisimilarity (`MultiModal.BisimilarBetween`), $G$-bisimilarity
  (`MultiModal.GroupBisimilarBetween`) for a modality subset $G \subseteq I$, modal equivalence
  (`MultiModal.Formula.ModalEquiv`), and $G$-indistinguishability
  (`MultiModal.Formula.GroupModalEquiv`).
- Bisimulation invariance of unimodal and multimodal satisfaction and modal equivalence
  (`SetRel.IsBisimulationBetween.satisfies_iff`, `SetRel.IsBisimulation.satisfies_iff`,
  `SetRel.BisimilarBetween.modalEquiv`, `SetRel.Bisimilar.modalEquiv`,
  `Digraph.IsBisimulation.satisfies_iff`, `Digraph.Bisimilar.modalEquiv`,
  `MultiModal.IsBisimulationBetween.satisfies_iff`, `MultiModal.BisimilarBetween.modalEquiv`,
  `MultiModal.GroupBisimilarBetween.groupModalEquiv`).

## Main declarations

- `SetRel.IsBisimulation`, `SetRel.Bisimilar`, `Digraph.IsBisimulation`, `Digraph.Bisimilar`:
  single-frame Kripke bisimulations and bisimilarity on `SetRel` and `Digraph`.
- `SetRel.bisimilar_iff_exists_symm`, `SetRel.equivalence_bisimilar`,
  `SetRel.isBisimulation_bisimilar`, `SetRel.isGreatest_isBisimulation_bisimilar`: symmetrized
  characterization, equivalence-relation structure, and greatest-bisimulation theorem.
- `SetRel.IsBisimulationBetween`, `SetRel.BisimilarBetween`,
  `SetRel.IsBoundedMorphism.isBisimulationBetween_graph`,
  `SetRel.IsBoundedMorphism.bisimilarBetween`, `SetRel.bisimilarBetween_iff_disjUnion_bisimilar`:
  cross-frame bisimulations and bisimilarity, bounded-morphism graph bridges, and disjoint-union
  reduction.
- `SetRel.IsBisimulationBetween.satisfies_iff`, `SetRel.IsBisimulation.satisfies_iff`,
  `SetRel.BisimilarBetween.modalEquiv`, `SetRel.Bisimilar.modalEquiv`,
  `Digraph.IsBisimulation.satisfies_iff`, `Digraph.Bisimilar.modalEquiv`: bisimulation invariance of
  classical modal logic.
- `MultiModal.IsBisimulationBetween`, `MultiModal.BisimilarBetween`,
  `MultiModal.GroupBisimilarBetween`: multimodal bisimulations, pointed bisimilarity, and
  $G$-bisimilarity with equivalence, monotonicity, and composition properties.
- `MultiModal.Formula.ModalEquiv`, `MultiModal.Formula.GroupModalEquiv`,
  `MultiModal.IsBisimulationBetween.satisfies_iff`, `MultiModal.BisimilarBetween.modalEquiv`,
  `MultiModal.GroupBisimilarBetween.groupModalEquiv`: multimodal satisfaction invariance and
  $G$-indistinguishability.

## References

* Marco Maggesi, Cosimo Perini Brogi, *Mechanising G\"odel-L\"ob provability logic in HOL
  Light*, arXiv:2205.03659 (2022) (source licensed under CC BY 4.0).
-/

public section

/- Explicit universe variables keep `K, P` independent of `W` and `Wᵢ`. -/
universe u v w w₁ w₂ w₃ ι

section Bisimulations

namespace SetRel

variable {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂} {W₃ : Type w₃}

/-- A binary relation `B : SetRel W W` is a *Kripke bisimulation* (`SetRel.IsBisimulation`) on
$(W, R, V)$ if every pair $(w, v) \in B$ satisfies atomic valuation agreement, the forth (zig)
condition, and the back (zag) condition. -/
@[expose] def IsBisimulation (R : SetRel W W) (V : K → Set W) (B : SetRel W W) : Prop :=
  ∀ w v : W, (w, v) ∈ B →
    (∀ k : K, w ∈ V k ↔ v ∈ V k) ∧
      (∀ w' : W, (w, w') ∈ R → ∃ v' : W, (v, v') ∈ R ∧ (w', v') ∈ B) ∧
      (∀ v' : W, (v, v') ∈ R → ∃ w' : W, (w, w') ∈ R ∧ (w', v') ∈ B)

/-- Definitional expansion of `SetRel.IsBisimulation`. -/
lemma isBisimulation_def (R : SetRel W W) (V : K → Set W) (B : SetRel W W) :
    R.IsBisimulation V B =
      (∀ w v : W, (w, v) ∈ B →
        (∀ k : K, w ∈ V k ↔ v ∈ V k) ∧
          (∀ w' : W, (w, w') ∈ R → ∃ v' : W, (v, v') ∈ R ∧ (w', v') ∈ B) ∧
          (∀ v' : W, (v, v') ∈ R → ∃ w' : W, (w, w') ∈ R ∧ (w', v') ∈ B)) :=
  rfl

/-- Unfolding characterization of `SetRel.IsBisimulation`. -/
@[simp, grind =]
theorem isBisimulation_iff {R : SetRel W W} {V : K → Set W} {B : SetRel W W} :
    R.IsBisimulation V B ↔
      ∀ w v : W, (w, v) ∈ B →
        (∀ k : K, w ∈ V k ↔ v ∈ V k) ∧
          (∀ w' : W, (w, w') ∈ R → ∃ v' : W, (v, v') ∈ R ∧ (w', v') ∈ B) ∧
          (∀ v' : W, (v, v') ∈ R → ∃ w' : W, (w, w') ∈ R ∧ (w', v') ∈ B) :=
  Iff.rfl

/-- Worlds related by a Kripke bisimulation agree on all atomic valuations. -/
lemma IsBisimulation.val_iff {R : SetRel W W} {V : K → Set W} {B : SetRel W W}
    (hB : R.IsBisimulation V B) {w v : W} (h : (w, v) ∈ B) (k : K) :
    w ∈ V k ↔ v ∈ V k := (hB w v h).1 k

/-- Forth (zig) condition for a Kripke bisimulation on $(W, R, V)$. -/
lemma IsBisimulation.zig {R : SetRel W W} {V : K → Set W} {B : SetRel W W}
    (hB : R.IsBisimulation V B) {w v w' : W} (h : (w, v) ∈ B) (hw : (w, w') ∈ R) :
    ∃ v' : W, (v, v') ∈ R ∧ (w', v') ∈ B := (hB w v h).2.1 w' hw

/-- Back (zag) condition for a Kripke bisimulation on $(W, R, V)$. -/
lemma IsBisimulation.zag {R : SetRel W W} {V : K → Set W} {B : SetRel W W}
    (hB : R.IsBisimulation V B) {w v v' : W} (h : (w, v) ∈ B) (hv : (v, v') ∈ R) :
    ∃ w' : W, (w, w') ∈ R ∧ (w', v') ∈ B := (hB w v h).2.2 v' hv

/-- The diagonal identity relation `SetRel.id` is a Kripke bisimulation on $(W, R, V)$. -/
theorem isBisimulation_id (R : SetRel W W) (V : K → Set W) :
    R.IsBisimulation V SetRel.id := by
  rintro w v (rfl : w = v)
  exact ⟨fun _ ↦ Iff.rfl, fun w' hw ↦ ⟨w', hw, rfl⟩, fun v' hv ↦ ⟨v', hv, rfl⟩⟩

/-- The relational inverse `B.inv` (`SetRel.inv`) of a Kripke bisimulation $B$ is a Kripke
bisimulation. -/
theorem IsBisimulation.inv {R : SetRel W W} {V : K → Set W} {B : SetRel W W}
    (hB : R.IsBisimulation V B) : R.IsBisimulation V B.inv := by
  intro w v hvw
  have hvw' : (v, w) ∈ B := hvw
  refine ⟨fun k ↦ (hB.val_iff hvw' k).symm, fun w' hw ↦ ?_, fun v' hv ↦ ?_⟩
  · obtain ⟨y', hy', hmem⟩ := hB.zag hvw' hw
    exact ⟨y', hy', hmem⟩
  · obtain ⟨x', hx', hmem⟩ := hB.zig hvw' hv
    exact ⟨x', hx', hmem⟩

/-- The coordinate-swap image `Prod.swap '' B` of a Kripke bisimulation $B$ is a Kripke
bisimulation. -/
theorem IsBisimulation.swap {R : SetRel W W} {V : K → Set W} {B : SetRel W W}
    (hB : R.IsBisimulation V B) : R.IsBisimulation V (Prod.swap '' B) := by
  have heq : Prod.swap '' B = B.inv := by
    ext ⟨w, v⟩
    simp [SetRel.mem_inv]
  exact heq ▸ hB.inv

/-- The binary union $B_1 \cup B_2$ of two Kripke bisimulations is a Kripke bisimulation. -/
theorem IsBisimulation.union {R : SetRel W W} {V : K → Set W} {B₁ B₂ : SetRel W W}
    (h₁ : R.IsBisimulation V B₁) (h₂ : R.IsBisimulation V B₂) :
    R.IsBisimulation V (B₁ ∪ B₂) := by
  rintro w v (h | h)
  · refine ⟨h₁.val_iff h, fun w' hw ↦ ?_, fun v' hv ↦ ?_⟩
    · obtain ⟨v', hv', hmem⟩ := h₁.zig h hw
      exact ⟨v', hv', Or.inl hmem⟩
    · obtain ⟨w', hw', hmem⟩ := h₁.zag h hv
      exact ⟨w', hw', Or.inl hmem⟩
  · refine ⟨h₂.val_iff h, fun w' hw ↦ ?_, fun v' hv ↦ ?_⟩
    · obtain ⟨v', hv', hmem⟩ := h₂.zig h hw
      exact ⟨v', hv', Or.inr hmem⟩
    · obtain ⟨w', hw', hmem⟩ := h₂.zag h hv
      exact ⟨w', hw', Or.inr hmem⟩

/-- Symmetrization $B \cup B^{-1}$ (`B ∪ B.inv`) of a Kripke bisimulation is a bisimulation. -/
theorem IsBisimulation.union_inv {R : SetRel W W} {V : K → Set W} {B : SetRel W W}
    (hB : R.IsBisimulation V B) : R.IsBisimulation V (B ∪ B.inv) :=
  hB.union hB.inv

/-- Symmetrization $B \cup \mathrm{swap}(B)$ of a Kripke bisimulation is a bisimulation. -/
theorem IsBisimulation.union_swap {R : SetRel W W} {V : K → Set W} {B : SetRel W W}
    (hB : R.IsBisimulation V B) : R.IsBisimulation V (B ∪ Prod.swap '' B) :=
  hB.union hB.swap

/-- Relational composition `SetRel.comp` ($B_1 \circ B_2$) of two Kripke bisimulations on
$(W, R, V)$ is a Kripke bisimulation on $(W, R, V)$. -/
theorem IsBisimulation.comp {R : SetRel W W} {V : K → Set W} {B₁ B₂ : SetRel W W}
    (h₁ : R.IsBisimulation V B₁) (h₂ : R.IsBisimulation V B₂) :
    R.IsBisimulation V (B₁.comp B₂) := by
  rintro w u ⟨v, hwv, hvu⟩
  refine ⟨fun k ↦ (h₁.val_iff hwv k).trans (h₂.val_iff hvu k), fun w' hw ↦ ?_, fun u' hu ↦ ?_⟩
  · obtain ⟨v', hv', hwv'⟩ := h₁.zig hwv hw
    obtain ⟨u', hu', hvu'⟩ := h₂.zig hvu hv'
    exact ⟨u', hu', ⟨v', hwv', hvu'⟩⟩
  · obtain ⟨v', hv', hvu'⟩ := h₂.zag hvu hu
    obtain ⟨w', hw', hwv'⟩ := h₁.zag hwv hv'
    exact ⟨w', hw', ⟨v', hwv', hvu'⟩⟩

/-- Set-theoretic union `⋃₀ ℬ` of any family of Kripke bisimulations on $(W, R, V)$ is a Kripke
bisimulation. -/
theorem isBisimulation_sUnion {R : SetRel W W} {V : K → Set W} {ℬ : Set (SetRel W W)}
    (hℬ : ∀ B ∈ ℬ, R.IsBisimulation V B) : R.IsBisimulation V (⋃₀ ℬ) := by
  rintro w v ⟨B, hBℬ, hwv⟩
  have hB := hℬ B hBℬ
  refine ⟨hB.val_iff hwv, fun w' hw ↦ ?_, fun v' hv ↦ ?_⟩
  · obtain ⟨v', hv', hmem⟩ := hB.zig hwv hw
    exact ⟨v', hv', ⟨B, hBℬ, hmem⟩⟩
  · obtain ⟨w', hw', hmem⟩ := hB.zag hwv hv
    exact ⟨w', hw', ⟨B, hBℬ, hmem⟩⟩

/-- Indexed union `⋃ i, B i` of any family of Kripke bisimulations on $(W, R, V)$ is a Kripke
bisimulation. -/
theorem isBisimulation_iUnion {ι : Sort ι} {R : SetRel W W} {V : K → Set W}
    {B : ι → SetRel W W} (hB : ∀ i, R.IsBisimulation V (B i)) :
    R.IsBisimulation V (⋃ i, B i) :=
  isBisimulation_sUnion (by rintro _ ⟨i, rfl⟩; exact hB i)

/-- Two worlds $w, v \in W$ are *bisimilar* (`SetRel.Bisimilar`) in $(W, R, V)$ if $(w, v) \in B$
for some Kripke bisimulation $B$ on $(W, R, V)$. -/
@[expose] def Bisimilar (R : SetRel W W) (V : K → Set W) (w v : W) : Prop :=
  ∃ B : SetRel W W, R.IsBisimulation V B ∧ (w, v) ∈ B

/-- Definitional expansion of `SetRel.Bisimilar`. -/
lemma bisimilar_def (R : SetRel W W) (V : K → Set W) (w v : W) :
    R.Bisimilar V w v = (∃ B : SetRel W W, R.IsBisimulation V B ∧ (w, v) ∈ B) :=
  rfl

/-- Unfolding characterization of `SetRel.Bisimilar`. -/
@[simp, grind =]
theorem bisimilar_iff {R : SetRel W W} {V : K → Set W} {w v : W} :
    R.Bisimilar V w v ↔ ∃ B : SetRel W W, R.IsBisimulation V B ∧ (w, v) ∈ B := Iff.rfl

/-- Symmetrized characterization of `SetRel.Bisimilar`: two worlds $w$ and $v$ are bisimilar in
$(W, R, V)$ if and only if they are related by a symmetric (`SetRel.IsSymm`) Kripke bisimulation. -/
theorem bisimilar_iff_exists_symm {R : SetRel W W} {V : K → Set W} {w v : W} :
    R.Bisimilar V w v ↔
      ∃ B : SetRel W W, R.IsBisimulation V B ∧ B.IsSymm ∧ (w, v) ∈ B := by
  refine ⟨fun ⟨B, hB, hwv⟩ ↦ ⟨B ∪ B.inv, hB.union_inv, ⟨?_⟩, Or.inl hwv⟩,
    fun ⟨B, hB, _, hwv⟩ ↦ ⟨B, hB, hwv⟩⟩
  rintro x y (h | h)
  · exact Or.inr h
  · exact Or.inl h

/-- Reflexivity of `SetRel.Bisimilar`. -/
@[refl]
theorem Bisimilar.refl (R : SetRel W W) (V : K → Set W) (w : W) : R.Bisimilar V w w :=
  ⟨SetRel.id, isBisimulation_id R V, rfl⟩

/-- Symmetry of `SetRel.Bisimilar`. -/
@[symm]
theorem Bisimilar.symm {R : SetRel W W} {V : K → Set W} {w v : W} (h : R.Bisimilar V w v) :
    R.Bisimilar V v w := by
  obtain ⟨B, hB, hsymm, hwv⟩ := bisimilar_iff_exists_symm.mp h
  exact ⟨B, hB, hsymm.symm w v hwv⟩

/-- Transitivity of `SetRel.Bisimilar`. -/
@[trans]
theorem Bisimilar.trans {R : SetRel W W} {V : K → Set W} {w v u : W}
    (hwv : R.Bisimilar V w v) (hvu : R.Bisimilar V v u) : R.Bisimilar V w u := by
  rcases hwv with ⟨B₁, h₁, hm₁⟩
  rcases hvu with ⟨B₂, h₂, hm₂⟩
  exact ⟨B₁.comp B₂, h₁.comp h₂, ⟨v, hm₁, hm₂⟩⟩

/-- Bisimilarity on any $(W, R, V)$ is an equivalence relation on $W$. -/
theorem equivalence_bisimilar (R : SetRel W W) (V : K → Set W) : Equivalence (R.Bisimilar V) :=
  ⟨Bisimilar.refl R V, Bisimilar.symm, Bisimilar.trans⟩

/-- Bisimilarity `{p : W × W | R.Bisimilar V p.1 p.2}` is itself a Kripke bisimulation on
$(W, R, V)$. -/
theorem isBisimulation_bisimilar (R : SetRel W W) (V : K → Set W) :
    R.IsBisimulation V {p : W × W | R.Bisimilar V p.1 p.2} := by
  rintro w v ⟨B, hB, hwv⟩
  refine ⟨hB.val_iff hwv, fun w' hw ↦ ?_, fun v' hv ↦ ?_⟩
  · obtain ⟨v', hv', hm⟩ := hB.zig hwv hw
    exact ⟨v', hv', ⟨B, hB, hm⟩⟩
  · obtain ⟨w', hw', hm⟩ := hB.zag hwv hv
    exact ⟨w', hw', ⟨B, hB, hm⟩⟩

/-- Every Kripke bisimulation $B$ on $(W, R, V)$ is contained in the bisimilarity relation. -/
theorem IsBisimulation.subset_bisimilar {R : SetRel W W} {V : K → Set W} {B : SetRel W W}
    (hB : R.IsBisimulation V B) : B ⊆ {p : W × W | R.Bisimilar V p.1 p.2} :=
  fun _ hp ↦ ⟨B, hB, hp⟩

/-- Bisimilarity `{p : W × W | R.Bisimilar V p.1 p.2}` is the greatest Kripke bisimulation on
$(W, R, V)$ under inclusion. -/
theorem isGreatest_isBisimulation_bisimilar (R : SetRel W W) (V : K → Set W) :
    IsGreatest {B : SetRel W W | R.IsBisimulation V B} {p : W × W | R.Bisimilar V p.1 p.2} :=
  ⟨isBisimulation_bisimilar R V, fun _ hB ↦ hB.subset_bisimilar⟩

/-- Cross-frame Kripke bisimulation `B : SetRel W₁ W₂` between $(W_1, R_1, V_1)$ and
$(W_2, R_2, V_2)$. -/
@[expose] def IsBisimulationBetween (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (R₂ : SetRel W₂ W₂)
    (V₂ : K → Set W₂) (B : SetRel W₁ W₂) : Prop :=
  ∀ (w₁ : W₁) (w₂ : W₂), (w₁, w₂) ∈ B →
    (∀ k : K, w₁ ∈ V₁ k ↔ w₂ ∈ V₂ k) ∧
      (∀ w₁' : W₁, (w₁, w₁') ∈ R₁ → ∃ w₂' : W₂, (w₂, w₂') ∈ R₂ ∧ (w₁', w₂') ∈ B) ∧
      (∀ w₂' : W₂, (w₂, w₂') ∈ R₂ → ∃ w₁' : W₁, (w₁, w₁') ∈ R₁ ∧ (w₁', w₂') ∈ B)

/-- Definitional expansion of `SetRel.IsBisimulationBetween`. -/
lemma isBisimulationBetween_def (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (R₂ : SetRel W₂ W₂)
    (V₂ : K → Set W₂) (B : SetRel W₁ W₂) :
    R₁.IsBisimulationBetween V₁ R₂ V₂ B =
      (∀ (w₁ : W₁) (w₂ : W₂), (w₁, w₂) ∈ B →
        (∀ k : K, w₁ ∈ V₁ k ↔ w₂ ∈ V₂ k) ∧
          (∀ w₁' : W₁, (w₁, w₁') ∈ R₁ → ∃ w₂' : W₂, (w₂, w₂') ∈ R₂ ∧ (w₁', w₂') ∈ B) ∧
          (∀ w₂' : W₂, (w₂, w₂') ∈ R₂ → ∃ w₁' : W₁, (w₁, w₁') ∈ R₁ ∧ (w₁', w₂') ∈ B)) :=
  rfl

/-- Unfolding characterization of `SetRel.IsBisimulationBetween`. -/
@[simp, grind =]
theorem isBisimulationBetween_iff {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {R₂ : SetRel W₂ W₂}
    {V₂ : K → Set W₂} {B : SetRel W₁ W₂} :
    R₁.IsBisimulationBetween V₁ R₂ V₂ B ↔
      ∀ (w₁ : W₁) (w₂ : W₂), (w₁, w₂) ∈ B →
        (∀ k : K, w₁ ∈ V₁ k ↔ w₂ ∈ V₂ k) ∧
          (∀ w₁' : W₁, (w₁, w₁') ∈ R₁ → ∃ w₂' : W₂, (w₂, w₂') ∈ R₂ ∧ (w₁', w₂') ∈ B) ∧
          (∀ w₂' : W₂, (w₂, w₂') ∈ R₂ → ∃ w₁' : W₁, (w₁, w₁') ∈ R₁ ∧ (w₁', w₂') ∈ B) :=
  Iff.rfl

/-- Worlds related by a cross-frame Kripke bisimulation agree on all atomic valuations. -/
lemma IsBisimulationBetween.val_iff {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {R₂ : SetRel W₂ W₂}
    {V₂ : K → Set W₂} {B : SetRel W₁ W₂} (hB : R₁.IsBisimulationBetween V₁ R₂ V₂ B)
    {w₁ : W₁} {w₂ : W₂} (h : (w₁, w₂) ∈ B) (k : K) :
    w₁ ∈ V₁ k ↔ w₂ ∈ V₂ k := (hB w₁ w₂ h).1 k

/-- Forth (zig) condition for a cross-frame Kripke bisimulation. -/
lemma IsBisimulationBetween.zig {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {R₂ : SetRel W₂ W₂}
    {V₂ : K → Set W₂} {B : SetRel W₁ W₂} (hB : R₁.IsBisimulationBetween V₁ R₂ V₂ B)
    {w₁ w₁' : W₁} {w₂ : W₂} (h : (w₁, w₂) ∈ B) (hw₁ : (w₁, w₁') ∈ R₁) :
    ∃ w₂' : W₂, (w₂, w₂') ∈ R₂ ∧ (w₁', w₂') ∈ B := (hB w₁ w₂ h).2.1 w₁' hw₁

/-- Back (zag) condition for a cross-frame Kripke bisimulation. -/
lemma IsBisimulationBetween.zag {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {R₂ : SetRel W₂ W₂}
    {V₂ : K → Set W₂} {B : SetRel W₁ W₂} (hB : R₁.IsBisimulationBetween V₁ R₂ V₂ B)
    {w₁ : W₁} {w₂ w₂' : W₂} (h : (w₁, w₂) ∈ B) (hw₂ : (w₂, w₂') ∈ R₂) :
    ∃ w₁' : W₁, (w₁, w₁') ∈ R₁ ∧ (w₁', w₂') ∈ B := (hB w₁ w₂ h).2.2 w₂' hw₂

/-- The relational inverse `B.inv` of a cross-frame bisimulation from $(W_1, R_1, V_1)$ to
$(W_2, R_2, V_2)$ is a cross-frame bisimulation from $(W_2, R_2, V_2)$ to $(W_1, R_1, V_1)$. -/
theorem IsBisimulationBetween.inv {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {R₂ : SetRel W₂ W₂}
    {V₂ : K → Set W₂} {B : SetRel W₁ W₂} (hB : R₁.IsBisimulationBetween V₁ R₂ V₂ B) :
    R₂.IsBisimulationBetween V₂ R₁ V₁ B.inv := by
  intro w₂ w₁ hw
  have hw' : (w₁, w₂) ∈ B := hw
  refine ⟨fun k ↦ (hB.val_iff hw' k).symm, fun w₂' hw₂ ↦ ?_, fun w₁' hw₁ ↦ ?_⟩
  · obtain ⟨w₁', hw₁', hmem⟩ := hB.zag hw' hw₂
    exact ⟨w₁', hw₁', hmem⟩
  · obtain ⟨w₂', hw₂', hmem⟩ := hB.zig hw' hw₁
    exact ⟨w₂', hw₂', hmem⟩

/-- Relational composition `B₁.comp B₂` of cross-frame bisimulations is a cross-frame
bisimulation. -/
theorem IsBisimulationBetween.comp {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {R₂ : SetRel W₂ W₂}
    {V₂ : K → Set W₂} {R₃ : SetRel W₃ W₃} {V₃ : K → Set W₃}
    {B₁ : SetRel W₁ W₂} {B₂ : SetRel W₂ W₃}
    (h₁ : R₁.IsBisimulationBetween V₁ R₂ V₂ B₁) (h₂ : R₂.IsBisimulationBetween V₂ R₃ V₃ B₂) :
    R₁.IsBisimulationBetween V₁ R₃ V₃ (B₁.comp B₂) := by
  rintro w₁ w₃ ⟨w₂, h₁₂, h₂₃⟩
  refine ⟨fun k ↦ (h₁.val_iff h₁₂ k).trans (h₂.val_iff h₂₃ k),
    fun w₁' hw₁ ↦ ?_, fun w₃' hw₃ ↦ ?_⟩
  · obtain ⟨w₂', hw₂', hm₁₂⟩ := h₁.zig h₁₂ hw₁
    obtain ⟨w₃', hw₃', hm₂₃⟩ := h₂.zig h₂₃ hw₂'
    exact ⟨w₃', hw₃', ⟨w₂', hm₁₂, hm₂₃⟩⟩
  · obtain ⟨w₂', hw₂', hm₂₃⟩ := h₂.zag h₂₃ hw₃
    obtain ⟨w₁', hw₁', hm₁₂⟩ := h₁.zag h₁₂ hw₂'
    exact ⟨w₁', hw₁', ⟨w₂', hm₁₂, hm₂₃⟩⟩

/-- Cross-frame bisimilarity between pointed relational Kripke structures $(W_1, R_1, V_1, w_1)$
and $(W_2, R_2, V_2, w_2)$. -/
@[expose] def BisimilarBetween (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (w₁ : W₁) (R₂ : SetRel W₂ W₂)
    (V₂ : K → Set W₂) (w₂ : W₂) : Prop :=
  ∃ B : SetRel W₁ W₂, R₁.IsBisimulationBetween V₁ R₂ V₂ B ∧ (w₁, w₂) ∈ B

/-- Definitional expansion of `SetRel.BisimilarBetween`. -/
lemma bisimilarBetween_def (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (w₁ : W₁) (R₂ : SetRel W₂ W₂)
    (V₂ : K → Set W₂) (w₂ : W₂) :
    R₁.BisimilarBetween V₁ w₁ R₂ V₂ w₂ =
      (∃ B : SetRel W₁ W₂, R₁.IsBisimulationBetween V₁ R₂ V₂ B ∧ (w₁, w₂) ∈ B) :=
  rfl

/-- Unfolding characterization of `SetRel.BisimilarBetween`. -/
@[simp, grind =]
theorem bisimilarBetween_iff {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {w₁ : W₁} {R₂ : SetRel W₂ W₂}
    {V₂ : K → Set W₂} {w₂ : W₂} :
    R₁.BisimilarBetween V₁ w₁ R₂ V₂ w₂ ↔
      ∃ B : SetRel W₁ W₂, R₁.IsBisimulationBetween V₁ R₂ V₂ B ∧ (w₁, w₂) ∈ B := Iff.rfl

/-- Reflexivity of `SetRel.BisimilarBetween`. -/
theorem BisimilarBetween.refl (R : SetRel W W) (V : K → Set W) (w : W) :
    R.BisimilarBetween V w R V w :=
  ⟨SetRel.id, isBisimulation_id R V, rfl⟩

/-- Symmetry of `SetRel.BisimilarBetween`. -/
theorem BisimilarBetween.symm {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {w₁ : W₁} {R₂ : SetRel W₂ W₂}
    {V₂ : K → Set W₂} {w₂ : W₂} (h : R₁.BisimilarBetween V₁ w₁ R₂ V₂ w₂) :
    R₂.BisimilarBetween V₂ w₂ R₁ V₁ w₁ := by
  obtain ⟨B, hB, hw⟩ := h
  exact ⟨B.inv, hB.inv, hw⟩

/-- Transitivity of `SetRel.BisimilarBetween`. -/
theorem BisimilarBetween.trans {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {w₁ : W₁}
    {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂} {w₂ : W₂}
    {R₃ : SetRel W₃ W₃} {V₃ : K → Set W₃} {w₃ : W₃}
    (h₁₂ : R₁.BisimilarBetween V₁ w₁ R₂ V₂ w₂) (h₂₃ : R₂.BisimilarBetween V₂ w₂ R₃ V₃ w₃) :
    R₁.BisimilarBetween V₁ w₁ R₃ V₃ w₃ := by
  rcases h₁₂ with ⟨B₁, h₁, hm₁⟩
  rcases h₂₃ with ⟨B₂, h₂, hm₂⟩
  exact ⟨B₁.comp B₂, h₁.comp h₂, ⟨w₂, hm₁, hm₂⟩⟩

/-- The graph `Function.graph f` of any bounded morphism $f : W_1 \to W_2$ is a cross-frame
bisimulation between $(W_1, R_1, V_1)$ and $(W_2, R_2, V_2)$. -/
theorem IsBoundedMorphism.isBisimulationBetween_graph {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁}
    {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂} {f : W₁ → W₂}
    (hf : R₁.IsBoundedMorphism V₁ R₂ V₂ f) :
    R₁.IsBisimulationBetween V₁ R₂ V₂ (Function.graph f) := by
  rintro w₁ w₂ (rfl : f w₁ = w₂)
  exact ⟨fun k ↦ hf.val_iff k w₁, fun w₁' hw₁ ↦ ⟨f w₁', hf.forth hw₁, rfl⟩,
    fun _ hw₂ ↦ hf.back hw₂⟩

/-- Every bounded morphism $f : W_1 \to W_2$ makes $(W_1, R_1, V_1, w)$ bisimilar to
$(W_2, R_2, V_2, f(w))$. -/
theorem IsBoundedMorphism.bisimilarBetween {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁}
    {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂} {f : W₁ → W₂}
    (hf : R₁.IsBoundedMorphism V₁ R₂ V₂ f) (w : W₁) :
    R₁.BisimilarBetween V₁ w R₂ V₂ (f w) :=
  ⟨Function.graph f, hf.isBisimulationBetween_graph, rfl⟩

/-- Pointed relational Kripke structures $(R_1, V_1, w_1)$ and $(R_2, V_2, w_2)$ are cross-frame
bisimilar if and only if $\mathrm{inl}(w_1)$ and $\mathrm{inr}(w_2)$ are bisimilar in
$(R_1 \sqcup R_2, V_1 \sqcup V_2)$. -/
theorem bisimilarBetween_iff_disjUnion_bisimilar {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {w₁ : W₁}
    {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂} {w₂ : W₂} :
    R₁.BisimilarBetween V₁ w₁ R₂ V₂ w₂ ↔
      (R₁.disjUnion R₂).Bisimilar (disjUnionVal V₁ V₂) (Sum.inl w₁) (Sum.inr w₂) := by
  constructor
  · rintro ⟨B, hB, hw⟩
    refine ⟨{q | ∃ (x : W₁) (y : W₂), (x, y) ∈ B ∧ q.1 = Sum.inl x ∧ q.2 = Sum.inr y}, ?_,
      ⟨w₁, w₂, hw, rfl, rfl⟩⟩
    rintro w v ⟨x, y, hxy, rfl, rfl⟩
    refine ⟨fun k ↦ (inl_mem_disjUnionVal.trans (hB.val_iff hxy k)).trans inr_mem_disjUnionVal.symm,
      fun w' hw' ↦ ?_, fun v' hv' ↦ ?_⟩
    · cases w' with
      | inl x' =>
        obtain ⟨y', hy', hmem⟩ := hB.zig hxy (inl_inl_mem_disjUnion.mp hw')
        exact ⟨Sum.inr y', inr_inr_mem_disjUnion.mpr hy', ⟨x', y', hmem, rfl, rfl⟩⟩
      | inr y' => exact False.elim (not_inl_inr_mem_disjUnion hw')
    · cases v' with
      | inl x' => exact False.elim (not_inr_inl_mem_disjUnion hv')
      | inr y' =>
        obtain ⟨x', hx', hmem⟩ := hB.zag hxy (inr_inr_mem_disjUnion.mp hv')
        exact ⟨Sum.inl x', inl_inl_mem_disjUnion.mpr hx', ⟨x', y', hmem, rfl, rfl⟩⟩
  · rintro ⟨B', hB', hw⟩
    refine ⟨{p : W₁ × W₂ | (Sum.inl p.1, Sum.inr p.2) ∈ B'}, ?_, hw⟩
    intro x y hxy
    have hxy' : (Sum.inl x, Sum.inr y) ∈ B' := hxy
    refine ⟨fun k ↦ (inl_mem_disjUnionVal.symm.trans (hB'.val_iff hxy' k)).trans
      inr_mem_disjUnionVal, fun x' hx' ↦ ?_, fun y' hy' ↦ ?_⟩
    · obtain ⟨u, hu, hmem⟩ := hB'.zig hxy' (inl_inl_mem_disjUnion.mpr hx')
      cases u with
      | inl x'' => exact False.elim (not_inr_inl_mem_disjUnion hu)
      | inr y' => exact ⟨y', inr_inr_mem_disjUnion.mp hu, hmem⟩
    · obtain ⟨u, hu, hmem⟩ := hB'.zag hxy' (inr_inr_mem_disjUnion.mpr hy')
      cases u with
      | inl x' => exact ⟨x', inl_inl_mem_disjUnion.mp hu, hmem⟩
      | inr y'' => exact False.elim (not_inl_inr_mem_disjUnion hu)

/-- Bisimulation invariance of modal satisfaction across frames: $(w_1, w_2) \in B$ implies
$(R_1, V_1), w_1 \models \varphi \iff (R_2, V_2), w_2 \models \varphi$ for every modal formula
$\varphi$. -/
theorem IsBisimulationBetween.satisfies_iff {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁}
    {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂} {B : SetRel W₁ W₂}
    (hB : R₁.IsBisimulationBetween V₁ R₂ V₂ B) {w₁ : W₁} {w₂ : W₂} (hw : (w₁, w₂) ∈ B)
    (φ : ModalFormula K) :
    φ.Satisfies R₁ V₁ w₁ ↔ φ.Satisfies R₂ V₂ w₂ := by
  induction φ generalizing w₁ w₂ with
  | var k => simp only [ModalFormula.satisfies_var, hB.val_iff hw k]
  | top => simp
  | bot => simp
  | and φ ψ ihφ ihψ => simp [ihφ hw, ihψ hw]
  | or φ ψ ihφ ihψ => simp [ihφ hw, ihψ hw]
  | neg φ ih => simp [ih hw]
  | box φ ih =>
    simp only [ModalFormula.satisfies_box]
    refine ⟨fun h w₂' hw₂' ↦ ?_, fun h w₁' hw₁' ↦ ?_⟩
    · obtain ⟨w₁', hw₁', hmem⟩ := hB.zag hw hw₂'
      exact (ih hmem).mp (h w₁' hw₁')
    · obtain ⟨w₂', hw₂', hmem⟩ := hB.zig hw hw₁'
      exact (ih hmem).mpr (h w₂' hw₂')
  | dia φ ih =>
    simp only [ModalFormula.satisfies_dia]
    refine ⟨fun ⟨w₁', hw₁', hφ⟩ ↦ ?_, fun ⟨w₂', hw₂', hφ⟩ ↦ ?_⟩
    · obtain ⟨w₂', hw₂', hmem⟩ := hB.zig hw hw₁'
      exact ⟨w₂', hw₂', (ih hmem).mp hφ⟩
    · obtain ⟨w₁', hw₁', hmem⟩ := hB.zag hw hw₂'
      exact ⟨w₁', hw₁', (ih hmem).mpr hφ⟩

/-- Bisimulation invariance of modal satisfaction within a single relational Kripke structure
$(W, R, V)$. -/
theorem IsBisimulation.satisfies_iff {R : SetRel W W} {V : K → Set W} {B : SetRel W W}
    (hB : R.IsBisimulation V B) {w v : W} (hw : (w, v) ∈ B) (φ : ModalFormula K) :
    φ.Satisfies R V w ↔ φ.Satisfies R V v :=
  IsBisimulationBetween.satisfies_iff hB hw φ

/-- Cross-frame bisimilarity implies modal equivalence. -/
theorem BisimilarBetween.modalEquiv {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {w₁ : W₁}
    {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂} {w₂ : W₂}
    (h : R₁.BisimilarBetween V₁ w₁ R₂ V₂ w₂) :
    ModalFormula.ModalEquiv R₁ V₁ w₁ R₂ V₂ w₂ := by
  obtain ⟨B, hB, hw⟩ := h
  exact ModalFormula.modalEquiv_iff.mpr (hB.satisfies_iff hw)

/-- Single-frame bisimilarity implies modal equivalence. -/
theorem Bisimilar.modalEquiv {R : SetRel W W} {V : K → Set W} {w v : W}
    (h : R.Bisimilar V w v) :
    ModalFormula.ModalEquiv R V w R V v :=
  BisimilarBetween.modalEquiv h

/-- Non-vacuity witness: an infinite nontrivial world carrier $\mathbb{Z}$, a nonempty accessibility
relation, and distinct bisimilar worlds $w \ne v$. -/
theorem exists_nontrivial_bisimilar :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : ℕ → Set W) (w v : W) (_ : w ≠ v),
      R.Bisimilar V w v := by
  obtain ⟨W, hnt, R, V, _, f, hne, hf⟩ := exists_nontrivial_isBoundedMorphism
  have hex : ∃ w : W, w ≠ f w := by
    by_contra h
    push Not at h
    exact hne (funext fun w ↦ (h w).symm)
  obtain ⟨w, hw⟩ := hex
  exact ⟨W, hnt, R, V, w, f w, hw, hf.bisimilarBetween w⟩

/-- Non-vacuity witness for `SetRel.IsBisimulation` relating distinct worlds on an infinite
nontrivial carrier. -/
theorem exists_nontrivial_isBisimulation :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : ℕ → Set W) (B : SetRel W W)
      (w v : W) (_ : w ≠ v) (_ : (w, v) ∈ B), R.IsBisimulation V B := by
  obtain ⟨W, hnt, R, V, w, v, hne, B, hB, hwv⟩ := exists_nontrivial_bisimilar
  exact ⟨W, hnt, R, V, B, w, v, hne, hwv, hB⟩

/-- Non-tautology witness: an infinite nontrivial world carrier $\mathbb{Z}$ and non-bisimilar
worlds. -/
theorem exists_nontrivial_not_bisimilar :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : ℕ → Set W) (w v : W),
      ¬ R.Bisimilar V w v := by
  let V : ℕ → Set ℤ := fun _ ↦ {z : ℤ | 0 < z}
  refine ⟨ℤ, ⟨⟨0, 1, Int.zero_ne_one⟩⟩, ∅, V, 0, 1, fun ⟨B, hB, hmem⟩ ↦ ?_⟩
  have hval := (hB.val_iff hmem 0).mpr (show (0 : ℤ) < 1 by omega)
  simp only [V, Set.mem_ofPred_eq] at hval
  omega

/-- Non-tautology witness for `SetRel.IsBisimulation` on an infinite nontrivial carrier. -/
theorem exists_nontrivial_not_isBisimulation :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : ℕ → Set W) (B : SetRel W W),
      ¬ R.IsBisimulation V B := by
  obtain ⟨W, hnt, R, V, w, v, hnot⟩ := exists_nontrivial_not_bisimilar
  exact ⟨W, hnt, R, V, {(w, v)}, fun hB ↦ hnot ⟨{(w, v)}, hB, Set.mem_singleton _⟩⟩

/-- Non-vacuity witness for `SetRel.IsBisimulationBetween` between distinct nontrivial carriers
$\mathbb{Z}$ and `Bool` with a nonempty bisimulation relation. -/
theorem exists_nontrivial_isBisimulationBetween :
    ∃ (W₁ W₂ : Type) (_ : Nontrivial W₁) (_ : Nontrivial W₂) (R₁ : SetRel W₁ W₁)
      (V₁ : ℕ → Set W₁) (R₂ : SetRel W₂ W₂) (V₂ : ℕ → Set W₂) (B : SetRel W₁ W₂)
      (_ : B.Nonempty), R₁.IsBisimulationBetween V₁ R₂ V₂ B := by
  let R₁ : SetRel ℤ ℤ := {p : ℤ × ℤ | p.2 = p.1 + 1}
  let V₁ : ℕ → Set ℤ := fun _ ↦ {z : ℤ | z % 2 = 0}
  let R₂ : SetRel Bool Bool := {p : Bool × Bool | p.2 = !p.1}
  let V₂ : ℕ → Set Bool := fun _ ↦ {true}
  let f : ℤ → Bool := fun z ↦ decide (z % 2 = 0)
  have hf : R₁.IsBoundedMorphism V₁ R₂ V₂ f := by
    refine ⟨fun _ z ↦ ?_, fun w v h ↦ ?_, fun w u h ↦ ⟨w + 1, rfl, ?_⟩⟩
    · simp only [V₁, V₂, f, Set.mem_ofPred_eq, Set.mem_singleton_iff, decide_eq_true_eq]
    · simp only [R₁, R₂, f, Set.mem_ofPred_eq] at h ⊢
      rcases Int.emod_two_eq_zero_or_one w with hw | hw <;> simp [h, hw] <;> omega
    · simp only [R₂, f, Set.mem_ofPred_eq] at h ⊢
      rcases Int.emod_two_eq_zero_or_one w with hw | hw <;> simp [h, hw] <;> omega
  exact ⟨ℤ, Bool, inferInstance, inferInstance, R₁, V₁, R₂, V₂, Function.graph f,
    ⟨(0, true), rfl⟩, hf.isBisimulationBetween_graph⟩

/-- Non-tautology witness for `SetRel.IsBisimulationBetween` on distinct nontrivial carriers
$\mathbb{Z}$ and `Bool`. -/
theorem exists_nontrivial_not_isBisimulationBetween :
    ∃ (W₁ W₂ : Type) (_ : Nontrivial W₁) (_ : Nontrivial W₂) (R₁ : SetRel W₁ W₁)
      (V₁ : ℕ → Set W₁) (R₂ : SetRel W₂ W₂) (V₂ : ℕ → Set W₂) (B : SetRel W₁ W₂),
      ¬ R₁.IsBisimulationBetween V₁ R₂ V₂ B := by
  let V₁ : ℕ → Set ℤ := fun _ ↦ {z : ℤ | 0 < z}
  let V₂ : ℕ → Set Bool := fun _ ↦ {true}
  refine ⟨ℤ, Bool, inferInstance, inferInstance, ∅, V₁, ∅, V₂, {(0, true)}, fun hB ↦ ?_⟩
  have hval := (hB.val_iff (Set.mem_singleton (0, true)) 0).mpr rfl
  simp only [V₁, Set.mem_ofPred_eq] at hval
  omega

/-- Non-vacuity witness for `SetRel.BisimilarBetween` between distinct nontrivial carriers
$\mathbb{Z}$ and `Bool`. -/
theorem exists_nontrivial_bisimilarBetween :
    ∃ (W₁ W₂ : Type) (_ : Nontrivial W₁) (_ : Nontrivial W₂) (R₁ : SetRel W₁ W₁)
      (V₁ : ℕ → Set W₁) (w₁ : W₁) (R₂ : SetRel W₂ W₂) (V₂ : ℕ → Set W₂) (w₂ : W₂),
      R₁.BisimilarBetween V₁ w₁ R₂ V₂ w₂ := by
  obtain ⟨W₁, W₂, h₁, h₂, R₁, V₁, R₂, V₂, B, ⟨⟨w₁, w₂⟩, hw⟩, hB⟩ :=
    exists_nontrivial_isBisimulationBetween
  exact ⟨W₁, W₂, h₁, h₂, R₁, V₁, w₁, R₂, V₂, w₂, ⟨B, hB, hw⟩⟩

/-- Non-tautology witness for `SetRel.BisimilarBetween` on distinct nontrivial carriers
$\mathbb{Z}$ and `Bool`. -/
theorem exists_nontrivial_not_bisimilarBetween :
    ∃ (W₁ W₂ : Type) (_ : Nontrivial W₁) (_ : Nontrivial W₂) (R₁ : SetRel W₁ W₁)
      (V₁ : ℕ → Set W₁) (w₁ : W₁) (R₂ : SetRel W₂ W₂) (V₂ : ℕ → Set W₂) (w₂ : W₂),
      ¬ R₁.BisimilarBetween V₁ w₁ R₂ V₂ w₂ := by
  let V₁ : ℕ → Set ℤ := fun _ ↦ {z : ℤ | 0 < z}
  let V₂ : ℕ → Set Bool := fun _ ↦ {true}
  refine ⟨ℤ, Bool, inferInstance, inferInstance, ∅, V₁, 0, ∅, V₂, true, fun ⟨B, hB, hmem⟩ ↦ ?_⟩
  have hval := (hB.val_iff hmem 0).mpr rfl
  simp only [V₁, Set.mem_ofPred_eq] at hval
  omega

end SetRel

namespace Digraph

variable {K : Type u} {W : Type w}

/-- Kripke bisimulation `B : SetRel W W` on a directed graph `G : Digraph W` with atomic valuation
`V : K → Set W`. -/
@[expose] def IsBisimulation (G : Digraph W) (V : K → Set W) (B : SetRel W W) : Prop :=
  G.toSetRel.IsBisimulation V B

/-- Definitional expansion of `Digraph.IsBisimulation` in terms of `SetRel.IsBisimulation`. -/
lemma isBisimulation_def (G : Digraph W) (V : K → Set W) (B : SetRel W W) :
    G.IsBisimulation V B = G.toSetRel.IsBisimulation V B :=
  rfl

/-- Explicit characterization of `Digraph.IsBisimulation` in terms of `Digraph.Adj`. -/
@[simp, grind =]
theorem isBisimulation_iff {G : Digraph W} {V : K → Set W} {B : SetRel W W} :
    G.IsBisimulation V B ↔
      ∀ w v : W, (w, v) ∈ B →
        (∀ k : K, w ∈ V k ↔ v ∈ V k) ∧
          (∀ w' : W, G.Adj w w' → ∃ v' : W, G.Adj v v' ∧ (w', v') ∈ B) ∧
          (∀ v' : W, G.Adj v v' → ∃ w' : W, G.Adj w w' ∧ (w', v') ∈ B) := by
  simp only [isBisimulation_def, SetRel.isBisimulation_iff, mem_toSetRel_iff]

/-- Bisimilarity between worlds of a directed graph `G : Digraph W` with atomic valuation
`V : K → Set W`. -/
@[expose] def Bisimilar (G : Digraph W) (V : K → Set W) (w v : W) : Prop :=
  G.toSetRel.Bisimilar V w v

/-- Definitional expansion of `Digraph.Bisimilar` in terms of `SetRel.Bisimilar`. -/
lemma bisimilar_def (G : Digraph W) (V : K → Set W) (w v : W) :
    G.Bisimilar V w v = G.toSetRel.Bisimilar V w v :=
  rfl

/-- Explicit characterization of `Digraph.Bisimilar` in terms of `Digraph.IsBisimulation`. -/
@[simp, grind =]
theorem bisimilar_iff {G : Digraph W} {V : K → Set W} {w v : W} :
    G.Bisimilar V w v ↔ ∃ B : SetRel W W, G.IsBisimulation V B ∧ (w, v) ∈ B := by
  simp only [bisimilar_def, SetRel.bisimilar_iff, isBisimulation_def]

/-- Bisimilarity on any directed graph `G : Digraph W` is an equivalence relation on $W$. -/
theorem equivalence_bisimilar (G : Digraph W) (V : K → Set W) : Equivalence (G.Bisimilar V) :=
  SetRel.equivalence_bisimilar G.toSetRel V

/-- Bisimulation invariance of modal satisfaction on a directed graph `G : Digraph W`. -/
theorem IsBisimulation.satisfies_iff {G : Digraph W} {V : K → Set W} {B : SetRel W W}
    (hB : G.IsBisimulation V B) {w v : W} (hw : (w, v) ∈ B) (φ : ModalFormula K) :
    G.Satisfies V w φ ↔ G.Satisfies V v φ := by
  simp only [Digraph.satisfies_iff]
  exact SetRel.IsBisimulation.satisfies_iff hB hw φ

/-- Bisimilarity on a directed graph `G : Digraph W` implies modal equivalence. -/
theorem Bisimilar.modalEquiv {G : Digraph W} {V : K → Set W} {w v : W}
    (h : G.Bisimilar V w v) :
    ModalFormula.ModalEquiv G.toSetRel V w G.toSetRel V v :=
  SetRel.Bisimilar.modalEquiv h

/-- Non-vacuity witness for `Digraph.Bisimilar` relating distinct vertices on an infinite
nontrivial carrier. -/
theorem exists_nontrivial_bisimilar :
    ∃ (W : Type) (_ : Nontrivial W) (G : Digraph W) (V : ℕ → Set W) (w v : W) (_ : w ≠ v),
      G.Bisimilar V w v := by
  obtain ⟨W, hnt, R, V, w, v, hne, hb⟩ := SetRel.exists_nontrivial_bisimilar
  exact ⟨W, hnt, ofSetRel R, V, w, v, hne, by rwa [bisimilar_def, toSetRel_ofSetRel]⟩

/-- Non-vacuity witness for `Digraph.IsBisimulation` relating distinct vertices on an infinite
nontrivial carrier. -/
theorem exists_nontrivial_isBisimulation :
    ∃ (W : Type) (_ : Nontrivial W) (G : Digraph W) (V : ℕ → Set W) (B : SetRel W W)
      (w v : W) (_ : w ≠ v) (_ : (w, v) ∈ B), G.IsBisimulation V B := by
  obtain ⟨W, hnt, R, V, B, w, v, hne, hwv, hB⟩ := SetRel.exists_nontrivial_isBisimulation
  exact ⟨W, hnt, ofSetRel R, V, B, w, v, hne, hwv,
    by rwa [isBisimulation_def, toSetRel_ofSetRel]⟩

/-- Non-tautology witness for `Digraph.Bisimilar` on an infinite nontrivial carrier. -/
theorem exists_nontrivial_not_bisimilar :
    ∃ (W : Type) (_ : Nontrivial W) (G : Digraph W) (V : ℕ → Set W) (w v : W),
      ¬ G.Bisimilar V w v := by
  obtain ⟨W, hnt, R, V, w, v, hnot⟩ := SetRel.exists_nontrivial_not_bisimilar
  exact ⟨W, hnt, ofSetRel R, V, w, v, by rwa [bisimilar_def, toSetRel_ofSetRel]⟩

/-- Non-tautology witness for `Digraph.IsBisimulation` on an infinite nontrivial carrier. -/
theorem exists_nontrivial_not_isBisimulation :
    ∃ (W : Type) (_ : Nontrivial W) (G : Digraph W) (V : ℕ → Set W) (B : SetRel W W),
      ¬ G.IsBisimulation V B := by
  obtain ⟨W, hnt, R, V, B, hnot⟩ := SetRel.exists_nontrivial_not_isBisimulation
  exact ⟨W, hnt, ofSetRel R, V, B, by rwa [isBisimulation_def, toSetRel_ofSetRel]⟩

end Digraph

end Bisimulations

namespace MultiModal

section MultimodalBisimulation

variable {I : Type u} {P : Type v} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂} {W₃ : Type w₃}

/-- A binary relation `B : SetRel W₁ W₂` is a *multimodal Kripke bisimulation* between
$(W_1, R_1, V_1)$ and $(W_2, R_2, V_2)$ if every pair $(w_1, w_2) \in B$ satisfies atomic
valuation agreement and the forth (zig) and back (zag) conditions for every modality $i \in I$. -/
@[expose] def IsBisimulationBetween (R₁ : I → SetRel W₁ W₁) (V₁ : P → Set W₁)
    (R₂ : I → SetRel W₂ W₂) (V₂ : P → Set W₂) (B : SetRel W₁ W₂) : Prop :=
  ∀ (w₁ : W₁) (w₂ : W₂), (w₁, w₂) ∈ B →
    (∀ p : P, w₁ ∈ V₁ p ↔ w₂ ∈ V₂ p) ∧
      (∀ (i : I) (w₁' : W₁), (w₁, w₁') ∈ R₁ i →
        ∃ w₂' : W₂, (w₂, w₂') ∈ R₂ i ∧ (w₁', w₂') ∈ B) ∧
      (∀ (i : I) (w₂' : W₂), (w₂, w₂') ∈ R₂ i →
        ∃ w₁' : W₁, (w₁, w₁') ∈ R₁ i ∧ (w₁', w₂') ∈ B)

/-- Definitional expansion of `MultiModal.IsBisimulationBetween`. -/
lemma isBisimulationBetween_def (R₁ : I → SetRel W₁ W₁) (V₁ : P → Set W₁)
    (R₂ : I → SetRel W₂ W₂) (V₂ : P → Set W₂) (B : SetRel W₁ W₂) :
    IsBisimulationBetween R₁ V₁ R₂ V₂ B =
      (∀ (w₁ : W₁) (w₂ : W₂), (w₁, w₂) ∈ B →
        (∀ p : P, w₁ ∈ V₁ p ↔ w₂ ∈ V₂ p) ∧
          (∀ (i : I) (w₁' : W₁), (w₁, w₁') ∈ R₁ i →
            ∃ w₂' : W₂, (w₂, w₂') ∈ R₂ i ∧ (w₁', w₂') ∈ B) ∧
          (∀ (i : I) (w₂' : W₂), (w₂, w₂') ∈ R₂ i →
            ∃ w₁' : W₁, (w₁, w₁') ∈ R₁ i ∧ (w₁', w₂') ∈ B)) :=
  rfl

/-- Unfolding characterization of `MultiModal.IsBisimulationBetween`. -/
@[simp, grind =]
theorem isBisimulationBetween_iff {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {B : SetRel W₁ W₂} :
    IsBisimulationBetween R₁ V₁ R₂ V₂ B ↔
      ∀ (w₁ : W₁) (w₂ : W₂), (w₁, w₂) ∈ B →
        (∀ p : P, w₁ ∈ V₁ p ↔ w₂ ∈ V₂ p) ∧
          (∀ (i : I) (w₁' : W₁), (w₁, w₁') ∈ R₁ i →
            ∃ w₂' : W₂, (w₂, w₂') ∈ R₂ i ∧ (w₁', w₂') ∈ B) ∧
          (∀ (i : I) (w₂' : W₂), (w₂, w₂') ∈ R₂ i →
            ∃ w₁' : W₁, (w₁, w₁') ∈ R₁ i ∧ (w₁', w₂') ∈ B) :=
  Iff.rfl

/-- Worlds related by a multimodal bisimulation agree on all atomic propositions. -/
lemma IsBisimulationBetween.val_iff {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {B : SetRel W₁ W₂}
    (hB : IsBisimulationBetween R₁ V₁ R₂ V₂ B) {w₁ : W₁} {w₂ : W₂} (h : (w₁, w₂) ∈ B)
    (p : P) : w₁ ∈ V₁ p ↔ w₂ ∈ V₂ p :=
  (hB w₁ w₂ h).1 p

/-- Forth (zig) condition for a multimodal bisimulation. -/
lemma IsBisimulationBetween.zig {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {B : SetRel W₁ W₂}
    (hB : IsBisimulationBetween R₁ V₁ R₂ V₂ B) {w₁ w₁' : W₁} {w₂ : W₂}
    (h : (w₁, w₂) ∈ B) (i : I) (hw₁ : (w₁, w₁') ∈ R₁ i) :
    ∃ w₂' : W₂, (w₂, w₂') ∈ R₂ i ∧ (w₁', w₂') ∈ B :=
  (hB w₁ w₂ h).2.1 i w₁' hw₁

/-- Back (zag) condition for a multimodal bisimulation. -/
lemma IsBisimulationBetween.zag {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {B : SetRel W₁ W₂}
    (hB : IsBisimulationBetween R₁ V₁ R₂ V₂ B) {w₁ : W₁} {w₂ w₂' : W₂}
    (h : (w₁, w₂) ∈ B) (i : I) (hw₂ : (w₂, w₂') ∈ R₂ i) :
    ∃ w₁' : W₁, (w₁, w₁') ∈ R₁ i ∧ (w₁', w₂') ∈ B :=
  (hB w₁ w₂ h).2.2 i w₂' hw₂

/-- The diagonal relation `SetRel.id` is a multimodal bisimulation on any $(W, R, V)$. -/
theorem isBisimulationBetween_id (R : I → SetRel W W) (V : P → Set W) :
    IsBisimulationBetween R V R V SetRel.id := by
  rintro w v (rfl : w = v)
  exact ⟨fun _ ↦ Iff.rfl, fun i w' hw ↦ ⟨w', hw, rfl⟩, fun i v' hv ↦ ⟨v', hv, rfl⟩⟩

/-- The relational inverse `B.inv` of a multimodal bisimulation is a multimodal bisimulation. -/
theorem IsBisimulationBetween.inv {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {B : SetRel W₁ W₂}
    (hB : IsBisimulationBetween R₁ V₁ R₂ V₂ B) :
    IsBisimulationBetween R₂ V₂ R₁ V₁ B.inv := by
  intro w₂ w₁ hw
  have hw' : (w₁, w₂) ∈ B := hw
  refine ⟨fun p ↦ (hB.val_iff hw' p).symm, fun i w₂' hw₂ ↦ ?_, fun i w₁' hw₁ ↦ ?_⟩
  · obtain ⟨w₁', hw₁', hmem⟩ := hB.zag hw' i hw₂
    exact ⟨w₁', hw₁', hmem⟩
  · obtain ⟨w₂', hw₂', hmem⟩ := hB.zig hw' i hw₁
    exact ⟨w₂', hw₂', hmem⟩

/-- Relational composition `B₁.comp B₂` of multimodal bisimulations is a multimodal
bisimulation. -/
theorem IsBisimulationBetween.comp {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {R₃ : I → SetRel W₃ W₃} {V₃ : P → Set W₃}
    {B₁ : SetRel W₁ W₂} {B₂ : SetRel W₂ W₃}
    (h₁ : IsBisimulationBetween R₁ V₁ R₂ V₂ B₁)
    (h₂ : IsBisimulationBetween R₂ V₂ R₃ V₃ B₂) :
    IsBisimulationBetween R₁ V₁ R₃ V₃ (B₁.comp B₂) := by
  rintro w₁ w₃ ⟨w₂, h₁₂, h₂₃⟩
  refine ⟨fun p ↦ (h₁.val_iff h₁₂ p).trans (h₂.val_iff h₂₃ p),
    fun i w₁' hw₁ ↦ ?_, fun i w₃' hw₃ ↦ ?_⟩
  · obtain ⟨w₂', hw₂', hm₁₂⟩ := h₁.zig h₁₂ i hw₁
    obtain ⟨w₃', hw₃', hm₂₃⟩ := h₂.zig h₂₃ i hw₂'
    exact ⟨w₃', hw₃', ⟨w₂', hm₁₂, hm₂₃⟩⟩
  · obtain ⟨w₂', hw₂', hm₂₃⟩ := h₂.zag h₂₃ i hw₃
    obtain ⟨w₁', hw₁', hm₁₂⟩ := h₁.zag h₁₂ i hw₂'
    exact ⟨w₁', hw₁', ⟨w₂', hm₁₂, hm₂₃⟩⟩

/-- Pointed relational Kripke structures $(W_1, R_1, V_1, w_1)$ and $(W_2, R_2, V_2, w_2)$ are
*bisimilar* (`MultiModal.BisimilarBetween`) if $(w_1, w_2) \in B$ for some multimodal
bisimulation $B$. -/
@[expose] def BisimilarBetween (R₁ : I → SetRel W₁ W₁) (V₁ : P → Set W₁) (w₁ : W₁)
    (R₂ : I → SetRel W₂ W₂) (V₂ : P → Set W₂) (w₂ : W₂) : Prop :=
  ∃ B : SetRel W₁ W₂, IsBisimulationBetween R₁ V₁ R₂ V₂ B ∧ (w₁, w₂) ∈ B

/-- Definitional expansion of `MultiModal.BisimilarBetween`. -/
lemma bisimilarBetween_def (R₁ : I → SetRel W₁ W₁) (V₁ : P → Set W₁) (w₁ : W₁)
    (R₂ : I → SetRel W₂ W₂) (V₂ : P → Set W₂) (w₂ : W₂) :
    BisimilarBetween R₁ V₁ w₁ R₂ V₂ w₂ =
      (∃ B : SetRel W₁ W₂, IsBisimulationBetween R₁ V₁ R₂ V₂ B ∧ (w₁, w₂) ∈ B) :=
  rfl

/-- Unfolding characterization of `MultiModal.BisimilarBetween`. -/
@[simp, grind =]
theorem bisimilarBetween_iff {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁} {w₁ : W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂} :
    BisimilarBetween R₁ V₁ w₁ R₂ V₂ w₂ ↔
      ∃ B : SetRel W₁ W₂, IsBisimulationBetween R₁ V₁ R₂ V₂ B ∧ (w₁, w₂) ∈ B :=
  Iff.rfl

/-- Reflexivity of `MultiModal.BisimilarBetween`. -/
theorem BisimilarBetween.refl (R : I → SetRel W W) (V : P → Set W) (w : W) :
    BisimilarBetween R V w R V w :=
  ⟨SetRel.id, isBisimulationBetween_id R V, rfl⟩

/-- Symmetry of `MultiModal.BisimilarBetween`. -/
theorem BisimilarBetween.symm {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁} {w₁ : W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    (h : BisimilarBetween R₁ V₁ w₁ R₂ V₂ w₂) :
    BisimilarBetween R₂ V₂ w₂ R₁ V₁ w₁ := by
  obtain ⟨B, hB, hw⟩ := h
  exact ⟨B.inv, hB.inv, hw⟩

/-- Transitivity of `MultiModal.BisimilarBetween`. -/
theorem BisimilarBetween.trans {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁} {w₁ : W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    {R₃ : I → SetRel W₃ W₃} {V₃ : P → Set W₃} {w₃ : W₃}
    (h₁₂ : BisimilarBetween R₁ V₁ w₁ R₂ V₂ w₂)
    (h₂₃ : BisimilarBetween R₂ V₂ w₂ R₃ V₃ w₃) :
    BisimilarBetween R₁ V₁ w₁ R₃ V₃ w₃ := by
  rcases h₁₂ with ⟨B₁, h₁, hm₁⟩
  rcases h₂₃ with ⟨B₂, h₂, hm₂⟩
  exact ⟨B₁.comp B₂, h₁.comp h₂, ⟨w₂, hm₁, hm₂⟩⟩

/-- Pointed relational Kripke structures $(W_1, R_1, V_1, w_1)$ and $(W_2, R_2, V_2, w_2)$ are
*$G$-bisimilar* (`MultiModal.GroupBisimilarBetween G`) for a modality subset $G \subseteq I$ if
for every $i \in G$, every $R_i$-successor of $w_1$ has a bisimilar $R_i$-successor of $w_2$ and
conversely. -/
@[expose] def GroupBisimilarBetween (G : Set I) (R₁ : I → SetRel W₁ W₁) (V₁ : P → Set W₁)
    (w₁ : W₁) (R₂ : I → SetRel W₂ W₂) (V₂ : P → Set W₂) (w₂ : W₂) : Prop :=
  ∀ i ∈ G,
    (∀ u₁ : W₁, (w₁, u₁) ∈ R₁ i →
      ∃ u₂ : W₂, (w₂, u₂) ∈ R₂ i ∧ BisimilarBetween R₁ V₁ u₁ R₂ V₂ u₂) ∧
    (∀ u₂ : W₂, (w₂, u₂) ∈ R₂ i →
      ∃ u₁ : W₁, (w₁, u₁) ∈ R₁ i ∧ BisimilarBetween R₁ V₁ u₁ R₂ V₂ u₂)

/-- Definitional expansion of `MultiModal.GroupBisimilarBetween`. -/
lemma groupBisimilarBetween_def (G : Set I) (R₁ : I → SetRel W₁ W₁) (V₁ : P → Set W₁)
    (w₁ : W₁) (R₂ : I → SetRel W₂ W₂) (V₂ : P → Set W₂) (w₂ : W₂) :
    GroupBisimilarBetween G R₁ V₁ w₁ R₂ V₂ w₂ =
      (∀ i ∈ G,
        (∀ u₁ : W₁, (w₁, u₁) ∈ R₁ i →
          ∃ u₂ : W₂, (w₂, u₂) ∈ R₂ i ∧ BisimilarBetween R₁ V₁ u₁ R₂ V₂ u₂) ∧
        (∀ u₂ : W₂, (w₂, u₂) ∈ R₂ i →
          ∃ u₁ : W₁, (w₁, u₁) ∈ R₁ i ∧ BisimilarBetween R₁ V₁ u₁ R₂ V₂ u₂)) :=
  rfl

/-- Unfolding characterization of `MultiModal.GroupBisimilarBetween`. -/
@[simp, grind =]
theorem groupBisimilarBetween_iff {G : Set I} {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁}
    {w₁ : W₁} {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂} :
    GroupBisimilarBetween G R₁ V₁ w₁ R₂ V₂ w₂ ↔
      ∀ i ∈ G,
        (∀ u₁ : W₁, (w₁, u₁) ∈ R₁ i →
          ∃ u₂ : W₂, (w₂, u₂) ∈ R₂ i ∧ BisimilarBetween R₁ V₁ u₁ R₂ V₂ u₂) ∧
        (∀ u₂ : W₂, (w₂, u₂) ∈ R₂ i →
          ∃ u₁ : W₁, (w₁, u₁) ∈ R₁ i ∧ BisimilarBetween R₁ V₁ u₁ R₂ V₂ u₂) :=
  Iff.rfl

/-- Forth ($G$-zig) condition for $G$-bisimilarity. -/
lemma GroupBisimilarBetween.zig {G : Set I} {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁}
    {w₁ u₁ : W₁} {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    (h : GroupBisimilarBetween G R₁ V₁ w₁ R₂ V₂ w₂) {i : I} (hi : i ∈ G)
    (hw₁ : (w₁, u₁) ∈ R₁ i) :
    ∃ u₂ : W₂, (w₂, u₂) ∈ R₂ i ∧ BisimilarBetween R₁ V₁ u₁ R₂ V₂ u₂ :=
  (h i hi).1 u₁ hw₁

/-- Back ($G$-zag) condition for $G$-bisimilarity. -/
lemma GroupBisimilarBetween.zag {G : Set I} {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁}
    {w₁ : W₁} {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ u₂ : W₂}
    (h : GroupBisimilarBetween G R₁ V₁ w₁ R₂ V₂ w₂) {i : I} (hi : i ∈ G)
    (hw₂ : (w₂, u₂) ∈ R₂ i) :
    ∃ u₁ : W₁, (w₁, u₁) ∈ R₁ i ∧ BisimilarBetween R₁ V₁ u₁ R₂ V₂ u₂ :=
  (h i hi).2 u₂ hw₂

/-- Reflexivity of `MultiModal.GroupBisimilarBetween`. -/
theorem GroupBisimilarBetween.refl (G : Set I) (R : I → SetRel W W) (V : P → Set W) (w : W) :
    GroupBisimilarBetween G R V w R V w :=
  fun _ _ ↦ ⟨fun u hu ↦ ⟨u, hu, BisimilarBetween.refl R V u⟩,
    fun u hu ↦ ⟨u, hu, BisimilarBetween.refl R V u⟩⟩

/-- Symmetry of `MultiModal.GroupBisimilarBetween`. -/
theorem GroupBisimilarBetween.symm {G : Set I} {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁}
    {w₁ : W₁} {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    (h : GroupBisimilarBetween G R₁ V₁ w₁ R₂ V₂ w₂) :
    GroupBisimilarBetween G R₂ V₂ w₂ R₁ V₁ w₁ := by
  intro i hi
  refine ⟨fun u₂ hu₂ ↦ ?_, fun u₁ hu₁ ↦ ?_⟩
  · obtain ⟨u₁, hu₁, hb⟩ := h.zag hi hu₂
    exact ⟨u₁, hu₁, hb.symm⟩
  · obtain ⟨u₂, hu₂, hb⟩ := h.zig hi hu₁
    exact ⟨u₂, hu₂, hb.symm⟩

/-- Transitivity of `MultiModal.GroupBisimilarBetween`. -/
theorem GroupBisimilarBetween.trans {G : Set I} {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁}
    {w₁ : W₁} {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    {R₃ : I → SetRel W₃ W₃} {V₃ : P → Set W₃} {w₃ : W₃}
    (h₁₂ : GroupBisimilarBetween G R₁ V₁ w₁ R₂ V₂ w₂)
    (h₂₃ : GroupBisimilarBetween G R₂ V₂ w₂ R₃ V₃ w₃) :
    GroupBisimilarBetween G R₁ V₁ w₁ R₃ V₃ w₃ := by
  intro i hi
  refine ⟨fun u₁ hu₁ ↦ ?_, fun u₃ hu₃ ↦ ?_⟩
  · obtain ⟨u₂, hu₂, hb₁₂⟩ := h₁₂.zig hi hu₁
    obtain ⟨u₃, hu₃, hb₂₃⟩ := h₂₃.zig hi hu₂
    exact ⟨u₃, hu₃, hb₁₂.trans hb₂₃⟩
  · obtain ⟨u₂, hu₂, hb₂₃⟩ := h₂₃.zag hi hu₃
    obtain ⟨u₁, hu₁, hb₁₂⟩ := h₁₂.zag hi hu₂
    exact ⟨u₁, hu₁, hb₁₂.trans hb₂₃⟩

/-- Full bisimilarity implies $G$-bisimilarity for every modality subset $G \subseteq I$. -/
theorem GroupBisimilarBetween.of_bisimilarBetween (G : Set I) {R₁ : I → SetRel W₁ W₁}
    {V₁ : P → Set W₁} {w₁ : W₁} {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    (h : BisimilarBetween R₁ V₁ w₁ R₂ V₂ w₂) :
    GroupBisimilarBetween G R₁ V₁ w₁ R₂ V₂ w₂ := by
  obtain ⟨B, hB, hw⟩ := h
  intro i _
  refine ⟨fun u₁ hu₁ ↦ ?_, fun u₂ hu₂ ↦ ?_⟩
  · obtain ⟨u₂, hu₂, hmem⟩ := hB.zig hw i hu₁
    exact ⟨u₂, hu₂, ⟨B, hB, hmem⟩⟩
  · obtain ⟨u₁, hu₁, hmem⟩ := hB.zag hw i hu₂
    exact ⟨u₁, hu₁, ⟨B, hB, hmem⟩⟩

/-- Monotonicity of $G$-bisimilarity under inclusion of modality groups $G_1 \subseteq G_2$. -/
theorem GroupBisimilarBetween.mono {G₁ G₂ : Set I} (hsub : G₁ ⊆ G₂)
    {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁} {w₁ : W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    (h : GroupBisimilarBetween G₂ R₁ V₁ w₁ R₂ V₂ w₂) :
    GroupBisimilarBetween G₁ R₁ V₁ w₁ R₂ V₂ w₂ :=
  fun i hi ↦ h i (hsub hi)

/-- Composing full bisimilarity on the left with $G$-bisimilarity yields $G$-bisimilarity. -/
theorem GroupBisimilarBetween.trans_left {G : Set I}
    {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁} {w₁ : W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    {R₃ : I → SetRel W₃ W₃} {V₃ : P → Set W₃} {w₃ : W₃}
    (h₁₂ : BisimilarBetween R₁ V₁ w₁ R₂ V₂ w₂)
    (h₂₃ : GroupBisimilarBetween G R₂ V₂ w₂ R₃ V₃ w₃) :
    GroupBisimilarBetween G R₁ V₁ w₁ R₃ V₃ w₃ :=
  (GroupBisimilarBetween.of_bisimilarBetween G h₁₂).trans h₂₃

/-- Composing $G$-bisimilarity with full bisimilarity on the right yields $G$-bisimilarity. -/
theorem GroupBisimilarBetween.trans_right {G : Set I}
    {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁} {w₁ : W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    {R₃ : I → SetRel W₃ W₃} {V₃ : P → Set W₃} {w₃ : W₃}
    (h₁₂ : GroupBisimilarBetween G R₁ V₁ w₁ R₂ V₂ w₂)
    (h₂₃ : BisimilarBetween R₂ V₂ w₂ R₃ V₃ w₃) :
    GroupBisimilarBetween G R₁ V₁ w₁ R₃ V₃ w₃ :=
  h₁₂.trans (GroupBisimilarBetween.of_bisimilarBetween G h₂₃)

namespace Formula

/-- Pointed multimodal Kripke structures $(W_1, R_1, V_1, w_1)$ and $(W_2, R_2, V_2, w_2)$ are
*modally equivalent* (`MultiModal.Formula.ModalEquiv`) if they satisfy the exact same multimodal
formulas over $I$ and $P$. -/
@[expose] def ModalEquiv (R₁ : I → SetRel W₁ W₁) (V₁ : P → Set W₁) (w₁ : W₁)
    (R₂ : I → SetRel W₂ W₂) (V₂ : P → Set W₂) (w₂ : W₂) : Prop :=
  ∀ φ : Formula I P, φ.KripkeSatisfies R₁ V₁ w₁ ↔ φ.KripkeSatisfies R₂ V₂ w₂

/-- Definitional expansion of `MultiModal.Formula.ModalEquiv`. -/
lemma modalEquiv_def (R₁ : I → SetRel W₁ W₁) (V₁ : P → Set W₁) (w₁ : W₁)
    (R₂ : I → SetRel W₂ W₂) (V₂ : P → Set W₂) (w₂ : W₂) :
    ModalEquiv R₁ V₁ w₁ R₂ V₂ w₂ =
      (∀ φ : Formula I P, φ.KripkeSatisfies R₁ V₁ w₁ ↔ φ.KripkeSatisfies R₂ V₂ w₂) :=
  rfl

/-- Unfolding characterization of `MultiModal.Formula.ModalEquiv`. -/
@[simp, grind =]
theorem modalEquiv_iff {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁} {w₁ : W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂} :
    ModalEquiv R₁ V₁ w₁ R₂ V₂ w₂ ↔
      ∀ φ : Formula I P, φ.KripkeSatisfies R₁ V₁ w₁ ↔ φ.KripkeSatisfies R₂ V₂ w₂ :=
  Iff.rfl

/-- Reflexivity of `MultiModal.Formula.ModalEquiv`. -/
theorem ModalEquiv.refl (R : I → SetRel W W) (V : P → Set W) (w : W) :
    ModalEquiv R V w R V w :=
  fun _ ↦ Iff.rfl

/-- Symmetry of `MultiModal.Formula.ModalEquiv`. -/
theorem ModalEquiv.symm {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁} {w₁ : W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    (h : ModalEquiv R₁ V₁ w₁ R₂ V₂ w₂) :
    ModalEquiv R₂ V₂ w₂ R₁ V₁ w₁ :=
  fun φ ↦ (h φ).symm

/-- Transitivity of `MultiModal.Formula.ModalEquiv`. -/
theorem ModalEquiv.trans {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁} {w₁ : W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    {R₃ : I → SetRel W₃ W₃} {V₃ : P → Set W₃} {w₃ : W₃}
    (h₁₂ : ModalEquiv R₁ V₁ w₁ R₂ V₂ w₂) (h₂₃ : ModalEquiv R₂ V₂ w₂ R₃ V₃ w₃) :
    ModalEquiv R₁ V₁ w₁ R₃ V₃ w₃ :=
  fun φ ↦ (h₁₂ φ).trans (h₂₃ φ)

/-- Pointed multimodal Kripke structures $(W_1, R_1, V_1, w_1)$ and $(W_2, R_2, V_2, w_2)$ are
*$G$-indistinguishable* (`MultiModal.Formula.GroupModalEquiv G`) for a modality subset
$G \subseteq I$ if they agree on all boxed formulas $\Box_i \varphi$ with $i \in G$. -/
@[expose] def GroupModalEquiv (G : Set I) (R₁ : I → SetRel W₁ W₁) (V₁ : P → Set W₁) (w₁ : W₁)
    (R₂ : I → SetRel W₂ W₂) (V₂ : P → Set W₂) (w₂ : W₂) : Prop :=
  ∀ i ∈ G, ∀ φ : Formula I P,
    (Formula.box i φ).KripkeSatisfies R₁ V₁ w₁ ↔ (Formula.box i φ).KripkeSatisfies R₂ V₂ w₂

/-- Definitional expansion of `MultiModal.Formula.GroupModalEquiv`. -/
lemma groupModalEquiv_def (G : Set I) (R₁ : I → SetRel W₁ W₁) (V₁ : P → Set W₁) (w₁ : W₁)
    (R₂ : I → SetRel W₂ W₂) (V₂ : P → Set W₂) (w₂ : W₂) :
    GroupModalEquiv G R₁ V₁ w₁ R₂ V₂ w₂ =
      (∀ i ∈ G, ∀ φ : Formula I P,
        (Formula.box i φ).KripkeSatisfies R₁ V₁ w₁ ↔
          (Formula.box i φ).KripkeSatisfies R₂ V₂ w₂) :=
  rfl

/-- Unfolding characterization of `MultiModal.Formula.GroupModalEquiv`. -/
@[simp, grind =]
theorem groupModalEquiv_iff {G : Set I} {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁}
    {w₁ : W₁} {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂} :
    GroupModalEquiv G R₁ V₁ w₁ R₂ V₂ w₂ ↔
      ∀ i ∈ G, ∀ φ : Formula I P,
        (Formula.box i φ).KripkeSatisfies R₁ V₁ w₁ ↔
          (Formula.box i φ).KripkeSatisfies R₂ V₂ w₂ :=
  Iff.rfl

/-- Reflexivity of `MultiModal.Formula.GroupModalEquiv`. -/
theorem GroupModalEquiv.refl (G : Set I) (R : I → SetRel W W) (V : P → Set W) (w : W) :
    GroupModalEquiv G R V w R V w :=
  fun _ _ _ ↦ Iff.rfl

/-- Symmetry of `MultiModal.Formula.GroupModalEquiv`. -/
theorem GroupModalEquiv.symm {G : Set I} {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁}
    {w₁ : W₁} {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    (h : GroupModalEquiv G R₁ V₁ w₁ R₂ V₂ w₂) :
    GroupModalEquiv G R₂ V₂ w₂ R₁ V₁ w₁ :=
  fun i hi φ ↦ (h i hi φ).symm

/-- Transitivity of `MultiModal.Formula.GroupModalEquiv`. -/
theorem GroupModalEquiv.trans {G : Set I} {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁}
    {w₁ : W₁} {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    {R₃ : I → SetRel W₃ W₃} {V₃ : P → Set W₃} {w₃ : W₃}
    (h₁₂ : GroupModalEquiv G R₁ V₁ w₁ R₂ V₂ w₂) (h₂₃ : GroupModalEquiv G R₂ V₂ w₂ R₃ V₃ w₃) :
    GroupModalEquiv G R₁ V₁ w₁ R₃ V₃ w₃ :=
  fun i hi φ ↦ (h₁₂ i hi φ).trans (h₂₃ i hi φ)

/-- Monotonicity of $G$-indistinguishability under inclusion of modality groups
$G_1 \subseteq G_2$. -/
theorem GroupModalEquiv.mono {G₁ G₂ : Set I} (hsub : G₁ ⊆ G₂)
    {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁} {w₁ : W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    (h : GroupModalEquiv G₂ R₁ V₁ w₁ R₂ V₂ w₂) :
    GroupModalEquiv G₁ R₁ V₁ w₁ R₂ V₂ w₂ :=
  fun i hi ↦ h i (hsub hi)

end Formula

/-- Bisimulation invariance of multimodal Kripke satisfaction: if $(w_1, w_2) \in B$ for a
multimodal bisimulation $B$, then $(R_1, V_1), w_1 \models \varphi \iff
(R_2, V_2), w_2 \models \varphi$ for every multimodal formula $\varphi$. -/
theorem IsBisimulationBetween.satisfies_iff {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {B : SetRel W₁ W₂}
    (hB : IsBisimulationBetween R₁ V₁ R₂ V₂ B) {w₁ : W₁} {w₂ : W₂} (hw : (w₁, w₂) ∈ B)
    (φ : Formula I P) :
    φ.KripkeSatisfies R₁ V₁ w₁ ↔ φ.KripkeSatisfies R₂ V₂ w₂ := by
  induction φ generalizing w₁ w₂ with
  | bot => simp
  | var p => simp only [Formula.kripkeSatisfies_var, hB.val_iff hw p]
  | neg φ ih => simp [ih hw]
  | and φ ψ ihφ ihψ => simp [ihφ hw, ihψ hw]
  | box i φ ih =>
    simp only [Formula.kripkeSatisfies_box]
    refine ⟨fun h w₂' hw₂' ↦ ?_, fun h w₁' hw₁' ↦ ?_⟩
    · obtain ⟨w₁', hw₁', hmem⟩ := hB.zag hw i hw₂'
      exact (ih hmem).mp (h w₁' hw₁')
    · obtain ⟨w₂', hw₂', hmem⟩ := hB.zig hw i hw₁'
      exact (ih hmem).mpr (h w₂' hw₂')

/-- Pointed multimodal bisimilarity implies modal equivalence. -/
theorem BisimilarBetween.modalEquiv {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁} {w₁ : W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    (h : BisimilarBetween R₁ V₁ w₁ R₂ V₂ w₂) :
    Formula.ModalEquiv R₁ V₁ w₁ R₂ V₂ w₂ := by
  obtain ⟨B, hB, hw⟩ := h
  exact Formula.modalEquiv_iff.mpr (hB.satisfies_iff hw)

/-- Pointed $G$-bisimilarity implies $G$-indistinguishability. -/
theorem GroupBisimilarBetween.groupModalEquiv {G : Set I}
    {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁} {w₁ : W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    (h : GroupBisimilarBetween G R₁ V₁ w₁ R₂ V₂ w₂) :
    Formula.GroupModalEquiv G R₁ V₁ w₁ R₂ V₂ w₂ := by
  intro i hi φ
  simp only [Formula.kripkeSatisfies_box]
  refine ⟨fun h₁ u₂ hu₂ ↦ ?_, fun h₂ u₁ hu₁ ↦ ?_⟩
  · obtain ⟨u₁, hu₁, hb⟩ := h.zag hi hu₂
    exact (hb.modalEquiv φ).mp (h₁ u₁ hu₁)
  · obtain ⟨u₂, hu₂, hb⟩ := h.zig hi hu₁
    exact (hb.modalEquiv φ).mpr (h₂ u₂ hu₂)

end MultimodalBisimulation

section NonVacuity

/-- Non-vacuity witness: an infinite carrier $\mathbb{Z}$ and `Bool` admit cross-frame bisimilar
worlds across distinct nontrivial carriers. -/
theorem exists_nontrivial_bisimilarBetween :
    ∃ (W₁ W₂ : Type) (_ : Nontrivial W₁) (_ : Nontrivial W₂)
      (R₁ : Unit → SetRel W₁ W₁) (V₁ : ℕ → Set W₁) (w₁ : W₁)
      (R₂ : Unit → SetRel W₂ W₂) (V₂ : ℕ → Set W₂) (w₂ : W₂),
      BisimilarBetween R₁ V₁ w₁ R₂ V₂ w₂ := by
  let R₁ : Unit → SetRel ℤ ℤ :=
    fun _ ↦ {q : ℤ × ℤ | (q.1 % 2 = 0 ∧ q.2 = 1) ∨ (q.1 % 2 ≠ 0 ∧ q.2 = 0)}
  let V₁ : ℕ → Set ℤ := fun _ ↦ {z : ℤ | z % 2 = 0}
  let R₂ : Unit → SetRel Bool Bool := fun _ ↦ {q : Bool × Bool | q.2 = !q.1}
  let V₂ : ℕ → Set Bool := fun _ ↦ {true}
  let B : SetRel ℤ Bool := {q : ℤ × Bool | decide (q.1 % 2 = 0) = q.2}
  have hB : IsBisimulationBetween R₁ V₁ R₂ V₂ B := by
    rintro z b (hzb : decide (z % 2 = 0) = b)
    refine ⟨fun _ ↦ ?_, fun _ z' hz' ↦ ⟨!b, rfl, ?_⟩, fun _ b' hb' ↦ ?_⟩
    · simp only [V₁, V₂, Set.mem_ofPred_eq, Set.mem_singleton_iff, ← hzb, decide_eq_true_eq]
    · simp only [R₁, Set.mem_ofPred_eq] at hz'
      simp only [B, Set.mem_ofPred_eq, ← hzb]
      rcases hz' with ⟨hz, rfl⟩ | ⟨hz, rfl⟩ <;> simp [hz]
    · simp only [R₂, Set.mem_ofPred_eq] at hb'
      by_cases hz : z % 2 = 0
      · refine ⟨1, Or.inl ⟨hz, rfl⟩, ?_⟩
        simp only [B, Set.mem_ofPred_eq]
        have hb : b = true := by simpa [hz] using hzb.symm
        simp [hb', hb]
      · refine ⟨0, Or.inr ⟨hz, rfl⟩, ?_⟩
        simp only [B, Set.mem_ofPred_eq]
        have hb : b = false := by simpa [hz] using hzb.symm
        simp [hb', hb]
  exact ⟨ℤ, Bool, inferInstance, inferInstance, R₁, V₁, 0, R₂, V₂, true, ⟨B, hB, rfl⟩⟩

/-- Separation witness: two pointed bimodal Kripke models on $\mathbb{Z}$ that are
$\{0\}$-bisimilar (and hence $\{0\}$-indistinguishable) while disagreeing on atoms and
$1$-modalities and thus failing full bisimilarity. -/
theorem exists_nontrivial_groupBisimilarBetween_not_bisimilarBetween :
    ∃ (W : Type) (_ : Nontrivial W) (R₁ R₂ : Fin 2 → SetRel W W)
      (V₁ V₂ : ℕ → Set W) (w : W),
      GroupBisimilarBetween ({0} : Set (Fin 2)) R₁ V₁ w R₂ V₂ w ∧
        Formula.GroupModalEquiv ({0} : Set (Fin 2)) R₁ V₁ w R₂ V₂ w ∧
        ¬ BisimilarBetween R₁ V₁ w R₂ V₂ w := by
  let R₁ : Fin 2 → SetRel ℤ ℤ := fun i ↦ if i = 0 then ∅ else {q : ℤ × ℤ | q.2 = q.1}
  let R₂ : Fin 2 → SetRel ℤ ℤ := fun _ ↦ ∅
  let V₁ : ℕ → Set ℤ := fun _ ↦ Set.univ
  let V₂ : ℕ → Set ℤ := fun _ ↦ ∅
  have hg : GroupBisimilarBetween ({0} : Set (Fin 2)) R₁ V₁ (0 : ℤ) R₂ V₂ (0 : ℤ) := by
    intro i hi
    rcases Set.mem_singleton_iff.mp hi with rfl
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · simp [R₁] at hu
    · simp [R₂] at hu
  refine ⟨ℤ, inferInstance, R₁, R₂, V₁, V₂, 0, hg, hg.groupModalEquiv, fun ⟨B, hB, hmem⟩ ↦ ?_⟩
  have hval := (hB.val_iff hmem 0).mp (Set.mem_univ (0 : ℤ))
  exact Set.notMem_empty (0 : ℤ) hval

end NonVacuity

end MultiModal

