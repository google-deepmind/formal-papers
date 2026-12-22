module

public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import PaperLib.Combinatorics.Ramsey.PathRamsey
public import PaperLib.Combinatorics.Ramsey.StahlMatching

/-!
# Graph-Class Ramsey Arrows and Numbers

Foundations for two-color graph-class Ramsey arrows and graph-class Ramsey numbers on
`SimpleGraph.GraphClass`. A graph `G` satisfies `ClassContains C G` if `G` contains a copy of some
member of `C`, and `G.IsClassRamsey₂ C₀ C₁` holds when every `Fin 2`-edge-labeling of `G` yields a
monochromatic copy of some member of `C₀` in color `0` or of some member of `C₁` in color `1`.
The corresponding graph-class Ramsey number `classRamseyNumber₂ C₀ C₁` agrees with
`edgeRamseyNumber₂ H₀ H₁` on singleton isomorphism classes `singletonGraphClass H₀` and
`singletonGraphClass H₁`, satisfies the graph-complement bridge and monotonicity under class
inclusion, and is bounded above by `edgeRamseyNumber₂` on any pair of finite class representatives.

## Main declarations

- **Graph-class containment & singletons**: `SimpleGraph.ClassContains`,
  `SimpleGraph.classContains_def`, `SimpleGraph.classContains_iff`,
  `SimpleGraph.ClassContains.mono_graph`, `SimpleGraph.ClassContains.mono_class`,
  `SimpleGraph.Iso.classContains_iff`, `SimpleGraph.classContains_union_iff`,
  `SimpleGraph.singletonGraphClass`, `SimpleGraph.singletonGraphClass_def`,
  `SimpleGraph.singletonGraphClass_apply`, `SimpleGraph.isGraphClass_singletonGraphClass`,
  `SimpleGraph.classContains_singletonGraphClass_iff`.
- **Two-color graph-class Ramsey arrows**: `SimpleGraph.IsClassRamsey₂`,
  `SimpleGraph.isClassRamsey₂_def`, `SimpleGraph.isClassRamsey₂_iff`,
  `SimpleGraph.IsContained.isClassRamsey₂`, `SimpleGraph.Iso.isClassRamsey₂_iff`,
  `SimpleGraph.IsClassRamsey₂.mono_target`, `SimpleGraph.IsClassRamsey₂.symm`,
  `SimpleGraph.isClassRamsey₂_top_iff_classContains_or_compl`,
  `SimpleGraph.isClassRamsey₂_of_isEdgeRamsey₂`,
  `SimpleGraph.isClassRamsey₂_singletonGraphClass_iff`,
  `SimpleGraph.exists_top_isClassRamsey₂_of_finite`.
- **Two-color graph-class Ramsey numbers**: `SimpleGraph.classRamseyNumber₂`,
  `SimpleGraph.classRamseyNumber₂_def`,
  `SimpleGraph.isClassRamsey₂_top_classRamseyNumber₂_of_finite`,
  `SimpleGraph.classRamseyNumber₂_le_iff_of_finite`,
  `SimpleGraph.classRamseyNumber₂_le_iff_forall_of_finite`,
  `SimpleGraph.classContains_or_compl_of_classRamseyNumber₂_le`,
  `SimpleGraph.lt_classRamseyNumber₂_of_avoid`, `SimpleGraph.classRamseyNumber₂_comm`,
  `SimpleGraph.classRamseyNumber₂_mono`, `SimpleGraph.classRamseyNumber₂_le_edgeRamseyNumber₂`,
  `SimpleGraph.classRamseyNumber₂_singletonGraphClass`.
- **Witnesses**: `SimpleGraph.classRamseyNumber₂_singletonGraphClass_pathGraph_three`,
  `SimpleGraph.exists_nontrivial_classRamsey_separation_witness`.

## References

* Masatoshi Osumi, *Ramsey Numbers of Trails*, arXiv:2109.00734 (2021) (source licensed under CC
  BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Graph-Class Containment and Singleton Classes -/

section ClassContainment

/-- A simple graph `G` **class-contains** a graph class `C` if there exists a member `H` of `C`
over a `Type`-level vertex set such that `H ⊑ G`. -/
def ClassContains (C : GraphClass) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (W : Type) (H : SimpleGraph W), C H ∧ H ⊑ G

/-- Definitional unfolding of `SimpleGraph.ClassContains`. -/
lemma classContains_def (C : GraphClass) {V : Type*} (G : SimpleGraph V) :
    ClassContains C G = (∃ (W : Type) (H : SimpleGraph W), C H ∧ H ⊑ G) := by rfl

/-- Characterization of `SimpleGraph.ClassContains` via containment of a class member. -/
@[simp, grind =]
lemma classContains_iff (C : GraphClass) {V : Type*} (G : SimpleGraph V) :
    ClassContains C G ↔ ∃ (W : Type) (H : SimpleGraph W), C H ∧ H ⊑ G := by rfl

/-- Upward monotonicity of `SimpleGraph.ClassContains` in the host graph under `G ⊑ G'`. -/
theorem ClassContains.mono_graph {C : GraphClass} {V V' : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph V'}
    (hC : ClassContains C G) (hGG' : G ⊑ G') : ClassContains C G' := by
  rcases hC with ⟨W, H, hCH, hHG⟩
  exact ⟨W, H, hCH, hHG.trans hGG'⟩

/-- Upward monotonicity of `SimpleGraph.ClassContains` in the graph class under `C.Subset D`. -/
theorem ClassContains.mono_class {C D : GraphClass} {V : Type*} {G : SimpleGraph V}
    (hC : ClassContains C G) (hCD : C.Subset D) : ClassContains D G := by
  rcases hC with ⟨W, H, hCH, hHG⟩
  exact ⟨W, H, (GraphClass.subset_def C D).mp hCD H hCH, hHG⟩

/-- Invariance of `SimpleGraph.ClassContains` under graph isomorphism of the host graph. -/
theorem Iso.classContains_iff {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') {C : GraphClass} :
    ClassContains C G ↔ ClassContains C G' :=
  ⟨fun h ↦ h.mono_graph e.isContained, fun h ↦ h.mono_graph e.isContained'⟩

/-- Class-containment distributes over the union of two graph classes. -/
theorem classContains_union_iff (C D : GraphClass) {V : Type*} (G : SimpleGraph V) :
    ClassContains (C.union D) G ↔ ClassContains C G ∨ ClassContains D G := by
  refine ⟨fun ⟨W, H, hCD, hHG⟩ ↦ ?_, ?_⟩
  · rcases (GraphClass.union_apply C D H).mp hCD with hC | hD
    exacts [Or.inl ⟨W, H, hC, hHG⟩, Or.inr ⟨W, H, hD, hHG⟩]
  · rintro (hC | hD)
    exacts [hC.mono_class (GraphClass.subset_union_left C D),
      hD.mono_class (GraphClass.subset_union_right C D)]

/-- The isomorphism class of a simple graph `H` on a `Type`-level vertex set `W`. -/
def singletonGraphClass {W : Type} (H : SimpleGraph W) : GraphClass :=
  fun ⦃_⦄ G ↦ Nonempty (H ≃g G)

/-- Definitional unfolding of `SimpleGraph.singletonGraphClass`. -/
lemma singletonGraphClass_def {W : Type} (H : SimpleGraph W) :
    singletonGraphClass H = fun ⦃_⦄ G ↦ Nonempty (H ≃g G) := by rfl

/-- Membership characterization for `SimpleGraph.singletonGraphClass`. -/
@[simp, grind =]
lemma singletonGraphClass_apply {W V : Type} (H : SimpleGraph W) (G : SimpleGraph V) :
    singletonGraphClass H G ↔ Nonempty (H ≃g G) := by rfl

/-- Every singleton isomorphism class `singletonGraphClass H` is closed under graph isomorphism. -/
theorem isGraphClass_singletonGraphClass {W : Type} (H : SimpleGraph W) :
    IsGraphClass (singletonGraphClass H) := by
  rw [isGraphClass_def]
  intro V₁ V₂ G₁ G₂ e ⟨eH⟩
  exact ⟨eH.trans e⟩

/-- Class-containment for a singleton isomorphism class reduces to ordinary graph containment. -/
@[simp 1100, grind =]
theorem classContains_singletonGraphClass_iff {W : Type} {V : Type*}
    (H : SimpleGraph W) (G : SimpleGraph V) :
    ClassContains (singletonGraphClass H) G ↔ H ⊑ G := by
  rw [classContains_iff]
  refine ⟨fun ⟨_, H', hH', hHG⟩ ↦ ?_, fun hHG ↦ ⟨W, H, ⟨Iso.refl⟩, hHG⟩⟩
  rw [singletonGraphClass_apply] at hH'
  rcases hH' with ⟨e⟩
  exact e.isContained.trans hHG

end ClassContainment

/-! ### 2. Two-Color Graph-Class Ramsey Arrows -/

section ClassRamseyArrows

/-- A simple graph `G` is two-color **graph-class Ramsey** for `(C₀, C₁)` if every
`Fin 2`-edge-labeling `C` of `G` produces a copy of some member of `C₀` in `C.labelGraph 0` or a
copy of some member of `C₁` in `C.labelGraph 1`. -/
def IsClassRamsey₂ (C₀ C₁ : GraphClass) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ C : G.EdgeLabeling (Fin 2),
    ClassContains C₀ (C.labelGraph 0) ∨ ClassContains C₁ (C.labelGraph 1)

/-- Definitional unfolding of `SimpleGraph.IsClassRamsey₂`. -/
lemma isClassRamsey₂_def (C₀ C₁ : GraphClass) {V : Type*} (G : SimpleGraph V) :
    G.IsClassRamsey₂ C₀ C₁ =
      (∀ C : G.EdgeLabeling (Fin 2),
        ClassContains C₀ (C.labelGraph 0) ∨ ClassContains C₁ (C.labelGraph 1)) := by rfl

/-- Characterization of `SimpleGraph.IsClassRamsey₂` via monochromatic class containment in color
`0` or `1`. -/
@[simp, grind =]
lemma isClassRamsey₂_iff {C₀ C₁ : GraphClass} {V : Type*} {G : SimpleGraph V} :
    G.IsClassRamsey₂ C₀ C₁ ↔
      ∀ C : G.EdgeLabeling (Fin 2),
        ClassContains C₀ (C.labelGraph 0) ∨ ClassContains C₁ (C.labelGraph 1) := by rfl

/-- Upward monotonicity of `SimpleGraph.IsClassRamsey₂` in the host graph under `G ⊑ G'`. -/
theorem IsContained.isClassRamsey₂ {C₀ C₁ : GraphClass} {V V' : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph V'}
    (h : G ⊑ G') (hR : G.IsClassRamsey₂ C₀ C₁) :
    G'.IsClassRamsey₂ C₀ C₁ := by
  obtain ⟨g⟩ := h
  rw [isClassRamsey₂_iff] at hR ⊢
  intro C
  rcases hR (C.pullback g.toHom) with h₀ | h₁
  exacts [Or.inl (h₀.mono_graph (g.isContained_labelGraph_pullback C 0)),
    Or.inr (h₁.mono_graph (g.isContained_labelGraph_pullback C 1))]

/-- Invariance of `SimpleGraph.IsClassRamsey₂` under graph isomorphism of the host graph. -/
theorem Iso.isClassRamsey₂_iff {C₀ C₁ : GraphClass} {V V' : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') :
    G.IsClassRamsey₂ C₀ C₁ ↔ G'.IsClassRamsey₂ C₀ C₁ :=
  ⟨e.isContained.isClassRamsey₂, e.isContained'.isClassRamsey₂⟩

/-- Upward monotonicity of `SimpleGraph.IsClassRamsey₂` in both target graph classes under
`C₀.Subset D₀` and `C₁.Subset D₁`. -/
theorem IsClassRamsey₂.mono_target {C₀ D₀ C₁ D₁ : GraphClass} {V : Type*}
    {G : SimpleGraph V} (hR : G.IsClassRamsey₂ C₀ C₁)
    (h₀ : C₀.Subset D₀) (h₁ : C₁.Subset D₁) :
    G.IsClassRamsey₂ D₀ D₁ := by
  rw [isClassRamsey₂_iff] at hR ⊢
  intro C
  rcases hR C with hC₀ | hC₁
  exacts [Or.inl (hC₀.mono_class h₀), Or.inr (hC₁.mono_class h₁)]

/-- Symmetry of `SimpleGraph.IsClassRamsey₂` under swapping the two target graph classes. -/
theorem IsClassRamsey₂.symm {C₀ C₁ : GraphClass} {V : Type*} {G : SimpleGraph V}
    (h : G.IsClassRamsey₂ C₀ C₁) : G.IsClassRamsey₂ C₁ C₀ := by
  rw [isClassRamsey₂_iff] at h ⊢
  intro C
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have he0 : (C.compRight e).labelGraph 0 = C.labelGraph 1 := by
    simpa [e] using C.labelGraph_compRight_of_injective e.injective 1
  have he1 : (C.compRight e).labelGraph 1 = C.labelGraph 0 := by
    simpa [e] using C.labelGraph_compRight_of_injective e.injective 0
  rcases h (C.compRight e) with h₀ | h₁
  exacts [Or.inr (he0 ▸ h₀), Or.inl (he1 ▸ h₁)]

/-- Two-color graph-class Ramsey arrow characterization on a complete graph via graph complements:
`(⊤ : SimpleGraph V).IsClassRamsey₂ C₀ C₁` holds if and only if every graph `G` on `V`
class-contains `C₀` or its complement `Gᶜ` class-contains `C₁`. -/
theorem isClassRamsey₂_top_iff_classContains_or_compl {C₀ C₁ : GraphClass} {V : Type*} :
    (⊤ : SimpleGraph V).IsClassRamsey₂ C₀ C₁ ↔
      ∀ G : SimpleGraph V, ClassContains C₀ G ∨ ClassContains C₁ Gᶜ := by
  rw [isClassRamsey₂_iff]
  constructor
  · intro h G
    classical
    let C : TopEdgeLabeling V (Fin 2) :=
      EdgeLabeling.mk (fun u v _ ↦ if G.Adj u v then 0 else 1) fun u v _ ↦ by
        simp [G.adj_comm]
    have h0 : C.labelGraph 0 = G := by
      ext u v
      rw [TopEdgeLabeling.labelGraph_adj]
      refine ⟨fun ⟨hne, hC⟩ ↦ ?_, fun hadj ↦ ⟨G.ne_of_adj hadj, by
        rw [EdgeLabeling.get_mk]; simp [hadj]⟩⟩
      change C.get u v hne = 0 at hC; rw [EdgeLabeling.get_mk] at hC
      by_contra hnot; simp [hnot] at hC
    have h1 : C.labelGraph 1 = Gᶜ := by
      rw [TopEdgeLabeling.labelGraph_one_eq_compl, h0]
    simpa only [h0, h1] using h C
  · intro h C
    have hG := h (C.labelGraph 0)
    rwa [← TopEdgeLabeling.labelGraph_one_eq_compl] at hG

/-- If `H₀` belongs to `C₀` and `H₁` belongs to `C₁`, then any graph satisfying `IsEdgeRamsey₂`
for `(H₀, H₁)` satisfies `IsClassRamsey₂` for `(C₀, C₁)`. -/
theorem isClassRamsey₂_of_isEdgeRamsey₂ {C₀ C₁ : GraphClass} {V : Type*} {W₀ W₁ : Type}
    {G : SimpleGraph V} {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (hC₀ : C₀ H₀) (hC₁ : C₁ H₁) (hR : G.IsEdgeRamsey₂ H₀ H₁) :
    G.IsClassRamsey₂ C₀ C₁ := by
  rw [isClassRamsey₂_iff]
  rw [isEdgeRamsey₂_iff] at hR
  intro C
  rcases hR C with h₀ | h₁
  · exact Or.inl ⟨W₀, H₀, hC₀, h₀⟩
  · exact Or.inr ⟨W₁, H₁, hC₁, h₁⟩

/-- Equivalence between `SimpleGraph.IsClassRamsey₂` on singleton isomorphism classes and
`SimpleGraph.IsEdgeRamsey₂`. -/
theorem isClassRamsey₂_singletonGraphClass_iff {V : Type*} {W₀ W₁ : Type}
    {G : SimpleGraph V} {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    G.IsClassRamsey₂ (singletonGraphClass H₀) (singletonGraphClass H₁) ↔
      G.IsEdgeRamsey₂ H₀ H₁ := by
  simp [isClassRamsey₂_iff, isEdgeRamsey₂_iff]

/-- Finiteness of graph-class Ramsey thresholds: if `C₀` and `C₁` each contain at least one finite
member, then some complete graph `⊤ : SimpleGraph (Fin N)` satisfies `IsClassRamsey₂ C₀ C₁`. -/
theorem exists_top_isClassRamsey₂_of_finite {C₀ C₁ : GraphClass}
    (h₀ : ∃ (W₀ : Type) (_ : Finite W₀) (H₀ : SimpleGraph W₀), C₀ H₀)
    (h₁ : ∃ (W₁ : Type) (_ : Finite W₁) (H₁ : SimpleGraph W₁), C₁ H₁) :
    ∃ N : ℕ, (⊤ : SimpleGraph (Fin N)).IsClassRamsey₂ C₀ C₁ := by
  obtain ⟨W₀, hfin₀, H₀, hC₀⟩ := h₀
  obtain ⟨W₁, hfin₁, H₁, hC₁⟩ := h₁
  obtain ⟨N, hN⟩ := exists_top_isEdgeRamsey₂ H₀ H₁
  exact ⟨N, isClassRamsey₂_of_isEdgeRamsey₂ hC₀ hC₁ hN⟩

end ClassRamseyArrows

/-! ### 3. Two-Color Graph-Class Ramsey Numbers -/

section ClassRamseyNumbers

/-- The two-color **graph-class Ramsey number** of graph classes `C₀` and `C₁`, defined as the
least `N : ℕ` for which `⊤ : SimpleGraph (Fin N)` satisfies `IsClassRamsey₂ C₀ C₁`. -/
noncomputable def classRamseyNumber₂ (C₀ C₁ : GraphClass) : ℕ :=
  sInf {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsClassRamsey₂ C₀ C₁}

/-- Definitional unfolding of `SimpleGraph.classRamseyNumber₂`. -/
lemma classRamseyNumber₂_def (C₀ C₁ : GraphClass) :
    classRamseyNumber₂ C₀ C₁ =
      sInf {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsClassRamsey₂ C₀ C₁} := by rfl

/-- Attainment of `SimpleGraph.classRamseyNumber₂` when both classes contain a finite member. -/
theorem isClassRamsey₂_top_classRamseyNumber₂_of_finite {C₀ C₁ : GraphClass}
    (h₀ : ∃ (W₀ : Type) (_ : Finite W₀) (H₀ : SimpleGraph W₀), C₀ H₀)
    (h₁ : ∃ (W₁ : Type) (_ : Finite W₁) (H₁ : SimpleGraph W₁), C₁ H₁) :
    (⊤ : SimpleGraph (Fin (classRamseyNumber₂ C₀ C₁))).IsClassRamsey₂ C₀ C₁ := by
  rw [classRamseyNumber₂_def]
  exact Nat.sInf_mem (s := {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsClassRamsey₂ C₀ C₁})
    (exists_top_isClassRamsey₂_of_finite h₀ h₁)

/-- Threshold characterization of `SimpleGraph.classRamseyNumber₂` when both classes contain a
finite member: `classRamseyNumber₂ C₀ C₁ ≤ N` if and only if
`(⊤ : SimpleGraph (Fin N)).IsClassRamsey₂ C₀ C₁`. -/
theorem classRamseyNumber₂_le_iff_of_finite {C₀ C₁ : GraphClass}
    (h₀ : ∃ (W₀ : Type) (_ : Finite W₀) (H₀ : SimpleGraph W₀), C₀ H₀)
    (h₁ : ∃ (W₁ : Type) (_ : Finite W₁) (H₁ : SimpleGraph W₁), C₁ H₁) {N : ℕ} :
    classRamseyNumber₂ C₀ C₁ ≤ N ↔ (⊤ : SimpleGraph (Fin N)).IsClassRamsey₂ C₀ C₁ := by
  refine ⟨fun hle ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  exact (isContained_top_iff.mpr ⟨Fin.castLEEmb hle⟩).isClassRamsey₂
    (isClassRamsey₂_top_classRamseyNumber₂_of_finite h₀ h₁)

/-- Graph-complement threshold characterization of `SimpleGraph.classRamseyNumber₂`: when `C₀`
and `C₁` each contain a finite member, `classRamseyNumber₂ C₀ C₁ ≤ N` if and only if every graph
`G` on `Fin N` class-contains `C₀` or has a complement `Gᶜ` class-containing `C₁`. -/
theorem classRamseyNumber₂_le_iff_forall_of_finite {C₀ C₁ : GraphClass}
    (h₀ : ∃ (W₀ : Type) (_ : Finite W₀) (H₀ : SimpleGraph W₀), C₀ H₀)
    (h₁ : ∃ (W₁ : Type) (_ : Finite W₁) (H₁ : SimpleGraph W₁), C₁ H₁) {N : ℕ} :
    classRamseyNumber₂ C₀ C₁ ≤ N ↔
      ∀ G : SimpleGraph (Fin N), ClassContains C₀ G ∨ ClassContains C₁ Gᶜ :=
  (classRamseyNumber₂_le_iff_of_finite h₀ h₁).trans
    isClassRamsey₂_top_iff_classContains_or_compl

/-- Any simple graph `G` on a finite vertex type `V` with
`classRamseyNumber₂ C₀ C₁ ≤ Nat.card V` either class-contains `C₀` or has a complement `Gᶜ`
class-containing `C₁`, provided `C₀` and `C₁` each have a finite member. -/
theorem classContains_or_compl_of_classRamseyNumber₂_le {C₀ C₁ : GraphClass}
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (h₀ : ∃ (W₀ : Type) (_ : Finite W₀) (H₀ : SimpleGraph W₀), C₀ H₀)
    (h₁ : ∃ (W₁ : Type) (_ : Finite W₁) (H₁ : SimpleGraph W₁), C₁ H₁)
    (hN : classRamseyNumber₂ C₀ C₁ ≤ Nat.card V) :
    ClassContains C₀ G ∨ ClassContains C₁ Gᶜ := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card] at hN
  have htop : (⊤ : SimpleGraph (Fin (Fintype.card V))).IsClassRamsey₂ C₀ C₁ :=
    (classRamseyNumber₂_le_iff_of_finite h₀ h₁).mp hN
  have htopV : (⊤ : SimpleGraph V).IsClassRamsey₂ C₀ C₁ :=
    (Iso.completeGraph (Fintype.equivFin V)).isClassRamsey₂_iff.mpr htop
  exact isClassRamsey₂_top_iff_classContains_or_compl.mp htopV G

/-- Graph-class Ramsey lower-bound principle: if `C₀` and `C₁` each contain a finite member and a
finite graph `G` on `V` avoids `C₀` while its complement `Gᶜ` avoids `C₁`, then
`Nat.card V < classRamseyNumber₂ C₀ C₁`. -/
theorem lt_classRamseyNumber₂_of_avoid {C₀ C₁ : GraphClass} {V : Type*} [Finite V]
    {G : SimpleGraph V}
    (h₀ : ∃ (W₀ : Type) (_ : Finite W₀) (H₀ : SimpleGraph W₀), C₀ H₀)
    (h₁ : ∃ (W₁ : Type) (_ : Finite W₁) (H₁ : SimpleGraph W₁), C₁ H₁)
    (hG₀ : ¬ ClassContains C₀ G) (hG₁ : ¬ ClassContains C₁ Gᶜ) :
    Nat.card V < classRamseyNumber₂ C₀ C₁ := by
  by_contra! hle
  exact (classContains_or_compl_of_classRamseyNumber₂_le h₀ h₁ hle).elim hG₀ hG₁

/-- Symmetry of `SimpleGraph.classRamseyNumber₂`. -/
theorem classRamseyNumber₂_comm (C₀ C₁ : GraphClass) :
    classRamseyNumber₂ C₀ C₁ = classRamseyNumber₂ C₁ C₀ := by
  rw [classRamseyNumber₂_def, classRamseyNumber₂_def]
  congr 1
  ext N
  exact ⟨IsClassRamsey₂.symm, IsClassRamsey₂.symm⟩

/-- Antitonicity of `SimpleGraph.classRamseyNumber₂` under graph-class inclusion: if `C₀.Subset D₀`,
`C₁.Subset D₁`, and `C₀, C₁` each contain a finite member, then
`classRamseyNumber₂ D₀ D₁ ≤ classRamseyNumber₂ C₀ C₁`. -/
theorem classRamseyNumber₂_mono {C₀ D₀ C₁ D₁ : GraphClass}
    (h₀ : C₀.Subset D₀) (h₁ : C₁.Subset D₁)
    (hfin₀ : ∃ (W₀ : Type) (_ : Finite W₀) (H₀ : SimpleGraph W₀), C₀ H₀)
    (hfin₁ : ∃ (W₁ : Type) (_ : Finite W₁) (H₁ : SimpleGraph W₁), C₁ H₁) :
    classRamseyNumber₂ D₀ D₁ ≤ classRamseyNumber₂ C₀ C₁ :=
  Nat.sInf_le ((isClassRamsey₂_top_classRamseyNumber₂_of_finite hfin₀ hfin₁).mono_target h₀ h₁)

/-- Upper bound by ordinary graph Ramsey numbers: for any finite representatives `H₀` in `C₀` and
`H₁` in `C₁`, `classRamseyNumber₂ C₀ C₁ ≤ edgeRamseyNumber₂ H₀ H₁`. -/
theorem classRamseyNumber₂_le_edgeRamseyNumber₂ {C₀ C₁ : GraphClass}
    {W₀ W₁ : Type} [Finite W₀] [Finite W₁]
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (hC₀ : C₀ H₀) (hC₁ : C₁ H₁) :
    classRamseyNumber₂ C₀ C₁ ≤ edgeRamseyNumber₂ H₀ H₁ :=
  (classRamseyNumber₂_le_iff_of_finite ⟨W₀, ‹_›, H₀, hC₀⟩ ⟨W₁, ‹_›, H₁, hC₁⟩).mpr
    (isClassRamsey₂_of_isEdgeRamsey₂ hC₀ hC₁ (isEdgeRamsey₂_top_edgeRamseyNumber₂ H₀ H₁))

/-- On singleton isomorphism classes, `SimpleGraph.classRamseyNumber₂` coincides with
`SimpleGraph.edgeRamseyNumber₂`. -/
theorem classRamseyNumber₂_singletonGraphClass {W₀ W₁ : Type}
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    classRamseyNumber₂ (singletonGraphClass H₀) (singletonGraphClass H₁) =
      edgeRamseyNumber₂ H₀ H₁ := by
  rw [classRamseyNumber₂_def, edgeRamseyNumber₂_def]
  congr 1
  ext N
  exact isClassRamsey₂_singletonGraphClass_iff

end ClassRamseyNumbers

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Witness evaluation of `SimpleGraph.classRamseyNumber₂` on singleton classes:
`classRamseyNumber₂ (singletonGraphClass (pathGraph 3)) (singletonGraphClass (pathGraph 3)) = 3`. -/
theorem classRamseyNumber₂_singletonGraphClass_pathGraph_three :
    classRamseyNumber₂ (singletonGraphClass (pathGraph 3))
      (singletonGraphClass (pathGraph 3)) = 3 :=
  (classRamseyNumber₂_singletonGraphClass (pathGraph 3) (pathGraph 3)).trans
    edgeRamseyNumber₂_pathGraph_three_three

private lemma top_fin_three_isContained_of_adj {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) : (⊤ : SimpleGraph (Fin 3)) ⊑ G := by
  let f : Fin 3 → V := fun i ↦ if i = 0 then x else if i = 1 then y else z
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, fun a b hab ↦ ?_⟩⟩
  · fin_cases a <;> fin_cases b <;> dsimp [f]
    exacts [absurd rfl hab, hxy, hxz, hxy.symm, absurd rfl hab, hyz, hxz.symm, hyz.symm,
      absurd rfl hab]
  · fin_cases a <;> fin_cases b <;> dsimp [f] at hab
    exacts [rfl, absurd hab hxy.ne, absurd hab hxz.ne, absurd hab.symm hxy.ne, rfl,
      absurd hab hyz.ne, absurd hab.symm hxz.ne, absurd hab.symm hyz.ne, rfl]

private lemma matching_two_isContained_of_adj {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hcd : G.Adj c d) : cliqueUnion (fun _ : Fin 2 ↦ 2) ⊑ G := by
  let f : Fin 2 → V := fun i ↦ if i = 0 then a else c
  let g : Fin 2 → V := fun i ↦ if i = 0 then b else d
  refine cliqueUnion_two_isContained_iff.mpr ⟨f, g, fun i j h ↦ ?_, fun i j h ↦ ?_,
    fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> dsimp [f] at h
    exacts [rfl, absurd h hac, absurd h.symm hac, rfl]
  · fin_cases i <;> fin_cases j <;> dsimp [g] at h
    exacts [rfl, absurd h hbd, absurd h.symm hbd, rfl]
  · fin_cases i <;> fin_cases j <;> dsimp [f, g]; exacts [hab.ne, had, hbc.symm, hcd.ne]
  · fin_cases i <;> dsimp [f, g]; exacts [hab, hcd]

private lemma fin_four_triangle_or_matching_or_compl_triangle_aux (G : SimpleGraph (Fin 4))
    {u v a b : Fin 4} (huv : G.Adj u v) (hua : u ≠ a) (hub : u ≠ b)
    (hva : v ≠ a) (hvb : v ≠ b) (hab_ne : a ≠ b) :
    (⊤ : SimpleGraph (Fin 3)) ⊑ G ∨
      cliqueUnion (fun _ : Fin 2 ↦ 2) ⊑ G ∨ (⊤ : SimpleGraph (Fin 3)) ⊑ Gᶜ := by
  classical
  by_cases hab : G.Adj a b
  · exact Or.inr (Or.inl (matching_two_isContained_of_adj hua hub hva hvb huv hab))
  · let compl_tri (x : Fin 4) (hxa : x ≠ a) (hxb : x ≠ b) (hxna : ¬ G.Adj x a)
        (hxnb : ¬ G.Adj x b) : (⊤ : SimpleGraph (Fin 3)) ⊑ Gᶜ :=
      top_fin_three_isContained_of_adj ((G.compl_adj x a).mpr ⟨hxa, hxna⟩)
        ((G.compl_adj a b).mpr ⟨hab_ne, hab⟩) ((G.compl_adj x b).mpr ⟨hxb, hxnb⟩)
    by_cases hau : G.Adj u a
    · by_cases hav : G.Adj v a
      · exact Or.inl (top_fin_three_isContained_of_adj huv hav hau)
      · by_cases hbv : G.Adj v b
        · exact Or.inr (Or.inl (matching_two_isContained_of_adj huv.ne hub hva.symm hab_ne
            hau hbv))
        · exact Or.inr (Or.inr (compl_tri v hva hvb hav hbv))
    · by_cases hbu : G.Adj u b
      · by_cases hbv : G.Adj v b
        · exact Or.inl (top_fin_three_isContained_of_adj huv hbv hbu)
        · by_cases hav : G.Adj v a
          · exact Or.inr (Or.inl (matching_two_isContained_of_adj huv.ne hua hvb.symm hab_ne.symm
              hbu hav))
          · exact Or.inr (Or.inr (compl_tri v hva hvb hav hbv))
      · exact Or.inr (Or.inr (compl_tri u hua hub hau hbu))

private lemma fin_four_triangle_or_matching_or_compl_triangle (G : SimpleGraph (Fin 4)) :
    (⊤ : SimpleGraph (Fin 3)) ⊑ G ∨
      cliqueUnion (fun _ : Fin 2 ↦ 2) ⊑ G ∨ (⊤ : SimpleGraph (Fin 3)) ⊑ Gᶜ := by
  classical
  by_cases hedge : ∃ u v : Fin 4, G.Adj u v
  · obtain ⟨u, v, huv⟩ := hedge
    have hS_card : (Finset.univ \ {u, v} : Finset (Fin 4)).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair huv.ne]
    obtain ⟨a, b, hab_ne, hSab⟩ := Finset.card_eq_two.mp hS_card
    have ha_not : a ∉ ({u, v} : Finset (Fin 4)) :=
      (Finset.mem_sdiff.mp (hSab ▸ Finset.mem_insert_self a {b})).2
    have hb_not : b ∉ ({u, v} : Finset (Fin 4)) :=
      (Finset.mem_sdiff.mp (hSab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at ha_not hb_not
    exact fin_four_triangle_or_matching_or_compl_triangle_aux G huv
      ha_not.1.symm hb_not.1.symm ha_not.2.symm hb_not.2.symm hab_ne
  · push Not at hedge
    exact Or.inr (Or.inr (top_fin_three_isContained_of_adj
      ((G.compl_adj 0 1).mpr ⟨by decide, hedge 0 1⟩)
      ((G.compl_adj 1 2).mpr ⟨by decide, hedge 1 2⟩)
      ((G.compl_adj 0 2).mpr ⟨by decide, hedge 0 2⟩)))

private lemma not_top_fin_three_isContained_of_not_adj {H : SimpleGraph (Fin 3)} {a b : Fin 3}
    (hab : a ≠ b) (hnot : ¬ H.Adj a b) : ¬ (⊤ : SimpleGraph (Fin 3)) ⊑ H := by
  rintro ⟨f⟩
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩
  obtain ⟨x, hx⟩ := hbij.2 a
  obtain ⟨y, hy⟩ := hbij.2 b
  have hxy : x ≠ y := fun h ↦ hab (hx.symm.trans ((congrArg f h).trans hy))
  exact hnot (hx ▸ hy ▸ f.toHom.map_adj hxy)

private def finFiveCycle : SimpleGraph (Fin 5) where
  Adj u v := (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun x h ↦ by rcases h with h | h <;> fin_cases x <;> exact absurd h (by decide)⟩

private instance instDecidableRelFinFiveCycleAdj : DecidableRel finFiveCycle.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val))

private lemma not_top_fin_three_isContained_fin_five {H : SimpleGraph (Fin 5)}
    (htri : ∀ a b c : Fin 5, H.Adj a b → H.Adj b c → H.Adj a c → False) :
    ¬ (⊤ : SimpleGraph (Fin 3)) ⊑ H := by
  rintro ⟨f⟩
  exact htri (f 0) (f 1) (f 2) (f.toHom.map_adj (by decide))
    (f.toHom.map_adj (by decide)) (f.toHom.map_adj (by decide))

/-- Proper graph-class separation witness: letting `C₀` be the union of the isomorphism classes
of $K_3$ and $2 K_2$, and `C₁` be the isomorphism class of $K_3$, we have
`classRamseyNumber₂ C₀ C₁ = 4`, strictly below both
`classRamseyNumber₂ (singletonGraphClass (2 K₂)) (singletonGraphClass K₃) = 5` and
`classRamseyNumber₂ (singletonGraphClass K₃) (singletonGraphClass K₃) ≥ 6`. -/
theorem exists_nontrivial_classRamsey_separation_witness :
    let K₃ : SimpleGraph (Fin 3) := ⊤
    let M₂ : SimpleGraph (Σ _ : Fin 2, Fin 2) := cliqueUnion (fun _ : Fin 2 ↦ 2)
    let C₀ : GraphClass := (singletonGraphClass K₃).union (singletonGraphClass M₂)
    let C₁ : GraphClass := singletonGraphClass K₃
    Nontrivial (Fin 4) ∧
      classRamseyNumber₂ C₀ C₁ = 4 ∧
      classRamseyNumber₂ C₀ C₁ <
        classRamseyNumber₂ (singletonGraphClass M₂) (singletonGraphClass K₃) ∧
      classRamseyNumber₂ C₀ C₁ <
        classRamseyNumber₂ (singletonGraphClass K₃) (singletonGraphClass K₃) := by
  intro K₃ M₂ C₀ C₁
  have hfin₀ : ∃ (W₀ : Type) (_ : Finite W₀) (H₀ : SimpleGraph W₀), C₀ H₀ :=
    ⟨Fin 3, inferInstance, K₃, (GraphClass.union_apply _ _ K₃).mpr (Or.inl ⟨Iso.refl⟩)⟩
  have hfin₁ : ∃ (W₁ : Type) (_ : Finite W₁) (H₁ : SimpleGraph W₁), C₁ H₁ :=
    ⟨Fin 3, inferInstance, K₃, ⟨Iso.refl⟩⟩
  have hval : classRamseyNumber₂ C₀ C₁ = 4 := by
    apply le_antisymm
    · rw [classRamseyNumber₂_le_iff_forall_of_finite hfin₀ hfin₁]
      intro G
      dsimp only [C₀, C₁]
      simp only [classContains_union_iff, classContains_singletonGraphClass_iff]
      rcases fin_four_triangle_or_matching_or_compl_triangle G with hK | hM | hKc
      exacts [Or.inl (Or.inl hK), Or.inl (Or.inr hM), Or.inr hKc]
    · have hP₀ : ¬ ClassContains C₀ (pathGraph 3) := by
        dsimp only [C₀]
        simp only [classContains_union_iff, classContains_singletonGraphClass_iff]
        rintro (hK | hM)
        · exact not_top_fin_three_isContained_of_not_adj (a := 0) (b := 2)
            (by decide) (by decide) hK
        · obtain ⟨c⟩ := hM
          have hle := Fintype.card_le_of_injective c c.injective
          simp [Fintype.card_sigma] at hle
      have hP₁ : ¬ ClassContains C₁ (pathGraph 3)ᶜ := by
        rw [classContains_singletonGraphClass_iff]
        exact not_top_fin_three_isContained_of_not_adj (a := 0) (b := 1)
          (by decide) (fun h ↦ h.2 (by decide))
      have hlt := lt_classRamseyNumber₂_of_avoid hfin₀ hfin₁ hP₀ hP₁
      rw [Nat.card_fin] at hlt
      omega
  have hM₂ : classRamseyNumber₂ (singletonGraphClass M₂) (singletonGraphClass K₃) = 5 := by
    rw [classRamseyNumber₂_singletonGraphClass]
    simpa only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] using
      edgeRamseyNumber₂_cliqueUnion_two_top (l := 2) (n := 3) (by decide) (by decide)
  have hK₃ : 5 < classRamseyNumber₂ (singletonGraphClass K₃) (singletonGraphClass K₃) := by
    rw [classRamseyNumber₂_singletonGraphClass]
    have hlt := lt_edgeRamseyNumber₂_of_avoid (G := finFiveCycle)
      (not_top_fin_three_isContained_fin_five fun a b c ↦ by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> decide)
      (not_top_fin_three_isContained_fin_five fun a b c ↦ by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> decide)
    simpa using hlt
  refine ⟨inferInstance, hval, ?_, ?_⟩ <;> omega

end Witnesses

end SimpleGraph
