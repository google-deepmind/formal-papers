module

public import PaperLib.Combinatorics.StructuralDecomposition.Modular

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Closed Twins, Critical Cliques, and Modification Homogeneity

This module develops closed twins (`PaperLib.SimpleGraph.AreClosedTwins`), critical cliques
(`PaperLib.SimpleGraph.IsCriticalClique`), symmetric-difference edge modifications
(`PaperLib.SimpleGraph.symmDiffEdges`), and the Bessy–Paul–Perez critical-clique modification
homogeneity theorem on `SimpleGraph` under standard Lean axioms:

1. **Closed twins and critical cliques**: equivalence relation `AreClosedTwins`, quotient setoid
   `areClosedTwinsSetoid`, critical cliques `IsCriticalClique`, modular partition
   `isModularPartition_criticalCliques`, and finite fiberwise cardinality decomposition
   `card_eq_sum_card_criticalCliques`.
2. **Symmetric-difference edge modifications**: `symmDiffEdges`, `IsEdgeSet`, `IsCompletionSet`,
   `IsDeletionSet`, and preservation of unaffected closed twins
   `AreClosedTwins.of_symmDiffEdges_notMem`.
3. **Critical-clique modification homogeneity**: the Bessy–Paul–Perez homogeneity theorems
   `exists_min_homogeneous_edgeSet`, `exists_min_homogeneous_completionSet`, and
   `exists_min_homogeneous_deletionSet`, together with twin preservation
   `AreClosedTwins.symmDiffEdges_of_homogeneous`.

## Main definitions

* `PaperLib.SimpleGraph.AreClosedTwins`, `PaperLib.SimpleGraph.areClosedTwinsSetoid`,
  `PaperLib.SimpleGraph.IsCriticalClique`
* `PaperLib.SimpleGraph.symmDiffEdges`, `PaperLib.SimpleGraph.IsEdgeSet`,
  `PaperLib.SimpleGraph.IsCompletionSet`, `PaperLib.SimpleGraph.IsDeletionSet`

## Main results

* `PaperLib.SimpleGraph.isCriticalClique_iff_exists_eq_twinClass`,
  `PaperLib.SimpleGraph.isModularPartition_criticalCliques`,
  `PaperLib.SimpleGraph.card_eq_sum_card_criticalCliques`
* `PaperLib.SimpleGraph.exists_min_homogeneous_edgeSet`,
  `PaperLib.SimpleGraph.exists_min_homogeneous_completionSet`,
  `PaperLib.SimpleGraph.exists_min_homogeneous_deletionSet`
* `PaperLib.SimpleGraph.AreClosedTwins.symmDiffEdges_of_homogeneous`,
  `PaperLib.SimpleGraph.AreClosedTwins.of_symmDiffEdges_notMem`

## References

* F. Protti, M. D. da Silva, and J. L. Szwarcfiter, *Applying modular decomposition to
  parameterized cluster editing problems*, Theory Comput. Syst. **44** (2009), 91–104,
  `doi:10.1007/s00224-007-9032-7`.
* S. Bessy, C. Paul, and A. Perez, *Polynomial kernels for 3-leaf power graph modification
  problems*, Discrete Appl. Math. **158** (2010), 1732–1744, `doi:10.1016/j.dam.2010.07.002`.
* Maël Dumas, Anthony Perez, Ioan Todinca, *A cubic vertex-kernel for Trivially Perfect
  Editing*, arXiv:2105.08549 (2022) (source licensed under CC BY 4.0).
-/

public section

open Function SimpleGraph

universe u

namespace PaperLib.SimpleGraph

/-! ### 1. Closed twins and critical cliques -/

section ClosedTwins
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Two vertices `u` and `v` of `G` are *closed twins* if their closed neighborhoods coincide. -/
def AreClosedTwins (G : SimpleGraph V) (u v : V) : Prop :=
  insert u (G.neighborSet u) = insert v (G.neighborSet v)

/-- Characterization of `AreClosedTwins` by equality of closed neighborhoods. -/
theorem areClosedTwins_iff {u v : V} :
    AreClosedTwins G u v ↔ insert u (G.neighborSet u) = insert v (G.neighborSet v) := Iff.rfl

/-- Pointwise characterization of `AreClosedTwins`. -/
theorem areClosedTwins_iff_forall {u v : V} :
    AreClosedTwins G u v ↔ ∀ w : V, (w = u ∨ G.Adj u w) ↔ (w = v ∨ G.Adj v w) := by
  simp only [areClosedTwins_iff, Set.ext_iff, Set.mem_insert_iff, mem_neighborSet]

/-- Characterization of `AreClosedTwins` via equality or adjacency plus external agreement. -/
theorem areClosedTwins_iff_eq_or_adj_forall {u v : V} : AreClosedTwins G u v ↔
    u = v ∨ (G.Adj u v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)) := by
  rw [areClosedTwins_iff_forall]; refine ⟨fun h ↦ ?_, fun h w ↦ ?_⟩
  · by_cases huv : u = v; · exact .inl huv
    exact .inr ⟨((h v).mpr (.inl rfl)).resolve_left (Ne.symm huv),
      fun w hwu hwv ↦ by simpa [hwu, hwv] using h w⟩
  · rcases h with rfl | ⟨hadj, h⟩; · exact Iff.rfl
    by_cases hwu : w = u; · subst hwu; simp [hadj.symm]
    by_cases hwv : w = v; · subst hwv; simp [hadj]
    simp [hwu, hwv, h w hwu hwv]

/-- Open-neighborhood difference characterization of `AreClosedTwins`. -/
theorem areClosedTwins_iff_eq_or_adj {u v : V} : AreClosedTwins G u v ↔
    u = v ∨ (G.Adj u v ∧ G.neighborSet u \ {v} = G.neighborSet v \ {u}) := by
  rw [areClosedTwins_iff_eq_or_adj_forall]; refine or_congr_right (and_congr_right fun _ ↦ ?_)
  simp only [Set.ext_iff, Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff]
  refine ⟨fun h w ↦ ?_, fun h w hwu hwv ↦ by simpa [hwu, hwv] using h w⟩
  by_cases hwu : w = u; · subst hwu; simp
  by_cases hwv : w = v; · subst hwv; simp
  simp [hwu, hwv, h w hwu hwv]

/-- Reflexivity of `AreClosedTwins`. -/
@[refl] theorem AreClosedTwins.refl (G : SimpleGraph V) (u : V) : AreClosedTwins G u u := by
  rw [areClosedTwins_iff]

/-- Symmetry of `AreClosedTwins`. -/
@[symm] theorem AreClosedTwins.symm {u v : V} (h : AreClosedTwins G u v) :
    AreClosedTwins G v u := Eq.symm h

/-- Transitivity of `AreClosedTwins`. -/
@[trans] theorem AreClosedTwins.trans {u v w : V} (h₁ : AreClosedTwins G u v)
    (h₂ : AreClosedTwins G v w) : AreClosedTwins G u w := Eq.trans h₁ h₂

/-- `AreClosedTwins G` is an equivalence relation on `V`. -/
theorem AreClosedTwins.equivalence (G : SimpleGraph V) : Equivalence (AreClosedTwins G) :=
  ⟨AreClosedTwins.refl G, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The `Setoid V` induced by `AreClosedTwins G`. -/
@[expose] def areClosedTwinsSetoid (G : SimpleGraph V) : Setoid V :=
  ⟨AreClosedTwins G, AreClosedTwins.equivalence G⟩

/-- Distinct closed twins are adjacent. -/
theorem AreClosedTwins.adj_of_ne {u v : V} (h : AreClosedTwins G u v) (hne : u ≠ v) : G.Adj u v :=
  (areClosedTwins_iff_eq_or_adj_forall.mp h).elim (fun heq ↦ (hne heq).elim) (·.1)

/-- Closed twins have identical adjacency to every vertex outside `{u, v}`. -/
theorem AreClosedTwins.adj_iff {u v : V} (h : AreClosedTwins G u v) {w : V} (hwu : w ≠ u)
    (hwv : w ≠ v) : G.Adj u w ↔ G.Adj v w :=
  (areClosedTwins_iff_eq_or_adj_forall.mp h).elim (fun heq ↦ heq ▸ Iff.rfl) (·.2 w hwu hwv)

/-- The closed-twin equivalence class of `u` is a clique in `G`. -/
theorem AreClosedTwins.isClique_setOf (G : SimpleGraph V) (u : V) :
    G.IsClique {v : V | AreClosedTwins G u v} :=
  fun _ hx _ hy hne ↦ (hx.symm.trans hy).adj_of_ne hne

/-- The closed-twin equivalence class of `u` is a module of `G`. -/
theorem AreClosedTwins.isModule_setOf (G : SimpleGraph V) (u : V) :
    G.IsModule {v : V | AreClosedTwins G u v} := fun x hx a b ha hb ↦ by
  rw [G.adj_comm x a, G.adj_comm x b]
  exact (ha.symm.trans hb).adj_iff (by rintro rfl; exact hx ha) (by rintro rfl; exact hx hb)

/-- Every quotient class of `areClosedTwinsSetoid G` is a clique of `G`. -/
theorem AreClosedTwins.isClique_class (G : SimpleGraph V) (c : Quotient (areClosedTwinsSetoid G)) :
    G.IsClique {v : V | Quotient.mk (areClosedTwinsSetoid G) v = c} :=
  fun _ hx _ hy hne ↦ (Quotient.exact (hx.trans hy.symm)).adj_of_ne hne

/-- Every quotient class of `areClosedTwinsSetoid G` is a module of `G`. -/
theorem AreClosedTwins.isModule_class (G : SimpleGraph V) (c : Quotient (areClosedTwinsSetoid G)) :
    G.IsModule {v : V | Quotient.mk (areClosedTwinsSetoid G) v = c} := by
  refine Quotient.inductionOn c fun u ↦ ?_; convert AreClosedTwins.isModule_setOf G u using 1
  ext v; simp only [Set.mem_ofPred_eq]; rw [Quotient.eq (r := areClosedTwinsSetoid G)]
  exact ⟨AreClosedTwins.symm, AreClosedTwins.symm⟩

/-- Decidability of `AreClosedTwins`. -/
instance instDecidableRelAreClosedTwins [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (AreClosedTwins G) :=
  fun _ _ ↦ decidable_of_iff' _ areClosedTwins_iff_forall

/-- Decidable equality on the closed-twin quotient. -/
instance instDecidableEqQuotientAreClosedTwins [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableEq (Quotient (areClosedTwinsSetoid G)) :=
  @Quotient.decidableEq _ (areClosedTwinsSetoid G) (instDecidableRelAreClosedTwins G)

/-- Finiteness of the closed-twin quotient. -/
instance instFintypeQuotientAreClosedTwins [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Fintype (Quotient (areClosedTwinsSetoid G)) :=
  @Quotient.fintype _ _ (areClosedTwinsSetoid G) (instDecidableRelAreClosedTwins G)

/-- Graph isomorphisms preserve and reflect `AreClosedTwins`. -/
theorem Iso.areClosedTwins_iff (e : G ≃g H) {u v : V} :
    AreClosedTwins H (e u) (e v) ↔ AreClosedTwins G u v := by
  simp only [areClosedTwins_iff_forall]; refine ⟨fun h w ↦ ?_, fun h w ↦ ?_⟩
  · simpa only [e.injective.eq_iff, e.map_adj_iff] using h (e w)
  · obtain ⟨w₀, rfl⟩ := e.surjective w; simpa only [e.injective.eq_iff, e.map_adj_iff] using h w₀

/-- Closed twins inside a module `M` of `G` are closed twins in `G`. -/
theorem AreClosedTwins.of_induce_isModule {M : Set V} (hM : G.IsModule M) {u v : M}
    (huv : AreClosedTwins (G.induce M) u v) : AreClosedTwins G u.val v.val := by
  rw [areClosedTwins_iff_eq_or_adj_forall]
  by_cases hne : u.val = v.val
  · exact .inl hne
  · have hne' : u ≠ v := fun h ↦ hne (congrArg Subtype.val h)
    refine .inr ⟨huv.adj_of_ne hne', fun w hwu hwv ↦ ?_⟩
    by_cases hwM : w ∈ M
    · exact huv.adj_iff (w := ⟨w, hwM⟩) (fun h ↦ hwu (congrArg Subtype.val h))
        (fun h ↦ hwv (congrArg Subtype.val h))
    · exact hM.adj_iff_left hwM u.property v.property

end ClosedTwins

section CriticalCliques
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A subset `K : Set V` is a *critical clique* of `G` if it is an inclusion-maximal nonempty
clique module of `G`. -/
def IsCriticalClique (G : SimpleGraph V) (K : Set V) : Prop :=
  K.Nonempty ∧ G.IsClique K ∧ G.IsModule K ∧
    ∀ K' : Set V, K ⊆ K' → G.IsClique K' → G.IsModule K' → K' = K

/-- Logical characterization of `IsCriticalClique`. -/
theorem isCriticalClique_iff {K : Set V} : IsCriticalClique G K ↔
    K.Nonempty ∧ G.IsClique K ∧ G.IsModule K ∧
      ∀ K' : Set V, K ⊆ K' → G.IsClique K' → G.IsModule K' → K' = K := Iff.rfl

/-- Every critical clique is nonempty. -/
theorem IsCriticalClique.nonempty {K : Set V} (hK : IsCriticalClique G K) : K.Nonempty := hK.1

/-- Every critical clique is a clique. -/
theorem IsCriticalClique.isClique {K : Set V} (hK : IsCriticalClique G K) : G.IsClique K := hK.2.1

/-- Every critical clique is a module. -/
theorem IsCriticalClique.isModule {K : Set V} (hK : IsCriticalClique G K) : G.IsModule K :=
  hK.2.2.1

/-- Maximality of a critical clique among clique modules. -/
theorem IsCriticalClique.eq_of_subset {K K' : Set V} (hK : IsCriticalClique G K) (hsub : K ⊆ K')
    (hcl : G.IsClique K') (hmod : G.IsModule K') : K' = K := hK.2.2.2 K' hsub hcl hmod

private lemma areClosedTwins_of_isClique_isModule {K : Set V} (hcl : G.IsClique K)
    (hmod : G.IsModule K) {u v : V} (hu : u ∈ K) (hv : v ∈ K) : AreClosedTwins G u v := by
  rw [areClosedTwins_iff_eq_or_adj_forall]; by_cases huv : u = v; · exact .inl huv
  refine .inr ⟨hcl hu hv huv, fun w hwu hwv ↦ ?_⟩
  by_cases hwK : w ∈ K; · simp [hcl hu hwK hwu.symm, hcl hv hwK hwv.symm]
  exact hmod.adj_iff_left hwK hu hv

/-- A subset `K` is a critical clique of `G` iff it is the closed-twin equivalence class of some
vertex `u`. -/
theorem isCriticalClique_iff_exists_eq_twinClass {K : Set V} :
    IsCriticalClique G K ↔ ∃ u : V, K = {v : V | AreClosedTwins G u v} := by
  refine ⟨fun hK ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hK.nonempty; exact ⟨u, (hK.eq_of_subset
      (fun _ hv ↦ areClosedTwins_of_isClique_isModule hK.isClique hK.isModule hu hv)
      (AreClosedTwins.isClique_setOf G u) (AreClosedTwins.isModule_setOf G u)).symm⟩
  · subst hu; exact ⟨⟨u, AreClosedTwins.refl G u⟩, AreClosedTwins.isClique_setOf G u,
      AreClosedTwins.isModule_setOf G u, fun K' hsub hcl hmod ↦ Set.Subset.antisymm (fun _ hv ↦
        areClosedTwins_of_isClique_isModule hcl hmod (hsub (AreClosedTwins.refl G u)) hv) hsub⟩

/-- Quotient-class characterization of `IsCriticalClique`. -/
theorem isCriticalClique_iff_exists_eq_quotientClass {K : Set V} :
    IsCriticalClique G K ↔ ∃ c : Quotient (areClosedTwinsSetoid G),
      K = {v : V | Quotient.mk (areClosedTwinsSetoid G) v = c} := by
  rw [isCriticalClique_iff_exists_eq_twinClass]; constructor
  · rintro ⟨u, hu⟩; refine ⟨Quotient.mk _ u, ?_⟩; rw [hu]; ext v; simp only [Set.mem_ofPred_eq]
    rw [eq_comm, Quotient.eq (r := areClosedTwinsSetoid G)]; rfl
  · rintro ⟨c, rfl⟩; refine Quotient.inductionOn c fun u ↦ ⟨u, ?_⟩; ext v
    simp only [Set.mem_ofPred_eq]; rw [Quotient.eq (r := areClosedTwinsSetoid G)]
    exact ⟨AreClosedTwins.symm, AreClosedTwins.symm⟩

/-- The quotient classes of `areClosedTwinsSetoid G` form a modular partition of `G`. -/
theorem isModularPartition_criticalCliques (G : SimpleGraph V) : G.IsModularPartition
    (fun c : Quotient (areClosedTwinsSetoid G) ↦ {v | Quotient.mk _ v = c}) :=
  ⟨fun c ↦ Quotient.inductionOn c fun u ↦ ⟨u, rfl⟩,
    fun _ _ hcd ↦ Set.disjoint_left.mpr fun _ hvc hvd ↦ hcd (hvc.symm.trans hvd),
    Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.mpr ⟨Quotient.mk _ v, rfl⟩,
    AreClosedTwins.isModule_class G⟩

/-- Any two vertices in a critical clique are closed twins. -/
theorem IsCriticalClique.areClosedTwins_of_mem {K : Set V} (hK : IsCriticalClique G K)
    {u v : V} (hu : u ∈ K) (hv : v ∈ K) : AreClosedTwins G u v :=
  areClosedTwins_of_isClique_isModule hK.isClique hK.isModule hu hv

/-- Two critical cliques sharing a vertex coincide. -/
theorem IsCriticalClique.eq_of_mem {K₁ K₂ : Set V} (h₁ : IsCriticalClique G K₁)
    (h₂ : IsCriticalClique G K₂) {v : V} (hv₁ : v ∈ K₁) (hv₂ : v ∈ K₂) : K₁ = K₂ := by
  obtain ⟨c₁, rfl⟩ := isCriticalClique_iff_exists_eq_quotientClass.mp h₁
  obtain ⟨c₂, rfl⟩ := isCriticalClique_iff_exists_eq_quotientClass.mp h₂
  have hc : c₁ = c₂ := hv₁.symm.trans hv₂; subst hc; rfl

/-- Distinct critical cliques are disjoint. -/
theorem IsCriticalClique.disjoint_of_ne {K₁ K₂ : Set V} (h₁ : IsCriticalClique G K₁)
    (h₂ : IsCriticalClique G K₂) (hne : K₁ ≠ K₂) : Disjoint K₁ K₂ :=
  Set.disjoint_left.mpr fun _ hv₁ hv₂ ↦ hne (h₁.eq_of_mem h₂ hv₁ hv₂)

/-- Every vertex belongs to a critical clique. -/
theorem exists_isCriticalClique_mem (G : SimpleGraph V) (u : V) :
    ∃ K : Set V, IsCriticalClique G K ∧ u ∈ K :=
  ⟨{v | AreClosedTwins G u v}, isCriticalClique_iff_exists_eq_twinClass.mpr ⟨u, rfl⟩,
    AreClosedTwins.refl G u⟩

/-- Two vertices are closed twins iff they belong to a common critical clique. -/
theorem areClosedTwins_iff_exists_isCriticalClique {u v : V} :
    AreClosedTwins G u v ↔ ∃ K : Set V, IsCriticalClique G K ∧ u ∈ K ∧ v ∈ K :=
  ⟨fun h ↦ ⟨{w | AreClosedTwins G u w}, isCriticalClique_iff_exists_eq_twinClass.mpr ⟨u, rfl⟩,
      AreClosedTwins.refl G u, h⟩, fun ⟨_, hK, hu, hv⟩ ↦ hK.areClosedTwins_of_mem hu hv⟩

/-- Graph isomorphisms preserve and reflect critical cliques. -/
theorem Iso.isCriticalClique_image_iff (e : G ≃g H) {K : Set V} :
    IsCriticalClique H (e '' K) ↔ IsCriticalClique G K := by
  simp only [isCriticalClique_iff_exists_eq_twinClass]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨e.symm w, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨e u, ?_⟩⟩
  · ext v; have hm : e v ∈ e '' K ↔ e v ∈ {z | AreClosedTwins H w z} := by rw [hw]
    simp only [e.injective.mem_set_image, Set.mem_ofPred_eq] at hm ⊢
    rw [← Iso.areClosedTwins_iff e, e.apply_symm_apply]; exact hm
  · rw [hu]; ext z; obtain ⟨v, rfl⟩ := e.surjective z
    simp only [e.injective.mem_set_image, Set.mem_ofPred_eq, Iso.areClosedTwins_iff e]

/-- Finite-cardinality partition identity over critical-clique quotient classes. -/
theorem card_eq_sum_card_criticalCliques [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Fintype.card V = ∑ c : Quotient (areClosedTwinsSetoid G),
      (Finset.univ.filter fun v : V ↦ Quotient.mk (areClosedTwinsSetoid G) v = c).card := by
  rw [← Finset.card_univ]; exact Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
    (t := Finset.univ) (f := Quotient.mk (areClosedTwinsSetoid G)) fun _ _ ↦ Finset.mem_univ _

end CriticalCliques

/-! ### 2. Edge modification and critical-clique homogeneity ([BPP10]) -/

section EdgeModification
variable {V : Type*}

/-- Symmetric-difference edge modification `symmDiffEdges G F` of `G` by `F : Set (Sym2 V)`. -/
def symmDiffEdges (G : SimpleGraph V) (F : Set (Sym2 V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((G.Adj u v ∧ s(u, v) ∉ F) ∨ (¬ G.Adj u v ∧ s(u, v) ∈ F))
  symm.symm _ _ h := ⟨h.1.symm, by simpa only [G.adj_comm, Sym2.eq_swap] using h.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Adjacency characterization in `symmDiffEdges G F`. -/
theorem symmDiffEdges_adj {G : SimpleGraph V} {F : Set (Sym2 V)} {u v : V} :
    (symmDiffEdges G F).Adj u v ↔
      u ≠ v ∧ ((G.Adj u v ∧ s(u, v) ∉ F) ∨ (¬ G.Adj u v ∧ s(u, v) ∈ F)) := Iff.rfl

/-- Off-diagonal adjacency characterization in `symmDiffEdges G F`. -/
theorem symmDiffEdges_adj_of_ne {G : SimpleGraph V} {F : Set (Sym2 V)} {u v : V} (hne : u ≠ v) :
    (symmDiffEdges G F).Adj u v ↔ ¬ (G.Adj u v ↔ s(u, v) ∈ F) := by
  rw [symmDiffEdges_adj, and_iff_right hne]; tauto

/-- Modifying by the empty edge set leaves `G` unchanged. -/
@[simp] theorem symmDiffEdges_empty (G : SimpleGraph V) : symmDiffEdges G ∅ = G := by
  ext u v; by_cases huv : u = v <;> simp [symmDiffEdges_adj, huv]

/-- Symmetric-difference modification by `F` is an involution. -/
@[simp] theorem symmDiffEdges_symmDiffEdges (G : SimpleGraph V) (F : Set (Sym2 V)) :
    symmDiffEdges (symmDiffEdges G F) F = G := by
  ext u v; by_cases huv : u = v; · subst huv; simp
  rw [symmDiffEdges_adj_of_ne huv, symmDiffEdges_adj_of_ne huv]; tauto

/-- Edge-set formula for `symmDiffEdges G F`. -/
theorem edgeSet_symmDiffEdges (G : SimpleGraph V) (F : Set (Sym2 V)) :
    (symmDiffEdges G F).edgeSet = symmDiff G.edgeSet (F \ Sym2.diagSet) := by
  ext e; induction e using Sym2.ind with | _ u v =>
  by_cases huv : u = v; · subst huv; simp [Set.mem_symmDiff]
  simp only [Set.mem_symmDiff, Set.mem_sdiff, Sym2.mem_diagSet, Sym2.mk_isDiag_iff,
    mem_edgeSet, symmDiffEdges_adj_of_ne huv, huv, not_false_eq_true, and_true]; tauto

/-- When `F` is disjoint from `G.edgeSet`, `symmDiffEdges G F = G ⊔ fromEdgeSet F`. -/
theorem symmDiffEdges_eq_sup_fromEdgeSet {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hdisj : Disjoint F G.edgeSet) : symmDiffEdges G F = G ⊔ fromEdgeSet F := by
  ext u v; by_cases huv : u = v; · subst huv; simp
  have hm : s(u, v) ∈ F → ¬ G.Adj u v := fun hf h ↦ Set.disjoint_left.mp hdisj hf h
  simp only [symmDiffEdges_adj, sup_adj, fromEdgeSet_adj, huv, ne_eq, not_false_eq_true, true_and]
  tauto

/-- When `F ⊆ G.edgeSet`, `symmDiffEdges G F = G \ fromEdgeSet F`. -/
theorem symmDiffEdges_eq_sdiff_fromEdgeSet {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hsub : F ⊆ G.edgeSet) : symmDiffEdges G F = G \ fromEdgeSet F := by
  ext u v; by_cases huv : u = v; · subst huv; simp
  have hm : s(u, v) ∈ F → G.Adj u v := fun hf ↦ hsub hf
  simp only [symmDiffEdges_adj, sdiff_adj, fromEdgeSet_adj, huv, ne_eq, not_false_eq_true,
    true_and, and_true]; tauto

/-- Closed twins in `symmDiffEdges G F` that are incident to no pair in `F` are closed twins in
`G`. -/
theorem AreClosedTwins.of_symmDiffEdges_notMem {G : SimpleGraph V} {F : Set (Sym2 V)} {u v : V}
    (huv : AreClosedTwins (symmDiffEdges G F) u v) (hu : ∀ e ∈ F, u ∉ e) (hv : ∀ e ∈ F, v ∉ e) :
    AreClosedTwins G u v := by
  rw [areClosedTwins_iff_forall] at huv ⊢
  intro w
  have huw : s(u, w) ∉ F := fun h ↦ hu _ h (Sym2.mem_mk_left u w)
  have hvw : s(v, w) ∉ F := fun h ↦ hv _ h (Sym2.mem_mk_left v w)
  have hadj_u : (symmDiffEdges G F).Adj u w ↔ G.Adj u w := by
    by_cases hne : u = w <;> simp [symmDiffEdges_adj, hne, huw]
  have hadj_v : (symmDiffEdges G F).Adj v w ↔ G.Adj v w := by
    by_cases hne : v = w <;> simp [symmDiffEdges_adj, hne, hvw]
  simpa only [hadj_u, hadj_v] using huv w

/-- Decidability of adjacency in `symmDiffEdges G F`. -/
instance instDecidableRelSymmDiffEdgesAdj (G : SimpleGraph V) (F : Set (Sym2 V))
    [DecidableEq V] [DecidableRel G.Adj] [DecidablePred (· ∈ F)] :
    DecidableRel (symmDiffEdges G F).Adj := fun _ _ ↦ decidable_of_iff' _ symmDiffEdges_adj

/-- A finite set `F : Finset (Sym2 V)` is a valid *edge set* if no pair in `F` is diagonal. -/
def IsEdgeSet (F : Finset (Sym2 V)) : Prop := ∀ e ∈ F, ¬ e.IsDiag

/-- Logical characterization of `IsEdgeSet`. -/
theorem isEdgeSet_iff {F : Finset (Sym2 V)} :
    IsEdgeSet F ↔ ∀ e ∈ F, ¬ e.IsDiag := Iff.rfl

/-- The empty finset is a valid edge set. -/
@[simp] theorem isEdgeSet_empty : IsEdgeSet (∅ : Finset (Sym2 V)) := by simp [isEdgeSet_iff]

/-- Decidability of `IsEdgeSet`. -/
instance instDecidableIsEdgeSet [DecidableEq V] (F : Finset (Sym2 V)) :
    Decidable (IsEdgeSet F) := decidable_of_iff' _ isEdgeSet_iff

/-- A finite set `F` is a valid *edge completion set* for `G` if `IsEdgeSet F` and `F` is
disjoint from `G.edgeSet`. -/
def IsCompletionSet (G : SimpleGraph V) (F : Finset (Sym2 V)) : Prop :=
  IsEdgeSet F ∧ Disjoint (F : Set (Sym2 V)) G.edgeSet

/-- Logical characterization of `IsCompletionSet`. -/
theorem isCompletionSet_iff {G : SimpleGraph V} {F : Finset (Sym2 V)} :
    IsCompletionSet G F ↔ IsEdgeSet F ∧ Disjoint (F : Set (Sym2 V)) G.edgeSet := Iff.rfl

/-- The empty finset is a completion set for `G`. -/
@[simp] theorem isCompletionSet_empty (G : SimpleGraph V) : IsCompletionSet G ∅ := by
  simp [IsCompletionSet]

/-- Every completion set is a valid edge set. -/
theorem IsCompletionSet.isEdgeSet {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (h : IsCompletionSet G F) : IsEdgeSet F := h.1

/-- Disjointness of a completion set from `G.edgeSet`. -/
theorem IsCompletionSet.disjoint {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (h : IsCompletionSet G F) : Disjoint (F : Set (Sym2 V)) G.edgeSet := h.2

/-- Decidability of `IsCompletionSet`. -/
instance instDecidableIsCompletionSet [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) : Decidable (IsCompletionSet G F) :=
  decidable_of_iff' (IsEdgeSet F ∧ ∀ e ∈ F, e ∉ G.edgeSet) <| by
    simp [isCompletionSet_iff, Set.disjoint_left]

/-- A finite set `F` is a valid *edge deletion set* for `G` if `IsEdgeSet F` and
`(F : Set (Sym2 V)) ⊆ G.edgeSet`. -/
def IsDeletionSet (G : SimpleGraph V) (F : Finset (Sym2 V)) : Prop :=
  IsEdgeSet F ∧ (F : Set (Sym2 V)) ⊆ G.edgeSet

/-- Logical characterization of `IsDeletionSet`. -/
theorem isDeletionSet_iff {G : SimpleGraph V} {F : Finset (Sym2 V)} :
    IsDeletionSet G F ↔ IsEdgeSet F ∧ (F : Set (Sym2 V)) ⊆ G.edgeSet := Iff.rfl

/-- The empty finset is a deletion set for `G`. -/
@[simp] theorem isDeletionSet_empty (G : SimpleGraph V) : IsDeletionSet G ∅ := by
  simp [IsDeletionSet]

/-- Every deletion set is a valid edge set. -/
theorem IsDeletionSet.isEdgeSet {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (h : IsDeletionSet G F) : IsEdgeSet F := h.1

/-- Inclusion of a deletion set in `G.edgeSet`. -/
theorem IsDeletionSet.subset {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (h : IsDeletionSet G F) : (F : Set (Sym2 V)) ⊆ G.edgeSet := h.2

/-- Subset characterization of `IsDeletionSet`. -/
theorem isDeletionSet_iff_subset_edgeSet {G : SimpleGraph V} {F : Finset (Sym2 V)} :
    IsDeletionSet G F ↔ (F : Set (Sym2 V)) ⊆ G.edgeSet :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ he ↦ G.not_isDiag_of_mem_edgeSet (h he), h⟩⟩

/-- Decidability of `IsDeletionSet`. -/
instance instDecidableIsDeletionSet [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) : Decidable (IsDeletionSet G F) :=
  decidable_of_iff' (IsEdgeSet F ∧ ∀ e ∈ F, e ∈ G.edgeSet) <| by
    simp [isDeletionSet_iff, Set.subset_def]

end EdgeModification

section Homogeneity

private def IsHomogOnClass {V : Type*} (G : SimpleGraph V) (F : Finset (Sym2 V))
    (c : Quotient (areClosedTwinsSetoid G)) : Prop :=
  let K : Set V := {v | Quotient.mk (areClosedTwinsSetoid G) v = c}
  (∀ u ∈ K, ∀ v ∈ K, s(u, v) ∉ F) ∧ (∀ u ∈ K, ∀ v ∈ K, ∀ w ∉ K, s(u, w) ∈ F ↔ s(v, w) ∈ F)

private noncomputable def homogStepF {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (F : Finset (Sym2 V)) (c : Quotient (areClosedTwinsSetoid G)) (u₀ : V) : Finset (Sym2 V) := by
  classical
  let K : Set V := {v | Quotient.mk (areClosedTwinsSetoid G) v = c}
  exact (F.filter fun e ↦ ∀ v ∈ e, v ∉ K) ∪ ((Finset.univ.filter (· ∈ K)) ×ˢ
    (Finset.univ.filter fun w ↦ w ∉ K ∧ s(u₀, w) ∈ F)).image fun p ↦ s(p.1, p.2)

private lemma mem_homogStepF {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (F : Finset (Sym2 V)) (c : Quotient (areClosedTwinsSetoid G)) (u₀ a b : V) :
    s(a, b) ∈ homogStepF G F c u₀ ↔
      (Quotient.mk _ a ≠ c ∧ Quotient.mk _ b ≠ c ∧ s(a, b) ∈ F) ∨
      (Quotient.mk _ a = c ∧ Quotient.mk _ b ≠ c ∧ s(u₀, b) ∈ F) ∨
      (Quotient.mk _ b = c ∧ Quotient.mk _ a ≠ c ∧ s(u₀, a) ∈ F) := by
  classical
  simp only [homogStepF, Finset.mem_union, Finset.mem_filter, Sym2.ball, Finset.mem_image,
    Finset.mem_product, Finset.mem_univ, true_and, Set.mem_ofPred_eq]; constructor
  · rintro (⟨hab, ha, hb⟩ | ⟨⟨v, w⟩, ⟨hvK, hwK, huw⟩, heq⟩); · exact .inl ⟨ha, hb, hab⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inr (.inl ⟨hvK, hwK, huw⟩), .inr (.inr ⟨hvK, hwK, huw⟩)]
  · rintro (⟨ha, hb, hab⟩ | ⟨ha, hb, hu₀b⟩ | ⟨hb, ha, hu₀a⟩)
    exacts [.inl ⟨hab, ha, hb⟩, .inr ⟨(a, b), ⟨ha, hb, hu₀b⟩, rfl⟩,
      .inr ⟨(b, a), ⟨hb, ha, hu₀a⟩, Sym2.eq_swap⟩]

private def induceInsertSdiffIso {V : Type*} (H : SimpleGraph V) (S₁ S₂ : Set V) {v : V}
    (hv1 : v ∉ S₁) (hS2 : S₂ = insert v S₁) :
    (H.induce S₂).induce ({(⟨v, hS2 ▸ Set.mem_insert v S₁⟩ : S₂)}ᶜ : Set S₂) ≃g H.induce S₁ where
  toFun x := ⟨x.val.val, (by simpa [hS2] using x.val.property : x.val.val = v ∨
      x.val.val ∈ S₁).resolve_left
    fun hxv ↦ x.property (Subtype.ext hxv)⟩
  invFun x := ⟨⟨x.val, hS2 ▸ Set.mem_insert_of_mem v x.property⟩, fun h ↦ by
    have h1 : x.val = v := congrArg Subtype.val h; exact hv1 (h1 ▸ x.property)⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_rel_iff' := Iff.rfl

private lemma homogStepF_card_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (F : Finset (Sym2 V)) (c : Quotient (areClosedTwinsSetoid G)) (u₀ : V) (crossN : V → Finset V)
    (hcrossN : ∀ u w, w ∈ crossN u ↔ s(u, w) ∈ F ∧ Quotient.mk (areClosedTwinsSetoid G) w ≠ c)
    (hmin : ∀ v : V, Quotient.mk (areClosedTwinsSetoid G) v = c →
      (crossN u₀).card ≤ (crossN v).card) : (homogStepF G F c u₀).card ≤ F.card := by
  classical
  let K : Set V := {v | Quotient.mk (areClosedTwinsSetoid G) v = c}
  let Kfin := Finset.univ.filter (· ∈ K); let F_out := F.filter fun e ↦ ∀ v ∈ e, v ∉ K
  let F_cross := Kfin.biUnion fun v ↦ (crossN v).image fun w ↦ s(v, w)
  have hdisj : Disjoint F_out F_cross := Finset.disjoint_left.mpr fun e ho hc ↦ by
    obtain ⟨v, hv, hev⟩ := Finset.mem_biUnion.mp hc; obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hev
    exact (Finset.mem_filter.mp ho).2 v (Sym2.mem_mk_left v w) (Finset.mem_filter.mp hv).2
  have hcross_card : F_cross.card = ∑ v ∈ Kfin, (crossN v).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun v _ ↦ Finset.card_image_of_injective _ fun w₁ w₂ heq ↦
        (Sym2.eq_iff.mp heq).elim (·.2) fun h ↦ h.2.trans h.1
    · intro v₁ _ v₂ hv₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro e he₁ he₂; obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨w₂, _, heq⟩ := Finset.mem_image.mp he₂
      rcases Sym2.eq_iff.mp heq with ⟨hv, _⟩ | ⟨hv₂w, _⟩
      exacts [hne hv.symm, ((hcrossN v₁ w₁).mp hw₁).2 (hv₂w ▸ (Finset.mem_filter.mp hv₂).2)]
  have hsub : homogStepF G F c u₀ ⊆ F_out ∪ (Kfin ×ˢ crossN u₀).image fun p ↦ s(p.1, p.2) := by
    intro e he; simp only [homogStepF, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_product, Finset.mem_univ, true_and] at he
    rcases he with ⟨heF, heK⟩ | ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩
    exacts [Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heF, heK⟩),
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩, (hcrossN u₀ p.2).mpr ⟨hp3, hp2⟩⟩, rfl⟩)]
  calc (homogStepF G F c u₀).card
      ≤ (F_out ∪ (Kfin ×ˢ crossN u₀).image fun p ↦ s(p.1, p.2)).card := Finset.card_le_card hsub
    _ ≤ F_out.card + F_cross.card := (Finset.card_union_le _ _).trans (Nat.add_le_add_left
        (((Finset.card_image_le).trans_eq (Finset.card_product Kfin (crossN u₀))).trans (by
          rw [← smul_eq_mul, ← Finset.sum_const]
          exact (Finset.sum_le_sum fun v hv ↦ hmin v (Finset.mem_filter.mp hv).2).trans_eq
            hcross_card.symm)) _)
    _ ≤ F.card := (Finset.card_union_of_disjoint hdisj).symm ▸
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ F) fun e he ↦ by
          obtain ⟨v, _, hev⟩ := Finset.mem_biUnion.mp he
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hev; exact ((hcrossN v w).mp hw).1)

private lemma homogStepF_preserves_P {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : ∀ {W : Type u}, SimpleGraph W → Prop)
    (hP_iso : ∀ {W₁ W₂ : Type u} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂},
      (H₁ ≃g H₂) → P H₁ → P H₂)
    (hP_hered : ∀ {W : Type u} {H : SimpleGraph W} (S : Set W), P H → P (H.induce S))
    (hP_twin : ∀ {W : Type u} {H : SimpleGraph W} {u v : W},
      AreClosedTwins H u v → u ≠ v → P (H.induce ({v}ᶜ : Set W)) → P H)
    (c : Quotient (areClosedTwinsSetoid G)) (F : Finset (Sym2 V)) (u₀ : V)
    (hu₀K : Quotient.mk (areClosedTwinsSetoid G) u₀ = c) (hF_P : P (symmDiffEdges G F)) :
    P (symmDiffEdges G (homogStepF G F c u₀)) := by
  classical
  let K : Set V := {v | Quotient.mk (areClosedTwinsSetoid G) v = c}
  let Kfin := Finset.univ.filter (· ∈ K)
  have hKfin : ∀ z, z ∈ Kfin ↔ z ∈ K := fun _ ↦ by simp [Kfin]
  let F' := homogStepF G F c u₀; let H := symmDiffEdges G F; let H' := symmDiffEdges G F'
  let S₀ : Set V := insert u₀ Kᶜ
  have hS₀_iso : H'.induce S₀ ≃g H.induce S₀ :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩; by_cases hxy : x = y; · simp [hxy]
        have hmem : s(x, y) ∈ (F' : Set (Sym2 V)) ↔ s(x, y) ∈ (F : Set (Sym2 V)) := by
          simp only [SetLike.mem_coe, F', mem_homogStepF]
          rcases hx with rfl | hxK <;> rcases hy with rfl | hyK
          · exact (hxy rfl).elim
          · have hy' : Quotient.mk _ y ≠ c := hyK; simp [hu₀K, hy']
          · have hx' : Quotient.mk _ x ≠ c := hxK; simp [hu₀K, hx', Sym2.eq_swap]
          · have hx' : Quotient.mk _ x ≠ c := hxK; have hy' : Quotient.mk _ y ≠ c := hyK
            simp [hx', hy']
        rw [induce_adj, induce_adj]; simp [H', H, symmDiffEdges_adj, hmem] }
  have hstep : ∀ T : Finset V, (T : Set V) ⊆ K \ {u₀} → P (H'.induce (S₀ ∪ (T : Set V))) := by
    intro T; induction T using Finset.induction_on with
    | empty =>
      intro _; have heq : S₀ ∪ ((∅ : Finset V) : Set V) = S₀ := by simp
      rw [heq]; exact hP_iso hS₀_iso.symm (hP_hered S₀ hF_P)
    | @insert v T hvT ih =>
      intro hsub
      have hvK : Quotient.mk _ v = c := (hsub (Finset.mem_coe.mpr (Finset.mem_insert_self v T))).1
      have hvu₀ : v ≠ u₀ := (hsub (Finset.mem_coe.mpr (Finset.mem_insert_self v T))).2
      let S₁ : Set V := S₀ ∪ (T : Set V); let S₂ : Set V := S₀ ∪ ((insert v T : Finset V) : Set V)
      have hvS₁ : v ∉ S₁ := by
        rintro ((rfl | hvKc) | hvTmem); exacts [hvu₀ rfl, hvKc hvK, hvT (Finset.mem_coe.mp hvTmem)]
      have hS₂_eq : S₂ = insert v S₁ := by ext z; simp [S₂, S₁, Set.mem_union]
      have htwin : AreClosedTwins (H'.induce S₂) ⟨u₀, .inl (.inl rfl)⟩
          ⟨v, hS₂_eq ▸ Set.mem_insert v S₁⟩ := by
        rw [areClosedTwins_iff_eq_or_adj_forall]; refine .inr ⟨?_, fun z hzu₀ hzv ↦ ?_⟩
        · have hnF' : s(u₀, v) ∉ (F' : Set (Sym2 V)) := by
            rw [SetLike.mem_coe]; simp [F', mem_homogStepF, hu₀K, hvK]
          exact (symmDiffEdges_adj_of_ne hvu₀.symm).mpr
            (by simp [(Quotient.exact (hu₀K.trans hvK.symm)).adj_of_ne hvu₀.symm, hnF'])
        · have hzu₀' : z.val ≠ u₀ := fun h ↦ hzu₀ (Subtype.ext h)
          have hzv' : z.val ≠ v := fun h ↦ hzv (Subtype.ext h)
          have hF'_iff : s(u₀, z.val) ∈ (F' : Set (Sym2 V)) ↔
              s(v, z.val) ∈ (F' : Set (Sym2 V)) := by
            simp only [SetLike.mem_coe, F', mem_homogStepF, hu₀K, hvK]
            by_cases hzK : Quotient.mk (areClosedTwinsSetoid G) z.val = c <;> simp [hzK]
          simp only [induce_adj, H', symmDiffEdges_adj_of_ne hzu₀'.symm,
            symmDiffEdges_adj_of_ne hzv'.symm,
            (Quotient.exact (hu₀K.trans hvK.symm)).adj_iff hzu₀' hzv', hF'_iff]
      exact hP_twin htwin (fun h ↦ hvu₀.symm (congrArg Subtype.val h))
        (hP_iso (induceInsertSdiffIso H' S₁ S₂ hvS₁ hS₂_eq).symm
          (ih (Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert v T)) hsub)))
  have hall : S₀ ∪ ((Kfin.erase u₀ : Finset V) : Set V) = Set.univ := by
    ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_compl_iff, Finset.mem_coe,
      Finset.mem_erase, hKfin, Set.mem_univ, iff_true, S₀]
    by_cases hzK : z ∈ K
    · by_cases hzu : z = u₀; exacts [.inl (.inl hzu), .inr ⟨hzu, hzK⟩]
    · exact .inl (.inr hzK)
  exact hP_iso (induceUnivIso H') (hall ▸ hstep (Kfin.erase u₀) fun z hz ↦ by
    simp only [Finset.mem_coe, Finset.mem_erase, hKfin] at hz; exact ⟨hz.2, hz.1⟩)

private lemma homogenize_single_class {V : Type u} [Finite V] (G : SimpleGraph V)
    (P : ∀ {W : Type u}, SimpleGraph W → Prop)
    (hP_iso : ∀ {W₁ W₂ : Type u} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂},
      (H₁ ≃g H₂) → P H₁ → P H₂)
    (hP_hered : ∀ {W : Type u} {H : SimpleGraph W} (S : Set W), P H → P (H.induce S))
    (hP_twin : ∀ {W : Type u} {H : SimpleGraph W} {u v : W},
      AreClosedTwins H u v → u ≠ v → P (H.induce ({v}ᶜ : Set W)) → P H)
    (mode : Finset (Sym2 V) → Prop) (hmode_edge : ∀ {F}, mode F → IsEdgeSet F)
    (hmode_sub : ∀ {F₁ F₂ : Finset (Sym2 V)}, mode F₁ → IsEdgeSet F₂ →
      (∀ e ∈ F₂, e ∈ F₁ ∨ ∃ e' ∈ F₁, (e ∈ G.edgeSet ↔ e' ∈ G.edgeSet)) → mode F₂)
    (D : Finset (Quotient (areClosedTwinsSetoid G))) (c : Quotient (areClosedTwinsSetoid G))
    (F : Finset (Sym2 V)) (hF_mode : mode F) (hF_P : P (symmDiffEdges G F))
    (hF_hom : ∀ d ∈ D, IsHomogOnClass G F d) :
    ∃ F' : Finset (Sym2 V), mode F' ∧ P (symmDiffEdges G F') ∧ F'.card ≤ F.card ∧
      IsHomogOnClass G F' c ∧ ∀ d ∈ D, IsHomogOnClass G F' d := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let K : Set V := {v | Quotient.mk (areClosedTwinsSetoid G) v = c}
  let Kfin := Finset.univ.filter (· ∈ K)
  have hKne : Kfin.Nonempty := by
    obtain ⟨v, hv⟩ := (isModularPartition_criticalCliques G).nonempty c
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  let crossN (u : V) : Finset V := Finset.univ.filter fun w ↦ s(u, w) ∈ F ∧ w ∉ K
  obtain ⟨u₀, hu₀Kfin, hu₀min⟩ := Finset.exists_min_image Kfin (fun u ↦ (crossN u).card) hKne
  have hu₀K : Quotient.mk (areClosedTwinsSetoid G) u₀ = c := (Finset.mem_filter.mp hu₀Kfin).2
  let F' := homogStepF G F c u₀
  have hF'_edge : IsEdgeSet F' := fun e he ↦ by
    simp only [F', homogStepF, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_product, Finset.mem_univ, true_and] at he
    rcases he with ⟨heF, _⟩ | ⟨⟨v, w⟩, ⟨hvK, hwK, _⟩, rfl⟩
    exacts [hmode_edge hF_mode e heF, fun hdiag ↦ hwK (hdiag ▸ hvK)]
  have hF'_mode : mode F' := hmode_sub hF_mode hF'_edge fun e he ↦ by
    simp only [F', homogStepF, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_product, Finset.mem_univ, true_and] at he
    rcases he with ⟨heF, _⟩ | ⟨⟨v, w⟩, ⟨hvK, hwK, huw⟩, rfl⟩
    exacts [.inl heF, .inr ⟨s(u₀, w), huw, (Quotient.exact (hvK.trans hu₀K.symm)).adj_iff
      (fun h ↦ hwK (h ▸ hvK)) (fun h ↦ hwK (h ▸ hu₀K))⟩]
  have hhom_c : IsHomogOnClass G F' c := ⟨fun u hu v hv ↦ by
    have hu' : Quotient.mk _ u = c := hu; have hv' : Quotient.mk _ v = c := hv
    simp [F', mem_homogStepF, hu', hv'], fun u hu v hv w hw ↦ by
      have hu' : Quotient.mk _ u = c := hu; have hv' : Quotient.mk _ v = c := hv
      have hw' : Quotient.mk _ w ≠ c := hw; simp [F', mem_homogStepF, hu', hv', hw']⟩
  refine ⟨F', hF'_mode, homogStepF_preserves_P G P hP_iso hP_hered hP_twin c F u₀ hu₀K hF_P,
    homogStepF_card_le G F c u₀ crossN (fun u w ↦ by simp [crossN, K])
      (fun v hv ↦ hu₀min v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)), hhom_c, fun d hd ↦ ?_⟩
  by_cases hdc : d = c; · subst hdc; exact hhom_c
  obtain ⟨h_in, h_out⟩ := hF_hom d hd; let Kd : Set V := {v | Quotient.mk _ v = d}
  have hdisj : Disjoint Kd K := (isModularPartition_criticalCliques G).disjoint hdc
  refine ⟨fun u hu v hv ↦ ?_, fun u hu v hv w hw ↦ ?_⟩
  · have huK : Quotient.mk _ u ≠ c := Set.disjoint_left.mp hdisj hu
    have hvK : Quotient.mk _ v ≠ c := Set.disjoint_left.mp hdisj hv
    simp [F', mem_homogStepF, huK, hvK, h_in u hu v hv]
  · have huK : Quotient.mk _ u ≠ c := Set.disjoint_left.mp hdisj hu
    have hvK : Quotient.mk _ v ≠ c := Set.disjoint_left.mp hdisj hv
    by_cases hwK : Quotient.mk (areClosedTwinsSetoid G) w = c
    · have hu₀Kd : u₀ ∉ Kd := Set.disjoint_right.mp hdisj hu₀K
      simp [F', mem_homogStepF, huK, hvK, hwK, Sym2.eq_swap (a := u₀) (b := u),
        Sym2.eq_swap (a := u₀) (b := v), h_out u hu v hv u₀ hu₀Kd]
    · simp [F', mem_homogStepF, huK, hvK, hwK, h_out u hu v hv w hw]

private lemma exists_min_homogeneous_of_mode {V : Type u} [Finite V] (G : SimpleGraph V) (k : ℕ)
    (P : ∀ {W : Type u}, SimpleGraph W → Prop)
    (hP_iso : ∀ {W₁ W₂ : Type u} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂},
      (H₁ ≃g H₂) → P H₁ → P H₂)
    (hP_hered : ∀ {W : Type u} {H : SimpleGraph W} (S : Set W), P H → P (H.induce S))
    (hP_twin : ∀ {W : Type u} {H : SimpleGraph W} {u v : W},
      AreClosedTwins H u v → u ≠ v → P (H.induce ({v}ᶜ : Set W)) → P H)
    (mode : Finset (Sym2 V) → Prop) (hmode_edge : ∀ {F}, mode F → IsEdgeSet F)
    (hmode_sub : ∀ {F₁ F₂ : Finset (Sym2 V)}, mode F₁ → IsEdgeSet F₂ →
      (∀ e ∈ F₂, e ∈ F₁ ∨ ∃ e' ∈ F₁, (e ∈ G.edgeSet ↔ e' ∈ G.edgeSet)) → mode F₂)
    (hex : ∃ F : Finset (Sym2 V), mode F ∧ F.card ≤ k ∧ P (symmDiffEdges G F)) :
    ∃ F : Finset (Sym2 V), mode F ∧ F.card ≤ k ∧ P (symmDiffEdges G F) ∧
      (∀ F' : Finset (Sym2 V), mode F' → P (symmDiffEdges G F') → F.card ≤ F'.card) ∧
      ∀ u₁ u₂ v₁ v₂ : V, AreClosedTwins G u₁ u₂ → AreClosedTwins G v₁ v₂ →
        (AreClosedTwins G u₁ v₁ → s(u₁, v₁) ∉ F) ∧
        (¬ AreClosedTwins G u₁ v₁ → (s(u₁, v₁) ∈ F ↔ s(u₂, v₂) ∈ F)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S_sizes : ℕ → Prop := fun n ↦
    ∃ F : Finset (Sym2 V), mode F ∧ F.card = n ∧ P (symmDiffEdges G F)
  obtain ⟨F₀, hF₀_mode, hF₀_le, hF₀_P⟩ := hex
  have hS_ne : ∃ n, S_sizes n := ⟨F₀.card, F₀, hF₀_mode, rfl, hF₀_P⟩
  let m := Nat.find hS_ne
  obtain ⟨F_min, hFmin_mode, hFmin_card, hFmin_P⟩ := Nat.find_spec hS_ne
  have hmin_prop : ∀ F' : Finset (Sym2 V), mode F' → P (symmDiffEdges G F') → m ≤ F'.card :=
    fun F' h1 h2 ↦ Nat.find_min' hS_ne ⟨F', h1, rfl, h2⟩
  have hhom_set : ∀ D : Finset (Quotient (areClosedTwinsSetoid G)), ∃ F : Finset (Sym2 V),
      mode F ∧ P (symmDiffEdges G F) ∧ F.card ≤ m ∧ ∀ d ∈ D, IsHomogOnClass G F d := by
    intro D; induction D using Finset.induction_on with
    | empty =>
      exact ⟨F_min, hFmin_mode, hFmin_P, hFmin_card.le, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | @insert c D _ ih =>
      obtain ⟨F₁, hF₁_mode, hF₁_P, hF₁_card, hF₁_hom⟩ := ih
      obtain ⟨F₂, hF₂_mode, hF₂_P, hF₂_card, hF₂_c, hF₂_D⟩ := homogenize_single_class G P hP_iso
        hP_hered hP_twin mode hmode_edge hmode_sub D c F₁ hF₁_mode hF₁_P hF₁_hom
      exact ⟨F₂, hF₂_mode, hF₂_P, hF₂_card.trans hF₁_card,
        fun d hd ↦ (Finset.mem_insert.mp hd).elim (fun h ↦ h ▸ hF₂_c) (hF₂_D d)⟩
  obtain ⟨F, hF_mode, hF_P, hF_le, hF_hom⟩ := hhom_set Finset.univ
  refine ⟨F, hF_mode, hF_le.trans ((Nat.find_min' hS_ne ⟨F₀, hF₀_mode, rfl, hF₀_P⟩).trans hF₀_le),
    hF_P, fun F' h1 h2 ↦ (le_antisymm hF_le (hmin_prop F hF_mode hF_P)) ▸ hmin_prop F' h1 h2,
    fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
  let c₁ := Quotient.mk (areClosedTwinsSetoid G) u₁
  let c₂ := Quotient.mk (areClosedTwinsSetoid G) v₁
  have hc₁ := hF_hom c₁ (Finset.mem_univ c₁); have hc₂ := hF_hom c₂ (Finset.mem_univ c₂)
  have hu₂ : Quotient.mk (areClosedTwinsSetoid G) u₂ = c₁ := (Quotient.sound hu).symm
  have hv₂ : Quotient.mk (areClosedTwinsSetoid G) v₂ = c₂ := (Quotient.sound hv).symm
  refine ⟨fun huv₁ ↦ hc₁.1 u₁ rfl v₁ (Quotient.sound huv₁).symm, fun hnuv₁ ↦ ?_⟩
  have hne_c : c₁ ≠ c₂ := fun h ↦ hnuv₁ (Quotient.exact h)
  have hu₂_not : Quotient.mk (areClosedTwinsSetoid G) u₂ ≠ c₂ := by rw [hu₂]; exact hne_c
  exact (hc₁.2 u₁ rfl u₂ hu₂ v₁ hne_c.symm).trans
    (by simpa only [Sym2.eq_swap] using hc₂.2 v₁ rfl v₂ hv₂ u₂ hu₂_not)

/-- **Critical-Clique Homogeneity Theorem (Edge Editing, Bessy–Paul–Perez 2010)**: for any
isomorphism-closed hereditary graph property `P` closed under closed-twin addition, if `G` admits
an edition of size `≤ k` into `P`, it admits a minimum-cardinality edition of size `≤ k` into `P`
that respects every pair of critical cliques of `G`. -/
theorem exists_min_homogeneous_edgeSet {V : Type u} [Finite V] (G : SimpleGraph V) (k : ℕ)
    (P : ∀ {W : Type u}, SimpleGraph W → Prop)
    (hP_iso : ∀ {W₁ W₂ : Type u} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂},
      (H₁ ≃g H₂) → P H₁ → P H₂)
    (hP_hered : ∀ {W : Type u} {H : SimpleGraph W} (S : Set W), P H → P (H.induce S))
    (hP_twin : ∀ {W : Type u} {H : SimpleGraph W} {u v : W},
      AreClosedTwins H u v → u ≠ v → P (H.induce ({v}ᶜ : Set W)) → P H)
    (hex : ∃ F : Finset (Sym2 V), IsEdgeSet F ∧ F.card ≤ k ∧ P (symmDiffEdges G F)) :
    ∃ F : Finset (Sym2 V), IsEdgeSet F ∧ F.card ≤ k ∧ P (symmDiffEdges G F) ∧
      (∀ F' : Finset (Sym2 V), IsEdgeSet F' → P (symmDiffEdges G F') → F.card ≤ F'.card) ∧
      ∀ u₁ u₂ v₁ v₂ : V, AreClosedTwins G u₁ u₂ → AreClosedTwins G v₁ v₂ →
        (AreClosedTwins G u₁ v₁ → s(u₁, v₁) ∉ F) ∧
        (¬ AreClosedTwins G u₁ v₁ → (s(u₁, v₁) ∈ F ↔ s(u₂, v₂) ∈ F)) :=
  exists_min_homogeneous_of_mode G k P hP_iso hP_hered hP_twin IsEdgeSet id (fun _ h2 _ ↦ h2) hex

/-- **Critical-Clique Homogeneity Theorem (Edge Completion, Bessy–Paul–Perez 2010)**. -/
theorem exists_min_homogeneous_completionSet {V : Type u} [Finite V] (G : SimpleGraph V) (k : ℕ)
    (P : ∀ {W : Type u}, SimpleGraph W → Prop)
    (hP_iso : ∀ {W₁ W₂ : Type u} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂},
      (H₁ ≃g H₂) → P H₁ → P H₂)
    (hP_hered : ∀ {W : Type u} {H : SimpleGraph W} (S : Set W), P H → P (H.induce S))
    (hP_twin : ∀ {W : Type u} {H : SimpleGraph W} {u v : W},
      AreClosedTwins H u v → u ≠ v → P (H.induce ({v}ᶜ : Set W)) → P H)
    (hex : ∃ F : Finset (Sym2 V), IsCompletionSet G F ∧ F.card ≤ k ∧ P (symmDiffEdges G F)) :
    ∃ F : Finset (Sym2 V), IsCompletionSet G F ∧ F.card ≤ k ∧ P (symmDiffEdges G F) ∧
      (∀ F' : Finset (Sym2 V), IsCompletionSet G F' → P (symmDiffEdges G F') →
        F.card ≤ F'.card) ∧
      ∀ u₁ u₂ v₁ v₂ : V, AreClosedTwins G u₁ u₂ → AreClosedTwins G v₁ v₂ →
        (AreClosedTwins G u₁ v₁ → s(u₁, v₁) ∉ F) ∧
        (¬ AreClosedTwins G u₁ v₁ → (s(u₁, v₁) ∈ F ↔ s(u₂, v₂) ∈ F)) :=
  exists_min_homogeneous_of_mode G k P hP_iso hP_hered hP_twin (IsCompletionSet G) (·.1)
    (fun {F₁ F₂} h₁ h₂ hrel ↦ ⟨h₂, Set.disjoint_left.mpr fun e he ↦ by
      rcases hrel e (Finset.mem_coe.mp he) with he₁ | ⟨e', he', heq⟩
      exacts [Set.disjoint_left.mp h₁.2 he₁,
        heq.mp.mt (Set.disjoint_left.mp h₁.2 (Finset.mem_coe.mpr he'))]⟩) hex

/-- **Critical-Clique Homogeneity Theorem (Edge Deletion, Bessy–Paul–Perez 2010)**. -/
theorem exists_min_homogeneous_deletionSet {V : Type u} [Finite V] (G : SimpleGraph V) (k : ℕ)
    (P : ∀ {W : Type u}, SimpleGraph W → Prop)
    (hP_iso : ∀ {W₁ W₂ : Type u} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂},
      (H₁ ≃g H₂) → P H₁ → P H₂)
    (hP_hered : ∀ {W : Type u} {H : SimpleGraph W} (S : Set W), P H → P (H.induce S))
    (hP_twin : ∀ {W : Type u} {H : SimpleGraph W} {u v : W},
      AreClosedTwins H u v → u ≠ v → P (H.induce ({v}ᶜ : Set W)) → P H)
    (hex : ∃ F : Finset (Sym2 V), IsDeletionSet G F ∧ F.card ≤ k ∧ P (symmDiffEdges G F)) :
    ∃ F : Finset (Sym2 V), IsDeletionSet G F ∧ F.card ≤ k ∧ P (symmDiffEdges G F) ∧
      (∀ F' : Finset (Sym2 V), IsDeletionSet G F' → P (symmDiffEdges G F') → F.card ≤ F'.card) ∧
      ∀ u₁ u₂ v₁ v₂ : V, AreClosedTwins G u₁ u₂ → AreClosedTwins G v₁ v₂ →
        (AreClosedTwins G u₁ v₁ → s(u₁, v₁) ∉ F) ∧
        (¬ AreClosedTwins G u₁ v₁ → (s(u₁, v₁) ∈ F ↔ s(u₂, v₂) ∈ F)) :=
  exists_min_homogeneous_of_mode G k P hP_iso hP_hered hP_twin (IsDeletionSet G) (·.1)
    (fun {F₁ F₂} h₁ h₂ hrel ↦ ⟨h₂, fun e he ↦ by
      rcases hrel e (Finset.mem_coe.mp he) with he₁ | ⟨e', he', heq⟩
      exacts [h₁.2 he₁, heq.mpr (h₁.2 he')]⟩) hex

/-- Closed twins in `G` remain closed twins in `symmDiffEdges G F` when `F` respects critical
cliques. -/
theorem AreClosedTwins.symmDiffEdges_of_homogeneous {V : Type*} {G : SimpleGraph V}
    {F : Finset (Sym2 V)}
    (hhom : ∀ u₁ u₂ v₁ v₂ : V, AreClosedTwins G u₁ u₂ → AreClosedTwins G v₁ v₂ →
      (AreClosedTwins G u₁ v₁ → s(u₁, v₁) ∉ F) ∧
      (¬ AreClosedTwins G u₁ v₁ → (s(u₁, v₁) ∈ F ↔ s(u₂, v₂) ∈ F)))
    {u v : V} (huv : AreClosedTwins G u v) :
    AreClosedTwins (symmDiffEdges G (F : Set (Sym2 V))) u v := by
  rw [areClosedTwins_iff_eq_or_adj_forall]; by_cases hne : u = v; · exact .inl hne
  have h_in := (hhom u u v v (AreClosedTwins.refl G u) (AreClosedTwins.refl G v)).1 huv
  refine .inr ⟨(symmDiffEdges_adj_of_ne hne).mpr (by simp [huv.adj_of_ne hne, h_in]), ?_⟩
  intro w hwu hwv; rw [symmDiffEdges_adj_of_ne hwu.symm, symmDiffEdges_adj_of_ne hwv.symm]
  by_cases htw : AreClosedTwins G u w
  · have htw' := huv.symm.trans htw
    have h1 := (hhom u u w w (AreClosedTwins.refl G u) (AreClosedTwins.refl G w)).1 htw
    have h2 := (hhom v v w w (AreClosedTwins.refl G v) (AreClosedTwins.refl G w)).1 htw'
    simp [htw.adj_of_ne hwu.symm, htw'.adj_of_ne hwv.symm, h1, h2]
  · simp [huv.adj_iff hwu hwv, (hhom u v w w huv (AreClosedTwins.refl G w)).2 htw]

end Homogeneity

/-! ### 3. Private non-vacuity and sharpness witnesses -/

section Witnesses

private def k1SumK2 : SimpleGraph (Fin 3) where
  Adj u v := ((u == 1 && v == 2) || (u == 2 && v == 1)) = true
  symm.symm u v := by revert u v; decide
  loopless.irrefl u := by revert u; decide

private local instance instDecidableRelK1SumK2 : DecidableRel k1SumK2.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (((u == 1 && v == 2) || (u == 2 && v == 1)) = true))

private theorem isCriticalClique_k1SumK2_pair :
    IsCriticalClique k1SumK2 ({1, 2} : Set (Fin 3)) := by
  rw [isCriticalClique_iff_exists_eq_twinClass]
  refine ⟨1, ?_⟩
  ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    areClosedTwins_iff_forall]
  fin_cases v <;> decide

private theorem not_areClosedTwins_k1SumK2_zero_one : ¬ AreClosedTwins k1SumK2 0 1 := by
  rw [areClosedTwins_iff_forall]; decide

private theorem exists_homogeneous_completion_k1SumK2 :
    ∃ F : Finset (Sym2 (Fin 3)), IsCompletionSet k1SumK2 F ∧ F.card = 2 ∧
      symmDiffEdges k1SumK2 F = ⊤ ∧ s(1, 2) ∉ F ∧ (s(0, 1) ∈ F ↔ s(0, 2) ∈ F) := by
  obtain ⟨F, hcomp, hle, htop, _, hhom⟩ :=
    exists_min_homogeneous_completionSet k1SumK2 2 (fun H ↦ H = ⊤)
      (fun e h ↦ by
        subst h; ext x y
        obtain ⟨x₀, rfl⟩ := e.surjective x; obtain ⟨y₀, rfl⟩ := e.surjective y
        rw [e.map_adj_iff, top_adj, top_adj, e.injective.ne_iff])
      (fun S h ↦ by ext x y; simp [h, Subtype.ext_iff])
      (fun {W H u v} huv hne hdel ↦ by
        ext x y; refine ⟨fun h' ↦ h'.ne, fun hxy ↦ ?_⟩
        by_cases hxv : x = v
        · subst hxv
          by_cases hyu : y = u
          · subst hyu; exact huv.symm.adj_of_ne hne.symm
          · have hadj : (H.induce ({x}ᶜ : Set W)).Adj ⟨u, hne⟩ ⟨y, hxy.symm⟩ := by
              rw [hdel]; exact (top_adj _ _).mpr (Subtype.coe_ne_coe.mp (Ne.symm hyu))
            exact (huv.adj_iff hyu hxy.symm).mp hadj
        · by_cases hyv : y = v
          · subst hyv
            by_cases hxu : x = u
            · subst hxu; exact huv.adj_of_ne hne
            · have hadj : (H.induce ({y}ᶜ : Set W)).Adj ⟨u, hne⟩ ⟨x, hxy⟩ := by
                rw [hdel]; exact (top_adj _ _).mpr (Subtype.coe_ne_coe.mp (Ne.symm hxu))
              exact ((huv.adj_iff hxu hxy).mp hadj).symm
          · have hadj : (H.induce ({v}ᶜ : Set W)).Adj ⟨x, hxv⟩ ⟨y, hyv⟩ := by
              rw [hdel]; exact (top_adj _ _).mpr (Subtype.coe_ne_coe.mp hxy)
            exact hadj)
      ⟨{s(0, 1), s(0, 2)}, by decide, by decide, by
        ext i j; fin_cases i <;> fin_cases j <;> decide⟩
  have htw : AreClosedTwins k1SumK2 1 2 := by
    rw [areClosedTwins_iff_forall]; intro w; fin_cases w <;> decide
  have hge2 : 2 ≤ F.card := by
    have h01 : s(0, 1) ∈ F := by
      have hadj : (symmDiffEdges k1SumK2 F).Adj 0 1 := by rw [htop]; decide
      rw [symmDiffEdges_adj_of_ne (by decide)] at hadj
      have hn : ¬ k1SumK2.Adj 0 1 := by decide
      tauto
    have h02 : s(0, 2) ∈ F := by
      have hadj : (symmDiffEdges k1SumK2 F).Adj 0 2 := by rw [htop]; decide
      rw [symmDiffEdges_adj_of_ne (by decide)] at hadj
      have hn : ¬ k1SumK2.Adj 0 2 := by decide
      tauto
    exact Finset.card_le_card (show ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))) ⊆ F from
      Finset.insert_subset_iff.mpr ⟨h01, Finset.singleton_subset_iff.mpr h02⟩)
  exact ⟨F, hcomp, le_antisymm hle hge2, htop,
    (hhom 1 1 2 2 (.refl _ 1) (.refl _ 2)).1 htw,
    (hhom 0 0 1 2 (.refl _ 0) htw).2 not_areClosedTwins_k1SumK2_zero_one⟩

end Witnesses

end PaperLib.SimpleGraph
