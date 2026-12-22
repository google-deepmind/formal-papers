module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import PaperLib.Topology.Path.Arc

/-!
# Minor Packings, the Minor Erdős–Pósa Property, and Grid Planarity

Foundations (under standard Lean axioms) for disjoint minor packings, the Erdős–Pósa property for
graph minors,
explicit straight-line topological planarity of rectangular grids, and the (Lean with standard
axioms) $K_5$-minor
dichotomy showing every topologically planar graph is Wagner-planar:

1. **Minor packings (`SimpleGraph.HasMinorPacking`)**: pairwise vertex-disjoint minor models,
   branch-set characterization, $0$- and $1$-packing base cases, size monotonicity, minor
   contravariance/covariance, and graph isomorphism invariance.
2. **Minor Erdős–Pósa property (`SimpleGraph.HasMinorErdosPosaProperty`)**: packing-covering
   duality on finite host graphs, isomorphism and universe invariance, and base cases in Lean with
   standard axioms for
   subsingleton and finite edgeless graphs.
3. **Rectangular grid planarity and topological-to-Wagner planarity**: topological planarity of
   subsingleton graphs and all finite rectangular grid graphs
   `Combinatorics.Grid.rectGridGraph m n` via the explicit lattice straight-line drawing
   $(i, j) \mapsto i + j\,i \in \mathbb{C}$, the (under standard Lean axioms) $K_5$-minor dichotomy
   (`IsMinor K_5 G → IsTopologicalMinor K_5 G ∨ IsMinor K_{3,3} G`), and consequent
   Wagner-planarity of every topologically planar graph and every rectangular grid.

## Main declarations

* `SimpleGraph.HasMinorPacking`, `SimpleGraph.hasMinorPacking_def`,
  `SimpleGraph.hasMinorPacking_iff`, `SimpleGraph.hasMinorPacking_iff_pairwise_disjoint_branch`,
  `SimpleGraph.HasMinorPacking.zero`, `SimpleGraph.hasMinorPacking_one_iff`,
  `SimpleGraph.HasMinorPacking.mono`, `SimpleGraph.HasMinorPacking.of_isMinor_left`,
  `SimpleGraph.HasMinorPacking.of_isMinor_right`, `SimpleGraph.Iso.hasMinorPacking_congr_left`,
  `SimpleGraph.Iso.hasMinorPacking_congr_right`
* `SimpleGraph.HasMinorErdosPosaProperty`, `SimpleGraph.hasMinorErdosPosaProperty_def`,
  `SimpleGraph.hasMinorErdosPosaProperty_iff`, `SimpleGraph.Iso.hasMinorErdosPosaProperty_iff`,
  `SimpleGraph.hasMinorErdosPosaProperty_iff_zero`,
  `SimpleGraph.hasMinorErdosPosaProperty_of_subsingleton`,
  `SimpleGraph.hasMinorErdosPosaProperty_bot`
* `SimpleGraph.isTopologicallyPlanar_of_subsingleton`,
  `SimpleGraph.isTopologicallyPlanar_rectGridGraph`,
  `SimpleGraph.isTopologicalMinor_completeGraph_fin5_or_isMinor_completeBipartiteGraph_fin3`,
  `SimpleGraph.IsTopologicallyPlanar.not_isMinor_completeGraph_fin5`,
  `SimpleGraph.IsTopologicallyPlanar.isWagnerPlanar`, `SimpleGraph.isWagnerPlanar_rectGridGraph`
-/

@[expose] public section

namespace SimpleGraph

universe u v

/-- A simple graph `G` has a `k`-packing of `H`-minors (`SimpleGraph.HasMinorPacking H G k`) if
there exist `k` minor models `B : Fin k → W → Set V` of `H` in `G` whose supports
`minorModelSupp (B i)` are pairwise disjoint. -/
def HasMinorPacking {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ B : Fin k → W → Set V,
    (∀ i, IsMinorModel H G (B i)) ∧
    Pairwise (fun i j ↦ Disjoint (minorModelSupp (B i)) (minorModelSupp (B j)))

/-- Definitional expansion of `SimpleGraph.HasMinorPacking`. -/
lemma hasMinorPacking_def {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (k : ℕ) :
    HasMinorPacking H G k =
      (∃ B : Fin k → W → Set V,
        (∀ i, IsMinorModel H G (B i)) ∧
        Pairwise (fun i j ↦ Disjoint (minorModelSupp (B i)) (minorModelSupp (B j)))) := rfl

/-- Characterization of `SimpleGraph.HasMinorPacking`: `G` contains `k` pairwise support-disjoint
minor models of `H`. -/
@[simp, grind =]
lemma hasMinorPacking_iff {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (k : ℕ) :
    HasMinorPacking H G k ↔
      ∃ B : Fin k → W → Set V,
        (∀ i, IsMinorModel H G (B i)) ∧
        Pairwise (fun i j ↦ Disjoint (minorModelSupp (B i)) (minorModelSupp (B j))) := Iff.rfl

/-- Characterization of `SimpleGraph.HasMinorPacking` via pairwise disjointness of individual
branch sets across distinct copies in the packing. -/
theorem hasMinorPacking_iff_pairwise_disjoint_branch {W V : Type*} (H : SimpleGraph W)
    (G : SimpleGraph V) (k : ℕ) :
    HasMinorPacking H G k ↔
      ∃ B : Fin k → W → Set V,
        (∀ i, IsMinorModel H G (B i)) ∧
        ∀ ⦃i j : Fin k⦄, i ≠ j → ∀ x y : W, Disjoint (B i x) (B j y) := by
  refine exists_congr fun B ↦ and_congr_right fun _ ↦
    ⟨fun h i j hij x y ↦
      (h hij).mono (Set.subset_iUnion (B i) x) (Set.subset_iUnion (B j) y),
     fun h i j hij ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_⟩
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hv₁
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hv₂
  exact Set.disjoint_left.mp (h hij x y) hx hy

/-- Every graph trivially admits a `0`-packing of `H`-minors. -/
theorem HasMinorPacking.zero {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) :
    HasMinorPacking H G 0 :=
  ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- A `1`-packing of `H`-minors in `G` is equivalent to `IsMinor H G`. -/
theorem hasMinorPacking_one_iff {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) :
    HasMinorPacking H G 1 ↔ IsMinor H G :=
  ⟨fun ⟨B, hB, _⟩ ↦ ⟨B 0, hB 0⟩,
   fun ⟨B, hB⟩ ↦ ⟨fun _ ↦ B, fun _ ↦ hB, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩⟩

/-- Monotonicity of `SimpleGraph.HasMinorPacking` in the packing size `k`. -/
theorem HasMinorPacking.mono {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (h : HasMinorPacking H G k₂) : HasMinorPacking H G k₁ :=
  let ⟨B, hB, hdisj⟩ := h
  ⟨fun i ↦ B (Fin.castLE hle i), fun _ ↦ hB _,
    fun _ _ hij ↦ hdisj ((Fin.castLE_injective hle).ne hij)⟩

/-- Minor contravariance of `SimpleGraph.HasMinorPacking` in the pattern graph: if `IsMinor H₁ H₂`,
any `k`-packing of `H₂`-minors yields a `k`-packing of `H₁`-minors. -/
theorem HasMinorPacking.of_isMinor_left {W₁ W₂ V : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {G : SimpleGraph V} {k : ℕ} (hH : IsMinor H₁ H₂)
    (hpack : HasMinorPacking H₂ G k) : HasMinorPacking H₁ G k := by
  obtain ⟨A, hA⟩ := hH
  obtain ⟨B, hB, hdisj⟩ := hpack
  refine ⟨fun i u ↦ ⋃ w ∈ A u, B i w, fun i ↦ hA.comp (hB i), fun i j hij ↦ ?_⟩
  have hsub (m : Fin k) : minorModelSupp (fun u ↦ ⋃ w ∈ A u, B m w) ⊆ minorModelSupp (B m) := by
    rintro v hv
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hv
    obtain ⟨w, -, hvw⟩ := Set.mem_iUnion₂.mp hu
    exact Set.mem_iUnion.mpr ⟨w, hvw⟩
  exact (hdisj hij).mono (hsub i) (hsub j)

/-- Minor covariance of `SimpleGraph.HasMinorPacking` in the host graph: if `IsMinor G₁ G₂`, any
`k`-packing of `H`-minors in `G₁` lifts to a `k`-packing in `G₂`. -/
theorem HasMinorPacking.of_isMinor_right {W V₁ V₂ : Type*} {H : SimpleGraph W}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k : ℕ} (hpack : HasMinorPacking H G₁ k)
    (hG : IsMinor G₁ G₂) : HasMinorPacking H G₂ k := by
  obtain ⟨B, hB, hdisj⟩ := hpack
  obtain ⟨M, hM⟩ := hG
  refine ⟨fun i w ↦ ⋃ v ∈ B i w, M v, fun i ↦ (hB i).comp hM, fun i j hij ↦ ?_⟩
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  obtain ⟨w₁, hw₁⟩ := Set.mem_iUnion.mp hx₁
  obtain ⟨v₁, hv₁, hxv₁⟩ := Set.mem_iUnion₂.mp hw₁
  obtain ⟨w₂, hw₂⟩ := Set.mem_iUnion.mp hx₂
  obtain ⟨v₂, hv₂, hxv₂⟩ := Set.mem_iUnion₂.mp hw₂
  by_cases hv : v₁ = v₂
  · subst hv
    exact Set.disjoint_left.mp (hdisj hij)
      (Set.mem_iUnion.mpr ⟨w₁, hv₁⟩) (Set.mem_iUnion.mpr ⟨w₂, hv₂⟩)
  · exact Set.disjoint_left.mp (hM.disjoint hv) hxv₁ hxv₂

/-- Graph isomorphism invariance of `SimpleGraph.HasMinorPacking` in the pattern graph. -/
theorem Iso.hasMinorPacking_congr_left {W₁ W₂ V : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {G : SimpleGraph V} (e : H₁ ≃g H₂) (k : ℕ) :
    HasMinorPacking H₁ G k ↔ HasMinorPacking H₂ G k :=
  ⟨fun h ↦ h.of_isMinor_left (e.isMinor_congr_left.mp (IsMinor.refl H₁)),
   fun h ↦ h.of_isMinor_left (e.symm.isMinor_congr_left.mp (IsMinor.refl H₂))⟩

/-- Graph isomorphism invariance of `SimpleGraph.HasMinorPacking` in the host graph. -/
theorem Iso.hasMinorPacking_congr_right {W V₁ V₂ : Type*} {H : SimpleGraph W}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (k : ℕ) :
    HasMinorPacking H G₁ k ↔ HasMinorPacking H G₂ k :=
  ⟨fun h ↦ h.of_isMinor_right (e.isMinor_congr_right.mp (IsMinor.refl G₁)),
   fun h ↦ h.of_isMinor_right (e.symm.isMinor_congr_right.mp (IsMinor.refl G₂))⟩

/-- A simple graph `H` satisfies the **Erdős–Pósa property for minors** on finite simple graphs in
`Type u` (`SimpleGraph.HasMinorErdosPosaProperty.{u} H`) if there exists a bounding function
`f : ℕ → ℕ` such that for every finite simple graph `G` on `V : Type u` and every `k ≥ 1`, either
`G` contains `k` pairwise vertex-disjoint `H`-minor models (`HasMinorPacking H G k`) or there
exists `X : Set V` with `X.ncard ≤ f k` such that `¬ IsMinor H (G.induce Xᶜ)`. -/
def HasMinorErdosPosaProperty {W : Type*} (H : SimpleGraph W) : Prop :=
  ∃ f : ℕ → ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (k : ℕ), 1 ≤ k →
    HasMinorPacking H G k ∨ ∃ X : Set V, X.ncard ≤ f k ∧ ¬ IsMinor H (G.induce Xᶜ)

/-- Definitional expansion of `SimpleGraph.HasMinorErdosPosaProperty`. -/
lemma hasMinorErdosPosaProperty_def {W : Type*} (H : SimpleGraph W) :
    HasMinorErdosPosaProperty.{u} H =
      (∃ f : ℕ → ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (k : ℕ), 1 ≤ k →
        HasMinorPacking H G k ∨ ∃ X : Set V, X.ncard ≤ f k ∧ ¬ IsMinor H (G.induce Xᶜ)) := rfl

/-- Characterization of `SimpleGraph.HasMinorErdosPosaProperty` by existence of a uniform
packing-covering function `f : ℕ → ℕ`. -/
@[simp, grind =]
lemma hasMinorErdosPosaProperty_iff {W : Type*} (H : SimpleGraph W) :
    HasMinorErdosPosaProperty.{u} H ↔
      ∃ f : ℕ → ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (k : ℕ), 1 ≤ k →
        HasMinorPacking H G k ∨ ∃ X : Set V, X.ncard ≤ f k ∧ ¬ IsMinor H (G.induce Xᶜ) := Iff.rfl

private def isoInduceComplImage {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (X : Set V₁) : G₁.induce Xᶜ ≃g G₂.induce (e '' X)ᶜ where
  toFun u := ⟨e u.val, fun ⟨_, hw, hwe⟩ ↦ u.property (e.injective hwe ▸ hw)⟩
  invFun v := ⟨e.symm v.val, fun hx ↦ v.property ⟨e.symm v.val, hx, e.apply_symm_apply v.val⟩⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.val)
  right_inv v := Subtype.ext (e.apply_symm_apply v.val)
  map_rel_iff' := e.map_rel_iff

private lemma hasMinorPacking_or_exists_ncard_le_of_iso {W V₁ V₂ : Type*} {H : SimpleGraph W}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) {k b : ℕ}
    (h : HasMinorPacking H G₁ k ∨ ∃ X : Set V₁, X.ncard ≤ b ∧ ¬ IsMinor H (G₁.induce Xᶜ)) :
    HasMinorPacking H G₂ k ∨ ∃ X : Set V₂, X.ncard ≤ b ∧ ¬ IsMinor H (G₂.induce Xᶜ) := by
  rcases h with hpack | ⟨X, hcard, hfree⟩
  · exact Or.inl ((e.hasMinorPacking_congr_right k).mp hpack)
  · exact Or.inr ⟨e '' X, (Set.ncard_image_of_injective X e.injective).trans_le hcard,
      fun hm ↦ hfree ((isoInduceComplImage e X).isMinor_congr_right.mpr hm)⟩

/-- Graph isomorphism invariance of `SimpleGraph.HasMinorErdosPosaProperty`. -/
theorem Iso.hasMinorErdosPosaProperty_iff {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    HasMinorErdosPosaProperty.{u} H₁ ↔ HasMinorErdosPosaProperty.{u} H₂ :=
  exists_congr fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun k ↦ forall_congr' fun _ ↦ or_congr
      (e.hasMinorPacking_congr_left k)
      (exists_congr fun _ ↦ and_congr_right fun _ ↦ not_congr e.isMinor_congr_left)

/-- Universe invariance of `SimpleGraph.HasMinorErdosPosaProperty`: the minor Erdős–Pósa property
on finite host graphs in `Type u` is equivalent to its `Type 0` specialization. -/
theorem hasMinorErdosPosaProperty_iff_zero {W : Type*} (H : SimpleGraph W) :
    HasMinorErdosPosaProperty.{u} H ↔ HasMinorErdosPosaProperty.{0} H := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, fun {V₀} _ G₀ k hk ↦ ?_⟩, fun ⟨f, hf⟩ ↦ ⟨f, fun {V} _ G k hk ↦ ?_⟩⟩
  · let G' : SimpleGraph (ULift.{u} V₀) := G₀.comap Equiv.ulift
    exact hasMinorPacking_or_exists_ncard_le_of_iso (Iso.comap Equiv.ulift G₀) (hf G' k hk)
  · let eqv := Finite.equivFin V
    exact hasMinorPacking_or_exists_ncard_le_of_iso (Iso.comap eqv.symm G)
      (hf (G.comap eqv.symm) k hk)

private lemma not_isMinor_induce_compl_univ {W V : Type*} [Nonempty W] (H : SimpleGraph W)
    (G : SimpleGraph V) : ¬ IsMinor H (G.induce (Set.univ : Set V)ᶜ) := fun hmin ↦
  let ⟨⟨v, hv⟩⟩ := hmin.nonempty; hv (Set.mem_univ v)

/-- Base case (under standard Lean axioms) of the Planar-Minor Erdős–Pósa Theorem for $|W| \le 1$:
every subsingleton
simple graph `H` (including $|W| = 0$ and $|W| = 1$) satisfies `HasMinorErdosPosaProperty` with
tight hitting bound `f k = k - 1`. -/
theorem hasMinorErdosPosaProperty_of_subsingleton {W : Type*} [Subsingleton W]
    (H : SimpleGraph W) : HasMinorErdosPosaProperty.{u} H := by
  rcases isEmpty_or_nonempty W with hE | hNE
  · refine ⟨fun _ ↦ 0, fun {V} _ G k _ ↦ Or.inl ?_⟩
    refine ⟨fun _ w ↦ (hE.false w).elim,
      fun _ ↦ ⟨fun w ↦ (hE.false w).elim, fun w ↦ (hE.false w).elim,
        fun w ↦ (hE.false w).elim, fun {w} ↦ (hE.false w).elim⟩,
      fun _ _ _ ↦ Set.disjoint_left.mpr fun _ hv _ ↦
        let ⟨w, _⟩ := mem_minorModelSupp_iff.mp hv; hE.false w⟩
  · refine ⟨fun k ↦ k - 1, fun {V} _ G k _ ↦ ?_⟩
    rcases le_or_gt k (Nat.card V) with hle | hlt
    · left
      let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
      let g : Fin k → V := fun i ↦ e.symm (Fin.castLE hle i)
      have hginj : Function.Injective g := e.symm.injective.comp (Fin.castLE_injective hle)
      refine ⟨fun i _ ↦ {g i}, fun i ↦ ⟨fun _ ↦ Set.singleton_nonempty _,
        fun _ ↦ (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨g i, rfl⟩⟩⟩,
        fun _ _ hne ↦ (hne (Subsingleton.elim _ _)).elim,
        fun {_ _} hadj ↦ (hadj.ne (Subsingleton.elim _ _)).elim⟩, fun i j hij ↦ ?_⟩
      refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
      obtain ⟨_, hx⟩ := Set.mem_iUnion.mp hv₁
      obtain ⟨_, hy⟩ := Set.mem_iUnion.mp hv₂
      exact hij (hginj (Set.mem_singleton_iff.mp hx |>.symm.trans (Set.mem_singleton_iff.mp hy)))
    · exact Or.inr ⟨Set.univ, by dsimp only; rw [Set.ncard_univ]; omega,
        not_isMinor_induce_compl_univ H G⟩

/-- Base case (under standard Lean axioms) for edgeless graphs: every finite edgeless simple graph
`(⊥ : SimpleGraph W)`
(including $|W| = 0$) satisfies `HasMinorErdosPosaProperty` with hitting bound
`f k = k * Nat.card W`. -/
theorem hasMinorErdosPosaProperty_bot {W : Type*} [Finite W] :
    HasMinorErdosPosaProperty.{u} (⊥ : SimpleGraph W) := by
  rcases isEmpty_or_nonempty W with hE | hNE
  · exact hasMinorErdosPosaProperty_of_subsingleton (⊥ : SimpleGraph W)
  · let n := Nat.card W
    let eW : W ≃ Fin n := Finite.equivFin W
    refine ⟨fun k ↦ k * n, fun {V} _ G k _ ↦ ?_⟩
    rcases le_or_gt (k * n) (Nat.card V) with hle | hlt
    · left
      let eV : V ≃ Fin (Nat.card V) := Finite.equivFin V
      let g : Fin k → W → V := fun i w ↦ eV.symm (Fin.castLE hle (finProdFinEquiv (i, eW w)))
      have hginj : ∀ {i₁ i₂ : Fin k} {w₁ w₂ : W}, g i₁ w₁ = g i₂ w₂ → i₁ = i₂ ∧ w₁ = w₂ := by
        intro i₁ i₂ w₁ w₂ h
        have hp := finProdFinEquiv.injective (Fin.castLE_injective hle (eV.symm.injective h))
        exact ⟨congrArg Prod.fst hp, eW.injective (congrArg Prod.snd hp)⟩
      refine ⟨fun i w ↦ {g i w}, fun i ↦ ⟨fun _ ↦ Set.singleton_nonempty _,
        fun _ ↦ (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨g i _, rfl⟩⟩⟩,
        fun _ _ hne ↦ Set.disjoint_singleton.mpr fun h ↦ hne (hginj h).2,
        fun {_ _} hadj ↦ hadj.elim⟩, fun i j hij ↦ ?_⟩
      refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
      obtain ⟨_, hx⟩ := Set.mem_iUnion.mp hv₁
      obtain ⟨_, hy⟩ := Set.mem_iUnion.mp hv₂
      exact hij (hginj ((Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hy))).1
    · exact Or.inr ⟨Set.univ, by dsimp only; rw [Set.ncard_univ]; omega,
        not_isMinor_induce_compl_univ ⊥ G⟩

/-- Every simple graph on a subsingleton vertex type is topologically planar. -/
theorem isTopologicallyPlanar_of_subsingleton {V : Type*} [Subsingleton V] (G : SimpleGraph V) :
    G.IsTopologicallyPlanar :=
  isTopologicallyPlanar_iff.mpr
    ⟨fun _ ↦ 0, fun _ _ h ↦ (h.ne (Subsingleton.elim _ _)).elim,
      isPlanarDrawing_iff.mpr
        ⟨Function.injective_of_subsingleton _,
          fun _ _ h ↦ (h.ne (Subsingleton.elim _ _)).elim,
          fun _ _ h ↦ (h.ne (Subsingleton.elim _ _)).elim,
          fun _ _ h ↦ (h.ne (Subsingleton.elim _ _)).elim,
          fun _ _ _ _ h ↦ (h.ne (Subsingleton.elim _ _)).elim⟩⟩

private def rectGridPlanarVertex {m n : ℕ} (u : Fin m × Fin n) : ℂ :=
  (u.1.val : ℝ) + (u.2.val : ℝ) * Complex.I

private lemma rectGridPlanarVertex_re {m n : ℕ} (u : Fin m × Fin n) :
    (rectGridPlanarVertex u).re = (u.1.val : ℝ) := by
  simp [rectGridPlanarVertex]

private lemma rectGridPlanarVertex_im {m n : ℕ} (u : Fin m × Fin n) :
    (rectGridPlanarVertex u).im = (u.2.val : ℝ) := by
  simp [rectGridPlanarVertex]

private lemma injective_rectGridPlanarVertex (m n : ℕ) :
    Function.Injective (@rectGridPlanarVertex m n) := by
  intro u v huv
  have hre : (u.1.val : ℝ) = (v.1.val : ℝ) := by
    simpa [rectGridPlanarVertex_re] using congrArg Complex.re huv
  have him : (u.2.val : ℝ) = (v.2.val : ℝ) := by
    simpa [rectGridPlanarVertex_im] using congrArg Complex.im huv
  exact Prod.ext (Fin.ext (Nat.cast_injective hre)) (Fin.ext (Nat.cast_injective him))

private lemma not_natCast_add_eq_natCast {a b : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (h : (a : ℝ) + r = (b : ℝ)) : False := by
  have h1 : a < b := by exact_mod_cast (by linarith : (a : ℝ) < (b : ℝ))
  have h2 : b < a + 1 := by exact_mod_cast (by linarith : (b : ℝ) < (a : ℝ) + 1)
  omega

private lemma eq_of_natCast_add_eq_natCast_add {a b : ℕ} {r₁ r₂ : ℝ}
    (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1)
    (h : (a : ℝ) + r₁ = (b : ℝ) + r₂) : a = b := by
  have h1 : a < b + 1 := by exact_mod_cast (by linarith : (a : ℝ) < (b : ℝ) + 1)
  have h2 : b < a + 1 := by exact_mod_cast (by linarith : (b : ℝ) < (a : ℝ) + 1)
  omega

private lemma rectGrid_segment_Ioo_coords {m n : ℕ} {u v : Fin m × Fin n}
    (h : (Combinatorics.Grid.rectGridGraph m n).Adj u v) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    let z := _root_.Path.segment (rectGridPlanarVertex u) (rectGridPlanarVertex v) t
    (∃ (i : Fin m) (j : ℕ) (hj : j + 1 < n) (r : ℝ), 0 < r ∧ r < 1 ∧
      z.re = (i.val : ℝ) ∧ z.im = (j : ℝ) + r ∧
      s(u, v) = s((i, ⟨j, by omega⟩), (i, ⟨j + 1, hj⟩))) ∨
    (∃ (i : ℕ) (hi : i + 1 < m) (j : Fin n) (r : ℝ), 0 < r ∧ r < 1 ∧
      z.re = (i : ℝ) + r ∧ z.im = (j.val : ℝ) ∧
      s(u, v) = s((⟨i, by omega⟩, j), (⟨i + 1, hi⟩, j))) := by
  intro z
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hzre : z.re = (1 - (t : ℝ)) * (u.1.val : ℝ) + (t : ℝ) * (v.1.val : ℝ) := by
    simp [z, _root_.Path.segment_apply, AffineMap.lineMap_apply_module, rectGridPlanarVertex]
  have hzim : z.im = (1 - (t : ℝ)) * (u.2.val : ℝ) + (t : ℝ) * (v.2.val : ℝ) := by
    simp [z, _root_.Path.segment_apply, AffineMap.lineMap_apply_module, rectGridPlanarVertex]
  rcases Combinatorics.Grid.rectGridGraph_adj_iff.mp h with
    ⟨hrow, hcol | hcol⟩ | ⟨hcol, hrow | hrow⟩
  · left
    refine ⟨u.1, u.2.val, hcol ▸ v.2.isLt, (t : ℝ), ht0, ht1, ?_, ?_, ?_⟩
    · rw [hzre, hrow]; ring
    · rw [hzim, ← hcol]; push_cast; ring
    · exact congrArg₂ (fun a b ↦ s(a, b)) (Prod.ext rfl (Fin.ext rfl))
        (Prod.ext hrow.symm (Fin.ext hcol.symm))
  · left
    refine ⟨u.1, v.2.val, hcol ▸ u.2.isLt, 1 - (t : ℝ), by linarith, by linarith, ?_, ?_, ?_⟩
    · rw [hzre, hrow]; ring
    · rw [hzim, ← hcol]; push_cast; ring
    · exact Sym2.eq_swap.trans (congrArg₂ (fun a b ↦ s(a, b))
        (Prod.ext hrow.symm (Fin.ext rfl)) (Prod.ext rfl (Fin.ext hcol.symm)))
  · right
    refine ⟨u.1.val, hrow ▸ v.1.isLt, u.2, (t : ℝ), ht0, ht1, ?_, ?_, ?_⟩
    · rw [hzre, ← hrow]; push_cast; ring
    · rw [hzim, hcol]; ring
    · exact congrArg₂ (fun a b ↦ s(a, b)) (Prod.ext (Fin.ext rfl) rfl)
        (Prod.ext (Fin.ext hrow.symm) hcol.symm)
  · right
    refine ⟨v.1.val, hrow ▸ u.1.isLt, u.2, 1 - (t : ℝ), by linarith, by linarith, ?_, ?_, ?_⟩
    · rw [hzre, ← hrow]; push_cast; ring
    · rw [hzim, hcol]; ring
    · exact Sym2.eq_swap.trans (congrArg₂ (fun a b ↦ s(a, b))
        (Prod.ext (Fin.ext rfl) hcol.symm) (Prod.ext (Fin.ext hrow.symm) rfl))

/-- Every finite rectangular grid graph `Combinatorics.Grid.rectGridGraph m n` is topologically
planar, witnessed by the explicit straight-line lattice drawing `(i, j) ↦ i + j * I` in `ℂ`. -/
theorem isTopologicallyPlanar_rectGridGraph (m n : ℕ) :
    (Combinatorics.Grid.rectGridGraph m n).IsTopologicallyPlanar := by
  refine isTopologicallyPlanar_iff.mpr ⟨rectGridPlanarVertex,
    fun u v _ ↦ _root_.Path.segment (rectGridPlanarVertex u) (rectGridPlanarVertex v),
    isPlanarDrawing_iff.mpr ⟨injective_rectGridPlanarVertex m n,
      fun _ _ h ↦ _root_.Path.segment_injective_of_ne
        ((injective_rectGridPlanarVertex m n).ne h.ne), ?_, ?_, ?_⟩⟩
  · intro u v _; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro u v h w ⟨t, ht, htw⟩
    rcases rectGrid_segment_Ioo_coords h ht with
      ⟨_, j, _, r, hr0, hr1, _, him, -⟩ | ⟨i, _, _, r, hr0, hr1, hre, _, -⟩
    · exact not_natCast_add_eq_natCast hr0 hr1
        (him.symm.trans ((congrArg Complex.im htw).trans (rectGridPlanarVertex_im w)))
    · exact not_natCast_add_eq_natCast hr0 hr1
        (hre.symm.trans ((congrArg Complex.re htw).trans (rectGridPlanarVertex_re w)))
  · intro u v u' v' h h' hne
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    rcases rectGrid_segment_Ioo_coords h hs with
      ⟨i₁, j₁, hj₁, r₁, hr₁0, hr₁1, hre₁, him₁, he₁⟩ |
      ⟨i₁, hi₁, j₁, r₁, hr₁0, hr₁1, hre₁, him₁, he₁⟩ <;>
    rcases rectGrid_segment_Ioo_coords h' ht with
      ⟨i₂, j₂, hj₂, r₂, hr₂0, hr₂1, hre₂, him₂, he₂⟩ |
      ⟨i₂, hi₂, j₂, r₂, hr₂0, hr₂1, hre₂, him₂, he₂⟩
    · have hi : i₁ = i₂ := Fin.ext <| Nat.cast_injective <|
        hre₁.symm.trans ((congrArg Complex.re hst.symm).trans hre₂)
      have hj : j₁ = j₂ := eq_of_natCast_add_eq_natCast_add hr₁0 hr₁1 hr₂0 hr₂1
        (him₁.symm.trans ((congrArg Complex.im hst.symm).trans him₂))
      subst hi hj
      exact hne (he₁.trans he₂.symm)
    · exact not_natCast_add_eq_natCast hr₂0 hr₂1
        (hre₂.symm.trans ((congrArg Complex.re hst).trans hre₁))
    · exact not_natCast_add_eq_natCast hr₁0 hr₁1
        (hre₁.symm.trans ((congrArg Complex.re hst.symm).trans hre₂))
    · have hi : i₁ = i₂ := eq_of_natCast_add_eq_natCast_add hr₁0 hr₁1 hr₂0 hr₂1
        (hre₁.symm.trans ((congrArg Complex.re hst.symm).trans hre₂))
      have hj : j₁ = j₂ := Fin.ext <| Nat.cast_injective <|
        him₁.symm.trans ((congrArg Complex.im hst.symm).trans him₂)
      subst hi hj
      exact hne (he₁.trans he₂.symm)

private lemma exists_first_hit_walk {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (P : V → Prop) (h : ∃ z ∈ p.support, P z) :
    ∃ (c : V) (hc : c ∈ p.support), P c ∧
      ∀ z ∈ (p.takeUntil c hc).support, P z → z = c := by
  classical
  induction p with
  | nil =>
    obtain ⟨z, hz, hPz⟩ := h
    have rflz : z = _ := List.mem_singleton.mp hz; subst rflz
    exact ⟨z, Walk.start_mem_support _, hPz, fun _ hw _ ↦ List.mem_singleton.mp hw⟩
  | @cons u v w huv p' ih =>
    by_cases hPu : P u
    · refine ⟨u, Walk.start_mem_support _, hPu, fun z hz _ ↦ ?_⟩
      rw [Walk.takeUntil_first] at hz; exact List.mem_singleton.mp hz
    · have h' : ∃ z ∈ p'.support, P z := by
        obtain ⟨z, hz, hPz⟩ := h
        exact (List.mem_cons.mp hz).elim (fun h ↦ (hPu (h ▸ hPz)).elim) (fun hz' ↦ ⟨z, hz', hPz⟩)
      obtain ⟨c, hc, hPc, hfirst⟩ := ih h'
      have huc : u ≠ c := fun heq ↦ hPu (heq ▸ hPc)
      refine ⟨c, List.mem_cons_of_mem u hc, hPc, fun z hz hPz ↦ ?_⟩
      rw [Walk.takeUntil_cons hc huc huv, Walk.support_cons, List.mem_cons] at hz
      exact hz.elim (fun h ↦ (hPu (h ▸ hPz)).elim) (fun hz' ↦ hfirst z hz' hPz)

private lemma mem_takeUntil_antisymm {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b c d : V} {p : G.Walk a b} (hc : c ∈ p.support) (hd : d ∈ p.support)
    (hcd : c ∈ (p.takeUntil d hd).support) (hdc : d ∈ (p.takeUntil c hc).support) : c = d := by
  induction p with
  | nil => exact (List.mem_singleton.mp hc).trans (List.mem_singleton.mp hd).symm
  | @cons u v w huv p' ih =>
    by_cases huc : u = c
    · subst huc; rw [Walk.takeUntil_first] at hdc; exact (List.mem_singleton.mp hdc).symm
    · by_cases hud : u = d
      · subst hud; rw [Walk.takeUntil_first] at hcd; exact List.mem_singleton.mp hcd
      · have hc' : c ∈ p'.support := (List.mem_cons.mp hc).resolve_left (Ne.symm huc)
        have hd' : d ∈ p'.support := (List.mem_cons.mp hd).resolve_left (Ne.symm hud)
        rw [Walk.takeUntil_cons hd' hud huv, Walk.support_cons, List.mem_cons] at hcd
        rw [Walk.takeUntil_cons hc' huc huv, Walk.support_cons, List.mem_cons] at hdc
        exact ih hc' hd' (hcd.resolve_left (Ne.symm huc)) (hdc.resolve_left (Ne.symm hud))

private lemma reachable_induce_of_walk {V : Type*} {G : SimpleGraph V} {S : Set V}
    {a b : V} (p : G.Walk a b) (hS : ∀ z ∈ p.support, z ∈ S) :
    (G.induce S).Reachable ⟨a, hS a p.start_mem_support⟩ ⟨b, hS b p.end_mem_support⟩ := by
  induction p with
  | nil => exact .refl _
  | @cons u v w huv p' ih =>
    have h1 : (G.induce S).Adj ⟨u, hS u (Walk.start_mem_support _)⟩
        ⟨v, hS v (List.mem_cons_of_mem u p'.start_mem_support)⟩ := huv
    exact h1.reachable.trans (ih fun z hz ↦ hS z (List.mem_cons_of_mem u hz))

private lemma connected_induce_union_walk_img {V : Type*} {G : SimpleGraph V} {B : Set V}
    {a b c d m : ↥B} (p : (G.induce B).Walk a b) (q : (G.induce B).Walk c d)
    (hmp : m ∈ p.support) (hmq : m ∈ q.support) :
    (G.induce (Subtype.val '' {z : ↥B | z ∈ p.support ∨ z ∈ q.support})).Connected := by
  classical
  let S : Set V := Subtype.val '' {z : ↥B | z ∈ p.support ∨ z ∈ q.support}
  have hmS : m.val ∈ S := ⟨m, .inl hmp, rfl⟩
  have hwalk : ∀ {x y : ↥B} (w : (G.induce B).Walk x y) (hw : ∀ z ∈ w.support, z.val ∈ S),
      (G.induce S).Reachable ⟨x.val, hw x w.start_mem_support⟩ ⟨y.val, hw y w.end_mem_support⟩ :=
    fun w hw ↦ reachable_induce_of_walk (w.map (Embedding.induce B).toHom) fun z hz ↦ by
      rw [Walk.support_map] at hz; obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz; exact hw z' hz'
  have hreach : ∀ x : ↥S, (G.induce S).Reachable ⟨m.val, hmS⟩ x := by
    rintro ⟨v, z, hz | hz, rfl⟩
    · exact (hwalk (p.takeUntil m hmp) fun u hu ↦
          ⟨u, .inl (p.support_takeUntil_subset_support hmp hu), rfl⟩).symm.trans
        (hwalk (p.takeUntil z hz) fun u hu ↦
          ⟨u, .inl (p.support_takeUntil_subset_support hz hu), rfl⟩)
    · exact (hwalk (q.takeUntil m hmq) fun u hu ↦
          ⟨u, .inr (q.support_takeUntil_subset_support hmq hu), rfl⟩).symm.trans
        (hwalk (q.takeUntil z hz) fun u hu ↦
          ⟨u, .inr (q.support_takeUntil_subset_support hz hu), rfl⟩)
  exact (connected_iff _).mpr ⟨fun x y ↦ (hreach x).symm.trans (hreach y), ⟨⟨m.val, hmS⟩⟩⟩

private lemma split_of_ordered_hits_on_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {B : Set V} {a b c d w₁ w₂ : ↥B}
    (p : (G.induce B).Walk a b) (hp : p.IsPath)
    (q₁ : (G.induce B).Walk c w₁) (q₂ : (G.induce B).Walk d w₂)
    (hw₁ : w₁ ∈ p.support) (hne : w₁ ≠ w₂)
    (hord : w₂ ∈ (p.dropUntil w₁ hw₁).support)
    (hq₁_p : ∀ z ∈ q₁.support, z ∈ p.support → z = w₁)
    (hq₂_p : ∀ z ∈ q₂.support, z ∈ p.support → z = w₂)
    (hq_disj : ∀ z ∈ q₁.support, z ∉ q₂.support) :
    ∃ (S₁ S₂ : Set V), S₁ ⊆ B ∧ S₂ ⊆ B ∧ Disjoint S₁ S₂ ∧
      (G.induce S₁).Connected ∧ (G.induce S₂).Connected ∧
      (∃ u ∈ S₁, ∃ v ∈ S₂, G.Adj u v) ∧
      a.val ∈ S₁ ∧ c.val ∈ S₁ ∧ b.val ∈ S₂ ∧ d.val ∈ S₂ := by
  have hps : ∀ {z : ↥B}, z ∈ (p.takeUntil w₁ hw₁).support →
      z ∈ (p.dropUntil w₁ hw₁).support → z = w₁ := fun {z} h1 h2 ↦ by
    by_contra hz
    have hwa : ((p.takeUntil w₁ hw₁).append (p.dropUntil w₁ hw₁)).IsPath :=
      (p.take_spec hw₁).symm ▸ hp
    exact hwa.ne_of_mem_support_of_append hz h1 h2 rfl
  cases hdrop : p.dropUntil w₁ hw₁ with
  | nil => rw [hdrop, Walk.support_nil, List.mem_singleton] at hord; exact (hne hord.symm).elim
  | @cons _ b₀ _ hadj r =>
    have hr_sub : ∀ z ∈ r.support, z ∈ (p.dropUntil w₁ hw₁).support ∧ z ≠ w₁ := fun z hz ↦ by
      have hnd := (hp.dropUntil hw₁).support_nodup
      rw [hdrop, Walk.support_cons, List.nodup_cons] at hnd
      exact ⟨by rw [hdrop, Walk.support_cons]; exact List.mem_cons_of_mem _ hz,
        fun heq ↦ hnd.1 (heq ▸ hz)⟩
    have hw₂_r : w₂ ∈ r.support := by
      rw [hdrop, Walk.support_cons, List.mem_cons] at hord
      exact hord.resolve_left hne.symm
    let S₁ : Set V := Subtype.val '' {z : ↥B | z ∈ (p.takeUntil w₁ hw₁).support ∨ z ∈ q₁.support}
    let S₂ : Set V := Subtype.val '' {z : ↥B | z ∈ r.support ∨ z ∈ q₂.support}
    have hdisj : Disjoint S₁ S₂ := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
      have hz : z₂ = z₁ := Subtype.ext heq; subst hz
      rcases hz₁ with ht | h1 <;> rcases hz₂ with hr | h2
      · exact (hr_sub z₂ hr).2 (hps ht (hr_sub z₂ hr).1)
      · have heq2 := hq₂_p z₂ h2 (p.support_takeUntil_subset_support hw₁ ht)
        exact hne (hps (heq2 ▸ ht) (hr_sub w₂ hw₂_r).1).symm
      · exact (hr_sub z₂ hr).2
          (hq₁_p z₂ h1 (p.support_dropUntil_subset_support hw₁ (hr_sub z₂ hr).1))
      · exact hq_disj z₂ h1 h2
    exact ⟨S₁, S₂, fun _ ⟨z, _, h⟩ ↦ h ▸ z.property, fun _ ⟨z, _, h⟩ ↦ h ▸ z.property, hdisj,
      connected_induce_union_walk_img (p.takeUntil w₁ hw₁) q₁
        (Walk.end_mem_support _) (Walk.end_mem_support _),
      connected_induce_union_walk_img r q₂ hw₂_r (Walk.end_mem_support _),
      ⟨w₁.val, ⟨w₁, .inr (Walk.end_mem_support q₁), rfl⟩,
        b₀.val, ⟨b₀, .inl (Walk.start_mem_support r), rfl⟩, hadj⟩,
      ⟨a, .inl (Walk.start_mem_support _), rfl⟩, ⟨c, .inr (Walk.start_mem_support _), rfl⟩,
      ⟨b, .inl (Walk.end_mem_support _), rfl⟩, ⟨d, .inr (Walk.start_mem_support _), rfl⟩⟩

private lemma exists_center_paths_or_split_fin4 {V : Type*} {G : SimpleGraph V} {B : Set V}
    (hconn : (G.induce B).Connected) (y : Fin 4 → V) (hy : ∀ i, y i ∈ B) :
    (∃ (c : V), c ∈ B ∧ ∃ q : ∀ i : Fin 4, G.Walk c (y i),
      (∀ i, (q i).IsPath) ∧ (∀ i z, z ∈ (q i).support → z ∈ B) ∧
      ∀ i j, i ≠ j → ∀ z, z ∈ (q i).support → z ∈ (q j).support → z = c) ∨
    (∃ (S₁ S₂ : Set V), S₁ ⊆ B ∧ S₂ ⊆ B ∧ Disjoint S₁ S₂ ∧
      (G.induce S₁).Connected ∧ (G.induce S₂).Connected ∧
      (∃ a ∈ S₁, ∃ b ∈ S₂, G.Adj a b) ∧
      ∃ (i₁ i₂ j₁ j₂ : Fin 4), List.Nodup [i₁, i₂, j₁, j₂] ∧
        y i₁ ∈ S₁ ∧ y i₂ ∈ S₁ ∧ y j₁ ∈ S₂ ∧ y j₂ ∈ S₂) := by
  classical
  have hι_inj : Function.Injective (Embedding.induce B (G := G)).toHom := Subtype.val_injective
  let p₀₁ := (hconn.preconnected ⟨y 0, hy 0⟩ ⟨y 1, hy 1⟩).some.bypass
  have hp₀₁ : p₀₁.IsPath := Walk.bypass_isPath _
  let p₂₀ := (hconn.preconnected ⟨y 2, hy 2⟩ ⟨y 0, hy 0⟩).some.bypass
  have hp₂₀ : p₂₀.IsPath := Walk.bypass_isPath _
  obtain ⟨w₂, hw₂_p₂₀, hw₂_p₀₁, hfirst₂⟩ :=
    exists_first_hit_walk p₂₀ (fun a ↦ a ∈ p₀₁.support)
      ⟨⟨y 0, hy 0⟩, Walk.end_mem_support _, Walk.start_mem_support _⟩
  let q₂ := p₂₀.takeUntil w₂ hw₂_p₂₀
  have hq₂ : q₂.IsPath := hp₂₀.takeUntil hw₂_p₂₀
  let p₃₀ := (hconn.preconnected ⟨y 3, hy 3⟩ ⟨y 0, hy 0⟩).some.bypass
  have hp₃₀ : p₃₀.IsPath := Walk.bypass_isPath _
  obtain ⟨w₃, hw₃_p₃₀, hw₃_hit, hfirst₃⟩ :=
    exists_first_hit_walk p₃₀ (fun a ↦ a ∈ p₀₁.support ∨ a ∈ q₂.support)
      ⟨⟨y 0, hy 0⟩, Walk.end_mem_support _, .inl (Walk.start_mem_support _)⟩
  let q₃ := p₃₀.takeUntil w₃ hw₃_p₃₀
  have hq₃ : q₃.IsPath := hp₃₀.takeUntil hw₃_p₃₀
  have hpath_split : ∀ {u v x : ↥B} {w : (G.induce B).Walk u v} (hw : w.IsPath)
      (hx : x ∈ w.support) {z : ↥B},
      z ∈ (w.takeUntil x hx).support → z ∈ (w.dropUntil x hx).support → z = x := by
    intro u v x w hw hx z hz₁ hz₂
    by_contra hne
    have hwa : ((w.takeUntil x hx).append (w.dropUntil x hx)).IsPath :=
      (w.take_spec hx).symm ▸ hw
    exact hwa.ne_of_mem_support_of_append hne hz₁ hz₂ rfl
  by_cases hw32 : w₃ = w₂
  · left
    let r : ∀ i : Fin 4, (G.induce B).Walk w₂ ⟨y i, hy i⟩
      | 0 => (p₀₁.takeUntil w₂ hw₂_p₀₁).reverse
      | 1 => p₀₁.dropUntil w₂ hw₂_p₀₁
      | 2 => q₂.reverse
      | 3 => (q₃.copy rfl hw32).reverse
    have hr_path : ∀ i : Fin 4, (r i).IsPath
      | 0 => (hp₀₁.takeUntil hw₂_p₀₁).reverse
      | 1 => hp₀₁.dropUntil hw₂_p₀₁
      | 2 => hq₂.reverse
      | 3 => by simpa [r] using hq₃.reverse
    have hr_disj : ∀ (i j : Fin 4), i ≠ j → ∀ a : ↥B,
        a ∈ (r i).support → a ∈ (r j).support → a = w₂ := by
      intro i j hij a ha₁ ha₂
      have h01 : ∀ x, x ∈ (r 0).support → x ∈ (r 1).support → x = w₂ := fun x h1 h2 ↦
        hpath_split hp₀₁ hw₂_p₀₁ (by simpa [r] using h1) h2
      have h02 : ∀ x, x ∈ (r 0).support → x ∈ (r 2).support → x = w₂ := fun x h1 h2 ↦
        hfirst₂ x (by simpa [r] using h2)
          (p₀₁.support_takeUntil_subset_support hw₂_p₀₁ (by simpa [r] using h1))
      have h12 : ∀ x, x ∈ (r 1).support → x ∈ (r 2).support → x = w₂ := fun x h1 h2 ↦
        hfirst₂ x (by simpa [r] using h2) (p₀₁.support_dropUntil_subset_support hw₂_p₀₁ h1)
      have h3 : ∀ x, x ∈ (r 3).support → (x ∈ p₀₁.support ∨ x ∈ q₂.support) → x = w₂ :=
        fun x h3 hx ↦ (hfirst₃ x (by simpa [r] using h3) hx).trans hw32
      fin_cases i <;> fin_cases j <;> first
        | exact (hij rfl).elim
        | exact h01 a ha₁ ha₂ | exact h01 a ha₂ ha₁
        | exact h02 a ha₁ ha₂ | exact h02 a ha₂ ha₁
        | exact h12 a ha₁ ha₂ | exact h12 a ha₂ ha₁
        | exact h3 a ha₂ (.inl (p₀₁.support_takeUntil_subset_support hw₂_p₀₁
            (by simpa [r] using ha₁)))
        | exact h3 a ha₁ (.inl (p₀₁.support_takeUntil_subset_support hw₂_p₀₁
            (by simpa [r] using ha₂)))
        | exact h3 a ha₂ (.inl (p₀₁.support_dropUntil_subset_support hw₂_p₀₁ ha₁))
        | exact h3 a ha₁ (.inl (p₀₁.support_dropUntil_subset_support hw₂_p₀₁ ha₂))
        | exact h3 a ha₂ (.inr (by simpa [r] using ha₁))
        | exact h3 a ha₁ (.inr (by simpa [r] using ha₂))
    let ι := (Embedding.induce B (G := G)).toHom
    refine ⟨ι w₂, w₂.property, fun i ↦ (r i).map ι,
      fun i ↦ (hr_path i).map hι_inj, fun i z hz ↦ ?_, fun i j hij z hz₁ hz₂ ↦ ?_⟩
    · obtain ⟨a, -, rfl⟩ := List.mem_map.mp ((Walk.support_map ι (r i)) ▸ hz); exact a.property
    · obtain ⟨a₁, ha₁, rfl⟩ := List.mem_map.mp ((Walk.support_map ι (r i)) ▸ hz₁)
      obtain ⟨a₂, ha₂, heq⟩ := List.mem_map.mp ((Walk.support_map ι (r j)) ▸ hz₂)
      have ha : a₂ = a₁ := Subtype.ext heq; subst ha
      exact congrArg Subtype.val (hr_disj i j hij a₂ ha₁ ha₂)
  · right
    by_cases hw3_q2 : w₃ ∈ q₂.support
    · cases hdrop : q₂.dropUntil w₃ hw3_q2 with
      | nil => exact (hw32 rfl).elim
      | @cons _ b _ hadj r₂ =>
        let S₁ : Set V := Subtype.val '' {z : ↥B | z ∈ p₀₁.support ∨ z ∈ r₂.support}
        let S₂ : Set V := Subtype.val ''
          {z : ↥B | z ∈ (q₂.takeUntil w₃ hw3_q2).support ∨ z ∈ q₃.support}
        have hr₂_sub : ∀ z ∈ r₂.support, z ∈ (q₂.dropUntil w₃ hw3_q2).support ∧ z ≠ w₃ := by
          intro z hz
          have hnd := (hq₂.dropUntil hw3_q2).support_nodup
          rw [hdrop, Walk.support_cons, List.nodup_cons] at hnd
          exact ⟨by rw [hdrop, Walk.support_cons]; exact List.mem_cons_of_mem _ hz,
            fun heq ↦ hnd.1 (heq ▸ hz)⟩
        have hdisj : Disjoint S₁ S₂ := by
          refine Set.disjoint_left.mpr ?_
          rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
          have hz : z₂ = z₁ := Subtype.ext heq; subst hz
          rcases hz₂ with hq2t | hq3
          · rcases hz₁ with hp | hr
            · have heq2 := hfirst₂ z₂ (q₂.support_takeUntil_subset_support hw3_q2 hq2t) hp
              exact hw32 (hpath_split hq₂ hw3_q2 (heq2 ▸ hq2t) (Walk.end_mem_support _)).symm
            · exact (hr₂_sub z₂ hr).2 (hpath_split hq₂ hw3_q2 hq2t (hr₂_sub z₂ hr).1)
          · have heq3 : z₂ = w₃ := hfirst₃ z₂ hq3 (hz₁.elim Or.inl fun hr ↦
              .inr (q₂.support_dropUntil_subset_support hw3_q2 (hr₂_sub z₂ hr).1))
            subst heq3
            exact hz₁.elim (fun hp ↦ hw32 (hfirst₂ z₂ hw3_q2 hp)) (fun hr ↦ (hr₂_sub z₂ hr).2 rfl)
        exact ⟨S₁, S₂, fun _ ⟨z, _, h⟩ ↦ h ▸ z.property, fun _ ⟨z, _, h⟩ ↦ h ▸ z.property, hdisj,
          connected_induce_union_walk_img p₀₁ r₂ hw₂_p₀₁ (Walk.end_mem_support r₂),
          connected_induce_union_walk_img (q₂.takeUntil w₃ hw3_q2) q₃
            (Walk.end_mem_support _) (Walk.end_mem_support _),
          ⟨b.val, ⟨b, .inr (Walk.start_mem_support r₂), rfl⟩,
            w₃.val, ⟨w₃, .inr (Walk.end_mem_support q₃), rfl⟩, hadj.symm⟩,
          0, 1, 2, 3, by decide,
          ⟨⟨y 0, hy 0⟩, .inl (Walk.start_mem_support _), rfl⟩,
          ⟨⟨y 1, hy 1⟩, .inl (Walk.end_mem_support _), rfl⟩,
          ⟨⟨y 2, hy 2⟩, .inl (Walk.start_mem_support _), rfl⟩,
          ⟨⟨y 3, hy 3⟩, .inr (Walk.start_mem_support _), rfl⟩⟩
    · have hw3_p01 : w₃ ∈ p₀₁.support := hw₃_hit.resolve_right hw3_q2
      have hq23_disj : ∀ z ∈ q₂.support, z ∉ q₃.support := fun z hz2 hz3 ↦
        hw3_q2 ((hfirst₃ z hz3 (.inr hz2)) ▸ hz2)
      have hsplit_mem : w₃ ∈ (p₀₁.takeUntil w₂ hw₂_p₀₁).support ∨
          w₃ ∈ (p₀₁.dropUntil w₂ hw₂_p₀₁).support := by
        have hm : w₃ ∈ ((p₀₁.takeUntil w₂ hw₂_p₀₁).append (p₀₁.dropUntil w₂ hw₂_p₀₁)).support :=
          (p₀₁.take_spec hw₂_p₀₁).symm ▸ hw3_p01
        exact (Walk.mem_support_append_iff _ _).mp hm
      rcases hsplit_mem with hw3_before | hw3_after
      · have hw2_drop : w₂ ∈ (p₀₁.dropUntil w₃ hw3_p01).support := by
          have hm : w₂ ∈ ((p₀₁.takeUntil w₃ hw3_p01).append (p₀₁.dropUntil w₃ hw3_p01)).support :=
            (p₀₁.take_spec hw3_p01).symm ▸ hw₂_p₀₁
          exact ((Walk.mem_support_append_iff _ _).mp hm).resolve_left fun ht ↦
            hw32 (mem_takeUntil_antisymm hw3_p01 hw₂_p₀₁ hw3_before ht)
        obtain ⟨S₁, S₂, h1, h2, hd, hc1, hc2, he, ha, hc, hb, hd'⟩ :=
          split_of_ordered_hits_on_path p₀₁ hp₀₁ q₃ q₂ hw3_p01 hw32 hw2_drop
            (fun z hz hp ↦ hfirst₃ z hz (.inl hp)) hfirst₂ (fun z hz3 hz2 ↦ hq23_disj z hz2 hz3)
        exact ⟨S₁, S₂, h1, h2, hd, hc1, hc2, he, 0, 3, 1, 2, by decide, ha, hc, hb, hd'⟩
      · obtain ⟨S₁, S₂, h1, h2, hd, hc1, hc2, he, ha, hc, hb, hd'⟩ :=
          split_of_ordered_hits_on_path p₀₁ hp₀₁ q₂ q₃ hw₂_p₀₁ (Ne.symm hw32) hw3_after
            hfirst₂ (fun z hz hp ↦ hfirst₃ z hz (.inl hp)) hq23_disj
        exact ⟨S₁, S₂, h1, h2, hd, hc1, hc2, he, 0, 2, 1, 3, by decide, ha, hc, hb, hd'⟩

/-- **standard Lean axioms $K_5$-minor dichotomy**: every simple graph containing $K_5$ as a
graph minor
contains either $K_5$ as a topological minor or $K_{3,3}$ as a graph minor. -/
theorem isTopologicalMinor_completeGraph_fin5_or_isMinor_completeBipartiteGraph_fin3
    {V : Type*} {G : SimpleGraph V} (h : IsMinor (completeGraph (Fin 5)) G) :
    IsTopologicalMinor (completeGraph (Fin 5)) G ∨
      IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  classical
  obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp h
  have hex : ∀ p : {q : Fin 5 × Fin 5 // q.1 < q.2},
      ∃ a ∈ B p.val.1, ∃ b ∈ B p.val.2, G.Adj a b := fun p ↦ hB.exists_adj (ne_of_lt p.property)
  let x : ∀ {u v : Fin 5}, u ≠ v → V := fun {u v} huv ↦
    if hlt : u < v then (hex ⟨(u, v), hlt⟩).choose
    else (hex ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) huv.symm⟩).choose_spec.2.choose
  have hx_mem : ∀ {u v : Fin 5} (huv : u ≠ v), x huv ∈ B u := fun {u v} huv ↦ by
    dsimp [x]; split_ifs with hlt
    · exact (hex ⟨(u, v), hlt⟩).choose_spec.1
    · exact (hex ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) huv.symm⟩).choose_spec.2.choose_spec.1
  have hx_adj : ∀ {u v : Fin 5} (huv : u ≠ v), G.Adj (x huv) (x huv.symm) := fun {u v} huv ↦ by
    dsimp [x]
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rw [dite_eq_left hlt, dite_eq_right (not_lt.mpr (le_of_lt hlt))]
      exact (hex ⟨(u, v), hlt⟩).choose_spec.2.choose_spec.2
    · rw [dite_eq_right (not_lt.mpr (le_of_lt hgt)), dite_eq_left hgt]
      exact (hex ⟨(v, u), hgt⟩).choose_spec.2.choose_spec.2.symm
  let y (i : Fin 5) (k : Fin 4) : V := x (i.succAbove_ne k).symm
  have hy (i : Fin 5) (k : Fin 4) : y i k ∈ B i := hx_mem (i.succAbove_ne k).symm
  have hdich (i : Fin 5) := exists_center_paths_or_split_fin4 (hB.connected i) (y i) (hy i)
  by_cases hsplit : ∃ i : Fin 5, ∃ (S₁ S₂ : Set V), S₁ ⊆ B i ∧ S₂ ⊆ B i ∧ Disjoint S₁ S₂ ∧
      (G.induce S₁).Connected ∧ (G.induce S₂).Connected ∧ (∃ a ∈ S₁, ∃ b ∈ S₂, G.Adj a b) ∧
      ∃ (k₁ k₂ l₁ l₂ : Fin 4), List.Nodup [k₁, k₂, l₁, l₂] ∧
        y i k₁ ∈ S₁ ∧ y i k₂ ∈ S₁ ∧ y i l₁ ∈ S₂ ∧ y i l₂ ∈ S₂
  · right
    obtain ⟨i₀, S₁, S₂, hS₁, hS₂, hSdisj, hS₁c, hS₂c, ⟨a₀, ha₀, b₀, hb₀, hab⟩,
      k₁, k₂, l₁, l₂, hnd, hk₁, hk₂, hl₁, hl₂⟩ := hsplit
    let u₁ := i₀.succAbove k₁; let u₂ := i₀.succAbove k₂
    let u₃ := i₀.succAbove l₁; let u₄ := i₀.succAbove l₂
    have hnd_u : List.Nodup [i₀, u₁, u₂, u₃, u₄] := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
      refine ⟨⟨(i₀.succAbove_ne k₁).symm, (i₀.succAbove_ne k₂).symm,
          (i₀.succAbove_ne l₁).symm, (i₀.succAbove_ne l₂).symm⟩,
        ⟨i₀.succAbove_right_injective.ne hnd.1.1, i₀.succAbove_right_injective.ne hnd.1.2.1,
          i₀.succAbove_right_injective.ne hnd.1.2.2⟩,
        ⟨i₀.succAbove_right_injective.ne hnd.2.1.1, i₀.succAbove_right_injective.ne hnd.2.1.2⟩,
        i₀.succAbove_right_injective.ne hnd.2.2.1, not_false, List.nodup_nil⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_u
    let M : Fin 3 ⊕ Fin 3 → Set V
      | Sum.inl 0 => S₂ | Sum.inl 1 => B u₁ | Sum.inl 2 => B u₂
      | Sum.inr 0 => S₁ | Sum.inr 1 => B u₃ | Sum.inr 2 => B u₄
    let tag : Fin 3 ⊕ Fin 3 → Fin 5
      | Sum.inl 0 => i₀ | Sum.inl 1 => u₁ | Sum.inl 2 => u₂
      | Sum.inr 0 => i₀ | Sum.inr 1 => u₃ | Sum.inr 2 => u₄
    have hM_sub : ∀ z, M z ⊆ B (tag z) := by
      rintro (a | a) <;> fin_cases a <;> first | exact hS₂ | exact hS₁ | exact Set.Subset.rfl
    refine (isMinor_iff _ _).mpr ⟨M, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · rintro (a | a) <;> fin_cases a <;> first | exact ⟨b₀, hb₀⟩ | exact ⟨a₀, ha₀⟩ |
        exact hB.nonempty _
    · rintro (a | a) <;> fin_cases a <;> first | exact hS₂c | exact hS₁c | exact hB.connected _
    · intro a b hab_ne
      by_cases htag : tag a = tag b
      · rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
          simp only [tag] at htag <;>
          first
          | exact (hab_ne rfl).elim
          | exact hSdisj | exact hSdisj.symm
          | exact (hnd_u.1.1 htag).elim | exact (hnd_u.1.1 htag.symm).elim
          | exact (hnd_u.1.2.1 htag).elim | exact (hnd_u.1.2.1 htag.symm).elim
          | exact (hnd_u.1.2.2.1 htag).elim | exact (hnd_u.1.2.2.1 htag.symm).elim
          | exact (hnd_u.1.2.2.2 htag).elim | exact (hnd_u.1.2.2.2 htag.symm).elim
          | exact (hnd_u.2.1.1 htag).elim | exact (hnd_u.2.1.1 htag.symm).elim
          | exact (hnd_u.2.1.2.1 htag).elim | exact (hnd_u.2.1.2.1 htag.symm).elim
          | exact (hnd_u.2.1.2.2 htag).elim | exact (hnd_u.2.1.2.2 htag.symm).elim
          | exact (hnd_u.2.2.1.1 htag).elim | exact (hnd_u.2.2.1.1 htag.symm).elim
          | exact (hnd_u.2.2.1.2 htag).elim | exact (hnd_u.2.2.1.2 htag.symm).elim
          | exact (hnd_u.2.2.2.1 htag).elim | exact (hnd_u.2.2.2.1 htag.symm).elim
      · exact (hB.disjoint htag).mono (hM_sub a) (hM_sub b)
    · have hpair : ∀ (a b : Fin 3), ∃ v₁ ∈ M (Sum.inl a), ∃ v₂ ∈ M (Sum.inr b), G.Adj v₁ v₂ := by
        intro a b; fin_cases a <;> fin_cases b
        · exact ⟨b₀, hb₀, a₀, ha₀, hab.symm⟩
        · exact ⟨y i₀ l₁, hl₁, x (i₀.succAbove_ne l₁), hx_mem (i₀.succAbove_ne l₁),
            hx_adj (i₀.succAbove_ne l₁).symm⟩
        · exact ⟨y i₀ l₂, hl₂, x (i₀.succAbove_ne l₂), hx_mem (i₀.succAbove_ne l₂),
            hx_adj (i₀.succAbove_ne l₂).symm⟩
        · exact ⟨x (i₀.succAbove_ne k₁), hx_mem (i₀.succAbove_ne k₁), y i₀ k₁, hk₁,
            hx_adj (i₀.succAbove_ne k₁)⟩
        · exact hB.exists_adj hnd_u.2.1.2.1
        · exact hB.exists_adj hnd_u.2.1.2.2
        · exact ⟨x (i₀.succAbove_ne k₂), hx_mem (i₀.succAbove_ne k₂), y i₀ k₂, hk₂,
            hx_adj (i₀.succAbove_ne k₂)⟩
        · exact hB.exists_adj hnd_u.2.2.1.1
        · exact hB.exists_adj hnd_u.2.2.1.2
      rintro (a | b) (a' | b') hadj
      · simp at hadj
      · exact hpair a b'
      · obtain ⟨v₁, hv₁, v₂, hv₂, h12⟩ := hpair a' b; exact ⟨v₂, hv₂, v₁, hv₁, h12.symm⟩
      · simp at hadj
  · left
    have hstar : ∀ i : Fin 5, ∃ (c : V), c ∈ B i ∧ ∃ q : ∀ k : Fin 4, G.Walk c (y i k),
        (∀ k, (q k).IsPath) ∧ (∀ k z, z ∈ (q k).support → z ∈ B i) ∧
        ∀ k₁ k₂, k₁ ≠ k₂ → ∀ z, z ∈ (q k₁).support → z ∈ (q k₂).support → z = c := fun i ↦
      (hdich i).resolve_right fun h ↦ hsplit ⟨i, h⟩
    let c (i : Fin 5) : V := (hstar i).choose
    have hc_mem (i : Fin 5) : c i ∈ B i := (hstar i).choose_spec.1
    let q (i : Fin 5) (k : Fin 4) : G.Walk (c i) (y i k) := (hstar i).choose_spec.2.choose k
    have hq_path (i : Fin 5) (k : Fin 4) : (q i k).IsPath := (hstar i).choose_spec.2.choose_spec.1 k
    have hq_B (i : Fin 5) (k : Fin 4) {z : V} (hz : z ∈ (q i k).support) : z ∈ B i :=
      (hstar i).choose_spec.2.choose_spec.2.1 k z hz
    have hq_disj (i : Fin 5) {k₁ k₂ : Fin 4} (hne : k₁ ≠ k₂) {z : V}
        (h1 : z ∈ (q i k₁).support) (h2 : z ∈ (q i k₂).support) : z = c i :=
      (hstar i).choose_spec.2.choose_spec.2.2 k₁ k₂ hne z h1 h2
    have hc_inj : Function.Injective c := fun i j hij ↦ by
      by_contra hne; exact Set.disjoint_left.mp (hB.disjoint hne) (hc_mem i) (hij ▸ hc_mem j)
    let idx {i j : Fin 5} (hij : i ≠ j) : Fin 4 := (Fin.exists_succAbove_eq hij.symm).choose
    have hidx {i j : Fin 5} (hij : i ≠ j) : i.succAbove (idx hij) = j :=
      (Fin.exists_succAbove_eq hij.symm).choose_spec
    have hidx_inj : ∀ {i j₁ j₂ : Fin 5} (h₁ : i ≠ j₁) (h₂ : i ≠ j₂),
        idx h₁ = idx h₂ → j₁ = j₂ := fun h₁ h₂ heq ↦ by rw [← hidx h₁, ← hidx h₂, heq]
    have hy_idx : ∀ {i j : Fin 5} (hij : i ≠ j), y i (idx hij) = x hij := fun {i j} hij ↦ by
      dsimp [y]; have h := hidx hij; generalize idx hij = k at h ⊢; subst h; rfl
    let q' {i j : Fin 5} (hij : i ≠ j) : G.Walk (c i) (x hij) :=
      (q i (idx hij)).copy rfl (hy_idx hij)
    have hq'_path : ∀ {i j : Fin 5} (hij : i ≠ j), (q' hij).IsPath := fun {i _} hij ↦ by
      simpa [q'] using hq_path i (idx hij)
    have hq'_B : ∀ {i j : Fin 5} (hij : i ≠ j) {z : V}, z ∈ (q' hij).support → z ∈ B i :=
      fun {i _} hij z hz ↦ hq_B i (idx hij) (by simpa [q'] using hz)
    let P : ∀ ⦃u v : Fin 5⦄, (completeGraph (Fin 5)).Adj u v → G.Walk (c u) (c v) :=
      fun u v huv ↦ (q' huv).append (Walk.cons (hx_adj huv) (q' huv.symm).reverse)
    have hP_sub : ∀ ⦃u v : Fin 5⦄ (huv : u ≠ v) {z : V}, z ∈ (P huv).support →
        (z ∈ (q' huv).support ∧ z ∈ B u) ∨ (z ∈ (q' huv.symm).support ∧ z ∈ B v) := by
      intro u v huv z hz
      dsimp [P] at hz
      rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons,
        Walk.support_reverse, List.mem_reverse] at hz
      rcases hz with h1 | rfl | h2
      · exact .inl ⟨h1, hq'_B huv h1⟩
      · exact .inl ⟨Walk.end_mem_support _, hq'_B huv (Walk.end_mem_support _)⟩
      · exact .inr ⟨h2, hq'_B huv.symm h2⟩
    refine (isTopologicalMinor_iff _ _).mpr ⟨c, IsTopologicalMinorModel.of_unsymmetrized hc_inj P
      (fun u v huv ↦ ?_) (fun u v huv w hw ↦ ?_) (fun u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂ ↦ ?_)⟩
    · have hdisj_uv := Set.disjoint_left.mp (hB.disjoint huv)
      have hrhs : (Walk.cons (hx_adj huv) (q' huv.symm).reverse).IsPath := by
        rw [Walk.cons_isPath_iff]
        refine ⟨(hq'_path huv.symm).reverse, fun hm ↦ ?_⟩
        rw [Walk.support_reverse, List.mem_reverse] at hm
        exact hdisj_uv (hq'_B huv (Walk.end_mem_support _)) (hq'_B huv.symm hm)
      rw [Walk.isPath_append']
      refine ⟨(hq'_path huv).dropLast, hrhs, fun z hz₁ hz₂ ↦ ?_⟩
      have hnd := (hq'_path huv).support_nodup
      have hlt : (q' huv).support.dropLast ++ [x huv] = (q' huv).support := by simp
      rw [← hlt, List.nodup_append] at hnd
      have hdrop : z ∈ (q' huv).support ∧ z ≠ x huv :=
        ⟨hlt ▸ List.mem_append_left _ hz₁,
          fun heq ↦ hnd.2.2 z hz₁ (x huv) (List.mem_singleton.mpr rfl) heq⟩
      rw [Walk.support_cons, List.mem_cons] at hz₂
      exact hz₂.elim (fun h ↦ hdrop.2 h) fun hz₂' ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hz₂'
        exact hdisj_uv (hq'_B huv hdrop.1) (hq'_B huv.symm hz₂')
    · rcases hP_sub huv hw with ⟨-, hBu⟩ | ⟨-, hBv⟩
      · left; by_contra hwu; exact Set.disjoint_left.mp (hB.disjoint hwu) (hc_mem w) hBu
      · right; by_contra hwv; exact Set.disjoint_left.mp (hB.disjoint hwv) (hc_mem w) hBv
    · rcases hP_sub h₁ hz₁ with ⟨hzq₁, hBu₁⟩ | ⟨hzq₁, hBv₁⟩ <;>
      rcases hP_sub h₂ hz₂ with ⟨hzq₂, hBu₂⟩ | ⟨hzq₂, hBv₂⟩
      · have hu : u₁ = u₂ := by
          by_contra h; exact Set.disjoint_left.mp (hB.disjoint h) hBu₁ hBu₂
        subst hu
        have hz := hq_disj u₁ (fun heq ↦ hne ((hidx_inj h₁ h₂ heq) ▸ rfl))
          (by simpa [q'] using hzq₁) (by simpa [q'] using hzq₂)
        exact ⟨.inl hz, .inl hz⟩
      · have hu : u₁ = v₂ := by
          by_contra h; exact Set.disjoint_left.mp (hB.disjoint h) hBu₁ hBv₂
        subst hu
        have hz := hq_disj u₁ (fun heq ↦ hne (by rw [hidx_inj h₁ h₂.symm heq]; exact Sym2.eq_swap))
          (by simpa [q'] using hzq₁) (by simpa [q'] using hzq₂)
        exact ⟨.inl hz, .inr hz⟩
      · have hv : v₁ = u₂ := by
          by_contra h; exact Set.disjoint_left.mp (hB.disjoint h) hBv₁ hBu₂
        subst hv
        have hz := hq_disj v₁ (fun heq ↦ hne (by rw [hidx_inj h₁.symm h₂ heq]; exact Sym2.eq_swap))
          (by simpa [q'] using hzq₁) (by simpa [q'] using hzq₂)
        exact ⟨.inr hz, .inl hz⟩
      · have hv : v₁ = v₂ := by
          by_contra h; exact Set.disjoint_left.mp (hB.disjoint h) hBv₁ hBv₂
        subst hv
        have hz := hq_disj v₁ (fun heq ↦ hne ((hidx_inj h₁.symm h₂.symm heq) ▸ rfl))
          (by simpa [q'] using hzq₁) (by simpa [q'] using hzq₂)
        exact ⟨.inr hz, .inr hz⟩

/-- No topologically planar simple graph contains $K_5$ (`completeGraph (Fin 5)`) as a graph
minor. -/
theorem IsTopologicallyPlanar.not_isMinor_completeGraph_fin5 {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) : ¬ IsMinor (completeGraph (Fin 5)) G := fun h ↦
  (isTopologicalMinor_completeGraph_fin5_or_isMinor_completeBipartiteGraph_fin3 h).elim
    hG.not_isTopologicalMinor_completeGraph_fin5
    hG.not_isMinor_completeBipartiteGraph_fin3

/-- Every topologically planar simple graph is Wagner-planar (excludes both $K_5$ and $K_{3,3}$ as
graph minors). -/
theorem IsTopologicallyPlanar.isWagnerPlanar {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) : G.IsWagnerPlanar :=
  ⟨hG.not_isMinor_completeGraph_fin5, hG.not_isMinor_completeBipartiteGraph_fin3⟩

/-- Every finite rectangular grid graph `Combinatorics.Grid.rectGridGraph m n` is Wagner-planar. -/
theorem isWagnerPlanar_rectGridGraph (m n : ℕ) :
    (Combinatorics.Grid.rectGridGraph m n).IsWagnerPlanar :=
  (isTopologicallyPlanar_rectGridGraph m n).isWagnerPlanar

end SimpleGraph
