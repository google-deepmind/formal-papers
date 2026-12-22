module

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.Basic
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisCollapse
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisComplex
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisContractibility
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisCubeComplex
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisCubes
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisJanuszkiewicz
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisQuotient
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisQuotientComplex
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisQuotientCovering
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisVcd
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.GromovHyperbolic
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.InversionMedian
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.Linearity
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.VirtualFibering
public import Mathlib.GroupTheory.FinitelyPresentedGroup

/-!
# Functoriality, Universal Presentation, Duality, and Finiteness of Right-Angled Artin Groups

Given simple graphs `Γ : SimpleGraph V` and `Δ : SimpleGraph W`, this file develops the explicit
edge-commutator presentation and universal homomorphism bijection for the Right-Angled Artin Group
`Γ.RightAngledArtinGroup`, covariant functoriality along graph homomorphisms, split-retract
injectivity along graph embeddings, surjectivity along spanning-subgraph inclusions, and group
isomorphisms along graph isomorphisms.

Building on `SimpleGraph.freeGroupEquivRightAngledArtinBot` and
`SimpleGraph.completeRightAngledArtinEquiv` from
`PaperLib.GroupTheory.Geometric.RightAngledArtin` and `SimpleGraph.join` from
`PaperLib.Combinatorics.StructuralDecomposition.Modular`, we establish
commutativity on complete graphs and the explicit free-abelian chain
`(⊤ : SimpleGraph V).RightAngledArtinGroup ≃* Abelianization (FreeGroup V) ≃*
Multiplicative (V →₀ ℤ)`, the exact commutation criterion
`Commute (Γ.raagGen u) (Γ.raagGen v) ↔ u = v ∨ Γ.Adj u v`, the exact commutativity characterization
`IsMulCommutative Γ.RightAngledArtinGroup ↔ Γ = ⊤`, the three-way equivalence between vertex
finiteness, finite generation, and finite presentation of `Γ.RightAngledArtinGroup`, and the
coproduct--product duality sending disjoint graph sums `Γ₁ ⊕g Γ₂` to free products `Monoid.Coprod`
and graph joins `Γ₁.join Γ₂` to direct products.

## Main declarations

* `SimpleGraph.RightAngledArtinGroup.commutatorRelators`,
  `SimpleGraph.RightAngledArtinGroup.presentedGroupEquiv`,
  `SimpleGraph.RightAngledArtinGroup.homEquiv`,
  `SimpleGraph.RightAngledArtinGroup.existsUnique_raagLift`: edge-commutator presentation and
  universal bijection `(Γ.RightAngledArtinGroup →* H) ≃
    {f : V → H // ∀ ⦃u v⦄, Γ.Adj u v → Commute (f u) (f v)}`.
* `SimpleGraph.RightAngledArtinGroup.mapHom`,
  `SimpleGraph.RightAngledArtinGroup.retractOfEmbedding`,
  `SimpleGraph.RightAngledArtinGroup.mapHom_toHom_injective`,
  `SimpleGraph.RightAngledArtinGroup.monoHom`,
  `SimpleGraph.RightAngledArtinGroup.monoHom_surjective`,
  `SimpleGraph.RightAngledArtinGroup.mapEquiv`: covariant functoriality on `→g`, split-retract
  injectivity on `↪g`, surjectivity on `≤`, and induced multiplicative equivalences on `≃g`.
* `SimpleGraph.RightAngledArtinGroup.commGroupTop`,
  `SimpleGraph.RightAngledArtinGroup.topEquivAbelianizationFreeGroup`,
  `SimpleGraph.RightAngledArtinGroup.abelianizationFreeGroupEquivFinsupp`,
  `SimpleGraph.RightAngledArtinGroup.commute_raagGen_iff`,
  `SimpleGraph.RightAngledArtinGroup.isMulCommutative_iff`: complete-graph commutativity, explicit
  abelianization chain to `Multiplicative (V →₀ ℤ)` coherent with
  `SimpleGraph.completeRightAngledArtinEquiv`, exact generator commutation, and abelian
  characterization.
* `SimpleGraph.RightAngledArtinGroup.instIsFinitelyPresented`,
  `SimpleGraph.RightAngledArtinGroup.instGroupFG`,
  `SimpleGraph.RightAngledArtinGroup.fg_iff_finite`,
  `SimpleGraph.RightAngledArtinGroup.isFinitelyPresented_iff_finite`,
  `SimpleGraph.RightAngledArtinGroup.finite_tfae`: equivalence of `Finite V`, `Group.FG`, and
  `Group.IsFinitelyPresented`, together with concrete positive and negative witnesses.
* `SimpleGraph.RightAngledArtinGroup.sumEquivCoprod`,
  `SimpleGraph.RightAngledArtinGroup.joinEquivProd`: coproduct--product duality for disjoint sums
  and joins (`SimpleGraph.join`, with complement duality `SimpleGraph.compl_join`, symmetry
  `SimpleGraph.Iso.joinComm`, and inclusions `SimpleGraph.Embedding.joinInl`,
  `SimpleGraph.Embedding.joinInr`) of simple graphs.
-/

public section

open TauCeti

namespace SimpleGraph

namespace RightAngledArtinGroup

/-! ### Edge-commutator presentation and universal bijection -/

section Presentation

variable {V H : Type*} [Group H]

/-- The set of edge-commutator relators `[u, v] = u * v * u⁻¹ * v⁻¹` in `FreeGroup V` indexed by
adjacent vertex pairs of `Γ`. -/
def commutatorRelators (Γ : SimpleGraph V) : Set (FreeGroup V) :=
  {w | ∃ u v : V, Γ.Adj u v ∧
    w = FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹}

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.commutatorRelators`. -/
theorem commutatorRelators_def (Γ : SimpleGraph V) :
    commutatorRelators Γ =
      {w | ∃ u v : V, Γ.Adj u v ∧
        w = FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹} := by
  rfl

/-- Membership characterization for `SimpleGraph.RightAngledArtinGroup.commutatorRelators`. -/
@[simp, grind =]
theorem mem_commutatorRelators_iff {Γ : SimpleGraph V} {w : FreeGroup V} :
    w ∈ commutatorRelators Γ ↔
      ∃ u v : V, Γ.Adj u v ∧
        w = FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹ :=
  Iff.rfl

private lemma commute_presentedGroup_of {Γ : SimpleGraph V} {u v : V} (h : Γ.Adj u v) :
    Commute (PresentedGroup.of (rels := commutatorRelators Γ) u)
      (PresentedGroup.of (rels := commutatorRelators Γ) v) := by
  rw [commute_iff_eq]
  have hmem :
      FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹ ∈
        commutatorRelators Γ :=
    ⟨u, v, h, rfl⟩
  have hmk := PresentedGroup.one_of_mem hmem
  simp only [map_mul, map_inv] at hmk
  change PresentedGroup.mk (commutatorRelators Γ) (FreeGroup.of u) *
      PresentedGroup.mk (commutatorRelators Γ) (FreeGroup.of v) =
    PresentedGroup.mk (commutatorRelators Γ) (FreeGroup.of v) *
      PresentedGroup.mk (commutatorRelators Γ) (FreeGroup.of u)
  exact mul_inv_eq_one.mp (by simpa [mul_assoc] using hmk)

private lemma lift_raagGen_commutatorRelators_eq_one (Γ : SimpleGraph V) :
    ∀ r ∈ commutatorRelators Γ, FreeGroup.lift Γ.raagGen r = 1 := by
  rintro r ⟨u, v, hadj, rfl⟩
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
  rw [(Γ.commute_raagGen_of_adj hadj).eq]
  group

/-- Canonical multiplicative isomorphism between the Right-Angled Artin Group
`Γ.RightAngledArtinGroup` and the edge-commutator presentation
`PresentedGroup (commutatorRelators Γ)`. -/
noncomputable def presentedGroupEquiv (Γ : SimpleGraph V) :
    Γ.RightAngledArtinGroup ≃* PresentedGroup (commutatorRelators Γ) :=
  MonoidHom.toMulEquiv
    (Γ.raagLift PresentedGroup.of fun h ↦ commute_presentedGroup_of h)
    (PresentedGroup.toGroup (lift_raagGen_commutatorRelators_eq_one Γ))
    (Γ.raag_hom_ext fun v ↦ by simp)
    (PresentedGroup.ext fun v ↦ by simp)

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.presentedGroupEquiv` as a monoid
homomorphism. -/
theorem presentedGroupEquiv_def (Γ : SimpleGraph V) :
    (presentedGroupEquiv Γ).toMonoidHom =
      Γ.raagLift PresentedGroup.of (fun {u v} h ↦ by
        rw [commute_iff_eq]
        have hmem :
            FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹ ∈
              commutatorRelators Γ :=
          ⟨u, v, h, rfl⟩
        have hmk := PresentedGroup.one_of_mem hmem
        simp only [map_mul, map_inv] at hmk
        change PresentedGroup.mk (commutatorRelators Γ) (FreeGroup.of u) *
            PresentedGroup.mk (commutatorRelators Γ) (FreeGroup.of v) =
          PresentedGroup.mk (commutatorRelators Γ) (FreeGroup.of v) *
            PresentedGroup.mk (commutatorRelators Γ) (FreeGroup.of u)
        exact mul_inv_eq_one.mp (by simpa [mul_assoc] using hmk)) := by
  rfl

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.presentedGroupEquiv` on a generator
`Γ.raagGen v`. -/
@[simp, grind =]
theorem presentedGroupEquiv_raagGen (Γ : SimpleGraph V) (v : V) :
    presentedGroupEquiv Γ (Γ.raagGen v) = PresentedGroup.of v := by
  simp [presentedGroupEquiv]

/-- Evaluating the inverse of `SimpleGraph.RightAngledArtinGroup.presentedGroupEquiv` on
`PresentedGroup.of v`. -/
@[simp, grind =]
theorem presentedGroupEquiv_symm_of (Γ : SimpleGraph V) (v : V) :
    (presentedGroupEquiv Γ).symm (PresentedGroup.of v) = Γ.raagGen v := by
  simp [presentedGroupEquiv]

/-- Universal bijection between group homomorphisms `Γ.RightAngledArtinGroup →* H` and functions
`V → H` sending adjacent vertices in `Γ` to commuting elements of `H`. -/
noncomputable def homEquiv (Γ : SimpleGraph V) :
    (Γ.RightAngledArtinGroup →* H) ≃
      {f : V → H // ∀ ⦃u v : V⦄, Γ.Adj u v → Commute (f u) (f v)} where
  toFun φ := ⟨fun v ↦ φ (Γ.raagGen v), fun _ _ hadj ↦ (Γ.commute_raagGen_of_adj hadj).map φ⟩
  invFun f := Γ.raagLift f.val fun hadj ↦ f.property hadj
  left_inv φ := Γ.raag_hom_ext fun v ↦ by simp
  right_inv f := Subtype.ext <| funext fun v ↦ by simp

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.homEquiv`. -/
theorem homEquiv_def (Γ : SimpleGraph V) (φ : Γ.RightAngledArtinGroup →* H) :
    homEquiv Γ φ =
      ⟨fun v ↦ φ (Γ.raagGen v), fun _ _ hadj ↦ (Γ.commute_raagGen_of_adj hadj).map φ⟩ := by
  rfl

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.homEquiv` at a vertex `v`. -/
@[simp, grind =]
theorem homEquiv_apply (Γ : SimpleGraph V) (φ : Γ.RightAngledArtinGroup →* H) (v : V) :
    (homEquiv Γ φ).val v = φ (Γ.raagGen v) := by
  rfl

/-- Evaluating the inverse of `SimpleGraph.RightAngledArtinGroup.homEquiv` yields
`SimpleGraph.raagLift`. -/
theorem homEquiv_symm_apply (Γ : SimpleGraph V)
    (f : {f : V → H // ∀ ⦃u v : V⦄, Γ.Adj u v → Commute (f u) (f v)}) :
    (homEquiv Γ).symm f = Γ.raagLift f.val (fun hadj ↦ f.property hadj) := by
  rfl

/-- Evaluating `(homEquiv Γ).symm f` on a vertex generator `Γ.raagGen v`. -/
@[simp, grind =]
theorem homEquiv_symm_raagGen (Γ : SimpleGraph V)
    (f : {f : V → H // ∀ ⦃u v : V⦄, Γ.Adj u v → Commute (f u) (f v)}) (v : V) :
    (homEquiv Γ).symm f (Γ.raagGen v) = f.val v := by
  rw [homEquiv_symm_apply, Γ.raagLift_raagGen]

/-- `SimpleGraph.RightAngledArtinGroup.homEquiv` sends the trivial homomorphism to the constant
identity map. -/
@[simp, grind =]
theorem homEquiv_one (Γ : SimpleGraph V) :
    homEquiv Γ (1 : Γ.RightAngledArtinGroup →* H) =
      ⟨fun _ ↦ 1, fun _ _ _ ↦ Commute.one_left 1⟩ := by
  rfl

/-- Universal existence and uniqueness for `Γ.RightAngledArtinGroup`: every family `f : V → H`
sending adjacent vertices to commuting elements extends to a unique group homomorphism
`φ : Γ.RightAngledArtinGroup →* H` satisfying `φ (Γ.raagGen v) = f v` for all `v : V`. -/
theorem existsUnique_raagLift (Γ : SimpleGraph V) (f : V → H)
    (hcomm : ∀ {u v : V}, Γ.Adj u v → Commute (f u) (f v)) :
    ∃! φ : Γ.RightAngledArtinGroup →* H, ∀ v : V, φ (Γ.raagGen v) = f v :=
  ⟨Γ.raagLift f hcomm, Γ.raagLift_raagGen f hcomm,
    fun _ hψ ↦ Γ.raag_hom_ext fun v ↦ (hψ v).trans (Γ.raagLift_raagGen f hcomm v).symm⟩

end Presentation

/-! ### Covariant functoriality on simple graphs (`→g`, `↪g`, `≤`, `≃g`) -/

section Functoriality

variable {U V W : Type*}

/-- Covariant group homomorphism `Γ.RightAngledArtinGroup →* Δ.RightAngledArtinGroup` induced by a
graph homomorphism `f : Γ →g Δ`. -/
noncomputable def mapHom {Γ : SimpleGraph V} {Δ : SimpleGraph W} (f : Γ →g Δ) :
    Γ.RightAngledArtinGroup →* Δ.RightAngledArtinGroup :=
  Γ.raagLift (fun v ↦ Δ.raagGen (f v)) fun hadj ↦ Δ.commute_raagGen_of_adj (f.map_adj hadj)

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.mapHom`. -/
theorem mapHom_def {Γ : SimpleGraph V} {Δ : SimpleGraph W} (f : Γ →g Δ) :
    mapHom f =
      Γ.raagLift (fun v ↦ Δ.raagGen (f v)) fun hadj ↦
        Δ.commute_raagGen_of_adj (f.map_adj hadj) := by
  rfl

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.mapHom` on a vertex generator `Γ.raagGen v`. -/
@[simp, grind =]
theorem mapHom_raagGen {Γ : SimpleGraph V} {Δ : SimpleGraph W} (f : Γ →g Δ) (v : V) :
    mapHom f (Γ.raagGen v) = Δ.raagGen (f v) :=
  Γ.raagLift_raagGen _ (fun hadj ↦ Δ.commute_raagGen_of_adj (f.map_adj hadj)) v

/-- The identity graph homomorphism induces the identity homomorphism on `RightAngledArtinGroup`. -/
@[simp, grind =]
theorem mapHom_id {Γ : SimpleGraph V} :
    mapHom (Hom.id : Γ →g Γ) = MonoidHom.id Γ.RightAngledArtinGroup :=
  Γ.raag_hom_ext fun v ↦ by simp

/-- Functoriality of `mapHom` under composition of graph homomorphisms. -/
theorem mapHom_comp {Γ₁ : SimpleGraph U} {Γ₂ : SimpleGraph V} {Γ₃ : SimpleGraph W}
    (g : Γ₂ →g Γ₃) (f : Γ₁ →g Γ₂) :
    mapHom (g.comp f) = (mapHom g).comp (mapHom f) :=
  Γ₁.raag_hom_ext fun u ↦ by simp

/-- Pointwise functoriality of `SimpleGraph.RightAngledArtinGroup.mapHom` under composition. -/
@[simp, grind =]
theorem mapHom_comp_apply {Γ₁ : SimpleGraph U} {Γ₂ : SimpleGraph V} {Γ₃ : SimpleGraph W}
    (g : Γ₂ →g Γ₃) (f : Γ₁ →g Γ₂) (x : Γ₁.RightAngledArtinGroup) :
    mapHom g (mapHom f x) = mapHom (g.comp f) x :=
  (DFunLike.congr_fun (mapHom_comp g f) x).symm

private noncomputable def retractEmbeddingGen {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (f : Γ ↪g Δ) (w : W) : Γ.RightAngledArtinGroup := by
  classical
  exact if hw : w ∈ Set.range f then Γ.raagGen (Classical.choose hw) else 1

private lemma retractEmbeddingGen_apply {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (f : Γ ↪g Δ) (v : V) :
    retractEmbeddingGen f (f v) = Γ.raagGen v := by
  classical
  have hv : f v ∈ Set.range f := ⟨v, rfl⟩
  simp only [retractEmbeddingGen, hv, ↓reduceDIte]
  exact congrArg Γ.raagGen (f.injective (Classical.choose_spec hv))

private lemma retractEmbeddingGen_of_notMem {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (f : Γ ↪g Δ) {w : W} (hw : w ∉ Set.range f) :
    retractEmbeddingGen f w = 1 := by
  classical
  simp [retractEmbeddingGen, hw]

private lemma retractEmbeddingGen_comm {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (f : Γ ↪g Δ) {w₁ w₂ : W} (hadj : Δ.Adj w₁ w₂) :
    Commute (retractEmbeddingGen f w₁) (retractEmbeddingGen f w₂) := by
  by_cases hw₁ : w₁ ∈ Set.range f
  · rcases hw₁ with ⟨v₁, rfl⟩
    by_cases hw₂ : w₂ ∈ Set.range f
    · rcases hw₂ with ⟨v₂, rfl⟩
      rw [retractEmbeddingGen_apply, retractEmbeddingGen_apply]
      exact Γ.commute_raagGen_of_adj (f.map_rel_iff.mp hadj)
    · rw [retractEmbeddingGen_of_notMem f hw₂]
      exact Commute.one_right _
  · rw [retractEmbeddingGen_of_notMem f hw₁]
    exact Commute.one_left _

/-- Canonical split retraction `Δ.RightAngledArtinGroup →* Γ.RightAngledArtinGroup` along a graph
embedding `f : Γ ↪g Δ`, sending `Δ.raagGen (f v)` to `Γ.raagGen v` and generators outside
`Set.range f` to `1`. -/
noncomputable def retractOfEmbedding {Γ : SimpleGraph V} {Δ : SimpleGraph W} (f : Γ ↪g Δ) :
    Δ.RightAngledArtinGroup →* Γ.RightAngledArtinGroup :=
  Δ.raagLift (retractEmbeddingGen f) fun hadj ↦ retractEmbeddingGen_comm f hadj

/-- Definitional formula for `SimpleGraph.RightAngledArtinGroup.retractOfEmbedding` on generators.
-/
theorem retractOfEmbedding_def {Γ : SimpleGraph V} {Δ : SimpleGraph W} (f : Γ ↪g Δ) (w : W) :
    retractOfEmbedding f (Δ.raagGen w) =
      by classical exact if hw : w ∈ Set.range f then Γ.raagGen (Classical.choose hw) else 1 :=
  Δ.raagLift_raagGen (retractEmbeddingGen f) (fun hadj ↦ retractEmbeddingGen_comm f hadj) w

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.retractOfEmbedding` on an embedded vertex
generator `Δ.raagGen (f v)`. -/
@[simp, grind =]
theorem retractOfEmbedding_raagGen_apply {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (f : Γ ↪g Δ) (v : V) :
    retractOfEmbedding f (Δ.raagGen (f v)) = Γ.raagGen v :=
  (Δ.raagLift_raagGen (retractEmbeddingGen f) (fun hadj ↦ retractEmbeddingGen_comm f hadj)
    (f v)).trans (retractEmbeddingGen_apply f v)

/-- `SimpleGraph.RightAngledArtinGroup.retractOfEmbedding` kills generators outside `Set.range f`.
-/
@[simp, grind =]
theorem retractOfEmbedding_raagGen_of_notMem {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (f : Γ ↪g Δ) {w : W} (hw : w ∉ Set.range f) :
    retractOfEmbedding f (Δ.raagGen w) = 1 :=
  (Δ.raagLift_raagGen (retractEmbeddingGen f) (fun hadj ↦ retractEmbeddingGen_comm f hadj) w).trans
    (retractEmbeddingGen_of_notMem f hw)

/-- `retractOfEmbedding f` is a left inverse to `mapHom f.toHom`. -/
@[simp, grind =]
theorem retractOfEmbedding_comp_mapHom {Γ : SimpleGraph V} {Δ : SimpleGraph W} (f : Γ ↪g Δ) :
    (retractOfEmbedding f).comp (mapHom f.toHom) = MonoidHom.id Γ.RightAngledArtinGroup :=
  Γ.raag_hom_ext fun v ↦ by simp

/-- Pointwise left-inverse identity for `retractOfEmbedding` and `mapHom`. -/
@[simp, grind =]
theorem retractOfEmbedding_mapHom_apply {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (f : Γ ↪g Δ) (x : Γ.RightAngledArtinGroup) :
    retractOfEmbedding f (mapHom f.toHom x) = x :=
  DFunLike.congr_fun (retractOfEmbedding_comp_mapHom f) x

/-- Every graph embedding `f : Γ ↪g Δ` (i.e. full induced subgraph embedding) induces an injective
homomorphism `Γ.RightAngledArtinGroup →* Δ.RightAngledArtinGroup`. -/
theorem mapHom_toHom_injective {Γ : SimpleGraph V} {Δ : SimpleGraph W} (f : Γ ↪g Δ) :
    Function.Injective (mapHom f.toHom) :=
  Function.LeftInverse.injective (retractOfEmbedding_mapHom_apply f)

/-- For every graph embedding `f : Γ ↪g Δ`, the canonical retraction `retractOfEmbedding f` is
surjective. -/
theorem retractOfEmbedding_surjective {Γ : SimpleGraph V} {Δ : SimpleGraph W} (f : Γ ↪g Δ) :
    Function.Surjective (retractOfEmbedding f) :=
  Function.RightInverse.surjective (retractOfEmbedding_mapHom_apply f)

/-- Quotient group homomorphism `Γ₁.RightAngledArtinGroup →* Γ₂.RightAngledArtinGroup` induced by
an edge-inclusion `h : Γ₁ ≤ Γ₂` on the same vertex set `V`. -/
noncomputable def monoHom {Γ₁ Γ₂ : SimpleGraph V} (h : Γ₁ ≤ Γ₂) :
    Γ₁.RightAngledArtinGroup →* Γ₂.RightAngledArtinGroup :=
  mapHom (Hom.ofLE h)

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.monoHom`. -/
theorem monoHom_def {Γ₁ Γ₂ : SimpleGraph V} (h : Γ₁ ≤ Γ₂) :
    monoHom h = mapHom (Hom.ofLE h) := by
  rfl

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.monoHom` on a vertex generator `Γ₁.raagGen v`. -/
@[simp, grind =]
theorem monoHom_raagGen {Γ₁ Γ₂ : SimpleGraph V} (h : Γ₁ ≤ Γ₂) (v : V) :
    monoHom h (Γ₁.raagGen v) = Γ₂.raagGen v :=
  mapHom_raagGen (Hom.ofLE h) v

/-- Reflexive graph inclusion induces the identity homomorphism under `monoHom`. -/
@[simp, grind =]
theorem monoHom_refl (Γ : SimpleGraph V) :
    monoHom (le_refl Γ) = MonoidHom.id Γ.RightAngledArtinGroup :=
  Γ.raag_hom_ext fun v ↦ by simp

/-- Functoriality of `monoHom` under transitivity of graph inclusion. -/
theorem monoHom_trans {Γ₁ Γ₂ Γ₃ : SimpleGraph V} (h₁₂ : Γ₁ ≤ Γ₂) (h₂₃ : Γ₂ ≤ Γ₃) :
    monoHom (h₁₂.trans h₂₃) = (monoHom h₂₃).comp (monoHom h₁₂) :=
  Γ₁.raag_hom_ext fun v ↦ by simp

/-- Adding edges on a fixed vertex set `V` induces a surjective homomorphism on Right-Angled Artin
Groups. -/
theorem monoHom_surjective {Γ₁ Γ₂ : SimpleGraph V} (h : Γ₁ ≤ Γ₂) :
    Function.Surjective (monoHom h) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  have hgen : Set.range Γ₂.raagGen ⊆ (monoHom h).range := by
    rintro _ ⟨v, rfl⟩
    exact ⟨Γ₁.raagGen v, monoHom_raagGen h v⟩
  have hcl := Subgroup.closure_le (K := (monoHom h).range).mpr hgen
  have hrange :
      Set.range Γ₂.raagGen = Set.range (ArtinGroup.gen Γ₂.rightAngledCoxeterMatrix) := by
    congr 1; funext v; exact Γ₂.raagGen_def v
  rwa [hrange, ArtinGroup.closure_range_gen] at hcl

/-- Non-injectivity witness for non-full graph homomorphisms: on `Fin 2`, the edge-inclusion map
`monoHom : A(⊥) →* A(⊤)` (`F₂ →* ℤ²`) is not injective. -/
theorem not_injective_monoHom_bot_top_fin_two :
    ¬ Function.Injective (monoHom (bot_le : (⊥ : SimpleGraph (Fin 2)) ≤ ⊤)) := by
  intro hinj
  apply SimpleGraph.not_commute_raagGen_bot_fin_two
  rw [commute_iff_eq]
  apply hinj
  simp only [map_mul, monoHom_raagGen]
  exact ((⊤ : SimpleGraph (Fin 2)).commute_raagGen_of_adj (by decide)).eq

/-- Multiplicative isomorphism `Γ₁.RightAngledArtinGroup ≃* Γ₂.RightAngledArtinGroup` induced by a
graph isomorphism `e : Γ₁ ≃g Γ₂`. -/
noncomputable def mapEquiv {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W} (e : Γ₁ ≃g Γ₂) :
    Γ₁.RightAngledArtinGroup ≃* Γ₂.RightAngledArtinGroup :=
  MonoidHom.toMulEquiv (mapHom e.toHom) (mapHom e.symm.toHom)
    (by rw [← mapHom_comp, Iso.symm_toHom_comp_toHom, mapHom_id])
    (by rw [← mapHom_comp, Iso.toHom_comp_symm_toHom, mapHom_id])

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.mapEquiv` as a monoid
homomorphism. -/
theorem mapEquiv_def {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W} (e : Γ₁ ≃g Γ₂) :
    (mapEquiv e).toMonoidHom = mapHom e.toHom := by
  rfl

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.mapEquiv` yields `mapHom e.toHom`. -/
@[simp, grind =]
theorem mapEquiv_apply {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (e : Γ₁ ≃g Γ₂) (x : Γ₁.RightAngledArtinGroup) :
    mapEquiv e x = mapHom e.toHom x := by
  rfl

/-- Evaluating the inverse of `SimpleGraph.RightAngledArtinGroup.mapEquiv` yields
`mapHom e.symm.toHom`. -/
@[grind =]
theorem mapEquiv_symm_apply {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (e : Γ₁ ≃g Γ₂) (y : Γ₂.RightAngledArtinGroup) :
    (mapEquiv e).symm y = mapHom e.symm.toHom y := by
  rfl

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.mapEquiv` on a vertex generator `Γ₁.raagGen v`. -/
theorem mapEquiv_raagGen {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W} (e : Γ₁ ≃g Γ₂) (v : V) :
    mapEquiv e (Γ₁.raagGen v) = Γ₂.raagGen (e v) :=
  mapHom_raagGen e.toHom v

/-- Evaluating the inverse of `SimpleGraph.RightAngledArtinGroup.mapEquiv` on a vertex generator
`Γ₂.raagGen w`. -/
theorem mapEquiv_symm_raagGen {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W} (e : Γ₁ ≃g Γ₂) (w : W) :
    (mapEquiv e).symm (Γ₂.raagGen w) = Γ₁.raagGen (e.symm w) :=
  mapHom_raagGen e.symm.toHom w

/-- The reflexive graph isomorphism induces the identity isomorphism on `RightAngledArtinGroup`. -/
@[simp, grind =]
theorem mapEquiv_refl {Γ : SimpleGraph V} :
    mapEquiv (Iso.refl : Γ ≃g Γ) = MulEquiv.refl Γ.RightAngledArtinGroup :=
  MulEquiv.toMonoidHom_injective <| Γ.raag_hom_ext fun v ↦ by simp

/-- Inverting a graph isomorphism inverts the induced `RightAngledArtinGroup` isomorphism. -/
@[simp, grind =]
theorem mapEquiv_symm {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W} (e : Γ₁ ≃g Γ₂) :
    (mapEquiv e).symm = mapEquiv e.symm := by
  rfl

/-- Compatibility of `mapEquiv` with relational composition `e₁.trans e₂`. -/
theorem mapEquiv_trans {Γ₁ : SimpleGraph U} {Γ₂ : SimpleGraph V} {Γ₃ : SimpleGraph W}
    (e₁ : Γ₁ ≃g Γ₂) (e₂ : Γ₂ ≃g Γ₃) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) :=
  MulEquiv.toMonoidHom_injective <| Γ₁.raag_hom_ext fun u ↦ by simp

/-- Compatibility of `mapEquiv` with categorical composition `Iso.comp e₂ e₁`. -/
theorem mapEquiv_comp {Γ₁ : SimpleGraph U} {Γ₂ : SimpleGraph V} {Γ₃ : SimpleGraph W}
    (e₂ : Γ₂ ≃g Γ₃) (e₁ : Γ₁ ≃g Γ₂) :
    mapEquiv (e₂.comp e₁) = (mapEquiv e₁).trans (mapEquiv e₂) :=
  mapEquiv_trans e₁ e₂

end Functoriality

/-! ### Extremes, exact generator commutation, abelian characterization, and finiteness -/

section ExtremesAndFiniteness

/-- Commutative group structure on the Right-Angled Artin Group of the complete graph
`⊤ : SimpleGraph V`. -/
@[instance_reducible]
noncomputable def commGroupTop (V : Type*) :
    CommGroup (⊤ : SimpleGraph V).RightAngledArtinGroup where
  mul_comm a b :=
    (SimpleGraph.completeRightAngledArtinEquiv (V := V)).injective <| by
      rw [map_mul, map_mul, mul_comm]

/-- Multiplication in `(⊤ : SimpleGraph V).RightAngledArtinGroup` is commutative. -/
instance instIsMulCommutativeTop (V : Type*) :
    IsMulCommutative (⊤ : SimpleGraph V).RightAngledArtinGroup :=
  ⟨⟨(commGroupTop V).mul_comm⟩⟩

/-- Explicit commutativity of multiplication on `(⊤ : SimpleGraph V).RightAngledArtinGroup`. -/
theorem mul_comm_of_top {V : Type*} (a b : (⊤ : SimpleGraph V).RightAngledArtinGroup) :
    a * b = b * a :=
  mul_comm' a b

/-- On the complete graph `⊤ : SimpleGraph V`, the Right-Angled Artin Group is canonically
isomorphic to the free abelian group `Abelianization (FreeGroup V)`. -/
noncomputable def topEquivAbelianizationFreeGroup (V : Type*) :
    (⊤ : SimpleGraph V).RightAngledArtinGroup ≃* Group.Abelianization (FreeGroup V) :=
  let _ : CommGroup (⊤ : SimpleGraph V).RightAngledArtinGroup := commGroupTop V
  MonoidHom.toMulEquiv
    ((⊤ : SimpleGraph V).raagLift (fun v ↦ Group.Abelianization.of (FreeGroup.of v))
      fun _ ↦ Commute.all _ _)
    (Group.Abelianization.lift (FreeGroup.lift (⊤ : SimpleGraph V).raagGen))
    ((⊤ : SimpleGraph V).raag_hom_ext fun v ↦ by simp)
    (by
      apply Group.Abelianization.hom_ext
      apply FreeGroup.ext_hom
      intro v
      simp)

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.topEquivAbelianizationFreeGroup`
as a monoid homomorphism. -/
theorem topEquivAbelianizationFreeGroup_def (V : Type*) :
    (topEquivAbelianizationFreeGroup V).toMonoidHom =
      (⊤ : SimpleGraph V).raagLift (fun v ↦ Group.Abelianization.of (FreeGroup.of v))
        (fun _ ↦ Commute.all _ _) := by
  rfl

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.topEquivAbelianizationFreeGroup` on a vertex
generator `raagGen v`. -/
@[simp, grind =]
theorem topEquivAbelianizationFreeGroup_raagGen {V : Type*} (v : V) :
    topEquivAbelianizationFreeGroup V ((⊤ : SimpleGraph V).raagGen v) =
      Group.Abelianization.of (FreeGroup.of v) := by
  change (topEquivAbelianizationFreeGroup V).toMonoidHom ((⊤ : SimpleGraph V).raagGen v) = _
  rw [topEquivAbelianizationFreeGroup_def, SimpleGraph.raagLift_raagGen]

/-- Evaluating the inverse of `SimpleGraph.RightAngledArtinGroup.topEquivAbelianizationFreeGroup`
on `Abelianization.of (FreeGroup.of v)`. -/
@[simp, grind =]
theorem topEquivAbelianizationFreeGroup_symm_of {V : Type*} (v : V) :
    (topEquivAbelianizationFreeGroup V).symm (Group.Abelianization.of (FreeGroup.of v)) =
      (⊤ : SimpleGraph V).raagGen v := by
  apply (topEquivAbelianizationFreeGroup V).injective
  simp

/-- Canonical multiplicative isomorphism between `Abelianization (FreeGroup V)` and the direct sum
`Multiplicative (V →₀ ℤ)` sending `[FreeGroup.of v]` to the standard basis element
`Multiplicative.ofAdd (Finsupp.single v 1)`. -/
noncomputable def abelianizationFreeGroupEquivFinsupp (V : Type*) :
    Group.Abelianization (FreeGroup V) ≃* Multiplicative (V →₀ ℤ) :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift
      (FreeGroup.lift fun v ↦ Multiplicative.ofAdd (Finsupp.single v (1 : ℤ))))
    (AddMonoidHom.toMultiplicativeLeft (Finsupp.liftAddHom fun v ↦
      zmultiplesHom (Additive (Group.Abelianization (FreeGroup V)))
        (Additive.ofMul (Group.Abelianization.of (FreeGroup.of v)))))
    (by
      apply Group.Abelianization.hom_ext
      apply FreeGroup.ext_hom
      intro v
      simp)
    (by
      apply MonoidHom.toAdditive.injective
      ext v
      simp)

/-- Definitional unfolding of
`SimpleGraph.RightAngledArtinGroup.abelianizationFreeGroupEquivFinsupp` as a monoid
homomorphism. -/
theorem abelianizationFreeGroupEquivFinsupp_def (V : Type*) :
    (abelianizationFreeGroupEquivFinsupp V).toMonoidHom =
      Group.Abelianization.lift
        (FreeGroup.lift fun v ↦ Multiplicative.ofAdd (Finsupp.single v (1 : ℤ))) := by
  rfl

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.abelianizationFreeGroupEquivFinsupp` on a
generator `Abelianization.of (FreeGroup.of v)`. -/
@[simp, grind =]
theorem abelianizationFreeGroupEquivFinsupp_of {V : Type*} (v : V) :
    abelianizationFreeGroupEquivFinsupp V (Group.Abelianization.of (FreeGroup.of v)) =
      Multiplicative.ofAdd (Finsupp.single v (1 : ℤ)) := by
  simp [abelianizationFreeGroupEquivFinsupp]

/-- Evaluating the inverse of
`SimpleGraph.RightAngledArtinGroup.abelianizationFreeGroupEquivFinsupp` on a single basis element.
-/
@[simp, grind =]
theorem abelianizationFreeGroupEquivFinsupp_symm_single {V : Type*} (v : V) (n : ℤ) :
    (abelianizationFreeGroupEquivFinsupp V).symm (Multiplicative.ofAdd (Finsupp.single v n)) =
      Group.Abelianization.of (FreeGroup.of v) ^ n := by
  simp [abelianizationFreeGroupEquivFinsupp]

/-- Coherence of the complete-graph abelianization chain: composing
`topEquivAbelianizationFreeGroup V` with `abelianizationFreeGroupEquivFinsupp V` yields
`SimpleGraph.completeRightAngledArtinEquiv`. -/
theorem topEquivAbelianizationFreeGroup_trans_abelianizationFreeGroupEquivFinsupp (V : Type*) :
    (topEquivAbelianizationFreeGroup V).trans (abelianizationFreeGroupEquivFinsupp V) =
      SimpleGraph.completeRightAngledArtinEquiv :=
  MulEquiv.toMonoidHom_injective <| (⊤ : SimpleGraph V).raag_hom_ext fun v ↦ by simp

/-- Exact generator commutation criterion in `Γ.RightAngledArtinGroup`: two standard generators
`Γ.raagGen u` and `Γ.raagGen v` commute if and only if `u = v` or `Γ.Adj u v`. -/
@[simp, grind =]
theorem commute_raagGen_iff {V : Type*} {Γ : SimpleGraph V} {u v : V} :
    Commute (Γ.raagGen u) (Γ.raagGen v) ↔ u = v ∨ Γ.Adj u v := by
  refine ⟨fun hcomm ↦ ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨huv, hnadj⟩
    classical
    let σ₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let f : V → Equiv.Perm (Fin 3) := fun x ↦
      if x = u then σ₀ else if x = v then σ₁ else 1
    have hfcomm : ∀ {x y : V}, Γ.Adj x y → Commute (f x) (f y) := by
      intro x y hxy
      by_cases hxu : x = u
      · have hyv : y ≠ v := fun h ↦ hnadj (hxu ▸ h ▸ hxy)
        have hyu : y ≠ u := fun h ↦ hxy.ne (hxu.trans h.symm)
        simp [f, hxu, hyu, hyv]
      · by_cases hxv : x = v
        · have hyu : y ≠ u := fun h ↦ hnadj (hxv ▸ h ▸ hxy).symm
          have hyv : y ≠ v := fun h ↦ hxy.ne (hxv.trans h.symm)
          simp [f, hxv, hyu, hyv]
        · simp [f, hxu, hxv]
    let φ := Γ.raagLift f hfcomm
    have hφ := hcomm.map φ
    rw [commute_iff_eq, Γ.raagLift_raagGen, Γ.raagLift_raagGen] at hφ
    have hfu : f u = σ₀ := by simp [f]
    have hfv : f v = σ₁ := by simp [f, Ne.symm huv]
    rw [hfu, hfv] at hφ
    have h0 := Equiv.Perm.ext_iff.mp hφ 0
    have h0' : (σ₀ * σ₁) 0 ≠ (σ₁ * σ₀) 0 := by decide
    exact h0' h0
  · rintro (rfl | hadj)
    · exact Commute.refl _
    · exact Γ.commute_raagGen_of_adj hadj

/-- Exact abelian characterization of Right-Angled Artin Groups: `Γ.RightAngledArtinGroup` has
commutative multiplication if and only if `Γ = ⊤`. -/
@[simp]
theorem isMulCommutative_iff {V : Type*} (Γ : SimpleGraph V) :
    IsMulCommutative Γ.RightAngledArtinGroup ↔ Γ = ⊤ := by
  refine ⟨fun hcomm ↦ ?_, fun htop ↦ htop ▸ inferInstance⟩
  ext u v
  simp only [top_adj]
  refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
  have hc : Commute (Γ.raagGen u) (Γ.raagGen v) := mul_comm' _ _
  exact (commute_raagGen_iff.mp hc).resolve_left huv

/-- For any finite vertex type `V`, the Right-Angled Artin Group `Γ.RightAngledArtinGroup` is
finitely presented. -/
instance instIsFinitelyPresented {V : Type*} [Finite V] (Γ : SimpleGraph V) :
    Group.IsFinitelyPresented Γ.RightAngledArtinGroup := by
  have hsub : commutatorRelators Γ ⊆
      Set.range (fun p : V × V ↦
        FreeGroup.of p.1 * FreeGroup.of p.2 * (FreeGroup.of p.1)⁻¹ * (FreeGroup.of p.2)⁻¹) := by
    rintro w ⟨u, v, -, rfl⟩
    exact ⟨(u, v), rfl⟩
  have _ : Finite (commutatorRelators Γ) := (Set.finite_range _).subset hsub
  exact Group.IsFinitelyPresented.equiv (presentedGroupEquiv Γ).symm

private lemma fg_of_isFinitelyPresented {G : Type*} [Group G] [hfp : Group.IsFinitelyPresented G] :
    Group.FG G := by
  classical
  obtain ⟨n, φ, hφ, -⟩ := hfp.out
  have _ : IsMulFG (FreeGroup (Fin n)) := by
    rw [Group.isMulFG_iff]
    refine ⟨Finset.univ.image FreeGroup.of, ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, FreeGroup.closure_range_of]
  exact IsMulFG.of_surjective φ hφ

/-- For any finite vertex type `V`, the Right-Angled Artin Group `Γ.RightAngledArtinGroup` is
finitely generated. -/
instance instGroupFG {V : Type*} [Finite V] (Γ : SimpleGraph V) :
    Group.FG Γ.RightAngledArtinGroup :=
  fg_of_isFinitelyPresented

/-- A Right-Angled Artin Group `Γ.RightAngledArtinGroup` is finitely generated if and only if its
vertex type `V` is finite. -/
@[simp]
theorem fg_iff_finite {V : Type*} (Γ : SimpleGraph V) :
    Group.FG Γ.RightAngledArtinGroup ↔ Finite V := by
  refine ⟨fun hfg ↦ ?_, fun hfin ↦ @instGroupFG V hfin Γ⟩
  classical
  obtain ⟨S, hS⟩ := Group.isMulFG_iff.mp hfg
  let U : Finset V := S.biUnion fun s ↦ (Γ.toFinsuppInt s).toAdd.support
  let H : Subgroup Γ.RightAngledArtinGroup :=
    { carrier := {g | ∀ w ∉ U, (Γ.toFinsuppInt g).toAdd w = 0}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb w hw ↦ by
        simp [map_mul, toAdd_mul, ha w hw, hb w hw]
      inv_mem' := fun {a} ha w hw ↦ by
        simp [map_inv, toAdd_inv, ha w hw] }
  have hSH : (S : Set Γ.RightAngledArtinGroup) ⊆ H := by
    intro s hs w hw
    change s ∈ S at hs
    by_contra hne
    exact hw (Finset.mem_biUnion.mpr ⟨s, hs, Finsupp.mem_support_iff.mpr hne⟩)
  have hle : Subgroup.closure (S : Set Γ.RightAngledArtinGroup) ≤ H :=
    (Subgroup.closure_le H).mpr hSH
  have hHtop : H = ⊤ := eq_top_iff.mpr (hS ▸ hle)
  have huniv : ∀ v : V, v ∈ U := by
    intro v
    by_contra hv
    have hmem : Γ.raagGen v ∈ H := hHtop ▸ Subgroup.mem_top _
    have h0 : (Γ.toFinsuppInt (Γ.raagGen v)).toAdd v = 0 := hmem v hv
    simp at h0
  exact @Finite.of_fintype V ⟨U, huniv⟩

/-- A Right-Angled Artin Group `Γ.RightAngledArtinGroup` is finitely presented if and only if its
vertex type `V` is finite. -/
@[simp]
theorem isFinitelyPresented_iff_finite {V : Type*} (Γ : SimpleGraph V) :
    Group.IsFinitelyPresented Γ.RightAngledArtinGroup ↔ Finite V :=
  ⟨fun _ ↦ (fg_iff_finite Γ).mp fg_of_isFinitelyPresented,
    fun hfin ↦ @instIsFinitelyPresented V hfin Γ⟩

/-- Three-way equivalence of finiteness conditions for a Right-Angled Artin Group `A(Γ)`:
1. The vertex set `V` is finite.
2. `A(Γ)` is finitely generated (`Group.FG`).
3. `A(Γ)` is finitely presented (`Group.IsFinitelyPresented`). -/
theorem finite_tfae {V : Type*} (Γ : SimpleGraph V) :
    List.TFAE [Finite V, Group.FG Γ.RightAngledArtinGroup,
      Group.IsFinitelyPresented Γ.RightAngledArtinGroup] := by
  tfae_have 1 ↔ 2 := (fg_iff_finite Γ).symm
  tfae_have 1 ↔ 3 := (isFinitelyPresented_iff_finite Γ).symm
  tfae_finish

/-- Concrete positive finiteness witness on a `[Nontrivial]` graph carrier: the Right-Angled Artin
Group of `⊥ : SimpleGraph (Fin 2)` is finitely presented. -/
theorem isFinitelyPresented_fin_two :
    Group.IsFinitelyPresented (⊥ : SimpleGraph (Fin 2)).RightAngledArtinGroup :=
  inferInstance

/-- Concrete negative finiteness witness: the Right-Angled Artin Group of `⊥ : SimpleGraph ℕ` is not
finitely generated. -/
theorem not_fg_nat : ¬ Group.FG (⊥ : SimpleGraph ℕ).RightAngledArtinGroup := by
  rw [fg_iff_finite]
  exact Infinite.not_finite

/-- Concrete negative finite-presentation witness: the Right-Angled Artin Group of
`⊥ : SimpleGraph ℕ` is not finitely presented. -/
theorem not_isFinitelyPresented_nat :
    ¬ Group.IsFinitelyPresented (⊥ : SimpleGraph ℕ).RightAngledArtinGroup := by
  rw [isFinitelyPresented_iff_finite]
  exact Infinite.not_finite

end ExtremesAndFiniteness

/-! ### Coproduct--product duality for disjoint sums and joins of simple graphs -/

section SumAndJoin

variable {V W : Type*}

private lemma sumToCoprodGen_comm (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) {x y : V ⊕ W}
    (hadj : (Γ₁ ⊕g Γ₂).Adj x y) :
    Commute
      (Sum.elim (fun v ↦ Monoid.Coprod.inl (Γ₁.raagGen v))
        (fun w ↦ Monoid.Coprod.inr (Γ₂.raagGen w)) x)
      (Sum.elim (fun v ↦ Monoid.Coprod.inl (Γ₁.raagGen v))
        (fun w ↦ Monoid.Coprod.inr (Γ₂.raagGen w)) y) := by
  rcases x with u | u <;> rcases y with v | v
  · exact (Γ₁.commute_raagGen_of_adj (sum_adj_inl.mp hadj)).map Monoid.Coprod.inl
  · exact False.elim (not_adj_sum_inl_inr u v hadj)
  · exact False.elim (not_adj_sum_inl_inr v u hadj.symm)
  · exact (Γ₂.commute_raagGen_of_adj (sum_adj_inr.mp hadj)).map Monoid.Coprod.inr

private noncomputable def sumToCoprodHom (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) :
    (Γ₁ ⊕g Γ₂).RightAngledArtinGroup →*
      Monoid.Coprod Γ₁.RightAngledArtinGroup Γ₂.RightAngledArtinGroup :=
  (Γ₁ ⊕g Γ₂).raagLift
    (Sum.elim (fun v ↦ Monoid.Coprod.inl (Γ₁.raagGen v))
      (fun w ↦ Monoid.Coprod.inr (Γ₂.raagGen w)))
    (fun hadj ↦ sumToCoprodGen_comm Γ₁ Γ₂ hadj)

@[simp]
private lemma sumToCoprodHom_raagGen_inl (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) (v : V) :
    sumToCoprodHom Γ₁ Γ₂ ((Γ₁ ⊕g Γ₂).raagGen (Sum.inl v)) =
      Monoid.Coprod.inl (Γ₁.raagGen v) := by
  simp [sumToCoprodHom]

@[simp]
private lemma sumToCoprodHom_raagGen_inr (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) (w : W) :
    sumToCoprodHom Γ₁ Γ₂ ((Γ₁ ⊕g Γ₂).raagGen (Sum.inr w)) =
      Monoid.Coprod.inr (Γ₂.raagGen w) := by
  simp [sumToCoprodHom]

/-- The Right-Angled Artin Group of a disjoint sum `Γ₁ ⊕g Γ₂` is canonically isomorphic to the
group coproduct (free product) `Monoid.Coprod Γ₁.RightAngledArtinGroup Γ₂.RightAngledArtinGroup`. -/
noncomputable def sumEquivCoprod (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) :
    (Γ₁ ⊕g Γ₂).RightAngledArtinGroup ≃*
      Monoid.Coprod Γ₁.RightAngledArtinGroup Γ₂.RightAngledArtinGroup :=
  MonoidHom.toMulEquiv
    (sumToCoprodHom Γ₁ Γ₂)
    (Monoid.Coprod.lift (mapHom Embedding.sumInl.toHom) (mapHom Embedding.sumInr.toHom))
    ((Γ₁ ⊕g Γ₂).raag_hom_ext <| by
      rintro (v | w) <;> simp [MonoidHom.comp_apply])
    (Monoid.Coprod.hom_ext
      (Γ₁.raag_hom_ext fun v ↦ by simp [MonoidHom.comp_apply])
      (Γ₂.raag_hom_ext fun w ↦ by simp [MonoidHom.comp_apply]))

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.sumEquivCoprod` as a monoid
homomorphism. -/
theorem sumEquivCoprod_def (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) :
    (sumEquivCoprod Γ₁ Γ₂).toMonoidHom =
      (Γ₁ ⊕g Γ₂).raagLift
        (Sum.elim (fun v ↦ Monoid.Coprod.inl (Γ₁.raagGen v))
          (fun w ↦ Monoid.Coprod.inr (Γ₂.raagGen w)))
        (fun {x y} hadj ↦ by
          rcases x with u | u <;> rcases y with v | v
          · exact (Γ₁.commute_raagGen_of_adj (sum_adj_inl.mp hadj)).map Monoid.Coprod.inl
          · exact False.elim (not_adj_sum_inl_inr u v hadj)
          · exact False.elim (not_adj_sum_inl_inr v u hadj.symm)
          · exact (Γ₂.commute_raagGen_of_adj (sum_adj_inr.mp hadj)).map Monoid.Coprod.inr) := by
  rfl

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.sumEquivCoprod` on a left-summand generator. -/
@[simp, grind =]
theorem sumEquivCoprod_raagGen_inl (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) (v : V) :
    sumEquivCoprod Γ₁ Γ₂ ((Γ₁ ⊕g Γ₂).raagGen (Sum.inl v)) =
      Monoid.Coprod.inl (Γ₁.raagGen v) := by
  simp [sumEquivCoprod]

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.sumEquivCoprod` on a right-summand generator. -/
@[simp, grind =]
theorem sumEquivCoprod_raagGen_inr (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) (w : W) :
    sumEquivCoprod Γ₁ Γ₂ ((Γ₁ ⊕g Γ₂).raagGen (Sum.inr w)) =
      Monoid.Coprod.inr (Γ₂.raagGen w) := by
  simp [sumEquivCoprod]

/-- Evaluating the inverse of `SimpleGraph.RightAngledArtinGroup.sumEquivCoprod` on a left
coproduct factor. -/
@[simp, grind =]
theorem sumEquivCoprod_symm_inl (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W)
    (x : Γ₁.RightAngledArtinGroup) :
    (sumEquivCoprod Γ₁ Γ₂).symm (Monoid.Coprod.inl x) = mapHom Embedding.sumInl.toHom x := by
  simp [sumEquivCoprod]

/-- Evaluating the inverse of `SimpleGraph.RightAngledArtinGroup.sumEquivCoprod` on a right
coproduct factor. -/
@[simp, grind =]
theorem sumEquivCoprod_symm_inr (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W)
    (y : Γ₂.RightAngledArtinGroup) :
    (sumEquivCoprod Γ₁ Γ₂).symm (Monoid.Coprod.inr y) = mapHom Embedding.sumInr.toHom y := by
  simp [sumEquivCoprod]

private lemma commute_mapHom_joinInl_joinInr (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W)
    (x : Γ₁.RightAngledArtinGroup) (y : Γ₂.RightAngledArtinGroup) :
    Commute (mapHom (Embedding.joinInl (G := Γ₁) (H := Γ₂)).toHom x)
      (mapHom (Embedding.joinInr (G := Γ₁) (H := Γ₂)).toHom y) := by
  refine ArtinGroup.gen_induction_on (M := Γ₁.rightAngledCoxeterMatrix)
    (p := fun a ↦ Commute (mapHom (Embedding.joinInl (G := Γ₁) (H := Γ₂)).toHom a)
      (mapHom (Embedding.joinInr (G := Γ₁) (H := Γ₂)).toHom y))
    x
    (fun v ↦ ?_)
    (by rw [map_one]; exact Commute.one_left _)
    (fun a b ha hb ↦ by rw [map_mul]; exact ha.mul_left hb)
    (fun a ha ↦ by rw [map_inv]; exact ha.inv_left)
  rw [← Γ₁.raagGen_def, mapHom_raagGen, Embedding.coe_toHom, Embedding.joinInl_apply]
  refine ArtinGroup.gen_induction_on (M := Γ₂.rightAngledCoxeterMatrix)
    (p := fun b ↦ Commute ((Γ₁.join Γ₂).raagGen (Sum.inl v))
      (mapHom (Embedding.joinInr (G := Γ₁) (H := Γ₂)).toHom b))
    y
    (fun w ↦ ?_)
    (by rw [map_one]; exact Commute.one_right _)
    (fun a b ha hb ↦ by rw [map_mul]; exact ha.mul_right hb)
    (fun a ha ↦ by rw [map_inv]; exact ha.inv_right)
  rw [← Γ₂.raagGen_def, mapHom_raagGen, Embedding.coe_toHom, Embedding.joinInr_apply]
  exact (Γ₁.join Γ₂).commute_raagGen_of_adj (join_adj_inl_inr v w)

private lemma joinToProdGen_comm (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) {x y : V ⊕ W}
    (hadj : (Γ₁.join Γ₂).Adj x y) :
    Commute
      (Sum.elim (fun v ↦ (Γ₁.raagGen v, (1 : Γ₂.RightAngledArtinGroup)))
        (fun w ↦ ((1 : Γ₁.RightAngledArtinGroup), Γ₂.raagGen w)) x)
      (Sum.elim (fun v ↦ (Γ₁.raagGen v, (1 : Γ₂.RightAngledArtinGroup)))
        (fun w ↦ ((1 : Γ₁.RightAngledArtinGroup), Γ₂.raagGen w)) y) := by
  rcases x with u | u <;> rcases y with v | v
  · exact Commute.prod (Γ₁.commute_raagGen_of_adj (join_adj_inl.mp hadj)) (Commute.refl 1)
  · exact Commute.prod (Commute.one_right _) (Commute.one_left _)
  · exact Commute.prod (Commute.one_left _) (Commute.one_right _)
  · exact Commute.prod (Commute.refl 1) (Γ₂.commute_raagGen_of_adj (join_adj_inr.mp hadj))

private noncomputable def joinToProdHom (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) :
    (Γ₁.join Γ₂).RightAngledArtinGroup →*
      Γ₁.RightAngledArtinGroup × Γ₂.RightAngledArtinGroup :=
  (Γ₁.join Γ₂).raagLift
    (Sum.elim (fun v ↦ (Γ₁.raagGen v, 1)) (fun w ↦ (1, Γ₂.raagGen w)))
    (fun hadj ↦ joinToProdGen_comm Γ₁ Γ₂ hadj)

@[simp]
private lemma joinToProdHom_raagGen_inl (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) (v : V) :
    joinToProdHom Γ₁ Γ₂ ((Γ₁.join Γ₂).raagGen (Sum.inl v)) = (Γ₁.raagGen v, 1) := by
  simp [joinToProdHom]

@[simp]
private lemma joinToProdHom_raagGen_inr (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) (w : W) :
    joinToProdHom Γ₁ Γ₂ ((Γ₁.join Γ₂).raagGen (Sum.inr w)) = (1, Γ₂.raagGen w) := by
  simp [joinToProdHom]

private noncomputable def joinProdFrom (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) :
    Γ₁.RightAngledArtinGroup × Γ₂.RightAngledArtinGroup →*
      (Γ₁.join Γ₂).RightAngledArtinGroup where
  toFun p :=
    mapHom (Embedding.joinInl (G := Γ₁) (H := Γ₂)).toHom p.1 *
      mapHom (Embedding.joinInr (G := Γ₁) (H := Γ₂)).toHom p.2
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    calc
      mapHom (Embedding.joinInl (G := Γ₁) (H := Γ₂)).toHom p.1 *
          mapHom (Embedding.joinInl (G := Γ₁) (H := Γ₂)).toHom q.1 *
          (mapHom (Embedding.joinInr (G := Γ₁) (H := Γ₂)).toHom p.2 *
            mapHom (Embedding.joinInr (G := Γ₁) (H := Γ₂)).toHom q.2)
        = mapHom (Embedding.joinInl (G := Γ₁) (H := Γ₂)).toHom p.1 *
            (mapHom (Embedding.joinInl (G := Γ₁) (H := Γ₂)).toHom q.1 *
              mapHom (Embedding.joinInr (G := Γ₁) (H := Γ₂)).toHom p.2) *
            mapHom (Embedding.joinInr (G := Γ₁) (H := Γ₂)).toHom q.2 := by group
      _ = mapHom (Embedding.joinInl (G := Γ₁) (H := Γ₂)).toHom p.1 *
            (mapHom (Embedding.joinInr (G := Γ₁) (H := Γ₂)).toHom p.2 *
              mapHom (Embedding.joinInl (G := Γ₁) (H := Γ₂)).toHom q.1) *
            mapHom (Embedding.joinInr (G := Γ₁) (H := Γ₂)).toHom q.2 := by
          rw [(commute_mapHom_joinInl_joinInr Γ₁ Γ₂ q.1 p.2).eq]
      _ = mapHom (Embedding.joinInl (G := Γ₁) (H := Γ₂)).toHom p.1 *
            mapHom (Embedding.joinInr (G := Γ₁) (H := Γ₂)).toHom p.2 *
            (mapHom (Embedding.joinInl (G := Γ₁) (H := Γ₂)).toHom q.1 *
              mapHom (Embedding.joinInr (G := Γ₁) (H := Γ₂)).toHom q.2) := by group

private lemma joinToProdHom_joinProdFrom (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W)
    (x : Γ₁.RightAngledArtinGroup) (y : Γ₂.RightAngledArtinGroup) :
    joinToProdHom Γ₁ Γ₂ (joinProdFrom Γ₁ Γ₂ (x, y)) = (x, y) := by
  have hx :
      (joinToProdHom Γ₁ Γ₂).comp (mapHom (Embedding.joinInl (G := Γ₁) (H := Γ₂)).toHom) =
        MonoidHom.inl _ _ :=
    Γ₁.raag_hom_ext fun v ↦ by simp
  have hy :
      (joinToProdHom Γ₁ Γ₂).comp (mapHom (Embedding.joinInr (G := Γ₁) (H := Γ₂)).toHom) =
        MonoidHom.inr _ _ :=
    Γ₂.raag_hom_ext fun w ↦ by simp
  have hx' := DFunLike.congr_fun hx x
  have hy' := DFunLike.congr_fun hy y
  simp only [joinProdFrom, MonoidHom.coe_mk, OneHom.coe_mk, map_mul]
  simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply] at hx' hy'
  rw [hx', hy', Prod.mk_mul_mk, mul_one, one_mul]

/-- The Right-Angled Artin Group of a graph join `Γ₁.join Γ₂` is canonically isomorphic to the
direct product `Γ₁.RightAngledArtinGroup × Γ₂.RightAngledArtinGroup`. -/
noncomputable def joinEquivProd (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) :
    (Γ₁.join Γ₂).RightAngledArtinGroup ≃*
      Γ₁.RightAngledArtinGroup × Γ₂.RightAngledArtinGroup :=
  MonoidHom.toMulEquiv
    (joinToProdHom Γ₁ Γ₂)
    (joinProdFrom Γ₁ Γ₂)
    ((Γ₁.join Γ₂).raag_hom_ext <| by
      rintro (v | w) <;> simp [joinProdFrom, MonoidHom.comp_apply])
    (MonoidHom.ext fun ⟨x, y⟩ ↦ joinToProdHom_joinProdFrom Γ₁ Γ₂ x y)

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.joinEquivProd` as a monoid
homomorphism. -/
theorem joinEquivProd_def (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) :
    (joinEquivProd Γ₁ Γ₂).toMonoidHom =
      (Γ₁.join Γ₂).raagLift
        (Sum.elim (fun v ↦ (Γ₁.raagGen v, 1)) (fun w ↦ (1, Γ₂.raagGen w)))
        (fun {x y} hadj ↦ by
          rcases x with u | u <;> rcases y with v | v
          · exact Commute.prod (Γ₁.commute_raagGen_of_adj (join_adj_inl.mp hadj)) (Commute.refl 1)
          · exact Commute.prod (Commute.one_right _) (Commute.one_left _)
          · exact Commute.prod (Commute.one_left _) (Commute.one_right _)
          · exact Commute.prod (Commute.refl 1)
              (Γ₂.commute_raagGen_of_adj (join_adj_inr.mp hadj))) := by
  rfl

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.joinEquivProd` on a left-summand generator. -/
@[simp, grind =]
theorem joinEquivProd_raagGen_inl (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) (v : V) :
    joinEquivProd Γ₁ Γ₂ ((Γ₁.join Γ₂).raagGen (Sum.inl v)) = (Γ₁.raagGen v, 1) := by
  simp [joinEquivProd]

/-- Evaluating `SimpleGraph.RightAngledArtinGroup.joinEquivProd` on a right-summand generator. -/
@[simp, grind =]
theorem joinEquivProd_raagGen_inr (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W) (w : W) :
    joinEquivProd Γ₁ Γ₂ ((Γ₁.join Γ₂).raagGen (Sum.inr w)) = (1, Γ₂.raagGen w) := by
  simp [joinEquivProd]

/-- Evaluating the inverse of `SimpleGraph.RightAngledArtinGroup.joinEquivProd` on a pair `p`. -/
@[simp, grind =]
theorem joinEquivProd_symm_apply (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W)
    (p : Γ₁.RightAngledArtinGroup × Γ₂.RightAngledArtinGroup) :
    (joinEquivProd Γ₁ Γ₂).symm p =
      mapHom (Embedding.joinInl (G := Γ₁) (H := Γ₂)).toHom p.1 *
        mapHom (Embedding.joinInr (G := Γ₁) (H := Γ₂)).toHom p.2 := by
  rfl

/-- Evaluating the inverse of `SimpleGraph.RightAngledArtinGroup.joinEquivProd` on `(x, 1)`. -/
theorem joinEquivProd_symm_inl (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W)
    (x : Γ₁.RightAngledArtinGroup) :
    (joinEquivProd Γ₁ Γ₂).symm (x, 1) =
      mapHom (Embedding.joinInl (G := Γ₁) (H := Γ₂)).toHom x := by
  simp

/-- Evaluating the inverse of `SimpleGraph.RightAngledArtinGroup.joinEquivProd` on `(1, y)`. -/
theorem joinEquivProd_symm_inr (Γ₁ : SimpleGraph V) (Γ₂ : SimpleGraph W)
    (y : Γ₂.RightAngledArtinGroup) :
    (joinEquivProd Γ₁ Γ₂).symm (1, y) =
      mapHom (Embedding.joinInr (G := Γ₁) (H := Γ₂)).toHom y := by
  simp

end SumAndJoin

end RightAngledArtinGroup

end SimpleGraph
