module

public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.GroupTheory.RightAngledArtin.Functoriality

/-!
# Elementary Automorphisms and Pure Symmetric Subgroups of Right-Angled Artin Groups

For a simple graph `Γ : SimpleGraph V` on an arbitrary vertex type `V`, this module introduces the
closed star `closedStar Γ v`, deleted star `deletedStar Γ v`, elementary automorphisms of
`Γ.RightAngledArtinGroup` (generator inversions via `SimpleGraph.inversionAction`, graph
automorphisms `graphAutHom`, left and right transvections `leftTransvection` and
`rightTransvection`, and partial conjugations `partialConj`), and the pure symmetric automorphism
and outer automorphism subgroups `pureSymmetricAutSubgroup Γ` ($\mathrm{PSA}(A(\Gamma))$) and
`pureSymmetricOuterSubgroup Γ` ($\mathrm{PSO}(A(\Gamma))$).

We establish the structural properties of $\mathrm{PSA}(A(\Gamma))$ and
$\mathrm{PSO}(A(\Gamma))$: inclusion of inner automorphisms and partial conjugations, index
equality `index_pureSymmetricOuterSubgroup_eq`, trivial action on abelianization, normalization by
generator inversions and graph automorphisms, injectivity and trivial intersection of the
semidirect product `InversionGraphAutSemidirect Γ`, and invariance under graph isomorphisms
`pureSymmetricOuterCongr`.

## Main declarations

- `SimpleGraph.RightAngledArtinGroup.closedStar`, `SimpleGraph.RightAngledArtinGroup.deletedStar`,
  `SimpleGraph.RightAngledArtinGroup.deletedStarComponent`,
  `SimpleGraph.RightAngledArtinGroup.deletedStarComponentSet`: closed stars, deleted stars, and
  connected components of `Γ - st(v)`.
- `SimpleGraph.RightAngledArtinGroup.generatorInversion`,
  `SimpleGraph.RightAngledArtinGroup.graphAutHom`,
  `SimpleGraph.RightAngledArtinGroup.leftTransvection`,
  `SimpleGraph.RightAngledArtinGroup.rightTransvection`,
  `SimpleGraph.RightAngledArtinGroup.partialConj`: elementary automorphisms of `A(Γ)`.
- `SimpleGraph.RightAngledArtinGroup.pureSymmetricAutSubgroup`,
  `SimpleGraph.RightAngledArtinGroup.pureSymmetricOuterSubgroup`,
  `SimpleGraph.RightAngledArtinGroup.index_pureSymmetricOuterSubgroup_eq`: pure symmetric
  subgroups `PSA(A(Γ))` and `PSO(A(Γ))` with equal indices in `Aut(A(Γ))` and `Out(A(Γ))`.
- `SimpleGraph.RightAngledArtinGroup.abelianizationRepr`,
  `SimpleGraph.RightAngledArtinGroup.outAbelianizationRepr`,
  `SimpleGraph.RightAngledArtinGroup.pureSymmetricAutSubgroup_le_ker_abelianizationRepr`,
  `SimpleGraph.RightAngledArtinGroup.pureSymmetricOuterSubgroup_le_ker_outAbelianizationRepr`:
  abelianization representation and trivial action of `PSA(A(Γ))` / `PSO(A(Γ))`.
- `SimpleGraph.RightAngledArtinGroup.graphAutZModAction`,
  `SimpleGraph.RightAngledArtinGroup.InversionGraphAutSemidirect`,
  `SimpleGraph.RightAngledArtinGroup.inversionGraphAutHom`,
  `SimpleGraph.RightAngledArtinGroup.inversionGraphAutOutHom`,
  `SimpleGraph.RightAngledArtinGroup.pureSymmetricOuterCongr`: normalization, semidirect product
  embedding, trivial intersection with `PSA` / `PSO`, and graph-isomorphism functoriality.

## References

* Manuel Wiedmer, *Right-angled Artin groups as finite-index subgroups of their outer
  automorphism groups*, arXiv:2209.02033 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace SimpleGraph

namespace RightAngledArtinGroup

section StarsAndComponents

variable {V : Type*}

/-- The closed star `st_Γ(v) = {v} ∪ lk_Γ(v)` of a vertex `v` in `Γ`. -/
def closedStar (Γ : SimpleGraph V) (v : V) : Set V :=
  insert v (Γ.neighborSet v)

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.closedStar`. -/
theorem closedStar_def (Γ : SimpleGraph V) (v : V) :
    closedStar Γ v = insert v (Γ.neighborSet v) := rfl

/-- Membership characterization for `SimpleGraph.RightAngledArtinGroup.closedStar`. -/
@[simp, grind =]
theorem mem_closedStar_iff {Γ : SimpleGraph V} {v w : V} :
    w ∈ closedStar Γ v ↔ w = v ∨ Γ.Adj v w := Iff.rfl

/-- Every vertex belongs to its own closed star. -/
theorem self_mem_closedStar (Γ : SimpleGraph V) (v : V) : v ∈ closedStar Γ v :=
  Set.mem_insert v (Γ.neighborSet v)

/-- The deleted star `Γ - st_Γ(v)` realized as the induced subgraph on `(closedStar Γ v)ᶜ`. -/
def deletedStar (Γ : SimpleGraph V) (v : V) : SimpleGraph ((closedStar Γ v)ᶜ : Set V) :=
  Γ.induce (closedStar Γ v)ᶜ

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.deletedStar`. -/
theorem deletedStar_def (Γ : SimpleGraph V) (v : V) :
    deletedStar Γ v = Γ.induce (closedStar Γ v)ᶜ := rfl

/-- Adjacency characterization for `SimpleGraph.RightAngledArtinGroup.deletedStar`. -/
@[simp, grind =]
theorem deletedStar_adj {Γ : SimpleGraph V} {v : V} {x y : ((closedStar Γ v)ᶜ : Set V)} :
    (deletedStar Γ v).Adj x y ↔ Γ.Adj x.val y.val := Iff.rfl

/-- The connected component `[w]_v` of `Γ - st_Γ(v)` containing `w ∉ closedStar Γ v`. -/
def deletedStarComponent (Γ : SimpleGraph V) (v : V) {w : V} (hw : w ∉ closedStar Γ v) :
    (deletedStar Γ v).ConnectedComponent :=
  (deletedStar Γ v).connectedComponentMk ⟨w, hw⟩

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.deletedStarComponent`. -/
theorem deletedStarComponent_def (Γ : SimpleGraph V) (v : V) {w : V}
    (hw : w ∉ closedStar Γ v) :
    deletedStarComponent Γ v hw = (deletedStar Γ v).connectedComponentMk ⟨w, hw⟩ := rfl

/-- The ambient vertex subset `Set V` of a connected component `C` of `deletedStar Γ v`. -/
def deletedStarComponentSet (Γ : SimpleGraph V) (v : V)
    (C : (deletedStar Γ v).ConnectedComponent) : Set V :=
  {u : V | ∃ hu : u ∉ closedStar Γ v, (deletedStar Γ v).connectedComponentMk ⟨u, hu⟩ = C}

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.deletedStarComponentSet`. -/
theorem deletedStarComponentSet_def (Γ : SimpleGraph V) (v : V)
    (C : (deletedStar Γ v).ConnectedComponent) :
    deletedStarComponentSet Γ v C =
      {u : V | ∃ hu : u ∉ closedStar Γ v, (deletedStar Γ v).connectedComponentMk ⟨u, hu⟩ = C} := rfl

/-- Membership characterization for `deletedStarComponentSet`. -/
@[simp, grind =]
theorem mem_deletedStarComponentSet_iff {Γ : SimpleGraph V} {v u : V}
    {C : (deletedStar Γ v).ConnectedComponent} :
    u ∈ deletedStarComponentSet Γ v C ↔
      ∃ hu : u ∉ closedStar Γ v, (deletedStar Γ v).connectedComponentMk ⟨u, hu⟩ = C := Iff.rfl

/-- Any vertex `w ∉ closedStar Γ v` belongs to its own component `deletedStarComponent Γ v hw`. -/
theorem mem_deletedStarComponentSet_self (Γ : SimpleGraph V) (v : V) {w : V}
    (hw : w ∉ closedStar Γ v) :
    w ∈ deletedStarComponentSet Γ v (deletedStarComponent Γ v hw) := ⟨hw, rfl⟩

/-- Every connected component of `deletedStar Γ v` has a nonempty vertex subset in `V`. -/
theorem deletedStarComponentSet_nonempty (Γ : SimpleGraph V) (v : V)
    (C : (deletedStar Γ v).ConnectedComponent) :
    (deletedStarComponentSet Γ v C).Nonempty := by
  obtain ⟨⟨u, hu⟩, hC⟩ := C.exists_rep; exact ⟨u, hu, hC⟩

/-- Vertices in `deletedStarComponentSet Γ v C` lie outside `closedStar Γ v`. -/
theorem notMem_closedStar_of_mem_deletedStarComponentSet {Γ : SimpleGraph V} {v u : V}
    {C : (deletedStar Γ v).ConnectedComponent} (hu : u ∈ deletedStarComponentSet Γ v C) :
    u ∉ closedStar Γ v := hu.1

/-- Distinct connected components of `deletedStar Γ v` have distinct vertex sets in `V`. -/
@[simp]
theorem deletedStarComponentSet_eq_iff {Γ : SimpleGraph V} {v : V}
    {C₁ C₂ : (deletedStar Γ v).ConnectedComponent} :
    deletedStarComponentSet Γ v C₁ = deletedStarComponentSet Γ v C₂ ↔ C₁ = C₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨u, hu₁, hC₁⟩ := deletedStarComponentSet_nonempty Γ v C₁
  obtain ⟨_, hC₂⟩ := (h ▸ ⟨hu₁, hC₁⟩ : u ∈ deletedStarComponentSet Γ v C₂)
  exact hC₁.symm.trans hC₂

/-- Any `Γ`-edge crossing the boundary of a connected component `C` of `deletedStar Γ v` has its
exterior endpoint in `Γ.neighborSet v`. -/
theorem adj_deletedStarComponentSet_of_notMem {Γ : SimpleGraph V} {v x y : V}
    {C : (deletedStar Γ v).ConnectedComponent}
    (hx : x ∈ deletedStarComponentSet Γ v C) (hy : y ∉ deletedStarComponentSet Γ v C)
    (hxy : Γ.Adj x y) :
    y ∈ Γ.neighborSet v := by
  obtain ⟨hx_out, hxC⟩ := hx
  have hy_in : y ∈ closedStar Γ v := by
    by_contra hy_out
    have hadj : (deletedStar Γ v).Adj ⟨x, hx_out⟩ ⟨y, hy_out⟩ := hxy
    exact hy ⟨hy_out, (ConnectedComponent.sound hadj.reachable).symm.trans hxC⟩
  rcases mem_closedStar_iff.mp hy_in with rfl | hvy
  · exact (hx_out (mem_closedStar_iff.mpr (Or.inr hxy.symm))).elim
  · exact hvy

end StarsAndComponents

section ElementaryAutomorphisms

variable {V : Type*}

/-- The single-generator inversion `I_v : A(Γ) ≃* A(Γ)` sending `Γ.raagGen v ↦ (Γ.raagGen v)⁻¹`
and fixing `Γ.raagGen u` for `u ≠ v`, defined via `SimpleGraph.inversionAction`. -/
def generatorInversion (Γ : SimpleGraph V) (v : V) : MulAut Γ.RightAngledArtinGroup := by
  classical
  exact Γ.inversionAction (Multiplicative.ofAdd (fun u ↦ if u = v then 1 else 0))

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.generatorInversion`. -/
theorem generatorInversion_def (Γ : SimpleGraph V) (v : V) :
    generatorInversion Γ v = by
      classical
      exact Γ.inversionAction (Multiplicative.ofAdd (fun u ↦ if u = v then 1 else 0)) := rfl

/-- `generatorInversion Γ v` inverts `Γ.raagGen v`. -/
@[simp, grind =]
theorem generatorInversion_raagGen_self (Γ : SimpleGraph V) (v : V) :
    generatorInversion Γ v (Γ.raagGen v) = (Γ.raagGen v)⁻¹ := by
  classical
  change Γ.inversionAction (Multiplicative.ofAdd (fun u ↦ if u = v then 1 else 0))
    (Γ.raagGen v) = _
  exact Γ.inversionAction_raagGen_of_ne_zero _ (by simp)

/-- `generatorInversion Γ v` fixes `Γ.raagGen u` when `u ≠ v`. -/
@[simp, grind =]
theorem generatorInversion_raagGen_of_ne (Γ : SimpleGraph V) {u v : V} (huv : u ≠ v) :
    generatorInversion Γ v (Γ.raagGen u) = Γ.raagGen u := by
  classical
  change Γ.inversionAction (Multiplicative.ofAdd (fun w ↦ if w = v then 1 else 0))
    (Γ.raagGen u) = _
  exact Γ.inversionAction_raagGen_of_eq_zero _ (by simp [huv])

/-- Every generator inversion is an involution (`(generatorInversion Γ v).symm = _`). -/
@[simp, grind =]
theorem generatorInversion_symm (Γ : SimpleGraph V) (v : V) :
    (generatorInversion Γ v).symm = generatorInversion Γ v := by
  apply MulEquiv.toMonoidHom_injective
  refine Γ.raag_hom_ext fun u ↦ (generatorInversion Γ v).injective ?_
  by_cases huv : u = v <;> simp [huv]

/-- Canonical group homomorphism `Aut(Γ) →* Aut(A(Γ))` sending each graph automorphism
`σ : Γ ≃g Γ` to the induced RAAG automorphism `mapEquiv σ`. -/
def graphAutHom (Γ : SimpleGraph V) : (Γ ≃g Γ) →* MulAut Γ.RightAngledArtinGroup where
  toFun σ := mapEquiv σ
  map_one' := mapEquiv_refl
  map_mul' σ₁ σ₂ := by
    ext x; change mapEquiv (σ₂.trans σ₁) x = mapEquiv σ₁ (mapEquiv σ₂ x); simp [mapEquiv_trans]

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.graphAutHom`. -/
theorem graphAutHom_def (Γ : SimpleGraph V) (σ : Γ ≃g Γ) :
    graphAutHom Γ σ = mapEquiv σ := rfl

/-- Evaluating `graphAutHom Γ σ` on a vertex generator `Γ.raagGen v`. -/
@[simp, grind =]
theorem graphAutHom_raagGen (Γ : SimpleGraph V) (σ : Γ ≃g Γ) (v : V) :
    graphAutHom Γ σ (Γ.raagGen v) = Γ.raagGen (σ v) :=
  mapEquiv_raagGen σ v

/-- Evaluating `(graphAutHom Γ σ).symm` on a vertex generator `Γ.raagGen v`. -/
@[simp, grind =]
theorem graphAutHom_symm_raagGen (Γ : SimpleGraph V) (σ : Γ ≃g Γ) (v : V) :
    (graphAutHom Γ σ).symm (Γ.raagGen v) = Γ.raagGen (σ.symm v) :=
  mapEquiv_symm_raagGen σ v

private lemma transvection_comm (Γ : SimpleGraph V) {u v : V}
    (hsub : Γ.neighborSet u ⊆ closedStar Γ v) (leftSide inv : Bool) {x y : V}
    (hadj : Γ.Adj x y) :
    Commute
      (by classical exact if x = u then
          if leftSide then Γ.raagGen v ^ (if inv then (-1 : ℤ) else 1) * Γ.raagGen u
          else Γ.raagGen u * Γ.raagGen v ^ (if inv then (-1 : ℤ) else 1)
        else Γ.raagGen x)
      (by classical exact if y = u then
          if leftSide then Γ.raagGen v ^ (if inv then (-1 : ℤ) else 1) * Γ.raagGen u
          else Γ.raagGen u * Γ.raagGen v ^ (if inv then (-1 : ℤ) else 1)
        else Γ.raagGen y) := by
  classical
  have hcomm_y : ∀ z, Γ.Adj u z →
      Commute (Γ.raagGen v ^ (if inv then (-1 : ℤ) else 1)) (Γ.raagGen z) := fun z huz ↦ by
    rcases mem_closedStar_iff.mp (hsub huz) with rfl | hvz
    · exact (Commute.refl _).zpow_left _
    · exact (Γ.commute_raagGen_of_adj hvz).zpow_left _
  by_cases hxu : x = u <;> by_cases hyu : y = u
  · subst hxu; subst hyu; exact (Γ.loopless.irrefl _ hadj).elim
  · subst hxu; simp only [↓reduceIte, hyu]
    have h1 := hcomm_y y hadj; have h2 := Γ.commute_raagGen_of_adj hadj
    cases leftSide <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact h2.mul_left h1
    · exact h1.mul_left h2
  · subst hyu; simp only [hxu, ↓reduceIte]
    have h1 := (hcomm_y x hadj.symm).symm; have h2 := Γ.commute_raagGen_of_adj hadj
    cases leftSide <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact h2.mul_right h1
    · exact h1.mul_right h2
  · simp only [hxu, hyu, ↓reduceIte]; exact Γ.commute_raagGen_of_adj hadj

/-- The `Γ`-legal left transvection `T^l_{u, v} : A(Γ) ≃* A(Γ)` for distinct vertices `u ≠ v`
with `lk(u) ⊆ st(v)`, sending `Γ.raagGen u ↦ Γ.raagGen v * Γ.raagGen u` and fixing all other
generators. -/
def leftTransvection (Γ : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (hsub : Γ.neighborSet u ⊆ closedStar Γ v) : MulAut Γ.RightAngledArtinGroup :=
  MonoidHom.toMulEquiv
    (Γ.raagLift
      (fun w ↦ by classical exact if w = u then Γ.raagGen v * Γ.raagGen u else Γ.raagGen w)
      fun {x y} hadj ↦ by simpa using transvection_comm Γ hsub true false hadj)
    (Γ.raagLift
      (fun w ↦ by classical exact if w = u then (Γ.raagGen v)⁻¹ * Γ.raagGen u else Γ.raagGen w)
      fun {x y} hadj ↦ by simpa using transvection_comm Γ hsub true true hadj)
    (Γ.raag_hom_ext fun w ↦ by
      classical by_cases hwu : w = u; · subst hwu; simp [huv.symm]
      · simp [hwu])
    (Γ.raag_hom_ext fun w ↦ by
      classical by_cases hwu : w = u; · subst hwu; simp [huv.symm]
      · simp [hwu])

/-- `leftTransvection Γ huv hsub` sends `Γ.raagGen u` to `Γ.raagGen v * Γ.raagGen u`. -/
@[simp, grind =]
theorem leftTransvection_raagGen_self (Γ : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (hsub : Γ.neighborSet u ⊆ closedStar Γ v) :
    leftTransvection Γ huv hsub (Γ.raagGen u) = Γ.raagGen v * Γ.raagGen u := by
  classical simp [leftTransvection]

/-- `leftTransvection Γ huv hsub` fixes `Γ.raagGen w` for `w ≠ u`. -/
@[simp, grind =]
theorem leftTransvection_raagGen_of_ne (Γ : SimpleGraph V) {u v w : V} (huv : u ≠ v)
    (hsub : Γ.neighborSet u ⊆ closedStar Γ v) (hwu : w ≠ u) :
    leftTransvection Γ huv hsub (Γ.raagGen w) = Γ.raagGen w := by
  classical simp [leftTransvection, hwu]

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.leftTransvection` on a
generator. -/
theorem leftTransvection_def (Γ : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (hsub : Γ.neighborSet u ⊆ closedStar Γ v) (w : V) :
    leftTransvection Γ huv hsub (Γ.raagGen w) =
      by classical exact if w = u then Γ.raagGen v * Γ.raagGen u else Γ.raagGen w := by
  classical by_cases hw : w = u <;> simp [hw]

/-- `(leftTransvection Γ huv hsub).symm` sends `Γ.raagGen u` to `(Γ.raagGen v)⁻¹ * Γ.raagGen u`. -/
@[simp, grind =]
theorem leftTransvection_symm_raagGen_self (Γ : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (hsub : Γ.neighborSet u ⊆ closedStar Γ v) :
    (leftTransvection Γ huv hsub).symm (Γ.raagGen u) = (Γ.raagGen v)⁻¹ * Γ.raagGen u := by
  apply (leftTransvection Γ huv hsub).injective; simp [huv.symm]

/-- `(leftTransvection Γ huv hsub).symm` fixes `Γ.raagGen w` for `w ≠ u`. -/
@[simp, grind =]
theorem leftTransvection_symm_raagGen_of_ne (Γ : SimpleGraph V) {u v w : V} (huv : u ≠ v)
    (hsub : Γ.neighborSet u ⊆ closedStar Γ v) (hwu : w ≠ u) :
    (leftTransvection Γ huv hsub).symm (Γ.raagGen w) = Γ.raagGen w := by
  apply (leftTransvection Γ huv hsub).injective; simp [hwu]

/-- The `Γ`-legal right transvection `T^r_{u, v} : A(Γ) ≃* A(Γ)` for distinct vertices `u ≠ v`
with `lk(u) ⊆ st(v)`, sending `Γ.raagGen u ↦ Γ.raagGen u * Γ.raagGen v` and fixing all other
generators. -/
def rightTransvection (Γ : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (hsub : Γ.neighborSet u ⊆ closedStar Γ v) : MulAut Γ.RightAngledArtinGroup :=
  MonoidHom.toMulEquiv
    (Γ.raagLift
      (fun w ↦ by classical exact if w = u then Γ.raagGen u * Γ.raagGen v else Γ.raagGen w)
      fun {x y} hadj ↦ by simpa using transvection_comm Γ hsub false false hadj)
    (Γ.raagLift
      (fun w ↦ by classical exact if w = u then Γ.raagGen u * (Γ.raagGen v)⁻¹ else Γ.raagGen w)
      fun {x y} hadj ↦ by simpa using transvection_comm Γ hsub false true hadj)
    (Γ.raag_hom_ext fun w ↦ by
      classical by_cases hwu : w = u; · subst hwu; simp [huv.symm]
      · simp [hwu])
    (Γ.raag_hom_ext fun w ↦ by
      classical by_cases hwu : w = u; · subst hwu; simp [huv.symm]
      · simp [hwu])

/-- `rightTransvection Γ huv hsub` sends `Γ.raagGen u` to `Γ.raagGen u * Γ.raagGen v`. -/
@[simp, grind =]
theorem rightTransvection_raagGen_self (Γ : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (hsub : Γ.neighborSet u ⊆ closedStar Γ v) :
    rightTransvection Γ huv hsub (Γ.raagGen u) = Γ.raagGen u * Γ.raagGen v := by
  classical simp [rightTransvection]

/-- `rightTransvection Γ huv hsub` fixes `Γ.raagGen w` for `w ≠ u`. -/
@[simp, grind =]
theorem rightTransvection_raagGen_of_ne (Γ : SimpleGraph V) {u v w : V} (huv : u ≠ v)
    (hsub : Γ.neighborSet u ⊆ closedStar Γ v) (hwu : w ≠ u) :
    rightTransvection Γ huv hsub (Γ.raagGen w) = Γ.raagGen w := by
  classical simp [rightTransvection, hwu]

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.rightTransvection` on a
generator. -/
theorem rightTransvection_def (Γ : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (hsub : Γ.neighborSet u ⊆ closedStar Γ v) (w : V) :
    rightTransvection Γ huv hsub (Γ.raagGen w) =
      by classical exact if w = u then Γ.raagGen u * Γ.raagGen v else Γ.raagGen w := by
  classical by_cases hw : w = u <;> simp [hw]

/-- `(rightTransvection Γ huv hsub).symm` sends `Γ.raagGen u` to
`Γ.raagGen u * (Γ.raagGen v)⁻¹`. -/
@[simp, grind =]
theorem rightTransvection_symm_raagGen_self (Γ : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (hsub : Γ.neighborSet u ⊆ closedStar Γ v) :
    (rightTransvection Γ huv hsub).symm (Γ.raagGen u) = Γ.raagGen u * (Γ.raagGen v)⁻¹ := by
  apply (rightTransvection Γ huv hsub).injective; simp [huv.symm]

/-- `(rightTransvection Γ huv hsub).symm` fixes `Γ.raagGen w` for `w ≠ u`. -/
@[simp, grind =]
theorem rightTransvection_symm_raagGen_of_ne (Γ : SimpleGraph V) {u v w : V} (huv : u ≠ v)
    (hsub : Γ.neighborSet u ⊆ closedStar Γ v) (hwu : w ≠ u) :
    (rightTransvection Γ huv hsub).symm (Γ.raagGen w) = Γ.raagGen w := by
  apply (rightTransvection Γ huv hsub).injective; simp [hwu]

private lemma partialConj_comm (Γ : SimpleGraph V) (v : V)
    (A : (deletedStar Γ v).ConnectedComponent) (k : ℤ) {x y : V} (hxy : Γ.Adj x y) :
    Commute
      (by
        classical
        exact if x ∈ deletedStarComponentSet Γ v A then
          Γ.raagGen v ^ k * Γ.raagGen x * (Γ.raagGen v ^ k)⁻¹
        else Γ.raagGen x)
      (by
        classical
        exact if y ∈ deletedStarComponentSet Γ v A then
          Γ.raagGen v ^ k * Γ.raagGen y * (Γ.raagGen v ^ k)⁻¹
        else Γ.raagGen y) := by
  classical
  by_cases hx : x ∈ deletedStarComponentSet Γ v A <;>
    by_cases hy : y ∈ deletedStarComponentSet Γ v A
  · simp only [hx, hy, ↓reduceIte]; exact (Γ.commute_raagGen_of_adj hxy).conj (Γ.raagGen v ^ k)
  · simp only [hx, hy, ↓reduceIte]
    have hcv :=
      (Γ.commute_raagGen_of_adj (adj_deletedStarComponentSet_of_notMem hx hy hxy)).zpow_left k
    exact (hcv.mul_left (Γ.commute_raagGen_of_adj hxy)).mul_left hcv.inv_left
  · simp only [hx, hy, ↓reduceIte]
    have hcv :=
      ((Γ.commute_raagGen_of_adj (adj_deletedStarComponentSet_of_notMem hy hx hxy.symm)).zpow_left
        k).symm
    exact (hcv.mul_right (Γ.commute_raagGen_of_adj hxy)).mul_right hcv.inv_right
  · simp only [hx, hy, ↓reduceIte]; exact Γ.commute_raagGen_of_adj hxy

/-- The partial conjugation `P_v^A : A(Γ) ≃* A(Γ)` conjugating every vertex in the connected
component `A` of `Γ - st(v)` by `Γ.raagGen v` and fixing all other generators. -/
def partialConj (Γ : SimpleGraph V) (v : V) (A : (deletedStar Γ v).ConnectedComponent) :
    MulAut Γ.RightAngledArtinGroup :=
  have hv_notMem : v ∉ deletedStarComponentSet Γ v A :=
    fun hv ↦ notMem_closedStar_of_mem_deletedStarComponentSet hv (self_mem_closedStar Γ v)
  MonoidHom.toMulEquiv
    (Γ.raagLift
      (fun u ↦ by
        classical
        exact if u ∈ deletedStarComponentSet Γ v A then
          Γ.raagGen v * Γ.raagGen u * (Γ.raagGen v)⁻¹
        else Γ.raagGen u)
      fun {x y} hxy ↦ by simpa using partialConj_comm Γ v A 1 hxy)
    (Γ.raagLift
      (fun u ↦ by
        classical
        exact if u ∈ deletedStarComponentSet Γ v A then
          (Γ.raagGen v)⁻¹ * Γ.raagGen u * Γ.raagGen v
        else Γ.raagGen u)
      fun {x y} hxy ↦ by simpa [zpow_neg_one, inv_inv] using partialConj_comm Γ v A (-1) hxy)
    (Γ.raag_hom_ext fun u ↦ by
      classical
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, Γ.raagLift_raagGen]
      split_ifs with hu
      · simp only [map_mul, map_inv]; rw [Γ.raagLift_raagGen, Γ.raagLift_raagGen]
        simp only [hv_notMem, hu, ↓reduceIte]; group
      · rw [Γ.raagLift_raagGen]; simp only [hu, ↓reduceIte])
    (Γ.raag_hom_ext fun u ↦ by
      classical
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, Γ.raagLift_raagGen]
      split_ifs with hu
      · simp only [map_mul, map_inv]; rw [Γ.raagLift_raagGen, Γ.raagLift_raagGen]
        simp only [hv_notMem, hu, ↓reduceIte]; group
      · rw [Γ.raagLift_raagGen]; simp only [hu, ↓reduceIte])

/-- `partialConj Γ v A` conjugates `Γ.raagGen u` by `Γ.raagGen v` when `u ∈ A`. -/
@[simp, grind =]
theorem partialConj_raagGen_of_mem (Γ : SimpleGraph V) (v : V)
    (A : (deletedStar Γ v).ConnectedComponent) {u : V}
    (hu : u ∈ deletedStarComponentSet Γ v A) :
    partialConj Γ v A (Γ.raagGen u) = Γ.raagGen v * Γ.raagGen u * (Γ.raagGen v)⁻¹ := by
  classical
  dsimp only [partialConj]; rw [MonoidHom.toMulEquiv_apply, Γ.raagLift_raagGen]
  simp only [hu, ↓reduceIte]

/-- `partialConj Γ v A` fixes `Γ.raagGen u` when `u ∉ A`. -/
@[simp, grind =]
theorem partialConj_raagGen_of_notMem (Γ : SimpleGraph V) (v : V)
    (A : (deletedStar Γ v).ConnectedComponent) {u : V}
    (hu : u ∉ deletedStarComponentSet Γ v A) :
    partialConj Γ v A (Γ.raagGen u) = Γ.raagGen u := by
  classical
  dsimp only [partialConj]; rw [MonoidHom.toMulEquiv_apply, Γ.raagLift_raagGen]
  simp only [hu, ↓reduceIte]

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.partialConj` on a generator. -/
theorem partialConj_def (Γ : SimpleGraph V) (v : V)
    (A : (deletedStar Γ v).ConnectedComponent) (u : V) :
    partialConj Γ v A (Γ.raagGen u) = by
      classical
      exact if u ∈ deletedStarComponentSet Γ v A then
        Γ.raagGen v * Γ.raagGen u * (Γ.raagGen v)⁻¹
      else Γ.raagGen u := by
  classical by_cases hu : u ∈ deletedStarComponentSet Γ v A <;> simp [hu]

/-- `(partialConj Γ v A).symm` conjugates `Γ.raagGen u` by `(Γ.raagGen v)⁻¹` when `u ∈ A`. -/
@[simp, grind =]
theorem partialConj_symm_raagGen_of_mem (Γ : SimpleGraph V) (v : V)
    (A : (deletedStar Γ v).ConnectedComponent) {u : V}
    (hu : u ∈ deletedStarComponentSet Γ v A) :
    (partialConj Γ v A).symm (Γ.raagGen u) = (Γ.raagGen v)⁻¹ * Γ.raagGen u * Γ.raagGen v := by
  have hv : v ∉ deletedStarComponentSet Γ v A :=
    fun hv' ↦ notMem_closedStar_of_mem_deletedStarComponentSet hv' (self_mem_closedStar Γ v)
  apply (partialConj Γ v A).injective; simp [hu, hv, mul_assoc]

/-- `(partialConj Γ v A).symm` fixes `Γ.raagGen u` when `u ∉ A`. -/
@[simp, grind =]
theorem partialConj_symm_raagGen_of_notMem (Γ : SimpleGraph V) (v : V)
    (A : (deletedStar Γ v).ConnectedComponent) {u : V}
    (hu : u ∉ deletedStarComponentSet Γ v A) :
    (partialConj Γ v A).symm (Γ.raagGen u) = Γ.raagGen u := by
  apply (partialConj Γ v A).injective; simp [hu]

end ElementaryAutomorphisms

section PureSymmetricSubgroups

variable {V : Type*}

/-- The subgroup `PSA(A(Γ)) ≤ Aut(A(Γ))` of pure symmetric automorphisms, consisting of
automorphisms mapping every standard generator `Γ.raagGen v` to a conjugate of itself. -/
def pureSymmetricAutSubgroup (Γ : SimpleGraph V) :
    Subgroup (MulAut Γ.RightAngledArtinGroup) where
  carrier := {φ | ∀ v : V, ∃ g : Γ.RightAngledArtinGroup,
    φ (Γ.raagGen v) = g * Γ.raagGen v * g⁻¹}
  one_mem' v := ⟨1, by simp⟩
  mul_mem' {φ ψ} hφ hψ v := by
    obtain ⟨g₁, hg₁⟩ := hφ v
    obtain ⟨g₂, hg₂⟩ := hψ v
    refine ⟨φ g₂ * g₁, ?_⟩
    rw [MulAut.mul_apply, hg₂, map_mul, map_mul, map_inv, hg₁]
    group
  inv_mem' {φ} hφ v := by
    obtain ⟨g, hg⟩ := hφ v
    refine ⟨(φ.symm g)⁻¹, ?_⟩
    have h := congrArg φ.symm hg
    simp only [MulEquiv.symm_apply_apply, map_mul, map_inv] at h
    change φ.symm (Γ.raagGen v) = (φ.symm g)⁻¹ * Γ.raagGen v * ((φ.symm g)⁻¹)⁻¹
    calc φ.symm (Γ.raagGen v)
        = (φ.symm g)⁻¹ * ((φ.symm g * φ.symm (Γ.raagGen v) * (φ.symm g)⁻¹) * φ.symm g) := by
            group
      _ = (φ.symm g)⁻¹ * (Γ.raagGen v * φ.symm g) := by rw [← h]
      _ = (φ.symm g)⁻¹ * Γ.raagGen v * ((φ.symm g)⁻¹)⁻¹ := by group

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.pureSymmetricAutSubgroup`. -/
theorem pureSymmetricAutSubgroup_def (Γ : SimpleGraph V) :
    (pureSymmetricAutSubgroup Γ : Set (MulAut Γ.RightAngledArtinGroup)) =
      {φ | ∀ v : V, ∃ g : Γ.RightAngledArtinGroup, φ (Γ.raagGen v) = g * Γ.raagGen v * g⁻¹} :=
  rfl

/-- Membership characterization for `SimpleGraph.RightAngledArtinGroup.pureSymmetricAutSubgroup`. -/
@[simp, grind =]
theorem mem_pureSymmetricAutSubgroup_iff {Γ : SimpleGraph V}
    {φ : MulAut Γ.RightAngledArtinGroup} :
    φ ∈ pureSymmetricAutSubgroup Γ ↔
      ∀ v : V, ∃ g : Γ.RightAngledArtinGroup, φ (Γ.raagGen v) = g * Γ.raagGen v * g⁻¹ :=
  Iff.rfl

/-- The subgroup `PSO(A(Γ)) ≤ Out(A(Γ))` of pure symmetric outer automorphisms, defined as the
image of `PSA(A(Γ))` under `MulAut.outAutMk Γ.RightAngledArtinGroup`. -/
def pureSymmetricOuterSubgroup (Γ : SimpleGraph V) :
    Subgroup (MulAut.OutAut Γ.RightAngledArtinGroup) :=
  (pureSymmetricAutSubgroup Γ).map (MulAut.outAutMk Γ.RightAngledArtinGroup)

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.pureSymmetricOuterSubgroup`. -/
theorem pureSymmetricOuterSubgroup_def (Γ : SimpleGraph V) :
    pureSymmetricOuterSubgroup Γ =
      (pureSymmetricAutSubgroup Γ).map (MulAut.outAutMk Γ.RightAngledArtinGroup) :=
  rfl

/-- Every inner automorphism of `A(Γ)` is pure symmetric. -/
theorem innerAut_le_pureSymmetricAutSubgroup (Γ : SimpleGraph V) :
    MulAut.innerAut Γ.RightAngledArtinGroup ≤ pureSymmetricAutSubgroup Γ := by
  rintro _ ⟨g, rfl⟩ v
  exact ⟨g, rfl⟩

/-- Every partial conjugation `partialConj Γ v A` is pure symmetric. -/
theorem partialConj_mem_pureSymmetricAutSubgroup (Γ : SimpleGraph V) (v : V)
    (A : (deletedStar Γ v).ConnectedComponent) :
    partialConj Γ v A ∈ pureSymmetricAutSubgroup Γ := by
  classical intro u
  by_cases hu : u ∈ deletedStarComponentSet Γ v A
  · exact ⟨Γ.raagGen v, partialConj_raagGen_of_mem Γ v A hu⟩
  · exact ⟨1, by simp [partialConj_raagGen_of_notMem Γ v A hu]⟩

/-- The preimage of `PSO(A(Γ))` under `MulAut.outAutMk` equals `PSA(A(Γ))`. -/
@[simp]
theorem comap_outAutMk_pureSymmetricOuterSubgroup (Γ : SimpleGraph V) :
    (pureSymmetricOuterSubgroup Γ).comap (MulAut.outAutMk Γ.RightAngledArtinGroup) =
      pureSymmetricAutSubgroup Γ := by
  rw [pureSymmetricOuterSubgroup_def,
    Subgroup.comap_map_eq_self (by simpa using innerAut_le_pureSymmetricAutSubgroup Γ)]

/-- `MulAut.outAutMk _ φ ∈ PSO(A(Γ))` if and only if `φ ∈ PSA(A(Γ))`. -/
@[grind =]
theorem outAutMk_mem_pureSymmetricOuterSubgroup_iff {Γ : SimpleGraph V}
    {φ : MulAut Γ.RightAngledArtinGroup} :
    MulAut.outAutMk Γ.RightAngledArtinGroup φ ∈ pureSymmetricOuterSubgroup Γ ↔
      φ ∈ pureSymmetricAutSubgroup Γ := by
  rw [← Subgroup.mem_comap, comap_outAutMk_pureSymmetricOuterSubgroup]

/-- `QuotientGroup.mk φ ∈ PSO(A(Γ))` if and only if `φ ∈ PSA(A(Γ))`. -/
@[simp, grind =]
theorem mk_mem_pureSymmetricOuterSubgroup_iff {Γ : SimpleGraph V}
    {φ : MulAut Γ.RightAngledArtinGroup} :
    (QuotientGroup.mk φ : MulAut.OutAut Γ.RightAngledArtinGroup) ∈
        pureSymmetricOuterSubgroup Γ ↔
      φ ∈ pureSymmetricAutSubgroup Γ :=
  outAutMk_mem_pureSymmetricOuterSubgroup_iff

/-- Every partial conjugation projects into `PSO(A(Γ))`. -/
theorem outAutMk_partialConj_mem_pureSymmetricOuterSubgroup (Γ : SimpleGraph V) (v : V)
    (A : (deletedStar Γ v).ConnectedComponent) :
    MulAut.outAutMk Γ.RightAngledArtinGroup (partialConj Γ v A) ∈
      pureSymmetricOuterSubgroup Γ :=
  outAutMk_mem_pureSymmetricOuterSubgroup_iff.mpr
    (partialConj_mem_pureSymmetricAutSubgroup Γ v A)

/-- Index equality `[Out(A(Γ)) : PSO(A(Γ))] = [Aut(A(Γ)) : PSA(A(Γ))]`. -/
theorem index_pureSymmetricOuterSubgroup_eq (Γ : SimpleGraph V) :
    (pureSymmetricOuterSubgroup Γ).index = (pureSymmetricAutSubgroup Γ).index := by
  rw [← comap_outAutMk_pureSymmetricOuterSubgroup Γ,
    Subgroup.index_comap_of_surjective _ (MulAut.outAutMk_surjective _)]

/-- `PSO(A(Γ))` has finite index in `Out(A(Γ))` iff `PSA(A(Γ))` has finite index in `Aut(A(Γ))`. -/
theorem finiteIndex_pureSymmetricOuterSubgroup_iff (Γ : SimpleGraph V) :
    (pureSymmetricOuterSubgroup Γ).FiniteIndex ↔ (pureSymmetricAutSubgroup Γ).FiniteIndex := by
  simp only [Subgroup.finiteIndex_iff, index_pureSymmetricOuterSubgroup_eq]

end PureSymmetricSubgroups

section AbelianizationAndSemidirect

variable {V : Type*}

/-- Canonical abelianization representation `Aut(A(Γ)) →* Aut(Multiplicative (V →₀ ℤ))`
obtained by transporting `MulAut.abelianizationHom` along `Γ.abelianizationEquiv`. -/
def abelianizationRepr (Γ : SimpleGraph V) :
    MulAut Γ.RightAngledArtinGroup →* MulAut (Multiplicative (V →₀ ℤ)) :=
  (MulAut.congr Γ.abelianizationEquiv).toMonoidHom.comp
    (MulAut.abelianizationHom Γ.RightAngledArtinGroup)

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.abelianizationRepr`. -/
theorem abelianizationRepr_def (Γ : SimpleGraph V) :
    abelianizationRepr Γ =
      (MulAut.congr Γ.abelianizationEquiv).toMonoidHom.comp
        (MulAut.abelianizationHom Γ.RightAngledArtinGroup) := rfl

/-- Evaluating `abelianizationRepr Γ φ` on the standard basis vector `Finsupp.single v 1` yields
`Γ.toFinsuppInt (φ (Γ.raagGen v))`. -/
@[simp, grind =]
theorem abelianizationRepr_apply_ofAdd_single (Γ : SimpleGraph V)
    (φ : MulAut Γ.RightAngledArtinGroup) (v : V) :
    abelianizationRepr Γ φ (Multiplicative.ofAdd (Finsupp.single v (1 : ℤ))) =
      Γ.toFinsuppInt (φ (Γ.raagGen v)) := by
  rw [abelianizationRepr_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.congr_apply, MulAut.abelianizationHom_apply, MulEquiv.trans_apply,
    MulEquiv.trans_apply, abelianizationEquiv_symm_single, zpow_one,
    Group.abelianizationCongr_of]
  change Γ.abelianizationEquiv (Group.Abelianization.of (φ (Γ.raagGen v))) = _
  simp [abelianizationEquiv_def]

/-- Descended outer abelianization representation `Out(A(Γ)) →* Aut(Multiplicative (V →₀ ℤ))`. -/
def outAbelianizationRepr (Γ : SimpleGraph V) :
    MulAut.OutAut Γ.RightAngledArtinGroup →* MulAut (Multiplicative (V →₀ ℤ)) :=
  (MulAut.congr Γ.abelianizationEquiv).toMonoidHom.comp
    (MulAut.OutAut.toAbelianizationAut Γ.RightAngledArtinGroup)

/-- Definitional unfolding of `SimpleGraph.RightAngledArtinGroup.outAbelianizationRepr`. -/
theorem outAbelianizationRepr_def (Γ : SimpleGraph V) :
    outAbelianizationRepr Γ =
      (MulAut.congr Γ.abelianizationEquiv).toMonoidHom.comp
        (MulAut.OutAut.toAbelianizationAut Γ.RightAngledArtinGroup) := rfl

/-- Composing `outAbelianizationRepr Γ` with `QuotientGroup.mk` recovers `abelianizationRepr Γ`. -/
@[simp, grind =]
theorem outAbelianizationRepr_mk (Γ : SimpleGraph V) (φ : MulAut Γ.RightAngledArtinGroup) :
    outAbelianizationRepr Γ (QuotientGroup.mk φ) = abelianizationRepr Γ φ := by
  simp [outAbelianizationRepr_def, abelianizationRepr_def]

/-- Composing `outAbelianizationRepr Γ` with `MulAut.outAutMk` recovers `abelianizationRepr Γ`. -/
theorem outAbelianizationRepr_outAutMk (Γ : SimpleGraph V)
    (φ : MulAut Γ.RightAngledArtinGroup) :
    outAbelianizationRepr Γ (MulAut.outAutMk Γ.RightAngledArtinGroup φ) =
      abelianizationRepr Γ φ := outAbelianizationRepr_mk Γ φ

/-- Every pure symmetric automorphism acts trivially on the abelianization of `A(Γ)`. -/
theorem pureSymmetricAutSubgroup_le_ker_abelianizationRepr (Γ : SimpleGraph V) :
    pureSymmetricAutSubgroup Γ ≤ (abelianizationRepr Γ).ker := by
  intro φ hφ; rw [MonoidHom.mem_ker]
  apply MulEquiv.toMonoidHom_injective; apply MonoidHom.toAdditive.injective
  apply Finsupp.addHom_ext'; intro v; apply AddMonoidHom.ext_int
  obtain ⟨g, hg⟩ := hφ v
  have h1 : abelianizationRepr Γ φ (Multiplicative.ofAdd (Finsupp.single v (1 : ℤ))) =
      Multiplicative.ofAdd (Finsupp.single v (1 : ℤ)) := by
    rw [abelianizationRepr_apply_ofAdd_single, hg, map_mul, map_mul, map_inv,
      toFinsuppInt_raagGen, mul_right_comm, mul_inv_cancel, one_mul]
  exact congrArg Multiplicative.toAdd h1

/-- Every pure symmetric outer automorphism acts trivially on the abelianization of `A(Γ)`. -/
theorem pureSymmetricOuterSubgroup_le_ker_outAbelianizationRepr (Γ : SimpleGraph V) :
    pureSymmetricOuterSubgroup Γ ≤ (outAbelianizationRepr Γ).ker := by
  rintro x ⟨φ, hφ, rfl⟩
  rw [MonoidHom.mem_ker, outAbelianizationRepr_outAutMk]
  exact pureSymmetricAutSubgroup_le_ker_abelianizationRepr Γ hφ

private lemma inversionAction_mul_self (Γ : SimpleGraph V)
    (ε : Multiplicative (V → ZMod 2)) :
    Γ.inversionAction ε * Γ.inversionAction ε = 1 := by
  have hε2 : ε * ε = 1 := Multiplicative.toAdd.injective (by
    rw [toAdd_mul, toAdd_one]; ext w; exact CharTwo.add_self_eq_zero _)
  rw [← map_mul, hε2, map_one]

/-- Every sign automorphism `Γ.inversionAction ε` normalizes `PSA(A(Γ))` in `Aut(A(Γ))`. -/
theorem inversionAction_mem_normalizer_pureSymmetricAutSubgroup (Γ : SimpleGraph V)
    (ε : Multiplicative (V → ZMod 2)) :
    Γ.inversionAction ε ∈ Subgroup.normalizer (pureSymmetricAutSubgroup Γ :
      Set (MulAut Γ.RightAngledArtinGroup)) := by
  have hε := inversionAction_mul_self Γ ε
  have hinv : (Γ.inversionAction ε)⁻¹ = Γ.inversionAction ε := inv_eq_of_mul_eq_one_left hε
  suffices h : ∀ ψ ∈ pureSymmetricAutSubgroup Γ,
      Γ.inversionAction ε * ψ * (Γ.inversionAction ε)⁻¹ ∈ pureSymmetricAutSubgroup Γ by
    rw [Subgroup.mem_normalizer_iff]
    refine fun φ ↦ ⟨fun hφ ↦ h φ hφ, fun hconj ↦ ?_⟩
    rw [hinv] at hconj; have h' := h _ hconj; simp only [hinv, mul_assoc] at h'
    rwa [hε, mul_one, ← mul_assoc, hε, one_mul] at h'
  intro ψ hψ v; obtain ⟨g, hg⟩ := hψ v; refine ⟨Γ.inversionAction ε g, ?_⟩
  rw [hinv, MulAut.mul_apply, MulAut.mul_apply]
  by_cases hv : ε.toAdd v = 0
  · rw [inversionAction_raagGen_of_eq_zero Γ ε hv, hg, map_mul, map_mul, map_inv,
      inversionAction_raagGen_of_eq_zero Γ ε hv]
  · rw [inversionAction_raagGen_of_ne_zero Γ ε hv, map_inv, hg, map_inv, map_mul, map_mul,
      map_inv, inversionAction_raagGen_of_ne_zero Γ ε hv]
    group

/-- Every graph automorphism `graphAutHom Γ σ` normalizes `PSA(A(Γ))` in `Aut(A(Γ))`. -/
theorem graphAutHom_mem_normalizer_pureSymmetricAutSubgroup (Γ : SimpleGraph V)
    (σ : Γ ≃g Γ) :
    graphAutHom Γ σ ∈ Subgroup.normalizer (pureSymmetricAutSubgroup Γ :
      Set (MulAut Γ.RightAngledArtinGroup)) := by
  have hstep : ∀ (τ : Γ ≃g Γ) (ψ : MulAut Γ.RightAngledArtinGroup),
      ψ ∈ pureSymmetricAutSubgroup Γ →
      graphAutHom Γ τ * ψ * (graphAutHom Γ τ)⁻¹ ∈ pureSymmetricAutSubgroup Γ := by
    intro τ ψ hψ v; obtain ⟨g, hg⟩ := hψ (τ.symm v)
    refine ⟨graphAutHom Γ τ g, ?_⟩
    rw [MulAut.mul_apply, MulAut.mul_apply, ← map_inv, show τ⁻¹ = τ.symm from rfl,
      graphAutHom_raagGen, hg, map_mul, map_mul, map_inv, graphAutHom_raagGen,
      τ.apply_symm_apply]
  rw [Subgroup.mem_normalizer_iff]
  refine fun φ ↦ ⟨fun hφ ↦ hstep σ φ hφ, fun hconj ↦ ?_⟩
  have hback := hstep σ.symm (graphAutHom Γ σ * φ * (graphAutHom Γ σ)⁻¹) hconj
  have hs : graphAutHom Γ σ.symm = (graphAutHom Γ σ)⁻¹ := map_inv (graphAutHom Γ) σ
  rw [hs] at hback; simpa [mul_assoc] using hback

private lemma outAutMk_mem_normalizer_pureSymmetricOuterSubgroup {Γ : SimpleGraph V}
    {φ : MulAut Γ.RightAngledArtinGroup}
    (hφ : φ ∈ Subgroup.normalizer (pureSymmetricAutSubgroup Γ :
      Set (MulAut Γ.RightAngledArtinGroup))) :
    MulAut.outAutMk Γ.RightAngledArtinGroup φ ∈
      Subgroup.normalizer (pureSymmetricOuterSubgroup Γ :
        Set (MulAut.OutAut Γ.RightAngledArtinGroup)) := by
  rw [Subgroup.mem_normalizer_iff]
  rintro x
  rcases MulAut.outAutMk_surjective _ x with ⟨ψ, rfl⟩
  rw [← map_inv, ← map_mul, ← map_mul, outAutMk_mem_pureSymmetricOuterSubgroup_iff,
    outAutMk_mem_pureSymmetricOuterSubgroup_iff]
  exact Subgroup.mem_normalizer_iff.mp hφ ψ

/-- Every sign outer automorphism normalizes `PSO(A(Γ))` in `Out(A(Γ))`. -/
theorem outAutMk_inversionAction_mem_normalizer_pureSymmetricOuterSubgroup
    (Γ : SimpleGraph V) (ε : Multiplicative (V → ZMod 2)) :
    MulAut.outAutMk Γ.RightAngledArtinGroup (Γ.inversionAction ε) ∈
      Subgroup.normalizer (pureSymmetricOuterSubgroup Γ :
        Set (MulAut.OutAut Γ.RightAngledArtinGroup)) :=
  outAutMk_mem_normalizer_pureSymmetricOuterSubgroup
    (inversionAction_mem_normalizer_pureSymmetricAutSubgroup Γ ε)

/-- Every graph outer automorphism normalizes `PSO(A(Γ))` in `Out(A(Γ))`. -/
theorem outAutMk_graphAutHom_mem_normalizer_pureSymmetricOuterSubgroup
    (Γ : SimpleGraph V) (σ : Γ ≃g Γ) :
    MulAut.outAutMk Γ.RightAngledArtinGroup (graphAutHom Γ σ) ∈
      Subgroup.normalizer (pureSymmetricOuterSubgroup Γ :
        Set (MulAut.OutAut Γ.RightAngledArtinGroup)) :=
  outAutMk_mem_normalizer_pureSymmetricOuterSubgroup
    (graphAutHom_mem_normalizer_pureSymmetricAutSubgroup Γ σ)

/-- Left action of `Γ ≃g Γ` on `Multiplicative (V → ZMod 2)` by `(σ • ε) v = ε (σ.symm v)`. -/
def graphAutZModAction (Γ : SimpleGraph V) :
    (Γ ≃g Γ) →* MulAut (Multiplicative (V → ZMod 2)) where
  toFun σ := AddEquiv.toMultiplicative
    { toFun := fun ε v ↦ ε (σ.symm v)
      invFun := fun ε v ↦ ε (σ v)
      left_inv := fun _ ↦ funext fun _ ↦ by simp
      right_inv := fun _ ↦ funext fun _ ↦ by simp
      map_add' := fun _ _ ↦ rfl }
  map_one' := by ext _ _; rfl
  map_mul' _ _ := by ext _ _; rfl

/-- Definitional unfolding of `graphAutZModAction`. -/
theorem graphAutZModAction_def (Γ : SimpleGraph V) (σ : Γ ≃g Γ)
    (ε : Multiplicative (V → ZMod 2)) (v : V) :
    (graphAutZModAction Γ σ ε).toAdd v = ε.toAdd (σ.symm v) := rfl

/-- Evaluating `graphAutZModAction` on a vertex `v`. -/
@[simp, grind =]
theorem toAdd_graphAutZModAction_apply (Γ : SimpleGraph V) (σ : Γ ≃g Γ)
    (ε : Multiplicative (V → ZMod 2)) (v : V) :
    (graphAutZModAction Γ σ ε).toAdd v = ε.toAdd (σ.symm v) := rfl

/-- The semidirect product `(ℤ/2ℤ)^V ⋊ Aut(Γ)` acting on generators by signed permutations. -/
abbrev InversionGraphAutSemidirect (Γ : SimpleGraph V) : Type _ :=
  Multiplicative (V → ZMod 2) ⋊[graphAutZModAction Γ] (Γ ≃g Γ)

/-- Conjugation compatibility between `graphAutHom` and `SimpleGraph.inversionAction`. -/
theorem graphAutHom_conj_inversionAction (Γ : SimpleGraph V) (σ : Γ ≃g Γ) :
    Γ.inversionAction.comp (graphAutZModAction Γ σ).toMonoidHom =
      (MulAut.conj (graphAutHom Γ σ)).toMonoidHom.comp Γ.inversionAction := by
  refine MonoidHom.ext fun ε ↦ MulEquiv.toMonoidHom_injective <| Γ.raag_hom_ext fun v ↦ ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  change Γ.inversionAction (graphAutZModAction Γ σ ε) (Γ.raagGen v) =
    graphAutHom Γ σ (Γ.inversionAction ε ((graphAutHom Γ σ)⁻¹ (Γ.raagGen v)))
  rw [← map_inv, show σ⁻¹ = σ.symm from rfl, graphAutHom_raagGen]
  by_cases hv : ε.toAdd (σ.symm v) = 0
  · rw [inversionAction_raagGen_of_eq_zero Γ _ (by simpa using hv),
      inversionAction_raagGen_of_eq_zero Γ ε hv, graphAutHom_raagGen, σ.apply_symm_apply]
  · rw [inversionAction_raagGen_of_ne_zero Γ _ (by simpa using hv),
      inversionAction_raagGen_of_ne_zero Γ ε hv, map_inv, graphAutHom_raagGen,
      σ.apply_symm_apply]

/-- Canonical homomorphism `Ψ : (ℤ/2ℤ)^V ⋊ Aut(Γ) →* Aut(A(Γ))`. -/
def inversionGraphAutHom (Γ : SimpleGraph V) :
    InversionGraphAutSemidirect Γ →* MulAut Γ.RightAngledArtinGroup :=
  SemidirectProduct.lift Γ.inversionAction (graphAutHom Γ) (graphAutHom_conj_inversionAction Γ)

/-- Definitional unfolding of `inversionGraphAutHom`. -/
theorem inversionGraphAutHom_def (Γ : SimpleGraph V) (x : InversionGraphAutSemidirect Γ) :
    inversionGraphAutHom Γ x = Γ.inversionAction x.left * graphAutHom Γ x.right := rfl

/-- Evaluating `inversionGraphAutHom Γ` on `(ε, σ)` and a generator `Γ.raagGen v`. -/
@[grind =]
theorem inversionGraphAutHom_raagGen (Γ : SimpleGraph V) (ε : Multiplicative (V → ZMod 2))
    (σ : Γ ≃g Γ) (v : V) :
    inversionGraphAutHom Γ ⟨ε, σ⟩ (Γ.raagGen v) =
      if ε.toAdd (σ v) = 0 then Γ.raagGen (σ v) else (Γ.raagGen (σ v))⁻¹ := by
  rw [inversionGraphAutHom_def, MulAut.mul_apply, graphAutHom_raagGen]
  exact Γ.inversionAction_def ε (σ v)

/-- Outer projection `\overline{Ψ} : (ℤ/2ℤ)^V ⋊ Aut(Γ) →* Out(A(Γ))`. -/
def inversionGraphAutOutHom (Γ : SimpleGraph V) :
    InversionGraphAutSemidirect Γ →* MulAut.OutAut Γ.RightAngledArtinGroup :=
  (MulAut.outAutMk Γ.RightAngledArtinGroup).comp (inversionGraphAutHom Γ)

/-- Definitional unfolding of `inversionGraphAutOutHom`. -/
theorem inversionGraphAutOutHom_def (Γ : SimpleGraph V) :
    inversionGraphAutOutHom Γ =
      (MulAut.outAutMk Γ.RightAngledArtinGroup).comp (inversionGraphAutHom Γ) := rfl

/-- Evaluating `inversionGraphAutOutHom Γ` yields `outAutMk _ (inversionGraphAutHom Γ x)`. -/
@[simp, grind =]
theorem inversionGraphAutOutHom_apply (Γ : SimpleGraph V) (x : InversionGraphAutSemidirect Γ) :
    inversionGraphAutOutHom Γ x =
      MulAut.outAutMk Γ.RightAngledArtinGroup (inversionGraphAutHom Γ x) := rfl

private lemma comp_abelianizationRepr_inversionGraphAutHom_injective (Γ : SimpleGraph V) :
    Function.Injective ((abelianizationRepr Γ).comp (inversionGraphAutHom Γ)) := by
  classical
  rw [injective_iff_map_eq_one]
  rintro ⟨ε, σ⟩ h
  have hgen : ∀ v : V,
      Multiplicative.toAdd (abelianizationRepr Γ (inversionGraphAutHom Γ ⟨ε, σ⟩)
        (Multiplicative.ofAdd (Finsupp.single v (1 : ℤ)))) =
      Finsupp.single v (1 : ℤ) := fun v ↦ by
    have h' := DFunLike.congr_fun (congrArg (fun φ : MulAut _ ↦ φ) h)
      (Multiplicative.ofAdd (Finsupp.single v (1 : ℤ)))
    simpa using congrArg Multiplicative.toAdd h'
  have hσ : σ = 1 := by
    ext v
    dsimp only [RelIso.coe_one, id_eq]
    have hv := congrArg (fun f : V →₀ ℤ ↦ f v) (hgen v)
    rw [abelianizationRepr_apply_ofAdd_single, inversionGraphAutHom_raagGen] at hv
    by_cases hε : ε.toAdd (σ v) = 0
    · simp only [hε, ↓reduceIte, toFinsuppInt_raagGen, toAdd_ofAdd, Finsupp.single_apply] at hv
      split_ifs at hv with h1
      · exact h1.symm
      · omega
    · simp only [hε, ↓reduceIte, map_inv, toFinsuppInt_raagGen, toAdd_inv, toAdd_ofAdd,
        FunLike.coe_neg, Pi.neg_apply, Finsupp.single_apply] at hv
      split_ifs at hv
      omega
  subst hσ
  have hε : ε = 1 := by
    apply Multiplicative.toAdd.injective
    ext v
    have hv := congrArg (fun f : V →₀ ℤ ↦ f v) (hgen v)
    rw [abelianizationRepr_apply_ofAdd_single, inversionGraphAutHom_raagGen,
      RelIso.coe_one, id_eq] at hv
    by_cases h0 : ε.toAdd v = 0
    · simpa using h0
    · simp only [h0, ↓reduceIte, map_inv, toFinsuppInt_raagGen, toAdd_inv, toAdd_ofAdd,
        FunLike.coe_neg, Pi.neg_apply, Finsupp.single_eq_same] at hv
      omega
  exact SemidirectProduct.ext hε rfl

/-- `inversionGraphAutHom Γ` is injective. -/
theorem inversionGraphAutHom_injective (Γ : SimpleGraph V) :
    Function.Injective (inversionGraphAutHom Γ) :=
  (comp_abelianizationRepr_inversionGraphAutHom_injective Γ).of_comp (f := abelianizationRepr Γ)

/-- `inversionGraphAutOutHom Γ` is injective. -/
theorem inversionGraphAutOutHom_injective (Γ : SimpleGraph V) :
    Function.Injective (inversionGraphAutOutHom Γ) := by
  have hcomp : (outAbelianizationRepr Γ).comp (inversionGraphAutOutHom Γ) =
      (abelianizationRepr Γ).comp (inversionGraphAutHom Γ) := by
    ext1 x; simp [inversionGraphAutOutHom_apply, outAbelianizationRepr_mk]
  exact ((hcomp ▸ comp_abelianizationRepr_inversionGraphAutHom_injective Γ) :
    Function.Injective ((outAbelianizationRepr Γ).comp (inversionGraphAutOutHom Γ))).of_comp
      (f := outAbelianizationRepr Γ)

/-- `im(Ψ) ∩ PSA(A(Γ)) = {1}` in `Aut(A(Γ))`. -/
theorem disjoint_range_inversionGraphAutHom_pureSymmetricAutSubgroup (Γ : SimpleGraph V) :
    (inversionGraphAutHom Γ).range ⊓ pureSymmetricAutSubgroup Γ = ⊥ := by
  rw [eq_bot_iff]
  rintro φ ⟨⟨x, rfl⟩, hxPSA⟩
  have hx1 : x = 1 := (injective_iff_map_eq_one _).mp
    (comp_abelianizationRepr_inversionGraphAutHom_injective Γ) x
    (pureSymmetricAutSubgroup_le_ker_abelianizationRepr Γ hxPSA)
  rw [hx1, map_one]; exact Subgroup.mem_bot.mpr rfl

/-- `im(\overline{Ψ}) ∩ PSO(A(Γ)) = {1}` in `Out(A(Γ))`. -/
theorem disjoint_range_inversionGraphAutOutHom_pureSymmetricOuterSubgroup (Γ : SimpleGraph V) :
    (inversionGraphAutOutHom Γ).range ⊓ pureSymmetricOuterSubgroup Γ = ⊥ := by
  rw [eq_bot_iff]
  rintro y ⟨⟨x, rfl⟩, hxPSO⟩
  have hker' : abelianizationRepr Γ (inversionGraphAutHom Γ x) = 1 := by
    simpa [inversionGraphAutOutHom_apply, outAbelianizationRepr_mk] using
      pureSymmetricOuterSubgroup_le_ker_outAbelianizationRepr Γ hxPSO
  have hx1 : x = 1 := (injective_iff_map_eq_one _).mp
    (comp_abelianizationRepr_inversionGraphAutHom_injective Γ) x hker'
  rw [hx1, map_one]; exact Subgroup.mem_bot.mpr rfl

private lemma mem_pureSymmetricAutSubgroup_congr_iff {W : Type*} {Γ : SimpleGraph V}
    {Δ : SimpleGraph W} (e : Γ ≃g Δ) (φ : MulAut Γ.RightAngledArtinGroup) :
    MulAut.congr (mapEquiv e) φ ∈ pureSymmetricAutSubgroup Δ ↔
      φ ∈ pureSymmetricAutSubgroup Γ := by
  refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · obtain ⟨g, hg⟩ := h (e v)
    refine ⟨(mapEquiv e).symm g, ?_⟩
    simpa [MulAut.congr_apply, mapEquiv_raagGen, map_mul, map_inv] using
      congrArg (mapEquiv e).symm hg
  · obtain ⟨g, hg⟩ := h (e.symm w)
    refine ⟨mapEquiv e g, ?_⟩
    rw [MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.trans_apply,
      mapEquiv_symm_raagGen, hg, map_mul, map_mul, map_inv, mapEquiv_raagGen,
      e.apply_symm_apply]

/-- Every graph isomorphism `e : Γ ≃g Δ` induces a group isomorphism
`PSO(A(Γ)) ≃* PSO(A(Δ))`. -/
def pureSymmetricOuterCongr {W : Type*} {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (e : Γ ≃g Δ) :
    pureSymmetricOuterSubgroup Γ ≃* pureSymmetricOuterSubgroup Δ where
  toFun x := ⟨MulAut.OutAut.congr (mapEquiv e) x.val, by
    rcases MulAut.outAutMk_surjective _ x.val with ⟨φ, hφ⟩
    have hx := x.property
    rw [← hφ, outAutMk_mem_pureSymmetricOuterSubgroup_iff] at hx
    rw [← hφ, MulAut.outAutMk_apply, MulAut.OutAut.congr_mk,
      mk_mem_pureSymmetricOuterSubgroup_iff]
    exact (mem_pureSymmetricAutSubgroup_congr_iff e φ).mpr hx⟩
  invFun y := ⟨MulAut.OutAut.congr (mapEquiv e).symm y.val, by
    rcases MulAut.outAutMk_surjective _ y.val with ⟨ψ, hψ⟩
    have hy := y.property
    rw [← hψ, outAutMk_mem_pureSymmetricOuterSubgroup_iff] at hy
    rw [← hψ, MulAut.outAutMk_apply, MulAut.OutAut.congr_mk,
      mk_mem_pureSymmetricOuterSubgroup_iff, mapEquiv_symm]
    exact (mem_pureSymmetricAutSubgroup_congr_iff e.symm ψ).mpr hy⟩
  left_inv x := Subtype.ext <| by
    change MulAut.OutAut.congr (mapEquiv e).symm (MulAut.OutAut.congr (mapEquiv e) x.val) = x.val
    rw [← MulAut.OutAut.congr_symm]
    exact (MulAut.OutAut.congr (mapEquiv e)).symm_apply_apply x.val
  right_inv y := Subtype.ext <| by
    change MulAut.OutAut.congr (mapEquiv e) (MulAut.OutAut.congr (mapEquiv e).symm y.val) = y.val
    rw [← MulAut.OutAut.congr_symm]
    exact (MulAut.OutAut.congr (mapEquiv e)).apply_symm_apply y.val
  map_mul' x₁ x₂ := Subtype.ext (map_mul (MulAut.OutAut.congr (mapEquiv e)) x₁.val x₂.val)

/-- Definitional coercion formula for `pureSymmetricOuterCongr`. -/
@[simp, grind =]
theorem coe_pureSymmetricOuterCongr_apply {W : Type*} {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (e : Γ ≃g Δ) (x : pureSymmetricOuterSubgroup Γ) :
    (pureSymmetricOuterCongr e x : MulAut.OutAut Δ.RightAngledArtinGroup) =
      MulAut.OutAut.congr (mapEquiv e) x.val := rfl

end AbelianizationAndSemidirect

end RightAngledArtinGroup

end SimpleGraph

end
