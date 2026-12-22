module

public import PaperLib.Combinatorics.RibbonGraph.DegreeFormula

import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Orientation Reversal, Disjoint Unions, Component Bounds, and Regular Ribbon Graphs

This module develops symmetry operations, coproducts, global component Euler bounds, and
automorphism-regularity (Galois) theory for finite bipartite ribbon graphs
(`TauCeti.BipartiteRibbonGraph`):

* **Orientation reversal and reflexibility**: `BipartiteRibbonGraph.mirror` inverts the cyclic
  rotations around black and white vertices while retaining the edge and vertex carriers and
  endpoint maps. Its face permutation is `rotB * rotW = rotB * facePerm⁻¹ * rotB⁻¹`, inducing an
  explicit face bijection `mirrorFaceEquiv` via `rotB⁻¹` and preserving the rotation group,
  connectedness, vertex degrees, face count, Euler characteristic, and combinatorial genus. A
  ribbon graph is `IsReflexible` (achiral) when it admits an isomorphism onto its mirror, and
  `chiralDessin` provides a connected 6-edge chiral witness.
* **Disjoint unions and global component Euler bound**: `BipartiteRibbonGraph.disjointUnion` forms
  the coproduct on `Sum` carriers with summandwise rotations `Equiv.Perm.sumCongr`, inducing
  explicit bijections `disjointUnionFaceEquiv` on faces and
  `disjointUnionConnectedComponentEquiv` on connected components, additivity of cell counts and
  Euler characteristic, and symmetric monoidal commutativity and associativity isomorphisms.
  Comparing connected components with monodromy orbits gives an explicit bijection
  `connectedComponentEquivMonodromyOrbit`, and the explicit disconnected witness
  `segmentDessin.disjointUnion torusDessin` separates the `Int.toNat`-truncated `genus` formula
  from component surface genera.
* **Automorphism action and regular (Galois) ribbon graphs**: `Aut.edgeHom` embeds `Γ.Aut`
  faithfully into `Equiv.Perm Γ.E` with image equal to the centralizer of `Γ.rotationGroup`,
  and the canonical `MulAction Γ.Aut Γ.E` is free when `Γ` is connected. A connected
  graph with transitive automorphism action (`IsRegular`) is characterized equivalently by
  regularity of any edge-numbered permutation triple, by `|Aut(Γ)| = |E|`, by
  `|rotationGroup(Γ)| = |E|`, and by freeness (`IsCancelSMul`) of the rotation-group action, is
  closed under `swap01`, `swap1Inf`, and `mirror`, and has uniform black, white, and face degrees
  and cell counts dividing `|E|`.

## Main declarations

* `TauCeti.BipartiteRibbonGraph.mirror`: orientation-reversed bipartite ribbon graph.
* `TauCeti.BipartiteRibbonGraph.mirrorFaceEquiv`: explicit bijection `Γ.mirror.Face ≃ Γ.Face`.
* `TauCeti.BipartiteRibbonGraph.Iso.mirror`: functorial action of `mirror` on isomorphisms.
* `TauCeti.BipartiteRibbonGraph.IsReflexible`: existence of an isomorphism `Γ.Iso Γ.mirror`.
* `TauCeti.BipartiteRibbonGraph.chiralDessin`: connected 6-edge chiral ribbon graph.
* `TauCeti.BipartiteRibbonGraph.disjointUnion`: disjoint union on `Sum` carriers.
* `TauCeti.BipartiteRibbonGraph.disjointUnionFaceEquiv`,
  `TauCeti.BipartiteRibbonGraph.disjointUnionConnectedComponentEquiv`: face and component
  decompositions of a disjoint union.
* `TauCeti.BipartiteRibbonGraph.disjointUnionCommIso`,
  `TauCeti.BipartiteRibbonGraph.disjointUnionAssocIso`: commutativity and associativity
  isomorphisms for `disjointUnion`.
* `TauCeti.BipartiteRibbonGraph.connectedComponentEquivMonodromyOrbit`: bijection between
  `Γ.ConnectedComponent` and monodromy orbits of `Γ.toPermutationTriple ν`.
* `TauCeti.BipartiteRibbonGraph.disconnected_eulerChar_two_with_torus_component`: disconnected
  separation witness with a genus-one component, total `eulerChar = 2`, and truncated `genus = 0`.
* `TauCeti.BipartiteRibbonGraph.Aut.edgeHom`,
  `TauCeti.BipartiteRibbonGraph.Aut.edgeHom_range_eq_centralizer`: faithful homomorphism
  `Γ.Aut →* Equiv.Perm Γ.E` onto the centralizer of `Γ.rotationGroup`.
* `TauCeti.BipartiteRibbonGraph.IsRegular`: connected ribbon graphs with transitive automorphism
  action on edges.
-/

public section

namespace TauCeti

universe u

namespace BipartiteRibbonGraph

/-! ### Orientation reversal and reflexibility -/

section Mirror

variable (Γ : BipartiteRibbonGraph.{u})

/-- Orientation reversal (mirror image) of a finite bipartite ribbon graph, retaining its edge
and vertex carriers and endpoint maps while inverting both cyclic vertex rotations. -/
@[expose] def mirror : BipartiteRibbonGraph.{u} where
  E := Γ.E
  B := Γ.B
  W := Γ.W
  fintypeE := inferInstance
  fintypeB := inferInstance
  fintypeW := inferInstance
  decidableEqE := inferInstance
  decidableEqB := inferInstance
  decidableEqW := inferInstance
  blackEnd := Γ.blackEnd
  whiteEnd := Γ.whiteEnd
  rotB := Γ.rotB⁻¹
  rotW := Γ.rotW⁻¹
  blackEnd_surjective := Γ.blackEnd_surjective
  whiteEnd_surjective := Γ.whiteEnd_surjective
  isCycleOn_rotB b := (Γ.isCycleOn_rotB b).inv
  isCycleOn_rotW w := (Γ.isCycleOn_rotW w).inv

/-- Orientation reversal keeps the carriers and endpoints and inverts both vertex rotations. -/
theorem mirror_def :
    Γ.mirror =
      { E := Γ.E
        B := Γ.B
        W := Γ.W
        fintypeE := Γ.fintypeE
        fintypeB := Γ.fintypeB
        fintypeW := Γ.fintypeW
        decidableEqE := Γ.decidableEqE
        decidableEqB := Γ.decidableEqB
        decidableEqW := Γ.decidableEqW
        blackEnd := Γ.blackEnd
        whiteEnd := Γ.whiteEnd
        rotB := Γ.rotB⁻¹
        rotW := Γ.rotW⁻¹
        blackEnd_surjective := Γ.blackEnd_surjective
        whiteEnd_surjective := Γ.whiteEnd_surjective
        isCycleOn_rotB := fun b ↦ (Γ.isCycleOn_rotB b).inv
        isCycleOn_rotW := fun w ↦ (Γ.isCycleOn_rotW w).inv } := (rfl)

/-- Orientation reversal preserves black incidence endpoints. -/
@[simp, grind =] theorem blackEnd_mirror (e : Γ.E) : Γ.mirror.blackEnd e = Γ.blackEnd e := (rfl)

/-- Orientation reversal preserves white incidence endpoints. -/
@[simp, grind =] theorem whiteEnd_mirror (e : Γ.E) : Γ.mirror.whiteEnd e = Γ.whiteEnd e := (rfl)

/-- The black rotation of `Γ.mirror` is the inverse of `Γ.rotB`. -/
@[simp, grind =] theorem rotB_mirror : Γ.mirror.rotB = Γ.rotB⁻¹ := (rfl)

/-- The white rotation of `Γ.mirror` is the inverse of `Γ.rotW`. -/
@[simp, grind =] theorem rotW_mirror : Γ.mirror.rotW = Γ.rotW⁻¹ := (rfl)

/-- Reversing orientation twice returns the original bipartite ribbon graph on the nose. -/
@[simp, grind =] theorem mirror_mirror : Γ.mirror.mirror = Γ := by
  cases Γ
  simpa [mirror] using ⟨inv_inv _, inv_inv _⟩

/-- The face permutation of the mirror graph is the product `rotB * rotW`. -/
@[simp] theorem facePerm_mirror : Γ.mirror.facePerm = Γ.rotB * Γ.rotW := by
  rw [facePerm_def, rotW_mirror, rotB_mirror]
  exact (by rw [mul_inv_rev, inv_inv, inv_inv] : (Γ.rotW⁻¹ * Γ.rotB⁻¹)⁻¹ = Γ.rotB * Γ.rotW)

/-- The face permutation of the mirror graph conjugates the inverse face permutation by `rotB`. -/
theorem facePerm_mirror_eq_conj : Γ.mirror.facePerm = Γ.rotB * Γ.facePerm⁻¹ * Γ.rotB⁻¹ := by
  rw [facePerm_mirror, facePerm_def]
  exact (by group : Γ.rotB * Γ.rotW = Γ.rotB * (Γ.rotW * Γ.rotB)⁻¹⁻¹ * Γ.rotB⁻¹)

/-- Faces of the mirror graph correspond bijectively to faces of the original graph by shifting
edge representatives along `rotB⁻¹`. -/
def mirrorFaceEquiv : Γ.mirror.Face ≃ Γ.Face where
  toFun := Quotient.lift (fun e : Γ.mirror.E ↦ Quotient.mk _ (Γ.rotB⁻¹ (e : Γ.E))) fun x y h ↦ by
    let x' : Γ.E := x
    let y' : Γ.E := y
    have hEq : (Γ.mirror.facePerm : Equiv.Perm Γ.E) = Γ.rotB * Γ.rotW := Γ.facePerm_mirror
    have h' : (Γ.mirror.facePerm : Equiv.Perm Γ.E).SameCycle x' y' := h
    rw [hEq] at h'
    have hconj : (Γ.rotB⁻¹ : Equiv.Perm Γ.E).permCongr (Γ.rotB * Γ.rotW) = Γ.facePerm⁻¹ := by
      rw [Equiv.permCongr_eq_mul, facePerm_def]
      group
    apply Quotient.sound
    change Γ.facePerm.SameCycle (Γ.rotB⁻¹ x') (Γ.rotB⁻¹ y')
    rw [← Equiv.Perm.sameCycle_inv, ← hconj]
    exact (Equiv.Perm.sameCycle_permCongr (Γ.rotB * Γ.rotW) Γ.rotB⁻¹).mpr h'
  invFun := Quotient.lift (fun e : Γ.E ↦ (Quotient.mk _ (Γ.rotB e) : Γ.mirror.Face)) fun x y h ↦ by
    have hEq : (Γ.mirror.facePerm : Equiv.Perm Γ.E) = Γ.rotB * Γ.rotW := Γ.facePerm_mirror
    have hconj : Γ.rotB.permCongr Γ.facePerm⁻¹ = Γ.rotB * Γ.rotW := by
      rw [Equiv.permCongr_eq_mul, facePerm_def]
      group
    have h' : (Γ.mirror.facePerm : Equiv.Perm Γ.E).SameCycle (Γ.rotB x) (Γ.rotB y) := by
      rw [hEq, ← hconj]
      exact (Equiv.Perm.sameCycle_permCongr Γ.facePerm⁻¹ Γ.rotB).mpr
        (Equiv.Perm.sameCycle_inv.mpr h)
    exact Quotient.sound h'
  left_inv := Quotient.ind fun e ↦
    congrArg (Quotient.mk (Equiv.Perm.SameCycle.setoid Γ.mirror.facePerm))
      (Γ.rotB.apply_symm_apply (e : Γ.E))
  right_inv := Quotient.ind fun e ↦
    congrArg (Quotient.mk (Equiv.Perm.SameCycle.setoid Γ.facePerm))
      (Γ.rotB.symm_apply_apply e)

/-- `mirrorFaceEquiv` sends the mirror face of `e` to the face of `Γ.rotB⁻¹ e`. -/
@[simp] theorem mirrorFaceEquiv_mk (e : Γ.E) :
    Γ.mirrorFaceEquiv (Quotient.mk _ e) = Quotient.mk _ (Γ.rotB⁻¹ e) := (rfl)

/-- `mirrorFaceEquiv.symm` sends the face of `e` to the mirror face of `Γ.rotB e`. -/
@[simp] theorem mirrorFaceEquiv_symm_mk (e : Γ.E) :
    Γ.mirrorFaceEquiv.symm (Quotient.mk _ e) = Quotient.mk _ (Γ.rotB e) := (rfl)

/-- Orientation reversal leaves the subgroup generated by the two vertex rotations unchanged. -/
@[simp] theorem rotationGroup_mirror : Γ.mirror.rotationGroup = Γ.rotationGroup := by
  rw [← Γ.mirror.closure_pair_eq_rotationGroup, rotB_mirror, rotW_mirror,
    ← Γ.closure_pair_eq_rotationGroup]
  exact (by
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
    · rintro x (rfl | rfl)
      · exact inv_mem (Subgroup.subset_closure (by simp))
      · exact inv_mem (Subgroup.subset_closure (by simp))
    · rintro x (rfl | rfl)
      · simpa only [SetLike.mem_coe, inv_inv] using
          inv_mem (Subgroup.subset_closure (Set.mem_insert Γ.rotB⁻¹ {Γ.rotW⁻¹}))
      · simpa only [SetLike.mem_coe, inv_inv] using
          inv_mem (Subgroup.subset_closure
            (Set.mem_insert_of_mem Γ.rotB⁻¹ (Set.mem_singleton Γ.rotW⁻¹))) :
    Subgroup.closure {Γ.rotB⁻¹, Γ.rotW⁻¹} = Subgroup.closure {Γ.rotB, Γ.rotW})

/-- Orientation reversal preserves connectedness. -/
@[simp] theorem isConnected_mirror_iff : Γ.mirror.IsConnected ↔ Γ.IsConnected := by
  rw [isConnected_def, isConnected_def, rotationGroup_mirror]
  exact Iff.rfl

/-- Orientation reversal preserves the degree of every black vertex. -/
@[simp] theorem blackDegree_mirror (b : Γ.B) : Γ.mirror.blackDegree b = Γ.blackDegree b := by
  let b' : Γ.mirror.B := b
  change Γ.mirror.blackDegree b' = Γ.blackDegree b
  rw [Γ.mirror.blackDegree_def b', Γ.blackDegree_def b]
  exact Fintype.card_congr (Equiv.refl _)

/-- Orientation reversal preserves the degree of every white vertex. -/
@[simp] theorem whiteDegree_mirror (w : Γ.W) : Γ.mirror.whiteDegree w = Γ.whiteDegree w := by
  let w' : Γ.mirror.W := w
  change Γ.mirror.whiteDegree w' = Γ.whiteDegree w
  rw [Γ.mirror.whiteDegree_def w', Γ.whiteDegree_def w]
  exact Fintype.card_congr (Equiv.refl _)

/-- Orientation reversal preserves the number of faces. -/
@[simp] theorem faceCount_mirror : Γ.mirror.faceCount = Γ.faceCount := by
  rw [faceCount_def, faceCount_def]
  exact Fintype.card_congr Γ.mirrorFaceEquiv

/-- Orientation reversal preserves the Euler characteristic. -/
@[simp] theorem eulerChar_mirror : Γ.mirror.eulerChar = Γ.eulerChar := by
  rw [eulerChar_def, eulerChar_def, faceCount_mirror]
  rfl

/-- Orientation reversal preserves the combinatorial genus. -/
@[simp] theorem genus_mirror : Γ.mirror.genus = Γ.genus := by
  rw [genus_def, genus_def, eulerChar_mirror]

/-- Colour exchange commutes with orientation reversal on the nose. -/
@[simp] theorem swap01_mirror : Γ.mirror.swap01 = Γ.swap01.mirror := (rfl)

end Mirror

/-- An isomorphism of bipartite ribbon graphs induces an isomorphism between their orientation
reversals with the same underlying edge and vertex equivalences. -/
def Iso.mirror {Γ Δ : BipartiteRibbonGraph.{u}} (f : Γ.Iso Δ) : Γ.mirror.Iso Δ.mirror where
  edge := f.edge
  black := f.black
  white := f.white
  map_blackEnd := f.map_blackEnd
  map_whiteEnd := f.map_whiteEnd
  map_rotB := f.map_rotB.inverses_right Γ.rotB.right_inv Δ.rotB.left_inv
  map_rotW := f.map_rotW.inverses_right Γ.rotW.right_inv Δ.rotW.left_inv

/-- The mirrored isomorphism acts on edges by `f.edge`. -/
@[simp] theorem Iso.mirror_edge_apply {Γ Δ : BipartiteRibbonGraph.{u}} (f : Γ.Iso Δ) (e : Γ.E) :
    f.mirror.edge e = f.edge e := (rfl)

/-- The mirrored isomorphism acts on black vertices by `f.black`. -/
@[simp] theorem Iso.mirror_black_apply {Γ Δ : BipartiteRibbonGraph.{u}} (f : Γ.Iso Δ) (b : Γ.B) :
    f.mirror.black b = f.black b := (rfl)

/-- The mirrored isomorphism acts on white vertices by `f.white`. -/
@[simp] theorem Iso.mirror_white_apply {Γ Δ : BipartiteRibbonGraph.{u}} (f : Γ.Iso Δ) (w : Γ.W) :
    f.mirror.white w = f.white w := (rfl)

/-- A bipartite ribbon graph is reflexible (achiral) when it is isomorphic to its orientation
reversal. -/
def IsReflexible (Γ : BipartiteRibbonGraph.{u}) : Prop :=
  Nonempty (Γ.Iso Γ.mirror)

/-- A bipartite ribbon graph is reflexible if and only if `Γ.Iso Γ.mirror` is nonempty. -/
@[grind =] theorem isReflexible_iff (Γ : BipartiteRibbonGraph.{u}) :
    Γ.IsReflexible ↔ Nonempty (Γ.Iso Γ.mirror) := Iff.rfl

/-- Reflexibility is invariant under isomorphism of bipartite ribbon graphs. -/
theorem Iso.isReflexible_iff {Γ Δ : BipartiteRibbonGraph.{u}} (f : Γ.Iso Δ) :
    Γ.IsReflexible ↔ Δ.IsReflexible := by
  rw [BipartiteRibbonGraph.isReflexible_iff, BipartiteRibbonGraph.isReflexible_iff]
  exact ⟨fun ⟨g⟩ ↦ ⟨f.symm.trans (g.trans f.mirror)⟩,
    fun ⟨g⟩ ↦ ⟨f.trans (g.trans f.symm.mirror)⟩⟩

/-- A bipartite ribbon graph is reflexible if and only if its mirror is reflexible. -/
@[simp] theorem isReflexible_mirror_iff (Γ : BipartiteRibbonGraph.{u}) :
    Γ.mirror.IsReflexible ↔ Γ.IsReflexible := by
  rw [isReflexible_iff, isReflexible_iff]
  refine ⟨fun ⟨f⟩ ↦ ⟨?_⟩, fun ⟨f⟩ ↦ ⟨f.mirror⟩⟩
  have hf : Γ.mirror.mirror.Iso Γ.mirror := f.symm
  rwa [mirror_mirror] at hf

/-- The two-edge segment dessin is reflexible because both of its vertex rotations are
involutions. -/
theorem isReflexible_segmentDessin : segmentDessin.IsReflexible := by
  rw [segmentDessin_def, isReflexible_iff]
  have hB : PermutationTriple.chebyshevTriple.ribbonGraph.rotB =
      PermutationTriple.chebyshevTriple.ribbonGraph.mirror.rotB := by
    rw [rotB_mirror, PermutationTriple.rotB_ribbonGraph]
    exact (by rw [PermutationTriple.chebyshevTriple_σ0, inv_one] :
      PermutationTriple.chebyshevTriple.σ0 = PermutationTriple.chebyshevTriple.σ0⁻¹)
  have hW : PermutationTriple.chebyshevTriple.ribbonGraph.rotW =
      PermutationTriple.chebyshevTriple.ribbonGraph.mirror.rotW := by
    rw [rotW_mirror, PermutationTriple.rotW_ribbonGraph]
    exact (by rw [PermutationTriple.chebyshevTriple_σ1]; decide :
      PermutationTriple.chebyshevTriple.σ1 = PermutationTriple.chebyshevTriple.σ1⁻¹)
  exact ⟨{
    edge := Equiv.refl _
    black := Equiv.refl _
    white := Equiv.refl _
    map_blackEnd := fun _ ↦ rfl
    map_whiteEnd := fun _ ↦ rfl
    map_rotB := fun i ↦ DFunLike.congr_fun hB i
    map_rotW := fun i ↦ DFunLike.congr_fun hW i }⟩

/-- A connected six-edge bipartite ribbon graph with black rotation `(0 1 2 3 4 5)` and white
rotation `(0 1 3)`, whose cyclic asymmetries around the single black vertex make it chiral. -/
@[expose] def chiralDessin : BipartiteRibbonGraph :=
  (PermutationTriple.ofTwo (finRotate 6) (Equiv.swap 0 1 * Equiv.swap 1 3)).ribbonGraph

/-- Defining characterization of `BipartiteRibbonGraph.chiralDessin`. -/
theorem chiralDessin_def :
    chiralDessin =
      (PermutationTriple.ofTwo (finRotate 6) (Equiv.swap 0 1 * Equiv.swap 1 3)).ribbonGraph :=
  (rfl)

/-- The six-edge chiral dessin has six edges. -/
@[simp] theorem card_E_chiralDessin : Fintype.card chiralDessin.E = 6 := by
  rw [chiralDessin_def]
  exact PermutationTriple.card_E_ribbonGraph _

/-- The six-edge chiral dessin is connected. -/
theorem isConnected_chiralDessin : chiralDessin.IsConnected := by
  rw [chiralDessin_def, PermutationTriple.isConnected_ribbonGraph,
    PermutationTriple.isConnected_iff]
  refine ⟨by decide, isPretransitive_of_finRotate_mem ?_⟩
  simpa only [PermutationTriple.ofTwo_σ0] using
    PermutationTriple.σ0_mem_monodromyGroup
      (PermutationTriple.ofTwo (finRotate 6) (Equiv.swap 0 1 * Equiv.swap 1 3))

/-- The six-edge chiral dessin is not isomorphic to its orientation reversal. -/
theorem not_isReflexible_chiralDessin : ¬ chiralDessin.IsReflexible := by
  rw [chiralDessin_def, isReflexible_iff]
  rintro ⟨f⟩
  let r : Equiv.Perm (Fin 6) := finRotate 6
  let s : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 1 3
  let τ : Equiv.Perm (Fin 6) := f.edge
  have hrotB : ((PermutationTriple.ofTwo r s).ribbonGraph.rotB : Equiv.Perm (Fin 6)) = r :=
    (PermutationTriple.rotB_ribbonGraph _).trans (PermutationTriple.ofTwo_σ0 r s)
  have hrotW : ((PermutationTriple.ofTwo r s).ribbonGraph.rotW : Equiv.Perm (Fin 6)) = s :=
    (PermutationTriple.rotW_ribbonGraph _).trans (PermutationTriple.ofTwo_σ1 r s)
  have hr : ∀ i : Fin 6, τ (r i) = r⁻¹ (τ i) := fun i ↦ by
    have hi : τ (((PermutationTriple.ofTwo r s).ribbonGraph.rotB : Equiv.Perm (Fin 6)) i) =
        ((PermutationTriple.ofTwo r s).ribbonGraph.rotB : Equiv.Perm (Fin 6))⁻¹ (τ i) :=
      f.map_rotB i
    rwa [hrotB] at hi
  have hs : ∀ i : Fin 6, τ (s i) = s⁻¹ (τ i) := fun i ↦ by
    have hi : τ (((PermutationTriple.ofTwo r s).ribbonGraph.rotW : Equiv.Perm (Fin 6)) i) =
        ((PermutationTriple.ofTwo r s).ribbonGraph.rotW : Equiv.Perm (Fin 6))⁻¹ (τ i) :=
      f.map_rotW i
    rwa [hrotW] at hi
  have hr0 : r 0 = 1 := by decide
  have hs0 : s 0 = 1 := by decide
  have heq : r⁻¹ (τ 0) = s⁻¹ (τ 0) := by
    have h1 := hr 0
    have h2 := hs 0
    rw [hr0] at h1
    rw [hs0] at h2
    exact h1.symm.trans h2
  have hkey : ∀ x : Fin 6, r⁻¹ x = s⁻¹ x → x = 1 := by decide
  have hτ0 : τ 0 = 1 := hkey (τ 0) heq
  have hτ1 : τ 1 = 0 := by
    have h1 := hr 0
    rw [hr0, hτ0] at h1
    exact h1.trans (by decide : r⁻¹ 1 = 0)
  have hτ2 : τ 2 = 5 := by
    have h2 := hr 1
    rw [(by decide : r 1 = 2), hτ1] at h2
    exact h2.trans (by decide : r⁻¹ 0 = 5)
  have hτ3_r : τ 3 = 4 := by
    have h3 := hr 2
    rw [(by decide : r 2 = 3), hτ2] at h3
    exact h3.trans (by decide : r⁻¹ 5 = 4)
  have hτ3_s : τ 3 = 3 := by
    have h3 := hs 1
    rw [(by decide : s 1 = 3), hτ1] at h3
    exact h3.trans (by decide : s⁻¹ 0 = 3)
  exact absurd (hτ3_r.symm.trans hτ3_s) (by decide)

/-- Non-vacuity and non-tautology witness for `IsReflexible`: there exist nontrivial connected
bipartite ribbon graphs that are reflexible and nontrivial connected bipartite ribbon graphs that
are chiral (`¬ IsReflexible`). -/
theorem exists_nontrivial_isReflexible_and_isConnected_not_isReflexible :
    (∃ Γ : BipartiteRibbonGraph.{0}, Nontrivial Γ.E ∧ Γ.IsConnected ∧ Γ.IsReflexible) ∧
      (∃ Γ : BipartiteRibbonGraph.{0}, Nontrivial Γ.E ∧ Γ.IsConnected ∧ ¬ Γ.IsReflexible) := by
  have hseg : Nontrivial segmentDessin.E :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_E_segmentDessin]; omega)
  have hchi : Nontrivial chiralDessin.E :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_E_chiralDessin]; omega)
  exact ⟨⟨segmentDessin, hseg, isConnected_segmentDessin, isReflexible_segmentDessin⟩,
    ⟨chiralDessin, hchi, isConnected_chiralDessin, not_isReflexible_chiralDessin⟩⟩

/-! ### Disjoint union and global component Euler bound -/

/-- If `σ₁` and `σ₂` act as single cycles on every fibre of `f₁` and `f₂` respectively, then
`Equiv.Perm.sumCongr σ₁ σ₂` acts as a single cycle on every fibre of `Sum.map f₁ f₂`. -/
theorem _root_.Equiv.Perm.isCycleOn_sumCongr_preimage_sumMap {α₁ α₂ β₁ β₂ : Type*}
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₂} {σ₁ : Equiv.Perm α₁} {σ₂ : Equiv.Perm α₂}
    (h₁ : ∀ b₁, σ₁.IsCycleOn (f₁ ⁻¹' {b₁})) (h₂ : ∀ b₂, σ₂.IsCycleOn (f₂ ⁻¹' {b₂}))
    (b : β₁ ⊕ β₂) :
    (Equiv.Perm.sumCongr σ₁ σ₂).IsCycleOn (Sum.map f₁ f₂ ⁻¹' {b}) := by
  rcases b with b₁ | b₂
  · refine ⟨⟨?_, (Equiv.Perm.sumCongr σ₁ σ₂).injective.injOn, ?_⟩, ?_⟩
    · rintro (e₁ | e₂) he
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Equiv.Perm.sumCongr_apply,
          Sum.map_inl, Sum.inl.injEq] at he ⊢
        exact (h₁ b₁).1.mapsTo he
      · simp at he
    · rintro (e₁ | e₂) he
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Sum.map_inl, Sum.inl.injEq] at he
        obtain ⟨e₁', he₁', rfl⟩ := (h₁ b₁).1.surjOn he
        exact ⟨.inl e₁', by simpa using he₁', rfl⟩
      · simp at he
    · rintro (x₁ | x₂) hx (y₁ | y₂) hy
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Sum.map_inl, Sum.inl.injEq] at hx hy
        exact Equiv.Perm.sameCycle_sumCongr_inl.mpr ((h₁ b₁).2 hx hy)
      · simp at hy
      · simp at hx
      · simp at hx
  · refine ⟨⟨?_, (Equiv.Perm.sumCongr σ₁ σ₂).injective.injOn, ?_⟩, ?_⟩
    · rintro (e₁ | e₂) he
      · simp at he
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Equiv.Perm.sumCongr_apply,
          Sum.map_inr, Sum.inr.injEq] at he ⊢
        exact (h₂ b₂).1.mapsTo he
    · rintro (e₁ | e₂) he
      · simp at he
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Sum.map_inr, Sum.inr.injEq] at he
        obtain ⟨e₂', he₂', rfl⟩ := (h₂ b₂).1.surjOn he
        exact ⟨.inr e₂', by simpa using he₂', rfl⟩
    · rintro (x₁ | x₂) hx (y₁ | y₂) hy
      · simp at hx
      · simp at hx
      · simp at hy
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Sum.map_inr, Sum.inr.injEq] at hx hy
        exact Equiv.Perm.sameCycle_sumCongr_inr.mpr ((h₂ b₂).2 hx hy)

section DisjointUnion

variable (Γ Δ Θ : BipartiteRibbonGraph.{u})

/-- The disjoint union of two finite bipartite ribbon graphs, placing their edge sets and black
and white vertex sets side by side via `Sum` and acting summandwise on vertex rotations. -/
@[expose] def disjointUnion : BipartiteRibbonGraph.{u} where
  E := Γ.E ⊕ Δ.E
  B := Γ.B ⊕ Δ.B
  W := Γ.W ⊕ Δ.W
  fintypeE := inferInstance
  fintypeB := inferInstance
  fintypeW := inferInstance
  decidableEqE := inferInstance
  decidableEqB := inferInstance
  decidableEqW := inferInstance
  blackEnd := Sum.map Γ.blackEnd Δ.blackEnd
  whiteEnd := Sum.map Γ.whiteEnd Δ.whiteEnd
  rotB := Equiv.Perm.sumCongr Γ.rotB Δ.rotB
  rotW := Equiv.Perm.sumCongr Γ.rotW Δ.rotW
  blackEnd_surjective := Γ.blackEnd_surjective.sumMap Δ.blackEnd_surjective
  whiteEnd_surjective := Γ.whiteEnd_surjective.sumMap Δ.whiteEnd_surjective
  isCycleOn_rotB := Equiv.Perm.isCycleOn_sumCongr_preimage_sumMap Γ.isCycleOn_rotB Δ.isCycleOn_rotB
  isCycleOn_rotW := Equiv.Perm.isCycleOn_sumCongr_preimage_sumMap Γ.isCycleOn_rotW Δ.isCycleOn_rotW

/-- Defining characterization of `BipartiteRibbonGraph.disjointUnion` on `Sum` carriers. -/
theorem disjointUnion_def :
    Γ.disjointUnion Δ =
      { E := Γ.E ⊕ Δ.E
        B := Γ.B ⊕ Δ.B
        W := Γ.W ⊕ Δ.W
        fintypeE := inferInstance
        fintypeB := inferInstance
        fintypeW := inferInstance
        decidableEqE := inferInstance
        decidableEqB := inferInstance
        decidableEqW := inferInstance
        blackEnd := Sum.map Γ.blackEnd Δ.blackEnd
        whiteEnd := Sum.map Γ.whiteEnd Δ.whiteEnd
        rotB := Equiv.Perm.sumCongr Γ.rotB Δ.rotB
        rotW := Equiv.Perm.sumCongr Γ.rotW Δ.rotW
        blackEnd_surjective := Γ.blackEnd_surjective.sumMap Δ.blackEnd_surjective
        whiteEnd_surjective := Γ.whiteEnd_surjective.sumMap Δ.whiteEnd_surjective
        isCycleOn_rotB :=
          Equiv.Perm.isCycleOn_sumCongr_preimage_sumMap Γ.isCycleOn_rotB Δ.isCycleOn_rotB
        isCycleOn_rotW :=
          Equiv.Perm.isCycleOn_sumCongr_preimage_sumMap Γ.isCycleOn_rotW Δ.isCycleOn_rotW } :=
  (rfl)

/-- Black incidence of a left-summand edge in `Γ.disjointUnion Δ`. -/
@[simp, grind =] theorem blackEnd_disjointUnion_inl (e : Γ.E) :
    (Γ.disjointUnion Δ).blackEnd (.inl e) = .inl (Γ.blackEnd e) := (rfl)

/-- Black incidence of a right-summand edge in `Γ.disjointUnion Δ`. -/
@[simp, grind =] theorem blackEnd_disjointUnion_inr (e : Δ.E) :
    (Γ.disjointUnion Δ).blackEnd (.inr e) = .inr (Δ.blackEnd e) := (rfl)

/-- White incidence of a left-summand edge in `Γ.disjointUnion Δ`. -/
@[simp, grind =] theorem whiteEnd_disjointUnion_inl (e : Γ.E) :
    (Γ.disjointUnion Δ).whiteEnd (.inl e) = .inl (Γ.whiteEnd e) := (rfl)

/-- White incidence of a right-summand edge in `Γ.disjointUnion Δ`. -/
@[simp, grind =] theorem whiteEnd_disjointUnion_inr (e : Δ.E) :
    (Γ.disjointUnion Δ).whiteEnd (.inr e) = .inr (Δ.whiteEnd e) := (rfl)

/-- The black rotation of `Γ.disjointUnion Δ` acts summandwise by `Γ.rotB` and `Δ.rotB`. -/
@[simp, grind =] theorem rotB_disjointUnion :
    (Γ.disjointUnion Δ).rotB = Equiv.Perm.sumCongr Γ.rotB Δ.rotB := (rfl)

/-- The white rotation of `Γ.disjointUnion Δ` acts summandwise by `Γ.rotW` and `Δ.rotW`. -/
@[simp, grind =] theorem rotW_disjointUnion :
    (Γ.disjointUnion Δ).rotW = Equiv.Perm.sumCongr Γ.rotW Δ.rotW := (rfl)

/-- The edge count of a disjoint union is the sum of the edge counts of its summands. -/
@[simp] theorem card_E_disjointUnion :
    Fintype.card (Γ.disjointUnion Δ).E = Fintype.card Γ.E + Fintype.card Δ.E :=
  Fintype.card_sum

/-- The black-vertex count of a disjoint union is the sum of the black-vertex counts. -/
@[simp] theorem card_B_disjointUnion :
    Fintype.card (Γ.disjointUnion Δ).B = Fintype.card Γ.B + Fintype.card Δ.B :=
  Fintype.card_sum

/-- The white-vertex count of a disjoint union is the sum of the white-vertex counts. -/
@[simp] theorem card_W_disjointUnion :
    Fintype.card (Γ.disjointUnion Δ).W = Fintype.card Γ.W + Fintype.card Δ.W :=
  Fintype.card_sum

/-- The face permutation of a disjoint union acts summandwise by the two face permutations. -/
@[simp] theorem facePerm_disjointUnion :
    (Γ.disjointUnion Δ).facePerm = Equiv.Perm.sumCongr Γ.facePerm Δ.facePerm := by
  rw [facePerm_def, rotW_disjointUnion, rotB_disjointUnion]
  exact (by rw [Equiv.Perm.sumCongr_mul, Equiv.Perm.sumCongr_inv, ← facePerm_def, ← facePerm_def] :
    (Equiv.Perm.sumCongr Γ.rotW Δ.rotW * Equiv.Perm.sumCongr Γ.rotB Δ.rotB)⁻¹ =
      Equiv.Perm.sumCongr Γ.facePerm Δ.facePerm)

/-- The faces of a disjoint union decompose as the disjoint sum of the faces of the summands. -/
def disjointUnionFaceEquiv : (Γ.disjointUnion Δ).Face ≃ Γ.Face ⊕ Δ.Face :=
  (Quotient.congrRight fun e e' ↦ by
    change (Γ.disjointUnion Δ).facePerm.SameCycle e e' ↔
      (Equiv.Perm.sumCongr Γ.facePerm Δ.facePerm).SameCycle e e'
    rw [facePerm_disjointUnion]
    exact Iff.rfl).trans
    (Equiv.Perm.sameCycleQuotientSumCongrEquiv Γ.facePerm Δ.facePerm)

/-- `disjointUnionFaceEquiv` sends the face of a left-summand edge to the left summand. -/
@[simp] theorem disjointUnionFaceEquiv_mk_inl (e : Γ.E) :
    disjointUnionFaceEquiv Γ Δ (Quotient.mk _ (.inl e)) = .inl (Quotient.mk _ e) :=
  Equiv.Perm.sameCycleQuotientSumCongrEquiv_mk_inl Γ.facePerm Δ.facePerm e

/-- `disjointUnionFaceEquiv` sends the face of a right-summand edge to the right summand. -/
@[simp] theorem disjointUnionFaceEquiv_mk_inr (e : Δ.E) :
    disjointUnionFaceEquiv Γ Δ (Quotient.mk _ (.inr e)) = .inr (Quotient.mk _ e) :=
  Equiv.Perm.sameCycleQuotientSumCongrEquiv_mk_inr Γ.facePerm Δ.facePerm e

/-- `disjointUnionFaceEquiv.symm` sends a left-summand face to the corresponding disjoint-union
face. -/
@[simp] theorem disjointUnionFaceEquiv_symm_inl_mk (e : Γ.E) :
    (disjointUnionFaceEquiv Γ Δ).symm (.inl (Quotient.mk _ e)) = Quotient.mk _ (.inl e) := by
  apply (disjointUnionFaceEquiv Γ Δ).injective
  rw [Equiv.apply_symm_apply, disjointUnionFaceEquiv_mk_inl]

/-- `disjointUnionFaceEquiv.symm` sends a right-summand face to the corresponding disjoint-union
face. -/
@[simp] theorem disjointUnionFaceEquiv_symm_inr_mk (e : Δ.E) :
    (disjointUnionFaceEquiv Γ Δ).symm (.inr (Quotient.mk _ e)) = Quotient.mk _ (.inr e) := by
  apply (disjointUnionFaceEquiv Γ Δ).injective
  rw [Equiv.apply_symm_apply, disjointUnionFaceEquiv_mk_inr]

private theorem mem_map_sumCongrHom_of_mem_rotationGroup_disjointUnion
    {g' : Equiv.Perm (Γ.E ⊕ Δ.E)} (hg : g' ∈ (Γ.disjointUnion Δ).rotationGroup) :
    g' ∈ (Γ.rotationGroup.prod Δ.rotationGroup).map (Equiv.Perm.sumCongrHom Γ.E Δ.E) := by
  have hcl : ((Γ.disjointUnion Δ).rotationGroup : Subgroup (Equiv.Perm (Γ.E ⊕ Δ.E))) =
      Subgroup.closure {Equiv.Perm.sumCongr Γ.rotB Δ.rotB,
        Equiv.Perm.sumCongr Γ.rotW Δ.rotW} :=
    (Γ.disjointUnion Δ).closure_pair_eq_rotationGroup.symm
  have hg' : g' ∈ Subgroup.closure
      {Equiv.Perm.sumCongr Γ.rotB Δ.rotB, Equiv.Perm.sumCongr Γ.rotW Δ.rotW} := by
    change g' ∈ ((Γ.disjointUnion Δ).rotationGroup : Subgroup (Equiv.Perm (Γ.E ⊕ Δ.E))) at hg
    rwa [hcl] at hg
  refine ((Subgroup.closure_le _).mpr ?_) hg'
  rintro _ (rfl | rfl)
  · exact Subgroup.mem_map.mpr ⟨(Γ.rotB, Δ.rotB),
      Subgroup.mem_prod.mpr ⟨Γ.rotB_mem_rotationGroup, Δ.rotB_mem_rotationGroup⟩, rfl⟩
  · exact Subgroup.mem_map.mpr ⟨(Γ.rotW, Δ.rotW),
      Subgroup.mem_prod.mpr ⟨Γ.rotW_mem_rotationGroup, Δ.rotW_mem_rotationGroup⟩, rfl⟩

private theorem exists_sumCongr_mem_rotationGroup_left {g : Equiv.Perm Γ.E}
    (hg : g ∈ Γ.rotationGroup) :
    ∃ h : Equiv.Perm Δ.E, Equiv.Perm.sumCongr g h ∈ (Γ.disjointUnion Δ).rotationGroup := by
  let S : Subgroup (Equiv.Perm Γ.E) :=
    { carrier := {x | ∃ h : Equiv.Perm Δ.E,
        Equiv.Perm.sumCongr x h ∈ (Γ.disjointUnion Δ).rotationGroup}
      one_mem' := ⟨1, by rw [Equiv.Perm.sumCongr_one]; exact one_mem _⟩
      mul_mem' := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦
        ⟨h₁ * h₂, by rw [← Equiv.Perm.sumCongr_mul]; exact mul_mem hh₁ hh₂⟩
      inv_mem' := fun ⟨h, hh⟩ ↦
        ⟨h⁻¹, by rw [← Equiv.Perm.sumCongr_inv]; exact inv_mem hh⟩ }
  suffices Γ.rotationGroup ≤ S from this hg
  rw [← Γ.closure_pair_eq_rotationGroup, Subgroup.closure_le]
  rintro x (rfl | rfl)
  · exact ⟨Δ.rotB, (Γ.disjointUnion Δ).rotB_mem_rotationGroup⟩
  · exact ⟨Δ.rotW, (Γ.disjointUnion Δ).rotW_mem_rotationGroup⟩

private theorem exists_sumCongr_mem_rotationGroup_right {h : Equiv.Perm Δ.E}
    (hh : h ∈ Δ.rotationGroup) :
    ∃ g : Equiv.Perm Γ.E, Equiv.Perm.sumCongr g h ∈ (Γ.disjointUnion Δ).rotationGroup := by
  let S : Subgroup (Equiv.Perm Δ.E) :=
    { carrier := {y | ∃ g : Equiv.Perm Γ.E,
        Equiv.Perm.sumCongr g y ∈ (Γ.disjointUnion Δ).rotationGroup}
      one_mem' := ⟨1, by rw [Equiv.Perm.sumCongr_one]; exact one_mem _⟩
      mul_mem' := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦
        ⟨g₁ * g₂, by rw [← Equiv.Perm.sumCongr_mul]; exact mul_mem hg₁ hg₂⟩
      inv_mem' := fun ⟨g, hg⟩ ↦
        ⟨g⁻¹, by rw [← Equiv.Perm.sumCongr_inv]; exact inv_mem hg⟩ }
  suffices Δ.rotationGroup ≤ S from this hh
  rw [← Δ.closure_pair_eq_rotationGroup, Subgroup.closure_le]
  rintro y (rfl | rfl)
  · exact ⟨Γ.rotB, (Γ.disjointUnion Δ).rotB_mem_rotationGroup⟩
  · exact ⟨Γ.rotW, (Γ.disjointUnion Δ).rotW_mem_rotationGroup⟩

/-- The connected components of a disjoint union decompose as the disjoint sum of the connected
components of the two summands. -/
def disjointUnionConnectedComponentEquiv :
    (Γ.disjointUnion Δ).ConnectedComponent ≃ Γ.ConnectedComponent ⊕ Δ.ConnectedComponent where
  toFun := Quotient.lift (Sum.map Quotient.mk'' Quotient.mk'') <| by
    rintro (x | y) (x' | y') ⟨g, hg⟩
    · let g' : Equiv.Perm (Γ.E ⊕ Δ.E) := g.val
      obtain ⟨p, hp, hpg⟩ := Subgroup.mem_map.mp
        (mem_map_sumCongrHom_of_mem_rotationGroup_disjointUnion Γ Δ (g' := g') g.property)
      have hg' : g' (Sum.inl x') = Sum.inl x := hg
      rw [← hpg, Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl] at hg'
      exact congrArg Sum.inl (Quotient.sound' ⟨⟨p.1, (Subgroup.mem_prod.mp hp).1⟩, Sum.inl.inj hg'⟩)
    · let g' : Equiv.Perm (Γ.E ⊕ Δ.E) := g.val
      obtain ⟨p, -, hpg⟩ := Subgroup.mem_map.mp
        (mem_map_sumCongrHom_of_mem_rotationGroup_disjointUnion Γ Δ (g' := g') g.property)
      have hg' : g' (Sum.inr y') = Sum.inl x := hg
      rw [← hpg, Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr] at hg'
      cases hg'
    · let g' : Equiv.Perm (Γ.E ⊕ Δ.E) := g.val
      obtain ⟨p, -, hpg⟩ := Subgroup.mem_map.mp
        (mem_map_sumCongrHom_of_mem_rotationGroup_disjointUnion Γ Δ (g' := g') g.property)
      have hg' : g' (Sum.inl x') = Sum.inr y := hg
      rw [← hpg, Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl] at hg'
      cases hg'
    · let g' : Equiv.Perm (Γ.E ⊕ Δ.E) := g.val
      obtain ⟨p, hp, hpg⟩ := Subgroup.mem_map.mp
        (mem_map_sumCongrHom_of_mem_rotationGroup_disjointUnion Γ Δ (g' := g') g.property)
      have hg' : g' (Sum.inr y') = Sum.inr y := hg
      rw [← hpg, Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr] at hg'
      exact congrArg Sum.inr
        (Quotient.sound' ⟨⟨p.2, (Subgroup.mem_prod.mp hp).2⟩, Sum.inr.inj hg'⟩)
  invFun := Sum.elim
    (Quotient.map' Sum.inl fun x x' ⟨g, hg⟩ ↦ by
      obtain ⟨h, hh⟩ := exists_sumCongr_mem_rotationGroup_left Γ Δ g.property
      refine ⟨⟨Equiv.Perm.sumCongr g.val h, hh⟩, ?_⟩
      change Equiv.Perm.sumCongr g.val h (.inl x') = .inl x
      rw [Equiv.Perm.sumCongr_apply, Sum.map_inl]
      exact congrArg Sum.inl hg)
    (Quotient.map' Sum.inr fun y y' ⟨h, hh⟩ ↦ by
      obtain ⟨g, hg⟩ := exists_sumCongr_mem_rotationGroup_right Γ Δ h.property
      refine ⟨⟨Equiv.Perm.sumCongr g h.val, hg⟩, ?_⟩
      change Equiv.Perm.sumCongr g h.val (.inr y') = .inr y
      rw [Equiv.Perm.sumCongr_apply, Sum.map_inr]
      exact congrArg Sum.inr hh)
  left_inv q := Quotient.inductionOn q fun z ↦ by rcases z with x | y <;> rfl
  right_inv q := by
    rcases q with q | q <;> exact Quotient.inductionOn q fun _ ↦ rfl

/-- `disjointUnionConnectedComponentEquiv` maps a left-summand component to the left summand. -/
@[simp] theorem disjointUnionConnectedComponentEquiv_mk_inl (e : Γ.E) :
    disjointUnionConnectedComponentEquiv Γ Δ (Quotient.mk'' (.inl e)) =
      .inl (Quotient.mk'' e) := (rfl)

/-- `disjointUnionConnectedComponentEquiv` maps a right-summand component to the right summand. -/
@[simp] theorem disjointUnionConnectedComponentEquiv_mk_inr (e : Δ.E) :
    disjointUnionConnectedComponentEquiv Γ Δ (Quotient.mk'' (.inr e)) =
      .inr (Quotient.mk'' e) := (rfl)

/-- `disjointUnionConnectedComponentEquiv.symm` embeds a left-summand connected component into the
disjoint union. -/
@[simp] theorem disjointUnionConnectedComponentEquiv_symm_inl_mk (e : Γ.E) :
    (disjointUnionConnectedComponentEquiv Γ Δ).symm (.inl (Quotient.mk'' e)) =
      Quotient.mk'' (.inl e) := (rfl)

/-- `disjointUnionConnectedComponentEquiv.symm` embeds a right-summand connected component into the
disjoint union. -/
@[simp] theorem disjointUnionConnectedComponentEquiv_symm_inr_mk (e : Δ.E) :
    (disjointUnionConnectedComponentEquiv Γ Δ).symm (.inr (Quotient.mk'' e)) =
      Quotient.mk'' (.inr e) := (rfl)

/-- Face count is additive across disjoint unions of bipartite ribbon graphs. -/
@[simp] theorem faceCount_disjointUnion :
    (Γ.disjointUnion Δ).faceCount = Γ.faceCount + Δ.faceCount := by
  rw [faceCount_def, faceCount_def, faceCount_def,
    Fintype.card_congr (disjointUnionFaceEquiv Γ Δ), Fintype.card_sum]

/-- Connected-component count is additive across disjoint unions of bipartite ribbon graphs. -/
@[simp] theorem card_connectedComponent_disjointUnion :
    Fintype.card (Γ.disjointUnion Δ).ConnectedComponent =
      Fintype.card Γ.ConnectedComponent + Fintype.card Δ.ConnectedComponent := by
  rw [Fintype.card_congr (disjointUnionConnectedComponentEquiv Γ Δ), Fintype.card_sum]

/-- Euler characteristic is additive across disjoint unions of bipartite ribbon graphs. -/
@[simp] theorem eulerChar_disjointUnion :
    (Γ.disjointUnion Δ).eulerChar = Γ.eulerChar + Δ.eulerChar := by
  rw [eulerChar_def, eulerChar_def, eulerChar_def, card_B_disjointUnion, card_W_disjointUnion,
    faceCount_disjointUnion, card_E_disjointUnion]
  push_cast
  ring

/-- The disjoint union of two bipartite ribbon graphs with nonempty edge sets is disconnected. -/
theorem not_isConnected_disjointUnion [Nonempty Γ.E] [Nonempty Δ.E] :
    ¬ (Γ.disjointUnion Δ).IsConnected := by
  rw [isConnected_iff_card_connectedComponent_eq_one, card_connectedComponent_disjointUnion]
  have hΓ : 0 < Fintype.card Γ.ConnectedComponent :=
    Fintype.card_pos_iff.mpr ((nonempty_quotient_iff _).mpr inferInstance)
  have hΔ : 0 < Fintype.card Δ.ConnectedComponent :=
    Fintype.card_pos_iff.mpr ((nonempty_quotient_iff _).mpr inferInstance)
  omega

/-- Symmetric braiding isomorphism swapping the two summands of a disjoint union. -/
def disjointUnionCommIso : (Γ.disjointUnion Δ).Iso (Δ.disjointUnion Γ) where
  edge := Equiv.sumComm Γ.E Δ.E
  black := Equiv.sumComm Γ.B Δ.B
  white := Equiv.sumComm Γ.W Δ.W
  map_blackEnd := by rintro (e | e) <;> rfl
  map_whiteEnd := by rintro (e | e) <;> rfl
  map_rotB := by rintro (e | e) <;> rfl
  map_rotW := by rintro (e | e) <;> rfl

/-- `disjointUnionCommIso` acts on edges by `Equiv.sumComm`. -/
@[simp] theorem disjointUnionCommIso_edge_apply (e : (Γ.disjointUnion Δ).E) :
    (disjointUnionCommIso Γ Δ).edge e = Equiv.sumComm Γ.E Δ.E e := (rfl)

/-- `disjointUnionCommIso` acts on black vertices by `Equiv.sumComm`. -/
@[simp] theorem disjointUnionCommIso_black_apply (b : (Γ.disjointUnion Δ).B) :
    (disjointUnionCommIso Γ Δ).black b = Equiv.sumComm Γ.B Δ.B b := (rfl)

/-- `disjointUnionCommIso` acts on white vertices by `Equiv.sumComm`. -/
@[simp] theorem disjointUnionCommIso_white_apply (w : (Γ.disjointUnion Δ).W) :
    (disjointUnionCommIso Γ Δ).white w = Equiv.sumComm Γ.W Δ.W w := (rfl)

/-- Associator isomorphism reassociating a threefold disjoint union of bipartite ribbon graphs. -/
def disjointUnionAssocIso :
    ((Γ.disjointUnion Δ).disjointUnion Θ).Iso (Γ.disjointUnion (Δ.disjointUnion Θ)) where
  edge := Equiv.sumAssoc Γ.E Δ.E Θ.E
  black := Equiv.sumAssoc Γ.B Δ.B Θ.B
  white := Equiv.sumAssoc Γ.W Δ.W Θ.W
  map_blackEnd := by rintro ((e | e) | e) <;> rfl
  map_whiteEnd := by rintro ((e | e) | e) <;> rfl
  map_rotB := by rintro ((e | e) | e) <;> rfl
  map_rotW := by rintro ((e | e) | e) <;> rfl

/-- `disjointUnionAssocIso` acts on edges by `Equiv.sumAssoc`. -/
@[simp] theorem disjointUnionAssocIso_edge_apply
    (e : ((Γ.disjointUnion Δ).disjointUnion Θ).E) :
    (disjointUnionAssocIso Γ Δ Θ).edge e = Equiv.sumAssoc Γ.E Δ.E Θ.E e := (rfl)

/-- `disjointUnionAssocIso` acts on black vertices by `Equiv.sumAssoc`. -/
@[simp] theorem disjointUnionAssocIso_black_apply
    (b : ((Γ.disjointUnion Δ).disjointUnion Θ).B) :
    (disjointUnionAssocIso Γ Δ Θ).black b = Equiv.sumAssoc Γ.B Δ.B Θ.B b := (rfl)

/-- `disjointUnionAssocIso` acts on white vertices by `Equiv.sumAssoc`. -/
@[simp] theorem disjointUnionAssocIso_white_apply
    (w : ((Γ.disjointUnion Δ).disjointUnion Θ).W) :
    (disjointUnionAssocIso Γ Δ Θ).white w = Equiv.sumAssoc Γ.W Δ.W Θ.W w := (rfl)

/-- Along any numbering `ν : Γ.E ≃ Fin n` of the edges, the connected components of `Γ` correspond
bijectively to the monodromy orbits of `Γ.toPermutationTriple ν`. -/
noncomputable def connectedComponentEquivMonodromyOrbit {n : ℕ} (ν : Γ.E ≃ Fin n) :
    Γ.ConnectedComponent ≃
      MulAction.orbitRel.Quotient (Γ.toPermutationTriple ν).monodromyGroup (Fin n) :=
  TauCeti.MulAction.orbitRelQuotientCongr (Γ.rotationGroupEquivMonodromyGroup ν) ν fun g e ↦ by
    change ν ((g : Equiv.Perm Γ.E) e) =
      ((Γ.rotationGroupEquivMonodromyGroup ν g :
        (Γ.toPermutationTriple ν).monodromyGroup) : Equiv.Perm (Fin n)) (ν e)
    rw [coe_rotationGroupEquivMonodromyGroup, Equiv.permCongr_apply, ν.symm_apply_apply]

/-- `connectedComponentEquivMonodromyOrbit` maps the connected component of `e` to the monodromy
orbit of `ν e`. -/
@[simp] theorem connectedComponentEquivMonodromyOrbit_mk {n : ℕ} (ν : Γ.E ≃ Fin n) (e : Γ.E) :
    Γ.connectedComponentEquivMonodromyOrbit ν (Quotient.mk'' e) = Quotient.mk'' (ν e) :=
  TauCeti.MulAction.orbitRelQuotientCongr_mk _ _ _ e

/-- `connectedComponentEquivMonodromyOrbit.symm` maps the monodromy orbit of `i` to the connected
component of `ν.symm i`. -/
@[simp] theorem connectedComponentEquivMonodromyOrbit_symm_mk {n : ℕ} (ν : Γ.E ≃ Fin n)
    (i : Fin n) :
    (Γ.connectedComponentEquivMonodromyOrbit ν).symm (Quotient.mk'' i) =
      Quotient.mk'' (ν.symm i) :=
  TauCeti.MulAction.orbitRelQuotientCongr_symm_mk _ _ _ i

end DisjointUnion

/-- Disconnected separation witness for `BipartiteRibbonGraph.genus`: the disjoint union of the
genus-zero `segmentDessin` (`χ = 2`) and the genus-one `torusDessin` (`χ = 0`) is disconnected of
total Euler characteristic `2`, so the `Int.toNat`-truncated formula `genus` returns `0` despite
containing a genus-one connected component. -/
theorem disconnected_eulerChar_two_with_torus_component :
    ¬ (segmentDessin.disjointUnion torusDessin).IsConnected ∧
      (segmentDessin.disjointUnion torusDessin).eulerChar = 2 ∧
      (segmentDessin.disjointUnion torusDessin).genus = 0 ∧
      torusDessin.genus = 1 := by
  have hseg : Nonempty segmentDessin.E :=
    Fintype.card_pos_iff.mp (by rw [card_E_segmentDessin]; omega)
  have htor : Nonempty torusDessin.E :=
    Fintype.card_pos_iff.mp (by rw [card_E_torusDessin]; omega)
  have heuler : (segmentDessin.disjointUnion torusDessin).eulerChar = 2 := by
    rw [eulerChar_disjointUnion, eulerChar_segmentDessin, eulerChar_torusDessin]
    norm_num
  refine ⟨@not_isConnected_disjointUnion _ _ hseg htor, heuler, ?_, genus_torusDessin⟩
  rw [genus_def, heuler]
  norm_num

/-! ### Automorphism action and regular (Galois) bipartite ribbon graphs -/

/-- Evaluating an automorphism on edges defines a group homomorphism into `Equiv.Perm Γ.E`. -/
def Aut.edgeHom (Γ : BipartiteRibbonGraph.{u}) : Γ.Aut →* Equiv.Perm Γ.E where
  toFun f := f.edge
  map_one' := Aut.one_edge Γ
  map_mul' f g := Aut.mul_edge f g

/-- `Aut.edgeHom` sends an automorphism `f` to its underlying edge permutation `f.edge`. -/
@[simp] theorem Aut.edgeHom_apply (Γ : BipartiteRibbonGraph.{u}) (f : Γ.Aut) :
    Aut.edgeHom Γ f = f.edge := (rfl)

/-- Every automorphism of a bipartite ribbon graph is uniquely determined by its edge
permutation. -/
theorem Aut.edgeHom_injective (Γ : BipartiteRibbonGraph.{u}) :
    Function.Injective (Aut.edgeHom Γ) :=
  fun _ _ ↦ Iso.ext

/-- A permutation of the edges lies in the image of `Aut.edgeHom` if and only if it commutes with
both vertex rotations. -/
theorem Aut.mem_edgeHom_range_iff (Γ : BipartiteRibbonGraph.{u}) (τ : Equiv.Perm Γ.E) :
    τ ∈ (Aut.edgeHom Γ).range ↔ τ * Γ.rotB = Γ.rotB * τ ∧ τ * Γ.rotW = Γ.rotW * τ := by
  rw [MonoidHom.mem_range]
  refine ⟨?_, fun ⟨hB, hW⟩ ↦
    ⟨Iso.ofEdge τ (fun e ↦ DFunLike.congr_fun hB e) (fun e ↦ DFunLike.congr_fun hW e),
      Iso.ofEdge_edge _ _ _⟩⟩
  rintro ⟨f, rfl⟩
  exact ⟨Equiv.ext fun e ↦ f.map_rotB e, Equiv.ext fun e ↦ f.map_rotW e⟩

/-- The image of `Aut.edgeHom` in `Equiv.Perm Γ.E` is the centralizer of `Γ.rotationGroup`. -/
theorem Aut.edgeHom_range_eq_centralizer (Γ : BipartiteRibbonGraph.{u}) :
    (Aut.edgeHom Γ).range = Subgroup.centralizer (Γ.rotationGroup : Set (Equiv.Perm Γ.E)) := by
  rw [← Γ.closure_pair_eq_rotationGroup, Subgroup.centralizer_closure]
  ext τ
  rw [Aut.mem_edgeHom_range_iff, Subgroup.mem_centralizer_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  exact and_congr eq_comm eq_comm

/-- Noncomputable `Fintype` structure on `Γ.Aut` transported along `Aut.edgeHom`. -/
noncomputable instance instFintypeAut (Γ : BipartiteRibbonGraph.{u}) : Fintype Γ.Aut :=
  Fintype.ofInjective (Aut.edgeHom Γ) (Aut.edgeHom_injective Γ)

/-- On a connected bipartite ribbon graph, an automorphism fixing a single edge is the identity. -/
theorem IsConnected.aut_eq_one_of_edge_apply_eq {Γ : BipartiteRibbonGraph.{u}}
    (hΓ : Γ.IsConnected) {f : Γ.Aut} {e : Γ.E} (he : f.edge e = e) : f = 1 := by
  let ν := Fintype.equivFin Γ.E
  have ht := ((Γ.isConnected_toPermutationTriple ν).mpr hΓ).isPretransitive
  apply (Γ.autEquivAutomorphismGroup ν).injective
  rw [map_one]
  apply Subtype.ext
  refine PermutationTriple.eq_one_of_mem_automorphismGroup_of_apply_eq ht
    (Γ.autEquivAutomorphismGroup ν f).property (i := ν e) ?_
  rw [coe_autEquivAutomorphismGroup_apply, Equiv.permCongr_apply, ν.symm_apply_apply, he]

/-- On a connected bipartite ribbon graph, the order of the automorphism group divides the number
of edges. -/
theorem IsConnected.card_aut_dvd_card_E {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected) :
    Nat.card Γ.Aut ∣ Fintype.card Γ.E := by
  let ν := Fintype.equivFin Γ.E
  rw [Nat.card_congr (Γ.autEquivAutomorphismGroup ν).toEquiv]
  exact PermutationTriple.card_automorphismGroup_dvd
    ((Γ.isConnected_toPermutationTriple ν).mpr hΓ).isPretransitive

/-- A bipartite ribbon graph is regular (Galois) when it is connected and its automorphism group
acts transitively on edges. -/
def IsRegular (Γ : BipartiteRibbonGraph.{u}) : Prop :=
  Γ.IsConnected ∧ MulAction.IsPretransitive Γ.Aut Γ.E

/-- Unfolded characterization of `BipartiteRibbonGraph.IsRegular`. -/
@[grind =] theorem isRegular_iff (Γ : BipartiteRibbonGraph.{u}) :
    Γ.IsRegular ↔ Γ.IsConnected ∧ MulAction.IsPretransitive Γ.Aut Γ.E := Iff.rfl

/-- A regular bipartite ribbon graph is connected. -/
theorem IsRegular.isConnected {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsRegular) :
    Γ.IsConnected := hΓ.1

/-- The automorphism group of a regular bipartite ribbon graph acts pretransitively on edges. -/
theorem IsRegular.isPretransitive {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsRegular) :
    MulAction.IsPretransitive Γ.Aut Γ.E := hΓ.2

private noncomputable def autActionHom (Γ : BipartiteRibbonGraph.{u}) {n : ℕ}
    (ν : Γ.E ≃ Fin n) : Γ.E →ₑ[Γ.autEquivAutomorphismGroup ν] Fin n where
  toFun := ν
  map_smul' f e := by
    change ν (f.edge e) =
      ((Γ.autEquivAutomorphismGroup ν f :
        (Γ.toPermutationTriple ν).automorphismGroup) : Equiv.Perm (Fin n)) (ν e)
    rw [coe_autEquivAutomorphismGroup_apply, Equiv.permCongr_apply, ν.symm_apply_apply]

/-- Along any numbering `ν : Γ.E ≃ Fin n`, the permutation triple `Γ.toPermutationTriple ν` is
regular if and only if `Γ` is regular. -/
theorem isRegular_toPermutationTriple_iff (Γ : BipartiteRibbonGraph.{u}) {n : ℕ}
    (ν : Γ.E ≃ Fin n) : (Γ.toPermutationTriple ν).IsRegular ↔ Γ.IsRegular := by
  rw [PermutationTriple.isRegular_iff, isRegular_iff]
  exact and_congr (Γ.isConnected_toPermutationTriple ν)
    (MulAction.isPretransitive_congr (f := autActionHom Γ ν)
      (Γ.autEquivAutomorphismGroup ν).surjective ν.bijective).symm

/-- The ribbon graph of a permutation triple is regular if and only if the triple is regular. -/
@[simp] theorem _root_.TauCeti.PermutationTriple.isRegular_ribbonGraph_iff {n : ℕ}
    (t : PermutationTriple n) : t.ribbonGraph.IsRegular ↔ t.IsRegular := by
  rw [← t.ribbonGraph.isRegular_toPermutationTriple_iff (Equiv.refl (Fin n)),
    PermutationTriple.toPermutationTriple_ribbonGraph]

/-- Regularity is invariant under isomorphism of bipartite ribbon graphs. -/
theorem Iso.isRegular_iff {Γ Δ : BipartiteRibbonGraph.{u}} (f : Γ.Iso Δ) :
    Γ.IsRegular ↔ Δ.IsRegular := by
  let ν := Fintype.equivFin Δ.E
  rw [← Γ.isRegular_toPermutationTriple_iff (f.edge.trans ν),
    ← Δ.isRegular_toPermutationTriple_iff ν, toPermutationTriple_iso]

/-- A bipartite ribbon graph is regular if and only if it is connected and its automorphism group
has order equal to the number of edges. -/
theorem isRegular_iff_card_aut (Γ : BipartiteRibbonGraph.{u}) :
    Γ.IsRegular ↔ Γ.IsConnected ∧ Nat.card Γ.Aut = Fintype.card Γ.E := by
  let ν := Fintype.equivFin Γ.E
  rw [← Γ.isRegular_toPermutationTriple_iff ν,
    PermutationTriple.isRegular_iff_card_automorphismGroup,
    Γ.isConnected_toPermutationTriple ν,
    Nat.card_congr (Γ.autEquivAutomorphismGroup ν).toEquiv]

/-- A bipartite ribbon graph is regular if and only if it is connected and its rotation group has
order equal to the number of edges. -/
theorem isRegular_iff_card_rotationGroup (Γ : BipartiteRibbonGraph.{u}) :
    Γ.IsRegular ↔ Γ.IsConnected ∧ Nat.card Γ.rotationGroup = Fintype.card Γ.E := by
  let ν := Fintype.equivFin Γ.E
  rw [← Γ.isRegular_toPermutationTriple_iff ν,
    PermutationTriple.isRegular_iff_card_monodromyGroup,
    Γ.isConnected_toPermutationTriple ν,
    Nat.card_congr (Γ.rotationGroupEquivMonodromyGroup ν).toEquiv]

private theorem isCancelSMul_of_equiv {G H X Y : Type*} [Group G] [Group H]
    [MulAction G X] [MulAction H Y] (φ : G ≃* H) (e : X ≃ Y)
    (he : ∀ g x, e (g • x) = φ g • e x) [IsCancelSMul H Y] : IsCancelSMul G X where
  right_cancel' g k x hgk := φ.injective <|
    IsCancelSMul.right_cancel (φ g) (φ k) (e x) (by rw [← he, ← he, hgk])

/-- A bipartite ribbon graph is regular if and only if it is connected and its rotation group acts
freely (`IsCancelSMul`) on the edge set. -/
theorem isRegular_iff_isCancelSMul (Γ : BipartiteRibbonGraph.{u}) :
    Γ.IsRegular ↔ Γ.IsConnected ∧ IsCancelSMul Γ.rotationGroup Γ.E := by
  let ν := Fintype.equivFin Γ.E
  have hsmul : ∀ (g : Γ.rotationGroup) (e : Γ.E),
      ν (g • e) = Γ.rotationGroupEquivMonodromyGroup ν g • ν e := fun g e ↦ by
    change ν ((g : Equiv.Perm Γ.E) e) =
      ((Γ.rotationGroupEquivMonodromyGroup ν g :
        (Γ.toPermutationTriple ν).monodromyGroup) : Equiv.Perm _) (ν e)
    rw [coe_rotationGroupEquivMonodromyGroup, Equiv.permCongr_apply, ν.symm_apply_apply]
  rw [← Γ.isRegular_toPermutationTriple_iff ν, PermutationTriple.isRegular_iff_isCancelSMul,
    Γ.isConnected_toPermutationTriple ν]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ @isCancelSMul_of_equiv _ _ _ _ _ _ _ _
      (Γ.rotationGroupEquivMonodromyGroup ν) ν hsmul h,
    fun h ↦ @isCancelSMul_of_equiv _ _ _ _ _ _ _ _
      (Γ.rotationGroupEquivMonodromyGroup ν).symm ν.symm (fun g i ↦ ?_) h⟩
  apply ν.injective
  rw [ν.apply_symm_apply, hsmul, (Γ.rotationGroupEquivMonodromyGroup ν).apply_symm_apply,
    ν.apply_symm_apply]

/-- Exchanging black and white vertices preserves regularity. -/
@[simp] theorem isRegular_swap01_iff (Γ : BipartiteRibbonGraph.{u}) :
    Γ.swap01.IsRegular ↔ Γ.IsRegular := by
  let ν := Fintype.equivFin Γ.E
  rw [← Γ.swap01.isRegular_toPermutationTriple_iff ν, ← Γ.isRegular_toPermutationTriple_iff ν,
    toPermutationTriple_swap01, PermutationTriple.isRegular_iff_card_monodromyGroup,
    PermutationTriple.isRegular_iff_card_monodromyGroup,
    PermutationTriple.isConnected_swap01_iff, PermutationTriple.monodromyGroup_swap01]

/-- Exchanging white vertices and faces preserves regularity. -/
@[simp] theorem isRegular_swap1Inf_iff (Γ : BipartiteRibbonGraph.{u}) :
    Γ.swap1Inf.IsRegular ↔ Γ.IsRegular := by
  let ν := Fintype.equivFin Γ.E
  rw [← Γ.swap1Inf.isRegular_toPermutationTriple_iff ν, ← Γ.isRegular_toPermutationTriple_iff ν,
    toPermutationTriple_swap1Inf, PermutationTriple.isRegular_iff_card_monodromyGroup,
    PermutationTriple.isRegular_iff_card_monodromyGroup,
    PermutationTriple.isConnected_swap1Inf_iff, PermutationTriple.monodromyGroup_swap1Inf]

/-- Orientation reversal preserves regularity. -/
@[simp] theorem isRegular_mirror_iff (Γ : BipartiteRibbonGraph.{u}) :
    Γ.mirror.IsRegular ↔ Γ.IsRegular := by
  rw [isRegular_iff_card_rotationGroup, isRegular_iff_card_rotationGroup,
    isConnected_mirror_iff, rotationGroup_mirror]
  rfl

/-! ### Uniform degrees and cell-count divisibility on regular graphs -/

/-- In a regular bipartite ribbon graph, all black vertices have the same degree. -/
theorem IsRegular.blackDegree_eq {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsRegular)
    (b₁ b₂ : Γ.B) : Γ.blackDegree b₁ = Γ.blackDegree b₂ := by
  obtain ⟨e₁, rfl⟩ := Γ.blackEnd_surjective b₁
  obtain ⟨e₂, rfl⟩ := Γ.blackEnd_surjective b₂
  obtain ⟨f, hf⟩ := hΓ.isPretransitive.exists_smul_eq e₁ e₂
  rw [Aut.smul_def] at hf
  have hb : Γ.blackEnd e₂ = f.black (Γ.blackEnd e₁) := by
    rw [← hf, f.map_blackEnd]
  rw [hb, f.blackDegree_eq]

/-- In a regular bipartite ribbon graph, all white vertices have the same degree. -/
theorem IsRegular.whiteDegree_eq {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsRegular)
    (w₁ w₂ : Γ.W) : Γ.whiteDegree w₁ = Γ.whiteDegree w₂ := by
  rw [← Γ.blackDegree_swap01 w₁, ← Γ.blackDegree_swap01 w₂]
  exact ((isRegular_swap01_iff Γ).mpr hΓ).blackDegree_eq w₁ w₂

/-- In a regular bipartite ribbon graph, all faces have the same degree. -/
theorem IsRegular.faceDegree_eq {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsRegular)
    (f₁ f₂ : Γ.Face) : Γ.faceDegree f₁ = Γ.faceDegree f₂ := by
  rw [← Γ.whiteDegree_swap1Inf f₁, ← Γ.whiteDegree_swap1Inf f₂]
  exact ((isRegular_swap1Inf_iff Γ).mpr hΓ).whiteDegree_eq f₁ f₂

/-- In a regular bipartite ribbon graph, the number of black vertices times the degree of any
black vertex equals the number of edges. -/
theorem IsRegular.card_B_mul_blackDegree {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsRegular)
    (b : Γ.B) : Fintype.card Γ.B * Γ.blackDegree b = Fintype.card Γ.E := by
  rw [← Γ.sum_blackDegree, Finset.sum_congr rfl fun x _ ↦ hΓ.blackDegree_eq x b,
    Finset.sum_const, Finset.card_univ]
  rfl

/-- In a regular bipartite ribbon graph, the number of white vertices times the degree of any
white vertex equals the number of edges. -/
theorem IsRegular.card_W_mul_whiteDegree {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsRegular)
    (w : Γ.W) : Fintype.card Γ.W * Γ.whiteDegree w = Fintype.card Γ.E := by
  rw [← Γ.sum_whiteDegree, Finset.sum_congr rfl fun x _ ↦ hΓ.whiteDegree_eq x w,
    Finset.sum_const, Finset.card_univ]
  rfl

/-- In a regular bipartite ribbon graph, the number of faces times the degree of any face equals
the number of edges. -/
theorem IsRegular.faceCount_mul_faceDegree {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsRegular)
    (f : Γ.Face) : Γ.faceCount * Γ.faceDegree f = Fintype.card Γ.E := by
  rw [faceCount_def, ← Γ.sum_faceDegree, Finset.sum_congr rfl fun x _ ↦ hΓ.faceDegree_eq x f,
    Finset.sum_const, Finset.card_univ]
  rfl

/-- In a regular bipartite ribbon graph, the number of black vertices divides the number of
edges. -/
theorem IsRegular.card_B_dvd_card_E {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsRegular) :
    Fintype.card Γ.B ∣ Fintype.card Γ.E := by
  obtain ⟨⟨e⟩, -⟩ := (isConnected_def Γ).mp hΓ.isConnected
  exact ⟨Γ.blackDegree (Γ.blackEnd e), (hΓ.card_B_mul_blackDegree (Γ.blackEnd e)).symm⟩

/-- In a regular bipartite ribbon graph, the number of white vertices divides the number of
edges. -/
theorem IsRegular.card_W_dvd_card_E {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsRegular) :
    Fintype.card Γ.W ∣ Fintype.card Γ.E := by
  obtain ⟨⟨e⟩, -⟩ := (isConnected_def Γ).mp hΓ.isConnected
  exact ⟨Γ.whiteDegree (Γ.whiteEnd e), (hΓ.card_W_mul_whiteDegree (Γ.whiteEnd e)).symm⟩

/-- In a regular bipartite ribbon graph, the number of faces divides the number of edges. -/
theorem IsRegular.faceCount_dvd_card_E {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsRegular) :
    Γ.faceCount ∣ Fintype.card Γ.E := by
  rw [faceCount_def]
  exact ((isRegular_swap1Inf_iff Γ).mpr hΓ).card_W_dvd_card_E

/-! ### Concrete regularity and non-regularity witnesses -/

/-- The two-edge segment dessin is regular. -/
@[simp] theorem isRegular_segmentDessin : segmentDessin.IsRegular := by
  rw [segmentDessin_def, PermutationTriple.isRegular_ribbonGraph_iff,
    PermutationTriple.isRegular_iff_card_monodromyGroup]
  refine ⟨PermutationTriple.isConnected_chebyshevTriple, ?_⟩
  have hrot : Equiv.swap (0 : Fin 2) 1 = finRotate 2 := by decide
  have hmon : PermutationTriple.chebyshevTriple.monodromyGroup =
      Subgroup.zpowers (finRotate 2) := by
    rw [← PermutationTriple.closure_pair_eq_monodromyGroup,
      PermutationTriple.chebyshevTriple_σ0, PermutationTriple.chebyshevTriple_σ1, hrot,
      Subgroup.closure_insert_one, Subgroup.zpowers_eq_closure]
  rw [hmon, Nat.card_zpowers, orderOf_finRotate two_ne_zero]

/-- The four-edge genus-one torus dessin is regular. -/
@[simp] theorem isRegular_torusDessin : torusDessin.IsRegular := by
  rw [torusDessin_def, PermutationTriple.isRegular_ribbonGraph_iff]
  exact PermutationTriple.isRegular_torusTriple

/-- The symmetric degree-three dessin `s3Dessin` is connected but not regular, as its `2` faces do
not divide its `3` edges. -/
theorem not_isRegular_s3Dessin : ¬ s3Dessin.IsRegular := fun h ↦ by
  have hdvd := h.faceCount_dvd_card_E
  rw [faceCount_s3Dessin, card_E_s3Dessin] at hdvd
  omega

/-- Non-vacuity and non-tautology witness for `IsRegular`: there exist nontrivial regular
bipartite ribbon graphs and nontrivial connected non-regular bipartite ribbon graphs. -/
theorem exists_nontrivial_isRegular_and_isConnected_not_isRegular :
    (∃ Γ : BipartiteRibbonGraph.{0}, Nontrivial Γ.E ∧ Γ.IsRegular) ∧
      (∃ Γ : BipartiteRibbonGraph.{0}, Nontrivial Γ.E ∧ Γ.IsConnected ∧ ¬ Γ.IsRegular) := by
  have htor : Nontrivial torusDessin.E :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_E_torusDessin]; omega)
  have hs3 : Nontrivial s3Dessin.E :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_E_s3Dessin]; omega)
  exact ⟨⟨torusDessin, htor, isRegular_torusDessin⟩,
    ⟨s3Dessin, hs3, isConnected_s3Dessin, not_isRegular_s3Dessin⟩⟩

end BipartiteRibbonGraph

end TauCeti
