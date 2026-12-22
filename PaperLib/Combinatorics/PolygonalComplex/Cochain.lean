module

public import PaperLib.Combinatorics.PolygonalComplex.FiberCriterion
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree
public import TauCeti.GroupTheory.Perm.DistErr.Basic

/-!
# Non-Abelian Cochains, Spanning-Tree Trivialization, and Filling Inequalities

Non-abelian $0$- and $1$-cochains with coefficients in an arbitrary group $G$, gauge actions,
spanning-tree trivialization, combinatorial filling inequalities for bi-invariant weights, and
concrete cohomology witnesses on `TauCeti.PolygonalComplex`.

## Main declarations

- Cochains & gauge action: `Cochain0`, `Cochain1`, `Cochain1.map`, `Cochain1.comap`,
  `Cochain1.gaugeAct`, `coboundary0`, `coboundary0_eq_gaugeAct_one`, `evalPath`, `coboundary1`,
  `IsCocycle1`, `IsCoboundary1`, `IsCocycle1.fundamentalGroupHom`.
- Spanning-tree trivialization & vanishing criterion: `treeGauge`,
  `gaugeAct_treeGauge_eq_one_of_mem_tree`, `exists_gaugeAct_tree_eq_one`,
  `cocycleOfFundamentalGroupHom`, `IsCocycle1.isCoboundary1_iff_fundamentalGroupHom_eq_one`,
  `isCoboundary1_iff_isCocycle1_and_forall_fundamentalGroupHom_eq_one`,
  `isCocycle1_iff_isCoboundary1_of_isSimplyConnected`.
- Filling inequality: `BiInvariantWeight`, `permDistErrWeight`, `zmod2Weight`,
  `zmod2ToPerm2MulEquiv`, `FaceFilling`, `pathHomotopic_nil_iff_exists_faceFilling`,
  `BiInvariantWeight.evalPath_le_sum_coboundary1`, `BiInvariantWeight.evalPath_le_length_mul`.
- Witnesses: `digonComplex_isCocycle1_iff_isCoboundary1`, `circleSignCocycle`,
  `isCocycle1_circleSignCocycle`, `not_isCoboundary1_circleSignCocycle`.

## References

* Michael Chapman, Alexander Lubotzky, *Stability of Homomorphisms, Coverings and Cocycles II:
  Examples, Applications and Open problems*, arXiv:2311.06706 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

universe u v w z

namespace TauCeti.PolygonalComplex

/-! ### 1. Non-Abelian $0$- and $1$-Cochains, Gauge Action, and Path Evaluation -/

section CochainBasic

variable (C : PolygonalComplex.{u, v, w}) (G : Type z)

/-- A $0$-cochain on a polygonal complex `C` with coefficients in `G` is a vertex assignment
`C.graph.V → G`. -/
abbrev Cochain0 : Type (max u z) := C.graph.V → G

/-- A non-abelian $1$-cochain on a polygonal complex `C` with coefficients in a group `G`: an
antisymmetric assignment `e ↦ α e` on directed edges satisfying `α (rev e) = (α e)⁻¹`. -/
structure Cochain1 [Group G] where
  /-- Underlying dart evaluation function. -/
  toFun : C.graph.E → G
  /-- Antisymmetry under dart reversal. -/
  map_rev' : ∀ e : C.graph.E, toFun (C.graph.rev e) = (toFun e)⁻¹

namespace Cochain1

variable {C G} [Group G]

/-- `FunLike` instance identifying a $1$-cochain with its dart evaluation function. -/
instance instFunLike : FunLike (Cochain1 C G) C.graph.E G where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {α₁ α₂ : Cochain1 C G} (h : ∀ e, α₁ e = α₂ e) : α₁ = α₂ :=
  DFunLike.ext α₁ α₂ h

@[simp] theorem coe_mk (f : C.graph.E → G) (hf : ∀ e, f (C.graph.rev e) = (f e)⁻¹) :
    ⇑(mk f hf : Cochain1 C G) = f := rfl

@[simp, grind =] theorem mk_apply (f : C.graph.E → G) (hf : ∀ e, f (C.graph.rev e) = (f e)⁻¹)
    (e : C.graph.E) : (mk f hf : Cochain1 C G) e = f e := rfl

/-- Evaluating a $1$-cochain on the reverse of a dart inverts its value. -/
@[simp, grind =] theorem map_rev (α : Cochain1 C G) (e : C.graph.E) :
    α (C.graph.rev e) = (α e)⁻¹ := α.map_rev' e

/-- The trivial $1$-cochain assigning `1 : G` to every dart. -/
instance instOne : One (Cochain1 C G) where
  one := ⟨fun _ ↦ 1, fun _ ↦ inv_one.symm⟩

instance instInhabited : Inhabited (Cochain1 C G) := ⟨1⟩

@[simp, grind =] theorem one_apply (e : C.graph.E) : (1 : Cochain1 C G) e = 1 := rfl

/-- Push a $1$-cochain forward along a group homomorphism `φ : G →* H`. -/
def map {H : Type*} [Group H] (φ : G →* H) (α : Cochain1 C G) : Cochain1 C H where
  toFun e := φ (α e)
  map_rev' e := by rw [α.map_rev, map_inv]

theorem map_def {H : Type*} [Group H] (φ : G →* H) (α : Cochain1 C G) :
    α.map φ = ⟨fun e ↦ φ (α e), fun e ↦ by rw [α.map_rev, map_inv]⟩ := rfl

@[simp, grind =] theorem map_apply {H : Type*} [Group H] (φ : G →* H) (α : Cochain1 C G)
    (e : C.graph.E) : α.map φ e = φ (α e) := rfl

@[simp] theorem map_one_cochain {H : Type*} [Group H] (φ : G →* H) :
    (1 : Cochain1 C G).map φ = 1 := by ext e; simp

/-- Equivalence on `Cochain1` induced by a group isomorphism `e : G ≃* H`. -/
def mapEquiv {H : Type*} [Group H] (e : G ≃* H) : Cochain1 C G ≃ Cochain1 C H where
  toFun := map e.toMonoidHom
  invFun := map e.symm.toMonoidHom
  left_inv α := by ext d; simp
  right_inv α := by ext d; simp

@[simp] theorem mapEquiv_apply {H : Type*} [Group H] (e : G ≃* H) (α : Cochain1 C G)
    (d : C.graph.E) : mapEquiv e α d = e (α d) := rfl

@[simp] theorem mapEquiv_symm {H : Type*} [Group H] (e : G ≃* H) :
    (mapEquiv (C := C) e).symm = mapEquiv e.symm := rfl

/-- Pull a $1$-cochain `α` on `C` back along a $1$-skeleton map `π : OneSkeletonMap M C`, sending
collapsed darts (`π.mapE d = none`) to `1 : G`. -/
def comap {M : PolygonalComplex} (π : OneSkeletonMap M C) (α : Cochain1 C G) : Cochain1 M G where
  toFun d := match π.mapE d with
    | none => 1
    | some e => α e
  map_rev' d := by rw [π.mapE_rev]; cases π.mapE d <;> simp

theorem comap_def {M : PolygonalComplex} (π : OneSkeletonMap M C) (α : Cochain1 C G) :
    α.comap π = ⟨fun d ↦ Option.elim (π.mapE d) 1 α,
      fun d ↦ by rw [π.mapE_rev]; cases π.mapE d <;> simp⟩ := by
  ext d; cases h : π.mapE d <;> simp [comap, h]

@[simp] theorem comap_apply_some {M : PolygonalComplex} (π : OneSkeletonMap M C)
    (α : Cochain1 C G) {d : M.graph.E} {e : C.graph.E} (h : π.mapE d = some e) :
    α.comap π d = α e := by simp [comap, h]

@[simp] theorem comap_apply_none {M : PolygonalComplex} (π : OneSkeletonMap M C)
    (α : Cochain1 C G) {d : M.graph.E} (h : π.mapE d = none) :
    α.comap π d = 1 := by simp [comap, h]

/-- Left gauge action of a $0$-cochain `β : C.graph.V → G` on a $1$-cochain `α`, given by
`(gaugeAct β α) e = β (src e) * α e * (β (tgt e))⁻¹`. -/
def gaugeAct (β : C.graph.V → G) (α : Cochain1 C G) : Cochain1 C G where
  toFun e := β (C.graph.src e) * α e * (β (C.graph.tgt e))⁻¹
  map_rev' e := by
    rw [C.graph.src_rev, C.graph.tgt_rev, α.map_rev, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

theorem gaugeAct_def (β : C.graph.V → G) (α : Cochain1 C G) :
    gaugeAct β α = ⟨fun e ↦ β (C.graph.src e) * α e * (β (C.graph.tgt e))⁻¹,
      fun e ↦ by rw [C.graph.src_rev, C.graph.tgt_rev, α.map_rev, mul_inv_rev, mul_inv_rev,
        inv_inv, mul_assoc]⟩ := rfl

@[simp, grind =] theorem gaugeAct_apply (β : C.graph.V → G) (α : Cochain1 C G) (e : C.graph.E) :
    gaugeAct β α e = β (C.graph.src e) * α e * (β (C.graph.tgt e))⁻¹ := rfl

@[simp] theorem gaugeAct_one_left (α : Cochain1 C G) : gaugeAct (1 : C.graph.V → G) α = α := by
  ext e; simp

theorem gaugeAct_mul (β₁ β₂ : C.graph.V → G) (α : Cochain1 C G) :
    gaugeAct (β₁ * β₂) α = gaugeAct β₁ (gaugeAct β₂ α) := by ext e; simp [Pi.mul_apply, mul_assoc]

/-- Left `MulAction` of $0$-cochains `C.graph.V → G` on `Cochain1 C G` via `gaugeAct`. -/
instance instMulAction : MulAction (C.graph.V → G) (Cochain1 C G) where
  smul := gaugeAct
  one_smul := gaugeAct_one_left
  mul_smul := gaugeAct_mul

@[simp, grind =] theorem smul_eq_gaugeAct (β : C.graph.V → G) (α : Cochain1 C G) :
    β • α = gaugeAct β α := rfl

theorem map_gaugeAct {H : Type*} [Group H] (φ : G →* H) (β : C.graph.V → G) (α : Cochain1 C G) :
    (gaugeAct β α).map φ = gaugeAct (φ ∘ β) (α.map φ) := by ext e; simp

end Cochain1

variable {C G} [Group G]

/-- Non-abelian $0$-coboundary of `β : C.graph.V → G`, sending `e` to
`β (src e) * (β (tgt e))⁻¹`. -/
def coboundary0 (β : C.graph.V → G) : Cochain1 C G := Cochain1.gaugeAct β 1

theorem coboundary0_eq_gaugeAct_one (β : C.graph.V → G) :
    coboundary0 (C := C) β = Cochain1.gaugeAct β 1 := rfl

theorem coboundary0_def (β : C.graph.V → G) : coboundary0 (C := C) β = Cochain1.gaugeAct β 1 := rfl

@[simp, grind =] theorem coboundary0_apply (β : C.graph.V → G) (e : C.graph.E) :
    coboundary0 (C := C) β e = β (C.graph.src e) * (β (C.graph.tgt e))⁻¹ := by
  simp [coboundary0_def]

@[simp] theorem coboundary0_one : coboundary0 (C := C) (1 : C.graph.V → G) = 1 := by ext e; simp

@[simp] theorem coboundary0_const (g : G) : coboundary0 (C := C) (fun _ ↦ g) = 1 := by ext e; simp

theorem map_coboundary0 {H : Type*} [Group H] (φ : G →* H) (β : C.graph.V → G) :
    (coboundary0 (C := C) β).map φ = coboundary0 (φ ∘ β) := by ext e; simp

/-- Multiplicative evaluation (holonomy) of a $1$-cochain `α` along a Serre-graph path `p`. -/
def evalPath (α : Cochain1 C G) {u v : C.graph.V} (p : C.graph.Path u v) : G :=
  p.weight (fun {_ _ : C.graph.V} (e : Quiver.Hom _ _) ↦ α e.val)

theorem evalPath_def (α : Cochain1 C G) {u v : C.graph.V} (p : C.graph.Path u v) :
    evalPath α p = p.weight (fun {_ _ : C.graph.V} (e : Quiver.Hom _ _) ↦ α e.val) := rfl

@[simp, grind =] theorem evalPath_nil (α : Cochain1 C G) (u : C.graph.V) :
    evalPath α (Quiver.Path.nil : C.graph.Path u u) = 1 := Quiver.Path.weight_nil _ u

@[simp, grind =] theorem evalPath_cons (α : Cochain1 C G) {u v t : C.graph.V} (p : C.graph.Path u v)
    (e : @Quiver.Hom C.graph.V C.graph.toQuiver v t) :
    evalPath α (p.cons e) = evalPath α p * α e.val := Quiver.Path.weight_cons _ p e

@[simp, grind =] theorem evalPath_toPath (α : Cochain1 C G) {u v : C.graph.V}
    (e : @Quiver.Hom C.graph.V C.graph.toQuiver u v) : evalPath α e.toPath = α e.val := by
  rw [Quiver.Hom.toPath, evalPath_cons, evalPath_nil, one_mul]

@[simp, grind =] theorem evalPath_dartPath (α : Cochain1 C G) (e : C.graph.E) {u v : C.graph.V}
    (hs : C.graph.src e = u) (ht : C.graph.tgt e = v) :
    evalPath α (C.dartPath e hs ht) = α e := evalPath_toPath α ⟨e, hs, ht⟩

@[simp, grind =] theorem evalPath_comp (α : Cochain1 C G) {u v t : C.graph.V}
    (p : C.graph.Path u v) (q : C.graph.Path v t) :
    evalPath α (p.comp q) = evalPath α p * evalPath α q := Quiver.Path.weight_comp _ p q

@[simp, grind =] theorem evalPath_reverse (α : Cochain1 C G) {u v : C.graph.V}
    (p : C.graph.Path u v) : evalPath α p.reverse = (evalPath α p)⁻¹ := by
  induction p with
  | nil => simp
  | cons p e ih =>
      rw [Quiver.Path.reverse, evalPath_comp, evalPath_toPath, C.graph.reverse_val, α.map_rev,
        ih, evalPath_cons, mul_inv_rev]

@[simp] theorem evalPath_cast (α : Cochain1 C G) {u v u' v' : C.graph.V}
    (hu : u = u') (hv : v = v') (p : C.graph.Path u v) :
    evalPath α (p.cast hu hv) = evalPath α p := by subst hu hv; rfl

@[simp] theorem evalPath_one {u v : C.graph.V} (p : C.graph.Path u v) :
    evalPath (1 : Cochain1 C G) p = 1 := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih]

theorem evalPath_eq_prod_darts (α : Cochain1 C G) {u v : C.graph.V} (p : C.graph.Path u v) :
    evalPath α p = ((SerreGraph.Path.darts C.graph p).map α).prod := by
  induction p with
  | nil => simp
  | cons p e ih => rw [evalPath_cons, SerreGraph.Path.darts_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, ih]

theorem evalPath_map {H : Type*} [Group H] (φ : G →* H) (α : Cochain1 C G)
    {u v : C.graph.V} (p : C.graph.Path u v) : evalPath (α.map φ) p = φ (evalPath α p) := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih]

@[simp] theorem evalPath_comap {M : PolygonalComplex} (π : OneSkeletonMap M C) (α : Cochain1 C G)
    {u v : M.graph.V} (p : M.graph.Path u v) :
    evalPath (α.comap π) p = evalPath α (π.mapPath p) := by
  induction p with
  | nil => simp
  | cons p e ih =>
      cases h : π.mapE e.val with
      | none =>
          rw [evalPath_cons, α.comap_apply_none π h, mul_one, π.mapPath_cons_none p e h,
            evalPath_cast, ih]
      | some d =>
          rw [evalPath_cons, α.comap_apply_some π h, π.mapPath_cons_some p e h, evalPath_cons, ih]

/-- Path evaluation under a gauge transformation conjugates path holonomy by endpoint values. -/
@[simp, grind =] theorem evalPath_gaugeAct (β : C.graph.V → G) (α : Cochain1 C G)
    {u v : C.graph.V} (p : C.graph.Path u v) :
    evalPath (Cochain1.gaugeAct β α) p = β u * evalPath α p * (β v)⁻¹ := by
  induction p with
  | nil => simp
  | cons p e ih => rcases e with ⟨d, rfl, rfl⟩; simp [evalPath_cons, ih, mul_assoc]

@[simp, grind =] theorem evalPath_coboundary0 (β : C.graph.V → G) {u v : C.graph.V}
    (p : C.graph.Path u v) : evalPath (coboundary0 β) p = β u * (β v)⁻¹ := by
  rw [coboundary0_eq_gaugeAct_one, evalPath_gaugeAct, evalPath_one, mul_one]

/-- The $1$-coboundary (face holonomy) of `α` around `C.faceBoundary f`. -/
def coboundary1 (α : Cochain1 C G) (f : C.Face) : G := evalPath α (C.faceBoundary f)

theorem coboundary1_def (α : Cochain1 C G) (f : C.Face) :
    coboundary1 α f = evalPath α (C.faceBoundary f) := rfl

@[simp] theorem coboundary1_one (f : C.Face) : coboundary1 (1 : Cochain1 C G) f = 1 := by
  simp [coboundary1_def]

@[simp, grind =] theorem coboundary1_gaugeAct (β : C.graph.V → G) (α : Cochain1 C G) (f : C.Face) :
    coboundary1 (Cochain1.gaugeAct β α) f =
      β (C.faceBase f) * coboundary1 α f * (β (C.faceBase f))⁻¹ :=
  evalPath_gaugeAct β α (C.faceBoundary f)

@[simp] theorem coboundary1_coboundary0 (β : C.graph.V → G) (f : C.Face) :
    coboundary1 (coboundary0 β) f = 1 := by simp [coboundary1_def]

theorem coboundary1_map {H : Type*} [Group H] (φ : G →* H) (α : Cochain1 C G) (f : C.Face) :
    coboundary1 (α.map φ) f = φ (coboundary1 α f) := evalPath_map φ α (C.faceBoundary f)

/-- A $1$-cochain `α` is a $1$-cocycle if its $1$-coboundary is `1` around every face of `C`. -/
def IsCocycle1 (α : Cochain1 C G) : Prop := ∀ f : C.Face, coboundary1 α f = 1

theorem isCocycle1_def (α : Cochain1 C G) : IsCocycle1 α ↔ ∀ f, coboundary1 α f = 1 := Iff.rfl

@[grind =] theorem isCocycle1_iff (α : Cochain1 C G) :
    IsCocycle1 α ↔ ∀ f, coboundary1 α f = 1 := Iff.rfl

/-- A $1$-cochain `α` is a $1$-coboundary if `α = coboundary0 β` for some $0$-cochain `β`. -/
def IsCoboundary1 (α : Cochain1 C G) : Prop := ∃ β : C.graph.V → G, α = coboundary0 β

theorem isCoboundary1_def (α : Cochain1 C G) :
    IsCoboundary1 α ↔ ∃ β : C.graph.V → G, α = coboundary0 β := Iff.rfl

@[grind =] theorem isCoboundary1_iff (α : Cochain1 C G) :
    IsCoboundary1 α ↔ ∃ β : C.graph.V → G, α = coboundary0 β := Iff.rfl

@[simp] theorem isCocycle1_one : IsCocycle1 (1 : Cochain1 C G) := fun f ↦ coboundary1_one f

theorem isCoboundary1_one : IsCoboundary1 (1 : Cochain1 C G) := ⟨1, coboundary0_one.symm⟩

theorem isCoboundary1_coboundary0 (β : C.graph.V → G) :
    IsCoboundary1 (coboundary0 (C := C) β) := ⟨β, rfl⟩

/-- Every $1$-coboundary is a $1$-cocycle. -/
theorem IsCoboundary1.isCocycle1 {α : Cochain1 C G} (h : IsCoboundary1 α) : IsCocycle1 α := by
  obtain ⟨β, rfl⟩ := h; exact coboundary1_coboundary0 β

/-- Gauge transformations preserve $1$-cocycles. -/
theorem IsCocycle1.gaugeAct {α : Cochain1 C G} (hα : IsCocycle1 α) (β : C.graph.V → G) :
    IsCocycle1 (Cochain1.gaugeAct β α) := fun f ↦ by
  rw [coboundary1_gaugeAct, hα f, mul_one, mul_inv_cancel]

@[simp] theorem isCocycle1_gaugeAct_iff (β : C.graph.V → G) (α : Cochain1 C G) :
    IsCocycle1 (Cochain1.gaugeAct β α) ↔ IsCocycle1 α :=
  ⟨fun h ↦ by simpa [← Cochain1.gaugeAct_mul] using h.gaugeAct β⁻¹, fun h ↦ h.gaugeAct β⟩

theorem IsCoboundary1.gaugeAct {α : Cochain1 C G} (hα : IsCoboundary1 α) (β : C.graph.V → G) :
    IsCoboundary1 (Cochain1.gaugeAct β α) := by
  obtain ⟨γ, rfl⟩ := hα
  exact ⟨β * γ, by simp [coboundary0_eq_gaugeAct_one, Cochain1.gaugeAct_mul]⟩

@[simp] theorem isCoboundary1_gaugeAct_iff (β : C.graph.V → G) (α : Cochain1 C G) :
    IsCoboundary1 (Cochain1.gaugeAct β α) ↔ IsCoboundary1 α :=
  ⟨fun h ↦ by simpa [← Cochain1.gaugeAct_mul] using h.gaugeAct β⁻¹, fun h ↦ h.gaugeAct β⟩

theorem IsCocycle1.map {H : Type*} [Group H] {α : Cochain1 C G} (hα : IsCocycle1 α) (φ : G →* H) :
    IsCocycle1 (α.map φ) := fun f ↦ by rw [coboundary1_map, hα f, map_one]

theorem IsCoboundary1.map {H : Type*} [Group H] {α : Cochain1 C G} (hα : IsCoboundary1 α)
    (φ : G →* H) : IsCoboundary1 (α.map φ) := by
  obtain ⟨β, rfl⟩ := hα
  exact ⟨φ ∘ β, map_coboundary0 φ β⟩

@[simp] theorem isCocycle1_mapEquiv_iff {H : Type*} [Group H] (e : G ≃* H) (α : Cochain1 C G) :
    IsCocycle1 (Cochain1.mapEquiv e α) ↔ IsCocycle1 α :=
  ⟨fun h ↦ by
      have h' := h.map e.symm.toMonoidHom
      have heq : (Cochain1.mapEquiv e α).map e.symm.toMonoidHom = α := by ext d; simp
      rwa [heq] at h',
    fun h ↦ h.map e.toMonoidHom⟩

@[simp] theorem isCoboundary1_mapEquiv_iff {H : Type*} [Group H] (e : G ≃* H) (α : Cochain1 C G) :
    IsCoboundary1 (Cochain1.mapEquiv e α) ↔ IsCoboundary1 α :=
  ⟨fun h ↦ by
      have h' := h.map e.symm.toMonoidHom
      have heq : (Cochain1.mapEquiv e α).map e.symm.toMonoidHom = α := by ext d; simp
      rwa [heq] at h',
    fun h ↦ h.map e.toMonoidHom⟩

/-- Path evaluation of a $1$-cocycle `α` is invariant under combinatorial path homotopy in `C`. -/
theorem IsCocycle1.evalPath_eq_of_pathHomotopic {α : Cochain1 C G} (hα : IsCocycle1 α)
    {u v : C.graph.V} {p q : C.graph.Path u v} (h : C.PathHomotopic p q) :
    evalPath α p = evalPath α q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | cancel_backtrack p e q =>
      rw [evalPath_comp, evalPath_cons, evalPath_cons, C.graph.reverse_val, α.map_rev,
        mul_assoc (evalPath α p), mul_inv_cancel, mul_one, evalPath_comp]
  | cancel_face f p q =>
      rw [evalPath_comp, evalPath_comp, ← coboundary1_def, hα f, mul_one, evalPath_comp]

theorem IsCocycle1.comap {M : PolygonalComplex} {π : OneSkeletonMap M C}
    (hface : ∀ f : M.Face, C.PathHomotopic (π.mapPath (M.faceBoundary f)) .nil)
    {α : Cochain1 C G} (hα : IsCocycle1 α) : IsCocycle1 (α.comap π) := fun f ↦ by
  rw [coboundary1_def, evalPath_comap, hα.evalPath_eq_of_pathHomotopic (hface f), evalPath_nil]

/-- Monodromy group homomorphism `C.FundamentalGroup v₀ →* G` induced by a $1$-cocycle `α`. -/
def IsCocycle1.fundamentalGroupHom {α : Cochain1 C G} (hα : IsCocycle1 α) (v₀ : C.graph.V) :
    C.FundamentalGroup v₀ →* G where
  toFun := Quotient.lift (evalPath α) fun _ _ h ↦ hα.evalPath_eq_of_pathHomotopic h
  map_one' := evalPath_nil α v₀
  map_mul' := Quotient.ind₂ fun p q ↦ evalPath_comp α p q

@[simp, grind =] theorem IsCocycle1.fundamentalGroupHom_mk {α : Cochain1 C G} (hα : IsCocycle1 α)
    {v₀ : C.graph.V} (p : C.graph.Path v₀ v₀) :
    hα.fundamentalGroupHom v₀ (PathClass.mk p) = evalPath α p := rfl

end CochainBasic

/-! ### 2. Spanning-Tree Trivialization and $H^1(C, G) = 0$ Criterion -/

section SpanningTreeTrivialization

variable {C : PolygonalComplex.{u, v, w}} {G : Type z} [Group G]

/-- Backtrack homotopy in `C.graph` implies combinatorial `PathHomotopic` in `C`. -/
theorem pathHomotopic_of_serreHomotopic {u v : C.graph.V} {p q : C.graph.Path u v}
    (h : SerreGraph.Path.Homotopic C.graph p q) : C.PathHomotopic p q := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | cons _ e ih =>
      rw [← Quiver.Path.comp_toPath_eq_cons, ← Quiver.Path.comp_toPath_eq_cons]
      exact ih.comp_right e.toPath
  | backtrack p e =>
      simpa only [Quiver.Path.comp_nil] using PathHomotopic.cancel_backtrack p e .nil

/-- Evaluating any $1$-cochain `α` is invariant under Serre-graph backtrack homotopy. -/
theorem evalPath_eq_of_serreHomotopic (α : Cochain1 C G) {u v : C.graph.V}
    {p q : C.graph.Path u v} (h : SerreGraph.Path.Homotopic C.graph p q) :
    evalPath α p = evalPath α q :=
  h.weight_eq C.graph α α.map_rev

/-- Canonical $0$-cochain trivializing a $1$-cochain `α` along a spanning tree `T` rooted at `v₀`,
defined by `v ↦ evalPath α (T.path v₀ v)`. -/
noncomputable def treeGauge (T : C.graph.SpanningTree) (v₀ : C.graph.V) (α : Cochain1 C G) :
    C.graph.V → G := fun v ↦ evalPath α (T.path v₀ v)

theorem treeGauge_def (T : C.graph.SpanningTree) (v₀ : C.graph.V) (α : Cochain1 C G) :
    treeGauge T v₀ α = fun v ↦ evalPath α (T.path v₀ v) := rfl

@[grind =] theorem treeGauge_apply (T : C.graph.SpanningTree) (v₀ : C.graph.V)
    (α : Cochain1 C G) (v : C.graph.V) : treeGauge T v₀ α v = evalPath α (T.path v₀ v) := rfl

@[simp] theorem treeGauge_self (T : C.graph.SpanningTree) (v₀ : C.graph.V) (α : Cochain1 C G) :
    treeGauge T v₀ α v₀ = 1 := by simp [treeGauge_apply]

private theorem serreHomotopic_treePath_cons (T : C.graph.SpanningTree) (a : C.graph.V)
    {e : C.graph.E} (he : e ∈ T.darts) :
    SerreGraph.Path.Homotopic C.graph
      ((T.path a (C.graph.src e)).cons (C.graph.dart e)) (T.path a (C.graph.tgt e)) := by
  let r := SerreGraph.Path.reduce C.graph ((T.path a (C.graph.src e)).cons (C.graph.dart e))
  have hr_mem : ∀ d ∈ SerreGraph.Path.darts C.graph r, d ∈ T.darts := fun d hd ↦ by
    have hsub := (SerreGraph.Path.darts_reduce_sublist C.graph
      ((T.path a (C.graph.src e)).cons (C.graph.dart e))).subset hd
    simp only [SerreGraph.Path.darts_cons, List.mem_append, List.mem_singleton,
      SerreGraph.dart_val] at hsub
    exact hsub.elim T.mem_of_mem_darts_path fun h ↦ h ▸ he
  rw [← T.eq_path (SerreGraph.Path.isReduced_reduce C.graph _) hr_mem]
  exact SerreGraph.Path.homotopic_reduce C.graph _

/-- Spanning-tree trivialization: `gaugeAct (treeGauge T v₀ α) α` evaluates to `1` on every dart
of `T`. -/
theorem gaugeAct_treeGauge_eq_one_of_mem_tree (T : C.graph.SpanningTree) (v₀ : C.graph.V)
    (α : Cochain1 C G) {e : C.graph.E} (he : e ∈ T.darts) :
    Cochain1.gaugeAct (treeGauge T v₀ α) α e = 1 := by
  have hwt := evalPath_eq_of_serreHomotopic α (serreHomotopic_treePath_cons T v₀ he)
  rw [evalPath_cons, SerreGraph.dart_val] at hwt
  rw [Cochain1.gaugeAct_apply, treeGauge_apply, treeGauge_apply, ← hwt, mul_inv_cancel]

/-- Existential spanning-tree trivialization: for every spanning tree `T`, basepoint `v₀`, and
$1$-cochain `α`, there exists a $0$-cochain `β` with `β v₀ = 1` such that `gaugeAct β α e = 1` for
all `e ∈ T.darts`. -/
theorem exists_gaugeAct_tree_eq_one (T : C.graph.SpanningTree) (v₀ : C.graph.V)
    (α : Cochain1 C G) :
    ∃ β : C.graph.V → G, β v₀ = 1 ∧ ∀ e ∈ T.darts, Cochain1.gaugeAct β α e = 1 :=
  ⟨treeGauge T v₀ α, treeGauge_self T v₀ α,
    fun _ he ↦ gaugeAct_treeGauge_eq_one_of_mem_tree T v₀ α he⟩

/-- Along any dart `e`, `gaugeAct (treeGauge T v₀ α) α e` equals the holonomy of `α` around the
fundamental `T`-loop `(T.path v₀ (src e) · e) · T.path (tgt e) v₀`. -/
theorem gaugeAct_treeGauge_eq_evalPath_loop (T : C.graph.SpanningTree) (v₀ : C.graph.V)
    (α : Cochain1 C G) (e : C.graph.E) :
    Cochain1.gaugeAct (treeGauge T v₀ α) α e =
      evalPath α (((T.path v₀ (C.graph.src e)).cons (C.graph.dart e)).comp
        (T.path (C.graph.tgt e) v₀)) := by
  rw [evalPath_comp, evalPath_cons, SerreGraph.dart_val, ← T.reverse_path v₀ (C.graph.tgt e),
    evalPath_reverse, Cochain1.gaugeAct_apply, treeGauge_apply, treeGauge_apply]

/-- Lift any homomorphism `ρ : C.FundamentalGroup v₀ →* G` along a spanning tree `T` to a
$1$-cochain evaluating on each dart `e` to `ρ` of its fundamental `T`-loop. -/
noncomputable def cocycleOfFundamentalGroupHom (T : C.graph.SpanningTree) {v₀ : C.graph.V}
    (ρ : C.FundamentalGroup v₀ →* G) : Cochain1 C G where
  toFun e := ρ (PathClass.mk (((T.path v₀ (C.graph.src e)).cons (C.graph.dart e)).comp
    (T.path (C.graph.tgt e) v₀)))
  map_rev' e := by
    rw [← map_inv]
    refine congrArg ρ ?_
    change PathClass.mk _ = PathClass.inv (PathClass.mk _)
    rw [PathClass.inv_mk]
    refine congrArg PathClass.mk (serrePath_eq_of_darts_eq ?_)
    rw [SerreGraph.Path.darts_comp, SerreGraph.Path.darts_cons, SerreGraph.Path.darts_reverse,
      SerreGraph.Path.darts_comp, SerreGraph.Path.darts_cons, List.reverse_append,
      List.reverse_append, List.reverse_singleton, List.map_append, List.map_append,
      List.map_singleton, ← SerreGraph.Path.darts_reverse, ← SerreGraph.Path.darts_reverse,
      T.reverse_path, T.reverse_path, C.graph.dart_val, C.graph.dart_val, C.graph.src_rev,
      C.graph.tgt_rev, List.append_assoc]

private theorem evalPath_cocycleOfFundamentalGroupHom (T : C.graph.SpanningTree) {v₀ : C.graph.V}
    (ρ : C.FundamentalGroup v₀ →* G) {u v : C.graph.V} (p : C.graph.Path u v) :
    evalPath (cocycleOfFundamentalGroupHom T ρ) p =
      ρ (PathClass.mk (((T.path v₀ u).comp p).comp (T.path v v₀))) := by
  induction p with
  | nil =>
      rw [evalPath_nil, Quiver.Path.comp_nil, ← T.reverse_path v₀ u]
      have h1 : PathClass.mk (C := C) ((T.path v₀ u).comp (T.path v₀ u).reverse) = 1 :=
        (PathClass.mk_eq_mk_iff (C := C)).mpr (PathHomotopic.comp_reverse_self _)
      rw [h1, map_one]
  | @cons b c p e ih =>
      rcases e with ⟨d, rfl, rfl⟩
      have hd : (⟨d, rfl, rfl⟩ : @Quiver.Hom C.graph.V C.graph.toQuiver _ _) = C.graph.dart d :=
        Subtype.ext (C.graph.dart_val d).symm
      rw [evalPath_cons, ih, cocycleOfFundamentalGroupHom, Cochain1.mk_apply, ← map_mul]
      refine congrArg ρ ((PathClass.mk_eq_mk_iff (C := C)).mpr ?_)
      change C.PathHomotopic
        ((((T.path v₀ u).comp p).comp (T.path (C.graph.src d) v₀)).comp
          (((T.path v₀ (C.graph.src d)).cons (C.graph.dart d)).comp (T.path (C.graph.tgt d) v₀)))
        (((T.path v₀ u).comp (p.cons ⟨d, rfl, rfl⟩)).comp (T.path (C.graph.tgt d) v₀))
      rw [hd, ← Quiver.Path.comp_toPath_eq_cons (T.path v₀ (C.graph.src d)),
        ← Quiver.Path.comp_toPath_eq_cons p]
      have hmid : C.PathHomotopic
          ((T.path (C.graph.src d) v₀).comp (T.path v₀ (C.graph.src d))) .nil := by
        rw [← T.reverse_path v₀ (C.graph.src d)]
        exact PathHomotopic.reverse_comp_self _
      have hstep := ((hmid.comp_right (C.graph.dart d).toPath).comp_right
        (T.path (C.graph.tgt d) v₀)).comp_left ((T.path v₀ u).comp p)
      simpa only [Quiver.Path.nil_comp, Quiver.Path.comp_assoc] using hstep

/-- `cocycleOfFundamentalGroupHom T ρ` is a $1$-cocycle whose induced monodromy homomorphism at `v₀`
equals `ρ`. -/
theorem isCocycle1_cocycleOfFundamentalGroupHom (T : C.graph.SpanningTree) {v₀ : C.graph.V}
    (ρ : C.FundamentalGroup v₀ →* G) :
    ∃ hα : IsCocycle1 (cocycleOfFundamentalGroupHom T ρ), hα.fundamentalGroupHom v₀ = ρ := by
  have hα : IsCocycle1 (cocycleOfFundamentalGroupHom T ρ) := fun f ↦ by
    rw [coboundary1_def, evalPath_cocycleOfFundamentalGroupHom]
    have hhom : C.PathHomotopic
        (((T.path v₀ (C.faceBase f)).comp (C.faceBoundary f)).comp (T.path (C.faceBase f) v₀))
        .nil := by
      refine (PathHomotopic.cancel_face f (T.path v₀ (C.faceBase f))
        (T.path (C.faceBase f) v₀)).trans ?_
      rw [← T.reverse_path v₀ (C.faceBase f)]
      exact PathHomotopic.comp_reverse_self _
    rw [(PathClass.mk_eq_mk_iff (C := C)).mpr hhom]
    exact map_one ρ
  refine ⟨hα, MonoidHom.ext fun γ ↦ ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p : C.graph.Path v₀ v₀, PathClass.mk p = γ :=
    Quotient.inductionOn γ fun p ↦ ⟨p, rfl⟩
  rw [IsCocycle1.fundamentalGroupHom_mk, evalPath_cocycleOfFundamentalGroupHom, T.path_self,
    Quiver.Path.nil_comp, Quiver.Path.comp_nil]

/-- Monodromy criterion for $1$-coboundaries at a fixed basepoint: on path-connected `C`, a
$1$-cocycle `α` is a $1$-coboundary iff `hα.fundamentalGroupHom v₀` is trivial. -/
theorem IsCocycle1.isCoboundary1_iff_fundamentalGroupHom_eq_one
    (hconn : C.IsPathConnected) {α : Cochain1 C G} (hα : IsCocycle1 α) (v₀ : C.graph.V) :
    IsCoboundary1 α ↔ ∀ γ : C.FundamentalGroup v₀, hα.fundamentalGroupHom v₀ γ = 1 := by
  constructor
  · rintro ⟨β, rfl⟩ γ
    obtain ⟨p, rfl⟩ : ∃ p : C.graph.Path v₀ v₀, PathClass.mk p = γ :=
      Quotient.inductionOn γ fun p ↦ ⟨p, rfl⟩
    rw [IsCocycle1.fundamentalGroupHom_mk, evalPath_coboundary0, mul_inv_cancel]
  · intro htriv
    obtain ⟨T⟩ := C.graph.exists_spanningTree (C.isPathConnected_iff_connected.mp hconn)
    have hgauge : Cochain1.gaugeAct (treeGauge T v₀ α) α = 1 := by
      ext e
      rw [gaugeAct_treeGauge_eq_evalPath_loop T v₀ α e, Cochain1.one_apply]
      exact htriv (PathClass.mk _)
    refine ⟨(treeGauge T v₀ α)⁻¹, ?_⟩
    rw [coboundary0_eq_gaugeAct_one, ← hgauge, ← Cochain1.gaugeAct_mul, inv_mul_cancel,
      Cochain1.gaugeAct_one_left]

/-- Full characterization of $1$-coboundaries on a path-connected polygonal complex via cocycle
closure and trivial $\pi_1$-monodromy at all basepoints. -/
theorem isCoboundary1_iff_isCocycle1_and_forall_fundamentalGroupHom_eq_one
    (hconn : C.IsPathConnected) (α : Cochain1 C G) :
    IsCoboundary1 α ↔
      ∃ hα : IsCocycle1 α, ∀ (v₀ : C.graph.V) (γ : C.FundamentalGroup v₀),
        hα.fundamentalGroupHom v₀ γ = 1 := by
  refine ⟨fun h ↦ ⟨h.isCocycle1, fun v₀ ↦
    (h.isCocycle1.isCoboundary1_iff_fundamentalGroupHom_eq_one hconn v₀).mp h⟩, ?_⟩
  rintro ⟨hα, htriv⟩
  obtain ⟨v₀⟩ := hconn.1
  exact (hα.isCoboundary1_iff_fundamentalGroupHom_eq_one hconn v₀).mpr (htriv v₀)

/-- On a simply connected polygonal complex `C`, every $1$-cocycle with coefficients in any group
`G` is a $1$-coboundary (`H¹(C, G) = 0`). -/
theorem isCocycle1_iff_isCoboundary1_of_isSimplyConnected
    (hsc : C.IsSimplyConnected) (α : Cochain1 C G) : IsCocycle1 α ↔ IsCoboundary1 α := by
  refine ⟨fun hα ↦ ?_, IsCoboundary1.isCocycle1⟩
  obtain ⟨v₀⟩ := hsc.1.1
  refine (hα.isCoboundary1_iff_fundamentalGroupHom_eq_one hsc.1 v₀).mpr fun γ ↦ ?_
  have hsub : Subsingleton (C.FundamentalGroup v₀) :=
    subsingleton_fundamentalGroup_of_isSimplyConnected hsc v₀
  rw [@Subsingleton.elim _ hsub γ 1, map_one]

end SpanningTreeTrivialization

/-! ### 3. Combinatorial Filling Inequality for Bi-Invariant Group Weights -/

section FillingInequality

/-- A conjugation-invariant, symmetric, subadditive nonnegative weight `w : G → ℝ` vanishing at `1`
on a group `G` (equivalently, a conjugation-invariant `GroupSeminorm G`). -/
structure BiInvariantWeight (G : Type*) [Group G] where
  /-- Underlying real-valued weight function. -/
  toFun : G → ℝ
  /-- The identity has weight `0`. -/
  map_one' : toFun 1 = 0
  /-- All weights are nonnegative. -/
  nonneg' : ∀ x : G, 0 ≤ toFun x
  /-- Symmetry under group inversion. -/
  map_inv' : ∀ x : G, toFun x⁻¹ = toFun x
  /-- Invariance under conjugation. -/
  map_conj' : ∀ g x : G, toFun (g * x * g⁻¹) = toFun x
  /-- Subadditivity under group multiplication. -/
  map_mul_le' : ∀ x y : G, toFun (x * y) ≤ toFun x + toFun y

namespace BiInvariantWeight

variable {G : Type*} [Group G]

/-- `FunLike` instance for `BiInvariantWeight G`. -/
instance instFunLike : FunLike (BiInvariantWeight G) G ℝ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {w₁ w₂ : BiInvariantWeight G} (h : ∀ x, w₁ x = w₂ x) : w₁ = w₂ :=
  DFunLike.ext w₁ w₂ h

@[simp, grind =] theorem map_one (w : BiInvariantWeight G) : w 1 = 0 := w.map_one'

theorem nonneg (w : BiInvariantWeight G) (x : G) : 0 ≤ w x := w.nonneg' x

@[simp, grind =] theorem map_inv (w : BiInvariantWeight G) (x : G) : w x⁻¹ = w x := w.map_inv' x

@[simp, grind =] theorem map_conj (w : BiInvariantWeight G) (g x : G) : w (g * x * g⁻¹) = w x :=
  w.map_conj' g x

@[simp, grind =] theorem map_inv_conj (w : BiInvariantWeight G) (g x : G) : w (g⁻¹ * x * g) = w x :=
  by simpa using w.map_conj g⁻¹ x

theorem map_mul_le (w : BiInvariantWeight G) (x y : G) : w (x * y) ≤ w x + w y :=
  w.map_mul_le' x y

theorem map_mul_comm (w : BiInvariantWeight G) (x y : G) : w (x * y) = w (y * x) := by
  have h := w.map_conj y (x * y)
  simpa [mul_assoc] using h.symm

/-- Reverse triangle inequality for `w (x * y⁻¹)`. -/
theorem map_mul_inv_le_add (w : BiInvariantWeight G) (x y z : G) :
    w (x * z⁻¹) ≤ w (x * y⁻¹) + w (y * z⁻¹) := by
  have h : x * z⁻¹ = (x * y⁻¹) * (y * z⁻¹) := by group
  rw [h]
  exact w.map_mul_le _ _

/-- A `BiInvariantWeight` is faithful (a genuine norm) if `w x = 0 ↔ x = 1`. -/
def IsFaithful (w : BiInvariantWeight G) : Prop := ∀ x : G, w x = 0 → x = 1

theorem isFaithful_def (w : BiInvariantWeight G) : w.IsFaithful ↔ ∀ x : G, w x = 0 → x = 1 :=
  Iff.rfl

@[simp] theorem map_eq_zero_iff (w : BiInvariantWeight G) (hw : w.IsFaithful) (x : G) :
    w x = 0 ↔ x = 1 := ⟨hw x, fun h ↦ h ▸ w.map_one⟩

/-- Construct a `BiInvariantWeight G` from a conjugation-invariant `GroupSeminorm G`. -/
def ofGroupSeminorm (ℓ : GroupSeminorm G) (hconj : ℓ.IsConjInvariant) : BiInvariantWeight G where
  toFun := ℓ
  map_one' := map_one_eq_zero ℓ
  nonneg' := apply_nonneg ℓ
  map_inv' := map_inv_eq_map ℓ
  map_conj' g x := hconj.map_conj x g
  map_mul_le' := map_mul_le_add ℓ

@[simp] theorem ofGroupSeminorm_apply (ℓ : GroupSeminorm G) (hconj : ℓ.IsConjInvariant) (x : G) :
    ofGroupSeminorm ℓ hconj x = ℓ x := rfl

end BiInvariantWeight

/-- Canonical `BiInvariantWeight` on `Equiv.Perm (Fin n)` (`[NeZero n]`) induced by the normalized
Hamming distance with errors `Equiv.Perm.distErr σ 1` (Chapman–Lubotzky Part II, eq. (2.9)). -/
noncomputable def permDistErrWeight (n : ℕ) [NeZero n] :
    BiInvariantWeight (Equiv.Perm (Fin n)) where
  toFun σ := Equiv.Perm.distErr σ (1 : Equiv.Perm (Fin n))
  map_one' := Equiv.Perm.distErr_self 1
  nonneg' σ := Equiv.Perm.distErr_nonneg σ 1
  map_inv' σ := by
    rw [Equiv.Perm.distErr_eq_movedNorm_div, Equiv.Perm.distErr_eq_movedNorm_div,
      inv_inv, mul_one, mul_one, map_inv_eq_map]
  map_conj' g σ := by
    rw [Equiv.Perm.distErr_eq_movedNorm_div, Equiv.Perm.distErr_eq_movedNorm_div,
      mul_one, mul_one, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, Equiv.Perm.movedNorm_conj]
  map_mul_le' σ τ := by
    rw [Equiv.Perm.distErr_eq_movedNorm_div, Equiv.Perm.distErr_eq_movedNorm_div,
      Equiv.Perm.distErr_eq_movedNorm_div, mul_one, mul_one, mul_one, ← add_div,
      map_inv_eq_map, map_inv_eq_map, map_inv_eq_map]
    exact div_le_div_of_nonneg_right (map_mul_le_add (Equiv.Perm.movedNorm (Fin n)) σ τ)
      (Nat.cast_nonneg n)

theorem permDistErrWeight_def (n : ℕ) [NeZero n] (σ : Equiv.Perm (Fin n)) :
    permDistErrWeight n σ = Equiv.Perm.distErr σ (1 : Equiv.Perm (Fin n)) := rfl

@[simp, grind =] theorem permDistErrWeight_apply (n : ℕ) [NeZero n] (σ : Equiv.Perm (Fin n)) :
    permDistErrWeight n σ = Equiv.Perm.distErr σ (1 : Equiv.Perm (Fin n)) := rfl

theorem isFaithful_permDistErrWeight (n : ℕ) [NeZero n] :
    (permDistErrWeight n).IsFaithful := fun σ hσ ↦ by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [permDistErrWeight_apply, Equiv.Perm.distErr_eq_movedNorm_div, mul_one, map_inv_eq_map,
    div_eq_zero_iff, or_iff_left hn] at hσ
  exact eq_one_of_map_eq_zero (Equiv.Perm.movedNorm (Fin n)) hσ

/-- Canonical indicator `BiInvariantWeight` on `Multiplicative (ZMod 2)` (`0` on `1`, `1` on the
nontrivial element, matching Chapman–Lubotzky Part II, eq. (2.11)). -/
def zmod2Weight : BiInvariantWeight (Multiplicative (ZMod 2)) where
  toFun x := if x = 1 then 0 else 1
  map_one' := by simp
  nonneg' x := by split_ifs <;> norm_num
  map_inv' x := by
    by_cases h : x = 1
    · simp [h]
    · simp [h, inv_ne_one.mpr h]
  map_conj' g x := by simp [mul_comm g, mul_assoc]
  map_mul_le' x y := by
    by_cases hx : x = 1 <;> by_cases hy : y = 1
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
    · split_ifs <;> norm_num

theorem zmod2Weight_def (x : Multiplicative (ZMod 2)) :
    zmod2Weight x = if x = 1 then 0 else 1 := rfl

@[simp] theorem zmod2Weight_apply (x : Multiplicative (ZMod 2)) :
    zmod2Weight x = if x = 1 then 0 else 1 := rfl

theorem isFaithful_zmod2Weight : zmod2Weight.IsFaithful := fun x hx ↦ by
  by_contra hne
  simp [hne] at hx

/-- Canonical group isomorphism `Multiplicative (ZMod 2) ≃* Equiv.Perm (Fin 2)` sending
`Multiplicative.ofAdd 0 ↦ 1` and `Multiplicative.ofAdd 1 ↦ Equiv.swap 0 1`. -/
def zmod2ToPerm2MulEquiv : Multiplicative (ZMod 2) ≃* Equiv.Perm (Fin 2) where
  toFun x := if x = 1 then 1 else Equiv.swap 0 1
  invFun σ := if σ = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- `zmod2ToPerm2MulEquiv` is weight-preserving: `permDistErrWeight 2` of `Equiv.swap 0 1` is `1`,
matching `zmod2Weight` identically. -/
theorem permDistErrWeight_two_zmod2ToPerm2MulEquiv (x : Multiplicative (ZMod 2)) :
    permDistErrWeight 2 (zmod2ToPerm2MulEquiv x) = zmod2Weight x := by
  by_cases hx : x = 1
  · subst hx; simp
  · have himg : zmod2ToPerm2MulEquiv x = Equiv.swap 0 1 := by simp [zmod2ToPerm2MulEquiv, hx]
    have hswap : (Equiv.swap (0 : Fin 2) 1).IsSwap := ⟨0, 1, by decide, rfl⟩
    rw [himg, zmod2Weight_apply]
    simp only [hx, ↓reduceIte, permDistErrWeight_apply, Equiv.Perm.distErr_eq_movedNorm_div,
      mul_one, map_inv_eq_map, hswap.movedNorm]
    norm_num

/-- Inductive combinatorial Van Kampen filling derivation `FaceFilling C p L` recording a list
`L : List C.Face` of faces used to contract a closed path `p : C.graph.Path v v` to `.nil`. -/
inductive FaceFilling (C : PolygonalComplex.{u, v, w}) :
    ∀ {v : C.graph.V}, C.graph.Path v v → List C.Face → Prop
  /-- The trivial closed path `.nil` is filled by `[]`. -/
  | nil (v : C.graph.V) : FaceFilling C (.nil : C.graph.Path v v) []
  /-- A positively oriented conjugated face boundary `(σ · ∂f) · σ⁻¹` is filled by `[f]`. -/
  | face_pos {v : C.graph.V} (f : C.Face) (σ : C.graph.Path v (C.faceBase f)) :
      FaceFilling C ((σ.comp (C.faceBoundary f)).comp σ.reverse) [f]
  /-- A negatively oriented conjugated face boundary `(σ · (∂f)⁻¹) · σ⁻¹` is filled by `[f]`. -/
  | face_neg {v : C.graph.V} (f : C.Face) (σ : C.graph.Path v (C.faceBase f)) :
      FaceFilling C ((σ.comp (C.faceBoundary f).reverse).comp σ.reverse) [f]
  /-- Concatenating two filled loops concatenates their filling face lists. -/
  | comp {v : C.graph.V} {p₁ p₂ : C.graph.Path v v} {L₁ L₂ : List C.Face} :
      FaceFilling C p₁ L₁ → FaceFilling C p₂ L₂ → FaceFilling C (p₁.comp p₂) (L₁ ++ L₂)
  /-- Transporting a filling across Serre-graph backtrack homotopy preserves the face list. -/
  | of_serreHomotopic {v : C.graph.V} {p q : C.graph.Path v v} {L : List C.Face} :
      FaceFilling C p L → SerreGraph.Path.Homotopic C.graph p q → FaceFilling C q L

/-- Every closed path admitting a `FaceFilling` is combinatorially null-homotopic in `C`. -/
theorem FaceFilling.pathHomotopic_nil {C : PolygonalComplex.{u, v, w}} {v : C.graph.V}
    {p : C.graph.Path v v} {L : List C.Face} (h : FaceFilling C p L) : C.PathHomotopic p .nil := by
  induction h with
  | nil => exact .refl .nil
  | face_pos f σ =>
      exact (PathHomotopic.cancel_face f σ σ.reverse).trans (PathHomotopic.comp_reverse_self σ)
  | face_neg f σ =>
      have hrev : C.PathHomotopic (C.faceBoundary f).reverse .nil :=
        (PathHomotopic.face_boundary f).reverse
      refine ((hrev.comp_left σ).comp_right σ.reverse).trans ?_
      rw [Quiver.Path.comp_nil]
      exact PathHomotopic.comp_reverse_self σ
  | comp _ _ ih₁ ih₂ => simpa only [Quiver.Path.comp_nil] using ih₁.comp ih₂
  | of_serreHomotopic _ hhom ih => exact (pathHomotopic_of_serreHomotopic hhom).symm.trans ih

/-- Completeness of `FaceFilling`: if `C.PathHomotopic p q`, then `p · q⁻¹` admits a
`FaceFilling`. -/
theorem exists_faceFilling_of_pathHomotopic {C : PolygonalComplex.{u, v, w}}
    {u v : C.graph.V} {p q : C.graph.Path u v} (h : C.PathHomotopic p q) :
    ∃ L : List C.Face, FaceFilling C (p.comp q.reverse) L := by
  induction h with
  | refl p =>
      exact ⟨[],
        .of_serreHomotopic (.nil _) (SerreGraph.Path.Homotopic.comp_reverse C.graph p).symm⟩
  | symm _ ih =>
      obtain ⟨L, hL⟩ := ih
      have hinv : ∀ {x : C.graph.V} {r : C.graph.Path x x} {M : List C.Face},
          FaceFilling C r M → ∃ M', FaceFilling C r.reverse M' := fun hr ↦ by
        induction hr with
        | nil => exact ⟨[], .nil _⟩
        | face_pos f σ =>
            refine ⟨[f], .of_serreHomotopic (.face_neg f σ) ?_⟩
            rw [Quiver.Path.reverse_comp, Quiver.Path.reverse_comp, Quiver.Path.reverse_reverse,
              Quiver.Path.comp_assoc]
            exact .refl _
        | face_neg f σ =>
            refine ⟨[f], .of_serreHomotopic (.face_pos f σ) ?_⟩
            rw [Quiver.Path.reverse_comp, Quiver.Path.reverse_comp, Quiver.Path.reverse_reverse,
              Quiver.Path.reverse_reverse, Quiver.Path.comp_assoc]
            exact .refl _
        | comp _ _ ih₁ ih₂ =>
            obtain ⟨M₁, hM₁⟩ := ih₁; obtain ⟨M₂, hM₂⟩ := ih₂
            rw [Quiver.Path.reverse_comp]; exact ⟨M₂ ++ M₁, .comp hM₂ hM₁⟩
        | of_serreHomotopic _ hhom ih' =>
            obtain ⟨M', hM'⟩ := ih'; exact ⟨M', .of_serreHomotopic hM' (hhom.reverse C.graph)⟩
      obtain ⟨M, hM⟩ := hinv hL
      refine ⟨M, .of_serreHomotopic hM ?_⟩
      rw [Quiver.Path.reverse_comp, Quiver.Path.reverse_reverse]; exact .refl _
  | @trans _ p₁ p₂ p₃ _ _ ih₁ ih₂ =>
      obtain ⟨L₁, hL₁⟩ := ih₁; obtain ⟨L₂, hL₂⟩ := ih₂
      refine ⟨L₁ ++ L₂, .of_serreHomotopic (.comp hL₁ hL₂) ?_⟩
      rw [Quiver.Path.comp_assoc, ← Quiver.Path.comp_assoc p₂.reverse p₂ p₃.reverse]
      simpa only [Quiver.Path.nil_comp] using
        ((SerreGraph.Path.Homotopic.reverse_comp C.graph p₂).comp_right C.graph
          p₃.reverse).comp_left C.graph p₁
  | cancel_backtrack p e q =>
      refine ⟨[], .of_serreHomotopic (.nil _) ?_⟩
      exact (((SerreGraph.Path.Homotopic.backtrack p e).comp_right C.graph q |>.comp_right C.graph
        (p.comp q).reverse).trans (SerreGraph.Path.Homotopic.comp_reverse C.graph (p.comp q))).symm
  | cancel_face f p q =>
      refine ⟨[f], .of_serreHomotopic (.face_pos f p) ?_⟩
      have hcan : SerreGraph.Path.Homotopic C.graph
          (((p.comp (C.faceBoundary f)).comp q).comp (p.comp q).reverse)
          ((p.comp (C.faceBoundary f)).comp p.reverse) := by
        rw [Quiver.Path.reverse_comp, Quiver.Path.comp_assoc (p.comp (C.faceBoundary f)) q _,
          ← Quiver.Path.comp_assoc q q.reverse p.reverse]
        simpa only [Quiver.Path.nil_comp] using
          ((SerreGraph.Path.Homotopic.comp_reverse C.graph q).comp_right C.graph
            p.reverse).comp_left C.graph (p.comp (C.faceBoundary f))
      exact hcan.symm

/-- Closed-path completeness: `C.PathHomotopic p .nil` iff `p` admits a `FaceFilling`. -/
theorem pathHomotopic_nil_iff_exists_faceFilling {C : PolygonalComplex.{u, v, w}}
    {v : C.graph.V} (p : C.graph.Path v v) :
    C.PathHomotopic p .nil ↔ ∃ L : List C.Face, FaceFilling C p L := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hL⟩ ↦ hL.pathHomotopic_nil⟩
  obtain ⟨L, hL⟩ := exists_faceFilling_of_pathHomotopic h
  exact ⟨L, by simpa only [Quiver.Path.reverse, Quiver.Path.comp_nil] using hL⟩

/-- Combinatorial filling inequality: if `FaceFilling C p L`, then for every `BiInvariantWeight` `w`
and $1$-cochain `α`, `w (evalPath α p) ≤ (L.map (fun f ↦ w (coboundary1 α f))).sum`. -/
theorem BiInvariantWeight.evalPath_le_sum_coboundary1 {C : PolygonalComplex.{u, v, w}}
    {G : Type z} [Group G] (w : BiInvariantWeight G) (α : Cochain1 C G)
    {v : C.graph.V} {p : C.graph.Path v v} {L : List C.Face} (h : FaceFilling C p L) :
    w (evalPath α p) ≤ (L.map (fun f ↦ w (coboundary1 α f))).sum := by
  induction h with
  | nil => simp
  | face_pos f σ =>
      rw [evalPath_comp, evalPath_comp, evalPath_reverse, ← coboundary1_def, w.map_conj,
        List.map_singleton, List.sum_singleton]
  | face_neg f σ =>
      rw [evalPath_comp, evalPath_comp, evalPath_reverse, evalPath_reverse, ← coboundary1_def,
        w.map_conj, w.map_inv, List.map_singleton, List.sum_singleton]
  | comp _ _ ih₁ ih₂ =>
      rw [evalPath_comp, List.map_append, List.sum_append]
      exact (w.map_mul_le _ _).trans (add_le_add ih₁ ih₂)
  | of_serreHomotopic _ hhom ih => rwa [← evalPath_eq_of_serreHomotopic α hhom]

/-- Uniform filling bound: if `FaceFilling C p L` and `w (coboundary1 α f) ≤ M` for all `f ∈ L`,
then `w (evalPath α p) ≤ L.length * M`. -/
theorem BiInvariantWeight.evalPath_le_length_mul {C : PolygonalComplex.{u, v, w}}
    {G : Type z} [Group G] (w : BiInvariantWeight G) (α : Cochain1 C G)
    {v : C.graph.V} {p : C.graph.Path v v} {L : List C.Face} (h : FaceFilling C p L)
    {M : ℝ} (hM : ∀ f ∈ L, w (coboundary1 α f) ≤ M) :
    w (evalPath α p) ≤ (L.length : ℝ) * M := by
  refine (w.evalPath_le_sum_coboundary1 α h).trans ?_
  have hsum : (L.map (fun f ↦ w (coboundary1 α f))).sum ≤ (L.map (fun _ ↦ M)).sum :=
    List.sum_le_sum fun f hf ↦ hM f (by simpa using hf)
  simpa [List.sum_replicate, nsmul_eq_mul] using hsum

end FillingInequality

/-! ### 4. Concrete `[Nontrivial]` Cohomology Witnesses (`digonComplex` and `circleComplex`) -/

section CohomologyWitnesses

instance instNontrivialDigonVertex : Nontrivial DigonVertex := ⟨.left, .right, by decide⟩

/-- Positive `[Nontrivial]` witness: on the simply connected 2-vertex `digonComplex`, every
$1$-cocycle with coefficients in any group `G` is a $1$-coboundary (`H¹(digonComplex, G) = 0`). -/
theorem digonComplex_isCocycle1_iff_isCoboundary1 {G : Type z} [Group G]
    (α : Cochain1 digonComplex G) : IsCocycle1 α ↔ IsCoboundary1 α :=
  isCocycle1_iff_isCoboundary1_of_isSimplyConnected isSimplyConnected_digonComplex α

/-- Explicit nontrivial `Equiv.Perm (Fin 2)` $1$-cocycle on the 2-vertex `circleComplex`:
assigning `Equiv.swap 0 1` to both directions of edge `false` and `1` to edge `true`. -/
def circleSignCocycle : Cochain1 circleComplex (Equiv.Perm (Fin 2)) where
  toFun e := if e.1 = false then Equiv.swap 0 1 else 1
  map_rev' := by rintro ⟨(_ | _), (_ | _)⟩ <;> decide

/-- `circleSignCocycle` is a $1$-cocycle on `circleComplex`. -/
theorem isCocycle1_circleSignCocycle : IsCocycle1 circleSignCocycle := fun f ↦ f.elim

/-- Base vertex `DigonVertex.left` typed in `circleComplex.graph.V`. -/
def circleBaseV₀ : circleComplex.graph.V := DigonVertex.left

/-- Opposite vertex `DigonVertex.right` typed in `circleComplex.graph.V`. -/
def circleBaseV₁ : circleComplex.graph.V := DigonVertex.right

/-- Forward dart `(false, left)` typed in `circleComplex.graph.E`. -/
def circleDartF : circleComplex.graph.E := (false, DigonVertex.left)

/-- Return dart `(true, right)` typed in `circleComplex.graph.E`. -/
def circleDartT : circleComplex.graph.E := (true, DigonVertex.right)

/-- Fundamental loop traversing edge `false` from `left` to `right` and edge `true` back to
`left` in `circleComplex`. -/
def circleFundamentalLoop : circleComplex.graph.Path circleBaseV₀ circleBaseV₀ :=
  (Quiver.Hom.toPath (⟨circleDartF, rfl, rfl⟩ :
    @Quiver.Hom circleComplex.graph.V circleComplex.graph.toQuiver circleBaseV₀ circleBaseV₁)).comp
    (Quiver.Hom.toPath (⟨circleDartT, rfl, rfl⟩ :
      @Quiver.Hom circleComplex.graph.V circleComplex.graph.toQuiver circleBaseV₁ circleBaseV₀))

@[simp] theorem evalPath_circleSignCocycle_loop :
    evalPath circleSignCocycle circleFundamentalLoop = Equiv.swap 0 1 := by
  rw [circleFundamentalLoop, evalPath_comp, evalPath_toPath, evalPath_toPath]
  have hf : circleSignCocycle circleDartF = Equiv.swap 0 1 := rfl
  have ht : circleSignCocycle circleDartT = 1 := rfl
  rw [hf, ht, mul_one]

/-- Negative `[Nontrivial]` witness: `circleSignCocycle` is a `Perm (Fin 2)` $1$-cocycle on
`circleComplex` that is not a $1$-coboundary (`H¹(circleComplex, Perm (Fin 2)) ≠ 0`). -/
theorem not_isCoboundary1_circleSignCocycle : ¬ IsCoboundary1 circleSignCocycle := by
  rintro ⟨β, hβ⟩
  have heval := congrArg (fun α ↦ evalPath α circleFundamentalLoop) hβ
  rw [evalPath_circleSignCocycle_loop, evalPath_coboundary0, mul_inv_cancel] at heval
  exact absurd (congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) heval) (by decide)

end CohomologyWitnesses

end TauCeti.PolygonalComplex
