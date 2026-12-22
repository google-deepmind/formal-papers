module

public import PaperLib.Combinatorics.Quiver.InfinitePath
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.LinearAlgebra.Dimension.Finite
public import TauCeti.Combinatorics.Quiver.Reachable
public import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Integral Quiver Homology, Symmetrized-Path Chains, Quiver Windings, and Pseudotrees

This module develops integral `1`-chains and cycle spaces `H₁(Q, ℤ) = ker ∂` for quivers,
prefunctoriality (`mapChain`, `mapCycleSpace`), chains of symmetrized paths (`symmPathChain`),
quiver windings (`IsWinding`), pseudotrees (`IsPseudotree`), the exact vanishing characterization
`cycleSpace_eq_bot_iff` (requiring acyclic underlying simple graph, thinness, and directed
acyclicity), the bridge `TauCeti.Quiver.isAcyclic_iff_not_hasCycle`, and `[Nontrivial]` witnesses.

## Main declarations

* `Quiver.boundaryMap`, `Quiver.boundaryMap_single`, `Quiver.cycleSpace`,
  `Quiver.mem_cycleSpace_iff`, `Quiver.instModuleFreeCycleSpace`.
* `Prefunctor.mapChain`, `Prefunctor.mapCycleSpace`, `Prefunctor.boundaryMap_comp_mapChain`,
  `Prefunctor.mapChain_id`, `Prefunctor.mapChain_comp`, `Prefunctor.mapCycleSpace_id`,
  `Prefunctor.mapCycleSpace_comp`.
* `Quiver.symmHomChain`, `Quiver.symmPathChain`, `Quiver.symmPathChain_nil`,
  `Quiver.symmPathChain_cons`, `Quiver.symmPathChain_comp`, `Quiver.symmPathChain_reverse`,
  `Quiver.boundaryMap_symmPathChain`, `Quiver.symmPathChain_mem_cycleSpace`.
* `Prefunctor.IsWinding`, `Prefunctor.IsWinding.id`, `Prefunctor.IsWinding.comp`,
  `Prefunctor.IsWinding.of_comp_left`, `Prefunctor.IsWinding.map_injective`,
  `Prefunctor.IsCovering.isWinding`, `Prefunctor.IsWinding.pathStar_injective`.
* `TauCeti.Quiver.isAcyclic_iff_not_hasCycle`, `Quiver.IsPseudotree`,
  `Quiver.isPseudotree_iff_finrank_le_one`, `Quiver.cycleSpace_eq_bot_iff`,
  `Quiver.cycleSpace_eq_bot_iff_subsingleton_sum`, `Quiver.isPseudotree_of_cycleSpace_eq_bot`.
* `Quiver.TwoVertexArrowQuiver`, `Quiver.TwoCycleQuiver`, `Quiver.TriangleQuiver`,
  `Quiver.TripleArrowQuiver`, `Prefunctor.twoVertexToTriangle`,
  `Prefunctor.tripleToTwoVertexArrow`.

## References

* Jaiung Jun, Alex Sistko, *Coefficient Quivers, $\mathbb{F}_1$-Representations, and Euler
  Characteristics of Quiver Grassmannians*, arXiv:2112.06291 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! ### 1. Integral boundary map and cycle space -/

namespace Quiver

section BoundaryAndCycleSpace

variable (V : Type u) [Quiver.{v} V]

/-- Integral `1`-chain boundary map `(Total V →₀ ℤ) →ₗ[ℤ] (V →₀ ℤ)`. -/
noncomputable def boundaryMap : (Total V →₀ ℤ) →ₗ[ℤ] (V →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun e : Total V ↦
    Finsupp.single e.right (1 : ℤ) - Finsupp.single e.left 1

/-- Defining equation for `Quiver.boundaryMap`. -/
lemma boundaryMap_def : boundaryMap V = Finsupp.linearCombination ℤ fun e : Total V ↦
    Finsupp.single e.right (1 : ℤ) - Finsupp.single e.left 1 := rfl

variable {V}

/-- Evaluation of `Quiver.boundaryMap` on a scaled single arrow. -/
@[simp, grind =] theorem boundaryMap_single (e : Total V) (c : ℤ) :
    boundaryMap V (Finsupp.single e c) = Finsupp.single e.right c - Finsupp.single e.left c := by
  rw [boundaryMap_def, Finsupp.linearCombination_single, smul_sub, Finsupp.smul_single,
    Finsupp.smul_single, smul_eq_mul, mul_one]

/-- A self-loop arrow has zero boundary. -/
theorem boundaryMap_single_self {a : V} (e : a ⟶ a) (c : ℤ) :
    boundaryMap V (Finsupp.single ⟨a, a, e⟩ c) = 0 := by simp

/-- Expansion of `Quiver.boundaryMap V z` as a finite sum over the support of `z`. -/
theorem boundaryMap_apply_eq_sum (z : Total V →₀ ℤ) :
    boundaryMap V z = z.sum fun e c ↦ Finsupp.single e.right c - Finsupp.single e.left c := by
  rw [boundaryMap_def, Finsupp.linearCombination_apply]; exact Finsupp.sum_congr fun e _ ↦ by
    rw [smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Vertex-wise evaluation of `Quiver.boundaryMap V z`. -/
theorem boundaryMap_apply_vertex [DecidableEq V] (z : Total V →₀ ℤ) (v : V) : boundaryMap V z v =
    z.sum fun e c ↦ (if e.right = v then c else 0) - (if e.left = v then c else 0) := by
  rw [boundaryMap_apply_eq_sum, Finsupp.sum_apply]
  exact Finsupp.sum_congr fun e _ ↦ by simp [Finsupp.single_apply, eq_comm]

/-- The sum of vertex coefficients of any boundary `boundaryMap V z` is zero. -/
theorem sum_boundaryMap_eq_zero (z : Total V →₀ ℤ) : (boundaryMap V z).sum (fun _ n ↦ n) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hx, hy, add_zero]
  | single e c =>
    rw [boundaryMap_single, sub_eq_add_neg, ← Finsupp.single_neg,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, add_neg_cancel]

variable (V) in
/-- The integral cycle space `H₁(Q, ℤ) := ker ∂` of a quiver `V`. -/
noncomputable def cycleSpace : Submodule ℤ (Total V →₀ ℤ) := LinearMap.ker (boundaryMap V)

/-- Defining equation for `Quiver.cycleSpace`. -/
lemma cycleSpace_def : cycleSpace V = LinearMap.ker (boundaryMap V) := rfl

/-- Membership in `Quiver.cycleSpace V` holds iff `boundaryMap V z = 0`. -/
@[simp, grind =] theorem mem_cycleSpace_iff {z : Total V →₀ ℤ} :
    z ∈ cycleSpace V ↔ boundaryMap V z = 0 := Iff.rfl

/-- Every integral cycle space is a free `ℤ`-module, with no finiteness assumption on `V`. -/
noncomputable instance instModuleFreeCycleSpace : Module.Free ℤ (cycleSpace V) :=
  Submodule.free_of_isPrincipalIdealRing (cycleSpace V)

end BoundaryAndCycleSpace

end Quiver

/-! ### 2. Prefunctoriality on integral chains and cycle spaces -/

namespace Prefunctor

section ChainAndCycleMap

variable {V : Type u₁} [Quiver.{v₁} V] {W : Type u₂} [Quiver.{v₂} W] {U : Type u₃} [Quiver.{v₃} U]

/-- The `ℤ`-linear chain map on `1`-chains induced by a prefunctor `F : V ⥤q W`. -/
noncomputable def mapChain (F : V ⥤q W) : (Quiver.Total V →₀ ℤ) →ₗ[ℤ] (Quiver.Total W →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ F.mapTotal

/-- Defining equation for `Prefunctor.mapChain`. -/
lemma mapChain_def (F : V ⥤q W) : F.mapChain = Finsupp.lmapDomain ℤ ℤ F.mapTotal := rfl

/-- Evaluation of `Prefunctor.mapChain` on a scaled single arrow. -/
@[simp, grind =] theorem mapChain_single (F : V ⥤q W) (e : Quiver.Total V) (c : ℤ) :
    F.mapChain (Finsupp.single e c) = Finsupp.single (F.mapTotal e) c := by
  rw [mapChain_def, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The identity prefunctor induces the identity on `1`-chains. -/
@[simp] theorem mapChain_id : (𝟭q V).mapChain = LinearMap.id := by
  rw [mapChain_def, mapTotal_id, Finsupp.lmapDomain_id]

/-- Composition of prefunctors commutes with `Prefunctor.mapChain`. -/
@[simp] theorem mapChain_comp (F : V ⥤q W) (G : W ⥤q U) :
    (F ⋙q G).mapChain = G.mapChain.comp F.mapChain := by
  rw [mapChain_def, mapChain_def, mapChain_def, mapTotal_comp, Finsupp.lmapDomain_comp]

/-- The `1`-chain boundary map is natural with respect to prefunctors. -/
theorem boundaryMap_comp_mapChain (F : V ⥤q W) : (Quiver.boundaryMap W).comp F.mapChain =
    (Finsupp.lmapDomain ℤ ℤ F.obj).comp (Quiver.boundaryMap V) := by
  rw [Quiver.boundaryMap_def, Quiver.boundaryMap_def, mapChain_def]
  refine Finsupp.lmapDomain_linearCombination ℤ _ (Finsupp.lmapDomain ℤ ℤ F.obj) fun e ↦ ?_
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_sub, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single]; rfl

/-- Applying `Quiver.boundaryMap W` to `F.mapChain z` pushes `Quiver.boundaryMap V z` along `F`. -/
theorem boundaryMap_mapChain (F : V ⥤q W) (z : Quiver.Total V →₀ ℤ) :
    Quiver.boundaryMap W (F.mapChain z) = Finsupp.mapDomain F.obj (Quiver.boundaryMap V z) :=
  LinearMap.congr_fun (boundaryMap_comp_mapChain F) z

/-- `Prefunctor.mapChain` preserves membership in `Quiver.cycleSpace`. -/
theorem mapChain_mem_cycleSpace (F : V ⥤q W) {z : Quiver.Total V →₀ ℤ}
    (hz : z ∈ Quiver.cycleSpace V) : F.mapChain z ∈ Quiver.cycleSpace W := by
  rw [Quiver.mem_cycleSpace_iff, boundaryMap_mapChain, Quiver.mem_cycleSpace_iff.mp hz,
    Finsupp.mapDomain_zero]

/-- The `ℤ`-linear map on integral cycle spaces induced by a prefunctor `F : V ⥤q W`. -/
noncomputable def mapCycleSpace (F : V ⥤q W) : Quiver.cycleSpace V →ₗ[ℤ] Quiver.cycleSpace W :=
  (F.mapChain.domRestrict (Quiver.cycleSpace V)).codRestrict (Quiver.cycleSpace W)
    fun z ↦ F.mapChain_mem_cycleSpace z.property

/-- Defining equation for `Prefunctor.mapCycleSpace`. -/
lemma mapCycleSpace_def (F : V ⥤q W) : F.mapCycleSpace =
    (F.mapChain.domRestrict (Quiver.cycleSpace V)).codRestrict (Quiver.cycleSpace W)
      fun z ↦ F.mapChain_mem_cycleSpace z.property := rfl

/-- Underlying `1`-chain of `F.mapCycleSpace z`. -/
@[simp, grind =] theorem coe_mapCycleSpace (F : V ⥤q W) (z : Quiver.cycleSpace V) :
    (F.mapCycleSpace z : Quiver.Total W →₀ ℤ) = F.mapChain z := rfl

/-- The identity prefunctor induces the identity on `Quiver.cycleSpace`. -/
@[simp] theorem mapCycleSpace_id : (𝟭q V).mapCycleSpace = LinearMap.id := by ext z; simp

/-- Composition of prefunctors commutes with `Prefunctor.mapCycleSpace`. -/
@[simp] theorem mapCycleSpace_comp (F : V ⥤q W) (G : W ⥤q U) :
    (F ⋙q G).mapCycleSpace = G.mapCycleSpace.comp F.mapCycleSpace := by ext z; simp

/-- A prefunctor injective on vertices and hom-types induces an injection on total arrows. -/
theorem mapTotal_injective (F : V ⥤q W) (hobj : Function.Injective F.obj)
    (hmap : ∀ ⦃a b : V⦄, Function.Injective (fun f : a ⟶ b ↦ F.map f)) :
    Function.Injective F.mapTotal := by
  rintro ⟨a₁, b₁, f₁⟩ ⟨a₂, b₂, f₂⟩ h
  have ha : a₁ = a₂ := hobj (congrArg Quiver.Total.left h)
  have hb : b₁ = b₂ := hobj (congrArg Quiver.Total.right h)
  subst ha hb
  exact congrArg (Quiver.Total.mk a₁ b₁) (hmap (eq_of_heq (Quiver.Total.mk.inj h).2.2))

/-- A prefunctor injective on vertices and hom-types induces an injection on cycle spaces. -/
theorem mapCycleSpace_injective (F : V ⥤q W) (hobj : Function.Injective F.obj)
    (hmap : ∀ ⦃a b : V⦄, Function.Injective (fun f : a ⟶ b ↦ F.map f)) :
    Function.Injective F.mapCycleSpace := fun z₁ z₂ h ↦ Subtype.ext <| by
  have hcoe := congrArg Subtype.val h
  simp only [coe_mapCycleSpace, mapChain_def, Finsupp.lmapDomain_apply] at hcoe
  exact Finsupp.mapDomain_injective (F.mapTotal_injective hobj hmap) hcoe

end ChainAndCycleMap

end Prefunctor

/-! ### 3. Symmetrized-path chains -/

namespace Quiver

section SymmPathChain

variable {V : Type u} [Quiver.{v} V]

/-- Integral `1`-chain of a signed arrow in `Quiver.Symmetrify V`. -/
noncomputable def symmHomChain {a b : Symmetrify V} : (a ⟶ b) → (Total V →₀ ℤ)
  | Sum.inl e => Finsupp.single ⟨@id V a, @id V b, e⟩ 1
  | Sum.inr e => -Finsupp.single ⟨@id V b, @id V a, e⟩ 1

/-- Forward arrow value of `Quiver.symmHomChain`. -/
@[simp, grind =] theorem symmHomChain_inl {a b : V} (e : a ⟶ b) :
    symmHomChain (Symmetrify.of.map e) = Finsupp.single ⟨a, b, e⟩ 1 := rfl

/-- Backward arrow value of `Quiver.symmHomChain`. -/
@[grind =] theorem symmHomChain_inr {a b : V} (e : b ⟶ a) :
    symmHomChain (Quiver.reverse (Symmetrify.of.map e)) = -Finsupp.single ⟨b, a, e⟩ 1 := rfl

/-- Swapping a signed arrow negates `Quiver.symmHomChain`. -/
@[simp, grind =] theorem symmHomChain_swap {a b : Symmetrify V} (e : a ⟶ b) :
    symmHomChain (Sum.swap e) = -symmHomChain e := by
  cases e with
  | inl f =>
    change -(Finsupp.single (Total.mk (@id V a) (@id V b) f) (1 : ℤ)) =
      -(Finsupp.single (Total.mk (@id V a) (@id V b) f) 1); rfl
  | inr f =>
    change Finsupp.single (Total.mk (@id V b) (@id V a) f) (1 : ℤ) =
      -(-(Finsupp.single (Total.mk (@id V b) (@id V a) f) 1)); exact (neg_neg _).symm

/-- Reversing a signed arrow negates `Quiver.symmHomChain`. -/
theorem symmHomChain_reverse {a b : Symmetrify V} (e : a ⟶ b) :
    symmHomChain (reverse e) = -symmHomChain e := by
  rw [symmetrify_reverse, symmHomChain_swap]

/-- Boundary of a single signed arrow chain `Quiver.symmHomChain e`. -/
@[simp] theorem boundaryMap_symmHomChain {a b : Symmetrify V} (e : a ⟶ b) :
    boundaryMap V (symmHomChain e) = Finsupp.single (@id V b) 1 - Finsupp.single (@id V a) 1 := by
  cases e with
  | inl f => exact boundaryMap_single ⟨@id V a, @id V b, f⟩ 1
  | inr f =>
    change boundaryMap V (-Finsupp.single ⟨@id V b, @id V a, f⟩ 1) = _
    rw [map_neg, boundaryMap_single]; exact neg_sub _ _

/-- Integral `1`-chain associated to a walk `p` in `Quiver.Symmetrify V`. -/
noncomputable def symmPathChain {a : Symmetrify V} :
    ∀ {b : Symmetrify V}, Path a b → (Total V →₀ ℤ)
  | _, .nil => 0
  | _, .cons p e => symmPathChain p + symmHomChain e

/-- The stationary walk has zero `Quiver.symmPathChain`. -/
@[simp, grind =] theorem symmPathChain_nil (a : Symmetrify V) :
    symmPathChain (Path.nil : Path a a) = 0 := rfl

/-- Extending a walk by one signed arrow adds `Quiver.symmHomChain e`. -/
@[simp, grind =] theorem symmPathChain_cons {a b c : Symmetrify V} (p : Path a b) (e : b ⟶ c) :
    symmPathChain (p.cons e) = symmPathChain p + symmHomChain e := rfl

/-- Single-step walk value of `Quiver.symmPathChain`. -/
@[simp] theorem symmPathChain_toPath {a b : Symmetrify V} (e : a ⟶ b) :
    symmPathChain e.toPath = symmHomChain e := by
  rw [Hom.toPath, symmPathChain_cons, symmPathChain_nil, zero_add]

/-- Concatenating walks in `Quiver.Symmetrify V` adds their `Quiver.symmPathChain`s. -/
@[simp, grind =] theorem symmPathChain_comp {a b c : Symmetrify V} (p : Path a b) (q : Path b c) :
    symmPathChain (p.comp q) = symmPathChain p + symmPathChain q := by
  induction q with
  | nil => simp
  | cons q e ih => rw [Path.comp_cons, symmPathChain_cons, symmPathChain_cons, ih, add_assoc]

/-- Reversing a walk in `Quiver.Symmetrify V` negates its `Quiver.symmPathChain`. -/
@[simp] theorem symmPathChain_reverse {a b : Symmetrify V} (p : Path a b) :
    symmPathChain p.reverse = -symmPathChain p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [Path.reverse, symmPathChain_comp, symmPathChain_toPath, symmHomChain_reverse, ih,
      symmPathChain_cons, neg_add_rev, add_comm]

/-- **Telescoping boundary formula**: `∂ (symmPathChain p) = single b 1 - single a 1`. -/
@[simp] theorem boundaryMap_symmPathChain {a b : Symmetrify V} (p : Path a b) :
    boundaryMap V (symmPathChain p) = Finsupp.single (@id V b) 1 - Finsupp.single (@id V a) 1 := by
  induction p with
  | nil => rw [symmPathChain_nil, map_zero, sub_self]
  | cons p e ih => rw [symmPathChain_cons, map_add, ih, boundaryMap_symmHomChain]; abel

/-- Every closed walk `p` in `Quiver.Symmetrify V` defines a cycle in `Quiver.cycleSpace V`. -/
theorem symmPathChain_mem_cycleSpace {a : Symmetrify V} (p : Path a a) :
    symmPathChain p ∈ cycleSpace V := by
  rw [mem_cycleSpace_iff, boundaryMap_symmPathChain, sub_self]

/-- The sum of coefficients of the chain of a purely forward path equals its length. -/
theorem sum_symmPathChain_mapPath_symmetrifyOf {a b : V} (p : Path a b) :
    (symmPathChain (Symmetrify.of.mapPath p)).sum (fun _ n ↦ n) = (p.length : ℤ) := by
  induction p with
  | nil => simp
  | cons p f ih =>
    rw [Prefunctor.mapPath_cons, symmPathChain_cons,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ih, symmHomChain_inl,
      Finsupp.sum_single_index rfl, Path.length_cons, Nat.cast_succ]

/-- Any positive-length directed path has nonzero `Quiver.symmPathChain`. -/
theorem symmPathChain_mapPath_symmetrifyOf_ne_zero {a b : V} {p : Path a b}
    (hp : 0 < p.length) : symmPathChain (Symmetrify.of.mapPath p) ≠ 0 := fun h ↦ by
  have hsum := congrArg (fun z : Total V →₀ ℤ ↦ z.sum fun _ n ↦ n) h
  rw [sum_symmPathChain_mapPath_symmetrifyOf, Finsupp.sum_zero_index] at hsum; omega

end SymmPathChain

end Quiver

namespace Prefunctor

/-- Pushing forward a symmetrized-path chain along `F : V ⥤q W` matches `F.symmetrify.mapPath`. -/
@[simp] theorem mapChain_symmPathChain {V : Type u₁} [Quiver.{v₁} V] {W : Type u₂} [Quiver.{v₂} W]
    (F : V ⥤q W) {a b : Quiver.Symmetrify V} (p : Quiver.Path a b) :
    F.mapChain (Quiver.symmPathChain p) = Quiver.symmPathChain (F.symmetrify.mapPath p) := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [Quiver.symmPathChain_cons, map_add, ih, Prefunctor.mapPath_cons, Quiver.symmPathChain_cons]
    congr 1; cases e with
    | inl f =>
      change F.mapChain (Finsupp.single ⟨@_root_.id V _, @_root_.id V _, f⟩ 1) =
        Finsupp.single ⟨@_root_.id W _, @_root_.id W _, F.map f⟩ 1
      exact F.mapChain_single ⟨@_root_.id V _, @_root_.id V _, f⟩ 1
    | inr f =>
      change F.mapChain (-Finsupp.single ⟨@_root_.id V _, @_root_.id V _, f⟩ 1) =
        -Finsupp.single ⟨@_root_.id W _, @_root_.id W _, F.map f⟩ 1
      rw [map_neg, F.mapChain_single]; rfl

end Prefunctor

/-! ### 4. Quiver windings -/

namespace Prefunctor

section Winding

variable {V : Type u₁} [Quiver.{v₁} V] {W : Type u₂} [Quiver.{v₂} W] {U : Type u₃} [Quiver.{v₃} U]

/-- A prefunctor `F : V ⥤q W` is a *quiver winding* (or *immersion*) if it is injective on both
outgoing stars and incoming costars at every vertex of `V`. -/
def IsWinding (F : V ⥤q W) : Prop :=
  (∀ u : V, Function.Injective (F.star u)) ∧ (∀ v : V, Function.Injective (F.costar v))

/-- Defining equation for `Prefunctor.IsWinding`. -/
lemma isWinding_def (F : V ⥤q W) : F.IsWinding = ((∀ u : V, Function.Injective (F.star u)) ∧
    (∀ v : V, Function.Injective (F.costar v))) := rfl

/-- `F` is a quiver winding iff `F.star u` and `F.costar v` are injective for all `u, v : V`. -/
@[simp, grind =] theorem isWinding_iff {F : V ⥤q W} : F.IsWinding ↔
    (∀ u : V, Function.Injective (F.star u)) ∧ (∀ v : V, Function.Injective (F.costar v)) := Iff.rfl

/-- A quiver winding is injective on the outgoing star at each vertex. -/
theorem IsWinding.star_injective {F : V ⥤q W} (hF : F.IsWinding) (u : V) :
    Function.Injective (F.star u) := hF.1 u

/-- A quiver winding is injective on the incoming costar at each vertex. -/
theorem IsWinding.costar_injective {F : V ⥤q W} (hF : F.IsWinding) (v : V) :
    Function.Injective (F.costar v) := hF.2 v

/-- A quiver winding is faithful (injective on each hom-type `u ⟶ v`). -/
theorem IsWinding.map_injective {F : V ⥤q W} (hF : F.IsWinding) {u v : V} :
    Function.Injective (fun f : u ⟶ v ↦ F.map f) := fun f g hfg ↦ by
  have hstar : F.star u (Quiver.Star.mk f) = F.star u (Quiver.Star.mk g) := by simp [hfg]
  exact eq_of_heq (Sigma.mk.inj (hF.star_injective u hstar)).2

/-- The identity prefunctor is a quiver winding. -/
theorem IsWinding.id : (𝟭q V).IsWinding := ⟨fun _ _ _ h ↦ h, fun _ _ _ h ↦ h⟩

/-- The composition of two quiver windings is a quiver winding. -/
theorem IsWinding.comp {F : V ⥤q W} {G : W ⥤q U} (hF : F.IsWinding) (hG : G.IsWinding) :
    (F ⋙q G).IsWinding :=
  ⟨fun u ↦ (hG.star_injective (F.obj u)).comp (hF.star_injective u),
   fun v ↦ (hG.costar_injective (F.obj v)).comp (hF.costar_injective v)⟩

/-- If `F ⋙q G` is a quiver winding, then `F` is a quiver winding. -/
theorem IsWinding.of_comp_left {F : V ⥤q W} {G : W ⥤q U} (hFG : (F ⋙q G).IsWinding) :
    F.IsWinding := by
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · have h := hFG.star_injective u; rw [F.star_comp G u] at h; exact h.of_comp
  · have h := hFG.costar_injective v; rw [F.costar_comp G v] at h; exact h.of_comp

/-- Every quiver covering is a quiver winding. -/
theorem IsCovering.isWinding {F : V ⥤q W} (hF : F.IsCovering) : F.IsWinding :=
  ⟨fun u ↦ (hF.star_bijective u).injective, fun v ↦ (hF.costar_bijective v).injective⟩

/-- A quiver winding is injective on the path star at every vertex. -/
theorem IsWinding.pathStar_injective {F : V ⥤q W} (hF : F.IsWinding) (u : V) :
    Function.Injective (F.pathStar u) := F.pathStar_injective hF.star_injective u

/-- The symmetrization of a quiver winding is a quiver winding. -/
theorem IsWinding.symmetrify {F : V ⥤q W} (hF : F.IsWinding) : F.symmetrify.IsWinding := by
  refine ⟨fun (u : V) ↦ ?_, fun (v : V) ↦ ?_⟩
  · rw [F.symmetrifyStar u]
    exact (Quiver.symmetrifyStar (F.obj u)).symm.injective.comp
      ((Sum.map_injective.mpr ⟨hF.star_injective u, hF.costar_injective u⟩).comp
        (Quiver.symmetrifyStar u).injective)
  · rw [F.symmetrifyCostar v]
    exact (Quiver.symmetrifyCostar (F.obj v)).symm.injective.comp
      ((Sum.map_injective.mpr ⟨hF.costar_injective v, hF.star_injective v⟩).comp
        (Quiver.symmetrifyCostar v).injective)

/-- A quiver winding induces an injection on symmetrized path stars at every vertex. -/
theorem IsWinding.symmetrify_pathStar_injective {F : V ⥤q W} (hF : F.IsWinding)
    (u : Quiver.Symmetrify V) : Function.Injective (F.symmetrify.pathStar u) :=
  hF.symmetrify.pathStar_injective u

end Winding

end Prefunctor

/-! ### 5. Pseudotrees and cycle-space vanishing -/

namespace TauCeti.Quiver

/-- Bridge between `TauCeti.Quiver.IsAcyclic` and `¬ Quiver.HasCycle`. -/
theorem isAcyclic_iff_not_hasCycle {V : Type u} [_root_.Quiver.{v} V] :
    IsAcyclic V ↔ ¬ _root_.Quiver.HasCycle V :=
  iff_not_comm.mp _root_.Quiver.hasCycle_iff_not_isAcyclic

end TauCeti.Quiver

namespace Quiver

section PseudotreeAndVanishing

variable {V : Type u} [Quiver.{v} V]

variable (V) in
/-- A quiver `V` is a *pseudotree* if its underlying simple graph is connected and its integral
cycle space has rank at most `1`. -/
def IsPseudotree : Prop :=
  (TauCeti.Quiver.underlyingGraph V).Connected ∧ Module.rank ℤ (cycleSpace V) ≤ 1

/-- Defining equation for `Quiver.IsPseudotree`. -/
lemma isPseudotree_def : IsPseudotree V =
    ((TauCeti.Quiver.underlyingGraph V).Connected ∧ Module.rank ℤ (cycleSpace V) ≤ 1) := rfl

/-- `V` is a pseudotree iff its underlying graph is connected and `rank ℤ (cycleSpace V) ≤ 1`. -/
@[simp, grind =] theorem isPseudotree_iff : IsPseudotree V ↔
    (TauCeti.Quiver.underlyingGraph V).Connected ∧ Module.rank ℤ (cycleSpace V) ≤ 1 := Iff.rfl

/-- The underlying graph of a pseudotree is connected. -/
theorem IsPseudotree.connected (h : IsPseudotree V) :
    (TauCeti.Quiver.underlyingGraph V).Connected := h.1

/-- The integral cycle space of a pseudotree has rank at most `1`. -/
theorem IsPseudotree.rank_cycleSpace_le_one (h : IsPseudotree V) :
    Module.rank ℤ (cycleSpace V) ≤ 1 := h.2

/-- For finite `Total V`, `IsPseudotree V` holds iff the underlying graph is connected and
`Module.finrank ℤ (cycleSpace V) ≤ 1`. -/
theorem isPseudotree_iff_finrank_le_one [Finite (Total V)] : IsPseudotree V ↔
    (TauCeti.Quiver.underlyingGraph V).Connected ∧ Module.finrank ℤ (cycleSpace V) ≤ 1 := by
  have : Module.Finite ℤ (Total V →₀ ℤ) := Module.Finite.finsupp
  have : Module.Finite ℤ (cycleSpace V) := Module.IsNoetherian.finite ℤ (cycleSpace V)
  rw [isPseudotree_iff, ← Module.finrank_eq_rank ℤ (cycleSpace V), ← Nat.cast_one, Nat.cast_le]

private lemma eq_of_subsingleton_hom_sum (hsub : ∀ a b : V, Subsingleton ((a ⟶ b) ⊕ (b ⟶ a)))
    {u w : V} {e₁ e₂ : Total V}
    (h₁ : (e₁.left = u ∧ e₁.right = w) ∨ (e₁.left = w ∧ e₁.right = u))
    (h₂ : (e₂.left = u ∧ e₂.right = w) ∨ (e₂.left = w ∧ e₂.right = u)) : e₁ = e₂ := by
  rcases e₁ with ⟨a₁, b₁, g₁⟩; rcases e₂ with ⟨a₂, b₂, g₂⟩
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact congrArg (Total.mk _ _) (Sum.inl.inj ((hsub _ _).elim (.inl g₁) (.inl g₂)))
  · exact absurd ((hsub _ _).elim (.inl g₁) (.inr g₂)) Sum.inl_ne_inr
  · exact absurd ((hsub _ _).elim (.inr g₁) (.inl g₂)) Sum.inr_ne_inl
  · exact congrArg (Total.mk _ _) (Sum.inr.inj ((hsub _ _).elim (.inr g₁) (.inr g₂)))

private lemma isEmpty_hom_self_of_subsingleton_hom_sum
    (hsub : ∀ a b : V, Subsingleton ((a ⟶ b) ⊕ (b ⟶ a))) (a : V) : IsEmpty (a ⟶ a) :=
  ⟨fun f ↦ Sum.inl_ne_inr ((hsub a a).elim (.inl f) (.inr f))⟩

/-- If the underlying simple graph of `V` is acyclic and at most one arrow joins any two vertices
in either direction, then `Quiver.cycleSpace V = ⊥`. -/
theorem cycleSpace_eq_bot_of_subsingleton_sum
    (hgraph : (TauCeti.Quiver.underlyingGraph V).IsAcyclic)
    (hsub : ∀ a b : V, Subsingleton ((a ⟶ b) ⊕ (b ⟶ a))) : cycleSpace V = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]; intro z hz; by_contra hz0
  obtain ⟨e₀, he₀⟩ := Finsupp.support_nonempty_iff.mpr hz0
  have hnoloop : ∀ e ∈ z.support, e.left ≠ e.right := fun e _ hlr ↦
    (isEmpty_hom_self_of_subsingleton_hom_sum hsub e.left).false (hlr ▸ e.hom)
  let H : SimpleGraph V := SimpleGraph.fromRel fun a b ↦ ∃ e ∈ z.support, e.left = a ∧ e.right = b
  have H_le : H ≤ TauCeti.Quiver.underlyingGraph V := fun a b hab ↦ by
    rw [SimpleGraph.fromRel_adj] at hab; rw [TauCeti.Quiver.underlyingGraph_adj]
    obtain ⟨hne, ⟨e, _, rfl, rfl⟩ | ⟨e, _, rfl, rfl⟩⟩ := hab
    exacts [⟨hne, Or.inl ⟨e.hom⟩⟩, ⟨hne, Or.inr ⟨e.hom⟩⟩]
  let W : Finset V := z.support.image Total.left ∪ z.support.image Total.right
  have he₀_l : e₀.left ∈ (W : Set V) :=
    Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he₀))
  have he₀_r : e₀.right ∈ (W : Set V) :=
    Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he₀))
  have he₀_H : H.Adj e₀.left e₀.right :=
    (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hnoloop e₀ he₀, Or.inl ⟨e₀, he₀, rfl, rfl⟩⟩
  have he₀_adj : (H.induce (W : Set V)).Adj ⟨e₀.left, he₀_l⟩ ⟨e₀.right, he₀_r⟩ := he₀_H
  let u₀ : (W : Set V) := ⟨e₀.left, he₀_l⟩
  let C := (H.induce (W : Set V)).connectedComponentMk u₀
  have htree : C.toSimpleGraph.IsTree :=
    ((hgraph.anti H_le).induce (W : Set V)).isTree_connectedComponent C
  have : Nontrivial C := ⟨⟨⟨u₀, rfl⟩,
    ⟨⟨e₀.right, he₀_r⟩, SimpleGraph.ConnectedComponent.sound he₀_adj.symm.reachable⟩,
    fun h ↦ hnoloop e₀ he₀ (congrArg (fun x : C ↦ (x.val : V)) h)⟩⟩
  obtain ⟨vc, hdeg⟩ := htree.exists_vert_degree_one_of_nontrivial
  obtain ⟨wc, hwc_adj, hwc_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
  let v : V := vc.val.val; let w : V := wc.val.val
  have hvw_adj : H.Adj v w := hwc_adj
  obtain ⟨ewit, hewit, hewit_ends⟩ :
      ∃ e ∈ z.support, (e.left = v ∧ e.right = w) ∨ (e.left = w ∧ e.right = v) := by
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp hvw_adj).2 with ⟨e, he, hl, hr⟩ | ⟨e, he, hl, hr⟩
    exacts [⟨e, he, Or.inl ⟨hl, hr⟩⟩, ⟨e, he, Or.inr ⟨hl, hr⟩⟩]
  have huniq : ∀ e ∈ z.support, e.left = v ∨ e.right = v → e = ewit := fun e he hinc ↦ by
    have hadj_other : ∀ {x : V}, ((e.left = v ∧ e.right = x) ∨ (e.left = x ∧ e.right = v)) →
        x = w := fun {x} hx ↦ by
      have hvx : H.Adj v x := (SimpleGraph.fromRel_adj _ _ _).mpr <| by
        rcases hx with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · rw [← hl, ← hr]; exact ⟨hnoloop e he, Or.inl ⟨e, he, rfl, rfl⟩⟩
        · rw [← hl, ← hr]; exact ⟨(hnoloop e he).symm, Or.inr ⟨e, he, rfl, rfl⟩⟩
      have hxW : x ∈ (W : Set V) := Finset.mem_coe.mpr <| by
        rcases hx with ⟨_, rfl⟩ | ⟨rfl, _⟩
        exacts [Finset.mem_union_right _ (Finset.mem_image_of_mem _ he),
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)]
      have hvx' : (H.induce (W : Set V)).Adj vc.val ⟨x, hxW⟩ := hvx
      exact congrArg (fun c : C ↦ (c.val : V)) (hwc_uniq ⟨⟨x, hxW⟩,
        (SimpleGraph.ConnectedComponent.sound hvx'.symm.reachable).trans vc.property⟩ hvx')
    refine eq_of_subsingleton_hom_sum hsub ?_ hewit_ends; rcases hinc with hev | hev
    exacts [Or.inl ⟨hev, hadj_other (Or.inl ⟨hev, rfl⟩)⟩,
      Or.inr ⟨hadj_other (Or.inr ⟨rfl, hev⟩), hev⟩]
  have hbv : boundaryMap V z v = 0 := by rw [mem_cycleSpace_iff.mp hz, zero_apply]
  rw [boundaryMap_apply_vertex, Finsupp.sum, Finset.sum_eq_single ewit] at hbv
  · rcases hewit_ends with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · simp only [hl, hr, hvw_adj.ne.symm, ↓reduceIte, zero_sub, neg_eq_zero] at hbv
      exact Finsupp.mem_support_iff.mp hewit hbv
    · simp only [hl, hr, hvw_adj.ne.symm, ↓reduceIte, sub_zero] at hbv
      exact Finsupp.mem_support_iff.mp hewit hbv
  · intro e he hne
    have hnot : ¬ (e.left = v ∨ e.right = v) := fun hinc ↦ hne (huniq e he hinc)
    push Not at hnot; simp [hnot.1, hnot.2]
  · exact fun hnot ↦ absurd hewit hnot

/-- If `Quiver.cycleSpace V = ⊥`, then `(a ⟶ b) ⊕ (b ⟶ a)` is a subsingleton for all `a, b`. -/
theorem subsingleton_hom_sum_of_cycleSpace_eq_bot (h : cycleSpace V = ⊥) (a b : V) :
    Subsingleton ((a ⟶ b) ⊕ (b ⟶ a)) := by
  have hpar : ∀ {u v : V} (f g : u ⟶ v), f = g := fun {u v} f g ↦ by
    by_contra hfg
    let e₁ : Total V := ⟨u, v, f⟩; let e₂ : Total V := ⟨u, v, g⟩
    have he12 : e₁ ≠ e₂ := fun heq ↦ hfg (eq_of_heq (Total.mk.inj heq).2.2)
    have hz : Finsupp.single e₁ 1 - Finsupp.single e₂ 1 ∈ cycleSpace V := by
      rw [mem_cycleSpace_iff, map_sub, boundaryMap_single, boundaryMap_single]; simp [e₁, e₂]
    rw [h, Submodule.mem_bot] at hz
    have hval := congrArg (fun t : Total V →₀ ℤ ↦ t e₁) hz; simp [e₁, e₂, he12.symm] at hval
  have hanti : ∀ {u v : V} (f : u ⟶ v) (g : v ⟶ u), False := fun {u v} f g ↦ by
    have hz : Finsupp.single ⟨u, v, f⟩ 1 + Finsupp.single ⟨v, u, g⟩ 1 ∈ cycleSpace V := by
      rw [mem_cycleSpace_iff, map_add, boundaryMap_single, boundaryMap_single]; abel
    rw [h, Submodule.mem_bot] at hz
    have hval := congrArg (fun t : Total V →₀ ℤ ↦ t ⟨u, v, f⟩) hz
    by_cases heq : (⟨v, u, g⟩ : Total V) = ⟨u, v, f⟩ <;> simp [heq] at hval
  refine ⟨fun x y ↦ ?_⟩; rcases x with f | f <;> rcases y with g | g
  exacts [congrArg Sum.inl (hpar f g), (hanti f g).elim, (hanti g f).elim,
    congrArg Sum.inr (hpar f g)]

/-- If `Quiver.cycleSpace V = ⊥`, then `V` is thin (has no parallel arrows). -/
theorem isThin_of_cycleSpace_eq_bot (h : cycleSpace V = ⊥) : IsThin V := fun a b ↦
  @Function.Injective.subsingleton _ ((a ⟶ b) ⊕ (b ⟶ a)) Sum.inl Sum.inl_injective
    (subsingleton_hom_sum_of_cycleSpace_eq_bot h a b)

/-- If `Quiver.cycleSpace V = ⊥`, then `V` has no self-loops. -/
theorem isEmpty_hom_self_of_cycleSpace_eq_bot (h : cycleSpace V = ⊥) (a : V) : IsEmpty (a ⟶ a) :=
  isEmpty_hom_self_of_subsingleton_hom_sum (subsingleton_hom_sum_of_cycleSpace_eq_bot h) a

/-- If `Quiver.cycleSpace V = ⊥`, then `V` is directedly acyclic (`TauCeti.Quiver.IsAcyclic V`). -/
theorem isAcyclic_of_cycleSpace_eq_bot (h : cycleSpace V = ⊥) : TauCeti.Quiver.IsAcyclic V :=
  TauCeti.Quiver.isAcyclic_def.mpr fun _ p ↦ by
    by_contra hp
    have hpos : 0 < p.length := Nat.pos_of_ne_zero (mt (Path.length_eq_zero_iff p).mp hp)
    have hmem := symmPathChain_mem_cycleSpace (Symmetrify.of.mapPath p)
    rw [h, Submodule.mem_bot] at hmem
    exact symmPathChain_mapPath_symmetrifyOf_ne_zero hpos hmem

private noncomputable def symmStepOfAdj {u v : V}
    (hadj : (TauCeti.Quiver.underlyingGraph V).Adj u v) :
    Symmetrify.of.obj u ⟶ Symmetrify.of.obj v :=
  Classical.choice <| ((TauCeti.Quiver.underlyingGraph_adj).mp hadj).2.elim
    (fun ⟨e⟩ ↦ ⟨Symmetrify.of.map e⟩) (fun ⟨e⟩ ↦ ⟨Quiver.reverse (Symmetrify.of.map e)⟩)

private lemma symmStepOfAdj_cases {u v : V} (hadj : (TauCeti.Quiver.underlyingGraph V).Adj u v) :
    (∃ f : u ⟶ v, symmStepOfAdj hadj = Symmetrify.of.map f) ∨
      (∃ f : v ⟶ u, symmStepOfAdj hadj = Quiver.reverse (Symmetrify.of.map f)) := by
  cases h : symmStepOfAdj hadj with
  | inl f => exact Or.inl ⟨f, rfl⟩ | inr f => exact Or.inr ⟨f, rfl⟩

private noncomputable def symmPathOfWalk {u : V} : ∀ {v : V},
    (TauCeti.Quiver.underlyingGraph V).Walk u v → Path (Symmetrify.of.obj u) (Symmetrify.of.obj v)
  | _, .nil => .nil
  | _, .cons hadj w => (symmStepOfAdj hadj).toPath.comp (symmPathOfWalk w)

private lemma coeff_symmPathOfWalk_eq_zero_of_notMem {u : V} :
    ∀ {v : V} (w : (TauCeti.Quiver.underlyingGraph V).Walk u v) (e : Total V),
      s(e.left, e.right) ∉ w.edges → symmPathChain (symmPathOfWalk w) e = 0
  | _, .nil, _, _ => rfl
  | _, .cons hadj w, e, hnot => by
    classical
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
    change symmPathChain ((symmStepOfAdj hadj).toPath.comp (symmPathOfWalk w)) e = 0
    rw [symmPathChain_comp, symmPathChain_toPath, add_apply,
      coeff_symmPathOfWalk_eq_zero_of_notMem w e hnot.2, add_zero]
    rcases symmStepOfAdj_cases hadj with ⟨f, hstep⟩ | ⟨f, hstep⟩
    · rw [hstep, symmHomChain_inl, Finsupp.single_apply]
      split_ifs with heq; · subst heq; exact absurd rfl hnot.1
      · rfl
    · rw [hstep, symmHomChain_inr, neg_apply, Finsupp.single_apply]
      split_ifs with heq; · subst heq; exact absurd Sym2.eq_swap hnot.1
      · rfl

/-- If `Quiver.cycleSpace V = ⊥`, then the underlying simple graph of `V` is acyclic. -/
theorem isAcyclic_underlyingGraph_of_cycleSpace_eq_bot (h : cycleSpace V = ⊥) :
    (TauCeti.Quiver.underlyingGraph V).IsAcyclic := by
  intro v c hc; cases c with
  | nil => exact absurd .nil hc.not_nil
  | @cons _ u _ hadj w =>
    have hnodup := (List.nodup_cons.mp (by simpa using hc.isTrail.edges_nodup)).1
    let p := symmPathOfWalk (SimpleGraph.Walk.cons hadj w)
    have hp_mem : symmPathChain p = 0 :=
      (Submodule.mem_bot ℤ).mp (h ▸ symmPathChain_mem_cycleSpace p)
    have hp_eq : symmPathChain p =
        symmHomChain (symmStepOfAdj hadj) + symmPathChain (symmPathOfWalk w) := by
      change symmPathChain ((symmStepOfAdj hadj).toPath.comp (symmPathOfWalk w)) = _
      rw [symmPathChain_comp, symmPathChain_toPath]
    rcases symmStepOfAdj_cases hadj with ⟨f, hstep⟩ | ⟨f, hstep⟩
    · have hcoeff := congrArg (fun t : Total V →₀ ℤ ↦ t ⟨v, u, f⟩) hp_mem
      rw [hp_eq, hstep, add_apply, symmHomChain_inl, Finsupp.single_eq_same,
        coeff_symmPathOfWalk_eq_zero_of_notMem w ⟨v, u, f⟩ hnodup, add_zero,
        zero_apply] at hcoeff
      exact one_ne_zero hcoeff
    · have hcoeff := congrArg (fun t : Total V →₀ ℤ ↦ t ⟨u, v, f⟩) hp_mem
      rw [hp_eq, hstep, add_apply, symmHomChain_inr, neg_apply,
        Finsupp.single_eq_same, coeff_symmPathOfWalk_eq_zero_of_notMem w ⟨u, v, f⟩
          (by simpa [Sym2.eq_swap] using hnodup), add_zero, zero_apply] at hcoeff
      exact neg_ne_zero.mpr one_ne_zero hcoeff

/-- **Vanishing characterization (hom-sum form)**: `Quiver.cycleSpace V = ⊥` iff
`(TauCeti.Quiver.underlyingGraph V).IsAcyclic` and `(a ⟶ b) ⊕ (b ⟶ a)` is a subsingleton. -/
theorem cycleSpace_eq_bot_iff_subsingleton_sum : cycleSpace V = ⊥ ↔
    (TauCeti.Quiver.underlyingGraph V).IsAcyclic ∧
      ∀ a b : V, Subsingleton ((a ⟶ b) ⊕ (b ⟶ a)) :=
  ⟨fun h ↦ ⟨isAcyclic_underlyingGraph_of_cycleSpace_eq_bot h,
      subsingleton_hom_sum_of_cycleSpace_eq_bot h⟩,
   fun ⟨hgraph, hsub⟩ ↦ cycleSpace_eq_bot_of_subsingleton_sum hgraph hsub⟩

/-- **Vanishing characterization of `H₁(Q, ℤ)`**: `Quiver.cycleSpace V = ⊥` iff the underlying
simple graph of `V` is acyclic, `V` is thin, and `V` is directedly acyclic. -/
theorem cycleSpace_eq_bot_iff : cycleSpace V = ⊥ ↔
    (TauCeti.Quiver.underlyingGraph V).IsAcyclic ∧ IsThin V ∧ TauCeti.Quiver.IsAcyclic V := by
  refine ⟨fun h ↦ ⟨isAcyclic_underlyingGraph_of_cycleSpace_eq_bot h,
      isThin_of_cycleSpace_eq_bot h, isAcyclic_of_cycleSpace_eq_bot h⟩, ?_⟩
  rintro ⟨hgraph, hthin, hacyc⟩; refine cycleSpace_eq_bot_of_subsingleton_sum hgraph fun a b ↦ ⟨?_⟩
  rintro (f | f) (g | g)
  exacts [congrArg Sum.inl ((hthin a b).elim f g),
    (hacyc.isEmpty_hom_of_path f.toPath).false g |>.elim,
    (hacyc.isEmpty_hom_of_path g.toPath).false f |>.elim,
    congrArg Sum.inr ((hthin b a).elim f g)]

/-- Thin, directedly acyclic quivers on acyclic underlying graphs have `cycleSpace V = ⊥`. -/
theorem cycleSpace_eq_bot_of_isAcyclic (hgraph : (TauCeti.Quiver.underlyingGraph V).IsAcyclic)
    (hthin : IsThin V) (hacyc : TauCeti.Quiver.IsAcyclic V) : cycleSpace V = ⊥ :=
  cycleSpace_eq_bot_iff.mpr ⟨hgraph, hthin, hacyc⟩

/-- A self-loop gives a nonzero element in `Quiver.cycleSpace V`. -/
theorem cycleSpace_ne_bot_of_loop {a : V} (e : a ⟶ a) : cycleSpace V ≠ ⊥ :=
  fun h ↦ (isEmpty_hom_self_of_cycleSpace_eq_bot h a).false e

/-- Parallel arrows give a nonzero element in `Quiver.cycleSpace V`. -/
theorem cycleSpace_ne_bot_of_ne_hom {a b : V} {e₁ e₂ : a ⟶ b} (hne : e₁ ≠ e₂) :
    cycleSpace V ≠ ⊥ := fun h ↦ hne ((isThin_of_cycleSpace_eq_bot h a b).elim e₁ e₂)

/-- An antiparallel pair of arrows gives a nonzero element in `Quiver.cycleSpace V`. -/
theorem cycleSpace_ne_bot_of_antiparallel {a b : V} (e₁ : a ⟶ b) (e₂ : b ⟶ a) :
    cycleSpace V ≠ ⊥ := fun h ↦
  Sum.inl_ne_inr ((subsingleton_hom_sum_of_cycleSpace_eq_bot h a b).elim (.inl e₁) (.inr e₂))

/-- A cycle in the underlying simple graph gives a nonzero element in `Quiver.cycleSpace V`. -/
theorem cycleSpace_ne_bot_of_isCycle {v : V} {c : (TauCeti.Quiver.underlyingGraph V).Walk v v}
    (hc : c.IsCycle) : cycleSpace V ≠ ⊥ :=
  fun h ↦ isAcyclic_underlyingGraph_of_cycleSpace_eq_bot h c hc

/-- If `Quiver.cycleSpace V = ⊥`, then `Module.rank ℤ (Quiver.cycleSpace V) = 0`. -/
theorem rank_cycleSpace_eq_zero_of_eq_bot (h : cycleSpace V = ⊥) :
    Module.rank ℤ (cycleSpace V) = 0 := by rw [h, rank_subsingleton']

/-- If `Quiver.cycleSpace V = ⊥`, then `Module.finrank ℤ (Quiver.cycleSpace V) = 0`. -/
theorem finrank_cycleSpace_eq_zero_of_eq_bot (h : cycleSpace V = ⊥) :
    Module.finrank ℤ (cycleSpace V) = 0 := by rw [h]; exact Module.finrank_zero_of_subsingleton

/-- A quiver with connected underlying graph and vanishing cycle space is a pseudotree. -/
theorem isPseudotree_of_cycleSpace_eq_bot (hconn : (TauCeti.Quiver.underlyingGraph V).Connected)
    (h : cycleSpace V = ⊥) : IsPseudotree V :=
  ⟨hconn, by rw [rank_cycleSpace_eq_zero_of_eq_bot h]; exact zero_le_one⟩

/-- A thin, directedly acyclic quiver whose underlying graph is a tree is a pseudotree. -/
theorem isPseudotree_of_isTree (htree : (TauCeti.Quiver.underlyingGraph V).IsTree)
    (hthin : IsThin V) (hacyc : TauCeti.Quiver.IsAcyclic V) : IsPseudotree V :=
  isPseudotree_of_cycleSpace_eq_bot htree.connected
    (cycleSpace_eq_bot_iff.mpr ⟨htree.isAcyclic, hthin, hacyc⟩)

end PseudotreeAndVanishing

end Quiver

/-! ### 6. Nontrivial quiver and prefunctor witnesses -/

namespace Quiver

section Witnesses

private lemma finrank_cycleSpace_eq_one {V : Type u} [Quiver.{v} V] (z₀ : Total V →₀ ℤ)
    (hz₀ : z₀ ∈ cycleSpace V) (hne : z₀ ≠ 0) (hspan : ∀ z ∈ cycleSpace V, ∃ c : ℤ, c • z₀ = z) :
    Module.finrank ℤ (cycleSpace V) = 1 := by
  let b : Module.Basis Unit ℤ (cycleSpace V) :=
    Module.Basis.mk (v := fun _ : Unit ↦ (⟨z₀, hz₀⟩ : cycleSpace V))
      (linearIndependent_iff.mpr fun l hl ↦ Finsupp.ext fun () ↦ by
        have h0 : l () • z₀ = 0 := by
          simpa [Finsupp.linearCombination_unique] using congrArg Subtype.val hl
        exact (smul_eq_zero.mp h0).resolve_right hne)
      (fun ⟨z, hz⟩ _ ↦ by
        obtain ⟨c, hc⟩ := hspan z hz; rw [Set.range_const]
        exact Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext (by simpa using hc)⟩)
  simpa using Module.finrank_eq_card_basis b

private lemma connected_twoVert {V : Type} [Quiver V] (a b : V) (e : a ⟶ b) (hne : a ≠ b)
    (hab : ∀ x : V, x = a ∨ x = b) : (TauCeti.Quiver.underlyingGraph V).Connected := by
  have : Nonempty V := ⟨a⟩; have hadj := TauCeti.Quiver.underlyingGraph_adj_of_hom e hne
  exact ⟨fun x y ↦ by
    rcases hab x with rfl | rfl <;> rcases hab y with rfl | rfl
    exacts [.refl _, hadj.reachable, hadj.symm.reachable, .refl _]⟩

/-- Two-vertex directed edge quiver (`src ⟶ dst`). -/
inductive TwoVertexArrowQuiver : Type | src | dst deriving DecidableEq

/-- `TwoVertexArrowQuiver` is finite. -/
instance instFintypeTwoVertexArrowQuiver : Fintype TwoVertexArrowQuiver :=
  ⟨{.src, .dst}, fun x ↦ by cases x <;> simp⟩

/-- Quiver instance on `TwoVertexArrowQuiver` with a single arrow `src ⟶ dst`. -/
instance instQuiverTwoVertexArrowQuiver : Quiver.{0} TwoVertexArrowQuiver where
  Hom | .src, .dst => Unit | _, _ => PEmpty

/-- `TwoVertexArrowQuiver` has two vertices. -/
instance instNontrivialTwoVertexArrowQuiver : Nontrivial TwoVertexArrowQuiver :=
  ⟨⟨.src, .dst, by decide⟩⟩

/-- `TwoVertexArrowQuiver` is directedly acyclic. -/
theorem isAcyclic_twoVertexArrowQuiver : TauCeti.Quiver.IsAcyclic TwoVertexArrowQuiver :=
  TauCeti.Quiver.isAcyclic_def.mpr fun a p ↦ match p with
    | .nil => rfl
    | .cons (b := b) q e => match a, b with
      | .src, .src | .src, .dst | .dst, .dst => PEmpty.elim e
      | .dst, .src => match q with
        | .cons (b := c) _ f => match c with | .src | .dst => PEmpty.elim f

/-- `TwoVertexArrowQuiver` has vanishing cycle space, zero `finrank`, and is a pseudotree. -/
theorem twoVertexArrowQuiver_properties :
    cycleSpace TwoVertexArrowQuiver = ⊥ ∧ Module.finrank ℤ (cycleSpace TwoVertexArrowQuiver) = 0 ∧
      IsPseudotree TwoVertexArrowQuiver := by
  have hbot : cycleSpace TwoVertexArrowQuiver = ⊥ := cycleSpace_eq_bot_of_isAcyclic
    (SimpleGraph.IsAcyclic.of_card_le_two (by rw [ENat.card_eq_coe_fintype_card]; decide))
    (fun a b ↦ ⟨fun x y ↦ by cases a <;> cases b <;> first | exact PEmpty.elim x | rfl⟩)
    isAcyclic_twoVertexArrowQuiver
  have hconn := connected_twoVert TwoVertexArrowQuiver.src .dst () (by decide)
    fun x ↦ by cases x <;> simp
  exact ⟨hbot, finrank_cycleSpace_eq_zero_of_eq_bot hbot,
    isPseudotree_of_cycleSpace_eq_bot hconn hbot⟩

/-- Two-vertex antiparallel 2-cycle quiver (`v0 ⟶ v1` and `v1 ⟶ v0`). -/
inductive TwoCycleQuiver : Type | v0 | v1 deriving DecidableEq

/-- `TwoCycleQuiver` is finite. -/
instance instFintypeTwoCycleQuiver : Fintype TwoCycleQuiver :=
  ⟨{.v0, .v1}, fun x ↦ by cases x <;> simp⟩

/-- Quiver instance on `TwoCycleQuiver` with arrows `v0 ⟶ v1` and `v1 ⟶ v0`. -/
instance instQuiverTwoCycleQuiver : Quiver.{0} TwoCycleQuiver where Hom a b := PLift (a ≠ b)

/-- `TwoCycleQuiver` has two vertices. -/
instance instNontrivialTwoCycleQuiver : Nontrivial TwoCycleQuiver := ⟨⟨.v0, .v1, by decide⟩⟩

/-- `Total TwoCycleQuiver` is finite. -/
instance instFiniteTotalTwoCycleQuiver : Finite (Total TwoCycleQuiver) :=
  Finite.of_injective (fun e : Total TwoCycleQuiver ↦ (e.left, e.right))
    fun ⟨_, _, ⟨_⟩⟩ ⟨_, _, ⟨_⟩⟩ h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl

/-- `TwoCycleQuiver` has an acyclic underlying simple graph, is thin, and has no self-loops,
yet its integral cycle space is nonzero of rank `1`. -/
theorem twoCycleQuiver_properties :
    (TauCeti.Quiver.underlyingGraph TwoCycleQuiver).IsAcyclic ∧ IsThin TwoCycleQuiver ∧
      (∀ a : TwoCycleQuiver, IsEmpty (a ⟶ a)) ∧ cycleSpace TwoCycleQuiver ≠ ⊥ ∧
      Module.finrank ℤ (cycleSpace TwoCycleQuiver) = 1 ∧ IsPseudotree TwoCycleQuiver := by
  classical
  let e₁ : Total TwoCycleQuiver := ⟨.v0, .v1, ⟨by decide⟩⟩
  let e₂ : Total TwoCycleQuiver := ⟨.v1, .v0, ⟨by decide⟩⟩
  let z₀ : Total TwoCycleQuiver →₀ ℤ := Finsupp.single e₁ 1 + Finsupp.single e₂ 1
  have hz₀_mem : z₀ ∈ cycleSpace TwoCycleQuiver := by
    rw [mem_cycleSpace_iff, map_add, boundaryMap_single, boundaryMap_single]; abel
  have he12 : e₁ ≠ e₂ := fun h ↦ by cases congrArg Total.left h
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ by
    have hv := congrArg (fun t : Total TwoCycleQuiver →₀ ℤ ↦ t e₁) h; simp [z₀, e₁, e₂] at hv
  have hfinrank : Module.finrank ℤ (cycleSpace TwoCycleQuiver) = 1 := by
    refine finrank_cycleSpace_eq_one z₀ hz₀_mem hz₀_ne fun z hz ↦ ⟨z e₁, ?_⟩
    have hv1 := congrArg (fun t : TwoCycleQuiver →₀ ℤ ↦ t .v1) (mem_cycleSpace_iff.mp hz)
    have hsupp : z.support ⊆ {e₁, e₂} := fun ⟨a, b, ⟨hab⟩⟩ _ ↦ by
      cases a <;> cases b <;> first | exact absurd rfl hab | simp [e₁, e₂]
    rw [boundaryMap_apply_vertex, zero_apply, Finsupp.sum_of_support_subset _ hsupp
      _ (fun _ _ ↦ by simp), Finset.sum_pair he12] at hv1
    have heq : z e₁ = z e₂ := add_neg_eq_zero.mp (by simpa [e₁, e₂] using hv1)
    ext ⟨a, b, ⟨hab⟩⟩; cases a <;> cases b <;> first | exact absurd rfl hab | simp [z₀, e₁, e₂, heq]
  have hconn := connected_twoVert TwoCycleQuiver.v0 .v1 e₁.hom (by decide)
    fun x ↦ by cases x <;> simp
  refine ⟨SimpleGraph.IsAcyclic.of_card_le_two (by rw [ENat.card_eq_coe_fintype_card]; decide),
    fun _ _ ↦ ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩, fun _ ↦ ⟨fun ⟨h⟩ ↦ h rfl⟩,
    cycleSpace_ne_bot_of_antiparallel e₁.hom e₂.hom, hfinrank,
    isPseudotree_iff_finrank_le_one.mpr ⟨hconn, hfinrank.le⟩⟩

/-- Three-vertex directed triangle quiver (`v0 ⟶ v1 ⟶ v2 ⟶ v0`). -/
inductive TriangleQuiver : Type | v0 | v1 | v2 deriving DecidableEq

/-- `TriangleQuiver` is finite. -/
instance instFintypeTriangleQuiver : Fintype TriangleQuiver :=
  ⟨{.v0, .v1, .v2}, fun x ↦ by cases x <;> simp⟩

/-- Cyclic successor on `TriangleQuiver`. -/
def TriangleQuiver.next : TriangleQuiver → TriangleQuiver | .v0 => .v1 | .v1 => .v2 | .v2 => .v0

/-- Quiver instance on `TriangleQuiver` with arrows `i ⟶ i.next`. -/
instance instQuiverTriangleQuiver : Quiver.{0} TriangleQuiver where Hom i j := PLift (j = i.next)

/-- `TriangleQuiver` has three vertices. -/
instance instNontrivialTriangleQuiver : Nontrivial TriangleQuiver := ⟨⟨.v0, .v1, by decide⟩⟩

/-- `Total TriangleQuiver` is finite. -/
instance instFiniteTotalTriangleQuiver : Finite (Total TriangleQuiver) :=
  Finite.of_injective (fun e : Total TriangleQuiver ↦ (e.left, e.right))
    fun ⟨_, _, ⟨_⟩⟩ ⟨_, _, ⟨_⟩⟩ h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl

/-- `TriangleQuiver` is not directedly acyclic, has nonzero rank-`1` cycle space, and is a
pseudotree. -/
theorem triangleQuiver_properties :
    ¬ TauCeti.Quiver.IsAcyclic TriangleQuiver ∧ cycleSpace TriangleQuiver ≠ ⊥ ∧
      Module.finrank ℤ (cycleSpace TriangleQuiver) = 1 ∧ IsPseudotree TriangleQuiver := by
  classical
  let e₀ : Total TriangleQuiver := ⟨.v0, .v1, ⟨rfl⟩⟩
  let e₁ : Total TriangleQuiver := ⟨.v1, .v2, ⟨rfl⟩⟩
  let e₂ : Total TriangleQuiver := ⟨.v2, .v0, ⟨rfl⟩⟩
  let p : Path (Symmetrify.of.obj TriangleQuiver.v0) (Symmetrify.of.obj TriangleQuiver.v0) :=
    ((Symmetrify.of.mapPath e₀.hom.toPath).comp (Symmetrify.of.mapPath e₁.hom.toPath)).comp
      (Symmetrify.of.mapPath e₂.hom.toPath)
  let z₀ : Total TriangleQuiver →₀ ℤ := symmPathChain p
  have hz₀_mem : z₀ ∈ cycleSpace TriangleQuiver := symmPathChain_mem_cycleSpace p
  have he01 : e₀ ≠ e₁ := fun h ↦ by cases congrArg Total.left h
  have he02 : e₀ ≠ e₂ := fun h ↦ by cases congrArg Total.left h
  have he12 : e₁ ≠ e₂ := fun h ↦ by cases congrArg Total.left h
  have hz₀_eq : z₀ = Finsupp.single e₀ 1 + Finsupp.single e₁ 1 + Finsupp.single e₂ 1 := by
    simp [z₀, p, e₀, e₁, e₂, -Symmetrify.of_map]
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ by
    have hv := congrArg (fun t : Total TriangleQuiver →₀ ℤ ↦ t e₀) h
    simp [hz₀_eq, e₀, e₁, e₂] at hv
  have hfinrank : Module.finrank ℤ (cycleSpace TriangleQuiver) = 1 := by
    refine finrank_cycleSpace_eq_one z₀ hz₀_mem hz₀_ne fun z hz ↦ ⟨z e₀, ?_⟩
    have hbd := mem_cycleSpace_iff.mp hz
    have hsupp : z.support ⊆ {e₀, e₁, e₂} := fun ⟨a, b, ⟨hab⟩⟩ _ ↦ by
      cases a <;> cases b <;> first | exact absurd hab (by decide) | simp [e₀, e₁, e₂]
    have hv1 := congrArg (fun t : TriangleQuiver →₀ ℤ ↦ t .v1) hbd
    have hv2 := congrArg (fun t : TriangleQuiver →₀ ℤ ↦ t .v2) hbd
    rw [boundaryMap_apply_vertex, zero_apply, Finsupp.sum_of_support_subset _ hsupp
      _ (fun _ _ ↦ by simp), Finset.sum_insert (by simp [he01, he02]),
      Finset.sum_pair he12] at hv1 hv2
    have h01 : z e₀ = z e₁ := add_neg_eq_zero.mp (by simpa [e₀, e₁, e₂] using hv1)
    have h12 : z e₁ = z e₂ := add_neg_eq_zero.mp (by simpa [e₀, e₁, e₂] using hv2)
    ext ⟨a, b, ⟨hab⟩⟩; cases a <;> cases b <;> first
      | exact absurd hab (by decide)
      | simp [hz₀_eq, e₀, e₁, e₂, he01, he01.symm, he02, he02.symm, he12, he12.symm, h01, h12]
  have h01 := TauCeti.Quiver.underlyingGraph_adj_of_hom e₀.hom (by decide)
  have h12 := TauCeti.Quiver.underlyingGraph_adj_of_hom e₁.hom (by decide)
  have hconn : (TauCeti.Quiver.underlyingGraph TriangleQuiver).Connected := ⟨fun a b ↦ by
    cases a <;> cases b
    exacts [.refl _, h01.reachable, h01.reachable.trans h12.reachable, h01.symm.reachable, .refl _,
      h12.reachable, (h01.reachable.trans h12.reachable).symm, h12.symm.reachable, .refl _]⟩
  have hnot_acyc : ¬ TauCeti.Quiver.IsAcyclic TriangleQuiver := fun h ↦ by
    simpa using h.length_eq_zero ((e₀.hom.toPath.cons e₁.hom).cons e₂.hom)
  refine ⟨hnot_acyc, fun hbot ↦ hz₀_ne (by rw [hbot, Submodule.mem_bot] at hz₀_mem; exact hz₀_mem),
    hfinrank, isPseudotree_iff_finrank_le_one.mpr ⟨hconn, hfinrank.le⟩⟩

/-- Two-vertex quiver with three parallel arrows `src ⟶ dst`. -/
inductive TripleArrowQuiver : Type | src | dst deriving DecidableEq

/-- `TripleArrowQuiver` is finite. -/
instance instFintypeTripleArrowQuiver : Fintype TripleArrowQuiver :=
  ⟨{.src, .dst}, fun x ↦ by cases x <;> simp⟩

/-- Quiver instance on `TripleArrowQuiver` with `Fin 3` arrows `src ⟶ dst`. -/
instance instQuiverTripleArrowQuiver : Quiver.{0} TripleArrowQuiver where
  Hom | .src, .dst => Fin 3 | _, _ => PEmpty

/-- `TripleArrowQuiver` has two vertices. -/
instance instNontrivialTripleArrowQuiver : Nontrivial TripleArrowQuiver := ⟨⟨.src, .dst, by decide⟩⟩

/-- `TripleArrowQuiver` is connected but not a pseudotree (`2 ≤ Module.rank ℤ (cycleSpace)`). -/
theorem tripleArrowQuiver_not_isPseudotree :
    (TauCeti.Quiver.underlyingGraph TripleArrowQuiver).Connected ∧
      (2 : Cardinal) ≤ Module.rank ℤ (cycleSpace TripleArrowQuiver) ∧
      ¬ IsPseudotree TripleArrowQuiver := by
  have hconn := connected_twoVert TripleArrowQuiver.src .dst (0 : Fin 3) (by decide)
    fun x ↦ by cases x <;> simp
  let e₀ : Total TripleArrowQuiver := ⟨.src, .dst, (0 : Fin 3)⟩
  let e₁ : Total TripleArrowQuiver := ⟨.src, .dst, (1 : Fin 3)⟩
  let e₂ : Total TripleArrowQuiver := ⟨.src, .dst, (2 : Fin 3)⟩
  have hz₀ : Finsupp.single e₁ 1 - Finsupp.single e₀ 1 ∈ cycleSpace TripleArrowQuiver := by
    rw [mem_cycleSpace_iff, map_sub, boundaryMap_single, boundaryMap_single]; simp [e₀, e₁]
  have hz₁ : Finsupp.single e₂ 1 - Finsupp.single e₀ 1 ∈ cycleSpace TripleArrowQuiver := by
    rw [mem_cycleSpace_iff, map_sub, boundaryMap_single, boundaryMap_single]; simp [e₀, e₂]
  have he01 : e₀ ≠ e₁ := fun h ↦ by cases eq_of_heq (Total.mk.inj h).2.2
  have he02 : e₀ ≠ e₂ := fun h ↦ by cases eq_of_heq (Total.mk.inj h).2.2
  have he12 : e₁ ≠ e₂ := fun h ↦ by cases eq_of_heq (Total.mk.inj h).2.2
  have hli : LinearIndependent ℤ (![⟨_, hz₀⟩, ⟨_, hz₁⟩] : Fin 2 → cycleSpace _) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 := congrArg (fun t : Total TripleArrowQuiver →₀ ℤ ↦ t e₁) (congrArg Subtype.val hc)
    have h1 := congrArg (fun t : Total TripleArrowQuiver →₀ ℤ ↦ t e₂) (congrArg Subtype.val hc)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Submodule.coe_add, Submodule.coe_smul, add_apply,
      smul_apply, smul_eq_mul, sub_apply, ZeroMemClass.coe_zero,
      zero_apply] at h0 h1
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne he01.symm,
      Finsupp.single_eq_of_ne he12] at h0
    rw [Finsupp.single_eq_of_ne he12.symm, Finsupp.single_eq_of_ne he02.symm,
      Finsupp.single_eq_same] at h1
    simp only [sub_zero, mul_one, mul_zero, add_zero, zero_add] at h0 h1; fin_cases i <;> assumption
  have hrank : (2 : Cardinal) ≤ Module.rank ℤ (cycleSpace TripleArrowQuiver) := by
    simpa using hli.cardinal_le_rank
  exact ⟨hconn, hrank, fun h ↦ by have := hrank.trans h.rank_cycleSpace_le_one; norm_num at this⟩

end Witnesses
end Quiver

namespace Prefunctor
section Witnesses

/-- Embedding of `TwoVertexArrowQuiver` into `TriangleQuiver` sending `src ↦ v0` and `dst ↦ v1`. -/
def twoVertexToTriangle : Quiver.TwoVertexArrowQuiver ⥤q Quiver.TriangleQuiver where
  obj | .src => .v0 | .dst => .v1
  map {a b} e := match a, b, e with | .src, .dst, () => ⟨rfl⟩

/-- `twoVertexToTriangle` is a quiver winding that is not a quiver covering. -/
theorem isWinding_and_not_isCovering_twoVertexToTriangle :
    twoVertexToTriangle.IsWinding ∧ ¬ twoVertexToTriangle.IsCovering := by
  refine ⟨⟨fun u ⟨b₁, e₁⟩ ⟨b₂, e₂⟩ _ ↦ ?_, fun v ⟨a₁, e₁⟩ ⟨a₂, e₂⟩ _ ↦ ?_⟩, fun hcov ↦ ?_⟩
  · cases u <;> cases b₁ <;> cases b₂ <;> first | exact PEmpty.elim e₁ | exact PEmpty.elim e₂ | rfl
  · cases v <;> cases a₁ <;> cases a₂ <;> first | exact PEmpty.elim e₁ | exact PEmpty.elim e₂ | rfl
  · obtain ⟨⟨b, eb⟩, _⟩ := (hcov.star_bijective Quiver.TwoVertexArrowQuiver.dst).surjective
      ⟨Quiver.TriangleQuiver.v2, (⟨rfl⟩ : Quiver.TriangleQuiver.v1 ⟶ .v2)⟩
    cases b <;> exact PEmpty.elim eb

/-- Collapse prefunctor from `TripleArrowQuiver` to `TwoVertexArrowQuiver`. -/
def tripleToTwoVertexArrow : Quiver.TripleArrowQuiver ⥤q Quiver.TwoVertexArrowQuiver where
  obj | .src => .src | .dst => .dst
  map {a b} e := match a, b, e with | .src, .dst, _ => ()

/-- `tripleToTwoVertexArrow` is not a quiver winding. -/
theorem not_isWinding_tripleToTwoVertexArrow : ¬ tripleToTwoVertexArrow.IsWinding := fun hw ↦ by
  cases hw.map_injective (u := Quiver.TripleArrowQuiver.src)
    (v := Quiver.TripleArrowQuiver.dst) (a₁ := (0 : Fin 3)) (a₂ := (1 : Fin 3)) rfl

end Witnesses
end Prefunctor
