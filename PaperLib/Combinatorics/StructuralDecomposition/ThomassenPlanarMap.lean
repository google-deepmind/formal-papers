module

public import PaperLib.Combinatorics.RibbonGraph.Contraction
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Dart.Basic
public import TauCeti.Combinatorics.SimpleGraph.Dart.Matrix

import TauCeti.GroupTheory.Perm.Splice
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Combinatorial Planar Maps, Facial Simplicity, and Vertex Deletion

Develops combinatorial genus-zero maps (`SimpleGraph.PlanarMap`) on simple graphs via vertex
rotations and Euler's dart formula `V - E + F = 2`, together with:

1. **Permutation and Euler-characteristic algebra**: `SimpleGraph.dartSymmPerm`, orbit-count and
   `dartEulerChar` additivity over `Equiv.Perm.sumCongr` and invariant subtype partitions, and
   pretransitivity of subgroup restrictions onto orbits.
2. **Combinatorial planar maps (`SimpleGraph.PlanarMap`)**: rotation permutation `rot`, forward
   face-walk permutation `facePerm := rot * dartSymmPerm`, isomorphism transport `PlanarMap.ofIso`,
   and the concrete base case `SimpleGraph.planarMap_completeGraph_fin4` on $K_4$.
3. **Vertex-connectivity bridges and facial cycle simplicity**: finite characterizations of
   `IsVertexConnected 2` and `IsVertexConnected 3`, and the pure-algebraic proof that in any
   $2$-connected planar map every face visits each vertex at most once
   (`SimpleGraph.PlanarMap.eq_of_sameFace_of_fst_eq`).
4. **Vertex deletion (`SimpleGraph.PlanarMap.deleteVertex`)**: deleting a vertex from a
   $2$-connected planar map merges its incident faces into a single boundary face while preserving
   all non-incident faces identically and keeping `dartEulerChar = 2`.

## Main declarations

* `SimpleGraph.dartSymmPerm`, `SimpleGraph.orbitCount_sumCongr`,
  `SimpleGraph.dartEulerChar_sumCongr`, `SimpleGraph.dartEulerChar_subtypePerm_add`
* `SimpleGraph.PlanarMap`, `SimpleGraph.PlanarMap.facePerm`, `SimpleGraph.PlanarMap.SameFace`,
  `SimpleGraph.PlanarMap.ofIso`, `SimpleGraph.planarMap_completeGraph_fin4`
* `SimpleGraph.PlanarMap.eq_of_sameFace_of_fst_eq`
* `SimpleGraph.PlanarMap.deleteVertex`,
  `SimpleGraph.PlanarMap.deleteVertex_sameFace_of_not_incident`,
  `SimpleGraph.PlanarMap.deleteVertex_mem_merged_iff`
-/

@[expose] public section

open Equiv Equiv.Perm

namespace SimpleGraph

section PermEulerHelpers

variable {A B X : Type*}

/-- The dart-reversal involution `d ↦ d.symm` on `G.Dart`. -/
def dartSymmPerm {V : Type*} (G : SimpleGraph V) : Perm G.Dart where
  toFun := Dart.symm
  invFun := Dart.symm
  left_inv := Dart.symm_symm
  right_inv := Dart.symm_symm

@[simp]
theorem dartSymmPerm_apply {V : Type*} (G : SimpleGraph V) (d : G.Dart) :
    G.dartSymmPerm d = d.symm := rfl

private theorem finite_dart {V : Type*} [Finite V] (G : SimpleGraph V) : Finite G.Dart :=
  Finite.of_injective (fun d : G.Dart ↦ d.toProd) (fun _ _ h ↦ by apply Dart.ext; exact h)

theorem involutive_dartSymmPerm {V : Type*} (G : SimpleGraph V) :
    Function.Involutive G.dartSymmPerm :=
  Dart.symm_symm

theorem dartSymmPerm_ne_self {V : Type*} (G : SimpleGraph V) (d : G.Dart) :
    G.dartSymmPerm d ≠ d := by
  intro h
  have hfst : d.snd = d.fst := congrArg (fun x : G.Dart ↦ x.fst) h
  exact d.adj.ne hfst.symm

theorem isPerfectMatching_dartSymmPerm {V : Type*} (G : SimpleGraph V) :
    TauCeti.IsPerfectMatching G.dartSymmPerm :=
  TauCeti.isPerfectMatching_iff.mpr ⟨G.involutive_dartSymmPerm, G.dartSymmPerm_ne_self⟩

theorem sumCongr_zpow (σ₁ : Perm A) (σ₂ : Perm B) (k : ℤ) :
    (σ₁.sumCongr σ₂) ^ k = (σ₁ ^ k).sumCongr (σ₂ ^ k) :=
  Equiv.Perm.sumCongr_zpow σ₁ σ₂ k

theorem sameCycle_sumCongr_inl {σ₁ : Perm A} {σ₂ : Perm B} {a₁ a₂ : A} :
    (σ₁.sumCongr σ₂).SameCycle (Sum.inl a₁) (Sum.inl a₂) ↔ σ₁.SameCycle a₁ a₂ :=
  Equiv.Perm.sameCycle_sumCongr_inl

theorem sameCycle_sumCongr_inr {σ₁ : Perm A} {σ₂ : Perm B} {b₁ b₂ : B} :
    (σ₁.sumCongr σ₂).SameCycle (Sum.inr b₁) (Sum.inr b₂) ↔ σ₂.SameCycle b₁ b₂ :=
  Equiv.Perm.sameCycle_sumCongr_inr

theorem not_sameCycle_sumCongr_inl_inr (σ₁ : Perm A) (σ₂ : Perm B) (a : A) (b : B) :
    ¬ (σ₁.sumCongr σ₂).SameCycle (Sum.inl a) (Sum.inr b) :=
  Equiv.Perm.not_sameCycle_sumCongr_inl_inr σ₁ σ₂ a b

/-- Orbit count is additive under disjoint sums of permutations `Equiv.Perm.sumCongr`. -/
theorem orbitCount_sumCongr [Finite A] [Finite B] (σ₁ : Perm A) (σ₂ : Perm B) :
    TauCeti.orbitCount (σ₁.sumCongr σ₂) = TauCeti.orbitCount σ₁ + TauCeti.orbitCount σ₂ :=
  Equiv.Perm.orbitCount_sumCongr σ₁ σ₂

/-- `dartEulerChar` is additive under `Equiv.Perm.sumCongr`. -/
theorem dartEulerChar_sumCongr [Fintype A] [Fintype B] (ρ₁ α₁ : Perm A) (ρ₂ α₂ : Perm B) :
    TauCeti.dartEulerChar (ρ₁.sumCongr ρ₂) (α₁.sumCongr α₂) =
      TauCeti.dartEulerChar ρ₁ α₁ + TauCeti.dartEulerChar ρ₂ α₂ := by
  have hmul : (α₁.sumCongr α₂) * (ρ₁.sumCongr ρ₂) = (α₁ * ρ₁).sumCongr (α₂ * ρ₂) :=
    Equiv.ext fun x ↦ by cases x <;> rfl
  rw [TauCeti.dartEulerChar_eq_sum_sub_card, TauCeti.dartEulerChar_eq_sum_sub_card,
    TauCeti.dartEulerChar_eq_sum_sub_card, hmul, Equiv.Perm.orbitCount_sumCongr,
    Equiv.Perm.orbitCount_sumCongr, Equiv.Perm.orbitCount_sumCongr, Fintype.card_sum]
  omega

/-- `dartEulerChar` splits additively across any `(ρ, α)`-invariant predicate `P`. -/
theorem dartEulerChar_subtypePerm_add [Fintype X] (ρ α : Perm X) (P : X → Prop) [DecidablePred P]
    (hρ : ∀ x, P (ρ x) ↔ P x) (hα : ∀ x, P (α x) ↔ P x) :
    TauCeti.dartEulerChar (ρ.subtypePerm hρ) (α.subtypePerm hα) +
        TauCeti.dartEulerChar (ρ.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hρ x))
          (α.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hα x)) =
      TauCeti.dartEulerChar ρ α := by
  let e : {x // P x} ⊕ {x // ¬ P x} ≃ X := Equiv.sumCompl P
  have hρ_eq : e.permCongr ((ρ.subtypePerm hρ).sumCongr
      (ρ.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hρ x))) = ρ := by
    apply Equiv.ext; intro x
    by_cases hx : P x
    · simp [e, Equiv.sumCompl_symm_apply_of_pos hx]
    · simp [e, Equiv.sumCompl_symm_apply_of_neg hx]
  have hα_eq : e.permCongr ((α.subtypePerm hα).sumCongr
      (α.subtypePerm (p := fun x ↦ ¬ P x) fun x ↦ not_congr (hα x))) = α := by
    apply Equiv.ext; intro x
    by_cases hx : P x
    · simp [e, Equiv.sumCompl_symm_apply_of_pos hx]
    · simp [e, Equiv.sumCompl_symm_apply_of_neg hx]
  rw [← dartEulerChar_sumCongr, ← TauCeti.dartEulerChar_permCongr e, hρ_eq, hα_eq]

/-- Equivalent `dartEulerChar` formula using the forward product `ρ * α`. -/
theorem dartEulerChar_eq_mul_right [Fintype X] (ρ α : Perm X) :
    TauCeti.dartEulerChar ρ α =
      (TauCeti.orbitCount ρ : ℤ) - TauCeti.involutionEdgeCount α + TauCeti.orbitCount (ρ * α) := by
  rw [TauCeti.dartEulerChar_def, TauCeti.orbitCount_mul_comm α ρ]

/-- Equivalent three-orbit `dartEulerChar` formula using `ρ * α`. -/
theorem dartEulerChar_eq_sum_sub_card_mul_right [Fintype X] (ρ α : Perm X) :
    TauCeti.dartEulerChar ρ α =
      (TauCeti.orbitCount ρ : ℤ) + TauCeti.orbitCount α + TauCeti.orbitCount (ρ * α) -
        Fintype.card X := by
  rw [TauCeti.dartEulerChar_eq_sum_sub_card, TauCeti.orbitCount_mul_comm α ρ]

/-- Restricting `(ρ, α)` to a single orbit of `Subgroup.closure {ρ, α}` yields a pretransitive
action of the restricted closure. -/
theorem isPretransitive_closure_subtypePerm_orbit (ρ α : Perm X) (x₀ : X) :
    let H := Subgroup.closure ({ρ, α} : Set (Perm X))
    let P : X → Prop := fun x ↦ x ∈ MulAction.orbit H x₀
    have hρ : ∀ x, P (ρ x) ↔ P x := fun x ↦ by
      change ρ x ∈ MulAction.orbit H x₀ ↔ x ∈ MulAction.orbit H x₀
      constructor
      · rintro ⟨⟨g, hg⟩, hgx⟩
        have hgx' : g x₀ = ρ x := hgx
        refine ⟨⟨ρ⁻¹ * g, mul_mem (inv_mem (Subgroup.subset_closure (by simp))) hg⟩, ?_⟩
        change (ρ⁻¹ * g) x₀ = x
        rw [Perm.mul_apply, hgx']; simp
      · rintro ⟨⟨g, hg⟩, hgx⟩
        have hgx' : g x₀ = x := hgx
        refine ⟨⟨ρ * g, mul_mem (Subgroup.subset_closure (by simp)) hg⟩, ?_⟩
        change (ρ * g) x₀ = ρ x
        rw [Perm.mul_apply, hgx']
    have hα : ∀ x, P (α x) ↔ P x := fun x ↦ by
      change α x ∈ MulAction.orbit H x₀ ↔ x ∈ MulAction.orbit H x₀
      constructor
      · rintro ⟨⟨g, hg⟩, hgx⟩
        have hgx' : g x₀ = α x := hgx
        refine ⟨⟨α⁻¹ * g, mul_mem (inv_mem (Subgroup.subset_closure (by simp))) hg⟩, ?_⟩
        change (α⁻¹ * g) x₀ = x
        rw [Perm.mul_apply, hgx']; simp
      · rintro ⟨⟨g, hg⟩, hgx⟩
        have hgx' : g x₀ = x := hgx
        refine ⟨⟨α * g, mul_mem (Subgroup.subset_closure (by simp)) hg⟩, ?_⟩
        change (α * g) x₀ = α x
        rw [Perm.mul_apply, hgx']
    MulAction.IsPretransitive
      (Subgroup.closure ({ρ.subtypePerm hρ, α.subtypePerm hα} : Set (Perm {x // P x})))
      {x // P x} := by
  intro H P hρ hα
  let K := Subgroup.closure ({ρ.subtypePerm hρ, α.subtypePerm hα} : Set (Perm {x // P x}))
  have hmem_inv : ∀ g ∈ H, ∀ x, P (g x) ↔ P x := fun g hg x ↦ by
    constructor
    · rintro ⟨⟨k, hk⟩, hkx⟩
      have hkx' : k x₀ = g x := hkx
      refine ⟨⟨g⁻¹ * k, mul_mem (inv_mem hg) hk⟩, ?_⟩
      change (g⁻¹ * k) x₀ = x
      rw [Perm.mul_apply, hkx']; simp
    · rintro ⟨⟨k, hk⟩, hkx⟩
      have hkx' : k x₀ = x := hkx
      refine ⟨⟨g * k, mul_mem hg hk⟩, ?_⟩
      change (g * k) x₀ = g x
      rw [Perm.mul_apply, hkx']
  have hlift : ∀ g (hg : g ∈ H), g.subtypePerm (hmem_inv g hg) ∈ K := by
    intro g hg
    refine Subgroup.closure_induction (p := fun g hg ↦ g.subtypePerm (hmem_inv g hg) ∈ K)
      ?_ ?_ ?_ ?_ hg
    · intro g hgen
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgen
      rcases hgen with rfl | rfl
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    · convert K.one_mem; apply Equiv.ext; intro y; rfl
    · intro g₁ g₂ hg₁ hg₂ ih₁ ih₂
      convert K.mul_mem ih₁ ih₂; apply Equiv.ext; intro y; rfl
    · intro g hg ih
      convert K.inv_mem ih; apply Equiv.ext; intro y; rfl
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  rcases ha with ⟨⟨g₁, hg₁⟩, rfl⟩
  rcases hb with ⟨⟨g₂, hg₂⟩, rfl⟩
  have hg : g₂ * g₁⁻¹ ∈ H := mul_mem hg₂ (inv_mem hg₁)
  refine ⟨⟨(g₂ * g₁⁻¹).subtypePerm (hmem_inv _ hg), hlift _ hg⟩, ?_⟩
  apply Subtype.ext
  change (g₂ * g₁⁻¹) (g₁ x₀) = g₂ x₀
  simp

end PermEulerHelpers

section PlanarMapCore

variable {V W : Type*}

/-- A combinatorial genus-zero (spherical/planar) map on a simple graph `G`: a vertex-rotation
permutation `rot` of `G.Dart` preserving dart tails, transitive on each vertex's outgoing darts,
and satisfying Euler's dart formula `V - E + F = 2`. -/
structure PlanarMap (G : SimpleGraph V) where
  /-- Cyclic vertex-rotation permutation on `G.Dart`. -/
  rot : Perm G.Dart
  rot_fst : ∀ d : G.Dart, (rot d).fst = d.fst
  sameCycle_of_fst_eq : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂
  euler_eq_two :
    (TauCeti.orbitCount rot : ℤ) + TauCeti.orbitCount G.dartSymmPerm +
      TauCeti.orbitCount (G.dartSymmPerm * rot) = (Nat.card G.Dart : ℤ) + 2

namespace PlanarMap

/-- The forward face-walk permutation `rot * dartSymmPerm`: maps a dart `(u → v)` to the next
dart `(v → w)` along the same face boundary. -/
def facePerm {G : SimpleGraph V} (M : PlanarMap G) : Perm G.Dart :=
  M.rot * G.dartSymmPerm

theorem facePerm_def {G : SimpleGraph V} (M : PlanarMap G) :
    M.facePerm = M.rot * G.dartSymmPerm := rfl

theorem finite_dart [Finite V] {G : SimpleGraph V} (_ : PlanarMap G) : Finite G.Dart :=
  SimpleGraph.finite_dart G

/-- Two darts belong to the same face of `M` when they lie in the same cycle of `M.facePerm`. -/
def SameFace {G : SimpleGraph V} (M : PlanarMap G) (d₁ d₂ : G.Dart) : Prop :=
  M.facePerm.SameCycle d₁ d₂

@[simp]
theorem facePerm_apply {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart) :
    M.facePerm d = M.rot d.symm := rfl

theorem facePerm_fst {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart) :
    (M.facePerm d).fst = d.snd := by
  rw [facePerm_apply, M.rot_fst]
  rfl

theorem sameFace_refl {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart) :
    M.SameFace d d :=
  SameCycle.refl M.facePerm d

theorem sameFace_symm {G : SimpleGraph V} (M : PlanarMap G) {d₁ d₂ : G.Dart}
    (h : M.SameFace d₁ d₂) : M.SameFace d₂ d₁ :=
  h.symm

theorem sameFace_trans {G : SimpleGraph V} (M : PlanarMap G) {d₁ d₂ d₃ : G.Dart}
    (h₁ : M.SameFace d₁ d₂) (h₂ : M.SameFace d₂ d₃) : M.SameFace d₁ d₃ :=
  h₁.trans h₂

theorem dartEulerChar_eq_two {G : SimpleGraph V} [Fintype G.Dart] (M : PlanarMap G) :
    TauCeti.dartEulerChar M.rot G.dartSymmPerm = 2 := by
  rw [TauCeti.dartEulerChar_eq_sum_sub_card, ← Nat.card_eq_fintype_card]
  have h := M.euler_eq_two
  omega

/-- Construct a `PlanarMap G` from `TauCeti.dartEulerChar rot G.dartSymmPerm = 2`. -/
def ofDartEulerChar {G : SimpleGraph V} [Fintype G.Dart]
    (rot : Perm G.Dart)
    (rot_fst : ∀ d : G.Dart, (rot d).fst = d.fst)
    (sameCycle_of_fst_eq : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂)
    (heuler : TauCeti.dartEulerChar rot G.dartSymmPerm = 2) : PlanarMap G where
  rot := rot
  rot_fst := rot_fst
  sameCycle_of_fst_eq := sameCycle_of_fst_eq
  euler_eq_two := by
    rw [TauCeti.dartEulerChar_eq_sum_sub_card, ← Nat.card_eq_fintype_card] at heuler
    omega

/-- In a planar map on a graph without isolated vertices, the number of `rot`-orbits equals the
number of vertices. -/
theorem orbitCount_rot_eq_card {G : SimpleGraph V} [Fintype V]
    (M : PlanarMap G) (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    TauCeti.orbitCount M.rot = Fintype.card V := by
  have hfst_zpow : ∀ (k : ℤ) (d : G.Dart), ((M.rot ^ k) d).fst = d.fst := by
    intro k
    refine Int.induction_on k (fun d ↦ by simp) ?_ ?_
    · intro n ih d
      rw [zpow_add_one, Perm.mul_apply, ih, M.rot_fst]
    · intro n ih d
      rw [zpow_sub_one, Perm.mul_apply, ih]
      simpa using (M.rot_fst (M.rot⁻¹ d)).symm
  let φ : Quotient (SameCycle.setoid M.rot) → V :=
    Quotient.lift (fun d : G.Dart ↦ d.fst) fun d₁ d₂ ⟨k, hk⟩ ↦ by
      rw [← hk, hfst_zpow]
  have hinj : Function.Injective φ := by
    intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with | _ d₁ =>
    induction q₂ using Quotient.inductionOn with | _ d₂ =>
    exact Quotient.sound (M.sameCycle_of_fst_eq d₁ d₂ h)
  have hsurj : Function.Surjective φ := by
    intro v
    obtain ⟨w, hvw⟩ := hnoiso v
    exact ⟨Quotient.mk _ ⟨(v, w), hvw⟩, rfl⟩
  rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩),
    Nat.card_eq_fintype_card]

/-- Equivalence of dart types induced by a graph isomorphism `e : G ≃g H`. -/
def dartEquivOfIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.Dart ≃ H.Dart where
  toFun d := ⟨(e d.fst, e d.snd), e.map_rel_iff.mpr d.adj⟩
  invFun d := ⟨(e.symm d.fst, e.symm d.snd), e.symm.map_rel_iff.mpr d.adj⟩
  left_inv d := by
    cases d with | mk p h =>
    cases p
    simp
  right_inv d := by
    cases d with | mk p h =>
    cases p
    simp

@[simp]
theorem dartEquivOfIso_fst {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : G.Dart) :
    (dartEquivOfIso e d).fst = e d.fst := rfl

@[simp]
theorem dartEquivOfIso_snd {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : G.Dart) :
    (dartEquivOfIso e d).snd = e d.snd := rfl

@[simp]
theorem dartEquivOfIso_symm {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : G.Dart) :
    (dartEquivOfIso e d).symm = dartEquivOfIso e d.symm := rfl

/-- Transport a `PlanarMap` along a graph isomorphism `e : G ≃g H`. -/
def ofIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (M : PlanarMap G) :
    PlanarMap H where
  rot := (dartEquivOfIso e).permCongr M.rot
  rot_fst d := by
    change e (M.rot ((dartEquivOfIso e).symm d)).fst = d.fst
    rw [M.rot_fst]
    exact e.apply_symm_apply d.fst
  sameCycle_of_fst_eq d₁ d₂ hfst := by
    have hfst' : ((dartEquivOfIso e).symm d₁).fst = ((dartEquivOfIso e).symm d₂).fst := by
      change e.symm d₁.fst = e.symm d₂.fst
      rw [hfst]
    obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq _ _ hfst'
    refine ⟨k, ?_⟩
    have hz : ((dartEquivOfIso e).permCongr M.rot) ^ k = (dartEquivOfIso e).permCongr (M.rot ^ k) :=
      (map_zpow (dartEquivOfIso e).permCongrHom M.rot k).symm
    rw [hz, Equiv.permCongr_apply, hk, Equiv.apply_symm_apply]
  euler_eq_two := by
    have hsymm : (dartEquivOfIso e).permCongr G.dartSymmPerm = H.dartSymmPerm := by
      apply Equiv.ext; intro d
      apply Dart.ext
      cases d with | mk p h =>
      cases p
      simp [dartEquivOfIso, dartSymmPerm]
    rw [← hsymm, ← Equiv.permCongr_mul, Equiv.orbitCount_permCongr, Equiv.orbitCount_permCongr,
      Equiv.orbitCount_permCongr, ← Nat.card_congr (dartEquivOfIso e)]
    exact M.euler_eq_two

theorem ofIso_facePerm {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (M : PlanarMap G)
    (d : G.Dart) :
    (M.ofIso e).facePerm (dartEquivOfIso e d) = dartEquivOfIso e (M.facePerm d) := by
  change (dartEquivOfIso e) (M.rot ((dartEquivOfIso e).symm (dartEquivOfIso e d).symm)) = _
  rw [dartEquivOfIso_symm, Equiv.symm_apply_apply]
  rfl

theorem ofIso_sameFace_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (M : PlanarMap G)
    (d₁ d₂ : G.Dart) :
    (M.ofIso e).SameFace (dartEquivOfIso e d₁) (dartEquivOfIso e d₂) ↔ M.SameFace d₁ d₂ := by
  have hconj : (M.ofIso e).facePerm = (dartEquivOfIso e).permCongr M.facePerm := by
    apply Equiv.ext; intro d
    obtain ⟨d₀, rfl⟩ := (dartEquivOfIso e).surjective d
    rw [ofIso_facePerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rw [SameFace, hconj]
  constructor
  · rintro ⟨k, hk⟩
    have hz : ((dartEquivOfIso e).permCongr M.facePerm) ^ k =
        (dartEquivOfIso e).permCongr (M.facePerm ^ k) :=
      (map_zpow (dartEquivOfIso e).permCongrHom M.facePerm k).symm
    rw [hz, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hk
    exact ⟨k, (dartEquivOfIso e).injective hk⟩
  · rintro ⟨k, hk⟩
    have hz : ((dartEquivOfIso e).permCongr M.facePerm) ^ k =
        (dartEquivOfIso e).permCongr (M.facePerm ^ k) :=
      (map_zpow (dartEquivOfIso e).permCongrHom M.facePerm k).symm
    exact ⟨k, by rw [hz, Equiv.permCongr_apply, Equiv.symm_apply_apply, hk]⟩

end PlanarMap

/-! ### Explicit Planar Map on $K_4$ -/

private def k4RotFun (u v : Fin 4) : Fin 4 :=
  match u.val, v.val with
  | 0, 1 => 3 | 0, 3 => 2 | 0, 2 => 1
  | 1, 0 => 2 | 1, 2 => 3 | 1, 3 => 0
  | 2, 0 => 3 | 2, 3 => 1 | 2, 1 => 0
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 0
  | _, _ => v

private def k4RotInvFun (u v : Fin 4) : Fin 4 :=
  match u.val, v.val with
  | 0, 3 => 1 | 0, 2 => 3 | 0, 1 => 2
  | 1, 2 => 0 | 1, 3 => 2 | 1, 0 => 3
  | 2, 3 => 0 | 2, 1 => 3 | 2, 0 => 1
  | 3, 1 => 0 | 3, 2 => 1 | 3, 0 => 2
  | _, _ => v

private def k4FaceId (u v : Fin 4) : Fin 4 :=
  match u.val, v.val with
  | 0, 1 => 0 | 1, 2 => 0 | 2, 0 => 0
  | 0, 2 => 1 | 2, 3 => 1 | 3, 0 => 1
  | 0, 3 => 2 | 3, 1 => 2 | 1, 0 => 2
  | 1, 3 => 3 | 3, 2 => 3 | 2, 1 => 3
  | _, _ => 0

private def k4RotPerm : Perm (completeGraph (Fin 4)).Dart where
  toFun d := ⟨(d.fst, k4RotFun d.fst d.snd), by
    rcases d with ⟨⟨u, v⟩, h⟩
    fin_cases u <;> fin_cases v <;> simp [k4RotFun] at h ⊢⟩
  invFun d := ⟨(d.fst, k4RotInvFun d.fst d.snd), by
    rcases d with ⟨⟨u, v⟩, h⟩
    fin_cases u <;> fin_cases v <;> simp [k4RotInvFun] at h ⊢⟩
  left_inv d := by
    rcases d with ⟨⟨u, v⟩, h⟩
    apply Dart.ext
    fin_cases u <;> fin_cases v <;> simp [k4RotFun, k4RotInvFun] at h ⊢
  right_inv d := by
    rcases d with ⟨⟨u, v⟩, h⟩
    apply Dart.ext
    fin_cases u <;> fin_cases v <;> simp [k4RotFun, k4RotInvFun] at h ⊢

/-- The complete graph $K_4$ on `Fin 4` admits a combinatorial planar map. -/
theorem exists_planarMap_completeGraph_fin4 : Nonempty (PlanarMap (completeGraph (Fin 4))) := by
  let G := completeGraph (Fin 4)
  have hrot_fst : ∀ d : G.Dart, (k4RotPerm d).fst = d.fst := fun _ ↦ rfl
  have hsame : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → k4RotPerm.SameCycle d₁ d₂ := by
    rintro ⟨⟨u₁, v₁⟩, h₁⟩ ⟨⟨u₂, v₂⟩, h₂⟩ hfst
    dsimp at hfst; subst hfst
    fin_cases u₁ <;> fin_cases v₁ <;> fin_cases v₂ <;> simp at h₁ h₂
    all_goals first
      | exact ⟨0, rfl⟩
      | exact ⟨1, by apply Dart.ext; rfl⟩
      | exact ⟨2, by apply Dart.ext; rfl⟩
  have hcard : Fintype.card G.Dart = 12 := by decide
  have hE : TauCeti.orbitCount G.dartSymmPerm = 6 := by
    have hpm := (G.isPerfectMatching_dartSymmPerm).two_mul_orbitCount
    rw [Nat.card_eq_fintype_card, hcard] at hpm
    omega
  have hV : TauCeti.orbitCount k4RotPerm = 4 := by
    let φ : Quotient (SameCycle.setoid k4RotPerm) → Fin 4 :=
      Quotient.lift (fun d : G.Dart ↦ d.fst) fun d₁ d₂ ⟨k, hk⟩ ↦ by
        have hz : ∀ (m : ℤ) (d : G.Dart), ((k4RotPerm ^ m) d).fst = d.fst := fun m ↦
          Int.induction_on m (fun d ↦ by simp)
            (fun n ih d ↦ by rw [zpow_add_one, Perm.mul_apply, ih, hrot_fst])
            (fun n ih d ↦ by
              rw [zpow_sub_one, Perm.mul_apply, ih]
              simpa using (hrot_fst (k4RotPerm⁻¹ d)).symm)
        rw [← hk, hz]
    have hinj : Function.Injective φ := fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      exact Quotient.sound (hsame d₁ d₂ h)
    have hsurj : Function.Surjective φ := fun u ↦ by
      fin_cases u
      · exact ⟨Quotient.mk _ ⟨(0, 1), by decide⟩, rfl⟩
      · exact ⟨Quotient.mk _ ⟨(1, 0), by decide⟩, rfl⟩
      · exact ⟨Quotient.mk _ ⟨(2, 0), by decide⟩, rfl⟩
      · exact ⟨Quotient.mk _ ⟨(3, 0), by decide⟩, rfl⟩
    rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩), Nat.card_fin]
  have hF : TauCeti.orbitCount (G.dartSymmPerm * k4RotPerm) = 4 := by
    rw [TauCeti.orbitCount_mul_comm]
    let fperm := k4RotPerm * G.dartSymmPerm
    have hinv_id : ∀ d : G.Dart, k4FaceId (fperm d).fst (fperm d).snd = k4FaceId d.fst d.snd := by
      rintro ⟨⟨u, v⟩, h⟩
      fin_cases u <;> fin_cases v <;> simp at h <;> rfl
    have hinv_zpow : ∀ (m : ℤ) (d : G.Dart),
        k4FaceId ((fperm ^ m) d).fst ((fperm ^ m) d).snd = k4FaceId d.fst d.snd := fun m ↦
      Int.induction_on m (fun d ↦ by simp)
        (fun n ih d ↦ by rw [zpow_add_one, Perm.mul_apply, ih, hinv_id])
        (fun n ih d ↦ by
          rw [zpow_sub_one, Perm.mul_apply, ih]
          simpa using (hinv_id (fperm⁻¹ d)).symm)
    have hsameF : ∀ d₁ d₂ : G.Dart,
        k4FaceId d₁.fst d₁.snd = k4FaceId d₂.fst d₂.snd → fperm.SameCycle d₁ d₂ := by
      rintro ⟨⟨u₁, v₁⟩, h₁⟩ ⟨⟨u₂, v₂⟩, h₂⟩ hid
      fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;>
        simp [k4FaceId] at h₁ h₂ hid
      all_goals first
        | exact ⟨0, rfl⟩
        | exact ⟨1, by apply Dart.ext; rfl⟩
        | exact ⟨2, by apply Dart.ext; rfl⟩
    let ψ : Quotient (SameCycle.setoid fperm) → Fin 4 :=
      Quotient.lift (fun d : G.Dart ↦ k4FaceId d.fst d.snd) fun d₁ d₂ ⟨k, hk⟩ ↦ by
        rw [← hk, hinv_zpow]
    have hinj : Function.Injective ψ := fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      exact Quotient.sound (hsameF d₁ d₂ h)
    have hsurj : Function.Surjective ψ := fun i ↦ by
      fin_cases i
      · exact ⟨Quotient.mk _ ⟨(0, 1), by decide⟩, rfl⟩
      · exact ⟨Quotient.mk _ ⟨(0, 2), by decide⟩, rfl⟩
      · exact ⟨Quotient.mk _ ⟨(0, 3), by decide⟩, rfl⟩
      · exact ⟨Quotient.mk _ ⟨(1, 3), by decide⟩, rfl⟩
    rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective ψ ⟨hinj, hsurj⟩), Nat.card_fin]
  refine ⟨⟨k4RotPerm, hrot_fst, hsame, ?_⟩⟩
  rw [hV, hE, hF, Nat.card_eq_fintype_card, hcard]
  norm_num

end PlanarMapCore

/-! ### Finite Vertex-Connectivity Bridges -/

section ConnectivityBridges

variable {V : Type*}

/-- Finite characterization of `2`-vertex-connectivity: at least `3` vertices and every single
vertex deletion leaves a connected graph. -/
theorem isVertexConnected_two_iff_card [Fintype V] (G : SimpleGraph V) :
    G.IsVertexConnected 2 ↔
      3 ≤ Fintype.card V ∧ ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected := by
  classical
  rw [isVertexConnected_iff]
  have hcard : (2 : ℕ∞) + 1 ≤ ENat.card V ↔ 3 ≤ Fintype.card V := by
    rw [ENat.card_eq_coe_fintype_card]
    norm_cast
  rw [hcard]
  refine and_congr_right fun h3 ↦ ⟨fun h v ↦ ?_, fun h s hs ↦ ?_⟩
  · have hlt : ({v} : Set V).encard < (2 : ℕ∞) := by simp
    have hne : Nonempty (({v} : Set V)ᶜ : Set V) := by
      obtain ⟨w, hne⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
      exact ⟨⟨w, hne⟩⟩
    exact (connected_iff _).mpr ⟨h hlt, hne⟩
  · have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hs)
    rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · intro ⟨a, _⟩ ⟨b, _⟩
      obtain ⟨z, hza, hzb⟩ : ∃ z : V, z ≠ a ∧ z ≠ b := by
        have hlt : ({a, b} : Finset V).card < (Finset.univ : Finset V).card := by
          have h2 : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
          rw [Finset.card_univ]; omega
        obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        exact ⟨z, hz.1, hz.2⟩
      obtain ⟨p⟩ := (h z).preconnected ⟨a, Ne.symm hza⟩ ⟨b, Ne.symm hzb⟩
      let φ : G.induce ({z}ᶜ : Set V) →g G.induce (∅ᶜ : Set V) :=
        ⟨fun x ↦ ⟨x.val, by simp⟩, fun hadj ↦ hadj⟩
      exact ⟨p.map φ⟩
    · have hseq : s = {v} :=
        Set.Subset.antisymm (fun x hx ↦ hsub hx hv) (Set.singleton_subset_iff.mpr hv)
      subst hseq
      exact (h v).preconnected

/-- Finite characterization of `3`-vertex-connectivity: at least `4` vertices and deleting any
pair `{u, v}` (possibly `u = v`) leaves a connected graph. -/
theorem isVertexConnected_three_iff_pair [Fintype V] (G : SimpleGraph V) :
    G.IsVertexConnected 3 ↔
      4 ≤ Fintype.card V ∧ ∀ u v : V, (G.induce ({u, v}ᶜ : Set V)).Connected := by
  classical
  rw [isVertexConnected_iff]
  have hcard : (3 : ℕ∞) + 1 ≤ ENat.card V ↔ 4 ≤ Fintype.card V := by
    rw [ENat.card_eq_coe_fintype_card]
    norm_cast
  rw [hcard]
  refine and_congr_right fun h4 ↦ ⟨fun h u v ↦ ?_, fun h s hs ↦ ?_⟩
  · have hlt : ({u, v} : Set V).encard < (3 : ℕ∞) := by
      have hle : ({u, v} : Set V).encard ≤ 2 := by
        rw [← Finset.coe_pair, Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast (Finset.card_le_two (a := u) (b := v))
      exact lt_of_le_of_lt hle (by decide)
    have hne : Nonempty (({u, v} : Set V)ᶜ : Set V) := by
      have hltc : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
        have h2 : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_univ]; omega
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hltc
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      exact ⟨⟨w, by simp [hw.1, hw.2]⟩⟩
    exact (connected_iff _).mpr ⟨h hlt, hne⟩
  · have hfin : s.toFinset.card ≤ 2 := by
      rw [← Set.coe_toFinset s, Set.encard_coe_eq_coe_finsetCard] at hs
      have hlt : s.toFinset.card < 3 := by exact_mod_cast hs
      omega
    intro ⟨a, ha⟩ ⟨b, hb⟩
    have hsub_pair : ∃ u v : V, s ⊆ {u, v} ∧ a ∉ ({u, v} : Set V) ∧ b ∉ ({u, v} : Set V) := by
      by_cases h0 : s.toFinset.card = 0
      · have hse : s = ∅ := by
          rw [← Set.coe_toFinset s, Finset.card_eq_zero.mp h0]; simp
        have hltc : ({a, b} : Finset V).card < (Finset.univ : Finset V).card := by
          have h2 : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
          rw [Finset.card_univ]; omega
        obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hltc
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        exact ⟨z, z, by simp [hse], by simp [Ne.symm hz.1], by simp [Ne.symm hz.2]⟩
      · by_cases h1 : s.toFinset.card = 1
        · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
          have hsu : s = {u} := by
            rw [← Set.coe_toFinset s, hu]; simp
          refine ⟨u, u, by simp [hsu], ?_, ?_⟩
          · intro hmem; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hmem
            exact ha (hsu ▸ hmem)
          · intro hmem; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hmem
            exact hb (hsu ▸ hmem)
        · have h2 : s.toFinset.card = 2 := by omega
          obtain ⟨u, v, _, huv⟩ := Finset.card_eq_two.mp h2
          have hsuv : s = {u, v} := by
            rw [← Set.coe_toFinset s, huv]; simp
          exact ⟨u, v, hsuv.subset, hsuv ▸ ha, hsuv ▸ hb⟩
    obtain ⟨u, v, hsub, hauv, hbuv⟩ := hsub_pair
    obtain ⟨p⟩ := (h u v).preconnected ⟨a, hauv⟩ ⟨b, hbuv⟩
    let φ : G.induce ({u, v}ᶜ : Set V) →g G.induce sᶜ :=
      ⟨fun x ↦ ⟨x.val, fun hx ↦ x.property (hsub hx)⟩, fun hadj ↦ hadj⟩
    exact ⟨p.map φ⟩

/-- Every vertex in a finite `2`-vertex-connected graph has degree at least `2`. -/
theorem IsVertexConnected.two_le_degree_of_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsVertexConnected 2) (v : V) : 2 ≤ G.degree v := by
  classical
  have h3 : 3 ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using hG.add_one_le_natCard (n := 2)
  have hconn := hG.connected (by decide)
  obtain ⟨u, hvu⟩ : ∃ u : V, G.Adj v u := by
    obtain ⟨w, hwv⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
    obtain ⟨p⟩ := hconn.preconnected v w
    cases p with
    | nil => exact (hwv rfl).elim
    | cons hadj _ => exact ⟨_, hadj⟩
  have hconn_u := ((isVertexConnected_two_iff_card G).mp hG).2 u
  obtain ⟨w, hwv, hwu⟩ : ∃ w : V, w ≠ v ∧ w ≠ u := by
    have hlt : ({v, u} : Finset V).card < (Finset.univ : Finset V).card := by
      have h2 : ({v, u} : Finset V).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ]; omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact ⟨w, hw.1, hw.2⟩
  obtain ⟨p⟩ := hconn_u.preconnected ⟨v, hvu.ne⟩ ⟨w, hwu⟩
  cases p with
  | nil => exact (hwv rfl).elim
  | @cons _ z _ hadj _ =>
    have hzu : z.val ≠ u := z.property
    have hsub : ({u, z.val} : Finset V) ⊆ G.neighborFinset v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact hvu
      · exact hadj
    calc
      2 = ({u, z.val} : Finset V).card := (Finset.card_pair (Ne.symm hzu)).symm
      _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
      _ = G.degree v := rfl

/-- Deleting one vertex from a finite `3`-vertex-connected graph leaves a `2`-vertex-connected
graph. -/
theorem IsVertexConnected.induce_compl_singleton_of_three [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 3) (v : V) :
    (G.induce ({v}ᶜ : Set V)).IsVertexConnected 2 := by
  let _ := Fintype.ofFinite V
  classical
  obtain ⟨h4, hpair⟩ := (isVertexConnected_three_iff_pair G).mp hG
  rw [isVertexConnected_two_iff_card]
  refine ⟨?_, fun w ↦ ?_⟩
  · have hcard : Fintype.card ({v} : Set V) + Fintype.card ({v}ᶜ : Set V) = Fintype.card V := by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr (Equiv.sumCompl (· ∈ ({v} : Set V)))
    have h1 : Fintype.card ({v} : Set V) = 1 := Fintype.card_unique
    omega
  · let e : ((G.induce ({v}ᶜ : Set V)).induce ({w}ᶜ : Set ({v}ᶜ : Set V))) ≃g
        (G.induce ({v, w.val}ᶜ : Set V)) :=
      { toFun := fun x ↦ ⟨x.val.val, by
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨x.val.property, fun h ↦ x.property (Subtype.ext h)⟩⟩
        invFun := fun y ↦ ⟨⟨y.val, fun h ↦ y.property (Or.inl h)⟩,
          fun h ↦ y.property (Or.inr (congrArg Subtype.val h))⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact e.symm.connected_iff.mp (hpair v w.val)

/-- In a finite `2`-vertex-connected graph, deleting one vertex leaves no isolated vertices. -/
theorem IsVertexConnected.exists_adj_compl_of_two [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (v w : V) :
    ∃ u : V, u ≠ v ∧ G.Adj w u := by
  let _ := Fintype.ofFinite V
  classical
  have hdeg := hG.two_le_degree_of_two w
  have hlt : ({v} : Finset V).card < (G.neighborFinset w).card := by
    simp only [Finset.card_singleton, card_neighborFinset_eq_degree]; omega
  obtain ⟨u, hu, huv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨u, by simpa using huv, (mem_neighborFinset G w u).mp hu⟩

end ConnectivityBridges

/-! ### Facial Cycle Simplicity in 2-Connected Planar Maps -/

section FacialSimplicity

variable {V : Type*}

/-- **Facial Cycle Simplicity**: in a combinatorial planar map on a finite `2`-vertex-connected
graph, no face visits the same vertex twice; equivalently, two darts in the same face with equal
tails must be equal. -/
theorem PlanarMap.eq_of_sameFace_of_fst_eq [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) {d₁ d₂ : G.Dart}
    (hface : M.SameFace d₁ d₂) (hfst : d₁.fst = d₂.fst) : d₁ = d₂ := by
  let _ := Fintype.ofFinite V
  classical
  by_contra hne
  let w : V := d₁.fst
  let α : Perm G.Dart := G.dartSymmPerm
  let ρ' : Perm G.Dart := Equiv.swap d₁ d₂ * M.rot
  have hrot_sc : M.rot.SameCycle d₁ d₂ := M.sameCycle_of_fst_eq d₁ d₂ hfst
  have horb_rot : TauCeti.orbitCount ρ' = TauCeti.orbitCount M.rot + 1 :=
    TauCeti.orbitCount_swap_mul_of_sameCycle hne hrot_sc
  have horb_face : TauCeti.orbitCount (ρ' * G.dartSymmPerm) =
      TauCeti.orbitCount (M.rot * G.dartSymmPerm) + 1 := by
    rw [show ρ' * G.dartSymmPerm = Equiv.swap d₁ d₂ * M.facePerm by
      dsimp only [ρ', PlanarMap.facePerm]; rw [mul_assoc]]
    exact TauCeti.orbitCount_swap_mul_of_sameCycle hne hface
  have heuler' : TauCeti.dartEulerChar ρ' α = 4 := by
    have h2 := M.dartEulerChar_eq_two
    dsimp only [α]
    rw [dartEulerChar_eq_sum_sub_card_mul_right] at h2 ⊢
    rw [horb_rot, horb_face]
    omega
  let H' := Subgroup.closure ({ρ', α} : Set (Perm G.Dart))
  have hbound := TauCeti.dartEulerChar_le_two_mul_orbits ρ' α
  have hnot_pre : ¬ MulAction.IsPretransitive H' G.Dart := by
    intro hpre
    have h1 : Nat.card (MulAction.orbitRel.Quotient H' G.Dart) = 1 := by
      let _ : Subsingleton (MulAction.orbitRel.Quotient H' G.Dart) := ⟨fun q₁ q₂ ↦ by
        induction q₁ using Quotient.inductionOn with | _ a =>
        induction q₂ using Quotient.inductionOn with | _ b =>
        obtain ⟨g, hg⟩ := hpre.exists_smul_eq b a
        exact Quotient.sound ⟨g, hg⟩⟩
      let _ : Nonempty (MulAction.orbitRel.Quotient H' G.Dart) := ⟨Quotient.mk _ d₁⟩
      exact Nat.card_unique
    rw [heuler', h1] at hbound
    omega
  obtain ⟨x₀, y₀, hxy₀⟩ : ∃ x₀ y₀ : G.Dart, ¬ ∃ g : H', g • x₀ = y₀ := by
    by_contra! hall
    exact hnot_pre ⟨fun x y ↦ hall x y⟩
  have hα_orbit : ∀ d : G.Dart, ∃ g : H', g • d = α d := fun d ↦
    ⟨⟨α, Subgroup.subset_closure (by simp)⟩, rfl⟩
  let pickNe : G.Dart → G.Dart := fun d ↦ if d.fst ≠ w then d else α d
  have hpick_fst : ∀ d : G.Dart, (pickNe d).fst ≠ w := by
    intro d
    by_cases h : d.fst ≠ w
    · simp [pickNe, h]
    · push Not at h
      simp only [pickNe, h, ne_eq, not_true_eq_false, ↓reduceIte, α, dartSymmPerm_apply]
      exact fun hsnd ↦ d.adj.ne (h.trans hsnd.symm)
  have hpick_rel : ∀ d : G.Dart, ∃ g : H', g • d = pickNe d := by
    intro d
    by_cases h : d.fst ≠ w
    · exact ⟨1, by simp [pickNe, h]⟩
    · simp only [pickNe, h, ↓reduceIte]; exact hα_orbit d
  let x := pickNe x₀
  let y := pickNe y₀
  have hxy : ¬ ∃ g : H', g • x = y := by
    rintro ⟨g, hg⟩
    obtain ⟨gx, hgx⟩ := hpick_rel x₀
    obtain ⟨gy, hgy⟩ := hpick_rel y₀
    refine hxy₀ ⟨gy⁻¹ * g * gx, ?_⟩
    have h1 : (g * gx) • x₀ = y := by rw [mul_smul, hgx]; exact hg
    rw [mul_assoc, mul_smul, h1, show y = pickNe y₀ from rfl, ← hgy, inv_smul_smul]
  -- Away from `w`, `ρ'` coincides with `M.rot` and thus preserves vertex transitivity.
  have hrot'_eq : ∀ d : G.Dart, d.fst ≠ w → ρ' d = M.rot d := by
    intro d hd
    have h1 : M.rot d ≠ d₁ := fun h ↦ hd (by rw [← M.rot_fst d, h])
    have h2 : M.rot d ≠ d₂ := fun h ↦ hd (by rw [← M.rot_fst d, h, ← hfst])
    change Equiv.swap d₁ d₂ (M.rot d) = M.rot d
    exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have hrot'_pow : ∀ (n : ℕ) (d : G.Dart), d.fst ≠ w → (ρ' ^ n) d = (M.rot ^ n) d := by
    intro n
    induction n with
    | zero => intro d _; simp
    | succ n ih =>
      intro d hd
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih d hd]
      have hfst_n : ((M.rot ^ n) d).fst ≠ w := by
        have hstep : ∀ (m : ℕ) (e : G.Dart), ((M.rot ^ m) e).fst = e.fst := fun m ↦ by
          induction m with
          | zero => intro e; simp
          | succ m ihm => intro e; rw [pow_succ', Perm.mul_apply, M.rot_fst, ihm]
        rw [hstep]; exact hd
      exact hrot'_eq _ hfst_n
  have hsame_away : ∀ a b : G.Dart, a.fst ≠ w → a.fst = b.fst → ∃ g : H', g • a = b := by
    intro a b ha hab
    obtain ⟨n, hn⟩ := (M.sameCycle_of_fst_eq a b hab).exists_nat_pow_eq
    refine ⟨⟨ρ' ^ n, pow_mem (Subgroup.subset_closure (by simp)) n⟩, ?_⟩
    change (ρ' ^ n) a = b
    rw [hrot'_pow n a ha]
    exact hn
  -- Lift a walk in `G - w` from `x.fst` to `y.fst` into an `H'`-orbit connection from `x` to `y`.
  have hwalk_orbit : ∀ {u v : ({w}ᶜ : Set V)} (p : (G.induce ({w}ᶜ : Set V)).Walk u v)
      (dx dy : G.Dart), dx.fst = u.val → dy.fst = v.val → ∃ g : H', g • dx = dy := by
    intro u v p
    induction p with
    | @nil u =>
      intro dx dy hdx hdy
      exact hsame_away dx dy (hdx.symm ▸ u.property) (hdx.trans hdy.symm)
    | @cons u c v hadj q ih =>
      intro dx dy hdx hdy
      let e : G.Dart := ⟨(u.val, c.val), hadj⟩
      obtain ⟨g₁, hg₁⟩ := hsame_away dx e (hdx.symm ▸ u.property) hdx
      obtain ⟨g₂, hg₂⟩ := hα_orbit e
      obtain ⟨g₃, hg₃⟩ := ih (α e) dy rfl hdy
      refine ⟨g₃ * g₂ * g₁, ?_⟩
      rw [mul_smul, mul_smul, hg₁, hg₂, hg₃]
  have hconn_w := ((isVertexConnected_two_iff_card G).mp hG).2 w
  obtain ⟨p⟩ := hconn_w.preconnected ⟨x.fst, hpick_fst x₀⟩ ⟨y.fst, hpick_fst y₀⟩
  exact hxy (hwalk_orbit p x y rfl rfl)

end FacialSimplicity

/-! ### Vertex Deletion in 2-Connected Planar Maps -/

section VertexDeletion

variable {V : Type*}

/-- Canonical inclusion of darts of `G.induce ({v}ᶜ : Set V)` into `G.Dart`. -/
def dartInclCompl {G : SimpleGraph V} (v : V) (d : (G.induce ({v}ᶜ : Set V)).Dart) : G.Dart :=
  ⟨(d.fst.val, d.snd.val), d.adj⟩

@[simp]
theorem dartInclCompl_fst {G : SimpleGraph V} (v : V) (d : (G.induce ({v}ᶜ : Set V)).Dart) :
    (dartInclCompl v d).fst = d.fst.val := rfl

@[simp]
theorem dartInclCompl_snd {G : SimpleGraph V} (v : V) (d : (G.induce ({v}ᶜ : Set V)).Dart) :
    (dartInclCompl v d).snd = d.snd.val := rfl

@[simp]
theorem dartInclCompl_symm {G : SimpleGraph V} (v : V) (d : (G.induce ({v}ᶜ : Set V)).Dart) :
    (dartInclCompl v d).symm = dartInclCompl v d.symm := rfl

theorem dartInclCompl_injective {G : SimpleGraph V} (v : V) :
    Function.Injective (dartInclCompl (G := G) v) := by
  intro d₁ d₂ h
  apply Dart.ext
  exact Prod.ext (Subtype.ext (congrArg (fun d : G.Dart ↦ d.fst) h))
    (Subtype.ext (congrArg (fun d : G.Dart ↦ d.snd) h))

/-- Lift a dart of `G` disjoint from `v` to a dart of `G.induce ({v}ᶜ : Set V)`. -/
def dartLiftCompl {G : SimpleGraph V} (v : V) (d : G.Dart) (h1 : d.fst ≠ v) (h2 : d.snd ≠ v) :
    (G.induce ({v}ᶜ : Set V)).Dart :=
  ⟨(⟨d.fst, h1⟩, ⟨d.snd, h2⟩), d.adj⟩

@[simp]
theorem dartInclCompl_dartLiftCompl {G : SimpleGraph V} (v : V) (d : G.Dart)
    (h1 : d.fst ≠ v) (h2 : d.snd ≠ v) :
    dartInclCompl v (dartLiftCompl v d h1 h2) = d := by
  cases d with | mk p h => cases p; rfl

@[simp]
theorem dartLiftCompl_dartInclCompl {G : SimpleGraph V} (v : V)
    (d : (G.induce ({v}ᶜ : Set V)).Dart) :
    dartLiftCompl v (dartInclCompl v d) d.fst.property d.snd.property = d := by
  cases d with | mk p h => cases p; rfl

theorem rot_rot_snd_ne_of_snd_eq {G : SimpleGraph V} (M : PlanarMap G) {v : V}
    {d : G.Dart} (hd : d.snd ≠ v) (hrot : (M.rot d).snd = v) : (M.rot (M.rot d)).snd ≠ v := by
  intro h2
  have heq : M.rot (M.rot d) = M.rot d := by
    apply Dart.ext; exact Prod.ext (M.rot_fst (M.rot d)) (h2.trans hrot.symm)
  exact hd ((congrArg (fun x : G.Dart ↦ x.snd) (M.rot.injective heq).symm).trans hrot)

theorem rot_inv_rot_inv_snd_ne_of_snd_eq {G : SimpleGraph V} (M : PlanarMap G) {v : V}
    {d : G.Dart} (hd : d.snd ≠ v) (hrot : (M.rot⁻¹ d).snd = v) :
    (M.rot⁻¹ (M.rot⁻¹ d)).snd ≠ v := by
  intro h2
  have hfst_inv : ∀ e : G.Dart, (M.rot⁻¹ e).fst = e.fst := fun e ↦ by
    simpa using (M.rot_fst (M.rot⁻¹ e)).symm
  have heq : M.rot⁻¹ (M.rot⁻¹ d) = M.rot⁻¹ d := by
    apply Dart.ext; exact Prod.ext (hfst_inv (M.rot⁻¹ d)) (h2.trans hrot.symm)
  exact hd ((congrArg (fun x : G.Dart ↦ x.snd) (M.rot⁻¹.injective heq).symm).trans hrot)

/-- The vertex-deleted rotation permutation on `(G.induce ({v}ᶜ : Set V)).Dart`, skipping darts
pointing to `v`. -/
noncomputable def deleteVertexRot {G : SimpleGraph V} (M : PlanarMap G) (v : V) :
    Perm (G.induce ({v}ᶜ : Set V)).Dart := by
  classical
  have hfst_inv : ∀ e : G.Dart, (M.rot⁻¹ e).fst = e.fst := fun e ↦ by
    simpa using (M.rot_fst (M.rot⁻¹ e)).symm
  refine
    { toFun := fun d ↦
        let e := dartInclCompl v d
        if h : (M.rot e).snd = v then
          dartLiftCompl v (M.rot (M.rot e))
            (by rw [M.rot_fst, M.rot_fst]; exact d.fst.property)
            (rot_rot_snd_ne_of_snd_eq M d.snd.property h)
        else dartLiftCompl v (M.rot e) (by rw [M.rot_fst]; exact d.fst.property) h
      invFun := fun d ↦
        let e := dartInclCompl v d
        if h : (M.rot⁻¹ e).snd = v then
          dartLiftCompl v (M.rot⁻¹ (M.rot⁻¹ e))
            (by rw [hfst_inv, hfst_inv]; exact d.fst.property)
            (rot_inv_rot_inv_snd_ne_of_snd_eq M d.snd.property h)
        else dartLiftCompl v (M.rot⁻¹ e) (by rw [hfst_inv]; exact d.fst.property) h
      left_inv := fun d ↦ by
        apply dartInclCompl_injective v; dsimp only
        split_ifs with h1 h2 h2
        · simp
        · simp only [dartInclCompl_dartLiftCompl, Equiv.Perm.coe_inv,
            Equiv.symm_apply_apply] at h2
          exact (h2 h1).elim
        · simp only [dartInclCompl_dartLiftCompl, Equiv.Perm.coe_inv,
            Equiv.symm_apply_apply] at h2
          exact (d.snd.property h2).elim
        · simp
      right_inv := fun d ↦ by
        apply dartInclCompl_injective v; dsimp only
        split_ifs with h1 h2 h2
        · simp
        · simp only [Equiv.Perm.coe_inv, dartInclCompl_dartLiftCompl,
            Equiv.apply_symm_apply] at h2
          exact (h2 h1).elim
        · simp only [Equiv.Perm.coe_inv, dartInclCompl_dartLiftCompl,
            Equiv.apply_symm_apply] at h2
          exact (d.snd.property h2).elim
        · simp }

theorem dartInclCompl_deleteVertexRot_of_snd_ne {G : SimpleGraph V} (M : PlanarMap G) {v : V}
    {d : (G.induce ({v}ᶜ : Set V)).Dart} (h : (M.rot (dartInclCompl v d)).snd ≠ v) :
    dartInclCompl v (deleteVertexRot M v d) = M.rot (dartInclCompl v d) := by
  classical
  change dartInclCompl v (dite ((M.rot (dartInclCompl v d)).snd = v) _ _) = _
  simp [h]

theorem dartInclCompl_deleteVertexRot_of_snd_eq {G : SimpleGraph V} (M : PlanarMap G) {v : V}
    {d : (G.induce ({v}ᶜ : Set V)).Dart} (h : (M.rot (dartInclCompl v d)).snd = v) :
    dartInclCompl v (deleteVertexRot M v d) = M.rot (M.rot (dartInclCompl v d)) := by
  classical
  change dartInclCompl v (dite ((M.rot (dartInclCompl v d)).snd = v) _ _) = _
  simp [h]

theorem deleteVertexRot_fst {G : SimpleGraph V} (M : PlanarMap G) (v : V)
    (d : (G.induce ({v}ᶜ : Set V)).Dart) : (deleteVertexRot M v d).fst = d.fst := by
  apply Subtype.ext
  change (dartInclCompl v (deleteVertexRot M v d)).fst = d.fst.val
  by_cases h : (M.rot (dartInclCompl v d)).snd = v
  · rw [dartInclCompl_deleteVertexRot_of_snd_eq M h, M.rot_fst, M.rot_fst]; rfl
  · rw [dartInclCompl_deleteVertexRot_of_snd_ne M h, M.rot_fst]; rfl

theorem deleteVertexRot_sameCycle_of_fst_eq [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (v : V) (d₁ d₂ : (G.induce ({v}ᶜ : Set V)).Dart) (hfst : d₁.fst = d₂.fst) :
    (deleteVertexRot M v).SameCycle d₁ d₂ := by
  let _ : Finite G.Dart := G.finite_dart
  classical
  obtain ⟨n, hn⟩ :=
    (M.sameCycle_of_fst_eq (dartInclCompl v d₁) (dartInclCompl v d₂)
      (congrArg Subtype.val hfst)).exists_nat_pow_eq
  suffices h : ∀ (m : ℕ) (a b : (G.induce ({v}ᶜ : Set V)).Dart),
      (M.rot ^ m) (dartInclCompl v a) = dartInclCompl v b →
      (deleteVertexRot M v).SameCycle a b from h n d₁ d₂ hn
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a b hm
    rcases m with _ | m
    · simp only [pow_zero, Perm.one_apply] at hm
      exact dartInclCompl_injective v hm ▸ SameCycle.refl _ a
    · by_cases hsnd : (M.rot (dartInclCompl v a)).snd = v
      · rcases m with _ | m
        · simp only [pow_succ, pow_zero, one_mul] at hm
          exact (b.snd.property (by change (dartInclCompl v b).snd = v; rw [← hm]; exact hsnd)).elim
        · have hstep : (M.rot ^ m) (dartInclCompl v (deleteVertexRot M v a)) =
              dartInclCompl v b := by
            rw [dartInclCompl_deleteVertexRot_of_snd_eq M hsnd]
            simpa [pow_succ, Perm.mul_apply] using hm
          exact (SameCycle.symm ⟨-1, by simp⟩).trans
            (ih m (by omega) (deleteVertexRot M v a) b hstep)
      · have hstep : (M.rot ^ m) (dartInclCompl v (deleteVertexRot M v a)) =
            dartInclCompl v b := by
          rw [dartInclCompl_deleteVertexRot_of_snd_ne M hsnd]
          simpa [pow_succ, Perm.mul_apply] using hm
        exact (SameCycle.symm ⟨-1, by simp⟩).trans
          (ih m (by omega) (deleteVertexRot M v a) b hstep)

/-- The dart immediately following any dart leaving `v` in `M.facePerm` avoids `v` at both ends. -/
theorem PlanarMap.facePerm_disjoint_of_fst_eq [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) {v : V} {e : G.Dart} (he : e.fst = v) :
    (M.facePerm e).fst ≠ v ∧ (M.facePerm e).snd ≠ v := by
  let _ := Fintype.ofFinite V
  classical
  refine ⟨by rw [M.facePerm_fst]; exact fun h ↦ e.adj.ne (he.trans h.symm), fun hsnd ↦ ?_⟩
  have hfst2 : (M.facePerm (M.facePerm e)).fst = e.fst := by rw [M.facePerm_fst, hsnd, he]
  have hsc2 : M.SameFace (M.facePerm (M.facePerm e)) e :=
    M.sameFace_symm ⟨2, by rw [zpow_two, Perm.mul_apply]⟩
  have heq : M.facePerm (M.facePerm e) = e := M.eq_of_sameFace_of_fst_eq hG hsc2 hfst2
  have hfe : M.facePerm e = M.facePerm⁻¹ e := by
    apply M.facePerm.injective; rw [heq]; simp
  have hrot_inv_eq : M.rot⁻¹ e = e := by
    apply Dart.ext
    refine Prod.ext (by simpa using (M.rot_fst (M.rot⁻¹ e)).symm) ?_
    calc
      (M.rot⁻¹ e).snd = (M.facePerm⁻¹ e).fst := rfl
      _ = (M.facePerm e).fst := by rw [← hfe]
      _ = e.snd := M.facePerm_fst e
  have hrot_fix : M.rot e = e := by simpa using congrArg M.rot hrot_inv_eq.symm
  have hdeg : 2 ≤ G.degree v := hG.two_le_degree_of_two v
  have hcard : 2 ≤ Fintype.card {d : G.Dart // d.fst = v} := by
    rw [Fintype.card_congr (G.dartFstEquivNeighborSet v), card_neighborSet_eq_degree]; exact hdeg
  obtain ⟨⟨e', he'⟩, hne⟩ :=
    Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card {d : G.Dart // d.fst = v})
      ⟨e, he⟩
  exact hne
    (Subtype.ext ((M.sameCycle_of_fst_eq e e' (he.trans he'.symm)).eq_of_left hrot_fix).symm)

private theorem deleteVertexFace_seg_to_first [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) {v : V} {e : G.Dart} (he : e.fst = v)
    (d : (G.induce ({v}ᶜ : Set V)).Dart) (hde : M.SameFace (dartInclCompl v d) e) :
    let φH := deleteVertexRot M v * (G.induce ({v}ᶜ : Set V)).dartSymmPerm
    let hd := M.facePerm_disjoint_of_fst_eq hG he
    φH.SameCycle (dartLiftCompl v (M.facePerm e) hd.1 hd.2) d := by
  let _ : Finite G.Dart := G.finite_dart
  classical
  intro φH hd
  let fa := dartLiftCompl v (M.facePerm e) hd.1 hd.2
  have hφH_ne : ∀ x : (G.induce ({v}ᶜ : Set V)).Dart,
      (M.facePerm (dartInclCompl v x)).snd ≠ v →
      dartInclCompl v (φH x) = M.facePerm (dartInclCompl v x) := fun x hx ↦
    dartInclCompl_deleteVertexRot_of_snd_ne M (d := x.symm) hx
  have hsc0 : M.SameFace (M.facePerm e) (dartInclCompl v d) :=
    (M.sameFace_symm ⟨1, by rw [zpow_one]⟩).trans hde.symm
  obtain ⟨n, hn⟩ := hsc0.exists_nat_pow_eq
  have hex : ∃ m : ℕ, (M.facePerm ^ m) (M.facePerm e) = dartInclCompl v d := ⟨n, hn⟩
  let m := Nat.find hex
  have hm : (M.facePerm ^ m) (M.facePerm e) = dartInclCompl v d := Nat.find_spec hex
  have hwalk : ∀ j ≤ m, (M.facePerm ^ j) (M.facePerm e) = dartInclCompl v ((φH ^ j) fa) := by
    intro j hj
    induction j with
    | zero => simp [fa]
    | succ j ih =>
      have hprev := ih (by omega)
      rw [pow_succ', pow_succ', Perm.mul_apply M.facePerm, Perm.mul_apply φH, hprev]
      have hsnd : (M.facePerm (dartInclCompl v ((φH ^ j) fa))).snd ≠ v := by
        intro hs
        have hfst2 : (M.facePerm (M.facePerm ((M.facePerm ^ j) (M.facePerm e)))).fst = e.fst := by
          rw [M.facePerm_fst, hprev, hs, he]
        have hsc2 : M.SameFace (M.facePerm (M.facePerm ((M.facePerm ^ j) (M.facePerm e)))) e := by
          refine M.sameFace_symm ⟨((j + 3 : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast, show j + 3 = (j + 2) + 1 by omega, pow_succ, Perm.mul_apply,
            pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply]
        have heq_e := M.eq_of_sameFace_of_fst_eq hG hsc2 hfst2
        have hne1 : j + 1 ≠ m := fun h1 ↦ d.snd.property <| by
          have h2 : (M.facePerm ^ m) (M.facePerm e) =
              M.facePerm (dartInclCompl v ((φH ^ j) fa)) := by
            rw [← h1, pow_succ', Perm.mul_apply, hprev]
          rw [hm] at h2; change (dartInclCompl v d).snd = v; rw [h2]; exact hs
        have hne2 : j + 2 ≠ m := fun h1 ↦ d.fst.property <| by
          have h2 : (M.facePerm ^ m) (M.facePerm e) = e := by
            rw [← h1, pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply]; exact heq_e
          rw [hm] at h2; change (dartInclCompl v d).fst = v; rw [h2]; exact he
        have hback : (M.facePerm ^ (j + 3)) (M.facePerm e) = M.facePerm e := by
          rw [show j + 3 = (j + 2) + 1 by omega, pow_succ', Perm.mul_apply]
          have h2 : (M.facePerm ^ (j + 2)) (M.facePerm e) = e := by
            simpa [pow_succ', Perm.mul_apply] using heq_e
          rw [h2]
        have hsmall : (M.facePerm ^ (m - (j + 3))) (M.facePerm e) = dartInclCompl v d := by
          calc
            (M.facePerm ^ (m - (j + 3))) (M.facePerm e)
                = (M.facePerm ^ (m - (j + 3))) ((M.facePerm ^ (j + 3)) (M.facePerm e)) := by
                  rw [hback]
            _ = (M.facePerm ^ ((m - (j + 3)) + (j + 3))) (M.facePerm e) := by
                  rw [pow_add M.facePerm (m - (j + 3)) (j + 3), Perm.mul_apply]
            _ = dartInclCompl v d := by rw [Nat.sub_add_cancel (by omega), hm]
        exact Nat.find_min hex (by omega) hsmall
      rw [hφH_ne _ hsnd]
  have hfin := hwalk m le_rfl; rw [hm] at hfin
  exact ⟨(m : ℤ), by rw [zpow_natCast]; exact (dartInclCompl_injective v hfin).symm⟩

private theorem deleteVertexFace_first_all [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) {v : V} {e₁ e₂ : G.Dart}
    (he₁ : e₁.fst = v) (he₂ : e₂.fst = v) :
    let φH := deleteVertexRot M v * (G.induce ({v}ᶜ : Set V)).dartSymmPerm
    let h1 := M.facePerm_disjoint_of_fst_eq hG he₁
    let h2 := M.facePerm_disjoint_of_fst_eq hG he₂
    φH.SameCycle (dartLiftCompl v (M.facePerm e₁) h1.1 h1.2)
      (dartLiftCompl v (M.facePerm e₂) h2.1 h2.2) := by
  let _ : Finite G.Dart := G.finite_dart
  classical
  intro φH h1 h2
  have hstep : ∀ (a : G.Dart) (ha : a.fst = v),
      let ha' : (M.rot⁻¹ a).fst = v := by simpa [ha] using (M.rot_fst (M.rot⁻¹ a)).symm
      let ha1 := M.facePerm_disjoint_of_fst_eq hG ha
      let ha2 := M.facePerm_disjoint_of_fst_eq hG ha'
      φH.SameCycle (dartLiftCompl v (M.facePerm a) ha1.1 ha1.2)
        (dartLiftCompl v (M.facePerm (M.rot⁻¹ a)) ha2.1 ha2.2) := by
    intro a ha ha' ha1 ha2
    let pred1 : G.Dart := M.facePerm⁻¹ a
    have hpred1_eq : pred1 = (M.rot⁻¹ a).symm := rfl
    have hpred1_snd : pred1.snd = v := ha'
    let dlastG : G.Dart := M.facePerm⁻¹ pred1
    have hdlast : dlastG.fst ≠ v ∧ dlastG.snd ≠ v := by
      refine ⟨fun hf ↦ ?_, ?_⟩
      · have hsc : M.SameFace dlastG a :=
          ⟨2, by
            rw [show (2 : ℤ) = (1 : ℤ) + 1 by rfl, zpow_add, zpow_one, Perm.mul_apply]
            simp [dlastG, pred1]⟩
        have heq := M.eq_of_sameFace_of_fst_eq hG hsc (hf.trans ha.symm)
        have hfe : M.facePerm a = pred1 := by simpa [dlastG] using (congrArg M.facePerm heq).symm
        exact ha1.2 ((congrArg (fun d : G.Dart ↦ d.snd) hfe).trans hpred1_snd)
      · rw [← M.facePerm_fst dlastG, show M.facePerm dlastG = pred1 by simp [dlastG], hpred1_eq]
        exact fun h ↦ (M.rot⁻¹ a).adj.ne (ha'.trans h.symm)
    let dlast := dartLiftCompl v dlastG hdlast.1 hdlast.2
    have hc1 := deleteVertexFace_seg_to_first hG M ha dlast (by
      rw [dartInclCompl_dartLiftCompl]
      exact ⟨2, by
        rw [show (2 : ℤ) = (1 : ℤ) + 1 by rfl, zpow_add, zpow_one, Perm.mul_apply]
        simp [dlastG, pred1]⟩)
    have hnext : φH dlast = dartLiftCompl v (M.facePerm (M.rot⁻¹ a)) ha2.1 ha2.2 := by
      apply dartInclCompl_injective v
      have hfp : M.facePerm (dartInclCompl v dlast) = pred1 := by
        rw [dartInclCompl_dartLiftCompl]; simp [dlastG]
      have hφH_eq : dartInclCompl v (φH dlast) =
          M.facePerm (M.facePerm (dartInclCompl v dlast)).symm :=
        dartInclCompl_deleteVertexRot_of_snd_eq M (d := dlast.symm)
          (by change (M.facePerm (dartInclCompl v dlast)).snd = v; rw [hfp, hpred1_snd])
      rw [hφH_eq, hfp, hpred1_eq, Dart.symm_symm, dartInclCompl_dartLiftCompl]
    exact hc1.trans ⟨1, by rw [zpow_one]; exact hnext⟩
  obtain ⟨n, hn⟩ := (sameCycle_inv.mpr
    (M.sameCycle_of_fst_eq e₁ e₂ (he₁.trans he₂.symm))).exists_nat_pow_eq
  suffices h : ∀ (m : ℕ) (a b : G.Dart) (ha : a.fst = v) (hb : b.fst = v),
      (M.rot⁻¹ ^ m) a = b →
      let ha1 := M.facePerm_disjoint_of_fst_eq hG ha
      let hb1 := M.facePerm_disjoint_of_fst_eq hG hb
      φH.SameCycle (dartLiftCompl v (M.facePerm a) ha1.1 ha1.2)
        (dartLiftCompl v (M.facePerm b) hb1.1 hb1.2) from h n e₁ e₂ he₁ he₂ hn
  intro m
  induction m with
  | zero => intro a b ha hb hab; have heq : a = b := by simpa using hab
            subst heq; exact SameCycle.refl _ _
  | succ m ih =>
    intro a b ha hb hab
    have ha' : (M.rot⁻¹ a).fst = v := by simpa [ha] using (M.rot_fst (M.rot⁻¹ a)).symm
    exact (hstep a ha).trans
      (ih (M.rot⁻¹ a) b ha' hb (by simpa [pow_succ, Perm.mul_apply] using hab))

/-- The vertex-deleted rotation system on `G - v` satisfies Euler's identity. -/
theorem PlanarMap.deleteVertex_euler_eq_two [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) (v : V) :
    (TauCeti.orbitCount (deleteVertexRot M v) : ℤ) +
      TauCeti.orbitCount (G.induce ({v}ᶜ : Set V)).dartSymmPerm +
      TauCeti.orbitCount ((G.induce ({v}ᶜ : Set V)).dartSymmPerm * deleteVertexRot M v) =
      (Nat.card (G.induce ({v}ᶜ : Set V)).Dart : ℤ) + 2 := by
  let _ := Fintype.ofFinite V
  let H := G.induce ({v}ᶜ : Set V)
  let _ : Finite G.Dart := G.finite_dart
  let _ : Finite H.Dart := H.finite_dart
  let _ := Fintype.ofFinite G.Dart
  let _ := Fintype.ofFinite H.Dart
  classical
  let ρH : Perm H.Dart := deleteVertexRot M v
  let αH : Perm H.Dart := H.dartSymmPerm
  let φH : Perm H.Dart := ρH * αH
  have hfst_H : ∀ d : H.Dart, (ρH d).fst = d.fst := deleteVertexRot_fst M v
  have hsame_H : ∀ d₁ d₂ : H.Dart, d₁.fst = d₂.fst → ρH.SameCycle d₁ d₂ :=
    deleteVertexRot_sameCycle_of_fst_eq M v
  have hφH_ne : ∀ d : H.Dart, (M.facePerm (dartInclCompl v d)).snd ≠ v →
      dartInclCompl v (φH d) = M.facePerm (dartInclCompl v d) := fun d h ↦
    dartInclCompl_deleteVertexRot_of_snd_ne M (d := d.symm) h
  let Ev := {e : G.Dart // e.fst = v}
  have hdeg_v : 2 ≤ Fintype.card Ev := by
    have h2 := hG.two_le_degree_of_two v
    have hcard : Fintype.card Ev = G.degree v := by
      rw [← card_neighborSet_eq_degree, Fintype.card_congr (G.dartFstEquivNeighborSet v)]
    omega
  let firstDart : Ev → H.Dart := fun e ↦
    let hd := M.facePerm_disjoint_of_fst_eq hG e.property
    dartLiftCompl v (M.facePerm e.val) hd.1 hd.2
  let NonV : G.Dart → Prop := fun d ↦ ∀ e : G.Dart, M.SameFace d e → e.fst ≠ v
  have hNonV_iff : ∀ d₁ d₂ : G.Dart, M.SameFace d₁ d₂ → (NonV d₁ ↔ NonV d₂) := fun d₁ d₂ h ↦
    ⟨fun h1 e he ↦ h1 e (h.trans he), fun h2 e he ↦ h2 e (h.symm.trans he)⟩
  have hNonV_disj : ∀ d : G.Dart, NonV d → d.fst ≠ v ∧ d.snd ≠ v := fun d hd ↦
    ⟨hd d (M.sameFace_refl d), by
      rw [← M.facePerm_fst d]; exact hd (M.facePerm d) ⟨1, by simp⟩⟩
  have hφH_pow_nonV : ∀ (n : ℕ) (d : H.Dart), NonV (dartInclCompl v d) →
      dartInclCompl v ((φH ^ n) d) = (M.facePerm ^ n) (dartInclCompl v d) := by
    intro n
    induction n with
    | zero => intro d _; simp
    | succ n ih =>
      intro d hd
      rw [pow_succ', pow_succ', Perm.mul_apply φH, Perm.mul_apply M.facePerm]
      have hdn : NonV (dartInclCompl v ((φH ^ n) d)) := by
        rw [ih d hd]; exact (hNonV_iff _ _ ⟨(n : ℤ), by simp⟩).mp hd
      have hsnd : (M.facePerm (dartInclCompl v ((φH ^ n) d))).snd ≠ v :=
        (hNonV_disj _ ((hNonV_iff _ _ ⟨1, by simp⟩).mp hdn)).2
      rw [hφH_ne _ hsnd, ih d hd]
  have hSameCycle_nonV : ∀ d₁ d₂ : H.Dart, NonV (dartInclCompl v d₁) →
      (φH.SameCycle d₁ d₂ ↔ M.SameFace (dartInclCompl v d₁) (dartInclCompl v d₂)) := by
    intro d₁ d₂ hd₁
    constructor
    · intro hsc; obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
      exact ⟨(n : ℤ), by simpa [← hφH_pow_nonV n d₁ hd₁] using congrArg (dartInclCompl v) hn⟩
    · intro hsc; obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
      exact ⟨(n : ℤ), dartInclCompl_injective v (by simpa [hφH_pow_nonV n d₁ hd₁] using hn)⟩
  obtain ⟨⟨e₀_raw, he₀_raw⟩⟩ : Nonempty Ev := Fintype.card_pos_iff.mp (by omega)
  let e₀ : Ev := ⟨e₀_raw, he₀_raw⟩
  let ψ : Quotient (SameCycle.setoid φH) ⊕ {e : Ev // e ≠ e₀} →
      Quotient (SameCycle.setoid M.facePerm) :=
    Sum.elim
      (Quotient.lift
        (fun d : H.Dart ↦
          if NonV (dartInclCompl v d) then Quotient.mk _ (dartInclCompl v d)
          else Quotient.mk _ e₀.val)
        fun d₁ d₂ hsc ↦ by
          by_cases h1 : NonV (dartInclCompl v d₁)
          · have hface := (hSameCycle_nonV d₁ d₂ h1).mp hsc
            have h2 : NonV (dartInclCompl v d₂) := (hNonV_iff _ _ hface).mp h1
            simp only [h1, h2, ↓reduceIte]; exact Quotient.sound hface
          · have h2 : ¬ NonV (dartInclCompl v d₂) := fun h2' ↦
              h1 ((hNonV_iff _ _ ((hSameCycle_nonV d₂ d₁ h2').mp hsc.symm)).mp h2')
            simp only [h1, h2, ↓reduceIte])
      (fun e ↦ Quotient.mk _ e.val.val)
  have hψ_inj : Function.Injective ψ := by
    rintro (q₁ | ⟨e₁, he₁⟩) (q₂ | ⟨e₂, he₂⟩) h
    · induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      dsimp only [ψ, Sum.elim_inl, Quotient.lift_mk] at h
      by_cases h1 : NonV (dartInclCompl v d₁) <;> by_cases h2 : NonV (dartInclCompl v d₂)
      · simp only [h1, h2, ↓reduceIte] at h
        exact congrArg Sum.inl (Quotient.sound ((hSameCycle_nonV d₁ d₂ h1).mpr (Quotient.exact h)))
      · simp only [h1, h2, ↓reduceIte] at h; exact (h1 e₀.val (Quotient.exact h) e₀.property).elim
      · simp only [h1, h2, ↓reduceIte] at h; exact (h2 e₀.val
          (Quotient.exact h).symm e₀.property).elim
      · simp only [h1, h2, ↓reduceIte] at h; dsimp only [NonV] at h1 h2; push Not at h1 h2
        obtain ⟨a₁, ha₁, ha₁v⟩ := h1; obtain ⟨a₂, ha₂, ha₂v⟩ := h2
        exact congrArg Sum.inl (Quotient.sound
          ((deleteVertexFace_seg_to_first hG M ha₁v d₁ ha₁).symm.trans
            ((deleteVertexFace_first_all hG M ha₁v ha₂v).trans
              (deleteVertexFace_seg_to_first hG M ha₂v d₂ ha₂))))
    · induction q₁ using Quotient.inductionOn with | _ d₁ =>
      dsimp only [ψ, Sum.elim_inl, Sum.elim_inr, Quotient.lift_mk] at h
      by_cases h1 : NonV (dartInclCompl v d₁)
      · simp only [h1, ↓reduceIte] at h; exact (h1 e₂.val (Quotient.exact h) e₂.property).elim
      · simp only [h1, ↓reduceIte] at h
        have heq := M.eq_of_sameFace_of_fst_eq hG (Quotient.exact h)
            (e₀.property.trans e₂.property.symm)
        exact (he₂ (Subtype.ext heq.symm)).elim
    · induction q₂ using Quotient.inductionOn with | _ d₂ =>
      dsimp only [ψ, Sum.elim_inl, Sum.elim_inr, Quotient.lift_mk] at h
      by_cases h2 : NonV (dartInclCompl v d₂)
      · simp only [h2, ↓reduceIte] at h; exact (h2 e₁.val (Quotient.exact h).symm e₁.property).elim
      · simp only [h2, ↓reduceIte] at h
        have heq := M.eq_of_sameFace_of_fst_eq hG (Quotient.exact h)
            (e₁.property.trans e₀.property.symm)
        exact (he₁ (Subtype.ext heq)).elim
    · dsimp only [ψ, Sum.elim_inr] at h
      have heq := M.eq_of_sameFace_of_fst_eq hG (Quotient.exact h)
          (e₁.property.trans e₂.property.symm)
      exact congrArg Sum.inr (Subtype.ext (Subtype.ext heq))
  have hψ_surj : Function.Surjective ψ := by
    intro q
    induction q using Quotient.inductionOn with | _ d =>
    by_cases h : NonV d
    · let hd := hNonV_disj d h
      exact ⟨Sum.inl (Quotient.mk _ (dartLiftCompl v d hd.1 hd.2)), by simp [ψ, h]⟩
    · dsimp only [NonV] at h; push Not at h; obtain ⟨e, hde, hev⟩ := h
      by_cases he0 : (⟨e, hev⟩ : Ev) = e₀
      · refine ⟨Sum.inl (Quotient.mk _ (firstDart e₀)), ?_⟩
        have hnot : ¬ NonV (dartInclCompl v (firstDart e₀)) := fun hnv ↦
          hnv e₀.val (M.sameFace_symm ⟨1, by simp [firstDart]⟩) e₀.property
        simp only [ψ, Sum.elim_inl, Quotient.lift_mk, hnot, ↓reduceIte]
        exact Quotient.sound (he0 ▸ hde.symm)
      · exact ⟨Sum.inr ⟨⟨e, hev⟩, he0⟩, Quotient.sound hde.symm⟩
  have hEv_sub : Fintype.card {e : Ev // e ≠ e₀} + 1 = Fintype.card Ev := by
    have hsum : Fintype.card {e : Ev // e = e₀} + Fintype.card {e : Ev // e ≠ e₀} =
        Fintype.card Ev := by
      rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl (· = e₀))
    have h1 : Fintype.card {e : Ev // e = e₀} = 1 := Fintype.card_unique
    omega
  have hF_count : TauCeti.orbitCount φH + (Fintype.card Ev - 1) =
      TauCeti.orbitCount M.facePerm := by
    have hcard := Nat.card_congr (Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩)
    rw [Nat.card_sum, ← TauCeti.orbitCount_def, ← TauCeti.orbitCount_def,
      Nat.card_eq_fintype_card] at hcard
    omega
  have hV_G : TauCeti.orbitCount M.rot = Fintype.card V :=
    M.orbitCount_rot_eq_card fun w ↦ by
      have hdeg := hG.two_le_degree_of_two w
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree w]; omega)
      exact ⟨u, (mem_neighborFinset G w u).mp hu⟩
  have hV_H : TauCeti.orbitCount ρH = Fintype.card ({v}ᶜ : Set V) := by
    have hfst_zpow : ∀ (k : ℤ) (d : H.Dart), ((ρH ^ k) d).fst = d.fst := fun k ↦
      Int.induction_on k (fun d ↦ by simp)
        (fun n ih d ↦ by rw [zpow_add_one, Perm.mul_apply, ih, hfst_H])
        (fun n ih d ↦ by rw [zpow_sub_one, Perm.mul_apply, ih]
                         simpa using (hfst_H (ρH⁻¹ d)).symm)
    let φV : Quotient (SameCycle.setoid ρH) → ({v}ᶜ : Set V) :=
      Quotient.lift (fun d : H.Dart ↦ d.fst) fun d₁ d₂ ⟨k, hk⟩ ↦ by rw [← hk, hfst_zpow]
    have hinj : Function.Injective φV := fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      exact Quotient.sound (hsame_H d₁ d₂ h)
    have hsurj : Function.Surjective φV := fun ⟨w, hw⟩ ↦ by
      obtain ⟨u, huv, hwu⟩ := hG.exists_adj_compl_of_two v w
      exact ⟨Quotient.mk _ ⟨(⟨w, hw⟩, ⟨u, huv⟩), hwu⟩, rfl⟩
    rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φV ⟨hinj, hsurj⟩),
      Nat.card_eq_fintype_card]
  have hV_card : Fintype.card ({v}ᶜ : Set V) + 1 = Fintype.card V := by
    have hsum : Fintype.card ({v} : Set V) + Fintype.card ({v}ᶜ : Set V) = Fintype.card V := by
      rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl (· ∈ ({v} : Set V)))
    have h1 : Fintype.card ({v} : Set V) = 1 := Fintype.card_unique
    omega
  have hD_card : Fintype.card G.Dart = Fintype.card H.Dart + 2 * Fintype.card Ev := by
    let θ : H.Dart ⊕ (Ev ⊕ Ev) → G.Dart :=
      Sum.elim (dartInclCompl v) (Sum.elim (fun e ↦ e.val) (fun e ↦ e.val.symm))
    have hinj : Function.Injective θ := by
      rintro (d₁ | (e₁ | e₁)) (d₂ | (e₂ | e₂)) h
      · exact congrArg Sum.inl (dartInclCompl_injective v h)
      · exact (d₁.fst.property ((congrArg (fun d : G.Dart ↦ d.fst) h).trans e₂.property)).elim
      · exact (d₁.snd.property ((congrArg (fun d : G.Dart ↦ d.snd) h).trans e₂.property)).elim
      · exact (d₂.fst.property ((congrArg (fun d : G.Dart ↦ d.fst) h.symm).trans e₁.property)).elim
      · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h)
      · exact (e₁.val.adj.ne
          (e₁.property.trans ((congrArg (fun d : G.Dart ↦ d.snd) h).trans e₂.property).symm)).elim
      · exact (d₂.snd.property ((congrArg (fun d : G.Dart ↦ d.snd) h.symm).trans e₁.property)).elim
      · exact (e₂.val.adj.ne
          (e₂.property.trans ((congrArg
              (fun d : G.Dart ↦ d.snd) h.symm).trans e₁.property).symm)).elim
      · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (by simpa [θ] using congrArg Dart.symm h))
    have hsurj : Function.Surjective θ := by
      intro d
      by_cases h1 : d.fst = v
      · exact ⟨Sum.inr (Sum.inl ⟨d, h1⟩), rfl⟩
      · by_cases h2 : d.snd = v
        · exact ⟨Sum.inr (Sum.inr ⟨d.symm, h2⟩), Dart.symm_symm d⟩
        · exact ⟨Sum.inl (dartLiftCompl v d h1 h2), dartInclCompl_dartLiftCompl v d h1 h2⟩
    have hc := Fintype.card_congr (Equiv.ofBijective θ ⟨hinj, hsurj⟩)
    rw [Fintype.card_sum, Fintype.card_sum, ← two_mul] at hc; exact hc.symm
  have hE_G : 2 * TauCeti.orbitCount G.dartSymmPerm = Fintype.card G.Dart := by
    simpa [Nat.card_eq_fintype_card] using (G.isPerfectMatching_dartSymmPerm).two_mul_orbitCount
  have hE_H : 2 * TauCeti.orbitCount αH = Fintype.card H.Dart := by
    simpa [Nat.card_eq_fintype_card] using (H.isPerfectMatching_dartSymmPerm).two_mul_orbitCount
  have h2 := M.euler_eq_two
  rw [TauCeti.orbitCount_mul_comm G.dartSymmPerm M.rot, Nat.card_eq_fintype_card] at h2
  change (TauCeti.orbitCount M.rot : ℤ) + TauCeti.orbitCount G.dartSymmPerm +
    TauCeti.orbitCount M.facePerm = (Fintype.card G.Dart : ℤ) + 2 at h2
  rw [TauCeti.orbitCount_mul_comm αH ρH, Nat.card_eq_fintype_card]
  change (TauCeti.orbitCount ρH : ℤ) + TauCeti.orbitCount αH + TauCeti.orbitCount φH =
    (Fintype.card H.Dart : ℤ) + 2
  omega

/-- Deleting a vertex `v` from a `2`-vertex-connected planar map `M` produces a `PlanarMap` on
`G.induce ({v}ᶜ : Set V)`. -/
noncomputable def PlanarMap.deleteVertex [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) (v : V) :
    PlanarMap (G.induce ({v}ᶜ : Set V)) where
  rot := deleteVertexRot M v
  rot_fst := deleteVertexRot_fst M v
  sameCycle_of_fst_eq := deleteVertexRot_sameCycle_of_fst_eq M v
  euler_eq_two := M.deleteVertex_euler_eq_two hG v

theorem PlanarMap.deleteVertex_rot [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) (v : V) :
    (M.deleteVertex hG v).rot = deleteVertexRot M v := rfl

theorem PlanarMap.deleteVertex_facePerm_of_snd_ne [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) {v : V}
    {d : (G.induce ({v}ᶜ : Set V)).Dart} (h : (M.facePerm (dartInclCompl v d)).snd ≠ v) :
    dartInclCompl v ((M.deleteVertex hG v).facePerm d) = M.facePerm (dartInclCompl v d) :=
  dartInclCompl_deleteVertexRot_of_snd_ne M (d := d.symm) h

theorem PlanarMap.deleteVertex_facePerm_of_snd_eq [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) {v : V}
    {d : (G.induce ({v}ᶜ : Set V)).Dart} (h : (M.facePerm (dartInclCompl v d)).snd = v) :
    dartInclCompl v ((M.deleteVertex hG v).facePerm d) =
      M.facePerm (M.facePerm (dartInclCompl v d)).symm :=
  dartInclCompl_deleteVertexRot_of_snd_eq M (d := d.symm) h

/-- Every face of `M` not incident to `v` is preserved identically in `M.deleteVertex hG v`. -/
theorem PlanarMap.deleteVertex_pow_facePerm_of_not_incident [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) {v : V}
    {d : (G.induce ({v}ᶜ : Set V)).Dart}
    (hnonV : ∀ e : G.Dart, M.SameFace (dartInclCompl v d) e → e.fst ≠ v) (n : ℕ) :
    dartInclCompl v (((M.deleteVertex hG v).facePerm ^ n) d) =
      (M.facePerm ^ n) (dartInclCompl v d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Perm.mul_apply (M.deleteVertex hG v).facePerm,
      Perm.mul_apply M.facePerm]
    have hsnd :
        (M.facePerm (dartInclCompl v (((M.deleteVertex hG v).facePerm ^ n) d))).snd ≠ v := by
      rw [ih, ← M.facePerm_fst]
      exact hnonV _ ⟨((n + 2 : ℕ) : ℤ), by
        rw [zpow_natCast, pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply]⟩
    rw [M.deleteVertex_facePerm_of_snd_ne hG hsnd, ih]

/-- For a dart `d` whose face in `M` is not incident to `v`, `SameFace` in `M.deleteVertex hG v`
agrees with `SameFace` in `M`. -/
theorem PlanarMap.deleteVertex_sameFace_of_not_incident [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) {v : V}
    {d₁ d₂ : (G.induce ({v}ᶜ : Set V)).Dart}
    (hnonV : ∀ e : G.Dart, M.SameFace (dartInclCompl v d₁) e → e.fst ≠ v) :
    (M.deleteVertex hG v).SameFace d₁ d₂ ↔
      M.SameFace (dartInclCompl v d₁) (dartInclCompl v d₂) := by
  let _ : Finite G.Dart := G.finite_dart
  let _ : Finite (G.induce ({v}ᶜ : Set V)).Dart := (G.induce ({v}ᶜ : Set V)).finite_dart
  constructor
  · intro hsc; obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    simpa [← M.deleteVertex_pow_facePerm_of_not_incident hG hnonV n] using
      congrArg (dartInclCompl v) hn
  · intro hsc; obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    refine ⟨(n : ℤ), dartInclCompl_injective v ?_⟩
    simpa [M.deleteVertex_pow_facePerm_of_not_incident hG hnonV n] using hn

/-- In `M.deleteVertex hG v`, the merged boundary face containing `M.facePerm e` (for any dart `e`
leaving `v`) consists precisely of those darts of `G - v` whose original face in `M` was incident
to `v`. -/
theorem PlanarMap.deleteVertex_mem_merged_iff [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 2) (M : PlanarMap G) {v : V} {e : G.Dart} (he : e.fst = v)
    (d : (G.induce ({v}ᶜ : Set V)).Dart) :
    let hdisj := M.facePerm_disjoint_of_fst_eq hG he
    (M.deleteVertex hG v).SameFace (dartLiftCompl v (M.facePerm e) hdisj.1 hdisj.2) d ↔
      ∃ e' : G.Dart, e'.fst = v ∧ M.SameFace (dartInclCompl v d) e' := by
  intro hdisj
  constructor
  · intro hsc; by_contra hnone; push Not at hnone
    have hnonV : ∀ a : G.Dart, M.SameFace (dartInclCompl v d) a → a.fst ≠ v := fun a ha hfv ↦
      hnone a hfv ha
    have hface := (M.deleteVertex_sameFace_of_not_incident hG hnonV).mp hsc.symm
    exact hnonV e (hface.trans (M.sameFace_symm ⟨1, by simp⟩)) he
  · rintro ⟨e', he', hde'⟩
    exact (deleteVertexFace_first_all hG M he he').trans
      (deleteVertexFace_seg_to_first hG M he' d hde')

end VertexDeletion

end SimpleGraph
