/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessFace

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.PerfectMatching

/-!
# $\mathbb{F}_2$ Graph Laplacian and Shank's Petrie–Laplacian Formula

This module develops the $\mathbb{F}_2$ vertex-to-edge coboundary operator, the $\mathbb{F}_2$ graph
Laplacian, Petrie-walk steps on spherical rotation maps, and Shank's Petrie–Laplacian theorem:

1. **Coboundary and $\mathbb{F}_2$ Laplacian (`coboundaryMap`, `laplacianZMod2`)**: defines
   `coboundaryMap H : (W → ZMod 2) →ₗ[ZMod 2] (H.edgeSet → ZMod 2)` and its composition
   `laplacianZMod2 H := (vertexBoundaryMap H).comp (coboundaryMap H)`, evaluates it vertexwise
   (`laplacianZMod2_apply`), and proves isomorphism invariance of its rank
   (`Iso.finrank_range_laplacianZMod2`).
2. **Shank's Petrie–Laplacian Formula (`RotationMap.petrieStep`,
   `orbitCount_petrieStep_add_two_mul_finrank_laplacianZMod2`)**: for any finite simple graph `H`
   without isolated vertices equipped with a spherical rotation map `ρ`, proves
   `orbitCount ρ.petrieStep + 2 * finrank (range (laplacianZMod2 H)) = 2 * Fintype.card W`.

## Main declarations

* `SimpleGraph.coboundaryMap`, `SimpleGraph.coboundaryMap_def`,
  `SimpleGraph.coboundaryMap_apply_pair`, `SimpleGraph.coboundaryMap_apply_dart`.
* `SimpleGraph.laplacianZMod2`, `SimpleGraph.laplacianZMod2_def`,
  `SimpleGraph.laplacianZMod2_apply`, `SimpleGraph.Iso.finrank_range_laplacianZMod2`.
* `SimpleGraph.RotationMap.petrieStep`, `SimpleGraph.RotationMap.petrieStep_def`,
  `SimpleGraph.RotationMap.petrieStep_apply`,
  `SimpleGraph.orbitCount_petrieStep_add_two_mul_finrank_laplacianZMod2`.

## References

* Meike Weiß, Alice C. Niemeyer, *Strong Embeddings of 3-Connected Cubic Planar Graphs on
  Surfaces of non-negative Euler Characteristic*, arXiv:2407.17972 (2024) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

universe u v

namespace SimpleGraph

open Equiv Equiv.Perm TauCeti

private lemma eq_of_sameCycle_step {α β : Type*} (π : Equiv.Perm α) (f : α → β)
    (hf : ∀ x, f (π x) = f x) {a b : α} (h : π.SameCycle a b) : f a = f b := by
  obtain ⟨n, rfl⟩ := h
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, hf]; exact ih
  | pred k ih =>
    have h1 := hf ((π ^ (-(k : ℤ) - 1)) a)
    have h2 : π ((π ^ (-(k : ℤ) - 1)) a) = (π ^ (-(k : ℤ))) a := by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by ring]
    rw [h2] at h1; exact ih.trans h1

section LaplacianAndPetrie

variable {W : Type u}

/-- The $\mathbb{F}_2$ vertex-to-edge coboundary operator `(W → ZMod 2) → (H.edgeSet → ZMod 2)`. -/
def coboundaryMap (H : SimpleGraph W) [Fintype W] [DecidableEq W] :
    (W → ZMod 2) →ₗ[ZMod 2] (H.edgeSet → ZMod 2) where
  toFun f e := ∑ w : W, if w ∈ (e : Sym2 W) then f w else 0
  map_add' f g := by
    ext e; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp
  map_smul' r f := by
    ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp

/-- Definitional formula for `coboundaryMap`. -/
theorem coboundaryMap_def (H : SimpleGraph W) [Fintype W] [DecidableEq W]
    (f : W → ZMod 2) (e : H.edgeSet) :
    coboundaryMap H f e = ∑ w : W, if w ∈ (e : Sym2 W) then f w else 0 := rfl

@[simp, grind =] theorem coboundaryMap_apply_pair (H : SimpleGraph W) [Fintype W] [DecidableEq W]
    (f : W → ZMod 2) {u v : W} (huv : H.Adj u v) :
    coboundaryMap H f ⟨s(u, v), huv⟩ = f u + f v := by
  rw [coboundaryMap_def, ← Finset.sum_filter]
  have hf : Finset.univ.filter (fun w : W ↦ w ∈ s(u, v)) = {u, v} := by ext w; simp [Sym2.mem_iff]
  rw [hf, Finset.sum_pair huv.ne]

@[simp, grind =] theorem coboundaryMap_apply_dart (H : SimpleGraph W) [Fintype W] [DecidableEq W]
    (f : W → ZMod 2) (d : H.Dart) :
    coboundaryMap H f ⟨d.edge, d.edge_mem⟩ = f d.fst + f d.snd :=
  coboundaryMap_apply_pair H f d.adj

/-- The $\mathbb{F}_2$ graph Laplacian `∂ ∘ ∂ᵀ : (W → ZMod 2) → (W → ZMod 2)`. -/
def laplacianZMod2 (H : SimpleGraph W) [Fintype W] [DecidableEq W] [DecidableRel H.Adj] :
    (W → ZMod 2) →ₗ[ZMod 2] (W → ZMod 2) :=
  (vertexBoundaryMap H).comp (coboundaryMap H)

/-- Definitional formula for `laplacianZMod2`. -/
theorem laplacianZMod2_def (H : SimpleGraph W) [Fintype W] [DecidableEq W] [DecidableRel H.Adj] :
    laplacianZMod2 H = (vertexBoundaryMap H).comp (coboundaryMap H) := rfl

private lemma sum_edgeSet_ite_mem_eq_sum_dart (H : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (u : W) (c : H.edgeSet → ZMod 2) :
    (∑ e : H.edgeSet, if u ∈ (e : Sym2 W) then c e else 0) =
      ∑ d : {d : H.Dart // d.fst = u}, c ⟨d.val.edge, d.val.edge_mem⟩ := by
  rw [← Finset.sum_filter]; symm
  refine Finset.sum_nbij (fun d ↦ ⟨d.val.edge, d.val.edge_mem⟩)
    (fun d _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (congrArg (· ∈ d.val.edge) d.property).mp (Sym2.mem_mk_left d.val.fst d.val.snd))
    (fun d₁ _ d₂ _ h ↦ Subtype.ext <| by
      rcases dart_eq_or_eq_symm_of_edge_eq (congrArg Subtype.val h) with h' | h'
      · exact h'
      · exfalso
        exact d₁.val.fst_ne_snd (d₁.property.trans (d₂.property.symm.trans (congrArg
            (·.snd) h').symm)))
    (fun ⟨e, he⟩ hm ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      induction e using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp hm with rfl | rfl
      · exact ⟨⟨⟨(u, b), he⟩, rfl⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨⟨(u, a), he.symm⟩, rfl⟩, Finset.mem_univ _, Subtype.ext Sym2.eq_swap⟩)
    (fun _ _ ↦ rfl)

/-- Explicit vertexwise evaluation of the $\mathbb{F}_2$ graph Laplacian `laplacianZMod2 H`. -/
@[simp, grind =] theorem laplacianZMod2_apply (H : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (f : W → ZMod 2) (u : W) :
    laplacianZMod2 H f u = (H.degree u : ZMod 2) * f u + ∑ v ∈ H.neighborFinset u, f v := by
  change (∑ e : H.edgeSet, if u ∈ (e : Sym2 W) then coboundaryMap H f e else 0) = _
  rw [sum_edgeSet_ite_mem_eq_sum_dart]
  have hterm : ∀ d : {d : H.Dart // d.fst = u},
      coboundaryMap H f ⟨d.val.edge, d.val.edge_mem⟩ = f u + f d.val.snd := fun d ↦ by
    rw [coboundaryMap_apply_dart]; exact congrArg (fun x ↦ f x + f d.val.snd) d.property
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  let eD : {d : H.Dart // d.fst = u} ≃ H.neighborFinset u :=
    { toFun := fun d ↦ ⟨d.val.snd, (H.mem_neighborFinset u _).mpr
          ((congrArg (fun x ↦ H.Adj x d.val.snd) d.property).mp d.val.adj)⟩
      invFun := fun v ↦ ⟨⟨(u, v.val), (H.mem_neighborFinset u v.val).mp v.property⟩, rfl⟩
      left_inv := fun d ↦ Subtype.ext (Dart.ext _ _ (Prod.ext d.property.symm rfl))
      right_inv := fun _ ↦ rfl }
  have hcard : Finset.univ.card (α := {d : H.Dart // d.fst = u}) = H.degree u := by
    rw [Finset.card_univ, Fintype.card_congr eD, Fintype.card_coe, H.card_neighborFinset_eq_degree]
  rw [hcard]; congr 1
  exact (Fintype.sum_equiv eD _ (fun v ↦ f v.val) (fun _ ↦ rfl)).trans (Finset.sum_coe_sort _ _)

/-- Graph isomorphisms preserve the $\mathbb{F}_2$-rank of `laplacianZMod2`. -/
theorem Iso.finrank_range_laplacianZMod2 {W₁ : Type u} {W₂ : Type v}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [Fintype W₁] [DecidableEq W₁] [DecidableRel H₁.Adj]
    [Fintype W₂] [DecidableEq W₂] [DecidableRel H₂.Adj] (e : H₁ ≃g H₂) :
    Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 H₁)) =
      Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 H₂)) := by
  let φ : (W₁ → ZMod 2) ≃ₗ[ZMod 2] (W₂ → ZMod 2) :=
    { toFun := fun f w ↦ f (e.symm w), invFun := fun g w ↦ g (e w),
      left_inv := fun _ ↦ funext fun _ ↦ by simp, right_inv := fun _ ↦ funext fun _ ↦ by simp,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hcomm : (laplacianZMod2 H₂).comp φ.toLinearMap =
      φ.toLinearMap.comp (laplacianZMod2 H₁) := by
    apply LinearMap.ext; intro f; apply funext; intro u
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, laplacianZMod2_apply]
    have hφ_def : ∀ (g : W₁ → ZMod 2) (w : W₂), φ g w = g (e.symm w) := fun _ _ ↦ rfl
    rw [hφ_def, hφ_def]
    simp_rw [hφ_def]
    let eNb : H₂.neighborFinset u ≃ H₁.neighborFinset (e.symm u) :=
      { toFun := fun v ↦ ⟨e.symm v.val, (H₁.mem_neighborFinset _ _).mpr
          (e.symm.map_adj_iff.mpr ((H₂.mem_neighborFinset _ _).mp v.property))⟩
        invFun := fun w ↦ ⟨e w.val, (H₂.mem_neighborFinset _ _).mpr
          (e.symm.map_adj_iff.mp (by simpa using (H₁.mem_neighborFinset _ _).mp w.property))⟩
        left_inv := fun v ↦ Subtype.ext (by simp)
        right_inv := fun w ↦ Subtype.ext (by simp) }
    have hnb : ∑ v ∈ H₂.neighborFinset u, f (e.symm v) =
        ∑ w ∈ H₁.neighborFinset (e.symm u), f w := by
      rw [← Finset.sum_coe_sort (H₂.neighborFinset u),
        ← Finset.sum_coe_sort (H₁.neighborFinset (e.symm u))]
      exact Fintype.sum_equiv eNb _ (fun w ↦ f w.val) (fun _ ↦ rfl)
    have hdeg : H₂.degree u = H₁.degree (e.symm u) := by
      rw [← H₂.card_neighborFinset_eq_degree, ← H₁.card_neighborFinset_eq_degree,
        ← Fintype.card_coe, ← Fintype.card_coe]; exact Fintype.card_congr eNb
    rw [hdeg, hnb, ← laplacianZMod2_apply H₁ f (e.symm u)]
  have hrng : LinearMap.range (laplacianZMod2 H₂) =
      (LinearMap.range (laplacianZMod2 H₁)).map φ.toLinearMap := by
    rw [← LinearMap.range_comp, ← hcomm, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  rw [hrng, LinearEquiv.finrank_map_eq]

/-- The Petrie-walk step permutation `ρ⁻¹ * α * ρ * α` on the darts of `H`. -/
def RotationMap.petrieStep {H : SimpleGraph W} (ρ : RotationMap H) : Equiv.Perm H.Dart :=
  ρ.rot⁻¹ * paDartSymm H * ρ.rot * paDartSymm H

/-- Definitional formula for `RotationMap.petrieStep`. -/
theorem RotationMap.petrieStep_def {H : SimpleGraph W} (ρ : RotationMap H) :
    ρ.petrieStep = ρ.rot⁻¹ * paDartSymm H * ρ.rot * paDartSymm H := rfl

@[simp, grind =] theorem RotationMap.petrieStep_apply {H : SimpleGraph W} (ρ : RotationMap H)
    (d : H.Dart) : ρ.petrieStep d = ρ.rot⁻¹ (ρ.rot d.symm).symm := rfl

private noncomputable def dotDualEquiv (α : Type*) [Fintype α] [DecidableEq α] :
    (α → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (α → ZMod 2) where
  toFun x :=
    { toFun := fun y ↦ ∑ i : α, x i * y i
      map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_left_comm, Finset.mul_sum] }
  invFun φ a := φ (Pi.single a 1)
  left_inv x := funext fun a ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  right_inv φ := by
    apply LinearMap.ext; intro y
    have hy : y = ∑ i : α, y i • Pi.single i (1 : ZMod 2) := by
      ext a; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    conv_rhs => rw [hy]
    simp only [map_sum, map_smul, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  map_add' _ _ := by ext y; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext y; simp [mul_assoc, Finset.mul_sum]

private lemma dotDualEquiv_apply {α : Type*} [Fintype α] [DecidableEq α]
    (x y : α → ZMod 2) : dotDualEquiv α x y = ∑ i : α, x i * y i := rfl

private lemma dotDualEquiv_coboundaryMap (H : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (f : W → ZMod 2) :
    dotDualEquiv H.edgeSet (coboundaryMap H f) =
      (vertexBoundaryMap H).dualMap (dotDualEquiv W f) := by
  apply LinearMap.ext; intro c
  rw [dotDualEquiv_apply, LinearMap.dualMap_apply, dotDualEquiv_apply]
  change (∑ e : H.edgeSet, (∑ w : W, if w ∈ (e : Sym2 W) then f w else 0) * c e) =
    ∑ w : W, f w * (∑ e : H.edgeSet, if w ∈ (e : Sym2 W) then c e else 0)
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> simp

private lemma mem_range_coboundaryMap_iff (H : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] (z : H.edgeSet → ZMod 2) :
    z ∈ LinearMap.range (coboundaryMap H) ↔
      ∀ c ∈ LinearMap.ker (vertexBoundaryMap H), ∑ e : H.edgeSet, z e * c e = 0 := by
  constructor
  · rintro ⟨f, rfl⟩ c hc
    have h0 := DFunLike.congr_fun (dotDualEquiv_coboundaryMap H f) c
    rw [dotDualEquiv_apply, LinearMap.dualMap_apply, LinearMap.mem_ker.mp hc, map_zero] at h0
    exact h0
  · intro hz
    have hann : dotDualEquiv H.edgeSet z ∈
        (LinearMap.ker (vertexBoundaryMap H)).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]; intro c hc; rw [dotDualEquiv_apply]; exact hz c hc
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hann
    obtain ⟨φ, hφ⟩ := hann
    refine ⟨(dotDualEquiv W).symm φ, (dotDualEquiv H.edgeSet).injective ?_⟩
    rw [dotDualEquiv_coboundaryMap, (dotDualEquiv W).apply_symm_apply, hφ]

private lemma finrank_range_coboundaryMap_add (H : SimpleGraph W) [Fintype W] [DecidableEq W] :
    Module.finrank (ZMod 2) (LinearMap.range (coboundaryMap H)) +
        Nat.card H.ConnectedComponent = Fintype.card W := by
  classical
  have _ : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk Quot.mk_surjective
  have _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let e : (H.ConnectedComponent → ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker (coboundaryMap H) :=
    { toFun := fun g ↦ ⟨fun w ↦ g (H.connectedComponentMk w), by
        rw [LinearMap.mem_ker]; ext ⟨s, hs⟩; induction s using Sym2.ind with | _ u v =>
        rw [coboundaryMap_apply_pair H _ hs, ConnectedComponent.sound (Adj.reachable hs)]
        exact CharTwo.add_self_eq_zero _⟩
      invFun := fun f c ↦ f.val c.exists_rep.choose
      left_inv := fun g ↦ funext fun c ↦
        congrArg g (c.exists_rep.choose_spec : H.connectedComponentMk c.exists_rep.choose = c)
      right_inv := fun f ↦ Subtype.ext <| funext fun w ↦ by
        obtain ⟨p⟩ := ConnectedComponent.exact (H.connectedComponentMk w).exists_rep.choose_spec
        have hconst : ∀ {a b : W}, H.Walk a b → f.val a = f.val b := fun q ↦ by
          induction q with
          | nil => rfl
          | @cons a b c hab _ ih =>
            have h0 := congrFun (LinearMap.mem_ker.mp f.property) ⟨s(a, b), hab⟩
            rw [coboundaryMap_apply_pair H f.val hab, Pi.zero_apply] at h0
            have h2 : ∀ u v : ZMod 2, u + v = 0 → u = v := by decide
            exact (h2 _ _ h0).trans ih
        exact hconst p
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrk := (coboundaryMap H).finrank_range_add_finrank_ker
  rw [← e.finrank_eq, Module.finrank_pi, Module.finrank_pi, ← Nat.card_eq_fintype_card] at hrk
  exact hrk

private lemma range_faceBoundaryMap_eq_ker_vertexBoundaryMap_of_isSpherical
    {H : SimpleGraph W} [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (hni : ∀ w : W, ∃ u : W, H.Adj w u) {ρ : RotationMap H} (hρ : ρ.IsSpherical) :
    LinearMap.range ρ.faceBoundaryMap = LinearMap.ker (vertexBoundaryMap H) := by
  classical
  have _ : Finite H.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite ρ.Face := Quotient.finite _; have _ : Fintype ρ.Face := Fintype.ofFinite _
  have _ : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk Quot.mk_surjective
  have _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hle : LinearMap.range ρ.faceBoundaryMap ≤ LinearMap.ker (vertexBoundaryMap H) := by
    rintro _ ⟨U, rfl⟩; exact ρ.vertexBoundaryMap_faceBoundaryMap U
  apply Submodule.eq_of_le_of_finrank_eq hle
  let compOfFace : ρ.Face → H.ConnectedComponent :=
    Quotient.lift (fun d ↦ H.connectedComponentMk d.fst) fun _ _ h ↦
      eq_of_sameCycle_step ρ.facePerm (fun d ↦ H.connectedComponentMk d.fst)
        (fun d ↦ by rw [ρ.fst_facePerm]; exact ConnectedComponent.sound d.adj.symm.reachable) h
  let eKer : (H.ConnectedComponent → ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker ρ.faceBoundaryMap :=
    { toFun := fun g ↦ ⟨fun f ↦ g (compOfFace f), by
        rw [LinearMap.mem_ker]; ext ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
        let d : H.Dart := ⟨(u, v), he⟩
        change ρ.faceBoundaryMap (fun f ↦ g (compOfFace f)) ⟨d.edge, d.edge_mem⟩ = 0
        rw [ρ.faceBoundaryMap_apply_dart, show compOfFace (ρ.faceOf d) =
          compOfFace (ρ.faceOf d.symm) from ConnectedComponent.sound d.adj.reachable]
        exact CharTwo.add_self_eq_zero _⟩
      invFun := fun U c ↦
        let w := c.exists_rep.choose
        U.val (ρ.faceOf ⟨(w, (hni w).choose), (hni w).choose_spec⟩)
      left_inv := fun g ↦ funext fun c ↦
        congrArg g (c.exists_rep.choose_spec : H.connectedComponentMk c.exists_rep.choose = c)
      right_inv := fun U ↦ Subtype.ext <| funext fun f ↦ by
        obtain ⟨d, rfl⟩ := Quotient.exists_rep f
        let w := (H.connectedComponentMk d.fst).exists_rep.choose
        let dw : H.Dart := ⟨(w, (hni w).choose), (hni w).choose_spec⟩
        obtain ⟨⟨g, hg⟩, hgd⟩ := (ρ.mem_orbit_closure_iff_reachable (d₁ := dw) (d₂ := d)).mpr
          (ConnectedComponent.exact (H.connectedComponentMk d.fst).exists_rep.choose_spec)
        rw [ρ.closure_rot_symm_eq_closure_facePerm_symm] at hg
        have hconst : ∀ {k : Equiv.Perm H.Dart},
            k ∈ Subgroup.closure ({ρ.facePerm, paDartSymm H} : Set (Equiv.Perm H.Dart)) →
            ∀ x : H.Dart, U.val (ρ.faceOf (k x)) = U.val (ρ.faceOf x) := fun hk ↦ by
          induction hk using Subgroup.closure_induction with
          | mem x hx =>
            intro y; rcases hx with rfl | rfl
            · rw [ρ.faceOf_facePerm]
            · have h0 := congrFun (LinearMap.mem_ker.mp U.property) ⟨y.edge, y.edge_mem⟩
              rw [ρ.faceBoundaryMap_apply_dart, Pi.zero_apply] at h0
              have h2 : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
              exact h2 _ _ h0
          | one => intro y; rfl
          | mul x y _ _ ihx ihy => intro z; exact (ihx (y z)).trans (ihy z)
          | inv x _ ihx => intro y; have h := ihx (x⁻¹ y); simp at h; exact h.symm
        change g dw = d at hgd; change U.val (ρ.faceOf dw) = U.val (ρ.faceOf d)
        rw [← hgd]; exact (hconst hg dw).symm
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hker_face : Module.finrank (ZMod 2) (LinearMap.ker ρ.faceBoundaryMap) =
      Nat.card H.ConnectedComponent := by
    rw [← eKer.finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]
  have horb_c : Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure ({ρ.rot, paDartSymm H} : Set (Equiv.Perm H.Dart))) H.Dart) =
      Nat.card H.ConnectedComponent := by
    let ψ : MulAction.orbitRel.Quotient
        (Subgroup.closure ({ρ.rot, paDartSymm H} : Set (Equiv.Perm H.Dart))) H.Dart →
        H.ConnectedComponent :=
      Quotient.lift (fun d ↦ H.connectedComponentMk d.fst) fun _ _ h ↦
        (ConnectedComponent.sound ((ρ.mem_orbit_closure_iff_reachable).mp h)).symm
    refine Nat.card_congr (Equiv.ofBijective ψ ⟨fun q₁ q₂ h ↦ ?_, fun c ↦ ?_⟩)
    · induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      exact Quotient.sound
        ((ρ.mem_orbit_closure_iff_reachable).mpr (ConnectedComponent.exact h.symm))
    · obtain ⟨w, hw⟩ := c.exists_rep; obtain ⟨u, hu⟩ := hni w
      exact ⟨Quotient.mk _ ⟨(w, u), hu⟩, hw⟩
  have hS : orbitCount ρ.rot + orbitCount (paDartSymm H) + orbitCount ρ.facePerm =
      Nat.card H.Dart + 2 * Nat.card H.ConnectedComponent := by
    have h := hρ; change _ = _ + 2 * _ at h; rwa [horb_c] at h
  rw [ρ.orbitCount_rot_eq_card hni, RotationMap.orbitCount_dartSymmPerm_eq_card_edgeSet H,
    ← RotationMap.two_mul_card_edgeSet_eq_card_dart H] at hS
  have hF : orbitCount ρ.facePerm = Nat.card ρ.Face := orbitCount_def ρ.facePerm
  have hrk_face := ρ.faceBoundaryMap.finrank_range_add_finrank_ker
  rw [hker_face, Module.finrank_pi, ← Nat.card_eq_fintype_card] at hrk_face
  have hcomp : (dotDualEquiv H.edgeSet).toLinearMap.comp (coboundaryMap H) =
      (vertexBoundaryMap H).dualMap.comp (dotDualEquiv W).toLinearMap := by
    apply LinearMap.ext; intro f; exact dotDualEquiv_coboundaryMap H f
  have hdim : Module.finrank (ZMod 2) (LinearMap.range (coboundaryMap H)) =
      Module.finrank (ZMod 2) (LinearMap.range (vertexBoundaryMap H)) := by
    have hr1 : LinearMap.range ((dotDualEquiv H.edgeSet).toLinearMap.comp (coboundaryMap H)) =
        (LinearMap.range (coboundaryMap H)).map (dotDualEquiv H.edgeSet).toLinearMap :=
      LinearMap.range_comp _ _
    have hr2 : LinearMap.range ((vertexBoundaryMap H).dualMap.comp (dotDualEquiv W).toLinearMap) =
        LinearMap.range (vertexBoundaryMap H).dualMap := by
      rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    rw [← (dotDualEquiv H.edgeSet).finrank_map_eq, ← hr1, hcomp, hr2,
      LinearMap.finrank_range_dualMap_eq_finrank_range]
  have hrkB := (vertexBoundaryMap H).finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hrkB
  have hcb := finrank_range_coboundaryMap_add H
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hS
  omega

private def petrieRevPerm (H : SimpleGraph W) : Equiv.Perm (H.Dart × Bool) where
  toFun p := (p.1.symm, p.2); invFun p := (p.1.symm, p.2)
  left_inv p := by simp
  right_inv p := by simp

private def petrieFacePerm {H : SimpleGraph W} (ρ : RotationMap H) :
    Equiv.Perm (H.Dart × Bool) where
  toFun p := (if p.2 then ρ.rot p.1.symm else ρ.rot⁻¹ p.1.symm, !p.2)
  invFun p := ((if p.2 then ρ.rot p.1 else ρ.rot⁻¹ p.1).symm, !p.2)
  left_inv := fun ⟨d, κ⟩ ↦ by cases κ <;> simp
  right_inv := fun ⟨d, κ⟩ ↦ by cases κ <;> simp

private lemma orbitCount_petrieFacePerm_eq {H : SimpleGraph W} (ρ : RotationMap H) :
    orbitCount (petrieFacePerm ρ) = orbitCount ρ.petrieStep := by
  let σ := petrieFacePerm ρ
  have h2step : ∀ d : H.Dart, (σ ^ 2) (d, true) = (ρ.petrieStep d, true) := fun d ↦ by
    change σ (σ (d, true)) = _; simp [σ, petrieFacePerm, RotationMap.petrieStep_apply]
  have heven : ∀ (k : ℤ) (d : H.Dart), (σ ^ (2 * k)) (d, true) = ((ρ.petrieStep ^ k) d, true) := by
    intro k d
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [mul_add, mul_one, add_comm (2 * (n : ℤ)) 2, zpow_add, Equiv.Perm.mul_apply, ih,
        show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, h2step, add_comm (n : ℤ) 1,
        zpow_add, zpow_one, Equiv.Perm.mul_apply]
    | pred n ih =>
      rw [mul_sub, mul_one, sub_eq_add_neg, add_comm (2 * -(n : ℤ)) (-2), zpow_add, zpow_neg,
        Equiv.Perm.mul_apply, ih]
      apply (σ ^ (2 : ℤ)).injective
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
        show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, h2step, sub_eq_add_neg,
        add_comm (-(n : ℤ)), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      congr 1; exact (ρ.petrieStep.apply_symm_apply _).symm
  have hodd : ∀ (k : ℤ) (d : H.Dart), ((σ ^ (2 * k + 1)) (d, true)).2 = false := fun k d ↦ by
    rw [add_comm (2 * k) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, heven]; rfl
  let f : Quotient (SameCycle.setoid ρ.petrieStep) → Quotient (SameCycle.setoid σ) :=
    Quotient.lift (fun d ↦ Quotient.mk _ (d, true)) fun _ _ ⟨k, hk⟩ ↦
      Quotient.sound ⟨2 * k, by rw [heven, hk]⟩
  rw [orbitCount_def, orbitCount_def]
  refine (Nat.card_congr (Equiv.ofBijective f ⟨fun q₁ q₂ h ↦ ?_, fun q ↦ ?_⟩)).symm
  · induction q₁ using Quotient.inductionOn with | _ d₁ =>
    induction q₂ using Quotient.inductionOn with | _ d₂ =>
    obtain ⟨n, hn⟩ := Quotient.exact h; rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, heven] at hn; exact Quotient.sound ⟨k, congrArg Prod.fst hn⟩
    · have hf := congrArg Prod.snd hn; rw [hodd] at hf; exact (Bool.false_ne_true hf).elim
  · induction q using Quotient.inductionOn with | _ p =>
    rcases p with ⟨d, κ⟩; cases κ
    · refine ⟨Quotient.mk _ (σ⁻¹ (d, false)).1, Quotient.sound ⟨1, ?_⟩⟩
      change σ ((σ⁻¹ (d, false)).1, true) = (d, false)
      have h2 : (σ⁻¹ (d, false)).2 = true := rfl
      rw [← h2, Prod.mk.eta]; exact σ.apply_symm_apply (d, false)
    · exact ⟨Quotient.mk _ d, rfl⟩

/-- **Shank's Petrie–Laplacian Formula**: for any finite simple graph `H` without isolated vertices
equipped with a spherical rotation map `ρ`,
`orbitCount ρ.petrieStep + 2 * finrank (range (laplacianZMod2 H)) = 2 * Fintype.card W`. -/
theorem orbitCount_petrieStep_add_two_mul_finrank_laplacianZMod2
    {H : SimpleGraph W} [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (hni : ∀ w : W, ∃ u : W, H.Adj w u) {ρ : RotationMap H} (hρ : ρ.IsSpherical) :
    orbitCount ρ.petrieStep +
        2 * Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 H)) = 2 * Fintype.card W := by
  classical
  have _ : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk Quot.mk_surjective
  have _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let σ := petrieFacePerm ρ; let τ := petrieRevPerm H
  have hτ_inv : Function.Involutive τ := fun ⟨d, _⟩ ↦ Prod.ext (Dart.symm_symm d) rfl
  have hconj : τ * σ * τ⁻¹ = σ⁻¹ := by
    have hti : τ⁻¹ = τ := inv_eq_of_mul_eq_one_right (Equiv.Perm.ext fun x ↦ hτ_inv x)
    rw [hti]; ext ⟨d, κ⟩ : 1
    simp only [Equiv.Perm.mul_apply, τ, σ, petrieRevPerm, petrieFacePerm]
    cases κ <;> rfl
  have hzpow : ∀ (m : ℤ) (q : H.Dart × Bool), τ ((σ ^ m) q) = (σ ^ (-m)) (τ q) := fun m q ↦ by
    have hc : τ * σ ^ m * τ⁻¹ = σ ^ (-m) := by rw [← conj_zpow, hconj, inv_zpow, zpow_neg]
    simpa [Equiv.Perm.mul_apply, hτ_inv q] using congrFun (congrArg DFunLike.coe hc) (τ q)
  have hnot_sc : ∀ p : H.Dart × Bool, ¬ σ.SameCycle p (τ p) := by
    rintro p ⟨n, hn⟩; rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hfix : τ ((σ ^ k) p) = (σ ^ k) p := by
        rw [hzpow, ← hn, ← Equiv.Perm.mul_apply, ← zpow_add, show -k + (k + k) = k by omega]
      exact ((σ ^ k) p).1.symm_ne (congrArg Prod.fst hfix)
    · have hfix : σ (τ ((σ ^ (k + 1)) p)) = (σ ^ (k + 1)) p := by
        have h1 : (σ ^ (-(k + 1))) ((σ ^ (2 * k + 1)) p) = (σ ^ (-(k + 1) + (2 * k + 1))) p := by
          rw [← Equiv.Perm.mul_apply, ← zpow_add]
        have h2 : -(k + 1) + (2 * k + 1) = k := by ring
        rw [hzpow, ← hn, h1, h2, add_comm k 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      have hsnd := congrArg Prod.snd hfix
      rw [show (σ (τ ((σ ^ (k + 1)) p))).2 = !((σ ^ (k + 1)) p).2 from rfl] at hsnd
      cases h : ((σ ^ (k + 1)) p).2 <;> simp_all
  let D_P := Quotient (SameCycle.setoid σ)
  let revD : Equiv.Perm D_P :=
    { toFun := Quotient.map' τ fun p q ⟨n, hn⟩ ↦ ⟨-n, by rw [← hn, hzpow]⟩
      invFun := Quotient.map' τ fun p q ⟨n, hn⟩ ↦ ⟨-n, by rw [← hn, hzpow]⟩
      left_inv := fun q ↦ Quotient.inductionOn q fun p ↦ congrArg (Quotient.mk _) (hτ_inv p)
      right_inv := fun q ↦ Quotient.inductionOn q fun p ↦ congrArg (Quotient.mk _) (hτ_inv p) }
  have _ : Finite D_P := Quotient.finite _; have _ : Fintype D_P := Fintype.ofFinite _
  have hpm : TauCeti.IsPerfectMatching revD := TauCeti.isPerfectMatching_iff.mpr
    ⟨fun q ↦ Quotient.inductionOn q fun p ↦ congrArg (Quotient.mk _) (hτ_inv p),
      fun q ↦ Quotient.inductionOn q fun p h ↦ hnot_sc p (Quotient.exact h).symm⟩
  let F_P := Quotient (SameCycle.setoid revD)
  have _ : Finite F_P := Quotient.finite _; have _ : Fintype F_P := Fintype.ofFinite _
  have h2FP : 2 * Fintype.card F_P = orbitCount ρ.petrieStep := by
    rw [← Nat.card_eq_fintype_card, ← orbitCount_def, hpm.two_mul_orbitCount,
      ← orbitCount_def σ, orbitCount_petrieFacePerm_eq]
  let petrieSpace : Submodule (ZMod 2) (H.Dart × Bool → ZMod 2) :=
    { carrier := {p | ∀ q, p (τ q) = p q ∧ p (σ q) = p q}
      zero_mem' := fun _ ↦ ⟨rfl, rfl⟩
      add_mem' := fun hp₁ hp₂ q ↦ ⟨by simp [(hp₁ q).1, (hp₂ q).1], by simp [(hp₁ q).2, (hp₂ q).2]⟩
      smul_mem' := fun r _ hp q ↦ ⟨by simp [(hp q).1], by simp [(hp q).2]⟩ }
  let ePS : (F_P → ZMod 2) ≃ₗ[ZMod 2] petrieSpace :=
    { toFun := fun g ↦ ⟨fun q ↦ g (Quotient.mk _ (Quotient.mk _ q)), fun q ↦
        ⟨congrArg g (Quotient.sound ⟨1, rfl⟩), congrArg (g ∘ Quotient.mk _)
          (Quotient.sound ⟨-1, by simp⟩)⟩⟩
      invFun := fun p ↦ Quotient.lift
        (Quotient.lift p.val fun _ _ h ↦ eq_of_sameCycle_step σ p.val (fun q ↦ (p.property q).2) h)
        fun _ _ h ↦ eq_of_sameCycle_step revD _ (fun f ↦ Quotient.inductionOn f fun q ↦
          (p.property q).1) h
      left_inv := fun _ ↦ funext fun q ↦ Quotient.inductionOn q fun f ↦
        Quotient.inductionOn f fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let petriePhi : petrieSpace →ₗ[ZMod 2] (H.edgeSet → ZMod 2) :=
    { toFun := fun p e ↦ p.val (chooseDart e, true) + p.val (chooseDart e, false)
      map_add' := fun _ _ ↦ by ext e; simp only [Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        ext e; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hphi_dart : ∀ (p : petrieSpace) (d : H.Dart),
      petriePhi p ⟨d.edge, d.edge_mem⟩ = p.val (d, true) + p.val (d, false) := fun p d ↦ by
    change p.val (chooseDart ⟨d.edge, d.edge_mem⟩, true) +
      p.val (chooseDart ⟨d.edge, d.edge_mem⟩, false) = _
    rcases dart_eq_or_eq_symm_of_edge_eq (chooseDart_edge ⟨d.edge, d.edge_mem⟩) with h | h
    · rw [h]
    · rw [h]; exact congrArg₂ (· + ·) (p.property (d, true)).1 (p.property (d, false)).1
  let S_bic : Submodule (ZMod 2) (H.edgeSet → ZMod 2) :=
    LinearMap.ker (vertexBoundaryMap H) ⊓ LinearMap.range (coboundaryMap H)
  have hrange_phi : LinearMap.range petriePhi = S_bic := by
    apply le_antisymm
    · rintro _ ⟨p, rfl⟩; refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · rw [LinearMap.mem_ker]; ext v
        change (∑ e : H.edgeSet, if v ∈ (e : Sym2 W) then petriePhi p e else 0) = 0
        rw [sum_edgeSet_ite_mem_eq_sum_dart]; simp_rw [hphi_dart, Finset.sum_add_distrib]
        let eRot : {d : H.Dart // d.fst = v} ≃ {d : H.Dart // d.fst = v} :=
          { toFun := fun d ↦ ⟨ρ.rot d.val, (ρ.fst_rot d.val).trans d.property⟩
            invFun := fun d ↦ ⟨ρ.rot⁻¹ d.val, (ρ.fst_rot_inv d.val).trans d.property⟩
            left_inv := fun d ↦ Subtype.ext (ρ.rot.left_inv d.val)
            right_inv := fun d ↦ Subtype.ext (ρ.rot.right_inv d.val) }
        have hrot_term : ∀ d : H.Dart, p.val (d, true) = p.val (ρ.rot d, false) := fun d ↦
          ((p.property (d, true)).1).symm.trans ((p.property (d.symm, true)).2).symm
        calc (∑ d : {d : H.Dart // d.fst = v}, p.val (d.val, true)) +
              (∑ d : {d : H.Dart // d.fst = v}, p.val (d.val, false))
            = (∑ d : {d : H.Dart // d.fst = v}, p.val ((eRot d).val, false)) +
              (∑ d : {d : H.Dart // d.fst = v}, p.val (d.val, false)) := by
                congr 1; exact Finset.sum_congr rfl fun d _ ↦ hrot_term d.val
          _ = (∑ d : {d : H.Dart // d.fst = v}, p.val (d.val, false)) +
              (∑ d : {d : H.Dart // d.fst = v}, p.val (d.val, false)) := by
                congr 1; exact Fintype.sum_equiv eRot _ (fun d ↦ p.val (d.val, false)) (fun _ ↦ rfl)
          _ = 0 := CharTwo.add_self_eq_zero _
      · rw [mem_range_coboundaryMap_iff]; intro c hc
        rw [← range_faceBoundaryMap_eq_ker_vertexBoundaryMap_of_isSpherical hni hρ] at hc
        obtain ⟨U, rfl⟩ := hc
        let φ : Bool × H.edgeSet ≃ H.Dart :=
          { toFun := fun b ↦ if b.1 then chooseDart b.2 else (chooseDart b.2).symm
            invFun := fun d ↦ (d = chooseDart ⟨d.edge, d.edge_mem⟩, ⟨d.edge, d.edge_mem⟩)
            left_inv := fun ⟨b, e⟩ ↦ by
              cases b
              · have he' : (⟨(chooseDart e).symm.edge, (chooseDart e).symm.edge_mem⟩ :
                    H.edgeSet) = e := Subtype.ext ((Dart.edge_symm _).trans (chooseDart_edge e))
                refine Prod.ext ?_ he'
                simp only [Bool.false_eq_true, ↓reduceIte, he', decide_eq_false_iff_not]
                exact (chooseDart e).symm_ne
              · have he' : (⟨(chooseDart e).edge, (chooseDart e).edge_mem⟩ : H.edgeSet) = e :=
                  Subtype.ext (chooseDart_edge e)
                refine Prod.ext ?_ he'
                simp only [↓reduceIte, he', decide_true]
            right_inv := fun d ↦ by
              rcases dart_eq_or_eq_symm_of_edge_eq (chooseDart_edge ⟨d.edge, d.edge_mem⟩) with
                  h | h
              · simp only [h, decide_true, ↓reduceIte]
              · dsimp only; rw [h]; simp [d.symm_ne.symm] }
        have hsum_dart : (∑ e : H.edgeSet, petriePhi p e * ρ.faceBoundaryMap U e) =
            ∑ d : H.Dart, (p.val (d, true) + p.val (d, false)) * U (ρ.faceOf d) := by
          rw [← Fintype.sum_equiv φ _ (fun d ↦ (p.val (d, true) +
              p.val (d, false)) * U (ρ.faceOf d))
            (fun _ ↦ rfl), Fintype.sum_prod_type, Fintype.sum_bool]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          have hφt : φ (true, e) = chooseDart e := rfl
          have hφf : φ (false, e) = (chooseDart e).symm := rfl
          have he1 : (⟨(chooseDart e).edge, (chooseDart e).edge_mem⟩ : H.edgeSet) = e :=
            Subtype.ext (chooseDart_edge e)
          have he2 : (⟨(chooseDart e).symm.edge, (chooseDart e).symm.edge_mem⟩ : H.edgeSet) = e :=
            Subtype.ext ((Dart.edge_symm _).trans (chooseDart_edge e))
          have hfb : ρ.faceBoundaryMap U e =
              U (ρ.faceOf (chooseDart e)) + U (ρ.faceOf (chooseDart e).symm) := by
            conv_lhs => rw [← he1]
            exact ρ.faceBoundaryMap_apply_dart U (chooseDart e)
          rw [hφt, hφf, ← hphi_dart p (chooseDart e), ← hphi_dart p (chooseDart e).symm,
            he1, he2, hfb, mul_add]
        rw [hsum_dart]; simp_rw [add_mul, Finset.sum_add_distrib]
        have ht_f : ∀ d : H.Dart, p.val (d, true) * U (ρ.faceOf d) =
            p.val (ρ.facePerm d, false) * U (ρ.faceOf (ρ.facePerm d)) := fun d ↦ by
          have h2 : p.val (ρ.rot d.symm, false) = p.val (d, true) := (p.property (d, true)).2
          rw [ρ.facePerm_apply, h2, ← ρ.facePerm_apply, ρ.faceOf_facePerm]
        have h1 : (∑ d : H.Dart, p.val (d, true) * U (ρ.faceOf d)) =
            ∑ d : H.Dart, p.val (d, false) * U (ρ.faceOf d) := by
          trans (∑ d : H.Dart, p.val (ρ.facePerm d, false) * U (ρ.faceOf (ρ.facePerm d)))
          · exact Finset.sum_congr rfl fun d _ ↦ ht_f d
          · exact Fintype.sum_equiv ρ.facePerm _ (fun d ↦ p.val (d, false) * U (ρ.faceOf d))
              (fun _ ↦ rfl)
        rw [h1]; exact CharTwo.add_self_eq_zero _
    · rintro z ⟨hz_ker, hz_cb⟩
      rw [← range_faceBoundaryMap_eq_ker_vertexBoundaryMap_of_isSpherical hni hρ] at hz_ker
      obtain ⟨y, hy⟩ := hz_ker; obtain ⟨x, hx⟩ := hz_cb
      have hxy : ∀ d : H.Dart,
          x d.fst + x d.snd = y (ρ.faceOf d) + y (ρ.faceOf d.symm) := fun d ↦ by
        rw [← coboundaryMap_apply_dart H x d, hx, ← hy, ρ.faceBoundaryMap_apply_dart]
      have h2 : ∀ a b c d : ZMod 2, a + b = c + d → b + c = a + d := by decide
      let p₀ : H.Dart × Bool → ZMod 2 := fun q ↦
        if q.2 then x q.1.fst + y (ρ.faceOf q.1.symm) else x q.1.fst + y (ρ.faceOf q.1)
      have hp₀ : p₀ ∈ petrieSpace := fun ⟨d, κ⟩ ↦ by
        have hxy' : x d.fst + x d.snd = y (ρ.faceOf d.symm) + y (ρ.faceOf d) :=
          (hxy d).trans (add_comm _ _)
        refine ⟨?_, ?_⟩
        · cases κ
          · rw [show τ (d, false) = (d.symm, false) from rfl]; exact h2 _ _ _ _ hxy'
          · rw [show τ (d, true) = (d.symm, true) from rfl]; exact h2 _ _ _ _ (hxy d)
        · cases κ
          · rw [show σ (d, false) = (ρ.rot⁻¹ d.symm, true) from rfl]
            have hf : ρ.faceOf (ρ.rot⁻¹ d.symm).symm = ρ.faceOf d.symm := by
              simpa using (ρ.faceOf_rot_symm (ρ.rot⁻¹ d.symm)).symm
            change x (ρ.rot⁻¹ d.symm).fst + y (ρ.faceOf (ρ.rot⁻¹ d.symm).symm) =
              x d.fst + y (ρ.faceOf d)
            rw [ρ.fst_rot_inv, Dart.fst_symm, hf]; exact h2 _ _ _ _ hxy'
          · rw [show σ (d, true) = (ρ.rot d.symm, false) from rfl]
            change x (ρ.rot d.symm).fst + y (ρ.faceOf (ρ.rot d.symm)) =
              x d.fst + y (ρ.faceOf d.symm)
            rw [ρ.fst_rot, Dart.fst_symm, ρ.faceOf_rot_symm, Dart.symm_symm]
            exact h2 _ _ _ _ (hxy d)
      refine ⟨⟨p₀, hp₀⟩, ?_⟩; ext ⟨e, he⟩
      let hch := chooseDart ⟨e, he⟩
      have he_eq : hch.edge = e := chooseDart_edge ⟨e, he⟩
      change (x hch.fst + y (ρ.faceOf hch.symm)) + (x hch.fst + y (ρ.faceOf hch)) = z ⟨e, he⟩
      rw [← hy, show (⟨e, he⟩ : H.edgeSet) = ⟨hch.edge, hch.edge_mem⟩ from Subtype.ext he_eq.symm,
        ρ.faceBoundaryMap_apply_dart]
      calc (x hch.fst + y (ρ.faceOf hch.symm)) + (x hch.fst + y (ρ.faceOf hch))
          = (x hch.fst + x hch.fst) + (y (ρ.faceOf hch) + y (ρ.faceOf hch.symm)) := by ring
        _ = y (ρ.faceOf hch) + y (ρ.faceOf hch.symm) := by rw [CharTwo.add_self_eq_zero, zero_add]
  let eKerPhi : (H.ConnectedComponent → ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker petriePhi :=
    { toFun := fun g ↦ ⟨⟨fun q ↦ g (H.connectedComponentMk q.1.fst), fun ⟨d, κ⟩ ↦ by
        refine ⟨by change g (H.connectedComponentMk d.snd) = g (H.connectedComponentMk d.fst)
                   exact congrArg g (ConnectedComponent.sound d.adj.symm.reachable), ?_⟩
        cases κ
        · rw [show σ (d, false) = (ρ.rot⁻¹ d.symm, true) from rfl]
          change g (H.connectedComponentMk (ρ.rot⁻¹ d.symm).fst) = g (H.connectedComponentMk d.fst)
          rw [ρ.fst_rot_inv, Dart.fst_symm]
          exact congrArg g (ConnectedComponent.sound d.adj.symm.reachable)
        · rw [show σ (d, true) = (ρ.rot d.symm, false) from rfl]
          change g (H.connectedComponentMk (ρ.rot d.symm).fst) = g (H.connectedComponentMk d.fst)
          rw [ρ.fst_rot, Dart.fst_symm]
          exact congrArg g (ConnectedComponent.sound d.adj.symm.reachable)⟩, by
        rw [LinearMap.mem_ker]; ext e; exact CharTwo.add_self_eq_zero _⟩
      invFun := fun p c ↦
        let w := c.exists_rep.choose
        p.val.val (⟨(w, (hni w).choose), (hni w).choose_spec⟩, true)
      left_inv := fun g ↦ funext fun c ↦
        congrArg g (c.exists_rep.choose_spec : H.connectedComponentMk c.exists_rep.choose = c)
      right_inv := fun p ↦ Subtype.ext <| Subtype.ext <| funext fun ⟨d, κ⟩ ↦ by
        have htf : ∀ x : H.Dart, p.val.val (x, true) = p.val.val (x, false) := fun x ↦ by
          have h0 := congrFun (LinearMap.mem_ker.mp p.property) ⟨x.edge, x.edge_mem⟩
          rw [Pi.zero_apply, hphi_dart] at h0
          have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
          exact h2 _ _ h0
        let w := (H.connectedComponentMk d.fst).exists_rep.choose
        let dw : H.Dart := ⟨(w, (hni w).choose), (hni w).choose_spec⟩
        obtain ⟨⟨g, hg⟩, hgd⟩ := (ρ.mem_orbit_closure_iff_reachable (d₁ := dw) (d₂ := d)).mpr
          (ConnectedComponent.exact (H.connectedComponentMk d.fst).exists_rep.choose_spec)
        have hconst : ∀ {k : Equiv.Perm H.Dart},
            k ∈ Subgroup.closure ({ρ.rot, paDartSymm H} : Set (Equiv.Perm H.Dart)) →
            ∀ x : H.Dart, p.val.val (k x, true) = p.val.val (x, true) := fun hk ↦ by
          induction hk using Subgroup.closure_induction with
          | mem x hx =>
            intro y; rcases hx with rfl | rfl
            · have h1 := (p.val.property (y, true)).1; have h2 := (p.val.property (y.symm, true)).2
              change p.val.val (y.symm, true) = p.val.val (y, true) at h1
              change p.val.val (ρ.rot y, false) = p.val.val (y.symm, true) at h2
              rw [htf (ρ.rot y), h2, h1]
            · exact (p.val.property (y, true)).1
          | one => intro y; rfl
          | mul x y _ _ ihx ihy => intro z; exact (ihx (y z)).trans (ihy z)
          | inv x _ ihx => intro y; have h := ihx (x⁻¹ y); simp at h; exact h.symm
        have hdg : p.val.val (d, true) = p.val.val (dw, true) := by
          change g dw = d at hgd; rw [← hgd]; exact hconst hg dw
        cases κ <;> [exact ((htf d).symm.trans hdg).symm; exact hdg.symm]
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrk_phi := petriePhi.finrank_range_add_finrank_ker
  rw [hrange_phi, ← eKerPhi.finrank_eq, Module.finrank_pi] at hrk_phi
  let B_res := (vertexBoundaryMap H).domRestrict (LinearMap.range (coboundaryMap H))
  have hrng_res : LinearMap.range B_res = LinearMap.range (laplacianZMod2 H) := by
    ext y; simp [B_res, laplacianZMod2_def]
  let eKerRes : LinearMap.ker B_res ≃ₗ[ZMod 2] S_bic :=
    { toFun := fun ⟨⟨x, hx⟩, hker⟩ ↦ ⟨x, hker, hx⟩, invFun := fun ⟨x, hker, hx⟩ ↦ ⟨⟨x, hx⟩, hker⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrk_res := B_res.finrank_range_add_finrank_ker
  rw [hrng_res, eKerRes.finrank_eq] at hrk_res
  have hcb := finrank_range_coboundaryMap_add H; rw [Nat.card_eq_fintype_card] at hcb
  have hps : Module.finrank (ZMod 2) petrieSpace = Fintype.card F_P := by
    rw [← ePS.finrank_eq, Module.finrank_pi]
  omega

end LaplacianAndPetrie

end SimpleGraph
