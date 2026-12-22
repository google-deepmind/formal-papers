/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.RibbonGraph.Surgery
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Partial-Dual Genus Polynomial of Finite Ribbon Graphs

This module defines the partial-dual genus polynomial `PaperLib.RibbonGraph.partialDualGenusPoly`
of an uncolored finite ribbon graph (`PaperLib.RibbonGraph`), introduces quotient-free dart-subset
partial duality (`PaperLib.RibbonGraph.partialDualDarts`), and proves its fundamental structural
properties: value at `1`, coefficient interpretation, invariance under dart-permutation equivalences
across universes, ribbon-graph isomorphisms, partial duality, and Poincaré duality, as well as
multiplicativity under vertex-gluing ribbon join and summation over half-edge dart subsets.

## Main declarations

* `PaperLib.RibbonGraph.dartSubsetInv`, `PaperLib.RibbonGraph.dartSubsetInv_apply`,
  `PaperLib.RibbonGraph.dartSubsetInv_eq_edgeSubsetInv`,
  `PaperLib.RibbonGraph.partialDualDarts`, `PaperLib.RibbonGraph.partialDualDarts_eq_partialDual`:
  quotient-free dart-subset partial duality agreeing with `partialDual (S.image edgeOf)`.
* `PaperLib.RibbonGraph.partialDualGenusPoly`, `PaperLib.RibbonGraph.partialDualGenusPoly_def`,
  `PaperLib.RibbonGraph.eval_one_partialDualGenusPoly`,
  `PaperLib.RibbonGraph.coeff_partialDualGenusPoly_eq_card`,
  `PaperLib.RibbonGraph.coeff_partialDualGenusPoly_nonneg`,
  `PaperLib.RibbonGraph.partialDualGenusPoly_of_isEmpty`,
  `PaperLib.RibbonGraph.surfaceGenus_eq_of_equiv`,
  `PaperLib.RibbonGraph.partialDualGenusPoly_eq_of_equiv`,
  `PaperLib.RibbonGraph.Iso.partialDualGenusPoly_eq`,
  `PaperLib.RibbonGraph.partialDualGenusPoly_partialDual`,
  `PaperLib.RibbonGraph.partialDualGenusPoly_dual`,
  `PaperLib.RibbonGraph.partialDualGenusPoly_ribbonJoin`,
  `PaperLib.RibbonGraph.partialDualGenusPoly_eq_sum_filter`:
  the partial-dual genus polynomial and its algebraic, duality, ribbon-join, and half-edge
  summation properties.

## References

* Sergei Chmutov, *Partial-dual genus polynomial as a weight system*, arXiv:2307.15211 (2023)
  (source licensed under CC0 1.0).
-/

public section

open Equiv Equiv.Perm Finset Polynomial

universe u v

namespace PaperLib.RibbonGraph
open TauCeti

/-! ### 1. Quotient-free dart-subset partial duality -/

section PartialDualDarts

/-- The dart-reversal involution supported on all edges meeting a dart set `S : Finset M.D`,
computed without passing through the edge quotient `M.Edge`. -/
@[expose] def dartSubsetInv (M : RibbonGraph.{u}) (S : Finset M.D) : Perm M.D where
  toFun d := if d ∈ S ∨ M.edgeRev d ∈ S then M.edgeRev d else d
  invFun d := if d ∈ S ∨ M.edgeRev d ∈ S then M.edgeRev d else d
  left_inv d := by
    dsimp only
    split_ifs with h1 h2
    · exact M.edgeRev_apply_apply d
    · exact False.elim (h2 (by rw [M.edgeRev_apply_apply]; exact h1.symm))
    · rfl
  right_inv d := by
    dsimp only
    split_ifs with h1 h2
    · exact M.edgeRev_apply_apply d
    · exact False.elim (h2 (by rw [M.edgeRev_apply_apply]; exact h1.symm))
    · rfl

/-- Evaluation of `M.dartSubsetInv S` on a dart `d`. -/
@[simp, grind =]
theorem dartSubsetInv_apply (M : RibbonGraph.{u}) (S : Finset M.D) (d : M.D) :
    M.dartSubsetInv S d = if d ∈ S ∨ M.edgeRev d ∈ S then M.edgeRev d else d := (rfl)

/-- `M.dartSubsetInv S` equals `M.edgeSubsetInv (S.image M.edgeOf)`. -/
theorem dartSubsetInv_eq_edgeSubsetInv (M : RibbonGraph.{u}) (S : Finset M.D) :
    M.dartSubsetInv S = M.edgeSubsetInv (S.image M.edgeOf) := by
  ext d
  rw [dartSubsetInv_apply, edgeSubsetInv_apply]
  have hiff : M.edgeOf d ∈ S.image M.edgeOf ↔ d ∈ S ∨ M.edgeRev d ∈ S := by
    simp only [Finset.mem_image, M.edgeOf_eq_edgeOf_iff]
    constructor
    · rintro ⟨x, hx, rfl | hx'⟩
      · exact Or.inl hx
      · exact Or.inr (by rw [← hx']; exact hx)
    · rintro (hd | hd)
      · exact ⟨d, hd, Or.inl rfl⟩
      · exact ⟨M.edgeRev d, hd, Or.inr rfl⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (hiff.mpr h1))
  · exact False.elim (h1 (hiff.mp h2))
  · rfl

/-- Partial dual of `M` relative to the edges meeting `S : Finset M.D`, defined directly on
`M.D` without quotient comparisons. -/
@[expose] def partialDualDarts (M : RibbonGraph.{u}) (S : Finset M.D) : RibbonGraph.{u} where
  D := M.D
  fintypeD := M.fintypeD
  decidableEqD := M.decidableEqD
  rot := M.dartSubsetInv S * M.rot
  edgeRev := M.edgeRev
  isPerfectMatching_edgeRev := M.isPerfectMatching_edgeRev

/-- The vertex rotation of `M.partialDualDarts S`. -/
@[simp]
theorem rot_partialDualDarts (M : RibbonGraph.{u}) (S : Finset M.D) :
    (M.partialDualDarts S).rot = M.dartSubsetInv S * M.rot := (rfl)

/-- The edge reversal of `M.partialDualDarts S`. -/
@[simp]
theorem edgeRev_partialDualDarts (M : RibbonGraph.{u}) (S : Finset M.D) :
    (M.partialDualDarts S).edgeRev = M.edgeRev := (rfl)

/-- `M.partialDualDarts S` equals `M.partialDual (S.image M.edgeOf)`. -/
theorem partialDualDarts_eq_partialDual (M : RibbonGraph.{u}) (S : Finset M.D) :
    M.partialDualDarts S = M.partialDual (S.image M.edgeOf) := by
  rcases M with ⟨D, fintypeD, decidableEqD, rot, edgeRev, hpm⟩
  refine congrArg (fun r ↦ RibbonGraph.mk D fintypeD decidableEqD r edgeRev hpm) ?_
  exact congrArg (· * rot)
    (dartSubsetInv_eq_edgeSubsetInv ⟨D, fintypeD, decidableEqD, rot, edgeRev, hpm⟩ S)

end PartialDualDarts

/-! ### 2. Partial-dual genus polynomial and structural properties -/

section GenusPoly

/-- The **partial-dual genus polynomial** of a finite ribbon graph `M`:
`∑ A : Finset M.Edge, X ^ (M.partialDual A).surfaceGenus`. -/
noncomputable def partialDualGenusPoly (M : RibbonGraph.{u}) : Polynomial ℤ :=
  ∑ A : Finset M.Edge, (Polynomial.X : Polynomial ℤ) ^ (M.partialDual A).surfaceGenus

/-- Defining formula for `RibbonGraph.partialDualGenusPoly`. -/
theorem partialDualGenusPoly_def (M : RibbonGraph.{u}) :
    M.partialDualGenusPoly =
      ∑ A : Finset M.Edge, (Polynomial.X : Polynomial ℤ) ^ (M.partialDual A).surfaceGenus :=
  (rfl)

/-- Evaluating `M.partialDualGenusPoly` at `1` equals `2 ^ M.edgeCount`. -/
@[simp]
theorem eval_one_partialDualGenusPoly (M : RibbonGraph.{u}) :
    M.partialDualGenusPoly.eval 1 = (2 : ℤ) ^ M.edgeCount := by
  rw [partialDualGenusPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Fintype.card_finset, M.edgeCount_def]
  push_cast
  rfl

/-- The coefficient of `z ^ g` in `M.partialDualGenusPoly` is the number of edge subsets
`A : Finset M.Edge` whose partial dual has surface genus `g`. -/
theorem coeff_partialDualGenusPoly_eq_card (M : RibbonGraph.{u}) (g : ℕ) :
    M.partialDualGenusPoly.coeff g =
      ((Finset.univ.filter fun A : Finset M.Edge ↦
        (M.partialDual A).surfaceGenus = g).card : ℤ) := by
  rw [partialDualGenusPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, Finset.sum_boole]
  exact congrArg Nat.cast (congrArg Finset.card (Finset.filter_congr fun _ _ ↦ eq_comm))

/-- Every coefficient of `M.partialDualGenusPoly` is nonnegative. -/
theorem coeff_partialDualGenusPoly_nonneg (M : RibbonGraph.{u}) (g : ℕ) :
    0 ≤ M.partialDualGenusPoly.coeff g := by
  rw [M.coeff_partialDualGenusPoly_eq_card g]
  exact Int.natCast_nonneg _

/-- On a ribbon graph with empty dart set, the partial-dual genus polynomial is `1`. -/
@[simp]
theorem partialDualGenusPoly_of_isEmpty (M : RibbonGraph.{u}) [IsEmpty M.D] :
    M.partialDualGenusPoly = 1 := by
  have hemptyE : IsEmpty M.Edge :=
    ⟨fun e ↦ by obtain ⟨d, _⟩ := M.edgeOf_surjective e; exact IsEmpty.false d⟩
  have huniv : (Finset.univ : Finset (Finset M.Edge)) = {∅} := by
    ext A
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext e
    exact False.elim (hemptyE.false e)
  rw [partialDualGenusPoly_def, huniv, Finset.sum_singleton, M.partialDual_empty]
  have hg : M.surfaceGenus = 0 := by
    have h2 := M.two_mul_surfaceGenus_add_eulerChar
    have hempC : IsEmpty M.ConnectedComponent :=
      ⟨fun c ↦ by obtain ⟨d, _⟩ := Quotient.mk_surjective c; exact IsEmpty.false d⟩
    have hempV : IsEmpty M.Vertex :=
      ⟨fun v ↦ by obtain ⟨d, _⟩ := M.vertexOf_surjective v; exact IsEmpty.false d⟩
    have hempF : IsEmpty M.Face :=
      ⟨fun f ↦ by obtain ⟨d, _⟩ := M.faceOf_surjective f; exact IsEmpty.false d⟩
    have hc : M.componentCount = 0 := by
      rw [M.componentCount_def]
      exact Fintype.card_eq_zero
    have hV : M.vertexCount = 0 := by
      rw [M.vertexCount_def]
      exact Fintype.card_eq_zero
    have hE : M.edgeCount = 0 := by
      rw [M.edgeCount_def]
      exact Fintype.card_eq_zero
    have hF : M.faceCount = 0 := by
      rw [M.faceCount_def]
      exact Fintype.card_eq_zero
    have hχ : M.eulerChar = 0 := by
      rw [M.eulerChar_def, hV, hE, hF]
      simp
    omega
  rw [hg, pow_zero]

private theorem monodromy_invariant {α : Type*} (rot edgeRev : Perm α) {P : α → Prop}
    (hrot : ∀ d, P (rot d) ↔ P d) (hedge : ∀ d, P (edgeRev d) ↔ P d)
    {g : Perm α} (hg : g ∈ Subgroup.closure ({rot, edgeRev} : Set (Perm α))) (x : α) :
    P (g x) ↔ P x := by
  have hall : ∀ τ ∈ Subgroup.closure ({rot, edgeRev} : Set (Perm α)), ∀ y, P (τ y) ↔ P y :=
    fun τ hτ ↦ Subgroup.closure_induction
      (fun ρ hρ y ↦ by
        rcases hρ with rfl | rfl
        · exact hrot y
        · exact hedge y)
      (fun _ ↦ Iff.rfl)
      (fun ρ₁ ρ₂ _ _ ih₁ ih₂ y ↦ (ih₁ (ρ₂ y)).trans (ih₂ y))
      (fun ρ _ ih y ↦ by simpa using (ih (ρ⁻¹ y)).symm)
      hτ
  exact hall g hg x

/-- Two ribbon graphs (possibly in distinct universes) connected by a dart equivalence intertwining
both `rot` and `edgeRev` have equal surface genera. -/
theorem surfaceGenus_eq_of_equiv {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} (e : M.D ≃ N.D)
    (hrot : e.permCongr M.rot = N.rot) (hedge : e.permCongr M.edgeRev = N.edgeRev) :
    M.surfaceGenus = N.surfaceGenus := by
  have hrot_map (d : M.D) : e (M.rot d) = N.rot (e d) := by
    rw [← hrot, Equiv.permCongr_apply, e.symm_apply_apply]
  have hedge_map (d : M.D) : e (M.edgeRev d) = N.edgeRev (e d) := by
    rw [← hedge, Equiv.permCongr_apply, e.symm_apply_apply]
  have hV : M.vertexCount = N.vertexCount := by
    rw [M.vertexCount_eq_orbitCount, N.vertexCount_eq_orbitCount, ← hrot,
      Equiv.orbitCount_permCongr]
  have hE : M.edgeCount = N.edgeCount := by
    rw [M.edgeCount_eq_orbitCount, N.edgeCount_eq_orbitCount, ← hedge,
      Equiv.orbitCount_permCongr]
  have hF : M.faceCount = N.faceCount := by
    rw [M.faceCount_eq_orbitCount_mul, N.faceCount_eq_orbitCount_mul, ← hedge, ← hrot,
      ← e.permCongr_mul, Equiv.orbitCount_permCongr]
  have hcomp (x y : M.D) :
      M.componentOf x = M.componentOf y ↔ N.componentOf (e x) = N.componentOf (e y) := by
    refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
    · obtain ⟨⟨g, hg⟩, hgx⟩ := M.componentOf_eq_componentOf_iff.mp hxy
      rw [M.monodromyGroup_def] at hg
      have hact := monodromy_invariant M.rot M.edgeRev
        (P := fun w ↦ N.componentOf (e w) = N.componentOf (e y))
        (fun w ↦ by rw [hrot_map w, N.componentOf_rot])
        (fun w ↦ by rw [hedge_map w, N.componentOf_edgeRev])
        hg y
      have hgx' : (g : Perm M.D) y = x := hgx
      change (N.componentOf (e ((g : Perm M.D) y)) = N.componentOf (e y)) ↔
        (N.componentOf (e y) = N.componentOf (e y)) at hact
      rw [hgx'] at hact
      exact hact.mpr rfl
    · obtain ⟨⟨g, hg⟩, hgx⟩ := N.componentOf_eq_componentOf_iff.mp hxy
      rw [N.monodromyGroup_def] at hg
      have hact := monodromy_invariant N.rot N.edgeRev
        (P := fun w ↦ M.componentOf (e.symm w) = M.componentOf y)
        (fun w ↦ by
          have hr : e.symm (N.rot w) = M.rot (e.symm w) :=
            e.symm_apply_eq.mpr
              (by simpa [e.apply_symm_apply] using (hrot_map (e.symm w)).symm)
          rw [hr, M.componentOf_rot])
        (fun w ↦ by
          have he : e.symm (N.edgeRev w) = M.edgeRev (e.symm w) :=
            e.symm_apply_eq.mpr
              (by simpa [e.apply_symm_apply] using (hedge_map (e.symm w)).symm)
          rw [he, M.componentOf_edgeRev])
        hg (e y)
      have hgx' : (g : Perm N.D) (e y) = e x := hgx
      change (M.componentOf (e.symm ((g : Perm N.D) (e y))) = M.componentOf y) ↔
        (M.componentOf (e.symm (e y)) = M.componentOf y) at hact
      rw [hgx', e.symm_apply_apply, e.symm_apply_apply] at hact
      exact hact.mpr rfl
  have hc : M.componentCount = N.componentCount := by
    rw [M.componentCount_def, N.componentCount_def]
    exact Fintype.card_congr (Quotient.congr e fun x y ↦
      (@Quotient.eq'' M.D (MulAction.orbitRel M.monodromyGroup M.D) x y).symm.trans
        ((hcomp x y).trans
        (@Quotient.eq'' N.D (MulAction.orbitRel N.monodromyGroup N.D) (e x) (e y))))
  have h1 := M.two_mul_surfaceGenus_add_eulerChar
  have h2 := N.two_mul_surfaceGenus_add_eulerChar
  rw [M.eulerChar_def, hV, hE, hF] at h1
  rw [N.eulerChar_def] at h2
  omega

/-- Two ribbon graphs (possibly in distinct universes) connected by a dart equivalence intertwining
both `rot` and `edgeRev` have equal partial-dual genus polynomials. -/
theorem partialDualGenusPoly_eq_of_equiv {M : RibbonGraph.{u}} {N : RibbonGraph.{v}} (e : M.D ≃ N.D)
    (hrot : e.permCongr M.rot = N.rot) (hedge : e.permCongr M.edgeRev = N.edgeRev) :
    M.partialDualGenusPoly = N.partialDualGenusPoly := by
  let edgeEquiv : M.Edge ≃ N.Edge :=
    Quotient.congr e fun x y ↦ by
      rw [← hedge]
      exact (Equiv.Perm.sameCycle_permCongr M.edgeRev e).symm
  have hedge_map (d : M.D) : e (M.edgeRev d) = N.edgeRev (e d) := by
    rw [← hedge, Equiv.permCongr_apply, e.symm_apply_apply]
  have hedgeOf (d : M.D) : edgeEquiv (M.edgeOf d) = N.edgeOf (e d) := rfl
  rw [M.partialDualGenusPoly_def, N.partialDualGenusPoly_def]
  refine Finset.sum_bij (fun A _ ↦ A.image edgeEquiv) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro A₁ _ A₂ _ h
    ext x
    have hx := Finset.ext_iff.mp h (edgeEquiv x)
    simpa [edgeEquiv.injective.eq_iff] using hx
  · intro B _
    refine ⟨B.image edgeEquiv.symm, Finset.mem_univ _, ?_⟩
    ext y
    simp
  · intro A _
    have hinv : e.permCongr (M.edgeSubsetInv A) = N.edgeSubsetInv (A.image edgeEquiv) := by
      ext d
      rw [Equiv.permCongr_apply, M.edgeSubsetInv_apply, N.edgeSubsetInv_apply]
      have hedge' : N.edgeOf d = edgeEquiv (M.edgeOf (e.symm d)) := by
        rw [hedgeOf, e.apply_symm_apply]
      have hmem : M.edgeOf (e.symm d) ∈ A ↔ N.edgeOf d ∈ A.image edgeEquiv := by
        rw [hedge', Finset.mem_image]
        exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨a, ha, hea⟩ ↦ edgeEquiv.injective hea ▸ ha⟩
      split_ifs with h1 h2 h2
      · rw [hedge_map, e.apply_symm_apply]
      · exact False.elim (h2 (hmem.mp h1))
      · exact False.elim (h1 (hmem.mpr h2))
      · exact e.apply_symm_apply d
    have hrotA : e.permCongr (M.partialDual A).rot =
        (N.partialDual (A.image edgeEquiv)).rot := by
      change e.permCongr (M.edgeSubsetInv A * M.rot) =
        N.edgeSubsetInv (A.image edgeEquiv) * N.rot
      rw [e.permCongr_mul, hinv, hrot]
    have hg : (M.partialDual A).surfaceGenus =
        (N.partialDual (A.image edgeEquiv)).surfaceGenus :=
      surfaceGenus_eq_of_equiv e hrotA hedge
    exact congrArg (fun g : ℕ ↦ (Polynomial.X : Polynomial ℤ) ^ g) hg

/-- Isomorphic ribbon graphs have equal partial-dual genus polynomials. -/
theorem Iso.partialDualGenusPoly_eq {M N : RibbonGraph.{u}} (e : M.Iso N) :
    M.partialDualGenusPoly = N.partialDualGenusPoly :=
  partialDualGenusPoly_eq_of_equiv e.dart e.permCongr_rot e.permCongr_edgeRev

/-- Taking any partial dual of `M` preserves the partial-dual genus polynomial. -/
@[simp]
theorem partialDualGenusPoly_partialDual (M : RibbonGraph.{u}) (A : Finset M.Edge) :
    (M.partialDual A).partialDualGenusPoly = M.partialDualGenusPoly := by
  rw [(M.partialDual A).partialDualGenusPoly_def, M.partialDualGenusPoly_def]
  refine Finset.sum_bij (fun B _ ↦ symmDiff A (B : Finset M.Edge))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro B₁ _ B₂ _ h
    let B₁' : Finset M.Edge := B₁
    let B₂' : Finset M.Edge := B₂
    have h' : symmDiff A (symmDiff A B₁') = symmDiff A (symmDiff A B₂') := congrArg (symmDiff A) h
    rw [symmDiff_symmDiff_cancel_left, symmDiff_symmDiff_cancel_left] at h'
    exact h'
  · intro C _
    refine ⟨(symmDiff A C : Finset (M.partialDual A).Edge), Finset.mem_univ _, ?_⟩
    exact symmDiff_symmDiff_cancel_left A C
  · intro B _
    rw [M.partialDual_partialDual A (B : Finset M.Edge)]

private theorem edgeRev_mul_edgeSubsetInv (M : RibbonGraph.{u}) (A : Finset M.Edge) :
    M.edgeRev * M.edgeSubsetInv A = M.edgeSubsetInv Aᶜ := by
  ext d
  simp only [Perm.mul_apply, edgeSubsetInv_apply, Finset.mem_compl]
  by_cases hd : M.edgeOf d ∈ A
  · rw [ite_eq_left hd, M.edgeRev_apply_apply, ite_eq_right (not_not.mpr hd)]
  · rw [ite_eq_right hd, ite_eq_left hd]

/-- Poincaré duality preserves the partial-dual genus polynomial of any finite ribbon graph. -/
@[simp]
theorem partialDualGenusPoly_dual (M : RibbonGraph.{u}) :
    M.dual.partialDualGenusPoly = M.partialDualGenusPoly := by
  rw [M.dual.partialDualGenusPoly_def, M.partialDualGenusPoly_def]
  refine Finset.sum_bij (fun A _ ↦ (A : Finset M.Edge)ᶜ) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro A₁ _ A₂ _ h
    exact compl_injective h
  · intro C _
    exact ⟨(Cᶜ : Finset M.dual.Edge), Finset.mem_univ _, compl_compl C⟩
  · intro A _
    let A' : Finset M.Edge := A
    let N : RibbonGraph.{u} :=
      ⟨M.D, M.fintypeD, M.decidableEqD, M.edgeSubsetInv A' * M.facePerm, M.edgeRev,
        M.isPerfectMatching_edgeRev⟩
    have hN : M.dual.partialDual A = N := by
      refine congrArg (fun r ↦ RibbonGraph.mk M.D M.fintypeD M.decidableEqD r M.edgeRev
        M.isPerfectMatching_edgeRev) ?_
      ext d
      rfl
    rw [hN]
    have hrot : N.rot = M.edgeSubsetInv A' * M.rot⁻¹ * M.edgeRev := by
      change M.edgeSubsetInv A' * M.facePerm = _
      rw [M.facePerm_eq_rot_inv_mul_edgeRev, mul_assoc]
    have hinv : N.rot⁻¹ = M.edgeRev * M.rot * M.edgeSubsetInv A' := by
      rw [hrot, mul_inv_rev, mul_inv_rev, M.edgeRev_inv, inv_inv, M.edgeSubsetInv_inv, mul_assoc]
    have hV : N.vertexCount = (M.partialDual A'ᶜ).vertexCount := by
      rw [N.vertexCount_eq_orbitCount, (M.partialDual A'ᶜ).vertexCount_eq_orbitCount]
      calc
        orbitCount N.rot
          = orbitCount N.rot⁻¹ := (Equiv.Perm.orbitCount_inv _).symm
        _ = orbitCount (M.edgeRev * M.rot * M.edgeSubsetInv A') := by rw [hinv]
        _ = orbitCount (M.edgeSubsetInv A' * (M.edgeRev * M.rot)) :=
            orbitCount_mul_comm _ _
        _ = orbitCount ((M.edgeSubsetInv A' * M.edgeRev) * M.rot) := by rw [mul_assoc]
        _ = orbitCount ((M.edgeRev * M.edgeSubsetInv A') * M.rot) := by
            have hcomm : M.edgeSubsetInv A' * M.edgeRev = M.edgeRev * M.edgeSubsetInv A' := by
              ext d
              simp only [Perm.mul_apply]
              rw [M.edgeSubsetInv_apply, M.edgeSubsetInv_apply, M.edgeOf_edgeRev]
              split_ifs <;> rfl
            rw [hcomm]
        _ = orbitCount (M.edgeSubsetInv A'ᶜ * M.rot) := by rw [M.edgeRev_mul_edgeSubsetInv]
    have hE : N.edgeCount = (M.partialDual A'ᶜ).edgeCount :=
      Fintype.card_congr (Equiv.refl _)
    have hfp1 : N.edgeRev * N.rot = M.edgeSubsetInv A'ᶜ * M.rot⁻¹ * M.edgeRev := by
      change M.edgeRev * (M.edgeSubsetInv A' * M.facePerm) = _
      rw [← mul_assoc, M.edgeRev_mul_edgeSubsetInv, M.facePerm_eq_rot_inv_mul_edgeRev, mul_assoc]
    have hinv1 : (N.edgeRev * N.rot)⁻¹ = M.edgeRev * M.rot * M.edgeSubsetInv A'ᶜ := by
      rw [hfp1, mul_inv_rev, mul_inv_rev, M.edgeRev_inv, inv_inv, M.edgeSubsetInv_inv, mul_assoc]
    have hF : N.faceCount = (M.partialDual A'ᶜ).faceCount := by
      rw [N.faceCount_eq_orbitCount_mul, (M.partialDual A'ᶜ).faceCount_eq_orbitCount_mul]
      change orbitCount (N.edgeRev * N.rot) =
        orbitCount (M.edgeRev * (M.edgeSubsetInv A'ᶜ * M.rot))
      calc
        orbitCount (N.edgeRev * N.rot)
          = orbitCount (N.edgeRev * N.rot)⁻¹ := (Equiv.Perm.orbitCount_inv _).symm
        _ = orbitCount (M.edgeRev * M.rot * M.edgeSubsetInv A'ᶜ) := by rw [hinv1]
        _ = orbitCount (M.edgeSubsetInv A'ᶜ * (M.edgeRev * M.rot)) :=
            orbitCount_mul_comm _ _
        _ = orbitCount ((M.edgeSubsetInv A'ᶜ * M.edgeRev) * M.rot) := by rw [mul_assoc]
        _ = orbitCount ((M.edgeRev * M.edgeSubsetInv A'ᶜ) * M.rot) := by
            have hcomm : M.edgeSubsetInv A'ᶜ * M.edgeRev =
                M.edgeRev * M.edgeSubsetInv A'ᶜ := by
              ext d
              simp only [Perm.mul_apply]
              rw [M.edgeSubsetInv_apply, M.edgeSubsetInv_apply, M.edgeOf_edgeRev]
              split_ifs <;> rfl
            rw [hcomm]
        _ = orbitCount (M.edgeSubsetInv A' * M.rot) := by
            rw [M.edgeRev_mul_edgeSubsetInv, compl_compl]
        _ = orbitCount (M.edgeRev * (M.edgeSubsetInv A'ᶜ * M.rot)) := by
            rw [← mul_assoc, M.edgeRev_mul_edgeSubsetInv, compl_compl]
    have hχ : N.eulerChar = (M.partialDual A'ᶜ).eulerChar := by
      rw [N.eulerChar_def, (M.partialDual A'ᶜ).eulerChar_def, hV, hE, hF]
    have hc : N.componentCount = (M.partialDual A'ᶜ).componentCount := by
      rw [← hN, RibbonGraph.componentCount_partialDual, M.componentCount_dual,
        RibbonGraph.componentCount_partialDual]
    have h1 := N.two_mul_surfaceGenus_add_eulerChar
    have h2 := (M.partialDual A'ᶜ).two_mul_surfaceGenus_add_eulerChar
    have hg : N.surfaceGenus = (M.partialDual A'ᶜ).surfaceGenus := by omega
    exact congrArg (fun g : ℕ ↦ (Polynomial.X : Polynomial ℤ) ^ g) hg

private theorem sumCongr_zpow {α β : Type*} (σ : Perm α) (τ : Perm β) (k : ℤ) :
    Perm.sumCongr σ τ ^ k = Perm.sumCongr (σ ^ k) (τ ^ k) := by
  induction k using Int.induction_on with
  | zero => ext x; rcases x with a | b <;> rfl
  | succ k ih =>
    rw [zpow_add, zpow_add, zpow_add, zpow_one, zpow_one, zpow_one, ih, Perm.sumCongr_mul]
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one, zpow_neg_one,
      ih, Perm.sumCongr_inv, Perm.sumCongr_mul]

private def ribbonJoinEdgeEquiv (M₁ M₂ : RibbonGraph.{u}) (d₁ : M₁.D) (d₂ : M₂.D) :
    (M₁.ribbonJoin M₂ d₁ d₂).Edge ≃ M₁.Edge ⊕ M₂.Edge where
  toFun := Quotient.lift
    (Sum.elim (fun x ↦ Sum.inl (M₁.edgeOf x)) (fun y ↦ Sum.inr (M₂.edgeOf y)))
    fun u v huv ↦ by
      obtain ⟨k, hk⟩ := (huv : (M₁.ribbonJoin M₂ d₁ d₂).edgeRev.SameCycle u v)
      change (Perm.sumCongr M₁.edgeRev M₂.edgeRev ^ k) u = v at hk
      rw [sumCongr_zpow] at hk
      rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂
      · exact congrArg Sum.inl (Quotient.sound ⟨k, Sum.inl.inj hk⟩)
      · exact absurd hk Sum.inl_ne_inr
      · exact absurd hk Sum.inr_ne_inl
      · exact congrArg Sum.inr (Quotient.sound ⟨k, Sum.inr.inj hk⟩)
  invFun := Sum.elim
    (Quotient.lift (fun x ↦ (M₁.ribbonJoin M₂ d₁ d₂).edgeOf (Sum.inl x))
      fun x₁ x₂ h ↦ Quotient.sound <| by
        rcases M₁.involutive_edgeRev.sameCycle_iff x₁ x₂ |>.mp h with rfl | h
        · exact SameCycle.refl _ _
        · refine ⟨1, ?_⟩
          change Sum.inl (M₁.edgeRev x₁) = Sum.inl x₂
          rw [h, M₁.edgeRev_apply_apply])
    (Quotient.lift (fun y ↦ (M₁.ribbonJoin M₂ d₁ d₂).edgeOf (Sum.inr y))
      fun y₁ y₂ h ↦ Quotient.sound <| by
        rcases M₂.involutive_edgeRev.sameCycle_iff y₁ y₂ |>.mp h with rfl | h
        · exact SameCycle.refl _ _
        · refine ⟨1, ?_⟩
          change Sum.inr (M₂.edgeRev y₁) = Sum.inr y₂
          rw [h, M₂.edgeRev_apply_apply])
  left_inv q := by
    induction q using Quotient.inductionOn with | _ u =>
    rcases u with x | y <;> rfl
  right_inv s := by
    rcases s with e₁ | e₂
    · induction e₁ using Quotient.inductionOn with | _ x => rfl
    · induction e₂ using Quotient.inductionOn with | _ y => rfl

private theorem ribbonJoinEdgeEquiv_edgeOf_inl (M₁ M₂ : RibbonGraph.{u}) (d₁ : M₁.D) (d₂ : M₂.D)
    (x : M₁.D) :
    ribbonJoinEdgeEquiv M₁ M₂ d₁ d₂ ((M₁.ribbonJoin M₂ d₁ d₂).edgeOf (Sum.inl x)) =
      Sum.inl (M₁.edgeOf x) := rfl

private theorem ribbonJoinEdgeEquiv_edgeOf_inr (M₁ M₂ : RibbonGraph.{u}) (d₁ : M₁.D) (d₂ : M₂.D)
    (y : M₂.D) :
    ribbonJoinEdgeEquiv M₁ M₂ d₁ d₂ ((M₁.ribbonJoin M₂ d₁ d₂).edgeOf (Sum.inr y)) =
      Sum.inr (M₂.edgeOf y) := rfl

private theorem partialDual_ribbonJoin_surfaceGenus (M₁ M₂ : RibbonGraph.{u}) (d₁ : M₁.D)
    (d₂ : M₂.D) (A₁ : Finset M₁.Edge) (A₂ : Finset M₂.Edge) :
    ((M₁.ribbonJoin M₂ d₁ d₂).partialDual
        ((A₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ A₂.map ⟨Sum.inr, Sum.inr_injective⟩).map
          (ribbonJoinEdgeEquiv M₁ M₂ d₁ d₂).symm.toEmbedding)).surfaceGenus =
      (M₁.partialDual A₁).surfaceGenus + (M₂.partialDual A₂).surfaceGenus := by
  let J := M₁.ribbonJoin M₂ d₁ d₂
  let e := ribbonJoinEdgeEquiv M₁ M₂ d₁ d₂
  let A : Finset J.Edge :=
    (A₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ A₂.map ⟨Sum.inr, Sum.inr_injective⟩).map
      e.symm.toEmbedding
  have hmem_inl (x : M₁.D) : J.edgeOf (Sum.inl x) ∈ A ↔ M₁.edgeOf x ∈ A₁ := by
    simp only [A, Finset.mem_map, Finset.mem_union, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨s, hs, hes⟩
      have h' : e (J.edgeOf (Sum.inl x)) = s := (e.symm_apply_eq.mp hes).symm
      rw [ribbonJoinEdgeEquiv_edgeOf_inl] at h'
      subst h'
      rcases hs with ⟨a, ha, ha'⟩ | ⟨b, _, hb'⟩
      · exact (Sum.inl.inj ha') ▸ ha
      · exact absurd hb' Sum.inr_ne_inl
    · intro hx
      exact ⟨Sum.inl (M₁.edgeOf x), Or.inl ⟨M₁.edgeOf x, hx, rfl⟩,
        e.symm_apply_eq.mpr (ribbonJoinEdgeEquiv_edgeOf_inl M₁ M₂ d₁ d₂ x).symm⟩
  have hmem_inr (y : M₂.D) : J.edgeOf (Sum.inr y) ∈ A ↔ M₂.edgeOf y ∈ A₂ := by
    simp only [A, Finset.mem_map, Finset.mem_union, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨s, hs, hes⟩
      have h' : e (J.edgeOf (Sum.inr y)) = s := (e.symm_apply_eq.mp hes).symm
      rw [ribbonJoinEdgeEquiv_edgeOf_inr] at h'
      subst h'
      rcases hs with ⟨a, _, ha'⟩ | ⟨b, hb, hb'⟩
      · exact absurd ha' Sum.inl_ne_inr
      · exact (Sum.inr.inj hb') ▸ hb
    · intro hy
      exact ⟨Sum.inr (M₂.edgeOf y), Or.inr ⟨M₂.edgeOf y, hy, rfl⟩,
        e.symm_apply_eq.mpr (ribbonJoinEdgeEquiv_edgeOf_inr M₁ M₂ d₁ d₂ y).symm⟩
  let α : Perm (M₁.D ⊕ M₂.D) := J.edgeSubsetInv A
  have hinv_eq : α = Perm.sumCongr (M₁.edgeSubsetInv A₁) (M₂.edgeSubsetInv A₂) := by
    ext u
    rcases u with x | y
    · change (if J.edgeOf (Sum.inl x) ∈ A then Sum.inl (M₁.edgeRev x) else Sum.inl x) =
        Sum.inl (M₁.edgeSubsetInv A₁ x)
      rw [M₁.edgeSubsetInv_apply]
      by_cases hx : M₁.edgeOf x ∈ A₁
      · rw [ite_eq_left ((hmem_inl x).mpr hx), ite_eq_left hx]
      · rw [ite_eq_right (mt (hmem_inl x).mp hx), ite_eq_right hx]
    · change (if J.edgeOf (Sum.inr y) ∈ A then Sum.inr (M₂.edgeRev y) else Sum.inr y) =
        Sum.inr (M₂.edgeSubsetInv A₂ y)
      rw [M₂.edgeSubsetInv_apply]
      by_cases hy : M₂.edgeOf y ∈ A₂
      · rw [ite_eq_left ((hmem_inr y).mpr hy), ite_eq_left hy]
      · rw [ite_eq_right (mt (hmem_inr y).mp hy), ite_eq_right hy]
  have hswap : Perm.sumCongr (M₁.edgeSubsetInv A₁) (M₂.edgeSubsetInv A₂) *
        Equiv.swap (Sum.inl d₁) (Sum.inr d₂) =
      Equiv.swap (Sum.inl (M₁.edgeSubsetInv A₁ d₁)) (Sum.inr (M₂.edgeSubsetInv A₂ d₂)) *
        Perm.sumCongr (M₁.edgeSubsetInv A₁) (M₂.edgeSubsetInv A₂) := by
    ext u
    simp only [Perm.mul_apply]
    by_cases h1 : u = Sum.inl d₁
    · subst h1
      simp
    · by_cases h2 : u = Sum.inr d₂
      · subst h2
        simp
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have h1' : Perm.sumCongr (M₁.edgeSubsetInv A₁) (M₂.edgeSubsetInv A₂) u ≠
            Sum.inl (M₁.edgeSubsetInv A₁ d₁) := by
          intro h
          apply h1
          exact (Perm.sumCongr (M₁.edgeSubsetInv A₁) (M₂.edgeSubsetInv A₂)).injective
            (h.trans rfl)
        have h2' : Perm.sumCongr (M₁.edgeSubsetInv A₁) (M₂.edgeSubsetInv A₂) u ≠
            Sum.inr (M₂.edgeSubsetInv A₂ d₂) := by
          intro h
          apply h2
          exact (Perm.sumCongr (M₁.edgeSubsetInv A₁) (M₂.edgeSubsetInv A₂)).injective
            (h.trans rfl)
        rw [Equiv.swap_apply_of_ne_of_ne h1' h2']
  let d₁' : (M₁.partialDual A₁).D := M₁.edgeSubsetInv A₁ d₁
  let d₂' : (M₂.partialDual A₂).D := M₂.edgeSubsetInv A₂ d₂
  let R := (M₁.partialDual A₁).ribbonJoin (M₂.partialDual A₂) d₁' d₂'
  have hrot : (J.partialDual A).rot = R.rot := by
    change α * (Equiv.swap (Sum.inl d₁) (Sum.inr d₂) * Perm.sumCongr M₁.rot M₂.rot) =
      Equiv.swap (Sum.inl (M₁.edgeSubsetInv A₁ d₁)) (Sum.inr (M₂.edgeSubsetInv A₂ d₂)) *
        Perm.sumCongr (M₁.edgeSubsetInv A₁ * M₁.rot) (M₂.edgeSubsetInv A₂ * M₂.rot)
    rw [hinv_eq, ← mul_assoc, hswap, mul_assoc, Perm.sumCongr_mul]
  have hgraph : J.partialDual A = R := by
    change RibbonGraph.mk J.D J.fintypeD J.decidableEqD (J.partialDual A).rot J.edgeRev
        J.isPerfectMatching_edgeRev =
      RibbonGraph.mk J.D J.fintypeD J.decidableEqD R.rot J.edgeRev J.isPerfectMatching_edgeRev
    exact congrArg (fun r ↦ RibbonGraph.mk J.D J.fintypeD J.decidableEqD r J.edgeRev
      J.isPerfectMatching_edgeRev) hrot
  rw [hgraph]
  exact (M₁.partialDual A₁).surfaceGenus_ribbonJoin (M₂.partialDual A₂) d₁' d₂'

/-- The partial-dual genus polynomial is strictly multiplicative under vertex-gluing ribbon
join: `(M₁.ribbonJoin M₂ d₁ d₂).partialDualGenusPoly = M₁.partialDualGenusPoly *
M₂.partialDualGenusPoly`. -/
@[simp]
theorem partialDualGenusPoly_ribbonJoin (M₁ M₂ : RibbonGraph.{u}) (d₁ : M₁.D) (d₂ : M₂.D) :
    (M₁.ribbonJoin M₂ d₁ d₂).partialDualGenusPoly =
      M₁.partialDualGenusPoly * M₂.partialDualGenusPoly := by
  let J := M₁.ribbonJoin M₂ d₁ d₂
  let e := ribbonJoinEdgeEquiv M₁ M₂ d₁ d₂
  let φ : Finset M₁.Edge × Finset M₂.Edge → Finset J.Edge := fun ⟨A₁, A₂⟩ ↦
    (A₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ A₂.map ⟨Sum.inr, Sum.inr_injective⟩).map
      e.symm.toEmbedding
  rw [J.partialDualGenusPoly_def, M₁.partialDualGenusPoly_def, M₂.partialDualGenusPoly_def,
    Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine (Finset.sum_bij (fun p _ ↦ φ p) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_).symm
  · rintro ⟨A₁, A₂⟩ _ ⟨B₁, B₂⟩ _ h
    have hunion : A₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ A₂.map ⟨Sum.inr, Sum.inr_injective⟩ =
        B₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B₂.map ⟨Sum.inr, Sum.inr_injective⟩ :=
      Finset.map_injective e.symm.toEmbedding h
    refine Prod.ext ?_ ?_
    · ext a
      have ha := Finset.ext_iff.mp hunion (Sum.inl a)
      simpa using ha
    · ext b
      have hb := Finset.ext_iff.mp hunion (Sum.inr b)
      simpa using hb
  · intro A _
    let A₁ : Finset M₁.Edge := Finset.univ.filter fun a ↦ e.symm (Sum.inl a) ∈ A
    let A₂ : Finset M₂.Edge := Finset.univ.filter fun b ↦ e.symm (Sum.inr b) ∈ A
    refine ⟨(A₁, A₂), Finset.mem_univ _, ?_⟩
    ext x
    simp only [φ, Finset.mem_map, Finset.mem_union, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨s, hs, hes⟩
      have hs' : s = e x := e.symm_apply_eq.mp hes
      subst hs'
      rcases hs with ⟨a, ha, ha'⟩ | ⟨b, hb, hb'⟩
      · simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rw [ha', e.symm_apply_apply] at ha
        exact ha
      · simp only [A₂, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rw [hb', e.symm_apply_apply] at hb
        exact hb
    · intro hx
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      rcases hx' : e x with a | b
      · left
        refine ⟨a, ?_, rfl⟩
        simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hx', e.symm_apply_apply]
        exact hx
      · right
        refine ⟨b, ?_, rfl⟩
        simp only [A₂, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hx', e.symm_apply_apply]
        exact hx
  · rintro ⟨A₁, A₂⟩ _
    dsimp only [φ]
    rw [partialDual_ribbonJoin_surfaceGenus M₁ M₂ d₁ d₂ A₁ A₂, pow_add]

/-- On any finite ribbon graph with a linear order on darts, `partialDualGenusPoly` can be summed
over subsets of the canonical half-edge representatives `{d : M.D | d < M.edgeRev d}`. -/
theorem partialDualGenusPoly_eq_sum_filter (M : RibbonGraph.{u}) [LinearOrder M.D] :
    M.partialDualGenusPoly =
      ∑ S ∈ (Finset.univ.filter fun d : M.D ↦ d < M.edgeRev d).powerset,
        (Polynomial.X : Polynomial ℤ) ^ (M.partialDualDarts S).surfaceGenus := by
  let half : Finset M.D := Finset.univ.filter fun d : M.D ↦ d < M.edgeRev d
  have hmem_iff (d : M.D) : d ∈ half ∨ M.edgeRev d ∈ half := by
    rcases lt_trichotomy d (M.edgeRev d) with hlt | heq | hgt
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hlt⟩)
    · exact False.elim (M.edgeRev_ne d heq.symm)
    · exact Or.inr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [M.edgeRev_apply_apply] using hgt⟩)
  have hdisj (d : M.D) : ¬ (d ∈ half ∧ M.edgeRev d ∈ half) := by
    rintro ⟨h1, h2⟩
    have hlt1 : d < M.edgeRev d := (Finset.mem_filter.mp h1).2
    have hlt2 : M.edgeRev d < d := by
      have := (Finset.mem_filter.mp h2).2
      rwa [M.edgeRev_apply_apply] at this
    exact lt_asymm hlt1 hlt2
  rw [M.partialDualGenusPoly_def]
  refine (Finset.sum_bij (fun S _ ↦ S.image M.edgeOf)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_).symm
  · intro S₁ hS₁ S₂ hS₂ heq
    have h1 := Finset.mem_powerset.mp hS₁
    have h2 := Finset.mem_powerset.mp hS₂
    ext d
    by_cases hd : d ∈ half
    · constructor
      · intro hd1
        have hmem : M.edgeOf d ∈ S₂.image M.edgeOf := by
          rw [← heq]
          exact Finset.mem_image_of_mem _ hd1
        obtain ⟨x, hx2, hxe⟩ := Finset.mem_image.mp hmem
        rcases M.edgeOf_eq_edgeOf_iff.mp hxe with rfl | hrev
        · exact hx2
        · have hxhalf : x ∈ half := h2 hx2
          rw [hrev] at hxhalf
          exact False.elim (hdisj d ⟨hd, hxhalf⟩)
      · intro hd2
        have hmem : M.edgeOf d ∈ S₁.image M.edgeOf := by
          rw [heq]
          exact Finset.mem_image_of_mem _ hd2
        obtain ⟨x, hx1, hxe⟩ := Finset.mem_image.mp hmem
        rcases M.edgeOf_eq_edgeOf_iff.mp hxe with rfl | hrev
        · exact hx1
        · have hxhalf : x ∈ half := h1 hx1
          rw [hrev] at hxhalf
          exact False.elim (hdisj d ⟨hd, hxhalf⟩)
    · exact iff_of_false (fun hs ↦ hd (h1 hs)) (fun hs ↦ hd (h2 hs))
  · intro A _
    let S : Finset M.D := half.filter fun d ↦ M.edgeOf d ∈ A
    refine ⟨S, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext e
    obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
    simp only [S, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxA⟩, hxe⟩
      rwa [← hxe]
    · intro hdA
      rcases hmem_iff d with h | h
      · exact ⟨d, ⟨h, hdA⟩, rfl⟩
      · exact ⟨M.edgeRev d, ⟨h, by simpa using hdA⟩, M.edgeOf_edgeRev d⟩
  · intro S _
    rw [M.partialDualDarts_eq_partialDual S]

end GenusPoly

end PaperLib.RibbonGraph
