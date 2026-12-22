/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HirotaBilinear.SliceCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# Finite-Order Hirota Bilinear Operators and Basic Algebraic Laws

Definitions and general theory of finite-order Hirota bilinear operators `D_L(f · g)(p)` built
on directional and coordinate slice derivatives (`HirotaBilinear.iterSliceDeriv`), covering sublist
powerset expansion, low-order explicit expansions, neighborhood congruence, bilinearity, constant
scaling, translation equivariance, parity exchange, odd diagonal vanishing, multivariate shift
representation, permutation symmetry, and the affine exponential dispersion law.

## Main declarations

* `HirotaBilinear.hirota`, `HirotaBilinear.sublistAt`, `HirotaBilinear.hirota_eq_sum_sublists`,
  `HirotaBilinear.hirota_eq_sum_powerset`, `HirotaBilinear.hirotaCoord`:
  finite-order directional and coordinate Hirota bilinear operators and powerset sublist form.
* `HirotaBilinear.hirota_singleton`, `HirotaBilinear.hirota_pair`,
  `HirotaBilinear.hirota_pair_self`,
  `HirotaBilinear.hirota_sq_self`, `HirotaBilinear.hirota_four_uuuv_self`:
  low-order explicit expansions up to order 4.
* `HirotaBilinear.SliceDiffAt`, `HirotaBilinear.hirota_add_left`, `HirotaBilinear.hirota_add_right`,
  `HirotaBilinear.hirota_const_mul_left`, `HirotaBilinear.hirota_const_mul_right`,
  `HirotaBilinear.hirota_const_mul_mul`, `HirotaBilinear.hirota_const_eq_zero`,
  `HirotaBilinear.hirota_translate`, `HirotaBilinear.hirota_swap`,
  `HirotaBilinear.hirota_self_eq_zero_of_odd`:
  bilinearity, scaling, shift equivariance, parity symmetry, and odd vanishing.
* `HirotaBilinear.hirota_shift_repr`, `List.Perm.hirota_eq`, `List.Perm.hirota_eq_of_contDiffOn`:
  multivariate shift representation and permutation symmetry.
* `HirotaBilinear.hirotaDispersionPoly`, `HirotaBilinear.hirota_exp_affine`,
  `HirotaBilinear.hirota_exp_inner`:
  dispersion polynomial and affine exponential bilinear law.

## References

* Wen-Hui Zhu, Jian-Guo Liu, *Stripe solitons and lump solutions to a generalized (3 +
  1)-dimensional B-type Kadomtsev-Petviashvili equation with variable coefficients in fluid
  dynamics*, arXiv:1911.07230 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HirotaBilinear

open Filter Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Finite-Order Hirota Bilinear Operators and Sublist Expansion -/

section SublistDef

/-- Ordered sublist of `L` retaining entries whose index belongs to `S : Finset (Fin L.length)`. -/
@[expose] def sublistAt {α : Type*} : (L : List α) → Finset (Fin L.length) → List α
  | [], _ => []
  | v :: L, S =>
    let tail := sublistAt L (Finset.univ.filter fun j : Fin L.length ↦ j.succ ∈ S)
    if (0 : Fin (L.length + 1)) ∈ S then v :: tail else tail

@[simp, grind =]
theorem sublistAt_nil {α : Type*} (S : Finset (Fin ([] : List α).length)) :
    sublistAt ([] : List α) S = [] := rfl

theorem sublistAt_cons_of_mem {α : Type*} {v : α} {L : List α}
    {S : Finset (Fin (L.length + 1))} (h0 : (0 : Fin (L.length + 1)) ∈ S) :
    sublistAt (v :: L) S =
      v :: sublistAt L (Finset.univ.filter fun j : Fin L.length ↦ j.succ ∈ S) := by
  simp [sublistAt, h0]

theorem sublistAt_cons_of_notMem {α : Type*} {v : α} {L : List α}
    {S : Finset (Fin (L.length + 1))} (h0 : (0 : Fin (L.length + 1)) ∉ S) :
    sublistAt (v :: L) S =
      sublistAt L (Finset.univ.filter fun j : Fin L.length ↦ j.succ ∈ S) := by
  simp [sublistAt, h0]

/-- For a nonempty list `L`, every subset split `(S, Sᶜ)` leaves at least one sublist nonempty. -/
theorem sublistAt_ne_nil_or_compl {α : Type*} {L : List α} (hL : L ≠ [])
    (S : Finset (Fin L.length)) : sublistAt L S ≠ [] ∨ sublistAt L Sᶜ ≠ [] := by
  cases L with
  | nil => exact absurd rfl hL
  | cons v L =>
    by_cases h0 : (0 : Fin (L.length + 1)) ∈ S
    · left; rw [sublistAt_cons_of_mem h0]; exact List.cons_ne_nil _ _
    · right; rw [sublistAt_cons_of_mem (Finset.mem_compl.mpr h0)]; exact List.cons_ne_nil _ _

end SublistDef

section HirotaDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite-order Hirota bilinear operator `D_L(f · g)(p)` along a list of directions `L`
in a real normed vector space `E`. -/
@[expose] def hirota : List E → (E → ℝ) → (E → ℝ) → E → ℝ
  | [], f, g, p => f p * g p
  | v :: L, f, g, p =>
    hirota L (fun q ↦ lineDeriv ℝ f q v) g p - hirota L f (fun q ↦ lineDeriv ℝ g q v) p

theorem hirota_def (L : List E) (f g : E → ℝ) (p : E) :
    hirota L f g p = match L with
      | [] => f p * g p
      | v :: L' =>
        hirota L' (fun q ↦ lineDeriv ℝ f q v) g p -
          hirota L' f (fun q ↦ lineDeriv ℝ g q v) p := by
  cases L <;> rfl

@[simp, grind =]
theorem hirota_nil (f g : E → ℝ) (p : E) : hirota ([] : List E) f g p = f p * g p := rfl

@[simp, grind =]
theorem hirota_cons (v : E) (L : List E) (f g : E → ℝ) (p : E) :
    hirota (v :: L) f g p =
      hirota L (fun q ↦ lineDeriv ℝ f q v) g p - hirota L f (fun q ↦ lineDeriv ℝ g q v) p := rfl

/-- Coordinate Hirota bilinear operator `D_α(f · g)(p)` along index list `α` on `ℝ^d`. -/
@[expose] def hirotaCoord {d : ℕ} (α : List (Fin d)) (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  hirota (α.map (EuclideanSpace.single · (1 : ℝ))) f g p

theorem hirotaCoord_def {d : ℕ} (α : List (Fin d)) (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    hirotaCoord α f g p = hirota (α.map (EuclideanSpace.single · (1 : ℝ))) f g p := rfl

@[simp, grind =]
theorem hirotaCoord_nil {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    hirotaCoord ([] : List (Fin d)) f g p = f p * g p := rfl

@[simp, grind =]
theorem hirotaCoord_cons {d : ℕ} (i : Fin d) (α : List (Fin d))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    hirotaCoord (i :: α) f g p =
      hirotaCoord α (fun q ↦ lineDeriv ℝ f q (EuclideanSpace.single i 1)) g p -
        hirotaCoord α f (fun q ↦ lineDeriv ℝ g q (EuclideanSpace.single i 1)) p := rfl

@[simp, grind =]
theorem hirotaCoord_singleton {d : ℕ} (i : Fin d) (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    hirotaCoord [i] f g p =
      lineDeriv ℝ f p (EuclideanSpace.single i 1) * g p -
        f p * lineDeriv ℝ g p (EuclideanSpace.single i 1) := rfl

private def finSuccEmb (m : ℕ) : Fin m ↪ Fin (m + 1) :=
  ⟨Fin.succ, fun _ _ h ↦ Fin.succ_injective _ h⟩

@[simp]
private lemma finSuccEmb_apply {m : ℕ} (j : Fin m) : finSuccEmb m j = j.succ := rfl

private def finsetSplitEquiv (m : ℕ) : Finset (Fin (m + 1)) ≃ Bool × Finset (Fin m) where
  toFun S :=
    (decide ((0 : Fin (m + 1)) ∈ S), Finset.univ.filter fun j : Fin m ↦ j.succ ∈ S)
  invFun p :=
    (if p.1 then {(0 : Fin (m + 1))} else ∅) ∪ p.2.map (finSuccEmb m)
  left_inv S := by
    ext i
    refine Fin.cases ?_ ?_ i
    · by_cases h0 : (0 : Fin (m + 1)) ∈ S <;> simp [h0, Fin.succ_ne_zero]
    · intro j
      by_cases h0 : (0 : Fin (m + 1)) ∈ S <;> simp [h0, Fin.succ_ne_zero, Fin.succ_inj]
  right_inv p := by
    rcases p with ⟨b, T⟩
    refine Prod.ext ?_ ?_
    · cases b <;> simp [Fin.succ_ne_zero]
    · ext j
      cases b <;> simp [Fin.succ_ne_zero, Fin.succ_inj]

private lemma filter_succ_compl {m : ℕ} (S : Finset (Fin (m + 1))) :
    (Finset.univ.filter fun j : Fin m ↦ j.succ ∈ Sᶜ) =
      (Finset.univ.filter fun j : Fin m ↦ j.succ ∈ S)ᶜ := by
  ext j; simp

private lemma card_compl_finsetSplitEquiv {m : ℕ} {S : Finset (Fin (m + 1))} :
    Sᶜ.card = (Finset.univ.filter fun j : Fin m ↦ j.succ ∈ S)ᶜ.card +
      if (0 : Fin (m + 1)) ∈ S then 0 else 1 := by
  have himg : Sᶜ = (if (0 : Fin (m + 1)) ∈ S then ∅ else {(0 : Fin (m + 1))}) ∪
      ((Finset.univ.filter fun j : Fin m ↦ j.succ ∈ S)ᶜ).map (finSuccEmb m) := by
    ext i
    refine Fin.cases ?_ ?_ i <;> by_cases h0 : (0 : Fin (m + 1)) ∈ S <;>
      simp [h0, Fin.succ_ne_zero, Fin.succ_inj]
  have hdisj : Disjoint (if (0 : Fin (m + 1)) ∈ S then ∅ else {(0 : Fin (m + 1))})
      (((Finset.univ.filter fun j : Fin m ↦ j.succ ∈ S)ᶜ).map (finSuccEmb m)) := by
    by_cases h0 : (0 : Fin (m + 1)) ∈ S <;> simp [h0, Fin.succ_ne_zero]
  rw [himg, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  by_cases h0 : (0 : Fin (m + 1)) ∈ S <;> simp [h0, add_comm]

private lemma finsetSplitEquiv_symm_tail {m : ℕ} (b : Bool) (T : Finset (Fin m)) :
    (Finset.univ.filter fun j : Fin m ↦ j.succ ∈ (finsetSplitEquiv m).symm (b, T)) = T := by
  have hr := (finsetSplitEquiv m).apply_symm_apply (b, T)
  simpa [finsetSplitEquiv] using congrArg Prod.snd hr

/-- Sublist powerset formula for the finite-order Hirota bilinear operator. -/
theorem hirota_eq_sum_sublists (L : List E) (f g : E → ℝ) (p : E) :
    hirota L f g p = ∑ S : Finset (Fin L.length),
      (-1 : ℝ) ^ Sᶜ.card *
        (iterSliceDeriv (sublistAt L S) f p * iterSliceDeriv (sublistAt L Sᶜ) g p) := by
  induction L generalizing f g with
  | nil =>
    simp
    have hc : (default : Finset (Fin ([] : List E).length))ᶜ = ∅ := by
      ext i
      exact Fin.elim0 i
    simp [hc]
  | cons v L ih =>
    let F : Finset (Fin (L.length + 1)) → ℝ := fun S ↦
      (-1 : ℝ) ^ Sᶜ.card *
        (iterSliceDeriv (sublistAt (v :: L) S) f p *
          iterSliceDeriv (sublistAt (v :: L) Sᶜ) g p)
    have hsplit : ∑ S : Finset (Fin (L.length + 1)), F S =
        ∑ q : Bool × Finset (Fin L.length), F ((finsetSplitEquiv L.length).symm q) :=
      Fintype.sum_equiv (finsetSplitEquiv L.length) F
        (fun q ↦ F ((finsetSplitEquiv L.length).symm q)) fun S ↦ by
          simp
    have hsum : (∑ S : Finset (Fin (L.length + 1)), F S) =
        (∑ T : Finset (Fin L.length),
          F ((finsetSplitEquiv L.length).symm (true, T))) +
        (∑ T : Finset (Fin L.length),
          F ((finsetSplitEquiv L.length).symm (false, T))) := by
      rw [hsplit, Fintype.sum_prod_type, Fintype.sum_bool]
    have hT : ∀ T : Finset (Fin L.length),
        F ((finsetSplitEquiv L.length).symm (true, T)) =
          (-1 : ℝ) ^ Tᶜ.card *
            (iterSliceDeriv (sublistAt L T) (fun q ↦ lineDeriv ℝ f q v) p *
              iterSliceDeriv (sublistAt L Tᶜ) g p) := by
      intro T
      set S := (finsetSplitEquiv L.length).symm (true, T)
      have h0 : (0 : Fin (L.length + 1)) ∈ S := by
        simp [S, finsetSplitEquiv]
      have hsub := finsetSplitEquiv_symm_tail true T
      dsimp only [F]
      rw [card_compl_finsetSplitEquiv]
      simp only [h0, ite_true, add_zero]
      rw [hsub, sublistAt_cons_of_mem h0, sublistAt_cons_of_notMem (Finset.notMem_compl.mpr h0),
        filter_succ_compl, hsub, iterSliceDeriv_cons]
    have hF : ∀ T : Finset (Fin L.length),
        F ((finsetSplitEquiv L.length).symm (false, T)) =
          -((-1 : ℝ) ^ Tᶜ.card *
            (iterSliceDeriv (sublistAt L T) f p *
              iterSliceDeriv (sublistAt L Tᶜ) (fun q ↦ lineDeriv ℝ g q v) p)) := by
      intro T
      set S := (finsetSplitEquiv L.length).symm (false, T)
      have h0 : (0 : Fin (L.length + 1)) ∉ S := by
        simp [S, finsetSplitEquiv, Fin.succ_ne_zero]
      have hsub := finsetSplitEquiv_symm_tail false T
      dsimp only [F]
      rw [card_compl_finsetSplitEquiv]
      simp only [h0, ite_false]
      rw [hsub, sublistAt_cons_of_notMem h0, sublistAt_cons_of_mem (Finset.mem_compl.mpr h0),
        filter_succ_compl, hsub, iterSliceDeriv_cons, pow_succ]
      ring
    have hRHS : (∑ S : Finset (Fin (L.length + 1)), F S) =
        (∑ T : Finset (Fin L.length), (-1 : ℝ) ^ Tᶜ.card *
          (iterSliceDeriv (sublistAt L T) (fun q ↦ lineDeriv ℝ f q v) p *
            iterSliceDeriv (sublistAt L Tᶜ) g p)) -
        (∑ T : Finset (Fin L.length), (-1 : ℝ) ^ Tᶜ.card *
          (iterSliceDeriv (sublistAt L T) f p *
            iterSliceDeriv (sublistAt L Tᶜ) (fun q ↦ lineDeriv ℝ g q v) p)) := by
      rw [hsum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun T _ ↦ hT T
      · refine Finset.sum_congr rfl fun T _ ↦ hF T
    simp only [hirota_cons]
    rw [ih (fun q ↦ lineDeriv ℝ f q v) g, ih f (fun q ↦ lineDeriv ℝ g q v)]
    exact hRHS.symm

/-- Powerset form of `hirota_eq_sum_sublists` matching the sum over `Finset.univ.powerset`. -/
theorem hirota_eq_sum_powerset (L : List E) (f g : E → ℝ) (p : E) :
    hirota L f g p = ∑ S ∈ (Finset.univ : Finset (Fin L.length)).powerset,
      (-1 : ℝ) ^ Sᶜ.card *
        (iterSliceDeriv (sublistAt L S) f p * iterSliceDeriv (sublistAt L Sᶜ) g p) := by
  rw [hirota_eq_sum_sublists, Finset.powerset_univ]

/-! ### 2. Explicit Low-Order Hirota Expansions -/

/-- Order-1 Hirota expansion `D_u(f · g)(p) = (D_u f)(p) g(p) - f(p) (D_u g)(p)`. -/
theorem hirota_singleton (u : E) (f g : E → ℝ) (p : E) :
    hirota [u] f g p = lineDeriv ℝ f p u * g p - f p * lineDeriv ℝ g p u := by
  simp

/-- Order-2 Hirota expansion along arbitrary directions `[u, v]`. -/
theorem hirota_pair (u v : E) (f g : E → ℝ) (p : E) :
    hirota [u, v] f g p =
      iterSliceDeriv [u, v] f p * g p - lineDeriv ℝ f p u * lineDeriv ℝ g p v -
        lineDeriv ℝ f p v * lineDeriv ℝ g p u + f p * iterSliceDeriv [u, v] g p := by
  simp only [hirota_cons, hirota_nil, iterSliceDeriv_cons, iterSliceDeriv_nil]
  ring

/-- Equal-argument order-2 Hirota expansion along `[u, v]`. -/
theorem hirota_pair_self (u v : E) (ξ : E → ℝ) (p : E) :
    hirota [u, v] ξ ξ p =
      2 * (ξ p * iterSliceDeriv [u, v] ξ p - lineDeriv ℝ ξ p u * lineDeriv ℝ ξ p v) := by
  rw [hirota_pair]; ring

/-- Equal-argument order-2 squared Hirota expansion along `[u, u]`. -/
theorem hirota_sq_self (u : E) (ξ : E → ℝ) (p : E) :
    hirota [u, u] ξ ξ p =
      2 * (ξ p * iterSliceDeriv [u, u] ξ p - (lineDeriv ℝ ξ p u) ^ 2) := by
  rw [hirota_pair_self]; ring

/-- Equal-argument order-4 Hirota expansion along `[u, u, u, v]`. -/
theorem hirota_four_uuuv_self (u v : E) (ξ : E → ℝ) (p : E) :
    hirota [u, u, u, v] ξ ξ p =
      2 * (ξ p * iterSliceDeriv [u, u, u, v] ξ p -
        3 * lineDeriv ℝ ξ p u * iterSliceDeriv [u, u, v] ξ p +
        3 * iterSliceDeriv [u, u] ξ p * iterSliceDeriv [u, v] ξ p -
        iterSliceDeriv [u, u, u] ξ p * lineDeriv ℝ ξ p v) := by
  simp only [hirota_cons, hirota_nil, iterSliceDeriv_cons, iterSliceDeriv_nil]
  ring

end HirotaDefs

/-! ### 3. Congruence, Linearity, Parity, and Translation Laws -/

section AlgebraicLaws

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Neighborhood congruence in the left argument of `hirota`. -/
theorem _root_.Filter.EventuallyEq.hirota_left {f₁ f₂ g : E → ℝ} {p : E}
    (h : f₁ =ᶠ[𝓝 p] f₂) (L : List E) :
    hirota L f₁ g p = hirota L f₂ g p := by
  induction L generalizing f₁ f₂ g with
  | nil => simp [h.eq_of_nhds]
  | cons v L ih =>
    simp only [hirota_cons]
    have hd : (fun q ↦ lineDeriv ℝ f₁ q v) =ᶠ[𝓝 p] fun q ↦ lineDeriv ℝ f₂ q v := by
      filter_upwards [h.eventuallyEq_nhds] with q hq
      exact hq.lineDeriv_eq
    rw [ih (g := g) hd, ih (g := fun q ↦ lineDeriv ℝ g q v) h]

/-- Neighborhood congruence in the right argument of `hirota`. -/
theorem _root_.Filter.EventuallyEq.hirota_right {f g₁ g₂ : E → ℝ} {p : E}
    (h : g₁ =ᶠ[𝓝 p] g₂) (L : List E) :
    hirota L f g₁ p = hirota L f g₂ p := by
  induction L generalizing f g₁ g₂ with
  | nil => simp [h.eq_of_nhds]
  | cons v L ih =>
    simp only [hirota_cons]
    have hd : (fun q ↦ lineDeriv ℝ g₁ q v) =ᶠ[𝓝 p] fun q ↦ lineDeriv ℝ g₂ q v := by
      filter_upwards [h.eventuallyEq_nhds] with q hq
      exact hq.lineDeriv_eq
    rw [ih (f := fun q ↦ lineDeriv ℝ f q v) h, ih (f := f) hd]

/-- Simultaneous neighborhood congruence in both arguments of `hirota`. -/
theorem _root_.Filter.EventuallyEq.hirota_eq {f₁ f₂ g₁ g₂ : E → ℝ} {p : E}
    (hf : f₁ =ᶠ[𝓝 p] f₂) (hg : g₁ =ᶠ[𝓝 p] g₂) (L : List E) :
    hirota L f₁ g₁ p = hirota L f₂ g₂ p :=
  (hf.hirota_left L).trans (hg.hirota_right L)

/-- Inductive slice-differentiability predicate along all sublists of `L` near `p`. -/
@[expose] def SliceDiffAt : List E → (E → ℝ) → E → Prop
  | [], _, _ => True
  | v :: L, f, p =>
    (∀ᶠ q in 𝓝 p, LineDifferentiableAt ℝ f q v) ∧
      SliceDiffAt L f p ∧ SliceDiffAt L (fun q ↦ lineDeriv ℝ f q v) p

@[simp]
theorem sliceDiffAt_nil (f : E → ℝ) (p : E) : SliceDiffAt ([] : List E) f p := trivial

@[simp, grind =]
theorem sliceDiffAt_cons (v : E) (L : List E) (f : E → ℝ) (p : E) :
    SliceDiffAt (v :: L) f p ↔
      (∀ᶠ q in 𝓝 p, LineDifferentiableAt ℝ f q v) ∧
        SliceDiffAt L f p ∧ SliceDiffAt L (fun q ↦ lineDeriv ℝ f q v) p := Iff.rfl

theorem SliceDiffAt.congr {L : List E} {f₁ f₂ : E → ℝ} {p : E}
    (h : f₁ =ᶠ[𝓝 p] f₂) (hf : SliceDiffAt L f₁ p) : SliceDiffAt L f₂ p := by
  induction L generalizing f₁ f₂ with
  | nil => trivial
  | cons v L ih =>
    rcases hf with ⟨hld, htail, hd⟩
    refine ⟨?_, ih h htail, ih ?_ hd⟩
    · filter_upwards [hld, h.eventuallyEq_nhds] with q hq hfq
      exact hq.congr_of_eventuallyEq hfq.symm
    · filter_upwards [h.eventuallyEq_nhds] with q hq
      exact hq.lineDeriv_eq

theorem SliceDiffAt.add {L : List E} {f₁ f₂ : E → ℝ} {p : E}
    (hf₁ : SliceDiffAt L f₁ p) (hf₂ : SliceDiffAt L f₂ p) :
    SliceDiffAt L (fun q ↦ f₁ q + f₂ q) p := by
  induction L generalizing f₁ f₂ with
  | nil => trivial
  | cons v L ih =>
    rcases hf₁ with ⟨hld₁, htail₁, hd₁⟩
    rcases hf₂ with ⟨hld₂, htail₂, hd₂⟩
    have hldSum : ∀ᶠ q in 𝓝 p, LineDifferentiableAt ℝ (fun r ↦ f₁ r + f₂ r) q v := by
      filter_upwards [hld₁, hld₂] with q hq₁ hq₂
      exact hq₁.add hq₂
    have hev : (fun q ↦ lineDeriv ℝ (fun r ↦ f₁ r + f₂ r) q v) =ᶠ[𝓝 p]
        fun q ↦ lineDeriv ℝ f₁ q v + lineDeriv ℝ f₂ q v := by
      filter_upwards [hld₁, hld₂] with q hq₁ hq₂
      exact lineDeriv_add_of_lineDifferentiableAt hq₁ hq₂
    exact ⟨hldSum, ih htail₁ htail₂, (ih hd₁ hd₂).congr hev.symm⟩

theorem SliceDiffAt.of_contDiffOn {L : List E} {f : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ L.length f s) {p : E} (hp : p ∈ s) :
    SliceDiffAt L f p := by
  induction L generalizing f with
  | nil => trivial
  | cons v L ih =>
    have hL1 : (L.length : ℕ∞ω) + 1 ≤ ((v :: L).length : ℕ∞ω) := by
      simp only [List.length_cons]; norm_cast
    have h1 : (1 : ℕ∞ω) ≤ ((v :: L).length : ℕ∞ω) := by
      simp only [List.length_cons]; norm_cast; omega
    have hdiff : DifferentiableOn ℝ f s :=
      hf.differentiableOn (ne_of_gt (lt_of_lt_of_le (by norm_num) h1))
    have hld : ∀ᶠ q in 𝓝 p, LineDifferentiableAt ℝ f q v := by
      filter_upwards [hs.mem_nhds hp] with q hq
      exact (hdiff q hq).differentiableAt (hs.mem_nhds hq) |>.lineDifferentiableAt
    have htail : ContDiffOn ℝ L.length f s :=
      hf.of_le (by simp only [List.length_cons]; norm_cast; omega)
    have hfd : ContDiffOn ℝ L.length (fun q ↦ fderiv ℝ f q v) s :=
      (hf.fderiv_of_isOpen hs (m := L.length) hL1).clm_apply contDiffOn_const
    have heq : (fun q ↦ fderiv ℝ f q v) =ᶠ[𝓝 p] fun q ↦ lineDeriv ℝ f q v := by
      filter_upwards [hs.mem_nhds hp] with q hq
      exact ((hdiff q hq).differentiableAt (hs.mem_nhds hq)).lineDeriv_eq_fderiv.symm
    exact ⟨hld, ih htail, (ih hfd).congr heq⟩

/-- Left additivity of `hirota L · g` under `SliceDiffAt L`. -/
theorem hirota_add_left (L : List E) {f₁ f₂ : E → ℝ} (g : E → ℝ) {p : E}
    (hf₁ : SliceDiffAt L f₁ p) (hf₂ : SliceDiffAt L f₂ p) :
    hirota L (fun q ↦ f₁ q + f₂ q) g p = hirota L f₁ g p + hirota L f₂ g p := by
  induction L generalizing f₁ f₂ g with
  | nil => simp; ring
  | cons v L ih =>
    rcases hf₁ with ⟨hld₁, htail₁, hd₁⟩
    rcases hf₂ with ⟨hld₂, htail₂, hd₂⟩
    have hev : (fun q ↦ lineDeriv ℝ (fun r ↦ f₁ r + f₂ r) q v) =ᶠ[𝓝 p]
        fun q ↦ lineDeriv ℝ f₁ q v + lineDeriv ℝ f₂ q v := by
      filter_upwards [hld₁, hld₂] with q hq₁ hq₂
      exact lineDeriv_add_of_lineDifferentiableAt hq₁ hq₂
    simp only [hirota_cons]
    rw [hev.hirota_left L, ih g hd₁ hd₂, ih (fun q ↦ lineDeriv ℝ g q v) htail₁ htail₂]
    ring

/-- Right additivity of `hirota L f ·` under `SliceDiffAt L`. -/
theorem hirota_add_right (L : List E) (f : E → ℝ) {g₁ g₂ : E → ℝ} {p : E}
    (hg₁ : SliceDiffAt L g₁ p) (hg₂ : SliceDiffAt L g₂ p) :
    hirota L f (fun q ↦ g₁ q + g₂ q) p = hirota L f g₁ p + hirota L f g₂ p := by
  induction L generalizing f g₁ g₂ with
  | nil => simp; ring
  | cons v L ih =>
    rcases hg₁ with ⟨hld₁, htail₁, hd₁⟩
    rcases hg₂ with ⟨hld₂, htail₂, hd₂⟩
    have hev : (fun q ↦ lineDeriv ℝ (fun r ↦ g₁ r + g₂ r) q v) =ᶠ[𝓝 p]
        fun q ↦ lineDeriv ℝ g₁ q v + lineDeriv ℝ g₂ q v := by
      filter_upwards [hld₁, hld₂] with q hq₁ hq₂
      exact lineDeriv_add_of_lineDifferentiableAt hq₁ hq₂
    simp only [hirota_cons]
    rw [ih (fun q ↦ lineDeriv ℝ f q v) htail₁ htail₂, hev.hirota_right L, ih f hd₁ hd₂]
    ring

private lemma lineDeriv_const_mul_field (c : ℝ) (f : E → ℝ) (p v : E) :
    lineDeriv ℝ (fun q ↦ c * f q) p v = c * lineDeriv ℝ f p v := by
  simp only [lineDeriv, deriv_const_mul_field]

/-- Left scalar homogeneity of `hirota`. -/
theorem hirota_const_mul_left (L : List E) (c : ℝ) (f g : E → ℝ) (p : E) :
    hirota L (fun q ↦ c * f q) g p = c * hirota L f g p := by
  induction L generalizing f g with
  | nil => simp; ring
  | cons v L ih =>
    simp only [hirota_cons]
    have hfun : (fun q ↦ lineDeriv ℝ (fun r ↦ c * f r) q v) =
        fun q ↦ c * lineDeriv ℝ f q v :=
      funext fun q ↦ lineDeriv_const_mul_field c f q v
    rw [hfun, ih (fun q ↦ lineDeriv ℝ f q v) g, ih f (fun q ↦ lineDeriv ℝ g q v)]
    ring

/-- Right scalar homogeneity of `hirota`. -/
theorem hirota_const_mul_right (L : List E) (c : ℝ) (f g : E → ℝ) (p : E) :
    hirota L f (fun q ↦ c * g q) p = c * hirota L f g p := by
  induction L generalizing f g with
  | nil => simp; ring
  | cons v L ih =>
    simp only [hirota_cons]
    have hfun : (fun q ↦ lineDeriv ℝ (fun r ↦ c * g r) q v) =
        fun q ↦ c * lineDeriv ℝ g q v :=
      funext fun q ↦ lineDeriv_const_mul_field c g q v
    rw [hfun, ih (fun q ↦ lineDeriv ℝ f q v) g, ih f (fun q ↦ lineDeriv ℝ g q v)]
    ring

/-- Bilinear scalar scaling `D_L((c₁ f) · (c₂ g))(p) = c₁ c₂ D_L(f · g)(p)`. -/
theorem hirota_const_mul_mul (L : List E) (c₁ c₂ : ℝ) (f g : E → ℝ) (p : E) :
    hirota L (fun q ↦ c₁ * f q) (fun q ↦ c₂ * g q) p = c₁ * c₂ * hirota L f g p := by
  rw [hirota_const_mul_left, hirota_const_mul_right]; ring

/-- Nonempty Hirota operators annihilate any pair of constant functions. -/
theorem hirota_const_eq_zero {L : List E} (hL : L ≠ []) (c₁ c₂ : ℝ) (p : E) :
    hirota L (fun _ ↦ c₁) (fun _ ↦ c₂) p = 0 := by
  rw [hirota_eq_sum_sublists]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  rcases sublistAt_ne_nil_or_compl hL S with hS | hSc
  · simp [iterSliceDeriv_const, hS]
  · simp [iterSliceDeriv_const, hSc]

/-- Translation equivariance of `hirota`. -/
theorem hirota_translate (L : List E) (f g : E → ℝ) (q p : E) :
    hirota L (fun x ↦ f (x + q)) (fun x ↦ g (x + q)) p = hirota L f g (p + q) := by
  induction L generalizing f g with
  | nil => simp
  | cons v L ih =>
    have htr : ∀ (h : E → ℝ) (x : E),
        lineDeriv ℝ (fun r ↦ h (r + q)) x v = lineDeriv ℝ h (x + q) v := fun h x ↦ by
      simp only [lineDeriv, add_right_comm]
    simp only [hirota_cons]
    have hft : (fun x ↦ lineDeriv ℝ (fun r ↦ f (r + q)) x v) =
        fun x ↦ lineDeriv ℝ f (x + q) v := funext fun x ↦ htr f x
    have hgt : (fun x ↦ lineDeriv ℝ (fun r ↦ g (r + q)) x v) =
        fun x ↦ lineDeriv ℝ g (x + q) v := funext fun x ↦ htr g x
    rw [hft, hgt, ih (fun r ↦ lineDeriv ℝ f r v) g, ih f (fun r ↦ lineDeriv ℝ g r v)]

/-- Argument-exchange parity law `D_L(g · f)(p) = (-1)^|L| D_L(f · g)(p)`. -/
theorem hirota_swap (L : List E) (f g : E → ℝ) (p : E) :
    hirota L g f p = (-1 : ℝ) ^ L.length * hirota L f g p := by
  rw [hirota_eq_sum_sublists, hirota_eq_sum_sublists, Finset.mul_sum]
  let complEquiv : Finset (Fin L.length) ≃ Finset (Fin L.length) :=
    { toFun := compl, invFun := compl, left_inv := compl_compl, right_inv := compl_compl }
  refine Fintype.sum_equiv complEquiv _ _ fun S ↦ ?_
  have hcard : S.card + Sᶜ.card = L.length := by simp
  have hsq : (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsign : (-1 : ℝ) ^ L.length * (-1 : ℝ) ^ S.card = (-1 : ℝ) ^ Sᶜ.card := by
    calc
      (-1 : ℝ) ^ L.length * (-1 : ℝ) ^ S.card
          = (-1 : ℝ) ^ (S.card + Sᶜ.card) * (-1 : ℝ) ^ S.card := by rw [hcard]
      _ = (-1 : ℝ) ^ Sᶜ.card * ((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card) := by
        rw [pow_add]; ring
      _ = (-1 : ℝ) ^ Sᶜ.card := by rw [hsq, mul_one]
  dsimp only [complEquiv, Equiv.coe_fn_mk]
  rw [compl_compl, ← mul_assoc ((-1 : ℝ) ^ L.length), hsign]
  ring

/-- Vanishing of the equal-argument Hirota operator `D_L(ξ · ξ)(p)` for odd `|L|`. -/
theorem hirota_self_eq_zero_of_odd {L : List E} (hL : Odd L.length) (ξ : E → ℝ) (p : E) :
    hirota L ξ ξ p = 0 := by
  have h := hirota_swap L ξ ξ p
  rw [hL.neg_one_pow] at h
  linarith

end AlgebraicLaws

/-! ### 4. Multivariate Shift Representation and Permutation Symmetry -/

section ShiftAndPerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Standard coordinate basis vectors on `Fin m → ℝ` in order `[0, …, m - 1]`. -/
@[expose] def piCoordDirs (m : ℕ) : List (Fin m → ℝ) :=
  List.ofFn (fun j : Fin m ↦ Pi.single j (1 : ℝ))

@[simp, grind =]
theorem piCoordDirs_length (m : ℕ) : (piCoordDirs m).length = m := by
  simp [piCoordDirs]

private def shiftLinearCLM (L : List E) : (Fin L.length → ℝ) →L[ℝ] E :=
  ∑ j : Fin L.length,
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin L.length) (φ := fun _ ↦ ℝ) j).smulRight L[j]

@[simp]
private lemma shiftLinearCLM_apply (L : List E) (s : Fin L.length → ℝ) :
    shiftLinearCLM L s = ∑ j : Fin L.length, s j • L[j] := by
  simp [shiftLinearCLM]

private def consZeroCLM (m : ℕ) : (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
  ContinuousLinearMap.pi
    (Fin.cases (0 : (Fin m → ℝ) →L[ℝ] ℝ)
      fun j ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) j)

@[simp]
private lemma consZeroCLM_apply (m : ℕ) (s : Fin m → ℝ) :
    consZeroCLM m s = Fin.cons (α := fun _ ↦ ℝ) 0 s := by
  ext i
  refine Fin.cases ?_ ?_ i <;> simp [consZeroCLM]

private lemma consZeroCLM_single (m : ℕ) (j : Fin m) :
    consZeroCLM m (Pi.single j (1 : ℝ)) = Pi.single j.succ (1 : ℝ) := by
  ext i
  refine Fin.cases ?_ ?_ i <;> simp [consZeroCLM_apply, Pi.single_apply, Fin.succ_inj]

private lemma shiftLinearCLM_cons_zero (v : E) (L : List E) (s : Fin L.length → ℝ) :
    shiftLinearCLM (v :: L) (Fin.cons (α := fun _ ↦ ℝ) 0 s) = shiftLinearCLM L s := by
  rw [shiftLinearCLM_apply, shiftLinearCLM_apply]
  erw [Fin.sum_univ_succ]
  simp

private lemma shiftLinearCLM_single_zero (v : E) (L : List E) :
    shiftLinearCLM (v :: L) (Pi.single (0 : Fin (L.length + 1)) (1 : ℝ)) = v := by
  rw [shiftLinearCLM_apply]
  erw [Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero]

private lemma lineDeriv_shift_add (v : E) (L : List E) (f : E → ℝ) (p : E)
    (s : Fin (L.length + 1) → ℝ) :
    lineDeriv ℝ (fun r ↦ f (p + shiftLinearCLM (v :: L) r)) s (Pi.single 0 1) =
      lineDeriv ℝ f (p + shiftLinearCLM (v :: L) s) v := by
  have harg : ∀ t : ℝ, p + shiftLinearCLM (v :: L) (s + t • Pi.single 0 1) =
      (p + shiftLinearCLM (v :: L) s) + t • v := fun t ↦ by
    rw [map_add, map_smul, shiftLinearCLM_single_zero]
    abel
  simp only [lineDeriv, harg]

private lemma lineDeriv_shift_sub (v : E) (L : List E) (g : E → ℝ) (p : E)
    (s : Fin (L.length + 1) → ℝ) :
    lineDeriv ℝ (fun r ↦ g (p - shiftLinearCLM (v :: L) r)) s (Pi.single 0 1) =
      -lineDeriv ℝ g (p - shiftLinearCLM (v :: L) s) v := by
  have harg : ∀ t : ℝ, p - shiftLinearCLM (v :: L) (s + t • Pi.single 0 1) =
      (p - shiftLinearCLM (v :: L) s) + t • (-v) := fun t ↦ by
    rw [map_add, map_smul, shiftLinearCLM_single_zero, smul_neg]
    abel
  rw [← lineDeriv_neg]
  simp only [lineDeriv, harg]

private lemma iterSliceDeriv_sub_of_contDiffOn {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : G → ℝ} {W : Set G} (hW : IsOpen W) (L : List G)
    (hf : ContDiffOn ℝ L.length f W) (hg : ContDiffOn ℝ L.length g W) {x : G} (hx : x ∈ W) :
    iterSliceDeriv L (fun y ↦ f y - g y) x = iterSliceDeriv L f x - iterSliceDeriv L g x := by
  induction L generalizing f g with
  | nil => simp
  | cons v L ih =>
    have h1 : (1 : ℕ∞ω) ≤ ((v :: L).length : ℕ∞ω) := by
      simp only [List.length_cons]; norm_cast; omega
    have hL1 : (L.length : ℕ∞ω) + 1 ≤ ((v :: L).length : ℕ∞ω) := by
      simp only [List.length_cons]; norm_cast
    have hdf : DifferentiableOn ℝ f W :=
      hf.differentiableOn (ne_of_gt (lt_of_lt_of_le (by norm_num) h1))
    have hdg : DifferentiableOn ℝ g W :=
      hg.differentiableOn (ne_of_gt (lt_of_lt_of_le (by norm_num) h1))
    have hsub : (fun y ↦ lineDeriv ℝ (fun z ↦ f z - g z) y v) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ f y v - fderiv ℝ g y v := by
      filter_upwards [hW.mem_nhds hx] with y hy
      have hfy := (hdf y hy).differentiableAt (hW.mem_nhds hy)
      have hgy := (hdg y hy).differentiableAt (hW.mem_nhds hy)
      have hsub_y : lineDeriv ℝ (fun z ↦ f z - g z) y v =
          fderiv ℝ (fun z ↦ f z - g z) y v :=
        (hfy.sub hgy).lineDeriv_eq_fderiv
      rw [hsub_y]
      change fderiv ℝ (f - g) y v = fderiv ℝ f y v - fderiv ℝ g y v
      rw [fderiv_sub hfy hgy]
      rfl
    have heqf : (fun y ↦ lineDeriv ℝ f y v) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y v := by
      filter_upwards [hW.mem_nhds hx] with y hy
      exact ((hdf y hy).differentiableAt (hW.mem_nhds hy)).lineDeriv_eq_fderiv
    have heqg : (fun y ↦ lineDeriv ℝ g y v) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ g y v := by
      filter_upwards [hW.mem_nhds hx] with y hy
      exact ((hdg y hy).differentiableAt (hW.mem_nhds hy)).lineDeriv_eq_fderiv
    have hcdF : ContDiffOn ℝ L.length (fun y ↦ fderiv ℝ f y v) W :=
      (hf.fderiv_of_isOpen hW (m := L.length) hL1).clm_apply contDiffOn_const
    have hcdG : ContDiffOn ℝ L.length (fun y ↦ fderiv ℝ g y v) W :=
      (hg.fderiv_of_isOpen hW (m := L.length) hL1).clm_apply contDiffOn_const
    rw [iterSliceDeriv_cons, (hsub.iterSliceDeriv_eq L).eq_of_nhds,
      iterSliceDeriv_cons, (heqf.iterSliceDeriv_eq L).eq_of_nhds,
      iterSliceDeriv_cons, (heqg.iterSliceDeriv_eq L).eq_of_nhds]
    exact ih hcdF hcdG

/-- Multivariate shift representation (`Prop. (a)`): if `s ↦ f (p + ∑ j, s j • L[j])` and
`s ↦ g (p - ∑ j, s j • L[j])` are `C^|L|` on an open neighborhood `W` of `0 ∈ Fin |L| → ℝ`,
then `D_L(f · g)(p)` is the mixed coordinate derivative at `s = 0` of the shifted product. -/
theorem hirota_shift_repr (L : List E) (f g : E → ℝ) (p : E) {W : Set (Fin L.length → ℝ)}
    (hW : IsOpen W) (h0 : (0 : Fin L.length → ℝ) ∈ W)
    (hf : ContDiffOn ℝ L.length (fun s ↦ f (p + ∑ j : Fin L.length, s j • L[j])) W)
    (hg : ContDiffOn ℝ L.length (fun s ↦ g (p - ∑ j : Fin L.length, s j • L[j])) W) :
    hirota L f g p =
      iterSliceDeriv (piCoordDirs L.length)
        (fun s ↦ f (p + ∑ j : Fin L.length, s j • L[j]) *
          g (p - ∑ j : Fin L.length, s j • L[j])) 0 := by
  induction L generalizing f g with
  | nil => simp [piCoordDirs]
  | cons v L ih =>
    let F : (Fin (L.length + 1) → ℝ) → ℝ := fun s ↦ f (p + shiftLinearCLM (v :: L) s)
    let G : (Fin (L.length + 1) → ℝ) → ℝ := fun s ↦ g (p - shiftLinearCLM (v :: L) s)
    have hf' : ContDiffOn ℝ ((v :: L).length)
        (fun s : Fin (L.length + 1) → ℝ ↦ f (p + ∑ j : Fin (v :: L).length, s j • (v :: L)[j]))
        (W : Set (Fin (L.length + 1) → ℝ)) := hf
    have hg' : ContDiffOn ℝ ((v :: L).length)
        (fun s : Fin (L.length + 1) → ℝ ↦ g (p - ∑ j : Fin (v :: L).length, s j • (v :: L)[j]))
        (W : Set (Fin (L.length + 1) → ℝ)) := hg
    have hF : ContDiffOn ℝ ((v :: L).length) F (W : Set (Fin (L.length + 1) → ℝ)) := by
      simpa only [F, shiftLinearCLM_apply] using hf'
    have hG : ContDiffOn ℝ ((v :: L).length) G (W : Set (Fin (L.length + 1) → ℝ)) := by
      simpa only [G, shiftLinearCLM_apply] using hg'
    have h1 : (1 : ℕ∞ω) ≤ ((v :: L).length : ℕ∞ω) := by
      simp only [List.length_cons]; norm_cast; omega
    have hL1 : (L.length : ℕ∞ω) + 1 ≤ ((v :: L).length : ℕ∞ω) := by
      simp only [List.length_cons]; norm_cast
    have hdF : DifferentiableOn ℝ F (W : Set (Fin (L.length + 1) → ℝ)) :=
      hF.differentiableOn (ne_of_gt (lt_of_lt_of_le (by norm_num) h1))
    have hdG : DifferentiableOn ℝ G (W : Set (Fin (L.length + 1) → ℝ)) :=
      hG.differentiableOn (ne_of_gt (lt_of_lt_of_le (by norm_num) h1))
    let W' : Set (Fin L.length → ℝ) := (consZeroCLM L.length) ⁻¹' (W : Set (Fin (L.length + 1) → ℝ))
    have hW' : IsOpen W' := hW.preimage (consZeroCLM L.length).continuous
    have h0' : (0 : Fin L.length → ℝ) ∈ W' := by
      simpa only [W', Set.mem_preimage, map_zero] using (h0 : (0 : Fin (L.length + 1) → ℝ) ∈ W)
    have hcz : ContDiffOn ℝ L.length (consZeroCLM L.length) W' :=
      (consZeroCLM L.length).contDiff.contDiffOn
    have hcdF0 : ContDiffOn ℝ L.length (fun s ↦ f (p + ∑ j : Fin L.length, s j • L[j])) W' := by
      have hc := (hF.of_le (by simp only [List.length_cons]; norm_cast; omega)).comp hcz
        (Set.mapsTo_preimage _ _)
      refine hc.congr fun s _ ↦ ?_
      dsimp only [Function.comp_def, F]
      rw [consZeroCLM_apply, shiftLinearCLM_cons_zero, shiftLinearCLM_apply]
    have hcdG0 : ContDiffOn ℝ L.length (fun s ↦ g (p - ∑ j : Fin L.length, s j • L[j])) W' := by
      have hc := (hG.of_le (by simp only [List.length_cons]; norm_cast; omega)).comp hcz
        (Set.mapsTo_preimage _ _)
      refine hc.congr fun s _ ↦ ?_
      dsimp only [Function.comp_def, G]
      rw [consZeroCLM_apply, shiftLinearCLM_cons_zero, shiftLinearCLM_apply]
    have hcdF1 : ContDiffOn ℝ L.length
        (fun s ↦ lineDeriv ℝ f (p + ∑ j : Fin L.length, s j • L[j]) v) W' := by
      have hfdF : ContDiffOn ℝ L.length (fun r ↦ fderiv ℝ F r (Pi.single 0 1))
          (W : Set (Fin (L.length + 1) → ℝ)) :=
        (hF.fderiv_of_isOpen hW (m := L.length) hL1).clm_apply contDiffOn_const
      have hcomp := hfdF.comp hcz (Set.mapsTo_preimage _ _)
      refine hcomp.congr fun s hs ↦ ?_
      have hds := (hdF (consZeroCLM L.length s) hs).differentiableAt (hW.mem_nhds hs)
      dsimp only [Function.comp_def]
      rw [← hds.lineDeriv_eq_fderiv, consZeroCLM_apply]
      dsimp only [F]
      erw [lineDeriv_shift_add, shiftLinearCLM_cons_zero]
      simp [shiftLinearCLM_apply]
    have hcdG1 : ContDiffOn ℝ L.length
        (fun s ↦ lineDeriv ℝ g (p - ∑ j : Fin L.length, s j • L[j]) v) W' := by
      have hfdG : ContDiffOn ℝ L.length (fun r ↦ -(fderiv ℝ G r (Pi.single 0 1)))
          (W : Set (Fin (L.length + 1) → ℝ)) :=
        ((hG.fderiv_of_isOpen hW (m := L.length) hL1).clm_apply contDiffOn_const).neg
      have hcomp := hfdG.comp hcz (Set.mapsTo_preimage _ _)
      refine hcomp.congr fun s hs ↦ ?_
      have hds := (hdG (consZeroCLM L.length s) hs).differentiableAt (hW.mem_nhds hs)
      dsimp only [Function.comp_def]
      rw [← hds.lineDeriv_eq_fderiv, consZeroCLM_apply]
      dsimp only [G]
      erw [lineDeriv_shift_sub, shiftLinearCLM_cons_zero]
      simp [shiftLinearCLM_apply]
    have ih1 := ih (fun q ↦ lineDeriv ℝ f q v) g hW' h0' hcdF1 hcdG0
    have ih2 := ih f (fun q ↦ lineDeriv ℝ g q v) hW' h0' hcdF0 hcdG1
    have hdirs : piCoordDirs (L.length + 1) =
        Pi.single 0 (1 : ℝ) :: (piCoordDirs L.length).map (consZeroCLM L.length) := by
      simp only [piCoordDirs, List.ofFn_succ, List.map_ofFn]
      congr 1
      refine List.ofFn_inj.mpr (funext fun j ↦ ?_)
      exact (consZeroCLM_single L.length j).symm
    have hevDeriv : (fun s ↦ lineDeriv ℝ (fun r ↦ F r * G r) (consZeroCLM L.length s)
          (Pi.single 0 1)) =ᶠ[𝓝 (0 : Fin L.length → ℝ)]
        fun s ↦
          lineDeriv ℝ f (p + ∑ j : Fin L.length, s j • L[j]) v *
              g (p - ∑ j : Fin L.length, s j • L[j]) -
            f (p + ∑ j : Fin L.length, s j • L[j]) *
              lineDeriv ℝ g (p - ∑ j : Fin L.length, s j • L[j]) v := by
      filter_upwards [hW'.mem_nhds h0'] with s hs
      have hFs := ((hdF (consZeroCLM L.length s) hs).differentiableAt
        (hW.mem_nhds hs)).lineDifferentiableAt (v := Pi.single 0 1)
      have hGs := ((hdG (consZeroCLM L.length s) hs).differentiableAt
        (hW.mem_nhds hs)).lineDifferentiableAt (v := Pi.single 0 1)
      rw [lineDeriv_mul_of_lineDifferentiableAt hFs hGs, consZeroCLM_apply]
      dsimp only [F, G]
      erw [lineDeriv_shift_add, lineDeriv_shift_sub, shiftLinearCLM_cons_zero]
      simp only [shiftLinearCLM_apply]
      ring
    have hsub := iterSliceDeriv_sub_of_contDiffOn hW' (piCoordDirs L.length)
      (by simpa using hcdF1.mul hcdG0) (by simpa using hcdF0.mul hcdG1) h0'
    have hcomp : iterSliceDeriv (piCoordDirs L.length)
          (fun s ↦ lineDeriv ℝ (fun r ↦ F r * G r) (consZeroCLM L.length s)
            (Pi.single 0 1)) 0 =
        iterSliceDeriv ((piCoordDirs L.length).map (consZeroCLM L.length))
          (fun r ↦ lineDeriv ℝ (fun z ↦ F z * G z) r (Pi.single 0 1)) 0 := by
      have hc := iterSliceDeriv_comp_affine (consZeroCLM L.length) 0
        (piCoordDirs L.length) (fun r ↦ lineDeriv ℝ (fun z ↦ F z * G z) r (Pi.single 0 1)) 0
      simpa only [map_zero, zero_add] using hc
    calc
      hirota (v :: L) f g p =
          hirota L (fun q ↦ lineDeriv ℝ f q v) g p -
            hirota L f (fun q ↦ lineDeriv ℝ g q v) p := rfl
      _ = iterSliceDeriv (piCoordDirs L.length)
            (fun s ↦ lineDeriv ℝ f (p + ∑ j : Fin L.length, s j • L[j]) v *
                g (p - ∑ j : Fin L.length, s j • L[j]) -
              f (p + ∑ j : Fin L.length, s j • L[j]) *
                lineDeriv ℝ g (p - ∑ j : Fin L.length, s j • L[j]) v) 0 := by
        rw [ih1, ih2]
        exact hsub.symm
      _ = iterSliceDeriv (piCoordDirs L.length)
            (fun s ↦ lineDeriv ℝ (fun r ↦ F r * G r) (consZeroCLM L.length s)
              (Pi.single 0 1)) 0 :=
        (hevDeriv.symm.iterSliceDeriv_eq (piCoordDirs L.length)).eq_of_nhds
      _ = iterSliceDeriv ((piCoordDirs L.length).map (consZeroCLM L.length))
            (fun r ↦ lineDeriv ℝ (fun z ↦ F z * G z) r (Pi.single 0 1)) 0 := hcomp
      _ = iterSliceDeriv (piCoordDirs (v :: L).length)
            (fun s ↦ f (p + ∑ j : Fin (v :: L).length, s j • (v :: L)[j]) *
              g (p - ∑ j : Fin (v :: L).length, s j • (v :: L)[j])) 0 := by
        have hres : iterSliceDeriv (piCoordDirs (L.length + 1)) (fun z ↦ F z * G z) 0 =
            iterSliceDeriv ((piCoordDirs L.length).map (consZeroCLM L.length))
              (fun r ↦ lineDeriv ℝ (fun z ↦ F z * G z) r (Pi.single 0 1)) 0 := by
          rw [hdirs, iterSliceDeriv_cons]
        rw [← hres]
        simp only [F, G, shiftLinearCLM_apply]
        rfl

private lemma list_perm_exists_equiv {α : Type*} {L₁ L₂ : List α} (h : L₁.Perm L₂) :
    ∃ e : Fin L₁.length ≃ Fin L₂.length, ∀ i : Fin L₁.length, L₂[e i] = L₁[i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons a l₁ l₂ _ ih =>
    rcases ih with ⟨e, he⟩
    refine ⟨{
      toFun := Fin.cases 0 fun j ↦ (e j).succ
      invFun := Fin.cases 0 fun j ↦ (e.symm j).succ
      left_inv := fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i
      right_inv := fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i }, ?_⟩
    intro i
    refine Fin.cases (by simp) (fun j ↦ by simpa using he j) i
  | swap x y l =>
    refine ⟨Equiv.swap (0 : Fin (l.length + 2)) (1 : Fin (l.length + 2)), fun i ↦ ?_⟩
    refine Fin.cases (by simp) (fun k ↦ Fin.cases (by simp) (fun j ↦ ?_) k) i
    have h0 : j.succ.succ ≠ (0 : Fin (l.length + 2)) := Fin.succ_ne_zero _
    have h1 : j.succ.succ ≠ (1 : Fin (l.length + 2)) := by
      intro h
      exact Fin.succ_ne_zero _ (Fin.succ_injective _ h)
    have hsw : Equiv.swap (0 : Fin (l.length + 2)) (1 : Fin (l.length + 2)) j.succ.succ =
        j.succ.succ :=
      Equiv.swap_apply_of_ne_of_ne h0 h1
    simp [hsw]
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁, he₁⟩
    rcases ih₂ with ⟨e₂, he₂⟩
    exact ⟨e₁.trans e₂, fun i ↦ by simp [he₂ (e₁ i), he₁ i]⟩

private lemma piCoordDirs_perm_equiv {m n : ℕ} (e : Fin m ≃ Fin n) :
    ((piCoordDirs m).map
        (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n ↦ ℝ) e)).Perm
      (piCoordDirs n) := by
  let Φ := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n ↦ ℝ) e
  have hsingle : ∀ i : Fin m, Φ (Pi.single i (1 : ℝ)) = Pi.single (e i) (1 : ℝ) := by
    intro i
    ext k
    obtain ⟨j, rfl⟩ := e.surjective k
    change (Equiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e) (Pi.single i (1 : ℝ)) (e j) =
      (Pi.single (e i) (1 : ℝ) : Fin n → ℝ) (e j)
    rw [Equiv.piCongrLeft_apply_apply]
    simp [Pi.single_apply, e.injective.eq_iff]
  have hmap : (piCoordDirs m).map Φ = ((List.finRange m).map e).map (Pi.single · (1 : ℝ)) := by
    rw [piCoordDirs, List.map_ofFn]
    simpa [List.ofFn_eq_map, Function.comp_def] using
      congrArg (fun f : Fin m → Fin n → ℝ ↦ List.ofFn f) (funext hsingle)
  have hfin : ((List.finRange m).map e).Perm (List.finRange n) := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange m).map e.injective)
      (List.nodup_finRange n)]
    intro j
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨e.symm j, e.apply_symm_apply j⟩
  rw [hmap, piCoordDirs, List.ofFn_eq_map]
  exact hfin.map _

/-- Permutation symmetry (`Thm. (b)`): if `L₁` and `L₂` are permutations and `f`, `g` have `C^|L₁|`
shifted slices near `0`, then `D_{L₁}(f · g)(p) = D_{L₂}(f · g)(p)`. -/
theorem _root_.List.Perm.hirota_eq {L₁ L₂ : List E} (h : L₁.Perm L₂) (f g : E → ℝ) (p : E)
    {W : Set (Fin L₁.length → ℝ)} (hW : IsOpen W) (h0 : (0 : Fin L₁.length → ℝ) ∈ W)
    (hf : ContDiffOn ℝ L₁.length (fun s ↦ f (p + ∑ j : Fin L₁.length, s j • L₁[j])) W)
    (hg : ContDiffOn ℝ L₁.length (fun s ↦ g (p - ∑ j : Fin L₁.length, s j • L₁[j])) W) :
    hirota L₁ f g p = hirota L₂ f g p := by
  rcases list_perm_exists_equiv h with ⟨e, he⟩
  let Φ := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin L₂.length ↦ ℝ) e
  let W₂ : Set (Fin L₂.length → ℝ) := Φ.symm ⁻¹' W
  have hW₂ : IsOpen W₂ := hW.preimage Φ.symm.continuous
  have h0₂ : (0 : Fin L₂.length → ℝ) ∈ W₂ := by simpa [W₂] using h0
  have hsymm_eval : ∀ (s : Fin L₂.length → ℝ) (j : Fin L₂.length),
      (Φ.symm s) (e.symm j) = s j := fun s j ↦ by
    change (Equiv.piCongrLeft (fun _ : Fin L₂.length ↦ ℝ) e).symm s (e.symm j) = s j
    rw [Equiv.piCongrLeft_symm_apply, e.apply_symm_apply]
  have hsum : ∀ s : Fin L₂.length → ℝ,
      (∑ j : Fin L₂.length, s j • L₂[j]) = ∑ i : Fin L₁.length, (Φ.symm s) i • L₁[i] := by
    intro s
    refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
    have hej : L₁[e.symm j] = L₂[j] := by simpa using (he (e.symm j)).symm
    rw [hsymm_eval s j, hej]
  have hlen : (L₂.length : ℕ∞ω) ≤ L₁.length := by rw [h.length_eq]
  have hf₂ : ContDiffOn ℝ L₂.length
      (fun s ↦ f (p + ∑ j : Fin L₂.length, s j • L₂[j])) W₂ := by
    have hc := (hf.of_le hlen).comp Φ.symm.contDiff.contDiffOn (Set.mapsTo_preimage _ _)
    exact hc.congr fun s _ ↦ by dsimp only [Function.comp_def]; rw [hsum s]
  have hg₂ : ContDiffOn ℝ L₂.length
      (fun s ↦ g (p - ∑ j : Fin L₂.length, s j • L₂[j])) W₂ := by
    have hc := (hg.of_le hlen).comp Φ.symm.contDiff.contDiffOn (Set.mapsTo_preimage _ _)
    exact hc.congr fun s _ ↦ by dsimp only [Function.comp_def]; rw [hsum s]
  rw [hirota_shift_repr L₁ f g p hW h0 hf hg, hirota_shift_repr L₂ f g p hW₂ h0₂ hf₂ hg₂]
  have hfg₂ : ContDiffOn ℝ L₂.length
      (fun s ↦ f (p + ∑ j : Fin L₂.length, s j • L₂[j]) *
        g (p - ∑ j : Fin L₂.length, s j • L₂[j])) W₂ := hf₂.mul hg₂
  have hpermDeriv := (piCoordDirs_perm_equiv e).iterSliceDeriv_eq_of_contDiffOn hW₂ hfg₂
    (by simp [List.length_map, piCoordDirs_length, h.length_eq]) h0₂
  have hcomp := iterSliceDeriv_comp_affine Φ.toContinuousLinearMap 0 (piCoordDirs L₁.length)
    (fun s ↦ f (p + ∑ j : Fin L₂.length, s j • L₂[j]) *
      g (p - ∑ j : Fin L₂.length, s j • L₂[j])) 0
  simp only [map_zero, zero_add, ContinuousLinearEquiv.coe_coe] at hcomp
  have hfn : (fun s : Fin L₁.length → ℝ ↦
      f (p + ∑ j : Fin L₂.length, (Φ s) j • L₂[j]) *
        g (p - ∑ j : Fin L₂.length, (Φ s) j • L₂[j])) =
      fun s ↦ f (p + ∑ j : Fin L₁.length, s j • L₁[j]) *
        g (p - ∑ j : Fin L₁.length, s j • L₁[j]) := by
    ext s
    have hs := hsum (Φ s)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hs
    rw [hs]
  rw [← hfn, hcomp]
  exact hpermDeriv

/-- Open-set `C^|L₁|` specialization of `List.Perm.hirota_eq`. -/
theorem _root_.List.Perm.hirota_eq_of_contDiffOn {L₁ L₂ : List E} (h : L₁.Perm L₂)
    {f g : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ L₁.length f s) (hg : ContDiffOn ℝ L₁.length g s)
    {p : E} (hp : p ∈ s) :
    hirota L₁ f g p = hirota L₂ f g p := by
  let S₁ : (Fin L₁.length → ℝ) → E := fun r ↦ p + shiftLinearCLM L₁ r
  let S₂ : (Fin L₁.length → ℝ) → E := fun r ↦ p - shiftLinearCLM L₁ r
  let W : Set (Fin L₁.length → ℝ) := S₁ ⁻¹' s ∩ S₂ ⁻¹' s
  have hS₁ : ContDiff ℝ L₁.length S₁ :=
    contDiff_const.add (shiftLinearCLM L₁).contDiff
  have hS₂ : ContDiff ℝ L₁.length S₂ :=
    contDiff_const.sub (shiftLinearCLM L₁).contDiff
  have hW : IsOpen W := (hs.preimage hS₁.continuous).inter (hs.preimage hS₂.continuous)
  have h0 : (0 : Fin L₁.length → ℝ) ∈ W := by simp [W, S₁, S₂, hp]
  have hfW : ContDiffOn ℝ L₁.length
      (fun r ↦ f (p + ∑ j : Fin L₁.length, r j • L₁[j])) W := by
    simpa only [Function.comp_def, S₁, shiftLinearCLM_apply] using hf.comp hS₁.contDiffOn
      fun _ hmem ↦ ((Set.mem_inter_iff _ _ _).mp hmem).1
  have hgW : ContDiffOn ℝ L₁.length
      (fun r ↦ g (p - ∑ j : Fin L₁.length, r j • L₁[j])) W := by
    simpa only [Function.comp_def, S₂, shiftLinearCLM_apply] using hg.comp hS₂.contDiffOn
      fun _ hmem ↦ ((Set.mem_inter_iff _ _ _).mp hmem).2
  exact h.hirota_eq f g p hW h0 hfW hgW

end ShiftAndPerm

/-! ### 5. Affine Exponential Dispersion Law -/

section ExponentialDispersion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Inner-product dispersion polynomial `P_L(w) = ∏ v ∈ L, ⟪w, v⟫` on a real inner product
space. -/
@[expose] def hirotaDispersionPoly {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : List H) (w : H) : ℝ :=
  (L.map fun v ↦ ⟪w, v⟫).prod

theorem hirotaDispersionPoly_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : List H) (w : H) :
    hirotaDispersionPoly L w = (L.map fun v ↦ ⟪w, v⟫).prod := rfl

@[simp, grind =]
theorem hirotaDispersionPoly_nil {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w : H) : hirotaDispersionPoly ([] : List H) w = 1 := rfl

@[simp, grind =]
theorem hirotaDispersionPoly_cons {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : H) (L : List H) (w : H) :
    hirotaDispersionPoly (v :: L) w = ⟪w, v⟫ * hirotaDispersionPoly L w := rfl

private lemma lineDeriv_exp_affine (ℓ : E →L[ℝ] ℝ) (c : ℝ) (q v : E) :
    lineDeriv ℝ (fun x ↦ Real.exp (ℓ x + c)) q v = ℓ v * Real.exp (ℓ q + c) := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (ℓ (q + t • v) + c))
      (Real.exp (ℓ q + c) * ℓ v) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ ℓ (q + t • v) + c) (ℓ v) 0 := by
      have hfn : (fun t : ℝ ↦ ℓ (q + t • v) + c) = fun t : ℝ ↦ (ℓ q + c) + ℓ v * t := by
        ext t
        simp [map_add, map_smul, smul_eq_mul]
        ring
      rw [hfn]
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (ℓ v)).const_add (ℓ q + c)
    simpa using hlin.exp
  rw [lineDeriv, hd.deriv, mul_comm]

/-- Affine exponential dispersion law: `D_L(e^{ℓ₁+c₁} · e^{ℓ₂+c₂})(p)` factors as
`∏_{v ∈ L} (ℓ₁(v) - ℓ₂(v)) * exp((ℓ₁ p + c₁) + (ℓ₂ p + c₂))`. -/
theorem hirota_exp_affine (L : List E) (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) (c₁ c₂ : ℝ) (p : E) :
    hirota L (fun x ↦ Real.exp (ℓ₁ x + c₁)) (fun x ↦ Real.exp (ℓ₂ x + c₂)) p =
      (L.map fun v ↦ ℓ₁ v - ℓ₂ v).prod * Real.exp ((ℓ₁ p + c₁) + (ℓ₂ p + c₂)) := by
  induction L with
  | nil => simp [Real.exp_add]
  | cons v L ih =>
    simp only [hirota_cons, List.map_cons, List.prod_cons]
    have h1 : (fun q ↦ lineDeriv ℝ (fun x ↦ Real.exp (ℓ₁ x + c₁)) q v) =
        fun q ↦ ℓ₁ v * Real.exp (ℓ₁ q + c₁) := funext fun q ↦ lineDeriv_exp_affine ℓ₁ c₁ q v
    have h2 : (fun q ↦ lineDeriv ℝ (fun x ↦ Real.exp (ℓ₂ x + c₂)) q v) =
        fun q ↦ ℓ₂ v * Real.exp (ℓ₂ q + c₂) := funext fun q ↦ lineDeriv_exp_affine ℓ₂ c₂ q v
    rw [h1, h2, hirota_const_mul_left, hirota_const_mul_right, ih]
    ring

/-- Inner-product specialization of `hirota_exp_affine` (`D_L(e^{η₁} · e^{η₂})`). -/
theorem hirota_exp_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : List H) (k₁ k₂ : H) (c₁ c₂ : ℝ) (p : H) :
    hirota L (fun x ↦ Real.exp (⟪k₁, x⟫ + c₁)) (fun x ↦ Real.exp (⟪k₂, x⟫ + c₂)) p =
      hirotaDispersionPoly L (k₁ - k₂) * Real.exp ((⟪k₁, p⟫ + c₁) + (⟪k₂, p⟫ + c₂)) := by
  let ℓ₁ : H →L[ℝ] ℝ := innerSL ℝ k₁
  let ℓ₂ : H →L[ℝ] ℝ := innerSL ℝ k₂
  have h := hirota_exp_affine L ℓ₁ ℓ₂ c₁ c₂ p
  have h1 : (fun x ↦ Real.exp (ℓ₁ x + c₁)) = fun x ↦ Real.exp (⟪k₁, x⟫ + c₁) := by
    ext x; simp [ℓ₁, innerSL_apply_apply ℝ]
  have h2 : (fun x ↦ Real.exp (ℓ₂ x + c₂)) = fun x ↦ Real.exp (⟪k₂, x⟫ + c₂) := by
    ext x; simp [ℓ₂, innerSL_apply_apply ℝ]
  have hprod : (L.map fun v ↦ ℓ₁ v - ℓ₂ v).prod = hirotaDispersionPoly L (k₁ - k₂) := by
    rw [hirotaDispersionPoly_def]
    congr 1
    refine List.map_congr_left fun v _ ↦ ?_
    simp [ℓ₁, ℓ₂, innerSL_apply_apply ℝ, inner_sub_left]
  rw [h1, h2, innerSL_apply_apply ℝ, innerSL_apply_apply ℝ, hprod] at h
  exact h

end ExponentialDispersion

end HirotaBilinear
