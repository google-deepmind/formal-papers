/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SteenrodAlgebra.MilnorPolynomialAction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Mod-$p$ Steenrod--Milnor Operations on Exterior--Polynomial Algebras

For a parameter $p \in \mathbb{N}$ and an arbitrary variable index type $\iota$, let
\[
  P_\iota := E_{\mathbb{Z}/p\mathbb{Z}}(x_k : k \in \iota) \otimes_{\mathbb{Z}/p\mathbb{Z}}
    (\mathbb{Z}/p\mathbb{Z})[y_k : k \in \iota]
\]
be the tensor product of the exterior algebra on $(x_k)_{k \in \iota}$ and the multivariate
polynomial ring on $(y_k)_{k \in \iota}$. Viewing the Milnor dual Steenrod algebra
$\mathcal{A}_p^* = E(\tau_0, \tau_1, \dots) \otimes (\mathbb{Z}/p\mathbb{Z})[\xi_1, \xi_2, \dots]$
as acting via the graded coaction sending
\[
  x_k \longmapsto 1 \otimes x_k + \sum_{s \ge 0} \tau_s \otimes y_k^{p^s}, \qquad
  y_k \longmapsto 1 \otimes y_k + \sum_{i \ge 1} \xi_i \otimes y_k^{p^i},
\]
extracting the coefficient of the dual Milnor monomial $\tau_S \xi^R$ defines the
$(\mathbb{Z}/p\mathbb{Z})$-linear Steenrod--Milnor operation
$\mathrm{St}^{S, R} : P_\iota \to P_\iota$ for every finite subset $S \subset \mathbb{N}$ and
finitely supported sequence $R : \mathbb{N}_+ \to_0 \mathbb{N}$.

## Main declarations

* `AlgebraicTopology.PolynomialExteriorAlgebra`, `AlgebraicTopology.extGen`,
  `AlgebraicTopology.polyGen`: the algebra $P_\iota$ and its exterior and polynomial generators
  $x_k, y_k$.
* `AlgebraicTopology.milnorOp`: the full Steenrod--Milnor operations $\mathrm{St}^{S, R}$ on
  $P_\iota$, extending `AlgebraicTopology.milnorPolyOp`.
* `AlgebraicTopology.milnorOp_empty_mul`, `AlgebraicTopology.milnorOp_mul_of_mem_exteriorPower`,
  `AlgebraicTopology.milnorOp_eq_zero_of_exteriorPower_lt`,
  `AlgebraicTopology.milnorOp_eq_zero_of_totalDegree_lt`,
  `AlgebraicTopology.milnorOp_singleton_extGen_mul_witness`: the sign-free Cartan formula for
  $S = \emptyset$, the graded Koszul Cartan formula for arbitrary $(S, R)$, exterior and polynomial
  stability, and the explicit odd-characteristic Koszul sign witness on $x_j x_k$.

## References

* Nguyen Thai Hoa, Pham Thi Kim Minh, Nguyen Sum, *On the action of the Steenrod-Milnor
  operations on the invariants of the general linear groups*, arXiv:1710.05326 (2017) (source
  licensed under CC BY 4.0).
-/

public section

namespace AlgebraicTopology

open scoped TensorProduct

/-! ### 1. The Exterior--Polynomial Algebra $P_\iota$ -/

section AlgebraCarrier

/-- The exterior--polynomial algebra
$E_{\mathbb{Z}/p\mathbb{Z}}(x_k : k \in \iota) \otimes_{\mathbb{Z}/p\mathbb{Z}}
(\mathbb{Z}/p\mathbb{Z})[y_k : k \in \iota]$. -/
abbrev PolynomialExteriorAlgebra (p : ℕ) (ι : Type*) : Type _ :=
  ExteriorAlgebra (ZMod p) (ι →₀ ZMod p) ⊗[ZMod p] MvPolynomial ι (ZMod p)

variable (p : ℕ) {ι : Type*}

/-- Exterior generator $x_k := \iota(e_k) \otimes 1 \in P_\iota$. -/
noncomputable def extGen (k : ι) : PolynomialExteriorAlgebra p ι :=
  ExteriorAlgebra.ι (ZMod p) (Finsupp.single k 1) ⊗ₜ[ZMod p] (1 : MvPolynomial ι (ZMod p))

/-- Explicit unfolding of `AlgebraicTopology.extGen`. -/
theorem extGen_def (k : ι) :
    extGen p k =
      ExteriorAlgebra.ι (ZMod p) (Finsupp.single k 1) ⊗ₜ[ZMod p] (1 : MvPolynomial ι (ZMod p)) := by
  rw [extGen]

/-- Polynomial generator $y_k := 1 \otimes X_k \in P_\iota$. -/
noncomputable def polyGen (k : ι) : PolynomialExteriorAlgebra p ι :=
  (1 : ExteriorAlgebra (ZMod p) (ι →₀ ZMod p)) ⊗ₜ[ZMod p] MvPolynomial.X k

/-- Explicit unfolding of `AlgebraicTopology.polyGen`. -/
theorem polyGen_def (k : ι) :
    polyGen p k = (1 : ExteriorAlgebra (ZMod p) (ι →₀ ZMod p)) ⊗ₜ[ZMod p] MvPolynomial.X k := by
  rw [polyGen]

/-- Every exterior generator squares to zero: $x_k^2 = 0$. -/
@[simp] theorem extGen_sq_zero (k : ι) : extGen p k * extGen p k = 0 := by
  rw [extGen_def, Algebra.TensorProduct.tmul_mul_tmul, ExteriorAlgebra.ι_sq_zero,
    TensorProduct.zero_tmul]

/-- Exterior generators anticommute: $x_j x_k + x_k x_j = 0$. -/
@[simp] theorem extGen_mul_swap (j k : ι) :
    extGen p j * extGen p k + extGen p k * extGen p j = 0 := by
  rw [extGen_def, extGen_def, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.add_tmul,
    ExteriorAlgebra.ι_add_mul_swap, TensorProduct.zero_tmul]

/-- Polynomial generators lie in the center of $P_\iota$. -/
theorem polyGen_comm (k : ι) (u : PolynomialExteriorAlgebra p ι) :
    polyGen p k * u = u * polyGen p k := by
  induction u using TensorProduct.inductionOn with
  | tmul a f =>
    simp only [polyGen_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_comm]
  | add u₁ u₂ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]

/-- Exterior and polynomial generators commute: $x_j y_k = y_k x_j$. -/
theorem extGen_mul_polyGen (j k : ι) :
    extGen p j * polyGen p k = polyGen p k * extGen p j :=
  (polyGen_comm p k (extGen p j)).symm

/-- `includeRight` sends the polynomial variable `MvPolynomial.X k` to `polyGen p k`. -/
theorem includeRight_X_eq_polyGen (k : ι) :
    (Algebra.TensorProduct.includeRight :
      MvPolynomial ι (ZMod p) →ₐ[ZMod p] PolynomialExteriorAlgebra p ι) (MvPolynomial.X k) =
      polyGen p k := by
  rw [polyGen_def, Algebra.TensorProduct.includeRight_apply]

/-- Canonical embedding `MvPolynomial ι (ZMod p) →ₐ[ZMod p] PolynomialExteriorAlgebra p ι` is
injective. -/
theorem includeRight_poly_injective :
    Function.Injective
      (Algebra.TensorProduct.includeRight :
        MvPolynomial ι (ZMod p) →ₐ[ZMod p] PolynomialExteriorAlgebra p ι) := by
  let inv : PolynomialExteriorAlgebra p ι →ₗ[ZMod p] MvPolynomial ι (ZMod p) :=
    (TensorProduct.lid (ZMod p) (MvPolynomial ι (ZMod p))).toLinearMap.comp
      (ExteriorAlgebra.algebraMapInv.toLinearMap.rTensor (MvPolynomial ι (ZMod p)))
  refine Function.LeftInverse.injective (g := inv) fun f ↦ ?_
  change inv (1 ⊗ₜ[ZMod p] f) = f
  simp [inv]

end AlgebraCarrier

/-! ### 2. Full Steenrod--Milnor Operations $\mathrm{St}^{S, R}$ on $P_\iota$ -/

section FullMilnorAction

variable (p : ℕ) {ι : Type*}

private abbrev DualTauAlg (p : ℕ) : Type :=
  ExteriorAlgebra (ZMod p) (ℕ →₀ ZMod p)

private abbrev ExtGenAlg (p : ℕ) (ι : Type*) : Type _ :=
  ExteriorAlgebra (ZMod p) (ι →₀ ZMod p)

private abbrev DualExtMix (p : ℕ) (ι : Type*) : Type _ :=
  (fun i : ℕ ↦ ⋀[ZMod p]^i (ℕ →₀ ZMod p)) ᵍ⊗[ZMod p]
    (fun j : ℕ ↦ ⋀[ZMod p]^j (ι →₀ ZMod p))

private abbrev CoactTarget (p : ℕ) (ι : Type*) : Type _ :=
  DualExtMix p ι ⊗[ZMod p] MvPolynomial ℕ+ (MvPolynomial ι (ZMod p))

private noncomputable def dualExtOf (p : ℕ) (ι : Type*) :
    DualTauAlg p ⊗[ZMod p] ExtGenAlg p ι ≃ₗ[ZMod p] DualExtMix p ι :=
  GradedTensorProduct.of (ZMod p)
    (fun i : ℕ ↦ ⋀[ZMod p]^i (ℕ →₀ ZMod p))
    (fun j : ℕ ↦ ⋀[ZMod p]^j (ι →₀ ZMod p))

private noncomputable def tauBasis (p : ℕ) : Module.Basis (Finset ℕ) (ZMod p) (DualTauAlg p) :=
  (Finsupp.basisSingleOne : Module.Basis ℕ (ZMod p) (ℕ →₀ ZMod p)).ExteriorAlgebra

private noncomputable def tauGen (p : ℕ) (s : ℕ) : DualTauAlg p :=
  ExteriorAlgebra.ι (ZMod p) (Finsupp.single s 1)

private noncomputable def dualExtLeft (p : ℕ) (ι : Type*) (x : DualTauAlg p) : DualExtMix p ι :=
  x ᵍ⊗ₜ[ZMod p] 1

private noncomputable def dualExtRight (p : ℕ) (ι : Type*) (y : ExtGenAlg p ι) : DualExtMix p ι :=
  1 ᵍ⊗ₜ[ZMod p] y

private lemma tauGen_tmul_sq_zero (s : ℕ) :
    dualExtLeft p ι (tauGen p s) * dualExtLeft p ι (tauGen p s) = 0 := by
  let a : ⋀[ZMod p]^1 (ℕ →₀ ZMod p) := ⟨tauGen p s, by simp [tauGen]⟩
  change ((a : DualTauAlg p) ᵍ⊗ₜ[ZMod p] (1 : ExtGenAlg p ι)) *
    ((a : DualTauAlg p) ᵍ⊗ₜ[ZMod p] (1 : ExtGenAlg p ι)) = 0
  rw [GradedTensorProduct.tmul_one_mul_coe_tmul]
  have h0 : (a : DualTauAlg p) * (a : DualTauAlg p) = 0 := ExteriorAlgebra.ι_sq_zero _
  rw [h0]; simp [GradedTensorProduct.tmul, TensorProduct.zero_tmul]

private lemma ext_tmul_sq_zero (v : ι →₀ ZMod p) :
    dualExtRight p ι (ExteriorAlgebra.ι (ZMod p) v) *
      dualExtRight p ι (ExteriorAlgebra.ι (ZMod p) v) = 0 := by
  let b : ⋀[ZMod p]^1 (ι →₀ ZMod p) := ⟨ExteriorAlgebra.ι (ZMod p) v, by simp⟩
  change ((1 : DualTauAlg p) ᵍ⊗ₜ[ZMod p] (b : ExtGenAlg p ι)) *
    ((1 : DualTauAlg p) ᵍ⊗ₜ[ZMod p] (b : ExtGenAlg p ι)) = 0
  rw [GradedTensorProduct.tmul_coe_mul_one_tmul]
  have h0 : (b : ExtGenAlg p ι) * (b : ExtGenAlg p ι) = 0 := ExteriorAlgebra.ι_sq_zero _
  rw [h0]; simp [GradedTensorProduct.tmul, TensorProduct.tmul_zero]

private lemma tauGen_tmul_swap (s t : ℕ) :
    dualExtLeft p ι (tauGen p s) * dualExtLeft p ι (tauGen p t) +
      dualExtLeft p ι (tauGen p t) * dualExtLeft p ι (tauGen p s) = 0 := by
  let a₁ : ⋀[ZMod p]^1 (ℕ →₀ ZMod p) := ⟨tauGen p s, by simp [tauGen]⟩
  let a₂ : ⋀[ZMod p]^1 (ℕ →₀ ZMod p) := ⟨tauGen p t, by simp [tauGen]⟩
  change ((a₁ : DualTauAlg p) ᵍ⊗ₜ[ZMod p] (1 : ExtGenAlg p ι)) *
      ((a₂ : DualTauAlg p) ᵍ⊗ₜ[ZMod p] (1 : ExtGenAlg p ι)) +
    ((a₂ : DualTauAlg p) ᵍ⊗ₜ[ZMod p] (1 : ExtGenAlg p ι)) *
      ((a₁ : DualTauAlg p) ᵍ⊗ₜ[ZMod p] (1 : ExtGenAlg p ι)) = 0
  rw [GradedTensorProduct.tmul_one_mul_coe_tmul, GradedTensorProduct.tmul_one_mul_coe_tmul]
  change dualExtOf p ι ((↑a₁ * ↑a₂ : DualTauAlg p) ⊗ₜ[ZMod p] (1 : ExtGenAlg p ι)) +
    dualExtOf p ι ((↑a₂ * ↑a₁ : DualTauAlg p) ⊗ₜ[ZMod p] (1 : ExtGenAlg p ι)) = 0
  have h0 : (a₁ : DualTauAlg p) * a₂ + a₂ * a₁ = 0 := ExteriorAlgebra.ι_add_mul_swap _ _
  rw [← map_add, ← TensorProduct.add_tmul, h0, TensorProduct.zero_tmul, map_zero]

private lemma tauGen_tmul_ext_swap (s : ℕ) (v : ι →₀ ZMod p) :
    dualExtLeft p ι (tauGen p s) * dualExtRight p ι (ExteriorAlgebra.ι (ZMod p) v) +
      dualExtRight p ι (ExteriorAlgebra.ι (ZMod p) v) * dualExtLeft p ι (tauGen p s) = 0 := by
  let a : ⋀[ZMod p]^1 (ℕ →₀ ZMod p) := ⟨tauGen p s, by simp [tauGen]⟩
  let b : ⋀[ZMod p]^1 (ι →₀ ZMod p) := ⟨ExteriorAlgebra.ι (ZMod p) v, by simp⟩
  have h1 : dualExtLeft p ι (tauGen p s) * dualExtRight p ι (ExteriorAlgebra.ι (ZMod p) v) =
      (a : DualTauAlg p) ᵍ⊗ₜ[ZMod p] (b : ExtGenAlg p ι) := by
    simp [dualExtLeft, dualExtRight, a, b, GradedTensorProduct.tmul_one_mul_one_tmul]
  have h2 : dualExtRight p ι (ExteriorAlgebra.ι (ZMod p) v) * dualExtLeft p ι (tauGen p s) =
      -((a : DualTauAlg p) ᵍ⊗ₜ[ZMod p] (b : ExtGenAlg p ι)) := by
    change ((1 : DualTauAlg p) ᵍ⊗ₜ[ZMod p] (b : ExtGenAlg p ι)) *
      ((a : DualTauAlg p) ᵍ⊗ₜ[ZMod p] (1 : ExtGenAlg p ι)) = _
    rw [GradedTensorProduct.tmul_coe_mul_coe_tmul]
    simp [Units.neg_smul]
  rw [h1, h2, add_neg_cancel]

private lemma sum_ext_tmul_comm_sq_zero {E C α : Type*} [Ring E] [CommRing C]
    [Algebra (ZMod p) E] [Algebra (ZMod p) C] (s : Finset α)
    (a : α → E) (c : α → C) (ha_sq : ∀ i ∈ s, a i * a i = 0)
    (ha_swap : ∀ i ∈ s, ∀ j ∈ s, a i * a j + a j * a i = 0) :
    (∑ i ∈ s, a i ⊗ₜ[ZMod p] c i) * (∑ i ∈ s, a i ⊗ₜ[ZMod p] c i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    have ha_sq' : ∀ i ∈ s, a i * a i = 0 := fun i hi ↦ ha_sq i (Finset.mem_insert_of_mem hi)
    have ha_swap' : ∀ i ∈ s, ∀ j ∈ s, a i * a j + a j * a i = 0 := fun i hi j hj ↦
      ha_swap i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi₀, add_mul, mul_add, mul_add]
    have h00 : (a i₀ ⊗ₜ[ZMod p] c i₀) * (a i₀ ⊗ₜ[ZMod p] c i₀) = 0 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, ha_sq i₀ (Finset.mem_insert_self i₀ s),
        TensorProduct.zero_tmul]
    have hcross : (a i₀ ⊗ₜ[ZMod p] c i₀) * (∑ j ∈ s, a j ⊗ₜ[ZMod p] c j) +
        (∑ j ∈ s, a j ⊗ₜ[ZMod p] c j) * (a i₀ ⊗ₜ[ZMod p] c i₀) = 0 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm (c j) (c i₀), ← TensorProduct.add_tmul,
        ha_swap i₀ (Finset.mem_insert_self i₀ s) j (Finset.mem_insert_of_mem hj),
        TensorProduct.zero_tmul]
    rw [h00, zero_add, ← add_assoc, ih ha_sq' ha_swap', add_zero, hcross]

private lemma C_smul_zmod {p : ℕ} {ι : Type*} (r : ZMod p) (g : MvPolynomial ι (ZMod p)) :
    (MvPolynomial.C (R := MvPolynomial ι (ZMod p)) (σ := ℕ+) (r • g)) =
      r • MvPolynomial.C g := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, MvPolynomial.C_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply (ZMod p) (MvPolynomial ι (ZMod p))
      (MvPolynomial ℕ+ (MvPolynomial ι (ZMod p)))]

private noncomputable def milnorExtLiftLinear (M : ℕ) :
    (ι →₀ ZMod p) →ₗ[ZMod p] CoactTarget p ι where
  toFun v :=
    dualExtRight p ι (ExteriorAlgebra.ι (ZMod p) v) ⊗ₜ[ZMod p] 1 +
      ∑ s ∈ Finset.range (M + 1),
        dualExtLeft p ι (tauGen p s) ⊗ₜ[ZMod p]
          MvPolynomial.C
            (Finsupp.linearCombination (ZMod p) (fun k ↦ MvPolynomial.X k ^ (p ^ s)) v)
  map_add' v w := by
    simp only [map_add, dualExtRight, GradedTensorProduct.tmul, TensorProduct.tmul_add,
      TensorProduct.add_tmul, Finset.sum_add_distrib]
    abel
  map_smul' r v := by
    simp only [map_smul, RingHom.id_apply, dualExtRight, GradedTensorProduct.tmul,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', Finset.smul_sum, smul_add]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [C_smul_zmod, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul']

private lemma milnorExtLiftLinear_sq_zero (M : ℕ) (v : ι →₀ ZMod p) :
    milnorExtLiftLinear p M v * milnorExtLiftLinear p M v = 0 := by
  let a : Option (Fin (M + 1)) → DualExtMix p ι :=
    Option.elim' (dualExtRight p ι (ExteriorAlgebra.ι (ZMod p) v))
      fun s ↦ dualExtLeft p ι (tauGen p s.val)
  let c : Option (Fin (M + 1)) → MvPolynomial ℕ+ (MvPolynomial ι (ZMod p)) :=
    Option.elim' 1 fun s ↦
      MvPolynomial.C (Finsupp.linearCombination (ZMod p) (fun k ↦ MvPolynomial.X k ^ (p ^ s.val)) v)
  have hsum : milnorExtLiftLinear p M v =
      ∑ o ∈ (Finset.univ : Finset (Option (Fin (M + 1)))), a o ⊗ₜ[ZMod p] c o := by
    rw [Fintype.sum_option, Finset.sum_fin_eq_sum_range]
    dsimp only [milnorExtLiftLinear, LinearMap.coe_mk, AddHom.coe_mk, a, c]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp [Finset.mem_range.mp hs]
  rw [hsum]
  refine sum_ext_tmul_comm_sq_zero p Finset.univ a c (fun o _ ↦ ?_) (fun o₁ _ o₂ _ ↦ ?_)
  · rcases o with _ | s
    · exact ext_tmul_sq_zero p v
    · exact tauGen_tmul_sq_zero p s.val
  · rcases o₁ with _ | s₁ <;> rcases o₂ with _ | s₂
    · simp only [a, Option.elim'_none, ← two_nsmul]
      rw [ext_tmul_sq_zero p v, smul_zero]
    · exact (add_comm _ _).trans (tauGen_tmul_ext_swap p s₂.val v)
    · exact tauGen_tmul_ext_swap p s₁.val v
    · exact tauGen_tmul_swap p s₁.val s₂.val

private lemma commute_tmul_one_tmul {d : DualExtMix p ι}
    {g₁ g₂ : MvPolynomial ℕ+ (MvPolynomial ι (ZMod p))} :
    Commute (d ⊗ₜ[ZMod p] g₁) ((1 : DualExtMix p ι) ⊗ₜ[ZMod p] g₂) := by
  simp only [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_comm]

private noncomputable def milnorCoactTrunc (p : ℕ) (ι : Type*) (M N : ℕ) :
    PolynomialExteriorAlgebra p ι →ₐ[ZMod p] CoactTarget p ι :=
  Algebra.TensorProduct.lift
    (ExteriorAlgebra.lift (ZMod p) ⟨milnorExtLiftLinear p M, milnorExtLiftLinear_sq_zero p M⟩)
    (Algebra.TensorProduct.includeRight.comp (totalMilnorPolyTrunc p N))
    fun a f ↦ by
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply]
      induction a using ExteriorAlgebra.induction with
      | algebraMap r =>
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
        exact Commute.smul_left (Commute.one_left (1 ⊗ₜ[ZMod p] totalMilnorPolyTrunc p N f)) r
      | ι v =>
        simp only [ExteriorAlgebra.lift_ι_apply, milnorExtLiftLinear, LinearMap.coe_mk,
          AddHom.coe_mk]
        refine Commute.add_left (commute_tmul_one_tmul p)
          (Finset.sum_induction _ (fun z ↦ Commute z (1 ⊗ₜ[ZMod p] totalMilnorPolyTrunc p N f))
            (fun _ _ h₁ h₂ ↦ h₁.add_left h₂) (Commute.zero_left _)
            fun s _ ↦ commute_tmul_one_tmul p)
      | mul x y hx hy => rw [map_mul]; exact hx.mul_left hy
      | add x y hx hy => rw [map_add]; exact hx.add_left hy

private noncomputable def extCoeff (p : ℕ) (ι : Type*) (S : Finset ℕ) :
    DualExtMix p ι →ₗ[ZMod p] ExtGenAlg p ι :=
  (TensorProduct.lid (ZMod p) (ExtGenAlg p ι)).toLinearMap ∘ₗ
    (((tauBasis p).coord S).rTensor (ExtGenAlg p ι)) ∘ₗ
    (dualExtOf p ι).symm.toLinearMap

private noncomputable def extractSR (p : ℕ) (ι : Type*) (S : Finset ℕ) (R : ℕ+ →₀ ℕ) :
    CoactTarget p ι →ₗ[ZMod p] PolynomialExteriorAlgebra p ι :=
  TensorProduct.map (extCoeff p ι S)
    ((MvPolynomial.lcoeff (MvPolynomial ι (ZMod p)) R).restrictScalars (ZMod p))

/-- Steenrod--Milnor operation $\mathrm{St}^{S, R} : P_\iota \to P_\iota$ on the
exterior--polynomial algebra $P_\iota$, extracted as the dual Milnor coefficient of $\tau_S \xi^R$
under the coaction. -/
noncomputable def milnorOp (S : Finset ℕ) (R : ℕ+ →₀ ℕ) :
    PolynomialExteriorAlgebra p ι →ₗ[ZMod p] PolynomialExteriorAlgebra p ι :=
  (extractSR p ι S R).comp
    (milnorCoactTrunc p ι (S.sup id) (R.support.sup PNat.val)).toLinearMap

private lemma milnorOp_def_priv (S : Finset ℕ) (R : ℕ+ →₀ ℕ) (u : PolynomialExteriorAlgebra p ι) :
    milnorOp p S R u =
      extractSR p ι S R (milnorCoactTrunc p ι (S.sup id) (R.support.sup PNat.val) u) := by
  rw [milnorOp]; rfl

private lemma tauBasis_empty : tauBasis p ∅ = (1 : DualTauAlg p) := by
  change (Finsupp.basisSingleOne : Module.Basis ℕ (ZMod p) (ℕ →₀ ZMod p)).ExteriorAlgebra ∅ = 1
  rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort]; simp

private lemma tauBasis_singleton (s : ℕ) : tauBasis p {s} = tauGen p s := by
  change (Finsupp.basisSingleOne : Module.Basis ℕ (ZMod p) (ℕ →₀ ZMod p)).ExteriorAlgebra {s} =
    ExteriorAlgebra.ι (ZMod p) (Finsupp.single s 1)
  rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort]; simp [Finsupp.basisSingleOne]

private lemma tauBasis_coord_one (S : Finset ℕ) :
    (tauBasis p).coord S (1 : DualTauAlg p) = if S = ∅ then 1 else 0 := by
  rw [← tauBasis_empty, (tauBasis p).coord_apply, (tauBasis p).repr_self, Finsupp.single_apply]

private lemma tauBasis_coord_tauGen (S : Finset ℕ) (s : ℕ) :
    (tauBasis p).coord S (tauGen p s) = if S = {s} then 1 else 0 := by
  rw [← tauBasis_singleton, (tauBasis p).coord_apply, (tauBasis p).repr_self, Finsupp.single_apply]

@[simp] private lemma extCoeff_tmul (S : Finset ℕ) (a : DualTauAlg p) (b : ExtGenAlg p ι) :
    extCoeff p ι S (a ᵍ⊗ₜ[ZMod p] b) = ((tauBasis p).coord S a) • b := by
  change (TensorProduct.lid (ZMod p) (ExtGenAlg p ι))
    ((((tauBasis p).coord S).rTensor (ExtGenAlg p ι))
      ((dualExtOf p ι).symm (dualExtOf p ι (a ⊗ₜ b)))) = _
  rw [LinearEquiv.symm_apply_apply]; simp

@[simp] private lemma extractSR_tmul (S : Finset ℕ) (R : ℕ+ →₀ ℕ) (d : DualExtMix p ι)
    (g : MvPolynomial ℕ+ (MvPolynomial ι (ZMod p))) :
    extractSR p ι S R (d ⊗ₜ[ZMod p] g) = extCoeff p ι S d ⊗ₜ[ZMod p] g.coeff R := rfl

private lemma tauBasis_mem_exteriorPower (S : Finset ℕ) :
    tauBasis p S ∈ ⋀[ZMod p]^S.card (ℕ →₀ ZMod p) := by
  let s : Set.powersetCard ℕ S.card := ⟨S, Set.powersetCard.mem_iff.mpr rfl⟩
  change (Finsupp.basisSingleOne : Module.Basis ℕ (ZMod p) (ℕ →₀ ZMod p)).ExteriorAlgebra
    (s : Finset ℕ) ∈ ⋀[ZMod p]^S.card (ℕ →₀ ZMod p)
  rw [ExteriorAlgebra.basis_eq_coe_basis]; exact Submodule.coe_mem _

private lemma tauBasis_mul_of_not_disjoint {S₁ S₂ : Finset ℕ} (h : ¬Disjoint S₁ S₂) :
    tauBasis p S₁ * tauBasis p S₂ = 0 := by
  let s : Set.powersetCard ℕ S₁.card := ⟨S₁, Set.powersetCard.mem_iff.mpr rfl⟩
  let t : Set.powersetCard ℕ S₂.card := ⟨S₂, Set.powersetCard.mem_iff.mpr rfl⟩
  exact ExteriorAlgebra.basis_mul_of_not_disjoint _ s t h

private lemma tauBasis_mul_of_disjoint {S₁ S₂ : Finset ℕ} (h : Disjoint S₁ S₂) :
    tauBasis p S₁ * tauBasis p S₂ =
      (Set.powersetCard.permOfDisjoint
        (s := ⟨S₁, Set.powersetCard.mem_iff.mpr rfl⟩)
        (t := ⟨S₂, Set.powersetCard.mem_iff.mpr rfl⟩) h).sign •
        tauBasis p (S₁ ∪ S₂) := by
  let s : Set.powersetCard ℕ S₁.card := ⟨S₁, Set.powersetCard.mem_iff.mpr rfl⟩
  let t : Set.powersetCard ℕ S₂.card := ⟨S₂, Set.powersetCard.mem_iff.mpr rfl⟩
  have hmul := ExteriorAlgebra.basis_mul_of_disjoint
    (Finsupp.basisSingleOne : Module.Basis ℕ (ZMod p) (ℕ →₀ ZMod p)) s t h
  have hdisj : (Set.powersetCard.disjUnion (s := s) (t := t) h : Finset ℕ) = S₁ ∪ S₂ := by
    ext a; simp [Set.powersetCard.disjUnion, s, t]
  change (Finsupp.basisSingleOne : Module.Basis ℕ (ZMod p) (ℕ →₀ ZMod p)).ExteriorAlgebra s *
      (Finsupp.basisSingleOne : Module.Basis ℕ (ZMod p) (ℕ →₀ ZMod p)).ExteriorAlgebra t = _
  rw [hmul, hdisj]; rfl

private lemma tauBasis_coord_mul (S S₁ S₂ : Finset ℕ) :
    (tauBasis p).coord S (tauBasis p S₁ * tauBasis p S₂) =
      if h : Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = S then
        ((Set.powersetCard.permOfDisjoint
          (s := ⟨S₁, Set.powersetCard.mem_iff.mpr rfl⟩)
          (t := ⟨S₂, Set.powersetCard.mem_iff.mpr rfl⟩) h.1).sign : ZMod p)
      else 0 := by
  by_cases h : Disjoint S₁ S₂
  · rw [tauBasis_mul_of_disjoint p h, Units.smul_def, map_zsmul, (tauBasis p).coord_apply,
      (tauBasis p).repr_self, Finsupp.single_apply]
    by_cases hu : S₁ ∪ S₂ = S
    · rw [dite_eq_left (⟨h, hu⟩ : Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = S), ite_eq_left hu.symm, zsmul_one]
    · rw [dite_eq_right (fun h' ↦ hu h'.2), ite_eq_right (Ne.symm hu), smul_zero]
  · rw [tauBasis_mul_of_not_disjoint p h, map_zero, dite_eq_right (fun h' ↦ h h'.1)]

private lemma dualExtMix_eq_sum_tauBasis (a : DualTauAlg p) (b : ExtGenAlg p ι) :
    (a ᵍ⊗ₜ[ZMod p] b : DualExtMix p ι) =
      ∑ S ∈ ((tauBasis p).repr a).support,
        ((tauBasis p).repr a S) • (tauBasis p S ᵍ⊗ₜ[ZMod p] b) := by
  conv_lhs => rw [← (tauBasis p).linearCombination_repr a, Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, GradedTensorProduct.tmul, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← TensorProduct.smul_tmul', map_smul]

private lemma permOfDisjoint_sign_card_le_one {m n : ℕ} (hmn : m + n ≤ 1)
    {s : Set.powersetCard ℕ m} {t : Set.powersetCard ℕ n} (h : Disjoint s.val t.val) :
    (Set.powersetCard.permOfDisjoint h).sign = 1 := by
  have : Subsingleton (Fin (m + n)) := ⟨fun a b ↦ Fin.ext (by omega)⟩
  rw [Subsingleton.elim (Set.powersetCard.permOfDisjoint h) 1, Equiv.Perm.sign_one]

private noncomputable def tauTruncLin (p : ℕ) (M : ℕ) :
    (ℕ →₀ ZMod p) →ₗ[ZMod p] (ℕ →₀ ZMod p) :=
  Finsupp.linearCombination (ZMod p) fun s : ℕ ↦ if s ≤ M then Finsupp.single s 1 else 0

private lemma tauTruncLin_apply_single {p : ℕ} {M s : ℕ} :
    tauTruncLin p M (Finsupp.single s 1) = if s ≤ M then Finsupp.single s 1 else 0 := by
  simp [tauTruncLin]

private noncomputable def tauTruncAlgHom (p : ℕ) (M : ℕ) : DualTauAlg p →ₐ[ZMod p] DualTauAlg p :=
  ExteriorAlgebra.map (tauTruncLin p M)

private lemma tauTruncAlgHom_tauGen (p : ℕ) (M s : ℕ) :
    tauTruncAlgHom p M (tauGen p s) = if s ≤ M then tauGen p s else 0 := by
  rw [tauTruncAlgHom, tauGen, ExteriorAlgebra.map_apply_ι, tauTruncLin_apply_single]
  split_ifs <;> simp

private lemma tauTruncAlgHom_tauBasis (p : ℕ) (M : ℕ) (S : Finset ℕ) :
    tauTruncAlgHom p M (tauBasis p S) = if ∀ s ∈ S, s ≤ M then tauBasis p S else 0 := by
  change ExteriorAlgebra.map (tauTruncLin p M)
    ((Finsupp.basisSingleOne : Module.Basis ℕ (ZMod p) (ℕ →₀ ZMod p)).ExteriorAlgebra S) = _
  rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort, map_list_prod]
  simp only [List.map_map]
  by_cases hS : ∀ s ∈ S, s ≤ M
  · rw [ite_eq_left hS]
    have heq : (S.sort.map ((ExteriorAlgebra.map (tauTruncLin p M)) ∘
        (ExteriorAlgebra.ι (ZMod p)) ∘ (Finsupp.basisSingleOne : ℕ → ℕ →₀ ZMod p))) =
        (S.sort.map ((ExteriorAlgebra.ι (ZMod p)) ∘
          (Finsupp.basisSingleOne : ℕ → ℕ →₀ ZMod p))) := by
      refine List.map_congr_left fun s hs ↦ ?_
      rw [Finset.mem_sort] at hs
      simp only [Function.comp_apply, Finsupp.coe_basisSingleOne, ExteriorAlgebra.map_apply_ι,
        tauTruncLin_apply_single, ite_eq_left (hS s hs)]
    rw [heq, ← List.map_map, ← Module.Basis.exteriorAlgebra_eq_prod_map_sort]; rfl
  · rw [ite_eq_right hS]; push Not at hS; rcases hS with ⟨s₀, hs₀, hs₀M⟩
    refine List.prod_eq_zero (List.mem_map.mpr ⟨s₀, (Finset.mem_sort _).mpr hs₀, ?_⟩)
    simp [Finsupp.basisSingleOne, tauTruncLin_apply_single, hs₀M]

private noncomputable def dualExtTruncLin (p : ℕ) (ι : Type*) (M : ℕ) :
    DualExtMix p ι →ₗ[ZMod p] DualExtMix p ι :=
  (dualExtOf p ι).toLinearMap ∘ₗ
    ((tauTruncAlgHom p M).toLinearMap.rTensor (ExtGenAlg p ι)) ∘ₗ
    (dualExtOf p ι).symm.toLinearMap

private lemma dualExtTruncLin_tmul (p : ℕ) (ι : Type*) (M : ℕ) (a : DualTauAlg p)
    (b : ExtGenAlg p ι) :
    dualExtTruncLin p ι M (a ᵍ⊗ₜ[ZMod p] b) = tauTruncAlgHom p M a ᵍ⊗ₜ[ZMod p] b := by
  change (dualExtOf p ι) (((tauTruncAlgHom p M).toLinearMap.rTensor (ExtGenAlg p ι))
      ((dualExtOf p ι).symm (dualExtOf p ι (a ⊗ₜ b)))) = _
  rw [LinearEquiv.symm_apply_apply]; rfl

private noncomputable def dualExtTruncAlgHom (p : ℕ) (ι : Type*) (M : ℕ) :
    DualExtMix p ι →ₐ[ZMod p] DualExtMix p ι where
  toFun := dualExtTruncLin p ι M
  map_one' := by
    change dualExtTruncLin p ι M (1 ᵍ⊗ₜ[ZMod p] 1) = 1
    rw [dualExtTruncLin_tmul, map_one]; rfl
  map_zero' := (dualExtTruncLin p ι M).map_zero
  map_add' := (dualExtTruncLin p ι M).map_add
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
    have h1 : dualExtTruncLin p ι M 1 = 1 := by
      change dualExtTruncLin p ι M (1 ᵍ⊗ₜ[ZMod p] 1) = 1; rw [dualExtTruncLin_tmul, map_one]; rfl
    rw [h1, ← Algebra.algebraMap_eq_smul_one]
  map_mul' x y := by
    classical
    have hbase : ∀ (S₁ S₂ : Finset ℕ) (b₁ b₂ : ExtGenAlg p ι),
        dualExtTruncLin p ι M ((tauBasis p S₁ ᵍ⊗ₜ[ZMod p] b₁) * (tauBasis p S₂ ᵍ⊗ₜ[ZMod p] b₂)) =
          (tauTruncAlgHom p M (tauBasis p S₁) ᵍ⊗ₜ[ZMod p] b₁) *
            (tauTruncAlgHom p M (tauBasis p S₂) ᵍ⊗ₜ[ZMod p] b₂) := by
      intro S₁ S₂ b₁ b₂
      rw [← DirectSum.sum_support_decompose (fun j : ℕ ↦ ⋀[ZMod p]^j (ι →₀ ZMod p)) b₁]
      simp only [GradedTensorProduct.tmul, TensorProduct.tmul_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let b₁j : ⋀[ZMod p]^j (ι →₀ ZMod p) :=
        DirectSum.decompose (fun i : ℕ ↦ ⋀[ZMod p]^i (ι →₀ ZMod p)) b₁ j
      let a₂s : ⋀[ZMod p]^S₂.card (ℕ →₀ ZMod p) :=
        ⟨tauBasis p S₂, tauBasis_mem_exteriorPower p S₂⟩
      change dualExtTruncLin p ι M ((tauBasis p S₁ ᵍ⊗ₜ[ZMod p] (b₁j : ExtGenAlg p ι)) *
          ((a₂s : DualTauAlg p) ᵍ⊗ₜ[ZMod p] b₂)) =
        (tauTruncAlgHom p M (tauBasis p S₁) ᵍ⊗ₜ[ZMod p] (b₁j : ExtGenAlg p ι)) *
          (tauTruncAlgHom p M (a₂s : DualTauAlg p) ᵍ⊗ₜ[ZMod p] b₂)
      rw [GradedTensorProduct.tmul_coe_mul_coe_tmul, Units.smul_def, map_zsmul,
        dualExtTruncLin_tmul, map_mul (tauTruncAlgHom p M)]
      by_cases hS₂ : ∀ s ∈ S₂, s ≤ M
      · have ha₂ : tauTruncAlgHom p M (a₂s : DualTauAlg p) = (a₂s : DualTauAlg p) := by
          change tauTruncAlgHom p M (tauBasis p S₂) = tauBasis p S₂
          rw [tauTruncAlgHom_tauBasis, ite_eq_left hS₂]
        have ha₂' : tauTruncAlgHom p M (tauBasis p S₂) = tauBasis p S₂ := ha₂
        conv_rhs => rw [ha₂, GradedTensorProduct.tmul_coe_mul_coe_tmul, Units.smul_def]
        rw [ha₂']
      · have hzero : tauTruncAlgHom p M (a₂s : DualTauAlg p) = 0 := by
          change tauTruncAlgHom p M (tauBasis p S₂) = 0
          rw [tauTruncAlgHom_tauBasis, ite_eq_right hS₂]
        rw [hzero]; simp [GradedTensorProduct.tmul, TensorProduct.zero_tmul]
    change (dualExtTruncLin p ι M ∘ₗ LinearMap.mul (ZMod p) (DualExtMix p ι) x) y =
      (LinearMap.mul (ZMod p) (DualExtMix p ι) (dualExtTruncLin p ι M x) ∘ₗ
        dualExtTruncLin p ι M) y
    refine LinearMap.congr_fun ?_ y
    apply GradedTensorProduct.hom_ext
    refine TensorProduct.ext (LinearMap.ext fun a₂ ↦ LinearMap.ext fun b₂ ↦ ?_)
    change ((dualExtTruncLin p ι M) ∘ₗ
        (LinearMap.mul (ZMod p) (DualExtMix p ι)).flip (a₂ ᵍ⊗ₜ[ZMod p] b₂)) x =
      ((LinearMap.mul (ZMod p) (DualExtMix p ι)).flip
        (tauTruncAlgHom p M a₂ ᵍ⊗ₜ[ZMod p] b₂) ∘ₗ dualExtTruncLin p ι M) x
    refine LinearMap.congr_fun ?_ x
    apply GradedTensorProduct.hom_ext
    refine TensorProduct.ext (LinearMap.ext fun a₁ ↦ LinearMap.ext fun b₁ ↦ ?_)
    change dualExtTruncLin p ι M ((a₁ ᵍ⊗ₜ[ZMod p] b₁) * (a₂ ᵍ⊗ₜ[ZMod p] b₂)) =
      (tauTruncAlgHom p M a₁ ᵍ⊗ₜ[ZMod p] b₁) * (tauTruncAlgHom p M a₂ ᵍ⊗ₜ[ZMod p] b₂)
    have htrunc : ∀ (a : DualTauAlg p) (b : ExtGenAlg p ι),
        (tauTruncAlgHom p M a ᵍ⊗ₜ[ZMod p] b : DualExtMix p ι) =
          ∑ S ∈ ((tauBasis p).repr a).support,
            ((tauBasis p).repr a S) • (tauTruncAlgHom p M (tauBasis p S) ᵍ⊗ₜ[ZMod p] b) := by
      intro a b
      conv_lhs => rw [← (tauBasis p).linearCombination_repr a, Finsupp.linearCombination_apply]
      simp only [Finsupp.sum, map_sum, map_smul, GradedTensorProduct.tmul, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← TensorProduct.smul_tmul', map_smul]
    rw [dualExtMix_eq_sum_tauBasis p a₁ b₁, dualExtMix_eq_sum_tauBasis p a₂ b₂,
      htrunc a₁ b₁, htrunc a₂ b₂]
    simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc, mul_smul_comm,
      map_sum, map_smul]
    refine Finset.sum_congr rfl fun S₁ _ ↦ Finset.sum_congr rfl fun S₂ _ ↦ ?_
    rw [hbase S₂ S₁ b₁ b₂]

@[simp] private lemma dualExtTruncAlgHom_tmul (p : ℕ) (ι : Type*) (M : ℕ)
    (a : DualTauAlg p) (b : ExtGenAlg p ι) :
    dualExtTruncAlgHom p ι M (a ᵍ⊗ₜ[ZMod p] b) = tauTruncAlgHom p M a ᵍ⊗ₜ[ZMod p] b :=
  dualExtTruncLin_tmul p ι M a b

private noncomputable def polyTruncProjExt (p : ℕ) (ι : Type*) (N : ℕ) :
    MvPolynomial ℕ+ (MvPolynomial ι (ZMod p)) →ₐ[ZMod p]
      MvPolynomial ℕ+ (MvPolynomial ι (ZMod p)) :=
  (MvPolynomial.aeval (R := MvPolynomial ι (ZMod p))
    fun j : ℕ+ ↦ if (j : ℕ) ≤ N then MvPolynomial.X j else 0).restrictScalars (ZMod p)

private lemma polyTruncProjExt_C {p : ℕ} {ι : Type*} (N : ℕ) (g : MvPolynomial ι (ZMod p)) :
    polyTruncProjExt p ι N (MvPolynomial.C g) = MvPolynomial.C g := by
  change MvPolynomial.aeval _ (algebraMap (MvPolynomial ι (ZMod p)) _ g) = MvPolynomial.C g
  rw [AlgHom.commutes, MvPolynomial.algebraMap_eq]

private lemma polyTruncProjExt_totalMilnorPolyTrunc {p : ℕ} {ι : Type*} {N₁ N₂ : ℕ}
    (hN : N₁ ≤ N₂) (f : MvPolynomial ι (ZMod p)) :
    polyTruncProjExt p ι N₁ (totalMilnorPolyTrunc p N₂ f) = totalMilnorPolyTrunc p N₁ f := by
  change ((polyTruncProjExt p ι N₁).comp (totalMilnorPolyTrunc p N₂)) f = _
  refine AlgHom.congr_fun ?_ f
  apply MvPolynomial.algHom_ext; intro k
  simp only [AlgHom.comp_apply, totalMilnorPolyTrunc_X, map_add, map_sum, map_mul,
    polyTruncProjExt_C]
  congr 1
  rw [← Finset.sum_subset (Finset.range_mono hN) fun i _ hiN ↦ ?_]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : i + 1 ≤ N₁ := Finset.mem_range.mp hi
    simp [polyTruncProjExt, hle]
  · have hnot : ¬ (i + 1 ≤ N₁) := fun h ↦ hiN (Finset.mem_range.mpr h)
    simp [polyTruncProjExt, hnot]

private noncomputable def coactTruncProj (p : ℕ) (ι : Type*) (M N : ℕ) :
    CoactTarget p ι →ₐ[ZMod p] CoactTarget p ι :=
  Algebra.TensorProduct.map (dualExtTruncAlgHom p ι M) (polyTruncProjExt p ι N)

private lemma coactTruncProj_milnorCoactTrunc {p : ℕ} {ι : Type*} {M₁ M₂ N₁ N₂ : ℕ}
    (hM : M₁ ≤ M₂) (hN : N₁ ≤ N₂) (u : PolynomialExteriorAlgebra p ι) :
    coactTruncProj p ι M₁ N₁ (milnorCoactTrunc p ι M₂ N₂ u) =
      milnorCoactTrunc p ι M₁ N₁ u := by
  change ((coactTruncProj p ι M₁ N₁).comp (milnorCoactTrunc p ι M₂ N₂)) u = _
  refine AlgHom.congr_fun ?_ u
  apply Algebra.TensorProduct.ext
  · rw [AlgHom.comp_assoc, milnorCoactTrunc, milnorCoactTrunc,
      Algebra.TensorProduct.lift_comp_includeLeft, Algebra.TensorProduct.lift_comp_includeLeft]
    apply ExteriorAlgebra.hom_ext
    apply Finsupp.lhom_ext; intro k r
    simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      ExteriorAlgebra.lift_ι_apply, milnorExtLiftLinear, LinearMap.coe_mk, AddHom.coe_mk,
      map_add, map_sum]
    congr 1
    · simp only [coactTruncProj, Algebra.TensorProduct.map_tmul, dualExtRight,
        dualExtTruncAlgHom_tmul, map_one]
    · rw [← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hM 1)) fun s _ hs ↦ ?_]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hle : s ≤ M₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        simp only [coactTruncProj, Algebra.TensorProduct.map_tmul, dualExtLeft,
          dualExtTruncAlgHom_tmul, tauTruncAlgHom_tauGen, hle, ite_true, polyTruncProjExt_C]
      · have hnot : ¬ (s ≤ M₁) := fun h ↦ hs (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
        simp only [coactTruncProj, Algebra.TensorProduct.map_tmul, dualExtLeft,
          dualExtTruncAlgHom_tmul, tauTruncAlgHom_tauGen, hnot, ite_false,
          GradedTensorProduct.tmul, TensorProduct.zero_tmul, map_zero]
  · apply MvPolynomial.algHom_ext; intro k
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, milnorCoactTrunc, Algebra.TensorProduct.lift_tmul,
      map_one, one_mul, coactTruncProj, Algebra.TensorProduct.map_tmul,
      polyTruncProjExt_totalMilnorPolyTrunc hN]

private lemma extCoeff_dualExtTruncAlgHom {p : ℕ} {ι : Type*} {M : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s ≤ M) (d : DualExtMix p ι) :
    extCoeff p ι S (dualExtTruncAlgHom p ι M d) = extCoeff p ι S d := by
  change (extCoeff p ι S ∘ₗ (dualExtTruncAlgHom p ι M).toLinearMap) d = extCoeff p ι S d
  refine LinearMap.congr_fun ?_ d
  apply GradedTensorProduct.hom_ext
  refine TensorProduct.ext (LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_)
  change extCoeff p ι S (dualExtTruncLin p ι M (a ᵍ⊗ₜ[ZMod p] b)) =
    extCoeff p ι S (a ᵍ⊗ₜ[ZMod p] b)
  rw [dualExtTruncLin_tmul, extCoeff_tmul, extCoeff_tmul, ← (tauBasis p).linearCombination_repr a,
    Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, map_sum, map_smul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
  rw [tauTruncAlgHom_tauBasis]
  by_cases hS₁ : ∀ s ∈ S₁, s ≤ M
  · rw [ite_eq_left hS₁]
  · rw [ite_eq_right hS₁, map_zero, smul_zero, zero_smul, (tauBasis p).coord_apply,
      (tauBasis p).repr_self, Finsupp.single_apply, ite_eq_right, smul_zero, zero_smul]
    rintro rfl; exact hS₁ hS

private lemma extractSR_coactTruncProj {p : ℕ} {ι : Type*} {M N : ℕ} {S : Finset ℕ} {R : ℕ+ →₀ ℕ}
    (hS : ∀ s ∈ S, s ≤ M) (hR : ∀ i ∈ R.support, (i : ℕ) ≤ N) (z : CoactTarget p ι) :
    extractSR p ι S R (coactTruncProj p ι M N z) = extractSR p ι S R z := by
  induction z using TensorProduct.inductionOn with
  | tmul d g =>
    simp only [coactTruncProj, Algebra.TensorProduct.map_tmul, extractSR_tmul,
      extCoeff_dualExtTruncAlgHom hS]
    congr 1
    induction g using MvPolynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ =>
      simp only [← MvPolynomial.lcoeff_apply, map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
    | monomial s a =>
      conv_lhs =>
        rw [MvPolynomial.monomial_eq, map_mul, polyTruncProjExt_C, Finsupp.prod, map_prod]
      by_cases hs : ∀ j ∈ s.support, (j : ℕ) ≤ N
      · have hprod : ∏ j ∈ s.support, polyTruncProjExt p ι N (MvPolynomial.X j ^ s j) =
            MvPolynomial.monomial s (1 : MvPolynomial ι (ZMod p)) := by
          rw [← MvPolynomial.prod_X_pow_eq_monomial]
          exact Finset.prod_congr rfl fun j hj ↦ by simp [polyTruncProjExt, hs j hj]
        rw [hprod, ← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
          MvPolynomial.coeff_monomial]
      · push Not at hs; rcases hs with ⟨j, hj, hjN⟩
        have hj_pos : 0 < s j := (Finsupp.mem_support_iff.mp hj).bot_lt
        have hterm0 : polyTruncProjExt p ι N (MvPolynomial.X j ^ s j) = 0 := by
          simp [polyTruncProjExt, hjN, zero_pow hj_pos.ne']
        rw [Finset.prod_eq_zero hj hterm0, mul_zero, ← MvPolynomial.lcoeff_apply, map_zero,
          MvPolynomial.coeff_monomial]
        symm; rw [ite_eq_right_iff]; rintro rfl; exact False.elim (not_le_of_gt hjN (hR j hj))
  | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private lemma milnorOp_eq_extractSR_milnorCoactTrunc {S : Finset ℕ} {R : ℕ+ →₀ ℕ} {M N : ℕ}
    (hS : ∀ s ∈ S, s ≤ M) (hR : ∀ i ∈ R.support, (i : ℕ) ≤ N)
    (u : PolynomialExteriorAlgebra p ι) :
    milnorOp p S R u = extractSR p ι S R (milnorCoactTrunc p ι M N u) := by
  set M₀ := S.sup id
  set N₀ := R.support.sup PNat.val
  have hM₀ : ∀ s ∈ S, s ≤ M₀ := fun s hs ↦ Finset.le_sup (f := id) hs
  have hN₀ : ∀ i ∈ R.support, (i : ℕ) ≤ N₀ := fun i hi ↦ Finset.le_sup hi
  rw [milnorOp_def_priv, ← coactTruncProj_milnorCoactTrunc (le_max_left M₀ M) (le_max_left N₀ N) u,
    extractSR_coactTruncProj hM₀ hN₀,
    ← coactTruncProj_milnorCoactTrunc (le_max_right M₀ M) (le_max_right N₀ N) u,
    extractSR_coactTruncProj hS hR]

/-- Evaluation of $\mathrm{St}^{S, R}$ on `1`. -/
theorem milnorOp_one (S : Finset ℕ) (R : ℕ+ →₀ ℕ) :
    milnorOp p (ι := ι) S R 1 = if S = ∅ ∧ R = 0 then 1 else 0 := by
  rw [milnorOp_def_priv, map_one]
  change extractSR p ι S R ((1 ᵍ⊗ₜ[ZMod p] 1) ⊗ₜ[ZMod p] 1) = _
  rw [extractSR_tmul, extCoeff_tmul, tauBasis_coord_one, MvPolynomial.coeff_one]
  by_cases hS : S = ∅ <;> by_cases hR : R = 0
  · subst hS hR; simp [Algebra.TensorProduct.one_def]
  · simp [hS, hR]
  · simp [hS, hR]
  · simp [hS, hR]

/-- On pure polynomials $1 \otimes f$, $\mathrm{St}^{\emptyset, R}$ agrees with
`AlgebraicTopology.milnorPolyOp`. -/
theorem milnorOp_includeRight (R : ℕ+ →₀ ℕ) (f : MvPolynomial ι (ZMod p)) :
    milnorOp p ∅ R (Algebra.TensorProduct.includeRight f) =
      Algebra.TensorProduct.includeRight (milnorPolyOp p R f) := by
  have h1 : (1 : DualExtMix p ι) = 1 ᵍ⊗ₜ[ZMod p] 1 := rfl
  rw [milnorOp_def_priv, milnorCoactTrunc, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.comp_apply,
    Algebra.TensorProduct.includeRight_apply, h1, extractSR_tmul, extCoeff_tmul,
    tauBasis_coord_one, ite_eq_left rfl, one_smul, milnorPolyOp_def]
  rfl

/-- For nonempty $S$, $\mathrm{St}^{S, R}$ vanishes on every pure polynomial $1 \otimes f$. -/
theorem milnorOp_includeRight_of_ne_empty {S : Finset ℕ} (hS : S ≠ ∅) (R : ℕ+ →₀ ℕ)
    (f : MvPolynomial ι (ZMod p)) :
    milnorOp p S R (Algebra.TensorProduct.includeRight f) = 0 := by
  have h1 : (1 : DualExtMix p ι) = 1 ᵍ⊗ₜ[ZMod p] 1 := rfl
  rw [milnorOp_def_priv, milnorCoactTrunc, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.comp_apply,
    Algebra.TensorProduct.includeRight_apply, h1, extractSR_tmul, extCoeff_tmul,
    tauBasis_coord_one, ite_eq_right hS, zero_smul, TensorProduct.zero_tmul]

/-- Degree-$0$ operation $\mathrm{St}^{\emptyset, 0}$ fixes exterior generators $x_k$. -/
theorem milnorOp_empty_zero_extGen (k : ι) :
    milnorOp p ∅ 0 (extGen p k) = extGen p k := by
  rw [extGen_def, milnorOp_def_priv]
  change extractSR p ι ∅ 0 (milnorCoactTrunc p ι 0 0
    (ExteriorAlgebra.ι (ZMod p) (Finsupp.single k 1) ⊗ₜ[ZMod p] 1)) = _
  rw [milnorCoactTrunc, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
    ExteriorAlgebra.lift_ι_apply]
  dsimp only [milnorExtLiftLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.range_one, Finset.sum_singleton, map_add, extractSR_tmul, extractSR_tmul]
  simp only [dualExtRight, dualExtLeft, extCoeff_tmul, tauBasis_coord_one, ite_true, one_smul,
    tauBasis_coord_tauGen, (Finset.singleton_nonempty 0).ne_empty.symm, ite_false, zero_smul,
    TensorProduct.zero_tmul, add_zero, MvPolynomial.coeff_one, ite_true]

/-- Operation $\mathrm{St}^{\{s\}, 0}$ sends exterior generator $x_k$ to $y_k^{p^s}$. -/
@[simp] theorem milnorOp_singleton_zero_extGen (s : ℕ) (k : ι) :
    milnorOp p {s} 0 (extGen p k) = polyGen p k ^ (p ^ s) := by
  rw [extGen_def]
  have hM : ∀ t ∈ ({s} : Finset ℕ), t ≤ s := fun t ht ↦ by rw [Finset.mem_singleton.mp ht]
  rw [milnorOp_eq_extractSR_milnorCoactTrunc p hM (N := 0) (by simp), milnorCoactTrunc,
    Algebra.TensorProduct.lift_tmul, map_one, mul_one, ExteriorAlgebra.lift_ι_apply]
  dsimp only [milnorExtLiftLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_add, extractSR_tmul, dualExtRight, extCoeff_tmul, tauBasis_coord_one,
    ite_eq_right (Finset.singleton_nonempty s).ne_empty, zero_smul, TensorProduct.zero_tmul,
    zero_add, map_sum, Finset.sum_eq_single s]
  · rw [extractSR_tmul, dualExtLeft, extCoeff_tmul, tauBasis_coord_tauGen, ite_eq_left rfl,
      one_smul, MvPolynomial.coeff_C, ite_eq_left rfl, Finsupp.linearCombination_single, one_smul,
      ← includeRight_X_eq_polyGen, ← map_pow, Algebra.TensorProduct.includeRight_apply]
  · intro t _ hts
    rw [extractSR_tmul, dualExtLeft, extCoeff_tmul, tauBasis_coord_tauGen, ite_eq_right,
      zero_smul, TensorProduct.zero_tmul]
    intro heq; exact hts (Finset.singleton_injective heq).symm
  · intro hs; exact False.elim (hs (Finset.mem_range.mpr (Nat.lt_succ_self s)))

/-- Vanishing of $\mathrm{St}^{S, R}(x_k)$ outside $(S, R) = (\emptyset, 0)$ and
$(\{s\}, 0)$. -/
theorem milnorOp_extGen_of_ne {S : Finset ℕ} {R : ℕ+ →₀ ℕ} (h0 : ¬ (S = ∅ ∧ R = 0))
    (h1 : ∀ s : ℕ, ¬ (S = {s} ∧ R = 0)) (k : ι) :
    milnorOp p S R (extGen p k) = 0 := by
  rw [extGen_def, milnorOp_def_priv, milnorCoactTrunc, Algebra.TensorProduct.lift_tmul, map_one,
    mul_one, ExteriorAlgebra.lift_ι_apply]
  dsimp only [milnorExtLiftLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_add, map_sum, extractSR_tmul, dualExtRight, extCoeff_tmul, tauBasis_coord_one,
    MvPolynomial.coeff_one]
  have hterm1 : (if S = ∅ then (1 : ZMod p) else 0) •
        (ExteriorAlgebra.ι (ZMod p) (Finsupp.single k (1 : ZMod p)) ⊗ₜ[ZMod p]
          (if R = (0 : ℕ+ →₀ ℕ) then (1 : MvPolynomial ι (ZMod p)) else 0)) = 0 := by
    by_cases hS : S = ∅
    · have hR : R ≠ 0 := fun hR0 ↦ h0 ⟨hS, hR0⟩
      rw [ite_eq_right hR, TensorProduct.tmul_zero, smul_zero]
    · rw [ite_eq_right hS, zero_smul]
  rw [← TensorProduct.smul_tmul', hterm1, zero_add]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [extractSR_tmul, dualExtLeft, extCoeff_tmul, tauBasis_coord_tauGen, MvPolynomial.coeff_C]
  by_cases hS : S = {s}
  · have hR : R ≠ 0 := fun hR0 ↦ h1 s ⟨hS, hR0⟩
    rw [ite_eq_right hR, TensorProduct.tmul_zero]
  · rw [ite_eq_right hS, zero_smul, TensorProduct.zero_tmul]

/-- Degree-$0$ operation $\mathrm{St}^{\emptyset, 0}$ fixes polynomial generators $y_k$. -/
theorem milnorOp_empty_zero_polyGen (k : ι) :
    milnorOp p ∅ 0 (polyGen p k) = polyGen p k := by
  rw [← includeRight_X_eq_polyGen, milnorOp_includeRight, milnorPolyOp_zero_X]

/-- Elementary operation $\mathrm{St}^{\emptyset, \Delta_i}$ sends $y_k$ to $y_k^{p^i}$. -/
@[simp] theorem milnorOp_empty_single_polyGen (i : ℕ+) (k : ι) :
    milnorOp p ∅ (Finsupp.single i 1) (polyGen p k) = polyGen p k ^ (p ^ (i : ℕ)) := by
  rw [← includeRight_X_eq_polyGen, milnorOp_includeRight, milnorPolyOp_single_X, map_pow,
    includeRight_X_eq_polyGen]

/-- Vanishing of $\mathrm{St}^{S, R}(y_k)$ outside $(\emptyset, 0)$ and $(\emptyset, \Delta_i)$. -/
theorem milnorOp_polyGen_of_ne {S : Finset ℕ} {R : ℕ+ →₀ ℕ} (h0 : ¬ (S = ∅ ∧ R = 0))
    (h1 : ∀ i : ℕ+, ¬ (S = ∅ ∧ R = Finsupp.single i 1)) (k : ι) :
    milnorOp p S R (polyGen p k) = 0 := by
  rw [← includeRight_X_eq_polyGen]
  by_cases hS : S = ∅
  · subst hS
    rw [milnorOp_includeRight,
      milnorPolyOp_X_of_ne p (fun hR ↦ h0 ⟨rfl, hR⟩) (fun i hi ↦ h1 i ⟨rfl, hi⟩), map_zero]
  · exact milnorOp_includeRight_of_ne_empty p hS R _

private noncomputable def coactExtSubmodule (p : ℕ) (ι : Type*) (k : ℕ) :
    Submodule (ZMod p) (CoactTarget p ι) :=
  Submodule.span (ZMod p)
    { z | ∃ (S₁ : Finset ℕ) (b : ExtGenAlg p ι) (g : MvPolynomial ℕ+ (MvPolynomial ι (ZMod p))),
      S₁.card ≤ k ∧ b ∈ ⋀[ZMod p]^(k - S₁.card) (ι →₀ ZMod p) ∧
        z = (tauBasis p S₁ ᵍ⊗ₜ[ZMod p] b) ⊗ₜ[ZMod p] g }

private lemma one_mem_coactExtSubmodule :
    (1 : CoactTarget p ι) ∈ coactExtSubmodule p ι 0 := by
  refine Submodule.subset_span ⟨∅, 1, 1, by simp, ?_, ?_⟩
  · change (1 : ExtGenAlg p ι) ∈ (LinearMap.range (ExteriorAlgebra.ι (ZMod p))) ^ 0
    rw [pow_zero]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  · change (1 ᵍ⊗ₜ[ZMod p] 1) ⊗ₜ[ZMod p] 1 = _; rw [tauBasis_empty]

private lemma dualExt_zsmul_tmul {p : ℕ} {ι : Type*} (c : ℤ) (a : DualTauAlg p)
    (b : ExtGenAlg p ι) :
    ((c • a) ᵍ⊗ₜ[ZMod p] b : DualExtMix p ι) = c • (a ᵍ⊗ₜ[ZMod p] b) := by
  change (GradedTensorProduct.of (ZMod p) _ _) ((c • a) ⊗ₜ[ZMod p] b) =
    c • (GradedTensorProduct.of (ZMod p) _ _) (a ⊗ₜ[ZMod p] b)
  rw [← TensorProduct.smul_tmul', map_zsmul]

private lemma iota_mem_exteriorPower_one (p : ℕ) {ι : Type*} (v : ι →₀ ZMod p) :
    ExteriorAlgebra.ι (ZMod p) v ∈ ⋀[ZMod p]^1 (ι →₀ ZMod p) := by
  change ExteriorAlgebra.ι (ZMod p) v ∈ (LinearMap.range (ExteriorAlgebra.ι (ZMod p))) ^ 1
  rw [Submodule.pow_one]
  exact LinearMap.mem_range_self _ v

private lemma mul_mem_coactExtSubmodule {k₁ k₂ : ℕ} {z₁ z₂ : CoactTarget p ι}
    (hz₁ : z₁ ∈ coactExtSubmodule p ι k₁) (hz₂ : z₂ ∈ coactExtSubmodule p ι k₂) :
    z₁ * z₂ ∈ coactExtSubmodule p ι (k₁ + k₂) := by
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
    (fun x y _ _ ihx ihy ↦ by rw [add_mul]; exact add_mem ihx ihy)
    (fun c x _ ihx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ihx) hz₁
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
    (fun y₁ y₂ _ _ ihy₁ ihy₂ ↦ by rw [mul_add]; exact add_mem ihy₁ ihy₂)
    (fun c y _ ihy ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ihy) hz₂
  rcases hx with ⟨S₁, b₁, g₁, hS₁, hb₁, rfl⟩; rcases hy with ⟨S₂, b₂, g₂, hS₂, hb₂, rfl⟩
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  let b₁' : ⋀[ZMod p]^(k₁ - S₁.card) (ι →₀ ZMod p) := ⟨b₁, hb₁⟩
  let a₂' : ⋀[ZMod p]^S₂.card (ℕ →₀ ZMod p) := ⟨tauBasis p S₂, tauBasis_mem_exteriorPower p S₂⟩
  change ((tauBasis p S₁ ᵍ⊗ₜ[ZMod p] (b₁' : ExtGenAlg p ι)) *
      ((a₂' : DualTauAlg p) ᵍ⊗ₜ[ZMod p] b₂)) ⊗ₜ[ZMod p] (g₁ * g₂) ∈ _
  rw [GradedTensorProduct.tmul_coe_mul_coe_tmul, Units.smul_def, ← TensorProduct.smul_tmul',
    ← Int.cast_smul_eq_zsmul (ZMod p)]
  refine Submodule.smul_mem _ _ ?_
  by_cases hdisj : Disjoint S₁ S₂
  · rw [tauBasis_mul_of_disjoint p hdisj, Units.smul_def, dualExt_zsmul_tmul,
      ← TensorProduct.smul_tmul', ← Int.cast_smul_eq_zsmul (ZMod p)]
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨S₁ ∪ S₂, b₁ * b₂, g₁ * g₂, ?_, ?_, rfl⟩
    · rw [Finset.card_union_of_disjoint hdisj]; omega
    · have hpow : (k₁ + k₂) - (S₁ ∪ S₂).card = (k₁ - S₁.card) + (k₂ - S₂.card) := by
        rw [Finset.card_union_of_disjoint hdisj]; omega
      rw [hpow]
      change b₁ * b₂ ∈ (LinearMap.range (ExteriorAlgebra.ι (ZMod p))) ^
        ((k₁ - S₁.card) + (k₂ - S₂.card))
      rw [pow_add]; exact Submodule.mul_mem_mul hb₁ hb₂
  · rw [tauBasis_mul_of_not_disjoint p hdisj]
    simp [GradedTensorProduct.tmul, TensorProduct.zero_tmul]

private lemma milnorCoactTrunc_mem_coactExtSubmodule {k : ℕ} (M N : ℕ)
    {a : ExtGenAlg p ι} (ha : a ∈ ⋀[ZMod p]^k (ι →₀ ZMod p)) (f : MvPolynomial ι (ZMod p)) :
    milnorCoactTrunc p ι M N (a ⊗ₜ[ZMod p] f) ∈ coactExtSubmodule p ι k := by
  have hsplit : a ⊗ₜ[ZMod p] f =
      (a ⊗ₜ[ZMod p] (1 : MvPolynomial ι (ZMod p))) * ((1 : ExtGenAlg p ι) ⊗ₜ[ZMod p] f) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [hsplit, map_mul]
  have hpoly : milnorCoactTrunc p ι M N ((1 : ExtGenAlg p ι) ⊗ₜ[ZMod p] f) ∈
      coactExtSubmodule p ι 0 := by
    rw [milnorCoactTrunc, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
      AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply]
    refine Submodule.subset_span ⟨∅, 1, totalMilnorPolyTrunc p N f, by simp, ?_, ?_⟩
    · change (1 : ExtGenAlg p ι) ∈ (LinearMap.range (ExteriorAlgebra.ι (ZMod p))) ^ 0
      rw [pow_zero]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩
    · change (1 ᵍ⊗ₜ[ZMod p] 1) ⊗ₜ[ZMod p] _ = _; rw [tauBasis_empty]
  suffices ha_mem : ∀ k' (a' : ExtGenAlg p ι), a' ∈ ⋀[ZMod p]^k' (ι →₀ ZMod p) →
      milnorCoactTrunc p ι M N (a' ⊗ₜ[ZMod p] (1 : MvPolynomial ι (ZMod p))) ∈
        coactExtSubmodule p ι k' by
    simpa only [add_zero] using mul_mem_coactExtSubmodule p (ha_mem k a ha) hpoly
  intro k'
  induction k' with
  | zero =>
    intro a' ha'
    change a' ∈ (LinearMap.range (ExteriorAlgebra.ι (ZMod p))) ^ 0 at ha'
    rw [pow_zero, Submodule.mem_one] at ha'; rcases ha' with ⟨r, rfl⟩
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', map_smul,
      ← Algebra.TensorProduct.one_def, map_one]
    exact Submodule.smul_mem _ r (one_mem_coactExtSubmodule p)
  | succ k' ih =>
    intro a' ha'
    change a' ∈ (LinearMap.range (ExteriorAlgebra.ι (ZMod p))) ^ (k' + 1) at ha'
    rw [pow_succ'] at ha'
    refine Submodule.mul_induction_on ha' (fun x hx y hy ↦ ?_) (fun x y ihx ihy ↦ ?_)
    · have hm : (x * y) ⊗ₜ[ZMod p] (1 : MvPolynomial ι (ZMod p)) =
          (x ⊗ₜ[ZMod p] 1) * (y ⊗ₜ[ZMod p] 1) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hm, map_mul, add_comm k' 1]
      refine mul_mem_coactExtSubmodule p ?_ (ih y hy)
      rcases hx with ⟨v, rfl⟩
      rw [milnorCoactTrunc, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
        ExteriorAlgebra.lift_ι_apply]
      dsimp only [milnorExtLiftLinear, LinearMap.coe_mk, AddHom.coe_mk]
      refine add_mem ?_ (Submodule.sum_mem _ fun s _ ↦ ?_)
      · refine Submodule.subset_span ⟨∅, ExteriorAlgebra.ι (ZMod p) v, 1, by simp, ?_, ?_⟩
        · simp only [Finset.card_empty, Nat.sub_zero]; exact iota_mem_exteriorPower_one p v
        · rw [tauBasis_empty]; rfl
      · refine Submodule.subset_span ⟨{s}, 1,
          MvPolynomial.C
            (Finsupp.linearCombination (ZMod p) (fun k ↦ MvPolynomial.X k ^ (p ^ s)) v),
          by simp, ?_, ?_⟩
        · simp only [Finset.card_singleton, Nat.sub_self]
          change (1 : ExtGenAlg p ι) ∈ (LinearMap.range (ExteriorAlgebra.ι (ZMod p))) ^ 0
          rw [pow_zero]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩
        · rw [tauBasis_singleton]; rfl
    · rw [TensorProduct.add_tmul, map_add]; exact add_mem ihx ihy

/-- **Exterior stability**: if $\lvert S \rvert > k$ and $a \in \bigwedge^k$, then
$\mathrm{St}^{S, R}(a \otimes f) = 0$. -/
theorem milnorOp_eq_zero_of_exteriorPower_lt {k : ℕ} {a : ExteriorAlgebra (ZMod p) (ι →₀ ZMod p)}
    (ha : a ∈ ⋀[ZMod p]^k (ι →₀ ZMod p)) (f : MvPolynomial ι (ZMod p))
    {S : Finset ℕ} (hS : k < S.card) (R : ℕ+ →₀ ℕ) :
    milnorOp p S R (a ⊗ₜ[ZMod p] f) = 0 := by
  rw [milnorOp_def_priv]
  have hmem := milnorCoactTrunc_mem_coactExtSubmodule p (S.sup id) (R.support.sup PNat.val) ha f
  refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
    (fun z₁ z₂ _ _ ih₁ ih₂ ↦ by rw [map_add, ih₁, ih₂, add_zero])
    (fun c z _ ih ↦ by rw [map_smul, ih, smul_zero]) hmem
  rcases hz with ⟨S₁, b, g, hS₁, _, rfl⟩
  rw [extractSR_tmul, extCoeff_tmul, (tauBasis p).coord_apply, (tauBasis p).repr_self,
    Finsupp.single_apply, ite_eq_right, zero_smul, TensorProduct.zero_tmul]
  intro heq; subst heq; omega

private lemma extractSR_coactExt_mul {k : ℕ} {S₁ : Finset ℕ} {b₁ : ExtGenAlg p ι}
    (hb₁ : b₁ ∈ ⋀[ZMod p]^(k - S₁.card) (ι →₀ ZMod p))
    (g₁ : MvPolynomial ℕ+ (MvPolynomial ι (ZMod p))) (S : Finset ℕ) (R : ℕ+ →₀ ℕ)
    (zv : CoactTarget p ι) :
    extractSR p ι S R (((tauBasis p S₁ ᵍ⊗ₜ[ZMod p] b₁) ⊗ₜ[ZMod p] g₁) * zv) =
      ∑ S₁' ∈ S.powerset, ∑ x ∈ Finset.antidiagonal R,
        ((-1 : ℤ) ^ ((k - S₁'.card) * (S \ S₁').card) *
          (Set.powersetCard.permOfDisjoint
            (s := ⟨S₁', Set.powersetCard.mem_iff.mpr rfl⟩)
            (t := ⟨S \ S₁', Set.powersetCard.mem_iff.mpr rfl⟩)
            disjoint_sdiff_self_right).sign) •
          (extractSR p ι S₁' x.1 ((tauBasis p S₁ ᵍ⊗ₜ[ZMod p] b₁) ⊗ₜ[ZMod p] g₁) *
            extractSR p ι (S \ S₁') x.2 zv) := by
  induction zv using TensorProduct.inductionOn with
  | add zv₁ zv₂ ih₁ ih₂ =>
    simp only [mul_add, map_add, ih₁, ih₂, smul_add, Finset.sum_add_distrib]
  | tmul d₂ g₂ =>
    let L₁ : DualExtMix p ι →ₗ[ZMod p] PolynomialExteriorAlgebra p ι :=
      { toFun := fun d ↦ extractSR p ι S R
          (((tauBasis p S₁ ᵍ⊗ₜ[ZMod p] b₁) ⊗ₜ[ZMod p] g₁) * (d ⊗ₜ[ZMod p] g₂))
        map_add' := fun u₁ u₂ ↦ by rw [TensorProduct.add_tmul, mul_add, map_add]
        map_smul' := fun r u ↦ by rw [← TensorProduct.smul_tmul', mul_smul_comm, map_smul]; rfl }
    let L₂ : DualExtMix p ι →ₗ[ZMod p] PolynomialExteriorAlgebra p ι :=
      ∑ S₁' ∈ S.powerset, ∑ x ∈ Finset.antidiagonal R,
        ((-1 : ℤ) ^ ((k - S₁'.card) * (S \ S₁').card) *
          (Set.powersetCard.permOfDisjoint
            (s := ⟨S₁', Set.powersetCard.mem_iff.mpr rfl⟩)
            (t := ⟨S \ S₁', Set.powersetCard.mem_iff.mpr rfl⟩)
            disjoint_sdiff_self_right).sign) •
          { toFun := fun d ↦
              extractSR p ι S₁' x.1 ((tauBasis p S₁ ᵍ⊗ₜ[ZMod p] b₁) ⊗ₜ[ZMod p] g₁) *
                extractSR p ι (S \ S₁') x.2 (d ⊗ₜ[ZMod p] g₂)
            map_add' := fun u₁ u₂ ↦ by rw [TensorProduct.add_tmul, map_add, mul_add]
            map_smul' := fun r u ↦ by
              rw [← TensorProduct.smul_tmul', map_smul, mul_smul_comm]; rfl }
    have hbase : ∀ (S₂ : Finset ℕ) (b₂ : ExtGenAlg p ι),
        L₁ (tauBasis p S₂ ᵍ⊗ₜ[ZMod p] b₂) = L₂ (tauBasis p S₂ ᵍ⊗ₜ[ZMod p] b₂) := by
      intro S₂ b₂
      dsimp only [L₁, L₂]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.coe_smul, Pi.smul_apply]
      let b₁' : ⋀[ZMod p]^(k - S₁.card) (ι →₀ ZMod p) := ⟨b₁, hb₁⟩
      let a₂' : ⋀[ZMod p]^S₂.card (ℕ →₀ ZMod p) := ⟨tauBasis p S₂, tauBasis_mem_exteriorPower p S₂⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      change extractSR p ι S R (((tauBasis p S₁ ᵍ⊗ₜ[ZMod p] (b₁' : ExtGenAlg p ι)) *
          ((a₂' : DualTauAlg p) ᵍ⊗ₜ[ZMod p] b₂)) ⊗ₜ[ZMod p] (g₁ * g₂)) = _
      rw [GradedTensorProduct.tmul_coe_mul_coe_tmul, Units.smul_def, ← TensorProduct.smul_tmul',
        map_zsmul, extractSR_tmul, extCoeff_tmul, tauBasis_coord_mul, MvPolynomial.coeff_mul,
        TensorProduct.tmul_sum, Finset.smul_sum]
      by_cases hgood : Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = S
      · have hS₁_mem : S₁ ∈ S.powerset :=
          Finset.mem_powerset.mpr (hgood.2 ▸ Finset.subset_union_left)
        have hS₂_eq : S \ S₁ = S₂ := by rw [← hgood.2, Finset.union_sdiff_cancel_left hgood.1]
        rw [Finset.sum_eq_single S₁]
        · simp only [hS₂_eq, dite_eq_left hgood, extractSR_tmul, extCoeff_tmul,
            (tauBasis p).coord_apply, (tauBasis p).repr_self, Finsupp.single_eq_same, one_smul,
            Algebra.TensorProduct.tmul_mul_tmul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← TensorProduct.smul_tmul', Int.cast_smul_eq_zsmul, smul_smul]
          simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
          subst hS₂_eq; rfl
        · intro S₁' _ hne
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          rw [extractSR_tmul, extCoeff_tmul, (tauBasis p).coord_apply, (tauBasis p).repr_self,
            Finsupp.single_apply, ite_eq_right hne, zero_smul, TensorProduct.zero_tmul,
            zero_mul, smul_zero]
        · intro hnot; exact False.elim (hnot hS₁_mem)
      · rw [dite_eq_right hgood, zero_smul]
        simp only [TensorProduct.zero_tmul, smul_zero, Finset.sum_const_zero]
        symm
        refine Finset.sum_eq_zero fun S₁' hS₁' ↦ Finset.sum_eq_zero fun x _ ↦ ?_
        simp only [extractSR_tmul, extCoeff_tmul, (tauBasis p).coord_apply,
          (tauBasis p).repr_self, Finsupp.single_apply]
        by_cases h1 : S₁' = S₁ <;> by_cases h2 : S \ S₁' = S₂
        · exfalso; apply hgood; subst h1 h2
          exact ⟨disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hS₁')⟩
        · simp [h2]
        · simp [h1]
        · simp [h1]
    have hlin : L₁ = L₂ := by
      apply GradedTensorProduct.hom_ext
      refine TensorProduct.ext (LinearMap.ext fun a₂ ↦ LinearMap.ext fun b₂ ↦ ?_)
      change L₁ (a₂ ᵍ⊗ₜ[ZMod p] b₂) = L₂ (a₂ ᵍ⊗ₜ[ZMod p] b₂)
      rw [dualExtMix_eq_sum_tauBasis p a₂ b₂, map_sum, map_sum]
      refine Finset.sum_congr rfl fun S₂ _ ↦ ?_
      rw [map_smul, map_smul, hbase S₂ b₂]
    simpa [L₁, L₂] using LinearMap.congr_fun hlin d₂

/-- **Graded Koszul Cartan formula**: for $a \in \bigwedge^k$,
\[
  \mathrm{St}^{S, R}((a \otimes f) \cdot v)
  = \sum_{\substack{S_1 \subseteq S \\ R_1 + R_2 = R}}
      (-1)^{(k - |S_1|)|S \setminus S_1|} \mathrm{sgn}(S_1, S \setminus S_1)\,
      \mathrm{St}^{S_1, R_1}(a \otimes f) \cdot \mathrm{St}^{S \setminus S_1, R_2}(v).
\] -/
theorem milnorOp_mul_of_mem_exteriorPower {k : ℕ} {a : ExteriorAlgebra (ZMod p) (ι →₀ ZMod p)}
    (ha : a ∈ ⋀[ZMod p]^k (ι →₀ ZMod p)) (f : MvPolynomial ι (ZMod p))
    (v : PolynomialExteriorAlgebra p ι) (S : Finset ℕ) (R : ℕ+ →₀ ℕ) :
    milnorOp p S R ((a ⊗ₜ[ZMod p] f) * v) =
      ∑ S₁ ∈ S.powerset, ∑ x ∈ Finset.antidiagonal R,
        let S₂ := S \ S₁
        let signK : ℤ := (-1 : ℤ) ^ ((k - S₁.card) * S₂.card)
        let signTau : ℤ :=
          (Set.powersetCard.permOfDisjoint
            (s := ⟨S₁, Set.powersetCard.mem_iff.mpr rfl⟩)
            (t := ⟨S₂, Set.powersetCard.mem_iff.mpr rfl⟩)
            disjoint_sdiff_self_right).sign
        (signK * signTau) •
          (milnorOp p S₁ x.1 (a ⊗ₜ[ZMod p] f) * milnorOp p S₂ x.2 v) := by
  set M := S.sup id
  set N := R.support.sup PNat.val
  have hM_sub : ∀ T ∈ S.powerset, ∀ s ∈ T, s ≤ M := fun T hT s hs ↦
    Finset.le_sup (f := id) (Finset.mem_powerset.mp hT hs)
  have hM_sdiff : ∀ T ∈ S.powerset, ∀ s ∈ S \ T, s ≤ M := fun T _ s hs ↦
    Finset.le_sup (f := id) (Finset.sdiff_subset hs)
  have hN_anti : ∀ x ∈ Finset.antidiagonal R,
      (∀ i ∈ x.1.support, (i : ℕ) ≤ N) ∧ (∀ i ∈ x.2.support, (i : ℕ) ≤ N) := fun x hx ↦ by
    have hxsum : x.1 + x.2 = R := Finset.mem_antidiagonal.mp hx
    constructor <;> intro i hi <;> apply Finset.le_sup <;> rw [Finsupp.mem_support_iff] at hi ⊢ <;>
      rw [← hxsum, FunLike.coe_add, Pi.add_apply]
    · exact Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero hi) _)
    · exact Nat.ne_of_gt (Nat.add_pos_right _ (Nat.pos_of_ne_zero hi))
  rw [milnorOp_def_priv, map_mul]
  have hcoact_u := milnorCoactTrunc_mem_coactExtSubmodule p M N ha f
  have hrewrite : ∀ S₁ ∈ S.powerset, ∀ x ∈ Finset.antidiagonal R,
      milnorOp p S₁ x.1 (a ⊗ₜ[ZMod p] f) * milnorOp p (S \ S₁) x.2 v =
        extractSR p ι S₁ x.1 (milnorCoactTrunc p ι M N (a ⊗ₜ[ZMod p] f)) *
          extractSR p ι (S \ S₁) x.2 (milnorCoactTrunc p ι M N v) := fun S₁ hS₁ x hx ↦ by
    rw [milnorOp_eq_extractSR_milnorCoactTrunc p (hM_sub S₁ hS₁) (hN_anti x hx).1,
      milnorOp_eq_extractSR_milnorCoactTrunc p (hM_sdiff S₁ hS₁) (hN_anti x hx).2]
  have hrhs_eq :
      (∑ S₁ ∈ S.powerset, ∑ x ∈ Finset.antidiagonal R,
        let S₂ := S \ S₁
        let signK : ℤ := (-1 : ℤ) ^ ((k - S₁.card) * S₂.card)
        let signTau : ℤ :=
          (Set.powersetCard.permOfDisjoint
            (s := ⟨S₁, Set.powersetCard.mem_iff.mpr rfl⟩)
            (t := ⟨S₂, Set.powersetCard.mem_iff.mpr rfl⟩)
            disjoint_sdiff_self_right).sign
        (signK * signTau) •
          (milnorOp p S₁ x.1 (a ⊗ₜ[ZMod p] f) * milnorOp p S₂ x.2 v)) =
      ∑ S₁ ∈ S.powerset, ∑ x ∈ Finset.antidiagonal R,
        let S₂ := S \ S₁
        let signK : ℤ := (-1 : ℤ) ^ ((k - S₁.card) * S₂.card)
        let signTau : ℤ :=
          (Set.powersetCard.permOfDisjoint
            (s := ⟨S₁, Set.powersetCard.mem_iff.mpr rfl⟩)
            (t := ⟨S₂, Set.powersetCard.mem_iff.mpr rfl⟩)
            disjoint_sdiff_self_right).sign
        (signK * signTau) •
          (extractSR p ι S₁ x.1 (milnorCoactTrunc p ι M N (a ⊗ₜ[ZMod p] f)) *
            extractSR p ι S₂ x.2 (milnorCoactTrunc p ι M N v)) :=
    Finset.sum_congr rfl fun S₁ hS₁ ↦ Finset.sum_congr rfl fun x hx ↦
      congrArg _ (hrewrite S₁ hS₁ x hx)
  rw [hrhs_eq]
  clear hM_sub hM_sdiff hN_anti hrewrite hrhs_eq
  change extractSR p ι S R (milnorCoactTrunc p ι M N (a ⊗ₜ[ZMod p] f) *
      milnorCoactTrunc p ι M N v) = _
  generalize milnorCoactTrunc p ι M N (a ⊗ₜ[ZMod p] f) = zu at hcoact_u ⊢
  generalize milnorCoactTrunc p ι M N v = zv
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
    (fun x y _ _ ihx ihy ↦ ?_) (fun c x _ ihx ↦ ?_) hcoact_u
  · rcases hx with ⟨S₁, b₁, g₁, _, hb₁, rfl⟩
    exact extractSR_coactExt_mul p hb₁ g₁ S R zv
  · rw [add_mul, map_add, ihx, ihy]
    simp only [map_add, add_mul, smul_add, Finset.sum_add_distrib]
  · rw [smul_mul_assoc, map_smul, ihx, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_comm, ← smul_mul_assoc, ← map_smul]

/-- **Sign-free Cartan formula for $S = \emptyset$**:
$\mathrm{St}^{\emptyset, R}(uv) = \sum_{R_1 + R_2 = R}
\mathrm{St}^{\emptyset, R_1}(u)\,\mathrm{St}^{\emptyset, R_2}(v)$. -/
theorem milnorOp_empty_mul (R : ℕ+ →₀ ℕ) (u v : PolynomialExteriorAlgebra p ι) :
    milnorOp p ∅ R (u * v) =
      ∑ x ∈ Finset.antidiagonal R, milnorOp p ∅ x.1 u * milnorOp p ∅ x.2 v := by
  classical
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ ih₁ ih₂ => simp only [add_mul, map_add, ih₁, ih₂, Finset.sum_add_distrib]
  | tmul a f =>
    rw [← DirectSum.sum_support_decompose (fun j : ℕ ↦ ⋀[ZMod p]^j (ι →₀ ZMod p)) a]
    simp only [TensorProduct.sum_tmul, Finset.sum_mul, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let aj : ⋀[ZMod p]^j (ι →₀ ZMod p) :=
      DirectSum.decompose (fun i : ℕ ↦ ⋀[ZMod p]^i (ι →₀ ZMod p)) a j
    change milnorOp p ∅ R (((aj : ExtGenAlg p ι) ⊗ₜ[ZMod p] f) * v) =
      ∑ x ∈ Finset.antidiagonal R,
        milnorOp p ∅ x.1 ((aj : ExtGenAlg p ι) ⊗ₜ[ZMod p] f) * milnorOp p ∅ x.2 v
    rw [milnorOp_mul_of_mem_exteriorPower p aj.property f v ∅ R, Finset.powerset_empty,
      Finset.sum_singleton]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsgn : (Set.powersetCard.permOfDisjoint
        (s := ⟨∅, Set.powersetCard.mem_iff.mpr rfl⟩)
        (t := ⟨∅ \ ∅, Set.powersetCard.mem_iff.mpr rfl⟩)
        disjoint_sdiff_self_right).sign = 1 :=
      permOfDisjoint_sign_card_le_one (by simp) _
    dsimp only
    rw [hsgn]
    simp only [Finset.sdiff_empty, Finset.card_empty, mul_zero, pow_zero, Units.val_one, mul_one,
      one_zsmul]

/-- The degree-$0$ operation $\mathrm{St}^{\emptyset, 0}$ is the identity on $P_\iota$. -/
@[simp] theorem milnorOp_empty_zero_apply (u : PolynomialExteriorAlgebra p ι) :
    milnorOp p ∅ 0 u = u := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂]
  | tmul a f =>
    have hleft : milnorOp p ∅ 0 (a ⊗ₜ[ZMod p] (1 : MvPolynomial ι (ZMod p))) = a ⊗ₜ[ZMod p] 1 := by
      induction a using ExteriorAlgebra.induction with
      | algebraMap r =>
        rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', map_smul,
          ← Algebra.TensorProduct.one_def, milnorOp_one, ite_eq_left ⟨rfl, rfl⟩]
      | ι v =>
        rw [milnorOp_def_priv]
        change extractSR p ι ∅ 0 (milnorCoactTrunc p ι 0 0 (ExteriorAlgebra.ι (ZMod p) v ⊗ₜ 1)) = _
        rw [milnorCoactTrunc, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
          ExteriorAlgebra.lift_ι_apply]
        dsimp only [milnorExtLiftLinear, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.range_one, Finset.sum_singleton, map_add, extractSR_tmul, extractSR_tmul]
        simp only [dualExtRight, dualExtLeft, extCoeff_tmul, tauBasis_coord_one, ite_true,
          one_smul, tauBasis_coord_tauGen, (Finset.singleton_nonempty 0).ne_empty.symm, ite_false,
          zero_smul, TensorProduct.zero_tmul, add_zero, MvPolynomial.coeff_one, ite_true]
      | mul x y ihx ihy =>
        have hm : (x * y) ⊗ₜ[ZMod p] (1 : MvPolynomial ι (ZMod p)) =
            (x ⊗ₜ[ZMod p] 1) * (y ⊗ₜ[ZMod p] 1) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [hm, milnorOp_empty_mul, Finsupp.antidiagonal_zero, Finset.sum_singleton, ihx, ihy]
      | add x y ihx ihy => rw [TensorProduct.add_tmul, map_add, ihx, ihy]
    have hright : milnorOp p ∅ 0 ((1 : ExtGenAlg p ι) ⊗ₜ[ZMod p] f) = 1 ⊗ₜ[ZMod p] f := by
      change milnorOp p ∅ 0 (Algebra.TensorProduct.includeRight f) = _
      rw [milnorOp_includeRight, milnorPolyOp_zero_apply, Algebra.TensorProduct.includeRight_apply]
    have hsplit : a ⊗ₜ[ZMod p] f =
        (a ⊗ₜ[ZMod p] (1 : MvPolynomial ι (ZMod p))) * ((1 : ExtGenAlg p ι) ⊗ₜ[ZMod p] f) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [hsplit, milnorOp_empty_mul, Finsupp.antidiagonal_zero, Finset.sum_singleton, hleft, hright,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- **Polynomial-degree stability on $P_\iota$**: if $f$ has total degree strictly less than
$\sum_{i \ge 1} R(i)$, then $\mathrm{St}^{S, R}(a \otimes f) = 0$. -/
theorem milnorOp_eq_zero_of_totalDegree_lt {a : ExteriorAlgebra (ZMod p) (ι →₀ ZMod p)}
    {f : MvPolynomial ι (ZMod p)} {R : ℕ+ →₀ ℕ} (hdeg : f.totalDegree < R.sum fun _ c ↦ c)
    (S : Finset ℕ) :
    milnorOp p S R (a ⊗ₜ[ZMod p] f) = 0 := by
  set M := S.sup id
  set N := R.support.sup PNat.val
  have hleft : milnorCoactTrunc p ι M N (a ⊗ₜ[ZMod p] (1 : MvPolynomial ι (ZMod p))) ∈
      Submodule.span (ZMod p)
        { z | ∃ (d : DualExtMix p ι) (h : MvPolynomial ι (ZMod p)),
          z = d ⊗ₜ[ZMod p] MvPolynomial.C h } := by
    rw [milnorCoactTrunc, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    induction a using ExteriorAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      refine Submodule.smul_mem _ r (Submodule.subset_span ⟨1, 1, ?_⟩)
      simp [Algebra.TensorProduct.one_def]
    | ι v =>
      rw [ExteriorAlgebra.lift_ι_apply]
      dsimp only [milnorExtLiftLinear, LinearMap.coe_mk, AddHom.coe_mk]
      refine add_mem (Submodule.subset_span ⟨dualExtRight p ι (ExteriorAlgebra.ι (ZMod p) v),
          1, by rw [MvPolynomial.C_1]⟩)
        (Submodule.sum_mem _ fun s _ ↦ Submodule.subset_span ⟨dualExtLeft p ι (tauGen p s),
          Finsupp.linearCombination (ZMod p) (fun k ↦ MvPolynomial.X k ^ (p ^ s)) v, rfl⟩)
    | mul x y hx hy =>
      rw [map_mul]
      refine Submodule.span_induction (fun z₁ hz₁ ↦ ?_) (by simp)
        (fun u₁ u₂ _ _ ih₁ ih₂ ↦ by rw [add_mul]; exact add_mem ih₁ ih₂)
        (fun c u _ ih ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih) hx
      refine Submodule.span_induction (fun z₂ hz₂ ↦ ?_) (by simp)
        (fun u₁ u₂ _ _ ih₁ ih₂ ↦ by rw [mul_add]; exact add_mem ih₁ ih₂)
        (fun c u _ ih ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih) hy
      rcases hz₁ with ⟨d₁, h₁, rfl⟩; rcases hz₂ with ⟨d₂, h₂, rfl⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← MvPolynomial.C_mul]
      exact Submodule.subset_span ⟨d₁ * d₂, h₁ * h₂, rfl⟩
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  have hright : milnorCoactTrunc p ι M N ((1 : ExtGenAlg p ι) ⊗ₜ[ZMod p] f) =
      (1 : DualExtMix p ι) ⊗ₜ[ZMod p] totalMilnorPolyTrunc p N f := by
    rw [milnorCoactTrunc, Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.comp_apply,
      Algebra.TensorProduct.includeRight_apply]
  have hsplit : a ⊗ₜ[ZMod p] f =
      (a ⊗ₜ[ZMod p] (1 : MvPolynomial ι (ZMod p))) * ((1 : ExtGenAlg p ι) ⊗ₜ[ZMod p] f) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [milnorOp_def_priv, hsplit, map_mul, hright]
  refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
    (fun z₁ z₂ _ _ ih₁ ih₂ ↦ by rw [add_mul, map_add, ih₁, ih₂, add_zero])
    (fun c z _ ih ↦ by rw [smul_mul_assoc, map_smul, ih, smul_zero]) hleft
  rcases hz with ⟨d, h, rfl⟩
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, extractSR_tmul, MvPolynomial.coeff_C_mul,
    ← milnorPolyOp_def, milnorPolyOp_eq_zero_of_totalDegree_lt p hdeg, mul_zero,
    TensorProduct.tmul_zero]

/-- Explicit odd-characteristic Koszul-sign witness on $x_j x_k$ ($j \neq k$):
$x_j x_k \neq 0$ and $\mathrm{St}^{\{0\}, 0}(x_j x_k) = y_j x_k - x_j y_k$, which differs from the
sign-free formula $y_j x_k + x_j y_k$ whenever $p$ is odd. -/
theorem milnorOp_singleton_extGen_mul_witness [Fact p.Prime] (hp : p ≠ 2) {j k : ι}
    (hjk : j ≠ k) :
    extGen p j * extGen p k ≠ 0 ∧
      milnorOp p {0} 0 (extGen p j * extGen p k) =
        polyGen p j * extGen p k - extGen p j * polyGen p k ∧
      milnorOp p {0} 0 (extGen p j * extGen p k) ≠
        milnorOp p {0} 0 (extGen p j) * milnorOp p ∅ 0 (extGen p k) +
          milnorOp p ∅ 0 (extGen p j) * milnorOp p {0} 0 (extGen p k) := by
  have hne0 : extGen p j * extGen p k ≠ 0 := by
    intro h0
    let π₂ : (ι →₀ ZMod p) →ₗ[ZMod p] (Fin 2 →₀ ZMod p) :=
      Finsupp.lsingle (0 : Fin 2) ∘ₗ FunLike.evalLinearMap (ZMod p) (ι →₀ ZMod p) j +
        Finsupp.lsingle (1 : Fin 2) ∘ₗ FunLike.evalLinearMap (ZMod p) (ι →₀ ZMod p) k
    let bas₂ :=
      (Finsupp.basisSingleOne : Module.Basis (Fin 2) (ZMod p) (Fin 2 →₀ ZMod p)).ExteriorAlgebra
    let ψ₂ : PolynomialExteriorAlgebra p ι →ₗ[ZMod p] MvPolynomial ι (ZMod p) :=
      (TensorProduct.lid (ZMod p) (MvPolynomial ι (ZMod p))).toLinearMap ∘ₗ
        ((bas₂.coord {0, 1} ∘ₗ (ExteriorAlgebra.map π₂).toLinearMap).rTensor
          (MvPolynomial ι (ZMod p)))
    have hπj : π₂ (Finsupp.single j 1) = Finsupp.single 0 1 := by simp [π₂, hjk.symm]
    have hπk : π₂ (Finsupp.single k 1) = Finsupp.single 1 1 := by simp [π₂, hjk]
    have hmap : ExteriorAlgebra.map π₂
        (ExteriorAlgebra.ι (ZMod p) (Finsupp.single j 1) *
          ExteriorAlgebra.ι (ZMod p) (Finsupp.single k 1)) = bas₂ {0, 1} := by
      rw [map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, hπj, hπk]
      have hsort : ({0, 1} : Finset (Fin 2)).sort (· ≤ ·) = [0, 1] := by
        rw [Finset.sort_insert (· ≤ ·)
            (fun b hb ↦ by simp only [Finset.mem_singleton] at hb; subst hb; decide) (by decide),
          Finset.sort_singleton (· ≤ ·)]
      change _ =
        (Finsupp.basisSingleOne :
          Module.Basis (Fin 2) (ZMod p) (Fin 2 →₀ ZMod p)).ExteriorAlgebra {0, 1}
      rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort, hsort]
      simp [Finsupp.basisSingleOne]
    have hψ0 := congrArg ψ₂ h0
    have hprod_eq : extGen p j * extGen p k =
        (ExteriorAlgebra.ι (ZMod p) (Finsupp.single j 1) *
          ExteriorAlgebra.ι (ZMod p) (Finsupp.single k 1)) ⊗ₜ[ZMod p] 1 := by
      rw [extGen_def, extGen_def, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [hprod_eq] at hψ0
    have hval : ψ₂ ((ExteriorAlgebra.ι (ZMod p) (Finsupp.single j 1) *
        ExteriorAlgebra.ι (ZMod p) (Finsupp.single k 1)) ⊗ₜ[ZMod p] 1) = 1 := by
      simp [ψ₂, hmap]
    rw [hval, map_zero] at hψ0
    exact one_ne_zero hψ0
  have heq : milnorOp p {0} 0 (extGen p j * extGen p k) =
      polyGen p j * extGen p k - extGen p j * polyGen p k := by
    rw [extGen_def p j]
    have ha : ExteriorAlgebra.ι (ZMod p) (Finsupp.single j (1 : ZMod p)) ∈
        ⋀[ZMod p]^1 (ι →₀ ZMod p) := iota_mem_exteriorPower_one p _
    rw [milnorOp_mul_of_mem_exteriorPower p ha 1 (extGen p k) {0} 0]
    have hpow : ({0} : Finset ℕ).powerset = {∅, {0}} := by decide
    have hne : (∅ : Finset ℕ) ≠ {0} := (Finset.singleton_nonempty 0).ne_empty.symm
    rw [hpow, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
      Finsupp.antidiagonal_zero, Finset.sum_singleton, Finset.sum_singleton]
    have hsgn1 :
        (Set.powersetCard.permOfDisjoint
          (s := ⟨∅, Set.powersetCard.mem_iff.mpr rfl⟩)
          (t := ⟨({0} : Finset ℕ) \ ∅, Set.powersetCard.mem_iff.mpr rfl⟩)
          disjoint_sdiff_self_right).sign = 1 :=
      permOfDisjoint_sign_card_le_one (by simp) _
    have hsgn2 :
        (Set.powersetCard.permOfDisjoint
          (s := ⟨{0}, Set.powersetCard.mem_iff.mpr rfl⟩)
          (t := ⟨({0} : Finset ℕ) \ {0}, Set.powersetCard.mem_iff.mpr rfl⟩)
          disjoint_sdiff_self_right).sign = 1 :=
      permOfDisjoint_sign_card_le_one (by simp) _
    dsimp only
    rw [hsgn1, hsgn2]
    have hs1 : ({0} : Finset ℕ) \ ∅ = {0} := Finset.sdiff_empty
    have hs2 : ({0} : Finset ℕ) \ {0} = ∅ := Finset.sdiff_self {0}
    simp only [hs1, hs2, Finset.card_empty, Nat.sub_zero, Finset.card_singleton, mul_one,
      pow_one, mul_zero, pow_zero, Nat.sub_self, ← extGen_def,
      milnorOp_empty_zero_extGen, milnorOp_singleton_zero_extGen, Units.val_one, one_zsmul,
      neg_smul]
    rw [add_comm, sub_eq_add_neg]
  refine ⟨hne0, heq, ?_⟩
  rw [heq, milnorOp_singleton_zero_extGen, milnorOp_empty_zero_extGen, milnorOp_empty_zero_extGen,
    milnorOp_singleton_zero_extGen, pow_zero, pow_one, pow_one]
  intro hcontra
  have h2zero : (2 : ZMod p) • (extGen p j * polyGen p k) = 0 := by
    have hsub := congrArg
      (fun z ↦ (polyGen p j * extGen p k + extGen p j * polyGen p k) - z) hcontra
    have hlhs : polyGen p j * extGen p k + extGen p j * polyGen p k -
        (polyGen p j * extGen p k - extGen p j * polyGen p k) =
        (2 : ZMod p) • (extGen p j * polyGen p k) := by rw [two_smul]; abel
    exact hlhs.symm.trans (hsub.trans (sub_self _))
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact (Fact.out : p.Prime).ne_one h1
    · exact hp h2
  have hprod0 : extGen p j * polyGen p k = 0 := by
    have hsmul := congrArg ((2 : ZMod p)⁻¹ • ·) h2zero
    rw [smul_smul, inv_mul_cancel₀ h2ne, one_smul, smul_zero] at hsmul
    exact hsmul
  have hprod_eq : extGen p j * polyGen p k =
      ExteriorAlgebra.ι (ZMod p) (Finsupp.single j 1) ⊗ₜ[ZMod p] MvPolynomial.X k := by
    rw [extGen_def, polyGen_def, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hprod_eq] at hprod0
  let π₁ : (ι →₀ ZMod p) →ₗ[ZMod p] (Fin 1 →₀ ZMod p) :=
    Finsupp.lsingle (0 : Fin 1) ∘ₗ FunLike.evalLinearMap (ZMod p) (ι →₀ ZMod p) j
  let bas₁ :=
    (Finsupp.basisSingleOne : Module.Basis (Fin 1) (ZMod p) (Fin 1 →₀ ZMod p)).ExteriorAlgebra
  let φ : PolynomialExteriorAlgebra p ι →ₗ[ZMod p] MvPolynomial ι (ZMod p) :=
    (TensorProduct.lid (ZMod p) (MvPolynomial ι (ZMod p))).toLinearMap ∘ₗ
      ((bas₁.coord {0} ∘ₗ (ExteriorAlgebra.map π₁).toLinearMap).rTensor
        (MvPolynomial ι (ZMod p)))
  have hX0 := congrArg φ hprod0
  have hbas : bas₁ {0} = ExteriorAlgebra.ι (ZMod p) (Finsupp.single 0 1) := by
    change
      (Finsupp.basisSingleOne :
        Module.Basis (Fin 1) (ZMod p) (Fin 1 →₀ ZMod p)).ExteriorAlgebra {0} = _
    rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort]; simp [Finsupp.basisSingleOne]
  have hπ₁ : π₁ (Finsupp.single j 1) = Finsupp.single 0 1 := by simp [π₁]
  have hval : φ (ExteriorAlgebra.ι (ZMod p) (Finsupp.single j 1) ⊗ₜ[ZMod p] MvPolynomial.X k) =
      MvPolynomial.X k := by
    simp [φ, hπ₁, ← hbas]
  rw [hval, map_zero] at hX0
  have hev := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ZMod p))) hX0
  simp at hev

end FullMilnorAction

end AlgebraicTopology
end
