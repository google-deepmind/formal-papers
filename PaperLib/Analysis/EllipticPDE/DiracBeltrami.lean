/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.LinearAlgebra.ExteriorAlgebra.HodgeStar.BilinearExtension
public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Exterior-Form Sobolev Spaces, Hodge--Dirac Operators, and Dirac--Beltrami Equations

First-order `L²`-Sobolev spaces of inhomogeneous differential forms on open subsets of `ℝⁿ`,
canonical isometric identification of multi-index fibers with
`ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin n))` equipped with
`LinearMap.BilinForm.exteriorAlgebra`, weak and smooth exterior derivative and codifferential
operators, the Hodge--Dirac operators `𝓓⁺ = d + δ` and `𝓓⁻ = d - δ`, the Dirac--Beltrami system
`𝓓⁻ F = M 𝓓⁺ F`, the Cayley transform contraction estimate, and the algebraic Hodge equivalence
with divergence-form second-order elliptic equations.

## Main declarations

* Fibers & spaces: `EllipticPDE.ExteriorFormFiber`, `EllipticPDE.exteriorFormFiberEquiv`,
  `EllipticPDE.exteriorAlgebra_bilin_exteriorFormFiberEquiv`,
  `EllipticPDE.ExteriorFormL2`, `EllipticPDE.ExteriorFormH1`, `EllipticPDE.exteriorFormH1ValueL`,
  `EllipticPDE.restrictExteriorFormH1L`, `EllipticPDE.restrictExteriorFormL2L`,
  `EllipticPDE.exteriorFormH1ToFun`, `EllipticPDE.exteriorFormL2ToFun`,
  `EllipticPDE.MemExteriorFormH1Loc`, `EllipticPDE.MemExteriorFormL2Loc`.
* Operators & identities: `EllipticPDE.wedgeBasisCLM`, `EllipticPDE.contractBasisCLM`,
  `EllipticPDE.inner_contractBasisCLM_eq_inner_wedgeBasisCLM`,
  `EllipticPDE.wedgeBasisCLM_anticomm`, `EllipticPDE.contractBasisCLM_anticomm`,
  `EllipticPDE.exteriorDerivFormL`, `EllipticPDE.codifferentialFormL`,
  `EllipticPDE.hodgeDiracPlusL`, `EllipticPDE.hodgeDiracMinusL`, `EllipticPDE.smoothExteriorDeriv`,
  `EllipticPDE.smoothCodifferential`, `EllipticPDE.smoothHodgeDiracPlus`,
  `EllipticPDE.smoothHodgeDiracMinus`, `EllipticPDE.smoothExteriorDeriv_smoothExteriorDeriv`,
  `EllipticPDE.smoothCodifferential_smoothCodifferential`,
  `EllipticPDE.smoothHodgeDiracMinus_smoothHodgeDiracPlus`,
  `EllipticPDE.smoothHodgeDiracPlus_smoothHodgeDiracPlus`,
  `EllipticPDE.neg_smoothHodgeDiracMinus_smoothHodgeDiracMinus`,
  `EllipticPDE.integral_inner_hodgeDiracPlusL_eq_neg`,
  `EllipticPDE.integral_inner_hodgeDiracMinusL_eq`.
* Beltrami, Cayley & Hodge equivalence: `EllipticPDE.IsUniformlyEllipticBeltramiCoeff`,
  `EllipticPDE.IsDiracBeltramiSol`, `EllipticPDE.IsDiracBeltramiSolLoc`,
  `EllipticPDE.cayleyTransform`, `EllipticPDE.norm_cayleyTransform_le`,
  `EllipticPDE.IsConcentratedInDegree`, `EllipticPDE.zeroFormOfW1p`, `EllipticPDE.vecToOneForm`,
  `EllipticPDE.oneFormToVec`, `EllipticPDE.isDiracBeltramiSol_zeroTwoForm_iff`,
  `EllipticPDE.weakDivElliptic_of_isDiracBeltramiSol_zeroTwoForm`.

## References

* Erik Duse, *A generalized Montel theorem for a class of first order elliptic equations with
  measurable coefficients*, arXiv:2011.12185 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace EllipticPDE

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Private `PiLp 2` and Exterior-Algebra Helpers -/

section Helpers

private def piLpFormMapL {n : ℕ} {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    PiLp 2 (fun _ : Finset (Fin n) ↦ X) →L[ℝ] PiLp 2 (fun _ : Finset (Fin n) ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun s ↦ T (u s))
      map_add' := fun u v ↦ PiLp.ext fun s ↦ map_add T (u s) (v s)
      map_smul' := fun c u ↦ PiLp.ext fun s ↦ map_smul T c (u s) } ‖T‖ fun u ↦ le_of_sq_le_sq
    (by rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        exact Finset.sum_le_sum fun s _ ↦ (pow_le_pow_left₀ (norm_nonneg _)
          (T.le_opNorm (u s)) 2).trans_eq (mul_pow _ _ 2))
    (mul_nonneg (norm_nonneg T) (norm_nonneg u))

@[simp] private lemma piLpFormMapL_apply {n : ℕ} {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y)
    (u : PiLp 2 (fun _ : Finset (Fin n) ↦ X)) (s : Finset (Fin n)) :
    piLpFormMapL T u s = T (u s) := rfl

private def piLpFormAssembleL {n : ℕ} {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (L : Finset (Fin n) → (X →L[ℝ] Y)) :
    X →L[ℝ] PiLp 2 (fun _ : Finset (Fin n) ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun s ↦ L s x)
      map_add' := fun x₁ x₂ ↦ PiLp.ext fun s ↦ map_add (L s) x₁ x₂
      map_smul' := fun c x ↦ PiLp.ext fun s ↦ map_smul (L s) c x }
    (Real.sqrt (∑ s : Finset (Fin n), ‖L s‖ ^ 2)) fun x ↦ le_of_sq_le_sq (by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Finset.sum_mul]
      exact Finset.sum_le_sum fun s _ ↦ (pow_le_pow_left₀ (norm_nonneg _)
        ((L s).le_opNorm x) 2).trans_eq (mul_pow _ _ 2)) (mul_nonneg (Real.sqrt_nonneg _)
        (norm_nonneg x))

@[simp] private lemma piLpFormAssembleL_apply {n : ℕ} {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Finset (Fin n) → (X →L[ℝ] Y)) (x : X) (s : Finset (Fin n)) :
    piLpFormAssembleL L x s = L s x := rfl

private def piLpMaskedShiftL {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (p : I → Prop) [DecidablePred p] (σ : I → J) (hinj : ∀ a b, p a → p b → σ a = σ b → a = b)
    (c : I → ℝ) (hc : ∀ a, p a → |c a| ≤ 1) :
    PiLp 2 (fun _ : J ↦ ℝ) →L[ℝ] PiLp 2 (fun _ : I ↦ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun α ↦ WithLp.toLp 2 (fun a ↦ if p a then c a * α (σ a) else 0)
      map_add' := fun _ _ ↦ PiLp.ext fun _ ↦ by simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun _ _ ↦ PiLp.ext fun _ ↦ by
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring }
    1 fun α ↦ by
    rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg α)
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_le_sum fun a _ ↦ ?_).trans ((Finset.sum_filter p _).symm.trans_le
      (Finset.sum_le_sum_of_injOn σ (fun _ h₁ _ h₂ heq ↦
        hinj _ _ (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 heq)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ sq_nonneg _)))
    change ‖if p a then c a * α (σ a) else 0‖ ^ 2 ≤ if p a then ‖α (σ a)‖ ^ 2 else 0
    split_ifs with ha
    · have : |c a| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (c a), hc a ha]
      rw [norm_mul, Real.norm_eq_abs, mul_pow]; nlinarith [sq_nonneg ‖α (σ a)‖]
    · simp

@[simp] private lemma piLpMaskedShiftL_apply {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] (p : I → Prop) [DecidablePred p] (σ : I → J)
    (hinj : ∀ a b, p a → p b → σ a = σ b → a = b) (c : I → ℝ) (hc : ∀ a, p a → |c a| ≤ 1)
    (α : PiLp 2 (fun _ : J ↦ ℝ)) (a : I) :
    piLpMaskedShiftL p σ hinj c hc α a = if p a then c a * α (σ a) else 0 := rfl

private lemma abs_basisEraseSign_le_one {n : ℕ} (i : Fin n) (s : Finset (Fin n)) :
    |(TauCeti.ExteriorAlgebra.basisEraseSign i s : ℝ)| ≤ 1 := by
  rcases Int.units_eq_one_or (TauCeti.ExteriorAlgebra.basisEraseSign i s) with h | h <;>
    rw [h] <;> norm_num

private lemma basisEraseSign_insert_of_notMem {I : Type*} [LinearOrder I]
    {i : I} {s : Finset I} (_ : i ∉ s) :
    TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) =
      TauCeti.ExteriorAlgebra.basisEraseSign i s := by
  simp only [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  congr 2; ext j; simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨h, hlt⟩ ↦ ⟨h.resolve_left fun hji ↦ (lt_irrefl j (hji ▸ hlt)).elim, hlt⟩,
    fun ⟨hj, hlt⟩ ↦ ⟨Or.inr hj, hlt⟩⟩

private lemma sum_card_one_eq_sum_fin {n : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Finset (Fin n) → α) (hf : ∀ s : Finset (Fin n), s.card ≠ 1 → f s = 0) :
    (∑ s : Finset (Fin n), f s) = ∑ i : Fin n, f {i} := by
  rw [show (∑ s : Finset (Fin n), f s) =
      ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = 1), f s from by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ ↦ by by_cases h : s.card = 1 <;> simp [h, hf s]]
  exact (Finset.sum_bij (fun (i : Fin n) _ ↦ ({i} : Finset (Fin n))) (fun i _ ↦ by simp)
    (fun _ _ _ _ h ↦ Finset.singleton_injective h)
    (fun s hs ↦ let ⟨a, ha⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hs).2
      ⟨a, Finset.mem_univ a, ha.symm⟩) (fun _ _ ↦ rfl)).symm

private lemma testFunction_sum_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {ι : Type*} (s : Finset ι)
    (f : ι → 𝓓(Ω, F)) (x : E) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

end Helpers

/-! ### Section 1: Exterior-Form Fibers, Fiber Isometry, and Sobolev Spaces -/

section ExteriorFormSpaces

/-- The finite-dimensional Hilbert fiber `⋀(ℝ^n) ≅ ℓ²(Finset (Fin n); ℝ)` of inhomogeneous
exterior forms on `ℝ^n`, indexed by strictly increasing multi-indices `s : Finset (Fin n)`. -/
abbrev ExteriorFormFiber (n : ℕ) := PiLp 2 (fun _ : Finset (Fin n) ↦ ℝ)

/-- Canonical linear equivalence identifying the `ℓ²` multi-index fiber `ExteriorFormFiber n`
with `ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin n))` via the standard orthonormal exterior
basis `(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ExteriorAlgebra`. -/
def exteriorFormFiberEquiv (n : ℕ) :
    ExteriorFormFiber n ≃ₗ[ℝ] ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin n)) :=
  (WithLp.linearEquiv 2 ℝ (Finset (Fin n) → ℝ)).trans
    ((Finsupp.linearEquivFunOnFinite ℝ ℝ (Finset (Fin n))).symm.trans
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ExteriorAlgebra.repr.symm))

/-- Expansion of `exteriorFormFiberEquiv n α` in the standard exterior basis. -/
theorem exteriorFormFiberEquiv_apply (n : ℕ) (α : ExteriorFormFiber n) :
    exteriorFormFiberEquiv n α = ∑ s : Finset (Fin n),
      α s • ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ExteriorAlgebra s) := by
  simp [exteriorFormFiberEquiv, Finsupp.linearCombination_apply, Finsupp.sum_fintype]

@[simp, grind =] theorem exteriorFormFiberEquiv_symm_apply (n : ℕ)
    (η : ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin n))) (s : Finset (Fin n)) :
    (exteriorFormFiberEquiv n).symm η s =
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ExteriorAlgebra.repr η s := by rfl

private lemma innerₗ_exteriorAlgebra_basis (n : ℕ) (s t : Finset (Fin n)) :
    LinearMap.BilinForm.exteriorAlgebra (innerₗ (EuclideanSpace ℝ (Fin n)))
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ExteriorAlgebra s)
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ExteriorAlgebra t) =
      if s = t then 1 else 0 := by
  classical
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  induction s using Finset.induction_on generalizing t with
  | empty =>
    have hb0 : b.ExteriorAlgebra ∅ = 1 := by simp [ExteriorAlgebra.basis_apply]
    rw [hb0]; split_ifs with ht
    · subst ht; rw [hb0]
      exact LinearMap.BilinForm.exteriorAlgebra_one_one (innerₗ (EuclideanSpace ℝ (Fin n)))
    · refine LinearMap.BilinForm.exteriorAlgebra_of_mem_ne (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun h ↦ ht (Finset.card_eq_zero.mp h.symm).symm)
        (ExteriorAlgebra.ιMulti_range ℝ 0 ⟨![], by simp⟩) ?_
      rw [ExteriorAlgebra.basis_apply]; exact ExteriorAlgebra.ιMulti_range ℝ t.card ⟨_, rfl⟩
  | @insert i s his ih =>
    have hprod := TauCeti.ExteriorAlgebra.ι_mul_basis b i s
    rw [ite_eq_right_iff.mpr fun h ↦ (his h).elim] at hprod
    have hsq : ((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤ) : ℝ) *
        ((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s)) with
        h | h <;> rw [h] <;> norm_num
    have hstep : b.ExteriorAlgebra (insert i s) = ((TauCeti.ExteriorAlgebra.basisEraseSign i
        (insert i s) : ℤ) : ℝ) • (ExteriorAlgebra.ι ℝ (b i) * b.ExteriorAlgebra s) := by
      rw [hprod, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, hsq, one_smul]
    have hcoord : innerₗ (EuclideanSpace ℝ (Fin n)) (b i) = b.coord i := b.ext fun j ↦ by
      rw [innerₗ_apply_apply, b.coord_apply, b.repr_self, Finsupp.single_apply]
      simpa [b, real_inner_comm] using
        (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal) i j
    rw [hstep, map_smul, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.BilinForm.exteriorAlgebra_ι_mul_left (innerₗ (EuclideanSpace ℝ (Fin n))), hcoord,
      TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
    by_cases hit : i ∈ t
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hit).elim, Units.smul_def, map_zsmul, zsmul_eq_mul,
        ih (t.erase i)]
      have hins : insert i s = t ↔ s = t.erase i :=
        ⟨fun h ↦ by rw [← h, Finset.erase_insert his], fun h ↦ by rw [h, Finset.insert_erase hit]⟩
      have hsign_t : TauCeti.ExteriorAlgebra.basisEraseSign i t =
          TauCeti.ExteriorAlgebra.basisEraseSign i (t.erase i) := by
        conv_lhs => rw [← Finset.insert_erase hit]
        exact basisEraseSign_insert_of_notMem (Finset.notMem_erase i t)
      by_cases h1 : insert i s = t
      · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim, ite_eq_left_iff.mpr fun h ↦
          (h (hins.mp h1)).elim, mul_one, hsign_t, ← hins.mp h1,
          ← basisEraseSign_insert_of_notMem his]; exact hsq
      · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, ite_eq_right_iff.mpr fun h ↦
          (h1 (hins.mpr h)).elim, mul_zero, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hit h).elim, map_zero, mul_zero]
      exact (ite_eq_right_iff.mpr fun h ↦
        (hit (by rw [← h]; exact Finset.mem_insert_self i s)).elim).symm

/-- **Canonical isometric identification of fibers**: the graded Euclidean bilinear form
`LinearMap.BilinForm.exteriorAlgebra (innerₗ (EuclideanSpace ℝ (Fin n)))` on
`ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin n))` agrees with the Hilbert inner product `⟪α, β⟫_ℝ`
on `ExteriorFormFiber n`. -/
theorem exteriorAlgebra_bilin_exteriorFormFiberEquiv (n : ℕ) (α β : ExteriorFormFiber n) :
    LinearMap.BilinForm.exteriorAlgebra (innerₗ (EuclideanSpace ℝ (Fin n)))
      (exteriorFormFiberEquiv n α) (exteriorFormFiberEquiv n β) = ⟪α, β⟫_ℝ := by
  classical
  rw [exteriorFormFiberEquiv_apply, exteriorFormFiberEquiv_apply, map_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_sum, LinearMap.sum_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul, innerₗ_exteriorAlgebra_basis]
  simp [Finset.sum_ite_eq', mul_comm]

/-- Square-integrable exterior forms `L²(Ω; ⋀(ℝ^n))` with `ℓ²`-orthogonal degree norm. -/
abbrev ExteriorFormL2 {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :=
  PiLp 2 (fun _ : Finset (Fin n) ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))

/-- First-order Hilbert Sobolev space `H¹(Ω; ⋀(ℝ^n)) = W^{1,2}(Ω; ⋀(ℝ^n))` of exterior forms. -/
abbrev ExteriorFormH1 {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :=
  PiLp 2 (fun _ : Finset (Fin n) ↦ TauCeti.W1p volume Ω 2)

section DomainSpaces

variable {n : ℕ} {Ω U : Opens (EuclideanSpace ℝ (Fin n))}

/-- Continuous linear value projection `H¹(Ω; ⋀(ℝ^n)) → L²(Ω; ⋀(ℝ^n))`. -/
def exteriorFormH1ValueL : ExteriorFormH1 Ω →L[ℝ] ExteriorFormL2 Ω :=
  piLpFormMapL TauCeti.W1p.value

@[simp, grind =] theorem exteriorFormH1ValueL_apply (F : ExteriorFormH1 Ω) (s : Finset (Fin n)) :
    exteriorFormH1ValueL F s = TauCeti.W1p.value (F s) := by
  rw [exteriorFormH1ValueL, piLpFormMapL_apply]

/-- Continuous linear restriction `H¹(Ω; ⋀(ℝ^n)) → H¹(U; ⋀(ℝ^n))` for `U ≤ Ω`. -/
def restrictExteriorFormH1L (hU : U ≤ Ω) : ExteriorFormH1 Ω →L[ℝ] ExteriorFormH1 U :=
  piLpFormMapL (TauCeti.W1p.restrictL hU)

@[simp, grind =] theorem restrictExteriorFormH1L_apply (hU : U ≤ Ω) (F : ExteriorFormH1 Ω)
    (s : Finset (Fin n)) :
    restrictExteriorFormH1L hU F s = TauCeti.W1p.restrictL hU (F s) := by rfl

/-- Continuous linear restriction `L²(Ω; ⋀(ℝ^n)) → L²(U; ⋀(ℝ^n))` for `U ≤ Ω`. -/
def restrictExteriorFormL2L (hU : U ≤ Ω) : ExteriorFormL2 Ω →L[ℝ] ExteriorFormL2 U :=
  piLpFormMapL (Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
    simpa only [one_smul] using Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hU)))

@[simp, grind =] theorem restrictExteriorFormL2L_apply (hU : U ≤ Ω) (F : ExteriorFormL2 Ω)
    (s : Finset (Fin n)) :
    restrictExteriorFormL2L hU F s = Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
      simpa only [one_smul] using
        Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hU)) (F s) := by rfl

/-- Pointwise fiber representative of `F ∈ ExteriorFormH1 Ω`. -/
def exteriorFormH1ToFun (F : ExteriorFormH1 Ω) (x : EuclideanSpace ℝ (Fin n)) :
    ExteriorFormFiber n :=
  WithLp.toLp 2 (fun s ↦ (TauCeti.W1p.value (F s) : EuclideanSpace ℝ (Fin n) → ℝ) x)

@[simp, grind =] theorem exteriorFormH1ToFun_apply (F : ExteriorFormH1 Ω)
    (x : EuclideanSpace ℝ (Fin n)) (s : Finset (Fin n)) :
    exteriorFormH1ToFun F x s =
      (TauCeti.W1p.value (F s) : EuclideanSpace ℝ (Fin n) → ℝ) x := by rfl

/-- Pointwise fiber representative of `G ∈ ExteriorFormL2 Ω`. -/
def exteriorFormL2ToFun (G : ExteriorFormL2 Ω) (x : EuclideanSpace ℝ (Fin n)) :
    ExteriorFormFiber n := WithLp.toLp 2 (fun s ↦ (G s : EuclideanSpace ℝ (Fin n) → ℝ) x)

@[simp, grind =] theorem exteriorFormL2ToFun_apply (G : ExteriorFormL2 Ω)
    (x : EuclideanSpace ℝ (Fin n)) (s : Finset (Fin n)) :
    exteriorFormL2ToFun G x s = (G s : EuclideanSpace ℝ (Fin n) → ℝ) x := by rfl

/-- Local first-order Sobolev membership `F ∈ H¹_loc(Ω; ⋀(ℝ^n))`: on every relatively compact
open subset `U` with `closure U ⊆ Ω` and `IsCompact (closure U)`, `F` agrees almost everywhere
on `U` with the value component of some `F_U ∈ ExteriorFormH1 U`. -/
def MemExteriorFormH1Loc (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) : Prop :=
  ∀ U : Opens (EuclideanSpace ℝ (Fin n)),
    closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
    IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))) → ∃ F_U : ExteriorFormH1 U,
      ∀ s : Finset (Fin n), (TauCeti.W1p.value (F_U s) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict ↑U] fun x ↦ F x s

@[simp, grind =] theorem memExteriorFormH1Loc_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n} : MemExteriorFormH1Loc Ω F ↔
    ∀ U : Opens (EuclideanSpace ℝ (Fin n)),
      closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
      IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))) → ∃ F_U : ExteriorFormH1 U,
        ∀ s : Finset (Fin n), (TauCeti.W1p.value (F_U s) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
          volume.restrict ↑U] fun x ↦ F x s := by exact Iff.rfl

/-- Local square-integrability `F ∈ L²_loc(Ω; ⋀(ℝ^n))` on relatively compact open subsets of
`Ω`. -/
def MemExteriorFormL2Loc (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) : Prop :=
  ∀ U : Opens (EuclideanSpace ℝ (Fin n)),
    closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
    IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))) → ∃ F_U : ExteriorFormL2 U,
      ∀ s : Finset (Fin n), (F_U s : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑U]
        fun x ↦ F x s

@[simp, grind =] theorem memExteriorFormL2Loc_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n} : MemExteriorFormL2Loc Ω F ↔
    ∀ U : Opens (EuclideanSpace ℝ (Fin n)),
      closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
      IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))) → ∃ F_U : ExteriorFormL2 U,
        ∀ s : Finset (Fin n), (F_U s : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑U]
          fun x ↦ F x s := by exact Iff.rfl

/-- Every global `H¹(Ω; ⋀(ℝ^n))` form belongs to `H¹_loc(Ω; ⋀(ℝ^n))`. -/
theorem memExteriorFormH1Loc_exteriorFormH1ToFun (F : ExteriorFormH1 Ω) :
    MemExteriorFormH1Loc Ω (exteriorFormH1ToFun F) := fun _ hU _ ↦
  let hle : _ ≤ Ω := subset_closure.trans hU
  ⟨restrictExteriorFormH1L hle F, fun s ↦ by
    rw [restrictExteriorFormH1L_apply]; exact TauCeti.W1p.value_restrictL_ae hle (F s)⟩

/-- Every `H¹_loc(Ω; ⋀(ℝ^n))` form belongs to `L²_loc(Ω; ⋀(ℝ^n))`. -/
theorem MemExteriorFormH1Loc.memExteriorFormL2Loc
    {F : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n} (hF : MemExteriorFormH1Loc Ω F) :
    MemExteriorFormL2Loc Ω F := fun U hU hK ↦
  let ⟨F_U, hFU⟩ := hF U hU hK; ⟨exteriorFormH1ValueL F_U, fun s ↦ by simpa using hFU s⟩

end DomainSpaces

end ExteriorFormSpaces

/-! ### Section 2: Exterior Derivative, Codifferential, and Hodge--Dirac Operators -/

section HodgeDiracOperators

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- Weak exterior derivative `d : H¹(Ω; ⋀(ℝ^n)) → L²(Ω; ⋀(ℝ^n))`, defined on each multi-index
`t : Finset (Fin n)` by `(d F)_t = ∑ i ∈ t, ε(i, t) ∂_i F_{t \ {i}}`. -/
def exteriorDerivFormL : ExteriorFormH1 Ω →L[ℝ] ExteriorFormL2 Ω :=
  piLpFormAssembleL fun t : Finset (Fin n) ↦
    ∑ i ∈ t, (TauCeti.ExteriorAlgebra.basisEraseSign i t : ℝ) •
      (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i).comp
        (PiLp.proj 2 (fun _ : Finset (Fin n) ↦ TauCeti.W1p volume Ω 2) (t.erase i))

@[simp, grind =] theorem exteriorDerivFormL_apply (F : ExteriorFormH1 Ω) (t : Finset (Fin n)) :
    exteriorDerivFormL F t = ∑ i ∈ t, (TauCeti.ExteriorAlgebra.basisEraseSign i t : ℝ) •
      TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i (F (t.erase i)) := by
  simp [exteriorDerivFormL]

/-- Weak codifferential `δ : H¹(Ω; ⋀(ℝ^n)) → L²(Ω; ⋀(ℝ^n))`, defined on each multi-index
`s : Finset (Fin n)` by `(δ F)_s = ∑ i ∉ s, ε(i, s) ∂_i F_{s ∪ {i}}` (so `δ = -d*`). -/
def codifferentialFormL : ExteriorFormH1 Ω →L[ℝ] ExteriorFormL2 Ω :=
  piLpFormAssembleL fun s : Finset (Fin n) ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ s),
      (TauCeti.ExteriorAlgebra.basisEraseSign i s : ℝ) •
        (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i).comp
          (PiLp.proj 2 (fun _ : Finset (Fin n) ↦ TauCeti.W1p volume Ω 2) (insert i s))

@[simp, grind =] theorem codifferentialFormL_apply (F : ExteriorFormH1 Ω) (s : Finset (Fin n)) :
    codifferentialFormL F s = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ s),
      (TauCeti.ExteriorAlgebra.basisEraseSign i s : ℝ) •
        TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i (F (insert i s)) := by
  simp [codifferentialFormL]

/-- The positive Hodge--Dirac operator `𝓓⁺ = d + δ : H¹(Ω; ⋀(ℝ^n)) → L²(Ω; ⋀(ℝ^n))`. -/
def hodgeDiracPlusL : ExteriorFormH1 Ω →L[ℝ] ExteriorFormL2 Ω :=
  exteriorDerivFormL + codifferentialFormL

/-- Definitional unfolding of `hodgeDiracPlusL`. -/
theorem hodgeDiracPlusL_def :
    (hodgeDiracPlusL : ExteriorFormH1 Ω →L[ℝ] ExteriorFormL2 Ω) =
      exteriorDerivFormL + codifferentialFormL := by rfl

@[simp, grind =] theorem hodgeDiracPlusL_apply (F : ExteriorFormH1 Ω) :
    hodgeDiracPlusL F = exteriorDerivFormL F + codifferentialFormL F := by rfl

/-- The negative Hodge--Dirac operator `𝓓⁻ = d - δ : H¹(Ω; ⋀(ℝ^n)) → L²(Ω; ⋀(ℝ^n))`. -/
def hodgeDiracMinusL : ExteriorFormH1 Ω →L[ℝ] ExteriorFormL2 Ω :=
  exteriorDerivFormL - codifferentialFormL

/-- Definitional unfolding of `hodgeDiracMinusL`. -/
theorem hodgeDiracMinusL_def :
    (hodgeDiracMinusL : ExteriorFormH1 Ω →L[ℝ] ExteriorFormL2 Ω) =
      exteriorDerivFormL - codifferentialFormL := by rfl

@[simp, grind =] theorem hodgeDiracMinusL_apply (F : ExteriorFormH1 Ω) :
    hodgeDiracMinusL F = exteriorDerivFormL F - codifferentialFormL F := by rfl

/-- Left exterior multiplication `W_i` by the `i`-th coordinate basis covector on
`ExteriorFormFiber n`. -/
def wedgeBasisCLM (i : Fin n) : ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n :=
  piLpMaskedShiftL (fun t : Finset (Fin n) ↦ i ∈ t) (fun t ↦ t.erase i)
    (fun _ _ h₁ h₂ heq ↦ by rw [← Finset.insert_erase h₁, ← Finset.insert_erase h₂, heq])
    (fun t ↦ (TauCeti.ExteriorAlgebra.basisEraseSign i t : ℝ))
    (fun t _ ↦ abs_basisEraseSign_le_one i t)

@[simp, grind =] theorem wedgeBasisCLM_apply (i : Fin n) (α : ExteriorFormFiber n)
    (t : Finset (Fin n)) :
    wedgeBasisCLM i α t =
      if i ∈ t then (TauCeti.ExteriorAlgebra.basisEraseSign i t : ℝ) * α (t.erase i) else 0 := by
  rfl

/-- Left interior contraction `C_i` by the `i`-th coordinate basis vector on
`ExteriorFormFiber n`. -/
def contractBasisCLM (i : Fin n) : ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n :=
  piLpMaskedShiftL (fun s : Finset (Fin n) ↦ i ∉ s) (fun s ↦ insert i s)
    (fun _ _ h₁ h₂ heq ↦ by rw [← Finset.erase_insert h₁, ← Finset.erase_insert h₂, heq])
    (fun s ↦ (TauCeti.ExteriorAlgebra.basisEraseSign i s : ℝ))
    (fun s _ ↦ abs_basisEraseSign_le_one i s)

@[simp, grind =] theorem contractBasisCLM_apply (i : Fin n) (α : ExteriorFormFiber n)
    (s : Finset (Fin n)) :
    contractBasisCLM i α s =
      if i ∉ s then (TauCeti.ExteriorAlgebra.basisEraseSign i s : ℝ) * α (insert i s) else 0 := by
  rfl

/-- Adjunction identity between contraction and exterior multiplication:
`⟪C_i α, β⟫ = ⟪α, W_i β⟫`. -/
theorem inner_contractBasisCLM_eq_inner_wedgeBasisCLM (i : Fin n)
    (α β : ExteriorFormFiber n) : ⟪contractBasisCLM i α, β⟫_ℝ = ⟪α, wedgeBasisCLM i β⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply,
    show (∑ s : Finset (Fin n), ⟪contractBasisCLM i α s, β s⟫_ℝ) = ∑ s ∈ Finset.univ.filter
        (fun s : Finset (Fin n) ↦ i ∉ s), (TauCeti.ExteriorAlgebra.basisEraseSign i s : ℝ) *
        (α (insert i s) * β s) from by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [contractBasisCLM_apply]
      split_ifs <;> simp [RCLike.inner_apply, mul_comm, mul_left_comm, mul_assoc],
    show (∑ t : Finset (Fin n), ⟪α t, wedgeBasisCLM i β t⟫_ℝ) = ∑ t ∈ Finset.univ.filter
        (fun t : Finset (Fin n) ↦ i ∈ t), (TauCeti.ExteriorAlgebra.basisEraseSign i t : ℝ) *
        (α t * β (t.erase i)) from by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [wedgeBasisCLM_apply]
      split_ifs <;> simp [RCLike.inner_apply, mul_comm, mul_assoc]]
  refine Finset.sum_nbij' (fun s ↦ insert i s) (fun t ↦ t.erase i) (fun _ _ ↦ by simp_all)
    (fun _ _ ↦ by simp_all) (fun _ hs ↦ Finset.erase_insert (Finset.mem_filter.mp hs).2)
    (fun _ ht ↦ Finset.insert_erase (Finset.mem_filter.mp ht).2) fun _ hs ↦ by
    rw [basisEraseSign_insert_of_notMem (Finset.mem_filter.mp hs).2,
      Finset.erase_insert (Finset.mem_filter.mp hs).2]

private lemma exteriorFormFiberEquiv_wedgeBasisCLM (i : Fin n) (α : ExteriorFormFiber n) :
    exteriorFormFiberEquiv n (wedgeBasisCLM i α) = ExteriorAlgebra.ι ℝ
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis i) * exteriorFormFiberEquiv n α := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [exteriorFormFiberEquiv_apply, exteriorFormFiberEquiv_apply, Finset.mul_sum,
    show (∑ t : Finset (Fin n), wedgeBasisCLM i α t • b.ExteriorAlgebra t) =
        ∑ t ∈ Finset.univ.filter (fun t : Finset (Fin n) ↦ i ∈ t), α (t.erase i) •
          ((TauCeti.ExteriorAlgebra.basisEraseSign i t : ℝ) • b.ExteriorAlgebra t) from by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [wedgeBasisCLM_apply]
      split_ifs <;> [rw [mul_smul, smul_smul, mul_comm, ← smul_smul]; simp],
    show (∑ s : Finset (Fin n), ExteriorAlgebra.ι ℝ (b i) * (α s • b.ExteriorAlgebra s)) =
        ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ i ∉ s), α s •
          ((TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℝ) •
            b.ExteriorAlgebra (insert i s)) from by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_smul_comm, TauCeti.ExteriorAlgebra.ι_mul_basis]
      split_ifs <;> simp [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]]
  exact Finset.sum_nbij' (fun t ↦ t.erase i) (fun s ↦ insert i s) (fun _ _ ↦ by simp_all)
    (fun _ _ ↦ by simp_all) (fun _ ht ↦ Finset.insert_erase (Finset.mem_filter.mp ht).2)
    (fun _ hs ↦ Finset.erase_insert (Finset.mem_filter.mp hs).2)
    (fun _ ht ↦ by rw [Finset.insert_erase (Finset.mem_filter.mp ht).2])

/-- Anticommutation relation `W_i W_j + W_j W_i = 0` for left exterior multiplication. -/
theorem wedgeBasisCLM_anticomm (i j : Fin n) (α : ExteriorFormFiber n) :
    wedgeBasisCLM i (wedgeBasisCLM j α) + wedgeBasisCLM j (wedgeBasisCLM i α) = 0 := by
  apply (exteriorFormFiberEquiv n).injective
  simp_rw [map_add, map_zero, exteriorFormFiberEquiv_wedgeBasisCLM, ← mul_assoc]
  rw [← add_mul]; let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hsq := ExteriorAlgebra.ι_sq_zero (R := ℝ) (b i + b j)
  simp only [map_add, add_mul, mul_add, ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at hsq
  rw [(add_comm _ _).trans hsq, zero_mul]

/-- Anticommutation relation `C_i C_j + C_j C_i = 0` for left contraction. -/
theorem contractBasisCLM_anticomm (i j : Fin n) (α : ExteriorFormFiber n) :
    contractBasisCLM i (contractBasisCLM j α) +
      contractBasisCLM j (contractBasisCLM i α) = 0 := by
  refine ext_inner_right ℝ fun η ↦ ?_
  simp only [inner_add_left, inner_zero_left, inner_contractBasisCLM_eq_inner_wedgeBasisCLM]
  rw [← inner_add_right, add_comm, wedgeBasisCLM_anticomm, inner_zero_right]

private def smoothFormDiffOp (A : Fin n → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n)) :
    𝓓(Ω, ExteriorFormFiber n) →L[ℝ] 𝓓(Ω, ExteriorFormFiber n) :=
  ∑ i : Fin n, (TestFunction.postcompCLM (n := ⊤) (A i)).comp
    (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ (EuclideanSpace.single i (1 : ℝ)))

private lemma smoothFormDiffOp_apply (A : Fin n → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n))
    (φ : 𝓓(Ω, ExteriorFormFiber n)) (x : EuclideanSpace ℝ (Fin n)) (s : Finset (Fin n)) :
    smoothFormDiffOp A φ x s = ∑ i : Fin n, A i (lineDeriv ℝ
      (φ : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) x
      (EuclideanSpace.single i (1 : ℝ))) s := by
  have hsum : (smoothFormDiffOp A φ : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) x =
      ∑ i : Fin n, A i (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) x
        (EuclideanSpace.single i 1)) := by simp [smoothFormDiffOp, TestFunction.postcompCLM_apply]
  rw [hsum]; simp [WithLp.ofLp_sum, Finset.sum_apply]

private lemma lineDeriv_coord_testFunction (φ : 𝓓(Ω, ExteriorFormFiber n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (s : Finset (Fin n)) :
    lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) x
      (EuclideanSpace.single i (1 : ℝ)) s =
    lineDeriv ℝ (fun y ↦ φ y s) x (EuclideanSpace.single i (1 : ℝ)) := by
  have hdiff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) x :=
    φ.contDiff.contDiffAt.differentiableAt (by simp)
  rw [(hdiff.hasFDerivAt.hasLineDerivAt _).lineDeriv]
  exact (((PiLp.proj 2 (fun _ : Finset (Fin n) ↦ ℝ) s : ExteriorFormFiber n →L[ℝ]
    ℝ).hasFDerivAt.comp x hdiff.hasFDerivAt).hasLineDerivAt _).lineDeriv.symm

/-- Smooth exterior derivative `d : 𝓓(Ω, ⋀(ℝ^n)) →L[ℝ] 𝓓(Ω, ⋀(ℝ^n))` on compactly supported
smooth differential forms. -/
def smoothExteriorDeriv : 𝓓(Ω, ExteriorFormFiber n) →L[ℝ] 𝓓(Ω, ExteriorFormFiber n) :=
  smoothFormDiffOp wedgeBasisCLM

/-- Pointwise evaluation of `smoothExteriorDeriv` on a multi-index `t : Finset (Fin n)`. -/
theorem smoothExteriorDeriv_apply (φ : 𝓓(Ω, ExteriorFormFiber n))
    (x : EuclideanSpace ℝ (Fin n)) (t : Finset (Fin n)) :
    smoothExteriorDeriv φ x t = ∑ i ∈ t, (TauCeti.ExteriorAlgebra.basisEraseSign i t : ℝ) *
      lineDeriv ℝ (fun y ↦ φ y (t.erase i)) x (EuclideanSpace.single i (1 : ℝ)) := by
  rw [smoothExteriorDeriv, smoothFormDiffOp_apply,
    show (∑ i ∈ t, (TauCeti.ExteriorAlgebra.basisEraseSign i t : ℝ) * lineDeriv ℝ
        (fun y ↦ φ y (t.erase i)) x (EuclideanSpace.single i 1)) = ∑ i : Fin n, if i ∈ t then
      (TauCeti.ExteriorAlgebra.basisEraseSign i t : ℝ) * lineDeriv ℝ (fun y ↦ φ y (t.erase i)) x
        (EuclideanSpace.single i 1) else 0 from by
      rw [← Finset.sum_filter]; exact (Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl).symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [wedgeBasisCLM, piLpMaskedShiftL_apply]; split_ifs <;>
    [rw [lineDeriv_coord_testFunction]; rfl]

/-- Smooth codifferential `δ : 𝓓(Ω, ⋀(ℝ^n)) →L[ℝ] 𝓓(Ω, ⋀(ℝ^n))` on compactly supported smooth
differential forms (`δ = -d*`). -/
def smoothCodifferential : 𝓓(Ω, ExteriorFormFiber n) →L[ℝ] 𝓓(Ω, ExteriorFormFiber n) :=
  smoothFormDiffOp contractBasisCLM

/-- Pointwise evaluation of `smoothCodifferential` on a multi-index `s : Finset (Fin n)`. -/
theorem smoothCodifferential_apply (φ : 𝓓(Ω, ExteriorFormFiber n))
    (x : EuclideanSpace ℝ (Fin n)) (s : Finset (Fin n)) :
    smoothCodifferential φ x s = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ s),
      (TauCeti.ExteriorAlgebra.basisEraseSign i s : ℝ) *
        lineDeriv ℝ (fun y ↦ φ y (insert i s)) x (EuclideanSpace.single i (1 : ℝ)) := by
  rw [smoothCodifferential, smoothFormDiffOp_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [contractBasisCLM, piLpMaskedShiftL_apply]; split_ifs <;>
    [rfl; rw [lineDeriv_coord_testFunction]]

/-- Positive smooth Hodge--Dirac operator `𝓓⁺ = d + δ : 𝓓(Ω, ⋀(ℝ^n)) →L[ℝ] 𝓓(Ω, ⋀(ℝ^n))`. -/
def smoothHodgeDiracPlus : 𝓓(Ω, ExteriorFormFiber n) →L[ℝ] 𝓓(Ω, ExteriorFormFiber n) :=
  smoothExteriorDeriv + smoothCodifferential

@[simp, grind =] theorem smoothHodgeDiracPlus_apply (φ : 𝓓(Ω, ExteriorFormFiber n)) :
    smoothHodgeDiracPlus φ = smoothExteriorDeriv φ + smoothCodifferential φ := by rfl

/-- Negative smooth Hodge--Dirac operator `𝓓⁻ = d - δ : 𝓓(Ω, ⋀(ℝ^n)) →L[ℝ] 𝓓(Ω, ⋀(ℝ^n))`. -/
def smoothHodgeDiracMinus : 𝓓(Ω, ExteriorFormFiber n) →L[ℝ] 𝓓(Ω, ExteriorFormFiber n) :=
  smoothExteriorDeriv - smoothCodifferential

@[simp, grind =] theorem smoothHodgeDiracMinus_apply (φ : 𝓓(Ω, ExteriorFormFiber n)) :
    smoothHodgeDiracMinus φ = smoothExteriorDeriv φ - smoothCodifferential φ := by rfl

private lemma lineDeriv_lineDeriv_comm_of_contDiff
    {f : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (v w x : EuclideanSpace ℝ (Fin n)) :
    lineDeriv ℝ (fun y ↦ lineDeriv ℝ f y w) x v =
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ f y v) x w := by
  have h1 : ∀ u y, lineDeriv ℝ f y u = fderiv ℝ f y u := fun u y ↦
    (hf.contDiffAt.differentiableAt (by simp)).lineDeriv_eq_fderiv
  simp_rw [h1]
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by simp)).contDiffAt.differentiableAt (by simp)
  have hfd (u) : HasFDerivAt (fun y ↦ fderiv ℝ f y u) ((fderiv ℝ (fderiv ℝ f) x).flip u) x := by
    simpa using hdf2.hasFDerivAt.clm_apply (hasFDerivAt_const u x)
  rw [(hfd w).differentiableAt.lineDeriv_eq_fderiv, (hfd v).differentiableAt.lineDeriv_eq_fderiv,
    (hfd w).fderiv, (hfd v).fderiv, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.flip_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

private lemma nilpotent_sum_of_anticomm
    (A : Fin n → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n))
    (hanti : ∀ i j α, A i (A j α) + A j (A i α) = 0) (φ : 𝓓(Ω, ExteriorFormFiber n)) :
    smoothFormDiffOp A (smoothFormDiffOp A φ) = 0 := by
  ext x : 1
  let D (j : Fin n) := TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ (EuclideanSpace.single j 1) φ
  have hD (j : Fin n) : (D j : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) = fun y ↦ lineDeriv
      ℝ (φ : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) y (EuclideanSpace.single j 1) :=
    TestFunction.coe_lineDerivCLM φ le_top _
  have hg (j : Fin n) : HasFDerivAt (fun y ↦ A j (D j y)) ((A j).comp
      (fderiv ℝ (D j : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) x)) x :=
    (A j).hasFDerivAt.comp x ((D j).contDiff.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  set S : ExteriorFormFiber n := ∑ i : Fin n, ∑ j : Fin n, A i (A j (lineDeriv ℝ
    (D j : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) x (EuclideanSpace.single i 1)))
  have hval : (smoothFormDiffOp A (smoothFormDiffOp A φ) :
      EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) x = S := by
    rw [smoothFormDiffOp, sum_apply, testFunction_sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, TestFunction.postcompCLM_apply, Function.comp_apply,
      TestFunction.lineDerivCLM_apply_of_le le_top]
    have hinner : ((smoothFormDiffOp A φ : 𝓓(Ω, ExteriorFormFiber n)) :
        EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) = ∑ j : Fin n, fun y ↦ A j (D j y) := by
      ext y; simp [smoothFormDiffOp, sum_apply, D, TestFunction.postcompCLM_apply]
    dsimp only [smoothFormDiffOp] at hinner
    rw [hinner, ((HasFDerivAt.sum fun j _ ↦ hg j).hasLineDerivAt _).lineDeriv]
    simp only [sum_apply, ContinuousLinearMap.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← ((D j).contDiff.contDiffAt.differentiableAt (by simp)).lineDeriv_eq_fderiv]
  have hsum2 : S + S = 0 := by
    have hswap : S = ∑ i : Fin n, ∑ j : Fin n, A j (A i (lineDeriv ℝ
        (D j : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) x (EuclideanSpace.single i 1))) := by
      dsimp only [S]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [hD, lineDeriv_lineDeriv_comm_of_contDiff φ.contDiff]
    conv_lhs => arg 2; rw [hswap]
    dsimp only [S]; simp_rw [← Finset.sum_add_distrib, hanti, Finset.sum_const_zero]
  rw [hval, FunLike.coe_zero, Pi.zero_apply]
  exact smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0) (by simpa [two_smul] using hsum2)

/-- **Nilpotency of the exterior derivative**: `d (d φ) = 0`. -/
@[simp] theorem smoothExteriorDeriv_smoothExteriorDeriv (φ : 𝓓(Ω, ExteriorFormFiber n)) :
    smoothExteriorDeriv (smoothExteriorDeriv φ) = 0 :=
  nilpotent_sum_of_anticomm wedgeBasisCLM wedgeBasisCLM_anticomm φ

/-- **Nilpotency of the codifferential**: `δ (δ φ) = 0`. -/
@[simp] theorem smoothCodifferential_smoothCodifferential (φ : 𝓓(Ω, ExteriorFormFiber n)) :
    smoothCodifferential (smoothCodifferential φ) = 0 :=
  nilpotent_sum_of_anticomm contractBasisCLM contractBasisCLM_anticomm φ

/-- **Anticommutation of `𝓓⁺` and `𝓓⁻`**: `𝓓⁻ (𝓓⁺ φ) = -𝓓⁺ (𝓓⁻ φ)`. -/
theorem smoothHodgeDiracMinus_smoothHodgeDiracPlus (φ : 𝓓(Ω, ExteriorFormFiber n)) :
    smoothHodgeDiracMinus (smoothHodgeDiracPlus φ) =
      -smoothHodgeDiracPlus (smoothHodgeDiracMinus φ) := by
  simp only [smoothHodgeDiracPlus_apply, smoothHodgeDiracMinus_apply, map_add, map_sub,
    smoothExteriorDeriv_smoothExteriorDeriv, smoothCodifferential_smoothCodifferential]; abel

/-- **Hodge--Laplacian identity for `(𝓓⁺)²`**: `𝓓⁺ (𝓓⁺ φ) = d (δ φ) + δ (d φ)`. -/
theorem smoothHodgeDiracPlus_smoothHodgeDiracPlus (φ : 𝓓(Ω, ExteriorFormFiber n)) :
    smoothHodgeDiracPlus (smoothHodgeDiracPlus φ) =
      smoothExteriorDeriv (smoothCodifferential φ) +
        smoothCodifferential (smoothExteriorDeriv φ) := by
  simp only [smoothHodgeDiracPlus_apply, map_add,
    smoothExteriorDeriv_smoothExteriorDeriv, smoothCodifferential_smoothCodifferential]; abel

/-- **Hodge--Laplacian identity for `-(𝓓⁻)²`**: `-𝓓⁻ (𝓓⁻ φ) = d (δ φ) + δ (d φ)`. -/
theorem neg_smoothHodgeDiracMinus_smoothHodgeDiracMinus (φ : 𝓓(Ω, ExteriorFormFiber n)) :
    -smoothHodgeDiracMinus (smoothHodgeDiracMinus φ) =
      smoothExteriorDeriv (smoothCodifferential φ) +
        smoothCodifferential (smoothExteriorDeriv φ) := by
  simp only [smoothHodgeDiracMinus_apply, map_sub,
    smoothExteriorDeriv_smoothExteriorDeriv, smoothCodifferential_smoothCodifferential]; abel

private lemma setIntegral_w1pPartialDerivL_mul_testFunction (u : TauCeti.W1p volume Ω 2)
    (i : Fin n) (ψ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i u x * ψ x =
    -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), TauCeti.W1p.value u x *
      lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single i (1 : ℝ)) := by
  obtain ⟨_, hL⟩ := ψ.contDiff.lipschitzWith_of_hasCompactSupport ψ.hasCompactSupport (by simp)
  have hibp := TauCeti.W1p.setIntegral_lineDeriv_mul_value_eq_neg (by simp) u hL
    ψ.hasCompactSupport ψ.tsupport_subset (EuclideanSpace.single i (1 : ℝ))
  rw [integral_congr_ae (by
    filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae (Ω := Ω) i u] with x hx
    rw [hx, mul_comm])]
  simpa only [mul_comm (TauCeti.W1p.value u _)] using neg_eq_iff_eq_neg.mp hibp.symm

private lemma integrable_lp_mul_testFunction
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (ψ : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ (g : EuclideanSpace ℝ (Fin n) → ℝ) x * ψ x) (volume.restrict ↑Ω) :=
  (Lp.memLp g).integrable_mul (TauCeti.memLp_testFunction 2 ψ)

private def coordTestFunction (φ : 𝓓(Ω, ExteriorFormFiber n)) (s : Finset (Fin n)) : 𝓓(Ω, ℝ) :=
  TestFunction.postcompCLM (n := ⊤)
    (PiLp.proj 2 (fun _ : Finset (Fin n) ↦ ℝ) s : ExteriorFormFiber n →L[ℝ] ℝ) φ

private lemma coe_coordTestFunction (φ : 𝓓(Ω, ExteriorFormFiber n)) (s : Finset (Fin n)) :
    (coordTestFunction φ s : EuclideanSpace ℝ (Fin n) → ℝ) = fun y ↦ φ y s :=
  funext fun _ ↦ by simp [coordTestFunction, TestFunction.postcompCLM_apply]

private lemma inner_exteriorFormL2ToFun_eq_sum (G : ExteriorFormL2 Ω)
    (φ : 𝓓(Ω, ExteriorFormFiber n)) : (fun x ↦ ⟪exteriorFormL2ToFun G x, φ x⟫_ℝ) =
    fun x ↦ ∑ s : Finset (Fin n), (G s : EuclideanSpace ℝ (Fin n) → ℝ) x *
      coordTestFunction φ s x := funext fun x ↦ by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [exteriorFormL2ToFun_apply, RCLike.inner_apply, conj_trivial, mul_comm]; rfl

private lemma integrable_exteriorFormL2_inner_testFunction (G : ExteriorFormL2 Ω)
    (φ : 𝓓(Ω, ExteriorFormFiber n)) :
    Integrable (fun x ↦ ⟪exteriorFormL2ToFun G x, φ x⟫_ℝ) (volume.restrict ↑Ω) :=
  (inner_exteriorFormL2ToFun_eq_sum G φ) ▸ integrable_finsetSum Finset.univ fun s _ ↦
    integrable_lp_mul_testFunction (G s) (coordTestFunction φ s)

private lemma setIntegral_exteriorFormL2_inner_testFunction (G : ExteriorFormL2 Ω)
    (φ : 𝓓(Ω, ExteriorFormFiber n)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪exteriorFormL2ToFun G x, φ x⟫_ℝ =
    ∑ s : Finset (Fin n), ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (G s : EuclideanSpace ℝ (Fin n) → ℝ) x * coordTestFunction φ s x :=
  (inner_exteriorFormL2ToFun_eq_sum G φ) ▸ integral_finsetSum Finset.univ fun s _ ↦
    integrable_lp_mul_testFunction (G s) (coordTestFunction φ s)

private lemma exteriorFormH1ToFun_eq_l2 (F : ExteriorFormH1 Ω) :
    exteriorFormH1ToFun F = exteriorFormL2ToFun (exteriorFormH1ValueL F) := funext fun _ ↦
  PiLp.ext fun _ ↦ by
    rw [exteriorFormH1ToFun_apply, exteriorFormL2ToFun_apply, exteriorFormH1ValueL_apply]

private lemma setIntegral_sum_w1pPartialDerivL_mul (idx : Finset (Fin n)) (c : Fin n → ℝ)
    (u : Fin n → TauCeti.W1p volume Ω 2) (ψ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ((∑ i ∈ idx, c i •
        TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i (u i) : Lp ℝ 2 (volume.restrict ↑Ω)) :
      EuclideanSpace ℝ (Fin n) → ℝ) x * ψ x = ∑ i ∈ idx, c i * ∫ x in (Ω : Set
      (EuclideanSpace ℝ (Fin n))), TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i (u i) x * ψ x := by
  have hae : (fun x ↦ ((∑ i ∈ idx, c i • TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i (u i) :
        Lp ℝ 2 (volume.restrict ↑Ω)) : EuclideanSpace ℝ (Fin n) → ℝ) x * ψ x) =ᵐ[
      volume.restrict ↑Ω] fun x ↦ ∑ i ∈ idx,
        c i * (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i (u i) x * ψ x) := by
    filter_upwards [Lp.coeFn_fun_finsetSum idx fun i ↦ c i • TauCeti.PDE.w1pPartialDerivL
        (Ω := Ω) i (u i), Filter.eventually_all.mpr fun i ↦ Lp.coeFn_smul (c i)
        (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i (u i))] with x hs hm
    rw [hs, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hm i, Pi.smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae hae, integral_finsetSum idx fun _ _ ↦
    (integrable_lp_mul_testFunction _ ψ).const_mul _]
  exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _

private lemma setIntegral_w1p_mul_sum_lineDeriv (idx : Finset (Fin n)) (c : Fin n → ℝ)
    (u : TauCeti.W1p volume Ω 2) (φ : 𝓓(Ω, ExteriorFormFiber n)) (σ : Fin n → Finset (Fin n)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), TauCeti.W1p.value u x * (∑ i ∈ idx, c i *
        lineDeriv ℝ (fun y ↦ φ y (σ i)) x (EuclideanSpace.single i (1 : ℝ))) = ∑ i ∈ idx, c i *
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), TauCeti.W1p.value u x *
        lineDeriv ℝ (fun y ↦ φ y (σ i)) x (EuclideanSpace.single i (1 : ℝ)) := by
  have hint (i : Fin n) : Integrable (fun x ↦ TauCeti.W1p.value u x * lineDeriv ℝ
      (fun y ↦ φ y (σ i)) x (EuclideanSpace.single i 1)) (volume.restrict ↑Ω) :=
    (integrable_lp_mul_testFunction (TauCeti.W1p.value u) (TestFunction.lineDerivCLM (n := ⊤)
      (k := ⊤) ℝ (EuclideanSpace.single i (1 : ℝ)) (coordTestFunction φ (σ i)))).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [coe_coordTestFunction])
  simp_rw [Finset.mul_sum, mul_left_comm (TauCeti.W1p.value u _)]
  rw [integral_finsetSum idx fun i _ ↦ (hint i).const_mul _]
  exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _

private lemma sum_sign_erase_eq_sum_sign_insert
    (K : Finset (Fin n) → Finset (Fin n) → Fin n → ℝ) : (∑ t : Finset (Fin n), ∑ i ∈ t,
      (TauCeti.ExteriorAlgebra.basisEraseSign i t : ℝ) * K (t.erase i) t i) =
    ∑ s : Finset (Fin n), ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ s),
      (TauCeti.ExteriorAlgebra.basisEraseSign i s : ℝ) * K s (insert i s) i := by
  classical
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.1.erase p.2, p.2⟩) (fun q ↦ ⟨insert q.2 q.1, q.2⟩)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun p hp ↦ Sigma.ext
      (Finset.insert_erase (Finset.mem_sigma.mp hp).2) (heq_of_eq rfl)) (fun q hq ↦ Sigma.ext
      (Finset.erase_insert (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2)
      (heq_of_eq rfl)) fun p hp ↦ by
    have hp2 := (Finset.mem_sigma.mp hp).2
    rw [Finset.insert_erase hp2, show TauCeti.ExteriorAlgebra.basisEraseSign p.2 p.1 =
      TauCeti.ExteriorAlgebra.basisEraseSign p.2 (p.1.erase p.2) from by
        conv_lhs => rw [← Finset.insert_erase hp2]
        exact basisEraseSign_insert_of_notMem (Finset.notMem_erase p.2 p.1)]

private lemma integral_inner_exteriorDerivFormL_eq_neg (F : ExteriorFormH1 Ω)
    (φ : 𝓓(Ω, ExteriorFormFiber n)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪exteriorFormL2ToFun (exteriorDerivFormL F) x, φ x⟫_ℝ = -∫ x in (Ω : Set
      (EuclideanSpace ℝ (Fin n))), ⟪exteriorFormH1ToFun F x, smoothCodifferential φ x⟫_ℝ := by
  rw [exteriorFormH1ToFun_eq_l2, setIntegral_exteriorFormL2_inner_testFunction,
    setIntegral_exteriorFormL2_inner_testFunction]
  simp_rw [exteriorDerivFormL_apply, exteriorFormH1ValueL_apply,
    setIntegral_sum_w1pPartialDerivL_mul, setIntegral_w1pPartialDerivL_mul_testFunction, mul_neg,
    Finset.sum_neg_distrib, coe_coordTestFunction, show ∀ s : Finset (Fin n), ∫ x in (Ω : Set
      (EuclideanSpace ℝ (Fin n))), TauCeti.W1p.value (F s) x * smoothCodifferential φ x s =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ s), (TauCeti.ExteriorAlgebra.basisEraseSign
        i s : ℝ) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), TauCeti.W1p.value (F s) x *
          lineDeriv ℝ (fun y ↦ φ y (insert i s)) x (EuclideanSpace.single i 1) from fun s ↦ by
      simpa only [smoothCodifferential_apply] using setIntegral_w1p_mul_sum_lineDeriv
        (Finset.univ.filter (fun i : Fin n ↦ i ∉ s))
        (fun i ↦ (TauCeti.ExteriorAlgebra.basisEraseSign i s : ℝ)) (F s) φ (fun i ↦ insert i s)]
  exact congrArg Neg.neg (sum_sign_erase_eq_sum_sign_insert fun a b i ↦
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), TauCeti.W1p.value (F a) x *
      lineDeriv ℝ (fun y ↦ φ y b) x (EuclideanSpace.single i 1))

private lemma integral_inner_codifferentialFormL_eq_neg (F : ExteriorFormH1 Ω)
    (φ : 𝓓(Ω, ExteriorFormFiber n)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪exteriorFormL2ToFun (codifferentialFormL F) x, φ x⟫_ℝ = -∫ x in (Ω : Set
      (EuclideanSpace ℝ (Fin n))), ⟪exteriorFormH1ToFun F x, smoothExteriorDeriv φ x⟫_ℝ := by
  rw [exteriorFormH1ToFun_eq_l2, setIntegral_exteriorFormL2_inner_testFunction,
    setIntegral_exteriorFormL2_inner_testFunction]
  simp_rw [codifferentialFormL_apply, exteriorFormH1ValueL_apply,
    setIntegral_sum_w1pPartialDerivL_mul, setIntegral_w1pPartialDerivL_mul_testFunction, mul_neg,
    Finset.sum_neg_distrib, coe_coordTestFunction, show ∀ t : Finset (Fin n), ∫ x in (Ω : Set
      (EuclideanSpace ℝ (Fin n))), TauCeti.W1p.value (F t) x * smoothExteriorDeriv φ x t =
      ∑ i ∈ t, (TauCeti.ExteriorAlgebra.basisEraseSign i t : ℝ) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), TauCeti.W1p.value (F t) x *
          lineDeriv ℝ (fun y ↦ φ y (t.erase i)) x (EuclideanSpace.single i 1) from fun t ↦ by
      simpa only [smoothExteriorDeriv_apply] using setIntegral_w1p_mul_sum_lineDeriv t
        (fun i ↦ (TauCeti.ExteriorAlgebra.basisEraseSign i t : ℝ)) (F t) φ (fun i ↦ t.erase i)]
  exact congrArg Neg.neg (sum_sign_erase_eq_sum_sign_insert fun a b i ↦
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), TauCeti.W1p.value (F b) x *
      lineDeriv ℝ (fun y ↦ φ y a) x (EuclideanSpace.single i 1)).symm

private lemma ae_exteriorFormL2ToFun_add_sub (F G : ExteriorFormL2 Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      exteriorFormL2ToFun (F + G) x = exteriorFormL2ToFun F x + exteriorFormL2ToFun G x ∧
      exteriorFormL2ToFun (F - G) x = exteriorFormL2ToFun F x - exteriorFormL2ToFun G x := by
  have h1 (s : Finset (Fin n)) := (Lp.coeFn_add (F s) (G s)).and (Lp.coeFn_sub (F s) (G s))
  filter_upwards [Filter.eventually_all.mpr h1] with x hx
  exact ⟨PiLp.ext fun s ↦ by simpa [PiLp.add_apply] using (hx s).1,
    PiLp.ext fun s ↦ by simpa [PiLp.sub_apply] using (hx s).2⟩

/-- **Formal skew-adjointness of `𝓓⁺ = d + δ`** against compactly supported smooth test forms:
`∫ x in Ω, ⟪𝓓⁺ F x, φ x⟫ = -∫ x in Ω, ⟪F x, 𝓓⁺ φ x⟫`. -/
theorem integral_inner_hodgeDiracPlusL_eq_neg (F : ExteriorFormH1 Ω)
    (φ : 𝓓(Ω, ExteriorFormFiber n)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪exteriorFormL2ToFun (hodgeDiracPlusL F) x, φ x⟫_ℝ =
    -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪exteriorFormH1ToFun F x, smoothHodgeDiracPlus φ x⟫_ℝ := by
  have hlhs : (fun x ↦ ⟪exteriorFormL2ToFun (hodgeDiracPlusL F) x, φ x⟫_ℝ) =ᵐ[volume.restrict ↑Ω]
      fun x ↦ ⟪exteriorFormL2ToFun (exteriorDerivFormL F) x, φ x⟫_ℝ +
        ⟪exteriorFormL2ToFun (codifferentialFormL F) x, φ x⟫_ℝ :=
    (ae_exteriorFormL2ToFun_add_sub (exteriorDerivFormL F) (codifferentialFormL F)).mono fun
      _ ⟨h, _⟩ ↦ by rw [hodgeDiracPlusL_apply]; dsimp only; rw [h, inner_add_left]
  rw [integral_congr_ae hlhs, integral_add (integrable_exteriorFormL2_inner_testFunction _ φ)
      (integrable_exteriorFormL2_inner_testFunction _ φ),
    integral_inner_exteriorDerivFormL_eq_neg, integral_inner_codifferentialFormL_eq_neg,
    exteriorFormH1ToFun_eq_l2]
  simp_rw [smoothHodgeDiracPlus_apply, FunLike.coe_add, Pi.add_apply, inner_add_right]
  rw [integral_add (integrable_exteriorFormL2_inner_testFunction _ _)
    (integrable_exteriorFormL2_inner_testFunction _ _)]; ring

/-- **Formal self-adjointness of `𝓓⁻ = d - δ`** against compactly supported smooth test forms:
`∫ x in Ω, ⟪𝓓⁻ F x, φ x⟫ = ∫ x in Ω, ⟪F x, 𝓓⁻ φ x⟫`. -/
theorem integral_inner_hodgeDiracMinusL_eq (F : ExteriorFormH1 Ω)
    (φ : 𝓓(Ω, ExteriorFormFiber n)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪exteriorFormL2ToFun (hodgeDiracMinusL F) x, φ x⟫_ℝ =
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪exteriorFormH1ToFun F x, smoothHodgeDiracMinus φ x⟫_ℝ := by
  have hlhs : (fun x ↦ ⟪exteriorFormL2ToFun (hodgeDiracMinusL F) x, φ x⟫_ℝ) =ᵐ[volume.restrict ↑Ω]
      fun x ↦ ⟪exteriorFormL2ToFun (exteriorDerivFormL F) x, φ x⟫_ℝ -
        ⟪exteriorFormL2ToFun (codifferentialFormL F) x, φ x⟫_ℝ :=
    (ae_exteriorFormL2ToFun_add_sub (exteriorDerivFormL F) (codifferentialFormL F)).mono fun
      _ ⟨_, h⟩ ↦ by rw [hodgeDiracMinusL_apply]; dsimp only; rw [h, inner_sub_left]
  rw [integral_congr_ae hlhs, integral_sub (integrable_exteriorFormL2_inner_testFunction _ φ)
      (integrable_exteriorFormL2_inner_testFunction _ φ),
    integral_inner_exteriorDerivFormL_eq_neg, integral_inner_codifferentialFormL_eq_neg,
    exteriorFormH1ToFun_eq_l2]
  simp_rw [smoothHodgeDiracMinus_apply, FunLike.coe_sub, Pi.sub_apply, inner_sub_right]
  rw [integral_sub (integrable_exteriorFormL2_inner_testFunction _ _)
    (integrable_exteriorFormL2_inner_testFunction _ _)]; ring

end HodgeDiracOperators

/-! ### Section 3: Dirac--Beltrami Equation, Cayley Contraction, and Hodge Equivalence -/

section DiracBeltramiAndCayley

variable {n : ℕ}

/-- Uniform ellipticity (strict contractivity) of a measurable Beltrami operator field
`M : ℝ^n → (⋀(ℝ^n) →L[ℝ] ⋀(ℝ^n))` on `Ω` with ellipticity bound `M₀ ∈ [0, 1)`. -/
def IsUniformlyEllipticBeltramiCoeff (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (M : EuclideanSpace ℝ (Fin n) → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n))
    (M₀ : ℝ) : Prop :=
  0 ≤ M₀ ∧ M₀ < 1 ∧ ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖M x‖ ≤ M₀

@[simp, grind =] theorem isUniformlyEllipticBeltramiCoeff_iff
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {M : EuclideanSpace ℝ (Fin n) →
      (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n)} {M₀ : ℝ} :
    IsUniformlyEllipticBeltramiCoeff Ω M M₀ ↔ 0 ≤ M₀ ∧ M₀ < 1 ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖M x‖ ≤ M₀ := by exact Iff.rfl

/-- Global `H¹` solution predicate for the Dirac--Beltrami equation `𝓓⁻ F = M 𝓓⁺ F` on `Ω`. -/
def IsDiracBeltramiSol (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (M : EuclideanSpace ℝ (Fin n) → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n))
    (F : ExteriorFormH1 Ω) : Prop :=
  ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
    exteriorFormL2ToFun (hodgeDiracMinusL F) x = M x (exteriorFormL2ToFun (hodgeDiracPlusL F) x)

@[simp, grind =] theorem isDiracBeltramiSol_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n)}
    {F : ExteriorFormH1 Ω} : IsDiracBeltramiSol Ω M F ↔ ∀ᵐ x ∂volume.restrict
      (Ω : Set (EuclideanSpace ℝ (Fin n))), exteriorFormL2ToFun (hodgeDiracMinusL F) x =
        M x (exteriorFormL2ToFun (hodgeDiracPlusL F) x) := by exact Iff.rfl

/-- Local `H¹_loc` solution predicate for the Dirac--Beltrami equation `𝓓⁻ F = M 𝓓⁺ F` on `Ω`. -/
def IsDiracBeltramiSolLoc (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (M : EuclideanSpace ℝ (Fin n) → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n))
    (F : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) : Prop :=
  MemExteriorFormH1Loc Ω F ∧ ∀ U : Opens (EuclideanSpace ℝ (Fin n)),
    closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
    IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))) → ∀ F_U : ExteriorFormH1 U,
      (∀ s : Finset (Fin n), (TauCeti.W1p.value (F_U s) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict ↑U] fun x ↦ F x s) → IsDiracBeltramiSol U M F_U

@[simp, grind =] theorem isDiracBeltramiSolLoc_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n)}
    {F : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n} : IsDiracBeltramiSolLoc Ω M F ↔
    MemExteriorFormH1Loc Ω F ∧ ∀ U : Opens (EuclideanSpace ℝ (Fin n)),
      closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
      IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))) → ∀ F_U : ExteriorFormH1 U,
        (∀ s : Finset (Fin n), (TauCeti.W1p.value (F_U s) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
          volume.restrict ↑U] fun x ↦ F x s) → IsDiracBeltramiSol U M F_U := by exact Iff.rfl

private lemma w1pPartialDerivL_restrictL_ae {U Ω : Opens (EuclideanSpace ℝ (Fin n))} (hU : U ≤ Ω)
    (i : Fin n) (u : TauCeti.W1p volume Ω 2) :
    (TauCeti.PDE.w1pPartialDerivL (Ω := U) i (TauCeti.W1p.restrictL hU u) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑U]
      (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i u : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have hm := ae_mono (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hU))
  filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae (Ω := U) i (TauCeti.W1p.restrictL hU u),
    (TauCeti.PDE.w1pPartialDerivL_apply_ae (Ω := Ω) i u).filter_mono hm,
    TauCeti.W1p.gradient_restrictL_ae hU u] with x hx1 hx2 hg; rw [hx1, hx2, hg]

private lemma sum_smul_w1pPartialDerivL_restrict_ae {U Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hU : U ≤ Ω) (idx : Finset (Fin n)) (c : Fin n → ℝ) (u : Fin n → TauCeti.W1p volume Ω 2) :
    ((∑ i ∈ idx, c i • TauCeti.PDE.w1pPartialDerivL (Ω := U) i (TauCeti.W1p.restrictL hU (u i)) :
        Lp ℝ 2 (volume.restrict ↑U)) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑U]
      ((∑ i ∈ idx, c i • TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i (u i) :
        Lp ℝ 2 (volume.restrict ↑Ω)) : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have hm := ae_mono (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hU))
  filter_upwards [Lp.coeFn_fun_finsetSum idx fun i ↦ c i • TauCeti.PDE.w1pPartialDerivL
      (Ω := U) i (TauCeti.W1p.restrictL hU (u i)), (Lp.coeFn_fun_finsetSum idx fun i ↦ c i •
      TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i (u i)).filter_mono hm, Filter.eventually_all.mpr
      fun i ↦ Lp.coeFn_smul (c i) (TauCeti.PDE.w1pPartialDerivL (Ω := U) i
      (TauCeti.W1p.restrictL hU (u i))), Filter.eventually_all.mpr fun i ↦ (Lp.coeFn_smul (c i)
      (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i (u i))).filter_mono hm,
    Filter.eventually_all.mpr fun i ↦ w1pPartialDerivL_restrictL_ae hU i (u i)] with
    x hs1 hs2 hm1 hm2 hp
  rw [hs1, hs2]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hm1 i, hm2 i, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hp i]

private lemma lp_add_sub_ae_eq {E : Type*} [MeasurableSpace E] {μ₁ μ₂ : Measure E} (hμ : μ₁ ≤ μ₂)
    (a₁ b₁ : Lp ℝ 2 μ₁) (a₂ b₂ : Lp ℝ 2 μ₂)
    (ha : (a₁ : E → ℝ) =ᵐ[μ₁] (a₂ : E → ℝ)) (hb : (b₁ : E → ℝ) =ᵐ[μ₁] (b₂ : E → ℝ)) :
    ∀ᵐ x ∂μ₁, ((a₁ + b₁ : Lp ℝ 2 μ₁) : E → ℝ) x = ((a₂ + b₂ : Lp ℝ 2 μ₂) : E → ℝ) x ∧
      ((a₁ - b₁ : Lp ℝ 2 μ₁) : E → ℝ) x = ((a₂ - b₂ : Lp ℝ 2 μ₂) : E → ℝ) x := by
  filter_upwards [Lp.coeFn_add a₁ b₁, (Lp.coeFn_add a₂ b₂).filter_mono (ae_mono hμ),
    Lp.coeFn_sub a₁ b₁, (Lp.coeFn_sub a₂ b₂).filter_mono (ae_mono hμ), ha, hb] with
    x hp1 hp2 hm1 hm2 ha' hb'
  exact ⟨by rw [hp1, hp2, Pi.add_apply, Pi.add_apply, ha', hb'],
    by rw [hm1, hm2, Pi.sub_apply, Pi.sub_apply, ha', hb']⟩

private lemma hodgeDirac_restrictL_ae {U Ω : Opens (EuclideanSpace ℝ (Fin n))} (hU : U ≤ Ω)
    (F : ExteriorFormH1 Ω) :
    ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))),
      exteriorFormL2ToFun (hodgeDiracPlusL (restrictExteriorFormH1L hU F)) x =
        exteriorFormL2ToFun (hodgeDiracPlusL F) x ∧
      exteriorFormL2ToFun (hodgeDiracMinusL (restrictExteriorFormH1L hU F)) x =
        exteriorFormL2ToFun (hodgeDiracMinusL F) x := by
  have hm := Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hU)
  have hcomp (s : Finset (Fin n)) : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))),
      (hodgeDiracPlusL (restrictExteriorFormH1L hU F) s : EuclideanSpace ℝ (Fin n) → ℝ) x =
        (hodgeDiracPlusL F s : EuclideanSpace ℝ (Fin n) → ℝ) x ∧
      (hodgeDiracMinusL (restrictExteriorFormH1L hU F) s : EuclideanSpace ℝ (Fin n) → ℝ) x =
        (hodgeDiracMinusL F s : EuclideanSpace ℝ (Fin n) → ℝ) x := by
    have hd : (exteriorDerivFormL (restrictExteriorFormH1L hU F) s : EuclideanSpace ℝ (Fin n) →
        ℝ) =ᵐ[volume.restrict ↑U] (exteriorDerivFormL F s : EuclideanSpace ℝ (Fin n) → ℝ) := by
      simp_rw [exteriorDerivFormL_apply, restrictExteriorFormH1L_apply]
      exact sum_smul_w1pPartialDerivL_restrict_ae hU s _ (fun i ↦ F (s.erase i))
    have hdel : (codifferentialFormL (restrictExteriorFormH1L hU F) s : EuclideanSpace ℝ (Fin n) →
        ℝ) =ᵐ[volume.restrict ↑U] (codifferentialFormL F s : EuclideanSpace ℝ (Fin n) → ℝ) := by
      simp_rw [codifferentialFormL_apply, restrictExteriorFormH1L_apply]
      exact sum_smul_w1pPartialDerivL_restrict_ae hU _ _ (fun i ↦ F (insert i s))
    simpa only [hodgeDiracPlusL_apply, hodgeDiracMinusL_apply, PiLp.add_apply,
      PiLp.sub_apply] using lp_add_sub_ae_eq hm _ _ _ _ hd hdel
  filter_upwards [Filter.eventually_all.mpr hcomp] with x hx
  exact ⟨PiLp.ext fun s ↦ (hx s).1, PiLp.ext fun s ↦ (hx s).2⟩

/-- Every global `H¹(Ω; ⋀(ℝ^n))` Dirac--Beltrami solution is a local Dirac--Beltrami solution. -/
theorem IsDiracBeltramiSol.isDiracBeltramiSolLoc {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n)}
    {F : ExteriorFormH1 Ω} (hF : IsDiracBeltramiSol Ω M F) :
    IsDiracBeltramiSolLoc Ω M (exteriorFormH1ToFun F) := by
  refine ⟨memExteriorFormH1Loc_exteriorFormH1ToFun F, fun U hU _ F_U hFU ↦ ?_⟩
  have hle : U ≤ Ω := subset_closure.trans hU
  have hFeq : F_U = restrictExteriorFormH1L hle F := PiLp.ext fun s ↦ TauCeti.W1p.ext_value
    (Lp.ext ((hFU s).trans (by
      rw [restrictExteriorFormH1L_apply]; exact (TauCeti.W1p.value_restrictL_ae hle (F s)).symm)))
  subst hFeq; rw [isDiracBeltramiSol_iff] at hF ⊢
  filter_upwards [hF.filter_mono (ae_mono (Measure.restrict_mono_set volume
    (SetLike.coe_subset_coe.mpr hle))), hodgeDirac_restrictL_ae hle F] with x hx ⟨hpl, hmi⟩
  rw [hmi, hpl, hx]

/-- The Cayley transform `(I - A) B` associated with a bounded linear operator `A` and a
two-sided inverse `B` of `I + A`. -/
def cayleyTransform {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (A B : V →L[ℝ] V) :
    V →L[ℝ] V := (ContinuousLinearMap.id ℝ V - A).comp B

/-- Definitional unfolding of `cayleyTransform`. -/
theorem cayleyTransform_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B : V →L[ℝ] V) : cayleyTransform A B = (ContinuousLinearMap.id ℝ V - A).comp B := by rfl

@[simp, grind =] theorem cayleyTransform_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (A B : V →L[ℝ] V) (v : V) : cayleyTransform A B v = B v - A (B v) := by rfl

/-- **Cayley transform contraction theorem**: on any real Hilbert space `V`, if `A : V →L[ℝ] V`
satisfies `∀ v, lam * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ` and `‖A‖ < Lam` with `0 < lam ∧ lam ≤ Lam`, then
`I + A` is invertible and for its inverse `B`, the Cayley transform `cayleyTransform A B` is a
strict contraction satisfying `‖cayleyTransform A B‖ ≤ √(1 - 4 * lam / (1 + Lam) ^ 2) < 1`. -/
theorem norm_cayleyTransform_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {A : V →L[ℝ] V} {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hcoerc : ∀ v : V, lam * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ) (hbound : ‖A‖ < Lam) :
    (∃ B : V →L[ℝ] V, (ContinuousLinearMap.id ℝ V + A).comp B = ContinuousLinearMap.id ℝ V ∧
      B.comp (ContinuousLinearMap.id ℝ V + A) = ContinuousLinearMap.id ℝ V) ∧
    ∀ B : V →L[ℝ] V, (ContinuousLinearMap.id ℝ V + A).comp B = ContinuousLinearMap.id ℝ V →
      ‖cayleyTransform A B‖ ≤ Real.sqrt (1 - 4 * lam / (1 + Lam) ^ 2) ∧
        Real.sqrt (1 - 4 * lam / (1 + Lam) ^ 2) < 1 := by
  refine ⟨?_, fun B hB ↦ ?_⟩
  · let Φ : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).comp (ContinuousLinearMap.id ℝ V + A)
    have hΦ : IsCoercive Φ := ⟨1 + lam, by positivity, fun v ↦ by
      change (1 + lam) * ‖v‖ * ‖v‖ ≤ ⟪v + A v, v⟫_ℝ
      rw [mul_assoc, ← sq, inner_add_left, real_inner_self_eq_norm_sq]; linarith [hcoerc v]⟩
    let e : V ≃L[ℝ] V := hΦ.continuousLinearEquivOfBilin
    have he (u : V) : e u = (ContinuousLinearMap.id ℝ V + A) u := ext_inner_right ℝ fun v ↦
      (hΦ.continuousLinearEquivOfBilin_apply u v).trans (by
        dsimp only [Φ]; rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply])
    refine ⟨e.symm.toContinuousLinearMap,
      ContinuousLinearMap.ext fun u ↦ by rw [ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ← he, e.apply_symm_apply, ContinuousLinearMap.id_apply],
      ContinuousLinearMap.ext fun u ↦ by rw [ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ← he, e.symm_apply_apply, ContinuousLinearMap.id_apply]⟩
  · have hdenom : 0 < (1 + Lam) ^ 2 := sq_pos_of_pos (by linarith)
    have hrad : 0 ≤ 1 - 4 * lam / (1 + Lam) ^ 2 := by
      rw [sub_nonneg, div_le_one hdenom]; nlinarith [sq_nonneg (1 - Lam)]
    refine ⟨ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_, by
      rw [Real.sqrt_lt' zero_lt_one, one_pow]; linarith [div_pos (by positivity : 0 < 4 * lam)
        hdenom]⟩
    let v : V := B u
    have huv : v + A v = u := by simpa [v] using DFunLike.congr_fun hB u
    have hnu : ‖u‖ ≤ (1 + Lam) * ‖v‖ := calc
      ‖u‖ = ‖v + A v‖ := by rw [huv]
      _ ≤ ‖v‖ + ‖A v‖ := norm_add_le v (A v)
      _ ≤ ‖v‖ + Lam * ‖v‖ := by gcongr; exact (A.le_opNorm v).trans (by gcongr)
      _ = (1 + Lam) * ‖v‖ := by ring
    have hv_lo : ‖u‖ ^ 2 / (1 + Lam) ^ 2 ≤ ‖v‖ ^ 2 := (div_le_iff₀' hdenom).mpr
      ((pow_le_pow_left₀ (norm_nonneg u) hnu 2).trans_eq (mul_pow _ _ 2))
    have hc : 4 * lam / (1 + Lam) ^ 2 * ‖u‖ ^ 2 ≤ 4 * ⟪A v, v⟫_ℝ := calc
      4 * lam / (1 + Lam) ^ 2 * ‖u‖ ^ 2 = 4 * (lam * (‖u‖ ^ 2 / (1 + Lam) ^ 2)) := by ring
      _ ≤ 4 * (lam * ‖v‖ ^ 2) := by gcongr
      _ ≤ 4 * ⟪A v, v⟫_ℝ := by gcongr; exact hcoerc v
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
    rw [cayleyTransform_apply, mul_pow, Real.sq_sqrt hrad]
    have hdiff : ‖v - A v‖ ^ 2 = ‖u‖ ^ 2 - 4 * ⟪A v, v⟫_ℝ := by
      rw [← huv, norm_sub_sq_real, norm_add_sq_real, real_inner_comm v (A v)]; ring
    change ‖v - A v‖ ^ 2 ≤ _; rw [hdiff]; linarith

/-- Concentration of an exterior Sobolev form `F ∈ H¹(Ω; ⋀(ℝ^n))` in degree `k`. -/
def IsConcentratedInDegree (k : ℕ) {Ω : Opens (EuclideanSpace ℝ (Fin n))} (F : ExteriorFormH1 Ω) :
    Prop := ∀ s : Finset (Fin n), s.card ≠ k → F s = 0

@[simp, grind =] theorem isConcentratedInDegree_iff {k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {F : ExteriorFormH1 Ω} :
    IsConcentratedInDegree k F ↔ ∀ s : Finset (Fin n), s.card ≠ k → F s = 0 := by exact Iff.rfl

/-- Canonical embedding of a scalar Sobolev function `u₀ ∈ W^{1,2}(Ω)` as a `0`-form in
`H¹(Ω; ⋀(ℝ^n))`. -/
def zeroFormOfW1p {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u₀ : TauCeti.W1p volume Ω 2) :
    ExteriorFormH1 Ω := WithLp.toLp 2 (fun s : Finset (Fin n) ↦ if s = ∅ then u₀ else 0)

@[simp, grind =] theorem zeroFormOfW1p_apply {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u₀ : TauCeti.W1p volume Ω 2) (s : Finset (Fin n)) :
    zeroFormOfW1p u₀ s = if s = ∅ then u₀ else 0 := by rfl

/-- `zeroFormOfW1p u₀` is concentrated in degree `0`. -/
theorem isConcentratedInDegree_zeroFormOfW1p {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u₀ : TauCeti.W1p volume Ω 2) : IsConcentratedInDegree 0 (zeroFormOfW1p u₀) := fun s hs ↦ by
  rw [zeroFormOfW1p_apply, ite_eq_right_iff]; exact fun h ↦ (hs (h ▸ Finset.card_empty)).elim

/-- Canonical isometric embedding of a Euclidean vector `ξ ∈ ℝ^n` as a degree-`1` exterior
covector in `ExteriorFormFiber n`. -/
def vecToOneForm (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] ExteriorFormFiber n :=
  piLpFormAssembleL fun s : Finset (Fin n) ↦ if h : s.card = 1 then
    PiLp.proj 2 (fun _ : Fin n ↦ ℝ) (s.min' (Finset.card_pos.mp (h ▸ zero_lt_one))) else 0

@[simp, grind =] theorem vecToOneForm_apply_singleton (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : vecToOneForm n ξ {i} = ξ i := by
  rw [vecToOneForm, piLpFormAssembleL_apply]; split_ifs with h <;> [simp; exact (h (by simp)).elim]

theorem vecToOneForm_apply_of_card_ne_one (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n))
    {s : Finset (Fin n)} (hs : s.card ≠ 1) : vecToOneForm n ξ s = 0 := by
  rw [vecToOneForm, piLpFormAssembleL_apply]; split_ifs with h <;> [exact (hs h).elim; rfl]

/-- Canonical degree-`1` projection `ExteriorFormFiber n →L[ℝ] EuclideanSpace ℝ (Fin n)` reading
the singleton components `{i}`. -/
def oneFormToVec (n : ℕ) : ExteriorFormFiber n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  piLpMaskedShiftL (fun _ : Fin n ↦ True) (fun i ↦ ({i} : Finset (Fin n)))
    (fun _ _ _ _ h ↦ Finset.singleton_injective h) (fun _ ↦ 1) (fun _ _ ↦ by norm_num)

@[simp, grind =] theorem oneFormToVec_apply (n : ℕ) (α : ExteriorFormFiber n) (i : Fin n) :
    oneFormToVec n α i = α {i} := by simp [oneFormToVec]

@[simp] theorem oneFormToVec_vecToOneForm (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    oneFormToVec n (vecToOneForm n ξ) = ξ := by ext i; simp

theorem vecToOneForm_oneFormToVec_of_deg1 {α : ExteriorFormFiber n}
    (hα : ∀ s : Finset (Fin n), s.card ≠ 1 → α s = 0) :
    vecToOneForm n (oneFormToVec n α) = α := by
  ext s; by_cases hs : s.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs; simp
  · rw [vecToOneForm_apply_of_card_ne_one n _ hs, hα s hs]

theorem inner_vecToOneForm (n : ℕ) (ξ η : EuclideanSpace ℝ (Fin n)) :
    ⟪vecToOneForm n ξ, vecToOneForm n η⟫_ℝ = ⟪ξ, η⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, sum_card_one_eq_sum_fin _ fun s hs ↦ by
    rw [vecToOneForm_apply_of_card_ne_one n _ hs, inner_zero_left]]
  exact (Finset.sum_congr rfl fun _ _ ↦ by simp).symm

private lemma codifferentialFormL_eq_zero_of_deg0 {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : ExteriorFormH1 Ω} (hu : IsConcentratedInDegree 0 u) : codifferentialFormL u = 0 := by
  refine PiLp.ext fun s ↦ ?_; rw [codifferentialFormL_apply, PiLp.zero_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [hu (insert i s) (Finset.card_ne_zero.mpr (Finset.insert_nonempty i s)), map_zero, smul_zero]

private lemma exteriorDerivFormL_concentrated_deg1_of_deg0 {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : ExteriorFormH1 Ω} (hu : IsConcentratedInDegree 0 u) {t : Finset (Fin n)}
    (ht : t.card ≠ 1) : exteriorDerivFormL u t = 0 := by
  rw [exteriorDerivFormL_apply]; refine Finset.sum_eq_zero fun i hit ↦ ?_
  have := Finset.card_erase_of_mem hit; have := Finset.card_pos.mpr ⟨i, hit⟩
  rw [hu (t.erase i) (by omega), map_zero, smul_zero]

private lemma codifferentialFormL_concentrated_deg1_of_deg2 {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {v : ExteriorFormH1 Ω} (hv : IsConcentratedInDegree 2 v) {s : Finset (Fin n)}
    (hs : s.card ≠ 1) : codifferentialFormL v s = 0 := by
  rw [codifferentialFormL_apply]; refine Finset.sum_eq_zero fun i hi ↦ ?_
  have := Finset.card_insert_of_notMem (Finset.mem_filter.mp hi).2
  rw [hv (insert i s) (by omega), map_zero, smul_zero]

private lemma cayley_deg1_fiber_iff
    {A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hB : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + A).comp B =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) ∧
      B.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + A) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
    {α β : ExteriorFormFiber n} (hα : ∀ s : Finset (Fin n), s.card ≠ 1 → α s = 0)
    (hβ : ∀ s : Finset (Fin n), s.card ≠ 1 → β s = 0) :
    α - β = ((vecToOneForm n).comp ((cayleyTransform A B).comp (oneFormToVec n))) (α + β) ↔
      A (oneFormToVec n α) = oneFormToVec n β := by
  set ξ := oneFormToVec n α; set η := oneFormToVec n β
  have hlin : (ξ - η) + A (ξ - η) = (ξ + η) - A (ξ + η) ↔ A ξ = η := by
    simp only [map_sub, map_add]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; abel⟩
    have h2 : (2 : ℝ) • A ξ = (2 : ℝ) • η := by
      rw [two_smul, two_smul]
      calc A ξ + A ξ = (ξ - η + (A ξ - A η)) - (ξ + η - (A ξ + A η)) + (η + η) := by abel
        _ = η + η := by rw [h]; abel
    exact smul_right_injective _ two_ne_zero h2
  have hcomm : B (A (ξ + η)) = A (B (ξ + η)) := by
    have h1 := DFunLike.congr_fun hB.2 (ξ + η); have h2 := DFunLike.congr_fun hB.1 (ξ + η)
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [map_add] at h1; exact add_left_cancel (h1.trans h2.symm)
  have hsol : ξ - η = cayleyTransform A B (ξ + η) ↔ (ξ - η) + A (ξ - η) = (ξ + η) - A (ξ + η) :=
    ⟨fun hx ↦ by
      have h1 := DFunLike.congr_fun hB.1 (ξ + η)
      simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply] at h1
      have hA1 : A (B (ξ + η)) + A (A (B (ξ + η))) = A (ξ + η) := by rw [← map_add, h1]
      rw [hx, cayleyTransform_apply, map_sub]
      calc B (ξ + η) - A (B (ξ + η)) + (A (B (ξ + η)) - A (A (B (ξ + η))))
          = (B (ξ + η) + A (B (ξ + η))) - (A (B (ξ + η)) + A (A (B (ξ + η)))) := by abel
        _ = (ξ + η) - A (ξ + η) := by rw [h1, hA1],
     fun hinv ↦ by
      have hBa := congrArg B hinv; have hid := DFunLike.congr_fun hB.2 (ξ - η)
      simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply] at hid
      rw [hid, map_sub, hcomm] at hBa; rw [hBa, cayleyTransform_apply]⟩
  exact (⟨fun hx ↦ by simpa only [ContinuousLinearMap.comp_apply, map_add, map_sub,
      oneFormToVec_vecToOneForm] using congrArg (oneFormToVec n) hx,
    fun hx ↦ by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_add,
      ← vecToOneForm_oneFormToVec_of_deg1 hα, ← vecToOneForm_oneFormToVec_of_deg1 hβ,
      oneFormToVec_vecToOneForm, oneFormToVec_vecToOneForm, ← map_sub, hx]⟩ : α - β =
    ((vecToOneForm n).comp ((cayleyTransform A B).comp (oneFormToVec n))) (α + β) ↔
      ξ - η = cayleyTransform A B (ξ + η)).trans (hsol.trans hlin)

private lemma isConcentratedInDegree_comp_ae {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (G : ExteriorFormL2 Ω) (hG : ∀ s : Finset (Fin n), s.card ≠ 1 → G s = 0) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∀ s : Finset (Fin n), s.card ≠ 1 → exteriorFormL2ToFun G x s = 0 := by
  have hzeroLp : ((0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑Ω] 0 := Lp.coeFn_zero _ _ _
  filter_upwards [hzeroLp] with x hx s hs; rw [exteriorFormL2ToFun_apply, hG s hs]; exact hx

private lemma hodgeDirac_zeroTwo_comp_pm_ae {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u v : ExteriorFormH1 Ω} (hu : IsConcentratedInDegree 0 u) (hdv : exteriorDerivFormL v = 0) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      exteriorFormL2ToFun (hodgeDiracPlusL (u + v)) x = exteriorFormL2ToFun (exteriorDerivFormL u) x
        + exteriorFormL2ToFun (codifferentialFormL v) x ∧
      exteriorFormL2ToFun (hodgeDiracMinusL (u + v)) x =
        exteriorFormL2ToFun (exteriorDerivFormL u) x -
          exteriorFormL2ToFun (codifferentialFormL v) x := by
  have h1 : ∀ s : Finset (Fin n), ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (hodgeDiracPlusL (u + v) s : EuclideanSpace ℝ (Fin n) → ℝ) x = (exteriorDerivFormL u s :
        EuclideanSpace ℝ (Fin n) → ℝ) x + (codifferentialFormL v s : EuclideanSpace ℝ (Fin n) →
        ℝ) x ∧ (hodgeDiracMinusL (u + v) s : EuclideanSpace ℝ (Fin n) → ℝ) x =
        (exteriorDerivFormL u s : EuclideanSpace ℝ (Fin n) → ℝ) x -
          (codifferentialFormL v s : EuclideanSpace ℝ (Fin n) → ℝ) x := fun s ↦ by
    simp_rw [hodgeDiracPlusL_apply, hodgeDiracMinusL_apply, map_add,
      codifferentialFormL_eq_zero_of_deg0 hu, hdv, zero_add, add_zero, PiLp.add_apply,
      PiLp.sub_apply]
    filter_upwards [Lp.coeFn_add (exteriorDerivFormL u s) (codifferentialFormL v s),
      Lp.coeFn_sub (exteriorDerivFormL u s) (codifferentialFormL v s)] with x hp hm
    exact ⟨hp, hm⟩
  filter_upwards [Filter.eventually_all.mpr h1] with x hx
  exact ⟨PiLp.ext fun s ↦ (hx s).1, PiLp.ext fun s ↦ (hx s).2⟩

/-- **Algebraic Hodge equivalence for the Dirac--Beltrami equation**: if `F = u + v` where `u` is
concentrated in degree `0` and `v` is a closed `2`-form (`d v = 0`), and `M x` acts on degree `1`
as the Cayley transform of `A x` (annihilating degrees `≠ 1`), then `𝓓⁻ F = M 𝓓⁺ F` holds almost
everywhere iff `A(d u) = δ v` almost everywhere. -/
theorem isDiracBeltramiSol_zeroTwoForm_iff {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u v : ExteriorFormH1 Ω} (hu : IsConcentratedInDegree 0 u) (hv : IsConcentratedInDegree 2 v)
    (hdv : exteriorDerivFormL v = 0)
    {A B : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + A x).comp (B x) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) ∧
      (B x).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + A x) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
    {M : EuclideanSpace ℝ (Fin n) → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n)}
    (hM : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      M x = (vecToOneForm n).comp ((cayleyTransform (A x) (B x)).comp (oneFormToVec n))) :
    IsDiracBeltramiSol Ω M (u + v) ↔
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        A x (oneFormToVec n (exteriorFormL2ToFun (exteriorDerivFormL u) x)) =
          oneFormToVec n (exteriorFormL2ToFun (codifferentialFormL v) x) := by
  have hdu1 := isConcentratedInDegree_comp_ae (exteriorDerivFormL u)
    fun _ hs ↦ exteriorDerivFormL_concentrated_deg1_of_deg0 hu hs
  have hdv1 := isConcentratedInDegree_comp_ae (codifferentialFormL v)
    fun _ hs ↦ codifferentialFormL_concentrated_deg1_of_deg2 hv hs
  rw [isDiracBeltramiSol_iff]; refine Filter.eventually_congr ?_
  filter_upwards [hB, hM, hdu1, hdv1, hodgeDirac_zeroTwo_comp_pm_ae hu hdv] with
    x hBx hMx hdu hdv' ⟨hpl, hmi⟩
  have hcay := cayley_deg1_fiber_iff hBx hdu hdv'; rw [hmi, hpl, hMx]; exact hcay

private lemma basisEraseSign_singleton (i : Fin n) :
    (TauCeti.ExteriorAlgebra.basisEraseSign i ({i} : Finset (Fin n)) : ℝ) = 1 := by
  have hemp : Finset.filter (fun j : Fin n ↦ j < i) ({i} : Finset (Fin n)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j hj ↦ (Finset.mem_singleton.mp hj ▸ lt_irrefl i)
  rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hemp]; simp

private def zeroFormTestFunction {Ω : Opens (EuclideanSpace ℝ (Fin n))} (φ : 𝓓(Ω, ℝ)) :
    𝓓(Ω, ExteriorFormFiber n) :=
  TestFunction.postcompCLM (n := ⊤) (piLpFormAssembleL fun s : Finset (Fin n) ↦
    if s = ∅ then ContinuousLinearMap.id ℝ ℝ else 0) φ

private lemma zeroFormTestFunction_apply {Ω : Opens (EuclideanSpace ℝ (Fin n))} (φ : 𝓓(Ω, ℝ))
    (y : EuclideanSpace ℝ (Fin n)) (s : Finset (Fin n)) :
    zeroFormTestFunction φ y s = if s = ∅ then φ y else 0 := by
  simp only [zeroFormTestFunction, TestFunction.postcompCLM_apply, Function.comp_apply,
    piLpFormAssembleL_apply]; split_ifs <;> rfl

/-- **Weak divergence-form elliptic equation implied by Dirac--Beltrami**: if `F = u₀ + v` solves
`𝓓⁻ F = M 𝓓⁺ F` where `u₀ ∈ W^{1,2}(Ω)` is a `0`-form, `v` is a closed `2`-form, and `M` is
the Cayley transform of `A` on degree `1`, then `u₀` satisfies
`∫ x in Ω, ⟪A x (∇ u₀ x), ∇ φ x⟫ = 0` for every test function `φ : 𝓓(Ω, ℝ)`. -/
theorem weakDivElliptic_of_isDiracBeltramiSol_zeroTwoForm {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u₀ : TauCeti.W1p volume Ω 2} {v : ExteriorFormH1 Ω} (hv : IsConcentratedInDegree 2 v)
    (hdv : exteriorDerivFormL v = 0)
    {A B : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hB : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + A x).comp (B x) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) ∧
      (B x).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + A x) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
    {M : EuclideanSpace ℝ (Fin n) → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n)}
    (hM : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      M x = (vecToOneForm n).comp ((cayleyTransform (A x) (B x)).comp (oneFormToVec n)))
    (hsol : IsDiracBeltramiSol Ω M (zeroFormOfW1p u₀ + v)) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪A x (TauCeti.W1p.gradient u₀ x), gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ = 0 := by
  have hAeq := (isDiracBeltramiSol_zeroTwoForm_iff (isConcentratedInDegree_zeroFormOfW1p u₀)
    hv hdv hB hM).mp hsol
  have hdu0 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      oneFormToVec n (exteriorFormL2ToFun (exteriorDerivFormL (zeroFormOfW1p u₀)) x) =
        TauCeti.W1p.gradient u₀ x := by
    filter_upwards [Filter.eventually_all.mpr fun i : Fin n ↦
      TauCeti.PDE.w1pPartialDerivL_apply_ae (Ω := Ω) i u₀] with x hx; ext i
    rw [oneFormToVec_apply, exteriorFormL2ToFun_apply, exteriorDerivFormL_apply,
      Finset.sum_singleton, Finset.erase_singleton, zeroFormOfW1p_apply,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, basisEraseSign_singleton, one_smul, hx i,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  have hdφ (x : EuclideanSpace ℝ (Fin n)) :
      vecToOneForm n (gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) =
        smoothExteriorDeriv (zeroFormTestFunction φ) x := by
    ext s; by_cases hs : s.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
      rw [vecToOneForm_apply_singleton, smoothExteriorDeriv_apply, Finset.sum_singleton,
        Finset.erase_singleton, basisEraseSign_singleton, one_mul,
        show (fun y ↦ zeroFormTestFunction φ y ∅) = (φ : EuclideanSpace ℝ (Fin n) → ℝ) from
          funext fun y ↦ by rw [zeroFormTestFunction_apply, ite_eq_left_iff.mpr (by simp)],
        ← one_mul ((gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) i), ← conj_trivial
          ((gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) i), ← EuclideanSpace.inner_single_right,
        inner_gradient_left, (φ.contDiff.contDiffAt.differentiableAt (by simp)).lineDeriv_eq_fderiv]
    · rw [vecToOneForm_apply_of_card_ne_one n _ hs, smoothExteriorDeriv_apply]
      refine (Finset.sum_eq_zero fun i hit ↦ ?_).symm
      have := Finset.card_erase_of_mem hit; have := Finset.card_pos.mpr ⟨i, hit⟩
      have hne : (s.erase i).card ≠ 0 := by omega
      rw [show (fun y ↦ zeroFormTestFunction φ y (s.erase i)) = fun _ ↦ (0 : ℝ) from
          funext fun y ↦ by rw [zeroFormTestFunction_apply, ite_eq_right_iff]; exact fun h ↦
            (hne (h ▸ Finset.card_empty)).elim,
        ((hasFDerivAt_const (0 : ℝ) x).hasLineDerivAt _).lineDeriv, zero_apply, mul_zero]
  have hzeroLp : ((0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑Ω] 0 := Lp.coeFn_zero _ _ _
  have hint_eq : (fun x ↦ ⟪A x (TauCeti.W1p.gradient u₀ x),
        gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) =ᵐ[volume.restrict ↑Ω]
      fun x ↦ ⟪exteriorFormL2ToFun (codifferentialFormL v) x,
        smoothExteriorDeriv (zeroFormTestFunction φ) x⟫_ℝ := by
    filter_upwards [hAeq, hdu0, hzeroLp] with x hx1 hx2 hz
    rw [← hx2, hx1, ← inner_vecToOneForm, hdφ]
    refine congrArg (⟪·, smoothExteriorDeriv (zeroFormTestFunction φ) x⟫_ℝ)
      (vecToOneForm_oneFormToVec_of_deg1 fun s hs ↦ ?_)
    rw [exteriorFormL2ToFun_apply, codifferentialFormL_concentrated_deg1_of_deg2 hv hs]; exact hz
  rw [integral_congr_ae hint_eq, integral_inner_codifferentialFormL_eq_neg,
    smoothExteriorDeriv_smoothExteriorDeriv]; simp

end DiracBeltramiAndCayley

end EllipticPDE
