module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.OreExtension.AdlerPseudoDifferential
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# `N = 1` Super-Pseudo-Differential Operators, Manin--Radul Supertrace, and Ordinary Lie Traces

This module develops Grassmann-extended differential superalgebras `SuperDiffCoeff F₀` (`F₀[ξ]`)
and `N = 1` formal super-pseudo-differential operators `SuperPseudoDiffOp δ₀`
(`Ψ₁ = F₀[ξ]((D⁻¹))` with `D = ∂_ξ + ξ ∂_x` and `D² = ∂_x`), together with the Manin--Radul even
supertrace, the ordinary trace residue `2 (P_{-2})₀ + (P_{-1})₁`, vanishing of all odd supertraces
and odd evaluations of Lie traces, and uniqueness modulo total derivatives.

## Main declarations

- `SuperDiffCoeff`, `SuperDiffCoeff.grading`, `SuperDiffCoeff.superDeriv`: Grassmann-extended
  differential superalgebra `F₀[ξ]` with odd superderivation
  `D₀ = ∂_ξ + ξ ∂_x` satisfying `D₀² = ∂_x`.
- `SuperPseudoDiffOp`, `SuperPseudoDiffOp.grading`, `SuperPseudoDiffOp.toMatrixAlgEquiv`:
  `N = 1` super-pseudo-differential operators `Ψ₁ = F₀[ξ]((D⁻¹))` realized as a
  `ZMod 2`-graded associative `R`-superalgebra isomorphic to `Mat(1|1, Ψ₀)` (`Ψ₀ = F₀((∂_x⁻¹))`).
- `SuperPseudoDiffOp.maninRadulSuperResidue`, `SuperPseudoDiffOp.maninRadulQuotientSupertrace`,
  `SuperPseudoDiffOp.maninRadulIntegralSupertrace`: Manin--Radul even superresidue and supertrace.
- `SuperPseudoDiffOp.ordResidue`, `SuperPseudoDiffOp.ordQuotientTrace`,
  `SuperPseudoDiffOp.ordIntegralTrace`, `SuperPseudoDiffOp.lieTraceSubmodule`: ordinary trace
  residue `2 (P_{-2})₀ + (P_{-1})₁` vanishing on `[Ψ₁, Ψ₁]` and `(Ψ₁)₁`.
- `SuperPseudoDiffOp.grading_one_le_derivedSubmodule`, `SuperPseudoDiffOp.oddSupertrace_eq_zero`,
  `SuperPseudoDiffOp.supertrace_eq_comp_maninRadulQuotientSupertrace`,
  `SuperPseudoDiffOp.supertraceEquivQuotDual`,
  `SuperPseudoDiffOp.eq_smul_maninRadulIntegralSupertrace_of_field`,
  `SuperPseudoDiffOp.lieTrace_eq_comp_ordQuotientTrace`,
  `SuperPseudoDiffOp.lieTraceEquivQuotDual`,
  `SuperPseudoDiffOp.eq_smul_ordIntegralTrace_of_field`: vanishing of odd supertraces on `Ψ₁`
  and uniqueness of both supertraces and ordinary Lie traces on `Ψ₁` modulo total derivatives.

## References

* Dimitry Leites, Irina Shchepochkina, *Supertraces on queerified algebras*, arXiv:2302.11857
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

/-! ### 1. Grassmann-extended differential superalgebra `F₀[ξ]` -/

/-- Grassmann-extended coefficient superalgebra `F₀[ξ]` with `ξ² = 0`, modeled over `F₀`. -/
@[ext]
structure SuperDiffCoeff (F₀ : Type*) where
  /-- Even (body) component `f₀` of `f₀ + f₁ ξ`. -/
  even : F₀
  /-- Odd (soul) component `f₁` of `f₀ + f₁ ξ`. -/
  odd : F₀

namespace SuperDiffCoeff

section Basic

instance instZero {F₀ : Type*} [Zero F₀] : Zero (SuperDiffCoeff F₀) := ⟨⟨0, 0⟩⟩

instance instOne {F₀ : Type*} [One F₀] [Zero F₀] : One (SuperDiffCoeff F₀) := ⟨⟨1, 0⟩⟩

instance instAdd {F₀ : Type*} [Add F₀] : Add (SuperDiffCoeff F₀) :=
  ⟨fun u v ↦ ⟨u.even + v.even, u.odd + v.odd⟩⟩

instance instNeg {F₀ : Type*} [Neg F₀] : Neg (SuperDiffCoeff F₀) := ⟨fun u ↦ ⟨-u.even, -u.odd⟩⟩

instance instSub {F₀ : Type*} [Sub F₀] : Sub (SuperDiffCoeff F₀) :=
  ⟨fun u v ↦ ⟨u.even - v.even, u.odd - v.odd⟩⟩

instance instSMul {S F₀ : Type*} [SMul S F₀] : SMul S (SuperDiffCoeff F₀) :=
  ⟨fun r u ↦ ⟨r • u.even, r • u.odd⟩⟩

instance instMul {F₀ : Type*} [Mul F₀] [Add F₀] : Mul (SuperDiffCoeff F₀) :=
  ⟨fun u v ↦ ⟨u.even * v.even, u.even * v.odd + u.odd * v.even⟩⟩

@[simp, grind =] theorem zero_even {F₀ : Type*} [Zero F₀] : (0 : SuperDiffCoeff F₀).even = 0 := rfl

@[simp, grind =] theorem zero_odd {F₀ : Type*} [Zero F₀] : (0 : SuperDiffCoeff F₀).odd = 0 := rfl

@[simp, grind =] theorem one_even {F₀ : Type*} [One F₀] [Zero F₀] :
    (1 : SuperDiffCoeff F₀).even = 1 := rfl

@[simp, grind =] theorem one_odd {F₀ : Type*} [One F₀] [Zero F₀] :
    (1 : SuperDiffCoeff F₀).odd = 0 := rfl

@[simp, grind =] theorem add_even {F₀ : Type*} [Add F₀] (u v : SuperDiffCoeff F₀) :
    (u + v).even = u.even + v.even := rfl

@[simp, grind =] theorem add_odd {F₀ : Type*} [Add F₀] (u v : SuperDiffCoeff F₀) :
    (u + v).odd = u.odd + v.odd := rfl

@[simp, grind =] theorem neg_even {F₀ : Type*} [Neg F₀] (u : SuperDiffCoeff F₀) :
    (-u).even = -u.even := rfl

@[simp, grind =] theorem neg_odd {F₀ : Type*} [Neg F₀] (u : SuperDiffCoeff F₀) :
    (-u).odd = -u.odd := rfl

@[simp, grind =] theorem sub_even {F₀ : Type*} [Sub F₀] (u v : SuperDiffCoeff F₀) :
    (u - v).even = u.even - v.even := rfl

@[simp, grind =] theorem sub_odd {F₀ : Type*} [Sub F₀] (u v : SuperDiffCoeff F₀) :
    (u - v).odd = u.odd - v.odd := rfl

@[simp, grind =] theorem smul_even {S F₀ : Type*} [SMul S F₀] (r : S) (u : SuperDiffCoeff F₀) :
    (r • u).even = r • u.even := rfl

@[simp, grind =] theorem smul_odd {S F₀ : Type*} [SMul S F₀] (r : S) (u : SuperDiffCoeff F₀) :
    (r • u).odd = r • u.odd := rfl

@[simp, grind =] theorem mul_even {F₀ : Type*} [Mul F₀] [Add F₀] (u v : SuperDiffCoeff F₀) :
    (u * v).even = u.even * v.even := rfl

@[simp, grind =] theorem mul_odd {F₀ : Type*} [Mul F₀] [Add F₀] (u v : SuperDiffCoeff F₀) :
    (u * v).odd = u.even * v.odd + u.odd * v.even := rfl

/-- Odd Grassmann generator `ξ = ⟨0, 1⟩` in `SuperDiffCoeff F₀`. -/
@[expose] def xi (F₀ : Type*) [Zero F₀] [One F₀] : SuperDiffCoeff F₀ := ⟨0, 1⟩

@[simp, grind =] theorem xi_even {F₀ : Type*} [Zero F₀] [One F₀] : (xi F₀).even = 0 := rfl

@[simp, grind =] theorem xi_odd {F₀ : Type*} [Zero F₀] [One F₀] : (xi F₀).odd = 1 := rfl

end Basic

section Rings

variable (F₀ : Type*) [CommRing F₀]

instance instAddCommGroup : AddCommGroup (SuperDiffCoeff F₀) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  nsmul := (· • ·)
  nsmul_zero _ := by ext <;> simp
  nsmul_succ _ _ := by ext <;> simp [add_smul]
  zsmul := (· • ·)
  zsmul_zero' _ := by ext <;> simp
  zsmul_succ' _ _ := by ext <;> simp [add_smul]
  zsmul_neg' _ _ := by
    ext <;> simp only [smul_even, smul_odd, neg_even, neg_odd, zsmul_eq_mul, Int.cast_negSucc] <;>
      push_cast <;> ring

instance instCommRing : CommRing (SuperDiffCoeff F₀) where
  __ := instAddCommGroup F₀
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring

@[simp] theorem xi_mul_xi : (xi F₀) * (xi F₀) = 0 := by ext <;> simp

end Rings

section Algebraic

variable (R F₀ : Type*) [CommRing R] [CommRing F₀] [Algebra R F₀]

instance instAlgebra : Algebra R (SuperDiffCoeff F₀) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap R F₀ r, 0⟩
      map_one' := by ext <;> simp
      map_mul' _ _ := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' _ _ := by ext <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := by ext <;> simp [Algebra.smul_def]

/-- Canonical `R`-linear equivalence `SuperDiffCoeff F₀ ≃ₗ[R] F₀ × F₀`. -/
@[expose] def equivProd : SuperDiffCoeff F₀ ≃ₗ[R] F₀ × F₀ where
  toFun u := (u.even, u.odd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem equivProd_apply (u : SuperDiffCoeff F₀) :
    equivProd R F₀ u = (u.even, u.odd) := rfl

@[simp] theorem equivProd_symm_apply (p : F₀ × F₀) :
    (equivProd R F₀).symm p = ⟨p.1, p.2⟩ := rfl

/-- Canonical `ZMod 2`-grading on `SuperDiffCoeff F₀` with even part `F₀` and odd part `F₀ · ξ`. -/
@[expose] def grading : ZMod 2 → Submodule R (SuperDiffCoeff F₀) :=
  Superalgebra.comapGrading (Superalgebra.prodGrading R F₀ F₀) (equivProd R F₀)

theorem grading_def (i : ZMod 2) :
    grading R F₀ i =
      Superalgebra.comapGrading (Superalgebra.prodGrading R F₀ F₀) (equivProd R F₀) i := rfl

@[simp, grind =] theorem mem_grading_zero_iff {u : SuperDiffCoeff F₀} :
    u ∈ grading R F₀ 0 ↔ u.odd = 0 := Superalgebra.mem_prodGrading_zero_iff R F₀ F₀

@[simp, grind =] theorem mem_grading_one_iff {u : SuperDiffCoeff F₀} :
    u ∈ grading R F₀ 1 ↔ u.even = 0 := Superalgebra.mem_prodGrading_one_iff R F₀ F₀

instance instDecompositionGrading : DirectSum.Decomposition (grading R F₀) :=
  Superalgebra.instDecompositionComapGrading _ _

instance instGradedAlgebraGrading : GradedAlgebra (grading R F₀) :=
  { instDecompositionGrading R F₀ with
    one_mem := (mem_grading_zero_iff R F₀).mpr rfl
    mul_mem := fun {i j u v} hu hv ↦ by
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
        rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
      · rw [add_zero, mem_grading_zero_iff, mul_odd,
          (mem_grading_zero_iff R F₀).mp hu, (mem_grading_zero_iff R F₀).mp hv]; simp
      · rw [zero_add, mem_grading_one_iff, mul_even,
          (mem_grading_one_iff R F₀).mp hv, mul_zero]
      · rw [add_zero, mem_grading_one_iff, mul_even,
          (mem_grading_one_iff R F₀).mp hu, zero_mul]
      · rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_grading_zero_iff, mul_odd,
          (mem_grading_one_iff R F₀).mp hu, (mem_grading_one_iff R F₀).mp hv]; simp }

/-- Odd superderivation `D₀ = ∂_ξ + ξ ∂_x` on `SuperDiffCoeff F₀`, mapping `(f₀, f₁)` to
`(f₁, δ₀ f₀)`. -/
@[expose] def superDeriv (δ₀ : Derivation R F₀ F₀) :
    SuperDiffCoeff F₀ →ₗ[R] SuperDiffCoeff F₀ where
  toFun u := ⟨u.odd, δ₀ u.even⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp, grind =] theorem superDeriv_apply (δ₀ : Derivation R F₀ F₀) (u : SuperDiffCoeff F₀) :
    superDeriv R F₀ δ₀ u = ⟨u.odd, δ₀ u.even⟩ := rfl

theorem isSuperderivation_superDeriv (δ₀ : Derivation R F₀ F₀) :
    Superalgebra.IsSuperderivation (grading R F₀) 1 (superDeriv R F₀ δ₀) := by
  refine (Superalgebra.isSuperderivation_iff (𝒜 := grading R F₀)).mpr
    ⟨LinearMap.isHomogeneous_def.mpr fun i u hu ↦ ?_, fun i u hu v ↦ ?_⟩
  · rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
    · rw [zero_add, mem_grading_one_iff, superDeriv_apply]
      exact (mem_grading_zero_iff R F₀).mp hu
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_grading_zero_iff, superDeriv_apply,
        (mem_grading_one_iff R F₀).mp hu, map_zero]
  · rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
    · rw [Superalgebra.koszulSign_zero_right, one_smul]
      ext <;> simp [(mem_grading_zero_iff R F₀).mp hu, δ₀.leibniz, mul_comm v.even, add_comm]
    · rw [Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul]
      ext <;> simp [(mem_grading_one_iff R F₀).mp hu]

theorem superDeriv_comp_superDeriv (δ₀ : Derivation R F₀ F₀) (u : SuperDiffCoeff F₀) :
    superDeriv R F₀ δ₀ (superDeriv R F₀ δ₀ u) = ⟨δ₀ u.even, δ₀ u.odd⟩ := rfl

end Algebraic

end SuperDiffCoeff

/-! ### 2. `N = 1` super-pseudo-differential operators `Ψ₁ = F₀[ξ]((D⁻¹))` -/

/-- `N = 1` super-pseudo-differential operators `Ψ₁ = F₀[ξ]((D⁻¹))` with `D = ∂_ξ + ξ ∂_x`,
modeled canonically via the `(1|1)` block realization `Mat(1|1, F₀((∂_x⁻¹)))`. -/
@[ext]
structure SuperPseudoDiffOp {R F₀ : Type*} [CommRing R] [CommRing F₀] [Algebra R F₀]
    (δ₀ : Derivation R F₀ F₀) where
  /-- Matrix realization `M = [[M₀₀, M₀₁], [M₁₀, M₁₁]]` in `Mat(1|1, PseudoDiffOp δ₀)`. -/
  toMatrix : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (PseudoDiffOp δ₀)

namespace SuperPseudoDiffOp

section AlgebraAndGrading

variable {R F₀ : Type*} [CommRing R] [CommRing F₀] [Algebra R F₀] {δ₀ : Derivation R F₀ F₀}

instance instZero : Zero (SuperPseudoDiffOp δ₀) := ⟨⟨0⟩⟩

instance instOne : One (SuperPseudoDiffOp δ₀) := ⟨⟨1⟩⟩

instance instAdd : Add (SuperPseudoDiffOp δ₀) := ⟨fun P Q ↦ ⟨P.toMatrix + Q.toMatrix⟩⟩

instance instNeg : Neg (SuperPseudoDiffOp δ₀) := ⟨fun P ↦ ⟨-P.toMatrix⟩⟩

instance instSub : Sub (SuperPseudoDiffOp δ₀) := ⟨fun P Q ↦ ⟨P.toMatrix - Q.toMatrix⟩⟩

instance instMul : Mul (SuperPseudoDiffOp δ₀) := ⟨fun P Q ↦ ⟨P.toMatrix * Q.toMatrix⟩⟩

instance instSMul {S : Type*} [SMul S (PseudoDiffOp δ₀)] : SMul S (SuperPseudoDiffOp δ₀) :=
  ⟨fun r P ↦ ⟨r • P.toMatrix⟩⟩

@[simp, grind =] theorem toMatrix_zero : (0 : SuperPseudoDiffOp δ₀).toMatrix = 0 := rfl

@[simp, grind =] theorem toMatrix_one : (1 : SuperPseudoDiffOp δ₀).toMatrix = 1 := rfl

@[simp, grind =] theorem toMatrix_add (P Q : SuperPseudoDiffOp δ₀) :
    (P + Q).toMatrix = P.toMatrix + Q.toMatrix := rfl

@[simp, grind =] theorem toMatrix_neg (P : SuperPseudoDiffOp δ₀) :
    (-P).toMatrix = -P.toMatrix := rfl

@[simp, grind =] theorem toMatrix_sub (P Q : SuperPseudoDiffOp δ₀) :
    (P - Q).toMatrix = P.toMatrix - Q.toMatrix := rfl

@[simp, grind =] theorem toMatrix_mul (P Q : SuperPseudoDiffOp δ₀) :
    (P * Q).toMatrix = P.toMatrix * Q.toMatrix := rfl

@[simp, grind =] theorem toMatrix_smul {S : Type*} [SMul S (PseudoDiffOp δ₀)] (r : S)
    (P : SuperPseudoDiffOp δ₀) : (r • P).toMatrix = r • P.toMatrix := rfl

instance instAddCommGroup : AddCommGroup (SuperPseudoDiffOp δ₀) where
  add_assoc _ _ _ := by ext i j; simp [add_assoc]
  zero_add _ := by ext i j; simp
  add_zero _ := by ext i j; simp
  add_comm _ _ := by ext i j; simp [add_comm]
  neg_add_cancel _ := by ext i j; simp
  sub_eq_add_neg _ _ := by ext i j; simp [sub_eq_add_neg]
  nsmul := (· • ·)
  nsmul_zero _ := by ext i j; simp
  nsmul_succ _ _ := SuperPseudoDiffOp.ext (succ_nsmul _ _)
  zsmul := (· • ·)
  zsmul_zero' _ := by ext i j; simp
  zsmul_succ' n P := SuperPseudoDiffOp.ext (by
    change ((n : ℤ) + 1) • P.toMatrix = (n : ℤ) • P.toMatrix + P.toMatrix
    rw [add_zsmul, one_zsmul])
  zsmul_neg' n P := SuperPseudoDiffOp.ext (by
    change Int.negSucc n • P.toMatrix = -((n.succ : ℤ) • P.toMatrix)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])

instance instRing : Ring (SuperPseudoDiffOp δ₀) where
  __ := instAddCommGroup
  mul_assoc _ _ _ := SuperPseudoDiffOp.ext (mul_assoc _ _ _)
  one_mul _ := SuperPseudoDiffOp.ext (one_mul _)
  mul_one _ := SuperPseudoDiffOp.ext (mul_one _)
  left_distrib _ _ _ := SuperPseudoDiffOp.ext (mul_add _ _ _)
  right_distrib _ _ _ := SuperPseudoDiffOp.ext (add_mul _ _ _)
  zero_mul _ := SuperPseudoDiffOp.ext (zero_mul _)
  mul_zero _ := SuperPseudoDiffOp.ext (mul_zero _)

instance instAlgebra : Algebra R (SuperPseudoDiffOp δ₀) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap R _ r⟩
      map_one' := SuperPseudoDiffOp.ext (map_one _)
      map_mul' r₁ r₂ := SuperPseudoDiffOp.ext (map_mul _ r₁ r₂)
      map_zero' := SuperPseudoDiffOp.ext (map_zero _)
      map_add' r₁ r₂ := SuperPseudoDiffOp.ext (map_add _ r₁ r₂) }
  commutes' r P := SuperPseudoDiffOp.ext (Algebra.commutes r P.toMatrix)
  smul_def' r P := SuperPseudoDiffOp.ext (Algebra.smul_def r P.toMatrix)

@[simp, grind =] theorem toMatrix_algebraMap (r : R) :
    (algebraMap R (SuperPseudoDiffOp δ₀) r).toMatrix =
      algebraMap R (Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (PseudoDiffOp δ₀)) r := rfl

/-- Canonical `R`-algebra isomorphism `Ψ₁ ≃ₐ[R] Mat(1|1, Ψ₀)` identifying `N = 1`
super-pseudo-differential operators with `2 × 2` matrices over `PseudoDiffOp δ₀`. -/
@[expose] def toMatrixAlgEquiv (δ₀ : Derivation R F₀ F₀) :
    SuperPseudoDiffOp δ₀ ≃ₐ[R] Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (PseudoDiffOp δ₀) where
  toFun := toMatrix
  invFun M := ⟨M⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toMatrixAlgEquiv_apply (P : SuperPseudoDiffOp δ₀) :
    toMatrixAlgEquiv δ₀ P = P.toMatrix := rfl

@[simp] theorem toMatrixAlgEquiv_symm_apply
    (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (PseudoDiffOp δ₀)) :
    (toMatrixAlgEquiv δ₀).symm M = ⟨M⟩ := rfl

/-- Even block index `Sum.inl 0` in `Fin 1 ⊕ Fin 1`. -/
@[expose] def idx0 : Fin 1 ⊕ Fin 1 := Sum.inl 0

/-- Odd block index `Sum.inr 0` in `Fin 1 ⊕ Fin 1`. -/
@[expose] def idx1 : Fin 1 ⊕ Fin 1 := Sum.inr 0

private lemma fin1_sum_eq (i : Fin 1 ⊕ Fin 1) : i = idx0 ∨ i = idx1 := by
  rcases i with ⟨i⟩ | ⟨i⟩ <;> [exact Or.inl (by simp [idx0, Fin.eq_zero]);
    exact Or.inr (by simp [idx1, Fin.eq_zero])]

/-- Extract the coefficient `P_n ∈ SuperDiffCoeff F₀` of `D^n` in `P ∈ Ψ₁`, using the unique
`D`-series representation from `1 = e₀₀ + e₁₁`, `ξ = e₁₀`, `D = e₀₁ + ∂_x e₁₀`, `ξ D = e₁₁`. -/
def coeff (P : SuperPseudoDiffOp δ₀) (n : ℤ) : SuperDiffCoeff F₀ :=
  if Even n then
    let m : ℤ := n / 2
    ⟨(P.toMatrix idx0 idx0).coeff m,
      (P.toMatrix idx1 idx0).coeff m - (P.toMatrix idx0 idx1).coeff (m - 1)⟩
  else
    let m : ℤ := (n - 1) / 2
    ⟨(P.toMatrix idx0 idx1).coeff m,
      (P.toMatrix idx1 idx1).coeff m - (P.toMatrix idx0 idx0).coeff m⟩

@[simp, grind =] theorem coeff_even (P : SuperPseudoDiffOp δ₀) (m : ℤ) :
    P.coeff (2 * m) = ⟨(P.toMatrix idx0 idx0).coeff m,
      (P.toMatrix idx1 idx0).coeff m - (P.toMatrix idx0 idx1).coeff (m - 1)⟩ := by
  have hm : (2 * m) / 2 = m := Int.mul_ediv_cancel_left m (by decide)
  simp only [coeff, even_two, Even.mul_right, ↓reduceIte, hm]

@[simp, grind =] theorem coeff_odd (P : SuperPseudoDiffOp δ₀) (m : ℤ) :
    P.coeff (2 * m + 1) = ⟨(P.toMatrix idx0 idx1).coeff m,
      (P.toMatrix idx1 idx1).coeff m - (P.toMatrix idx0 idx0).coeff m⟩ := by
  have hno : ¬ Even (2 * m + 1) := Int.not_even_two_mul_add_one m
  have hm : (2 * m + 1 - 1) / 2 = m := by
    rw [add_sub_cancel_right]; exact Int.mul_ediv_cancel_left m (by decide)
  simp only [coeff, hno, ↓reduceIte, hm]

@[simp] theorem coeff_zero_apply (n : ℤ) : (0 : SuperPseudoDiffOp δ₀).coeff n = 0 := by
  dsimp only [coeff]; split_ifs <;> ext <;> simp

@[simp] theorem coeff_add (P Q : SuperPseudoDiffOp δ₀) (n : ℤ) :
    (P + Q).coeff n = P.coeff n + Q.coeff n := by
  dsimp only [coeff]; split_ifs <;> ext <;> simp <;> ring

@[simp] theorem coeff_neg (P : SuperPseudoDiffOp δ₀) (n : ℤ) : (-P).coeff n = -P.coeff n := by
  dsimp only [coeff]; split_ifs <;> ext <;> simp <;> ring

@[simp] theorem coeff_sub (P Q : SuperPseudoDiffOp δ₀) (n : ℤ) :
    (P - Q).coeff n = P.coeff n - Q.coeff n := by
  dsimp only [coeff]; split_ifs <;> ext <;> simp <;> ring

@[simp] theorem coeff_smul (r : R) (P : SuperPseudoDiffOp δ₀) (n : ℤ) :
    (r • P).coeff n = r • P.coeff n := by
  dsimp only [coeff]; split_ifs <;> ext <;> simp [smul_sub]

/-- Canonical embedding `C : SuperDiffCoeff F₀ →ₐ[R] SuperPseudoDiffOp δ₀` of `F₀[ξ]`. -/
@[expose] def C (δ₀ : Derivation R F₀ F₀) : SuperDiffCoeff F₀ →ₐ[R] SuperPseudoDiffOp δ₀ where
  toFun u := ⟨Matrix.of fun i j ↦ match i, j with
    | Sum.inl _, Sum.inl _ => PseudoDiffOp.C δ₀ u.even
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr _, Sum.inl _ => PseudoDiffOp.C δ₀ u.odd
    | Sum.inr _, Sum.inr _ => PseudoDiffOp.C δ₀ u.even⟩
  map_one' := by
    ext i j m; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
      simp [idx0, idx1]
  map_mul' u v := by
    ext i j m; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
      simp [idx0, idx1, Matrix.mul_apply, Fintype.sum_sum_type, add_comm]
  map_zero' := by
    ext i j m; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
      simp [idx0, idx1]
  map_add' u v := by
    ext i j m; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
      simp [idx0, idx1]
  commutes' r := by
    have halg : (algebraMap R (SuperDiffCoeff F₀) r).even = algebraMap R F₀ r ∧
        (algebraMap R (SuperDiffCoeff F₀) r).odd = 0 := ⟨rfl, rfl⟩
    ext i j m; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl
    · simp [idx0, halg.1, Matrix.algebraMap_eq_diagonal]
    · simp [idx0, idx1, Matrix.algebraMap_eq_diagonal]
    · simp [idx0, idx1, halg.2, Matrix.algebraMap_eq_diagonal]
    · simp [idx1, halg.1, Matrix.algebraMap_eq_diagonal]

private lemma C_toMatrix_apply (u : SuperDiffCoeff F₀) :
    (C δ₀ u).toMatrix = Matrix.of fun i j ↦ match i, j with
      | Sum.inl _, Sum.inl _ => PseudoDiffOp.C δ₀ u.even
      | Sum.inl _, Sum.inr _ => 0
      | Sum.inr _, Sum.inl _ => PseudoDiffOp.C δ₀ u.odd
      | Sum.inr _, Sum.inr _ => PseudoDiffOp.C δ₀ u.even := rfl

/-- Odd derivation operator `D = ∂_ξ + ξ ∂_x` in `SuperPseudoDiffOp δ₀`. -/
@[expose] def D (δ₀ : Derivation R F₀ F₀) : SuperPseudoDiffOp δ₀ :=
  ⟨Matrix.of fun i j ↦ match i, j with
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inl _, Sum.inr _ => 1
    | Sum.inr _, Sum.inl _ => PseudoDiffOp.D δ₀
    | Sum.inr _, Sum.inr _ => 0⟩

/-- Formal inverse `D⁻¹ = ∂_x⁻¹ ∂_ξ + ξ` in `SuperPseudoDiffOp δ₀`. -/
@[expose] def DInv (δ₀ : Derivation R F₀ F₀) : SuperPseudoDiffOp δ₀ :=
  ⟨Matrix.of fun i j ↦ match i, j with
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inl _, Sum.inr _ => PseudoDiffOp.DInv δ₀
    | Sum.inr _, Sum.inl _ => 1
    | Sum.inr _, Sum.inr _ => 0⟩

@[simp] theorem D_mul_DInv : D δ₀ * DInv δ₀ = 1 := by
  ext i j; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
    simp [D, DInv, idx0, idx1, Matrix.mul_apply, Fintype.sum_sum_type]

@[simp] theorem DInv_mul_D : DInv δ₀ * D δ₀ = 1 := by
  ext i j; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
    simp [D, DInv, idx0, idx1, Matrix.mul_apply, Fintype.sum_sum_type]

/-- Square identity `D^2 = ∂_x` for the odd derivation `D = ∂_ξ + ξ ∂_x`. -/
theorem D_mul_D : D δ₀ * D δ₀ =
    ⟨Matrix.of fun i j ↦ match i, j with
      | Sum.inl _, Sum.inl _ => PseudoDiffOp.D δ₀
      | Sum.inr _, Sum.inr _ => PseudoDiffOp.D δ₀
      | _, _ => 0⟩ := by
  ext i j; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
    simp [D, idx0, idx1, Matrix.mul_apply, Fintype.sum_sum_type]

/-- Super-Leibniz identity for `D * C δ₀ u` in `SuperPseudoDiffOp δ₀`. -/
theorem D_mul_C (u : SuperDiffCoeff F₀) :
    D δ₀ * C δ₀ u = C δ₀ (SuperDiffCoeff.superDeriv R F₀ δ₀ u) +
      C δ₀ (Superalgebra.parityInvolution (SuperDiffCoeff.grading R F₀) u) * D δ₀ := by
  have hpi : Superalgebra.parityInvolution (SuperDiffCoeff.grading R F₀) u =
      ⟨u.even, -u.odd⟩ := by
    have h01 : u = ⟨u.even, 0⟩ + ⟨0, u.odd⟩ := by ext <;> simp
    conv_lhs => rw [h01]
    rw [map_add,
      Superalgebra.parityInvolution_of_mem_zero (SuperDiffCoeff.grading R F₀)
        ((SuperDiffCoeff.mem_grading_zero_iff R F₀).mpr rfl),
      Superalgebra.parityInvolution_of_mem_one (SuperDiffCoeff.grading R F₀)
        ((SuperDiffCoeff.mem_grading_one_iff R F₀).mpr rfl)]
    ext <;> simp
  rw [hpi]
  refine SuperPseudoDiffOp.ext (Matrix.ext fun i j ↦ ?_)
  rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
    simp only [toMatrix_mul, toMatrix_add, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_one, Matrix.add_apply, D, C_toMatrix_apply, idx0, idx1, Matrix.of_apply,
      SuperDiffCoeff.superDeriv_apply, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero,
      map_neg]
  · rw [PseudoDiffOp.D_mul_C, add_comm]
  · abel

@[simp] theorem coeff_C_zero (u : SuperDiffCoeff F₀) : (C δ₀ u).coeff 0 = u := by
  change (C δ₀ u).coeff (2 * 0) = u; rw [coeff_even]; ext <;> simp [C, idx0, idx1]

@[simp] theorem coeff_D_one : (D δ₀).coeff 1 = (1 : SuperDiffCoeff F₀) := by
  change (D δ₀).coeff (2 * 0 + 1) = 1; rw [coeff_odd]; ext <;> simp [D, idx0, idx1]

end AlgebraAndGrading

/-! ### 3. Grading, Manin--Radul supertrace, and ordinary trace residue -/

section Grading

variable (R F₀ : Type*) [CommRing R] [CommRing F₀] [Algebra R F₀] (δ₀ : Derivation R F₀ F₀)

/-- Canonical `(1|1)` block `ZMod 2`-grading on `SuperPseudoDiffOp δ₀` (even = diagonal blocks,
odd = anti-diagonal blocks). -/
def grading (i : ZMod 2) : Submodule R (SuperPseudoDiffOp δ₀) where
  carrier := if i = 0 then {P | P.toMatrix idx0 idx1 = 0 ∧ P.toMatrix idx1 idx0 = 0}
    else {P | P.toMatrix idx0 idx0 = 0 ∧ P.toMatrix idx1 idx1 = 0}
  zero_mem' := by by_cases hi : i = 0 <;> simp [hi]
  add_mem' {P Q} hP hQ := by by_cases hi : i = 0 <;> simp_all
  smul_mem' r P hP := by by_cases hi : i = 0 <;> simp_all

variable {R F₀ δ₀}

@[simp, grind =] theorem mem_grading_zero_iff {P : SuperPseudoDiffOp δ₀} :
    P ∈ grading R F₀ δ₀ 0 ↔ P.toMatrix idx0 idx1 = 0 ∧ P.toMatrix idx1 idx0 = 0 := by
  simp [grading]

@[simp, grind =] theorem mem_grading_one_iff {P : SuperPseudoDiffOp δ₀} :
    P ∈ grading R F₀ δ₀ 1 ↔ P.toMatrix idx0 idx0 = 0 ∧ P.toMatrix idx1 idx1 = 0 := by
  simp [grading]

instance instDecompositionGrading : DirectSum.Decomposition (grading R F₀ δ₀) :=
  let f0 : SuperPseudoDiffOp δ₀ →ₗ[R] SuperPseudoDiffOp δ₀ :=
    { toFun := fun P ↦ ⟨Matrix.of fun a b ↦ match a, b with
        | Sum.inl _, Sum.inl _ => P.toMatrix idx0 idx0
        | Sum.inr _, Sum.inr _ => P.toMatrix idx1 idx1
        | _, _ => 0⟩
      map_add' := fun P Q ↦ by
        ext a b; rcases fin1_sum_eq a with rfl | rfl <;> rcases fin1_sum_eq b with rfl | rfl <;>
          simp [idx0, idx1]
      map_smul' := fun r P ↦ by
        ext a b; rcases fin1_sum_eq a with rfl | rfl <;> rcases fin1_sum_eq b with rfl | rfl <;>
          simp [idx0, idx1] }
  let f1 : SuperPseudoDiffOp δ₀ →ₗ[R] SuperPseudoDiffOp δ₀ :=
    { toFun := fun P ↦ ⟨Matrix.of fun a b ↦ match a, b with
        | Sum.inl _, Sum.inr _ => P.toMatrix idx0 idx1
        | Sum.inr _, Sum.inl _ => P.toMatrix idx1 idx0
        | _, _ => 0⟩
      map_add' := fun P Q ↦ by
        ext a b; rcases fin1_sum_eq a with rfl | rfl <;> rcases fin1_sum_eq b with rfl | rfl <;>
          simp [idx0, idx1]
      map_smul' := fun r P ↦ by
        ext a b; rcases fin1_sum_eq a with rfl | rfl <;> rcases fin1_sum_eq b with rfl | rfl <;>
          simp [idx0, idx1] }
  let p0 : SuperPseudoDiffOp δ₀ →ₗ[R] ↥(grading R F₀ δ₀ 0) :=
    f0.codRestrict (grading R F₀ δ₀ 0) fun _ ↦ mem_grading_zero_iff.mpr ⟨rfl, rfl⟩
  let p1 : SuperPseudoDiffOp δ₀ →ₗ[R] ↥(grading R F₀ δ₀ 1) :=
    f1.codRestrict (grading R F₀ δ₀ 1) fun _ ↦ mem_grading_one_iff.mpr ⟨rfl, rfl⟩
  DirectSum.Decomposition.ofLinearMap (grading R F₀ δ₀)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(grading R F₀ δ₀ i)) 0).comp p0 +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(grading R F₀ δ₀ i)) 1).comp p1)
    (LinearMap.ext fun P ↦ by
      ext a b; rcases fin1_sum_eq a with rfl | rfl <;> rcases fin1_sum_eq b with rfl | rfl <;>
        simp [p0, p1, f0, f1, idx0, idx1])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
      · have hy := mem_grading_zero_iff.mp y.property
        have h0 : p0 (y : SuperPseudoDiffOp δ₀) = y := Subtype.ext <| SuperPseudoDiffOp.ext <| by
          refine Matrix.ext fun a b ↦ ?_
          rcases fin1_sum_eq a with rfl | rfl <;> rcases fin1_sum_eq b with rfl | rfl
          · rfl
          · exact hy.1.symm
          · exact hy.2.symm
          · rfl
        have h1 : p1 (y : SuperPseudoDiffOp δ₀) = 0 := Subtype.ext <| SuperPseudoDiffOp.ext <| by
          refine Matrix.ext fun a b ↦ ?_
          rcases fin1_sum_eq a with rfl | rfl <;> rcases fin1_sum_eq b with rfl | rfl
          · rfl
          · exact hy.1
          · exact hy.2
          · rfl
        rw [h0, h1, map_zero, add_zero]
      · have hy := mem_grading_one_iff.mp y.property
        have h0 : p0 (y : SuperPseudoDiffOp δ₀) = 0 := Subtype.ext <| SuperPseudoDiffOp.ext <| by
          refine Matrix.ext fun a b ↦ ?_
          rcases fin1_sum_eq a with rfl | rfl <;> rcases fin1_sum_eq b with rfl | rfl
          · exact hy.1
          · rfl
          · rfl
          · exact hy.2
        have h1 : p1 (y : SuperPseudoDiffOp δ₀) = y := Subtype.ext <| SuperPseudoDiffOp.ext <| by
          refine Matrix.ext fun a b ↦ ?_
          rcases fin1_sum_eq a with rfl | rfl <;> rcases fin1_sum_eq b with rfl | rfl
          · exact hy.1.symm
          · rfl
          · rfl
          · exact hy.2.symm
        rw [h0, h1, map_zero, zero_add])

instance instGradedAlgebraGrading : GradedAlgebra (grading R F₀ δ₀) :=
  { instDecompositionGrading with
    one_mem := mem_grading_zero_iff.mpr ⟨rfl, rfl⟩
    mul_mem := fun {i j P Q} hP hQ ↦ by
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
        rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
      · rw [add_zero, mem_grading_zero_iff]; rcases mem_grading_zero_iff.mp hP with ⟨hP01, hP10⟩
        rcases mem_grading_zero_iff.mp hQ with ⟨hQ01, hQ10⟩
        simp only [idx0, idx1] at hP01 hP10 hQ01 hQ10
        constructor <;> simp [idx0, idx1, Matrix.mul_apply, Fintype.sum_sum_type,
          hP01, hP10, hQ01, hQ10]
      · rw [zero_add, mem_grading_one_iff]; rcases mem_grading_zero_iff.mp hP with ⟨hP01, hP10⟩
        rcases mem_grading_one_iff.mp hQ with ⟨hQ00, hQ11⟩
        simp only [idx0, idx1] at hP01 hP10 hQ00 hQ11
        constructor <;> simp [idx0, idx1, Matrix.mul_apply, Fintype.sum_sum_type,
          hP01, hP10, hQ00, hQ11]
      · rw [add_zero, mem_grading_one_iff]; rcases mem_grading_one_iff.mp hP with ⟨hP00, hP11⟩
        rcases mem_grading_zero_iff.mp hQ with ⟨hQ01, hQ10⟩
        simp only [idx0, idx1] at hP00 hP11 hQ01 hQ10
        constructor <;> simp [idx0, idx1, Matrix.mul_apply, Fintype.sum_sum_type,
          hP00, hP11, hQ01, hQ10]
      · rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_grading_zero_iff]
        rcases mem_grading_one_iff.mp hP with ⟨hP00, hP11⟩
        rcases mem_grading_one_iff.mp hQ with ⟨hQ00, hQ11⟩
        simp only [idx0, idx1] at hP00 hP11 hQ00 hQ11
        constructor <;> simp [idx0, idx1, Matrix.mul_apply, Fintype.sum_sum_type,
          hP00, hP11, hQ00, hQ11] }

theorem D_mem_grading_one : D δ₀ ∈ grading R F₀ δ₀ 1 := mem_grading_one_iff.mpr ⟨rfl, rfl⟩

theorem DInv_mem_grading_one : DInv δ₀ ∈ grading R F₀ δ₀ 1 := mem_grading_one_iff.mpr ⟨rfl, rfl⟩

/-- Manin--Radul even superresidue on `Ψ₁ = F₀[ξ]((D⁻¹))`: `(P.coeff (-1)).odd`, equal to the
`Mat(1|1, Ψ₀)` supertrace residue `adlerResidue (P₁₁ - P₀₀)`. -/
@[expose] def maninRadulSuperResidue (δ₀ : Derivation R F₀ F₀) :
    SuperPseudoDiffOp δ₀ →ₗ[R] F₀ where
  toFun P := (P.coeff (-1)).odd
  map_add' P Q := by rw [coeff_add, SuperDiffCoeff.add_odd]
  map_smul' r P := by rw [coeff_smul, SuperDiffCoeff.smul_odd, RingHom.id_apply]

@[simp, grind =] theorem maninRadulSuperResidue_apply (P : SuperPseudoDiffOp δ₀) :
    maninRadulSuperResidue δ₀ P = (P.coeff (-1)).odd := rfl

theorem maninRadulSuperResidue_eq_adlerResidue (P : SuperPseudoDiffOp δ₀) :
    maninRadulSuperResidue δ₀ P =
      PseudoDiffOp.adlerResidue δ₀ (P.toMatrix idx1 idx1 - P.toMatrix idx0 idx0) := by
  have hm1 : (-1 : ℤ) = 2 * (-1 : ℤ) + 1 := by ring
  rw [maninRadulSuperResidue_apply, hm1, coeff_odd]; simp [PseudoDiffOp.adlerResidue_apply]

theorem maninRadulSuperResidue_of_mem_one {P : SuperPseudoDiffOp δ₀}
    (hP : P ∈ grading R F₀ δ₀ 1) : maninRadulSuperResidue δ₀ P = 0 := by
  rw [maninRadulSuperResidue_eq_adlerResidue]
  rcases mem_grading_one_iff.mp hP with ⟨h0, h1⟩; simp [h0, h1]

theorem maninRadulSuperResidue_C_mul_DInv (u : SuperDiffCoeff F₀) :
    maninRadulSuperResidue δ₀ (C δ₀ u * DInv δ₀) = u.odd := by
  rw [maninRadulSuperResidue_eq_adlerResidue]
  simp [C, DInv, idx0, idx1, Matrix.mul_apply, Fintype.sum_sum_type]

/-- **Manin--Radul superresidue theorem**: `maninRadulSuperResidue δ₀` sends every supercommutator
to `LinearMap.range δ₀.toLinearMap`. -/
theorem maninRadulSuperResidue_supercomm_mem_range {i j : ZMod 2} {P Q : SuperPseudoDiffOp δ₀}
    (hP : P ∈ grading R F₀ δ₀ i) (hQ : Q ∈ grading R F₀ δ₀ j) :
    maninRadulSuperResidue δ₀ (Superalgebra.supercommutator i j P Q) ∈
      LinearMap.range δ₀.toLinearMap := by
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
  · rw [Superalgebra.supercommutator_zero_left, maninRadulSuperResidue_eq_adlerResidue]
    rcases mem_grading_zero_iff.mp hP with ⟨hP01, hP10⟩
    rcases mem_grading_zero_iff.mp hQ with ⟨hQ01, hQ10⟩
    simp only [idx0, idx1] at hP01 hP10 hQ01 hQ10
    have heq : (P * Q - Q * P).toMatrix idx1 idx1 - (P * Q - Q * P).toMatrix idx0 idx0 =
        (P.toMatrix idx1 idx1 * Q.toMatrix idx1 idx1 -
          Q.toMatrix idx1 idx1 * P.toMatrix idx1 idx1) -
        (P.toMatrix idx0 idx0 * Q.toMatrix idx0 idx0 -
          Q.toMatrix idx0 idx0 * P.toMatrix idx0 idx0) := by
      simp [idx0, idx1, Matrix.mul_apply, Fintype.sum_sum_type, hP01, hP10, hQ01, hQ10]
    rw [heq, map_sub]
    exact sub_mem (PseudoDiffOp.adlerResidue_lie_mem_range _ _)
      (PseudoDiffOp.adlerResidue_lie_mem_range _ _)
  · have hmem : Superalgebra.supercommutator (0 : ZMod 2) 1 P Q ∈ grading R F₀ δ₀ 1 := by
      have h := Superalgebra.supercommutator_mem (𝒜 := grading R F₀ δ₀) hP hQ
      rwa [zero_add] at h
    rw [maninRadulSuperResidue_of_mem_one hmem]; exact (LinearMap.range δ₀.toLinearMap).zero_mem
  · have hmem : Superalgebra.supercommutator (1 : ZMod 2) 0 P Q ∈ grading R F₀ δ₀ 1 := by
      have h := Superalgebra.supercommutator_mem (𝒜 := grading R F₀ δ₀) hP hQ
      rwa [add_zero] at h
    rw [maninRadulSuperResidue_of_mem_one hmem]; exact (LinearMap.range δ₀.toLinearMap).zero_mem
  · rw [Superalgebra.supercommutator_one_one, maninRadulSuperResidue_eq_adlerResidue]
    rcases mem_grading_one_iff.mp hP with ⟨hP00, hP11⟩
    rcases mem_grading_one_iff.mp hQ with ⟨hQ00, hQ11⟩
    simp only [idx0, idx1] at hP00 hP11 hQ00 hQ11
    have heq : (P * Q + Q * P).toMatrix idx1 idx1 - (P * Q + Q * P).toMatrix idx0 idx0 =
        (P.toMatrix idx1 idx0 * Q.toMatrix idx0 idx1 -
          Q.toMatrix idx0 idx1 * P.toMatrix idx1 idx0) +
        (Q.toMatrix idx1 idx0 * P.toMatrix idx0 idx1 -
          P.toMatrix idx0 idx1 * Q.toMatrix idx1 idx0) := by
      simp [idx0, idx1, Matrix.mul_apply, Fintype.sum_sum_type, hP00, hP11, hQ00, hQ11]; abel
    rw [heq, map_add]
    exact add_mem (PseudoDiffOp.adlerResidue_lie_mem_range _ _)
      (PseudoDiffOp.adlerResidue_lie_mem_range _ _)

/-- Manin--Radul even integral supertrace `P ↦ int (maninRadulSuperResidue δ₀ P)` on `Ψ₁`. -/
@[expose] def maninRadulIntegralSupertrace (δ₀ : Derivation R F₀ F₀) (int : F₀ →ₗ[R] R) :
    SuperPseudoDiffOp δ₀ →ₗ[R] R :=
  int.comp (maninRadulSuperResidue δ₀)

@[simp, grind =] theorem maninRadulIntegralSupertrace_apply (int : F₀ →ₗ[R] R)
    (P : SuperPseudoDiffOp δ₀) :
    maninRadulIntegralSupertrace δ₀ int P = int (maninRadulSuperResidue δ₀ P) := rfl

theorem maninRadulIntegralSupertrace_supercomm_eq_zero (int : F₀ →ₗ[R] R)
    (hint : ∀ f : F₀, int (δ₀ f) = 0) {i j : ZMod 2} {P Q : SuperPseudoDiffOp δ₀}
    (hP : P ∈ grading R F₀ δ₀ i) (hQ : Q ∈ grading R F₀ δ₀ j) :
    maninRadulIntegralSupertrace δ₀ int (Superalgebra.supercommutator i j P Q) = 0 := by
  obtain ⟨h, hh⟩ := maninRadulSuperResidue_supercomm_mem_range hP hQ
  rw [maninRadulIntegralSupertrace_apply, ← hh]; exact hint h

/-- Ordinary associative trace residue on `Ψ₁`: `2 • (P.coeff (-2)).even + (P.coeff (-1)).odd`,
matching `PseudoDiffOp.adlerResidue δ₀ (Matrix.trace P.toMatrix)` on `Mat(1|1, Ψ₀)`. -/
@[expose] def ordResidue (δ₀ : Derivation R F₀ F₀) : SuperPseudoDiffOp δ₀ →ₗ[R] F₀ where
  toFun P := (2 : ℤ) • (P.coeff (-2)).even + (P.coeff (-1)).odd
  map_add' P Q := by
    rw [coeff_add, coeff_add, SuperDiffCoeff.add_even, SuperDiffCoeff.add_odd, smul_add]; abel
  map_smul' r P := by
    rw [coeff_smul, coeff_smul, SuperDiffCoeff.smul_even, SuperDiffCoeff.smul_odd,
      smul_add, smul_comm (2 : ℤ) r, RingHom.id_apply]

@[simp, grind =] theorem ordResidue_apply (P : SuperPseudoDiffOp δ₀) :
    ordResidue δ₀ P = (2 : ℤ) • (P.coeff (-2)).even + (P.coeff (-1)).odd := rfl

theorem ordResidue_eq_adlerResidue_trace (P : SuperPseudoDiffOp δ₀) :
    ordResidue δ₀ P = PseudoDiffOp.adlerResidue δ₀ P.toMatrix.trace := by
  have hm2 : (-2 : ℤ) = 2 * (-1 : ℤ) := by ring
  have hm1 : (-1 : ℤ) = 2 * (-1 : ℤ) + 1 := by ring
  have htr : P.toMatrix.trace = P.toMatrix idx0 idx0 + P.toMatrix idx1 idx1 := by
    simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, idx0, idx1]
  rw [ordResidue_apply, hm2, coeff_even, hm1, coeff_odd, htr, map_add]
  change (2 : ℤ) • (P.toMatrix idx0 idx0).coeff (-1) +
      ((P.toMatrix idx1 idx1).coeff (-1) - (P.toMatrix idx0 idx0).coeff (-1)) =
    (P.toMatrix idx0 idx0).coeff (-1) + (P.toMatrix idx1 idx1).coeff (-1)
  rw [two_zsmul]; abel

theorem ordResidue_of_mem_one {P : SuperPseudoDiffOp δ₀} (hP : P ∈ grading R F₀ δ₀ 1) :
    ordResidue δ₀ P = 0 := by
  rw [ordResidue_eq_adlerResidue_trace]
  rcases mem_grading_one_iff.mp hP with ⟨h0, h1⟩
  have htr : P.toMatrix.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Fin.sum_univ_one]
    simp only [idx0, idx1] at h0 h1; rw [h0, h1, add_zero]
  rw [htr, map_zero]

theorem ordResidue_lie_mem_range (P Q : SuperPseudoDiffOp δ₀) :
    ordResidue δ₀ (P * Q - Q * P) ∈ LinearMap.range δ₀.toLinearMap := by
  rw [ordResidue_eq_adlerResidue_trace]
  have htr : (P * Q - Q * P).toMatrix.trace =
      (P.toMatrix idx0 idx0 * Q.toMatrix idx0 idx0 -
        Q.toMatrix idx0 idx0 * P.toMatrix idx0 idx0) +
      (P.toMatrix idx0 idx1 * Q.toMatrix idx1 idx0 -
        Q.toMatrix idx1 idx0 * P.toMatrix idx0 idx1) +
      ((P.toMatrix idx1 idx0 * Q.toMatrix idx0 idx1 -
        Q.toMatrix idx0 idx1 * P.toMatrix idx1 idx0) +
       (P.toMatrix idx1 idx1 * Q.toMatrix idx1 idx1 -
        Q.toMatrix idx1 idx1 * P.toMatrix idx1 idx1)) := by
    simp only [toMatrix_sub, toMatrix_mul, Matrix.trace, Matrix.diag, Matrix.sub_apply,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, idx0, idx1]
    abel
  rw [htr, map_add, map_add, map_add]
  exact add_mem (add_mem (PseudoDiffOp.adlerResidue_lie_mem_range _ _)
      (PseudoDiffOp.adlerResidue_lie_mem_range _ _))
    (add_mem (PseudoDiffOp.adlerResidue_lie_mem_range _ _)
      (PseudoDiffOp.adlerResidue_lie_mem_range _ _))

/-- Ordinary integral trace `P ↦ int (ordResidue δ₀ P)` vanishing on `[Ψ₁, Ψ₁]` and `(Ψ₁)₁`. -/
@[expose] def ordIntegralTrace (δ₀ : Derivation R F₀ F₀) (int : F₀ →ₗ[R] R) :
    SuperPseudoDiffOp δ₀ →ₗ[R] R :=
  int.comp (ordResidue δ₀)

@[simp, grind =] theorem ordIntegralTrace_apply (int : F₀ →ₗ[R] R) (P : SuperPseudoDiffOp δ₀) :
    ordIntegralTrace δ₀ int P = int (ordResidue δ₀ P) := rfl

theorem ordIntegralTrace_mul_comm (int : F₀ →ₗ[R] R) (hint : ∀ f : F₀, int (δ₀ f) = 0)
    (P Q : SuperPseudoDiffOp δ₀) :
    ordIntegralTrace δ₀ int (P * Q) = ordIntegralTrace δ₀ int (Q * P) := by
  apply sub_eq_zero.mp; rw [← map_sub, ordIntegralTrace_apply]
  obtain ⟨h, hh⟩ := ordResidue_lie_mem_range P Q; rw [← hh]; exact hint h

theorem ordIntegralTrace_of_mem_one (int : F₀ →ₗ[R] R) {P : SuperPseudoDiffOp δ₀}
    (hP : P ∈ grading R F₀ δ₀ 1) : ordIntegralTrace δ₀ int P = 0 := by
  rw [ordIntegralTrace_apply, ordResidue_of_mem_one hP, map_zero]

/-- Quotient form of the Manin--Radul even supertrace on `Ψ₁`, valued in
`F₀ ⧸ LinearMap.range δ₀.toLinearMap`. -/
@[expose] def maninRadulQuotientSupertrace (δ₀ : Derivation R F₀ F₀) :
    SuperPseudoDiffOp δ₀ →ₗ[R] (F₀ ⧸ LinearMap.range δ₀.toLinearMap) :=
  (LinearMap.range δ₀.toLinearMap).mkQ.comp (maninRadulSuperResidue δ₀)

@[simp] theorem maninRadulQuotientSupertrace_apply (P : SuperPseudoDiffOp δ₀) :
    maninRadulQuotientSupertrace δ₀ P =
      (LinearMap.range δ₀.toLinearMap).mkQ (maninRadulSuperResidue δ₀ P) := rfl

theorem maninRadulQuotientSupertrace_eq_adlerQuotientTrace (P : SuperPseudoDiffOp δ₀) :
    maninRadulQuotientSupertrace δ₀ P =
      PseudoDiffOp.adlerQuotientTrace δ₀ (P.toMatrix idx1 idx1 - P.toMatrix idx0 idx0) := by
  rw [maninRadulQuotientSupertrace_apply, maninRadulSuperResidue_eq_adlerResidue,
    PseudoDiffOp.adlerQuotientTrace_apply]

theorem maninRadulQuotientSupertrace_of_mem_one {P : SuperPseudoDiffOp δ₀}
    (hP : P ∈ grading R F₀ δ₀ 1) : maninRadulQuotientSupertrace δ₀ P = 0 := by
  rw [maninRadulQuotientSupertrace_apply, maninRadulSuperResidue_of_mem_one hP, map_zero]

theorem maninRadulQuotientSupertrace_supercomm_eq_zero {i j : ZMod 2}
    {P Q : SuperPseudoDiffOp δ₀} (hP : P ∈ grading R F₀ δ₀ i) (hQ : Q ∈ grading R F₀ δ₀ j) :
    maninRadulQuotientSupertrace δ₀ (Superalgebra.supercommutator i j P Q) = 0 := by
  rw [maninRadulQuotientSupertrace_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact maninRadulSuperResidue_supercomm_mem_range hP hQ

theorem maninRadulQuotientSupertrace_surjective :
    Function.Surjective (maninRadulQuotientSupertrace δ₀) := fun q ↦ by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ q
  refine ⟨C δ₀ ⟨0, f⟩ * DInv δ₀, ?_⟩
  rw [maninRadulQuotientSupertrace_apply, maninRadulSuperResidue_C_mul_DInv]

/-- Quotient form of the ordinary Lie trace on `Ψ₁`, valued in
`F₀ ⧸ LinearMap.range δ₀.toLinearMap`. -/
@[expose] def ordQuotientTrace (δ₀ : Derivation R F₀ F₀) :
    SuperPseudoDiffOp δ₀ →ₗ[R] (F₀ ⧸ LinearMap.range δ₀.toLinearMap) :=
  (LinearMap.range δ₀.toLinearMap).mkQ.comp (ordResidue δ₀)

@[simp] theorem ordQuotientTrace_apply (P : SuperPseudoDiffOp δ₀) :
    ordQuotientTrace δ₀ P = (LinearMap.range δ₀.toLinearMap).mkQ (ordResidue δ₀ P) := rfl

theorem ordQuotientTrace_eq_adlerQuotientTrace (P : SuperPseudoDiffOp δ₀) :
    ordQuotientTrace δ₀ P = PseudoDiffOp.adlerQuotientTrace δ₀ P.toMatrix.trace := by
  rw [ordQuotientTrace_apply, ordResidue_eq_adlerResidue_trace,
    PseudoDiffOp.adlerQuotientTrace_apply]

theorem ordQuotientTrace_of_mem_one {P : SuperPseudoDiffOp δ₀} (hP : P ∈ grading R F₀ δ₀ 1) :
    ordQuotientTrace δ₀ P = 0 := by
  rw [ordQuotientTrace_apply, ordResidue_of_mem_one hP, map_zero]

theorem ordQuotientTrace_mul_comm (P Q : SuperPseudoDiffOp δ₀) :
    ordQuotientTrace δ₀ (P * Q) = ordQuotientTrace δ₀ (Q * P) := by
  apply sub_eq_zero.mp
  rw [← map_sub, ordQuotientTrace_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ordResidue_lie_mem_range P Q

theorem ordQuotientTrace_surjective : Function.Surjective (ordQuotientTrace δ₀) := fun q ↦ by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ q
  refine ⟨C δ₀ ⟨0, f⟩ * DInv δ₀, ?_⟩
  have htr : (C δ₀ ⟨0, f⟩ * DInv δ₀).toMatrix.trace = PseudoDiffOp.monomial δ₀ (-1) f := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Fin.sum_univ_one, toMatrix_mul]
    simp [C, DInv, Matrix.mul_apply, Fintype.sum_sum_type, PseudoDiffOp.monomial_eq_C_mul_dPow]
  rw [ordQuotientTrace_eq_adlerQuotientTrace, htr]
  simp [PseudoDiffOp.adlerQuotientTrace_apply]

end Grading

/-! ### 4. Vanishing of odd supertraces and uniqueness modulo total derivatives -/

section BlockUnits

variable {R F₀ : Type*} [CommRing R] [CommRing F₀] [Algebra R F₀] {δ₀ : Derivation R F₀ F₀}

private def e00 (P : PseudoDiffOp δ₀) : SuperPseudoDiffOp δ₀ :=
  ⟨Matrix.of fun i j ↦ match i, j with | Sum.inl _, Sum.inl _ => P | _, _ => 0⟩

private def e11 (P : PseudoDiffOp δ₀) : SuperPseudoDiffOp δ₀ :=
  ⟨Matrix.of fun i j ↦ match i, j with | Sum.inr _, Sum.inr _ => P | _, _ => 0⟩

private def e01 (P : PseudoDiffOp δ₀) : SuperPseudoDiffOp δ₀ :=
  ⟨Matrix.of fun i j ↦ match i, j with | Sum.inl _, Sum.inr _ => P | _, _ => 0⟩

private def e10 (P : PseudoDiffOp δ₀) : SuperPseudoDiffOp δ₀ :=
  ⟨Matrix.of fun i j ↦ match i, j with | Sum.inr _, Sum.inl _ => P | _, _ => 0⟩

private def e00Linear (δ₀ : Derivation R F₀ F₀) :
    PseudoDiffOp δ₀ →ₗ[R] SuperPseudoDiffOp δ₀ where
  toFun := e00
  map_add' P Q := by
    ext i j; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
      simp [e00, idx0, idx1]
  map_smul' r P := by
    ext i j; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
      simp [e00, idx0, idx1]

private def e11Linear (δ₀ : Derivation R F₀ F₀) :
    PseudoDiffOp δ₀ →ₗ[R] SuperPseudoDiffOp δ₀ where
  toFun := e11
  map_add' P Q := by
    ext i j; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
      simp [e11, idx0, idx1]
  map_smul' r P := by
    ext i j; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
      simp [e11, idx0, idx1]

private lemma e00_mem_zero {P : PseudoDiffOp δ₀} : e00 P ∈ grading R F₀ δ₀ 0 :=
  mem_grading_zero_iff.mpr ⟨rfl, rfl⟩

private lemma e11_mem_zero {P : PseudoDiffOp δ₀} : e11 P ∈ grading R F₀ δ₀ 0 :=
  mem_grading_zero_iff.mpr ⟨rfl, rfl⟩

private lemma e01_mem_one {P : PseudoDiffOp δ₀} : e01 P ∈ grading R F₀ δ₀ 1 :=
  mem_grading_one_iff.mpr ⟨rfl, rfl⟩

private lemma e10_mem_one {P : PseudoDiffOp δ₀} : e10 P ∈ grading R F₀ δ₀ 1 :=
  mem_grading_one_iff.mpr ⟨rfl, rfl⟩

private lemma e00_mul_e00 (P Q : PseudoDiffOp δ₀) : e00 P * e00 Q = e00 (P * Q) := by
  ext i j; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
    simp [e00, idx0, idx1, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma e11_mul_e11 (P Q : PseudoDiffOp δ₀) : e11 P * e11 Q = e11 (P * Q) := by
  ext i j; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
    simp [e11, idx0, idx1, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma e00_one_mul_e01 (P : PseudoDiffOp δ₀) :
    e00 (1 : PseudoDiffOp δ₀) * e01 P = e01 P := by
  ext i j; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
    simp [e00, e01, idx0, idx1, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma e01_mul_e00_one (P : PseudoDiffOp δ₀) :
    e01 P * e00 (1 : PseudoDiffOp δ₀) = 0 := by
  ext i j; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
    simp [e00, e01, idx0, idx1, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma e10_mul_e00_one (P : PseudoDiffOp δ₀) :
    e10 P * e00 (1 : PseudoDiffOp δ₀) = e10 P := by
  ext i j; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
    simp [e00, e10, idx0, idx1, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma e00_one_mul_e10 (P : PseudoDiffOp δ₀) :
    e00 (1 : PseudoDiffOp δ₀) * e10 P = 0 := by
  ext i j; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
    simp [e00, e10, idx0, idx1, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma e01_mul_e10_one (P : PseudoDiffOp δ₀) :
    e01 P * e10 (1 : PseudoDiffOp δ₀) = e00 P := by
  ext i j; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
    simp [e00, e01, e10, idx0, idx1, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma e10_one_mul_e01 (P : PseudoDiffOp δ₀) :
    e10 (1 : PseudoDiffOp δ₀) * e01 P = e11 P := by
  ext i j; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
    simp [e11, e01, e10, idx0, idx1, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma eq_e00_add_e11_add_e01_add_e10 (X : SuperPseudoDiffOp δ₀) :
    X = e00 (X.toMatrix idx0 idx0) + e11 (X.toMatrix idx1 idx1) +
      e01 (X.toMatrix idx0 idx1) + e10 (X.toMatrix idx1 idx0) := by
  ext i j; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
    simp [e00, e11, e01, e10, idx0, idx1]

private lemma eq_e01_add_e10_of_mem_one {X : SuperPseudoDiffOp δ₀}
    (hX : X ∈ grading R F₀ δ₀ 1) :
    X = e01 (X.toMatrix idx0 idx1) + e10 (X.toMatrix idx1 idx0) := by
  rcases mem_grading_one_iff.mp hX with ⟨h00, h11⟩
  conv_lhs => rw [eq_e00_add_e11_add_e01_add_e10 X]
  rw [h00, h11]
  ext i j; rcases fin1_sum_eq i with rfl | rfl <;> rcases fin1_sum_eq j with rfl | rfl <;>
    simp [e00, e11, e01, e10, idx0, idx1]

end BlockUnits

/-- Every odd element of `SuperPseudoDiffOp δ₀` lies in the derived submodule `[Ψ₁, Ψ₁]_s`,
over any commutative ring `R`. -/
theorem grading_one_le_derivedSubmodule (R F₀ : Type*) [CommRing R] [CommRing F₀]
    [Algebra R F₀] (δ₀ : Derivation R F₀ F₀) :
    let _ := LieSuperalgebra.ofGradedAlgebra (grading R F₀ δ₀)
    grading R F₀ δ₀ 1 ≤ LieSuperalgebra.derivedSubmodule (grading R F₀ δ₀) := by
  dsimp only
  let _ := LieSuperalgebra.ofGradedAlgebra (grading R F₀ δ₀)
  intro X hX
  rw [eq_e01_add_e10_of_mem_one (X := X) hX]
  refine Submodule.add_mem _ ?_ ?_
  · have hbr : (LieSuperalgebra.ofGradedAlgebra (grading R F₀ δ₀)).bracket
        (e00 (1 : PseudoDiffOp δ₀)) (e01 (X.toMatrix idx0 idx1)) =
        e01 (X.toMatrix idx0 idx1) := by
      rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem (grading R F₀ δ₀)
          e00_mem_zero e01_mem_one, Superalgebra.supercommutator_zero_left,
        e00_one_mul_e01, e01_mul_e00_one, sub_zero]
    rw [← hbr]
    exact LieSuperalgebra.bracket_mem_derivedSubmodule (grading R F₀ δ₀) _ _
  · have hbr : (LieSuperalgebra.ofGradedAlgebra (grading R F₀ δ₀)).bracket
        (e10 (X.toMatrix idx1 idx0)) (e00 (1 : PseudoDiffOp δ₀)) =
        e10 (X.toMatrix idx1 idx0) := by
      rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem (grading R F₀ δ₀)
          e10_mem_one e00_mem_zero, Superalgebra.supercommutator_zero_right,
        e10_mul_e00_one, e00_one_mul_e10, sub_zero]
    rw [← hbr]
    exact LieSuperalgebra.bracket_mem_derivedSubmodule (grading R F₀ δ₀) _ _

section Uniqueness

variable {R F₀ : Type*} [CommRing R] [CommRing F₀] [Algebra R F₀] {δ₀ : Derivation R F₀ F₀}

/-- Every supertrace on `SuperPseudoDiffOp δ₀` vanishes on the odd subspace `(Ψ₁)₁`. -/
theorem supertrace_of_mem_one {T : SuperPseudoDiffOp δ₀ →ₗ[R] R}
    (hT : ∀ i j P Q, P ∈ grading R F₀ δ₀ i → Q ∈ grading R F₀ δ₀ j →
      T (Superalgebra.supercommutator i j P Q) = 0)
    {X : SuperPseudoDiffOp δ₀} (hX : X ∈ grading R F₀ δ₀ 1) : T X = 0 := by
  have h1 : T (e01 (X.toMatrix idx0 idx1)) = 0 := by
    have h := hT 0 1 (e00 1) (e01 (X.toMatrix idx0 idx1)) e00_mem_zero e01_mem_one
    rwa [Superalgebra.supercommutator_zero_left, e00_one_mul_e01, e01_mul_e00_one, sub_zero] at h
  have h2 : T (e10 (X.toMatrix idx1 idx0)) = 0 := by
    have h := hT 1 0 (e10 (X.toMatrix idx1 idx0)) (e00 1) e10_mem_one e00_mem_zero
    rwa [Superalgebra.supercommutator_zero_right, e10_mul_e00_one, e00_one_mul_e10, sub_zero] at h
  rw [eq_e01_add_e10_of_mem_one (X := X) hX, map_add, h1, h2, add_zero]

/-- Every odd supertrace on `SuperPseudoDiffOp δ₀` vanishes identically (`T = 0`), over any
commutative ring `R`. -/
theorem oddSupertrace_eq_zero {T : SuperPseudoDiffOp δ₀ →ₗ[R] R}
    (hT : ∀ i j P Q, P ∈ grading R F₀ δ₀ i → Q ∈ grading R F₀ δ₀ j →
      T (Superalgebra.supercommutator i j P Q) = 0)
    (hodd : ∀ X ∈ grading R F₀ δ₀ 0, T X = 0) : T = 0 := by
  ext X
  rw [← Superalgebra.proj_zero_add_proj_one (grading R F₀ δ₀) X, map_add,
    hodd _ (Superalgebra.proj_mem _ 0 X),
    supertrace_of_mem_one hT (Superalgebra.proj_mem _ 1 X), add_zero, LinearMap.zero_apply]

/-- Every ordinary associative Lie trace on `SuperPseudoDiffOp δ₀` vanishes on the odd subspace
`(Ψ₁)₁`. -/
theorem lieTrace_of_mem_one {T : SuperPseudoDiffOp δ₀ →ₗ[R] R}
    (hT : ∀ P Q : SuperPseudoDiffOp δ₀, T (P * Q) = T (Q * P))
    {X : SuperPseudoDiffOp δ₀} (hX : X ∈ grading R F₀ δ₀ 1) : T X = 0 := by
  have hT_lie : ∀ P Q : SuperPseudoDiffOp δ₀, T (P * Q - Q * P) = 0 := fun P Q ↦ by
    rw [map_sub, hT P Q, sub_self]
  have h1 : T (e01 (X.toMatrix idx0 idx1)) = 0 := by
    have h := hT_lie (e00 1) (e01 (X.toMatrix idx0 idx1))
    rwa [e00_one_mul_e01, e01_mul_e00_one, sub_zero] at h
  have h2 : T (e10 (X.toMatrix idx1 idx0)) = 0 := by
    have h := hT_lie (e10 (X.toMatrix idx1 idx0)) (e00 1)
    rwa [e10_mul_e00_one, e00_one_mul_e10, sub_zero] at h
  rw [eq_e01_add_e10_of_mem_one (X := X) hX, map_add, h1, h2, add_zero]

private lemma supertrace_eq_e11_sub {T : SuperPseudoDiffOp δ₀ →ₗ[R] R}
    (hT : ∀ i j P Q, P ∈ grading R F₀ δ₀ i → Q ∈ grading R F₀ δ₀ j →
      T (Superalgebra.supercommutator i j P Q) = 0)
    (X : SuperPseudoDiffOp δ₀) :
    T X = T (e11 (X.toMatrix idx1 idx1 - X.toMatrix idx0 idx0)) := by
  have h01 : T (e01 (X.toMatrix idx0 idx1)) = 0 :=
    supertrace_of_mem_one hT e01_mem_one
  have h10 : T (e10 (X.toMatrix idx1 idx0)) = 0 :=
    supertrace_of_mem_one hT e10_mem_one
  have hdiag : T (e00 (X.toMatrix idx0 idx0)) + T (e11 (X.toMatrix idx0 idx0)) = 0 := by
    have h := hT 1 1 (e01 (X.toMatrix idx0 idx0)) (e10 1) e01_mem_one e10_mem_one
    rwa [Superalgebra.supercommutator_one_one, e01_mul_e10_one, e10_one_mul_e01, map_add] at h
  have he00 : T (e00 (X.toMatrix idx0 idx0)) = -T (e11 (X.toMatrix idx0 idx0)) :=
    eq_neg_of_add_eq_zero_left hdiag
  have hsub : e11 (X.toMatrix idx1 idx1 - X.toMatrix idx0 idx0) =
      e11 (X.toMatrix idx1 idx1) - e11 (X.toMatrix idx0 idx0) :=
    (e11Linear δ₀).map_sub (X.toMatrix idx1 idx1) (X.toMatrix idx0 idx0)
  conv_lhs => rw [eq_e00_add_e11_add_e01_add_e10 X]
  rw [map_add, map_add, map_add, h01, h10, add_zero, add_zero, he00, hsub, map_sub]
  abel

private lemma lieTrace_eq_e00_trace {T : SuperPseudoDiffOp δ₀ →ₗ[R] R}
    (hT : ∀ P Q : SuperPseudoDiffOp δ₀, T (P * Q) = T (Q * P))
    (X : SuperPseudoDiffOp δ₀) : T X = T (e00 X.toMatrix.trace) := by
  have h01 : T (e01 (X.toMatrix idx0 idx1)) = 0 := lieTrace_of_mem_one hT e01_mem_one
  have h10 : T (e10 (X.toMatrix idx1 idx0)) = 0 := lieTrace_of_mem_one hT e10_mem_one
  have hdiag : T (e11 (X.toMatrix idx1 idx1)) = T (e00 (X.toMatrix idx1 idx1)) := by
    have h := hT (e01 (X.toMatrix idx1 idx1)) (e10 1)
    rw [e01_mul_e10_one, e10_one_mul_e01] at h
    exact h.symm
  have htr : X.toMatrix.trace = X.toMatrix idx0 idx0 + X.toMatrix idx1 idx1 := by
    simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, idx0, idx1]
  have hadd : e00 (X.toMatrix idx0 idx0 + X.toMatrix idx1 idx1) =
      e00 (X.toMatrix idx0 idx0) + e00 (X.toMatrix idx1 idx1) :=
    (e00Linear δ₀).map_add (X.toMatrix idx0 idx0) (X.toMatrix idx1 idx1)
  conv_lhs => rw [eq_e00_add_e11_add_e01_add_e10 X]
  rw [map_add, map_add, map_add, h01, h10, add_zero, add_zero, hdiag, htr, hadd, map_add]

/-- The `R`-submodule of `R`-linear supertraces on `SuperPseudoDiffOp δ₀`. -/
@[expose] def supertraceSubmodule (δ₀ : Derivation R F₀ F₀) :
    Submodule R (SuperPseudoDiffOp δ₀ →ₗ[R] R) where
  carrier := {T | ∀ i j P Q, P ∈ grading R F₀ δ₀ i → Q ∈ grading R F₀ δ₀ j →
    T (Superalgebra.supercommutator i j P Q) = 0}
  zero_mem' _ _ _ _ _ _ := rfl
  add_mem' h₁ h₂ i j P Q hP hQ := by simp [h₁ i j P Q hP hQ, h₂ i j P Q hP hQ]
  smul_mem' r _ h i j P Q hP hQ := by simp [h i j P Q hP hQ]

theorem supertraceSubmodule_def (δ₀ : Derivation R F₀ F₀) :
    (supertraceSubmodule δ₀ : Set (SuperPseudoDiffOp δ₀ →ₗ[R] R)) =
      {T | ∀ i j P Q, P ∈ grading R F₀ δ₀ i → Q ∈ grading R F₀ δ₀ j →
        T (Superalgebra.supercommutator i j P Q) = 0} := rfl

@[simp, grind =] theorem mem_supertraceSubmodule_iff {T : SuperPseudoDiffOp δ₀ →ₗ[R] R} :
    T ∈ supertraceSubmodule δ₀ ↔ ∀ i j P Q, P ∈ grading R F₀ δ₀ i → Q ∈ grading R F₀ δ₀ j →
      T (Superalgebra.supercommutator i j P Q) = 0 := Iff.rfl

/-- The `R`-submodule of `R`-linear ordinary Lie traces on `SuperPseudoDiffOp δ₀`. -/
@[expose] def lieTraceSubmodule (δ₀ : Derivation R F₀ F₀) :
    Submodule R (SuperPseudoDiffOp δ₀ →ₗ[R] R) where
  carrier := {T | ∀ P Q : SuperPseudoDiffOp δ₀, T (P * Q) = T (Q * P)}
  zero_mem' _ _ := rfl
  add_mem' h₁ h₂ P Q := by simp [h₁ P Q, h₂ P Q]
  smul_mem' r _ h P Q := by simp [h P Q]

theorem lieTraceSubmodule_def (δ₀ : Derivation R F₀ F₀) :
    (lieTraceSubmodule δ₀ : Set (SuperPseudoDiffOp δ₀ →ₗ[R] R)) =
      {T | ∀ P Q : SuperPseudoDiffOp δ₀, T (P * Q) = T (Q * P)} := rfl

@[simp, grind =] theorem mem_lieTraceSubmodule_iff {T : SuperPseudoDiffOp δ₀ →ₗ[R] R} :
    T ∈ lieTraceSubmodule δ₀ ↔ ∀ P Q : SuperPseudoDiffOp δ₀, T (P * Q) = T (Q * P) := Iff.rfl

/-- **Manin--Radul supertrace uniqueness (quotient form)**: if every positive natural number is a
unit in `R` and `δ₀ x = 1`, then every `R`-linear supertrace on `SuperPseudoDiffOp δ₀` factors
uniquely through `maninRadulQuotientSupertrace δ₀`. -/
theorem supertrace_eq_comp_maninRadulQuotientSupertrace
    (hinv : ∀ n : ℕ, 0 < n → IsUnit (n : R)) {x : F₀} (hx : δ₀ x = 1)
    {T : SuperPseudoDiffOp δ₀ →ₗ[R] R}
    (hT : ∀ i j P Q, P ∈ grading R F₀ δ₀ i → Q ∈ grading R F₀ δ₀ j →
      T (Superalgebra.supercommutator i j P Q) = 0) :
    ∃! φ : (F₀ ⧸ LinearMap.range δ₀.toLinearMap) →ₗ[R] R,
      T = φ.comp (maninRadulQuotientSupertrace δ₀) := by
  let T₁ : PseudoDiffOp δ₀ →ₗ[R] R := T.comp (e11Linear δ₀)
  have hT₁ : ∀ P Q : PseudoDiffOp δ₀, T₁ (P * Q) = T₁ (Q * P) := fun P Q ↦ by
    apply sub_eq_zero.mp
    rw [← map_sub]
    change T (e11 (P * Q - Q * P)) = 0
    have heq : e11 (P * Q - Q * P) = Superalgebra.supercommutator 0 0 (e11 P) (e11 Q) := by
      rw [Superalgebra.supercommutator_zero_left, e11_mul_e11, e11_mul_e11]
      exact (e11Linear δ₀).map_sub (P * Q) (Q * P)
    rw [heq]
    exact hT 0 0 (e11 P) (e11 Q) e11_mem_zero e11_mem_zero
  obtain ⟨φ, hφ, _⟩ := PseudoDiffOp.lieTrace_eq_comp_adlerQuotientTrace hinv hx hT₁
  refine ⟨φ, LinearMap.ext fun X ↦ ?_, fun ψ hψ ↦ LinearMap.ext fun q ↦ ?_⟩
  · rw [supertrace_eq_e11_sub hT X, LinearMap.comp_apply,
      maninRadulQuotientSupertrace_eq_adlerQuotientTrace]
    exact LinearMap.congr_fun hφ (X.toMatrix idx1 idx1 - X.toMatrix idx0 idx0)
  · obtain ⟨X, rfl⟩ := maninRadulQuotientSupertrace_surjective q
    have h1 := LinearMap.congr_fun hψ X
    have h2 : T X = φ (maninRadulQuotientSupertrace δ₀ X) := by
      rw [supertrace_eq_e11_sub hT X, maninRadulQuotientSupertrace_eq_adlerQuotientTrace]
      exact LinearMap.congr_fun hφ (X.toMatrix idx1 idx1 - X.toMatrix idx0 idx0)
    exact h1.symm.trans h2

/-- Canonical `R`-linear equivalence between supertraces on `SuperPseudoDiffOp δ₀` and
`(F₀ ⧸ LinearMap.range δ₀.toLinearMap) →ₗ[R] R`, assuming positive naturals are units in `R` and
`\exists x : F₀, δ₀ x = 1`. -/
def supertraceEquivQuotDual (hinv : ∀ n : ℕ, 0 < n → IsUnit (n : R)) {x : F₀} (hx : δ₀ x = 1) :
    supertraceSubmodule δ₀ ≃ₗ[R] ((F₀ ⧸ LinearMap.range δ₀.toLinearMap) →ₗ[R] R) where
  toFun T :=
    Classical.choose (supertrace_eq_comp_maninRadulQuotientSupertrace hinv hx T.property).exists
  invFun φ := ⟨φ.comp (maninRadulQuotientSupertrace δ₀), fun _ _ _ _ hP hQ ↦ by
    simp only [LinearMap.comp_apply, maninRadulQuotientSupertrace_supercomm_eq_zero hP hQ,
      map_zero]⟩
  left_inv T := Subtype.ext
    (Classical.choose_spec
      (supertrace_eq_comp_maninRadulQuotientSupertrace hinv hx T.property).exists).symm
  right_inv φ := by
    have hu := supertrace_eq_comp_maninRadulQuotientSupertrace hinv hx
      (fun _ _ _ _ hP hQ ↦ by
        simp only [LinearMap.comp_apply, maninRadulQuotientSupertrace_supercomm_eq_zero hP hQ,
          map_zero] :
        ∀ i j P Q, P ∈ grading R F₀ δ₀ i → Q ∈ grading R F₀ δ₀ j →
          (φ.comp (maninRadulQuotientSupertrace δ₀))
            (Superalgebra.supercommutator i j P Q) = 0)
    exact hu.unique (Classical.choose_spec hu.exists) rfl
  map_add' T₁ T₂ := by
    have hu := supertrace_eq_comp_maninRadulQuotientSupertrace hinv hx (T₁ + T₂).property
    refine hu.unique (Classical.choose_spec hu.exists) ?_
    ext X
    have h1 := LinearMap.congr_fun
      (Classical.choose_spec
        (supertrace_eq_comp_maninRadulQuotientSupertrace hinv hx T₁.property).exists) X
    have h2 := LinearMap.congr_fun
      (Classical.choose_spec
        (supertrace_eq_comp_maninRadulQuotientSupertrace hinv hx T₂.property).exists) X
    simp [h1, h2]
  map_smul' r T := by
    have hu := supertrace_eq_comp_maninRadulQuotientSupertrace hinv hx (r • T).property
    refine hu.unique (Classical.choose_spec hu.exists) ?_
    ext X
    have h1 := LinearMap.congr_fun
      (Classical.choose_spec
        (supertrace_eq_comp_maninRadulQuotientSupertrace hinv hx T.property).exists) X
    simp [h1]

@[simp] theorem supertraceEquivQuotDual_symm_apply (hinv : ∀ n : ℕ, 0 < n → IsUnit (n : R))
    {x : F₀} (hx : δ₀ x = 1) (φ : (F₀ ⧸ LinearMap.range δ₀.toLinearMap) →ₗ[R] R) :
    ((supertraceEquivQuotDual hinv hx).symm φ : SuperPseudoDiffOp δ₀ →ₗ[R] R) =
      φ.comp (maninRadulQuotientSupertrace δ₀) := by
  dsimp only [supertraceEquivQuotDual]; rfl

theorem supertraceEquivQuotDual_apply_comp (hinv : ∀ n : ℕ, 0 < n → IsUnit (n : R))
    {x : F₀} (hx : δ₀ x = 1) (T : supertraceSubmodule δ₀) :
    (supertraceEquivQuotDual hinv hx T).comp (maninRadulQuotientSupertrace δ₀) =
      (T : SuperPseudoDiffOp δ₀ →ₗ[R] R) :=
  (Classical.choose_spec
    (supertrace_eq_comp_maninRadulQuotientSupertrace hinv hx T.property).exists).symm

/-- Integral-supertrace uniqueness over a commutative ring `R`: if positive naturals are units in
`R`, `δ₀ x = 1`, `int e₀ = 1`, and `LinearMap.ker int ≤ LinearMap.range δ₀.toLinearMap`, then
every `R`-linear supertrace on `SuperPseudoDiffOp δ₀` is a scalar multiple of
`maninRadulIntegralSupertrace δ₀ int`. -/
theorem eq_smul_maninRadulIntegralSupertrace_of_ker_le_range
    (hinv : ∀ n : ℕ, 0 < n → IsUnit (n : R)) {x : F₀} (hx : δ₀ x = 1) (int : F₀ →ₗ[R] R)
    {e₀ : F₀} (he₀ : int e₀ = 1) (hker : LinearMap.ker int ≤ LinearMap.range δ₀.toLinearMap)
    {T : SuperPseudoDiffOp δ₀ →ₗ[R] R}
    (hT : ∀ i j P Q, P ∈ grading R F₀ δ₀ i → Q ∈ grading R F₀ δ₀ j →
      T (Superalgebra.supercommutator i j P Q) = 0) :
    ∃ c : R, T = c • maninRadulIntegralSupertrace δ₀ int := by
  let T₁ : PseudoDiffOp δ₀ →ₗ[R] R := T.comp (e11Linear δ₀)
  have hT₁ : ∀ P Q : PseudoDiffOp δ₀, T₁ (P * Q) = T₁ (Q * P) := fun P Q ↦ by
    apply sub_eq_zero.mp; rw [← map_sub]
    change T (e11 (P * Q - Q * P)) = 0
    have heq : e11 (P * Q - Q * P) = Superalgebra.supercommutator 0 0 (e11 P) (e11 Q) := by
      rw [Superalgebra.supercommutator_zero_left, e11_mul_e11, e11_mul_e11]
      exact (e11Linear δ₀).map_sub (P * Q) (Q * P)
    rw [heq]
    exact hT 0 0 (e11 P) (e11 Q) e11_mem_zero e11_mem_zero
  obtain ⟨c, hc⟩ :=
    PseudoDiffOp.eq_smul_adlerIntegralTrace_of_ker_le_range hinv hx int he₀ hker hT₁
  refine ⟨c, LinearMap.ext fun X ↦ ?_⟩
  rw [supertrace_eq_e11_sub hT X,
    show T (e11 (X.toMatrix idx1 idx1 - X.toMatrix idx0 idx0)) =
      T₁ (X.toMatrix idx1 idx1 - X.toMatrix idx0 idx0) from rfl,
    hc, LinearMap.smul_apply, LinearMap.smul_apply, PseudoDiffOp.adlerIntegralTrace_apply,
    maninRadulIntegralSupertrace_apply, maninRadulSuperResidue_eq_adlerResidue]

/-- **Ordinary Lie-trace uniqueness on `Ψ₁` (quotient form)**: if every positive natural number is
a unit in `R` and `δ₀ x = 1`, then every `R`-linear ordinary Lie trace on `SuperPseudoDiffOp δ₀`
factors uniquely through `ordQuotientTrace δ₀`. -/
theorem lieTrace_eq_comp_ordQuotientTrace (hinv : ∀ n : ℕ, 0 < n → IsUnit (n : R))
    {x : F₀} (hx : δ₀ x = 1) {T : SuperPseudoDiffOp δ₀ →ₗ[R] R}
    (hT : ∀ P Q : SuperPseudoDiffOp δ₀, T (P * Q) = T (Q * P)) :
    ∃! φ : (F₀ ⧸ LinearMap.range δ₀.toLinearMap) →ₗ[R] R,
      T = φ.comp (ordQuotientTrace δ₀) := by
  let T₀ : PseudoDiffOp δ₀ →ₗ[R] R := T.comp (e00Linear δ₀)
  have hT₀ : ∀ P Q : PseudoDiffOp δ₀, T₀ (P * Q) = T₀ (Q * P) := fun P Q ↦ by
    change T (e00 (P * Q)) = T (e00 (Q * P))
    rw [← e00_mul_e00, ← e00_mul_e00]
    exact hT (e00 P) (e00 Q)
  obtain ⟨φ, hφ, _⟩ := PseudoDiffOp.lieTrace_eq_comp_adlerQuotientTrace hinv hx hT₀
  refine ⟨φ, LinearMap.ext fun X ↦ ?_, fun ψ hψ ↦ LinearMap.ext fun q ↦ ?_⟩
  · rw [lieTrace_eq_e00_trace hT X, LinearMap.comp_apply, ordQuotientTrace_eq_adlerQuotientTrace]
    exact LinearMap.congr_fun hφ X.toMatrix.trace
  · obtain ⟨X, rfl⟩ := ordQuotientTrace_surjective q
    have h1 := LinearMap.congr_fun hψ X
    have h2 : T X = φ (ordQuotientTrace δ₀ X) := by
      rw [lieTrace_eq_e00_trace hT X, ordQuotientTrace_eq_adlerQuotientTrace]
      exact LinearMap.congr_fun hφ X.toMatrix.trace
    exact h1.symm.trans h2

/-- Canonical `R`-linear equivalence between ordinary Lie traces on `SuperPseudoDiffOp δ₀` and
`(F₀ ⧸ LinearMap.range δ₀.toLinearMap) →ₗ[R] R`, assuming positive naturals are units in `R` and
`\exists x : F₀, δ₀ x = 1`. -/
def lieTraceEquivQuotDual (hinv : ∀ n : ℕ, 0 < n → IsUnit (n : R)) {x : F₀} (hx : δ₀ x = 1) :
    lieTraceSubmodule δ₀ ≃ₗ[R] ((F₀ ⧸ LinearMap.range δ₀.toLinearMap) →ₗ[R] R) where
  toFun T := Classical.choose (lieTrace_eq_comp_ordQuotientTrace hinv hx T.property).exists
  invFun φ := ⟨φ.comp (ordQuotientTrace δ₀), fun P Q ↦ by
    simp only [LinearMap.comp_apply, ordQuotientTrace_mul_comm]⟩
  left_inv T := Subtype.ext
    (Classical.choose_spec (lieTrace_eq_comp_ordQuotientTrace hinv hx T.property).exists).symm
  right_inv φ := by
    have hu := lieTrace_eq_comp_ordQuotientTrace hinv hx
      (fun P Q ↦ by simp only [LinearMap.comp_apply, ordQuotientTrace_mul_comm] :
        ∀ P Q, (φ.comp (ordQuotientTrace δ₀)) (P * Q) = (φ.comp (ordQuotientTrace δ₀)) (Q * P))
    exact hu.unique (Classical.choose_spec hu.exists) rfl
  map_add' T₁ T₂ := by
    have hu := lieTrace_eq_comp_ordQuotientTrace hinv hx (T₁ + T₂).property
    refine hu.unique (Classical.choose_spec hu.exists) ?_
    ext X
    have h1 := LinearMap.congr_fun
      (Classical.choose_spec (lieTrace_eq_comp_ordQuotientTrace hinv hx T₁.property).exists) X
    have h2 := LinearMap.congr_fun
      (Classical.choose_spec (lieTrace_eq_comp_ordQuotientTrace hinv hx T₂.property).exists) X
    simp [h1, h2]
  map_smul' r T := by
    have hu := lieTrace_eq_comp_ordQuotientTrace hinv hx (r • T).property
    refine hu.unique (Classical.choose_spec hu.exists) ?_
    ext X
    have h1 := LinearMap.congr_fun
      (Classical.choose_spec (lieTrace_eq_comp_ordQuotientTrace hinv hx T.property).exists) X
    simp [h1]

@[simp] theorem lieTraceEquivQuotDual_symm_apply (hinv : ∀ n : ℕ, 0 < n → IsUnit (n : R))
    {x : F₀} (hx : δ₀ x = 1) (φ : (F₀ ⧸ LinearMap.range δ₀.toLinearMap) →ₗ[R] R) :
    ((lieTraceEquivQuotDual hinv hx).symm φ : SuperPseudoDiffOp δ₀ →ₗ[R] R) =
      φ.comp (ordQuotientTrace δ₀) := by
  dsimp only [lieTraceEquivQuotDual]; rfl

theorem lieTraceEquivQuotDual_apply_comp (hinv : ∀ n : ℕ, 0 < n → IsUnit (n : R))
    {x : F₀} (hx : δ₀ x = 1) (T : lieTraceSubmodule δ₀) :
    (lieTraceEquivQuotDual hinv hx T).comp (ordQuotientTrace δ₀) =
      (T : SuperPseudoDiffOp δ₀ →ₗ[R] R) :=
  (Classical.choose_spec (lieTrace_eq_comp_ordQuotientTrace hinv hx T.property).exists).symm

/-- Integral ordinary Lie-trace uniqueness over a commutative ring `R`: if positive naturals are
units in `R`, `δ₀ x = 1`, `int e₀ = 1`, and `LinearMap.ker int ≤ LinearMap.range δ₀.toLinearMap`,
then every `R`-linear ordinary Lie trace on `SuperPseudoDiffOp δ₀` is a scalar multiple of
`ordIntegralTrace δ₀ int`. -/
theorem eq_smul_ordIntegralTrace_of_ker_le_range
    (hinv : ∀ n : ℕ, 0 < n → IsUnit (n : R)) {x : F₀} (hx : δ₀ x = 1) (int : F₀ →ₗ[R] R)
    {e₀ : F₀} (he₀ : int e₀ = 1) (hker : LinearMap.ker int ≤ LinearMap.range δ₀.toLinearMap)
    {T : SuperPseudoDiffOp δ₀ →ₗ[R] R}
    (hT : ∀ P Q : SuperPseudoDiffOp δ₀, T (P * Q) = T (Q * P)) :
    ∃ c : R, T = c • ordIntegralTrace δ₀ int := by
  let T₀ : PseudoDiffOp δ₀ →ₗ[R] R := T.comp (e00Linear δ₀)
  have hT₀ : ∀ P Q : PseudoDiffOp δ₀, T₀ (P * Q) = T₀ (Q * P) := fun P Q ↦ by
    change T (e00 (P * Q)) = T (e00 (Q * P))
    rw [← e00_mul_e00, ← e00_mul_e00]
    exact hT (e00 P) (e00 Q)
  obtain ⟨c, hc⟩ :=
    PseudoDiffOp.eq_smul_adlerIntegralTrace_of_ker_le_range hinv hx int he₀ hker hT₀
  refine ⟨c, LinearMap.ext fun X ↦ ?_⟩
  rw [lieTrace_eq_e00_trace hT X, show T (e00 X.toMatrix.trace) = T₀ X.toMatrix.trace from rfl,
    hc, LinearMap.smul_apply, LinearMap.smul_apply, PseudoDiffOp.adlerIntegralTrace_apply,
    ordIntegralTrace_apply, ordResidue_eq_adlerResidue_trace]

end Uniqueness

/-- Integral-supertrace uniqueness over a characteristic-`0` field `K`: if `δ₀ x = 1`, `int ≠ 0`,
and `LinearMap.ker int ≤ LinearMap.range δ₀.toLinearMap`, then every `K`-linear supertrace on
`SuperPseudoDiffOp δ₀` is a `K`-scalar multiple of `maninRadulIntegralSupertrace δ₀ int`. -/
theorem eq_smul_maninRadulIntegralSupertrace_of_field {K F₀ : Type*} [Field K] [CharZero K]
    [CommRing F₀] [Algebra K F₀] {δ₀ : Derivation K F₀ F₀} {x : F₀} (hx : δ₀ x = 1)
    (int : F₀ →ₗ[K] K) (hint : int ≠ 0)
    (hker : LinearMap.ker int ≤ LinearMap.range δ₀.toLinearMap)
    {T : SuperPseudoDiffOp δ₀ →ₗ[K] K}
    (hT : ∀ i j P Q, P ∈ grading K F₀ δ₀ i → Q ∈ grading K F₀ δ₀ j →
      T (Superalgebra.supercommutator i j P Q) = 0) :
    ∃ c : K, T = c • maninRadulIntegralSupertrace δ₀ int := by
  have hinv : ∀ n : ℕ, 0 < n → IsUnit (n : K) := fun n hn ↦
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')
  have hex : ∃ f₀ : F₀, int f₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hint (LinearMap.ext h)
  obtain ⟨f₀, hf₀⟩ := hex
  exact eq_smul_maninRadulIntegralSupertrace_of_ker_le_range hinv hx int
    (e₀ := (int f₀)⁻¹ • f₀) (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hf₀]) hker hT

/-- Integral ordinary Lie-trace uniqueness over a characteristic-`0` field `K`: if `δ₀ x = 1`,
`int ≠ 0`, and `LinearMap.ker int ≤ LinearMap.range δ₀.toLinearMap`, then every `K`-linear
ordinary Lie trace on `SuperPseudoDiffOp δ₀` is a `K`-scalar multiple of
`ordIntegralTrace δ₀ int`. -/
theorem eq_smul_ordIntegralTrace_of_field {K F₀ : Type*} [Field K] [CharZero K] [CommRing F₀]
    [Algebra K F₀] {δ₀ : Derivation K F₀ F₀} {x : F₀} (hx : δ₀ x = 1) (int : F₀ →ₗ[K] K)
    (hint : int ≠ 0) (hker : LinearMap.ker int ≤ LinearMap.range δ₀.toLinearMap)
    {T : SuperPseudoDiffOp δ₀ →ₗ[K] K}
    (hT : ∀ P Q : SuperPseudoDiffOp δ₀, T (P * Q) = T (Q * P)) :
    ∃ c : K, T = c • ordIntegralTrace δ₀ int := by
  have hinv : ∀ n : ℕ, 0 < n → IsUnit (n : K) := fun n hn ↦
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')
  have hex : ∃ f₀ : F₀, int f₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hint (LinearMap.ext h)
  obtain ⟨f₀, hf₀⟩ := hex
  exact eq_smul_ordIntegralTrace_of_ker_le_range hinv hx int
    (e₀ := (int f₀)⁻¹ • f₀) (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hf₀]) hker hT

end SuperPseudoDiffOp
