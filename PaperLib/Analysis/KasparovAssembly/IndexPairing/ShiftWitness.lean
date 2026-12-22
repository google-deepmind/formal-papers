module

public import PaperLib.Analysis.KasparovAssembly.IndexPairing.EvenPairing
public import PaperLib.Analysis.KasparovAssembly.IndexPairing.Toeplitz
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.Amplification
public import TauCeti.Analysis.Normed.Lp.ProdLp

import TauCeti.Analysis.Fredholm.Criteria
import TauCeti.Analysis.Fredholm.SelfAdjoint
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.Normed.Operator.Compact.Pi

/-!
# Matrix Amplification and Unilateral/Bilateral Shift Index Witnesses

Matrix amplification of odd and even Fredholm modules (`TauCeti.FredholmModule.matrixRep`,
`TauCeti.FredholmModule.matrixAmplify`, `TauCeti.EvenFredholmModule.matrixAmplify`) over finite
matrix $*$-algebras $M_I(A)$, together with explicit nontriviality witnesses on
$\ell^2(\mathbb{N}, \mathbb{C})$ and $\ell^2(\mathbb{N}, \mathbb{C}) \oplus_2
\ell^2(\mathbb{N}, \mathbb{C})$: unilateral right and left shifts of Fredholm index $\mp 1$,
even Fredholm modules over $\mathbb{C}$ of chiral index $\mp 1$, and the unitary bilateral shift
compressed to the Hardy subspace of index $\mp 1$.

## Main declarations
- `TauCeti.FredholmModule.matrixRep`, `TauCeti.FredholmModule.matrixAmplify`,
  `TauCeti.EvenFredholmModule.matrixAmplify`
- `lp.unilateralShift`, `lp.unilateralLeftShift`, `lp.zeroCoordProj`,
  `lp.isFredholm_unilateralLeftShift`, `lp.index_unilateralLeftShift`,
  `lp.isFredholm_unilateralShift`, `lp.index_unilateralShift`
- `lp.offDiagProd`, `lp.shiftEvenFredholmModule`, `lp.shiftOpEvenFredholmModule`,
  `lp.evenIndexPairing_shiftEvenFredholmModule_one`,
  `lp.evenIndexPairing_shiftOpEvenFredholmModule_one`
- `lp.hardyProj`, `lp.bilateralShiftProd`, `lp.bilateralShiftProd_mem_unitary`,
  `lp.isFredholm_toeplitzCompress_hardyProj_bilateralShiftProd`,
  `lp.index_toeplitzCompress_hardyProj_bilateralShiftProd`,
  `lp.isFredholm_toeplitzCompress_hardyProj_star_bilateralShiftProd`,
  `lp.index_toeplitzCompress_hardyProj_star_bilateralShiftProd`

## References

* Marwa Ennaceur, *Study of Rota-Baxter Operators in Matrix $C^*$-Algebras Motivated by Toeplitz
  Structures, and Applications to Sliding Mode Control*, arXiv:2605.08126 (2026) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped ENNReal InnerProduct InnerProductSpace

/-! ### 1. Matrix Amplification of Odd and Even Fredholm Modules -/

namespace TauCeti.FredholmModule

section MatrixAmplify

private def blockMatrixOp {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]
    (F : I → I → H →L[ℂ] H) : PiLp 2 (fun _ : I ↦ H) →L[ℂ] PiLp 2 (fun _ : I ↦ H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I ↦ H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i ↦ ∑ j, (F i j).comp (PiLp.proj 2 (fun _ : I ↦ H) j)

@[local simp] private lemma blockMatrixOp_apply {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype I] (F : I → I → H →L[ℂ] H) (x : PiLp 2 (fun _ : I ↦ H))
    (i : I) : blockMatrixOp F x i = ∑ j, F i j (x j) := by
  change (∑ j : I, (F i j).comp (PiLp.proj 2 (fun _ : I ↦ H) j)) x = _; simp

private lemma isCompactOperator_blockMatrixOp {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype I] (F : I → I → H →L[ℂ] H)
    (hF : ∀ i j, IsCompactOperator ⇑(F i j)) : IsCompactOperator ⇑(blockMatrixOp F) :=
  (IsCompactOperator.pi fun i ↦ Submodule.sum_mem (compactOperator (RingHom.id ℂ) _ _) fun j _ ↦
    (hF i j).comp_clm (PiLp.proj 2 (fun _ : I ↦ H) j)).clm_comp
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I ↦ H)).symm.toContinuousLinearMap

private lemma adjoint_blockMatrixOp {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Fintype I] (F : I → I → H →L[ℂ] H) :
    (blockMatrixOp F)† = blockMatrixOp fun i j ↦ (F j i)† := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
  simp only [PiLp.inner_apply, blockMatrixOp_apply, inner_sum, sum_inner]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    ContinuousLinearMap.adjoint_inner_left (F i j) (y j) (x i)

variable {A H I : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype I]

/-- Matrix amplification $\pi^{(I)} : M_I(A) \to \mathcal{B}(\ell^2(I, H))$ of $\pi$. -/
def matrixRep (M : FredholmModule A H) : Matrix I I A →⋆ₙₐ[ℂ] PiLp 2 (fun _ : I ↦ H) →L[ℂ]
    PiLp 2 (fun _ : I ↦ H) where
  toFun X := blockMatrixOp fun i j ↦ M.rep (X i j)
  map_smul' _ _ := by ext; simp [Finset.smul_sum]
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_mul' X Y := by
    ext x m; simp only [mul_apply_eq_comp, blockMatrixOp_apply]
    have hLHS : ∑ j : I, M.rep ((X * Y) m j) (x j) =
        ∑ j : I, ∑ k : I, M.rep (X m k) (M.rep (Y k j) (x j)) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.mul_apply, map_sum, map_mul, mul_apply_eq_comp]
    rw [hLHS, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (map_sum (M.rep (X m k)) _ _).symm
  map_star' X := by
    change blockMatrixOp (fun i j ↦ M.rep ((star X) i j)) =
      star (blockMatrixOp fun i j ↦ M.rep (X i j))
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_blockMatrixOp]
    ext x i; simp [Matrix.star_apply, map_star, ContinuousLinearMap.star_eq_adjoint]

theorem matrixRep_def (M : FredholmModule A H) (X : Matrix I I A) : M.matrixRep (I := I) X =
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I ↦ H)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i ↦ ∑ j, (M.rep (X i j)).comp (PiLp.proj 2 (fun _ : I ↦ H) j) :=
  (rfl)

@[simp, grind =] theorem matrixRep_apply (M : FredholmModule A H) (X : Matrix I I A)
    (x : PiLp 2 (fun _ : I ↦ H)) (i : I) : M.matrixRep X x i = ∑ j, M.rep (X i j) (x j) :=
  blockMatrixOp_apply (fun a b ↦ M.rep (X a b)) x i

variable (I) in
/-- Matrix amplification $(\pi^{(I)}, F^{(I)})$ of an odd Fredholm module $M$ over $M_I(A)$. -/
def matrixAmplify (M : FredholmModule A H) : FredholmModule (Matrix I I A) (PiLp 2 (fun _ : I ↦ H))
    where
  rep := M.matrixRep
  operator := PiLp.diagStarAlgHom ℂ H I M.operator
  isSelfAdjoint_operator := M.isSelfAdjoint_operator.map (PiLp.diagStarAlgHom ℂ H I)
  isCompactOperator_commutator X := by
    have heq : PiLp.diagStarAlgHom ℂ H I M.operator * M.matrixRep X -
        M.matrixRep X * PiLp.diagStarAlgHom ℂ H I M.operator =
        blockMatrixOp fun i j ↦ M.operator * M.rep (X i j) - M.rep (X i j) * M.operator := by
      ext x k; simp [sub_apply, mul_apply_eq_comp, map_sum, Finset.sum_sub_distrib]
    rw [heq]
    exact isCompactOperator_blockMatrixOp _ fun i j ↦ M.isCompactOperator_commutator (X i j)
  isCompactOperator_mul_self_sub_one_mul X := by
    have heq : (PiLp.diagStarAlgHom ℂ H I M.operator * PiLp.diagStarAlgHom ℂ H I M.operator - 1) *
        M.matrixRep X =
        blockMatrixOp fun i j ↦ (M.operator * M.operator - 1) * M.rep (X i j) := by
      ext x k
      simp [sub_apply, mul_apply_eq_comp, one_apply_eq_self, map_sum, Finset.sum_sub_distrib]
    rw [heq]
    exact isCompactOperator_blockMatrixOp _ fun i j ↦
      M.isCompactOperator_mul_self_sub_one_mul (X i j)

@[simp] theorem matrixAmplify_rep (M : FredholmModule A H) :
    (M.matrixAmplify I).rep = M.matrixRep := (rfl)

@[simp] theorem matrixAmplify_operator (M : FredholmModule A H) :
    (M.matrixAmplify I).operator = PiLp.diagStarAlgHom ℂ H I M.operator := (rfl)

end MatrixAmplify

end TauCeti.FredholmModule

namespace TauCeti.EvenFredholmModule

section MatrixAmplify

variable {A H I : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype I]

variable (I) in
/-- Matrix amplification $(\pi^{(I)}, F^{(I)}, \gamma^{(I)})$ of an even Fredholm module $M$. -/
def matrixAmplify (M : EvenFredholmModule A H) : EvenFredholmModule (Matrix I I A) (PiLp 2 (fun _ :
    I ↦ H)) where
  toFredholmModule := M.toFredholmModule.matrixAmplify I
  grading := PiLp.diagStarAlgHom ℂ H I M.grading
  isSelfAdjoint_grading := M.isSelfAdjoint_grading.map (PiLp.diagStarAlgHom ℂ H I)
  grading_mul_grading := by rw [← map_mul, M.grading_mul_grading, map_one]
  commute_grading_rep X := by
    ext x i
    simp only [FredholmModule.matrixAmplify_rep, mul_apply_eq_comp, PiLp.diagStarAlgHom_apply,
      FredholmModule.matrixRep_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ DFunLike.congr_fun (M.commute_grading_rep (X i j)).eq (x j)
  grading_mul_operator := by
    rw [FredholmModule.matrixAmplify_operator, ← map_mul, M.grading_mul_operator, map_neg, map_mul]

@[simp] theorem matrixAmplify_toFredholmModule (M : EvenFredholmModule A H) : (M.matrixAmplify
  I).toFredholmModule = M.toFredholmModule.matrixAmplify I := (rfl)

@[simp] theorem matrixAmplify_grading (M : EvenFredholmModule A H) : (M.matrixAmplify I).grading =
  PiLp.diagStarAlgHom ℂ H I M.grading := (rfl)

end MatrixAmplify

end TauCeti.EvenFredholmModule

/-! ### 2. Explicit Unilateral and Bilateral Shift Nontriviality Witnesses -/

namespace lp

open ContinuousLinearMap

private abbrev l2Nat := lp (fun _ : ℕ ↦ ℂ) 2

private abbrev l2NatProd := WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)

private lemma injOn_sub_one : {n : ℕ | 1 ≤ n}.InjOn (fun n : ℕ ↦ n - 1) :=
  fun _ ha _ hb ↦ tsub_inj_left ha hb

private lemma memℓp_rightShift (f : lp (fun _ : ℕ ↦ ℂ) 2) : Memℓp (fun n : ℕ ↦ if n = 0 then (0 : ℂ)
    else f (n - 1)) 2 := by
  have heq : {n : ℕ | 1 ≤ n}.indicator (⇑f ∘ fun n ↦ n - 1) =
      fun n : ℕ ↦ if n = 0 then (0 : ℂ) else f (n - 1) := by ext (_ | m) <;> simp
  exact heq ▸ (lp.memℓp f).indicator_comp injOn_sub_one

/-- Unilateral right shift $S$ on $\ell^2(\mathbb{N})$: $(S f)_0 = 0$, $(S f)_{n+1} = f_n$. -/
def unilateralShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun n ↦ if n = 0 then 0 else f (n - 1), memℓp_rightShift f⟩
      map_add' := fun _ _ ↦ by ext (_ | _) <;> [exact (add_zero 0).symm; rfl]
      map_smul' := fun c _ ↦ by ext (_ | _) <;> [exact (mul_zero c).symm; rfl] }
    1 fun f ↦ by
      rw [one_mul]; refine lp.norm_le_of_forall_eq_indicator_comp
        (s := {n : ℕ | 1 ≤ n}) (g := fun n ↦ n - 1) injOn_sub_one fun | 0 => by simp | _ + 1 => ?_
      simp

theorem unilateralShift_def (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) : unilateralShift f n = if n = 0 then
  0 else f (n - 1) := (rfl)

@[simp, grind =] theorem unilateralShift_apply_zero (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    unilateralShift f 0 = 0 := (rfl)

@[simp, grind =] theorem unilateralShift_apply_succ (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
  unilateralShift f (n + 1) = f n := (rfl)

private lemma memℓp_leftShift (f : lp (fun _ : ℕ ↦ ℂ) 2) : Memℓp (fun n : ℕ ↦ f (n + 1)) 2 :=
  by simpa only [Set.indicator_univ, Function.comp_def] using
    (lp.memℓp f).indicator_comp (s := Set.univ) Nat.succ_injective.injOn

/-- Unilateral left shift $S^*$ on $\ell^2(\mathbb{N}, \mathbb{C})$: $(S^* f)_n = f_{n+1}$. -/
def unilateralLeftShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun n ↦ f (n + 1), memℓp_leftShift f⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    1 fun f ↦ by
      rw [one_mul]; exact lp.norm_le_of_forall_eq_indicator_comp (s := Set.univ)
        (g := fun n ↦ n + 1) Nat.succ_injective.injOn fun _ ↦ by simp

@[simp, grind =] theorem unilateralLeftShift_apply (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
  unilateralLeftShift f n = f (n + 1) := (rfl)

/-- The Hilbert-space adjoint of the unilateral right shift is the unilateral left shift. -/
@[simp] theorem adjoint_unilateralShift : unilateralShift† = unilateralLeftShift := by
  symm; rw [eq_adjoint_iff]; intro f g
  have hf := lp.hasSum_inner (G := fun _ : ℕ ↦ ℂ) (𝕜 := ℂ) (unilateralLeftShift f) g
  have hg := (hasSum_nat_add_iff' (f := fun k : ℕ ↦ ⟪f k, unilateralShift g k⟫_ℂ) 1).mpr
    (lp.hasSum_inner (G := fun _ : ℕ ↦ ℂ) (𝕜 := ℂ) f (unilateralShift g))
  simp only [Finset.sum_range_one, unilateralShift_apply_zero, inner_zero_right, sub_zero,
    unilateralShift_apply_succ] at hg
  exact hf.unique hg

@[simp] theorem star_unilateralShift : star unilateralShift = unilateralLeftShift :=
  (star_eq_adjoint unilateralShift).trans adjoint_unilateralShift

@[simp] theorem adjoint_unilateralLeftShift : unilateralLeftShift† = unilateralShift := by
  rw [← adjoint_unilateralShift, adjoint_adjoint]

@[simp] theorem star_unilateralLeftShift : star unilateralLeftShift = unilateralShift :=
  (star_eq_adjoint unilateralLeftShift).trans adjoint_unilateralLeftShift

/-- The unilateral right shift is an isometry: $S^* S = 1$. -/
@[simp] theorem unilateralLeftShift_mul_unilateralShift :
    unilateralLeftShift * unilateralShift = 1 := by ext; rfl

/-- Rank-one projection $\theta_{e_0, e_0}$ onto coordinate $0$ in $\ell^2(\mathbb{N})$. -/
def zeroCoordProj : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := (lp.singleContinuousLinearMap
  ℂ (fun _ : ℕ ↦ ℂ) 2 0).comp (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0)

theorem zeroCoordProj_def : zeroCoordProj = (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2
  0).comp (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0) := (rfl)

@[simp, grind =] theorem zeroCoordProj_apply (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) : zeroCoordProj f n
    = if n = 0 then f 0 else 0 := by
  change (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (f 0)) n = _; rw [lp.coeFn_single]
  by_cases hn : n = 0 <;> [subst hn; skip] <;> simp [*]

/-- Defect identity $1 - S S^* = \theta_{e_0, e_0}$ on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem one_sub_unilateralShift_mul_unilateralLeftShift :
    1 - unilateralShift * unilateralLeftShift = zeroCoordProj := by ext _ (_ | _) <;> simp

/-- The zero-coordinate projection `zeroCoordProj` is a self-adjoint projection. -/
theorem isStarProjection_zeroCoordProj : IsStarProjection zeroCoordProj := by
  refine ⟨by ext f (_ | n) <;> simp, ?_⟩
  rw [isSelfAdjoint_iff']; symm; rw [eq_adjoint_iff]; intro f g
  change ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (f 0), g⟫_ℂ =
    ⟪f, lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (g 0)⟫_ℂ
  rw [lp.inner_single_left, lp.inner_single_right]

/-- The zero-coordinate projection `zeroCoordProj` is a compact operator. -/
theorem isCompactOperator_zeroCoordProj : IsCompactOperator ⇑zeroCoordProj :=
  (isCompactOperator_of_locallyCompactSpace_dom (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0)).clm_comp
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 0)

private lemma ker_unilateralLeftShift_eq_span : LinearMap.ker (unilateralLeftShift : l2Nat →ₗ[ℂ]
    l2Nat) = ℂ ∙ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 (0 : ℕ) (1 : ℂ)) := by
  ext f; simp only [LinearMap.mem_ker, coe_coe, Submodule.mem_span_singleton]
  refine ⟨fun hf ↦ ⟨f 0, ?_⟩, ?_⟩
  · ext (_ | n)
    · change (f 0) * (lp.single (E := fun _ : ℕ ↦ ℂ) 2 (0 : ℕ) (1 : ℂ)) 0 = f 0; simp
    · have hn : f (n + 1) = 0 := by simpa using congrArg (fun g : l2Nat ↦ g n) hf
      change (f 0) * (lp.single (E := fun _ : ℕ ↦ ℂ) 2 (0 : ℕ) (1 : ℂ)) (n + 1) = f (n + 1)
      rw [hn, lp.coeFn_single, Pi.single_eq_of_ne (Nat.succ_ne_zero n), mul_zero]
  · rintro ⟨c, rfl⟩; ext n
    change c * (lp.single (E := fun _ : ℕ ↦ ℂ) 2 (0 : ℕ) (1 : ℂ)) (n + 1) = 0
    rw [lp.coeFn_single, Pi.single_eq_of_ne (Nat.succ_ne_zero n), mul_zero]

/-- The unilateral left shift `unilateralLeftShift` is surjective. -/
theorem surjective_unilateralLeftShift : Function.Surjective unilateralLeftShift :=
  Function.RightInverse.surjective (g := unilateralShift) (fun f ↦ DFunLike.congr_fun
  unilateralLeftShift_mul_unilateralShift f)

/-- The unilateral left shift $S^*$ is a Fredholm operator on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem isFredholm_unilateralLeftShift : IsFredholm unilateralLeftShift := by
  let _ : FiniteDimensional ℂ (LinearMap.ker (unilateralLeftShift : l2Nat →ₗ[ℂ] l2Nat)) := by
    rw [ker_unilateralLeftShift_eq_span]; infer_instance
  exact IsFredholm.of_surjective surjective_unilateralLeftShift

/-- The unilateral left shift $S^*$ has Fredholm index $+1$. -/
theorem index_unilateralLeftShift : index unilateralLeftShift = 1 := by
  have he0 : (lp.single (E := fun _ : ℕ ↦ ℂ) 2 (0 : ℕ) (1 : ℂ)) ≠ 0 := fun h0 ↦
    one_ne_zero (α := ℂ) (by simpa using congrArg (fun f : l2Nat ↦ f 0) h0)
  rw [index_of_surjective _ surjective_unilateralLeftShift, ker_unilateralLeftShift_eq_span,
    finrank_span_singleton (K := ℂ) he0]; rfl

/-- The unilateral right shift $S$ is a Fredholm operator on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem isFredholm_unilateralShift : IsFredholm unilateralShift :=
  adjoint_unilateralLeftShift ▸ isFredholm_unilateralLeftShift.adjoint

/-- The unilateral right shift $S$ has Fredholm index $-1$. -/
theorem index_unilateralShift : index unilateralShift = -1 := by
  rw [← adjoint_unilateralLeftShift, index_adjoint _ isFredholm_unilateralLeftShift,
    index_unilateralLeftShift]

/-- Off-diagonal $2 \times 2$ block operator on $\ell^2 \oplus_2 \ell^2$. -/
def offDiagProd (A B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
    WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
      WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) :=
  let E := lp (fun _ : ℕ ↦ ℂ) 2
  (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.toContinuousLinearMap ∘L
    ((A.comp (snd ℂ E E)).prod (B.comp (fst ℂ E E))) ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℂ E E).toContinuousLinearMap

@[simp, grind =] theorem offDiagProd_apply (A B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
  (z : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)) : offDiagProd A B z = WithLp.toLp 2
  (A z.snd, B z.fst) := (rfl)

private def shiftGrading : l2NatProd →L[ℂ] l2NatProd := (1 : l2Nat →L[ℂ] l2Nat).withLpProdMap 2 (-1)

@[local simp] private lemma shiftGrading_apply (z : l2NatProd) : shiftGrading z =
    WithLp.toLp 2 (z.fst, -z.snd) := by simp [shiftGrading]

private def mkShiftEvenModule (A : l2Nat →L[ℂ] l2Nat)
    (hK : IsCompactOperator ⇑(((A†) * A - 1 : l2Nat →L[ℂ] l2Nat).withLpProdMap 2 (A * (A†) - 1))) :
    TauCeti.EvenFredholmModule ℂ l2NatProd where
  rep := NonUnitalStarAlgHom.ofClass (StarAlgHom.ofId ℂ (l2NatProd →L[ℂ] l2NatProd))
  operator := offDiagProd (A†) A
  isSelfAdjoint_operator := by
    rw [isSelfAdjoint_iff']; symm; rw [eq_adjoint_iff]
    intro x y; simp only [WithLp.prod_inner_apply, offDiagProd_apply]
    change ⟪(A†) x.snd, y.fst⟫_ℂ + ⟪A x.fst, y.snd⟫_ℂ = ⟪x.fst, (A†) y.snd⟫_ℂ + ⟪x.snd, A y.fst⟫_ℂ
    rw [adjoint_inner_left A, ← adjoint_inner_right A]; exact add_comm _ _
  isCompactOperator_commutator c := by
    rw [show offDiagProd (A†) A *
          NonUnitalStarAlgHom.ofClass (StarAlgHom.ofId ℂ (l2NatProd →L[ℂ] l2NatProd)) c -
        NonUnitalStarAlgHom.ofClass (StarAlgHom.ofId ℂ (l2NatProd →L[ℂ] l2NatProd)) c *
          offDiagProd (A†) A = 0 by
      simp [Algebra.algebraMap_eq_smul_one]]
    exact isCompactOperator_zero
  isCompactOperator_mul_self_sub_one_mul c := by
    have heq : (offDiagProd (A†) A * offDiagProd (A†) A - 1) *
        NonUnitalStarAlgHom.ofClass (StarAlgHom.ofId ℂ (l2NatProd →L[ℂ] l2NatProd)) c =
        c • (((A†) * A - 1 : l2Nat →L[ℂ] l2Nat).withLpProdMap 2 (A * (A†) - 1)) := by
      ext z : 1; refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_) <;>
        simp [Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, sub_apply, smul_sub]
    rw [heq, FunLike.coe_smul]; exact hK.smul c
  grading := shiftGrading
  isSelfAdjoint_grading := by
    rw [isSelfAdjoint_iff']; symm; rw [eq_adjoint_iff]; intro _ _; simp [shiftGrading]
  grading_mul_grading := by
    ext : 1; exact (WithLp.ext_iff 2).mpr (Prod.ext (by simp [mul_apply_eq_comp])
      (by simp [mul_apply_eq_comp]))
  commute_grading_rep c := Algebra.commute_algebraMap_right c shiftGrading
  grading_mul_operator := by
    ext : 1; exact (WithLp.ext_iff 2).mpr (Prod.ext (by simp [mul_apply_eq_comp])
      (by simp [mul_apply_eq_comp]))

private lemma isCompactOperator_neg_zeroCoordProj : IsCompactOperator ⇑(-zeroCoordProj) :=
  FunLike.coe_neg zeroCoordProj ▸ isCompactOperator_zeroCoordProj.neg

/-- Unilateral-shift even Fredholm module over $\mathbb{C}$ of chiral index $-1$. -/
def shiftEvenFredholmModule : TauCeti.EvenFredholmModule ℂ (WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun
    _ : ℕ ↦ ℂ) 2)) :=
  mkShiftEvenModule unilateralShift <| by
    let inrL := (WithLp.prodContinuousLinearEquiv 2 ℂ l2Nat l2Nat).symm.toContinuousLinearMap ∘L inr
      ℂ l2Nat l2Nat
    rw [adjoint_unilateralShift, unilateralLeftShift_mul_unilateralShift, sub_self, ← neg_sub (1 :
      l2Nat →L[ℂ] l2Nat), one_sub_unilateralShift_mul_unilateralLeftShift,
      show (0 : l2Nat →L[ℂ] l2Nat).withLpProdMap 2 (-zeroCoordProj) =
        inrL ∘L (-zeroCoordProj) ∘L WithLp.sndL 2 ℂ l2Nat l2Nat by
        ext z : 1; refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_) <;> simp [inrL]]
    exact (isCompactOperator_neg_zeroCoordProj.comp_clm (WithLp.sndL 2 ℂ l2Nat l2Nat)).clm_comp inrL

/-- Opposite unilateral-shift even Fredholm module over $\mathbb{C}$ of chiral index $+1$. -/
def shiftOpEvenFredholmModule : TauCeti.EvenFredholmModule ℂ (WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp
    (fun _ : ℕ ↦ ℂ) 2)) :=
  mkShiftEvenModule unilateralLeftShift <| by
    let inlL := (WithLp.prodContinuousLinearEquiv 2 ℂ l2Nat l2Nat).symm.toContinuousLinearMap ∘L inl
      ℂ l2Nat l2Nat
    rw [adjoint_unilateralLeftShift, unilateralLeftShift_mul_unilateralShift, sub_self, ← neg_sub (1
      : l2Nat →L[ℂ] l2Nat), one_sub_unilateralShift_mul_unilateralLeftShift,
      show (-zeroCoordProj).withLpProdMap 2 (0 : l2Nat →L[ℂ] l2Nat) =
        inlL ∘L (-zeroCoordProj) ∘L WithLp.fstL 2 ℂ l2Nat l2Nat by
        ext z : 1; refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_) <;> simp [inlL]]
    exact (isCompactOperator_neg_zeroCoordProj.comp_clm (WithLp.fstL 2 ℂ l2Nat l2Nat)).clm_comp inlL

/-- Hardy projection $Q_+(x, y) = (x, 0)$ onto the first summand of $\ell^2 \oplus_2 \ell^2$. -/
def hardyProj : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ] WithLp 2 (lp (fun _ : ℕ
  ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) := (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ)
  2).withLpProdMap 2 0

theorem hardyProj_def : hardyProj = (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ)
  2).withLpProdMap 2 0 := (rfl)

@[simp, grind =] theorem hardyProj_apply
    (z : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)) :
    hardyProj z = WithLp.toLp 2 (z.fst, 0) := by simp [hardyProj]

/-- The Hardy projection `hardyProj` is a self-adjoint projection. -/
theorem isStarProjection_hardyProj : IsStarProjection hardyProj :=
  ⟨by ext : 1; refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_) <;> simp [mul_apply_eq_comp],
    by rw [isSelfAdjoint_iff']; symm; rw [eq_adjoint_iff]; intro _ _; simp⟩

private def sndRangeProj : l2NatProd →L[ℂ] l2NatProd := (0 : l2Nat →L[ℂ] l2Nat).withLpProdMap 2 1

@[local simp] private lemma sndRangeProj_apply (z : l2NatProd) :
    sndRangeProj z = WithLp.toLp 2 (0, z.snd) := by simp [sndRangeProj]

private def retractRangeEquiv (P : l2NatProd →L[ℂ] l2NatProd) (πL : l2NatProd →L[ℂ] l2Nat)
    (ιL : l2Nat →L[ℂ] l2NatProd) (hP : P = ιL.comp πL) (hret : ∀ x, πL (ιL x) = x) :
    LinearMap.range (P : l2NatProd →ₗ[ℂ] l2NatProd) ≃L[ℂ] l2Nat :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (πL.comp (LinearMap.range (P : l2NatProd →ₗ[ℂ] l2NatProd)).subtypeL)
    (ιL.codRestrict _ fun x ↦ ⟨ιL x, (DFunLike.congr_fun hP _).trans (congrArg ιL (hret x))⟩)
    (ContinuousLinearMap.ext hret)
    (ContinuousLinearMap.ext fun z ↦ Subtype.ext <| by
      rcases z with ⟨v, w, hw⟩; have hw' : ιL (πL w) = v := (DFunLike.congr_fun hP w).symm.trans hw
      change ιL (πL v) = v; rw [← hw', hret])

private def fstProjEquiv (P : l2NatProd →L[ℂ] l2NatProd) (hP : P = hardyProj) :
    LinearMap.range (P : l2NatProd →ₗ[ℂ] l2NatProd) ≃L[ℂ] l2Nat :=
  retractRangeEquiv P (WithLp.fstL 2 ℂ l2Nat l2Nat)
    ((WithLp.prodContinuousLinearEquiv 2 ℂ l2Nat l2Nat).symm.toContinuousLinearMap ∘L
      inl ℂ l2Nat l2Nat)
    (hP.trans <| by ext : 1; refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_) <;> simp) fun _ ↦ rfl

private def sndProjEquiv (N : l2NatProd →L[ℂ] l2NatProd) (hN : N = sndRangeProj) :
    LinearMap.range (N : l2NatProd →ₗ[ℂ] l2NatProd) ≃L[ℂ] l2Nat :=
  retractRangeEquiv N (WithLp.sndL 2 ℂ l2Nat l2Nat)
    ((WithLp.prodContinuousLinearEquiv 2 ℂ l2Nat l2Nat).symm.toContinuousLinearMap ∘L
      inr ℂ l2Nat l2Nat)
    (hN.trans <| by ext : 1; refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_) <;> simp) fun _ ↦ rfl

@[local simp] private lemma fstProjEquiv_apply {P : l2NatProd →L[ℂ] l2NatProd} (hP : P = hardyProj)
    (z : LinearMap.range (P : l2NatProd →ₗ[ℂ] l2NatProd)) : fstProjEquiv P hP z = z.val.fst := (rfl)

@[local simp] private lemma coe_fstProjEquiv_symm_apply {P : l2NatProd →L[ℂ] l2NatProd}
    (hP : P = hardyProj) (x : l2Nat) :
    (((fstProjEquiv P hP).symm x : LinearMap.range (P : l2NatProd →ₗ[ℂ] l2NatProd)) : l2NatProd) =
      WithLp.toLp 2 (x, 0) := (rfl)

@[local simp] private lemma sndProjEquiv_apply {N : l2NatProd →L[ℂ] l2NatProd}
    (hN : N = sndRangeProj) (z : LinearMap.range (N : l2NatProd →ₗ[ℂ] l2NatProd)) :
    sndProjEquiv N hN z = z.val.snd := (rfl)

private lemma evenIndexPairing_mkShiftEvenModule_one (A : l2Nat →L[ℂ] l2Nat) (hK : IsCompactOperator
    ⇑(((A†) * A - 1 : l2Nat →L[ℂ] l2Nat).withLpProdMap 2 (A * (A†) - 1))) : (mkShiftEvenModule A
    hK).evenIndexPairing 1 = index A := by
  let M := mkShiftEvenModule A hK
  have hpos : M.repPosProj 1 = hardyProj := by
    ext : 1; refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ (by simp [M, mkShiftEvenModule]))
    simp [M, mkShiftEvenModule]; module
  have hneg : M.repNegProj 1 = sndRangeProj := by
    ext : 1; refine (WithLp.ext_iff 2).mpr (Prod.ext (by simp [M, mkShiftEvenModule]) ?_)
    simp [M, mkShiftEvenModule]; module
  have hop : M.operator = offDiagProd (A†) A := rfl
  have hconj : ((sndProjEquiv (M.repNegProj 1) hneg : M.negSubspace 1 →L[ℂ] l2Nat).comp
      ((M.chiralPlus 1).comp
        ((fstProjEquiv (M.repPosProj 1) hpos).symm : l2Nat →L[ℂ] M.posSubspace 1))) = A :=
    ContinuousLinearMap.ext fun x ↦ by simp [hneg, hop]
  rw [show (mkShiftEvenModule A hK).evenIndexPairing 1 = M.evenIndexPairing 1 from rfl,
    TauCeti.EvenFredholmModule.evenIndexPairing_def, ← hconj, index_equiv_comp, index_comp_equiv]

/-- Pairing `shiftEvenFredholmModule` with $1 \in \mathbb{C}$ yields Fredholm index $-1$. -/
theorem evenIndexPairing_shiftEvenFredholmModule_one : shiftEvenFredholmModule.evenIndexPairing 1 =
  -1 := (evenIndexPairing_mkShiftEvenModule_one unilateralShift _).trans index_unilateralShift

/-- Pairing `shiftOpEvenFredholmModule` with $1 \in \mathbb{C}$ yields Fredholm index $+1$. -/
theorem evenIndexPairing_shiftOpEvenFredholmModule_one : shiftOpEvenFredholmModule.evenIndexPairing
  1 = 1 := (evenIndexPairing_mkShiftEvenModule_one unilateralLeftShift _).trans
  index_unilateralLeftShift

/-- Bilateral shift unitary $U(x, y) = (S x + y_0 e_0, S^* y)$ on $\ell^2 \oplus_2 \ell^2$. -/
def bilateralShiftProd : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ] WithLp 2 (lp
  (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) := unilateralShift.withLpProdMap 2 unilateralLeftShift +
  offDiagProd zeroCoordProj 0

theorem bilateralShiftProd_def : bilateralShiftProd = unilateralShift.withLpProdMap 2
  unilateralLeftShift + offDiagProd zeroCoordProj 0 := (rfl)

@[simp, grind =] theorem bilateralShiftProd_apply (z : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ :
  ℕ ↦ ℂ) 2)) : bilateralShiftProd z = WithLp.toLp 2 (unilateralShift z.fst + zeroCoordProj z.snd,
  unilateralLeftShift z.snd) := (WithLp.ext_iff 2).mpr (Prod.ext (by simp [bilateralShiftProd]) (by
  simp [bilateralShiftProd]))

/-- Explicit block formula for the adjoint `star bilateralShiftProd`. -/
theorem star_bilateralShiftProd : star bilateralShiftProd = unilateralLeftShift.withLpProdMap 2
    unilateralShift + offDiagProd 0 zeroCoordProj := by
  rw [star_eq_adjoint]; symm; rw [eq_adjoint_iff]; intro x y
  simp only [WithLp.prod_inner_apply, add_apply, withLpProdMap_apply, offDiagProd_apply,
    bilateralShiftProd_apply, zero_apply, inner_add_left, inner_add_right, inner_zero_left]
  change (⟪unilateralLeftShift x.fst, y.fst⟫_ℂ + ⟪unilateralShift x.snd, y.snd⟫_ℂ) + (0 +
    ⟪zeroCoordProj x.fst, y.snd⟫_ℂ) = (⟪x.fst, unilateralShift y.fst⟫_ℂ + ⟪x.fst, zeroCoordProj
    y.snd⟫_ℂ) + ⟪x.snd, unilateralLeftShift y.snd⟫_ℂ
  rw [← adjoint_unilateralShift, adjoint_inner_left unilateralShift, ← adjoint_inner_right
    unilateralShift, adjoint_unilateralShift, ← adjoint_inner_left zeroCoordProj,
    isStarProjection_zeroCoordProj.isSelfAdjoint.adjoint_eq]
  abel

private lemma shift_zeroCoord_cancel (x : l2Nat) : unilateralShift (unilateralLeftShift x) +
    zeroCoordProj x = x := by
  have h := DFunLike.congr_fun one_sub_unilateralShift_mul_unilateralLeftShift x
  simp only [sub_apply, one_apply_eq_self, mul_apply_eq_comp] at h; rw [← h]; abel

@[local simp] private lemma zeroCoordProj_unilateralShift (x : l2Nat) :
    zeroCoordProj (unilateralShift x) = 0 := by ext (_ | n) <;> simp

@[local simp] private lemma unilateralLeftShift_zeroCoordProj (x : l2Nat) :
    unilateralLeftShift (zeroCoordProj x) = 0 := by ext n; simp

@[local simp] private lemma unilateralLeftShift_unilateralShift_apply (x : l2Nat) :
    unilateralLeftShift (unilateralShift x) = x :=
  DFunLike.congr_fun unilateralLeftShift_mul_unilateralShift x

@[local simp] private lemma zeroCoordProj_zeroCoordProj (x : l2Nat) :
    zeroCoordProj (zeroCoordProj x) = zeroCoordProj x :=
  DFunLike.congr_fun isStarProjection_zeroCoordProj.isIdempotentElem.eq x

/-- Left unitarity `U^* U = 1` of the bilateral shift `bilateralShiftProd`. -/
theorem star_mul_bilateralShiftProd : star bilateralShiftProd * bilateralShiftProd = 1 := by
  ext : 1; refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_) <;>
    simp [star_bilateralShiftProd, mul_apply_eq_comp, map_add, shift_zeroCoord_cancel]

/-- Right unitarity `U U^* = 1` of the bilateral shift `bilateralShiftProd`. -/
theorem bilateralShiftProd_mul_star : bilateralShiftProd * star bilateralShiftProd = 1 := by
  ext : 1; refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_) <;>
    simp [star_bilateralShiftProd, mul_apply_eq_comp, map_add, shift_zeroCoord_cancel]

/-- Unitarity membership $U \in \mathcal{U}(\mathcal{B}(\ell^2 \oplus_2 \ell^2))$. -/
theorem bilateralShiftProd_mem_unitary : bilateralShiftProd ∈ unitary (WithLp 2 (lp (fun _ : ℕ ↦ ℂ)
  2 × lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ] WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)) :=
  Unitary.mem_iff.mpr ⟨star_mul_bilateralShiftProd, bilateralShiftProd_mul_star⟩

private lemma conj_toeplitzCompress_hardyProj {U : l2NatProd →L[ℂ] l2NatProd}
    {B : l2Nat →L[ℂ] l2Nat} (hU : ∀ x : l2Nat, (U (WithLp.toLp 2 (x, 0))).fst = B x) :
    toeplitzCompress hardyProj U =
      ((fstProjEquiv hardyProj rfl).symm :
          l2Nat →L[ℂ] LinearMap.range (hardyProj : l2NatProd →ₗ[ℂ] l2NatProd)).comp
        (B.comp (fstProjEquiv hardyProj rfl :
          LinearMap.range (hardyProj : l2NatProd →ₗ[ℂ] l2NatProd) →L[ℂ] l2Nat)) := by
  refine ContinuousLinearMap.ext fun z ↦ Subtype.ext ?_
  have hz : WithLp.toLp 2 ((z : l2NatProd).fst, 0) = (z : l2NatProd) := by
    simpa using IsIdempotentElem.apply_coe_range isStarProjection_hardyProj.isIdempotentElem z
  refine (WithLp.ext_iff 2).mpr (Prod.ext (by simpa [hz] using hU (z : l2NatProd).fst) (by simp))

/-- Compressing the bilateral shift $U$ onto $\mathrm{ran}\,Q_+$ gives a Fredholm operator. -/
theorem isFredholm_toeplitzCompress_hardyProj_bilateralShiftProd :
    IsFredholm (toeplitzCompress hardyProj bilateralShiftProd) := by
  rw [conj_toeplitzCompress_hardyProj (B := unilateralShift) fun _ ↦ by simp]
  exact (isFredholm_unilateralShift.comp_equiv _).equiv_comp _

/-- Compressing the bilateral shift $U$ onto $\mathrm{ran}\,Q_+$ yields Fredholm index $-1$. -/
theorem index_toeplitzCompress_hardyProj_bilateralShiftProd :
    index (toeplitzCompress hardyProj bilateralShiftProd) = -1 := by
  rw [conj_toeplitzCompress_hardyProj (B := unilateralShift) fun _ ↦ by simp,
    index_equiv_comp, index_comp_equiv, index_unilateralShift]

/-- Compressing the adjoint bilateral shift $U^*$ onto $\mathrm{ran}\,Q_+$ is Fredholm. -/
theorem isFredholm_toeplitzCompress_hardyProj_star_bilateralShiftProd :
    IsFredholm (toeplitzCompress hardyProj (star bilateralShiftProd)) := by
  rw [conj_toeplitzCompress_hardyProj (B := unilateralLeftShift) fun _ ↦
    by simp [star_bilateralShiftProd]]
  exact (isFredholm_unilateralLeftShift.comp_equiv _).equiv_comp _

/-- Compressing the adjoint bilateral shift $U^*$ onto $\mathrm{ran}\,Q_+$ gives index $+1$. -/
theorem index_toeplitzCompress_hardyProj_star_bilateralShiftProd :
    index (toeplitzCompress hardyProj (star bilateralShiftProd)) = 1 := by
  rw [conj_toeplitzCompress_hardyProj (B := unilateralLeftShift) fun _ ↦
    by simp [star_bilateralShiftProd], index_equiv_comp, index_comp_equiv,
    index_unilateralLeftShift]

end lp
