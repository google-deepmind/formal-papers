module

public import PaperLib.Algebra.Lie.FreeMetabelian.Shmelkin
public import PaperLib.Algebra.Lie.FreeMetabelian.Tame

/-!
# Metabelian Fox Jacobian, Conjugate Shears, Inner Automorphisms, and Rank-2 Wildness

This module develops the Jacobian calculus on `LieAlgebra.FreeMetabelianLie R X` over an arbitrary
commutative ring `R`:

1. **Metabelian Jacobian matrix and chain rule**:
   `LieAlgebra.FreeMetabelianLie.jacobian φ` with entries `(i, j) ↦ foxDeriv j (φ (of R i))`, the
   Fox derivative chain rule `LieAlgebra.FreeMetabelianLie.foxDeriv_comp`, the matrix chain rule
   `LieAlgebra.FreeMetabelianLie.jacobian_comp`, and
   `LieAlgebra.FreeMetabelianLie.jacobian_linearLieEquiv` showing
   `jacobian (linearLieEquiv R X M).toLieHom = ((M : Matrix X X R)ᵀ).map MvPolynomial.C`.
2. **Jacobian embedding on `IAut`**:
   for `φ ∈ LieEquiv.IAut R (FreeMetabelianLie R X) 1`, `mvPolyEnd φ.toLieHom = AlgHom.id _ _`,
   giving the multiplicative anti-isomorphism `LieAlgebra.FreeMetabelianLie.jacobianGL` and group
   homomorphisms `LieAlgebra.FreeMetabelianLie.jacobianHom` (into `(GL X (MvPolynomial X R))ᵐᵒᵖ`)
   and `LieAlgebra.FreeMetabelianLie.jacobianTransposeHom` (into `GL X (MvPolynomial X R)`),
   together with injectivity `LieAlgebra.FreeMetabelianLie.jacobian_injOn_IAut`.
3. **Rank-1 Jacobian of conjugate elementary shears and tame `IAut` decomposition**:
   `LieAlgebra.FreeMetabelianLie.jacobian_shearAut`,
   `LieAlgebra.FreeMetabelianLie.jacobian_conj_shearAut` (`J(α * φ_f * α⁻¹) = 1 + Φ ⊗ Ψ`),
   orthogonality laws `dotProduct_shearPsiVec_shearPhiVec` (`Ψ ⬝ᵥ Φ = 0`) and
   `dotProduct_shearPsiVec_X` (`Ψ ⬝ᵥ Y = 0`), and the structure theorem
   `LieAlgebra.FreeMetabelianLie.TAut_inf_IAut_one_eq_closure` (and `[Field K]` specialization)
   expressing `TAut R (Fin n) ∩ IAut R _ 1` as products of conjugates of elementary shears.
4. **Inner exponential automorphisms**:
   `LieAlgebra.FreeMetabelianLie.ad_ad_eq_zero`, `LieAlgebra.FreeMetabelianLie.expAd`
   (`m ↦ m + ⁅z, m⁆` for `z ∈ derivedSeries R (FreeMetabelianLie R X) 1`), `expAd_mem_IAut_one`,
   `jacobian_expAd` (`J(expAd hz) = 1 - Y ⊗ ∂z`), and faithfulness `expAd_eq_one_iff`.
5. **Rank-2 wildness**:
   `LieAlgebra.FreeMetabelianLie.expAd_not_mem_TAut_fin_two` proving that every nonzero `z` in the
   derived ideal induces a wild inner automorphism `expAd hz ∉ TAut R (Fin 2)` over any commutative
   ring `R`, together with `expAd_lie_of_not_mem_TAut_fin_two` over `[Nontrivial R]`.

## Main declarations

* `LieAlgebra.FreeMetabelianLie.jacobian`, `LieAlgebra.FreeMetabelianLie.foxDeriv_comp`,
  `LieAlgebra.FreeMetabelianLie.jacobian_comp`,
  `LieAlgebra.FreeMetabelianLie.jacobian_linearLieEquiv`.
* `LieAlgebra.FreeMetabelianLie.jacobianGL`, `LieAlgebra.FreeMetabelianLie.jacobianHom`,
  `LieAlgebra.FreeMetabelianLie.jacobianTransposeHom`,
  `LieAlgebra.FreeMetabelianLie.jacobian_injOn_IAut`.
* `LieAlgebra.FreeMetabelianLie.shearPhiVec`, `LieAlgebra.FreeMetabelianLie.shearPsiVec`,
  `LieAlgebra.FreeMetabelianLie.jacobian_shearAut`,
  `LieAlgebra.FreeMetabelianLie.jacobian_conj_shearAut`,
  `LieAlgebra.FreeMetabelianLie.dotProduct_shearPsiVec_shearPhiVec`,
  `LieAlgebra.FreeMetabelianLie.dotProduct_shearPsiVec_X`,
  `LieAlgebra.FreeMetabelianLie.TAut_inf_IAut_one_eq_closure`,
  `LieAlgebra.FreeMetabelianLie.TAut_inf_IAut_one_eq_closure_of_field`.
* `LieAlgebra.FreeMetabelianLie.ad_ad_eq_zero`, `LieAlgebra.FreeMetabelianLie.expAd`,
  `LieAlgebra.FreeMetabelianLie.expAd_mem_IAut_one`,
  `LieAlgebra.FreeMetabelianLie.jacobian_expAd`, `LieAlgebra.FreeMetabelianLie.expAd_eq_one_iff`.
* `LieAlgebra.FreeMetabelianLie.expAd_not_mem_TAut_fin_two`,
  `LieAlgebra.FreeMetabelianLie.expAd_lie_of_not_mem_TAut_fin_two`.

## References

* Ualbai Umirbaev, *Erroneous proofs of the wildness of some automorphisms of free metabelian
  Lie algebras*, arXiv:2401.07182 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

noncomputable section

namespace LieAlgebra.FreeMetabelianLie

private lemma lieEquiv_ext {R X : Type*} [CommRing R]
    {φ ψ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X}
    (h : ∀ x : X, φ (of R x) = ψ (of R x)) : φ = ψ :=
  LieEquiv.ext fun x ↦ DFunLike.congr_fun
    (hom_ext h : (φ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) =
      (ψ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X)) x

/-! ### 1. Metabelian Jacobian matrix and chain rule -/

section Jacobian

variable {R X : Type*} [CommRing R]

/-- The metabelian Fox Jacobian matrix of a Lie endomorphism `φ` of `FreeMetabelianLie R X`,
with `(i, j)`-entry `foxDeriv j (φ (of R i))`. -/
def jacobian (φ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) :
    Matrix X X (MvPolynomial X R) :=
  Matrix.of fun i j ↦ foxDeriv j (φ (of R i))

/-- Definitional formula for `FreeMetabelianLie.jacobian`. -/
theorem jacobian_def (φ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) :
    jacobian φ = Matrix.of fun i j ↦ foxDeriv j (φ (of R i)) := rfl

@[simp] theorem jacobian_apply
    (φ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) (i j : X) :
    jacobian φ i j = foxDeriv j (φ (of R i)) := rfl

@[simp] theorem jacobian_id [DecidableEq X] :
    jacobian (LieHom.id : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) = 1 := by
  ext i j
  simp [Matrix.one_apply]

@[simp] theorem jacobian_one [DecidableEq X] :
    jacobian ((1 : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X) :
      FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) = 1 :=
  jacobian_id

/-- Compatibility of `mvPolyEnd φ` with the abelianization `yPart` of `shmelkinHom`. -/
theorem mvPolyEnd_finsuppToMvPolynomial_yPart
    (φ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X)
    (u : FreeMetabelianLie R X) :
    mvPolyEnd φ (finsuppToMvPolynomial R X (shmelkinHom R X u).yPart) =
      finsuppToMvPolynomial R X (shmelkinHom R X (φ u)).yPart := by
  let K : LieSubalgebra R (FreeMetabelianLie R X) :=
    { carrier := {g : FreeMetabelianLie R X |
        mvPolyEnd φ (finsuppToMvPolynomial R X (shmelkinHom R X g).yPart) =
          finsuppToMvPolynomial R X (shmelkinHom R X (φ g)).yPart}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change mvPolyEnd φ (finsuppToMvPolynomial R X (shmelkinHom R X (a + b)).yPart) = _
        simp only [map_add, LieAlgebra.ShmelkinWreath.add_yPart]
        rw [ha, hb]
      smul_mem' := fun r {a} ha ↦ by
        change mvPolyEnd φ (finsuppToMvPolynomial R X (shmelkinHom R X (r • a)).yPart) = _
        simp only [map_smul, LieAlgebra.ShmelkinWreath.smul_yPart]
        rw [ha]
      lie_mem' := fun {a b} _ _ ↦ by
        change mvPolyEnd φ (finsuppToMvPolynomial R X (shmelkinHom R X ⁅a, b⁆).yPart) = _
        simp [LieHom.map_lie] }
  have hle : LieSubalgebra.lieSpan R (FreeMetabelianLie R X) (Set.range (of R)) ≤ K := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨x, rfl⟩
    change mvPolyEnd φ (finsuppToMvPolynomial R X (shmelkinHom R X (of R x)).yPart) =
      finsuppToMvPolynomial R X (shmelkinHom R X (φ (of R x))).yPart
    rw [shmelkinHom_of, finsuppToMvPolynomial_single, one_smul, mvPolyEnd_X, shmelkinHom_yPart]
  rw [lieSpan_range_of_eq_top] at hle
  exact hle (LieSubalgebra.mem_top u)

/-- **Metabelian Fox chain rule** on arbitrary elements of `FreeMetabelianLie R X`. -/
theorem foxDeriv_comp [Fintype X] (φ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X)
    (u : FreeMetabelianLie R X) (j : X) :
    foxDeriv j (φ u) = ∑ k : X, mvPolyEnd φ (foxDeriv k u) * foxDeriv j (φ (of R k)) := by
  let K : LieSubalgebra R (FreeMetabelianLie R X) :=
    { carrier := {g : FreeMetabelianLie R X |
        foxDeriv j (φ g) = ∑ k : X, mvPolyEnd φ (foxDeriv k g) * foxDeriv j (φ (of R k))}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change foxDeriv j (φ (a + b)) = _
        simp only [map_add, foxDeriv_add, add_mul, Finset.sum_add_distrib]
        rw [ha, hb]
      smul_mem' := fun r {a} ha ↦ by
        change foxDeriv j (φ (r • a)) = _
        simp only [map_smul, foxDeriv_smul, smul_mul_assoc, ← Finset.smul_sum]
        rw [ha]
      lie_mem' := fun {a b} ha hb ↦ by
        change foxDeriv j (φ ⁅a, b⁆) = _
        rw [LieHom.map_lie, foxDeriv_lie]
        simp only [foxDeriv_lie, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib]
        have h1 : (∑ k : X, mvPolyEnd φ (finsuppToMvPolynomial R X (shmelkinHom R X a).yPart) *
            mvPolyEnd φ (foxDeriv k b) * foxDeriv j (φ (of R k))) =
            finsuppToMvPolynomial R X (shmelkinHom R X (φ a)).yPart * foxDeriv j (φ b) := by
          rw [mvPolyEnd_finsuppToMvPolynomial_yPart, hb, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
        have h2 : (∑ k : X, mvPolyEnd φ (finsuppToMvPolynomial R X (shmelkinHom R X b).yPart) *
            mvPolyEnd φ (foxDeriv k a) * foxDeriv j (φ (of R k))) =
            finsuppToMvPolynomial R X (shmelkinHom R X (φ b)).yPart * foxDeriv j (φ a) := by
          rw [mvPolyEnd_finsuppToMvPolynomial_yPart, ha, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
        rw [h1, h2] }
  have hle : LieSubalgebra.lieSpan R (FreeMetabelianLie R X) (Set.range (of R)) ≤ K := by
    classical
    rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨i, rfl⟩
    change foxDeriv j (φ (of R i)) =
      ∑ k : X, mvPolyEnd φ (foxDeriv k (of R i)) * foxDeriv j (φ (of R k))
    simp [foxDeriv_of]
  rw [lieSpan_range_of_eq_top] at hle
  exact hle (LieSubalgebra.mem_top u)

/-- **Jacobian chain rule**: `J(φ ∘ ψ) = φ̄(J(ψ)) * J(φ)`. -/
theorem jacobian_comp [Fintype X] [DecidableEq X]
    (φ ψ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) :
    jacobian (φ.comp ψ) = (mvPolyEnd φ).mapMatrix (jacobian ψ) * jacobian φ := by
  apply Matrix.ext
  intro i j
  simp only [jacobian_apply, LieHom.comp_apply, Matrix.mul_apply, AlgHom.mapMatrix_apply,
    Matrix.map_apply]
  exact foxDeriv_comp φ (ψ (of R i)) j

/-- Action of `mvPolyEnd (linearLieEquiv R X M).toLieHom` on polynomial generators. -/
theorem mvPolyEnd_linearLieEquiv_X [Fintype X] [DecidableEq X] (M : GL X R) (i : X) :
    mvPolyEnd (linearLieEquiv R X M).toLieHom (MvPolynomial.X i) =
      ∑ j : X, MvPolynomial.C ((M : Matrix X X R) j i) * MvPolynomial.X j := by
  rw [mvPolyEnd_X]
  change finsuppToMvPolynomial R X (abelianizationLinearEquiv R X
    (LieAlgebra.Abelianization.mk R (FreeMetabelianLie R X)
      (linearLieEquiv R X M (of R i)))) = _
  rw [linearLieEquiv_apply_of, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_smul, abelianizationLinearEquiv_mk_of, finsuppToMvPolynomial_single, one_smul,
    MvPolynomial.smul_eq_C_mul]

/-- Entry formula for the Jacobian of a linear automorphism `linearLieEquiv R X M`. -/
theorem jacobian_linearLieEquiv_apply [Fintype X] [DecidableEq X]
    (M : GL X R) (i j : X) :
    jacobian (linearLieEquiv R X M).toLieHom i j = MvPolynomial.C ((M : Matrix X X R) j i) := by
  let dj : FreeMetabelianLie R X →ₗ[R] MvPolynomial X R :=
    { toFun := foxDeriv j
      map_add' := foxDeriv_add j
      map_smul' := foxDeriv_smul j }
  rw [jacobian_apply]
  change dj (linearLieEquiv R X M (of R i)) = _
  rw [linearLieEquiv_apply_of, map_sum]
  simp [dj, foxDeriv_of, MvPolynomial.smul_eq_C_mul]

/-- Matrix formula for the Jacobian of `linearLieEquiv R X M`. -/
theorem jacobian_linearLieEquiv [Fintype X] [DecidableEq X] (M : GL X R) :
    jacobian (linearLieEquiv R X M).toLieHom = ((M : Matrix X X R)ᵀ).map MvPolynomial.C := by
  apply Matrix.ext
  intro i j
  exact jacobian_linearLieEquiv_apply M i j

/-- Transpose-first variant of `jacobian_linearLieEquiv`. -/
theorem jacobian_linearLieEquiv_eq_transpose_map [Fintype X] [DecidableEq X] (M : GL X R) :
    jacobian (linearLieEquiv R X M).toLieHom = ((M : Matrix X X R).map MvPolynomial.C)ᵀ := by
  apply Matrix.ext
  intro i j
  exact jacobian_linearLieEquiv_apply M i j

end Jacobian

/-! ### 2. Jacobian embedding of `IAut` into `GL X (MvPolynomial X R)` -/

section IAutEmbedding

variable {R X : Type*} [CommRing R]

/-- Every automorphism in `IAut R (FreeMetabelianLie R X) 1` acts trivially on
`MvPolynomial X R`. -/
theorem mvPolyEnd_eq_id_of_mem_IAut {φ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X}
    (hφ : φ ∈ LieEquiv.IAut R (FreeMetabelianLie R X) 1) :
    mvPolyEnd (φ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) =
      AlgHom.id R (MvPolynomial X R) := by
  apply MvPolynomial.algHom_ext
  intro x
  simp only [mvPolyEnd_X, AlgHom.coe_id, id_eq]
  have hdiff : φ (of R x) - of R x ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1 := by
    have h1 : LieModule.lowerCentralSeries R (FreeMetabelianLie R X)
        (FreeMetabelianLie R X) 1 = LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1 := rfl
    rw [← h1]
    exact (LieEquiv.mem_IAut_iff.1 hφ) (of R x)
  have hmk : LieAlgebra.Abelianization.mk R (FreeMetabelianLie R X) (φ (of R x)) =
      LieAlgebra.Abelianization.mk R (FreeMetabelianLie R X) (of R x) := by
    rw [← sub_eq_zero, ← map_sub, LieAlgebra.Abelianization.mk_eq_zero_iff]
    exact hdiff
  change finsuppToMvPolynomial R X (abelianizationLinearEquiv R X
    (LieAlgebra.Abelianization.mk R (FreeMetabelianLie R X) (φ (of R x)))) = MvPolynomial.X x
  rw [hmk, abelianizationLinearEquiv_mk_of, finsuppToMvPolynomial_single, one_smul]

/-- Every automorphism in `IAut R (FreeMetabelianLie R X) 1` acts trivially under `mvPolyEquiv`. -/
theorem mvPolyEquiv_eq_one_of_mem_IAut {φ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X}
    (hφ : φ ∈ LieEquiv.IAut R (FreeMetabelianLie R X) 1) :
    mvPolyEquiv φ = 1 := by
  ext x
  rw [mvPolyEquiv_apply, mvPolyEnd_eq_id_of_mem_IAut hφ]
  rfl

/-- Composition with an `IAut`-automorphism on the left multiplies Jacobians in reverse order. -/
theorem jacobian_comp_of_mem_IAut [Fintype X]
    {φ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X}
    (hφ : φ ∈ LieEquiv.IAut R (FreeMetabelianLie R X) 1)
    (ψ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) :
    jacobian ((φ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X).comp ψ) =
      jacobian ψ * jacobian (φ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) := by
  classical
  rw [jacobian_comp, mvPolyEnd_eq_id_of_mem_IAut hφ]
  ext i j
  simp

/-- Multiplication on the left by `φ ∈ IAut 1` multiplies Jacobians in reverse order:
`J(φ * ψ) = J(ψ) * J(φ)`. -/
theorem jacobian_mul_of_mem_IAut [Fintype X]
    {φ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X}
    (hφ : φ ∈ LieEquiv.IAut R (FreeMetabelianLie R X) 1)
    (ψ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X) :
    jacobian ((φ * ψ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X) :
        FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) =
      jacobian (ψ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) *
        jacobian (φ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) := by
  have hcomp : ((φ * ψ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X) :
      FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) =
      (φ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X).comp
        (ψ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) := by
    ext x
    rfl
  rw [hcomp, jacobian_comp_of_mem_IAut hφ]

/-- Injectivity of `jacobian` on `LieEquiv.IAut R (FreeMetabelianLie R X) 1` (arbitrary `X`). -/
theorem jacobian_injOn_IAut :
    Set.InjOn
      (fun φ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X ↦
        jacobian (φ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X))
      (LieEquiv.IAut R (FreeMetabelianLie R X) 1) := by
  intro φ hφ ψ hψ heq
  apply lieEquiv_ext
  intro i
  rw [← sub_eq_zero]
  have hdiff : φ (of R i) - ψ (of R i) ∈
      LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1 := by
    have h1 : LieModule.lowerCentralSeries R (FreeMetabelianLie R X)
        (FreeMetabelianLie R X) 1 = LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1 := rfl
    have hφi : φ (of R i) - of R i ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1 := by
      rw [← h1]; exact (LieEquiv.mem_IAut_iff.1 hφ) (of R i)
    have hψi : ψ (of R i) - of R i ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1 := by
      rw [← h1]; exact (LieEquiv.mem_IAut_iff.1 hψ) (of R i)
    have hid : φ (of R i) - ψ (of R i) = (φ (of R i) - of R i) - (ψ (of R i) - of R i) := by
      abel
    rw [hid]
    exact (LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1).sub_mem hφi hψi
  rw [← foxDeriv_eq_zero_iff_of_mem_derivedSeries_one hdiff]
  intro j
  rw [foxDeriv_sub]
  have hij := congrFun (congrFun heq i) j
  simp only [jacobian_apply, LieEquiv.coe_toLieHom] at hij
  exact sub_eq_zero.2 hij

/-- An automorphism in `IAut 1` has identity Jacobian if and only if it is the identity. -/
theorem jacobian_eq_one_iff_of_mem_IAut [DecidableEq X]
    {φ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X}
    (hφ : φ ∈ LieEquiv.IAut R (FreeMetabelianLie R X) 1) :
    jacobian (φ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) = 1 ↔ φ = 1 :=
  ⟨fun h ↦ jacobian_injOn_IAut hφ (Subgroup.one_mem _) (by simpa using h),
   fun h ↦ by subst h; simp⟩

/-- The invertible Jacobian matrix `jacobianGL φ : GL X (MvPolynomial X R)` of an automorphism
`φ ∈ LieEquiv.IAut R (FreeMetabelianLie R X) 1`. -/
def jacobianGL [Fintype X] [DecidableEq X]
    (φ : LieEquiv.IAut R (FreeMetabelianLie R X) 1) : GL X (MvPolynomial X R) where
  val := jacobian ((φ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X) :
    FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X)
  inv := jacobian (((φ⁻¹ : LieEquiv.IAut R (FreeMetabelianLie R X) 1) :
      FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X) :
    FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X)
  val_inv := by
    rw [← jacobian_mul_of_mem_IAut (φ⁻¹).property (φ : FreeMetabelianLie R X ≃ₗ⁅R⁆ _)]
    have hmul : ((φ⁻¹ : LieEquiv.IAut R (FreeMetabelianLie R X) 1) :
        FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X) * φ = 1 := by
      change (φ⁻¹ * φ : LieEquiv.IAut R (FreeMetabelianLie R X) 1).val = 1
      simp
    rw [hmul, jacobian_one]
  inv_val := by
    rw [← jacobian_mul_of_mem_IAut φ.property
      ((φ⁻¹ : LieEquiv.IAut R (FreeMetabelianLie R X) 1) : FreeMetabelianLie R X ≃ₗ⁅R⁆ _)]
    have hmul : (φ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X) *
        ((φ⁻¹ : LieEquiv.IAut R (FreeMetabelianLie R X) 1) :
          FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X) = 1 := by
      change (φ * φ⁻¹ : LieEquiv.IAut R (FreeMetabelianLie R X) 1).val = 1
      simp
    rw [hmul, jacobian_one]

@[simp] theorem coe_jacobianGL [Fintype X] [DecidableEq X]
    (φ : LieEquiv.IAut R (FreeMetabelianLie R X) 1) :
    (jacobianGL φ : Matrix X X (MvPolynomial X R)) =
      jacobian ((φ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X) :
        FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) := rfl

@[simp] theorem jacobianGL_one [Fintype X] [DecidableEq X] :
    jacobianGL (1 : LieEquiv.IAut R (FreeMetabelianLie R X) 1) = 1 := by
  apply Units.ext
  simp

theorem jacobianGL_mul [Fintype X] [DecidableEq X]
    (φ ψ : LieEquiv.IAut R (FreeMetabelianLie R X) 1) :
    jacobianGL (φ * ψ) = jacobianGL ψ * jacobianGL φ := by
  apply Units.ext
  change jacobian (((φ * ψ : LieEquiv.IAut R (FreeMetabelianLie R X) 1) :
      FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X) :
    FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) = _
  rw [Subgroup.coe_mul, jacobian_mul_of_mem_IAut φ.property]
  rfl

theorem jacobianGL_inv [Fintype X] [DecidableEq X]
    (φ : LieEquiv.IAut R (FreeMetabelianLie R X) 1) :
    jacobianGL φ⁻¹ = (jacobianGL φ)⁻¹ := by
  apply Units.ext
  rfl

theorem jacobianGL_injective [Fintype X] [DecidableEq X] :
    Function.Injective (jacobianGL (R := R) (X := X)) := fun φ ψ h ↦ by
  apply Subtype.ext
  exact jacobian_injOn_IAut φ.property ψ.property (congrArg Units.val h)

/-- The injective group anti-homomorphism `IAut R (FreeMetabelianLie R X) 1 →* (GL X U)ᵐᵒᵖ`
sending `φ` to `MulOpposite.op (jacobianGL φ)`. -/
def jacobianHom [Fintype X] [DecidableEq X] :
    LieEquiv.IAut R (FreeMetabelianLie R X) 1 →* (GL X (MvPolynomial X R))ᵐᵒᵖ where
  toFun φ := MulOpposite.op (jacobianGL φ)
  map_one' := by simp
  map_mul' φ ψ := by rw [jacobianGL_mul, MulOpposite.op_mul]

@[simp] theorem jacobianHom_apply [Fintype X] [DecidableEq X]
    (φ : LieEquiv.IAut R (FreeMetabelianLie R X) 1) :
    jacobianHom φ = MulOpposite.op (jacobianGL φ) := rfl

theorem jacobianHom_injective [Fintype X] [DecidableEq X] :
    Function.Injective (jacobianHom (R := R) (X := X)) := fun _ _ h ↦
  jacobianGL_injective (MulOpposite.op_injective h)

/-- The injective covariant group homomorphism `IAut R (FreeMetabelianLie R X) 1 →* GL X U`
sending `φ` to `(jacobianGL φ)ᵀ`, matching the action on the wreath module `T_n`. -/
def jacobianTransposeHom [Fintype X] [DecidableEq X] :
    LieEquiv.IAut R (FreeMetabelianLie R X) 1 →* GL X (MvPolynomial X R) :=
  (Matrix.GeneralLinearGroup.transposeMulEquiv X).symm.toMonoidHom.comp jacobianHom

@[simp] theorem coe_jacobianTransposeHom [Fintype X] [DecidableEq X]
    (φ : LieEquiv.IAut R (FreeMetabelianLie R X) 1) :
    (jacobianTransposeHom φ : Matrix X X (MvPolynomial X R)) =
      (jacobian ((φ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X) :
        FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X))ᵀ := rfl

theorem jacobianTransposeHom_injective [Fintype X] [DecidableEq X] :
    Function.Injective (jacobianTransposeHom (R := R) (X := X)) :=
  (Matrix.GeneralLinearGroup.transposeMulEquiv X).symm.injective.comp jacobianHom_injective

end IAutEmbedding

/-! ### 3. Rank-1 Jacobian of conjugate elementary shears and tame `IAut` structure -/

section ConjugateShears

variable {R X : Type*} [CommRing R]

/-- Any element in the Lie subalgebra generated by `of R '' s` with `i ∉ s` has zero
`i`-th Fox derivative. -/
theorem foxDeriv_eq_zero_of_mem_lieSpan_of {s : Set X} {i : X} (his : i ∉ s)
    {g : FreeMetabelianLie R X}
    (hg : g ∈ LieSubalgebra.lieSpan R (FreeMetabelianLie R X) (of R '' s)) :
    foxDeriv i g = 0 := by
  let K : LieSubalgebra R (FreeMetabelianLie R X) :=
    { carrier := {u : FreeMetabelianLie R X | foxDeriv i u = 0}
      zero_mem' := foxDeriv_zero i
      add_mem' := fun {a b} ha hb ↦ by
        change foxDeriv i (a + b) = 0; rw [foxDeriv_add, ha, hb, add_zero]
      smul_mem' := fun r {a} ha ↦ by
        change foxDeriv i (r • a) = 0; rw [foxDeriv_smul, ha, smul_zero]
      lie_mem' := fun {a b} ha hb ↦ by
        change foxDeriv i ⁅a, b⁆ = 0; rw [foxDeriv_lie, ha, hb, mul_zero, mul_zero, sub_zero] }
  have hle : LieSubalgebra.lieSpan R (FreeMetabelianLie R X) (of R '' s) ≤ K := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨j, hj, rfl⟩
    have hji : j ≠ i := fun h ↦ his (h ▸ hj)
    exact foxDeriv_of_ne hji
  exact hle hg

variable {n : ℕ} [NeZero n]

/-- An element of the shear domain (generated by `x₁, ..., x_{n-1}`) has zero `0`-th Fox
derivative. -/
@[simp] theorem foxDeriv_zero_of_mem_shear_domain
    (f : ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
        LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))) :
    foxDeriv (0 : Fin n) (f : FreeMetabelianLie R (Fin n)) = 0 :=
  foxDeriv_eq_zero_of_mem_lieSpan_of (by simp) f.property.2

/-- Every elementary shear automorphism `shearAut f` lies in `IAut 1`. -/
theorem shearAut_mem_IAut_one
    (f : ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
        LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))) :
    shearAut f ∈ LieEquiv.IAut R (FreeMetabelianLie R (Fin n)) 1 := by
  rw [mem_IAut_iff_of, tailSubmodule_one]
  intro j
  by_cases hj : j = 0
  · subst hj
    simp only [shearAut_apply_zero, add_sub_cancel_left]
    exact f.property.1
  · simp [hj]

theorem shearAut_inv
    (f : ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
        LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))) :
    (shearAut f)⁻¹ = shearAut (-f) := by
  have hfix : ∀ {g : FreeMetabelianLie R (Fin n)},
      g ∈ LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}) →
      shearAut f g = g := by
    intro g hg
    let K : LieSubalgebra R (FreeMetabelianLie R (Fin n)) :=
      { carrier := {y : FreeMetabelianLie R (Fin n) | shearAut f y = y}
        zero_mem' := map_zero _
        add_mem' := fun {a b} ha hb ↦ by
          change shearAut f (a + b) = a + b
          rw [map_add, ha, hb]
        smul_mem' := fun r {a} ha ↦ by
          change shearAut f (r • a) = r • a
          rw [map_smul, ha]
        lie_mem' := fun {a b} ha hb ↦ by
          change shearAut f ⁅a, b⁆ = ⁅a, b⁆
          rw [LieEquiv.map_lie, ha, hb] }
    have hle : LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n))
        (of R '' {j : Fin n | j ≠ 0}) ≤ K := by
      rw [LieSubalgebra.lieSpan_le]
      rintro _ ⟨j, hj, rfl⟩
      exact shearAut_apply_ne hj f
    exact hle hg
  rw [inv_eq_iff_mul_eq_one]
  apply lieEquiv_ext
  intro j
  rw [LieEquiv.aut_mul_apply]
  by_cases hj : j = 0
  · subst hj
    have hcoe : ((-f : ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
        LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))) :
        FreeMetabelianLie R (Fin n)) = -(f : FreeMetabelianLie R (Fin n)) := rfl
    rw [shearAut_apply_zero, map_add, hcoe, map_neg, hfix f.property.2, shearAut_apply_zero,
      one_apply_eq_self]
    abel
  · simp [hj]

/-- Explicit Jacobian matrix of an elementary shear `shearAut f`. -/
theorem jacobian_shearAut
    (f : ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
        LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))) :
    jacobian (shearAut f : FreeMetabelianLie R (Fin n) →ₗ⁅R⁆ FreeMetabelianLie R (Fin n)) =
      1 + Matrix.of fun i j ↦
        if i = 0 then foxDeriv j (f : FreeMetabelianLie R (Fin n)) else 0 := by
  apply Matrix.ext
  intro i j
  simp only [jacobian_apply, LieEquiv.coe_toLieHom, Matrix.add_apply, Matrix.one_apply,
    Matrix.of_apply]
  by_cases hi : i = 0
  · subst hi
    simp [foxDeriv_of]
  · simp [hi, foxDeriv_of]

/-- The column vector `Φ = (α⁻¹)ᵀ e₀ = (MvPolynomial.C ((α⁻¹ : Matrix) 0 i))` for the rank-1
Jacobian of `linearLieEquiv α * shearAut f * (linearLieEquiv α)⁻¹`. -/
def shearPhiVec (α : GL (Fin n) R) : Fin n → MvPolynomial (Fin n) R :=
  fun i ↦ MvPolynomial.C (((α⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) 0 i)

theorem shearPhiVec_def (α : GL (Fin n) R) :
    shearPhiVec α =
      fun i ↦ MvPolynomial.C (((α⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) 0 i) :=
  rfl

@[simp] theorem shearPhiVec_apply (α : GL (Fin n) R) (i : Fin n) :
    shearPhiVec α i =
      MvPolynomial.C (((α⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) 0 i) := rfl

/-- The row vector `Ψ_j = ∑ k, mvPolyEnd (linearLieEquiv α) (foxDeriv k f) * C (α j k)` for the
rank-1 Jacobian of `linearLieEquiv α * shearAut f * (linearLieEquiv α)⁻¹`. -/
def shearPsiVec (α : GL (Fin n) R)
    (f : ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
        LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))) :
    Fin n → MvPolynomial (Fin n) R :=
  fun j ↦ ∑ k : Fin n,
    mvPolyEnd (linearLieEquiv R (Fin n) α).toLieHom (foxDeriv k (f : FreeMetabelianLie R (Fin n))) *
      MvPolynomial.C ((α : Matrix (Fin n) (Fin n) R) j k)

theorem shearPsiVec_def (α : GL (Fin n) R)
    (f : ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
        LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))) :
    shearPsiVec α f = fun j ↦ ∑ k : Fin n,
      mvPolyEnd (linearLieEquiv R (Fin n) α).toLieHom
        (foxDeriv k (f : FreeMetabelianLie R (Fin n))) *
        MvPolynomial.C ((α : Matrix (Fin n) (Fin n) R) j k) := rfl

@[simp] theorem shearPsiVec_apply (α : GL (Fin n) R)
    (f : ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
        LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0})))
    (j : Fin n) :
    shearPsiVec α f j = ∑ k : Fin n,
      mvPolyEnd (linearLieEquiv R (Fin n) α).toLieHom
        (foxDeriv k (f : FreeMetabelianLie R (Fin n))) *
        MvPolynomial.C ((α : Matrix (Fin n) (Fin n) R) j k) := rfl

/-- Every conjugate of an elementary shear lies in `IAut 1`. -/
theorem conj_shearAut_mem_IAut_one (α : GL (Fin n) R)
    (f : ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
        LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))) :
    linearLieEquiv R (Fin n) α * shearAut f * (linearLieEquiv R (Fin n) α)⁻¹ ∈
      LieEquiv.IAut R (FreeMetabelianLie R (Fin n)) 1 :=
  (LieEquiv.instNormalIAut 1).conj_mem _ (shearAut_mem_IAut_one f) _

/-- **Rank-1 conjugate shear Jacobian formula**:
`J(α * φ_f * α⁻¹) = 1 + Φ ⊗ Ψ`. -/
theorem jacobian_conj_shearAut (α : GL (Fin n) R)
    (f : ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
        LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))) :
    jacobian ((linearLieEquiv R (Fin n) α * shearAut f *
        (linearLieEquiv R (Fin n) α)⁻¹ :
          FreeMetabelianLie R (Fin n) ≃ₗ⁅R⁆ FreeMetabelianLie R (Fin n)) :
        FreeMetabelianLie R (Fin n) →ₗ⁅R⁆ FreeMetabelianLie R (Fin n)) =
      1 + Matrix.of fun i j ↦ shearPhiVec α i * shearPsiVec α f j := by
  have hL_inv : (linearLieEquiv R (Fin n) α)⁻¹ = linearLieEquiv R (Fin n) α⁻¹ :=
    (map_inv (linearLieEquiv R (Fin n)) α).symm
  have hcomp₁ : ((shearAut f * (linearLieEquiv R (Fin n) α)⁻¹ :
      FreeMetabelianLie R (Fin n) ≃ₗ⁅R⁆ FreeMetabelianLie R (Fin n)) :
      FreeMetabelianLie R (Fin n) →ₗ⁅R⁆ FreeMetabelianLie R (Fin n)) =
      (shearAut f : FreeMetabelianLie R (Fin n) →ₗ⁅R⁆ FreeMetabelianLie R (Fin n)).comp
        (linearLieEquiv R (Fin n) α⁻¹ :
          FreeMetabelianLie R (Fin n) →ₗ⁅R⁆ FreeMetabelianLie R (Fin n)) := by
    ext x
    simp only [LieHom.comp_apply, LieEquiv.coe_toLieHom]
    change shearAut f ((linearLieEquiv R (Fin n) α)⁻¹ (of R x)) =
      shearAut f (linearLieEquiv R (Fin n) α⁻¹ (of R x))
    rw [hL_inv]
  have hcomp₂ : ((linearLieEquiv R (Fin n) α * shearAut f * (linearLieEquiv R (Fin n) α)⁻¹ :
      FreeMetabelianLie R (Fin n) ≃ₗ⁅R⁆ FreeMetabelianLie R (Fin n)) :
      FreeMetabelianLie R (Fin n) →ₗ⁅R⁆ FreeMetabelianLie R (Fin n)) =
      (linearLieEquiv R (Fin n) α :
        FreeMetabelianLie R (Fin n) →ₗ⁅R⁆ FreeMetabelianLie R (Fin n)).comp
        ((shearAut f * (linearLieEquiv R (Fin n) α)⁻¹ :
          FreeMetabelianLie R (Fin n) ≃ₗ⁅R⁆ FreeMetabelianLie R (Fin n)) :
          FreeMetabelianLie R (Fin n) →ₗ⁅R⁆ FreeMetabelianLie R (Fin n)) := by
    ext x
    rfl
  have hJ₁ : jacobian ((shearAut f * (linearLieEquiv R (Fin n) α)⁻¹ :
      FreeMetabelianLie R (Fin n) ≃ₗ⁅R⁆ FreeMetabelianLie R (Fin n)) :
      FreeMetabelianLie R (Fin n) →ₗ⁅R⁆ FreeMetabelianLie R (Fin n)) =
      jacobian (linearLieEquiv R (Fin n) α⁻¹).toLieHom * jacobian (shearAut f).toLieHom := by
    rw [hcomp₁, jacobian_comp_of_mem_IAut (shearAut_mem_IAut_one f)]
  rw [hcomp₂, jacobian_comp, hJ₁]
  set E : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
    Matrix.of fun i j ↦ if i = 0 then foxDeriv j (f : FreeMetabelianLie R (Fin n)) else 0
  have hJs : jacobian (shearAut f).toLieHom = 1 + E := jacobian_shearAut f
  rw [hJs, Matrix.mul_add, Matrix.mul_one, map_add, Matrix.add_mul]
  have hmap_lin : (mvPolyEnd (linearLieEquiv R (Fin n) α).toLieHom).mapMatrix
      (jacobian (linearLieEquiv R (Fin n) α⁻¹).toLieHom) =
      jacobian (linearLieEquiv R (Fin n) α⁻¹).toLieHom := by
    apply Matrix.ext
    intro i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, jacobian_linearLieEquiv_apply,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hinv_mul : jacobian (linearLieEquiv R (Fin n) α⁻¹).toLieHom *
      jacobian (linearLieEquiv R (Fin n) α).toLieHom = 1 := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, jacobian_linearLieEquiv_apply, ← map_mul, ← map_sum,
      Matrix.one_apply]
    have hsum : (∑ k : Fin n, ((α⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) k i *
        (α : Matrix (Fin n) (Fin n) R) j k) = (((α * α⁻¹ : GL (Fin n) R) :
          Matrix (Fin n) (Fin n) R) j i) := by
      rw [Units.val_mul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hsum, mul_inv_cancel, Units.val_one, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [hmap_lin, hinv_mul]
  congr 1
  rw [map_mul, hmap_lin]
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
    jacobian_linearLieEquiv_apply, Matrix.of_apply, shearPhiVec_apply, shearPsiVec_apply, E]
  calc (∑ k : Fin n,
      (∑ r : Fin n, MvPolynomial.C (((α⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) r i) *
        mvPolyEnd (linearLieEquiv R (Fin n) α).toLieHom
          (if r = 0 then foxDeriv k (f : FreeMetabelianLie R (Fin n)) else 0)) *
        MvPolynomial.C ((α : Matrix (Fin n) (Fin n) R) j k))
    _ = ∑ k : Fin n,
        (MvPolynomial.C (((α⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) 0 i) *
          mvPolyEnd (linearLieEquiv R (Fin n) α).toLieHom
            (foxDeriv k (f : FreeMetabelianLie R (Fin n)))) *
          MvPolynomial.C ((α : Matrix (Fin n) (Fin n) R) j k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single 0]
      · simp
      · intro r _ hr; simp [hr]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    _ = MvPolynomial.C (((α⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) 0 i) *
        ∑ k : Fin n, mvPolyEnd (linearLieEquiv R (Fin n) α).toLieHom
          (foxDeriv k (f : FreeMetabelianLie R (Fin n))) *
          MvPolynomial.C ((α : Matrix (Fin n) (Fin n) R) j k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _

/-- First orthogonality law for the rank-1 perturbation of a conjugate shear: `Ψ ⬝ᵥ Φ = 0`. -/
theorem dotProduct_shearPsiVec_shearPhiVec (α : GL (Fin n) R)
    (f : ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
        LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))) :
    shearPsiVec α f ⬝ᵥ shearPhiVec α = 0 := by
  change ∑ j : Fin n, shearPsiVec α f j * shearPhiVec α j = 0
  simp only [shearPsiVec_apply, shearPhiVec_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [mul_assoc, ← Finset.mul_sum, ← map_mul, ← map_sum]
  have hsum : (∑ j : Fin n, (α : Matrix (Fin n) (Fin n) R) j k *
      ((α⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) 0 j) =
      (((α⁻¹ * α : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) 0 k) := by
    rw [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hsum, inv_mul_cancel, Units.val_one, Matrix.one_apply]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [Ne.symm hk]

/-- Second orthogonality law for the rank-1 perturbation of a conjugate shear: `Ψ ⬝ᵥ Y = 0`. -/
theorem dotProduct_shearPsiVec_X (α : GL (Fin n) R)
    (f : ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
        LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))) :
    shearPsiVec α f ⬝ᵥ MvPolynomial.X = 0 := by
  change ∑ j : Fin n, shearPsiVec α f j * MvPolynomial.X j = 0
  simp only [shearPsiVec_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap : (∑ k : Fin n, ∑ j : Fin n,
      mvPolyEnd (linearLieEquiv R (Fin n) α).toLieHom
        (foxDeriv k (f : FreeMetabelianLie R (Fin n))) *
        MvPolynomial.C ((α : Matrix (Fin n) (Fin n) R) j k) * MvPolynomial.X j) =
      mvPolyEnd (linearLieEquiv R (Fin n) α).toLieHom
        (∑ k : Fin n, foxDeriv k (f : FreeMetabelianLie R (Fin n)) * MvPolynomial.X k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, map_mul, mvPolyEnd_linearLieEquiv_X]
  rw [hswap, sum_fintype_foxDeriv_mul_X_of_mem_derivedSeries_one f.property.1, map_zero]

/-- Structure theorem for `TAut R (Fin n) ∩ IAut R _ 1` over an arbitrary commutative ring `R`
(`n ≥ 1`): every tame `IAut` automorphism lies in the subgroup generated by conjugates
`linearLieEquiv α * shearAut f * (linearLieEquiv α)⁻¹` with
`α ∈ diagonalTorus R n ⊔ elementarySubgroup (Fin n) R`. -/
theorem TAut_inf_IAut_one_eq_closure :
    TAut R (Fin n) ⊓ LieEquiv.IAut R (FreeMetabelianLie R (Fin n)) 1 =
      Subgroup.closure
        {ψ | ∃ (α : GL (Fin n) R),
          α ∈ TauCeti.diagonalTorus R n ⊔ TauCeti.elementarySubgroup (Fin n) R ∧
          ∃ (f : ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
              LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
            LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))),
          linearLieEquiv R (Fin n) α * shearAut f * (linearLieEquiv R (Fin n) α)⁻¹ = ψ} := by
  let G : Subgroup (GL (Fin n) R) :=
    TauCeti.diagonalTorus R n ⊔ TauCeti.elementarySubgroup (Fin n) R
  let H : Subgroup (FreeMetabelianLie R (Fin n) ≃ₗ⁅R⁆ FreeMetabelianLie R (Fin n)) :=
    G.map (linearLieEquiv R (Fin n))
  let S : Set (FreeMetabelianLie R (Fin n) ≃ₗ⁅R⁆ FreeMetabelianLie R (Fin n)) :=
    {ψ | ∃ (α : GL (Fin n) R), α ∈ G ∧
      ∃ (f : ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
          LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
        LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))),
      linearLieEquiv R (Fin n) α * shearAut f * (linearLieEquiv R (Fin n) α)⁻¹ = ψ}
  let K := Subgroup.closure S
  have hK_le : K ≤ TAut R (Fin n) ⊓ LieEquiv.IAut R (FreeMetabelianLie R (Fin n)) 1 := by
    rw [Subgroup.closure_le]
    rintro _ ⟨α, hα, f, rfl⟩
    refine ⟨?_, conj_shearAut_mem_IAut_one α f⟩
    dsimp only [G] at hα
    rw [← Matrix.GeneralLinearGroup.diagGL_range_eq_diagonalTorus] at hα
    exact (TAut R (Fin n)).mul_mem
      ((TAut R (Fin n)).mul_mem (linearLieEquiv_mem_TAut_of_mem_sup hα) (shearAut_mem_TAut f))
      ((TAut R (Fin n)).inv_mem (linearLieEquiv_mem_TAut_of_mem_sup hα))
  have hnorm : ∀ h ∈ H, ∀ k ∈ K, h * k * h⁻¹ ∈ K := by
    rintro _ ⟨β, hβ, rfl⟩ k hk
    induction hk using Subgroup.closure_induction with
    | mem _ hx =>
      obtain ⟨α, hα, f, rfl⟩ := hx
      refine Subgroup.subset_closure ⟨β * α, mul_mem hβ hα, f, ?_⟩
      simp only [map_mul, mul_inv_rev, mul_assoc]
    | one => rw [mul_one, mul_inv_cancel]; exact K.one_mem
    | mul x y _ _ hx hy =>
      have hid : linearLieEquiv R (Fin n) β * (x * y) * (linearLieEquiv R (Fin n) β)⁻¹ =
          (linearLieEquiv R (Fin n) β * x * (linearLieEquiv R (Fin n) β)⁻¹) *
            (linearLieEquiv R (Fin n) β * y * (linearLieEquiv R (Fin n) β)⁻¹) := by
        group
      rw [hid]
      exact mul_mem hx hy
    | inv x _ hx =>
      have hid : linearLieEquiv R (Fin n) β * x⁻¹ * (linearLieEquiv R (Fin n) β)⁻¹ =
          (linearLieEquiv R (Fin n) β * x * (linearLieEquiv R (Fin n) β)⁻¹)⁻¹ := by
        group
      rw [hid]
      exact inv_mem hx
  let P : Subgroup (FreeMetabelianLie R (Fin n) ≃ₗ⁅R⁆ FreeMetabelianLie R (Fin n)) :=
    { carrier := {φ | ∃ k ∈ K, ∃ h ∈ H, k * h = φ}
      one_mem' := ⟨1, K.one_mem, 1, H.one_mem, mul_one 1⟩
      mul_mem' := by
        rintro _ _ ⟨k₁, hk₁, h₁, hh₁, rfl⟩ ⟨k₂, hk₂, h₂, hh₂, rfl⟩
        refine ⟨k₁ * (h₁ * k₂ * h₁⁻¹), mul_mem hk₁ (hnorm h₁ hh₁ k₂ hk₂), h₁ * h₂,
          mul_mem hh₁ hh₂, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨k, hk, h, hh, rfl⟩
        refine ⟨h⁻¹ * k⁻¹ * h, ?_, h⁻¹, inv_mem hh, ?_⟩
        · simpa using hnorm h⁻¹ (inv_mem hh) k⁻¹ (inv_mem hk)
        · group }
  have hT_le_P : TAut R (Fin n) ≤ P := by
    rw [TAut_fin_succ_eq_closure, Subgroup.closure_le]
    rintro φ (⟨α, hα, rfl⟩ | ⟨f, rfl⟩)
    · exact ⟨1, K.one_mem, linearLieEquiv R (Fin n) α, ⟨α, hα, rfl⟩, one_mul _⟩
    · refine ⟨shearAut f, Subgroup.subset_closure ⟨1, G.one_mem, f, by simp⟩, 1, H.one_mem,
        mul_one _⟩
  refine le_antisymm ?_ hK_le
  intro φ ⟨hT, hI⟩
  obtain ⟨k, hk, h, hh, rfl⟩ := hT_le_P hT
  have hhI : h ∈ LieEquiv.IAut R (FreeMetabelianLie R (Fin n)) 1 := by
    have hkI : k ∈ LieEquiv.IAut R (FreeMetabelianLie R (Fin n)) 1 := (hK_le hk).2
    simpa [mul_assoc] using mul_mem (inv_mem hkI) hI
  obtain ⟨α, _, rfl⟩ := hh
  have hα1 : α = 1 := by
    rw [← abelianizationGLHom_linearLieEquiv (R := R) (X := Fin n) α]
    rw [← ker_abelianizationGLHom] at hhI
    exact hhI
  subst hα1
  have hk1 : k * linearLieEquiv R (Fin n) 1 = k := by simp
  rw [hk1]
  exact hk

/-- Over a field `K` (`n ≥ 1`), `TAut K (Fin n) ∩ IAut K _ 1` is generated by all `GL`-conjugates
of elementary shear automorphisms `linearLieEquiv α * shearAut f * (linearLieEquiv α)⁻¹`. -/
theorem TAut_inf_IAut_one_eq_closure_of_field (K : Type*) [Field K] :
    TAut K (Fin n) ⊓ LieEquiv.IAut K (FreeMetabelianLie K (Fin n)) 1 =
      Subgroup.closure
        {ψ | ∃ (α : GL (Fin n) K)
          (f : ↥((LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin n)) 1 :
              LieSubalgebra K (FreeMetabelianLie K (Fin n))) ⊓
            LieSubalgebra.lieSpan K (FreeMetabelianLie K (Fin n)) (of K '' {j : Fin n | j ≠ 0}))),
          linearLieEquiv K (Fin n) α * shearAut f * (linearLieEquiv K (Fin n) α)⁻¹ = ψ} := by
  rw [TAut_inf_IAut_one_eq_closure, ← Matrix.GeneralLinearGroup.diagGL_range_eq_diagonalTorus,
    Matrix.GeneralLinearGroup.diag_sup_elementarySubgroup_eq_top_of_field]
  simp

private lemma list_prod_conj_shearAut_inv
    (l : List (GL (Fin n) R ×
      ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
          LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
        LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n))
          (of R '' {j : Fin n | j ≠ 0})))) :
    (l.map fun p ↦ linearLieEquiv R (Fin n) p.1 * shearAut p.2 *
        (linearLieEquiv R (Fin n) p.1)⁻¹).prod⁻¹ =
      ((l.reverse.map fun p ↦ (p.1, -p.2)).map fun p ↦
        linearLieEquiv R (Fin n) p.1 * shearAut p.2 *
          (linearLieEquiv R (Fin n) p.1)⁻¹).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    have hhd : (linearLieEquiv R (Fin n) hd.1 * shearAut hd.2 *
        (linearLieEquiv R (Fin n) hd.1)⁻¹)⁻¹ =
        linearLieEquiv R (Fin n) hd.1 * shearAut (-hd.2) *
          (linearLieEquiv R (Fin n) hd.1)⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev, inv_inv, shearAut_inv, mul_assoc]
    simp only [List.map_cons, List.prod_cons, mul_inv_rev, ih, hhd, List.reverse_cons,
      List.map_append, List.map_nil, List.prod_append, List.prod_nil, mul_one]

/-- Every `φ ∈ TAut R (Fin n) ∩ IAut R _ 1` (`n ≥ 1`) factors as a finite product of conjugates
`linearLieEquiv α * shearAut f * (linearLieEquiv α)⁻¹` with
`α ∈ diagonalTorus R n ⊔ elementarySubgroup (Fin n) R`. -/
theorem exists_list_prod_conj_shearAut_of_mem_TAut_inter_IAut_one
    {φ : FreeMetabelianLie R (Fin n) ≃ₗ⁅R⁆ FreeMetabelianLie R (Fin n)}
    (hT : φ ∈ TAut R (Fin n)) (hI : φ ∈ LieEquiv.IAut R (FreeMetabelianLie R (Fin n)) 1) :
    ∃ l : List (GL (Fin n) R ×
        ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
            LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
          LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))),
      (∀ p ∈ l, p.1 ∈ TauCeti.diagonalTorus R n ⊔ TauCeti.elementarySubgroup (Fin n) R) ∧
      φ = (l.map fun p ↦
        linearLieEquiv R (Fin n) p.1 * shearAut p.2 * (linearLieEquiv R (Fin n) p.1)⁻¹).prod := by
  have hmem : φ ∈ TAut R (Fin n) ⊓ LieEquiv.IAut R (FreeMetabelianLie R (Fin n)) 1 := ⟨hT, hI⟩
  clear hT hI
  rw [TAut_inf_IAut_one_eq_closure] at hmem
  induction hmem using Subgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨α, hα, f, rfl⟩ := hx
    exact ⟨[(α, f)], fun p hp ↦ by simp_all, by simp⟩
  | one => exact ⟨[], by simp, by simp⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨la, hla, rfl⟩ := ha
    obtain ⟨lb, hlb, rfl⟩ := hb
    refine ⟨la ++ lb, fun p hp ↦ ?_, by simp⟩
    rcases List.mem_append.1 hp with hpa | hpb
    · exact hla p hpa
    · exact hlb p hpb
  | inv _ _ ha =>
    obtain ⟨la, hla, rfl⟩ := ha
    refine ⟨la.reverse.map (fun p ↦ (p.1, -p.2)), ?_, list_prod_conj_shearAut_inv la⟩
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hla q (List.mem_reverse.1 hq)

/-- Over a field `K` (`n ≥ 1`), every `φ ∈ TAut K (Fin n) ∩ IAut K _ 1` factors as a finite
product of `GL`-conjugates of elementary shear automorphisms. -/
theorem exists_list_prod_conj_shearAut_of_mem_TAut_inter_IAut_one_of_field
    (K : Type*) [Field K]
    {φ : FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin n)}
    (hT : φ ∈ TAut K (Fin n)) (hI : φ ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin n)) 1) :
    ∃ l : List (GL (Fin n) K ×
        ↥((LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin n)) 1 :
            LieSubalgebra K (FreeMetabelianLie K (Fin n))) ⊓
          LieSubalgebra.lieSpan K (FreeMetabelianLie K (Fin n)) (of K '' {j : Fin n | j ≠ 0}))),
      φ = (l.map fun p ↦
        linearLieEquiv K (Fin n) p.1 * shearAut p.2 * (linearLieEquiv K (Fin n) p.1)⁻¹).prod := by
  obtain ⟨l, _, hl⟩ := exists_list_prod_conj_shearAut_of_mem_TAut_inter_IAut_one hT hI
  exact ⟨l, hl⟩

/-- For every `φ ∈ TAut R (Fin n) ∩ IAut R _ 1` (`n ≥ 1`), `jacobian φ.toLieHom` factors as a
finite product of rank-1 matrices `1 + Φ ⊗ Ψ` satisfying `Ψ ⬝ᵥ Φ = 0` and `Ψ ⬝ᵥ X = 0`. -/
theorem jacobian_eq_list_prod_rankOne_of_mem_TAut_inter_IAut_one
    {φ : FreeMetabelianLie R (Fin n) ≃ₗ⁅R⁆ FreeMetabelianLie R (Fin n)}
    (hT : φ ∈ TAut R (Fin n)) (hI : φ ∈ LieEquiv.IAut R (FreeMetabelianLie R (Fin n)) 1) :
    ∃ l : List (GL (Fin n) R ×
        ↥((LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
            LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
          LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))),
      jacobian (φ : FreeMetabelianLie R (Fin n) →ₗ⁅R⁆ FreeMetabelianLie R (Fin n)) =
        (l.map fun p ↦ 1 + Matrix.of fun i j ↦ shearPhiVec p.1 i * shearPsiVec p.1 p.2 j).prod ∧
      (∀ p ∈ l, shearPsiVec p.1 p.2 ⬝ᵥ shearPhiVec p.1 = 0 ∧
        shearPsiVec p.1 p.2 ⬝ᵥ MvPolynomial.X = 0) := by
  obtain ⟨l, hl, rfl⟩ := exists_list_prod_conj_shearAut_of_mem_TAut_inter_IAut_one hT hI
  clear hT hI hl
  refine ⟨l.reverse, ?_, fun p _ ↦
    ⟨dotProduct_shearPsiVec_shearPhiVec p.1 p.2, dotProduct_shearPsiVec_X p.1 p.2⟩⟩
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
      List.prod_append, List.map_nil, List.prod_nil, mul_one]
    rw [jacobian_mul_of_mem_IAut (conj_shearAut_mem_IAut_one hd.1 hd.2), ih,
      jacobian_conj_shearAut]

end ConjugateShears

/-! ### 4. Inner exponential automorphisms `expAd` -/

section InnerAutomorphisms

variable {R X : Type*} [CommRing R]

/-- Any two elements of the derived ideal `[M, M]` act with vanishing nested brackets on `M`. -/
theorem lie_lie_eq_zero_of_mem_derivedSeries_one
    {z₁ z₂ : FreeMetabelianLie R X}
    (hz₁ : z₁ ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1)
    (hz₂ : z₂ ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1)
    (m : FreeMetabelianLie R X) :
    ⁅z₁, ⁅z₂, m⁆⁆ = 0 := by
  have hm : ⁅z₂, m⁆ ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1 := by
    rw [← lie_skew]
    exact (LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1).neg_mem
      ((LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1).lie_mem hz₂)
  exact congrArg Subtype.val
    (trivial_lie_zero _ _ (⟨z₁, hz₁⟩ : LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1)
      ⟨⁅z₂, m⁆, hm⟩)

/-- For `z ∈ [M, M]`, `(ad z)^2 = 0`: `⁅z, ⁅z, m⁆⁆ = 0` for all `m`. -/
theorem ad_ad_eq_zero {z : FreeMetabelianLie R X}
    (hz : z ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1)
    (m : FreeMetabelianLie R X) :
    ⁅z, ⁅z, m⁆⁆ = 0 :=
  lie_lie_eq_zero_of_mem_derivedSeries_one hz hz m

/-- The inner exponential Lie automorphism `exp(ad z) = id + ad z` associated to `z ∈ [M, M]`,
with inverse `id - ad z`. -/
def expAd {z : FreeMetabelianLie R X}
    (hz : z ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) :
    FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X where
  toFun m := m + ⁅z, m⁆
  invFun m := m - ⁅z, m⁆
  map_add' a b := by rw [lie_add]; abel
  map_smul' r a := by rw [lie_smul, smul_add]; rfl
  map_lie' {a b} := by
    have hmem : ∀ u, ⁅z, u⁆ ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1 :=
      fun u ↦ by
        rw [← lie_skew]
        exact (LieAlgebra.derivedSeries R _ 1).neg_mem
          ((LieAlgebra.derivedSeries R _ 1).lie_mem hz)
    have h12 : ⁅⁅z, a⁆, ⁅z, b⁆⁆ = 0 :=
      congrArg Subtype.val
        (trivial_lie_zero _ _
          (⟨⁅z, a⁆, hmem a⟩ : LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1)
          ⟨⁅z, b⁆, hmem b⟩)
    rw [add_lie, lie_add, lie_add, h12, add_zero, leibniz_lie z a b]
    abel
  left_inv m := by
    simp only [lie_add, ad_ad_eq_zero hz m, add_zero, add_sub_cancel_right]
  right_inv m := by
    simp only [lie_sub, ad_ad_eq_zero hz m, sub_zero, sub_add_cancel]

@[simp] theorem expAd_apply {z : FreeMetabelianLie R X}
    (hz : z ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1)
    (m : FreeMetabelianLie R X) :
    expAd hz m = m + ⁅z, m⁆ := rfl

@[simp] theorem expAd_symm_apply {z : FreeMetabelianLie R X}
    (hz : z ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1)
    (m : FreeMetabelianLie R X) :
    (expAd hz).symm m = m - ⁅z, m⁆ := rfl

@[simp] theorem expAd_zero :
    expAd (LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1).zero_mem = 1 := by
  ext m
  simp

theorem expAd_add {z₁ z₂ : FreeMetabelianLie R X}
    (hz₁ : z₁ ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1)
    (hz₂ : z₂ ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) :
    expAd ((LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1).add_mem hz₁ hz₂) =
      expAd hz₁ * expAd hz₂ := by
  ext m
  rw [LieEquiv.aut_mul_apply, expAd_apply, expAd_apply, expAd_apply, lie_add,
    lie_lie_eq_zero_of_mem_derivedSeries_one hz₁ hz₂ m, add_zero, add_lie]
  abel

theorem expAd_inv {z : FreeMetabelianLie R X}
    (hz : z ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) :
    (expAd hz)⁻¹ =
      expAd ((LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1).neg_mem hz) := by
  ext m
  change (expAd hz).symm m = _
  simp [neg_lie, sub_eq_add_neg]

/-- Every inner exponential automorphism `expAd hz` belongs to `IAut 1`. -/
theorem expAd_mem_IAut_one {z : FreeMetabelianLie R X}
    (hz : z ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) :
    expAd hz ∈ LieEquiv.IAut R (FreeMetabelianLie R X) 1 := by
  rw [LieEquiv.mem_IAut_iff]
  intro m
  have h1 : LieModule.lowerCentralSeries R (FreeMetabelianLie R X)
      (FreeMetabelianLie R X) 1 = LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1 := rfl
  rw [h1, expAd_apply, add_sub_cancel_left, ← lie_skew]
  exact (LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1).neg_mem
    ((LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1).lie_mem hz)

/-- Fox derivative of `[z, x_i]` for `z ∈ [M, M]`: `∂[z, x_i]/∂x_j = - y_i ∂z/∂x_j`. -/
theorem foxDeriv_lie_of_mem_derivedSeries_one {z : FreeMetabelianLie R X}
    (hz : z ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) (i j : X) :
    foxDeriv j ⁅z, of R i⁆ = -(MvPolynomial.X i * foxDeriv j z) := by
  rw [foxDeriv_lie, (mem_derivedSeries_one_iff_yPart_eq_zero z).1 hz, map_zero, zero_mul,
    zero_sub, shmelkinHom_of, finsuppToMvPolynomial_single, one_smul]

/-- **Jacobian formula for inner exponential automorphisms**:
`J(expAd hz) = 1 - Y ∂z`. -/
theorem jacobian_expAd [DecidableEq X] {z : FreeMetabelianLie R X}
    (hz : z ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) :
    jacobian (expAd hz : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) =
      1 - Matrix.of fun i j ↦ MvPolynomial.X i * foxDeriv j z := by
  apply Matrix.ext
  intro i j
  simp only [jacobian_apply, LieEquiv.coe_toLieHom, expAd_apply, foxDeriv_add,
    foxDeriv_lie_of_mem_derivedSeries_one hz, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
    foxDeriv_of, sub_eq_add_neg]

theorem jacobian_expAd_apply [DecidableEq X] {z : FreeMetabelianLie R X}
    (hz : z ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) (i j : X) :
    jacobian (expAd hz : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) i j =
      (if i = j then 1 else 0) - MvPolynomial.X i * foxDeriv j z := by
  rw [jacobian_expAd]
  simp [Matrix.one_apply]

/-- `expAd hz = 1` if and only if `z` centralizes every generator `of R x`. -/
theorem expAd_eq_one_iff_forall_lie_of_eq_zero {z : FreeMetabelianLie R X}
    (hz : z ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) :
    expAd hz = 1 ↔ ∀ x : X, ⁅z, of R x⁆ = 0 := by
  constructor
  · intro h x
    have hx := DFunLike.congr_fun h (of R x)
    simpa [expAd_apply] using hx
  · intro h
    apply lieEquiv_ext
    intro x
    simp [expAd_apply, h x]

/-- Faithfulness of `expAd` over every commutative ring `R` and generating type `X`:
`expAd hz = 1 ↔ z = 0`. -/
theorem expAd_eq_one_iff {z : FreeMetabelianLie R X}
    (hz : z ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) :
    expAd hz = 1 ↔ z = 0 := by
  constructor
  · intro h
    rw [← foxDeriv_eq_zero_iff_of_mem_derivedSeries_one hz]
    intro j
    have hlie : ⁅z, of R j⁆ = 0 := (expAd_eq_one_iff_forall_lie_of_eq_zero hz).1 h j
    have hfox : -(MvPolynomial.X j * foxDeriv j z) = 0 := by
      rw [← foxDeriv_lie_of_mem_derivedSeries_one hz j j, hlie, foxDeriv_zero]
    have hmul : foxDeriv j z * MvPolynomial.X j = 0 := by
      rw [mul_comm]
      exact neg_eq_zero.1 hfox
    apply MvPolynomial.ext
    intro α
    rw [← MvPolynomial.coeff_mul_X α j (foxDeriv j z), hmul]
    simp
  · rintro rfl
    exact expAd_zero

theorem expAd_ne_one_of_ne_zero {z : FreeMetabelianLie R X}
    (hz : z ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) (hz0 : z ≠ 0) :
    expAd hz ≠ 1 := fun h ↦ hz0 ((expAd_eq_one_iff hz).1 h)

end InnerAutomorphisms

/-! ### 5. Rank-2 wildness of nontrivial inner automorphisms -/

section RankTwoWildness

variable {R : Type*} [CommRing R]

/-- Every tame automorphism of `FreeMetabelianLie R (Fin 2)` has constant Jacobian entries
(in the range of `MvPolynomial.C`). -/
theorem jacobian_mem_range_C_of_mem_TAut_fin_two
    {φ : FreeMetabelianLie R (Fin 2) ≃ₗ⁅R⁆ FreeMetabelianLie R (Fin 2)}
    (hφ : φ ∈ TAut R (Fin 2)) (i j : Fin 2) :
    jacobian (φ : FreeMetabelianLie R (Fin 2) →ₗ⁅R⁆ FreeMetabelianLie R (Fin 2)) i j ∈
      Set.range (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R) := by
  rw [TAut_fin_two_eq_map] at hφ
  obtain ⟨M, _, rfl⟩ := hφ
  exact ⟨(M : Matrix (Fin 2) (Fin 2) R) j i, (jacobian_linearLieEquiv_apply M i j).symm⟩

/-- If `z ∈ [M, M]` is nonzero, then every row of `jacobian (expAd hz)` has an entry outside
`Set.range MvPolynomial.C` (i.e. of positive degree). -/
theorem exists_jacobian_expAd_not_mem_range_C {X : Type*}
    {z : FreeMetabelianLie R X}
    (hz : z ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1) (hz0 : z ≠ 0) (i : X) :
    ∃ j : X,
      jacobian (expAd hz : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) i j ∉
        Set.range (MvPolynomial.C : R →+* MvPolynomial X R) := by
  classical
  have hfox : ¬ ∀ j : X, foxDeriv j z = 0 := by
    rwa [foxDeriv_eq_zero_iff_of_mem_derivedSeries_one hz]
  push Not at hfox
  obtain ⟨j, hj⟩ := hfox
  refine ⟨j, ?_⟩
  rintro ⟨r, hr⟩
  obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.2 hj
  rw [MvPolynomial.mem_support_iff] at hα
  let β : X →₀ ℕ := α + Finsupp.single i 1
  have hβ0 : β ≠ 0 := by
    intro h
    have hi := DFunLike.congr_fun h i
    simp [β] at hi
  have hlhs : (MvPolynomial.C r : MvPolynomial X R).coeff β = 0 := by
    rw [MvPolynomial.coeff_C, ite_eq_right hβ0]
  have hrhs1 : (if i = j then (1 : MvPolynomial X R) else 0).coeff β = 0 := by
    split_ifs with hij
    · rw [← MvPolynomial.C_1, MvPolynomial.coeff_C, ite_eq_right hβ0]
    · simp
  have hrhs2 : (MvPolynomial.X i * foxDeriv j z).coeff β = (foxDeriv j z).coeff α := by
    rw [mul_comm, MvPolynomial.coeff_mul_X]
  have hcoeff := congrArg (fun p : MvPolynomial X R ↦ p.coeff β) hr
  rw [hlhs, jacobian_expAd_apply, AddMonoidAlgebra.coeff_sub, sub_apply, hrhs1, hrhs2,
    zero_sub] at hcoeff
  exact hα (neg_eq_zero.1 hcoeff.symm)

/-- **Rank-2 wildness** over an arbitrary commutative ring `R`: every nontrivial inner exponential
automorphism `expAd hz` (`0 ≠ z ∈ [M₂, M₂]`) is wild (`∉ TAut R (Fin 2)`). -/
theorem expAd_not_mem_TAut_fin_two
    {z : FreeMetabelianLie R (Fin 2)}
    (hz : z ∈ LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin 2)) 1) (hz0 : z ≠ 0) :
    expAd hz ∉ TAut R (Fin 2) := by
  intro hT
  obtain ⟨j, hj⟩ := exists_jacobian_expAd_not_mem_range_C hz hz0 (0 : Fin 2)
  exact hj (jacobian_mem_range_C_of_mem_TAut_fin_two hT (0 : Fin 2) j)

/-- Concrete non-vacuous wildness witness in rank `2` over any nontrivial commutative ring `R`:
`exp(ad [x₀, x₁]) ∉ TAut R (Fin 2)`. -/
theorem expAd_lie_of_not_mem_TAut_fin_two [Nontrivial R] :
    let hmem : ⁅of R (0 : Fin 2), of R (1 : Fin 2)⁆ ∈
        LieAlgebra.derivedSeries R (FreeMetabelianLie R (Fin 2)) 1 := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie trivial trivial
    expAd hmem ∉ TAut R (Fin 2) := by
  intro hmem
  refine expAd_not_mem_TAut_fin_two hmem ?_
  intro h0
  have hf := congrArg (foxDeriv (1 : Fin 2)) h0
  rw [foxDeriv_lie, shmelkinHom_of, shmelkinHom_of, finsuppToMvPolynomial_single,
    finsuppToMvPolynomial_single, one_smul, one_smul, foxDeriv_of_self,
    foxDeriv_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_one, mul_zero, sub_zero, foxDeriv_zero]
    at hf
  exact MvPolynomial.X_ne_zero (0 : Fin 2) hf

end RankTwoWildness

end LieAlgebra.FreeMetabelianLie

end
