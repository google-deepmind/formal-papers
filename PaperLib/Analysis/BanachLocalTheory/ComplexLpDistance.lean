module

public import PaperLib.Analysis.BanachLocalTheory.BanachMazur
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import TauCeti.Analysis.Normed.Lp.Dual
public import TauCeti.MeasureTheory.Function.LpSeminorm.Count

import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Complex Finite-Dimensional Lp Banach-Mazur Distances, Matrix Riesz-Thorin,
# and DFT Hadamard Matrices

This module develops finite-dimensional `ℓ_p` duality, matrix Riesz–Thorin interpolation, complex
DFT Hadamard matrices, and Hadamard-based Banach–Mazur upper bounds over `ℝ` and `ℂ`, together
with the canonical complex `ℓ_p`–`ℓ_q` Banach–Mazur open conjecture predicates:

1. **Finite-dimensional `PiLp` duality (`PiLp.strongDualEquiv`,
   `TauCeti.banachMazurDist_piLp_conj`)**: for every `[RCLike 𝕜]`, `[Fintype ι]`, and Hölder
   conjugate exponents `1 ≤ p, q ≤ ∞` (including `p = ∞, q = 1`), the scalar pairing
   `x ↦ (y ↦ ∑ i, x i * y i)` identifies
   `StrongDual 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) ≃ₗᵢ[𝕜] PiLp q (fun _ : ι ↦ 𝕜)`. Combined with
   finite-dimensional Banach–Mazur duality, this yields
   `d_BM(ℓ_p(ι, 𝕜), ℓ_q(ι, 𝕜)) = d_BM(ℓ_{p'}(ι, 𝕜), ℓ_{q'}(ι, 𝕜))`.
2. **Matrix operators on `PiLp` and finite Riesz–Thorin interpolation (`Matrix.piLpCLM`,
   `Matrix.opNorm_piLpCLM_le_rpow_mul_rpow`)**: any matrix `A : Matrix m n 𝕜` acts continuously
   from `PiLp p (fun _ : n ↦ 𝕜)` to `PiLp q (fun _ : m ↦ 𝕜)` via `A *ᵥ ·`. Bridging
   `MeasureTheory.eLpNorm` on `Measure.count` to `‖WithLp.toLp p ·‖` and invoking
   `TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm` yields complex Riesz–Thorin interpolation for
   matrices, together with the real `(1, ∞)`-to-`(2, 2)` interpolation corollary via
   complexification and the `(1, ∞)` and `(2, 2)` Hadamard-endpoint norm bounds.
3. **DFT Hadamard matrices and Hadamard Banach–Mazur upper bounds (`Matrix.dftHadamardMatrix`,
   `Matrix.dftMatrixOneBased`, `TauCeti.banachMazurDist_piLp_le_of_isHadamard`,
   `TauCeti.banachMazurDist_complex_piLp_le`)**: the unnormalized `n × n` DFT matrix
   `exp (2πi j k / n)` (named `Matrix.dftHadamardMatrix` to avoid collision with the normalized
   unitary `Matrix.dftMatrix` in `PaperLib.LinearAlgebra.Matrix.Spark`) and its 1-based shifted
   variant `Matrix.dftMatrixOneBased` are complex Hadamard matrices for `n ≥ 1`. Any `n × n`
   Hadamard matrix over `𝕜 ∈ {ℝ, ℂ}` yields
   `d_BM(ℓ_p^n(𝕜), ℓ_q^n(𝕜)) ≤ n ^ max (1 / 2 - 1 / p) (1 / q - 1 / 2)` for `1 ≤ q ≤ 2 ≤ p ≤ ∞`,
   holding unconditionally over `ℂ` for all `n ≥ 1`.
4. **Canonical open conjecture predicates (`TauCeti.ComplexBanachMazurL1LInfConjecture`,
   `TauCeti.ComplexBanachMazurLpLqConjecture`)**: exact equality conjectures for
   `d_BM(ℓ_1^n(ℂ), ℓ_∞^n(ℂ)) = √n` and `d_BM(ℓ_p^n(ℂ), ℓ_q^n(ℂ)) = n ^ max (1/2 - 1/p) (1/q - 1/2)`,
   with reduction `.toL1LInf` and unconditional `n = 1` proofs.

## Main declarations

- `PiLp.strongDualEquiv`, `PiLp.strongDualEquiv_apply`, `PiLp.strongDualEquiv_symm_apply`.
- `TauCeti.banachMazurDist_piLp_conj`.
- `Matrix.piLpCLM`, `Matrix.piLpCLM_def`, `Matrix.piLpCLM_apply`, `Matrix.piLpCLM_comp`,
  `Matrix.piLpCLM_one`, `Matrix.piLpCLE_of_mul_eq_one`.
- `Matrix.opNorm_piLpCLM_one_top_le`, `Matrix.opNorm_piLpCLM_two_two_of_conjTranspose_mul`,
  `Matrix.opNorm_piLpCLM_le_rpow_mul_rpow`,
  `Matrix.opNorm_piLpCLM_real_le_rpow_mul_rpow_of_one_top_two_two`.
- `Matrix.dftHadamardMatrix`, `Matrix.dftMatrixOneBased`, `Matrix.isHadamard_dftHadamardMatrix`,
  `Matrix.isHadamard_dftMatrixOneBased`.
- `TauCeti.banachMazurDist_piLp_le_of_isHadamard`, `TauCeti.banachMazurDist_complex_piLp_le`.
- `TauCeti.ComplexBanachMazurL1LInfConjectureAt`, `TauCeti.ComplexBanachMazurL1LInfConjecture`,
  `TauCeti.ComplexBanachMazurLpLqConjectureAt`, `TauCeti.ComplexBanachMazurLpLqConjecture`,
  `TauCeti.ComplexBanachMazurLpLqConjectureAt.toL1LInf`,
  `TauCeti.complexBanachMazurL1LInfConjectureAt_one`,
  `TauCeti.complexBanachMazurLpLqConjectureAt_one`.

## References

* Tomasz Kobos, Marin Varivoda, *A Complex Analogue of Spencer's Six Standard Deviations Theorem
  and the Complex Banach-Mazur Distance*, arXiv:2602.12868 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Complex MeasureTheory NormedSpace Real Set
open scoped ENNReal Matrix NNReal

/-! ### Finite-dimensional `PiLp` duality and Banach–Mazur conjugate invariance -/

namespace PiLp

section Dual

variable (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι]

private noncomputable def piLpDualEquivNeTop (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : p ≠ ∞) :
    PiLp q (fun _ : ι ↦ 𝕜) ≃ₗᵢ[𝕜] StrongDual 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) :=
  let eP : lp (fun _ : ι ↦ 𝕜) p ≃ₗᵢ[𝕜] PiLp p (fun _ : ι ↦ 𝕜) :=
    lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜
  let eQ : lp (fun _ : ι ↦ 𝕜) q ≃ₗᵢ[𝕜] PiLp q (fun _ : ι ↦ 𝕜) :=
    lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜
  let precompIso :
      StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) p) ≃ₗᵢ[𝕜] StrongDual 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) :=
    { toFun := fun g ↦ g.comp eP.symm.toContinuousLinearEquiv.toContinuousLinearMap
      invFun := fun f ↦ f.comp eP.toContinuousLinearEquiv.toContinuousLinearMap
      map_add' := fun g₁ g₂ ↦ by ext y; simp
      map_smul' := fun c g ↦ by ext y; simp
      left_inv := fun g ↦ by ext y; simp
      right_inv := fun f ↦ by ext y; simp
      norm_map' := fun g ↦ by
        refine le_antisymm ?_ ?_
        · have hle : ‖(eP.symm.toContinuousLinearEquiv :
              PiLp p (fun _ : ι ↦ 𝕜) →L[𝕜] lp (fun _ : ι ↦ 𝕜) p)‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_of_le_one_right (norm_nonneg g) hle)
        · have hrew : g = (g.comp eP.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
              eP.toContinuousLinearEquiv.toContinuousLinearMap := by ext y; simp
          have hle : ‖(eP.toContinuousLinearEquiv :
              lp (fun _ : ι ↦ 𝕜) p →L[𝕜] PiLp p (fun _ : ι ↦ 𝕜))‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp
          conv_lhs => rw [hrew]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_of_le_one_right (norm_nonneg _) hle) }
  eQ.symm.trans ((lp.dualEquiv 𝕜 ι q p hp).trans precompIso)

private theorem piLpDualEquivNeTop_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : p ≠ ∞) (x : PiLp q (fun _ : ι ↦ 𝕜))
    (y : PiLp p (fun _ : ι ↦ 𝕜)) :
    piLpDualEquivNeTop 𝕜 ι p q hp x y = ∑ i : ι, x i * y i := by
  change lp.dualEquiv 𝕜 ι q p hp ((lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜).symm x)
      ((lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜).symm y) = ∑ i : ι, x i * y i
  rw [lp.dualEquiv_apply, tsum_fintype]
  rfl

private noncomputable def piLpDualEquivTop :
    PiLp 1 (fun _ : ι ↦ 𝕜) ≃ₗᵢ[𝕜] StrongDual 𝕜 (PiLp ∞ (fun _ : ι ↦ 𝕜)) :=
  let D1 : PiLp ∞ (fun _ : ι ↦ 𝕜) ≃ₗᵢ[𝕜] StrongDual 𝕜 (PiLp 1 (fun _ : ι ↦ 𝕜)) :=
    piLpDualEquivNeTop 𝕜 ι 1 ∞ ENNReal.one_ne_top
  have _ : FiniteDimensional 𝕜 (PiLp 1 (fun _ : ι ↦ 𝕜)) :=
    (PiLp.continuousLinearEquiv 1 𝕜 (fun _ : ι ↦ 𝕜)).symm.toLinearEquiv.finiteDimensional
  let J : PiLp 1 (fun _ : ι ↦ 𝕜) ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 (PiLp 1 (fun _ : ι ↦ 𝕜))) :=
    LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi 𝕜)
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  let precompD1 :
      StrongDual 𝕜 (StrongDual 𝕜 (PiLp 1 (fun _ : ι ↦ 𝕜))) ≃ₗᵢ[𝕜]
        StrongDual 𝕜 (PiLp ∞ (fun _ : ι ↦ 𝕜)) :=
    { toFun := fun Φ ↦ Φ.comp D1.toContinuousLinearEquiv.toContinuousLinearMap
      invFun := fun Ψ ↦ Ψ.comp D1.symm.toContinuousLinearEquiv.toContinuousLinearMap
      map_add' := fun Φ₁ Φ₂ ↦ by ext y; simp
      map_smul' := fun c Φ ↦ by ext y; simp
      left_inv := fun Φ ↦ by ext f; simp
      right_inv := fun Ψ ↦ by ext y; simp
      norm_map' := fun Φ ↦ by
        refine le_antisymm ?_ ?_
        · have hle : ‖(D1.toContinuousLinearEquiv :
              PiLp ∞ (fun _ : ι ↦ 𝕜) →L[𝕜] StrongDual 𝕜 (PiLp 1 (fun _ : ι ↦ 𝕜)))‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_of_le_one_right (norm_nonneg Φ) hle)
        · have hrew : Φ = (Φ.comp D1.toContinuousLinearEquiv.toContinuousLinearMap).comp
              D1.symm.toContinuousLinearEquiv.toContinuousLinearMap := by ext f; simp
          have hle : ‖(D1.symm.toContinuousLinearEquiv :
              StrongDual 𝕜 (PiLp 1 (fun _ : ι ↦ 𝕜)) →L[𝕜] PiLp ∞ (fun _ : ι ↦ 𝕜))‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by simp
          conv_lhs => rw [hrew]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_of_le_one_right (norm_nonneg _) hle) }
  J.trans precompD1

private theorem piLpDualEquivTop_apply (x : PiLp 1 (fun _ : ι ↦ 𝕜))
    (y : PiLp ∞ (fun _ : ι ↦ 𝕜)) :
    piLpDualEquivTop 𝕜 ι x y = ∑ i : ι, x i * y i := by
  change (piLpDualEquivNeTop 𝕜 ι 1 ∞ ENNReal.one_ne_top y) x = ∑ i : ι, x i * y i
  rw [piLpDualEquivNeTop_apply]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private theorem piLpDual_left_inv (p : ℝ≥0∞)
    (f : StrongDual 𝕜 (PiLp p (fun _ : ι ↦ 𝕜))) (y : PiLp p (fun _ : ι ↦ 𝕜)) :
    (∑ i : ι, (let _ := Classical.decEq ι; f (PiLp.single p i 1)) * y i) = f y := by
  classical
  have hy : y = ∑ i : ι, y i • (PiLp.single p i (1 : 𝕜) : PiLp p (fun _ : ι ↦ 𝕜)) := by
    ext j
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi.symm]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  conv_rhs => rw [hy]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private theorem piLpDual_right_inv (p q : ℝ≥0∞)
    (x : PiLp q (fun _ : ι ↦ 𝕜)) :
    WithLp.toLp q (fun i ↦ let _ := Classical.decEq ι
      ∑ j : ι, x j * (PiLp.single p i (1 : 𝕜) : PiLp p (fun _ : ι ↦ 𝕜)) j) = x := by
  classical
  ext i
  rw [PiLp.toLp_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private theorem piLpDual_norm_map (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (f : StrongDual 𝕜 (PiLp p (fun _ : ι ↦ 𝕜))) :
    ‖WithLp.toLp q (fun i ↦ let _ := Classical.decEq ι; f (PiLp.single p i 1))‖ = ‖f‖ := by
  classical
  let x : PiLp q (fun _ : ι ↦ 𝕜) :=
    WithLp.toLp q fun i ↦ let _ := Classical.decEq ι; f (PiLp.single p i 1)
  have hnorm_of_equiv (D : PiLp q (fun _ : ι ↦ 𝕜) ≃ₗᵢ[𝕜] StrongDual 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)))
      (hD : ∀ u y, D u y = ∑ i : ι, u i * y i) : ‖x‖ = ‖f‖ := by
    have hDx : D x = f := by
      ext y
      rw [hD x y]
      exact piLpDual_left_inv 𝕜 ι p f y
    rw [← hDx, D.norm_map]
  by_cases hp : p = ∞
  · subst hp
    have hq : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).mp rfl
    subst hq
    exact hnorm_of_equiv (piLpDualEquivTop 𝕜 ι) (piLpDualEquivTop_apply 𝕜 ι)
  · exact hnorm_of_equiv (piLpDualEquivNeTop 𝕜 ι p q hp) (piLpDualEquivNeTop_apply 𝕜 ι p q hp)

/-- **Isometric duality for finite-dimensional `PiLp` spaces.** For every `[RCLike 𝕜]`,
`[Fintype ι]`, and Hölder conjugate exponents `1 ≤ p, q ≤ ∞` (including `p = ∞, q = 1`), the
continuous dual `StrongDual 𝕜 (PiLp p (fun _ : ι ↦ 𝕜))` is linearly isometrically equivalent to
`PiLp q (fun _ : ι ↦ 𝕜)`. Its inverse sends `x` to the functional `y ↦ ∑ i, x i * y i`. -/
noncomputable def strongDualEquiv (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] :
    StrongDual 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) ≃ₗᵢ[𝕜] PiLp q (fun _ : ι ↦ 𝕜) where
  toFun f := WithLp.toLp q fun i ↦ let _ := Classical.decEq ι; f (PiLp.single p i 1)
  invFun x :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y ↦ ∑ i : ι, x i * y i
        map_add' := fun y z ↦ by
          simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c y ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring }
  map_add' f g := by ext i; simp
  map_smul' c f := by ext i; simp
  left_inv f := by
    ext y
    exact piLpDual_left_inv 𝕜 ι p f y
  right_inv x := by exact piLpDual_right_inv 𝕜 ι p q x
  norm_map' f := by exact piLpDual_norm_map 𝕜 ι p q f

variable {𝕜 ι}

/-- Action of the inverse of `PiLp.strongDualEquiv` via the scalar coordinate pairing. -/
@[simp, grind =]
theorem strongDualEquiv_symm_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (x : PiLp q (fun _ : ι ↦ 𝕜)) (y : PiLp p (fun _ : ι ↦ 𝕜)) :
    (strongDualEquiv 𝕜 ι p q).symm x y = ∑ i : ι, x i * y i :=
  rfl

/-- Coordinatewise action of `PiLp.strongDualEquiv`: the `i`-th coordinate of the `PiLp q`
representative of `f` is `f (PiLp.single p i 1)`. -/
@[simp, grind =]
theorem strongDualEquiv_apply [DecidableEq ι] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (f : StrongDual 𝕜 (PiLp p (fun _ : ι ↦ 𝕜))) (i : ι) :
    strongDualEquiv 𝕜 ι p q f i = f (PiLp.single p i 1) := by
  have hf : (strongDualEquiv 𝕜 ι p q).symm (strongDualEquiv 𝕜 ι p q f) = f :=
    (strongDualEquiv 𝕜 ι p q).symm_apply_apply f
  have hval := congrArg (fun g : StrongDual 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) ↦
    g (PiLp.single p i 1)) hf
  rw [strongDualEquiv_symm_apply] at hval
  calc strongDualEquiv 𝕜 ι p q f i
      = ∑ j : ι, strongDualEquiv 𝕜 ι p q f j *
          (PiLp.single p i (1 : 𝕜) : PiLp p (fun _ : ι ↦ 𝕜)) j := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [hj]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
    _ = f (PiLp.single p i 1) := hval

end Dual

end PiLp

namespace TauCeti

/-- **Hölder-conjugate invariance of finite `PiLp` Banach–Mazur distances.** Over `𝕜 ∈ {ℝ, ℂ}`,
for any finite index type `ι` and Hölder conjugate pairs `(p, p')` and `(q, q')`,
`d_BM(ℓ_p(ι, 𝕜), ℓ_q(ι, 𝕜)) = d_BM(ℓ_{p'}(ι, 𝕜), ℓ_{q'}(ι, 𝕜))`. -/
theorem banachMazurDist_piLp_conj (𝕜 : Type*) {ι : Type*} [RCLike 𝕜] [Fintype ι]
    (p p' q q' : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q'] :
    banachMazurDist 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) (PiLp q (fun _ : ι ↦ 𝕜)) =
      banachMazurDist 𝕜 (PiLp p' (fun _ : ι ↦ 𝕜)) (PiLp q' (fun _ : ι ↦ 𝕜)) := by
  have hfinP : FiniteDimensional 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) :=
    (PiLp.continuousLinearEquiv p 𝕜 (fun _ : ι ↦ 𝕜)).symm.toLinearEquiv.finiteDimensional
  have hfinQ : FiniteDimensional 𝕜 (PiLp q (fun _ : ι ↦ 𝕜)) :=
    (PiLp.continuousLinearEquiv q 𝕜 (fun _ : ι ↦ 𝕜)).symm.toLinearEquiv.finiteDimensional
  rw [← banachMazurDist_strongDual_eq (𝕜 := 𝕜),
    (PiLp.strongDualEquiv 𝕜 ι p p').banachMazurDist_congr_left,
    (PiLp.strongDualEquiv 𝕜 ι q q').banachMazurDist_congr_right]

end TauCeti

/-! ### Matrix operators on `PiLp`, endpoint bounds, and finite Riesz–Thorin interpolation -/

namespace Matrix

section PiLpCLM

variable (𝕜 : Type*) [RCLike 𝕜] {m n : Type*} [Fintype n]

/-- A matrix `A : Matrix m n 𝕜` viewed as a continuous linear map
`PiLp p (fun _ : n ↦ 𝕜) →L[𝕜] PiLp q (fun _ : m ↦ 𝕜)` sending `x ↦ WithLp.toLp q (A *ᵥ x)`. -/
noncomputable def piLpCLM (p q : ℝ≥0∞) (A : Matrix m n 𝕜) :
    PiLp p (fun _ : n ↦ 𝕜) →L[𝕜] PiLp q (fun _ : m ↦ 𝕜) where
  toFun x := WithLp.toLp q (A *ᵥ WithLp.ofLp x)
  map_add' x y := by ext i; simp [Matrix.mulVec_add]
  map_smul' c x := by ext i; simp [Matrix.mulVec_smul]
  cont := by
    refine (PiLp.continuous_toLp q _).comp (continuous_pi fun i ↦ ?_)
    simp only [Matrix.mulVec, dotProduct]
    fun_prop

variable {𝕜}

/-- Definitional formula for `Matrix.piLpCLM`. -/
theorem piLpCLM_def (p q : ℝ≥0∞) (A : Matrix m n 𝕜) (x : PiLp p (fun _ : n ↦ 𝕜)) :
    piLpCLM 𝕜 p q A x = WithLp.toLp q (A *ᵥ WithLp.ofLp x) :=
  rfl

/-- Coordinatewise evaluation of `Matrix.piLpCLM`. -/
@[simp, grind =]
theorem piLpCLM_apply (p q : ℝ≥0∞) (A : Matrix m n 𝕜) (x : PiLp p (fun _ : n ↦ 𝕜)) (i : m) :
    piLpCLM 𝕜 p q A x i = ∑ j : n, A i j * x j :=
  rfl

/-- Composition of `Matrix.piLpCLM` corresponds to matrix multiplication. -/
theorem piLpCLM_comp {l : Type*} [Fintype m] (p q r : ℝ≥0∞) (A : Matrix l m 𝕜)
    (B : Matrix m n 𝕜) :
    (piLpCLM 𝕜 q r A).comp (piLpCLM 𝕜 p q B) = piLpCLM 𝕜 p r (A * B) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, piLpCLM_apply, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The identity matrix acts as the identity continuous linear map on `PiLp p`. -/
@[simp]
theorem piLpCLM_one [DecidableEq n] (p : ℝ≥0∞) :
    piLpCLM 𝕜 p p (1 : Matrix n n 𝕜) = ContinuousLinearMap.id 𝕜 (PiLp p (fun _ : n ↦ 𝕜)) := by
  ext x i
  simp [Matrix.one_apply]

variable (𝕜) in
/-- Continuous linear equivalence between `PiLp p` and `PiLp q` induced by a mutually inverse
matrix pair `A * B = 1` and `B * A = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def piLpCLE_of_mul_eq_one [Fintype m] [DecidableEq m] [DecidableEq n]
    (p q : ℝ≥0∞) (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) (hAB : A * B = 1) (hBA : B * A = 1) :
    PiLp p (fun _ : n ↦ 𝕜) ≃L[𝕜] PiLp q (fun _ : m ↦ 𝕜) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (piLpCLM 𝕜 p q A) (piLpCLM 𝕜 q p B)
    (by rw [piLpCLM_comp, hAB, piLpCLM_one])
    (by rw [piLpCLM_comp, hBA, piLpCLM_one])

/-- Coercing `Matrix.piLpCLE_of_mul_eq_one` to a continuous linear map yields `Matrix.piLpCLM`. -/
@[simp]
theorem coe_piLpCLE_of_mul_eq_one [Fintype m] [DecidableEq m] [DecidableEq n] (p q : ℝ≥0∞)
    (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) (hAB : A * B = 1) (hBA : B * A = 1) :
    ((piLpCLE_of_mul_eq_one 𝕜 p q A B hAB hBA :
        PiLp p (fun _ : n ↦ 𝕜) ≃L[𝕜] PiLp q (fun _ : m ↦ 𝕜)) :
      PiLp p (fun _ : n ↦ 𝕜) →L[𝕜] PiLp q (fun _ : m ↦ 𝕜)) = piLpCLM 𝕜 p q A :=
  rfl

/-- Coordinatewise action of `Matrix.piLpCLE_of_mul_eq_one`. -/
@[simp, grind =]
theorem piLpCLE_of_mul_eq_one_apply [Fintype m] [DecidableEq m] [DecidableEq n] (p q : ℝ≥0∞)
    (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) (hAB : A * B = 1) (hBA : B * A = 1)
    (x : PiLp p (fun _ : n ↦ 𝕜)) (i : m) :
    piLpCLE_of_mul_eq_one 𝕜 p q A B hAB hBA x i = ∑ j : n, A i j * x j :=
  rfl

/-- The inverse of `Matrix.piLpCLE_of_mul_eq_one` swaps the matrices `A` and `B`. -/
@[simp, grind =]
theorem piLpCLE_of_mul_eq_one_symm [Fintype m] [DecidableEq m] [DecidableEq n] (p q : ℝ≥0∞)
    (A : Matrix m n 𝕜) (B : Matrix n m 𝕜) (hAB : A * B = 1) (hBA : B * A = 1) :
    (piLpCLE_of_mul_eq_one 𝕜 p q A B hAB hBA).symm =
      piLpCLE_of_mul_eq_one 𝕜 q p B A hBA hAB :=
  rfl

/-- **Endpoint `ℓ¹ → ℓ^∞` matrix operator-norm bound.** If every entry of `A` satisfies
`‖A i j‖ ≤ C` with `0 ≤ C`, then `‖Matrix.piLpCLM 𝕜 1 ∞ A‖ ≤ C`. -/
theorem opNorm_piLpCLM_one_top_le [Fintype m] (A : Matrix m n 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ i j, ‖A i j‖ ≤ C) :
    ‖piLpCLM 𝕜 1 ∞ A‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  rw [PiLp.norm_eq_ciSup]
  refine Real.iSup_le (fun i ↦ ?_) (mul_nonneg hC (norm_nonneg x))
  calc ‖piLpCLM 𝕜 1 ∞ A x i‖
      = ‖∑ j : n, A i j * x j‖ := by rw [piLpCLM_apply]
    _ ≤ ∑ j : n, ‖A i j * x j‖ := norm_sum_le _ _
    _ = ∑ j : n, ‖A i j‖ * ‖x j‖ := by simp only [norm_mul]
    _ ≤ ∑ j : n, C * ‖x j‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _)
    _ = C * ∑ j : n, ‖x j‖ := (Finset.mul_sum _ _ _).symm
    _ = C * ‖x‖ := by rw [PiLp.norm_eq_of_L1]

/-- **Euclidean `ℓ² → ℓ²` operator-norm bound for scaled isometries.** If `Aᴴ * A = c • 1` with
`0 ≤ c`, then `‖Matrix.piLpCLM 𝕜 2 2 A‖ ≤ √c`. -/
theorem opNorm_piLpCLM_two_two_of_conjTranspose_mul [Fintype m] [DecidableEq n]
    (A : Matrix m n 𝕜) {c : ℝ} (hc : 0 ≤ c) (hA : Aᴴ * A = c • (1 : Matrix n n 𝕜)) :
    ‖piLpCLM 𝕜 2 2 A‖ ≤ √c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg c) fun x ↦ ?_
  have hsq : ‖piLpCLM 𝕜 2 2 A x‖ ^ 2 ≤ (√c * ‖x‖) ^ 2 := by
    have hdot : star (A *ᵥ WithLp.ofLp x) ⬝ᵥ (A *ᵥ WithLp.ofLp x) =
        star (WithLp.ofLp x) ⬝ᵥ ((Aᴴ * A) *ᵥ WithLp.ofLp x) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have hre_lhs : RCLike.re (star (A *ᵥ WithLp.ofLp x) ⬝ᵥ (A *ᵥ WithLp.ofLp x)) =
        ‖piLpCLM 𝕜 2 2 A x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      rfl
    have hre_rhs : RCLike.re (star (WithLp.ofLp x) ⬝ᵥ ((Aᴴ * A) *ᵥ WithLp.ofLp x)) =
        c * ‖x‖ ^ 2 := by
      rw [hA, Matrix.smul_mulVec, Matrix.one_mulVec, PiLp.norm_sq_eq_of_L2]
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, RCLike.real_smul_eq_coe_mul,
        RCLike.star_def, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm, RCLike.conj_mul, RCLike.re_ofReal_mul, ← RCLike.ofReal_pow,
        RCLike.ofReal_re]
    have heq := congrArg RCLike.re hdot
    rw [hre_lhs, hre_rhs] at heq
    rw [heq, mul_pow, Real.sq_sqrt hc]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

end PiLpCLM

end Matrix

namespace PiLp

/-- On a finite type with measurable singletons, the `Measure.count` `Lᵖ` seminorm of `x : ι → E`
equals the extended norm `‖WithLp.toLp p x‖ₑ` for every `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_count_eq_enorm_toLp {ι E : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [NormedAddCommGroup E] (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : ι → E) :
    eLpNorm x p Measure.count = ‖WithLp.toLp p x‖ₑ := by
  let g : lp (fun _ : ι ↦ E) p := ⟨x, Memℓp.all x⟩
  have hg : eLpNorm (⇑g) p Measure.count = ‖g‖ₑ := lp.eLpNorm_count g
  have hnorm : ‖Equiv.lpPiLp g‖ = ‖g‖ := equiv_lpPiLp_norm g
  have htoLp : Equiv.lpPiLp g = WithLp.toLp p x := rfl
  rw [htoLp] at hnorm
  change eLpNorm (⇑g) p Measure.count = _
  rw [hg, ← ofReal_norm, ← ofReal_norm, hnorm]

private theorem norm_toLp_map_eq {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedAddCommGroup F] (r : ℝ≥0∞) [Fact (1 ≤ r)] (u : PiLp r (fun _ : ι ↦ E))
    {g : E → F} (hg : ∀ a, ‖g a‖ = ‖a‖) :
    ‖WithLp.toLp r fun i ↦ g (u i)‖ = ‖u‖ := by
  rcases eq_or_ne r ∞ with rfl | hr
  · simp [PiLp.norm_eq_ciSup, hg]
  · have hr0 : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hr
    simp [PiLp.norm_eq_sum hr0, hg]

end PiLp

namespace Matrix

section RieszThorin

/-- **Complex Riesz–Thorin interpolation for matrices.** Let `A : Matrix m n ℂ`,
`1 ≤ p₀, p₁, q₀, q₁`, `θ ∈ (0, 1)`, and let `(p, q)` satisfy `1 / p = (1 - θ) / p₀ + θ / p₁`
and `1 / q = (1 - θ) / q₀ + θ / q₁`. If `‖piLpCLM ℂ p₀ q₀ A‖ ≤ M₀` and
`‖piLpCLM ℂ p₁ q₁ A‖ ≤ M₁` with `0 ≤ M₀, M₁`, then `‖piLpCLM ℂ p q A‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ`. -/
theorem opNorm_piLpCLM_le_rpow_mul_rpow {m n : Type*} [Fintype m] [Fintype n]
    {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)]
    [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q)] {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (A : Matrix m n ℂ) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ‖piLpCLM ℂ p₀ q₀ A‖ ≤ M₀) (h₁ : ‖piLpCLM ℂ p₁ q₁ A‖ ≤ M₁) :
    ‖piLpCLM ℂ p q A‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ := by
  let _ : MeasurableSpace n := ⊤
  have _ : MeasurableSingletonClass n := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace m := ⊤
  have _ : MeasurableSingletonClass m := ⟨fun _ ↦ trivial⟩
  let T : SimpleFunc n ℂ →ₗ[ℂ] (m →ₘ[Measure.count] ℂ) :=
    { toFun := fun f ↦ AEEqFun.mk (A *ᵥ ⇑f) (measurable_of_countable _).aestronglyMeasurable
      map_add' := fun f g ↦ by
        refine AEEqFun.ext ?_
        filter_upwards [AEEqFun.coeFn_mk (A *ᵥ ⇑(f + g)) _,
          AEEqFun.coeFn_add (AEEqFun.mk (A *ᵥ ⇑f) _) (AEEqFun.mk (A *ᵥ ⇑g) _),
          AEEqFun.coeFn_mk (A *ᵥ ⇑f) _, AEEqFun.coeFn_mk (A *ᵥ ⇑g) _] with i hi hadd hf hg
        rw [hi, hadd, Pi.add_apply, hf, hg]
        change (A *ᵥ (⇑f + ⇑g)) i = (A *ᵥ ⇑f) i + (A *ᵥ ⇑g) i
        rw [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun c f ↦ by
        refine AEEqFun.ext ?_
        filter_upwards [AEEqFun.coeFn_mk (A *ᵥ ⇑(c • f)) _,
          AEEqFun.coeFn_smul c (AEEqFun.mk (A *ᵥ ⇑f) _),
          AEEqFun.coeFn_mk (A *ᵥ ⇑f) _] with i hi hsmul hf
        simp only [RingHom.id_apply] at hsmul ⊢
        rw [hi, hsmul, Pi.smul_apply, hf]
        change (A *ᵥ (c • ⇑f)) i = c • (A *ᵥ ⇑f) i
        rw [Matrix.mulVec_smul, Pi.smul_apply] }
  have hTf (f : SimpleFunc n ℂ) : (T f : m → ℂ) =ᵐ[Measure.count] A *ᵥ ⇑f :=
    AEEqFun.coeFn_mk (A *ᵥ ⇑f) (measurable_of_countable _).aestronglyMeasurable
  let M₀nn : ℝ≥0 := ⟨M₀, hM₀⟩
  let M₁nn : ℝ≥0 := ⟨M₁, hM₁⟩
  have hbound : ∀ (r s : ℝ≥0∞) [Fact (1 ≤ r)] [Fact (1 ≤ s)] (M : ℝ≥0),
      ‖piLpCLM ℂ r s A‖ ≤ (M : ℝ) →
        ∀ f : SimpleFunc n ℂ,
          eLpNorm (T f) s Measure.count ≤ (M : ℝ≥0∞) * eLpNorm f r Measure.count :=
    fun r s _ _ M hM f ↦ by
      rw [eLpNorm_congr_ae (hTf f),
        PiLp.eLpNorm_count_eq_enorm_toLp s, PiLp.eLpNorm_count_eq_enorm_toLp r,
        ← piLpCLM_def r s A (WithLp.toLp r ⇑f)]
      rw [← ofReal_norm, ← ofReal_norm]
      calc ENNReal.ofReal ‖piLpCLM ℂ r s A (WithLp.toLp r ⇑f)‖
          ≤ ENNReal.ofReal (‖piLpCLM ℂ r s A‖ * ‖WithLp.toLp r ⇑f‖) :=
            ENNReal.ofReal_le_ofReal ((piLpCLM ℂ r s A).le_opNorm _)
        _ ≤ ENNReal.ofReal ((M : ℝ) * ‖WithLp.toLp r ⇑f‖) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
        _ = ENNReal.ofReal (M : ℝ) * ENNReal.ofReal ‖WithLp.toLp r ⇑f‖ :=
            ENNReal.ofReal_mul M.val_nonneg
        _ = (M : ℝ≥0∞) * ENNReal.ofReal ‖WithLp.toLp r ⇑f‖ := by rw [ENNReal.ofReal_coe_nnreal]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let fx : SimpleFunc n ℂ :=
    { toFun := WithLp.ofLp x
      measurableSet_fiber' := fun _ ↦ trivial
      finite_range' := Set.toFinite _ }
  have hinterp := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm (μ := Measure.count)
    (ν := Measure.count) (T := T) (Fact.out : 1 ≤ q₀) (Fact.out : 1 ≤ q₁) hθ hp hq
    (hbound p₀ q₀ M₀nn h₀) (hbound p₁ q₁ M₁nn h₁) fx
  rw [eLpNorm_congr_ae (hTf fx),
    PiLp.eLpNorm_count_eq_enorm_toLp q, PiLp.eLpNorm_count_eq_enorm_toLp p] at hinterp
  have hfx_eq : WithLp.toLp p ⇑fx = x := rfl
  have hTfx_eq : WithLp.toLp q (A *ᵥ ⇑fx) = piLpCLM ℂ p q A x := rfl
  rw [hfx_eq, hTfx_eq, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity)] at hinterp
  have hrpow : ((M₀nn ^ (1 - θ) * M₁nn ^ θ : ℝ≥0) : ℝ) = M₀ ^ (1 - θ) * M₁ ^ θ := by
    rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow]
    rfl
  rw [hrpow] at hinterp
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hinterp

/-- **Real `(1, ∞)`-to-`(2, 2)` Riesz–Thorin matrix interpolation via complexification.** If
`A : Matrix m n ℝ` satisfies `‖piLpCLM ℝ 1 ∞ A‖ ≤ M₀` and `‖piLpCLM ℝ 2 2 A‖ ≤ M₁` with
`0 ≤ M₀, M₁`, then for every `θ ∈ (0, 1)` and `(p, q)` interpolating `(1, ∞)` and `(2, 2)`,
`‖piLpCLM ℝ p q A‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ`. -/
theorem opNorm_piLpCLM_real_le_rpow_mul_rpow_of_one_top_two_two {m n : Type*} [Fintype m]
    [Fintype n] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * (∞ : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹)
    (A : Matrix m n ℝ) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ‖piLpCLM ℝ 1 ∞ A‖ ≤ M₀) (h₁ : ‖piLpCLM ℝ 2 2 A‖ ≤ M₁) :
    ‖piLpCLM ℝ p q A‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ := by
  classical
  let Aℂ : Matrix m n ℂ := A.map Complex.ofReal
  have h0ℂ : ‖piLpCLM ℂ 1 ∞ Aℂ‖ ≤ M₀ := by
    refine opNorm_piLpCLM_one_top_le Aℂ hM₀ fun i j ↦ ?_
    have he : ‖(PiLp.single 1 j (1 : ℝ) : PiLp 1 (fun _ : n ↦ ℝ))‖ = 1 := by simp
    have hpt := (piLpCLM ℝ 1 ∞ A).le_opNorm (PiLp.single 1 j (1 : ℝ))
    rw [he, mul_one] at hpt
    have hcoord : ‖A i j‖ ≤ ‖piLpCLM ℝ 1 ∞ A (PiLp.single 1 j (1 : ℝ))‖ := by
      have hval : piLpCLM ℝ 1 ∞ A (PiLp.single 1 j (1 : ℝ)) i = A i j := by
        simp [piLpCLM_apply]
      rw [← hval]
      exact PiLp.norm_apply_le _ i
    simpa [Aℂ] using (hcoord.trans hpt).trans h₀
  have h1ℂ : ‖piLpCLM ℂ 2 2 Aℂ‖ ≤ M₁ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM₁ fun z ↦ ?_
    let xre : PiLp 2 (fun _ : n ↦ ℝ) := WithLp.toLp 2 fun j ↦ (z j).re
    let xim : PiLp 2 (fun _ : n ↦ ℝ) := WithLp.toLp 2 fun j ↦ (z j).im
    have hnorm_z : ‖z‖ ^ 2 = ‖xre‖ ^ 2 + ‖xim‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [xre, xim, sq]
    have hnorm_Az : ‖piLpCLM ℂ 2 2 Aℂ z‖ ^ 2 =
        ‖piLpCLM ℝ 2 2 A xre‖ ^ 2 + ‖piLpCLM ℝ 2 2 A xim‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hre : (piLpCLM ℂ 2 2 Aℂ z i).re = piLpCLM ℝ 2 2 A xre i := by
        simp [Aℂ, xre, piLpCLM_apply]
      have him : (piLpCLM ℂ 2 2 Aℂ z i).im = piLpCLM ℝ 2 2 A xim i := by
        simp [Aℂ, xim, piLpCLM_apply]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      simp [sq]
    have hsq : ‖piLpCLM ℂ 2 2 Aℂ z‖ ^ 2 ≤ (M₁ * ‖z‖) ^ 2 := by
      have hx1 : ‖piLpCLM ℝ 2 2 A xre‖ ≤ M₁ * ‖xre‖ :=
        ((piLpCLM ℝ 2 2 A).le_opNorm xre).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
      have hx2 : ‖piLpCLM ℝ 2 2 A xim‖ ≤ M₁ * ‖xim‖ :=
        ((piLpCLM ℝ 2 2 A).le_opNorm xim).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
      calc ‖piLpCLM ℂ 2 2 Aℂ z‖ ^ 2
          = ‖piLpCLM ℝ 2 2 A xre‖ ^ 2 + ‖piLpCLM ℝ 2 2 A xim‖ ^ 2 := hnorm_Az
        _ ≤ (M₁ * ‖xre‖) ^ 2 + (M₁ * ‖xim‖) ^ 2 := by gcongr
        _ = M₁ ^ 2 * (‖xre‖ ^ 2 + ‖xim‖ ^ 2) := by ring
        _ = (M₁ * ‖z‖) ^ 2 := by rw [← hnorm_z]; ring
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hinterp := opNorm_piLpCLM_le_rpow_mul_rpow hθ hp hq Aℂ hM₀ hM₁ h0ℂ h1ℂ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let xℂ : PiLp p (fun _ : n ↦ ℂ) := WithLp.toLp p fun j ↦ (x j : ℂ)
  have hx_norm : ‖xℂ‖ = ‖x‖ := PiLp.norm_toLp_map_eq p x Complex.norm_real
  have hAx_eq : piLpCLM ℂ p q Aℂ xℂ =
      WithLp.toLp q fun i ↦ ((piLpCLM ℝ p q A x i : ℝ) : ℂ) := by
    ext i
    simp [Aℂ, xℂ, piLpCLM_apply]
  have hAx_norm : ‖piLpCLM ℝ p q A x‖ = ‖piLpCLM ℂ p q Aℂ xℂ‖ := by
    rw [hAx_eq, PiLp.norm_toLp_map_eq q _ Complex.norm_real]
  calc ‖piLpCLM ℝ p q A x‖
      = ‖piLpCLM ℂ p q Aℂ xℂ‖ := hAx_norm
    _ ≤ ‖piLpCLM ℂ p q Aℂ‖ * ‖xℂ‖ := (piLpCLM ℂ p q Aℂ).le_opNorm xℂ
    _ ≤ (M₀ ^ (1 - θ) * M₁ ^ θ) * ‖x‖ := by rw [hx_norm]; gcongr

end RieszThorin

end Matrix

/-! ### Complex DFT Hadamard matrices -/

namespace Matrix

section DFTHadamard

/-- The unnormalized `n × n` complex DFT Hadamard matrix with `(j, k)`-entry
`exp (2 * π * I * (j.1 * k.1 : ℂ) / n)`. -/
noncomputable def dftHadamardMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k : Fin n ↦
    Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (k.val : ℂ)) / (n : ℂ))

/-- Definitional formula for `Matrix.dftHadamardMatrix`. -/
theorem dftHadamardMatrix_def (n : ℕ) :
    dftHadamardMatrix n = Matrix.of fun j k : Fin n ↦
      Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (k.val : ℂ)) / (n : ℂ)) :=
  rfl

/-- Entrywise evaluation of `Matrix.dftHadamardMatrix`. -/
@[simp, grind =]
theorem dftHadamardMatrix_apply (n : ℕ) (j k : Fin n) :
    dftHadamardMatrix n j k =
      Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (k.val : ℂ)) / (n : ℂ)) :=
  rfl

/-- The 1-based `n × n` complex DFT Hadamard matrix with `(j, k)`-entry
`exp (2 * π * I * (((j.1 + 1 : ℕ) : ℂ) * ((k.1 + 1 : ℕ) : ℂ)) / n)`. -/
noncomputable def dftMatrixOneBased (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k : Fin n ↦
    Complex.exp (2 * Real.pi * Complex.I * (((j.val + 1 : ℕ) : ℂ) * ((k.val +
        1 : ℕ) : ℂ)) / (n : ℂ))

/-- Definitional formula for `Matrix.dftMatrixOneBased`. -/
theorem dftMatrixOneBased_def (n : ℕ) :
    dftMatrixOneBased n = Matrix.of fun j k : Fin n ↦
      Complex.exp
        (2 * Real.pi * Complex.I * (((j.val + 1 : ℕ) : ℂ) * ((k.val + 1 : ℕ) : ℂ)) / (n : ℂ)) :=
  rfl

/-- Entrywise evaluation of `Matrix.dftMatrixOneBased`. -/
@[simp, grind =]
theorem dftMatrixOneBased_apply (n : ℕ) (j k : Fin n) :
    dftMatrixOneBased n j k =
      Complex.exp
        (2 * Real.pi * Complex.I * (((j.val + 1 : ℕ) : ℂ) * ((k.val + 1 : ℕ) : ℂ)) / (n : ℂ)) :=
  rfl

private lemma exp_two_pi_I_mul_mem_unitary (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) ∈ unitary ℂ := by
  rw [Unitary.mem_iff]
  have hstar : star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp ((-(θ : ℂ)) * Complex.I) := by
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp
  constructor
  · rw [hstar, ← Complex.exp_add]
    simp
  · rw [hstar, ← Complex.exp_add]
    simp

private lemma sum_exp_fin_eq_ite {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    ∑ r : Fin n, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (n : ℂ)) =
      if (n : ℤ) ∣ k then (n : ℂ) else 0 := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hk
  · obtain ⟨m, rfl⟩ := hk
    have h1 (r : Fin n) :
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (m : ℂ)) * (r : ℂ) / (n : ℂ)) = 1 := by
      rw [show 2 * Real.pi * Complex.I * ((n : ℂ) * (m : ℂ)) * (r : ℂ) / (n : ℂ) =
          ((m * (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast
        field_simp [hn_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I _
    simp [h1]
  · set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))
    have hz_pow (r : ℕ) :
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (n : ℂ)) = z ^ r := by
      rw [← Complex.exp_natCast_mul]
      congr 1
      ring
    have hz_ne_one : z ≠ 1 := fun hz1 ↦ by
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hkm : (k : ℂ) / (n : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI <| by linear_combination hm
      exact hk ⟨m, by exact_mod_cast (show (k : ℂ) = (n : ℂ) * (m : ℂ) by
        rw [← hkm]
        field_simp [hn_ne])⟩
    have hzN : z ^ n = 1 := by
      rw [← hz_pow n, show 2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (n : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hn_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [show ∑ r : Fin n, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (n : ℂ)) =
        ∑ r ∈ Finset.range n, z ^ r by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun r _ ↦ hz_pow r.val, geom_sum_eq hz_ne_one, hzN, sub_self,
      zero_div]

/-- For every `1 ≤ n`, `Matrix.dftHadamardMatrix n` is a complex Hadamard matrix. -/
theorem isHadamard_dftHadamardMatrix (n : ℕ) (hn : 1 ≤ n) :
    (dftHadamardMatrix n).IsHadamard := by
  have hmul : dftHadamardMatrix n * (dftHadamardMatrix n)ᴴ =
      (Fintype.card (Fin n) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin]
    have hterm (r : Fin n) :
        dftHadamardMatrix n i r * (dftHadamardMatrix n)ᴴ r j =
          Complex.exp (2 * Real.pi * Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) *
            (r : ℂ) / (n : ℂ)) := by
      simp only [Matrix.conjTranspose_apply, dftHadamardMatrix_apply, RCLike.star_def,
        ← Complex.exp_conj]
      rw [show starRingEnd ℂ (2 * Real.pi * Complex.I * ((j.val : ℂ) * (r.val : ℂ)) / (n : ℂ)) =
          -2 * Real.pi * Complex.I * ((j.val : ℂ) * (r.val : ℂ)) / (n : ℂ) by
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          Complex.conj_natCast]
        ring, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hterm, sum_exp_fin_eq_ite hn]
    have hdvd : (n : ℤ) ∣ ((i : ℤ) - (j : ℤ)) ↔ i = j :=
      ⟨fun ⟨m, hm⟩ ↦ Fin.ext <| by
        have hm0 : m = 0 := by nlinarith [Int.ofNat_lt.mpr i.isLt, Int.ofNat_lt.mpr j.isLt]
        rw [hm0, mul_zero] at hm
        omega, fun h ↦ by subst h; simp⟩
    by_cases hij : i = j <;> simp [hdvd, hij]
  have hsymm : (dftHadamardMatrix n)ᵀ = dftHadamardMatrix n := by
    ext j k
    simp [mul_comm]
  refine ⟨fun j k ↦ ?_, hmul, ?_⟩
  · rw [dftHadamardMatrix_apply,
      show 2 * Real.pi * Complex.I * ((j.val : ℂ) * (k.val : ℂ)) / (n : ℂ) =
        ((2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast
      ring]
    exact exp_two_pi_I_mul_mem_unitary _
  · ext i j
    have h := (congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M j i) hmul).trans
      (by simp [Matrix.one_apply, eq_comm] :
        ((Fintype.card (Fin n) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) j i =
          ((Fintype.card (Fin n) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) i j)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hsymm, mul_comm] using h

/-- For every `1 ≤ n`, `Matrix.dftMatrixOneBased n` is a complex Hadamard matrix. -/
theorem isHadamard_dftMatrixOneBased (n : ℕ) (hn : 1 ≤ n) :
    (dftMatrixOneBased n).IsHadamard := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : dftMatrixOneBased n = (dftHadamardMatrix n).submatrix (finRotate n) (finRotate n) := by
    ext j k
    rw [dftMatrixOneBased_apply, Matrix.submatrix_apply, dftHadamardMatrix_apply]
    obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hrot (x : Fin n) : ((finRotate n x).val : ℤ) ≡ ((x.val + 1 : ℕ) : ℤ) [ZMOD n] := by
      subst hm₀
      rw [coe_finRotate]
      split_ifs with hx
      · subst hx
        rw [Fin.val_last]
        have hval : (m₀ + 1 : ℕ) = m₀ + 1 := rfl
        change (0 : ℤ) ≡ ((m₀ + 1 : ℕ) : ℤ) [ZMOD (m₀ + 1 : ℕ)]
        exact (Int.modEq_zero_iff_dvd.2 ⟨1, by ring⟩).symm
      · rfl
    have hmul :
        ((finRotate n j).val : ℤ) * ((finRotate n k).val : ℤ) ≡
          ((j.val + 1 : ℕ) : ℤ) * ((k.val + 1 : ℕ) : ℤ) [ZMOD n] :=
      (hrot j).mul (hrot k)
    obtain ⟨m, hm⟩ := (Int.modEq_iff_dvd.mp hmul)
    have hmC : (((j.val + 1 : ℕ) : ℂ) * ((k.val + 1 : ℕ) : ℂ)) -
        ((finRotate n j).val : ℂ) * ((finRotate n k).val : ℂ) = (n : ℂ) * (m : ℂ) := by
      exact_mod_cast hm
    have hsub :
        2 * Real.pi * Complex.I * (((j.val + 1 : ℕ) : ℂ) * ((k.val + 1 : ℕ) : ℂ)) / (n : ℂ) -
          2 * Real.pi * Complex.I * (((finRotate n j).val : ℂ) * ((finRotate n k).val : ℂ)) /
              (n : ℂ) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [div_sub_div_same, ← mul_sub, hmC]
      field_simp [hn_ne]
    rw [sub_eq_iff_eq_add'.1 hsub, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [heq, isHadamard_submatrix_equiv_iff]
  exact isHadamard_dftHadamardMatrix n hn

end DFTHadamard

end Matrix

/-! ### Hadamard Banach–Mazur upper bounds for finite `PiLp` spaces -/

namespace TauCeti

section HadamardBanachMazur

private noncomputable def rcLikeToComplexRingHom (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun z := RCLike.map 𝕜 ℂ z
  map_one' := by simp [RCLike.map_apply]
  map_mul' z w := by
    apply Complex.ext
    · simp [RCLike.map_apply, RCLike.mul_re]
    · simp [RCLike.map_apply, RCLike.mul_im]
  map_zero' := by simp
  map_add' z w := by
    simp only [RCLike.map_apply, map_add]

private theorem norm_rcLikeToComplexRingHom {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    ‖rcLikeToComplexRingHom 𝕜 z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, RCLike.norm_sq_eq_def]
  simp [rcLikeToComplexRingHom, RCLike.map_apply]

private theorem rcLikeToComplexRingHom_star {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    rcLikeToComplexRingHom 𝕜 (star z) = star (rcLikeToComplexRingHom 𝕜 z) := by
  apply Complex.ext
  · simp [rcLikeToComplexRingHom, RCLike.map_apply]
  · simp [rcLikeToComplexRingHom, RCLike.map_apply]

private theorem norm_eq_one_of_mem_unitary {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜}
    (hz : z ∈ unitary 𝕜) : ‖z‖ = 1 := by
  have hsq : ‖z‖ * ‖z‖ = 1 := by
    nth_rw 1 [← norm_star z]
    rw [← norm_mul, mul_comm, Unitary.mul_star_self_of_mem hz, norm_one]
  nlinarith [norm_nonneg z]

private theorem opNorm_piLpCLM_conj_of_isHadamard {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    {s s' : ℝ≥0∞} [Fact (1 ≤ s)] [Fact (1 ≤ s')] [s.HolderConjugate s'] (hs2 : s ≤ 2)
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.IsHadamard) :
    ‖Matrix.piLpCLM 𝕜 s s' M‖ ≤ (n : ℝ) ^ (s'⁻¹).toReal := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rcases eq_or_lt_of_le (Fact.out : 1 ≤ s) with rfl | hs1
  · have hs' : s' = ∞ := by
      have h1 : (1 : ℝ≥0∞)⁻¹ + s'⁻¹ = 1 := ENNReal.HolderConjugate.inv_add_inv_eq_one 1 s'
      simpa using h1
    subst hs'
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero]
    exact Matrix.opNorm_piLpCLM_one_top_le M zero_le_one fun i j ↦
      (norm_eq_one_of_mem_unitary (hM.apply_mem i j)).le
  rcases eq_or_lt_of_le hs2 with rfl | hs2_lt
  · have hs' : s' = 2 := ENNReal.HolderConjugate.unique 2 s' 2
    subst hs'
    have h2inv : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by norm_num
    rw [h2inv, ← Real.sqrt_eq_rpow]
    refine Matrix.opNorm_piLpCLM_two_two_of_conjTranspose_mul M hn_pos.le ?_
    ext i j
    have h := congrArg (fun X : Matrix (Fin n) (Fin n) 𝕜 ↦ X i j) hM.conjTranspose_mul
    simpa [Fintype.card_fin, RCLike.real_smul_eq_coe_mul] using h
  -- Strictly between `1` and `2`, interpolate `M.map (rcLikeToComplexRingHom 𝕜)` via Riesz–Thorin.
  let φ := rcLikeToComplexRingHom 𝕜
  let Mℂ : Matrix (Fin n) (Fin n) ℂ := M.map φ
  have hM0 : ‖Matrix.piLpCLM ℂ 1 ∞ Mℂ‖ ≤ 1 := by
    refine Matrix.opNorm_piLpCLM_one_top_le Mℂ zero_le_one fun i j ↦ ?_
    change ‖φ (M i j)‖ ≤ 1
    rw [norm_rcLikeToComplexRingHom, norm_eq_one_of_mem_unitary (hM.apply_mem i j)]
  have hM1 : ‖Matrix.piLpCLM ℂ 2 2 Mℂ‖ ≤ √n := by
    refine Matrix.opNorm_piLpCLM_two_two_of_conjTranspose_mul Mℂ hn_pos.le ?_
    ext i j
    have h := congrArg (fun X : Matrix (Fin n) (Fin n) 𝕜 ↦ φ (X i j)) hM.conjTranspose_mul
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      Fintype.card_fin] at h ⊢
    rw [map_sum] at h
    refine Eq.trans ?_ (h.trans ?_)
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      change star (φ (M r i)) * φ (M r j) = φ (star (M r i) * M r j)
      rw [← rcLikeToComplexRingHom_star, ← map_mul]
    · split_ifs <;> simp [φ, Complex.real_smul]
  have hs_ne_top : s ≠ ∞ := ne_top_of_lt hs2_lt
  have hs'_ne_one : 1 < s' := by
    by_contra! hs'_le
    have : s' = 1 := le_antisymm hs'_le Fact.out
    subst this
    have h1 : s⁻¹ + (1 : ℝ≥0∞)⁻¹ = 1 := ENNReal.HolderConjugate.inv_add_inv_eq_one s 1
    have hs_top : s = ∞ := by simpa using h1
    exact hs_ne_top hs_top
  have hs'_ne_top : s' ≠ ∞ := (ENNReal.HolderConjugate.lt_top_iff_one_lt s' s).2 hs1 |>.ne
  have hs'_gt2 : 2 < s' := by
    have hsum : (s⁻¹).toReal + (s'⁻¹).toReal = 1 := by
      have h1 := ENNReal.HolderConjugate.inv_add_inv_eq_one s s'
      have hs0 : s ≠ 0 := (zero_lt_one.trans hs1).ne'
      have hs'0 : s' ≠ 0 := (zero_lt_one.trans hs'_ne_one).ne'
      rw [← ENNReal.toReal_add (ENNReal.inv_ne_top.2 hs0) (ENNReal.inv_ne_top.2 hs'0), h1]
      simp
    have hs_inv_gt : 1 / 2 < (s⁻¹).toReal := by
      have hs_pos : 0 < s.toReal := ENNReal.toReal_pos (zero_lt_one.trans hs1).ne' hs_ne_top
      have hs_lt2 : s.toReal < 2 := by simpa using ENNReal.toReal_strict_mono (by simp) hs2_lt
      simpa [ENNReal.toReal_inv, one_div] using one_div_lt_one_div_of_lt hs_pos hs_lt2
    have hs'_inv_lt : (s'⁻¹).toReal < 1 / 2 := by linarith
    rw [ENNReal.toReal_inv] at hs'_inv_lt
    have hs'_pos : 0 < s'.toReal := ENNReal.toReal_pos (zero_lt_one.trans hs'_ne_one).ne' hs'_ne_top
    have : 2 < s'.toReal := by
      rw [← inv_lt_inv₀ hs'_pos (by norm_num)]
      simpa [one_div] using hs'_inv_lt
    exact (ENNReal.toReal_lt_toReal (by simp) hs'_ne_top).1 this
  set t : ℝ := (s'⁻¹).toReal
  have ht_pos : 0 < t :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hs'_ne_top)
      (ENNReal.inv_ne_top.2 (zero_lt_one.trans hs'_ne_one).ne')
  have ht_half : t < 1 / 2 := by
    have := ENNReal.toReal_strict_mono (by simp) (ENNReal.inv_lt_inv.2 hs'_gt2)
    simpa [t, ENNReal.toReal_inv, one_div] using this
  set θ : ℝ := 2 * t
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hs'_eq : s'⁻¹ = ENNReal.ofReal (1 - θ) * (∞ : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_inv_of_pos zero_lt_two, one_div]
    simp only [ENNReal.inv_top, mul_zero, zero_add, h2,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ θ)]
    have hmul : θ * (1 / 2) = t := by dsimp [θ]; ring
    rw [hmul, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 (zero_lt_one.trans hs'_ne_one).ne')]
  have hs_eq : s⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    have hconj := TauCeti.inv_conjExponent_eq_of_inv_eq le_top one_le_two
      (Set.Ioo_subset_Icc_self hθ) hs'_eq
    have h_s'_conj : s'.conjExponent = s := ENNReal.HolderConjugate.conjExponent_eq
    have htop_conj : (∞ : ℝ≥0∞).conjExponent = 1 :=
      ENNReal.HolderConjugate.conjExponent_eq (h := .top_one)
    have h2_conj : (2 : ℝ≥0∞).conjExponent = 2 := ENNReal.HolderConjugate.conjExponent_eq
    rwa [h_s'_conj, htop_conj, h2_conj] at hconj
  have hinterp := Matrix.opNorm_piLpCLM_le_rpow_mul_rpow hθ hs_eq hs'_eq Mℂ zero_le_one
    (Real.sqrt_nonneg n) hM0 hM1
  have htransfer : ‖Matrix.piLpCLM 𝕜 s s' M‖ ≤ ‖Matrix.piLpCLM ℂ s s' Mℂ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    let xℂ : PiLp s (fun _ : Fin n ↦ ℂ) := WithLp.toLp s fun j ↦ φ (x j)
    have hx : ‖xℂ‖ = ‖x‖ := PiLp.norm_toLp_map_eq s x norm_rcLikeToComplexRingHom
    have hMx_eq : Matrix.piLpCLM ℂ s s' Mℂ xℂ =
        WithLp.toLp s' fun i ↦ φ (Matrix.piLpCLM 𝕜 s s' M x i) := by
      ext i
      simp [Mℂ, xℂ, Matrix.piLpCLM_apply]
    have hMx : ‖Matrix.piLpCLM 𝕜 s s' M x‖ = ‖Matrix.piLpCLM ℂ s s' Mℂ xℂ‖ := by
      rw [hMx_eq, PiLp.norm_toLp_map_eq s' _ norm_rcLikeToComplexRingHom]
    calc ‖Matrix.piLpCLM 𝕜 s s' M x‖
        = ‖Matrix.piLpCLM ℂ s s' Mℂ xℂ‖ := hMx
      _ ≤ ‖Matrix.piLpCLM ℂ s s' Mℂ‖ * ‖xℂ‖ := (Matrix.piLpCLM ℂ s s' Mℂ).le_opNorm xℂ
      _ = ‖Matrix.piLpCLM ℂ s s' Mℂ‖ * ‖x‖ := by rw [hx]
  calc ‖Matrix.piLpCLM 𝕜 s s' M‖
      ≤ ‖Matrix.piLpCLM ℂ s s' Mℂ‖ := htransfer
    _ ≤ (1 : ℝ) ^ (1 - θ) * (√n) ^ θ := hinterp
    _ = (n : ℝ) ^ t := by
        rw [Real.one_rpow, one_mul, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
        congr 1
        dsimp [θ]
        ring

private lemma opNorm_hadamard_piLp_le (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq2 : q ≤ 2) (h2p : 2 ≤ p)
    {H : Matrix (Fin n) (Fin n) 𝕜} (hH : H.IsHadamard) :
    ‖Matrix.piLpCLM 𝕜 p q H‖ ≤ (n : ℝ) ^ (1 / 2 - (p⁻¹).toReal + (q⁻¹).toReal) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  have h2inv : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by norm_num
  have hnorm_id_p2 : ‖PiLp.idCLM 𝕜 (Fin n) p 2‖ = (n : ℝ) ^ (1 / 2 - (p⁻¹).toReal) := by
    rcases eq_or_lt_of_le h2p with rfl | h2p_lt
    · rw [PiLp.norm_idCLM_of_le le_rfl]; simp
    · rw [PiLp.norm_idCLM_of_lt h2p_lt, Fintype.card_fin, h2inv]
  have hnorm_id_2q : ‖PiLp.idCLM 𝕜 (Fin n) 2 q‖ = (n : ℝ) ^ ((q⁻¹).toReal - 1 / 2) := by
    rcases eq_or_lt_of_le hq2 with rfl | hq2_lt
    · rw [PiLp.norm_idCLM_of_le le_rfl]; simp
    · rw [PiLp.norm_idCLM_of_lt hq2_lt, Fintype.card_fin, h2inv]
  have hnorm_H22 : ‖Matrix.piLpCLM 𝕜 2 2 H‖ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    refine Matrix.opNorm_piLpCLM_two_two_of_conjTranspose_mul H hn_pos.le ?_
    ext i j
    have h := congrArg (fun X : Matrix (Fin n) (Fin n) 𝕜 ↦ X i j) hH.conjTranspose_mul
    simpa [Fintype.card_fin, RCLike.real_smul_eq_coe_mul] using h
  have hH_fact :
      Matrix.piLpCLM 𝕜 p q H =
        (PiLp.idCLM 𝕜 (Fin n) 2 q).comp
          ((Matrix.piLpCLM 𝕜 2 2 H).comp (PiLp.idCLM 𝕜 (Fin n) p 2)) := by
    ext x i
    simp [PiLp.idCLM_def, Matrix.piLpCLM_apply]
  rw [hH_fact]
  calc ‖(PiLp.idCLM 𝕜 (Fin n) 2 q).comp
          ((Matrix.piLpCLM 𝕜 2 2 H).comp (PiLp.idCLM 𝕜 (Fin n) p 2))‖
      ≤ ‖PiLp.idCLM 𝕜 (Fin n) 2 q‖ *
          ‖(Matrix.piLpCLM 𝕜 2 2 H).comp (PiLp.idCLM 𝕜 (Fin n) p 2)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖PiLp.idCLM 𝕜 (Fin n) 2 q‖ *
          (‖Matrix.piLpCLM 𝕜 2 2 H‖ * ‖PiLp.idCLM 𝕜 (Fin n) p 2‖) := by
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (n : ℝ) ^ ((q⁻¹).toReal - 1 / 2) *
          ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 - (p⁻¹).toReal)) := by
        rw [hnorm_id_2q, hnorm_id_p2]
        gcongr
    _ = (n : ℝ) ^ (1 / 2 - (p⁻¹).toReal + (q⁻¹).toReal) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        congr 1
        ring

/-- **Hadamard Banach–Mazur upper bound for finite `PiLp` spaces.** Over `𝕜 ∈ {ℝ, ℂ}`, if
`1 ≤ n`, `1 ≤ q ≤ 2 ≤ p ≤ ∞`, and `H : Matrix (Fin n) (Fin n) 𝕜` is Hadamard, then
`d_BM(ℓ_p^n(𝕜), ℓ_q^n(𝕜)) ≤ n ^ max (1 / 2 - (p⁻¹).toReal) ((q⁻¹).toReal - 1 / 2)`. -/
theorem banachMazurDist_piLp_le_of_isHadamard (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq2 : q ≤ 2) (h2p : 2 ≤ p)
    {H : Matrix (Fin n) (Fin n) 𝕜} (hH : H.IsHadamard) :
    banachMazurDist 𝕜 (PiLp p (fun _ : Fin n ↦ 𝕜)) (PiLp q (fun _ : Fin n ↦ 𝕜)) ≤
      (n : ℝ) ^ max (1 / 2 - (p⁻¹).toReal) ((q⁻¹).toReal - 1 / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn_ne : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  let B : Matrix (Fin n) (Fin n) 𝕜 := (n : 𝕜)⁻¹ • Hᴴ
  have hHB : H * B = 1 := by
    rw [Matrix.mul_smul, hH.mul_conjTranspose, Fintype.card_fin, smul_smul,
      inv_mul_cancel₀ hn_ne, one_smul]
  have hBH : B * H = 1 := by
    rw [Matrix.smul_mul, hH.conjTranspose_mul, Fintype.card_fin, smul_smul,
      inv_mul_cancel₀ hn_ne, one_smul]
  let T := Matrix.piLpCLE_of_mul_eq_one 𝕜 p q H B hHB hBH
  have hH_bound : ‖Matrix.piLpCLM 𝕜 p q H‖ ≤ (n : ℝ) ^ (1 / 2 - (p⁻¹).toReal + (q⁻¹).toReal) :=
    opNorm_hadamard_piLp_le 𝕜 hn p q hq2 h2p hH
  have hB_eq : Matrix.piLpCLM 𝕜 q p B = (n : 𝕜)⁻¹ • Matrix.piLpCLM 𝕜 q p Hᴴ := by
    ext x i
    simp only [B, Matrix.piLpCLM_apply, Matrix.smul_apply, smul_eq_mul,
      smul_apply, PiLp.smul_apply, mul_assoc]
    rw [← Finset.mul_sum]
  have hB_norm : ‖Matrix.piLpCLM 𝕜 q p B‖ = (n : ℝ)⁻¹ * ‖Matrix.piLpCLM 𝕜 q p Hᴴ‖ := by
    rw [hB_eq, norm_smul, norm_inv, RCLike.norm_natCast]
  let p' := p.conjExponent
  let q' := q.conjExponent
  have hp'p : p'.HolderConjugate p := (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  have hq'q : q'.HolderConjugate q := (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  have hp'_fact : Fact (1 ≤ p') := ⟨ENNReal.HolderConjugate.one_le p' p⟩
  have hq'_fact : Fact (1 ≤ q') := ⟨ENNReal.HolderConjugate.one_le q' q⟩
  have hp'_le2 : p' ≤ 2 := by
    have hconj := ENNReal.HolderConjugate.inv_add_inv_eq_one p p'
    have h2 : p'⁻¹ = 1 - p⁻¹ :=
      (ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne')
        (add_comm p⁻¹ p'⁻¹ ▸ hconj).symm).symm
    have h2_le : (2 : ℝ≥0∞)⁻¹ ≤ p'⁻¹ := by
      rw [h2]
      refine ENNReal.le_sub_of_add_le_left
        (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne') ?_
      have hadd : p⁻¹ + (2 : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ :=
        add_le_add (ENNReal.inv_le_inv.2 h2p) le_rfl
      have hhalf : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 :=
        ENNReal.HolderConjugate.inv_add_inv_eq_one 2 2
      exact hadd.trans_eq hhalf
    exact ENNReal.inv_le_inv.1 h2_le
  have hinv_sum_p : (p'⁻¹).toReal + (p⁻¹).toReal = 1 := by
    have h0' : p' ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have h0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    rw [← ENNReal.toReal_add (ENNReal.inv_ne_top.2 h0') (ENNReal.inv_ne_top.2 h0),
      ENNReal.HolderConjugate.inv_add_inv_eq_one p' p]
    simp
  have hinv_sum_q : (q'⁻¹).toReal + (q⁻¹).toReal = 1 := by
    have h0' : q' ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have h0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    rw [← ENNReal.toReal_add (ENNReal.inv_ne_top.2 h0') (ENNReal.inv_ne_top.2 h0),
      ENNReal.HolderConjugate.inv_add_inv_eq_one q' q]
    simp
  by_cases hmax : 1 / 2 - (p⁻¹).toReal ≤ (q⁻¹).toReal - 1 / 2
  · have hqp' : q ≤ p' := by
      have hle_real : (p'⁻¹).toReal ≤ (q⁻¹).toReal := by linarith
      have hle_enn : p'⁻¹ ≤ q⁻¹ := by
        rwa [← ENNReal.toReal_le_toReal
          (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne')
          (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne')]
      exact ENNReal.inv_le_inv.1 hle_enn
    have hH'_comp : Matrix.piLpCLM 𝕜 q p Hᴴ =
        (Matrix.piLpCLM 𝕜 p' p Hᴴ).comp (PiLp.idCLM 𝕜 (Fin n) q p') := by
      ext x i
      simp [PiLp.idCLM_def, Matrix.piLpCLM_apply]
    have hH'_norm : ‖Matrix.piLpCLM 𝕜 q p Hᴴ‖ ≤ (n : ℝ) ^ (p⁻¹).toReal := by
      rw [hH'_comp]
      calc ‖(Matrix.piLpCLM 𝕜 p' p Hᴴ).comp (PiLp.idCLM 𝕜 (Fin n) q p')‖
          ≤ ‖Matrix.piLpCLM 𝕜 p' p Hᴴ‖ * ‖PiLp.idCLM 𝕜 (Fin n) q p'‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (n : ℝ) ^ (p⁻¹).toReal * 1 := by
            gcongr
            · exact opNorm_piLpCLM_conj_of_isHadamard hn hp'_le2 hH.conjTranspose
            · rw [PiLp.norm_idCLM_of_le hqp']
        _ = (n : ℝ) ^ (p⁻¹).toReal := mul_one _
    have hB_le : ‖Matrix.piLpCLM 𝕜 q p B‖ ≤ (n : ℝ) ^ ((p⁻¹).toReal - 1) := by
      rw [hB_norm, Real.rpow_sub hn_pos, Real.rpow_one, div_eq_inv_mul]
      gcongr
    calc banachMazurDist 𝕜 (PiLp p (fun _ : Fin n ↦ 𝕜)) (PiLp q (fun _ : Fin n ↦ 𝕜))
        ≤ ‖(T : PiLp p (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp q (fun _ : Fin n ↦ 𝕜))‖ *
            ‖(T.symm : PiLp q (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp p (fun _ : Fin n ↦ 𝕜))‖ :=
          banachMazurDist_le T
      _ = ‖Matrix.piLpCLM 𝕜 p q H‖ * ‖Matrix.piLpCLM 𝕜 q p B‖ := by simp [T]
      _ ≤ (n : ℝ) ^ (1 / 2 - (p⁻¹).toReal + (q⁻¹).toReal) * (n : ℝ) ^ ((p⁻¹).toReal - 1) := by
          gcongr
      _ = (n : ℝ) ^ ((q⁻¹).toReal - 1 / 2) := by
          rw [← Real.rpow_add hn_pos]
          congr 1
          ring
      _ = (n : ℝ) ^ max (1 / 2 - (p⁻¹).toReal) ((q⁻¹).toReal - 1 / 2) := by
          rw [max_eq_right hmax]
  · have hmax' : (q⁻¹).toReal - 1 / 2 ≤ 1 / 2 - (p⁻¹).toReal := le_of_not_ge hmax
    have hq'p : q' ≤ p := by
      have hle_real : (p⁻¹).toReal ≤ (q'⁻¹).toReal := by linarith
      have hle_enn : p⁻¹ ≤ q'⁻¹ := by
        rwa [← ENNReal.toReal_le_toReal
          (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne')
          (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le Fact.out).ne')]
      exact ENNReal.inv_le_inv.1 hle_enn
    have hH'_comp : Matrix.piLpCLM 𝕜 q p Hᴴ =
        (PiLp.idCLM 𝕜 (Fin n) q' p).comp (Matrix.piLpCLM 𝕜 q q' Hᴴ) := by
      ext x i
      simp [PiLp.idCLM_def, Matrix.piLpCLM_apply]
    have hH'_norm : ‖Matrix.piLpCLM 𝕜 q p Hᴴ‖ ≤ (n : ℝ) ^ (q'⁻¹).toReal := by
      rw [hH'_comp]
      calc ‖(PiLp.idCLM 𝕜 (Fin n) q' p).comp (Matrix.piLpCLM 𝕜 q q' Hᴴ)‖
          ≤ ‖PiLp.idCLM 𝕜 (Fin n) q' p‖ * ‖Matrix.piLpCLM 𝕜 q q' Hᴴ‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (n : ℝ) ^ (q'⁻¹).toReal := by
            gcongr
            · rw [PiLp.norm_idCLM_of_le hq'p]
            · exact opNorm_piLpCLM_conj_of_isHadamard hn hq2 hH.conjTranspose
        _ = (n : ℝ) ^ (q'⁻¹).toReal := one_mul _
    have hB_le : ‖Matrix.piLpCLM 𝕜 q p B‖ ≤ (n : ℝ) ^ (-(q⁻¹).toReal) := by
      calc ‖Matrix.piLpCLM 𝕜 q p B‖
          = (n : ℝ)⁻¹ * ‖Matrix.piLpCLM 𝕜 q p Hᴴ‖ := hB_norm
        _ ≤ (n : ℝ)⁻¹ * (n : ℝ) ^ (q'⁻¹).toReal := by gcongr
        _ = (n : ℝ) ^ (-(q⁻¹).toReal) := by
            rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
            congr 1
            linarith
    calc banachMazurDist 𝕜 (PiLp p (fun _ : Fin n ↦ 𝕜)) (PiLp q (fun _ : Fin n ↦ 𝕜))
        ≤ ‖(T : PiLp p (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp q (fun _ : Fin n ↦ 𝕜))‖ *
            ‖(T.symm : PiLp q (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp p (fun _ : Fin n ↦ 𝕜))‖ :=
          banachMazurDist_le T
      _ = ‖Matrix.piLpCLM 𝕜 p q H‖ * ‖Matrix.piLpCLM 𝕜 q p B‖ := by simp [T]
      _ ≤ (n : ℝ) ^ (1 / 2 - (p⁻¹).toReal + (q⁻¹).toReal) * (n : ℝ) ^ (-(q⁻¹).toReal) := by
          gcongr
      _ = (n : ℝ) ^ (1 / 2 - (p⁻¹).toReal) := by
          rw [← Real.rpow_add hn_pos]
          congr 1
          ring
      _ = (n : ℝ) ^ max (1 / 2 - (p⁻¹).toReal) ((q⁻¹).toReal - 1 / 2) := by
          rw [max_eq_left hmax']

/-- **Complex `PiLp` Banach–Mazur upper bound via DFT Hadamard matrices.** Unconditionally for
every `1 ≤ n` and `1 ≤ q ≤ 2 ≤ p ≤ ∞`,
`d_BM(ℓ_p^n(ℂ), ℓ_q^n(ℂ)) ≤ n ^ max (1 / 2 - (p⁻¹).toReal) ((q⁻¹).toReal - 1 / 2)`. -/
theorem banachMazurDist_complex_piLp_le (n : ℕ) (hn : 1 ≤ n) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hq2 : q ≤ 2) (h2p : 2 ≤ p) :
    banachMazurDist ℂ (PiLp p (fun _ : Fin n ↦ ℂ)) (PiLp q (fun _ : Fin n ↦ ℂ)) ≤
      (n : ℝ) ^ max (1 / 2 - (p⁻¹).toReal) ((q⁻¹).toReal - 1 / 2) :=
  banachMazurDist_piLp_le_of_isHadamard ℂ hn p q hq2 h2p (Matrix.isHadamard_dftHadamardMatrix n hn)

end HadamardBanachMazur

/-! ### Canonical complex Banach–Mazur open conjecture predicates -/

section Conjectures

/-- **Complex `ℓ₁`–`ℓ_∞` Banach–Mazur conjecture at dimension `n`** (Gurarii–Kadets–Macaev /
Tomczak-Jaegermann): for `1 ≤ n`, `d_BM(ℓ_1^n(ℂ), ℓ_∞^n(ℂ)) = √n`. -/
def ComplexBanachMazurL1LInfConjectureAt (n : ℕ) : Prop :=
  1 ≤ n →
    banachMazurDist ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ)) (PiLp ∞ (fun _ : Fin n ↦ ℂ)) = √n

/-- Definitional unfolding of `TauCeti.ComplexBanachMazurL1LInfConjectureAt`. -/
theorem complexBanachMazurL1LInfConjectureAt_def (n : ℕ) :
    ComplexBanachMazurL1LInfConjectureAt n =
      (1 ≤ n →
        banachMazurDist ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ)) (PiLp ∞ (fun _ : Fin n ↦ ℂ)) = √n) :=
  rfl

/-- Characterization of `TauCeti.ComplexBanachMazurL1LInfConjectureAt`. -/
theorem complexBanachMazurL1LInfConjectureAt_iff (n : ℕ) :
    ComplexBanachMazurL1LInfConjectureAt n ↔
      (1 ≤ n →
        banachMazurDist ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ)) (PiLp ∞ (fun _ : Fin n ↦ ℂ)) = √n) :=
  Iff.rfl

/-- Global **complex `ℓ₁`–`ℓ_∞` Banach–Mazur conjecture**:
`d_BM(ℓ_1^n(ℂ), ℓ_∞^n(ℂ)) = √n` for every `n ≥ 1`. -/
def ComplexBanachMazurL1LInfConjecture : Prop :=
  ∀ n : ℕ, ComplexBanachMazurL1LInfConjectureAt n

/-- Definitional unfolding of `TauCeti.ComplexBanachMazurL1LInfConjecture`. -/
theorem complexBanachMazurL1LInfConjecture_def :
    ComplexBanachMazurL1LInfConjecture = ∀ n : ℕ, ComplexBanachMazurL1LInfConjectureAt n :=
  rfl

/-- Characterization of `TauCeti.ComplexBanachMazurL1LInfConjecture`. -/
theorem complexBanachMazurL1LInfConjecture_iff :
    ComplexBanachMazurL1LInfConjecture ↔ ∀ n : ℕ, ComplexBanachMazurL1LInfConjectureAt n :=
  Iff.rfl

/-- **Complex `ℓ_p`–`ℓ_q` Banach–Mazur conjecture at dimension `n`**: for `1 ≤ n` and all
`1 ≤ q ≤ 2 ≤ p ≤ ∞`, `d_BM(ℓ_p^n(ℂ), ℓ_q^n(ℂ)) = n ^ max (1/2 - 1/p) (1/q - 1/2)`. -/
def ComplexBanachMazurLpLqConjectureAt (n : ℕ) : Prop :=
  1 ≤ n →
    ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)], q ≤ 2 → 2 ≤ p →
      banachMazurDist ℂ (PiLp p (fun _ : Fin n ↦ ℂ)) (PiLp q (fun _ : Fin n ↦ ℂ)) =
        (n : ℝ) ^ max (1 / 2 - (p⁻¹).toReal) ((q⁻¹).toReal - 1 / 2)

/-- Definitional unfolding of `TauCeti.ComplexBanachMazurLpLqConjectureAt`. -/
theorem complexBanachMazurLpLqConjectureAt_def (n : ℕ) :
    ComplexBanachMazurLpLqConjectureAt n =
      (1 ≤ n →
        ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)], q ≤ 2 → 2 ≤ p →
          banachMazurDist ℂ (PiLp p (fun _ : Fin n ↦ ℂ)) (PiLp q (fun _ : Fin n ↦ ℂ)) =
            (n : ℝ) ^ max (1 / 2 - (p⁻¹).toReal) ((q⁻¹).toReal - 1 / 2)) :=
  rfl

/-- Characterization of `TauCeti.ComplexBanachMazurLpLqConjectureAt`. -/
theorem complexBanachMazurLpLqConjectureAt_iff (n : ℕ) :
    ComplexBanachMazurLpLqConjectureAt n ↔
      (1 ≤ n →
        ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)], q ≤ 2 → 2 ≤ p →
          banachMazurDist ℂ (PiLp p (fun _ : Fin n ↦ ℂ)) (PiLp q (fun _ : Fin n ↦ ℂ)) =
            (n : ℝ) ^ max (1 / 2 - (p⁻¹).toReal) ((q⁻¹).toReal - 1 / 2)) :=
  Iff.rfl

/-- Global **complex `ℓ_p`–`ℓ_q` Banach–Mazur conjecture**:
`d_BM(ℓ_p^n(ℂ), ℓ_q^n(ℂ)) = n ^ max (1/2 - 1/p) (1/q - 1/2)` for all `n ≥ 1` and
`1 ≤ q ≤ 2 ≤ p ≤ ∞`. -/
def ComplexBanachMazurLpLqConjecture : Prop :=
  ∀ n : ℕ, ComplexBanachMazurLpLqConjectureAt n

/-- Definitional unfolding of `TauCeti.ComplexBanachMazurLpLqConjecture`. -/
theorem complexBanachMazurLpLqConjecture_def :
    ComplexBanachMazurLpLqConjecture = ∀ n : ℕ, ComplexBanachMazurLpLqConjectureAt n :=
  rfl

/-- Characterization of `TauCeti.ComplexBanachMazurLpLqConjecture`. -/
theorem complexBanachMazurLpLqConjecture_iff :
    ComplexBanachMazurLpLqConjecture ↔ ∀ n : ℕ, ComplexBanachMazurLpLqConjectureAt n :=
  Iff.rfl

/-- The complex `ℓ_p`–`ℓ_q` conjecture at dimension `n` implies the complex `ℓ₁`–`ℓ_∞` conjecture
at dimension `n`. -/
theorem ComplexBanachMazurLpLqConjectureAt.toL1LInf {n : ℕ}
    (h : ComplexBanachMazurLpLqConjectureAt n) :
    ComplexBanachMazurL1LInfConjectureAt n := by
  rw [complexBanachMazurL1LInfConjectureAt_iff]
  intro hn
  have hspec := (complexBanachMazurLpLqConjectureAt_iff n).1 h hn ∞ 1 one_le_two le_top
  rw [banachMazurDist_comm, Real.sqrt_eq_rpow]
  simpa [ENNReal.inv_top, one_div] using by
    simpa [ENNReal.inv_top, one_div, show max (2⁻¹ : ℝ) (1 - 2⁻¹) = 2⁻¹ by norm_num] using hspec

/-- The global complex `ℓ_p`–`ℓ_q` conjecture implies the global complex `ℓ₁`–`ℓ_∞` conjecture. -/
theorem ComplexBanachMazurLpLqConjecture.toL1LInf (h : ComplexBanachMazurLpLqConjecture) :
    ComplexBanachMazurL1LInfConjecture := fun n ↦
  (h n).toL1LInf

/-- Unconditional proof of `TauCeti.ComplexBanachMazurLpLqConjectureAt 1`. -/
theorem complexBanachMazurLpLqConjectureAt_one : ComplexBanachMazurLpLqConjectureAt 1 := by
  rw [complexBanachMazurLpLqConjectureAt_iff]
  intro _ p q _ _ hq2 h2p
  have hup := banachMazurDist_complex_piLp_le 1 le_rfl p q hq2 h2p
  simp only [Nat.cast_one, Real.one_rpow] at hup
  have hlow : 1 ≤ banachMazurDist ℂ (PiLp p (fun _ : Fin 1 ↦ ℂ)) (PiLp q (fun _ : Fin 1 ↦ ℂ)) :=
    one_le_banachMazurDist ⟨PiLp.idCLE ℂ (Fin 1) p q⟩
  simpa using le_antisymm hup hlow

/-- Unconditional proof of `TauCeti.ComplexBanachMazurL1LInfConjectureAt 1`. -/
theorem complexBanachMazurL1LInfConjectureAt_one : ComplexBanachMazurL1LInfConjectureAt 1 :=
  complexBanachMazurLpLqConjectureAt_one.toL1LInf

end Conjectures

end TauCeti

