module

public import PaperLib.Geometry.IndexTheory.SphereThreeDirac.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Round Dirac Operator on $S^3$: Torus Equivariance and Eigenspace Completeness

$\mathrm{Spin}(2) \times \mathrm{Spin}(2)$ equivariant action on $S^3$ and polynomial spinors,
polynomial Dirac eigenspaces `HarmonicDiracPlus`/`Minus` and `SphereDiracPlus`/`Minus`, and
analytic completeness (`diracDiffOp_eigenvector_classification`) via $L^2(S^3)$ symmetry and
biharmonic orthogonality.

## Main declarations

* `SphereThreeDirac.invLinearAct`, `SphereThreeDirac.invSphereAct`,
  `SphereThreeDirac.spinTorusCircleAct`, `SphereThreeDirac.torusScalarPolyAct`,
  `SphereThreeDirac.isBihomogeneous_torusScalarPolyAct`,
  `SphereThreeDirac.torusScalarPolyAct_mem_biharmonic`,
  `SphereThreeDirac.complexSphereEval_torusScalarPolyAct`, `SphereThreeDirac.spinTorusPolyAct`,
  `SphereThreeDirac.spinTorusPolyAct_mem_biharmonicSpinor`,
  `SphereThreeDirac.diracZeroPolyOp_spinTorusPolyAct`,
  `SphereThreeDirac.diracPolyOp_spinTorusPolyAct`,
  `SphereThreeDirac.sphereSpinorEval_spinTorusPolyAct`.
* `SphereThreeDirac.HarmonicDiracPlus`, `SphereThreeDirac.SphereDiracPlus`,
  `SphereThreeDirac.HarmonicDiracMinus`, `SphereThreeDirac.SphereDiracMinus`,
  `SphereThreeDirac.diracDiffOp_eigenvector_classification`.

## References

* Sanchita Sharma, *Second-Jet Equivariant $η$ Separations on Lens Spaces*, arXiv:2606.06403
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal MvPolynomial

namespace SphereThreeDirac

/-! ### Section 1: $\mathrm{Spin}(2) \times \mathrm{Spin}(2)$ Equivariance -/

section TorusEquivariance

open MvPolynomial

/-- Inverse diagonal $\mathrm{Spin}(2) \times \mathrm{Spin}(2)$ linear isometry
$(z_1, z_2) \mapsto (u^{-2} z_1, v^{-2} z_2)$ on $\mathbb{C}^2$. -/
def invLinearAct (u v : Circle) :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun z := WithLp.toLp 2 ![((u : ℂ)⁻¹ ^ 2 * z 0), ((v : ℂ)⁻¹ ^ 2 * z 1)]
  invFun z := WithLp.toLp 2 ![((u : ℂ) ^ 2 * z 0), ((v : ℂ) ^ 2 * z 1)]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by ext i; fin_cases i <;> simp [Complex.real_smul] <;> ring
  left_inv z := by
    ext i; fin_cases i <;> simp
  right_inv z := by
    ext i; fin_cases i <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [norm_pow, norm_inv]

@[simp] theorem invLinearAct_apply_zero (u v : Circle) (z : EuclideanSpace ℂ (Fin 2)) :
    invLinearAct u v z 0 = (u : ℂ)⁻¹ ^ 2 * z 0 := by rfl

@[simp] theorem invLinearAct_apply_one (u v : Circle) (z : EuclideanSpace ℂ (Fin 2)) :
    invLinearAct u v z 1 = (v : ℂ)⁻¹ ^ 2 * z 1 := by rfl

/-- Inverse torus action on $S^3$ induced by `invLinearAct`. -/
def invSphereAct (u v : Circle) (ζ : S3Point) : S3Point := invLinearAct u v • ζ

theorem invSphereAct_def (u v : Circle) (ζ : S3Point) :
    invSphereAct u v ζ = invLinearAct u v • ζ := by rfl

@[simp] theorem invSphereAct_coe (u v : Circle) (ζ : S3Point) :
    (invSphereAct u v ζ : EuclideanSpace ℂ (Fin 2)) = invLinearAct u v ζ := by
  rw [invSphereAct_def, LinearIsometryEquiv.coe_smul_unitSphere]

/-- Equivariant $\mathrm{Spin}(2) \times \mathrm{Spin}(2)$ action on continuous spinor fields
on $S^3$. -/
def spinTorusCircleAct (u v : Circle) (ψ : S3Point → ℂ × ℂ) (ζ : S3Point) : ℂ × ℂ :=
  (((u : ℂ)⁻¹ * (v : ℂ)) • (ψ (invSphereAct u v ζ)).1,
   ((u : ℂ) * (v : ℂ)⁻¹) • (ψ (invSphereAct u v ζ)).2)

theorem spinTorusCircleAct_def (u v : Circle) (ψ : S3Point → ℂ × ℂ) (ζ : S3Point) :
    spinTorusCircleAct u v ψ ζ =
      (((u : ℂ)⁻¹ * (v : ℂ)) • (ψ (invSphereAct u v ζ)).1,
       ((u : ℂ) * (v : ℂ)⁻¹) • (ψ (invSphereAct u v ζ)).2) := by rfl

@[simp] theorem spinTorusCircleAct_fst (u v : Circle) (ψ : S3Point → ℂ × ℂ) (ζ : S3Point) :
    (spinTorusCircleAct u v ψ ζ).1 = ((u : ℂ)⁻¹ * (v : ℂ)) • (ψ (invSphereAct u v ζ)).1 := by rfl

@[simp] theorem spinTorusCircleAct_snd (u v : Circle) (ψ : S3Point → ℂ × ℂ) (ζ : S3Point) :
    (spinTorusCircleAct u v ψ ζ).2 = ((u : ℂ) * (v : ℂ)⁻¹) • (ψ (invSphereAct u v ζ)).2 := by rfl

/-- Algebra action of `Circle × Circle` on `Poly4` dual to `invLinearAct`. -/
def torusScalarPolyAct (u v : Circle) : Poly4 →ₐ[ℂ] Poly4 :=
  aeval (Sum.elim
    (fun r : Fin 2 ↦ (if r = 0 then (u : ℂ) ^ (-2 : ℤ) else (v : ℂ) ^ (-2 : ℤ)) • X (Sum.inl r))
    (fun r : Fin 2 ↦ (if r = 0 then (u : ℂ) ^ (2 : ℤ) else (v : ℂ) ^ (2 : ℤ)) • X (Sum.inr r)))

theorem torusScalarPolyAct_def (u v : Circle) :
    torusScalarPolyAct u v = aeval (Sum.elim
      (fun r : Fin 2 ↦
        (if r = 0 then (u : ℂ) ^ (-2 : ℤ) else (v : ℂ) ^ (-2 : ℤ)) • X (Sum.inl r))
      (fun r : Fin 2 ↦
        (if r = 0 then (u : ℂ) ^ (2 : ℤ) else (v : ℂ) ^ (2 : ℤ)) • X (Sum.inr r))) := by rfl

@[simp] theorem torusScalarPolyAct_X_inl_zero (u v : Circle) :
    torusScalarPolyAct u v (X (Sum.inl 0)) = ((u : ℂ) ^ (-2 : ℤ)) • X (Sum.inl 0) := by
  rw [torusScalarPolyAct_def, aeval_X]; simp

@[simp] theorem torusScalarPolyAct_X_inl_one (u v : Circle) :
    torusScalarPolyAct u v (X (Sum.inl 1)) = ((v : ℂ) ^ (-2 : ℤ)) • X (Sum.inl 1) := by
  rw [torusScalarPolyAct_def, aeval_X]; simp

@[simp] theorem torusScalarPolyAct_X_inr_zero (u v : Circle) :
    torusScalarPolyAct u v (X (Sum.inr 0)) = ((u : ℂ) ^ (2 : ℤ)) • X (Sum.inr 0) := by
  rw [torusScalarPolyAct_def, aeval_X]; simp

@[simp] theorem torusScalarPolyAct_X_inr_one (u v : Circle) :
    torusScalarPolyAct u v (X (Sum.inr 1)) = ((v : ℂ) ^ (2 : ℤ)) • X (Sum.inr 1) := by
  rw [torusScalarPolyAct_def, aeval_X]; simp

private def torusScale (u v : Circle) : Fin 2 ⊕ Fin 2 → ℂ
  | Sum.inl 0 => (u : ℂ) ^ (-2 : ℤ) | Sum.inl 1 => (v : ℂ) ^ (-2 : ℤ)
  | Sum.inr 0 => (u : ℂ) ^ (2 : ℤ)  | Sum.inr 1 => (v : ℂ) ^ (2 : ℤ)

private lemma torusScalarPolyAct_X (u v : Circle) (s : Fin 2 ⊕ Fin 2) :
    torusScalarPolyAct u v (X s) = torusScale u v s • X s := by
  rcases s with r | r <;> fin_cases r <;> simp [torusScale]

private lemma torusScalarPolyAct_monomial (u v : Circle) (s : (Fin 2 ⊕ Fin 2) →₀ ℕ) (c : ℂ) :
    torusScalarPolyAct u v (monomial s c) =
      ((u : ℂ) ^ (-(2 * ((s (Sum.inl 0) : ℤ) - s (Sum.inr 0)))) *
        (v : ℂ) ^ (-(2 * ((s (Sum.inl 1) : ℤ) - s (Sum.inr 1))))) • monomial s c := by
  have hpow (w : Circle) (a b : ℕ) : ((w : ℂ) ^ (-2 : ℤ)) ^ a * ((w : ℂ) ^ (2 : ℤ)) ^ b =
      (w : ℂ) ^ (-(2 * ((a : ℤ) - b))) := by
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (Circle.coe_ne_zero w)]; congr 1; ring
  rw [monomial_eq,
    Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    ← smul_eq_C_mul, map_smul, map_prod]
  simp_rw [map_pow, torusScalarPolyAct_X, smul_eq_C_mul, mul_pow, ← map_pow]
  simp only [Fintype.prod_sum_type, Fin.prod_univ_two, torusScale]
  rw [← hpow u, ← hpow v, map_mul, map_mul, map_mul]; ring

private lemma torusScalarPolyAct_coeff (u v : Circle) (p : Poly4) (s : (Fin 2 ⊕ Fin 2) →₀ ℕ) :
    (torusScalarPolyAct u v p).coeff s =
      ((u : ℂ) ^ (-(2 * ((s (Sum.inl 0) : ℤ) - s (Sum.inr 0)))) *
        (v : ℂ) ^ (-(2 * ((s (Sum.inl 1) : ℤ) - s (Sum.inr 1))))) * p.coeff s := by
  conv_lhs => rw [p.as_sum, map_sum]
  simp_rw [torusScalarPolyAct_monomial, coeff_sum, smul_monomial, smul_eq_mul, coeff_monomial]
  rw [Finset.sum_eq_single s] <;> [simp; (intro t _ hts; simp [hts.symm]);
    (intro hns; simp [notMem_support_iff.mp hns])]

theorem isBihomogeneous_torusScalarPolyAct {j k : ℕ} {p : Poly4} (u v : Circle)
    (hp : IsBihomogeneous j k p) : IsBihomogeneous j k (torusScalarPolyAct u v p) := by
  intro s hs; refine hp s (mem_support_iff.mpr fun h0 ↦ ?_)
  rw [mem_support_iff, torusScalarPolyAct_coeff, h0, mul_zero] at hs; exact hs rfl

private lemma pderiv_torusScalarPolyAct (u v : Circle) (i : Fin 2 ⊕ Fin 2) (p : Poly4) :
    pderiv i (torusScalarPolyAct u v p) =
      torusScale u v i • torusScalarPolyAct u v (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq, pderiv_C, map_zero, smul_zero]
  | add p q hp hq => simp only [map_add, hp, hq, smul_add]
  | mul_X p s hp =>
    rw [map_mul, torusScalarPolyAct_X, smul_eq_C_mul, pderiv_mul, pderiv_C_mul, pderiv_mul, hp,
      pderiv_X, map_add, map_mul, map_mul, torusScalarPolyAct_X, smul_eq_C_mul]
    by_cases hsi : s = i
    · subst hsi; simp [smul_eq_C_mul]; ring
    · simp [hsi, smul_eq_C_mul]; ring

theorem torusScalarPolyAct_mem_biharmonic {j k : ℕ} {p : Poly4} (u v : Circle)
    (hp : p ∈ biharmonicSubmodule 2 j k) :
    torusScalarPolyAct u v p ∈ biharmonicSubmodule 2 j k := by
  rw [mem_biharmonicSubmodule_iff] at hp ⊢
  refine ⟨isBihomogeneous_torusScalarPolyAct u v hp.1, ?_⟩
  have hcomm : complexLaplacian 2 (torusScalarPolyAct u v p) =
      torusScalarPolyAct u v (complexLaplacian 2 p) := by
    rw [complexLaplacian_apply, complexLaplacian_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pderiv_torusScalarPolyAct, smul_eq_C_mul, pderiv_C_mul, pderiv_torusScalarPolyAct,
      smul_eq_C_mul, ← mul_assoc, ← map_mul, ← smul_eq_C_mul]
    fin_cases r <;> simp [torusScale]
  rw [hcomm, hp.2, map_zero]

private lemma polyM1_torusScalarPolyAct (u v : Circle) (p : Poly4) :
    polyM1 (torusScalarPolyAct u v p) = torusScalarPolyAct u v (polyM1 p) := by
  simp only [polyM1_apply, map_add, map_sub, map_mul, torusScalarPolyAct_X_inl_zero,
    torusScalarPolyAct_X_inr_zero, torusScalarPolyAct_X_inl_one, torusScalarPolyAct_X_inr_one,
    pderiv_torusScalarPolyAct, torusScale, smul_eq_C_mul]; ring

private lemma circle_zpow_inv_mul (w : Circle) :
    (C ((w : ℂ) ^ (-2 : ℤ)) : Poly4) * C ((w : ℂ) ^ (2 : ℤ)) = 1 := by
  rw [← map_mul, ← zpow_add₀ (Circle.coe_ne_zero w), neg_add_cancel, zpow_zero, map_one]

private lemma polyMp_torusScalarPolyAct (u v : Circle) (p : Poly4) :
    polyMp (torusScalarPolyAct u v p) =
      ((u : ℂ) ^ (-2 : ℤ) * (v : ℂ) ^ (2 : ℤ)) • torusScalarPolyAct u v (polyMp p) := by
  rw [polyMp_apply, polyMp_apply, map_smul, map_sub, map_mul, map_mul,
    torusScalarPolyAct_X_inl_one, torusScalarPolyAct_X_inr_zero, pderiv_torusScalarPolyAct,
    pderiv_torusScalarPolyAct]; simp only [torusScale, smul_eq_C_mul, map_mul]
  linear_combination -(C 2 * C Complex.I * X (Sum.inl 1) * C ((u : ℂ) ^ (-2 : ℤ)) *
      torusScalarPolyAct u v (pderiv (Sum.inl 0) p)) * circle_zpow_inv_mul v +
    (C 2 * C Complex.I * X (Sum.inr 0) * C ((v : ℂ) ^ (2 : ℤ)) *
      torusScalarPolyAct u v (pderiv (Sum.inr 1) p)) * circle_zpow_inv_mul u

private lemma polyMm_torusScalarPolyAct (u v : Circle) (p : Poly4) :
    polyMm (torusScalarPolyAct u v p) =
      ((u : ℂ) ^ (2 : ℤ) * (v : ℂ) ^ (-2 : ℤ)) • torusScalarPolyAct u v (polyMm p) := by
  rw [polyMm_apply, polyMm_apply, map_smul, map_sub, map_mul, map_mul,
    torusScalarPolyAct_X_inr_one, torusScalarPolyAct_X_inl_zero, pderiv_torusScalarPolyAct,
    pderiv_torusScalarPolyAct]; simp only [torusScale, smul_eq_C_mul, map_mul]
  linear_combination -(C 2 * C Complex.I * X (Sum.inr 1) * C ((u : ℂ) ^ (2 : ℤ)) *
      torusScalarPolyAct u v (pderiv (Sum.inr 0) p)) * circle_zpow_inv_mul v +
    (C 2 * C Complex.I * X (Sum.inl 0) * C ((v : ℂ) ^ (-2 : ℤ)) *
      torusScalarPolyAct u v (pderiv (Sum.inl 1) p)) * circle_zpow_inv_mul u

theorem complexSphereEval_torusScalarPolyAct (u v : Circle) (p : Poly4) (ζ : S3Point) :
    complexSphereEval 2 (torusScalarPolyAct u v p) ζ =
      complexSphereEval 2 p (invSphereAct u v ζ) := by
  simp only [complexSphereEval_apply]
  refine AlgHom.congr_fun (algHom_ext
    (f := (evalComplexConj ↑ζ).comp (torusScalarPolyAct u v))
    (g := evalComplexConj ↑(invSphereAct u v ζ)) fun s ↦ ?_) p
  have hc (w : Circle) : starRingEnd ℂ (w : ℂ) = (w : ℂ)⁻¹ :=
    (Circle.coe_inv_eq_conj w).symm.trans (Circle.coe_inv w)
  rcases s with r | r <;> fin_cases r <;>
    simp [torusScalarPolyAct_X_inl_zero, torusScalarPolyAct_X_inl_one,
      torusScalarPolyAct_X_inr_zero, torusScalarPolyAct_X_inr_one, zpow_neg, star_mul',
      star_pow, hc]

/-- Equivariant $\mathrm{Spin}(2) \times \mathrm{Spin}(2)$ action on `PolySpinor`. -/
def spinTorusPolyAct (u v : Circle) : PolySpinor →ₗ[ℂ] PolySpinor :=
  (((u : ℂ)⁻¹ * (v : ℂ)) •
    (torusScalarPolyAct u v).toLinearMap.comp (LinearMap.fst ℂ Poly4 Poly4)).prod
  (((u : ℂ) * (v : ℂ)⁻¹) •
    (torusScalarPolyAct u v).toLinearMap.comp (LinearMap.snd ℂ Poly4 Poly4))

theorem spinTorusPolyAct_def (u v : Circle) :
    spinTorusPolyAct u v =
      (((u : ℂ)⁻¹ * (v : ℂ)) •
        (torusScalarPolyAct u v).toLinearMap.comp (LinearMap.fst ℂ Poly4 Poly4)).prod
      (((u : ℂ) * (v : ℂ)⁻¹) •
        (torusScalarPolyAct u v).toLinearMap.comp (LinearMap.snd ℂ Poly4 Poly4)) := by rfl

@[simp] theorem spinTorusPolyAct_apply (u v : Circle) (x : PolySpinor) :
    spinTorusPolyAct u v x =
      (((u : ℂ)⁻¹ * (v : ℂ)) • torusScalarPolyAct u v x.1,
       ((u : ℂ) * (v : ℂ)⁻¹) • torusScalarPolyAct u v x.2) := by
  rw [spinTorusPolyAct_def]; rfl

theorem spinTorusPolyAct_mem_biharmonicSpinor {j k : ℕ} {x : PolySpinor} (u v : Circle)
    (hx : x ∈ BiharmonicSpinor j k) : spinTorusPolyAct u v x ∈ BiharmonicSpinor j k := by
  rw [mem_BiharmonicSpinor_iff] at hx ⊢; rw [spinTorusPolyAct_apply]
  exact ⟨Submodule.smul_mem _ _ (torusScalarPolyAct_mem_biharmonic u v hx.1),
    Submodule.smul_mem _ _ (torusScalarPolyAct_mem_biharmonic u v hx.2)⟩

theorem diracZeroPolyOp_spinTorusPolyAct (u v : Circle) (x : PolySpinor) :
    diracZeroPolyOp (spinTorusPolyAct u v x) = spinTorusPolyAct u v (diracZeroPolyOp x) := by
  have hu0 := Circle.coe_ne_zero u; have hv0 := Circle.coe_ne_zero v
  refine Prod.ext ?_ ?_ <;>
    simp only [diracZeroPolyOp_apply, spinTorusPolyAct_apply, map_add, map_sub, map_smul,
      polyM1_torusScalarPolyAct, polyMp_torusScalarPolyAct, polyMm_torusScalarPolyAct, smul_add,
      smul_sub, smul_smul, zpow_neg, zpow_two] <;>
    · congr 1; congr 1; field_simp

theorem diracPolyOp_spinTorusPolyAct (u v : Circle) (x : PolySpinor) :
    diracPolyOp (spinTorusPolyAct u v x) = spinTorusPolyAct u v (diracPolyOp x) := by
  simp only [diracPolyOp_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_add, map_smul, diracZeroPolyOp_spinTorusPolyAct]

theorem sphereSpinorEval_spinTorusPolyAct (u v : Circle) (x : PolySpinor) (ζ : S3Point) :
    sphereSpinorEval (spinTorusPolyAct u v x) ζ =
      spinTorusCircleAct u v (sphereSpinorEval x) ζ := by
  refine Prod.ext ?_ ?_ <;>
    simp only [sphereSpinorEval_apply, spinTorusPolyAct_apply, spinTorusCircleAct_fst,
      spinTorusCircleAct_snd, map_smul, smul_apply,
      complexSphereEval_torusScalarPolyAct]

end TorusEquivariance

/-! ### Section 2: Eigenspaces and Analytic Completeness on $L^2(S^3, \mathbb{C}^2)$ -/

section DiracCompleteness

open MvPolynomial

/-- Positive polynomial Dirac eigenspace $E^+_k$ at eigenvalue $k + 3/2$. -/
def HarmonicDiracPlus (k : ℕ) : Submodule ℂ PolySpinor :=
  (⨆ p ∈ Finset.antidiagonal k, BiharmonicSpinor p.1 p.2) ⊓
    LinearMap.ker (diracPolyOp - ((k : ℂ) + 3 / 2) • LinearMap.id)

theorem HarmonicDiracPlus_def (k : ℕ) : HarmonicDiracPlus k =
    (⨆ p ∈ Finset.antidiagonal k, BiharmonicSpinor p.1 p.2) ⊓
      LinearMap.ker (diracPolyOp - ((k : ℂ) + 3 / 2) • LinearMap.id) := by rfl

@[simp] theorem mem_HarmonicDiracPlus_iff {k : ℕ} {x : PolySpinor} :
    x ∈ HarmonicDiracPlus k ↔ x ∈ (⨆ p ∈ Finset.antidiagonal k, BiharmonicSpinor p.1 p.2) ∧
      diracPolyOp x = ((k : ℂ) + 3 / 2) • x := by
  rw [HarmonicDiracPlus_def, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

/-- Spherical positive Dirac eigenspace $\mathcal{E}^+_k \subset C(S^3, \mathbb{C}^2)$. -/
def SphereDiracPlus (k : ℕ) : Submodule ℂ C(S3Point, ℂ × ℂ) :=
  (HarmonicDiracPlus k).map sphereSpinorEval

theorem SphereDiracPlus_def (k : ℕ) :
    SphereDiracPlus k = (HarmonicDiracPlus k).map sphereSpinorEval := by rfl

theorem mem_SphereDiracPlus_iff {k : ℕ} {φ : C(S3Point, ℂ × ℂ)} :
    φ ∈ SphereDiracPlus k ↔ ∃ x ∈ HarmonicDiracPlus k, sphereSpinorEval x = φ := by
  rw [SphereDiracPlus_def, Submodule.mem_map]

/-- Negative polynomial Dirac eigenspace $E^-_k$ at eigenvalue $-(k + 3/2)$. -/
def HarmonicDiracMinus (k : ℕ) : Submodule ℂ PolySpinor :=
  (⨆ p ∈ Finset.antidiagonal (k + 1), BiharmonicSpinor p.1 p.2) ⊓
    LinearMap.ker (diracPolyOp + ((k : ℂ) + 3 / 2) • LinearMap.id)

theorem HarmonicDiracMinus_def (k : ℕ) : HarmonicDiracMinus k =
    (⨆ p ∈ Finset.antidiagonal (k + 1), BiharmonicSpinor p.1 p.2) ⊓
      LinearMap.ker (diracPolyOp + ((k : ℂ) + 3 / 2) • LinearMap.id) := by rfl

@[simp] theorem mem_HarmonicDiracMinus_iff {k : ℕ} {x : PolySpinor} :
    x ∈ HarmonicDiracMinus k ↔
      x ∈ (⨆ p ∈ Finset.antidiagonal (k + 1), BiharmonicSpinor p.1 p.2) ∧
        diracPolyOp x = (-((k : ℂ) + 3 / 2)) • x := by
  rw [HarmonicDiracMinus_def, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg, ← neg_smul]

/-- Spherical negative Dirac eigenspace $\mathcal{E}^-_k \subset C(S^3, \mathbb{C}^2)$. -/
def SphereDiracMinus (k : ℕ) : Submodule ℂ C(S3Point, ℂ × ℂ) :=
  (HarmonicDiracMinus k).map sphereSpinorEval

theorem SphereDiracMinus_def (k : ℕ) :
    SphereDiracMinus k = (HarmonicDiracMinus k).map sphereSpinorEval := by rfl

theorem mem_SphereDiracMinus_iff {k : ℕ} {φ : C(S3Point, ℂ × ℂ)} :
    φ ∈ SphereDiracMinus k ↔ ∃ x ∈ HarmonicDiracMinus k, sphereSpinorEval x = φ := by
  rw [SphereDiracMinus_def, Submodule.mem_map]

private lemma compact_integrable {u : S3Point → ℂ} (hu : Continuous u) :
    Integrable u sphereMeasure3 :=
  hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma biharmonicSpinor_zero_zero_neg_eigenspace_eq_bot :
    BiharmonicSpinor 0 0 ⊓
      LinearMap.ker (diracPolyOp + ((0 + 0 : ℕ) + 1 / 2 : ℂ) • LinearMap.id) = ⊥ := by
  rw [eq_bot_iff]; rintro x ⟨hx, hker⟩
  change x ∈ BiharmonicSpinor 0 0 at hx; rw [mem_BiharmonicSpinor_iff] at hx
  have hc (p : Poly4) (hp : p ∈ biharmonicSubmodule 2 0 0) :
      polyM1 p = 0 ∧ polyMp p = 0 ∧ polyMm p = 0 := by
    have hp0 : p.totalDegree = 0 := by
      by_cases h0 : p = 0 <;>
        simp [h0, (mem_biharmonicSubmodule_iff.mp hp).1.isHomogeneous.totalDegree]
    rw [totalDegree_eq_zero_iff_eq_C.mp hp0]; simp [polyM1_apply, polyMp_apply, polyMm_apply]
  have h1 := hc x.1 hx.1; have h2 := hc x.2 hx.2
  have hker' : diracPolyOp x + (1 / 2 : ℂ) • x = 0 := by simpa [LinearMap.mem_ker] using hker
  have hd : diracPolyOp x = (3 / 2 : ℂ) • x := by
    refine Prod.ext ?_ ?_ <;> simp [diracPolyOp_apply, h1.1, h1.2.2, h2.1, h2.2.1]
  rw [hd, show (3 / 2 : ℂ) • x + (1 / 2 : ℂ) • x = (2 : ℂ) • x by module] at hker'
  exact (smul_eq_zero.mp hker').resolve_left two_ne_zero

private lemma finiteDimensional_antidiag (K : ℕ) :
    FiniteDimensional ℂ ↥(⨆ p ∈ Finset.antidiagonal K, BiharmonicSpinor p.1 p.2) := by
  have hs (s : Finset (ℕ × ℕ)) : FiniteDimensional ℂ ↥(⨆ p ∈ s, BiharmonicSpinor p.1 p.2) := by
    induction s using Finset.induction with
    | empty =>
      rw [eq_bot_iff.mpr (iSup₂_le fun _ h ↦ False.elim (Finset.notMem_empty _ h))]
      infer_instance
    | @insert p s _ _ =>
      rw [Finset.iSup_insert]
      have : FiniteDimensional ℂ (BiharmonicSpinor p.1 p.2) := by
        rw [BiharmonicSpinor_def]
        exact Module.Finite.equiv ((biharmonicSubmodule 2 p.1 p.2).prodEquiv
          (biharmonicSubmodule 2 p.1 p.2)).symm
      exact Submodule.finiteDimensional_sup _ _
  exact hs _

private lemma finiteDimensional_map_sphereSpinorEval (S : Submodule ℂ PolySpinor)
    [FiniteDimensional ℂ S] : FiniteDimensional ℂ ↥(S.map sphereSpinorEval) := by
  rw [show S.map sphereSpinorEval = LinearMap.range (sphereSpinorEval.comp S.subtype) by
    ext x; simp [Submodule.mem_map]]
  exact LinearMap.finiteDimensional_range _

instance instFiniteDimensionalHarmonicDiracPlus (k : ℕ) :
    FiniteDimensional ℂ (HarmonicDiracPlus k) := by
  have := finiteDimensional_antidiag k; rw [HarmonicDiracPlus_def]
  exact Submodule.finiteDimensional_of_le inf_le_left

instance instFiniteDimensionalSphereDiracPlus (k : ℕ) :
    FiniteDimensional ℂ (SphereDiracPlus k) := by
  rw [SphereDiracPlus_def]; exact finiteDimensional_map_sphereSpinorEval _

instance instFiniteDimensionalHarmonicDiracMinus (k : ℕ) :
    FiniteDimensional ℂ (HarmonicDiracMinus k) := by
  have := finiteDimensional_antidiag (k + 1); rw [HarmonicDiracMinus_def]
  exact Submodule.finiteDimensional_of_le inf_le_left

instance instFiniteDimensionalSphereDiracMinus (k : ℕ) :
    FiniteDimensional ℂ (SphereDiracMinus k) := by
  rw [SphereDiracMinus_def]; exact finiteDimensional_map_sphereSpinorEval _

private def spinorL2Inner (f g : S3Point → ℂ × ℂ) : ℂ :=
  ∫ ζ, (star (f ζ).1 * (g ζ).1 + star (f ζ).2 * (g ζ).2) ∂sphereMeasure3

private lemma spinorL2Inner_int {f g : S3Point → ℂ × ℂ} (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun ζ ↦ star (f ζ).1 * (g ζ).1 + star (f ζ).2 * (g ζ).2) sphereMeasure3 :=
  compact_integrable (((continuous_star.comp (continuous_fst.comp hf)).mul
    (continuous_fst.comp hg)).add
    ((continuous_star.comp (continuous_snd.comp hf)).mul (continuous_snd.comp hg)))

private lemma spinorL2Inner_conj_symm (f g : S3Point → ℂ × ℂ) :
    star (spinorL2Inner f g) = spinorL2Inner g f := by
  simpa [spinorL2Inner, Complex.star_def, mul_comm] using (integral_conj (μ := sphereMeasure3)
    (f := fun ζ ↦ star (f ζ).1 * (g ζ).1 + star (f ζ).2 * (g ζ).2)).symm

private lemma spinorL2Inner_add_right {f g h : S3Point → ℂ × ℂ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    spinorL2Inner f (fun ζ ↦ g ζ + h ζ) = spinorL2Inner f g + spinorL2Inner f h := by
  simp only [spinorL2Inner, Prod.fst_add, Prod.snd_add, mul_add]
  rw [show (fun ζ ↦ star (f ζ).1 * (g ζ).1 + star (f ζ).1 * (h ζ).1 +
      (star (f ζ).2 * (g ζ).2 + star (f ζ).2 * (h ζ).2)) =
      fun ζ ↦ (star (f ζ).1 * (g ζ).1 + star (f ζ).2 * (g ζ).2) +
        (star (f ζ).1 * (h ζ).1 + star (f ζ).2 * (h ζ).2) by ext ζ; ring,
    integral_add (spinorL2Inner_int hf hg) (spinorL2Inner_int hf hh)]

private lemma spinorL2Inner_smul_right (c : ℂ) (f g : S3Point → ℂ × ℂ) :
    spinorL2Inner f (fun ζ ↦ c • g ζ) = c * spinorL2Inner f g := by
  simp only [spinorL2Inner, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

private lemma spinorL2Inner_sub_right {f g h : S3Point → ℂ × ℂ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    spinorL2Inner f (fun ζ ↦ g ζ - h ζ) = spinorL2Inner f g - spinorL2Inner f h := by
  have hadd := spinorL2Inner_add_right hf hg (hh.const_smul (-1 : ℂ))
  have hsm : spinorL2Inner f ((-1 : ℂ) • h) = -1 * spinorL2Inner f h :=
    spinorL2Inner_smul_right (-1 : ℂ) f h
  rw [show (fun ζ ↦ g ζ - h ζ) = fun ζ ↦ g ζ + ((-1 : ℂ) • h) ζ by
      ext ζ <;> simp [sub_eq_add_neg],
    hadd, hsm]; ring

private lemma spinorL2Inner_self_re_eq_zero_iff {f : S3Point → ℂ × ℂ} (hf : Continuous f) :
    (spinorL2Inner f f).re = 0 ↔ f = 0 := by
  refine ⟨fun hre ↦ ?_, fun h0 ↦ by subst h0; simp [spinorL2Inner]⟩
  have hr : ∫ ζ, (‖(f ζ).1‖ ^ 2 + ‖(f ζ).2‖ ^ 2) ∂sphereMeasure3 = 0 := by
    simpa [spinorL2Inner, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_add] using (integral_re (spinorL2Inner_int hf hf)).trans hre
  have hc : Continuous (fun ζ : S3Point ↦ ‖(f ζ).1‖ ^ 2 + ‖(f ζ).2‖ ^ 2) :=
    ((continuous_fst.comp hf).norm.pow 2).add ((continuous_snd.comp hf).norm.pow 2)
  have hall := (hc.ae_eq_iff_eq sphereMeasure3 continuous_const).mp
    ((integral_eq_zero_iff_of_nonneg (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hr)
  ext1 ζ; have hζ : ‖(f ζ).1‖ ^ 2 + ‖(f ζ).2‖ ^ 2 = 0 := congrFun hall ζ
  exact Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖(f ζ).2‖])))
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖(f ζ).1‖])))

private lemma exists_sub_orthog_of_finiteDimensional (S : Submodule ℂ C(S3Point, ℂ × ℂ))
    [FiniteDimensional ℂ S] {ψ : S3Point → ℂ × ℂ} (hψ : Continuous ψ) :
    ∃ φ ∈ S, ∀ y ∈ S, spinorL2Inner (ψ - φ) y = 0 := by
  let b := Module.finBasis ℂ S
  let mk (g : S3Point → ℂ × ℂ) : S := b.equivFun.symm (fun i ↦ spinorL2Inner (b i).val g)
  let T : S →ₗ[ℂ] S :=
    { toFun := fun x ↦ mk x.val
      map_add' := fun x y ↦ by dsimp [mk]; rw [← map_add]; congr 1; ext i; exact
        spinorL2Inner_add_right (b i).val.continuous x.val.continuous y.val.continuous
      map_smul' := fun c x ↦ by dsimp [mk]; rw [← map_smul]; congr 1; ext i; exact
        spinorL2Inner_smul_right c (b i).val x.val }
  have hspan (g : S3Point → ℂ × ℂ) (hg : Continuous g)
      (hi : ∀ i, spinorL2Inner (b i).val g = 0) (y : S) : spinorL2Inner y.val g = 0 := by
    have hs (s : Finset (Fin (Module.finrank ℂ S))) :
        spinorL2Inner (⇑((∑ i ∈ s, b.repr y i • b i : S).val)) g = 0 := by
      induction s using Finset.induction with
      | empty => simp [spinorL2Inner]
      | @insert i s his ih =>
        rw [Finset.sum_insert his, ← spinorL2Inner_conj_symm g _]
        have hbi : Continuous (fun ζ ↦ b.repr y i • (b i).val ζ) :=
          (b i).val.continuous.const_smul (b.repr y i)
        change star (spinorL2Inner g (fun ζ ↦ b.repr y i • (b i).val ζ +
          (∑ j ∈ s, b.repr y j • b j : S).val ζ)) = 0
        rw [spinorL2Inner_add_right hg hbi ((∑ j ∈ s, b.repr y j • b j : S).val).continuous,
          spinorL2Inner_smul_right, star_add, star_mul', spinorL2Inner_conj_symm g,
          spinorL2Inner_conj_symm g, hi i, ih]; simp
    simpa [b.sum_repr y] using hs Finset.univ
  have hT_inj : Function.Injective T := LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx ↦ by
    have h0 (i) : spinorL2Inner (b i).val x.val = 0 := by
      have h := congrArg (fun z ↦ b.equivFun z i) (LinearMap.mem_ker.mp hx)
      dsimp only [T, mk, LinearMap.coe_mk, AddHom.coe_mk] at h
      rwa [b.equivFun.apply_symm_apply, map_zero] at h
    rw [Submodule.mem_bot]
    exact Subtype.ext (ContinuousMap.ext fun ζ ↦ congrFun ((spinorL2Inner_self_re_eq_zero_iff
      x.val.continuous).mp (by rw [hspan x.val x.val.continuous h0 x, Complex.zero_re])) ζ))
  obtain ⟨φ, hφ⟩ := LinearMap.injective_iff_surjective.mp hT_inj (mk ψ)
  refine ⟨φ.val, φ.property, fun y hy ↦ ?_⟩
  have horth_i (i : Fin (Module.finrank ℂ S)) : spinorL2Inner (b i).val (ψ - φ.val) = 0 := by
    have hi := congrArg (fun z ↦ b.equivFun z i) hφ
    dsimp only [T, mk, LinearMap.coe_mk, AddHom.coe_mk] at hi
    rw [b.equivFun.apply_symm_apply, b.equivFun.apply_symm_apply] at hi
    exact (spinorL2Inner_sub_right (b i).val.continuous hψ φ.val.continuous).trans
      (sub_eq_zero.mpr hi.symm)
  rw [← spinorL2Inner_conj_symm (⟨y, hy⟩ : S).val (ψ - φ.val),
    hspan (ψ - φ.val) (hψ.sub φ.val.continuous) horth_i ⟨y, hy⟩, star_zero]

private lemma continuous_scalar_eq_zero_of_orthog_biharmonic {g : S3Point → ℂ} (hg : Continuous g)
    (horth : ∀ j k : ℕ, ∀ P ∈ biharmonicSubmodule 2 j k,
      ∫ ζ, star (g ζ) * complexSphereEval 2 P ζ ∂sphereMeasure3 = 0) : g = 0 := by
  let gRe : C(S3Point, ℝ) := ⟨fun ζ ↦ (g ζ).re, Complex.continuous_re.comp hg⟩
  let gIm : C(S3Point, ℝ) := ⟨fun ζ ↦ (g ζ).im, Complex.continuous_im.comp hg⟩
  have hre_im (Y : C(S3Point, ℝ))
      (hY : ∃ p : {q : ℕ × ℕ // q.1 ≤ q.2}, Y ∈ realFoldedBiharmonicSubmodule 2 p) :
      ∫ ζ, gRe ζ * Y ζ ∂sphereMeasure3 = 0 ∧ ∫ ζ, gIm ζ * Y ζ ∂sphereMeasure3 = 0 := by
    rcases hY with ⟨p, P, hP, rfl⟩
    have hint (Q : Poly4) :
        Integrable (fun ζ ↦ star (g ζ) * complexSphereEval 2 Q ζ) sphereMeasure3 :=
      compact_integrable ((continuous_star.comp hg).mul (complexSphereEval 2 Q).continuous)
    have hsum : ∫ ζ, (star (g ζ) * complexSphereEval 2 P ζ +
        star (g ζ) * complexSphereEval 2 (conjPoly 2 P) ζ) ∂sphereMeasure3 = 0 := by
      rw [integral_add (hint P) (hint (conjPoly 2 P)), horth p.val.1 p.val.2 P hP,
        horth p.val.2 p.val.1 _ (conjPoly_mem_biharmonicSubmodule hP), add_zero]
    have hpt (ζ : S3Point) :
        star (g ζ) * complexSphereEval 2 P ζ + star (g ζ) * complexSphereEval 2 (conjPoly 2 P) ζ =
          ((2 * (gRe ζ * reComplexSphereEval 2 P ζ) : ℝ) : ℂ) +
            (((-2) * (gIm ζ * reComplexSphereEval 2 P ζ) : ℝ) : ℂ) * Complex.I := by
      simp only [complexSphereEval_apply, evalComplexConj_conjPoly, reComplexSphereEval_apply,
        Complex.star_def, gRe, gIm, ContinuousMap.coe_mk]
      apply Complex.ext <;>
        simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring
    have hintR (u : S3Point → ℝ) (hu : Continuous u) :
        Integrable (fun ζ ↦ (u ζ : ℂ)) sphereMeasure3 :=
      (hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).ofReal
    have hiR := hintR (fun ζ ↦ 2 * (gRe ζ * reComplexSphereEval 2 P ζ))
      (continuous_const.mul (gRe.continuous.mul (reComplexSphereEval 2 P).continuous))
    have hiI := (hintR (fun ζ ↦ (-2) * (gIm ζ * reComplexSphereEval 2 P ζ))
      (continuous_const.mul (gIm.continuous.mul
        (reComplexSphereEval 2 P).continuous))).mul_const Complex.I
    simp_rw [hpt] at hsum
    rw [integral_add hiR hiI, integral_mul_const, integral_complex_ofReal,
      integral_complex_ofReal] at hsum
    have hr0 := congrArg Complex.re hsum; have hi0 := congrArg Complex.im hsum
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
      mul_one, zero_add, Complex.zero_re, Complex.zero_im, integral_const_mul] at hr0 hi0
    exact ⟨by linarith, by linarith⟩
  have hbot (h : C(S3Point, ℝ))
      (hh : ∀ p : {q : ℕ × ℕ // q.1 ≤ q.2}, ∀ Y ∈ realFoldedBiharmonicSubmodule 2 p,
        ∫ ζ, h ζ * Y ζ ∂sphereMeasure3 = 0) : h = 0 := by
    let hLp := ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℂ (Fin 2))).toSphere ℝ h
    have hmem : hLp ∈ (⨆ p : {q : ℕ × ℕ // q.1 ≤ q.2}, realFoldedBiharmonicLpSubmodule 2 p)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      have hle : (⨆ p : {q : ℕ × ℕ // q.1 ≤ q.2}, realFoldedBiharmonicLpSubmodule 2 p) ≤
          (Submodule.span ℝ ({hLp} : Set _))ᗮ := iSup_le fun p v hv ↦ by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        rcases mem_realFoldedBiharmonicLpSubmodule_iff.mp hv with ⟨Y, hY, rfl⟩
        rw [MeasureTheory.ContinuousMap.inner_toLp]; simpa [sphereMeasure3_def] using hh p Y hY
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hu)
    rw [orthogonal_iSup_realFoldedBiharmonicLpSubmodule_eq_bot, Submodule.mem_bot] at hmem
    exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) _ (hmem.trans (map_zero _).symm)
  ext ζ; exact Complex.ext
    (congrArg (fun f : C(S3Point, ℝ) ↦ f ζ) (hbot gRe fun p Y hY ↦ (hre_im Y ⟨p, hY⟩).1))
    (congrArg (fun f : C(S3Point, ℝ) ↦ f ζ) (hbot gIm fun p Y hY ↦ (hre_im Y ⟨p, hY⟩).2))

private lemma continuous_eq_zero_of_orthog_biharmonic {f : S3Point → ℂ × ℂ} (hf : Continuous f)
    (horth : ∀ j k : ℕ, ∀ x ∈ BiharmonicSpinor j k,
      spinorL2Inner f (sphereSpinorEval x) = 0) : f = 0 := by
  have hf1 := continuous_scalar_eq_zero_of_orthog_biharmonic (continuous_fst.comp hf)
    fun j k P hP ↦ by
      simpa [spinorL2Inner] using horth j k (P, 0) (mem_BiharmonicSpinor_iff.mpr ⟨hP, zero_mem _⟩)
  have hf2 := continuous_scalar_eq_zero_of_orthog_biharmonic (continuous_snd.comp hf)
    fun j k P hP ↦ by
      simpa [spinorL2Inner] using horth j k (0, P) (mem_BiharmonicSpinor_iff.mpr ⟨zero_mem _, hP⟩)
  ext1 ζ; exact Prod.ext (congrFun hf1 ζ) (congrFun hf2 ζ)

private lemma spinorL2Inner_eig_left {ψ φ : S3Point → ℂ × ℂ} {dψ : Fin 3 → S3Point → ℂ × ℂ}
    {lam : ℂ} (heig : ∀ ζ, diracDiffOp dψ ψ ζ = lam • ψ ζ) :
    ∫ ζ, (star (diracDiffOp dψ ψ ζ).1 * (φ ζ).1 +
        star (diracDiffOp dψ ψ ζ).2 * (φ ζ).2) ∂sphereMeasure3 =
      star lam * spinorL2Inner ψ φ := by
  simp_rw [heig, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, star_mul']
  rw [show (fun ζ ↦ star lam * star (ψ ζ).1 * (φ ζ).1 + star lam * star (ψ ζ).2 * (φ ζ).2) =
      fun ζ ↦ star lam * (star (ψ ζ).1 * (φ ζ).1 + star (ψ ζ).2 * (φ ζ).2) by ext ζ; ring,
    integral_const_mul]; rfl

private lemma spinorL2Inner_eigenvector_orthog {ψ : S3Point → ℂ × ℂ}
    {dψ : Fin 3 → S3Point → ℂ × ℂ} {lam μ : ℂ}
    (hψ_cont : Continuous ψ) (hdψ_cont : ∀ a, Continuous (dψ a))
    (hψ : HasFlowDeriv ψ dψ) (heig : ∀ ζ, diracDiffOp dψ ψ ζ = lam • ψ ζ)
    (hreal : star lam = lam) (hne : μ ≠ lam) {x : PolySpinor} (hx : diracPolyOp x = μ • x) :
    spinorL2Inner ψ (sphereSpinorEval x) = 0 := by
  have hsym := isSymmetric_diracDiffOp hψ_cont (sphereSpinorEval x).continuous hdψ_cont
    (fun a ↦ (sphereSpinorEval (spinorPolyFlowDeriv a x)).continuous)
    hψ (hasFlowDeriv_sphereSpinorEval x)
  have hL : ∫ ζ, (star (ψ ζ).1 * (diracDiffOp (fun a ↦ sphereSpinorEval
      (spinorPolyFlowDeriv a x)) (sphereSpinorEval x) ζ).1 +
      star (ψ ζ).2 * (diracDiffOp (fun a ↦ sphereSpinorEval
      (spinorPolyFlowDeriv a x)) (sphereSpinorEval x) ζ).2) ∂sphereMeasure3 =
      μ * spinorL2Inner ψ (sphereSpinorEval x) := by
    simp_rw [diracDiffOp_sphereSpinorEval, hx, map_smul, smul_apply]
    exact spinorL2Inner_smul_right μ ψ (sphereSpinorEval x)
  rw [hL, spinorL2Inner_eig_left heig, hreal] at hsym
  exact (mul_eq_zero.mp (by rw [sub_mul, hsym, sub_self])).resolve_left (sub_ne_zero.mpr hne)

private lemma diracDiffOp_eigenvector_real {ψ : S3Point → ℂ × ℂ} {dψ : Fin 3 → S3Point → ℂ × ℂ}
    {lam : ℂ} (hψ_cont : Continuous ψ) (hdψ_cont : ∀ a, Continuous (dψ a))
    (hψ : HasFlowDeriv ψ dψ) (hne : ψ ≠ 0) (heig : ∀ ζ, diracDiffOp dψ ψ ζ = lam • ψ ζ) :
    star lam = lam := by
  have hsym := isSymmetric_diracDiffOp hψ_cont hψ_cont hdψ_cont hdψ_cont hψ hψ
  have hL : ∫ ζ, (star (ψ ζ).1 * (diracDiffOp dψ ψ ζ).1 +
      star (ψ ζ).2 * (diracDiffOp dψ ψ ζ).2) ∂sphereMeasure3 = lam * spinorL2Inner ψ ψ := by
    simp_rw [heig]; exact spinorL2Inner_smul_right lam ψ ψ
  rw [hL, spinorL2Inner_eig_left heig] at hsym
  have hnn : spinorL2Inner ψ ψ ≠ 0 := fun h0 ↦ hne <|
    (spinorL2Inner_self_re_eq_zero_iff hψ_cont).mp (by rw [h0, Complex.zero_re])
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (star lam - lam) * spinorL2Inner ψ ψ = 0 by
    rw [sub_mul, ← hsym, sub_self])).resolve_right hnn)

private lemma diracPolyOp_eig_sq {j k : ℕ} {lam : ℂ} {x : PolySpinor}
    (hx : x ∈ BiharmonicSpinor j k) (hxeig : diracPolyOp x = lam • x) (hx0 : x ≠ 0) :
    lam - 1 / 2 = (j + k + 1 : ℂ) ∨ lam - 1 / 2 = -((j + k + 1 : ℂ)) := by
  have h' : diracZeroPolyOp x + (3 / 2 : ℂ) • x = lam • x := by
    simpa [diracPolyOp_def] using hxeig
  have h1 : (diracZeroPolyOp + (LinearMap.id : PolySpinor →ₗ[ℂ] PolySpinor)) x =
      (lam - 1 / 2) • x := by
    change diracZeroPolyOp x + x = _; rw [show diracZeroPolyOp x + x =
      (diracZeroPolyOp x + (3 / 2 : ℂ) • x) - (1 / 2 : ℂ) • x by module, h']; module
  have h2 : ((diracZeroPolyOp + (LinearMap.id : PolySpinor →ₗ[ℂ] PolySpinor)) ^ 2) x =
      (lam - 1 / 2) ^ 2 • x := by
    change (diracZeroPolyOp + (LinearMap.id : PolySpinor →ₗ[ℂ] PolySpinor))
      ((diracZeroPolyOp + (LinearMap.id : PolySpinor →ₗ[ℂ] PolySpinor)) x) = _
    rw [h1, map_smul, h1, smul_smul, sq]
  rw [diracZeroPolyOp_add_id_sq_mem_biharmonicSpinor hx, ← sub_eq_zero, ← sub_smul] at h2
  exact sq_eq_sq_iff_eq_or_eq_neg.mp
    (sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hx0)).symm

private lemma orthog_eigenspace_zero {φ : S3Point → ℂ × ℂ} {dφ : Fin 3 → S3Point → ℂ × ℂ}
    {lam : ℂ} (hφ_cont : Continuous φ) (hdφ_cont : ∀ a, Continuous (dφ a))
    (hφ : HasFlowDeriv φ dφ) (hφeig : ∀ ζ, diracDiffOp dφ φ ζ = lam • φ ζ)
    (hreal : star lam = lam)
    (hall : ∀ (j k : ℕ) (x : PolySpinor), x ∈ BiharmonicSpinor j k →
      diracPolyOp x = lam • x → spinorL2Inner φ (sphereSpinorEval x) = 0) : φ = 0 := by
  refine continuous_eq_zero_of_orthog_biharmonic hφ_cont fun j k x hx ↦ ?_
  rcases Submodule.mem_sup.mp ((biharmonicSpinor_eq_sup_eigenspaces j k).1 ▸ hx) with
    ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  have hx₁_eig : diracPolyOp x₁ = ((j + k : ℂ) + 3 / 2) • x₁ := by
    have := LinearMap.mem_ker.mp hx₁.2; rwa [LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] at this
  have hx₂_eig : diracPolyOp x₂ = (-((j + k : ℂ) + 1 / 2)) • x₂ := by
    have := LinearMap.mem_ker.mp hx₂.2; rwa [LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, add_eq_zero_iff_eq_neg, ← neg_smul] at this
  have h1 := if hμ : (j + k : ℂ) + 3 / 2 = lam then hall j k x₁ hx₁.1 (hμ ▸ hx₁_eig) else
    spinorL2Inner_eigenvector_orthog hφ_cont hdφ_cont hφ hφeig hreal hμ hx₁_eig
  have h2 := if hμ : -((j + k : ℂ) + 1 / 2) = lam then hall j k x₂ hx₂.1 (hμ ▸ hx₂_eig) else
    spinorL2Inner_eigenvector_orthog hφ_cont hdφ_cont hφ hφeig hreal hμ hx₂_eig
  rw [map_add, FunLike.coe_add]
  exact (spinorL2Inner_add_right hφ_cont (sphereSpinorEval x₁).continuous
    (sphereSpinorEval x₂).continuous).trans (by rw [h1, h2, add_zero])

/-- Every `C¹` eigenvector of `diracDiffOp` lies in `SphereDiracPlus k` (eigenvalue `k + 3/2`)
or `SphereDiracMinus k` (eigenvalue `-(k + 3/2)`). -/
theorem diracDiffOp_eigenvector_classification
    {ψ : S3Point → ℂ × ℂ} {dψ : Fin 3 → S3Point → ℂ × ℂ} {lam : ℂ}
    (hψ_cont : Continuous ψ) (hdψ_cont : ∀ a, Continuous (dψ a))
    (hψ : HasFlowDeriv ψ dψ) (hne : ψ ≠ 0)
    (heig : ∀ ζ, diracDiffOp dψ ψ ζ = lam • ψ ζ) :
    (∃ k : ℕ, lam = (k : ℂ) + 3 / 2 ∧
        (⟨ψ, hψ_cont⟩ : C(S3Point, ℂ × ℂ)) ∈ SphereDiracPlus k) ∨
      (∃ k : ℕ, lam = -((k : ℂ) + 3 / 2) ∧
        (⟨ψ, hψ_cont⟩ : C(S3Point, ℂ × ℂ)) ∈ SphereDiracMinus k) := by
  have hreal := diracDiffOp_eigenvector_real hψ_cont hdψ_cont hψ hne heig
  have hmem_sub (S : Submodule ℂ C(S3Point, ℂ × ℂ)) [FiniteDimensional ℂ S]
      (hS_eig : ∀ φ ∈ S, ∃ x : PolySpinor, diracPolyOp x = lam • x ∧ sphereSpinorEval x = φ)
      (hS_in : ∀ j k x, x ∈ BiharmonicSpinor j k → diracPolyOp x = lam • x →
        sphereSpinorEval x ∈ S) : (⟨ψ, hψ_cont⟩ : C(S3Point, ℂ × ℂ)) ∈ S := by
    obtain ⟨φ, hφ_mem, hφ_orth⟩ := exists_sub_orthog_of_finiteDimensional S hψ_cont
    rcases hS_eig φ hφ_mem with ⟨x₀, hx₀_eig, rfl⟩
    let dφ : Fin 3 → S3Point → ℂ × ℂ := fun a ↦ sphereSpinorEval (spinorPolyFlowDeriv a x₀)
    have hdiff_eig (ζ : S3Point) : diracDiffOp (dψ - dφ) (ψ - ⇑(sphereSpinorEval x₀)) ζ =
        lam • (ψ - ⇑(sphereSpinorEval x₀)) ζ := by
      have hd0 : diracDiffOp dφ (sphereSpinorEval x₀) ζ = lam • sphereSpinorEval x₀ ζ := by
        simp [dφ, diracDiffOp_sphereSpinorEval, hx₀_eig]
      have hlin : diracDiffOp (dψ - dφ) (ψ - ⇑(sphereSpinorEval x₀)) ζ =
          diracDiffOp dψ ψ ζ - diracDiffOp dφ (sphereSpinorEval x₀) ζ := by
        refine Prod.ext ?_ ?_ <;> simp only [diracDiffOp_fst, diracDiffOp_snd, Pi.sub_apply,
          Prod.fst_sub, Prod.snd_sub] <;> ring
      rw [hlin, heig ζ, hd0]; simp [smul_sub]
    have hdiff0 := orthog_eigenspace_zero (hψ_cont.sub (sphereSpinorEval x₀).continuous)
      (fun a ↦ (hdψ_cont a).sub (sphereSpinorEval (spinorPolyFlowDeriv a x₀)).continuous)
      (hψ.sub (hasFlowDeriv_sphereSpinorEval x₀)) hdiff_eig hreal
      (fun j k x hx hxeig ↦ hφ_orth (sphereSpinorEval x) (hS_in j k x hx hxeig))
    have hEq : sphereSpinorEval x₀ = ⟨ψ, hψ_cont⟩ :=
      ContinuousMap.ext fun ζ ↦ (sub_eq_zero.mp (congrFun hdiff0 ζ)).symm
    exact hEq ▸ hφ_mem
  by_cases hplus : ∃ k : ℕ, lam = (k : ℂ) + 3 / 2
  · rcases hplus with ⟨k₀, rfl⟩
    refine Or.inl ⟨k₀, rfl, hmem_sub (SphereDiracPlus k₀)
      (fun _ hφ ↦ let ⟨x, hx, he⟩ := mem_SphereDiracPlus_iff.mp hφ;
        ⟨x, (mem_HarmonicDiracPlus_iff.mp hx).2, he⟩)
      (fun j k x hx hxeig ↦ by
        by_cases hx0 : x = 0; · subst hx0; simp
        have hjk' : j + k = k₀ := by
          rcases diracPolyOp_eig_sq hx hxeig hx0 with h | h <;>
            have hre := congrArg Complex.re h <;> simp at hre
          · exact_mod_cast (by linarith : (j : ℝ) + k = k₀)
          · exfalso; linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg _,
              show (0 : ℝ) ≤ k from Nat.cast_nonneg _, show (0 : ℝ) ≤ k₀ from Nat.cast_nonneg _]
        exact mem_SphereDiracPlus_iff.mpr ⟨x, mem_HarmonicDiracPlus_iff.mpr
          ⟨Submodule.mem_iSup_of_mem (j, k)
            (Submodule.mem_iSup_of_mem (Finset.mem_antidiagonal.mpr hjk') hx), hxeig⟩, rfl⟩)⟩
  · by_cases hminus : ∃ k : ℕ, lam = -((k : ℂ) + 3 / 2)
    · rcases hminus with ⟨k₀, rfl⟩
      refine Or.inr ⟨k₀, rfl, hmem_sub (SphereDiracMinus k₀)
        (fun _ hφ ↦ let ⟨x, hx, he⟩ := mem_SphereDiracMinus_iff.mp hφ;
          ⟨x, (mem_HarmonicDiracMinus_iff.mp hx).2, he⟩)
        (fun j k x hx hxeig ↦ by
          by_cases hx0 : x = 0; · subst hx0; simp
          have hjk' : j + k = k₀ + 1 := by
            rcases diracPolyOp_eig_sq hx hxeig hx0 with h | h <;>
              have hre := congrArg Complex.re h <;> simp at hre
            · exfalso; linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg _,
                show (0 : ℝ) ≤ k from Nat.cast_nonneg _, show (0 : ℝ) ≤ k₀ from Nat.cast_nonneg _]
            · exact_mod_cast (by linarith : (j : ℝ) + k = k₀ + 1)
          exact mem_SphereDiracMinus_iff.mpr ⟨x, mem_HarmonicDiracMinus_iff.mpr
            ⟨Submodule.mem_iSup_of_mem (j, k)
              (Submodule.mem_iSup_of_mem (Finset.mem_antidiagonal.mpr hjk') hx), hxeig⟩, rfl⟩)⟩
    · exfalso; refine hne (orthog_eigenspace_zero hψ_cont hdψ_cont hψ heig hreal
        fun j k x hx hxeig ↦ ?_)
      by_cases hx0 : x = 0; · subst hx0; simp [spinorL2Inner]
      rcases diracPolyOp_eig_sq hx hxeig hx0 with h | h
      · exact (hplus ⟨j + k, by rw [sub_eq_iff_eq_add] at h; rw [h, Nat.cast_add]; ring⟩).elim
      · rcases Nat.eq_zero_or_pos (j + k) with h0 | hpos
        · obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 0 := ⟨by omega, by omega⟩
          have hxk : x ∈ BiharmonicSpinor 0 0 ⊓
              LinearMap.ker (diracPolyOp + ((0 + 0 : ℕ) + 1 / 2 : ℂ) • LinearMap.id) :=
            ⟨hx, LinearMap.mem_ker.mpr <| by
              have hlam : lam + (((0 + 0 : ℕ) : ℂ) + 1 / 2) = 0 := by
                rw [sub_eq_iff_eq_add] at h; rw [h]; simp; ring
              simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hxeig]
              rw [← add_smul, hlam, zero_smul]⟩
          rw [biharmonicSpinor_zero_zero_neg_eigenspace_eq_bot, Submodule.mem_bot] at hxk
          exact (hx0 hxk).elim
        · refine (hminus ⟨j + k - 1, ?_⟩).elim
          rw [sub_eq_iff_eq_add] at h; rw [h, Nat.cast_sub hpos, Nat.cast_add, Nat.cast_one]; ring

end DiracCompleteness

end SphereThreeDirac
