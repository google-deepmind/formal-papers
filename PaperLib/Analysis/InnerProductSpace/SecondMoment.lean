module

public import PaperLib.Analysis.InnerProductSpace.BlockPositivity
public import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bochner Second-Moment Operators, Hilbert Dual Inner Products, and Matrix Coordinates

This module provides reusable Hilbert-space operator infrastructure in four parts:

1. **Hilbert-space structure on real strong duals (`InnerProductSpace.StrongDual`)**:
   equips `StrongDual ℝ H` with its canonical Riesz-induced inner product (as a `scoped` instance
   preserving the existing normed space structure without typeclass diamonds), separability
   transfer, and mapped orthonormal bases `InnerProductSpace.StrongDual.hilbertBasis`.
2. **Matrix-coordinate $\ell^2$-isometry for Hilbert–Schmidt operators
   (`TauCeti.HilbertSchmidtOp.matrixEquiv`)**: identifies `TauCeti.HilbertSchmidtOp ℝ E F`
   isometrically with `ℓ²(ιF × ιE, ℝ)` relative to Hilbert bases of $E$ and $F$, together with
   unconditional series expansion of operator evaluation.
3. **Bochner second-moment and covariance operators (`MeasureTheory.secondMomentOp`,
   `MeasureTheory.covOp`)**: defines the rank-one Bochner integral
   $\Sigma_{U_1, U_2} = \int_\Omega U_1(\omega) \otimes U_2(\omega)\, d\mu(\omega)$ on
   $L^2(\Omega; E)$ over a finite measure space, establishing bilinear and symmetric properties,
   operator-norm continuity, Loewner positivity and congruence transfer
   $\Sigma_{L U} = L \Sigma_U L^\dagger$, and the Parseval energy trace series
   $\int_\Omega \langle L U_1, L U_2 \rangle\, d\mu = \sum'_k \langle L^\dagger b_k,
   \Sigma_{U_1, U_2} L^\dagger b_k \rangle$.
4. **Infinite-dimensional witnesses**: concrete non-vacuity and strict Loewner separation
   witnesses for `MeasureTheory.covOp` on $L^2(\mathrm{Bool}; \ell^2(\mathbb{N}, \mathbb{R}))$.

## Main declarations

* `InnerProductSpace.StrongDual.instInner`,
  `InnerProductSpace.StrongDual.instInnerProductSpace`,
  `InnerProductSpace.StrongDual.inner_eq_symm`,
  `InnerProductSpace.StrongDual.toDual_inner_left`,
  `InnerProductSpace.StrongDual.toDual_inner_right`,
  `InnerProductSpace.StrongDual.separableSpace`,
  `InnerProductSpace.StrongDual.hilbertBasis`: canonical Riesz inner product and basis transport on
  `StrongDual ℝ H`.
* `TauCeti.HilbertSchmidtOp.matrixEquiv`, `TauCeti.HilbertSchmidtOp.matrixEquiv_apply`,
  `TauCeti.HilbertSchmidtOp.hasSum_matrixEquiv_apply`: matrix-entry $\ell^2$-isometry and
  unconditional basis expansion for real Hilbert–Schmidt operators.
* `MeasureTheory.secondMomentOp`, `MeasureTheory.covOp`, `MeasureTheory.inner_secondMomentOp`,
  `MeasureTheory.inner_covOp_self`, `MeasureTheory.isPositive_covOp`, `MeasureTheory.covOp_nonneg`,
  `MeasureTheory.covOp_le_iff`, `MeasureTheory.norm_secondMomentOp_le`,
  `MeasureTheory.norm_covOp_sub_le`, `MeasureTheory.continuous_covOp`,
  `MeasureTheory.secondMomentOp_compLp`, `MeasureTheory.covOp_compLp`,
  `MeasureTheory.covOp_compLp_le_of_le`, `MeasureTheory.norm_sq_compLp_eq_tsum`,
  `MeasureTheory.integral_inner_compLp_eq_tsum`: Bochner second-moment operator calculus and
  Parseval trace identities.
* `MeasureTheory.exists_secondMomentOp_witness_lp`: nontrivial infinite-dimensional witness on
  $\ell^2(\mathbb{N}, \mathbb{R})$.

## References

* Philip Kennerberg, *An Extremal Reconstruction Principle under Covariance Domination*,
  arXiv:2602.03330 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal InnerProduct InnerProductSpace lp

/-! ### Part 1: Canonical Riesz inner product on `StrongDual ℝ H` -/

namespace InnerProductSpace.StrongDual

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Canonical Riesz-induced inner product on `StrongDual ℝ H` (scoped to avoid global instance
conflicts). -/
scoped instance instInner : Inner ℝ (StrongDual ℝ H) where
  inner x y := ⟪(InnerProductSpace.toDual ℝ H).symm x, (InnerProductSpace.toDual ℝ H).symm y⟫_ℝ

/-- Canonical Hilbert inner product space structure on `StrongDual ℝ H` induced by the Fréchet–Riesz
isometry `InnerProductSpace.toDual ℝ H`. -/
scoped instance instInnerProductSpace : InnerProductSpace ℝ (StrongDual ℝ H) where
  toNormedSpace := inferInstance
  norm_sq_eq_re_inner x := by
    change ‖x‖ ^ 2 = RCLike.re ⟪(InnerProductSpace.toDual ℝ H).symm x,
      (InnerProductSpace.toDual ℝ H).symm x⟫_ℝ
    rw [← norm_sq_eq_re_inner, LinearIsometryEquiv.norm_map]
  conj_inner_symm x y := inner_conj_symm _ _
  add_left x y z := by
    change ⟪(InnerProductSpace.toDual ℝ H).symm (x + y),
      (InnerProductSpace.toDual ℝ H).symm z⟫_ℝ = _
    rw [map_add, inner_add_left]
    rfl
  smul_left x y r := by
    change ⟪(InnerProductSpace.toDual ℝ H).symm (r • x),
      (InnerProductSpace.toDual ℝ H).symm y⟫_ℝ = _
    rw [map_smul, inner_smul_left]
    rfl

/-- Formula for the dual inner product in terms of `(InnerProductSpace.toDual ℝ H).symm`. -/
theorem inner_eq_symm (ℓ₁ ℓ₂ : StrongDual ℝ H) :
    ⟪ℓ₁, ℓ₂⟫_ℝ =
      ⟪(InnerProductSpace.toDual ℝ H).symm ℓ₁, (InnerProductSpace.toDual ℝ H).symm ℓ₂⟫_ℝ := by
  rfl

/-- Evaluation of the dual inner product against `InnerProductSpace.toDual ℝ H h` on the left. -/
@[scoped simp]
theorem toDual_inner_left (h : H) (ℓ : StrongDual ℝ H) :
    ⟪InnerProductSpace.toDual ℝ H h, ℓ⟫_ℝ = ℓ h := by
  rw [inner_eq_symm, LinearIsometryEquiv.symm_apply_apply, real_inner_comm,
    InnerProductSpace.toDual_symm_apply]

/-- Evaluation of the dual inner product against `InnerProductSpace.toDual ℝ H h` on the right. -/
@[scoped simp]
theorem toDual_inner_right (ℓ : StrongDual ℝ H) (h : H) :
    ⟪ℓ, InnerProductSpace.toDual ℝ H h⟫_ℝ = ℓ h := by
  rw [real_inner_comm, toDual_inner_left]

/-- If `H` is separable, then `StrongDual ℝ H` is separable. -/
theorem separableSpace [SeparableSpace H] : SeparableSpace (StrongDual ℝ H) :=
  (InnerProductSpace.toDual ℝ H).surjective.denseRange.separableSpace
    (InnerProductSpace.toDual ℝ H).continuous

/-- Transport a Hilbert basis of `H` to a Hilbert basis of `StrongDual ℝ H`. -/
def hilbertBasis {ι : Type*} (b : HilbertBasis ι ℝ H) :
    HilbertBasis ι ℝ (StrongDual ℝ H) :=
  HilbertBasis.ofRepr ((InnerProductSpace.toDual ℝ H).symm.trans b.repr)

/-- Definitional formula for `StrongDual.hilbertBasis`. -/
theorem hilbertBasis_def {ι : Type*} (b : HilbertBasis ι ℝ H) :
    hilbertBasis b = HilbertBasis.ofRepr ((InnerProductSpace.toDual ℝ H).symm.trans b.repr) := by
  rfl

@[simp]
theorem hilbertBasis_apply {ι : Type*} (b : HilbertBasis ι ℝ H) (i : ι) :
    hilbertBasis b i = InnerProductSpace.toDual ℝ H (b i) := by
  rfl

theorem inner_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℝ H) (i : ι)
    (ℓ : StrongDual ℝ H) :
    ⟪hilbertBasis b i, ℓ⟫_ℝ = ℓ (b i) := by
  rw [hilbertBasis_apply, toDual_inner_left]

end

end InnerProductSpace.StrongDual

/-! ### Part 2: Matrix-coordinate $\ell^2$-isometry for `TauCeti.HilbertSchmidtOp` -/

namespace TauCeti.HilbertSchmidtOp

section MatrixEquiv

variable {E F ιE ιF : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma lp_summable_norm_sq {ι G : Type*} [NormedAddCommGroup G] (f : ℓ²(ι, G)) :
    Summable (fun i : ι ↦ ‖f i‖ ^ 2) := by
  have h := (memℓp_gen_iff (p := 2) (by norm_num)).1 (lp.memℓp f)
  simpa using h

private lemma lp_norm_sq_eq_tsum {ι G : Type*} [NormedAddCommGroup G] (f : ℓ²(ι, G)) :
    ‖f‖ ^ 2 = ∑' i : ι, ‖f i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f

private lemma memℓp_matrixEquiv_toFun (bE : HilbertBasis ιE ℝ E) (bF : HilbertBasis ιF ℝ F)
    (T : HilbertSchmidtOp ℝ E F) :
    Memℓp (fun p : ιF × ιE ↦ ⟪bF p.1, T.toContinuousLinearMap (bE p.2)⟫_ℝ) 2 := by
  let g := (columnEquiv bE).symm T
  have hcol (ℓ : ιE) : Summable (fun k : ιF ↦ ‖⟪bF k, g ℓ⟫_ℝ‖ ^ 2) := by
    refine (lp_summable_norm_sq (bF.repr (g ℓ))).congr fun k ↦ ?_
    rw [bF.repr_apply_apply]
  have houter : Summable (fun ℓ : ιE ↦ ∑' k : ιF, ‖⟪bF k, g ℓ⟫_ℝ‖ ^ 2) := by
    refine (lp_summable_norm_sq g).congr fun ℓ ↦ ?_
    have hnorm : ∑' k : ιF, ‖⟪bF k, g ℓ⟫_ℝ‖ ^ 2 = ‖bF.repr (g ℓ)‖ ^ 2 := by
      rw [lp_norm_sq_eq_tsum (bF.repr (g ℓ))]
      refine tsum_congr fun k ↦ ?_
      rw [bF.repr_apply_apply]
    rw [hnorm, bF.repr.norm_map]
  have hswap : Summable (fun p : ιE × ιF ↦ ‖⟪bF p.2, g p.1⟫_ℝ‖ ^ 2) :=
    (summable_prod_of_nonneg (fun _ ↦ by positivity)).2 ⟨hcol, houter⟩
  have hprod : Summable (fun p : ιF × ιE ↦ ‖⟪bF p.1, g p.2⟫_ℝ‖ ^ 2) :=
    (Equiv.prodComm ιF ιE).summable_iff.2 hswap
  have hprod2 :
      Summable (fun p : ιF × ιE ↦ ‖⟪bF p.1, T.toContinuousLinearMap (bE p.2)⟫_ℝ‖ ^ 2) :=
    hprod.congr fun p ↦ by simp only [g, columnEquiv_symm_apply]
  refine (memℓp_gen_iff (p := 2) (by norm_num)).2 ?_
  rw [ENNReal.toReal_ofNat]
  refine hprod2.congr fun p ↦ ?_
  norm_num

private lemma memℓp_matrixEquiv_col (v : ℓ²(ιF × ιE, ℝ)) (ℓ : ιE) :
    Memℓp (fun k : ιF ↦ v (k, ℓ)) 2 := by
  have hcol : Summable (fun k : ιF ↦ ‖v (k, ℓ)‖ ^ 2) :=
    (lp_summable_norm_sq v).comp_injective (fun _ _ h ↦ (Prod.ext_iff.1 h).1)
  exact (memℓp_gen_iff (p := 2) (by norm_num)).2 (by simpa using hcol)

omit [CompleteSpace F] in
private lemma memℓp_matrixEquiv_outer (bF : HilbertBasis ιF ℝ F) (v : ℓ²(ιF × ιE, ℝ)) :
    Memℓp (fun ℓ : ιE ↦ bF.repr.symm ⟨fun k ↦ v (k, ℓ), memℓp_matrixEquiv_col v ℓ⟩) 2 := by
  refine (memℓp_gen_iff (p := 2) (by norm_num)).2 ?_
  have hswap : Summable (fun p : ιE × ιF ↦ ‖v (p.2, p.1)‖ ^ 2) :=
    (Equiv.prodComm ιE ιF).summable_iff.2 (lp_summable_norm_sq v)
  have houter := (summable_prod_of_nonneg (fun _ ↦ by positivity)).1 hswap |>.2
  refine houter.congr fun ℓ ↦ ?_
  let col : ℓ²(ιF, ℝ) := ⟨fun k ↦ v (k, ℓ), memℓp_matrixEquiv_col v ℓ⟩
  have hnorm : ‖bF.repr.symm col‖ = ‖col‖ := bF.repr.symm.norm_map col
  have hsq : ∑' k : ιF, ‖v (k, ℓ)‖ ^ 2 = ‖bF.repr.symm col‖ ^ 2 := by
    rw [hnorm, lp_norm_sq_eq_tsum col]
    simp only [col, lp.coe_mk]
  have hrpow : ‖bF.repr.symm col‖ ^ (2 : ℝ) = ‖bF.repr.symm col‖ ^ 2 := by norm_num
  change (∑' y : ιF, ‖v (y, ℓ)‖ ^ 2) = ‖bF.repr.symm col‖ ^ (2 : ℝ)
  rw [hrpow, ← hsq]

/-- Matrix-coordinate linear isometric equivalence
$\mathcal{L}_2(E, F) \simeq_{\ell i} \ell^2(\iota_F \times \iota_E, \mathbb{R})$ relative to
Hilbert bases `bE` of `E` and `bF` of `F`, mapping $T$ to
$(k, \ell) \mapsto \langle T(b^E_\ell), b^F_k \rangle_{\mathbb{R}}$. -/
def matrixEquiv (bE : HilbertBasis ιE ℝ E) (bF : HilbertBasis ιF ℝ F) :
    HilbertSchmidtOp ℝ E F ≃ₗᵢ[ℝ] ℓ²(ιF × ιE, ℝ) where
  toFun T := ⟨fun p : ιF × ιE ↦ ⟪bF p.1, T.toContinuousLinearMap (bE p.2)⟫_ℝ,
    memℓp_matrixEquiv_toFun bE bF T⟩
  invFun v := columnEquiv bE
    ⟨fun ℓ ↦ bF.repr.symm ⟨fun k ↦ v (k, ℓ), memℓp_matrixEquiv_col v ℓ⟩,
      memℓp_matrixEquiv_outer bF v⟩
  map_add' T₁ T₂ := by
    refine lp.ext (funext fun ⟨k, ℓ⟩ ↦ ?_)
    change ⟪bF k, (T₁.toContinuousLinearMap + T₂.toContinuousLinearMap) (bE ℓ)⟫_ℝ = _
    rw [add_apply, inner_add_right]
    rfl
  map_smul' c T := by
    refine lp.ext (funext fun ⟨k, ℓ⟩ ↦ ?_)
    change ⟪bF k, (c • T.toContinuousLinearMap) (bE ℓ)⟫_ℝ = _
    rw [smul_apply, inner_smul_right]
    rfl
  left_inv T := by
    let v₀ : ℓ²(ιF × ιE, ℝ) :=
      ⟨fun p : ιF × ιE ↦ ⟪bF p.1, T.toContinuousLinearMap (bE p.2)⟫_ℝ,
        memℓp_matrixEquiv_toFun bE bF T⟩
    have hg : (⟨fun ℓ ↦ bF.repr.symm ⟨fun k ↦ v₀ (k, ℓ), memℓp_matrixEquiv_col v₀ ℓ⟩,
        memℓp_matrixEquiv_outer bF v₀⟩ : ℓ²(ιE, F)) = (columnEquiv bE).symm T := by
      refine lp.ext (funext fun ℓ ↦ ?_)
      have hcol_eq : (⟨fun k ↦ v₀ (k, ℓ), memℓp_matrixEquiv_col v₀ ℓ⟩ : ℓ²(ιF, ℝ)) =
          bF.repr (T.toContinuousLinearMap (bE ℓ)) := by
        refine lp.ext (funext fun k ↦ ?_)
        exact (bF.repr_apply_apply (T.toContinuousLinearMap (bE ℓ)) k).symm
      rw [lp.coe_mk, hcol_eq, bF.repr.symm_apply_apply]
      rfl
    change columnEquiv bE ⟨fun ℓ ↦ bF.repr.symm ⟨fun k ↦ v₀ (k, ℓ),
      memℓp_matrixEquiv_col v₀ ℓ⟩, memℓp_matrixEquiv_outer bF v₀⟩ = T
    rw [hg, (columnEquiv bE).apply_symm_apply T]
  right_inv v := by
    refine lp.ext (funext fun ⟨k, ℓ⟩ ↦ ?_)
    change ⟪bF k, (columnEquiv bE
      ⟨fun ℓ' ↦ bF.repr.symm ⟨fun k' ↦ v (k', ℓ'), memℓp_matrixEquiv_col v ℓ'⟩,
        memℓp_matrixEquiv_outer bF v⟩).toContinuousLinearMap (bE ℓ)⟫_ℝ = v (k, ℓ)
    rw [toContinuousLinearMap_columnEquiv, bE.columnOperator_apply_self,
      ← bF.repr_apply_apply]
    simp only [lp.coe_mk, bF.repr.apply_symm_apply]
  norm_map' T := by
    let g := (columnEquiv bE).symm T
    let v₀ : ℓ²(ιF × ιE, ℝ) :=
      ⟨fun p : ιF × ιE ↦ ⟪bF p.1, T.toContinuousLinearMap (bE p.2)⟫_ℝ,
        memℓp_matrixEquiv_toFun bE bF T⟩
    have hg_norm : ‖g‖ = ‖T‖ := (columnEquiv bE).symm.norm_map T
    change ‖v₀‖ = ‖T‖
    rw [← hg_norm, ← sq_eq_sq₀ (norm_nonneg v₀) (norm_nonneg g),
      lp_norm_sq_eq_tsum v₀, lp_norm_sq_eq_tsum g]
    have hswap0 : Summable (fun p : ιF × ιE ↦ ‖⟪bF p.1, g p.2⟫_ℝ‖ ^ 2) :=
      (lp_summable_norm_sq v₀).congr fun p ↦ by
        simp only [v₀, g, columnEquiv_symm_apply, lp.coe_mk]
    have hswap : Summable (fun p : ιE × ιF ↦ ‖⟪bF p.2, g p.1⟫_ℝ‖ ^ 2) :=
      (Equiv.prodComm ιE ιF).summable_iff.2 hswap0
    have hrow (ℓ : ιE) : Summable (fun k : ιF ↦ ‖⟪bF k, g ℓ⟫_ℝ‖ ^ 2) := by
      refine (lp_summable_norm_sq (bF.repr (g ℓ))).congr fun k ↦ ?_
      rw [bF.repr_apply_apply]
    have hcongr : (∑' c : ιE × ιF, ‖⟪bF c.2, g c.1⟫_ℝ‖ ^ 2) =
        ∑' p : ιF × ιE, ‖⟪bF p.1, g p.2⟫_ℝ‖ ^ 2 := by
      rw [← (Equiv.prodComm ιE ιF).tsum_eq]
      rfl
    have hprod : (∑' c : ιE × ιF, ‖⟪bF c.2, g c.1⟫_ℝ‖ ^ 2) =
        ∑' a : ιE, ∑' b : ιF, ‖⟪bF b, g a⟫_ℝ‖ ^ 2 :=
      hswap.tsum_prod' hrow
    have hg_eq : (∑' p : ιF × ιE, ‖v₀ p‖ ^ 2) =
        ∑' p : ιF × ιE, ‖⟪bF p.1, g p.2⟫_ℝ‖ ^ 2 := rfl
    rw [hg_eq, ← hcongr, hprod]
    refine tsum_congr fun ℓ ↦ ?_
    rw [← bF.repr.norm_map (g ℓ), lp_norm_sq_eq_tsum (bF.repr (g ℓ))]
    refine tsum_congr fun k ↦ ?_
    rw [bF.repr_apply_apply]

/-- Entry evaluation of `HilbertSchmidtOp.matrixEquiv bE bF T (k, ℓ)`:
equals `⟪T.toContinuousLinearMap (bE ℓ), bF k⟫_ℝ`. -/
@[simp]
theorem matrixEquiv_apply (bE : HilbertBasis ιE ℝ E) (bF : HilbertBasis ιF ℝ F)
    (T : HilbertSchmidtOp ℝ E F) (p : ιF × ιE) :
    matrixEquiv bE bF T p = ⟪T.toContinuousLinearMap (bE p.2), bF p.1⟫_ℝ :=
  real_inner_comm _ _

/-- Action of `(matrixEquiv bE bF).symm v` on a basis vector `bE ℓ` expanded in `bF`. -/
theorem matrixEquiv_symm_inner_basis (bE : HilbertBasis ιE ℝ E) (bF : HilbertBasis ιF ℝ F)
    (v : ℓ²(ιF × ιE, ℝ)) (k : ιF) (ℓ : ιE) :
    ⟪bF k, ((matrixEquiv bE bF).symm v).toContinuousLinearMap (bE ℓ)⟫_ℝ = v (k, ℓ) := by
  rw [real_inner_comm]
  exact (matrixEquiv_apply bE bF ((matrixEquiv bE bF).symm v) (k, ℓ)).symm.trans
    (congr_arg (fun w : ℓ²(ιF × ιE, ℝ) ↦ w (k, ℓ)) ((matrixEquiv bE bF).apply_symm_apply v))

private lemma tsum_mul_sq_le_tsum_sq_mul_tsum_sq {α : Type*} {f g : α → ℝ}
    (hf : Summable (fun a ↦ f a ^ 2)) (hg : Summable (fun a ↦ g a ^ 2)) :
    (∑' a, f a * g a) ^ 2 ≤ (∑' a, f a ^ 2) * (∑' a, g a ^ 2) := by
  let u : ℓ²(α, ℝ) := ⟨f, (memℓp_gen_iff (p := 2) (by norm_num)).2 (by simpa using hf)⟩
  let w : ℓ²(α, ℝ) := ⟨g, (memℓp_gen_iff (p := 2) (by norm_num)).2 (by simpa using hg)⟩
  have hcs := abs_real_inner_le_norm u w
  have hsq : ⟪u, w⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← sq_abs]
    calc |⟪u, w⟫_ℝ| ^ 2 ≤ (‖u‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = ‖u‖ ^ 2 * ‖w‖ ^ 2 := mul_pow _ _ _
  have hin : ⟪u, w⟫_ℝ = ∑' a, f a * g a := by
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun a ↦ ?_
    simp [u, w, mul_comm]
  have hu : ‖u‖ ^ 2 = ∑' a, f a ^ 2 := by
    rw [lp_norm_sq_eq_tsum]
    simp [u]
  have hw : ‖w‖ ^ 2 = ∑' a, g a ^ 2 := by
    rw [lp_norm_sq_eq_tsum]
    simp [w]
  rwa [hin, hu, hw] at hsq

private lemma hilbertBasis_hasSum_sq_inner {G ι : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (b : HilbertBasis ι ℝ G) (x : G) :
    HasSum (fun i : ι ↦ ⟪b i, x⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
  have h : HasSum (fun i : ι ↦ ⟪b i, x⟫_ℝ ^ 2) ⟪x, x⟫_ℝ :=
    (b.hasSum_inner_mul_inner x x).congr_fun fun i ↦ by
      rw [real_inner_comm x (b i), sq]
  rwa [real_inner_self_eq_norm_sq] at h

/-- Unconditional basis series expansion of `T.toContinuousLinearMap x` over `ιF × ιE`:
`T x = ∑' (k, ℓ), (matrixEquiv bE bF T (k, ℓ) * ⟪bE ℓ, x⟫_ℝ) • bF k`. -/
theorem hasSum_matrixEquiv_apply (bE : HilbertBasis ιE ℝ E) (bF : HilbertBasis ιF ℝ F)
    (T : HilbertSchmidtOp ℝ E F) (x : E) :
    HasSum
      (fun p : ιF × ιE ↦ (matrixEquiv bE bF T p * ⟪bE p.2, x⟫_ℝ) • bF p.1)
      (T.toContinuousLinearMap x) := by
  classical
  let v := matrixEquiv bE bF T
  have hv_sum : Summable (fun p : ιF × ιE ↦ v p ^ 2) := by
    simpa using lp_summable_norm_sq v
  have hx_has : HasSum (fun ℓ : ιE ↦ ⟪bE ℓ, x⟫_ℝ ^ 2) (‖x‖ ^ 2) :=
    hilbertBasis_hasSum_sq_inner bE x
  have hx_sum : Summable (fun ℓ : ιE ↦ ⟪bE ℓ, x⟫_ℝ ^ 2) := hx_has.summable
  have hx_tsum : ∑' ℓ : ιE, ⟪bE ℓ, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := hx_has.tsum_eq
  have hcoeff_k (k : ιF) :
      HasSum (fun ℓ : ιE ↦ v (k, ℓ) * ⟪bE ℓ, x⟫_ℝ)
        ⟪bF k, T.toContinuousLinearMap x⟫_ℝ := by
    have hx_repr : HasSum (fun ℓ : ιE ↦ ⟪bE ℓ, x⟫_ℝ • bE ℓ) x := by
      simpa only [bE.repr_apply_apply] using bE.hasSum_repr x
    have hTx : HasSum (fun ℓ : ιE ↦ ⟪bE ℓ, x⟫_ℝ • T.toContinuousLinearMap (bE ℓ))
        (T.toContinuousLinearMap x) := by
      have hmap := hx_repr.mapL T.toContinuousLinearMap
      exact hmap.congr_fun fun ℓ ↦ (map_smul T.toContinuousLinearMap ⟪bE ℓ, x⟫_ℝ (bE ℓ)).symm
    have hinner := hTx.mapL (innerSL ℝ (bF k))
    refine hinner.congr_fun fun ℓ ↦ ?_
    symm
    calc ((innerSL ℝ (bF k)) (⟪bE ℓ, x⟫_ℝ • T.toContinuousLinearMap (bE ℓ)))
        = ⟪bF k, ⟪bE ℓ, x⟫_ℝ • T.toContinuousLinearMap (bE ℓ)⟫_ℝ := rfl
      _ = ⟪T.toContinuousLinearMap (bE ℓ), bF k⟫_ℝ * ⟪bE ℓ, x⟫_ℝ := by
            rw [inner_smul_right, real_inner_comm (bF k), mul_comm]
      _ = v (k, ℓ) * ⟪bE ℓ, x⟫_ℝ := by
            rw [matrixEquiv_apply bE bF T (k, ℓ)]
  have ht : Tendsto
      (fun S : Finset (ιF × ιE) ↦ ∑ p ∈ S, (v p * ⟪bE p.2, x⟫_ℝ) • bF p.1)
      atTop (𝓝 (T.toContinuousLinearMap x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε ^ 2 / (2 * (‖x‖ ^ 2 + 1))
    have hδ : 0 < δ := by positivity
    have htend : Tendsto
        (fun S : Finset (ιF × ιE) ↦ ∑' p : {p : ιF × ιE // p ∉ S}, v p.val ^ 2)
        atTop (𝓝 0) := by
      have h0 : (∑' p : ιF × ιE, v p ^ 2) - ∑' p : ιF × ιE, v p ^ 2 = 0 := sub_self _
      have hsub : Tendsto (fun S : Finset (ιF × ιE) ↦
          (∑' p : ιF × ιE, v p ^ 2) - ∑ p ∈ S, v p ^ 2) atTop (𝓝 0) :=
        h0 ▸ ((tendsto_const_nhds (x := ∑' p : ιF × ιE, v p ^ 2)).sub hv_sum.hasSum)
      refine hsub.congr fun S ↦ ?_
      have hsplit := hv_sum.sum_add_tsum_subtype_compl S
      linarith
    have hev : ∀ᶠ S : Finset (ιF × ιE) in atTop,
        (∑' p : {p : ιF × ιE // p ∉ S}, v p.val ^ 2) < δ :=
      htend.eventually (gt_mem_nhds hδ)
    obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.1 hev
    refine ⟨F₀, fun S hS ↦ ?_⟩
    let yS : F := ∑ p ∈ S, (v p * ⟪bE p.2, x⟫_ℝ) • bF p.1
    change dist yS (T.toContinuousLinearMap x) < ε
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le,
      ← (hilbertBasis_hasSum_sq_inner bF (yS - T.toContinuousLinearMap x)).tsum_eq]
    let rem : ιF × ιE → ℝ := fun p ↦ if p ∈ S then 0 else v p ^ 2
    have hrem_nonneg (p : ιF × ιE) : 0 ≤ rem p := by
      by_cases hp : p ∈ S
      · simp [rem, hp]
      · simp [rem, hp, sq_nonneg]
    have hrem_sum : Summable rem :=
      hv_sum.of_nonneg_of_le hrem_nonneg fun p ↦ by
        by_cases hp : p ∈ S
        · simp [rem, hp, sq_nonneg]
        · simp [rem, hp]
    have hrem_tsum : ∑' p : ιF × ιE, rem p =
        ∑' p : {p : ιF × ιE // p ∉ S}, v p.val ^ 2 := by
      rw [← tsum_subtype_eq_of_support_subset (s := {p | p ∉ S})]
      · refine tsum_congr fun ⟨p, hp⟩ ↦ ?_
        have hp' : p ∉ S := hp
        simp [rem, hp']
      · intro p hp hpS
        have hzero : rem p = 0 := by simp [rem, hpS]
        exact hp hzero
    have hrow_sum (k : ιF) : Summable (fun ℓ : ιE ↦ rem (k, ℓ)) :=
      hrem_sum.comp_injective (fun ℓ₁ ℓ₂ h ↦ by simpa using h)
    have hk_bound (k : ιF) :
        ⟪bF k, yS - T.toContinuousLinearMap x⟫_ℝ ^ 2 ≤
          (∑' ℓ : ιE, rem (k, ℓ)) * ‖x‖ ^ 2 := by
      let Sk : Finset ιE := (S.filter (fun p ↦ p.1 = k)).image Prod.snd
      have hySk : ⟪bF k, yS⟫_ℝ = ∑ ℓ ∈ Sk, v (k, ℓ) * ⟪bE ℓ, x⟫_ℝ := by
        rw [inner_sum]
        have h1 : ∀ p ∈ S, ⟪bF k, (v p * ⟪bE p.2, x⟫_ℝ) • bF p.1⟫_ℝ =
            if p.1 = k then v p * ⟪bE p.2, x⟫_ℝ else 0 := by
          intro p _
          have horth : ⟪bF k, bF p.1⟫_ℝ = if k = p.1 then 1 else 0 :=
            orthonormal_iff_ite.1 bF.orthonormal k p.1
          rw [inner_smul_right, horth]
          by_cases hpk : p.1 = k
          · subst hpk; simp
          · have hne : k ≠ p.1 := Ne.symm hpk
            simp [hpk, hne]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
        refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
        · intro p hp
          exact Finset.mem_image_of_mem _ hp
        · intro p₁ hp₁ p₂ hp₂ h2
          rw [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
        · intro ℓ hℓ
          rcases Finset.mem_image.1 hℓ with ⟨p, hp, rfl⟩
          exact ⟨p, hp, rfl⟩
        · intro p hp
          rw [Finset.mem_filter] at hp
          rcases hp with ⟨_, rfl⟩
          rfl
      have hsub : ⟪bF k, yS - T.toContinuousLinearMap x⟫_ℝ =
          - ∑' ℓ : {ℓ : ιE // ℓ ∉ Sk}, v (k, ℓ.val) * ⟪bE ℓ.val, x⟫_ℝ := by
        rw [inner_sub_right, hySk, ← (hcoeff_k k).tsum_eq,
          ← (hcoeff_k k).summable.sum_add_tsum_subtype_compl Sk]
        ring
      rw [hsub, neg_sq]
      have hv_k_sub : Summable (fun ℓ : {ℓ : ιE // ℓ ∉ Sk} ↦ v (k, ℓ.val) ^ 2) :=
        (hv_sum.comp_injective (fun ℓ₁ ℓ₂ h ↦ by simpa using h)).subtype _
      have hx_sub : Summable (fun ℓ : {ℓ : ιE // ℓ ∉ Sk} ↦ ⟪bE ℓ.val, x⟫_ℝ ^ 2) :=
        hx_sum.subtype _
      have hcs := tsum_mul_sq_le_tsum_sq_mul_tsum_sq hv_k_sub hx_sub
      have htsum_v : (∑' ℓ : {ℓ : ιE // ℓ ∉ Sk}, v (k, ℓ.val) ^ 2) =
          ∑' ℓ : ιE, rem (k, ℓ) := by
        rw [← tsum_subtype_eq_of_support_subset (s := {ℓ | ℓ ∉ Sk})]
        · refine tsum_congr fun ⟨ℓ, hℓ⟩ ↦ ?_
          have hkℓ : (k, ℓ) ∉ S := fun hmem ↦
            hℓ (Finset.mem_image.2 ⟨(k, ℓ), Finset.mem_filter.2 ⟨hmem, rfl⟩, rfl⟩)
          simp [rem, hkℓ]
        · intro ℓ hℓ hmem
          rcases Finset.mem_image.1 hmem with ⟨p, hp, rfl⟩
          rw [Finset.mem_filter] at hp
          rcases hp with ⟨hpS, rfl⟩
          have hzero : rem (p.1, p.2) = 0 := by simp [rem, hpS]
          exact hℓ hzero
      have htsum_x : (∑' ℓ : {ℓ : ιE // ℓ ∉ Sk}, ⟪bE ℓ.val, x⟫_ℝ ^ 2) ≤ ‖x‖ ^ 2 := by
        rw [← hx_tsum]
        refine Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) fun F ↦ ?_
        have himg : ∑ ℓ ∈ F, ⟪bE ℓ.val, x⟫_ℝ ^ 2 =
            ∑ ℓ ∈ F.image Subtype.val, ⟪bE ℓ, x⟫_ℝ ^ 2 :=
          (Finset.sum_image (f := fun ℓ : ιE ↦ ⟪bE ℓ, x⟫_ℝ ^ 2)
            (fun a _ b _ h ↦ Subtype.ext h)).symm
        rw [himg]
        exact hx_sum.sum_le_tsum (F.image Subtype.val) (fun _ _ ↦ sq_nonneg _)
      rw [htsum_v] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left htsum_x (tsum_nonneg fun ℓ ↦ hrem_nonneg (k, ℓ)))
    have hsum_k : Summable (fun k : ιF ↦ (∑' ℓ : ιE, rem (k, ℓ)) * ‖x‖ ^ 2) :=
      ((summable_prod_of_nonneg hrem_nonneg).1 hrem_sum).2.mul_right _
    have hF : (∑' p : {p : ιF × ιE // p ∉ S}, v p.val ^ 2) ≤ δ := le_of_lt (hF₀ S hS)
    have hprod_rem : (∑' p : ιF × ιE, rem p) = ∑' k : ιF, ∑' ℓ : ιE, rem (k, ℓ) :=
      hrem_sum.tsum_prod' hrow_sum
    calc ∑' k : ιF, ⟪bF k, yS - T.toContinuousLinearMap x⟫_ℝ ^ 2
        ≤ ∑' k : ιF, (∑' ℓ : ιE, rem (k, ℓ)) * ‖x‖ ^ 2 :=
          ((hilbertBasis_hasSum_sq_inner bF _).summable.tsum_le_tsum hk_bound hsum_k)
      _ = (∑' k : ιF, ∑' ℓ : ιE, rem (k, ℓ)) * ‖x‖ ^ 2 := tsum_mul_right
      _ = (∑' p : ιF × ιE, rem p) * ‖x‖ ^ 2 := by rw [← hprod_rem]
      _ = (∑' p : {p : ιF × ιE // p ∉ S}, v p.val ^ 2) * ‖x‖ ^ 2 := by rw [hrem_tsum]
      _ ≤ δ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hF (sq_nonneg _)
      _ < ε ^ 2 := by
          dsimp [δ]
          have h1 : ‖x‖ ^ 2 < 2 * (‖x‖ ^ 2 + 1) := by linarith [sq_nonneg ‖x‖]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          exact mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hε)
  exact ht

end MatrixEquiv

end TauCeti.HilbertSchmidtOp

/-! ### Part 3: Bochner second-moment and covariance operators on $L^2(\Omega; E)$ -/

namespace MeasureTheory

section RankOneHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_rankOneCLM (x y : E) :
    ‖(innerSL ℝ y).smulRight x‖ = ‖x‖ * ‖y‖ := by
  rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]

private lemma continuous_rankOne_real :
    Continuous (fun p : E × E ↦ (innerSL ℝ p.2).smulRight p.1) := by
  rw [Metric.continuous_iff]
  intro ⟨x₀, y₀⟩ ε hε
  let M : ℝ := max (‖x₀‖ + 1) (‖y₀‖ + 1)
  have hM : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨min 1 (ε / (2 * M)), lt_min one_pos (by positivity), fun ⟨x, y⟩ hdist ↦ ?_⟩
  have hx : ‖x - x₀‖ < min 1 (ε / (2 * M)) :=
    (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, dist_eq_norm] using hdist)
  have hy : ‖y - y₀‖ < min 1 (ε / (2 * M)) :=
    (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq, dist_eq_norm] using hdist)
  have hx1 : ‖x‖ ≤ M := by
    have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (x - x₀) x₀
    have hle1 : ‖x - x₀‖ ≤ 1 := hx.le.trans (min_le_left _ _)
    exact (by linarith : ‖x‖ ≤ ‖x₀‖ + 1).trans (le_max_left _ _)
  have hy0 : ‖y₀‖ ≤ M := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  have hsub :
      (innerSL ℝ y).smulRight x - (innerSL ℝ y₀).smulRight x₀ =
        (innerSL ℝ y₀).smulRight (x - x₀) + (innerSL ℝ (y - y₀)).smulRight x := by
    ext z
    simp only [sub_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [dist_eq_norm, hsub]
  calc ‖(innerSL ℝ y₀).smulRight (x - x₀) + (innerSL ℝ (y - y₀)).smulRight x‖
      ≤ ‖(innerSL ℝ y₀).smulRight (x - x₀)‖ + ‖(innerSL ℝ (y - y₀)).smulRight x‖ :=
        norm_add_le _ _
    _ = ‖x - x₀‖ * ‖y₀‖ + ‖x‖ * ‖y - y₀‖ := by
        rw [norm_rankOneCLM, norm_rankOneCLM]
    _ ≤ ‖x - x₀‖ * M + M * ‖y - y₀‖ := add_le_add
        (mul_le_mul_of_nonneg_left hy0 (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hx1 (norm_nonneg _))
    _ < (ε / (2 * M)) * M + M * (ε / (2 * M)) := add_lt_add
        (mul_lt_mul_of_pos_right (hx.trans_le (min_le_right _ _)) hM)
        (mul_lt_mul_of_pos_left (hy.trans_le (min_le_right _ _)) hM)
    _ = ε := by field_simp; ring

end RankOneHelpers

section SecondMoment

variable {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bochner integrability of `ω ↦ (innerSL ℝ (U₂ ω)).smulRight (U₁ ω)`
for `U₁, U₂ : Lp E 2 μ`. -/
theorem integrable_rankOne (U₁ U₂ : Lp E 2 μ) :
    Integrable (fun ω ↦ (innerSL ℝ (U₂ ω)).smulRight (U₁ ω)) μ := by
  have hae : AEStronglyMeasurable
      (fun ω ↦ (innerSL ℝ (U₂ ω)).smulRight (U₁ ω)) μ :=
    (continuous_rankOne_real (E := E)).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable U₁).prodMk (Lp.aestronglyMeasurable U₂))
  refine Integrable.mono' ((Lp.memLp U₁).norm.integrable_mul (Lp.memLp U₂).norm) hae ?_
  filter_upwards with ω
  change ‖(innerSL ℝ (U₂ ω)).smulRight (U₁ ω)‖ ≤ ‖U₁ ω‖ * ‖U₂ ω‖
  rw [norm_rankOneCLM]

/-- Bochner **second-moment operator** of two $L^2(\Omega; E)$ elements:
$\Sigma_{U_1, U_2} =
  \int_\Omega U_1(\omega) \otimes U_2(\omega)\, d\mu(\omega) \in \mathcal{B}(E)$. -/
def secondMomentOp (U₁ U₂ : Lp E 2 μ) : E →L[ℝ] E :=
  ∫ ω, (innerSL ℝ (U₂ ω)).smulRight (U₁ ω) ∂μ

/-- Definitional formula for `MeasureTheory.secondMomentOp`. -/
theorem secondMomentOp_def (U₁ U₂ : Lp E 2 μ) :
    secondMomentOp μ U₁ U₂ = ∫ ω, (innerSL ℝ (U₂ ω)).smulRight (U₁ ω) ∂μ := by
  rfl

/-- Bochner **second-moment covariance operator** of $U \in L^2(\Omega; E)$:
$$\Sigma_U = \int_\Omega U(\omega) \otimes U(\omega)\, d\mu(\omega) \in \mathcal{B}(E).$$ -/
def covOp (U : Lp E 2 μ) : E →L[ℝ] E :=
  secondMomentOp μ U U

/-- Definitional formula for `MeasureTheory.covOp`. -/
theorem covOp_def (U : Lp E 2 μ) :
    covOp μ U = secondMomentOp μ U U := by
  rfl

/-- Quadratic-form / bilinear-form evaluation of `MeasureTheory.secondMomentOp`:
`⟪x, secondMomentOp μ U₁ U₂ y⟫_ℝ = ∫ ω, ⟪x, U₁ ω⟫_ℝ * ⟪U₂ ω, y⟫_ℝ ∂μ`. -/
@[simp]
theorem inner_secondMomentOp [CompleteSpace E]
    (U₁ U₂ : Lp E 2 μ) (x y : E) :
    ⟪x, secondMomentOp μ U₁ U₂ y⟫_ℝ = ∫ ω, ⟪x, U₁ ω⟫_ℝ * ⟪U₂ ω, y⟫_ℝ ∂μ := by
  rw [secondMomentOp_def, ContinuousLinearMap.integral_apply (integrable_rankOne μ U₁ U₂) y]
  have hint : Integrable (fun ω ↦ ((innerSL ℝ (U₂ ω)).smulRight (U₁ ω)) y) μ :=
    (integrable_rankOne μ U₁ U₂).apply_continuousLinearMap y
  have hcomp := (innerSL ℝ x).integral_comp_comm hint
  change ∫ ω, ((innerSL ℝ x) (((innerSL ℝ (U₂ ω)).smulRight (U₁ ω)) y)) ∂μ =
    (innerSL ℝ x) (∫ ω, (((innerSL ℝ (U₂ ω)).smulRight (U₁ ω)) y) ∂μ) at hcomp
  rw [← innerSL_apply_apply ℝ x, ← hcomp]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  symm
  calc ⟪x, U₁ ω⟫_ℝ * ⟪U₂ ω, y⟫_ℝ
      = ⟪U₂ ω, y⟫_ℝ * ⟪x, U₁ ω⟫_ℝ := mul_comm _ _
    _ = ⟪x, ⟪U₂ ω, y⟫_ℝ • U₁ ω⟫_ℝ := (inner_smul_right _ _ _).symm

/-- Quadratic-form evaluation of `MeasureTheory.covOp`:
`⟪x, covOp μ U x⟫_ℝ = ∫ ω, ⟪x, U ω⟫_ℝ ^ 2 ∂μ`. -/
@[simp]
theorem inner_covOp_self [CompleteSpace E] (U : Lp E 2 μ) (x : E) :
    ⟪x, covOp μ U x⟫_ℝ = ∫ ω, ⟪x, U ω⟫_ℝ ^ 2 ∂μ := by
  rw [covOp_def, inner_secondMomentOp]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  change ⟪x, U ω⟫_ℝ * ⟪U ω, x⟫_ℝ = ⟪x, U ω⟫_ℝ ^ 2
  rw [real_inner_comm (U ω) x, sq]

/-- Nonnegativity of the quadratic form of `MeasureTheory.covOp μ U`. -/
theorem inner_covOp_self_nonneg [CompleteSpace E] (U : Lp E 2 μ) (x : E) :
    0 ≤ ⟪x, covOp μ U x⟫_ℝ := by
  rw [inner_covOp_self]
  exact integral_nonneg fun ω ↦ sq_nonneg _

/-- Symmetry of `MeasureTheory.covOp μ U`. -/
theorem isSymmetric_covOp [CompleteSpace E] (U : Lp E 2 μ) :
    LinearMap.IsSymmetric (covOp μ U : E →ₗ[ℝ] E) := by
  intro x y
  rw [ContinuousLinearMap.coe_coe, covOp_def]
  conv_lhs => rw [real_inner_comm]
  rw [inner_secondMomentOp, inner_secondMomentOp]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  change ⟪y, U ω⟫_ℝ * ⟪U ω, x⟫_ℝ = ⟪x, U ω⟫_ℝ * ⟪U ω, y⟫_ℝ
  rw [real_inner_comm y (U ω), real_inner_comm (U ω) x, mul_comm]

/-- Self-adjointness of `MeasureTheory.covOp μ U`. -/
theorem isSelfAdjoint_covOp [CompleteSpace E] (U : Lp E 2 μ) :
    IsSelfAdjoint (covOp μ U) :=
  (isSymmetric_covOp μ U).isSelfAdjoint

/-- Positivity of `MeasureTheory.covOp μ U` in the sense of `ContinuousLinearMap.IsPositive`. -/
theorem isPositive_covOp [CompleteSpace E] (U : Lp E 2 μ) :
    (covOp μ U).IsPositive := by
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨isSelfAdjoint_covOp μ U, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm]
  exact inner_covOp_self_nonneg μ U x

/-- Loewner nonnegativity `0 ≤ covOp μ U`. -/
theorem covOp_nonneg [CompleteSpace E] (U : Lp E 2 μ) :
    0 ≤ covOp μ U :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_covOp μ U)

/-- Loewner comparison of `covOp μ U₁` and `covOp μ U₂` in terms of quadratic forms. -/
theorem covOp_le_iff [CompleteSpace E] (U₁ U₂ : Lp E 2 μ) :
    covOp μ U₁ ≤ covOp μ U₂ ↔ ∀ x : E, ⟪x, covOp μ U₁ x⟫_ℝ ≤ ⟪x, covOp μ U₂ x⟫_ℝ := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  have hsa : IsSelfAdjoint (covOp μ U₂ - covOp μ U₁) :=
    (isSelfAdjoint_covOp μ U₂).sub (isSelfAdjoint_covOp μ U₁)
  have hre (x : E) :
      (covOp μ U₂ - covOp μ U₁).reApplyInnerSelf x =
        ⟪x, covOp μ U₂ x⟫_ℝ - ⟪x, covOp μ U₁ x⟫_ℝ := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm,
      sub_apply, inner_sub_right]
  refine ⟨fun ⟨_, h⟩ x ↦ ?_, fun h ↦ ⟨hsa, fun x ↦ ?_⟩⟩
  · have hx := h x
    rwa [hre x, sub_nonneg] at hx
  · rw [hre x, sub_nonneg]
    exact h x

@[simp]
theorem secondMomentOp_zero_left [CompleteSpace E] (U : Lp E 2 μ) :
    secondMomentOp μ 0 U = 0 := by
  ext y
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [inner_secondMomentOp, zero_apply, inner_zero_right]
  refine integral_eq_zero_of_ae ((Lp.coeFn_zero E 2 μ).mono fun ω hω ↦ ?_)
  change ⟪x, (0 : Lp E 2 μ) ω⟫_ℝ * ⟪U ω, y⟫_ℝ = 0
  rw [hω, Pi.zero_apply, inner_zero_right, zero_mul]

@[simp]
theorem secondMomentOp_zero_right [CompleteSpace E] (U : Lp E 2 μ) :
    secondMomentOp μ U 0 = 0 := by
  ext y
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [inner_secondMomentOp, zero_apply, inner_zero_right]
  refine integral_eq_zero_of_ae ((Lp.coeFn_zero E 2 μ).mono fun ω hω ↦ ?_)
  change ⟪x, U ω⟫_ℝ * ⟪(0 : Lp E 2 μ) ω, y⟫_ℝ = 0
  rw [hω, Pi.zero_apply, inner_zero_left, mul_zero]

theorem secondMomentOp_add_left [CompleteSpace E] (U₁ U₂ V : Lp E 2 μ) :
    secondMomentOp μ (U₁ + U₂) V = secondMomentOp μ U₁ V + secondMomentOp μ U₂ V := by
  ext y
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [add_apply, inner_add_right, inner_secondMomentOp,
    inner_secondMomentOp, inner_secondMomentOp]
  have hint1 : Integrable (fun ω ↦ ⟪x, U₁ ω⟫_ℝ * ⟪V ω, y⟫_ℝ) μ := by
    have h := (innerSL ℝ x).integrable_comp
      ((integrable_rankOne μ U₁ V).apply_continuousLinearMap y)
    exact h.congr (Eventually.of_forall fun ω ↦ by
      change ⟪x, ⟪V ω, y⟫_ℝ • U₁ ω⟫_ℝ = ⟪x, U₁ ω⟫_ℝ * ⟪V ω, y⟫_ℝ
      rw [inner_smul_right, mul_comm])
  have hint2 : Integrable (fun ω ↦ ⟪x, U₂ ω⟫_ℝ * ⟪V ω, y⟫_ℝ) μ := by
    have h := (innerSL ℝ x).integrable_comp
      ((integrable_rankOne μ U₂ V).apply_continuousLinearMap y)
    exact h.congr (Eventually.of_forall fun ω ↦ by
      change ⟪x, ⟪V ω, y⟫_ℝ • U₂ ω⟫_ℝ = ⟪x, U₂ ω⟫_ℝ * ⟪V ω, y⟫_ℝ
      rw [inner_smul_right, mul_comm])
  rw [← integral_add hint1 hint2]
  refine integral_congr_ae ((Lp.coeFn_add U₁ U₂).mono fun ω hω ↦ ?_)
  change ⟪x, (U₁ + U₂) ω⟫_ℝ * ⟪V ω, y⟫_ℝ = ⟪x, U₁ ω⟫_ℝ * ⟪V ω, y⟫_ℝ + ⟪x, U₂ ω⟫_ℝ * ⟪V ω, y⟫_ℝ
  rw [hω, Pi.add_apply, inner_add_right, add_mul]

theorem secondMomentOp_add_right [CompleteSpace E] (U V₁ V₂ : Lp E 2 μ) :
    secondMomentOp μ U (V₁ + V₂) = secondMomentOp μ U V₁ + secondMomentOp μ U V₂ := by
  ext y
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [add_apply, inner_add_right, inner_secondMomentOp,
    inner_secondMomentOp, inner_secondMomentOp]
  have hint1 : Integrable (fun ω ↦ ⟪x, U ω⟫_ℝ * ⟪V₁ ω, y⟫_ℝ) μ := by
    have h := (innerSL ℝ x).integrable_comp
      ((integrable_rankOne μ U V₁).apply_continuousLinearMap y)
    exact h.congr (Eventually.of_forall fun ω ↦ by
      change ⟪x, ⟪V₁ ω, y⟫_ℝ • U ω⟫_ℝ = ⟪x, U ω⟫_ℝ * ⟪V₁ ω, y⟫_ℝ
      rw [inner_smul_right, mul_comm])
  have hint2 : Integrable (fun ω ↦ ⟪x, U ω⟫_ℝ * ⟪V₂ ω, y⟫_ℝ) μ := by
    have h := (innerSL ℝ x).integrable_comp
      ((integrable_rankOne μ U V₂).apply_continuousLinearMap y)
    exact h.congr (Eventually.of_forall fun ω ↦ by
      change ⟪x, ⟪V₂ ω, y⟫_ℝ • U ω⟫_ℝ = ⟪x, U ω⟫_ℝ * ⟪V₂ ω, y⟫_ℝ
      rw [inner_smul_right, mul_comm])
  rw [← integral_add hint1 hint2]
  refine integral_congr_ae ((Lp.coeFn_add V₁ V₂).mono fun ω hω ↦ ?_)
  change ⟪x, U ω⟫_ℝ * ⟪(V₁ + V₂) ω, y⟫_ℝ = ⟪x, U ω⟫_ℝ * ⟪V₁ ω, y⟫_ℝ + ⟪x, U ω⟫_ℝ * ⟪V₂ ω, y⟫_ℝ
  rw [hω, Pi.add_apply, inner_add_left, mul_add]

theorem secondMomentOp_sub_left [CompleteSpace E] (U₁ U₂ V : Lp E 2 μ) :
    secondMomentOp μ (U₁ - U₂) V = secondMomentOp μ U₁ V - secondMomentOp μ U₂ V := by
  have h : U₁ = (U₁ - U₂) + U₂ := (sub_add_cancel U₁ U₂).symm
  conv_rhs => rw [h, secondMomentOp_add_left]
  abel

theorem secondMomentOp_sub_right [CompleteSpace E] (U V₁ V₂ : Lp E 2 μ) :
    secondMomentOp μ U (V₁ - V₂) = secondMomentOp μ U V₁ - secondMomentOp μ U V₂ := by
  have h : V₁ = (V₁ - V₂) + V₂ := (sub_add_cancel V₁ V₂).symm
  conv_rhs => rw [h, secondMomentOp_add_right]
  abel

@[simp]
theorem secondMomentOp_smul_left [CompleteSpace E]
    (c : ℝ) (U₁ U₂ : Lp E 2 μ) :
    secondMomentOp μ (c • U₁) U₂ = c • secondMomentOp μ U₁ U₂ := by
  ext y
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [smul_apply, inner_smul_right, inner_secondMomentOp,
    inner_secondMomentOp, ← integral_const_mul]
  refine integral_congr_ae ((Lp.coeFn_smul c U₁).mono fun ω hω ↦ ?_)
  change ⟪x, ((c • U₁) : Lp E 2 μ) ω⟫_ℝ * ⟪U₂ ω, y⟫_ℝ = c * (⟪x, U₁ ω⟫_ℝ * ⟪U₂ ω, y⟫_ℝ)
  rw [hω, Pi.smul_apply, inner_smul_right]
  ring

@[simp]
theorem secondMomentOp_smul_right [CompleteSpace E]
    (c : ℝ) (U₁ U₂ : Lp E 2 μ) :
    secondMomentOp μ U₁ (c • U₂) = c • secondMomentOp μ U₁ U₂ := by
  ext y
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [smul_apply, inner_smul_right, inner_secondMomentOp,
    inner_secondMomentOp, ← integral_const_mul]
  refine integral_congr_ae ((Lp.coeFn_smul c U₂).mono fun ω hω ↦ ?_)
  change ⟪x, U₁ ω⟫_ℝ * ⟪((c • U₂) : Lp E 2 μ) ω, y⟫_ℝ = c * (⟪x, U₁ ω⟫_ℝ * ⟪U₂ ω, y⟫_ℝ)
  rw [hω, Pi.smul_apply, inner_smul_left, conj_trivial]
  ring

/-- Expansion of `covOp μ (U₁ + U₂)` into diagonal and cross second-moment operators. -/
theorem covOp_add [CompleteSpace E] (U₁ U₂ : Lp E 2 μ) :
    covOp μ (U₁ + U₂) =
      covOp μ U₁ + secondMomentOp μ U₁ U₂ + secondMomentOp μ U₂ U₁ + covOp μ U₂ := by
  simp only [covOp_def, secondMomentOp_add_left, secondMomentOp_add_right]
  abel

/-- Operator-norm bound `‖secondMomentOp μ U₁ U₂‖ ≤ ‖U₁‖ * ‖U₂‖`. -/
theorem norm_secondMomentOp_le (U₁ U₂ : Lp E 2 μ) :
    ‖secondMomentOp μ U₁ U₂‖ ≤ ‖U₁‖ * ‖U₂‖ := by
  let n₁ : Lp ℝ 2 μ := (Lp.memLp U₁).norm.toLp _
  let n₂ : Lp ℝ 2 μ := (Lp.memLp U₂).norm.toLp _
  have hn₁ : ‖n₁‖ = ‖U₁‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (U₁ : Ω → E) (Lp.aestronglyMeasurable U₁)]
  have hn₂ : ‖n₂‖ = ‖U₂‖ := by
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (U₂ : Ω → E) (Lp.aestronglyMeasurable U₂)]
  calc ‖secondMomentOp μ U₁ U₂‖
      ≤ ∫ ω, ‖(innerSL ℝ (U₂ ω)).smulRight (U₁ ω)‖ ∂μ := by
        rw [secondMomentOp_def]
        exact norm_integral_le_integral_norm _
    _ = ∫ ω, ‖U₁ ω‖ * ‖U₂ ω‖ ∂μ :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ norm_rankOneCLM _ _)
    _ = ⟪n₁, n₂⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae
          (((MemLp.coeFn_toLp (Lp.memLp U₁).norm).and
            (MemLp.coeFn_toLp (Lp.memLp U₂).norm)).mono fun ω hω ↦ ?_)
        change ‖U₁ ω‖ * ‖U₂ ω‖ = ⟪n₁ ω, n₂ ω⟫_ℝ
        rw [hω.1, hω.2, RCLike.inner_apply, conj_trivial, mul_comm]
    _ ≤ |⟪n₁, n₂⟫_ℝ| := le_abs_self _
    _ ≤ ‖n₁‖ * ‖n₂‖ := abs_real_inner_le_norm n₁ n₂
    _ = ‖U₁‖ * ‖U₂‖ := by rw [hn₁, hn₂]

/-- Local Lipschitz norm bound `‖covOp μ U₁ - covOp μ U₂‖ ≤ ‖U₁ - U₂‖ * (‖U₁‖ + ‖U₂‖)`. -/
theorem norm_covOp_sub_le [CompleteSpace E] (U₁ U₂ : Lp E 2 μ) :
    ‖covOp μ U₁ - covOp μ U₂‖ ≤ ‖U₁ - U₂‖ * (‖U₁‖ + ‖U₂‖) := by
  have hsub : covOp μ U₁ - covOp μ U₂ =
      secondMomentOp μ (U₁ - U₂) U₁ + secondMomentOp μ U₂ (U₁ - U₂) := by
    rw [covOp_def, covOp_def, secondMomentOp_sub_left, secondMomentOp_sub_right]
    abel
  rw [hsub]
  calc ‖secondMomentOp μ (U₁ - U₂) U₁ + secondMomentOp μ U₂ (U₁ - U₂)‖
      ≤ ‖secondMomentOp μ (U₁ - U₂) U₁‖ + ‖secondMomentOp μ U₂ (U₁ - U₂)‖ :=
        norm_add_le _ _
    _ ≤ ‖U₁ - U₂‖ * ‖U₁‖ + ‖U₂‖ * ‖U₁ - U₂‖ :=
        add_le_add (norm_secondMomentOp_le μ (U₁ - U₂) U₁)
          (norm_secondMomentOp_le μ U₂ (U₁ - U₂))
    _ = ‖U₁ - U₂‖ * (‖U₁‖ + ‖U₂‖) := by ring

/-- Continuity of `covOp μ : Lp E 2 μ → (E →L[ℝ] E)` in the operator norm topology. -/
theorem continuous_covOp [CompleteSpace E] :
    Continuous (covOp (E := E) μ) := by
  rw [Metric.continuous_iff]
  intro U₀ ε hε
  let M : ℝ := 2 * ‖U₀‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min one_pos (by positivity), fun U hU ↦ ?_⟩
  rw [dist_eq_norm] at hU ⊢
  have h1 : ‖U - U₀‖ ≤ 1 := hU.le.trans (min_le_left _ _)
  have hU_bound : ‖U‖ ≤ ‖U₀‖ + 1 := by
    have htri : ‖U‖ ≤ ‖U - U₀‖ + ‖U₀‖ := by simpa using norm_add_le (U - U₀) U₀
    linarith
  calc ‖covOp μ U - covOp μ U₀‖
      ≤ ‖U - U₀‖ * (‖U‖ + ‖U₀‖) := norm_covOp_sub_le μ U U₀
    _ ≤ ‖U - U₀‖ * M := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < (ε / M) * M := mul_lt_mul_of_pos_right (hU.trans_le (min_le_right _ _)) hM
    _ = ε := div_mul_cancel₀ ε hM.ne'

section FunctorialityAndParseval

variable [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Congruence transfer of `secondMomentOp` under post-composition with `L : E →L[ℝ] F`:
$$\Sigma_{L U_1, L U_2} = L \circ \Sigma_{U_1, U_2} \circ L^\dagger.$$ -/
theorem secondMomentOp_compLp (L : E →L[ℝ] F) (U₁ U₂ : Lp E 2 μ) :
    secondMomentOp μ (L.compLp U₁) (L.compLp U₂) =
      L.comp ((secondMomentOp μ U₁ U₂).comp L.adjoint) := by
  ext y
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [inner_secondMomentOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, inner_secondMomentOp]
  refine integral_congr_ae
    (((L.coeFn_compLp U₁).and (L.coeFn_compLp U₂)).mono fun ω hω ↦ ?_)
  change ⟪x, (L.compLp U₁) ω⟫_ℝ * ⟪(L.compLp U₂) ω, y⟫_ℝ =
    ⟪L.adjoint x, U₁ ω⟫_ℝ * ⟪U₂ ω, L.adjoint y⟫_ℝ
  rw [hω.1, hω.2, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

/-- Congruence transfer of `covOp` under post-composition with `L : E →L[ℝ] F`:
$$\Sigma_{L U} = L \circ \Sigma_U \circ L^\dagger.$$ -/
theorem covOp_compLp (L : E →L[ℝ] F) (U : Lp E 2 μ) :
    covOp μ (L.compLp U) = L.comp ((covOp μ U).comp L.adjoint) :=
  secondMomentOp_compLp μ L U U

/-- Loewner domination monotonicity under post-composition with `L : E →L[ℝ] F`:
if `covOp μ U₁ ≤ covOp μ U₂`, then `covOp μ (L.compLp U₁) ≤ covOp μ (L.compLp U₂)`. -/
theorem covOp_compLp_le_of_le (L : E →L[ℝ] F) {U₁ U₂ : Lp E 2 μ}
    (h : covOp μ U₁ ≤ covOp μ U₂) :
    covOp μ (L.compLp U₁) ≤ covOp μ (L.compLp U₂) := by
  rw [covOp_compLp, covOp_compLp]
  have hconj := ContinuousLinearMap.conj_le_conj_of_le h L.adjoint
  rwa [ContinuousLinearMap.adjoint_adjoint] at hconj

private lemma norm_sq_compLp_eq_tsum_aux {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℝ F) (L : E →L[ℝ] F) (U : Lp E 2 μ) :
    Summable (fun k : ι ↦ ⟪L.adjoint (b k), covOp μ U (L.adjoint (b k))⟫_ℝ) ∧
      ‖L.compLp U‖ ^ 2 = ∑' k : ι, ⟪L.adjoint (b k), covOp μ U (L.adjoint (b k))⟫_ℝ := by
  have hL_int : Integrable (fun ω ↦ ‖(L.compLp U) ω‖ ^ 2) μ := by
    have h := (Lp.memLp (L.compLp U)).norm.integrable_mul (Lp.memLp (L.compLp U)).norm
    exact h.congr (Eventually.of_forall fun ω ↦ by simp only [Pi.mul_apply, sq])
  have hnorm_int : ‖L.compLp U‖ ^ 2 = ∫ ω, ‖(L.compLp U) ω‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    change ⟪(L.compLp U) ω, (L.compLp U) ω⟫_ℝ = ‖(L.compLp U) ω‖ ^ 2
    rw [real_inner_self_eq_norm_sq]
  have hmeas (k : ι) : AEMeasurable (fun ω ↦ ENNReal.ofReal (⟪b k, L (U ω)⟫_ℝ ^ 2)) μ := by
    have hk : AEStronglyMeasurable (fun ω ↦ ⟪b k, L (U ω)⟫_ℝ) μ :=
      ((innerSL ℝ (b k)).comp L).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable U)
    exact (ENNReal.continuous_ofReal.comp (continuous_pow 2)).measurable.comp_aemeasurable
      hk.aemeasurable
  have hterm_enorm (k : ι) :
      (∫⁻ ω, ENNReal.ofReal (⟪b k, L (U ω)⟫_ℝ ^ 2) ∂μ) =
        ENNReal.ofReal ⟪L.adjoint (b k), covOp μ U (L.adjoint (b k))⟫_ℝ := by
    rw [inner_covOp_self]
    have hint : Integrable (fun ω ↦ ⟪L.adjoint (b k), U ω⟫_ℝ ^ 2) μ := by
      have h1 := (Lp.memLp ((innerSL ℝ (L.adjoint (b k))).compLp U)).norm.integrable_mul
        (Lp.memLp ((innerSL ℝ (L.adjoint (b k))).compLp U)).norm
      exact h1.congr (((innerSL ℝ (L.adjoint (b k))).coeFn_compLp U).mono fun ω hω ↦ by
        change ‖((innerSL ℝ (L.adjoint (b k))).compLp U) ω‖ *
            ‖((innerSL ℝ (L.adjoint (b k))).compLp U) ω‖ =
          ⟪L.adjoint (b k), U ω⟫_ℝ ^ 2
        rw [hω, innerSL_apply_apply ℝ, Real.norm_eq_abs, ← abs_mul, ← sq, abs_sq])
    have hlint :
        (∫⁻ ω, ENNReal.ofReal (⟪b k, L (U ω)⟫_ℝ ^ 2) ∂μ) =
          ∫⁻ ω, ENNReal.ofReal (⟪L.adjoint (b k), U ω⟫_ℝ ^ 2) ∂μ := by
      refine lintegral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      congr 2
      exact (ContinuousLinearMap.adjoint_inner_left L (U ω) (b k)).symm
    rw [hlint, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  have htsum_enorm : ENNReal.ofReal (‖L.compLp U‖ ^ 2) =
      ∑' k : ι, ENNReal.ofReal ⟪L.adjoint (b k), covOp μ U (L.adjoint (b k))⟫_ℝ := by
    rw [hnorm_int, ofReal_integral_eq_lintegral_ofReal hL_int
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    have hae : ∫⁻ ω, ENNReal.ofReal (‖(L.compLp U) ω‖ ^ 2) ∂μ =
        ∫⁻ ω, ∑' k : ι, ENNReal.ofReal (⟪b k, L (U ω)⟫_ℝ ^ 2) ∂μ := by
      refine lintegral_congr_ae ((L.coeFn_compLp U).mono fun ω hω ↦ ?_)
      change ENNReal.ofReal (‖(L.compLp U) ω‖ ^ 2) =
        ∑' k : ι, ENNReal.ofReal (⟪b k, L (U ω)⟫_ℝ ^ 2)
      have hparseval := TauCeti.HilbertSchmidtOp.hilbertBasis_hasSum_sq_inner b (L (U ω))
      rw [hω, ← hparseval.tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hparseval.summable]
    rw [hae, lintegral_tsum hmeas]
    exact tsum_congr hterm_enorm
  have hne_top : (∑' k : ι,
      ENNReal.ofReal ⟪L.adjoint (b k), covOp μ U (L.adjoint (b k))⟫_ℝ) ≠ ⊤ := by
    rw [← htsum_enorm]
    exact ENNReal.ofReal_ne_top
  have hsum : Summable (fun k : ι ↦ ⟪L.adjoint (b k), covOp μ U (L.adjoint (b k))⟫_ℝ) := by
    refine summable_of_sum_le (c := ‖L.compLp U‖ ^ 2)
      (fun k ↦ inner_covOp_self_nonneg μ U _) (fun s ↦ ?_)
    have hs_eq : ∑ k ∈ s, ⟪L.adjoint (b k), covOp μ U (L.adjoint (b k))⟫_ℝ =
        (∑ k ∈ s, ENNReal.ofReal ⟪L.adjoint (b k), covOp μ U (L.adjoint (b k))⟫_ℝ).toReal := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ inner_covOp_self_nonneg μ U _),
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦ inner_covOp_self_nonneg μ U _)]
    rw [hs_eq]
    calc (∑ k ∈ s, ENNReal.ofReal ⟪L.adjoint (b k), covOp μ U (L.adjoint (b k))⟫_ℝ).toReal
        ≤ (∑' k : ι, ENNReal.ofReal ⟪L.adjoint (b k), covOp μ U (L.adjoint (b k))⟫_ℝ).toReal :=
          ENNReal.toReal_mono hne_top (sum_le_tsum s)
      _ = ‖L.compLp U‖ ^ 2 := by
          rw [← htsum_enorm, ENNReal.toReal_ofReal (sq_nonneg _)]
  refine ⟨hsum, ?_⟩
  refine (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
    (tsum_nonneg fun k ↦ inner_covOp_self_nonneg μ U _)).1 ?_
  rw [htsum_enorm, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ inner_covOp_self_nonneg μ U _) hsum]

/-- Summability of the Parseval energy series for `L.compLp U`. -/
theorem summable_inner_compLp {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℝ F) (L : E →L[ℝ] F) (U : Lp E 2 μ) :
    Summable (fun k : ι ↦ ⟪L.adjoint (b k), covOp μ U (L.adjoint (b k))⟫_ℝ) :=
  (norm_sq_compLp_eq_tsum_aux μ b L U).1

/-- Parseval energy series for `‖L.compLp U‖ ^ 2`:
$$\|L U\|_{L^2(\Omega; F)}^2 =
  \sum'_{k : \iota} \langle L^\dagger b_k, \Sigma_U (L^\dagger b_k) \rangle_E.$$ -/
theorem norm_sq_compLp_eq_tsum {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℝ F) (L : E →L[ℝ] F) (U : Lp E 2 μ) :
    ‖L.compLp U‖ ^ 2 = ∑' k : ι, ⟪L.adjoint (b k), covOp μ U (L.adjoint (b k))⟫_ℝ :=
  (norm_sq_compLp_eq_tsum_aux μ b L U).2

/-- Bilinear Parseval energy series via polarization:
$$\int_\Omega \langle L(U_1 \omega), L(U_2 \omega) \rangle_F \, d\mu(\omega) =
  \sum'_{k : \iota} \langle L^\dagger b_k, \Sigma_{U_1, U_2} (L^\dagger b_k) \rangle_E.$$ -/
theorem integral_inner_compLp_eq_tsum {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℝ F) (L : E →L[ℝ] F) (U₁ U₂ : Lp E 2 μ) :
    Summable (fun k : ι ↦
        ⟪L.adjoint (b k), secondMomentOp μ U₁ U₂ (L.adjoint (b k))⟫_ℝ) ∧
      (∫ ω, ⟪L (U₁ ω), L (U₂ ω)⟫_ℝ ∂μ) =
        ∑' k : ι, ⟪L.adjoint (b k), secondMomentOp μ U₁ U₂ (L.adjoint (b k))⟫_ℝ := by
  have hp := summable_inner_compLp μ b L (U₁ + U₂)
  have hm := summable_inner_compLp μ b L (U₁ - U₂)
  have hterm (k : ι) :
      ⟪L.adjoint (b k), secondMomentOp μ U₁ U₂ (L.adjoint (b k))⟫_ℝ =
        (⟪L.adjoint (b k), covOp μ (U₁ + U₂) (L.adjoint (b k))⟫_ℝ -
          ⟪L.adjoint (b k), covOp μ (U₁ - U₂) (L.adjoint (b k))⟫_ℝ) / 4 := by
    have h1 : covOp μ (U₁ + U₂) =
        covOp μ U₁ + secondMomentOp μ U₁ U₂ + secondMomentOp μ U₂ U₁ + covOp μ U₂ :=
      covOp_add μ U₁ U₂
    have h2 : covOp μ (U₁ - U₂) =
        covOp μ U₁ - secondMomentOp μ U₁ U₂ - secondMomentOp μ U₂ U₁ + covOp μ U₂ := by
      simp only [covOp_def, secondMomentOp_sub_left, secondMomentOp_sub_right]
      abel
    have hsym : ⟪L.adjoint (b k), secondMomentOp μ U₂ U₁ (L.adjoint (b k))⟫_ℝ =
        ⟪L.adjoint (b k), secondMomentOp μ U₁ U₂ (L.adjoint (b k))⟫_ℝ := by
      rw [inner_secondMomentOp, inner_secondMomentOp]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      change ⟪L.adjoint (b k), U₂ ω⟫_ℝ * ⟪U₁ ω, L.adjoint (b k)⟫_ℝ =
        ⟪L.adjoint (b k), U₁ ω⟫_ℝ * ⟪U₂ ω, L.adjoint (b k)⟫_ℝ
      rw [real_inner_comm (L.adjoint (b k)) (U₂ ω), real_inner_comm (U₁ ω) (L.adjoint (b k)),
        mul_comm]
    rw [h1, h2]
    simp only [add_apply, sub_apply, inner_add_right, inner_sub_right, hsym]
    ring
  have hsum : Summable (fun k : ι ↦
      ⟪L.adjoint (b k), secondMomentOp μ U₁ U₂ (L.adjoint (b k))⟫_ℝ) :=
    ((hp.sub hm).div_const 4).congr fun k ↦ (hterm k).symm
  refine ⟨hsum, ?_⟩
  have htsum : (∑' k : ι, ⟪L.adjoint (b k), secondMomentOp μ U₁ U₂ (L.adjoint (b k))⟫_ℝ) =
      (‖L.compLp (U₁ + U₂)‖ ^ 2 - ‖L.compLp (U₁ - U₂)‖ ^ 2) / 4 := by
    rw [norm_sq_compLp_eq_tsum μ b L (U₁ + U₂), norm_sq_compLp_eq_tsum μ b L (U₁ - U₂),
      ← hp.tsum_sub hm, ← tsum_div_const]
    exact tsum_congr hterm
  have hcomp_eq : (∫ ω, ⟪L (U₁ ω), L (U₂ ω)⟫_ℝ ∂μ) = ⟪L.compLp U₁, L.compLp U₂⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae (((L.coeFn_compLp U₁).and (L.coeFn_compLp U₂)).mono fun ω hω ↦ ?_)
    change ⟪L (U₁ ω), L (U₂ ω)⟫_ℝ = ⟪(L.compLp U₁) ω, (L.compLp U₂) ω⟫_ℝ
    rw [hω.1, hω.2]
  have hadd : L.compLp (U₁ + U₂) = L.compLp U₁ + L.compLp U₂ := by
    ext1
    filter_upwards [L.coeFn_compLp (U₁ + U₂), Lp.coeFn_add U₁ U₂,
      Lp.coeFn_add (L.compLp U₁) (L.compLp U₂), L.coeFn_compLp U₁, L.coeFn_compLp U₂] with
      ω h1 h2 h3 h4 h5
    calc ((L.compLp (U₁ + U₂)) : Ω → F) ω
        = L ((U₁ + U₂) ω) := h1
      _ = L (U₁ ω + U₂ ω) := congrArg L h2
      _ = L (U₁ ω) + L (U₂ ω) := map_add L _ _
      _ = (L.compLp U₁) ω + (L.compLp U₂) ω := by rw [h4, h5]
      _ = (L.compLp U₁ + L.compLp U₂) ω := h3.symm
  have hsub : L.compLp (U₁ - U₂) = L.compLp U₁ - L.compLp U₂ := by
    ext1
    filter_upwards [L.coeFn_compLp (U₁ - U₂), Lp.coeFn_sub U₁ U₂,
      Lp.coeFn_sub (L.compLp U₁) (L.compLp U₂), L.coeFn_compLp U₁, L.coeFn_compLp U₂] with
      ω h1 h2 h3 h4 h5
    calc ((L.compLp (U₁ - U₂)) : Ω → F) ω
        = L ((U₁ - U₂) ω) := h1
      _ = L (U₁ ω - U₂ ω) := congrArg L h2
      _ = L (U₁ ω) - L (U₂ ω) := map_sub L _ _
      _ = (L.compLp U₁) ω - (L.compLp U₂) ω := by rw [h4, h5]
      _ = (L.compLp U₁ - L.compLp U₂) ω := h3.symm
  have hpol : ⟪L.compLp U₁, L.compLp U₂⟫_ℝ =
      (‖L.compLp U₁ + L.compLp U₂‖ ^ 2 - ‖L.compLp U₁ - L.compLp U₂‖ ^ 2) / 4 := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  rw [htsum, hcomp_eq, hadd, hsub, hpol]

end FunctorialityAndParseval

end SecondMoment

/-! ### Part 4: Infinite-dimensional witnesses on $\ell^2(\mathbb{N}, \mathbb{R})$ -/

section Witnesses

private lemma memLp_bool_count {G : Type*} [NormedAddCommGroup G] (f : Bool → G) :
    MemLp f 2 (Measure.count : Measure Bool) :=
  (memLp_top_of_bound (by fun_prop) (max ‖f false‖ ‖f true‖)
    (Eventually.of_forall fun b ↦ by cases b <;> simp)).mono_exponent le_top

/-- Nontrivial infinite-dimensional witness for `MeasureTheory.covOp` on
$L^2(\mathrm{Bool}; \ell^2(\mathbb{N}, \mathbb{R}))$:
for $U_1(b) = \mathrm{cond}\,b\,e_0\,e_1$ and $U_2(b) = \mathrm{cond}\,b\,e_0\,(2 e_1)$
in $\ell^2(\mathbb{N}, \mathbb{R})$, we have `0 ≤ covOp Measure.count U₁`,
`covOp Measure.count U₁ ≤ covOp Measure.count U₂`, and strict Loewner separation
`¬ (covOp Measure.count U₂ ≤ covOp Measure.count U₁)`. -/
theorem exists_secondMomentOp_witness_lp :
    ∃ (U₁ U₂ : Lp ℓ²(ℕ, ℝ) 2 (Measure.count : Measure Bool)),
      0 ≤ covOp Measure.count U₁ ∧
      covOp Measure.count U₁ ≤ covOp Measure.count U₂ ∧
      ¬ (covOp Measure.count U₂ ≤ covOp Measure.count U₁) := by
  let e₀ : ℓ²(ℕ, ℝ) := lp.single 2 0 (1 : ℝ)
  let e₁ : ℓ²(ℕ, ℝ) := lp.single 2 1 (1 : ℝ)
  let f₁ : Bool → ℓ²(ℕ, ℝ) := fun b ↦ cond b e₀ e₁
  let f₂ : Bool → ℓ²(ℕ, ℝ) := fun b ↦ cond b e₀ ((2 : ℝ) • e₁)
  let U₁ : Lp ℓ²(ℕ, ℝ) 2 (Measure.count : Measure Bool) := (memLp_bool_count f₁).toLp f₁
  let U₂ : Lp ℓ²(ℕ, ℝ) 2 (Measure.count : Measure Bool) := (memLp_bool_count f₂).toLp f₂
  have hU₁_ae : ∀ b : Bool, U₁ b = f₁ b :=
    fun b ↦ ae_iff_of_countable.1 (MemLp.coeFn_toLp (memLp_bool_count f₁)) b (by simp)
  have hU₂_ae : ∀ b : Bool, U₂ b = f₂ b :=
    fun b ↦ ae_iff_of_countable.1 (MemLp.coeFn_toLp (memLp_bool_count f₂)) b (by simp)
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [lp.inner_single_left, lp.single_apply_ne _ _ _ (by decide)]
    simp
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he₀₁]
  have he₁₁ : ⟪e₁, e₁⟫_ℝ = 1 := by
    rw [lp.inner_single_left, lp.single_apply_self]
    simp
  have hint_eq (g : Bool → ℝ) :
      (∫ b : Bool, g b ∂(Measure.count : Measure Bool)) = g false + g true := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, add_comm]
    simp
  have hform₁ (x : ℓ²(ℕ, ℝ)) :
      ⟪x, covOp Measure.count U₁ x⟫_ℝ = ⟪x, e₀⟫_ℝ ^ 2 + ⟪x, e₁⟫_ℝ ^ 2 := by
    rw [inner_covOp_self]
    simp_rw [hU₁_ae]
    rw [hint_eq]
    simp only [f₁, Bool.cond_false, Bool.cond_true]
    ring
  have hform₂ (x : ℓ²(ℕ, ℝ)) :
      ⟪x, covOp Measure.count U₂ x⟫_ℝ = ⟪x, e₀⟫_ℝ ^ 2 + 4 * ⟪x, e₁⟫_ℝ ^ 2 := by
    rw [inner_covOp_self]
    simp_rw [hU₂_ae]
    rw [hint_eq]
    simp only [f₂, Bool.cond_false, Bool.cond_true, inner_smul_right]
    ring
  refine ⟨U₁, U₂, covOp_nonneg Measure.count U₁, ?_, ?_⟩
  · rw [covOp_le_iff]
    intro x
    rw [hform₁ x, hform₂ x]
    nlinarith [sq_nonneg ⟪x, e₁⟫_ℝ]
  · intro hle
    have hx := (covOp_le_iff Measure.count U₂ U₁).1 hle e₁
    rw [hform₁ e₁, hform₂ e₁, he₁₀, he₁₁] at hx
    norm_num at hx

end Witnesses

end MeasureTheory

end
