module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# GMRES Minimal Residual Optimality, Bauer--Fike Bounds, and Elman Contraction

For nonsingular matrices $A$, this module defines the $k$-th GMRES iterate
$x_k \in x_0 + \mathcal{K}_k(A, b - A x_0)$, establishes minimal residual optimality over affine
Krylov spaces and unit-normalized residual polynomials $\mathcal{P}_k^{(1)}(\mathbb{K})$, finite
termination in at most $|I|$ steps, the diagonalizable Bauer--Fike residual bound, and Elman's
accretive contraction estimate.

## Main declarations

- `Matrix.gmresIterate`, `Matrix.gmresIterate_sub_mem_krylovSubspace`,
  `Matrix.isLeast_norm_sub_gmresIterate`,
  `Matrix.isLeast_residualPolySet_norm_sub_gmresIterate`,
  `Matrix.norm_sub_gmresIterate_eq_sInf_residualPolySet`,
  `Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le`,
  `Matrix.norm_sub_gmresIterate_le_l2CondNumber_mul_sSup`,
  `Matrix.le_opNorm_and_norm_sub_gmresIterate_le_of_re_inner_ge`,
  `Matrix.norm_sub_gmresIterate_le_rpow_of_re_inner_ge`,
  `Matrix.exists_gmresIterate_fin_two`.
-/

public section

open Polynomial

namespace Matrix

open scoped InnerProductSpace Matrix.Norms.L2Operator

section GMRES
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma isUnit_toEuclideanLin {A : Matrix I I 𝕜} (hA : IsUnit A) :
    IsUnit (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  refine ⟨⟨A.toEuclideanLin, A⁻¹.toEuclideanLin, ?_, ?_⟩, rfl⟩ <;>
    · simp only [Module.End.mul_eq_comp, toEuclideanLin, ← toLpLin_mul_same,
        mul_nonsing_inv A hdet, nonsing_inv_mul A hdet, toLpLin_one]; rfl

private lemma inv_toEuclideanLin_apply {A : Matrix I I 𝕜} (hA : IsUnit A)
    (v : EuclideanSpace 𝕜 I) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧ A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      nonsing_inv_mul A hdet, toLpLin_one, LinearMap.id_apply],
    by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv A hdet, toLpLin_one, LinearMap.id_apply]⟩

/-- The $k$-th GMRES iterate $x_k \in x_0 + \mathcal{K}_k(A, b - A x_0)$ for $A x = b$. -/
noncomputable def gmresIterate (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    EuclideanSpace 𝕜 I :=
  let r₀ := b - A.toEuclideanLin x₀
  x₀ + A⁻¹.toEuclideanLin
    (((Module.End.krylovSubspace A.toEuclideanLin r₀ k).map A.toEuclideanLin).starProjection r₀)

/-- Definitional expansion of `Matrix.gmresIterate`. -/
theorem gmresIterate_def (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    A.gmresIterate b x₀ k = x₀ + A⁻¹.toEuclideanLin
      (((Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k).map
        A.toEuclideanLin).starProjection (b - A.toEuclideanLin x₀)) := by rfl

/-- The `0`-th GMRES iterate equals the initial guess `x₀`. -/
@[simp, grind =] theorem gmresIterate_zero (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) :
    A.gmresIterate b x₀ 0 = x₀ := by simp [gmresIterate_def]

/-- When `IsUnit A`, `A.gmresIterate b x₀ k` lies in $x_0 + \mathcal{K}_k(A, b - A x_0)$. -/
theorem gmresIterate_sub_mem_krylovSubspace {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    A.gmresIterate b x₀ k - x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k := by
  let r₀ := b - A.toEuclideanLin x₀
  let W := (Module.End.krylovSubspace A.toEuclideanLin r₀ k).map A.toEuclideanLin
  rcases Submodule.mem_map.mp (Submodule.starProjection_apply_mem W r₀) with ⟨u, hu, hu_eq⟩
  have heq : A.gmresIterate b x₀ k - x₀ = u := by
    rw [gmresIterate_def, add_sub_cancel_left]
    change A⁻¹.toEuclideanLin (W.starProjection r₀) = u
    rw [← hu_eq, (inv_toEuclideanLin_apply hA u).1]
  exact heq ▸ hu

private lemma gmresResidual_affineKrylov_eq_image_residualPolySet
    (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let r₀ := b - A.toEuclideanLin x₀
    {r : EuclideanSpace 𝕜 I | ∃ x, x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k ∧
      r = b - A.toEuclideanLin x} =
      (fun p : 𝕜[X] ↦ (aeval A.toEuclideanLin p) r₀) '' Polynomial.residualPolySet 𝕜 k := by
  intro r₀; let fA : Module.End 𝕜 (EuclideanSpace 𝕜 I) := A.toEuclideanLin
  have hexp : ∀ q : 𝕜[X], ∀ v : EuclideanSpace 𝕜 I,
      (aeval fA (1 - X * q)) v = v - fA ((aeval fA q) v) := fun q v ↦ by
    rw [show aeval fA (1 - X * q) = 1 - fA * aeval fA q by rw [map_sub, map_one, map_mul, aeval_X],
      LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp]
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image, Polynomial.mem_residualPolySet_iff_exists_degreeLT]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨q, hq, hqx⟩ := Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hx
    refine ⟨1 - X * q, ⟨q, hq, rfl⟩, ?_⟩; change (aeval fA (1 - X * q)) r₀ = b - fA x
    have hqx' : (aeval fA q) r₀ = x - x₀ := hqx
    rw [hexp q r₀, hqx', map_sub]; simp only [r₀, fA]; abel
  · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩
    let w := (aeval fA q) r₀
    exact ⟨x₀ + w, by rw [add_sub_cancel_left]; exact
      Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr ⟨q, hq, rfl⟩,
      by change (aeval fA (1 - X * q)) r₀ = b - fA (x₀ + w)
         rw [hexp q r₀, map_add]; simp only [r₀, w, fA]; abel⟩

/-- `Matrix.gmresIterate` minimizes $\|b - A x\|_2$ over $x_0 + \mathcal{K}_k(A, b - A x_0)$. -/
theorem isLeast_norm_sub_gmresIterate {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let r₀ := b - A.toEuclideanLin x₀
    IsLeast {t : ℝ | ∃ x : EuclideanSpace 𝕜 I,
      x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k ∧ t = ‖b - A.toEuclideanLin x‖}
      ‖b - A.toEuclideanLin (A.gmresIterate b x₀ k)‖ := by
  intro r₀; let W := (Module.End.krylovSubspace A.toEuclideanLin r₀ k).map A.toEuclideanLin
  have hres_gmres : b - A.toEuclideanLin (A.gmresIterate b x₀ k) = r₀ - W.starProjection r₀ := by
    rw [gmresIterate_def, map_add, (inv_toEuclideanLin_apply hA (W.starProjection r₀)).2]
    simp only [r₀]; abel
  refine ⟨⟨A.gmresIterate b x₀ k, gmresIterate_sub_mem_krylovSubspace hA b x₀ k, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have horth : ⟪r₀ - W.starProjection r₀,
      W.starProjection r₀ - A.toEuclideanLin (x - x₀)⟫_𝕜 = 0 :=
    Submodule.starProjection_inner_eq_zero r₀ _
      (Submodule.sub_mem W (Submodule.starProjection_apply_mem W r₀) (Submodule.mem_map_of_mem hx))
  have hpyth : ‖r₀ - A.toEuclideanLin (x - x₀)‖ ^ 2 =
      ‖r₀ - W.starProjection r₀‖ ^ 2 + ‖W.starProjection r₀ - A.toEuclideanLin (x - x₀)‖ ^ 2 := by
    rw [show r₀ - A.toEuclideanLin (x - x₀) =
        (r₀ - W.starProjection r₀) + (W.starProjection r₀ - A.toEuclideanLin (x - x₀)) by abel,
      sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  rw [hres_gmres, show b - A.toEuclideanLin x = r₀ - A.toEuclideanLin (x - x₀) by
      rw [map_sub]; simp only [r₀]; abel,
    ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (r₀ - A.toEuclideanLin (x - x₀)))]
  exact Real.sqrt_le_sqrt (by rw [hpyth]; exact le_add_of_nonneg_right (sq_nonneg _))

/-- Residual-polynomial `IsLeast` characterization of GMRES minimal residuals. -/
theorem isLeast_residualPolySet_norm_sub_gmresIterate {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let r₀ := b - A.toEuclideanLin x₀
    IsLeast ((fun p : 𝕜[X] ↦ ‖(aeval A.toEuclideanLin p) r₀‖) '' Polynomial.residualPolySet 𝕜 k)
      ‖b - A.toEuclideanLin (A.gmresIterate b x₀ k)‖ := by
  intro r₀
  have hres_set := gmresResidual_affineKrylov_eq_image_residualPolySet A b x₀ k
  have hset : {t : ℝ | ∃ x : EuclideanSpace 𝕜 I,
      x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k ∧ t = ‖b - A.toEuclideanLin x‖} =
      (fun p : 𝕜[X] ↦ ‖(aeval A.toEuclideanLin p) r₀‖) '' Polynomial.residualPolySet 𝕜 k := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_image]; constructor
    · rintro ⟨x, hx, rfl⟩
      have hmem : b - A.toEuclideanLin x ∈
          (fun p : 𝕜[X] ↦ (aeval A.toEuclideanLin p) r₀) '' Polynomial.residualPolySet 𝕜 k := by
        rw [← hres_set]; exact ⟨x, hx, rfl⟩
      rcases hmem with ⟨p, hp, hp_eq⟩; exact ⟨p, hp, congr_arg norm hp_eq⟩
    · rintro ⟨p, hp, rfl⟩
      have hmem : (aeval A.toEuclideanLin p) r₀ ∈ {r | ∃ x,
          x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k ∧
            r = b - A.toEuclideanLin x} := by rw [hres_set]; exact ⟨p, hp, rfl⟩
      rcases hmem with ⟨x, hx, hx_eq⟩; exact ⟨x, hx, congr_arg norm hx_eq⟩
  rw [← hset]; exact isLeast_norm_sub_gmresIterate hA b x₀ k

/-- Infimum formulation of GMRES minimal residual optimality. -/
theorem norm_sub_gmresIterate_eq_sInf_residualPolySet {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let r₀ := b - A.toEuclideanLin x₀
    ‖b - A.toEuclideanLin (A.gmresIterate b x₀ k)‖ =
      sInf ((fun p : 𝕜[X] ↦ ‖(aeval A.toEuclideanLin p) r₀‖) '' Polynomial.residualPolySet 𝕜 k) :=
  (isLeast_residualPolySet_norm_sub_gmresIterate hA b x₀ k).csInf_eq.symm

/-- Finite termination of GMRES in at most $|I|$ steps: for every $k \ge |I|$, $b - A x_k = 0$. -/
theorem sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ} (hk : Fintype.card I ≤ k) :
    b - A.toEuclideanLin (A.gmresIterate b x₀ k) = 0 := by
  let r₀ := b - A.toEuclideanLin x₀
  obtain ⟨u, hu_mem, hu_eq⟩ :=
    Module.End.exists_apply_eq_self_mem_krylovSubspace_finrank (isUnit_toEuclideanLin hA) r₀
  have hu_k : u ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k :=
    Module.End.krylovSubspace_mono A.toEuclideanLin r₀
      ((Submodule.finrank_le _).trans ((finrank_euclideanSpace (𝕜 := 𝕜) (ι := I)).le.trans hk))
      hu_mem
  have hle := (isLeast_norm_sub_gmresIterate hA b x₀ k).2 ⟨x₀ + u, by simpa using hu_k, rfl⟩
  rw [show ‖b - A.toEuclideanLin (x₀ + u)‖ = 0 by
    rw [map_add]; change ‖b - (A.toEuclideanLin x₀ + A.toEuclideanLin u)‖ = 0
    rw [hu_eq]; simp only [r₀, sub_add_eq_sub_sub, sub_self, norm_zero]] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- **Diagonalizable Bauer--Fike GMRES polynomial bound**: when $A = V \mathrm{diag}(d) V^{-1}$,
$\|b - A x_k\|_2 \le \kappa_2(V) \bigl(\sup_{i \in I} |p(d_i)|\bigr) \|b - A x_0\|_2$. -/
theorem norm_sub_gmresIterate_le_l2CondNumber_mul_sSup [Nonempty I] {A V : Matrix I I 𝕜}
    {d : I → 𝕜} (hA : IsUnit A) (hV : IsUnit V) (hAdiag : A = V * diagonal d * V⁻¹)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) {p : 𝕜[X]} (hp : p ∈ Polynomial.residualPolySet 𝕜 k) :
    let r₀ := b - A.toEuclideanLin x₀
    ‖b - A.toEuclideanLin (A.gmresIterate b x₀ k)‖ ≤
      V.l2CondNumber * sSup (Set.range fun i : I ↦ ‖p.eval (d i)‖) * ‖r₀‖ := by
  intro r₀; let S_range := Set.range fun i : I ↦ ‖p.eval (d i)‖
  have hfin : S_range.Finite := Set.finite_range _
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hM0 : 0 ≤ sSup S_range :=
    (norm_nonneg (p.eval (d i₀))).trans (le_csSup hfin.bddAbove ⟨i₀, rfl⟩)
  have hdiag_norm : ‖diagonal fun i : I ↦ p.eval (d i)‖ ≤ sSup S_range :=
    (l2_opNorm_diagonal (fun i : I ↦ p.eval (d i))).trans_le
      ((pi_norm_le_iff_of_nonneg hM0).mpr fun i ↦ le_csSup hfin.bddAbove ⟨i, rfl⟩)
  have hpA_norm : ‖aeval A p‖ ≤ V.l2CondNumber * sSup S_range := by
    have hAeval : aeval A p = V * diagonal (fun i ↦ p.eval (d i)) * V⁻¹ := by
      rcases hV with ⟨u, rfl⟩
      rw [hAdiag, ← coe_units_inv u, aeval_conj_diagonal u p, coe_units_inv u]
    rw [hAeval, l2CondNumber_def]
    calc
      ‖V * diagonal (fun i ↦ p.eval (d i)) * V⁻¹‖
          ≤ ‖V‖ * ‖diagonal (fun i ↦ p.eval (d i))‖ * ‖V⁻¹‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖V‖ * sSup S_range * ‖V⁻¹‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdiag_norm (norm_nonneg _)) (norm_nonneg _)
      _ = ‖V‖ * ‖V⁻¹‖ * sSup S_range := by ring
  have hmin : ‖b - A.toEuclideanLin (A.gmresIterate b x₀ k)‖ ≤
      ‖(aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) p) r₀‖ :=
    (isLeast_residualPolySet_norm_sub_gmresIterate hA b x₀ k).2 ⟨p, hp, rfl⟩
  rw [aeval_toEuclideanLin_eq] at hmin
  exact hmin.trans (((aeval A p).l2_opNorm_mulVec r₀).trans
    (mul_le_mul_of_nonneg_right hpA_norm (norm_nonneg _)))

/-- **Elman's accretive GMRES bound**: if $\mathrm{Re}\langle v, A v \rangle \ge \nu \|v\|_2^2$ with
$\nu > 0$, then $\nu \le \|A\|_{2 \to 2}$ and
$\|b - A x_k\|_2 \le \bigl(\sqrt{1 - \nu^2 / \|A\|_{2 \to 2}^2}\bigr)^k \|b - A x_0\|_2$. -/
theorem le_opNorm_and_norm_sub_gmresIterate_le_of_re_inner_ge [Nonempty I] {A : Matrix I I 𝕜}
    (hA : IsUnit A) {ν : ℝ} (hν : 0 < ν)
    (hacc : ∀ v : EuclideanSpace 𝕜 I, ν * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let r₀ := b - A.toEuclideanLin x₀
    ν ≤ ‖A‖ ∧
      ‖b - A.toEuclideanLin (A.gmresIterate b x₀ k)‖ ≤
        Real.sqrt (1 - ν ^ 2 / ‖A‖ ^ 2) ^ k * ‖r₀‖ := by
  intro r₀; obtain ⟨i₀⟩ := ‹Nonempty I›
  have hν_le : ν ≤ ‖A‖ := by
    let u : EuclideanSpace 𝕜 I := EuclideanSpace.single i₀ 1
    have hu : ‖u‖ = 1 := by simp [u]
    calc
      ν = ν * ‖u‖ ^ 2 := by rw [hu, one_pow, mul_one]
      _ ≤ ‖u‖ * ‖A.toEuclideanLin u‖ :=
        (hacc u).trans ((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _))
      _ = ‖A.toEuclideanLin u‖ := by rw [hu, one_mul]
      _ ≤ ‖A‖ * ‖u‖ := A.l2_opNorm_mulVec u
      _ = ‖A‖ := by rw [hu, mul_one]
  have hA_pos : 0 < ‖A‖ := hν.trans_le hν_le
  refine ⟨hν_le, ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [r₀]
  set α : ℝ := ν / ‖A‖ ^ 2
  have hα_nonneg : 0 ≤ α := by positivity
  set B : Matrix I I 𝕜 := 1 - (α : 𝕜) • A
  obtain ⟨w, hw_norm, -, hw_op⟩ := exists_unit_eigenvector_conjTranspose_mul_self B
  have hexp : B.toEuclideanLin w = w - (α : 𝕜) • A.toEuclideanLin w := by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]; simp
  have hB_norm : ‖B‖ ≤ Real.sqrt (1 - ν ^ 2 / ‖A‖ ^ 2) := by
    rw [← hw_op, ← Real.sqrt_sq (norm_nonneg _)]; apply Real.sqrt_le_sqrt
    rw [hexp, norm_sub_sq (𝕜 := 𝕜), inner_smul_right, RCLike.mul_re, RCLike.ofReal_re,
      RCLike.ofReal_im, zero_mul, sub_zero, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg hα_nonneg, mul_pow, hw_norm, one_pow]
    have hAw : ‖A.toEuclideanLin w‖ ^ 2 ≤ ‖A‖ ^ 2 := by
      have h1 := A.l2_opNorm_mulVec w; rw [hw_norm, mul_one] at h1
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hA_pos])
    have hacc_w : ν ≤ RCLike.re ⟪w, A.toEuclideanLin w⟫_𝕜 := by simpa [hw_norm] using hacc w
    have hlin : 1 - 2 * (α * RCLike.re ⟪w, A.toEuclideanLin w⟫_𝕜) +
        α ^ 2 * ‖A.toEuclideanLin w‖ ^ 2 ≤ 1 - 2 * (α * ν) + α ^ 2 * ‖A‖ ^ 2 := by nlinarith
    exact hlin.trans_eq (by simp only [α]; field_simp [hA_pos.ne']; ring)
  let p : 𝕜[X] := (1 - C (α : 𝕜) * X) ^ k
  have hp_mem : p ∈ Polynomial.residualPolySet 𝕜 k := by
    refine Polynomial.mem_residualPolySet_iff.mpr
      ⟨Polynomial.mem_degreeLE.mpr (degree_le_of_natDegree_le (natDegree_pow_le.trans ?_)),
        by simp [p]⟩
    have h1 : (1 - C (α : 𝕜) * X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    exact (Nat.mul_le_mul_left k h1).trans (Nat.mul_one k).le
  have hpA : aeval A p = B ^ k := by
    simp only [p, B, map_pow, map_sub, map_one, map_mul, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hmin : ‖b - A.toEuclideanLin (A.gmresIterate b x₀ k)‖ ≤
      ‖(aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) p) r₀‖ :=
    (isLeast_residualPolySet_norm_sub_gmresIterate hA b x₀ k).2 ⟨p, hp_mem, rfl⟩
  rw [aeval_toEuclideanLin_eq, hpA] at hmin
  have hpow_norm : ‖B ^ k‖ ≤ Real.sqrt (1 - ν ^ 2 / ‖A‖ ^ 2) ^ k :=
    (norm_pow_le' B (Nat.pos_of_ne_zero hk0)).trans (pow_le_pow_left₀ (norm_nonneg _) hB_norm k)
  exact hmin.trans (((B ^ k).l2_opNorm_mulVec r₀).trans
    (mul_le_mul_of_nonneg_right hpow_norm (norm_nonneg _)))

/-- Real-power `(1 - ν ^ 2 / ‖A‖ ^ 2) ^ ((k : ℝ) / 2)` form of Elman's accretive GMRES bound. -/
theorem norm_sub_gmresIterate_le_rpow_of_re_inner_ge [Nonempty I] {A : Matrix I I 𝕜}
    (hA : IsUnit A) {ν : ℝ} (hν : 0 < ν)
    (hacc : ∀ v : EuclideanSpace 𝕜 I, ν * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let r₀ := b - A.toEuclideanLin x₀
    ‖b - A.toEuclideanLin (A.gmresIterate b x₀ k)‖ ≤
      (1 - ν ^ 2 / ‖A‖ ^ 2) ^ ((k : ℝ) / 2) * ‖r₀‖ := by
  obtain ⟨hν_le, hbound⟩ := le_opNorm_and_norm_sub_gmresIterate_le_of_re_inner_ge hA hν hacc b x₀ k
  have hA_pos : 0 < ‖A‖ := hν.trans_le hν_le
  have hnn : 0 ≤ 1 - ν ^ 2 / ‖A‖ ^ 2 := by
    rw [sub_nonneg, div_le_one (pow_pos hA_pos 2)]
    exact sq_le_sq.mpr (by rwa [abs_of_pos hν, abs_of_pos hA_pos])
  have heq : Real.sqrt (1 - ν ^ 2 / ‖A‖ ^ 2) ^ k = (1 - ν ^ 2 / ‖A‖ ^ 2) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnn, one_div_mul_eq_div]
  dsimp only at hbound ⊢; rwa [← heq]
end GMRES

section FinTwoWitness

/-- Concrete `[Nontrivial]` non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℝ`: a non-symmetric
invertible upper-triangular matrix `A` and nonzero right-hand side `b` whose `0`-th GMRES iterate
has nonzero residual while the `2`-nd GMRES iterate attains the exact solution `A⁻¹ b`. -/
theorem exists_gmresIterate_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      IsUnit A ∧ A ≠ Aᵀ ∧
        b - A.toEuclideanLin (A.gmresIterate b 0 0) ≠ 0 ∧
        b - A.toEuclideanLin (A.gmresIterate b 0 2) = 0 ∧
        A.gmresIterate b 0 2 = A⁻¹.toEuclideanLin b := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (1 : ℝ) else if j = 1 then 2 else 0
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (2 : ℝ)
  have hdet : A.det = 2 := by
    rw [Matrix.det_fin_two]
    simp [A]
  have hA : IsUnit A :=
    A.isUnit_iff_isUnit_det.mpr (by rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hnsym : A ≠ Aᵀ := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp [A] at h01
  have hr0 : b - A.toEuclideanLin (A.gmresIterate b 0 0) ≠ 0 := by
    rw [gmresIterate_zero, map_zero, sub_zero]
    intro hb
    have h0 := congr_fun (congr_arg WithLp.ofLp hb) 0
    simp [b] at h0
  have hr2 : b - A.toEuclideanLin (A.gmresIterate b 0 2) = 0 :=
    sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hA b 0 (by simp)
  have hx2 : A.gmresIterate b 0 2 = A⁻¹.toEuclideanLin b := by
    have hAx : A.toEuclideanLin (A.gmresIterate b 0 2) = b := (sub_eq_zero.mp hr2).symm
    calc A.gmresIterate b 0 2
        = A⁻¹.toEuclideanLin (A.toEuclideanLin (A.gmresIterate b 0 2)) :=
          (inv_toEuclideanLin_apply hA _).1.symm
      _ = A⁻¹.toEuclideanLin b := by rw [hAx]
  exact ⟨A, b, hA, hnsym, hr0, hr2, hx2⟩

end FinTwoWitness

end Matrix
