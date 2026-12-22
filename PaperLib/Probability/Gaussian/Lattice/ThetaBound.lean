/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Anisotropic Gaussian Integrals, Trace-Determinant AM-GM, and Lattice Theta Bounds

This module develops spectral trace-determinant inequalities, multivariate anisotropic Gaussian
Lebesgue integrals, quadratic-form ellipsoid volumes, and uniform continuous-comparison upper
bounds for translated anisotropic Gaussian lattice sums in $\mathbb{R}^k$:

1. **Spectral trace-determinant AM-GM** (`PaperLib.Matrix`): for any positive semidefinite real
   matrix $A \in \mathrm{M}_n(\mathbb{R})$ on a nonempty finite index type (`card = n`), we prove
   $(\det A)^{1/n} \le \mathrm{tr}(A) / n$, with strict inequality whenever $A$ is positive
   definite and not a scalar multiple of the identity matrix.
2. **Anisotropic Gaussian integral and ellipsoid volume** (`PaperLib.MeasureTheory`): for a
   positive definite $k \times k$ real matrix $A$ and scale $t > 0$, spectral diagonalization on
   `EuclideanSpace ℝ (Fin k)` evaluates
   $$\int_{\mathbb{R}^k} e^{-t\, x^\top A x}\, \mathrm{d}x
     = \frac{(\pi / t)^{k/2}}{\sqrt{\det A}}$$
   and computes the Lebesgue volume of the sublevel ellipsoid $\{x \in \mathbb{R}^k : x^\top A x
   \le r\}$ for $k \ge 1$ and $r \ge 0$ in terms of $\Gamma(k/2 + 1)$ and $\sqrt{\det A}$.
3. **Translated anisotropic Gaussian lattice theta bound** (`PaperLib.ProbabilityTheory`): for any
   shift $\theta \in \mathbb{R}^k$, spacing $h > 0$, scale $t > 0$, and positive definite $A$,
   averaging the quadratic form over centered cubes $[-h/2, h/2)^k$ and applying Jensen's
   inequality to the convex map $s \mapsto e^{-t s}$ yields summability and the shift-uniform bound
   $$\sum_{z \in \mathbb{Z}^k} e^{-t\, (h(z + \theta))^\top A (h(z + \theta))}
     \le e^{t h^2 \mathrm{tr}(A) / 12}\, h^{-k}\, \frac{(\pi / t)^{k/2}}{\sqrt{\det A}},$$
   together with both an asymptotic $e^{t h^2 \mathrm{tr}(A) / 12} - 1 = O(h^2)$ estimate as
   $h \to 0$ and a concrete non-asymptotic $1 + \frac{t\,\mathrm{tr}(A)}{6} h^2$ upper bound for
   $t h^2 \mathrm{tr}(A) \le 12$.
4. **Concrete two-dimensional benchmark matrices** (`PaperLib.ProbabilityTheory`): the coupled
   non-scalar positive definite matrix $\bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 2 \end{smallmatrix}
   \bigr)$ and the rank-one positive semidefinite matrix
   $\bigl(\begin{smallmatrix} 1 & 0 \\ 0 & 0 \end{smallmatrix}\bigr)$ exhibit strict
   trace-determinant AM-GM and show that positive definiteness cannot be weakened to positive
   semidefiniteness for Gaussian integrability or lattice theta summability.

## Main definitions

- `PaperLib.ProbabilityTheory.anisotropicLatticeTerm`: the translated lattice Gaussian summand
  $\exp(-t\, (h(z + \theta))^\top A (h(z + \theta)))$.
- `PaperLib.ProbabilityTheory.coupledTwoByTwoMatrix`: the coupled non-scalar $2 \times 2$
  positive definite matrix $\bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 2 \end{smallmatrix}\bigr)$.
- `PaperLib.ProbabilityTheory.rankOneTwoByTwoMatrix`: the rank-one $2 \times 2$ positive
  semidefinite matrix $\bigl(\begin{smallmatrix} 1 & 0 \\ 0 & 0 \end{smallmatrix}\bigr)$.

## Main results

- `PaperLib.Matrix.PosSemidef.det_rpow_inv_card_le_trace_div_card`: spectral trace-determinant
  AM-GM inequality $(\det A)^{1/n} \le \mathrm{tr}(A) / n$ for positive semidefinite real matrices.
- `PaperLib.Matrix.PosDef.det_rpow_inv_card_lt_trace_div_card_of_ne_smul_one`: strict
  trace-determinant AM-GM inequality for non-scalar positive definite real matrices.
- `PaperLib.MeasureTheory.integrable_exp_neg_mul_quadForm`: Lebesgue integrability of
  $x \mapsto \exp(-t\, x^\top A x)$ on `EuclideanSpace ℝ (Fin k)` for positive definite $A$ and
  $t > 0$.
- `PaperLib.MeasureTheory.integral_exp_neg_mul_quadForm`: exact evaluation of the anisotropic
  Gaussian integral $(\pi / t)^{k/2} / \sqrt{\det A}$.
- `PaperLib.MeasureTheory.volume_real_quadForm_le`: exact Lebesgue volume of the quadratic-form
  ellipsoid $\{x \in \mathbb{R}^k : x^\top A x \le r\}$.
- `PaperLib.ProbabilityTheory.setAverage_centeredCube_quadForm`: exact second-moment identity on
  the centered half-open cube $[-h/2, h/2)^k$.
- `PaperLib.ProbabilityTheory.summable_anisotropicLatticeTerm` and
  `PaperLib.ProbabilityTheory.tsum_anisotropicLatticeTerm_le`: summability and uniform
  continuous-integral upper bound for translated anisotropic Gaussian lattice sums.
- `PaperLib.ProbabilityTheory.isBigO_exp_mul_sq_trace_sub_one`,
  `PaperLib.ProbabilityTheory.exp_mul_sq_trace_sub_one_le`, and
  `PaperLib.ProbabilityTheory.tsum_anisotropicLatticeTerm_le_one_add`: asymptotic $O(h^2)$ and
  explicit quadratic-error refinements of the lattice theta factor.
- `PaperLib.ProbabilityTheory.posDef_coupledTwoByTwoMatrix`,
  `PaperLib.ProbabilityTheory.coupledTwoByTwoMatrix_ne_smul_one`,
  `PaperLib.ProbabilityTheory.posSemidef_rankOneTwoByTwoMatrix`,
  `PaperLib.ProbabilityTheory.not_integrable_exp_neg_quadForm_rankOneTwoByTwoMatrix`, and
  `PaperLib.ProbabilityTheory.not_summable_anisotropicLatticeTerm_rankOneTwoByTwoMatrix`:
  concrete $2 \times 2$ positive definite and singular positive semidefinite sharpness results.

## References

- J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer, 1959,
  DOI: `10.1007/978-3-642-62035-5`.
- T. Hales, *Dense Sphere Packings*, Cambridge University Press, 2012,
  DOI: `10.1017/cbo9781139193894`.
- W. Banaszczyk, *New bounds in some transference theorems in the geometry of numbers*,
  Mathematische Annalen **296** (1993), 625–635, DOI: `10.1007/bf01445125`.
- K.-M. Chung, D. Dadush, F.-H. Liu, and C. Peikert, *On the Lattice Smoothing Parameter Problem*,
  2013 IEEE Conference on Computational Complexity (2013), 230–241, DOI: `10.1109/ccc.2013.31`.
- O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*,
  Proceedings of the 49th Annual ACM SIGACT Symposium on Theory of Computing (2017), 941–953,
  DOI: `10.1145/3055399.3055434`.
* Zijie Gu, *Gaussian Lower Bounds for Distinct Subset Sums in Higher Dimensions*,
  arXiv:2610.26970 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix RealInnerProductSpace

/-! ### Section 1: Spectral trace-determinant AM-GM inequalities -/

namespace PaperLib.Matrix

open _root_.Matrix

section SpectralAMGM

private lemma det_rpow_eq_prod_eigenvalues_rpow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : _root_.Matrix ι ι ℝ} (hA : A.PosSemidef) :
    A.det ^ (1 / (Fintype.card ι : ℝ)) =
      ∏ i : ι, hA.isHermitian.eigenvalues i ^ (1 / (Fintype.card ι : ℝ)) := by
  have hdet : A.det = ∏ i : ι, hA.isHermitian.eigenvalues i := by
    simpa using hA.isHermitian.det_eq_prod_eigenvalues
  rw [hdet, ← Real.finsetProd_rpow Finset.univ _ (fun i _ ↦ hA.eigenvalues_nonneg i)]

private lemma sum_inv_card_mul_eigenvalues_eq_trace_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : _root_.Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (∑ i : ι, (1 / (Fintype.card ι : ℝ)) * hA.eigenvalues i) =
      A.trace / (Fintype.card ι : ℝ) := by
  have htrace : A.trace = ∑ i : ι, hA.eigenvalues i := by
    simpa using hA.trace_eq_sum_eigenvalues
  rw [htrace, ← Finset.mul_sum]
  ring

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- **Spectral trace-determinant AM-GM inequality**: for any positive semidefinite real matrix
$A$ indexed by a nonempty finite type $\iota$ of cardinality $n$, its determinant and trace
satisfy $(\det A)^{1/n} \le \mathrm{tr}(A) / n$. -/
theorem PosSemidef.det_rpow_inv_card_le_trace_div_card {A : _root_.Matrix ι ι ℝ}
    (hA : A.PosSemidef) :
    A.det ^ (1 / (Fintype.card ι : ℝ)) ≤ A.trace / (Fintype.card ι : ℝ) := by
  have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let w : ι → ℝ := fun _ ↦ 1 / (Fintype.card ι : ℝ)
  have hw_sum : ∑ i : ι, w i = 1 := by simp [w, div_eq_mul_inv, hn_pos.ne']
  rw [det_rpow_eq_prod_eigenvalues_rpow hA, ← sum_inv_card_mul_eigenvalues_eq_trace_div hA.1]
  exact Real.geom_mean_le_arith_mean_weighted Finset.univ w hA.1.eigenvalues
    (fun _ _ ↦ by positivity) hw_sum (fun i _ ↦ hA.eigenvalues_nonneg i)

/-- **Strict spectral trace-determinant AM-GM inequality**: for any positive definite real matrix
$A$ indexed by a nonempty finite type $\iota$ of cardinality $n$, if $A$ is not a scalar multiple
of the identity matrix, then $(\det A)^{1/n} < \mathrm{tr}(A) / n$. -/
theorem PosDef.det_rpow_inv_card_lt_trace_div_card_of_ne_smul_one {A : _root_.Matrix ι ι ℝ}
    (hA : A.PosDef) (hne : ∀ c : ℝ, A ≠ c • 1) :
    A.det ^ (1 / (Fintype.card ι : ℝ)) < A.trace / (Fintype.card ι : ℝ) := by
  have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let w : ι → ℝ := fun _ ↦ 1 / (Fintype.card ι : ℝ)
  let z : ι → ℝ := hA.isHermitian.eigenvalues
  have hw_pos : ∀ i ∈ (Finset.univ : Finset ι), 0 < w i := fun _ _ ↦ by positivity
  have hw_sum : ∑ i : ι, w i = 1 := by simp [w, div_eq_mul_inv, hn_pos.ne']
  have hz_nonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ z i :=
    fun i _ ↦ hA.posSemidef.eigenvalues_nonneg i
  have hnot_const : ∃ j ∈ (Finset.univ : Finset ι), ∃ k ∈ (Finset.univ : Finset ι), z j ≠ z k := by
    by_contra! hconst
    let i₀ : ι := Classical.arbitrary ι
    let c : ℝ := z i₀
    have hz_eq : (RCLike.ofReal ∘ hA.isHermitian.eigenvalues : ι → ℝ) = fun _ ↦ c := by
      ext j
      exact hconst j (Finset.mem_univ j) i₀ (Finset.mem_univ i₀)
    have hdiag : diagonal (fun _ : ι ↦ c) = c • (1 : _root_.Matrix ι ι ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hspec : A = c • 1 := by
      have h1 := hA.isHermitian.spectral_theorem
      rw [hz_eq, hdiag, map_smul, map_one] at h1
      exact h1
    exact hne c hspec
  rw [det_rpow_eq_prod_eigenvalues_rpow hA.posSemidef,
    ← sum_inv_card_mul_eigenvalues_eq_trace_div hA.isHermitian]
  exact (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos Finset.univ w z hw_pos hw_sum
    hz_nonneg).mpr hnot_const

end SpectralAMGM

end PaperLib.Matrix

/-! ### Section 2: Anisotropic Gaussian integral and ellipsoid volume -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section AnisotropicGaussian

private lemma quadForm_eq_sum_eigenvalues_mul_sq {k : ℕ} {A : _root_.Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsHermitian) (x : EuclideanSpace ℝ (Fin k)) :
    x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) =
      ∑ j : Fin k, hA.eigenvalues j * ((hA.eigenvectorBasis.repr x).ofLp j) ^ 2 := by
  let b := hA.eigenvectorBasis
  let e := b.repr
  have hinner : x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = ⟪x, WithLp.toLp 2 (A *ᵥ x.ofLp)⟫ := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [hinner, ← e.inner_map_map]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoord : (e (WithLp.toLp 2 (A *ᵥ x.ofLp))).ofLp j =
      hA.eigenvalues j * (e x).ofLp j := by
    rw [b.repr_apply_apply _ j, b.repr_apply_apply x j]
    have hsymm : Aᵀ = A := hA.eq
    calc
      ⟪b j, WithLp.toLp 2 (A *ᵥ x.ofLp)⟫ = (b j).ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
        simp [PiLp.inner_apply, dotProduct, mul_comm]
      _ = (Aᵀ *ᵥ (b j).ofLp) ⬝ᵥ x.ofLp := by
        rw [_root_.Matrix.dotProduct_mulVec, ← _root_.Matrix.mulVec_transpose]
      _ = (A *ᵥ (b j).ofLp) ⬝ᵥ x.ofLp := by rw [hsymm]
      _ = (hA.eigenvalues j • (b j).ofLp) ⬝ᵥ x.ofLp := by rw [hA.mulVec_eigenvectorBasis j]
      _ = hA.eigenvalues j * ((b j).ofLp ⬝ᵥ x.ofLp) := by rw [smul_dotProduct, smul_eq_mul]
      _ = hA.eigenvalues j * ⟪b j, x⟫ := by simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [hcoord]
  ring

private lemma exp_neg_mul_quadForm_symm_toLp {k : ℕ} {A : _root_.Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsHermitian) (t : ℝ) (y : Fin k → ℝ) :
    Real.exp (-t * ((hA.eigenvectorBasis.repr.symm (WithLp.toLp 2 y)).ofLp ⬝ᵥ
      (A *ᵥ (hA.eigenvectorBasis.repr.symm (WithLp.toLp 2 y)).ofLp))) =
      ∏ j : Fin k, Real.exp (-(t * hA.eigenvalues j) * (y j) ^ 2) := by
  rw [← Real.exp_sum, quadForm_eq_sum_eigenvalues_mul_sq hA,
    LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma prod_sqrt_eigenvalues_eq_sqrt_det {k : ℕ} {A : _root_.Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) :
    (∏ j : Fin k, √(hA.isHermitian.eigenvalues j)) = √A.det := by
  have hdet : A.det = ∏ j : Fin k, hA.isHermitian.eigenvalues j := by
    simpa using hA.isHermitian.det_eq_prod_eigenvalues
  rw [hdet, Real.sqrt_prod _ fun j _ ↦ hA.eigenvalues_nonneg j]

/-- For a positive definite $k \times k$ real matrix $A$ and scale $t > 0$, the anisotropic
Gaussian density $x \mapsto \exp(-t\, x^\top A x)$ is Lebesgue integrable on
`EuclideanSpace ℝ (Fin k)`. -/
theorem integrable_exp_neg_mul_quadForm {k : ℕ} {A : _root_.Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ Real.exp (-t * (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp))))
      volume := by
  let e := hA.isHermitian.eigenvectorBasis.repr
  rw [← e.symm.measurePreserving.integrable_comp_emb e.symm.toHomeomorph.measurableEmbedding,
    ← (PiLp.volume_preserving_toLp (Fin k)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurableEmbedding]
  have hprod : Integrable
      (fun y : Fin k → ℝ ↦ ∏ j : Fin k, Real.exp (-(t * hA.isHermitian.eigenvalues j) * (y j) ^ 2))
      volume :=
    Integrable.fintype_prod fun j ↦
      integrable_exp_neg_mul_sq (mul_pos ht (hA.eigenvalues_pos j))
  exact hprod.congr (Filter.Eventually.of_forall fun y ↦
    (exp_neg_mul_quadForm_symm_toLp hA.isHermitian t y).symm)

/-- **Anisotropic Gaussian integral**: for a positive definite $k \times k$ real matrix $A$ and
scale $t > 0$,
$$\int_{\mathbb{R}^k} e^{-t\, x^\top A x}\, \mathrm{d}x
  = \frac{(\pi / t)^{k/2}}{\sqrt{\det A}}.$$ -/
theorem integral_exp_neg_mul_quadForm {k : ℕ} {A : _root_.Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) {t : ℝ} (ht : 0 < t) :
    (∫ x : EuclideanSpace ℝ (Fin k), Real.exp (-t * (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)))) =
      (Real.pi / t) ^ ((k : ℝ) / 2) / √A.det := by
  let e := hA.isHermitian.eigenvectorBasis.repr
  rw [← e.symm.measurePreserving.integral_comp e.symm.toHomeomorph.measurableEmbedding,
    ← (PiLp.volume_preserving_toLp (Fin k)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurableEmbedding]
  have hfun : (fun y : Fin k → ℝ ↦
      Real.exp (-t * ((e.symm (WithLp.toLp 2 y)).ofLp ⬝ᵥ
        (A *ᵥ (e.symm (WithLp.toLp 2 y)).ofLp)))) =
      fun y : Fin k → ℝ ↦
        ∏ j : Fin k, Real.exp (-(t * hA.isHermitian.eigenvalues j) * (y j) ^ 2) :=
    funext (exp_neg_mul_quadForm_symm_toLp hA.isHermitian t)
  change (∫ y : Fin k → ℝ,
      Real.exp (-t * ((e.symm (WithLp.toLp 2 y)).ofLp ⬝ᵥ
        (A *ᵥ (e.symm (WithLp.toLp 2 y)).ofLp)))) = _
  rw [hfun, integral_fintype_prod_volume_eq_prod
    (fun j (u : ℝ) ↦ Real.exp (-(t * hA.isHermitian.eigenvalues j) * u ^ 2))]
  have hpt : 0 ≤ Real.pi / t := by positivity
  have hfactor : (∏ j : Fin k, ∫ u : ℝ,
      Real.exp (-(t * hA.isHermitian.eigenvalues j) * u ^ 2)) =
      ∏ j : Fin k, (√(Real.pi / t) / √(hA.isHermitian.eigenvalues j)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [integral_gaussian, div_mul_eq_div_div, Real.sqrt_div hpt]
  rw [hfactor, Finset.prod_div_distrib, prod_sqrt_eigenvalues_eq_sqrt_det hA.posSemidef]
  congr 1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpt]
  ring_nf

/-- **Ellipsoid volume**: for $k \ge 1$, a positive definite $k \times k$ real matrix $A$, and
radius parameter $r \ge 0$, the real-valued Lebesgue volume of the sublevel ellipsoid
$\{x \in \mathbb{R}^k : x^\top A x \le r\}$ equals
$$\frac{\pi^{k/2}}{\Gamma(k/2 + 1)} \cdot \frac{r^{k/2}}{\sqrt{\det A}}.$$ -/
theorem volume_real_quadForm_le {k : ℕ} (hk : 1 ≤ k) {A : _root_.Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) {r : ℝ} (hr : 0 ≤ r) :
    volume.real {x : EuclideanSpace ℝ (Fin k) | x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) ≤ r} =
      (Real.pi ^ ((k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2 + 1)) * r ^ ((k : ℝ) / 2) / √A.det := by
  have hne : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  let e := hA.isHermitian.eigenvectorBasis.repr
  let M : _root_.Matrix (Fin k) (Fin k) ℝ :=
    _root_.Matrix.diagonal fun j ↦ √(hA.isHermitian.eigenvalues j)
  let L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) := _root_.Matrix.toEuclideanLin M
  have hdet_pos : 0 < √A.det := Real.sqrt_pos.mpr hA.det_pos
  have hdetL : LinearMap.det L = √A.det := by
    change LinearMap.det (_root_.Matrix.toEuclideanLin M) = √A.det
    rw [_root_.Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
    simpa [M] using prod_sqrt_eigenvalues_eq_sqrt_det hA.posSemidef
  have hset : {x : EuclideanSpace ℝ (Fin k) | x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) ≤ r} =
      e ⁻¹' (L ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) √r) := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) ≤ r ↔ ‖L (e x)‖ ≤ √r
    rw [quadForm_eq_sum_eigenvalues_mul_sq hA.isHermitian]
    have hnorm_sq : ‖L (e x)‖ ^ 2 =
        ∑ j : Fin k, hA.isHermitian.eigenvalues j * ((e x).ofLp j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hLj : (L (e x)).ofLp j = √(hA.isHermitian.eigenvalues j) * (e x).ofLp j := by
        simp [L, M, _root_.Matrix.toLpLin_apply, _root_.Matrix.mulVec_diagonal]
      rw [Real.norm_eq_abs, sq_abs, hLj, mul_pow,
        Real.sq_sqrt (hA.posSemidef.eigenvalues_nonneg j)]
    rw [← hnorm_sq]
    calc
      ‖L (e x)‖ ^ 2 ≤ r ↔ ‖L (e x)‖ ^ 2 ≤ (√r) ^ 2 := by rw [Real.sq_sqrt hr]
      _ ↔ ‖L (e x)‖ ≤ √r := sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg r)
  have hmeas_pre : MeasurableSet (L ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) √r) :=
    (L.continuous_of_finiteDimensional.measurable) measurableSet_closedBall
  have hvol : volume {x : EuclideanSpace ℝ (Fin k) | x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) ≤ r} =
      ENNReal.ofReal (√A.det)⁻¹ * ((ENNReal.ofReal √r) ^ k *
        ENNReal.ofReal (√Real.pi ^ k / Real.Gamma ((k : ℝ) / 2 + 1))) := by
    rw [hset, e.measurePreserving.measure_preimage hmeas_pre.nullMeasurableSet,
      Measure.addHaar_preimage_linearMap volume (by rw [hdetL]; exact hdet_pos.ne'),
      hdetL, abs_of_pos (inv_pos.mpr hdet_pos)]
    simpa [Fintype.card_fin] using
      congr_arg (ENNReal.ofReal (√A.det)⁻¹ * ·)
        (EuclideanSpace.volume_closedBall (Fin k) (0 : EuclideanSpace ℝ (Fin k)) √r)
  have hpi_pow : √Real.pi ^ k = Real.pi ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
    ring_nf
  have hr_pow : √r ^ k = r ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr]
    ring_nf
  have : 0 < Real.Gamma ((k : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [measureReal_def, hvol, ← ENNReal.ofReal_pow (Real.sqrt_nonneg r),
    ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg r) k),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hdet_pos.le),
    ENNReal.toReal_ofReal (by positivity), hpi_pow, hr_pow]
  ring

end AnisotropicGaussian

end PaperLib.MeasureTheory

/-! ### Section 3: Translated anisotropic Gaussian lattice theta upper bound -/

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section LatticeThetaBound

/-- The translated anisotropic Gaussian lattice summand at spacing $h \in \mathbb{R}$, shift
$\theta \in \mathbb{R}^k$, scale $t \in \mathbb{R}$, matrix $A \in \mathrm{M}_k(\mathbb{R})$, and
integer vector $z \in \mathbb{Z}^k$:
$$\exp\!\bigl(-t\, (h(z + \theta))^\top A (h(z + \theta))\bigr).$$ -/
noncomputable def anisotropicLatticeTerm {k : ℕ} (A : _root_.Matrix (Fin k) (Fin k) ℝ)
    (t h : ℝ) (θ : Fin k → ℝ) (z : Fin k → ℤ) : ℝ :=
  Real.exp (-t * ((h • ((fun j ↦ (z j : ℝ)) + θ)) ⬝ᵥ (A *ᵥ (h • ((fun j ↦ (z j : ℝ)) + θ)))))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.anisotropicLatticeTerm`. -/
theorem anisotropicLatticeTerm_def {k : ℕ} (A : _root_.Matrix (Fin k) (Fin k) ℝ)
    (t h : ℝ) (θ : Fin k → ℝ) (z : Fin k → ℤ) :
    anisotropicLatticeTerm A t h θ z =
      Real.exp (-t * ((h • ((fun j ↦ (z j : ℝ)) + θ)) ⬝ᵥ
        (A *ᵥ (h • ((fun j ↦ (z j : ℝ)) + θ))))) := by rfl

@[simp, grind =]
theorem anisotropicLatticeTerm_zero_left {k : ℕ} (t h : ℝ) (θ : Fin k → ℝ) (z : Fin k → ℤ) :
    anisotropicLatticeTerm (0 : _root_.Matrix (Fin k) (Fin k) ℝ) t h θ z = 1 := by
  simp [anisotropicLatticeTerm_def]

@[simp, grind =]
theorem anisotropicLatticeTerm_zero_scale {k : ℕ} (A : _root_.Matrix (Fin k) (Fin k) ℝ) (h : ℝ)
    (θ : Fin k → ℝ) (z : Fin k → ℤ) :
    anisotropicLatticeTerm A 0 h θ z = 1 := by simp [anisotropicLatticeTerm_def]

@[simp, grind =]
theorem anisotropicLatticeTerm_zero_spacings {k : ℕ} (A : _root_.Matrix (Fin k) (Fin k) ℝ) (t : ℝ)
    (θ : Fin k → ℝ) (z : Fin k → ℤ) :
    anisotropicLatticeTerm A t 0 θ z = 1 := by simp [anisotropicLatticeTerm_def]

@[simp, grind =]
theorem anisotropicLatticeTerm_zero_shift_zero {k : ℕ} (A : _root_.Matrix (Fin k) (Fin k) ℝ)
    (t h : ℝ) :
    anisotropicLatticeTerm A t h 0 0 = 1 := by simp [anisotropicLatticeTerm_def]

@[simp]
theorem anisotropicLatticeTerm_ne_zero {k : ℕ} (A : _root_.Matrix (Fin k) (Fin k) ℝ) (t h : ℝ)
    (θ : Fin k → ℝ) (z : Fin k → ℤ) :
    anisotropicLatticeTerm A t h θ z ≠ 0 := by
  rw [anisotropicLatticeTerm_def]; exact Real.exp_ne_zero _

/-- Every translated anisotropic Gaussian lattice summand is strictly positive. -/
theorem anisotropicLatticeTerm_pos {k : ℕ} (A : _root_.Matrix (Fin k) (Fin k) ℝ) (t h : ℝ)
    (θ : Fin k → ℝ) (z : Fin k → ℤ) :
    0 < anisotropicLatticeTerm A t h θ z := by
  rw [anisotropicLatticeTerm_def]; exact Real.exp_pos _

/-- Every translated anisotropic Gaussian lattice summand is nonnegative. -/
theorem anisotropicLatticeTerm_nonneg {k : ℕ} (A : _root_.Matrix (Fin k) (Fin k) ℝ) (t h : ℝ)
    (θ : Fin k → ℝ) (z : Fin k → ℤ) :
    0 ≤ anisotropicLatticeTerm A t h θ z :=
  (anisotropicLatticeTerm_pos A t h θ z).le

/-- When $A$ is positive semidefinite and $t \ge 0$, every lattice summand is at most $1$. -/
theorem anisotropicLatticeTerm_le_one {k : ℕ} {A : _root_.Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) (h : ℝ) (θ : Fin k → ℝ) (z : Fin k → ℤ) :
    anisotropicLatticeTerm A t h θ z ≤ 1 := by
  rw [anisotropicLatticeTerm_def, Real.exp_le_one_iff]
  have hquad : 0 ≤ (h • ((fun j ↦ (z j : ℝ)) + θ)) ⬝ᵥ
      (A *ᵥ (h • ((fun j ↦ (z j : ℝ)) + θ))) := by
    simpa using hA.dotProduct_mulVec_nonneg (h • ((fun j ↦ (z j : ℝ)) + θ))
  nlinarith

private lemma volume_centeredCube {k : ℕ} {h : ℝ} (hh : 0 ≤ h) :
    MeasureTheory.volume (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ico (-h / 2) (h / 2))) =
      ENNReal.ofReal (h ^ k) := by
  rw [_root_.MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Ico, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show h / 2 - -h / 2 = h by ring, ENNReal.ofReal_pow hh]

private lemma volume_real_centeredCube {k : ℕ} {h : ℝ} (hh : 0 ≤ h) :
    MeasureTheory.volume.real
        (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ico (-h / 2) (h / 2))) =
      h ^ k := by
  rw [_root_.MeasureTheory.measureReal_def, volume_centeredCube hh,
    ENNReal.toReal_ofReal (pow_nonneg hh k)]

private lemma setIntegral_Ico_centered_id (h : ℝ) :
    (∫ x : ℝ in Set.Ico (-h / 2) (h / 2), x) = 0 := by
  by_cases hh : 0 ≤ h
  · rw [_root_.MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), integral_id]
    ring
  · rw [Set.Ico_eq_empty (not_lt.mpr (by linarith)), _root_.MeasureTheory.setIntegral_empty]

private lemma setIntegral_Ico_centered_sq {h : ℝ} (hh : 0 ≤ h) :
    (∫ x : ℝ in Set.Ico (-h / 2) (h / 2), x ^ 2) = h ^ 3 / 12 := by
  rw [_root_.MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), integral_pow]
  ring

private lemma setIntegral_Ico_centered_one {h : ℝ} (hh : 0 ≤ h) :
    (∫ _ : ℝ in Set.Ico (-h / 2) (h / 2), (1 : ℝ)) = h := by
  simp only [_root_.MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
    _root_.MeasureTheory.measureReal_def, Real.volume_Ico]
  rw [show h / 2 - -h / 2 = h by ring, ENNReal.toReal_ofReal hh]

private lemma setIntegral_centeredCube_coord {k : ℕ} (h : ℝ) (j : Fin k) :
    (∫ u : Fin k → ℝ in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ico (-h / 2) (h / 2)), u j) = 0 := by
  have hfun : (fun u : Fin k → ℝ ↦ u j) =
      fun u : Fin k → ℝ ↦ ∏ m : Fin k, if m = j then u m else 1 := by ext u; simp
  rw [_root_.MeasureTheory.volume_pi, _root_.MeasureTheory.Measure.restrict_pi_pi, hfun,
    _root_.MeasureTheory.integral_fintype_prod_eq_prod (fun m (x : ℝ) ↦ if m = j then x else 1)]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [setIntegral_Ico_centered_id])

private lemma setIntegral_centeredCube_mul_coord {k : ℕ} {h : ℝ} (hh : 0 ≤ h) (i j : Fin k) :
    (∫ u : Fin k → ℝ in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ico (-h / 2) (h / 2)),
      u i * u j) = if i = j then h ^ k * (h ^ 2 / 12) else 0 := by
  by_cases hij : i = j
  · subst hij
    have hfun : (fun u : Fin k → ℝ ↦ u i * u i) =
        fun u : Fin k → ℝ ↦ ∏ m : Fin k, if m = i then (u m) ^ 2 else 1 := by ext u; simp [sq]
    simp only [↓reduceIte]
    rw [_root_.MeasureTheory.volume_pi, _root_.MeasureTheory.Measure.restrict_pi_pi, hfun,
      _root_.MeasureTheory.integral_fintype_prod_eq_prod
        (fun m (x : ℝ) ↦ if m = i then x ^ 2 else 1),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, setIntegral_Ico_centered_sq hh]
    have herase : (∏ x ∈ Finset.univ.erase i,
        ∫ u : ℝ in Set.Ico (-h / 2) (h / 2), (if x = i then u ^ 2 else 1)) =
        ∏ _x ∈ Finset.univ.erase i, h := by
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      simp only [Finset.ne_of_mem_erase hm, ↓reduceIte, setIntegral_Ico_centered_one hh]
    rw [herase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    obtain ⟨m, rfl⟩ :=
      Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt i.isLt))
    rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  · simp only [hij, ↓reduceIte]
    have hfun : (fun u : Fin k → ℝ ↦ u i * u j) =
        fun u : Fin k → ℝ ↦ ∏ m : Fin k, if m = i then u m else if m = j then u m else 1 := by
      ext u
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      have hrest : (∏ m ∈ (Finset.univ.erase i).erase j,
          (if m = i then u m else if m = j then u m else 1)) = 1 := by
        refine Finset.prod_eq_one fun m hm ↦ ?_
        simp [(Finset.mem_erase.mp hm).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1]
      rw [hrest]
      simp [Ne.symm hij]
    rw [_root_.MeasureTheory.volume_pi, _root_.MeasureTheory.Measure.restrict_pi_pi, hfun,
      _root_.MeasureTheory.integral_fintype_prod_eq_prod
        (fun m (x : ℝ) ↦ if m = i then x else if m = j then x else 1)]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [setIntegral_Ico_centered_id])

private lemma integrableOn_centeredCube_of_continuous {k : ℕ} (h : ℝ) {f : (Fin k → ℝ) → ℝ}
    (hf : Continuous f) :
    _root_.MeasureTheory.IntegrableOn f
      (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ico (-h / 2) (h / 2))) MeasureTheory.volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
    (Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self)

/-- **Centered-cube quadratic second-moment identity**: for any matrix
$A \in \mathrm{M}_k(\mathbb{R})$, center $\xi \in \mathbb{R}^k$, and side length $h > 0$, the
Lebesgue set average of $u \mapsto (\xi + u)^\top A (\xi + u)$ over $[-h/2, h/2)^k$ equals
$\xi^\top A \xi + \frac{h^2}{12}\,\mathrm{tr}(A)$. -/
theorem setAverage_centeredCube_quadForm {k : ℕ} (A : _root_.Matrix (Fin k) (Fin k) ℝ)
    {h : ℝ} (hh : 0 < h) (ξ : Fin k → ℝ) :
    (⨍ u : Fin k → ℝ in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ico (-h / 2) (h / 2)),
      (ξ + u) ⬝ᵥ (A *ᵥ (ξ + u))) = ξ ⬝ᵥ (A *ᵥ ξ) + h ^ 2 / 12 * A.trace := by
  let C₀ : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ : Fin k ↦ Set.Ico (-h / 2) (h / 2))
  have hexpand : (fun u : Fin k → ℝ ↦ (ξ + u) ⬝ᵥ (A *ᵥ (ξ + u))) =
      fun u : Fin k → ℝ ↦
        (ξ ⬝ᵥ (A *ᵥ ξ) + ∑ j : Fin k, (Aᵀ *ᵥ ξ + A *ᵥ ξ) j * u j) +
          ∑ i : Fin k, ∑ j : Fin k, A i j * (u i * u j) := by
    ext u
    simp only [_root_.Matrix.mulVec_add, add_dotProduct, dotProduct_add, Pi.add_apply]
    have hlin₁ : ξ ⬝ᵥ (A *ᵥ u) = ∑ j : Fin k, (Aᵀ *ᵥ ξ) j * u j := by
      rw [_root_.Matrix.dotProduct_mulVec, ← _root_.Matrix.mulVec_transpose]; rfl
    have hlin₂ : u ⬝ᵥ (A *ᵥ ξ) = ∑ j : Fin k, (A *ᵥ ξ) j * u j := by
      simp [dotProduct, mul_comm]
    have hquad : u ⬝ᵥ (A *ᵥ u) = ∑ i : Fin k, ∑ j : Fin k, A i j * (u i * u j) := by
      simp only [dotProduct, _root_.Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_lin : (∑ j : Fin k, (A *ᵥ ξ) j * u j) + ∑ j : Fin k, (Aᵀ *ᵥ ξ) j * u j =
        ∑ j : Fin k, ((Aᵀ *ᵥ ξ) j + (A *ᵥ ξ) j) * u j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin₁, hlin₂, hquad]
    linarith [hsum_lin]
  have hint_const : _root_.MeasureTheory.IntegrableOn (fun _ : Fin k → ℝ ↦ ξ ⬝ᵥ (A *ᵥ ξ)) C₀ :=
    integrableOn_centeredCube_of_continuous h continuous_const
  have hint_lin : _root_.MeasureTheory.IntegrableOn
      (fun u : Fin k → ℝ ↦ ∑ j : Fin k, (Aᵀ *ᵥ ξ + A *ᵥ ξ) j * u j) C₀ :=
    integrableOn_centeredCube_of_continuous h (by fun_prop)
  have hint_const_lin : _root_.MeasureTheory.IntegrableOn
      (fun u : Fin k → ℝ ↦ ξ ⬝ᵥ (A *ᵥ ξ) + ∑ j : Fin k, (Aᵀ *ᵥ ξ + A *ᵥ ξ) j * u j) C₀ :=
    hint_const.add hint_lin
  have hint_quad : _root_.MeasureTheory.IntegrableOn
      (fun u : Fin k → ℝ ↦ ∑ i : Fin k, ∑ j : Fin k, A i j * (u i * u j)) C₀ :=
    integrableOn_centeredCube_of_continuous h (by fun_prop)
  have hint_int : (∫ u in C₀, (ξ + u) ⬝ᵥ (A *ᵥ (ξ + u))) =
      h ^ k * (ξ ⬝ᵥ (A *ᵥ ξ) + h ^ 2 / 12 * A.trace) := by
    rw [hexpand, _root_.MeasureTheory.integral_add hint_const_lin hint_quad,
      _root_.MeasureTheory.integral_add hint_const hint_lin]
    have h1 : (∫ _u in C₀, ξ ⬝ᵥ (A *ᵥ ξ)) = h ^ k * (ξ ⬝ᵥ (A *ᵥ ξ)) := by
      rw [_root_.MeasureTheory.setIntegral_const, smul_eq_mul, volume_real_centeredCube hh.le]
    have h2 : (∫ u in C₀, ∑ j : Fin k, (Aᵀ *ᵥ ξ + A *ᵥ ξ) j * u j) = 0 := by
      rw [_root_.MeasureTheory.integral_finsetSum _ fun j _ ↦
        integrableOn_centeredCube_of_continuous h (by fun_prop)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [_root_.MeasureTheory.integral_const_mul, setIntegral_centeredCube_coord h j, mul_zero]
    have h3 : (∫ u in C₀, ∑ i : Fin k, ∑ j : Fin k, A i j * (u i * u j)) =
        h ^ k * (h ^ 2 / 12 * A.trace) := by
      rw [_root_.MeasureTheory.integral_finsetSum _ fun i _ ↦
        integrableOn_centeredCube_of_continuous h (by fun_prop)]
      have hinner_sum : ∀ i : Fin k,
          (∫ u in C₀, ∑ j : Fin k, A i j * (u i * u j)) = A i i * (h ^ k * (h ^ 2 / 12)) := by
        intro i
        rw [_root_.MeasureTheory.integral_finsetSum _ fun j _ ↦
          integrableOn_centeredCube_of_continuous h (by fun_prop)]
        have hterm : ∀ j : Fin k,
            (∫ u in C₀, A i j * (u i * u j)) =
              if i = j then A i j * (h ^ k * (h ^ 2 / 12)) else 0 := by
          intro j
          rw [_root_.MeasureTheory.integral_const_mul,
            setIntegral_centeredCube_mul_coord hh.le i j]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq]
        simp
      rw [Finset.sum_congr rfl fun i _ ↦ hinner_sum i, ← Finset.sum_mul, _root_.Matrix.trace]
      dsimp only [_root_.Matrix.diag_apply]
      ring
    rw [h1, h2, h3]
    ring
  rw [_root_.MeasureTheory.setAverage_eq, hint_int, volume_real_centeredCube hh.le, smul_eq_mul,
    inv_mul_cancel_left₀ (pow_ne_zero k hh.ne')]

private noncomputable def shiftedLatticeCube {k : ℕ} (h : ℝ) (θ : Fin k → ℝ) (z : Fin k → ℤ) :
    Set (Fin k → ℝ) :=
  Set.pi Set.univ fun j : Fin k ↦
    Set.Ico (h * ((z j : ℝ) + θ j) - h / 2) (h * ((z j : ℝ) + θ j) + h / 2)

private lemma measurableSet_shiftedLatticeCube {k : ℕ} (h : ℝ) (θ : Fin k → ℝ) (z : Fin k → ℤ) :
    MeasurableSet (shiftedLatticeCube h θ z) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private lemma pairwiseDisjoint_shiftedLatticeCube {k : ℕ} {h : ℝ} (hh : 0 < h) (θ : Fin k → ℝ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin k → ℤ)) (shiftedLatticeCube h θ) := by
  intro z₁ _ z₂ _ hz
  rw [Function.onFun, Set.disjoint_left]
  intro y hy₁ hy₂
  apply hz
  ext j
  have h₁ := hy₁ j (Set.mem_univ j)
  have h₂ := hy₂ j (Set.mem_univ j)
  simp only [Set.mem_Ico] at h₁ h₂
  have hlt₁ : (z₁ j : ℝ) - (z₂ j : ℝ) < 1 :=
    lt_of_mul_lt_mul_left (show h * ((z₁ j : ℝ) - (z₂ j : ℝ)) < h * 1 by linarith) hh.le
  have hgt₁ : (-1 : ℝ) < (z₁ j : ℝ) - (z₂ j : ℝ) :=
    lt_of_mul_lt_mul_left (show h * (-1 : ℝ) < h * ((z₁ j : ℝ) - (z₂ j : ℝ)) by linarith) hh.le
  have hlt_int : z₁ j - z₂ j < 1 := by exact_mod_cast hlt₁
  have hgt_int : -1 < z₁ j - z₂ j := by exact_mod_cast hgt₁
  omega

private lemma preimage_addLeft_shiftedLatticeCube {k : ℕ} (h : ℝ) (θ : Fin k → ℝ)
    (z : Fin k → ℤ) :
    (fun u : Fin k → ℝ ↦ h • ((fun j ↦ (z j : ℝ)) + θ) + u) ⁻¹' shiftedLatticeCube h θ z =
      Set.pi Set.univ (fun _ : Fin k ↦ Set.Ico (-h / 2) (h / 2)) := by
  ext u
  simp only [shiftedLatticeCube, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_Ico, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact forall_congr' fun _ ↦ ⟨fun hu ↦ ⟨by linarith, by linarith⟩,
    fun hu ↦ ⟨by linarith, by linarith⟩⟩

private lemma anisotropicLatticeTerm_mul_pow_le_setIntegral {k : ℕ}
    (A : _root_.Matrix (Fin k) (Fin k) ℝ)
    (t : ℝ) {h : ℝ} (hh : 0 < h) (θ : Fin k → ℝ) (z : Fin k → ℤ) :
    h ^ k * anisotropicLatticeTerm A t h θ z ≤
      Real.exp (t * h ^ 2 * A.trace / 12) *
        ∫ y in shiftedLatticeCube h θ z, Real.exp (-t * (y ⬝ᵥ (A *ᵥ y))) := by
  let ξ : Fin k → ℝ := h • ((fun j ↦ (z j : ℝ)) + θ)
  let C₀ : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ : Fin k ↦ Set.Ico (-h / 2) (h / 2))
  let g : ℝ → ℝ := fun s ↦ Real.exp (-t * s)
  let f : (Fin k → ℝ) → ℝ := fun u ↦ (ξ + u) ⬝ᵥ (A *ᵥ (ξ + u))
  have hg_conv : ConvexOn ℝ Set.univ g :=
    convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ (-t))
  have hvol_ne_zero : MeasureTheory.volume C₀ ≠ 0 := by
    rw [volume_centeredCube hh.le]; exact (ENNReal.ofReal_pos.mpr (pow_pos hh k)).ne'
  have hvol_ne_top : MeasureTheory.volume C₀ ≠ ⊤ := by
    rw [volume_centeredCube hh.le]; exact ENNReal.ofReal_ne_top
  have hjensen : g (⨍ u in C₀, f u) ≤ ⨍ u in C₀, g (f u) :=
    hg_conv.map_set_average_le (by fun_prop) isClosed_univ hvol_ne_zero hvol_ne_top
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
      (integrableOn_centeredCube_of_continuous h (by fun_prop))
      (integrableOn_centeredCube_of_continuous h (by fun_prop))
  have hexp_ident : anisotropicLatticeTerm A t h θ z =
      Real.exp (t * h ^ 2 * A.trace / 12) * g (⨍ u in C₀, f u) := by
    rw [anisotropicLatticeTerm_def, setAverage_centeredCube_quadForm A hh ξ]
    simp only [g, ξ, ← Real.exp_add]
    congr 1; ring
  have hshift_int : (∫ u in C₀, g (f u)) =
      ∫ y in shiftedLatticeCube h θ z, Real.exp (-t * (y ⬝ᵥ (A *ᵥ y))) := by
    have hpre : ((ξ + ·) ⁻¹' shiftedLatticeCube h θ z) = C₀ :=
      preimage_addLeft_shiftedLatticeCube h θ z
    rw [← hpre]
    exact (_root_.MeasureTheory.measurePreserving_add_left MeasureTheory.volume ξ
      ).setIntegral_preimage_emb
      (MeasurableEquiv.addLeft ξ).measurableEmbedding
      (fun y : Fin k → ℝ ↦ Real.exp (-t * (y ⬝ᵥ (A *ᵥ y)))) (shiftedLatticeCube h θ z)
  have hjensen' : g (⨍ u in C₀, f u) ≤
      (h ^ k)⁻¹ * ∫ y in shiftedLatticeCube h θ z, Real.exp (-t * (y ⬝ᵥ (A *ᵥ y))) :=
    hjensen.trans_eq (by
      rw [_root_.MeasureTheory.setAverage_eq, volume_real_centeredCube hh.le, smul_eq_mul,
        hshift_int])
  have hhk_pos : 0 < h ^ k := pow_pos hh k
  calc
    h ^ k * anisotropicLatticeTerm A t h θ z =
        Real.exp (t * h ^ 2 * A.trace / 12) * (h ^ k * g (⨍ u in C₀, f u)) := by
      rw [hexp_ident]; ring
    _ ≤ Real.exp (t * h ^ 2 * A.trace / 12) *
        (h ^ k * ((h ^ k)⁻¹ * ∫ y in shiftedLatticeCube h θ z,
          Real.exp (-t * (y ⬝ᵥ (A *ᵥ y))))) := by gcongr
    _ = Real.exp (t * h ^ 2 * A.trace / 12) *
        ∫ y in shiftedLatticeCube h θ z, Real.exp (-t * (y ⬝ᵥ (A *ᵥ y))) := by
      rw [mul_inv_cancel_left₀ hhk_pos.ne']

private lemma finset_sum_anisotropicLatticeTerm_le {k : ℕ} {A : _root_.Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) {t h : ℝ} (ht : 0 < t) (hh : 0 < h) (θ : Fin k → ℝ)
    (F : Finset (Fin k → ℤ)) :
    (∑ z ∈ F, anisotropicLatticeTerm A t h θ z) ≤
      Real.exp (t * h ^ 2 * A.trace / 12) * h ^ (-(k : ℝ)) *
        ((Real.pi / t) ^ ((k : ℝ) / 2) / √A.det) := by
  have hmp := PiLp.volume_preserving_toLp (Fin k)
  have hint_pi : _root_.MeasureTheory.Integrable
      (fun y : Fin k → ℝ ↦ Real.exp (-t * (y ⬝ᵥ (A *ᵥ y)))) MeasureTheory.volume :=
    (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurableEmbedding).mpr
      (PaperLib.MeasureTheory.integrable_exp_neg_mul_quadForm hA ht)
  have hint_eq : (∫ y : Fin k → ℝ, Real.exp (-t * (y ⬝ᵥ (A *ᵥ y)))) =
      (Real.pi / t) ^ ((k : ℝ) / 2) / √A.det := by
    rw [← PaperLib.MeasureTheory.integral_exp_neg_mul_quadForm hA ht,
      ← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurableEmbedding]
  have hsum_scaled : h ^ k * (∑ z ∈ F, anisotropicLatticeTerm A t h θ z) ≤
      Real.exp (t * h ^ 2 * A.trace / 12) * ((Real.pi / t) ^ ((k : ℝ) / 2) / √A.det) := by
    rw [Finset.mul_sum]
    calc
      ∑ z ∈ F, h ^ k * anisotropicLatticeTerm A t h θ z ≤
          ∑ z ∈ F, Real.exp (t * h ^ 2 * A.trace / 12) *
            ∫ y in shiftedLatticeCube h θ z, Real.exp (-t * (y ⬝ᵥ (A *ᵥ y))) :=
        Finset.sum_le_sum fun z _ ↦ anisotropicLatticeTerm_mul_pow_le_setIntegral A t hh θ z
      _ = Real.exp (t * h ^ 2 * A.trace / 12) *
          ∫ y in ⋃ z ∈ F, shiftedLatticeCube h θ z, Real.exp (-t * (y ⬝ᵥ (A *ᵥ y))) := by
        rw [← Finset.mul_sum, _root_.MeasureTheory.integral_biUnion_finset F
          (fun z _ ↦ measurableSet_shiftedLatticeCube h θ z)
          ((pairwiseDisjoint_shiftedLatticeCube hh θ).subset (Set.subset_univ _))
          (fun z _ ↦ hint_pi.integrableOn)]
      _ ≤ Real.exp (t * h ^ 2 * A.trace / 12) *
          ∫ y : Fin k → ℝ, Real.exp (-t * (y ⬝ᵥ (A *ᵥ y))) :=
        mul_le_mul_of_nonneg_left
          (_root_.MeasureTheory.setIntegral_le_integral hint_pi
            (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _))
          (Real.exp_nonneg _)
      _ = Real.exp (t * h ^ 2 * A.trace / 12) *
          ((Real.pi / t) ^ ((k : ℝ) / 2) / √A.det) := by rw [hint_eq]
  have hrpow : (h ^ k)⁻¹ = h ^ (-(k : ℝ)) := by rw [Real.rpow_neg hh.le, Real.rpow_natCast]
  calc
    (∑ z ∈ F, anisotropicLatticeTerm A t h θ z) =
        (h ^ k)⁻¹ * (h ^ k * ∑ z ∈ F, anisotropicLatticeTerm A t h θ z) := by
      rw [inv_mul_cancel_left₀ (pow_ne_zero k hh.ne')]
    _ ≤ (h ^ k)⁻¹ * (Real.exp (t * h ^ 2 * A.trace / 12) *
        ((Real.pi / t) ^ ((k : ℝ) / 2) / √A.det)) := by gcongr
    _ = Real.exp (t * h ^ 2 * A.trace / 12) * h ^ (-(k : ℝ)) *
        ((Real.pi / t) ^ ((k : ℝ) / 2) / √A.det) := by rw [hrpow]; ring

/-- For any positive definite $k \times k$ real matrix $A$, scale $t > 0$, spacing $h > 0$, and
shift $\theta \in \mathbb{R}^k$, the translated anisotropic Gaussian lattice series
$\sum_{z \in \mathbb{Z}^k} \exp(-t\, (h(z + \theta))^\top A (h(z + \theta)))$ is summable. -/
theorem summable_anisotropicLatticeTerm {k : ℕ} {A : _root_.Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) {t h : ℝ} (ht : 0 < t) (hh : 0 < h) (θ : Fin k → ℝ) :
    Summable (anisotropicLatticeTerm A t h θ) :=
  summable_of_sum_le (fun z ↦ anisotropicLatticeTerm_nonneg A t h θ z)
    (finset_sum_anisotropicLatticeTerm_le hA ht hh θ)

/-- **Translated anisotropic Gaussian lattice theta upper bound**: for any positive definite
$k \times k$ real matrix $A$, scale $t > 0$, spacing $h > 0$, and shift $\theta \in \mathbb{R}^k$,
$$\sum_{z \in \mathbb{Z}^k} e^{-t\, (h(z + \theta))^\top A (h(z + \theta))}
  \le e^{t h^2 \mathrm{tr}(A) / 12}\, h^{-k}\, \frac{(\pi / t)^{k/2}}{\sqrt{\det A}}.$$ -/
theorem tsum_anisotropicLatticeTerm_le {k : ℕ} {A : _root_.Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) {t h : ℝ} (ht : 0 < t) (hh : 0 < h) (θ : Fin k → ℝ) :
    (∑' z : Fin k → ℤ, anisotropicLatticeTerm A t h θ z) ≤
      Real.exp (t * h ^ 2 * A.trace / 12) * h ^ (-(k : ℝ)) *
        ((Real.pi / t) ^ ((k : ℝ) / 2) / √A.det) :=
  Real.tsum_le_of_sum_le (fun z ↦ anisotropicLatticeTerm_nonneg A t h θ z)
    (finset_sum_anisotropicLatticeTerm_le hA ht hh θ)

/-- As $h \to 0$, the multiplicative cube-averaging correction factor satisfies
$\exp(t h^2 \mathrm{tr}(A) / 12) - 1 = O(h^2)$. -/
theorem isBigO_exp_mul_sq_trace_sub_one {ι : Type*} [Fintype ι] (A : _root_.Matrix ι ι ℝ)
    (t : ℝ) :
    (fun h : ℝ ↦ Real.exp (t * h ^ 2 * A.trace / 12) - 1) =O[nhds 0] (fun h : ℝ ↦ h ^ 2) := by
  let c : ℝ := t * A.trace / 12
  have hderiv : HasDerivAt (fun u : ℝ ↦ Real.exp (c * u)) (Real.exp (c * 0) * (c * 1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul c).exp
  have hlin : (fun u : ℝ ↦ Real.exp (c * u) - 1) =O[nhds 0] (fun u : ℝ ↦ u) := by
    simpa using hderiv.isBigO_sub
  have htend : Filter.Tendsto (fun h : ℝ ↦ h ^ 2) (nhds 0) (nhds 0) := by
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  refine (hlin.comp_tendsto htend).congr' (Filter.Eventually.of_forall fun h ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  simp only [Function.comp_apply, c]
  ring_nf

/-- Quantitative small-mesh bound on the exponential trace correction factor: for $k \ge 1$,
positive definite $A$, $t > 0$, and $0 < h \le h_0$,
$$0 < \exp\!\Bigl(\frac{t h^2 \mathrm{tr}(A)}{12}\Bigr) - 1
  \le \Bigl(\frac{t\,\mathrm{tr}(A)}{12}
    \exp\!\Bigl(\frac{t h_0^2 \mathrm{tr}(A)}{12}\Bigr)\Bigr) h^2.$$ -/
theorem exp_mul_sq_trace_sub_one_le {k : ℕ} (hk : 1 ≤ k) {A : _root_.Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) {t h h₀ : ℝ} (ht : 0 < t) (hh : 0 < h) (hh₀ : h ≤ h₀) :
    0 < Real.exp (t * h ^ 2 * A.trace / 12) - 1 ∧
      Real.exp (t * h ^ 2 * A.trace / 12) - 1 ≤
        (t * A.trace / 12 * Real.exp (t * h₀ ^ 2 * A.trace / 12)) * h ^ 2 := by
  have hne : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have htr_pos : 0 < A.trace := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_pos (fun i _ ↦ hA.eigenvalues_pos i) Finset.univ_nonempty
  let u : ℝ := t * h ^ 2 * A.trace / 12
  let u₀ : ℝ := t * h₀ ^ 2 * A.trace / 12
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ u₀ := by dsimp [u, u₀]; gcongr
  refine ⟨sub_pos.mpr (Real.one_lt_exp_iff.mpr hu_pos), ?_⟩
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h2 : (1 - u) * Real.exp u ≤ 1 := by
    calc
      (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u := by gcongr
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : Real.exp u - 1 ≤ u * Real.exp u := by linarith
  have h4 : u * Real.exp u ≤ u * Real.exp u₀ :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu_le) hu_pos.le
  calc
    Real.exp u - 1 ≤ u * Real.exp u₀ := h3.trans h4
    _ = (t * A.trace / 12 * Real.exp u₀) * h ^ 2 := by dsimp [u]; ring

/-- **Explicit quadratic-error lattice theta upper bound**: when $A$ is positive definite,
$t > 0$, $h > 0$, and $t h^2 \mathrm{tr}(A) \le 12$, the exponential correction factor is at most
$1 + \frac{t\,\mathrm{tr}(A)}{6} h^2$, giving
$$\sum_{z \in \mathbb{Z}^k} e^{-t\, (h(z + \theta))^\top A (h(z + \theta))}
  \le \Bigl(1 + \frac{t\,\mathrm{tr}(A)}{6} h^2\Bigr)\, h^{-k}\,
      \frac{(\pi / t)^{k/2}}{\sqrt{\det A}}.$$ -/
theorem tsum_anisotropicLatticeTerm_le_one_add {k : ℕ} {A : _root_.Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) {t h : ℝ} (ht : 0 < t) (hh : 0 < h) (hsmall : t * h ^ 2 * A.trace ≤ 12)
    (θ : Fin k → ℝ) :
    (∑' z : Fin k → ℤ, anisotropicLatticeTerm A t h θ z) ≤
      (1 + t * A.trace / 6 * h ^ 2) * h ^ (-(k : ℝ)) *
        ((Real.pi / t) ^ ((k : ℝ) / 2) / √A.det) := by
  have htr_nonneg : 0 ≤ A.trace := by
    classical
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_nonneg fun i _ ↦ hA.posSemidef.eigenvalues_nonneg i
  let u : ℝ := t * h ^ 2 * A.trace / 12
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by dsimp [u]; linarith
  have hexp_le : Real.exp u ≤ 1 + 2 * u := by
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (sub_nonneg.mpr hu1) hu0 (sub_add_cancel 1 u)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith
  refine (tsum_anisotropicLatticeTerm_le hA ht hh θ).trans ?_
  have : 0 ≤ h ^ (-(k : ℝ)) * ((Real.pi / t) ^ ((k : ℝ) / 2) / √A.det) := by
    have : 0 ≤ √A.det := Real.sqrt_nonneg _
    positivity
  calc
    Real.exp u * h ^ (-(k : ℝ)) * ((Real.pi / t) ^ ((k : ℝ) / 2) / √A.det) =
        Real.exp u * (h ^ (-(k : ℝ)) * ((Real.pi / t) ^ ((k : ℝ) / 2) / √A.det)) := by ring
    _ ≤ (1 + 2 * u) * (h ^ (-(k : ℝ)) * ((Real.pi / t) ^ ((k : ℝ) / 2) / √A.det)) := by gcongr
    _ = (1 + t * A.trace / 6 * h ^ 2) * h ^ (-(k : ℝ)) *
        ((Real.pi / t) ^ ((k : ℝ) / 2) / √A.det) := by dsimp [u]; ring

end LatticeThetaBound

/-! ### Section 4: Concrete two-dimensional positive definite and singular PSD benchmarks -/

section ConcreteWitnesses

/-- The coupled non-scalar $2 \times 2$ real symmetric matrix
$\bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 2 \end{smallmatrix}\bigr)$ with eigenvalues $1$ and $3$,
determinant $3$, and trace $4$. -/
def coupledTwoByTwoMatrix : _root_.Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of ![![2, 1], ![1, 2]]

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.coupledTwoByTwoMatrix`. -/
theorem coupledTwoByTwoMatrix_def :
    coupledTwoByTwoMatrix = _root_.Matrix.of ![![(2 : ℝ), 1], ![1, 2]] := by rfl

@[simp, grind =]
theorem coupledTwoByTwoMatrix_det : coupledTwoByTwoMatrix.det = 3 := by
  rw [coupledTwoByTwoMatrix_def, _root_.Matrix.det_fin_two_of]; norm_num

@[simp, grind =]
theorem coupledTwoByTwoMatrix_trace : coupledTwoByTwoMatrix.trace = 4 := by
  rw [coupledTwoByTwoMatrix_def, _root_.Matrix.trace_fin_two_of]; norm_num

/-- The coupled matrix $\bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 2 \end{smallmatrix}\bigr)$ is
positive definite. -/
theorem posDef_coupledTwoByTwoMatrix : coupledTwoByTwoMatrix.PosDef := by
  refine _root_.Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [coupledTwoByTwoMatrix_def]
  · have hquad : star x ⬝ᵥ (coupledTwoByTwoMatrix *ᵥ x) =
        (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp only [Fin.sum_univ_two, dotProduct, _root_.Matrix.mulVec, coupledTwoByTwoMatrix_def,
        _root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
        _root_.Matrix.cons_val_fin_one, star_trivial]
      ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! hzero; apply hx; ext i; fin_cases i <;> simp [hzero]
    rcases hne with h0 | h1
    · have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0; positivity
    · have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1; positivity

/-- The coupled matrix $\bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 2 \end{smallmatrix}\bigr)$ is not a
scalar multiple of the $2 \times 2$ identity matrix. -/
theorem coupledTwoByTwoMatrix_ne_smul_one (c : ℝ) : coupledTwoByTwoMatrix ≠ c • 1 := by
  intro heq
  have h01 := congr_fun (congr_fun heq 0) 1
  simp [coupledTwoByTwoMatrix_def] at h01

private theorem coupledTwoByTwoMatrix_witnesses {t h r : ℝ} (ht : 0 < t) (hh : 0 < h) (hr : 0 ≤ r)
    (θ : Fin 2 → ℝ) :
    (3 : ℝ) ^ (1 / 2 : ℝ) < 2 ∧
      (∫ x : EuclideanSpace ℝ (Fin 2),
        Real.exp (-t * (x.ofLp ⬝ᵥ (coupledTwoByTwoMatrix *ᵥ x.ofLp)))) =
        Real.pi / (t * √3) ∧
      MeasureTheory.volume.real
        {x : EuclideanSpace ℝ (Fin 2) | x.ofLp ⬝ᵥ (coupledTwoByTwoMatrix *ᵥ x.ofLp) ≤ r} =
        Real.pi * r / √3 ∧
      (∑' z : Fin 2 → ℤ, anisotropicLatticeTerm coupledTwoByTwoMatrix t h θ z) ≤
        Real.exp (t * h ^ 2 / 3) * h ^ (-2 : ℝ) * (Real.pi / (t * √3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hamgm := PaperLib.Matrix.PosDef.det_rpow_inv_card_lt_trace_div_card_of_ne_smul_one
      posDef_coupledTwoByTwoMatrix coupledTwoByTwoMatrix_ne_smul_one
    norm_num [Fintype.card_fin] at hamgm; exact hamgm
  · rw [PaperLib.MeasureTheory.integral_exp_neg_mul_quadForm posDef_coupledTwoByTwoMatrix ht,
      coupledTwoByTwoMatrix_det, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    ring
  · rw [PaperLib.MeasureTheory.volume_real_quadForm_le (by decide) posDef_coupledTwoByTwoMatrix hr,
      coupledTwoByTwoMatrix_det, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
      Real.rpow_one, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    ring
  · have htheta := tsum_anisotropicLatticeTerm_le posDef_coupledTwoByTwoMatrix ht hh θ
    rw [coupledTwoByTwoMatrix_trace, coupledTwoByTwoMatrix_det] at htheta
    refine htheta.trans_eq ?_
    rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, show -((2 : ℕ) : ℝ) = -2 by norm_num,
      Real.rpow_one]
    ring_nf

/-- The rank-one $2 \times 2$ real positive semidefinite matrix
$\bigl(\begin{smallmatrix} 1 & 0 \\ 0 & 0 \end{smallmatrix}\bigr)$ with kernel spanned by $e_2$. -/
def rankOneTwoByTwoMatrix : _root_.Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of ![![1, 0], ![0, 0]]

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.rankOneTwoByTwoMatrix`. -/
theorem rankOneTwoByTwoMatrix_def :
    rankOneTwoByTwoMatrix = _root_.Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by rfl

@[simp, grind =]
theorem rankOneTwoByTwoMatrix_det : rankOneTwoByTwoMatrix.det = 0 := by
  rw [rankOneTwoByTwoMatrix_def, _root_.Matrix.det_fin_two_of]; norm_num

@[simp, grind =]
theorem rankOneTwoByTwoMatrix_trace : rankOneTwoByTwoMatrix.trace = 1 := by
  rw [rankOneTwoByTwoMatrix_def, _root_.Matrix.trace_fin_two_of]; norm_num

/-- The rank-one matrix $\bigl(\begin{smallmatrix} 1 & 0 \\ 0 & 0 \end{smallmatrix}\bigr)$ is
positive semidefinite. -/
theorem posSemidef_rankOneTwoByTwoMatrix : rankOneTwoByTwoMatrix.PosSemidef := by
  refine _root_.Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [rankOneTwoByTwoMatrix_def]
  · have hquad : star x ⬝ᵥ (rankOneTwoByTwoMatrix *ᵥ x) = (x 0) ^ 2 := by
      simp only [Fin.sum_univ_two, dotProduct, _root_.Matrix.mulVec, rankOneTwoByTwoMatrix_def,
        _root_.Matrix.of_apply, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
        _root_.Matrix.cons_val_fin_one, star_trivial]
      ring
    rw [hquad]; positivity

/-- **Sharpness of positive definiteness for Gaussian integrability**: although
`rankOneTwoByTwoMatrix` is positive semidefinite and nonzero, the function
$x \mapsto \exp(-x^\top A x) = \exp(-x_0^2)$ is not Lebesgue integrable on
`EuclideanSpace ℝ (Fin 2)` because it is constant along the second coordinate axis. -/
theorem not_integrable_exp_neg_quadForm_rankOneTwoByTwoMatrix :
    ¬ _root_.MeasureTheory.Integrable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-(x.ofLp ⬝ᵥ (rankOneTwoByTwoMatrix *ᵥ x.ofLp))))
      MeasureTheory.volume := by
  intro hint
  have hmp₁ := PiLp.volume_preserving_toLp (Fin 2)
  have hmp₂ : _root_.MeasureTheory.MeasurePreserving (@MeasurableEquiv.finTwoArrow ℝ _)
      MeasureTheory.volume
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    simpa [_root_.MeasureTheory.Measure.volume_eq_prod] using
      _root_.MeasureTheory.volume_preserving_finTwoArrow ℝ
  have hint_arrow : _root_.MeasureTheory.Integrable
      (fun y : Fin 2 → ℝ ↦ Real.exp (-(y 0) ^ 2)) MeasureTheory.volume := by
    have hcomp := (hmp₁.integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding).mpr hint
    refine hcomp.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Function.comp_apply, Fin.sum_univ_two, dotProduct,
      _root_.Matrix.mulVec, rankOneTwoByTwoMatrix_def, _root_.Matrix.of_apply,
      _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one, _root_.Matrix.cons_val_fin_one]
    congr 1; ring
  have hint_prod : _root_.MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ Real.exp (-p.1 ^ 2))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    rw [← hmp₂.integrable_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding]
    exact hint_arrow
  obtain ⟨x₁, hx₁⟩ := hint_prod.prod_right_ae.exists
  dsimp only at hx₁
  have hfin : _root_.MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume : _root_.MeasureTheory.Measure ℝ) :=
    (_root_.MeasureTheory.integrable_const_iff_isFiniteMeasure (Real.exp_ne_zero _)).mp hx₁
  exact hfin.measure_univ_lt_top.ne Real.volume_univ

/-- **Sharpness of positive definiteness for lattice theta summability**: for the singular
positive semidefinite matrix `rankOneTwoByTwoMatrix`, the unshifted lattice family
`anisotropicLatticeTerm rankOneTwoByTwoMatrix t h 0` is not summable over $\mathbb{Z}^2$ for any
$t, h \in \mathbb{R}$, since every point $(0, m)$ along the kernel axis contributes $1$. -/
theorem not_summable_anisotropicLatticeTerm_rankOneTwoByTwoMatrix (t h : ℝ) :
    ¬ Summable (anisotropicLatticeTerm rankOneTwoByTwoMatrix t h 0) := by
  intro hsum
  let emb : ℤ → Fin 2 → ℤ := fun m ↦ ![0, m]
  have hinj : Function.Injective emb := fun m₁ m₂ hm ↦ by simpa [emb] using congr_fun hm 1
  have hcomp : Summable (fun m : ℤ ↦ anisotropicLatticeTerm rankOneTwoByTwoMatrix t h 0 (emb m)) :=
    hsum.comp_injective hinj
  have hconst : (fun m : ℤ ↦ anisotropicLatticeTerm rankOneTwoByTwoMatrix t h 0 (emb m)) =
      fun _ : ℤ ↦ (1 : ℝ) := by
    ext m
    simp [anisotropicLatticeTerm_def, rankOneTwoByTwoMatrix_def, emb, Fin.sum_univ_two,
      dotProduct, _root_.Matrix.mulVec]
  rw [hconst] at hcomp
  have htend := hcomp.tendsto_cofinite_zero
  simp at htend

end ConcreteWitnesses

end PaperLib.ProbabilityTheory
