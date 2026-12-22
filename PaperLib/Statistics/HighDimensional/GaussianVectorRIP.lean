/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Cover
public import PaperLib.Probability.Concentration.JohnsonLindenstrauss
public import PaperLib.Statistics.HighDimensional.RestrictedIsometry

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import PaperLib.Statistics.HighDimensional.SparsePacking
import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP

/-!
# Gaussian Random Matrices and the Restricted Isometry Property

This module establishes the Baraniuk–Davenport–DeVore–Wakin (2008) proof that scaled i.i.d.
standard Gaussian sensing matrices satisfy the Restricted Isometry Property (RIP) of arbitrary
sparsity order `1 ≤ s ≤ n` and RIP constant `0 < δ < 1` with overwhelming probability once
$d \ge C\, \delta^{-2} s \log(e n / s)$, together with the rank-nullity impossibility bound for
$d < s \le n$, all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Scaled Gaussian sensing matrices**: `PaperLib.ProbabilityTheory.gaussianRIPMatrix` rescales
   `G : Fin d → Fin n → ℝ` by `1 / √d`, matching `ProbabilityTheory.gaussianProjectionLinearMap`
   and `ProbabilityTheory.jlGaussianMatrixMeasure` via `vecL2NormSq_gaussianRIPMatrix_mulVec`.
2. **Coordinate embeddings and deterministic sphere-net RIP**:
   `PaperLib.ProbabilityTheory.coordEmbed` and `PaperLib.ProbabilityTheory.supportEmbed` embed
   `s`-dimensional coordinate vectors and Euclidean vectors isometrically onto an `s`-element
   support `S : Finset (Fin n)`. `PaperLib.ProbabilityTheory.subspace_rip_of_isCover_sphere` and
   `PaperLib.ProbabilityTheory.isRestrictedIsometry_of_isCover_nets` upgrade `(δ / 9)`-net bounds
   within `1 ± δ / 3` on each `s`-dimensional coordinate sphere to `IsRestrictedIsometry s δ`.
3. **Gaussian Vector RIP**:
   `PaperLib.ProbabilityTheory.measureReal_not_isRestrictedIsometry_gaussianRIPMatrix_le` bounds
   the RIP failure probability across all `binom(n, s)` supports, while quadratic polarization on a
   `(1 / 4)`-net yields the universal-constant textbook bounds
   `PaperLib.ProbabilityTheory.measureReal_isRestrictedIsometry_gaussianRIPMatrix_ge` and
   `PaperLib.ProbabilityTheory.exists_isRestrictedIsometry_gaussianRIPMatrix` for all `1 ≤ s ≤ n`
   and `0 < δ < 1` under $d \ge C\, \delta^{-2} s \log(e n / s)$.
4. **Dimension-deficit impossibility**:
   `PaperLib.ProbabilityTheory.not_isRestrictedIsometry_of_lt` shows no `d × n` matrix can satisfy
   `IsRestrictedIsometry s δ` when `d < s ≤ n` and `δ < 1`.

## Main definitions

* `PaperLib.ProbabilityTheory.gaussianRIPMatrix`: scaled $d \times n$ Gaussian sensing matrix
  $G_{i,j} / \sqrt{d}$.
* `PaperLib.ProbabilityTheory.coordEmbed`, `PaperLib.ProbabilityTheory.supportEmbed`:
  order-preserving zero-padded coordinate embedding onto an `s`-element support
  `S : Finset (Fin n)`.

## Main results

* `PaperLib.ProbabilityTheory.vecL2NormSq_gaussianRIPMatrix_mulVec`
* `PaperLib.ProbabilityTheory.norm_supportEmbed`,
  `PaperLib.ProbabilityTheory.subspace_rip_of_isCover_sphere`,
  `PaperLib.ProbabilityTheory.isRestrictedIsometry_of_isCover_nets`
* `PaperLib.ProbabilityTheory.measureReal_not_isRestrictedIsometry_gaussianRIPMatrix_le`,
  `PaperLib.ProbabilityTheory.measureReal_isRestrictedIsometry_gaussianRIPMatrix_ge`,
  `PaperLib.ProbabilityTheory.exists_isRestrictedIsometry_gaussianRIPMatrix`
* `PaperLib.ProbabilityTheory.not_isRestrictedIsometry_of_lt`

## References

* R. G. Baraniuk, M. A. Davenport, R. DeVore, and M. B. Wakin, *A simple proof of the restricted
  isometry property for random matrices*, Constr. Approx. 28 (2008), 253–263,
  `doi:10.1007/s00365-007-9003-x`.
* E. J. Candès and T. Tao, *Decoding by linear programming*, IEEE Trans. Inform. Theory 51 (2005),
  4203–4215, `doi:10.1109/tit.2005.858979`.
* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser, 2013,
  `doi:10.1007/978-0-8176-4948-7`.
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018,
  `doi:10.1017/9781108231596`.
* Kiril Bangachev, Guy Bresler, Jonathan Kogan, Yury Polyanskiy, *Is Dimensionality a Barrier
  for Retrieval Models?*, arXiv:2605.23556 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Real Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

open _root_.Matrix _root_.ProbabilityTheory

/-! ### 1. Scaled Gaussian Measurement Matrix -/

section GaussianRIPMatrix

/-- Scaled $d \times n$ Gaussian measurement matrix with entries $G_{i, j} / \sqrt{d}$. -/
def gaussianRIPMatrix {d n : ℕ} (G : Fin d → Fin n → ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (1 / Real.sqrt (d : ℝ)) * G i j

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.gaussianRIPMatrix`. -/
lemma gaussianRIPMatrix_def {d n : ℕ} (G : Fin d → Fin n → ℝ) :
    gaussianRIPMatrix G = Matrix.of fun i j ↦ (1 / Real.sqrt (d : ℝ)) * G i j := by
  ext i j; simp [gaussianRIPMatrix]

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.gaussianRIPMatrix`. -/
@[simp, grind =]
lemma gaussianRIPMatrix_apply {d n : ℕ} (G : Fin d → Fin n → ℝ) (i : Fin d) (j : Fin n) :
    gaussianRIPMatrix G i j = (1 / Real.sqrt (d : ℝ)) * G i j := by
  simp [gaussianRIPMatrix]

/-- Bridge identity equating the squared $\ell_2$ norm of `gaussianRIPMatrix G *ᵥ v` with the
squared norm of `gaussianProjectionLinearMap G (WithLp.toLp 2 v)`. -/
theorem vecL2NormSq_gaussianRIPMatrix_mulVec {d n : ℕ} (G : Fin d → Fin n → ℝ) (v : Fin n → ℝ) :
    PaperLib.Matrix.vecL2NormSq (gaussianRIPMatrix G *ᵥ v) =
      ‖gaussianProjectionLinearMap G (WithLp.toLp 2 v)‖ ^ 2 := by
  rw [PaperLib.Matrix.vecL2NormSq_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (gaussianRIPMatrix G *ᵥ v) i = gaussianProjectionLinearMap G (WithLp.toLp 2 v) i := by
    rw [Matrix.mulVec, dotProduct, gaussianProjectionLinearMap_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [gaussianRIPMatrix_apply]; ring
  rw [hi, Real.norm_eq_abs, sq_abs]

end GaussianRIPMatrix

/-! ### 2. Coordinate Embeddings and Deterministic Sphere-Net RIP -/

section SphereNetRIP

/-- Zero-padded coordinate embedding of `Fin s → ℝ` into `Fin n → ℝ` onto an `s`-element
coordinate support `S : Finset (Fin n)` (`hS : S.card = s`) in increasing index order. -/
@[expose]
def coordEmbed {n s : ℕ} (S : Finset (Fin n)) (hS : S.card = s)
    (x : Fin s → ℝ) (j : Fin n) : ℝ :=
  if hj : j ∈ S then x ((S.orderIsoOfFin hS).symm ⟨j, hj⟩) else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.coordEmbed`. -/
lemma coordEmbed_def {n s : ℕ} (S : Finset (Fin n)) (hS : S.card = s)
    (x : Fin s → ℝ) (j : Fin n) :
    coordEmbed S hS x j = if hj : j ∈ S then x ((S.orderIsoOfFin hS).symm ⟨j, hj⟩) else 0 :=
  rfl

/-- Evaluation of `coordEmbed` at a coordinate `j ∈ S`. -/
@[simp]
lemma coordEmbed_apply_of_mem {n s : ℕ} (S : Finset (Fin n)) (hS : S.card = s)
    (x : Fin s → ℝ) {j : Fin n} (hj : j ∈ S) :
    coordEmbed S hS x j = x ((S.orderIsoOfFin hS).symm ⟨j, hj⟩) := by
  simp [coordEmbed, hj]

/-- Evaluation of `coordEmbed` at a coordinate `j ∉ S`. -/
@[simp]
lemma coordEmbed_apply_of_notMem {n s : ℕ} (S : Finset (Fin n)) (hS : S.card = s)
    (x : Fin s → ℝ) {j : Fin n} (hj : j ∉ S) :
    coordEmbed S hS x j = 0 := by
  simp [coordEmbed, hj]

/-- Zero vector maps to zero under `coordEmbed`. -/
@[simp]
lemma coordEmbed_zero {n s : ℕ} (S : Finset (Fin n)) (hS : S.card = s) :
    coordEmbed S hS 0 = 0 := by
  ext j; by_cases hj : j ∈ S <;> simp [hj]

/-- Linear embedding `EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)` onto the
coordinate subspace supported on `S` (`hS : S.card = s`). -/
@[expose]
def supportEmbed {n s : ℕ} (S : Finset (Fin n)) (hS : S.card = s) :
    EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (coordEmbed S hS x.ofLp)
  map_add' x y := by ext j; by_cases hj : j ∈ S <;> simp [coordEmbed, hj]
  map_smul' c x := by ext j; by_cases hj : j ∈ S <;> simp [coordEmbed, hj]

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.supportEmbed`. -/
lemma supportEmbed_def {n s : ℕ} (S : Finset (Fin n)) (hS : S.card = s)
    (x : EuclideanSpace ℝ (Fin s)) :
    supportEmbed S hS x = WithLp.toLp 2 (coordEmbed S hS x.ofLp) :=
  rfl

/-- Unwrapping `.ofLp` on `supportEmbed S hS x` recovers `coordEmbed S hS x.ofLp`. -/
@[simp]
lemma supportEmbed_ofLp {n s : ℕ} (S : Finset (Fin n)) (hS : S.card = s)
    (x : EuclideanSpace ℝ (Fin s)) :
    (supportEmbed S hS x).ofLp = coordEmbed S hS x.ofLp :=
  rfl

/-- `supportEmbed S hS` is an Euclidean isometry. -/
theorem norm_supportEmbed {n s : ℕ} (S : Finset (Fin n)) (hS : S.card = s)
    (x : EuclideanSpace ℝ (Fin s)) : ‖supportEmbed S hS x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_add_sum_compl S,
    Finset.sum_eq_zero (s := Sᶜ) fun j hj ↦ by
      simp [supportEmbed, coordEmbed, Finset.mem_compl.mp hj],
    add_zero, ← Finset.sum_attach S]
  exact Fintype.sum_equiv (S.orderIsoOfFin hS).symm _ _ fun j ↦ by
    simp [supportEmbed, coordEmbed, j.property]

private lemma mulVec_supportEmbed_eq_toLp {d n s : ℕ} (M : Matrix (Fin d) (Fin n) ℝ)
    (S : Finset (Fin n)) (hS : S.card = s) (x : EuclideanSpace ℝ (Fin s)) :
    PaperLib.Matrix.vecL2NormSq (M *ᵥ coordEmbed S hS x.ofLp) =
      ‖M.toEuclideanLin (supportEmbed S hS x)‖ ^ 2 := by
  rw [PaperLib.Matrix.vecL2NormSq_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (M *ᵥ coordEmbed S hS x.ofLp) i = M.toEuclideanLin (supportEmbed S hS x) i := rfl
  rw [hi, Real.norm_eq_abs, sq_abs]

private lemma exists_norm_sub_le_of_isCover {E : Type*} [SeminormedAddCommGroup E] {η : ℝ≥0}
    {s : Set E} {N : Finset E} (hcov : IsCover η s N) {x : E} (hx : x ∈ s) :
    ∃ y ∈ N, ‖x - y‖ ≤ (η : ℝ) := by
  obtain ⟨y, hy, hxy⟩ := hcov hx
  refine ⟨y, Finset.mem_coe.mp hy, ?_⟩
  have hdist : dist x y ≤ (η : ℝ) := by simpa [edist_dist] using hxy
  rwa [dist_eq_norm] at hdist

/-- **Deterministic sphere-net to subspace RIP lemma**: on an `s`-dimensional coordinate subspace
indexed by `S : Finset (Fin n)` (`S.card = s`), an `η`-net `N` (`η < 1`) of the unit sphere on
which `M *ᵥ coordEmbed S hS u.ofLp` satisfies `1 - ε₀ ≤ ‖·‖₂² ≤ 1 + ε₀` (`0 ≤ ε₀ < 1`) with
`0 ≤ √(1 - ε₀) - η * (√(1 + ε₀) / (1 - η))` forces the uniform two-sided bound on all vectors
`v` supported on `S`. -/
theorem subspace_rip_of_isCover_sphere {d n s : ℕ} (M : Matrix (Fin d) (Fin n) ℝ)
    (S : Finset (Fin n)) (hS : S.card = s) {η : ℝ≥0} (hη : (η : ℝ) < 1) {ε₀ : ℝ}
    (hε₀0 : 0 ≤ ε₀) (hε₀1 : ε₀ < 1)
    (hnonneg : 0 ≤ Real.sqrt (1 - ε₀) - (η : ℝ) * (Real.sqrt (1 + ε₀) / (1 - (η : ℝ))))
    {N : Finset (EuclideanSpace ℝ (Fin s))}
    (hN_cov : IsCover η (sphere (0 : EuclideanSpace ℝ (Fin s)) 1) N)
    (hnet : ∀ u ∈ N,
      (1 - ε₀) ≤ PaperLib.Matrix.vecL2NormSq (M *ᵥ coordEmbed S hS u.ofLp) ∧
      PaperLib.Matrix.vecL2NormSq (M *ᵥ coordEmbed S hS u.ofLp) ≤ (1 + ε₀))
    {v : Fin n → ℝ} (hv_supp : ∀ j ∉ S, v j = 0) :
    (Real.sqrt (1 - ε₀) - (η : ℝ) * (Real.sqrt (1 + ε₀) / (1 - (η : ℝ)))) ^ 2 *
        PaperLib.Matrix.vecL2NormSq v ≤
      PaperLib.Matrix.vecL2NormSq (M *ᵥ v) ∧
        PaperLib.Matrix.vecL2NormSq (M *ᵥ v) ≤
          (Real.sqrt (1 + ε₀) / (1 - (η : ℝ))) ^ 2 * PaperLib.Matrix.vecL2NormSq v := by
  let L : EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    M.toEuclideanLin.comp (supportEmbed S hS)
  have h1mη_pos : 0 < 1 - (η : ℝ) := sub_pos.mpr hη
  have hnet_norm : ∀ u ∈ N, Real.sqrt (1 - ε₀) ≤ ‖L u‖ ∧ ‖L u‖ ≤ Real.sqrt (1 + ε₀) := by
    intro u hu; obtain ⟨hlo, hhi⟩ := hnet u hu
    have hLu : ‖L u‖ ^ 2 = PaperLib.Matrix.vecL2NormSq (M *ᵥ coordEmbed S hS u.ofLp) :=
      (mulVec_supportEmbed_eq_toLp M S hS u).symm
    rw [← hLu] at hlo hhi
    exact ⟨(sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
        (by rwa [Real.sq_sqrt (sub_nonneg.mpr hε₀1.le)]),
      (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
        (by rwa [Real.sq_sqrt (add_nonneg zero_le_one hε₀0)])⟩
  rcases eq_or_ne s 0 with rfl | hs_pos
  · have hv0 : v = 0 := funext fun j ↦ hv_supp j (by simp [Finset.card_eq_zero.mp hS])
    subst hv0; simp
  · let x₀ : EuclideanSpace ℝ (Fin s) := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hs_pos⟩ 1
    obtain ⟨x_star, hx_star_mem, hx_star_max⟩ := (isCompact_sphere 0 1).exists_isMaxOn
      ⟨x₀, by simp [x₀]⟩ (L.continuous_of_finiteDimensional.norm.continuousOn)
    set A_sup : ℝ := ‖L x_star‖
    have hA_all : ∀ x : EuclideanSpace ℝ (Fin s), ‖L x‖ ≤ A_sup * ‖x‖ := fun x ↦ by
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let y : EuclideanSpace ℝ (Fin s) := ‖x‖⁻¹ • x
        have hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin s)) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
        have hLx : ‖L x‖ = ‖L y‖ * ‖x‖ := by
          conv_lhs => rw [show x = ‖x‖ • y by simp [y, smul_smul, mul_inv_cancel₀ hxn.ne']]
          rw [map_smul, norm_smul, Real.norm_of_nonneg hxn.le, mul_comm]
        rw [hLx]; exact mul_le_mul_of_nonneg_right (hx_star_max hy) hxn.le
    obtain ⟨u_star, hu_star_mem, hx_u_star⟩ := exists_norm_sub_le_of_isCover hN_cov hx_star_mem
    have hA_ineq : A_sup ≤ Real.sqrt (1 + ε₀) + (η : ℝ) * A_sup := calc
      A_sup = ‖L u_star + L (x_star - u_star)‖ := by rw [map_sub, add_sub_cancel]
      _ ≤ ‖L u_star‖ + ‖L (x_star - u_star)‖ := norm_add_le _ _
      _ ≤ Real.sqrt (1 + ε₀) + A_sup * ‖x_star - u_star‖ :=
        add_le_add (hnet_norm u_star hu_star_mem).2 (hA_all _)
      _ ≤ Real.sqrt (1 + ε₀) + (η : ℝ) * A_sup := by
        rw [mul_comm A_sup]
        exact add_le_add_right (mul_le_mul_of_nonneg_right hx_u_star (norm_nonneg _)) _
    have hA_bound : A_sup ≤ Real.sqrt (1 + ε₀) / (1 - (η : ℝ)) :=
      (le_div_iff₀ h1mη_pos).mpr (by linarith)
    let v_sub : EuclideanSpace ℝ (Fin s) :=
      WithLp.toLp 2 fun i : Fin s ↦ v (S.orderIsoOfFin hS i)
    have hv_eq : coordEmbed S hS v_sub.ofLp = v := by
      ext j; by_cases hj : j ∈ S
      · simp only [coordEmbed, hj, ↓reduceDIte, v_sub]
        change v ((S.orderIsoOfFin hS) ((S.orderIsoOfFin hS).symm ⟨j, hj⟩)) = v j; simp
      · simp [coordEmbed, hj, hv_supp j hj]
    have hv_norm : ‖v_sub‖ ^ 2 = PaperLib.Matrix.vecL2NormSq v := by
      rw [← norm_supportEmbed S hS v_sub, supportEmbed_def, EuclideanSpace.norm_sq_eq,
        PaperLib.Matrix.vecL2NormSq_def]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [hv_eq, Real.norm_eq_abs, sq_abs]
    by_cases hv0 : v_sub = 0
    · have hv_zero : v = 0 := by rw [← hv_eq, hv0]; simp
      subst hv_zero; simp
    · have hv_pos : 0 < ‖v_sub‖ := norm_pos_iff.mpr hv0
      let x : EuclideanSpace ℝ (Fin s) := ‖v_sub‖⁻¹ • v_sub
      have hx_mem : x ∈ sphere (0 : EuclideanSpace ℝ (Fin s)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
      obtain ⟨u, hu_mem, hxu⟩ := exists_norm_sub_le_of_isCover hN_cov hx_mem
      have hLx_hi : ‖L x‖ ≤ Real.sqrt (1 + ε₀) / (1 - (η : ℝ)) :=
        (hx_star_max hx_mem).trans hA_bound
      have hdiff : ‖L (u - x)‖ ≤ (η : ℝ) * (Real.sqrt (1 + ε₀) / (1 - (η : ℝ))) :=
        (hA_all _).trans (by
          rw [norm_sub_rev, mul_comm]
          exact mul_le_mul hxu hA_bound (norm_nonneg _) (by positivity))
      have htri : ‖L u‖ ≤ ‖L x‖ + ‖L (u - x)‖ :=
        (congrArg norm (by rw [map_sub, add_sub_cancel] : L u = L x + L (u - x))).le.trans
          (norm_add_le _ _)
      have hLx_lo : Real.sqrt (1 - ε₀) - (η : ℝ) * (Real.sqrt (1 + ε₀) / (1 - (η : ℝ))) ≤ ‖L x‖ :=
        by linarith [(hnet_norm u hu_mem).1]
      have hL_scale : PaperLib.Matrix.vecL2NormSq (M *ᵥ v) = ‖v_sub‖ ^ 2 * ‖L x‖ ^ 2 := by
        rw [← hv_eq, mulVec_supportEmbed_eq_toLp]
        change ‖L v_sub‖ ^ 2 = ‖v_sub‖ ^ 2 * ‖L x‖ ^ 2
        conv_lhs =>
          rw [show v_sub = ‖v_sub‖ • x by simp [x, smul_smul, mul_inv_cancel₀ hv_pos.ne'],
            map_smul, norm_smul, Real.norm_of_nonneg hv_pos.le, mul_pow]
      rw [hL_scale, ← hv_norm, mul_comm (‖v_sub‖ ^ 2)]
      exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnonneg hLx_lo 2) (sq_nonneg _),
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hLx_hi 2) (sq_nonneg _)⟩

private lemma rip_upper_const_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (Real.sqrt (1 + δ / 3) / (1 - δ / 9)) ^ 2 ≤ 1 + δ := by
  rw [div_pow, Real.sq_sqrt (by linarith),
    div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 - δ / 9))]
  have h1 : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have hdiff : (1 + δ) * (1 - δ / 9) ^ 2 - (1 + δ / 3) =
      δ * (19 + 17 * (1 - δ) + δ ^ 2) / 81 := by ring
  nlinarith [show 0 ≤ δ * (19 + 17 * (1 - δ) + δ ^ 2) / 81 by positivity]

private lemma rip_term_le_third {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (δ / 9) * (Real.sqrt (1 + δ / 3) / (1 - δ / 9)) ≤ δ / 3 := by
  have hsqrt_up : Real.sqrt (1 + δ / 3) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hdiv_le : Real.sqrt (1 + δ / 3) / (1 - δ / 9) ≤ 3 :=
    (div_le_iff₀ (by linarith : 0 < 1 - δ / 9)).mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hdiv_le (by positivity : 0 ≤ δ / 9)]

private lemma rip_lower_const_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 ≤ Real.sqrt (1 - δ / 3) - (δ / 9) * (Real.sqrt (1 + δ / 3) / (1 - δ / 9)) := by
  have hsqrt_lo : δ / 3 ≤ Real.sqrt (1 - δ / 3) := by
    rw [Real.le_sqrt (by positivity) (by linarith)]; nlinarith
  linarith [rip_term_le_third hδ0 hδ1]

private lemma rip_lower_const_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (Real.sqrt (1 - δ / 3) - (δ / 9) * (Real.sqrt (1 + δ / 3) / (1 - δ / 9))) ^ 2 := by
  have hterm := rip_term_le_third hδ0 hδ1
  have hsum_le : Real.sqrt (1 - δ / 3) + Real.sqrt (1 - δ) ≤ 2 := by
    linarith [Real.sqrt_le_one.mpr (by linarith : 1 - δ / 3 ≤ 1),
      Real.sqrt_le_one.mpr (by linarith : 1 - δ ≤ 1)]
  have hsq_diff : (Real.sqrt (1 - δ / 3) - Real.sqrt (1 - δ)) *
      (Real.sqrt (1 - δ / 3) + Real.sqrt (1 - δ)) = 2 * δ / 3 := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
  have hnonneg : 0 ≤ Real.sqrt (1 - δ / 3) - Real.sqrt (1 - δ) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith : 1 - δ ≤ 1 - δ / 3))
  have hdiff_ge : δ / 3 ≤ Real.sqrt (1 - δ / 3) - Real.sqrt (1 - δ) := by nlinarith
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith : Real.sqrt (1 - δ) ≤
    Real.sqrt (1 - δ / 3) - (δ / 9) * (Real.sqrt (1 + δ / 3) / (1 - δ / 9))) 2
  rwa [Real.sq_sqrt (by linarith)] at hsq

/-- **Deterministic sphere-net collection to matrix RIP**: if `s ≤ n`, `0 < δ < 1`, and each
`s`-element subset `S ⊆ Fin n` has a `(δ / 9)`-net `N S` of the unit sphere on which `M`
preserves squared Euclidean norms within `1 ± δ / 3`, then `M.IsRestrictedIsometry s δ`. -/
theorem isRestrictedIsometry_of_isCover_nets {d n s : ℕ} (M : Matrix (Fin d) (Fin n) ℝ)
    (hs : s ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (N : Finset (Fin n) → Finset (EuclideanSpace ℝ (Fin s)))
    (hN_cov : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      IsCover (⟨δ / 9, by positivity⟩ : ℝ≥0) (sphere (0 : EuclideanSpace ℝ (Fin s)) 1) (N S))
    (hnet : ∀ S, ∀ hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, ∀ u ∈ N S,
      (1 - δ / 3) ≤
        PaperLib.Matrix.vecL2NormSq
          (M *ᵥ coordEmbed S (Finset.mem_powersetCard.mp hS).2 u.ofLp) ∧
      PaperLib.Matrix.vecL2NormSq
          (M *ᵥ coordEmbed S (Finset.mem_powersetCard.mp hS).2 u.ofLp) ≤ (1 + δ / 3)) :
    M.IsRestrictedIsometry s δ := by
  rw [Matrix.isRestrictedIsometry_iff]
  refine ⟨hδ0.le, fun v ⟨S₀, hS₀card, hS₀supp⟩ ↦ ?_⟩
  obtain ⟨S, hS₀S, hScard⟩ :=
    Finset.exists_superset_card_eq hS₀card (by simpa [Fintype.card_fin] using hs)
  have hS_mem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard s :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
  have hsub := subspace_rip_of_isCover_sphere M S hScard
    (show ((⟨δ / 9, by positivity⟩ : ℝ≥0) : ℝ) < 1 by change δ / 9 < 1; linarith)
    (by positivity : 0 ≤ δ / 3) (by linarith : δ / 3 < 1)
    (rip_lower_const_nonneg hδ0 hδ1) (hN_cov S hS_mem) (hnet S hS_mem)
    (fun j hj ↦ hS₀supp j fun hj₀ ↦ hj (hS₀S hj₀))
  have hnorm_nn : 0 ≤ PaperLib.Matrix.vecL2NormSq v := PaperLib.Matrix.vecL2NormSq_nonneg v
  exact ⟨(mul_le_mul_of_nonneg_right (rip_lower_const_ge hδ0 hδ1) hnorm_nn).trans hsub.1,
    hsub.2.trans (mul_le_mul_of_nonneg_right (rip_upper_const_le hδ0 hδ1) hnorm_nn)⟩

private lemma subspace_rip_of_isCover_sphere_quarter {d n s : ℕ} (M : Matrix (Fin d) (Fin n) ℝ)
    (S : Finset (Fin n)) (hS : S.card = s) {δ : ℝ}
    {N : Finset (EuclideanSpace ℝ (Fin s))}
    (hN_sub : (N : Set (EuclideanSpace ℝ (Fin s))) ⊆ sphere 0 1)
    (hN_cov : IsCover (1 / 4 : ℝ≥0) (sphere (0 : EuclideanSpace ℝ (Fin s)) 1) N)
    (hnet : ∀ u ∈ N,
      1 - δ / 2 ≤ PaperLib.Matrix.vecL2NormSq (M *ᵥ coordEmbed S hS u.ofLp) ∧
      PaperLib.Matrix.vecL2NormSq (M *ᵥ coordEmbed S hS u.ofLp) ≤ 1 + δ / 2)
    {v : Fin n → ℝ} (hv_supp : ∀ j ∉ S, v j = 0) :
    (1 - δ) * PaperLib.Matrix.vecL2NormSq v ≤ PaperLib.Matrix.vecL2NormSq (M *ᵥ v) ∧
      PaperLib.Matrix.vecL2NormSq (M *ᵥ v) ≤ (1 + δ) * PaperLib.Matrix.vecL2NormSq v := by
  rcases eq_or_ne s 0 with rfl | hs_pos
  · have hv0 : v = 0 := funext fun j ↦ hv_supp j (by simp [Finset.card_eq_zero.mp hS])
    subst hv0; simp
  · let L : EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      M.toEuclideanLin.comp (supportEmbed S hS)
    let Q : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) → ℝ :=
      fun x y ↦ inner ℝ (L x) (L y) - inner ℝ x y
    have hQ_self : ∀ x, Q x x = ‖L x‖ ^ 2 - ‖x‖ ^ 2 := fun x ↦ by
      simp [Q]
    have hQ_comm : ∀ x y, Q x y = Q y x := fun x y ↦ by
      simp [Q, real_inner_comm]
    have hQ_add_left : ∀ x y z, Q (x + y) z = Q x z + Q y z := fun x y z ↦ by
      simp only [Q, map_add, inner_add_left]; ring
    have hQ_sub_left : ∀ x y z, Q (x - y) z = Q x z - Q y z := fun x y z ↦ by
      simp only [Q, map_sub, inner_sub_left]; ring
    have hQ_sub_right : ∀ x y z, Q x (y - z) = Q x y - Q x z := fun x y z ↦ by
      simp only [Q, map_sub, inner_sub_right]; ring
    have hQ_smul_left : ∀ (c : ℝ) x y, Q (c • x) y = c * Q x y := fun c x y ↦ by
      simp only [Q, map_smul, real_inner_smul_left]; ring
    have hQ_smul_right : ∀ (c : ℝ) x y, Q x (c • y) = c * Q x y := fun c x y ↦ by
      simp only [Q, map_smul, real_inner_smul_right]; ring
    let x₀ : EuclideanSpace ℝ (Fin s) := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hs_pos⟩ 1
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin s) ↦ |Q x x|) := by
      simp_rw [hQ_self]
      exact continuous_abs.comp ((L.continuous_of_finiteDimensional.norm.pow 2).sub
        (continuous_norm.pow 2))
    obtain ⟨x_star, hx_star_mem, hx_star_max⟩ := (isCompact_sphere 0 1).exists_isMaxOn
      ⟨x₀, by simp [x₀]⟩ hcont.continuousOn
    set A_sup : ℝ := |Q x_star x_star|
    have hA_nn : 0 ≤ A_sup := abs_nonneg _
    have hA_diag : ∀ z : EuclideanSpace ℝ (Fin s), |Q z z| ≤ A_sup * ‖z‖ ^ 2 := fun z ↦ by
      by_cases hz : z = 0
      · subst hz; simp [Q]
      · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
        let y : EuclideanSpace ℝ (Fin s) := ‖z‖⁻¹ • z
        have hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin s)) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzn.ne']
        have hQz : Q z z = ‖z‖ ^ 2 * Q y y := by
          conv_lhs => rw [show z = ‖z‖ • y by simp [y, smul_smul, mul_inv_cancel₀ hzn.ne']]
          rw [hQ_smul_left, hQ_smul_right]; ring
        rw [hQz, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hx_star_max hy) (sq_nonneg _)
    have hQ_bilin : ∀ x y : EuclideanSpace ℝ (Fin s), |Q x y| ≤ A_sup * ‖x‖ * ‖y‖ := fun x y ↦ by
      by_cases hx : x = 0
      · subst hx; simp [Q]
      · by_cases hy : y = 0
        · subst hy; simp [Q]
        · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
          have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hy
          let x' : EuclideanSpace ℝ (Fin s) := ‖x‖⁻¹ • x
          let y' : EuclideanSpace ℝ (Fin s) := ‖y‖⁻¹ • y
          have hx'n : ‖x'‖ = 1 := by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxp.ne']
          have hy'n : ‖y'‖ = 1 := by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyp.ne']
          have hpol : 4 * Q x' y' = Q (x' + y') (x' + y') - Q (x' - y') (x' - y') := by
            rw [hQ_add_left, hQ_sub_left]
            simp only [Q, map_add, map_sub, inner_add_right, inner_sub_right]
            rw [real_inner_comm (L y') (L x'), real_inner_comm y' x']; ring
          have hpar : ‖x' + y'‖ ^ 2 + ‖x' - y'‖ ^ 2 = 4 := by
            have hp := parallelogram_law_with_norm ℝ x' y'
            rw [hx'n, hy'n] at hp; linarith
          have hunit : |Q x' y'| ≤ A_sup := by
            have h4 : 4 * |Q x' y'| ≤ 4 * A_sup := calc
              4 * |Q x' y'| = |4 * Q x' y'| := by
                rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
              _ = |Q (x' + y') (x' + y') - Q (x' - y') (x' - y')| := by rw [hpol]
              _ ≤ |Q (x' + y') (x' + y')| + |Q (x' - y') (x' - y')| := abs_sub _ _
              _ ≤ A_sup * ‖x' + y'‖ ^ 2 + A_sup * ‖x' - y'‖ ^ 2 :=
                add_le_add (hA_diag _) (hA_diag _)
              _ = A_sup * (‖x' + y'‖ ^ 2 + ‖x' - y'‖ ^ 2) := by ring
              _ = 4 * A_sup := by rw [hpar]; ring
            linarith
          have hsc : Q x y = ‖x‖ * ‖y‖ * Q x' y' := by
            conv_lhs =>
              rw [show x = ‖x‖ • x' by simp [x', smul_smul, mul_inv_cancel₀ hxp.ne'],
                show y = ‖y‖ • y' by simp [y', smul_smul, mul_inv_cancel₀ hyp.ne'],
                hQ_smul_left, hQ_smul_right]
            ring
          rw [hsc, abs_mul, abs_of_nonneg (mul_nonneg hxp.le hyp.le), mul_assoc A_sup]
          rw [mul_comm (‖x‖ * ‖y‖)]
          exact mul_le_mul_of_nonneg_right hunit (mul_nonneg hxp.le hyp.le)
    obtain ⟨u_star, hu_star_mem, hx_u_star⟩ := exists_norm_sub_le_of_isCover hN_cov hx_star_mem
    have hu_star_norm : ‖u_star‖ = 1 := mem_sphere_zero_iff_norm.mp (hN_sub hu_star_mem)
    have hx_star_norm : ‖x_star‖ = 1 := mem_sphere_zero_iff_norm.mp hx_star_mem
    have hQu_star : |Q u_star u_star| ≤ δ / 2 := by
      have hLu : ‖L u_star‖ ^ 2 =
          PaperLib.Matrix.vecL2NormSq (M *ᵥ coordEmbed S hS u_star.ofLp) :=
        (mulVec_supportEmbed_eq_toLp M S hS u_star).symm
      rw [hQ_self, hu_star_norm, one_pow, hLu]
      exact abs_le.mpr ⟨by linarith [(hnet u_star hu_star_mem).1],
        by linarith [(hnet u_star hu_star_mem).2]⟩
    have hdiff_Q : Q x_star x_star - Q u_star u_star =
        Q (x_star - u_star) x_star + Q u_star (x_star - u_star) := by
      rw [hQ_sub_left, hQ_sub_right]; ring
    have hA_bound : A_sup ≤ δ := by
      have h1 : A_sup ≤ |Q u_star u_star| + |Q (x_star - u_star) x_star| +
          |Q u_star (x_star - u_star)| := by
        have htri : A_sup ≤
            |Q u_star u_star| + |Q x_star x_star - Q u_star u_star| := by
          change |Q x_star x_star| ≤ _
          simpa [add_sub_cancel] using abs_add_le (Q u_star u_star)
            (Q x_star x_star - Q u_star u_star)
        rw [hdiff_Q] at htri
        have htri2 := abs_add_le (Q (x_star - u_star) x_star) (Q u_star (x_star - u_star))
        linarith
      have h2 : |Q (x_star - u_star) x_star| ≤ (1 / 4 : ℝ) * A_sup := by
        refine (hQ_bilin _ _).trans ?_
        rw [hx_star_norm, mul_one]
        exact ((mul_le_mul_of_nonneg_left (by simpa using hx_u_star) hA_nn).trans_eq (by ring))
      have h3 : |Q u_star (x_star - u_star)| ≤ (1 / 4 : ℝ) * A_sup := by
        refine (hQ_bilin _ _).trans ?_
        rw [hu_star_norm, mul_one, norm_sub_rev]
        rw [norm_sub_rev] at hx_u_star
        exact ((mul_le_mul_of_nonneg_left (by simpa using hx_u_star) hA_nn).trans_eq (by ring))
      linarith
    let v_sub : EuclideanSpace ℝ (Fin s) :=
      WithLp.toLp 2 fun i : Fin s ↦ v (S.orderIsoOfFin hS i)
    have hv_eq : coordEmbed S hS v_sub.ofLp = v := by
      ext j; by_cases hj : j ∈ S
      · simp only [coordEmbed, hj, ↓reduceDIte, v_sub]
        change v ((S.orderIsoOfFin hS) ((S.orderIsoOfFin hS).symm ⟨j, hj⟩)) = v j; simp
      · simp [coordEmbed, hj, hv_supp j hj]
    have hv_norm : ‖v_sub‖ ^ 2 = PaperLib.Matrix.vecL2NormSq v := by
      rw [← norm_supportEmbed S hS v_sub, supportEmbed_def, EuclideanSpace.norm_sq_eq,
        PaperLib.Matrix.vecL2NormSq_def]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [hv_eq, Real.norm_eq_abs, sq_abs]
    have hL_v : PaperLib.Matrix.vecL2NormSq (M *ᵥ v) = ‖L v_sub‖ ^ 2 := by
      rw [← hv_eq, mulVec_supportEmbed_eq_toLp]; rfl
    have hQv : |PaperLib.Matrix.vecL2NormSq (M *ᵥ v) - PaperLib.Matrix.vecL2NormSq v| ≤
        δ * PaperLib.Matrix.vecL2NormSq v := by
      rw [hL_v, ← hv_norm, ← hQ_self v_sub]
      exact (hA_diag v_sub).trans (mul_le_mul_of_nonneg_right hA_bound (sq_nonneg _))
    exact ⟨by linarith [(abs_le.mp hQv).1], by linarith [(abs_le.mp hQv).2]⟩

private lemma isRestrictedIsometry_of_isCover_quarter_nets {d n s : ℕ}
    (M : Matrix (Fin d) (Fin n) ℝ) (hs : s ≤ n) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (N : Finset (Fin n) → Finset (EuclideanSpace ℝ (Fin s)))
    (hN_sub : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      (N S : Set (EuclideanSpace ℝ (Fin s))) ⊆ sphere 0 1)
    (hN_cov : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      IsCover (1 / 4 : ℝ≥0) (sphere (0 : EuclideanSpace ℝ (Fin s)) 1) (N S))
    (hnet : ∀ S, ∀ hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, ∀ u ∈ N S,
      1 - δ / 2 ≤
        PaperLib.Matrix.vecL2NormSq
          (M *ᵥ coordEmbed S (Finset.mem_powersetCard.mp hS).2 u.ofLp) ∧
      PaperLib.Matrix.vecL2NormSq
          (M *ᵥ coordEmbed S (Finset.mem_powersetCard.mp hS).2 u.ofLp) ≤ 1 + δ / 2) :
    M.IsRestrictedIsometry s δ := by
  rw [Matrix.isRestrictedIsometry_iff]
  refine ⟨hδ0, fun v ⟨S₀, hS₀card, hS₀supp⟩ ↦ ?_⟩
  obtain ⟨S, hS₀S, hScard⟩ :=
    Finset.exists_superset_card_eq hS₀card (by simpa [Fintype.card_fin] using hs)
  have hS_mem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard s :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
  exact subspace_rip_of_isCover_sphere_quarter M S hScard (hN_sub S hS_mem)
    (hN_cov S hS_mem) (hnet S hS_mem) (fun j hj ↦ hS₀supp j fun hj₀ ↦ hj (hS₀S hj₀))

end SphereNetRIP

/-! ### 3. Baraniuk–Davenport–DeVore–Wakin Gaussian Vector RIP -/

section GaussianVectorRIP

private lemma measurableSet_isRestrictedIsometry_gaussianRIPMatrix (d n s : ℕ) (hs : s ≤ n)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    MeasurableSet {G : Fin d → Fin n → ℝ | (gaussianRIPMatrix G).IsRestrictedIsometry s δ} := by
  let supports := (Finset.univ : Finset (Fin n)).powersetCard s
  let embedQ (S : {S : Finset (Fin n) // S ∈ supports}) (q : Fin s → ℚ) : Fin n → ℝ :=
    coordEmbed S.val (Finset.mem_powersetCard.mp S.property).2 fun i ↦ (q i : ℝ)
  let good : Set (Fin d → Fin n → ℝ) :=
    ⋂ S : {S : Finset (Fin n) // S ∈ supports}, ⋂ q : Fin s → ℚ,
      {G | (1 - δ) * PaperLib.Matrix.vecL2NormSq (embedQ S q) ≤
          PaperLib.Matrix.vecL2NormSq (gaussianRIPMatrix G *ᵥ embedQ S q) ∧
        PaperLib.Matrix.vecL2NormSq (gaussianRIPMatrix G *ᵥ embedQ S q) ≤
          (1 + δ) * PaperLib.Matrix.vecL2NormSq (embedQ S q)}
  have heq : {G : Fin d → Fin n → ℝ | (gaussianRIPMatrix G).IsRestrictedIsometry s δ} = good := by
    ext G
    simp only [good, Set.mem_iInter, Set.mem_ofPred_eq, Matrix.isRestrictedIsometry_iff,
      hδ, true_and]
    refine ⟨fun h S q ↦ h (embedQ S q) ⟨S.val, (Finset.mem_powersetCard.mp S.property).2.le,
      fun j hj ↦ by simp [embedQ, hj]⟩, fun h v ⟨S₀, hS₀card, hS₀supp⟩ ↦ ?_⟩
    obtain ⟨S, hS₀S, hScard⟩ :=
      Finset.exists_superset_card_eq hS₀card (by simpa [Fintype.card_fin] using hs)
    let Ssub : {S : Finset (Fin n) // S ∈ supports} :=
      ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩⟩
    let embedR : (Fin s → ℝ) → Fin n → ℝ := coordEmbed S hScard
    let x₀ : Fin s → ℝ := fun i ↦ v (S.orderIsoOfFin hScard i)
    have hv_eq : embedR x₀ = v := by
      ext j; by_cases hj : j ∈ S
      · simp only [embedR, coordEmbed, hj, ↓reduceDIte, x₀]
        change v ((S.orderIsoOfFin hScard) ((S.orderIsoOfFin hScard).symm ⟨j, hj⟩)) = v j; simp
      · simp [embedR, hj, hS₀supp j fun hj₀ ↦ hj (hS₀S hj₀)]
    have hcont_embed : Continuous embedR := continuous_pi fun j ↦ by
      by_cases hj : j ∈ S
      · simpa [embedR, coordEmbed, hj] using
          continuous_apply ((S.orderIsoOfFin hScard).symm ⟨j, hj⟩)
      · simpa [embedR, coordEmbed, hj] using continuous_const
    have hcont_L2 (m : ℕ) : Continuous (fun y : Fin m → ℝ ↦ PaperLib.Matrix.vecL2NormSq y) := by
      simp_rw [PaperLib.Matrix.vecL2NormSq_def]
      exact _root_.continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).pow 2
    have hcont_mulL2 :
        Continuous (fun y : Fin n → ℝ ↦ PaperLib.Matrix.vecL2NormSq (gaussianRIPMatrix G *ᵥ y)) :=
      (hcont_L2 d).comp (continuous_pi fun i ↦ by
        change Continuous (fun y : Fin n → ℝ ↦ ∑ j : Fin n, gaussianRIPMatrix G i j * y j)
        exact _root_.continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul (continuous_apply j))
    have hclosed : IsClosed {x : Fin s → ℝ | (1 - δ) * PaperLib.Matrix.vecL2NormSq (embedR x) ≤
          PaperLib.Matrix.vecL2NormSq (gaussianRIPMatrix G *ᵥ embedR x) ∧
        PaperLib.Matrix.vecL2NormSq (gaussianRIPMatrix G *ᵥ embedR x) ≤
          (1 + δ) * PaperLib.Matrix.vecL2NormSq (embedR x)} :=
      (isClosed_le (continuous_const.mul ((hcont_L2 n).comp hcont_embed))
        (hcont_mulL2.comp hcont_embed)).inter
        (isClosed_le (hcont_mulL2.comp hcont_embed)
          (continuous_const.mul ((hcont_L2 n).comp hcont_embed)))
    have hdense : DenseRange (fun (q : Fin s → ℚ) (i : Fin s) ↦ (q i : ℝ)) :=
      DenseRange.piMap (f := fun _ : Fin s ↦ ((↑) : ℚ → ℝ)) fun _ ↦ Rat.denseRange_cast
    have hx₀_mem : x₀ ∈ {x : Fin s → ℝ | (1 - δ) * PaperLib.Matrix.vecL2NormSq (embedR x) ≤
          PaperLib.Matrix.vecL2NormSq (gaussianRIPMatrix G *ᵥ embedR x) ∧
        PaperLib.Matrix.vecL2NormSq (gaussianRIPMatrix G *ᵥ embedR x) ≤
          (1 + δ) * PaperLib.Matrix.vecL2NormSq (embedR x)} :=
      hdense.induction_on x₀ hclosed fun q ↦ by
        simpa only [Set.mem_ofPred_eq, embedR, embedQ, Ssub] using h Ssub q
    simpa only [Set.mem_ofPred_eq, hv_eq] using hx₀_mem
  rw [heq]
  refine MeasurableSet.iInter fun S ↦ MeasurableSet.iInter fun q ↦ ?_
  have hmeas_mul : Measurable (fun G : Fin d → Fin n → ℝ ↦
      PaperLib.Matrix.vecL2NormSq (gaussianRIPMatrix G *ᵥ embedQ S q)) := by
    simp_rw [PaperLib.Matrix.vecL2NormSq_def, Matrix.mulVec, dotProduct, gaussianRIPMatrix_apply]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply i))).mul
        measurable_const).pow_const 2
  exact (measurableSet_le measurable_const hmeas_mul).inter
    (measurableSet_le hmeas_mul measurable_const)

/-- **Baraniuk–Davenport–DeVore–Wakin non-asymptotic Gaussian vector RIP tail bound**:
for `1 ≤ d`, `s ≤ n`, and `0 < δ < 1`, setting `ε₀ = δ / 3` and `η = δ / 9`, the failure
probability under `jlGaussianMatrixMeasure d n` that `gaussianRIPMatrix G` fails
`IsRestrictedIsometry s δ` is at most
`2 * (n.choose s) * (1 + 2 / η)^s * exp (-d * (ε₀^2 / 2 - ε₀^3 / 3) / 2)`. -/
theorem measureReal_not_isRestrictedIsometry_gaussianRIPMatrix_le {d n s : ℕ}
    (hd : 1 ≤ d) (hsn : s ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (jlGaussianMatrixMeasure d n).real
        {G | ¬ (gaussianRIPMatrix G).IsRestrictedIsometry s δ} ≤
      2 * (n.choose s : ℝ) * (1 + 2 / (δ / 9)) ^ s *
        Real.exp (-(d : ℝ) * ((δ / 3) ^ 2 / 2 - (δ / 3) ^ 3 / 3) / 2) := by
  let ε₀ : ℝ := δ / 3
  let η : ℝ≥0 := ⟨δ / 9, by positivity⟩
  obtain ⟨N₀, hN₀_sub, hN₀_cov, hN₀_card⟩ := exists_finset_isCover_sphere_euclideanSpace s
    (show η ≠ 0 from fun h ↦ by
      have hval : (η : ℝ) = 0 := congrArg NNReal.toReal h; change δ / 9 = 0 at hval; linarith)
  let supports := (Finset.univ : Finset (Fin n)).powersetCard s
  let badPair : (Σ S : {S : Finset (Fin n) // S ∈ supports}, EuclideanSpace ℝ (Fin s)) →
      Set (Fin d → Fin n → ℝ) := fun ⟨S, u⟩ ↦
    {G | PaperLib.Matrix.vecL2NormSq (gaussianRIPMatrix G *ᵥ (supportEmbed S.val
        (Finset.mem_powersetCard.mp S.property).2 u).ofLp) < 1 - ε₀ ∨
      1 + ε₀ < PaperLib.Matrix.vecL2NormSq (gaussianRIPMatrix G *ᵥ (supportEmbed S.val
        (Finset.mem_powersetCard.mp S.property).2 u).ofLp)}
  let idxSet := Finset.univ.sigma fun _ : {S : Finset (Fin n) // S ∈ supports} ↦ N₀
  have hsub : {G : Fin d → Fin n → ℝ | ¬ (gaussianRIPMatrix G).IsRestrictedIsometry s δ} ⊆
      ⋃ p ∈ idxSet, badPair p := by
    intro G hG; by_contra hnot; simp only [Set.mem_iUnion, not_exists] at hnot; apply hG
    refine isRestrictedIsometry_of_isCover_nets (gaussianRIPMatrix G) hsn hδ0 hδ1
      (fun _ ↦ N₀) (fun _ _ ↦ hN₀_cov) fun S hS u hu ↦ ?_
    have hgood := hnot ⟨⟨S, hS⟩, u⟩ (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hu⟩)
    simp only [badPair, Set.mem_ofPred_eq, not_or, not_lt, supportEmbed_ofLp] at hgood
    exact hgood
  have hterm : ∀ p ∈ idxSet, (jlGaussianMatrixMeasure d n).real (badPair p) ≤
      2 * Real.exp (-(d : ℝ) * (ε₀ ^ 2 / 2 - ε₀ ^ 3 / 3) / 2) := by
    rintro ⟨⟨S, hS⟩, u⟩ hp
    let v_eucl := supportEmbed S (Finset.mem_powersetCard.mp hS).2 u
    have hv_norm : ‖v_eucl‖ = 1 := by
      simpa [v_eucl, norm_supportEmbed] using
        mem_sphere_zero_iff_norm.mp (hN₀_sub (Finset.mem_sigma.mp hp).2)
    have hbad_eq : badPair ⟨⟨S, hS⟩, u⟩ =
        {G | ‖gaussianProjectionLinearMap G v_eucl‖ ^ 2 < (1 - ε₀) * ‖v_eucl‖ ^ 2 ∨
          (1 + ε₀) * ‖v_eucl‖ ^ 2 < ‖gaussianProjectionLinearMap G v_eucl‖ ^ 2} := by
      ext G; simp only [badPair, Set.mem_ofPred_eq, vecL2NormSq_gaussianRIPMatrix_mulVec,
        WithLp.toLp_ofLp, hv_norm, one_pow, mul_one]; rfl
    rw [hbad_eq]
    exact measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le hd
      (by positivity : 0 ≤ ε₀) (by dsimp [ε₀]; linarith : ε₀ < 1) v_eucl
  have hcard : (idxSet.card : ℝ) ≤ (n.choose s : ℝ) * (1 + 2 / (δ / 9)) ^ s := by
    rw [Finset.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      show supports.card = n.choose s by simp [supports, Fintype.card_fin], smul_eq_mul,
      Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left
      (by have : (η : ℝ) = δ / 9 := rfl; rwa [← this]) (Nat.cast_nonneg _)
  calc (jlGaussianMatrixMeasure d n).real {G | ¬ (gaussianRIPMatrix G).IsRestrictedIsometry s δ}
      ≤ (jlGaussianMatrixMeasure d n).real (⋃ p ∈ idxSet, badPair p) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ p ∈ idxSet, (jlGaussianMatrixMeasure d n).real (badPair p) :=
        measureReal_biUnion_finset_le idxSet badPair
    _ ≤ ∑ _p ∈ idxSet, (2 * Real.exp (-(d : ℝ) * (ε₀ ^ 2 / 2 - ε₀ ^ 3 / 3) / 2)) :=
        Finset.sum_le_sum hterm
    _ = (idxSet.card : ℝ) * (2 * Real.exp (-(d : ℝ) * (ε₀ ^ 2 / 2 - ε₀ ^ 3 / 3) / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n.choose s : ℝ) * (1 + 2 / (δ / 9)) ^ s) *
          (2 * Real.exp (-(d : ℝ) * (ε₀ ^ 2 / 2 - ε₀ ^ 3 / 3) / 2)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * (n.choose s : ℝ) * (1 + 2 / (δ / 9)) ^ s *
          Real.exp (-(d : ℝ) * ((δ / 3) ^ 2 / 2 - (δ / 3) ^ 3 / 3) / 2) := by ring

private lemma measureReal_not_isRestrictedIsometry_gaussianRIPMatrix_quarter_le {d n s : ℕ}
    (hd : 1 ≤ d) (hsn : s ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (jlGaussianMatrixMeasure d n).real
        {G | ¬ (gaussianRIPMatrix G).IsRestrictedIsometry s δ} ≤
      2 * (n.choose s : ℝ) * 9 ^ s *
        Real.exp (-(d : ℝ) * ((δ / 2) ^ 2 / 2 - (δ / 2) ^ 3 / 3) / 2) := by
  let ε₀ : ℝ := δ / 2
  let η : ℝ≥0 := 1 / 4
  obtain ⟨N₀, hN₀_sub, hN₀_cov, hN₀_card⟩ := exists_finset_isCover_sphere_euclideanSpace s
    (by norm_num : η ≠ 0)
  let supports := (Finset.univ : Finset (Fin n)).powersetCard s
  let badPair : (Σ S : {S : Finset (Fin n) // S ∈ supports}, EuclideanSpace ℝ (Fin s)) →
      Set (Fin d → Fin n → ℝ) := fun ⟨S, u⟩ ↦
    {G | PaperLib.Matrix.vecL2NormSq (gaussianRIPMatrix G *ᵥ (supportEmbed S.val
        (Finset.mem_powersetCard.mp S.property).2 u).ofLp) < 1 - ε₀ ∨
      1 + ε₀ < PaperLib.Matrix.vecL2NormSq (gaussianRIPMatrix G *ᵥ (supportEmbed S.val
        (Finset.mem_powersetCard.mp S.property).2 u).ofLp)}
  let idxSet := Finset.univ.sigma fun _ : {S : Finset (Fin n) // S ∈ supports} ↦ N₀
  have hsub : {G : Fin d → Fin n → ℝ | ¬ (gaussianRIPMatrix G).IsRestrictedIsometry s δ} ⊆
      ⋃ p ∈ idxSet, badPair p := by
    intro G hG; by_contra hnot; simp only [Set.mem_iUnion, not_exists] at hnot; apply hG
    refine isRestrictedIsometry_of_isCover_quarter_nets (gaussianRIPMatrix G) hsn hδ0.le
      (fun _ ↦ N₀) (fun _ _ ↦ hN₀_sub) (fun _ _ ↦ hN₀_cov) fun S hS u hu ↦ ?_
    have hgood := hnot ⟨⟨S, hS⟩, u⟩ (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hu⟩)
    simp only [badPair, Set.mem_ofPred_eq, not_or, not_lt, supportEmbed_ofLp] at hgood
    exact hgood
  have hterm : ∀ p ∈ idxSet, (jlGaussianMatrixMeasure d n).real (badPair p) ≤
      2 * Real.exp (-(d : ℝ) * (ε₀ ^ 2 / 2 - ε₀ ^ 3 / 3) / 2) := by
    rintro ⟨⟨S, hS⟩, u⟩ hp
    let v_eucl := supportEmbed S (Finset.mem_powersetCard.mp hS).2 u
    have hv_norm : ‖v_eucl‖ = 1 := by
      simpa [v_eucl, norm_supportEmbed] using
        mem_sphere_zero_iff_norm.mp (hN₀_sub (Finset.mem_sigma.mp hp).2)
    have hbad_eq : badPair ⟨⟨S, hS⟩, u⟩ =
        {G | ‖gaussianProjectionLinearMap G v_eucl‖ ^ 2 < (1 - ε₀) * ‖v_eucl‖ ^ 2 ∨
          (1 + ε₀) * ‖v_eucl‖ ^ 2 < ‖gaussianProjectionLinearMap G v_eucl‖ ^ 2} := by
      ext G; simp only [badPair, Set.mem_ofPred_eq, vecL2NormSq_gaussianRIPMatrix_mulVec,
        WithLp.toLp_ofLp, hv_norm, one_pow, mul_one]; rfl
    rw [hbad_eq]
    exact measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le hd
      (by positivity : 0 ≤ ε₀) (by dsimp [ε₀]; linarith : ε₀ < 1) v_eucl
  have hcard : (idxSet.card : ℝ) ≤ (n.choose s : ℝ) * 9 ^ s := by
    rw [Finset.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      show supports.card = n.choose s by simp [supports, Fintype.card_fin], smul_eq_mul,
      Nat.cast_mul]
    have hN₀_le : (N₀.card : ℝ) ≤ 9 ^ s := by
      refine hN₀_card.trans_eq ?_
      have h9 : (1 + 2 / ((η : ℝ≥0) : ℝ)) = 9 := by norm_num [η]
      rw [h9]
    exact mul_le_mul_of_nonneg_left hN₀_le (Nat.cast_nonneg _)
  calc (jlGaussianMatrixMeasure d n).real {G | ¬ (gaussianRIPMatrix G).IsRestrictedIsometry s δ}
      ≤ (jlGaussianMatrixMeasure d n).real (⋃ p ∈ idxSet, badPair p) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ p ∈ idxSet, (jlGaussianMatrixMeasure d n).real (badPair p) :=
        measureReal_biUnion_finset_le idxSet badPair
    _ ≤ ∑ _p ∈ idxSet, (2 * Real.exp (-(d : ℝ) * (ε₀ ^ 2 / 2 - ε₀ ^ 3 / 3) / 2)) :=
        Finset.sum_le_sum hterm
    _ = (idxSet.card : ℝ) * (2 * Real.exp (-(d : ℝ) * (ε₀ ^ 2 / 2 - ε₀ ^ 3 / 3) / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n.choose s : ℝ) * 9 ^ s) *
          (2 * Real.exp (-(d : ℝ) * (ε₀ ^ 2 / 2 - ε₀ ^ 3 / 3) / 2)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * (n.choose s : ℝ) * 9 ^ s *
          Real.exp (-(d : ℝ) * ((δ / 2) ^ 2 / 2 - (δ / 2) ^ 3 / 3) / 2) := by ring

private lemma measureReal_isRestrictedIsometry_gaussianRIPMatrix_ge_explicit {d n s : ℕ} {δ : ℝ}
    (hs : 1 ≤ s) (hsn : s ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hd : 192 * δ⁻¹ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) ≤ (d : ℝ)) :
    1 - 2 * Real.exp (-(1 / 48 : ℝ) * δ ^ 2 * (d : ℝ)) ≤
      (jlGaussianMatrixMeasure d n).real
        {G | (gaussianRIPMatrix G).IsRestrictedIsometry s δ} := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let L : ℝ := Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ))
  have hr_ge1 : (1 : ℝ) ≤ (n : ℝ) / (s : ℝ) :=
    (one_le_div hs_pos).mpr (by exact_mod_cast hsn)
  have hlog_ge1 : (1 : ℝ) ≤ L := by
    have he_le : Real.exp 1 ≤ Real.exp 1 * (n : ℝ) / (s : ℝ) := by
      rw [mul_div_assoc]
      exact le_mul_of_one_le_right (Real.exp_pos 1).le hr_ge1
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos 1) he_le
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hδinv : (1 : ℝ) < δ⁻¹ := one_lt_inv₀ hδ0 |>.mpr hδ1
  have hδinv_sq : (1 : ℝ) < δ⁻¹ ^ 2 := one_lt_pow₀ hδinv (by norm_num)
  have hd_ge192 : (192 : ℝ) ≤ (d : ℝ) := by
    have h1 : (192 : ℝ) ≤ 192 * δ⁻¹ ^ 2 * (s : ℝ) * L := by
      nlinarith [show 0 ≤ δ⁻¹ ^ 2 by positivity, show 0 ≤ (s : ℝ) * L by positivity]
    exact h1.trans hd
  have hd1 : 1 ≤ d := by exact_mod_cast (show (1 : ℝ) ≤ (d : ℝ) by linarith)
  have htail := measureReal_not_isRestrictedIsometry_gaussianRIPMatrix_quarter_le hd1 hsn hδ0 hδ1
  have hchoose : (n.choose s : ℝ) ≤ Real.exp ((s : ℝ) * L) := by
    have hpos_arg : 0 < Real.exp 1 * (n : ℝ) / (s : ℝ) := by positivity
    refine (choose_le_exp_mul_div_pow hs).trans_eq ?_
    conv_lhs => rw [← Real.exp_log hpos_arg, ← exp_natCast_mul]
  have h9_le : (9 : ℝ) ^ s ≤ Real.exp (3 * (s : ℝ) * L) := by
    have he3 : (9 : ℝ) ≤ Real.exp 3 := by
      have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : (7 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
      have hpow : (9 : ℝ) ≤ (Real.exp 1) ^ 3 := by nlinarith
      rwa [← exp_natCast_mul, Nat.cast_ofNat, mul_one] at hpow
    calc (9 : ℝ) ^ s ≤ (Real.exp 3) ^ s := pow_le_pow_left₀ (by norm_num) he3 s
      _ = Real.exp ((s : ℝ) * 3) := by rw [← exp_natCast_mul]
      _ ≤ Real.exp (3 * (s : ℝ) * L) := Real.exp_le_exp.mpr (by nlinarith)
  have hprod : (n.choose s : ℝ) * 9 ^ s ≤ Real.exp (4 * (s : ℝ) * L) := by
    calc (n.choose s : ℝ) * 9 ^ s ≤ Real.exp ((s : ℝ) * L) * Real.exp (3 * (s : ℝ) * L) :=
        mul_le_mul hchoose h9_le (by positivity) (by positivity)
      _ = Real.exp (4 * (s : ℝ) * L) := by rw [← Real.exp_add]; congr 1; ring
  have hd_mul : 192 * (s : ℝ) * L ≤ δ ^ 2 * (d : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hd (sq_nonneg δ)
    have hcancel : δ ^ 2 * (192 * δ⁻¹ ^ 2 * (s : ℝ) * L) = 192 * (s : ℝ) * L := by
      field_simp [hδ0.ne']
    linarith [hcancel]
  have hexp_d : -(d : ℝ) * ((δ / 2) ^ 2 / 2 - (δ / 2) ^ 3 / 3) / 2 ≤
      -(1 / 24 : ℝ) * δ ^ 2 * (d : ℝ) := by
    have hrate : (1 / 24 : ℝ) * δ ^ 2 ≤ ((δ / 2) ^ 2 / 2 - (δ / 2) ^ 3 / 3) / 2 := by
      have hdiff : ((δ / 2) ^ 2 / 2 - (δ / 2) ^ 3 / 3) / 2 - (1 / 24 : ℝ) * δ ^ 2 =
          δ ^ 2 * (1 - δ) / 48 := by ring
      have hpos : 0 ≤ δ ^ 2 * (1 - δ) / 48 := by
        have : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
        positivity
      linarith
    have h1 := mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg d)
    linarith
  have htail_simp : (jlGaussianMatrixMeasure d n).real
      {G | ¬ (gaussianRIPMatrix G).IsRestrictedIsometry s δ} ≤
      2 * Real.exp (-(1 / 48 : ℝ) * δ ^ 2 * (d : ℝ)) := by
    have hmul2 : 2 * (n.choose s : ℝ) * 9 ^ s ≤ 2 * Real.exp (4 * (s : ℝ) * L) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod (by norm_num)
    have h2prod := mul_le_mul hmul2 (Real.exp_le_exp.mpr hexp_d) (Real.exp_nonneg _)
      (by positivity)
    have hexp_comb : 4 * (s : ℝ) * L + -(1 / 24 : ℝ) * δ ^ 2 * (d : ℝ) ≤
        -(1 / 48 : ℝ) * δ ^ 2 * (d : ℝ) := by linarith
    calc (jlGaussianMatrixMeasure d n).real
          {G | ¬ (gaussianRIPMatrix G).IsRestrictedIsometry s δ}
        ≤ 2 * (n.choose s : ℝ) * 9 ^ s *
            Real.exp (-(d : ℝ) * ((δ / 2) ^ 2 / 2 - (δ / 2) ^ 3 / 3) / 2) := htail
      _ ≤ 2 * Real.exp (4 * (s : ℝ) * L) * Real.exp (-(1 / 24 : ℝ) * δ ^ 2 * (d : ℝ)) := h2prod
      _ = 2 * Real.exp (4 * (s : ℝ) * L + -(1 / 24 : ℝ) * δ ^ 2 * (d : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ 2 * Real.exp (-(1 / 48 : ℝ) * δ ^ 2 * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_comb) (by norm_num)
  have hcompl_eq : (jlGaussianMatrixMeasure d n).real
        {G | (gaussianRIPMatrix G).IsRestrictedIsometry s δ} =
      1 - (jlGaussianMatrixMeasure d n).real
        {G | ¬ (gaussianRIPMatrix G).IsRestrictedIsometry s δ} := by
    change _ = 1 - (jlGaussianMatrixMeasure d n).real
      {G : Fin d → Fin n → ℝ | (gaussianRIPMatrix G).IsRestrictedIsometry s δ}ᶜ
    rw [probReal_compl_eq_one_sub
      (measurableSet_isRestrictedIsometry_gaussianRIPMatrix d n s hsn hδ0.le)]; ring
  rw [hcompl_eq]; linarith [htail_simp]

private lemma exists_isRestrictedIsometry_gaussianRIPMatrix_explicit {d n s : ℕ} {δ : ℝ}
    (hs : 1 ≤ s) (hsn : s ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hd : 192 * δ⁻¹ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) ≤ (d : ℝ)) :
    ∃ G : Fin d → Fin n → ℝ, (gaussianRIPMatrix G).IsRestrictedIsometry s δ := by
  by_contra hnone; push Not at hnone
  have hempty : {G : Fin d → Fin n → ℝ |
      (gaussianRIPMatrix G).IsRestrictedIsometry s δ} = ∅ := by
    ext G; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact hnone G
  have hge := measureReal_isRestrictedIsometry_gaussianRIPMatrix_ge_explicit hs hsn hδ0 hδ1 hd
  rw [hempty, measureReal_empty] at hge
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hr_ge1 : (1 : ℝ) ≤ (n : ℝ) / (s : ℝ) :=
    (one_le_div hs_pos).mpr (by exact_mod_cast hsn)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) := by
    have he_le : Real.exp 1 ≤ Real.exp 1 * (n : ℝ) / (s : ℝ) := by
      rw [mul_div_assoc]
      exact le_mul_of_one_le_right (Real.exp_pos 1).le hr_ge1
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) := Real.log_le_log (Real.exp_pos 1) he_le
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h192 : (192 : ℝ) ≤ δ ^ 2 * (d : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hd (sq_nonneg δ)
    have hcancel : δ ^ 2 * (192 * δ⁻¹ ^ 2 * (s : ℝ) *
        Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ))) =
        192 * (s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) := by
      field_simp [hδ0.ne']
    have h2 : (192 : ℝ) ≤ 192 * (s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) := by
      nlinarith [show 0 ≤ (s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) by positivity]
    linarith [hcancel]
  have h4 : (2 : ℝ) < Real.exp 4 := by
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    have hpow : (16 : ℝ) < (Real.exp 1) ^ 4 := by
      have h4eq : (Real.exp 1) ^ 4 = ((Real.exp 1) ^ 2) ^ 2 := by ring
      nlinarith
    rw [← exp_natCast_mul, Nat.cast_ofNat, mul_one] at hpow
    linarith
  have hhalf : Real.exp (-4) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)]; linarith
  linarith [(Real.exp_le_exp.mpr (by linarith :
    -(1 / 48 : ℝ) * δ ^ 2 * (d : ℝ) ≤ -4)).trans_lt hhalf]

/-- **Baraniuk–Davenport–DeVore–Wakin high-probability Gaussian vector RIP**: there exist
universal constants `C, c > 0` such that for all `1 ≤ s ≤ n`, `0 < δ < 1`, and
`C * δ⁻¹ ^ 2 * s * log (e * n / s) ≤ d`, `gaussianRIPMatrix G` satisfies `IsRestrictedIsometry s δ`
with `jlGaussianMatrixMeasure d n`-probability at least `1 - 2 * exp (-c * δ ^ 2 * d)`. -/
theorem measureReal_isRestrictedIsometry_gaussianRIPMatrix_ge :
    ∃ C > 0, ∃ c > 0, ∀ {d n s : ℕ} {δ : ℝ}, 1 ≤ s → s ≤ n → 0 < δ → δ < 1 →
      C * δ⁻¹ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) ≤ (d : ℝ) →
      1 - 2 * Real.exp (-c * δ ^ 2 * (d : ℝ)) ≤
        (jlGaussianMatrixMeasure d n).real
          {G | (gaussianRIPMatrix G).IsRestrictedIsometry s δ} :=
  ⟨192, by norm_num, 1 / 48, by norm_num, fun hs hsn hδ0 hδ1 hd ↦
    measureReal_isRestrictedIsometry_gaussianRIPMatrix_ge_explicit hs hsn hδ0 hδ1 hd⟩

/-- **Existence of RIP matrices from Gaussian draws**: there exists a universal constant `C > 0`
such that for all `1 ≤ s ≤ n`, `0 < δ < 1`, and `C * δ⁻¹ ^ 2 * s * log (e * n / s) ≤ d`, there
exists `G : Fin d → Fin n → ℝ` such that `gaussianRIPMatrix G` satisfies
`IsRestrictedIsometry s δ`. -/
theorem exists_isRestrictedIsometry_gaussianRIPMatrix :
    ∃ C > 0, ∀ {d n s : ℕ} {δ : ℝ}, 1 ≤ s → s ≤ n → 0 < δ → δ < 1 →
      C * δ⁻¹ ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (s : ℝ)) ≤ (d : ℝ) →
      ∃ G : Fin d → Fin n → ℝ, (gaussianRIPMatrix G).IsRestrictedIsometry s δ :=
  ⟨192, by norm_num, fun hs hsn hδ0 hδ1 hd ↦
    exists_isRestrictedIsometry_gaussianRIPMatrix_explicit hs hsn hδ0 hδ1 hd⟩

end GaussianVectorRIP

/-! ### 4. Dimension-Deficit Impossibility -/

section Impossibility

/-- **Dimension-deficit impossibility for RIP**: if `d < s ≤ n` and `δ < 1`, then no `d × n`
matrix `M : Matrix (Fin d) (Fin n) ℝ` can satisfy `M.IsRestrictedIsometry s δ`. -/
theorem not_isRestrictedIsometry_of_lt {d n s : ℕ} (hds : d < s) (hsn : s ≤ n)
    (M : Matrix (Fin d) (Fin n) ℝ) {δ : ℝ} (hδ1 : δ < 1) : ¬ M.IsRestrictedIsometry s δ := by
  intro hM
  let emb : (Fin s → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x j ↦ if hj : (j : ℕ) < s then x ⟨j, hj⟩ else 0
      map_add' := fun x y ↦ by ext j; by_cases hj : (j : ℕ) < s <;> simp [hj]
      map_smul' := fun c x ↦ by ext j; by_cases hj : (j : ℕ) < s <;> simp [hj] }
  have hfin : Module.finrank ℝ (Fin d → ℝ) < Module.finrank ℝ (Fin s → ℝ) := by
    simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hds
  obtain ⟨x, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt hfin : LinearMap.ker (M.mulVecLin.comp emb) ≠ ⊥)
  have hx_mul : M *ᵥ emb x = 0 := by simpa [Matrix.mulVecLin_apply] using hx_ker
  let S : Finset (Fin n) := Finset.univ.map
    ⟨fun i : Fin s ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hsn⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hsp : Matrix.IsSparseVec s (emb x) := ⟨S, by simp [S], fun j hj ↦ by
    by_cases hjs : (j : ℕ) < s
    · exact absurd (Finset.mem_map.mpr ⟨⟨j.val, hjs⟩, Finset.mem_univ _, by ext; rfl⟩) hj
    · simp [emb, hjs]⟩
  have hlow := hM.lower_bound hsp
  rw [hx_mul, PaperLib.Matrix.vecL2NormSq_zero] at hlow
  have hemb_ne : emb x ≠ 0 := fun h0 ↦ hx_ne <| funext fun i ↦ by
    simpa [emb, i.isLt] using congrFun h0 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hsn⟩
  have hemb_sq : 0 < PaperLib.Matrix.vecL2NormSq (emb x) := lt_of_le_of_ne
    (PaperLib.Matrix.vecL2NormSq_nonneg _)
    (fun h0 ↦ hemb_ne (PaperLib.Matrix.vecL2NormSq_eq_zero_iff.mp h0.symm))
  linarith [mul_pos (sub_pos.mpr hδ1) hemb_sq]

end Impossibility

end PaperLib.ProbabilityTheory
