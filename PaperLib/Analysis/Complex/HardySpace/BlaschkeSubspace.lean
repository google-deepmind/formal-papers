/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ReproducingKernel.Operators
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map

/-!
# Derivatives of Finite Blaschke Products and Beurling Subspace Reproducing Kernels

Develops complex derivatives and sharp uniform bounds on the closed unit disc for scalar Blaschke
factors and finite Blaschke products (`Complex.deriv_blaschkeFactor`,
`Complex.norm_deriv_blaschkeFactor_le`, `Complex.hasDerivAt_finiteBlaschkeProd`,
`Complex.deriv_finiteBlaschkeProd`, `Complex.norm_deriv_finiteBlaschkeProd_le`), together with
Beurling inner-multiplier subspaces $\theta H^2(\mathbb{T})$, $B_\sigma H^2(\mathbb{T})$, and
$B_\sigma^2 H^2(\mathbb{T})$ (`HardySpace.innerSubspace`, `HardySpace.blaschkeSubspace`,
`HardySpace.blaschkeSqSubspace`), their isometric equivalences and orthonormal Hilbert bases,
orthogonal projections $P_{\theta H^2} = T_\theta T_\theta^*$, and explicit point-evaluation and
derivative reproducing kernels (`HardySpace.innerSubspaceKernel`, `HardySpace.blaschkeSqKernel`,
`HardySpace.blaschkeSqDerivKernel`).

## Main declarations

- `Complex.deriv_blaschkeFactor`, `Complex.norm_deriv_blaschkeFactor_le`,
  `Complex.hasDerivAt_finiteBlaschkeProd`, `Complex.deriv_finiteBlaschkeProd`,
  `Complex.norm_deriv_finiteBlaschkeProd_le`,
  `Complex.norm_deriv_finiteBlaschkeProd_fin2_zero_one`,
  `Complex.norm_deriv_finiteBlaschkeProd_fin2_zero_one_eq_sum`: derivatives and sharp uniform
  bounds on $\overline{B}(0, 1)$ for Blaschke factors and finite Blaschke products.
- `HardySpace.innerSubspace`, `HardySpace.blaschkeSubspace`,
  `HardySpace.blaschkeSqSubspace`, `HardySpace.isInnerMultiplier_pow`,
  `HardySpace.isClosed_innerSubspace`,
  `HardySpace.completeSpace_innerSubspace`,
  `HardySpace.instCompleteSpaceBlaschkeSubspace`, `HardySpace.instCompleteSpaceBlaschkeSqSubspace`:
  closed/complete Beurling inner and Blaschke subspaces.
- `HardySpace.innerSubspaceEquiv`, `HardySpace.innerSubspaceBasis`,
  `HardySpace.blaschkeSqSubspaceBasis`, `HardySpace.diskFunction_coe_blaschkeSqSubspaceBasis`:
  linear isometric equivalence $H^2(\mathbb{T}) \simeq \theta H^2(\mathbb{T})$ and transported
  orthonormal `HilbertBasis` on $\theta H^2(\mathbb{T})$ and $B_\sigma^2 H^2(\mathbb{T})$.
- `HardySpace.starProjection_innerSubspace`, `HardySpace.innerSubspaceKernel`,
  `HardySpace.starProjection_reproducingKernel_innerSubspace`, `HardySpace.blaschkeSqKernel`,
  `HardySpace.blaschkeSqDerivKernel`, `HardySpace.diskFunction_coe_blaschkeSqKernel`,
  `HardySpace.diskFunction_coe_blaschkeSqDerivKernel`,
  `HardySpace.diskFunction_coe_blaschkeSqDerivKernel_one`: orthogonal projections and closed-form
  reproducing and derivative reproducing kernels on $\theta H^2(\mathbb{T})$ and
  $B_\sigma^2 H^2(\mathbb{T})$.

## References

* Sushant Pokhriyal, Joel A Rosenfeld, *Restricted Liouville Operator for the study of
  Non-Analytic Dynamics within the Disk*, arXiv:2511.02305 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section
noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Part A: Derivatives and Uniform Bounds for Finite Blaschke Products -/

namespace Complex

section BlaschkeDerivatives

private lemma hasDerivAt_blaschkeFactor_aux {a z : ℂ} (hden : 1 - starRingEnd ℂ a * z ≠ 0) :
    HasDerivAt (blaschkeFactor a)
      ((1 - (‖a‖ : ℂ) ^ 2) / (1 - starRingEnd ℂ a * z) ^ 2) z := by
  have hnum : HasDerivAt (fun u : ℂ ↦ u - a) 1 z := (hasDerivAt_id z).sub_const a
  have hd : HasDerivAt (fun u : ℂ ↦ 1 - starRingEnd ℂ a * u) (-starRingEnd ℂ a) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub
      ((hasDerivAt_id z).const_mul (starRingEnd ℂ a))
  have hdiv : HasDerivAt (fun u : ℂ ↦ (u - a) / (1 - starRingEnd ℂ a * u)) _ z :=
    hnum.fun_div hd hden
  refine hdiv.congr_deriv ?_
  have hnorm : (1 - (‖a‖ : ℂ) ^ 2) = 1 - a * starRingEnd ℂ a := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [hnorm]
  ring

/-- Complex derivative of the scalar Blaschke factor $b_a(z) = (z - a) / (1 - \overline{a} z)$ away
from its pole $1 - \overline{a} z = 0$. -/
theorem deriv_blaschkeFactor {a z : ℂ} (hden : 1 - starRingEnd ℂ a * z ≠ 0) :
    deriv (blaschkeFactor a) z = (1 - (‖a‖ : ℂ) ^ 2) / (1 - starRingEnd ℂ a * z) ^ 2 :=
  (hasDerivAt_blaschkeFactor_aux hden).deriv

/-- Uniform derivative bound $\|b_a'(z)\| \le (1 + \|a\|) / (1 - \|a\|)$ for a scalar Blaschke
factor with $\|a\| < 1$ on the closed unit disc $\|z\| \le 1$. -/
theorem norm_deriv_blaschkeFactor_le {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖deriv (blaschkeFactor a) z‖ ≤ (1 + ‖a‖) / (1 - ‖a‖) := by
  have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr ha
  have hden_pos : 0 < ‖1 - starRingEnd ℂ a * z‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz ha
  have hden_ge : 1 - ‖a‖ ≤ ‖1 - starRingEnd ℂ a * z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ a * z)
    rw [norm_one, norm_mul, Complex.norm_conj] at htri
    have hmul : ‖a‖ * ‖z‖ ≤ ‖a‖ := mul_le_of_le_one_right (norm_nonneg a) hz
    linarith
  have hnum_nonneg : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [deriv_blaschkeFactor (norm_ne_zero_iff.mp hden_pos.ne'),
    show (1 - (‖a‖ : ℂ) ^ 2) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    norm_div, Complex.norm_of_nonneg hnum_nonneg, norm_pow]
  calc (1 - ‖a‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2
      ≤ (1 - ‖a‖ ^ 2) / (1 - ‖a‖) ^ 2 :=
        div_le_div_of_nonneg_left hnum_nonneg (pow_pos h1a 2) (pow_le_pow_left₀ h1a.le hden_ge 2)
    _ = ((1 - ‖a‖) * (1 + ‖a‖)) / ((1 - ‖a‖) * (1 - ‖a‖)) := by ring
    _ = (1 + ‖a‖) / (1 - ‖a‖) := mul_div_mul_left (1 + ‖a‖) (1 - ‖a‖) h1a.ne'

private lemma norm_blaschkeFactor_le_one_of_le {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖blaschkeFactor a z‖ ≤ 1 := by
  rcases eq_or_lt_of_le hz with h | h
  · exact (norm_blaschkeFactor_eq_one ha (mem_sphere_zero_iff_norm.mpr h)).le
  · exact (norm_blaschkeFactor_lt_one ha (mem_ball_zero_iff.mpr h)).le

/-- Leibniz product-rule `HasDerivAt` formula for `Complex.finiteBlaschkeProd` on the closed unit
disc $\overline{B}(0, 1)$. -/
theorem hasDerivAt_finiteBlaschkeProd {n : ℕ} (σ : Fin n → ℂ)
    (hσ : ∀ k, σ k ∈ Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    HasDerivAt (finiteBlaschkeProd σ)
      (∑ k : Fin n,
        ((1 - (‖σ k‖ : ℂ) ^ 2) / (1 - starRingEnd ℂ (σ k) * z) ^ 2) *
          ∏ j ∈ Finset.univ.erase k, blaschkeFactor (σ j) z) z := by
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hfac : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (blaschkeFactor (σ k))
        ((1 - (‖σ k‖ : ℂ) ^ 2) / (1 - starRingEnd ℂ (σ k) * z) ^ 2) z := fun k _ ↦ by
    have hden : 1 - starRingEnd ℂ (σ k) * z ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1
        (mem_ball_zero_iff.mp (hσ k))
    exact hasDerivAt_blaschkeFactor_aux hden
  have hprod := HasDerivAt.fun_finsetProd hfac
  rw [show (fun w : ℂ ↦ ∏ k ∈ (Finset.univ : Finset (Fin n)), blaschkeFactor (σ k) w) =
      finiteBlaschkeProd σ from funext fun w ↦ (finiteBlaschkeProd_apply σ w).symm] at hprod
  exact hprod.congr_deriv (Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, mul_comm])

/-- Product-rule complex derivative formula for `Complex.finiteBlaschkeProd` on the closed unit
disc $\overline{B}(0, 1)$. -/
theorem deriv_finiteBlaschkeProd {n : ℕ} (σ : Fin n → ℂ)
    (hσ : ∀ k, σ k ∈ Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    deriv (finiteBlaschkeProd σ) z =
      ∑ k : Fin n,
        ((1 - (‖σ k‖ : ℂ) ^ 2) / (1 - starRingEnd ℂ (σ k) * z) ^ 2) *
          ∏ j ∈ Finset.univ.erase k, blaschkeFactor (σ j) z :=
  (hasDerivAt_finiteBlaschkeProd σ hσ hz).deriv

/-- Sharp uniform derivative bound $\|B_\sigma'(z)\| \le \sum_{k=1}^n \frac{1 + \|\sigma_k\|}{1 -
\|\sigma_k\|}$ on the closed unit disc $\overline{B}(0, 1)$. -/
theorem norm_deriv_finiteBlaschkeProd_le {n : ℕ} (σ : Fin n → ℂ)
    (hσ : ∀ k, σ k ∈ Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖deriv (finiteBlaschkeProd σ) z‖ ≤ ∑ k : Fin n, (1 + ‖σ k‖) / (1 - ‖σ k‖) := by
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  rw [deriv_finiteBlaschkeProd σ hσ hz]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have hak : ‖σ k‖ < 1 := mem_ball_zero_iff.mp (hσ k)
  have hden : 1 - starRingEnd ℂ (σ k) * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1 hak
  rw [norm_mul, ← deriv_blaschkeFactor hden]
  have hprod_le : ‖∏ j ∈ Finset.univ.erase k, blaschkeFactor (σ j) z‖ ≤ 1 := by
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _)
      fun j _ ↦ norm_blaschkeFactor_le_one_of_le (mem_ball_zero_iff.mp (hσ j)) hz1).trans_eq
      Finset.prod_const_one
  exact (mul_le_mul (norm_deriv_blaschkeFactor_le hak hz1) hprod_le (norm_nonneg _)
    (div_nonneg (by linarith [norm_nonneg (σ k)]) (sub_nonneg.mpr hak.le))).trans_eq (mul_one _)

/-- Boundary equality witness for `Complex.norm_deriv_finiteBlaschkeProd_le`: at
$\sigma = (0, 0)$ (`fun _ : Fin 2 ↦ 0`) and $z = 1$, $\|B_\sigma'(1)\| = 2$. -/
theorem norm_deriv_finiteBlaschkeProd_fin2_zero_one :
    ‖deriv (finiteBlaschkeProd (fun _ : Fin 2 ↦ (0 : ℂ))) 1‖ = 2 := by
  have h0 : ∀ k : Fin 2, (fun _ : Fin 2 ↦ (0 : ℂ)) k ∈ Metric.ball (0 : ℂ) 1 :=
    fun _ ↦ mem_ball_self zero_lt_one
  have h1 : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  rw [deriv_finiteBlaschkeProd _ h0 h1]
  norm_num [Fin.sum_univ_two, blaschkeFactor_zero]

/-- Sharpness witness confirming that `Complex.norm_deriv_finiteBlaschkeProd_le` attains equality
at $\sigma = (0, 0)$ and $z = 1$. -/
theorem norm_deriv_finiteBlaschkeProd_fin2_zero_one_eq_sum :
    ‖deriv (finiteBlaschkeProd (fun _ : Fin 2 ↦ (0 : ℂ))) 1‖ =
      ∑ k : Fin 2, (1 + ‖(fun _ : Fin 2 ↦ (0 : ℂ)) k‖) /
        (1 - ‖(fun _ : Fin 2 ↦ (0 : ℂ)) k‖) := by
  rw [norm_deriv_finiteBlaschkeProd_fin2_zero_one]
  norm_num [Fin.sum_univ_two]

end BlaschkeDerivatives

end Complex

/-! ### Part B: Beurling Inner-Multiplier Subspaces and Reproducing Kernels -/

namespace HardySpace

open TauCeti

/-! #### Beurling inner subspaces, Blaschke subspaces, and completeness -/

section InnerAndBlaschkeSubspaces

/-- Natural powers of an inner multiplier on `UnitAddCircle` are inner multipliers. -/
theorem isInnerMultiplier_pow {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ) (n : ℕ) : IsInnerMultiplier (θ ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using isInnerMultiplier_one
  | succ k ih => rw [pow_succ]; exact ih.mul hθ

/-- The Beurling Toeplitz-range submodule $\theta H^2(\mathbb{T}) = \mathrm{ran}(T_\theta)$
associated to a symbol $\theta \in L^\infty(\mathbb{T})$. -/
def innerSubspace (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Submodule ℂ TauCeti.HardySpace :=
  LinearMap.range (toeplitz θ).toLinearMap

/-- Definitional unfolding of `HardySpace.innerSubspace`. -/
theorem innerSubspace_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    innerSubspace θ = LinearMap.range (toeplitz θ).toLinearMap :=
  (rfl)

@[simp, grind =]
theorem mem_innerSubspace_iff {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {f : TauCeti.HardySpace} :
    f ∈ innerSubspace θ ↔ ∃ g : TauCeti.HardySpace, toeplitz θ g = f :=
  Iff.rfl

/-- Every Toeplitz image `toeplitz θ g` belongs to `innerSubspace θ`. -/
theorem toeplitz_apply_mem_innerSubspace (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (g : TauCeti.HardySpace) : toeplitz θ g ∈ innerSubspace θ :=
  ⟨g, rfl⟩

/-- The finite-Blaschke subspace $B_\sigma H^2(\mathbb{T}) \subseteq H^2(\mathbb{T})$ associated to
a finite tuple $\sigma$ in $B(0, 1)$. -/
def blaschkeSubspace {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    Submodule ℂ TauCeti.HardySpace :=
  innerSubspace (blaschkeBoundaryMultiplier σ hσ)

/-- Definitional unfolding of `HardySpace.blaschkeSubspace`. -/
theorem blaschkeSubspace_def {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    blaschkeSubspace σ hσ = innerSubspace (blaschkeBoundaryMultiplier σ hσ) :=
  (rfl)

/-- The orthogonal complement of `blaschkeSubspace σ hσ` is the model space `modelSpace σ hσ`. -/
theorem orthogonal_blaschkeSubspace {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    (blaschkeSubspace σ hσ)ᗮ = modelSpace σ hσ := by
  rw [blaschkeSubspace_def, innerSubspace_def, modelSpace_def]

/-- The squared finite-Blaschke subspace $B_\sigma^2 H^2(\mathbb{T}) \subseteq H^2(\mathbb{T})$
generated by `blaschkeBoundaryMultiplier σ hσ ^ 2`. -/
def blaschkeSqSubspace {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    Submodule ℂ TauCeti.HardySpace :=
  innerSubspace (blaschkeBoundaryMultiplier σ hσ ^ 2)

/-- Definitional unfolding of `HardySpace.blaschkeSqSubspace`. -/
theorem blaschkeSqSubspace_def {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    blaschkeSqSubspace σ hσ = innerSubspace (blaschkeBoundaryMultiplier σ hσ ^ 2) :=
  (rfl)

/-- For every inner multiplier $\theta$, the subspace `innerSubspace θ` is closed in
`TauCeti.HardySpace`. -/
theorem isClosed_innerSubspace
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    IsClosed (innerSubspace θ : Set TauCeti.HardySpace) :=
  isClosed_range_toeplitz_of_isInnerMultiplier hθ

/-- For every inner multiplier $\theta$, `innerSubspace θ` is a complete Hilbert space. -/
theorem completeSpace_innerSubspace
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    CompleteSpace (innerSubspace θ) :=
  (isClosed_innerSubspace hθ).completeSpace_coe

/-- Every finite-Blaschke subspace $B_\sigma H^2(\mathbb{T})$ is complete (so orthogonal
projections and `RKHS` synthesize automatically). -/
instance instCompleteSpaceBlaschkeSubspace {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    CompleteSpace (blaschkeSubspace σ hσ) :=
  completeSpace_innerSubspace (isInnerMultiplier_blaschkeBoundaryMultiplier σ hσ)

/-- Every squared finite-Blaschke subspace $B_\sigma^2 H^2(\mathbb{T})$ is complete (so orthogonal
projections and `RKHS` synthesize automatically). -/
instance instCompleteSpaceBlaschkeSqSubspace {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    CompleteSpace (blaschkeSqSubspace σ hσ) :=
  completeSpace_innerSubspace (isInnerMultiplier_pow
    (isInnerMultiplier_blaschkeBoundaryMultiplier σ hσ) 2)

end InnerAndBlaschkeSubspaces

/-! #### Isometric equivalence and orthonormal `HilbertBasis` -/

section EquivalenceAndBasis

private lemma adjoint_comp_toeplitz_of_isInnerMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    (toeplitz θ).adjoint.comp (toeplitz θ) = ContinuousLinearMap.id ℂ TauCeti.HardySpace :=
  (ContinuousLinearMap.isometry_iff_adjoint_comp_self (toeplitz θ)).mp
    (isometry_toeplitz_of_isInnerMultiplier hθ)

private lemma adjoint_toeplitz_toeplitz_apply
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (g : TauCeti.HardySpace) :
    (toeplitz θ).adjoint (toeplitz θ g) = g := by
  simpa using congrArg (fun T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace ↦ T g)
    (adjoint_comp_toeplitz_of_isInnerMultiplier hθ)

/-- Canonical linear isometric equivalence $H^2(\mathbb{T}) \simeq_{\ell i} \theta H^2(\mathbb{T})$
sending $g \mapsto \langle T_\theta g, \langle g, \mathrm{rfl} \rangle \rangle$ with explicit
inverse $h \mapsto T_\theta^* h$. -/
def innerSubspaceEquiv {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ) : TauCeti.HardySpace ≃ₗᵢ[ℂ] innerSubspace θ :=
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap :=
        { toFun := fun g ↦ ⟨toeplitz θ g, ⟨g, rfl⟩⟩
          map_add' := fun f g ↦ Subtype.ext (map_add (toeplitz θ) f g)
          map_smul' := fun c g ↦ Subtype.ext (map_smul (toeplitz θ) c g) }
      norm_map' := fun g ↦ norm_toeplitz_apply_eq_of_isInnerMultiplier hθ g }
    ((toeplitz θ).adjoint.toLinearMap.comp (innerSubspace θ).subtype)
    (by
      apply LinearMap.ext
      rintro ⟨_, ⟨g, rfl⟩⟩
      exact Subtype.ext (congrArg (toeplitz θ) (adjoint_toeplitz_toeplitz_apply hθ g)))
    (by
      apply LinearMap.ext
      intro g
      exact adjoint_toeplitz_toeplitz_apply hθ g)

@[simp]
theorem coe_innerSubspaceEquiv_apply {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ) (g : TauCeti.HardySpace) :
    ((innerSubspaceEquiv hθ g : innerSubspace θ) : TauCeti.HardySpace) = toeplitz θ g :=
  (rfl)

theorem innerSubspaceEquiv_symm_apply {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ) (h : innerSubspace θ) :
    (innerSubspaceEquiv hθ).symm h = (toeplitz θ).adjoint (h : TauCeti.HardySpace) :=
  (rfl)

@[simp]
theorem innerSubspaceEquiv_symm_apply_toeplitz {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ) (g : TauCeti.HardySpace) :
    (innerSubspaceEquiv hθ).symm ⟨toeplitz θ g, ⟨g, rfl⟩⟩ = g :=
  adjoint_toeplitz_toeplitz_apply hθ g

/-- Orthonormal Hilbert basis of `innerSubspace θ` obtained by transporting `hardyBasis` along
`innerSubspaceEquiv hθ`. -/
def innerSubspaceBasis {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ) : HilbertBasis ℕ ℂ (innerSubspace θ) :=
  hardyBasis.mapₗᵢ (innerSubspaceEquiv hθ)

/-- Definitional unfolding of `HardySpace.innerSubspaceBasis`. -/
theorem innerSubspaceBasis_def {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ) :
    innerSubspaceBasis hθ = hardyBasis.mapₗᵢ (innerSubspaceEquiv hθ) :=
  (rfl)

@[simp]
theorem innerSubspaceBasis_apply {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ) (n : ℕ) :
    innerSubspaceBasis hθ n = innerSubspaceEquiv hθ (hardyBasis n) :=
  hardyBasis.mapₗᵢ_apply (innerSubspaceEquiv hθ) n

/-- Ambient coercion of the $n$-th basis vector of `innerSubspaceBasis hθ`. -/
theorem coe_innerSubspaceBasis_apply {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ) (n : ℕ) :
    ((innerSubspaceBasis hθ n : innerSubspace θ) : TauCeti.HardySpace) =
      toeplitz θ (hardyBasis n) := by
  rw [innerSubspaceBasis_apply, coe_innerSubspaceEquiv_apply]

/-- Orthonormal Hilbert basis of the squared Blaschke subspace `blaschkeSqSubspace σ hσ`. -/
def blaschkeSqSubspaceBasis {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    HilbertBasis ℕ ℂ (blaschkeSqSubspace σ hσ) :=
  innerSubspaceBasis (isInnerMultiplier_pow (isInnerMultiplier_blaschkeBoundaryMultiplier σ hσ) 2)

/-- Definitional unfolding of `HardySpace.blaschkeSqSubspaceBasis`. -/
theorem blaschkeSqSubspaceBasis_def {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    blaschkeSqSubspaceBasis σ hσ =
      innerSubspaceBasis
        (isInnerMultiplier_pow (isInnerMultiplier_blaschkeBoundaryMultiplier σ hσ) 2) :=
  (rfl)

@[simp]
theorem coe_blaschkeSqSubspaceBasis_apply {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    ((blaschkeSqSubspaceBasis σ hσ n : blaschkeSqSubspace σ hσ) : TauCeti.HardySpace) =
      toeplitz (blaschkeBoundaryMultiplier σ hσ ^ 2) (hardyBasis n) :=
  coe_innerSubspaceBasis_apply
    (isInnerMultiplier_pow (isInnerMultiplier_blaschkeBoundaryMultiplier σ hσ) 2) n

private lemma diskFunction_toeplitz_blaschkeBoundaryMultiplier_pow {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (m : ℕ) (f : TauCeti.HardySpace) {z : ℂ}
    (hz : ‖z‖ < 1) :
    (toeplitz (blaschkeBoundaryMultiplier σ hσ ^ m) f).diskFunction z =
      Complex.finiteBlaschkeProd σ z ^ m * f.diskFunction z := by
  induction m generalizing f with
  | zero =>
    rw [pow_zero, pow_zero, one_mul,
      ← map_one (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))),
      toeplitz_algebraMap, one_smul, ContinuousLinearMap.id_apply]
  | succ m ih =>
    have hb_an := (mem_hardyMultiplierAlgebra_iff _).mp
      (blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra σ hσ)
    have hcomp : toeplitz (blaschkeBoundaryMultiplier σ hσ ^ m * blaschkeBoundaryMultiplier σ hσ) =
        (toeplitz (blaschkeBoundaryMultiplier σ hσ ^ m)).comp
          (toeplitz (blaschkeBoundaryMultiplier σ hσ)) :=
      (toeplitz_comp_of_analytic _ _ hb_an).symm
    rw [pow_succ, hcomp, ContinuousLinearMap.comp_apply, ih _,
      diskFunction_toeplitz_blaschkeBoundaryMultiplier σ hσ f hz, pow_succ, mul_assoc]

/-- The $n$-th orthonormal basis vector of `blaschkeSqSubspace σ hσ` has interior disc function
$z \mapsto B_\sigma(z)^2 z^n$. -/
theorem diskFunction_coe_blaschkeSqSubspaceBasis {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ((blaschkeSqSubspaceBasis σ hσ n : TauCeti.HardySpace)).diskFunction z =
      Complex.finiteBlaschkeProd σ z ^ 2 * z ^ n := by
  rw [coe_blaschkeSqSubspaceBasis_apply,
    diskFunction_toeplitz_blaschkeBoundaryMultiplier_pow σ hσ 2 (hardyBasis n) hz,
    TauCeti.HardySpace.diskFunction_hardyBasis]

end EquivalenceAndBasis

/-! #### Orthogonal projection and reproducing / derivative kernels -/

section ReproducingAndDerivativeKernels

/-- For any inner multiplier $\theta$, the orthogonal `starProjection` onto `innerSubspace θ` is
$T_\theta T_\theta^*$. -/
theorem starProjection_innerSubspace {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ) [(innerSubspace θ).HasOrthogonalProjection] :
    (innerSubspace θ).starProjection = (toeplitz θ).comp (toeplitz θ).adjoint := by
  apply ContinuousLinearMap.ext
  intro f
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (toeplitz_apply_mem_innerSubspace θ ((toeplitz θ).adjoint f)) ?_
  rintro _ ⟨g, rfl⟩
  change ⟪f - ((toeplitz θ).comp (toeplitz θ).adjoint) f, toeplitz θ g⟫_ℂ = 0
  rw [ContinuousLinearMap.comp_apply, inner_sub_left, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.adjoint_inner_left,
    adjoint_toeplitz_toeplitz_apply hθ ((toeplitz θ).adjoint f), sub_self]

/-- Point-evaluation reproducing kernel of `innerSubspace θ` at $w \in B(0, 1)$, with ambient
coercion $\overline{\Theta(w)} \cdot T_\theta k_w$. -/
def innerSubspaceKernel {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ) (w : Metric.ball (0 : ℂ) 1) : innerSubspace θ :=
  starRingEnd ℂ ((toeplitz θ (hardyBasis 0)).diskFunction w) •
    innerSubspaceEquiv hθ (TauCeti.HardySpace.reproducingKernel w)

/-- Ambient coercion formula for `HardySpace.innerSubspaceKernel`. -/
theorem coe_innerSubspaceKernel {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ) (w : Metric.ball (0 : ℂ) 1) :
    (innerSubspaceKernel hθ w : TauCeti.HardySpace) =
      starRingEnd ℂ ((toeplitz θ (hardyBasis 0)).diskFunction w) •
        toeplitz θ (TauCeti.HardySpace.reproducingKernel w) :=
  (rfl)

/-- Orthogonal projection of the Szegő kernel `TauCeti.HardySpace.reproducingKernel w` onto
`innerSubspace θ` equals `innerSubspaceKernel hθ w`. -/
theorem starProjection_reproducingKernel_innerSubspace
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    [(innerSubspace θ).HasOrthogonalProjection] (w : Metric.ball (0 : ℂ) 1) :
    (innerSubspace θ).starProjection (TauCeti.HardySpace.reproducingKernel w) =
      (innerSubspaceKernel hθ w : TauCeti.HardySpace) := by
  rw [starProjection_innerSubspace hθ, ContinuousLinearMap.comp_apply,
    adjoint_toeplitz_reproducingKernel hθ.mem_hardyMultiplierAlgebra w, map_smul,
    coe_innerSubspaceKernel]

/-- Reproducing identity for `HardySpace.innerSubspaceKernel`: pairing against
`innerSubspaceKernel hθ w` evaluates `(h : TauCeti.HardySpace).diskFunction w`. -/
@[simp high]
theorem inner_innerSubspaceKernel {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ) (w : Metric.ball (0 : ℂ) 1) (h : innerSubspace θ) :
    ⟪innerSubspaceKernel hθ w, h⟫_ℂ = (h : TauCeti.HardySpace).diskFunction w := by
  have : CompleteSpace (innerSubspace θ) := completeSpace_innerSubspace hθ
  rw [Submodule.coe_inner, ← starProjection_reproducingKernel_innerSubspace hθ w,
    Submodule.starProjection_apply, ← Submodule.coe_inner,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    TauCeti.HardySpace.inner_reproducingKernel]

/-- Interior disc function formula for `HardySpace.innerSubspaceKernel`:
$z \mapsto \overline{\Theta(w)}\, \Theta(z) / (1 - \overline{w} z)$. -/
theorem diskFunction_coe_innerSubspaceKernel {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : IsInnerMultiplier θ) (w : Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ((innerSubspaceKernel hθ w : TauCeti.HardySpace)).diskFunction z =
      starRingEnd ℂ ((toeplitz θ (hardyBasis 0)).diskFunction w) *
        (toeplitz θ (hardyBasis 0)).diskFunction z / (1 - starRingEnd ℂ (w : ℂ) * z) := by
  rw [coe_innerSubspaceKernel, TauCeti.HardySpace.diskFunction_smul,
    diskFunction_toeplitz_apply hθ.mem_hardyMultiplierAlgebra _ hz,
    TauCeti.HardySpace.diskFunction_reproducingKernel w hz, div_eq_mul_inv, mul_assoc]

/-- Point-evaluation reproducing kernel of `blaschkeSqSubspace σ hσ` at $w \in B(0, 1)$. -/
def blaschkeSqKernel {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1)
    (w : Metric.ball (0 : ℂ) 1) : blaschkeSqSubspace σ hσ :=
  innerSubspaceKernel
    (isInnerMultiplier_pow (isInnerMultiplier_blaschkeBoundaryMultiplier σ hσ) 2) w

/-- Definitional unfolding of `HardySpace.blaschkeSqKernel`. -/
theorem blaschkeSqKernel_def {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1)
    (w : Metric.ball (0 : ℂ) 1) :
    blaschkeSqKernel σ hσ w =
      innerSubspaceKernel
        (isInnerMultiplier_pow (isInnerMultiplier_blaschkeBoundaryMultiplier σ hσ) 2) w :=
  (rfl)

/-- Reproducing identity for `HardySpace.blaschkeSqKernel` on `blaschkeSqSubspace σ hσ`. -/
@[simp high]
theorem inner_blaschkeSqKernel {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1)
    (w : Metric.ball (0 : ℂ) 1) (h : blaschkeSqSubspace σ hσ) :
    ⟪blaschkeSqKernel σ hσ w, h⟫_ℂ = (h : TauCeti.HardySpace).diskFunction w :=
  inner_innerSubspaceKernel _ w h

/-- `blaschkeSqKernel σ hσ w` is the orthogonal projection onto `blaschkeSqSubspace σ hσ` of
`TauCeti.HardySpace.reproducingKernel w`. -/
theorem blaschkeSqKernel_eq_orthogonalProjectionOnto {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (w : Metric.ball (0 : ℂ) 1) :
    blaschkeSqKernel σ hσ w =
      (blaschkeSqSubspace σ hσ).orthogonalProjectionOnto
        (TauCeti.HardySpace.reproducingKernel w) := by
  have : CompleteSpace (innerSubspace (blaschkeBoundaryMultiplier σ hσ ^ 2)) :=
    completeSpace_innerSubspace
      (isInnerMultiplier_pow (isInnerMultiplier_blaschkeBoundaryMultiplier σ hσ) 2)
  exact Subtype.ext (starProjection_reproducingKernel_innerSubspace
    (isInnerMultiplier_pow (isInnerMultiplier_blaschkeBoundaryMultiplier σ hσ) 2) w).symm

/-- Bridge to Mathlib's `RKHS`: the submodule `RKHS.kerFun` of `blaschkeSqSubspace σ hσ` at `1`
coincides with `blaschkeSqKernel σ hσ w`. -/
@[simp]
theorem rkhs_kerFun_blaschkeSqSubspace_one {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (w : Metric.ball (0 : ℂ) 1) :
    RKHS.kerFun (blaschkeSqSubspace σ hσ) w 1 = blaschkeSqKernel σ hσ w := by
  rw [RKHS.kerFun_submodule, ContinuousLinearMap.comp_apply, ← RKHS.scalarKerFun_def,
    TauCeti.HardySpace.scalarKerFun_eq_reproducingKernel,
    blaschkeSqKernel_eq_orthogonalProjectionOnto]

/-- Closed-form interior disc function of `blaschkeSqKernel σ hσ w`:
$z \mapsto \overline{B_\sigma(w)^2}\, B_\sigma(z)^2 / (1 - \overline{w} z)$. -/
theorem diskFunction_coe_blaschkeSqKernel {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (w : Metric.ball (0 : ℂ) 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ((blaschkeSqKernel σ hσ w : TauCeti.HardySpace)).diskFunction z =
      starRingEnd ℂ (Complex.finiteBlaschkeProd σ w ^ 2) *
        Complex.finiteBlaschkeProd σ z ^ 2 / (1 - starRingEnd ℂ (w : ℂ) * z) := by
  rw [blaschkeSqKernel_def, diskFunction_coe_innerSubspaceKernel _ w hz,
    diskFunction_toeplitz_blaschkeBoundaryMultiplier_pow σ hσ 2 (hardyBasis 0)
      (mem_ball_zero_iff.mp w.property),
    diskFunction_toeplitz_blaschkeBoundaryMultiplier_pow σ hσ 2 (hardyBasis 0) hz]
  simp only [TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]

/-- The $m$-th derivative reproducing kernel of `blaschkeSqSubspace σ hσ` at $w \in B(0, 1)$,
defined as the orthogonal projection of $m!\, k_{w, m}$ onto `blaschkeSqSubspace σ hσ`. -/
def blaschkeSqDerivKernel {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1)
    (w : Metric.ball (0 : ℂ) 1) (m : ℕ) : blaschkeSqSubspace σ hσ :=
  (blaschkeSqSubspace σ hσ).orthogonalProjectionOnto
    ((m.factorial : ℂ) • TauCeti.HardySpace.genSzegoKernel w m)

/-- Definitional unfolding of `HardySpace.blaschkeSqDerivKernel`. -/
theorem blaschkeSqDerivKernel_def {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (w : Metric.ball (0 : ℂ) 1) (m : ℕ) :
    blaschkeSqDerivKernel σ hσ w m =
      (blaschkeSqSubspace σ hσ).orthogonalProjectionOnto
        ((m.factorial : ℂ) • TauCeti.HardySpace.genSzegoKernel w m) :=
  (rfl)

/-- Derivative reproducing identity for `HardySpace.blaschkeSqDerivKernel`: pairing against
`blaschkeSqDerivKernel σ hσ w m` evaluates the $m$-th complex derivative at $w$. -/
@[simp high]
theorem inner_blaschkeSqDerivKernel {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (w : Metric.ball (0 : ℂ) 1) (m : ℕ)
    (h : blaschkeSqSubspace σ hσ) :
    ⟪blaschkeSqDerivKernel σ hσ w m, h⟫_ℂ =
      iteratedDeriv m (h : TauCeti.HardySpace).diskFunction w := by
  rw [blaschkeSqDerivKernel_def, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    inner_smul_left, Complex.conj_natCast, TauCeti.HardySpace.inner_genSzegoKernel, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]

/-- At order $m = 0$, `blaschkeSqDerivKernel` coincides with `blaschkeSqKernel`. -/
@[simp]
theorem blaschkeSqDerivKernel_zero {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (w : Metric.ball (0 : ℂ) 1) :
    blaschkeSqDerivKernel σ hσ w 0 = blaschkeSqKernel σ hσ w := by
  rw [blaschkeSqDerivKernel_def, Nat.factorial_zero, Nat.cast_one, one_smul,
    TauCeti.HardySpace.genSzegoKernel_zero, ← blaschkeSqKernel_eq_orthogonalProjectionOnto]

/-- First-derivative reproducing identity for `blaschkeSqDerivKernel σ hσ w 1`. -/
theorem inner_blaschkeSqDerivKernel_one {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (w : Metric.ball (0 : ℂ) 1)
    (h : blaschkeSqSubspace σ hσ) :
    ⟪blaschkeSqDerivKernel σ hσ w 1, h⟫_ℂ =
      deriv (h : TauCeti.HardySpace).diskFunction w := by
  rw [inner_blaschkeSqDerivKernel, iteratedDeriv_one]

/-- Explicit $m$-th derivative kernel disc function on `Metric.ball (0 : ℂ) 1`:
$F_{K_{B^2, w}^{(m)}}(z) = B_\sigma(z)^2 \overline{\partial_\zeta^m (B_\sigma(\zeta)^2 /
(1 - \overline{z} \zeta))|_{\zeta = w}}$. -/
theorem diskFunction_coe_blaschkeSqDerivKernel {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (w : Metric.ball (0 : ℂ) 1) (m : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((blaschkeSqDerivKernel σ hσ w m : TauCeti.HardySpace)).diskFunction z =
      Complex.finiteBlaschkeProd σ z ^ 2 *
        starRingEnd ℂ
          (iteratedDeriv m
            (fun ζ : ℂ ↦ Complex.finiteBlaschkeProd σ ζ ^ 2 / (1 - starRingEnd ℂ z * ζ)) w) := by
  rw [← inner_blaschkeSqKernel σ hσ ⟨z, hz⟩ (blaschkeSqDerivKernel σ hσ w m),
    ← inner_conj_symm, inner_blaschkeSqDerivKernel]
  have hev : ((blaschkeSqKernel σ hσ ⟨z, hz⟩ : TauCeti.HardySpace)).diskFunction =ᶠ[𝓝 (w : ℂ)]
      fun ζ : ℂ ↦ starRingEnd ℂ (Complex.finiteBlaschkeProd σ z ^ 2) *
        (Complex.finiteBlaschkeProd σ ζ ^ 2 / (1 - starRingEnd ℂ z * ζ)) :=
    eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball (0 : ℂ) 1, isOpen_ball.mem_nhds w.property,
      fun ζ hζ ↦ by
        rw [diskFunction_coe_blaschkeSqKernel σ hσ ⟨z, hz⟩ (mem_ball_zero_iff.mp hζ),
          mul_div_assoc]⟩
  rw [hev.iteratedDeriv_eq m, iteratedDeriv_const_mul_field, map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Explicit interior disc function formula for the first-derivative reproducing kernel
`blaschkeSqDerivKernel σ hσ w 1` on `Metric.ball (0 : ℂ) 1`. -/
theorem diskFunction_coe_blaschkeSqDerivKernel_one {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (w : Metric.ball (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((blaschkeSqDerivKernel σ hσ w 1 : TauCeti.HardySpace)).diskFunction z =
      Complex.finiteBlaschkeProd σ z ^ 2 *
        starRingEnd ℂ
          (deriv
            (fun ζ : ℂ ↦ Complex.finiteBlaschkeProd σ ζ ^ 2 / (1 - starRingEnd ℂ z * ζ)) w) := by
  simpa only [iteratedDeriv_one] using diskFunction_coe_blaschkeSqDerivKernel σ hσ w 1 hz

end ReproducingAndDerivativeKernels

end HardySpace
