module

public import PaperLib.Analysis.PDE.NormalizedPLaplace.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Topology.Sets.Opens

/-!
# Weak Jacobian Matrices, Hilbert–Schmidt Identification, and Local Sobolev Bridges

Hilbert–Schmidt norm formulas and local Sobolev weak-derivative bridges for
`NormalizedPLaplace.weakJacobianMatrix` and `PaperLib.MemW1pLoc`:

* Hilbert–Schmidt norm identification (`NormalizedPLaplace.hilbertSchmidtNorm_toEuclideanCLM`,
  `NormalizedPLaplace.frobeniusNorm_sq_toEuclideanCLM`) and almost-everywhere agreement of
  `NormalizedPLaplace.weakJacobianMatrix` with `Curvilinear.jacobianMatrix` for $C^1$
  vector fields (`NormalizedPLaplace.weakJacobianMatrix_ae_eq_jacobianMatrix`).
* Global weak Fréchet differentiability
  (`NormalizedPLaplace.exists_hasWeakFDerivOn_of_memW1pLoc`), coordinate weak-gradient
  identification (`NormalizedPLaplace.weakJacobianMatrix_apply_ae_eq_gradient`,
  `NormalizedPLaplace.gradient_ae_eq_weakJacobianMatrix_of_memW1pLoc`), local matrix $L^q$
  membership (`NormalizedPLaplace.memLpLocOn_weakJacobianMatrix_of_memW1pLoc`), and compact
  integrability of $|DF|_F^2$ and $\sigma_2(DF)$ for $W^{1,2}_{\mathrm{loc}}$ fields.

## Main declarations

* `NormalizedPLaplace.hilbertSchmidtNorm_toEuclideanCLM`,
  `NormalizedPLaplace.frobeniusNorm_sq_toEuclideanCLM`,
  `NormalizedPLaplace.hasWeakFDerivOn_of_contDiffOn_jacobianMatrix`,
  `NormalizedPLaplace.weakJacobianMatrix_ae_eq_jacobianMatrix`,
  `NormalizedPLaplace.frobeniusNorm_sq_weakJacobianMatrix_eq`,
  `NormalizedPLaplace.frobeniusNorm_sq_weakJacobianMatrix_ae_eq_jacobianMatrix`.
* `NormalizedPLaplace.exists_hasWeakFDerivOn_of_memW1pLoc`,
  `NormalizedPLaplace.weakJacobianMatrix_apply_ae_eq_gradient`,
  `NormalizedPLaplace.memLpLocOn_weakJacobianMatrix_of_memW1pLoc`,
  `NormalizedPLaplace.integrableOn_frobeniusNorm_sq_weakJacobianMatrix`,
  `NormalizedPLaplace.integrableOn_sigma2Matrix_weakJacobianMatrix`,
  `NormalizedPLaplace.gradient_ae_eq_weakJacobianMatrix_of_memW1pLoc`.

## References

* Yuqing Wang, Yuan Zhou, *A quantitative second order Sobolev regularity for (inhmogeneous)
  normalized $p(\cdot)$-Laplace equations*, arXiv:2403.03784 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open PaperLib.Curvilinear Filter InnerProductSpace MeasureTheory Metric PaperLib Set
open TauCeti TauCeti.PDE
  TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius
  RealInnerProductSpace Topology

namespace NormalizedPLaplace

private lemma euclideanSpace_apply_eq_inner {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    v i = ⟪EuclideanSpace.single i (1 : ℝ), v⟫_ℝ := by
  simp [EuclideanSpace.inner_single_left]

private lemma sum_sq_euclideanSpace {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, q j ^ 2 = ‖q‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-! ### Section 1: Hilbert–Schmidt Identification and $C^1$ Weak Jacobians -/

section WeakJacobian

/-- The Hilbert–Schmidt norm of `Matrix.toEuclideanCLM M` equals `frobeniusNorm M`. -/
theorem hilbertSchmidtNorm_toEuclideanCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).hilbertSchmidtNorm = frobeniusNorm M := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toHilbertBasis
  rw [(Matrix.toEuclideanCLM (𝕜 := ℝ) M).hilbertSchmidtNorm_eq_sqrt b,
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).hilbertSchmidtEnergy_def b, tsum_fintype,
    frobeniusNorm_eq_sqrt_sum]
  congr 1
  have hsum : (∑ j : Fin n, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (b j)‖ₑ ^ 2).toReal =
      ∑ j : Fin n, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (b j)‖ ^ 2 := by
    rw [ENNReal.toReal_sum fun j _ ↦ by simp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_pow, toReal_eNorm]
  rw [hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sum_sq_euclideanSpace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb : b j = EuclideanSpace.single j (1 : ℝ) := by simp [b]
  rw [hb, Matrix.toEuclideanCLM_apply_apply]
  simp [EuclideanSpace.single]

/-- The squared Hilbert–Schmidt norm of `Matrix.toEuclideanCLM M` equals `frobeniusNorm M ^ 2`. -/
theorem frobeniusNorm_sq_toEuclideanCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).hilbertSchmidtNorm ^ 2 = frobeniusNorm M ^ 2 := by
  rw [hilbertSchmidtNorm_toEuclideanCLM]

/-- Any $C^1$ vector field $F$ on an open set $U \subseteq \mathbb{R}^n$ is weakly
differentiable on $U$ with weak derivative `Matrix.toEuclideanCLM (jacobianMatrix F x)`. -/
theorem hasWeakFDerivOn_of_contDiffOn_jacobianMatrix {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiffOn ℝ 1 F U) :
    HasWeakFDerivOn volume ⟨U, hU⟩ F
      (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix F x)) := by
  have hf_diff : ∀ x ∈ U, DifferentiableAt ℝ F x := fun x hx ↦
    (hF.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  have hf_loc : LocallyIntegrableOn (fderiv ℝ F) (⟨U, hU⟩ : Opens (EuclideanSpace ℝ (Fin n)))
      volume :=
    (hF.continuousOn_fderiv_of_isOpen hU le_rfl).locallyIntegrableOn hU.measurableSet
  have hw := hasWeakFDerivOn_of_differentiableOn (μ := volume)
    (Ω := (⟨U, hU⟩ : Opens (EuclideanSpace ℝ (Fin n)))) hf_loc hf_diff
  refine hw.congr_ae_deriv (ae_restrict_of_forall_mem hU.measurableSet fun x hx ↦ ?_)
  ext v i
  rw [Matrix.toEuclideanCLM_apply_apply]
  have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  conv_lhs => rw [hv]
  rw [euclideanSpace_apply_eq_inner, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, inner_smul_right, ← euclideanSpace_apply_eq_inner]
  have hproj : (fun y ↦ F y i) = (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) ∘ F := by
    ext y
    simp [EuclideanSpace.inner_single_left]
  have hcoord : fderiv ℝ (fun y ↦ F y i) x =
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp (fderiv ℝ F x) := by
    rw [hproj]
    exact ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x
      (hf_diff x hx).hasFDerivAt).fderiv
  rw [Curvilinear.jacobianMatrix_apply, Curvilinear.partialDeriv_eq_fderiv, hcoord,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, EuclideanSpace.inner_single_left,
    conj_trivial, one_mul, mul_comm]

/-- On an open set $U \subseteq \mathbb{R}^n$, the weak Jacobian matrix of a $C^1$ vector field
$F$ agrees almost everywhere on $U$ with `Curvilinear.jacobianMatrix F`. -/
theorem weakJacobianMatrix_ae_eq_jacobianMatrix {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiffOn ℝ 1 F U) :
    weakJacobianMatrix U F =ᵐ[volume.restrict U] jacobianMatrix F := by
  filter_upwards [weakJacobianMatrix_ae_eq hU
    (hasWeakFDerivOn_of_contDiffOn_jacobianMatrix hU hF)] with x hx
  rw [hx]
  ext i j
  rw [Matrix.of_apply, Matrix.toEuclideanCLM_apply_apply]
  simp [EuclideanSpace.single]

/-- For any weakly differentiable vector field $F$ on open $U \subseteq \mathbb{R}^n$ with weak
Fréchet derivative $D$, `frobeniusNorm (weakJacobianMatrix U F x) ^ 2` equals the squared
Hilbert–Schmidt norm `(D x).hilbertSchmidtNorm ^ 2` almost everywhere on $U$. -/
theorem frobeniusNorm_sq_weakJacobianMatrix_eq {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hD : HasWeakFDerivOn volume ⟨U, hU⟩ F D) :
    (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ 2) =ᵐ[volume.restrict U]
      fun x ↦ (D x).hilbertSchmidtNorm ^ 2 := by
  filter_upwards [weakJacobianMatrix_ae_eq hU hD] with x hx
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (D x (EuclideanSpace.single j 1)) i
  have hM : Matrix.toEuclideanCLM (𝕜 := ℝ) M = D x := by
    ext v i
    rw [Matrix.toEuclideanCLM_apply_apply]
    have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    conv_rhs => rw [hv]
    rw [euclideanSpace_apply_eq_inner, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, inner_smul_right, ← euclideanSpace_apply_eq_inner]
    simp [M, mul_comm]
  rw [hx]
  change frobeniusNorm M ^ 2 = (D x).hilbertSchmidtNorm ^ 2
  rw [← hM, frobeniusNorm_sq_toEuclideanCLM]

/-- For a $C^1$ vector field $F$ on an open set $U \subseteq \mathbb{R}^n$,
`frobeniusNorm (weakJacobianMatrix U F x) ^ 2` agrees almost everywhere on $U$ with
`frobeniusNorm (jacobianMatrix F x) ^ 2`. -/
theorem frobeniusNorm_sq_weakJacobianMatrix_ae_eq_jacobianMatrix {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiffOn ℝ 1 F U) :
    (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ 2) =ᵐ[volume.restrict U]
      fun x ↦ frobeniusNorm (jacobianMatrix F x) ^ 2 := by
  filter_upwards [weakJacobianMatrix_ae_eq_jacobianMatrix hU hF] with x hx
  rw [hx]

end WeakJacobian

/-! ### Section 2: Local Vector Sobolev Bridge to `HasWeakFDerivOn` and `weakJacobianMatrix` -/

section LocalSobolevBridge

private lemma euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  simp [EuclideanSpace.single, Pi.single_apply]

private lemma matrixEntryCLM_apply {n : ℕ} (i j : Fin n) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ, ∀ M : Matrix (Fin n) (Fin n) ℝ, L M = M i j := by
  let L₀ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun M N ↦ rfl
      map_smul' := fun c M ↦ rfl }
  refine ⟨L₀.mkContinuous 1 fun M ↦ ?_, fun M ↦ rfl⟩
  rw [one_mul, Real.norm_eq_abs, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
  rw [← frobeniusNorm_def]
  have hsq : M i j ^ 2 ≤ frobeniusNorm M ^ 2 := by
    rw [frobeniusNorm_sq]
    exact (Finset.single_le_sum (fun j' _ ↦ sq_nonneg (M i j')) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (M i' j'))
        (Finset.mem_univ i))
  calc Real.sqrt (M i j ^ 2)
      ≤ Real.sqrt (frobeniusNorm M ^ 2) := Real.sqrt_le_sqrt hsq
    _ = frobeniusNorm M := Real.sqrt_sq (frobeniusNorm_nonneg M)

private lemma memLp_entry_of_memLpLocOn {n : ℕ} {q : ℝ≥0∞}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hM : MemLpLocOn volume q U M)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKU : K ⊆ U) (hK : IsCompact K)
    (i j : Fin n) :
    MemLp (fun x ↦ M x i j) q (volume.restrict K) := by
  obtain ⟨L, hL⟩ := matrixEntryCLM_apply (n := n) i j
  exact ((memLpLocOn_iff.mp (hM.clm_comp L)) K hKU hK).ae_eq (ae_of_all _ fun x ↦ hL (M x))

/-- Every vector field $F \in W^{1,q}_{\mathrm{loc}}(U)$ ($1 \le q \le \infty$) on an open set
$U \subseteq \mathbb{R}^n$ admits a global weak Fréchet derivative on $U$. -/
theorem exists_hasWeakFDerivOn_of_memW1pLoc {n : ℕ} {q : ℝ≥0∞}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ q F) :
    ∃ D : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      HasWeakFDerivOn volume ⟨U, hU⟩ F D := by
  obtain ⟨Du, hDu, -⟩ := hF.exists_hasWeakGradOn
  let L : Fin n → ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) := fun i ↦
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))
  have hcoord : ∀ i : Fin n,
      HasWeakFDerivOn volume ⟨U, hU⟩ (fun y ↦ F y i • EuclideanSpace.single i (1 : ℝ))
        (fun y ↦ (L i).comp (innerSL ℝ (Du y i))) := fun i ↦
    (hDu.hasWeakFDerivOn i).clm_comp (L i)
  have hsum := HasWeakFDerivOn.sum Finset.univ fun i _ ↦ hcoord i
  have hF_eq : (fun y ↦ ∑ i : Fin n, F y i • EuclideanSpace.single i (1 : ℝ)) = F :=
    funext fun y ↦ (euclideanSpace_eq_sum_single (F y)).symm
  rw [hF_eq] at hsum
  exact ⟨_, hsum⟩

/-- On any open subset $V \subseteq U$, if $w \in W^{1,q}(V)$ represents the $i$-th coordinate of
$F \in W^{1,q}_{\mathrm{loc}}(U)$ almost everywhere on $V$, then the $(i, j)$ entry of
`NormalizedPLaplace.weakJacobianMatrix U F` agrees almost everywhere on $V$ with the $j$-th
coordinate of `TauCeti.W1p.gradient w`. -/
theorem weakJacobianMatrix_apply_ae_eq_gradient {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ q F)
    {V : Opens (EuclideanSpace ℝ (Fin n))} (hVU : (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ U)
    {i : Fin n} {w : W1p volume V q}
    (hw : W1p.value w =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] fun x ↦ F x i)
    (j : Fin n) :
    (fun x ↦ weakJacobianMatrix U F x i j) =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ W1p.gradient w x j := by
  obtain ⟨D, hD⟩ := exists_hasWeakFDerivOn_of_memW1pLoc hU hF
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
  have hproj_eq : (fun x ↦ proj (F x)) = fun x ↦ F x i := by
    ext x
    simp [proj, EuclideanSpace.inner_single_left]
  have hD_coord : HasWeakFDerivOn volume V (fun x ↦ F x i) (fun x ↦ proj.comp (D x)) := by
    rw [← hproj_eq]
    exact (hD.mono hVU).clm_comp proj
  have hw_coord : HasWeakFDerivOn volume V (fun x ↦ F x i)
      (fun x ↦ innerSL ℝ (W1p.gradient w x)) :=
    (W1p.hasWeakFDerivOn w).congr_ae hw
  have hae_deriv := hD_coord.ae_eq hw_coord
  have hae_mat := ae_restrict_of_ae_restrict_of_subset hVU (weakJacobianMatrix_ae_eq hU hD)
  filter_upwards [hae_mat, hae_deriv] with x hx_mat hx_deriv
  have hval := DFunLike.congr_fun hx_deriv (EuclideanSpace.single j (1 : ℝ))
  simp only [ContinuousLinearMap.comp_apply, proj, innerSL_apply_apply,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul,
    EuclideanSpace.inner_single_right] at hval
  rw [hx_mat, Matrix.of_apply, hval]

/-- For any vector field $F \in W^{1,q}_{\mathrm{loc}}(U)$ on an open set $U \subseteq
\mathbb{R}^n$, its weak Jacobian matrix belongs to $L^q_{\mathrm{loc}}(U)$. -/
theorem memLpLocOn_weakJacobianMatrix_of_memW1pLoc {n : ℕ} {q : ℝ≥0∞}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ q F) :
    MemLpLocOn volume q U (weakJacobianMatrix U F) := by
  obtain ⟨Du, hDu, hDu_Lp⟩ := hF.exists_hasWeakGradOn
  obtain ⟨D, hD⟩ := exists_hasWeakFDerivOn_of_memW1pLoc hU hF
  let A : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n)) →ₗ[ℝ]
      Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun g ↦ Matrix.of fun i j ↦ g i j
      map_add' := fun g₁ g₂ ↦ by ext i j; simp
      map_smul' := fun c g ↦ by ext i j; simp }
  let AL : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n)) →L[ℝ]
      Matrix (Fin n) (Fin n) ℝ := by
    refine A.mkContinuous 1 fun g ↦ ?_
    rw [one_mul, ← frobeniusNorm_def]
    have hsq : frobeniusNorm (A g) ^ 2 = ‖g‖ ^ 2 := by
      rw [frobeniusNorm_sq, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa [A] using sum_sq_euclideanSpace (g i)
    rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), ← Real.sqrt_sq (norm_nonneg g), hsq]
  have hmem : MemLpLocOn volume q U (fun x ↦ AL (Du x)) := hDu_Lp.clm_comp AL
  have hD_coord : ∀ i : Fin n,
      (fun x ↦ (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp (D x)) =ᵐ[volume.restrict U]
        fun x ↦ innerSL ℝ (Du x i) := fun i ↦ by
    let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
    have hproj_eq : (fun x ↦ proj (F x)) = fun x ↦ F x i := by
      ext x
      simp [proj, EuclideanSpace.inner_single_left]
    have h1 : HasWeakFDerivOn volume ⟨U, hU⟩ (fun x ↦ F x i) (fun x ↦ proj.comp (D x)) := by
      rw [← hproj_eq]
      exact hD.clm_comp proj
    exact h1.ae_eq (hDu.hasWeakFDerivOn i)
  have hae : (fun x ↦ AL (Du x)) =ᵐ[volume.restrict U] weakJacobianMatrix U F := by
    have hall := ae_all_iff.mpr hD_coord
    filter_upwards [weakJacobianMatrix_ae_eq hU hD, hall] with x hx_mat hx_coord
    rw [hx_mat]
    ext i j
    have hval := DFunLike.congr_fun (hx_coord i) (EuclideanSpace.single j (1 : ℝ))
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_left, conj_trivial, one_mul,
      EuclideanSpace.inner_single_right] at hval
    change (A.mkContinuous 1 _ (Du x)) i j = ((D x) (EuclideanSpace.single j 1)) i
    rw [LinearMap.mkContinuous_apply]
    simp only [A, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    exact hval.symm
  exact hmem.congr_ae hae

/-- For $F \in W^{1,2}_{\mathrm{loc}}(U)$ on open $U \subseteq \mathbb{R}^n$, the squared Frobenius
norm `frobeniusNorm (weakJacobianMatrix U F x) ^ 2` is integrable on every compact $K \subseteq
U$. -/
theorem integrableOn_frobeniusNorm_sq_weakJacobianMatrix {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ 2 F)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKU : K ⊆ U) (hK : IsCompact K) :
    IntegrableOn (fun x ↦ frobeniusNorm (weakJacobianMatrix U F x) ^ 2) K volume := by
  have hmat := memLpLocOn_weakJacobianMatrix_of_memW1pLoc hU hF
  simp only [IntegrableOn, frobeniusNorm_sq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      (memLp_entry_of_memLpLocOn hmat hKU hK i j).integrable_sq

/-- For $F \in W^{1,2}_{\mathrm{loc}}(U)$ on open $U \subseteq \mathbb{R}^n$, the second elementary
symmetric invariant `sigma2Matrix (weakJacobianMatrix U F x)` is integrable on every compact
$K \subseteq U$. -/
theorem integrableOn_sigma2Matrix_weakJacobianMatrix {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ 2 F)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKU : K ⊆ U) (hK : IsCompact K) :
    IntegrableOn (fun x ↦ sigma2Matrix (weakJacobianMatrix U F x)) K volume := by
  have hmat := memLpLocOn_weakJacobianMatrix_of_memW1pLoc hU hF
  simp only [IntegrableOn, sigma2Matrix_def]
  refine Integrable.neg (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ?_)
  split_ifs
  · exact ((memLp_entry_of_memLpLocOn hmat hKU hK i i).integrable_mul
      (memLp_entry_of_memLpLocOn hmat hKU hK j j)).sub
      ((memLp_entry_of_memLpLocOn hmat hKU hK i j).integrable_mul
      (memLp_entry_of_memLpLocOn hmat hKU hK j i))
  · exact integrable_zero _ _ _

end LocalSobolevBridge

/-- Row-wise coordinate gradient identification for `PaperLib.MemW1pLoc`. -/
theorem gradient_ae_eq_weakJacobianMatrix_of_memW1pLoc {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : MemW1pLoc volume ⟨U, hU⟩ q F)
    {V : Opens (EuclideanSpace ℝ (Fin n))} (hVU : (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ U)
    (i : Fin n) {w : W1p volume V q}
    (hw : W1p.value w =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] fun x ↦ F x i) :
    ∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))),
      ∀ j : Fin n, W1p.gradient w x j = weakJacobianMatrix U F x i j := by
  have hj : ∀ j : Fin n,
      ∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))),
        W1p.gradient w x j = weakJacobianMatrix U F x i j :=
    fun j ↦ (weakJacobianMatrix_apply_ae_eq_gradient hU hF hVU hw j).symm
  exact eventually_all.mpr hj

end NormalizedPLaplace
