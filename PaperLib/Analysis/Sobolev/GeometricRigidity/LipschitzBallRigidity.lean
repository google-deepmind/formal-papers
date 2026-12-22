module

public import PaperLib.Analysis.Sobolev.GeometricRigidity

import PaperLib.Analysis.Sobolev.GeometricRigidity.BallKorn
import PaperLib.Analysis.Sobolev.GeometricRigidity.HarmonicRigidity
import PaperLib.Analysis.Sobolev.GeometricRigidity.MatrixCofactor
import PaperLib.Analysis.Sobolev.GeometricRigidity.PiolaIdentity
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.DirichletProblem.Poincare

/-!
# Interior Ball $L^2$ Geometric Rigidity for Lipschitz Maps

This module establishes vector-valued $W^{1,2}$ coordinate decomposition, affine change-of-variables
and large-energy ball estimates, and interior $L^2$ geometric rigidity on the unit ball for
$K$-Lipschitz maps in dimensions $n \ge 2$ under standard Lean axioms, implementing the first main
step of Friesecke–James–Müller:

1. **Vector-valued $W^{1,2}$ coordinate correspondence**
   (`PaperLib.GeometricRigidity.exists_w1p_coords_of_memVectorW12`,
   `PaperLib.GeometricRigidity.memVectorW12_of_w1p_coords`):
   passing between `MemVectorW12 U v Dv` and `n`-tuples of scalar `TauCeti.W1p volume U 2`
   functions.
2. **Ball change-of-variables and large-energy rigidity**
   (`PaperLib.GeometricRigidity.setIntegral_ball_comp_smul_add`,
   `PaperLib.GeometricRigidity.large_energy_rigidity_ball`):
   affine scaling of set integrals on Euclidean balls and the elementary large-energy bound
   comparing `F` against `1 ∈ SO(n)`.
3. **Lipschitz interior ball rigidity**
   (`PaperLib.GeometricRigidity.exists_lipschitz_interior_rigidity_unitBall`):
   using the Dirichlet problem for $-\Delta$ on the unit ball, the $W^{1,2}_0$ Piola identity for
   cofactor matrices, and interior harmonic rigidity, every $K$-Lipschitz map on $B(0, 1)$ admits
   a rotation $R \in \mathrm{SO}(n)$ controlling $\|Dv - R\|_{L^2(B(0, 1/8))}^2$ by
   $C(n, K) \|\mathrm{dist}(Dv, \mathrm{SO}(n))\|_{L^2(B(0, 1))}^2$.

## Main declarations

* `PaperLib.GeometricRigidity.exists_w1p_coords_of_memVectorW12`
* `PaperLib.GeometricRigidity.memVectorW12_of_w1p_coords`
* `PaperLib.GeometricRigidity.setIntegral_ball_comp_smul_add`
* `PaperLib.GeometricRigidity.large_energy_rigidity_ball`
* `PaperLib.GeometricRigidity.exists_lipschitz_interior_rigidity_unitBall`
-/

public section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Pointwise
  Topology

open GeometricRigidity

namespace PaperLib.GeometricRigidity

/-! ### 1. Common Sobolev, Matrix, and Change-of-Variables Helpers -/

section Helpers

private theorem frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private theorem continuous_cofactor (n : ℕ) :
    Continuous (Matrix.cofactor :
      Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hfun : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.cofactor i j) =
      fun A ↦ ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j),
        (Equiv.Perm.sign σ : ℝ) * ∏ r ∈ Finset.univ.erase i, A r (σ r) :=
    funext fun A ↦ cofactor_apply_eq_sum_perm A i j
  rw [hfun]
  fun_prop

private theorem memLp_finset_sum_aux {E F ι : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → E → F} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hsum]
    exact h1.add h2

private theorem dist_sq_le_two_add_two_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    A.distSpecialOrthogonal ^ 2 ≤ 2 * B.distSpecialOrthogonal ^ 2 + 2 * ‖A - B‖ ^ 2 := by
  have h2 : A.distSpecialOrthogonal ≤ B.distSpecialOrthogonal + ‖A - B‖ := by
    linarith [(abs_le.mp (distSpecialOrthogonal_sub_le A B)).2]
  have h3 : A.distSpecialOrthogonal ^ 2 ≤ (B.distSpecialOrthogonal + ‖A - B‖) ^ 2 :=
    pow_le_pow_left₀ (Matrix.distSpecialOrthogonal_nonneg _) h2 2
  nlinarith [sq_nonneg (B.distSpecialOrthogonal - ‖A - B‖)]

private theorem norm_sub_sq_le_two_add_two {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a - c‖ ^ 2 ≤ 2 * ‖b - c‖ ^ 2 + 2 * ‖a - b‖ ^ 2 := by
  have htri : ‖a - c‖ ≤ ‖b - c‖ + ‖a - b‖ := by
    have hsplit : a - c = (b - c) + (a - b) := by abel
    rw [hsplit]; exact norm_add_le _ _
  have hsq : ‖a - c‖ ^ 2 ≤ (‖b - c‖ + ‖a - b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖b - c‖ - ‖a - b‖)]

private theorem w1p_gradient_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : TauCeti.W1p μ U p) :
    TauCeti.W1p.gradient (u - v) = TauCeti.W1p.gradient u - TauCeti.W1p.gradient v :=
  map_sub TauCeti.W1p.gradient u v

private theorem memLp_two_integrable_inner {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ : Measure E} {f g : E → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ := by
  refine ((hf.norm.integrable_sq.const_mul (1 / 2 : ℝ)).add
    (hg.norm.integrable_sq.const_mul (1 / 2 : ℝ))).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hcs := abs_real_inner_le_norm (f x) (g x)
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

private noncomputable def matrixRowCLM {n : ℕ} (i : Fin n) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ WithLp.toLp 2 fun j ↦ A i j
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun (_ : ℝ) _ ↦ by ext j; simp }

private theorem integrable_sum_row_mul {E : Type*} [MeasurableSpace E] {n : ℕ} {μ : Measure E}
    {F : E → Matrix (Fin n) (Fin n) ℝ} {g : E → EuclideanSpace ℝ (Fin n)}
    (hF : MemLp F 2 μ) (hg : MemLp g 2 μ) (i : Fin n) :
    Integrable (fun x ↦ ∑ j : Fin n, F x i j * g x j) μ := by
  refine (memLp_two_integrable_inner ((matrixRowCLM i).comp_memLp' hF) hg).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rfl

private theorem integral_norm_sq_le_of_eq_inner {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ : Measure E} {f g : E → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (heq : ∫ x, ‖g x‖ ^ 2 ∂μ = ∫ x, ⟪f x, g x⟫_ℝ ∂μ) :
    ∫ x, ‖g x‖ ^ 2 ∂μ ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hmono := integral_mono (memLp_two_integrable_inner hf hg)
    ((hf.norm.integrable_sq.const_mul (1 / 2 : ℝ)).add
      (hg.norm.integrable_sq.const_mul (1 / 2 : ℝ))) fun x ↦ by
      dsimp only [Pi.add_apply]
      have hcs : ⟪f x, g x⟫_ℝ ≤ ‖f x‖ * ‖g x‖ := real_inner_le_norm (f x) (g x)
      nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]
  simp only [Pi.add_apply, integral_add (hf.norm.integrable_sq.const_mul _)
    (hg.norm.integrable_sq.const_mul _), integral_const_mul] at hmono
  linarith

/-- Every vector-valued Sobolev function `(v, Dv) ∈ W^{1,2}(U, ℝⁿ)` admits an `n`-tuple of scalar
Sobolev functions `g : Fin n → TauCeti.W1p volume U 2` whose values and gradients agree a.e. on `U`
with the coordinates of `v` and rows of the Jacobian matrix `fderivMatrix (Dv ·)`. -/
theorem exists_w1p_coords_of_memVectorW12 {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dv : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hv : MemVectorW12 U v Dv) :
    ∃ g : Fin n → TauCeti.W1p volume U 2,
      (∀ i, TauCeti.W1p.value (g i) =ᵐ[volume.restrict (U : Set _)] fun x ↦ v x i) ∧
      (∀ i, ∀ᵐ x ∂volume.restrict (U : Set _), ∀ j : Fin n,
        TauCeti.W1p.gradient (g i) x j = fderivMatrix (Dv x) i j) := by
  have hDv_mem : MemLp Dv 2 (volume.restrict (U : Set _)) := by
    let invL : Matrix (Fin n) (Fin n) ℝ →L[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
      fderivMatrixCLE.symm.toLinearMap.toContinuousLinearMap
    exact (invL.comp_memLp' hv.memLp_fderivMatrix).ae_eq (Filter.Eventually.of_forall fun x ↦ by
      change fderivMatrixCLE.symm (fderivMatrix (Dv x)) = Dv x
      rw [← fderivMatrixCLE_apply, fderivMatrixCLE.symm_apply_apply])
  have hcomp (i : Fin n) :
      ∃ gi : TauCeti.W1p volume U 2,
        TauCeti.W1p.value gi =ᵐ[volume.restrict (U : Set _)] (fun x ↦ v x i) ∧
        ∀ᵐ x ∂volume.restrict (U : Set _), ∀ j : Fin n,
          TauCeti.W1p.gradient gi x j = fderivMatrix (Dv x) i j := by
    let proj_i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
    obtain ⟨gi, hval, hgrad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      (proj_i.comp_memLp' hv.memLp_value)
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ
        proj_i).comp_memLp' hDv_mem)
      (hv.hasWeakFDerivOn.clm_comp proj_i)
    refine ⟨gi, hval, hgrad.mono fun x hx j ↦ ?_⟩
    have hinner : TauCeti.W1p.gradient gi x j =
        ⟪TauCeti.W1p.gradient gi x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    rw [hinner, hx, InnerProductSpace.toDual_symm_apply]
    simp [proj_i, fderivMatrix_apply]
  choose g hg_val hg_grad using hcomp
  exact ⟨g, hg_val, hg_grad⟩

/-- Any `n`-tuple of scalar Sobolev functions `u : Fin n → TauCeti.W1p volume U 2` assembles into a
vector-valued Sobolev pair in `MemVectorW12 U` whose Jacobian matrix rows are the gradients of the
components `u i`. -/
theorem memVectorW12_of_w1p_coords {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    (u : Fin n → TauCeti.W1p volume U 2) :
    MemVectorW12 U
      (fun x ↦ WithLp.toLp 2 fun i ↦ TauCeti.W1p.value (u i) x)
      (fun x ↦ fderivMatrixCLE.symm (Matrix.of fun i j ↦ TauCeti.W1p.gradient (u i) x j)) := by
  let eL (i : Fin n) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ))
  have hproj_sum (k : Fin n) (f : Fin n → EuclideanSpace ℝ (Fin n)) :
      (∑ i : Fin n, f i) k = ∑ i : Fin n, f i k :=
    map_sum (EuclideanSpace.proj k) f Finset.univ
  have hproj_eL (k i : Fin n) (r : ℝ) : (eL i r) k = if k = i then r else 0 := by
    change (r • EuclideanSpace.single i (1 : ℝ)) k = _
    rw [PiLp.smul_apply, smul_eq_mul]
    change r * Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ) k = _
    rw [Pi.single_apply]
    split_ifs <;> simp
  have hval_eq :
      (fun x ↦ WithLp.toLp 2 fun i ↦ TauCeti.W1p.value (u i) x) =
        fun x ↦ ∑ i : Fin n, eL i (TauCeti.W1p.value (u i) x) := by
    funext x; refine PiLp.ext fun k ↦ ?_; rw [hproj_sum]; simp [hproj_eL]
  have hder_eq :
      (fun x ↦ fderivMatrixCLE.symm (Matrix.of fun i j ↦ TauCeti.W1p.gradient (u i) x j)) =
        fun x ↦ ∑ i : Fin n,
          (eL i).comp (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (TauCeti.W1p.gradient (u i) x)) := by
    funext x; apply ContinuousLinearMap.ext; intro y; refine PiLp.ext fun k ↦ ?_
    have h1 :
        (fderivMatrixCLE.symm (Matrix.of fun i j ↦ TauCeti.W1p.gradient (u i) x j) y) k =
          ∑ j : Fin n, TauCeti.W1p.gradient (u k) x j * y j := by
      have hmat :
          fderivMatrix (fderivMatrixCLE.symm (Matrix.of fun i j ↦
            TauCeti.W1p.gradient (u i) x j)) =
            Matrix.of fun i j ↦ TauCeti.W1p.gradient (u i) x j := by
        rw [← fderivMatrixCLE_apply, fderivMatrixCLE.apply_symm_apply]
      have hy : y = ∑ j : Fin n, eL j (y j) := by
        refine PiLp.ext fun r ↦ ?_; rw [hproj_sum]; simp [hproj_eL]
      conv_lhs => rw [hy]
      rw [map_sum, hproj_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (fderivMatrixCLE.symm _ (y j • EuclideanSpace.single j (1 : ℝ))) k = _
      rw [map_smul, PiLp.smul_apply, smul_eq_mul]
      have hent := congrFun (congrFun hmat k) j
      rw [fderivMatrix_apply, Matrix.of_apply] at hent
      rw [hent, mul_comm]
    rw [h1, sum_apply]
    have h2 : (∑ i : Fin n, ((eL i).comp (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (TauCeti.W1p.gradient (u i) x))) y) k =
        ⟪TauCeti.W1p.gradient (u k) x, y⟫_ℝ := by
      rw [hproj_sum]; simp [hproj_eL]
    rw [h2, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]
  have hweak : TauCeti.HasWeakFDerivOn volume U
      (fun x ↦ WithLp.toLp 2 fun i ↦ TauCeti.W1p.value (u i) x)
      (fun x ↦ fderivMatrixCLE.symm (Matrix.of fun i j ↦ TauCeti.W1p.gradient (u i) x j)) := by
    rw [hval_eq, hder_eq]
    exact TauCeti.HasWeakFDerivOn.sum Finset.univ fun i _ ↦
      (TauCeti.W1p.hasWeakFDerivOn (u i)).clm_comp (eL i)
  have hmem_v : MemLp (fun x ↦ WithLp.toLp 2 fun i ↦ TauCeti.W1p.value (u i) x) 2
      (volume.restrict (U : Set _)) := by
    rw [hval_eq]
    exact memLp_finset_sum_aux Finset.univ fun i _ ↦
      (eL i).comp_memLp' (Lp.memLp (TauCeti.W1p.value (u i)))
  let rowMap (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ Matrix.of fun r c : Fin n ↦ if r = i then w c else 0
        map_add' := fun a b ↦ by
          ext r c; simp only [Matrix.of_apply, Matrix.add_apply, PiLp.add_apply]; split_ifs <;> simp
        map_smul' := fun (t : ℝ) a ↦ by
          ext r c
          simp only [Matrix.of_apply, Matrix.smul_apply, PiLp.smul_apply, RingHom.id_apply,
            smul_eq_mul]
          split_ifs <;> simp }
  have hmat_eq :
      (fun x ↦ fderivMatrix (fderivMatrixCLE.symm
        (Matrix.of fun i j ↦ TauCeti.W1p.gradient (u i) x j))) =
        fun x ↦ ∑ i : Fin n, rowMap i (TauCeti.W1p.gradient (u i) x) := by
    funext x
    rw [← fderivMatrixCLE_apply, fderivMatrixCLE.apply_symm_apply]
    ext r c; simp [rowMap]
  have hmem_D : MemLp
      (fun x ↦ fderivMatrix (fderivMatrixCLE.symm
        (Matrix.of fun i j ↦ TauCeti.W1p.gradient (u i) x j))) 2
      (volume.restrict (U : Set _)) := by
    rw [hmat_eq]
    exact memLp_finset_sum_aux Finset.univ fun i _ ↦
      (rowMap i).comp_memLp' (Lp.memLp (TauCeti.W1p.gradient (u i)))
  exact memVectorW12_iff.mpr ⟨hweak, hmem_v, hmem_D⟩

/-- Affine change of variables for set integrals over Euclidean balls under `y ↦ α • y + a` with
`α > 0`. -/
theorem setIntegral_ball_comp_smul_add {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n)) {α ρ : ℝ} (hα : 0 < α)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ, F (α • y + a) =
      (α ^ n)⁻¹ * ∫ x in Metric.ball a (α * ρ), F x := by
  let T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 α hα.ne')
  have hpre : T ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (α * ρ) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ := by
    ext y
    change α • y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (α * ρ) ↔ _
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hα.le]
    exact mul_lt_mul_iff_right₀ hα
  have hdet_symm : |LinearMap.det (T.toLinearEquiv.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)| =
      (α ^ n)⁻¹ := by
    have hlm : (T.toLinearEquiv.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) =
        α⁻¹ • (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) := by ext y; rfl
    rw [hlm, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      inv_pow, abs_of_pos (inv_pos.mpr (pow_pos hα n))]
  have hmp_scale :
      MeasurePreserving T volume (ENNReal.ofReal ((α ^ n)⁻¹) • volume) := by
    refine ⟨T.continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply T.continuous.measurable hs, smul_apply, smul_eq_mul]
    have h2 := Measure.addHaar_preimage_linearEquiv (μ := (volume : Measure
      (EuclideanSpace ℝ (Fin n)))) T.toLinearEquiv s
    rwa [hdet_symm] at h2
  have hmp_res : MeasurePreserving T
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ))
      (ENNReal.ofReal ((α ^ n)⁻¹) •
        volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (α * ρ))) := by
    have hres := hmp_scale.restrict_preimage
      (s := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (α * ρ)) Metric.isOpen_ball.measurableSet
    rw [Measure.restrict_smul, hpre] at hres
    exact hres
  have htrans : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (α * ρ), F (z + a) =
      ∫ x in Metric.ball a (α * ρ), F x := by
    have hpre_add : (fun z : EuclideanSpace ℝ (Fin n) ↦ z + a) ⁻¹' Metric.ball a (α * ρ) =
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (α * ρ) := by
      ext z; simp [Metric.mem_ball, dist_eq_norm]
    have hmp_add := (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) a
      ).restrict_preimage (s := Metric.ball a (α * ρ)) Metric.isOpen_ball.measurableSet
    rw [hpre_add] at hmp_add
    have h1 := ((Homeomorph.addRight a).measurableEmbedding.integral_map
      (μ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (α * ρ))) F).symm
    change ∫ z in Metric.ball 0 (α * ρ), F (z + a) =
      ∫ y, F y ∂Measure.map (fun x ↦ x + a) (volume.restrict (Metric.ball 0 (α * ρ))) at h1
    rw [h1, hmp_add.map_eq]
  calc ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ, F (α • y + a)
      = ∫ z, F (z + a) ∂(Measure.map T
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ))) :=
        (T.toHomeomorph.measurableEmbedding.integral_map (fun z ↦ F (z + a))).symm
    _ = ∫ z, F (z + a) ∂(ENNReal.ofReal ((α ^ n)⁻¹) •
          volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (α * ρ))) := by
        rw [hmp_res.map_eq]
    _ = (α ^ n)⁻¹ * ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (α * ρ), F (z + a) := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hα.le n)),
          smul_eq_mul]
    _ = (α ^ n)⁻¹ * ∫ x in Metric.ball a (α * ρ), F x := by rw [htrans]

/-- Elementary large-energy rigidity estimate on a concentric ball `B(0, ρ) ⊆ B(0, 1)`: when
`∫_{B(0, 1)} dist(F, SO(n))² ≥ 1`, comparing `F` directly to the identity matrix `1 ∈ SO(n)` gives
`∫_{B(0, ρ)} ‖F - 1‖² ≤ (2 + 8 n |B(0, ρ)|) ∫_{B(0, 1)} dist(F, SO(n))²`. -/
theorem large_energy_rigidity_ball {n : ℕ} {ρ : ℝ} (hρ : ρ ≤ 1)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hnorm_int : IntegrableOn (fun x ↦ ‖F x - 1‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ) volume)
    (hdist_int : IntegrableOn (fun x ↦ (F x).distSpecialOrthogonal ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume)
    (hE_large : 1 ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      (F x).distSpecialOrthogonal ^ 2) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ, ‖F x - 1‖ ^ 2 ≤
      (2 + 8 * (n : ℝ) *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ)).toReal) *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          (F x).distSpecialOrthogonal ^ 2 := by
  let Bρ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 ρ
  set E : ℝ := ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
    (F x).distSpecialOrthogonal ^ 2
  set Vρ : ℝ := (volume Bρ).toReal
  have hdist_intρ := hdist_int.mono_set (Metric.ball_subset_ball hρ)
  have hpt : ∀ x, ‖F x - 1‖ ^ 2 ≤ 2 * (F x).distSpecialOrthogonal ^ 2 + 8 * (n : ℝ) := fun x ↦ by
    have h2 : ‖F x - 1‖ ^ 2 ≤ ((F x).distSpecialOrthogonal + 2 * √(n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_one_le_distSpecialOrthogonal_add (F x)) 2
    have h3 : (2 * √(n : ℝ)) ^ 2 = 4 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    nlinarith [sq_nonneg ((F x).distSpecialOrthogonal - 2 * √(n : ℝ))]
  have hle1 : ∫ x in Bρ, ‖F x - 1‖ ^ 2 ≤
      2 * (∫ x in Bρ, (F x).distSpecialOrthogonal ^ 2) + 8 * (n : ℝ) * Vρ := by
    have hmono := integral_mono hnorm_int
      ((hdist_intρ.const_mul 2).add (integrableOn_const measure_ball_lt_top.ne)) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add (hdist_intρ.const_mul 2) (integrableOn_const measure_ball_lt_top.ne),
      integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def] at hmono
    exact hmono.trans_eq (by rw [mul_comm (volume Bρ).toReal])
  have hEρ_le : ∫ x in Bρ, (F x).distSpecialOrthogonal ^ 2 ≤ E :=
    setIntegral_mono_set hdist_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (MeasureTheory.ae_subset.mpr (by
        rw [Set.sdiff_eq_empty.mpr (Metric.ball_subset_ball hρ), measure_empty]))
  have hconst_le : 8 * (n : ℝ) * Vρ ≤ (8 * (n : ℝ) * Vρ) * E :=
    le_mul_of_one_le_right (by positivity) hE_large
  linarith

end Helpers

/-! ### 2. Interior Ball Rigidity for Lipschitz Maps -/

section LipschitzRigidity

private theorem weaklyHarmonicOn_of_w1p_energyFormH1_eq_zero {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin n))} (u_coord : Fin n → TauCeti.W1p volume U 2)
    (hu_harm : ∀ (i : Fin n) (φ : TauCeti.W1p0 volume U 2),
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (u_coord i) (φ : TauCeti.W1p volume U 2) = 0) :
    TauCeti.WeaklyHarmonicOn volume U
      (fun x ↦ WithLp.toLp 2 fun i ↦ TauCeti.W1p.value (u_coord i) x) := by
  refine weaklyHarmonicOn_of_memVectorW12_integral_mul_lineDeriv_eq_zero
    (memVectorW12_of_w1p_coords u_coord) fun i φ ↦ ?_
  let φ0 : TauCeti.W1p0 volume U 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume U 2 φ,
      (ClosedSubmodule.mem_toSubmodule_iff _ _).2
        (TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)⟩
  have h0 := hu_harm i φ0
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_apply] at h0
  have hgrad_φ :
      TauCeti.W1p.gradient (φ0 : TauCeti.W1p volume U 2) =ᵐ[volume.restrict (U : Set _)]
        _root_.gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
    change TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ) =ᵐ[_] _
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae 2 φ
  rw [← h0]
  refine integral_congr_ae (hgrad_φ.mono fun x hx ↦ ?_)
  dsimp only
  have hmat : fderivMatrix (fderivMatrixCLE.symm
      (Matrix.of fun r c ↦ TauCeti.W1p.gradient (u_coord r) x c)) =
      Matrix.of fun r c ↦ TauCeti.W1p.gradient (u_coord r) x c := by
    rw [← fderivMatrixCLE_apply, fderivMatrixCLE.apply_symm_apply]
  rw [hx, hmat]
  change ∑ j : Fin n,
      TauCeti.W1p.gradient (u_coord i) x j *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1) =
    ∑ j : Fin n,
      (_root_.gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) j *
        TauCeti.W1p.gradient (u_coord i) x j
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x :=
    (φ.contDiff.of_le (by simp)).differentiable one_ne_zero x
  have hgrad_j : (_root_.gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) j =
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1) := by
    have h1 : (_root_.gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) j =
        ⟪_root_.gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x,
          EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    rw [h1, _root_.gradient, InnerProductSpace.toDual_symm_apply, hdiff.lineDeriv_eq_fderiv]
  rw [hgrad_j, mul_comm]

private theorem memLp_cofactor_sub_of_lipschitz {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin n))} (hbdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hv : LipschitzOnWith K v (U : Set (EuclideanSpace ℝ (Fin n)))) :
    MemLp (fun x ↦ fderivMatrix (fderiv ℝ v x) - (fderivMatrix (fderiv ℝ v x)).cofactor) 2
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hv_w12 : MemVectorW12 U v (fderiv ℝ v) := memVectorW12_of_lipschitzOnWith hbdd hv
  obtain ⟨C_cof, hCcof_pos, hCcof⟩ := exists_norm_sub_cofactor_le_distSpecialOrthogonal n
    (M := √(n : ℝ) * (K : ℝ)) (by positivity)
  have hmeas : AEStronglyMeasurable
      (fun x ↦ fderivMatrix (fderiv ℝ v x) - (fderivMatrix (fderiv ℝ v x)).cofactor)
      (volume.restrict (U : Set _)) :=
    (continuous_id.sub (continuous_cofactor n)).comp_aestronglyMeasurable
      hv_w12.memLp_fderivMatrix.aestronglyMeasurable
  have hdist_lp : MemLp (fun x ↦ C_cof * (fderivMatrix (fderiv ℝ v x)).distSpecialOrthogonal) 2
      (volume.restrict (U : Set _)) := by
    have h1 := (memLp_two_iff_integrable_sq
      (Matrix.continuous_distSpecialOrthogonal.comp_aestronglyMeasurable
        hv_w12.memLp_fderivMatrix.aestronglyMeasurable)).mpr
      (hv_w12.integrableOn_distSpecialOrthogonal_sq hbdd)
    exact h1.const_mul C_cof
  refine hdist_lp.mono' hmeas ?_
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
  have hDv : ‖fderivMatrix (fderiv ℝ v x)‖ ≤ √(n : ℝ) * (K : ℝ) :=
    (norm_fderivMatrix_le _).trans (mul_le_mul_of_nonneg_left
      (norm_fderiv_le_of_lipschitzOn ℝ (U.isOpen.mem_nhds hx) hv) (Real.sqrt_nonneg _))
  exact hCcof (fderivMatrix (fderiv ℝ v x)) hDv

private theorem lipschitz_piola_row_identity {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin n))} (hbdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hv : LipschitzOnWith K v (U : Set (EuclideanSpace ℝ (Fin n))))
    (g u : TauCeti.W1p volume U 2) (w : TauCeti.W1p0 volume U 2) (i : Fin n)
    (hw_eq : (w : TauCeti.W1p volume U 2) = g - u)
    (hg_grad : ∀ᵐ x ∂volume.restrict (U : Set _), ∀ j : Fin n,
      TauCeti.W1p.gradient g x j = fderivMatrix (fderiv ℝ v x) i j)
    (hu_orth : TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 u (w : TauCeti.W1p volume U 2) = 0) :
    ∫ x in (U : Set _), ∑ j : Fin n,
        (TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2) x j) ^ 2 =
      ∫ x in (U : Set _), ∑ j : Fin n,
        (fderivMatrix (fderiv ℝ v x) i j - (fderivMatrix (fderiv ℝ v x)).cofactor i j) *
          TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2) x j := by
  have h1 : ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2)‖ ^ 2 =
      ⟪TauCeti.W1p.gradient g, TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2)⟫_ℝ := by
    have horth : ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2)⟫_ℝ =
        0 := by
      rw [← TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner]; exact hu_orth
    have hgsub : TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2) =
        TauCeti.W1p.gradient g - TauCeti.W1p.gradient u := by
      rw [hw_eq, w1p_gradient_sub]
    rw [← real_inner_self_eq_norm_sq]
    calc ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2),
            TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2)⟫_ℝ
        = ⟪TauCeti.W1p.gradient g - TauCeti.W1p.gradient u,
            TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2)⟫_ℝ := by rw [hgsub]
      _ = ⟪TauCeti.W1p.gradient g, TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2)⟫_ℝ -
            ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2)⟫_ℝ :=
          inner_sub_left _ _ _
      _ = ⟪TauCeti.W1p.gradient g, TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2)⟫_ℝ := by
          rw [horth, sub_zero]
  have hlhs : ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2)‖ ^ 2 =
      ∫ x in (U : Set _), ∑ j : Fin n,
        (TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2) x j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [sq]
  have hrhs1 : ⟪TauCeti.W1p.gradient g, TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2)⟫_ℝ =
      ∫ x in (U : Set _), ∑ j : Fin n,
        fderivMatrix (fderiv ℝ v x) i j *
          TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2) x j := by
    rw [L2.inner_def]
    refine integral_congr_ae (hg_grad.mono fun x hx ↦ ?_)
    dsimp only; rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, conj_trivial, hx j, mul_comm]
  have hpiola : ∫ x in (U : Set _), ∑ j : Fin n,
      (fderivMatrix (fderiv ℝ v x)).cofactor i j *
        TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2) x j = 0 :=
    integral_cofactor_fderivMatrix_inner_gradient_eq_zero_of_lipschitzOnWith hbdd hv w i
  have hint1 : Integrable (fun x ↦ ∑ j : Fin n,
      fderivMatrix (fderiv ℝ v x) i j *
        TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2) x j) (volume.restrict (U : Set _)) := by
    refine (L2.integrable_inner (TauCeti.W1p.gradient g)
      (TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2))).congr (hg_grad.mono fun x hx ↦ ?_)
    dsimp only; rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, conj_trivial, hx j, mul_comm]
  have hint2 : Integrable (fun x ↦ ∑ j : Fin n,
      (fderivMatrix (fderiv ℝ v x)).cofactor i j *
        TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2) x j) (volume.restrict (U : Set _)) := by
    have hv_w12 : MemVectorW12 U v (fderiv ℝ v) := memVectorW12_of_lipschitzOnWith hbdd hv
    have hcof_lp : MemLp (fun x ↦ (fderivMatrix (fderiv ℝ v x)).cofactor) 2
        (volume.restrict (U : Set _)) := by
      have hsub := hv_w12.memLp_fderivMatrix.sub (memLp_cofactor_sub_of_lipschitz hbdd hv)
      exact hsub.ae_eq
        (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply, sub_sub_cancel])
    exact integrable_sum_row_mul hcof_lp
      (Lp.memLp (TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2))) i
  have hsub_int : ∫ x in (U : Set _),
      (∑ j : Fin n, fderivMatrix (fderiv ℝ v x) i j *
          TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2) x j -
        ∑ j : Fin n, (fderivMatrix (fderiv ℝ v x)).cofactor i j *
          TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2) x j) =
      ∫ x in (U : Set _), ∑ j : Fin n,
        (TauCeti.W1p.gradient (w : TauCeti.W1p volume U 2) x j) ^ 2 := by
    rw [integral_sub hint1 hint2, hpiola, sub_zero, ← hrhs1, ← h1, hlhs]
  rw [← hsub_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem lipschitz_harmonic_decomposition {m : ℕ} {K : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hv : LipschitzOnWith K v (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) :
    ∃ (u : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
      (Du : EuclideanSpace ℝ (Fin (m + 1)) →
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))),
      MemVectorW12 (ballOpens 0 1) u Du ∧
      TauCeti.WeaklyHarmonicOn volume (ballOpens 0 1) u ∧
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        ‖fderivMatrix (fderiv ℝ v x) - fderivMatrix (Du x)‖ ^ 2 ≤
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
            ‖fderivMatrix (fderiv ℝ v x) - (fderivMatrix (fderiv ℝ v x)).cofactor‖ ^ 2 := by
  let B₁ : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ballOpens 0 1
  have hB₁_coe : (B₁ : Set (EuclideanSpace ℝ (Fin (m + 1)))) = Metric.ball 0 1 := coe_ballOpens _ _
  have hbdd : IsBounded (B₁ : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
    rw [hB₁_coe]; exact Metric.isBounded_ball
  have hv_B₁ : LipschitzOnWith K v (B₁ : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by rwa [hB₁_coe]
  have hv_w12 : MemVectorW12 B₁ v (fderiv ℝ v) := memVectorW12_of_lipschitzOnWith hbdd hv_B₁
  obtain ⟨g, _, hg_grad⟩ := exists_w1p_coords_of_memVectorW12 hv_w12
  obtain ⟨hcoeff, hcoer⟩ := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (Omega := B₁) hbdd
  have hsol (i : Fin (m + 1)) :
      ∃ ui : TauCeti.W1p volume B₁ 2,
        ui - g i ∈ TauCeti.w1p0Submodule volume B₁ 2 ∧
        ∀ φ : TauCeti.W1p0 volume B₁ 2,
          TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 ui (φ : TauCeti.W1p volume B₁ 2) = 0 := by
    obtain ⟨ui, hui, -⟩ :=
      TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq hcoeff hcoer (g i) 0
    exact ⟨ui, hui.1, fun φ ↦ by simpa using hui.2 φ⟩
  choose u_coord hu_sub hu_harm using hsol
  let w_coord : Fin (m + 1) → TauCeti.W1p0 volume B₁ 2 := fun i ↦
    ⟨g i - u_coord i, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 (by
      have hneg : -(u_coord i - g i) ∈ TauCeti.w1p0Submodule volume B₁ 2 :=
        (TauCeti.w1p0Submodule volume B₁ 2).neg_mem (hu_sub i)
      simpa only [neg_sub] using hneg)⟩
  let u : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun x ↦ WithLp.toLp 2 fun i ↦ TauCeti.W1p.value (u_coord i) x
  let Du : EuclideanSpace ℝ (Fin (m + 1)) →
      (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :=
    fun x ↦ fderivMatrixCLE.symm (Matrix.of fun i j ↦ TauCeti.W1p.gradient (u_coord i) x j)
  have hu_w12 : MemVectorW12 B₁ u Du := memVectorW12_of_w1p_coords u_coord
  have hu_weak_harm : TauCeti.WeaklyHarmonicOn volume B₁ u :=
    weaklyHarmonicOn_of_w1p_energyFormH1_eq_zero u_coord hu_harm
  let Dw_mat : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun x ↦ Matrix.of fun i j ↦ TauCeti.W1p.gradient (w_coord i : TauCeti.W1p volume B₁ 2) x j
  have hDw_ae :
      ∀ᵐ x ∂volume.restrict (B₁ : Set _),
        Dw_mat x = fderivMatrix (fderiv ℝ v x) - fderivMatrix (Du x) := by
    have hgrad_sub (i : Fin (m + 1)) :
        TauCeti.W1p.gradient (w_coord i : TauCeti.W1p volume B₁ 2) =ᵐ[volume.restrict (B₁ : Set _)]
          fun x ↦ TauCeti.W1p.gradient (g i) x - TauCeti.W1p.gradient (u_coord i) x := by
      have h1 : TauCeti.W1p.gradient (w_coord i : TauCeti.W1p volume B₁ 2) =
          TauCeti.W1p.gradient (g i) - TauCeti.W1p.gradient (u_coord i) := by
        change TauCeti.W1p.gradient (g i - u_coord i) = _
        exact w1p_gradient_sub (g i) (u_coord i)
      rw [h1]; exact Lp.coeFn_sub _ _
    filter_upwards [ae_all_iff.mpr hgrad_sub, ae_all_iff.mpr hg_grad] with x hsub hg'
    ext i j
    have hDu_mat : fderivMatrix (Du x) =
        Matrix.of fun r c ↦ TauCeti.W1p.gradient (u_coord r) x c := by
      change fderivMatrix (fderivMatrixCLE.symm _) = _
      rw [← fderivMatrixCLE_apply, fderivMatrixCLE.apply_symm_apply]
    simp only [Dw_mat, Matrix.of_apply, Matrix.sub_apply, hDu_mat, hsub i, PiLp.sub_apply, hg' i j]
  have hDw_lp : MemLp Dw_mat 2 (volume.restrict (B₁ : Set _)) :=
    (hv_w12.memLp_fderivMatrix.sub hu_w12.memLp_fderivMatrix).ae_eq (hDw_ae.mono fun _ h ↦ h.symm)
  have hcof_lp := memLp_cofactor_sub_of_lipschitz hbdd hv_B₁
  have hrow_int (i : Fin (m + 1)) :
      Integrable (fun x ↦ ∑ j : Fin (m + 1), (Dw_mat x i j) ^ 2)
        (volume.restrict (B₁ : Set _)) := by
    refine ((Lp.memLp (TauCeti.W1p.gradient
      (w_coord i : TauCeti.W1p volume B₁ 2))).norm.integrable_sq).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Dw_mat, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
  have hrow_rhs_int (i : Fin (m + 1)) :
      Integrable (fun x ↦ ∑ j : Fin (m + 1),
        (fderivMatrix (fderiv ℝ v x) i j - (fderivMatrix (fderiv ℝ v x)).cofactor i j) *
          Dw_mat x i j) (volume.restrict (B₁ : Set _)) := by
    exact (integrable_sum_row_mul hcof_lp ((matrixRowCLM i).comp_memLp' hDw_lp) i).congr
      (Filter.Eventually.of_forall fun x ↦ Finset.sum_congr rfl fun j _ ↦ rfl)
  have heq_inner : ∫ x in (B₁ : Set _), ‖Dw_mat x‖ ^ 2 =
      ∫ x in (B₁ : Set _),
        ⟪fderivMatrix (fderiv ℝ v x) - (fderivMatrix (fderiv ℝ v x)).cofactor, Dw_mat x⟫_ℝ := by
    calc ∫ x in (B₁ : Set _), ‖Dw_mat x‖ ^ 2
        = ∫ x in (B₁ : Set _), ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (Dw_mat x i j) ^ 2 :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ frobenius_norm_sq_eq_sum_sq _)
      _ = ∑ i : Fin (m + 1), ∫ x in (B₁ : Set _), ∑ j : Fin (m + 1), (Dw_mat x i j) ^ 2 :=
          integral_finsetSum Finset.univ fun i _ ↦ hrow_int i
      _ = ∑ i : Fin (m + 1), ∫ x in (B₁ : Set _), ∑ j : Fin (m + 1),
            (fderivMatrix (fderiv ℝ v x) i j - (fderivMatrix (fderiv ℝ v x)).cofactor i j) *
              Dw_mat x i j :=
          Finset.sum_congr rfl fun i _ ↦
            lipschitz_piola_row_identity hbdd hv_B₁ (g i) (u_coord i) (w_coord i) i rfl
              (hg_grad i) (hu_harm i (w_coord i))
      _ = ∫ x in (B₁ : Set _), ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            (fderivMatrix (fderiv ℝ v x) i j - (fderivMatrix (fderiv ℝ v x)).cofactor i j) *
              Dw_mat x i j :=
          (integral_finsetSum Finset.univ fun i _ ↦ hrow_rhs_int i).symm
      _ = ∫ x in (B₁ : Set _),
            ⟪fderivMatrix (fderiv ℝ v x) - (fderivMatrix (fderiv ℝ v x)).cofactor, Dw_mat x⟫_ℝ :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
            dsimp only; rw [Matrix.frobenius_real_inner_eq_sum_mul]; rfl)
  have hDw_le : ∫ x in (B₁ : Set _), ‖Dw_mat x‖ ^ 2 ≤
      ∫ x in (B₁ : Set _),
        ‖fderivMatrix (fderiv ℝ v x) - (fderivMatrix (fderiv ℝ v x)).cofactor‖ ^ 2 :=
    integral_norm_sq_le_of_eq_inner hcof_lp hDw_lp heq_inner
  refine ⟨u, Du, hu_w12, hu_weak_harm, ?_⟩
  have hcongr : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ‖fderivMatrix (fderiv ℝ v x) - fderivMatrix (Du x)‖ ^ 2 =
      ∫ x in (B₁ : Set _), ‖Dw_mat x‖ ^ 2 := by
    rw [hB₁_coe]
    exact integral_congr_ae (by rw [← hB₁_coe]; exact hDw_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  simpa only [hB₁_coe, hcongr] using hDw_le

/-- **Interior $L^2$ geometric rigidity for Lipschitz maps on the unit ball**: for every dimension
`n ≥ 2` and Lipschitz constant `K : ℝ≥0`, there exists `C > 0` depending only on `n` and `K` such
that every `K`-Lipschitz map `v` on `B(0, 1)` admits a rotation `R ∈ SO(n)` satisfying
`∫_{B(0, 1/8)} ‖Dv - R‖² ≤ C * ∫_{B(0, 1)} dist(Dv, SO(n))²`. -/
theorem exists_lipschitz_interior_rigidity_unitBall {n : ℕ} (hn : 2 ≤ n) (K : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        LipschitzOnWith K v (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
        ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8),
            ‖fderivMatrix (fderiv ℝ v x) - R‖ ^ 2 ≤
              C * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
                (fderivMatrix (fderiv ℝ v x)).distSpecialOrthogonal ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨C_cof, hCcof_pos, hCcof⟩ := exists_norm_sub_cofactor_le_distSpecialOrthogonal (m + 1)
    (M := √(((m + 1 : ℕ) : ℝ)) * (K : ℝ)) (by positivity)
  obtain ⟨C_har, hChar_pos, hChar⟩ :=
    exists_harmonic_interior_rigidity_unitBall (n := m + 1) (by omega)
  refine ⟨2 * C_cof ^ 2 + 2 * C_har * (2 + 2 * C_cof ^ 2), by positivity, fun v hv ↦ ?_⟩
  let B₁ : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ballOpens 0 1
  have hB₁_coe : (B₁ : Set (EuclideanSpace ℝ (Fin (m + 1)))) = Metric.ball 0 1 := coe_ballOpens _ _
  have hbdd : IsBounded (B₁ : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
    rw [hB₁_coe]; exact Metric.isBounded_ball
  have hv_B₁ : LipschitzOnWith K v (B₁ : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by rwa [hB₁_coe]
  have hv_w12 : MemVectorW12 B₁ v (fderiv ℝ v) := memVectorW12_of_lipschitzOnWith hbdd hv_B₁
  obtain ⟨u, Du, hu_w12, hu_harm, hDw_le⟩ := lipschitz_harmonic_decomposition hv
  have hdiff_int : IntegrableOn (fun x ↦ ‖fderivMatrix (fderiv ℝ v x) - fderivMatrix (Du x)‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) volume := by
    rw [← hB₁_coe]
    exact (hv_w12.memLp_fderivMatrix.sub hu_w12.memLp_fderivMatrix).norm.integrable_sq
  have hEv_int : IntegrableOn (fun x ↦ (fderivMatrix (fderiv ℝ v x)).distSpecialOrthogonal ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) volume := by
    rw [← hB₁_coe]; exact hv_w12.integrableOn_distSpecialOrthogonal_sq hbdd
  have hEu_int : IntegrableOn (fun x ↦ (fderivMatrix (Du x)).distSpecialOrthogonal ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) volume := by
    rw [← hB₁_coe]; exact hu_w12.integrableOn_distSpecialOrthogonal_sq hbdd
  set E_v : ℝ := ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
    (fderivMatrix (fderiv ℝ v x)).distSpecialOrthogonal ^ 2
  have hDw_bound : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ‖fderivMatrix (fderiv ℝ v x) - fderivMatrix (Du x)‖ ^ 2 ≤ C_cof ^ 2 * E_v := by
    have hcof_int : IntegrableOn
        (fun x ↦ ‖fderivMatrix (fderiv ℝ v x) - (fderivMatrix (fderiv ℝ v x)).cofactor‖ ^ 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) volume := by
      rw [← hB₁_coe]; exact (memLp_cofactor_sub_of_lipschitz hbdd hv_B₁).norm.integrable_sq
    refine hDw_le.trans ?_
    rw [← integral_const_mul]
    refine integral_mono_ae hcof_int (hEv_int.const_mul (C_cof ^ 2)) ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hDv : ‖fderivMatrix (fderiv ℝ v x)‖ ≤ √(((m + 1 : ℕ) : ℝ)) * (K : ℝ) :=
      (norm_fderivMatrix_le _).trans (mul_le_mul_of_nonneg_left
        (norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds hx) hv) (Real.sqrt_nonneg _))
    have h1 := hCcof (fderivMatrix (fderiv ℝ v x)) hDv
    calc ‖fderivMatrix (fderiv ℝ v x) - (fderivMatrix (fderiv ℝ v x)).cofactor‖ ^ 2
        ≤ (C_cof * (fderivMatrix (fderiv ℝ v x)).distSpecialOrthogonal) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = C_cof ^ 2 * (fderivMatrix (fderiv ℝ v x)).distSpecialOrthogonal ^ 2 := by ring
  have hEu_le : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      (fderivMatrix (Du x)).distSpecialOrthogonal ^ 2 ≤ (2 + 2 * C_cof ^ 2) * E_v := by
    have hmono := integral_mono hEu_int ((hEv_int.const_mul 2).add (hdiff_int.const_mul 2))
      fun x ↦ by
        dsimp only [Pi.add_apply]
        rw [norm_sub_rev (fderivMatrix (fderiv ℝ v x)) (fderivMatrix (Du x))]
        exact dist_sq_le_two_add_two_sub (fderivMatrix (Du x)) (fderivMatrix (fderiv ℝ v x))
    simp only [Pi.add_apply] at hmono
    rw [integral_add (hEv_int.const_mul 2) (hdiff_int.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    linarith
  obtain ⟨R, hR, hR_har⟩ := hChar u Du hu_w12 hu_harm
  refine ⟨R, hR, ?_⟩
  have hsub8 : Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := Metric.ball_subset_ball (by norm_num)
  have hvR_int1 : IntegrableOn (fun x ↦ ‖fderivMatrix (fderiv ℝ v x) - R‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) volume := by
    rw [← hB₁_coe]; exact hv_w12.integrableOn_norm_sub_sq hbdd R
  have huR_int1 : IntegrableOn (fun x ↦ ‖fderivMatrix (Du x) - R‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) volume := by
    rw [← hB₁_coe]; exact hu_w12.integrableOn_norm_sub_sq hbdd R
  have hmonoR := integral_mono (hvR_int1.mono_set hsub8)
    (((huR_int1.mono_set hsub8).const_mul 2).add ((hdiff_int.mono_set hsub8).const_mul 2))
    fun x ↦ norm_sub_sq_le_two_add_two (fderivMatrix (fderiv ℝ v x)) (fderivMatrix (Du x)) R
  simp only [Pi.add_apply] at hmonoR
  rw [integral_add ((huR_int1.mono_set hsub8).const_mul 2) ((hdiff_int.mono_set hsub8).const_mul 2),
    integral_const_mul, integral_const_mul] at hmonoR
  have hdiff8_le : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8),
      ‖fderivMatrix (fderiv ℝ v x) - fderivMatrix (Du x)‖ ^ 2 ≤ C_cof ^ 2 * E_v :=
    (setIntegral_mono_set hdiff_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub8, measure_empty]))).trans
      hDw_bound
  have hhar_bound : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8),
      ‖fderivMatrix (Du x) - R‖ ^ 2 ≤ C_har * ((2 + 2 * C_cof ^ 2) * E_v) :=
    hR_har.trans (mul_le_mul_of_nonneg_left hEu_le hChar_pos.le)
  calc ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8),
        ‖fderivMatrix (fderiv ℝ v x) - R‖ ^ 2
      ≤ 2 * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8),
          ‖fderivMatrix (Du x) - R‖ ^ 2) +
        2 * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8),
          ‖fderivMatrix (fderiv ℝ v x) - fderivMatrix (Du x)‖ ^ 2) := hmonoR
    _ ≤ 2 * (C_har * ((2 + 2 * C_cof ^ 2) * E_v)) + 2 * (C_cof ^ 2 * E_v) := by
        linarith
    _ = (2 * C_cof ^ 2 + 2 * C_har * (2 + 2 * C_cof ^ 2)) * E_v := by ring

end LipschitzRigidity

end PaperLib.GeometricRigidity
