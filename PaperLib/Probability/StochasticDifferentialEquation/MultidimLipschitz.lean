module

public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoMoment

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Multivariate Globally Lipschitz Itô SDEs: Synchronous Coupling and Picard Well-Posedness

Global strong well-posedness and $L^2$ synchronous coupling stability for multivariate nonlinear
Itô stochastic differential equations driven by continuous filtered pre-Brownian motions
$W = (W^{(1)}, \dots, W^{(m)})$ on a raw filtered probability space
$(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, P)$:
$$dX_t = b(X_t)\,dt + \sum_{j=1}^m \sigma_j(X_t)\,dW^{(j)}_t, \qquad X_0 = \xi_0,$$
for globally Lipschitz $b : \mathbb{R}^d \to \mathbb{R}^d$ and
$\sigma_1, \dots, \sigma_m : \mathbb{R}^d \to \mathbb{R}^d$.

## Main declarations

- Matrix columns & Frobenius bridge: `ProbabilityTheory.matrixColVec` (`_def`, `_apply`, `_zero`,
  `_add`, `_sub`, `_smul`), `sum_norm_matrixColVec_sq`,
  `frobenius_norm_sq_eq_sum_norm_matrixColVec_sq`,
  `frobenius_norm_sub_sq_eq_sum_norm_matrixColVec_sub_sq`,
  `sum_norm_matrixColVec_sub_sq_le_of_frobenius_lip`.
- Vector multi-Brownian Itô norm-squared identity & derivatives:
  `ProbabilityTheory.IsVectorMultiItoProcess.integral_norm_sq_sub_eq`,
  `continuous_integral_norm_sq`, `hasDerivWithinAt_integral_norm_sq`,
  `hasDerivAt_integral_norm_sq`, `hasDerivAt_integral_norm_sq_nnreal`.
- Multivariate Itô SDE solutions & synchronous coupling:
  `ProbabilityTheory.IsMultidimItoSDESolution` (`_def`, `_iff`), projections
  (`isVectorMultiItoProcess`, `stronglyMeasurable_init`, `memLp_init`, `isStronglyPredictable`,
  `ae_continuous`, `memLp`, `zero_ae_eq`, `brownianIntegrable_drift`, `brownianIntegrable_diff`,
  `isVectorMultiItoProcess_sub_init`), and stability/uniqueness
  (`integral_norm_sq_sub_le_of_monotone`, `integral_norm_sq_sub_le_exp`, `indist_of_monotone`,
  `indist_of_ae_eq_init`).
- Picard iteration, global well-posedness, & witnesses: `ProbabilityTheory.multidimLipschitzSDEStep`
  (`_def`, `_apply`), `multidimLipschitzSDEIter` (`_zero`, `_succ`), `multidimLipschitzSDE`
  (`_def`, `_apply`), `isVectorMultiItoProcess_multidimLipschitzSDE*`,
  `isMultidimItoSDESolution_multidimLipschitzSDE*`,
  `tendsto_integral_sq_sSup_norm_multidimLipschitzSDEIter_sub`, `exists_isMultidimItoSDESolution`,
  `exists_multidimItoSDESolution_contraction_fin_two`,
  `exists_not_integral_norm_sq_sub_eq_without_crossOrthogonal`.

## References

* Ruilin Li, Molei Tao, Santosh S. Vempala, Andre Wibisono, *The Mirror Langevin Algorithm
  Converges with Vanishing Bias*, arXiv:2109.12077 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Matrix Column Extraction and Hilbert–Schmidt / Frobenius Bridge -/

section FrobeniusBridge

open scoped Matrix.Norms.Frobenius

/-- The `j`-th column of a real `d × m` matrix `A`, viewed as a vector in
`EuclideanSpace ℝ (Fin d)`. -/
def matrixColVec {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (j : Fin m) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ A i j

/-- Definitional unfolding of `ProbabilityTheory.matrixColVec`. -/
theorem matrixColVec_def {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (j : Fin m) :
    matrixColVec A j = WithLp.toLp 2 fun i ↦ A i j := rfl

/-- Coordinate evaluation of `ProbabilityTheory.matrixColVec`. -/
@[simp, grind =] theorem matrixColVec_apply {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (j : Fin m) (i : Fin d) : (matrixColVec A j).ofLp i = A i j := rfl

/-- Columns of the zero matrix vanish. -/
@[simp] theorem matrixColVec_zero (d m : ℕ) (j : Fin m) :
    matrixColVec (0 : Matrix (Fin d) (Fin m) ℝ) j = 0 := by ext i; rfl

/-- Column extraction commutes with matrix addition. -/
@[simp] theorem matrixColVec_add {d m : ℕ} (A B : Matrix (Fin d) (Fin m) ℝ) (j : Fin m) :
    matrixColVec (A + B) j = matrixColVec A j + matrixColVec B j := by ext i; rfl

/-- Column extraction commutes with matrix subtraction. -/
@[simp] theorem matrixColVec_sub {d m : ℕ} (A B : Matrix (Fin d) (Fin m) ℝ) (j : Fin m) :
    matrixColVec (A - B) j = matrixColVec A j - matrixColVec B j := by ext i; rfl

/-- Column extraction commutes with scalar multiplication. -/
@[simp] theorem matrixColVec_smul {d m : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin m) ℝ) (j : Fin m) :
    matrixColVec (c • A) j = c • matrixColVec A j := by ext i; rfl

/-- The sum of squared Euclidean norms of the `m` columns of `A` equals `∑ i, ∑ j, (A i j) ^ 2`. -/
theorem sum_norm_matrixColVec_sq {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    ∑ j : Fin m, ‖matrixColVec A j‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin m, (A i j) ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, matrixColVec_apply]
  exact Finset.sum_comm

/-- Under `Matrix.Norms.Frobenius`, the squared Frobenius norm of a real `d × m` matrix equals
the sum of squared Euclidean norms of its `m` columns. -/
theorem frobenius_norm_sq_eq_sum_norm_matrixColVec_sq {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    ‖A‖ ^ 2 = ∑ j : Fin m, ‖matrixColVec A j‖ ^ 2 := by
  have h0 : 0 ≤ ∑ i : Fin d, ∑ j : Fin m, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num [Real.rpow_one, Real.rpow_two, sum_norm_matrixColVec_sq, Real.norm_eq_abs, sq_abs]

/-- Under `Matrix.Norms.Frobenius`, the squared Frobenius distance between two matrices equals
the sum of squared Euclidean distances between their columns. -/
theorem frobenius_norm_sub_sq_eq_sum_norm_matrixColVec_sub_sq {d m : ℕ}
    (A B : Matrix (Fin d) (Fin m) ℝ) :
    ‖A - B‖ ^ 2 = ∑ j : Fin m, ‖matrixColVec A j - matrixColVec B j‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_norm_matrixColVec_sq]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [matrixColVec_sub]

/-- A matrix-valued dispersion map `σ : ℝ^d → ℝ^{d × m}` that is `L_σ`-Lipschitz in the Frobenius
norm satisfies `∑ j, ‖matrixColVec (σ x) j - matrixColVec (σ y) j‖ ^ 2 ≤ L_σ ^ 2 * ‖x - y‖ ^ 2`. -/
theorem sum_norm_matrixColVec_sub_sq_le_of_frobenius_lip {d m : ℕ}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ} {L_σ : ℝ}
    (hσ : ∀ x y, ‖σ x - σ y‖ ≤ L_σ * ‖x - y‖) (x y : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin m, ‖matrixColVec (σ x) j - matrixColVec (σ y) j‖ ^ 2 ≤ L_σ ^ 2 * ‖x - y‖ ^ 2 := by
  rw [← frobenius_norm_sub_sq_eq_sum_norm_matrixColVec_sub_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hσ x y) 2).trans_eq (mul_pow L_σ ‖x - y‖ 2)

end FrobeniusBridge

/-! ### 2. Vector Multi-Brownian Itô Norm-Squared Identity and Derivative -/

section VectorItoNormSq

private lemma integrable_inner_euclidean {Ω n : Type*} [Fintype n] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → EuclideanSpace ℝ n} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P := by
  rw [show (fun ω ↦ ⟪f ω, g ω⟫_ℝ) = fun ω ↦ ∑ i : n, (g ω).ofLp i * (f ω).ofLp i by
    ext ω; rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    ((memLp_two_euclidean_iff.mp hg) i).integrable_mul ((memLp_two_euclidean_iff.mp hf) i)

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral {f : ℝ≥0 → ℝ} (T : ℝ≥0) :
    ∫ s in Set.Ioc 0 T, f s ∂nnvolume = ∫ r in (0 : ℝ)..(T : ℝ), f r.toNNReal := by
  rw [intervalIntegral.integral_of_le T.coe_nonneg, ← show ((↑) : ℝ≥0 → ℝ) ⁻¹'
      Set.Ioc (0 : ℝ) (T : ℝ) = Set.Ioc 0 T by ext s; simp [Set.mem_Ioc],
    show (fun s : ℝ≥0 ↦ f s) = fun s : ℝ≥0 ↦ f (s : ℝ).toNNReal by ext s; simp,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map
      (fun r : ℝ ↦ f r.toNNReal) (Set.Ioc 0 (T : ℝ)), map_coe_nnvolume,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (T : ℝ)) ↦ hr.1.le]

private lemma vector_ito_inner_sq_integrand_props
    {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b) (T : ℝ≥0) :
    let g (s : ℝ≥0) : ℝ := 2 * ∫ ω, ⟪X s ω, a s ω⟫_ℝ ∂P + ∑ j : ι, ∫ ω, ‖b j s ω‖ ^ 2 ∂P
    (∀ᵐ s ∂(timeMeasure T),
      (∫ ω, (2 * ⟪X s ω, a s ω⟫_ℝ + ∑ j : ι, ‖b j s ω‖ ^ 2) ∂P) = g s) ∧
      IntegrableOn g (Set.Ioc 0 T) nnvolume := by
  intro g
  have ha_mem := ((forall_brownianIntegrable_ofLp_iff.mp
    fun i ↦ (hX i).brownianIntegrable_drift).2 T).ae_memLp_prod_right
  have hb_mem (j : ι) := ((forall_brownianIntegrable_ofLp_iff.mp
    fun i ↦ (hX i).brownianIntegrable_diff j).2 T).ae_memLp_prod_right
  have hcongr : ∀ᵐ s ∂(timeMeasure T),
      (∫ ω, (2 * ⟪X s ω, a s ω⟫_ℝ + ∑ j : ι, ‖b j s ω‖ ^ 2) ∂P) = g s := by
    filter_upwards [ha_mem, ae_all_iff.mpr hb_mem] with s has hbs
    have has' : MemLp (a s) 2 P := has
    have hbs' (j : ι) : MemLp (b j s) 2 P := hbs j
    have hb_int (j : ι) :=
      (memLp_two_iff_integrable_sq_norm (hbs' j).aestronglyMeasurable).mp (hbs' j)
    dsimp only [g]
    rw [integral_add ((integrable_inner_euclidean (hX.memLp s) has').const_mul 2)
        (integrable_finsetSum Finset.univ fun j _ ↦ hb_int j),
      integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hb_int j]
  refine ⟨hcongr, ?_⟩
  rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
  refine (integrable_finsetSum Finset.univ fun i _ ↦
    ((hX i).integrable_ibp_integrand hW_cont (hX i) T).integral_prod_left).congr ?_
  filter_upwards [ha_mem, ae_all_iff.mpr hb_mem, hcongr] with s has hbs hcs
  have has' : MemLp (a s) 2 P := has
  have hbs' (j : ι) : MemLp (b j s) 2 P := hbs j
  have hX_i (i : n) : MemLp (fun ω ↦ (X s ω).ofLp i) 2 P :=
    (memLp_two_euclidean_iff.mp (hX.memLp s)) i
  have ha_i (i : n) : MemLp (fun ω ↦ (a s ω).ofLp i) 2 P := (memLp_two_euclidean_iff.mp has') i
  have hb_ji (j : ι) (i : n) : MemLp (fun ω ↦ (b j s ω).ofLp i) 2 P :=
    (memLp_two_euclidean_iff.mp (hbs' j)) i
  rw [← hcs, ← integral_finsetSum Finset.univ
      (f := fun i ω ↦ (X s ω).ofLp i * (a s ω).ofLp i + (X s ω).ofLp i * (a s ω).ofLp i +
        ∑ j : ι, (b j s ω).ofLp i * (b j s ω).ofLp i)
      (fun i _ ↦ (((hX_i i).integrable_mul (ha_i i)).add ((hX_i i).integrable_mul (ha_i i))).add
        (integrable_finsetSum Finset.univ fun j _ ↦ (hb_ji j i).integrable_mul (hb_ji j i)))]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  have hinner : ⟪X s ω, a s ω⟫_ℝ = ∑ i : n, (X s ω).ofLp i * (a s ω).ofLp i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hb_sq : (∑ j : ι, ‖b j s ω‖ ^ 2) =
      ∑ i : n, ∑ j : ι, (b j s ω).ofLp i * (b j s ω).ofLp i := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  simp only [Finset.sum_add_distrib]; rw [hinner, hb_sq]; ring

section NormSqResults

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
  {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
  (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b)
  (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))

include hX hW_cont

/-- **Vector multi-Brownian Itô norm-squared expectation formula**: for any $L^2$ vector
multi-Brownian Itô process $X$ driven by pairwise cross-orthogonal continuous filtered
Brownian motions,
$$\mathbb{E}[\|X_T\|^2] - \mathbb{E}[\|X_0\|^2]
  = \int_0^T \biggl(2\,\mathbb{E}[\langle X_s, a_s\rangle]
    + \sum_{j \in \iota} \mathbb{E}\bigl[\|b^{(j)}_s\|^2\bigr]\biggr)\,ds.$$ -/
theorem IsVectorMultiItoProcess.integral_norm_sq_sub_eq
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW) (T : ℝ≥0) :
    (∫ ω, ‖X T ω‖ ^ 2 ∂P) - (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) =
      ∫ s in Set.Ioc 0 T,
        (2 * ∫ ω, ⟪X s ω, a s ω⟫_ℝ ∂P + ∑ j : ι, ∫ ω, ‖b j s ω‖ ^ 2 ∂P) ∂nnvolume := by
  classical
  have hquad := IsVectorMultiItoProcess.integral_quadForm_const_sub_eq hW_cont hW_orth hX
    (Matrix.isSymm_one (n := n) (α := ℝ)) T
  have hinner (u v : EuclideanSpace ℝ n) :
      u.ofLp ⬝ᵥ ((1 : Matrix n n ℝ) *ᵥ v.ofLp) = ⟪u, v⟫_ℝ := by
    rw [Matrix.one_mulVec, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simp_rw [hinner, real_inner_self_eq_norm_sq] at hquad
  rw [hquad]
  simpa only [timeMeasure_eq_nnvolume_restrict] using
    integral_congr_ae (vector_ito_inner_sq_integrand_props hW_cont hX T).1

/-- Continuity of the mean-square curve $r \mapsto \mathbb{E}[\|X_{r_+}\|^2]$ on $\mathbb{R}$ for
any $L^2$ vector multi-Brownian Itô process. -/
theorem IsVectorMultiItoProcess.continuous_integral_norm_sq :
    Continuous (fun r : ℝ ↦ ∫ ω, ‖X r.toNNReal ω‖ ^ 2 ∂P) := by
  refine continuous_iff_continuousAt.mpr fun r ↦ ?_
  obtain ⟨K, hK⟩ := exists_nat_gt r
  refine ((show Set.Iic (0 : ℝ) ∪ Set.Icc 0 (K : ℝ) = Set.Iic (K : ℝ) by
      ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun h ↦ h.elim (fun hx ↦ hx.trans (Nat.cast_nonneg K)) And.right,
        fun hx ↦ (le_or_gt x 0).imp id fun (hpos : 0 < x) ↦ ⟨hpos.le, hx⟩⟩) ▸
    ((continuousOn_const (c := ∫ ω, ‖X 0 ω‖ ^ 2 ∂P)).congr fun u hu ↦ by
      rw [Real.toNNReal_of_nonpos hu]).union_of_isClosed ?_ isClosed_Iic
    isClosed_Icc).continuousAt (Iic_mem_nhds hK)
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_of_dominated (bound := fun ω ↦ (sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 K)) ^ 2)
    (fun u ↦ ((memLp_two_iff_integrable_sq_norm
      (hX.memLp u.val.toNNReal).aestronglyMeasurable).mp
        (hX.memLp u.val.toNNReal)).aestronglyMeasurable)
    (fun u ↦ hX.ae_continuous.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_csSup ((isCompact_Icc (a := (0 : ℝ≥0))
        (b := K)).image hω.norm).bddAbove ⟨u.val.toNNReal, ⟨zero_le, by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ u.property.1]; exact u.property.2⟩, rfl⟩) 2)
    (hX.memLp_sSup_norm_Icc hW_cont (K : ℝ≥0)).integrable_sq
    (hX.ae_continuous.mono fun _ hω ↦
      ((hω.comp (continuous_real_toNNReal.comp continuous_subtypeVal)).norm).pow 2)

section HasDeriv

variable (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
  (ha_cont : ContinuousOn (fun r : ℝ ↦ ∫ ω, ⟪X r.toNNReal ω, a r.toNNReal ω⟫_ℝ ∂P) (Set.Ici 0))
  (hb_cont : ContinuousOn (fun r : ℝ ↦ ∑ j : ι, ∫ ω, ‖b j r.toNNReal ω‖ ^ 2 ∂P) (Set.Ici 0))
include hW_orth ha_cont hb_cont

/-- **Right-derivative of the mean-square curve on $[0, \infty)$**: when the drift inner-product
and squared-dispersion expectations are continuous on $[0, \infty)$,
$u \mapsto \mathbb{E}[\|X_{u_+}\|^2]$ is right-differentiable within $[0, \infty)$ at every
$r \ge 0$. -/
theorem IsVectorMultiItoProcess.hasDerivWithinAt_integral_norm_sq {r : ℝ} (hr : 0 ≤ r) :
    HasDerivWithinAt (fun u : ℝ ↦ ∫ ω, ‖X u.toNNReal ω‖ ^ 2 ∂P)
      (2 * ∫ ω, ⟪X r.toNNReal ω, a r.toNNReal ω⟫_ℝ ∂P + ∑ j : ι, ∫ ω, ‖b j r.toNNReal ω‖ ^ 2 ∂P)
      (Set.Ici 0) r := by
  let g (u : ℝ) : ℝ :=
    2 * ∫ ω, ⟪X u.toNNReal ω, a u.toNNReal ω⟫_ℝ ∂P + ∑ j : ι, ∫ ω, ‖b j u.toNNReal ω‖ ^ 2 ∂P
  have hg_cont : Continuous g := by
    rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact ((continuousOn_const
      (c := 2 * ∫ ω, ⟪X 0 ω, a 0 ω⟫_ℝ ∂P + ∑ j : ι, ∫ ω, ‖b j 0 ω‖ ^ 2 ∂P)).congr fun u hu ↦ by
        simp [g, Real.toNNReal_of_nonpos hu]).union_of_isClosed ((ha_cont.const_mul 2).add hb_cont)
      isClosed_Iic isClosed_Ici
  have hF_eq : Set.EqOn (fun u ↦ ∫ ω, ‖X₀ ω‖ ^ 2 ∂P + ∫ x in (0 : ℝ)..u, g x)
      (fun u : ℝ ↦ ∫ ω, ‖X u.toNNReal ω‖ ^ 2 ∂P) (Set.Ici 0) := fun u hu ↦ by
    linarith [hX.integral_norm_sq_sub_eq hW_cont hW_orth u.toNNReal,
      (setIntegral_Ioc_nnvolume_eq_intervalIntegral (f := fun s : ℝ≥0 ↦
        2 * ∫ ω, ⟪X s ω, a s ω⟫_ℝ ∂P + ∑ j : ι, ∫ ω, ‖b j s ω‖ ^ 2 ∂P) u.toNNReal).trans
        (by rw [Real.coe_toNNReal u hu])]
  exact ((intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 r)
    (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).const_add
      (∫ ω, ‖X₀ ω‖ ^ 2 ∂P)).hasDerivWithinAt.congr hF_eq.symm (hF_eq hr).symm

/-- **Two-sided derivative of the mean-square curve on $(0, \infty)$** at every $r > 0$. -/
theorem IsVectorMultiItoProcess.hasDerivAt_integral_norm_sq {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun u : ℝ ↦ ∫ ω, ‖X u.toNNReal ω‖ ^ 2 ∂P)
      (2 * ∫ ω, ⟪X r.toNNReal ω, a r.toNNReal ω⟫_ℝ ∂P + ∑ j : ι, ∫ ω, ‖b j r.toNNReal ω‖ ^ 2 ∂P)
      r :=
  (hX.hasDerivWithinAt_integral_norm_sq hW_cont hW_orth ha_cont hb_cont hr.le).hasDerivAt
    (Ici_mem_nhds hr)

/-- Specialization of `IsVectorMultiItoProcess.hasDerivAt_integral_norm_sq` to a positive
nonnegative-real time `t : ℝ≥0` (`0 < t`). -/
theorem IsVectorMultiItoProcess.hasDerivAt_integral_norm_sq_nnreal {t : ℝ≥0} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ ∫ ω, ‖X u.toNNReal ω‖ ^ 2 ∂P)
      (2 * ∫ ω, ⟪X t ω, a t ω⟫_ℝ ∂P + ∑ j : ι, ∫ ω, ‖b j t ω‖ ^ 2 ∂P) (t : ℝ) := by
  simpa only [Real.toNNReal_coe] using
    hX.hasDerivAt_integral_norm_sq hW_cont hW_orth ha_cont hb_cont (NNReal.coe_pos.mpr ht)

end HasDeriv
end NormSqResults
end VectorItoNormSq

/-! ### 3. Multivariate Itô SDE Solutions and Synchronous Coupling Stability -/

section MultidimSDESolution

variable {Ω : Type*} {d m : ℕ} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
  {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X₀ : Ω → EuclideanSpace ℝ (Fin d)}

/-- `IsMultidimItoSDESolution ℱ W P hW b σ X X₀` states that
`X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)` is a strong $L^2$ solution of
$dX_t = b(X_t)\,dt + \sum_{j=1}^m \sigma_j(X_t)\,dW^{(j)}_t$, $X_0 = X_0$. -/
def IsMultidimItoSDESolution (ℱ : Filtration ℝ≥0 mΩ) (W : Fin m → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (X₀ : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsVectorMultiItoProcess ℱ W P hW X X₀ (fun s ω ↦ b (X s ω)) (fun j s ω ↦ σ j (X s ω))

/-- Definitional unfolding of `ProbabilityTheory.IsMultidimItoSDESolution`. -/
theorem isMultidimItoSDESolution_def (ℱ : Filtration ℝ≥0 mΩ) (W : Fin m → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (X₀ : Ω → EuclideanSpace ℝ (Fin d)) :
    IsMultidimItoSDESolution ℱ W P hW b σ X X₀ =
      IsVectorMultiItoProcess ℱ W P hW X X₀
        (fun s ω ↦ b (X s ω)) (fun j s ω ↦ σ j (X s ω)) := rfl

/-- Characterization of `ProbabilityTheory.IsMultidimItoSDESolution`. -/
@[simp, grind =] theorem isMultidimItoSDESolution_iff :
    IsMultidimItoSDESolution ℱ W P hW b σ X X₀ ↔
      IsVectorMultiItoProcess ℱ W P hW X X₀
        (fun s ω ↦ b (X s ω)) (fun j s ω ↦ σ j (X s ω)) := Iff.rfl

section Projections

variable (hX : IsMultidimItoSDESolution ℱ W P hW b σ X X₀)
include hX

/-- Extract the underlying `IsVectorMultiItoProcess` from `IsMultidimItoSDESolution`. -/
theorem IsMultidimItoSDESolution.isVectorMultiItoProcess :
    IsVectorMultiItoProcess ℱ W P hW X X₀
      (fun s ω ↦ b (X s ω)) (fun j s ω ↦ σ j (X s ω)) := hX

/-- Initial condition `X₀` of a multivariate Itô SDE solution is `ℱ 0`-strongly measurable. -/
theorem IsMultidimItoSDESolution.stronglyMeasurable_init : StronglyMeasurable[ℱ 0] X₀ :=
  hX.isVectorMultiItoProcess.stronglyMeasurable_init

/-- Initial condition `X₀` of a multivariate Itô SDE solution belongs to `L²(P)`. -/
theorem IsMultidimItoSDESolution.memLp_init : MemLp X₀ 2 P := hX.isVectorMultiItoProcess.memLp_init

/-- Solution process `X` of a multivariate Itô SDE is strongly predictable. -/
theorem IsMultidimItoSDESolution.isStronglyPredictable : IsStronglyPredictable ℱ X :=
  hX.isVectorMultiItoProcess.isStronglyPredictable

/-- Almost every sample path `t ↦ X t ω` of a multivariate Itô SDE solution is continuous. -/
theorem IsMultidimItoSDESolution.ae_continuous :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := hX.isVectorMultiItoProcess.ae_continuous

/-- At every time `t : ℝ≥0`, `X t` belongs to `L²(P; EuclideanSpace ℝ (Fin d))`. -/
theorem IsMultidimItoSDESolution.memLp (t : ℝ≥0) : MemLp (X t) 2 P :=
  hX.isVectorMultiItoProcess.memLp t

/-- At `t = 0`, `X 0 =ᵐ[P] X₀` in `EuclideanSpace ℝ (Fin d)`. -/
theorem IsMultidimItoSDESolution.zero_ae_eq
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) : X 0 =ᵐ[P] X₀ :=
  hX.isVectorMultiItoProcess.zero_ae_eq hW_cont

/-- Every coordinate of the drift `s, ω ↦ b (X s ω)` is `BrownianIntegrable ℱ P`. -/
theorem IsMultidimItoSDESolution.brownianIntegrable_drift (i : Fin d) :
    BrownianIntegrable ℱ P (fun s ω ↦ (b (X s ω)).ofLp i) := (hX i).brownianIntegrable_drift

/-- Every coordinate of channel-`j` dispersion `s, ω ↦ σ j (X s ω)` is `BrownianIntegrable ℱ P`. -/
theorem IsMultidimItoSDESolution.brownianIntegrable_diff (j : Fin m) (i : Fin d) :
    BrownianIntegrable ℱ P (fun s ω ↦ (σ j (X s ω)).ofLp i) := (hX i).brownianIntegrable_diff j

/-- The shifted process `t, ω ↦ X t ω - X₀ ω` is a vector $L^2$ multi-Brownian Itô process
with zero initial condition and the same drift `b (X s ω)` and dispersion `σ j (X s ω)`. -/
theorem IsMultidimItoSDESolution.isVectorMultiItoProcess_sub_init :
    IsVectorMultiItoProcess ℱ W P hW (fun t ω ↦ X t ω - X₀ ω) 0
      (fun s ω ↦ b (X s ω)) (fun j s ω ↦ σ j (X s ω)) := by
  intro i; rw [isMultiItoProcess_iff]
  refine ⟨stronglyMeasurable_const,
    ((hX i).memLp_init.sub (hX i).memLp_init).ae_eq (.of_forall fun _ ↦ sub_self _),
    (hX i).isStronglyPredictable_X.sub (StronglyAdapted.isStronglyPredictable_of_continuous
      (ℱ := ℱ) (fun t ↦ (hX i).stronglyMeasurable_init.mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t)))
      (fun _ ↦ continuous_const)),
    (hX i).ae_continuous_X.mono fun _ hω ↦ hω.sub continuous_const,
    fun t ↦ ((hX i).memLp_X t).sub (hX i).memLp_init,
    (hX i).brownianIntegrable_drift, (hX i).brownianIntegrable_diff,
    fun t ↦ ((hX i).ae_eq t).mono fun ω hω ↦ by
      simp only [Pi.zero_apply, WithLp.ofLp_zero, WithLp.ofLp_sub, Pi.sub_apply, zero_add]
      have hω' := hω; dsimp only at hω'; rw [hω']; ring⟩

end Projections

section SynchronousCoupling

variable {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}

private lemma le_mul_exp_of_continuousOn_integral_sub_le_real {D : ℝ → ℝ} {α t : ℝ}
    (ht : 0 ≤ t) (hD_cont : ContinuousOn D (Set.Icc 0 t))
    (hineq : ∀ u₁ u₂, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ t → D u₂ - D u₁ ≤ α * ∫ s in u₁..u₂, D s) :
    D t ≤ Real.exp (α * t) * D 0 := by
  have hint_all : IntegrableOn D (Set.Icc 0 t) volume := hD_cont.integrableOn_Icc
  let Ψ (z : ℝ) : ℝ := α * ∫ s in (0 : ℝ)..z, D s
  have hΨ_deriv (x : ℝ) (hx : x ∈ Set.Ico 0 t) : HasDerivWithinAt Ψ (α * D x) (Set.Ici x) x := by
    have hmem : Set.Icc 0 t ∈ 𝓝[>] x := Icc_mem_nhdsGT_of_mem hx
    simpa only [Ψ] using (intervalIntegral.integral_hasDerivWithinAt_right
      (hint_all.mono_set (Set.uIcc_of_le hx.1 ▸
        Set.Icc_subset_Icc_right hx.2.le)).intervalIntegrable
      ((hD_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x).filter_mono
        (nhdsWithin_le_of_mem hmem))
      ((hD_cont x (Set.Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin hmem)).const_mul α
  have hgr := le_gronwallBound_of_liminf_deriv_right_le (δ := D 0) (K := α) (ε := 0) hD_cont
    (fun x hx r hr ↦ by
      refine ((by simpa only [slope_def_field, div_eq_inv_mul] using
        (hΨ_deriv x hx).Ioi_of_Ici.limsup_slope_le' (lt_irrefl x) hr :
          ∀ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (Ψ z - Ψ x) < r).and
        (Ioc_mem_nhdsGT hx.2)).frequently.mono fun z ⟨hz_lt, hz_mem⟩ ↦ ?_
      have hsub_int : ∫ s in x..z, D s = (∫ s in (0 : ℝ)..z, D s) - ∫ s in (0 : ℝ)..x, D s := by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hint_all.mono_set (by
            rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2.le)).intervalIntegrable
          (hint_all.mono_set (by
            rw [Set.uIcc_of_le hz_mem.1.le]
            exact Set.Icc_subset_Icc hx.1 hz_mem.2)).intervalIntegrable]
      exact (mul_le_mul_of_nonneg_left ((hineq x z hx.1 hz_mem.1.le hz_mem.2).trans_eq
        (by dsimp only [Ψ]; rw [hsub_int]; ring))
        (inv_nonneg.mpr (sub_pos.mpr hz_mem.1).le)).trans_lt hz_lt)
    le_rfl (fun _ _ ↦ by simp) t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero, mul_comm] at hgr; exact hgr

private lemma setIntegral_Ioc_sub_nnvolume {f : ℝ≥0 → ℝ} {s₁ s₂ : ℝ≥0} (hs : s₁ ≤ s₂)
    (hf : IntegrableOn f (Set.Ioc 0 s₂) nnvolume) :
    (∫ s in Set.Ioc 0 s₂, f s ∂nnvolume) - (∫ s in Set.Ioc 0 s₁, f s ∂nnvolume) =
      ∫ s in Set.Ioc s₁ s₂, f s ∂nnvolume := by
  have hsplit : ∫ s in Set.Ioc 0 s₂, f s ∂nnvolume =
      (∫ s in Set.Ioc 0 s₁, f s ∂nnvolume) + ∫ s in Set.Ioc s₁ s₂, f s ∂nnvolume := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le hs,
      setIntegral_union (Set.disjoint_left.mpr fun _ (hx1 : _ ∈ Set.Ioc 0 s₁)
        (hx2 : _ ∈ Set.Ioc s₁ s₂) ↦ not_lt.mpr hx1.2 hx2.1)
        measurableSet_Ioc (hf.mono_set (Set.Ioc_subset_Ioc_right hs))
        (hf.mono_set (Set.Ioc_subset_Ioc_left zero_le))]
  linarith

section CouplingResults

variable {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X₀ Y₀ : Ω → EuclideanSpace ℝ (Fin d)}
  (hX : IsMultidimItoSDESolution ℱ W P hW b σ X X₀)
  (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
  (hY : IsMultidimItoSDESolution ℱ W P hW b σ Y Y₀)

include hX hW_cont hY

/-- **One-sided monotone synchronous-coupling contraction**: if `W` is pairwise cross-orthogonal
and `(b, σ)` satisfy the one-sided dissipativity bound with rate `β : ℝ`, then
$\mathbb{E}[\|X_t - Y_t\|^2] \le e^{-2\beta t}\,\mathbb{E}[\|X_0 - Y_0\|^2]$ for all $t \ge 0$. -/
theorem IsMultidimItoSDESolution.integral_norm_sq_sub_le_of_monotone
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW) {β : ℝ}
    (hmon : ∀ x y,
      2 * ⟪b x - b y, x - y⟫_ℝ + ∑ j : Fin m, ‖σ j x - σ j y‖ ^ 2 ≤ -2 * β * ‖x - y‖ ^ 2)
    (t : ℝ≥0) :
    ∫ ω, ‖X t ω - Y t ω‖ ^ 2 ∂P ≤
      Real.exp (-2 * β * (t : ℝ)) * ∫ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 ∂P := by
  let Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := X - Y
  let a : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦ b (X s ω) - b (Y s ω)
  let d_diff : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
    fun j s ω ↦ σ j (X s ω) - σ j (Y s ω)
  have hZ : IsVectorMultiItoProcess ℱ W P hW Z (X₀ - Y₀) a d_diff :=
    hX.isVectorMultiItoProcess.sub hW_cont hY.isVectorMultiItoProcess
  let D (r : ℝ) : ℝ := ∫ ω, ‖Z r.toNNReal ω‖ ^ 2 ∂P
  let g (s : ℝ≥0) : ℝ := 2 * ∫ ω, ⟪Z s ω, a s ω⟫_ℝ ∂P + ∑ j : Fin m, ∫ ω, ‖d_diff j s ω‖ ^ 2 ∂P
  have hD_cont : ContinuousOn D (Set.Icc 0 (t : ℝ)) :=
    (hZ.continuous_integral_norm_sq hW_cont).continuousOn
  have hineq : ∀ u₁ u₂, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ (t : ℝ) →
      D u₂ - D u₁ ≤ (-2 * β) * ∫ r in u₁..u₂, D r := by
    intro u₁ u₂ hu₁ hu₁₂ hu₂
    let s₁ : ℝ≥0 := u₁.toNNReal; let s₂ : ℝ≥0 := u₂.toNNReal
    have hs₁_coe : (s₁ : ℝ) = u₁ := Real.coe_toNNReal u₁ hu₁
    have hs₂_coe : (s₂ : ℝ) = u₂ := Real.coe_toNNReal u₂ (hu₁.trans hu₁₂)
    have hs₁₂ : s₁ ≤ s₂ := by rw [← NNReal.coe_le_coe, hs₁_coe, hs₂_coe]; exact hu₁₂
    have hg_int := (vector_ito_inner_sq_integrand_props hW_cont hZ s₂).2
    have hD_int_s₂ : IntegrableOn (fun s : ℝ≥0 ↦ D (s : ℝ)) (Set.Ioc 0 s₂) nnvolume :=
      (((hZ.continuous_integral_norm_sq hW_cont).comp
        NNReal.continuous_coe).continuousOn (s := Set.Icc 0 s₂)).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have ha_mem := ((forall_brownianIntegrable_ofLp_iff.mp
      fun i ↦ (hZ i).brownianIntegrable_drift).2 s₂).ae_memLp_prod_right
    have hd_mem (j : Fin m) := ((forall_brownianIntegrable_ofLp_iff.mp
      fun i ↦ (hZ i).brownianIntegrable_diff j).2 s₂).ae_memLp_prod_right
    have hae_le : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc s₁ s₂)), g s ≤ (-2 * β) * D (s : ℝ) := by
      have hsub_m : nnvolume.restrict (Set.Ioc s₁ s₂) ≤ timeMeasure s₂ := by
        rw [timeMeasure_eq_nnvolume_restrict]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc_left zero_le) le_rfl
      filter_upwards [Measure.absolutelyContinuous_of_le hsub_m ha_mem,
        Measure.absolutelyContinuous_of_le hsub_m (ae_all_iff.mpr hd_mem)] with s has hds
      have has' : MemLp (a s) 2 P := has
      have hds' (j : Fin m) : MemLp (d_diff j s) 2 P := hds j
      have hxa_int := integrable_inner_euclidean (hZ.memLp s) has'
      have hd_int (j : Fin m) :=
        (memLp_two_iff_integrable_sq_norm (hds' j).aestronglyMeasurable).mp (hds' j)
      have hZ_int :=
        (memLp_two_iff_integrable_sq_norm (hZ.memLp s).aestronglyMeasurable).mp (hZ.memLp s)
      dsimp only [g, D]
      rw [Real.toNNReal_coe, ← integral_finsetSum Finset.univ fun j _ ↦ hd_int j,
        ← integral_const_mul, ← integral_add (hxa_int.const_mul 2)
          (integrable_finsetSum Finset.univ fun j _ ↦ hd_int j), ← integral_const_mul]
      exact integral_mono_ae
        ((hxa_int.const_mul 2).add (integrable_finsetSum Finset.univ fun j _ ↦ hd_int j))
        (hZ_int.const_mul (-2 * β)) (.of_forall fun ω ↦ by
          dsimp only [Z, a, d_diff, Pi.sub_apply]; rw [real_inner_comm]; exact hmon (X s ω) (Y s ω))
    rw [show D u₂ - D u₁ = ∫ s in Set.Ioc s₁ s₂, g s ∂nnvolume by
        change (∫ ω, ‖Z s₂ ω‖ ^ 2 ∂P) - (∫ ω, ‖Z s₁ ω‖ ^ 2 ∂P) = _
        linarith [hZ.integral_norm_sq_sub_eq hW_cont hW_orth s₁,
          hZ.integral_norm_sq_sub_eq hW_cont hW_orth s₂, setIntegral_Ioc_sub_nnvolume hs₁₂ hg_int],
      ← show ∫ s in Set.Ioc s₁ s₂, D (s : ℝ) ∂nnvolume = ∫ r in u₁..u₂, D r by
        have hD_idem (r : ℝ) : D (r.toNNReal : ℝ) = D r := by simp only [D, Real.toNNReal_coe]
        linarith [setIntegral_Ioc_sub_nnvolume hs₁₂ hD_int_s₂,
          (setIntegral_Ioc_nnvolume_eq_intervalIntegral (f := fun s : ℝ≥0 ↦ D (s : ℝ)) s₁).trans
            (by simp_rw [hD_idem]; rw [hs₁_coe]),
          (setIntegral_Ioc_nnvolume_eq_intervalIntegral (f := fun s : ℝ≥0 ↦ D (s : ℝ)) s₂).trans
            (by simp_rw [hD_idem]; rw [hs₂_coe]),
          intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hD_cont.mono (by
              rw [Set.uIcc_of_le hu₁]
              exact Set.Icc_subset_Icc_right (hu₁₂.trans hu₂))).intervalIntegrable
            (hD_cont.mono (by
              rw [Set.uIcc_of_le hu₁₂]; exact Set.Icc_subset_Icc hu₁ hu₂)).intervalIntegrable],
      ← integral_const_mul]
    exact setIntegral_mono_ae_restrict (hg_int.mono_set (Set.Ioc_subset_Ioc_left zero_le))
      ((hD_int_s₂.mono_set (Set.Ioc_subset_Ioc_left zero_le)).const_mul (-2 * β)) hae_le
  have hgr := le_mul_exp_of_continuousOn_integral_sub_le_real t.coe_nonneg hD_cont hineq
  have hD0 : D 0 = ∫ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 ∂P := by
    dsimp only [D, Z]; rw [Real.toNNReal_zero]
    exact integral_congr_ae (by
      filter_upwards [hX.zero_ae_eq hW_cont, hY.zero_ae_eq hW_cont] with ω hx hy
      simp only [Pi.sub_apply, hx, hy])
  simpa only [D, Z, Pi.sub_apply, Real.toNNReal_coe] using
    hgr.trans_eq (congrArg (Real.exp (-2 * β * (t : ℝ)) * ·)
      (by simpa only [D, Z, Pi.sub_apply, Real.toNNReal_zero] using hD0))

/-- **Synchronous-coupling exponential $L^2$ Grönwall stability**: under global Lipschitz
bounds $\|b(x) - b(y)\| \le L_b \|x - y\|$ and
$\sum_{j=1}^m \|\sigma_j(x) - \sigma_j(y)\|^2 \le L_\sigma^2 \|x - y\|^2$, any two strong $L^2$
solutions `X, Y` driven by pairwise cross-orthogonal continuous filtered Brownian motions `W`
satisfy $\mathbb{E}[\|X_t - Y_t\|^2] \le e^{(2 L_b + L_\sigma^2) t}\,
\mathbb{E}[\|X_0 - Y_0\|^2]$. -/
theorem IsMultidimItoSDESolution.integral_norm_sq_sub_le_exp
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW) {L_b L_σ : ℝ}
    (hb_lip : ∀ x y, ‖b x - b y‖ ≤ L_b * ‖x - y‖)
    (hσ_lip : ∀ x y, ∑ j : Fin m, ‖σ j x - σ j y‖ ^ 2 ≤ L_σ ^ 2 * ‖x - y‖ ^ 2) (t : ℝ≥0) :
    ∫ ω, ‖X t ω - Y t ω‖ ^ 2 ∂P ≤
      Real.exp ((2 * L_b + L_σ ^ 2) * (t : ℝ)) * ∫ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 ∂P := by
  have h := hX.integral_norm_sq_sub_le_of_monotone hW_cont hY hW_orth
    (β := -(2 * L_b + L_σ ^ 2) / 2) (fun x y ↦ by
      have hcs : ⟪b x - b y, x - y⟫_ℝ ≤ L_b * ‖x - y‖ ^ 2 :=
        (real_inner_le_norm (b x - b y) (x - y)).trans
          ((mul_le_mul_of_nonneg_right (hb_lip x y) (norm_nonneg (x - y))).trans_eq (by ring))
      linarith [hσ_lip x y]) t
  rwa [show -2 * (-(2 * L_b + L_σ ^ 2) / 2) = 2 * L_b + L_σ ^ 2 by ring] at h

/-- **Pathwise uniqueness under one-sided monotonicity**: if `W` is pairwise cross-orthogonal,
`(b, σ)` satisfy the one-sided dissipativity inequality with rate `β : ℝ`, and `X₀ =ᵐ[P] Y₀`, then
any two strong $L^2$ solutions `X` and `Y` are indistinguishable (`X ≡ᵐ[P] Y`). -/
theorem IsMultidimItoSDESolution.indist_of_monotone
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW) {β : ℝ}
    (hmon : ∀ x y,
      2 * ⟪b x - b y, x - y⟫_ℝ + ∑ j : Fin m, ‖σ j x - σ j y‖ ^ 2 ≤ -2 * β * ‖x - y‖ ^ 2)
    (hX₀ : X₀ =ᵐ[P] Y₀) : X ≡ᵐ[P] Y := by
  refine (indist_iff_forall_ae_eq hX.ae_continuous hY.ae_continuous).mpr fun t ↦ ?_
  have hbound := hX.integral_norm_sq_sub_le_of_monotone hW_cont hY hW_orth hmon t
  rw [integral_congr_ae (hX₀.mono fun _ hω ↦ by simp [hω] :
      (fun ω ↦ ‖X₀ ω - Y₀ ω‖ ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ)), integral_zero, mul_zero] at hbound
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm ((hX.memLp t).sub (hY.memLp t)).aestronglyMeasurable).mp
      ((hX.memLp t).sub (hY.memLp t)))).mp
    (le_antisymm hbound (integral_nonneg fun _ ↦ sq_nonneg _))] with ω hω
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))

end CouplingResults

private lemma vector_ito_l2_bound_of_lipschitz
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Z D : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {Z₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {a_diff : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {d_diff : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : IsVectorMultiItoProcess ℱ W P hW Z Z₀ a_diff d_diff)
    (hD : ∀ i : Fin d, BrownianIntegrable ℱ P (fun s ω ↦ (D s ω).ofLp i))
    {L_b' L_σ : ℝ} (_hLb : 0 ≤ L_b')
    (ha_pw : ∀ s ω, ‖a_diff s ω‖ ≤ L_b' * ‖D s ω‖)
    (hd_pw : ∀ s ω, ∑ j : Fin m, ‖d_diff j s ω‖ ^ 2 ≤ L_σ ^ 2 * ‖D s ω‖ ^ 2)
    (s : ℝ≥0) :
    (∫ ω, ‖Z s ω‖ ^ 2 ∂P ≤
        3 * (∫ ω, ‖Z₀ ω‖ ^ 2 ∂P) +
          (3 * (s : ℝ) * L_b' ^ 2 + 3 * (m : ℝ) * L_σ ^ 2) *
            ∫ p, ‖D p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) ∧
      ∫ ω, (sSup ((fun u ↦ ‖Z u ω‖) '' Set.Icc 0 s)) ^ 2 ∂P ≤
        3 * (∫ ω, ‖Z₀ ω‖ ^ 2 ∂P) +
          (3 * (s : ℝ) * L_b' ^ 2 + 12 * (m : ℝ) * L_σ ^ 2) *
            ∫ p, ‖D p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) := by
  let μ := (timeMeasure s).prod P
  have hD_lp := (forall_brownianIntegrable_ofLp_iff.mp hD).2 s
  have hD_tm := (memLp_two_iff_integrable_sq_norm hD_lp.aestronglyMeasurable).mp hD_lp
  have ha_int (i : Fin d) : Integrable (fun p : ℝ≥0 × Ω ↦ ((a_diff p.1 p.2).ofLp i) ^ 2) μ :=
    ((hZ i).brownianIntegrable_drift.memLp_timeMeasure s).integrable_sq
  have hd_int (j : Fin m) (i : Fin d) :
      Integrable (fun p : ℝ≥0 × Ω ↦ ((d_diff j p.1 p.2).ofLp i) ^ 2) μ :=
    (((hZ i).brownianIntegrable_diff j).memLp_timeMeasure s).integrable_sq
  have hnorm_vec (v : EuclideanSpace ℝ (Fin d)) : ∑ i : Fin d, (v.ofLp i) ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have ha_le : (∑ i : Fin d, ∫ p, ((a_diff p.1 p.2).ofLp i) ^ 2 ∂μ) ≤
      L_b' ^ 2 * ∫ p, ‖D p.1 p.2‖ ^ 2 ∂μ := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ ha_int i, ← integral_const_mul]
    exact integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ ha_int i)
      (hD_tm.const_mul (L_b' ^ 2)) (.of_forall fun p ↦ by
        dsimp only; rw [hnorm_vec]
        exact (pow_le_pow_left₀ (norm_nonneg _) (ha_pw p.1 p.2) 2).trans_eq (mul_pow _ _ _))
  have hinner_sum (j : Fin m) :
      (∑ i : Fin d, ∫ p, ((d_diff j p.1 p.2).ofLp i) ^ 2 ∂μ) =
        ∫ p, ∑ i : Fin d, ((d_diff j p.1 p.2).ofLp i) ^ 2 ∂μ :=
    (integral_finsetSum Finset.univ fun i _ ↦ hd_int j i).symm
  have hd_le : (∑ i : Fin d, ∑ j : Fin m, ∫ p, ((d_diff j p.1 p.2).ofLp i) ^ 2 ∂μ) ≤
      L_σ ^ 2 * ∫ p, ‖D p.1 p.2‖ ^ 2 ∂μ := by
    rw [Finset.sum_comm]; simp_rw [hinner_sum]
    rw [← integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ
        fun i _ ↦ hd_int j i, ← integral_const_mul]
    exact integral_mono_ae (integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum
        Finset.univ fun i _ ↦ hd_int j i)
      (hD_tm.const_mul (L_σ ^ 2)) (.of_forall fun p ↦ by simp_rw [hnorm_vec]; exact hd_pw p.1 p.2)
  have hsum_combine (c : ℝ) (hc : 0 ≤ c) (F : Fin d → ℝ)
      (hF : ∀ i, F i ≤ 3 * (∫ ω, ((Z₀ ω).ofLp i) ^ 2 ∂P) +
        3 * (s : ℝ) * (∫ p, ((a_diff p.1 p.2).ofLp i) ^ 2 ∂μ) +
        c * (m : ℝ) * ∑ j : Fin m, ∫ p, ((d_diff j p.1 p.2).ofLp i) ^ 2 ∂μ) :
      ∑ i : Fin d, F i ≤ 3 * (∫ ω, ‖Z₀ ω‖ ^ 2 ∂P) +
        (3 * (s : ℝ) * L_b' ^ 2 + c * (m : ℝ) * L_σ ^ 2) * ∫ p, ‖D p.1 p.2‖ ^ 2 ∂μ := by
    have h1 : ∑ i : Fin d, F i ≤ 3 * (∑ i : Fin d, ∫ ω, ((Z₀ ω).ofLp i) ^ 2 ∂P) +
        3 * (s : ℝ) * (∑ i : Fin d, ∫ p, ((a_diff p.1 p.2).ofLp i) ^ 2 ∂μ) +
        c * (m : ℝ) * (∑ i : Fin d, ∑ j : Fin m, ∫ p, ((d_diff j p.1 p.2).ofLp i) ^ 2 ∂μ) := by
      refine (Finset.sum_le_sum fun i _ ↦ hF i).trans_eq ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← integral_norm_sq_euclidean_eq hZ.memLp_init] at h1
    linarith [mul_le_mul_of_nonneg_left ha_le (by positivity : (0 : ℝ) ≤ 3 * (s : ℝ)),
      mul_le_mul_of_nonneg_left hd_le (by positivity : (0 : ℝ) ≤ c * (m : ℝ))]
  refine ⟨?_, ?_⟩
  · rw [integral_norm_sq_euclidean_eq (hZ.memLp s)]
    exact hsum_combine 3 (by norm_num) (fun i ↦ ∫ ω, ((Z s ω).ofLp i) ^ 2 ∂P) fun i ↦ by
      simpa only [Fintype.card_fin] using (hZ i).integral_sq_le_of_le hW_cont le_rfl
  · let S_coord (i : Fin d) (ω : Ω) : ℝ := sSup ((fun u ↦ |(Z u ω).ofLp i|) '' Set.Icc 0 s)
    exact ((integral_mono_ae (hZ.memLp_sSup_norm_Icc hW_cont s).integrable_sq
      (integrable_finsetSum Finset.univ fun i _ ↦
        ((hZ i).memLp_sSup_abs_Icc hW_cont s).integrable_sq) (by
        filter_upwards [hZ.ae_continuous,
          ae_all_iff.mpr fun i : Fin d ↦ (hZ i).ae_continuous_X] with ω hω hωi
        refine (pow_le_pow_left₀ ((norm_nonneg (Z 0 ω)).trans (le_csSup ((isCompact_Icc
            (a := (0 : ℝ≥0)) (b := s)).image hω.norm).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩))
          (csSup_le ⟨‖Z 0 ω‖, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩
            fun _ ⟨u, hu, hbu⟩ ↦ hbu ▸ ?_) 2).trans_eq
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        dsimp only; rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
        exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_csSup ((isCompact_Icc
            (a := (0 : ℝ≥0)) (b := s)).image (hωi i).abs).bddAbove ⟨u, hu, rfl⟩) 2))).trans_eq
      (integral_finsetSum Finset.univ fun i _ ↦
        ((hZ i).memLp_sSup_abs_Icc hW_cont s).integrable_sq)).trans
      (hsum_combine 12 (by norm_num) (fun i ↦ ∫ ω, (S_coord i ω) ^ 2 ∂P) fun i ↦ by
        simpa only [Fintype.card_fin] using (hZ i).integral_sq_sSup_abs_le hW_cont s)

/-- **Pathwise uniqueness up to indistinguishability** for multivariate globally Lipschitz Itô
SDEs (without requiring cross-orthogonality of the driving Brownian motions): if `X₀ =ᵐ[P] Y₀`,
then `X ≡ᵐ[P] Y`. -/
theorem IsMultidimItoSDESolution.indist_of_ae_eq_init
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L_b L_σ : ℝ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X₀ Y₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsMultidimItoSDESolution ℱ W P hW b σ X X₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hb_lip : ∀ x y, ‖b x - b y‖ ≤ L_b * ‖x - y‖)
    (hσ_lip : ∀ x y, ∑ j : Fin m, ‖σ j x - σ j y‖ ^ 2 ≤ L_σ ^ 2 * ‖x - y‖ ^ 2)
    (hX₀ : X₀ =ᵐ[P] Y₀) (hY : IsMultidimItoSDESolution ℱ W P hW b σ Y Y₀) : X ≡ᵐ[P] Y := by
  refine (indist_iff_forall_ae_eq hX.ae_continuous hY.ae_continuous).mpr fun T ↦ ?_
  let Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := X - Y
  have hZ : IsVectorMultiItoProcess ℱ W P hW Z (X₀ - Y₀)
      (fun s ω ↦ b (X s ω) - b (Y s ω)) (fun j s ω ↦ σ j (X s ω) - σ j (Y s ω)) :=
    hX.isVectorMultiItoProcess.sub hW_cont hY.isVectorMultiItoProcess
  let φ (r : ℝ) : ℝ := ∫ ω, ‖Z r.toNNReal ω‖ ^ 2 ∂P
  have hφ_le : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ),
      φ r ≤ 0 + (3 * (T : ℝ) * (max 0 L_b) ^ 2 + 3 * (m : ℝ) * L_σ ^ 2) *
        ∫ u in (0 : ℝ)..r, φ u := by
    intro r hr
    let s : ℝ≥0 := r.toNNReal; have hs_coe : (s : ℝ) = r := Real.coe_toNNReal r hr.1
    have hZ_tm := (memLp_two_iff_integrable_sq_norm
      (hZ.memLp_timeMeasure hW_cont s).aestronglyMeasurable).mp (hZ.memLp_timeMeasure hW_cont s)
    have hbd := (vector_ito_l2_bound_of_lipschitz hW_cont hZ
      (hZ.brownianIntegrable_coord hW_cont) (le_max_left 0 L_b)
      (fun u ω ↦ (hb_lip _ _).trans (mul_le_mul_of_nonneg_right (le_max_right 0 L_b)
        (norm_nonneg _))) (fun u ω ↦ hσ_lip (X u ω) (Y u ω)) s).1
    have hZ_fub : ∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) = ∫ u in (0 : ℝ)..r, φ u := by
      rw [integral_prod (fun p : ℝ≥0 × Ω ↦ ‖Z p.1 p.2‖ ^ 2) hZ_tm,
        timeMeasure_eq_nnvolume_restrict, setIntegral_Ioc_nnvolume_eq_intervalIntegral
          (f := fun x : ℝ≥0 ↦ ∫ y, ‖Z x y‖ ^ 2 ∂P) s, hs_coe]
    have hs_le : (s : ℝ) ≤ (T : ℝ) := hs_coe.symm ▸ hr.2
    have hZ_nn : 0 ≤ ∫ u in (0 : ℝ)..r, φ u := hZ_fub ▸ integral_nonneg fun _ ↦ sq_nonneg _
    rw [integral_congr_ae (hX₀.mono fun _ hω ↦ by simp [Pi.sub_apply, hω] :
        (fun ω ↦ ‖(X₀ - Y₀) ω‖ ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ)), integral_zero, hZ_fub] at hbd
    calc ∫ ω, ‖Z s ω‖ ^ 2 ∂P
        ≤ 3 * 0 + (3 * (s : ℝ) * (max 0 L_b) ^ 2 + 3 * (m : ℝ) * L_σ ^ 2) *
            ∫ u in (0 : ℝ)..r, φ u := hbd
      _ ≤ 0 + (3 * (T : ℝ) * (max 0 L_b) ^ 2 + 3 * (m : ℝ) * L_σ ^ 2) *
            ∫ u in (0 : ℝ)..r, φ u := by gcongr; norm_num
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral (c := 0)
    (hZ.continuous_integral_norm_sq hW_cont).continuousOn.integrableOn_Icc
    (by positivity : 0 ≤ 3 * (T : ℝ) * (max 0 L_b) ^ 2 + 3 * (m : ℝ) * L_σ ^ 2)
    ((ae_restrict_mem measurableSet_Icc).mono hφ_le) ⟨T.coe_nonneg, le_rfl⟩
    (hφ_le (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩)
  change ∫ ω, ‖Z (T : ℝ).toNNReal ω‖ ^ 2 ∂P ≤ 0 * _ at hgr
  rw [Real.toNNReal_coe, zero_mul] at hgr
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm (hZ.memLp T).aestronglyMeasurable).mp (hZ.memLp T))).mp
    (le_antisymm hgr (integral_nonneg fun _ ↦ sq_nonneg _))] with ω hω
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))

end SynchronousCoupling
end MultidimSDESolution

/-! ### 4. Picard Iteration and Global Strong Well-Posedness -/

section MultidimPicard

variable {Ω : Type*} {d m : ℕ} {mΩ : MeasurableSpace Ω}

section PicardHelpers

variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma brownianIntegrable_comp_lipschitz
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L_F : ℝ}
    (hF_lip : ∀ x y, ‖F x - F y‖ ≤ L_F * ‖x - y‖)
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hY : ∀ i : Fin d, BrownianIntegrable ℱ P (fun s ω ↦ (Y s ω).ofLp i)) :
    ∀ i : Fin d, BrownianIntegrable ℱ P (fun s ω ↦ (F (Y s ω)).ofLp i) := by
  obtain ⟨hY_pred, hY_lp⟩ := forall_brownianIntegrable_ofLp_iff.mp hY
  let L : ℝ := max 0 L_F
  have hF_cont : Continuous F := Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨ε / max L 1, div_pos hε (lt_of_lt_of_le zero_lt_one (le_max_right L 1)), fun y hy ↦ by
      rw [dist_eq_norm] at hy ⊢
      calc ‖F y - F x‖ ≤ L * ‖y - x‖ := (hF_lip y x).trans
            (mul_le_mul_of_nonneg_right (le_max_right 0 L_F) (norm_nonneg _))
        _ ≤ max L 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right (le_max_left L 1) (norm_nonneg _)
        _ < max L 1 * (ε / max L 1) := mul_lt_mul_of_pos_left hy
            (lt_of_lt_of_le zero_lt_one (le_max_right L 1))
        _ = ε := mul_div_cancel₀ ε (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right L 1)))⟩
  have hF_pred : StronglyMeasurable[ℱ.predictable] (Function.uncurry fun s ω ↦ F (Y s ω)) :=
    hF_cont.comp_stronglyMeasurable hY_pred
  refine forall_brownianIntegrable_ofLp_iff.mpr ⟨hF_pred, fun T ↦ ?_⟩
  have htm_fin : IsFiniteMeasure (timeMeasure T) :=
    ⟨by rw [timeMeasure_univ]; exact ENNReal.coe_lt_top⟩
  have hY_sq : Integrable (fun p : ℝ≥0 × Ω ↦ ‖Function.uncurry Y p‖ ^ 2)
      ((timeMeasure T).prod P) :=
    (memLp_two_iff_integrable_sq_norm (hY_lp T).aestronglyMeasurable).mp (hY_lp T)
  refine (memLp_two_iff_integrable_sq_norm
    ((hF_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable (μ := (timeMeasure T).prod P))).mpr
    (((hY_sq.const_mul (2 * L ^ 2)).add (integrable_const (2 * ‖F 0‖ ^ 2))).mono'
      (((hF_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
        (μ := (timeMeasure T).prod P)).norm.pow 2) (.of_forall fun p ↦ by
      have h0 : ‖F (Y p.1 p.2) - F 0‖ ≤ L * ‖Y p.1 p.2‖ := (hF_lip _ 0).trans
        (by rw [sub_zero]; exact mul_le_mul_of_nonneg_right (le_max_right 0 L_F) (norm_nonneg _))
      have h1 : ‖F (Y p.1 p.2)‖ ≤ L * ‖Y p.1 p.2‖ + ‖F 0‖ :=
        (norm_le_norm_sub_add (F (Y p.1 p.2)) (F 0)).trans (add_le_add_left h0 ‖F 0‖)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      dsimp only [Function.uncurry, Pi.add_apply] at hsq ⊢
      rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (L * ‖Y p.1 p.2‖ - ‖F 0‖)]))

private lemma ae_continuous_setIntegral_Ioc_vec {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) := by
  filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ (by
    filter_upwards [((hH.memLp_timeMeasure (k : ℝ≥0)).integrable one_le_two).prod_left_ae]
      with ω hω
    simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
      Function.uncurry_apply_pair] using hω :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 (k : ℝ≥0)) nnvolume)] with ω hω
  exact continuous_integral_Ioc_of_forall_integrable fun T ↦
    let ⟨k, hk⟩ := exists_nat_ge T; (hω k).mono_set (Set.Ioc_subset_Ioc_right hk)

private lemma memLp_setIntegral_Ioc_vec {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    (t : ℝ≥0) : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) 2 P := by
  have hsq_prod := (hH.memLp_timeMeasure t).integrable_sq
  have h1 : Integrable (fun ω ↦ ∫ s, |H s ω| ∂timeMeasure t) P :=
    ((hH.memLp_timeMeasure t).integrable one_le_two).abs.integral_prod_right
  have h2 : Integrable (fun ω ↦ ∫ s, (H s ω) ^ 2 ∂timeMeasure t) P := hsq_prod.integral_prod_right
  have habs_meas : AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using h1.aestronglyMeasurable
  refine ((memLp_two_iff_integrable_sq habs_meas).mpr
    (((by simpa only [timeMeasure_eq_nnvolume_restrict] using h2 :
      Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume) P).const_mul (t : ℝ)).mono'
      (habs_meas.pow 2) (by
        filter_upwards [hsq_prod.prod_left_ae,
          ((hH.memLp_timeMeasure t).integrable one_le_two).prod_left_ae] with ω hωsq hωm
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_setIntegral_Ioc_abs_le
          ((memLp_two_iff_integrable_sq hωm.aestronglyMeasurable).mpr hωsq)))).mono
    ((((isStronglyPredictable_integral_Ioc hH.isStronglyPredictable).stronglyAdapted t).mono
      (ℱ.le t)).aestronglyMeasurable) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ H s ω))

private lemma isVectorMultiItoProcess_const_init_vec {W : Fin m → ℝ≥0 → Ω → ℝ}
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_lp : MemLp X₀ 2 P) : IsVectorMultiItoProcess ℱ W P hW (fun _ ω ↦ X₀ ω) X₀ 0 0 := by
  intro i; rw [isMultiItoProcess_iff]
  have hm := (stronglyMeasurable_euclidean_iff.mp hX₀_meas) i
  have hlp := (memLp_two_euclidean_iff.mp hX₀_lp) i
  have hbi0 : BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) :=
    (brownianIntegrable_const_iff (ℱ := ℱ) (P := P) (ξ := fun _ ↦ (0 : ℝ))).mpr
      ⟨stronglyMeasurable_zero, memLp_const (0 : ℝ)⟩
  refine ⟨hm, hlp,
    ((brownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr ⟨hm, hlp⟩).isStronglyPredictable,
    .of_forall fun _ ↦ continuous_const, fun _ ↦ hlp,
    by simpa only [Pi.zero_apply, WithLp.ofLp_zero] using hbi0,
    fun _ ↦ by simpa only [Pi.zero_apply, WithLp.ofLp_zero] using hbi0, fun t ↦ ?_⟩
  filter_upwards [ae_all_iff.mpr fun k : Fin m ↦
    ((hW k).itoIntegral_zero_indist (hW_cont k)).ae_eq_eval t] with ω hω
  have hint0 (k : Fin m) :
      (fun s ω' ↦ ((0 : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) k s ω').ofLp i) = 0 := by
    ext; simp
  simp_rw [hint0]; rw [Finset.sum_eq_zero fun k _ ↦ hω k]
  simp only [Pi.zero_apply, WithLp.ofLp_zero, integral_zero, add_zero]

private lemma summable_sqrt_mul_pow_div_factorial_vec (C₀ R : ℝ) (hC₀ : 0 ≤ C₀) (hR : 0 ≤ R) :
    Summable (fun k : ℕ ↦ Real.sqrt (C₀ * R ^ k / (k.factorial : ℝ))) := by
  have hpow (k : ℕ) : Real.sqrt (R ^ k) = (Real.sqrt R) ^ k := by
    induction k with | zero => simp | succ k ih =>
      rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hR k), ih]
  exact (summable_pow_div_sqrt_factorial (Real.sqrt_nonneg R)).mul_left (Real.sqrt C₀) |>.congr
    fun k ↦ by rw [Real.sqrt_div (mul_nonneg hC₀ (pow_nonneg hR k)), Real.sqrt_mul hC₀, hpow,
      mul_div_assoc]

private lemma eLpNorm_two_le_ofReal_sqrt_vec {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) {B : ℝ} (_hB : 0 ≤ B) (hle : ∫ x, (f x) ^ 2 ∂μ ≤ B) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt B) :=
  (ENNReal.ofReal_toReal hf.eLpNorm_ne_top).symm.trans_le
    (ENNReal.ofReal_le_ofReal ((eLpNorm_two_toReal_eq_sqrt hf).trans_le (Real.sqrt_le_sqrt hle)))

end PicardHelpers

section PicardDefs

variable (ℱ : Filtration ℝ≥0 mΩ) (W : Fin m → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
  (hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P)
  (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (σ : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (X₀ : Ω → EuclideanSpace ℝ (Fin d))

/-- One-step nonlinear vector Itô integral operator mapping `Y` to
$\mathcal{T}(Y)_t = X_0 + \int_0^t b(Y_s)\,ds + \sum_{j=1}^m \int_0^t \sigma_j(Y_s)\,dW^{(j)}_s$. -/
def multidimLipschitzSDEStep (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
  fun t ω ↦ WithLp.toLp 2 fun i : Fin d ↦
    (X₀ ω).ofLp i + (∫ s in Set.Ioc 0 t, (b (Y s ω)).ofLp i ∂nnvolume) +
      ∑ j : Fin m, (hW j).itoIntegral (fun s ω' ↦ (σ j (Y s ω')).ofLp i) t ω

/-- Definitional unfolding of `ProbabilityTheory.multidimLipschitzSDEStep`. -/
theorem multidimLipschitzSDEStep_def (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    multidimLipschitzSDEStep ℱ W P hW b σ X₀ Y =
      fun t ω ↦ WithLp.toLp 2 fun i : Fin d ↦ (X₀ ω).ofLp i +
        (∫ s in Set.Ioc 0 t, (b (Y s ω)).ofLp i ∂nnvolume) +
          ∑ j : Fin m, (hW j).itoIntegral (fun s ω' ↦ (σ j (Y s ω')).ofLp i) t ω := rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.multidimLipschitzSDEStep`. -/
@[simp, grind =] theorem multidimLipschitzSDEStep_apply
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) (i : Fin d) :
    (multidimLipschitzSDEStep ℱ W P hW b σ X₀ Y t ω).ofLp i =
      (X₀ ω).ofLp i + (∫ s in Set.Ioc 0 t, (b (Y s ω)).ofLp i ∂nnvolume) +
        ∑ j : Fin m, (hW j).itoIntegral (fun s ω' ↦ (σ j (Y s ω')).ofLp i) t ω := rfl

/-- Recursive Picard iterates `X^{(0)}_t = X_0`,
`X^{(k+1)} = multidimLipschitzSDEStep ... X^{(k)}`. -/
def multidimLipschitzSDEIter : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ ω ↦ X₀ ω
  | k + 1 => multidimLipschitzSDEStep ℱ W P hW b σ X₀ (multidimLipschitzSDEIter k)

/-- Zeroth Picard iterate equals the constant-in-time initial condition `X₀`. -/
@[simp, grind =] theorem multidimLipschitzSDEIter_zero :
    multidimLipschitzSDEIter ℱ W P hW b σ X₀ 0 = fun _ ω ↦ X₀ ω := rfl

/-- `(k + 1)`-st Picard iterate is obtained by applying `multidimLipschitzSDEStep` to the `k`-th
iterate. -/
@[simp, grind =] theorem multidimLipschitzSDEIter_succ (k : ℕ) :
    multidimLipschitzSDEIter ℱ W P hW b σ X₀ (k + 1) =
      multidimLipschitzSDEStep ℱ W P hW b σ X₀ (multidimLipschitzSDEIter ℱ W P hW b σ X₀ k) := rfl

/-- Canonical strong solution of the multivariate globally Lipschitz Itô SDE defined via the
telescoping Picard series of consecutive iterate differences. -/
def multidimLipschitzSDE : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
  fun t ω ↦ X₀ ω + ∑' k : ℕ, (multidimLipschitzSDEIter ℱ W P hW b σ X₀ (k + 1) t ω -
    multidimLipschitzSDEIter ℱ W P hW b σ X₀ k t ω)

/-- Definitional unfolding of `ProbabilityTheory.multidimLipschitzSDE`. -/
theorem multidimLipschitzSDE_def :
    multidimLipschitzSDE ℱ W P hW b σ X₀ =
      fun t ω ↦ X₀ ω + ∑' k : ℕ, (multidimLipschitzSDEIter ℱ W P hW b σ X₀ (k + 1) t ω -
        multidimLipschitzSDEIter ℱ W P hW b σ X₀ k t ω) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.multidimLipschitzSDE`. -/
@[simp, grind =] theorem multidimLipschitzSDE_apply (t : ℝ≥0) (ω : Ω) :
    multidimLipschitzSDE ℱ W P hW b σ X₀ t ω =
      X₀ ω + ∑' k : ℕ, (multidimLipschitzSDEIter ℱ W P hW b σ X₀ (k + 1) t ω -
        multidimLipschitzSDEIter ℱ W P hW b σ X₀ k t ω) := rfl

end PicardDefs

section PicardProofs

variable {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  (hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P)
  (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
  {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L_b L_σ : ℝ}
  (hb_lip : ∀ x y, ‖b x - b y‖ ≤ L_b * ‖x - y‖)
  (hσ_lip : ∀ x y, ∑ j : Fin m, ‖σ j x - σ j y‖ ^ 2 ≤ L_σ ^ 2 * ‖x - y‖ ^ 2)
  {X₀ : Ω → EuclideanSpace ℝ (Fin d)} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀)
  (hX₀_lp : MemLp X₀ 2 P)
include hW_cont hb_lip hσ_lip hX₀_meas hX₀_lp

/-- When `b` and `σ` are globally Lipschitz and `Y` has `BrownianIntegrable` coordinates,
`multidimLipschitzSDEStep ℱ W P hW b σ X₀ Y` is a vector $L^2$ multi-Brownian Itô process
with initial value `X₀`, drift `b (Y s ω)`, and channel-`j` dispersion `σ j (Y s ω)`. -/
theorem isVectorMultiItoProcess_multidimLipschitzSDEStep
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hY : ∀ i : Fin d, BrownianIntegrable ℱ P (fun s ω ↦ (Y s ω).ofLp i)) :
    IsVectorMultiItoProcess ℱ W P hW (multidimLipschitzSDEStep ℱ W P hW b σ X₀ Y) X₀
      (fun s ω ↦ b (Y s ω)) (fun j s ω ↦ σ j (Y s ω)) := by
  have hdr := brownianIntegrable_comp_lipschitz hb_lip hY
  have hdf (j : Fin m) := brownianIntegrable_comp_lipschitz (L_F := |L_σ|) (fun x y ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (σ j x - σ j y)),
      ← Real.sqrt_sq (mul_nonneg (abs_nonneg L_σ) (norm_nonneg (x - y)))]
    exact Real.sqrt_le_sqrt ((Finset.single_le_sum (f := fun k : Fin m ↦ ‖σ k x - σ k y‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      ((hσ_lip x y).trans_eq (by rw [← sq_abs L_σ, ← mul_pow])))) hY
  intro i; rw [isMultiItoProcess_iff]
  refine ⟨(stronglyMeasurable_euclidean_iff.mp hX₀_meas) i, (memLp_two_euclidean_iff.mp hX₀_lp) i,
    ((((brownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr
      ⟨(stronglyMeasurable_euclidean_iff.mp hX₀_meas) i,
        (memLp_two_euclidean_iff.mp hX₀_lp) i⟩).isStronglyPredictable).add
      (isStronglyPredictable_integral_Ioc (hdr i).isStronglyPredictable)).add (by
        let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        rw [IsStronglyPredictable, show (Function.uncurry fun t ω ↦
            ∑ j : Fin m, (hW j).itoIntegral (fun s ω' ↦ (σ j (Y s ω')).ofLp i) t ω) =
            ∑ j : Fin m, Function.uncurry ((hW j).itoIntegral
              (fun s ω' ↦ (σ j (Y s ω')).ofLp i)) by ext ⟨t, ω⟩; simp]
        exact Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦
          (hW j).isStronglyPredictable_itoIntegral (hW_cont j) (hdf j i)),
    by filter_upwards [ae_continuous_setIntegral_Ioc_vec (hdr i), ae_all_iff.mpr fun j : Fin m ↦
        (hW j).ae_continuous_itoIntegral (hW_cont j) (hdf j i)] with ω h1 h2
       exact (continuous_const.add h1).add (continuous_finsetSum Finset.univ fun j _ ↦ h2 j),
    fun t ↦ ((memLp_two_euclidean_iff.mp hX₀_lp) i |>.add
      (memLp_setIntegral_Ioc_vec (hdr i) t)).add
      (memLp_finsetSum Finset.univ fun j _ ↦ (hW j).memLp_itoIntegral (hW_cont j) (hdf j i) t),
    hdr i, fun j ↦ hdf j i,
    fun t ↦ .of_forall fun ω ↦ by simp only [multidimLipschitzSDEStep_apply]⟩

/-- Every Picard iterate `multidimLipschitzSDEIter ... k` is a vector $L^2$ multi-Brownian Itô
process. -/
theorem isVectorMultiItoProcess_multidimLipschitzSDEIter (k : ℕ) :
    ∃ (a_k : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
      (d_k : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsVectorMultiItoProcess ℱ W P hW
        (multidimLipschitzSDEIter ℱ W P hW b σ X₀ k) X₀ a_k d_k := by
  induction k with
  | zero => exact ⟨0, 0, isVectorMultiItoProcess_const_init_vec hW_cont hX₀_meas hX₀_lp⟩
  | succ k ih =>
    obtain ⟨a_k, d_k, hk⟩ := ih
    exact ⟨_, _, isVectorMultiItoProcess_multidimLipschitzSDEStep hW hW_cont hb_lip hσ_lip
      hX₀_meas hX₀_lp (hk.brownianIntegrable_coord hW_cont)⟩

private lemma multidimLipschitzSDEStep_sub_bounds
    {Y₁ Y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hY₁ : ∀ i : Fin d, BrownianIntegrable ℱ P (fun s ω ↦ (Y₁ s ω).ofLp i))
    (hY₂ : ∀ i : Fin d, BrownianIntegrable ℱ P (fun s ω ↦ (Y₂ s ω).ofLp i))
    (T : ℝ≥0) :
    let Z₁ := multidimLipschitzSDEStep ℱ W P hW b σ X₀ Y₁
    let Z₂ := multidimLipschitzSDEStep ℱ W P hW b σ X₀ Y₂
    let L : ℝ := 3 * (T : ℝ) * (max 0 L_b) ^ 2 + 12 * (m : ℝ) * L_σ ^ 2
    (∀ s ≤ T, ∫ ω, ‖Z₁ s ω - Z₂ s ω‖ ^ 2 ∂P ≤
        L * ∫ p, ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) ∧
      ∫ ω, (sSup ((fun s ↦ ‖Z₁ s ω - Z₂ s ω‖) '' Set.Icc 0 T)) ^ 2 ∂P ≤
        L * ∫ p, ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
  intro Z₁ Z₂ L
  let D : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := Y₁ - Y₂
  have hZ_diff : IsVectorMultiItoProcess ℱ W P hW (Z₁ - Z₂) 0
      ((fun s ω ↦ b (Y₁ s ω)) - fun s ω ↦ b (Y₂ s ω))
      ((fun j s ω ↦ σ j (Y₁ s ω)) - fun j s ω ↦ σ j (Y₂ s ω)) :=
    (sub_self X₀ : X₀ - X₀ = (0 : Ω → EuclideanSpace ℝ (Fin d))) ▸
      (isVectorMultiItoProcess_multidimLipschitzSDEStep hW hW_cont hb_lip hσ_lip
        hX₀_meas hX₀_lp hY₁).sub hW_cont
        (isVectorMultiItoProcess_multidimLipschitzSDEStep hW hW_cont hb_lip hσ_lip
          hX₀_meas hX₀_lp hY₂)
  have hD_coord (i : Fin d) : (fun s ω ↦ (D s ω).ofLp i) =
      (fun s ω ↦ (Y₁ s ω).ofLp i) - (fun s ω ↦ (Y₂ s ω).ofLp i) := by ext s ω; simp [D]
  have hbd (s : ℝ≥0) := vector_ito_l2_bound_of_lipschitz hW_cont hZ_diff
    (fun i ↦ (hD_coord i).symm ▸ (hY₁ i).sub (hY₂ i))
    (le_max_left 0 L_b) (fun u ω ↦ (hb_lip _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right 0 L_b) (norm_nonneg _)))
    (fun u ω ↦ hσ_lip (Y₁ u ω) (Y₂ u ω)) s
  have hinit0 : (∫ ω : Ω, ‖(0 : Ω → EuclideanSpace ℝ (Fin d)) ω‖ ^ 2 ∂P) = 0 := by simp
  refine ⟨fun s hsT ↦ ?_, by
    have h2 := (hbd T).2; rw [hinit0, mul_zero, zero_add] at h2
    dsimp only [L, Pi.sub_apply] at h2 ⊢; exact h2⟩
  have h1 := (hbd s).1; rw [hinit0, mul_zero, zero_add] at h1
  have hD_nn : 0 ≤ ∫ p, ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hs_le : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hsT
  dsimp only [L, Pi.sub_apply] at h1 ⊢
  calc ∫ ω, ‖Z₁ s ω - Z₂ s ω‖ ^ 2 ∂P
      ≤ (3 * (s : ℝ) * (max 0 L_b) ^ 2 + 3 * (m : ℝ) * L_σ ^ 2) *
          ∫ p, ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) := h1
    _ ≤ (3 * (T : ℝ) * (max 0 L_b) ^ 2 + 12 * (m : ℝ) * L_σ ^ 2) *
          ∫ p, ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) := by
        gcongr; linarith [show (0 : ℝ) ≤ (m : ℝ) * L_σ ^ 2 by positivity]

omit [IsProbabilityMeasure P] hW_cont L_b L_σ hb_lip hσ_lip hX₀_meas hX₀_lp in
private lemma picard_iter_eq_init_add_sum_vec (N : ℕ) (t : ℝ≥0) (ω : Ω) :
    multidimLipschitzSDEIter ℱ W P hW b σ X₀ N t ω = X₀ ω + ∑ k ∈ Finset.range N,
      (multidimLipschitzSDEIter ℱ W P hW b σ X₀ (k + 1) t ω -
        multidimLipschitzSDEIter ℱ W P hW b σ X₀ k t ω) := by
  induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; abel

private lemma isStronglyPredictable_multidimLipschitzSDE :
    IsStronglyPredictable ℱ (multidimLipschitzSDE ℱ W P hW b σ X₀) := by
  let Y := multidimLipschitzSDEIter ℱ W P hW b σ X₀
  choose a_k d_k hY using isVectorMultiItoProcess_multidimLipschitzSDEIter hW hW_cont
    hb_lip hσ_lip hX₀_meas hX₀_lp
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact (isVectorMultiItoProcess_const_init_vec
      (hW := hW) hW_cont hX₀_meas hX₀_lp).isStronglyPredictable.add
    (StronglyMeasurable.tsum fun k ↦ (by
      have hk := (hY (k + 1)).sub hW_cont (hY k); rw [sub_self] at hk; exact hk :
        IsVectorMultiItoProcess ℱ W P hW (Y (k + 1) - Y k) 0 (a_k (k + 1) - a_k k)
          (d_k (k + 1) - d_k k)).isStronglyPredictable)

private lemma picard_horizon_data_vec (T : ℝ≥0) :
    let Y := multidimLipschitzSDEIter ℱ W P hW b σ X₀
    let X := multidimLipschitzSDE ℱ W P hW b σ X₀
    ∃ rem : ℕ → Ω → ℝ, (∀ N, MemLp (rem N) 2 P) ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun s ↦ X s ω) (Set.Icc 0 T)) ∧ MemLp (X T) 2 P ∧
      MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P) ∧
      (∀ᵐ ω ∂P, ∀ N : ℕ, 0 ≤ rem N ω ∧ ∀ s ∈ Set.Icc 0 T, ‖Y N s ω - X s ω‖ ≤ rem N ω) ∧
      Tendsto (fun N : ℕ ↦ ∫ ω, (rem N ω) ^ 2 ∂P) atTop (𝓝 0) := by
  intro Y X
  let Δ (k : ℕ) : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := Y (k + 1) - Y k
  choose a_k d_k hY using isVectorMultiItoProcess_multidimLipschitzSDEIter hW hW_cont
    hb_lip hσ_lip hX₀_meas hX₀_lp
  have hΔ (k : ℕ) : IsVectorMultiItoProcess ℱ W P hW (Δ k) 0 (a_k (k + 1) - a_k k)
      (d_k (k + 1) - d_k k) := by simpa only [Δ, sub_self] using (hY (k + 1)).sub hW_cont (hY k)
  let S (k : ℕ) (ω : Ω) : ℝ := sSup ((fun s ↦ ‖Δ k s ω‖) '' Set.Icc 0 T)
  have hSk_lp (k : ℕ) : MemLp (S k) 2 P := (hΔ k).memLp_sSup_norm_Icc hW_cont T
  let L : ℝ := 3 * (T : ℝ) * (max 0 L_b) ^ 2 + 12 * (m : ℝ) * L_σ ^ 2
  let C₀ : ℝ := ∫ ω, (S 0 ω) ^ 2 ∂P
  have hstep (k : ℕ) := multidimLipschitzSDEStep_sub_bounds hW hW_cont hb_lip hσ_lip
    hX₀_meas hX₀_lp ((hY (k + 1)).brownianIntegrable_coord hW_cont)
    ((hY k).brownianIntegrable_coord hW_cont) T
  have hdecay : ∀ k : ℕ,
      (∀ s ≤ T, ∫ ω, ‖Δ k s ω‖ ^ 2 ∂P ≤ C₀ * (L * (s : ℝ)) ^ k / (k.factorial : ℝ)) ∧
        ∫ ω, (S k ω) ^ 2 ∂P ≤ C₀ * (L * (T : ℝ)) ^ k / (k.factorial : ℝ) := by
    intro k; induction k with
    | zero =>
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact ⟨fun s hsT ↦ integral_mono_ae ((memLp_two_iff_integrable_sq_norm
        ((hΔ 0).memLp s).aestronglyMeasurable).mp ((hΔ 0).memLp s)) (hSk_lp 0).integrable_sq
        ((hΔ 0).ae_continuous.mono fun ω hω ↦ pow_le_pow_left₀ (norm_nonneg _)
          (le_csSup (isCompact_Icc.image hω.norm).bddAbove ⟨s, ⟨zero_le, hsT⟩, rfl⟩) 2), le_rfl⟩
    | succ k ih =>
      have hprod_le : ∀ s ≤ T, ∫ p, ‖Δ k p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) ≤
          C₀ * L ^ k * (s : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) := fun s hsT ↦ by
        have hΔ_tm := (memLp_two_iff_integrable_sq_norm
          ((hΔ k).memLp_timeMeasure hW_cont s).aestronglyMeasurable).mp
            ((hΔ k).memLp_timeMeasure hW_cont s)
        have hΔ_int : Integrable (fun u : ℝ≥0 ↦ ∫ ω, ‖Δ k u ω‖ ^ 2 ∂P) (timeMeasure s) :=
          hΔ_tm.integral_prod_left
        rw [integral_prod (fun p : ℝ≥0 × Ω ↦ ‖Δ k p.1 p.2‖ ^ 2) hΔ_tm,
          timeMeasure_eq_nnvolume_restrict]
        exact (integral_mono_ae (by simpa only [← timeMeasure_eq_nnvolume_restrict] using hΔ_int)
          ((((by fun_prop : Continuous fun u : ℝ≥0 ↦ (u : ℝ) ^ k).continuousOn
            (s := Set.Icc 0 s)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul
            (C₀ * L ^ k / (k.factorial : ℝ))) (by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
              exact (ih.1 u (hu.2.trans hsT)).trans_eq (by rw [mul_pow]; ring))).trans_eq
          (by rw [integral_const_mul, setIntegral_Ioc_coe_pow_nnvolume,
                Nat.factorial_succ, Nat.cast_mul]; ring)
      exact ⟨fun s hsT ↦ ((hstep k).1 s hsT).trans ((mul_le_mul_of_nonneg_left (hprod_le s hsT)
          (by positivity)).trans_eq (by rw [mul_pow, pow_succ']; ring)),
        ((hstep k).2).trans ((mul_le_mul_of_nonneg_left (hprod_le T le_rfl)
          (by positivity)).trans_eq (by rw [mul_pow, pow_succ']; ring))⟩
  have htsum_ne_top : (∑' k : ℕ, eLpNorm (S k) 2 P) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
    (tsum_le_tsum fun k ↦ eLpNorm_two_le_ofReal_sqrt_vec (hSk_lp k) (by positivity) (hdecay k).2)
    (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.sqrt_nonneg _)
          (summable_sqrt_mul_pow_div_factorial_vec C₀ (L * (T : ℝ))
            (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))]; exact ENNReal.ofReal_lt_top))
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let Stot (ω : Ω) : ℝ := ∑' k : ℕ, S k ω
  let g (k : ℕ) : Lp ℝ 2 P := (hSk_lp k).toLp (S k)
  have hg_ne_top : (∑' k : ℕ, ‖g k‖ₑ) ≠ ⊤ := by simpa only [g, Lp.eNorm_toLp] using htsum_ne_top
  have hStot_lp : MemLp Stot 2 P := (Lp.memLp (∑' k : ℕ, g k)).ae_eq (by
    filter_upwards [Lp.coeFn_tsum hg_ne_top,
      ae_all_iff.mpr fun k ↦ (hSk_lp k).coeFn_toLp] with ω h1 h2
    exact h1.trans (tsum_congr h2))
  have hae_env : ∀ᵐ ω ∂P, (∀ k : ℕ, Continuous (fun t ↦ Δ k t ω)) ∧
      (∀ k : ℕ, 0 ≤ S k ω ∧ ∀ s ∈ Set.Icc 0 T, ‖Δ k s ω‖ ≤ S k ω) ∧
      Summable (fun k : ℕ ↦ S k ω) := by
    filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ (hΔ k).ae_continuous,
      summable_norm_of_tsum_eLpNorm_ne_top one_le_two htsum_ne_top] with ω hc hsum_n
    have hS_props (k : ℕ) : 0 ≤ S k ω ∧ ∀ s ∈ Set.Icc 0 T, ‖Δ k s ω‖ ≤ S k ω := by
      have hbdd := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).image (hc k).norm).bddAbove
      exact ⟨(norm_nonneg (Δ k 0 ω)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩),
        fun s hs ↦ le_csSup hbdd ⟨s, hs, rfl⟩⟩
    exact ⟨hc, hS_props, hsum_n.congr fun k ↦ Real.norm_of_nonneg (hS_props k).1⟩
  let rem (N : ℕ) (ω : Ω) : ℝ := Stot ω - ∑ k ∈ Finset.range N, S k ω
  have hrem_lp (N : ℕ) : MemLp (rem N) 2 P :=
    hStot_lp.sub (memLp_finsetSum (Finset.range N) fun k _ ↦ hSk_lp k)
  have hae_rem : ∀ᵐ ω ∂P, ∀ N : ℕ, 0 ≤ rem N ω ∧ rem N ω ≤ Stot ω ∧
      ∀ s ∈ Set.Icc 0 T, ‖X s ω‖ ≤ ‖X₀ ω‖ + Stot ω ∧ ‖Y N s ω - X s ω‖ ≤ rem N ω := by
    filter_upwards [hae_env] with ω ⟨_, hS_bds, hS_sum⟩ N
    refine ⟨sub_nonneg.mpr (hS_sum.sum_le_tsum (Finset.range N) fun k _ ↦ (hS_bds k).1),
      sub_le_self _ (Finset.sum_nonneg fun k _ ↦ (hS_bds k).1), fun s hs ↦ ?_⟩
    have hΔ_le (k : ℕ) : ‖Δ k s ω‖ ≤ S k ω := (hS_bds k).2 s hs
    have hΔ_sum_n := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hΔ_le hS_sum
    refine ⟨(norm_add_le (X₀ ω) _).trans (add_le_add_right
      ((norm_tsum_le_tsum_norm hΔ_sum_n).trans (hΔ_sum_n.tsum_le_tsum hΔ_le hS_sum)) ‖X₀ ω‖), ?_⟩
    rw [norm_sub_rev, show X s ω - Y N s ω = ∑' k : ℕ, Δ (k + N) s ω by
        have hY_sum : Y N s ω = X₀ ω + ∑ k ∈ Finset.range N, Δ k s ω := by
          simpa only [Y, Δ, Pi.sub_apply] using picard_iter_eq_init_add_sum_vec hW N s ω
        rw [show X s ω = X₀ ω + ∑' k : ℕ, Δ k s ω from rfl, hY_sum,
          ← hΔ_sum_n.of_norm.sum_add_tsum_nat_add N, add_sub_add_left_eq_sub,
          add_sub_cancel_left],
      ← show ∑' k : ℕ, S (k + N) ω = rem N ω by
        dsimp only [rem, Stot]; linarith [hS_sum.sum_add_tsum_nat_add N]]
    exact (norm_tsum_le_tsum_norm ((summable_nat_add_iff (f := fun k ↦ ‖Δ k s ω‖) N).mpr
      hΔ_sum_n)).trans (((summable_nat_add_iff (f := fun k ↦ ‖Δ k s ω‖) N).mpr
      hΔ_sum_n).tsum_le_tsum (fun k ↦ hΔ_le (k + N))
      ((summable_nat_add_iff (f := fun k ↦ S k ω) N).mpr hS_sum))
  have hX_pred := isStronglyPredictable_multidimLipschitzSDE hW hW_cont hb_lip hσ_lip
    hX₀_meas hX₀_lp
  have hdom_lp : MemLp (fun ω ↦ ‖X₀ ω‖ + Stot ω) 2 P := hX₀_lp.norm.add hStot_lp
  refine ⟨rem, hrem_lp, hae_env.mono fun ω ⟨hc, hS_bds, hS_sum⟩ ↦
      continuousOn_const.add (continuousOn_tsum (fun k ↦ (hc k).continuousOn) hS_sum
        (fun k s hs ↦ (hS_bds k).2 s hs)),
    hdom_lp.mono ((hX_pred.stronglyAdapted T).mono (ℱ.le T)).aestronglyMeasurable
      (hae_rem.mono fun ω hω ↦ by
        have hb0 := (hω 0).2.2 T ⟨zero_le, le_rfl⟩
        rw [Real.norm_of_nonneg ((norm_nonneg (X T ω)).trans hb0.1)]; exact hb0.1),
    (hdom_lp.comp_snd (timeMeasure T)).mono
      (hX_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable (by
        filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (by
            rw [timeMeasure_eq_nnvolume_restrict]
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2),
          Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hae_rem] with p hp1 hp2
        have hb0 := (hp2 0).2.2 p.1 ⟨zero_le, hp1⟩
        rw [Function.uncurry_apply_pair, Real.norm_of_nonneg ((norm_nonneg _).trans hb0.1)]
        exact hb0.1),
    hae_rem.mono fun ω hω N ↦ ⟨(hω N).1, fun s hs ↦ ((hω N).2.2 s hs).2⟩, ?_⟩
  have hlim := tendsto_integral_of_dominated_convergence (F := fun N ω ↦ (rem N ω) ^ 2)
    (f := fun _ ↦ (0 : ℝ)) (bound := fun ω ↦ (Stot ω) ^ 2)
    (fun N ↦ (hrem_lp N).integrable_sq.aestronglyMeasurable) hStot_lp.integrable_sq
    (fun N ↦ hae_rem.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hω N).1 (hω N).2.1 2)
    (hae_env.mono fun ω ⟨_, _, hS_sum⟩ ↦ by
      dsimp only [rem, Stot]
      simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        ((tendsto_const_nhds (x := ∑' k : ℕ, S k ω)).sub hS_sum.hasSum.tendsto_sum_nat).pow 2)
  simpa only [integral_zero] using hlim

/-- **Global strong existence and Picard convergence** for multivariate globally Lipschitz Itô
SDEs: `multidimLipschitzSDE ℱ W P hW b σ X₀` is a strong $L^2$ solution
(`IsMultidimItoSDESolution`) and, on every compact horizon `[0, T]`, the Picard iterates
converge to it in running-supremum $L^2(P)$ norm. -/
theorem isMultidimItoSDESolution_multidimLipschitzSDE_and_tendsto :
    IsMultidimItoSDESolution ℱ W P hW b σ (multidimLipschitzSDE ℱ W P hW b σ X₀) X₀ ∧
      ∀ T : ℝ≥0, Tendsto (fun N : ℕ ↦
        ∫ ω, (sSup ((fun s ↦ ‖multidimLipschitzSDEIter ℱ W P hW b σ X₀ N s ω -
          multidimLipschitzSDE ℱ W P hW b σ X₀ s ω‖) '' Set.Icc 0 T)) ^ 2 ∂P) atTop (𝓝 0) := by
  let Y := multidimLipschitzSDEIter ℱ W P hW b σ X₀
  let X := multidimLipschitzSDE ℱ W P hW b σ X₀
  choose _ _ hY using isVectorMultiItoProcess_multidimLipschitzSDEIter hW hW_cont
    hb_lip hσ_lip hX₀_meas hX₀_lp
  have hX_pred := isStronglyPredictable_multidimLipschitzSDE hW hW_cont hb_lip hσ_lip
    hX₀_meas hX₀_lp
  have hdata (T : ℝ≥0) := picard_horizon_data_vec hW hW_cont hb_lip hσ_lip hX₀_meas hX₀_lp T
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
    filter_upwards [ae_all_iff.mpr fun K : ℕ ↦ (hdata (K : ℝ≥0)).choose_spec.2.1] with ω hω
    exact continuous_iff_continuousAt.mpr fun t ↦ let ⟨K, hK⟩ := exists_nat_gt t
      (hω K).continuousAt (Filter.mem_of_superset (Iic_mem_nhds hK) fun s hs ↦ ⟨zero_le, hs⟩)
  have hX_bi (i : Fin d) :=
    forall_brownianIntegrable_ofLp_iff.mpr ⟨hX_pred, fun T ↦ (hdata T).choose_spec.2.2.2.1⟩ i
  have hsol : IsMultidimItoSDESolution ℱ W P hW b σ X X₀ := by
    let Z := multidimLipschitzSDEStep ℱ W P hW b σ X₀ X
    have hZ_proc := isVectorMultiItoProcess_multidimLipschitzSDEStep hW hW_cont hb_lip hσ_lip
      hX₀_meas hX₀_lp hX_bi
    have hXZ_ae (t : ℝ≥0) : X t =ᵐ[P] Z t := by
      obtain ⟨rem, hrem_lp, _, hXt_lp, hX_tm_lp, hae_rem, hrem_lim⟩ := hdata t
      let L : ℝ := 3 * (t : ℝ) * (max 0 L_b) ^ 2 + 12 * (m : ℝ) * L_σ ^ 2
      have hsq_int {f g : Ω → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :=
        (memLp_two_iff_integrable_sq_norm (hf.sub hg).aestronglyMeasurable).mp (hf.sub hg)
      have hlim0 : Tendsto (fun N ↦ 2 * ∫ ω, (rem (N + 1) ω) ^ 2 ∂P +
          (2 * L * (t : ℝ)) * ∫ ω, (rem N ω) ^ 2 ∂P) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero, add_zero] using
          ((hrem_lim.comp (tendsto_add_atTop_nat 1)).const_mul 2).add
            (hrem_lim.const_mul (2 * L * (t : ℝ)))
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (hsq_int hXt_lp (hZ_proc.memLp t))).mp (le_antisymm
          (le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 (.of_forall fun N ↦ by
            dsimp only
            have hYN1_int := hsq_int hXt_lp ((hY (N + 1)).memLp t)
            have hY1Z_int := hsq_int ((hY (N + 1)).memLp t) (hZ_proc.memLp t)
            have hrem_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (rem N p.2) ^ 2)
                ((timeMeasure t).prod P) := ((hrem_lp N).comp_snd (timeMeasure t)).integrable_sq
            have hdiff_lp := ((hY N).memLp_timeMeasure hW_cont t).sub hX_tm_lp
            have htri : ∫ ω, ‖X t ω - Z t ω‖ ^ 2 ∂P ≤
                2 * ∫ ω, ‖X t ω - Y (N + 1) t ω‖ ^ 2 ∂P +
                  2 * ∫ ω, ‖Y (N + 1) t ω - Z t ω‖ ^ 2 ∂P := by
              refine (integral_mono_ae (hsq_int hXt_lp (hZ_proc.memLp t))
                ((hYN1_int.const_mul 2).add (hY1Z_int.const_mul 2)) (.of_forall fun ω ↦ by
                  dsimp only [Pi.add_apply, Pi.sub_apply]
                  have hsq := pow_le_pow_left₀ (norm_nonneg _)
                    (norm_sub_le_norm_sub_add_norm_sub (X t ω) (Y (N + 1) t ω) (Z t ω)) 2
                  nlinarith [sq_nonneg (‖X t ω - Y (N + 1) t ω‖ -
                    ‖Y (N + 1) t ω - Z t ω‖)])).trans_eq ?_
              dsimp only [Pi.add_apply]; rw [integral_add (hYN1_int.const_mul 2)
                (hY1Z_int.const_mul 2), integral_const_mul, integral_const_mul]
              dsimp only [Pi.sub_apply]
            have hprod_le : ∫ p, ‖(Function.uncurry (Y N) - Function.uncurry X) p‖ ^ 2 ∂
                ((timeMeasure t).prod P) ≤ (t : ℝ) * ∫ ω, (rem N ω) ^ 2 ∂P :=
              (integral_mono_ae ((memLp_two_iff_integrable_sq_norm
                hdiff_lp.aestronglyMeasurable).mp hdiff_lp) hrem_prod (by
                  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (by
                      rw [timeMeasure_eq_nnvolume_restrict]
                      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2),
                    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hae_rem]
                    with p hp1 hp2
                  exact pow_le_pow_left₀ (norm_nonneg _) ((hp2 N).2 p.1 ⟨zero_le, hp1⟩) 2)).trans_eq
                (by rw [integral_prod (fun p : ℝ≥0 × Ω ↦ (rem N p.2) ^ 2) hrem_prod]; dsimp only
                    rw [integral_const, smul_eq_mul, Measure.real, timeMeasure_univ,
                      ENNReal.coe_toReal])
            have h1 := integral_mono_ae hYN1_int (hrem_lp (N + 1)).integrable_sq
              (hae_rem.mono fun ω hω ↦ by
                dsimp only [Pi.sub_apply]; rw [norm_sub_rev]
                exact pow_le_pow_left₀ (norm_nonneg _) ((hω (N + 1)).2 t ⟨zero_le, le_rfl⟩) 2)
            have h2 := ((multidimLipschitzSDEStep_sub_bounds hW hW_cont hb_lip hσ_lip hX₀_meas
              hX₀_lp ((hY N).brownianIntegrable_coord hW_cont) hX_bi t).1 t le_rfl).trans
              (mul_le_mul_of_nonneg_left hprod_le (by positivity))
            have h1' : ∫ ω, ‖X t ω - Y (N + 1) t ω‖ ^ 2 ∂P ≤ ∫ ω, (rem (N + 1) ω) ^ 2 ∂P := h1
            have h2' : ∫ ω, ‖Y (N + 1) t ω - Z t ω‖ ^ 2 ∂P ≤
                L * ((t : ℝ) * ∫ ω, (rem N ω) ^ 2 ∂P) := h2
            change ∫ ω, ‖X t ω - Z t ω‖ ^ 2 ∂P ≤ _
            linarith))
          (integral_nonneg fun _ ↦ sq_nonneg _))] with ω hω
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))
    intro i; rw [isMultiItoProcess_iff]
    refine ⟨(hZ_proc i).stronglyMeasurable_init, (hZ_proc i).memLp_init,
      (isStronglyPredictable_euclidean_iff.mp hX_pred) i,
      (ae_continuous_euclidean_iff.mp hX_cont) i,
      fun t ↦ (memLp_two_euclidean_iff.mp (hdata t).choose_spec.2.2.1) i,
      (hZ_proc i).brownianIntegrable_drift, (hZ_proc i).brownianIntegrable_diff, fun t ↦
        EventuallyEq.trans
          ((hXZ_ae t).mono fun ω hω ↦ congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hω)
          ((hZ_proc i).ae_eq t)⟩
  refine ⟨hsol, fun T ↦ ?_⟩
  obtain ⟨rem, hrem_lp, _, _, _, hae_rem, hrem_lim⟩ := hdata T
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrem_lim
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun N ↦ ?_
  have hYX_proc := (hY N).sub hW_cont hsol.isVectorMultiItoProcess
  refine integral_mono_ae (hYX_proc.memLp_sSup_norm_Icc hW_cont T).integrable_sq
    (hrem_lp N).integrable_sq (by
      filter_upwards [hYX_proc.ae_continuous, hae_rem] with ω hωc hωr
      dsimp only [Pi.sub_apply] at hωc ⊢
      exact pow_le_pow_left₀ ((norm_nonneg (Y N 0 ω - X 0 ω)).trans
        (le_csSup ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).image hωc.norm).bddAbove
          ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩))
        (csSup_le ⟨‖Y N 0 ω - X 0 ω‖, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩
          fun _ ⟨s, hs, hsu⟩ ↦ hsu ▸ (hωr N).2 s hs) 2)

/-- **Global strong existence** for multivariate globally Lipschitz Itô SDEs:
`multidimLipschitzSDE ℱ W P hW b σ X₀` satisfies `IsMultidimItoSDESolution ℱ W P hW b σ · X₀`. -/
theorem isMultidimItoSDESolution_multidimLipschitzSDE :
    IsMultidimItoSDESolution ℱ W P hW b σ (multidimLipschitzSDE ℱ W P hW b σ X₀) X₀ :=
  (isMultidimItoSDESolution_multidimLipschitzSDE_and_tendsto hW hW_cont hb_lip hσ_lip
    hX₀_meas hX₀_lp).1

/-- On every compact horizon `[0, T]`, the Picard iterates `multidimLipschitzSDEIter ... N`
converge to `multidimLipschitzSDE` in running-supremum $L^2(P)$ norm. -/
theorem tendsto_integral_sq_sSup_norm_multidimLipschitzSDEIter_sub (T : ℝ≥0) :
    Tendsto (fun N : ℕ ↦
      ∫ ω, (sSup ((fun s ↦ ‖multidimLipschitzSDEIter ℱ W P hW b σ X₀ N s ω -
        multidimLipschitzSDE ℱ W P hW b σ X₀ s ω‖) '' Set.Icc 0 T)) ^ 2 ∂P) atTop (𝓝 0) :=
  (isMultidimItoSDESolution_multidimLipschitzSDE_and_tendsto hW hW_cont hb_lip hσ_lip
    hX₀_meas hX₀_lp).2 T

/-- **Existential global strong well-posedness** of multivariate globally Lipschitz Itô SDEs:
there exists a strong $L^2$ solution `X` of
$dX_t = b(X_t)\,dt + \sum_{j=1}^m \sigma_j(X_t)\,dW^{(j)}_t$, $X_0 = X_0$, and any other strong
$L^2$ solution `X'` with `X₀' =ᵐ[P] X₀` is indistinguishable from `X`. -/
theorem exists_isMultidimItoSDESolution :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsMultidimItoSDESolution ℱ W P hW b σ X X₀ ∧
        ∀ (X₀' : Ω → EuclideanSpace ℝ (Fin d)) (X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
          X₀' =ᵐ[P] X₀ → IsMultidimItoSDESolution ℱ W P hW b σ X' X₀' → X' ≡ᵐ[P] X :=
  ⟨multidimLipschitzSDE ℱ W P hW b σ X₀,
    isMultidimItoSDESolution_multidimLipschitzSDE hW hW_cont hb_lip hσ_lip hX₀_meas hX₀_lp,
    fun _ _ hX₀' hX' ↦ hX'.indist_of_ae_eq_init hW_cont hb_lip hσ_lip hX₀'
      (isMultidimItoSDESolution_multidimLipschitzSDE hW hW_cont hb_lip hσ_lip hX₀_meas hX₀_lp)⟩

end PicardProofs
end MultidimPicard

/-! ### 5. Domain-Authentic Positive and Sharpness Witnesses -/

section Witnesses

/-- **Nonlinear 2D synchronous-coupling contraction witness**: on `MultiWienerSpace (Fin 2)` with
state space `EuclideanSpace ℝ (Fin 2)`, the nonlinear drift
$b(x) = (-2 x_0 + \sin x_1, -2 x_1)^\top$ and diagonal multiplicative dispersion
$\sigma_0(x) = (x_0 / 2, 0)^\top$, $\sigma_1(x) = (0, x_1 / 2)^\top$ admit Picard strong
solutions $X, Y$ starting from $(1, 0)^\top$ and $(0, 1)^\top$ whose mean-square separation
satisfies $\mathbb{E}[\|X_t - Y_t\|^2] \le 2 e^{-2 t}$ for all $t \ge 0$. -/
theorem exists_multidimItoSDESolution_contraction_fin_two :
    let ℱ := multiWienerFiltration (Fin 2); let W := multiWienerCoord (κ := Fin 2)
    let P := multiWienerMeasure (Fin 2)
    let hW := fun k : Fin 2 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) k
    let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![(-2) * x.ofLp 0 + Real.sin (x.ofLp 1), (-2) * x.ofLp 1]
    let σ : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      Fin.cons (fun x ↦ WithLp.toLp 2 ![x.ofLp 0 / 2, 0])
        (Fin.cons (fun x ↦ WithLp.toLp 2 ![0, x.ofLp 1 / 2]) finZeroElim)
    let ξ₀ : MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    let η₀ : MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 1]
    ∃ X Y : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsMultidimItoSDESolution ℱ W P hW b σ X ξ₀ ∧
      IsMultidimItoSDESolution ℱ W P hW b σ Y η₀ ∧
      ∀ t : ℝ≥0, ∫ ω, ‖X t ω - Y t ω‖ ^ 2 ∂P ≤ 2 * Real.exp (-2 * (t : ℝ)) := by
  intro ℱ W P hW b σ ξ₀ η₀
  have hW_cont : ∀ k : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    fun _ ↦ .of_forall (continuous_multiWienerCoord _)
  have hcoord (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ ^ 2 = (z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hsin_sq (u v : ℝ) : (Real.sin u - Real.sin v) ^ 2 ≤ (u - v) ^ 2 :=
    sq_abs (Real.sin u - Real.sin v) ▸ sq_abs (u - v) ▸
      pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_sub_sin_le u v) 2
  have hquad (x y : EuclideanSpace ℝ (Fin 2)) :
      2 * ⟪b x - b y, x - y⟫_ℝ + ∑ j : Fin 2, ‖σ j x - σ j y‖ ^ 2 ≤ (-2) * 1 * ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, hcoord]
    simp only [Fin.sum_univ_two, hcoord, WithLp.ofLp_sub, Pi.sub_apply, b, σ, Fin.cons_zero,
      Fin.cons_one, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    nlinarith [hsin_sq (x.ofLp 1) (y.ofLp 1),
      sq_nonneg (x.ofLp 0 - y.ofLp 0 - (Real.sin (x.ofLp 1) - Real.sin (y.ofLp 1)))]
  have hb_lip : ∀ x y, ‖b x - b y‖ ≤ 3 * ‖x - y‖ := fun x y ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg _))]
    refine Real.sqrt_le_sqrt ?_
    rw [hcoord, mul_pow, hcoord]; simp only [WithLp.ofLp_sub, Pi.sub_apply, b,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [hsin_sq (x.ofLp 1) (y.ofLp 1),
      sq_nonneg (x.ofLp 0 - y.ofLp 0 - (Real.sin (x.ofLp 1) - Real.sin (y.ofLp 1)))]
  have hσ_lip : ∀ x y, ∑ j : Fin 2, ‖σ j x - σ j y‖ ^ 2 ≤ (1 / 2) ^ 2 * ‖x - y‖ ^ 2 := fun x y ↦ by
    rw [hcoord]; simp only [Fin.sum_univ_two, hcoord, WithLp.ofLp_sub, Pi.sub_apply, σ,
      Fin.cons_zero, Fin.cons_one, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; linarith
  let sol (v : EuclideanSpace ℝ (Fin 2)) := isMultidimItoSDESolution_multidimLipschitzSDE
    hW hW_cont hb_lip hσ_lip (X₀ := fun _ ↦ v) stronglyMeasurable_const (memLp_const v)
  have hinit2 : ∫ ω, ‖ξ₀ ω - η₀ ω‖ ^ 2 ∂P = 2 := by
    simp_rw [show ∀ ω, ‖ξ₀ ω - η₀ ω‖ ^ 2 = 2 from fun ω ↦ by
      rw [hcoord]; dsimp only [ξ₀, η₀]; simp only [WithLp.ofLp_sub]; norm_num]
    rw [integral_const, smul_eq_mul, Measure.real, measure_univ]; norm_num
  refine ⟨_, _, sol _, sol _, fun t ↦ ((sol _).integral_norm_sq_sub_le_of_monotone hW_cont
    (sol _) isCrossOrthogonalBrownian_multiWienerCoord (β := 1) hquad t).trans_eq
    (by rw [hinit2, mul_one, mul_comm])⟩

/-- **Sharpness witness for cross-orthogonality in the vector Itô norm-squared formula**: on
`MultiWienerSpace (Fin 1)` with duplicate Brownian drivers $W^{(0)} = W^{(1)} = B$, zero drift
$a \equiv 0$, and constant unit dispersion $b^{(0)} = b^{(1)} = (1) \in \mathbb{R}^1$, the process
$X_t = (2 B_t)$ is a vector $L^2$ multi-Brownian Itô process starting at $0$ whose time-$1$ mean
square equals $4$, whereas the cross-orthogonal formula predicts $2$. -/
theorem exists_not_integral_norm_sq_sub_eq_without_crossOrthogonal :
    let ℱ := multiWienerFiltration (Fin 1); let P := multiWienerMeasure (Fin 1)
    let B := multiWienerCoord (κ := Fin 1) 0; let W : Fin 2 → ℝ≥0 → _ → ℝ := fun _ ↦ B
    let hW : ∀ k : Fin 2, IsFilteredPreBrownianReal ℱ (W k) P :=
      fun _ ↦ isFilteredPreBrownianReal_multiWienerCoord 0
    let b : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ ↦ WithLp.toLp 2 ![1]
    let X : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t ω ↦ WithLp.toLp 2 ![2 * B t ω]
    IsVectorMultiItoProcess ℱ W P hW X 0 0 b ∧
      (∫ ω, ‖X 1 ω‖ ^ 2 ∂P) -
          (∫ ω, ‖(0 : MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1)) ω‖ ^ 2 ∂P) ≠
        ∫ s in Set.Ioc 0 (1 : ℝ≥0),
          (2 * ∫ ω,
              ⟪X s ω, (0 : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1)) s ω⟫_ℝ ∂P +
            ∑ j : Fin 2, ∫ ω, ‖b j s ω‖ ^ 2 ∂P) ∂nnvolume := by
  intro ℱ P B W hW b X
  let hB : IsFilteredPreBrownianReal ℱ B P := isFilteredPreBrownianReal_multiWienerCoord 0
  have hB_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) := .of_forall (continuous_multiWienerCoord 0)
  have hbi1 : BrownianIntegrable ℱ P (fun _ _ ↦ (1 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hI1 := hB.itoIntegral_one_indist hB_cont
  refine ⟨fun i ↦ by
    fin_cases i; rw [isMultiItoProcess_iff]
    refine ⟨stronglyMeasurable_zero, memLp_const 0,
      (StronglyAdapted.isStronglyPredictable_of_continuous (fun t ↦
        (adapted_multiWienerCoord (κ := Fin 1) 0 t).stronglyMeasurable)
        (continuous_multiWienerCoord 0)).const_mul 2,
      .of_forall fun ω ↦ (continuous_multiWienerCoord (κ := Fin 1) 0 ω).const_mul 2,
      fun t ↦ (by simpa only [ENNReal.coe_ofNat, multiWienerCoord_zero, sub_zero] using
        memLp_sub_multiWienerCoord (κ := Fin 1) 0 (zero_le : (0 : ℝ≥0) ≤ t) 2 :
          MemLp (B t) 2 P).const_mul 2,
      by simpa only [Pi.zero_apply, WithLp.ofLp_zero] using
        ((brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, memLp_const 0⟩),
      fun _ ↦ by simpa only [b, WithLp.ofLp_toLp, Matrix.cons_val_fin_one] using hbi1, fun t ↦ ?_⟩
    filter_upwards [hI1.ae_eq_eval t] with ω hω
    have hω' : hB.itoIntegral (fun _ _ ↦ (1 : ℝ)) t ω = B t ω := hω
    rw [Fin.sum_univ_two]; change 2 * B t ω = 0 + (∫ _ in Set.Ioc 0 t, (0 : ℝ) ∂nnvolume) +
      (hB.itoIntegral (fun _ _ ↦ (1 : ℝ)) t ω + hB.itoIntegral (fun _ _ ↦ (1 : ℝ)) t ω)
    rw [hω', integral_zero]; ring, ?_⟩
  have hnorm1 (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ ^ 2 = (z.ofLp 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have hB1 : ∫ ω, (B 1 ω) ^ 2 ∂P = 1 := by
    have hbi1' : BrownianIntegrable ℱ P (1 : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ) := hbi1
    rw [← integral_congr_ae ((hI1.ae_eq_eval 1).mono fun ω hω ↦ congrArg (· ^ 2) hω),
      hB.integral_sq_itoIntegral hB_cont hbi1' 1,
      show (fun p : ℝ≥0 × MultiWienerSpace (Fin 1) ↦
        ((1 : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ) p.1 p.2) ^ 2) = fun _ ↦ (1 : ℝ) by ext; simp]
    simp only [integral_const, smul_eq_mul, mul_one, Measure.real, ← Set.univ_prod_univ,
      Measure.prod_prod, timeMeasure_univ, measure_univ]; norm_num
  rw [show ∫ ω, ‖X 1 ω‖ ^ 2 ∂P = 4 by
      dsimp only [X]; simp_rw [hnorm1, Matrix.cons_val_fin_one, mul_pow]
      rw [integral_const_mul, hB1]; norm_num,
    show ∫ s in Set.Ioc 0 (1 : ℝ≥0), (2 * ∫ ω,
          ⟪X s ω, (0 : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1)) s ω⟫_ℝ ∂P +
        ∑ j : Fin 2, ∫ ω, ‖b j s ω‖ ^ 2 ∂P) ∂nnvolume = 2 by
      dsimp only [b]; simp_rw [Pi.zero_apply, inner_zero_right, integral_zero, mul_zero,
        zero_add, hnorm1, Matrix.cons_val_fin_one, integral_const, smul_eq_mul, Measure.real,
        measure_univ, ENNReal.toReal_one]
      rw [← timeMeasure_eq_nnvolume_restrict, timeMeasure_univ, ENNReal.coe_toReal,
        NNReal.coe_one]; norm_num]
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, sub_zero]; norm_num

end Witnesses
end ProbabilityTheory
