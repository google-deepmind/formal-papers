/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.FormalOperator
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Measure-Weighted Graph Laplacians, Kernel Invariance, Perturbation Bounds, and Grid Graphs

This module develops measure-weighted graph Laplacians
$(L_{w, \mu} x)(p) = \mu(p)^{-1} \sum_q w(p, q)\,(x(p) - x(q))$ built on
`WeightedGraph.formalLaplacian` and `WeightedGraph.IsGraphWeight`, together with continuous linear
realizations on `EuclideanSpace ℝ P` (`PiLp 2`) and `PiLp 1 (fun _ : P ↦ ℝ)`, distance- and
intensity-based graph weights, Dirichlet energy and kernel invariance characterizations, induced
$\ell^1$ and operator-norm perturbation bounds, and connectivity, degree, and neighbor-existence
results for two-dimensional finite grids `Fin H × Fin W`.

## Main declarations

- **Measure-weighted graph Laplacian**: `WeightedGraph.measureLaplacian`,
  `WeightedGraph.measureLaplacian_eq_inv_mul_sum`, `WeightedGraph.measureLaplacian_add`,
  `WeightedGraph.measureLaplacian_add_of_finite`, `WeightedGraph.measureLaplacianLinearMap`,
  `WeightedGraph.measureLaplacianCLM`, `WeightedGraph.measureLaplacianToL1`,
  `WeightedGraph.norm_measureLaplacianToL1_apply`,
  `WeightedGraph.ker_measureLaplacianToL1_eq_ker_measureLaplacianCLM`.
- **Distance and intensity graph weights**: `WeightedGraph.distanceWeight`,
  `WeightedGraph.isGraphWeight_distanceWeight`, `WeightedGraph.intensityWeight`,
  `WeightedGraph.isGraphWeight_intensityWeight`, `WeightedGraph.intensityWeight_pos_iff_of_pos`,
  `WeightedGraph.supportGraph_intensityWeight_eq_of_pos`.
- **Dirichlet energy and kernel characterization**:
  `WeightedGraph.sum_mul_measureLaplacian_eq_half_sum_mul`,
  `WeightedGraph.sum_mul_measureLaplacian_eq_half_sum_sq`,
  `WeightedGraph.measureLaplacian_eq_zero_iff_eq_of_pos`,
  `WeightedGraph.measureLaplacian_eq_zero_iff_eq_of_reachable`,
  `WeightedGraph.ker_measureLaplacianCLM_eq_of_pos_iff`,
  `WeightedGraph.ker_measureLaplacianToL1_eq_of_pos_iff`,
  `WeightedGraph.mem_ker_measureLaplacianCLM_iff_const_of_connected`,
  `WeightedGraph.mem_ker_measureLaplacianToL1_iff_const_of_connected`,
  `WeightedGraph.ker_measureLaplacianCLM_eq_span_ones_of_connected`,
  `WeightedGraph.ker_measureLaplacianToL1_eq_span_ones_of_connected`.
- **Perturbation bounds**: `WeightedGraph.norm_measureLaplacianToL1_sub_apply_le`,
  `WeightedGraph.norm_measureLaplacianToL1_sub_le`.
- **Two-dimensional grid weights, connectivity, and degree bounds**:
  `WeightedGraph.gridLInfDist`, `WeightedGraph.gridL1Dist`, `WeightedGraph.indicatorIocWeight`,
  `WeightedGraph.isGraphWeight_indicatorIocWeight`,
  `WeightedGraph.isGraphWeight_indicatorIocWeight_gridLInf`,
  `WeightedGraph.isGraphWeight_indicatorIocWeight_gridL1`,
  `WeightedGraph.connected_supportGraph_gridLInf`, `WeightedGraph.connected_supportGraph_gridL1`,
  `WeightedGraph.card_support_gridLInf_le`, `WeightedGraph.card_support_gridL1_le`,
  `WeightedGraph.exists_gridLInf_neighbor`, `WeightedGraph.exists_gridL1_neighbor`.
- **Nontrivial witnesses**: `WeightedGraph.exists_connected_measureLaplacian_kernel_witness_fin2`,
  `WeightedGraph.exists_disconnected_measureLaplacian_nonconst_ker_fin2`.

## References

* Davide Bianchi, Davide Evangelista, Stefano Aleotti, Marco Donatelli, Elena Loli Piccolomini,
  et al., *A data-dependent regularization method based on the graph Laplacian*,
  arXiv:2312.16936 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace WeightedGraph

/-! ### Measure-Weighted Graph Laplacian -/

section MeasureLaplacian

variable {P : Type*}

/-- The measure-weighted graph Laplacian
$(L_{w, \mu} x)(p) = \mu(p)^{-1} \sum_{q \in P} w(p, q)\,(x(p) - x(q))$, defined as the vertex-wise
rescaling of `formalLaplacian` by $(\mu(p))^{-1}$. -/
noncomputable def measureLaplacian (w : P → P → ℝ) (μ : P → ℝ) (x : P → ℝ) (p : P) : ℝ :=
  (μ p)⁻¹ * formalLaplacian w x p

lemma measureLaplacian_def (w : P → P → ℝ) (μ : P → ℝ) (x : P → ℝ) (p : P) :
    measureLaplacian w μ x p = (μ p)⁻¹ * formalLaplacian w x p := rfl

@[simp, grind =] lemma measureLaplacian_zero (w : P → P → ℝ) (μ : P → ℝ) (p : P) :
    measureLaplacian w μ 0 p = 0 := by simp [measureLaplacian_def]

@[simp] lemma measureLaplacian_const (w : P → P → ℝ) (μ : P → ℝ) (c : ℝ) (p : P) :
    measureLaplacian w μ (fun _ ↦ c) p = 0 := by simp [measureLaplacian_def]

lemma measureLaplacian_add {w : P → P → ℝ} (hw : IsGraphWeight w) (μ : P → ℝ) {x y : P → ℝ}
    (hx : InFormalDomain w x) (hy : InFormalDomain w y) (p : P) :
    measureLaplacian w μ (x + y) p = measureLaplacian w μ x p + measureLaplacian w μ y p := by
  rw [measureLaplacian_def, measureLaplacian_def, measureLaplacian_def,
    formalLaplacian_add hw hx hy, mul_add]

lemma measureLaplacian_smul (w : P → P → ℝ) (μ : P → ℝ) (c : ℝ) (x : P → ℝ) (p : P) :
    measureLaplacian w μ (c • x) p = c * measureLaplacian w μ x p := by
  rw [measureLaplacian_def, measureLaplacian_def, formalLaplacian_smul]; ring

lemma measureLaplacian_neg (w : P → P → ℝ) (μ : P → ℝ) (x : P → ℝ) (p : P) :
    measureLaplacian w μ (-x) p = -measureLaplacian w μ x p := by
  rw [measureLaplacian_def, measureLaplacian_def, formalLaplacian_neg, mul_neg]

lemma measureLaplacian_sub {w : P → P → ℝ} (hw : IsGraphWeight w) (μ : P → ℝ) {x y : P → ℝ}
    (hx : InFormalDomain w x) (hy : InFormalDomain w y) (p : P) :
    measureLaplacian w μ (x - y) p = measureLaplacian w μ x p - measureLaplacian w μ y p := by
  rw [measureLaplacian_def, measureLaplacian_def, measureLaplacian_def,
    formalLaplacian_sub hw hx hy, mul_sub]

/-- On a finite vertex set $P$, the measure-weighted graph Laplacian evaluates to the finite sum
$\mu(p)^{-1} \sum_{q \in P} w(p, q)\,(x(p) - x(q))$. -/
theorem measureLaplacian_eq_inv_mul_sum [Fintype P] (w : P → P → ℝ) (μ : P → ℝ)
    (x : P → ℝ) (p : P) :
    measureLaplacian w μ x p = (μ p)⁻¹ * ∑ q : P, w p q * (x p - x q) := by
  rw [measureLaplacian_def, formalLaplacian_def, tsum_fintype]

lemma measureLaplacian_add_of_finite [Finite P] (w : P → P → ℝ) (μ : P → ℝ)
    (x y : P → ℝ) (p : P) :
    measureLaplacian w μ (x + y) p = measureLaplacian w μ x p + measureLaplacian w μ y p := by
  have : Fintype P := Fintype.ofFinite P
  rw [measureLaplacian_eq_inv_mul_sum, measureLaplacian_eq_inv_mul_sum,
    measureLaplacian_eq_inv_mul_sum, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring

lemma measureLaplacian_sub_of_finite [Finite P] (w : P → P → ℝ) (μ : P → ℝ)
    (x y : P → ℝ) (p : P) :
    measureLaplacian w μ (x - y) p = measureLaplacian w μ x p - measureLaplacian w μ y p := by
  rw [sub_eq_add_neg, measureLaplacian_add_of_finite, measureLaplacian_neg, sub_eq_add_neg]

/-- The measure-weighted graph Laplacian on a finite vertex set $P$ as an $\mathbb{R}$-linear
map $(P \to \mathbb{R}) \to_\mathbb{R} (P \to \mathbb{R})$. -/
noncomputable def measureLaplacianLinearMap [Finite P] (w : P → P → ℝ) (μ : P → ℝ) :
    (P → ℝ) →ₗ[ℝ] (P → ℝ) where
  toFun := measureLaplacian w μ
  map_add' x y := funext fun p ↦ measureLaplacian_add_of_finite w μ x y p
  map_smul' c x := funext fun p ↦ measureLaplacian_smul w μ c x p

lemma measureLaplacianLinearMap_def [Finite P] (w : P → P → ℝ) (μ : P → ℝ) (x : P → ℝ) :
    measureLaplacianLinearMap w μ x = measureLaplacian w μ x := rfl

@[simp, grind =] lemma measureLaplacianLinearMap_apply [Finite P] (w : P → P → ℝ) (μ : P → ℝ)
    (x : P → ℝ) (p : P) :
    measureLaplacianLinearMap w μ x p = measureLaplacian w μ x p := rfl

end MeasureLaplacian

section FintypeLaplacian

variable {P : Type*} [Fintype P]

/-- The measure-weighted graph Laplacian on a finite vertex set $P$ as a continuous linear
endomorphism of `EuclideanSpace ℝ P`. -/
noncomputable def measureLaplacianCLM (w : P → P → ℝ) (μ : P → ℝ) :
    EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ P :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 (measureLaplacian w μ (WithLp.ofLp x))
      map_add' x y := by
        ext p; exact measureLaplacian_add_of_finite w μ (WithLp.ofLp x) (WithLp.ofLp y) p
      map_smul' c x := by
        ext p; exact measureLaplacian_smul w μ c (WithLp.ofLp x) p }

lemma measureLaplacianCLM_def (w : P → P → ℝ) (μ : P → ℝ) (x : EuclideanSpace ℝ P) :
    measureLaplacianCLM w μ x = WithLp.toLp 2 (measureLaplacian w μ (WithLp.ofLp x)) := rfl

@[simp, grind =] lemma measureLaplacianCLM_apply (w : P → P → ℝ) (μ : P → ℝ)
    (x : EuclideanSpace ℝ P) (p : P) :
    measureLaplacianCLM w μ x p = measureLaplacian w μ (WithLp.ofLp x) p := rfl

/-- The measure-weighted graph Laplacian on a finite vertex set $P$ as a continuous linear map
from `EuclideanSpace ℝ P` ($\ell^2$) to `PiLp 1 (fun _ : P ↦ ℝ)` ($\ell^1$). -/
noncomputable def measureLaplacianToL1 (w : P → P → ℝ) (μ : P → ℝ) :
    EuclideanSpace ℝ P →L[ℝ] PiLp 1 (fun _ : P ↦ ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 1 (measureLaplacian w μ (WithLp.ofLp x))
      map_add' x y := by
        ext p; exact measureLaplacian_add_of_finite w μ (WithLp.ofLp x) (WithLp.ofLp y) p
      map_smul' c x := by
        ext p; exact measureLaplacian_smul w μ c (WithLp.ofLp x) p }

lemma measureLaplacianToL1_def (w : P → P → ℝ) (μ : P → ℝ) (x : EuclideanSpace ℝ P) :
    measureLaplacianToL1 w μ x = WithLp.toLp 1 (measureLaplacian w μ (WithLp.ofLp x)) := rfl

@[simp, grind =] lemma measureLaplacianToL1_apply (w : P → P → ℝ) (μ : P → ℝ)
    (x : EuclideanSpace ℝ P) (p : P) :
    measureLaplacianToL1 w μ x p = measureLaplacian w μ (WithLp.ofLp x) p := rfl

/-- The $\ell^1$ norm of `measureLaplacianToL1 w μ x` equals the sum of absolute values of its
coordinates. -/
theorem norm_measureLaplacianToL1_apply (w : P → P → ℝ) (μ : P → ℝ) (x : EuclideanSpace ℝ P) :
    ‖measureLaplacianToL1 w μ x‖ = ∑ p : P, |measureLaplacian w μ (WithLp.ofLp x) p| := by
  rw [PiLp.norm_eq_of_L1]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [measureLaplacianToL1_apply, Real.norm_eq_abs]

lemma mem_ker_measureLaplacianCLM_iff (w : P → P → ℝ) (μ : P → ℝ) (x : EuclideanSpace ℝ P) :
    x ∈ LinearMap.ker (measureLaplacianCLM w μ).toLinearMap ↔
      measureLaplacian w μ (WithLp.ofLp x) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hx; ext p; exact congrArg (fun v : EuclideanSpace ℝ P ↦ v p) hx
  · intro hx; ext p; exact congrFun hx p

lemma mem_ker_measureLaplacianToL1_iff (w : P → P → ℝ) (μ : P → ℝ) (x : EuclideanSpace ℝ P) :
    x ∈ LinearMap.ker (measureLaplacianToL1 w μ).toLinearMap ↔
      measureLaplacian w μ (WithLp.ofLp x) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hx; ext p; exact congrArg (fun v : PiLp 1 (fun _ : P ↦ ℝ) ↦ v p) hx
  · intro hx; ext p; exact congrFun hx p

/-- The $\ell^2 \to \ell^1$ and $\ell^2 \to \ell^2$ realizations of the measure-weighted graph
Laplacian have identical kernels. -/
theorem ker_measureLaplacianToL1_eq_ker_measureLaplacianCLM (w : P → P → ℝ) (μ : P → ℝ) :
    LinearMap.ker (measureLaplacianToL1 w μ).toLinearMap =
      LinearMap.ker (measureLaplacianCLM w μ).toLinearMap := by
  ext x
  rw [mem_ker_measureLaplacianToL1_iff, mem_ker_measureLaplacianCLM_iff]

end FintypeLaplacian

/-! ### Distance-Based and Intensity-Weighted Graph Weights -/

section DistanceIntensityWeights

variable {P : Type*}

/-- A graph weight induced by a distance function $d : P \to P \to \mathbb{R}$ and a radial kernel
$h_d : \mathbb{R} \to \mathbb{R}$ via $w(p, q) = h_d(d(p, q))$. -/
def distanceWeight (d : P → P → ℝ) (hd : ℝ → ℝ) (p q : P) : ℝ := hd (d p q)

lemma distanceWeight_def (d : P → P → ℝ) (hd : ℝ → ℝ) (p q : P) :
    distanceWeight d hd p q = hd (d p q) := rfl

@[simp, grind =] lemma distanceWeight_apply (d : P → P → ℝ) (hd : ℝ → ℝ) (p q : P) :
    distanceWeight d hd p q = hd (d p q) := rfl

/-- On a finite vertex set, a symmetric zero-diagonal distance function composed with a nonnegative
radial kernel vanishing at $0$ defines a valid graph weight. -/
theorem isGraphWeight_distanceWeight [Finite P] {d : P → P → ℝ}
    (hd_symm : ∀ p q, d p q = d q p) (hd_diag : ∀ p, d p p = 0)
    {hd : ℝ → ℝ} (h_nonneg : ∀ t, 0 ≤ hd t) (h_zero : hd 0 = 0) :
    IsGraphWeight (distanceWeight d hd) := by
  rw [isGraphWeight_iff]
  refine ⟨fun p q ↦ h_nonneg (d p q), fun p q ↦ ?_, fun p ↦ ?_, fun _ ↦ Summable.of_finite⟩
  · rw [distanceWeight_apply, distanceWeight_apply, hd_symm p q]
  · rw [distanceWeight_apply, hd_diag p, h_zero]

/-- An intensity-modulated graph weight combining a base spatial weight $w_d$ with a photometric
kernel $h_i$ evaluated at $|x(p) - x(q)|$:
$w(p, q) = w_d(p, q)\,h_i(|x(p) - x(q)|)$. -/
def intensityWeight (wd : P → P → ℝ) (hi : ℝ → ℝ) (x : P → ℝ) (p q : P) : ℝ :=
  wd p q * hi |x p - x q|

lemma intensityWeight_def (wd : P → P → ℝ) (hi : ℝ → ℝ) (x : P → ℝ) (p q : P) :
    intensityWeight wd hi x p q = wd p q * hi |x p - x q| := rfl

@[simp, grind =] lemma intensityWeight_apply (wd : P → P → ℝ) (hi : ℝ → ℝ) (x : P → ℝ) (p q : P) :
    intensityWeight wd hi x p q = wd p q * hi |x p - x q| := rfl

/-- On a finite vertex set, modulating a graph weight $w_d$ by any nonnegative intensity kernel
$h_i \ge 0$ produces a valid graph weight. -/
theorem isGraphWeight_intensityWeight [Finite P] {wd : P → P → ℝ} (hwd : IsGraphWeight wd)
    {hi : ℝ → ℝ} (hhi : ∀ t, 0 ≤ hi t) (x : P → ℝ) :
    IsGraphWeight (intensityWeight wd hi x) := by
  rw [isGraphWeight_iff]
  refine ⟨fun p q ↦ mul_nonneg (hwd.nonneg p q) (hhi _), fun p q ↦ ?_, fun p ↦ ?_,
    fun _ ↦ Summable.of_finite⟩
  · rw [intensityWeight_apply, intensityWeight_apply, hwd.symm p q, abs_sub_comm (x p) (x q)]
  · rw [intensityWeight_apply, hwd.diag p, zero_mul]

/-- When the intensity kernel $h_i$ is strictly positive everywhere, the intensity-weighted graph
weight is positive on exactly the same pairs as the base weight $w_d$. -/
theorem intensityWeight_pos_iff_of_pos {wd : P → P → ℝ} {hi : ℝ → ℝ} (hhi : ∀ t, 0 < hi t)
    (x : P → ℝ) (p q : P) :
    0 < intensityWeight wd hi x p q ↔ 0 < wd p q := by
  rw [intensityWeight_apply]
  exact mul_pos_iff_of_pos_right (hhi |x p - x q|)

/-- Two graph weights with identical positivity sets induce identical support graphs. -/
theorem supportGraph_eq_of_pos_iff {w₁ w₂ : P → P → ℝ} (hw₁ : IsGraphWeight w₁)
    (hw₂ : IsGraphWeight w₂) (hpos : ∀ p q, 0 < w₁ p q ↔ 0 < w₂ p q) :
    supportGraph w₁ hw₁ = supportGraph w₂ hw₂ := by
  ext p q
  rw [supportGraph_adj, supportGraph_adj, hpos]

/-- On a finite vertex set, modulating a graph weight $w_d$ by a strictly positive intensity kernel
preserves its combinatorial support graph. -/
theorem supportGraph_intensityWeight_eq_of_pos [Finite P] {wd : P → P → ℝ}
    (hwd : IsGraphWeight wd) {hi : ℝ → ℝ} (hhi : ∀ t, 0 < hi t) (x : P → ℝ) :
    supportGraph (intensityWeight wd hi x)
        (isGraphWeight_intensityWeight hwd (fun t ↦ (hhi t).le) x) =
      supportGraph wd hwd :=
  supportGraph_eq_of_pos_iff _ _ fun p q ↦ intensityWeight_pos_iff_of_pos hhi x p q

end DistanceIntensityWeights

/-! ### Discrete Green Identity and Kernel Characterization -/

section KernelCharacterization

variable {P : Type*}

/-- Bilinear discrete Green identity for the measure-weighted graph Laplacian on a finite vertex
set with strictly positive vertex measure $\mu$:
$\sum_{p} \mu(p)\,y(p)\,(L_{w, \mu} x)(p) =
\frac{1}{2} \sum_{p, q} w(p, q)\,(x(p) - x(q))\,(y(p) - y(q))$. -/
theorem sum_mul_measureLaplacian_eq_half_sum_mul [Fintype P] {w : P → P → ℝ}
    (hw : IsGraphWeight w) {μ : P → ℝ} (hμ : ∀ p, 0 < μ p) (x y : P → ℝ) :
    ∑ p : P, μ p * y p * measureLaplacian w μ x p =
      (1 / 2 : ℝ) * ∑ p : P, ∑ q : P, w p q * (x p - x q) * (y p - y q) := by
  classical
  let φ : P →₀ ℝ := Finsupp.equivFunOnFinite.symm y
  have hφ : ∀ p : P, φ p = y p := fun _ ↦ rfl
  have hdom : InFormalDomain w x := inFormalDomain_of_locallyFinite (fun _ ↦ Set.toFinite _) x
  have hgreen := green_formula (q := (0 : P → ℝ)) hw hdom φ
  have hlhs : ∑ p : P, μ p * y p * measureLaplacian w μ x p =
      ∑ p ∈ φ.support, φ p * formalSchrodinger w 0 x p := by
    have hstep : ∑ p : P, μ p * y p * measureLaplacian w μ x p =
        ∑ p : P, φ p * formalSchrodinger w 0 x p :=
      Finset.sum_congr rfl fun p _ ↦ by
        rw [measureLaplacian_def, formalSchrodinger_zero_pot, hφ p]
        have hne : μ p ≠ 0 := (hμ p).ne'
        calc μ p * y p * ((μ p)⁻¹ * formalLaplacian w x p)
            = (μ p * (μ p)⁻¹) * (y p * formalLaplacian w x p) := by ring
          _ = y p * formalLaplacian w x p := by rw [mul_inv_cancel₀ hne, one_mul]
    rw [hstep]
    exact (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ by
      rw [Finsupp.notMem_support_iff.mp hp, zero_mul]).symm
  rw [hlhs, hgreen]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, tsum_fintype,
    Fintype.sum_prod_type, hφ]

/-- Discrete Dirichlet energy identity for the measure-weighted graph Laplacian on a finite vertex
set with strictly positive vertex measure $\mu$:
$\sum_{p} \mu(p)\,x(p)\,(L_{w, \mu} x)(p) = \frac{1}{2} \sum_{p, q} w(p, q)\,(x(p) - x(q))^2$. -/
theorem sum_mul_measureLaplacian_eq_half_sum_sq [Fintype P] {w : P → P → ℝ}
    (hw : IsGraphWeight w) {μ : P → ℝ} (hμ : ∀ p, 0 < μ p) (x : P → ℝ) :
    ∑ p : P, μ p * x p * measureLaplacian w μ x p =
      (1 / 2 : ℝ) * ∑ p : P, ∑ q : P, w p q * (x p - x q) ^ 2 := by
  rw [sum_mul_measureLaplacian_eq_half_sum_mul hw hμ x x]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- A function lies in the kernel of $L_{w, \mu}$ if and only if it is constant across every edge
with positive weight $w(p, q) > 0$. -/
theorem measureLaplacian_eq_zero_iff_eq_of_pos [Finite P] {w : P → P → ℝ} (hw : IsGraphWeight w)
    {μ : P → ℝ} (hμ : ∀ p, 0 < μ p) (x : P → ℝ) :
    measureLaplacian w μ x = 0 ↔ ∀ p q : P, 0 < w p q → x p = x q := by
  have : Fintype P := Fintype.ofFinite P
  constructor
  · intro hx
    have hE := sum_mul_measureLaplacian_eq_half_sum_sq hw hμ x
    rw [hx] at hE
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hE
    have hsum : ∑ p : P, ∑ q : P, w p q * (x p - x q) ^ 2 = 0 := by linarith
    have hrow : ∀ p ∈ (Finset.univ : Finset P), ∑ q : P, w p q * (x p - x q) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦
        Finset.sum_nonneg fun q _ ↦ mul_nonneg (hw.nonneg p q) (sq_nonneg _)).mp hsum
    intro p q hpq
    have hterm : w p q * (x p - x q) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
        mul_nonneg (hw.nonneg p r) (sq_nonneg _)).mp (hrow p (Finset.mem_univ p)) q
        (Finset.mem_univ q)
    have hsq : (x p - x q) ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left hpq.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hconst
    ext p
    rw [measureLaplacian_eq_inv_mul_sum, Pi.zero_apply]
    have hsum : ∑ q : P, w p q * (x p - x q) = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rcases (hw.nonneg p q).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]
      · rw [hconst p q hpos, sub_self, mul_zero]
    rw [hsum, mul_zero]

/-- A function lies in the kernel of $L_{w, \mu}$ if and only if it is constant on every connected
component (reachability class) of the support graph of $w$. -/
theorem measureLaplacian_eq_zero_iff_eq_of_reachable [Finite P] {w : P → P → ℝ}
    (hw : IsGraphWeight w) {μ : P → ℝ} (hμ : ∀ p, 0 < μ p) (x : P → ℝ) :
    measureLaplacian w μ x = 0 ↔ ∀ p q : P, (supportGraph w hw).Reachable p q → x p = x q := by
  rw [measureLaplacian_eq_zero_iff_eq_of_pos hw hμ x]
  constructor
  · intro hpos p q hreach
    obtain ⟨walk⟩ := hreach
    induction walk with
    | nil => rfl
    | cons hadj _ ih => exact (hpos _ _ ((supportGraph_adj w hw _ _).mp hadj)).trans ih
  · intro hreach p q hpq
    exact hreach p q (SimpleGraph.Adj.reachable ((supportGraph_adj w hw p q).mpr hpq))

/-- Two measure-weighted graph Laplacians on `EuclideanSpace ℝ P` with strictly positive vertex
measures and identically supported weights have the exact same kernel. -/
theorem ker_measureLaplacianCLM_eq_of_pos_iff [Fintype P] {w₁ w₂ : P → P → ℝ}
    (hw₁ : IsGraphWeight w₁) (hw₂ : IsGraphWeight w₂) {μ₁ μ₂ : P → ℝ}
    (hμ₁ : ∀ p, 0 < μ₁ p) (hμ₂ : ∀ p, 0 < μ₂ p) (hpos : ∀ p q, 0 < w₁ p q ↔ 0 < w₂ p q) :
    LinearMap.ker (measureLaplacianCLM w₁ μ₁).toLinearMap =
      LinearMap.ker (measureLaplacianCLM w₂ μ₂).toLinearMap := by
  ext x
  rw [mem_ker_measureLaplacianCLM_iff, mem_ker_measureLaplacianCLM_iff,
    measureLaplacian_eq_zero_iff_eq_of_pos hw₁ hμ₁,
    measureLaplacian_eq_zero_iff_eq_of_pos hw₂ hμ₂]
  simp only [hpos]

/-- Two $\ell^2 \to \ell^1$ measure-weighted graph Laplacians with strictly positive vertex
measures and identically supported weights have the exact same kernel. -/
theorem ker_measureLaplacianToL1_eq_of_pos_iff [Fintype P] {w₁ w₂ : P → P → ℝ}
    (hw₁ : IsGraphWeight w₁) (hw₂ : IsGraphWeight w₂) {μ₁ μ₂ : P → ℝ}
    (hμ₁ : ∀ p, 0 < μ₁ p) (hμ₂ : ∀ p, 0 < μ₂ p) (hpos : ∀ p q, 0 < w₁ p q ↔ 0 < w₂ p q) :
    LinearMap.ker (measureLaplacianToL1 w₁ μ₁).toLinearMap =
      LinearMap.ker (measureLaplacianToL1 w₂ μ₂).toLinearMap := by
  rw [ker_measureLaplacianToL1_eq_ker_measureLaplacianCLM,
    ker_measureLaplacianToL1_eq_ker_measureLaplacianCLM]
  exact ker_measureLaplacianCLM_eq_of_pos_iff hw₁ hw₂ hμ₁ hμ₂ hpos

/-- On a connected finite weighted graph with positive vertex measure, $L_{w, \mu} x = 0$ if and
only if $x$ is constant. -/
theorem measureLaplacian_eq_zero_iff_const_of_connected [Finite P] {w : P → P → ℝ}
    (hw : IsGraphWeight w) {μ : P → ℝ} (hμ : ∀ p, 0 < μ p)
    (hconn : (supportGraph w hw).Connected) (x : P → ℝ) :
    measureLaplacian w μ x = 0 ↔ ∃ t : ℝ, ∀ p : P, x p = t := by
  constructor
  · intro hx
    obtain ⟨p₀⟩ := hconn.nonempty
    exact ⟨x p₀, fun p ↦ (measureLaplacian_eq_zero_iff_eq_of_reachable hw hμ x).mp hx p p₀
      (hconn p p₀)⟩
  · rintro ⟨t, ht⟩
    ext p
    rw [funext ht, measureLaplacian_const, Pi.zero_apply]

/-- On a connected finite weighted graph with positive vertex measure, a vector in
`EuclideanSpace ℝ P` lies in the kernel of `measureLaplacianCLM w μ` if and only if all of its
coordinates are equal. -/
theorem mem_ker_measureLaplacianCLM_iff_const_of_connected [Fintype P] {w : P → P → ℝ}
    (hw : IsGraphWeight w) {μ : P → ℝ} (hμ : ∀ p, 0 < μ p)
    (hconn : (supportGraph w hw).Connected) (x : EuclideanSpace ℝ P) :
    x ∈ LinearMap.ker (measureLaplacianCLM w μ).toLinearMap ↔ ∃ t : ℝ, ∀ p : P, x p = t := by
  rw [mem_ker_measureLaplacianCLM_iff,
    measureLaplacian_eq_zero_iff_const_of_connected hw hμ hconn]

/-- On a connected finite weighted graph with positive vertex measure, a vector in
`EuclideanSpace ℝ P` lies in the kernel of `measureLaplacianToL1 w μ` if and only if all of its
coordinates are equal. -/
theorem mem_ker_measureLaplacianToL1_iff_const_of_connected [Fintype P] {w : P → P → ℝ}
    (hw : IsGraphWeight w) {μ : P → ℝ} (hμ : ∀ p, 0 < μ p)
    (hconn : (supportGraph w hw).Connected) (x : EuclideanSpace ℝ P) :
    x ∈ LinearMap.ker (measureLaplacianToL1 w μ).toLinearMap ↔ ∃ t : ℝ, ∀ p : P, x p = t := by
  rw [ker_measureLaplacianToL1_eq_ker_measureLaplacianCLM]
  exact mem_ker_measureLaplacianCLM_iff_const_of_connected hw hμ hconn x

/-- On a connected finite weighted graph with positive vertex measure, the kernel of
`measureLaplacianCLM w μ` is the one-dimensional span of the all-ones vector. -/
theorem ker_measureLaplacianCLM_eq_span_ones_of_connected [Fintype P] {w : P → P → ℝ}
    (hw : IsGraphWeight w) {μ : P → ℝ} (hμ : ∀ p, 0 < μ p)
    (hconn : (supportGraph w hw).Connected) :
    LinearMap.ker (measureLaplacianCLM w μ).toLinearMap =
      Submodule.span ℝ {WithLp.toLp 2 (fun _ : P ↦ (1 : ℝ))} := by
  ext x
  rw [mem_ker_measureLaplacianCLM_iff_const_of_connected hw hμ hconn, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    ext p
    simp [ht p]
  · rintro ⟨t, rfl⟩
    exact ⟨t, fun p ↦ by simp⟩

/-- On a connected finite weighted graph with positive vertex measure, the kernel of
`measureLaplacianToL1 w μ` is the one-dimensional span of the all-ones vector. -/
theorem ker_measureLaplacianToL1_eq_span_ones_of_connected [Fintype P] {w : P → P → ℝ}
    (hw : IsGraphWeight w) {μ : P → ℝ} (hμ : ∀ p, 0 < μ p)
    (hconn : (supportGraph w hw).Connected) :
    LinearMap.ker (measureLaplacianToL1 w μ).toLinearMap =
      Submodule.span ℝ {WithLp.toLp 2 (fun _ : P ↦ (1 : ℝ))} := by
  rw [ker_measureLaplacianToL1_eq_ker_measureLaplacianCLM]
  exact ker_measureLaplacianCLM_eq_span_ones_of_connected hw hμ hconn

end KernelCharacterization

/-! ### Induced $\ell^1$ Difference and Operator-Norm Perturbation Bounds -/

section PerturbationBounds

variable {P : Type*} [Fintype P]

private lemma sum_abs_le_sqrt_card_mul_norm (x : EuclideanSpace ℝ P) :
    ∑ p : P, |x p| ≤ Real.sqrt (Fintype.card P) * ‖x‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset P)
    (fun _ ↦ (1 : ℝ)) (fun p ↦ |x p|)
  have h1 : ∑ p : P, (1 : ℝ) * |x p| = ∑ p : P, |x p| := by simp
  have h2 : ∑ _p : P, (1 : ℝ) ^ 2 = (Fintype.card P : ℝ) := by simp
  have h3 : ∑ p : P, |x p| ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Real.norm_eq_abs]
  rw [h1, h2, h3] at hcs
  have hsq : (∑ p : P, |x p|) ^ 2 ≤ (Real.sqrt (Fintype.card P) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hcs
  nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset P)) fun p _ ↦ abs_nonneg (x p),
    mul_nonneg (Real.sqrt_nonneg (Fintype.card P)) (norm_nonneg x)]

private lemma sum_erase_eq_sum_ite [DecidableEq P] (a : P) (f : P → ℝ) :
    ∑ b ∈ Finset.univ.erase a, f b = ∑ b : P, if b = a then 0 else f b := by
  rw [← Finset.add_sum_erase (s := (Finset.univ : Finset P)) (a := a)
    (f := fun b ↦ if b = a then 0 else f b) (Finset.mem_univ a), ite_eq_left rfl, zero_add]
  exact Finset.sum_congr rfl fun b hb ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hb).1 h).elim]

/-- Induced $\ell^1$ perturbation bound for the difference of two measure-weighted graph
Laplacians: if for every vertex $q \in P$ the sum of row- and column-scaled weight differences
over $p \ne q$ is bounded by $B$, then
$\|(L_{w_1, \mu_1} - L_{w_2, \mu_2}) x\|_{\ell^1} \le B \sum_{p \in P} |x(p)|$. -/
theorem norm_measureLaplacianToL1_sub_apply_le [DecidableEq P] {w₁ w₂ : P → P → ℝ}
    (hw₁ : IsGraphWeight w₁) (hw₂ : IsGraphWeight w₂) (μ₁ μ₂ : P → ℝ) {B : ℝ}
    (hB : ∀ q : P,
      (∑ p ∈ Finset.univ.erase q, |w₁ p q / μ₁ q - w₂ p q / μ₂ q|) +
        (∑ p ∈ Finset.univ.erase q, |w₁ p q / μ₁ p - w₂ p q / μ₂ p|) ≤ B)
    (x : EuclideanSpace ℝ P) :
    ‖(measureLaplacianToL1 w₁ μ₁ - measureLaplacianToL1 w₂ μ₂) x‖ ≤ B * ∑ p : P, |x p| := by
  let c : P → P → ℝ := fun p q ↦ w₁ p q / μ₁ p - w₂ p q / μ₂ p
  have hnorm : ‖(measureLaplacianToL1 w₁ μ₁ - measureLaplacianToL1 w₂ μ₂) x‖ =
      ∑ p : P, |∑ q ∈ Finset.univ.erase p, c p q * (x p - x q)| := by
    rw [PiLp.norm_eq_of_L1]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sub_apply, PiLp.sub_apply, measureLaplacianToL1_apply,
      measureLaplacianToL1_apply, measureLaplacian_eq_inv_mul_sum,
      measureLaplacian_eq_inv_mul_sum, Real.norm_eq_abs]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    have hdiag : (μ₁ p)⁻¹ * (w₁ p p * (x p - x p)) - (μ₂ p)⁻¹ * (w₂ p p * (x p - x p)) = 0 := by
      ring
    rw [hdiag, zero_add]
    exact Finset.sum_congr rfl fun q _ ↦ by
      simp only [c, div_eq_inv_mul]; ring
  have hstep1 : ∑ p : P, |∑ q ∈ Finset.univ.erase p, c p q * (x p - x q)| ≤
      (∑ p : P, |x p| * ∑ q ∈ Finset.univ.erase p, |c p q|) +
        ∑ p : P, ∑ q ∈ Finset.univ.erase p, |c p q| * |x q| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    calc |∑ q ∈ Finset.univ.erase p, c p q * (x p - x q)|
        ≤ ∑ q ∈ Finset.univ.erase p, |c p q * (x p - x q)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ Finset.univ.erase p, (|x p| * |c p q| + |c p q| * |x q|) := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          rw [abs_mul]
          have htri : |x p - x q| ≤ |x p| + |x q| := abs_sub (x p) (x q)
          nlinarith [abs_nonneg (c p q)]
      _ = |x p| * (∑ q ∈ Finset.univ.erase p, |c p q|) +
            ∑ q ∈ Finset.univ.erase p, |c p q| * |x q| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hfirst : ∑ q : P, |x q| * ∑ p ∈ Finset.univ.erase q, |c q p| =
      ∑ q : P, |x q| * ∑ p ∈ Finset.univ.erase q, |w₁ p q / μ₁ q - w₂ p q / μ₂ q| := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1
    exact Finset.sum_congr rfl fun p _ ↦ by simp only [c, hw₁.symm q p, hw₂.symm q p]
  have hsecond : ∑ p : P, ∑ q ∈ Finset.univ.erase p, |c p q| * |x q| =
      ∑ q : P, |x q| * ∑ p ∈ Finset.univ.erase q, |c p q| := by
    have hL : ∑ p : P, ∑ q ∈ Finset.univ.erase p, |c p q| * |x q| =
        ∑ p : P, ∑ q : P, if q = p then 0 else |c p q| * |x q| :=
      Finset.sum_congr rfl fun p _ ↦ sum_erase_eq_sum_ite p fun q ↦ |c p q| * |x q|
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
    calc ∑ p : P, (if q = p then 0 else |c p q| * |x q|)
        = ∑ p : P, (if p = q then 0 else |c p q| * |x q|) :=
          Finset.sum_congr rfl fun p _ ↦ by simp only [eq_comm]
      _ = ∑ p ∈ Finset.univ.erase q, |c p q| * |x q| :=
          (sum_erase_eq_sum_ite q fun p ↦ |c p q| * |x q|).symm
      _ = ∑ p ∈ Finset.univ.erase q, |x q| * |c p q| :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  calc ‖(measureLaplacianToL1 w₁ μ₁ - measureLaplacianToL1 w₂ μ₂) x‖
      ≤ (∑ q : P, |x q| * ∑ p ∈ Finset.univ.erase q, |w₁ p q / μ₁ q - w₂ p q / μ₂ q|) +
          ∑ q : P, |x q| * ∑ p ∈ Finset.univ.erase q, |w₁ p q / μ₁ p - w₂ p q / μ₂ p| := by
        rw [hnorm]
        exact hstep1.trans_eq (by rw [hfirst, hsecond])
    _ = ∑ q : P, |x q| *
          ((∑ p ∈ Finset.univ.erase q, |w₁ p q / μ₁ q - w₂ p q / μ₂ q|) +
            ∑ p ∈ Finset.univ.erase q, |w₁ p q / μ₁ p - w₂ p q / μ₂ p|) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ q : P, |x q| * B :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hB q) (abs_nonneg _)
    _ = B * ∑ p : P, |x p| := by rw [← Finset.sum_mul, mul_comm]

/-- Operator-norm perturbation bound for `measureLaplacianToL1` ($\ell^2 \to \ell^1$): under the
vertex-wise row-and-column weight-difference bound $B$,
$\|L_{w_1, \mu_1} - L_{w_2, \mu_2}\|_{\ell^2 \to \ell^1} \le B \sqrt{|P|}$. -/
theorem norm_measureLaplacianToL1_sub_le [DecidableEq P] {w₁ w₂ : P → P → ℝ}
    (hw₁ : IsGraphWeight w₁) (hw₂ : IsGraphWeight w₂) (μ₁ μ₂ : P → ℝ) {B : ℝ}
    (hB : ∀ q : P,
      (∑ p ∈ Finset.univ.erase q, |w₁ p q / μ₁ q - w₂ p q / μ₂ q|) +
        (∑ p ∈ Finset.univ.erase q, |w₁ p q / μ₁ p - w₂ p q / μ₂ p|) ≤ B) :
    ‖measureLaplacianToL1 w₁ μ₁ - measureLaplacianToL1 w₂ μ₂‖ ≤ B * Real.sqrt (Fintype.card P) := by
  by_cases hP : IsEmpty P
  · have hcard : Fintype.card P = 0 := Fintype.card_eq_zero
    rw [hcard, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x ↦ ?_
    have hx : x = 0 := by ext p; exact (IsEmpty.false p).elim
    simp [hx]
  · obtain ⟨q₀⟩ := not_isEmpty_iff.mp hP
    have hB0 : 0 ≤ B := le_trans
      (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (hB q₀)
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB0 (Real.sqrt_nonneg _)) fun x ↦ ?_
    calc ‖(measureLaplacianToL1 w₁ μ₁ - measureLaplacianToL1 w₂ μ₂) x‖
        ≤ B * ∑ p : P, |x p| := norm_measureLaplacianToL1_sub_apply_le hw₁ hw₂ μ₁ μ₂ hB x
      _ ≤ B * (Real.sqrt (Fintype.card P) * ‖x‖) :=
          mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_card_mul_norm x) hB0
      _ = B * Real.sqrt (Fintype.card P) * ‖x‖ := by ring

end PerturbationBounds

/-! ### Two-Dimensional Grid Weights, Connectivity, and Degree Bounds -/

section GridGraphs

/-- The $\ell^\infty$ (Chebyshev) grid distance on `Fin H × Fin W`. -/
def gridLInfDist {H W : ℕ} (p q : Fin H × Fin W) : ℝ :=
  max |(p.1 : ℝ) - (q.1 : ℝ)| |(p.2 : ℝ) - (q.2 : ℝ)|

lemma gridLInfDist_def {H W : ℕ} (p q : Fin H × Fin W) :
    gridLInfDist p q = max |(p.1 : ℝ) - (q.1 : ℝ)| |(p.2 : ℝ) - (q.2 : ℝ)| := rfl

@[simp, grind =] lemma gridLInfDist_apply {H W : ℕ} (p q : Fin H × Fin W) :
    gridLInfDist p q = max |(p.1 : ℝ) - (q.1 : ℝ)| |(p.2 : ℝ) - (q.2 : ℝ)| := rfl

lemma gridLInfDist_symm {H W : ℕ} (p q : Fin H × Fin W) :
    gridLInfDist p q = gridLInfDist q p := by
  rw [gridLInfDist_apply, gridLInfDist_apply, abs_sub_comm (p.1 : ℝ), abs_sub_comm (p.2 : ℝ)]

lemma gridLInfDist_self {H W : ℕ} (p : Fin H × Fin W) : gridLInfDist p p = 0 := by
  simp [gridLInfDist_apply]

lemma gridLInfDist_nonneg {H W : ℕ} (p q : Fin H × Fin W) : 0 ≤ gridLInfDist p q :=
  le_max_of_le_left (abs_nonneg _)

/-- The $\ell^1$ (Manhattan) grid distance on `Fin H × Fin W`. -/
def gridL1Dist {H W : ℕ} (p q : Fin H × Fin W) : ℝ :=
  |(p.1 : ℝ) - (q.1 : ℝ)| + |(p.2 : ℝ) - (q.2 : ℝ)|

lemma gridL1Dist_def {H W : ℕ} (p q : Fin H × Fin W) :
    gridL1Dist p q = |(p.1 : ℝ) - (q.1 : ℝ)| + |(p.2 : ℝ) - (q.2 : ℝ)| := rfl

@[simp, grind =] lemma gridL1Dist_apply {H W : ℕ} (p q : Fin H × Fin W) :
    gridL1Dist p q = |(p.1 : ℝ) - (q.1 : ℝ)| + |(p.2 : ℝ) - (q.2 : ℝ)| := rfl

lemma gridL1Dist_symm {H W : ℕ} (p q : Fin H × Fin W) :
    gridL1Dist p q = gridL1Dist q p := by
  rw [gridL1Dist_apply, gridL1Dist_apply, abs_sub_comm (p.1 : ℝ), abs_sub_comm (p.2 : ℝ)]

lemma gridL1Dist_self {H W : ℕ} (p : Fin H × Fin W) : gridL1Dist p p = 0 := by
  simp [gridL1Dist_apply]

lemma gridL1Dist_nonneg {H W : ℕ} (p q : Fin H × Fin W) : 0 ≤ gridL1Dist p q :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma gridLInfDist_le_gridL1Dist {H W : ℕ} (p q : Fin H × Fin W) :
    gridLInfDist p q ≤ gridL1Dist p q :=
  max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

/-- The $\{0, 1\}$-valued distance threshold weight $\mathbf{1}_{(0, R]}(d(p, q))$. -/
noncomputable def indicatorIocWeight {P : Type*} (d : P → P → ℝ) (R : ℝ) : P → P → ℝ :=
  distanceWeight d (Set.indicator (Set.Ioc 0 R) (fun _ ↦ 1))

lemma indicatorIocWeight_def {P : Type*} (d : P → P → ℝ) (R : ℝ) :
    indicatorIocWeight d R = distanceWeight d (Set.indicator (Set.Ioc 0 R) (fun _ ↦ 1)) := rfl

@[simp, grind =] lemma indicatorIocWeight_apply {P : Type*} (d : P → P → ℝ) (R : ℝ) (p q : P) :
    indicatorIocWeight d R p q = Set.indicator (Set.Ioc 0 R) (fun _ ↦ (1 : ℝ)) (d p q) := rfl

lemma indicatorIocWeight_eq_one_of_mem {P : Type*} {d : P → P → ℝ} {R : ℝ} {p q : P}
    (h0 : 0 < d p q) (hR : d p q ≤ R) : indicatorIocWeight d R p q = 1 := by
  rw [indicatorIocWeight_apply]
  exact Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨h0, hR⟩) _

lemma indicatorIocWeight_eq_zero_of_not_mem {P : Type*} {d : P → P → ℝ} {R : ℝ} {p q : P}
    (h : ¬ (0 < d p q ∧ d p q ≤ R)) : indicatorIocWeight d R p q = 0 := by
  rw [indicatorIocWeight_apply]
  exact Set.indicator_of_notMem h _

lemma indicatorIocWeight_pos_iff {P : Type*} (d : P → P → ℝ) (R : ℝ) (p q : P) :
    0 < indicatorIocWeight d R p q ↔ 0 < d p q ∧ d p q ≤ R := by
  by_cases h : 0 < d p q ∧ d p q ≤ R
  · rw [indicatorIocWeight_eq_one_of_mem h.1 h.2]; exact ⟨fun _ ↦ h, fun _ ↦ zero_lt_one⟩
  · rw [indicatorIocWeight_eq_zero_of_not_mem h]; exact ⟨fun h0 ↦ (lt_irrefl 0 h0).elim, h.elim⟩

lemma indicatorIocWeight_ne_zero_iff {P : Type*} (d : P → P → ℝ) (R : ℝ) (p q : P) :
    indicatorIocWeight d R p q ≠ 0 ↔ 0 < d p q ∧ d p q ≤ R := by
  by_cases h : 0 < d p q ∧ d p q ≤ R
  · rw [indicatorIocWeight_eq_one_of_mem h.1 h.2]; exact ⟨fun _ ↦ h, fun _ ↦ one_ne_zero⟩
  · rw [indicatorIocWeight_eq_zero_of_not_mem h]; exact ⟨fun h0 ↦ (h0 rfl).elim, h.elim⟩

lemma indicatorIocWeight_eq_one_iff {P : Type*} (d : P → P → ℝ) (R : ℝ) (p q : P) :
    indicatorIocWeight d R p q = 1 ↔ 0 < d p q ∧ d p q ≤ R := by
  by_cases h : 0 < d p q ∧ d p q ≤ R
  · rw [indicatorIocWeight_eq_one_of_mem h.1 h.2]; exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rw [indicatorIocWeight_eq_zero_of_not_mem h]; exact ⟨fun h0 ↦ (zero_ne_one h0).elim, h.elim⟩

/-- On a finite vertex set, any symmetric zero-diagonal distance function yields a graph weight
under the threshold indicator $\mathbf{1}_{(0, R]}$. -/
theorem isGraphWeight_indicatorIocWeight {P : Type*} [Finite P] {d : P → P → ℝ}
    (hd_symm : ∀ p q, d p q = d q p) (hd_diag : ∀ p, d p p = 0) (R : ℝ) :
    IsGraphWeight (indicatorIocWeight d R) :=
  isGraphWeight_distanceWeight hd_symm hd_diag
    (fun t ↦ by
      by_cases ht : t ∈ Set.Ioc 0 R
      · rw [Set.indicator_of_mem ht]; exact zero_le_one
      · rw [Set.indicator_of_notMem ht])
    (Set.indicator_of_notMem (by simp) _)

/-- The $\ell^\infty$ threshold weight on `Fin H × Fin W` is a valid graph weight. -/
theorem isGraphWeight_indicatorIocWeight_gridLInf (H W : ℕ) (R : ℝ) :
    IsGraphWeight (indicatorIocWeight (gridLInfDist (H := H) (W := W)) R) :=
  isGraphWeight_indicatorIocWeight gridLInfDist_symm gridLInfDist_self R

/-- The $\ell^1$ threshold weight on `Fin H × Fin W` is a valid graph weight. -/
theorem isGraphWeight_indicatorIocWeight_gridL1 (H W : ℕ) (R : ℝ) :
    IsGraphWeight (indicatorIocWeight (gridL1Dist (H := H) (W := W)) R) :=
  isGraphWeight_indicatorIocWeight gridL1Dist_symm gridL1Dist_self R

private lemma connected_grid_of_step_adj {H W : ℕ} (hH : 0 < H) (hW : 0 < W)
    (G : SimpleGraph (Fin H × Fin W))
    (hrow : ∀ (i₁ i₂ : Fin H) (j : Fin W), i₁.val + 1 = i₂.val → G.Adj (i₁, j) (i₂, j))
    (hcol : ∀ (i : Fin H) (j₁ j₂ : Fin W), j₁.val + 1 = j₂.val → G.Adj (i, j₁) (i, j₂)) :
    G.Connected := by
  let p0 : Fin H × Fin W := (⟨0, hH⟩, ⟨0, hW⟩)
  have : Nonempty (Fin H × Fin W) := ⟨p0⟩
  have hreach_row : ∀ (k : ℕ) (hk : k < H), G.Reachable p0 (⟨k, hk⟩, ⟨0, hW⟩) := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl p0
    | succ k ih =>
      intro hk
      exact (ih (Nat.lt_of_succ_lt hk)).trans
        (SimpleGraph.Adj.reachable (hrow ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ ⟨0, hW⟩ rfl))
  have hreach_col : ∀ (i : Fin H) (l : ℕ) (hl : l < W),
      G.Reachable (i, ⟨0, hW⟩) (i, ⟨l, hl⟩) := by
    intro i l
    induction l with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ l ih =>
      intro hl
      exact (ih (Nat.lt_of_succ_lt hl)).trans
        (SimpleGraph.Adj.reachable (hcol i ⟨l, Nat.lt_of_succ_lt hl⟩ ⟨l + 1, hl⟩ rfl))
  have hreach0 : ∀ p : Fin H × Fin W, G.Reachable p0 p := fun ⟨i, j⟩ ↦
    (hreach_row i.val i.isLt).trans (hreach_col i j.val j.isLt)
  exact ⟨fun p q ↦ (hreach0 p).symm.trans (hreach0 q)⟩

/-- For $H > 0$, $W > 0$, and $R \ge 1$, the support graph of the $\ell^\infty$ threshold weight on
`Fin H × Fin W` is connected. -/
theorem connected_supportGraph_gridLInf {H W : ℕ} {R : ℝ}
    (hH : 0 < H) (hW : 0 < W) (hR : 1 ≤ R) :
    (supportGraph (indicatorIocWeight (gridLInfDist (H := H) (W := W)) R)
      (isGraphWeight_indicatorIocWeight_gridLInf H W R)).Connected := by
  refine connected_grid_of_step_adj hH hW _ (fun i₁ i₂ j hstep ↦ ?_) (fun i j₁ j₂ hstep ↦ ?_)
  · rw [supportGraph_adj, indicatorIocWeight_pos_iff, gridLInfDist_apply]
    have hd : |(i₁ : ℝ) - (i₂ : ℝ)| = 1 := by
      have : (i₂ : ℝ) = (i₁ : ℝ) + 1 := by exact_mod_cast hstep.symm
      rw [this]; norm_num
    simp [hd, hR]
  · rw [supportGraph_adj, indicatorIocWeight_pos_iff, gridLInfDist_apply]
    have hd : |(j₁ : ℝ) - (j₂ : ℝ)| = 1 := by
      have : (j₂ : ℝ) = (j₁ : ℝ) + 1 := by exact_mod_cast hstep.symm
      rw [this]; norm_num
    simp [hd, hR]

/-- For $H > 0$, $W > 0$, and $R \ge 1$, the support graph of the $\ell^1$ threshold weight on
`Fin H × Fin W` is connected. -/
theorem connected_supportGraph_gridL1 {H W : ℕ} {R : ℝ}
    (hH : 0 < H) (hW : 0 < W) (hR : 1 ≤ R) :
    (supportGraph (indicatorIocWeight (gridL1Dist (H := H) (W := W)) R)
      (isGraphWeight_indicatorIocWeight_gridL1 H W R)).Connected := by
  refine connected_grid_of_step_adj hH hW _ (fun i₁ i₂ j hstep ↦ ?_) (fun i j₁ j₂ hstep ↦ ?_)
  · rw [supportGraph_adj, indicatorIocWeight_pos_iff, gridL1Dist_apply]
    have hd : |(i₁ : ℝ) - (i₂ : ℝ)| = 1 := by
      have : (i₂ : ℝ) = (i₁ : ℝ) + 1 := by exact_mod_cast hstep.symm
      rw [this]; norm_num
    simp [hd, hR]
  · rw [supportGraph_adj, indicatorIocWeight_pos_iff, gridL1Dist_apply]
    have hd : |(j₁ : ℝ) - (j₂ : ℝ)| = 1 := by
      have : (j₂ : ℝ) = (j₁ : ℝ) + 1 := by exact_mod_cast hstep.symm
      rw [this]; norm_num
    simp [hd, hR]

/-- Degree bound for the $\ell^\infty$ threshold weight on `Fin H × Fin W`: for $R \ge 0$ and every
grid point $q$, at most $(2 R + 1)^2$ grid points $p$ have nonzero edge weight to $q$. -/
theorem card_support_gridLInf_le {H W : ℕ} {R : ℝ} (hR : 0 ≤ R) (q : Fin H × Fin W) :
    ((Finset.univ.filter fun p : Fin H × Fin W ↦
        indicatorIocWeight gridLInfDist R p q ≠ 0).card : ℝ) ≤ (2 * R + 1) ^ 2 := by
  let k : ℕ := Nat.floor R
  let box : Finset (ℤ × ℤ) :=
    Finset.Icc (-(k : ℤ)) (k : ℤ) ×ˢ Finset.Icc (-(k : ℤ)) (k : ℤ)
  let f : Fin H × Fin W → ℤ × ℤ := fun p ↦ ((p.1 : ℤ) - (q.1 : ℤ), (p.2 : ℤ) - (q.2 : ℤ))
  have hmaps : ∀ p ∈ Finset.univ.filter (fun p : Fin H × Fin W ↦
      indicatorIocWeight gridLInfDist R p q ≠ 0), f p ∈ box := by
    intro p hp
    have hle : gridLInfDist p q ≤ R :=
      ((indicatorIocWeight_ne_zero_iff _ _ _ _).mp (Finset.mem_filter.mp hp).2).2
    have h1 : |(p.1 : ℝ) - (q.1 : ℝ)| ≤ R := (le_max_left _ _).trans hle
    have h2 : |(p.2 : ℝ) - (q.2 : ℝ)| ≤ R := (le_max_right _ _).trans hle
    have hbound : ∀ (a b : ℕ), |(a : ℝ) - (b : ℝ)| ≤ R →
        ((a : ℤ) - (b : ℤ)) ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
      intro a b hab
      have hcast : ((((a : ℤ) - (b : ℤ)).natAbs : ℕ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub,
          Int.cast_natCast, Int.cast_natCast]
      have hle_k : ((a : ℤ) - (b : ℤ)).natAbs ≤ k := Nat.le_floor (hcast.le.trans hab)
      rw [Finset.mem_Icc]
      omega
    exact Finset.mem_product.mpr ⟨hbound p.1.val q.1.val h1, hbound p.2.val q.2.val h2⟩
  have hinj : Set.InjOn f
      (Finset.univ.filter (fun p : Fin H × Fin W ↦ indicatorIocWeight gridLInfDist R p q ≠ 0)) := by
    intro p₁ _ p₂ _ heq
    have h1 : (p₁.1 : ℤ) - (q.1 : ℤ) = (p₂.1 : ℤ) - (q.1 : ℤ) := congrArg Prod.fst heq
    have h2 : (p₁.2 : ℤ) - (q.2 : ℤ) = (p₂.2 : ℤ) - (q.2 : ℤ) := congrArg Prod.snd heq
    ext
    · omega
    · omega
  have hcard_nat : (Finset.univ.filter fun p : Fin H × Fin W ↦
      indicatorIocWeight gridLInfDist R p q ≠ 0).card ≤ box.card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  have hbox_card : box.card = (2 * k + 1) ^ 2 := by
    simp only [box, Finset.card_product, Int.card_Icc, sq]
    have hIcc : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
    rw [hIcc]
  have hkR : (k : ℝ) ≤ R := Nat.floor_le hR
  calc ((Finset.univ.filter fun p : Fin H × Fin W ↦
          indicatorIocWeight gridLInfDist R p q ≠ 0).card : ℝ)
      ≤ ((2 * k + 1) ^ 2 : ℕ) := by exact_mod_cast hcard_nat.trans_eq hbox_card
    _ = (2 * (k : ℝ) + 1) ^ 2 := by push_cast; ring
    _ ≤ (2 * R + 1) ^ 2 := by nlinarith

/-- Degree bound for the $\ell^1$ threshold weight on `Fin H × Fin W`: for $R \ge 0$ and every
grid point $q$, at most $(2 R + 1)^2$ grid points $p$ have nonzero edge weight to $q$. -/
theorem card_support_gridL1_le {H W : ℕ} {R : ℝ} (hR : 0 ≤ R) (q : Fin H × Fin W) :
    ((Finset.univ.filter fun p : Fin H × Fin W ↦
        indicatorIocWeight gridL1Dist R p q ≠ 0).card : ℝ) ≤ (2 * R + 1) ^ 2 := by
  have hsub : (Finset.univ.filter fun p : Fin H × Fin W ↦
      indicatorIocWeight gridL1Dist R p q ≠ 0) ⊆
      Finset.univ.filter fun p : Fin H × Fin W ↦
        indicatorIocWeight gridLInfDist R p q ≠ 0 := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ p, (indicatorIocWeight_ne_zero_iff _ _ _ _).mpr ?_⟩
    obtain ⟨h0, hle⟩ := (indicatorIocWeight_ne_zero_iff _ _ _ _).mp hp.2
    refine ⟨?_, (gridLInfDist_le_gridL1Dist p q).trans hle⟩
    rw [gridL1Dist_apply] at h0
    rw [gridLInfDist_apply]
    rcases lt_or_ge 0 |(p.1 : ℝ) - (q.1 : ℝ)| with h1 | h1
    · exact lt_max_of_lt_left h1
    · exact lt_max_of_lt_right (by linarith [abs_nonneg ((p.1 : ℝ) - (q.1 : ℝ))])
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (card_support_gridLInf_le hR q)

private lemma exists_grid_unit_neighbor {H W : ℕ} (hHW : 2 ≤ H * W) (p : Fin H × Fin W) :
    ∃ q : Fin H × Fin W, gridLInfDist p q = 1 ∧ gridL1Dist p q = 1 := by
  have hge : 2 ≤ H ∨ 2 ≤ W := by
    by_contra h
    push Not at h
    have hmul : H * W ≤ 1 * 1 := Nat.mul_le_mul (by omega) (by omega)
    omega
  rcases p with ⟨i, j⟩
  rcases hge with hH2 | hW2
  · by_cases hi : i.val + 1 < H
    · refine ⟨(⟨i.val + 1, hi⟩, j), ?_, ?_⟩
      · simp only [gridLInfDist_apply, Nat.cast_add, Nat.cast_one]; norm_num
      · simp only [gridL1Dist_apply, Nat.cast_add, Nat.cast_one]; norm_num
    · have hi1 : 1 ≤ i.val := by omega
      have hcast : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
        rw [Nat.cast_sub hi1, Nat.cast_one]
      refine ⟨(⟨i.val - 1, by omega⟩, j), ?_, ?_⟩
      · simp only [gridLInfDist_apply, hcast]; norm_num
      · simp only [gridL1Dist_apply, hcast]; norm_num
  · by_cases hj : j.val + 1 < W
    · refine ⟨(i, ⟨j.val + 1, hj⟩), ?_, ?_⟩
      · simp only [gridLInfDist_apply, Nat.cast_add, Nat.cast_one]; norm_num
      · simp only [gridL1Dist_apply, Nat.cast_add, Nat.cast_one]; norm_num
    · have hj1 : 1 ≤ j.val := by omega
      have hcast : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by
        rw [Nat.cast_sub hj1, Nat.cast_one]
      refine ⟨(i, ⟨j.val - 1, by omega⟩), ?_, ?_⟩
      · simp only [gridLInfDist_apply, hcast]; norm_num
      · simp only [gridL1Dist_apply, hcast]; norm_num

/-- On any grid `Fin H × Fin W` with at least two vertices ($H W \ge 2$) and threshold $R \ge 1$,
every vertex has an $\ell^\infty$-neighbor of weight $1$. -/
theorem exists_gridLInf_neighbor {H W : ℕ} {R : ℝ} (hHW : 2 ≤ H * W) (hR : 1 ≤ R)
    (p : Fin H × Fin W) :
    ∃ q : Fin H × Fin W, indicatorIocWeight gridLInfDist R p q = 1 := by
  obtain ⟨q, hinf, _⟩ := exists_grid_unit_neighbor hHW p
  exact ⟨q, indicatorIocWeight_eq_one_of_mem (by linarith) (by linarith)⟩

/-- On any grid `Fin H × Fin W` with at least two vertices ($H W \ge 2$) and threshold $R \ge 1$,
every vertex has an $\ell^1$-neighbor of weight $1$. -/
theorem exists_gridL1_neighbor {H W : ℕ} {R : ℝ} (hHW : 2 ≤ H * W) (hR : 1 ≤ R)
    (p : Fin H × Fin W) :
    ∃ q : Fin H × Fin W, indicatorIocWeight gridL1Dist R p q = 1 := by
  obtain ⟨q, _, hl1⟩ := exists_grid_unit_neighbor hHW p
  exact ⟨q, indicatorIocWeight_eq_one_of_mem (by linarith) (by linarith)⟩

end GridGraphs

/-! ### Nontrivial Positive and Negative Witnesses on `Fin 2` -/

section Witnesses

/-- Nontrivial positive witness on `Fin 2`: on the connected complete graph $K_2$ with unit edge
weight and unit vertex measure, the kernel of `measureLaplacianToL1` contains a nonzero constant
vector and excludes nonconstant vectors. -/
theorem exists_connected_measureLaplacian_kernel_witness_fin2 :
    ∃ (w : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ) (hw : IsGraphWeight w),
      (∀ p, 0 < μ p) ∧
      (supportGraph w hw).Connected ∧
      (∃ x : EuclideanSpace ℝ (Fin 2),
        x ∈ LinearMap.ker (measureLaplacianToL1 w μ).toLinearMap ∧ x ≠ 0) ∧
      (∃ y : EuclideanSpace ℝ (Fin 2),
        y ∉ LinearMap.ker (measureLaplacianToL1 w μ).toLinearMap) := by
  let w : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
  let μ : Fin 2 → ℝ := fun _ ↦ 1
  have hw : IsGraphWeight w := by
    rw [isGraphWeight_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun _ ↦ Summable.of_finite⟩
    · dsimp only [w]; split_ifs <;> norm_num
    · dsimp only [w]; simp only [eq_comm]
    · dsimp only [w]; simp
  have hμ : ∀ p : Fin 2, 0 < μ p := fun _ ↦ zero_lt_one
  have hconn : (supportGraph w hw).Connected := by
    refine ⟨fun i j ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; exact SimpleGraph.Reachable.refl i
    · refine SimpleGraph.Adj.reachable ((supportGraph_adj w hw i j).mpr ?_)
      dsimp only [w]; simp [hij]
  refine ⟨w, μ, hw, hμ, hconn, ?_, ?_⟩
  · refine ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)), ?_, ?_⟩
    · exact (mem_ker_measureLaplacianToL1_iff_const_of_connected hw hμ hconn _).mpr
        ⟨1, fun _ ↦ rfl⟩
    · intro h0
      have hval : (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))) (0 : Fin 2) = 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      norm_num at hval
  · refine ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ (i : ℝ)), fun hmem ↦ ?_⟩
    obtain ⟨t, ht⟩ := (mem_ker_measureLaplacianToL1_iff_const_of_connected hw hμ hconn _).mp hmem
    have h0 : (0 : ℝ) = t := by simpa using ht 0
    have h1 : (1 : ℝ) = t := by simpa using ht 1
    linarith

/-- Nontrivial negative sharpness witness on `Fin 2`: when the support graph is disconnected
($w = 0$ with unit vertex measure $\mu \equiv 1$), a nonconstant vector lies in the kernel of
`measureLaplacianToL1`, showing that connectedness is essential for the one-dimensional kernel
characterization. -/
theorem exists_disconnected_measureLaplacian_nonconst_ker_fin2 :
    ∃ (w : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ) (hw : IsGraphWeight w)
      (y : EuclideanSpace ℝ (Fin 2)),
      (∀ p, 0 < μ p) ∧
      ¬ (supportGraph w hw).Connected ∧
      y ∈ LinearMap.ker (measureLaplacianToL1 w μ).toLinearMap ∧
      ¬ ∃ t : ℝ, ∀ p : Fin 2, y p = t := by
  let w : Fin 2 → Fin 2 → ℝ := 0
  let μ : Fin 2 → ℝ := fun _ ↦ 1
  have hw : IsGraphWeight w := by
    rw [isGraphWeight_iff]
    exact ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ Summable.of_finite⟩
  have hμ : ∀ p : Fin 2, 0 < μ p := fun _ ↦ zero_lt_one
  refine ⟨w, μ, hw, WithLp.toLp 2 (fun i : Fin 2 ↦ (i : ℝ)), hμ, ?_, ?_, ?_⟩
  · intro hconn
    obtain ⟨walk⟩ := hconn (0 : Fin 2) (1 : Fin 2)
    cases walk with
    | cons hadj _ =>
      have hpos : (0 : ℝ) < 0 := (supportGraph_adj w hw _ _).mp hadj
      exact lt_irrefl 0 hpos
  · rw [mem_ker_measureLaplacianToL1_iff]
    ext p
    simp [measureLaplacian_eq_inv_mul_sum, w]
  · rintro ⟨t, ht⟩
    have h0 : (0 : ℝ) = t := by simpa using ht 0
    have h1 : (1 : ℝ) = t := by simpa using ht 1
    linarith

end Witnesses

end WeightedGraph
