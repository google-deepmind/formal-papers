/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.HardyRellich
public import PaperLib.Combinatorics.WeightedGraph.WeightedLp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Exponential

import PaperLib.Combinatorics.WeightedGraph.Criticality
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Dirichlet Eigenvalues, Spectral Bottom, and Finite-Domain Heat Kernels on Graphs
This module develops the variational theory of the first Dirichlet eigenvalue $\lambda(U)$ and
spectral bottom $\Lambda$, together with the finite-subset conjugated Dirichlet operator $H_U$,
Dirichlet heat kernel $p_t^U(x, y)$, discrete parabolic comparison principle, and spectral trace
bounds on universe-polymorphic weighted graphs $(X, b, m)$, bridged to the canonical
`WeightedGraph.WeightedLp` Hilbert space at $p = 2$.

## Main declarations

- **Weighted $\ell^2$ norm, first Dirichlet eigenvalue, and spectral bottom**:
  `WeightedGraph.weightedNormSq`, `WeightedGraph.weightedNormSq_eq_norm_sq_weightedLp`,
  `WeightedGraph.dirichletEigenvalue`,
  `WeightedGraph.dirichletEigenvalue_nonneg`,
  `WeightedGraph.dirichletEigenvalue_mul_weightedNormSq_le`,
  `WeightedGraph.dirichletEigenvalue_mul_sum_le_laplacian`,
  `WeightedGraph.dirichletEigenvalue_anti`, `WeightedGraph.spectralBottom`,
  `WeightedGraph.spectralBottom_nonneg`, `WeightedGraph.spectralBottom_le_dirichletEigenvalue`,
  `WeightedGraph.spectralBottom_mul_weightedNormSq_le`,
  `WeightedGraph.spectralBottom_eq_sInf_finset`.
- **Finite-subset conjugated Dirichlet operator and heat kernel**:
  `WeightedGraph.euclideanUnit`, `WeightedGraph.dirichletSymmOp`,
  `WeightedGraph.isSymmetric_dirichletSymmOp`,
  `WeightedGraph.dirichletEigenvalue_le_inner_symmOp`,
  `WeightedGraph.dirichletHeatKernel`, `WeightedGraph.dirichletHeatApply`,
  `WeightedGraph.dirichletHeatKernel_symm`, `WeightedGraph.dirichletHeatKernel_add`,
  `WeightedGraph.hasDerivAt_dirichletHeatApply`, `WeightedGraph.hasDerivAt_dirichletHeatKernel`,
  `WeightedGraph.dirichletHeatKernel_nonneg`, `WeightedGraph.parabolic_comparison_finset`,
  `WeightedGraph.sum_dirichletHeatKernel_le_one`, `WeightedGraph.dirichletHeatKernel_le_inv_sqrt`,
  `WeightedGraph.dirichletHeatKernel_mono`, `WeightedGraph.sum_mul_dirichletHeatKernel_diag_eq`,
  `WeightedGraph.exists_eigenvalue_eq_dirichletEigenvalue`,
  `WeightedGraph.exp_neg_dirichletEigenvalue_le_trace`,
  `WeightedGraph.memWeightedLp_dirichletHeatApply`,
  `WeightedGraph.sum_mul_dirichletHeatApply_sq_le`,
  `WeightedGraph.norm_dirichletHeatApply_le`.
- **Concrete witnesses**:
  `WeightedGraph.exists_dirichletHeatKernel_fin2`,
  `WeightedGraph.exists_dirichletEigenvalue_gt_spectralBottom_fin2`.

## References

- F. Bauer, B. Hua, and S.-T. Yau, *Davies–Gaffney–Grigor'yan lemma on graphs*, Comm. Anal.
  Geom. 23 (2015), 1031–1068.
- J. Dodziuk, *Difference equations, isoperimetric inequality and transience of certain random
  walks*, Trans. Amer. Math. Soc. 284 (1984), 787–794.
- M. Keller, D. Lenz, and R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*,
  Grundlehren der mathematischen Wissenschaften 358, Springer, 2021, Chapters 1 and 7.
* Christian Rose, *Gaussian upper heat kernel bounds and Faber-Krahn inequalities on graphs*,
  arXiv:2410.11715 (2024) (source licensed under CC BY 4.0). -/

public section

open scoped InnerProductSpace

namespace WeightedGraph

/-! ### Weighted $\ell^2$ Norm, First Dirichlet Eigenvalue, and Spectral Bottom -/

section VariationalSpectrum

variable {X : Type*}

/-- Pure Dirichlet energy form ($q = 0$) written as a double sum over $X \times X$. -/
theorem schrodingerForm_zero_pot_eq (b : X → X → ℝ) (φ : X →₀ ℝ) :
    schrodingerForm b 0 φ = (1 / 2) * ∑' p : X × X, b p.1 p.2 * (φ p.1 - φ p.2) ^ 2 := by
  rw [schrodingerForm_eq]; simp

/-- Nonnegativity of the pure Dirichlet energy form $h_{b, 0}(\varphi) \ge 0$ for a graph weight
$b$. -/
theorem schrodingerForm_zero_pot_nonneg {b : X → X → ℝ} (hb : IsGraphWeight b) (φ : X →₀ ℝ) :
    0 ≤ schrodingerForm b 0 φ :=
  (schrodingerForm_zero_pot_eq b φ).symm ▸ mul_nonneg (by norm_num)
    (tsum_nonneg fun p ↦ mul_nonneg (hb.nonneg p.1 p.2) (sq_nonneg _))

/-- The squared weighted $\ell^2(X, m)$ norm $\|\varphi\|_{\ell^2(m)}^2 = \sum_x m(x)\varphi(x)^2$
of a finitely supported function $\varphi \in C_c(X)$. -/
@[expose] noncomputable def weightedNormSq (m : X → ℝ) (φ : X →₀ ℝ) : ℝ :=
  ∑ x ∈ φ.support, m x * (φ x) ^ 2

lemma weightedNormSq_def (m : X → ℝ) (φ : X →₀ ℝ) :
    weightedNormSq m φ = ∑ x ∈ φ.support, m x * (φ x) ^ 2 := rfl

lemma weightedNormSq_eq_sum_of_support_subset {m : X → ℝ} {φ : X →₀ ℝ} {U : Finset X}
    (hU : φ.support ⊆ U) : weightedNormSq m φ = ∑ x ∈ U, m x * (φ x) ^ 2 :=
  Finset.sum_subset hU fun x _ hx ↦ by rw [Finsupp.notMem_support_iff.mp hx, sq, mul_zero, mul_zero]

lemma weightedNormSq_eq_tsum (m : X → ℝ) (φ : X →₀ ℝ) :
    weightedNormSq m φ = ∑' x : X, m x * (φ x) ^ 2 :=
  (tsum_eq_sum fun x hx ↦ by rw [Finsupp.notMem_support_iff.mp hx, sq, mul_zero, mul_zero]).symm

@[simp, grind =] lemma weightedNormSq_zero (m : X → ℝ) :
    weightedNormSq m (0 : X →₀ ℝ) = 0 := by simp [weightedNormSq_def]

@[simp, grind =] lemma weightedNormSq_single (m : X → ℝ) (x : X) (c : ℝ) :
    weightedNormSq m (Finsupp.single x c) = m x * c ^ 2 := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  · rw [weightedNormSq_def]; simp [hc]

lemma weightedNormSq_smul (m : X → ℝ) (c : ℝ) (φ : X →₀ ℝ) :
    weightedNormSq m (c • φ) = c ^ 2 * weightedNormSq m φ := by
  rw [weightedNormSq_eq_sum_of_support_subset Finsupp.support_smul, weightedNormSq_def,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

@[simp, grind =] lemma weightedNormSq_neg (m : X → ℝ) (φ : X →₀ ℝ) :
    weightedNormSq m (-φ) = weightedNormSq m φ := by simpa using weightedNormSq_smul m (-1) φ

lemma weightedNormSq_nonneg {m : X → ℝ} (hm : ∀ x, 0 ≤ m x) (φ : X →₀ ℝ) :
    0 ≤ weightedNormSq m φ := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hm x) (sq_nonneg _)

/-- For a strictly positive vertex weight $m > 0$, every nonzero $\varphi \in C_c(X)$ has strictly
positive weighted norm squared. -/
theorem weightedNormSq_pos_of_ne_zero {m : X → ℝ} (hm : ∀ x, 0 < m x) {φ : X →₀ ℝ}
    (hφ : φ ≠ 0) : 0 < weightedNormSq m φ := by
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hφ
  exact Finset.sum_pos (fun y hy ↦ mul_pos (hm y) (sq_pos_of_ne_zero
    (Finsupp.mem_support_iff.mp hy))) ⟨x, hx⟩

@[simp, grind =] lemma weightedNormSq_eq_zero_iff {m : X → ℝ} (hm : ∀ x, 0 < m x) (φ : X →₀ ℝ) :
    weightedNormSq m φ = 0 ↔ φ = 0 :=
  ⟨fun h ↦ by by_contra hne; exact ne_of_gt (weightedNormSq_pos_of_ne_zero hm hne) h,
    fun h ↦ by simp [h]⟩

/-- The squared weighted norm `weightedNormSq m φ` agrees with the squared canonical
`WeightedLp m hm 2` norm `‖WeightedLp.ofFinsupp m hm 2 φ‖ ^ 2`. -/
theorem weightedNormSq_eq_norm_sq_weightedLp {m : X → ℝ} (hm : ∀ x, 0 < m x) (φ : X →₀ ℝ) :
    weightedNormSq m φ = ‖WeightedLp.ofFinsupp m hm 2 φ‖ ^ 2 := by
  rw [weightedNormSq_def, WeightedLp.norm_two_sq_ofFinsupp]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The first Dirichlet eigenvalue of a subset $U \subseteq X$:
$\lambda(U) = \inf\{\mathcal{Q}(\varphi) / \|\varphi\|_{\ell^2(m)}^2 \mid
\varphi \in C_c(U),\, \varphi \ne 0\}$, defaulting to $0$ when $U = \emptyset$. -/
@[expose] noncomputable def dirichletEigenvalue (b : X → X → ℝ) (m : X → ℝ) (U : Set X) : ℝ :=
  sInf {r : ℝ | ∃ φ : X →₀ ℝ, φ ≠ 0 ∧ (φ.support : Set X) ⊆ U ∧
    schrodingerForm b 0 φ / weightedNormSq m φ = r}

lemma dirichletEigenvalue_def (b : X → X → ℝ) (m : X → ℝ) (U : Set X) :
    dirichletEigenvalue b m U =
      sInf {r : ℝ | ∃ φ : X →₀ ℝ, φ ≠ 0 ∧ (φ.support : Set X) ⊆ U ∧
        schrodingerForm b 0 φ / weightedNormSq m φ = r} := rfl

@[simp, grind =] lemma dirichletEigenvalue_empty (b : X → X → ℝ) (m : X → ℝ) :
    dirichletEigenvalue b m ∅ = 0 := by
  rw [dirichletEigenvalue_def]
  have hemp : {r : ℝ | ∃ φ : X →₀ ℝ, φ ≠ 0 ∧ (φ.support : Set X) ⊆ (∅ : Set X) ∧
      schrodingerForm b 0 φ / weightedNormSq m φ = r} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.subset_empty_iff, Finset.coe_eq_empty,
      Finsupp.support_eq_empty, Set.mem_empty_iff_false, iff_false]
    rintro ⟨φ, hφ, rfl, _⟩; exact hφ rfl
  rw [hemp, Real.sInf_empty]

private lemma bddBelow_rayleighQuotientSet {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (U : Set X) :
    BddBelow {r : ℝ | ∃ φ : X →₀ ℝ, φ ≠ 0 ∧ (φ.support : Set X) ⊆ U ∧
      schrodingerForm b 0 φ / weightedNormSq m φ = r} :=
  ⟨0, fun _ ⟨φ, hφ, _, h⟩ ↦ h ▸ div_nonneg (schrodingerForm_zero_pot_nonneg hb φ)
    (le_of_lt (weightedNormSq_pos_of_ne_zero hm hφ))⟩

/-- Nonnegativity of the first Dirichlet eigenvalue $\lambda(U) \ge 0$ for every subset
$U \subseteq X$. -/
theorem dirichletEigenvalue_nonneg {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (U : Set X) : 0 ≤ dirichletEigenvalue b m U :=
  Real.sInf_nonneg fun _ ⟨φ, hφ, _, h⟩ ↦ h ▸ div_nonneg (schrodingerForm_zero_pot_nonneg hb φ)
    (le_of_lt (weightedNormSq_pos_of_ne_zero hm hφ))

/-- Every nonzero test function $\varphi \in C_c(U)$ bounds $\lambda(U)$ from above by its
Rayleigh quotient. -/
theorem dirichletEigenvalue_le_div {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {U : Set X} {φ : X →₀ ℝ} (hφ : φ ≠ 0) (hsupp : (φ.support : Set X) ⊆ U) :
    dirichletEigenvalue b m U ≤ schrodingerForm b 0 φ / weightedNormSq m φ :=
  csInf_le (bddBelow_rayleighQuotientSet hb hm U) ⟨φ, hφ, hsupp, rfl⟩

/-- **Rayleigh–Ritz inequality** for $\lambda(U)$: for every $\varphi \in C_c(X)$ supported in $U$
(including $\varphi = 0$ and $U = \emptyset$),
$\lambda(U)\,\|\varphi\|_{\ell^2(m)}^2 \le h_{b, 0}(\varphi)$. -/
theorem dirichletEigenvalue_mul_weightedNormSq_le {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) {U : Set X} {φ : X →₀ ℝ} (hsupp : (φ.support : Set X) ⊆ U) :
    dirichletEigenvalue b m U * weightedNormSq m φ ≤ schrodingerForm b 0 φ := by
  by_cases hφ : φ = 0
  · simp [hφ]
  · exact (le_div_iff₀ (weightedNormSq_pos_of_ne_zero hm hφ)).mp
      (dirichletEigenvalue_le_div hb hm hφ hsupp)

/-- Optimality of $\lambda(U)$ on a nonempty domain $U$: if $c\,\|\varphi\|_{\ell^2(m)}^2 \le
h_{b, 0}(\varphi)$ for all $\varphi \in C_c(U)$, then $c \le \lambda(U)$. -/
theorem le_dirichletEigenvalue {b : X → X → ℝ} {m : X → ℝ} (hm : ∀ x, 0 < m x) {U : Set X}
    (hU : U.Nonempty) {c : ℝ}
    (hc : ∀ φ : X →₀ ℝ, (φ.support : Set X) ⊆ U → c * weightedNormSq m φ ≤ schrodingerForm b 0 φ) :
    c ≤ dirichletEigenvalue b m U := by
  obtain ⟨x, hx⟩ := hU
  have hsub : ((Finsupp.single x (1 : ℝ)).support : Set X) ⊆ U := fun y hy ↦ by
    classical exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hy)) ▸ hx
  refine le_csInf ⟨_, ⟨Finsupp.single x 1, Finsupp.single_ne_zero.mpr one_ne_zero, hsub, rfl⟩⟩ ?_
  rintro r ⟨φ, hφ, hsupp, rfl⟩
  exact (le_div_iff₀ (weightedNormSq_pos_of_ne_zero hm hφ)).mpr (hc φ hsupp)

/-- Evaluation of the pure Dirichlet form at a point mass $\delta_x$:
$h_{b, 0}(\delta_x) = \deg_b(x)$. -/
theorem schrodingerForm_zero_pot_single {b : X → X → ℝ} (hb : IsGraphWeight b) (x : X) (c : ℝ) :
    schrodingerForm b 0 (Finsupp.single x c) = c ^ 2 * weightedDegree b x := by
  have hg := green_formula_finsupp (q := 0) hb (Finsupp.single x c) (Finsupp.single x c)
  rw [schrodingerForm_def, ← hg]; classical
  rw [Finset.sum_subset Finsupp.support_single_subset fun y _ hy ↦ by
      rw [Finsupp.notMem_support_iff.mp hy, zero_mul],
    Finset.sum_singleton, Finsupp.single_eq_same, formalSchrodinger_zero_pot,
    formalLaplacian_eq_deg_mul_sub hb (inFormalDomain_finsupp b _), Finsupp.single_eq_same]
  have hzero : (∑' y : X, b x y * Finsupp.single x c y) = 0 := by
    refine (tsum_eq_sum (s := ∅) fun y _ ↦ ?_).trans Finset.sum_empty
    by_cases hyx : y = x
    · subst hyx; rw [hb.diag, zero_mul]
    · rw [Finsupp.single_eq_of_ne hyx, mul_zero]
  rw [hzero, sub_zero]; ring

/-- Upper bound on $\lambda(U)$ by the normalized vertex degree $\deg_b(x) / m(x)$ at any vertex
$x \in U$. -/
theorem dirichletEigenvalue_le_deg_div {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {U : Set X} {x : X} (hx : x ∈ U) :
    dirichletEigenvalue b m U ≤ weightedDegree b x / m x := by
  have hsub : ((Finsupp.single x (1 : ℝ)).support : Set X) ⊆ U := fun y hy ↦ by
    classical exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hy)) ▸ hx
  have hle := dirichletEigenvalue_le_div hb hm (Finsupp.single_ne_zero.mpr one_ne_zero) hsub
  rw [schrodingerForm_zero_pot_single hb, weightedNormSq_single] at hle; simpa using hle

/-- Exact evaluation of the first Dirichlet eigenvalue on a singleton $\{x\}$:
$\lambda(\{x\}) = \deg_b(x) / m(x)$. -/
theorem dirichletEigenvalue_singleton {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (x : X) :
    dirichletEigenvalue b m ({x} : Set X) = weightedDegree b x / m x := by
  refine le_antisymm (dirichletEigenvalue_le_deg_div hb hm (Set.mem_singleton x)) ?_
  refine le_dirichletEigenvalue hm (Set.singleton_nonempty x) fun φ hsupp ↦ ?_
  have hφ : φ = Finsupp.single x (φ x) := by
    ext y; by_cases hyx : y = x
    · subst hyx; simp
    · rw [Finsupp.notMem_support_iff.mp fun hy ↦ hyx (Set.mem_singleton_iff.mp (hsupp hy)),
        Finsupp.single_eq_of_ne hyx]
  rw [hφ, weightedNormSq_single, schrodingerForm_zero_pot_single hb]
  exact le_of_eq (by field_simp [(hm x).ne'])

private noncomputable def finsetOnFinsupp (U : Finset X) {f : X → ℝ}
    (hf : ∀ x, x ∉ U → f x = 0) : X →₀ ℝ :=
  Finsupp.onFinset U f fun x hx ↦ by by_contra h; exact hx (hf x h)

private lemma coe_finsetOnFinsupp (U : Finset X) {f : X → ℝ} (hf : ∀ x, x ∉ U → f x = 0) :
    (finsetOnFinsupp U hf : X → ℝ) = f := funext fun _ ↦ rfl

private lemma support_finsetOnFinsupp_subset (U : Finset X) {f : X → ℝ}
    (hf : ∀ x, x ∉ U → f x = 0) : (finsetOnFinsupp U hf).support ⊆ U :=
  Finsupp.support_onFinset_subset

/-- **Finite-domain Green's formula and Rayleigh inequality** for an arbitrary function
$f : X \to \mathbb{R}$ vanishing outside a finite set $U$:
$\sum_{x \in U} f(x)(L_b f)(x) = \frac{1}{2}\sum_{x, y} b(x, y)(f(x) - f(y))^2$. -/
theorem finset_green_formula_zero_compl {b : X → X → ℝ} (hb : IsGraphWeight b) (U : Finset X)
    {f : X → ℝ} (hf : ∀ x, x ∉ U → f x = 0) :
    ∑ x ∈ U, f x * formalLaplacian b f x =
      (1 / 2) * ∑' p : X × X, b p.1 p.2 * (f p.1 - f p.2) ^ 2 := by
  let φ := finsetOnFinsupp U hf
  have hφ : (φ : X → ℝ) = f := coe_finsetOnFinsupp U hf
  have hg := green_formula_finsupp (q := 0) hb φ φ
  rw [← schrodingerForm_def, schrodingerForm_zero_pot_eq] at hg
  simp only [formalSchrodinger_zero_pot, hφ] at hg
  rw [← hg]
  exact (Finset.sum_subset (support_finsetOnFinsupp_subset U hf) fun x _ hx ↦ by
    have hfx : f x = 0 := by rw [← hφ]; exact Finsupp.notMem_support_iff.mp hx
    rw [hfx, zero_mul]).symm

/-- Rayleigh inequality on a finite subset $U$ in terms of the formal Laplacian $L_b$: for any
$f : X \to \mathbb{R}$ vanishing outside $U$,
$\lambda(U)\sum_{x \in U} m(x) f(x)^2 \le \sum_{x \in U} f(x)(L_b f)(x)$. -/
theorem dirichletEigenvalue_mul_sum_le_laplacian {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (U : Finset X) {f : X → ℝ} (hf : ∀ x, x ∉ U → f x = 0) :
    dirichletEigenvalue b m (U : Set X) * (∑ x ∈ U, m x * (f x) ^ 2) ≤
      ∑ x ∈ U, f x * formalLaplacian b f x := by
  let φ := finsetOnFinsupp U hf
  have hφ : (φ : X → ℝ) = f := coe_finsetOnFinsupp U hf
  have hray := dirichletEigenvalue_mul_weightedNormSq_le hb hm (U := (U : Set X))
    (Finset.coe_subset.mpr (support_finsetOnFinsupp_subset U hf))
  rw [weightedNormSq_eq_sum_of_support_subset (support_finsetOnFinsupp_subset U hf),
    schrodingerForm_zero_pot_eq] at hray
  have hL : ∑ x ∈ U, m x * φ x ^ 2 = ∑ x ∈ U, m x * f x ^ 2 := by simp [hφ]
  have hR : (1 / 2 : ℝ) * ∑' p : X × X, b p.1 p.2 * (φ p.1 - φ p.2) ^ 2 =
      (1 / 2) * ∑' p : X × X, b p.1 p.2 * (f p.1 - f p.2) ^ 2 := by simp [hφ]
  rw [hL, hR] at hray
  exact hray.trans_eq (finset_green_formula_zero_compl hb U hf).symm

/-- **Domain monotonicity of the first Dirichlet eigenvalue**: if $\emptyset \ne U \subseteq V$,
then $\lambda(V) \le \lambda(U)$. -/
theorem dirichletEigenvalue_anti {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {U V : Set X} (hU : U.Nonempty) (hUV : U ⊆ V) :
    dirichletEigenvalue b m V ≤ dirichletEigenvalue b m U :=
  le_dirichletEigenvalue hm hU fun _ hsupp ↦
    dirichletEigenvalue_mul_weightedNormSq_le hb hm (hsupp.trans hUV)

/-- The bottom of the spectrum $\Lambda(b, m) = \inf_{\emptyset \ne U \subseteq X} \lambda(U)$
of the Dirichlet Laplacian on $(X, b, m)$, defaulting to $0$ when $X$ is empty. -/
@[expose] noncomputable def spectralBottom (b : X → X → ℝ) (m : X → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ U : Set X, U.Nonempty ∧ dirichletEigenvalue b m U = r}

lemma spectralBottom_def (b : X → X → ℝ) (m : X → ℝ) :
    spectralBottom b m =
      sInf {r : ℝ | ∃ U : Set X, U.Nonempty ∧ dirichletEigenvalue b m U = r} := rfl

/-- Nonnegativity of the bottom of the spectrum $\Lambda(b, m) \ge 0$. -/
theorem spectralBottom_nonneg {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) : 0 ≤ spectralBottom b m :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ dirichletEigenvalue_nonneg hb hm _

/-- For every nonempty subset $U \subseteq X$, $\Lambda(b, m) \le \lambda(U)$. -/
theorem spectralBottom_le_dirichletEigenvalue {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {U : Set X} (hU : U.Nonempty) :
    spectralBottom b m ≤ dirichletEigenvalue b m U :=
  csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ dirichletEigenvalue_nonneg hb hm _⟩ ⟨U, hU, rfl⟩

/-- For every finite nonempty subset $B \subseteq X$, $\Lambda(b, m) \le \lambda(B)$. -/
theorem spectralBottom_le_dirichletEigenvalue_finset {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) {B : Finset X} (hB : B.Nonempty) :
    spectralBottom b m ≤ dirichletEigenvalue b m (B : Set X) :=
  spectralBottom_le_dirichletEigenvalue hb hm (Finset.coe_nonempty.mpr hB)

/-- **Global Rayleigh–Ritz inequality** for $\Lambda(b, m)$: for all $\varphi \in C_c(X)$,
$\Lambda(b, m)\,\|\varphi\|_{\ell^2(m)}^2 \le h_{b, 0}(\varphi)$. -/
theorem spectralBottom_mul_weightedNormSq_le {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (φ : X →₀ ℝ) :
    spectralBottom b m * weightedNormSq m φ ≤ schrodingerForm b 0 φ := by
  by_cases hφ : φ = 0
  · simp [hφ]
  · exact (mul_le_mul_of_nonneg_right (spectralBottom_le_dirichletEigenvalue hb hm
      (Finset.coe_nonempty.mpr (Finsupp.support_nonempty_iff.mpr hφ)))
      (weightedNormSq_nonneg (fun x ↦ le_of_lt (hm x)) φ)).trans
      (dirichletEigenvalue_mul_weightedNormSq_le hb hm Set.Subset.rfl)

/-- Optimality of $\Lambda(b, m)$ on a nonempty vertex set $X$: if $c\,\|\varphi\|_{\ell^2(m)}^2
\le h_{b, 0}(\varphi)$ for all $\varphi \in C_c(X)$, then $c \le \Lambda(b, m)$. -/
theorem le_spectralBottom [Nonempty X] {b : X → X → ℝ} {m : X → ℝ} (hm : ∀ x, 0 < m x) {c : ℝ}
    (hc : ∀ φ : X →₀ ℝ, c * weightedNormSq m φ ≤ schrodingerForm b 0 φ) :
    c ≤ spectralBottom b m := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine le_csInf ⟨_, ⟨{x}, Set.singleton_nonempty x, rfl⟩⟩ ?_
  rintro _ ⟨U, hU, rfl⟩; exact le_dirichletEigenvalue hm hU fun φ _ ↦ hc φ

/-- Exhaustion of $\Lambda(b, m)$ over finite nonempty subsets $B \subseteq X$:
$\Lambda(b, m) = \inf_{B \in \mathcal{P}_{\mathrm{fin}}(X),\, B \ne \emptyset} \lambda(B)$. -/
theorem spectralBottom_eq_sInf_finset {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) :
    spectralBottom b m =
      sInf {r : ℝ | ∃ B : Finset X, B.Nonempty ∧ dirichletEigenvalue b m (B : Set X) = r} := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    refine le_antisymm ?_ ?_
    · exact le_csInf ⟨_, ⟨{x₀}, Finset.singleton_nonempty x₀, rfl⟩⟩ fun _ ⟨B, hB, h⟩ ↦
        h ▸ spectralBottom_le_dirichletEigenvalue_finset hb hm hB
    · refine @le_spectralBottom X ⟨x₀⟩ b m hm _ fun φ ↦ ?_
      by_cases hφ : φ = 0
      · simp [hφ]
      · have hle : sInf {r : ℝ | ∃ B : Finset X, B.Nonempty ∧
            dirichletEigenvalue b m (B : Set X) = r} ≤
            dirichletEigenvalue b m (φ.support : Set X) :=
          csInf_le ⟨0, fun _ ⟨B, _, h⟩ ↦ h ▸ dirichletEigenvalue_nonneg hb hm (B : Set X)⟩
            ⟨φ.support, Finsupp.support_nonempty_iff.mpr hφ, rfl⟩
        exact (mul_le_mul_of_nonneg_right hle
          (weightedNormSq_nonneg (fun x ↦ le_of_lt (hm x)) φ)).trans
          (dirichletEigenvalue_mul_weightedNormSq_le hb hm Set.Subset.rfl)
  · rw [not_nonempty_iff] at hX
    have h1 : {r : ℝ | ∃ U : Set X, U.Nonempty ∧ dirichletEigenvalue b m U = r} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨U, ⟨x, _⟩, _⟩; exact hX.false x
    have h2 : {r : ℝ | ∃ B : Finset X, B.Nonempty ∧
        dirichletEigenvalue b m (B : Set X) = r} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨B, ⟨x, _⟩, _⟩; exact hX.false x
    rw [spectralBottom_def, h1, h2]

end VariationalSpectrum

/-! ### Finite-Subset Dirichlet Operator $H_U$ and Dirichlet Heat Kernel $p_t^U(x, y)$ -/

section FiniteDirichletHeatKernel

variable {X : Type*}

/-- The standard orthonormal basis vector $e_x \in \mathbb{R}^U$ at $x \in U$, defined without
requiring a `[DecidableEq X]` binder. -/
@[expose] noncomputable def euclideanUnit {U : Finset X} (x : U) : EuclideanSpace ℝ U :=
  have := Classical.decEq X; EuclideanSpace.single x (1 : ℝ)

lemma euclideanUnit_def [DecidableEq X] {U : Finset X} (x : U) :
    euclideanUnit x = EuclideanSpace.single x (1 : ℝ) := by
  dsimp only [euclideanUnit]; congr 1; exact Subsingleton.elim _ _

@[simp, grind =] lemma euclideanUnit_apply [DecidableEq X] {U : Finset X} (x y : U) :
    euclideanUnit x y = if y = x then 1 else 0 := by rw [euclideanUnit_def, PiLp.single_apply]

@[simp, grind =] lemma euclideanUnit_apply_self {U : Finset X} (x : U) :
    euclideanUnit x x = 1 := by classical simp

lemma euclideanUnit_apply_of_ne {U : Finset X} {x y : U} (h : y ≠ x) :
    euclideanUnit x y = 0 := by classical simp [h]

@[simp, grind =] lemma inner_euclideanUnit_left {U : Finset X} (x : U) (v : EuclideanSpace ℝ U) :
    ⟪euclideanUnit x, v⟫_ℝ = v x := by
  classical simp [euclideanUnit_def, EuclideanSpace.inner_single_left]

@[simp, grind =] lemma inner_euclideanUnit_right {U : Finset X} (v : EuclideanSpace ℝ U) (x : U) :
    ⟪v, euclideanUnit x⟫_ℝ = v x := by
  classical simp [euclideanUnit_def, EuclideanSpace.inner_single_right]

@[simp, grind =] lemma norm_euclideanUnit {U : Finset X} (x : U) : ‖euclideanUnit x‖ = 1 := by
  have hsq : ‖euclideanUnit x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_euclideanUnit_left, euclideanUnit_apply_self]
  nlinarith [norm_nonneg (euclideanUnit x)]

lemma sum_smul_euclideanUnit {U : Finset X} (v : EuclideanSpace ℝ U) :
    ∑ x : U, v x • euclideanUnit x = v := by
  classical
  ext y
  have hcoe : (∑ x : U, v x • euclideanUnit x) y = ∑ x : U, (v x • euclideanUnit x) y := by
    induction (Finset.univ : Finset U) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
  rw [hcoe]; simp [PiLp.smul_apply, smul_eq_mul, euclideanUnit_apply]

/-- The symmetric Dirichlet operator $H_U : \mathbb{R}^U \to \mathbb{R}^U$ obtained by conjugating
the finite-domain Dirichlet Laplacian $\Delta^U$ under $f \mapsto \sqrt{m}\,f$:
$(H_U u)(x) = \frac{\deg_b(x)}{m(x)}\,u(x) -
\sum_{y \in U} \frac{b(x, y)}{\sqrt{m(x)m(y)}}\,u(y)$. -/
@[expose] noncomputable def dirichletSymmOp (b : X → X → ℝ) (m : X → ℝ) (U : Finset X) :
    EuclideanSpace ℝ U →L[ℝ] EuclideanSpace ℝ U :=
  let f : (U → ℝ) →ₗ[ℝ] (U → ℝ) :=
    { toFun := fun u x ↦ (weightedDegree b x.val / m x.val) * u x -
        ∑ y : U, (b x.val y.val / Real.sqrt (m x.val * m y.val)) * u y
      map_add' := fun u v ↦ by
        ext x; simp only [Pi.add_apply]
        have hs : (∑ y : U, (b x.val y.val / Real.sqrt (m x.val * m y.val)) * (u y + v y)) =
            (∑ y : U, (b x.val y.val / Real.sqrt (m x.val * m y.val)) * u y) +
              ∑ y : U, (b x.val y.val / Real.sqrt (m x.val * m y.val)) * v y := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hs]; ring
      map_smul' := fun c u ↦ by
        ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hs : (∑ y : U, (b x.val y.val / Real.sqrt (m x.val * m y.val)) * (c * u y)) =
            c * ∑ y : U, (b x.val y.val / Real.sqrt (m x.val * m y.val)) * u y := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hs]; ring }
  ((WithLp.linearEquiv 2 ℝ (U → ℝ)).symm.toLinearMap.comp
    (f.comp (WithLp.linearEquiv 2 ℝ (U → ℝ)).toLinearMap)).toContinuousLinearMap

@[simp, grind =] lemma dirichletSymmOp_apply (b : X → X → ℝ) (m : X → ℝ) (U : Finset X)
    (u : EuclideanSpace ℝ U) (x : U) : dirichletSymmOp b m U u x =
      (weightedDegree b x.val / m x.val) * u x -
        ∑ y : U, (b x.val y.val / Real.sqrt (m x.val * m y.val)) * u y := rfl

lemma dirichletSymmOp_def (b : X → X → ℝ) (m : X → ℝ) (U : Finset X) (u : EuclideanSpace ℝ U) :
    dirichletSymmOp b m U u = WithLp.toLp 2 fun x : U ↦
      (weightedDegree b x.val / m x.val) * u x -
        ∑ y : U, (b x.val y.val / Real.sqrt (m x.val * m y.val)) * u y := by
  ext x; exact dirichletSymmOp_apply b m U u x

/-- The conjugated finite-domain Dirichlet operator $H_U$ is symmetric on $\mathbb{R}^U$. -/
theorem isSymmetric_dirichletSymmOp {b : X → X → ℝ} (hb : IsGraphWeight b) (m : X → ℝ)
    (U : Finset X) :
    (dirichletSymmOp b m U : EuclideanSpace ℝ U →ₗ[ℝ] EuclideanSpace ℝ U).IsSymmetric := by
  intro u v
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ContinuousLinearMap.coe_coe,
    dirichletSymmOp_apply]
  have h1 : (∑ x : U, v x * ((weightedDegree b x.val / m x.val) * u x -
        ∑ y : U, (b x.val y.val / Real.sqrt (m x.val * m y.val)) * u y)) =
      (∑ x : U, (weightedDegree b x.val / m x.val) * u x * v x) -
        ∑ x : U, ∑ y : U, (b x.val y.val / Real.sqrt (m x.val * m y.val)) * u y * v x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [mul_sub, Finset.mul_sum]; congr 1; · ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ x : U, ((weightedDegree b x.val / m x.val) * v x -
        ∑ y : U, (b x.val y.val / Real.sqrt (m x.val * m y.val)) * v y) * u x) =
      (∑ x : U, (weightedDegree b x.val / m x.val) * u x * v x) -
        ∑ x : U, ∑ y : U, (b x.val y.val / Real.sqrt (m x.val * m y.val)) * v y * u x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [sub_mul, Finset.sum_mul]; congr 1; ring
  rw [h1, h2]; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
    rw [hb.symm y.val x.val, mul_comm (m y.val) (m x.val)]; ring

/-- Self-adjointness of $H_U$ as a bounded linear operator on $\mathbb{R}^U$. -/
theorem isSelfAdjoint_dirichletSymmOp {b : X → X → ℝ} (hb : IsGraphWeight b) (m : X → ℝ)
    (U : Finset X) : IsSelfAdjoint (dirichletSymmOp b m U) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_dirichletSymmOp hb m U)

private noncomputable def euclideanToFinsupp (m : X → ℝ) (U : Finset X)
    (u : EuclideanSpace ℝ U) : X →₀ ℝ := by
  classical
  exact Finsupp.onFinset U
    (fun x ↦ if hx : x ∈ U then u ⟨x, hx⟩ / Real.sqrt (m x) else 0)
    fun x hx ↦ by by_contra hnot; simp [hnot] at hx

private lemma euclideanToFinsupp_apply_mem {m : X → ℝ} {U : Finset X} (u : EuclideanSpace ℝ U)
    {x : X} (hx : x ∈ U) : euclideanToFinsupp m U u x = u ⟨x, hx⟩ / Real.sqrt (m x) := by
  classical change (if h : x ∈ U then u ⟨x, h⟩ / Real.sqrt (m x) else 0) = _; simp [hx]

private lemma euclideanToFinsupp_apply_notMem {m : X → ℝ} {U : Finset X} (u : EuclideanSpace ℝ U)
    {x : X} (hx : x ∉ U) : euclideanToFinsupp m U u x = 0 := by
  classical change (if h : x ∈ U then u ⟨x, h⟩ / Real.sqrt (m x) else 0) = _; simp [hx]

private lemma support_euclideanToFinsupp_subset (m : X → ℝ) (U : Finset X)
    (u : EuclideanSpace ℝ U) : (euclideanToFinsupp m U u).support ⊆ U := fun x hx ↦ by
  by_contra hnot; exact Finsupp.mem_support_iff.mp hx (euclideanToFinsupp_apply_notMem u hnot)

private lemma weightedNormSq_euclideanToFinsupp {m : X → ℝ} (hm : ∀ x, 0 < m x) (U : Finset X)
    (u : EuclideanSpace ℝ U) : weightedNormSq m (euclideanToFinsupp m U u) = ‖u‖ ^ 2 := by
  rw [weightedNormSq_eq_sum_of_support_subset (support_euclideanToFinsupp_subset m U u),
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_attach U]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [euclideanToFinsupp_apply_mem u x.property, div_pow, Real.sq_sqrt (le_of_lt (hm x.val))]
  field_simp [(hm x.val).ne']

private lemma formalLaplacian_euclideanToFinsupp {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (U : Finset X) (u : EuclideanSpace ℝ U) (x : U) :
    formalLaplacian b (euclideanToFinsupp m U u) x.val =
      Real.sqrt (m x.val) * dirichletSymmOp b m U u x := by
  let φ := euclideanToFinsupp m U u
  rw [formalLaplacian_eq_deg_mul_sub hb (inFormalDomain_finsupp b φ) x.val, dirichletSymmOp_apply]
  have htsum : (∑' y : X, b x.val y * φ y) =
      ∑ y : U, b x.val y.val * (u y / Real.sqrt (m y.val)) := by
    rw [tsum_eq_sum (s := U) fun y hy ↦ by
      rw [euclideanToFinsupp_apply_notMem u hy, mul_zero], ← Finset.sum_attach U]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [euclideanToFinsupp_apply_mem u y.property]
  rw [htsum, euclideanToFinsupp_apply_mem u x.property, mul_sub, Finset.mul_sum]
  have hpos : 0 < Real.sqrt (m x.val) := Real.sqrt_pos.mpr (hm x.val)
  have hsq : Real.sqrt (m x.val) * Real.sqrt (m x.val) = m x.val :=
    Real.mul_self_sqrt (le_of_lt (hm x.val))
  congr 1
  · calc weightedDegree b x.val * (u x / Real.sqrt (m x.val))
        = (Real.sqrt (m x.val) * (weightedDegree b x.val * u x)) /
            (Real.sqrt (m x.val) * Real.sqrt (m x.val)) := by
          rw [mul_div_mul_left _ _ hpos.ne', mul_div_assoc]
      _ = Real.sqrt (m x.val) * ((weightedDegree b x.val / m x.val) * u x) := by rw [hsq]; ring
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Real.sqrt_mul (le_of_lt (hm x.val))]
    field_simp [hpos.ne', (Real.sqrt_pos.mpr (hm y.val)).ne']

private lemma schrodingerForm_euclideanToFinsupp {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (U : Finset X) (u : EuclideanSpace ℝ U) :
    schrodingerForm b 0 (euclideanToFinsupp m U u) = ⟪u, dirichletSymmOp b m U u⟫_ℝ := by
  let φ := euclideanToFinsupp m U u
  rw [schrodingerForm_def, ← green_formula_finsupp (q := 0) hb φ φ,
    Finset.sum_subset (support_euclideanToFinsupp_subset m U u) fun x _ hx ↦ by
      rw [Finsupp.notMem_support_iff.mp hx, zero_mul],
    ← Finset.sum_attach U, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [formalSchrodinger_zero_pot, formalLaplacian_euclideanToFinsupp hb hm U u x,
    euclideanToFinsupp_apply_mem u x.property, RCLike.inner_apply, conj_trivial]
  field_simp [(Real.sqrt_pos.mpr (hm x.val)).ne']

/-- **Spectral coercivity of $H_U$**: for every $u \in \mathbb{R}^U$,
$\lambda(U)\,\|u\|^2 \le \langle u, H_U u \rangle_{\mathbb{R}}$. -/
theorem dirichletEigenvalue_le_inner_symmOp {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) (U : Finset X) (u : EuclideanSpace ℝ U) :
    dirichletEigenvalue b m (U : Set X) * ‖u‖ ^ 2 ≤ ⟪u, dirichletSymmOp b m U u⟫_ℝ := by
  rw [← weightedNormSq_euclideanToFinsupp hm U u, ← schrodingerForm_euclideanToFinsupp hb hm U u]
  exact dirichletEigenvalue_mul_weightedNormSq_le hb hm
    (Finset.coe_subset.mpr (support_euclideanToFinsupp_subset m U u))

/-- Positive semidefiniteness of $H_U$: $\langle u, H_U u \rangle_{\mathbb{R}} \ge 0$ for all
$u \in \mathbb{R}^U$. -/
theorem inner_dirichletSymmOp_nonneg {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (U : Finset X) (u : EuclideanSpace ℝ U) :
    0 ≤ ⟪u, dirichletSymmOp b m U u⟫_ℝ :=
  (mul_nonneg (dirichletEigenvalue_nonneg hb hm (U : Set X)) (sq_nonneg ‖u‖)).trans
    (dirichletEigenvalue_le_inner_symmOp hb hm U u)

/-- The finite-subset Dirichlet heat kernel $p_t^U(x, y)$ on $U \subseteq X$:
$p_t^U(x, y) = (m(x) m(y))^{-1/2} \langle e_x, e^{-t H_U} e_y \rangle_{\mathbb{R}}$ for
$x, y \in U$, and $0$ if $x \notin U$ or $y \notin U$. -/
@[expose] noncomputable def dirichletHeatKernel (b : X → X → ℝ) (m : X → ℝ) (U : Finset X) (t : ℝ)
    (x y : X) : ℝ := by
  classical
  exact if hx : x ∈ U then
    if hy : y ∈ U then
      (Real.sqrt (m x * m y))⁻¹ *
        ⟪euclideanUnit ⟨x, hx⟩,
          NormedSpace.exp ((-t) • dirichletSymmOp b m U) (euclideanUnit ⟨y, hy⟩)⟫_ℝ
    else 0
  else 0

lemma dirichletHeatKernel_def (b : X → X → ℝ) (m : X → ℝ) (U : Finset X) (t : ℝ) (x y : X) :
    dirichletHeatKernel b m U t x y = by
      classical
      exact if hx : x ∈ U then if hy : y ∈ U then (Real.sqrt (m x * m y))⁻¹ *
        ⟪euclideanUnit ⟨x, hx⟩,
          NormedSpace.exp ((-t) • dirichletSymmOp b m U) (euclideanUnit ⟨y, hy⟩)⟫_ℝ
      else 0 else 0 := rfl

lemma dirichletHeatKernel_of_mem {b : X → X → ℝ} {m : X → ℝ} {U : Finset X} (t : ℝ) {x y : X}
    (hx : x ∈ U) (hy : y ∈ U) : dirichletHeatKernel b m U t x y =
      (Real.sqrt (m x * m y))⁻¹ *
        ⟪euclideanUnit ⟨x, hx⟩,
          NormedSpace.exp ((-t) • dirichletSymmOp b m U) (euclideanUnit ⟨y, hy⟩)⟫_ℝ := by
  classical change (if hx' : x ∈ U then if hy' : y ∈ U then _ else 0 else 0) = _; simp [hx, hy]

@[simp, grind =] lemma dirichletHeatKernel_of_notMem_left (b : X → X → ℝ) (m : X → ℝ)
    {U : Finset X} (t : ℝ) {x : X} (hx : x ∉ U) (y : X) :
    dirichletHeatKernel b m U t x y = 0 := by
  classical change (if hx' : x ∈ U then if hy' : y ∈ U then _ else 0 else 0) = _; simp [hx]

@[simp, grind =] lemma dirichletHeatKernel_of_notMem_right (b : X → X → ℝ) (m : X → ℝ)
    {U : Finset X} (t : ℝ) (x : X) {y : X} (hy : y ∉ U) :
    dirichletHeatKernel b m U t x y = 0 := by
  classical change (if hx' : x ∈ U then if hy' : y ∈ U then _ else 0 else 0) = _; simp [hy]

@[grind =] lemma dirichletHeatKernel_empty (b : X → X → ℝ) (m : X → ℝ) (t : ℝ) (x y : X) :
    dirichletHeatKernel b m ∅ t x y = 0 :=
  dirichletHeatKernel_of_notMem_left b m t (Finset.notMem_empty x) y

/-- On-diagonal initial value $p_0^U(x, x) = m(x)^{-1}$ for $x \in U$. -/
@[simp, grind =] theorem dirichletHeatKernel_zero_self (b : X → X → ℝ) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {U : Finset X} {x : X} (hx : x ∈ U) :
    dirichletHeatKernel b m U 0 x x = (m x)⁻¹ := by
  rw [dirichletHeatKernel_of_mem 0 hx hx, neg_zero, zero_smul, NormedSpace.exp_zero,
    one_apply_eq_self, inner_euclideanUnit_left, euclideanUnit_apply_self, mul_one,
    Real.sqrt_mul_self (le_of_lt (hm x))]

/-- Off-diagonal initial value $p_0^U(x, y) = 0$ for $x \ne y$. -/
@[simp, grind =] theorem dirichletHeatKernel_zero_of_ne (b : X → X → ℝ) (m : X → ℝ)
    (U : Finset X) {x y : X} (hxy : x ≠ y) : dirichletHeatKernel b m U 0 x y = 0 := by
  by_cases hx : x ∈ U
  · by_cases hy : y ∈ U
    · rw [dirichletHeatKernel_of_mem 0 hx hy, neg_zero, zero_smul, NormedSpace.exp_zero,
        one_apply_eq_self, inner_euclideanUnit_left,
        euclideanUnit_apply_of_ne (fun h ↦ hxy (congrArg Subtype.val h)), mul_zero]
    · exact dirichletHeatKernel_of_notMem_right b m 0 x hy
  · exact dirichletHeatKernel_of_notMem_left b m 0 hx y

/-- Full initial-value formula $p_0^U(x, y) = \mathbf{1}_{x \in U \wedge x = y}\, m(x)^{-1}$. -/
theorem dirichletHeatKernel_zero [DecidableEq X] (b : X → X → ℝ) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (U : Finset X) (x y : X) :
    dirichletHeatKernel b m U 0 x y = if x ∈ U ∧ x = y then (m x)⁻¹ else 0 := by
  split_ifs with h
  · rcases h with ⟨hx, rfl⟩; exact dirichletHeatKernel_zero_self b hm hx
  · by_cases hxy : x = y
    · subst hxy; exact dirichletHeatKernel_of_notMem_left b m 0 (fun hx ↦ h ⟨hx, rfl⟩) x
    · exact dirichletHeatKernel_zero_of_ne b m U hxy

private lemma isSelfAdjoint_exp_neg_smul_dirichletSymmOp {b : X → X → ℝ} (hb : IsGraphWeight b)
    (m : X → ℝ) (U : Finset X) (t : ℝ) :
    IsSelfAdjoint (NormedSpace.exp ((-t) • dirichletSymmOp b m U)) := by
  rw [IsSelfAdjoint, NormedSpace.star_exp, star_smul, RCLike.star_def, conj_trivial,
    (isSelfAdjoint_dirichletSymmOp hb m U).star_eq]

private lemma isSymmetric_exp_neg_smul_dirichletSymmOp {b : X → X → ℝ} (hb : IsGraphWeight b)
    (m : X → ℝ) (U : Finset X) (t : ℝ) :
    ((NormedSpace.exp ((-t) • dirichletSymmOp b m U)).toLinearMap).IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_exp_neg_smul_dirichletSymmOp hb m U t)

/-- **Symmetry of the finite-domain Dirichlet heat kernel**:
$p_t^U(x, y) = p_t^U(y, x)$ for all $t \in \mathbb{R}$ and $x, y \in X$. -/
theorem dirichletHeatKernel_symm {b : X → X → ℝ} (hb : IsGraphWeight b) (m : X → ℝ)
    (U : Finset X) (t : ℝ) (x y : X) :
    dirichletHeatKernel b m U t x y = dirichletHeatKernel b m U t y x := by
  by_cases hx : x ∈ U
  · by_cases hy : y ∈ U
    · rw [dirichletHeatKernel_of_mem t hx hy, dirichletHeatKernel_of_mem t hy hx,
        mul_comm (m x) (m y)]
      congr 1
      have hsymm := isSymmetric_exp_neg_smul_dirichletSymmOp hb m U t
        (euclideanUnit ⟨y, hy⟩) (euclideanUnit ⟨x, hx⟩)
      change ⟪(NormedSpace.exp ((-t) • dirichletSymmOp b m U)) (euclideanUnit ⟨y, hy⟩),
          euclideanUnit ⟨x, hx⟩⟫_ℝ = ⟪euclideanUnit ⟨y, hy⟩,
            (NormedSpace.exp ((-t) • dirichletSymmOp b m U)) (euclideanUnit ⟨x, hx⟩)⟫_ℝ at hsymm
      rw [inner_euclideanUnit_left, inner_euclideanUnit_right] at hsymm
      rw [inner_euclideanUnit_left, inner_euclideanUnit_left, hsymm]
    · rw [dirichletHeatKernel_of_notMem_right b m t x hy,
        dirichletHeatKernel_of_notMem_left b m t hy x]
  · rw [dirichletHeatKernel_of_notMem_left b m t hx y,
      dirichletHeatKernel_of_notMem_right b m t y hx]

/-- **Chapman–Kolmogorov semigroup identity** on a finite subset $U$:
$p_{s + t}^U(x, y) = \sum_{z \in U} m(z)\,p_s^U(x, z)\,p_t^U(z, y)$ for all $s, t \in \mathbb{R}$.
-/
theorem dirichletHeatKernel_add {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (U : Finset X) (s t : ℝ) (x y : X) :
    dirichletHeatKernel b m U (s + t) x y =
      ∑ z ∈ U, m z * dirichletHeatKernel b m U s x z * dirichletHeatKernel b m U t z y := by
  by_cases hx : x ∈ U
  · by_cases hy : y ∈ U
    · let A := EuclideanSpace ℝ U →L[ℝ] EuclideanSpace ℝ U
      let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
      rw [dirichletHeatKernel_of_mem (s + t) hx hy,
        show (-(s + t)) • dirichletSymmOp b m U =
          (-s) • dirichletSymmOp b m U + (-t) • dirichletSymmOp b m U from by
            rw [neg_add, add_smul],
        NormedSpace.exp_add_of_commute
          (((Commute.refl (dirichletSymmOp b m U)).smul_left (-s)).smul_right (-t)),
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have hsymm_s :
          ⟪euclideanUnit ⟨x, hx⟩,
            NormedSpace.exp ((-s) • dirichletSymmOp b m U)
              (NormedSpace.exp ((-t) • dirichletSymmOp b m U) (euclideanUnit ⟨y, hy⟩))⟫_ℝ =
          ⟪NormedSpace.exp ((-s) • dirichletSymmOp b m U) (euclideanUnit ⟨x, hx⟩),
            NormedSpace.exp ((-t) • dirichletSymmOp b m U) (euclideanUnit ⟨y, hy⟩)⟫_ℝ :=
        (isSymmetric_exp_neg_smul_dirichletSymmOp hb m U s _ _).symm
      rw [hsymm_s, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_attach U]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [dirichletHeatKernel_of_mem s hx z.property, dirichletHeatKernel_of_mem t z.property hy,
        RCLike.inner_apply, conj_trivial,
        ← inner_euclideanUnit_left z (NormedSpace.exp ((-s) • dirichletSymmOp b m U) _),
        ← inner_euclideanUnit_left z (NormedSpace.exp ((-t) • dirichletSymmOp b m U) _)]
      have hsymm_zx :
          ⟪euclideanUnit z,
            NormedSpace.exp ((-s) • dirichletSymmOp b m U) (euclideanUnit ⟨x, hx⟩)⟫_ℝ =
          ⟪euclideanUnit ⟨x, hx⟩,
            NormedSpace.exp ((-s) • dirichletSymmOp b m U) (euclideanUnit z)⟫_ℝ := by
        have h1 := isSymmetric_exp_neg_smul_dirichletSymmOp hb m U s (euclideanUnit ⟨x, hx⟩)
          (euclideanUnit z)
        rw [real_inner_comm] at h1; exact h1
      rw [hsymm_zx, Real.sqrt_mul (le_of_lt (hm x)), Real.sqrt_mul (le_of_lt (hm x)),
        Real.sqrt_mul (le_of_lt (hm z.val))]
      have hsqz : Real.sqrt (m z.val) * Real.sqrt (m z.val) = m z.val :=
        Real.mul_self_sqrt (le_of_lt (hm z.val))
      field_simp [(Real.sqrt_pos.mpr (hm x)).ne', (Real.sqrt_pos.mpr (hm y)).ne',
        (Real.sqrt_pos.mpr (hm z.val)).ne']
      rw [sq, hsqz]
    · rw [dirichletHeatKernel_of_notMem_right b m (s + t) x hy]
      exact (Finset.sum_eq_zero fun z _ ↦ by
        rw [dirichletHeatKernel_of_notMem_right b m t z hy, mul_zero]).symm
  · rw [dirichletHeatKernel_of_notMem_left b m (s + t) hx y]
    exact (Finset.sum_eq_zero fun z _ ↦ by
      rw [dirichletHeatKernel_of_notMem_left b m s hx z, mul_zero, zero_mul]).symm

/-- The finite-domain Dirichlet heat semigroup action
$(P_t^U f)(y) = \sum_{z \in U} m(z)\,p_t^U(y, z)\,f(z)$. -/
@[expose] noncomputable def dirichletHeatApply (b : X → X → ℝ) (m : X → ℝ) (U : Finset X) (t : ℝ)
    (f : X → ℝ) (y : X) : ℝ :=
  ∑ z ∈ U, m z * dirichletHeatKernel b m U t y z * f z

lemma dirichletHeatApply_def (b : X → X → ℝ) (m : X → ℝ) (U : Finset X) (t : ℝ)
    (f : X → ℝ) (y : X) :
    dirichletHeatApply b m U t f y = ∑ z ∈ U, m z * dirichletHeatKernel b m U t y z * f z := rfl

@[simp, grind =] lemma dirichletHeatApply_of_notMem (b : X → X → ℝ) (m : X → ℝ) {U : Finset X}
    (t : ℝ) (f : X → ℝ) {y : X} (hy : y ∉ U) : dirichletHeatApply b m U t f y = 0 :=
  Finset.sum_eq_zero fun z _ ↦ by
    rw [dirichletHeatKernel_of_notMem_left b m t hy z, mul_zero, zero_mul]

@[simp, grind =] lemma dirichletHeatApply_zero_mem (b : X → X → ℝ) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {U : Finset X} (f : X → ℝ) {y : X} (hy : y ∈ U) :
    dirichletHeatApply b m U 0 f y = f y := by
  rw [dirichletHeatApply_def, Finset.sum_eq_single y]
  · rw [dirichletHeatKernel_zero_self b hm hy, mul_inv_cancel₀ (hm y).ne', one_mul]
  · intro z _ hzy; rw [dirichletHeatKernel_zero_of_ne b m U hzy.symm, mul_zero, zero_mul]
  · exact fun hnot ↦ False.elim (hnot hy)

private noncomputable def funToEuclidean (m : X → ℝ) (U : Finset X) (f : X → ℝ) :
    EuclideanSpace ℝ U :=
  (WithLp.linearEquiv 2 ℝ (U → ℝ)).symm fun z ↦ Real.sqrt (m z.val) * f z.val

private lemma funToEuclidean_apply (m : X → ℝ) (U : Finset X) (f : X → ℝ) (z : U) :
    funToEuclidean m U f z = Real.sqrt (m z.val) * f z.val := rfl

private lemma dirichletHeatApply_eq_exp {b : X → X → ℝ} {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (U : Finset X) (t : ℝ) (f : X → ℝ) {y : X} (hy : y ∈ U) :
    dirichletHeatApply b m U t f y =
      (Real.sqrt (m y))⁻¹ *
        (NormedSpace.exp ((-t) • dirichletSymmOp b m U) (funToEuclidean m U f) ⟨y, hy⟩) := by
  rw [dirichletHeatApply_def, ← Finset.sum_attach U,
    ← sum_smul_euclideanUnit (funToEuclidean m U f), map_sum,
    ← inner_euclideanUnit_left ⟨y, hy⟩ (∑ x : U, _), inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [dirichletHeatKernel_of_mem t hy z.property, map_smul, inner_smul_right,
    funToEuclidean_apply, inner_euclideanUnit_left, Real.sqrt_mul (le_of_lt (hm y))]
  have hsqz : Real.sqrt (m z.val) * Real.sqrt (m z.val) = m z.val :=
    Real.mul_self_sqrt (le_of_lt (hm z.val))
  field_simp [(Real.sqrt_pos.mpr (hm y)).ne', (Real.sqrt_pos.mpr (hm z.val)).ne']
  rw [sq, hsqz]

private lemma inFormalDomain_dirichletHeatApply (b : X → X → ℝ) (m : X → ℝ) (U : Finset X)
    (t : ℝ) (f : X → ℝ) : InFormalDomain b (dirichletHeatApply b m U t f) := fun _ ↦
  summable_of_ne_finset_zero (s := U) fun z hz ↦ by
    rw [dirichletHeatApply_of_notMem b m t f hz, abs_zero, mul_zero]

private lemma euclideanToFinsupp_exp_eq_dirichletHeatApply {b : X → X → ℝ} {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (U : Finset X) (t : ℝ) (f : X → ℝ) :
    (euclideanToFinsupp m U
      (NormedSpace.exp ((-t) • dirichletSymmOp b m U) (funToEuclidean m U f)) : X → ℝ) =
      dirichletHeatApply b m U t f := by
  ext y
  by_cases hy : y ∈ U
  · rw [euclideanToFinsupp_apply_mem _ hy, dirichletHeatApply_eq_exp hm U t f hy, div_eq_inv_mul]
  · rw [euclideanToFinsupp_apply_notMem _ hy, dirichletHeatApply_of_notMem b m t f hy]

/-- **Dirichlet heat equation on a finite subset $U$**: for every initial function
$f : X \to \mathbb{R}$, vertex $y \in U$, and time $t \in \mathbb{R}$,
$\partial_t (P_t^U f)(y) = -m(y)^{-1} (L_b P_t^U f)(y)$. -/
theorem hasDerivAt_dirichletHeatApply {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {U : Finset X} (f : X → ℝ) {y : X} (hy : y ∈ U) (t : ℝ) :
    HasDerivAt (fun s ↦ dirichletHeatApply b m U s f y)
      (-((m y)⁻¹ * formalLaplacian b (dirichletHeatApply b m U t f) y)) t := by
  have heq : (fun s ↦ dirichletHeatApply b m U s f y) =
      fun s ↦ (Real.sqrt (m y))⁻¹ *
        (EuclideanSpace.proj ⟨y, hy⟩
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ U) (funToEuclidean m U f))
            (NormedSpace.exp (s • (-dirichletSymmOp b m U))))) := by
    ext s; rw [dirichletHeatApply_eq_exp hm U s f hy, neg_smul, smul_neg]; rfl
  rw [heq]
  let L : (EuclideanSpace ℝ U →L[ℝ] EuclideanSpace ℝ U) →L[ℝ] ℝ :=
    (Real.sqrt (m y))⁻¹ • (EuclideanSpace.proj ⟨y, hy⟩).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ U) (funToEuclidean m U f))
  have hd := L.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (-dirichletSymmOp b m U) t)
  refine hd.congr_deriv ?_
  change (Real.sqrt (m y))⁻¹ *
      (((-dirichletSymmOp b m U) * NormedSpace.exp (t • (-dirichletSymmOp b m U)))
        (funToEuclidean m U f) ⟨y, hy⟩) = _
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, neg_apply, PiLp.neg_apply,
    show t • (-dirichletSymmOp b m U) = (-t) • dirichletSymmOp b m U from by
      rw [smul_neg, neg_smul],
    ← euclideanToFinsupp_exp_eq_dirichletHeatApply hm U t f,
    formalLaplacian_euclideanToFinsupp hb hm U _ ⟨y, hy⟩]
  have hsq : Real.sqrt (m y) * Real.sqrt (m y) = m y := Real.mul_self_sqrt (le_of_lt (hm y))
  have hpos : Real.sqrt (m y) ≠ 0 := (Real.sqrt_pos.mpr (hm y)).ne'
  set val := (dirichletSymmOp b m U
    ((NormedSpace.exp ((-t) • dirichletSymmOp b m U)) (funToEuclidean m U f))) ⟨y, hy⟩
  calc (Real.sqrt (m y))⁻¹ * -val
      = -((Real.sqrt (m y))⁻¹ * val) := by ring
    _ = -((Real.sqrt (m y) * Real.sqrt (m y))⁻¹ * (Real.sqrt (m y) * val)) := by
          field_simp [hpos]
    _ = -((m y)⁻¹ * (Real.sqrt (m y) * val)) := by rw [hsq]

/-- **Pointwise Dirichlet heat equation for the kernel $p_t^U(x, y)$**: for every $x \in X$,
$y \in U$, and $t \in \mathbb{R}$,
$\partial_t p_t^U(x, y) = -m(y)^{-1} (L_b (p_t^U(x, \cdot)))(y)$. -/
theorem hasDerivAt_dirichletHeatKernel {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {U : Finset X} (x : X) {y : X} (hy : y ∈ U) (t : ℝ) :
    HasDerivAt (fun s ↦ dirichletHeatKernel b m U s x y)
      (-((m y)⁻¹ * formalLaplacian b (dirichletHeatKernel b m U t x) y)) t := by
  classical
  let fx : X → ℝ := fun z ↦ if z = x then (m x)⁻¹ else 0
  by_cases hx : x ∈ U
  · have hfun : ∀ s, dirichletHeatApply b m U s fx = dirichletHeatKernel b m U s x := fun s ↦ by
      ext z
      rw [dirichletHeatApply_def, Finset.sum_eq_single x]
      · simp only [fx, ↓reduceIte]
        rw [dirichletHeatKernel_symm hb m U s z x, mul_comm (m x), mul_assoc,
          mul_inv_cancel₀ (hm x).ne', mul_one]
      · intro w _ hwx; simp [fx, hwx]
      · intro hnot; exact False.elim (hnot hx)
    simpa [hfun] using hasDerivAt_dirichletHeatApply hb hm fx hy t
  · have hzero : ∀ s, dirichletHeatKernel b m U s x = 0 :=
      fun s ↦ funext fun z ↦ dirichletHeatKernel_of_notMem_left b m s hx z
    simp only [hzero, Pi.zero_apply, formalLaplacian_zero, mul_zero, neg_zero]
    exact hasDerivAt_const t 0

/-- **Entrywise nonnegativity of the finite-domain Dirichlet heat kernel**: for $t \ge 0$,
$p_t^U(x, y) \ge 0$ for all $x, y \in X$. -/
theorem dirichletHeatKernel_nonneg {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (U : Finset X) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    0 ≤ dirichletHeatKernel b m U t x y := by
  by_cases hx : x ∈ U
  · by_cases hy : y ∈ U
    · rw [dirichletHeatKernel_of_mem t hx hy]
      refine mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_
      let c : ℝ := ∑ z : U, weightedDegree b z.val / m z.val
      let A : EuclideanSpace ℝ U →L[ℝ] EuclideanSpace ℝ U := c • 1 - dirichletSymmOp b m U
      have hc_ge : ∀ z : U, weightedDegree b z.val / m z.val ≤ c := fun z ↦
        Finset.single_le_sum (fun w _ ↦ div_nonneg (weightedDegree_nonneg hb w.val)
          (le_of_lt (hm w.val))) (Finset.mem_univ z)
      have hA_nonneg : ∀ w : EuclideanSpace ℝ U, (∀ z : U, 0 ≤ w z) →
          ∀ z : U, 0 ≤ (t • A) w z := by
        intro w hw z
        rw [smul_apply, PiLp.smul_apply, smul_eq_mul]
        refine mul_nonneg ht ?_
        have hAw : A w z = (c - weightedDegree b z.val / m z.val) * w z +
            ∑ q : U, (b z.val q.val / Real.sqrt (m z.val * m q.val)) * w q := by
          change (c • (1 : EuclideanSpace ℝ U →L[ℝ] EuclideanSpace ℝ U) -
            dirichletSymmOp b m U) w z = _
          rw [sub_apply, smul_apply, one_apply_eq_self, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul, dirichletSymmOp_apply]
          ring
        rw [hAw]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hc_ge z)) (hw z))
          (Finset.sum_nonneg fun q _ ↦ mul_nonneg
            (div_nonneg (hb.nonneg z.val q.val) (Real.sqrt_nonneg _)) (hw q))
      have hpow_nonneg : ∀ (k : ℕ) (z : U),
          0 ≤ (((t • A) ^ k) (euclideanUnit ⟨y, hy⟩)) z := by
        intro k
        induction k with
        | zero =>
          intro z; classical
          rw [pow_zero, one_apply_eq_self, euclideanUnit_apply]; split_ifs <;> norm_num
        | succ k ih =>
          intro z; rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          exact hA_nonneg _ ih z
      let evalX : (EuclideanSpace ℝ U →L[ℝ] EuclideanSpace ℝ U) →L[ℝ] ℝ :=
        (EuclideanSpace.proj ⟨x, hx⟩).comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ U) (euclideanUnit ⟨y, hy⟩))
      have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).map evalX
        evalX.continuous
      have hexpA : 0 ≤ NormedSpace.exp (t • A) (euclideanUnit ⟨y, hy⟩) ⟨x, hx⟩ := by
        refine hsum.nonneg fun k ↦ ?_
        change 0 ≤ ((k.factorial : ℝ)⁻¹ • ((t • A) ^ k)) (euclideanUnit ⟨y, hy⟩) ⟨x, hx⟩
        rw [smul_apply, PiLp.smul_apply, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hpow_nonneg k ⟨x, hx⟩)
      have hsplit : (-t) • dirichletSymmOp b m U =
          (-t * c) • (1 : EuclideanSpace ℝ U →L[ℝ] EuclideanSpace ℝ U) + t • A := by
        ext w z
        rw [add_apply, smul_apply, smul_apply, smul_apply,
          PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul]
        change (-t) * dirichletSymmOp b m U w z =
          (-t * c) * ((1 : EuclideanSpace ℝ U →L[ℝ] EuclideanSpace ℝ U) w z) +
            t * ((c • (1 : EuclideanSpace ℝ U →L[ℝ] EuclideanSpace ℝ U) -
              dirichletSymmOp b m U) w z)
        rw [sub_apply, smul_apply, one_apply_eq_self, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      have hcomm : Commute ((-t * c) • (1 : EuclideanSpace ℝ U →L[ℝ] EuclideanSpace ℝ U))
          (t • A) := (Commute.one_left (t • A)).smul_left (-t * c)
      let B := EuclideanSpace ℝ U →L[ℝ] EuclideanSpace ℝ U
      let +nondep : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
      have hexp_scalar :
          NormedSpace.exp ((-t * c) • (1 : EuclideanSpace ℝ U →L[ℝ] EuclideanSpace ℝ U)) =
            Real.exp (-t * c) • (1 : EuclideanSpace ℝ U →L[ℝ] EuclideanSpace ℝ U) := by
        rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
          Real.exp_eq_exp_ℝ]
        exact (NormedSpace.map_exp
          (algebraMap ℝ (EuclideanSpace ℝ U →L[ℝ] EuclideanSpace ℝ U))
          (continuous_algebraMap _ _) (-t * c)).symm
      rw [hsplit, NormedSpace.exp_add_of_commute hcomm, hexp_scalar,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        smul_apply, one_apply_eq_self, inner_euclideanUnit_left,
        PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg (Real.exp_nonneg _) hexpA
    · simp [hy]
  · simp [hx]

/-- **Finite-domain parabolic comparison (minimum) principle**: if $w : \mathbb{R} \to X \to
\mathbb{R}$ is continuous on $[0, T]$ at each vertex of $U$, lies in $F(X)$ and is nonnegative
outside $U$ on $(0, T)$, has $w(0, \cdot) \ge 0$ on $U$, and satisfies $\partial_t w(t, y) +
m(y)^{-1}(L_b w(t))(y) \ge 0$ on $(0, T) \times U$, then $w(t, y) \ge 0$ for all
$(t, y) \in [0, T] \times U$. -/
theorem parabolic_comparison_finset {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (U : Finset X) {T : ℝ} (hT : 0 ≤ T) {w g : ℝ → X → ℝ}
    (hw_cont : ∀ y ∈ U, ContinuousOn (fun t ↦ w t y) (Set.Icc 0 T))
    (hw_dom : ∀ t ∈ Set.Ioo 0 T, InFormalDomain b (w t))
    (hw_bdry : ∀ t ∈ Set.Ioo 0 T, ∀ z, z ∉ U → 0 ≤ w t z)
    (hw_init : ∀ y ∈ U, 0 ≤ w 0 y)
    (hw_deriv : ∀ t ∈ Set.Ioo 0 T, ∀ y ∈ U, HasDerivAt (fun s ↦ w s y) (g t y) t)
    (hw_sub : ∀ t ∈ Set.Ioo 0 T, ∀ y ∈ U, 0 ≤ g t y + (m y)⁻¹ * formalLaplacian b (w t) y) :
    ∀ t ∈ Set.Icc 0 T, ∀ y ∈ U, 0 ≤ w t y := by
  have h_open : ∀ t ∈ Set.Ioo 0 T, ∀ y ∈ U, 0 ≤ w t y := by
    intro t ht y hy
    by_contra hneg; push Not at hneg
    let ε : ℝ := (-w t y) / (2 * (1 + t))
    have hε : 0 < ε := div_pos (neg_pos.mpr hneg) (by linarith [ht.1])
    let v : ℝ → X → ℝ := fun s z ↦ w s z + ε * (1 + s)
    have hv_cont : ∀ z ∈ U, ContinuousOn (fun s ↦ v s z) (Set.Icc 0 t) := fun z hz ↦
      ((hw_cont z hz).mono (Set.Icc_subset_Icc_right (le_of_lt ht.2))).add
        (continuous_const.mul (continuous_const.add continuous_id)).continuousOn
    have hex_min : ∀ z : U, ∃ s ∈ Set.Icc 0 t, ∀ τ ∈ Set.Icc 0 t, v s z.val ≤ v τ z.val :=
      fun z ↦ isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.mpr (le_of_lt ht.1)) (hv_cont z.val z.property)
    choose sMin hsMin_mem hsMin_le using hex_min
    obtain ⟨z₀, -, hz₀_min⟩ := Finset.exists_min_image Finset.univ
      (fun z : U ↦ v (sMin z) z.val) ⟨⟨y, hy⟩, Finset.mem_univ _⟩
    let t₀ := sMin z₀; let y₀ := z₀.val; have hy₀ : y₀ ∈ U := z₀.property
    have ht₀_mem : t₀ ∈ Set.Icc 0 t := hsMin_mem z₀
    have hv_min : ∀ τ ∈ Set.Icc 0 t, ∀ z ∈ U, v t₀ y₀ ≤ v τ z := fun τ hτ z hz ↦
      (hz₀_min ⟨z, hz⟩ (Finset.mem_univ _)).trans (hsMin_le ⟨z, hz⟩ τ hτ)
    have hvt_neg : v t y < 0 := by
      dsimp only [v, ε]; have h1t : 0 < 1 + t := by linarith [ht.1]
      field_simp [h1t.ne']; linarith
    have hvt₀_neg : v t₀ y₀ < 0 :=
      (hv_min t ⟨le_of_lt ht.1, le_rfl⟩ y hy).trans_lt hvt_neg
    have ht₀_pos : 0 < t₀ := by
      rcases eq_or_lt_of_le ht₀_mem.1 with h0 | hpos
      · exfalso
        have hv0 : 0 < v 0 y₀ := by dsimp only [v]; linarith [hw_init y₀ hy₀]
        have hvt0 : v 0 y₀ < 0 := by simpa only [t₀, h0] using hvt₀_neg
        linarith
      · exact hpos
    have ht₀_Ioo : t₀ ∈ Set.Ioo 0 T := ⟨ht₀_pos, lt_of_le_of_lt ht₀_mem.2 ht.2⟩
    have hderiv_v : HasDerivAt (fun s ↦ v s y₀) (g t₀ y₀ + ε) t₀ :=
      (hw_deriv t₀ ht₀_Ioo y₀ hy₀).add
        (by simpa using ((hasDerivAt_id t₀).const_add (1 : ℝ)).const_mul ε)
    have hslope_le : g t₀ y₀ + ε ≤ 0 := by
      have hlim := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Iio t₀) (lt_irrefl t₀)).mp
        hderiv_v.hasDerivWithinAt
      refine le_of_tendsto hlim ?_
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₀_pos), self_mem_nhdsWithin] with
        s hs hlt
      have hsIoo : s ∈ Set.Ioo 0 t₀ := ⟨hs, hlt⟩
      rw [slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (hv_min s ⟨le_of_lt hsIoo.1, le_of_lt (hsIoo.2.trans_le ht₀_mem.2)⟩
          y₀ hy₀))
        (sub_nonpos.mpr (le_of_lt hlt))
    have hlap_nonpos : formalLaplacian b (w t₀) y₀ ≤ 0 := by
      rw [formalLaplacian_def]
      refine tsum_nonpos fun z ↦ mul_nonpos_of_nonneg_of_nonpos (hb.nonneg y₀ z) ?_
      by_cases hz : z ∈ U
      · have hle := hv_min t₀ ht₀_mem z hz; dsimp only [v] at hle; linarith
      · have hw_neg : w t₀ y₀ < 0 := by
          have : 0 < ε * (1 + t₀) := mul_pos hε (by linarith)
          have : w t₀ y₀ + ε * (1 + t₀) < 0 := hvt₀_neg
          linarith
        linarith [hw_bdry t₀ ht₀_Ioo z hz]
    have hlap_mul_nonpos : (m y₀)⁻¹ * formalLaplacian b (w t₀) y₀ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt (hm y₀))) hlap_nonpos
    linarith [hw_sub t₀ ht₀_Ioo y₀ hy₀]
  intro t ht y hy
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact hw_init y hy
  · rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
    · exact h_open t ⟨ht_pos, ht_lt⟩ y hy
    · have hne : (nhdsWithin t (Set.Ioo 0 t)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (ne_of_lt ht_pos)]
        exact ⟨le_of_lt ht_pos, le_rfl⟩
      have hlim : Filter.Tendsto (fun s ↦ w s y) (nhdsWithin t (Set.Ioo 0 t)) (nhds (w t y)) :=
        (((hw_cont y hy).continuousWithinAt ⟨hT, le_rfl⟩).mono
          (fun s (hs : s ∈ Set.Ioo 0 t) ↦ ⟨le_of_lt hs.1, le_of_lt hs.2⟩)).tendsto
      exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs ↦ h_open s hs y hy)

/-- **Sub-Markov property of the finite-domain Dirichlet heat kernel**: for $t \ge 0$ and
$x \in X$, $\sum_{z \in U} m(z)\,p_t^U(x, z) \le 1$. -/
theorem sum_dirichletHeatKernel_le_one {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (U : Finset X) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ∑ z ∈ U, m z * dirichletHeatKernel b m U t x z ≤ 1 := by
  classical
  by_cases hx : x ∈ U
  · let onesU : X → ℝ := fun z ↦ if z ∈ U then 1 else 0
    let w : ℝ → X → ℝ := fun s y ↦ if y ∈ U then 1 - dirichletHeatApply b m U s onesU y else 0
    have hw_eq : ∀ s y, w s y = onesU y - dirichletHeatApply b m U s onesU y := fun s y ↦ by
      by_cases hy : y ∈ U <;> simp [w, onesU, hy]
    have hcomp := parabolic_comparison_finset hb hm U ht (w := w)
      (g := fun s y ↦ (m y)⁻¹ * formalLaplacian b (dirichletHeatApply b m U s onesU) y)
      (fun y hy ↦ by
        simp only [w, hy, ↓reduceIte]
        exact (continuous_const.sub (continuous_iff_continuousAt.mpr fun s ↦
          (hasDerivAt_dirichletHeatApply hb hm onesU hy s).continuousAt)).continuousOn)
      (fun s _ _ ↦ summable_of_ne_finset_zero (s := U) fun q hq ↦ by simp [w, hq])
      (fun s _ z hz ↦ by simp [w, hz])
      (fun y hy ↦ by
        simp only [w, hy, ↓reduceIte, dirichletHeatApply_zero_mem b hm onesU hy, onesU, sub_self]
        exact le_rfl)
      (fun s _ y hy ↦ by
        have hd := ((hasDerivAt_const s (1 : ℝ)).sub
          (hasDerivAt_dirichletHeatApply hb hm onesU hy s)).congr_deriv (by
          change (0 : ℝ) - -((m y)⁻¹ * formalLaplacian b (dirichletHeatApply b m U s onesU) y) =
            (m y)⁻¹ * formalLaplacian b (dirichletHeatApply b m U s onesU) y
          ring)
        have hfun : (fun s ↦ w s y) = (fun _ ↦ (1 : ℝ)) -
            fun s ↦ dirichletHeatApply b m U s onesU y := funext fun _ ↦ by simp [w, hy]
        simpa only [hfun] using hd)
      (fun s _ y hy ↦ by
        have hlin : formalLaplacian b (w s) y =
            formalLaplacian b onesU y -
              formalLaplacian b (dirichletHeatApply b m U s onesU) y := by
          have hsub := formalLaplacian_sub hb
            (inFormalDomain_finsupp b (finsetOnFinsupp U (f := onesU) fun z hz ↦ by
              simp [onesU, hz]))
            (inFormalDomain_dirichletHeatApply b m U s onesU) y
          have hcoe : (finsetOnFinsupp U (f := onesU) fun z hz ↦ by simp [onesU, hz] :
              X → ℝ) = onesU := coe_finsetOnFinsupp U _
          rw [hcoe, show onesU - dirichletHeatApply b m U s onesU = w s from
            funext fun z ↦ (hw_eq s z).symm] at hsub
          exact hsub
        have hlap1 : 0 ≤ formalLaplacian b onesU y := by
          rw [formalLaplacian_def]
          refine tsum_nonneg fun z ↦ mul_nonneg (hb.nonneg y z) ?_
          change 0 ≤ (if y ∈ U then (1 : ℝ) else 0) - (if z ∈ U then (1 : ℝ) else 0)
          simp only [hy, ↓reduceIte]; split_ifs <;> norm_num
        rw [hlin, show (m y)⁻¹ * formalLaplacian b (dirichletHeatApply b m U s onesU) y +
            (m y)⁻¹ * (formalLaplacian b onesU y -
              formalLaplacian b (dirichletHeatApply b m U s onesU) y) =
            (m y)⁻¹ * formalLaplacian b onesU y from by ring]
        exact mul_nonneg (inv_nonneg.mpr (le_of_lt (hm y))) hlap1)
    have h0 := hcomp t ⟨ht, le_rfl⟩ x hx
    simp only [w, hx, ↓reduceIte, dirichletHeatApply_def, onesU] at h0
    have hsum : (∑ z ∈ U, m z * dirichletHeatKernel b m U t x z *
        if z ∈ U then (1 : ℝ) else 0) = ∑ z ∈ U, m z * dirichletHeatKernel b m U t x z :=
      Finset.sum_congr rfl fun z hz ↦ by simp [hz]
    linarith
  · rw [Finset.sum_eq_zero fun z _ ↦ by
      rw [dirichletHeatKernel_of_notMem_left b m t hx z, mul_zero]]
    norm_num

/-- **Operator-norm spectral decay**: for $t \ge 0$ and $u \in \mathbb{R}^U$,
$\|e^{-t H_U} u\| \le e^{-\lambda(U) t}\|u\| \le \|u\|$. -/
theorem norm_exp_neg_smul_dirichletSymmOp_le {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (U : Finset X) {t : ℝ} (ht : 0 ≤ t) (u : EuclideanSpace ℝ U) :
    ‖NormedSpace.exp ((-t) • dirichletSymmOp b m U) u‖ ≤
      Real.exp (-(dirichletEigenvalue b m (U : Set X) * t)) * ‖u‖ := by
  let L := dirichletEigenvalue b m (U : Set X)
  let F : ℝ → EuclideanSpace ℝ U := fun s ↦ NormedSpace.exp (s • (-dirichletSymmOp b m U)) u
  let φ : ℝ → ℝ := fun s ↦ Real.exp (2 * L * s) * ‖F s‖ ^ 2
  have hF_deriv : ∀ s, HasDerivAt F
      (-dirichletSymmOp b m U (NormedSpace.exp (s • (-dirichletSymmOp b m U)) u)) s := fun s ↦ by
    let ev : (EuclideanSpace ℝ U →L[ℝ] EuclideanSpace ℝ U) →L[ℝ] EuclideanSpace ℝ U :=
      ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ U) u
    have hd := ev.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_const' (-dirichletSymmOp b m U) s)
    refine hd.congr_deriv ?_
    change ((-dirichletSymmOp b m U) * NormedSpace.exp (s • (-dirichletSymmOp b m U))) u = _
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, neg_apply]
  have hφ_deriv : ∀ s, HasDerivAt φ
      (Real.exp (2 * L * s) * (2 * (L * ‖F s‖ ^ 2 -
        ⟪F s, dirichletSymmOp b m U (F s)⟫_ℝ))) s := fun s ↦ by
    have hnorm : HasDerivAt (fun r ↦ ‖F r‖ ^ 2)
        (2 * ⟪F s, -dirichletSymmOp b m U (F s)⟫_ℝ) s := by
      have hi := @HasDerivAt.inner ℝ (EuclideanSpace ℝ U) _ _ _ _ F F _ _ s
        (hF_deriv s) (hF_deriv s)
      rw [show (fun r ↦ ⟪F r, F r⟫_ℝ) = fun r ↦ ‖F r‖ ^ 2 from
        funext fun _ ↦ real_inner_self_eq_norm_sq _] at hi
      refine hi.congr_deriv ?_
      rw [real_inner_comm (F s) (-dirichletSymmOp b m U (F s))]; ring
    have hexp : HasDerivAt (fun r ↦ Real.exp (2 * L * r)) (Real.exp (2 * L * s) * (2 * L)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (2 * L)).exp
    refine (hexp.mul hnorm).congr_deriv ?_; rw [inner_neg_right]; ring
  have hanti : Antitone φ := antitone_of_deriv_nonpos
    (fun s ↦ (hφ_deriv s).differentiableAt) fun s ↦ by
      rw [(hφ_deriv s).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) ?_
      have hspec := dirichletEigenvalue_le_inner_symmOp hb hm U (F s)
      dsimp only [L]; linarith
  have hle : φ t ≤ φ 0 := hanti ht
  rw [show φ 0 = ‖u‖ ^ 2 by simp [φ, F, NormedSpace.exp_zero, one_apply_eq_self]] at hle
  have hsq : ‖NormedSpace.exp ((-t) • dirichletSymmOp b m U) u‖ ^ 2 ≤
      (Real.exp (-(L * t)) * ‖u‖) ^ 2 := by
    rw [← show NormedSpace.exp (t • (-dirichletSymmOp b m U)) u =
        NormedSpace.exp ((-t) • dirichletSymmOp b m U) u from by rw [smul_neg, neg_smul],
      mul_pow, ← Real.exp_natCast_mul]
    have hdiv : ‖F t‖ ^ 2 ≤ ‖u‖ ^ 2 / Real.exp (2 * L * t) :=
      (le_div_iff₀' (Real.exp_pos _)).mpr hle
    calc ‖F t‖ ^ 2 ≤ ‖u‖ ^ 2 / Real.exp (2 * L * t) := hdiv
      _ = Real.exp (-(2 * L * t)) * ‖u‖ ^ 2 := by rw [Real.exp_neg]; ring
      _ = Real.exp (↑(2 : ℕ) * -(L * t)) * ‖u‖ ^ 2 := by congr 1; norm_num; ring
  nlinarith [norm_nonneg (NormedSpace.exp ((-t) • dirichletSymmOp b m U) u),
    mul_nonneg (Real.exp_nonneg (-(L * t))) (norm_nonneg u)]

/-- **Diagonal and off-diagonal upper bound**: for $t \ge 0$ and all $x, y \in X$,
$p_t^U(x, y) \le (m(x) m(y))^{-1/2}$; in particular $p_t^U(x, x) \le m(x)^{-1}$. -/
theorem dirichletHeatKernel_le_inv_sqrt {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (U : Finset X) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    dirichletHeatKernel b m U t x y ≤ (Real.sqrt (m x * m y))⁻¹ := by
  by_cases hx : x ∈ U
  · by_cases hy : y ∈ U
    · rw [dirichletHeatKernel_of_mem t hx hy]
      refine mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_
      have hcs := real_inner_le_norm (euclideanUnit ⟨x, hx⟩)
        (NormedSpace.exp ((-t) • dirichletSymmOp b m U) (euclideanUnit ⟨y, hy⟩))
      have hnorm := norm_exp_neg_smul_dirichletSymmOp_le hb hm U ht (euclideanUnit ⟨y, hy⟩)
      have hexp1 : Real.exp (-(dirichletEigenvalue b m (U : Set X) * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg (dirichletEigenvalue_nonneg hb hm (U : Set X)) ht))
      rw [norm_euclideanUnit, one_mul] at hcs; rw [norm_euclideanUnit, mul_one] at hnorm
      exact hcs.trans (hnorm.trans hexp1)
    · rw [dirichletHeatKernel_of_notMem_right b m t x hy]; exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  · rw [dirichletHeatKernel_of_notMem_left b m t hx y]; exact inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- **Domain monotonicity of the finite-domain Dirichlet heat kernel**: if $U \subseteq V$ and
$t \ge 0$, then $p_t^U(x, y) \le p_t^V(x, y)$ for all $x, y \in X$. -/
theorem dirichletHeatKernel_mono {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {U V : Finset X} (hUV : U ⊆ V) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    dirichletHeatKernel b m U t x y ≤ dirichletHeatKernel b m V t x y := by
  classical
  by_cases hx : x ∈ U
  · by_cases hy : y ∈ U
    · let w : ℝ → X → ℝ := fun s z ↦
        if z ∈ U then dirichletHeatKernel b m V s x z - dirichletHeatKernel b m U s x z else 0
      have inDom_k : ∀ (W : Finset X) (s : ℝ), InFormalDomain b (dirichletHeatKernel b m W s x) :=
        fun W s _ ↦ summable_of_ne_finset_zero (s := W) fun q hq ↦ by
          rw [dirichletHeatKernel_of_notMem_right b m s x hq, abs_zero, mul_zero]
      have hw_dom : ∀ s ∈ Set.Ioo 0 t, InFormalDomain b (w s) := fun s _ _ ↦
        summable_of_ne_finset_zero (s := U) fun q hq ↦ by simp [w, hq]
      have hcomp := parabolic_comparison_finset hb hm U ht (w := w)
        (g := fun s z ↦ -((m z)⁻¹ * formalLaplacian b (dirichletHeatKernel b m V s x) z) -
          (-((m z)⁻¹ * formalLaplacian b (dirichletHeatKernel b m U s x) z)))
        (fun z hz ↦ by
          simp only [w, hz, ↓reduceIte]
          exact ((continuous_iff_continuousAt.mpr fun s ↦
            (hasDerivAt_dirichletHeatKernel hb hm x (hUV hz) s).continuousAt).sub
            (continuous_iff_continuousAt.mpr fun s ↦
              (hasDerivAt_dirichletHeatKernel hb hm x hz s).continuousAt)).continuousOn)
        hw_dom (fun s _ z hz ↦ by simp [w, hz])
        (fun z hz ↦ by
          simp only [w, hz, ↓reduceIte]
          by_cases hxz : x = z
          · subst hxz
            rw [dirichletHeatKernel_zero_self b hm (hUV hz),
              dirichletHeatKernel_zero_self b hm hz, sub_self]
          · rw [dirichletHeatKernel_zero_of_ne b m V hxz,
              dirichletHeatKernel_zero_of_ne b m U hxz, sub_self])
        (fun s _ z hz ↦ by
          have hd := (hasDerivAt_dirichletHeatKernel hb hm x (hUV hz) s).sub
            (hasDerivAt_dirichletHeatKernel hb hm x hz s)
          have hfun : (fun s ↦ w s z) = (fun s ↦ dirichletHeatKernel b m V s x z) -
              fun s ↦ dirichletHeatKernel b m U s x z := funext fun _ ↦ by simp [w, hz]
          simpa only [hfun] using hd)
        (fun s hs z hz ↦ by
          have hdiff : formalLaplacian b (dirichletHeatKernel b m V s x) z -
              formalLaplacian b (dirichletHeatKernel b m U s x) z -
              formalLaplacian b (w s) z =
              ∑' q, b z q * (if q ∈ U then 0 else -dirichletHeatKernel b m V s x q) := by
            rw [← formalLaplacian_sub hb (inDom_k V s) (inDom_k U s) z,
              ← formalLaplacian_sub hb (inFormalDomain_sub hb (inDom_k V s) (inDom_k U s))
                (hw_dom s hs) z, formalLaplacian_def]
            refine tsum_congr fun q ↦ ?_
            by_cases hq : q ∈ U
            · simp [w, hz, hq]
            · have hUq := dirichletHeatKernel_of_notMem_right b m s x hq
              simp only [Pi.sub_apply, w, hz, hq, ↓reduceIte, hUq, sub_zero]; ring
          have hnonpos : ∑' q, b z q * (if q ∈ U then 0 else -dirichletHeatKernel b m V s x q) ≤
              0 := tsum_nonpos fun q ↦ mul_nonpos_of_nonneg_of_nonpos (hb.nonneg z q) (by
            split_ifs; · exact le_rfl
            · exact neg_nonpos.mpr (dirichletHeatKernel_nonneg hb hm V (le_of_lt hs.1) x q))
          rw [show -((m z)⁻¹ * formalLaplacian b (dirichletHeatKernel b m V s x) z) -
              (-((m z)⁻¹ * formalLaplacian b (dirichletHeatKernel b m U s x) z)) +
              (m z)⁻¹ * formalLaplacian b (w s) z =
              -((m z)⁻¹ * (formalLaplacian b (dirichletHeatKernel b m V s x) z -
                formalLaplacian b (dirichletHeatKernel b m U s x) z -
                formalLaplacian b (w s) z)) from by ring, hdiff]
          exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt (hm z)))
            hnonpos))
      have h0 := hcomp t ⟨ht, le_rfl⟩ y hy; simp only [w, hy, ↓reduceIte] at h0; linarith
    · rw [dirichletHeatKernel_of_notMem_right b m t x hy]
      exact dirichletHeatKernel_nonneg hb hm V ht x y
  · rw [dirichletHeatKernel_of_notMem_left b m t hx y]
    exact dirichletHeatKernel_nonneg hb hm V ht x y

/-- An eigenvector of `dirichletSymmOp b m U` with eigenvalue $\mu$ is an eigenvector of
$\exp((-t) H_U)$ with eigenvalue $e^{-t\mu}$. -/
theorem exp_neg_smul_dirichletSymmOp_eigenvector
    (b : X → X → ℝ) (m : X → ℝ) (U : Finset X) (t : ℝ) (v : EuclideanSpace ℝ U) (μ : ℝ)
    (hv : dirichletSymmOp b m U v = μ • v) :
    NormedSpace.exp ((-t) • dirichletSymmOp b m U) v = Real.exp (-t * μ) • v := by
  let A := EuclideanSpace ℝ U →L[ℝ] EuclideanSpace ℝ U
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hpow : ∀ k : ℕ, ((((-t) • dirichletSymmOp b m U) ^ k) v) = ((-t * μ) ^ k) • v := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        smul_apply, map_smul, hv, smul_smul, smul_smul, mul_pow]
      congr 1; ring
  let ev : A →L[ℝ] EuclideanSpace ℝ U := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ U) v
  have hsum1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ)
    ((-t) • dirichletSymmOp b m U)).map ev ev.continuous
  have hsum2 : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ * (-t * μ) ^ k) • v)
      (Real.exp (-t * μ) • v) := by
    have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-t * μ)).smul_const v
    rw [← Real.exp_eq_exp_ℝ] at hs
    exact hs.congr_fun fun k ↦ by
      change ((k.factorial : ℝ)⁻¹ • (-t * μ) ^ k) • v = ((k.factorial : ℝ)⁻¹ * (-t * μ) ^ k) • v
      rw [smul_eq_mul]
  refine hsum1.unique (hsum2.congr_fun fun k ↦ ?_)
  change ev ((k.factorial : ℝ)⁻¹ • ((-t) • dirichletSymmOp b m U) ^ k) = _
  rw [ContinuousLinearMap.apply_apply, smul_apply, hpow k, smul_smul]

/-- **Spectral trace formula on a finite subset $U$**: if $(e_i, \mu_i)_{i \in \mathrm{Fin}\,|U|}$
is an orthonormal eigenbasis of $H_U$, then
$\sum_{x \in U} m(x)\,p_t^U(x, x) = \sum_i e^{-t \mu_i}$. -/
theorem sum_mul_dirichletHeatKernel_diag_eq {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (U : Finset X) (t : ℝ) :
    ∑ x ∈ U, m x * dirichletHeatKernel b m U t x x =
      ∑ i : Fin U.card, Real.exp
        (-t * (isSymmetric_dirichletSymmOp hb m U).eigenvalues
          (finrank_euclideanSpace.trans (Fintype.card_coe U)) i) := by
  let hsym := isSymmetric_dirichletSymmOp hb m U
  let hn : Module.finrank ℝ (EuclideanSpace ℝ U) = U.card :=
    finrank_euclideanSpace.trans (Fintype.card_coe U)
  let B := hsym.eigenvectorBasis hn
  let μ := hsym.eigenvalues hn
  have hdiag : ∀ x : U, m x.val * dirichletHeatKernel b m U t x.val x.val =
      ⟪euclideanUnit x, NormedSpace.exp ((-t) • dirichletSymmOp b m U) (euclideanUnit x)⟫_ℝ := by
    intro x; rw [dirichletHeatKernel_of_mem t x.property x.property,
      Real.sqrt_mul_self (hm x.val).le]; field_simp [(hm x.val).ne']
  rw [← Finset.sum_attach U]; simp_rw [hdiag]
  have hexp_basis : ∀ i : Fin U.card,
      NormedSpace.exp ((-t) • dirichletSymmOp b m U) (B i) = Real.exp (-t * μ i) • B i :=
    fun i ↦ exp_neg_smul_dirichletSymmOp_eigenvector b m U t (B i) (μ i)
      (hsym.apply_eigenvectorBasis hn i)
  have hterm : ∀ x : U,
      ⟪euclideanUnit x, NormedSpace.exp ((-t) • dirichletSymmOp b m U) (euclideanUnit x)⟫_ℝ =
        ∑ i : Fin U.card, Real.exp (-t * μ i) * ⟪euclideanUnit x, B i⟫_ℝ ^ 2 := by
    intro x; conv_lhs => rw [← B.sum_repr' (euclideanUnit x)]
    simp only [map_sum, map_smul, hexp_basis, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hb_ort : ⟪∑ j : Fin U.card, ⟪B j, euclideanUnit x⟫_ℝ • B j, B i⟫_ℝ =
        ⟪B i, euclideanUnit x⟫_ℝ := by rw [B.sum_repr' (euclideanUnit x), real_inner_comm]
    rw [hb_ort, real_inner_comm (B i) (euclideanUnit x)]; ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum : (∑ x : U, Real.exp (-t * μ i) * ⟪euclideanUnit x, B i⟫_ℝ ^ 2) =
      Real.exp (-t * μ i) * ∑ x : U, ⟪euclideanUnit x, B i⟫_ℝ ^ 2 :=
    (Finset.mul_sum _ _ _).symm
  have hnorm_Bi : ∑ x : U, ⟪euclideanUnit x, B i⟫_ℝ ^ 2 = 1 := by
    have hsq : ‖B i‖ ^ 2 = 1 := by rw [(B.orthonormal.1 i)]; norm_num
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at hsq
    simpa [inner_euclideanUnit_left, sq, RCLike.inner_apply, conj_trivial] using hsq
  change (∑ x : U, Real.exp (-t * μ i) * ⟪euclideanUnit x, B i⟫_ℝ ^ 2) = Real.exp (-t * μ i)
  rw [hsum, hnorm_Bi, mul_one]

/-- Attainment of $\lambda(U)$ as the smallest eigenvalue of $H_U$ for finite nonempty $U$:
there exists an eigenbasis index $i$ with $\mu_i = \lambda(U)$. -/
theorem exists_eigenvalue_eq_dirichletEigenvalue {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : ∀ x, 0 < m x) {U : Finset X} (hU : U.Nonempty) :
    ∃ i : Fin U.card,
      (isSymmetric_dirichletSymmOp hb m U).eigenvalues
        (finrank_euclideanSpace.trans (Fintype.card_coe U)) i =
        dirichletEigenvalue b m (U : Set X) := by
  let hsym := isSymmetric_dirichletSymmOp hb m U
  let hn : Module.finrank ℝ (EuclideanSpace ℝ U) = U.card :=
    finrank_euclideanSpace.trans (Fintype.card_coe U)
  let B := hsym.eigenvectorBasis hn; let μ := hsym.eigenvalues hn
  let i₀ : Fin U.card := ⟨U.card - 1, Nat.sub_lt (Finset.card_pos.mpr hU) one_pos⟩
  have hmin : ∀ i : Fin U.card, μ i₀ ≤ μ i := fun i ↦
    hsym.eigenvalues_antitone hn (Nat.le_sub_one_of_lt i.isLt)
  refine ⟨i₀, le_antisymm ?_ ?_⟩
  · refine le_dirichletEigenvalue hm (Finset.coe_nonempty.mpr hU) fun φ hsupp ↦ ?_
    let u : EuclideanSpace ℝ U :=
      (WithLp.linearEquiv 2 ℝ (U → ℝ)).symm fun x ↦ Real.sqrt (m x.val) * φ x.val
    have hφ_supp : φ.support ⊆ U := Finset.coe_subset.mp hsupp
    have hnorm : weightedNormSq m φ = ‖u‖ ^ 2 := by
      rw [weightedNormSq_eq_sum_of_support_subset hφ_supp, EuclideanSpace.real_norm_sq_eq,
        ← Finset.sum_attach U]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change _ = (Real.sqrt (m x.val) * φ x.val) ^ 2
      rw [mul_pow, Real.sq_sqrt (le_of_lt (hm x.val))]
    have hform : schrodingerForm b 0 φ = ⟪u, dirichletSymmOp b m U u⟫_ℝ := by
      have heq : euclideanToFinsupp m U u = φ := by
        ext z; by_cases hz : z ∈ U
        · rw [euclideanToFinsupp_apply_mem u hz]
          change (Real.sqrt (m z) * φ z) / Real.sqrt (m z) = φ z
          field_simp [(Real.sqrt_pos.mpr (hm z)).ne']
        · rw [euclideanToFinsupp_apply_notMem u hz,
            Finsupp.notMem_support_iff.mp (fun h ↦ hz (hφ_supp h))]
      simpa [heq] using schrodingerForm_euclideanToFinsupp hb hm U u
    rw [hnorm, hform]; conv_lhs => rw [← B.sum_sq_inner_left u]
    conv_rhs => rw [← B.sum_repr' u]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right]
    have hBi : ∀ i : Fin U.card, dirichletSymmOp b m U (B i) = μ i • B i :=
      fun i ↦ hsym.apply_eigenvectorBasis hn i
    simp_rw [hBi, inner_smul_right]
    have hcomm_sum :
        ∑ x : Fin U.card, ⟪B x, u⟫_ℝ * (μ x * ⟪∑ i : Fin U.card, ⟪B i, u⟫_ℝ • B i, B x⟫_ℝ) =
          ∑ x : Fin U.card, μ x * ⟪B x, u⟫_ℝ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [B.sum_repr' u, real_inner_comm u (B j)]; ring
    rw [hcomm_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [real_inner_comm u (B j)]; exact mul_le_mul_of_nonneg_right (hmin j) (sq_nonneg _)
  · have hray := dirichletEigenvalue_le_inner_symmOp hb hm U (B i₀)
    have hnorm : ‖B i₀‖ ^ 2 = 1 := by rw [B.orthonormal.1 i₀]; norm_num
    have hbi := hsym.apply_eigenvectorBasis hn i₀
    change dirichletSymmOp b m U (B i₀) = μ i₀ • B i₀ at hbi
    rw [hbi, inner_smul_right, real_inner_self_eq_norm_sq, hnorm, mul_one, mul_one] at hray
    exact hray

/-- **Spectral trace lower bound** (used in heat-kernel Faber–Krahn bounds): for finite nonempty
$U \subseteq X$ and $t \in \mathbb{R}$,
$e^{-\lambda(U) t} \le \sum_{x \in U} m(x)\,p_t^U(x, x)$. -/
theorem exp_neg_dirichletEigenvalue_le_trace {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {U : Finset X} (hU : U.Nonempty) (t : ℝ) :
    Real.exp (-(dirichletEigenvalue b m (U : Set X) * t)) ≤
      ∑ x ∈ U, m x * dirichletHeatKernel b m U t x x := by
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_dirichletEigenvalue hb hm hU
  rw [sum_mul_dirichletHeatKernel_diag_eq hb hm U t,
    show Real.exp (-(dirichletEigenvalue b m (U : Set X) * t)) =
      Real.exp (-t * (isSymmetric_dirichletSymmOp hb m U).eigenvalues
        (finrank_euclideanSpace.trans (Fintype.card_coe U)) i₀) from by rw [hi₀]; ring_nf]
  exact Finset.single_le_sum (s := Finset.univ)
    (f := fun i : Fin U.card ↦ Real.exp (-t * (isSymmetric_dirichletSymmOp hb m U).eigenvalues
      (finrank_euclideanSpace.trans (Fintype.card_coe U)) i))
    (fun i _ ↦ Real.exp_nonneg _) (Finset.mem_univ i₀)

/-- For every $f : X \to \mathbb{R}$ and exponent $p \in [0, \infty]$, $P_t^U f$ vanishes outside
$U$ and therefore belongs to $\ell^p(X, m)$. -/
theorem memWeightedLp_dirichletHeatApply {b : X → X → ℝ} (m : X → ℝ) (p : ENNReal) (U : Finset X)
    (t : ℝ) (f : X → ℝ) : MemWeightedLp m p (dirichletHeatApply b m U t f) :=
  (coe_finsetOnFinsupp U (f := dirichletHeatApply b m U t f) fun _ hx ↦
    dirichletHeatApply_of_notMem b m t f hx) ▸ memWeightedLp_finsupp m p _

/-- Energy contraction for `dirichletHeatApply`: for $t \ge 0$ and $f : X \to \mathbb{R}$,
$\sum_{x \in U} m(x) (P_t^U f)(x)^2 \le e^{-2 \lambda(U) t} \sum_{x \in U} m(x) f(x)^2$. -/
theorem sum_mul_dirichletHeatApply_sq_le {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (U : Finset X) {t : ℝ} (ht : 0 ≤ t) (f : X → ℝ) :
    ∑ x ∈ U, m x * (dirichletHeatApply b m U t f x) ^ 2 ≤
      Real.exp (-(2 * dirichletEigenvalue b m (U : Set X) * t)) *
        ∑ x ∈ U, m x * (f x) ^ 2 := by
  let u := NormedSpace.exp ((-t) • dirichletSymmOp b m U) (funToEuclidean m U f)
  have hL : ∑ x ∈ U, m x * (dirichletHeatApply b m U t f x) ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_attach U]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [dirichletHeatApply_eq_exp hm U t f x.property, mul_pow, inv_pow, Real.sq_sqrt (hm x.val).le]
    dsimp only [u]; field_simp [(hm x.val).ne']
  have hR : ∑ x ∈ U, m x * (f x) ^ 2 = ‖funToEuclidean m U f‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_attach U]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [show (funToEuclidean m U f x) ^ 2 = (Real.sqrt (m x.val) * f x.val) ^ 2 from rfl,
        mul_pow, Real.sq_sqrt (hm x.val).le]
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (norm_exp_neg_smul_dirichletSymmOp_le hb hm U ht (funToEuclidean m U f)) 2
  rw [mul_pow, ← Real.exp_natCast_mul] at hsq
  rw [hL, hR]; exact hsq.trans_eq (by congr 2; push_cast; ring)

/-- Canonical $\ell^2(X, m)$ contraction bound for the finite-domain Dirichlet heat semigroup
`dirichletHeatApply`: $\|P_t^U u\|_{\ell^2(m)} \le e^{-\lambda(U) t} \|u\|_{\ell^2(m)}$. -/
theorem norm_dirichletHeatApply_le {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (U : Finset X) {t : ℝ} (ht : 0 ≤ t) (u : WeightedLp m hm 2) :
    ‖WeightedLp.ofMem hm (dirichletHeatApply b m U t u)
        (memWeightedLp_dirichletHeatApply (b := b) m 2 U t u)‖ ≤
      Real.exp (-(dirichletEigenvalue b m (U : Set X) * t)) * ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))).mp ?_
  rw [WeightedLp.norm_two_sq_eq_tsum, tsum_eq_sum (s := U)]
  · have hsum_u : ∑ x ∈ U, m x * (u x) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [u.norm_two_sq_eq_tsum]
      exact (Summable.sum_le_tsum U (fun x _ ↦ mul_nonneg (hm x).le (sq_nonneg _))
        ((u.summable_mul_mul_two u).congr fun _ ↦ by ring)).trans_eq (tsum_congr fun _ ↦ by ring)
    have hexp : Real.exp (-(2 * dirichletEigenvalue b m (U : Set X) * t)) =
        (Real.exp (-(dirichletEigenvalue b m (U : Set X) * t))) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    calc ∑ x ∈ U, (WeightedLp.ofMem hm (dirichletHeatApply b m U t u)
            (memWeightedLp_dirichletHeatApply (b := b) m 2 U t u) x) ^ 2 * m x
        = ∑ x ∈ U, m x * (dirichletHeatApply b m U t u x) ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [WeightedLp.coe_ofMem]; ring
      _ ≤ Real.exp (-(2 * dirichletEigenvalue b m (U : Set X) * t)) *
            ∑ x ∈ U, m x * (u x) ^ 2 := sum_mul_dirichletHeatApply_sq_le hb hm U ht u
      _ ≤ (Real.exp (-(dirichletEigenvalue b m (U : Set X) * t)) * ‖u‖) ^ 2 := by
          rw [mul_pow, ← hexp]; exact mul_le_mul_of_nonneg_left hsum_u (Real.exp_nonneg _)
  · intro x hx
    rw [WeightedLp.coe_ofMem, dirichletHeatApply_of_notMem b m t u hx, sq, zero_mul, zero_mul]

end FiniteDirichletHeatKernel

/-! ### Concrete Two-Vertex Benchmarks -/

section ConcreteWitnesses

/-- Concrete two-vertex benchmark on $K_2 = \mathrm{Fin}\,2$: singleton positivity at $t = 1$
and exterior vanishing. -/
theorem exists_dirichletHeatKernel_fin2 :
    ∃ (b : Fin 2 → Fin 2 → ℝ) (m : Fin 2 → ℝ), IsGraphWeight b ∧ (∀ x, 0 < m x) ∧
      dirichletHeatKernel b m ({0} : Finset (Fin 2)) 0 0 0 = 1 ∧
      0 < dirichletHeatKernel b m Finset.univ 1 0 0 ∧
      dirichletHeatKernel b m ({0} : Finset (Fin 2)) 1 0 1 = 0 := by
  let b := simpleGraphWeight (⊤ : SimpleGraph (Fin 2))
  have hb : IsGraphWeight b := isGraphWeight_simpleGraphWeight _
  have hm : ∀ x : Fin 2, 0 < (1 : ℝ) := fun _ ↦ zero_lt_one
  refine ⟨b, fun _ ↦ 1, hb, hm, by simp [dirichletHeatKernel_zero_self b hm], ?_,
    dirichletHeatKernel_of_notMem_right b _ 1 0 (by decide)⟩
  have htr := exp_neg_dirichletEigenvalue_le_trace hb hm (Finset.singleton_nonempty (0 : Fin 2)) 1
  rw [Finset.sum_singleton, one_mul] at htr
  exact (Real.exp_pos _).trans_le
    (htr.trans (dirichletHeatKernel_mono hb hm (Finset.subset_univ _) zero_le_one 0 0))

/-- Strict domain-monotonicity benchmark on $K_2 = \mathrm{Fin}\,2$: $\lambda(\{0\}) = 1 > 0 =
\Lambda$. -/
theorem exists_dirichletEigenvalue_gt_spectralBottom_fin2 :
    ∃ (b : Fin 2 → Fin 2 → ℝ) (m : Fin 2 → ℝ), IsGraphWeight b ∧ (∀ x, 0 < m x) ∧
      dirichletEigenvalue b m ({0} : Set (Fin 2)) = 1 ∧ spectralBottom b m = 0 := by
  let b := simpleGraphWeight (⊤ : SimpleGraph (Fin 2))
  have hb : IsGraphWeight b := isGraphWeight_simpleGraphWeight _
  have hm : ∀ x : Fin 2, 0 < (1 : ℝ) := fun _ ↦ zero_lt_one
  refine ⟨b, fun _ ↦ 1, hb, hm, ?_, le_antisymm ?_ (spectralBottom_nonneg hb hm)⟩
  · have hb01 : b 0 1 = 1 := simpleGraphWeight_of_adj (G := (⊤ : SimpleGraph (Fin 2))) (by decide)
    rw [dirichletEigenvalue_singleton hb hm 0, weightedDegree_def, tsum_fintype, Fin.sum_univ_two,
      hb.diag 0, hb01]; norm_num
  · let φ : Fin 2 →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)
    have hφ : φ ≠ 0 := fun h ↦ by have h0 : φ 0 = 0 := DFunLike.congr_fun h 0; norm_num [φ] at h0
    have hform : schrodingerForm b 0 φ = 0 := by rw [schrodingerForm_zero_pot_eq]; simp [φ]
    exact (spectralBottom_le_dirichletEigenvalue hb hm Set.univ_nonempty).trans
      (by simpa [hform] using dirichletEigenvalue_le_div hb hm hφ (Set.subset_univ _))

end ConcreteWitnesses
end WeightedGraph
