module

public import PaperLib.Analysis.MvPolynomial.SphericalZonal
public import TauCeti.Analysis.MvPolynomial.Laplacian

import PaperLib.Analysis.Approximation.Jackson.Bernstein
import PaperLib.Analysis.MvPolynomial.ReflectionSubspace
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Weak Spherical Laplace–Beltrami Operator, Sobolev Submodules, and Pawelke's Bernstein Inequality

On the Euclidean unit sphere $\mathbb{S}^{n-1} \subset \mathbb{R}^n$ (`3 ≤ n`) equipped with the
polar surface measure `volume.toSphere` and $L^p(\mathbb{S}^{n-1})$ spaces (`1 ≤ p ≤ ∞`), we
develop:

1. **Classical Laplace–Beltrami compatibility on spherical harmonics**
   (`angularDeriv`, `sum_sq_angularDeriv_eq`, `laplacian_radial_extension_eq`):
   the planar angular momentum derivations $L_{ij} = X_i \partial_j - X_j \partial_i$ satisfy
   the Casimir identity $\frac{1}{2} \sum_{i,j} L_{ij}^2 P = r^2 \Delta P - d(d + n - 2) P$ on
   homogeneous polynomials of degree $d$, and the radial extension $x \mapsto P(x / \|x\|)$ of a
   degree-$j$ harmonic polynomial $P \in \mathcal{H}_j(\mathbb{R}^n)$ has Euclidean Laplacian
   $-j(j + n - 2) P(x)$ at every $x \in \mathbb{S}^{n-1}$.
2. **Weak $L^p$ spherical Laplace–Beltrami operator** (`HasWeakSphereLaplaceBeltrami`):
   spectral characterization $Y_j g = (-j(j+n-2))^r Y_j f$ for all $j \in \mathbb{N}$, together
   with uniqueness, linearity, iteration, action on spherical harmonics, commutation with zonal
   convolutions, and non-vacuity / negative witnesses on `firstCoordHarmonic`.
3. **Spherical Sobolev submodules and linear operator** (`sphereSobolevSubmodule`,
   `weakSphereLaplaceBeltramiLinearMap`): the Sobolev domain $W_p^{2r}(\mathbb{S}^{n-1})$ and
   its unique weak Laplace–Beltrami operator $\widetilde{\Delta}^r$, including inclusion and
   invariance of the spherical polynomial spaces $\Pi_d^n$ and their exact finite harmonic
   expansion.
4. **Pawelke's $L^p$ spherical Bernstein inequality** (`sphereBernsteinConst`,
   `norm_weakSphereLaplaceBeltrami_le`, `norm_weakSphereLaplaceBeltrami_iterate_le`):
   via planar rotations $R_{ij}(t) \in \mathrm{SO}(n)$, the Casimir decomposition of
   $\widetilde{\Delta}$, and Riesz's discrete trigonometric interpolation formula, for every
   `3 ≤ n`, `1 ≤ p ≤ ∞`, `d r : ℕ`, and `f ∈ spherePolyLpSubmodule n p d`,
   $$\|\widetilde{\Delta}^r f\|_{L^p(\mathbb{S}^{n-1})}
     \le C_n^r d^{2r} \|f\|_{L^p(\mathbb{S}^{n-1})}$$
   with the explicit constant `sphereBernsteinConst n = (n * (n - 1) : ℝ) / 2` independent of
   `p`, `d`, `r`, and `f`.

## Main declarations

* `MvPolynomial.angularDeriv`, `MvPolynomial.sum_sq_angularDeriv_eq`,
  `MvPolynomial.sum_sq_angularDeriv_eq_of_mem_harmonicSubmodule`: planar angular momentum
  derivations $L_{ij}$ and the Casimir identity on homogeneous and harmonic polynomials.
* `MvPolynomial.laplacian_radial_extension_eq`: classical Euclidean Laplacian of the
  zero-homogeneous radial extension $x \mapsto P(x / \|x\|)$ at every $x \in \mathbb{S}^{n-1}$.
* `MvPolynomial.sphereLaplaceEig`, `MvPolynomial.HasWeakSphereLaplaceBeltrami`,
  `MvPolynomial.sphereSobolevSubmodule`, `MvPolynomial.weakSphereLaplaceBeltramiLinearMap`:
  weak $L^p$ spherical Laplace–Beltrami predicate, Sobolev submodule, and canonical linear map.
* `MvPolynomial.spherePolyLpSubmodule_le_sphereSobolevSubmodule`,
  `MvPolynomial.weakSphereLaplaceBeltramiLinearMap_mem_spherePolyLpSubmodule`,
  `MvPolynomial.weakSphereLaplaceBeltramiLinearMap_eq_sum_of_mem_spherePolyLpSubmodule`:
  spherical polynomials lie in every spherical Sobolev space with explicit finite spectral action.
* `MvPolynomial.sphereBernsteinConst`, `MvPolynomial.sphereBernsteinConst_pos`,
  `MvPolynomial.norm_weakSphereLaplaceBeltrami_le`,
  `MvPolynomial.norm_weakSphereLaplaceBeltrami_iterate_le`: Pawelke's $L^p$ spherical Bernstein
  inequality (single-step and iterated).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal Nat RealInnerProductSpace Topology

namespace MvPolynomial

local macro "𝔼 " n:term:arg : term => `(EuclideanSpace ℝ (Fin $n))
local macro "𝕊 " n:term:arg : term => `(sphere (0 : EuclideanSpace ℝ (Fin $n)) 1)
local macro "σₛ " n:term:arg : term =>
  `(MeasureTheory.Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin $n))))

/-! ### Section 1: Angular momentum derivations, Casimir identity, and radial extension -/

section ClassicalLaplaceBeltrami

variable {σ R : Type*} [CommRing R]

/-- Planar angular momentum derivation $L_{ij} = X_i \partial_j - X_j \partial_i$ on
`MvPolynomial σ R`. -/
def angularDeriv (i j : σ) : Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  (X i : MvPolynomial σ R) • pderiv j - (X j : MvPolynomial σ R) • pderiv i

/-- Definitional unfolding of `MvPolynomial.angularDeriv`. -/
theorem angularDeriv_def (i j : σ) :
    angularDeriv (R := R) i j =
      (X i : MvPolynomial σ R) • pderiv j - (X j : MvPolynomial σ R) • pderiv i := rfl

/-- Evaluation formula for `angularDeriv i j p`. -/
@[simp, grind =] theorem angularDeriv_apply (i j : σ) (p : MvPolynomial σ R) :
    angularDeriv i j p = X i * pderiv j p - X j * pderiv i p := by
  simp [angularDeriv_def, smul_eq_mul]

@[simp, grind =] theorem angularDeriv_self (i : σ) :
    angularDeriv (R := R) i i = 0 := by
  ext p; simp

theorem angularDeriv_swap (i j : σ) :
    angularDeriv (R := R) j i = -angularDeriv i j := by
  ext p; simp [sub_eq_add_neg]

theorem angularDeriv_X [DecidableEq σ] (i j k : σ) :
    angularDeriv (R := R) i j (X k) =
      (if k = j then X i else 0) - (if k = i then X j else 0) := by
  simp [angularDeriv_apply, pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero]

/-- `angularDeriv i j` preserves homogeneous polynomials of degree `d`. -/
theorem IsHomogeneous.angularDeriv {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d)
    (i j : σ) : (angularDeriv i j p).IsHomogeneous d := by
  rw [angularDeriv_apply]
  rcases eq_or_ne d 0 with rfl | hd
  · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
    rw [hp, pderiv_C, pderiv_C, mul_zero, mul_zero, sub_self]
    exact isHomogeneous_zero σ R 0
  · have h1 : (X i * pderiv j p).IsHomogeneous d := by
      simpa [Nat.add_sub_cancel' (Nat.one_le_iff_ne_zero.mpr hd)] using
        (isHomogeneous_X R i).mul hp.pderiv
    have h2 : (X j * pderiv i p).IsHomogeneous d := by
      simpa [Nat.add_sub_cancel' (Nat.one_le_iff_ne_zero.mpr hd)] using
        (isHomogeneous_X R j).mul hp.pderiv
    exact h1.sub h2

/-- **Casimir identity on homogeneous polynomials**: for any `p : MvPolynomial σ R` homogeneous of
degree `d` in `n = Fintype.card σ` variables,
$$\sum_{i, j} L_{ij}^2 p = 2 \bigl(r^2 \Delta p - d(d + n - 2) p\bigr).$$ -/
theorem sum_sq_angularDeriv_eq [Fintype σ] {p : MvPolynomial σ R} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    ∑ i : σ, ∑ j : σ, angularDeriv i j (angularDeriv i j p) =
      2 * (normSq σ R * laplacian p) -
        ((2 * d * (d + Fintype.card σ) - 4 * d : ℤ) : R) • p := by
  classical
  have hL2 (i j : σ) : angularDeriv i j (angularDeriv i j p) =
      (X i ^ 2 * pderiv j (pderiv j p) + X j ^ 2 * pderiv i (pderiv i p)) -
      (X i * X j * pderiv j (pderiv i p) + X j * X i * pderiv i (pderiv j p)) -
      ((if i = j then (0 : MvPolynomial σ R) else X i * pderiv i p + X j * pderiv j p)) := by
    by_cases hij : i = j
    · subst hij; simp [angularDeriv_self]; ring
    · have hji : j ≠ i := Ne.symm hij
      simp only [angularDeriv_apply, map_sub, pderiv_mul, pderiv_X, Pi.single_apply,
        hij, hji, ↓reduceIte, zero_mul, zero_add, one_mul]
      ring
  simp_rw [hL2, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hA1 : ∑ i : σ, ∑ j : σ, X i ^ 2 * pderiv j (pderiv j p) = normSq σ R * laplacian p := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← normSq_def, ← laplacian_apply]
  have hA2 : ∑ i : σ, ∑ j : σ, X j ^ 2 * pderiv i (pderiv i p) = normSq σ R * laplacian p := by
    rw [Finset.sum_comm]
    exact hA1
  have hEuler : ∑ i : σ, X i * pderiv i p = (d : MvPolynomial σ R) * p := by
    simpa [nsmul_eq_mul] using hp.sum_X_mul_pderiv
  have hEuler2 : ∑ i : σ, ∑ j : σ, X i * X j * pderiv i (pderiv j p) =
      ((d : MvPolynomial σ R) * ((d : MvPolynomial σ R) - 1)) * p := by
    have hstep (j : σ) : ∑ i : σ, X i * pderiv i (pderiv j p) =
        ((d : MvPolynomial σ R) - 1) * pderiv j p := by
      rcases eq_or_ne d 0 with rfl | hd
      · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
        rw [hp, pderiv_C]
        simp
      · have h1 := hp.pderiv (i := j)
        have he := h1.sum_X_mul_pderiv
        rw [nsmul_eq_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hd), Nat.cast_one] at he
        exact he
    calc ∑ i : σ, ∑ j : σ, X i * X j * pderiv i (pderiv j p)
        = ∑ j : σ, X j * (∑ i : σ, X i * pderiv i (pderiv j p)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ((d : MvPolynomial σ R) - 1) * ∑ j : σ, X j * pderiv j p := by
          simp_rw [hstep, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ((d : MvPolynomial σ R) * ((d : MvPolynomial σ R) - 1)) * p := by
          rw [hEuler]; ring
  have hB1 : ∑ i : σ, ∑ j : σ, X i * X j * pderiv j (pderiv i p) =
      ((d : MvPolynomial σ R) * ((d : MvPolynomial σ R) - 1)) * p := by
    have hc : ∀ i j : σ, X i * X j * pderiv j (pderiv i p) = X i * X j * pderiv i (pderiv j p) :=
      fun i j ↦ by rw [pderiv_comm]
    simp_rw [hc]; exact hEuler2
  have hB2 : ∑ i : σ, ∑ j : σ, X j * X i * pderiv i (pderiv j p) =
      ((d : MvPolynomial σ R) * ((d : MvPolynomial σ R) - 1)) * p := by
    have hc : ∀ i j : σ, X j * X i * pderiv i (pderiv j p) = X i * X j * pderiv i (pderiv j p) :=
      fun i j ↦ by ring
    simp_rw [hc]; exact hEuler2
  have hC : ∑ i : σ, ∑ j : σ,
      (if i = j then (0 : MvPolynomial σ R) else X i * pderiv i p + X j * pderiv j p) =
      2 * ((Fintype.card σ : MvPolynomial σ R) - 1) * ((d : MvPolynomial σ R) * p) := by
    have hsplit (i j : σ) :
        (if i = j then (0 : MvPolynomial σ R) else X i * pderiv i p + X j * pderiv j p) =
        (X i * pderiv i p + X j * pderiv j p) -
          (if i = j then X i * pderiv i p + X j * pderiv j p else 0) := by
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i : σ, ∑ _j : σ, X i * pderiv i p =
        (Fintype.card σ : MvPolynomial σ R) * ((d : MvPolynomial σ R) * p) := by
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hEuler]
    have h2 : ∑ _i : σ, ∑ j : σ, X j * pderiv j p =
        (Fintype.card σ : MvPolynomial σ R) * ((d : MvPolynomial σ R) * p) := by
      rw [Finset.sum_comm]; exact h1
    have h3 : ∑ i : σ, ∑ j : σ, (if i = j then X i * pderiv i p + X j * pderiv j p else 0) =
        2 * ((d : MvPolynomial σ R) * p) := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib, hEuler]
      ring
    rw [h1, h2, h3]; ring
  rw [hA1, hA2, hB1, hB2, hC, smul_eq_C_mul]
  simp only [map_sub, map_mul, map_add, map_natCast, map_ofNat, Int.cast_sub, Int.cast_mul,
    Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
  ring

/-- **Casimir eigenvalue on harmonic homogeneous polynomials**: for `p ∈ harmonicSubmodule σ R d`,
$$\sum_{i, j} L_{ij}^2 p = -2 d(d + n - 2) p.$$ -/
theorem sum_sq_angularDeriv_eq_of_mem_harmonicSubmodule [Fintype σ] {p : MvPolynomial σ R} {d : ℕ}
    (hp : p ∈ harmonicSubmodule σ R d) :
    ∑ i : σ, ∑ j : σ, angularDeriv i j (angularDeriv i j p) =
      -((2 * d * (d + Fintype.card σ) - 4 * d : ℤ) : R) • p := by
  have h := sum_sq_angularDeriv_eq (mem_harmonicSubmodule_iff.mp hp).1
  rw [(mem_harmonicSubmodule_iff.mp hp).2, mul_zero, mul_zero, zero_sub] at h
  rw [h, neg_smul]

/-- **Classical Euclidean Laplacian of the zero-homogeneous radial extension** of a degree-`j`
harmonic polynomial: for `P ∈ harmonicSubmodule (Fin n) ℝ j`, the function
$u(x) = P(x / \|x\|)$ on $\mathbb{R}^n \setminus \{0\}$ satisfies
$$\Delta u(x) = -j(j + n - 2)\, P(x)$$
at every $x \in \mathbb{S}^{n-1}$. -/
theorem laplacian_radial_extension_eq {n j : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ harmonicSubmodule (Fin n) ℝ j) (x : 𝕊 n) :
    Laplacian.laplacian (fun y : 𝔼 n ↦ eval (fun i ↦ (‖y‖⁻¹ • y) i) P) (x : 𝔼 n) =
      -((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2)) * eval (fun i ↦ (x : 𝔼 n) i) P := by
  obtain ⟨hPhom, hPlap⟩ := mem_harmonicSubmodule_iff.mp hP
  have hxnorm : ‖(x : 𝔼 n)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hxne : (x : 𝔼 n) ≠ 0 := by intro h0; rw [h0, norm_zero] at hxnorm; norm_num at hxnorm
  have hfeq : (fun y : 𝔼 n ↦ eval (fun i ↦ (‖y‖⁻¹ • y) i) P) =ᶠ[𝓝 (x : 𝔼 n)]
      fun y : 𝔼 n ↦ ((‖y‖ ^ 2) ^ (-(j : ℝ) / 2)) * eval (fun i ↦ y i) P := by
    filter_upwards [isOpen_ne.mem_nhds hxne] with y hy
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hsc := hPhom.eval_smul ‖y‖⁻¹ (fun i ↦ y i)
    simp only [Pi.smul_def, PiLp.smul_apply, smul_eq_mul] at hsc ⊢
    rw [hsc]
    congr 1
    rw [← Real.rpow_natCast (‖y‖) 2, ← Real.rpow_mul hyn.le]
    have hexp : ((2 : ℕ) : ℝ) * (-(j : ℝ) / 2) = -(j : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_neg hyn.le, Real.rpow_natCast, inv_pow]
  have hrad_cd : ContDiffAt ℝ 2 (fun y : 𝔼 n ↦ (‖y‖ ^ 2) ^ (-(j : ℝ) / 2)) (x : 𝔼 n) := by
    have h1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ (-(j : ℝ) / 2)) (‖(x : 𝔼 n)‖ ^ 2) :=
      Real.contDiffAt_rpow_const (Or.inl (by rw [hxnorm]; norm_num))
    exact h1.comp (x : 𝔼 n) (contDiff_norm_sq ℝ).contDiffAt
  have hP_cd : ContDiffAt ℝ 2 (fun y : 𝔼 n ↦ eval (fun i ↦ y i) P) (x : 𝔼 n) :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap P).contDiff.contDiffAt
  have hlap_eq : Laplacian.laplacian (fun y : 𝔼 n ↦ eval (fun i ↦ (‖y‖⁻¹ • y) i) P) (x : 𝔼 n) =
      Laplacian.laplacian
        (fun y : 𝔼 n ↦ (‖y‖ ^ 2) ^ (-(j : ℝ) / 2) * eval (fun i ↦ y i) P) (x : 𝔼 n) := by
    have h1 : iteratedFDeriv ℝ 2 (fun y : 𝔼 n ↦ eval (fun i ↦ (‖y‖⁻¹ • y) i) P) (x : 𝔼 n) =
        iteratedFDeriv ℝ 2
          (fun y : 𝔼 n ↦ (‖y‖ ^ 2) ^ (-(j : ℝ) / 2) * eval (fun i ↦ y i) P) (x : 𝔼 n) :=
      (Filter.EventuallyEq.iteratedFDeriv ℝ hfeq 2).eq_of_nhds
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis _) (x : 𝔼 n),
      congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis _) (x : 𝔼 n), h1]
  rw [hlap_eq, hrad_cd.laplacian_fun_mul hP_cd]
  have hPlap_x : Laplacian.laplacian (fun y : 𝔼 n ↦ eval (fun i ↦ y i) P) (x : 𝔼 n) = 0 := by
    have hl := congrFun (laplacian_eval_euclidean P) (x : 𝔼 n)
    rw [hPlap, map_zero] at hl
    exact hl
  set α : ℝ := -(j : ℝ) / 2
  have hF_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ α) (‖(x : 𝔼 n)‖ ^ 2) :=
    Real.contDiffAt_rpow_const (Or.inl (by rw [hxnorm]; norm_num))
  have hF_deriv1 : deriv (fun t : ℝ ↦ t ^ α) 1 = α := by
    have h := (Real.hasDerivAt_rpow_const (p := α) (Or.inl one_ne_zero)).deriv
    rw [h]; simp
  have hF_deriv2 : deriv (deriv (fun t : ℝ ↦ t ^ α)) 1 = α * (α - 1) := by
    have heq : deriv (fun t : ℝ ↦ t ^ α) =ᶠ[𝓝 (1 : ℝ)] fun t ↦ α * t ^ (α - 1) := by
      filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with t ht
      exact (Real.hasDerivAt_rpow_const (p := α) (Or.inl ht)).deriv
    rw [heq.deriv_eq]
    have h := ((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl one_ne_zero)).const_mul α).deriv
    rw [h]; simp
  have hrad_lap : Laplacian.laplacian (fun y : 𝔼 n ↦ (‖y‖ ^ 2) ^ α) (x : 𝔼 n) =
      4 * α * (α - 1) + 2 * (n : ℝ) * α := by
    have hcomp := hF_cd.laplacian_comp (contDiff_norm_sq ℝ).contDiffAt (E := 𝔼 n)
    have hgrad_nsq : ‖gradient (fun y : 𝔼 n ↦ ‖y‖ ^ 2) (x : 𝔼 n)‖ ^ 2 = 4 := by
      have hg : gradient (fun y : 𝔼 n ↦ ‖y‖ ^ 2) (x : 𝔼 n) = (2 : ℝ) • (x : 𝔼 n) := by
        apply ext_inner_right ℝ
        intro v
        rw [inner_gradient_left, (hasStrictFDerivAt_norm_sq (x : 𝔼 n)).hasFDerivAt.fderiv]
        simp [inner_smul_left]
      rw [hg, norm_smul, Real.norm_ofNat, hxnorm]; norm_num
    rw [Function.comp_def] at hcomp
    rw [hcomp, hxnorm, one_pow, hF_deriv1, hF_deriv2, hgrad_nsq, TauCeti.laplacian_norm_sq,
      finrank_euclideanSpace_fin]
    ring
  have hinner_grad :
      ⟪gradient (fun y : 𝔼 n ↦ (‖y‖ ^ 2) ^ α) (x : 𝔼 n),
        gradient (fun y : 𝔼 n ↦ eval (fun i ↦ y i) P) (x : 𝔼 n)⟫ =
      2 * α * (j : ℝ) * eval (fun i ↦ (x : 𝔼 n) i) P := by
    have hrad_grad : gradient (fun y : 𝔼 n ↦ (‖y‖ ^ 2) ^ α) (x : 𝔼 n) =
        (2 * α) • (x : 𝔼 n) := by
      apply ext_inner_right ℝ
      intro v
      have hfd := ((Real.hasDerivAt_rpow_const (p := α)
        (Or.inl (by rw [hxnorm]; norm_num))).comp_hasFDerivAt
        (x : 𝔼 n) (hasStrictFDerivAt_norm_sq (x : 𝔼 n)).hasFDerivAt).fderiv
      rw [Function.comp_def] at hfd
      rw [inner_gradient_left, hfd]
      simp [hxnorm, inner_smul_left]; ring
    rw [hrad_grad, inner_smul_left, real_inner_comm, inner_gradient_left,
      fderiv_eval_euclidean_apply]
    have hEul := congrArg (eval (fun i ↦ (x : 𝔼 n) i)) hPhom.sum_X_mul_pderiv
    simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at hEul
    have hcomm : ∑ i : Fin n, eval (fun k ↦ (x : 𝔼 n) k) (pderiv i P) * (x : 𝔼 n) i =
        (j : ℝ) * eval (fun k ↦ (x : 𝔼 n) k) P := by
      rw [← hEul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm]; simp only [conj_trivial]; ring
  rw [hPlap_x, mul_zero, zero_add, hinner_grad, hrad_lap]
  dsimp only [α]
  ring

end ClassicalLaplaceBeltrami

/-! ### Section 2: Weak $L^p$ spherical Laplace–Beltrami operator and Sobolev submodules -/

section WeakLaplaceBeltrami

/-- Spectral eigenvalue `-(j * (j + n - 2))` of the spherical Laplace–Beltrami operator on
degree-`j` spherical harmonics on $\mathbb{S}^{n-1}$. -/
def sphereLaplaceEig (n j : ℕ) : ℝ := -((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2))

/-- Definitional unfolding of `MvPolynomial.sphereLaplaceEig`. -/
theorem sphereLaplaceEig_def (n j : ℕ) :
    sphereLaplaceEig n j = -((j : ℝ) * ((j : ℝ) + (n : ℝ) - 2)) := rfl

@[simp, grind =] theorem sphereLaplaceEig_zero (n : ℕ) : sphereLaplaceEig n 0 = 0 := by
  simp [sphereLaplaceEig_def]

@[simp, grind =] theorem sphereLaplaceEig_one (n : ℕ) :
    sphereLaplaceEig n 1 = -((n : ℝ) - 1) := by
  rw [sphereLaplaceEig_def]; push_cast; ring

theorem sphereLaplaceEig_nonpos {n : ℕ} (hn : 2 ≤ n) (j : ℕ) : sphereLaplaceEig n j ≤ 0 := by
  rw [sphereLaplaceEig_def]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem sphereLaplaceEig_neg_of_pos {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) :
    sphereLaplaceEig n j < 0 := by
  rw [sphereLaplaceEig_def]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  nlinarith

/-- **Weak $L^p$ spherical Laplace–Beltrami relation**: `g = \widetilde{\Delta}^r f` weakly on
$L^p(\mathbb{S}^{n-1})$ (`3 ≤ n`, `1 ≤ p ≤ ∞`) iff every degree-`j` harmonic projection satisfies
`Y_j g = (-(j * (j + n - 2))) ^ r • Y_j f`. -/
def HasWeakSphereLaplaceBeltrami (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ)
    (f g : Lp ℝ p (σₛ n)) : Prop :=
  ∀ j : ℕ, zonalProjectionLp n p hn j g =
    ((-(j * (j + n - 2) : ℝ)) ^ r) • zonalProjectionLp n p hn j f

/-- Definitional unfolding of `MvPolynomial.HasWeakSphereLaplaceBeltrami`. -/
theorem hasWeakSphereLaplaceBeltrami_def {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hn : 3 ≤ n} {r : ℕ}
    {f g : Lp ℝ p (σₛ n)} :
    HasWeakSphereLaplaceBeltrami n p hn r f g ↔
      ∀ j : ℕ, zonalProjectionLp n p hn j g =
        ((-(j * (j + n - 2) : ℝ)) ^ r) • zonalProjectionLp n p hn j f := Iff.rfl

/-- Equivalent formulation using `sphereLaplaceEig`. -/
theorem hasWeakSphereLaplaceBeltrami_iff {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hn : 3 ≤ n} {r : ℕ}
    {f g : Lp ℝ p (σₛ n)} :
    HasWeakSphereLaplaceBeltrami n p hn r f g ↔
      ∀ j : ℕ, zonalProjectionLp n p hn j g =
        (sphereLaplaceEig n j ^ r) • zonalProjectionLp n p hn j f := by
  simp only [hasWeakSphereLaplaceBeltrami_def, sphereLaplaceEig_def]

namespace HasWeakSphereLaplaceBeltrami

/-- Uniqueness of the weak $L^p$ spherical Laplace–Beltrami image. -/
theorem unique {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hn : 3 ≤ n} {r : ℕ} {f g₁ g₂ : Lp ℝ p (σₛ n)}
    (h₁ : HasWeakSphereLaplaceBeltrami n p hn r f g₁)
    (h₂ : HasWeakSphereLaplaceBeltrami n p hn r f g₂) : g₁ = g₂ :=
  sub_eq_zero.mp <| eq_zero_of_forall_zonalProjectionLp_eq_zero hn fun j ↦ by
    rw [map_sub, h₁ j, h₂ j, sub_self]

/-- At order `r = 0`, `HasWeakSphereLaplaceBeltrami n p hn 0 f g` holds iff `g = f`. -/
theorem zero_order_iff {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hn : 3 ≤ n} {f g : Lp ℝ p (σₛ n)} :
    HasWeakSphereLaplaceBeltrami n p hn 0 f g ↔ g = f := by
  constructor
  · intro h
    exact sub_eq_zero.mp <| eq_zero_of_forall_zonalProjectionLp_eq_zero hn fun j ↦ by
      simpa using sub_eq_zero.mpr (h j)
  · rintro rfl j; simp

theorem of_zero {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (f : Lp ℝ p (σₛ n)) :
    HasWeakSphereLaplaceBeltrami n p hn 0 f f :=
  zero_order_iff.mpr rfl

theorem zero {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ) :
    HasWeakSphereLaplaceBeltrami n p hn r (0 : Lp ℝ p (σₛ n)) 0 := fun j ↦ by
  simp

theorem add {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hn : 3 ≤ n} {r : ℕ}
    {f₁ f₂ g₁ g₂ : Lp ℝ p (σₛ n)}
    (h₁ : HasWeakSphereLaplaceBeltrami n p hn r f₁ g₁)
    (h₂ : HasWeakSphereLaplaceBeltrami n p hn r f₂ g₂) :
    HasWeakSphereLaplaceBeltrami n p hn r (f₁ + f₂) (g₁ + g₂) := fun j ↦ by
  rw [map_add, map_add, h₁ j, h₂ j, smul_add]

theorem smul {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hn : 3 ≤ n} {r : ℕ} {f g : Lp ℝ p (σₛ n)}
    (c : ℝ) (h : HasWeakSphereLaplaceBeltrami n p hn r f g) :
    HasWeakSphereLaplaceBeltrami n p hn r (c • f) (c • g) := fun j ↦ by
  rw [map_smul, map_smul, h j, smul_comm]

theorem neg {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hn : 3 ≤ n} {r : ℕ} {f g : Lp ℝ p (σₛ n)}
    (h : HasWeakSphereLaplaceBeltrami n p hn r f g) :
    HasWeakSphereLaplaceBeltrami n p hn r (-f) (-g) := fun j ↦ by
  rw [map_neg, map_neg, h j, smul_neg]

theorem sub {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hn : 3 ≤ n} {r : ℕ}
    {f₁ f₂ g₁ g₂ : Lp ℝ p (σₛ n)}
    (h₁ : HasWeakSphereLaplaceBeltrami n p hn r f₁ g₁)
    (h₂ : HasWeakSphereLaplaceBeltrami n p hn r f₂ g₂) :
    HasWeakSphereLaplaceBeltrami n p hn r (f₁ - f₂) (g₁ - g₂) := fun j ↦ by
  rw [map_sub, map_sub, h₁ j, h₂ j, smul_sub]

/-- Composition / semigroup property in the iteration order `r + s`. -/
theorem comp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hn : 3 ≤ n} {r s : ℕ}
    {f g h : Lp ℝ p (σₛ n)}
    (hfg : HasWeakSphereLaplaceBeltrami n p hn r f g)
    (hgh : HasWeakSphereLaplaceBeltrami n p hn s g h) :
    HasWeakSphereLaplaceBeltrami n p hn (r + s) f h := fun j ↦ by
  rw [hgh j, hfg j, smul_smul, ← pow_add, add_comm s r]

/-- Action on a degree-`k` spherical harmonic in $L^p(\mathbb{S}^{n-1})$. -/
theorem of_mem_sphericalHarmonicLpSubmoduleP {n k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (r : ℕ) {f : Lp ℝ p (σₛ n)} (hf : f ∈ sphericalHarmonicLpSubmoduleP n p k) :
    HasWeakSphereLaplaceBeltrami n p hn r f
      (((-(k * (k + n - 2) : ℝ)) ^ r) • f) := by
  rcases mem_sphericalHarmonicLpSubmoduleP_iff.mp hf with ⟨Y, hY, rfl⟩
  intro j
  rw [map_smul, zonalProjectionLp_toLp_of_mem hn hY]
  split_ifs with hjk
  · subst hjk; rfl
  · simp

/-- Constants are annihilated by every positive power `r ≥ 1` of the weak spherical
Laplace–Beltrami operator. -/
theorem const {n r : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n) (hr : 1 ≤ r)
    {f : Lp ℝ p (σₛ n)} (hf : f ∈ sphereConstLpSubmodule n p) :
    HasWeakSphereLaplaceBeltrami n p hn r f 0 := by
  have h := of_mem_sphericalHarmonicLpSubmoduleP hn r hf
  simpa [zero_pow (Nat.ne_of_gt hr)] using h

/-- Commutation of `HasWeakSphereLaplaceBeltrami` with bounded zonal convolutions. -/
theorem zonalConvLp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hn : 3 ≤ n} {r : ℕ}
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    {f₁ f₂ : Lp ℝ p (σₛ n)} (h : HasWeakSphereLaplaceBeltrami n p hn r f₁ f₂) :
    HasWeakSphereLaplaceBeltrami n p hn r
      (MvPolynomial.zonalConvLp n p (by omega) g hg f₁)
      (MvPolynomial.zonalConvLp n p (by omega) g hg f₂) := fun j ↦ by
  rw [zonalProjectionLp_zonalConvLp hn hg f₂, zonalProjectionLp_zonalConvLp hn hg f₁,
    h j, smul_comm]

end HasWeakSphereLaplaceBeltrami

/-- Positive non-vacuity witness: `firstCoordHarmonic` is a weak eigenfunction with eigenvalue
`(-(n - 1)) ^ r` at every order `r`. -/
theorem hasWeakSphereLaplaceBeltrami_firstCoordHarmonic {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) (r : ℕ) :
    HasWeakSphereLaplaceBeltrami n p hn r
      (ContinuousMap.toLp p (σₛ n) ℝ (firstCoordHarmonic n (by omega)))
      (((-((n : ℝ) - 1)) ^ r) •
        ContinuousMap.toLp p (σₛ n) ℝ (firstCoordHarmonic n (by omega))) := by
  have hmem : ContinuousMap.toLp p (σₛ n) ℝ (firstCoordHarmonic n (by omega)) ∈
      sphericalHarmonicLpSubmoduleP n p 1 :=
    mem_sphericalHarmonicLpSubmoduleP_iff.mpr
      ⟨firstCoordHarmonic n (by omega), firstCoordHarmonic_mem_sphericalHarmonicSubmodule _, rfl⟩
  have h := HasWeakSphereLaplaceBeltrami.of_mem_sphericalHarmonicLpSubmoduleP hn r hmem
  convert h using 2
  ring

/-- Negative non-vacuity witness: `firstCoordHarmonic` is not weakly harmonic
(`¬ HasWeakSphereLaplaceBeltrami n p hn 1 (toLp firstCoordHarmonic) 0`). -/
theorem not_hasWeakSphereLaplaceBeltrami_firstCoordHarmonic_zero {n : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 3 ≤ n) :
    ¬ HasWeakSphereLaplaceBeltrami n p hn 1
      (ContinuousMap.toLp p (σₛ n) ℝ (firstCoordHarmonic n (by omega))) 0 := by
  intro h0
  have h1 := hasWeakSphereLaplaceBeltrami_firstCoordHarmonic (p := p) hn 1
  have heq := h1.unique h0
  rw [pow_one] at heq
  have hc : -((n : ℝ) - 1) ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have htoLp0 : ContinuousMap.toLp p (σₛ n) ℝ (firstCoordHarmonic n (by omega)) = 0 :=
    (smul_eq_zero.mp heq).resolve_left hc
  exact firstCoordHarmonic_ne_zero (by omega)
    (ContinuousMap.toLp_injective (σₛ n) (by rwa [map_zero]))

/-- **Spherical Sobolev submodule** $W_p^{2r}(\mathbb{S}^{n-1})$ consisting of all
`f : Lp ℝ p (volume.toSphere)` admitting a weak $r$-th spherical Laplace–Beltrami image. -/
def sphereSobolevSubmodule (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ) :
    Submodule ℝ (Lp ℝ p (σₛ n)) where
  carrier := {f | ∃ g, HasWeakSphereLaplaceBeltrami n p hn r f g}
  zero_mem' := ⟨0, HasWeakSphereLaplaceBeltrami.zero hn r⟩
  add_mem' := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ ⟨g₁ + g₂, hg₁.add hg₂⟩
  smul_mem' := fun c _ ⟨g, hg⟩ ↦ ⟨c • g, hg.smul c⟩

/-- Definitional characterization of membership in `sphereSobolevSubmodule`. -/
@[simp, grind =] theorem mem_sphereSobolevSubmodule_iff {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hn : 3 ≤ n} {r : ℕ} {f : Lp ℝ p (σₛ n)} :
    f ∈ sphereSobolevSubmodule n p hn r ↔ ∃ g, HasWeakSphereLaplaceBeltrami n p hn r f g :=
  Iff.rfl

/-- **Weak $r$-th spherical Laplace–Beltrami linear operator** on `sphereSobolevSubmodule n p hn r`.
-/
def weakSphereLaplaceBeltramiLinearMap (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ) :
    sphereSobolevSubmodule n p hn r →ₗ[ℝ] Lp ℝ p (σₛ n) where
  toFun f := Classical.choose f.property
  map_add' f₁ f₂ := by
    have h₁ : HasWeakSphereLaplaceBeltrami n p hn r f₁.val (Classical.choose f₁.property) :=
      Classical.choose_spec f₁.property
    have h₂ : HasWeakSphereLaplaceBeltrami n p hn r f₂.val (Classical.choose f₂.property) :=
      Classical.choose_spec f₂.property
    have h₁₂ : HasWeakSphereLaplaceBeltrami n p hn r (f₁.val + f₂.val)
        (Classical.choose (f₁ + f₂).property) := Classical.choose_spec (f₁ + f₂).property
    exact h₁₂.unique (h₁.add h₂)
  map_smul' c f := by
    have hf : HasWeakSphereLaplaceBeltrami n p hn r f.val (Classical.choose f.property) :=
      Classical.choose_spec f.property
    have hcf : HasWeakSphereLaplaceBeltrami n p hn r (c • f.val) (Classical.choose
        (c • f).property) :=
      Classical.choose_spec (c • f).property
    exact hcf.unique (hf.smul c)

/-- Defining spectral property of `weakSphereLaplaceBeltramiLinearMap`. -/
theorem hasWeakSphereLaplaceBeltrami_weakSphereLaplaceBeltramiLinearMap {n : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 3 ≤ n) (r : ℕ) (f : sphereSobolevSubmodule n p hn r) :
    HasWeakSphereLaplaceBeltrami n p hn r f.val
      (weakSphereLaplaceBeltramiLinearMap n p hn r f) :=
  Classical.choose_spec f.property

/-- Uniqueness characterization of `weakSphereLaplaceBeltramiLinearMap`. -/
theorem weakSphereLaplaceBeltramiLinearMap_eq_of_hasWeak {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hn : 3 ≤ n} {r : ℕ} {f : sphereSobolevSubmodule n p hn r} {g : Lp ℝ p (σₛ n)}
    (h : HasWeakSphereLaplaceBeltrami n p hn r f.val g) :
    weakSphereLaplaceBeltramiLinearMap n p hn r f = g :=
  (hasWeakSphereLaplaceBeltrami_weakSphereLaplaceBeltramiLinearMap hn r f).unique h

@[simp, grind =] theorem weakSphereLaplaceBeltramiLinearMap_zero_order {n : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hn : 3 ≤ n) (f : sphereSobolevSubmodule n p hn 0) :
    weakSphereLaplaceBeltramiLinearMap n p hn 0 f = f.val :=
  weakSphereLaplaceBeltramiLinearMap_eq_of_hasWeak (HasWeakSphereLaplaceBeltrami.of_zero hn f.val)

/-- Every spherical polynomial space $\Pi_d^n$ is contained in `sphereSobolevSubmodule n p hn r`. -/
theorem spherePolyLpSubmodule_le_sphereSobolevSubmodule (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hn : 3 ≤ n) (d r : ℕ) :
    spherePolyLpSubmodule n p d ≤ sphereSobolevSubmodule n p hn r := by
  rw [spherePolyLpSubmodule_def]
  refine iSup_le fun k ↦ iSup_le fun _ f hf ↦ ?_
  exact ⟨((-(k * (k + n - 2) : ℝ)) ^ r) • f,
    HasWeakSphereLaplaceBeltrami.of_mem_sphericalHarmonicLpSubmoduleP hn r hf⟩

/-- Explicit finite harmonic sum formula for `weakSphereLaplaceBeltramiLinearMap` on $\Pi_d^n$. -/
theorem weakSphereLaplaceBeltramiLinearMap_eq_sum_of_mem_spherePolyLpSubmodule
    {n d r : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    {f : Lp ℝ p (σₛ n)} (hf : f ∈ spherePolyLpSubmodule n p d) :
    weakSphereLaplaceBeltramiLinearMap n p hn r
      ⟨f, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d r hf⟩ =
      ∑ j ∈ Finset.range (d + 1),
        ((-(j * (j + n - 2) : ℝ)) ^ r) • zonalProjectionLp n p hn j f := by
  refine weakSphereLaplaceBeltramiLinearMap_eq_of_hasWeak fun k ↦ ?_
  rw [map_sum]
  simp_rw [map_smul, zonalProjectionLp_zonalProjectionLp hn]
  have hterm : ∀ j ∈ Finset.range (d + 1),
      ((-(j * (j + n - 2) : ℝ)) ^ r) •
        (if k = j then zonalProjectionLp n p hn k f else 0) =
      if j = k then ((-(k * (k + n - 2) : ℝ)) ^ r) • zonalProjectionLp n p hn k f else 0 := by
    intro j _
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hkd : k ≤ d
  · simp [Finset.mem_range, show k < d + 1 by omega]
  · have hvan : zonalProjectionLp n p hn k f = 0 :=
      (mem_spherePolyLpSubmodule_iff hn).mp hf k (by omega)
    simp [Finset.mem_range, show ¬(k < d + 1) by omega, hvan]

/-- `weakSphereLaplaceBeltramiLinearMap` preserves $\Pi_d^n$ for all `d r : ℕ`. -/
theorem weakSphereLaplaceBeltramiLinearMap_mem_spherePolyLpSubmodule
    {n d r : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    {f : Lp ℝ p (σₛ n)} (hf : f ∈ spherePolyLpSubmodule n p d) :
    weakSphereLaplaceBeltramiLinearMap n p hn r
      ⟨f, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d r hf⟩ ∈
      spherePolyLpSubmodule n p d := by
  rw [weakSphereLaplaceBeltramiLinearMap_eq_sum_of_mem_spherePolyLpSubmodule hn hf]
  refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
  rw [spherePolyLpSubmodule_def]
  refine Submodule.mem_iSup_of_mem j
    (Submodule.mem_iSup_of_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) ?_)
  rw [← range_zonalProjectionLp_eq hn]
  exact ⟨f, rfl⟩

end WeakLaplaceBeltrami

/-! ### Section 3: Planar rotations, Riesz interpolation, and Pawelke's Bernstein inequality -/

section PawelkeBernstein

/-- Explicit constant `n * (n - 1) / 2` in Pawelke's $L^p$ spherical Bernstein inequality on
$\mathbb{S}^{n-1}$ (`3 ≤ n`), independent of `p`, `d`, `r`, and `f`. -/
def sphereBernsteinConst (n : ℕ) : ℝ := ((n : ℝ) * ((n : ℝ) - 1)) / 2

/-- Definitional unfolding of `MvPolynomial.sphereBernsteinConst`. -/
theorem sphereBernsteinConst_def (n : ℕ) :
    sphereBernsteinConst n = ((n : ℝ) * ((n : ℝ) - 1)) / 2 := rfl

/-- Strict positivity of `sphereBernsteinConst n` for all `3 ≤ n` (in fact `2 ≤ n`). -/
theorem sphereBernsteinConst_pos {n : ℕ} (hn : 2 ≤ n) : 0 < sphereBernsteinConst n := by
  rw [sphereBernsteinConst_def]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

private lemma fin_sum_erase_two {n : ℕ} {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℝ) :
    ∑ k : Fin n, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
  have h1 : ∑ k : Fin n, f k = f i + ∑ k ∈ Finset.univ.erase i, f k :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm
  have h2 : ∑ k ∈ Finset.univ.erase i, f k =
      f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k :=
    (Finset.add_sum_erase (Finset.univ.erase i) f
      (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)).symm
  rw [h1, h2, add_assoc]

/-- Planar rotation in the `(i, j)` coordinate plane of `EuclideanSpace ℝ (Fin n)` by angle `t`,
acting as identity when `i = j`. -/
private def planarRot {n : ℕ} (i j : Fin n) (t : ℝ) : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n :=
  if hij : i = j then LinearIsometryEquiv.refl ℝ (𝔼 n)
  else
    { toFun := fun x ↦ WithLp.toLp 2 fun k ↦
        if k = i then Real.cos t * x i - Real.sin t * x j
        else if k = j then Real.sin t * x i + Real.cos t * x j
        else x k
      invFun := fun x ↦ WithLp.toLp 2 fun k ↦
        if k = i then Real.cos t * x i + Real.sin t * x j
        else if k = j then -Real.sin t * x i + Real.cos t * x j
        else x k
      map_add' := fun x y ↦ by
        ext k; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext k; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring
      left_inv := fun x ↦ by
        ext k
        change (if k = i then Real.cos t * (if i = i then Real.cos t * x i - Real.sin t * x j
              else if i = j then Real.sin t * x i + Real.cos t * x j else x i) +
            Real.sin t * (if j = i then Real.cos t * x i - Real.sin t * x j
              else if j = j then Real.sin t * x i + Real.cos t * x j else x j)
          else if k = j then -Real.sin t * (if i = i then Real.cos t * x i - Real.sin t * x j
              else if i = j then Real.sin t * x i + Real.cos t * x j else x i) +
            Real.cos t * (if j = i then Real.cos t * x i - Real.sin t * x j
              else if j = j then Real.sin t * x i + Real.cos t * x j else x j)
          else if k = i then Real.cos t * x i - Real.sin t * x j
          else if k = j then Real.sin t * x i + Real.cos t * x j else x k) = x k
        have hji : j ≠ i := Ne.symm hij
        have hsc := Real.sin_sq_add_cos_sq t
        by_cases hki : k = i
        · subst hki; simp only [↓reduceIte, hji]; linear_combination x k * hsc
        · by_cases hkj : k = j
          · subst hkj; simp only [hki, ↓reduceIte]; linear_combination x k * hsc
          · simp [hki, hkj]
      right_inv := fun x ↦ by
        ext k
        change (if k = i then Real.cos t * (if i = i then Real.cos t * x i + Real.sin t * x j
              else if i = j then -Real.sin t * x i + Real.cos t * x j else x i) -
            Real.sin t * (if j = i then Real.cos t * x i + Real.sin t * x j
              else if j = j then -Real.sin t * x i + Real.cos t * x j else x j)
          else if k = j then Real.sin t * (if i = i then Real.cos t * x i + Real.sin t * x j
              else if i = j then -Real.sin t * x i + Real.cos t * x j else x i) +
            Real.cos t * (if j = i then Real.cos t * x i + Real.sin t * x j
              else if j = j then -Real.sin t * x i + Real.cos t * x j else x j)
          else if k = i then Real.cos t * x i + Real.sin t * x j
          else if k = j then -Real.sin t * x i + Real.cos t * x j else x k) = x k
        have hji : j ≠ i := Ne.symm hij
        have hsc := Real.sin_sq_add_cos_sq t
        by_cases hki : k = i
        · subst hki; simp only [↓reduceIte, hji]; linear_combination x k * hsc
        · by_cases hkj : k = j
          · subst hkj; simp only [hki, ↓reduceIte]; linear_combination x k * hsc
          · simp [hki, hkj]
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        change ∑ k : Fin n,
            (if k = i then Real.cos t * x i - Real.sin t * x j
             else if k = j then Real.sin t * x i + Real.cos t * x j else x k) ^ 2 =
          ∑ k : Fin n, x k ^ 2
        rw [fin_sum_erase_two hij, fin_sum_erase_two hij]
        have hji : j ≠ i := Ne.symm hij
        have hrest :
            ∑ k ∈ (Finset.univ.erase i).erase j,
              (if k = i then Real.cos t * x i - Real.sin t * x j
               else if k = j then Real.sin t * x i + Real.cos t * x j else x k) ^ 2 =
            ∑ k ∈ (Finset.univ.erase i).erase j, x k ^ 2 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hki, hkj]
        rw [hrest]
        simp only [↓reduceIte, hji]
        have hsc := Real.sin_sq_add_cos_sq t
        linear_combination (x i ^ 2 + x j ^ 2) * hsc }

private lemma planarRot_apply {n : ℕ} {i j : Fin n} (hij : i ≠ j) (t : ℝ) (x : 𝔼 n) (k : Fin n) :
    planarRot i j t x k =
      if k = i then Real.cos t * x i - Real.sin t * x j
      else if k = j then Real.sin t * x i + Real.cos t * x j
      else x k := by
  simp [planarRot, hij]

private lemma planarRot_zero {n : ℕ} (i j : Fin n) (x : 𝔼 n) :
    planarRot i j 0 x = x := by
  by_cases hij : i = j
  · subst hij; simp [planarRot]
  · ext k
    rw [planarRot_apply hij]
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]

private lemma planarRot_periodic {n : ℕ} (i j : Fin n) (x : 𝔼 n) (t : ℝ) :
    planarRot i j (t + 2 * Real.pi) x = planarRot i j t x := by
  by_cases hij : i = j
  · subst hij; simp [planarRot]
  · ext k
    rw [planarRot_apply hij, planarRot_apply hij]
    simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma measurePreserving_unitSphereEquiv_toSphere {n : ℕ} (hn : 1 ≤ n)
    (U : 𝔼 n ≃ₗᵢ[ℝ] 𝔼 n) :
    MeasurePreserving U.unitSphereEquiv (σₛ n) (σₛ n) := by
  have hmp := measurePreserving_unitSphereEquiv U
  rw [toSphere_eq_smul_uniformSphereMeasure hn]
  exact hmp.smul_measure _

/-- Derivative of `t ↦ eval (planarRot i j t x) P` equals `eval (planarRot i j t x) (L_{ij} P)`.
-/
private lemma hasDerivAt_eval_planarRot {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (P : MvPolynomial (Fin n) ℝ) (x : 𝔼 n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ eval (fun k ↦ planarRot i j s x k) P)
      (eval (fun k ↦ planarRot i j t x k) (angularDeriv i j P)) t := by
  have hji : j ≠ i := Ne.symm hij
  have hcoord : ∀ k : Fin n,
      HasDerivAt (fun s : ℝ ↦ planarRot i j s x k)
        (if k = i then -planarRot i j t x j
         else if k = j then planarRot i j t x i
         else 0) t := fun k ↦ by
    simp_rw [planarRot_apply hij]
    by_cases hki : k = i
    · simp only [hki, ↓reduceIte, hji]
      have h1 := (Real.hasDerivAt_cos t).mul_const (x i)
      have h2 := (Real.hasDerivAt_sin t).mul_const (x j)
      exact (h1.sub h2).congr_deriv (by ring)
    · by_cases hkj : k = j
      · simp only [hkj, hji, ↓reduceIte]
        have h1 := (Real.hasDerivAt_sin t).mul_const (x i)
        have h2 := (Real.hasDerivAt_cos t).mul_const (x j)
        exact (h1.add h2).congr_deriv (by ring)
      · simp only [hki, hkj, ↓reduceIte]
        exact hasDerivAt_const t (x k)
  have hvec : HasDerivAt (fun s : ℝ ↦ fun k ↦ planarRot i j s x k)
      (fun k ↦ if k = i then -planarRot i j t x j
               else if k = j then planarRot i j t x i
               else 0) t :=
    hasDerivAt_pi.mpr hcoord
  have hcomp := (P.hasFDerivAt_eval (fun k ↦ planarRot i j t x k)).comp_hasDerivAt t hvec
  refine hcomp.congr_deriv ?_
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    angularDeriv_apply, map_sub, map_mul, eval_X]
  rw [fin_sum_erase_two hij]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
      eval (fun l ↦ planarRot i j t x l) (pderiv k P) *
        (if k = i then -planarRot i j t x j else if k = j then planarRot i j t x i else 0) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hki, hkj]
  rw [hrest, add_zero]
  simp only [↓reduceIte, hji]
  ring

private lemma periodic_ofReal_cos :
    Function.Periodic (fun t : ℝ ↦ (Real.cos t : ℂ)) (2 * Real.pi) := fun t ↦ by
  simp [Real.cos_add_two_pi]

private lemma periodic_ofReal_sin :
    Function.Periodic (fun t : ℝ ↦ (Real.sin t : ℂ)) (2 * Real.pi) := fun t ↦ by
  simp [Real.sin_add_two_pi]

private lemma real_cos_mem_trigPolySubspace_two_pi :
    AddCircle.liftPeriodic (T := 2 * Real.pi) (fun t : ℝ ↦ (Real.cos t : ℂ))
      periodic_ofReal_cos (by fun_prop) ∈
      AddCircle.trigPolySubspace (2 * Real.pi) 1 := by
  have heq : AddCircle.liftPeriodic (T := 2 * Real.pi) (fun t : ℝ ↦ (Real.cos t : ℂ))
      periodic_ofReal_cos (by fun_prop) =
      AddCircle.trigCosine (2 * Real.pi) 1 := by
    ext u
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    change AddCircle.liftPeriodic (T := 2 * Real.pi) (fun s : ℝ ↦ (Real.cos s : ℂ))
        periodic_ofReal_cos (by fun_prop) (t : AddCircle (2 * Real.pi)) =
      AddCircle.trigCosine (2 * Real.pi) 1 (t : AddCircle (2 * Real.pi))
    rw [AddCircle.liftPeriodic_coe, AddCircle.trigCosine_coe]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    congr 1; push_cast; field_simp [hpi]
  rw [heq]
  exact AddCircle.trigCosine_mem_trigPolySubspace 1

private lemma real_sin_mem_trigPolySubspace_two_pi :
    AddCircle.liftPeriodic (T := 2 * Real.pi) (fun t : ℝ ↦ (Real.sin t : ℂ))
      periodic_ofReal_sin (by fun_prop) ∈
      AddCircle.trigPolySubspace (2 * Real.pi) 1 := by
  have heq : AddCircle.liftPeriodic (T := 2 * Real.pi) (fun t : ℝ ↦ (Real.sin t : ℂ))
      periodic_ofReal_sin (by fun_prop) =
      (1 / (2 * Complex.I)) •
        (AddCircle.fourier (T := 2 * Real.pi) 1 - AddCircle.fourier (T := 2 * Real.pi) (-1)) := by
    ext u
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    change AddCircle.liftPeriodic (T := 2 * Real.pi) (fun s : ℝ ↦ (Real.sin s : ℂ))
        periodic_ofReal_sin (by fun_prop) (t : AddCircle (2 * Real.pi)) =
      ((1 / (2 * Complex.I)) •
        (AddCircle.fourier (T := 2 * Real.pi) 1 - AddCircle.fourier (T := 2 * Real.pi) (-1)))
        (t : AddCircle (2 * Real.pi))
    rw [AddCircle.liftPeriodic_coe, smul_apply, sub_apply,
      AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply, Complex.ofReal_sin, Complex.sin]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) * (t : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        (t : ℂ) * Complex.I := by
      push_cast; field_simp [hpi]
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * (t : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        -(t : ℂ) * Complex.I := by
      push_cast; field_simp [hpi]
    rw [h1, h2, smul_eq_mul]
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]; ring
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (AddCircle.fourier_mem_trigPolySubspace (by simp))
    (AddCircle.fourier_mem_trigPolySubspace (by simp)))

private lemma continuous_planarRot_coord {n : ℕ} (i j : Fin n) (x : 𝔼 n) (k : Fin n) :
    Continuous fun t : ℝ ↦ planarRot i j t x k := by
  by_cases hij : i = j
  · subst hij
    simp only [planarRot, ↓reduceDIte, LinearIsometryEquiv.coe_refl, id_eq]
    fun_prop
  · simp_rw [planarRot_apply hij]; split_ifs <;> fun_prop

private lemma periodic_planarRot_coord {n : ℕ} (i j : Fin n) (x : 𝔼 n) (k : Fin n) :
    Function.Periodic (fun t : ℝ ↦ (planarRot i j t x k : ℂ)) (2 * Real.pi) := fun t ↦ by
  dsimp only
  rw [planarRot_periodic i j x t]

private lemma periodic_eval_planarRot {n : ℕ} (i j : Fin n) (P : MvPolynomial (Fin n) ℝ)
    (x : 𝔼 n) :
    Function.Periodic (fun t : ℝ ↦ (eval (fun k ↦ planarRot i j t x k) P : ℂ)) (2 * Real.pi) :=
  fun t ↦ by
    dsimp only
    rw [planarRot_periodic i j x t]

/-- For any polynomial `P` of total degree `≤ d`, the periodic complexified orbit
`t ↦ (eval (planarRot i j t x) P : ℂ)` lifts into `AddCircle.trigPolySubspace (2 * π) d`. -/
private lemma liftPeriodic_eval_planarRot_mem_trigPolySubspace {n d : ℕ} (i j : Fin n)
    (P : MvPolynomial (Fin n) ℝ) (hPdeg : P.totalDegree ≤ d) (x : 𝔼 n) :
    AddCircle.liftPeriodic (T := 2 * Real.pi)
      (fun t : ℝ ↦ (eval (fun k ↦ planarRot i j t x k) P : ℂ))
      (periodic_eval_planarRot i j P x)
      (Complex.continuous_ofReal.comp
        ((MvPolynomial.continuous_eval (p := P)).comp
          (continuous_pi fun k ↦ continuous_planarRot_coord i j x k))) ∈
      AddCircle.trigPolySubspace (2 * Real.pi) d := by
  let coordMap (k : Fin n) : C(AddCircle (2 * Real.pi), ℂ) :=
    AddCircle.liftPeriodic (T := 2 * Real.pi) (fun t : ℝ ↦ (planarRot i j t x k : ℂ))
      (periodic_planarRot_coord i j x k)
      (Complex.continuous_ofReal.comp (continuous_planarRot_coord i j x k))
  let cosC : C(AddCircle (2 * Real.pi), ℂ) :=
    AddCircle.liftPeriodic (T := 2 * Real.pi) (fun t : ℝ ↦ (Real.cos t : ℂ))
      periodic_ofReal_cos (by fun_prop)
  let sinC : C(AddCircle (2 * Real.pi), ℂ) :=
    AddCircle.liftPeriodic (T := 2 * Real.pi) (fun t : ℝ ↦ (Real.sin t : ℂ))
      periodic_ofReal_sin (by fun_prop)
  have hcoord : ∀ k : Fin n, coordMap k ∈ AddCircle.trigPolySubspace (2 * Real.pi) 1 := fun k ↦ by
    by_cases hij : i = j
    · subst hij
      have hconst : coordMap k = (x k : ℂ) • (1 : C(AddCircle (2 * Real.pi), ℂ)) := by
        ext u; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
        change coordMap k (t : AddCircle (2 * Real.pi)) = _
        dsimp only [coordMap]
        rw [AddCircle.liftPeriodic_coe]
        simp [planarRot]
      rw [hconst]
      exact Submodule.smul_mem _ _ (AddCircle.one_mem_trigPolySubspace _ _)
    · by_cases hki : k = i
      · subst hki
        have heq : coordMap k = (x k : ℂ) • cosC - (x j : ℂ) • sinC := by
          ext u; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
          change coordMap k (t : AddCircle (2 * Real.pi)) =
            ((x k : ℂ) • cosC - (x j : ℂ) • sinC) (t : AddCircle (2 * Real.pi))
          dsimp only [coordMap, cosC, sinC]
          rw [AddCircle.liftPeriodic_coe, sub_apply, smul_apply,
            smul_apply, AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe,
            planarRot_apply hij]
          simp [smul_eq_mul]; ring
        rw [heq]
        exact Submodule.sub_mem _
          (Submodule.smul_mem _ _ real_cos_mem_trigPolySubspace_two_pi)
          (Submodule.smul_mem _ _ real_sin_mem_trigPolySubspace_two_pi)
      · by_cases hkj : k = j
        · subst hkj
          have heq : coordMap k = (x i : ℂ) • sinC + (x k : ℂ) • cosC := by
            ext u; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
            change coordMap k (t : AddCircle (2 * Real.pi)) =
              ((x i : ℂ) • sinC + (x k : ℂ) • cosC) (t : AddCircle (2 * Real.pi))
            dsimp only [coordMap, cosC, sinC]
            rw [AddCircle.liftPeriodic_coe, add_apply, smul_apply,
              smul_apply, AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe,
              planarRot_apply hij]
            simp [hki, smul_eq_mul]; ring
          rw [heq]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ real_sin_mem_trigPolySubspace_two_pi)
            (Submodule.smul_mem _ _ real_cos_mem_trigPolySubspace_two_pi)
        · have heq : coordMap k = (x k : ℂ) • (1 : C(AddCircle (2 * Real.pi), ℂ)) := by
            ext u; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
            change coordMap k (t : AddCircle (2 * Real.pi)) = _
            dsimp only [coordMap]
            rw [AddCircle.liftPeriodic_coe, smul_apply, planarRot_apply hij]
            simp [hki, hkj]
          rw [heq]
          exact Submodule.smul_mem _ _ (AddCircle.one_mem_trigPolySubspace _ _)
  have hlift_eq : AddCircle.liftPeriodic (T := 2 * Real.pi)
      (fun t : ℝ ↦ (eval (fun k ↦ planarRot i j t x k) P : ℂ))
      (periodic_eval_planarRot i j P x)
      (Complex.continuous_ofReal.comp
        ((MvPolynomial.continuous_eval (p := P)).comp
          (continuous_pi fun k ↦ continuous_planarRot_coord i j x k))) =
      ∑ s ∈ P.support, (P.coeff s : ℂ) • ∏ k ∈ s.support, (coordMap k) ^ (s k) := by
    ext u
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    change AddCircle.liftPeriodic (T := 2 * Real.pi) _ _ _ (t : AddCircle (2 * Real.pi)) =
      (∑ s ∈ P.support, (P.coeff s : ℂ) • ∏ k ∈ s.support, (coordMap k) ^ (s k))
        (t : AddCircle (2 * Real.pi))
    rw [AddCircle.liftPeriodic_coe, eval_eq', Complex.ofReal_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, FunLike.coe_prod, Finset.prod_apply, pow_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_prod]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ s.support) fun k _ hk ↦ by
      rw [Finsupp.notMem_support_iff.mp hk, pow_zero, Complex.ofReal_one]]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    dsimp only [coordMap]
    rw [AddCircle.liftPeriodic_coe, Complex.ofReal_pow]
  rw [hlift_eq]
  refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ ?_
  have hs_le : ∑ k ∈ s.support, s k ≤ d := by
    have := Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hs
    exact this.trans hPdeg
  have hprod : ∀ (S : Finset (Fin n)),
      ∏ k ∈ S, (coordMap k) ^ (s k) ∈ AddCircle.trigPolySubspace (2 * Real.pi) (∑ k ∈ S, s k) := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact AddCircle.one_mem_trigPolySubspace _ _
    | cons a S ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons]
      have hpow : ∀ m : ℕ, (coordMap a) ^ m ∈ AddCircle.trigPolySubspace (2 * Real.pi) m := by
        intro m
        induction m with
        | zero => simp [AddCircle.one_mem_trigPolySubspace]
        | succ m ihm =>
          rw [pow_succ]
          exact AddCircle.mul_mem_trigPolySubspace ihm (hcoord a)
      exact AddCircle.mul_mem_trigPolySubspace (hpow (s a)) ih
  exact AddCircle.trigPolySubspace_mono hs_le (hprod s.support)

/-- **Riesz discrete interpolation for planar angular derivatives**: for any `1 ≤ d`, `i ≠ j`,
and `P : MvPolynomial (Fin n) ℝ` of total degree `≤ d`,
$$(L_{ij} P)(x) = \sum_{m=0}^{2d-1} w_m P(R_{ij}(y_m) x)$$
where $w_m = \mathrm{rieszWeight}\,d\,m$ and $y_m = \mathrm{rieszNode}\,(2\pi)\,d\,m$. -/
private lemma eval_angularDeriv_eq_sum_rieszWeight {n d : ℕ} (hd : 1 ≤ d) {i j : Fin n}
    (hij : i ≠ j) {P : MvPolynomial (Fin n) ℝ} (hPdeg : P.totalDegree ≤ d) (x : 𝔼 n) :
    eval (fun k ↦ x k) (angularDeriv i j P) =
      ∑ m ∈ Finset.range (2 * d),
        AddCircle.rieszWeight d m *
          eval (fun k ↦ planarRot i j (AddCircle.rieszNode (2 * Real.pi) d m) x k) P := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let Q : C(AddCircle (2 * Real.pi), ℂ) :=
    AddCircle.liftPeriodic (T := 2 * Real.pi)
      (fun t : ℝ ↦ (eval (fun k ↦ planarRot i j t x k) P : ℂ))
      (periodic_eval_planarRot i j P x)
      (Complex.continuous_ofReal.comp
        ((MvPolynomial.continuous_eval (p := P)).comp
          (continuous_pi fun k ↦ continuous_planarRot_coord i j x k)))
  have hQmem : Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) d :=
    liftPeriodic_eval_planarRot_mem_trigPolySubspace i j P hPdeg x
  have hriesz := AddCircle.deriv_coe_eq_sum_rieszWeight (T := 2 * Real.pi) hd hQmem 0
  have hQcoe (t : ℝ) : Q (t : AddCircle (2 * Real.pi)) =
      (eval (fun k ↦ planarRot i j t x k) P : ℂ) :=
    AddCircle.liftPeriodic_coe _ _ _ t
  have hderiv0 : deriv (fun t : ℝ ↦ Q (t : AddCircle (2 * Real.pi))) 0 =
      (eval (fun k ↦ x k) (angularDeriv i j P) : ℂ) := by
    simp_rw [hQcoe]
    have hdR := hasDerivAt_eval_planarRot hij P x 0
    rw [planarRot_zero] at hdR
    exact hdR.ofReal_comp.deriv
  rw [hderiv0] at hriesz
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hdiv : (2 * (Real.pi : ℂ)) / ((2 * Real.pi : ℝ) : ℂ) = 1 := by
    push_cast; exact div_self hpi
  rw [hdiv, one_mul] at hriesz
  have hrhs : ∑ m ∈ Finset.range (2 * d), (AddCircle.rieszWeight d m : ℂ) *
      Q ((0 + AddCircle.rieszNode (2 * Real.pi) d m : ℝ) : AddCircle (2 * Real.pi)) =
      ((∑ m ∈ Finset.range (2 * d),
        AddCircle.rieszWeight d m *
          eval (fun k ↦ planarRot i j (AddCircle.rieszNode (2 * Real.pi) d m) x k) P : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [zero_add, hQcoe, Complex.ofReal_mul]
  rw [hrhs] at hriesz
  exact Complex.ofReal_injective hriesz

/-- Pointwise $L^p$ norm bound for a single angular derivative `L_{ij}` on polynomials of total
degree `≤ d`: `‖toLp (sphereEval (L_{ij} P))‖ ≤ d * ‖toLp (sphereEval P)‖`. -/
private lemma norm_toLp_sphereEval_angularDeriv_le {n d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 1 ≤ n) (i j : Fin n) {P : MvPolynomial (Fin n) ℝ} (hPdeg : P.totalDegree ≤ d) :
    ‖ContinuousMap.toLp p (σₛ n) ℝ (sphereEval (angularDeriv i j P))‖ ≤
      (d : ℝ) * ‖ContinuousMap.toLp p (σₛ n) ℝ (sphereEval P)‖ := by
  rcases eq_or_ne i j with rfl | hij
  · simp only [angularDeriv_self, zero_apply, map_zero, norm_zero]
    positivity
  rcases eq_or_ne d 0 with rfl | hd0
  · have hP0 : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hPdeg)
    rw [hP0, angularDeriv_apply, pderiv_C, pderiv_C, mul_zero, mul_zero, sub_self, map_zero,
      map_zero, norm_zero]
    positivity
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  set fP : Lp ℝ p (σₛ n) := ContinuousMap.toLp p (σₛ n) ℝ (sphereEval P)
  have hrep : ContinuousMap.toLp p (σₛ n) ℝ (sphereEval (angularDeriv i j P)) =
      ∑ m ∈ Finset.range (2 * d),
        AddCircle.rieszWeight d m •
          Lp.compMeasurePreserving
            (planarRot i j (AddCircle.rieszNode (2 * Real.pi) d m)).unitSphereEquiv
            (measurePreserving_unitSphereEquiv_toSphere hn _) fP := by
    refine Lp.ext ?_
    have h1 := ContinuousMap.coeFn_toLp (p := p) (σₛ n) (𝕜 := ℝ) (sphereEval (angularDeriv i j P))
    have hsum_ae : ∀ (S : Finset ℕ) (g : ℕ → Lp ℝ p (σₛ n)),
        ((∑ m ∈ S, g m : Lp ℝ p (σₛ n)) : (𝕊 n) → ℝ) =ᵐ[σₛ n] fun x ↦ ∑ m ∈ S, g m x := by
      intro S g
      induction S using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact (Lp.coeFn_zero ℝ p (σₛ n)).mono fun x hx ↦ by
          simpa only [Pi.zero_apply] using hx
      | cons a S ha ih =>
        simp only [Finset.sum_cons]
        exact (Lp.coeFn_add _ _).trans <| ih.mono fun x hx ↦ by
          simp only [Pi.add_apply, hx]
    have h2 := hsum_ae (Finset.range (2 * d)) fun m ↦
      AddCircle.rieszWeight d m •
        Lp.compMeasurePreserving
          (planarRot i j (AddCircle.rieszNode (2 * Real.pi) d m)).unitSphereEquiv
          (measurePreserving_unitSphereEquiv_toSphere hn _) fP
    have hterm : ∀ m ∈ Finset.range (2 * d),
        ((AddCircle.rieszWeight d m •
          Lp.compMeasurePreserving
            (planarRot i j (AddCircle.rieszNode (2 * Real.pi) d m)).unitSphereEquiv
            (measurePreserving_unitSphereEquiv_toSphere hn _) fP :
            Lp ℝ p (σₛ n)) : (𝕊 n) → ℝ) =ᵐ[σₛ n]
        fun x : 𝕊 n ↦ AddCircle.rieszWeight d m *
          eval (fun k ↦ planarRot i j (AddCircle.rieszNode (2 * Real.pi) d m) (x : 𝔼 n) k) P := by
      intro m _
      set U := planarRot i j (AddCircle.rieszNode (2 * Real.pi) d m)
      have hmp := measurePreserving_unitSphereEquiv_toSphere hn U
      have hsm := Lp.coeFn_smul (AddCircle.rieszWeight d m)
        (Lp.compMeasurePreserving U.unitSphereEquiv hmp fP)
      have hcm := Lp.coeFn_compMeasurePreserving fP hmp
      have htl := hmp.quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (p := p) (σₛ n) (𝕜 := ℝ) (sphereEval P))
      filter_upwards [hsm, hcm, htl] with x hx1 hx2 hx3
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, Function.comp_apply]
      have hx3' : fP (U.unitSphereEquiv x) = sphereEval P (U.unitSphereEquiv x) := hx3
      rw [hx3', sphereEval_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
      simp_rw [Algebra.algebraMap_self, RingHom.id_apply]
    have hfin : ∀ᵐ x ∂(σₛ n), ∀ m ∈ Finset.range (2 * d),
        (AddCircle.rieszWeight d m •
          Lp.compMeasurePreserving
            (planarRot i j (AddCircle.rieszNode (2 * Real.pi) d m)).unitSphereEquiv
            (measurePreserving_unitSphereEquiv_toSphere hn _) fP : Lp ℝ p (σₛ n)) x =
        AddCircle.rieszWeight d m *
          eval (fun k ↦ planarRot i j (AddCircle.rieszNode (2 * Real.pi) d m) (x : 𝔼 n) k) P :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr hterm
    filter_upwards [h1, h2, hfin] with x hx1 hx2 hx3
    rw [hx1, hx2, sphereEval_apply]
    simp_rw [Algebra.algebraMap_self, RingHom.id_apply]
    rw [eval_angularDeriv_eq_sum_rieszWeight hd hij hPdeg (x : 𝔼 n)]
    exact Finset.sum_congr rfl fun m hm ↦ (hx3 m hm).symm
  rw [hrep]
  refine (norm_sum_le _ _).trans ?_
  have hle : ∑ m ∈ Finset.range (2 * d),
      ‖AddCircle.rieszWeight d m •
        Lp.compMeasurePreserving
          (planarRot i j (AddCircle.rieszNode (2 * Real.pi) d m)).unitSphereEquiv
          (measurePreserving_unitSphereEquiv_toSphere hn _) fP‖ ≤
      ∑ m ∈ Finset.range (2 * d), |AddCircle.rieszWeight d m| * ‖fP‖ := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, Lp.norm_compMeasurePreserving]
  exact hle.trans_eq (by rw [← Finset.sum_mul, AddCircle.sum_abs_rieszWeight hd])

/-- **Pawelke's Spherical Bernstein Inequality (first order)** on $L^p(\mathbb{S}^{n-1})$:
for every `3 ≤ n`, `1 ≤ p ≤ ∞`, `d : ℕ`, and `f ∈ spherePolyLpSubmodule n p d`,
$$\|\widetilde{\Delta} f\|_{L^p(\mathbb{S}^{n-1})}
  \le \frac{n(n - 1)}{2} d^2 \|f\|_{L^p(\mathbb{S}^{n-1})}.$$ -/
theorem norm_weakSphereLaplaceBeltrami_le {n d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    {f : Lp ℝ p (σₛ n)} (hf : f ∈ spherePolyLpSubmodule n p d) :
    ‖weakSphereLaplaceBeltramiLinearMap n p hn 1
      ⟨f, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d 1 hf⟩‖ ≤
      sphereBernsteinConst n * (d : ℝ) ^ 2 * ‖f‖ := by
  have hdecomp : f = ∑ j ∈ Finset.range (d + 1), zonalProjectionLp n p hn j f :=
    sub_eq_zero.mp <| eq_zero_of_forall_zonalProjectionLp_eq_zero hn fun k ↦ by
      rw [map_sub, map_sum, Finset.sum_congr rfl fun j _ ↦ show zonalProjectionLp n p hn k
            (zonalProjectionLp n p hn j f) = if j = k then zonalProjectionLp n p hn k f else 0
          by rw [zonalProjectionLp_zonalProjectionLp]; simp only [eq_comm],
        Finset.sum_ite_eq']
      by_cases hkd : k ≤ d
      · simp [Finset.mem_range, show k < d + 1 by omega]
      · simp [Finset.mem_range, show ¬(k < d + 1) by omega,
          (mem_spherePolyLpSubmodule_iff hn).mp hf k (by omega)]
  have hex : ∀ j ∈ Finset.range (d + 1),
      ∃ P : MvPolynomial (Fin n) ℝ, P ∈ harmonicSubmodule (Fin n) ℝ j ∧
        ContinuousMap.toLp p (σₛ n) ℝ (sphereEval P) = zonalProjectionLp n p hn j f := by
    intro j _
    obtain ⟨Y, hY, hYeq⟩ := zonalProjectionLp_mem_map_sphericalHarmonicSubmodule hn j f
    obtain ⟨P, hP, rfl⟩ := mem_sphericalHarmonicSubmodule_iff.mp hY
    exact ⟨P, hP, hYeq⟩
  choose P hPmem hPeq using fun j (hj : j ∈ Finset.range (d + 1)) ↦ hex j hj
  let Q : MvPolynomial (Fin n) ℝ := ∑ j ∈ (Finset.range (d + 1)).attach, P j.val j.property
  have hQdeg : Q.totalDegree ≤ d :=
    totalDegree_finsetSum_le fun j _ ↦
      (mem_harmonicSubmodule_iff.mp (hPmem j.val j.property)).1.totalDegree_le.trans
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.property))
  have hf_eq_Q : f = ContinuousMap.toLp p (σₛ n) ℝ (sphereEval Q) := by
    rw [hdecomp, map_sum, map_sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun j _ ↦ (hPeq j.val j.property).symm
  have hcasimir : (2 : ℝ) • weakSphereLaplaceBeltramiLinearMap n p hn 1
      ⟨f, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d 1 hf⟩ =
      ∑ i : Fin n, ∑ j : Fin n,
        ContinuousMap.toLp p (σₛ n) ℝ
          (sphereEval (angularDeriv i j (angularDeriv i j Q))) := by
    rw [weakSphereLaplaceBeltramiLinearMap_eq_sum_of_mem_spherePolyLpSubmodule hn hf,
      Finset.smul_sum, ← Finset.sum_attach]
    have hL2_sum : ∀ i j : Fin n,
        ContinuousMap.toLp p (σₛ n) ℝ
          (sphereEval (angularDeriv i j (angularDeriv i j Q))) =
        ∑ k ∈ (Finset.range (d + 1)).attach,
          ContinuousMap.toLp p (σₛ n) ℝ
            (sphereEval (angularDeriv i j (angularDeriv i j (P k.val k.property)))) := fun i j ↦ by
      dsimp only [Q]; simp only [map_sum]
    simp_rw [hL2_sum]
    have hswap : ∑ i : Fin n, ∑ j : Fin n, ∑ k ∈ (Finset.range (d + 1)).attach,
        ContinuousMap.toLp p (σₛ n) ℝ
          (sphereEval (angularDeriv i j (angularDeriv i j (P k.val k.property)))) =
        ∑ k ∈ (Finset.range (d + 1)).attach, ∑ i : Fin n, ∑ j : Fin n,
          ContinuousMap.toLp p (σₛ n) ℝ
            (sphereEval (angularDeriv i j (angularDeriv i j (P k.val k.property)))) := by
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [← map_sum]
    rw [sum_sq_angularDeriv_eq_of_mem_harmonicSubmodule (hPmem k.val k.property),
      map_smul, map_smul, hPeq k.val k.property, smul_smul, pow_one, Fintype.card_fin]
    congr 1
    push_cast
    ring
  have hL2_deg : ∀ i j : Fin n, (angularDeriv i j Q).totalDegree ≤ d := fun i j ↦ by
    dsimp only [Q]
    rw [map_sum]
    exact totalDegree_finsetSum_le fun k _ ↦
      ((mem_harmonicSubmodule_iff.mp
          (hPmem k.val k.property)).1.angularDeriv i j).totalDegree_le.trans
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp k.property))
  have hbound : ‖(2 : ℝ) • weakSphereLaplaceBeltramiLinearMap n p hn 1
      ⟨f, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d 1 hf⟩‖ ≤
      ((n : ℝ) * ((n : ℝ) - 1)) * (d : ℝ) ^ 2 * ‖f‖ := by
    rw [hcasimir]
    refine (norm_sum_le _ _).trans ?_
    have hrow : ∀ i : Fin n,
        ‖∑ j : Fin n, ContinuousMap.toLp p (σₛ n) ℝ
          (sphereEval (angularDeriv i j (angularDeriv i j Q)))‖ ≤
        ((n : ℝ) - 1) * (d : ℝ) ^ 2 * ‖f‖ := fun i ↦ by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j : Fin n,
          ‖ContinuousMap.toLp p (σₛ n) ℝ
            (sphereEval (angularDeriv i j (angularDeriv i j Q)))‖ ≤
          if j ≠ i then (d : ℝ) ^ 2 * ‖f‖ else 0 := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp
        · simp only [ne_eq, hji, not_false_eq_true, ↓reduceIte]
          calc ‖ContinuousMap.toLp p (σₛ n) ℝ
                  (sphereEval (angularDeriv i j (angularDeriv i j Q)))‖
              ≤ (d : ℝ) * ‖ContinuousMap.toLp p (σₛ n) ℝ
                  (sphereEval (angularDeriv i j Q))‖ :=
                norm_toLp_sphereEval_angularDeriv_le (by omega) i j (hL2_deg i j)
            _ ≤ (d : ℝ) * ((d : ℝ) * ‖ContinuousMap.toLp p (σₛ n) ℝ (sphereEval Q)‖) :=
                mul_le_mul_of_nonneg_left
                  (norm_toLp_sphereEval_angularDeriv_le (by omega) i j hQdeg) (Nat.cast_nonneg d)
            _ = (d : ℝ) ^ 2 * ‖f‖ := by rw [← hf_eq_Q]; ring
      refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
      rw [← Finset.sum_filter, Finset.sum_const]
      have hcard : (Finset.univ.filter fun j : Fin n ↦ j ≠ i).card = n - 1 := by
        rw [show Finset.univ.filter (fun j : Fin n ↦ j ≠ i) = Finset.univ.erase i by
          ext j; simp [Finset.mem_erase]]
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [hcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, mul_assoc]
    refine (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [norm_smul, Real.norm_ofNat] at hbound
  rw [sphereBernsteinConst_def]
  linarith

/-- **Iterated Pawelke Spherical Bernstein Inequality** on $L^p(\mathbb{S}^{n-1})$:
for every `3 ≤ n`, `1 ≤ p ≤ ∞`, `d r : ℕ`, and `f ∈ spherePolyLpSubmodule n p d`,
$$\|\widetilde{\Delta}^r f\|_{L^p(\mathbb{S}^{n-1})}
  \le \left(\frac{n(n - 1)}{2}\right)^r d^{2r} \|f\|_{L^p(\mathbb{S}^{n-1})}.$$ -/
theorem norm_weakSphereLaplaceBeltrami_iterate_le {n d r : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) {f : Lp ℝ p (σₛ n)} (hf : f ∈ spherePolyLpSubmodule n p d) :
    ‖weakSphereLaplaceBeltramiLinearMap n p hn r
      ⟨f, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d r hf⟩‖ ≤
      (sphereBernsteinConst n) ^ r * (d : ℝ) ^ (2 * r) * ‖f‖ := by
  induction r with
  | zero =>
    rw [weakSphereLaplaceBeltramiLinearMap_zero_order, pow_zero, mul_zero, pow_zero,
      one_mul, one_mul]
  | succ k ih =>
    set g : Lp ℝ p (σₛ n) := weakSphereLaplaceBeltramiLinearMap n p hn k
      ⟨f, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d k hf⟩
    have hg_mem : g ∈ spherePolyLpSubmodule n p d :=
      weakSphereLaplaceBeltramiLinearMap_mem_spherePolyLpSubmodule hn hf
    have hg_weak : HasWeakSphereLaplaceBeltrami n p hn k f g :=
      hasWeakSphereLaplaceBeltrami_weakSphereLaplaceBeltramiLinearMap hn k
        ⟨f, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d k hf⟩
    have hg1_weak : HasWeakSphereLaplaceBeltrami n p hn 1 g
        (weakSphereLaplaceBeltramiLinearMap n p hn 1
          ⟨g, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d 1 hg_mem⟩) :=
      hasWeakSphereLaplaceBeltrami_weakSphereLaplaceBeltramiLinearMap hn 1
        ⟨g, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d 1 hg_mem⟩
    have hstep : weakSphereLaplaceBeltramiLinearMap n p hn (k + 1)
        ⟨f, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d (k + 1) hf⟩ =
        weakSphereLaplaceBeltramiLinearMap n p hn 1
          ⟨g, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d 1 hg_mem⟩ :=
      weakSphereLaplaceBeltramiLinearMap_eq_of_hasWeak (hg_weak.comp hg1_weak)
    rw [hstep]
    have h1 := norm_weakSphereLaplaceBeltrami_le hn hg_mem
    have hCpos : 0 ≤ sphereBernsteinConst n * (d : ℝ) ^ 2 :=
      mul_nonneg (sphereBernsteinConst_pos (by omega)).le (sq_nonneg _)
    calc ‖weakSphereLaplaceBeltramiLinearMap n p hn 1
            ⟨g, spherePolyLpSubmodule_le_sphereSobolevSubmodule n p hn d 1 hg_mem⟩‖
        ≤ sphereBernsteinConst n * (d : ℝ) ^ 2 * ‖g‖ := h1
      _ ≤ sphereBernsteinConst n * (d : ℝ) ^ 2 *
            ((sphereBernsteinConst n) ^ k * (d : ℝ) ^ (2 * k) * ‖f‖) :=
          mul_le_mul_of_nonneg_left ih hCpos
      _ = (sphereBernsteinConst n) ^ (k + 1) * (d : ℝ) ^ (2 * (k + 1)) * ‖f‖ := by
          rw [pow_succ', show 2 * (k + 1) = 2 + 2 * k by omega, pow_add]; ring

end PawelkeBernstein

end MvPolynomial
