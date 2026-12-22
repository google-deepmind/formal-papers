module

public import PaperLib.NumericalAnalysis.Approximation.BezierSubdivision.Univariate

import Mathlib.Topology.Algebra.Polynomial

/-!
# Bivariate Bézier Patches, Tensor-Product Blossoms, and Box Restriction

Algebraic, geometric, and analytic foundations of bivariate tensor-product Bézier patches,
bivariate polar forms (blossoms), and affine box restrictions over real vector spaces:

- **Bivariate patches**: `PaperLib.Bezier.patch`, factored row/column univariate representations
  (`PaperLib.Bezier.patch_eq_curve_curve`, `PaperLib.Bezier.patch_eq_curve_transpose`), linearity,
  constant patches, and continuity (`PaperLib.Bezier.continuous_patch`).
- **Tensor-product blossoms and box restriction**: `PaperLib.Bezier.bivariateBlossom`,
  `PaperLib.Bezier.restrictBox`, linearity, continuity
  (`PaperLib.Bezier.continuous_bivariateBlossom`), and factored row/column restriction
  (`PaperLib.Bezier.restrictBox_eq_restrictInterval`).
- **Structure theorem**: factored polar-form representations
  (`PaperLib.Bezier.bivariateBlossom_eq_polarForm_row`,
  `PaperLib.Bezier.bivariateBlossom_eq_polarForm_col`), separate symmetry, slotwise multi-affinity,
  diagonal and corner interpolation, convex-hull enclosure, scalar extremum and positivity bounds,
  bivariate Bernstein coefficient uniqueness (`PaperLib.Bezier.patch_eqOn_Icc_iff`), and box
  reparametrization and functoriality (`PaperLib.Bezier.patch_restrictBox`,
  `PaperLib.Bezier.restrictBox_restrictBox`).

## Main definitions

- `PaperLib.Bezier.patch`, `PaperLib.Bezier.bivariateBlossom`, `PaperLib.Bezier.restrictBox`

## Main results

- `PaperLib.Bezier.patch_eq_curve_curve`, `PaperLib.Bezier.patch_eq_curve_transpose`,
  `PaperLib.Bezier.patch_const`, `PaperLib.Bezier.map_patch`, `PaperLib.Bezier.patch_add`,
  `PaperLib.Bezier.patch_smul`, `PaperLib.Bezier.continuous_patch`
- `PaperLib.Bezier.map_bivariateBlossom`, `PaperLib.Bezier.continuous_bivariateBlossom`,
  `PaperLib.Bezier.map_restrictBox`, `PaperLib.Bezier.restrictBox_eq_restrictInterval`,
  `PaperLib.Bezier.restrictBox_zero_one`
- `PaperLib.Bezier.bivariateBlossom_eq_polarForm_row`,
  `PaperLib.Bezier.bivariateBlossom_eq_polarForm_col`,
  `PaperLib.Bezier.bivariateBlossom_comp_perm_fst`,
  `PaperLib.Bezier.bivariateBlossom_comp_perm_snd`,
  `PaperLib.Bezier.bivariateBlossom_update_affine_fst`,
  `PaperLib.Bezier.bivariateBlossom_update_affine_snd`,
  `PaperLib.Bezier.bivariateBlossom_const_diag`, `PaperLib.Bezier.patch_zero_zero`,
  `PaperLib.Bezier.patch_one_zero`, `PaperLib.Bezier.patch_zero_one`,
  `PaperLib.Bezier.patch_one_one`, `PaperLib.Bezier.bivariateBlossom_mem_convexHull`,
  `PaperLib.Bezier.min_le_bivariateBlossom`, `PaperLib.Bezier.bivariateBlossom_le_max`,
  `PaperLib.Bezier.patch_nonneg`, `PaperLib.Bezier.patch_pos`,
  `PaperLib.Bezier.patch_eqOn_Icc_iff`, `PaperLib.Bezier.patch_restrictBox`,
  `PaperLib.Bezier.restrictBox_restrictBox`

## References

- L. Ramshaw, *Blossoms are polar forms*, Computer Aided Geometric Design **6** (1989), 323–358.
  DOI: `10.1016/0167-8396(89)90032-0`.
- H.-P. Seidel, *Polar Forms and Triangular B-Spline Surfaces*, in *Euclidean Geometry and
  Computers*, World Scientific, 1992. DOI: `10.1142/9789814355858_0007`.
- C. de Boor, *A Practical Guide to Splines*, Applied Mathematical Sciences **27**, Springer,
  1978. DOI: `10.1007/978-1-4612-6333-3`.
- R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften **303**, Springer, 1993. DOI: `10.1007/978-3-662-02888-9`.
* Jia-Xuan Li, Ying-Ying Yu, Ya-Shu Liu, Xin Li, Ye Ji, et al., *Bijectivity analysis of
  rational T-spline surfaces via Bernstein representations*, arXiv:2608.09838 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Bezier

section Patch

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Bivariate tensor-product Bézier patch
$\mathcal{S}_C(\xi, \eta) = \sum_{r=0}^m \sum_{s=0}^n B_r^m(\xi) B_s^n(\eta) C_{r,s}$. -/
noncomputable def patch {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E) (ξ η : ℝ) : E :=
  ∑ r : Fin (m + 1), ∑ s : Fin (n + 1),
    ((bernsteinPolynomial ℝ m r.val).eval ξ * (bernsteinPolynomial ℝ n s.val).eval η) • C r s

/-- Definitional unfolding of `PaperLib.Bezier.patch`. -/
theorem patch_def {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E) :
    patch C = fun ξ η ↦ ∑ r : Fin (m + 1), ∑ s : Fin (n + 1),
      ((bernsteinPolynomial ℝ m r.val).eval ξ * (bernsteinPolynomial ℝ n s.val).eval η) •
        C r s := by
  rfl

@[simp, grind =]
theorem patch_apply {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E) (ξ η : ℝ) :
    patch C ξ η = ∑ r : Fin (m + 1), ∑ s : Fin (n + 1),
      ((bernsteinPolynomial ℝ m r.val).eval ξ * (bernsteinPolynomial ℝ n s.val).eval η) •
        C r s := by
  rfl

/-- Factored row representation of `PaperLib.Bezier.patch` as an iterated univariate Bézier
curve. -/
theorem patch_eq_curve_curve {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E) (ξ η : ℝ) :
    patch C ξ η = curve (fun r ↦ curve (C r) η) ξ := by
  rw [patch_apply, curve_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [curve_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ (smul_smul _ _ _).symm

/-- Factored column representation of `PaperLib.Bezier.patch` via the transposed control net. -/
theorem patch_eq_curve_transpose {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E) (ξ η : ℝ) :
    patch C ξ η = curve (fun s ↦ curve (fun r ↦ C r s) ξ) η := by
  rw [patch_apply, Finset.sum_comm, curve_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [curve_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [smul_smul, mul_comm]

/-- Constant control nets produce constant bivariate Bézier patches. -/
theorem patch_const {m n : ℕ} (x : E) (ξ η : ℝ) :
    patch (fun (_ : Fin (m + 1)) (_ : Fin (n + 1)) ↦ x) ξ η = x := by
  rw [patch_eq_curve_curve]
  simp_rw [curve_const]

/-- Linear maps commute with `PaperLib.Bezier.patch` via post-composition on control points. -/
theorem map_patch {F : Type*} [AddCommMonoid F] [Module ℝ F] (f : E →ₗ[ℝ] F) {m n : ℕ}
    (C : Fin (m + 1) → Fin (n + 1) → E) (ξ η : ℝ) :
    f (patch C ξ η) = patch (fun r s ↦ f (C r s)) ξ η := by
  simp only [patch_apply, map_sum, map_smul]

/-- Pointwise addition of control nets corresponds to pointwise addition of Bézier patches. -/
theorem patch_add {m n : ℕ} (C₁ C₂ : Fin (m + 1) → Fin (n + 1) → E) (ξ η : ℝ) :
    patch (C₁ + C₂) ξ η = patch C₁ ξ η + patch C₂ ξ η := by
  simp only [patch_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Scalar multiplication of a control net scales the bivariate Bézier patch pointwise. -/
theorem patch_smul {m n : ℕ} (a : ℝ) (C : Fin (m + 1) → Fin (n + 1) → E) (ξ η : ℝ) :
    patch (a • C) ξ η = a • patch C ξ η := by
  simp only [patch_apply, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_comm]

/-- Joint continuity of a bivariate Bézier patch in any topological real vector space. -/
theorem continuous_patch [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E) :
    Continuous (Function.uncurry (patch C)) := by
  change Continuous fun p : ℝ × ℝ ↦ patch C p.1 p.2
  simp_rw [patch_apply]
  refine continuous_finsetSum Finset.univ fun r _ ↦
    continuous_finsetSum Finset.univ fun s _ ↦ Continuous.smul ?_ continuous_const
  exact ((bernsteinPolynomial ℝ m r.val).continuous.comp continuous_fst).mul
    ((bernsteinPolynomial ℝ n s.val).continuous.comp continuous_snd)

end Patch

section BivariateBlossom

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Bivariate tensor-product blossom $\mathcal{B}_C(u; v) = \sum_{S,T} \omega_S(u) \omega_T(v)
C_{|S|,|T|}$. -/
noncomputable def bivariateBlossom {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E)
    (u : Fin m → ℝ) (v : Fin n → ℝ) : E :=
  ∑ S : Finset (Fin m), ∑ T : Finset (Fin n),
    (polarWeight S u * polarWeight T v) •
      C ⟨S.card, Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m))⟩
        ⟨T.card, Nat.lt_succ_of_le ((Finset.card_le_univ T).trans_eq (Fintype.card_fin n))⟩

/-- Definitional unfolding of `PaperLib.Bezier.bivariateBlossom`. -/
theorem bivariateBlossom_def {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E) :
    bivariateBlossom C = fun u v ↦ ∑ S : Finset (Fin m), ∑ T : Finset (Fin n),
      (polarWeight S u * polarWeight T v) •
        C ⟨S.card, Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m))⟩
          ⟨T.card, Nat.lt_succ_of_le ((Finset.card_le_univ T).trans_eq (Fintype.card_fin n))⟩ := by
  rfl

@[simp, grind =]
theorem bivariateBlossom_apply {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    bivariateBlossom C u v = ∑ S : Finset (Fin m), ∑ T : Finset (Fin n),
      (polarWeight S u * polarWeight T v) •
        C ⟨S.card, Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m))⟩
          ⟨T.card, Nat.lt_succ_of_le ((Finset.card_le_univ T).trans_eq (Fintype.card_fin n))⟩ := by
  rfl

/-- Linear maps commute with `PaperLib.Bezier.bivariateBlossom` via post-composition on control
points. -/
theorem map_bivariateBlossom {F : Type*} [AddCommMonoid F] [Module ℝ F] (f : E →ₗ[ℝ] F)
    {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    f (bivariateBlossom C u v) = bivariateBlossom (fun r s ↦ f (C r s)) u v := by
  simp only [bivariateBlossom_apply, map_sum, map_smul]

private lemma continuous_polarWeight {m : ℕ} (S : Finset (Fin m)) :
    Continuous (polarWeight S) := by
  rw [polarWeight_def]
  refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · simp only [polarPhi_apply, hi, ↓reduceIte]
    exact continuous_apply i
  · simp only [polarPhi_apply, hi, ↓reduceIte]
    exact continuous_const.sub (continuous_apply i)

/-- Joint continuity of the bivariate tensor-product blossom in any topological real vector
space. -/
theorem continuous_bivariateBlossom [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E) :
    Continuous (Function.uncurry (bivariateBlossom C)) := by
  change Continuous fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ bivariateBlossom C p.1 p.2
  simp_rw [bivariateBlossom_apply]
  refine continuous_finsetSum Finset.univ fun S _ ↦
    continuous_finsetSum Finset.univ fun T _ ↦ Continuous.smul ?_ continuous_const
  exact ((continuous_polarWeight S).comp continuous_fst).mul
    ((continuous_polarWeight T).comp continuous_snd)

end BivariateBlossom

section RestrictBox

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Affine box restriction
$C^{[a,b]\times[c,d]}_{r,s} =
\mathcal{B}_C(\mathbf{u}^{[a,b]}_{m,r};\, \mathbf{u}^{[c,d]}_{n,s})$. -/
noncomputable def restrictBox {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E)
    (a b c d : ℝ) (r : Fin (m + 1)) (s : Fin (n + 1)) : E :=
  bivariateBlossom C (endpointPolarArg m r a b) (endpointPolarArg n s c d)

/-- Definitional unfolding of `PaperLib.Bezier.restrictBox`. -/
theorem restrictBox_def {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E) (a b c d : ℝ) :
    restrictBox C a b c d = fun r s ↦
      bivariateBlossom C (endpointPolarArg m r a b) (endpointPolarArg n s c d) := by
  rfl

@[simp, grind =]
theorem restrictBox_apply {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E) (a b c d : ℝ)
    (r : Fin (m + 1)) (s : Fin (n + 1)) :
    restrictBox C a b c d r s =
      bivariateBlossom C (endpointPolarArg m r a b) (endpointPolarArg n s c d) := by
  rfl

/-- Linear maps commute with `PaperLib.Bezier.restrictBox`. -/
theorem map_restrictBox {F : Type*} [AddCommMonoid F] [Module ℝ F] (f : E →ₗ[ℝ] F)
    {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E) (a b c d : ℝ)
    (r : Fin (m + 1)) (s : Fin (n + 1)) :
    f (restrictBox C a b c d r s) = restrictBox (fun i j ↦ f (C i j)) a b c d r s := by
  rw [restrictBox_apply, restrictBox_apply, map_bivariateBlossom]

end RestrictBox

section BivariateBlossomProperties

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Row-factored representation of the bivariate polarForm:
$\mathcal{B}_C(u; v) = \mathcal{B}_{r \mapsto \mathcal{B}_{C_{r,\bullet}}(v)}(u)$. -/
theorem bivariateBlossom_eq_polarForm_row {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    bivariateBlossom C u v = polarForm (fun r ↦ polarForm (C r) v) u := by
  rw [bivariateBlossom_apply, polarForm_apply]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [polarForm_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [smul_smul]

/-- Column-factored representation of the bivariate polarForm:
$\mathcal{B}_C(u; v) = \mathcal{B}_{s \mapsto \mathcal{B}_{C_{\bullet,s}}(u)}(v)$. -/
theorem bivariateBlossom_eq_polarForm_col {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    bivariateBlossom C u v = polarForm (fun s ↦ polarForm (fun r ↦ C r s) u) v := by
  rw [bivariateBlossom_apply, Finset.sum_comm, polarForm_apply]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [polarForm_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [smul_smul, mul_comm]

/-- Symmetry of the bivariate polarForm in the first polar argument $u$. -/
theorem bivariateBlossom_comp_perm_fst {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E)
    (σ : Equiv.Perm (Fin m)) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    bivariateBlossom C (u ∘ σ) v = bivariateBlossom C u v := by
  rw [bivariateBlossom_eq_polarForm_row, bivariateBlossom_eq_polarForm_row, polarForm_comp_perm]

/-- Symmetry of the bivariate polarForm in the second polar argument $v$. -/
theorem bivariateBlossom_comp_perm_snd {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E)
    (u : Fin m → ℝ) (τ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    bivariateBlossom C u (v ∘ τ) = bivariateBlossom C u v := by
  rw [bivariateBlossom_eq_polarForm_col, bivariateBlossom_eq_polarForm_col, polarForm_comp_perm]

/-- Multi-affinity of the bivariate polarForm in each coordinate of the first polar argument. -/
theorem bivariateBlossom_update_affine_fst {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E)
    (u : Fin m → ℝ) (v : Fin n → ℝ) (i₀ : Fin m) (lam x y : ℝ) :
    bivariateBlossom C (Function.update u i₀ ((1 - lam) * x + lam * y)) v =
      (1 - lam) • bivariateBlossom C (Function.update u i₀ x) v +
        lam • bivariateBlossom C (Function.update u i₀ y) v := by
  simp only [bivariateBlossom_eq_polarForm_row, polarForm_update_affine]

/-- Multi-affinity of the bivariate polarForm in each coordinate of the second polar argument. -/
theorem bivariateBlossom_update_affine_snd {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E)
    (u : Fin m → ℝ) (v : Fin n → ℝ) (j₀ : Fin n) (lam x y : ℝ) :
    bivariateBlossom C u (Function.update v j₀ ((1 - lam) * x + lam * y)) =
      (1 - lam) • bivariateBlossom C u (Function.update v j₀ x) +
        lam • bivariateBlossom C u (Function.update v j₀ y) := by
  simp only [bivariateBlossom_eq_polarForm_col, polarForm_update_affine]

/-- Diagonal recovery $\mathcal{B}_C(\xi, \dots, \xi;\, \eta, \dots, \eta) = \mathcal{S}_C(\xi,
\eta)$. -/
theorem bivariateBlossom_const_diag {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E) (ξ η : ℝ) :
    bivariateBlossom C (fun _ : Fin m ↦ ξ) (fun _ : Fin n ↦ η) = patch C ξ η := by
  rw [bivariateBlossom_eq_polarForm_row, patch_eq_curve_curve]
  simp_rw [polarForm_const_diag]

/-- Corner interpolation at $(0, 0)$: $\mathcal{S}_C(0, 0) = C_{0,0}$. -/
theorem patch_zero_zero {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E) :
    patch C 0 0 = C 0 0 := by
  rw [patch_eq_curve_curve, curve_zero, curve_zero]

/-- Corner interpolation at $(1, 0)$: $\mathcal{S}_C(1, 0) = C_{m,0}$. -/
theorem patch_one_zero {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E) :
    patch C 1 0 = C (Fin.last m) 0 := by
  rw [patch_eq_curve_curve, curve_one, curve_zero]

/-- Corner interpolation at $(0, 1)$: $\mathcal{S}_C(0, 1) = C_{0,n}$. -/
theorem patch_zero_one {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E) :
    patch C 0 1 = C 0 (Fin.last n) := by
  rw [patch_eq_curve_curve, curve_zero, curve_one]

/-- Corner interpolation at $(1, 1)$: $\mathcal{S}_C(1, 1) = C_{m,n}$. -/
theorem patch_one_one {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E) :
    patch C 1 1 = C (Fin.last m) (Fin.last n) := by
  rw [patch_eq_curve_curve, curve_one, curve_one]

/-- Box restriction expressed via univariate interval restriction along rows followed by columns. -/
theorem restrictBox_eq_restrictInterval {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E)
    (a b c d : ℝ) :
    restrictBox C a b c d = restrictInterval (fun r ↦ restrictInterval (C r) c d) a b := by
  ext r s
  rw [restrictBox_apply, bivariateBlossom_eq_polarForm_row]
  have hrow : (fun i ↦ polarForm (C i) (endpointPolarArg n s c d)) =
      fun i ↦ restrictInterval (C i) c d s := by
    ext i
    rw [restrictInterval_apply]
  rw [hrow, ← restrictInterval_apply]
  let ev : (Fin (n + 1) → E) →ₗ[ℝ] E :=
    { toFun := fun g ↦ g s
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  symm
  exact map_restrictInterval ev (fun i ↦ restrictInterval (C i) c d) a b r

/-- Restricting a control net to $[0, 1]^2$ leaves it unchanged:
$C^{[0,1]\times[0,1]} = C$. -/
theorem restrictBox_zero_one {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E) :
    restrictBox C 0 1 0 1 = C := by
  rw [restrictBox_eq_restrictInterval]
  simp only [restrictInterval_zero_one]

/-- Convex-hull enclosure $\mathcal{B}_C(u; v) \in \mathrm{conv}\{C_{r,s}\}$ for
$(u, v) \in [0, 1]^m \times [0, 1]^n$. -/
theorem bivariateBlossom_mem_convexHull {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E)
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1) :
    bivariateBlossom C u v ∈ convexHull ℝ (Set.range (Function.uncurry C)) := by
  rw [bivariateBlossom_eq_polarForm_row]
  have hrow : Set.range (fun r ↦ polarForm (C r) v) ⊆
      convexHull ℝ (Set.range (Function.uncurry C)) := by
    rintro _ ⟨r, rfl⟩
    have hr : polarForm (C r) v ∈ convexHull ℝ (Set.range (C r)) :=
      polarForm_mem_convexHull (C r) hv
    refine convexHull_mono ?_ hr
    rintro _ ⟨s, rfl⟩
    exact ⟨(r, s), rfl⟩
  exact (convexHull_min hrow (convex_convexHull ℝ _))
    (polarForm_mem_convexHull (fun r ↦ polarForm (C r) v) hu)

/-- Box reparametrization:
$\mathcal{S}_{C^{[a,b]\times[c,d]}}(\xi, \eta) =
\mathcal{S}_C((1 - \xi)a + \xi b,\, (1 - \eta)c + \eta d)$. -/
theorem patch_restrictBox {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E)
    (a b c d ξ η : ℝ) :
    patch (restrictBox C a b c d) ξ η =
      patch C ((1 - ξ) * a + ξ * b) ((1 - η) * c + η * d) := by
  let ev : (Fin (n + 1) → E) →ₗ[ℝ] E :=
    { toFun := fun g ↦ curve g η
      map_add' := fun g₁ g₂ ↦ curve_add g₁ g₂ η
      map_smul' := fun s g ↦ curve_smul s g η }
  have hev (D : Fin (m + 1) → Fin (n + 1) → E) (τ : ℝ) :
      patch D τ η = ev (curve D τ) := by
    rw [patch_eq_curve_curve, map_curve]
    rfl
  rw [hev (restrictBox C a b c d) ξ, restrictBox_eq_restrictInterval, curve_restrictInterval]
  have hcomp : ev (curve (fun r ↦ restrictInterval (C r) c d) ((1 - ξ) * a + ξ * b)) =
      curve (fun r ↦ curve (C r) ((1 - η) * c + η * d)) ((1 - ξ) * a + ξ * b) := by
    rw [map_curve]
    refine congrArg (fun g ↦ curve g ((1 - ξ) * a + ξ * b)) ?_
    ext r
    exact curve_restrictInterval (C r) c d η
  rw [hcomp, ← patch_eq_curve_curve]

/-- Functoriality of affine box restriction:
$(C^{[a,b]\times[c,d]})^{[\alpha_1,\beta_1]\times[\alpha_2,\beta_2]} =
C^{[(1-\alpha_1)a+\alpha_1 b,\, (1-\beta_1)a+\beta_1 b] \times
  [(1-\alpha_2)c+\alpha_2 d,\, (1-\beta_2)c+\beta_2 d]}$. -/
theorem restrictBox_restrictBox {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E)
    (a b c d α₁ β₁ α₂ β₂ : ℝ) :
    restrictBox (restrictBox C a b c d) α₁ β₁ α₂ β₂ =
      restrictBox C ((1 - α₁) * a + α₁ * b) ((1 - β₁) * a + β₁ * b)
        ((1 - α₂) * c + α₂ * d) ((1 - β₂) * c + β₂ * d) := by
  let L₂ : (Fin (n + 1) → E) →ₗ[ℝ] (Fin (n + 1) → E) := restrictIntervalLinearMap α₂ β₂
  have hL₂ (g : Fin (n + 1) → E) : restrictInterval g α₂ β₂ = L₂ g :=
    (restrictIntervalLinearMap_apply α₂ β₂ g).symm
  rw [restrictBox_eq_restrictInterval, restrictBox_eq_restrictInterval C a b c d,
    restrictBox_eq_restrictInterval C]
  funext r
  have hfun : (fun i ↦ restrictInterval
      (restrictInterval (fun k ↦ restrictInterval (C k) c d) a b i) α₂ β₂) =
      L₂ ∘ restrictInterval (fun k ↦ restrictInterval (C k) c d) a b := by
    funext i
    exact hL₂ _
  rw [hfun, ← map_restrictInterval L₂ (restrictInterval (fun k ↦ restrictInterval (C k) c d) a b)
    α₁ β₁ r, restrictInterval_restrictInterval, map_restrictInterval]
  refine congrFun (congrArg (fun g ↦ restrictInterval g _ _) ?_) r
  funext i
  rw [Function.comp_apply, ← hL₂, restrictInterval_restrictInterval]

end BivariateBlossomProperties

section ScalarBounds

/-- Lower bound $\min_{r,s} C_{r,s} \le \mathcal{B}_C(u; v)$ for scalar control nets when
$(u, v) \in [0, 1]^m \times [0, 1]^n$. -/
theorem min_le_bivariateBlossom {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → ℝ)
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1) :
    Finset.univ.inf' Finset.univ_nonempty (Function.uncurry C) ≤ bivariateBlossom C u v := by
  rw [bivariateBlossom_eq_polarForm_row]
  refine le_trans ?_ (min_le_polarForm (fun r ↦ polarForm (C r) v) hu)
  refine Finset.le_inf' Finset.univ_nonempty _ fun r _ ↦ ?_
  refine le_trans ?_ (min_le_polarForm (C r) hv)
  refine Finset.le_inf' Finset.univ_nonempty _ fun s _ ↦ ?_
  exact Finset.inf'_le (Function.uncurry C) (Finset.mem_univ (r, s))

/-- Upper bound $\mathcal{B}_C(u; v) \le \max_{r,s} C_{r,s}$ for scalar control nets when
$(u, v) \in [0, 1]^m \times [0, 1]^n$. -/
theorem bivariateBlossom_le_max {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → ℝ)
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1) :
    bivariateBlossom C u v ≤ Finset.univ.sup' Finset.univ_nonempty (Function.uncurry C) := by
  rw [bivariateBlossom_eq_polarForm_row]
  refine le_trans (polarForm_le_max (fun r ↦ polarForm (C r) v) hu) ?_
  refine Finset.sup'_le Finset.univ_nonempty _ fun r _ ↦ ?_
  refine le_trans (polarForm_le_max (C r) hv) ?_
  refine Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
  exact Finset.le_sup' (Function.uncurry C) (Finset.mem_univ (r, s))

private lemma bernsteinPolynomial_eval_nonneg {m : ℕ} (r : Fin (m + 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (bernsteinPolynomial ℝ m r.val).eval t := by
  rw [bernsteinPolynomial]
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  have h0 : 0 ≤ t := ht.1
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  positivity

private lemma bernsteinPolynomial_eval_pos {m : ℕ} (r : Fin (m + 1)) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (bernsteinPolynomial ℝ m r.val).eval t := by
  rw [bernsteinPolynomial]
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  have hchoose : 0 < Nat.choose m r.val := Nat.choose_pos (Nat.le_of_lt_succ r.isLt)
  have h0 : 0 < t := ht.1
  have h1 : 0 < 1 - t := sub_pos.mpr ht.2
  positivity

/-- Nonnegativity of a scalar bivariate Bézier patch on $[0, 1]^2$ whenever all control net
entries are nonnegative. -/
theorem patch_nonneg {m n : ℕ} {C : Fin (m + 1) → Fin (n + 1) → ℝ}
    (hC : ∀ r s, 0 ≤ C r s) {ξ η : ℝ} (hξ : ξ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) :
    0 ≤ patch C ξ η := by
  rw [patch_apply]
  refine Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ ?_
  rw [smul_eq_mul]
  exact mul_nonneg
    (mul_nonneg (bernsteinPolynomial_eval_nonneg r hξ) (bernsteinPolynomial_eval_nonneg s hη))
    (hC r s)

/-- Strict interior positivity of a scalar bivariate Bézier patch on $(0, 1)^2$ when all control
net entries are nonnegative and at least one entry is strictly positive. -/
theorem patch_pos {m n : ℕ} {C : Fin (m + 1) → Fin (n + 1) → ℝ}
    (hC : ∀ r s, 0 ≤ C r s) (hpos : ∃ r₀ s₀, 0 < C r₀ s₀)
    {ξ η : ℝ} (hξ : ξ ∈ Set.Ioo 0 1) (hη : η ∈ Set.Ioo 0 1) :
    0 < patch C ξ η := by
  obtain ⟨r₀, s₀, hC0⟩ := hpos
  rw [patch_apply]
  have hterm : ∀ r s, 0 ≤ ((bernsteinPolynomial ℝ m r.val).eval ξ *
      (bernsteinPolynomial ℝ n s.val).eval η) • C r s := fun r s ↦ by
    rw [smul_eq_mul]
    exact mul_nonneg
      (mul_nonneg (bernsteinPolynomial_eval_nonneg r (Set.Ioo_subset_Icc_self hξ))
        (bernsteinPolynomial_eval_nonneg s (Set.Ioo_subset_Icc_self hη)))
      (hC r s)
  have hsingle_row :
      ((bernsteinPolynomial ℝ m r₀.val).eval ξ * (bernsteinPolynomial ℝ n s₀.val).eval η) •
        C r₀ s₀ ≤
      ∑ s : Fin (n + 1), ((bernsteinPolynomial ℝ m r₀.val).eval ξ *
        (bernsteinPolynomial ℝ n s.val).eval η) • C r₀ s :=
    Finset.single_le_sum (fun s _ ↦ hterm r₀ s) (Finset.mem_univ s₀)
  have hsingle :
      ((bernsteinPolynomial ℝ m r₀.val).eval ξ * (bernsteinPolynomial ℝ n s₀.val).eval η) •
        C r₀ s₀ ≤
      ∑ r : Fin (m + 1), ∑ s : Fin (n + 1),
        ((bernsteinPolynomial ℝ m r.val).eval ξ * (bernsteinPolynomial ℝ n s.val).eval η) •
          C r s :=
    hsingle_row.trans
      (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ hterm r s)
        (Finset.mem_univ r₀))
  have hpos_term : 0 < ((bernsteinPolynomial ℝ m r₀.val).eval ξ *
      (bernsteinPolynomial ℝ n s₀.val).eval η) • C r₀ s₀ := by
    rw [smul_eq_mul]
    exact mul_pos (mul_pos (bernsteinPolynomial_eval_pos r₀ hξ)
      (bernsteinPolynomial_eval_pos s₀ hη)) hC0
  exact lt_of_lt_of_le hpos_term hsingle

/-- Two scalar bivariate Bézier patches agree on $[0, 1]^2$ if and only if their control nets
are equal. -/
theorem patch_eqOn_Icc_iff {m n : ℕ} {F₁ F₂ : Fin (m + 1) → Fin (n + 1) → ℝ} :
    Set.EqOn (Function.uncurry (patch F₁)) (Function.uncurry (patch F₂))
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ↔ F₁ = F₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; intro _ _; rfl⟩
  have hcol : ∀ (s : Fin (n + 1)) (ξ : ℝ), ξ ∈ Set.Icc (0 : ℝ) 1 →
      curve (fun r ↦ F₁ r s) ξ = curve (fun r ↦ F₂ r s) ξ := by
    intro s ξ hξ
    have hη : Set.EqOn (curve (fun j ↦ curve (fun r ↦ F₁ r j) ξ))
        (curve (fun j ↦ curve (fun r ↦ F₂ r j) ξ)) (Set.Icc 0 1) := by
      intro η hηmem
      rw [← patch_eq_curve_transpose, ← patch_eq_curve_transpose]
      exact h (Set.mk_mem_prod hξ hηmem)
    exact congrFun (curve_eqOn_Icc_iff.mp hη) s
  ext r s
  have hξ : Set.EqOn (curve (fun i ↦ F₁ i s)) (curve (fun i ↦ F₂ i s)) (Set.Icc 0 1) :=
    fun ξ hξmem ↦ hcol s ξ hξmem
  exact congrFun (curve_eqOn_Icc_iff.mp hξ) r

end ScalarBounds

end PaperLib.Bezier
