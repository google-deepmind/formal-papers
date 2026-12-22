module

public import PaperLib.InformationTheory.QuantumChannel.GaussianState
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Symplectic Quadratic-Form Infimum over Bosonic Gaussian States

This module establishes the variational infimum of Hermitian phase-space quadratic forms over the
set of finite-mode bosonic continuous-variable Gaussian quantum states, following Palma, Mari,
Giovannetti, and Holevo (2015), *J. Math. Phys.* 56, 052202, Lemma 3, and Serafini (2017),
*Quantum Continuous Variables*, CRC Press.

For every finite mode index type `μ` and complex phase-space vector
$\mathbf{w} \in \mathbb{C}^{\mu \times \mathrm{Fin}\, 2}$, the Robertson–Schrödinger uncertainty
relation $\Gamma_\rho + i\Omega_\mu \ge 0$ implies the lower bound
$\|\mathbf{w}^{\dagger}\Omega_\mu\mathbf{w}\| \le \mathrm{Re}(\mathbf{w}^{\dagger}\Gamma_\rho
\mathbf{w})$. By decomposing $\mathbb{R}^{\mu \times \mathrm{Fin}\, 2}$ either into an isotropic
two-dimensional subspace and its Euclidean orthogonal complement (when
$\mathbf{w}^{\dagger}\Omega_\mu\mathbf{w} = 0$, approached via arbitrarily high squeezing) or into
a two-dimensional symplectic subspace and its $\Omega_\mu$-orthogonal complement (when
$\mathbf{w}^{\dagger}\Omega_\mu\mathbf{w} \ne 0$, attained exactly), we prove that this lower
bound is the exact infimum over all Gaussian states on `μ`.

## Main declarations

* `QuantumInformation.two_mul_abs_dotProduct_sympForm_le`: symplectic Cauchy–Schwarz inequality
  $2 |\mathbf{u}^{\mathrm{T}}\Omega_\mu\mathbf{v}| \le \|\mathbf{u}\|^2 + \|\mathbf{v}\|^2$.
* `QuantumInformation.sympComplementProj`, `QuantumInformation.sympComplementProj_left`,
  `QuantumInformation.sympComplementProj_right`,
  `QuantumInformation.sympForm_mulVec_left_dotProduct_sympComplementProj`,
  `QuantumInformation.sympForm_mulVec_right_dotProduct_sympComplementProj`,
  `QuantumInformation.dotProduct_sympForm_mulVec_eq_add_sympComplementProj`,
  `QuantumInformation.sympComplementProj_props`:
  projection onto the $\Omega_\mu$-orthogonal complement of a non-degenerate two-dimensional
  symplectic subspace $\mathrm{span}\{\mathbf{x}, \mathbf{y}\}$ and its symplectic splitting law.
* `QuantumInformation.sympSplitMatrix`, `QuantumInformation.sympSplitMatrix_isSymm`,
  `QuantumInformation.sympSplitMatrix_quad`: symmetric covariance ansatz adapted to the
  symplectic subspace decomposition and its bilinear form identity.
* `QuantumInformation.GaussianState.le_quadForm`: Robertson–Schrödinger lower bound
  $\|\mathbf{w}^{\dagger}\Omega_\mu\mathbf{w}\| \le
  \mathrm{Re}(\mathbf{w}^{\dagger}\Gamma_\rho\mathbf{w})$.
* `QuantumInformation.GaussianState.exists_quadForm_lt_add`: $\varepsilon$-approximation of the
  symplectic lower bound by a bosonic Gaussian state on `μ`.
* `QuantumInformation.GaussianState.sInf_quadForm`: exact variational identity
  $\inf_{\rho \in \mathcal{GS}(\mu)} \mathrm{Re}(\mathbf{w}^{\dagger}\Gamma_\rho\mathbf{w}) =
  \|\mathbf{w}^{\dagger}\Omega_\mu\mathbf{w}\|$.

## References

* Ruifen Ma, Yanjing Sun, Xiaofei Qi, *Several kinds of Gaussian quantum channels related to
  Einstein-Podolsky-Rosen steering*, arXiv:2511.05003 (2025) (source licensed under CC BY 4.0).
-/

public section

open Matrix Complex
open scoped ComplexConjugate ComplexOrder Matrix

namespace QuantumInformation

section EuclideanDotHelpers

private lemma real_dotProduct_mulVec_comm {ι : Type*} [Fintype ι]
    (B : Matrix ι ι ℝ) (x y : ι → ℝ) : x ⬝ᵥ B *ᵥ y = y ⬝ᵥ Bᵀ *ᵥ x := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma real_dotProduct_self_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)

private lemma real_dotProduct_self_eq_zero_iff {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    u ⬝ᵥ u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; simp⟩
  have hle : u i * u i ≤ u ⬝ᵥ u :=
    Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ i)
  exact mul_self_eq_zero.mp (le_antisymm (h ▸ hle) (mul_self_nonneg (u i)))

private lemma real_dotProduct_self_pos {ι : Type*} [Fintype ι] {u : ι → ℝ} (hu : u ≠ 0) :
    0 < u ⬝ᵥ u := by
  by_contra hle
  push Not at hle
  exact hu ((real_dotProduct_self_eq_zero_iff u).mp
    (le_antisymm hle (real_dotProduct_self_nonneg u)))

private lemma sympForm_norm_mulVec {μ : Type*} [Fintype μ] [DecidableEq μ]
    (p : μ × Fin 2 → ℝ) : (sympForm μ *ᵥ p) ⬝ᵥ (sympForm μ *ᵥ p) = p ⬝ᵥ p := by
  rw [real_dotProduct_mulVec_comm, sympForm_transpose, Matrix.neg_mulVec, dotProduct_neg,
    Matrix.mulVec_mulVec, sympForm_mul_self, Matrix.neg_mulVec, Matrix.one_mulVec,
    dotProduct_neg, neg_neg]

/-- Symplectic Cauchy–Schwarz inequality on phase space:
$2 |\mathbf{u}^{\mathrm{T}}\Omega_\mu\mathbf{v}| \le \|\mathbf{u}\|^2 + \|\mathbf{v}\|^2$
for all $\mathbf{u}, \mathbf{v} \in \mathbb{R}^{\mu \times \mathrm{Fin}\, 2}$. -/
theorem two_mul_abs_dotProduct_sympForm_le {μ : Type*} [Fintype μ] [DecidableEq μ]
    (u v : μ × Fin 2 → ℝ) :
    2 * |u ⬝ᵥ sympForm μ *ᵥ v| ≤ u ⬝ᵥ u + v ⬝ᵥ v := by
  have hpos : ∀ t : ℝ, t = 1 ∨ t = -1 →
      0 ≤ (u - t • (sympForm μ *ᵥ v)) ⬝ᵥ (u - t • (sympForm μ *ᵥ v)) :=
    fun t _ ↦ real_dotProduct_self_nonneg _
  have hexp : ∀ t : ℝ, t = 1 ∨ t = -1 →
      (u - t • (sympForm μ *ᵥ v)) ⬝ᵥ (u - t • (sympForm μ *ᵥ v)) =
      u ⬝ᵥ u + v ⬝ᵥ v - 2 * t * (u ⬝ᵥ sympForm μ *ᵥ v) := by
    intro t ht
    have ht2 : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> ring
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [sympForm_norm_mulVec v, dotProduct_comm (sympForm μ *ᵥ v) u]
    calc u ⬝ᵥ u - t * (u ⬝ᵥ sympForm μ *ᵥ v) -
          t * (u ⬝ᵥ sympForm μ *ᵥ v - t * (v ⬝ᵥ v))
        = u ⬝ᵥ u + t ^ 2 * (v ⬝ᵥ v) - 2 * t * (u ⬝ᵥ sympForm μ *ᵥ v) := by ring
      _ = u ⬝ᵥ u + v ⬝ᵥ v - 2 * t * (u ⬝ᵥ sympForm μ *ᵥ v) := by rw [ht2, one_mul]
  rcases abs_choice (u ⬝ᵥ sympForm μ *ᵥ v) with ha | ha <;> rw [ha]
  · have h := hpos 1 (Or.inl rfl); rw [hexp 1 (Or.inl rfl)] at h; linarith
  · have h := hpos (-1) (Or.inr rfl); rw [hexp (-1) (Or.inr rfl)] at h; linarith

end EuclideanDotHelpers

section OrthogonalPlane

private noncomputable def twoVecOnb {ι : Type*} [Fintype ι] [DecidableEq (ι → ℝ)]
    (x y : ι → ℝ) : (ι → ℝ) × (ι → ℝ) :=
  let u1 := if x = 0 then y else x
  let e1 := if u1 = 0 then (0 : ι → ℝ) else (1 / Real.sqrt (u1 ⬝ᵥ u1)) • u1
  let u2 := y - (e1 ⬝ᵥ y) • e1
  let e2 := if u2 = 0 then (0 : ι → ℝ) else (1 / Real.sqrt (u2 ⬝ᵥ u2)) • u2
  (e1, e2)

private lemma unitize_props {ι : Type*} [Fintype ι] [DecidableEq (ι → ℝ)] (u : ι → ℝ) :
    let e : ι → ℝ := if u = 0 then 0 else (1 / Real.sqrt (u ⬝ᵥ u)) • u
    (e ⬝ᵥ e = 0 ∨ e ⬝ᵥ e = 1) ∧ (e ⬝ᵥ u) • e = u := by
  intro e
  by_cases h : u = 0
  · refine ⟨Or.inl ?_, ?_⟩ <;> simp [e, h]
  · have hpos : 0 < u ⬝ᵥ u := real_dotProduct_self_pos h
    have hsq : Real.sqrt (u ⬝ᵥ u) * Real.sqrt (u ⬝ᵥ u) = u ⬝ᵥ u :=
      Real.mul_self_sqrt (le_of_lt hpos)
    refine ⟨Or.inr ?_, ?_⟩
    · simp only [e, h, ↓reduceIte, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [← mul_assoc, one_div_mul_one_div, ← sq, Real.sq_sqrt (le_of_lt hpos),
        one_div_mul_cancel (ne_of_gt hpos)]
    · simp only [e, h, ↓reduceIte, smul_dotProduct, smul_eq_mul, smul_smul]
      have hs : 1 / Real.sqrt (u ⬝ᵥ u) * (u ⬝ᵥ u) * (1 / Real.sqrt (u ⬝ᵥ u)) = 1 := by
        calc 1 / Real.sqrt (u ⬝ᵥ u) * (u ⬝ᵥ u) * (1 / Real.sqrt (u ⬝ᵥ u))
            = (u ⬝ᵥ u) / (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (u ⬝ᵥ u)) := by ring
          _ = (u ⬝ᵥ u) / (u ⬝ᵥ u) := by rw [hsq]
          _ = 1 := div_self (ne_of_gt hpos)
      rw [hs, one_smul]

private lemma twoVecOnb_props {ι : Type*} [Fintype ι] [DecidableEq (ι → ℝ)] (x y : ι → ℝ) :
    ((twoVecOnb x y).1 ⬝ᵥ (twoVecOnb x y).1 = 0 ∨
      (twoVecOnb x y).1 ⬝ᵥ (twoVecOnb x y).1 = 1) ∧
    ((twoVecOnb x y).2 ⬝ᵥ (twoVecOnb x y).2 = 0 ∨
      (twoVecOnb x y).2 ⬝ᵥ (twoVecOnb x y).2 = 1) ∧
    (twoVecOnb x y).1 ⬝ᵥ (twoVecOnb x y).2 = 0 ∧
    ((twoVecOnb x y).1 ⬝ᵥ x) • (twoVecOnb x y).1 +
      ((twoVecOnb x y).2 ⬝ᵥ x) • (twoVecOnb x y).2 = x ∧
    ((twoVecOnb x y).1 ⬝ᵥ y) • (twoVecOnb x y).1 +
      ((twoVecOnb x y).2 ⬝ᵥ y) • (twoVecOnb x y).2 = y := by
  dsimp only [twoVecOnb]
  set u1 := if x = 0 then y else x
  set e1 : ι → ℝ := if u1 = 0 then 0 else (1 / Real.sqrt (u1 ⬝ᵥ u1)) • u1
  set u2 : ι → ℝ := y - (e1 ⬝ᵥ y) • e1
  set e2 : ι → ℝ := if u2 = 0 then 0 else (1 / Real.sqrt (u2 ⬝ᵥ u2)) • u2
  obtain ⟨he1_norm, he1_u1⟩ := unitize_props u1
  obtain ⟨he2_norm, he2_u2⟩ := unitize_props u2
  have hu2_orth : e1 ⬝ᵥ u2 = 0 := by
    simp only [u2, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rcases he1_norm with h1 | h1
    · simp [(real_dotProduct_self_eq_zero_iff e1).mp h1]
    · rw [h1, mul_one, sub_self]
  have he12 : e1 ⬝ᵥ e2 = 0 := by
    by_cases h2 : u2 = 0
    · simp [e2, h2]
    · simp only [e2, h2, ↓reduceIte, dotProduct_smul, smul_eq_mul, hu2_orth, mul_zero]
  have he2_e1 : e2 ⬝ᵥ e1 = 0 := by rw [dotProduct_comm, he12]
  have he1_proj : (e1 ⬝ᵥ e1) • e1 = e1 := by
    rcases he1_norm with h | h
    · simp [(real_dotProduct_self_eq_zero_iff e1).mp h]
    · rw [h, one_smul]
  have hy_eq : (e1 ⬝ᵥ y) • e1 + (e2 ⬝ᵥ y) • e2 = y := by
    have hy : y = (e1 ⬝ᵥ y) • e1 + u2 := by simp [u2]
    conv_lhs => rw [hy]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, he2_e1, hu2_orth,
      mul_zero, add_zero, zero_add]
    rw [← smul_smul, he1_proj, he2_u2]
    exact hy.symm
  have hx_eq : (e1 ⬝ᵥ x) • e1 + (e2 ⬝ᵥ x) • e2 = x := by
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hu1x : u1 = x := by simp [u1, hx0]
      rw [← hu1x, he1_u1]
      have he2_u1 : e2 ⬝ᵥ u1 = 0 := by
        by_cases hu10 : u1 = 0
        · simp [hu10]
        · have hsm : u1 = Real.sqrt (u1 ⬝ᵥ u1) • e1 := by
            simp only [e1, hu10, ↓reduceIte, smul_smul]
            rw [mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (real_dotProduct_self_pos hu10)),
              one_smul]
          rw [hsm, dotProduct_smul, he2_e1, smul_zero]
      rw [he2_u1, zero_smul, add_zero]
  exact ⟨he1_norm, he2_norm, he12, hx_eq, hy_eq⟩

end OrthogonalPlane

section SymplecticSplitting

/-- Linear operator projecting phase space $\mathbb{R}^{\mu \times \mathrm{Fin}\, 2}$ onto the
$\Omega_\mu$-orthogonal complement of $\mathrm{span}\{\mathbf{x}, \mathbf{y}\}$ whenever
$\mathbf{x}^{\mathrm{T}}\Omega_\mu\mathbf{y} \ne 0$:
$Q_{\mathbf{x},\mathbf{y}}(\mathbf{r}) = \mathbf{r} -
\frac{(\Omega_\mu \mathbf{y})^{\mathrm{T}}\mathbf{r}}{\mathbf{x}^{\mathrm{T}}\Omega_\mu\mathbf{y}}
\mathbf{x} +
\frac{(\Omega_\mu \mathbf{x})^{\mathrm{T}}\mathbf{r}}{\mathbf{x}^{\mathrm{T}}\Omega_\mu\mathbf{y}}
\mathbf{y}$. -/
noncomputable def sympComplementProj {μ : Type*} [Fintype μ] [DecidableEq μ]
    (x y : μ × Fin 2 → ℝ) : (μ × Fin 2 → ℝ) → (μ × Fin 2 → ℝ) :=
  fun r ↦ r - ((1 / (x ⬝ᵥ sympForm μ *ᵥ y)) * ((sympForm μ *ᵥ y) ⬝ᵥ r)) • x +
    ((1 / (x ⬝ᵥ sympForm μ *ᵥ y)) * ((sympForm μ *ᵥ x) ⬝ᵥ r)) • y

theorem sympComplementProj_def {μ : Type*} [Fintype μ] [DecidableEq μ]
    (x y r : μ × Fin 2 → ℝ) :
    sympComplementProj x y r =
      r - ((1 / (x ⬝ᵥ sympForm μ *ᵥ y)) * ((sympForm μ *ᵥ y) ⬝ᵥ r)) • x +
        ((1 / (x ⬝ᵥ sympForm μ *ᵥ y)) * ((sympForm μ *ᵥ x) ⬝ᵥ r)) • y := by
  rfl

@[simp]
theorem sympComplementProj_zero {μ : Type*} [Fintype μ] [DecidableEq μ]
    (x y : μ × Fin 2 → ℝ) :
    sympComplementProj x y 0 = 0 := by
  simp [sympComplementProj]

/-- When $\mathbf{x}^{\mathrm{T}}\Omega_\mu\mathbf{y} \ne 0$, the operator
`sympComplementProj x y` annihilates $\mathbf{x}$ and $\mathbf{y}$, maps every vector into the
Euclidean orthogonal complement of $\Omega_\mu\mathbf{x}$ and $\Omega_\mu\mathbf{y}$, and splits
the symplectic form $\mathbf{p}^{\mathrm{T}}\Omega_\mu\mathbf{s}$ across
$\mathrm{span}\{\mathbf{x}, \mathbf{y}\}$ and its symplectic complement. -/
theorem sympComplementProj_props {μ : Type*} [Fintype μ] [DecidableEq μ]
    {x y : μ × Fin 2 → ℝ} (ha : x ⬝ᵥ sympForm μ *ᵥ y ≠ 0) :
    sympComplementProj x y x = 0 ∧ sympComplementProj x y y = 0 ∧
    (∀ r, (sympForm μ *ᵥ x) ⬝ᵥ sympComplementProj x y r = 0) ∧
    (∀ r, (sympForm μ *ᵥ y) ⬝ᵥ sympComplementProj x y r = 0) ∧
    (∀ p s, p ⬝ᵥ sympForm μ *ᵥ s =
      (1 / (x ⬝ᵥ sympForm μ *ᵥ y)) *
        (((sympForm μ *ᵥ x) ⬝ᵥ p) * ((sympForm μ *ᵥ y) ⬝ᵥ s) -
          ((sympForm μ *ᵥ y) ⬝ᵥ p) * ((sympForm μ *ᵥ x) ⬝ᵥ s)) +
      sympComplementProj x y p ⬝ᵥ sympForm μ *ᵥ sympComplementProj x y s) := by
  set J := sympForm μ
  set a := x ⬝ᵥ J *ᵥ y
  set u := J *ᵥ x
  set v := J *ᵥ y
  set Q := sympComplementProj x y
  have hj_skew : Jᵀ = -J := sympForm_transpose μ
  have hux : u ⬝ᵥ x = 0 := by
    rw [dotProduct_comm]
    exact dotProduct_mulVec_skew_self hj_skew x
  have hvy : v ⬝ᵥ y = 0 := by
    rw [dotProduct_comm]
    exact dotProduct_mulVec_skew_self hj_skew y
  have hvx : v ⬝ᵥ x = a := dotProduct_comm v x
  have huy : u ⬝ᵥ y = -a := by
    change (J *ᵥ x) ⬝ᵥ y = -(x ⬝ᵥ J *ᵥ y)
    rw [dotProduct_comm, real_dotProduct_mulVec_comm, hj_skew, Matrix.neg_mulVec, dotProduct_neg]
  have hQx : Q x = 0 := by
    ext i
    simp only [Q, sympComplementProj, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    change x i - 1 / a * (v ⬝ᵥ x) * x i + 1 / a * (u ⬝ᵥ x) * y i = 0
    rw [hvx, hux]
    field_simp
    ring
  have hQy : Q y = 0 := by
    ext i
    simp only [Q, sympComplementProj, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    change y i - 1 / a * (v ⬝ᵥ y) * x i + 1 / a * (u ⬝ᵥ y) * y i = 0
    rw [hvy, huy]
    field_simp
    ring
  have huQ : ∀ r, u ⬝ᵥ Q r = 0 := by
    intro r
    have h1 : Q r = r - ((1 / a) * (v ⬝ᵥ r)) • x + ((1 / a) * (u ⬝ᵥ r)) • y := rfl
    rw [h1, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, hux, huy]
    field_simp
    ring
  have hvQ : ∀ r, v ⬝ᵥ Q r = 0 := by
    intro r
    have h1 : Q r = r - ((1 / a) * (v ⬝ᵥ r)) • x + ((1 / a) * (u ⬝ᵥ r)) • y := rfl
    rw [h1, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, hvx, hvy]
    field_simp
    ring
  have hpJs : ∀ p s, p ⬝ᵥ J *ᵥ s =
      (1 / a) * ((u ⬝ᵥ p) * (v ⬝ᵥ s) - (v ⬝ᵥ p) * (u ⬝ᵥ s)) + Q p ⬝ᵥ J *ᵥ Q s := by
    intro p s
    have hp : p = Q p + (((1 / a) * (v ⬝ᵥ p)) • x - ((1 / a) * (u ⬝ᵥ p)) • y) := by
      ext i; simp [Q, sympComplementProj]; ring
    have hs : s = Q s + (((1 / a) * (v ⬝ᵥ s)) • x - ((1 / a) * (u ⬝ᵥ s)) • y) := by
      ext i; simp [Q, sympComplementProj]; ring
    have hQπ : ∀ q r,
        Q q ⬝ᵥ J *ᵥ (((1 / a) * (v ⬝ᵥ r)) • x - ((1 / a) * (u ⬝ᵥ r)) • y) = 0 := by
      intro q r
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_sub,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have huq : Q q ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huQ q
      have hvq : Q q ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact hvQ q
      change (1 / a * (v ⬝ᵥ r)) * (Q q ⬝ᵥ u) - (1 / a * (u ⬝ᵥ r)) * (Q q ⬝ᵥ v) = 0
      rw [huq, hvq, mul_zero, mul_zero, sub_zero]
    have hπQ : ∀ q r,
        (((1 / a) * (v ⬝ᵥ q)) • x - ((1 / a) * (u ⬝ᵥ q)) • y) ⬝ᵥ J *ᵥ Q r = 0 := by
      intro q r
      have hur : Q r ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huQ r
      have hvr : Q r ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact hvQ r
      calc (((1 / a) * (v ⬝ᵥ q)) • x - ((1 / a) * (u ⬝ᵥ q)) • y) ⬝ᵥ J *ᵥ Q r
          = Q r ⬝ᵥ Jᵀ *ᵥ (((1 / a) * (v ⬝ᵥ q)) • x - ((1 / a) * (u ⬝ᵥ q)) • y) :=
            real_dotProduct_mulVec_comm J _ (Q r)
        _ = -((1 / a * (v ⬝ᵥ q)) * (Q r ⬝ᵥ u) - (1 / a * (u ⬝ᵥ q)) * (Q r ⬝ᵥ v)) := by
            rw [hj_skew, Matrix.neg_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
              Matrix.mulVec_smul, dotProduct_neg, dotProduct_sub, dotProduct_smul,
              dotProduct_smul, smul_eq_mul, smul_eq_mul]
        _ = 0 := by rw [hur, hvr, mul_zero, mul_zero, sub_zero, neg_zero]
    have hππ : (((1 / a) * (v ⬝ᵥ p)) • x - ((1 / a) * (u ⬝ᵥ p)) • y) ⬝ᵥ
        J *ᵥ (((1 / a) * (v ⬝ᵥ s)) • x - ((1 / a) * (u ⬝ᵥ s)) • y) =
        (1 / a) * ((u ⬝ᵥ p) * (v ⬝ᵥ s) - (v ⬝ᵥ p) * (u ⬝ᵥ s)) := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hxu : x ⬝ᵥ (J *ᵥ x) = 0 := by rw [dotProduct_comm]; exact hux
      have hyu : y ⬝ᵥ (J *ᵥ x) = -a := by rw [dotProduct_comm]; exact huy
      have hxv : x ⬝ᵥ (J *ᵥ y) = a := rfl
      have hyv : y ⬝ᵥ (J *ᵥ y) = 0 := by rw [dotProduct_comm]; exact hvy
      rw [hxu, hxv, hyu, hyv]
      field_simp
      ring
    conv_lhs => rw [hp, hs]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hQπ p s, hπQ p s,
      hππ, add_zero, zero_add, add_comm]
  exact ⟨hQx, hQy, huQ, hvQ, hpJs⟩

/-- Real symmetric matrix ansatz adapted to the symplectic subspace decomposition
$c_1 (\Omega_\mu\mathbf{x})(\Omega_\mu\mathbf{x})^{\mathrm{T}} +
c_2 (\Omega_\mu\mathbf{y})(\Omega_\mu\mathbf{y})^{\mathrm{T}} +
c_3 M_{Q_{\mathbf{x},\mathbf{y}}}^{\mathrm{T}} M_{Q_{\mathbf{x},\mathbf{y}}}$. -/
noncomputable def sympSplitMatrix {μ : Type*} [Fintype μ] [DecidableEq μ]
    (x y : μ × Fin 2 → ℝ) (c1 c2 c3 : ℝ) : Matrix (μ × Fin 2) (μ × Fin 2) ℝ :=
  let J := sympForm μ
  let a := x ⬝ᵥ J *ᵥ y
  let u := J *ᵥ x
  let v := J *ᵥ y
  let MQ : Matrix (μ × Fin 2) (μ × Fin 2) ℝ :=
    Matrix.of fun i j ↦ (if i = j then 1 else 0) - (1 / a) * (x i * v j - y i * u j)
  Matrix.of fun i j ↦ c1 * (u i * u j) + c2 * (v i * v j) + c3 * (MQᵀ * MQ) i j

theorem sympSplitMatrix_def {μ : Type*} [Fintype μ] [DecidableEq μ]
    (x y : μ × Fin 2 → ℝ) (c1 c2 c3 : ℝ) :
    sympSplitMatrix x y c1 c2 c3 =
      let J := sympForm μ
      let a := x ⬝ᵥ J *ᵥ y
      let u := J *ᵥ x
      let v := J *ᵥ y
      let MQ : Matrix (μ × Fin 2) (μ × Fin 2) ℝ :=
        Matrix.of fun i j ↦ (if i = j then 1 else 0) - (1 / a) * (x i * v j - y i * u j)
      Matrix.of fun i j ↦ c1 * (u i * u j) + c2 * (v i * v j) + c3 * (MQᵀ * MQ) i j := by
  rfl

/-- `sympSplitMatrix x y c1 c2 c3` is symmetric for all parameters. -/
theorem sympSplitMatrix_isSymm {μ : Type*} [Fintype μ] [DecidableEq μ]
    (x y : μ × Fin 2 → ℝ) (c1 c2 c3 : ℝ) :
    (sympSplitMatrix x y c1 c2 c3).IsSymm := by
  ext i j
  simp only [sympSplitMatrix, Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply]
  congr 1
  · ring
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Bilinear form identity for `sympSplitMatrix x y c1 c2 c3` in terms of projections onto
$\Omega_\mu\mathbf{x}$, $\Omega_\mu\mathbf{y}$, and `sympComplementProj x y`. -/
theorem sympSplitMatrix_quad {μ : Type*} [Fintype μ] [DecidableEq μ]
    (x y : μ × Fin 2 → ℝ) (c1 c2 c3 : ℝ) (r s : μ × Fin 2 → ℝ) :
    r ⬝ᵥ sympSplitMatrix x y c1 c2 c3 *ᵥ s =
      c1 * ((sympForm μ *ᵥ x) ⬝ᵥ r) * ((sympForm μ *ᵥ x) ⬝ᵥ s) +
      c2 * ((sympForm μ *ᵥ y) ⬝ᵥ r) * ((sympForm μ *ᵥ y) ⬝ᵥ s) +
      c3 * (sympComplementProj x y r ⬝ᵥ sympComplementProj x y s) := by
  set J := sympForm μ
  set a := x ⬝ᵥ J *ᵥ y
  set u := J *ᵥ x
  set v := J *ᵥ y
  set Q := sympComplementProj x y
  let MQ : Matrix (μ × Fin 2) (μ × Fin 2) ℝ :=
    Matrix.of fun i j ↦ (if i = j then 1 else 0) - (1 / a) * (x i * v j - y i * u j)
  have hMQ : ∀ q, MQ *ᵥ q = Q q := by
    intro q
    ext i
    simp only [MQ, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h1 : (∑ j : μ × Fin 2, 1 / a * (x i * v j - y i * u j) * q j) =
        1 / a * (v ⬝ᵥ q) * x i - 1 / a * (u ⬝ᵥ q) * y i := by
      simp only [dotProduct]
      have hs1 : (∑ j : μ × Fin 2, 1 / a * (x i * v j - y i * u j) * q j) =
          ∑ j : μ × Fin 2, (1 / a * x i * (v j * q j) - 1 / a * y i * (u j * q j)) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hs1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [h1]
    change q i - (1 / a * (v ⬝ᵥ q) * x i - 1 / a * (u ⬝ᵥ q) * y i) =
      q i - (1 / a * (v ⬝ᵥ q)) * x i + (1 / a * (u ⬝ᵥ q)) * y i
    ring
  have hMQ_quad : r ⬝ᵥ (MQᵀ * MQ) *ᵥ s = Q r ⬝ᵥ Q s := by
    rw [← Matrix.mulVec_mulVec, real_dotProduct_mulVec_comm, Matrix.transpose_transpose,
      hMQ r, hMQ s, dotProduct_comm]
  have hmul : sympSplitMatrix x y c1 c2 c3 *ᵥ s =
      (c1 * (u ⬝ᵥ s)) • u + (c2 * (v ⬝ᵥ s)) • v + c3 • ((MQᵀ * MQ) *ᵥ s) := by
    ext i
    change (∑ j : μ × Fin 2,
        (c1 * (u i * u j) + c2 * (v i * v j) + c3 * (MQᵀ * MQ) i j) * s j) =
      c1 * (u ⬝ᵥ s) * u i + c2 * (v ⬝ᵥ s) * v i + c3 * ((MQᵀ * MQ) *ᵥ s) i
    have hs1 : (∑ j : μ × Fin 2,
        (c1 * (u i * u j) + c2 * (v i * v j) + c3 * (MQᵀ * MQ) i j) * s j) =
        ∑ j : μ × Fin 2, (c1 * u i * (u j * s j) + c2 * v i * (v j * s j) +
          c3 * ((MQᵀ * MQ) i j * s j)) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hs1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [dotProduct, Matrix.mulVec]
    ring
  rw [hmul, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hMQ_quad,
    dotProduct_comm r u, dotProduct_comm r v]
  change c1 * (u ⬝ᵥ s) * (u ⬝ᵥ r) + c2 * (v ⬝ᵥ s) * (v ⬝ᵥ r) + c3 * (Q r ⬝ᵥ Q s) =
    c1 * (u ⬝ᵥ r) * (u ⬝ᵥ s) + c2 * (v ⬝ᵥ r) * (v ⬝ᵥ s) + c3 * (Q r ⬝ᵥ Q s)
  ring

end SymplecticSplitting

section SymplecticInfimum

private lemma norm_dotProduct_sympForm_complex {μ : Type*} [Fintype μ] [DecidableEq μ]
    (z : μ × Fin 2 → ℂ) :
    ‖star z ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ z‖ =
      2 * |(fun i ↦ (z i).re) ⬝ᵥ sympForm μ *ᵥ (fun i ↦ (z i).im)| := by
  rw [dotProduct_mulVec_skew_complex (sympForm_transpose μ) z, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]

private lemma rescaled_sympForm_le {μ : Type*} [Fintype μ] [DecidableEq μ] {δ : ℝ} (hδ : 0 < δ)
    (u v : μ × Fin 2 → ℝ) :
    2 * |u ⬝ᵥ sympForm μ *ᵥ v| ≤ δ * (u ⬝ᵥ u) + (1 / δ) * (v ⬝ᵥ v) := by
  have hpos : ∀ t : ℝ, t = 1 ∨ t = -1 →
      0 ≤ (Real.sqrt δ • u - (t / Real.sqrt δ) • (sympForm μ *ᵥ v)) ⬝ᵥ
        (Real.sqrt δ • u - (t / Real.sqrt δ) • (sympForm μ *ᵥ v)) :=
    fun t _ ↦ real_dotProduct_self_nonneg _
  have hexp : ∀ t : ℝ, t = 1 ∨ t = -1 →
      (Real.sqrt δ • u - (t / Real.sqrt δ) • (sympForm μ *ᵥ v)) ⬝ᵥ
        (Real.sqrt δ • u - (t / Real.sqrt δ) • (sympForm μ *ᵥ v)) =
      δ * (u ⬝ᵥ u) + (1 / δ) * (v ⬝ᵥ v) - 2 * t * (u ⬝ᵥ sympForm μ *ᵥ v) := by
    intro t ht
    have hsqd : Real.sqrt δ ≠ 0 := Real.sqrt_ne_zero'.mpr hδ
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [sympForm_norm_mulVec v, dotProduct_comm (sympForm μ *ᵥ v) u]
    field_simp
    rw [Real.sq_sqrt (le_of_lt hδ)]
    rcases ht with rfl | rfl <;> ring
  rcases abs_choice (u ⬝ᵥ sympForm μ *ᵥ v) with ha | ha <;> rw [ha]
  · have h := hpos 1 (Or.inl rfl); rw [hexp 1 (Or.inl rfl)] at h; linarith
  · have h := hpos (-1) (Or.inr rfl); rw [hexp (-1) (Or.inr rfl)] at h; linarith

/-- For every bosonic Gaussian state `ρ` on mode set `μ` and complex phase-space vector `w`,
the Robertson–Schrödinger uncertainty relation bounds the covariance quadratic form from below by
`‖star w ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ w‖`. -/
theorem GaussianState.le_quadForm {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ : GaussianState μ) (w : μ × Fin 2 → ℂ) :
    ‖star w ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ w‖ ≤
      (star w ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ w).re :=
  (posSemidef_ofReal_add_I_smul_iff ρ.isSymm (sympForm_transpose μ)).mp ρ.uncertainty w

/-- For every finite mode set `μ`, complex phase-space vector `w`, and `ε > 0`, there exists a
bosonic Gaussian state `ρ` on `μ` whose covariance quadratic form comes within `ε` of
`‖star w ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ w‖`. -/
theorem GaussianState.exists_quadForm_lt_add (μ : Type*) [Fintype μ] [DecidableEq μ]
    (w : μ × Fin 2 → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : GaussianState μ,
      (star w ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ w).re <
        ‖star w ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ w‖ + ε := by
  classical
  rw [norm_dotProduct_sympForm_complex w]
  set x : μ × Fin 2 → ℝ := fun i ↦ (w i).re
  set y : μ × Fin 2 → ℝ := fun i ↦ (w i).im
  set J : Matrix (μ × Fin 2) (μ × Fin 2) ℝ := sympForm μ
  set a : ℝ := x ⬝ᵥ J *ᵥ y
  have hj_skew : Jᵀ = -J := sympForm_transpose μ
  by_cases ha0 : a = 0
  · obtain ⟨he1_n, he2_n, he12, hx_eq, hy_eq⟩ := twoVecOnb_props x y
    set e1 := (twoVecOnb x y).1
    set e2 := (twoVecOnb x y).2
    have he21 : e2 ⬝ᵥ e1 = 0 := by rw [dotProduct_comm, he12]
    set δ : ℝ := ε / (2 * (x ⬝ᵥ x + y ⬝ᵥ y + 1))
    have hδ_pos : 0 < δ := by
      have hx_nn : 0 ≤ x ⬝ᵥ x := real_dotProduct_self_nonneg x
      have hy_nn : 0 ≤ y ⬝ᵥ y := real_dotProduct_self_nonneg y
      positivity
    set c2 : ℝ := 1 / δ + 1
    let Γ : Matrix (μ × Fin 2) (μ × Fin 2) ℝ :=
      Matrix.of fun i j ↦
        δ * (e1 i * e1 j + e2 i * e2 j) +
        c2 * ((if i = j then 1 else 0) - e1 i * e1 j - e2 i * e2 j)
    have hΓ_symm : Γ.IsSymm := by
      ext i j; simp only [Γ, Matrix.transpose_apply, Matrix.of_apply, eq_comm]; ring
    let P : (μ × Fin 2 → ℝ) → (μ × Fin 2 → ℝ) := fun r ↦
      (e1 ⬝ᵥ r) • e1 + (e2 ⬝ᵥ r) • e2
    let Q : (μ × Fin 2 → ℝ) → (μ × Fin 2 → ℝ) := fun r ↦ r - P r
    have hP_dot : ∀ r, P r ⬝ᵥ P r = (e1 ⬝ᵥ r) * (e1 ⬝ᵥ r) + (e2 ⬝ᵥ r) * (e2 ⬝ᵥ r) ∧
        ∀ s, P r ⬝ᵥ Q s = 0 := by
      intro r
      refine ⟨?_, fun s ↦ ?_⟩
      · simp only [P, add_dotProduct, dotProduct_add, smul_dotProduct, smul_eq_mul]
        rcases he1_n with h1 | h1 <;> rcases he2_n with h2 | h2
        · simp [(real_dotProduct_self_eq_zero_iff e1).mp h1,
            (real_dotProduct_self_eq_zero_iff e2).mp h2]
        · simp [(real_dotProduct_self_eq_zero_iff e1).mp h1, h2]
        · simp [h1, (real_dotProduct_self_eq_zero_iff e2).mp h2]
        · simp [h1, h2, he12, he21]
      · simp only [P, Q, dotProduct_sub, add_dotProduct, smul_dotProduct, smul_eq_mul]
        rcases he1_n with h1 | h1 <;> rcases he2_n with h2 | h2
        · simp [(real_dotProduct_self_eq_zero_iff e1).mp h1,
            (real_dotProduct_self_eq_zero_iff e2).mp h2]
        · simp [(real_dotProduct_self_eq_zero_iff e1).mp h1, h2]
        · simp [h1, (real_dotProduct_self_eq_zero_iff e2).mp h2]
        · simp [h1, h2, he12, he21]
    have hQQ : ∀ r s, Q r ⬝ᵥ Q s =
        r ⬝ᵥ s - (e1 ⬝ᵥ r) * (e1 ⬝ᵥ s) - (e2 ⬝ᵥ r) * (e2 ⬝ᵥ s) := by
      intro r s
      have h1 : Q r = r - P r := rfl
      rw [h1, sub_dotProduct, (hP_dot r).2 s, sub_zero]
      simp only [P, Q, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm r e1, dotProduct_comm r e2]
      ring
    have hΓ_quad : ∀ r s, r ⬝ᵥ Γ *ᵥ s =
        δ * ((e1 ⬝ᵥ r) * (e1 ⬝ᵥ s) + (e2 ⬝ᵥ r) * (e2 ⬝ᵥ s)) + c2 * (Q r ⬝ᵥ Q s) := by
      intro r s
      rw [hQQ r s]
      have hmul : Γ *ᵥ s = δ • ((e1 ⬝ᵥ s) • e1 + (e2 ⬝ᵥ s) • e2) +
          c2 • (s - (e1 ⬝ᵥ s) • e1 - (e2 ⬝ᵥ s) • e2) := by
        ext i
        simp only [Γ, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        have hs1 : (∑ j : μ × Fin 2,
            (δ * (e1 i * e1 j + e2 i * e2 j) +
              c2 * ((if i = j then 1 else 0) - e1 i * e1 j - e2 i * e2 j)) * s j) =
            ∑ j : μ × Fin 2, (δ * e1 i * (e1 j * s j) + δ * e2 i * (e2 j * s j) +
              c2 * (if i = j then s j else 0) -
              c2 * e1 i * (e1 j * s j) - c2 * e2 i * (e2 j * s j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j <;> simp [hij] <;> ring
        rw [hs1]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ring
      rw [hmul]
      simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm r e1, dotProduct_comm r e2]
      ring
    have hP_iso : ∀ r s, P r ⬝ᵥ J *ᵥ P s = 0 := by
      intro r s
      have he1_span : ∃ α1 β1 : ℝ, e1 = α1 • x + β1 • y := by
        by_cases hu1 : (if x = 0 then y else x) = 0
        · refine ⟨0, 0, ?_⟩
          have he10 : e1 = 0 := by simp [e1, twoVecOnb, hu1]
          simp [he10]
        · by_cases hx0 : x = 0
          · simp only [hx0, ↓reduceIte] at hu1
            exact ⟨0, 1 / Real.sqrt (y ⬝ᵥ y), by simp [e1, twoVecOnb, hx0, hu1]⟩
          · exact ⟨1 / Real.sqrt (x ⬝ᵥ x), 0, by simp [e1, twoVecOnb, hx0]⟩
      have he2_span : ∃ α2 β2 : ℝ, e2 = α2 • x + β2 • y := by
        obtain ⟨α1, β1, he1s⟩ := he1_span
        set u2 := y - (e1 ⬝ᵥ y) • e1
        have he2_eq : e2 = if u2 = 0 then 0 else (1 / Real.sqrt (u2 ⬝ᵥ u2)) • u2 := rfl
        by_cases hu2 : u2 = 0
        · exact ⟨0, 0, by rw [he2_eq]; simp [hu2]⟩
        · set k2 := 1 / Real.sqrt (u2 ⬝ᵥ u2)
          refine ⟨k2 * (-(e1 ⬝ᵥ y) * α1), k2 * (1 - (e1 ⬝ᵥ y) * β1), ?_⟩
          have he2_def : e2 = k2 • u2 := by rw [he2_eq]; simp only [hu2, ↓reduceIte, k2]
          have hu2_span : u2 = (-(e1 ⬝ᵥ y) * α1) • x + (1 - (e1 ⬝ᵥ y) * β1) • y := by
            change y - (e1 ⬝ᵥ y) • e1 = _
            conv_lhs => arg 2; arg 2; rw [he1s]
            ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [he2_def, hu2_span]
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      obtain ⟨α1, β1, he1s⟩ := he1_span
      obtain ⟨α2, β2, he2s⟩ := he2_span
      have hPr : P r = ((e1 ⬝ᵥ r) * α1 + (e2 ⬝ᵥ r) * α2) • x +
          ((e1 ⬝ᵥ r) * β1 + (e2 ⬝ᵥ r) * β2) • y := by
        simp only [P, he1s, he2s]; ext i; simp; ring
      have hPs : P s = ((e1 ⬝ᵥ s) * α1 + (e2 ⬝ᵥ s) * α2) • x +
          ((e1 ⬝ᵥ s) * β1 + (e2 ⬝ᵥ s) * β2) • y := by
        simp only [P, he1s, he2s]; ext i; simp; ring
      rw [hPr, hPs]
      have hxx : x ⬝ᵥ J *ᵥ x = 0 := dotProduct_mulVec_skew_self hj_skew x
      have hyy : y ⬝ᵥ J *ᵥ y = 0 := dotProduct_mulVec_skew_self hj_skew y
      have hxy : x ⬝ᵥ J *ᵥ y = 0 := ha0
      have hyx : y ⬝ᵥ J *ᵥ x = 0 := by
        have h1 : y ⬝ᵥ J *ᵥ x = x ⬝ᵥ Jᵀ *ᵥ y := real_dotProduct_mulVec_comm J y x
        rw [hj_skew, Matrix.neg_mulVec, dotProduct_neg, hxy, neg_zero] at h1
        exact h1
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hxx, hyy, hyx, hxy, mul_zero, add_zero]
    have hunc : (Γ.map Complex.ofReal + Complex.I • J.map Complex.ofReal).PosSemidef := by
      rw [posSemidef_ofReal_add_I_smul_iff hΓ_symm hj_skew]
      intro z
      set p : μ × Fin 2 → ℝ := fun i ↦ (z i).re
      set s : μ × Fin 2 → ℝ := fun i ↦ (z i).im
      rw [re_dotProduct_mulVec_ofReal Γ z, norm_dotProduct_sympForm_complex z,
        hΓ_quad p p, hΓ_quad s s]
      have hp_eq : p = P p + Q p := by simp [Q]
      have hs_eq : s = P s + Q s := by simp [Q]
      have hpJs : p ⬝ᵥ J *ᵥ s =
          P p ⬝ᵥ J *ᵥ Q s + Q p ⬝ᵥ J *ᵥ P s + Q p ⬝ᵥ J *ᵥ Q s := by
        conv_lhs => rw [hp_eq, hs_eq]
        simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hP_iso p s, zero_add]
        ring
      have hQpJs : Q p ⬝ᵥ J *ᵥ P s = -(P s ⬝ᵥ J *ᵥ Q p) := by
        have h1 : Q p ⬝ᵥ J *ᵥ P s = P s ⬝ᵥ Jᵀ *ᵥ Q p := real_dotProduct_mulVec_comm J (Q p) (P s)
        rw [hj_skew, Matrix.neg_mulVec, dotProduct_neg] at h1
        exact h1
      have habs_tri : |p ⬝ᵥ J *ᵥ s| ≤
          |P p ⬝ᵥ J *ᵥ Q s| + |P s ⬝ᵥ J *ᵥ Q p| + |Q p ⬝ᵥ J *ᵥ Q s| := by
        rw [hpJs, hQpJs]
        calc |P p ⬝ᵥ J *ᵥ Q s + -(P s ⬝ᵥ J *ᵥ Q p) + Q p ⬝ᵥ J *ᵥ Q s|
            ≤ |P p ⬝ᵥ J *ᵥ Q s + -(P s ⬝ᵥ J *ᵥ Q p)| + |Q p ⬝ᵥ J *ᵥ Q s| := abs_add_le _ _
          _ ≤ |P p ⬝ᵥ J *ᵥ Q s| + |-(P s ⬝ᵥ J *ᵥ Q p)| + |Q p ⬝ᵥ J *ᵥ Q s| := by
              gcongr; exact abs_add_le _ _
          _ = |P p ⬝ᵥ J *ᵥ Q s| + |P s ⬝ᵥ J *ᵥ Q p| + |Q p ⬝ᵥ J *ᵥ Q s| := by rw [abs_neg]
      have b1 := rescaled_sympForm_le hδ_pos (P p) (Q s)
      have b2 := rescaled_sympForm_le hδ_pos (P s) (Q p)
      have b3 := two_mul_abs_dotProduct_sympForm_le (Q p) (Q s)
      rw [(hP_dot p).1] at b1
      rw [(hP_dot s).1] at b2
      have hc2_eq : c2 = 1 / δ + 1 := rfl
      linarith
    refine ⟨⟨Γ, 0, hΓ_symm, hunc⟩, ?_⟩
    rw [re_dotProduct_mulVec_ofReal Γ w, hΓ_quad x x, hΓ_quad y y]
    have hQx0 : Q x = 0 := by simp [Q, P, hx_eq]
    have hQy0 : Q y = 0 := by simp [Q, P, hy_eq]
    have hPx_norm : (e1 ⬝ᵥ x) * (e1 ⬝ᵥ x) + (e2 ⬝ᵥ x) * (e2 ⬝ᵥ x) = x ⬝ᵥ x := by
      rw [← (hP_dot x).1]; simp [P, hx_eq]
    have hPy_norm : (e1 ⬝ᵥ y) * (e1 ⬝ᵥ y) + (e2 ⬝ᵥ y) * (e2 ⬝ᵥ y) = y ⬝ᵥ y := by
      rw [← (hP_dot y).1]; simp [P, hy_eq]
    have ha_abs : 2 * |a| = 0 := by simp [ha0]
    simp only [hQx0, hQy0, dotProduct_zero, mul_zero, add_zero, hPx_norm, hPy_norm,
      ha_abs, zero_add]
    have hx_nn : 0 ≤ x ⬝ᵥ x := real_dotProduct_self_nonneg x
    have hy_nn : 0 ≤ y ⬝ᵥ y := real_dotProduct_self_nonneg y
    have hden_pos : 0 < x ⬝ᵥ x + y ⬝ᵥ y + 1 := by linarith
    have hlt : δ * (x ⬝ᵥ x) + δ * (y ⬝ᵥ y) =
        ε * ((x ⬝ᵥ x + y ⬝ᵥ y) / (2 * (x ⬝ᵥ x + y ⬝ᵥ y + 1))) := by
      simp only [δ]; field_simp
    rw [hlt]
    have hfrac : (x ⬝ᵥ x + y ⬝ᵥ y) / (2 * (x ⬝ᵥ x + y ⬝ᵥ y + 1)) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    nlinarith
  · obtain ⟨hQx, hQy, _, _, hpJs⟩ := sympComplementProj_props ha0
    set u := J *ᵥ x
    set v := J *ᵥ y
    set Q := sympComplementProj x y
    let Γ := sympSplitMatrix x y (1 / |a|) (1 / |a|) 1
    have hΓ_symm : Γ.IsSymm := sympSplitMatrix_isSymm x y (1 / |a|) (1 / |a|) 1
    have hunc : (Γ.map Complex.ofReal + Complex.I • J.map Complex.ofReal).PosSemidef := by
      rw [posSemidef_ofReal_add_I_smul_iff hΓ_symm hj_skew]
      intro z
      set p : μ × Fin 2 → ℝ := fun i ↦ (z i).re
      set s : μ × Fin 2 → ℝ := fun i ↦ (z i).im
      rw [re_dotProduct_mulVec_ofReal Γ z, norm_dotProduct_sympForm_complex z,
        sympSplitMatrix_quad x y (1 / |a|) (1 / |a|) 1 p p,
        sympSplitMatrix_quad x y (1 / |a|) (1 / |a|) 1 s s, hpJs p s]
      have habs_a : 0 < |a| := abs_pos.mpr ha0
      have h1 : 2 * |(1 / a) * ((u ⬝ᵥ p) * (v ⬝ᵥ s) - (v ⬝ᵥ p) * (u ⬝ᵥ s))| ≤
          (1 / |a|) * ((u ⬝ᵥ p) ^ 2 + (v ⬝ᵥ s) ^ 2 + (v ⬝ᵥ p) ^ 2 + (u ⬝ᵥ s) ^ 2) := by
        have htri : |(u ⬝ᵥ p) * (v ⬝ᵥ s) - (v ⬝ᵥ p) * (u ⬝ᵥ s)| ≤
            |(u ⬝ᵥ p) * (v ⬝ᵥ s)| + |(v ⬝ᵥ p) * (u ⬝ᵥ s)| := by
          simpa only [sub_eq_add_neg, abs_neg] using
            abs_add_le ((u ⬝ᵥ p) * (v ⬝ᵥ s)) (-((v ⬝ᵥ p) * (u ⬝ᵥ s)))
        have ham1 : 2 * |(u ⬝ᵥ p) * (v ⬝ᵥ s)| ≤ (u ⬝ᵥ p) ^ 2 + (v ⬝ᵥ s) ^ 2 := by
          rw [abs_mul]
          nlinarith [sq_nonneg (|u ⬝ᵥ p| - |v ⬝ᵥ s|), sq_abs (u ⬝ᵥ p), sq_abs (v ⬝ᵥ s)]
        have ham2 : 2 * |(v ⬝ᵥ p) * (u ⬝ᵥ s)| ≤ (v ⬝ᵥ p) ^ 2 + (u ⬝ᵥ s) ^ 2 := by
          rw [abs_mul]
          nlinarith [sq_nonneg (|v ⬝ᵥ p| - |u ⬝ᵥ s|), sq_abs (v ⬝ᵥ p), sq_abs (u ⬝ᵥ s)]
        calc 2 * |(1 / a) * ((u ⬝ᵥ p) * (v ⬝ᵥ s) - (v ⬝ᵥ p) * (u ⬝ᵥ s))|
            = (1 / |a|) * (2 * |(u ⬝ᵥ p) * (v ⬝ᵥ s) - (v ⬝ᵥ p) * (u ⬝ᵥ s)|) := by
              rw [abs_mul, abs_div, abs_one]; ring
          _ ≤ (1 / |a|) * ((u ⬝ᵥ p) ^ 2 + (v ⬝ᵥ s) ^ 2 + (v ⬝ᵥ p) ^ 2 + (u ⬝ᵥ s) ^ 2) := by
              gcongr
              linarith
      have h2 : 2 * |Q p ⬝ᵥ J *ᵥ Q s| ≤ Q p ⬝ᵥ Q p + Q s ⬝ᵥ Q s :=
        two_mul_abs_dotProduct_sympForm_le (Q p) (Q s)
      have htri2 : |1 / a * ((u ⬝ᵥ p) * (v ⬝ᵥ s) - (v ⬝ᵥ p) * (u ⬝ᵥ s)) + Q p ⬝ᵥ J *ᵥ Q s| ≤
          |1 / a * ((u ⬝ᵥ p) * (v ⬝ᵥ s) - (v ⬝ᵥ p) * (u ⬝ᵥ s))| + |Q p ⬝ᵥ J *ᵥ Q s| :=
        abs_add_le _ _
      change 2 * |1 / a * ((u ⬝ᵥ p) * (v ⬝ᵥ s) - (v ⬝ᵥ p) * (u ⬝ᵥ s)) + Q p ⬝ᵥ J *ᵥ Q s| ≤
        (1 / |a| * (u ⬝ᵥ p) * (u ⬝ᵥ p) + 1 / |a| * (v ⬝ᵥ p) * (v ⬝ᵥ p) + 1 * (Q p ⬝ᵥ Q p)) +
        (1 / |a| * (u ⬝ᵥ s) * (u ⬝ᵥ s) + 1 / |a| * (v ⬝ᵥ s) * (v ⬝ᵥ s) + 1 * (Q s ⬝ᵥ Q s))
      nlinarith
    refine ⟨⟨Γ, 0, hΓ_symm, hunc⟩, ?_⟩
    rw [re_dotProduct_mulVec_ofReal Γ w,
      sympSplitMatrix_quad x y (1 / |a|) (1 / |a|) 1 x x,
      sympSplitMatrix_quad x y (1 / |a|) (1 / |a|) 1 y y]
    change (1 / |a| * (u ⬝ᵥ x) * (u ⬝ᵥ x) + 1 / |a| * (v ⬝ᵥ x) * (v ⬝ᵥ x) + 1 * (Q x ⬝ᵥ Q x)) +
      (1 / |a| * (u ⬝ᵥ y) * (u ⬝ᵥ y) + 1 / |a| * (v ⬝ᵥ y) * (v ⬝ᵥ y) + 1 * (Q y ⬝ᵥ Q y)) <
      2 * |a| + ε
    rw [hQx, hQy, dotProduct_zero]
    have hux : u ⬝ᵥ x = 0 := by
      rw [dotProduct_comm]; exact dotProduct_mulVec_skew_self hj_skew x
    have hvy : v ⬝ᵥ y = 0 := by
      rw [dotProduct_comm]; exact dotProduct_mulVec_skew_self hj_skew y
    have hvx : v ⬝ᵥ x = a := dotProduct_comm v x
    have huy : u ⬝ᵥ y = -a := by
      change (J *ᵥ x) ⬝ᵥ y = -(x ⬝ᵥ J *ᵥ y)
      rw [dotProduct_comm, real_dotProduct_mulVec_comm, hj_skew, Matrix.neg_mulVec,
        dotProduct_neg]
    rw [hux, hvy, hvx, huy]
    have habs_sq : a * a = |a| * |a| := (abs_mul_abs_self a).symm
    have habs_pos : 0 < |a| := abs_pos.mpr ha0
    have heq : (1 / |a| * 0 * 0 + 1 / |a| * a * a + 1 * 0) +
        (1 / |a| * (-a) * (-a) + 1 / |a| * 0 * 0 + 1 * 0) = 2 * |a| := by
      calc (1 / |a| * 0 * 0 + 1 / |a| * a * a + 1 * 0) +
            (1 / |a| * (-a) * (-a) + 1 / |a| * 0 * 0 + 1 * 0)
          = 2 * (1 / |a| * (a * a)) := by ring
        _ = 2 * (1 / |a| * (|a| * |a|)) := by rw [habs_sq]
        _ = 2 * |a| := by field_simp
    linarith

/-- **Palma–Mari–Giovannetti–Holevo symplectic quadratic-form infimum**:
$\inf_{\rho \in \mathcal{GS}(\mu)} \mathrm{Re}(\mathbf{w}^{\dagger}\Gamma_\rho\mathbf{w}) =
\|\mathbf{w}^{\dagger}\Omega_\mu\mathbf{w}\|$. -/
theorem GaussianState.sInf_quadForm (μ : Type*) [Fintype μ] [DecidableEq μ]
    (w : μ × Fin 2 → ℂ) :
    sInf { r : ℝ | ∃ ρ : GaussianState μ,
      r = (star w ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ w).re } =
      ‖star w ⬝ᵥ (sympForm μ).map Complex.ofReal *ᵥ w‖ := by
  refine IsGLB.sInf_eq ⟨?_, ?_⟩
  · rintro r ⟨ρ, rfl⟩
    exact ρ.le_quadForm w
  · intro b hb
    by_contra hlt
    push Not at hlt
    obtain ⟨ρ, hρ⟩ := GaussianState.exists_quadForm_lt_add μ w (sub_pos.mpr hlt)
    have hmem : b ≤ (star w ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ w).re := hb ⟨ρ, rfl⟩
    linarith

end SymplecticInfimum

end QuantumInformation
