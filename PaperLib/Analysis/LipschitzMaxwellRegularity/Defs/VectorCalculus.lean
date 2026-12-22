module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Three-Dimensional Complex Vector Algebra, Multi-Indices, and Classical Differential Operators

This module introduces three-dimensional Euclidean and complex vector spaces `Euclid3` and `Vec3C`,
real-to-complex isometric embedding, the complex bilinear cross product, real $3 \times 3$ matrix
action, multi-index combinatorics (`multiIndexAbs`, `unitMultiIndex`, `multiIndicesLe`,
`multiIndicesEq`), and classical directional partial derivatives, iterated multi-index partial
derivatives, gradient, divergence, and curl operators together with smoothness, support, and
Schwarz-commutation identities ($\nabla \times (\nabla \psi) = 0$ and
$\mathrm{div}(\nabla \times \Phi) = 0$).

## Main declarations

* `MeasureTheory.Euclid3`, `MeasureTheory.Vec3C`, `MeasureTheory.realToVec3C`,
  `MeasureTheory.crossVec3C`, `MeasureTheory.realMatrixActVec3C`, `MeasureTheory.multiIndexAbs`,
  `MeasureTheory.unitMultiIndex`, `MeasureTheory.multiIndicesLe`, `MeasureTheory.multiIndicesEq`.
* `MeasureTheory.partialDerivReal`, `MeasureTheory.multiIndexPartialDeriv`,
  `MeasureTheory.partialDerivComplex`, `MeasureTheory.classicalGradScalar3C`,
  `MeasureTheory.classicalDivVec3C`, `MeasureTheory.classicalCurlVec3C`.
* `MeasureTheory.norm_realToVec3C`, `MeasureTheory.crossVec3C_anticomm`,
  `MeasureTheory.crossVec3C_self`, `MeasureTheory.norm_crossVec3C_le`,
  `MeasureTheory.multiIndexPartialDeriv_add`,
  `MeasureTheory.classicalCurlVec3C_classicalGradScalar3C`,
  `MeasureTheory.classicalDivVec3C_classicalCurlVec3C`.

## References

* Michael I. Tribelsky, Boris Y. Rubinstein, *Nature of the Poynting Vector Field Singularities
  in Resonant Light Scattering by Nanoparticles*, arXiv:2205.03482 (2022) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

section VectorAlgebra

open scoped ContDiff InnerProductSpace Matrix
/-- Ambient three-dimensional real Euclidean space $\mathbb{R}^3$ with the $\ell^2$ norm. -/
abbrev Euclid3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Complex three-vector space $\mathbb{C}^3$ with Hermitian $\ell^2$ inner product and norm. -/
abbrev Vec3C : Type := EuclideanSpace ℂ (Fin 3)

/-- Coordinatewise $\mathbb{R}$-linear isometric complexification $n \mapsto n^{\mathbb{C}}$. -/
noncomputable def realToVec3C (n : Euclid3) : Vec3C := WithLp.toLp 2 fun j ↦ (n j : ℂ)

/-- Explicit `WithLp.toLp 2` representation of `realToVec3C`. -/
lemma realToVec3C_def (n : Euclid3) : realToVec3C n = WithLp.toLp 2 fun j ↦ (n j : ℂ) := rfl

/-- Coordinate evaluation of `realToVec3C`. -/
@[simp, grind =] lemma realToVec3C_apply (n : Euclid3) (j : Fin 3) : realToVec3C n j = (n j : ℂ) :=
  rfl

/-- `realToVec3C` maps the zero vector to zero. -/
@[simp] theorem realToVec3C_zero : realToVec3C 0 = 0 := by ext j; simp

/-- Isometric norm preservation $\|n^{\mathbb{C}}\| = \|n\|$ of `realToVec3C`. -/
@[simp] theorem norm_realToVec3C (n : Euclid3) : ‖realToVec3C n‖ = ‖n‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.norm_real]

/-- Complex bilinear cross product $u \times v \in \mathbb{C}^3$ on `Vec3C`. -/
noncomputable def crossVec3C (u v : Vec3C) : Vec3C := WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

/-- Explicit `WithLp.toLp 2` cross-product representation of `crossVec3C`. -/
lemma crossVec3C_def (u v : Vec3C) : crossVec3C u v = WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) := rfl

/-- Zeroth coordinate $(u \times v)_0 = u_1 v_2 - u_2 v_1$ of `crossVec3C`. -/
@[simp, grind =] lemma crossVec3C_apply_zero (u v : Vec3C) :
    crossVec3C u v 0 = u 1 * v 2 - u 2 * v 1 := rfl

/-- First coordinate $(u \times v)_1 = u_2 v_0 - u_0 v_2$ of `crossVec3C`. -/
@[simp, grind =] lemma crossVec3C_apply_one (u v : Vec3C) :
    crossVec3C u v 1 = u 2 * v 0 - u 0 * v 2 := rfl

/-- Second coordinate $(u \times v)_2 = u_0 v_1 - u_1 v_0$ of `crossVec3C`. -/
@[simp, grind =] lemma crossVec3C_apply_two (u v : Vec3C) :
    crossVec3C u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

/-- Left annihilation $0 \times v = 0$ for `crossVec3C`. -/
@[simp] theorem crossVec3C_zero_left (v : Vec3C) : crossVec3C 0 v = 0 := by
  ext j; fin_cases j <;> simp

/-- Right annihilation $u \times 0 = 0$ for `crossVec3C`. -/
@[simp] theorem crossVec3C_zero_right (u : Vec3C) : crossVec3C u 0 = 0 := by
  ext j; fin_cases j <;> simp

/-- Skew-symmetry $u \times v = -(v \times u)$ of `crossVec3C`. -/
theorem crossVec3C_anticomm (u v : Vec3C) : crossVec3C u v = -crossVec3C v u := by
  rw [crossVec3C_def, crossVec3C_def, ← cross_anticomm]; rfl

/-- Self-annihilation $u \times u = 0$ of `crossVec3C`. -/
@[simp] theorem crossVec3C_self (u : Vec3C) : crossVec3C u u = 0 := by
  rw [crossVec3C_def, cross_self]; rfl

/-- Submultiplicative Euclidean norm inequality $\|u \times v\| \le \|u\|\,\|v\|$ on `Vec3C`. -/
theorem norm_crossVec3C_le (u v : Vec3C) : ‖crossVec3C u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [crossVec3C_apply_zero, crossVec3C_apply_one, crossVec3C_apply_two,
    ← Complex.normSq_eq_norm_sq]
  have hlag : Complex.normSq (u 1 * v 2 - u 2 * v 1) +
      Complex.normSq (u 2 * v 0 - u 0 * v 2) + Complex.normSq (u 0 * v 1 - u 1 * v 0) +
      Complex.normSq (u 0 * star (v 0) + u 1 * star (v 1) + u 2 * star (v 2)) =
      (Complex.normSq (u 0) + Complex.normSq (u 1) + Complex.normSq (u 2)) *
        (Complex.normSq (v 0) + Complex.normSq (v 1) + Complex.normSq (v 2)) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]; ring
  linarith [Complex.normSq_nonneg (u 0 * star (v 0) + u 1 * star (v 1) + u 2 * star (v 2))]

/-- Coordinatewise action $(M v)_i = \sum_{j=0}^2 M_{ij} v_j$ of $M \in \mathbb{R}^{3 \times 3}$. -/
noncomputable def realMatrixActVec3C (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3C) : Vec3C :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, (M i j : ℂ) * v j

/-- Explicit `WithLp.toLp 2` representation of `realMatrixActVec3C`. -/
lemma realMatrixActVec3C_def (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3C) :
    realMatrixActVec3C M v = WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, (M i j : ℂ) * v j := rfl

/-- Coordinate evaluation of `realMatrixActVec3C`. -/
@[simp, grind =] lemma realMatrixActVec3C_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3C)
    (i : Fin 3) : realMatrixActVec3C M v i = ∑ j : Fin 3, (M i j : ℂ) * v j := rfl

end VectorAlgebra

section MultiIndicesAndClassicalOperators

open Filter Set TopologicalSpace
open scoped ContDiff InnerProductSpace Matrix Topology
/-- Total order $|\alpha| = \sum_i \alpha_i$ of $\alpha : \mathrm{Fin}\,n \to \mathbb{N}$. -/
def multiIndexAbs {n : ℕ} (α : Fin n → ℕ) : ℕ := ∑ i : Fin n, α i

/-- Sum evaluation of `multiIndexAbs`. -/
@[grind =] lemma multiIndexAbs_apply {n : ℕ} (α : Fin n → ℕ) :
    multiIndexAbs α = ∑ i : Fin n, α i := rfl

/-- The zero multi-index has total order $0$. -/
@[simp] lemma multiIndexAbs_zero {n : ℕ} : multiIndexAbs (0 : Fin n → ℕ) = 0 := by
  simp [multiIndexAbs]

/-- Additivity $|\alpha + \beta| = |\alpha| + |\beta|$ of `multiIndexAbs`. -/
lemma multiIndexAbs_add {n : ℕ} (α β : Fin n → ℕ) :
    multiIndexAbs (α + β) = multiIndexAbs α + multiIndexAbs β := Finset.sum_add_distrib

/-- Standard $i$-th unit multi-index $\epsilon^{(i)} : \mathrm{Fin}\,n \to \mathbb{N}$. -/
def unitMultiIndex {n : ℕ} (i : Fin n) : Fin n → ℕ := Pi.single i 1

/-- Definitional `Pi.single` representation of `unitMultiIndex`. -/
lemma unitMultiIndex_def {n : ℕ} (i : Fin n) : unitMultiIndex i = Pi.single i 1 := rfl

/-- Diagonal evaluation $(\epsilon^{(i)})_i = 1$ of `unitMultiIndex`. -/
@[simp, grind =] lemma unitMultiIndex_self {n : ℕ} (i : Fin n) : unitMultiIndex i i = 1 :=
  Pi.single_eq_same i 1

/-- Off-diagonal evaluation $(\epsilon^{(i)})_j = 0$ of `unitMultiIndex` for $j \ne i$. -/
@[simp] lemma unitMultiIndex_of_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) : unitMultiIndex i j = 0 :=
  Pi.single_eq_of_ne h 1

/-- Every unit multi-index $\epsilon^{(i)}$ has total order $1$. -/
@[simp] lemma multiIndexAbs_unitMultiIndex {n : ℕ} (i : Fin n) :
    multiIndexAbs (unitMultiIndex i) = 1 := by simp [multiIndexAbs, unitMultiIndex]

/-- Finset $\{\alpha \in \mathbb{N}^n : |\alpha| \le m\}$ of multi-indices of order at most $m$. -/
def multiIndicesLe (n m : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (m + 1)).filter fun α ↦ multiIndexAbs α ≤ m

/-- Definitional filtered-`piFinset` representation of `multiIndicesLe`. -/
lemma multiIndicesLe_def (n m : ℕ) :
    multiIndicesLe n m = (Fintype.piFinset fun _ : Fin n ↦ Finset.range (m + 1)).filter
      fun α ↦ multiIndexAbs α ≤ m := rfl

/-- Membership characterization $\alpha \in \mathcal{I}_m \iff |\alpha| \le m$. -/
@[simp, grind =] lemma mem_multiIndicesLe {n m : ℕ} {α : Fin n → ℕ} :
    α ∈ multiIndicesLe n m ↔ multiIndexAbs α ≤ m := by
  simp only [multiIndicesLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hle i
  have hi : α i ≤ multiIndexAbs α :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Finset $\{\alpha \in \mathbb{N}^n : |\alpha| = m\}$ of multi-indices of exact order $m$. -/
def multiIndicesEq (n m : ℕ) : Finset (Fin n → ℕ) :=
  (multiIndicesLe n m).filter fun α ↦ multiIndexAbs α = m

/-- Definitional filtered representation of `multiIndicesEq`. -/
lemma multiIndicesEq_def (n m : ℕ) :
    multiIndicesEq n m = (multiIndicesLe n m).filter fun α ↦ multiIndexAbs α = m := rfl

/-- Membership characterization $\alpha \in \mathcal{I}_{=m} \iff |\alpha| = m$. -/
@[simp, grind =] lemma mem_multiIndicesEq {n m : ℕ} {α : Fin n → ℕ} :
    α ∈ multiIndicesEq n m ↔ multiIndexAbs α = m := by
  simp only [multiIndicesEq, Finset.mem_filter, mem_multiIndicesLe, and_iff_right_iff_imp]
  exact le_of_eq

/-- Classical $j$-th directional partial derivative $\partial_j \varphi(x) = D\varphi(x)(e_j)$. -/
noncomputable def partialDerivReal (j : Fin 3) (φ : Euclid3 → ℝ) (x : Euclid3) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single j 1)

/-- Pointwise evaluation of `partialDerivReal`. -/
@[simp, grind =] lemma partialDerivReal_apply (j : Fin 3) (φ : Euclid3 → ℝ) (x : Euclid3) :
    partialDerivReal j φ x = fderiv ℝ φ x (EuclideanSpace.single j 1) := rfl

/-- The directional partial derivative of any constant real function vanishes identically. -/
@[simp] lemma partialDerivReal_const (j : Fin 3) (c : ℝ) : partialDerivReal j (fun _ ↦ c) = 0 := by
  ext x; simp

/-- Order-lowering $C^m$ regularity of `partialDerivReal` whenever $m + 1 \le n$. -/
lemma contDiff_partialDerivReal_of_le {m n : ℕ∞ω} (j : Fin 3) {φ : Euclid3 → ℝ}
    (hφ : ContDiff ℝ n φ) (hmn : m + 1 ≤ n) : ContDiff ℝ m (partialDerivReal j φ) := by
  rw [funext (partialDerivReal_apply j φ)]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).contDiff.comp
    (hφ.fderiv_right hmn)

/-- Smoothness preservation of `partialDerivReal` on $C^\infty(\mathbb{R}^3; \mathbb{R})$. -/
lemma contDiff_partialDerivReal (j : Fin 3) {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (partialDerivReal j φ) := contDiff_partialDerivReal_of_le j hφ (by simp)

/-- Support inclusion $\mathrm{supp}(\partial_j \varphi) \subseteq \mathrm{supp}(\varphi)$. -/
lemma tsupport_partialDerivReal_subset (j : Fin 3) (φ : Euclid3 → ℝ) :
    tsupport (partialDerivReal j φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport φ)
  rw [Function.mem_support] at hx
  by_contra hnot; exact hx (by simp [fderiv_of_notMem_tsupport ℝ hnot])

/-- Compact support preservation under `partialDerivReal`. -/
lemma hasCompactSupport_partialDerivReal (j : Fin 3) {φ : Euclid3 → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (partialDerivReal j φ) :=
  HasCompactSupport.of_support_subset_isCompact hφ.isCompact
    ((subset_tsupport _).trans (tsupport_partialDerivReal_subset j φ))

private lemma fderiv_apply_comm_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Euclid3 → F} {x : Euclid3} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_fun_const,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq _ _

/-- Iterated classical partial derivative $\partial^\alpha \varphi$ on $\mathbb{R}^3$. -/
noncomputable def multiIndexPartialDeriv (α : Fin 3 → ℕ) (φ : Euclid3 → ℝ) : Euclid3 → ℝ :=
  (partialDerivReal 0)^[α 0] ((partialDerivReal 1)^[α 1] ((partialDerivReal 2)^[α 2] φ))

/-- Definitional iterate representation of `multiIndexPartialDeriv`. -/
lemma multiIndexPartialDeriv_def (α : Fin 3 → ℕ) (φ : Euclid3 → ℝ) :
    multiIndexPartialDeriv α φ = (partialDerivReal 0)^[α 0]
      ((partialDerivReal 1)^[α 1] ((partialDerivReal 2)^[α 2] φ)) := rfl

/-- Order-zero evaluation $\partial^0 \varphi = \varphi$ of `multiIndexPartialDeriv`. -/
@[simp] lemma multiIndexPartialDeriv_zero (φ : Euclid3 → ℝ) : multiIndexPartialDeriv 0 φ = φ := rfl

/-- Unit multi-index evaluation $\partial^{\epsilon^{(k)}} \varphi = \partial_k \varphi$. -/
@[simp] lemma multiIndexPartialDeriv_unitMultiIndex (k : Fin 3) (φ : Euclid3 → ℝ) :
    multiIndexPartialDeriv (unitMultiIndex k) φ = partialDerivReal k φ := by fin_cases k <;> rfl

private lemma iterate_partialDerivReal_contDiff (i : Fin 3) :
    ∀ (k : ℕ) {φ : Euclid3 → ℝ}, ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ((partialDerivReal i)^[k] φ)
  | 0, _, hφ => hφ
  | k + 1, _, hφ => by
      rw [Function.iterate_succ_apply']
      exact contDiff_partialDerivReal i (iterate_partialDerivReal_contDiff i k hφ)

private lemma iterate_partialDerivReal_tsupport_subset (i : Fin 3) :
    ∀ (k : ℕ) (φ : Euclid3 → ℝ), tsupport ((partialDerivReal i)^[k] φ) ⊆ tsupport φ
  | 0, _ => Subset.rfl
  | k + 1, φ => by
      rw [Function.iterate_succ_apply']
      exact (tsupport_partialDerivReal_subset i _).trans
        (iterate_partialDerivReal_tsupport_subset i k φ)

private lemma partialDerivReal_comm_iterate (i j : Fin 3) :
    ∀ (k : ℕ) {φ : Euclid3 → ℝ}, ContDiff ℝ ∞ φ → partialDerivReal i ((partialDerivReal j)^[k] φ) =
        (partialDerivReal j)^[k] (partialDerivReal i φ)
  | 0, _, _ => rfl
  | k + 1, _, hφ => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ← partialDerivReal_comm_iterate i j k hφ]
      ext x; exact fderiv_apply_comm_at
        (((iterate_partialDerivReal_contDiff j k hφ).of_le (by simp)).contDiffAt) i j

private lemma iterate_partialDerivReal_comm (i j : Fin 3) :
    ∀ (a b : ℕ) {φ : Euclid3 → ℝ}, ContDiff ℝ ∞ φ →
      (partialDerivReal i)^[a] ((partialDerivReal j)^[b] φ) =
        (partialDerivReal j)^[b] ((partialDerivReal i)^[a] φ)
  | 0, _, _, _ => rfl
  | a + 1, b, _, hφ => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        iterate_partialDerivReal_comm i j a b hφ,
        partialDerivReal_comm_iterate i j b (iterate_partialDerivReal_contDiff i a hφ)]

/-- Semigroup law $\partial^{\alpha + \beta} \varphi = \partial^\alpha (\partial^\beta \varphi)$ for
$\varphi \in C^\infty(\mathbb{R}^3; \mathbb{R})$. -/
theorem multiIndexPartialDeriv_add (α β : Fin 3 → ℕ) {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    multiIndexPartialDeriv (α + β) φ =
      multiIndexPartialDeriv α (multiIndexPartialDeriv β φ) := by
  simp only [multiIndexPartialDeriv, Pi.add_apply, Function.iterate_add_apply]
  have h2 := iterate_partialDerivReal_contDiff 2 (β 2) hφ
  have h12 := iterate_partialDerivReal_contDiff 1 (β 1) h2
  have hc20 : (partialDerivReal 2)^[α 2] ((partialDerivReal 0)^[β 0]
      ((partialDerivReal 1)^[β 1] ((partialDerivReal 2)^[β 2] φ))) =
      (partialDerivReal 0)^[β 0] ((partialDerivReal 1)^[β 1]
        ((partialDerivReal 2)^[α 2] ((partialDerivReal 2)^[β 2] φ))) := by
    rw [iterate_partialDerivReal_comm 2 0 (α 2) (β 0) h12,
      iterate_partialDerivReal_comm 2 1 (α 2) (β 1) h2]
  rw [hc20, iterate_partialDerivReal_comm 1 0 (α 1) (β 0)
    (iterate_partialDerivReal_contDiff 1 (β 1) (iterate_partialDerivReal_contDiff 2 (α 2) h2))]

/-- Smoothness preservation of `multiIndexPartialDeriv` on $C^\infty(\mathbb{R}^3; \mathbb{R})$. -/
lemma contDiff_multiIndexPartialDeriv (α : Fin 3 → ℕ) {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (multiIndexPartialDeriv α φ) :=
  iterate_partialDerivReal_contDiff 0 (α 0)
    (iterate_partialDerivReal_contDiff 1 (α 1) (iterate_partialDerivReal_contDiff 2 (α 2) hφ))

/-- Support inclusion $\mathrm{supp}(\partial^\alpha \varphi) \subseteq \mathrm{supp}(\varphi)$. -/
lemma tsupport_multiIndexPartialDeriv_subset (α : Fin 3 → ℕ) (φ : Euclid3 → ℝ) :
    tsupport (multiIndexPartialDeriv α φ) ⊆ tsupport φ :=
  (iterate_partialDerivReal_tsupport_subset 0 (α 0) _).trans
    ((iterate_partialDerivReal_tsupport_subset 1 (α 1) _).trans
      (iterate_partialDerivReal_tsupport_subset 2 (α 2) φ))

/-- Compact support preservation under `multiIndexPartialDeriv`. -/
lemma hasCompactSupport_multiIndexPartialDeriv (α : Fin 3 → ℕ) {φ : Euclid3 → ℝ}
    (hφ : HasCompactSupport φ) : HasCompactSupport (multiIndexPartialDeriv α φ) :=
  HasCompactSupport.of_support_subset_isCompact hφ.isCompact
    ((subset_tsupport _).trans (tsupport_multiIndexPartialDeriv_subset α φ))

/-- Classical $j$-th partial derivative $\partial_j \psi(x) = D\psi(x)(e_j)$ on $\mathbb{C}$. -/
noncomputable def partialDerivComplex (j : Fin 3) (ψ : Euclid3 → ℂ) (x : Euclid3) : ℂ :=
  fderiv ℝ ψ x (EuclideanSpace.single j 1)

/-- Pointwise evaluation of `partialDerivComplex`. -/
@[simp, grind =] lemma partialDerivComplex_apply (j : Fin 3) (ψ : Euclid3 → ℂ) (x : Euclid3) :
    partialDerivComplex j ψ x = fderiv ℝ ψ x (EuclideanSpace.single j 1) := rfl

/-- Real-and-imaginary decomposition of `partialDerivComplex` for smooth $\psi$. -/
lemma partialDerivComplex_eq_re_add_I_im {ψ : Euclid3 → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (j : Fin 3) (x : Euclid3) :
    partialDerivComplex j ψ x = (partialDerivReal j (fun y ↦ (ψ y).re) x : ℂ) +
      Complex.I * (partialDerivReal j (fun y ↦ (ψ y).im) x : ℂ) := by
  have hd : DifferentiableAt ℝ ψ x := hψ.differentiable (by simp) x
  have hre : fderiv ℝ (fun y ↦ (ψ y).re) x = Complex.reCLM.comp (fderiv ℝ ψ x) :=
    (Complex.reCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have him : fderiv ℝ (fun y ↦ (ψ y).im) x = Complex.imCLM.comp (fderiv ℝ ψ x) :=
    (Complex.imCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero,
      partialDerivReal_apply, partialDerivComplex_apply, hre]; rfl
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_re, zero_add,
      partialDerivReal_apply, partialDerivComplex_apply, him]; rfl

/-- Continuity of `partialDerivComplex j ψ` for smooth $\psi$. -/
lemma continuous_partialDerivComplex {ψ : Euclid3 → ℂ} (hψ : ContDiff ℝ ∞ ψ) (j : Fin 3) :
    Continuous (partialDerivComplex j ψ) := by
  rw [funext (partialDerivComplex_apply j ψ)]
  exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)).continuous.comp
    (hψ.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).continuous

/-- Compact support preservation under `partialDerivComplex`. -/
lemma hasCompactSupport_partialDerivComplex {ψ : Euclid3 → ℂ} (hψ : HasCompactSupport ψ)
    (j : Fin 3) : HasCompactSupport (partialDerivComplex j ψ) := by
  refine HasCompactSupport.of_support_subset_isCompact hψ.isCompact fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hnot; exact hx (by simp [fderiv_of_notMem_tsupport ℝ hnot])

/-- Classical spatial gradient $\nabla \psi : \mathbb{R}^3 \to \mathbb{C}^3$. -/
noncomputable def classicalGradScalar3C (ψ : Euclid3 → ℂ) (x : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun j ↦ partialDerivComplex j ψ x

/-- Explicit `WithLp.toLp 2` representation of `classicalGradScalar3C`. -/
lemma classicalGradScalar3C_def (ψ : Euclid3 → ℂ) (x : Euclid3) :
    classicalGradScalar3C ψ x = WithLp.toLp 2 fun j ↦ partialDerivComplex j ψ x := rfl

/-- Coordinate evaluation $(\nabla\psi(x))_j = \partial_j \psi(x)$ of `classicalGradScalar3C`. -/
@[simp, grind =] lemma classicalGradScalar3C_apply (ψ : Euclid3 → ℂ) (x : Euclid3) (j : Fin 3) :
    classicalGradScalar3C ψ x j = partialDerivComplex j ψ x := rfl

/-- Classical divergence $\mathrm{div}\,\Phi(x) = \sum_{j=0}^2 \partial_j \Phi_j(x)$. -/
noncomputable def classicalDivVec3C (Φ : Euclid3 → Vec3C) (x : Euclid3) : ℂ :=
  ∑ j : Fin 3, partialDerivComplex j (fun y ↦ Φ y j) x

/-- Coordinate-sum evaluation of `classicalDivVec3C`. -/
@[simp, grind =] lemma classicalDivVec3C_apply (Φ : Euclid3 → Vec3C) (x : Euclid3) :
    classicalDivVec3C Φ x = ∑ j : Fin 3, partialDerivComplex j (fun y ↦ Φ y j) x := rfl

/-- Smoothness preservation of `classicalDivVec3C` on $C^\infty(\mathbb{R}^3; \mathbb{C}^3)$. -/
lemma contDiff_classicalDivVec3C {Φ : Euclid3 → Vec3C} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (classicalDivVec3C Φ) := by
  rw [funext (classicalDivVec3C_apply Φ)]
  refine ContDiff.sum fun j _ ↦ ?_
  have hj : ContDiff ℝ ∞ (fun y ↦ Φ y j) :=
    (((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp hΦ
  rw [funext (partialDerivComplex_apply j _)]
  exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)).contDiff.comp
    (hj.fderiv_right (m := (∞ : ℕ∞ω)) (by simp))

/-- Classical curl $\nabla \times \Phi : \mathbb{R}^3 \to \mathbb{C}^3$ on `Vec3C` fields. -/
noncomputable def classicalCurlVec3C (Φ : Euclid3 → Vec3C) (x : Euclid3) : Vec3C := WithLp.toLp 2 ![
    partialDerivComplex 1 (fun y ↦ Φ y 2) x - partialDerivComplex 2 (fun y ↦ Φ y 1) x,
    partialDerivComplex 2 (fun y ↦ Φ y 0) x - partialDerivComplex 0 (fun y ↦ Φ y 2) x,
    partialDerivComplex 0 (fun y ↦ Φ y 1) x - partialDerivComplex 1 (fun y ↦ Φ y 0) x]

/-- Explicit `WithLp.toLp 2` coordinate representation of `classicalCurlVec3C`. -/
lemma classicalCurlVec3C_def (Φ : Euclid3 → Vec3C) (x : Euclid3) :
    classicalCurlVec3C Φ x = WithLp.toLp 2 ![
      partialDerivComplex 1 (fun y ↦ Φ y 2) x - partialDerivComplex 2 (fun y ↦ Φ y 1) x,
      partialDerivComplex 2 (fun y ↦ Φ y 0) x - partialDerivComplex 0 (fun y ↦ Φ y 2) x,
      partialDerivComplex 0 (fun y ↦ Φ y 1) x - partialDerivComplex 1 (fun y ↦ Φ y 0) x] := rfl

/-- Zeroth coordinate $(\nabla \times \Phi)_0 = \partial_1 \Phi_2 - \partial_2 \Phi_1$. -/
@[simp, grind =] lemma classicalCurlVec3C_apply_zero (Φ : Euclid3 → Vec3C) (x : Euclid3) :
    classicalCurlVec3C Φ x 0 =
      partialDerivComplex 1 (fun y ↦ Φ y 2) x - partialDerivComplex 2 (fun y ↦ Φ y 1) x := rfl

/-- First coordinate $(\nabla \times \Phi)_1 = \partial_2 \Phi_0 - \partial_0 \Phi_2$. -/
@[simp, grind =] lemma classicalCurlVec3C_apply_one (Φ : Euclid3 → Vec3C) (x : Euclid3) :
    classicalCurlVec3C Φ x 1 =
      partialDerivComplex 2 (fun y ↦ Φ y 0) x - partialDerivComplex 0 (fun y ↦ Φ y 2) x := rfl

/-- Second coordinate $(\nabla \times \Phi)_2 = \partial_0 \Phi_1 - \partial_1 \Phi_0$. -/
@[simp, grind =] lemma classicalCurlVec3C_apply_two (Φ : Euclid3 → Vec3C) (x : Euclid3) :
    classicalCurlVec3C Φ x 2 =
      partialDerivComplex 0 (fun y ↦ Φ y 1) x - partialDerivComplex 1 (fun y ↦ Φ y 0) x := rfl

/-- Smoothness preservation of `classicalCurlVec3C` on $C^\infty(\mathbb{R}^3; \mathbb{C}^3)$. -/
lemma contDiff_classicalCurlVec3C {Φ : Euclid3 → Vec3C} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (classicalCurlVec3C Φ) := by
  have hpd (i j : Fin 3) : ContDiff ℝ ∞ (partialDerivComplex i (fun y ↦ Φ y j)) := by
    have hj : ContDiff ℝ ∞ (fun y ↦ Φ y j) :=
      (((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp hΦ
    rw [funext (partialDerivComplex_apply i _)]
    exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).contDiff.comp
      (hj.fderiv_right (m := (∞ : ℕ∞ω)) (by simp))
  refine contDiff_piLp' 2 fun j ↦ ?_
  fin_cases j
  · exact (hpd 1 2).sub (hpd 2 1)
  · exact (hpd 2 0).sub (hpd 0 2)
  · exact (hpd 0 1).sub (hpd 1 0)

/-- Pointwise vector-calculus annihilation $\nabla \times (\nabla \psi) = 0$ for $\psi \in C^2$. -/
theorem classicalCurlVec3C_classicalGradScalar3C {ψ : Euclid3 → ℂ} (hψ : ContDiff ℝ 2 ψ)
    (x : Euclid3) : classicalCurlVec3C (classicalGradScalar3C ψ) x = 0 := by
  have hc (i j : Fin 3) : partialDerivComplex i (partialDerivComplex j ψ) x =
      partialDerivComplex j (partialDerivComplex i ψ) x :=
    fderiv_apply_comm_at (hψ.contDiffAt (x := x)) i j
  ext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.zero_apply,
    classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two,
    classicalGradScalar3C_apply, hc 1 2, hc 2 0, hc 0 1, sub_self]

/-- Pointwise identity $\mathrm{div}(\nabla \times \Phi) = 0$ for $\Phi \in C^2$. -/
theorem classicalDivVec3C_classicalCurlVec3C {Φ : Euclid3 → Vec3C} (hΦ : ContDiff ℝ 2 Φ)
    (x : Euclid3) : classicalDivVec3C (classicalCurlVec3C Φ) x = 0 := by
  have hc (m : Fin 3) : ContDiffAt ℝ 2 (fun y ↦ Φ y m) x :=
    ((((EuclideanSpace.proj m : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp hΦ).contDiffAt
  have hcomm (m i j : Fin 3) : partialDerivComplex i (partialDerivComplex j (fun y ↦ Φ y m)) x =
        partialDerivComplex j (partialDerivComplex i (fun y ↦ Φ y m)) x :=
    fderiv_apply_comm_at (hc m) i j
  have hsub (i : Fin 3) {f g : Euclid3 → ℂ} (hf : DifferentiableAt ℝ f x)
      (hg : DifferentiableAt ℝ g x) :
      partialDerivComplex i (fun y ↦ f y - g y) x =
        partialDerivComplex i f x - partialDerivComplex i g x := by
    change fderiv ℝ (f - g) x (EuclideanSpace.single i 1) = _
    rw [fderiv_sub hf hg, _root_.sub_apply]; rfl
  have hd (i m : Fin 3) : DifferentiableAt ℝ (partialDerivComplex i (fun y ↦ Φ y m)) x := by
    rw [funext (partialDerivComplex_apply i (fun y ↦ Φ y m))]
    exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).differentiableAt.comp x
      (((hc m).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  rw [classicalDivVec3C_apply, Fin.sum_univ_three]
  simp only [classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
    classicalCurlVec3C_apply_two]
  rw [hsub 0 (hd 1 2) (hd 2 1), hsub 1 (hd 2 0) (hd 0 2), hsub 2 (hd 0 1) (hd 1 0),
    hcomm 2 0 1, hcomm 0 1 2, hcomm 1 2 0]; ring

end MultiIndicesAndClassicalOperators

end MeasureTheory
