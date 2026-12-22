module

public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Isometric Approximation of Rough Isometries in Euclidean Spaces

This module formalizes the quantitative isometric approximation theorem of Alestalo, Trotsenko,
and Väisälä (P. Alestalo, D. A. Trotsenko, and J. Väisälä, *Isometric approximation*, Israel J.
Math. 125 (2001), 61–82) on finite-dimensional real inner product spaces:

* **Explicit dimension constants**: `EuclideanGeometry.isometricApproxAux` and
  `EuclideanGeometry.isometricApproxConst`, giving a computable positive polynomial recursion
  $a_n = 25 + 6 P_n$ depending solely on the dimension $n \in \mathbb{N}$, with $a_0 = 25$,
  positivity, and monotonicity.
* **Alestalo–Trotsenko–Väisälä isometric approximation**: for any finite-dimensional real inner
  product space $E$ of dimension $d = \mathrm{finrank}_{\mathbb{R}} E$, any bounded subset
  $s \subseteq E$ with $\mathrm{diam}(s) \le M$, any $0 \le \delta \le M$, and any map
  $\psi : E \to E$ (or $\psi : s \to E$, or $\delta$-rough isometric embedding
  `Metric.IsRoughIsometricEmbedding δ ψ`) distorting pairwise distances on $s$ by at most $\delta$,
  there exists a global surjective isometry $T : E \simeq_{\mathrm{i}} E$ (and affine isometry
  $E \simeq_{\mathrm{ai}} E$) satisfying $\|T(x) - \psi(x)\| \le a_d \sqrt{\delta M}$ on $s$,
  together with the unrestricted-$\delta$ bound $a_d \sqrt{\delta M} + \delta$ and concrete
  `EuclideanSpace ℝ (Fin n)` specializations.
* **Exact isometric extension and planar sharpness witnesses**: global surjective isometric
  extension ($\delta = 0$) on arbitrary possibly unbounded subsets $s \subseteq E$, the planar
  three-point hinge configuration `EuclideanGeometry.planarHingeSet` and bend map
  `EuclideanGeometry.planarBendMap` proving the $\frac{1}{2}\sqrt{\delta M}$ lower bound for every
  global isometry of $\mathbb{R}^2$, and a two-point scaling witness proving that $\delta \le M$
  cannot be omitted from the pure $C \sqrt{\delta M}$ estimate.

## Main declarations

* `EuclideanGeometry.isometricApproxAux`, `EuclideanGeometry.isometricApproxConst`,
  `EuclideanGeometry.isometricApproxConst_pos`, `EuclideanGeometry.isometricApproxConst_nonneg`,
  `EuclideanGeometry.isometricApproxConst_mono`.
* `EuclideanGeometry.orthoProjTuple`, `EuclideanGeometry.orthoProjTuple_def`,
  `EuclideanGeometry.norm_sq_and_inner_sub_le`,
  `EuclideanGeometry.inner_orthoProjTuple_cancel_le`.
* `EuclideanGeometry.exists_affineIsometryEquiv_approx_of_roughIsometricOn`,
  `EuclideanGeometry.exists_isometryEquiv_approx_of_roughIsometricOn`,
  `EuclideanGeometry.exists_isometryEquiv_subtype_approx`,
  `EuclideanGeometry.exists_isometryEquiv_dist_le_sqrt_mul`,
  `EuclideanGeometry.exists_isometryEquiv_of_isRoughIsometricEmbedding`,
  `EuclideanGeometry.exists_isometryEquiv_approx_add_of_roughIsometricOn`.
* `EuclideanGeometry.exists_isometryEquiv_euclideanSpace_approx`,
  `EuclideanGeometry.exists_isometryEquiv_euclideanSpace_subtype_approx`,
  `EuclideanGeometry.exists_isometryEquiv_euclideanSpace_dist_le_sqrt_mul`.
* `EuclideanGeometry.exists_isometryEquiv_eq_on_of_norm_sub_eq`,
  `EuclideanGeometry.exists_isometryEquiv_extend_of_isometry`,
  `EuclideanGeometry.planarHingeSet`, `EuclideanGeometry.planarBendMap`,
  `EuclideanGeometry.exists_mem_planarHingeSet_half_sqrt_le_norm_sub`,
  `EuclideanGeometry.exists_roughIsometricOn_forall_isometryEquiv_half_sqrt_le`,
  `EuclideanGeometry.exists_roughIsometricOn_not_le_sqrt_mul_without_delta_le`.

## References

* Facundo Mémoli, Tom Needham, *Comparison Results for Gromov-Wasserstein and Gromov-Monge
  Distances*, arXiv:2212.14123 (2022) (source licensed under CC0 1.0).
-/

public section

open Set
open scoped InnerProductSpace

namespace EuclideanGeometry

/-! ### Explicit dimension constants -/

section DimensionConstants

/-- Auxiliary cumulative scale-cancellation polynomial $P_n \in \mathbb{N}$ in the inductive
Gram–Schmidt isometric approximation construction, defined by $P_0 = 0$ and
$P_{k+1} = P_k + 4 B_k + B_k^2$ with $B_k = 6(5 + P_k)$. -/
def isometricApproxAux : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let b := 6 * (5 + isometricApproxAux k)
    isometricApproxAux k + 4 * b + b ^ 2

@[simp, grind =]
theorem isometricApproxAux_zero : isometricApproxAux 0 = 0 := by rfl

@[simp, grind =]
theorem isometricApproxAux_succ (k : ℕ) :
    isometricApproxAux (k + 1) =
      isometricApproxAux k + 4 * (6 * (5 + isometricApproxAux k)) +
        (6 * (5 + isometricApproxAux k)) ^ 2 := by
  rfl

/-- Monotonicity of the auxiliary cumulative error sequence `isometricApproxAux`. -/
theorem isometricApproxAux_mono : Monotone isometricApproxAux :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [isometricApproxAux_succ, add_assoc]; exact Nat.le_add_right _ _

/-- Explicit dimension-dependent constant $a_n = 25 + 6 P_n$ in the Alestalo–Trotsenko–Väisälä
isometric approximation theorem for $n$-dimensional real inner product spaces. -/
def isometricApproxConst (n : ℕ) : ℝ :=
  25 + 6 * (isometricApproxAux n : ℝ)

/-- Definitional unfolding of `EuclideanGeometry.isometricApproxConst`. -/
theorem isometricApproxConst_def (n : ℕ) :
    isometricApproxConst n = 25 + 6 * (isometricApproxAux n : ℝ) := by rfl

@[simp, grind =]
theorem isometricApproxConst_zero : isometricApproxConst 0 = 25 := by
  simp [isometricApproxConst]

/-- Uniform lower bound $25 \le a_n$ for every dimension $n \in \mathbb{N}$. -/
theorem twentyFive_le_isometricApproxConst (n : ℕ) : 25 ≤ isometricApproxConst n := by
  rw [isometricApproxConst_def]; exact le_add_of_nonneg_right (by positivity)

/-- Uniform lower bound $1 \le a_n$ for every dimension $n \in \mathbb{N}$. -/
theorem one_le_isometricApproxConst (n : ℕ) : 1 ≤ isometricApproxConst n :=
  (by norm_num : (1 : ℝ) ≤ 25).trans (twentyFive_le_isometricApproxConst n)

/-- Strict positivity of `EuclideanGeometry.isometricApproxConst` in every dimension. -/
@[simp]
theorem isometricApproxConst_pos (n : ℕ) : 0 < isometricApproxConst n :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 25) (twentyFive_le_isometricApproxConst n)

/-- Nonnegativity of `EuclideanGeometry.isometricApproxConst` in every dimension. -/
@[simp]
theorem isometricApproxConst_nonneg (n : ℕ) : 0 ≤ isometricApproxConst n :=
  (isometricApproxConst_pos n).le

/-- Monotonicity of `EuclideanGeometry.isometricApproxConst` with respect to dimension. -/
theorem isometricApproxConst_mono : Monotone isometricApproxConst := fun _ _ hmn ↦ by
  simp only [isometricApproxConst_def]; gcongr
  exact Nat.cast_le.mpr (isometricApproxAux_mono hmn)

private lemma sum_step_eq_isometricApproxAux (k : ℕ) (σ : ℝ) :
    (∑ j : Fin k,
      (4 * (6 * (5 + (isometricApproxAux j.val : ℝ))) +
        (6 * (5 + (isometricApproxAux j.val : ℝ))) ^ 2) * σ ^ 2) =
      (isometricApproxAux k : ℝ) * σ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, isometricApproxAux_succ]; push_cast; ring

end DimensionConstants

/-! ### Orthonormal-tuple projection, polarization, and cancellation estimates -/

section OrthoHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sum of inner-product components $\sum_{j=0}^{k-1} \langle u, e_j \rangle e_j$ along a
`k`-tuple `e : Fin k → E`; equals the orthogonal projection onto $\mathrm{span}(e)$ when `e` is
orthonormal. -/
noncomputable def orthoProjTuple {k : ℕ} (e : Fin k → E) (u : E) : E :=
  ∑ j : Fin k, ⟪u, e j⟫_ℝ • e j

/-- Definitional unfolding of `EuclideanGeometry.orthoProjTuple`. -/
theorem orthoProjTuple_def {k : ℕ} (e : Fin k → E) (u : E) :
    orthoProjTuple e u = ∑ j : Fin k, ⟪u, e j⟫_ℝ • e j := by rfl

private lemma inner_orthoProjTuple_basis {k : ℕ} {e : Fin k → E} (he : Orthonormal ℝ e)
    (u : E) (j : Fin k) : ⟪orthoProjTuple e u, e j⟫_ℝ = ⟪u, e j⟫_ℝ := by
  classical
  simp only [orthoProjTuple, sum_inner, real_inner_smul_left, orthonormal_iff_ite.mp he, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma inner_sub_orthoProjTuple_basis {k : ℕ} {e : Fin k → E} (he : Orthonormal ℝ e)
    (u : E) (j : Fin k) : ⟪u - orthoProjTuple e u, e j⟫_ℝ = 0 := by
  rw [inner_sub_left, inner_orthoProjTuple_basis he, sub_self]

private lemma inner_orthoProjTuple_eq_zero {k : ℕ} {e : Fin k → E} {v : E}
    (horth : ∀ j : Fin k, ⟪v, e j⟫_ℝ = 0) (u : E) : ⟪orthoProjTuple e u, v⟫_ℝ = 0 := by
  rw [orthoProjTuple, sum_inner]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [real_inner_smul_left, real_inner_comm v (e j), horth j, mul_zero]

private lemma inner_orthoProjTuple_orthoProjTuple {k : ℕ} {e : Fin k → E}
    (he : Orthonormal ℝ e) (u v : E) :
    ⟪orthoProjTuple e u, orthoProjTuple e v⟫_ℝ = ∑ j : Fin k, ⟪u, e j⟫_ℝ * ⟪v, e j⟫_ℝ := by
  conv_lhs => rhs; rw [orthoProjTuple]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right, inner_orthoProjTuple_basis he, mul_comm]

private lemma inner_orthoProjTuple_right {k : ℕ} {e : Fin k → E} (he : Orthonormal ℝ e)
    (u v : E) : ⟪u, orthoProjTuple e v⟫_ℝ = ⟪orthoProjTuple e u, orthoProjTuple e v⟫_ℝ := by
  rw [inner_orthoProjTuple_orthoProjTuple he]
  simp only [orthoProjTuple, inner_sum, real_inner_smul_right]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma inner_sub_orthoProjTuple_right {k : ℕ} {e : Fin k → E} (he : Orthonormal ℝ e)
    (u v : E) :
    ⟪u, v - orthoProjTuple e v⟫_ℝ = ⟪u, v⟫_ℝ - ⟪orthoProjTuple e u, orthoProjTuple e v⟫_ℝ := by
  rw [inner_sub_right, inner_orthoProjTuple_right he]

private lemma norm_sub_orthoProjTuple_sq {k : ℕ} {e : Fin k → E} (he : Orthonormal ℝ e) (u : E) :
    ‖u - orthoProjTuple e u‖ ^ 2 = ‖u‖ ^ 2 - ‖orthoProjTuple e u‖ ^ 2 := by
  have horth : ⟪u - orthoProjTuple e u, orthoProjTuple e u⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_orthoProjTuple_eq_zero (inner_sub_orthoProjTuple_basis he u) u
  have hadd := norm_add_sq_real (u - orthoProjTuple e u) (orthoProjTuple e u)
  rw [sub_add_cancel, horth] at hadd
  linarith

private lemma norm_sub_orthoProjTuple_le {k : ℕ} {e : Fin k → E} (he : Orthonormal ℝ e) (u : E) :
    ‖u - orthoProjTuple e u‖ ≤ ‖u‖ := by
  have hsq : ‖u - orthoProjTuple e u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sub_orthoProjTuple_sq he]; linarith [sq_nonneg ‖orthoProjTuple e u‖]
  nlinarith [norm_nonneg (u - orthoProjTuple e u), norm_nonneg u]

private lemma orthonormal_snoc {k : ℕ} {e : Fin k → E} {v : E} (he : Orthonormal ℝ e)
    (hv : ‖v‖ = 1) (horth : ∀ j : Fin k, ⟪v, e j⟫_ℝ = 0) :
    Orthonormal ℝ (Fin.snoc e v) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
  · simp [hv]
  · simp [Fin.snoc_last, Fin.snoc_castSucc, horth j₀, (Fin.castSucc_ne_last j₀).symm]
  · simp [Fin.snoc_last, Fin.snoc_castSucc, real_inner_comm, horth i₀, Fin.castSucc_ne_last i₀]
  · simpa [Fin.snoc_castSucc, Fin.castSucc_inj] using orthonormal_iff_ite.mp he i₀ j₀

private lemma orthonormal_snoc_inv_smul {k : ℕ} {e : Fin k → E} (he : Orthonormal ℝ e)
    {u : E} {r : ℝ} (hr : 0 < r) (hnorm : ‖u - orthoProjTuple e u‖ = r) :
    ‖r⁻¹ • (u - orthoProjTuple e u)‖ = 1 ∧
      (∀ j : Fin k, ⟪r⁻¹ • (u - orthoProjTuple e u), e j⟫_ℝ = 0) ∧
      Orthonormal ℝ (Fin.snoc e (r⁻¹ • (u - orthoProjTuple e u))) := by
  have hv : ‖r⁻¹ • (u - orthoProjTuple e u)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hnorm, inv_mul_cancel₀ hr.ne']
  have horth : ∀ j : Fin k, ⟪r⁻¹ • (u - orthoProjTuple e u), e j⟫_ℝ = 0 := fun j ↦ by
    rw [real_inner_smul_left, inner_sub_orthoProjTuple_basis he u j, mul_zero]
  exact ⟨hv, horth, orthonormal_snoc he hv horth⟩

/-- Polarization estimate for a centered $\delta$-rough isometric map $\psi$ on a bounded set
$s \subseteq E$ containing $0$ with $\psi(0) = 0$ and $\mathrm{diam}(s) \le M$ ($\delta \le M$):
with $\sigma = \sqrt{\delta M}$, every $x, y \in s$ satisfy $\|x\| \le M$,
$|\|\psi(x)\|^2 - \|x\|^2| \le 3 \sigma^2$, and
$|\langle \psi(x), \psi(y) \rangle - \langle x, y \rangle| \le 5 \sigma^2$. -/
theorem norm_sq_and_inner_sub_le {s : Set E} {ψ : E → E} {δ M : ℝ}
    (h0s : (0 : E) ∈ s) (hψ0 : ψ 0 = 0) (hδ : 0 ≤ δ) (hδM : δ ≤ M)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ M)
    (hψ : ∀ x ∈ s, ∀ y ∈ s, |‖ψ x - ψ y‖ - ‖x - y‖| ≤ δ) :
    let σ := Real.sqrt (δ * M)
    (∀ x ∈ s, ‖x‖ ≤ M) ∧
      (∀ x ∈ s, |‖ψ x‖ ^ 2 - ‖x‖ ^ 2| ≤ 3 * σ ^ 2) ∧
      (∀ x ∈ s, ∀ y ∈ s, |⟪ψ x, ψ y⟫_ℝ - ⟪x, y⟫_ℝ| ≤ 5 * σ ^ 2) := by
  intro σ
  have hM : 0 ≤ M := hδ.trans hδM
  have hσ2 : σ ^ 2 = δ * M := Real.sq_sqrt (mul_nonneg hδ hM)
  have hnorm_le : ∀ x ∈ s, ‖x‖ ≤ M := fun x hx ↦ by simpa using hdiam x hx 0 h0s
  have hdiff_sq : ∀ x ∈ s, ∀ y ∈ s, |‖ψ x - ψ y‖ ^ 2 - ‖x - y‖ ^ 2| ≤ 3 * σ ^ 2 := by
    intro x hx y hy
    have hd := hψ x hx y hy
    have hxy : ‖x - y‖ ≤ M := hdiam x hx y hy
    have hψxy : ‖ψ x - ψ y‖ ≤ 2 * M := by linarith [(abs_sub_le_iff.mp hd).1]
    calc |‖ψ x - ψ y‖ ^ 2 - ‖x - y‖ ^ 2|
        = |‖ψ x - ψ y‖ - ‖x - y‖| * (‖ψ x - ψ y‖ + ‖x - y‖) := by
          rw [show ‖ψ x - ψ y‖ ^ 2 - ‖x - y‖ ^ 2 =
            (‖ψ x - ψ y‖ - ‖x - y‖) * (‖ψ x - ψ y‖ + ‖x - y‖) by ring,
            abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      _ ≤ δ * (3 * M) := by gcongr; linarith
      _ = 3 * σ ^ 2 := by rw [hσ2]; ring
  have hself_sq : ∀ x ∈ s, |‖ψ x‖ ^ 2 - ‖x‖ ^ 2| ≤ 3 * σ ^ 2 := fun x hx ↦ by
    simpa [hψ0] using hdiff_sq x hx 0 h0s
  refine ⟨hnorm_le, hself_sq, fun x hx y hy ↦ ?_⟩
  have hpol : 2 * (⟪ψ x, ψ y⟫_ℝ - ⟪x, y⟫_ℝ) =
      (‖ψ x‖ ^ 2 - ‖x‖ ^ 2) + (‖ψ y‖ ^ 2 - ‖y‖ ^ 2) - (‖ψ x - ψ y‖ ^ 2 - ‖x - y‖ ^ 2) := by
    linarith [norm_sub_sq_real (ψ x) (ψ y), norm_sub_sq_real x y]
  have habs : 2 * |⟪ψ x, ψ y⟫_ℝ - ⟪x, y⟫_ℝ| ≤ 9 * σ ^ 2 := by
    have h := congrArg abs hpol
    rw [abs_mul, abs_of_pos (zero_lt_two' ℝ)] at h
    linarith [abs_sub (‖ψ x‖ ^ 2 - ‖x‖ ^ 2 + (‖ψ y‖ ^ 2 - ‖y‖ ^ 2))
      (‖ψ x - ψ y‖ ^ 2 - ‖x - y‖ ^ 2),
      abs_add_le (‖ψ x‖ ^ 2 - ‖x‖ ^ 2) (‖ψ y‖ ^ 2 - ‖y‖ ^ 2),
      hself_sq x hx, hself_sq y hy, hdiff_sq x hx y hy]
  nlinarith [sq_nonneg σ]

/-- Scale-cancellation inner-product error bound for orthonormal $k$-tuples `e, f : Fin k → E`:
if each scale $r_j > (5 + P_j) \sigma$ satisfies $|\langle x, e_j \rangle| \le 2 r_j$ and
$|\langle \psi(x), f_j \rangle - \langle x, e_j \rangle| r_j \le 6 (5 + P_j) \sigma^2$ on $s$,
then the projected inner products satisfy
$|\langle \Pi_f \psi(x), \Pi_f \psi(y) \rangle - \langle \Pi_e x, \Pi_e y \rangle| \le
P_k \sigma^2$. -/
theorem inner_orthoProjTuple_cancel_le {k : ℕ} {s : Set E} {ψ : E → E} {σ : ℝ}
    (hσ : 0 ≤ σ) {e f : Fin k → E} (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f) {r : Fin k → ℝ}
    (hr_scale : ∀ j : Fin k, (5 + (isometricApproxAux j.val : ℝ)) * σ < r j)
    (hr_bound : ∀ j : Fin k, ∀ x ∈ s, |⟪x, e j⟫_ℝ| ≤ 2 * r j)
    (hr_err : ∀ j : Fin k, ∀ x ∈ s,
      |⟪ψ x, f j⟫_ℝ - ⟪x, e j⟫_ℝ| * r j ≤ 6 * (5 + (isometricApproxAux j.val : ℝ)) * σ ^ 2)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    |⟪orthoProjTuple f (ψ x), orthoProjTuple f (ψ y)⟫_ℝ -
      ⟪orthoProjTuple e x, orthoProjTuple e y⟫_ℝ| ≤
        (isometricApproxAux k : ℝ) * σ ^ 2 := by
  rw [inner_orthoProjTuple_orthoProjTuple hf, inner_orthoProjTuple_orthoProjTuple he,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_step_eq_isometricApproxAux k σ]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set Pj : ℝ := (isometricApproxAux j.val : ℝ)
  set Bj : ℝ := 6 * (5 + Pj)
  set a := ⟪x, e j⟫_ℝ; set b := ⟪y, e j⟫_ℝ; set a' := ⟪ψ x, f j⟫_ℝ; set b' := ⟪ψ y, f j⟫_ℝ
  have hPj : 0 ≤ Pj := Nat.cast_nonneg _
  have hBj : 0 ≤ Bj := by positivity
  have hσ_lt_r : σ < r j := by nlinarith [hr_scale j]
  have hr_pos : 0 < r j := lt_of_le_of_lt hσ hσ_lt_r
  have hσ2_le_r2 : σ ^ 2 ≤ r j ^ 2 := by nlinarith
  have ha' : |a' - a| * r j ≤ Bj * σ ^ 2 := hr_err j x hx
  have hb' : |b' - b| * r j ≤ Bj * σ ^ 2 := hr_err j y hy
  have hterm1 : |a' - a| * |b| ≤ 2 * Bj * σ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (hr_bound j y hy) (abs_nonneg (a' - a))]
  have hterm2 : |a| * |b' - b| ≤ 2 * Bj * σ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right (hr_bound j x hx) (abs_nonneg (b' - b))]
  have hterm3 : |a' - a| * |b' - b| ≤ Bj ^ 2 * σ ^ 2 := by
    have hprod := mul_le_mul ha' hb' (by positivity) (by positivity)
    refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hr_pos)
    calc (|a' - a| * |b' - b|) * r j ^ 2
        = (|a' - a| * r j) * (|b' - b| * r j) := by ring
      _ ≤ Bj ^ 2 * σ ^ 2 * σ ^ 2 := by linarith
      _ ≤ (Bj ^ 2 * σ ^ 2) * r j ^ 2 := by gcongr
  have htri : |a' * b' - a * b| ≤ |a' - a| * |b| + |a| * |b' - b| + |a' - a| * |b' - b| := by
    rw [show a' * b' - a * b = (a' - a) * b + a * (b' - b) + (a' - a) * (b' - b) by ring]
    exact (abs_add_le _ _).trans (by
      gcongr
      · exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      · rw [abs_mul])
  linarith

private lemma centered_continue_step {k : ℕ} {s : Set E} {ψ : E → E} {M σ : ℝ}
    (h0s : (0 : E) ∈ s) (hσ : 0 ≤ σ) (hnorm_le : ∀ x ∈ s, ‖x‖ ≤ M)
    (hinner_err : ∀ x ∈ s, ∀ y ∈ s, |⟪ψ x, ψ y⟫_ℝ - ⟪x, y⟫_ℝ| ≤ 5 * σ ^ 2)
    {e f : Fin k → E} (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f) {r : Fin k → ℝ}
    (hr_scale : ∀ j : Fin k, (5 + (isometricApproxAux j.val : ℝ)) * σ < r j)
    (hr_bound : ∀ j : Fin k, ∀ x ∈ s, |⟪x, e j⟫_ℝ| ≤ 2 * r j)
    (hr_err : ∀ j : Fin k, ∀ x ∈ s,
      |⟪ψ x, f j⟫_ℝ - ⟪x, e j⟫_ℝ| * r j ≤ 6 * (5 + (isometricApproxAux j.val : ℝ)) * σ ^ 2)
    (hnot_stop : ¬ ∀ x ∈ s, ‖x - orthoProjTuple e x‖ ≤ 2 * (5 + (isometricApproxAux k : ℝ)) * σ) :
    ∃ (e' f' : Fin (k + 1) → E) (r' : Fin (k + 1) → ℝ),
      Orthonormal ℝ e' ∧ Orthonormal ℝ f' ∧
      (∀ j : Fin (k + 1), (5 + (isometricApproxAux j.val : ℝ)) * σ < r' j) ∧
      (∀ j : Fin (k + 1), ∀ x ∈ s, |⟪x, e' j⟫_ℝ| ≤ 2 * r' j) ∧
      (∀ j : Fin (k + 1), ∀ x ∈ s,
        |⟪ψ x, f' j⟫_ℝ - ⟪x, e' j⟫_ℝ| * r' j ≤
          6 * (5 + (isometricApproxAux j.val : ℝ)) * σ ^ 2) := by
  push Not at hnot_stop
  obtain ⟨x₁, hx₁, hx₁_gt⟩ := hnot_stop
  set P_k : ℝ := (isometricApproxAux k : ℝ)
  set C_k : ℝ := 5 + P_k
  set S_norm : Set ℝ := (fun x ↦ ‖x - orthoProjTuple e x‖) '' s
  have hPk_nonneg : 0 ≤ P_k := Nat.cast_nonneg _
  have hCk_ge : 5 ≤ C_k := by linarith
  have hS_ne : S_norm.Nonempty := ⟨‖(0 : E) - orthoProjTuple e 0‖, 0, h0s, rfl⟩
  have hS_bdd : BddAbove S_norm := ⟨M, by
    rintro _ ⟨x, hx, rfl⟩; exact (norm_sub_orthoProjTuple_le he x).trans (hnorm_le x hx)⟩
  set h := sSup S_norm
  have hh_gt : 2 * C_k * σ < h := hx₁_gt.trans_le (le_csSup hS_bdd ⟨x₁, hx₁, rfl⟩)
  have hh_pos : 0 < h := lt_of_le_of_lt (by positivity) hh_gt
  obtain ⟨_, ⟨v, hv, rfl⟩, hv_gt⟩ := exists_lt_of_lt_csSup hS_ne (half_lt_self hh_pos)
  set r_k := ‖v - orthoProjTuple e v‖
  have hrk_scale : C_k * σ < r_k := by linarith
  have hrk_pos : 0 < r_k := lt_of_le_of_lt (by positivity) hrk_scale
  have hall_le_2rk : ∀ x ∈ s, ‖x - orthoProjTuple e x‖ ≤ 2 * r_k := fun x hx ↦ by
    linarith [le_csSup hS_bdd ⟨x, hx, rfl⟩]
  set e_k : E := r_k⁻¹ • (v - orthoProjTuple e v)
  obtain ⟨hek_norm, hek_orth, he'⟩ := orthonormal_snoc_inv_smul he hrk_pos rfl
  have hx_ek_eq : ∀ x : E, ⟪x, e_k⟫_ℝ = ⟪x - orthoProjTuple e x, e_k⟫_ℝ := fun x ↦ by
    rw [inner_sub_left, inner_orthoProjTuple_eq_zero hek_orth x, sub_zero]
  have hrk_bound : ∀ x ∈ s, |⟪x, e_k⟫_ℝ| ≤ 2 * r_k := fun x hx ↦ by
    rw [hx_ek_eq x]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hek_norm, mul_one]; exact hall_le_2rk x hx)
  have hrk_inner_eq : ∀ x : E,
      r_k * ⟪x, e_k⟫_ℝ = ⟪x, v⟫_ℝ - ⟪orthoProjTuple e x, orthoProjTuple e v⟫_ℝ := fun x ↦ by
    rw [real_inner_smul_right, mul_inv_cancel_left₀ hrk_pos.ne',
      inner_sub_orthoProjTuple_right he x v]
  set w : E := ψ v - orthoProjTuple f (ψ v)
  have hw_diff : ∀ x ∈ s, |⟪ψ x, w⟫_ℝ - r_k * ⟪x, e_k⟫_ℝ| ≤ C_k * σ ^ 2 := fun x hx ↦ by
    rw [inner_sub_orthoProjTuple_right hf (ψ x) (ψ v), hrk_inner_eq x,
      show (⟪ψ x, ψ v⟫_ℝ - ⟪orthoProjTuple f (ψ x), orthoProjTuple f (ψ v)⟫_ℝ) -
          (⟪x, v⟫_ℝ - ⟪orthoProjTuple e x, orthoProjTuple e v⟫_ℝ) =
        (⟪ψ x, ψ v⟫_ℝ - ⟪x, v⟫_ℝ) -
          (⟪orthoProjTuple f (ψ x), orthoProjTuple f (ψ v)⟫_ℝ -
            ⟪orthoProjTuple e x, orthoProjTuple e v⟫_ℝ) by ring]
    refine (abs_sub _ _).trans ?_
    linarith [hinner_err x hx v hv,
      inner_orthoProjTuple_cancel_le hσ he hf hr_scale hr_bound hr_err hx hv]
  have hw_sq_diff : |‖w‖ ^ 2 - r_k ^ 2| ≤ C_k * σ ^ 2 := by
    have hψv_w : ⟪ψ v, w⟫_ℝ = ‖w‖ ^ 2 := by
      have horth_w := inner_orthoProjTuple_eq_zero (inner_sub_orthoProjTuple_basis hf (ψ v)) (ψ v)
      nth_rw 1 [show ψ v = w + orthoProjTuple f (ψ v) from (sub_add_cancel _ _).symm]
      rw [inner_add_left, real_inner_self_eq_norm_sq, horth_w, add_zero]
    have hv_ek : r_k * ⟪v, e_k⟫_ℝ = r_k ^ 2 := by
      rw [hx_ek_eq v, real_inner_smul_right, real_inner_self_eq_norm_sq,
        mul_inv_cancel_left₀ hrk_pos.ne']
    simpa only [hψv_w, hv_ek] using hw_diff v hv
  have h2Ck_lt : 2 * C_k * σ ^ 2 < r_k ^ 2 := by
    have hCk_σ_nonneg : 0 ≤ C_k * σ := by positivity
    have hsq_lt : (C_k * σ) ^ 2 < r_k ^ 2 := by nlinarith
    nlinarith [sq_nonneg σ]
  have hw_gt_half : r_k / 2 < ‖w‖ := by
    have hlow : (r_k / 2) ^ 2 < ‖w‖ ^ 2 := by
      nlinarith [(abs_le.mp hw_sq_diff).1, h2Ck_lt, sq_pos_of_pos hrk_pos]
    nlinarith [norm_nonneg w]
  have hw_pos : 0 < ‖w‖ := lt_trans (half_pos hrk_pos) hw_gt_half
  have hw_norm_diff : |‖w‖ - r_k| * r_k ≤ C_k * σ ^ 2 := by
    calc |‖w‖ - r_k| * r_k
        ≤ |‖w‖ - r_k| * (‖w‖ + r_k) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg w)) (abs_nonneg _)
      _ = |‖w‖ ^ 2 - r_k ^ 2| := by
          rw [show ‖w‖ ^ 2 - r_k ^ 2 = (‖w‖ - r_k) * (‖w‖ + r_k) by ring, abs_mul,
            abs_of_pos (add_pos hw_pos hrk_pos)]
      _ ≤ C_k * σ ^ 2 := hw_sq_diff
  set f_k : E := ‖w‖⁻¹ • w
  obtain ⟨_, _, hf'⟩ := orthonormal_snoc_inv_smul hf hw_pos rfl
  have hrk_err : ∀ x ∈ s, |⟪ψ x, f_k⟫_ℝ - ⟪x, e_k⟫_ℝ| * r_k ≤ 6 * C_k * σ ^ 2 := fun x hx ↦ by
    have hident : ‖w‖ * (⟪ψ x, f_k⟫_ℝ - ⟪x, e_k⟫_ℝ) =
        (⟪ψ x, w⟫_ℝ - r_k * ⟪x, e_k⟫_ℝ) + (r_k - ‖w‖) * ⟪x, e_k⟫_ℝ := by
      have hw_mul : ‖w‖ * ⟪ψ x, f_k⟫_ℝ = ⟪ψ x, w⟫_ℝ := by
        rw [real_inner_smul_right, mul_inv_cancel_left₀ hw_pos.ne']
      linarith
    have hprod_le : ‖w‖ * (|⟪ψ x, f_k⟫_ℝ - ⟪x, e_k⟫_ℝ| * r_k) ≤ 3 * C_k * σ ^ 2 * r_k := by
      have habs := congrArg abs hident
      rw [abs_mul, abs_of_pos hw_pos] at habs
      have htri : |⟪ψ x, w⟫_ℝ - r_k * ⟪x, e_k⟫_ℝ + (r_k - ‖w‖) * ⟪x, e_k⟫_ℝ| ≤
          |⟪ψ x, w⟫_ℝ - r_k * ⟪x, e_k⟫_ℝ| + |‖w‖ - r_k| * |⟪x, e_k⟫_ℝ| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_sub_comm r_k ‖w‖])
      have h1 := mul_le_mul_of_nonneg_right (habs.le.trans htri) hrk_pos.le
      have h2 := mul_le_mul hw_norm_diff (hrk_bound x hx) (abs_nonneg _) (by positivity)
      have h3 := mul_le_mul_of_nonneg_right (hw_diff x hx) hrk_pos.le
      linarith
    have hlow_mul := mul_le_mul_of_nonneg_right hw_gt_half.le
      (show 0 ≤ |⟪ψ x, f_k⟫_ℝ - ⟪x, e_k⟫_ℝ| * r_k by positivity)
    have hcomb : (|⟪ψ x, f_k⟫_ℝ - ⟪x, e_k⟫_ℝ| * r_k) * (r_k / 2) ≤
        (6 * C_k * σ ^ 2) * (r_k / 2) := by linarith
    exact le_of_mul_le_mul_right hcomb (half_pos hrk_pos)
  exact ⟨Fin.snoc e e_k, Fin.snoc f f_k, Fin.snoc r r_k, he', hf',
    fun j ↦ Fin.lastCases (by simpa [C_k, P_k] using hrk_scale)
      (fun j₀ ↦ by simpa [Fin.snoc_castSucc] using hr_scale j₀) j,
    fun j x hx ↦ Fin.lastCases (by simpa using hrk_bound x hx)
      (fun j₀ ↦ by simpa [Fin.snoc_castSucc] using hr_bound j₀ x hx) j,
    fun j x hx ↦ Fin.lastCases (by simpa [C_k, P_k] using hrk_err x hx)
      (fun j₀ ↦ by simpa [Fin.snoc_castSucc] using hr_err j₀ x hx) j⟩

section FiniteDimHelpers

variable [FiniteDimensional ℝ E]

private lemma exists_orthonormalBasis_extend_castLE {k d : ℕ} (hk : k ≤ d)
    (hd : Module.finrank ℝ E = d) {e : Fin k → E} (he : Orthonormal ℝ e) :
    ∃ b : OrthonormalBasis (Fin d) ℝ E, ∀ j : Fin k, b (Fin.castLE hk j) = e j := by
  let S : Set (Fin d) := {i : Fin d | i.val < k}
  let v : Fin d → E := fun i ↦ if hi : i.val < k then e ⟨i.val, hi⟩ else 0
  let eqv : S ≃ Fin k :=
    { toFun := fun i ↦ ⟨i.val.val, i.property⟩
      invFun := fun j ↦ ⟨Fin.castLE hk j, j.isLt⟩
      left_inv := fun i ↦ by ext; rfl
      right_inv := fun j ↦ by ext; rfl }
  have hdom : S.domRestrict v = e ∘ eqv := by
    ext ⟨i, hi⟩
    dsimp only [Set.domRestrict, v, eqv, Function.comp_apply]
    split_ifs with h
    · rfl
    · exact (h hi).elim
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp [hd]) (hdom ▸ he.comp _ eqv.injective)
  exact ⟨b, fun j ↦ by simpa [v, j.isLt] using hb (Fin.castLE hk j) j.isLt⟩

private lemma exists_linearIsometryEquiv_extend {k d : ℕ} (hk : k ≤ d)
    (hd : Module.finrank ℝ E = d) {e f : Fin k → E}
    (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ j : Fin k, U (e j) = f j := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_extend_castLE hk hd he
  obtain ⟨b', hb'⟩ := exists_orthonormalBasis_extend_castLE hk hd hf
  refine ⟨b.equiv b' (Equiv.refl (Fin d)), fun j ↦ ?_⟩
  rw [← hb j, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, hb' j]

private lemma sub_orthoProjTuple_eq_zero_of_finrank_eq {d : ℕ} (hd : Module.finrank ℝ E = d)
    {e : Fin d → E} (he : Orthonormal ℝ e) (u : E) :
    u - orthoProjTuple e u = 0 := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_extend_castLE le_rfl hd he
  have hbe : ∀ j : Fin d, e j = b j := fun j ↦ (hb j).symm
  have hsum : orthoProjTuple e u = u := by
    simp only [orthoProjTuple, hbe]
    simpa [OrthonormalBasis.repr_apply_apply, real_inner_comm] using b.sum_repr u
  rw [hsum, sub_self]

private lemma centered_stop_bound {k d : ℕ} (hk : k ≤ d) (hd : Module.finrank ℝ E = d)
    {s : Set E} {ψ : E → E} {σ : ℝ} (hσ : 0 ≤ σ)
    (hself_sq : ∀ x ∈ s, |‖ψ x‖ ^ 2 - ‖x‖ ^ 2| ≤ 3 * σ ^ 2)
    {e f : Fin k → E} (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f) {r : Fin k → ℝ}
    (hr_scale : ∀ j : Fin k, (5 + (isometricApproxAux j.val : ℝ)) * σ < r j)
    (hr_bound : ∀ j : Fin k, ∀ x ∈ s, |⟪x, e j⟫_ℝ| ≤ 2 * r j)
    (hr_err : ∀ j : Fin k, ∀ x ∈ s,
      |⟪ψ x, f j⟫_ℝ - ⟪x, e j⟫_ℝ| * r j ≤ 6 * (5 + (isometricApproxAux j.val : ℝ)) * σ ^ 2)
    (hstop : ∀ x ∈ s, ‖x - orthoProjTuple e x‖ ≤ 2 * (5 + (isometricApproxAux k : ℝ)) * σ) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ x ∈ s, ‖U x - ψ x‖ ≤ isometricApproxConst d * σ := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_extend hk hd he hf
  refine ⟨U, fun x hx ↦ ?_⟩
  set P_k : ℝ := (isometricApproxAux k : ℝ)
  set C_k : ℝ := 5 + P_k
  have hPk_nonneg : 0 ≤ P_k := Nat.cast_nonneg _
  have hCk_ge : 5 ≤ C_k := by linarith
  have h1 : ‖U (x - orthoProjTuple e x)‖ ≤ 2 * C_k * σ := (U.norm_map _).trans_le (hstop x hx)
  have h2 : ‖U (orthoProjTuple e x) - orthoProjTuple f (ψ x)‖ ≤ P_k * σ := by
    have hUp : U (orthoProjTuple e x) = ∑ j : Fin k, ⟪x, e j⟫_ℝ • f j := by
      simp only [orthoProjTuple, map_sum, map_smul, hU]
    rw [hUp, orthoProjTuple, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hsum_le : (∑ j : Fin k, ‖⟪x, e j⟫_ℝ • f j - ⟪ψ x, f j⟫_ℝ • f j‖) ≤
        ∑ j : Fin k,
          (4 * (6 * (5 + (isometricApproxAux j.val : ℝ))) +
            (6 * (5 + (isometricApproxAux j.val : ℝ))) ^ 2) * σ := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, hf.1 j, mul_one, abs_sub_comm]
      set Bj : ℝ := 6 * (5 + (isometricApproxAux j.val : ℝ))
      have hPj : 0 ≤ (isometricApproxAux j.val : ℝ) := Nat.cast_nonneg _
      have hBj : 0 ≤ Bj := by positivity
      have hσ_lt_r : σ < r j := by nlinarith [hr_scale j]
      have hr_pos : 0 < r j := lt_of_le_of_lt hσ hσ_lt_r
      have herr_mul : |⟪ψ x, f j⟫_ℝ - ⟪x, e j⟫_ℝ| * r j ≤ (Bj * σ) * r j :=
        (hr_err j x hx).trans (by
          rw [show Bj * σ ^ 2 = (Bj * σ) * σ by ring]
          exact mul_le_mul_of_nonneg_left hσ_lt_r.le (by positivity))
      have herr := le_of_mul_le_mul_right herr_mul hr_pos
      nlinarith [sq_nonneg Bj]
    have hsum1 := sum_step_eq_isometricApproxAux k 1
    simp only [one_pow, mul_one] at hsum1
    exact hsum_le.trans_eq (by rw [← Finset.sum_mul, hsum1])
  have h3 : ‖orthoProjTuple f (ψ x) - ψ x‖ ≤ 3 * C_k * σ := by
    rw [norm_sub_rev]
    have hpyth1 := norm_sub_orthoProjTuple_sq hf (ψ x)
    have hpyth2 := norm_sub_orthoProjTuple_sq he x
    have hnorm_p : ‖orthoProjTuple e x‖ ^ 2 - ‖orthoProjTuple f (ψ x)‖ ^ 2 ≤ P_k * σ ^ 2 := by
      have hc := inner_orthoProjTuple_cancel_le hσ he hf hr_scale hr_bound hr_err hx hx
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hc
      linarith [(abs_le.mp hc).1]
    have hψ_sq := (abs_le.mp (hself_sq x hx)).2
    have hx_orth_sq : ‖x - orthoProjTuple e x‖ ^ 2 ≤ (2 * C_k * σ) ^ 2 := by
      gcongr; exact hstop x hx
    have hsq : ‖ψ x - orthoProjTuple f (ψ x)‖ ^ 2 ≤ (3 * C_k * σ) ^ 2 := by
      nlinarith [sq_nonneg σ]
    nlinarith [norm_nonneg (ψ x - orthoProjTuple f (ψ x)), show 0 ≤ 3 * C_k * σ by positivity]
  have htri : ‖U x - ψ x‖ ≤
      ‖U (x - orthoProjTuple e x)‖ + ‖U (orthoProjTuple e x) - orthoProjTuple f (ψ x)‖ +
        ‖orthoProjTuple f (ψ x) - ψ x‖ := by
    rw [show U x - ψ x =
      U (x - orthoProjTuple e x) + (U (orthoProjTuple e x) - orthoProjTuple f (ψ x)) +
        (orthoProjTuple f (ψ x) - ψ x) by rw [map_sub]; abel]
    exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have hmono : P_k ≤ (isometricApproxAux d : ℝ) :=
    Nat.cast_le.mpr (isometricApproxAux_mono hk)
  rw [isometricApproxConst_def]
  nlinarith

private lemma centered_inductive_loop {d : ℕ} (hd : Module.finrank ℝ E = d)
    {s : Set E} {ψ : E → E} {M σ : ℝ} (h0s : (0 : E) ∈ s) (hσ : 0 ≤ σ)
    (hnorm_le : ∀ x ∈ s, ‖x‖ ≤ M)
    (hself_sq : ∀ x ∈ s, |‖ψ x‖ ^ 2 - ‖x‖ ^ 2| ≤ 3 * σ ^ 2)
    (hinner_err : ∀ x ∈ s, ∀ y ∈ s, |⟪ψ x, ψ y⟫_ℝ - ⟪x, y⟫_ℝ| ≤ 5 * σ ^ 2) :
    ∀ (rem k : ℕ), k + rem = d → ∀ {e f : Fin k → E}, Orthonormal ℝ e →
      Orthonormal ℝ f → ∀ {r : Fin k → ℝ},
      (∀ j : Fin k, (5 + (isometricApproxAux j.val : ℝ)) * σ < r j) →
      (∀ j : Fin k, ∀ x ∈ s, |⟪x, e j⟫_ℝ| ≤ 2 * r j) →
      (∀ j : Fin k, ∀ x ∈ s,
        |⟪ψ x, f j⟫_ℝ - ⟪x, e j⟫_ℝ| * r j ≤ 6 * (5 + (isometricApproxAux j.val : ℝ)) * σ ^ 2) →
      ∃ U : E ≃ₗᵢ[ℝ] E, ∀ x ∈ s, ‖U x - ψ x‖ ≤ isometricApproxConst d * σ := by
  intro rem
  induction rem with
  | zero =>
    intro k hk e f he hf r hr_scale hr_bound hr_err
    subst hk
    refine centered_stop_bound le_rfl hd hσ hself_sq he hf hr_scale hr_bound hr_err fun x _ ↦ ?_
    rw [sub_orthoProjTuple_eq_zero_of_finrank_eq hd he x, norm_zero]; positivity
  | succ rem ih =>
    intro k hk e f he hf r hr_scale hr_bound hr_err
    by_cases hstop : ∀ x ∈ s, ‖x - orthoProjTuple e x‖ ≤ 2 * (5 + (isometricApproxAux k : ℝ)) * σ
    · exact centered_stop_bound (by omega) hd hσ hself_sq he hf hr_scale hr_bound hr_err hstop
    · obtain ⟨e', f', r', he', hf', hr'_scale, hr'_bound, hr'_err⟩ :=
        centered_continue_step h0s hσ hnorm_le hinner_err he hf hr_scale hr_bound hr_err hstop
      exact ih (k + 1) (by omega) he' hf' hr'_scale hr'_bound hr'_err

end FiniteDimHelpers

end OrthoHelpers

/-! ### The Alestalo–Trotsenko–Väisälä isometric approximation theorem -/

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Alestalo–Trotsenko–Väisälä Isometric Approximation Theorem** (affine isometry form):
for any bounded subset $s \subseteq E$ of diameter at most $M$ in a finite-dimensional real inner
product space $E$, any $0 \le \delta \le M$, and any map $\psi : E \to E$ distorting pairwise
distances on $s$ by at most $\delta$, there exists a global surjective affine isometry
$T : E \simeq_{\mathrm{ai}} E$ such that
$\|T(x) - \psi(x)\| \le a_{\dim E} \sqrt{\delta M}$ for all $x \in s$. -/
theorem exists_affineIsometryEquiv_approx_of_roughIsometricOn
    {s : Set E} {ψ : E → E} {δ M : ℝ}
    (hδ : 0 ≤ δ) (hδM : δ ≤ M) (hbdd : Bornology.IsBounded s) (hdiam : Metric.diam s ≤ M)
    (hψ : ∀ x ∈ s, ∀ y ∈ s, |‖ψ x - ψ y‖ - ‖x - y‖| ≤ δ) :
    ∃ T : E ≃ᵃⁱ[ℝ] E, ∀ x ∈ s,
      ‖T x - ψ x‖ ≤ isometricApproxConst (Module.finrank ℝ E) * Real.sqrt (δ * M) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨AffineIsometryEquiv.refl ℝ E, by simp⟩
  · set s' : Set E := (fun x ↦ x - x₀) '' s
    set ψ' : E → E := fun z ↦ ψ (z + x₀) - ψ x₀
    have h0s' : (0 : E) ∈ s' := ⟨x₀, hx₀, sub_self x₀⟩
    have hψ'0 : ψ' 0 = 0 := by simp [ψ']
    have hdiam' : ∀ x' ∈ s', ∀ y' ∈ s', ‖x' - y'‖ ≤ M := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem hbdd hx hy).trans hdiam
    have hψ' : ∀ x' ∈ s', ∀ y' ∈ s', |‖ψ' x' - ψ' y'‖ - ‖x' - y'‖| ≤ δ := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      simpa only [ψ', sub_add_cancel, sub_sub_sub_cancel_right] using hψ x hx y hy
    obtain ⟨hnorm_le, hself_sq, hinner_err⟩ :=
      norm_sq_and_inner_sub_le h0s' hψ'0 hδ hδM hdiam' hψ'
    obtain ⟨U, hU⟩ := centered_inductive_loop (d := Module.finrank ℝ E) rfl
      h0s' (Real.sqrt_nonneg _) hnorm_le hself_sq hinner_err (Module.finrank ℝ E) 0
      (Nat.zero_add _) (e := Fin.elim0) (f := Fin.elim0)
      (orthonormal_iff_ite.mpr fun i ↦ i.elim0) (orthonormal_iff_ite.mpr fun i ↦ i.elim0)
      (r := Fin.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0)
    let T : E ≃ᵃⁱ[ℝ] E :=
      ((AffineIsometryEquiv.vaddConst ℝ (-x₀)).trans U.toAffineIsometryEquiv).trans
        (AffineIsometryEquiv.vaddConst ℝ (ψ x₀))
    refine ⟨T, fun x hx ↦ ?_⟩
    have hTx : T x = U (x - x₀) + ψ x₀ := by
      simp [T, vadd_eq_add, add_comm, sub_eq_add_neg]
    rw [show T x - ψ x = U (x - x₀) - ψ' (x - x₀) by
      rw [hTx]; simp only [ψ', sub_add_cancel]; abel]
    exact hU (x - x₀) ⟨x, hx, rfl⟩

/-- **Alestalo–Trotsenko–Väisälä Isometric Approximation Theorem**:
for any bounded subset $s \subseteq E$ of diameter at most $M$ in a finite-dimensional real inner
product space $E$, any $0 \le \delta \le M$, and any map $\psi : E \to E$ satisfying
$|\|\psi(x) - \psi(y)\| - \|x - y\|| \le \delta$ on $s$, there exists a global surjective isometry
$T : E \simeq_{\mathrm{i}} E$ such that
$\|T(x) - \psi(x)\| \le a_{\dim E} \sqrt{\delta M}$ for all $x \in s$. -/
theorem exists_isometryEquiv_approx_of_roughIsometricOn
    {s : Set E} {ψ : E → E} {δ M : ℝ}
    (hδ : 0 ≤ δ) (hδM : δ ≤ M) (hbdd : Bornology.IsBounded s) (hdiam : Metric.diam s ≤ M)
    (hψ : ∀ x ∈ s, ∀ y ∈ s, |‖ψ x - ψ y‖ - ‖x - y‖| ≤ δ) :
    ∃ T : E ≃ᵢ E, ∀ x ∈ s,
      ‖T x - ψ x‖ ≤ isometricApproxConst (Module.finrank ℝ E) * Real.sqrt (δ * M) := by
  obtain ⟨T, hT⟩ := exists_affineIsometryEquiv_approx_of_roughIsometricOn hδ hδM hbdd hdiam hψ
  exact ⟨T.toIsometryEquiv, hT⟩

/-- Subtype-domain specialization of the Alestalo–Trotsenko–Väisälä isometric approximation
theorem for a map $\psi : s \to E$ defined only on $s \subseteq E$. -/
theorem exists_isometryEquiv_subtype_approx
    {s : Set E} {ψ : s → E} {δ M : ℝ}
    (hδ : 0 ≤ δ) (hδM : δ ≤ M) (hbdd : Bornology.IsBounded s) (hdiam : Metric.diam s ≤ M)
    (hψ : ∀ x y : s, |‖ψ x - ψ y‖ - ‖(x : E) - (y : E)‖| ≤ δ) :
    ∃ T : E ≃ᵢ E, ∀ x : s,
      ‖T x - ψ x‖ ≤ isometricApproxConst (Module.finrank ℝ E) * Real.sqrt (δ * M) := by
  classical
  let ψ_ext : E → E := fun x ↦ if hx : x ∈ s then ψ ⟨x, hx⟩ else 0
  obtain ⟨T, hT⟩ := exists_isometryEquiv_approx_of_roughIsometricOn (ψ := ψ_ext)
    hδ hδM hbdd hdiam fun x hx y hy ↦ by
      simpa only [ψ_ext, hx, hy, ↓reduceDIte] using hψ ⟨x, hx⟩ ⟨y, hy⟩
  exact ⟨T, fun ⟨x, hx⟩ ↦ by simpa only [ψ_ext, hx, ↓reduceDIte] using hT x hx⟩

/-- Metric-distance formulation of the Alestalo–Trotsenko–Väisälä isometric approximation theorem
for subtype maps $\psi : s \to E$. -/
theorem exists_isometryEquiv_dist_le_sqrt_mul
    {s : Set E} {ψ : s → E} {δ M : ℝ}
    (hδ : 0 ≤ δ) (hδM : δ ≤ M) (hbdd : Bornology.IsBounded s) (hdiam : Metric.diam s ≤ M)
    (hψ : ∀ x y : s, |dist (ψ x) (ψ y) - dist (x : E) (y : E)| ≤ δ) :
    ∃ T : E ≃ᵢ E, ∀ x : s,
      dist (T x) (ψ x) ≤ isometricApproxConst (Module.finrank ℝ E) * Real.sqrt (δ * M) := by
  simp_rw [dist_eq_norm] at hψ ⊢
  exact exists_isometryEquiv_subtype_approx hδ hδM hbdd hdiam hψ

/-- Isometric approximation for a $\delta$-rough isometric embedding
`Metric.IsRoughIsometricEmbedding δ ψ` from a bounded subset $s \subseteq E$ of diameter at most
$M \ge \delta$ into $E$. -/
theorem exists_isometryEquiv_of_isRoughIsometricEmbedding
    {s : Set E} {ψ : s → E} {δ M : ℝ}
    (hδM : δ ≤ M) (hbdd : Bornology.IsBounded s) (hdiam : Metric.diam s ≤ M)
    (hψ : Metric.IsRoughIsometricEmbedding δ ψ) :
    ∃ T : E ≃ᵢ E, ∀ x : s,
      dist (T x) (ψ x) ≤ isometricApproxConst (Module.finrank ℝ E) * Real.sqrt (δ * M) := by
  obtain ⟨hδ, habs⟩ := Metric.isRoughIsometricEmbedding_iff_abs.mp hψ
  exact exists_isometryEquiv_dist_le_sqrt_mul hδ hδM hbdd hdiam habs

/-- Unrestricted-scale corollary of the Alestalo–Trotsenko–Väisälä theorem: for arbitrary
$\delta \ge 0$ and $M \ge 0$ (without assuming $\delta \le M$), every $\delta$-rough isometric map
$\psi : E \to E$ on a bounded set $s \subseteq E$ with $\mathrm{diam}(s) \le M$ is approximated
within $a_{\dim E} \sqrt{\delta M} + \delta$ by a global surjective isometry
$T : E \simeq_{\mathrm{i}} E$. -/
theorem exists_isometryEquiv_approx_add_of_roughIsometricOn
    {s : Set E} {ψ : E → E} {δ M : ℝ}
    (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hbdd : Bornology.IsBounded s) (hdiam : Metric.diam s ≤ M)
    (hψ : ∀ x ∈ s, ∀ y ∈ s, |‖ψ x - ψ y‖ - ‖x - y‖| ≤ δ) :
    ∃ T : E ≃ᵢ E, ∀ x ∈ s,
      ‖T x - ψ x‖ ≤ isometricApproxConst (Module.finrank ℝ E) * Real.sqrt (δ * M) + δ := by
  rcases le_or_gt δ M with hδM | hMδ
  · obtain ⟨T, hT⟩ := exists_isometryEquiv_approx_of_roughIsometricOn hδ hδM hbdd hdiam hψ
    exact ⟨T, fun x hx ↦ (hT x hx).trans (le_add_of_nonneg_right hδ)⟩
  · rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨IsometryEquiv.refl E, by simp⟩
    · refine ⟨IsometryEquiv.addRight (ψ x₀ - x₀), fun x hx ↦ ?_⟩
      have hx_dist : ‖x - x₀‖ ≤ M :=
        dist_eq_norm x x₀ ▸ (Metric.dist_le_diam_of_mem hbdd hx hx₀).trans hdiam
      have hψ_dist : ‖ψ x - ψ x₀‖ ≤ M + δ := by
        linarith [(abs_sub_le_iff.mp (hψ x hx x₀ hx₀)).1]
      have hM_le_sqrt : M ≤ Real.sqrt (δ * M) :=
        (Real.sqrt_sq hM).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
      have htri : ‖IsometryEquiv.addRight (ψ x₀ - x₀) x - ψ x‖ ≤ 2 * M + δ := by
        rw [show IsometryEquiv.addRight (ψ x₀ - x₀) x - ψ x = (x - x₀) - (ψ x - ψ x₀) by
          simp only [IsometryEquiv.addRight_apply]; abel]
        exact (norm_sub_le _ _).trans (by linarith)
      nlinarith [twentyFive_le_isometricApproxConst (Module.finrank ℝ E),
        Real.sqrt_nonneg (δ * M)]

end MainTheorems

/-! ### Specializations to `EuclideanSpace ℝ (Fin n)` -/

section EuclideanSpace

/-- **Alestalo–Trotsenko–Väisälä Isometric Approximation Theorem** on $\mathbb{R}^n$
(`EuclideanSpace ℝ (Fin n)`) for ambient maps $\psi : \mathbb{R}^n \to \mathbb{R}^n$. -/
theorem exists_isometryEquiv_euclideanSpace_approx {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {δ M : ℝ}
    (hδ : 0 ≤ δ) (hδM : δ ≤ M) (hbdd : Bornology.IsBounded s) (hdiam : Metric.diam s ≤ M)
    (hψ : ∀ x ∈ s, ∀ y ∈ s, |‖ψ x - ψ y‖ - ‖x - y‖| ≤ δ) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n), ∀ x ∈ s,
      ‖T x - ψ x‖ ≤ isometricApproxConst n * Real.sqrt (δ * M) := by
  simpa only [finrank_euclideanSpace_fin] using
    exists_isometryEquiv_approx_of_roughIsometricOn hδ hδM hbdd hdiam hψ

/-- **Alestalo–Trotsenko–Väisälä Isometric Approximation Theorem** on $\mathbb{R}^n$
(`EuclideanSpace ℝ (Fin n)`) for subtype maps $\psi : s \to \mathbb{R}^n$ (norm form). -/
theorem exists_isometryEquiv_euclideanSpace_subtype_approx {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {ψ : s → EuclideanSpace ℝ (Fin n)} {δ M : ℝ}
    (hδ : 0 ≤ δ) (hδM : δ ≤ M) (hbdd : Bornology.IsBounded s) (hdiam : Metric.diam s ≤ M)
    (hψ : ∀ x y : s,
      |‖ψ x - ψ y‖ - ‖(x : EuclideanSpace ℝ (Fin n)) - (y : EuclideanSpace ℝ (Fin n))‖| ≤ δ) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n), ∀ x : s,
      ‖T x - ψ x‖ ≤ isometricApproxConst n * Real.sqrt (δ * M) := by
  simpa only [finrank_euclideanSpace_fin] using
    exists_isometryEquiv_subtype_approx hδ hδM hbdd hdiam hψ

/-- **Alestalo–Trotsenko–Väisälä Isometric Approximation Theorem** on $\mathbb{R}^n$
(`EuclideanSpace ℝ (Fin n)`) for subtype maps $\psi : s \to \mathbb{R}^n$ (metric `dist` form). -/
theorem exists_isometryEquiv_euclideanSpace_dist_le_sqrt_mul {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {ψ : s → EuclideanSpace ℝ (Fin n)} {δ M : ℝ}
    (hδ : 0 ≤ δ) (hδM : δ ≤ M) (hbdd : Bornology.IsBounded s) (hdiam : Metric.diam s ≤ M)
    (hψ : ∀ x y : s,
      |dist (ψ x) (ψ y) - dist (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n))| ≤ δ) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n), ∀ x : s,
      dist (T x) (ψ x) ≤ isometricApproxConst n * Real.sqrt (δ * M) := by
  simpa only [finrank_euclideanSpace_fin] using
    exists_isometryEquiv_dist_le_sqrt_mul hδ hδM hbdd hdiam hψ

end EuclideanSpace

/-! ### Exact isometric extension ($\delta = 0$) on arbitrary subsets -/

section ExactExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exact_centered_stop {k d : ℕ} (hk : k ≤ d) (hd : Module.finrank ℝ E = d)
    {s : Set E} {ψ : E → E} (hnorm_eq : ∀ x ∈ s, ‖ψ x‖ = ‖x‖)
    {e f : Fin k → E} (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    (hcoord : ∀ j : Fin k, ∀ x ∈ s, ⟪ψ x, f j⟫_ℝ = ⟪x, e j⟫_ℝ)
    (hspan : ∀ x ∈ s, x - orthoProjTuple e x = 0) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ x ∈ s, U x = ψ x := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_extend hk hd he hf
  refine ⟨U, fun x hx ↦ ?_⟩
  have hUx : U x = orthoProjTuple f (ψ x) := by
    nth_rw 1 [sub_eq_zero.mp (hspan x hx)]
    simp only [orthoProjTuple, map_sum, map_smul, hU, hcoord _ x hx]
  have hψx_norm_sq : ‖ψ x - orthoProjTuple f (ψ x)‖ ^ 2 = 0 := by
    rw [norm_sub_orthoProjTuple_sq hf, hnorm_eq x hx,
      ← real_inner_self_eq_norm_sq (orthoProjTuple f (ψ x)),
      inner_orthoProjTuple_orthoProjTuple hf]
    simp only [hcoord _ x hx, ← inner_orthoProjTuple_orthoProjTuple he,
      real_inner_self_eq_norm_sq, ← norm_sub_orthoProjTuple_sq he, hspan x hx, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  exact hUx.trans (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hψx_norm_sq))).symm

private lemma exact_centered_loop {d : ℕ} (hd : Module.finrank ℝ E = d)
    {s : Set E} {ψ : E → E}
    (hnorm_eq : ∀ x ∈ s, ‖ψ x‖ = ‖x‖)
    (hinner_eq : ∀ x ∈ s, ∀ y ∈ s, ⟪ψ x, ψ y⟫_ℝ = ⟪x, y⟫_ℝ) :
    ∀ (rem k : ℕ), k + rem = d → ∀ {e f : Fin k → E}, Orthonormal ℝ e →
      Orthonormal ℝ f →
      (∀ j : Fin k, ∀ x ∈ s, ⟪ψ x, f j⟫_ℝ = ⟪x, e j⟫_ℝ) →
      ∃ U : E ≃ₗᵢ[ℝ] E, ∀ x ∈ s, U x = ψ x := by
  intro rem
  induction rem with
  | zero =>
    intro k hk e f he hf hcoord; subst hk
    exact exact_centered_stop le_rfl hd hnorm_eq he hf hcoord fun x _ ↦
      sub_orthoProjTuple_eq_zero_of_finrank_eq hd he x
  | succ rem ih =>
    intro k hk e f he hf hcoord
    by_cases hspan : ∀ x ∈ s, x - orthoProjTuple e x = 0
    · exact exact_centered_stop (by omega) hd hnorm_eq he hf hcoord hspan
    · push Not at hspan
      obtain ⟨v, hv, hv_ne⟩ := hspan
      set r_k := ‖v - orthoProjTuple e v‖
      have hrk_pos : 0 < r_k := norm_pos_iff.mpr hv_ne
      obtain ⟨_, _, he'⟩ := orthonormal_snoc_inv_smul he hrk_pos rfl
      have hp_eq : ∀ x ∈ s, ∀ y ∈ s,
          ⟪orthoProjTuple f (ψ x), orthoProjTuple f (ψ y)⟫_ℝ =
            ⟪orthoProjTuple e x, orthoProjTuple e y⟫_ℝ := fun x hx y hy ↦ by
        simp only [inner_orthoProjTuple_orthoProjTuple hf,
          inner_orthoProjTuple_orthoProjTuple he, hcoord _ x hx, hcoord _ y hy]
      have hw_norm : ‖ψ v - orthoProjTuple f (ψ v)‖ = r_k := by
        have hsq : ‖ψ v - orthoProjTuple f (ψ v)‖ ^ 2 = r_k ^ 2 := by
          rw [norm_sub_orthoProjTuple_sq hf, hnorm_eq v hv,
            ← real_inner_self_eq_norm_sq (orthoProjTuple f (ψ v)),
            hp_eq v hv v hv, real_inner_self_eq_norm_sq, ← norm_sub_orthoProjTuple_sq he]
        nlinarith [norm_nonneg (ψ v - orthoProjTuple f (ψ v)), hrk_pos.le]
      obtain ⟨_, _, hf'⟩ := orthonormal_snoc_inv_smul hf hrk_pos hw_norm
      have hcoord_new : ∀ x ∈ s,
          ⟪ψ x, r_k⁻¹ • (ψ v - orthoProjTuple f (ψ v))⟫_ℝ =
            ⟪x, r_k⁻¹ • (v - orthoProjTuple e v)⟫_ℝ := fun x hx ↦ by
        simp only [real_inner_smul_right]
        rw [inner_sub_orthoProjTuple_right hf, inner_sub_orthoProjTuple_right he,
          hinner_eq x hx v hv, hp_eq x hx v hv]
      exact ih (k + 1) (by omega) he' hf' fun j x hx ↦
        Fin.lastCases (by simpa using hcoord_new x hx)
          (fun j₀ ↦ by simpa [Fin.snoc_castSucc] using hcoord j₀ x hx) j

/-- Exact global isometric extension ($\delta = 0$) on an arbitrary (possibly unbounded) subset
$s \subseteq E$ of a finite-dimensional real inner product space: every map $\psi : E \to E$
preserving pairwise distances on $s$ agrees on $s$ with a global surjective isometry
$T : E \simeq_{\mathrm{i}} E$. -/
theorem exists_isometryEquiv_eq_on_of_norm_sub_eq
    {s : Set E} {ψ : E → E} (hψ : ∀ x ∈ s, ∀ y ∈ s, ‖ψ x - ψ y‖ = ‖x - y‖) :
    ∃ T : E ≃ᵢ E, ∀ x ∈ s, T x = ψ x := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨IsometryEquiv.refl E, by simp⟩
  · set s' : Set E := (fun x ↦ x - x₀) '' s
    set ψ' : E → E := fun z ↦ ψ (z + x₀) - ψ x₀
    have h0s' : (0 : E) ∈ s' := ⟨x₀, hx₀, sub_self x₀⟩
    have hψ'0 : ψ' 0 = 0 := by simp [ψ']
    have hdist' : ∀ x' ∈ s', ∀ y' ∈ s', ‖ψ' x' - ψ' y'‖ = ‖x' - y'‖ := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      simpa only [ψ', sub_add_cancel, sub_sub_sub_cancel_right] using hψ x hx y hy
    have hnorm_eq : ∀ x' ∈ s', ‖ψ' x'‖ = ‖x'‖ := fun x' hx' ↦ by
      simpa [hψ'0] using hdist' x' hx' 0 h0s'
    have hinner_eq : ∀ x' ∈ s', ∀ y' ∈ s', ⟪ψ' x', ψ' y'⟫_ℝ = ⟪x', y'⟫_ℝ := fun x' hx' y' hy' ↦ by
      have h1 := norm_sub_sq_real (ψ' x') (ψ' y')
      rw [hdist' x' hx' y' hy', hnorm_eq x' hx', hnorm_eq y' hy'] at h1
      linarith [norm_sub_sq_real x' y']
    obtain ⟨U, hU⟩ := exact_centered_loop (d := Module.finrank ℝ E) rfl hnorm_eq hinner_eq
      (Module.finrank ℝ E) 0 (Nat.zero_add _) (e := Fin.elim0) (f := Fin.elim0)
      (orthonormal_iff_ite.mpr fun i ↦ i.elim0) (orthonormal_iff_ite.mpr fun i ↦ i.elim0)
      (fun j ↦ j.elim0)
    refine ⟨((IsometryEquiv.addRight (-x₀)).trans U.toIsometryEquiv).trans
      (IsometryEquiv.addRight (ψ x₀)), fun x hx ↦ ?_⟩
    simp only [IsometryEquiv.trans_apply, IsometryEquiv.addRight_apply,
      LinearIsometryEquiv.coe_toIsometryEquiv, ← sub_eq_add_neg, hU (x - x₀) ⟨x, hx, rfl⟩, ψ',
      sub_add_cancel]

/-- Every distance-preserving map `Isometry ψ` from an arbitrary (possibly unbounded) subset
$s \subseteq E$ into a finite-dimensional real inner product space $E$ extends to a global
surjective isometry $T : E \simeq_{\mathrm{i}} E$. -/
theorem exists_isometryEquiv_extend_of_isometry
    {s : Set E} {ψ : s → E} (hψ : Isometry ψ) :
    ∃ T : E ≃ᵢ E, ∀ x : s, T x = ψ x := by
  classical
  let ψ_ext : E → E := fun x ↦ if hx : x ∈ s then ψ ⟨x, hx⟩ else 0
  obtain ⟨T, hT⟩ := exists_isometryEquiv_eq_on_of_norm_sub_eq (s := s) (ψ := ψ_ext)
    fun x hx y hy ↦ by
      simpa only [ψ_ext, hx, hy, ↓reduceDIte, ← dist_eq_norm] using
        (hψ.dist_eq ⟨x, hx⟩ ⟨y, hy⟩).trans (Subtype.dist_eq _ _)
  exact ⟨T, fun ⟨x, hx⟩ ↦ by simpa only [ψ_ext, hx, ↓reduceDIte] using hT x hx⟩

end ExactExtension

/-! ### Planar sharpness witnesses -/

section PlanarSharpness

/-- Three-point collinear hinge set $\{0, (M/2) e_0, M e_0\} \subseteq \mathbb{R}^2$ demonstrating
the optimal $\sqrt{\delta M}$ approximation rate. -/
noncomputable def planarHingeSet (M : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {0, EuclideanSpace.single 0 (M / 2), EuclideanSpace.single 0 M}

/-- Definitional unfolding of `EuclideanGeometry.planarHingeSet`. -/
theorem planarHingeSet_def (M : ℝ) :
    planarHingeSet M = {0, EuclideanSpace.single 0 (M / 2), EuclideanSpace.single 0 M} := by rfl

@[simp, grind =]
theorem mem_planarHingeSet_iff {M : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarHingeSet M ↔
      x = 0 ∨ x = EuclideanSpace.single 0 (M / 2) ∨ x = EuclideanSpace.single 0 M := by rfl

/-- Continuous planar hinge-bending map
$\psi_{\delta, M}(x_0, x_1) = \bigl(x_0,\, x_1 + \sqrt{2 \delta \max(0, \min(x_0, M - x_0))}\bigr)$
fixing $(0, 0)$ and $(M, 0)$ while displacing $(M/2, 0)$ perpendicularly by $\sqrt{\delta M}$. -/
noncomputable def planarBendMap (δ M : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  x + EuclideanSpace.single 1 (Real.sqrt (2 * δ * max 0 (min (x 0) (M - x 0))))

/-- Definitional unfolding of `EuclideanGeometry.planarBendMap`. -/
theorem planarBendMap_def (δ M : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarBendMap δ M x =
      x + EuclideanSpace.single 1 (Real.sqrt (2 * δ * max 0 (min (x 0) (M - x 0)))) := by rfl

@[simp, grind =]
theorem planarBendMap_apply_zero (δ M : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarBendMap δ M x 0 = x 0 := by simp [planarBendMap]

@[simp, grind =]
theorem planarBendMap_apply_one (δ M : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarBendMap δ M x 1 = x 1 + Real.sqrt (2 * δ * max 0 (min (x 0) (M - x 0))) := by
  simp [planarBendMap]

private lemma planarBendMap_origin {δ M : ℝ} (hM : 0 ≤ M) :
    planarBendMap δ M 0 = 0 := by simp [planarBendMap, min_eq_left hM]

private lemma planarBendMap_right {δ M : ℝ} (hM : 0 ≤ M) :
    planarBendMap δ M (EuclideanSpace.single 0 M) = EuclideanSpace.single 0 M := by
  simp [planarBendMap, min_eq_right hM]

private lemma planarBendMap_mid {δ M : ℝ} (hM : 0 ≤ M) :
    planarBendMap δ M (EuclideanSpace.single 0 (M / 2)) =
      EuclideanSpace.single 0 (M / 2) + EuclideanSpace.single 1 (Real.sqrt (δ * M)) := by
  have hsub : M - M / 2 = M / 2 := by ring
  have hmax : max (0 : ℝ) (M / 2) = M / 2 := max_eq_right (by positivity)
  have hmul : 2 * δ * (M / 2) = δ * M := by ring
  simp [planarBendMap, hsub, hmax, hmul]

/-- The three-point hinge set `planarHingeSet M` is bounded for every $M \in \mathbb{R}$. -/
theorem isBounded_planarHingeSet (M : ℝ) : Bornology.IsBounded (planarHingeSet M) :=
  ((Set.finite_singleton _).insert _ |>.insert _).isBounded

/-- For every $M \ge 0$, `planarHingeSet M` has metric diameter at most $M$. -/
theorem diam_planarHingeSet_le {M : ℝ} (hM : 0 ≤ M) :
    Metric.diam (planarHingeSet M) ≤ M := by
  refine Metric.diam_le_of_forall_dist_le hM fun x hx y hy ↦ ?_
  rw [dist_eq_norm]
  set p₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (M / 2)
  set p₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 M
  have h0_half : ‖(0 : EuclideanSpace ℝ (Fin 2)) - p₁‖ ≤ M := by
    rw [zero_sub, norm_neg, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]; linarith
  have h0_M : ‖(0 : EuclideanSpace ℝ (Fin 2)) - p₂‖ ≤ M := by
    rw [zero_sub, norm_neg, PiLp.norm_single, Real.norm_of_nonneg hM]
  have hhalf_M : ‖p₁ - p₂‖ ≤ M := by
    have hsub : p₁ - p₂ = EuclideanSpace.single 0 (-(M / 2)) := by
      ext i; fin_cases i <;> simp [p₁, p₂]; ring
    rw [hsub, PiLp.norm_single, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    linarith
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · simp [hM]
  · exact h0_half
  · exact h0_M
  · rwa [norm_sub_rev]
  · simp [hM]
  · exact hhalf_M
  · rwa [norm_sub_rev]
  · rwa [norm_sub_rev]
  · simp [hM]

private lemma abs_norm_planar_pair_le {δ M a : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (ha : a = M / 2 ∨ a = -(M / 2)) :
    |‖(EuclideanSpace.single 0 a : EuclideanSpace ℝ (Fin 2)) +
        EuclideanSpace.single 1 (Real.sqrt (δ * M))‖ -
      ‖(EuclideanSpace.single 0 a : EuclideanSpace ℝ (Fin 2))‖| ≤ δ := by
  set u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 a
  set v : EuclideanSpace ℝ (Fin 2) := u + EuclideanSpace.single 1 (Real.sqrt (δ * M))
  have ha2 : a ^ 2 = (M / 2) ^ 2 := by rcases ha with rfl | rfl <;> ring
  have hnorm_a : ‖u‖ = M / 2 := by
    rw [PiLp.norm_single, Real.norm_eq_abs]
    rcases ha with rfl | rfl
    · exact abs_of_nonneg (by positivity)
    · rw [abs_neg, abs_of_nonneg (by positivity)]
  have hv_sq : ‖v‖ ^ 2 = (M / 2) ^ 2 + δ * M := by
    have hv0 : v 0 = a := by simp [v, u]
    have hv1 : v 1 = Real.sqrt (δ * M) := by simp [v, u]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    simp only [Real.norm_eq_abs, sq_abs, hv0, hv1, ha2, Real.sq_sqrt (mul_nonneg hδ hM)]
  have hlow : M / 2 ≤ ‖v‖ := by
    have : (M / 2) ^ 2 ≤ ‖v‖ ^ 2 := by linarith [mul_nonneg hδ hM]
    nlinarith [norm_nonneg v]
  have hhigh : ‖v‖ ≤ M / 2 + δ := by
    have : ‖v‖ ^ 2 ≤ (M / 2 + δ) ^ 2 := by nlinarith [sq_nonneg δ]
    nlinarith [norm_nonneg v]
  rw [hnorm_a, abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- For all $\delta \ge 0$ and $M \ge 0$, `planarBendMap δ M` distorts pairwise distances on
`planarHingeSet M` by at most $\delta$. -/
theorem norm_planarBendMap_sub_le {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ planarHingeSet M) (hy : y ∈ planarHingeSet M) :
    |‖planarBendMap δ M x - planarBendMap δ M y‖ - ‖x - y‖| ≤ δ := by
  set p₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (M / 2)
  set p₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 M
  have hmid_0 : |‖planarBendMap δ M p₁ - planarBendMap δ M 0‖ - ‖p₁ - 0‖| ≤ δ := by
    rw [planarBendMap_mid hM, planarBendMap_origin hM, sub_zero, sub_zero]
    exact abs_norm_planar_pair_le hδ hM (Or.inl rfl)
  have hmid_M : |‖planarBendMap δ M p₁ - planarBendMap δ M p₂‖ - ‖p₁ - p₂‖| ≤ δ := by
    rw [planarBendMap_mid hM, planarBendMap_right hM]
    have h1 : (p₁ + EuclideanSpace.single 1 (Real.sqrt (δ * M))) - p₂ =
        (EuclideanSpace.single 0 (-(M / 2)) : EuclideanSpace ℝ (Fin 2)) +
          EuclideanSpace.single 1 (Real.sqrt (δ * M)) := by
      ext i; fin_cases i <;> simp [p₁, p₂]; ring
    have h2 : p₁ - p₂ = (EuclideanSpace.single 0 (-(M / 2)) : EuclideanSpace ℝ (Fin 2)) := by
      ext i; fin_cases i <;> simp [p₁, p₂]; ring
    rw [h1, h2]; exact abs_norm_planar_pair_le hδ hM (Or.inr rfl)
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · simp [hδ]
  · rwa [norm_sub_rev (planarBendMap δ M 0), norm_sub_rev 0]
  · simp [planarBendMap_origin hM, planarBendMap_right hM, hδ]
  · exact hmid_0
  · simp [hδ]
  · exact hmid_M
  · simp [planarBendMap_origin hM, planarBendMap_right hM, hδ]
  · rwa [norm_sub_rev (planarBendMap δ M p₂), norm_sub_rev p₂]
  · simp [hδ]

/-- **Sharpness of the $\sqrt{\delta M}$ approximation exponent**: for all $\delta \in \mathbb{R}$,
$M \ge 0$, and every surjective global isometry $T : \mathbb{R}^2 \simeq_{\mathrm{i}} \mathbb{R}^2$,
at least one point $x \in \mathrm{planarHingeSet}(M)$ satisfies
$\frac{1}{2}\sqrt{\delta M} \le \|T(x) - \mathrm{planarBendMap}(\delta, M, x)\|$. -/
theorem exists_mem_planarHingeSet_half_sqrt_le_norm_sub (δ : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (T : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) :
    ∃ x ∈ planarHingeSet M,
      (1 / 2) * Real.sqrt (δ * M) ≤ ‖T x - planarBendMap δ M x‖ := by
  set p₀ : EuclideanSpace ℝ (Fin 2) := 0
  set p₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (M / 2)
  set p₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 M
  set w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (Real.sqrt (δ * M))
  set ψ := planarBendMap δ M
  have hp₁_mid : p₁ = midpoint ℝ p₀ p₂ := by
    ext i; fin_cases i <;> simp [p₀, p₁, p₂, midpoint_eq_smul_add, invOf_eq_inv, div_eq_inv_mul]
  have hTp₁ : T p₁ = (2⁻¹ : ℝ) • (T p₀ + T p₂) := by
    rw [hp₁_mid, T.map_midpoint, midpoint_eq_smul_add, invOf_eq_inv]
  have hvec : w = (ψ p₁ - T p₁) + (2⁻¹ : ℝ) • (T p₀ - ψ p₀) + (2⁻¹ : ℝ) • (T p₂ - ψ p₂) := by
    have hψp₀ : ψ p₀ = p₀ := planarBendMap_origin hM
    have hψp₂ : ψ p₂ = p₂ := planarBendMap_right hM
    have hψp₁ : ψ p₁ - p₁ = w := by simp [ψ, p₁, w, planarBendMap_mid hM]
    rw [← hψp₁, hTp₁, hψp₀, hψp₂]
    ext i; fin_cases i <;> simp [p₀, p₁, p₂] <;> ring
  have hsum : Real.sqrt (δ * M) ≤
      ‖T p₁ - ψ p₁‖ + (1 / 2) * ‖T p₀ - ψ p₀‖ + (1 / 2) * ‖T p₂ - ψ p₂‖ := by
    have hnorm_lhs : ‖w‖ = Real.sqrt (δ * M) := by
      rw [PiLp.norm_single, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [← hnorm_lhs, hvec]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    refine add_le_add ?_ (by ring_nf; rfl)
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev (ψ p₁), norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    ring_nf; exact le_rfl
  by_contra! hlt
  linarith [hlt p₀ (Or.inl rfl), hlt p₁ (Or.inr (Or.inl rfl)), hlt p₂ (Or.inr (Or.inr rfl))]

/-- Packaged sharpness theorem matching every hypothesis of
`exists_isometryEquiv_euclideanSpace_approx` in dimension $2$: for all $0 \le \delta \le M$, there
exist a bounded subset $s \subseteq \mathbb{R}^2$ of diameter at most $M$ and a $\delta$-rough
isometric map $\psi : \mathbb{R}^2 \to \mathbb{R}^2$ on $s$ such that every surjective global
isometry $T : \mathbb{R}^2 \simeq_{\mathrm{i}} \mathbb{R}^2$ incurs uniform error at least
$\frac{1}{2}\sqrt{\delta M}$ on $s$. -/
theorem exists_roughIsometricOn_forall_isometryEquiv_half_sqrt_le {δ M : ℝ}
    (hδ : 0 ≤ δ) (hδM : δ ≤ M) :
    ∃ (s : Set (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      Bornology.IsBounded s ∧ Metric.diam s ≤ M ∧
      (∀ x ∈ s, ∀ y ∈ s, |‖ψ x - ψ y‖ - ‖x - y‖| ≤ δ) ∧
      ∀ T : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2),
        ∃ x ∈ s, (1 / 2) * Real.sqrt (δ * M) ≤ ‖T x - ψ x‖ :=
  ⟨planarHingeSet M, planarBendMap δ M, isBounded_planarHingeSet M,
    diam_planarHingeSet_le (hδ.trans hδM),
    fun _ hx _ hy ↦ norm_planarBendMap_sub_le hδ (hδ.trans hδM) hx hy,
    exists_mem_planarHingeSet_half_sqrt_le_norm_sub δ (hδ.trans hδM)⟩

/-- **Necessity of the scale hypothesis $\delta \le M$**: no constant $C \in \mathbb{R}$ can satisfy
$\|T(x) - \psi(x)\| \le C \sqrt{\delta M}$ for all $\delta > 0$ and $M > 0$ without the hypothesis
$\delta \le M$. -/
theorem exists_roughIsometricOn_not_le_sqrt_mul_without_delta_le (C : ℝ) :
    ∃ (δ M : ℝ) (s : Set (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      0 < δ ∧ 0 < M ∧ Bornology.IsBounded s ∧ Metric.diam s ≤ M ∧
      (∀ x ∈ s, ∀ y ∈ s, |‖ψ x - ψ y‖ - ‖x - y‖| ≤ δ) ∧
      ∀ T : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2),
        ∃ x ∈ s, C * Real.sqrt (δ * M) < ‖T x - ψ x‖ := by
  set C' : ℝ := max C 0 + 1
  have hC'_pos : 0 < C' := by positivity
  set δ : ℝ := max 1 (4 * C' ^ 2)
  have hδ_pos : 0 < δ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  set s : Set (EuclideanSpace ℝ (Fin 2)) := {0, e₀}
  set ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (1 + δ) • x
  have hbdd : Bornology.IsBounded s := ((Set.finite_singleton _).insert _).isBounded
  have hdiam : Metric.diam s ≤ 1 := by
    refine Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_
    rw [dist_eq_norm]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [he₀_norm, zero_le_one]
  have hψ_dist : ∀ x ∈ s, ∀ y ∈ s, |‖ψ x - ψ y‖ - ‖x - y‖| ≤ δ := by
    intro x hx y hy
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [he₀_norm, hδ_pos.le, abs_of_pos hδ_pos]
  refine ⟨δ, 1, s, ψ, hδ_pos, zero_lt_one, hbdd, hdiam, hψ_dist, fun T ↦ ?_⟩
  have hTe₀ : ‖T e₀ - T 0‖ = 1 := by
    rw [← dist_eq_norm, T.dist_eq, dist_eq_norm, sub_zero, he₀_norm]
  have hψe₀ : ‖ψ e₀ - ψ 0‖ = 1 + δ := by
    simp only [ψ, smul_zero, sub_zero, norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 + δ)]
  have htri : 1 + δ ≤ 1 + ‖T e₀ - ψ e₀‖ + ‖T 0 - ψ 0‖ := by
    calc 1 + δ = ‖ψ e₀ - ψ 0‖ := hψe₀.symm
      _ ≤ ‖ψ e₀ - T e₀‖ + ‖T e₀ - T 0‖ + ‖T 0 - ψ 0‖ := by
          rw [show ψ e₀ - ψ 0 = (ψ e₀ - T e₀) + (T e₀ - T 0) + (T 0 - ψ 0) by abel]
          exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ = 1 + ‖T e₀ - ψ e₀‖ + ‖T 0 - ψ 0‖ := by rw [norm_sub_rev (ψ e₀), hTe₀]; ring
  have hsqrt_ge : 2 * C' ≤ Real.sqrt δ :=
    (Real.sqrt_sq (by positivity : 0 ≤ 2 * C')).symm.trans_le
      (Real.sqrt_le_sqrt (by rw [show (2 * C') ^ 2 = 4 * C' ^ 2 by ring]; exact le_max_right _ _))
  have hC_lt_half : C * Real.sqrt (δ * 1) < δ / 2 := by
    rw [mul_one]
    have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
    have hδ_eq : δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ_pos.le).symm
    have hC_lt : C < C' := lt_of_le_of_lt (le_max_left C 0) (lt_add_one _)
    nlinarith
  by_contra! hle_all
  linarith [hle_all 0 (Or.inl rfl), hle_all e₀ (Or.inr rfl)]

end PlanarSharpness

end EuclideanGeometry
