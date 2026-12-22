module

public import PaperLib.Analysis.Matrix.HermitianInverse

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Debreu's Quadratic-Form Lemma, Proximal Resolvent Spectral Bounds, and Kernel Projectors

Matrix-analytic and spectral inequalities for equality-constrained and sequential quadratic
programming over finite-dimensional real Euclidean spaces:

1. **Debreu's quadratic-form lemma**: for $B \in \mathbb{R}^{m \times m}$ strictly positive on
   $\ker(M^\top) \setminus \{0\}$, $d^\top (B + \rho M M^\top) d \ge \gamma \|d\|_2^2$ uniformly
   for $\rho \ge \rho_0$ (hence $(B + \rho M M^\top) \succ 0$ when $B^\top = B$), persisting
   uniformly under entrywise and metric perturbations of $(B, M)$.
2. **Proximal resolvent spectral bound and Schur complement**: for symmetric $N \succeq \gamma I$
   ($\gamma > 0$) and $c > 0$, $(I + c N) \succ 0$ is invertible, $N (I + c N)^{-1} \succ 0$ is
   symmetric with sharp spectral lower bound $\gamma / (1 + c \gamma)$, and
   $M^\top A^{-1} M + \alpha^2 I \succ 0$ with explicit quadratic lower bounds when $A \succ 0$
   and $M$ is injective.
3. **Full-row-rank Gram matrix and orthogonal kernel projector**: `kerProjector A` represents the
   orthogonal projection onto $\ker(A)$ with Hermitian, idempotent, orthogonality, and
   orthonormal-basis rank-one sum APIs; $\nu_1 A^\top A + \nu_2 P \succ 0$ for $\nu_1, \nu_2 > 0$;
   and full row rank gives $(A A^\top) \succ 0$, right-inverse $A^\top (A A^\top)^{-1}$, and a
   left-inverse norm bound.
4. **Concrete `Fin 2` witnesses**: indefinite Debreu threshold at $\rho = 1$, sharp attainment of
   $\gamma / (1 + c \gamma)$, and a Gram + kernel-projector splitting.

## Main declarations

- **Debreu quadratic-form lemma & perturbation robustness**:
  `Optimization.exists_quad_lower_bound_add_smul_mul_transpose_of_pos_on_ker`,
  `Optimization.exists_posDef_add_smul_mul_transpose_of_pos_on_ker`,
  `Optimization.exists_inner_lower_bound_add_smul_mul_transpose_of_pos_on_ker`,
  `Optimization.exists_quad_lower_bound_add_smul_mul_transpose_of_perturbation`,
  `Optimization.exists_posDef_and_quad_lower_bound_of_perturbation`,
  `Optimization.exists_quad_lower_bound_add_smul_mul_transpose_of_dist`,
  `Optimization.exists_inner_lower_bound_add_smul_mul_transpose_of_perturbation`.
- **Proximal resolvent & Schur complement**: `Optimization.posDef_one_add_smul_of_lower_bound`,
  `Optimization.isHermitian_mul_inv_one_add_smul`, `Optimization.proximal_resolvent_dotProduct_ge`,
  `Optimization.proximal_resolvent_inner_ge`, `Optimization.posDef_mul_inv_one_add_smul`,
  `Optimization.posDef_transpose_mul_inv_mul`,
  `Optimization.dotProduct_mulVec_transpose_mul_inv_mul_ge`.
- **Kernel projector, Gram positivity & full row rank**: `Optimization.kerProjector`,
  `Optimization.kerProjector_eq_sum_of_orthonormalBasis`,
  `Optimization.posDef_gram_add_kerProjector`,
  `Optimization.minEigenvalue_gram_add_kerProjector_pos`,
  `Optimization.maxEigenvalue_smul_kerProjector_le`, `Optimization.mul_rightInverse_eq_one`,
  `Optimization.norm_le_opNorm_mul_norm_transpose`.
- **Concrete `Fin 2` witnesses**: `Optimization.exists_debreu_indefinite_threshold_witness_fin2`,
  `Optimization.exists_proximal_resolvent_sharp_witness_fin2`,
  `Optimization.exists_gram_kerProjector_witness_fin2`.

## References

* Figen Oztoprak, Richard Byrd, Jorge Nocedal, *Constrained Optimization in the Presence of
  Noise*, arXiv:2110.04355 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Optimization

/-! ### Internal Euclidean & Quadratic-Form Helpers -/

section Helpers

private lemma real_norm_sq_eq_dotProduct {m : Type*} [Fintype m] (x : EuclideanSpace ℝ m) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]

private lemma real_inner_toEuclideanLin_eq_dotProduct {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (x y : EuclideanSpace ℝ m) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl

private lemma dotProduct_mulVec_mul_transpose_self {m k : Type*} [Fintype m] [Fintype k]
    (M : Matrix m k ℝ) (d : m → ℝ) : d ⬝ᵥ ((M * Mᵀ) *ᵥ d) = (Mᵀ *ᵥ d) ⬝ᵥ (Mᵀ *ᵥ d) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

private lemma dotProduct_mulVec_transpose_mul_self {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n m ℝ) (d : m → ℝ) : d ⬝ᵥ ((Aᵀ * A) *ᵥ d) = (A *ᵥ d) ⬝ᵥ (A *ᵥ d) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma dotProduct_self_nonneg {m : Type*} [Fintype m] (d : m → ℝ) : 0 ≤ d ⬝ᵥ d :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_pos_iff {m : Type*} [Fintype m] (d : m → ℝ) :
    0 < d ⬝ᵥ d ↔ d ≠ 0 := by
  classical
  rw [← real_norm_sq_eq_dotProduct (WithLp.toLp 2 d)]
  exact ⟨fun h h0 ↦ by subst h0; simp at h,
    fun h ↦ sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ h (congrArg WithLp.ofLp h0))⟩

private lemma isHermitian_add_smul_mul_transpose {m k : Type*} [Fintype k]
    {B : Matrix m m ℝ} (hB : B.IsSymm) (M : Matrix m k ℝ) (ρ : ℝ) :
    (B + ρ • (M * Mᵀ)).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact hB.add ((show (M * Mᵀ).IsSymm by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]).smul ρ)

private lemma abs_dotProduct_mulVec_le_of_entry_le {m : Type*} [Fintype m]
    {E : Matrix m m ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hE : ∀ i j, |E i j| ≤ ε) (d : m → ℝ) :
    |d ⬝ᵥ (E *ᵥ d)| ≤ (Fintype.card m : ℝ) * ε * (d ⬝ᵥ d) := by
  have hcs : (∑ i : m, |d i|) ^ 2 ≤ (Fintype.card m : ℝ) * (d ⬝ᵥ d) := by
    simpa [dotProduct, sq, Finset.card_univ] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset m)) (f := fun i ↦ |d i|)
  have hrow : ∀ i : m, |d i * ∑ j : m, E i j * d j| ≤ |d i| * (ε * ∑ j : m, |d j|) := fun i ↦ by
    rw [abs_mul, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hE i j) (abs_nonneg _)
  calc |d ⬝ᵥ (E *ᵥ d)| = |∑ i : m, d i * ∑ j : m, E i j * d j| := by simp [dotProduct, mulVec]
    _ ≤ ∑ i : m, |d i| * (ε * ∑ j : m, |d j|) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hrow i)
    _ = ε * (∑ i : m, |d i|) ^ 2 := by
        simp_rw [← mul_assoc, mul_comm _ ε, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    _ ≤ ε * ((Fintype.card m : ℝ) * (d ⬝ᵥ d)) := mul_le_mul_of_nonneg_left hcs hε
    _ = (Fintype.card m : ℝ) * ε * (d ⬝ᵥ d) := by ring

private lemma le_minEigenvalue_of_mul_dotProduct_le {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {A : Matrix m m ℝ} (hA : A.IsHermitian) {α : ℝ}
    (hα : ∀ d : m → ℝ, α * (d ⬝ᵥ d) ≤ d ⬝ᵥ (A *ᵥ d)) : α ≤ hA.minEigenvalue := by
  obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  let v : EuclideanSpace ℝ m := hA.eigenvectorBasis i
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [← real_norm_sq_eq_dotProduct, hA.eigenvectorBasis.norm_eq_one i, one_pow]
  have h := hα v.ofLp
  rwa [hA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hv_dot, mul_one, mul_one, hi]
    at h

private lemma maxEigenvalue_le_of_dotProduct_le {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {A : Matrix m m ℝ} (hA : A.IsHermitian) {β : ℝ}
    (hβ : ∀ d : m → ℝ, d ⬝ᵥ (A *ᵥ d) ≤ β * (d ⬝ᵥ d)) : hA.maxEigenvalue ≤ β := by
  have h := le_minEigenvalue_of_mul_dotProduct_le hA.neg (α := -β) fun d ↦ by
    rw [neg_mulVec, dotProduct_neg]; linarith [hβ d]
  rw [hA.minEigenvalue_neg] at h; linarith

private lemma inner_self_starProjection_eq_norm_sq {m : Type*} [Fintype m]
    (K : Submodule ℝ (EuclideanSpace ℝ m)) [K.HasOrthogonalProjection] (x : EuclideanSpace ℝ m) :
    ⟪x, Submodule.starProjection K x⟫_ℝ = ‖Submodule.starProjection K x‖ ^ 2 := by
  rw [real_inner_comm]
  simpa only [RCLike.re_to_real, Submodule.starProjection_apply, Submodule.norm_coe] using
    Submodule.re_inner_starProjection_eq_normSq (K := K) x

end Helpers

/-! ### 1. Debreu's Quadratic-Form Lemma and Perturbation Robustness -/

section DebreuQuadForm

variable {m k : Type*} [Fintype m] [Fintype k]

private lemma continuous_quadForm (A : Matrix m m ℝ) :
    Continuous fun x : EuclideanSpace ℝ m ↦ x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
  simp only [dotProduct, mulVec]; fun_prop

private lemma continuous_mulVec_transpose_dotProduct (M : Matrix m k ℝ) :
    Continuous fun x : EuclideanSpace ℝ m ↦ (Mᵀ *ᵥ x.ofLp) ⬝ᵥ (Mᵀ *ᵥ x.ofLp) := by
  simpa only [← dotProduct_mulVec_mul_transpose_self] using continuous_quadForm (M * Mᵀ)

/-- **Debreu's quadratic-form lemma (quantitative form)**: if a real square matrix `B` is strictly
positive on nonzero vectors in `ker(Mᵀ)`, then there exist `ρ₀ > 0` and `γ > 0` such that
`γ * (d ⬝ᵥ d) ≤ d ⬝ᵥ ((B + ρ • (M * Mᵀ)) *ᵥ d)` for all `ρ ≥ ρ₀` and all `d : m → ℝ`. -/
theorem exists_quad_lower_bound_add_smul_mul_transpose_of_pos_on_ker
    {B : Matrix m m ℝ} {M : Matrix m k ℝ}
    (hpos : ∀ d : m → ℝ, d ≠ 0 → Mᵀ *ᵥ d = 0 → 0 < d ⬝ᵥ (B *ᵥ d)) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ ρ ≥ ρ₀, ∀ d : m → ℝ,
      γ * (d ⬝ᵥ d) ≤ d ⬝ᵥ ((B + ρ • (M * Mᵀ)) *ᵥ d) := by
  by_cases hm : Nonempty m
  · let S : Set (EuclideanSpace ℝ m) := sphere (0 : EuclideanSpace ℝ m) 1
    have hS_compact : IsCompact S := isCompact_sphere (0 : EuclideanSpace ℝ m) 1
    have hS_nonempty : S.Nonempty := by
      classical obtain ⟨i₀⟩ := hm; exact ⟨EuclideanSpace.single i₀ (1 : ℝ), by simp [S]⟩
    have h_exists_n : ∃ n : ℕ, ∀ x ∈ S,
        0 < x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) + ((n : ℝ) + 1) * ((Mᵀ *ᵥ x.ofLp) ⬝ᵥ (Mᵀ *ᵥ x.ofLp)) := by
      by_contra! hfail
      choose u huS hu_le using hfail
      obtain ⟨d, hdS, φ, hφ_mono, hφ_lim⟩ := hS_compact.tendsto_subseq huS
      have h_quad_lim := (continuous_quadForm B).continuousAt.tendsto.comp hφ_lim
      have h_pen_lim := (continuous_mulVec_transpose_dotProduct M).continuousAt.tendsto.comp hφ_lim
      have hB_le : d.ofLp ⬝ᵥ (B *ᵥ d.ofLp) ≤ 0 :=
        le_of_tendsto h_quad_lim (Eventually.of_forall fun n ↦ by
          dsimp only [Function.comp_apply]
          have := mul_nonneg (by positivity : (0 : ℝ) ≤ (φ n : ℝ) + 1)
            (dotProduct_self_nonneg (Mᵀ *ᵥ (u (φ n)).ofLp))
          linarith [hu_le (φ n)])
      have hpen_le_zero : (Mᵀ *ᵥ d.ofLp) ⬝ᵥ (Mᵀ *ᵥ d.ofLp) ≤ 0 := by
        have h_inv_lim : Tendsto (fun n : ℕ ↦ (((φ n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
        have h_rhs_lim : Tendsto
            (fun n ↦ (-((u (φ n)).ofLp ⬝ᵥ (B *ᵥ (u (φ n)).ofLp))) * (((φ n : ℝ) + 1)⁻¹))
            atTop (𝓝 0) := by simpa using h_quad_lim.neg.mul h_inv_lim
        refine le_of_tendsto_of_tendsto h_pen_lim h_rhs_lim (Eventually.of_forall fun n ↦ ?_)
        dsimp only [Function.comp_apply]
        have hpos_den : (0 : ℝ) < (φ n : ℝ) + 1 := by positivity
        have hmul : ((φ n : ℝ) + 1) * ((Mᵀ *ᵥ (u (φ n)).ofLp) ⬝ᵥ (Mᵀ *ᵥ (u (φ n)).ofLp)) ≤
            -((u (φ n)).ofLp ⬝ᵥ (B *ᵥ (u (φ n)).ofLp)) := by linarith [hu_le (φ n)]
        have hscaled := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hpos_den.le)
        rwa [mul_right_comm, mul_inv_cancel₀ hpos_den.ne', one_mul] at hscaled
      have hker : Mᵀ *ᵥ d.ofLp = 0 :=
        by_contra fun hne ↦ ((dotProduct_self_pos_iff _).mpr hne).not_ge hpen_le_zero
      have hd_ne : d.ofLp ≠ 0 := fun hzero ↦ by
        have h0 : ‖d‖ ^ 2 = 0 := by rw [real_norm_sq_eq_dotProduct, hzero, dotProduct_zero]
        rw [show ‖d‖ = 1 by simpa [S] using hdS] at h0; norm_num at h0
      exact (hpos d.ofLp hd_ne hker).not_ge hB_le
    obtain ⟨n, hn⟩ := h_exists_n
    let ρ₀ : ℝ := (n : ℝ) + 1
    let f : EuclideanSpace ℝ m → ℝ :=
      fun x ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) + ρ₀ * ((Mᵀ *ᵥ x.ofLp) ⬝ᵥ (Mᵀ *ᵥ x.ofLp))
    have hf_cont : Continuous f :=
      (continuous_quadForm B).add (continuous_const.mul (continuous_mulVec_transpose_dotProduct M))
    obtain ⟨x₀, hx₀S, hx₀_min⟩ := hS_compact.exists_isMinOn hS_nonempty hf_cont.continuousOn
    refine ⟨ρ₀, by positivity, f x₀, hn x₀ hx₀S, fun ρ hρ d ↦ ?_⟩
    by_cases hd : d = 0
    · simp [hd]
    · let xd : EuclideanSpace ℝ m := WithLp.toLp 2 d
      have hxd_pos : 0 < ‖xd‖ := by
        have : 0 < ‖xd‖ ^ 2 := by
          rw [real_norm_sq_eq_dotProduct]; exact (dotProduct_self_pos_iff d).mpr hd
        nlinarith [norm_nonneg xd]
      have hu_ge : f x₀ ≤ f (‖xd‖⁻¹ • xd) :=
        hx₀_min (by simp [S, norm_smul, inv_mul_cancel₀ hxd_pos.ne'])
      have hfu : f (‖xd‖⁻¹ • xd) =
          (‖xd‖ ^ 2)⁻¹ * (d ⬝ᵥ (B *ᵥ d) + ρ₀ * ((Mᵀ *ᵥ d) ⬝ᵥ (Mᵀ *ᵥ d))) := by
        change (‖xd‖⁻¹ • d) ⬝ᵥ (B *ᵥ (‖xd‖⁻¹ • d)) +
          ρ₀ * ((Mᵀ *ᵥ (‖xd‖⁻¹ • d)) ⬝ᵥ (Mᵀ *ᵥ (‖xd‖⁻¹ • d))) = _
        simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      rw [hfu] at hu_ge
      have hbase : f x₀ * (d ⬝ᵥ d) ≤ d ⬝ᵥ (B *ᵥ d) + ρ₀ * ((Mᵀ *ᵥ d) ⬝ᵥ (Mᵀ *ᵥ d)) := by
        have hmul := mul_le_mul_of_nonneg_left hu_ge (sq_nonneg ‖xd‖)
        rw [← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hxd_pos).ne', one_mul,
          real_norm_sq_eq_dotProduct xd] at hmul
        linarith
      rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        dotProduct_mulVec_mul_transpose_self]
      linarith [mul_le_mul_of_nonneg_right hρ (dotProduct_self_nonneg (Mᵀ *ᵥ d))]
  · rw [not_nonempty_iff] at hm
    exact ⟨1, one_pos, 1, one_pos, fun _ _ d ↦ by rw [Subsingleton.elim d 0]; simp⟩

/-- **Debreu's quadratic-form lemma (`PosDef` form)**: for symmetric `B : Matrix m m ℝ` strictly
positive on `ker(Mᵀ) \ {0}`, there exists `ρ₀ > 0` such that `B + ρ • (M * Mᵀ)` is positive
definite for every `ρ ≥ ρ₀`. -/
theorem exists_posDef_add_smul_mul_transpose_of_pos_on_ker
    {B : Matrix m m ℝ} {M : Matrix m k ℝ} (hB : B.IsSymm)
    (hpos : ∀ d : m → ℝ, d ≠ 0 → Mᵀ *ᵥ d = 0 → 0 < d ⬝ᵥ (B *ᵥ d)) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ ≥ ρ₀, (B + ρ • (M * Mᵀ)).PosDef := by
  obtain ⟨ρ₀, hρ₀, γ, hγ, hbound⟩ :=
    exists_quad_lower_bound_add_smul_mul_transpose_of_pos_on_ker hpos
  refine ⟨ρ₀, hρ₀, fun ρ hρ ↦ Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_add_smul_mul_transpose hB M ρ) fun d hd ↦ ?_⟩
  rw [star_trivial]
  exact lt_of_lt_of_le (mul_pos hγ ((dotProduct_self_pos_iff d).mpr hd)) (hbound ρ hρ d)

/-- **Debreu's quadratic-form lemma (`EuclideanSpace` form)**: uniform lower bound on the
Euclidean quadratic form `⟪d, (B + ρ • (M * Mᵀ)).toEuclideanLin d⟫_ℝ`. -/
theorem exists_inner_lower_bound_add_smul_mul_transpose_of_pos_on_ker [DecidableEq m]
    {B : Matrix m m ℝ} {M : Matrix m k ℝ}
    (hpos : ∀ d : m → ℝ, d ≠ 0 → Mᵀ *ᵥ d = 0 → 0 < d ⬝ᵥ (B *ᵥ d)) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ ρ ≥ ρ₀, ∀ d : EuclideanSpace ℝ m,
      γ * ‖d‖ ^ 2 ≤ ⟪d, (B + ρ • (M * Mᵀ)).toEuclideanLin d⟫_ℝ := by
  obtain ⟨ρ₀, hρ₀, γ, hγ, hbound⟩ :=
    exists_quad_lower_bound_add_smul_mul_transpose_of_pos_on_ker hpos
  refine ⟨ρ₀, hρ₀, γ, hγ, fun ρ hρ d ↦ ?_⟩
  rw [real_norm_sq_eq_dotProduct, real_inner_toEuclideanLin_eq_dotProduct]
  exact hbound ρ hρ d.ofLp

/-- **Perturbation robustness of Debreu's quadratic-form bound (entrywise)**: if `B₀` is strictly
positive on `ker(M₀ᵀ) \ {0}`, then there exist `ρ₀ > 0`, `γ > 0`, and `δ > 0` such that
`γ * (d ⬝ᵥ d) ≤ d ⬝ᵥ ((B + ρ • (M * Mᵀ)) *ᵥ d)` holds uniformly for all matrices `(B, M)` within
entrywise distance `< δ` of `(B₀, M₀)`, all `ρ ≥ ρ₀`, and all `d : m → ℝ`. -/
theorem exists_quad_lower_bound_add_smul_mul_transpose_of_perturbation
    {B₀ : Matrix m m ℝ} {M₀ : Matrix m k ℝ}
    (hpos : ∀ d : m → ℝ, d ≠ 0 → M₀ᵀ *ᵥ d = 0 → 0 < d ⬝ᵥ (B₀ *ᵥ d)) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ γ : ℝ, 0 < γ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ B : Matrix m m ℝ, ∀ M : Matrix m k ℝ,
        (∀ i j, |B i j - B₀ i j| < δ) → (∀ i j, |M i j - M₀ i j| < δ) →
        ∀ ρ ≥ ρ₀, ∀ d : m → ℝ, γ * (d ⬝ᵥ d) ≤ d ⬝ᵥ ((B + ρ • (M * Mᵀ)) *ᵥ d) := by
  obtain ⟨ρ₀, hρ₀, γ₀, hγ₀, hbound₀⟩ :=
    exists_quad_lower_bound_add_smul_mul_transpose_of_pos_on_ker hpos
  let K : ℝ := ∑ i : m, ∑ l : k, |M₀ i l|
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let C : ℝ := 1 + ρ₀ * ((Fintype.card k : ℝ) * (2 * K + 1))
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := min 1 (γ₀ / (2 * ((Fintype.card m : ℝ) + 1) * C))
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  refine ⟨ρ₀, hρ₀, γ₀ / 2, half_pos hγ₀, δ, hδ_pos, fun B M hB hM ρ hρ d ↦ ?_⟩
  let E : Matrix m m ℝ := (B + ρ₀ • (M * Mᵀ)) - (B₀ + ρ₀ • (M₀ * M₀ᵀ))
  have hM₀_le : ∀ i l, |M₀ i l| ≤ K := fun i l ↦
    (Finset.single_le_sum (f := fun l' ↦ |M₀ i l'|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun i' ↦ ∑ l' : k, |M₀ i' l'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  have hE_entry : ∀ i j, |E i j| ≤ C * δ := fun i j ↦ by
    have hE_eq : E i j = (B i j - B₀ i j) +
        ρ₀ * ∑ l : k, ((M i l - M₀ i l) * M j l + M₀ i l * (M j l - M₀ j l)) := by
      simp only [E, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply]
      have hterm : (∑ l : k, M i l * M j l) - (∑ l : k, M₀ i l * M₀ j l) =
          ∑ l : k, ((M i l - M₀ i l) * M j l + M₀ i l * (M j l - M₀ j l)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linear_combination ρ₀ * hterm
    have hsum_le : |∑ l : k, ((M i l - M₀ i l) * M j l + M₀ i l * (M j l - M₀ j l))| ≤
        (Fintype.card k : ℝ) * (2 * K + 1) * δ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ (2 * K + 1) * δ) fun l _ ↦ ?_).trans_eq ?_)
      · have hMjl : |M j l| ≤ K + 1 := by
          linarith [hM j l, hM₀_le j l, abs_sub_abs_le_abs_sub (M j l) (M₀ j l)]
        have h1 : |(M i l - M₀ i l) * M j l| ≤ (K + 1) * δ := by
          rw [abs_mul]; nlinarith [(hM i l).le, abs_nonneg (M i l - M₀ i l), abs_nonneg (M j l)]
        have h2 : |M₀ i l * (M j l - M₀ j l)| ≤ K * δ := by
          rw [abs_mul]
          nlinarith [(hM j l).le, hM₀_le i l, abs_nonneg (M₀ i l), abs_nonneg (M j l - M₀ j l)]
        exact (abs_add_le _ _).trans (show _ ≤ (2 * K + 1) * δ by linarith)
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [hE_eq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hρ₀]
    dsimp only [C]
    linarith [(hB i j).le, mul_le_mul_of_nonneg_left hsum_le hρ₀.le]
  have hE_quad : |d ⬝ᵥ (E *ᵥ d)| ≤ (γ₀ / 2) * (d ⬝ᵥ d) := by
    have h1 := abs_dotProduct_mulVec_le_of_entry_le (mul_nonneg hC_pos.le hδ_pos.le) hE_entry d
    have hden_pos : (0 : ℝ) < 2 * ((Fintype.card m : ℝ) + 1) * C := by positivity
    have hmul : (2 * ((Fintype.card m : ℝ) + 1) * C) * δ ≤ γ₀ :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hden_pos.le).trans_eq
        (mul_div_cancel₀ γ₀ hden_pos.ne')
    have hCδ : (Fintype.card m : ℝ) * (C * δ) ≤ γ₀ / 2 := by
      nlinarith [le_add_of_nonneg_right (a := (Fintype.card m : ℝ)) zero_le_one,
        mul_nonneg hC_pos.le hδ_pos.le]
    exact h1.trans (mul_le_mul_of_nonneg_right hCδ (dotProduct_self_nonneg d))
  have hE_expand : d ⬝ᵥ ((B + ρ₀ • (M * Mᵀ)) *ᵥ d) =
      d ⬝ᵥ ((B₀ + ρ₀ • (M₀ * M₀ᵀ)) *ᵥ d) + d ⬝ᵥ (E *ᵥ d) := by
    rw [show B + ρ₀ • (M * Mᵀ) = (B₀ + ρ₀ • (M₀ * M₀ᵀ)) + E by simp [E], add_mulVec, dotProduct_add]
  have hmono : d ⬝ᵥ ((B + ρ₀ • (M * Mᵀ)) *ᵥ d) ≤ d ⬝ᵥ ((B + ρ • (M * Mᵀ)) *ᵥ d) := by
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_mulVec_mul_transpose_self]
    linarith [mul_le_mul_of_nonneg_right hρ (dotProduct_self_nonneg (Mᵀ *ᵥ d))]
  linarith [hbound₀ ρ₀ le_rfl d, (abs_le.mp hE_quad).1]

/-- **Perturbation robustness of Debreu's lemma (`PosDef` + quantitative form)**: for symmetric
perturbations `B` of `B₀` and arbitrary perturbations `M` of `M₀` within entrywise distance `< δ`,
`B + ρ • (M * Mᵀ)` is positive definite and satisfies the uniform lower bound `γ * (d ⬝ᵥ d)` for
all `ρ ≥ ρ₀`. -/
theorem exists_posDef_and_quad_lower_bound_of_perturbation
    {B₀ : Matrix m m ℝ} {M₀ : Matrix m k ℝ}
    (hpos : ∀ d : m → ℝ, d ≠ 0 → M₀ᵀ *ᵥ d = 0 → 0 < d ⬝ᵥ (B₀ *ᵥ d)) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ γ : ℝ, 0 < γ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ B : Matrix m m ℝ, ∀ M : Matrix m k ℝ, B.IsSymm →
        (∀ i j, |B i j - B₀ i j| < δ) → (∀ i j, |M i j - M₀ i j| < δ) →
        ∀ ρ ≥ ρ₀, (B + ρ • (M * Mᵀ)).PosDef ∧
          ∀ d : m → ℝ, γ * (d ⬝ᵥ d) ≤ d ⬝ᵥ ((B + ρ • (M * Mᵀ)) *ᵥ d) := by
  obtain ⟨ρ₀, hρ₀, γ, hγ, δ, hδ, hpert⟩ :=
    exists_quad_lower_bound_add_smul_mul_transpose_of_perturbation hpos
  refine ⟨ρ₀, hρ₀, γ, hγ, δ, hδ, fun B M hB hBδ hMδ ρ hρ ↦ ?_⟩
  have hq := hpert B M hBδ hMδ ρ hρ
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_add_smul_mul_transpose hB M ρ)
    fun d hd ↦ ?_, hq⟩
  rw [star_trivial]
  exact lt_of_lt_of_le (mul_pos hγ ((dotProduct_self_pos_iff d).mpr hd)) (hq d)

section MetricPerturbation

open scoped Matrix.Norms.Elementwise

/-- **Metric perturbation robustness of Debreu's lemma**: under the elementwise `dist` metric on
matrices, Debreu's uniform quadratic lower bound persists on a product ball around `(B₀, M₀)`. -/
theorem exists_quad_lower_bound_add_smul_mul_transpose_of_dist
    {B₀ : Matrix m m ℝ} {M₀ : Matrix m k ℝ}
    (hpos : ∀ d : m → ℝ, d ≠ 0 → M₀ᵀ *ᵥ d = 0 → 0 < d ⬝ᵥ (B₀ *ᵥ d)) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ γ : ℝ, 0 < γ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ B : Matrix m m ℝ, ∀ M : Matrix m k ℝ,
        dist B B₀ < δ → dist M M₀ < δ →
        ∀ ρ ≥ ρ₀, ∀ d : m → ℝ, γ * (d ⬝ᵥ d) ≤ d ⬝ᵥ ((B + ρ • (M * Mᵀ)) *ᵥ d) := by
  obtain ⟨ρ₀, hρ₀, γ, hγ, δ, hδ, hpert⟩ :=
    exists_quad_lower_bound_add_smul_mul_transpose_of_perturbation hpos
  refine ⟨ρ₀, hρ₀, γ, hγ, δ, hδ, fun B M hB hM ρ hρ d ↦ hpert B M
    (fun i j ↦ lt_of_le_of_lt ((dist_le_pi_dist (B i) (B₀ i) j).trans (dist_le_pi_dist B B₀ i)) hB)
    (fun i j ↦ lt_of_le_of_lt ((dist_le_pi_dist (M i) (M₀ i) j).trans (dist_le_pi_dist M M₀ i)) hM)
    ρ hρ d⟩

end MetricPerturbation

/-- **Perturbation robustness of Debreu's lemma (`EuclideanSpace` form)**: uniform inner-product
lower bound on `EuclideanSpace ℝ m` under entrywise perturbations of `(B₀, M₀)`. -/
theorem exists_inner_lower_bound_add_smul_mul_transpose_of_perturbation [DecidableEq m]
    {B₀ : Matrix m m ℝ} {M₀ : Matrix m k ℝ}
    (hpos : ∀ d : m → ℝ, d ≠ 0 → M₀ᵀ *ᵥ d = 0 → 0 < d ⬝ᵥ (B₀ *ᵥ d)) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ γ : ℝ, 0 < γ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ B : Matrix m m ℝ, ∀ M : Matrix m k ℝ,
        (∀ i j, |B i j - B₀ i j| < δ) → (∀ i j, |M i j - M₀ i j| < δ) →
        ∀ ρ ≥ ρ₀, ∀ d : EuclideanSpace ℝ m,
          γ * ‖d‖ ^ 2 ≤ ⟪d, (B + ρ • (M * Mᵀ)).toEuclideanLin d⟫_ℝ := by
  obtain ⟨ρ₀, hρ₀, γ, hγ, δ, hδ, hpert⟩ :=
    exists_quad_lower_bound_add_smul_mul_transpose_of_perturbation hpos
  refine ⟨ρ₀, hρ₀, γ, hγ, δ, hδ, fun B M hB hM ρ hρ d ↦ ?_⟩
  rw [real_norm_sq_eq_dotProduct, real_inner_toEuclideanLin_eq_dotProduct]
  exact hpert B M hB hM ρ hρ d.ofLp

end DebreuQuadForm

/-! ### 2. Proximal Resolvent Spectral Bound and Schur Complement -/

section ProximalResolvent

variable {m k : Type*} [Fintype m]

private lemma posDef_of_mul_dotProduct_le {N : Matrix m m ℝ} (hN : N.IsHermitian) {γ : ℝ}
    (hγ : 0 < γ) (hbound : ∀ d : m → ℝ, γ * (d ⬝ᵥ d) ≤ d ⬝ᵥ (N *ᵥ d)) : N.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos hN fun d hd ↦ by
    rw [star_trivial]
    exact lt_of_lt_of_le (mul_pos hγ ((dotProduct_self_pos_iff d).mpr hd)) (hbound d)

variable [DecidableEq m]

private lemma dotProduct_mulVec_inv_le_of_lower_bound {A : Matrix m m ℝ} (hA : A.PosDef)
    {α : ℝ} (hα : 0 < α) (hbound : ∀ d : m → ℝ, α * (d ⬝ᵥ d) ≤ d ⬝ᵥ (A *ᵥ d))
    (d : m → ℝ) : d ⬝ᵥ (A⁻¹ *ᵥ d) ≤ α⁻¹ * (d ⬝ᵥ d) := by
  let v : m → ℝ := A⁻¹ *ᵥ d
  have hAv : A *ᵥ v = d := by
    dsimp only [v]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
      one_mulVec]
  let xv : EuclideanSpace ℝ m := WithLp.toLp 2 v
  let xd : EuclideanSpace ℝ m := WithLp.toLp 2 d
  have hcs : v ⬝ᵥ d ≤ ‖xv‖ * ‖xd‖ := by
    rw [show v ⬝ᵥ d = ⟪xv, xd⟫_ℝ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]]
    exact real_inner_le_norm xv xd
  have hlow : α * ‖xv‖ ^ 2 ≤ ‖xv‖ * ‖xd‖ := by
    have h1 := hbound v; rw [hAv, ← real_norm_sq_eq_dotProduct xv] at h1; exact h1.trans hcs
  have hv_le : ‖xv‖ ≤ α⁻¹ * ‖xd‖ := by
    by_cases h0 : ‖xv‖ = 0
    · rw [h0]; exact mul_nonneg (inv_nonneg.mpr hα.le) (norm_nonneg xd)
    · have hpos : 0 < ‖xv‖ := lt_of_le_of_ne (norm_nonneg xv) (Ne.symm h0)
      calc ‖xv‖ = α⁻¹ * (α * ‖xv‖) := by field_simp [hα.ne']
        _ ≤ α⁻¹ * ‖xd‖ := mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr hα.le)
  calc d ⬝ᵥ (A⁻¹ *ᵥ d) = v ⬝ᵥ d := dotProduct_comm d v
    _ ≤ ‖xd‖ * ‖xv‖ := hcs.trans_eq (mul_comm _ _)
    _ ≤ ‖xd‖ * (α⁻¹ * ‖xd‖) := mul_le_mul_of_nonneg_left hv_le (norm_nonneg xd)
    _ = α⁻¹ * (d ⬝ᵥ d) := by rw [← real_norm_sq_eq_dotProduct xd]; ring

/-- If `N` is symmetric with `γ * (d ⬝ᵥ d) ≤ d ⬝ᵥ (N *ᵥ d)` (`γ > 0`) and `c > 0`, then
`1 + c • N` is positive definite. -/
theorem posDef_one_add_smul_of_lower_bound {N : Matrix m m ℝ} (hN : N.IsHermitian)
    {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hbound : ∀ d : m → ℝ, γ * (d ⬝ᵥ d) ≤ d ⬝ᵥ (N *ᵥ d)) : (1 + c • N).PosDef :=
  Matrix.PosDef.one.add ((posDef_of_mul_dotProduct_le hN hγ hbound).smul hc)

/-- If `N` is symmetric with `γ * (d ⬝ᵥ d) ≤ d ⬝ᵥ (N *ᵥ d)` (`γ > 0`) and `c > 0`, then
`1 + c • N` is invertible (`IsUnit`). -/
theorem isUnit_one_add_smul_of_lower_bound {N : Matrix m m ℝ} (hN : N.IsHermitian)
    {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hbound : ∀ d : m → ℝ, γ * (d ⬝ᵥ d) ≤ d ⬝ᵥ (N *ᵥ d)) : IsUnit (1 + c • N) :=
  (posDef_one_add_smul_of_lower_bound hN hγ hc hbound).isUnit

/-- Resolvent partition of unity `(1 + c • N)⁻¹ + c • (N * (1 + c • N)⁻¹) = 1`. -/
theorem inv_one_add_smul_add_smul_mul_eq_one {N : Matrix m m ℝ} (hN : N.IsHermitian)
    {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hbound : ∀ d : m → ℝ, γ * (d ⬝ᵥ d) ≤ d ⬝ᵥ (N *ᵥ d)) :
    (1 + c • N)⁻¹ + c • (N * (1 + c • N)⁻¹) = 1 := by
  have hu := isUnit_one_add_smul_of_lower_bound hN hγ hc hbound
  calc (1 + c • N)⁻¹ + c • (N * (1 + c • N)⁻¹)
      = (1 + c • N) * (1 + c • N)⁻¹ := by rw [add_mul, one_mul, Matrix.smul_mul]
    _ = 1 := Matrix.mul_nonsing_inv (1 + c • N) ((Matrix.isUnit_iff_isUnit_det _).mp hu)

/-- Resolvent difference identity `1 - (1 + c • N)⁻¹ = c • (N * (1 + c • N)⁻¹)`. -/
theorem one_sub_inv_one_add_smul_eq {N : Matrix m m ℝ} (hN : N.IsHermitian)
    {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hbound : ∀ d : m → ℝ, γ * (d ⬝ᵥ d) ≤ d ⬝ᵥ (N *ᵥ d)) :
    1 - (1 + c • N)⁻¹ = c • (N * (1 + c • N)⁻¹) :=
  (eq_sub_of_add_eq' (inv_one_add_smul_add_smul_mul_eq_one hN hγ hc hbound)).symm

/-- Vector decomposition `((1 + c • N)⁻¹ *ᵥ d) + c • ((N * (1 + c • N)⁻¹) *ᵥ d) = d`. -/
theorem mulVec_inv_one_add_smul_add_smul {N : Matrix m m ℝ} (hN : N.IsHermitian)
    {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hbound : ∀ d : m → ℝ, γ * (d ⬝ᵥ d) ≤ d ⬝ᵥ (N *ᵥ d)) (d : m → ℝ) :
    ((1 + c • N)⁻¹ *ᵥ d) + c • ((N * (1 + c • N)⁻¹) *ᵥ d) = d := by
  rw [← smul_mulVec, ← add_mulVec, inv_one_add_smul_add_smul_mul_eq_one hN hγ hc hbound, one_mulVec]

/-- The proximal resolvent `N * (1 + c • N)⁻¹` is symmetric (`IsHermitian`). -/
theorem isHermitian_mul_inv_one_add_smul {N : Matrix m m ℝ} (hN : N.IsHermitian)
    {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hbound : ∀ d : m → ℝ, γ * (d ⬝ᵥ d) ≤ d ⬝ᵥ (N *ᵥ d)) :
    (N * (1 + c • N)⁻¹).IsHermitian := by
  rw [show N * (1 + c • N)⁻¹ = c⁻¹ • (1 - (1 + c • N)⁻¹) by
    rw [one_sub_inv_one_add_smul_eq hN hγ hc hbound, inv_smul_smul₀ hc.ne']]
  exact (Matrix.isHermitian_one.sub
    (posDef_one_add_smul_of_lower_bound hN hγ hc hbound).inv.isHermitian).smul
    (IsSelfAdjoint.all c⁻¹)

/-- **Sharp spectral lower bound for the proximal resolvent (`dotProduct` form)**:
for symmetric `N ⪰ γ I` (`γ > 0`) and `c > 0`,
`(γ / (1 + c * γ)) * (d ⬝ᵥ d) ≤ d ⬝ᵥ ((N * (1 + c • N)⁻¹) *ᵥ d)`. -/
theorem proximal_resolvent_dotProduct_ge {N : Matrix m m ℝ} (hN : N.IsHermitian)
    {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hbound : ∀ d : m → ℝ, γ * (d ⬝ᵥ d) ≤ d ⬝ᵥ (N *ᵥ d)) (d : m → ℝ) :
    (γ / (1 + c * γ)) * (d ⬝ᵥ d) ≤ d ⬝ᵥ ((N * (1 + c • N)⁻¹) *ᵥ d) := by
  have h1cN : (1 + c • N).PosDef := posDef_one_add_smul_of_lower_bound hN hγ hc hbound
  have hα : 0 < 1 + c * γ := by positivity
  have hlow : ∀ x : m → ℝ, (1 + c * γ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((1 + c • N) *ᵥ x) := fun x ↦ by
    rw [add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hbound x) hc.le]
  have hinv_le := dotProduct_mulVec_inv_le_of_lower_bound h1cN hα hlow d
  rw [show N * (1 + c • N)⁻¹ = c⁻¹ • (1 - (1 + c • N)⁻¹) by
    rw [one_sub_inv_one_add_smul_eq hN hγ hc hbound, inv_smul_smul₀ hc.ne'],
    smul_mulVec, sub_mulVec, one_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul,
    show γ / (1 + c * γ) = c⁻¹ * (1 - (1 + c * γ)⁻¹) by field_simp [hc.ne', hα.ne']; ring]
  have hdiff : (1 - (1 + c * γ)⁻¹) * (d ⬝ᵥ d) ≤ d ⬝ᵥ d - d ⬝ᵥ ((1 + c • N)⁻¹ *ᵥ d) := by linarith
  linarith [mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hc.le)]

/-- **Sharp spectral lower bound for the proximal resolvent (`EuclideanSpace` form)**:
`(γ / (1 + c * γ)) * ‖d‖ ^ 2 ≤ ⟪d, (N * (1 + c • N)⁻¹).toEuclideanLin d⟫_ℝ`. -/
theorem proximal_resolvent_inner_ge {N : Matrix m m ℝ} (hN : N.IsHermitian)
    {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hbound : ∀ d : m → ℝ, γ * (d ⬝ᵥ d) ≤ d ⬝ᵥ (N *ᵥ d)) (d : EuclideanSpace ℝ m) :
    (γ / (1 + c * γ)) * ‖d‖ ^ 2 ≤ ⟪d, (N * (1 + c • N)⁻¹).toEuclideanLin d⟫_ℝ := by
  rw [real_norm_sq_eq_dotProduct, real_inner_toEuclideanLin_eq_dotProduct]
  exact proximal_resolvent_dotProduct_ge hN hγ hc hbound d.ofLp

/-- The proximal resolvent `N * (1 + c • N)⁻¹` is positive definite. -/
theorem posDef_mul_inv_one_add_smul {N : Matrix m m ℝ} (hN : N.IsHermitian)
    {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hbound : ∀ d : m → ℝ, γ * (d ⬝ᵥ d) ≤ d ⬝ᵥ (N *ᵥ d)) : (N * (1 + c • N)⁻¹).PosDef :=
  posDef_of_mul_dotProduct_le (isHermitian_mul_inv_one_add_smul hN hγ hc hbound)
    (div_pos hγ (by positivity)) (proximal_resolvent_dotProduct_ge hN hγ hc hbound)

/-- **Schur complement positive-definiteness**: if `A : Matrix m m ℝ` is positive definite and
`M : Matrix m k ℝ` has injective `mulVec`, then `Mᵀ * A⁻¹ * M` is positive definite. -/
theorem posDef_transpose_mul_inv_mul [Fintype k] {A : Matrix m m ℝ} (hA : A.PosDef)
    {M : Matrix m k ℝ} (hM : Function.Injective M.mulVec) : (Mᵀ * A⁻¹ * M).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    hA.inv.conjTranspose_mul_mul_same hM

/-- **Regularized Schur complement positive-definiteness**: for any `α : ℝ`,
`Mᵀ * A⁻¹ * M + α ^ 2 • 1` is positive definite when `A.PosDef` and `M.mulVec` is injective. -/
theorem posDef_transpose_mul_inv_mul_add_sq_smul_one [Fintype k] [DecidableEq k]
    {A : Matrix m m ℝ} (hA : A.PosDef) {M : Matrix m k ℝ} (hM : Function.Injective M.mulVec)
    (α : ℝ) : (Mᵀ * A⁻¹ * M + α ^ 2 • 1).PosDef :=
  (posDef_transpose_mul_inv_mul hA hM).add_posSemidef (Matrix.PosSemidef.one.smul (sq_nonneg α))

/-- **Quantitative quadratic lower bound for the Schur complement**: if `A.PosDef` satisfies
`x ⬝ᵥ (A *ᵥ x) ≤ L * (x ⬝ᵥ x)` (`0 < L`) and `σ * (u ⬝ᵥ u) ≤ (M *ᵥ u) ⬝ᵥ (M *ᵥ u)`,
then `(σ / L) * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Mᵀ * A⁻¹ * M) *ᵥ u)`. -/
theorem dotProduct_mulVec_transpose_mul_inv_mul_ge [Fintype k] {A : Matrix m m ℝ} (hA : A.PosDef)
    {M : Matrix m k ℝ} {L σ : ℝ} (hL : 0 < L)
    (hA_ub : ∀ x : m → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ L * (x ⬝ᵥ x))
    (hM_lb : ∀ u : k → ℝ, σ * (u ⬝ᵥ u) ≤ (M *ᵥ u) ⬝ᵥ (M *ᵥ u)) (u : k → ℝ) :
    (σ / L) * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Mᵀ * A⁻¹ * M) *ᵥ u) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  by_cases hm : Nonempty m
  · have hmax : hA.isHermitian.maxEigenvalue ≤ L :=
      maxEigenvalue_le_of_dotProduct_le hA.isHermitian hA_ub
    have hmax_pos : 0 < hA.isHermitian.maxEigenvalue :=
      lt_of_lt_of_le hA.minEigenvalue_pos hA.isHermitian.minEigenvalue_le_maxEigenvalue
    have hinv_lb : L⁻¹ ≤ hA.inv.isHermitian.minEigenvalue :=
      hA.minEigenvalue_inv ▸ inv_anti₀ hmax_pos hmax
    calc (σ / L) * (u ⬝ᵥ u) = L⁻¹ * (σ * (u ⬝ᵥ u)) := by ring
      _ ≤ L⁻¹ * ((M *ᵥ u) ⬝ᵥ (M *ᵥ u)) := mul_le_mul_of_nonneg_left (hM_lb u) (inv_nonneg.mpr hL.le)
      _ ≤ hA.inv.isHermitian.minEigenvalue * ((M *ᵥ u) ⬝ᵥ (M *ᵥ u)) :=
          mul_le_mul_of_nonneg_right hinv_lb (dotProduct_self_nonneg _)
      _ ≤ (M *ᵥ u) ⬝ᵥ (A⁻¹ *ᵥ (M *ᵥ u)) := hA.inv.isHermitian.minEigenvalue_mul_dotProduct_le _
  · rw [not_nonempty_iff] at hm
    have hMu : M *ᵥ u = 0 := Subsingleton.elim (M *ᵥ u) 0
    have hσu : σ * (u ⬝ᵥ u) ≤ 0 := by have h := hM_lb u; rwa [hMu, dotProduct_zero] at h
    have hnonpos : (σ / L) * (u ⬝ᵥ u) ≤ 0 := by
      rw [show (σ / L) * (u ⬝ᵥ u) = (σ * (u ⬝ᵥ u)) / L by ring]
      exact div_nonpos_of_nonpos_of_nonneg hσu hL.le
    rw [hMu]; simp [hnonpos]

/-- **Quantitative quadratic lower bound for the regularized Schur complement**
`Mᵀ * A⁻¹ * M + α ^ 2 • 1`. -/
theorem dotProduct_mulVec_transpose_mul_inv_mul_add_sq_ge [Fintype k] [DecidableEq k]
    {A : Matrix m m ℝ} (hA : A.PosDef) {M : Matrix m k ℝ} {L σ : ℝ} (hL : 0 < L)
    (hA_ub : ∀ x : m → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ L * (x ⬝ᵥ x))
    (hM_lb : ∀ u : k → ℝ, σ * (u ⬝ᵥ u) ≤ (M *ᵥ u) ⬝ᵥ (M *ᵥ u)) (α : ℝ) (u : k → ℝ) :
    (σ / L + α ^ 2) * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Mᵀ * A⁻¹ * M + α ^ 2 • 1) *ᵥ u) := by
  have h1 := dotProduct_mulVec_transpose_mul_inv_mul_ge hA hL hA_ub hM_lb u
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith

/-- **Operator-norm Schur complement lower bound**: on a nonempty index type `m`,
`‖A‖⁻¹ * ((M *ᵥ u) ⬝ᵥ (M *ᵥ u)) ≤ u ⬝ᵥ ((Mᵀ * A⁻¹ * M) *ᵥ u)`. -/
theorem inv_l2_opNorm_mul_dotProduct_le_transpose_mul_inv_mul [Fintype k] [Nonempty m]
    {A : Matrix m m ℝ} (hA : A.PosDef) (M : Matrix m k ℝ) (u : k → ℝ) :
    ‖A‖⁻¹ * ((M *ᵥ u) ⬝ᵥ (M *ᵥ u)) ≤ u ⬝ᵥ ((Mᵀ * A⁻¹ * M) *ᵥ u) := by
  conv_rhs =>
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  exact (hA.inv_dotProduct_bounds (M *ᵥ u)).1

end ProximalResolvent

/-! ### 3. Full-Row-Rank Gram Matrix and Orthogonal Kernel Projector -/

section KernelProjector

variable {n m : Type*} [Fintype m] [DecidableEq m]

/-- The matrix representing the orthogonal projection onto `ker(A.toEuclideanLin)` in
`EuclideanSpace ℝ m`. -/
noncomputable def kerProjector (A : Matrix n m ℝ) : Matrix m m ℝ :=
  Matrix.toEuclideanLin.symm
    (Submodule.starProjection (LinearMap.ker A.toEuclideanLin)).toLinearMap

/-- Definitional unfolding of `Optimization.kerProjector`. -/
theorem kerProjector_def (A : Matrix n m ℝ) :
    kerProjector A = Matrix.toEuclideanLin.symm
      (Submodule.starProjection (LinearMap.ker A.toEuclideanLin)).toLinearMap := rfl

/-- As a linear map on `EuclideanSpace ℝ m`, `kerProjector A` equals the orthogonal projection
onto `LinearMap.ker A.toEuclideanLin`. -/
theorem toEuclideanLin_kerProjector (A : Matrix n m ℝ) :
    (kerProjector A).toEuclideanLin =
      (Submodule.starProjection (LinearMap.ker A.toEuclideanLin)).toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

/-- Evaluation formula for `(kerProjector A).toEuclideanLin`. -/
@[simp, grind =]
theorem toEuclideanLin_kerProjector_apply (A : Matrix n m ℝ) (x : EuclideanSpace ℝ m) :
    (kerProjector A).toEuclideanLin x =
      Submodule.starProjection (LinearMap.ker A.toEuclideanLin) x := by
  rw [toEuclideanLin_kerProjector]; rfl

/-- `kerProjector A` is real symmetric (`IsHermitian`). -/
theorem isHermitian_kerProjector (A : Matrix n m ℝ) : (kerProjector A).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, toEuclideanLin_kerProjector]
  exact Submodule.starProjection_isSymmetric (K := LinearMap.ker A.toEuclideanLin)

/-- `kerProjector A` is idempotent: `kerProjector A * kerProjector A = kerProjector A`. -/
theorem kerProjector_mul_self (A : Matrix n m ℝ) :
    kerProjector A * kerProjector A = kerProjector A := by
  apply Matrix.toEuclideanLin.injective; ext x : 1
  have hmul : (kerProjector A * kerProjector A).toEuclideanLin x =
      (kerProjector A).toEuclideanLin ((kerProjector A).toEuclideanLin x) :=
    WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec _ _ _).symm
  rw [hmul, toEuclideanLin_kerProjector_apply, toEuclideanLin_kerProjector_apply]
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.starProjection_apply_mem (LinearMap.ker A.toEuclideanLin) x)

/-- `kerProjector A` is positive semidefinite. -/
theorem posSemidef_kerProjector (A : Matrix n m ℝ) : (kerProjector A).PosSemidef := by
  rw [← Matrix.isPositive_toEuclideanLin_iff]
  let K : Submodule ℝ (EuclideanSpace ℝ m) := LinearMap.ker A.toEuclideanLin
  refine ⟨by rw [toEuclideanLin_kerProjector]; exact Submodule.starProjection_isSymmetric (K := K),
    fun x ↦ ?_⟩
  rw [toEuclideanLin_kerProjector_apply]
  simpa using Submodule.re_inner_starProjection_nonneg (K := K) x

/-- Right-multiplication by `kerProjector A` annihilates `A`: `A * kerProjector A = 0`. -/
theorem mul_kerProjector (A : Matrix n m ℝ) : A * kerProjector A = 0 := by
  apply Matrix.toEuclideanLin.injective; ext x
  have hmul : (A * kerProjector A).toEuclideanLin x =
      A.toEuclideanLin ((kerProjector A).toEuclideanLin x) :=
    WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec _ _ _).symm
  have hmem : A.toEuclideanLin ((kerProjector A).toEuclideanLin x) = 0 := by
    rw [toEuclideanLin_kerProjector_apply]
    exact LinearMap.mem_ker.mp
      (Submodule.starProjection_apply_mem (LinearMap.ker A.toEuclideanLin) x)
  rw [hmul, hmem]; simp

/-- Left-multiplication by `kerProjector A` annihilates `Aᵀ`: `kerProjector A * Aᵀ = 0`. -/
theorem kerProjector_mul_transpose (A : Matrix n m ℝ) : kerProjector A * Aᵀ = 0 := by
  have h := congrArg Matrix.transpose (mul_kerProjector A)
  rwa [Matrix.transpose_mul, Matrix.transpose_zero,
    (Matrix.isHermitian_iff_isSymm.mp (isHermitian_kerProjector A)).eq] at h

private lemma starProjection_ker_eq_sum {ι : Type*} [Fintype ι] (A : Matrix n m ℝ)
    (v : OrthonormalBasis ι ℝ (LinearMap.ker A.toEuclideanLin)) (x : EuclideanSpace ℝ m) :
    Submodule.starProjection (LinearMap.ker A.toEuclideanLin) x =
      ∑ l : ι, ⟪(v l : EuclideanSpace ℝ m), x⟫_ℝ • (v l : EuclideanSpace ℝ m) := by
  let K : Submodule ℝ (EuclideanSpace ℝ m) := LinearMap.ker A.toEuclideanLin
  let p : K := ⟨K.starProjection x, Submodule.starProjection_apply_mem K x⟩
  have hcoe : (↑(∑ l : ι, ⟪v l, p⟫_ℝ • v l) : EuclideanSpace ℝ m) = (p : EuclideanSpace ℝ m) :=
    congrArg (Subtype.val : K → EuclideanSpace ℝ m)
      (by simpa only [OrthonormalBasis.repr_apply_apply] using v.sum_repr p)
  simp only [Submodule.coe_sum, SetLike.val_smul] at hcoe
  change (p : EuclideanSpace ℝ m) = _
  rw [← hcoe]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg (· • (v l : EuclideanSpace ℝ m)) ?_
  have horth : ⟪(v l : EuclideanSpace ℝ m), x - K.starProjection x⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero x (v l : EuclideanSpace ℝ m) (v l).property
  conv_rhs => rw [show x = K.starProjection x + (x - K.starProjection x) from
    (add_sub_cancel _ _).symm, inner_add_right, horth, add_zero]
  rfl

/-- **Orthonormal-basis quadratic-form formula** for `kerProjector A`: for any orthonormal basis
`v` of `ker(A.toEuclideanLin)`, `⟪x, (kerProjector A).toEuclideanLin x⟫_ℝ` equals the sum of
squared projections `∑ l, ⟪v l, x⟫_ℝ ^ 2`. -/
theorem inner_toEuclideanLin_kerProjector_eq_sum_sq {ι : Type*} [Fintype ι] (A : Matrix n m ℝ)
    (v : OrthonormalBasis ι ℝ (LinearMap.ker A.toEuclideanLin)) (x : EuclideanSpace ℝ m) :
    ⟪x, (kerProjector A).toEuclideanLin x⟫_ℝ =
      ∑ l : ι, (⟪(v l : EuclideanSpace ℝ m), x⟫_ℝ) ^ 2 := by
  rw [toEuclideanLin_kerProjector_apply, starProjection_ker_eq_sum A v x, inner_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [inner_smul_right, real_inner_comm x (v l : EuclideanSpace ℝ m), sq]

/-- **Orthonormal-basis rank-one sum formula** for `kerProjector A`:
`kerProjector A = ∑ l, Matrix.of (fun i j ↦ (v l) i * (v l) j)`. -/
theorem kerProjector_eq_sum_of_orthonormalBasis {ι : Type*} [Fintype ι] (A : Matrix n m ℝ)
    (v : OrthonormalBasis ι ℝ (LinearMap.ker A.toEuclideanLin)) :
    kerProjector A = ∑ l : ι,
      Matrix.of (fun i j ↦ (v l : EuclideanSpace ℝ m) i * (v l : EuclideanSpace ℝ m) j) := by
  apply Matrix.toEuclideanLin.injective; ext x i
  rw [toEuclideanLin_kerProjector_apply, starProjection_ker_eq_sum A v x, map_sum,
    LinearMap.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  change ⟪(v l : EuclideanSpace ℝ m), x⟫_ℝ * (v l : EuclideanSpace ℝ m).ofLp i =
    ∑ j : m, ((v l : EuclideanSpace ℝ m).ofLp i * (v l : EuclideanSpace ℝ m).ofLp j) * x.ofLp j
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp only [dotProduct]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `ν₂ • kerProjector A` is real symmetric (`IsHermitian`). -/
theorem isHermitian_smul_kerProjector (A : Matrix n m ℝ) (ν₂ : ℝ) :
    (ν₂ • kerProjector A).IsHermitian :=
  (isHermitian_kerProjector A).smul (IsSelfAdjoint.all ν₂)

/-- On a nonempty index type `m`, the largest eigenvalue of `ν₂ • kerProjector A` (`ν₂ ≥ 0`) is
at most `ν₂`. -/
theorem maxEigenvalue_smul_kerProjector_le [Nonempty m] (A : Matrix n m ℝ) {ν₂ : ℝ}
    (hν₂ : 0 ≤ ν₂) : (isHermitian_smul_kerProjector A ν₂).maxEigenvalue ≤ ν₂ := by
  refine maxEigenvalue_le_of_dotProduct_le (isHermitian_smul_kerProjector A ν₂) fun d ↦ ?_
  let x : EuclideanSpace ℝ m := WithLp.toLp 2 d
  let K : Submodule ℝ (EuclideanSpace ℝ m) := LinearMap.ker A.toEuclideanLin
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← real_inner_toEuclideanLin_eq_dotProduct (kerProjector A) x x,
    toEuclideanLin_kerProjector_apply, inner_self_starProjection_eq_norm_sq K x,
    ← real_norm_sq_eq_dotProduct x]
  exact mul_le_mul_of_nonneg_left
    (sq_le_sq' (by linarith [norm_nonneg (Submodule.starProjection K x), norm_nonneg x])
      (K.norm_starProjection_apply_le x)) hν₂

/-- Two-sided Euclidean quadratic-form bounds for `ν₂ • kerProjector A` (`ν₂ ≥ 0`):
`0 ≤ ⟪x, (ν₂ • kerProjector A).toEuclideanLin x⟫_ℝ ≤ maxEigenvalue * ‖x‖ ^ 2`. -/
theorem inner_smul_kerProjector_bounds [Nonempty m] (A : Matrix n m ℝ) {ν₂ : ℝ} (hν₂ : 0 ≤ ν₂)
    (x : EuclideanSpace ℝ m) :
    0 ≤ ⟪x, (ν₂ • kerProjector A).toEuclideanLin x⟫_ℝ ∧
      ⟪x, (ν₂ • kerProjector A).toEuclideanLin x⟫_ℝ ≤
        (isHermitian_smul_kerProjector A ν₂).maxEigenvalue * ‖x‖ ^ 2 :=
  ⟨by rw [real_inner_toEuclideanLin_eq_dotProduct]
      simpa only [star_trivial] using
        ((posSemidef_kerProjector A).smul hν₂).dotProduct_mulVec_nonneg x.ofLp,
    by simpa only [RCLike.re_to_real] using
      (isHermitian_smul_kerProjector A ν₂).re_inner_le_maxEigenvalue_mul_norm_sq x⟩

section GramAndProjector

variable [Fintype n]

/-- `ν₁ • (Aᵀ * A) + ν₂ • kerProjector A` is real symmetric (`IsHermitian`). -/
theorem isHermitian_gram_add_kerProjector (A : Matrix n m ℝ) (ν₁ ν₂ : ℝ) :
    (ν₁ • (Aᵀ * A) + ν₂ • kerProjector A).IsHermitian := by
  have h1 : (Aᵀ * A).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self A
  exact (h1.smul (IsSelfAdjoint.all ν₁)).add
    ((isHermitian_kerProjector A).smul (IsSelfAdjoint.all ν₂))

/-- **Positivity of `ν₁ Aᵀ A + ν₂ P`**: for any `A : Matrix n m ℝ` and `ν₁, ν₂ > 0`,
`ν₁ • (Aᵀ * A) + ν₂ • kerProjector A` is positive definite. -/
theorem posDef_gram_add_kerProjector (A : Matrix n m ℝ) {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    (ν₁ • (Aᵀ * A) + ν₂ • kerProjector A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_gram_add_kerProjector A ν₁ ν₂)
    fun d hd ↦ ?_
  let x : EuclideanSpace ℝ m := WithLp.toLp 2 d
  rw [star_trivial, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_mulVec_transpose_mul_self,
    ← real_inner_toEuclideanLin_eq_dotProduct (kerProjector A) x x,
    toEuclideanLin_kerProjector_apply,
    inner_self_starProjection_eq_norm_sq (LinearMap.ker A.toEuclideanLin) x]
  by_cases hAd : A *ᵥ d = 0
  · rw [Submodule.starProjection_eq_self_iff.mpr (WithLp.ofLp_injective 2 hAd),
      real_norm_sq_eq_dotProduct]
    linarith [mul_nonneg hν₁.le (dotProduct_self_nonneg (A *ᵥ d)),
      mul_pos hν₂ ((dotProduct_self_pos_iff d).mpr hd)]
  · linarith [mul_pos hν₁ ((dotProduct_self_pos_iff _).mpr hAd),
      mul_nonneg hν₂.le (sq_nonneg ‖Submodule.starProjection (LinearMap.ker A.toEuclideanLin) x‖)]

/-- On a nonempty index type `m`, `ν₁ • (Aᵀ * A) + ν₂ • kerProjector A` has strictly positive
minimum eigenvalue when `ν₁, ν₂ > 0`. -/
theorem minEigenvalue_gram_add_kerProjector_pos [Nonempty m] (A : Matrix n m ℝ) {ν₁ ν₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    0 < (isHermitian_gram_add_kerProjector A ν₁ ν₂).minEigenvalue :=
  (posDef_gram_add_kerProjector A hν₁ hν₂).minEigenvalue_pos

/-- Euclidean lower quadratic-form bound via `minEigenvalue` for
`ν₁ • (Aᵀ * A) + ν₂ • kerProjector A`. -/
theorem minEigenvalue_mul_norm_sq_le_gram_add_kerProjector [Nonempty m] (A : Matrix n m ℝ)
    (ν₁ ν₂ : ℝ) (x : EuclideanSpace ℝ m) :
    (isHermitian_gram_add_kerProjector A ν₁ ν₂).minEigenvalue * ‖x‖ ^ 2 ≤
      ⟪x, (ν₁ • (Aᵀ * A) + ν₂ • kerProjector A).toEuclideanLin x⟫_ℝ := by
  simpa only [RCLike.re_to_real] using
    (isHermitian_gram_add_kerProjector A ν₁ ν₂).minEigenvalue_mul_norm_sq_le_re_inner x

end GramAndProjector

end KernelProjector

section FullRowRank

variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Full-row-rank Gram matrix positivity**: if `Aᵀ.mulVec` is injective, then `A * Aᵀ` is
positive definite. -/
theorem posDef_mul_transpose_of_injective {A : Matrix n m ℝ}
    (hA : Function.Injective Aᵀ.mulVec) : (A * Aᵀ).PosDef := by
  have hinj : Function.Injective (Matrix.vecMul · A) := by simpa only [← mulVec_transpose] using hA
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.mul_conjTranspose_self A hinj

/-- Full-row-rank characterization: `Aᵀ.mulVec` is injective if and only if `A.mulVec` is
surjective. -/
theorem injective_transpose_mulVec_iff_surjective_mulVec (A : Matrix n m ℝ) :
    Function.Injective Aᵀ.mulVec ↔ Function.Surjective A.mulVec := by
  classical
  refine ⟨fun hA y ↦ ?_, fun hsurj y₁ y₂ heq ↦ ?_⟩
  · have hu : IsUnit (A * Aᵀ) := (posDef_mul_transpose_of_injective hA).isUnit
    refine ⟨(Aᵀ * (A * Aᵀ)⁻¹) *ᵥ y, ?_⟩
    rw [mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv (A * Aᵀ) ((Matrix.isUnit_iff_isUnit_det _).mp hu), one_mulVec]
  · have hdiff : Aᵀ *ᵥ (y₁ - y₂) = 0 := by rw [mulVec_sub, heq, sub_self]
    obtain ⟨x, hx⟩ := hsurj (y₁ - y₂)
    have hdot : (y₁ - y₂) ⬝ᵥ (y₁ - y₂) = 0 := by
      conv_lhs => rhs; rw [← hx]
      rw [dotProduct_mulVec, ← mulVec_transpose, hdiff, zero_dotProduct]
    exact sub_eq_zero.mp (by_contra fun hne ↦ ((dotProduct_self_pos_iff _).mpr hne).ne' hdot)

variable [DecidableEq n]

/-- If `Aᵀ.mulVec` is injective, then `A * Aᵀ` is invertible (`IsUnit`). -/
theorem isUnit_mul_transpose_of_injective {A : Matrix n m ℝ}
    (hA : Function.Injective Aᵀ.mulVec) : IsUnit (A * Aᵀ) :=
  (posDef_mul_transpose_of_injective hA).isUnit

/-- **Full-row-rank right-inverse identity**: `A * (Aᵀ * (A * Aᵀ)⁻¹) = 1`. -/
theorem mul_rightInverse_eq_one {A : Matrix n m ℝ} (hA : Function.Injective Aᵀ.mulVec) :
    A * (Aᵀ * (A * Aᵀ)⁻¹) = 1 := by
  rw [← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv (A * Aᵀ)
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose_of_injective hA))

variable [DecidableEq m]

/-- **Left-inverse recovery identity for `Aᵀ`**: if `Aᵀ.mulVec` is injective, then every
`p : EuclideanSpace ℝ n` is recovered from `Aᵀ.toEuclideanLin p` via `((A * Aᵀ)⁻¹ * A)`. -/
theorem leftInverse_transpose_toEuclideanLin {A : Matrix n m ℝ}
    (hA : Function.Injective Aᵀ.mulVec) (p : EuclideanSpace ℝ n) :
    p = ((A * Aᵀ)⁻¹ * A).toEuclideanLin (Aᵀ.toEuclideanLin p) := by
  apply WithLp.ofLp_injective 2
  change p.ofLp = ((A * Aᵀ)⁻¹ * A) *ᵥ (Aᵀ *ᵥ p.ofLp)
  rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul (A * Aᵀ)
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose_of_injective hA)), one_mulVec]

/-- **Full-row-rank norm bound**: if `Aᵀ.mulVec` is injective, then
`‖p‖ ≤ ‖((A * Aᵀ)⁻¹ * A).toEuclideanLin.toContinuousLinearMap‖ * ‖Aᵀ.toEuclideanLin p‖`. -/
theorem norm_le_opNorm_mul_norm_transpose {A : Matrix n m ℝ}
    (hA : Function.Injective Aᵀ.mulVec) (p : EuclideanSpace ℝ n) :
    ‖p‖ ≤ ‖((A * Aᵀ)⁻¹ * A).toEuclideanLin.toContinuousLinearMap‖ * ‖Aᵀ.toEuclideanLin p‖ := by
  conv_lhs => rw [leftInverse_transpose_toEuclideanLin hA p]
  exact ((A * Aᵀ)⁻¹ * A).toEuclideanLin.toContinuousLinearMap.le_opNorm (Aᵀ.toEuclideanLin p)

end FullRowRank

/-! ### 4. Concrete `Fin 2` Positive and Sharpness Witnesses -/

section Witnesses

/-- **Concrete `Fin 2` Debreu threshold witness**: for the indefinite symmetric matrix
`B = diag(1, -1)` and `M = [[0], [1]]`, `B` is strictly positive on `ker(Mᵀ) \ {0}` and not
positive definite, `B + ρ • (M * Mᵀ)` is positive definite for all `ρ > 1`, and fails to be
positive definite at the sharp threshold `ρ = 1`. -/
theorem exists_debreu_indefinite_threshold_witness_fin2 :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (M : Matrix (Fin 2) (Fin 1) ℝ),
      B.IsSymm ∧ (∀ d : Fin 2 → ℝ, d ≠ 0 → Mᵀ *ᵥ d = 0 → 0 < d ⬝ᵥ (B *ᵥ d)) ∧ ¬ B.PosDef ∧
      (∀ ρ : ℝ, 1 < ρ → (B + ρ • (M * Mᵀ)).PosDef) ∧ ¬ (B + (1 : ℝ) • (M * Mᵀ)).PosDef := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  let M : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 0 else 1
  have hB_symm : B.IsSymm := Matrix.isSymm_diagonal _
  have hMM : M * Mᵀ = Matrix.diagonal ![(0 : ℝ), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Matrix.diagonal]
  have hB_quad : ∀ d : Fin 2 → ℝ, d ⬝ᵥ (B *ᵥ d) = d 0 ^ 2 - d 1 ^ 2 := fun d ↦ by
    simp [B, dotProduct, mulVec_diagonal, Fin.sum_univ_two]; ring
  refine ⟨B, M, hB_symm, ?_, ?_, ?_, ?_⟩
  · intro d hd hker
    have hd1 : d 1 = 0 := by simpa [M, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hker 0
    have hd0 : d 0 ≠ 0 := fun h0 ↦ hd <| funext fun i ↦ by fin_cases i <;> assumption
    rw [hB_quad, hd1]; nlinarith [sq_pos_of_ne_zero hd0]
  · intro hpd
    have hneg := hpd.dotProduct_mulVec_pos (x := ![0, 1]) fun h ↦ by simpa using congrFun h 1
    rw [star_trivial, hB_quad] at hneg; norm_num at hneg
  · intro ρ hρ
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_add_smul_mul_transpose hB_symm M ρ)
      fun d hd ↦ ?_
    rw [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hB_quad, hMM, show d ⬝ᵥ (Matrix.diagonal ![(0 : ℝ), 1] *ᵥ d) = d 1 ^ 2 by
        simp [dotProduct, mulVec_diagonal, Fin.sum_univ_two, sq]]
    have hne : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hd <| funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2]
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (d 1)]
    · nlinarith [sq_nonneg (d 0), sq_pos_of_ne_zero h1]
  · intro hpd
    have hzero := hpd.dotProduct_mulVec_pos (x := ![0, 1]) fun h ↦ by simpa using congrFun h 1
    rw [star_trivial, add_mulVec, one_smul, dotProduct_add, hB_quad, hMM] at hzero
    simp [dotProduct, mulVec_diagonal, Fin.sum_univ_two] at hzero

/-- **Sharpness witness for the proximal resolvent bound on `Fin 2`**: for any `γ > 0` and `c > 0`,
`N = diag(γ, 2γ)` satisfies `N ⪰ γ I` and attains the exact spectral lower bound
`d ⬝ᵥ ((N * (1 + c • N)⁻¹) *ᵥ d) = (γ / (1 + c * γ)) * (d ⬝ᵥ d)` at `d = ![1, 0]`. -/
theorem exists_proximal_resolvent_sharp_witness_fin2 {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    ∃ (N : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
      N.IsHermitian ∧ (∀ x : Fin 2 → ℝ, γ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (N *ᵥ x)) ∧ d ≠ 0 ∧
      d ⬝ᵥ ((N * (1 + c • N)⁻¹) *ᵥ d) = (γ / (1 + c * γ)) * (d ⬝ᵥ d) := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![γ, 2 * γ]
  let d : Fin 2 → ℝ := ![1, 0]
  have h1cN_eq : 1 + c • N = Matrix.diagonal ![1 + c * γ, 1 + c * (2 * γ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.diagonal]
  have hinv_eq : (1 + c • N)⁻¹ = Matrix.diagonal ![(1 + c * γ)⁻¹, (1 + c * (2 * γ))⁻¹] := by
    apply Matrix.inv_eq_right_inv; rw [h1cN_eq, Matrix.diagonal_mul_diagonal]
    have h0 : 1 + c * γ ≠ 0 := by positivity
    have h1 : 1 + c * (2 * γ) ≠ 0 := by positivity
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, h0, h1]
  refine ⟨N, d, Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _), ?_,
    fun h ↦ by simpa [d] using congrFun h 0, ?_⟩
  · intro x
    simp only [N, dotProduct, mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
  · rw [hinv_eq]
    simp only [N, d, Matrix.diagonal_mul_diagonal, dotProduct, mulVec_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- **Concrete `Fin 2` Gram + kernel-projector witness**: for the full-row-rank matrix
`A = [1, 0] : Matrix (Fin 1) (Fin 2) ℝ`, `Aᵀ * A = diag(1, 0)` and `kerProjector A = diag(0, 1)`;
neither matrix alone is positive definite, whereas `ν₁ • (Aᵀ * A) + ν₂ • kerProjector A` is
positive definite for all `ν₁, ν₂ > 0`. -/
theorem exists_gram_kerProjector_witness_fin2 :
    ∃ A : Matrix (Fin 1) (Fin 2) ℝ,
      Function.Injective Aᵀ.mulVec ∧ Aᵀ * A = Matrix.diagonal ![(1 : ℝ), 0] ∧
      kerProjector A = Matrix.diagonal ![(0 : ℝ), 1] ∧ ¬ (Aᵀ * A).PosDef ∧
      ¬ (kerProjector A).PosDef ∧
      (∀ ν₁ ν₂ : ℝ, 0 < ν₁ → 0 < ν₂ → (ν₁ • (Aᵀ * A) + ν₂ • kerProjector A).PosDef) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hAtA : Aᵀ * A = Matrix.diagonal ![(1 : ℝ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Matrix.diagonal]
  have hP : kerProjector A = Matrix.diagonal ![(0 : ℝ), 1] := by
    apply Matrix.toEuclideanLin.injective; ext x i
    rw [toEuclideanLin_kerProjector_apply]
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, x.ofLp 1]
    have hp_mem : p ∈ LinearMap.ker A.toEuclideanLin := by
      change A.toEuclideanLin p = 0
      apply WithLp.ofLp_injective 2; ext r; fin_cases r; simp [A, p, Matrix.mulVec_eq_sum]
    have hp_orth : ∀ w ∈ LinearMap.ker A.toEuclideanLin, ⟪x - p, w⟫_ℝ = 0 := fun w hw ↦ by
      have hw0 : w.ofLp 0 = 0 := by
        simpa [A, mulVec, dotProduct, Fin.sum_univ_two] using congrFun (congrArg WithLp.ofLp hw) 0
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [dotProduct, Fin.sum_univ_two, p, hw0]
    rw [Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem hp_orth]
    fin_cases i <;> simp [p, Matrix.toLpLin_apply, mulVec_diagonal]
  have hinj : Function.Injective Aᵀ.mulVec := fun y₁ y₂ heq ↦ by
    ext r; fin_cases r; simpa [A, mulVec, dotProduct] using congrFun heq 0
  refine ⟨A, hinj, hAtA, hP, ?_, ?_, fun _ _ hν₁ hν₂ ↦ posDef_gram_add_kerProjector A hν₁ hν₂⟩
  · intro hpd; rw [hAtA] at hpd
    have h := hpd.dotProduct_mulVec_pos (x := ![0, 1]) fun h0 ↦ by simpa using congrFun h0 1
    simp [dotProduct, mulVec_diagonal, Fin.sum_univ_two] at h
  · intro hpd; rw [hP] at hpd
    have h := hpd.dotProduct_mulVec_pos (x := ![1, 0]) fun h0 ↦ by simpa using congrFun h0 0
    simp [dotProduct, mulVec_diagonal, Fin.sum_univ_two] at h

end Witnesses

end Optimization
