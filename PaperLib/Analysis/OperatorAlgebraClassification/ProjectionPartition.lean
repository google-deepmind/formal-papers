module

public import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
public import PaperLib.Analysis.OperatorAlgebraClassification.DixmierAverage
public import PaperLib.Analysis.OperatorAlgebraClassification.StandardHypertrace
public import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
public import PaperLib.Analysis.OperatorAlgebraClassification.FactorTrace

import Mathlib.Data.ZMod.Basic

/-!
# GNS Projection Helpers, Discrete Fourier Characters, and Equal-Dimension Partitions

This module collects GNS $L^2$-norm projection identities, discrete Fourier character
orthogonality on $\mathbb{Z}/N\mathbb{Z}$, and equal-dimension projection partitioning
lemmas in a concrete Type $\mathrm{II}_1$ factor.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal NNReal

namespace VonNeumannAlgebra

section GNSProjectionHelpers

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma norm_sum_sq_of_orth {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {ι : Type*} (s : Finset ι) (v : ι → K)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h0 : ⟪v a, ∑ i ∈ s, v i⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi ↦
        horth a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    have hpyth : ‖v a + ∑ i ∈ s, v i‖ ^ 2 = ‖v a‖ ^ 2 + ‖∑ i ∈ s, v i‖ ^ 2 := by
      have h1 := norm_add_sq (𝕜 := ℂ) (v a) (∑ i ∈ s, v i)
      rw [RCLike.re_eq_complex_re, h0, Complex.zero_re] at h1
      linarith
    rw [hpyth, ih (fun i hi j hj hij ↦
      horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

/-- Nonunital GNS inner product identity. -/
theorem inner_toGNS_nu (τ : A →ₚ[ℂ] ℂ) (a b : A) :
    ⟪τ.toGNS a, τ.toGNS b⟫_ℂ = τ (star a * b) := by
  simp only [PositiveLinearMap.toGNS_apply, UniformSpace.Completion.inner_coe]
  exact PositiveLinearMap.preGNS_inner_def (f := τ) (τ.toPreGNS a) (τ.toPreGNS b)

/-- Nonunital GNS squared norm identity. -/
theorem norm_toGNS_sq_eq_re_nu (τ : A →ₚ[ℂ] ℂ) (a : A) :
    ‖τ.toGNS a‖ ^ 2 = (τ (star a * a)).re := by
  have h : ((‖τ.toGNS a‖ ^ 2 : ℝ) : ℂ) = τ (star a * a) := by
    rw [← inner_toGNS_nu τ a a, inner_self_eq_norm_sq_to_K]
    exact Complex.ofReal_pow ‖τ.toGNS a‖ 2
  have hre := congrArg Complex.re h
  rwa [Complex.ofReal_re] at hre

/-- For a star projection $p$, $\|p\|_2^2 = \mathrm{Re}\,\tau(p)$. -/
theorem norm_toGNS_proj_sq (τ : A →ₚ[ℂ] ℂ) {p : A} (hp : IsStarProjection p) :
    ‖τ.toGNS p‖ ^ 2 = (τ p).re := by
  rw [norm_toGNS_sq_eq_re_nu, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]

/-- Left multiplication by orthogonal projections gives orthogonal GNS vectors. -/
theorem inner_toGNS_orth_left (τ : A →ₚ[ℂ] ℂ) {p q : A} (hp : IsStarProjection p)
    (hpq : p * q = 0) (a b : A) :
    ⟪τ.toGNS (p * a), τ.toGNS (q * b)⟫_ℂ = 0 := by
  rw [inner_toGNS_nu, star_mul, hp.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc p, hpq,
    zero_mul, mul_zero, map_zero]

/-- Pythagorean identity for left multiplication by pairwise orthogonal projections. -/
theorem norm_toGNS_sum_sq_left (τ : A →ₚ[ℂ] ℂ) {ι : Type*} (s : Finset ι) (p : ι → A)
    (hp : ∀ i ∈ s, IsStarProjection (p i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0) (x : A) :
    ‖τ.toGNS ((∑ i ∈ s, p i) * x)‖ ^ 2 = ∑ i ∈ s, ‖τ.toGNS (p i * x)‖ ^ 2 := by
  rw [Finset.sum_mul, map_sum]
  exact norm_sum_sq_of_orth s (fun i ↦ τ.toGNS (p i * x))
    (fun i hi j hj hij ↦ inner_toGNS_orth_left τ (hp i hi) (horth i hi j hj hij) x x)

/-- Left projection contracts the GNS $L^2$-norm. -/
theorem norm_toGNS_proj_mul_le (τ : A →ₚ[ℂ] ℂ) {p : A} (hp : IsStarProjection p) (x : A) :
    ‖τ.toGNS (p * x)‖ ^ 2 ≤ ‖τ.toGNS x‖ ^ 2 := by
  have hsplit : x = p * x + (x - p * x) := (add_sub_cancel _ _).symm
  have horth : ⟪τ.toGNS (p * x), τ.toGNS (x - p * x)⟫_ℂ = 0 := by
    rw [inner_toGNS_nu, star_mul, hp.isSelfAdjoint.star_eq, mul_sub,
      mul_assoc (star x) p (p * x), ← mul_assoc p p x, hp.isIdempotentElem.eq,
      ← mul_assoc (star x) p x, sub_self, map_zero]
  have hpyth : ‖τ.toGNS x‖ ^ 2 = ‖τ.toGNS (p * x)‖ ^ 2 + ‖τ.toGNS (x - p * x)‖ ^ 2 := by
    conv_lhs => rw [hsplit, map_add]
    have h1 := norm_add_sq (𝕜 := ℂ) (τ.toGNS (p * x)) (τ.toGNS (x - p * x))
    rw [RCLike.re_eq_complex_re, horth, Complex.zero_re] at h1
    linarith
  nlinarith [sq_nonneg ‖τ.toGNS (x - p * x)‖]

/-- Cauchy–Schwarz bound for a positive linear functional via GNS vectors. -/
theorem norm_apply_star_mul_le (τ : A →ₚ[ℂ] ℂ) (a b : A) :
    ‖τ (star a * b)‖ ≤ ‖τ.toGNS a‖ * ‖τ.toGNS b‖ := by
  rw [← inner_toGNS_nu τ a b]
  exact norm_inner_le_norm (τ.toGNS a) (τ.toGNS b)

/-- Pythagorean identity for a real linear combination of pairwise orthogonal projections. -/
theorem norm_toGNS_sum_smul_proj_sq (τ : A →ₚ[ℂ] ℂ) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (p : ι → A) (hp : ∀ i ∈ s, IsStarProjection (p i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0) :
    ‖τ.toGNS (∑ i ∈ s, (c i : ℂ) • p i)‖ ^ 2 = ∑ i ∈ s, (c i) ^ 2 * (τ (p i)).re := by
  rw [map_sum]
  rw [norm_sum_sq_of_orth s (fun i ↦ τ.toGNS ((c i : ℂ) • p i))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_toGNS_proj_sq τ (hp i hi)]
  · intro i hi j hj hij
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, inner_toGNS_nu,
      (hp i hi).isSelfAdjoint.star_eq, horth i hi j hj hij, map_zero, mul_zero, mul_zero]

/-- Pinching inequality in $\|\cdot\|_2$ using only traciality $\tau(a b) = \tau(b a)$. -/
theorem norm_toGNS_pinch_le_comm {τ : A →ₚ[ℂ] ℂ} (hτ_comm : ∀ a b : A, τ (a * b) = τ (b * a))
    {ι : Type*} (s : Finset ι) (p : ι → A) (hp : ∀ i ∈ s, IsStarProjection (p i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0) (x : A) :
    ∑ i ∈ s, ‖τ.toGNS (p i * x * p i)‖ ^ 2 ≤
      ‖τ.toGNS ((∑ i ∈ s, p i) * x * (∑ i ∈ s, p i))‖ ^ 2 := by
  have hstar : ∀ a : A, ‖τ.toGNS (star a)‖ = ‖τ.toGNS a‖ := fun a ↦ by
    have hsq : ‖τ.toGNS (star a)‖ ^ 2 = ‖τ.toGNS a‖ ^ 2 := by
      rw [norm_toGNS_sq_eq_re_nu, norm_toGNS_sq_eq_re_nu, star_star, hτ_comm a (star a)]
    nlinarith [norm_nonneg (τ.toGNS (star a)), norm_nonneg (τ.toGNS a)]
  have hright : ∀ {q : A}, IsStarProjection q → ∀ y : A,
      ‖τ.toGNS (y * q)‖ ^ 2 ≤ ‖τ.toGNS y‖ ^ 2 := fun {q} hq y ↦ by
    have h1 := norm_toGNS_proj_mul_le τ hq (star y)
    rw [hstar] at h1
    have h2 : ‖τ.toGNS (y * q)‖ = ‖τ.toGNS (q * star y)‖ := by
      rw [← hstar (y * q), star_mul, hq.isSelfAdjoint.star_eq]
    rw [h2]; exact h1
  calc ∑ i ∈ s, ‖τ.toGNS (p i * x * p i)‖ ^ 2
      ≤ ∑ i ∈ s, ‖τ.toGNS (p i * (x * ∑ j ∈ s, p j))‖ ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hmul : p i * (x * ∑ j ∈ s, p j) * p i = p i * x * p i := by
          rw [mul_assoc (p i), mul_assoc x, Finset.sum_mul, Finset.sum_eq_single i]
          · rw [(hp i hi).isIdempotentElem.eq, mul_assoc]
          · intro j hj hji; exact horth j hj i hi hji
          · intro hni; exact absurd hi hni
        rw [← hmul]
        exact hright (hp i hi) (p i * (x * ∑ j ∈ s, p j))
    _ = ‖τ.toGNS ((∑ i ∈ s, p i) * (x * ∑ j ∈ s, p j))‖ ^ 2 :=
        (norm_toGNS_sum_sq_left τ s p hp horth (x * ∑ j ∈ s, p j)).symm
    _ = ‖τ.toGNS ((∑ i ∈ s, p i) * x * (∑ i ∈ s, p i))‖ ^ 2 := by rw [mul_assoc]

/-- Least-squares optimality of the conditional scalar $\alpha = \tau(p x p) / \tau(p)$
in the corner $p A p$. -/
theorem norm_toGNS_sub_scalar_proj_sq (τ : A →ₚ[ℂ] ℂ) {p : A} (hp : IsStarProjection p)
    (hp_pos : 0 < (τ p).re) (x : A) (c : ℂ) :
    ‖τ.toGNS (p * x * p - c • p)‖ ^ 2 =
      ‖τ.toGNS (p * x * p - (τ (p * x * p) / τ p) • p)‖ ^ 2 +
        ‖τ (p * x * p) / τ p - c‖ ^ 2 * (τ p).re := by
  set α : ℂ := τ (p * x * p) / τ p
  have hτp_ne : τ p ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hp_pos; exact lt_irrefl 0 hp_pos
  have hdecomp : p * x * p - c • p = (p * x * p - α • p) + (α - c) • p := by
    rw [sub_smul]; abel
  have horth : ⟪τ.toGNS (p * x * p - α • p), τ.toGNS ((α - c) • p)⟫_ℂ = 0 := by
    have hinner : ⟪τ.toGNS p, τ.toGNS (p * x * p - α • p)⟫_ℂ = 0 := by
      rw [inner_toGNS_nu, hp.isSelfAdjoint.star_eq, mul_sub, mul_smul_comm, ← mul_assoc,
        ← mul_assoc, hp.isIdempotentElem.eq, map_sub, map_smul,
        smul_eq_mul, div_mul_cancel₀ _ hτp_ne, sub_self]
    have hinner' : ⟪τ.toGNS (p * x * p - α • p), τ.toGNS p⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hinner, map_zero]
    rw [map_smul, inner_smul_right, hinner', mul_zero]
  rw [hdecomp, map_add]
  have hpyth := norm_add_sq (𝕜 := ℂ) (τ.toGNS (p * x * p - α • p)) (τ.toGNS ((α - c) • p))
  rw [RCLike.re_eq_complex_re, horth, Complex.zero_re, mul_zero, add_zero] at hpyth
  rw [hpyth, map_smul, norm_smul, mul_pow, norm_toGNS_proj_sq τ hp]

end GNSProjectionHelpers

section TracialGNSProjectionHelpers

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Right multiplication by orthogonal projections gives orthogonal GNS vectors for a trace. -/
theorem inner_toGNS_orth_right {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {p q : A}
    (hp : IsStarProjection p) (hqp : q * p = 0) (a b : A) :
    ⟪τ.toGNS (a * p), τ.toGNS (b * q)⟫_ℂ = 0 := by
  rw [inner_toGNS, star_mul, hp.isSelfAdjoint.star_eq, hτ.map_mul_comm (p * star a),
    mul_assoc b, ← mul_assoc q, hqp, zero_mul, mul_zero, map_zero]

/-- Pythagorean identity for right multiplication by pairwise orthogonal projections. -/
theorem norm_toGNS_sum_sq_right {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {ι : Type*}
    (s : Finset ι) (p : ι → A) (hp : ∀ i ∈ s, IsStarProjection (p i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0) (x : A) :
    ‖τ.toGNS (x * ∑ i ∈ s, p i)‖ ^ 2 = ∑ i ∈ s, ‖τ.toGNS (x * p i)‖ ^ 2 := by
  rw [Finset.mul_sum, map_sum]
  exact norm_sum_sq_of_orth s (fun i ↦ τ.toGNS (x * p i))
    (fun i hi j hj hij ↦ inner_toGNS_orth_right hτ (hp i hi) (horth j hj i hi hij.symm) x x)

/-- Right projection contracts the GNS $L^2$-norm for a tracial state. -/
theorem norm_toGNS_mul_proj_le {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {p : A}
    (hp : IsStarProjection p) (x : A) :
    ‖τ.toGNS (x * p)‖ ^ 2 ≤ ‖τ.toGNS x‖ ^ 2 := by
  have h1 := norm_toGNS_proj_mul_le τ hp (star x)
  rw [norm_toGNS_star hτ] at h1
  have h2 : ‖τ.toGNS (x * p)‖ = ‖τ.toGNS (p * star x)‖ := by
    rw [← norm_toGNS_star hτ (x * p), star_mul, hp.isSelfAdjoint.star_eq]
  rw [h2]; exact h1

/-- Pinching inequality in $\|\cdot\|_2$: for pairwise orthogonal projections summing to $e$,
$\sum_i \|p_i x p_i\|_2^2 \le \|e x e\|_2^2$. -/
theorem norm_toGNS_pinch_le {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {ι : Type*}
    (s : Finset ι) (p : ι → A) (hp : ∀ i ∈ s, IsStarProjection (p i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0) (x : A) :
    ∑ i ∈ s, ‖τ.toGNS (p i * x * p i)‖ ^ 2 ≤
      ‖τ.toGNS ((∑ i ∈ s, p i) * x * (∑ i ∈ s, p i))‖ ^ 2 :=
  norm_toGNS_pinch_le_comm hτ.map_mul_comm s p hp horth x

/-- Subdivision monotonicity: refining a projection $p = \sum_i q_i$ cannot increase the
total squared $L^2$-distance to block scalars. -/
theorem sum_norm_toGNS_sub_scalar_le {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {ι : Type*} (s : Finset ι) (q : ι → A) (hq : ∀ i ∈ s, IsStarProjection (q i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → q i * q j = 0)
    (hq_pos : ∀ i ∈ s, 0 < (τ (q i)).re) (x : A) (c : ℂ) :
    ∑ i ∈ s, ‖τ.toGNS (q i * x * q i - (τ (q i * x * q i) / τ (q i)) • q i)‖ ^ 2 ≤
      ‖τ.toGNS ((∑ i ∈ s, q i) * x * (∑ i ∈ s, q i) - c • (∑ i ∈ s, q i))‖ ^ 2 := by
  set p : A := ∑ i ∈ s, q i
  have h1 : ∑ i ∈ s, ‖τ.toGNS (q i * x * q i - (τ (q i * x * q i) / τ (q i)) • q i)‖ ^ 2 ≤
      ∑ i ∈ s, ‖τ.toGNS (q i * x * q i - c • q i)‖ ^ 2 := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [norm_toGNS_sub_scalar_proj_sq τ (hq i hi) (hq_pos i hi) x c]
    nlinarith [sq_nonneg ‖τ (q i * x * q i) / τ (q i) - c‖, hq_pos i hi]
  have h2 : ∑ i ∈ s, ‖τ.toGNS (q i * x * q i - c • q i)‖ ^ 2 =
      ∑ i ∈ s, ‖τ.toGNS (q i * (x - c • 1) * q i)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, (hq i hi).isIdempotentElem.eq]
  have h3 : p * (x - c • 1) * p = p * x * p - c • p := by
    have hp : IsStarProjection p := by
      refine ⟨?_, ?_⟩
      · change p * p = p
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · exact (hq i hi).isIdempotentElem.eq
        · intro j hj hji; exact horth i hi j hj hji.symm
        · intro hni; exact absurd hi hni
      · change star p = p
        rw [star_sum]
        exact Finset.sum_congr rfl fun i hi ↦ (hq i hi).isSelfAdjoint.star_eq
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hp.isIdempotentElem.eq]
  calc ∑ i ∈ s, ‖τ.toGNS (q i * x * q i - (τ (q i * x * q i) / τ (q i)) • q i)‖ ^ 2
      ≤ ∑ i ∈ s, ‖τ.toGNS (q i * (x - c • 1) * q i)‖ ^ 2 := h2 ▸ h1
    _ ≤ ‖τ.toGNS (p * (x - c • 1) * p)‖ ^ 2 := norm_toGNS_pinch_le hτ s q hq horth (x - c • 1)
    _ = ‖τ.toGNS (p * x * p - c • p)‖ ^ 2 := by rw [h3]

end TracialGNSProjectionHelpers

section DiscreteFourier

/-- Additive character $k \mapsto e^{2\pi i k / N}$ on $\mathbb{Z}/N\mathbb{Z}$. -/
noncomputable def zmodChar (N : ℕ) (k : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) / (N : ℝ)))

lemma zmodChar_zero (N : ℕ) : zmodChar N 0 = 1 := by
  simp [zmodChar]

lemma zmodChar_add (N : ℕ) [NeZero N] (a b : ZMod N) :
    zmodChar N (a + b) = zmodChar N a * zmodChar N b := by
  rw [zmodChar, zmodChar, zmodChar, ← Complex.exp_add]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  set q : ℕ := (a.val + b.val) / N
  have hdiv : a.val + b.val = N * q + (a + b).val := by
    rw [ZMod.val_add]
    exact (Nat.div_add_mod (a.val + b.val) N).symm
  have hcast : ((a.val : ℝ) + (b.val : ℝ)) / (N : ℝ) =
      ((q : ℝ) + ((a + b).val : ℝ) / (N : ℝ)) := by
    have hdivR : (a.val : ℝ) + (b.val : ℝ) = (N : ℝ) * (q : ℝ) + ((a + b).val : ℝ) := by
      exact_mod_cast hdiv
    rw [hdivR, add_div, mul_div_cancel_left₀ _ hN_ne]
  have hexp_eq :
      2 * Real.pi * Complex.I * ((a.val : ℝ) / (N : ℝ)) +
        2 * Real.pi * Complex.I * ((b.val : ℝ) / (N : ℝ)) =
      2 * Real.pi * Complex.I * (((a + b).val : ℝ) / (N : ℝ)) +
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
    have h1 : (((a.val : ℝ) / (N : ℝ)) : ℂ) + (((b.val : ℝ) / (N : ℝ)) : ℂ) =
        (q : ℂ) + ((((a + b).val : ℝ) / (N : ℝ)) : ℂ) := by
      have : (a.val : ℝ) / (N : ℝ) + (b.val : ℝ) / (N : ℝ) =
          (q : ℝ) + ((a + b).val : ℝ) / (N : ℝ) := by rw [← add_div, hcast]
      exact_mod_cast this
    calc 2 * Real.pi * Complex.I * ((a.val : ℝ) / (N : ℝ)) +
            2 * Real.pi * Complex.I * ((b.val : ℝ) / (N : ℝ))
        = 2 * Real.pi * Complex.I *
            ((((a.val : ℝ) / (N : ℝ)) : ℂ) + (((b.val : ℝ) / (N : ℝ)) : ℂ)) := by ring
      _ = 2 * Real.pi * Complex.I *
            ((q : ℂ) + ((((a + b).val : ℝ) / (N : ℝ)) : ℂ)) := by rw [h1]
      _ = 2 * Real.pi * Complex.I * (((a + b).val : ℝ) / (N : ℝ)) +
            (q : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [hexp_eq, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

lemma zmodChar_norm (N : ℕ) (k : ZMod N) : ‖zmodChar N k‖ = 1 := by
  have h : 2 * Real.pi * Complex.I * ((k.val : ℝ) / (N : ℝ)) =
      (((2 * Real.pi * ((k.val : ℝ) / (N : ℝ))) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [zmodChar, h, Complex.norm_exp_ofReal_mul_I]

lemma zmodChar_star (N : ℕ) [NeZero N] (k : ZMod N) :
    star (zmodChar N k) = zmodChar N (-k) := by
  have h1 : star (zmodChar N k) * zmodChar N k = 1 := by
    rw [Complex.star_def, Complex.conj_mul', zmodChar_norm, Complex.ofReal_one, one_pow]
  have h2 : zmodChar N (-k) * zmodChar N k = 1 := by
    rw [← zmodChar_add, neg_add_cancel, zmodChar_zero]
  have hne : zmodChar N k ≠ 0 := Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

lemma zmodChar_sub (N : ℕ) [NeZero N] (a b : ZMod N) :
    zmodChar N (a - b) = zmodChar N a * star (zmodChar N b) := by
  rw [sub_eq_add_neg, zmodChar_add, zmodChar_star]

lemma zmodChar_ne_one_of_ne_zero (N : ℕ) [NeZero N] {d : ZMod N} (hd : d ≠ 0) :
    zmodChar N d ≠ 1 := by
  intro h1
  rw [zmodChar, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdiv : (((d.val : ℝ) / (N : ℝ)) : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc 2 * Real.pi * Complex.I * (((d.val : ℝ) / (N : ℝ)) : ℂ)
        = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
  have hdivR : (d.val : ℝ) / (N : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
  have hval_pos : 0 < d.val := Nat.pos_of_ne_zero fun h0 ↦ hd ((ZMod.val_eq_zero d).mp h0)
  have hval_lt : d.val < N := ZMod.val_lt d
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hgt0 : (0 : ℝ) < (n : ℝ) := hdivR ▸ div_pos (Nat.cast_pos.mpr hval_pos) hN_pos
  have hlt1 : (n : ℝ) < 1 := hdivR ▸ (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hval_lt)
  have hn_pos : (0 : ℤ) < n := by exact_mod_cast hgt0
  have hn_lt1 : n < 1 := by exact_mod_cast hlt1
  omega

lemma sum_zmodChar_mul (N : ℕ) [NeZero N] (d : ZMod N) :
    ∑ j : ZMod N, zmodChar N (j * d) = if d = 0 then (N : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp [zmodChar_zero, ZMod.card]
  · simp only [hd, ↓reduceIte]
    have hshift : zmodChar N d * ∑ j : ZMod N, zmodChar N (j * d) =
        ∑ j : ZMod N, zmodChar N (j * d) := by
      rw [Finset.mul_sum]
      calc ∑ j : ZMod N, zmodChar N d * zmodChar N (j * d)
          = ∑ j : ZMod N, zmodChar N ((j + 1) * d) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← zmodChar_add, add_mul, one_mul, add_comm]
        _ = ∑ j : ZMod N, zmodChar N (j * d) :=
            Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun j ↦ zmodChar N (j * d))
    have hmul : (zmodChar N d - 1) * ∑ j : ZMod N, zmodChar N (j * d) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (zmodChar_ne_one_of_ne_zero N hd))

end DiscreteFourier

section ProjectionPartition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- In a Type $\mathrm{II}_1$ factor, any two projections of equal dimension are Murray–von
Neumann equivalent via a normalized partial isometry. -/
theorem exists_partialIsometry_of_dimension_eq {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {e f : M} (he : IsStarProjection e)
    (hf : IsStarProjection f) (hDef : D e = D f) :
    ∃ w : M, star w * w = e ∧ w * star w = f ∧ f * w = w ∧ w * e = w := by
  have hD := hT.2.2.1
  have hDe_lt : D e < ⊤ := by
    have hm : D e ∈ StarProjection.dimensionRange M D :=
      StarProjection.mem_dimensionRange_iff.mpr ⟨e, he, rfl⟩
    rw [hT.2.2.2, StarProjection.mem_typeII1Range_iff] at hm
    exact hm.trans_lt ENNReal.one_lt_top
  have heq : StarProjection.MurrayVonNeumannEquiv e f := by
    rcases murrayVonNeumannSubequiv_or_of_isProjectionCentral hT.1 he hf with hsub | hsub
    · obtain ⟨q, hq, hq_le, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
      have hq_eq : q = f := hD.eq_of_projLe_of_eq hf hq hq_le (hDef ▸ hDe_lt)
        ((hD.congr_of_murrayVonNeumannEquiv he hq heq).symm.trans hDef)
      exact hq_eq ▸ heq
    · obtain ⟨q, hq, hq_le, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
      have hq_eq : q = e := hD.eq_of_projLe_of_eq he hq hq_le hDe_lt
        ((hD.congr_of_murrayVonNeumannEquiv hf hq heq).symm.trans hDef.symm)
      exact (hq_eq ▸ heq).symm
  obtain ⟨u, hu_star, hu_mul⟩ := StarProjection.murrayVonNeumannEquiv_iff.mp heq
  let w : M := f * u * e
  have hw := StarProjection.normalized_partialIsometry_of_star_mul he hf hu_star hu_mul
  refine ⟨w, hw.1, hw.2.1, ?_, ?_⟩
  · dsimp only [w]; rw [← mul_assoc, ← mul_assoc, hf.isIdempotentElem.eq]
  · dsimp only [w]; rw [mul_assoc, he.isIdempotentElem.eq]

/-- Any finite pairwise orthogonal family of equal-dimension projections in a Type $\mathrm{II}_1$
factor extends to a system of matrix units. -/
theorem exists_matrixUnits_on_equal_proj {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {ι : Type*} [DecidableEq ι]
    (i₀ : ι) (p : ι → M) (hp : ∀ i, IsStarProjection (p i))
    (horth : ∀ i j, i ≠ j → p i * p j = 0) (hdim : ∀ i, D (p i) = D (p i₀)) :
    ∃ u : ι → ι → M, (∀ i, u i i = p i) ∧ (∀ i j, star (u i j) = u j i) ∧
      (∀ i j k l, u i j * u k l = if j = k then u i l else 0) := by
  choose w hw_star hw_mul hw_left hw_right using fun i ↦
    exists_partialIsometry_of_dimension_eq hT (hp i₀) (hp i) (hdim i).symm
  refine ⟨fun i j ↦ w i * star (w j), fun i ↦ hw_mul i, fun i j ↦ ?_, fun i j k l ↦ ?_⟩
  · rw [star_mul, star_star]
  · by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, mul_assoc (w i), ← mul_assoc (star (w j)), hw_star j, ← mul_assoc,
        hw_right i]
    · simp only [hjk, ↓reduceIte]
      have h0 : star (w j) * w k = 0 := by
        have h1 : star (w j) = star (w j) * p j := by
          simpa [star_mul, (hp j).isSelfAdjoint.star_eq] using congrArg star (hw_left j).symm
        calc star (w j) * w k = (star (w j) * p j) * (p k * w k) := by rw [← h1, hw_left k]
          _ = star (w j) * (p j * p k) * w k := by simp only [mul_assoc]
          _ = 0 := by rw [horth j k hjk, mul_zero, zero_mul]
      calc w i * star (w j) * (w k * star (w l))
          = w i * ((star (w j) * w k) * star (w l)) := by simp only [mul_assoc]
        _ = 0 := by rw [h0, zero_mul, mul_zero]

/-- Any projection $r$ with $D(r) = k \cdot \delta$ partitions into $k$ pairwise orthogonal
projections of dimension $\delta$. -/
theorem exists_equal_partition_of_proj {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) (k : ℕ) {r : M} (hr : IsStarProjection r)
    {δ : ℝ≥0∞} (hDr : D r = (k : ℝ≥0∞) * δ) :
    ∃ q : Fin k → M, (∀ i, IsStarProjection (q i)) ∧
      (∀ i j, i ≠ j → q i * q j = 0) ∧ (∀ i, D (q i) = δ) ∧ ∑ i : Fin k, q i = r := by
  have hD := hT.2.2.1
  induction k generalizing r with
  | zero =>
    have hr0 : r = 0 := (hD.eq_zero_iff hr).mp (by simpa using hDr)
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp [hr0]⟩
  | succ k ih =>
    have hδ_le : δ ≤ D r := by
      rw [hDr, Nat.cast_succ, add_mul, one_mul]
      exact le_add_self
    obtain ⟨q₀, hq₀, hq₀_le, hDq₀⟩ := exists_projLe_with_dimension hT hr hδ_le
    let r' : M := r - q₀
    have hr' : IsStarProjection r' := projLe_isStarProjection_sub hr hq₀ hq₀_le
    have horth0 : q₀ * r' = 0 := by
      dsimp only [r']; rw [mul_sub, hq₀_le.mul_eq, hq₀.isIdempotentElem.eq, sub_self]
    have hDr'_add : D r' + δ = (k : ℝ≥0∞) * δ + δ := by
      have hsum : r' + q₀ = r := sub_add_cancel r q₀
      have hhorth' : r' * q₀ = 0 :=
        StarProjection.mul_eq_zero_symm_of_isStarProjection hq₀ hr' horth0
      have hadd := hD.map_add_of_mul_eq_zero hr' hq₀ hhorth'
      rw [hsum, hDq₀, hDr, Nat.cast_succ, add_mul, one_mul] at hadd
      exact hadd.symm
    have hδ_ne_top : δ ≠ ⊤ := by
      have hm : D r ∈ StarProjection.dimensionRange M D :=
        StarProjection.mem_dimensionRange_iff.mpr ⟨r, hr, rfl⟩
      rw [hT.2.2.2, StarProjection.mem_typeII1Range_iff] at hm
      exact ((hδ_le.trans hm).trans_lt ENNReal.one_lt_top).ne
    have hDr' : D r' = (k : ℝ≥0∞) * δ := (ENNReal.add_left_inj hδ_ne_top).mp hDr'_add
    obtain ⟨q', hq'p, hq'o, hq'D, hq'sum⟩ := ih hr' hDr'
    have hq'_le : ∀ i : Fin k, StarProjection.ProjLe (q' i) r' := fun i ↦ by
      rw [← hq'sum]
      exact projLe_finset_sum (fun a _ ↦ hq'p a) (fun a _ b _ hab ↦ hq'o a b hab)
        (Finset.mem_univ i)
    refine ⟨Fin.cons q₀ q', ?_, ?_, ?_, ?_⟩
    · intro i; refine Fin.cases hq₀ hq'p i
    · intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
      · exact absurd rfl hij
      · calc q₀ * q' j' = q₀ * (r' * q' j') := by
              rw [(hq'_le j').mul_eq_right (hq'p j') hr']
          _ = (q₀ * r') * q' j' := by rw [mul_assoc]
          _ = 0 := by rw [horth0, zero_mul]
      · calc q' i' * q₀ = (q' i' * r') * q₀ := by rw [(hq'_le i').mul_eq]
          _ = q' i' * (r' * q₀) := by rw [mul_assoc]
          _ = 0 := by
              rw [StarProjection.mul_eq_zero_symm_of_isStarProjection hq₀ hr' horth0, mul_zero]
      · exact hq'o i' j' (fun h ↦ hij (congrArg Fin.succ h))
    · intro i; refine Fin.cases hDq₀ hq'D i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hq'sum, r', add_sub_cancel]

/-- Given a projection $e$, an orthogonal partition $e = \sum_{j < m} r_j$, and $L \ge 1$,
subdivide $e$ into $L$ equal-dimension projections $p_a$ ($D(p_a) = D(e) / L$) together with
remainders $rem_j \le r_j$ such that $r_j - rem_j$ is a sum of $p_a$'s and
$D(\sum_j rem_j) \le m \cdot D(e) / L$. -/
theorem exists_subdivision_equal_dim {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {e : M} (he : IsStarProjection e)
    (he_pos : 0 < (D e).toReal) {m : ℕ} (r : Fin m → M) (hrp : ∀ j, IsStarProjection (r j))
    (hro : ∀ i j, i ≠ j → r i * r j = 0) (hrsum : ∑ j : Fin m, r j = e)
    {L : ℕ} (hL : 0 < L) :
    ∃ (p : Fin L → M) (rem : Fin m → M) (c : Fin L → Fin m) (good : Finset (Fin L)),
      (∀ a, IsStarProjection (p a)) ∧
      (∀ a b, a ≠ b → p a * p b = 0) ∧
      (∀ a, D (p a) = D e / (L : ℝ≥0∞)) ∧
      (∑ a : Fin L, p a = e) ∧
      (∀ j, IsStarProjection (rem j)) ∧
      (∀ j, StarProjection.ProjLe (rem j) (r j)) ∧
      (∀ i j, i ≠ j → rem i * rem j = 0) ∧
      (∀ j, ∑ a ∈ good.filter (fun a ↦ c a = j), p a + rem j = r j) ∧
      (D (∑ j : Fin m, rem j) ≤ (m : ℝ≥0∞) * (D e / (L : ℝ≥0∞))) := by
  have hD := hT.2.2.1
  have hDe_le1 : D e ≤ 1 := by
    have hm : D e ∈ StarProjection.dimensionRange M D :=
      StarProjection.mem_dimensionRange_iff.mpr ⟨e, he, rfl⟩
    rwa [hT.2.2.2, StarProjection.mem_typeII1Range_iff] at hm
  have hDe_ne_top : D e ≠ ⊤ := (hDe_le1.trans_lt ENNReal.one_lt_top).ne
  set t : ℝ := (D e).toReal
  have ht_pos : 0 < t := he_pos
  have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hL_ne0 : (L : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  set δ : ℝ≥0∞ := D e / (L : ℝ≥0∞)
  have hδ_toReal : δ.toReal = t / (L : ℝ) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast]
  have hδ_ne_top : δ ≠ ⊤ := ENNReal.div_ne_top hDe_ne_top hL_ne0
  have hLδ : (L : ℝ≥0∞) * δ = D e := by
    dsimp only [δ]
    rw [ENNReal.div_eq_inv_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hL_ne0 (ENNReal.natCast_ne_top L), one_mul]
  have hDr_ne_top : ∀ j : Fin m, D (r j) ≠ ⊤ := fun j ↦ by
    have hle : StarProjection.ProjLe (r j) e := by
      rw [← hrsum]
      exact projLe_finset_sum (fun a _ ↦ hrp a) (fun a _ b _ hab ↦ hro a b hab)
        (Finset.mem_univ j)
    exact ((hD.mono_of_projLe he (hrp j) hle).trans_lt hDe_ne_top.lt_top).ne
  have hDr_sum : ∑ j : Fin m, (D (r j)).toReal = t := by
    have h1 : D e = ∑ j : Fin m, D (r j) := by
      rw [← hrsum]
      exact dimension_finset_sum hD Finset.univ r (fun j _ ↦ hrp j) (fun a _ b _ hab ↦ hro a b hab)
    rw [show t = (D e).toReal from rfl, h1, ENNReal.toReal_sum (fun j _ ↦ hDr_ne_top j)]
  let n : Fin m → ℕ := fun j ↦ Nat.floor ((L : ℝ) * (D (r j)).toReal / t)
  have hn_le : ∀ j : Fin m, ((n j : ℝ≥0∞) * δ) ≤ D (r j) := fun j ↦ by
    have hfl : (n j : ℝ) ≤ (L : ℝ) * (D (r j)).toReal / t :=
      Nat.floor_le (by positivity)
    have hmul : (n j : ℝ) * (t / (L : ℝ)) ≤ (D (r j)).toReal := by
      rw [le_div_iff₀ ht_pos] at hfl
      have h1 : (n j : ℝ) * t / (L : ℝ) ≤ (D (r j)).toReal := by
        rw [div_le_iff₀ hL_posR]; linarith
      linarith [show (n j : ℝ) * (t / (L : ℝ)) = (n j : ℝ) * t / (L : ℝ) by ring]
    rw [← ENNReal.ofReal_toReal (hDr_ne_top j), ← ENNReal.ofReal_toReal hδ_ne_top,
      ← ENNReal.ofReal_natCast (n j), ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hδ_toReal]
    exact ENNReal.ofReal_le_ofReal hmul
  choose s hsp hs_le hDs using fun j : Fin m ↦
    exists_projLe_with_dimension hT (hrp j) (hn_le j)
  let rem : Fin m → M := fun j ↦ r j - s j
  have hrem_p : ∀ j, IsStarProjection (rem j) := fun j ↦
    projLe_isStarProjection_sub (hrp j) (hsp j) (hs_le j)
  have hrem_le : ∀ j, StarProjection.ProjLe (rem j) (r j) := fun j ↦
    projLe_sub_left (hrp j) (hsp j) (hs_le j)
  have hrem_orth : ∀ i j, i ≠ j → rem i * rem j = 0 := fun i j hij ↦ by
    calc rem i * rem j = (rem i * r i) * (r j * rem j) := by
          rw [(hrem_le i).mul_eq, (hrem_le j).mul_eq_right (hrem_p j) (hrp j)]
      _ = rem i * (r i * r j) * rem j := by simp only [mul_assoc]
      _ = 0 := by rw [hro i j hij, mul_zero, zero_mul]
  have hs_orth : ∀ i j, i ≠ j → s i * s j = 0 := fun i j hij ↦ by
    calc s i * s j = (s i * r i) * (r j * s j) := by
          rw [(hs_le i).mul_eq, (hs_le j).mul_eq_right (hsp j) (hrp j)]
      _ = s i * (r i * r j) * s j := by simp only [mul_assoc]
      _ = 0 := by rw [hro i j hij, mul_zero, zero_mul]
  have hs_rem_orth : ∀ i j, s i * rem j = 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      dsimp only [rem]; rw [mul_sub, (hs_le i).mul_eq, (hsp i).isIdempotentElem.eq, sub_self]
    · calc s i * rem j = (s i * r i) * (r j * rem j) := by
            rw [(hs_le i).mul_eq, (hrem_le j).mul_eq_right (hrem_p j) (hrp j)]
        _ = s i * (r i * r j) * rem j := by simp only [mul_assoc]
        _ = 0 := by rw [hro i j hij, mul_zero, zero_mul]
  let Rrem : M := ∑ j : Fin m, rem j
  have hRrem_p : IsStarProjection Rrem :=
    isStarProjection_finset_sum Finset.univ rem (fun j _ ↦ hrem_p j)
      (fun i _ j _ hij ↦ hrem_orth i j hij)
  have hsum_n_le : ∑ j : Fin m, n j ≤ L := by
    have hR : ((∑ j : Fin m, n j : ℕ) : ℝ) * (t / (L : ℝ)) ≤ (L : ℝ) * (t / (L : ℝ)) := by
      rw [Nat.cast_sum, Finset.sum_mul, mul_div_cancel₀ _ hL_posR.ne']
      rw [show t = ∑ j : Fin m, (D (r j)).toReal from hDr_sum.symm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hfl : (n j : ℝ) ≤ (L : ℝ) * (D (r j)).toReal / t := Nat.floor_le (by positivity)
      rw [le_div_iff₀ ht_pos] at hfl
      have h1 : (n j : ℝ) * t / (L : ℝ) ≤ (D (r j)).toReal := by
        rw [div_le_iff₀ hL_posR]; linarith
      have h2 : (n j : ℝ) * (t / (L : ℝ)) = (n j : ℝ) * t / (L : ℝ) := by ring
      rw [hDr_sum]; linarith
    have hR' : ((∑ j : Fin m, n j : ℕ) : ℝ) ≤ (L : ℝ) :=
      le_of_mul_le_mul_right hR (div_pos ht_pos hL_posR)
    exact_mod_cast hR'
  set K : ℕ := L - ∑ j : Fin m, n j
  have hK_le : K ≤ m := by
    have hlt : (L : ℝ) * (t / (L : ℝ)) ≤
        ((∑ j : Fin m, n j : ℕ) + (m : ℝ)) * (t / (L : ℝ)) := by
      rw [mul_div_cancel₀ _ hL_posR.ne', Nat.cast_sum,
        show (∑ j : Fin m, (n j : ℝ)) + (m : ℝ) = ∑ j : Fin m, ((n j : ℝ) + 1) by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one],
        Finset.sum_mul]
      rw [show t = ∑ j : Fin m, (D (r j)).toReal from hDr_sum.symm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hlt_fl : (L : ℝ) * (D (r j)).toReal / t < (n j : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ ht_pos] at hlt_fl
      have h1 : (D (r j)).toReal ≤ ((n j : ℝ) + 1) * t / (L : ℝ) := by
        rw [le_div_iff₀ hL_posR]; linarith
      have h2 : ((n j : ℝ) + 1) * (t / (L : ℝ)) = ((n j : ℝ) + 1) * t / (L : ℝ) := by ring
      rw [hDr_sum]; linarith
    have hR' : (L : ℝ) ≤ ((∑ j : Fin m, n j : ℕ) : ℝ) + (m : ℝ) :=
      le_of_mul_le_mul_right hlt (div_pos ht_pos hL_posR)
    have hNat : L ≤ ∑ j : Fin m, n j + m := by exact_mod_cast hR'
    omega
  have hDRrem : D Rrem = (K : ℝ≥0∞) * δ := by
    set Ssum : M := ∑ j : Fin m, s j
    have hSsum_p : IsStarProjection Ssum :=
      isStarProjection_finset_sum Finset.univ s (fun j _ ↦ hsp j)
        (fun i _ j _ hij ↦ hs_orth i j hij)
    have hSR_orth : Ssum * Rrem = 0 := by
      dsimp only [Ssum, Rrem]
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun j _ ↦ hs_rem_orth i j
    have hSR_sum : Ssum + Rrem = e := by
      dsimp only [Ssum, Rrem]
      rw [← Finset.sum_add_distrib]
      calc ∑ j : Fin m, (s j + rem j) = ∑ j : Fin m, r j :=
            Finset.sum_congr rfl fun j _ ↦ by dsimp only [rem]; abel
        _ = e := hrsum
    have hDS : D Ssum = ((∑ j : Fin m, n j : ℕ) : ℝ≥0∞) * δ := by
      rw [dimension_finset_sum hD Finset.univ s (fun j _ ↦ hsp j)
        (fun i _ j _ hij ↦ hs_orth i j hij)]
      simp_rw [hDs, ← Finset.sum_mul, Nat.cast_sum]
    have hadd := hD.map_add_of_mul_eq_zero hSsum_p hRrem_p hSR_orth
    rw [hSR_sum, hDS] at hadd
    have hLsplit : (L : ℝ≥0∞) * δ = ((∑ j : Fin m, n j : ℕ) : ℝ≥0∞) * δ + (K : ℝ≥0∞) * δ := by
      rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hsum_n_le]
    have hDS_ne_top : ((∑ j : Fin m, n j : ℕ) : ℝ≥0∞) * δ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hδ_ne_top
    exact (ENNReal.add_right_inj hDS_ne_top).mp (hadd.symm.trans (hLδ.symm.trans hLsplit))
  choose pg hpgp hpgo hpgD hpgsum using fun j : Fin m ↦
    exists_equal_partition_of_proj hT (n j) (hsp j) (hDs j)
  obtain ⟨pb, hpbp, hpbo, hpbD, hpbsum⟩ := exists_equal_partition_of_proj hT K hRrem_p hDRrem
  let ι := (Σ j : Fin m, Fin (n j)) ⊕ Fin K
  have hcard : Fintype.card ι = L := by
    simp [ι, K, Nat.add_sub_of_le hsum_n_le]
  let eqv : Fin L ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let pFun : ι → M := Sum.elim (fun x ↦ pg x.1 x.2) pb
  let p : Fin L → M := fun a ↦ pFun (eqv a)
  have hp_orth_i : ∀ x y : ι, x ≠ y → pFun x * pFun y = 0 := by
    have hpg_le : ∀ (j : Fin m) (i : Fin (n j)),
        StarProjection.ProjLe (pg j i) (s j) := fun j i ↦ by
      rw [← hpgsum j]
      exact projLe_finset_sum (fun a _ ↦ hpgp j a) (fun a _ b _ hab ↦ hpgo j a b hab)
        (Finset.mem_univ i)
    have hpb_le : ∀ i : Fin K, StarProjection.ProjLe (pb i) Rrem := fun i ↦ by
      rw [← hpbsum]
      exact projLe_finset_sum (fun a _ ↦ hpbp a) (fun a _ b _ hab ↦ hpbo a b hab)
        (Finset.mem_univ i)
    have hpg_Rrem : ∀ (j : Fin m) (i : Fin (n j)), pg j i * Rrem = 0 := fun j i ↦ by
      calc pg j i * Rrem = (pg j i * s j) * Rrem := by rw [(hpg_le j i).mul_eq]
        _ = pg j i * (s j * Rrem) := by rw [mul_assoc]
        _ = 0 := by
            have h0 : s j * Rrem = 0 := by
              dsimp only [Rrem]; rw [Finset.mul_sum]
              exact Finset.sum_eq_zero fun k _ ↦ hs_rem_orth j k
            rw [h0, mul_zero]
    intro x y hxy
    rcases x with ⟨j₁, i₁⟩ | i₁ <;> rcases y with ⟨j₂, i₂⟩ | i₂
    · by_cases hj : j₁ = j₂
      · subst hj
        exact hpgo j₁ i₁ i₂ (fun h ↦ hxy (by rw [h]))
      · calc pg j₁ i₁ * pg j₂ i₂
            = (pg j₁ i₁ * s j₁) * (s j₂ * pg j₂ i₂) := by
              rw [(hpg_le j₁ i₁).mul_eq, (hpg_le j₂ i₂).mul_eq_right (hpgp j₂ i₂) (hsp j₂)]
          _ = pg j₁ i₁ * (s j₁ * s j₂) * pg j₂ i₂ := by simp only [mul_assoc]
          _ = 0 := by rw [hs_orth j₁ j₂ hj, mul_zero, zero_mul]
    · calc pg j₁ i₁ * pb i₂ = pg j₁ i₁ * (Rrem * pb i₂) := by
            rw [(hpb_le i₂).mul_eq_right (hpbp i₂) hRrem_p]
        _ = (pg j₁ i₁ * Rrem) * pb i₂ := by rw [mul_assoc]
        _ = 0 := by rw [hpg_Rrem j₁ i₁, zero_mul]
    · exact StarProjection.mul_eq_zero_symm_of_isStarProjection (hpgp j₂ i₂) (hpbp i₁)
        (by
          calc pg j₂ i₂ * pb i₁ = pg j₂ i₂ * (Rrem * pb i₁) := by
                rw [(hpb_le i₁).mul_eq_right (hpbp i₁) hRrem_p]
            _ = (pg j₂ i₂ * Rrem) * pb i₁ := by rw [mul_assoc]
            _ = 0 := by rw [hpg_Rrem j₂ i₂, zero_mul])
    · exact hpbo i₁ i₂ (fun h ↦ hxy (by rw [h]))
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm_eq
    have he0 : e = 0 := hrsum.symm.trans Finset.sum_empty
    change 0 < (D e).toReal at he_pos
    rw [he0, hD.1, ENNReal.toReal_zero] at he_pos
    exact lt_irrefl 0 he_pos
  let c : Fin L → Fin m := fun a ↦
    match eqv a with
    | Sum.inl x => x.1
    | Sum.inr _ => ⟨0, hm_pos⟩
  let good : Finset (Fin L) := Finset.univ.filter fun a ↦ (eqv a).isLeft
  refine ⟨p, rem, c, good, ?_, ?_, ?_, ?_, hrem_p, hrem_le, hrem_orth, ?_, ?_⟩
  · intro a; dsimp only [p, pFun]
    rcases eqv a with ⟨j, i⟩ | i
    · exact hpgp j i
    · exact hpbp i
  · intro a b hab
    exact hp_orth_i (eqv a) (eqv b) (fun h ↦ hab (eqv.injective h))
  · intro a; dsimp only [p, pFun]
    rcases eqv a with ⟨j, i⟩ | i
    · exact hpgD j i
    · exact hpbD i
  · calc ∑ a : Fin L, p a = ∑ x : ι, pFun x := Equiv.sum_comp eqv pFun
      _ = (∑ x : Σ j : Fin m, Fin (n j), pg x.1 x.2) + ∑ i : Fin K, pb i :=
          Fintype.sum_sum_type _
      _ = (∑ j : Fin m, ∑ i : Fin (n j), pg j i) + Rrem := by rw [Fintype.sum_sigma, hpbsum]
      _ = (∑ j : Fin m, s j) + ∑ j : Fin m, rem j := by simp_rw [hpgsum]; rfl
      _ = ∑ j : Fin m, (s j + rem j) := (Finset.sum_add_distrib).symm
      _ = ∑ j : Fin m, r j := Finset.sum_congr rfl fun j _ ↦ by dsimp only [rem]; abel
      _ = e := hrsum
  · intro j
    have hsum_j : ∑ a ∈ good.filter (fun a ↦ c a = j), p a = s j := by
      rw [← hpgsum j]
      symm
      refine Finset.sum_bij (fun i _ ↦ eqv.symm (Sum.inl ⟨j, i⟩)) ?_ ?_ ?_ ?_
      · intro i _
        simp [good, c]
      · intro i₁ _ i₂ _ h
        have h1 := eqv.symm.injective h
        cases h1; rfl
      · intro a ha
        have hg : (eqv a).isLeft = true :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        have hc : c a = j := (Finset.mem_filter.mp ha).2
        cases h : eqv a with
        | inr y => rw [h] at hg; simp at hg
        | inl x =>
          dsimp only [c] at hc; rw [h] at hc
          rcases x with ⟨j₁, i₁⟩; dsimp only at hc; subst hc
          refine ⟨i₁, Finset.mem_univ _, ?_⟩
          rw [← h, Equiv.symm_apply_apply]
      · intro i _
        simp [p, pFun]
    rw [hsum_j]; dsimp only [rem]; abel
  · change D Rrem ≤ (m : ℝ≥0∞) * δ
    rw [hDRrem]
    exact mul_le_mul_left (Nat.cast_le.mpr hK_le) δ

end ProjectionPartition

end VonNeumannAlgebra
