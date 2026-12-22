module

public import PaperLib.Optimization.Conic.YakubovichSLemma

import PaperLib.Analysis.Matrix.CongruenceDiag
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Brickman's Theorem and Polyak's Three-Form Quadratic Theorems

For real finite-dimensional symmetric matrices `Matrix n n ℝ` (`[Fintype n]`) in dimension
`3 ≤ Fintype.card n`, this module establishes Brickman's unit-sphere joint-range convexity
theorem, Polyak's convexity theorem for the joint range of three quadratic forms under a
positive-definite linear combination, Polyak's exact global optimality characterizations for
two-constraint homogeneous quadratically constrained quadratic programs (QCQPs), and concrete
`Fin 2` sharpness and `Fin 3` positive witnesses:

1. **Brickman's Theorem (1961)**:
   convexity of the unit-sphere joint range
   `(fun x : EuclideanSpace ℝ n ↦ (x.ofLp ⬝ᵥ A *ᵥ x.ofLp, x.ofLp ⬝ᵥ B *ᵥ x.ofLp)) ''`
   `Metric.sphere 0 1` whenever `3 ≤ Fintype.card n` (`Matrix.convex_image_sphere_quadFormPair`),
   proved elementarily by orthonormal compression to `Fin 3`, orthogonal diagonalization of a
   rotated pencil component, and path-connectedness on the zero-quadric of `S²`.
2. **Polyak's Joint Numerical Range Convexity (1998)**:
   sum-closure (`Matrix.add_mem_range_quadFormTriple`) and convexity
   (`Matrix.convex_range_quadFormTriple`) of the joint range
   `Set.range fun x : n → ℝ ↦ (x ⬝ᵥ A₀ *ᵥ x, x ⬝ᵥ A₁ *ᵥ x, x ⬝ᵥ A₂ *ᵥ x)` when
   `3 ≤ Fintype.card n` and some linear combination `μ₀ • A₀ + μ₁ • A₁ + μ₂ • A₂` is positive
   definite.
3. **Polyak's Global Optimality Conditions for Two-Constraint Homogeneous QCQPs (1998)**:
   exact equivalence between global optimality at a feasible `xStar` and existence of KKT
   multipliers `(α, β)` satisfying complementarity, stationarity
   `(A₀ + α • A₁ + β • A₂) *ᵥ xStar = 0`, and global positive semidefiniteness
   `(A₀ + α • A₁ + β • A₂).PosSemidef`, for both inequality-constrained
   (`Matrix.isGlobalMin_homogQCQP_ineq_iff`,
   `Matrix.isGlobalMin_homogQCQP_ineq_iff_of_pencil_posDef`) and equality-constrained
   (`Matrix.isGlobalMin_homogQCQP_eq_iff`) problems under Slater regularity.
4. **Sharpness and Non-Vacuity Witnesses**:
   an explicit `Fin 2` counterexample showing that `3 ≤ Fintype.card n` is sharp in Brickman's
   theorem (`Matrix.not_convex_image_sphere_quadFormPair_fin_two`), together with concrete `Fin 3`
   witnesses exercising Brickman's theorem and Polyak's QCQP optimality conditions.

## Main declarations

- `Matrix.convex_image_sphere_quadFormPair`: Brickman's sphere joint-range convexity theorem for
  `3 ≤ Fintype.card n`.
- `Matrix.add_mem_range_quadFormTriple`, `Matrix.convex_range_quadFormTriple`: Polyak's
  sum-closure and convexity theorems for the joint range of three quadratic forms.
- `Matrix.isGlobalMin_homogQCQP_ineq_iff`,
  `Matrix.isGlobalMin_homogQCQP_ineq_iff_of_pencil_posDef`,
  `Matrix.isGlobalMin_homogQCQP_eq_iff`: Polyak's necessary and sufficient global optimality
  conditions for two-constraint homogeneous QCQPs.
- `Matrix.not_convex_image_sphere_quadFormPair_fin_two`,
  `Matrix.convex_image_sphere_quadFormPair_fin_three_witness`,
  `Matrix.isGlobalMin_homogQCQP_ineq_fin_three_witness`,
  `Matrix.isGlobalMin_homogQCQP_eq_fin_three_witness`: `Fin 2` sharpness counterexample and `Fin 3`
  non-vacuity witnesses.
-/

public section

open Set
open scoped Matrix InnerProductSpace

namespace Matrix

/-! ### Helper Calculus for Real Quadratic Forms and Unit Spheres -/

section Helpers

private lemma smul_dotProduct_mulVec {n : Type*} [Fintype n] (M : Matrix n n ℝ) (c : ℝ)
    (x : n → ℝ) : (c • x) ⬝ᵥ M *ᵥ (c • x) = c ^ 2 * (x ⬝ᵥ M *ᵥ x) := by
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

private lemma sqrt_smul_dotProduct_mulVec {n : Type*} [Fintype n] (M : Matrix n n ℝ) {r : ℝ}
    (hr : 0 ≤ r) (x : n → ℝ) :
    (Real.sqrt r • x) ⬝ᵥ M *ᵥ (Real.sqrt r • x) = r * (x ⬝ᵥ M *ᵥ x) := by
  rw [smul_dotProduct_mulVec, Real.sq_sqrt hr]

private lemma inv_sqrt_smul_dotProduct_mulVec {n : Type*} [Fintype n] (M : Matrix n n ℝ) {r : ℝ}
    (hr : 0 < r) (x : n → ℝ) :
    ((Real.sqrt r)⁻¹ • x) ⬝ᵥ M *ᵥ ((Real.sqrt r)⁻¹ • x) = r⁻¹ * (x ⬝ᵥ M *ᵥ x) := by
  rw [smul_dotProduct_mulVec, inv_pow, Real.sq_sqrt hr.le]

private lemma dotProduct_congr_mul {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m m ℝ) (E : Matrix m n ℝ) (w : n → ℝ) :
    (E *ᵥ w) ⬝ᵥ M *ᵥ (E *ᵥ w) = w ⬝ᵥ (Eᵀ * M * E) *ᵥ w := by
  calc (E *ᵥ w) ⬝ᵥ M *ᵥ (E *ᵥ w)
      = (E *ᵥ w) ᵥ* M ⬝ᵥ (E *ᵥ w) := dotProduct_mulVec _ _ _
    _ = (w ᵥ* Eᵀ) ᵥ* M ⬝ᵥ (E *ᵥ w) := by rw [← vecMul_transpose]
    _ = w ᵥ* (Eᵀ * M) ⬝ᵥ (E *ᵥ w) := by rw [vecMul_vecMul]
    _ = w ⬝ᵥ (Eᵀ * M) *ᵥ (E *ᵥ w) := (dotProduct_mulVec _ _ _).symm
    _ = w ⬝ᵥ (Eᵀ * M * E) *ᵥ w := by rw [mulVec_mulVec]

private lemma isSymm_transpose_mul_mul {m n : Type*} [Fintype m] {M : Matrix m m ℝ}
    (hM : M.IsSymm) (E : Matrix m n ℝ) : (Eᵀ * M * E).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM.eq, Matrix.mul_assoc]

private lemma euclideanSpace_norm_sq_eq_dotProduct {n : Type*} [Fintype n]
    (x : EuclideanSpace ℝ n) : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ sq _

private lemma mem_sphere_zero_one_iff_dotProduct {n : Type*} [Fintype n]
    {x : EuclideanSpace ℝ n} :
    x ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 ↔ x.ofLp ⬝ᵥ x.ofLp = 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq := euclideanSpace_norm_sq_eq_dotProduct x
  exact ⟨fun hx ↦ by rw [← hsq, hx, one_pow], fun hx ↦ by have := norm_nonneg x; nlinarith⟩

private lemma neg_dotProduct_mulVec_neg {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x : n → ℝ) :
    (-x) ⬝ᵥ M *ᵥ (-x) = x ⬝ᵥ M *ᵥ x := by
  simp only [mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

private lemma exists_angle_cos_sin {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s]
  let θ : ℝ := if 0 ≤ s then Real.arccos c else -Real.arccos c
  refine ⟨θ, by by_cases hs : 0 ≤ s <;> simp [θ, hs, Real.cos_arccos hc1 hc2], ?_⟩
  have hsq : 1 - c ^ 2 = s ^ 2 := by linarith
  by_cases hs : 0 ≤ s
  · simp [θ, hs, Real.sin_arccos, hsq, Real.sqrt_sq hs]
  · push Not at hs
    simp only [θ, not_le.mpr hs, ↓reduceIte, Real.sin_neg, Real.sin_arccos, hsq]
    rw [← neg_sq s, Real.sqrt_sq (by linarith : 0 ≤ -s)]; ring

end Helpers

/-! ### Brickman's Theorem (1961): Unit-Sphere Joint Range Convexity for $n \ge 3$ -/

section Brickman

private lemma diag_quad_fin_three (d x : Fin 3 → ℝ) :
    x ⬝ᵥ diagonal d *ᵥ x = d 0 * x 0 ^ 2 + d 1 * x 1 ^ 2 + d 2 * x 2 ^ 2 := by
  simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_three]; ring

private lemma dotProduct_fin_three (x y : Fin 3 → ℝ) :
    x ⬝ᵥ y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp only [dotProduct, Fin.sum_univ_three]

private lemma eq_zero_of_three_pos_mul_sq_sum {d u : Fin 3 → ℝ}
    (hd0 : 0 < d 0) (hd1 : 0 < d 1) (hd2 : 0 < d 2)
    (hsum : d 0 * u 0 ^ 2 + d 1 * u 1 ^ 2 + d 2 * u 2 ^ 2 = 0) :
    u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 := by
  have h0 : 0 ≤ d 0 * u 0 ^ 2 := mul_nonneg hd0.le (sq_nonneg _)
  have h1 : 0 ≤ d 1 * u 1 ^ 2 := mul_nonneg hd1.le (sq_nonneg _)
  have h2 : 0 ≤ d 2 * u 2 ^ 2 := mul_nonneg hd2.le (sq_nonneg _)
  exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hd0.ne'),
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hd1.ne'),
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hd2.ne')⟩

private lemma continuous_mulVec_quad (N : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous fun x : Fin 3 → ℝ ↦ x ⬝ᵥ N *ᵥ x := by
  change Continuous fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, x i * (∑ j : Fin 3, N i j * x j)
  fun_prop

private lemma exists_sphere_zero_from_e2 (d : Fin 3 → ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ)
    (hd1 : d 1 = 0) {b : Fin 3 → ℝ} (hb1 : b ⬝ᵥ b = 1) (hb0 : b ⬝ᵥ diagonal d *ᵥ b = 0)
    (hdiff : ((![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ N *ᵥ ![0, 1, 0]) * (b ⬝ᵥ N *ᵥ b) < 0) :
    ∃ w : Fin 3 → ℝ, w ⬝ᵥ w = 1 ∧ w ⬝ᵥ diagonal d *ᵥ w = 0 ∧ w ⬝ᵥ N *ᵥ w = 0 := by
  let p₀ : Fin 3 → ℝ := ![0, 1, 0]
  have hp₀1 : p₀ ⬝ᵥ p₀ = 1 := by simp [p₀]
  let γ : ℝ → Fin 3 → ℝ := fun t ↦ (1 - t) • p₀ + t • b
  have hγ_cont : Continuous γ := continuous_pi fun i ↦ by
    change Continuous fun t : ℝ ↦ (1 - t) * p₀ i + t * b i; fun_prop
  have hγ_ne : ∀ t ∈ Icc (0 : ℝ) 1, 0 < γ t ⬝ᵥ γ t := by
    intro t ht
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) fun h0 ↦ ?_
    have heq : t • b = -(1 - t) • p₀ := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_right (dotProduct_self_eq_zero.mp h0.symm)
    have hsq := congrArg (fun v : Fin 3 → ℝ ↦ v ⬝ᵥ v) heq
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hb1, hp₀1, mul_one] at hsq
    have ht_half : t = 1 / 2 := by nlinarith [ht.1, ht.2]
    have hb_eq : b = -p₀ := by
      rw [ht_half] at heq; ext i
      have hi := congrFun heq i
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢; linarith
    rw [hb_eq, neg_dotProduct_mulVec_neg] at hdiff
    nlinarith [sq_nonneg (p₀ ⬝ᵥ N *ᵥ p₀)]
  let w : ℝ → Fin 3 → ℝ := fun t ↦ (Real.sqrt (γ t ⬝ᵥ γ t))⁻¹ • γ t
  have hw_cont : ContinuousOn w (Icc (0 : ℝ) 1) := by
    have hdot_cont : Continuous fun t : ℝ ↦ γ t ⬝ᵥ γ t := by
      have : (fun t : ℝ ↦ γ t ⬝ᵥ γ t) =
          fun t ↦ γ t 0 * γ t 0 + γ t 1 * γ t 1 + γ t 2 * γ t 2 :=
        funext fun t ↦ dotProduct_fin_three _ _
      rw [this]; fun_prop
    exact (ContinuousOn.inv₀ hdot_cont.sqrt.continuousOn
      fun t ht ↦ (Real.sqrt_pos.mpr (hγ_ne t ht)).ne').smul hγ_cont.continuousOn
  let f : ℝ → ℝ := fun t ↦ w t ⬝ᵥ N *ᵥ w t
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) :=
    (continuous_mulVec_quad N).comp_continuousOn hw_cont
  have hf0 : f 0 = p₀ ⬝ᵥ N *ᵥ p₀ := by simp [f, w, γ, hp₀1]
  have hf1 : f 1 = b ⬝ᵥ N *ᵥ b := by simp [f, w, γ, hb1]
  have hmem : (0 : ℝ) ∈ uIcc (f 0) (f 1) := by
    rw [hf0, hf1]
    rcases mul_neg_iff.mp hdiff with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact mem_uIcc.mpr (Or.inr ⟨hn.le, hp.le⟩)
    · exact mem_uIcc.mpr (Or.inl ⟨hn.le, hp.le⟩)
  have huIcc : uIcc (f 0) (f 1) ⊆ f '' Icc 0 1 := by
    simpa only [uIcc_of_le zero_le_one] using
      intermediate_value_uIcc (a := (0 : ℝ)) (b := 1)
        (by simpa only [uIcc_of_le zero_le_one] using hf_cont)
  obtain ⟨t, ht, hft⟩ := huIcc hmem
  refine ⟨w t, ?_, ?_, hft⟩
  · have hpos := hγ_ne t ht
    simp only [w, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hsq := Real.sq_sqrt hpos.le
    field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']; linarith [hsq]
  · have hpos := hγ_ne t ht
    dsimp [w]; rw [inv_sqrt_smul_dotProduct_mulVec _ hpos, diag_quad_fin_three]
    have hγ0 : γ t 0 = t * b 0 := by change (1 - t) * (0 : ℝ) + t * b 0 = t * b 0; ring
    have hγ2 : γ t 2 = t * b 2 := by change (1 - t) * (0 : ℝ) + t * b 2 = t * b 2; ring
    rw [diag_quad_fin_three] at hb0
    rw [hγ0, hγ2, hd1]
    have hzero : d 0 * (t * b 0) ^ 2 + 0 * γ t 1 ^ 2 + d 2 * (t * b 2) ^ 2 =
        t ^ 2 * (d 0 * b 0 ^ 2 + d 1 * b 1 ^ 2 + d 2 * b 2 ^ 2) := by rw [hd1]; ring
    rw [hzero, hb0, mul_zero, mul_zero]

private lemma exists_sphere_zero_of_neg_pos_pos (d : Fin 3 → ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ)
    (hd0 : d 0 < 0) (hd1 : 0 < d 1) (hd2 : 0 < d 2) {u v : Fin 3 → ℝ}
    (hu1 : u ⬝ᵥ u = 1) (hv1 : v ⬝ᵥ v = 1)
    (hu0 : u ⬝ᵥ diagonal d *ᵥ u = 0) (hv0 : v ⬝ᵥ diagonal d *ᵥ v = 0)
    (huN : 0 < u ⬝ᵥ N *ᵥ u) (hvN : v ⬝ᵥ N *ᵥ v < 0) :
    ∃ w : Fin 3 → ℝ, w ⬝ᵥ w = 1 ∧ w ⬝ᵥ diagonal d *ᵥ w = 0 ∧ w ⬝ᵥ N *ᵥ w = 0 := by
  let r : ℝ → ℝ := fun θ ↦ Real.sqrt ((d 1 * Real.cos θ ^ 2 + d 2 * Real.sin θ ^ 2) / (-d 0))
  let raw : ℝ → Fin 3 → ℝ := fun θ ↦ ![r θ, Real.cos θ, Real.sin θ]
  let ψ : ℝ → Fin 3 → ℝ := fun θ ↦ (Real.sqrt (r θ ^ 2 + 1))⁻¹ • raw θ
  have hr_sq : ∀ θ : ℝ, r θ ^ 2 = (d 1 * Real.cos θ ^ 2 + d 2 * Real.sin θ ^ 2) / (-d 0) :=
    fun θ ↦ Real.sq_sqrt (div_nonneg (by positivity) (by linarith))
  have hraw0 : ∀ θ, raw θ 0 = r θ := fun _ ↦ rfl
  have hraw1 : ∀ θ, raw θ 1 = Real.cos θ := fun _ ↦ rfl
  have hraw2 : ∀ θ, raw θ 2 = Real.sin θ := fun _ ↦ rfl
  have hraw_dot : ∀ θ : ℝ, raw θ ⬝ᵥ raw θ = r θ ^ 2 + 1 := fun θ ↦ by
    rw [dotProduct_fin_three, hraw0, hraw1, hraw2]; nlinarith [Real.cos_sq_add_sin_sq θ]
  have hraw_diag : ∀ θ : ℝ, raw θ ⬝ᵥ diagonal d *ᵥ raw θ = 0 := fun θ ↦ by
    rw [diag_quad_fin_three, hraw0, hraw1, hraw2, hr_sq θ]; field_simp [hd0.ne]; ring
  have hψ_unit : ∀ θ : ℝ, ψ θ ⬝ᵥ ψ θ = 1 := fun θ ↦ by
    have hpos : 0 < r θ ^ 2 + 1 := by positivity
    dsimp [ψ]; conv_lhs => rhs; rw [← one_mulVec ((Real.sqrt (r θ ^ 2 + 1))⁻¹ • raw θ)]
    rw [inv_sqrt_smul_dotProduct_mulVec (1 : Matrix (Fin 3) (Fin 3) ℝ) hpos, one_mulVec,
      hraw_dot θ]
    exact inv_mul_cancel₀ hpos.ne'
  have hψ_diag : ∀ θ : ℝ, ψ θ ⬝ᵥ diagonal d *ᵥ ψ θ = 0 := fun θ ↦ by
    have hpos : 0 < r θ ^ 2 + 1 := by positivity
    dsimp [ψ]; rw [inv_sqrt_smul_dotProduct_mulVec (diagonal d) hpos, hraw_diag θ, mul_zero]
  have hψ_cont : Continuous ψ := by
    have hr_cont : Continuous r := Continuous.sqrt (Continuous.div_const (by fun_prop) (-d 0))
    have hraw_cont : Continuous raw := continuous_pi fun i ↦ by
      fin_cases i <;> [exact hr_cont; exact Real.continuous_cos; exact Real.continuous_sin]
    have hinv : Continuous fun θ : ℝ ↦ (Real.sqrt (r θ ^ 2 + 1))⁻¹ :=
      Continuous.inv₀ (hr_cont.pow 2 |>.add continuous_const).sqrt
        fun θ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    exact hinv.smul hraw_cont
  have hlift : ∀ z : Fin 3 → ℝ, z ⬝ᵥ z = 1 → z ⬝ᵥ diagonal d *ᵥ z = 0 →
      ∃ θ : ℝ, ψ θ ⬝ᵥ N *ᵥ ψ θ = z ⬝ᵥ N *ᵥ z := by
    intro z hz1 hz0
    let z' : Fin 3 → ℝ := if 0 < z 0 then z else -z
    have hz'_dot : z' ⬝ᵥ z' = 1 := by
      by_cases h : 0 < z 0 <;> simp [z', h, hz1, neg_dotProduct, dotProduct_neg]
    have hz'_diag : z' ⬝ᵥ diagonal d *ᵥ z' = 0 := by
      dsimp [z']; split_ifs
      · exact hz0
      · rw [neg_dotProduct_mulVec_neg, hz0]
    have hz'_N : z' ⬝ᵥ N *ᵥ z' = z ⬝ᵥ N *ᵥ z := by
      dsimp [z']; split_ifs
      · rfl
      · exact neg_dotProduct_mulVec_neg N z
    have hz0_ne : z 0 ≠ 0 := by
      intro h0; rw [diag_quad_fin_three, h0] at hz0; rw [dotProduct_fin_three, h0] at hz1
      have : 0 ≤ d 1 * z 1 ^ 2 := mul_nonneg hd1.le (sq_nonneg _)
      have : 0 ≤ d 2 * z 2 ^ 2 := mul_nonneg hd2.le (sq_nonneg _)
      have hz1_eq : z 1 = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hd1.ne')
      have hz2_eq : z 2 = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hd2.ne')
      rw [hz1_eq, hz2_eq] at hz1; norm_num at hz1
    have hz'_pos : 0 < z' 0 := by
      rcases lt_or_gt_of_ne hz0_ne with hneg | hpos
      · simp [z', not_lt.mpr hneg.le, hneg]
      · simp [z', hpos]
    have htail_pos : 0 < z' 1 ^ 2 + z' 2 ^ 2 := by
      rw [diag_quad_fin_three] at hz'_diag; nlinarith [sq_pos_of_pos hz'_pos, hd0]
    let ρ : ℝ := Real.sqrt (z' 1 ^ 2 + z' 2 ^ 2)
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr htail_pos
    have hρ_sq : ρ ^ 2 = z' 1 ^ 2 + z' 2 ^ 2 := Real.sq_sqrt htail_pos.le
    obtain ⟨θ, hcos, hsin⟩ := exists_angle_cos_sin (c := z' 1 / ρ) (s := z' 2 / ρ)
      (by field_simp [hρ_pos.ne']; linarith [hρ_sq])
    have hr_eq : r θ = z' 0 / ρ := by
      have hr_sq_eq : r θ ^ 2 = (z' 0 / ρ) ^ 2 := by
        rw [hr_sq θ, hcos, hsin]; rw [diag_quad_fin_three] at hz'_diag
        have hnum : d 1 * (z' 1 / ρ) ^ 2 + d 2 * (z' 2 / ρ) ^ 2 =
            (-d 0) * z' 0 ^ 2 / ρ ^ 2 := by field_simp [hρ_pos.ne']; linarith
        rw [hnum]; field_simp [hd0.ne, hρ_pos.ne']
      have hnn1 : 0 ≤ r θ := Real.sqrt_nonneg _
      have hnn2 : 0 ≤ z' 0 / ρ := div_nonneg hz'_pos.le hρ_pos.le
      nlinarith
    have hdenom : Real.sqrt (r θ ^ 2 + 1) = ρ⁻¹ := by
      have hsum : r θ ^ 2 + 1 = (ρ⁻¹) ^ 2 := by
        rw [hr_eq]; rw [dotProduct_fin_three] at hz'_dot
        field_simp [hρ_pos.ne']; linarith [hρ_sq]
      rw [hsum, Real.sqrt_sq (inv_nonneg.mpr hρ_pos.le)]
    have hψ_eq : ψ θ = z' := by
      ext i; fin_cases i
      · change (Real.sqrt (r θ ^ 2 + 1))⁻¹ * r θ = z' 0
        rw [hdenom, inv_inv, hr_eq]; exact mul_div_cancel₀ _ hρ_pos.ne'
      · change (Real.sqrt (r θ ^ 2 + 1))⁻¹ * Real.cos θ = z' 1
        rw [hdenom, inv_inv, hcos]; exact mul_div_cancel₀ _ hρ_pos.ne'
      · change (Real.sqrt (r θ ^ 2 + 1))⁻¹ * Real.sin θ = z' 2
        rw [hdenom, inv_inv, hsin]; exact mul_div_cancel₀ _ hρ_pos.ne'
    exact ⟨θ, by rw [hψ_eq, hz'_N]⟩
  obtain ⟨θ_u, hθ_u⟩ := hlift u hu1 hu0
  obtain ⟨θ_v, hθ_v⟩ := hlift v hv1 hv0
  let f : ℝ → ℝ := fun θ ↦ ψ θ ⬝ᵥ N *ᵥ ψ θ
  have hmem : (0 : ℝ) ∈ uIcc (f θ_v) (f θ_u) := mem_uIcc.mpr (Or.inl ⟨by dsimp [f]; linarith,
    by dsimp [f]; linarith⟩)
  obtain ⟨θ, _, hθ⟩ :=
    intermediate_value_uIcc ((continuous_mulVec_quad N).comp hψ_cont).continuousOn hmem
  exact ⟨ψ θ, hψ_unit θ, hψ_diag θ, hθ⟩

private lemma dotProduct_perm {n : Type*} [Fintype n] (σ : Equiv.Perm n) (x : n → ℝ) :
    (x ∘ σ) ⬝ᵥ (x ∘ σ) = x ⬝ᵥ x := by
  simp only [dotProduct, Function.comp_apply]; exact Equiv.sum_comp σ fun i ↦ x i * x i

private lemma diag_quad_perm {n : Type*} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n)
    (d x : n → ℝ) : (x ∘ σ) ⬝ᵥ diagonal (d ∘ σ) *ᵥ (x ∘ σ) = x ⬝ᵥ diagonal d *ᵥ x := by
  simp only [dotProduct, mulVec_diagonal, Function.comp_apply]
  exact Equiv.sum_comp σ fun i ↦ x i * (d i * x i)

private lemma mulVec_quad_perm {n : Type*} [Fintype n] (σ : Equiv.Perm n) (N : Matrix n n ℝ)
    (x : n → ℝ) : (x ∘ σ) ⬝ᵥ (N.submatrix σ σ) *ᵥ (x ∘ σ) = x ⬝ᵥ N *ᵥ x := by
  simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply]
  refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
  congr 1; exact Fintype.sum_equiv σ _ _ fun j ↦ rfl

private lemma exists_sphere_zero_diagonal_perm (σ : Equiv.Perm (Fin 3)) (d : Fin 3 → ℝ)
    (N : Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∃ w' : Fin 3 → ℝ, w' ⬝ᵥ w' = 1 ∧
      w' ⬝ᵥ diagonal (d ∘ σ) *ᵥ w' = 0 ∧ w' ⬝ᵥ (N.submatrix σ σ) *ᵥ w' = 0) :
    ∃ w : Fin 3 → ℝ, w ⬝ᵥ w = 1 ∧ w ⬝ᵥ diagonal d *ᵥ w = 0 ∧ w ⬝ᵥ N *ᵥ w = 0 := by
  obtain ⟨w', hw'1, hw'd, hw'N⟩ := h
  let w : Fin 3 → ℝ := w' ∘ σ.symm
  have hw_comp : w ∘ σ = w' := by ext i; simp [w]
  exact ⟨w, by rw [← dotProduct_perm σ w, hw_comp, hw'1],
    by rw [← diag_quad_perm σ d w, hw_comp, hw'd],
    by rw [← mulVec_quad_perm σ N w, hw_comp, hw'N]⟩

private lemma exists_sphere_zero_diagonal_two_pos (d : Fin 3 → ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ)
    {u v : Fin 3 → ℝ} (hu1 : u ⬝ᵥ u = 1) (hv1 : v ⬝ᵥ v = 1)
    (hu0 : u ⬝ᵥ diagonal d *ᵥ u = 0) (hv0 : v ⬝ᵥ diagonal d *ᵥ v = 0)
    (huN : 0 < u ⬝ᵥ N *ᵥ u) (hvN : v ⬝ᵥ N *ᵥ v < 0)
    (h0 : d 0 ≠ 0) (h1 : d 1 ≠ 0) (h2 : d 2 ≠ 0)
    (htwo : (0 < d 0 ∧ 0 < d 1) ∨ (0 < d 0 ∧ 0 < d 2) ∨ (0 < d 1 ∧ 0 < d 2)) :
    ∃ w : Fin 3 → ℝ, w ⬝ᵥ w = 1 ∧ w ⬝ᵥ diagonal d *ᵥ w = 0 ∧ w ⬝ᵥ N *ᵥ w = 0 := by
  have hperm : ∀ σ : Equiv.Perm (Fin 3),
      (d ∘ σ) 0 < 0 → 0 < (d ∘ σ) 1 → 0 < (d ∘ σ) 2 →
      ∃ w : Fin 3 → ℝ, w ⬝ᵥ w = 1 ∧ w ⬝ᵥ diagonal d *ᵥ w = 0 ∧ w ⬝ᵥ N *ᵥ w = 0 := fun σ a b c ↦
    exists_sphere_zero_diagonal_perm σ d N <|
      exists_sphere_zero_of_neg_pos_pos (d ∘ σ) (N.submatrix σ σ) a b c
        (by rw [dotProduct_perm σ u, hu1]) (by rw [dotProduct_perm σ v, hv1])
        (by rw [diag_quad_perm σ d u, hu0]) (by rw [diag_quad_perm σ d v, hv0])
        (by rw [mulVec_quad_perm σ N u]; exact huN) (by rw [mulVec_quad_perm σ N v]; exact hvN)
  rw [diag_quad_fin_three] at hu0; rw [dotProduct_fin_three] at hu1
  rcases htwo with ⟨hd0, hd1⟩ | ⟨hd0, hd2⟩ | ⟨hd1, hd2⟩
  · rcases lt_or_gt_of_ne h2 with hd2 | hd2
    · exact hperm (Equiv.swap 0 2) (by simpa) (by simpa) (by simpa)
    · exfalso; obtain ⟨a, b, c⟩ := eq_zero_of_three_pos_mul_sq_sum hd0 hd1 hd2 hu0
      rw [a, b, c] at hu1; norm_num at hu1
  · rcases lt_or_gt_of_ne h1 with hd1 | hd1
    · exact hperm (Equiv.swap 0 1) (by simpa) (by simpa) (by simpa)
    · exfalso; obtain ⟨a, b, c⟩ := eq_zero_of_three_pos_mul_sq_sum hd0 hd1 hd2 hu0
      rw [a, b, c] at hu1; norm_num at hu1
  · rcases lt_or_gt_of_ne h0 with hd0 | hd0
    · exact hperm (Equiv.refl _) hd0 hd1 hd2
    · exfalso; obtain ⟨a, b, c⟩ := eq_zero_of_three_pos_mul_sq_sum hd0 hd1 hd2 hu0
      rw [a, b, c] at hu1; norm_num at hu1

private lemma exists_sphere_zero_diagonal_fin_three (d : Fin 3 → ℝ)
    (N : Matrix (Fin 3) (Fin 3) ℝ) {u v : Fin 3 → ℝ}
    (hu1 : u ⬝ᵥ u = 1) (hv1 : v ⬝ᵥ v = 1)
    (hu0 : u ⬝ᵥ diagonal d *ᵥ u = 0) (hv0 : v ⬝ᵥ diagonal d *ᵥ v = 0)
    (huN : 0 < u ⬝ᵥ N *ᵥ u) (hvN : v ⬝ᵥ N *ᵥ v < 0) :
    ∃ w : Fin 3 → ℝ, w ⬝ᵥ w = 1 ∧ w ⬝ᵥ diagonal d *ᵥ w = 0 ∧ w ⬝ᵥ N *ᵥ w = 0 := by
  by_cases hzero : ∃ i : Fin 3, d i = 0
  · obtain ⟨i, hi⟩ := hzero
    let σ : Equiv.Perm (Fin 3) := Equiv.swap i 1
    refine exists_sphere_zero_diagonal_perm σ d N ?_
    let d' : Fin 3 → ℝ := d ∘ σ
    let N' : Matrix (Fin 3) (Fin 3) ℝ := N.submatrix σ σ
    have hd1 : d' 1 = 0 := by simp [d', σ, hi]
    let p₀ : Fin 3 → ℝ := ![0, 1, 0]
    rcases lt_trichotomy (p₀ ⬝ᵥ N' *ᵥ p₀) 0 with hp_neg | hp_zero | hp_pos
    · exact exists_sphere_zero_from_e2 d' N' hd1 (by rw [dotProduct_perm σ u, hu1])
        (by rw [diag_quad_perm σ d u, hu0])
        (mul_neg_of_neg_of_pos hp_neg (by rw [mulVec_quad_perm σ N u]; exact huN))
    · refine ⟨p₀, by simp [p₀], ?_, hp_zero⟩
      rw [diag_quad_fin_three]
      change (d ∘ σ) 0 * p₀ 0 ^ 2 + d' 1 * p₀ 1 ^ 2 + (d ∘ σ) 2 * p₀ 2 ^ 2 = 0
      rw [hd1]; simp [p₀]
    · exact exists_sphere_zero_from_e2 d' N' hd1 (by rw [dotProduct_perm σ v, hv1])
        (by rw [diag_quad_perm σ d v, hv0])
        (mul_neg_of_pos_of_neg hp_pos (by rw [mulVec_quad_perm σ N v]; exact hvN))
  · push Not at hzero
    by_cases htwo : (0 < d 0 ∧ 0 < d 1) ∨ (0 < d 0 ∧ 0 < d 2) ∨ (0 < d 1 ∧ 0 < d 2)
    · exact exists_sphere_zero_diagonal_two_pos d N hu1 hv1 hu0 hv0 huN hvN
        (hzero 0) (hzero 1) (hzero 2) htwo
    · have hdiag_neg : diagonal (-d) = -diagonal d := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      have htwo_neg : (0 < (-d) 0 ∧ 0 < (-d) 1) ∨ (0 < (-d) 0 ∧ 0 < (-d) 2) ∨
          (0 < (-d) 1 ∧ 0 < (-d) 2) := by
        rcases lt_or_gt_of_ne (hzero 0) with a | a <;>
          rcases lt_or_gt_of_ne (hzero 1) with b | b <;>
          rcases lt_or_gt_of_ne (hzero 2) with c | c <;> simp only [Pi.neg_apply] <;>
          first | exact Or.inl ⟨by linarith, by linarith⟩
                | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
                | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
                | (exfalso; exact htwo (by tauto))
      obtain ⟨w, hw1, hwd, hwN⟩ := exists_sphere_zero_diagonal_two_pos (-d) N hu1 hv1
        (by rw [hdiag_neg, neg_mulVec, dotProduct_neg, hu0, neg_zero])
        (by rw [hdiag_neg, neg_mulVec, dotProduct_neg, hv0, neg_zero])
        huN hvN (neg_ne_zero.mpr (hzero 0)) (neg_ne_zero.mpr (hzero 1)) (neg_ne_zero.mpr (hzero 2))
        htwo_neg
      rw [hdiag_neg, neg_mulVec, dotProduct_neg, neg_eq_zero] at hwd
      exact ⟨w, hw1, hwd, hwN⟩

private lemma exists_common_sphere_zero_fin_three {M₁ M₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hM₂ : M₂.IsSymm) {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hu2 : u.ofLp ⬝ᵥ M₂ *ᵥ u.ofLp = 0) (hv2 : v.ofLp ⬝ᵥ M₂ *ᵥ v.ofLp = 0)
    (hu1 : 0 < u.ofLp ⬝ᵥ M₁ *ᵥ u.ofLp) (hv1 : v.ofLp ⬝ᵥ M₁ *ᵥ v.ofLp < 0) :
    ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      w.ofLp ⬝ᵥ M₂ *ᵥ w.ofLp = 0 ∧ w.ofLp ⬝ᵥ M₁ *ᵥ w.ofLp = 0 := by
  have hM₂H : M₂.IsHermitian := isHermitian_iff_isSymm.mpr hM₂
  let U : Matrix (Fin 3) (Fin 3) ℝ := (hM₂H.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  let d : Fin 3 → ℝ := hM₂H.eigenvalues
  have hUU_tr : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hM₂H.eigenvectorUnitary
  have hU_trU : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM₂H.eigenvectorUnitary
  have hdiag : Uᵀ * M₂ * U = diagonal d := by
    simpa only [U, d, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
      transpose_transpose, Matrix.mul_assoc] using hM₂H.conjStarAlgAut_star_eigenvectorUnitary
  have hconj_dot : ∀ z : Fin 3 → ℝ, (Uᵀ *ᵥ z) ⬝ᵥ (Uᵀ *ᵥ z) = z ⬝ᵥ z := fun z ↦ by
    have h1 : (Uᵀ *ᵥ z) ⬝ᵥ (Uᵀ *ᵥ z) =
        (Uᵀ *ᵥ z) ⬝ᵥ (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (Uᵀ *ᵥ z) := by rw [one_mulVec]
    rw [h1, dotProduct_congr_mul, transpose_transpose, Matrix.mul_one, hUU_tr, one_mulVec]
  have hconj_quad : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (z : Fin 3 → ℝ),
      (Uᵀ *ᵥ z) ⬝ᵥ (Uᵀ * M * U) *ᵥ (Uᵀ *ᵥ z) = z ⬝ᵥ M *ᵥ z := fun M z ↦ by
    rw [← dotProduct_congr_mul, mulVec_mulVec, hUU_tr, one_mulVec]
  obtain ⟨w', hw'1, hw'd, hw'N⟩ := exists_sphere_zero_diagonal_fin_three d (Uᵀ * M₁ * U)
    (by rw [hconj_dot, mem_sphere_zero_one_iff_dotProduct.mp hu])
    (by rw [hconj_dot, mem_sphere_zero_one_iff_dotProduct.mp hv])
    (by rw [← hdiag, hconj_quad, hu2]) (by rw [← hdiag, hconj_quad, hv2])
    (by rw [hconj_quad]; exact hu1) (by rw [hconj_quad]; exact hv1)
  refine ⟨WithLp.toLp 2 (U *ᵥ w'), mem_sphere_zero_one_iff_dotProduct.mpr ?_, ?_, ?_⟩
  · change (U *ᵥ w') ⬝ᵥ (U *ᵥ w') = 1
    have h1 : (U *ᵥ w') ⬝ᵥ (U *ᵥ w') =
        (U *ᵥ w') ⬝ᵥ (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (U *ᵥ w') := by rw [one_mulVec]
    rw [h1, dotProduct_congr_mul, Matrix.mul_one, hU_trU, one_mulVec, hw'1]
  · change (U *ᵥ w') ⬝ᵥ M₂ *ᵥ (U *ᵥ w') = 0; rw [dotProduct_congr_mul, hdiag, hw'd]
  · change (U *ᵥ w') ⬝ᵥ M₁ *ᵥ (U *ᵥ w') = 0; rw [dotProduct_congr_mul]; exact hw'N

private lemma convex_image_sphere_quadFormPair_fin_three {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    Convex ℝ ((fun x : EuclideanSpace ℝ (Fin 3) ↦
      (x.ofLp ⬝ᵥ A *ᵥ x.ofLp, x.ofLp ⬝ᵥ B *ᵥ x.ofLp)) '' Metric.sphere 0 1) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    exact ⟨v, hv, by simp [hb1]⟩
  by_cases hb0 : b = 0
  · subst hb0
    have ha1 : a = 1 := by linarith
    exact ⟨u, hu, by simp [ha1]⟩
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  let p₁ : ℝ := a * (u.ofLp ⬝ᵥ A *ᵥ u.ofLp) + b * (v.ofLp ⬝ᵥ A *ᵥ v.ofLp)
  let p₂ : ℝ := a * (u.ofLp ⬝ᵥ B *ᵥ u.ofLp) + b * (v.ofLp ⬝ᵥ B *ᵥ v.ofLp)
  let A' : Matrix (Fin 3) (Fin 3) ℝ := A - p₁ • 1
  let B' : Matrix (Fin 3) (Fin 3) ℝ := B - p₂ • 1
  have heval : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ)
      (z : EuclideanSpace ℝ (Fin 3)), z ∈ Metric.sphere 0 1 →
      z.ofLp ⬝ᵥ (M - p • 1) *ᵥ z.ofLp = z.ofLp ⬝ᵥ M *ᵥ z.ofLp - p := fun M p z hz ↦ by
    simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, mem_sphere_zero_one_iff_dotProduct.mp hz, mul_one]
  let q₁ : ℝ := u.ofLp ⬝ᵥ A' *ᵥ u.ofLp
  let q₂ : ℝ := u.ofLp ⬝ᵥ B' *ᵥ u.ofLp
  have hb_sub : b = 1 - a := by linarith
  have hbvA : b * (v.ofLp ⬝ᵥ A' *ᵥ v.ofLp) = -(a * q₁) := by
    dsimp [q₁]; rw [heval A p₁ u hu, heval A p₁ v hv]; dsimp [p₁]; rw [hb_sub]; linarith
  have hbvB : b * (v.ofLp ⬝ᵥ B' *ᵥ v.ofLp) = -(a * q₂) := by
    dsimp [q₂]; rw [heval B p₂ u hu, heval B p₂ v hv]; dsimp [p₂]; rw [hb_sub]; linarith
  by_cases hq0 : q₁ = 0 ∧ q₂ = 0
  · refine ⟨u, hu, Prod.ext ?_ ?_⟩
    · have h1 := hq0.1; dsimp [q₁] at h1; rw [heval A p₁ u hu] at h1
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; dsimp [p₁] at h1; linarith
    · have h2 := hq0.2; dsimp [q₂] at h2; rw [heval B p₂ u hu] at h2
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; dsimp [p₂] at h2; linarith
  · have hq_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := by
      by_contra! hle
      exact hq0 ⟨by nlinarith [sq_nonneg q₁, sq_nonneg q₂],
        by nlinarith [sq_nonneg q₁, sq_nonneg q₂]⟩
    let M₁ : Matrix (Fin 3) (Fin 3) ℝ := q₁ • A' + q₂ • B'
    let M₂ : Matrix (Fin 3) (Fin 3) ℝ := (-q₂) • A' + q₁ • B'
    have hM₂ : M₂.IsSymm := ((hA.sub (isSymm_one.smul p₁)).smul (-q₂)).add
      ((hB.sub (isSymm_one.smul p₂)).smul q₁)
    have huM₂ : u.ofLp ⬝ᵥ M₂ *ᵥ u.ofLp = 0 := by
      simp only [M₂, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      change (-q₂) * q₁ + q₁ * q₂ = 0; ring
    have hvM₂ : v.ofLp ⬝ᵥ M₂ *ᵥ v.ofLp = 0 := by
      have hmul : b * (v.ofLp ⬝ᵥ M₂ *ᵥ v.ofLp) = 0 := by
        simp only [M₂, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
        calc b * (-q₂ * (v.ofLp ⬝ᵥ A' *ᵥ v.ofLp) + q₁ * (v.ofLp ⬝ᵥ B' *ᵥ v.ofLp))
            = (-q₂) * (b * (v.ofLp ⬝ᵥ A' *ᵥ v.ofLp)) +
                q₁ * (b * (v.ofLp ⬝ᵥ B' *ᵥ v.ofLp)) := by ring
          _ = 0 := by rw [hbvA, hbvB]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hb_pos.ne'
    have huM₁ : 0 < u.ofLp ⬝ᵥ M₁ *ᵥ u.ofLp := by
      simp only [M₁, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      change 0 < q₁ * q₁ + q₂ * q₂; nlinarith
    have hvM₁ : v.ofLp ⬝ᵥ M₁ *ᵥ v.ofLp < 0 := by
      have hmul : b * (v.ofLp ⬝ᵥ M₁ *ᵥ v.ofLp) = -a * (q₁ ^ 2 + q₂ ^ 2) := by
        simp only [M₁, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
        calc b * (q₁ * (v.ofLp ⬝ᵥ A' *ᵥ v.ofLp) + q₂ * (v.ofLp ⬝ᵥ B' *ᵥ v.ofLp))
            = q₁ * (b * (v.ofLp ⬝ᵥ A' *ᵥ v.ofLp)) +
                q₂ * (b * (v.ofLp ⬝ᵥ B' *ᵥ v.ofLp)) := by ring
          _ = -a * (q₁ ^ 2 + q₂ ^ 2) := by rw [hbvA, hbvB]; ring
      have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hneg : b * (v.ofLp ⬝ᵥ M₁ *ᵥ v.ofLp) < 0 := by
        rw [hmul]; exact mul_neg_of_neg_of_pos (by linarith) hq_pos
      exact (mul_neg_iff.mp hneg).elim (fun ⟨_, h⟩ ↦ h) (fun ⟨h, _⟩ ↦ by linarith)
    obtain ⟨w, hw, hwM₂, hwM₁⟩ :=
      exists_common_sphere_zero_fin_three hM₂ hu hv huM₂ hvM₂ huM₁ hvM₁
    simp only [M₁, M₂, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      at hwM₁ hwM₂
    have hwA' : w.ofLp ⬝ᵥ A' *ᵥ w.ofLp = 0 := by
      have hmul : (q₁ ^ 2 + q₂ ^ 2) * (w.ofLp ⬝ᵥ A' *ᵥ w.ofLp) = 0 := by
        calc (q₁ ^ 2 + q₂ ^ 2) * (w.ofLp ⬝ᵥ A' *ᵥ w.ofLp)
            = q₁ * (q₁ * (w.ofLp ⬝ᵥ A' *ᵥ w.ofLp) + q₂ * (w.ofLp ⬝ᵥ B' *ᵥ w.ofLp)) -
                q₂ * ((-q₂) * (w.ofLp ⬝ᵥ A' *ᵥ w.ofLp) +
                  q₁ * (w.ofLp ⬝ᵥ B' *ᵥ w.ofLp)) := by ring
          _ = 0 := by rw [hwM₁, hwM₂]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hq_pos.ne'
    have hwB' : w.ofLp ⬝ᵥ B' *ᵥ w.ofLp = 0 := by
      have hmul : (q₁ ^ 2 + q₂ ^ 2) * (w.ofLp ⬝ᵥ B' *ᵥ w.ofLp) = 0 := by
        calc (q₁ ^ 2 + q₂ ^ 2) * (w.ofLp ⬝ᵥ B' *ᵥ w.ofLp)
            = q₂ * (q₁ * (w.ofLp ⬝ᵥ A' *ᵥ w.ofLp) + q₂ * (w.ofLp ⬝ᵥ B' *ᵥ w.ofLp)) +
                q₁ * ((-q₂) * (w.ofLp ⬝ᵥ A' *ᵥ w.ofLp) +
                  q₁ * (w.ofLp ⬝ᵥ B' *ᵥ w.ofLp)) := by ring
          _ = 0 := by rw [hwM₁, hwM₂]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hq_pos.ne'
    rw [heval A p₁ w hw, sub_eq_zero] at hwA'
    rw [heval B p₂ w hw, sub_eq_zero] at hwB'
    exact ⟨w, hw, Prod.ext (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; exact hwA')
      (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; exact hwB')⟩

private lemma exists_unit_orthogonal_complement {n : Type*} [Fintype n]
    {K : Submodule ℝ (EuclideanSpace ℝ n)} (hdim : Module.finrank ℝ K < Fintype.card n) :
    ∃ e : EuclideanSpace ℝ n, e ∈ Kᗮ ∧ ‖e‖ = 1 := by
  have hadd := K.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace] at hadd
  have hpos : 0 < Module.finrank ℝ Kᗮ := by omega
  have : Nontrivial Kᗮ := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨w, hw⟩ := exists_ne (0 : Kᗮ)
  refine ⟨‖(w : EuclideanSpace ℝ n)‖⁻¹ • (w : EuclideanSpace ℝ n),
    Kᗮ.smul_mem _ w.property, norm_smul_inv_norm (fun h0 ↦ hw (Subtype.ext h0))⟩

/-- **Brickman's Theorem (1961)**: for symmetric real matrices `A` and `B` in dimension at least
`3` (`3 ≤ Fintype.card n`), the image of the Euclidean unit sphere `Metric.sphere 0 1` under the
quadratic-form pair `x ↦ (x.ofLp ⬝ᵥ A *ᵥ x.ofLp, x.ofLp ⬝ᵥ B *ᵥ x.ofLp)` is convex in `ℝ × ℝ`. -/
theorem convex_image_sphere_quadFormPair {n : Type*} [Fintype n] (hn : 3 ≤ Fintype.card n)
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    Convex ℝ ((fun x : EuclideanSpace ℝ n ↦ (x.ofLp ⬝ᵥ A *ᵥ x.ofLp, x.ofLp ⬝ᵥ B *ᵥ x.ofLp)) ''
      Metric.sphere 0 1) := by
  classical
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  let e₁ : EuclideanSpace ℝ n := x
  have he₁_inner : ⟪e₁, e₁⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hx, one_pow]
  let c₁ : ℝ := ⟪e₁, y⟫_ℝ
  let y' : EuclideanSpace ℝ n := y - c₁ • e₁
  have hy'_orth : ⟪e₁, y'⟫_ℝ = 0 := by
    simp only [y', inner_sub_right, inner_smul_right, he₁_inner, mul_one, c₁, sub_self]
  have he₂_ex : ∃ e₂ : EuclideanSpace ℝ n, ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧
      ∃ c₂ : ℝ, y = c₁ • e₁ + c₂ • e₂ := by
    by_cases hy'0 : y' = 0
    · let S₁ : Finset (EuclideanSpace ℝ n) := {e₁}
      have hdim1 : Module.finrank ℝ (Submodule.span ℝ (S₁ : Set (EuclideanSpace ℝ n))) <
          Fintype.card n := by
        have hle := finrank_span_finset_le_card (R := ℝ) S₁
        change Module.finrank ℝ (Submodule.span ℝ (S₁ : Set (EuclideanSpace ℝ n))) ≤ S₁.card at hle
        have : S₁.card ≤ 1 := by simp [S₁]
        omega
      obtain ⟨e₂, he₂_orth, he₂_norm⟩ := exists_unit_orthogonal_complement hdim1
      refine ⟨e₂, he₂_norm, (Submodule.mem_orthogonal _ _).mp he₂_orth e₁
        (Submodule.subset_span (by simp [S₁])), 0, ?_⟩
      rw [zero_smul, add_zero]; exact sub_eq_zero.mp hy'0
    · refine ⟨‖y'‖⁻¹ • y', norm_smul_inv_norm hy'0, ?_, ‖y'‖, ?_⟩
      · rw [inner_smul_right, hy'_orth, mul_zero]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy'0), one_smul]
        exact (add_sub_cancel (c₁ • e₁) y).symm
  obtain ⟨e₂, he₂_norm, he₁₂, c₂, hy_eq⟩ := he₂_ex
  have he₃_ex : ∃ e₃ : EuclideanSpace ℝ n, ‖e₃‖ = 1 ∧ ⟪e₁, e₃⟫_ℝ = 0 ∧ ⟪e₂, e₃⟫_ℝ = 0 := by
    let S₂ : Finset (EuclideanSpace ℝ n) := {e₁, e₂}
    have hdim2 : Module.finrank ℝ (Submodule.span ℝ (S₂ : Set (EuclideanSpace ℝ n))) <
        Fintype.card n := by
      have hle := finrank_span_finset_le_card (R := ℝ) S₂
      change Module.finrank ℝ (Submodule.span ℝ (S₂ : Set (EuclideanSpace ℝ n))) ≤ S₂.card at hle
      have : S₂.card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨e₃, he₃_orth, he₃_norm⟩ := exists_unit_orthogonal_complement hdim2
    exact ⟨e₃, he₃_norm,
      (Submodule.mem_orthogonal _ _).mp he₃_orth e₁ (Submodule.subset_span (by simp [S₂])),
      (Submodule.mem_orthogonal _ _).mp he₃_orth e₂ (Submodule.subset_span (by simp [S₂]))⟩
  obtain ⟨e₃, he₃_norm, he₁₃, he₂₃⟩ := he₃_ex
  let E : Matrix n (Fin 3) ℝ := Matrix.of fun i j ↦ (![e₁, e₂, e₃] j).ofLp i
  have hcol0 : (![e₁, e₂, e₃] : Fin 3 → EuclideanSpace ℝ n) 0 = e₁ := rfl
  have hcol1 : (![e₁, e₂, e₃] : Fin 3 → EuclideanSpace ℝ n) 1 = e₂ := rfl
  have hcol2 : (![e₁, e₂, e₃] : Fin 3 → EuclideanSpace ℝ n) 2 = e₃ := rfl
  have hι_dot : ∀ w : EuclideanSpace ℝ (Fin 3),
      (E *ᵥ w.ofLp) ⬝ᵥ (E *ᵥ w.ofLp) = w.ofLp ⬝ᵥ w.ofLp := by
    intro w
    let z : EuclideanSpace ℝ n := w 0 • e₁ + w 1 • e₂ + w 2 • e₃
    have hz_eq : E *ᵥ w.ofLp = z.ofLp := by
      ext i
      simp only [E, mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three,
        hcol0, hcol1, hcol2, z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hz_eq]
    change ⟪z, z⟫_ℝ = ⟪w, w⟫_ℝ
    have he₂_inner : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₂_norm, one_pow]
    have he₃_inner : ⟪e₃, e₃⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₃_norm, one_pow]
    have he₂₁ : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, he₁₂]
    have he₃₁ : ⟪e₃, e₁⟫_ℝ = 0 := by rw [real_inner_comm, he₁₃]
    have he₃₂ : ⟪e₃, e₂⟫_ℝ = 0 := by rw [real_inner_comm, he₂₃]
    simp only [z, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      he₁_inner, he₂_inner, he₃_inner, he₁₂, he₁₃, he₂₃, he₂₁, he₃₁, he₃₂,
      mul_one, mul_zero, add_zero, zero_add]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  let u : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  let v : EuclideanSpace ℝ (Fin 3) := !₂[c₁, c₂, 0]
  have hu_eq : E *ᵥ u.ofLp = x.ofLp := by
    ext i; simp [E, u, e₁, mulVec, dotProduct, Fin.sum_univ_three]
  have hv_eq : E *ᵥ v.ofLp = y.ofLp := by
    ext i; simp [E, v, hy_eq, mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  have hu_sphere : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_one_iff_dotProduct, ← hι_dot, hu_eq]
    exact mem_sphere_zero_one_iff_dotProduct.mp hx
  have hv_sphere : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_one_iff_dotProduct, ← hι_dot, hv_eq]
    exact mem_sphere_zero_one_iff_dotProduct.mp hy
  obtain ⟨w, hw_sphere, hw_pair⟩ := convex_image_sphere_quadFormPair_fin_three
    (isSymm_transpose_mul_mul hA E) (isSymm_transpose_mul_mul hB E)
    ⟨u, hu_sphere, rfl⟩ ⟨v, hv_sphere, rfl⟩ ha hb hab
  refine ⟨WithLp.toLp 2 (E *ᵥ w.ofLp), mem_sphere_zero_one_iff_dotProduct.mpr ?_, ?_⟩
  · change (E *ᵥ w.ofLp) ⬝ᵥ (E *ᵥ w.ofLp) = 1
    rw [hι_dot, mem_sphere_zero_one_iff_dotProduct.mp hw_sphere]
  · simp only [← dotProduct_congr_mul] at hw_pair ⊢
    rw [← hu_eq, ← hv_eq]
    exact hw_pair

end Brickman

/-! ### Polyak's Joint Numerical Range Convexity for Three Quadratic Forms (1998) -/

section PolyakConvexity

private lemma sphere_combo_quad_scale {n : Type*} [Fintype n] (B : Matrix n n ℝ)
    {u v w : EuclideanSpace ℝ n} {Rsq α β : ℝ}
    (hR : 0 < Rsq) (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w.ofLp ⬝ᵥ B *ᵥ w.ofLp =
      α * ((‖u‖⁻¹ • u).ofLp ⬝ᵥ B *ᵥ (‖u‖⁻¹ • u).ofLp) +
      β * ((‖v‖⁻¹ • v).ofLp ⬝ᵥ B *ᵥ (‖v‖⁻¹ • v).ofLp))
    (hα : α = ‖u‖ ^ 2 / Rsq) (hβ : β = ‖v‖ ^ 2 / Rsq) :
    (Real.sqrt Rsq • w.ofLp) ⬝ᵥ B *ᵥ (Real.sqrt Rsq • w.ofLp) =
      u.ofLp ⬝ᵥ B *ᵥ u.ofLp + v.ofLp ⬝ᵥ B *ᵥ v.ofLp := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [sqrt_smul_dotProduct_mulVec B hR.le, hw]
  have hu_sc : (‖u‖⁻¹ • u).ofLp ⬝ᵥ B *ᵥ (‖u‖⁻¹ • u).ofLp =
      (‖u‖ ^ 2)⁻¹ * (u.ofLp ⬝ᵥ B *ᵥ u.ofLp) := by
    change (‖u‖⁻¹ • u.ofLp) ⬝ᵥ B *ᵥ (‖u‖⁻¹ • u.ofLp) = _; rw [smul_dotProduct_mulVec, inv_pow]
  have hv_sc : (‖v‖⁻¹ • v).ofLp ⬝ᵥ B *ᵥ (‖v‖⁻¹ • v).ofLp =
      (‖v‖ ^ 2)⁻¹ * (v.ofLp ⬝ᵥ B *ᵥ v.ofLp) := by
    change (‖v‖⁻¹ • v.ofLp) ⬝ᵥ B *ᵥ (‖v‖⁻¹ • v.ofLp) = _; rw [smul_dotProduct_mulVec, inv_pow]
  rw [hu_sc, hv_sc, hα, hβ]
  field_simp [hR.ne', hu_pos.ne', hv_pos.ne']

private lemma add_mem_range_quadFormTriple_of_sum_one_ne_zero {n : Type*} [Fintype n]
    [DecidableEq n] (hn : 3 ≤ Fintype.card n) {μ₀ μ₁ μ₂ : ℝ} (hμ₀ : μ₀ ≠ 0)
    {B₀ B₁ B₂ : Matrix n n ℝ} (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm)
    (hsum : μ₀ • B₀ + μ₁ • B₁ + μ₂ • B₂ = 1) (u v : n → ℝ) :
    ∃ z : n → ℝ,
      z ⬝ᵥ B₀ *ᵥ z = u ⬝ᵥ B₀ *ᵥ u + v ⬝ᵥ B₀ *ᵥ v ∧
      z ⬝ᵥ B₁ *ᵥ z = u ⬝ᵥ B₁ *ᵥ u + v ⬝ᵥ B₁ *ᵥ v ∧
      z ⬝ᵥ B₂ *ᵥ z = u ⬝ᵥ B₂ *ᵥ u + v ⬝ᵥ B₂ *ᵥ v := by
  by_cases hu0 : u = 0
  · exact ⟨v, by simp [hu0], by simp [hu0], by simp [hu0]⟩
  by_cases hv0 : v = 0
  · exact ⟨u, by simp [hv0], by simp [hv0], by simp [hv0]⟩
  let uₑ : EuclideanSpace ℝ n := WithLp.toLp 2 u
  let vₑ : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have huₑ_ne : uₑ ≠ 0 := fun h ↦ hu0 (congrArg WithLp.ofLp h)
  have hvₑ_ne : vₑ ≠ 0 := fun h ↦ hv0 (congrArg WithLp.ofLp h)
  have hR_pos : 0 < ‖uₑ‖ ^ 2 + ‖vₑ‖ ^ 2 := by positivity
  let Rsq : ℝ := ‖uₑ‖ ^ 2 + ‖vₑ‖ ^ 2
  let u' : EuclideanSpace ℝ n := ‖uₑ‖⁻¹ • uₑ
  let v' : EuclideanSpace ℝ n := ‖vₑ‖⁻¹ • vₑ
  have hu'_mem : u' ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm huₑ_ne)
  have hv'_mem : v' ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hvₑ_ne)
  let α : ℝ := ‖uₑ‖ ^ 2 / Rsq
  let β : ℝ := ‖vₑ‖ ^ 2 / Rsq
  have hαβ : α + β = 1 := by dsimp [α, β, Rsq]; field_simp [hR_pos.ne']
  obtain ⟨w', hw'_mem, hw'_pair⟩ := convex_image_sphere_quadFormPair hn hB₁ hB₂
    ⟨u', hu'_mem, rfl⟩ ⟨v', hv'_mem, rfl⟩ (by positivity) (by positivity) hαβ
  let z : n → ℝ := Real.sqrt Rsq • w'.ofLp
  have hz_dot : z ⬝ᵥ z = u ⬝ᵥ u + v ⬝ᵥ v := by
    have hsq : z ⬝ᵥ z = Rsq * (w'.ofLp ⬝ᵥ w'.ofLp) := by
      dsimp [z]; conv_lhs => rhs; rw [← one_mulVec (Real.sqrt Rsq • w'.ofLp)]
      rw [sqrt_smul_dotProduct_mulVec (1 : Matrix n n ℝ) hR_pos.le, one_mulVec]
    rw [hsq, mem_sphere_zero_one_iff_dotProduct.mp hw'_mem, mul_one,
      ← euclideanSpace_norm_sq_eq_dotProduct uₑ, ← euclideanSpace_norm_sq_eq_dotProduct vₑ]
  have hw₁ := congrArg Prod.fst hw'_pair
  have hw₂ := congrArg Prod.snd hw'_pair
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hw₁ hw₂
  have hz₁ := sphere_combo_quad_scale B₁ hR_pos huₑ_ne hvₑ_ne hw₁ rfl rfl
  have hz₂ := sphere_combo_quad_scale B₂ hR_pos huₑ_ne hvₑ_ne hw₂ rfl rfl
  have hrel : ∀ x : n → ℝ,
      μ₀ * (x ⬝ᵥ B₀ *ᵥ x) + μ₁ * (x ⬝ᵥ B₁ *ᵥ x) + μ₂ * (x ⬝ᵥ B₂ *ᵥ x) = x ⬝ᵥ x := fun x ↦ by
    have hmat := congrArg (fun M : Matrix n n ℝ ↦ x ⬝ᵥ M *ᵥ x) hsum
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at hmat
    rw [one_mulVec] at hmat; exact hmat
  have hz₀ : z ⬝ᵥ B₀ *ᵥ z = u ⬝ᵥ B₀ *ᵥ u + v ⬝ᵥ B₀ *ᵥ v := by
    have h1 := hrel z; have h2 := hrel u; have h3 := hrel v
    have hmul : μ₀ * (z ⬝ᵥ B₀ *ᵥ z) = μ₀ * (u ⬝ᵥ B₀ *ᵥ u + v ⬝ᵥ B₀ *ᵥ v) := by
      rw [hz_dot, hz₁, hz₂] at h1; linarith
    exact mul_left_cancel₀ hμ₀ hmul
  exact ⟨z, hz₀, hz₁, hz₂⟩

/-- **Sum-closure of the joint range of three real symmetric quadratic forms (Polyak, 1998)**:
when `3 ≤ Fintype.card n` and some real linear combination `μ₀ • A₀ + μ₁ • A₁ + μ₂ • A₂` is
positive definite, for any `x y : n → ℝ` there exists `z : n → ℝ` whose quadratic values under
`A₀`, `A₁`, `A₂` equal the coordinatewise sums of the values at `x` and `y`. -/
theorem add_mem_range_quadFormTriple {n : Type*} [Fintype n] (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : ∃ μ₀ μ₁ μ₂ : ℝ, (μ₀ • A₀ + μ₁ • A₁ + μ₂ • A₂).PosDef) (x y : n → ℝ) :
    ∃ z : n → ℝ,
      z ⬝ᵥ A₀ *ᵥ z = x ⬝ᵥ A₀ *ᵥ x + y ⬝ᵥ A₀ *ᵥ y ∧
      z ⬝ᵥ A₁ *ᵥ z = x ⬝ᵥ A₁ *ᵥ x + y ⬝ᵥ A₁ *ᵥ y ∧
      z ⬝ᵥ A₂ *ᵥ z = x ⬝ᵥ A₂ *ᵥ x + y ⬝ᵥ A₂ *ᵥ y := by
  classical
  obtain ⟨μ₀, μ₁, μ₂, hS⟩ := hPD
  obtain ⟨P, _, hP, hPSP, _⟩ := hS.exists_simultaneous_congruence_diag hA₀
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  let B₀ := Pᵀ * A₀ * P
  let B₁ := Pᵀ * A₁ * P
  let B₂ := Pᵀ * A₂ * P
  have hsumB : μ₀ • B₀ + μ₁ • B₁ + μ₂ • B₂ = 1 := by
    calc μ₀ • B₀ + μ₁ • B₁ + μ₂ • B₂
        = Pᵀ * (μ₀ • A₀ + μ₁ • A₁ + μ₂ • A₂) * P := by
            simp only [B₀, B₁, B₂, Matrix.mul_add, Matrix.add_mul,
              Matrix.mul_smul, Matrix.smul_mul]
      _ = 1 := hPSP
  have hne : μ₀ ≠ 0 ∨ μ₁ ≠ 0 ∨ μ₂ ≠ 0 := by
    by_contra! h0
    have h01_eq : (0 : Matrix n n ℝ) = 1 := by simpa [h0.1, h0.2.1, h0.2.2] using hsumB
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card n)
    have hdiag := congrArg (fun M : Matrix n n ℝ ↦ M i i) h01_eq
    simp at hdiag
  let u := P⁻¹ *ᵥ x
  let v := P⁻¹ *ᵥ y
  have hPu : P *ᵥ u = x := by dsimp [u]; rw [mulVec_mulVec, mul_nonsing_inv P hP_det, one_mulVec]
  have hPv : P *ᵥ v = y := by dsimp [v]; rw [mulVec_mulVec, mul_nonsing_inv P hP_det, one_mulVec]
  have hB₀ := isSymm_transpose_mul_mul hA₀ P
  have hB₁ := isSymm_transpose_mul_mul hA₁ P
  have hB₂ := isSymm_transpose_mul_mul hA₂ P
  have hB_ex : ∃ w : n → ℝ,
      w ⬝ᵥ B₀ *ᵥ w = u ⬝ᵥ B₀ *ᵥ u + v ⬝ᵥ B₀ *ᵥ v ∧
      w ⬝ᵥ B₁ *ᵥ w = u ⬝ᵥ B₁ *ᵥ u + v ⬝ᵥ B₁ *ᵥ v ∧
      w ⬝ᵥ B₂ *ᵥ w = u ⬝ᵥ B₂ *ᵥ u + v ⬝ᵥ B₂ *ᵥ v := by
    rcases hne with hμ₀ | hμ₁ | hμ₂
    · exact add_mem_range_quadFormTriple_of_sum_one_ne_zero hn hμ₀ hB₁ hB₂ hsumB u v
    · have hsum' : μ₁ • B₁ + μ₀ • B₀ + μ₂ • B₂ = 1 := by rw [← hsumB]; abel
      obtain ⟨w, h1, h0, h2⟩ :=
        add_mem_range_quadFormTriple_of_sum_one_ne_zero hn hμ₁ hB₀ hB₂ hsum' u v
      exact ⟨w, h0, h1, h2⟩
    · have hsum' : μ₂ • B₂ + μ₀ • B₀ + μ₁ • B₁ = 1 := by rw [← hsumB]; abel
      obtain ⟨w, h2, h0, h1⟩ :=
        add_mem_range_quadFormTriple_of_sum_one_ne_zero hn hμ₂ hB₀ hB₁ hsum' u v
      exact ⟨w, h0, h1, h2⟩
  obtain ⟨w, hw0, hw1, hw2⟩ := hB_ex
  exact ⟨P *ᵥ w, by simpa only [B₀, ← dotProduct_congr_mul, hPu, hPv] using hw0,
    by simpa only [B₁, ← dotProduct_congr_mul, hPu, hPv] using hw1,
    by simpa only [B₂, ← dotProduct_congr_mul, hPu, hPv] using hw2⟩

/-- **Polyak's Joint Numerical Range Convexity (1998)**: for three real symmetric matrices
`A₀, A₁, A₂` in dimension `3 ≤ Fintype.card n` admitting a positive-definite linear combination
`μ₀ • A₀ + μ₁ • A₁ + μ₂ • A₂`, the joint range
`{(x ⬝ᵥ A₀ *ᵥ x, x ⬝ᵥ A₁ *ᵥ x, x ⬝ᵥ A₂ *ᵥ x) | x : n → ℝ}` is convex in `ℝ × ℝ × ℝ`. -/
theorem convex_range_quadFormTriple {n : Type*} [Fintype n] (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : ∃ μ₀ μ₁ μ₂ : ℝ, (μ₀ • A₀ + μ₁ • A₁ + μ₂ • A₂).PosDef) :
    Convex ℝ (Set.range fun x : n → ℝ ↦ (x ⬝ᵥ A₀ *ᵥ x, x ⬝ᵥ A₁ *ᵥ x, x ⬝ᵥ A₂ *ᵥ x)) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb _
  obtain ⟨z, hz0, hz1, hz2⟩ :=
    add_mem_range_quadFormTriple hn hA₀ hA₁ hA₂ hPD (Real.sqrt a • x) (Real.sqrt b • y)
  refine ⟨z, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [hz0, sqrt_smul_dotProduct_mulVec A₀ ha, sqrt_smul_dotProduct_mulVec A₀ hb]
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [hz1, sqrt_smul_dotProduct_mulVec A₁ ha, sqrt_smul_dotProduct_mulVec A₁ hb]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [hz2, sqrt_smul_dotProduct_mulVec A₂ ha, sqrt_smul_dotProduct_mulVec A₂ hb]

end PolyakConvexity

/-! ### Polyak's Global Optimality Conditions for Two-Constraint Homogeneous QCQPs -/

section PolyakQCQP

private lemma exists_cone_multiplier_of_slater {T : Set (ℝ × ℝ)}
    (hT_add : ∀ p ∈ T, ∀ q ∈ T, p + q ∈ T)
    (hT_smul : ∀ p ∈ T, ∀ r : ℝ, 0 ≤ r → r • p ∈ T)
    (hT_eq : ∀ p ∈ T, p.2 = 0 → 0 ≤ p.1)
    (hp₀ : ∃ p₀ ∈ T, p₀.2 < 0) (hp₁ : ∃ p₁ ∈ T, 0 < p₁.2) :
    ∃ β : ℝ, ∀ p ∈ T, 0 ≤ p.1 + β * p.2 := by
  obtain ⟨p₀, hp₀T, hp₀_neg⟩ := hp₀
  obtain ⟨p₁, hp₁T, hp₁_pos⟩ := hp₁
  let L : Set ℝ := {s : ℝ | ∃ p ∈ T, 0 < p.2 ∧ s = -(p.1 / p.2)}
  have hL_ne : L.Nonempty := ⟨-(p₁.1 / p₁.2), p₁, hp₁T, hp₁_pos, rfl⟩
  have hpair_le : ∀ p ∈ T, 0 < p.2 → ∀ q ∈ T, q.2 < 0 → -(p.1 / p.2) ≤ -(q.1 / q.2) := by
    intro p hpT hp_pos q hqT hq_neg
    let z : ℝ × ℝ := (-q.2) • p + p.2 • q
    have hz1 : 0 ≤ z.1 := hT_eq z
      (hT_add _ (hT_smul p hpT (-q.2) (by linarith)) _ (hT_smul q hqT p.2 hp_pos.le))
      (by simp [z]; ring)
    simp only [z, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hz1
    rw [← neg_div, ← div_neg, div_le_div_iff₀ hp_pos (by linarith : 0 < -q.2)]; linarith
  have hL_bdd : BddAbove L := ⟨-(p₀.1 / p₀.2), by
    rintro _ ⟨p, hpT, hp_pos, rfl⟩; exact hpair_le p hpT hp_pos p₀ hp₀T hp₀_neg⟩
  let β : ℝ := sSup L
  refine ⟨β, fun p hpT ↦ ?_⟩
  rcases lt_trichotomy p.2 0 with hp_neg | hp_zero | hp_pos
  · have hupper : β ≤ -(p.1 / p.2) := csSup_le hL_ne fun _ ⟨q, hqT, hq_pos, hq⟩ ↦
      hq ▸ hpair_le q hqT hq_pos p hpT hp_neg
    have hmul := mul_le_mul_of_nonneg_left hupper (by linarith : 0 ≤ -p.2)
    have hcancel : (-p.2) * (-(p.1 / p.2)) = p.1 := by field_simp [hp_neg.ne]
    linarith
  · rw [hp_zero, mul_zero, add_zero]; exact hT_eq p hpT hp_zero
  · have hmul := mul_le_mul_of_nonneg_left (le_csSup hL_bdd ⟨p, hpT, hp_pos, rfl⟩) hp_pos.le
    have hcancel : p.2 * (-(p.1 / p.2)) = -p.1 := by field_simp [hp_pos.ne']
    linarith

private lemma quadFormTriple_cone_props {n : Type*} [Fintype n] (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : ∃ μ₀ μ₁ μ₂ : ℝ, (μ₀ • A₀ + μ₁ • A₁ + μ₂ • A₂).PosDef) (vStar : ℝ) :
    let T : Set (ℝ × ℝ) := {p | ∃ x : n → ℝ,
      p = (x ⬝ᵥ A₀ *ᵥ x - vStar * (x ⬝ᵥ A₁ *ᵥ x), x ⬝ᵥ A₂ *ᵥ x - x ⬝ᵥ A₁ *ᵥ x)}
    (∀ p ∈ T, ∀ q ∈ T, p + q ∈ T) ∧ (∀ p ∈ T, ∀ r : ℝ, 0 ≤ r → r • p ∈ T) := by
  intro T
  refine ⟨fun _ ⟨x, hx⟩ _ ⟨y, hy⟩ ↦ ?_, fun _ ⟨x, hx⟩ r hr ↦ ?_⟩
  · subst hx; subst hy
    obtain ⟨z, hz0, hz1, hz2⟩ := add_mem_range_quadFormTriple hn hA₀ hA₁ hA₂ hPD x y
    exact ⟨z, Prod.ext (by simp only [Prod.fst_add, hz0, hz1]; ring)
      (by simp only [Prod.snd_add, hz1, hz2]; ring)⟩
  · subst hx
    exact ⟨Real.sqrt r • x, Prod.ext
      (by simp only [Prod.smul_fst, smul_eq_mul, sqrt_smul_dotProduct_mulVec _ hr]; ring)
      (by simp only [Prod.smul_snd, smul_eq_mul, sqrt_smul_dotProduct_mulVec _ hr]; ring)⟩

private lemma exists_normalized_combo_lt_of_cone_neg {n : Type*} [Fintype n]
    (hn : 3 ≤ Fintype.card n) {A₀ A₁ A₂ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : ∃ μ₀ μ₁ μ₂ : ℝ, (μ₀ • A₀ + μ₁ • A₁ + μ₂ • A₂).PosDef)
    {xStar x : n → ℝ} (hxStar₁ : xStar ⬝ᵥ A₁ *ᵥ xStar = 1)
    (hlt : x ⬝ᵥ A₀ *ᵥ x - (xStar ⬝ᵥ A₀ *ᵥ xStar) * (x ⬝ᵥ A₁ *ᵥ x) < 0) :
    ∃ y : n → ℝ, y ⬝ᵥ A₁ *ᵥ y = 1 ∧ y ⬝ᵥ A₀ *ᵥ y < xStar ⬝ᵥ A₀ *ᵥ xStar ∧
      ∃ t r : ℝ, 0 < t ∧ 0 < r ∧
        y ⬝ᵥ A₂ *ᵥ y = t⁻¹ * (r * (xStar ⬝ᵥ A₂ *ᵥ xStar) + x ⬝ᵥ A₂ *ᵥ x) ∧
        t = r + x ⬝ᵥ A₁ *ᵥ x := by
  let r : ℝ := max 0 (-(x ⬝ᵥ A₁ *ᵥ x)) + 1
  have hr_pos : 0 < r := by positivity
  have hr_ge : 1 ≤ r + x ⬝ᵥ A₁ *ᵥ x := by linarith [le_max_right 0 (-(x ⬝ᵥ A₁ *ᵥ x))]
  obtain ⟨z, hz0, hz1, hz2⟩ :=
    add_mem_range_quadFormTriple hn hA₀ hA₁ hA₂ hPD (Real.sqrt r • xStar) x
  rw [sqrt_smul_dotProduct_mulVec A₀ hr_pos.le] at hz0
  rw [sqrt_smul_dotProduct_mulVec A₁ hr_pos.le, hxStar₁, mul_one] at hz1
  rw [sqrt_smul_dotProduct_mulVec A₂ hr_pos.le] at hz2
  let t : ℝ := z ⬝ᵥ A₁ *ᵥ z
  have ht_pos : 0 < t := by dsimp [t]; linarith
  let y : n → ℝ := (Real.sqrt t)⁻¹ • z
  refine ⟨y, ?_, ?_, t, r, ht_pos, hr_pos, ?_, hz1⟩
  · dsimp [y]; rw [inv_sqrt_smul_dotProduct_mulVec A₁ ht_pos]; exact inv_mul_cancel₀ ht_pos.ne'
  · dsimp [y]
    rw [inv_sqrt_smul_dotProduct_mulVec A₀ ht_pos, ← div_eq_inv_mul, div_lt_iff₀ ht_pos]
    dsimp [t]; rw [hz0, hz1]
    have hmul : (xStar ⬝ᵥ A₀ *ᵥ xStar) * (r + x ⬝ᵥ A₁ *ᵥ x) =
        r * (xStar ⬝ᵥ A₀ *ᵥ xStar) + (xStar ⬝ᵥ A₀ *ᵥ xStar) * (x ⬝ᵥ A₁ *ᵥ x) := by ring
    linarith
  · dsimp [y]; rw [inv_sqrt_smul_dotProduct_mulVec A₂ ht_pos, hz2]

private lemma dotProduct_pencil_eval {n : Type*} [Fintype n]
    (A₀ A₁ A₂ : Matrix n n ℝ) (α β : ℝ) (x : n → ℝ) :
    x ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ x =
      x ⬝ᵥ A₀ *ᵥ x + α * (x ⬝ᵥ A₁ *ᵥ x) + β * (x ⬝ᵥ A₂ *ᵥ x) := by
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

private lemma exists_kkt_of_cone_slope {n : Type*} [Fintype n]
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    {xStar : n → ℝ} (hxStar₁ : xStar ⬝ᵥ A₁ *ᵥ xStar = 1) (β : ℝ)
    (hβ_cone : ∀ x : n → ℝ,
      0 ≤ (x ⬝ᵥ A₀ *ᵥ x - (xStar ⬝ᵥ A₀ *ᵥ xStar) * (x ⬝ᵥ A₁ *ᵥ x)) +
        β * (x ⬝ᵥ A₂ *ᵥ x - x ⬝ᵥ A₁ *ᵥ x))
    (hcomp : β * (xStar ⬝ᵥ A₂ *ᵥ xStar - 1) = 0) :
    ∃ α : ℝ, (A₀ + α • A₁ + β • A₂) *ᵥ xStar = 0 ∧ (A₀ + α • A₁ + β • A₂).PosSemidef := by
  let α : ℝ := -(xStar ⬝ᵥ A₀ *ᵥ xStar + β)
  let G : Matrix n n ℝ := A₀ + α • A₁ + β • A₂
  have hG_quad : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ G *ᵥ x := fun x ↦ by
    have hp := hβ_cone x; rw [dotProduct_pencil_eval]; dsimp [α] at hp ⊢; linarith
  have hG_psd : G.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr ((hA₀.add (hA₁.smul α)).add (hA₂.smul β)))
    (fun x ↦ by simpa only [star_trivial] using hG_quad x)
  have hxStar_G0 : G *ᵥ xStar = 0 := by
    refine (hG_psd.dotProduct_mulVec_zero_iff (x := xStar)).mp ?_
    simp only [star_trivial]; rw [dotProduct_pencil_eval, hxStar₁]
    have heval : xStar ⬝ᵥ A₀ *ᵥ xStar + α * 1 + β * (xStar ⬝ᵥ A₂ *ᵥ xStar) =
        β * (xStar ⬝ᵥ A₂ *ᵥ xStar - 1) := by dsimp [α]; ring
    rw [heval, hcomp]
  exact ⟨α, hxStar_G0, hG_psd⟩

/-- **Polyak's Global Optimality Conditions for Two-Constraint Homogeneous QCQP (1998,
inequality-equality version)**: in dimension `3 ≤ Fintype.card n`, given symmetric `A₀, A₁, A₂`
admitting a positive-definite linear combination and a Slater point `x₀` (`x₀ᵀ A₁ x₀ = 1` and
`x₀ᵀ A₂ x₀ < 1`), a feasible vector `xStar` (`xStarᵀ A₁ xStar = 1`, `xStarᵀ A₂ xStar ≤ 1`) is a
global minimizer of `xᵀ A₀ x` subject to `xᵀ A₁ x = 1` and `xᵀ A₂ x ≤ 1` if and only if there exist
multipliers `α, β : ℝ` with `0 ≤ β`, `β * (xStarᵀ A₂ xStar - 1) = 0`,
`(A₀ + α • A₁ + β • A₂) *ᵥ xStar = 0`, and `(A₀ + α • A₁ + β • A₂).PosSemidef`. -/
theorem isGlobalMin_homogQCQP_ineq_iff {n : Type*} [Fintype n] (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : ∃ μ₀ μ₁ μ₂ : ℝ, (μ₀ • A₀ + μ₁ • A₁ + μ₂ • A₂).PosDef)
    (hSlater : ∃ x₀ : n → ℝ, x₀ ⬝ᵥ A₁ *ᵥ x₀ = 1 ∧ x₀ ⬝ᵥ A₂ *ᵥ x₀ < 1) (xStar : n → ℝ) :
    (xStar ⬝ᵥ A₁ *ᵥ xStar = 1 ∧ xStar ⬝ᵥ A₂ *ᵥ xStar ≤ 1 ∧
      ∀ x : n → ℝ, x ⬝ᵥ A₁ *ᵥ x = 1 → x ⬝ᵥ A₂ *ᵥ x ≤ 1 →
        xStar ⬝ᵥ A₀ *ᵥ xStar ≤ x ⬝ᵥ A₀ *ᵥ x) ↔
    xStar ⬝ᵥ A₁ *ᵥ xStar = 1 ∧ xStar ⬝ᵥ A₂ *ᵥ xStar ≤ 1 ∧
      ∃ α β : ℝ, 0 ≤ β ∧ β * (xStar ⬝ᵥ A₂ *ᵥ xStar - 1) = 0 ∧
        (A₀ + α • A₁ + β • A₂) *ᵥ xStar = 0 ∧ (A₀ + α • A₁ + β • A₂).PosSemidef := by
  constructor
  · rintro ⟨hxStar₁, hxStar₂, hmin⟩
    refine ⟨hxStar₁, hxStar₂, ?_⟩
    let vStar : ℝ := xStar ⬝ᵥ A₀ *ᵥ xStar
    let T : Set (ℝ × ℝ) := {p | ∃ x : n → ℝ,
      p = (x ⬝ᵥ A₀ *ᵥ x - vStar * (x ⬝ᵥ A₁ *ᵥ x), x ⬝ᵥ A₂ *ᵥ x - x ⬝ᵥ A₁ *ᵥ x)}
    obtain ⟨hT_add, hT_smul⟩ := quadFormTriple_cone_props hn hA₀ hA₁ hA₂ hPD vStar
    have hT_nonpos : ∀ p ∈ T, p.2 ≤ 0 → 0 ≤ p.1 := by
      rintro _ ⟨x, rfl⟩ hp2; by_contra! hp1
      obtain ⟨y, hy₁, hy₀, t, r, ht_pos, hr_pos, hy₂_eq, ht_eq⟩ :=
        exists_normalized_combo_lt_of_cone_neg hn hA₀ hA₁ hA₂ hPD hxStar₁ hp1
      have hy₂ : y ⬝ᵥ A₂ *ᵥ y ≤ 1 := by
        rw [hy₂_eq, ← div_eq_inv_mul, div_le_one ht_pos]
        have := mul_le_mul_of_nonneg_left hxStar₂ hr_pos.le
        dsimp at hp2; linarith
      linarith [hmin y hy₁ hy₂]
    have hβ_ex : ∃ β : ℝ, 0 ≤ β ∧ ∀ p ∈ T, 0 ≤ p.1 + β * p.2 := by
      by_cases hex : ∃ p₁ ∈ T, 0 < p₁.2
      · obtain ⟨x₀, hx₀₁, hx₀₂⟩ := hSlater
        obtain ⟨β₀, hβ₀⟩ := exists_cone_multiplier_of_slater hT_add hT_smul
          (fun p hp hp0 ↦ hT_nonpos p hp hp0.le)
          ⟨_, ⟨x₀, rfl⟩, by dsimp; linarith⟩ hex
        refine ⟨max 0 β₀, le_max_left 0 β₀, fun p hpT ↦ ?_⟩
        rcases le_or_gt p.2 0 with hp_le | hp_gt
        · rcases max_cases (0 : ℝ) β₀ with ⟨hmax, _⟩ | ⟨hmax, _⟩
          · rw [hmax, zero_mul, add_zero]; exact hT_nonpos p hpT hp_le
          · rw [hmax]; exact hβ₀ p hpT
        · have hle : β₀ ≤ max 0 β₀ := le_max_right 0 β₀; nlinarith [hβ₀ p hpT]
      · push Not at hex
        exact ⟨0, le_rfl, fun p hpT ↦ by
          rw [zero_mul, add_zero]; exact hT_nonpos p hpT (hex p hpT)⟩
    obtain ⟨β, hβ_nonneg, hβ_cone⟩ := hβ_ex
    have hcomp_ge : 0 ≤ β * (xStar ⬝ᵥ A₂ *ᵥ xStar - 1) := by
      have hp := hβ_cone _ ⟨xStar, rfl⟩; dsimp [vStar] at hp; rw [hxStar₁] at hp; linarith
    have hcomp : β * (xStar ⬝ᵥ A₂ *ᵥ xStar - 1) = 0 :=
      le_antisymm (mul_nonpos_of_nonneg_of_nonpos hβ_nonneg (by linarith)) hcomp_ge
    obtain ⟨α, hG0, hG_psd⟩ :=
      exists_kkt_of_cone_slope hA₀ hA₁ hA₂ hxStar₁ β (fun x ↦ hβ_cone _ ⟨x, rfl⟩) hcomp
    exact ⟨α, β, hβ_nonneg, hcomp, hG0, hG_psd⟩
  · rintro ⟨hxStar₁, hxStar₂, α, β, hβ, hcomp, hxStar_G0, hG_psd⟩
    refine ⟨hxStar₁, hxStar₂, fun x hx₁ hx₂ ↦ ?_⟩
    have hxStar_eval : xStar ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ xStar = 0 := by
      rw [hxStar_G0, dotProduct_zero]
    rw [dotProduct_pencil_eval, hxStar₁] at hxStar_eval
    have hx_nonneg : 0 ≤ x ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ x := by
      simpa only [star_trivial] using hG_psd.dotProduct_mulVec_nonneg x
    rw [dotProduct_pencil_eval, hx₁] at hx_nonneg
    have := mul_le_mul_of_nonneg_left hx₂ hβ
    linarith

/-- Corollary of `Matrix.isGlobalMin_homogQCQP_ineq_iff` when a positive-definite linear
combination exists from the two constraint matrices `A₁, A₂` alone (`μ₀ = 0`). -/
theorem isGlobalMin_homogQCQP_ineq_iff_of_pencil_posDef {n : Type*} [Fintype n]
    (hn : 3 ≤ Fintype.card n) {A₀ A₁ A₂ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : ∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • A₂).PosDef)
    (hSlater : ∃ x₀ : n → ℝ, x₀ ⬝ᵥ A₁ *ᵥ x₀ = 1 ∧ x₀ ⬝ᵥ A₂ *ᵥ x₀ < 1) (xStar : n → ℝ) :
    (xStar ⬝ᵥ A₁ *ᵥ xStar = 1 ∧ xStar ⬝ᵥ A₂ *ᵥ xStar ≤ 1 ∧
      ∀ x : n → ℝ, x ⬝ᵥ A₁ *ᵥ x = 1 → x ⬝ᵥ A₂ *ᵥ x ≤ 1 →
        xStar ⬝ᵥ A₀ *ᵥ xStar ≤ x ⬝ᵥ A₀ *ᵥ x) ↔
    xStar ⬝ᵥ A₁ *ᵥ xStar = 1 ∧ xStar ⬝ᵥ A₂ *ᵥ xStar ≤ 1 ∧
      ∃ α β : ℝ, 0 ≤ β ∧ β * (xStar ⬝ᵥ A₂ *ᵥ xStar - 1) = 0 ∧
        (A₀ + α • A₁ + β • A₂) *ᵥ xStar = 0 ∧ (A₀ + α • A₁ + β • A₂).PosSemidef :=
  let ⟨μ₁, μ₂, h⟩ := hPD
  isGlobalMin_homogQCQP_ineq_iff hn hA₀ hA₁ hA₂
    ⟨0, μ₁, μ₂, by simpa only [zero_smul, zero_add] using h⟩ hSlater xStar

/-- **Polyak's Global Optimality Conditions for Two-Constraint Homogeneous QCQP (1998,
two-equality version)**: in dimension `3 ≤ Fintype.card n`, given symmetric `A₀, A₁, A₂`
admitting a positive-definite linear combination and two feasibility points `x₀, x₁` with
`x₀ᵀ A₁ x₀ = 1`, `x₀ᵀ A₂ x₀ < 1` and `x₁ᵀ A₁ x₁ = 1`, `1 < x₁ᵀ A₂ x₁`, a feasible vector `xStar`
(`xStarᵀ A₁ xStar = 1`, `xStarᵀ A₂ xStar = 1`) is a global minimizer of `xᵀ A₀ x` subject to
`xᵀ A₁ x = 1` and `xᵀ A₂ x = 1` if and only if there exist multipliers `α, β : ℝ` such that
`(A₀ + α • A₁ + β • A₂) *ᵥ xStar = 0` and `(A₀ + α • A₁ + β • A₂).PosSemidef`. -/
theorem isGlobalMin_homogQCQP_eq_iff {n : Type*} [Fintype n] (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : ∃ μ₀ μ₁ μ₂ : ℝ, (μ₀ • A₀ + μ₁ • A₁ + μ₂ • A₂).PosDef)
    (hSlater₁ : ∃ x₀ : n → ℝ, x₀ ⬝ᵥ A₁ *ᵥ x₀ = 1 ∧ x₀ ⬝ᵥ A₂ *ᵥ x₀ < 1)
    (hSlater₂ : ∃ x₁ : n → ℝ, x₁ ⬝ᵥ A₁ *ᵥ x₁ = 1 ∧ 1 < x₁ ⬝ᵥ A₂ *ᵥ x₁) (xStar : n → ℝ) :
    (xStar ⬝ᵥ A₁ *ᵥ xStar = 1 ∧ xStar ⬝ᵥ A₂ *ᵥ xStar = 1 ∧
      ∀ x : n → ℝ, x ⬝ᵥ A₁ *ᵥ x = 1 → x ⬝ᵥ A₂ *ᵥ x = 1 →
        xStar ⬝ᵥ A₀ *ᵥ xStar ≤ x ⬝ᵥ A₀ *ᵥ x) ↔
    xStar ⬝ᵥ A₁ *ᵥ xStar = 1 ∧ xStar ⬝ᵥ A₂ *ᵥ xStar = 1 ∧
      ∃ α β : ℝ, (A₀ + α • A₁ + β • A₂) *ᵥ xStar = 0 ∧
        (A₀ + α • A₁ + β • A₂).PosSemidef := by
  constructor
  · rintro ⟨hxStar₁, hxStar₂, hmin⟩
    refine ⟨hxStar₁, hxStar₂, ?_⟩
    let vStar : ℝ := xStar ⬝ᵥ A₀ *ᵥ xStar
    let T : Set (ℝ × ℝ) := {p | ∃ x : n → ℝ,
      p = (x ⬝ᵥ A₀ *ᵥ x - vStar * (x ⬝ᵥ A₁ *ᵥ x), x ⬝ᵥ A₂ *ᵥ x - x ⬝ᵥ A₁ *ᵥ x)}
    obtain ⟨hT_add, hT_smul⟩ := quadFormTriple_cone_props hn hA₀ hA₁ hA₂ hPD vStar
    have hT_eq : ∀ p ∈ T, p.2 = 0 → 0 ≤ p.1 := by
      rintro _ ⟨x, rfl⟩ hp2; by_contra! hp1
      obtain ⟨y, hy₁, hy₀, t, r, ht_pos, _, hy₂_eq, ht_eq⟩ :=
        exists_normalized_combo_lt_of_cone_neg hn hA₀ hA₁ hA₂ hPD hxStar₁ hp1
      have hy₂ : y ⬝ᵥ A₂ *ᵥ y = 1 := by
        have hAx : x ⬝ᵥ A₂ *ᵥ x = x ⬝ᵥ A₁ *ᵥ x := by dsimp at hp2; linarith
        rw [hy₂_eq, hxStar₂, mul_one, hAx, ← ht_eq, inv_mul_cancel₀ ht_pos.ne']
      linarith [hmin y hy₁ hy₂]
    obtain ⟨x₀, hx₀₁, hx₀₂⟩ := hSlater₁
    obtain ⟨x₁, hx₁₁, hx₁₂⟩ := hSlater₂
    obtain ⟨β, hβ_cone⟩ := exists_cone_multiplier_of_slater hT_add hT_smul hT_eq
      ⟨_, ⟨x₀, rfl⟩, by dsimp; linarith⟩ ⟨_, ⟨x₁, rfl⟩, by dsimp; linarith⟩
    obtain ⟨α, hG0, hG_psd⟩ := exists_kkt_of_cone_slope hA₀ hA₁ hA₂ hxStar₁ β
      (fun x ↦ hβ_cone _ ⟨x, rfl⟩) (by rw [hxStar₂, sub_self, mul_zero])
    exact ⟨α, β, hG0, hG_psd⟩
  · rintro ⟨hxStar₁, hxStar₂, α, β, hxStar_G0, hG_psd⟩
    refine ⟨hxStar₁, hxStar₂, fun x hx₁ hx₂ ↦ ?_⟩
    have hxStar_eval : xStar ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ xStar = 0 := by
      rw [hxStar_G0, dotProduct_zero]
    rw [dotProduct_pencil_eval, hxStar₁, hxStar₂] at hxStar_eval
    have hx_nonneg : 0 ≤ x ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ x := by
      simpa only [star_trivial] using hG_psd.dotProduct_mulVec_nonneg x
    rw [dotProduct_pencil_eval, hx₁, hx₂] at hx_nonneg
    linarith

end PolyakQCQP

/-! ### Sharpness Counterexample on `Fin 2` and Concrete `Fin 3` Witnesses -/

section Witnesses

/-- Sharpness of `3 ≤ Fintype.card n` in Brickman's theorem: on `Fin 2`, for
`A = diagonal ![1, -1]` and `B = Matrix.of fun i j ↦ if i = j then 0 else 1`, the unit-sphere
joint image contains `(1, 0)` and `(-1, 0)` (at `!₂[1, 0]` and `!₂[0, 1]`), yet misses their
midpoint `(0, 0)` because `(x₀² - x₁²)² + (2 x₀ x₁)² = (x₀² + x₁²)² = 1` on `S¹`. -/
theorem not_convex_image_sphere_quadFormPair_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    A.IsSymm ∧ B.IsSymm ∧
      ¬ Convex ℝ ((fun x : EuclideanSpace ℝ (Fin 2) ↦
        (x.ofLp ⬝ᵥ A *ᵥ x.ofLp, x.ofLp ⬝ᵥ B *ᵥ x.ofLp)) '' Metric.sphere 0 1) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hA : A.IsSymm := isSymm_diagonal _
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hquadA : ∀ x : Fin 2 → ℝ, x ⬝ᵥ A *ᵥ x = x 0 ^ 2 - x 1 ^ 2 := fun x ↦ by
    simp [A, dotProduct, mulVec_diagonal, Fin.sum_univ_two]; ring
  have hquadB : ∀ x : Fin 2 → ℝ, x ⬝ᵥ B *ᵥ x = 2 * x 0 * x 1 := fun x ↦ by
    simp [B, dotProduct, mulVec, Fin.sum_univ_two]; ring
  refine ⟨hA, hB, fun hconv ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    mem_sphere_zero_one_iff_dotProduct.mpr (by simp [u, dotProduct, Fin.sum_univ_two])
  have hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    mem_sphere_zero_one_iff_dotProduct.mpr (by simp [v, dotProduct, Fin.sum_univ_two])
  obtain ⟨z, hz, hz_eq⟩ := hconv ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hz_dot : z 0 ^ 2 + z 1 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two, sq] using mem_sphere_zero_one_iff_dotProduct.mp hz
  have h1 : z.ofLp ⬝ᵥ A *ᵥ z.ofLp =
      (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ A *ᵥ u.ofLp) + (1 / 2 : ℝ) * (v.ofLp ⬝ᵥ A *ᵥ v.ofLp) :=
    congrArg Prod.fst hz_eq
  have h2 : z.ofLp ⬝ᵥ B *ᵥ z.ofLp =
      (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ B *ᵥ u.ofLp) + (1 / 2 : ℝ) * (v.ofLp ⬝ᵥ B *ᵥ v.ofLp) :=
    congrArg Prod.snd hz_eq
  rw [hquadA, hquadA, hquadA] at h1; rw [hquadB, hquadB, hquadB] at h2
  simp only [u, v, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  have hsq : (z 0 ^ 2 - z 1 ^ 2) ^ 2 + (2 * z 0 * z 1) ^ 2 = (z 0 ^ 2 + z 1 ^ 2) ^ 2 := by ring
  rw [h1, h2, hz_dot] at hsq; norm_num at hsq

/-- Positive `Fin 3` witness for `Matrix.convex_image_sphere_quadFormPair`: extending the
planar counterexample matrices to `Fin 3` via `A = diagonal ![1, -1, 2]` and
`B = Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0`, the unit-sphere
joint image is convex and therefore contains `(0, 0)` as the midpoint of `(1, 0)` and `(-1, 0)`. -/
theorem convex_image_sphere_quadFormPair_fin_three_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, -1, 2]
    let B : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
    A.IsSymm ∧ B.IsSymm ∧
      ((0 : ℝ), (0 : ℝ)) ∈
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x.ofLp ⬝ᵥ A *ᵥ x.ofLp, x.ofLp ⬝ᵥ B *ᵥ x.ofLp)) ''
          Metric.sphere 0 1 := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, -1, 2]
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
  have hA : A.IsSymm := isSymm_diagonal _
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  let u : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  let v : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
  have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    mem_sphere_zero_one_iff_dotProduct.mpr (by simp [u, dotProduct, Fin.sum_univ_three])
  have hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    mem_sphere_zero_one_iff_dotProduct.mpr (by simp [v, dotProduct, Fin.sum_univ_three])
  have hmid : ((1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((-1 : ℝ), (0 : ℝ))) =
      ((0 : ℝ), (0 : ℝ)) := by ext <;> norm_num
  refine ⟨hA, hB, ?_⟩; rw [← hmid]
  exact convex_image_sphere_quadFormPair (n := Fin 3) (by simp) hA hB
    ⟨u, hu, by ext <;> simp [A, B, u, dotProduct, mulVec, Fin.sum_univ_three]⟩
    ⟨v, hv, by ext <;> simp [A, B, v, dotProduct, mulVec, Fin.sum_univ_three]⟩
    (by norm_num) (by norm_num) (by norm_num)

/-- Nontrivial `Fin 3` witness for `Matrix.isGlobalMin_homogQCQP_ineq_iff`: with
`A₀ = diagonal ![-2, 2, -6]`, `A₁ = diagonal ![1, 1, 2]`, `A₂ = diagonal ![1, -1, 4]`,
the Slater point `![0, 1, 0]` is strictly feasible, and `xStar = ![1, 0, 0]` is a global minimizer
which admits KKT multipliers `(α, β)` with `A₀ + α • A₁ + β • A₂` positive semidefinite. -/
theorem isGlobalMin_homogQCQP_ineq_fin_three_witness :
    let A₀ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![-2, 2, -6]
    let A₁ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, 2]
    let A₂ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, -1, 4]
    let xStar : Fin 3 → ℝ := ![1, 0, 0]
    (xStar ⬝ᵥ A₁ *ᵥ xStar = 1 ∧ xStar ⬝ᵥ A₂ *ᵥ xStar ≤ 1 ∧
      ∀ x : Fin 3 → ℝ, x ⬝ᵥ A₁ *ᵥ x = 1 → x ⬝ᵥ A₂ *ᵥ x ≤ 1 →
        xStar ⬝ᵥ A₀ *ᵥ xStar ≤ x ⬝ᵥ A₀ *ᵥ x) ∧
    (∃ α β : ℝ, 0 ≤ β ∧ β * (xStar ⬝ᵥ A₂ *ᵥ xStar - 1) = 0 ∧
      (A₀ + α • A₁ + β • A₂) *ᵥ xStar = 0 ∧ (A₀ + α • A₁ + β • A₂).PosSemidef) := by
  dsimp only
  let A₀ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![-2, 2, -6]
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, 2]
  let A₂ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, -1, 4]
  let xStar : Fin 3 → ℝ := ![1, 0, 0]
  have hPD : ∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • A₂).PosDef := ⟨1, 0, by
    rw [one_smul, zero_smul, add_zero, posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num⟩
  have hSlater : ∃ x₀ : Fin 3 → ℝ, x₀ ⬝ᵥ A₁ *ᵥ x₀ = 1 ∧ x₀ ⬝ᵥ A₂ *ᵥ x₀ < 1 :=
    ⟨![0, 1, 0], by simp [A₁, dotProduct, mulVec_diagonal, Fin.sum_univ_three],
      by simp [A₂, dotProduct, mulVec_diagonal, Fin.sum_univ_three]⟩
  have hmin : xStar ⬝ᵥ A₁ *ᵥ xStar = 1 ∧ xStar ⬝ᵥ A₂ *ᵥ xStar ≤ 1 ∧
      ∀ x : Fin 3 → ℝ, x ⬝ᵥ A₁ *ᵥ x = 1 → x ⬝ᵥ A₂ *ᵥ x ≤ 1 →
        xStar ⬝ᵥ A₀ *ᵥ xStar ≤ x ⬝ᵥ A₀ *ᵥ x := by
    refine ⟨by simp [xStar, A₁, dotProduct, mulVec_diagonal, Fin.sum_univ_three],
      by simp [xStar, A₂, dotProduct, mulVec_diagonal, Fin.sum_univ_three], fun x hx₁ hx₂ ↦ ?_⟩
    simp [xStar, A₀, A₁, A₂, dotProduct, mulVec_diagonal, Fin.sum_univ_three] at hx₁ hx₂ ⊢
    nlinarith [sq_nonneg (x 1)]
  exact ⟨hmin, ((isGlobalMin_homogQCQP_ineq_iff_of_pencil_posDef (by simp) (isSymm_diagonal _)
    (isSymm_diagonal _) (isSymm_diagonal _) hPD hSlater xStar).mp hmin).2.2⟩

/-- Nontrivial `Fin 3` witness for `Matrix.isGlobalMin_homogQCQP_eq_iff`: with
`A₀ = diagonal ![-2, 2, -3]`, `A₁ = diagonal ![1, 1, 1]`, `A₂ = diagonal ![1, -1, 2]`,
Slater points `![0, 1, 0]` (`< 1`) and `![0, 0, 1]` (`> 1`) bracket the equality constraint, and
`xStar = ![1, 0, 0]` is certified as a global minimizer by `α = 1, β = 1`. -/
theorem isGlobalMin_homogQCQP_eq_fin_three_witness :
    let A₀ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![-2, 2, -3]
    let A₁ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, 1]
    let A₂ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, -1, 2]
    let xStar : Fin 3 → ℝ := ![1, 0, 0]
    (xStar ⬝ᵥ A₁ *ᵥ xStar = 1 ∧ xStar ⬝ᵥ A₂ *ᵥ xStar = 1 ∧
      ∀ x : Fin 3 → ℝ, x ⬝ᵥ A₁ *ᵥ x = 1 → x ⬝ᵥ A₂ *ᵥ x = 1 →
        xStar ⬝ᵥ A₀ *ᵥ xStar ≤ x ⬝ᵥ A₀ *ᵥ x) ∧
    (∃ α β : ℝ, (A₀ + α • A₁ + β • A₂) *ᵥ xStar = 0 ∧
      (A₀ + α • A₁ + β • A₂).PosSemidef) := by
  dsimp only
  let A₀ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![-2, 2, -3]
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, 1]
  let A₂ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, -1, 2]
  let xStar : Fin 3 → ℝ := ![1, 0, 0]
  have hPD : ∃ μ₀ μ₁ μ₂ : ℝ, (μ₀ • A₀ + μ₁ • A₁ + μ₂ • A₂).PosDef := ⟨0, 1, 0, by
    rw [zero_smul, one_smul, zero_smul, zero_add, add_zero, posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num⟩
  have hSlater₁ : ∃ x₀ : Fin 3 → ℝ, x₀ ⬝ᵥ A₁ *ᵥ x₀ = 1 ∧ x₀ ⬝ᵥ A₂ *ᵥ x₀ < 1 :=
    ⟨![0, 1, 0], by simp [A₁, dotProduct, mulVec_diagonal, Fin.sum_univ_three],
      by simp [A₂, dotProduct, mulVec_diagonal, Fin.sum_univ_three]⟩
  have hSlater₂ : ∃ x₁ : Fin 3 → ℝ, x₁ ⬝ᵥ A₁ *ᵥ x₁ = 1 ∧ 1 < x₁ ⬝ᵥ A₂ *ᵥ x₁ :=
    ⟨![0, 0, 1], by simp [A₁, dotProduct, mulVec_diagonal, Fin.sum_univ_three],
      by simp [A₂, dotProduct, mulVec_diagonal, Fin.sum_univ_three]⟩
  have hkkt : ∃ α β : ℝ, (A₀ + α • A₁ + β • A₂) *ᵥ xStar = 0 ∧
      (A₀ + α • A₁ + β • A₂).PosSemidef := by
    refine ⟨1, 1, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [xStar, A₀, A₁, A₂, mulVec_diagonal]; norm_num
    · have hcomb : A₀ + (1 : ℝ) • A₁ + (1 : ℝ) • A₂ = diagonal ![0, 2, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, A₁, A₂] <;> norm_num
      rw [hcomb, posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  exact ⟨(isGlobalMin_homogQCQP_eq_iff (by simp) (isSymm_diagonal _) (isSymm_diagonal _)
    (isSymm_diagonal _) hPD hSlater₁ hSlater₂ xStar).mpr
    ⟨by simp [xStar, dotProduct, mulVec_diagonal, Fin.sum_univ_three],
      by simp [xStar, dotProduct, mulVec_diagonal, Fin.sum_univ_three], hkkt⟩, hkkt⟩

end Witnesses

end Matrix
