module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity

/-!
# Spherical Codes, Gegenbauer Linear Programming, and Pfender's Bound

This module develops spherical codes on unit spheres of real inner product spaces, extremal
spherical code sizes and kissing numbers in Euclidean space, the index-shifted recurrence and
`[-1, 1]` weight orthogonality of normalized spherical Gegenbauer polynomials, Pfender's kernel
upper bound, and the Delsarte–Goethals–Seidel–Kabatianskii–Levenshtein linear programming bound
(both in ambient dimension `D = finrank ℝ E ≥ 2` and at code-cardinality index `D = n ≥ 2` on
arbitrary real inner product spaces via isometric span embedding), certified sharp at `θ = π / 2`
by the cross-polytope configuration `{± e_i}`.

## Main declarations

* `InnerProductGeometry.inner_eq_two_sub_norm_sub_sq_div_two`,
  `InnerProductGeometry.inner_le_cos_iff_sqrt_le_norm_sub`,
  `InnerProductGeometry.IsSphericalCode` (`isSphericalCode_def`, `isSphericalCode_iff`,
  `isSphericalCode_iff_norm_sub`, `IsSphericalCode.norm_eq_one`, `IsSphericalCode.inner_le_cos`,
  `IsSphericalCode.inner_self_eq_one`, `IsSphericalCode.inner_mem_Icc`,
  `IsSphericalCode.inner_mem_Icc_cos`, `IsSphericalCode.injective_of_cos_lt_one`,
  `IsSphericalCode.injective_of_mem_Ioo`, `IsSphericalCode.comp_linearIsometry`,
  `IsSphericalCode.comp_equiv`, `IsSphericalCode.mono_cos`).
* `InnerProductGeometry.AdmitsSphericalCode` (`admitsSphericalCode_def`,
  `admitsSphericalCode_iff`, `admitsSphericalCode_zero`,
  `bddAbove_admitsSphericalCode_of_cos_lt_one`),
  `InnerProductGeometry.sphericalCodeMax` (`sphericalCodeMax_def`, `sphericalCodeMax_le`,
  `le_sphericalCodeMax_of_cos_lt_one`, `admitsSphericalCode_sphericalCodeMax_of_cos_lt_one`),
  `InnerProductGeometry.kissingNumber` (`kissingNumber_def`, `kissingNumber_zero`,
  `kissingNumber_one`).
* `Polynomial.sphericalGegenbauerPoly_rec_ge_two`,
  `Polynomial.intervalIntegrable_sphericalGegenbauerWeight_mul`,
  `Polynomial.integral_sphericalGegenbauerPoly_mul_eq_zero`.
* `InnerProductGeometry.IsSphericalCode.pfender_quad_bound`,
  `InnerProductGeometry.IsSphericalCode.pfender_bound`,
  `InnerProductGeometry.IsSphericalCode.pfender_bound_inv`,
  `InnerProductGeometry.IsSphericalCode.pfender_quad_bound_real`,
  `InnerProductGeometry.IsSphericalCode.pfender_bound_real`,
  `InnerProductGeometry.IsSphericalCode.pfender_bound_inv_real`.
* `InnerProductGeometry.IsSphericalCode.delsarte_lp_bound`,
  `InnerProductGeometry.IsSphericalCode.euclidean_delsarte_lp_bound`,
  `InnerProductGeometry.IsSphericalCode.delsarte_lp_bound_card_index`.
* `InnerProductGeometry.crossPolytopeCode` (`crossPolytopeCode_def`,
  `isSphericalCode_crossPolytopeCode`, `sphericalCodeMax_pi_div_two`).

## References

* K. Mahesh Krishna, *p-adic Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound*,
  arXiv:2503.05654 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MeasureTheory Polynomial
open scoped RealInnerProductSpace

/-! ### 1. Unit-Sphere Polarization, Chordal Thresholds, and Spherical Codes -/

namespace InnerProductGeometry

section SphericalCodeBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit-sphere polarization identity: for unit vectors `x` and `y` in a real inner product space,
`⟪x, y⟫ = (2 - ‖x - y‖ ^ 2) / 2`. -/
theorem inner_eq_two_sub_norm_sub_sq_div_two {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪x, y⟫ = (2 - ‖x - y‖ ^ 2) / 2 := by
  have h := norm_sub_sq_real x y
  rw [hx, hy] at h
  linarith

/-- For unit vectors `x` and `y` in a real inner product space, the inner-product bound
`⟪x, y⟫ ≤ Real.cos θ` is equivalent to the chordal-distance lower bound
`Real.sqrt (2 * (1 - Real.cos θ)) ≤ ‖x - y‖`. -/
theorem inner_le_cos_iff_sqrt_le_norm_sub {x y : E} {θ : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪x, y⟫ ≤ Real.cos θ ↔ Real.sqrt (2 * (1 - Real.cos θ)) ≤ ‖x - y‖ := by
  rw [Real.sqrt_le_left (norm_nonneg (x - y)), inner_eq_two_sub_norm_sub_sq_div_two hx hy]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- An `(n, θ)`-spherical code in a real inner product space `E` is an `n`-tuple `τ : Fin n → E`
of unit vectors whose distinct entries satisfy `⟪τ j, τ k⟫ ≤ Real.cos θ`. -/
def IsSphericalCode {n : ℕ} (θ : ℝ) (τ : Fin n → E) : Prop :=
  (∀ j : Fin n, ‖τ j‖ = 1) ∧ ∀ j k : Fin n, j ≠ k → ⟪τ j, τ k⟫ ≤ Real.cos θ

/-- Definitional unfolding of `InnerProductGeometry.IsSphericalCode`. -/
theorem isSphericalCode_def {n : ℕ} (θ : ℝ) (τ : Fin n → E) :
    IsSphericalCode θ τ ↔
      (∀ j : Fin n, ‖τ j‖ = 1) ∧ ∀ j k : Fin n, j ≠ k → ⟪τ j, τ k⟫ ≤ Real.cos θ :=
  Iff.rfl

@[simp, grind =]
theorem isSphericalCode_iff {n : ℕ} (θ : ℝ) (τ : Fin n → E) :
    IsSphericalCode θ τ ↔
      (∀ j : Fin n, ‖τ j‖ = 1) ∧ ∀ j k : Fin n, j ≠ k → ⟪τ j, τ k⟫ ≤ Real.cos θ :=
  Iff.rfl

/-- Chordal-distance characterization of `IsSphericalCode`: `τ` is an `(n, θ)`-spherical code if
and only if every `τ j` has norm `1` and distinct entries are separated by at least
`Real.sqrt (2 * (1 - Real.cos θ))`. -/
theorem isSphericalCode_iff_norm_sub {n : ℕ} (θ : ℝ) (τ : Fin n → E) :
    IsSphericalCode θ τ ↔
      (∀ j : Fin n, ‖τ j‖ = 1) ∧
        ∀ j k : Fin n, j ≠ k → Real.sqrt (2 * (1 - Real.cos θ)) ≤ ‖τ j - τ k‖ :=
  and_congr_right fun hnorm ↦ forall₂_congr fun j k ↦ imp_congr_right fun _ ↦
    inner_le_cos_iff_sqrt_le_norm_sub (hnorm j) (hnorm k)

/-- Every vector in an `(n, θ)`-spherical code has unit norm. -/
theorem IsSphericalCode.norm_eq_one {n : ℕ} {θ : ℝ} {τ : Fin n → E}
    (hcode : IsSphericalCode θ τ) (j : Fin n) : ‖τ j‖ = 1 :=
  hcode.1 j

/-- Distinct entries of an `(n, θ)`-spherical code have inner product at most `Real.cos θ`. -/
theorem IsSphericalCode.inner_le_cos {n : ℕ} {θ : ℝ} {τ : Fin n → E}
    (hcode : IsSphericalCode θ τ) {j k : Fin n} (hjk : j ≠ k) :
    ⟪τ j, τ k⟫ ≤ Real.cos θ :=
  hcode.2 j k hjk

/-- Diagonal inner product `⟪τ j, τ j⟫ = 1` for any entry of a spherical code. -/
theorem IsSphericalCode.inner_self_eq_one {n : ℕ} {θ : ℝ} {τ : Fin n → E}
    (hcode : IsSphericalCode θ τ) (j : Fin n) : ⟪τ j, τ j⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hcode.norm_eq_one j, one_pow]

/-- Every pair of entries in a spherical code has inner product in `[-1, 1]`. -/
theorem IsSphericalCode.inner_mem_Icc {n : ℕ} {θ : ℝ} {τ : Fin n → E}
    (hcode : IsSphericalCode θ τ) (j k : Fin n) :
    ⟪τ j, τ k⟫ ∈ Set.Icc (-1 : ℝ) 1 := by
  refine abs_le.mp ?_
  simpa [hcode.norm_eq_one j, hcode.norm_eq_one k] using abs_real_inner_le_norm (τ j) (τ k)

/-- Distinct entries of an `(n, θ)`-spherical code have inner product in `[-1, Real.cos θ]`. -/
theorem IsSphericalCode.inner_mem_Icc_cos {n : ℕ} {θ : ℝ} {τ : Fin n → E}
    (hcode : IsSphericalCode θ τ) {j k : Fin n} (hjk : j ≠ k) :
    ⟪τ j, τ k⟫ ∈ Set.Icc (-1 : ℝ) (Real.cos θ) :=
  ⟨(hcode.inner_mem_Icc j k).1, hcode.inner_le_cos hjk⟩

/-- An `(n, θ)`-spherical code is injective whenever `Real.cos θ < 1`. -/
theorem IsSphericalCode.injective_of_cos_lt_one {n : ℕ} {θ : ℝ} {τ : Fin n → E}
    (hcode : IsSphericalCode θ τ) (hcos : Real.cos θ < 1) :
    Function.Injective τ := by
  intro j k hjk
  by_contra hne
  have hle := hcode.inner_le_cos hne
  rw [hjk, hcode.inner_self_eq_one k] at hle
  linarith

/-- An `(n, θ)`-spherical code is injective for every angular threshold `θ ∈ (0, 2π)`. -/
theorem IsSphericalCode.injective_of_mem_Ioo {n : ℕ} {θ : ℝ} {τ : Fin n → E}
    (hcode : IsSphericalCode θ τ) (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Function.Injective τ := by
  refine hcode.injective_of_cos_lt_one ?_
  rcases le_or_gt θ Real.pi with hle | hgt
  · simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ.1.le, hle⟩ hθ.1
  · have hsub : 2 * Real.pi - θ ∈ Set.Icc 0 Real.pi := ⟨by linarith [hθ.2], by linarith⟩
    have hlt : 0 < 2 * Real.pi - θ := by linarith [hθ.2]
    have hcos : Real.cos (2 * Real.pi - θ) < 1 := by
      simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) hsub hlt
    rwa [Real.cos_two_pi_sub] at hcos

/-- Postcomposition with a real linear isometry preserves `IsSphericalCode`. -/
theorem IsSphericalCode.comp_linearIsometry {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {n : ℕ} {θ : ℝ} {τ : Fin n → E}
    (hcode : IsSphericalCode θ τ) (f : E →ₗᵢ[ℝ] F) :
    IsSphericalCode θ (f ∘ τ) :=
  ⟨fun j ↦ (f.norm_map (τ j)).trans (hcode.norm_eq_one j),
   fun _ _ hjk ↦ (f.inner_map_map _ _).trans_le (hcode.inner_le_cos hjk)⟩

/-- Reindexing along an equivalence `e : Fin m ≃ Fin n` preserves `IsSphericalCode`. -/
theorem IsSphericalCode.comp_equiv {m n : ℕ} {θ : ℝ} {τ : Fin n → E}
    (hcode : IsSphericalCode θ τ) (e : Fin m ≃ Fin n) :
    IsSphericalCode θ (τ ∘ e) :=
  ⟨fun j ↦ hcode.norm_eq_one (e j),
   fun _ _ hjk ↦ hcode.inner_le_cos (e.injective.ne hjk)⟩

/-- Monotonicity of `IsSphericalCode` in the inner-product threshold `Real.cos θ`. -/
theorem IsSphericalCode.mono_cos {n : ℕ} {θ₁ θ₂ : ℝ} {τ : Fin n → E}
    (hcode : IsSphericalCode θ₁ τ) (hcos : Real.cos θ₁ ≤ Real.cos θ₂) :
    IsSphericalCode θ₂ τ :=
  ⟨hcode.norm_eq_one, fun _ _ hjk ↦ (hcode.inner_le_cos hjk).trans hcos⟩

end SphericalCodeBasic

/-! ### 2. Extremal Spherical Code Size and Kissing Number in Euclidean Space -/

section ExtremalSphericalCode

/-- Existence of a `(d, n, θ)`-spherical code in `EuclideanSpace ℝ (Fin d)`. -/
def AdmitsSphericalCode (d n : ℕ) (θ : ℝ) : Prop :=
  ∃ τ : Fin n → EuclideanSpace ℝ (Fin d), IsSphericalCode θ τ

/-- Definitional unfolding of `InnerProductGeometry.AdmitsSphericalCode`. -/
theorem admitsSphericalCode_def (d n : ℕ) (θ : ℝ) :
    AdmitsSphericalCode d n θ ↔ ∃ τ : Fin n → EuclideanSpace ℝ (Fin d), IsSphericalCode θ τ :=
  Iff.rfl

@[simp, grind =]
theorem admitsSphericalCode_iff (d n : ℕ) (θ : ℝ) :
    AdmitsSphericalCode d n θ ↔ ∃ τ : Fin n → EuclideanSpace ℝ (Fin d), IsSphericalCode θ τ :=
  Iff.rfl

/-- Every Euclidean space `EuclideanSpace ℝ (Fin d)` admits the empty `0`-point spherical code. -/
theorem admitsSphericalCode_zero (d : ℕ) (θ : ℝ) : AdmitsSphericalCode d 0 θ :=
  ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩

/-- Compactness finiteness of spherical codes: whenever `Real.cos θ < 1`, the set of admissible
code sizes `{n : ℕ | AdmitsSphericalCode d n θ}` in `EuclideanSpace ℝ (Fin d)` is bounded above. -/
theorem bddAbove_admitsSphericalCode_of_cos_lt_one {d : ℕ} {θ : ℝ} (hcos : Real.cos θ < 1) :
    BddAbove {n : ℕ | AdmitsSphericalCode d n θ} := by
  classical
  set δ : ℝ := Real.sqrt (2 * (1 - Real.cos θ))
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨t, htf, hcov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).totallyBounded (δ / 2) (half_pos hδ)
  refine ⟨htf.toFinset.card, fun n ⟨τ, hcode⟩ ↦ ?_⟩
  have hmem (j : Fin n) : ∃ c ∈ htf.toFinset, dist (τ j) c < δ / 2 := by
    have hsp : τ j ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simp [hcode.norm_eq_one j]
    obtain ⟨c, hct, hball⟩ := Set.mem_iUnion₂.mp (hcov hsp)
    exact ⟨c, htf.mem_toFinset.mpr hct, Metric.mem_ball.mp hball⟩
  let g : Fin n → htf.toFinset := fun j ↦ ⟨(hmem j).choose, (hmem j).choose_spec.1⟩
  have hg : Function.Injective g := by
    intro j k hjk
    by_contra hne
    have hsep : δ ≤ ‖τ j - τ k‖ := ((isSphericalCode_iff_norm_sub θ τ).mp hcode).2 j k hne
    have hdj : dist (τ j) (g j).val < δ / 2 := (hmem j).choose_spec.2
    have hdk : dist (τ k) (g k).val < δ / 2 := (hmem k).choose_spec.2
    have htri : ‖τ j - τ k‖ ≤ dist (τ j) (g j).val + dist (τ k) (g k).val := by
      rw [← dist_eq_norm, show (g k).val = (g j).val from congrArg Subtype.val hjk.symm,
        dist_comm (τ k)]
      exact dist_triangle (τ j) (g j).val (τ k)
    linarith
  simpa using Fintype.card_le_of_injective g hg

/-- Extremal spherical code size `A(d, θ)` in `EuclideanSpace ℝ (Fin d)`, defined as the supremum
of `{n : ℕ | AdmitsSphericalCode d n θ}`. -/
noncomputable def sphericalCodeMax (d : ℕ) (θ : ℝ) : ℕ :=
  sSup {n : ℕ | AdmitsSphericalCode d n θ}

/-- Definitional formula for `InnerProductGeometry.sphericalCodeMax`. -/
theorem sphericalCodeMax_def (d : ℕ) (θ : ℝ) :
    sphericalCodeMax d θ = sSup {n : ℕ | AdmitsSphericalCode d n θ} := rfl

/-- Upper-bound elimination principle for `sphericalCodeMax`: if every admissible code size in
`EuclideanSpace ℝ (Fin d)` at angle `θ` is at most `B`, then `sphericalCodeMax d θ ≤ B`. -/
theorem sphericalCodeMax_le {d B : ℕ} {θ : ℝ}
    (hB : ∀ n : ℕ, AdmitsSphericalCode d n θ → n ≤ B) :
    sphericalCodeMax d θ ≤ B :=
  csSup_le ⟨0, admitsSphericalCode_zero d θ⟩ hB

/-- Any admissible code size at angle `θ` with `Real.cos θ < 1` is at most
`sphericalCodeMax d θ`. -/
theorem le_sphericalCodeMax_of_cos_lt_one {d n : ℕ} {θ : ℝ}
    (hcos : Real.cos θ < 1) (hadm : AdmitsSphericalCode d n θ) :
    n ≤ sphericalCodeMax d θ :=
  le_csSup (bddAbove_admitsSphericalCode_of_cos_lt_one hcos) hadm

/-- Attainment of `sphericalCodeMax`: whenever `Real.cos θ < 1`, `EuclideanSpace ℝ (Fin d)` admits
a spherical code of maximum cardinality `sphericalCodeMax d θ`. -/
theorem admitsSphericalCode_sphericalCodeMax_of_cos_lt_one (d : ℕ) {θ : ℝ}
    (hcos : Real.cos θ < 1) :
    AdmitsSphericalCode d (sphericalCodeMax d θ) θ :=
  Nat.sSup_mem ⟨0, admitsSphericalCode_zero d θ⟩ (bddAbove_admitsSphericalCode_of_cos_lt_one hcos)

/-- The Euclidean kissing number `K(d) = A(d, π / 3)` in dimension `d`. -/
noncomputable def kissingNumber (d : ℕ) : ℕ :=
  sphericalCodeMax d (Real.pi / 3)

/-- Definitional formula for `InnerProductGeometry.kissingNumber`. -/
theorem kissingNumber_def (d : ℕ) : kissingNumber d = sphericalCodeMax d (Real.pi / 3) := rfl

/-- In dimension `0`, the unit sphere is empty and the kissing number is `0`. -/
@[simp]
theorem kissingNumber_zero : kissingNumber 0 = 0 := by
  refine Nat.eq_zero_of_le_zero (sphericalCodeMax_le fun n ⟨τ, hcode⟩ ↦ ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact le_rfl
  · exfalso
    have hnorm := hcode.norm_eq_one ⟨0, hn⟩
    rw [Subsingleton.elim (τ ⟨0, hn⟩) 0, norm_zero] at hnorm
    exact zero_ne_one hnorm

/-- In dimension `1`, the kissing number is `K(1) = 2`, realized by `{± e₀}`. -/
theorem kissingNumber_one : kissingNumber 1 = 2 := by
  have hcos_lt : Real.cos (Real.pi / 3) < 1 := by rw [Real.cos_pi_div_three]; norm_num
  refine le_antisymm ?_ ?_
  · refine sphericalCodeMax_le fun n ⟨τ, hcode⟩ ↦ ?_
    have hinj : Function.Injective τ := hcode.injective_of_cos_lt_one hcos_lt
    let sgn : Fin n → Bool := fun j ↦ decide (0 ≤ τ j 0)
    have hsgn_inj : Function.Injective sgn := by
      intro j k hjk
      have habs (i : Fin n) : |τ i 0| = 1 := by
        have h := hcode.norm_eq_one i
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs] at h
        simpa using h
      have hval : τ j 0 = τ k 0 := by
        by_cases hj : 0 ≤ τ j 0
        · have hk : 0 ≤ τ k 0 := by simpa [sgn, hj] using hjk.symm
          rw [← abs_of_nonneg hj, ← abs_of_nonneg hk, habs j, habs k]
        · have hk : ¬ 0 ≤ τ k 0 := by simpa [sgn, hj] using hjk.symm
          have hj' : τ j 0 < 0 := lt_of_not_ge hj
          have hk' : τ k 0 < 0 := lt_of_not_ge hk
          linarith [abs_of_neg hj', abs_of_neg hk', habs j, habs k]
      exact hinj (by ext i; rw [Fin.eq_zero i]; exact hval)
    simpa using Fintype.card_le_of_injective sgn hsgn_inj
  · refine le_sphericalCodeMax_of_cos_lt_one hcos_lt
      ⟨![EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1], ?_, ?_⟩
    · intro j; fin_cases j <;> simp
    · intro j k hjk
      rw [Real.cos_pi_div_three]
      fin_cases j <;> fin_cases k
      · exact (hjk rfl).elim
      · simpa using (by norm_num : (-1 : ℝ) ≤ 2⁻¹)
      · simpa using (by norm_num : (-1 : ℝ) ≤ 2⁻¹)
      · exact (hjk rfl).elim

end ExtremalSphericalCode

end InnerProductGeometry

/-! ### 3. Spherical Gegenbauer Recurrence (`k ≥ 2`) and `[-1, 1]` Weight Orthogonality -/

namespace Polynomial

section SphericalGegenbauerOrthogonality

/-- Index-shifted three-term recurrence for normalized spherical Gegenbauer polynomials at degree
`2 ≤ k` over any characteristic-zero field `K`. -/
theorem sphericalGegenbauerPoly_rec_ge_two {K : Type*} [Field K] [CharZero K] {D k : ℕ}
    (hk : 2 ≤ k) :
    sphericalGegenbauerPoly K D k =
      C ((2 * (k : K) + (D : K) - 4) / ((k : K) + (D : K) - 3)) * X *
        sphericalGegenbauerPoly K D (k - 1) -
      C (((k : K) - 1) / ((k : K) + (D : K) - 3)) *
        sphericalGegenbauerPoly K D (k - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [sphericalGegenbauerPoly_add_two, show m + 2 - 1 = m + 1 by omega,
    show m + 2 - 2 = m by omega,
    show (2 * ((m + 2 : ℕ) : K) + (D : K) - 4) / (((m + 2 : ℕ) : K) + (D : K) - 3) =
      (2 * (m : K) + (D : K)) / ((m : K) + (D : K) - 1) by
      congr 1 <;> (push_cast; ring),
    show (((m + 2 : ℕ) : K) - 1) / (((m + 2 : ℕ) : K) + (D : K) - 3) =
      ((m : K) + 1) / ((m : K) + (D : K) - 1) by
      congr 1 <;> (push_cast; ring)]

private lemma sphericalGegenbauer_eq_C_mul_jacobi {D : ℕ} (hD : 2 ≤ D) (n : ℕ) :
    ∃ c : ℝ, sphericalGegenbauerPoly ℝ D n =
      C c * jacobiPoly ℝ (((D : ℝ) - 3) / 2) (((D : ℝ) - 3) / 2) n := by
  set α : ℝ := ((D : ℝ) - 3) / 2
  have hD' : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hreg : ∀ m < n, (m : ℝ) + (n : ℝ) + α + α + 1 ≠ 0 := fun m hm ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    dsimp only [α]
    linarith
  have hode : (1 - X ^ 2) * (sphericalGegenbauerPoly ℝ D n).derivative.derivative +
      (C (α - α) - C (α + α + 2) * X) * (sphericalGegenbauerPoly ℝ D n).derivative +
      C ((n : ℝ) * ((n : ℝ) + α + α + 1)) * sphericalGegenbauerPoly ℝ D n = 0 := by
    have hg := sphericalGegenbauerPoly_ode ℝ hD n
    rw [sub_self, map_zero, zero_sub,
      show α + α + 2 = (D : ℝ) - 1 by dsimp only [α]; ring,
      show (n : ℝ) + α + α + 1 = (n : ℝ) + (D : ℝ) - 2 by dsimp only [α]; ring]
    linear_combination hg
  exact ⟨_, eq_C_mul_jacobiPoly_of_ode α α n hreg (natDegree_sphericalGegenbauerPoly_le ℝ D n)
    hode⟩

/-- Interval integrability on `[-1, 1]` of `(1 - r ^ 2) ^ ((D - 3) / 2) * p.eval r` for every
dimension `2 ≤ D` and polynomial `p : ℝ[X]`. -/
theorem intervalIntegrable_sphericalGegenbauerWeight_mul {D : ℕ} (hD : 2 ≤ D) (p : ℝ[X]) :
    IntervalIntegrable (fun r : ℝ ↦ (1 - r ^ 2) ^ (((D : ℝ) - 3) / 2) * p.eval r)
      MeasureTheory.volume (-1) 1 := by
  set α : ℝ := ((D : ℝ) - 3) / 2
  have hD' : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hα : -1 < α := by dsimp only [α]; linarith
  refine (intervalIntegrable_jacobiWeight_mul hα hα p.continuous.continuousOn).congr fun r hr ↦ ?_
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hr
  rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring,
    Real.mul_rpow (by linarith [hr.2]) (by linarith [hr.1])]

/-- Weight orthogonality on `[-1, 1]` of normalized spherical Gegenbauer polynomials of distinct
degrees `k ≠ l` against `(1 - r ^ 2) ^ ((D - 3) / 2)` for `2 ≤ D`. -/
theorem integral_sphericalGegenbauerPoly_mul_eq_zero {D : ℕ} (hD : 2 ≤ D) {k l : ℕ}
    (hkl : k ≠ l) :
    ∫ r in (-1 : ℝ)..1, (1 - r ^ 2) ^ (((D : ℝ) - 3) / 2) *
      (sphericalGegenbauerPoly ℝ D k).eval r *
      (sphericalGegenbauerPoly ℝ D l).eval r = 0 := by
  set α : ℝ := ((D : ℝ) - 3) / 2
  have hD' : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hα : -1 < α := by dsimp only [α]; linarith
  obtain ⟨ck, hck⟩ := sphericalGegenbauer_eq_C_mul_jacobi hD k
  obtain ⟨cl, hcl⟩ := sphericalGegenbauer_eq_C_mul_jacobi hD l
  have hcongr :
      ∫ r in (-1 : ℝ)..1, (1 - r ^ 2) ^ α *
          (sphericalGegenbauerPoly ℝ D k).eval r *
          (sphericalGegenbauerPoly ℝ D l).eval r =
        (ck * cl) * ∫ r in (-1 : ℝ)..1, (1 - r) ^ α * (1 + r) ^ α *
          (jacobiPoly ℝ α α k).eval r * (jacobiPoly ℝ α α l).eval r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hr
    rw [hck, hcl, eval_mul, eval_C, eval_mul, eval_C,
      show 1 - r ^ 2 = (1 - r) * (1 + r) by ring,
      Real.mul_rpow (by linarith [hr.2]) (by linarith [hr.1])]
    ring
  rw [hcongr, integral_jacobiPoly_mul_eq_zero hα hα hkl, mul_zero]

end SphericalGegenbauerOrthogonality

end Polynomial

/-! ### 4. Pfender's Upper Bound -/

namespace InnerProductGeometry

section PfenderBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Pfender's quadratic inequality** (subtype domain `Set.Icc (-1 : ℝ) 1 → ℝ`): if an
`(n, θ)`-spherical code `τ` satisfies `0 ≤ ∑ j, ∑ k, φ ⟨⟪τ j, τ k⟫, _⟩` and `φ r + c ≤ 0` for all
`r ∈ [-1, 1]` with `r ≤ Real.cos θ`, then `c * n ^ 2 ≤ n * (φ 1 + c)`. -/
theorem IsSphericalCode.pfender_quad_bound {n : ℕ} {θ : ℝ} {τ : Fin n → E}
    (hcode : IsSphericalCode θ τ) {φ : Set.Icc (-1 : ℝ) 1 → ℝ} {c : ℝ}
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨⟪τ j, τ k⟫, hcode.inner_mem_Icc j k⟩)
    (hneg : ∀ r : Set.Icc (-1 : ℝ) 1, (r : ℝ) ≤ Real.cos θ → φ r + c ≤ 0) :
    c * (n : ℝ) ^ 2 ≤ (n : ℝ) * (φ ⟨1, by norm_num⟩ + c) := by
  have hc_sum : c * (n : ℝ) ^ 2 = ∑ _j : Fin n, ∑ _k : Fin n, c := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hrow (j : Fin n) :
      ∑ k : Fin n, (φ ⟨⟪τ j, τ k⟫, hcode.inner_mem_Icc j k⟩ + c) ≤ φ ⟨1, by norm_num⟩ + c := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hdiag : (⟨⟪τ j, τ j⟫, hcode.inner_mem_Icc j j⟩ : Set.Icc (-1 : ℝ) 1) =
        ⟨1, by norm_num⟩ := Subtype.ext (hcode.inner_self_eq_one j)
    have hoff : ∑ k ∈ Finset.univ.erase j, (φ ⟨⟪τ j, τ k⟫, hcode.inner_mem_Icc j k⟩ + c) ≤ 0 :=
      Finset.sum_nonpos fun k hk ↦
        hneg ⟨⟪τ j, τ k⟫, hcode.inner_mem_Icc j k⟩
          (hcode.inner_le_cos (Finset.ne_of_mem_erase hk).symm)
    rw [hdiag]
    linarith
  calc c * (n : ℝ) ^ 2
      ≤ (∑ j : Fin n, ∑ k : Fin n, φ ⟨⟪τ j, τ k⟫, hcode.inner_mem_Icc j k⟩) +
          ∑ _j : Fin n, ∑ _k : Fin n, c := by linarith [hc_sum]
    _ = ∑ j : Fin n, ∑ k : Fin n, (φ ⟨⟪τ j, τ k⟫, hcode.inner_mem_Icc j k⟩ + c) := by
          simp_rw [← Finset.sum_add_distrib]
    _ ≤ ∑ _j : Fin n, (φ ⟨1, by norm_num⟩ + c) := Finset.sum_le_sum fun j _ ↦ hrow j
    _ = (n : ℝ) * (φ ⟨1, by norm_num⟩ + c) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Pfender's upper bound** (subtype domain `Set.Icc (-1 : ℝ) 1 → ℝ`): for `1 ≤ n` and `0 < c`,
if `0 ≤ ∑ j, ∑ k, φ ⟨⟪τ j, τ k⟫, _⟩` and `φ r + c ≤ 0` on `[-1, Real.cos θ]`, then
`(n : ℝ) ≤ (φ 1 + c) / c`. -/
theorem IsSphericalCode.pfender_bound {n : ℕ} {θ : ℝ} {τ : Fin n → E}
    (hcode : IsSphericalCode θ τ) (hn : 1 ≤ n) {φ : Set.Icc (-1 : ℝ) 1 → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨⟪τ j, τ k⟫, hcode.inner_mem_Icc j k⟩)
    (hneg : ∀ r : Set.Icc (-1 : ℝ) 1, (r : ℝ) ≤ Real.cos θ → φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ ⟨1, by norm_num⟩ + c) / c := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hquad := hcode.pfender_quad_bound hsum hneg
  rw [le_div_iff₀ hc]
  nlinarith

/-- **Normalized Pfender reciprocal bound** (subtype domain `Set.Icc (-1 : ℝ) 1 → ℝ`): for all
`n : ℕ` and `0 < c`, if `0 ≤ ∑ j, ∑ k, φ ⟨⟪τ j, τ k⟫, _⟩`, `φ r + c ≤ 0` on `[-1, Real.cos θ]`,
and `φ 1 + c ≤ 1`, then `(n : ℝ) ≤ 1 / c`. -/
theorem IsSphericalCode.pfender_bound_inv {n : ℕ} {θ : ℝ} {τ : Fin n → E}
    (hcode : IsSphericalCode θ τ) {φ : Set.Icc (-1 : ℝ) 1 → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟨⟪τ j, τ k⟫, hcode.inner_mem_Icc j k⟩)
    (hneg : ∀ r : Set.Icc (-1 : ℝ) 1, (r : ℝ) ≤ Real.cos θ → φ r + c ≤ 0)
    (hle : φ ⟨1, by norm_num⟩ + c ≤ 1) :
    (n : ℝ) ≤ 1 / c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (one_div_pos.mpr hc).le
  · exact (hcode.pfender_bound hn hc hsum hneg).trans (div_le_div_of_nonneg_right hle hc.le)

/-- **Pfender's quadratic inequality** (`ℝ → ℝ` version): if `0 ≤ ∑ j, ∑ k, φ ⟪τ j, τ k⟫` and
`φ r + c ≤ 0` for all `r ∈ [-1, Real.cos θ]`, then `c * n ^ 2 ≤ n * (φ 1 + c)`. -/
theorem IsSphericalCode.pfender_quad_bound_real {n : ℕ} {θ : ℝ} {τ : Fin n → E}
    (hcode : IsSphericalCode θ τ) {φ : ℝ → ℝ} {c : ℝ}
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟪τ j, τ k⟫)
    (hneg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), φ r + c ≤ 0) :
    c * (n : ℝ) ^ 2 ≤ (n : ℝ) * (φ 1 + c) :=
  hcode.pfender_quad_bound (φ := fun r ↦ φ r.val) hsum fun r hr ↦ hneg r.val ⟨r.property.1, hr⟩

/-- **Pfender's upper bound** (`ℝ → ℝ` version): for `1 ≤ n` and `0 < c`, if
`0 ≤ ∑ j, ∑ k, φ ⟪τ j, τ k⟫` and `φ r + c ≤ 0` for all `r ∈ [-1, Real.cos θ]`, then
`(n : ℝ) ≤ (φ 1 + c) / c`. -/
theorem IsSphericalCode.pfender_bound_real {n : ℕ} {θ : ℝ} {τ : Fin n → E}
    (hcode : IsSphericalCode θ τ) (hn : 1 ≤ n) {φ : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟪τ j, τ k⟫)
    (hneg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), φ r + c ≤ 0) :
    (n : ℝ) ≤ (φ 1 + c) / c :=
  hcode.pfender_bound hn hc (φ := fun r ↦ φ r.val) hsum fun r hr ↦ hneg r.val ⟨r.property.1, hr⟩

/-- **Normalized Pfender reciprocal bound** (`ℝ → ℝ` version): for all `n : ℕ` and `0 < c`, if
`0 ≤ ∑ j, ∑ k, φ ⟪τ j, τ k⟫`, `φ r + c ≤ 0` on `[-1, Real.cos θ]`, and `φ 1 + c ≤ 1`, then
`(n : ℝ) ≤ 1 / c`. -/
theorem IsSphericalCode.pfender_bound_inv_real {n : ℕ} {θ : ℝ} {τ : Fin n → E}
    (hcode : IsSphericalCode θ τ) {φ : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hsum : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, φ ⟪τ j, τ k⟫)
    (hneg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), φ r + c ≤ 0)
    (hle : φ 1 + c ≤ 1) :
    (n : ℝ) ≤ 1 / c :=
  hcode.pfender_bound_inv hc (φ :=
      fun r ↦ φ r.val) hsum (fun r hr ↦ hneg r.val ⟨r.property.1, hr⟩) hle

end PfenderBound

/-! ### 5. Delsarte–Goethals–Seidel–Kabatianskii–Levenshtein Linear Programming Bound -/

section DelsarteLPBound

/-- **Delsarte–Goethals–Seidel–Kabatianskii–Levenshtein linear programming bound** in ambient
dimension `D = Module.finrank ℝ E ≥ 2`: for any `(n, θ)`-spherical code `τ` in `E` and any
polynomial `P = ∑ k ∈ range (m + 1), C (a k) * sphericalGegenbauerPoly ℝ D k` with `0 < a 0`,
`0 ≤ a k` (`1 ≤ k ≤ m`), and `P.eval r ≤ 0` on `[-1, Real.cos θ]`, one has
`(n : ℝ) ≤ P.eval 1 / a 0`. -/
theorem IsSphericalCode.delsarte_lp_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hD : 2 ≤ Module.finrank ℝ E)
    {n : ℕ} {θ : ℝ} {τ : Fin n → E} (hcode : IsSphericalCode θ τ)
    {m : ℕ} {P : ℝ[X]} {a : ℕ → ℝ}
    (hP_neg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), P.eval r ≤ 0)
    (hP_eq : P = ∑ k ∈ Finset.range (m + 1),
      Polynomial.C (a k) * Polynomial.sphericalGegenbauerPoly ℝ (Module.finrank ℝ E) k)
    (ha0 : 0 < a 0) (hak : ∀ k, 1 ≤ k → k ≤ m → 0 ≤ a k) :
    (n : ℝ) ≤ P.eval 1 / a 0 := by
  set D : ℕ := Module.finrank ℝ E
  have hP_eval (r : ℝ) : P.eval r = a 0 +
      ∑ k ∈ Finset.range m, a (k + 1) * (sphericalGegenbauerPoly ℝ D (k + 1)).eval r := by
    rw [hP_eq, Finset.sum_range_succ', sphericalGegenbauerPoly_zero, mul_one,
      ← Polynomial.coe_evalRingHom, map_add, map_sum]
    simp [add_comm]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hP1_pos : 0 < P.eval 1 := by
      rw [hP_eval 1]
      have hnonneg : 0 ≤ ∑ k ∈ Finset.range m,
          a (k + 1) * (sphericalGegenbauerPoly ℝ D (k + 1)).eval 1 :=
        Finset.sum_nonneg fun k hk ↦ by
          rw [eval_one_sphericalGegenbauerPoly ℝ hD, mul_one]
          exact hak (k + 1) (by omega) (by have := Finset.mem_range.mp hk; omega)
      linarith
    simpa using (div_pos hP1_pos ha0).le
  · let φ : ℝ → ℝ := fun r ↦ P.eval r - a 0
    have hsum : 0 ≤ ∑ j : Fin n, ∑ i : Fin n, φ ⟪τ j, τ i⟫ := by
      have hφ_eq (r : ℝ) : φ r = ∑ k ∈ Finset.range m,
          a (k + 1) * (sphericalGegenbauerPoly ℝ D (k + 1)).eval r := by
        dsimp only [φ]; linarith [hP_eval r]
      simp_rw [hφ_eq]
      rw [show (∑ j : Fin n, ∑ i : Fin n, ∑ k ∈ Finset.range m,
            a (k + 1) * (sphericalGegenbauerPoly ℝ D (k + 1)).eval ⟪τ j, τ i⟫) =
          ∑ k ∈ Finset.range m, a (k + 1) *
            ∑ j : Fin n, ∑ i : Fin n, (1 : ℝ) * 1 *
              (sphericalGegenbauerPoly ℝ D (k + 1)).eval ⟪τ j, τ i⟫ by
        simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range m)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
      exact Finset.sum_nonneg fun k hk ↦ mul_nonneg
        (hak (k + 1) (by omega) (by have := Finset.mem_range.mp hk; omega))
        (InnerProductSpace.sum_sphericalGegenbauerPoly_nonneg hD (k + 1) Finset.univ (fun _ ↦ 1) τ
          fun j _ ↦ hcode.norm_eq_one j)
    have hneg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), φ r + a 0 ≤ 0 := fun r hr ↦ by
      dsimp only [φ]; linarith [hP_neg r hr]
    simpa [φ] using hcode.pfender_bound_real hn ha0 hsum hneg

/-- Euclidean specialization of `IsSphericalCode.delsarte_lp_bound` in `EuclideanSpace ℝ (Fin d)`
for `2 ≤ d`. -/
theorem IsSphericalCode.euclidean_delsarte_lp_bound {d n : ℕ} (hd : 2 ≤ d) {θ : ℝ}
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hcode : IsSphericalCode θ τ)
    {m : ℕ} {P : ℝ[X]} {a : ℕ → ℝ}
    (hP_neg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), P.eval r ≤ 0)
    (hP_eq : P = ∑ k ∈ Finset.range (m + 1),
      Polynomial.C (a k) * Polynomial.sphericalGegenbauerPoly ℝ d k)
    (ha0 : 0 < a 0) (hak : ∀ k, 1 ≤ k → k ≤ m → 0 ≤ a k) :
    (n : ℝ) ≤ P.eval 1 / a 0 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  exact hcode.delsarte_lp_bound (hfin.symm ▸ hd) hP_neg (hfin.symm ▸ hP_eq) ha0 hak

/-- **Dimension-free Delsarte linear programming bound** at code-cardinality Gegenbauer index
`D = n` (`2 ≤ n`) on any real inner product space `E` (without assuming `FiniteDimensional ℝ E`),
proved by embedding `Submodule.span ℝ (Set.range τ)` isometrically into an `n`-dimensional real
inner product space. -/
theorem IsSphericalCode.delsarte_lp_bound_card_index {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} {τ : Fin n → E}
    (hcode : IsSphericalCode θ τ) {m : ℕ} {P : ℝ[X]} {a : ℕ → ℝ}
    (hP_neg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos θ), P.eval r ≤ 0)
    (hP_eq : P = ∑ k ∈ Finset.range (m + 1),
      Polynomial.C (a k) * Polynomial.sphericalGegenbauerPoly ℝ n k)
    (ha0 : 0 < a 0) (hak : ∀ k, 1 ≤ k → k ≤ m → 0 ≤ a k) :
    (n : ℝ) ≤ P.eval 1 / a 0 := by
  classical
  set W : Submodule ℝ E := Submodule.span ℝ (Set.range τ)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range τ)
  have hr : Module.finrank ℝ W ≤ n :=
    (finrank_span_le_card (Set.range τ)).trans
      (by rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp))
  let F := WithLp 2 (W × EuclideanSpace ℝ (Fin (n - Module.finrank ℝ W)))
  have hfinF : Module.finrank ℝ F = n := by
    rw [(WithLp.linearEquiv 2 ℝ (W × EuclideanSpace ℝ (Fin (n - Module.finrank ℝ W)))).finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin]
    omega
  let τ' : Fin n → F := fun j ↦
    WithLp.toLp 2 (⟨τ j, Submodule.subset_span (Set.mem_range_self j)⟩, 0)
  have hcode' : IsSphericalCode θ τ' :=
    ⟨fun j ↦ by
      have hsq : ‖τ' j‖ ^ 2 = 1 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp [τ', hcode.norm_eq_one j]
      nlinarith [norm_nonneg (τ' j)],
     fun j k hjk ↦ by
      rw [WithLp.prod_inner_apply]
      simpa [τ'] using hcode.inner_le_cos hjk⟩
  exact hcode'.delsarte_lp_bound (hfinF.symm ▸ hn) hP_neg (hfinF.symm ▸ hP_eq) ha0 hak

end DelsarteLPBound

/-! ### 6. Cross-Polytope Spherical Code and Exact LP Tightness at `θ = π / 2` -/

section CrossPolytope

/-- The cross-polytope configuration `{± e_i}_{i < d}` of `2 * d` signed standard basis vectors in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def crossPolytopeCode (d : ℕ) (j : Fin (2 * d)) : EuclideanSpace ℝ (Fin d) :=
  if h : (j : ℕ) < d then EuclideanSpace.single ⟨j, h⟩ 1
  else -EuclideanSpace.single ⟨j - d, by omega⟩ 1

/-- Definitional formula for `InnerProductGeometry.crossPolytopeCode`. -/
theorem crossPolytopeCode_def (d : ℕ) (j : Fin (2 * d)) :
    crossPolytopeCode d j =
      if h : (j : ℕ) < d then EuclideanSpace.single ⟨j, h⟩ 1
      else -EuclideanSpace.single ⟨j - d, by omega⟩ 1 := rfl

/-- For every `d : ℕ`, `crossPolytopeCode d` is a `(2 * d, π / 2)`-spherical code in
`EuclideanSpace ℝ (Fin d)`. -/
theorem isSphericalCode_crossPolytopeCode (d : ℕ) :
    IsSphericalCode (Real.pi / 2) (crossPolytopeCode d) := by
  refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · rw [crossPolytopeCode_def]
    split_ifs <;> simp
  · rw [Real.cos_pi_div_two, crossPolytopeCode_def, crossPolytopeCode_def]
    have hsingle (i₁ i₂ : Fin d) :
        ⟪(EuclideanSpace.single i₁ 1 : EuclideanSpace ℝ (Fin d)),
          EuclideanSpace.single i₂ 1⟫ = if i₁ = i₂ then 1 else 0 := by
      rw [EuclideanSpace.inner_single_left]
      simp
    have hval : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
    split_ifs with hj hk hk
    · have hne : (⟨(j : ℕ), hj⟩ : Fin d) ≠ ⟨(k : ℕ), hk⟩ := fun h ↦ hval (Fin.mk.inj h)
      simp [hsingle, hne]
    · rw [inner_neg_right, hsingle]; split_ifs <;> norm_num
    · rw [inner_neg_left, hsingle]; split_ifs <;> norm_num
    · have hne : (⟨(j : ℕ) - d, by omega⟩ : Fin d) ≠ ⟨(k : ℕ) - d, by omega⟩ := fun h ↦ by
        have := Fin.mk.inj h; omega
      simp [hsingle, hne]

/-- **Exact cross-polytope sharpness**: for every integer `2 ≤ d`, the maximum size of a
`(d, n, π / 2)`-spherical code is `sphericalCodeMax d (Real.pi / 2) = 2 * d`, certified by the
Delsarte polynomial `P(X) = d * X * (X + 1) = G_0^{(d)} + d * G_1^{(d)} + (d - 1) * G_2^{(d)}`. -/
theorem sphericalCodeMax_pi_div_two {d : ℕ} (hd : 2 ≤ d) :
    sphericalCodeMax d (Real.pi / 2) = 2 * d := by
  have hcos_lt : Real.cos (Real.pi / 2) < 1 := by rw [Real.cos_pi_div_two]; norm_num
  refine le_antisymm ?_
    (le_sphericalCodeMax_of_cos_lt_one hcos_lt ⟨crossPolytopeCode d,
      isSphericalCode_crossPolytopeCode d⟩)
  refine sphericalCodeMax_le fun n ⟨τ, hcode⟩ ↦ ?_
  set P : ℝ[X] := Polynomial.C (d : ℝ) * Polynomial.X * (Polynomial.X + 1)
  let a : ℕ → ℝ := fun k ↦
    match k with
    | 0 => 1
    | 1 => (d : ℝ)
    | 2 => (d : ℝ) - 1
    | _ => 0
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hP_neg : ∀ r ∈ Set.Icc (-1 : ℝ) (Real.cos (Real.pi / 2)), P.eval r ≤ 0 := by
    intro r hr
    rw [Real.cos_pi_div_two] at hr
    dsimp only [P]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    have hr1 : 0 ≤ r + 1 := by linarith [hr.1]
    have hdr : (d : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hr.2
    exact mul_nonpos_of_nonpos_of_nonneg hdr hr1
  have hP_eq : P = ∑ k ∈ Finset.range (2 + 1),
      Polynomial.C (a k) * Polynomial.sphericalGegenbauerPoly ℝ d k := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [a, sphericalGegenbauerPoly_zero, sphericalGegenbauerPoly_one,
      sphericalGegenbauerPoly_two, map_one, mul_one]
    rw [show Polynomial.C ((d : ℝ) - 1) *
          ((Polynomial.C (d : ℝ) * Polynomial.X ^ 2 - 1) * Polynomial.C (((d : ℝ) - 1)⁻¹)) =
        (Polynomial.C (d : ℝ) * Polynomial.X ^ 2 - 1) *
          (Polynomial.C ((d : ℝ) - 1) * Polynomial.C (((d : ℝ) - 1)⁻¹)) by ring,
      ← Polynomial.C_mul, mul_inv_cancel₀ hdm1, map_one, mul_one]
    dsimp only [P]
    ring
  have hak : ∀ k, 1 ≤ k → k ≤ 2 → 0 ≤ a k := by
    intro k hk1 hk2
    interval_cases k <;> simp only [a] <;> linarith
  have hbound := hcode.euclidean_delsarte_lp_bound hd hP_neg hP_eq zero_lt_one hak
  have hP1 : P.eval 1 / a 0 = ((2 * d : ℕ) : ℝ) := by
    simp only [P, a, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, div_one, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hP1] at hbound
  exact_mod_cast hbound

end CrossPolytope

end InnerProductGeometry
