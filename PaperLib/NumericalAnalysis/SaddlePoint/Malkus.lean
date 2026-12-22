module

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

/-!
# Malkus Generalized Eigenvalue Characterization of the Algebraic Inf–Sup Constant

Finite-dimensional linear-algebraic and Hilbert-space Gram projection infrastructure underlying
Malkus's generalized eigenvalue characterization of the discrete inf–sup constant:

1. **Weighted orthogonal complement (`Matrix.weightedOrthKer`)**: `T`-orthogonal complement of
   `ker(C)`, trivial intersection with `ker(C)` under `T ≥ 0` and `ker(T) ∩ ker(C) = {0}`,
   dimension `Fintype.card m`, direct-sum splitting, and nonzero existence.
2. **Explicit SPD `T`-orthogonal projections (`Matrix.weightedOrthProjMatrix`,
   `Matrix.weightedOrthProj`, `Matrix.weightedKerProj`)**: `P = T⁻¹ Cᵀ (C T⁻¹ Cᵀ)⁻¹ C` and
   `I - P`, constraint preservation, `T`-Pythagorean identity, idempotence, and non-vanishing on
   `weightedOrthKer C A`.
3. **Malkus spectral and Rayleigh characterizations (`Matrix.algInfSup`,
   `Matrix.genInfSupEigSet`, `Matrix.genInfSupRayleighSet`)**: positivity,
   `(algInfSup C T W) ^ 2 = λ_min(W^{-1/2} C T⁻¹ Cᵀ W^{-1/2})`, generalized eigenpair and
   `weightedOrthKer` Rayleigh infimum/attainment theorems, coercivity, lower-bound criterion, and
   dual-metric scaling.
4. **Finite-span Hilbert-space Gram projection identities**: inner product and family formulas for
   `Submodule.starProjection` onto `span(Ψ)` via `gramMass`, and additive fluctuation–projection
   Gram mass splitting.
5. **Domain-authentic `[Nontrivial]` witnesses**: `Fin 2` / `Fin 1` Malkus witness and
   `EuclideanSpace ℝ (Fin 2)` Gram projection witness.

## Main declarations

- `Matrix.weightedOrthKer`, `Matrix.weightedOrthKer_def`, `Matrix.mem_weightedOrthKer_iff`,
  `Matrix.weightedOrthKer_inf_ker_eq_bot`, `Matrix.finrank_weightedOrthKer`,
  `Matrix.weightedOrthKer_sup_ker_eq_top`, `Matrix.exists_ne_zero_mem_weightedOrthKer`.
- `Matrix.weightedOrthProjMatrix`, `Matrix.weightedOrthProjMatrix_def`, `Matrix.weightedOrthProj`,
  `Matrix.weightedOrthProj_def`, `Matrix.weightedOrthProj_apply`, `Matrix.weightedKerProj`,
  `Matrix.weightedKerProj_def`, `Matrix.weightedKerProj_apply`,
  `Matrix.weightedOrthProj_add_weightedKerProj`, `Matrix.mulVec_weightedOrthProj_eq`,
  `Matrix.weightedKerProj_mem_ker`, `Matrix.weightedOrthProj_mem_weightedOrthKer`,
  `Matrix.dotProduct_mulVec_weightedOrthProj_add_weightedKerProj`, `Matrix.weightedOrthProj_idem`,
  `Matrix.weightedOrthProj_eq_self_of_mem_weightedOrthKer`,
  `Matrix.weightedOrthProj_ne_zero_of_mem_weightedOrthKer`.
- `Matrix.algInfSup`, `Matrix.algInfSup_def`, `Matrix.genInfSupEigSet`,
  `Matrix.genInfSupEigSet_def`, `Matrix.mem_genInfSupEigSet_iff`, `Matrix.genInfSupRayleighSet`,
  `Matrix.genInfSupRayleighSet_def`, `Matrix.mem_genInfSupRayleighSet_iff`,
  `Matrix.algInfSup_pos`, `Matrix.algInfSup_sq_eq_minEigenvalue`,
  `Matrix.algInfSup_sq_mem_genInfSupEigSet`, `Matrix.algInfSup_sq_le_of_mem_genInfSupEigSet`,
  `Matrix.sInf_genInfSupEigSet_eq_algInfSup_sq`, `Matrix.algInfSup_sq_mem_genInfSupRayleighSet`,
  `Matrix.algInfSup_sq_le_of_mem_genInfSupRayleighSet`,
  `Matrix.sInf_genInfSupRayleighSet_eq_algInfSup_sq`,
  `Matrix.algInfSup_sq_mul_le_of_mem_weightedOrthKer`,
  `Matrix.le_algInfSup_of_forall_exists`, `Matrix.algInfSup_smul_right`.
- `Matrix.inner_starProjection_eq_dotProduct_inv_gramMass`,
  `Matrix.inner_starProjection_family_eq_transpose_mul_inv_mul`,
  `Matrix.gramMass_eq_fluctuation_add_proj`.
- `Matrix.exists_malkus_fin_two_witness`, `Matrix.exists_gramMass_projection_witness`.

## References

* Disha Hegde, Marvin Pförtner, Jon Cockayne, *Affine Tracing: A New Paradigm for Probabilistic
  Linear Solvers*, arXiv:2605.10566 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped MatrixOrder RealInnerProductSpace

namespace Matrix

/-! ### Private Real Quadratic-Form Helpers -/

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {T : Matrix n n ℝ}
    (hT : T.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (T *ᵥ x) := by
  simpa only [star_trivial] using hT.dotProduct_mulVec_nonneg x

private lemma posDef_quad_pos {n : Type*} [Fintype n] {T : Matrix n n ℝ}
    (hT : T.PosDef) {x : n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ (T *ᵥ x) := by
  simpa only [star_trivial] using hT.dotProduct_mulVec_pos hx

private lemma posDef_mul_inv {n : Type*} [Fintype n] [DecidableEq n] {T : Matrix n n ℝ}
    (hT : T.PosDef) : T * T⁻¹ = 1 :=
  Matrix.mul_nonsing_inv T (T.isUnit_iff_isUnit_det.mp hT.isUnit)

private lemma posDef_inv_mul {n : Type*} [Fintype n] [DecidableEq n] {T : Matrix n n ℝ}
    (hT : T.PosDef) : T⁻¹ * T = 1 :=
  Matrix.nonsing_inv_mul T (T.isUnit_iff_isUnit_det.mp hT.isUnit)

private lemma posSemidef_quad_expand {n : Type*} [Fintype n] {T : Matrix n n ℝ}
    (hT : T.PosSemidef) (x y : n → ℝ) (t : ℝ) :
    (x + t • y) ⬝ᵥ (T *ᵥ (x + t • y)) =
      x ⬝ᵥ (T *ᵥ x) + 2 * t * (y ⬝ᵥ (T *ᵥ x)) + t ^ 2 * (y ⬝ᵥ (T *ᵥ y)) := by
  have hsym : x ⬝ᵥ (T *ᵥ y) = y ⬝ᵥ (T *ᵥ x) := hT.isHermitian.isSymm.dotProduct_mulVec_comm
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hsym]; ring

private lemma posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero {n : Type*} [Fintype n]
    {T : Matrix n n ℝ} (hT : T.PosSemidef) {v : n → ℝ} (hv : v ⬝ᵥ (T *ᵥ v) = 0) :
    T *ᵥ v = 0 := by
  set w := T *ᵥ v; set a := w ⬝ᵥ w; set b := w ⬝ᵥ (T *ᵥ w)
  have ha : 0 ≤ a := by simpa only [star_trivial] using dotProduct_star_self_nonneg w
  have hb : 0 ≤ b := posSemidef_quad_nonneg hT w
  have hq := posSemidef_quad_nonneg hT (v + (-(a / (b + 1))) • w)
  rw [posSemidef_quad_expand hT v w (-(a / (b + 1))), hv, zero_add] at hq
  have ha0 : a = 0 := by
    by_contra hne
    have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
    have hb1 : 0 < b + 1 := by linarith
    have heq : 2 * -(a / (b + 1)) * a + (-(a / (b + 1))) ^ 2 * b =
        -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by field_simp [hb1.ne']; ring
    have hneg : 2 * -(a / (b + 1)) * a + (-(a / (b + 1))) ^ 2 * b < 0 := by
      rw [heq]; exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hb1)
    linarith
  exact dotProduct_star_self_eq_zero.mp (by simpa only [star_trivial] using ha0)

private lemma posSemidef_cauchy_schwarz {n : Type*} [Fintype n] {T : Matrix n n ℝ}
    (hT : T.PosSemidef) (x y : n → ℝ) :
    (x ⬝ᵥ (T *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (T *ᵥ x)) * (y ⬝ᵥ (T *ᵥ y)) := by
  set a := x ⬝ᵥ (T *ᵥ x); set b := y ⬝ᵥ (T *ᵥ x); set c := y ⬝ᵥ (T *ᵥ y)
  have hsym : x ⬝ᵥ (T *ᵥ y) = b := hT.isHermitian.isSymm.dotProduct_mulVec_comm
  rw [hsym]
  rcases (posSemidef_quad_nonneg hT y).eq_or_lt with hc0 | hcpos
  · have hTy := posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hT hc0.symm
    have hb0 : b = 0 := by rw [← hsym, hTy, dotProduct_zero]
    rw [hb0, zero_pow two_ne_zero]
    exact mul_nonneg (posSemidef_quad_nonneg hT x) (posSemidef_quad_nonneg hT y)
  · have hq := posSemidef_quad_nonneg hT (x + (-(b / c)) • y)
    rw [posSemidef_quad_expand hT x y (-(b / c))] at hq
    have hmul : 0 ≤ c * (a + 2 * -(b / c) * b + (-(b / c)) ^ 2 * c) := mul_nonneg hcpos.le hq
    have heq : c * (a + 2 * -(b / c) * b + (-(b / c)) ^ 2 * c) = a * c - b ^ 2 := by
      have hcne : c ≠ 0 := hcpos.ne'; field_simp [hcne]; ring
    linarith

private lemma posSemidef_dotProduct_mulVec_le_sqrt {n : Type*} [Fintype n] {T : Matrix n n ℝ}
    (hT : T.PosSemidef) (x y : n → ℝ) :
    x ⬝ᵥ (T *ᵥ y) ≤ Real.sqrt (x ⬝ᵥ (T *ᵥ x)) * Real.sqrt (y ⬝ᵥ (T *ᵥ y)) := by
  rw [← Real.sqrt_mul (posSemidef_quad_nonneg hT x)]
  calc x ⬝ᵥ (T *ᵥ y) ≤ |x ⬝ᵥ (T *ᵥ y)| := le_abs_self _
    _ = Real.sqrt ((x ⬝ᵥ (T *ᵥ y)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((x ⬝ᵥ (T *ᵥ x)) * (y ⬝ᵥ (T *ᵥ y))) :=
      Real.sqrt_le_sqrt (posSemidef_cauchy_schwarz hT x y)

private lemma isUnit_mulVec_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) {x : n → ℝ} : A *ᵥ x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, mulVec_zero]⟩
  obtain ⟨u, rfl⟩ := hA
  calc x = ((↑u⁻¹ : Matrix n n ℝ) * (↑u : Matrix n n ℝ)) *ᵥ x := by rw [Units.inv_mul, one_mulVec]
    _ = (↑u⁻¹ : Matrix n n ℝ) *ᵥ ((↑u : Matrix n n ℝ) *ᵥ x) := (mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hx, mulVec_zero]

private lemma exists_ne_zero_of_nonempty (m : Type*) [Nonempty m] : ∃ μ : m → ℝ, μ ≠ 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  exact ⟨fun _ ↦ 1, fun h0 ↦ by have := congrFun h0 i₀; norm_num at this⟩

/-! ### 1. Weighted Orthogonal Complement of `ker(C)` -/

section WeightedOrthKer

variable {m n : Type*}

/-- The `T`-orthogonal complement of `ker(C)`: all vectors `v : n → ℝ` satisfying
`u ⬝ᵥ (T *ᵥ v) = 0` whenever `C *ᵥ u = 0`. -/
def weightedOrthKer [Fintype n] (C : Matrix m n ℝ) (T : Matrix n n ℝ) : Submodule ℝ (n → ℝ) where
  carrier := {v : n → ℝ | ∀ u : n → ℝ, C *ᵥ u = 0 → u ⬝ᵥ (T *ᵥ v) = 0}
  add_mem' {v₁ v₂} hv₁ hv₂ u hu := by
    rw [mulVec_add, dotProduct_add, hv₁ u hu, hv₂ u hu, add_zero]
  zero_mem' u _ := by rw [mulVec_zero, dotProduct_zero]
  smul_mem' r {v} hv u hu := by
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul, hv u hu, mul_zero]

/-- Definitional carrier formula for `Matrix.weightedOrthKer`. -/
theorem weightedOrthKer_def [Fintype n] (C : Matrix m n ℝ) (T : Matrix n n ℝ) :
    (weightedOrthKer C T : Set (n → ℝ)) =
      {v : n → ℝ | ∀ u : n → ℝ, C *ᵥ u = 0 → u ⬝ᵥ (T *ᵥ v) = 0} := by rfl

@[simp, grind =]
theorem mem_weightedOrthKer_iff [Fintype n] (C : Matrix m n ℝ) (T : Matrix n n ℝ) {v : n → ℝ} :
    v ∈ weightedOrthKer C T ↔ ∀ u : n → ℝ, C *ᵥ u = 0 → u ⬝ᵥ (T *ᵥ v) = 0 := by rfl

/-- If `T` is positive semidefinite and `ker(T) ∩ ker(C) = {0}`, then `weightedOrthKer C T` meets
`ker(C)` trivially. -/
theorem weightedOrthKer_inf_ker_eq_bot [Fintype n] {C : Matrix m n ℝ} {T : Matrix n n ℝ}
    (hT : T.PosSemidef) (hker : ∀ x : n → ℝ, T *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) :
    weightedOrthKer C T ⊓ LinearMap.ker C.mulVecLin = ⊥ := by
  rw [eq_bot_iff]
  intro v ⟨hv_orth, hv_ker⟩
  have hTv := posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hT (hv_orth v hv_ker)
  exact (Submodule.mem_bot ℝ).mpr (hker v hTv hv_ker)

private lemma finrank_range_mulVecLin_of_hasFullRowRank [Fintype m] [Fintype n]
    {C : Matrix m n ℝ} (hC : C.HasFullRowRank) :
    Module.finrank ℝ (LinearMap.range C.mulVecLin) = Fintype.card m := by
  rw [LinearMap.range_eq_top.mpr (hasFullRowRank_def C |>.mp hC), finrank_top, Module.finrank_pi]

private lemma card_le_finrank_weightedOrthKer [Fintype m] [Fintype n] {C : Matrix m n ℝ}
    {T : Matrix n n ℝ} (hC : C.HasFullRowRank) :
    Fintype.card m ≤ Module.finrank ℝ (weightedOrthKer C T) := by
  let φ : (n → ℝ) →ₗ[ℝ] (LinearMap.ker C.mulVecLin →ₗ[ℝ] ℝ) :=
    { toFun := fun v ↦
        { toFun := fun u ↦ u.val ⬝ᵥ (T *ᵥ v)
          map_add' := fun u₁ u₂ ↦ by simp [add_dotProduct]
          map_smul' := fun r u ↦ by simp [smul_dotProduct] }
      map_add' := fun v₁ v₂ ↦ by ext u; simp [mulVec_add, dotProduct_add]
      map_smul' := fun r v ↦ by ext u; simp [mulVec_smul, dotProduct_smul] }
  have hker_eq : LinearMap.ker φ = weightedOrthKer C T := by
    ext v
    simp only [LinearMap.mem_ker, mem_weightedOrthKer_iff, LinearMap.ext_iff, LinearMap.zero_apply,
      Subtype.forall]; rfl
  have hrn_φ := LinearMap.finrank_range_add_finrank_ker φ
  have hrn_C := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  have hfin_range_C := finrank_range_mulVecLin_of_hasFullRowRank hC
  have hfin_range_φ : Module.finrank ℝ (LinearMap.range φ) ≤
      Module.finrank ℝ (LinearMap.ker C.mulVecLin) :=
    calc Module.finrank ℝ (LinearMap.range φ)
        ≤ Module.finrank ℝ (LinearMap.ker C.mulVecLin →ₗ[ℝ] ℝ) := Submodule.finrank_le _
      _ = Module.finrank ℝ (LinearMap.ker C.mulVecLin) * Module.finrank ℝ ℝ :=
          Module.finrank_linearMap ℝ ℝ _ ℝ
      _ = Module.finrank ℝ (LinearMap.ker C.mulVecLin) := by rw [Module.finrank_self, mul_one]
  rw [hker_eq] at hrn_φ; omega

/-- Dimension formula for `weightedOrthKer C T`: when `C` has full row rank, `T` is positive
semidefinite, and `ker(T) ∩ ker(C) = {0}`, `finrank ℝ (weightedOrthKer C T) = Fintype.card m`. -/
theorem finrank_weightedOrthKer [Fintype m] [Fintype n] {C : Matrix m n ℝ} {T : Matrix n n ℝ}
    (hC : C.HasFullRowRank) (hT : T.PosSemidef)
    (hker : ∀ x : n → ℝ, T *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) :
    Module.finrank ℝ (weightedOrthKer C T) = Fintype.card m := by
  have hge := card_le_finrank_weightedOrthKer (T := T) hC
  have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq
    (weightedOrthKer C T) (LinearMap.ker C.mulVecLin)
  rw [weightedOrthKer_inf_ker_eq_bot hT hker, finrank_bot, add_zero] at hsup_inf
  have hle_top : Module.finrank ℝ ↥(weightedOrthKer C T ⊔ LinearMap.ker C.mulVecLin) ≤
      Module.finrank ℝ (n → ℝ) := Submodule.finrank_le _
  have hrn_C := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  have hfin_range_C := finrank_range_mulVecLin_of_hasFullRowRank hC
  omega

/-- Direct-sum decomposition: when `C` has full row rank, `T` is positive semidefinite, and
`ker(T) ∩ ker(C) = {0}`, `weightedOrthKer C T ⊔ ker(C) = ⊤`. -/
theorem weightedOrthKer_sup_ker_eq_top [Finite m] [Fintype n] {C : Matrix m n ℝ}
    {T : Matrix n n ℝ} (hC : C.HasFullRowRank) (hT : T.PosSemidef)
    (hker : ∀ x : n → ℝ, T *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) :
    weightedOrthKer C T ⊔ LinearMap.ker C.mulVecLin = ⊤ := by
  have := Fintype.ofFinite m
  apply Submodule.eq_top_of_finrank_eq
  have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq
    (weightedOrthKer C T) (LinearMap.ker C.mulVecLin)
  rw [weightedOrthKer_inf_ker_eq_bot hT hker, finrank_bot, add_zero,
    finrank_weightedOrthKer hC hT hker] at hsup_inf
  have hrn_C := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  have hfin_range_C := finrank_range_mulVecLin_of_hasFullRowRank hC
  omega

/-- Existence of a nonzero vector in `weightedOrthKer C T` when `m` is nonempty and finite, `C` has
full row rank, `T` is positive semidefinite, and `ker(T) ∩ ker(C) = {0}`. -/
theorem exists_ne_zero_mem_weightedOrthKer [Finite m] [Nonempty m] [Fintype n]
    {C : Matrix m n ℝ} {T : Matrix n n ℝ} (hC : C.HasFullRowRank) (hT : T.PosSemidef)
    (hker : ∀ x : n → ℝ, T *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) :
    ∃ v ∈ weightedOrthKer C T, v ≠ 0 := by
  have := Fintype.ofFinite m
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro hbot
  have hfin := finrank_weightedOrthKer hC hT hker
  rw [hbot, finrank_bot] at hfin
  exact Fintype.card_ne_zero hfin.symm

end WeightedOrthKer

/-! ### 2. Explicit SPD `T`-Orthogonal Projections -/

section WeightedOrthProj

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Matrix of the `T`-orthogonal projection onto `weightedOrthKer C T`:
`P = T⁻¹ * Cᵀ * (C * T⁻¹ * Cᵀ)⁻¹ * C`. -/
noncomputable def weightedOrthProjMatrix (C : Matrix m n ℝ) (T : Matrix n n ℝ) : Matrix n n ℝ :=
  T⁻¹ * Cᵀ * (C * T⁻¹ * Cᵀ)⁻¹ * C

/-- Definitional unfolding of `Matrix.weightedOrthProjMatrix`. -/
theorem weightedOrthProjMatrix_def (C : Matrix m n ℝ) (T : Matrix n n ℝ) :
    weightedOrthProjMatrix C T = T⁻¹ * Cᵀ * (C * T⁻¹ * Cᵀ)⁻¹ * C := by rfl

/-- Linear map of the `T`-orthogonal projection onto `weightedOrthKer C T`. -/
noncomputable def weightedOrthProj (C : Matrix m n ℝ) (T : Matrix n n ℝ) :
    (n → ℝ) →ₗ[ℝ] (n → ℝ) :=
  (weightedOrthProjMatrix C T).mulVecLin

/-- Definitional unfolding of `Matrix.weightedOrthProj`. -/
theorem weightedOrthProj_def (C : Matrix m n ℝ) (T : Matrix n n ℝ) :
    weightedOrthProj C T = (weightedOrthProjMatrix C T).mulVecLin := by rfl

@[simp, grind =]
theorem weightedOrthProj_apply (C : Matrix m n ℝ) (T : Matrix n n ℝ) (v : n → ℝ) :
    weightedOrthProj C T v = weightedOrthProjMatrix C T *ᵥ v := by rfl

/-- Linear map of the complementary `T`-orthogonal projection onto `ker(C)`: `I - P`. -/
noncomputable def weightedKerProj (C : Matrix m n ℝ) (T : Matrix n n ℝ) :
    (n → ℝ) →ₗ[ℝ] (n → ℝ) :=
  LinearMap.id - weightedOrthProj C T

/-- Definitional unfolding of `Matrix.weightedKerProj`. -/
theorem weightedKerProj_def (C : Matrix m n ℝ) (T : Matrix n n ℝ) :
    weightedKerProj C T = LinearMap.id - weightedOrthProj C T := by rfl

@[simp, grind =]
theorem weightedKerProj_apply (C : Matrix m n ℝ) (T : Matrix n n ℝ) (v : n → ℝ) :
    weightedKerProj C T v = v - weightedOrthProj C T v := by rfl

/-- Complementary splitting identity `P v + (I - P) v = v`. -/
theorem weightedOrthProj_add_weightedKerProj (C : Matrix m n ℝ) (T : Matrix n n ℝ) (v : n → ℝ) :
    weightedOrthProj C T v + weightedKerProj C T v = v := by
  rw [weightedKerProj_apply, add_sub_cancel]

/-- The `T`-orthogonal projection preserves the constraint image: `C *ᵥ (P v) = C *ᵥ v`. -/
theorem mulVec_weightedOrthProj_eq {C : Matrix m n ℝ} {T : Matrix n n ℝ}
    (hC : C.HasFullRowRank) (hT : T.PosDef) (v : n → ℝ) :
    C *ᵥ weightedOrthProj C T v = C *ᵥ v := by
  rw [weightedOrthProj_apply, weightedOrthProjMatrix_def, mulVec_mulVec,
    show C * (T⁻¹ * Cᵀ * (C * T⁻¹ * Cᵀ)⁻¹ * C) =
      ((C * T⁻¹ * Cᵀ) * (C * T⁻¹ * Cᵀ)⁻¹) * C by simp only [Matrix.mul_assoc],
    posDef_mul_inv (hC.posDef_mul_inv_mul_transpose hT), Matrix.one_mul]

/-- The complementary projection maps every vector into `ker(C)`. -/
theorem weightedKerProj_mem_ker {C : Matrix m n ℝ} {T : Matrix n n ℝ}
    (hC : C.HasFullRowRank) (hT : T.PosDef) (v : n → ℝ) :
    C *ᵥ weightedKerProj C T v = 0 := by
  rw [weightedKerProj_apply, mulVec_sub, mulVec_weightedOrthProj_eq hC hT, sub_self]

/-- The `T`-orthogonal projection maps every vector into `weightedOrthKer C T`. -/
theorem weightedOrthProj_mem_weightedOrthKer {C : Matrix m n ℝ} {T : Matrix n n ℝ}
    (hT : T.PosDef) (v : n → ℝ) :
    weightedOrthProj C T v ∈ weightedOrthKer C T := by
  intro u hu
  rw [weightedOrthProj_apply, weightedOrthProjMatrix_def, mulVec_mulVec,
    show T * (T⁻¹ * Cᵀ * (C * T⁻¹ * Cᵀ)⁻¹ * C) =
      (T * T⁻¹) * (Cᵀ * ((C * T⁻¹ * Cᵀ)⁻¹ * C)) by simp only [Matrix.mul_assoc],
    posDef_mul_inv hT, Matrix.one_mul, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hu,
    zero_dotProduct]

/-- `T`-Pythagorean decomposition:
`v ⬝ᵥ (T *ᵥ v) = (P v) ⬝ᵥ (T *ᵥ (P v)) + ((I - P) v) ⬝ᵥ (T *ᵥ ((I - P) v))`. -/
theorem dotProduct_mulVec_weightedOrthProj_add_weightedKerProj {C : Matrix m n ℝ}
    {T : Matrix n n ℝ} (hC : C.HasFullRowRank) (hT : T.PosDef) (v : n → ℝ) :
    v ⬝ᵥ (T *ᵥ v) =
      weightedOrthProj C T v ⬝ᵥ (T *ᵥ weightedOrthProj C T v) +
        weightedKerProj C T v ⬝ᵥ (T *ᵥ weightedKerProj C T v) := by
  set p := weightedOrthProj C T v; set q := weightedKerProj C T v
  have hqp : q ⬝ᵥ (T *ᵥ p) = 0 :=
    weightedOrthProj_mem_weightedOrthKer hT v q (weightedKerProj_mem_ker hC hT v)
  have hpq : p ⬝ᵥ (T *ᵥ q) = 0 := by rw [hT.isHermitian.isSymm.dotProduct_mulVec_comm, hqp]
  conv_lhs => rw [← weightedOrthProj_add_weightedKerProj C T v]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hpq, hqp]; ring

/-- Idempotence of the `T`-orthogonal projection: `P (P v) = P v`. -/
theorem weightedOrthProj_idem {C : Matrix m n ℝ} {T : Matrix n n ℝ}
    (hC : C.HasFullRowRank) (hT : T.PosDef) (v : n → ℝ) :
    weightedOrthProj C T (weightedOrthProj C T v) = weightedOrthProj C T v := by
  rw [weightedOrthProj_apply, weightedOrthProjMatrix_def, ← mulVec_mulVec,
    mulVec_weightedOrthProj_eq hC hT, mulVec_mulVec]; rfl

/-- Every vector in `weightedOrthKer C T` is fixed by the `T`-orthogonal projection. -/
theorem weightedOrthProj_eq_self_of_mem_weightedOrthKer {C : Matrix m n ℝ} {T : Matrix n n ℝ}
    (hC : C.HasFullRowRank) (hT : T.PosDef) {v : n → ℝ} (hv : v ∈ weightedOrthKer C T) :
    weightedOrthProj C T v = v := by
  have hmem : weightedKerProj C T v ∈ weightedOrthKer C T ⊓ LinearMap.ker C.mulVecLin :=
    ⟨(weightedOrthKer C T).sub_mem hv (weightedOrthProj_mem_weightedOrthKer hT v),
      weightedKerProj_mem_ker hC hT v⟩
  rw [weightedOrthKer_inf_ker_eq_bot hT.posSemidef fun _ hx _ ↦
    (isUnit_mulVec_eq_zero_iff hT.isUnit).mp hx] at hmem
  exact (sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp hmem)).symm

/-- Non-vanishing of the `T`-orthogonal projection on nonzero elements of `weightedOrthKer C A`
whenever `A` is positive semidefinite with `ker(A) ∩ ker(C) = {0}`. -/
theorem weightedOrthProj_ne_zero_of_mem_weightedOrthKer {C : Matrix m n ℝ} {T A : Matrix n n ℝ}
    (hC : C.HasFullRowRank) (hT : T.PosDef) (hA : A.PosSemidef)
    (hker : ∀ x : n → ℝ, A *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) {v : n → ℝ}
    (hv_mem : v ∈ weightedOrthKer C A) (hv_ne : v ≠ 0) :
    weightedOrthProj C T v ≠ 0 := by
  intro h0
  have hCv : C *ᵥ v = 0 := by rw [← mulVec_weightedOrthProj_eq hC hT v, h0, mulVec_zero]
  have hmem : v ∈ weightedOrthKer C A ⊓ LinearMap.ker C.mulVecLin := ⟨hv_mem, hCv⟩
  rw [weightedOrthKer_inf_ker_eq_bot hA hker] at hmem
  exact hv_ne ((Submodule.mem_bot ℝ).mp hmem)

end WeightedOrthProj

/-! ### 3. Malkus's Generalized Eigenvalue Characterization of the Algebraic Inf–Sup Constant -/

section MalkusDefs

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The algebraic discrete inf–sup (Babuška–Brezzi) constant of a constraint matrix
`C : Matrix m n ℝ` with respect to primal metric `T : Matrix n n ℝ` and dual metric
`W : Matrix m m ℝ`:
`inf_{μ ≠ 0} sup_{v ≠ 0} (v ⬝ᵥ (Cᵀ *ᵥ μ)) / (√(v ⬝ᵥ (T *ᵥ v)) * √(μ ⬝ᵥ (W *ᵥ μ)))`. -/
noncomputable def algInfSup (C : Matrix m n ℝ) (T : Matrix n n ℝ) (W : Matrix m m ℝ) : ℝ :=
  sInf (Set.range fun μ : {μ : m → ℝ // μ ≠ 0} ↦
    sSup (Set.range fun v : {v : n → ℝ // v ≠ 0} ↦
      (v.val ⬝ᵥ (Cᵀ *ᵥ μ.val)) /
        (Real.sqrt (v.val ⬝ᵥ (T *ᵥ v.val)) * Real.sqrt (μ.val ⬝ᵥ (W *ᵥ μ.val)))))

/-- Definitional unfolding of `Matrix.algInfSup`. -/
theorem algInfSup_def (C : Matrix m n ℝ) (T : Matrix n n ℝ) (W : Matrix m m ℝ) :
    algInfSup C T W =
      sInf (Set.range fun μ : {μ : m → ℝ // μ ≠ 0} ↦
        sSup (Set.range fun v : {v : n → ℝ // v ≠ 0} ↦
          (v.val ⬝ᵥ (Cᵀ *ᵥ μ.val)) /
            (Real.sqrt (v.val ⬝ᵥ (T *ᵥ v.val)) * Real.sqrt (μ.val ⬝ᵥ (W *ᵥ μ.val))))) := by rfl

/-- The set of strictly positive generalized eigenvalues `ν > 0` of the Malkus pencil
`(Cᵀ * W⁻¹ * C) *ᵥ v = ν • (T *ᵥ v)` with nonzero eigenvector `v`. -/
def genInfSupEigSet [DecidableEq m] (C : Matrix m n ℝ) (T : Matrix n n ℝ) (W : Matrix m m ℝ) :
    Set ℝ :=
  {ν : ℝ | 0 < ν ∧ ∃ v : n → ℝ, v ≠ 0 ∧ (Cᵀ * W⁻¹ * C) *ᵥ v = ν • (T *ᵥ v)}

/-- Definitional unfolding of `Matrix.genInfSupEigSet`. -/
theorem genInfSupEigSet_def [DecidableEq m] (C : Matrix m n ℝ) (T : Matrix n n ℝ)
    (W : Matrix m m ℝ) :
    genInfSupEigSet C T W =
      {ν : ℝ | 0 < ν ∧ ∃ v : n → ℝ, v ≠ 0 ∧ (Cᵀ * W⁻¹ * C) *ᵥ v = ν • (T *ᵥ v)} := by rfl

@[simp, grind =]
theorem mem_genInfSupEigSet_iff [DecidableEq m] (C : Matrix m n ℝ) (T : Matrix n n ℝ)
    (W : Matrix m m ℝ) {ν : ℝ} :
    ν ∈ genInfSupEigSet C T W ↔
      0 < ν ∧ ∃ v : n → ℝ, v ≠ 0 ∧ (Cᵀ * W⁻¹ * C) *ᵥ v = ν • (T *ᵥ v) := by rfl

/-- The set of generalized Rayleigh quotients `(v ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v)) / (v ⬝ᵥ (T *ᵥ v))`
evaluated over nonzero vectors `v ∈ weightedOrthKer C T`. -/
def genInfSupRayleighSet [DecidableEq m] (C : Matrix m n ℝ) (T : Matrix n n ℝ)
    (W : Matrix m m ℝ) : Set ℝ :=
  {r : ℝ | ∃ v ∈ weightedOrthKer C T, v ≠ 0 ∧
      r = (v ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v)) / (v ⬝ᵥ (T *ᵥ v))}

/-- Definitional unfolding of `Matrix.genInfSupRayleighSet`. -/
theorem genInfSupRayleighSet_def [DecidableEq m] (C : Matrix m n ℝ) (T : Matrix n n ℝ)
    (W : Matrix m m ℝ) :
    genInfSupRayleighSet C T W =
      {r : ℝ | ∃ v ∈ weightedOrthKer C T, v ≠ 0 ∧
          r = (v ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v)) / (v ⬝ᵥ (T *ᵥ v))} := by rfl

@[simp, grind =]
theorem mem_genInfSupRayleighSet_iff [DecidableEq m] (C : Matrix m n ℝ) (T : Matrix n n ℝ)
    (W : Matrix m m ℝ) {r : ℝ} :
    r ∈ genInfSupRayleighSet C T W ↔
      ∃ v ∈ weightedOrthKer C T, v ≠ 0 ∧
        r = (v ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v)) / (v ⬝ᵥ (T *ᵥ v)) := by rfl

/-- Scaling law in the dual metric `W`: for every `c > 0`,
`algInfSup C T (c • W) = (Real.sqrt c)⁻¹ * algInfSup C T W`. -/
theorem algInfSup_smul_right (C : Matrix m n ℝ) (T : Matrix n n ℝ) (W : Matrix m m ℝ) {c : ℝ}
    (hc : 0 < c) :
    algInfSup C T (c • W) = (Real.sqrt c)⁻¹ * algInfSup C T W := by
  have ha : 0 ≤ (Real.sqrt c)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg c)
  let q (M : Matrix m m ℝ) (μ : {μ : m → ℝ // μ ≠ 0}) (v : {v : n → ℝ // v ≠ 0}) : ℝ :=
    (v.val ⬝ᵥ (Cᵀ *ᵥ μ.val)) / (Real.sqrt (v.val ⬝ᵥ (T *ᵥ v.val)) * Real.sqrt (μ.val ⬝ᵥ
      (M *ᵥ μ.val)))
  have hq : ∀ μ v, q (c • W) μ v = (Real.sqrt c)⁻¹ * q W μ v := fun μ v ↦ by
    dsimp only [q]
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Real.sqrt_mul hc.le,
      div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]; ring
  change sInf (Set.range fun μ ↦ sSup (Set.range (q (c • W) μ))) =
    (Real.sqrt c)⁻¹ * sInf (Set.range fun μ ↦ sSup (Set.range (q W μ)))
  have houter : (fun μ ↦ sSup (Set.range (q (c • W) μ))) =
      fun μ ↦ (Real.sqrt c)⁻¹ * sSup (Set.range (q W μ)) := by
    ext μ
    rw [show q (c • W) μ = fun v ↦ (Real.sqrt c)⁻¹ * q W μ v from funext (hq μ)]
    exact (Real.mul_iSup_of_nonneg ha _).symm
  rw [houter]
  exact (Real.mul_iInf_of_nonneg ha _).symm

end MalkusDefs

section MalkusTheorems

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma infSup_quot_le_sqrt_div [DecidableEq n]
    {C : Matrix m n ℝ} {T : Matrix n n ℝ} {W : Matrix m m ℝ}
    (hT : T.PosDef) (hW : W.PosDef) {μ : m → ℝ} (hμ : μ ≠ 0) {v : n → ℝ} (hv : v ≠ 0) :
    (v ⬝ᵥ (Cᵀ *ᵥ μ)) / (Real.sqrt (v ⬝ᵥ (T *ᵥ v)) * Real.sqrt (μ ⬝ᵥ (W *ᵥ μ))) ≤
      Real.sqrt ((T⁻¹ *ᵥ (Cᵀ *ᵥ μ)) ⬝ᵥ (T *ᵥ (T⁻¹ *ᵥ (Cᵀ *ᵥ μ)))) /
        Real.sqrt (μ ⬝ᵥ (W *ᵥ μ)) := by
  have hsqrtW := Real.sqrt_pos.mpr (posDef_quad_pos hW hμ)
  have hsqrtv := Real.sqrt_pos.mpr (posDef_quad_pos hT hv)
  rw [div_le_div_iff₀ (mul_pos hsqrtv hsqrtW) hsqrtW]
  have hcs := posSemidef_dotProduct_mulVec_le_sqrt hT.posSemidef v (T⁻¹ *ᵥ (Cᵀ *ᵥ μ))
  conv_lhs at hcs => rw [mulVec_mulVec, posDef_mul_inv hT, one_mulVec]
  nlinarith

private lemma inner_sSup_eq_sqrt_schur_div [DecidableEq n]
    {C : Matrix m n ℝ} {T : Matrix n n ℝ} {W : Matrix m m ℝ}
    (hC : C.HasFullRowRank) (hT : T.PosDef) (hW : W.PosDef) {μ : m → ℝ} (hμ : μ ≠ 0) :
    sSup (Set.range fun v : {v : n → ℝ // v ≠ 0} ↦
        (v.val ⬝ᵥ (Cᵀ *ᵥ μ)) /
          (Real.sqrt (v.val ⬝ᵥ (T *ᵥ v.val)) * Real.sqrt (μ ⬝ᵥ (W *ᵥ μ)))) =
      Real.sqrt ((μ ⬝ᵥ ((C * T⁻¹ * Cᵀ) *ᵥ μ)) / (μ ⬝ᵥ (W *ᵥ μ))) := by
  have hSpos := posDef_quad_pos (hC.posDef_mul_inv_mul_transpose hT) hμ
  have hsqrtW := Real.sqrt_pos.mpr (posDef_quad_pos hW hμ)
  set v₀ : n → ℝ := T⁻¹ *ᵥ (Cᵀ *ᵥ μ)
  have hTv₀ : T *ᵥ v₀ = Cᵀ *ᵥ μ := by rw [mulVec_mulVec, posDef_mul_inv hT, one_mulVec]
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦
    hμ (hC.transpose_mulVec_eq_zero_iff.mp (by rw [← hTv₀, h0, mulVec_zero]))
  have hv₀_quad : v₀ ⬝ᵥ (T *ᵥ v₀) = μ ⬝ᵥ ((C * T⁻¹ * Cᵀ) *ᵥ μ) := by
    calc v₀ ⬝ᵥ (T *ᵥ v₀)
        = (Cᵀ *ᵥ μ) ⬝ᵥ (T⁻¹ *ᵥ (Cᵀ *ᵥ μ)) := by rw [hTv₀, dotProduct_comm]
      _ = (μ ᵥ* C) ⬝ᵥ (T⁻¹ *ᵥ (Cᵀ *ᵥ μ)) := by rw [mulVec_transpose]
      _ = μ ⬝ᵥ ((C * T⁻¹ * Cᵀ) *ᵥ μ) := by
        rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hv₀_val :
      (v₀ ⬝ᵥ (Cᵀ *ᵥ μ)) / (Real.sqrt (v₀ ⬝ᵥ (T *ᵥ v₀)) * Real.sqrt (μ ⬝ᵥ (W *ᵥ μ))) =
        Real.sqrt ((μ ⬝ᵥ ((C * T⁻¹ * Cᵀ) *ᵥ μ)) / (μ ⬝ᵥ (W *ᵥ μ))) := by
    rw [← hTv₀, hv₀_quad, Real.sqrt_div hSpos.le]
    have hsqrtS := Real.sqrt_pos.mpr hSpos; have hsq := Real.mul_self_sqrt hSpos.le
    field_simp [hsqrtS.ne', hsqrtW.ne']; linarith
  have hub : ∀ v : {v : n → ℝ // v ≠ 0},
      (v.val ⬝ᵥ (Cᵀ *ᵥ μ)) / (Real.sqrt (v.val ⬝ᵥ (T *ᵥ v.val)) * Real.sqrt (μ ⬝ᵥ (W *ᵥ μ))) ≤
        Real.sqrt ((μ ⬝ᵥ ((C * T⁻¹ * Cᵀ) *ᵥ μ)) / (μ ⬝ᵥ (W *ᵥ μ))) := fun ⟨v, hv⟩ ↦ by
    rw [Real.sqrt_div hSpos.le, ← hv₀_quad]; exact infSup_quot_le_sqrt_div hT hW hμ hv
  refine le_antisymm (csSup_le ⟨_, ⟨⟨v₀, hv₀_ne⟩, rfl⟩⟩ fun _ ⟨v, h⟩ ↦ h ▸ hub v) ?_
  rw [← hv₀_val]
  exact le_csSup ⟨Real.sqrt ((μ ⬝ᵥ ((C * T⁻¹ * Cᵀ) *ᵥ μ)) / (μ ⬝ᵥ (W *ᵥ μ))),
    fun _ ⟨v, h⟩ ↦ h ▸ hub v⟩ ⟨⟨v₀, hv₀_ne⟩, rfl⟩

private lemma dotProduct_normSchur_sqrt [DecidableEq m] [DecidableEq n]
    {C : Matrix m n ℝ} {T : Matrix n n ℝ} {W : Matrix m m ℝ} (hW : W.PosDef) (μ : m → ℝ) :
    (CFC.sqrt W *ᵥ μ) ⬝ᵥ (CFC.sqrt W *ᵥ μ) = μ ⬝ᵥ (W *ᵥ μ) ∧
      (CFC.sqrt W *ᵥ μ) ⬝ᵥ
          ((hW.invSqrt * (C * T⁻¹ * Cᵀ) * hW.invSqrt) *ᵥ (CFC.sqrt W *ᵥ μ)) =
        μ ⬝ᵥ ((C * T⁻¹ * Cᵀ) *ᵥ μ) := by
  have hsym : (CFC.sqrt W)ᵀ = CFC.sqrt W := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian.eq
  have h1 : (hW.invSqrt * (C * T⁻¹ * Cᵀ) * hW.invSqrt) * CFC.sqrt W =
      hW.invSqrt * (C * T⁻¹ * Cᵀ) := by
    rw [Matrix.mul_assoc, hW.invSqrt_mul_sqrt, Matrix.mul_one]
  have h2 : CFC.sqrt W * (hW.invSqrt * (C * T⁻¹ * Cᵀ)) = C * T⁻¹ * Cᵀ := by
    rw [← Matrix.mul_assoc, hW.sqrt_mul_invSqrt, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · calc (CFC.sqrt W *ᵥ μ) ⬝ᵥ (CFC.sqrt W *ᵥ μ)
        = ((CFC.sqrt W)ᵀ *ᵥ (CFC.sqrt W *ᵥ μ)) ⬝ᵥ μ := by
          rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
      _ = μ ⬝ᵥ ((CFC.sqrt W * CFC.sqrt W) *ᵥ μ) := by rw [hsym, mulVec_mulVec, dotProduct_comm]
      _ = μ ⬝ᵥ (W *ᵥ μ) := by rw [CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg]
  · calc (CFC.sqrt W *ᵥ μ) ⬝ᵥ
            ((hW.invSqrt * (C * T⁻¹ * Cᵀ) * hW.invSqrt) *ᵥ (CFC.sqrt W *ᵥ μ))
        = μ ⬝ᵥ ((CFC.sqrt W)ᵀ *ᵥ
            (((hW.invSqrt * (C * T⁻¹ * Cᵀ) * hW.invSqrt) * CFC.sqrt W) *ᵥ μ)) := by
          rw [mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
            dotProduct_comm]
      _ = μ ⬝ᵥ ((C * T⁻¹ * Cᵀ) *ᵥ μ) := by rw [hsym, h1, mulVec_mulVec, h2]

private lemma algInfSup_eq_sqrt_minEigenvalue [DecidableEq m] [Nonempty m] [DecidableEq n]
    {C : Matrix m n ℝ} {T : Matrix n n ℝ} {W : Matrix m m ℝ}
    (hC : C.HasFullRowRank) (hT : T.PosDef) (hW : W.PosDef) :
    algInfSup C T W =
      Real.sqrt
        (hW.posDef_invSqrt_mul_mul_invSqrt
          (hC.posDef_mul_inv_mul_transpose hT)).isHermitian.isSymm.minEigenvalue := by
  let hNormPos := hW.posDef_invSqrt_mul_mul_invSqrt (hC.posDef_mul_inv_mul_transpose hT)
  let lam := hNormPos.isHermitian.isSymm.minEigenvalue
  have hlb : ∀ μ : {μ : m → ℝ // μ ≠ 0},
      Real.sqrt lam ≤
        Real.sqrt ((μ.val ⬝ᵥ ((C * T⁻¹ * Cᵀ) *ᵥ μ.val)) / (μ.val ⬝ᵥ (W *ᵥ μ.val))) :=
          fun ⟨μ, hμ⟩ ↦ by
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ (posDef_quad_pos hW hμ)]
    have ⟨hW_eq, hS_eq⟩ := dotProduct_normSchur_sqrt (C := C) (T := T) hW μ
    have hray := hNormPos.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le (CFC.sqrt W *ᵥ μ)
    rwa [hW_eq, hS_eq] at hray
  obtain ⟨μ₀, hμ₀⟩ := exists_ne_zero_of_nonempty m
  rw [algInfSup_def,
    show (Set.range fun μ : {μ : m → ℝ // μ ≠ 0} ↦
        sSup (Set.range fun v : {v : n → ℝ // v ≠ 0} ↦
          (v.val ⬝ᵥ (Cᵀ *ᵥ μ.val)) /
            (Real.sqrt (v.val ⬝ᵥ (T *ᵥ v.val)) * Real.sqrt (μ.val ⬝ᵥ (W *ᵥ μ.val))))) =
      Set.range fun μ : {μ : m → ℝ // μ ≠ 0} ↦
        Real.sqrt ((μ.val ⬝ᵥ ((C * T⁻¹ * Cᵀ) *ᵥ μ.val)) / (μ.val ⬝ᵥ (W *ᵥ μ.val))) from
      congrArg Set.range (funext fun μ ↦ inner_sSup_eq_sqrt_schur_div hC hT hW μ.property)]
  apply le_antisymm
  · obtain ⟨z, hz1, heig⟩ := hNormPos.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
    have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz1
    set μ := hW.invSqrt *ᵥ z
    have hμ_ne : μ ≠ 0 := mt (isUnit_mulVec_eq_zero_iff hW.isUnit_invSqrt).mp hz_ne
    have hsqrt_μ : CFC.sqrt W *ᵥ μ = z := by rw [mulVec_mulVec, hW.sqrt_mul_invSqrt, one_mulVec]
    have ⟨hW_eq, hS_eq⟩ := dotProduct_normSchur_sqrt (C := C) (T := T) hW μ
    have hμW : μ ⬝ᵥ (W *ᵥ μ) = 1 := by rw [← hW_eq, hsqrt_μ, hz1]
    have hμS : μ ⬝ᵥ ((C * T⁻¹ * Cᵀ) *ᵥ μ) = lam := by
      rw [← hS_eq, hsqrt_μ, heig, dotProduct_smul, smul_eq_mul, hz1, mul_one]
    exact csInf_le ⟨Real.sqrt lam, fun _ ⟨μ', h⟩ ↦ h ▸ hlb μ'⟩
      ⟨⟨μ, hμ_ne⟩, by dsimp only; rw [hμS, hμW, div_one]⟩
  · exact le_csInf ⟨_, ⟨⟨μ₀, hμ₀⟩, rfl⟩⟩ fun _ ⟨μ', h⟩ ↦ h ▸ hlb μ'

variable [Nonempty m] {C : Matrix m n ℝ} {T : Matrix n n ℝ} {W : Matrix m m ℝ}

/-- Under full row rank of `C` and positive definiteness of `T` and `W` on a nonempty constraint
index set `m`, the algebraic inf–sup constant `algInfSup C T W` is strictly positive. -/
theorem algInfSup_pos (hC : C.HasFullRowRank) (hT : T.PosDef) (hW : W.PosDef) :
    0 < algInfSup C T W := by
  classical
  rw [algInfSup_eq_sqrt_minEigenvalue hC hT hW]
  exact Real.sqrt_pos.mpr
    (hW.posDef_invSqrt_mul_mul_invSqrt
      (hC.posDef_mul_inv_mul_transpose hT)).isSymm_minEigenvalue_pos

/-- Lower-bound criterion for `algInfSup`: if for every nonzero `μ` there exists a nonzero `v`
with `β * √(v ⬝ᵥ (T *ᵥ v)) * √(μ ⬝ᵥ (W *ᵥ μ)) ≤ v ⬝ᵥ (Cᵀ *ᵥ μ)`, then `β ≤ algInfSup C T W`. -/
theorem le_algInfSup_of_forall_exists (hT : T.PosDef) (hW : W.PosDef) {β : ℝ}
    (hβ : ∀ μ : m → ℝ, μ ≠ 0 →
      ∃ v : n → ℝ, v ≠ 0 ∧
        β * Real.sqrt (v ⬝ᵥ (T *ᵥ v)) * Real.sqrt (μ ⬝ᵥ (W *ᵥ μ)) ≤ v ⬝ᵥ (Cᵀ *ᵥ μ)) :
    β ≤ algInfSup C T W := by
  classical
  obtain ⟨μ₀, hμ₀⟩ := exists_ne_zero_of_nonempty m
  rw [algInfSup_def]
  refine le_csInf ⟨_, ⟨⟨μ₀, hμ₀⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨μ, hμ⟩, rfl⟩
  obtain ⟨v, hv, hle⟩ := hβ μ hμ
  have hbdd : BddAbove (Set.range fun w : {w : n → ℝ // w ≠ 0} ↦
      (w.val ⬝ᵥ (Cᵀ *ᵥ μ)) /
        (Real.sqrt (w.val ⬝ᵥ (T *ᵥ w.val)) * Real.sqrt (μ ⬝ᵥ (W *ᵥ μ)))) := by
    refine ⟨Real.sqrt ((T⁻¹ *ᵥ (Cᵀ *ᵥ μ)) ⬝ᵥ (T *ᵥ (T⁻¹ *ᵥ (Cᵀ *ᵥ μ)))) /
      Real.sqrt (μ ⬝ᵥ (W *ᵥ μ)), ?_⟩
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    exact infSup_quot_le_sqrt_div hT hW hμ hw
  have hden := mul_pos (Real.sqrt_pos.mpr (posDef_quad_pos hT hv))
    (Real.sqrt_pos.mpr (posDef_quad_pos hW hμ))
  exact ((le_div_iff₀ hden).mpr (by linarith)).trans (le_csSup hbdd ⟨⟨v, hv⟩, rfl⟩)

/-- Malkus spectral identity: the square of the algebraic inf–sup constant equals the smallest
eigenvalue of the normalized Schur complement `W^{-1/2} (C T⁻¹ Cᵀ) W^{-1/2}`. -/
theorem algInfSup_sq_eq_minEigenvalue [DecidableEq m] [DecidableEq n]
    (hC : C.HasFullRowRank) (hT : T.PosDef) (hW : W.PosDef) :
    (algInfSup C T W) ^ 2 =
      (hW.posDef_invSqrt_mul_mul_invSqrt
        (hC.posDef_mul_inv_mul_transpose hT)).isHermitian.isSymm.minEigenvalue := by
  rw [algInfSup_eq_sqrt_minEigenvalue hC hT hW]
  exact Real.sq_sqrt
    (hW.posDef_invSqrt_mul_mul_invSqrt
      (hC.posDef_mul_inv_mul_transpose hT)).isSymm_minEigenvalue_pos.le

variable [DecidableEq m]

/-- `(algInfSup C T W) ^ 2` is attained as a positive generalized eigenvalue of
`(Cᵀ * W⁻¹ * C) *ᵥ v = ν • (T *ᵥ v)`. -/
theorem algInfSup_sq_mem_genInfSupEigSet (hC : C.HasFullRowRank) (hT : T.PosDef) (hW : W.PosDef) :
    (algInfSup C T W) ^ 2 ∈ genInfSupEigSet C T W := by
  classical
  let hNormPos := hW.posDef_invSqrt_mul_mul_invSqrt (hC.posDef_mul_inv_mul_transpose hT)
  rw [mem_genInfSupEigSet_iff, algInfSup_sq_eq_minEigenvalue hC hT hW]
  refine ⟨hNormPos.isSymm_minEigenvalue_pos, ?_⟩
  obtain ⟨z, hz1, heig⟩ := hNormPos.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz1
  set μ := hW.invSqrt *ᵥ z
  have hμ_ne : μ ≠ 0 := mt (isUnit_mulVec_eq_zero_iff hW.isUnit_invSqrt).mp hz_ne
  set v := T⁻¹ *ᵥ (Cᵀ *ᵥ μ)
  have hTv : T *ᵥ v = Cᵀ *ᵥ μ := by rw [mulVec_mulVec, posDef_mul_inv hT, one_mulVec]
  have hv_ne : v ≠ 0 := fun h0 ↦
    hμ_ne (hC.transpose_mulVec_eq_zero_iff.mp (by rw [← hTv, h0, mulVec_zero]))
  refine ⟨v, hv_ne, ?_⟩
  have hW_Cv : W⁻¹ *ᵥ (C *ᵥ v) = hNormPos.isHermitian.isSymm.minEigenvalue • μ :=
    calc W⁻¹ *ᵥ (C *ᵥ v)
        = (hW.invSqrt * hW.invSqrt) *ᵥ (C *ᵥ (T⁻¹ *ᵥ (Cᵀ *ᵥ (hW.invSqrt *ᵥ z)))) := by
          rw [hW.invSqrt_mul_invSqrt]
      _ = hW.invSqrt *ᵥ ((hW.invSqrt * (C * T⁻¹ * Cᵀ) * hW.invSqrt) *ᵥ z) := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = hNormPos.isHermitian.isSymm.minEigenvalue • μ := by rw [heig, mulVec_smul]
  calc (Cᵀ * W⁻¹ * C) *ᵥ v
      = Cᵀ *ᵥ (W⁻¹ *ᵥ (C *ᵥ v)) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = hNormPos.isHermitian.isSymm.minEigenvalue • (T *ᵥ v) := by rw [hW_Cv, mulVec_smul, hTv]

/-- Every positive generalized eigenvalue `ν ∈ genInfSupEigSet C T W` satisfies
`(algInfSup C T W) ^ 2 ≤ ν`. -/
theorem algInfSup_sq_le_of_mem_genInfSupEigSet (hC : C.HasFullRowRank) (hT : T.PosDef)
    (hW : W.PosDef) {ν : ℝ} (hν : ν ∈ genInfSupEigSet C T W) :
    (algInfSup C T W) ^ 2 ≤ ν := by
  classical
  let hNormPos := hW.posDef_invSqrt_mul_mul_invSqrt (hC.posDef_mul_inv_mul_transpose hT)
  rw [algInfSup_sq_eq_minEigenvalue hC hT hW]
  obtain ⟨hν_pos, v, hv_ne, heig⟩ := hν
  set z := hW.invSqrt *ᵥ (C *ᵥ v)
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    have hCv : C *ᵥ v = 0 := (isUnit_mulVec_eq_zero_iff hW.isUnit_invSqrt).mp h0
    have hlhs : (Cᵀ * W⁻¹ * C) *ᵥ v = 0 := by rw [← mulVec_mulVec, hCv, mulVec_zero]
    rw [hlhs] at heig
    exact hv_ne ((isUnit_mulVec_eq_zero_iff hT.isUnit).mp
      ((smul_eq_zero.mp heig.symm).resolve_left hν_pos.ne'))
  have hv_eq : ν • v = T⁻¹ *ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v) :=
    calc ν • v = (T⁻¹ * T) *ᵥ (ν • v) := by rw [posDef_inv_mul hT, one_mulVec]
      _ = T⁻¹ *ᵥ (ν • (T *ᵥ v)) := by rw [← mulVec_mulVec, mulVec_smul]
      _ = T⁻¹ *ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v) := by rw [heig]
  have hz_eig : (hW.invSqrt * (C * T⁻¹ * Cᵀ) * hW.invSqrt) *ᵥ z = ν • z :=
    calc (hW.invSqrt * (C * T⁻¹ * Cᵀ) * hW.invSqrt) *ᵥ z
        = hW.invSqrt *ᵥ (C *ᵥ (T⁻¹ *ᵥ (Cᵀ *ᵥ ((hW.invSqrt * hW.invSqrt) *ᵥ (C *ᵥ v))))) := by
          simp only [z, mulVec_mulVec, Matrix.mul_assoc]
      _ = hW.invSqrt *ᵥ (C *ᵥ (T⁻¹ *ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v))) := by
          rw [hW.invSqrt_mul_invSqrt]; simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = ν • z := by rw [← hv_eq]; simp only [z, mulVec_smul]
  exact (hNormPos.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hz_ne hz_eig).1

/-- Malkus generalized eigenvalue characterization:
`sInf (genInfSupEigSet C T W) = (algInfSup C T W) ^ 2`. -/
theorem sInf_genInfSupEigSet_eq_algInfSup_sq (hC : C.HasFullRowRank) (hT : T.PosDef)
    (hW : W.PosDef) :
    sInf (genInfSupEigSet C T W) = (algInfSup C T W) ^ 2 :=
  le_antisymm
    (csInf_le ⟨_, fun _ hν ↦ algInfSup_sq_le_of_mem_genInfSupEigSet hC hT hW hν⟩
      (algInfSup_sq_mem_genInfSupEigSet hC hT hW))
    (le_csInf ⟨_, algInfSup_sq_mem_genInfSupEigSet hC hT hW⟩
      fun _ hν ↦ algInfSup_sq_le_of_mem_genInfSupEigSet hC hT hW hν)

/-- Coercivity of `Cᵀ * W⁻¹ * C` on `weightedOrthKer C T`: for every `v ∈ weightedOrthKer C T`,
`(algInfSup C T W) ^ 2 * (v ⬝ᵥ (T *ᵥ v)) ≤ v ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v)`. -/
theorem algInfSup_sq_mul_le_of_mem_weightedOrthKer (hC : C.HasFullRowRank) (hT : T.PosDef)
    (hW : W.PosDef) {v : n → ℝ} (hv : v ∈ weightedOrthKer C T) :
    (algInfSup C T W) ^ 2 * (v ⬝ᵥ (T *ᵥ v)) ≤ v ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v) := by
  classical
  by_cases hv0 : v = 0
  · rw [hv0, mulVec_zero, dotProduct_zero, mul_zero, mulVec_zero, dotProduct_zero]
  let hNormPos := hW.posDef_invSqrt_mul_mul_invSqrt (hC.posDef_mul_inv_mul_transpose hT)
  set y := C *ᵥ v; set μ := (C * T⁻¹ * Cᵀ)⁻¹ *ᵥ y
  have hSμ : (C * T⁻¹ * Cᵀ) *ᵥ μ = y := by
    rw [mulVec_mulVec, posDef_mul_inv (hC.posDef_mul_inv_mul_transpose hT), one_mulVec]
  have hv_proj : v = T⁻¹ *ᵥ (Cᵀ *ᵥ μ) := by
    have hp := (weightedOrthProj_eq_self_of_mem_weightedOrthKer hC hT hv).symm
    rw [weightedOrthProj_apply, weightedOrthProjMatrix_def] at hp
    simpa only [y, μ, mulVec_mulVec, Matrix.mul_assoc] using hp
  have hvTv : v ⬝ᵥ (T *ᵥ v) = μ ⬝ᵥ y :=
    calc v ⬝ᵥ (T *ᵥ v)
        = v ⬝ᵥ ((T * T⁻¹) *ᵥ (Cᵀ *ᵥ μ)) := by rw [← mulVec_mulVec, ← hv_proj]
      _ = v ⬝ᵥ (Cᵀ *ᵥ μ) := by rw [posDef_mul_inv hT, one_mulVec]
      _ = μ ⬝ᵥ y := by rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hμy_pos : 0 < μ ⬝ᵥ y := hvTv ▸ posDef_quad_pos hT hv0
  have hvCW : v ⬝ᵥ ((Cᵀ * W⁻¹ * C) *ᵥ v) = y ⬝ᵥ (W⁻¹ *ᵥ y) := by
    rw [show (Cᵀ * W⁻¹ * C) *ᵥ v = Cᵀ *ᵥ (W⁻¹ *ᵥ y) by simp only [y, mulVec_mulVec,
      Matrix.mul_assoc], dotProduct_mulVec, vecMul_transpose]
  have hcs : (μ ⬝ᵥ y) ^ 2 ≤ (μ ⬝ᵥ (W *ᵥ μ)) * (y ⬝ᵥ (W⁻¹ *ᵥ y)) := by
    have h := posSemidef_cauchy_schwarz hW.posSemidef μ (W⁻¹ *ᵥ y)
    have hW_inv_y : W *ᵥ (W⁻¹ *ᵥ y) = y := by rw [mulVec_mulVec, posDef_mul_inv hW, one_mulVec]
    rwa [hW_inv_y, dotProduct_comm (W⁻¹ *ᵥ y) y] at h
  have hray : (algInfSup C T W) ^ 2 * (μ ⬝ᵥ (W *ᵥ μ)) ≤ μ ⬝ᵥ y := by
    rw [algInfSup_sq_eq_minEigenvalue hC hT hW]
    have ⟨hW_eq, hS_eq⟩ := dotProduct_normSchur_sqrt (C := C) (T := T) hW μ
    have h := hNormPos.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le (CFC.sqrt W *ᵥ μ)
    rwa [hW_eq, hS_eq, hSμ] at h
  have hmul_le : (algInfSup C T W) ^ 2 * (μ ⬝ᵥ y) ^ 2 ≤ (μ ⬝ᵥ y) * (y ⬝ᵥ (W⁻¹ *ᵥ y)) :=
    calc (algInfSup C T W) ^ 2 * (μ ⬝ᵥ y) ^ 2
        ≤ (algInfSup C T W) ^ 2 * ((μ ⬝ᵥ (W *ᵥ μ)) * (y ⬝ᵥ (W⁻¹ *ᵥ y))) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((algInfSup C T W) ^ 2 * (μ ⬝ᵥ (W *ᵥ μ))) * (y ⬝ᵥ (W⁻¹ *ᵥ y)) := by ring
      _ ≤ (μ ⬝ᵥ y) * (y ⬝ᵥ (W⁻¹ *ᵥ y)) :=
        mul_le_mul_of_nonneg_right hray (posSemidef_quad_nonneg hW.inv.posSemidef y)
  rw [hvTv, hvCW]; nlinarith

/-- `(algInfSup C T W) ^ 2` belongs to the generalized Rayleigh quotient set
`genInfSupRayleighSet C T W`. -/
theorem algInfSup_sq_mem_genInfSupRayleighSet (hC : C.HasFullRowRank) (hT : T.PosDef)
    (hW : W.PosDef) :
    (algInfSup C T W) ^ 2 ∈ genInfSupRayleighSet C T W := by
  obtain ⟨hpos, v, hv_ne, heig⟩ := algInfSup_sq_mem_genInfSupEigSet hC hT hW
  have hv_orth : v ∈ weightedOrthKer C T := fun u hu ↦ by
    have hdot : u ⬝ᵥ ((algInfSup C T W) ^ 2 • (T *ᵥ v)) = 0 := by
      rw [← heig, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hu,
        zero_dotProduct]
    rw [dotProduct_smul, smul_eq_mul] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left hpos.ne'
  refine ⟨v, hv_orth, hv_ne, ?_⟩
  rw [heig, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ (posDef_quad_pos hT hv_ne).ne']

/-- Every generalized Rayleigh quotient `r ∈ genInfSupRayleighSet C T W` satisfies
`(algInfSup C T W) ^ 2 ≤ r`. -/
theorem algInfSup_sq_le_of_mem_genInfSupRayleighSet (hC : C.HasFullRowRank) (hT : T.PosDef)
    (hW : W.PosDef) {r : ℝ} (hr : r ∈ genInfSupRayleighSet C T W) :
    (algInfSup C T W) ^ 2 ≤ r := by
  obtain ⟨v, hv_orth, hv_ne, rfl⟩ := hr
  rw [le_div_iff₀ (posDef_quad_pos hT hv_ne)]
  exact algInfSup_sq_mul_le_of_mem_weightedOrthKer hC hT hW hv_orth

/-- Malkus Rayleigh quotient characterization:
`sInf (genInfSupRayleighSet C T W) = (algInfSup C T W) ^ 2`. -/
theorem sInf_genInfSupRayleighSet_eq_algInfSup_sq (hC : C.HasFullRowRank) (hT : T.PosDef)
    (hW : W.PosDef) :
    sInf (genInfSupRayleighSet C T W) = (algInfSup C T W) ^ 2 :=
  le_antisymm
    (csInf_le ⟨_, fun _ hr ↦ algInfSup_sq_le_of_mem_genInfSupRayleighSet hC hT hW hr⟩
      (algInfSup_sq_mem_genInfSupRayleighSet hC hT hW))
    (le_csInf ⟨_, algInfSup_sq_mem_genInfSupRayleighSet hC hT hW⟩
      fun _ hr ↦ algInfSup_sq_le_of_mem_genInfSupRayleighSet hC hT hW hr)

end MalkusTheorems

/-! ### 4. Hilbert-Space Finite-Span Orthogonal Projection Gram Identity -/

section GramProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : Type*} [Fintype m] [DecidableEq m]

private lemma starProjection_eq_sum_inv_gramMass {Ψ : m → H} (hΨ : LinearIndependent ℝ Ψ)
    [(Submodule.span ℝ (Set.range Ψ)).HasOrthogonalProjection] (v : H) :
    (Submodule.span ℝ (Set.range Ψ)).starProjection v =
      ∑ k : m, ((gramMass LinearMap.id Ψ)⁻¹ *ᵥ fun l ↦ ⟪v, Ψ l⟫) k • Ψ k := by
  let Λ := Submodule.span ℝ (Set.range Ψ); let M := gramMass LinearMap.id Ψ
  have hM : M.PosDef := posDef_gramMass hΨ fun x y hxy ↦ Subtype.ext (by simpa using hxy)
  set c : m → ℝ := M⁻¹ *ᵥ fun l ↦ ⟪v, Ψ l⟫; set p : H := ∑ k : m, c k • Ψ k
  have hp_mem : p ∈ Λ :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hp_inner : ∀ l : m, ⟪p, Ψ l⟫ = ⟪v, Ψ l⟫ := fun l ↦ by
    have hMc : (M *ᵥ c) l = ⟪v, Ψ l⟫ :=
      congrFun (by rw [mulVec_mulVec, posDef_mul_inv hM, one_mulVec] : M *ᵥ c = fun j ↦ ⟪v, Ψ j⟫) l
    rw [← hMc]
    simp only [p, M, mulVec, dotProduct, gramMass_apply, LinearMap.id_apply, sum_inner,
      real_inner_smul_left]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hv_sub_orth : v - p ∈ Λᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
      rw [inner_add_left, hx, hy, add_zero]) (fun r x _ hx ↦ by
      rw [real_inner_smul_left, hx, mul_zero]) hz
    rintro _ ⟨l, rfl⟩
    rw [inner_sub_right, real_inner_comm v (Ψ l), real_inner_comm p (Ψ l), hp_inner l, sub_self]
  calc Λ.starProjection v
      = Λ.starProjection p + Λ.starProjection (v - p) := by rw [← map_add, add_sub_cancel]
    _ = p := by
        rw [Submodule.starProjection_eq_self_iff.mpr hp_mem,
          (Submodule.starProjection_apply_eq_zero_iff Λ).mpr hv_sub_orth, add_zero]

/-- Gram matrix representation of the inner product of orthogonal projections onto a finite-span
subspace `Λ_h = span(Ψ)` with linearly independent generators `Ψ`:
`⟪P_{Λ_h} u, P_{Λ_h} v⟫_ℝ = (fun k ↦ ⟪u, Ψ k⟫_ℝ) ⬝ᵥ (M⁻¹ *ᵥ (fun k ↦ ⟪v, Ψ k⟫_ℝ))`. -/
theorem inner_starProjection_eq_dotProduct_inv_gramMass {Ψ : m → H} (hΨ : LinearIndependent ℝ Ψ)
    [(Submodule.span ℝ (Set.range Ψ)).HasOrthogonalProjection] (u v : H) :
    ⟪(Submodule.span ℝ (Set.range Ψ)).starProjection u,
        (Submodule.span ℝ (Set.range Ψ)).starProjection v⟫ =
      (fun k ↦ ⟪u, Ψ k⟫) ⬝ᵥ ((gramMass LinearMap.id Ψ)⁻¹ *ᵥ fun k ↦ ⟪v, Ψ k⟫) := by
  let Λ := Submodule.span ℝ (Set.range Ψ)
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem Λ v),
    starProjection_eq_sum_inv_gramMass hΨ v, inner_sum]
  simp only [real_inner_smul_right, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Entrywise Gram projection formula for a family `w : n → H` and coupling matrix
`C k i = ⟪w i, Ψ k⟫_ℝ`: `⟪P_{Λ_h}(w i), P_{Λ_h}(w j)⟫_ℝ = (Cᵀ * M⁻¹ * C) i j`. -/
theorem inner_starProjection_family_eq_transpose_mul_inv_mul {Ψ : m → H}
    (hΨ : LinearIndependent ℝ Ψ)
    [(Submodule.span ℝ (Set.range Ψ)).HasOrthogonalProjection] (w : n → H) (i j : n) :
    ⟪(Submodule.span ℝ (Set.range Ψ)).starProjection (w i),
        (Submodule.span ℝ (Set.range Ψ)).starProjection (w j)⟫ =
      ((Matrix.of fun k l ↦ ⟪w l, Ψ k⟫)ᵀ * (gramMass LinearMap.id Ψ)⁻¹ *
        Matrix.of fun k l ↦ ⟪w l, Ψ k⟫) i j := by
  rw [inner_starProjection_eq_dotProduct_inv_gramMass hΨ (w i) (w j), Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mulVec, dotProduct]

/-- Additive fluctuation–projection Gram mass decomposition:
`gramMass id w = gramMass (id - P_{Λ_h}) w + Cᵀ * M⁻¹ * C`, where `C k i = ⟪w i, Ψ k⟫_ℝ` and
`M = gramMass id Ψ`. -/
theorem gramMass_eq_fluctuation_add_proj {Ψ : m → H} (hΨ : LinearIndependent ℝ Ψ)
    [(Submodule.span ℝ (Set.range Ψ)).HasOrthogonalProjection] (w : n → H) :
    gramMass LinearMap.id w =
      gramMass (LinearMap.id - (Submodule.span ℝ (Set.range Ψ)).starProjection.toLinearMap) w +
        (Matrix.of fun k l ↦ ⟪w l, Ψ k⟫)ᵀ * (gramMass LinearMap.id Ψ)⁻¹ *
          Matrix.of fun k l ↦ ⟪w l, Ψ k⟫ := by
  let Λ := Submodule.span ℝ (Set.range Ψ)
  ext i j
  simp only [Matrix.add_apply, gramMass_apply, LinearMap.id_apply, LinearMap.sub_apply,
    ContinuousLinearMap.coe_coe]
  rw [← inner_starProjection_family_eq_transpose_mul_inv_mul hΨ w i j]
  have hproj_eq : ∀ a b : H, ⟪Λ.starProjection a, Λ.starProjection b⟫ = ⟪a, Λ.starProjection b⟫ :=
    fun a b ↦ by
      rw [Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem Λ b)]
  have horth_i : ⟪Λ.starProjection (w j), w i - Λ.starProjection (w i)⟫ = 0 := by
    rw [inner_sub_right, hproj_eq, ← Submodule.inner_starProjection_left_eq_right, sub_self]
  have horth_j : ⟪w j - Λ.starProjection (w j), Λ.starProjection (w i)⟫ = 0 := by
    rw [inner_sub_left, hproj_eq, sub_self]
  have hsplit : ⟪w j, w i⟫ =
      ⟪(w j - Λ.starProjection (w j)) + Λ.starProjection (w j),
        (w i - Λ.starProjection (w i)) + Λ.starProjection (w i)⟫ := by
    rw [sub_add_cancel, sub_add_cancel]
  rw [hsplit, inner_add_left, inner_add_right, inner_add_right, horth_i, horth_j, add_zero,
    zero_add, real_inner_comm (Λ.starProjection (w j)) (Λ.starProjection (w i))]

end GramProjection

/-! ### 5. Domain-Authentic `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `Fin 2` / `Fin 1` active witness for `Matrix.weightedOrthKer`, `Matrix.algInfSup`,
`Matrix.genInfSupEigSet`, and `Matrix.genInfSupRayleighSet` with `C = [1, 0]`, `T = 1`, `W = 1`,
showing both membership and non-membership in `weightedOrthKer`, `algInfSup C T W = 1`, and
`genInfSupEigSet C T W = genInfSupRayleighSet C T W = {1}`. -/
theorem exists_malkus_fin_two_witness :
    ∃ (C : Matrix (Fin 1) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ)
      (W : Matrix (Fin 1) (Fin 1) ℝ),
      C.HasFullRowRank ∧ T.PosDef ∧ W.PosDef ∧
      (![(1 : ℝ), 0] ∈ weightedOrthKer C T) ∧
      (![(0 : ℝ), 1] ∉ weightedOrthKer C T) ∧
      algInfSup C T W = 1 ∧
      genInfSupEigSet C T W = {1} ∧
      genInfSupRayleighSet C T W = {1} := by
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  let T : Matrix (Fin 2) (Fin 2) ℝ := 1; let W : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hC : C.HasFullRowRank := by
    rw [hasFullRowRank_def]; intro y; refine ⟨fun j ↦ if j = 0 then y 0 else 0, ?_⟩
    ext i; have hi : i = 0 := Fin.eq_zero i; subst hi
    change (C *ᵥ fun j ↦ if j = 0 then y 0 else 0) 0 = y 0; simp [C, mulVec, dotProduct]
  have hT : T.PosDef := PosDef.one; have hW : W.PosDef := PosDef.one
  have hCv : ∀ u : Fin 2 → ℝ, C *ᵥ u = 0 ↔ u 0 = 0 := fun u ↦
    ⟨fun h ↦ by simpa [C, mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0,
     fun h0 ↦ by
       ext i; have hi : i = 0 := Fin.eq_zero i; subst hi; simp [C, mulVec, dotProduct, h0]⟩
  have horth_iff : ∀ v : Fin 2 → ℝ, v ∈ weightedOrthKer C T ↔ v 1 = 0 := fun v ↦
    ⟨fun h ↦ by simpa [T, dotProduct, Fin.sum_univ_two] using h ![0, 1] ((hCv ![0, 1]).mpr rfl),
     fun hv1 u hu ↦ by simp [T, dotProduct, Fin.sum_univ_two, (hCv u).mp hu, hv1]⟩
  have hmem_orth : ![(1 : ℝ), 0] ∈ weightedOrthKer C T := (horth_iff _).mpr rfl
  have hnot_orth : ![(0 : ℝ), 1] ∉ weightedOrthKer C T := by rw [horth_iff]; norm_num
  have hCTC : ∀ v : Fin 2 → ℝ, (Cᵀ * W⁻¹ * C) *ᵥ v = ![v 0, 0] := fun v ↦ by
    ext i; fin_cases i <;> simp [C, W, mulVec, dotProduct, Matrix.mul_apply]
  have heig_set : genInfSupEigSet C T W = {1} := by
    ext ν; simp only [mem_genInfSupEigSet_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨one_pos, ![1, 0],
      fun h0 ↦ by have := congrFun h0 0; norm_num at this, by
        rw [hCTC]; ext i; fin_cases i <;> simp [T]⟩⟩
    rintro ⟨hν_pos, v, hv_ne, heig⟩; rw [hCTC v] at heig
    have h0 := congrFun heig 0; have h1 := congrFun heig 1
    simp only [T, one_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    have hv1 : v 1 = 0 := (mul_eq_zero.mp h1.symm).resolve_left hν_pos.ne'
    have hv0 : v 0 ≠ 0 := fun hv0_eq ↦ hv_ne (by ext i; fin_cases i <;> assumption)
    linarith [(mul_eq_zero.mp (show (ν - 1) * v 0 = 0 by linarith)).resolve_right hv0]
  have hray_set : genInfSupRayleighSet C T W = {1} := by
    ext r; simp only [mem_genInfSupRayleighSet_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨![1, 0], hmem_orth,
      fun h0 ↦ by have := congrFun h0 0; norm_num at this, by
        rw [hCTC]; simp [T, dotProduct, Fin.sum_univ_two]⟩⟩
    rintro ⟨v, hv_orth, hv_ne, rfl⟩
    have hv1 : v 1 = 0 := (horth_iff v).mp hv_orth
    have hv0 : v 0 ≠ 0 := fun hv0_eq ↦ hv_ne (by ext i; fin_cases i <;> assumption)
    rw [hCTC v]
    simp only [T, one_mulVec, dotProduct, Fin.sum_univ_two, hv1, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero]
    exact div_self (mul_ne_zero hv0 hv0)
  have hinf_eq : algInfSup C T W = 1 := by
    have hsq : (algInfSup C T W) ^ 2 = 1 := by
      have h := sInf_genInfSupEigSet_eq_algInfSup_sq hC hT hW
      rw [heig_set, csInf_singleton] at h; exact h.symm
    have hpos := algInfSup_pos hC hT hW; nlinarith
  exact ⟨C, T, W, hC, hT, hW, hmem_orth, hnot_orth, hinf_eq, heig_set, hray_set⟩

/-- Concrete Gram projection witness on `EuclideanSpace ℝ (Fin 2)` with the one-dimensional span
`Λ_h = span {e₀}` and the standard basis `w = (e₀, e₁)`, verifying `gramMass id Ψ = 1`,
`gramMass id w = 1`, `Cᵀ * M⁻¹ * C = diagonal ![1, 0]`,
`gramMass (id - P_{Λ_h}) w = diagonal ![0, 1]`, and the additive Gram mass splitting. -/
theorem exists_gramMass_projection_witness :
    ∃ (Ψ : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      LinearIndependent ℝ Ψ ∧
      gramMass LinearMap.id Ψ = 1 ∧
      gramMass LinearMap.id w = 1 ∧
      (Matrix.of fun k l ↦ ⟪w l, Ψ k⟫)ᵀ * (gramMass LinearMap.id Ψ)⁻¹ *
        (Matrix.of fun k l ↦ ⟪w l, Ψ k⟫) = Matrix.diagonal ![1, 0] ∧
      gramMass (LinearMap.id - (Submodule.span ℝ (Set.range Ψ)).starProjection.toLinearMap) w =
        Matrix.diagonal ![0, 1] := by
  let Ψ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
  let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hΨ : LinearIndependent ℝ Ψ := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have hi : i = 0 := Fin.eq_zero i; subst hi
    simpa [Ψ] using congrFun (congrArg WithLp.ofLp hc) (0 : Fin 2)
  have hM : gramMass LinearMap.id Ψ = 1 := by
    ext i j; have hi : i = 0 := Fin.eq_zero i; have hj : j = 0 := Fin.eq_zero j; subst hi hj
    simp [gramMass_apply, Ψ]
  have hMw : gramMass LinearMap.id w = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gramMass_apply, w, PiLp.inner_apply]
  have hproj : (Matrix.of fun k l ↦ ⟪w l, Ψ k⟫)ᵀ * (gramMass LinearMap.id Ψ)⁻¹ *
      (Matrix.of fun k l ↦ ⟪w l, Ψ k⟫) = Matrix.diagonal ![1, 0] := by
    rw [hM, Matrix.inv_eq_left_inv (Matrix.one_mul 1), Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Ψ, w, PiLp.inner_apply]
  have hfluct :
      gramMass (LinearMap.id - (Submodule.span ℝ (Set.range Ψ)).starProjection.toLinearMap) w =
        Matrix.diagonal ![0, 1] := by
    have hsplit := gramMass_eq_fluctuation_add_proj hΨ w
    rw [hMw, hproj] at hsplit
    ext i j; have hij := congrFun (congrFun hsplit i) j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.one_apply,
      Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceEq] at hij ⊢ <;> linarith
  exact ⟨Ψ, w, hΨ, hM, hMw, hproj, hfluct⟩

end Witnesses

end Matrix
