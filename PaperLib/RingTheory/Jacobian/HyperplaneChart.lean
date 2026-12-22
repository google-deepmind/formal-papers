module

public import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Affine Hyperplane Charts and Projective Chart Normalization

Given a semiring `k`, a `k`-module `V`, and a `k`-linear functional `ℓ : V →ₗ[k] k`, the affine
hyperplane chart cut out by `ℓ` is the level-one slice
`ℓ.affineHyperplaneChart = {x : V | ℓ x = 1}`. Over a nontrivial semiring `k`, this slice avoids
the origin `0 ∈ V`; over a ring `k`, translating by any basepoint `x₀ ∈ ℓ.affineHyperplaneChart`
identifies `LinearMap.ker ℓ` bijectively with `ℓ.affineHyperplaneChart`.

Over a division ring `k`, projective chart normalization sends `x : V` to
`ℓ.projectiveChartNormalize x = (ℓ x)⁻¹ • x` (totalized to `0` on `LinearMap.ker ℓ`). Away from
`LinearMap.ker ℓ`, normalization retracts `V \ ker ℓ` idempotently onto `ℓ.affineHyperplaneChart`,
is invariant under left multiplication by nonzero scalars, preserves scale-invariant zero loci, and
represents the same point in `Projectivization k V` via `Projectivization.mk`.

## Main declarations

- `LinearMap.affineHyperplaneChart`: the affine hyperplane slice `{x : V | ℓ x = 1}` of `ℓ`.
- `LinearMap.zero_notMem_affineHyperplaneChart`, `LinearMap.ne_zero_of_mem_affineHyperplaneChart`:
  over a nontrivial semiring, every element of `ℓ.affineHyperplaneChart` is nonzero.
- `LinearMap.kerTranslateAffineHyperplaneChart`: translation equivalence
  `LinearMap.ker ℓ ≃ ℓ.affineHyperplaneChart` determined by a basepoint in the chart.
- `LinearMap.projectiveChartNormalize`: scale-normalizing map `x ↦ (ℓ x)⁻¹ • x` over a division
  ring, with `LinearMap.projectiveChartNormalize_mem_affineHyperplaneChart`,
  `LinearMap.projectiveChartNormalize_idem`, and `LinearMap.projectiveChartNormalize_smul`.
- `LinearMap.mk_projectiveChartNormalize_eq`,
  `LinearMap.mk_eq_mk_iff_of_mem_affineHyperplaneChart`: compatibility with `Projectivization.mk`.
- `LinearMap.affineChartZeroLocusEquiv`: canonical equivalence between the zero locus of `F ∘ ϕ`
  on an affine parameter domain `A` and the zero locus of `F` on `ℓ.affineHyperplaneChart`.
- `LinearMap.vecTwoSix_notMem_proj_zero_affineHyperplaneChart`,
  `LinearMap.proj_zero_projectiveChartNormalize_vecTwoSix`,
  `LinearMap.vecOneThree_mem_proj_zero_affineHyperplaneChart`,
  `LinearMap.smul_vecZeroOne_notMem_proj_zero_affineHyperplaneChart`: concrete witnesses on
  `Fin 2 → ℚ`.
-/

@[expose] public section

namespace LinearMap

section Semiring

variable {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]

/-- Given a semiring `k`, a `k`-module `V`, and a `k`-linear form `ℓ : V →ₗ[k] k`, the affine
hyperplane chart defined by `ℓ` is the slice `{x : V | ℓ x = 1}`. -/
def affineHyperplaneChart (ℓ : V →ₗ[k] k) : Set V := {x : V | ℓ x = 1}

/-- Defining set-comprehension equation for `LinearMap.affineHyperplaneChart`. -/
theorem affineHyperplaneChart_def (ℓ : V →ₗ[k] k) :
    ℓ.affineHyperplaneChart = {x : V | ℓ x = 1} := rfl

/-- A vector `x : V` lies in `ℓ.affineHyperplaneChart` if and only if `ℓ x = 1`. -/
@[simp, grind =]
theorem mem_affineHyperplaneChart_iff (ℓ : V →ₗ[k] k) (x : V) :
    x ∈ ℓ.affineHyperplaneChart ↔ ℓ x = 1 := Iff.rfl

/-- Every vector in `ℓ.affineHyperplaneChart` evaluates to `1` under `ℓ`. -/
theorem apply_eq_one_of_mem_affineHyperplaneChart {ℓ : V →ₗ[k] k} {x : V}
    (hx : x ∈ ℓ.affineHyperplaneChart) : ℓ x = 1 := hx

/-- Over a nontrivial semiring `k`, `ℓ` does not vanish on `ℓ.affineHyperplaneChart`. -/
theorem apply_ne_zero_of_mem_affineHyperplaneChart [Nontrivial k] {ℓ : V →ₗ[k] k} {x : V}
    (hx : x ∈ ℓ.affineHyperplaneChart) : ℓ x ≠ 0 := by
  rw [(ℓ.mem_affineHyperplaneChart_iff x).mp hx]; exact one_ne_zero

/-- Over a nontrivial semiring `k`, `0 : V` never belongs to `ℓ.affineHyperplaneChart`. -/
theorem zero_notMem_affineHyperplaneChart [Nontrivial k] (ℓ : V →ₗ[k] k) :
    (0 : V) ∉ ℓ.affineHyperplaneChart := by simp [mem_affineHyperplaneChart_iff]

/-- Over a nontrivial semiring `k`, every element of `ℓ.affineHyperplaneChart` is nonzero. -/
theorem ne_zero_of_mem_affineHyperplaneChart [Nontrivial k] {ℓ : V →ₗ[k] k} {x : V}
    (hx : x ∈ ℓ.affineHyperplaneChart) : x ≠ 0 := by
  rintro rfl; exact ℓ.zero_notMem_affineHyperplaneChart hx

/-- Over a nontrivial semiring `k`, the affine hyperplane chart of `0 : V →ₗ[k] k` is empty. -/
@[simp]
theorem zero_affineHyperplaneChart [Nontrivial k] :
    (0 : V →ₗ[k] k).affineHyperplaneChart = ∅ := by ext x; simp [mem_affineHyperplaneChart_iff]

/-- `ℓ.affineHyperplaneChart` is nonempty if and only if `1` lies in `Set.range ℓ`. -/
theorem affineHyperplaneChart_nonempty_iff (ℓ : V →ₗ[k] k) :
    ℓ.affineHyperplaneChart.Nonempty ↔ (1 : k) ∈ Set.range ℓ := Iff.rfl

/-- Pulling back `ℓ.affineHyperplaneChart` along `f : W →ₗ[k] V` gives `(ℓ.comp f)`'s chart. -/
theorem preimage_affineHyperplaneChart (ℓ : V →ₗ[k] k) {W : Type*} [AddCommMonoid W] [Module k W]
    (f : W →ₗ[k] V) : f ⁻¹' ℓ.affineHyperplaneChart = (ℓ.comp f).affineHyperplaneChart := rfl

/-- The standard basis vector `Pi.single i 1` belongs to `(LinearMap.proj i)`'s chart. -/
theorem single_mem_proj_affineHyperplaneChart {ι : Type*} [DecidableEq ι] (i : ι) :
    Pi.single i (1 : k) ∈ (LinearMap.proj i : (ι → k) →ₗ[k] k).affineHyperplaneChart := by
  simp [mem_affineHyperplaneChart_iff]

/-- Every coordinate projection `LinearMap.proj i : (ι → k) →ₗ[k] k` has a nonempty chart. -/
theorem proj_affineHyperplaneChart_nonempty {ι : Type*} (i : ι) :
    (LinearMap.proj i : (ι → k) →ₗ[k] k).affineHyperplaneChart.Nonempty := by
  classical exact ⟨Pi.single i 1, single_mem_proj_affineHyperplaneChart i⟩

/-- Given `ℓ : V →ₗ[k] k`, `F : V → Y`, and a parameterization `ϕ : A ≃ ℓ.affineHyperplaneChart`,
restriction yields a canonical equivalence `{z : A | F (ϕ z) = 0} ≃ {x : H_ℓ | F x = 0}`. -/
def affineChartZeroLocusEquiv {A Y : Type*} [Zero Y] (ℓ : V →ₗ[k] k) (F : V → Y)
    (ϕ : A ≃ ℓ.affineHyperplaneChart) :
    {z : A | F (ϕ z : V) = 0} ≃ {x : ℓ.affineHyperplaneChart | F (x : V) = 0} where
  toFun z := ⟨ϕ z.val, z.property⟩
  invFun x := ⟨ϕ.symm x.val, by
    have hx : F (x.val : V) = 0 := x.property
    rwa [← ϕ.apply_symm_apply x.val] at hx⟩
  left_inv z := Subtype.ext (ϕ.symm_apply_apply z.val)
  right_inv x := Subtype.ext (ϕ.apply_symm_apply x.val)

/-- Forward evaluation formula for `LinearMap.affineChartZeroLocusEquiv`. -/
@[simp, grind =]
theorem affineChartZeroLocusEquiv_apply {A Y : Type*} [Zero Y] (ℓ : V →ₗ[k] k) (F : V → Y)
    (ϕ : A ≃ ℓ.affineHyperplaneChart) (z : {z : A | F (ϕ z : V) = 0}) :
    (ℓ.affineChartZeroLocusEquiv F ϕ z).val = ϕ z.val := rfl

/-- Inverse evaluation formula for `LinearMap.affineChartZeroLocusEquiv`. -/
@[simp, grind =]
theorem affineChartZeroLocusEquiv_symm_apply {A Y : Type*} [Zero Y] (ℓ : V →ₗ[k] k) (F : V → Y)
    (ϕ : A ≃ ℓ.affineHyperplaneChart) (x : {x : ℓ.affineHyperplaneChart | F (x : V) = 0}) :
    ((ℓ.affineChartZeroLocusEquiv F ϕ).symm x).val = ϕ.symm x.val := rfl

/-- Parameterizing `ℓ.affineHyperplaneChart` by `Equiv.refl` induces `Equiv.refl` on zero loci. -/
@[simp]
theorem affineChartZeroLocusEquiv_refl {Y : Type*} [Zero Y] (ℓ : V →ₗ[k] k) (F : V → Y) :
    ℓ.affineChartZeroLocusEquiv F (Equiv.refl ℓ.affineHyperplaneChart) = Equiv.refl _ := by
  ext x; rfl

/-- Precomposing `ϕ : A ≃ ℓ.affineHyperplaneChart` with `ψ : B ≃ A` factors through
`Equiv.subtypeEquiv`. -/
theorem affineChartZeroLocusEquiv_trans {A B Y : Type*} [Zero Y] (ℓ : V →ₗ[k] k) (F : V → Y)
    (ψ : B ≃ A) (ϕ : A ≃ ℓ.affineHyperplaneChart) :
    ℓ.affineChartZeroLocusEquiv F (ψ.trans ϕ) =
      (Equiv.subtypeEquiv ψ fun _ ↦ Iff.rfl).trans (ℓ.affineChartZeroLocusEquiv F ϕ) := by
  ext z; rfl

end Semiring

section Ring

variable {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]

/-- For `x₀ ∈ ℓ.affineHyperplaneChart`, `x ∈ ℓ.affineHyperplaneChart ↔ x - x₀ ∈ LinearMap.ker ℓ`. -/
theorem mem_affineHyperplaneChart_iff_sub_mem_ker {ℓ : V →ₗ[k] k} {x₀ : V}
    (hx₀ : x₀ ∈ ℓ.affineHyperplaneChart) (x : V) :
    x ∈ ℓ.affineHyperplaneChart ↔ x - x₀ ∈ LinearMap.ker ℓ := by
  rw [mem_affineHyperplaneChart_iff, LinearMap.mem_ker, map_sub,
    (ℓ.mem_affineHyperplaneChart_iff x₀).mp hx₀, sub_eq_zero]

/-- For `x₀ ∈ ℓ.affineHyperplaneChart`, `v + x₀ ∈ ℓ.affineHyperplaneChart ↔ v ∈ LinearMap.ker ℓ`. -/
theorem add_mem_affineHyperplaneChart_iff_mem_ker {ℓ : V →ₗ[k] k} {x₀ : V}
    (hx₀ : x₀ ∈ ℓ.affineHyperplaneChart) (v : V) :
    v + x₀ ∈ ℓ.affineHyperplaneChart ↔ v ∈ LinearMap.ker ℓ := by
  rw [mem_affineHyperplaneChart_iff_sub_mem_ker hx₀, add_sub_cancel_right]

/-- Translation by `x₀ ∈ ℓ.affineHyperplaneChart` identifies `LinearMap.ker ℓ` with
`ℓ.affineHyperplaneChart`. -/
def kerTranslateAffineHyperplaneChart (ℓ : V →ₗ[k] k) {x₀ : V}
    (hx₀ : x₀ ∈ ℓ.affineHyperplaneChart) : LinearMap.ker ℓ ≃ ℓ.affineHyperplaneChart where
  toFun v := ⟨(v : V) + x₀, (add_mem_affineHyperplaneChart_iff_mem_ker hx₀ v.val).mpr v.property⟩
  invFun x := ⟨(x : V) - x₀, (mem_affineHyperplaneChart_iff_sub_mem_ker hx₀ x.val).mp x.property⟩
  left_inv v := Subtype.ext (add_sub_cancel_right v.val x₀)
  right_inv x := Subtype.ext (sub_add_cancel x.val x₀)

/-- Forward evaluation formula for `LinearMap.kerTranslateAffineHyperplaneChart`. -/
@[simp, grind =]
theorem kerTranslateAffineHyperplaneChart_apply (ℓ : V →ₗ[k] k) {x₀ : V}
    (hx₀ : x₀ ∈ ℓ.affineHyperplaneChart) (v : LinearMap.ker ℓ) :
    ((ℓ.kerTranslateAffineHyperplaneChart hx₀ v : ℓ.affineHyperplaneChart) : V) =
      (v : V) + x₀ := rfl

/-- Inverse evaluation formula for `LinearMap.kerTranslateAffineHyperplaneChart`. -/
@[simp, grind =]
theorem kerTranslateAffineHyperplaneChart_symm_apply (ℓ : V →ₗ[k] k) {x₀ : V}
    (hx₀ : x₀ ∈ ℓ.affineHyperplaneChart) (x : ℓ.affineHyperplaneChart) :
    (((ℓ.kerTranslateAffineHyperplaneChart hx₀).symm x : LinearMap.ker ℓ) : V) =
      (x : V) - x₀ := rfl

end Ring

section DivisionRing

variable {k V : Type*} [DivisionRing k] [AddCommMonoid V] [Module k V]

/-- Over a division ring `k`, projective chart normalization along `ℓ : V →ₗ[k] k` sends `x : V`
to `(ℓ x)⁻¹ • x` (evaluating to `0` when `ℓ x = 0`). -/
def projectiveChartNormalize (ℓ : V →ₗ[k] k) (x : V) : V := (ℓ x)⁻¹ • x

/-- Defining function expression for `LinearMap.projectiveChartNormalize`. -/
theorem projectiveChartNormalize_def (ℓ : V →ₗ[k] k) :
    ℓ.projectiveChartNormalize = fun x ↦ (ℓ x)⁻¹ • x := rfl

/-- Pointwise evaluation formula for `LinearMap.projectiveChartNormalize`. -/
@[grind =]
theorem projectiveChartNormalize_apply (ℓ : V →ₗ[k] k) (x : V) :
    ℓ.projectiveChartNormalize x = (ℓ x)⁻¹ • x := rfl

/-- Projective chart normalization maps `0` to `0`. -/
@[simp]
theorem projectiveChartNormalize_zero (ℓ : V →ₗ[k] k) :
    ℓ.projectiveChartNormalize 0 = 0 := by simp [projectiveChartNormalize_apply]

/-- When `ℓ x = 0`, projective chart normalization evaluates to `0` by totalized inversion. -/
theorem projectiveChartNormalize_eq_zero_of_apply_eq_zero {ℓ : V →ₗ[k] k} {x : V} (hℓ : ℓ x = 0) :
    ℓ.projectiveChartNormalize x = 0 := by
  rw [projectiveChartNormalize_apply, hℓ, inv_zero, zero_smul]

/-- Projective chart normalization fixes every point in `ℓ.affineHyperplaneChart`. -/
theorem projectiveChartNormalize_eq_self_of_mem {ℓ : V →ₗ[k] k} {x : V}
    (hx : x ∈ ℓ.affineHyperplaneChart) : ℓ.projectiveChartNormalize x = x := by
  rw [projectiveChartNormalize_apply, (ℓ.mem_affineHyperplaneChart_iff x).mp hx, inv_one, one_smul]

/-- Whenever `ℓ x ≠ 0`, `ℓ.projectiveChartNormalize x` lies in `ℓ.affineHyperplaneChart`. -/
theorem projectiveChartNormalize_mem_affineHyperplaneChart (ℓ : V →ₗ[k] k) {x : V}
    (hℓ : ℓ x ≠ 0) : ℓ.projectiveChartNormalize x ∈ ℓ.affineHyperplaneChart := by
  rw [mem_affineHyperplaneChart_iff, projectiveChartNormalize_apply, map_smul, smul_eq_mul,
    inv_mul_cancel₀ hℓ]

/-- Projective chart normalization is idempotent on all of `V`. -/
theorem projectiveChartNormalize_idem (ℓ : V →ₗ[k] k) (x : V) :
    ℓ.projectiveChartNormalize (ℓ.projectiveChartNormalize x) = ℓ.projectiveChartNormalize x := by
  by_cases hℓ : ℓ x = 0
  · rw [projectiveChartNormalize_eq_zero_of_apply_eq_zero hℓ, projectiveChartNormalize_zero]
  · exact projectiveChartNormalize_eq_self_of_mem
      (ℓ.projectiveChartNormalize_mem_affineHyperplaneChart hℓ)

/-- Whenever `ℓ x ≠ 0`, `ℓ.projectiveChartNormalize x` is nonzero. -/
theorem projectiveChartNormalize_ne_zero (ℓ : V →ₗ[k] k) {x : V} (hℓ : ℓ x ≠ 0) :
    ℓ.projectiveChartNormalize x ≠ 0 :=
  ne_zero_of_mem_affineHyperplaneChart (ℓ.projectiveChartNormalize_mem_affineHyperplaneChart hℓ)

/-- Over a division ring `k`, `ℓ.projectiveChartNormalize` is invariant under left scaling by any
nonzero scalar `c ≠ 0`. -/
theorem projectiveChartNormalize_smul (ℓ : V →ₗ[k] k) {c : k} (hc : c ≠ 0) (x : V) :
    ℓ.projectiveChartNormalize (c • x) = ℓ.projectiveChartNormalize x := by
  rw [projectiveChartNormalize_apply, projectiveChartNormalize_apply, map_smul, smul_eq_mul,
    mul_inv_rev, ← mul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-- For a scale-invariant zero-locus system `F : V → Y` and `x : V` with `ℓ x ≠ 0`, `F` vanishes at
`ℓ.projectiveChartNormalize x` if and only if `F` vanishes at `x`. -/
theorem apply_projectiveChartNormalize_eq_zero_iff {Y : Type*} [Zero Y] (ℓ : V →ₗ[k] k)
    {F : V → Y} (hscale : ∀ c : k, c ≠ 0 → ∀ v : V, F (c • v) = 0 ↔ F v = 0) {x : V}
    (hℓ : ℓ x ≠ 0) : F (ℓ.projectiveChartNormalize x) = 0 ↔ F x = 0 :=
  hscale (ℓ x)⁻¹ (inv_ne_zero hℓ) x

end DivisionRing

section Projectivization

variable {k V : Type*} [DivisionRing k] [AddCommGroup V] [Module k V]

/-- Whenever `ℓ x ≠ 0` and `x ≠ 0`, `ℓ.projectiveChartNormalize x` represents the same point in
`Projectivization k V` as `x`. -/
theorem mk_projectiveChartNormalize_eq (ℓ : V →ₗ[k] k) {x : V} (hℓ : ℓ x ≠ 0) (hx : x ≠ 0) :
    Projectivization.mk k (ℓ.projectiveChartNormalize x) (ℓ.projectiveChartNormalize_ne_zero hℓ) =
      Projectivization.mk k x hx :=
  (Projectivization.mk_eq_mk_iff' k _ _ _ _).mpr ⟨(ℓ x)⁻¹, rfl⟩

/-- Two vectors in `ℓ.affineHyperplaneChart` define the same point in `Projectivization k V` if
and only if they are equal. -/
theorem mk_eq_mk_iff_of_mem_affineHyperplaneChart (ℓ : V →ₗ[k] k) {x y : V}
    (hx : x ∈ ℓ.affineHyperplaneChart) (hy : y ∈ ℓ.affineHyperplaneChart)
    (hx₀ : x ≠ 0 := ne_zero_of_mem_affineHyperplaneChart hx)
    (hy₀ : y ≠ 0 := ne_zero_of_mem_affineHyperplaneChart hy) :
    Projectivization.mk k x hx₀ = Projectivization.mk k y hy₀ ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  rcases (Projectivization.mk_eq_mk_iff' k x y hx₀ hy₀).mp h with ⟨c, rfl⟩
  have hc : c = 1 := by
    have hℓ := (ℓ.mem_affineHyperplaneChart_iff (c • y)).mp hx
    rwa [map_smul, (ℓ.mem_affineHyperplaneChart_iff y).mp hy, smul_eq_mul, mul_one] at hℓ
  rw [hc, one_smul]

end Projectivization

section Witnesses

/-- Negative membership witness: `![2, 6]` does not lie in
`(LinearMap.proj 0).affineHyperplaneChart` on `Fin 2 → ℚ`. -/
theorem vecTwoSix_notMem_proj_zero_affineHyperplaneChart :
    (![2, 6] : Fin 2 → ℚ) ∉
      (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).affineHyperplaneChart := by
  simp [mem_affineHyperplaneChart_iff]

/-- Evaluating `LinearMap.proj 0` at `![2, 6] : Fin 2 → ℚ` yields `2`. -/
theorem proj_zero_apply_vecTwoSix :
    (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) ![2, 6] = 2 := rfl

/-- `LinearMap.proj 0` is nonzero at `![2, 6] : Fin 2 → ℚ`. -/
theorem proj_zero_apply_vecTwoSix_ne_zero :
    (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) ![2, 6] ≠ 0 := by
  norm_num [proj_zero_apply_vecTwoSix]

/-- Positive membership witness: `![1, 3]` lies in `(LinearMap.proj 0).affineHyperplaneChart` on
`Fin 2 → ℚ`. -/
theorem vecOneThree_mem_proj_zero_affineHyperplaneChart :
    (![1, 3] : Fin 2 → ℚ) ∈
      (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).affineHyperplaneChart := by
  simp [mem_affineHyperplaneChart_iff]

/-- Concrete evaluation witness: normalizing `![2, 6] : Fin 2 → ℚ` along `LinearMap.proj 0` yields
`![1, 3]`. -/
theorem proj_zero_projectiveChartNormalize_vecTwoSix :
    (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).projectiveChartNormalize ![2, 6] =
      ![1, 3] := by ext i; fin_cases i <;> norm_num [projectiveChartNormalize_apply]

/-- Concrete normalized-membership witness: normalizing `![2, 6] : Fin 2 → ℚ` along
`LinearMap.proj 0` lands in `(LinearMap.proj 0).affineHyperplaneChart`. -/
theorem proj_zero_projectiveChartNormalize_vecTwoSix_mem :
    (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).projectiveChartNormalize ![2, 6] ∈
      (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).affineHyperplaneChart :=
  projectiveChartNormalize_mem_affineHyperplaneChart _ proj_zero_apply_vecTwoSix_ne_zero

/-- The vector `![0, 1] : Fin 2 → ℚ` is nonzero. -/
theorem vecZeroOne_ne_zero : (![0, 1] : Fin 2 → ℚ) ≠ 0 :=
  fun h ↦ (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa using congr_fun h 1)

/-- Evaluating `LinearMap.proj 0` at `![0, 1] : Fin 2 → ℚ` yields `0`. -/
theorem proj_zero_apply_vecZeroOne :
    (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) ![0, 1] = 0 := rfl

/-- Boundary hyperplane witness: `![0, 1] : Fin 2 → ℚ` lies in `ker (LinearMap.proj 0)` and no
scalar multiple `c • ![0, 1]` lies in `(LinearMap.proj 0).affineHyperplaneChart`. -/
theorem smul_vecZeroOne_notMem_proj_zero_affineHyperplaneChart (c : ℚ) :
    c • (![0, 1] : Fin 2 → ℚ) ∉
      (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).affineHyperplaneChart := by
  simp [mem_affineHyperplaneChart_iff]

/-- Joint non-vacuity and non-tautology witness for `LinearMap.affineHyperplaneChart` on
`Fin 2 → ℚ`. -/
theorem exists_mem_and_notMem_proj_zero_affineHyperplaneChart :
    (∃ x : Fin 2 → ℚ,
      x ∈ (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).affineHyperplaneChart) ∧
    (∃ y : Fin 2 → ℚ,
      y ∉ (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).affineHyperplaneChart) :=
  ⟨⟨![1, 3], vecOneThree_mem_proj_zero_affineHyperplaneChart⟩,
    ⟨![2, 6], vecTwoSix_notMem_proj_zero_affineHyperplaneChart⟩⟩

end Witnesses

end LinearMap
