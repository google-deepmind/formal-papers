module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Hölder Strong Metric Subregularity of Set-Valued Maps

This module defines Hölder strong metric subregularity (HSMs-R) and strong metric subregularity
(SMs-R) of a set-valued map $\Phi : Y \rightrightarrows Z$ between pseudometric spaces at a
reference graph point $(\hat{y}, \hat{z})$ with positive exponent $\theta > 0$ (Dontchev 1995;
Dontchev--Rockafellar 2004; Cibulka--Dontchev--Kruger 2018):
\[
  \hat{z} \in \Phi(\hat{y})
  \quad\text{and}\quad
  \exists\, a, b, \kappa > 0,\;\;
  \forall y \in Y,\; \forall z \in Z,\;\;
  z \in \Phi(y) \land d_Y(y, \hat{y}) \le a \land d_Z(z, \hat{z}) \le b
  \implies d_Y(y, \hat{y}) \le \kappa\, d_Z(z, \hat{z})^\theta.
\]

## Main declarations

- `VariationalAnalysis.IsHolderStronglyMetricallySubregularAtWith`: parameterized HSMs-R with
  explicit positive parameters `a`, `b`, `κ` and exponent `θ > 0`.
- `VariationalAnalysis.IsHolderStronglyMetricallySubregularAt`: existence of positive parameters
  `(a, b, κ)` for exponent `θ > 0`.
- `VariationalAnalysis.IsStronglyMetricallySubregularAtMetric`: the Lipschitz specialization
  `θ = 1` on arbitrary pseudometric spaces.
- `VariationalAnalysis.isHolderStronglyMetricallySubregularAt_mono_exponent`: monotonicity in the
  Hölder exponent (`0 < θ₁ ≤ θ₂` implies HSMs-R at `θ₂` gives HSMs-R at `θ₁`).
- `VariationalAnalysis.IsHolderStronglyMetricallySubregularAt.isolated_zero`: on a metric space
  `Y`, HSMs-R at `(yHat, zHat)` implies `yHat` is an isolated point of the fiber `{y | zHat ∈ Φ y}`.
- `VariationalAnalysis.IsHolderStronglyMetricallySubregularAt.of_sub_map`,
  `VariationalAnalysis.IsHolderStronglyMetricallySubregularAt.of_isometry_dom`,
  `VariationalAnalysis.IsHolderStronglyMetricallySubregularAt.of_isometry_cod`: permanence under
  graph shrinking and domain/codomain isometries.
- `VariationalAnalysis.isHolderStronglyMetricallySubregularAt_pow_real` and
  `VariationalAnalysis.not_isStronglyMetricallySubregularAtMetric_sq_real`: positive and sharpness
  witnesses on `ℝ` (`x ↦ {x ^ k}` is HSMs-R with exponent `1 / k` at `(0, 0)`, while `x ↦ {x ^ 2}`
  is not Lipschitz strongly metrically subregular at `(0, 0)`).

## References

* Alberto Domínguez Corella, Vladimir Veliov, *Hölder regularity in bang-bang type affine
  optimal control problems*, arXiv:2511.14459 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace VariationalAnalysis

section Definitions

variable {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- **Parameterized Hölder strong metric subregularity** of a set-valued map `Φ : Y → Set Z` at
`(yHat, zHat)` with exponent `θ > 0` and positive parameters `a, b, κ > 0`:
`zHat ∈ Φ yHat` and for every `y ∈ Y`, `z ∈ Z` with `z ∈ Φ y`, `dist y yHat ≤ a`, and
`dist z zHat ≤ b`, one has `dist y yHat ≤ κ * (dist z zHat) ^ θ`. -/
def IsHolderStronglyMetricallySubregularAtWith (Φ : Y → Set Z) (yHat : Y) (zHat : Z)
    (θ a b κ : ℝ) : Prop :=
  0 < θ ∧ 0 < a ∧ 0 < b ∧ 0 < κ ∧ zHat ∈ Φ yHat ∧
    ∀ y z, z ∈ Φ y → dist y yHat ≤ a → dist z zHat ≤ b →
      dist y yHat ≤ κ * (dist z zHat) ^ θ

/-- Definitional unfolding of `IsHolderStronglyMetricallySubregularAtWith`. -/
theorem isHolderStronglyMetricallySubregularAtWith_def (Φ : Y → Set Z) (yHat : Y) (zHat : Z)
    (θ a b κ : ℝ) :
    IsHolderStronglyMetricallySubregularAtWith Φ yHat zHat θ a b κ =
      (0 < θ ∧ 0 < a ∧ 0 < b ∧ 0 < κ ∧ zHat ∈ Φ yHat ∧
        ∀ y z, z ∈ Φ y → dist y yHat ≤ a → dist z zHat ≤ b →
          dist y yHat ≤ κ * (dist z zHat) ^ θ) := rfl

/-- Characterization of `IsHolderStronglyMetricallySubregularAtWith`. -/
@[simp, grind =]
theorem isHolderStronglyMetricallySubregularAtWith_iff {Φ : Y → Set Z} {yHat : Y} {zHat : Z}
    {θ a b κ : ℝ} :
    IsHolderStronglyMetricallySubregularAtWith Φ yHat zHat θ a b κ ↔
      0 < θ ∧ 0 < a ∧ 0 < b ∧ 0 < κ ∧ zHat ∈ Φ yHat ∧
        ∀ y z, z ∈ Φ y → dist y yHat ≤ a → dist z zHat ≤ b →
          dist y yHat ≤ κ * (dist z zHat) ^ θ := Iff.rfl

/-- **Hölder strong metric subregularity (HSMs-R)** of a set-valued map `Φ : Y → Set Z` at
`(yHat, zHat)` with exponent `θ > 0`: `zHat ∈ Φ yHat` and there exist positive parameters
`a, b, κ > 0` certifying `IsHolderStronglyMetricallySubregularAtWith Φ yHat zHat θ a b κ`. -/
def IsHolderStronglyMetricallySubregularAt (Φ : Y → Set Z) (yHat : Y) (zHat : Z)
    (θ : ℝ) : Prop :=
  0 < θ ∧ zHat ∈ Φ yHat ∧
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ κ > (0 : ℝ),
      ∀ y z, z ∈ Φ y → dist y yHat ≤ a → dist z zHat ≤ b →
        dist y yHat ≤ κ * (dist z zHat) ^ θ

/-- Definitional unfolding of `IsHolderStronglyMetricallySubregularAt`. -/
theorem isHolderStronglyMetricallySubregularAt_def (Φ : Y → Set Z) (yHat : Y) (zHat : Z)
    (θ : ℝ) :
    IsHolderStronglyMetricallySubregularAt Φ yHat zHat θ =
      (0 < θ ∧ zHat ∈ Φ yHat ∧
        ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ κ > (0 : ℝ),
          ∀ y z, z ∈ Φ y → dist y yHat ≤ a → dist z zHat ≤ b →
            dist y yHat ≤ κ * (dist z zHat) ^ θ) := rfl

/-- Characterization of `IsHolderStronglyMetricallySubregularAt`. -/
@[simp, grind =]
theorem isHolderStronglyMetricallySubregularAt_iff {Φ : Y → Set Z} {yHat : Y} {zHat : Z}
    {θ : ℝ} :
    IsHolderStronglyMetricallySubregularAt Φ yHat zHat θ ↔
      0 < θ ∧ zHat ∈ Φ yHat ∧
        ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ κ > (0 : ℝ),
          ∀ y z, z ∈ Φ y → dist y yHat ≤ a → dist z zHat ≤ b →
            dist y yHat ≤ κ * (dist z zHat) ^ θ := Iff.rfl

/-- Equivalence between `IsHolderStronglyMetricallySubregularAt` and existence of explicit
parameters in `IsHolderStronglyMetricallySubregularAtWith`. -/
theorem isHolderStronglyMetricallySubregularAt_iff_exists_with {Φ : Y → Set Z} {yHat : Y}
    {zHat : Z} {θ : ℝ} :
    IsHolderStronglyMetricallySubregularAt Φ yHat zHat θ ↔
      ∃ a b κ, IsHolderStronglyMetricallySubregularAtWith Φ yHat zHat θ a b κ := by
  constructor
  · rintro ⟨hθ, hmem, a, ha, b, hb, κ, hκ, hbound⟩
    exact ⟨a, b, κ, hθ, ha, hb, hκ, hmem, hbound⟩
  · rintro ⟨a, b, κ, hθ, ha, hb, hκ, hmem, hbound⟩
    exact ⟨hθ, hmem, a, ha, b, hb, κ, hκ, hbound⟩

/-- **Strong metric subregularity (SMs-R)** on pseudometric spaces: the Lipschitz (`θ = 1`)
specialization of Hölder strong metric subregularity. -/
def IsStronglyMetricallySubregularAtMetric (Φ : Y → Set Z) (yHat : Y) (zHat : Z) : Prop :=
  IsHolderStronglyMetricallySubregularAt Φ yHat zHat 1

/-- Definitional unfolding of `IsStronglyMetricallySubregularAtMetric`. -/
theorem isStronglyMetricallySubregularAtMetric_def (Φ : Y → Set Z) (yHat : Y) (zHat : Z) :
    IsStronglyMetricallySubregularAtMetric Φ yHat zHat =
      IsHolderStronglyMetricallySubregularAt Φ yHat zHat 1 := rfl

/-- Direct metric characterization of Lipschitz strong metric subregularity (`θ = 1`). -/
@[simp, grind =]
theorem isStronglyMetricallySubregularAtMetric_iff {Φ : Y → Set Z} {yHat : Y} {zHat : Z} :
    IsStronglyMetricallySubregularAtMetric Φ yHat zHat ↔
      zHat ∈ Φ yHat ∧
        ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ κ > (0 : ℝ),
          ∀ y z, z ∈ Φ y → dist y yHat ≤ a → dist z zHat ≤ b →
            dist y yHat ≤ κ * dist z zHat := by
  simp only [isStronglyMetricallySubregularAtMetric_def, isHolderStronglyMetricallySubregularAt_iff,
    zero_lt_one, true_and, Real.rpow_one]

end Definitions

section BasicProperties

variable {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- Shrinking the localization radii `a`, `b` and enlarging the constant `κ` preserves
parameterized Hölder strong metric subregularity. -/
theorem IsHolderStronglyMetricallySubregularAtWith.mono_params {Φ : Y → Set Z} {yHat : Y}
    {zHat : Z} {θ a b κ a' b' κ' : ℝ}
    (h : IsHolderStronglyMetricallySubregularAtWith Φ yHat zHat θ a b κ)
    (ha' : 0 < a') (ha : a' ≤ a) (hb' : 0 < b') (hb : b' ≤ b) (hκ : κ ≤ κ') :
    IsHolderStronglyMetricallySubregularAtWith Φ yHat zHat θ a' b' κ' := by
  rcases h with ⟨hθ, _, _, hκ_pos, hmem, hbound⟩
  refine ⟨hθ, ha', hb', lt_of_lt_of_le hκ_pos hκ, hmem, fun y z hz hy hzd ↦ ?_⟩
  have h1 := hbound y z hz (hy.trans ha) (hzd.trans hb)
  have hrpow : 0 ≤ (dist z zHat) ^ θ := Real.rpow_nonneg dist_nonneg θ
  exact h1.trans (mul_le_mul_of_nonneg_right hκ hrpow)

/-- Parameterized Hölder strong metric subregularity implies the unparameterized property. -/
theorem IsHolderStronglyMetricallySubregularAtWith.to_unparameterized {Φ : Y → Set Z} {yHat : Y}
    {zHat : Z} {θ a b κ : ℝ}
    (h : IsHolderStronglyMetricallySubregularAtWith Φ yHat zHat θ a b κ) :
    IsHolderStronglyMetricallySubregularAt Φ yHat zHat θ :=
  isHolderStronglyMetricallySubregularAt_iff_exists_with.mpr ⟨a, b, κ, h⟩

/-- Monotonicity in the Hölder exponent: if `0 < θ₁ ≤ θ₂`, then Hölder strong metric subregularity
with exponent `θ₂` implies Hölder strong metric subregularity with exponent `θ₁`. -/
theorem isHolderStronglyMetricallySubregularAt_mono_exponent {Φ : Y → Set Z} {yHat : Y}
    {zHat : Z} {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ : θ₁ ≤ θ₂)
    (h : IsHolderStronglyMetricallySubregularAt Φ yHat zHat θ₂) :
    IsHolderStronglyMetricallySubregularAt Φ yHat zHat θ₁ := by
  rcases h with ⟨_, hmem, a, ha, b, hb, κ, hκ, hbound⟩
  refine ⟨hθ₁, hmem, a, ha, min b 1, lt_min hb zero_lt_one, κ, hκ, fun y z hz hy hzd ↦ ?_⟩
  have hle_b : dist z zHat ≤ b := hzd.trans (min_le_left b 1)
  have hle_1 : dist z zHat ≤ 1 := hzd.trans (min_le_right b 1)
  have h1 := hbound y z hz hy hle_b
  have hrpow : (dist z zHat) ^ θ₂ ≤ (dist z zHat) ^ θ₁ :=
    Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hle_1 hθ₁.le hθ
  exact h1.trans (mul_le_mul_of_nonneg_left hrpow hκ.le)

/-- Shrinking the graph of `Φ` while retaining `(yHat, zHat)` preserves Hölder strong metric
subregularity. -/
theorem IsHolderStronglyMetricallySubregularAt.of_sub_map {Φ Ψ : Y → Set Z} {yHat : Y} {zHat : Z}
    {θ : ℝ} (hΦ : IsHolderStronglyMetricallySubregularAt Φ yHat zHat θ)
    (hsub : ∀ y, Ψ y ⊆ Φ y) (hmem : zHat ∈ Ψ yHat) :
    IsHolderStronglyMetricallySubregularAt Ψ yHat zHat θ := by
  rcases hΦ with ⟨hθ, _, a, ha, b, hb, κ, hκ, hbound⟩
  exact ⟨hθ, hmem, a, ha, b, hb, κ, hκ, fun y z hz hy hzd ↦ hbound y z (hsub y hz) hy hzd⟩

/-- Pullback along a domain isometry preserves Hölder strong metric subregularity. -/
theorem IsHolderStronglyMetricallySubregularAt.of_isometry_dom {Y' : Type*} [PseudoMetricSpace Y']
    {Φ : Y → Set Z} {f : Y' → Y} (hf : Isometry f) {yHat : Y'} {zHat : Z} {θ : ℝ}
    (hΦ : IsHolderStronglyMetricallySubregularAt Φ (f yHat) zHat θ) :
    IsHolderStronglyMetricallySubregularAt (fun y' ↦ Φ (f y')) yHat zHat θ := by
  rcases hΦ with ⟨hθ, hmem, a, ha, b, hb, κ, hκ, hbound⟩
  refine ⟨hθ, hmem, a, ha, b, hb, κ, hκ, fun y' z hz hy' hzd ↦ ?_⟩
  rw [← hf.dist_eq y' yHat] at hy' ⊢
  exact hbound (f y') z hz hy' hzd

/-- Pushforward along a codomain isometry preserves Hölder strong metric subregularity. -/
theorem IsHolderStronglyMetricallySubregularAt.of_isometry_cod {Z' : Type*} [PseudoMetricSpace Z']
    {Φ : Y → Set Z} {g : Z → Z'} (hg : Isometry g) {yHat : Y} {zHat : Z} {θ : ℝ}
    (hΦ : IsHolderStronglyMetricallySubregularAt Φ yHat zHat θ) :
    IsHolderStronglyMetricallySubregularAt (fun y ↦ g '' Φ y) yHat (g zHat) θ := by
  rcases hΦ with ⟨hθ, hmem, a, ha, b, hb, κ, hκ, hbound⟩
  refine ⟨hθ, ⟨zHat, hmem, rfl⟩, a, ha, b, hb, κ, hκ, fun y z' hz' hy hzd ↦ ?_⟩
  rcases hz' with ⟨z, hz, rfl⟩
  rw [hg.dist_eq z zHat] at hzd ⊢
  exact hbound y z hz hy hzd

end BasicProperties

section Isolation

variable {Y Z : Type*} [MetricSpace Y] [PseudoMetricSpace Z]

/-- **Isolation of the reference solution**: on a metric space `Y`, Hölder strong metric
subregularity of `Φ` at `(yHat, zHat)` implies that `yHat` is an isolated point of the solution
set `{y | zHat ∈ Φ y}`. -/
theorem IsHolderStronglyMetricallySubregularAt.isolated_zero {Φ : Y → Set Z} {yHat : Y} {zHat : Z}
    {θ : ℝ} (h : IsHolderStronglyMetricallySubregularAt Φ yHat zHat θ) :
    ∃ a > (0 : ℝ), ∀ y, zHat ∈ Φ y → dist y yHat ≤ a → y = yHat := by
  rcases h with ⟨hθ, _, a, ha, b, hb, κ, _, hbound⟩
  refine ⟨a, ha, fun y hy hdist ↦ ?_⟩
  have hle := hbound y zHat hy hdist (by simpa [dist_self] using hb.le)
  rw [dist_self, Real.zero_rpow hθ.ne', mul_zero] at hle
  exact dist_le_zero.mp hle

end Isolation

section Witnesses

/-- **Positive witness on `ℝ`**: for any integer `k ≥ 1`, the singleton map `x ↦ {x ^ k}` is
Hölder strongly metrically subregular at `(0, 0)` with exponent `1 / k`. -/
theorem isHolderStronglyMetricallySubregularAt_pow_real {k : ℕ} (hk : 1 ≤ k) :
    IsHolderStronglyMetricallySubregularAt (fun x : ℝ ↦ ({x ^ k} : Set ℝ)) 0 0 (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hθ : 0 < 1 / (k : ℝ) := one_div_pos.mpr hk_pos
  refine ⟨hθ, by simp [zero_pow (Nat.ne_of_gt hk)], 1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one,
    fun y z hz _ _ ↦ ?_⟩
  have hzy : z = y ^ k := Set.mem_singleton_iff.mp hz
  subst hzy
  simp only [Real.dist_eq, sub_zero, one_mul, abs_pow]
  rw [← Real.rpow_natCast |y| k, ← Real.rpow_mul (abs_nonneg y)]
  have hmul : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_one_div_cancel hk_pos.ne'
  rw [hmul, Real.rpow_one]

/-- **Sharpness witness on `ℝ`**: the quadratic map `x ↦ {x ^ 2}` is not Lipschitz (`θ = 1`)
strongly metrically subregular at `(0, 0)` (while it is HSMs-R with exponent `1 / 2` by
`isHolderStronglyMetricallySubregularAt_pow_real`). -/
theorem not_isStronglyMetricallySubregularAtMetric_sq_real :
    ¬ IsStronglyMetricallySubregularAtMetric (fun x : ℝ ↦ ({x ^ 2} : Set ℝ)) 0 0 := by
  rw [isStronglyMetricallySubregularAtMetric_iff]
  rintro ⟨_, a, ha, b, hb, κ, hκ, hbound⟩
  let x : ℝ := min a (min (Real.sqrt b) (1 / (2 * κ)))
  have hx_pos : 0 < x := lt_min ha (lt_min (Real.sqrt_pos.mpr hb) (by positivity))
  have hx_le_a : x ≤ a := min_le_left _ _
  have hx_le_sqrt : x ≤ Real.sqrt b := (min_le_right _ _).trans (min_le_left _ _)
  have hx_le_inv : x ≤ 1 / (2 * κ) := (min_le_right _ _).trans (min_le_right _ _)
  have hxsq_le_b : x ^ 2 ≤ b := by
    calc x ^ 2 ≤ (Real.sqrt b) ^ 2 := by nlinarith [hx_pos.le, hx_le_sqrt]
      _ = b := Real.sq_sqrt hb.le
  have h1 := hbound x (x ^ 2) rfl
    (by simpa [Real.dist_eq, abs_of_pos hx_pos] using hx_le_a)
    (by simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg x)] using hxsq_le_b)
  simp only [Real.dist_eq, sub_zero, abs_of_pos hx_pos, abs_of_nonneg (sq_nonneg x)] at h1
  have h2 : κ * x ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hx_le_inv hκ.le
    have hEq : κ * (1 / (2 * κ)) = 1 / 2 := by field_simp [hκ.ne']
    linarith
  have h3 : κ * x ^ 2 ≤ (1 / 2) * x := by nlinarith [hx_pos.le]
  linarith

end Witnesses

end VariationalAnalysis
