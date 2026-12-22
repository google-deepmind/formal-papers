module

public import PaperLib.Geometry.DifferentialGeometry.FramedCurve.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spherical Legendre Curves and Framed Curve Embeddings

Formalization of spherical Legendre curves in the unit tangent bundle $T_1 S^2 \cong \Delta$
on nontrivial intervals $I \subseteq \mathbb{R}$, their spherical Frenet-type equations and
curvature invariants $(\alpha_s, \beta_s)$, canonical framed curve embeddings
$(\gamma_s, \gamma_s, \nu)$ and $(\gamma_s, \nu, \gamma_s)$, adapted-frame characterizations,
and singular and non-contact witnesses under standard Lean axioms.

## Main declarations

- `InnerProductGeometry.IsSphericalLegendreOn`, `InnerProductGeometry.sphericalMu`,
  `InnerProductGeometry.sphericalAlpha`, `InnerProductGeometry.sphericalBeta`
- `InnerProductGeometry.isRightHandedFrame3_sphericalLegendre`,
  `InnerProductGeometry.sphericalLegendre_frenet_equations`,
  `InnerProductGeometry.IsSphericalLegendreOn.isFramedCurveOn_self`,
  `InnerProductGeometry.IsSphericalLegendreOn.isFramedCurveOn_swap`
- `InnerProductGeometry.isSphericalLegendreOn_normalFrame_iff`,
  `InnerProductGeometry.isSphericalLegendreOn_mu_nu1_iff`,
  `InnerProductGeometry.isSphericalLegendreOn_mu_nu2_iff`,
  `InnerProductGeometry.eqOn_nu1_iff_adapted_and_framedAlpha_eq_framedM`,
  `InnerProductGeometry.exists_specialOrthogonal_of_isFramedCongruentOn_spherical`
- `InnerProductGeometry.singularSphericalBase`, `InnerProductGeometry.singularSphericalNu`,
  `InnerProductGeometry.isSphericalLegendreOn_singularSpherical`,
  `InnerProductGeometry.not_isSphericalLegendreOn_unit_noncontact`,
  `InnerProductGeometry.not_isSphericalLegendreOn_zero`

## References

* Nozomi Nakatsuyama, Masatomo Takahashi, *Bertrand types of regular curves and Bertrand framed
  curves in the Euclidean 3-space*, arXiv:2403.19138 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter Matrix Set Topology WithLp
open scoped ContDiff Interval Matrix RealInnerProductSpace

namespace InnerProductGeometry

/-! ### 1. Spherical Legendre Curves and Framed Embeddings -/

section SphericalHelpers
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma eq_of_hasDerivWithinAt_sph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f₁ f₂ : E} {I : Set ℝ} {t : ℝ} (hu : UniqueDiffWithinAt ℝ I t)
    (h₁ : HasDerivWithinAt f f₁ I t) (h₂ : HasDerivWithinAt f f₂ I t) : f₁ = f₂ :=
  (h₁.derivWithin hu).symm.trans (h₂.derivWithin hu)

private lemma contDiffOn_cross3_framed {f g : ℝ → ℝ³} {I : Set ℝ}
    (hf : ContDiffOn ℝ ∞ f I) (hg : ContDiffOn ℝ ∞ g I) :
    ContDiffOn ℝ ∞ (fun t ↦ cross3 (f t) (g t)) I := by
  have hfi := contDiffOn_euclidean.mp hf; have hgi := contDiffOn_euclidean.mp hg
  refine contDiffOn_euclidean.mpr fun i ↦ ?_; fin_cases i
  · simpa [cross3_apply_zero] using ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
  · simpa [cross3_apply_one] using ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
  · simpa [cross3_apply_two] using ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))

private lemma inner_derivWithin_eq_zero_of_norm_one {f : ℝ → ℝ³} {I : Set ℝ}
    (hI : IsNontrivialInterval I) (hf : ContDiffOn ℝ ∞ f I) (hnorm : ∀ s ∈ I, ‖f s‖ = 1)
    {t : ℝ} (ht : t ∈ I) : ⟪derivWithin f I t, f t⟫ = 0 := by
  have hfd := ((hf.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have h1 := eq_of_hasDerivWithinAt_sph (hI.uniqueDiffOn t ht) (hfd.inner ℝ hfd)
    ((hasDerivWithinAt_const t I (1 : ℝ)).congr
      (fun s hs ↦ by rw [real_inner_self_eq_norm_sq, hnorm s hs, one_pow])
      (by rw [real_inner_self_eq_norm_sq, hnorm t ht, one_pow]))
  linarith [real_inner_comm (derivWithin f I t) (f t)]

private lemma inner_toLp_vec3_framed (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp, ofLp_toLp,
    Matrix.vec3_dotProduct]; dsimp only [Matrix.cons_val]

private lemma norm_eq_one_of_sq_framed {a₀ a₁ a₂ : ℝ} (h : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 = 1) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, ← real_inner_self_eq_norm_sq, inner_toLp_vec3_framed]; linarith

private lemma norm_eq_one_trig_div_sqrt_two (θ c : ℝ) (hc : c ^ 2 = 1) :
    ‖(toLp 2 ![Real.cos θ / √2, Real.sin θ / √2, c / √2] : ℝ³)‖ = 1 := by
  refine norm_eq_one_of_sq_framed ?_
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc (Real.cos θ / √2) ^ 2 + (Real.sin θ / √2) ^ 2 + (c / √2) ^ 2
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2 + c ^ 2) / (√2) ^ 2 := by ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq θ, hc, hsq2]; norm_num

private lemma hasDerivAt_vec3_framed {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> [exact h₀; exact h₁; exact h₂]
end SphericalHelpers

section SphericalLegendre
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A pair `(γs, ν)` is a **spherical Legendre curve on `I`** if `γs, ν` are `C^∞` on `I`,
`(γs t, ν t) ∈ Δ` on `I`, and `⟪(γs)'_I(t), ν(t)⟫ = 0` on `I`. -/
def IsSphericalLegendreOn (I : Set ℝ) (γs ν : ℝ → ℝ³) : Prop :=
  ContDiffOn ℝ ∞ γs I ∧ ContDiffOn ℝ ∞ ν I ∧
    (∀ t ∈ I, ‖γs t‖ = 1 ∧ ‖ν t‖ = 1 ∧ ⟪γs t, ν t⟫ = 0) ∧
    (∀ t ∈ I, ⟪derivWithin γs I t, ν t⟫ = 0)

lemma isSphericalLegendreOn_def (I : Set ℝ) (γs ν : ℝ → ℝ³) :
    IsSphericalLegendreOn I γs ν ↔ ContDiffOn ℝ ∞ γs I ∧ ContDiffOn ℝ ∞ ν I ∧
      (∀ t ∈ I, ‖γs t‖ = 1 ∧ ‖ν t‖ = 1 ∧ ⟪γs t, ν t⟫ = 0) ∧
      (∀ t ∈ I, ⟪derivWithin γs I t, ν t⟫ = 0) := Iff.rfl

@[simp, grind =] lemma isSphericalLegendreOn_iff {I : Set ℝ} {γs ν : ℝ → ℝ³} :
    IsSphericalLegendreOn I γs ν ↔ ContDiffOn ℝ ∞ γs I ∧ ContDiffOn ℝ ∞ ν I ∧
      (∀ t ∈ I, ‖γs t‖ = 1 ∧ ‖ν t‖ = 1 ∧ ⟪γs t, ν t⟫ = 0) ∧
      (∀ t ∈ I, ⟪derivWithin γs I t, ν t⟫ = 0) := Iff.rfl

namespace IsSphericalLegendreOn
variable {I : Set ℝ} {γs ν : ℝ → ℝ³}
theorem mono (hs : IsSphericalLegendreOn I γs ν) {J : Set ℝ} (hJI : J ⊆ I) :
    IsSphericalLegendreOn J γs ν := by
  refine ⟨hs.1.mono hJI, hs.2.1.mono hJI, fun t ht ↦ hs.2.2.1 t (hJI ht), fun t ht ↦ ?_⟩
  by_cases htu : UniqueDiffWithinAt ℝ J t
  · rw [(((hs.1.differentiableOn (by simp)) t (hJI ht)).hasDerivWithinAt.mono hJI).derivWithin htu]
    exact hs.2.2.2 t (hJI ht)
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt htu]

theorem congr (hs : IsSphericalLegendreOn I γs ν) {γs' ν' : ℝ → ℝ³}
    (h0 : EqOn γs' γs I) (h1 : EqOn ν' ν I) : IsSphericalLegendreOn I γs' ν' :=
  ⟨hs.1.congr h0, hs.2.1.congr h1, fun t ht ↦ by rw [h0 ht, h1 ht]; exact hs.2.2.1 t ht,
    fun t ht ↦ by rw [derivWithin_congr h0 (h0 ht), h1 ht]; exact hs.2.2.2 t ht⟩
end IsSphericalLegendreOn

/-- Completing unit vector `μ_s(t) = γ_s(t) × ν(t)` of a spherical Legendre curve. -/
def sphericalMu (γs ν : ℝ → ℝ³) (t : ℝ) : ℝ³ := cross3 (γs t) (ν t)

lemma sphericalMu_def (γs ν : ℝ → ℝ³) (t : ℝ) : sphericalMu γs ν t = cross3 (γs t) (ν t) := rfl

@[simp] lemma sphericalMu_const (u v : ℝ³) (t : ℝ) :
    sphericalMu (fun _ ↦ u) (fun _ ↦ v) t = cross3 u v := rfl

/-- First spherical curvature `α_s(t) = ⟪(γ_s)'_I(t), μ_s(t)⟫`. -/
def sphericalAlpha (γs ν : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) : ℝ :=
  ⟪derivWithin γs I t, sphericalMu γs ν t⟫

lemma sphericalAlpha_def (γs ν : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) :
    sphericalAlpha γs ν I t = ⟪derivWithin γs I t, sphericalMu γs ν t⟫ := rfl

@[simp] lemma sphericalAlpha_const_left (u : ℝ³) (ν : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) :
    sphericalAlpha (fun _ ↦ u) ν I t = 0 := by simp [sphericalAlpha_def]

/-- Second spherical curvature `β_s(t) = ⟪ν'_I(t), μ_s(t)⟫`. -/
def sphericalBeta (γs ν : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) : ℝ :=
  ⟪derivWithin ν I t, sphericalMu γs ν t⟫

lemma sphericalBeta_def (γs ν : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) :
    sphericalBeta γs ν I t = ⟪derivWithin ν I t, sphericalMu γs ν t⟫ := rfl

@[simp] lemma sphericalBeta_const_right (γs : ℝ → ℝ³) (v : ℝ³) (I : Set ℝ) (t : ℝ) :
    sphericalBeta γs (fun _ ↦ v) I t = 0 := by simp [sphericalBeta_def]

section SphericalCalculus
variable {I : Set ℝ} {γs ν : ℝ → ℝ³} (hs : IsSphericalLegendreOn I γs ν)
include hs
/-- At every `t ∈ I`, `(γs t, ν t, sphericalMu γs ν t)` is a right-handed orthonormal frame. -/
theorem isRightHandedFrame3_sphericalLegendre {t : ℝ} (ht : t ∈ I) :
    IsRightHandedFrame3 (γs t) (ν t) (sphericalMu γs ν t) :=
  (isRightHandedFrame3_iff _ _ _).mpr
    ⟨(hs.2.2.1 t ht).1, (hs.2.2.1 t ht).2.1, (hs.2.2.1 t ht).2.2, sphericalMu_def γs ν t⟩

/-- `sphericalMu γs ν` is `C^∞` on `I`. -/
theorem contDiffOn_sphericalMu : ContDiffOn ℝ ∞ (sphericalMu γs ν) I := by
  rw [show sphericalMu γs ν = _ from funext (sphericalMu_def γs ν)]
  exact contDiffOn_cross3_framed hs.1 hs.2.1

/-- Canonical framed embedding `(γs, γs, ν)` of a spherical Legendre curve on `I`. -/
theorem IsSphericalLegendreOn.isFramedCurveOn_self (hI : IsNontrivialInterval I) :
    IsFramedCurveOn I γs γs ν :=
  ⟨hs.1, hs.1, hs.2.1, hs.2.2.1, fun t ht ↦
    ⟨inner_derivWithin_eq_zero_of_norm_one hI hs.1 (fun s hsm ↦ (hs.2.2.1 s hsm).1) ht,
      hs.2.2.2 t ht⟩⟩

/-- Curvatures for `(γs, γs, ν)`: `μ = μ_s` and `(ℓ, m, n, α) = (0, α_s, β_s, α_s)`. -/
theorem framed_self_of_isSphericalLegendreOn {t : ℝ} (ht : t ∈ I) :
    framedMu γs ν t = sphericalMu γs ν t ∧ framedEll γs ν I t = 0 ∧
      framedM γs ν I t = sphericalAlpha γs ν I t ∧ framedN γs ν I t = sphericalBeta γs ν I t ∧
      framedAlpha γs γs ν I t = sphericalAlpha γs ν I t :=
  ⟨rfl, by rw [framedEll_def]; exact hs.2.2.2 t ht, rfl, rfl, rfl⟩

section SphericalNontrivial
variable (hI : IsNontrivialInterval I)
include hI
/-- `sphericalAlpha γs ν I` is `C^∞` on `I`. -/
theorem contDiffOn_sphericalAlpha : ContDiffOn ℝ ∞ (sphericalAlpha γs ν I) I := by
  rw [show sphericalAlpha γs ν I = _ from funext (sphericalAlpha_def γs ν I)]
  exact (hs.1.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)).inner ℝ (contDiffOn_sphericalMu hs)

/-- `sphericalBeta γs ν I` is `C^∞` on `I`. -/
theorem contDiffOn_sphericalBeta : ContDiffOn ℝ ∞ (sphericalBeta γs ν I) I := by
  rw [show sphericalBeta γs ν I = _ from funext (sphericalBeta_def γs ν I)]
  exact (hs.2.1.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)).inner ℝ (contDiffOn_sphericalMu hs)

/-- First spherical Frenet equation (`HasDerivWithinAt` form): `(γ_s)'_I = α_s • μ_s`. -/
theorem hasDerivWithinAt_sphericalBase {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt γs (sphericalAlpha γs ν I t • sphericalMu γs ν t) I t :=
  hasDerivWithinAt_eq_framedAlpha_smul_framedMu (hs.isFramedCurveOn_self hI) ht

/-- First spherical Frenet equation (`derivWithin` form): `(γ_s)'_I = α_s • μ_s`. -/
theorem derivWithin_sphericalBase {t : ℝ} (ht : t ∈ I) :
    derivWithin γs I t = sphericalAlpha γs ν I t • sphericalMu γs ν t :=
  (hasDerivWithinAt_sphericalBase hs hI ht).derivWithin (hI.uniqueDiffOn t ht)

/-- Second spherical Frenet equation (`HasDerivWithinAt` form): `ν'_I = β_s • μ_s`. -/
theorem hasDerivWithinAt_sphericalNu {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt ν (sphericalBeta γs ν I t • sphericalMu γs ν t) I t := by
  have h2 := hasDerivWithinAt_framedNu2 (hs.isFramedCurveOn_self hI) hI ht
  have hℓ0 : framedEll γs ν I t = 0 := by rw [framedEll_def]; exact hs.2.2.2 t ht
  rw [hℓ0, neg_zero, zero_smul, zero_add] at h2; exact h2

/-- Second spherical Frenet equation (`derivWithin` form): `ν'_I = β_s • μ_s`. -/
theorem derivWithin_sphericalNu {t : ℝ} (ht : t ∈ I) :
    derivWithin ν I t = sphericalBeta γs ν I t • sphericalMu γs ν t :=
  (hasDerivWithinAt_sphericalNu hs hI ht).derivWithin (hI.uniqueDiffOn t ht)

/-- Third spherical Frenet equation (`HasDerivWithinAt` form): `(μ_s)'_I = -α_s • γ_s - β_s • ν`. -/
theorem hasDerivWithinAt_sphericalMu {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (sphericalMu γs ν)
      ((-sphericalAlpha γs ν I t) • γs t + (-sphericalBeta γs ν I t) • ν t) I t :=
  hasDerivWithinAt_framedMu (hs.isFramedCurveOn_self hI) hI ht

/-- Third spherical Frenet equation (`derivWithin` form): `(μ_s)'_I = -α_s • γ_s - β_s • ν`. -/
theorem derivWithin_sphericalMu {t : ℝ} (ht : t ∈ I) :
    derivWithin (sphericalMu γs ν) I t =
      (-sphericalAlpha γs ν I t) • γs t + (-sphericalBeta γs ν I t) • ν t :=
  (hasDerivWithinAt_sphericalMu hs hI ht).derivWithin (hI.uniqueDiffOn t ht)

/-- **Spherical Frenet-type equations** on a nontrivial interval `I`. -/
theorem sphericalLegendre_frenet_equations {t : ℝ} (ht : t ∈ I) :
    derivWithin γs I t = sphericalAlpha γs ν I t • sphericalMu γs ν t ∧
      derivWithin ν I t = sphericalBeta γs ν I t • sphericalMu γs ν t ∧
      derivWithin (sphericalMu γs ν) I t =
        (-sphericalAlpha γs ν I t) • γs t + (-sphericalBeta γs ν I t) • ν t :=
  ⟨derivWithin_sphericalBase hs hI ht, derivWithin_sphericalNu hs hI ht,
    derivWithin_sphericalMu hs hI ht⟩

/-- Swapped canonical framed embedding `(γs, ν, γs)`. -/
theorem IsSphericalLegendreOn.isFramedCurveOn_swap : IsFramedCurveOn I γs ν γs :=
  InnerProductGeometry.isFramedCurveOn_swap (hs.isFramedCurveOn_self hI)

/-- Curvatures for `(γs, ν, γs)`: `μ_swap = -μ_s` and `(0, -β_s, -α_s, -α_s)`. -/
theorem framed_swap_of_isSphericalLegendreOn {t : ℝ} (ht : t ∈ I) :
    framedMu ν γs t = -sphericalMu γs ν t ∧ framedEll ν γs I t = 0 ∧
      framedM ν γs I t = -sphericalBeta γs ν I t ∧ framedN ν γs I t = -sphericalAlpha γs ν I t ∧
      framedAlpha γs ν γs I t = -sphericalAlpha γs ν I t := by
  refine ⟨framedMu_swap γs ν t, ?_, by rw [framedM_swap γs ν I t]; rfl,
    by rw [framedN_swap γs ν I t]; rfl, by rw [framedAlpha_swap γs γs ν I t]; rfl⟩
  rw [framedEll_swap (hs.isFramedCurveOn_self hI) hI ht, framedEll_def, hs.2.2.2 t ht, neg_zero]
end SphericalNontrivial
end SphericalCalculus

section SphericalCharacterizations
variable {I : Set ℝ} (hI : IsNontrivialInterval I) {γ ν₁ ν₂ : ℝ → ℝ³}
  (hγ : IsFramedCurveOn I γ ν₁ ν₂)
include hI hγ
omit hI in
/-- The normal frame pair `(ν₁, ν₂)` is a spherical Legendre curve on `I` iff `ℓ ≡ 0` on `I`. -/
theorem isSphericalLegendreOn_normalFrame_iff :
    IsSphericalLegendreOn I ν₁ ν₂ ↔ ∀ t ∈ I, framedEll ν₁ ν₂ I t = 0 := by
  simp only [isSphericalLegendreOn_iff, framedEll_def]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨hγ.contDiffOn_nu1, hγ.contDiffOn_nu2, hγ.2.2.2.1, h⟩⟩

omit hI hγ in
/-- When `(ν₁, ν₂)` is viewed as a spherical pair, its spherical invariants equal `(μ, m, n)`. -/
theorem sphericalCurvatures_normalFrame_eq (t : ℝ) :
    sphericalMu ν₁ ν₂ t = framedMu ν₁ ν₂ t ∧
      sphericalAlpha ν₁ ν₂ I t = framedM ν₁ ν₂ I t ∧
      sphericalBeta ν₁ ν₂ I t = framedN ν₁ ν₂ I t := ⟨rfl, rfl, rfl⟩

/-- `(μ, ν₁)` is a spherical Legendre curve on `I` iff `m ≡ 0` on `I`. -/
theorem isSphericalLegendreOn_mu_nu1_iff :
    IsSphericalLegendreOn I (framedMu ν₁ ν₂) ν₁ ↔ ∀ t ∈ I, framedM ν₁ ν₂ I t = 0 := by
  have hc : ∀ t ∈ I, ⟪derivWithin (framedMu ν₁ ν₂) I t, ν₁ t⟫ = -framedM ν₁ ν₂ I t :=
    fun t ht ↦ by
      have hf := isRightHandedFrame3_framed hγ ht
      rw [derivWithin_framedMu hγ hI ht, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, hf.inner_t_t, hf.inner_n_t, mul_one, mul_zero, add_zero]
  refine ⟨fun hs t ht ↦ ?_, fun hm ↦ ⟨contDiffOn_framedMu hγ, hγ.contDiffOn_nu1,
    fun t ht ↦ ⟨(isRightHandedFrame3_framed hγ ht).norm_b,
      (isRightHandedFrame3_framed hγ ht).norm_t, (isRightHandedFrame3_framed hγ ht).inner_b_t⟩,
    fun t ht ↦ by rw [hc t ht, hm t ht, neg_zero]⟩⟩
  have h0 := hs.2.2.2 t ht; rw [hc t ht, neg_eq_zero] at h0; exact h0

/-- `(μ, ν₂)` is a spherical Legendre curve on `I` iff `n ≡ 0` on `I`. -/
theorem isSphericalLegendreOn_mu_nu2_iff :
    IsSphericalLegendreOn I (framedMu ν₁ ν₂) ν₂ ↔ ∀ t ∈ I, framedN ν₁ ν₂ I t = 0 := by
  have hc : ∀ t ∈ I, ⟪derivWithin (framedMu ν₁ ν₂) I t, ν₂ t⟫ = -framedN ν₁ ν₂ I t :=
    fun t ht ↦ by
      have hf := isRightHandedFrame3_framed hγ ht
      rw [derivWithin_framedMu hγ hI ht, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, hf.inner_t_n, hf.inner_n_n, mul_zero, mul_one, zero_add]
  refine ⟨fun hs t ht ↦ ?_, fun hn ↦ ⟨contDiffOn_framedMu hγ, hγ.contDiffOn_nu2,
    fun t ht ↦ ⟨(isRightHandedFrame3_framed hγ ht).norm_b,
      (isRightHandedFrame3_framed hγ ht).norm_n, (isRightHandedFrame3_framed hγ ht).inner_b_n⟩,
    fun t ht ↦ by rw [hc t ht, hn t ht, neg_zero]⟩⟩
  have h0 := hs.2.2.2 t ht; rw [hc t ht, neg_eq_zero] at h0; exact h0

/-- Characterization of spherical base curves `γ = ν₁` on `I`: `γ = ν₁` on `I` iff `ℓ ≡ 0`,
`α ≡ m`, and `γ t₀ = ν₁ t₀` for some `t₀ ∈ I`. -/
theorem eqOn_nu1_iff_adapted_and_framedAlpha_eq_framedM :
    (∀ t ∈ I, γ t = ν₁ t) ↔
      (∀ t ∈ I, framedEll ν₁ ν₂ I t = 0) ∧
        (∀ t ∈ I, framedAlpha γ ν₁ ν₂ I t = framedM ν₁ ν₂ I t) ∧
        (∃ t₀ ∈ I, γ t₀ = ν₁ t₀) := by
  constructor
  · intro heq; obtain ⟨t₀, ht₀⟩ := hI.nonempty
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, t₀, ht₀, heq t₀ ht₀⟩
    · rw [framedEll_def, ← derivWithin_congr heq (heq t ht)]; exact hγ.inner_derivWithin_nu2 ht
    · rw [framedAlpha_def, framedM_def, derivWithin_congr heq (heq t ht)]
  · rintro ⟨hℓ, hαm, t₀, ht₀, h0⟩ t ht
    have hd : ∀ s ∈ I, derivWithin (fun r ↦ γ r - ν₁ r) I s = 0 := fun s hs ↦ by
      have hsub := ((hγ.contDiffOn_base.differentiableOn (by simp) s hs).hasDerivWithinAt).sub
        ((hγ.contDiffOn_nu1.differentiableOn (by simp) s hs).hasDerivWithinAt)
      change HasDerivWithinAt (fun r ↦ γ r - ν₁ r)
        (derivWithin γ I s - derivWithin ν₁ I s) I s at hsub
      rw [hsub.derivWithin (hI.uniqueDiffOn s hs),
        derivWithin_eq_framedAlpha_smul_framedMu hγ hs, derivWithin_framedNu1 hγ hI hs,
        hℓ s hs, zero_smul, zero_add, hαm s hs, sub_self]
    exact sub_eq_zero.mp ((eq_const_of_derivWithin_eq_zero hI
      ((hγ.contDiffOn_base.differentiableOn (by simp)).sub
        (hγ.contDiffOn_nu1.differentiableOn (by simp))) hd ht ht₀).trans (sub_eq_zero.mpr h0))

/-- When `γ = ν₁` on `I`, `(γ, ν₂)` is spherical Legendre with curvatures `(m, n)`. -/
theorem isSphericalLegendreOn_of_eqOn_nu1 (heq : ∀ t ∈ I, γ t = ν₁ t) :
    IsSphericalLegendreOn I γ ν₂ ∧
      (∀ t ∈ I, sphericalAlpha γ ν₂ I t = framedM ν₁ ν₂ I t) ∧
      (∀ t ∈ I, sphericalBeta γ ν₂ I t = framedN ν₁ ν₂ I t) := by
  have hs := (isSphericalLegendreOn_normalFrame_iff hγ).mpr
    ((eqOn_nu1_iff_adapted_and_framedAlpha_eq_framedM hI hγ).mp heq).1
  refine ⟨hs.congr heq (fun _ _ ↦ rfl), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [sphericalAlpha_def, framedM_def, sphericalMu_def, framedMu_def,
      derivWithin_congr heq (heq t ht), heq t ht]
  · rw [sphericalBeta_def, framedN_def, sphericalMu_def, framedMu_def, heq t ht]
end SphericalCharacterizations

/-- If two spherical Legendre framed embeddings `(γs, γs, ν)` and `(γs', γs', ν')` on `I` are
congruent via `(A, b) ∈ SO(3) × ℝ³`, then `b = 0`. -/
theorem translation_eq_zero_of_isFramedCongruentOn_spherical {I : Set ℝ}
    (hI : IsNontrivialInterval I) {γs ν γs' ν' : ℝ → ℝ³}
    {A : Matrix (Fin 3) (Fin 3) ℝ} (b : ℝ³)
    (hEq : ∀ t ∈ I, γs' t = toLp 2 (A *ᵥ ofLp (γs t)) + b ∧
      γs' t = toLp 2 (A *ᵥ ofLp (γs t)) ∧ ν' t = toLp 2 (A *ᵥ ofLp (ν t))) :
    b = 0 ∧ ∀ t ∈ I, γs' t = toLp 2 (A *ᵥ ofLp (γs t)) ∧ ν' t = toLp 2 (A *ᵥ ofLp (ν t)) := by
  obtain ⟨t₀, ht₀⟩ := hI.nonempty; rcases hEq t₀ ht₀ with ⟨h1, h2, _⟩
  exact ⟨by simpa using h1.symm.trans h2, fun t ht ↦ ⟨(hEq t ht).2.1, (hEq t ht).2.2⟩⟩

/-- Congruent spherical Legendre embeddings `(γs, γs, ν)` and `(γs', γs', ν')` are related by a
pure rotation `A ∈ SO(3)` with zero translation. -/
theorem exists_specialOrthogonal_of_isFramedCongruentOn_spherical {I : Set ℝ}
    (hI : IsNontrivialInterval I) {γs ν γs' ν' : ℝ → ℝ³}
    (hc : IsFramedCongruentOn I γs γs ν γs' γs' ν') :
    ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ t ∈ I,
      γs' t = toLp 2 (A *ᵥ ofLp (γs t)) ∧ ν' t = toLp 2 (A *ᵥ ofLp (ν t)) := by
  rcases hc with ⟨A, hA, b, hEq⟩
  exact ⟨A, hA, (translation_eq_zero_of_isFramedCongruentOn_spherical hI b hEq).2⟩
end SphericalLegendre

/-! ### 2. Spherical Legendre Witnesses -/

section SphericalWitnesses
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Base curve `(1/√2)(cos (t²/2), sin (t²/2), 1)` of the singular spherical Legendre witness. -/
def singularSphericalBase (t : ℝ) : ℝ³ :=
  toLp 2 ![Real.cos (t ^ 2 / 2) / √2, Real.sin (t ^ 2 / 2) / √2, 1 / √2]

/-- Normal field `(1/√2)(cos (t²/2), sin (t²/2), -1)` of the singular spherical witness. -/
def singularSphericalNu (t : ℝ) : ℝ³ :=
  toLp 2 ![Real.cos (t ^ 2 / 2) / √2, Real.sin (t ^ 2 / 2) / √2, -1 / √2]

/-- Positive witness: `(singularSphericalBase, singularSphericalNu)` is spherical Legendre on
`Set.univ`. -/
theorem isSphericalLegendreOn_singularSpherical :
    IsSphericalLegendreOn univ singularSphericalBase singularSphericalNu := by
  have hθ_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ 2 / 2) := (contDiff_id.pow 2).div_const 2
  have h0_cd : ContDiff ℝ ∞ singularSphericalBase := contDiff_euclidean.mpr fun i ↦ by
    fin_cases i <;> [exact (Real.contDiff_cos.comp hθ_cd).div_const _;
      exact (Real.contDiff_sin.comp hθ_cd).div_const _; exact contDiff_const]
  have h1_cd : ContDiff ℝ ∞ singularSphericalNu := contDiff_euclidean.mpr fun i ↦ by
    fin_cases i <;> [exact (Real.contDiff_cos.comp hθ_cd).div_const _;
      exact (Real.contDiff_sin.comp hθ_cd).div_const _; exact contDiff_const]
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨h0_cd.contDiffOn, h1_cd.contDiffOn, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · refine ⟨norm_eq_one_trig_div_sqrt_two (t ^ 2 / 2) 1 (by norm_num),
      norm_eq_one_trig_div_sqrt_two (t ^ 2 / 2) (-1) (by norm_num), ?_⟩
    rw [singularSphericalBase, singularSphericalNu, inner_toLp_vec3_framed]
    calc Real.cos (t ^ 2 / 2) / √2 * (Real.cos (t ^ 2 / 2) / √2) +
        Real.sin (t ^ 2 / 2) / √2 * (Real.sin (t ^ 2 / 2) / √2) + 1 / √2 * (-1 / √2)
        = (Real.cos (t ^ 2 / 2) ^ 2 + Real.sin (t ^ 2 / 2) ^ 2 - 1) / (√2) ^ 2 := by ring
      _ = 0 := by rw [Real.cos_sq_add_sin_sq (t ^ 2 / 2), sub_self, zero_div]
  · have hθd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    have hdx_raw := ((Real.hasDerivAt_cos (t ^ 2 / 2)).comp t hθd).div_const √2
    change HasDerivAt (fun s ↦ Real.cos (s ^ 2 / 2) / √2) _ t at hdx_raw
    have hdy_raw := ((Real.hasDerivAt_sin (t ^ 2 / 2)).comp t hθd).div_const √2
    change HasDerivAt (fun s ↦ Real.sin (s ^ 2 / 2) / √2) _ t at hdy_raw
    have hd : derivWithin singularSphericalBase univ t =
        toLp 2 ![-Real.sin (t ^ 2 / 2) * t / √2, Real.cos (t ^ 2 / 2) * t / √2, 0] := by
      rw [derivWithin_univ]
      exact (hasDerivAt_vec3_framed (hdx_raw.congr_deriv (by ring))
        (hdy_raw.congr_deriv (by ring)) (hasDerivAt_const t _)).deriv
    rw [hd, singularSphericalNu, inner_toLp_vec3_framed]; ring

/-- Negative witness: `(cos t, sin t, 0)` paired with `(-sin t, cos t, 0)` violates the spherical
Legendre contact condition on any nontrivial interval `I`. -/
theorem not_isSphericalLegendreOn_unit_noncontact {I : Set ℝ} (hI : IsNontrivialInterval I) :
    ¬ IsSphericalLegendreOn I (fun t ↦ (toLp 2 ![Real.cos t, Real.sin t, 0] : ℝ³))
      (fun t ↦ (toLp 2 ![-Real.sin t, Real.cos t, 0] : ℝ³)) := fun hsl ↦ by
  obtain ⟨t, ht⟩ := hI.nonempty
  have hd : derivWithin (fun s ↦ (toLp 2 ![Real.cos s, Real.sin s, 0] : ℝ³)) I t =
      toLp 2 ![-Real.sin t, Real.cos t, 0] :=
    (hasDerivAt_vec3_framed ((Real.hasDerivAt_cos t).congr_deriv (by ring))
      (Real.hasDerivAt_sin t) (hasDerivAt_const t (0 : ℝ))).hasDerivWithinAt.derivWithin
      (hI.uniqueDiffOn t ht)
  have h0 := hsl.2.2.2 t ht; rw [hd, inner_toLp_vec3_framed] at h0
  have h1 : (-Real.sin t) * (-Real.sin t) + Real.cos t * Real.cos t + 0 * 0 = 1 := by
    linear_combination Real.sin_sq_add_cos_sq t
  linarith

/-- Negative witness: the zero pair on a nonempty set `I` is not spherical Legendre. -/
theorem not_isSphericalLegendreOn_zero {I : Set ℝ} (hI : I.Nonempty) :
    ¬ IsSphericalLegendreOn I (fun _ ↦ (0 : ℝ³)) (fun _ ↦ 0) := fun hsl ↦ by
  obtain ⟨t, ht⟩ := hI; have h1 := (hsl.2.2.1 t ht).1; rw [norm_zero] at h1; norm_num at h1

end SphericalWitnesses
end InnerProductGeometry
