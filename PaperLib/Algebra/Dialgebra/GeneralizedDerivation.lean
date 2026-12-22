module

public import PaperLib.Algebra.Dialgebra.Basic
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Generalized $(\rho, \tau, \sigma)$-Derivations of Dialgebras

General theory of $(\rho, \tau, \sigma)$-derivations of dialgebras over a commutative ring `R`,
extending `DialgebraModule` and `DialgebraDerivation` from `PaperLib.Algebra.Dialgebra.Basic`.

For parameters `ρ, τ, σ : R`, an `R`-linear endomorphism `d : A →ₗ[R] A` of a dialgebra
`(A, ⊣, ⊢)` is a $(\rho, \tau, \sigma)$-derivation if for all `x, y : A`,
`ρ • d (x ⊣ y) = τ • (d x ⊣ y) + σ • (x ⊣ d y)` and
`ρ • d (x ⊢ y) = τ • (d x ⊢ y) + σ • (x ⊢ d y)`.
At `(1, 1, 1)` this recovers ordinary dialgebra derivations `DialgebraDerivation R A`, while at
`(0, 0, 0)` every `R`-linear endomorphism qualifies.

## Main declarations

- `DialgebraModule.IsRhoTauSigmaDerivation`, `DialgebraModule.isRhoTauSigmaDerivation_iff`
- `DialgebraModule.rhoTauSigmaDerivationSubmodule`,
  `DialgebraModule.mem_rhoTauSigmaDerivationSubmodule_iff`
- `DialgebraModule.isRhoTauSigmaDerivation_one_one_one_iff_exists_dialgebraDerivation`,
  `DialgebraModule.rhoTauSigmaDerivationSubmodule_one_one_one_eq_range`,
  `DialgebraModule.rhoTauSigmaDerivationSubmodule_zero_zero_zero_eq_top`
- `DialgebraModule.rhoTauSigmaDerivationSubmodule_smul_unit`,
  `DialgebraModule.rhoTauSigmaDerivationSubmodule_eq_one_div_of_ne_zero`,
  `DialgebraModule.rhoTauSigmaDerivationSubmodule_zero_eq_zero_one_div`,
  `DialgebraModule.rhoTauSigmaDerivationSubmodule_zero_zero_eq_zero_zero_one`
- `DialgebraModule.commutator_mem_rhoTauSigmaDerivationSubmodule`,
  `DialgebraDerivation.instBracket`, `DialgebraDerivation.instLieRing`,
  `DialgebraDerivation.instLieAlgebra`,
  `DialgebraModule.IsCharacteristicallyNilpotent`
- `DialgebraModule.rhoTauSigmaDerivationEquiv`,
  `DialgebraModule.finrank_rhoTauSigmaDerivationSubmodule_eq_of_equiv`
- `DialgebraModule.mem_rhoTauSigmaDerivationSubmodule_iff_basis`

## References

* Basdouri Imed, Bouzid Mosbahi, *Classification of ($\rho,\tau,\sigma$)-derivations of
  two-dimensional left-symmetric dialgebras*, arXiv:2411.05716 (2024) (source licensed under CC
  BY 4.0).
-/

public section

namespace DialgebraModule

universe u v w

section Definitions

variable (R : Type u) (A : Type v) [CommRing R] [DialgebraRing A] [DialgebraModule R A]

/-- An `R`-linear endomorphism `d : A →ₗ[R] A` is a $(\rho, \tau, \sigma)$-derivation of the
dialgebra `A` if `ρ • d (x ⊣ y) = τ • (d x ⊣ y) + σ • (x ⊣ d y)` and
`ρ • d (x ⊢ y) = τ • (d x ⊢ y) + σ • (x ⊢ d y)` for all `x, y : A`. -/
def IsRhoTauSigmaDerivation (ρ τ σ : R) (d : A →ₗ[R] A) : Prop :=
  (∀ x y : A,
    ρ • d (DialgebraRing.dashv x y) =
      τ • DialgebraRing.dashv (d x) y + σ • DialgebraRing.dashv x (d y)) ∧
  (∀ x y : A,
    ρ • d (DialgebraRing.vdash x y) =
      τ • DialgebraRing.vdash (d x) y + σ • DialgebraRing.vdash x (d y))

variable {R A}

/-- Definitional unfolding of `DialgebraModule.IsRhoTauSigmaDerivation`. -/
theorem isRhoTauSigmaDerivation_def {ρ τ σ : R} {d : A →ₗ[R] A} :
    IsRhoTauSigmaDerivation R A ρ τ σ d ↔
      (∀ x y : A,
        ρ • d (DialgebraRing.dashv x y) =
          τ • DialgebraRing.dashv (d x) y + σ • DialgebraRing.dashv x (d y)) ∧
      (∀ x y : A,
        ρ • d (DialgebraRing.vdash x y) =
          τ • DialgebraRing.vdash (d x) y + σ • DialgebraRing.vdash x (d y)) :=
  Iff.rfl

/-- Characterization of `DialgebraModule.IsRhoTauSigmaDerivation`. -/
theorem isRhoTauSigmaDerivation_iff {ρ τ σ : R} {d : A →ₗ[R] A} :
    IsRhoTauSigmaDerivation R A ρ τ σ d ↔
      (∀ x y : A,
        ρ • d (DialgebraRing.dashv x y) =
          τ • DialgebraRing.dashv (d x) y + σ • DialgebraRing.dashv x (d y)) ∧
      (∀ x y : A,
        ρ • d (DialgebraRing.vdash x y) =
          τ • DialgebraRing.vdash (d x) y + σ • DialgebraRing.vdash x (d y)) :=
  Iff.rfl

variable (R A)

/-- The `R`-submodule of `Module.End R A` consisting of all $(\rho, \tau, \sigma)$-derivations
of the dialgebra `A`. -/
def rhoTauSigmaDerivationSubmodule (ρ τ σ : R) : Submodule R (Module.End R A) where
  carrier := {d : Module.End R A | IsRhoTauSigmaDerivation R A ρ τ σ d}
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  add_mem' {d₁ d₂} hd₁ hd₂ := by
    rcases hd₁ with ⟨h1L, h1R⟩
    rcases hd₂ with ⟨h2L, h2R⟩
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · simp only [LinearMap.add_apply, smul_add, h1L x y, h2L x y,
        DialgebraRing.add_dashv, DialgebraRing.dashv_add]
      abel
    · simp only [LinearMap.add_apply, smul_add, h1R x y, h2R x y,
        DialgebraRing.add_vdash, DialgebraRing.vdash_add]
      abel
  smul_mem' r {d} hd := by
    rcases hd with ⟨hL, hR⟩
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · simp only [LinearMap.smul_apply, smul_comm ρ r, hL x y, smul_add,
        DialgebraModule.smul_dashv, DialgebraModule.dashv_smul, smul_comm τ r, smul_comm σ r]
    · simp only [LinearMap.smul_apply, smul_comm ρ r, hR x y, smul_add,
        DialgebraModule.smul_vdash, DialgebraModule.vdash_smul, smul_comm τ r, smul_comm σ r]

variable {R A}

/-- Membership characterization for `DialgebraModule.rhoTauSigmaDerivationSubmodule`. -/
@[simp, grind =]
theorem mem_rhoTauSigmaDerivationSubmodule_iff {ρ τ σ : R} {d : Module.End R A} :
    d ∈ rhoTauSigmaDerivationSubmodule R A ρ τ σ ↔ IsRhoTauSigmaDerivation R A ρ τ σ d :=
  Iff.rfl

end Definitions

section SpecialParameters

variable {R : Type u} {A : Type v} [CommRing R] [DialgebraRing A] [DialgebraModule R A]

/-- `(1, 1, 1)`-derivations coincide with ordinary dialgebra derivations
`DialgebraDerivation R A`. -/
theorem isRhoTauSigmaDerivation_one_one_one_iff_exists_dialgebraDerivation
    {d : Module.End R A} :
    IsRhoTauSigmaDerivation R A 1 1 1 d ↔
      ∃ D : DialgebraDerivation R A, DialgebraDerivation.toLinearMapHom D = d := by
  constructor
  · rintro ⟨hL, hR⟩
    refine ⟨⟨d, fun x y ↦ ?_, fun x y ↦ ?_⟩, rfl⟩
    · simpa only [one_smul, LinearMap.toFun_eq_coe] using hL x y
    · simpa only [one_smul, LinearMap.toFun_eq_coe] using hR x y
  · rintro ⟨D, rfl⟩
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · simpa only [one_smul, DialgebraDerivation.toLinearMapHom_apply,
        DialgebraDerivation.coe_toLinearMap] using D.map_dashv x y
    · simpa only [one_smul, DialgebraDerivation.toLinearMapHom_apply,
        DialgebraDerivation.coe_toLinearMap] using D.map_vdash x y

/-- The `(1, 1, 1)`-derivation submodule equals the range of
`DialgebraDerivation.toLinearMapHom`. -/
theorem rhoTauSigmaDerivationSubmodule_one_one_one_eq_range :
    rhoTauSigmaDerivationSubmodule R A 1 1 1 =
      LinearMap.range (DialgebraDerivation.toLinearMapHom (R := R) (A := A)) := by
  ext d
  simp only [mem_rhoTauSigmaDerivationSubmodule_iff, LinearMap.mem_range]
  exact isRhoTauSigmaDerivation_one_one_one_iff_exists_dialgebraDerivation

/-- Every `R`-linear endomorphism is a `(0, 0, 0)`-derivation. -/
theorem rhoTauSigmaDerivationSubmodule_zero_zero_zero_eq_top :
    rhoTauSigmaDerivationSubmodule R A 0 0 0 = ⊤ := by
  ext d
  simp [isRhoTauSigmaDerivation_iff]

/-- Scaling `(ρ, τ, σ)` by a unit `u : Rˣ` leaves the submodule of
$(\rho, \tau, \sigma)$-derivations unchanged. -/
theorem rhoTauSigmaDerivationSubmodule_smul_unit (u : Rˣ) (ρ τ σ : R) :
    rhoTauSigmaDerivationSubmodule R A (u • ρ) (u • τ) (u • σ) =
      rhoTauSigmaDerivationSubmodule R A ρ τ σ := by
  ext d
  simp only [mem_rhoTauSigmaDerivationSubmodule_iff, isRhoTauSigmaDerivation_iff,
    Units.smul_def, smul_eq_mul, mul_smul]
  have hu : (↑u⁻¹ : R) * (↑u : R) = 1 := Units.inv_mul u
  refine ⟨fun ⟨hL, hR⟩ ↦ ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩,
    fun ⟨hL, hR⟩ ↦ ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩⟩
  · have h := congrArg ((u⁻¹ : Rˣ) • ·) (hL x y)
    simpa only [smul_add, Units.smul_def, smul_smul, ← mul_assoc, hu, one_mul] using h
  · have h := congrArg ((u⁻¹ : Rˣ) • ·) (hR x y)
    simpa only [smul_add, Units.smul_def, smul_smul, ← mul_assoc, hu, one_mul] using h
  · have h := congrArg (u • ·) (hL x y)
    simpa only [smul_add, Units.smul_def] using h
  · have h := congrArg (u • ·) (hR x y)
    simpa only [smul_add, Units.smul_def] using h

/-- Characterization of `(1, 1, 1)`-derivations. -/
theorem mem_rhoTauSigmaDerivationSubmodule_one_one_one {d : Module.End R A} :
    d ∈ rhoTauSigmaDerivationSubmodule R A 1 1 1 ↔
      (∀ x y : A,
        d (DialgebraRing.dashv x y) =
          DialgebraRing.dashv (d x) y + DialgebraRing.dashv x (d y)) ∧
      (∀ x y : A,
        d (DialgebraRing.vdash x y) =
          DialgebraRing.vdash (d x) y + DialgebraRing.vdash x (d y)) := by
  simp [isRhoTauSigmaDerivation_iff]

/-- Characterization of `(1, 1, 0)`-derivations (left-centralizer/averaging derivations). -/
theorem mem_rhoTauSigmaDerivationSubmodule_one_one_zero {d : Module.End R A} :
    d ∈ rhoTauSigmaDerivationSubmodule R A 1 1 0 ↔
      (∀ x y : A, d (DialgebraRing.dashv x y) = DialgebraRing.dashv (d x) y) ∧
      (∀ x y : A, d (DialgebraRing.vdash x y) = DialgebraRing.vdash (d x) y) := by
  simp [isRhoTauSigmaDerivation_iff]

/-- Characterization of `(1, 0, 1)`-derivations (right-centralizer/averaging derivations). -/
theorem mem_rhoTauSigmaDerivationSubmodule_one_zero_one {d : Module.End R A} :
    d ∈ rhoTauSigmaDerivationSubmodule R A 1 0 1 ↔
      (∀ x y : A, d (DialgebraRing.dashv x y) = DialgebraRing.dashv x (d y)) ∧
      (∀ x y : A, d (DialgebraRing.vdash x y) = DialgebraRing.vdash x (d y)) := by
  simp [isRhoTauSigmaDerivation_iff]

/-- Characterization of `(1, 0, 0)`-derivations (maps vanishing on all dialgebra products). -/
theorem mem_rhoTauSigmaDerivationSubmodule_one_zero_zero {d : Module.End R A} :
    d ∈ rhoTauSigmaDerivationSubmodule R A 1 0 0 ↔
      (∀ x y : A, d (DialgebraRing.dashv x y) = 0) ∧
      (∀ x y : A, d (DialgebraRing.vdash x y) = 0) := by
  simp [isRhoTauSigmaDerivation_iff]

/-- Characterization of `(0, 1, 1)`-derivations: `d x ⊣ y + x ⊣ d y = 0` and
`d x ⊢ y + x ⊢ d y = 0`. -/
theorem mem_rhoTauSigmaDerivationSubmodule_zero_one_one {d : Module.End R A} :
    d ∈ rhoTauSigmaDerivationSubmodule R A 0 1 1 ↔
      (∀ x y : A, DialgebraRing.dashv (d x) y + DialgebraRing.dashv x (d y) = 0) ∧
      (∀ x y : A, DialgebraRing.vdash (d x) y + DialgebraRing.vdash x (d y) = 0) := by
  simp only [mem_rhoTauSigmaDerivationSubmodule_iff, isRhoTauSigmaDerivation_iff,
    zero_smul, one_smul]
  exact ⟨fun ⟨hL, hR⟩ ↦ ⟨fun x y ↦ (hL x y).symm, fun x y ↦ (hR x y).symm⟩,
    fun ⟨hL, hR⟩ ↦ ⟨fun x y ↦ (hL x y).symm, fun x y ↦ (hR x y).symm⟩⟩

/-- Characterization of `(0, 0, 1)`-derivations. -/
theorem mem_rhoTauSigmaDerivationSubmodule_zero_zero_one {d : Module.End R A} :
    d ∈ rhoTauSigmaDerivationSubmodule R A 0 0 1 ↔
      (∀ x y : A, DialgebraRing.dashv x (d y) = 0) ∧
      (∀ x y : A, DialgebraRing.vdash x (d y) = 0) := by
  simp only [mem_rhoTauSigmaDerivationSubmodule_iff, isRhoTauSigmaDerivation_iff,
    zero_smul, zero_add, one_smul]
  exact ⟨fun ⟨hL, hR⟩ ↦ ⟨fun x y ↦ (hL x y).symm, fun x y ↦ (hR x y).symm⟩,
    fun ⟨hL, hR⟩ ↦ ⟨fun x y ↦ (hL x y).symm, fun x y ↦ (hR x y).symm⟩⟩

/-- Characterization of `(0, 1, 0)`-derivations. -/
theorem mem_rhoTauSigmaDerivationSubmodule_zero_one_zero {d : Module.End R A} :
    d ∈ rhoTauSigmaDerivationSubmodule R A 0 1 0 ↔
      (∀ x y : A, DialgebraRing.dashv (d x) y = 0) ∧
      (∀ x y : A, DialgebraRing.vdash (d x) y = 0) := by
  simp only [mem_rhoTauSigmaDerivationSubmodule_iff, isRhoTauSigmaDerivation_iff,
    zero_smul, add_zero, one_smul]
  exact ⟨fun ⟨hL, hR⟩ ↦ ⟨fun x y ↦ (hL x y).symm, fun x y ↦ (hR x y).symm⟩,
    fun ⟨hL, hR⟩ ↦ ⟨fun x y ↦ (hL x y).symm, fun x y ↦ (hR x y).symm⟩⟩

/-- Characterization of `(0, 1, δ)`-derivations: `d x ⊣ y + δ • (x ⊣ d y) = 0` and
`d x ⊢ y + δ • (x ⊢ d y) = 0`. -/
theorem mem_rhoTauSigmaDerivationSubmodule_zero_one_smul (δ : R) {d : Module.End R A} :
    d ∈ rhoTauSigmaDerivationSubmodule R A 0 1 δ ↔
      (∀ x y : A, DialgebraRing.dashv (d x) y + δ • DialgebraRing.dashv x (d y) = 0) ∧
      (∀ x y : A, DialgebraRing.vdash (d x) y + δ • DialgebraRing.vdash x (d y) = 0) := by
  simp only [mem_rhoTauSigmaDerivationSubmodule_iff, isRhoTauSigmaDerivation_iff,
    zero_smul, one_smul]
  exact ⟨fun ⟨hL, hR⟩ ↦ ⟨fun x y ↦ (hL x y).symm, fun x y ↦ (hR x y).symm⟩,
    fun ⟨hL, hR⟩ ↦ ⟨fun x y ↦ (hL x y).symm, fun x y ↦ (hR x y).symm⟩⟩

end SpecialParameters

section FieldRescaling

variable {K : Type u} [Field K] {A : Type v} [DialgebraRing A] [DialgebraModule K A]

/-- Over a field `K`, if `ρ ≠ 0`, then $(\rho, \tau, \sigma)$-derivations coincide with
$(1, \tau/\rho, \sigma/\rho)$-derivations. -/
theorem rhoTauSigmaDerivationSubmodule_eq_one_div_of_ne_zero {ρ : K} (hρ : ρ ≠ 0) (τ σ : K) :
    rhoTauSigmaDerivationSubmodule K A ρ τ σ =
      rhoTauSigmaDerivationSubmodule K A 1 (τ / ρ) (σ / ρ) := by
  have h := rhoTauSigmaDerivationSubmodule_smul_unit (R := K) (A := A)
    (Units.mk0 ρ hρ) 1 (τ / ρ) (σ / ρ)
  simpa only [Units.smul_mk0, smul_eq_mul, mul_one, mul_div_cancel₀ _ hρ] using h

/-- Over a field `K`, if `τ ≠ 0`, then $(0, \tau, \sigma)$-derivations coincide with
$(0, 1, \sigma/\tau)$-derivations. -/
theorem rhoTauSigmaDerivationSubmodule_zero_eq_zero_one_div {τ : K} (hτ : τ ≠ 0) (σ : K) :
    rhoTauSigmaDerivationSubmodule K A 0 τ σ =
      rhoTauSigmaDerivationSubmodule K A 0 1 (σ / τ) := by
  have h := rhoTauSigmaDerivationSubmodule_smul_unit (R := K) (A := A)
    (Units.mk0 τ hτ) 0 1 (σ / τ)
  simpa only [Units.smul_mk0, smul_eq_mul, mul_zero, mul_one, mul_div_cancel₀ _ hτ] using h

/-- Over a field `K`, if `σ ≠ 0`, then $(0, 0, \sigma)$-derivations coincide with
$(0, 0, 1)$-derivations. -/
theorem rhoTauSigmaDerivationSubmodule_zero_zero_eq_zero_zero_one {σ : K} (hσ : σ ≠ 0) :
    rhoTauSigmaDerivationSubmodule K A 0 0 σ =
      rhoTauSigmaDerivationSubmodule K A 0 0 1 := by
  have h := rhoTauSigmaDerivationSubmodule_smul_unit (R := K) (A := A)
    (Units.mk0 σ hσ) 0 0 1
  simpa only [Units.smul_mk0, smul_eq_mul, mul_zero, mul_one] using h

end FieldRescaling

section Commutator

variable {R : Type u} {A : Type v} [CommRing R] [DialgebraRing A] [DialgebraModule R A]

private lemma commutator_mul_helper (mul : A → A → A)
    (haddL : ∀ x y z : A, mul (x + y) z = mul x z + mul y z)
    (haddR : ∀ x y z : A, mul x (y + z) = mul x y + mul x z)
    (hsmulL : ∀ (r : R) (x y : A), mul (r • x) y = r • mul x y)
    (hsmulR : ∀ (r : R) (x y : A), mul x (r • y) = r • mul x y)
    {ρ τ σ : R} {d₁ d₂ : Module.End R A}
    (hd₁ : ∀ x y : A, ρ • d₁ (mul x y) = τ • mul (d₁ x) y + σ • mul x (d₁ y))
    (hd₂ : ∀ x y : A, ρ • d₂ (mul x y) = τ • mul (d₂ x) y + σ • mul x (d₂ y))
    (x y : A) :
    (ρ ^ 2) • (d₁ * d₂ - d₂ * d₁) (mul x y) =
      (τ ^ 2) • mul ((d₁ * d₂ - d₂ * d₁) x) y +
        (σ ^ 2) • mul x ((d₁ * d₂ - d₂ * d₁) y) := by
  have step (f g : Module.End R A)
      (hf : ∀ u v : A, ρ • f (mul u v) = τ • mul (f u) v + σ • mul u (f v))
      (hg : ∀ u v : A, ρ • g (mul u v) = τ • mul (g u) v + σ • mul u (g v)) :
      (ρ ^ 2) • f (g (mul x y)) =
        (τ ^ 2) • mul (f (g x)) y +
          (τ * σ) • (mul (g x) (f y) + mul (f x) (g y)) +
          (σ ^ 2) • mul x (f (g y)) := by
    have h1 : (ρ ^ 2) • f (g (mul x y)) = ρ • f (ρ • g (mul x y)) := by
      rw [pow_two, mul_smul, map_smul, smul_comm ρ ρ]
    rw [h1, hg x y, map_add, map_smul, map_smul, smul_add,
      smul_comm ρ τ, smul_comm ρ σ, hf (g x) y, hf x (g y),
      smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul,
      mul_comm σ τ, smul_add, ← pow_two, ← pow_two]
    abel
  have h12 := step d₁ d₂ hd₁ hd₂
  have h21 := step d₂ d₁ hd₂ hd₁
  have hsub : (ρ ^ 2) • (d₁ * d₂ - d₂ * d₁) (mul x y) =
      (ρ ^ 2) • d₁ (d₂ (mul x y)) - (ρ ^ 2) • d₂ (d₁ (mul x y)) := by
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, smul_sub]
  rw [hsub, h12, h21]
  have hL : (τ ^ 2) • mul ((d₁ * d₂ - d₂ * d₁) x) y =
      (τ ^ 2) • mul (d₁ (d₂ x)) y - (τ ^ 2) • mul (d₂ (d₁ x)) y := by
    have hsubx : mul (d₁ (d₂ x) - d₂ (d₁ x)) y =
        mul (d₁ (d₂ x)) y - mul (d₂ (d₁ x)) y := by
      rw [sub_eq_add_neg, haddL, ← neg_one_smul R (d₂ (d₁ x)),
        hsmulL, neg_one_smul, ← sub_eq_add_neg]
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, hsubx, smul_sub]
  have hR : (σ ^ 2) • mul x ((d₁ * d₂ - d₂ * d₁) y) =
      (σ ^ 2) • mul x (d₁ (d₂ y)) - (σ ^ 2) • mul x (d₂ (d₁ y)) := by
    have hsuby : mul x (d₁ (d₂ y) - d₂ (d₁ y)) =
        mul x (d₁ (d₂ y)) - mul x (d₂ (d₁ y)) := by
      rw [sub_eq_add_neg, haddR, ← neg_one_smul R (d₂ (d₁ y)),
        hsmulR, neg_one_smul, ← sub_eq_add_neg]
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, hsuby, smul_sub]
  rw [hL, hR]
  abel_nf

/-- The commutator `[d₁, d₂] = d₁ * d₂ - d₂ * d₁` of two $(\rho, \tau, \sigma)$-derivations
of a dialgebra is a $(\rho^2, \tau^2, \sigma^2)$-derivation. -/
theorem commutator_mem_rhoTauSigmaDerivationSubmodule {ρ τ σ : R} {d₁ d₂ : Module.End R A}
    (hd₁ : d₁ ∈ rhoTauSigmaDerivationSubmodule R A ρ τ σ)
    (hd₂ : d₂ ∈ rhoTauSigmaDerivationSubmodule R A ρ τ σ) :
    d₁ * d₂ - d₂ * d₁ ∈ rhoTauSigmaDerivationSubmodule R A (ρ ^ 2) (τ ^ 2) (σ ^ 2) := by
  rcases hd₁ with ⟨h1L, h1R⟩
  rcases hd₂ with ⟨h2L, h2R⟩
  exact ⟨commutator_mul_helper DialgebraRing.dashv DialgebraRing.add_dashv DialgebraRing.dashv_add
      DialgebraModule.smul_dashv DialgebraModule.dashv_smul h1L h2L,
    commutator_mul_helper DialgebraRing.vdash DialgebraRing.add_vdash DialgebraRing.vdash_add
      DialgebraModule.smul_vdash DialgebraModule.vdash_smul h1R h2R⟩

end Commutator

section IsomorphismInvariance

variable {R : Type u} {A : Type v} {B : Type w}
  [CommRing R] [DialgebraRing A] [DialgebraModule R A] [DialgebraRing B] [DialgebraModule R B]

private lemma isRhoTauSigmaDerivation_conj (e : DialgebraEquiv R A B) {ρ τ σ : R}
    {d : Module.End R A} (hd : IsRhoTauSigmaDerivation R A ρ τ σ d) :
    IsRhoTauSigmaDerivation R B ρ τ σ
      ((e.toLinearEquiv : A →ₗ[R] B) ∘ₗ d ∘ₗ (e.symm.toLinearEquiv : B →ₗ[R] A)) := by
  rcases hd with ⟨hL, hR⟩
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have he : DialgebraRing.dashv x y = e (DialgebraRing.dashv (e.symm x) (e.symm y)) := by
      simp
    have h1 := hL (e.symm x) (e.symm y)
    have h2 := congrArg (fun z : A ↦ e z) h1
    simp only [map_smul, map_add, DialgebraEquiv.map_dashv, DialgebraEquiv.apply_symm_apply] at h2
    change ρ • e (d (e.symm (DialgebraRing.dashv x y))) =
      τ • DialgebraRing.dashv (e (d (e.symm x))) y + σ • DialgebraRing.dashv x (e (d (e.symm y)))
    rw [he, e.symm_apply_apply]
    exact h2
  · have he : DialgebraRing.vdash x y = e (DialgebraRing.vdash (e.symm x) (e.symm y)) := by
      simp
    have h1 := hR (e.symm x) (e.symm y)
    have h2 := congrArg (fun z : A ↦ e z) h1
    simp only [map_smul, map_add, DialgebraEquiv.map_vdash, DialgebraEquiv.apply_symm_apply] at h2
    change ρ • e (d (e.symm (DialgebraRing.vdash x y))) =
      τ • DialgebraRing.vdash (e (d (e.symm x))) y + σ • DialgebraRing.vdash x (e (d (e.symm y)))
    rw [he, e.symm_apply_apply]
    exact h2

/-- A dialgebra isomorphism `e : DialgebraEquiv R A B` induces an `R`-linear equivalence between
the submodules of $(\rho, \tau, \sigma)$-derivations of `A` and `B`. -/
def rhoTauSigmaDerivationEquiv (e : DialgebraEquiv R A B) (ρ τ σ : R) :
    rhoTauSigmaDerivationSubmodule R A ρ τ σ ≃ₗ[R]
      rhoTauSigmaDerivationSubmodule R B ρ τ σ where
  toFun d := ⟨(e.toLinearEquiv : A →ₗ[R] B) ∘ₗ d.val ∘ₗ (e.symm.toLinearEquiv : B →ₗ[R] A),
    isRhoTauSigmaDerivation_conj e d.property⟩
  invFun d := ⟨(e.symm.toLinearEquiv : B →ₗ[R] A) ∘ₗ d.val ∘ₗ (e.toLinearEquiv : A →ₗ[R] B),
    isRhoTauSigmaDerivation_conj e.symm d.property⟩
  map_add' d₁ d₂ := by
    ext x
    simp
  map_smul' r d := by
    ext x
    simp
  left_inv d := by
    ext x
    simp
  right_inv d := by
    ext x
    simp

/-- Forward application formula for `DialgebraModule.rhoTauSigmaDerivationEquiv`. -/
@[simp]
theorem rhoTauSigmaDerivationEquiv_apply (e : DialgebraEquiv R A B) (ρ τ σ : R)
    (d : rhoTauSigmaDerivationSubmodule R A ρ τ σ) (x : B) :
    (rhoTauSigmaDerivationEquiv e ρ τ σ d : Module.End R B) x = e (d.val (e.symm x)) := by
  rfl

/-- Inverse application formula for `DialgebraModule.rhoTauSigmaDerivationEquiv`. -/
@[simp]
theorem rhoTauSigmaDerivationEquiv_symm_apply (e : DialgebraEquiv R A B) (ρ τ σ : R)
    (d : rhoTauSigmaDerivationSubmodule R B ρ τ σ) (x : A) :
    ((rhoTauSigmaDerivationEquiv e ρ τ σ).symm d : Module.End R A) x = e.symm (d.val (e x)) := by
  rfl

end IsomorphismInvariance

section FieldIsomorphismInvariance

variable {K : Type u} [Field K] {A : Type v} {B : Type w}
  [DialgebraRing A] [DialgebraModule K A] [DialgebraRing B] [DialgebraModule K B]

/-- Over a field `K`, the `K`-dimension `Module.finrank` of the space of
$(\rho, \tau, \sigma)$-derivations is an isomorphism invariant of dialgebras. -/
theorem finrank_rhoTauSigmaDerivationSubmodule_eq_of_equiv
    (e : DialgebraEquiv K A B) (ρ τ σ : K) :
    Module.finrank K (rhoTauSigmaDerivationSubmodule K A ρ τ σ) =
      Module.finrank K (rhoTauSigmaDerivationSubmodule K B ρ τ σ) :=
  (rhoTauSigmaDerivationEquiv e ρ τ σ).finrank_eq

end FieldIsomorphismInvariance

section BasisCharacterization

variable {R : Type u} {A : Type v} [CommRing R] [DialgebraRing A] [DialgebraModule R A]

private lemma basis_bilin_eq_iff {ι : Type*} [Fintype ι] (b : Module.Basis ι R A)
    (B : A →ₗ[R] A →ₗ[R] A) (ρ τ σ : R) (d : Module.End R A) :
    (∀ x y : A, ρ • d (B x y) = τ • B (d x) y + σ • B x (d y)) ↔
      ∀ i j s : ι,
        ∑ t : ι,
          (ρ * b.repr (B (b i) (b j)) t * b.repr (d (b t)) s -
            τ * b.repr (d (b i)) t * b.repr (B (b t) (b j)) s -
            σ * b.repr (d (b j)) t * b.repr (B (b i) (b t)) s) = 0 := by
  have hbilin :
      (∀ x y : A, ρ • d (B x y) = τ • B (d x) y + σ • B x (d y)) ↔
        ∀ i j : ι, ρ • d (B (b i) (b j)) = τ • B (d (b i)) (b j) + σ • B (b i) (d (b j)) := by
    refine ⟨fun h i j ↦ h (b i) (b j), fun hij x y ↦ ?_⟩
    rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.smul_sum, smul_comm ρ, smul_comm τ, smul_comm σ]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_add, hij i j, smul_add, smul_add]
  rw [hbilin]
  let coord (s : ι) : (ι →₀ R) →ₗ[R] R := FunLike.evalLinearMap R (ι →₀ R) s
  have hL_coord (i j s : ι) : b.repr (ρ • d (B (b i) (b j))) s =
      ∑ t : ι, ρ * b.repr (B (b i) (b j)) t * b.repr (d (b t)) s := by
    change coord s (b.repr (ρ • d (B (b i) (b j)))) = _
    conv_lhs => rw [← b.sum_repr (B (b i) (b j))]
    simp only [map_sum, map_smul, coord, FunLike.evalLinearMap_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
  have hR1_coord (i j s : ι) : b.repr (τ • B (d (b i)) (b j)) s =
      ∑ t : ι, τ * b.repr (d (b i)) t * b.repr (B (b t) (b j)) s := by
    change coord s (b.repr (τ • B (d (b i)) (b j))) = _
    conv_lhs => rw [← b.sum_repr (d (b i))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      coord, FunLike.evalLinearMap_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hR2_coord (i j s : ι) : b.repr (σ • B (b i) (d (b j))) s =
      ∑ t : ι, σ * b.repr (d (b j)) t * b.repr (B (b i) (b t)) s := by
    change coord s (b.repr (σ • B (b i) (d (b j)))) = _
    conv_lhs => rw [← b.sum_repr (d (b j))]
    simp only [map_sum, map_smul, coord, FunLike.evalLinearMap_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
  refine ⟨fun h i j s ↦ ?_, fun h i j ↦ ?_⟩
  · have hs := congrArg (fun v ↦ b.repr v s) (h i j)
    rw [hL_coord, map_add, FunLike.coe_add, Pi.add_apply, hR1_coord, hR2_coord] at hs
    have hsub := sub_eq_zero.mpr hs
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sub_sub]
    exact hsub
  · apply b.repr.injective
    ext s
    rw [hL_coord, map_add, FunLike.coe_add, Pi.add_apply, hR1_coord, hR2_coord]
    have hs := h i j s
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sub_sub] at hs
    exact sub_eq_zero.mp hs

/-- Structure-constant matrix equations characterizing membership of `d : Module.End R A` in
`rhoTauSigmaDerivationSubmodule R A ρ τ σ` relative to a finite `R`-basis `b`. -/
theorem mem_rhoTauSigmaDerivationSubmodule_iff_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι R A) (ρ τ σ : R) (d : Module.End R A) :
    d ∈ rhoTauSigmaDerivationSubmodule R A ρ τ σ ↔
      (∀ i j s : ι,
        ∑ t : ι,
          (ρ * b.repr (DialgebraRing.dashv (b i) (b j)) t * b.repr (d (b t)) s -
            τ * b.repr (d (b i)) t * b.repr (DialgebraRing.dashv (b t) (b j)) s -
            σ * b.repr (d (b j)) t * b.repr (DialgebraRing.dashv (b i) (b t)) s) = 0) ∧
      (∀ i j s : ι,
        ∑ t : ι,
          (ρ * b.repr (DialgebraRing.vdash (b i) (b j)) t * b.repr (d (b t)) s -
            τ * b.repr (d (b i)) t * b.repr (DialgebraRing.vdash (b t) (b j)) s -
            σ * b.repr (d (b j)) t * b.repr (DialgebraRing.vdash (b i) (b t)) s) = 0) :=
  and_congr
    (basis_bilin_eq_iff b (DialgebraModule.dashvMap R A) ρ τ σ d)
    (basis_bilin_eq_iff b (DialgebraModule.vdashMap R A) ρ τ σ d)

end BasisCharacterization

end DialgebraModule

section DialgebraDerivationLie

namespace DialgebraDerivation

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [DialgebraRing A] [DialgebraModule R A]

/-- Commutator bracket `[d₁, d₂] = d₁ ∘ d₂ - d₂ ∘ d₁` on `DialgebraDerivation R A`. -/
instance instBracket : Bracket (DialgebraDerivation R A) (DialgebraDerivation R A) where
  bracket d₁ d₂ :=
    { toLinearMap := (d₁ : A →ₗ[R] A) * (d₂ : A →ₗ[R] A) - (d₂ : A →ₗ[R] A) * (d₁ : A →ₗ[R] A)
      map_dashv' := fun x y ↦ by
        have hd1 : (d₁ : A →ₗ[R] A) ∈
            DialgebraModule.rhoTauSigmaDerivationSubmodule R A 1 1 1 := by
          simp [DialgebraModule.isRhoTauSigmaDerivation_iff]
        have hd2 : (d₂ : A →ₗ[R] A) ∈
            DialgebraModule.rhoTauSigmaDerivationSubmodule R A 1 1 1 := by
          simp [DialgebraModule.isRhoTauSigmaDerivation_iff]
        have h := DialgebraModule.commutator_mem_rhoTauSigmaDerivationSubmodule hd1 hd2
        rw [one_pow, DialgebraModule.mem_rhoTauSigmaDerivationSubmodule_one_one_one] at h
        exact h.1 x y
      map_vdash' := fun x y ↦ by
        have hd1 : (d₁ : A →ₗ[R] A) ∈
            DialgebraModule.rhoTauSigmaDerivationSubmodule R A 1 1 1 := by
          simp [DialgebraModule.isRhoTauSigmaDerivation_iff]
        have hd2 : (d₂ : A →ₗ[R] A) ∈
            DialgebraModule.rhoTauSigmaDerivationSubmodule R A 1 1 1 := by
          simp [DialgebraModule.isRhoTauSigmaDerivation_iff]
        have h := DialgebraModule.commutator_mem_rhoTauSigmaDerivationSubmodule hd1 hd2
        rw [one_pow, DialgebraModule.mem_rhoTauSigmaDerivationSubmodule_one_one_one] at h
        exact h.2 x y }

@[simp]
theorem coe_bracket (d₁ d₂ : DialgebraDerivation R A) :
    ((⁅d₁, d₂⁆ : DialgebraDerivation R A) : A →ₗ[R] A) =
      (d₁ : A →ₗ[R] A) * (d₂ : A →ₗ[R] A) - (d₂ : A →ₗ[R] A) * (d₁ : A →ₗ[R] A) :=
  rfl

/-- `LieRing` structure on `DialgebraDerivation R A` via commutator brackets. -/
instance instLieRing : LieRing (DialgebraDerivation R A) where
  add_lie d₁ d₂ d₃ := by
    apply toLinearMap_injective
    change ((d₁ : A →ₗ[R] A) + (d₂ : A →ₗ[R] A)) * (d₃ : A →ₗ[R] A) -
        (d₃ : A →ₗ[R] A) * ((d₁ : A →ₗ[R] A) + (d₂ : A →ₗ[R] A)) =
      ((d₁ : A →ₗ[R] A) * (d₃ : A →ₗ[R] A) - (d₃ : A →ₗ[R] A) * (d₁ : A →ₗ[R] A)) +
        ((d₂ : A →ₗ[R] A) * (d₃ : A →ₗ[R] A) - (d₃ : A →ₗ[R] A) * (d₂ : A →ₗ[R] A))
    noncomm_ring
  lie_add d₁ d₂ d₃ := by
    apply toLinearMap_injective
    change (d₁ : A →ₗ[R] A) * ((d₂ : A →ₗ[R] A) + (d₃ : A →ₗ[R] A)) -
        ((d₂ : A →ₗ[R] A) + (d₃ : A →ₗ[R] A)) * (d₁ : A →ₗ[R] A) =
      ((d₁ : A →ₗ[R] A) * (d₂ : A →ₗ[R] A) - (d₂ : A →ₗ[R] A) * (d₁ : A →ₗ[R] A)) +
        ((d₁ : A →ₗ[R] A) * (d₃ : A →ₗ[R] A) - (d₃ : A →ₗ[R] A) * (d₁ : A →ₗ[R] A))
    noncomm_ring
  lie_self d := by
    apply toLinearMap_injective
    change (d : A →ₗ[R] A) * (d : A →ₗ[R] A) - (d : A →ₗ[R] A) * (d : A →ₗ[R] A) = 0
    exact sub_self _
  leibniz_lie d₁ d₂ d₃ := by
    apply toLinearMap_injective
    change (d₁ : A →ₗ[R] A) * ((d₂ : A →ₗ[R] A) * (d₃ : A →ₗ[R] A) -
          (d₃ : A →ₗ[R] A) * (d₂ : A →ₗ[R] A)) -
        ((d₂ : A →ₗ[R] A) * (d₃ : A →ₗ[R] A) -
          (d₃ : A →ₗ[R] A) * (d₂ : A →ₗ[R] A)) * (d₁ : A →ₗ[R] A) =
      (((d₁ : A →ₗ[R] A) * (d₂ : A →ₗ[R] A) -
          (d₂ : A →ₗ[R] A) * (d₁ : A →ₗ[R] A)) * (d₃ : A →ₗ[R] A) -
        (d₃ : A →ₗ[R] A) * ((d₁ : A →ₗ[R] A) * (d₂ : A →ₗ[R] A) -
          (d₂ : A →ₗ[R] A) * (d₁ : A →ₗ[R] A))) +
      ((d₂ : A →ₗ[R] A) * ((d₁ : A →ₗ[R] A) * (d₃ : A →ₗ[R] A) -
          (d₃ : A →ₗ[R] A) * (d₁ : A →ₗ[R] A)) -
        ((d₁ : A →ₗ[R] A) * (d₃ : A →ₗ[R] A) -
          (d₃ : A →ₗ[R] A) * (d₁ : A →ₗ[R] A)) * (d₂ : A →ₗ[R] A))
    noncomm_ring

/-- `LieAlgebra R` structure on `DialgebraDerivation R A`. -/
instance instLieAlgebra : LieAlgebra R (DialgebraDerivation R A) where
  lie_smul r d₁ d₂ := by
    apply toLinearMap_injective
    change (d₁ : A →ₗ[R] A) * (r • (d₂ : A →ₗ[R] A)) -
        (r • (d₂ : A →ₗ[R] A)) * (d₁ : A →ₗ[R] A) =
      r • ((d₁ : A →ₗ[R] A) * (d₂ : A →ₗ[R] A) -
        (d₂ : A →ₗ[R] A) * (d₁ : A →ₗ[R] A))
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]

end DialgebraDerivation

namespace DialgebraModule

universe u v

variable (R : Type u) (A : Type v) [CommRing R] [DialgebraRing A] [DialgebraModule R A]

/-- A dialgebra `A` over `R` is *characteristically nilpotent* if its Lie algebra of derivations
`DialgebraDerivation R A` is nilpotent. -/
def IsCharacteristicallyNilpotent : Prop :=
  LieRing.IsNilpotent (DialgebraDerivation R A)

variable {R A}

/-- Definitional characterization of `DialgebraModule.IsCharacteristicallyNilpotent`. -/
theorem isCharacteristicallyNilpotent_iff :
    IsCharacteristicallyNilpotent R A ↔ LieRing.IsNilpotent (DialgebraDerivation R A) :=
  Iff.rfl

end DialgebraModule

end DialgebraDerivationLie
