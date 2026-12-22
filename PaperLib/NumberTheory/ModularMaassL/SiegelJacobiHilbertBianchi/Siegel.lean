module

public import PaperLib.AlgebraicGeometry.ShimuraVarieties.SiegelModular
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.RepresentationTheory.Basic

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.PosDef

/-!
# Siegel Modular Forms, Slash Operators, and Fourier Expansions

Develops the reusable theory of vector-valued and scalar Siegel modular and cusp forms on
`Matrix.SiegelUpperHalfSpace I` under standard Lean axioms:

1. **Slash operators (`siegelSlash`, `siegelScalarSlash`)**: vector-valued weight-`ρ` and scalar
   weight-`k` slash actions with identity, right group-action laws (`siegelSlash_mul`),
   additivity, scalar homogeneity, and weight-additivity of scalar slash.
2. **Half-integral matrices (`IsHalfIntegral`, `IsHalfIntegralPosSemidef`,
   `IsHalfIntegralPosDef`)**: closedness under addition and Cauchy–Schwarz off-diagonal vanishing
   `posSemidef_zero_corner_offDiag_eq_zero` for positive semidefinite matrices with a zero
   diagonal entry.
3. **Holomorphicity and modular form spaces (`SiegelModularForm`, `SiegelCuspForm`)**:
   holomorphic extension `siegelExtend`, `IsSiegelHolomorphic`, `IsBoundedOnSiegelStrip`,
   `HasSiegelFourierExpansion`, `AddCommGroup` and `Module ℂ` instances, pointwise multiplication
   `ScalarSiegelModularForm.mul`, and Cauchy convolution `hasSiegelFourierExpansion_mul_posDef`.

## Main declarations

- `SiegelModular.siegelSlash`, `SiegelModular.siegelScalarSlash`, `SiegelModular.siegelSlash_mul`
- `SiegelModular.IsHalfIntegral`, `SiegelModular.IsHalfIntegralPosSemidef`,
  `SiegelModular.IsHalfIntegralPosDef`, `SiegelModular.posSemidef_zero_corner_offDiag_eq_zero`
- `SiegelModular.IsSiegelHolomorphic`, `SiegelModular.HasSiegelFourierExpansion`,
  `SiegelModular.SiegelModularForm`, `SiegelModular.SiegelCuspForm`,
  `SiegelModular.ScalarSiegelModularForm`, `SiegelModular.ScalarSiegelCuspForm`,
  `SiegelModular.hasSiegelFourierExpansion_mul_posDef`

## References

* Tewodros Amdeberhan, George E. Andrews, Roberto Tauraso, *Further study on MacMahon-type sums
  of divisors*, arXiv:2409.20400 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter Matrix
open scoped MatrixGroups Topology

namespace SiegelModular

section Slash

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Vector-valued weight-`ρ` Siegel slash `(F ∣_ρ γ)(τ) = ρ(J(γ, τ))⁻¹ (F (γ • τ))`. -/
noncomputable def siegelSlash (ρ : Representation ℂ (GL I ℂ) V)
    (γ : TauCeti.GLSymplectic I ℝ) (F : Matrix.SiegelUpperHalfSpace I → V)
    (τ : Matrix.SiegelUpperHalfSpace I) : V :=
  ρ (Matrix.SiegelUpperHalfSpace.automorphyFactor γ τ)⁻¹ (F (γ • τ))

@[simp, grind =]
theorem siegelSlash_apply (ρ : Representation ℂ (GL I ℂ) V)
    (γ : TauCeti.GLSymplectic I ℝ) (F : Matrix.SiegelUpperHalfSpace I → V)
    (τ : Matrix.SiegelUpperHalfSpace I) :
    siegelSlash ρ γ F τ =
      ρ (Matrix.SiegelUpperHalfSpace.automorphyFactor γ τ)⁻¹ (F (γ • τ)) := rfl

/-- Integral weight-`ρ` Siegel slash for `γ : TauCeti.GLSymplectic I ℤ`. -/
noncomputable def siegelSlashInt (ρ : Representation ℂ (GL I ℂ) V)
    (γ : TauCeti.GLSymplectic I ℤ) (F : Matrix.SiegelUpperHalfSpace I → V)
    (τ : Matrix.SiegelUpperHalfSpace I) : V :=
  siegelSlash ρ (TauCeti.GLSymplectic.map I (Int.castRingHom ℝ) γ) F τ

theorem siegelSlashInt_def (ρ : Representation ℂ (GL I ℂ) V)
    (γ : TauCeti.GLSymplectic I ℤ) (F : Matrix.SiegelUpperHalfSpace I → V) :
    siegelSlashInt ρ γ F =
      siegelSlash ρ (TauCeti.GLSymplectic.map I (Int.castRingHom ℝ) γ) F := rfl

@[simp, grind =]
theorem siegelSlashInt_apply (ρ : Representation ℂ (GL I ℂ) V)
    (γ : TauCeti.GLSymplectic I ℤ) (F : Matrix.SiegelUpperHalfSpace I → V)
    (τ : Matrix.SiegelUpperHalfSpace I) :
    siegelSlashInt ρ γ F τ =
      siegelSlash ρ (TauCeti.GLSymplectic.map I (Int.castRingHom ℝ) γ) F τ := rfl

@[simp]
theorem siegelSlash_one (ρ : Representation ℂ (GL I ℂ) V)
    (F : Matrix.SiegelUpperHalfSpace I → V) : siegelSlash ρ 1 F = F := by
  ext τ; simp [siegelSlash]

/-- Right group action law `(F ∣_ρ γ₁) ∣_ρ γ₂ = F ∣_ρ (γ₁ * γ₂)`. -/
theorem siegelSlash_mul (ρ : Representation ℂ (GL I ℂ) V)
    (γ₁ γ₂ : TauCeti.GLSymplectic I ℝ) (F : Matrix.SiegelUpperHalfSpace I → V) :
    siegelSlash ρ γ₂ (siegelSlash ρ γ₁ F) = siegelSlash ρ (γ₁ * γ₂) F := by
  ext τ
  simp only [siegelSlash_apply, mul_smul]
  rw [Matrix.SiegelUpperHalfSpace.automorphyFactor_mul, _root_.mul_inv_rev]
  simp [map_mul]

@[simp]
theorem siegelSlashInt_one (ρ : Representation ℂ (GL I ℂ) V)
    (F : Matrix.SiegelUpperHalfSpace I → V) : siegelSlashInt ρ 1 F = F := by
  simp [siegelSlashInt_def]

theorem siegelSlashInt_mul (ρ : Representation ℂ (GL I ℂ) V)
    (γ₁ γ₂ : TauCeti.GLSymplectic I ℤ) (F : Matrix.SiegelUpperHalfSpace I → V) :
    siegelSlashInt ρ γ₂ (siegelSlashInt ρ γ₁ F) = siegelSlashInt ρ (γ₁ * γ₂) F := by
  simp only [siegelSlashInt_def, map_mul]; exact siegelSlash_mul ρ _ _ F

theorem siegelSlash_add (ρ : Representation ℂ (GL I ℂ) V)
    (γ : TauCeti.GLSymplectic I ℝ) (F₁ F₂ : Matrix.SiegelUpperHalfSpace I → V) :
    siegelSlash ρ γ (F₁ + F₂) = siegelSlash ρ γ F₁ + siegelSlash ρ γ F₂ := by
  ext τ; simp [siegelSlash]

theorem siegelSlash_smul (ρ : Representation ℂ (GL I ℂ) V)
    (γ : TauCeti.GLSymplectic I ℝ) (c : ℂ) (F : Matrix.SiegelUpperHalfSpace I → V) :
    siegelSlash ρ γ (c • F) = c • siegelSlash ρ γ F := by
  ext τ; simp [siegelSlash]

variable (I) in
/-- Scalar weight-`k` determinant representation `M ↦ (det M)^k • id` on `GL I ℂ`. -/
noncomputable def siegelScalarRep (k : ℤ) : Representation ℂ (GL I ℂ) ℂ where
  toFun M := (M.det.val ^ k) • LinearMap.id
  map_one' := LinearMap.ext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ by simp [mul_zpow, mul_assoc]; ring

@[simp, grind =]
theorem siegelScalarRep_apply (k : ℤ) (M : GL I ℂ) (x : ℂ) :
    siegelScalarRep I k M x = (M.det.val ^ k) * x := rfl

/-- Scalar weight-`k` Siegel slash `(F ∣_k γ)(τ) = det(C τ + D)^{-k} F(γ • τ)`. -/
noncomputable def siegelScalarSlash (k : ℤ) (γ : TauCeti.GLSymplectic I ℝ)
    (F : Matrix.SiegelUpperHalfSpace I → ℂ) (τ : Matrix.SiegelUpperHalfSpace I) : ℂ :=
  (Matrix.SiegelUpperHalfSpace.automorphyFactor γ τ : Matrix I I ℂ).det ^ (-k) * F (γ • τ)

@[simp, grind =]
theorem siegelScalarSlash_apply (k : ℤ) (γ : TauCeti.GLSymplectic I ℝ)
    (F : Matrix.SiegelUpperHalfSpace I → ℂ) (τ : Matrix.SiegelUpperHalfSpace I) :
    siegelScalarSlash k γ F τ =
      (Matrix.SiegelUpperHalfSpace.automorphyFactor γ τ : Matrix I I ℂ).det ^ (-k) *
        F (γ • τ) := rfl

theorem siegelSlash_siegelScalarRep_eq (k : ℤ) (γ : TauCeti.GLSymplectic I ℝ)
    (F : Matrix.SiegelUpperHalfSpace I → ℂ) :
    siegelSlash (siegelScalarRep I k) γ F = siegelScalarSlash k γ F := by
  ext τ
  rw [siegelSlash_apply, siegelScalarRep_apply, siegelScalarSlash_apply]
  simp [Units.val_inv_eq_inv_val, _root_.zpow_neg]

@[simp]
theorem siegelScalarSlash_one (k : ℤ) (F : Matrix.SiegelUpperHalfSpace I → ℂ) :
    siegelScalarSlash k 1 F = F := by
  rw [← siegelSlash_siegelScalarRep_eq, siegelSlash_one]

/-- Integral scalar weight-`k` Siegel slash for `γ : TauCeti.GLSymplectic I ℤ`. -/
noncomputable def siegelScalarSlashInt (k : ℤ) (γ : TauCeti.GLSymplectic I ℤ)
    (F : Matrix.SiegelUpperHalfSpace I → ℂ) (τ : Matrix.SiegelUpperHalfSpace I) : ℂ :=
  siegelScalarSlash k (TauCeti.GLSymplectic.map I (Int.castRingHom ℝ) γ) F τ

theorem siegelScalarSlashInt_def (k : ℤ) (γ : TauCeti.GLSymplectic I ℤ)
    (F : Matrix.SiegelUpperHalfSpace I → ℂ) :
    siegelScalarSlashInt k γ F =
      siegelScalarSlash k (TauCeti.GLSymplectic.map I (Int.castRingHom ℝ) γ) F := rfl

@[simp, grind =]
theorem siegelScalarSlashInt_apply (k : ℤ) (γ : TauCeti.GLSymplectic I ℤ)
    (F : Matrix.SiegelUpperHalfSpace I → ℂ) (τ : Matrix.SiegelUpperHalfSpace I) :
    siegelScalarSlashInt k γ F τ =
      siegelScalarSlash k (TauCeti.GLSymplectic.map I (Int.castRingHom ℝ) γ) F τ := rfl

theorem siegelSlashInt_siegelScalarRep_eq (k : ℤ) (γ : TauCeti.GLSymplectic I ℤ)
    (F : Matrix.SiegelUpperHalfSpace I → ℂ) :
    siegelSlashInt (siegelScalarRep I k) γ F = siegelScalarSlashInt k γ F :=
  siegelSlash_siegelScalarRep_eq k _ F

theorem siegelScalarSlashInt_mul (k₁ k₂ : ℤ) (γ : TauCeti.GLSymplectic I ℤ)
    (F₁ F₂ : Matrix.SiegelUpperHalfSpace I → ℂ) :
    siegelScalarSlashInt (k₁ + k₂) γ (F₁ * F₂) =
      siegelScalarSlashInt k₁ γ F₁ * siegelScalarSlashInt k₂ γ F₂ := by
  ext τ
  have hdet : ((Matrix.SiegelUpperHalfSpace.automorphyFactor
      (TauCeti.GLSymplectic.map I (Int.castRingHom ℝ) γ) τ : GL I ℂ) : Matrix I I ℂ).det ≠ 0 :=
    (Matrix.SiegelUpperHalfSpace.automorphyFactor _ τ).det.ne_zero
  simp only [siegelScalarSlashInt_apply, siegelScalarSlash_apply, Pi.mul_apply, neg_add]
  rw [zpow_add₀ hdet]; ring

end Slash

section HalfIntegral

/-- Symmetric rational matrix `T : Matrix I I ℚ` is half-integral if `T_{ii} ∈ ℤ` and
`2 T_{ij} ∈ ℤ`. -/
def IsHalfIntegral {I : Type*} (T : Matrix I I ℚ) : Prop :=
  T.IsSymm ∧ (∀ i : I, ∃ n : ℤ, T i i = n) ∧ (∀ i j : I, ∃ m : ℤ, 2 * T i j = m)

/-- Half-integral positive semidefinite matrix `T ≥ 0`. -/
def IsHalfIntegralPosSemidef {I : Type*} (T : Matrix I I ℚ) : Prop :=
  IsHalfIntegral T ∧ (T.map (Rat.cast : ℚ → ℝ)).PosSemidef

/-- Half-integral positive definite matrix `T > 0`. -/
def IsHalfIntegralPosDef {I : Type*} (T : Matrix I I ℚ) : Prop :=
  IsHalfIntegral T ∧ (T.map (Rat.cast : ℚ → ℝ)).PosDef

theorem IsHalfIntegralPosSemidef.add {I : Type*} {T₁ T₂ : Matrix I I ℚ}
    (h₁ : IsHalfIntegralPosSemidef T₁) (h₂ : IsHalfIntegralPosSemidef T₂) :
    IsHalfIntegralPosSemidef (T₁ + T₂) := by
  refine ⟨⟨h₁.1.1.add h₂.1.1, fun i ↦ ?_, fun i j ↦ ?_⟩, ?_⟩
  · obtain ⟨n₁, hn₁⟩ := h₁.1.2.1 i; obtain ⟨n₂, hn₂⟩ := h₂.1.2.1 i
    exact ⟨n₁ + n₂, by simp [hn₁, hn₂]⟩
  · obtain ⟨m₁, hm₁⟩ := h₁.1.2.2 i j; obtain ⟨m₂, hm₂⟩ := h₂.1.2.2 i j
    exact ⟨m₁ + m₂, by simp [mul_add, hm₁, hm₂]⟩
  · have hm : (T₁ + T₂).map (Rat.cast : ℚ → ℝ) = T₁.map Rat.cast + T₂.map Rat.cast := by
      ext i j; simp
    rw [hm]; exact h₁.2.add h₂.2

theorem IsHalfIntegralPosSemidef.add_posDef {I : Type*} {T₁ T₂ : Matrix I I ℚ}
    (h₁ : IsHalfIntegralPosSemidef T₁) (h₂ : IsHalfIntegralPosDef T₂) :
    IsHalfIntegralPosDef (T₁ + T₂) := by
  refine ⟨(h₁.add ⟨h₂.1, h₂.2.posSemidef⟩).1, ?_⟩
  have hm : (T₁ + T₂).map (Rat.cast : ℚ → ℝ) = T₁.map Rat.cast + T₂.map Rat.cast := by
    ext i j; simp
  rw [hm]; exact Matrix.PosDef.posSemidef_add h₁.2 h₂.2

theorem IsHalfIntegralPosDef.isHalfIntegralPosSemidef {I : Type*}
    {T : Matrix I I ℚ} (h : IsHalfIntegralPosDef T) : IsHalfIntegralPosSemidef T :=
  ⟨h.1, h.2.posSemidef⟩

/-- Positive integral scaling preserves half-integral positive definiteness. -/
theorem IsHalfIntegralPosDef.natCast_smul {I : Type*} {T : Matrix I I ℚ}
    (h : IsHalfIntegralPosDef T) {m : ℕ} (hm : 0 < m) : IsHalfIntegralPosDef ((m : ℚ) • T) := by
  refine ⟨⟨h.1.1.smul (m : ℚ), fun i ↦ ?_, fun i j ↦ ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := h.1.2.1 i
    exact ⟨(m : ℤ) * n, by simp [hn]⟩
  · obtain ⟨r, hr⟩ := h.1.2.2 i j
    refine ⟨(m : ℤ) * r, ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, ← hr]
    ring
  · have hmap : ((m : ℚ) • T).map (Rat.cast : ℚ → ℝ) = (m : ℝ) • T.map Rat.cast := by
      ext i j; simp
    rw [hmap]
    refine ⟨isHermitian_iff_isSymm.mpr ((h.1.1.map _).smul (m : ℝ)), fun x hx ↦ ?_⟩
    have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
          star xi * ((m : ℝ) • T.map Rat.cast) i j * xj) =
        (m : ℝ) * (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (T.map Rat.cast) i j * xj) := by
      simp_rw [Matrix.smul_apply, smul_eq_mul,
        show ∀ (a b c : ℝ), a * ((m : ℝ) * b) * c = (m : ℝ) * (a * b * c) from
          fun a b c ↦ by ring, ← Finsupp.mul_sum]
    rw [hsum]
    exact mul_pos (Nat.cast_pos.mpr hm) (h.2.2 hx)

/-- Cauchy–Schwarz off-diagonal vanishing: if `A : Matrix I I ℝ` is positive semidefinite and
`A k k = 0`, then `A i k = 0` and `A k i = 0`. -/
theorem posSemidef_zero_corner_offDiag_eq_zero {I : Type*} [Finite I]
    {A : Matrix I I ℝ} (hA : A.PosSemidef) {k : I} (hk : A k k = 0) (i : I) :
    A i k = 0 ∧ A k i = 0 := by
  classical
  let _ := Fintype.ofFinite I
  have hsym : ∀ a b, A b a = A a b := fun a b ↦ congrFun (congrFun hA.1.eq a) b
  have hq : ∀ t : ℝ, 0 ≤ A i i + 2 * t * A i k := fun t ↦ by
    let v : I → ℝ := fun j ↦ (if j = i then 1 else 0) + t * (if j = k then 1 else 0)
    have hv := hA.dotProduct_mulVec_nonneg v
    have heq : star v ⬝ᵥ (A *ᵥ v) = A i i + 2 * t * A i k := by
      simp only [dotProduct, mulVec, star_trivial, v]
      have h1 : ∀ j : I, ∑ x : I, A j x * ((if x = i then (1 : ℝ) else 0) +
          t * (if x = k then 1 else 0)) = A j i + t * A j k := fun j ↦ by
        simp [mul_add, Finset.sum_add_distrib, Finset.sum_ite_eq', mul_comm]
      simp_rw [h1, add_mul, mul_add, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have ha : ∑ x : I, (t * if x = k then (1 : ℝ) else 0) * A x i = t * A k i := by simp
      have hb : ∑ x : I, (t * if x = k then (1 : ℝ) else 0) * (t * A x k) = t * (t * A k k) := by
        simp
      rw [ha, hb, hk, hsym i k]; ring
    linarith
  have h0 : A i k = 0 := by
    by_contra hne
    have := hq (-(A i i + 1) / (2 * A i k))
    have hmul : 2 * (-(A i i + 1) / (2 * A i k)) * A i k = -(A i i + 1) := by field_simp [hne]
    linarith
  exact ⟨h0, by rw [hsym, h0]⟩

end HalfIntegral

section ModularSpace

/-- Complex symmetric matrices `(I → I → ℂ)` as a complex submodule. -/
def siegelSymmSubmodule (I : Type*) : Submodule ℂ (I → I → ℂ) where
  carrier := {M | (Matrix.of M).IsSymm}
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := isSymm_zero
  smul_mem' c _ h := h.smul c

/-- Open domain `{M ∈ Sym_I(ℂ) : Im(M) > 0}` inside `siegelSymmSubmodule I`. -/
def siegelOpenDomain (I : Type*) : Set (siegelSymmSubmodule I) :=
  {M | ((Matrix.of M.val).map Complex.im).PosDef}

theorem mem_siegelOpenDomain_iff {I : Type*} (M : siegelSymmSubmodule I) :
    M ∈ siegelOpenDomain I ↔ ((Matrix.of M.val).map Complex.im).PosDef := Iff.rfl

variable {I : Type*} [Fintype I]

/-- Extension of `F : ℍ_I → V` to `siegelSymmSubmodule I`, equal to `F` on `siegelOpenDomain I`. -/
noncomputable def siegelExtend {V : Type*} [Zero V]
    (F : Matrix.SiegelUpperHalfSpace I → V) (M : siegelSymmSubmodule I) : V := by
  classical
  exact if h : M ∈ siegelOpenDomain I then F ⟨Matrix.of M.val, M.property, h⟩ else 0

theorem siegelExtend_apply_mem {V : Type*} [Zero V] (F : Matrix.SiegelUpperHalfSpace I → V)
    {M : siegelSymmSubmodule I} (h : M ∈ siegelOpenDomain I) :
    siegelExtend F M = F ⟨Matrix.of M.val, M.property, h⟩ := by
  classical
  exact dite_eq_left h

@[simp]
theorem siegelExtend_val {V : Type*} [Zero V] (F : Matrix.SiegelUpperHalfSpace I → V)
    (τ : Matrix.SiegelUpperHalfSpace I) :
    siegelExtend F ⟨Matrix.of.symm τ.val, τ.isSymm⟩ = F τ :=
  siegelExtend_apply_mem F τ.posDef_im

/-- Holomorphicity of `F : ℍ_I → V`: complex differentiability on `siegelOpenDomain I`. -/
def IsSiegelHolomorphic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (F : Matrix.SiegelUpperHalfSpace I → V) : Prop :=
  DifferentiableOn ℂ (siegelExtend F) (siegelOpenDomain I)

theorem isSiegelHolomorphic_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (F : Matrix.SiegelUpperHalfSpace I → V) :
    IsSiegelHolomorphic F ↔ DifferentiableOn ℂ (siegelExtend F) (siegelOpenDomain I) := Iff.rfl

theorem isSiegelHolomorphic_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (v : V) :
    IsSiegelHolomorphic (fun _ : Matrix.SiegelUpperHalfSpace I ↦ v) := by
  classical
  refine (differentiableOn_const v).congr fun M hM ↦ ?_
  have hp : M ∈ siegelOpenDomain I := hM
  simp only [siegelExtend]; exact dite_eq_left hp

theorem IsSiegelHolomorphic.add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F₁ F₂ : Matrix.SiegelUpperHalfSpace I → V}
    (h₁ : IsSiegelHolomorphic F₁) (h₂ : IsSiegelHolomorphic F₂) :
    IsSiegelHolomorphic (F₁ + F₂) := by
  classical
  refine (DifferentiableOn.add h₁ h₂).congr fun M hM ↦ ?_
  have hp : M ∈ siegelOpenDomain I := hM
  simp only [siegelExtend, Pi.add_apply]
  rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp]

theorem IsSiegelHolomorphic.smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : ℂ) {F : Matrix.SiegelUpperHalfSpace I → V} (h : IsSiegelHolomorphic F) :
    IsSiegelHolomorphic (c • F) := by
  classical
  refine (DifferentiableOn.const_smul h c).congr fun M hM ↦ ?_
  have hp : M ∈ siegelOpenDomain I := hM
  simp only [siegelExtend, Pi.smul_apply]
  rw [dite_eq_left hp, dite_eq_left hp]

theorem IsSiegelHolomorphic.mul {F₁ F₂ : Matrix.SiegelUpperHalfSpace I → ℂ}
    (h₁ : IsSiegelHolomorphic F₁) (h₂ : IsSiegelHolomorphic F₂) :
    IsSiegelHolomorphic (F₁ * F₂) := by
  classical
  refine (DifferentiableOn.mul h₁ h₂).congr fun M hM ↦ ?_
  have hp : M ∈ siegelOpenDomain I := hM
  simp only [siegelExtend, Pi.mul_apply]
  rw [dite_eq_left hp, dite_eq_left hp, dite_eq_left hp]

/-- Boundedness on vertical Siegel strips `{τ : Im(τ) - Y₀ ≥ 0}` for every `Y₀ > 0`. -/
def IsBoundedOnSiegelStrip {V : Type*} [NormedAddCommGroup V]
    (F : Matrix.SiegelUpperHalfSpace I → V) : Prop :=
  ∀ Y₀ : Matrix I I ℝ, Y₀.PosDef →
    ∃ C : ℝ, ∀ τ : Matrix.SiegelUpperHalfSpace I, (τ.im - Y₀).PosSemidef → ‖F τ‖ ≤ C

/-- Convergent Siegel Fourier expansion supported on half-integral `T ≥ 0` (cusp width `1`). -/
def HasSiegelFourierExpansion {V : Type*} [AddCommMonoid V] [TopologicalSpace V]
    [Module ℂ V] (F : Matrix.SiegelUpperHalfSpace I → V) (a : Matrix I I ℚ → V) : Prop :=
  (∀ T : Matrix I I ℚ, a T ≠ 0 → IsHalfIntegralPosSemidef T) ∧
    ∀ τ : Matrix.SiegelUpperHalfSpace I,
      HasSum (fun T : Matrix I I ℚ ↦
        Complex.exp (2 * Real.pi * Complex.I * ((T.map (Rat.cast : ℚ → ℂ)) * τ.val).trace) •
          a T) (F τ)

/-- Convergent Siegel Fourier expansion of positive cusp width `h ≥ 1`, supported on rational
symmetric matrices `T` such that `(h : ℚ) • T` is half-integral positive semidefinite. -/
def HasSiegelWidthFourierExpansion {V : Type*} [AddCommMonoid V] [TopologicalSpace V]
    [Module ℂ V] (h : ℕ) (F : Matrix.SiegelUpperHalfSpace I → V) (a : Matrix I I ℚ → V) : Prop :=
  0 < h ∧ (∀ T : Matrix I I ℚ, a T ≠ 0 → IsHalfIntegralPosSemidef ((h : ℚ) • T)) ∧
    ∀ τ : Matrix.SiegelUpperHalfSpace I,
      HasSum (fun T : Matrix I I ℚ ↦
        Complex.exp (2 * Real.pi * Complex.I * ((T.map (Rat.cast : ℚ → ℂ)) * τ.val).trace) •
          a T) (F τ)

@[simp]
theorem hasSiegelWidthFourierExpansion_one_iff {V : Type*} [AddCommMonoid V] [TopologicalSpace V]
    [Module ℂ V] (F : Matrix.SiegelUpperHalfSpace I → V) (a : Matrix I I ℚ → V) :
    HasSiegelWidthFourierExpansion 1 F a ↔ HasSiegelFourierExpansion F a := by
  simp [HasSiegelWidthFourierExpansion, HasSiegelFourierExpansion]

variable [DecidableEq I]

/-- Vector-valued Siegel modular form `F ∈ M_ρ(Γ)`. -/
structure SiegelModularForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ρ : Representation ℂ (GL I ℂ) V) (Γ : Subgroup (TauCeti.GLSymplectic I ℤ)) where
  /-- Underlying map `ℍ_I → V` on the Siegel upper half-space. -/
  toFun : Matrix.SiegelUpperHalfSpace I → V
  /-- Complex differentiability on the open symmetric domain `siegelOpenDomain I`. -/
  holo' : IsSiegelHolomorphic toFun
  /-- Invariance under the weight-`ρ` slash action for all `γ ∈ Γ`. -/
  slash_eq' : ∀ γ ∈ Γ, siegelSlashInt ρ γ toFun = toFun
  /-- Boundedness on vertical Siegel strips at every symplectic cusp `δ ∈ Sp_{2I}(ℤ)`. -/
  bdd_at_cusps' : ∀ δ : TauCeti.GLSymplectic I ℤ,
    IsBoundedOnSiegelStrip (siegelSlashInt ρ δ toFun)

/-- Vector-valued Siegel cusp form `F ∈ S_ρ(Γ)`. -/
structure SiegelCuspForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ρ : Representation ℂ (GL I ℂ) V) (Γ : Subgroup (TauCeti.GLSymplectic I ℤ))
    extends SiegelModularForm ρ Γ where
  /-- Fourier expansion of some cusp width `h ≥ 1` at every cusp `δ ∈ Sp_{2I}(ℤ)` supported on
  strictly positive definite `(h : ℚ) • T`. -/
  cusp_fourier' : ∀ δ : TauCeti.GLSymplectic I ℤ,
    ∃ (h : ℕ) (a : Matrix I I ℚ → V),
      HasSiegelWidthFourierExpansion h (siegelSlashInt ρ δ toFun) a ∧
        (∀ T : Matrix I I ℚ, a T ≠ 0 → IsHalfIntegralPosDef ((h : ℚ) • T))

section BundledAPI

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {ρ : Representation ℂ (GL I ℂ) V} {Γ : Subgroup (TauCeti.GLSymplectic I ℤ)}

/-- Coercion from `SiegelModularForm ρ Γ` to functions `ℍ_I → V`. -/
instance : FunLike (SiegelModularForm ρ Γ) (Matrix.SiegelUpperHalfSpace I) V where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise extensionality for `SiegelModularForm`. -/
@[ext]
theorem SiegelModularForm.ext {F G : SiegelModularForm ρ Γ} (h : ∀ τ, F τ = G τ) : F = G :=
  DFunLike.ext F G h

/-- Coercion from `SiegelCuspForm ρ Γ` to functions `ℍ_I → V`. -/
instance : FunLike (SiegelCuspForm ρ Γ) (Matrix.SiegelUpperHalfSpace I) V where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- Pointwise extensionality for `SiegelCuspForm`. -/
@[ext]
theorem SiegelCuspForm.ext {F G : SiegelCuspForm ρ Γ} (h : ∀ τ, F τ = G τ) : F = G :=
  DFunLike.ext F G h

/-- Zero Siegel modular form. -/
noncomputable instance : Zero (SiegelModularForm ρ Γ) where
  zero :=
    { toFun := 0
      holo' := isSiegelHolomorphic_const 0
      slash_eq' := fun _ _ ↦ by ext τ; simp [siegelSlashInt]
      bdd_at_cusps' := fun _ _ _ ↦ ⟨0, fun _ _ ↦ by simp [siegelSlashInt]⟩ }

/-- Pointwise addition of Siegel modular forms. -/
noncomputable instance : Add (SiegelModularForm ρ Γ) where
  add F₁ F₂ :=
    { toFun := F₁.toFun + F₂.toFun
      holo' := F₁.holo'.add F₂.holo'
      slash_eq' := fun γ hγ ↦ by
        change siegelSlash ρ _ (F₁.toFun + F₂.toFun) = _
        rw [siegelSlash_add]; exact congrArg₂ (· + ·) (F₁.slash_eq' γ hγ) (F₂.slash_eq' γ hγ)
      bdd_at_cusps' := fun δ Y₀ hY₀ ↦ by
        obtain ⟨C₁, hC₁⟩ := F₁.bdd_at_cusps' δ Y₀ hY₀
        obtain ⟨C₂, hC₂⟩ := F₂.bdd_at_cusps' δ Y₀ hY₀
        refine ⟨C₁ + C₂, fun τ hτ ↦ ?_⟩
        change ‖siegelSlash ρ _ (F₁.toFun + F₂.toFun) τ‖ ≤ _
        rw [siegelSlash_add, Pi.add_apply]
        exact (norm_add_le _ _).trans (add_le_add (hC₁ τ hτ) (hC₂ τ hτ)) }

/-- Complex scalar multiplication on Siegel modular forms. -/
noncomputable instance : SMul ℂ (SiegelModularForm ρ Γ) where
  smul c F :=
    { toFun := c • F.toFun
      holo' := F.holo'.smul c
      slash_eq' := fun γ hγ ↦ by
        change siegelSlash ρ _ (c • F.toFun) = _
        rw [siegelSlash_smul]; exact congrArg (c • ·) (F.slash_eq' γ hγ)
      bdd_at_cusps' := fun δ Y₀ hY₀ ↦ by
        obtain ⟨C, hC⟩ := F.bdd_at_cusps' δ Y₀ hY₀
        refine ⟨‖c‖ * C, fun τ hτ ↦ ?_⟩
        change ‖siegelSlash ρ _ (c • F.toFun) τ‖ ≤ _
        rw [siegelSlash_smul, Pi.smul_apply, norm_smul]
        exact mul_le_mul_of_nonneg_left (hC τ hτ) (norm_nonneg c) }

/-- Negation on Siegel modular forms. -/
noncomputable instance : Neg (SiegelModularForm ρ Γ) where neg F := (-1 : ℂ) • F

/-- Subtraction on Siegel modular forms. -/
noncomputable instance : Sub (SiegelModularForm ρ Γ) where sub F₁ F₂ := F₁ + -F₂

/-- Natural-number scalar multiplication on Siegel modular forms. -/
noncomputable instance : SMul ℕ (SiegelModularForm ρ Γ) where smul n F := (n : ℂ) • F

/-- Integer scalar multiplication on Siegel modular forms. -/
noncomputable instance : SMul ℤ (SiegelModularForm ρ Γ) where smul n F := (n : ℂ) • F

@[simp] theorem SiegelModularForm.coe_zero :
    ((0 : SiegelModularForm ρ Γ) : Matrix.SiegelUpperHalfSpace I → V) = 0 := rfl

@[simp] theorem SiegelModularForm.coe_add (F₁ F₂ : SiegelModularForm ρ Γ) :
    ((F₁ + F₂ : SiegelModularForm ρ Γ) : Matrix.SiegelUpperHalfSpace I → V) = F₁ + F₂ := rfl

@[simp] theorem SiegelModularForm.coe_smul (c : ℂ) (F : SiegelModularForm ρ Γ) :
    ((c • F : SiegelModularForm ρ Γ) : Matrix.SiegelUpperHalfSpace I → V) = c • ⇑F := rfl

@[simp] theorem SiegelModularForm.coe_neg (F : SiegelModularForm ρ Γ) :
    ((-F : SiegelModularForm ρ Γ) : Matrix.SiegelUpperHalfSpace I → V) = -⇑F := by
  ext τ; change (-1 : ℂ) • F τ = -F τ; simp

@[simp] theorem SiegelModularForm.coe_sub (F₁ F₂ : SiegelModularForm ρ Γ) :
    ((F₁ - F₂ : SiegelModularForm ρ Γ) : Matrix.SiegelUpperHalfSpace I → V) = ⇑F₁ - ⇑F₂ := by
  ext τ; change F₁ τ + (-1 : ℂ) • F₂ τ = F₁ τ - F₂ τ; simp [sub_eq_add_neg]

/-- Additive group structure on `SiegelModularForm ρ Γ`. -/
noncomputable instance : AddCommGroup (SiegelModularForm ρ Γ) :=
  DFunLike.coe_injective.addCommGroup DFunLike.coe
    SiegelModularForm.coe_zero SiegelModularForm.coe_add SiegelModularForm.coe_neg
    SiegelModularForm.coe_sub
    (fun F n ↦ by ext τ; change (n : ℂ) • F τ = n • F τ; rw [← Nat.cast_smul_eq_nsmul ℂ n])
    (fun F n ↦ by ext τ; change (n : ℂ) • F τ = n • F τ; rw [← Int.cast_smul_eq_zsmul ℂ n])

/-- Complex vector space structure on `SiegelModularForm ρ Γ`. -/
noncomputable instance : Module ℂ (SiegelModularForm ρ Γ) :=
  DFunLike.coe_injective.module ℂ
    { toFun := DFunLike.coe, map_zero' := by ext; rfl, map_add' := fun _ _ ↦ by ext; rfl }
    SiegelModularForm.coe_smul

/-- Zero Siegel cusp form. -/
noncomputable instance : Zero (SiegelCuspForm ρ Γ) where
  zero :=
    { toSiegelModularForm := 0
      cusp_fourier' := fun _ ↦ ⟨1, 0, ⟨one_pos, fun _ h ↦ (h rfl).elim, fun _ ↦ by
        have h0 : (0 : SiegelModularForm ρ Γ).toFun = 0 := SiegelModularForm.coe_zero
        simp [siegelSlashInt, h0, hasSum_zero]⟩, fun _ h ↦ (h rfl).elim⟩ }

/-- Pointwise addition of Siegel cusp forms over common cusp width `h₁ * h₂`. -/
noncomputable instance : Add (SiegelCuspForm ρ Γ) where
  add F₁ F₂ :=
    { toSiegelModularForm := F₁.toSiegelModularForm + F₂.toSiegelModularForm
      cusp_fourier' := fun δ ↦ by
        obtain ⟨h₁, a₁, ⟨hh₁, _, ha₁⟩, hp₁⟩ := F₁.cusp_fourier' δ
        obtain ⟨h₂, a₂, ⟨hh₂, _, ha₂⟩, hp₂⟩ := F₂.cusp_fourier' δ
        have hp12 : ∀ T, (a₁ + a₂) T ≠ 0 →
            IsHalfIntegralPosDef (((h₁ * h₂ : ℕ) : ℚ) • T) := fun T hT ↦ by
          by_cases h1 : a₁ T = 0
          · have h2 : a₂ T ≠ 0 := fun h2 ↦ hT (by simp [h1, h2])
            have heq : ((h₁ * h₂ : ℕ) : ℚ) • T = (h₁ : ℚ) • ((h₂ : ℚ) • T) := by
              rw [Nat.cast_mul, mul_smul]
            rw [heq]
            exact (hp₂ T h2).natCast_smul hh₁
          · have heq : ((h₁ * h₂ : ℕ) : ℚ) • T = (h₂ : ℚ) • ((h₁ : ℚ) • T) := by
              rw [Nat.cast_mul, mul_comm, mul_smul]
            rw [heq]
            exact (hp₁ T h1).natCast_smul hh₂
        refine ⟨h₁ * h₂, a₁ + a₂,
          ⟨Nat.mul_pos hh₁ hh₂, fun T hT ↦ (hp12 T hT).isHalfIntegralPosSemidef, fun τ ↦ ?_⟩, hp12⟩
        have hadd : (F₁.toSiegelModularForm + F₂.toSiegelModularForm).toFun =
            F₁.toFun + F₂.toFun := SiegelModularForm.coe_add _ _
        rw [hadd, siegelSlashInt_def, siegelSlash_add, Pi.add_apply]
        exact ((ha₁ τ).add (ha₂ τ)).congr_fun fun T ↦ by simp [smul_add] }

/-- Complex scalar multiplication on Siegel cusp forms. -/
noncomputable instance : SMul ℂ (SiegelCuspForm ρ Γ) where
  smul c F :=
    { toSiegelModularForm := c • F.toSiegelModularForm
      cusp_fourier' := fun δ ↦ by
        obtain ⟨h, a, ⟨hh, _, ha⟩, hp⟩ := F.cusp_fourier' δ
        refine ⟨h, c • a, ⟨hh, fun T hT ↦ ?_, fun τ ↦ ?_⟩, fun T hT ↦ ?_⟩
        · exact (hp T fun h0 ↦ hT (by simp [h0])).isHalfIntegralPosSemidef
        · have hsm : (c • F.toSiegelModularForm).toFun = c • F.toFun :=
            SiegelModularForm.coe_smul _ _
          rw [hsm, siegelSlashInt_def, siegelSlash_smul, Pi.smul_apply]
          exact ((ha τ).const_smul c).congr_fun fun T ↦ by
            simp only [Pi.smul_apply]; rw [smul_comm]
        · exact hp T fun h0 ↦ hT (by simp [h0]) }

/-- Negation on Siegel cusp forms. -/
noncomputable instance : Neg (SiegelCuspForm ρ Γ) where neg F := (-1 : ℂ) • F

/-- Subtraction on Siegel cusp forms. -/
noncomputable instance : Sub (SiegelCuspForm ρ Γ) where sub F₁ F₂ := F₁ + -F₂

/-- Natural-number scalar multiplication on Siegel cusp forms. -/
noncomputable instance : SMul ℕ (SiegelCuspForm ρ Γ) where smul n F := (n : ℂ) • F

/-- Integer scalar multiplication on Siegel cusp forms. -/
noncomputable instance : SMul ℤ (SiegelCuspForm ρ Γ) where smul n F := (n : ℂ) • F

@[simp] theorem SiegelCuspForm.coe_zero :
    ((0 : SiegelCuspForm ρ Γ) : Matrix.SiegelUpperHalfSpace I → V) = 0 := rfl

@[simp] theorem SiegelCuspForm.coe_add (F₁ F₂ : SiegelCuspForm ρ Γ) :
    ((F₁ + F₂ : SiegelCuspForm ρ Γ) : Matrix.SiegelUpperHalfSpace I → V) = F₁ + F₂ := rfl

@[simp] theorem SiegelCuspForm.coe_smul (c : ℂ) (F : SiegelCuspForm ρ Γ) :
    ((c • F : SiegelCuspForm ρ Γ) : Matrix.SiegelUpperHalfSpace I → V) = c • ⇑F := rfl

@[simp] theorem SiegelCuspForm.coe_neg (F : SiegelCuspForm ρ Γ) :
    ((-F : SiegelCuspForm ρ Γ) : Matrix.SiegelUpperHalfSpace I → V) = -⇑F := by
  ext τ; change (-1 : ℂ) • F τ = -F τ; simp

@[simp] theorem SiegelCuspForm.coe_sub (F₁ F₂ : SiegelCuspForm ρ Γ) :
    ((F₁ - F₂ : SiegelCuspForm ρ Γ) : Matrix.SiegelUpperHalfSpace I → V) = ⇑F₁ - ⇑F₂ := by
  ext τ; change F₁ τ + (-1 : ℂ) • F₂ τ = F₁ τ - F₂ τ; simp [sub_eq_add_neg]

/-- Additive group structure on `SiegelCuspForm ρ Γ`. -/
noncomputable instance : AddCommGroup (SiegelCuspForm ρ Γ) :=
  DFunLike.coe_injective.addCommGroup DFunLike.coe
    SiegelCuspForm.coe_zero SiegelCuspForm.coe_add SiegelCuspForm.coe_neg
    SiegelCuspForm.coe_sub
    (fun F n ↦ by ext τ; change (n : ℂ) • F τ = n • F τ; rw [← Nat.cast_smul_eq_nsmul ℂ n])
    (fun F n ↦ by ext τ; change (n : ℂ) • F τ = n • F τ; rw [← Int.cast_smul_eq_zsmul ℂ n])

/-- Complex vector space structure on `SiegelCuspForm ρ Γ`. -/
noncomputable instance : Module ℂ (SiegelCuspForm ρ Γ) :=
  DFunLike.coe_injective.module ℂ
    { toFun := DFunLike.coe, map_zero' := by ext; rfl, map_add' := fun _ _ ↦ by ext; rfl }
    SiegelCuspForm.coe_smul

end BundledAPI

end ModularSpace

/-- Scalar Siegel modular form `F ∈ M_k(Γ)` of integer weight `k ∈ ℤ`. -/
abbrev ScalarSiegelModularForm (I : Type*) [Fintype I] [DecidableEq I]
    (k : ℤ) (Γ : Subgroup (TauCeti.GLSymplectic I ℤ)) : Type _ :=
  SiegelModularForm (siegelScalarRep I k) Γ

/-- Scalar Siegel cusp form `F ∈ S_k(Γ)` of integer weight `k ∈ ℤ`. -/
abbrev ScalarSiegelCuspForm (I : Type*) [Fintype I] [DecidableEq I]
    (k : ℤ) (Γ : Subgroup (TauCeti.GLSymplectic I ℤ)) : Type _ :=
  SiegelCuspForm (siegelScalarRep I k) Γ

section ScalarAPI

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Constant weight-`0` scalar Siegel modular form `τ ↦ c`. -/
noncomputable def scalarSiegelConst (c : ℂ) (Γ : Subgroup (TauCeti.GLSymplectic I ℤ)) :
    ScalarSiegelModularForm I 0 Γ where
  toFun _ := c
  holo' := isSiegelHolomorphic_const c
  slash_eq' γ _ := by ext τ; simp [siegelSlashInt, siegelScalarRep]
  bdd_at_cusps' _ _ _ := ⟨‖c‖, fun _ _ ↦ by simp [siegelSlashInt, siegelScalarRep]⟩

@[simp, grind =]
theorem scalarSiegelConst_apply (c : ℂ) (Γ : Subgroup (TauCeti.GLSymplectic I ℤ))
    (τ : Matrix.SiegelUpperHalfSpace I) : scalarSiegelConst c Γ τ = c := rfl

/-- Pointwise multiplication of scalar Siegel modular forms:
`M_{k₁}(Γ) × M_{k₂}(Γ) → M_{k₁+k₂}(Γ)`. -/
noncomputable def ScalarSiegelModularForm.mul {k₁ k₂ : ℤ}
    {Γ : Subgroup (TauCeti.GLSymplectic I ℤ)}
    (F₁ : ScalarSiegelModularForm I k₁ Γ) (F₂ : ScalarSiegelModularForm I k₂ Γ) :
    ScalarSiegelModularForm I (k₁ + k₂) Γ where
  toFun := F₁.toFun * F₂.toFun
  holo' := F₁.holo'.mul F₂.holo'
  slash_eq' γ hγ := by
    rw [siegelSlashInt_siegelScalarRep_eq, siegelScalarSlashInt_mul,
      ← siegelSlashInt_siegelScalarRep_eq, ← siegelSlashInt_siegelScalarRep_eq,
      F₁.slash_eq' γ hγ, F₂.slash_eq' γ hγ]
  bdd_at_cusps' δ Y₀ hY₀ := by
    obtain ⟨C₁, hC₁⟩ := F₁.bdd_at_cusps' δ Y₀ hY₀
    obtain ⟨C₂, hC₂⟩ := F₂.bdd_at_cusps' δ Y₀ hY₀
    refine ⟨max C₁ 0 * max C₂ 0, fun τ hτ ↦ ?_⟩
    rw [siegelSlashInt_siegelScalarRep_eq, siegelScalarSlashInt_mul, Pi.mul_apply, norm_mul,
      ← siegelSlashInt_siegelScalarRep_eq, ← siegelSlashInt_siegelScalarRep_eq]
    exact mul_le_mul ((hC₁ τ hτ).trans (le_max_left _ _)) ((hC₂ τ hτ).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)

@[simp, grind =]
theorem ScalarSiegelModularForm.coe_mul {k₁ k₂ : ℤ}
    {Γ : Subgroup (TauCeti.GLSymplectic I ℤ)}
    (F₁ : ScalarSiegelModularForm I k₁ Γ) (F₂ : ScalarSiegelModularForm I k₂ Γ) :
    ((F₁.mul F₂ : ScalarSiegelModularForm I (k₁ + k₂) Γ) :
      Matrix.SiegelUpperHalfSpace I → ℂ) = F₁ * F₂ := rfl

omit [Fintype I] [DecidableEq I] in
/-- Cauchy convolution `∑_{T₁ + T₂ = T} a₁(T₁) a₂(T₂)` of Siegel Fourier coefficient maps. -/
noncomputable def siegelFourierConvolution
    (a₁ a₂ : Matrix I I ℚ → ℂ) (T : Matrix I I ℚ) : ℂ :=
  ∑' p : {p : Matrix I I ℚ × Matrix I I ℚ // p.1 + p.2 = T}, a₁ p.val.1 * a₂ p.val.2

omit [Fintype I] [DecidableEq I] in
@[simp, grind =]
theorem siegelFourierConvolution_apply
    (a₁ a₂ : Matrix I I ℚ → ℂ) (T : Matrix I I ℚ) :
    siegelFourierConvolution a₁ a₂ T =
      ∑' p : {p : Matrix I I ℚ × Matrix I I ℚ // p.1 + p.2 = T}, a₁ p.val.1 * a₂ p.val.2 := rfl

omit [DecidableEq I] in
/-- Cauchy convolution of absolutely convergent Siegel Fourier expansions preserves cuspidality
(`T₁ ≥ 0` and `T₂ > 0` yield `T > 0`). -/
theorem hasSiegelFourierExpansion_mul_posDef
    {F₁ F₂ : Matrix.SiegelUpperHalfSpace I → ℂ} {a₁ a₂ : Matrix I I ℚ → ℂ}
    (h₁ : HasSiegelFourierExpansion F₁ a₁) (h₂ : HasSiegelFourierExpansion F₂ a₂)
    (hs₁ : ∀ τ : Matrix.SiegelUpperHalfSpace I, Summable fun T : Matrix I I ℚ ↦
      ‖Complex.exp (2 * Real.pi * Complex.I * ((T.map (Rat.cast : ℚ → ℂ)) * τ.val).trace) *
        a₁ T‖)
    (hs₂ : ∀ τ : Matrix.SiegelUpperHalfSpace I, Summable fun T : Matrix I I ℚ ↦
      ‖Complex.exp (2 * Real.pi * Complex.I * ((T.map (Rat.cast : ℚ → ℂ)) * τ.val).trace) *
        a₂ T‖)
    (hpos₂ : ∀ T : Matrix I I ℚ, a₂ T ≠ 0 → IsHalfIntegralPosDef T) :
    HasSiegelFourierExpansion (F₁ * F₂) (siegelFourierConvolution a₁ a₂) ∧
      (∀ T : Matrix I I ℚ, siegelFourierConvolution a₁ a₂ T ≠ 0 → IsHalfIntegralPosDef T) := by
  classical
  have hsupp : ∀ T : Matrix I I ℚ,
      siegelFourierConvolution a₁ a₂ T ≠ 0 → IsHalfIntegralPosDef T := by
    intro T hT; by_contra hnot; apply hT
    have hzero : ∀ p : {p : Matrix I I ℚ × Matrix I I ℚ // p.1 + p.2 = T},
        a₁ p.val.1 * a₂ p.val.2 = 0 := fun ⟨⟨T₁, T₂⟩, hp⟩ ↦ by
      by_cases ha1 : a₁ T₁ = 0; · simp [ha1]
      by_cases ha2 : a₂ T₂ = 0; · simp [ha2]
      exact (hnot (hp ▸ (h₁.1 T₁ ha1).add_posDef (hpos₂ T₂ ha2))).elim
    simp_rw [siegelFourierConvolution_apply, hzero, tsum_zero]
  refine ⟨⟨fun T hT ↦ (hsupp T hT).isHalfIntegralPosSemidef, fun τ ↦ ?_⟩, hsupp⟩
  let f₁ : Matrix I I ℚ → ℂ := fun T ↦
    Complex.exp (2 * Real.pi * Complex.I * ((T.map (Rat.cast : ℚ → ℂ)) * τ.val).trace) * a₁ T
  let f₂ : Matrix I I ℚ → ℂ := fun T ↦
    Complex.exp (2 * Real.pi * Complex.I * ((T.map (Rat.cast : ℚ → ℂ)) * τ.val).trace) * a₂ T
  have hs1' : HasSum f₁ (F₁ τ) := by simpa [f₁, smul_eq_mul] using h₁.2 τ
  have hs2' : HasSum f₂ (F₂ τ) := by simpa [f₂, smul_eq_mul] using h₂.2 τ
  have hprod_eq : ∑' p : Matrix I I ℚ × Matrix I I ℚ, f₁ p.1 * f₂ p.2 = F₁ τ * F₂ τ := by
    rw [← hs1'.tsum_eq, ← hs2'.tsum_eq]; exact (tsum_mul_tsum_of_summable_norm (hs₁ τ) (hs₂ τ)).symm
  have hprod_sum := summable_mul_of_summable_norm (hs₁ τ) (hs₂ τ)
  let eqv := Equiv.sigmaFiberEquiv (fun p : Matrix I I ℚ × Matrix I I ℚ ↦ p.1 + p.2)
  let g : (Σ T : Matrix I I ℚ, {p : Matrix I I ℚ × Matrix I I ℚ // p.1 + p.2 = T}) → ℂ :=
    fun s ↦ f₁ s.2.val.1 * f₂ s.2.val.2
  have hsig_norm : Summable fun s ↦ ‖g s‖ := by
    have hcomp : (fun s ↦ ‖g s‖) = (fun p : Matrix I I ℚ × Matrix I I ℚ ↦ ‖f₁ p.1 * f₂ p.2‖) ∘
        eqv := rfl
    rw [hcomp, eqv.summable_iff]
    exact summable_norm_iff.mpr hprod_sum
  have hsig_sum : Summable g := hsig_norm.of_norm
  have hfib_sum : ∀ T, Summable fun p : {p : Matrix I I ℚ × Matrix I I ℚ // p.1 + p.2 = T} ↦
      f₁ p.val.1 * f₂ p.val.2 := fun _ ↦ hprod_sum.subtype _
  have houter : HasSum (fun T : Matrix I I ℚ ↦
      ∑' p : {p : Matrix I I ℚ × Matrix I I ℚ // p.1 + p.2 = T}, f₁ p.val.1 * f₂ p.val.2)
      (F₁ τ * F₂ τ) := by
    have hhas := hsig_sum.hasSum.sigma fun T ↦ (hfib_sum T).hasSum
    rwa [show ∑' s, g s = F₁ τ * F₂ τ from by
      rw [← hprod_eq]; exact eqv.tsum_eq (fun p ↦ f₁ p.1 * f₂ p.2)] at hhas
  refine houter.congr_fun fun T ↦ ?_
  dsimp only [smul_eq_mul]; rw [siegelFourierConvolution_apply, ← tsum_mul_left]
  refine tsum_congr fun ⟨⟨T₁, T₂⟩, hp⟩ ↦ ?_
  have hadd : (T.map (Rat.cast : ℚ → ℂ) * τ.val).trace =
      (T₁.map (Rat.cast : ℚ → ℂ) * τ.val).trace +
        (T₂.map (Rat.cast : ℚ → ℂ) * τ.val).trace := by
    have : T.map (Rat.cast : ℚ → ℂ) =
        T₁.map (Rat.cast : ℚ → ℂ) + T₂.map (Rat.cast : ℚ → ℂ) := by rw [← hp]; ext; simp
    rw [this, Matrix.add_mul, Matrix.trace_add]
  simp only [f₁, f₂]; rw [hadd, mul_add, Complex.exp_add]; ring

end ScalarAPI

end SiegelModular
