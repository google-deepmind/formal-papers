module

public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Analysis.InnerProductSpace.UltraweakTopology

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Jordan $*$-Homomorphisms and the Størmer–Jacobson–Rickart Splitting Theorem

This module develops (under standard Lean axioms) theory for Jordan $*$-homomorphisms, non-unital
$*$-homomorphisms,
non-unital $*$-anti-homomorphisms, matrix-unit systems, ultraweak continuity, algebraic and $C^*$
Jordan identities, and the Størmer–Jacobson–Rickart central splitting theorem on complex
$*$-algebras admitting an $n \times n$ matrix-unit system ($n \ge 2$) or commutative multiplication.

## Main declarations

* `VonNeumannAlgebra.IsJordanStarHom`, `VonNeumannAlgebra.IsNonUnitalStarHom`,
  `VonNeumannAlgebra.IsNonUnitalStarAntiHom`, `VonNeumannAlgebra.IsMatrixUnitSystem`,
  `VonNeumannAlgebra.IsUltraweakContinuous`.
* Algebraic and $C^*$ Jordan identities: `IsJordanStarHom.map_mul_self`,
  `IsJordanStarHom.map_anticommutator`, `IsJordanStarHom.map_aba`,
  `IsJordanStarHom.map_abc_add_cba`, `IsJordanStarHom.map_isStarProjection`,
  `IsJordanStarHom.map_nonneg`, `IsJordanStarHom.norm_map_le_of_isSelfAdjoint`,
  `IsJordanStarHom.norm_map_le_two_mul`, `IsJordanStarHom.isNonUnitalStarHom_of_commute`,
  `IsMatrixUnitSystem.mem_span_starProjection`.
* Central splitting: `IsJordanStarHom.exists_central_splitting_of_matrixUnits`,
  `IsJordanStarHom.exists_central_splitting_of_commute`,
  `IsJordanStarHom.norm_map_le_of_matrixUnits`.
* Concrete witnesses: `isMatrixUnitSystem_matrixSingleTwo`, `matrixTwoMixedJordanMap`,
  `matrixTwoMixedJordanMap_witness`, `not_isJordanStarHom_two_smul_matrixTwo`,
  `isUltraweakContinuous_witness_euclideanTwo`.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace InnerProduct ComplexOrder lp Matrix

namespace VonNeumannAlgebra

/-! ### Section 1: Predicates and Ultraweak Continuity -/

section Predicates

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B]

/-- A $\mathbb{C}$-linear map $\Phi : A \to B$ between complex $*$-algebras is a **Jordan
$*$-homomorphism** if it preserves adjoints and squares of self-adjoint elements. -/
def IsJordanStarHom (Φ : A →ₗ[ℂ] B) : Prop :=
  (∀ a : A, Φ (star a) = star (Φ a)) ∧ (∀ a : A, IsSelfAdjoint a → Φ (a * a) = Φ a * Φ a)

/-- Definitional unfolding of `VonNeumannAlgebra.IsJordanStarHom`. -/
theorem isJordanStarHom_def (Φ : A →ₗ[ℂ] B) :
    IsJordanStarHom Φ =
      ((∀ a : A, Φ (star a) = star (Φ a)) ∧
        (∀ a : A, IsSelfAdjoint a → Φ (a * a) = Φ a * Φ a)) := rfl

@[simp, grind =]
theorem isJordanStarHom_iff (Φ : A →ₗ[ℂ] B) :
    IsJordanStarHom Φ ↔
      (∀ a : A, Φ (star a) = star (Φ a)) ∧
        (∀ a : A, IsSelfAdjoint a → Φ (a * a) = Φ a * Φ a) := Iff.rfl

/-- A $\mathbb{C}$-linear map $\sigma : A \to B$ between complex $*$-algebras is a **non-unital
$*$-homomorphism** if it preserves adjoints and multiplication. -/
def IsNonUnitalStarHom (σ : A →ₗ[ℂ] B) : Prop :=
  (∀ a : A, σ (star a) = star (σ a)) ∧ (∀ a b : A, σ (a * b) = σ a * σ b)

/-- Definitional unfolding of `VonNeumannAlgebra.IsNonUnitalStarHom`. -/
theorem isNonUnitalStarHom_def (σ : A →ₗ[ℂ] B) :
    IsNonUnitalStarHom σ =
      ((∀ a : A, σ (star a) = star (σ a)) ∧ (∀ a b : A, σ (a * b) = σ a * σ b)) := rfl

@[simp, grind =]
theorem isNonUnitalStarHom_iff (σ : A →ₗ[ℂ] B) :
    IsNonUnitalStarHom σ ↔
      (∀ a : A, σ (star a) = star (σ a)) ∧ (∀ a b : A, σ (a * b) = σ a * σ b) := Iff.rfl

/-- A $\mathbb{C}$-linear map $\sigma : A \to B$ between complex $*$-algebras is a **non-unital
$*$-anti-homomorphism** if it preserves adjoints and reverses multiplication. -/
def IsNonUnitalStarAntiHom (σ : A →ₗ[ℂ] B) : Prop :=
  (∀ a : A, σ (star a) = star (σ a)) ∧ (∀ a b : A, σ (a * b) = σ b * σ a)

/-- Definitional unfolding of `VonNeumannAlgebra.IsNonUnitalStarAntiHom`. -/
theorem isNonUnitalStarAntiHom_def (σ : A →ₗ[ℂ] B) :
    IsNonUnitalStarAntiHom σ =
      ((∀ a : A, σ (star a) = star (σ a)) ∧ (∀ a b : A, σ (a * b) = σ b * σ a)) := rfl

@[simp, grind =]
theorem isNonUnitalStarAntiHom_iff (σ : A →ₗ[ℂ] B) :
    IsNonUnitalStarAntiHom σ ↔
      (∀ a : A, σ (star a) = star (σ a)) ∧ (∀ a b : A, σ (a * b) = σ b * σ a) := Iff.rfl

/-- Every non-unital $*$-homomorphism is a Jordan $*$-homomorphism. -/
theorem IsNonUnitalStarHom.isJordanStarHom {σ : A →ₗ[ℂ] B} (hσ : IsNonUnitalStarHom σ) :
    IsJordanStarHom σ := ⟨hσ.1, fun a _ ↦ hσ.2 a a⟩

/-- Every non-unital $*$-anti-homomorphism is a Jordan $*$-homomorphism. -/
theorem IsNonUnitalStarAntiHom.isJordanStarHom {σ : A →ₗ[ℂ] B} (hσ : IsNonUnitalStarAntiHom σ) :
    IsJordanStarHom σ := ⟨hσ.1, fun a _ ↦ hσ.2 a a⟩

/-- Bundle a map satisfying `IsNonUnitalStarHom` as a `NonUnitalStarAlgHom`. -/
def IsNonUnitalStarHom.toNonUnitalStarAlgHom {σ : A →ₗ[ℂ] B} (hσ : IsNonUnitalStarHom σ) :
    A →⋆ₙₐ[ℂ] B where
  toFun := σ
  map_add' := σ.map_add
  map_zero' := σ.map_zero
  map_smul' := σ.map_smul
  map_mul' := hσ.2
  map_star' := hσ.1

@[simp, grind =]
theorem IsNonUnitalStarHom.toNonUnitalStarAlgHom_apply {σ : A →ₗ[ℂ] B}
    (hσ : IsNonUnitalStarHom σ) (a : A) : hσ.toNonUnitalStarAlgHom a = σ a := rfl

/-- Bundle a map satisfying `IsNonUnitalStarAntiHom` as a `NonUnitalStarAlgHom` into `Bᵐᵒᵖ`. -/
def IsNonUnitalStarAntiHom.toMulOppositeNonUnitalStarAlgHom {σ : A →ₗ[ℂ] B}
    (hσ : IsNonUnitalStarAntiHom σ) : A →⋆ₙₐ[ℂ] Bᵐᵒᵖ where
  toFun a := MulOpposite.op (σ a)
  map_add' a b := by simp [map_add]
  map_zero' := by simp
  map_smul' c a := by simp [map_smul]
  map_mul' a b := by simp [hσ.2]
  map_star' a := by simp [hσ.1]

@[simp, grind =]
theorem IsNonUnitalStarAntiHom.toMulOppositeNonUnitalStarAlgHom_apply {σ : A →ₗ[ℂ] B}
    (hσ : IsNonUnitalStarAntiHom σ) (a : A) :
    hσ.toMulOppositeNonUnitalStarAlgHom a = MulOpposite.op (σ a) := rfl

end Predicates

section MatrixUnitSystem

variable {A : Type*} [Ring A] [StarRing A]

/-- A family `e : Fin n → Fin n → A` in a $*$-ring is an **$n \times n$ matrix-unit system** if
$e_{ij}^* = e_{ji}$, $e_{ij} e_{kl} = \delta_{jk} e_{il}$, and $\sum_i e_{ii} = 1$. -/
def IsMatrixUnitSystem {n : ℕ} (e : Fin n → Fin n → A) : Prop :=
  (∀ i j, star (e i j) = e j i) ∧
    (∀ i j k l, e i j * e k l = if j = k then e i l else 0) ∧
    (∑ i, e i i = 1)

/-- Definitional unfolding of `VonNeumannAlgebra.IsMatrixUnitSystem`. -/
theorem isMatrixUnitSystem_def {n : ℕ} (e : Fin n → Fin n → A) :
    IsMatrixUnitSystem e =
      ((∀ i j, star (e i j) = e j i) ∧
        (∀ i j k l, e i j * e k l = if j = k then e i l else 0) ∧
        (∑ i, e i i = 1)) := rfl

@[simp, grind =]
theorem isMatrixUnitSystem_iff {n : ℕ} (e : Fin n → Fin n → A) :
    IsMatrixUnitSystem e ↔
      (∀ i j, star (e i j) = e j i) ∧
        (∀ i j k l, e i j * e k l = if j = k then e i l else 0) ∧
        (∑ i, e i i = 1) := Iff.rfl

/-- Every diagonal matrix unit $e_{ii}$ is a $*$-projection. -/
theorem IsMatrixUnitSystem.isStarProjection_diag {n : ℕ} {e : Fin n → Fin n → A}
    (he : IsMatrixUnitSystem e) (i : Fin n) : IsStarProjection (e i i) :=
  ⟨by change e i i * e i i = e i i; simpa using he.2.1 i i i i, he.1 i i⟩

/-- Every matrix unit $e_{ij}$ in a complex $*$-algebra lies in the $\mathbb{C}$-linear span of
$*$-projections. -/
theorem IsMatrixUnitSystem.mem_span_starProjection [Algebra ℂ A] [StarModule ℂ A]
    {n : ℕ} {e : Fin n → Fin n → A} (he : IsMatrixUnitSystem e) (i j : Fin n) :
    e i j ∈ Submodule.span ℂ {p : A | IsStarProjection p} := by
  by_cases hij : i = j
  · subst hij; exact Submodule.subset_span (he.isStarProjection_diag i)
  · have hji : j ≠ i := Ne.symm hij
    have hproj (c : ℂ) (hc : star c * c = 1) :
        IsStarProjection ((2⁻¹ : ℂ) • (e i i + e j j + c • e i j + star c • e j i)) := by
      have hc' : c * star c = 1 := by rwa [mul_comm] at hc
      refine ⟨?_, ?_⟩
      · change ((2⁻¹ : ℂ) • (e i i + e j j + c • e i j + star c • e j i)) *
            ((2⁻¹ : ℂ) • (e i i + e j j + c • e i j + star c • e j i)) = _
        have hsq : (e i i + e j j + c • e i j + star c • e j i) *
            (e i i + e j j + c • e i j + star c • e j i) =
            (2 : ℂ) • (e i i + e j j + c • e i j + star c • e j i) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, he.2.1,
            hij, hji, ↓reduceIte, smul_zero, add_zero, zero_add, smul_add, smul_smul, hc, hc',
            one_smul]; module
        rw [smul_mul_smul_comm, hsq, smul_smul]; norm_num
      · change star ((2⁻¹ : ℂ) • (e i i + e j j + c • e i j + star c • e j i)) = _
        simp only [star_smul, star_add, he.1, star_star, star_inv₀, star_ofNat]
        congr 1; abel
    let p (c : ℂ) : A := (2⁻¹ : ℂ) • (e i i + e j j + c • e i j + star c • e j i)
    have hp (c : ℂ) (hc : star c * c = 1) :
        p c ∈ Submodule.span ℂ {q : A | IsStarProjection q} :=
      Submodule.subset_span (hproj c hc)
    have hcomb : e i j =
        (2⁻¹ : ℂ) • ((p 1 - p (-1)) - Complex.I • (p Complex.I - p (-Complex.I))) := by
      have h1 : p 1 - p (-1) = e i j + e j i := by
        dsimp only [p]; simp only [star_one, star_neg]; module
      have hI : p Complex.I - p (-Complex.I) = Complex.I • (e i j - e j i) := by
        dsimp only [p]; simp only [star_neg, Complex.star_def, Complex.conj_I]; module
      rw [h1, hI, smul_smul, Complex.I_mul_I]; module
    rw [hcomb]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.sub_mem _ (hp 1 (by simp)) (hp (-1) (by simp)))
      (Submodule.smul_mem _ _
        (Submodule.sub_mem _ (hp Complex.I (by simp [Complex.I_mul_I]))
          (hp (-Complex.I) (by simp [Complex.I_mul_I])))))

end MatrixUnitSystem

section UltraweakContinuity

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]

/-- A map $f : M \to N$ between concrete von Neumann algebras is **ultraweakly continuous** if it
is continuous when $M$ and $N$ carry the subspace topologies inherited from the ultraweak operator
topologies on $\mathcal{B}(H_1)$ and $\mathcal{B}(H_2)$. -/
def IsUltraweakContinuous {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}
    (f : M → N) : Prop :=
  Continuous fun x : {A : TauCeti.ContinuousLinearMapUltraweak ℂ H₁ H₁ // A.toCLM ∈ M} ↦
    TauCeti.ContinuousLinearMapUltraweak.ofCLM ((f ⟨x.val.toCLM, x.property⟩ : N) : H₂ →L[ℂ] H₂)

/-- Definitional unfolding of `VonNeumannAlgebra.IsUltraweakContinuous`. -/
theorem isUltraweakContinuous_def {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}
    (f : M → N) :
    IsUltraweakContinuous f =
      Continuous fun x : {A : TauCeti.ContinuousLinearMapUltraweak ℂ H₁ H₁ // A.toCLM ∈ M} ↦
        TauCeti.ContinuousLinearMapUltraweak.ofCLM
            ((f ⟨x.val.toCLM, x.property⟩ : N) : H₂ →L[ℂ] H₂) := rfl

@[simp, grind =]
theorem isUltraweakContinuous_iff {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}
    (f : M → N) :
    IsUltraweakContinuous f ↔
      Continuous fun x : {A : TauCeti.ContinuousLinearMapUltraweak ℂ H₁ H₁ // A.toCLM ∈ M} ↦
        TauCeti.ContinuousLinearMapUltraweak.ofCLM
            ((f ⟨x.val.toCLM, x.property⟩ : N) : H₂ →L[ℂ] H₂) :=
  Iff.rfl

/-- The identity map on a concrete von Neumann algebra is ultraweakly continuous. -/
theorem isUltraweakContinuous_id (M : VonNeumannAlgebra H₁) :
    IsUltraweakContinuous (id : M → M) := by
  rw [isUltraweakContinuous_iff]; exact continuous_subtypeVal

/-- Composition of ultraweakly continuous maps is ultraweakly continuous. -/
theorem IsUltraweakContinuous.comp {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}
    {P : VonNeumannAlgebra H₃} {g : N → P} {f : M → N}
    (hg : IsUltraweakContinuous g) (hf : IsUltraweakContinuous f) :
    IsUltraweakContinuous (g ∘ f) := by
  rw [isUltraweakContinuous_iff] at hg hf ⊢
  exact hg.comp (hf.subtype_mk fun x ↦ (f ⟨x.val.toCLM, x.property⟩).property)

/-- Pointwise sum of ultraweakly continuous maps is ultraweakly continuous. -/
theorem IsUltraweakContinuous.add {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}
    {f g : M → N} (hf : IsUltraweakContinuous f) (hg : IsUltraweakContinuous g) :
    IsUltraweakContinuous (fun x ↦ f x + g x) := by
  rw [isUltraweakContinuous_iff] at hf hg ⊢; exact hf.add hg

/-- Pointwise difference of ultraweakly continuous maps is ultraweakly continuous. -/
theorem IsUltraweakContinuous.sub {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}
    {f g : M → N} (hf : IsUltraweakContinuous f) (hg : IsUltraweakContinuous g) :
    IsUltraweakContinuous (fun x ↦ f x - g x) := by
  rw [isUltraweakContinuous_iff] at hf hg ⊢; exact hf.sub hg

/-- Scalar multiple of an ultraweakly continuous map is ultraweakly continuous. -/
theorem IsUltraweakContinuous.smul {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}
    (c : ℂ) {f : M → N} (hf : IsUltraweakContinuous f) :
    IsUltraweakContinuous (fun x ↦ c • f x) := by
  rw [isUltraweakContinuous_iff] at hf ⊢; exact hf.const_smul c

/-- Left multiplication by a fixed element preserves ultraweak continuity. -/
theorem IsUltraweakContinuous.const_mul {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}
    (a : N) {f : M → N} (hf : IsUltraweakContinuous f) :
    IsUltraweakContinuous (fun x ↦ a * f x) := by
  rw [isUltraweakContinuous_iff] at hf ⊢
  exact (continuous_const_mul (TauCeti.ContinuousLinearMapUltraweak.ofCLM a.val)).comp hf

/-- Right multiplication by a fixed element preserves ultraweak continuity. -/
theorem IsUltraweakContinuous.mul_const {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}
    (a : N) {f : M → N} (hf : IsUltraweakContinuous f) :
    IsUltraweakContinuous (fun x ↦ f x * a) := by
  rw [isUltraweakContinuous_iff] at hf ⊢
  exact (continuous_mul_const (TauCeti.ContinuousLinearMapUltraweak.ofCLM a.val)).comp hf

/-- Composing an ultraweakly continuous map with `star` preserves ultraweak continuity. -/
theorem IsUltraweakContinuous.star {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}
    {f : M → N} (hf : IsUltraweakContinuous f) :
    IsUltraweakContinuous (fun x ↦ star (f x)) := by
  rw [isUltraweakContinuous_iff] at hf ⊢; exact continuous_star.comp hf

/-- Ultraweak continuity preserves ultraweak limits of nets in `M`. -/
theorem IsUltraweakContinuous.tendsto {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}
    {f : M → N} (hf : IsUltraweakContinuous f) {ι : Type*} {l : Filter ι} {x : ι → M} {a : M}
    (hx : Tendsto (fun i ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (x i : H₁ →L[ℂ] H₁)) l
      (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM (a : H₁ →L[ℂ] H₁)))) :
    Tendsto (fun i ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (f (x i) : H₂ →L[ℂ] H₂)) l
      (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM (f a : H₂ →L[ℂ] H₂))) := by
  rw [isUltraweakContinuous_iff] at hf
  have hsub : Tendsto (fun i ↦ (⟨TauCeti.ContinuousLinearMapUltraweak.ofCLM (x i : H₁ →L[ℂ] H₁),
      (x i).property⟩ : {A : TauCeti.ContinuousLinearMapUltraweak ℂ H₁ H₁ // A.toCLM ∈ M})) l
      (𝓝 ⟨TauCeti.ContinuousLinearMapUltraweak.ofCLM (a : H₁ →L[ℂ] H₁), a.property⟩) :=
    tendsto_subtype_rng.mpr hx
  exact (hf.tendsto _).comp hsub

/-- Filter-convergence characterization of `VonNeumannAlgebra.IsUltraweakContinuous`. -/
theorem isUltraweakContinuous_tendsto_iff {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}
    (f : M → N) :
    IsUltraweakContinuous f ↔
      ∀ {l : Filter {A : TauCeti.ContinuousLinearMapUltraweak ℂ H₁ H₁ // A.toCLM ∈ M}}
        {x : {A : TauCeti.ContinuousLinearMapUltraweak ℂ H₁ H₁ // A.toCLM ∈ M} → M} {a : M},
        Tendsto (fun i ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (x i : H₁ →L[ℂ] H₁)) l
          (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM (a : H₁ →L[ℂ] H₁))) →
        Tendsto (fun i ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (f (x i) : H₂ →L[ℂ] H₂)) l
          (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM (f a : H₂ →L[ℂ] H₂))) := by
  refine ⟨fun hf _ _ _ hx ↦ hf.tendsto hx, fun h ↦ ?_⟩
  rw [isUltraweakContinuous_iff, continuous_iff_continuousAt]
  intro x
  exact h (x := fun y ↦ ⟨y.val.toCLM, y.property⟩) (a := ⟨x.val.toCLM, x.property⟩)
    continuous_subtypeVal.continuousAt

/-- Characterization of ultraweak continuity in terms of all normal vector-sum functionals
$x \mapsto \sum_n \langle \eta_n, f(x) \xi_n \rangle$. -/
theorem isUltraweakContinuous_iff_forall_tsum_inner_continuous
    {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂} (f : M → N) :
    IsUltraweakContinuous f ↔
      ∀ (ξ η : ℓ²(ℕ, H₂)),
        Continuous fun x : {A : TauCeti.ContinuousLinearMapUltraweak ℂ H₁ H₁ // A.toCLM ∈ M} ↦
          ∑' n, ⟪η n, ((f ⟨x.val.toCLM, x.property⟩ : N) : H₂ →L[ℂ] H₂) (ξ n)⟫_ℂ := by
  rw [isUltraweakContinuous_iff]
  refine ⟨fun hf ξ η ↦ ((TauCeti.ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply
      ξ η).comp hf).congr fun x ↦ lp.inner_ampliation_apply _ ξ η,
    fun h ↦ TauCeti.ContinuousLinearMapUltraweak.continuous_of_continuous_inner_ampliation_apply
      fun ξ η ↦ (h ξ η).congr fun x ↦ (lp.inner_ampliation_apply _ ξ η).symm⟩

/-- Polarization criterion: a map $f : M \to N$ is ultraweakly continuous iff for every positive
normal functional $y \mapsto \sum_n \langle \xi_n, y \xi_n \rangle$ on $N$, its pullback along $f$
is ultraweakly continuous on $M$. -/
theorem isUltraweakContinuous_iff_forall_tsum_inner_self_continuous
    {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂} (f : M → N) :
    IsUltraweakContinuous f ↔
      ∀ ξ : ℓ²(ℕ, H₂),
        Continuous fun x : {A : TauCeti.ContinuousLinearMapUltraweak ℂ H₁ H₁ // A.toCLM ∈ M} ↦
          ∑' n, ⟪ξ n, ((f ⟨x.val.toCLM, x.property⟩ : N) : H₂ →L[ℂ] H₂) (ξ n)⟫_ℂ := by
  rw [isUltraweakContinuous_iff_forall_tsum_inner_continuous]
  refine ⟨fun h ξ ↦ h ξ ξ, fun h ξ η ↦ ?_⟩
  have hpol (T : H₂ →L[ℂ] H₂) :
      ⟪η, lp.ampliation ℕ 2 T ξ⟫_ℂ =
        (4⁻¹ : ℂ) *
          (⟪η + ξ, lp.ampliation ℕ 2 T (η + ξ)⟫_ℂ - ⟪η - ξ, lp.ampliation ℕ 2 T (η - ξ)⟫_ℂ -
            Complex.I * ⟪η + Complex.I • ξ, lp.ampliation ℕ 2 T (η + Complex.I • ξ)⟫_ℂ +
            Complex.I * ⟪η - Complex.I • ξ, lp.ampliation ℕ 2 T (η - Complex.I • ξ)⟫_ℂ) := by
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf; simp [Complex.I_sq]; ring
  have hdiag (ζ : ℓ²(ℕ, H₂)) :
      Continuous fun x : {A : TauCeti.ContinuousLinearMapUltraweak ℂ H₁ H₁ // A.toCLM ∈ M} ↦
        ⟪ζ, lp.ampliation ℕ 2 ((f ⟨x.val.toCLM, x.property⟩ : N) : H₂ →L[ℂ] H₂) ζ⟫_ℂ :=
    (h ζ).congr fun x ↦ (lp.inner_ampliation_apply _ ζ ζ).symm
  let g : {A : TauCeti.ContinuousLinearMapUltraweak ℂ H₁ H₁ // A.toCLM ∈ M} → ℂ := fun x ↦
    (4⁻¹ : ℂ) *
      (⟪η + ξ, lp.ampliation ℕ 2 ((f ⟨x.val.toCLM, x.property⟩ : N) : H₂ →L[ℂ] H₂) (η + ξ)⟫_ℂ -
        ⟪η - ξ, lp.ampliation ℕ 2 ((f ⟨x.val.toCLM, x.property⟩ : N) : H₂ →L[ℂ] H₂) (η - ξ)⟫_ℂ -
        Complex.I * ⟪η + Complex.I • ξ,
          lp.ampliation ℕ 2 ((f ⟨x.val.toCLM, x.property⟩ : N) : H₂ →L[ℂ] H₂) (η +
              Complex.I • ξ)⟫_ℂ +
        Complex.I * ⟪η - Complex.I • ξ,
          lp.ampliation ℕ 2 ((f ⟨x.val.toCLM, x.property⟩ : N) : H₂ →L[ℂ] H₂) (η -
              Complex.I • ξ)⟫_ℂ)
  have hcomb : Continuous g :=
    continuous_const.mul ((((hdiag (η + ξ)).sub (hdiag (η - ξ))).sub
      (continuous_const.mul (hdiag (η + Complex.I • ξ)))).add
      (continuous_const.mul (hdiag (η - Complex.I • ξ))))
  exact hcomb.congr fun x ↦ by dsimp only [g]; rw [← hpol, lp.inner_ampliation_apply]

/-- Normal-functional pullback criterion: if every normal vector-sum functional on $N$ pulls back
along $f : M \to N$ to a normal vector-sum functional on $M$, then $f$ is ultraweakly continuous. -/
theorem isUltraweakContinuous_of_forall_tsum_inner_eq
    {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂} (f : M → N)
    (hf : ∀ ξ η : ℓ²(ℕ, H₂), ∃ ξ' η' : ℓ²(ℕ, H₁), ∀ x : M,
      ∑' n, ⟪η n, (f x : H₂ →L[ℂ] H₂) (ξ n)⟫_ℂ = ∑' n, ⟪η' n, (x : H₁ →L[ℂ] H₁) (ξ' n)⟫_ℂ) :
    IsUltraweakContinuous f := by
  rw [isUltraweakContinuous_iff_forall_tsum_inner_continuous]
  intro ξ η
  obtain ⟨ξ', η', h⟩ := hf ξ η
  exact ((TauCeti.ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply ξ' η').comp
    continuous_subtypeVal).congr fun x ↦
      (lp.inner_ampliation_apply _ ξ' η').trans (h ⟨x.val.toCLM, x.property⟩).symm

end UltraweakContinuity

/-! ### Section 2: Algebraic Jordan $*$-Homomorphism Identities -/

section JordanAlgebraic

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B]

private lemma cartesian_decomp (a : A) :
    ∃ h₁ h₂ : A, IsSelfAdjoint h₁ ∧ IsSelfAdjoint h₂ ∧ a = h₁ + Complex.I • h₂ ∧
      h₁ = (2⁻¹ : ℂ) • (a + star a) ∧ h₂ = (-(2⁻¹ : ℂ) * Complex.I) • (a - star a) := by
  refine ⟨(2⁻¹ : ℂ) • (a + star a), (-(2⁻¹ : ℂ) * Complex.I) • (a - star a), ?_, ?_, ?_, rfl, rfl⟩
  · change star ((2⁻¹ : ℂ) • (a + star a)) = _
    simp only [star_smul, star_add, star_star, star_inv₀, star_ofNat, add_comm]
  · change star ((-(2⁻¹ : ℂ) * Complex.I) • (a - star a)) = _
    simp only [star_smul, star_sub, star_star, star_mul', star_neg, star_inv₀, star_ofNat,
      Complex.star_def, Complex.conj_I]
    rw [← neg_sub a (star a), smul_neg, ← neg_smul]; congr 1; ring
  · simp only [smul_add, smul_sub, smul_smul]
    have hI : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) := by
      rw [mul_comm Complex.I, mul_assoc, Complex.I_mul_I]; ring
    rw [hI]; module

/-- A Jordan $*$-homomorphism preserves squares of all elements, not just self-adjoint ones. -/
theorem IsJordanStarHom.map_mul_self {Φ : A →ₗ[ℂ] B} (hΦ : IsJordanStarHom Φ) (a : A) :
    Φ (a * a) = Φ a * Φ a := by
  obtain ⟨h₁, h₂, hh₁, hh₂, rfl, -, -⟩ := cartesian_decomp a
  have h12 : Φ (h₁ * h₂ + h₂ * h₁) = Φ h₁ * Φ h₂ + Φ h₂ * Φ h₁ := by
    have hsum := hΦ.2 (h₁ + h₂) (hh₁.add hh₂)
    simp only [add_mul, mul_add, map_add] at hsum
    rw [hΦ.2 h₁ hh₁, hΦ.2 h₂ hh₂] at hsum
    have hrew : Φ (h₁ * h₂) + Φ (h₂ * h₁) =
        (Φ h₁ * Φ h₁ + Φ (h₂ * h₁) + (Φ (h₁ * h₂) + Φ h₂ * Φ h₂)) -
          Φ h₁ * Φ h₁ - Φ h₂ * Φ h₂ := by abel
    rw [map_add, hrew, hsum]; abel
  have hsq : (h₁ + Complex.I • h₂) * (h₁ + Complex.I • h₂) =
      h₁ * h₁ - h₂ * h₂ + Complex.I • (h₁ * h₂ + h₂ * h₁) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
      neg_smul, one_smul, smul_add]; abel
  rw [hsq, map_add, map_sub, map_smul, hΦ.2 h₁ hh₁, hΦ.2 h₂ hh₂, h12, map_add, map_smul]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
    neg_smul, one_smul, smul_add]; abel

/-- A Jordan $*$-homomorphism preserves anticommutators $ab + ba$. -/
theorem IsJordanStarHom.map_anticommutator {Φ : A →ₗ[ℂ] B} (hΦ : IsJordanStarHom Φ) (a b : A) :
    Φ (a * b + b * a) = Φ a * Φ b + Φ b * Φ a := by
  have hsum := hΦ.map_mul_self (a + b)
  simp only [add_mul, mul_add, map_add] at hsum
  rw [hΦ.map_mul_self a, hΦ.map_mul_self b] at hsum
  have hrew : Φ (a * b) + Φ (b * a) =
      (Φ a * Φ a + Φ (b * a) + (Φ (a * b) + Φ b * Φ b)) - Φ a * Φ a - Φ b * Φ b := by abel
  rw [map_add, hrew, hsum]; abel

private lemma two_smul_aba_eq {R : Type*} [Ring R] [Algebra ℂ R] (x y : R) :
    (2 : ℂ) • (x * y * x) =
      (x * (x * y + y * x) + (x * y + y * x) * x) - (x * x * y + y * (x * x)) := by
  simp only [mul_add, add_mul, mul_assoc]; rw [two_smul]; abel

/-- A Jordan $*$-homomorphism preserves the triple product $aba$. -/
theorem IsJordanStarHom.map_aba {Φ : A →ₗ[ℂ] B} (hΦ : IsJordanStarHom Φ) (a b : A) :
    Φ (a * b * a) = Φ a * Φ b * Φ a := by
  have h2 : (2 : ℂ) • Φ (a * b * a) = (2 : ℂ) • (Φ a * Φ b * Φ a) := by
    rw [← map_smul, two_smul_aba_eq a b, map_sub, hΦ.map_anticommutator, hΦ.map_anticommutator,
      hΦ.map_anticommutator, hΦ.map_mul_self, ← two_smul_aba_eq (Φ a) (Φ b)]
  simpa [smul_smul] using congrArg ((2⁻¹ : ℂ) • ·) h2

/-- A Jordan $*$-homomorphism preserves symmetric triple products $abc + cba$. -/
theorem IsJordanStarHom.map_abc_add_cba {Φ : A →ₗ[ℂ] B} (hΦ : IsJordanStarHom Φ) (a b c : A) :
    Φ (a * b * c + c * b * a) = Φ a * Φ b * Φ c + Φ c * Φ b * Φ a := by
  have hsum := hΦ.map_aba (a + c) b
  simp only [add_mul, mul_add, map_add] at hsum
  rw [hΦ.map_aba a b, hΦ.map_aba c b] at hsum
  have hrew : Φ (a * b * c) + Φ (c * b * a) =
      (Φ a * Φ b * Φ a + Φ (c * b * a) + (Φ (a * b * c) + Φ c * Φ b * Φ c)) -
        Φ a * Φ b * Φ a - Φ c * Φ b * Φ c := by abel
  rw [map_add, hrew, hsum]; abel

/-- A Jordan $*$-homomorphism maps $*$-projections to $*$-projections. -/
theorem IsJordanStarHom.map_isStarProjection {Φ : A →ₗ[ℂ] B} (hΦ : IsJordanStarHom Φ)
    {p : A} (hp : IsStarProjection p) : IsStarProjection (Φ p) :=
  ⟨by rw [IsIdempotentElem, ← hΦ.map_mul_self p, hp.isIdempotentElem.eq],
    by rw [IsSelfAdjoint, ← hΦ.1 p, hp.isSelfAdjoint.star_eq]⟩

/-- The image of `1` under a Jordan $*$-homomorphism is a $*$-projection. -/
theorem IsJordanStarHom.map_one_isStarProjection {Φ : A →ₗ[ℂ] B} (hΦ : IsJordanStarHom Φ) :
    IsStarProjection (Φ 1) :=
  hΦ.map_isStarProjection (.one A)

/-- Left multiplication by $\Phi(1)$ acts as the identity on the image of $\Phi$. -/
theorem IsJordanStarHom.map_one_mul {Φ : A →ₗ[ℂ] B} (hΦ : IsJordanStarHom Φ) (a : A) :
    Φ 1 * Φ a = Φ a := by
  have haba : Φ 1 * Φ a * Φ 1 = Φ a := by simpa using (hΦ.map_aba 1 a).symm
  calc Φ 1 * Φ a = Φ 1 * (Φ 1 * Φ a * Φ 1) := by rw [haba]
    _ = (Φ 1 * Φ 1) * Φ a * Φ 1 := by simp only [mul_assoc]
    _ = Φ 1 * Φ a * Φ 1 := by rw [hΦ.map_one_isStarProjection.isIdempotentElem.eq]
    _ = Φ a := haba

/-- Right multiplication by $\Phi(1)$ acts as the identity on the image of $\Phi$. -/
theorem IsJordanStarHom.mul_map_one {Φ : A →ₗ[ℂ] B} (hΦ : IsJordanStarHom Φ) (a : A) :
    Φ a * Φ 1 = Φ a := by
  have haba : Φ 1 * Φ a * Φ 1 = Φ a := by simpa using (hΦ.map_aba 1 a).symm
  calc Φ a * Φ 1 = (Φ 1 * Φ a * Φ 1) * Φ 1 := by rw [haba]
    _ = Φ 1 * Φ a * (Φ 1 * Φ 1) := by simp only [mul_assoc]
    _ = Φ 1 * Φ a * Φ 1 := by rw [hΦ.map_one_isStarProjection.isIdempotentElem.eq]
    _ = Φ a := haba

/-- A Jordan $*$-homomorphism on a commutative complex $*$-algebra into a $C^*$-ring is a
non-unital $*$-homomorphism. -/
theorem IsJordanStarHom.isNonUnitalStarHom_of_commute
    {C : Type*} [NormedRing C] [StarRing C] [Algebra ℂ C] [CStarRing C]
    {Φ : A →ₗ[ℂ] C} (hΦ : IsJordanStarHom Φ) (hcomm : ∀ a b : A, a * b = b * a) :
    IsNonUnitalStarHom Φ := by
  refine ⟨hΦ.1, fun a b ↦ ?_⟩
  have hsa (x y : A) (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) : Φ (x * y) = Φ x * Φ y := by
    let c : C := Φ x * Φ y - Φ y * Φ x
    have hc_star : star c = -c := by
      simp only [c, star_sub, star_mul, ← hΦ.1, hx.star_eq, hy.star_eq, neg_sub]
    have hxy_aba : Φ x * Φ y * Φ x = Φ (x * x * y) := by
      rw [← hΦ.map_aba x y, mul_assoc, hcomm y x, ← mul_assoc]
    have hx_yy_x : Φ x * (Φ y * Φ y) * Φ x = Φ (x * x * (y * y)) := by
      rw [← hΦ.map_mul_self y, ← hΦ.map_aba x (y * y), mul_assoc x (y * y) x, hcomm (y * y) x,
        ← mul_assoc]
    have hy_xx_y : Φ y * (Φ x * Φ x) * Φ y = Φ (x * x * (y * y)) := by
      rw [← hΦ.map_mul_self x, ← hΦ.map_aba y (x * x), mul_assoc y (x * x) y,
        hcomm y (x * x * y), mul_assoc (x * x) y y]
    have hanti : Φ (x * x * y) * Φ y + Φ y * Φ (x * x * y) =
        Φ (x * x * (y * y)) + Φ (x * x * (y * y)) := by
      rw [← hΦ.map_anticommutator (x * x * y) y, ← map_add]
      congr 1
      rw [mul_assoc (x * x) y y, ← mul_assoc y, hcomm y (x * x), mul_assoc (x * x) y y]
    have hc_sq : c * c = 0 := by
      have hexp : c * c =
          (Φ x * Φ y * Φ x * Φ y + Φ y * (Φ x * Φ y * Φ x)) -
            Φ x * (Φ y * Φ y) * Φ x - Φ y * (Φ x * Φ x) * Φ y := by
        simp only [c, sub_mul, mul_sub, mul_assoc]; abel
      rw [hexp, hxy_aba, hanti, hx_yy_x, hy_xx_y]; abel
    have hc0 : c = 0 := star_mul_self_eq_zero.mp (by rw [hc_star, neg_mul, hc_sq, neg_zero])
    have hΦcomm : Φ x * Φ y = Φ y * Φ x := sub_eq_zero.mp hc0
    have h2 : (2 : ℂ) • Φ (x * y) = (2 : ℂ) • (Φ x * Φ y) := by
      have hanti' := hΦ.map_anticommutator x y
      rw [hcomm y x, ← hΦcomm, map_add, ← two_smul ℂ, ← two_smul ℂ] at hanti'
      exact hanti'
    simpa [smul_smul] using congrArg ((2⁻¹ : ℂ) • ·) h2
  obtain ⟨a₁, a₂, ha₁, ha₂, rfl, -, -⟩ := cartesian_decomp a
  obtain ⟨b₁, b₂, hb₁, hb₂, rfl, -, -⟩ := cartesian_decomp b
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
    hsa a₁ b₁ ha₁ hb₁, hsa a₁ b₂ ha₁ hb₂, hsa a₂ b₁ ha₂ hb₁, hsa a₂ b₂ ha₂ hb₂]

end JordanAlgebraic

section JordanCStar

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Every Jordan $*$-homomorphism between $C^*$-algebras is positive. -/
theorem IsJordanStarHom.map_nonneg [PartialOrder A] [StarOrderedRing A]
    [PartialOrder B] [StarOrderedRing B]
    {Φ : A →ₗ[ℂ] B} (hΦ : IsJordanStarHom Φ) {a : A} (ha : 0 ≤ a) : 0 ≤ Φ a := by
  let s : A := CFC.sqrt a
  have hs_sa : IsSelfAdjoint s := (CFC.sqrt_nonneg a).isSelfAdjoint
  have hΦs_sa : star (Φ s) = Φ s := by rw [← hΦ.1 s, hs_sa.star_eq]
  rw [← CFC.sqrt_mul_sqrt_self a ha, hΦ.2 s hs_sa]
  simpa [hΦs_sa] using star_mul_self_nonneg (Φ s)

/-- Every Jordan $*$-homomorphism between $C^*$-algebras is contractive on self-adjoint elements. -/
theorem IsJordanStarHom.norm_map_le_of_isSelfAdjoint {Φ : A →ₗ[ℂ] B} (hΦ : IsJordanStarHom Φ)
    {a : A} (ha : IsSelfAdjoint a) : ‖Φ a‖ ≤ ‖a‖ := by
  have : IsStarNormal a := ha.isStarNormal
  let Φ' : StarAlgebra.elemental ℂ a →ₗ[ℂ] B := Φ.comp (StarAlgebra.elemental ℂ a).val.toLinearMap
  have hΦ' : IsJordanStarHom Φ' :=
    ⟨fun x ↦ hΦ.1 x.val, fun x hx ↦ hΦ.2 x.val
        (by simpa [IsSelfAdjoint] using congrArg Subtype.val hx)⟩
  have hhom : IsNonUnitalStarHom Φ' :=
    hΦ'.isNonUnitalStarHom_of_commute fun x y ↦ mul_comm x y
  exact NonUnitalStarAlgHom.norm_apply_le hhom.toNonUnitalStarAlgHom
    ⟨a, StarAlgebra.elemental.self_mem ℂ a⟩

/-- Every Jordan $*$-homomorphism between $C^*$-algebras satisfies $\|\Phi(a)\| \le 2 \|a\|$. -/
theorem IsJordanStarHom.norm_map_le_two_mul {Φ : A →ₗ[ℂ] B} (hΦ : IsJordanStarHom Φ) (a : A) :
    ‖Φ a‖ ≤ 2 * ‖a‖ := by
  obtain ⟨h₁, h₂, hh₁, hh₂, ha, hh₁_eq, hh₂_eq⟩ := cartesian_decomp a
  have hn1 : ‖h₁‖ ≤ ‖a‖ := by
    rw [hh₁_eq, norm_smul, (by norm_num : ‖(2⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹)]
    have hadd : ‖a + star a‖ ≤ ‖a‖ + ‖a‖ := (norm_add_le _ _).trans (by rw [norm_star])
    linarith
  have hn2 : ‖h₂‖ ≤ ‖a‖ := by
    rw [hh₂_eq, norm_smul, norm_mul, norm_neg, (by norm_num : ‖(2⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹),
      Complex.norm_I, mul_one]
    have hsub : ‖a - star a‖ ≤ ‖a‖ + ‖a‖ := (norm_sub_le _ _).trans (by rw [norm_star])
    linarith
  calc ‖Φ a‖ = ‖Φ h₁ + Complex.I • Φ h₂‖ := by rw [ha, map_add, map_smul]
    _ ≤ ‖Φ h₁‖ + ‖Complex.I • Φ h₂‖ := norm_add_le _ _
    _ = ‖Φ h₁‖ + ‖Φ h₂‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ ‖h₁‖ + ‖h₂‖ := add_le_add (hΦ.norm_map_le_of_isSelfAdjoint hh₁)
        (hΦ.norm_map_le_of_isSelfAdjoint hh₂)
    _ ≤ 2 * ‖a‖ := by linarith

/-- Every non-unital $*$-homomorphism between $C^*$-algebras is contractive. -/
theorem IsNonUnitalStarHom.norm_map_le {σ : A →ₗ[ℂ] B} (hσ : IsNonUnitalStarHom σ) (a : A) :
    ‖σ a‖ ≤ ‖a‖ :=
  NonUnitalStarAlgHom.norm_apply_le hσ.toNonUnitalStarAlgHom a

/-- Every non-unital $*$-anti-homomorphism between $C^*$-algebras is contractive. -/
theorem IsNonUnitalStarAntiHom.norm_map_le {σ : A →ₗ[ℂ] B} (hσ : IsNonUnitalStarAntiHom σ) (a : A) :
    ‖σ a‖ ≤ ‖a‖ := by
  have h := NonUnitalStarAlgHom.norm_apply_le hσ.toMulOppositeNonUnitalStarAlgHom a
  rwa [IsNonUnitalStarAntiHom.toMulOppositeNonUnitalStarAlgHom_apply, MulOpposite.norm_op] at h

/-- An injective non-unital $*$-homomorphism between $C^*$-algebras is isometric. -/
theorem IsNonUnitalStarHom.norm_map_eq {σ : A →ₗ[ℂ] B} (hσ : IsNonUnitalStarHom σ)
    (hinj : Function.Injective σ) (a : A) : ‖σ a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map hσ.toNonUnitalStarAlgHom hinj a

/-- An injective non-unital $*$-anti-homomorphism between $C^*$-algebras is isometric. -/
theorem IsNonUnitalStarAntiHom.norm_map_eq {σ : A →ₗ[ℂ] B} (hσ : IsNonUnitalStarAntiHom σ)
    (hinj : Function.Injective σ) (a : A) : ‖σ a‖ = ‖a‖ := by
  have hinj' : Function.Injective hσ.toMulOppositeNonUnitalStarAlgHom :=
    fun x y hxy ↦ hinj (MulOpposite.op_injective hxy)
  have h := NonUnitalStarAlgHom.norm_map hσ.toMulOppositeNonUnitalStarAlgHom hinj' a
  rwa [IsNonUnitalStarAntiHom.toMulOppositeNonUnitalStarAlgHom_apply, MulOpposite.norm_op] at h

end JordanCStar

/-! ### Section 3: Størmer–Jacobson–Rickart Central Splitting Theorem -/

section CentralSplitting

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- **Størmer–Jacobson–Rickart central splitting theorem (matrix-unit form):** if $A$ contains an
$n \times n$ matrix-unit system ($n \ge 2$) and $\Phi : A \to B$ is a Jordan $*$-homomorphism
between complex $*$-algebras, then $\Phi$ decomposes as $\Phi = \sigma_1 + \sigma_2$ where
$\sigma_1(a) = \Phi(a) E_1$ is a non-unital $*$-homomorphism, $\sigma_2(a) = \Phi(a) E_2$ is a
non-unital $*$-anti-homomorphism, and $E_1, E_2$ are orthogonal $*$-projections summing to $\Phi(1)$
lying in the $*$-subalgebra generated by $\{\Phi(p) \mid p \text{ projection}\}$ and commuting with
$\Phi(A)$. -/
theorem IsJordanStarHom.exists_central_splitting_of_matrixUnits
    {Φ : A →ₗ[ℂ] B} (hΦ : IsJordanStarHom Φ) {n : ℕ} (hn : 2 ≤ n)
    {e : Fin n → Fin n → A} (he : IsMatrixUnitSystem e) :
    ∃ (E₁ E₂ : B) (σ₁ σ₂ : A →ₗ[ℂ] B),
      IsStarProjection E₁ ∧ IsStarProjection E₂ ∧
      E₁ * E₂ = 0 ∧ E₂ * E₁ = 0 ∧ E₁ + E₂ = Φ 1 ∧
      E₁ ∈ StarAlgebra.adjoin ℂ (Φ '' {p : A | IsStarProjection p}) ∧
      E₂ ∈ StarAlgebra.adjoin ℂ (Φ '' {p : A | IsStarProjection p}) ∧
      (∀ a : A, E₁ * Φ a = Φ a * E₁) ∧
      (∀ a : A, E₂ * Φ a = Φ a * E₂) ∧
      IsNonUnitalStarHom σ₁ ∧ IsNonUnitalStarAntiHom σ₂ ∧
      (∀ a : A, σ₁ a = Φ a * E₁) ∧
      (∀ a : A, σ₂ a = Φ a * E₂) ∧
      (∀ a : A, Φ a = σ₁ a + σ₂ a) := by
  let f : Fin n → B := fun i ↦ Φ (e i i)
  let w : Fin n → Fin n → B := fun i j ↦ Φ (e i j)
  let u : Fin n → Fin n → B := fun i j ↦ f i * w i j * f j
  let v : Fin n → Fin n → B := fun i j ↦ f j * w i j * f i
  have hf_proj (i : Fin n) : IsStarProjection (f i) :=
    hΦ.map_isStarProjection (he.isStarProjection_diag i)
  have hf_sq (i : Fin n) : f i * f i = f i := (hf_proj i).isIdempotentElem.eq
  have hf_star (i : Fin n) : star (f i) = f i := (hf_proj i).isSelfAdjoint.star_eq
  have hw_star (i j : Fin n) : star (w i j) = w j i := by simp only [w, ← hΦ.1, he.1]
  have hf_orth {i j : Fin n} (hij : i ≠ j) : f i * f j = 0 := by
    have hanti : f i * f j + f j * f i = 0 := by
      rw [← hΦ.map_anticommutator (e i i) (e j j)]
      simp only [he.2.1, hij, Ne.symm hij, ↓reduceIte, add_zero, map_zero]
    have haba : f i * f j * f i = 0 := by
      rw [← hΦ.map_aba (e i i) (e j j)]; simp only [he.2.1, hij, ↓reduceIte, zero_mul, map_zero]
    calc f i * f j = f i * (f i * f j + f j * f i) := by
          rw [mul_add, ← mul_assoc, hf_sq, ← mul_assoc, haba, add_zero]
      _ = 0 := by rw [hanti, mul_zero]
  have hu_star (i j : Fin n) : star (u i j) = u j i := by
    simp only [u, star_mul, hf_star, hw_star, mul_assoc]
  have hv_star (i j : Fin n) : star (v i j) = v j i := by
    simp only [v, star_mul, hf_star, hw_star, mul_assoc]
  have hfu (i j : Fin n) : f i * u i j = u i j := by simp only [u, ← mul_assoc, hf_sq]
  have huf (i j : Fin n) : u i j * f j = u i j := by simp only [u, mul_assoc, hf_sq]
  have hfv (i j : Fin n) : f j * v i j = v i j := by simp only [v, ← mul_assoc, hf_sq]
  have hvf (i j : Fin n) : v i j * f i = v i j := by simp only [v, mul_assoc, hf_sq]
  have hmid0 {a b : B} {r s : Fin n} (hrs : r ≠ s) (ha : a * f r = a) (hb : f s * b = b) :
      a * b = 0 := by
    calc a * b = (a * f r) * (f s * b) := by rw [ha, hb]
      _ = a * (f r * f s) * b := by simp only [mul_assoc]
      _ = 0 := by rw [hf_orth hrs, mul_zero, zero_mul]
  have hw_eq {i j : Fin n} (hij : i ≠ j) : w i j = u i j + v i j := by
    have hji : j ≠ i := Ne.symm hij
    have hpeirce : (e i i + e j j) * e i j * (e i i + e j j) = e i j := by
      simp only [add_mul, mul_add, he.2.1, hji, ↓reduceIte, add_zero, zero_add]
    have hfiw : f i * w i j * f i = 0 := by
      rw [← hΦ.map_aba (e i i) (e i j)]; simp only [he.2.1, hji, ↓reduceIte, map_zero]
    have hfjw : f j * w i j * f j = 0 := by
      rw [← hΦ.map_aba (e j j) (e i j)]; simp only [he.2.1, hji, ↓reduceIte, zero_mul, map_zero]
    calc w i j = (f i + f j) * w i j * (f i + f j) := by
          rw [← map_add, ← hΦ.map_aba, hpeirce]
      _ = u i j + v i j := by
            simp only [add_mul, mul_add, hfiw, hfjw, zero_add, add_comm]; rfl
  have huv_zero {i j : Fin n} (hij : i ≠ j) : u i j * v i j = 0 ∧ v i j * u i j = 0 := by
    have hsq : w i j * w i j = 0 := by
      rw [← hΦ.map_mul_self (e i j)]; simp only [he.2.1, Ne.symm hij, ↓reduceIte, map_zero]
    have hsum : u i j * v i j + v i j * u i j = 0 := by
      rw [hw_eq hij] at hsq
      simp only [add_mul, mul_add, hmid0 (Ne.symm hij) (huf i j) (hfu i j),
        hmid0 hij (hvf i j) (hfv i j), zero_add, add_zero] at hsq
      rwa [add_comm] at hsq
    have h1 : u i j * v i j = 0 := by
      calc u i j * v i j = f i * (u i j * v i j + v i j * u i j) := by
            rw [mul_add, ← mul_assoc (f i) (u i j), hfu, ← mul_assoc (f i) (v i j),
              hmid0 hij (hf_sq i) (hfv i j), zero_mul, add_zero]
        _ = 0 := by rw [hsum, mul_zero]
    exact ⟨h1, by rwa [h1, zero_add] at hsum⟩
  have huv_sum {i j : Fin n} (hij : i ≠ j) : u i j * u j i + v j i * v i j = f i := by
    have hanti : w i j * w j i + w j i * w i j = f i + f j := by
      rw [← hΦ.map_anticommutator (e i j) (e j i), map_add]; simp only [he.2.1, ↓reduceIte]; rfl
    rw [hw_eq hij, hw_eq (Ne.symm hij)] at hanti
    simp only [add_mul, mul_add, hmid0 (Ne.symm hij) (huf i j) (hfv j i),
      hmid0 hij (hvf i j) (hfu j i), hmid0 hij (huf j i) (hfv i j),
      hmid0 (Ne.symm hij) (hvf j i) (hfu i j), add_zero, zero_add] at hanti
    have hmul := congrArg (f i * ·) hanti
    simp only [mul_add, ← mul_assoc (f i) (u i j), hfu, ← mul_assoc (f i) (v i j),
      ← mul_assoc (f i) (u j i), hmid0 hij (hf_sq i) (hfv i j), hmid0 hij (hf_sq i) (hfu j i),
      zero_mul, ← mul_assoc (f i) (v j i), hfv, hf_sq, hf_orth hij, add_zero, zero_add] at hmul
    exact hmul
  have hu_pi {i j : Fin n} (hij : i ≠ j) : u i j * u j i * u i j = u i j := by
    calc u i j * u j i * u i j = (u i j * u j i + v j i * v i j) * u i j := by
          rw [add_mul, mul_assoc (v j i), (huv_zero hij).2, mul_zero, add_zero]
      _ = u i j := by rw [huv_sum hij, hfu]
  have hv_pi {i j : Fin n} (hij : i ≠ j) : v i j * v j i * v i j = v i j := by
    calc v i j * v j i * v i j = v i j * (u i j * u j i + v j i * v i j) := by
          rw [mul_add, ← mul_assoc (v i j) (u i j), (huv_zero hij).2, zero_mul, zero_add,
            mul_assoc]
      _ = v i j := by rw [huv_sum hij, hvf]
  have hu_triple {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      u i j * u j k = u i k ∧ v j k * v i j = v i k := by
    have hanti : w i j * w j k + w j k * w i j = w i k := by
      rw [← hΦ.map_anticommutator (e i j) (e j k)]
      simp only [he.2.1, Ne.symm hik, ↓reduceIte, add_zero]; rfl
    rw [hw_eq hij, hw_eq hjk, hw_eq hik] at hanti
    simp only [add_mul, mul_add, hmid0 hjk (huf i j) (hfv j k), hmid0 hij (hvf i j) (hfu j k),
      hmid0 hik (hvf i j) (hfv j k), hmid0 (Ne.symm hik) (huf j k) (hfu i j),
      hmid0 (Ne.symm hjk) (huf j k) (hfv i j), hmid0 (Ne.symm hij) (hvf j k) (hfu i j),
      add_zero, zero_add] at hanti
    have hL := congrArg (f i * ·) hanti
    have hR := congrArg (f k * ·) hanti
    simp only [mul_add, ← mul_assoc (f i) (u i j), hfu, ← mul_assoc (f i) (v j k),
      hmid0 hik (hf_sq i) (hfv j k), zero_mul, hmid0 hik (hf_sq i) (hfv i k), add_zero] at hL
    simp only [mul_add, ← mul_assoc (f k) (u i j), hmid0 (Ne.symm hik) (hf_sq k) (hfu i j),
      zero_mul, hmid0 (Ne.symm hik) (hf_sq k) (hfu i k), ← mul_assoc (f k) (v j k), hfv,
      zero_add] at hR
    exact ⟨hL, hR⟩
  have huv_triple_zero {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      u i j * v k j = 0 := by
    have hanti : w i j * w k j + w k j * w i j = 0 := by
      rw [← hΦ.map_anticommutator (e i j) (e k j)]
      simp only [he.2.1, hjk, Ne.symm hij, ↓reduceIte, add_zero, map_zero]
    rw [hw_eq hij, hw_eq (Ne.symm hjk)] at hanti
    simp only [add_mul, mul_add, hmid0 hjk (huf i j) (hfu k j), hmid0 hik (hvf i j) (hfu k j),
      hmid0 hij (hvf i j) (hfv k j), hmid0 (Ne.symm hij) (huf k j) (hfu i j),
      hmid0 (Ne.symm hik) (hvf k j) (hfu i j), hmid0 (Ne.symm hjk) (hvf k j) (hfv i j),
      add_zero, zero_add] at hanti
    have hL := congrArg (f i * ·) hanti
    simp only [mul_add, ← mul_assoc (f i) (u i j), hfu, ← mul_assoc (f i) (u k j),
      hmid0 hik (hf_sq i) (hfu k j), zero_mul, add_zero, mul_zero] at hL
    exact hL
  have hp1_indep {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) : u i j * u j i = u i k * u k i := by
    rcases eq_or_ne j k with rfl | hjk
    · rfl
    · calc u i j * u j i = u i j * (u j k * u k j + v k j * v j k) * u j i := by
            rw [huv_sum hjk, huf i j]
        _ = (u i j * u j k) * (u k j * u j i) + (u i j * v k j) * v j k * u j i := by
            simp only [mul_add, add_mul, mul_assoc]
        _ = u i k * u k i := by
            rw [(hu_triple hij hjk hik).1, (hu_triple (Ne.symm hjk) (Ne.symm hij) (Ne.symm hik)).1,
              huv_triple_zero hij hjk hik, zero_mul, zero_mul, add_zero]
  have hp2_indep {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) : v j i * v i j = v k i * v i k := by
    have h1 := huv_sum hij; rw [hp1_indep hij hik] at h1
    exact add_left_cancel (h1.trans (huv_sum hik).symm)
  let z0 : Fin n := ⟨0, by omega⟩; let z1 : Fin n := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := by simp [z0, z1]
  let other : Fin n → Fin n := fun i ↦ if i = z0 then z1 else z0
  have hother (i : Fin n) : i ≠ other i := by
    dsimp only [other]; split_ifs with h <;> [exact h ▸ hz01; exact h]
  let p1 : Fin n → B := fun i ↦ u i (other i) * u (other i) i
  let p2 : Fin n → B := fun i ↦ v (other i) i * v i (other i)
  have hp1_eq {i j : Fin n} (hij : i ≠ j) : p1 i = u i j * u j i := hp1_indep (hother i) hij
  have hp2_eq {i j : Fin n} (hij : i ≠ j) : p2 i = v j i * v i j := hp2_indep (hother i) hij
  have hp_sum (i : Fin n) : p1 i + p2 i = f i := huv_sum (hother i)
  have hp1_proj (i : Fin n) : IsStarProjection (p1 i) :=
    ⟨by change (u i (other i) * u (other i) i) * _ = _
        rw [← mul_assoc (u i (other i) * _), hu_pi (hother i)],
      by change star (u i (other i) * u (other i) i) = _; rw [star_mul, hu_star, hu_star]⟩
  have hp2_proj (i : Fin n) : IsStarProjection (p2 i) :=
    ⟨by change (v (other i) i * v i (other i)) * _ = _
        rw [mul_assoc (v (other i) i), ← mul_assoc (v i (other i)), hv_pi (hother i)],
      by change star (v (other i) i * v i (other i)) = _; rw [star_mul, hv_star, hv_star]⟩
  have hp1_f (i : Fin n) : f i * p1 i = p1 i ∧ p1 i * f i = p1 i :=
    ⟨by change f i * (u i (other i) * u (other i) i) = _; rw [← mul_assoc, hfu],
     by change (u i (other i) * u (other i) i) * f i = _; rw [mul_assoc, huf]⟩
  have hp2_f (i : Fin n) : f i * p2 i = p2 i ∧ p2 i * f i = p2 i :=
    ⟨by change f i * (v (other i) i * v i (other i)) = _; rw [← mul_assoc, hfv],
     by change (v (other i) i * v i (other i)) * f i = _; rw [mul_assoc, hvf]⟩
  have hp12_orth (i j : Fin n) : p1 i * p2 j = 0 ∧ p2 i * p1 j = 0 := by
    rcases eq_or_ne i j with rfl | hij
    · exact ⟨by change u i _ * u _ i * (v _ i * v i _) = 0
                rw [mul_assoc (u i _), ← mul_assoc (u _ i), (huv_zero (Ne.symm (hother i))).1,
                  zero_mul, mul_zero],
             by change v _ i * v i _ * (u i _ * u _ i) = 0
                rw [mul_assoc (v _ i), ← mul_assoc (v i _), (huv_zero (hother i)).2,
                  zero_mul, mul_zero]⟩
    · exact ⟨hmid0 hij (hp1_f i).2 (hp2_f j).1, hmid0 hij (hp2_f i).2 (hp1_f j).1⟩
  have hsum_proj {q : Fin n → B} (hq : ∀ i, IsStarProjection (q i))
      (hqf : ∀ i, f i * q i = q i ∧ q i * f i = q i) : IsStarProjection (∑ i, q i) :=
    ⟨by change (∑ i, q i) * (∑ j, q j) = ∑ i, q i; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji ↦
            hmid0 (Ne.symm hji) (hqf i).2 (hqf j).1) (by simp), (hq i).isIdempotentElem.eq],
     by change star (∑ i, q i) = ∑ i, q i; rw [star_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (hq i).isSelfAdjoint.star_eq⟩
  have hsum_f {q : Fin n → B} (hqf : ∀ i, f i * q i = q i ∧ q i * f i = q i) (i : Fin n) :
      (∑ j, q j) * f i = q i ∧ f i * (∑ j, q j) = q i :=
    ⟨by rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ hji ↦
          hmid0 hji (hqf j).2 (hf_sq i)) (by simp), (hqf i).2],
     by rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji ↦
          hmid0 (Ne.symm hji) (hf_sq i) (hqf j).1) (by simp), (hqf i).1]⟩
  let E₁ : B := ∑ i, p1 i; let E₂ : B := ∑ i, p2 i
  have hE1_proj : IsStarProjection E₁ := hsum_proj hp1_proj hp1_f
  have hE2_proj : IsStarProjection E₂ := hsum_proj hp2_proj hp2_f
  have hE12 : E₁ * E₂ = 0 := by
    simp only [E₁, E₂, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ (hp12_orth j i).1
  have hE21 : E₂ * E₁ = 0 := by
    simp only [E₁, E₂, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ (hp12_orth j i).2
  have hE_sum : E₁ + E₂ = Φ 1 := by
    simp only [E₁, E₂, ← Finset.sum_add_distrib, hp_sum, f, ← map_sum, he.2.2]
  have hw_mem (i j : Fin n) :
      w i j ∈ StarAlgebra.adjoin ℂ (Φ '' {p : A | IsStarProjection p}) :=
    Submodule.span_induction (p := fun x _ ↦
        Φ x ∈ StarAlgebra.adjoin ℂ (Φ '' {p : A | IsStarProjection p}))
      (fun p hp ↦ StarAlgebra.subset_adjoin ℂ _ ⟨p, hp, rfl⟩) (by simp [zero_mem])
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact SMulMemClass.smul_mem c hx)
      (he.mem_span_starProjection i j)
  have hE1_mem : E₁ ∈ StarAlgebra.adjoin ℂ (Φ '' {p : A | IsStarProjection p}) :=
    sum_mem fun i _ ↦ mul_mem (mul_mem (mul_mem (hw_mem i i) (hw_mem i (other i)))
      (hw_mem (other i) (other i)))
      (mul_mem (mul_mem (hw_mem (other i) (other i)) (hw_mem (other i) i)) (hw_mem i i))
  have hE2_mem : E₂ ∈ StarAlgebra.adjoin ℂ (Φ '' {p : A | IsStarProjection p}) :=
    sum_mem fun i _ ↦ mul_mem (mul_mem (mul_mem (hw_mem i i) (hw_mem (other i) i))
      (hw_mem (other i) (other i)))
      (mul_mem (mul_mem (hw_mem (other i) (other i)) (hw_mem i (other i))) (hw_mem i i))
  have hE1_f (i : Fin n) : E₁ * f i = p1 i ∧ f i * E₁ = p1 i := hsum_f hp1_f i
  have hE2_f (i : Fin n) : E₂ * f i = p2 i ∧ f i * E₂ = p2 i := hsum_f hp2_f i
  have hp1_u {i j : Fin n} (hij : i ≠ j) : p1 i * u i j = u i j ∧ u i j * p1 j = u i j :=
    ⟨by rw [hp1_eq hij, hu_pi hij], by rw [hp1_eq (Ne.symm hij), ← mul_assoc, hu_pi hij]⟩
  have hp2_v {i j : Fin n} (hij : i ≠ j) : p2 j * v i j = v i j ∧ v i j * p2 i = v i j :=
    ⟨by rw [hp2_eq (Ne.symm hij), hv_pi hij], by rw [hp2_eq hij, ← mul_assoc, hv_pi hij]⟩
  have hE1_u {i j : Fin n} (hij : i ≠ j) : E₁ * u i j = u i j ∧ u i j * E₁ = u i j :=
    ⟨by conv_lhs => rw [← hfu i j]; rw [← mul_assoc, (hE1_f i).1, (hp1_u hij).1],
     by conv_lhs => rw [← huf i j]; rw [mul_assoc, (hE1_f j).2, (hp1_u hij).2]⟩
  have hE2_v {i j : Fin n} (hij : i ≠ j) : E₂ * v i j = v i j ∧ v i j * E₂ = v i j :=
    ⟨by conv_lhs => rw [← hfv i j]; rw [← mul_assoc, (hE2_f j).1, (hp2_v hij).1],
     by conv_lhs => rw [← hvf i j]; rw [mul_assoc, (hE2_f i).2, (hp2_v hij).2]⟩
  have hE1_v {i j : Fin n} (hij : i ≠ j) : E₁ * v i j = 0 ∧ v i j * E₁ = 0 :=
    ⟨by rw [← (hE2_v hij).1, ← mul_assoc, hE12, zero_mul],
     by rw [← (hE2_v hij).2, mul_assoc, hE21, mul_zero]⟩
  have hE2_u {i j : Fin n} (hij : i ≠ j) : E₂ * u i j = 0 ∧ u i j * E₂ = 0 :=
    ⟨by rw [← (hE1_u hij).1, ← mul_assoc, hE21, zero_mul],
     by rw [← (hE1_u hij).2, mul_assoc, hE12, mul_zero]⟩
  have hdiag_f {r : Fin n} {x : A} (hx : e r r * x * e r r = x) :
      f r * Φ x = Φ x ∧ Φ x * f r = Φ x := by
    have haba : f r * Φ x * f r = Φ x := by rw [← hΦ.map_aba (e r r) x, hx]
    exact ⟨by rw [← haba, ← mul_assoc, ← mul_assoc, hf_sq], by rw [← haba, mul_assoc, hf_sq]⟩
  have hdiag_mul_e {r t : Fin n} (hrt : r ≠ t) {x : A} (hx : e r r * x * e r r = x) :
      Φ (x * e r t) = Φ x * u r t + v r t * Φ x := by
    have hertx : e r t * x = 0 := by
      rw [← hx, ← mul_assoc, ← mul_assoc, he.2.1]; simp [Ne.symm hrt]
    have hanti : Φ (x * e r t) = Φ x * w r t + w r t * Φ x := by
      rw [← hΦ.map_anticommutator x (e r t), hertx, add_zero]
    rw [hanti, hw_eq hrt, mul_add, add_mul, hmid0 hrt (hdiag_f hx).2 (hfv r t),
      hmid0 (Ne.symm hrt) (huf r t) (hdiag_f hx).1, add_zero, zero_add]
  have hdiag_comm {r : Fin n} {x : A} (hx : e r r * x * e r r = x) :
      p2 r * Φ x * p1 r = 0 ∧ p1 r * Φ x * p2 r = 0 := by
    have hcore (y : A) (hy : e r r * y * e r r = y) : p2 r * Φ y * p1 r = 0 := by
      let t := other r; have hrt : r ≠ t := hother r
      have hsq_zero (z : A) (hz : e r r * z * e r r = z) : v r t * (Φ z * Φ z) * u r t = 0 := by
        have hzz : (z * e r t) * (z * e r t) = 0 := by
          rw [mul_assoc z (e r t), ← mul_assoc (e r t) z,
            show e r t * z = 0 by rw [← hz, ← mul_assoc, ← mul_assoc, he.2.1]; simp [Ne.symm hrt],
            zero_mul, mul_zero]
        have h0 : Φ (z * e r t) * Φ (z * e r t) = 0 := by rw [← hΦ.map_mul_self, hzz, map_zero]
        rw [hdiag_mul_e hrt hz] at h0
        have h1 : (Φ z * u r t) * (Φ z * u r t) = 0 := by
          rw [mul_assoc (Φ z), ← mul_assoc (u r t), hmid0 (Ne.symm hrt) (huf r t) (hdiag_f hz).1,
            zero_mul, mul_zero]
        have h2 : (v r t * Φ z) * (v r t * Φ z) = 0 := by
          rw [mul_assoc (v r t), ← mul_assoc (Φ z), hmid0 hrt (hdiag_f hz).2 (hfv r t),
            zero_mul, mul_zero]
        have h3 : (Φ z * u r t) * (v r t * Φ z) = 0 := by
          rw [mul_assoc (Φ z), ← mul_assoc (u r t), (huv_zero hrt).1, zero_mul, mul_zero]
        simp only [add_mul, mul_add, h1, h2, h3, zero_add, add_zero] at h0
        simpa only [mul_assoc] using h0
      have hye : e r r * (y + e r r) * e r r = y + e r r := by
        simp only [mul_add, add_mul, hy, he.2.1, ↓reduceIte]
      have hsum0 := hsq_zero (y + e r r) hye; rw [map_add] at hsum0
      have hlin : (2 : ℂ) • (v r t * Φ y * u r t) = 0 := by
        rw [two_smul]
        have hvf_u : v r t * (f r * f r) * u r t = 0 := by rw [hf_sq, hvf r t, (huv_zero hrt).2]
        calc v r t * Φ y * u r t + v r t * Φ y * u r t
          _ = v r t * (Φ y * Φ y) * u r t + v r t * (f r * Φ y) * u r t +
                (v r t * (Φ y * f r) * u r t + v r t * (f r * f r) * u r t) := by
              rw [hsq_zero y hy, zero_add, (hdiag_f hy).2, (hdiag_f hy).1, hvf_u, add_zero]
          _ = v r t * ((Φ y + f r) * (Φ y + f r)) * u r t := by simp only [add_mul, mul_add]
          _ = 0 := hsum0
      have hvu0 : v r t * Φ y * u r t = 0 := by
        simpa [smul_smul] using congrArg ((2⁻¹ : ℂ) • ·) hlin
      calc p2 r * Φ y * p1 r = v t r * (v r t * Φ y * u r t) * u t r := by
            change (v t r * v r t) * Φ y * (u r t * u t r) = _; simp only [mul_assoc]
        _ = 0 := by rw [hvu0, mul_zero, zero_mul]
    refine ⟨hcore x hx, ?_⟩
    have hx_star : e r r * star x * e r r = star x := by
      simpa only [star_mul, he.1, mul_assoc] using congrArg star hx
    simpa only [star_mul, star_zero, ← hΦ.1, star_star, (hp1_proj r).isSelfAdjoint.star_eq,
      (hp2_proj r).isSelfAdjoint.star_eq, mul_assoc] using congrArg star (hcore (star x) hx_star)
  have hE_comm_diag {r : Fin n} {x : A} (hx : e r r * x * e r r = x) :
      E₁ * Φ x = Φ x * E₁ ∧ E₂ * Φ x = Φ x * E₂ := by
    have hside {E p q : B} (hEf : E * f r = p ∧ f r * E = p) (hpq : p + q = f r)
        (hpq0 : p * Φ x * q = 0) (hqp0 : q * Φ x * p = 0) : E * Φ x = Φ x * E := by
      have hL : E * Φ x = p * Φ x * p := by
        calc E * Φ x = E * (f r * Φ x) := by rw [(hdiag_f hx).1]
          _ = p * (Φ x * f r) := by rw [← mul_assoc, hEf.1, (hdiag_f hx).2]
          _ = p * Φ x * p := by rw [← hpq, ← mul_assoc, mul_add, hpq0, add_zero]
      have hR : Φ x * E = p * Φ x * p := by
        calc Φ x * E = (Φ x * f r) * E := by rw [(hdiag_f hx).2]
          _ = (f r * Φ x) * p := by rw [mul_assoc, hEf.2, (hdiag_f hx).1]
          _ = p * Φ x * p := by rw [← hpq, add_mul, add_mul, hqp0, add_zero]
      exact hL.trans hR.symm
    exact ⟨hside (hE1_f r) (hp_sum r) (hdiag_comm hx).2 (hdiag_comm hx).1,
      hside (hE2_f r) (by rw [add_comm, hp_sum]) (hdiag_comm hx).1 (hdiag_comm hx).2⟩
  have hE_comm (a : A) : E₁ * Φ a = Φ a * E₁ ∧ E₂ * Φ a = Φ a * E₂ := by
    have ha_decomp : a = ∑ r : Fin n, ∑ s : Fin n, e r r * a * e s s := by
      calc a = (∑ r : Fin n, e r r) * a * (∑ s : Fin n, e s s) := by rw [he.2.2]; simp
        _ = ∑ r : Fin n, ∑ s : Fin n, e r r * a * e s s := by
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
    rw [ha_decomp]; simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
    have hblock (r s : Fin n) :
        E₁ * Φ (e r r * a * e s s) = Φ (e r r * a * e s s) * E₁ ∧
          E₂ * Φ (e r r * a * e s s) = Φ (e r r * a * e s s) * E₂ := by
      rcases eq_or_ne r s with rfl | hrs
      · exact hE_comm_diag (by
          rw [← mul_assoc (e r r), ← mul_assoc (e r r), he.2.1]; simp [mul_assoc, he.2.1])
      · let d : A := e r r * a * e s r
        have hd : e r r * d * e r r = d := by
          dsimp only [d]
          rw [← mul_assoc (e r r), ← mul_assoc (e r r), he.2.1]; simp [mul_assoc, he.2.1]
        have hblock_eq : e r r * a * e s s = d * e r s := by
          simp only [d, mul_assoc, he.2.1, ↓reduceIte]
        rw [hblock_eq, hdiag_mul_e hrs hd]
        have hcd := hE_comm_diag hd
        have hstep {E : B} (hEd : E * Φ d = Φ d * E) (hEu : E * u r s = u r s * E)
            (hEv : E * v r s = v r s * E) :
            E * (Φ d * u r s + v r s * Φ d) = (Φ d * u r s + v r s * Φ d) * E := by
          calc E * (Φ d * u r s + v r s * Φ d)
            _ = Φ d * (E * u r s) + (E * v r s) * Φ d := by
                rw [mul_add, ← mul_assoc E (Φ d), hEd, mul_assoc (Φ d), ← mul_assoc E (v r s)]
            _ = Φ d * (u r s * E) + v r s * (E * Φ d) := by rw [hEu, hEv, mul_assoc (v r s)]
            _ = (Φ d * u r s + v r s * Φ d) * E := by
                rw [hEd, add_mul, ← mul_assoc (Φ d), ← mul_assoc (v r s)]
        exact ⟨hstep hcd.1 ((hE1_u hrs).1.trans (hE1_u hrs).2.symm)
            ((hE1_v hrs).1.trans (hE1_v hrs).2.symm),
          hstep hcd.2 ((hE2_u hrs).1.trans (hE2_u hrs).2.symm)
            ((hE2_v hrs).1.trans (hE2_v hrs).2.symm)⟩
    exact ⟨Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ (hblock r s).1,
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ (hblock r s).2⟩
  let σ₁ : A →ₗ[ℂ] B :=
    { toFun := fun a ↦ Φ a * E₁, map_add' := fun a b ↦ by simp [map_add, add_mul],
      map_smul' := fun c a ↦ by simp [map_smul] }
  let σ₂ : A →ₗ[ℂ] B :=
    { toFun := fun a ↦ Φ a * E₂, map_add' := fun a b ↦ by simp [map_add, add_mul],
      map_smul' := fun c a ↦ by simp [map_smul] }
  have hmul_jordan {E : B} {σ : A →ₗ[ℂ] B} (hE : IsStarProjection E)
      (hc : ∀ a : A, E * Φ a = Φ a * E) (hσ : ∀ a : A, σ a = Φ a * E) : IsJordanStarHom σ :=
    ⟨fun a ↦ by rw [hσ, hσ, star_mul, hE.isSelfAdjoint.star_eq, ← hΦ.1, hc (star a)],
     fun a ha ↦ by
       rw [hσ, hσ, hΦ.2 a ha]
       calc Φ a * Φ a * E = Φ a * Φ a * (E * E) := by rw [hE.isIdempotentElem.eq]
         _ = Φ a * (Φ a * E) * E := by simp only [mul_assoc]
         _ = Φ a * (E * Φ a) * E := by rw [hc a]
         _ = Φ a * E * (Φ a * E) := by simp only [mul_assoc]⟩
  have hσ₁_jordan : IsJordanStarHom σ₁ := hmul_jordan hE1_proj (fun a ↦ (hE_comm a).1) fun _ ↦ rfl
  have hσ₂_jordan : IsJordanStarHom σ₂ := hmul_jordan hE2_proj (fun a ↦ (hE_comm a).2) fun _ ↦ rfl
  let U : Fin n → Fin n → B := fun r s ↦ σ₁ (e r s)
  let V : Fin n → Fin n → B := fun r s ↦ σ₂ (e r s)
  have hU_diag (r : Fin n) : U r r = p1 r := (hE1_f r).2
  have hV_diag (r : Fin n) : V r r = p2 r := (hE2_f r).2
  have hU_off {r s : Fin n} (hrs : r ≠ s) : U r s = u r s := by
    change w r s * E₁ = u r s; rw [hw_eq hrs, add_mul, (hE1_u hrs).2, (hE1_v hrs).2, add_zero]
  have hV_off {r s : Fin n} (hrs : r ≠ s) : V r s = v r s := by
    change w r s * E₂ = v r s; rw [hw_eq hrs, add_mul, (hE2_u hrs).2, (hE2_v hrs).2, zero_add]
  have hU_mul (r s t k : Fin n) : U r s * U t k = if s = t then U r k else 0 := by
    have hU_f (a b : Fin n) : f a * U a b = U a b ∧ U a b * f b = U a b := by
      rcases eq_or_ne a b with rfl | hab
      · rw [hU_diag]; exact hp1_f a
      · rw [hU_off hab]; exact ⟨hfu a b, huf a b⟩
    rcases eq_or_ne s t with rfl | hst
    · simp only [↓reduceIte]
      rcases eq_or_ne r s with rfl | hrs
      · rcases eq_or_ne r k with rfl | hrk
        · rw [hU_diag, (hp1_proj r).isIdempotentElem.eq]
        · rw [hU_diag, hU_off hrk, (hp1_u hrk).1]
      · rcases eq_or_ne s k with rfl | hsk
        · rw [hU_off hrs, hU_diag, (hp1_u hrs).2]
        · rcases eq_or_ne r k with rfl | hrk
          · rw [hU_off hrs, hU_off hsk, hU_diag, hp1_eq hrs]
          · rw [hU_off hrs, hU_off hsk, hU_off hrk, (hu_triple hrs hsk hrk).1]
    · simp only [hst, ↓reduceIte]; exact hmid0 hst (hU_f r s).2 (hU_f t k).1
  have hV_mul (r s t k : Fin n) : V t k * V r s = if s = t then V r k else 0 := by
    have hV_f (a b : Fin n) : f b * V a b = V a b ∧ V a b * f a = V a b := by
      rcases eq_or_ne a b with rfl | hab
      · rw [hV_diag]; exact hp2_f a
      · rw [hV_off hab]; exact ⟨hfv a b, hvf a b⟩
    rcases eq_or_ne s t with rfl | hst
    · simp only [↓reduceIte]
      rcases eq_or_ne r s with rfl | hrs
      · rcases eq_or_ne r k with rfl | hrk
        · rw [hV_diag, (hp2_proj r).isIdempotentElem.eq]
        · rw [hV_diag, hV_off hrk, (hp2_v hrk).2]
      · rcases eq_or_ne s k with rfl | hsk
        · rw [hV_off hrs, hV_diag, (hp2_v hrs).1]
        · rcases eq_or_ne r k with rfl | hrk
          · rw [hV_off hrs, hV_off hsk, hV_diag, hp2_eq hrs]
          · rw [hV_off hrs, hV_off hsk, hV_off hrk, (hu_triple hrs hsk hrk).2]
    · simp only [hst, ↓reduceIte]; exact hmid0 (Ne.symm hst) (hV_f t k).2 (hV_f r s).1
  have hσ_p {E p : B} {σ : A →ₗ[ℂ] B} (hE : IsStarProjection E) (hc : ∀ a, E * Φ a = Φ a * E)
      (hσ : ∀ a, σ a = Φ a * E) (hEf : E * f z0 = p ∧ f z0 * E = p)
      {x : A} (hx : e z0 z0 * x * e z0 z0 = x) : p * σ x = σ x ∧ σ x * p = σ x :=
    ⟨by rw [hσ, ← hEf.1, mul_assoc E, ← mul_assoc (f z0), (hdiag_f hx).1, ← mul_assoc, hc,
          mul_assoc, hE.isIdempotentElem.eq],
     by rw [hσ, ← hc, mul_assoc E, ← hEf.2, ← mul_assoc (Φ x), (hdiag_f hx).2, ← mul_assoc, hc,
          mul_assoc, hE.isIdempotentElem.eq]⟩
  have hσ₁_p1 {x : A} (hx : e z0 z0 * x * e z0 z0 = x) :
      p1 z0 * σ₁ x = σ₁ x ∧ σ₁ x * p1 z0 = σ₁ x :=
    hσ_p hE1_proj (fun a ↦ (hE_comm a).1) (fun _ ↦ rfl) (hE1_f z0) hx
  have hσ₂_p2 {x : A} (hx : e z0 z0 * x * e z0 z0 = x) :
      p2 z0 * σ₂ x = σ₂ x ∧ σ₂ x * p2 z0 = σ₂ x :=
    hσ_p hE2_proj (fun a ↦ (hE_comm a).2) (fun _ ↦ rfl) (hE2_f z0) hx
  have hσ₁_diag_mul_e {r t : Fin n} (hrt : r ≠ t) {a : A} (ha : e r r * a * e r r = a) :
      σ₁ (a * e r t) = σ₁ a * U r t := by
    change Φ (a * e r t) * E₁ = (Φ a * E₁) * U r t
    calc Φ (a * e r t) * E₁ = Φ a * (u r t * E₁) + v r t * (Φ a * E₁) := by
          rw [hdiag_mul_e hrt ha]; simp only [add_mul, mul_assoc]
      _ = Φ a * u r t + (v r t * E₁) * Φ a := by
          rw [(hE1_u hrt).2, ← (hE_comm a).1, ← mul_assoc (v r t) E₁]
      _ = (Φ a * E₁) * U r t := by
          rw [(hE1_v hrt).2, zero_mul, add_zero, hU_off hrt, mul_assoc (Φ a), (hE1_u hrt).1]
  have hσ₂_diag_mul_e {r t : Fin n} (hrt : r ≠ t) {a : A} (ha : e r r * a * e r r = a) :
      σ₂ (a * e r t) = V r t * σ₂ a := by
    change Φ (a * e r t) * E₂ = V r t * (Φ a * E₂)
    rw [hdiag_mul_e hrt ha, add_mul, mul_assoc (Φ a), (hE2_u hrt).2, mul_zero, zero_add,
      hV_off hrt, mul_assoc]
  have hcorner_ab {a b : A} (ha : e z0 z0 * a * e z0 z0 = a) (hb : e z0 z0 * b * e z0 z0 = b) :
      e z0 z0 * (a * b) * e z0 z0 = a * b ∧ b * e z0 z1 * a = 0 :=
    ⟨by rw [← mul_assoc, show e z0 z0 * a = a by rw [← ha, ← mul_assoc, ← mul_assoc, he.2.1]; simp,
          mul_assoc, show b * e z0 z0 = b by rw [← hb, mul_assoc, he.2.1]; simp],
     by rw [mul_assoc b,
          show e z0 z1 * a = 0 by rw [← ha, ← mul_assoc, ← mul_assoc, he.2.1]; simp [Ne.symm hz01],
          mul_zero]⟩
  have hσ₁_corner_mul {a b : A} (ha : e z0 z0 * a * e z0 z0 = a) (hb : e z0 z0 * b * e z0 z0 = b) :
      σ₁ (a * b) = σ₁ a * σ₁ b := by
    obtain ⟨hab, hbz⟩ := hcorner_ab ha hb
    have hstep2 : σ₁ (a * b * e z0 z1) = σ₁ a * σ₁ b * U z0 z1 := by
      have hanti := hσ₁_jordan.map_anticommutator a (b * e z0 z1)
      rw [hbz, add_zero, hσ₁_diag_mul_e hz01 hb] at hanti
      have hzero : U z0 z1 * σ₁ a = 0 := by
        rw [← (hσ₁_p1 ha).1, ← mul_assoc, ← hU_diag z0, hU_mul]; simp [Ne.symm hz01]
      rwa [mul_assoc (σ₁ b), hzero, mul_zero, add_zero, ← mul_assoc a b, ← mul_assoc] at hanti
    have hmul := congrArg (· * U z1 z0) ((hσ₁_diag_mul_e hz01 hab).symm.trans hstep2)
    rw [mul_assoc, mul_assoc, hU_mul z0 z1 z1 z0] at hmul; simp only [↓reduceIte, hU_diag] at hmul
    rwa [(hσ₁_p1 hab).2, mul_assoc, (hσ₁_p1 hb).2] at hmul
  have hσ₂_corner_mul {a b : A} (ha : e z0 z0 * a * e z0 z0 = a) (hb : e z0 z0 * b * e z0 z0 = b) :
      σ₂ (a * b) = σ₂ b * σ₂ a := by
    obtain ⟨hab, hbz⟩ := hcorner_ab ha hb
    have hstep2 : σ₂ (a * b * e z0 z1) = V z0 z1 * (σ₂ b * σ₂ a) := by
      have hanti := hσ₂_jordan.map_anticommutator a (b * e z0 z1)
      rw [hbz, add_zero, hσ₂_diag_mul_e hz01 hb] at hanti
      have hzero : σ₂ a * V z0 z1 = 0 := by
        rw [← (hσ₂_p2 ha).2, mul_assoc, ← hV_diag z0, hV_mul]; simp [Ne.symm hz01]
      rwa [← mul_assoc (σ₂ a), hzero, zero_mul, zero_add, ← mul_assoc a b, mul_assoc (V z0 z1)]
        at hanti
    have hmul := congrArg (V z1 z0 * ·) ((hσ₂_diag_mul_e hz01 hab).symm.trans hstep2)
    rw [← mul_assoc, ← mul_assoc, hV_mul z0 z1 z1 z0] at hmul
    simp only [↓reduceIte, hV_diag] at hmul
    rwa [(hσ₂_p2 hab).1, ← mul_assoc, (hσ₂_p2 hb).1] at hmul
  have haba_eq {r : Fin n} (hr : r ≠ z0) {a : A} (ha : e z0 z0 * a * e z0 z0 = a) :
      (e r z0 + e z0 r) * a * (e r z0 + e z0 r) = e r z0 * a * e z0 r := by
    have h1 : e z0 r * a = 0 := by rw [← ha, ← mul_assoc, ← mul_assoc, he.2.1]; simp [hr]
    have h2 : a * e r z0 = 0 := by rw [← ha, mul_assoc, he.2.1]; simp [Ne.symm hr]
    simp only [add_mul, mul_add, h1, add_zero, zero_add, mul_assoc, h2, mul_zero]
  have hσ₁_block (r s : Fin n) {a : A} (ha : e z0 z0 * a * e z0 z0 = a) :
      σ₁ (e r z0 * a * e z0 s) = U r z0 * σ₁ a * U z0 s := by
    have hright (t : Fin n) : σ₁ (a * e z0 t) = σ₁ a * U z0 t := by
      rcases eq_or_ne t z0 with rfl | ht
      · rw [show a * e z0 z0 = a by rw [← ha, mul_assoc, he.2.1]; simp, hU_diag, (hσ₁_p1 ha).2]
      · exact hσ₁_diag_mul_e (Ne.symm ht) ha
    rcases eq_or_ne r z0 with rfl | hr
    · rw [show e z0 z0 * a = a by rw [← ha, ← mul_assoc, ← mul_assoc, he.2.1]; simp,
        hright s, hU_diag, (hσ₁_p1 ha).1]
    · rcases eq_or_ne r s with rfl | hrs
      · rw [← haba_eq hr ha, hσ₁_jordan.map_aba, map_add]
        have h1 : U z0 r * σ₁ a = 0 := by
          rw [← (hσ₁_p1 ha).1, ← mul_assoc, ← hU_diag z0, hU_mul]; simp [hr]
        have h2 : σ₁ a * U r z0 = 0 := by
          rw [← (hσ₁_p1 ha).2, mul_assoc, ← hU_diag z0, hU_mul]; simp [Ne.symm hr]
        change (U r z0 + U z0 r) * σ₁ a * (U r z0 + U z0 r) = U r z0 * σ₁ a * U z0 r
        simp only [add_mul, mul_add, h1, add_zero, zero_add, mul_assoc, h2, mul_zero]
      · have hzero : (a * e z0 s) * e r z0 = 0 := by rw [mul_assoc, he.2.1]; simp [Ne.symm hrs]
        have hanti := hσ₁_jordan.map_anticommutator (e r z0) (a * e z0 s)
        rw [hzero, add_zero, ← mul_assoc, hright s, mul_assoc (σ₁ a), hU_mul] at hanti
        simpa only [Ne.symm hrs, ↓reduceIte, mul_zero, add_zero, ← mul_assoc] using hanti
  have hσ₂_block (r s : Fin n) {a : A} (ha : e z0 z0 * a * e z0 z0 = a) :
      σ₂ (e r z0 * a * e z0 s) = V z0 s * σ₂ a * V r z0 := by
    have hright (t : Fin n) : σ₂ (a * e z0 t) = V z0 t * σ₂ a := by
      rcases eq_or_ne t z0 with rfl | ht
      · rw [show a * e z0 z0 = a by rw [← ha, mul_assoc, he.2.1]; simp, hV_diag, (hσ₂_p2 ha).1]
      · exact hσ₂_diag_mul_e (Ne.symm ht) ha
    rcases eq_or_ne r z0 with rfl | hr
    · rw [show e z0 z0 * a = a by rw [← ha, ← mul_assoc, ← mul_assoc, he.2.1]; simp,
        hright s, hV_diag, mul_assoc, (hσ₂_p2 ha).2]
    · rcases eq_or_ne r s with rfl | hrs
      · rw [← haba_eq hr ha, hσ₂_jordan.map_aba, map_add]
        have h1 : V r z0 * σ₂ a = 0 := by
          rw [← (hσ₂_p2 ha).1, ← mul_assoc, ← hV_diag z0, hV_mul]; simp [Ne.symm hr]
        have h2 : σ₂ a * V z0 r = 0 := by
          rw [← (hσ₂_p2 ha).2, mul_assoc, ← hV_diag z0, hV_mul]; simp [hr]
        change (V r z0 + V z0 r) * σ₂ a * (V r z0 + V z0 r) = V z0 r * σ₂ a * V r z0
        simp only [add_mul, mul_add, h1, add_zero, zero_add, mul_assoc, h2, mul_zero]
      · have hzero : (a * e z0 s) * e r z0 = 0 := by rw [mul_assoc, he.2.1]; simp [Ne.symm hrs]
        have hanti := hσ₂_jordan.map_anticommutator (e r z0) (a * e z0 s)
        rw [hzero, add_zero, ← mul_assoc, hright s, ← mul_assoc (V r z0), hV_mul] at hanti
        simpa only [Ne.symm hrs, ↓reduceIte, zero_mul, zero_add] using hanti
  have hpeirce (x : A) :
      x = ∑ r : Fin n, ∑ s : Fin n, e r z0 * (e z0 r * x * e s z0) * e z0 s := by
    calc x = (∑ r : Fin n, e r r) * x * (∑ s : Fin n, e s s) := by rw [he.2.2]; simp
      _ = ∑ r : Fin n, ∑ s : Fin n, e r r * x * e s s := by
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
      _ = ∑ r : Fin n, ∑ s : Fin n, e r z0 * (e z0 r * x * e s z0) * e z0 s := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← show e r z0 * e z0 r = e r r by rw [he.2.1]; simp,
            ← show e s z0 * e z0 s = e s s by rw [he.2.1]; simp]; simp only [mul_assoc]
  have hcorner (x : A) (r s : Fin n) :
      e z0 z0 * (e z0 r * x * e s z0) * e z0 z0 = e z0 r * x * e s z0 := by
    rw [← mul_assoc (e z0 z0), ← mul_assoc (e z0 z0), he.2.1]; simp [mul_assoc, he.2.1]
  have hxy_peirce (x y : A) : x * y = ∑ r : Fin n, ∑ k : Fin n,
      e r z0 * (∑ s : Fin n, (e z0 r * x * e s z0) * (e z0 s * y * e k z0)) * e z0 k := by
    conv_lhs => rw [hpeirce x, hpeirce y]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hinner : (∑ s : Fin n, e r z0 * (e z0 r * x * e s z0) * e z0 s) *
        (∑ t : Fin n, ∑ k : Fin n, e t z0 * (e z0 t * y * e k z0) * e z0 k) =
        ∑ k : Fin n, ∑ s : Fin n,
          e r z0 * ((e z0 r * x * e s z0) * (e z0 s * y * e k z0)) * e z0 k := by
      rw [Finset.sum_mul]
      conv_lhs => arg 2; ext s; rw [Finset.mul_sum]; arg 2; ext t; rw [Finset.mul_sum]
      conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single s (fun t _ hts ↦ by
        have hst : e z0 s * e t z0 = 0 := by rw [he.2.1]; simp [Ne.symm hts]
        simp only [mul_assoc, ← mul_assoc (e z0 s), hst, zero_mul, mul_zero]) (by simp)]
      have hss : e z0 s * e s z0 = e z0 z0 := by rw [he.2.1]; simp
      have hcs : e z0 z0 * (e z0 s * y * e k z0) = e z0 s * y * e k z0 := by
        rw [← mul_assoc (e z0 z0), ← mul_assoc (e z0 z0), he.2.1]; simp
      calc e r z0 * (e z0 r * x * e s z0) * e z0 s * (e s z0 * (e z0 s * y * e k z0) * e z0 k)
        _ = e r z0 * (e z0 r * x * e s z0) * ((e z0 s * e s z0) * (e z0 s * y * e k z0)) *
              e z0 k := by simp only [mul_assoc]
        _ = e r z0 * ((e z0 r * x * e s z0) * (e z0 s * y * e k z0)) * e z0 k := by
            rw [hss, hcs]; simp only [mul_assoc]
    rw [hinner]; exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
  have hsum_corner (x y : A) (r k : Fin n) :
      e z0 z0 * (∑ s : Fin n, (e z0 r * x * e s z0) * (e z0 s * y * e k z0)) * e z0 z0 =
        ∑ s : Fin n, (e z0 r * x * e s z0) * (e z0 s * y * e k z0) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← mul_assoc, show e z0 z0 * (e z0 r * x * e s z0) = e z0 r * x * e s z0 by
        rw [← mul_assoc (e z0 z0), ← mul_assoc (e z0 z0), he.2.1]; simp,
      mul_assoc, show (e z0 s * y * e k z0) * e z0 z0 = e z0 s * y * e k z0 by
        simp only [mul_assoc, he.2.1, ↓reduceIte]]
  have hσ₁_hom : IsNonUnitalStarHom σ₁ := by
    refine ⟨hσ₁_jordan.1, fun x y ↦ ?_⟩
    rw [hxy_peirce x y, map_sum]
    conv_rhs => rw [hpeirce x, hpeirce y, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_sum]
    conv_rhs =>
      rw [map_sum, Finset.sum_mul]
      arg 2; ext s; rw [Finset.mul_sum]; arg 2; ext t; rw [map_sum, Finset.mul_sum]
    conv_rhs => arg 2; ext s; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hσ₁_block r k (hsum_corner x y r k), map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single s (fun t _ hts ↦ by
      rw [hσ₁_block r s (hcorner x r s), hσ₁_block t k (hcorner y t k)]
      simp only [mul_assoc, ← mul_assoc (U z0 s), hU_mul, Ne.symm hts, ↓reduceIte, zero_mul,
        mul_zero]) (by simp),
      hσ₁_block r s (hcorner x r s), hσ₁_block s k (hcorner y s k),
      hσ₁_corner_mul (hcorner x r s) (hcorner y s k)]
    have hss : U z0 s * U s z0 = p1 z0 := by rw [hU_mul]; simp [hU_diag]
    conv_lhs => rw [← (hσ₁_p1 (hcorner y s k)).1, ← hss]
    simp only [mul_assoc]
  have hσ₂_anti : IsNonUnitalStarAntiHom σ₂ := by
    refine ⟨hσ₂_jordan.1, fun x y ↦ ?_⟩
    rw [hxy_peirce x y, map_sum]
    conv_rhs =>
      rw [hpeirce y, hpeirce x, map_sum, map_sum, Finset.sum_mul]
      arg 2; ext t; rw [map_sum, Finset.sum_mul]; arg 2; ext k; rw [Finset.mul_sum]
      arg 2; ext r; rw [map_sum, Finset.mul_sum]
    have hswap : ∑ t : Fin n, ∑ k : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        σ₂ (e t z0 * (e z0 t * y * e k z0) * e z0 k) *
          σ₂ (e r z0 * (e z0 r * x * e s z0) * e z0 s) =
        ∑ r : Fin n, ∑ k : Fin n, ∑ s : Fin n, ∑ t : Fin n,
          σ₂ (e t z0 * (e z0 t * y * e k z0) * e z0 k) *
            σ₂ (e r z0 * (e z0 r * x * e s z0) * e z0 s) := by
      conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    rw [hswap]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hσ₂_block r k (hsum_corner x y r k), map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single s (fun t _ hts ↦ by
      rw [hσ₂_block t k (hcorner y t k), hσ₂_block r s (hcorner x r s)]
      simp only [mul_assoc, ← mul_assoc (V t z0), hV_mul, Ne.symm hts, ↓reduceIte, zero_mul,
        mul_zero]) (by simp),
      hσ₂_block s k (hcorner y s k), hσ₂_block r s (hcorner x r s),
      hσ₂_corner_mul (hcorner x r s) (hcorner y s k)]
    have hss : V s z0 * V z0 s = p2 z0 := by rw [hV_mul]; simp [hV_diag]
    conv_lhs => rw [← (hσ₂_p2 (hcorner x r s)).1, ← hss]
    simp only [mul_assoc]
  exact ⟨E₁, E₂, σ₁, σ₂, hE1_proj, hE2_proj, hE12, hE21, hE_sum, hE1_mem, hE2_mem,
    fun a ↦ (hE_comm a).1, fun a ↦ (hE_comm a).2, hσ₁_hom, hσ₂_anti, fun _ ↦ rfl, fun _ ↦ rfl,
    fun a ↦ by change Φ a = Φ a * E₁ + Φ a * E₂; rw [← mul_add, hE_sum, hΦ.mul_map_one]⟩

/-- Central splitting for a Jordan $*$-homomorphism on a commutative complex $*$-algebra into a
$C^*$-ring (trivial anti-homomorphic part). -/
theorem IsJordanStarHom.exists_central_splitting_of_commute
    {C : Type*} [NormedRing C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C] [CStarRing C]
    {Φ : A →ₗ[ℂ] C} (hΦ : IsJordanStarHom Φ) (hcomm : ∀ a b : A, a * b = b * a) :
    ∃ (E₁ E₂ : C) (σ₁ σ₂ : A →ₗ[ℂ] C),
      IsStarProjection E₁ ∧ IsStarProjection E₂ ∧
      E₁ * E₂ = 0 ∧ E₂ * E₁ = 0 ∧ E₁ + E₂ = Φ 1 ∧
      E₁ ∈ StarAlgebra.adjoin ℂ (Φ '' {p : A | IsStarProjection p}) ∧
      E₂ ∈ StarAlgebra.adjoin ℂ (Φ '' {p : A | IsStarProjection p}) ∧
      (∀ a : A, E₁ * Φ a = Φ a * E₁) ∧
      (∀ a : A, E₂ * Φ a = Φ a * E₂) ∧
      IsNonUnitalStarHom σ₁ ∧ IsNonUnitalStarAntiHom σ₂ ∧
      (∀ a : A, σ₁ a = Φ a * E₁) ∧
      (∀ a : A, σ₂ a = Φ a * E₂) ∧
      (∀ a : A, Φ a = σ₁ a + σ₂ a) :=
  ⟨Φ 1, 0, Φ, 0, hΦ.map_one_isStarProjection, .zero C, mul_zero _, zero_mul _, add_zero _,
    StarAlgebra.subset_adjoin ℂ _ ⟨1, .one A, rfl⟩, zero_mem _,
    fun a ↦ (hΦ.map_one_mul a).trans (hΦ.mul_map_one a).symm,
    fun a ↦ by simp, hΦ.isNonUnitalStarHom_of_commute hcomm,
    ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩,
    fun a ↦ (hΦ.mul_map_one a).symm, fun _ ↦ by simp, fun a ↦ by simp⟩

end CentralSplitting

section CentralSplittingCStar

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Every Jordan $*$-homomorphism on a $C^*$-algebra admitting an $n \times n$ matrix-unit system
($n \ge 2$) into a $C^*$-algebra is contractive (`‖Φ a‖ ≤ ‖a‖`). -/
theorem IsJordanStarHom.norm_map_le_of_matrixUnits {Φ : A →ₗ[ℂ] B} (hΦ : IsJordanStarHom Φ)
    {n : ℕ} (hn : 2 ≤ n) {e : Fin n → Fin n → A} (he : IsMatrixUnitSystem e) (a : A) :
    ‖Φ a‖ ≤ ‖a‖ := by
  obtain ⟨E₁, E₂, σ₁, σ₂, hE1, hE2, hE12, -, -, -, -, hE1c, -, hσ1, hσ2, h1, h2, hsum⟩ :=
    hΦ.exists_central_splitting_of_matrixUnits hn he
  have horth1 : star (σ₁ a) * σ₂ a = 0 := by
    rw [h1, h2, star_mul, hE1.isSelfAdjoint.star_eq, ← hΦ.1]
    calc E₁ * Φ (star a) * (Φ a * E₂) = Φ (star a) * Φ a * (E₁ * E₂) := by
          rw [hE1c, mul_assoc (Φ (star a)), ← mul_assoc E₁, hE1c]; simp only [mul_assoc]
      _ = 0 := by rw [hE12, mul_zero]
  have horth2 : star (σ₂ a) * σ₁ a = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star horth1
  have horth3 : σ₁ a * star (σ₂ a) = 0 := by
    rw [h1, h2, star_mul, hE2.isSelfAdjoint.star_eq, mul_assoc (Φ a), ← mul_assoc E₁, hE12,
      zero_mul, mul_zero]
  have horth4 : σ₂ a * star (σ₁ a) = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star horth3
  let x : B := star (σ₁ a) * σ₁ a; let y : B := star (σ₂ a) * σ₂ a
  have hxy : x * y = 0 := by
    dsimp only [x, y]; rw [mul_assoc (star (σ₁ a)), ← mul_assoc (σ₁ a), horth3, zero_mul, mul_zero]
  have hyx : y * x = 0 := by
    dsimp only [x, y]; rw [mul_assoc (star (σ₂ a)), ← mul_assoc (σ₂ a), horth4, zero_mul, mul_zero]
  have hx_sa : IsSelfAdjoint x := .star_mul_self _; have hy_sa : IsSelfAdjoint y := .star_mul_self _
  have hsa_pow_norm (z : B) (hz : IsSelfAdjoint z) (k : ℕ) : ‖z ^ (2 ^ k)‖ = ‖z‖ ^ (2 ^ k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, sq (z ^ (2 ^ k)), (hz.pow (2 ^ k)).norm_mul_self, ih,
        ← pow_mul]
  have hxy_pow (k : ℕ) : (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨m, hm⟩ : ∃ m, 2 ^ k = m + 1 :=
        ⟨2 ^ k - 1, (Nat.sub_add_cancel (Nat.one_le_two_pow)).symm⟩
      have hc1 : x ^ (2 ^ k) * y ^ (2 ^ k) = 0 := by
        rw [hm, pow_succ, pow_succ', mul_assoc (x ^ m), ← mul_assoc x y, hxy, zero_mul, mul_zero]
      have hc2 : y ^ (2 ^ k) * x ^ (2 ^ k) = 0 := by
        rw [hm, pow_succ, pow_succ', mul_assoc (y ^ m), ← mul_assoc y x, hyx, zero_mul, mul_zero]
      rw [pow_succ, pow_mul, ih, sq, add_mul, mul_add, mul_add, hc1, hc2, add_zero, zero_add,
        ← sq, ← sq, ← pow_mul, ← pow_mul]
  have hbound (k : ℕ) : ‖Φ a‖ ^ (2 ^ (k + 1)) ≤ 2 * ‖a‖ ^ (2 ^ (k + 1)) := by
    have h1_le : ‖x‖ ≤ ‖a‖ ^ 2 := by
      rw [CStarRing.norm_star_mul_self, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hσ1.norm_map_le a) 2
    have h2_le : ‖y‖ ≤ ‖a‖ ^ 2 := by
      rw [CStarRing.norm_star_mul_self, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hσ2.norm_map_le a) 2
    have hdecomp : star (Φ a) * Φ a = x + y := by
      rw [hsum a, star_add, add_mul, mul_add, mul_add, horth1, horth2, add_zero, zero_add]
    calc ‖Φ a‖ ^ (2 ^ (k + 1))
      _ = ‖x ^ (2 ^ k) + y ^ (2 ^ k)‖ := by
            rw [← hxy_pow, hsa_pow_norm (x + y) (hx_sa.add hy_sa) k, ← hdecomp,
              CStarRing.norm_star_mul_self, ← sq, ← pow_mul, mul_comm 2, ← pow_succ]
      _ ≤ ‖x‖ ^ (2 ^ k) + ‖y‖ ^ (2 ^ k) := (norm_add_le _ _).trans
            (add_le_add (hsa_pow_norm x hx_sa k).le (hsa_pow_norm y hy_sa k).le)
      _ ≤ 2 * ‖a‖ ^ (2 ^ (k + 1)) := by
            rw [pow_succ', pow_mul, two_mul]
            exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1_le _)
              (pow_le_pow_left₀ (norm_nonneg _) h2_le _)
  by_contra! hlt
  by_cases ha0 : ‖a‖ = 0
  · have hb := hbound 0; rw [ha0, (by norm_num : (0 : ℝ) ^ (2 ^ (0 + 1)) = 0), mul_zero] at hb
    have hpos : 0 < ‖Φ a‖ ^ (2 ^ (0 + 1)) := pow_pos (by linarith [norm_nonneg a]) _
    linarith
  · have hapos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
    let δ : ℝ := ‖Φ a‖ / ‖a‖ - 1
    have hδ : 0 < δ := sub_pos.mpr ((one_lt_div hapos).mpr hlt)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    have hber : 1 + (2 ^ (N + 1) : ℕ) * δ ≤ (1 + δ) ^ (2 ^ (N + 1)) := by
      simpa using one_add_mul_le_pow (by linarith : -2 ≤ δ) (2 ^ (N + 1))
    have hN_le : (N : ℝ) < (2 ^ (N + 1) : ℕ) := by
      exact_mod_cast
        Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N))
    have hgt : (2 : ℝ) < (‖Φ a‖ / ‖a‖) ^ (2 ^ (N + 1)) := by
      have h1 : 2 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
      have h2 : (N : ℝ) * δ < (2 ^ (N + 1) : ℕ) * δ := mul_lt_mul_of_pos_right hN_le hδ
      rw [← (by dsimp [δ]; ring : 1 + δ = ‖Φ a‖ / ‖a‖)]; linarith
    rw [div_pow, lt_div_iff₀ (pow_pos hapos _)] at hgt; linarith [hbound N]

end CentralSplittingCStar

/-! ### Section 4: Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Standard $2 \times 2$ matrix units on $M_2(\mathbb{C})$ satisfy `IsMatrixUnitSystem`. -/
theorem isMatrixUnitSystem_matrixSingleTwo :
    IsMatrixUnitSystem (fun i j : Fin 2 ↦ Matrix.single i j (1 : ℂ)) := by
  refine ⟨fun i j ↦ ?_, fun i j k l ↦ ?_, ?_⟩
  · ext r s
    change star (Matrix.single i j (1 : ℂ) s r) = Matrix.single j i (1 : ℂ) r s
    simp only [Matrix.single, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;> simp
  · ext r s
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      fin_cases r <;> fin_cases s <;> simp
  · ext r s
    simp only [Matrix.sum_apply, Matrix.single, Matrix.of_apply, Matrix.one_apply]
    fin_cases r <;> fin_cases s <;> simp

/-- The mixed Jordan $*$-homomorphism $X \mapsto (X, X^{\mathsf{T}})$ from $M_2(\mathbb{C})$ into
$M_2(\mathbb{C}) \times M_2(\mathbb{C})$. -/
def matrixTwoMixedJordanMap :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := (X, Xᵀ)
  map_add' _ _ := by simp [Matrix.transpose_add]
  map_smul' _ _ := by simp [Matrix.transpose_smul]

/-- The map $X \mapsto (X, X^{\mathsf{T}})$ on $M_2(\mathbb{C})$ is a Jordan $*$-homomorphism
that is neither a $*$-homomorphism nor a $*$-anti-homomorphism. -/
theorem matrixTwoMixedJordanMap_witness :
    IsJordanStarHom matrixTwoMixedJordanMap ∧
      ¬ IsNonUnitalStarHom matrixTwoMixedJordanMap ∧
      ¬ IsNonUnitalStarAntiHom matrixTwoMixedJordanMap := by
  have hstar_tr (X : Matrix (Fin 2) (Fin 2) ℂ) : (star X)ᵀ = star (Xᵀ) := by
    ext i j; simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  refine ⟨⟨fun X ↦ Prod.ext rfl (hstar_tr X), fun X _ ↦ Prod.ext rfl (Matrix.transpose_mul X X)⟩,
    ?_, ?_⟩
  · intro hhom
    have h := congrArg (fun p ↦ p.2 1 0)
      (hhom.2 (Matrix.single 0 1 (1 : ℂ)) (Matrix.single 1 1 (1 : ℂ)))
    simp [matrixTwoMixedJordanMap, Matrix.mul_apply, Matrix.single] at h
  · intro hanti
    have h := congrArg (fun p ↦ p.1 0 1)
      (hanti.2 (Matrix.single 0 1 (1 : ℂ)) (Matrix.single 1 1 (1 : ℂ)))
    simp [matrixTwoMixedJordanMap, Matrix.mul_apply, Matrix.single] at h

/-- Scaling by $2$ on $M_2(\mathbb{C})$ is not a Jordan $*$-homomorphism. -/
theorem not_isJordanStarHom_two_smul_matrixTwo :
    ¬ IsJordanStarHom ((2 : ℂ) • (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] _)) := by
  intro hJ
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (hJ.2 1 (.one _))
  norm_num at h

/-- Positive and negative `[Nontrivial]` witnesses for `IsUltraweakContinuous` on
`⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))`. -/
theorem isUltraweakContinuous_witness_euclideanTwo :
    IsUltraweakContinuous (id : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) → _) ∧
      ∃ f : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →
          (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))),
        ¬ IsUltraweakContinuous f := by
  classical
  let M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) := ⊤
  let f : M → M := fun x ↦ if x = 0 then 0 else 1
  refine ⟨isUltraweakContinuous_id M, f, fun hcont ↦ ?_⟩
  let x : ℕ → M := fun n ↦ (((n + 1 : ℝ)⁻¹ : ℂ) • (1 : M))
  have hx_norm : Tendsto (fun n : ℕ ↦ (x n).val) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp)
    simpa [x] using hinv.smul_const (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  have hx_uwt : Tendsto (fun n : ℕ ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM (x n).val) atTop
      (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM (0 : M).val)) :=
    (TauCeti.ContinuousLinearMapUltraweak.continuous_ofCLM.tendsto 0).comp hx_norm
  have hfx_uwt := hcont.tendsto hx_uwt
  have h1ne0 : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≠ 0 := by
    intro h0
    let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℂ))
    have hv := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] _ ↦ (T v).ofLp 0) h0
    simp [v] at hv
  have hfx_eq (n : ℕ) : f (x n) = 1 := by
    have hne : x n ≠ 0 := by
      intro h0
      have h1 : (((n + 1 : ℝ)⁻¹ : ℂ) •
          (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) = 0 :=
        congrArg Subtype.val h0
      have hpos : ((n + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < n + 1).ne'
      exact h1ne0 ((smul_eq_zero.mp h1).resolve_left (inv_ne_zero hpos))
    simp [f, hne]
  have h10 : TauCeti.ContinuousLinearMapUltraweak.ofCLM (1 : M).val =
      TauCeti.ContinuousLinearMapUltraweak.ofCLM (0 : M).val :=
    tendsto_nhds_unique tendsto_const_nhds (by simpa only [f, ↓reduceIte, hfx_eq] using hfx_uwt)
  exact h1ne0 (congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM h10)

end Witnesses

end VonNeumannAlgebra
