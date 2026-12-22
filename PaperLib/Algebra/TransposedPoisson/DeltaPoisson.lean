module

public import Mathlib.Algebra.Lie.OfAssociative
public import PaperLib.Algebra.Lie.DeltaDerivation.Basic
public import PaperLib.Algebra.TransposedPoisson.LieStructure

/-!
# Transposed $\delta$-Poisson Structures and $\delta$-Biderivations on Lie Algebras

This module develops nontrivial $\delta$-derivations, $\delta$-biderivations, and transposed
$\delta$-Poisson algebra structures on a Lie algebra `(L, ⁅·, ·⁆)` over a commutative ring `R`,
together with their equivalence invariance, rigidity criterion, and concrete witness on the
rational Heisenberg Lie algebra:

1. **Nontrivial $\delta$-derivations and $\delta$-biderivations**:
   `LieAlgebra.IsNontrivialDeltaDerivation`, `LieAlgebra.IsDeltaBiderivation`,
   `LieAlgebra.IsDeltaBiderivation.isDeltaDerivation_left`,
   `LieAlgebra.IsDeltaBiderivation.isDeltaDerivation_right`,
   `LieAlgebra.isDeltaBiderivation_iff_forall_left_right`, `LieAlgebra.lieBracketBilinearMap`, and
   `LieAlgebra.IsNontrivialDeltaBiderivation`.
2. **Transposed $\delta$-Poisson structures**:
   `LieAlgebra.IsTransposedDeltaPoissonMul`, `LieAlgebra.isTransposedDeltaPoissonMul_invOf_two_iff`,
   `LieAlgebra.IsNontrivialTransposedDeltaPoissonMul`,
   `LieAlgebra.IsTransposedDeltaPoissonMul.isDeltaDerivation_mulRight`, and
   `LieAlgebra.IsTransposedDeltaPoissonMul.isDeltaDerivation_mulLeft`.
3. **Equivalence transport, rigidity, and non-vacuity witness**:
   `LieAlgebra.isTransposedDeltaPoissonMul_iff_of_equiv`,
   `LieAlgebra.isNontrivialTransposedDeltaPoissonMul_iff_of_equiv`,
   `LieAlgebra.not_isNontrivialTransposedDeltaPoissonMul_of_deltaDerivation_le_span_id`, and
   `LieAlgebra.isNontrivialTransposedDeltaPoissonMul_heisenbergWitnessMul`.

All results are proved under standard Lean axioms.

## References

* Ivan Kaygorodov, Abror Khudoyberdiyev, Zarina Shermatova, *Quasi-derivations of Block Lie
  algebras $\mathcal{B}(q)$*, arXiv:2610.12481 (2026) (source licensed under CC0 1.0).
-/

public section

namespace LieAlgebra

section General

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A `δ`-derivation `φ` of `L` is *nontrivial* if `φ ≠ 0`, `δ ∉ {0, 1}`, and `φ` does not lie in
the `R`-linear span of `LinearMap.id`. -/
@[expose]
def IsNontrivialDeltaDerivation (δ : R) (φ : Module.End R L) : Prop :=
  LieAlgebra.IsDeltaDerivation δ φ ∧ φ ≠ 0 ∧ δ ≠ 0 ∧ δ ≠ 1 ∧
    φ ∉ Submodule.span R {(LinearMap.id : Module.End R L)}

/-- Definitional unfolding of `LieAlgebra.IsNontrivialDeltaDerivation`. -/
theorem isNontrivialDeltaDerivation_def (δ : R) (φ : Module.End R L) :
    IsNontrivialDeltaDerivation δ φ =
      (LieAlgebra.IsDeltaDerivation δ φ ∧ φ ≠ 0 ∧ δ ≠ 0 ∧ δ ≠ 1 ∧
        φ ∉ Submodule.span R {(LinearMap.id : Module.End R L)}) :=
  rfl

/-- Characterization of `LieAlgebra.IsNontrivialDeltaDerivation`. -/
theorem isNontrivialDeltaDerivation_iff {δ : R} {φ : Module.End R L} :
    IsNontrivialDeltaDerivation δ φ ↔
      LieAlgebra.IsDeltaDerivation δ φ ∧ φ ≠ 0 ∧ δ ≠ 0 ∧ δ ≠ 1 ∧
        φ ∉ Submodule.span R {(LinearMap.id : Module.End R L)} :=
  Iff.rfl

/-- An `R`-bilinear map `φ : L →ₗ[R] L →ₗ[R] L` on a Lie algebra `L` is a *`δ`-biderivation* if
`φ x ⁅y, z⁆ = δ • (⁅φ x y, z⁆ + ⁅y, φ x z⁆)` and
`φ ⁅x, y⁆ z = δ • (⁅φ x z, y⁆ + ⁅x, φ y z⁆)` for all `x, y, z : L`. -/
@[expose]
def IsDeltaBiderivation (δ : R) (φ : L →ₗ[R] L →ₗ[R] L) : Prop :=
  (∀ x y z : L, φ x ⁅y, z⁆ = δ • (⁅φ x y, z⁆ + ⁅y, φ x z⁆)) ∧
    (∀ x y z : L, φ ⁅x, y⁆ z = δ • (⁅φ x z, y⁆ + ⁅x, φ y z⁆))

/-- Definitional unfolding of `LieAlgebra.IsDeltaBiderivation`. -/
theorem isDeltaBiderivation_def (δ : R) (φ : L →ₗ[R] L →ₗ[R] L) :
    IsDeltaBiderivation δ φ =
      ((∀ x y z : L, φ x ⁅y, z⁆ = δ • (⁅φ x y, z⁆ + ⁅y, φ x z⁆)) ∧
        (∀ x y z : L, φ ⁅x, y⁆ z = δ • (⁅φ x z, y⁆ + ⁅x, φ y z⁆))) :=
  rfl

/-- Characterization of `LieAlgebra.IsDeltaBiderivation`. -/
theorem isDeltaBiderivation_iff {δ : R} {φ : L →ₗ[R] L →ₗ[R] L} :
    IsDeltaBiderivation δ φ ↔
      (∀ x y z : L, φ x ⁅y, z⁆ = δ • (⁅φ x y, z⁆ + ⁅y, φ x z⁆)) ∧
        (∀ x y z : L, φ ⁅x, y⁆ z = δ • (⁅φ x z, y⁆ + ⁅x, φ y z⁆)) :=
  Iff.rfl

/-- For any `δ`-biderivation `φ` and fixed `x : L`, `φ x` is a `δ`-derivation of `L`. -/
theorem IsDeltaBiderivation.isDeltaDerivation_left {δ : R} {φ : L →ₗ[R] L →ₗ[R] L}
    (hφ : IsDeltaBiderivation δ φ) (x : L) :
    LieAlgebra.IsDeltaDerivation δ (φ x) :=
  fun y z ↦ (isDeltaBiderivation_iff.mp hφ).1 x y z

/-- For any `δ`-biderivation `φ` and fixed `z : L`, `φ.flip z` (`x ↦ φ x z`) is a
`δ`-derivation of `L`. -/
theorem IsDeltaBiderivation.isDeltaDerivation_right {δ : R} {φ : L →ₗ[R] L →ₗ[R] L}
    (hφ : IsDeltaBiderivation δ φ) (z : L) :
    LieAlgebra.IsDeltaDerivation δ (φ.flip z) :=
  fun x y ↦ (isDeltaBiderivation_iff.mp hφ).2 x y z

/-- A bilinear map `φ` is a `δ`-biderivation if and only if every `φ x` and `φ.flip z` is a
`δ`-derivation. -/
theorem isDeltaBiderivation_iff_forall_left_right {δ : R} {φ : L →ₗ[R] L →ₗ[R] L} :
    IsDeltaBiderivation δ φ ↔
      (∀ x : L, LieAlgebra.IsDeltaDerivation δ (φ x)) ∧
        (∀ z : L, LieAlgebra.IsDeltaDerivation δ (φ.flip z)) :=
  ⟨fun h ↦ ⟨h.isDeltaDerivation_left, h.isDeltaDerivation_right⟩,
    fun h ↦ isDeltaBiderivation_iff.mpr ⟨fun x y z ↦ h.1 x y z, fun x y z ↦ h.2 z x y⟩⟩

attribute [local instance 100] LieRing.ofAssociativeRing in
variable (R L) in
/-- The Lie bracket of `L` bundled as an `R`-bilinear map `L →ₗ[R] L →ₗ[R] L`. -/
@[expose]
def lieBracketBilinearMap : L →ₗ[R] L →ₗ[R] L :=
  (LieAlgebra.ad R L).toLinearMap

@[simp]
theorem lieBracketBilinearMap_apply (x y : L) : lieBracketBilinearMap R L x y = ⁅x, y⁆ :=
  rfl

/-- A `δ`-biderivation `φ` on `L` is *nontrivial* if `φ ≠ 0`, `δ ∉ {0, 1}`, and `φ` is not a
scalar multiple of the Lie bracket `lieBracketBilinearMap R L`. -/
@[expose]
def IsNontrivialDeltaBiderivation (δ : R) (φ : L →ₗ[R] L →ₗ[R] L) : Prop :=
  IsDeltaBiderivation δ φ ∧ φ ≠ 0 ∧ δ ≠ 0 ∧ δ ≠ 1 ∧ ∀ c : R, φ ≠ c • lieBracketBilinearMap R L

/-- Definitional unfolding of `LieAlgebra.IsNontrivialDeltaBiderivation`. -/
theorem isNontrivialDeltaBiderivation_def (δ : R) (φ : L →ₗ[R] L →ₗ[R] L) :
    IsNontrivialDeltaBiderivation δ φ =
      (IsDeltaBiderivation δ φ ∧ φ ≠ 0 ∧ δ ≠ 0 ∧ δ ≠ 1 ∧
        ∀ c : R, φ ≠ c • lieBracketBilinearMap R L) :=
  rfl

/-- Characterization of `LieAlgebra.IsNontrivialDeltaBiderivation`. -/
theorem isNontrivialDeltaBiderivation_iff {δ : R} {φ : L →ₗ[R] L →ₗ[R] L} :
    IsNontrivialDeltaBiderivation δ φ ↔
      IsDeltaBiderivation δ φ ∧ φ ≠ 0 ∧ δ ≠ 0 ∧ δ ≠ 1 ∧
        ∀ c : R, φ ≠ c • lieBracketBilinearMap R L :=
  Iff.rfl

/-- An `R`-bilinear multiplication `mul : L →ₗ[R] L →ₗ[R] L` defines a *transposed `δ`-Poisson
structure* on the Lie `R`-algebra `L` if `mul` is commutative, associative, and satisfies
`mul x ⁅y, z⁆ = δ • (⁅mul x y, z⁆ + ⁅y, mul x z⁆)` for all `x, y, z : L`. -/
@[expose]
def IsTransposedDeltaPoissonMul (δ : R) (mul : L →ₗ[R] L →ₗ[R] L) : Prop :=
  (∀ x y : L, mul x y = mul y x) ∧
    (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
    (∀ x y z : L, mul x ⁅y, z⁆ = δ • (⁅mul x y, z⁆ + ⁅y, mul x z⁆))

/-- Definitional unfolding of `LieAlgebra.IsTransposedDeltaPoissonMul`. -/
theorem isTransposedDeltaPoissonMul_def (δ : R) (mul : L →ₗ[R] L →ₗ[R] L) :
    IsTransposedDeltaPoissonMul δ mul =
      ((∀ x y : L, mul x y = mul y x) ∧
        (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
        (∀ x y z : L, mul x ⁅y, z⁆ = δ • (⁅mul x y, z⁆ + ⁅y, mul x z⁆))) :=
  rfl

/-- Characterization of `LieAlgebra.IsTransposedDeltaPoissonMul`. -/
theorem isTransposedDeltaPoissonMul_iff {δ : R} {mul : L →ₗ[R] L →ₗ[R] L} :
    IsTransposedDeltaPoissonMul δ mul ↔
      (∀ x y : L, mul x y = mul y x) ∧
        (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
        (∀ x y z : L, mul x ⁅y, z⁆ = δ • (⁅mul x y, z⁆ + ⁅y, mul x z⁆)) :=
  Iff.rfl

/-- When `2` is invertible in `R`, transposed `⅟2`-Poisson structures coincide with ordinary
transposed Poisson structures `LieAlgebra.IsTransposedPoissonMul`. -/
theorem isTransposedDeltaPoissonMul_invOf_two_iff [Invertible (2 : R)]
    {mul : L →ₗ[R] L →ₗ[R] L} :
    IsTransposedDeltaPoissonMul (⅟(2 : R)) mul ↔ IsTransposedPoissonMul mul := by
  rw [isTransposedDeltaPoissonMul_iff, isTransposedPoissonMul_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · have h2 : (2 : ℕ) • mul z ⁅x, y⁆ = (2 : R) • mul z ⁅x, y⁆ := by
      rw [← Nat.cast_ofNat (n := 2) (R := R), Nat.cast_smul_eq_nsmul]
    rw [h2, h z x y, smul_smul, mul_invOf_self, one_smul]
  · have h2 : (2 : R) • mul x ⁅y, z⁆ = ⁅mul x y, z⁆ + ⁅y, mul x z⁆ := by
      rw [← Nat.cast_ofNat (n := 2) (R := R), Nat.cast_smul_eq_nsmul]
      exact h y z x
    rw [← h2, smul_smul, invOf_mul_self, one_smul]

/-- A transposed `δ`-Poisson structure `mul` on `L` is *nontrivial* if `(L, mul, ⁅·, ·⁆)` is a
transposed `δ`-Poisson algebra in which both `mul` and the Lie bracket `⁅·, ·⁆` are nonzero. -/
@[expose]
def IsNontrivialTransposedDeltaPoissonMul (δ : R) (mul : L →ₗ[R] L →ₗ[R] L) : Prop :=
  IsTransposedDeltaPoissonMul δ mul ∧ mul ≠ 0 ∧ ∃ x y : L, ⁅x, y⁆ ≠ 0

/-- Definitional unfolding of `LieAlgebra.IsNontrivialTransposedDeltaPoissonMul`. -/
theorem isNontrivialTransposedDeltaPoissonMul_def (δ : R) (mul : L →ₗ[R] L →ₗ[R] L) :
    IsNontrivialTransposedDeltaPoissonMul δ mul =
      (IsTransposedDeltaPoissonMul δ mul ∧ mul ≠ 0 ∧ ∃ x y : L, ⁅x, y⁆ ≠ 0) :=
  rfl

/-- Characterization of `LieAlgebra.IsNontrivialTransposedDeltaPoissonMul`. -/
theorem isNontrivialTransposedDeltaPoissonMul_iff {δ : R} {mul : L →ₗ[R] L →ₗ[R] L} :
    IsNontrivialTransposedDeltaPoissonMul δ mul ↔
      IsTransposedDeltaPoissonMul δ mul ∧ mul ≠ 0 ∧ ∃ x y : L, ⁅x, y⁆ ≠ 0 :=
  Iff.rfl

/-- Right multiplication `mul.flip z` (`x ↦ mul x z`) in any transposed `δ`-Poisson algebra is a
`δ`-derivation of the Lie algebra `L`. -/
theorem IsTransposedDeltaPoissonMul.isDeltaDerivation_mulRight {δ : R}
    {mul : L →ₗ[R] L →ₗ[R] L} (h : IsTransposedDeltaPoissonMul δ mul) (z : L) :
    LieAlgebra.IsDeltaDerivation δ (mul.flip z) := fun x y ↦ by
  rw [isTransposedDeltaPoissonMul_iff] at h
  simp only [LinearMap.flip_apply]
  rw [h.1 ⁅x, y⁆ z, h.1 x z, h.1 y z]
  exact h.2.2 z x y

/-- Left multiplication `mul x` (`y ↦ mul x y`) in any transposed `δ`-Poisson algebra is a
`δ`-derivation of the Lie algebra `L`. -/
theorem IsTransposedDeltaPoissonMul.isDeltaDerivation_mulLeft {δ : R}
    {mul : L →ₗ[R] L →ₗ[R] L} (h : IsTransposedDeltaPoissonMul δ mul) (x : L) :
    LieAlgebra.IsDeltaDerivation δ (mul x) :=
  fun y z ↦ (isTransposedDeltaPoissonMul_iff.mp h).2.2 x y z

private theorem isTransposedDeltaPoissonMul_of_equiv {L' : Type*} [LieRing L'] [LieAlgebra R L']
    {δ : R} {mul₁ : L →ₗ[R] L →ₗ[R] L} {mul₂ : L' →ₗ[R] L' →ₗ[R] L'}
    (e : LieAlgebra.TransposedPoissonEquiv mul₁ mul₂)
    (h : IsTransposedDeltaPoissonMul δ mul₁) :
    IsTransposedDeltaPoissonMul δ mul₂ := by
  rw [isTransposedDeltaPoissonMul_iff] at h ⊢
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.map_mul, ← e.map_mul, h.1]
  · rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.apply_symm_apply z]
    simp only [← e.map_mul, h.2.1]
  · rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.apply_symm_apply z,
      ← e.map_lie, ← e.map_mul, h.2.2, e.map_smul, e.map_add, e.map_lie, e.map_lie,
      e.map_mul, e.map_mul]

/-- Transport of `LieAlgebra.IsTransposedDeltaPoissonMul` across a
`LieAlgebra.TransposedPoissonEquiv`. -/
theorem isTransposedDeltaPoissonMul_iff_of_equiv {L' : Type*} [LieRing L'] [LieAlgebra R L']
    {δ : R} {mul₁ : L →ₗ[R] L →ₗ[R] L} {mul₂ : L' →ₗ[R] L' →ₗ[R] L'}
    (e : LieAlgebra.TransposedPoissonEquiv mul₁ mul₂) :
    IsTransposedDeltaPoissonMul δ mul₁ ↔ IsTransposedDeltaPoissonMul δ mul₂ :=
  ⟨isTransposedDeltaPoissonMul_of_equiv e, isTransposedDeltaPoissonMul_of_equiv e.symm⟩

private theorem mul_ne_zero_of_equiv {L' : Type*} [LieRing L'] [LieAlgebra R L']
    {mul₁ : L →ₗ[R] L →ₗ[R] L} {mul₂ : L' →ₗ[R] L' →ₗ[R] L'}
    (e : LieAlgebra.TransposedPoissonEquiv mul₁ mul₂) (hne : mul₁ ≠ 0) :
    mul₂ ≠ 0 := by
  intro h0
  apply hne
  ext x y
  apply e.toLieEquiv.injective
  change e (mul₁ x y) = e 0
  have hm := LinearMap.congr_fun (LinearMap.congr_fun h0 (e x)) (e y)
  rw [e.map_mul, hm, LinearMap.zero_apply, LinearMap.zero_apply, e.map_zero]

private theorem exists_lie_ne_zero_of_equiv {L' : Type*} [LieRing L'] [LieAlgebra R L']
    {mul₁ : L →ₗ[R] L →ₗ[R] L} {mul₂ : L' →ₗ[R] L' →ₗ[R] L'}
    (e : LieAlgebra.TransposedPoissonEquiv mul₁ mul₂) (hbr : ∃ x y : L, ⁅x, y⁆ ≠ 0) :
    ∃ x y : L', ⁅x, y⁆ ≠ 0 := by
  rcases hbr with ⟨x, y, hxy⟩
  refine ⟨e x, e y, fun h0 ↦ hxy (e.toLieEquiv.injective ?_)⟩
  change e ⁅x, y⁆ = e 0
  rw [e.map_lie, h0, e.map_zero]

/-- Transport of `LieAlgebra.IsNontrivialTransposedDeltaPoissonMul` across a
`LieAlgebra.TransposedPoissonEquiv`. -/
theorem isNontrivialTransposedDeltaPoissonMul_iff_of_equiv
    {L' : Type*} [LieRing L'] [LieAlgebra R L']
    {δ : R} {mul₁ : L →ₗ[R] L →ₗ[R] L} {mul₂ : L' →ₗ[R] L' →ₗ[R] L'}
    (e : LieAlgebra.TransposedPoissonEquiv mul₁ mul₂) :
    IsNontrivialTransposedDeltaPoissonMul δ mul₁ ↔
      IsNontrivialTransposedDeltaPoissonMul δ mul₂ := by
  simp only [isNontrivialTransposedDeltaPoissonMul_iff, isTransposedDeltaPoissonMul_iff_of_equiv e]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact ⟨mul_ne_zero_of_equiv e, mul_ne_zero_of_equiv e.symm⟩
  · exact ⟨exists_lie_ne_zero_of_equiv e, exists_lie_ne_zero_of_equiv e.symm⟩

end General

section FieldRigidity

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Over a field `K`, if every `δ`-derivation of `L` lies in the `K`-span of `LinearMap.id`, then
`L` admits no nontrivial transposed `δ`-Poisson structures. -/
theorem not_isNontrivialTransposedDeltaPoissonMul_of_deltaDerivation_le_span_id {δ : K}
    (hder : LieAlgebra.deltaDerivationSubmodule K L δ ≤
      Submodule.span K {(LinearMap.id : Module.End K L)})
    (mul : L →ₗ[K] L →ₗ[K] L) :
    ¬ IsNontrivialTransposedDeltaPoissonMul δ mul := by
  intro hnt
  rcases isNontrivialTransposedDeltaPoissonMul_iff.mp hnt with ⟨hTP, hmul_ne, u, v, huv⟩
  have hspan : ∀ z : L, ∃ c : K, ∀ x : L, mul x z = c • x := by
    intro z
    have hz : mul.flip z ∈ Submodule.span K {(LinearMap.id : Module.End K L)} :=
      hder (hTP.isDeltaDerivation_mulRight z)
    rw [Submodule.mem_span_singleton] at hz
    rcases hz with ⟨c, hc⟩
    exact ⟨c, fun x ↦ (LinearMap.congr_fun hc x).symm⟩
  classical
  choose c hc using hspan
  have hsymm : ∀ x z : L, c z • x = c x • z := fun x z ↦ by
    rw [← hc z x, (isTransposedDeltaPoissonMul_iff.mp hTP).1 x z, hc x z]
  have hcv : c v = 0 := by
    by_contra hcv_ne
    have hu : u = ((c v)⁻¹ * c u) • v := by
      calc u = (c v)⁻¹ • (c v • u) := (inv_smul_smul₀ hcv_ne u).symm
        _ = (c v)⁻¹ • (c u • v) := by rw [hsymm u v]
        _ = ((c v)⁻¹ * c u) • v := smul_smul _ _ _
    apply huv
    rw [hu, smul_lie, lie_self, smul_zero]
  have hv_ne : v ≠ 0 := by
    rintro rfl
    exact huv (lie_zero u)
  have hc_zero : ∀ z : L, c z = 0 := fun z ↦ by
    have hzv : c z • v = 0 := by
      rw [hsymm v z, hcv, zero_smul]
    exact (smul_eq_zero.mp hzv).resolve_right hv_ne
  apply hmul_ne
  ext x z
  rw [LinearMap.zero_apply, LinearMap.zero_apply, hc z x, hc_zero z, zero_smul]

end FieldRigidity

section Witness

/-- Non-vacuity witness: `LieAlgebra.heisenbergWitnessMul` defines a nontrivial transposed
`(1 / 2 : ℚ)`-Poisson structure on the rational Heisenberg Lie algebra. -/
theorem isNontrivialTransposedDeltaPoissonMul_heisenbergWitnessMul :
    IsNontrivialTransposedDeltaPoissonMul (1 / 2 : ℚ) heisenbergWitnessMul := by
  have htp := isTransposedPoissonAlgebra_heisenbergWitnessMul
  have hinv : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  have hhalf : (1 / 2 : ℚ) = ⅟(2 : ℚ) := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0)
    rw [mul_invOf_self]
    norm_num
  rw [isNontrivialTransposedDeltaPoissonMul_iff, hhalf, isTransposedDeltaPoissonMul_invOf_two_iff]
  exact ⟨htp.isTransposedPoissonMul, htp.mul_ne_zero, htp.exists_lie_ne_zero⟩

end Witness

end LieAlgebra
