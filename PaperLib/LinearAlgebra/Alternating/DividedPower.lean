module

public import PaperLib.LinearAlgebra.Alternating.Radical
public import PaperLib.LinearAlgebra.Alternating.Wedge

/-!
# Algebra-valued exterior products and characteristic-free divided exterior powers

When the target module is an associative `R`-algebra `A`, specializing `AlternatingMap.pairedWedge`
to the multiplication pairing `LinearMap.mul R A` endows `M [⋀^Fin k]→ₗ[R] A` with an associative,
unital exterior product `AlternatingMap.wedge` and iterated exterior powers
`AlternatingMap.wedgePow`. When `A` is a commutative `R`-algebra, `AlternatingMap.wedge` is Koszul
graded-commutative, every `1`-form squares to zero without dividing by `2`, and every `2`-form
`ω : M [⋀^Fin 2]→ₗ[R] A` admits characteristic-free divided exterior powers
`AlternatingMap.dividedPow ω m : M [⋀^Fin (2 * m)]→ₗ[R] A` constructed inductively via
`AlternatingMap.curryLeftSubmoduleEquiv` without any factorial invertibility assumptions.

## Main declarations

* `AlternatingMap.wedge`, `AlternatingMap.wedge_def`, `AlternatingMap.wedgeBilin`,
  `AlternatingMap.wedgeBilin_apply`: exterior product of `A`-valued alternating maps over an
  associative `R`-algebra `A`, with `@[simp]` bilinearity, pullback, and `AlgHom` pushforward API.
* `AlternatingMap.unitForm`, `AlternatingMap.unitForm_def`, `AlternatingMap.unitForm_apply`,
  `AlternatingMap.wedgePow`, `AlternatingMap.wedgePow_zero`, `AlternatingMap.wedgePow_succ`,
  `AlternatingMap.wedgePow_one`: multiplicative unit `0`-form and iterated exterior powers.
* `AlternatingMap.unitForm_wedge`, `AlternatingMap.wedge_unitForm`, `AlternatingMap.wedge_assoc`,
  `AlternatingMap.wedge_comm`, `AlternatingMap.wedge_self_one`: unitality, associativity, Koszul
  graded commutativity over commutative algebras, and characteristic-free `α ∧ α = 0` on `1`-forms.
* `AlternatingMap.matrixTwoNoncommOneForm`, `AlternatingMap.matrixTwoNoncommOneForm_def`,
  `AlternatingMap.matrixTwoNoncommOneForm_apply`,
  `AlternatingMap.wedge_self_matrixTwoNoncommOneForm_apply`,
  `AlternatingMap.exists_one_form_wedge_self_ne_zero`: noncommutative `2 × 2` integer matrix
  witness showing that commutativity of `A` cannot be omitted in `wedge_self_one`.
* `AlternatingMap.dividedPow`, `AlternatingMap.dividedPow_zero`, `AlternatingMap.dividedPow_one`,
  `AlternatingMap.curryLeft_dividedPow_succ`, `AlternatingMap.dividedPow_succ_succ`:
  characteristic-free divided exterior powers `γ_m(ω)` of a `2`-form `ω` over a commutative
  `R`-algebra `A` and their interior-contraction recurrence `ι_x(γ_{m+1}(ω)) = (ι_x ω) ∧ γ_m(ω)`.
* `AlternatingMap.wedge_one_two_apply`, `AlternatingMap.dividedPow_two_apply`,
  `AlternatingMap.wedge_self_two`, `AlternatingMap.exists_dividedPow_two_ne_zero`,
  `AlternatingMap.exists_ne_zero_dividedPow_two_eq_zero`: explicit degree-`3` evaluation,
  four-argument Pfaffian formula for `γ_2(ω)`, `ω ∧ ω = 2 • γ_2(ω)`, and universal
  `[Nontrivial]` non-vacuity and degenerate-vanishing witnesses on `Fin 4 → R₀`.
* `AlternatingMap.dividedPow_add`, `AlternatingMap.dividedPow_add_antidiagonal`,
  `AlternatingMap.dividedPow_smul`, `AlternatingMap.dividedPow_smul_algebra`,
  `AlternatingMap.dividedPow_zero_form_succ`, `AlternatingMap.dividedPow_compLinearMap`,
  `AlternatingMap.algHom_compAlternatingMap_dividedPow`: divided-power binomial expansion, scalar
  homogeneity, pullback naturality, and `AlgHom` functoriality.
* `AlternatingMap.wedge_dividedPow`, `AlternatingMap.wedgePow_two_eq_factorial_smul_dividedPow`:
  divided-power multiplication law `γ_p(ω) ∧ γ_q(ω) = C(p + q, p) • γ_{p+q}(ω)` and factorial
  comparison `ω^{∧ m} = m! • γ_m(ω)`.
* `LinearMap.alternatingDerivation_dividedPow_succ`,
  `AlternatingMap.charTwoSymplecticTwoForm`,
  `AlternatingMap.exists_char_two_wedgePow_eq_zero_and_dividedPow_ne_zero`: endomorphism derivation
  chain rule `D_f(γ_{m+1}(ω)) = (D_f ω) ∧ γ_m(ω)` and characteristic-`2` separation witness on
  `Fin 4 → ZMod 2` where `ω^{∧ 2} = 0` while `γ_2(ω) ≠ 0`.

## References

* R. Azuaje, *Contact canonoid maps and their conserved and dissipated quantities*,
  arXiv:2609.18661 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace AlternatingMap

/-! ### Multiplicative unit 0-form, algebra-valued exterior product, and exterior powers -/

section UnitForm

variable (R M A : Type*) [Semiring R] [AddCommMonoid M] [Module R M] [Semiring A] [Module R A]

/-- The constant `0`-form `M [⋀^Fin 0]→ₗ[R] A` taking value `1 : A` on the unique empty tuple. -/
def unitForm : M [⋀^Fin 0]→ₗ[R] A :=
  constOfIsEmpty R M (Fin 0) (1 : A)

variable {R M A}

/-- Definitional unfolding of `AlternatingMap.unitForm` via `AlternatingMap.constOfIsEmpty`. -/
theorem unitForm_def : unitForm R M A = constOfIsEmpty R M (Fin 0) (1 : A) := by rfl

/-- Evaluation of `AlternatingMap.unitForm` on any `0`-tuple returns `1 : A`. -/
@[simp, grind =] theorem unitForm_apply (v : Fin 0 → M) : unitForm R M A v = 1 := by rfl

variable {M' : Type*} [AddCommMonoid M'] [Module R M'] in
/-- Precomposing `AlternatingMap.unitForm R M A` with a linear map `g : M' →ₗ[R] M` gives
`AlternatingMap.unitForm R M' A`. -/
@[simp]
theorem unitForm_compLinearMap (g : M' →ₗ[R] M) :
    (unitForm R M A).compLinearMap g = unitForm R M' A := by
  ext; rfl

end UnitForm
section AssocAlgebra

variable {R M A : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Ring A] [Algebra R A]

/-- Exterior product of alternating maps valued in an associative `R`-algebra `A`, defined as
`AlternatingMap.pairedWedge (LinearMap.mul R A)`. -/
def wedge {k l : ℕ} (φ : M [⋀^Fin k]→ₗ[R] A) (ψ : M [⋀^Fin l]→ₗ[R] A) :
    M [⋀^Fin (k + l)]→ₗ[R] A :=
  pairedWedge (LinearMap.mul R A) φ ψ

/-- Definitional unfolding of `AlternatingMap.wedge` via `AlternatingMap.pairedWedge`. -/
theorem wedge_def {k l : ℕ} (φ : M [⋀^Fin k]→ₗ[R] A) (ψ : M [⋀^Fin l]→ₗ[R] A) :
    wedge φ ψ = pairedWedge (LinearMap.mul R A) φ ψ := by rfl

variable (R M A) in
/-- Bundled `R`-bilinear exterior multiplication map on `A`-valued alternating maps. -/
def wedgeBilin (k l : ℕ) :
    (M [⋀^Fin k]→ₗ[R] A) →ₗ[R] (M [⋀^Fin l]→ₗ[R] A) →ₗ[R] (M [⋀^Fin (k + l)]→ₗ[R] A) :=
  pairedWedgeBilin (LinearMap.mul R A)

/-- Evaluation of the bilinear map `AlternatingMap.wedgeBilin` equals `AlternatingMap.wedge`. -/
@[simp, grind =] theorem wedgeBilin_apply {k l : ℕ} (φ : M [⋀^Fin k]→ₗ[R] A)
    (ψ : M [⋀^Fin l]→ₗ[R] A) : wedgeBilin R M A k l φ ψ = wedge φ ψ :=
  pairedWedgeBilin_apply (LinearMap.mul R A) φ ψ

/-- Left annihilation of `AlternatingMap.wedge` by `0`. -/
@[simp] theorem wedge_zero_left {k l : ℕ} (ψ : M [⋀^Fin l]→ₗ[R] A) :
    wedge (0 : M [⋀^Fin k]→ₗ[R] A) ψ = 0 := pairedWedge_zero_left _ ψ

/-- Right annihilation of `AlternatingMap.wedge` by `0`. -/
@[simp] theorem wedge_zero_right {k l : ℕ} (φ : M [⋀^Fin k]→ₗ[R] A) :
    wedge φ (0 : M [⋀^Fin l]→ₗ[R] A) = 0 := pairedWedge_zero_right _ φ

/-- Left additivity of `AlternatingMap.wedge`. -/
@[simp] theorem wedge_add_left {k l : ℕ} (φ₁ φ₂ : M [⋀^Fin k]→ₗ[R] A) (ψ : M [⋀^Fin l]→ₗ[R] A) :
    wedge (φ₁ + φ₂) ψ = wedge φ₁ ψ + wedge φ₂ ψ := pairedWedge_add_left _ φ₁ φ₂ ψ

/-- Right additivity of `AlternatingMap.wedge`. -/
@[simp] theorem wedge_add_right {k l : ℕ} (φ : M [⋀^Fin k]→ₗ[R] A) (ψ₁ ψ₂ : M [⋀^Fin l]→ₗ[R] A) :
    wedge φ (ψ₁ + ψ₂) = wedge φ ψ₁ + wedge φ ψ₂ := pairedWedge_add_right _ φ ψ₁ ψ₂

/-- Left `R`-linearity of `AlternatingMap.wedge` with respect to scalar multiplication. -/
@[simp] theorem wedge_smul_left {k l : ℕ} (c : R) (φ : M [⋀^Fin k]→ₗ[R] A)
    (ψ : M [⋀^Fin l]→ₗ[R] A) : wedge (c • φ) ψ = c • wedge φ ψ := pairedWedge_smul_left _ c φ ψ

/-- Right `R`-linearity of `AlternatingMap.wedge` with respect to scalar multiplication. -/
@[simp] theorem wedge_smul_right {k l : ℕ} (c : R) (φ : M [⋀^Fin k]→ₗ[R] A)
    (ψ : M [⋀^Fin l]→ₗ[R] A) : wedge φ (c • ψ) = c • wedge φ ψ := pairedWedge_smul_right _ c φ ψ

/-- Left negation compatibility of `AlternatingMap.wedge`. -/
@[simp] theorem wedge_neg_left {k l : ℕ} (φ : M [⋀^Fin k]→ₗ[R] A) (ψ : M [⋀^Fin l]→ₗ[R] A) :
    wedge (-φ) ψ = -wedge φ ψ := pairedWedge_neg_left _ φ ψ

/-- Right negation compatibility of `AlternatingMap.wedge`. -/
@[simp] theorem wedge_neg_right {k l : ℕ} (φ : M [⋀^Fin k]→ₗ[R] A) (ψ : M [⋀^Fin l]→ₗ[R] A) :
    wedge φ (-ψ) = -wedge φ ψ := pairedWedge_neg_right _ φ ψ

/-- Left subtraction compatibility of `AlternatingMap.wedge`. -/
@[simp] theorem wedge_sub_left {k l : ℕ} (φ₁ φ₂ : M [⋀^Fin k]→ₗ[R] A) (ψ : M [⋀^Fin l]→ₗ[R] A) :
    wedge (φ₁ - φ₂) ψ = wedge φ₁ ψ - wedge φ₂ ψ := pairedWedge_sub_left _ φ₁ φ₂ ψ

/-- Right subtraction compatibility of `AlternatingMap.wedge`. -/
@[simp] theorem wedge_sub_right {k l : ℕ} (φ : M [⋀^Fin k]→ₗ[R] A) (ψ₁ ψ₂ : M [⋀^Fin l]→ₗ[R] A) :
    wedge φ (ψ₁ - ψ₂) = wedge φ ψ₁ - wedge φ ψ₂ := pairedWedge_sub_right _ φ ψ₁ ψ₂

private theorem wedge_nsmul_right {k l : ℕ} (n : ℕ) (φ : M [⋀^Fin k]→ₗ[R] A)
    (ψ : M [⋀^Fin l]→ₗ[R] A) : wedge φ (n • ψ) = n • wedge φ ψ := by
  simpa only [wedgeBilin_apply] using _root_.map_nsmul (wedgeBilin R M A k l φ) n ψ

variable {M' : Type*} [AddCommMonoid M'] [Module R M'] in
/-- Pulling back `wedge φ ψ` along an `R`-linear map `g : M' →ₗ[R] M` pulls back both factors.
-/
@[simp]
theorem wedge_compLinearMap {k l : ℕ} (φ : M [⋀^Fin k]→ₗ[R] A) (ψ : M [⋀^Fin l]→ₗ[R] A)
    (g : M' →ₗ[R] M) :
    (wedge φ ψ).compLinearMap g = wedge (φ.compLinearMap g) (ψ.compLinearMap g) :=
  pairedWedge_compLinearMap _ φ ψ g

variable {B : Type*} [Ring B] [Algebra R B] in
/-- Pushing forward an exterior product along an `R`-algebra homomorphism `Φ : A →ₐ[R] B`
distributes over `AlternatingMap.wedge`. -/
@[simp]
theorem algHom_compAlternatingMap_wedge {k l : ℕ} (Φ : A →ₐ[R] B)
    (φ : M [⋀^Fin k]→ₗ[R] A) (ψ : M [⋀^Fin l]→ₗ[R] A) :
    Φ.toLinearMap.compAlternatingMap (wedge φ ψ) =
      wedge (Φ.toLinearMap.compAlternatingMap φ) (Φ.toLinearMap.compAlternatingMap ψ) :=
  compAlternatingMap_pairedWedge (LinearMap.mul R A) (LinearMap.mul R B)
    Φ.toLinearMap Φ.toLinearMap Φ.toLinearMap (fun x y ↦ map_mul Φ x y) φ ψ

variable {B : Type*} [Ring B] [Algebra R B] in
/-- Pushing forward `AlternatingMap.unitForm R M A` along an `R`-algebra homomorphism `Φ` yields
`AlternatingMap.unitForm R M B`. -/
@[simp]
theorem algHom_compAlternatingMap_unitForm (Φ : A →ₐ[R] B) :
    Φ.toLinearMap.compAlternatingMap (unitForm R M A) = unitForm R M B := by
  ext; simp [map_one]

/-- Pointwise evaluation of `wedge φ ψ` when `ψ` has degree `0`. -/
theorem wedge_zero_deg_right_apply {k : ℕ} (φ : M [⋀^Fin k]→ₗ[R] A) (ψ : M [⋀^Fin 0]→ₗ[R] A)
    (v : Fin k → M) : wedge φ ψ v = φ v * ψ 0 := pairedWedge_zero_deg_right_apply _ φ ψ v

/-- Pointwise evaluation of `wedge φ ψ` when `φ` has degree `0`. -/
@[simp] theorem wedge_zero_deg_left_apply {l : ℕ} (φ : M [⋀^Fin 0]→ₗ[R] A)
    (ψ : M [⋀^Fin l]→ₗ[R] A) (v : Fin (0 + l) → M) : wedge φ ψ v = φ 0 * ψ (v ∘ Fin.natAdd 0) :=
  pairedWedge_zero_deg_left_apply _ φ ψ v

/-- Characteristic-free evaluation of the exterior product of two `1`-forms on `![x, y]`. -/
@[simp] theorem wedge_one_one_apply (φ ψ : M [⋀^Fin 1]→ₗ[R] A) (x y : M) :
    wedge φ ψ ![x, y] = φ ![x] * ψ ![y] - φ ![y] * ψ ![x] := pairedWedge_one_one_apply _ φ ψ x y

/-- Interior contraction graded Leibniz rule for `AlternatingMap.wedge`. -/
theorem curryLeft_wedge {k l : ℕ} (φ : M [⋀^Fin (k + 1)]→ₗ[R] A) (ψ : M [⋀^Fin (l + 1)]→ₗ[R] A)
    (x : M) :
    (wedge φ ψ).curryLeft x =
      (wedge (φ.curryLeft x) ψ).domDomCongr (finCongr (by omega)) +
        (-1 : ℤ) ^ (k + 1) • wedge φ (ψ.curryLeft x) :=
  curryLeft_pairedWedge _ φ ψ x

/-- Explicit three-argument evaluation of `wedge α ω ![b, c, d]` for a `1`-form `α` and a `2`-form
`ω` over any associative `R`-algebra `A`. -/
theorem wedge_one_two_apply (α : M [⋀^Fin 1]→ₗ[R] A) (ω : M [⋀^Fin 2]→ₗ[R] A) (b c d : M) :
    wedge α ω ![b, c, d] = α ![b] * ω ![c, d] - α ![c] * ω ![b, d] + α ![d] * ω ![b, c] := by
  have h := congr($(curryLeft_wedge α ω b) ![c, d])
  simp only [curryLeft_apply_apply, add_apply, domDomCongr_apply, wedge_zero_deg_left_apply,
    zero_add, pow_one, neg_one_smul, neg_apply, wedge_one_one_apply] at h
  have h0 : α (Matrix.vecCons b 0) = α ![b] :=
    congrArg α (funext fun i ↦ by fin_cases i; rfl)
  have hcd : (![c, d] ∘ ⇑(finCongr (show 0 + 2 = 1 + 1 by omega))) ∘ Fin.natAdd 0 = ![c, d] := by
    ext i; fin_cases i <;> rfl
  have hbd : Matrix.vecCons b ![d] = ![b, d] := by rfl
  have hbc : Matrix.vecCons b ![c] = ![b, c] := by rfl
  rw [h0, hcd, hbd, hbc] at h
  change wedge α ω ![b, c, d] = _ at h
  rw [h]
  abel

/-- Right unitality of `AlternatingMap.unitForm` for `AlternatingMap.wedge`. -/
@[simp] theorem wedge_unitForm {k : ℕ} (φ : M [⋀^Fin k]→ₗ[R] A) :
    wedge φ (unitForm R M A) = φ := by ext v; simp [wedge_def]

/-- Left unitality of `AlternatingMap.unitForm` for `AlternatingMap.wedge` up to
`finCongr (Nat.zero_add k)`. -/
theorem unitForm_wedge {k : ℕ} (φ : M [⋀^Fin k]→ₗ[R] A) :
    (wedge (unitForm R M A) φ).domDomCongr (finCongr (Nat.zero_add k)) = φ := by
  ext v; simp only [domDomCongr_apply, wedge_zero_deg_left_apply, unitForm_apply, one_mul]
  exact congrArg φ (funext fun i ↦ congrArg v (Fin.ext (by simp)))

/-- **Associativity of algebra-valued exterior multiplication.** -/
theorem wedge_assoc {k l m : ℕ} (φ : M [⋀^Fin k]→ₗ[R] A) (ψ : M [⋀^Fin l]→ₗ[R] A)
    (χ : M [⋀^Fin m]→ₗ[R] A) :
    (wedge (wedge φ ψ) χ).domDomCongr (finCongr (Nat.add_assoc k l m)) =
      wedge φ (wedge ψ χ) :=
  pairedWedge_assoc (LinearMap.mul R A) (LinearMap.mul R A) (LinearMap.mul R A) (LinearMap.mul R A)
    mul_assoc φ ψ χ

/-- Iterated `m`-th exterior power `φ^{∧ m} : M [⋀^Fin (k * m)]→ₗ[R] A` of `φ : M [⋀^Fin k]→ₗ[R] A`,
defined recursively by `φ^{∧ 0} = unitForm R M A` and `φ^{∧ (m + 1)} = φ ∧ φ^{∧ m}`. -/
def wedgePow {k : ℕ} (φ : M [⋀^Fin k]→ₗ[R] A) : (m : ℕ) → M [⋀^Fin (k * m)]→ₗ[R] A
  | 0 => unitForm R M A
  | m + 1 => (wedge φ (wedgePow φ m)).domDomCongr (finCongr (show k + k * m = k * (m + 1) by ring))

/-- Base case `m = 0` of `AlternatingMap.wedgePow`: the `0`-th exterior power is
`AlternatingMap.unitForm R M A`. -/
@[simp, grind =]
theorem wedgePow_zero {k : ℕ} (φ : M [⋀^Fin k]→ₗ[R] A) :
    wedgePow φ 0 = unitForm R M A := by rfl

/-- Inductive step of `AlternatingMap.wedgePow`: the `(m + 1)`-th exterior power is
`wedge φ (wedgePow φ m)` reindexed along `finCongr`. -/
@[simp]
theorem wedgePow_succ {k : ℕ} (φ : M [⋀^Fin k]→ₗ[R] A) (m : ℕ) :
    wedgePow φ (m + 1) =
      (wedge φ (wedgePow φ m)).domDomCongr
        (finCongr (show k + k * m = k * (m + 1) by ring)) := by rfl

/-- In exponent `1`, `wedgePow φ 1` recovers `φ` along `finCongr (Nat.mul_one k)`. -/
theorem wedgePow_one {k : ℕ} (φ : M [⋀^Fin k]→ₗ[R] A) :
    (wedgePow φ 1).domDomCongr (finCongr (Nat.mul_one k)) = φ := by
  ext v
  simp only [wedgePow_succ, wedgePow_zero, domDomCongr_apply, wedge_unitForm]
  exact congrArg φ (funext fun i ↦ congrArg v (Fin.ext (by simp)))

end AssocAlgebra

/-! ### Commutative algebra laws and noncommutative sharpness witness -/

section CommAlgebra

variable {R M A : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [CommRing A] [Algebra R A]

/-- Over a commutative `R`-algebra `A`, `AlternatingMap.wedge` is `A`-linear in its left factor.
-/
@[simp]
theorem wedge_smul_algebra_left {k l : ℕ} (a : A) (φ : M [⋀^Fin k]→ₗ[R] A)
    (ψ : M [⋀^Fin l]→ₗ[R] A) : wedge (a • φ) ψ = a • wedge φ ψ := by
  have h := compAlternatingMap_pairedWedge (LinearMap.mul R A) (LinearMap.mul R A)
    (LinearMap.mul R A a) LinearMap.id (LinearMap.mul R A a)
    (fun x y ↦ (mul_assoc a x y).symm) φ ψ
  have h1 : (LinearMap.mul R A a).compAlternatingMap φ = a • φ := by ext; rfl
  have h2 : LinearMap.id.compAlternatingMap ψ = ψ := by rfl
  have h3 : (LinearMap.mul R A a).compAlternatingMap (wedge φ ψ) = a • wedge φ ψ := by ext; rfl
  rw [← wedge_def, h1, h2, h3] at h
  exact h.symm

/-- Over a commutative `R`-algebra `A`, `AlternatingMap.wedge` is `A`-linear in its right factor.
-/
@[simp]
theorem wedge_smul_algebra_right {k l : ℕ} (a : A) (φ : M [⋀^Fin k]→ₗ[R] A)
    (ψ : M [⋀^Fin l]→ₗ[R] A) : wedge φ (a • ψ) = a • wedge φ ψ := by
  have h := compAlternatingMap_pairedWedge (LinearMap.mul R A) (LinearMap.mul R A)
    LinearMap.id (LinearMap.mul R A a) (LinearMap.mul R A a)
    (fun x y ↦ mul_left_comm a x y) φ ψ
  have h1 : LinearMap.id.compAlternatingMap φ = φ := by rfl
  have h2 : (LinearMap.mul R A a).compAlternatingMap ψ = a • ψ := by ext; rfl
  have h3 : (LinearMap.mul R A a).compAlternatingMap (wedge φ ψ) = a • wedge φ ψ := by ext; rfl
  rw [← wedge_def, h1, h2, h3] at h
  exact h.symm

/-- **Koszul graded commutativity of exterior multiplication** over a commutative `R`-algebra `A`.
-/
theorem wedge_comm {k l : ℕ} (φ : M [⋀^Fin k]→ₗ[R] A) (ψ : M [⋀^Fin l]→ₗ[R] A) :
    (wedge ψ φ).domDomCongr (finCongr (Nat.add_comm l k)) =
      (-1 : ℤ) ^ (k * l) • wedge φ ψ :=
  pairedWedge_comm_of_symm mul_comm φ ψ

/-- **Characteristic-free square-zero law for `1`-forms.** Over any commutative `R`-algebra `A`,
every `1`-form `α : M [⋀^Fin 1]→ₗ[R] A` satisfies `wedge α α = 0` without dividing by `2`. -/
@[simp]
theorem wedge_self_one (α : M [⋀^Fin 1]→ₗ[R] A) : wedge α α = 0 := by
  apply curryLeft_injective
  ext x u
  have hu : Matrix.vecCons x u = ![x, u 0] := by ext i; fin_cases i <;> rfl
  rw [curryLeft_apply_apply, hu, wedge_one_one_apply, mul_comm, sub_self]
  rfl

end CommAlgebra
section NoncommWitness

/-- The `1`-form `α(u₁, u₂) = u₁ E₀₁ + u₂ E₁₀` on `ℤ × ℤ` valued in the noncommutative matrix
algebra `Matrix (Fin 2) (Fin 2) ℤ`. -/
def matrixTwoNoncommOneForm : (ℤ × ℤ) [⋀^Fin 1]→ₗ[ℤ] Matrix (Fin 2) (Fin 2) ℤ :=
  ofSubsingleton ℤ (ℤ × ℤ) (Matrix (Fin 2) (Fin 2) ℤ) (0 : Fin 1)
    { toFun u := u.1 • Matrix.single 0 1 1 + u.2 • Matrix.single 1 0 1
      map_add' u v := by simp [add_smul]; abel
      map_smul' c u := by simp [mul_smul, smul_add] }

/-- Unfolding of `AlternatingMap.matrixTwoNoncommOneForm` via `AlternatingMap.ofSubsingleton`. -/
theorem matrixTwoNoncommOneForm_def :
    matrixTwoNoncommOneForm =
      ofSubsingleton ℤ (ℤ × ℤ) (Matrix (Fin 2) (Fin 2) ℤ) (0 : Fin 1)
        { toFun u := u.1 • Matrix.single 0 1 1 + u.2 • Matrix.single 1 0 1
          map_add' u v := by simp [add_smul]; abel
          map_smul' c u := by simp [mul_smul, smul_add] } := by rfl

/-- Evaluation formula for `AlternatingMap.matrixTwoNoncommOneForm`. -/
@[simp, grind =] theorem matrixTwoNoncommOneForm_apply (v : Fin 1 → ℤ × ℤ) :
    matrixTwoNoncommOneForm v =
      (v 0).1 • Matrix.single 0 1 1 + (v 0).2 • Matrix.single 1 0 1 := by rfl

/-- Evaluating `wedge matrixTwoNoncommOneForm matrixTwoNoncommOneForm` on `![(1, 0), (0, 1)]`
produces the nonzero commutator `E₀₀ - E₁₁`. -/
theorem wedge_self_matrixTwoNoncommOneForm_apply :
    wedge matrixTwoNoncommOneForm matrixTwoNoncommOneForm ![(1, 0), (0, 1)] =
      Matrix.single 0 0 1 - Matrix.single 1 1 1 := by
  rw [wedge_one_one_apply]; simp

/-- Sharpness witness for `AlternatingMap.wedge_self_one`: over the noncommutative ring
`Matrix (Fin 2) (Fin 2) ℤ`, there exists a `1`-form `α` with `wedge α α ≠ 0`. -/
theorem exists_one_form_wedge_self_ne_zero :
    ∃ α : (ℤ × ℤ) [⋀^Fin 1]→ₗ[ℤ] Matrix (Fin 2) (Fin 2) ℤ, wedge α α ≠ 0 := by
  refine ⟨matrixTwoNoncommOneForm, fun h ↦ ?_⟩
  have heval := congr($h ![(1, 0), (0, 1)] 0 0)
  rw [wedge_self_matrixTwoNoncommOneForm_apply] at heval
  simp at heval

end NoncommWitness
/-! ### Characteristic-free divided exterior powers of 2-forms -/

section DividedPower

variable {R M A : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [CommRing A] [Algebra R A]

private theorem wedge_domDomCongr_finCongr_left {a b l : ℕ} (h : a = b)
    (φ : M [⋀^Fin a]→ₗ[R] A) (ψ : M [⋀^Fin l]→ₗ[R] A) :
    wedge (φ.domDomCongr (finCongr h)) ψ =
      (wedge φ ψ).domDomCongr (finCongr (by omega)) :=
  pairedWedge_domDomCongr_finCongr_left h (LinearMap.mul R A) φ ψ

private theorem wedge_domDomCongr_finCongr_right {k a b : ℕ} (h : a = b)
    (φ : M [⋀^Fin k]→ₗ[R] A) (ψ : M [⋀^Fin a]→ₗ[R] A) :
    wedge φ (ψ.domDomCongr (finCongr h)) =
      (wedge φ ψ).domDomCongr (finCongr (by omega)) :=
  pairedWedge_domDomCongr_finCongr_right h (LinearMap.mul R A) φ ψ

private theorem wedge_comm_one_even {m : ℕ} (α : M [⋀^Fin 1]→ₗ[R] A)
    (γ : M [⋀^Fin (2 * m)]→ₗ[R] A) :
    (wedge α γ).domDomCongr (finCongr (Nat.add_comm 1 (2 * m))) = wedge γ α := by
  have h := wedge_comm γ α
  have hpow : (-1 : ℤ) ^ ((2 * m) * 1) = 1 := by
    rw [mul_one, pow_mul]; simp
  rwa [hpow, one_smul] at h

private def dividedPowStepLinear (ω : M [⋀^Fin 2]→ₗ[R] A) {k : ℕ} (γ : M [⋀^Fin k]→ₗ[R] A) :
    M →ₗ[R] M [⋀^Fin (k + 1)]→ₗ[R] A :=
  (domDomCongrₗ R (finCongr (Nat.add_comm 1 k))).comp
    ((wedgeBilin R M A 1 k).flip γ ∘ₗ ω.curryLeft)

private theorem dividedPowStepLinear_apply (ω : M [⋀^Fin 2]→ₗ[R] A) {k : ℕ}
    (γ : M [⋀^Fin k]→ₗ[R] A) (x : M) :
    dividedPowStepLinear ω γ x =
      (wedge (ω.curryLeft x) γ).domDomCongr (finCongr (Nat.add_comm 1 k)) := by
  simp [dividedPowStepLinear]

private theorem dividedPowStepLinear_mem_squareZero (ω : M [⋀^Fin 2]→ₗ[R] A) {n : ℕ}
    (prev : M [⋀^Fin (2 * n)]→ₗ[R] A) (γ : M [⋀^Fin (2 * (n + 1))]→ₗ[R] A)
    (hγ : ∀ x : M, γ.curryLeft x =
      (wedge (ω.curryLeft x) prev).domDomCongr (finCongr (Nat.add_comm 1 (2 * n)))) :
    dividedPowStepLinear ω γ ∈ squareZeroCurrySubmodule R M A R (2 * (n + 1)) := by
  rw [mem_squareZeroCurrySubmodule_iff]
  intro x
  rw [dividedPowStepLinear_apply, curryLeft_domDomCongr_finCongr,
    curryLeft_wedge (ω.curryLeft x) γ x, ω.curryLeft_same x]
  simp only [wedge_zero_left, domDomCongr_zero, zero_add, pow_one, neg_one_smul]
  have hneg {a b : ℕ} (hab : a = b) (η : M [⋀^Fin a]→ₗ[R] A) :
      (-η).domDomCongr (finCongr hab) = -(η.domDomCongr (finCongr hab)) := by subst hab; rfl
  rw [hneg, neg_eq_zero, hγ x, wedge_domDomCongr_finCongr_right]
  have hassoc := congrArg (domDomCongr (finCongr (show 1 + (1 + 2 * n) = 2 * (n + 1) by omega)))
    (wedge_assoc (ω.curryLeft x) (ω.curryLeft x) prev).symm
  rw [domDomCongr_finCongr_trans, wedge_self_one, wedge_zero_left, domDomCongr_zero] at hassoc
  exact hassoc

private def dividedPowPair (ω : M [⋀^Fin 2]→ₗ[R] A) :
    (m : ℕ) → Σ' (γ₀ : M [⋀^Fin (2 * m)]→ₗ[R] A) (γ₁ : M [⋀^Fin (2 * (m + 1))]→ₗ[R] A),
      ∀ x : M, γ₁.curryLeft x =
        (wedge (ω.curryLeft x) γ₀).domDomCongr (finCongr (Nat.add_comm 1 (2 * m)))
  | 0 => ⟨unitForm R M A, ω, fun x ↦ by simp⟩
  | n + 1 =>
    let ⟨prev, γ, hγ⟩ := dividedPowPair ω n
    let g : squareZeroCurrySubmodule R M A R (2 * (n + 1)) :=
      ⟨dividedPowStepLinear ω γ, dividedPowStepLinear_mem_squareZero ω prev γ hγ⟩
    let γ' : M [⋀^Fin (2 * (n + 2))]→ₗ[R] A :=
      (curryLeftSubmoduleEquiv R M A R (2 * (n + 1))).symm g
    ⟨γ, γ', fun x ↦ by
      have hx := congrArg Subtype.val
        ((curryLeftSubmoduleEquiv R M A R (2 * (n + 1))).apply_symm_apply g)
      exact (congr($hx x)).trans (dividedPowStepLinear_apply ω γ x)⟩

/-- **Characteristic-free divided exterior power** `γ_m(ω) : M [⋀^Fin (2 * m)]→ₗ[R] A` of a
`2`-form `ω` valued in a commutative `R`-algebra `A`, defined inductively via
`AlternatingMap.curryLeftSubmoduleEquiv` without dividing by `m!`. -/
def dividedPow (ω : M [⋀^Fin 2]→ₗ[R] A) (m : ℕ) : M [⋀^Fin (2 * m)]→ₗ[R] A :=
  (dividedPowPair ω m).1

/-- Base case `m = 0` of `AlternatingMap.dividedPow`: `dividedPow ω 0 = unitForm R M A`. -/
@[simp, grind =]
theorem dividedPow_zero (ω : M [⋀^Fin 2]→ₗ[R] A) :
    dividedPow ω 0 = unitForm R M A := by rfl

/-- Degree-one evaluation of `AlternatingMap.dividedPow`: `dividedPow ω 1 = ω`. -/
@[simp, grind =]
theorem dividedPow_one (ω : M [⋀^Fin 2]→ₗ[R] A) :
    dividedPow ω 1 = ω := by rfl

/-- **Fundamental interior-contraction recurrence** `ι_x(γ_{m+1}(ω)) = (ι_x ω) ∧ γ_m(ω)` for all
`m : ℕ` and `x : M`. -/
@[simp]
theorem curryLeft_dividedPow_succ (ω : M [⋀^Fin 2]→ₗ[R] A) (m : ℕ) (x : M) :
    (dividedPow ω (m + 1)).curryLeft x =
      (wedge (ω.curryLeft x) (dividedPow ω m)).domDomCongr (finCongr (Nat.add_comm 1 (2 * m))) :=
  (dividedPowPair ω m).2.2 x

/-- Explicit inductive step of `AlternatingMap.dividedPow` at `m + 2` via
`AlternatingMap.curryLeftSubmoduleEquiv`. -/
theorem dividedPow_succ_succ (ω : M [⋀^Fin 2]→ₗ[R] A) (m : ℕ)
    (hg : ((domDomCongrₗ R (finCongr (Nat.add_comm 1 (2 * (m + 1))))).comp
        ((wedgeBilin R M A 1 (2 * (m + 1))).flip (dividedPow ω (m + 1)) ∘ₗ ω.curryLeft)) ∈
      squareZeroCurrySubmodule R M A R (2 * (m + 1))) :
    dividedPow ω (m + 2) =
      (curryLeftSubmoduleEquiv R M A R (2 * (m + 1))).symm
        ⟨(domDomCongrₗ R (finCongr (Nat.add_comm 1 (2 * (m + 1))))).comp
          ((wedgeBilin R M A 1 (2 * (m + 1))).flip (dividedPow ω (m + 1)) ∘ₗ ω.curryLeft), hg⟩ := by
  apply (curryLeftSubmoduleEquiv R M A R (2 * (m + 1))).injective
  rw [LinearEquiv.apply_symm_apply]
  ext x v
  simp [coe_curryLeftSubmoduleEquiv_apply, curryLeft_dividedPow_succ]

private theorem dividedPow_congr_deg (ω : M [⋀^Fin 2]→ₗ[R] A) {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    dividedPow ω m₁ = (dividedPow ω m₂).domDomCongr (finCongr (by omega)) := by subst h; rfl

/-- **Explicit four-argument Pfaffian formula** for the second divided exterior power `γ_2(ω)` on
`![a, b, c, d]`. -/
theorem dividedPow_two_apply (ω : M [⋀^Fin 2]→ₗ[R] A) (a b c d : M) :
    dividedPow ω 2 ![a, b, c, d] =
      ω ![a, b] * ω ![c, d] - ω ![a, c] * ω ![b, d] + ω ![a, d] * ω ![b, c] := by
  have h := congr($(curryLeft_dividedPow_succ ω 1 a) ![b, c, d])
  simp only [curryLeft_apply_apply, dividedPow_one, domDomCongr_apply] at h
  have hbcd : ![b, c, d] ∘ ⇑(finCongr (Nat.add_comm 1 2)) = ![b, c, d] := by
    ext i; fin_cases i <;> rfl
  rw [hbcd, wedge_one_two_apply] at h
  exact h

/-- Over any commutative `R`-algebra `A`, `ω ∧ ω = 2 • γ_2(ω)`. -/
theorem wedge_self_two (ω : M [⋀^Fin 2]→ₗ[R] A) :
    wedge ω ω = 2 • dividedPow ω 2 := by
  apply curryLeft_injective
  ext x : 1
  have hcomm := wedge_comm_one_even (m := 1) (ω.curryLeft x) ω
  have hrhs : (2 • dividedPow ω 2).curryLeft x = 2 • (dividedPow ω 2).curryLeft x := by ext; rfl
  have hpow : (-1 : ℤ) ^ (1 + 1) = 1 := by rfl
  rw [curryLeft_wedge, hpow, one_smul, hrhs, curryLeft_dividedPow_succ, dividedPow_one, ← hcomm,
    two_smul]

/-! ### Divided-power product, factorial comparison, binomial expansion, and naturality -/

/-- **Divided-power multiplication law.** For every `2`-form `ω` valued in a commutative
`R`-algebra `A` and all `p, q : ℕ`, `γ_p(ω) ∧ γ_q(ω) = C(p + q, p) • γ_{p+q}(ω)`. -/
theorem wedge_dividedPow (ω : M [⋀^Fin 2]→ₗ[R] A) (p q : ℕ) :
    (wedge (dividedPow ω p) (dividedPow ω q)).domDomCongr (finCongr (by omega)) =
      (p + q).choose p • dividedPow ω (p + q) := by
  suffices h : ∀ (n : ℕ) {a b : ℕ}, a + b = n →
      (wedge (dividedPow ω a) (dividedPow ω b)).domDomCongr (finCongr (by omega)) =
        (a + b).choose a • dividedPow ω (a + b) from
    h (p + q) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hab
    cases a with
    | zero =>
      simp only [dividedPow_zero, Nat.choose_zero_right, one_smul]
      rw [dividedPow_congr_deg ω (Nat.zero_add b)]
      apply (domDomCongrEquiv (finCongr (show 2 * (0 + b) = 2 * b by omega))).injective
      change ((wedge (unitForm R M A) (dividedPow ω b)).domDomCongr (finCongr _)).domDomCongr
          (finCongr _) =
        ((dividedPow ω b).domDomCongr (finCongr _)).domDomCongr (finCongr _)
      rw [domDomCongr_finCongr_trans, domDomCongr_finCongr_trans, finCongr_refl, domDomCongr_refl,
        unitForm_wedge]
    | succ a =>
      cases b with
      | zero =>
        simp [dividedPow_zero]
      | succ b =>
        have ih1 := ih (a + (b + 1)) (by omega) (a := a) (b := b + 1) rfl
        have ih2 := ih ((a + 1) + b) (by omega) (a := a + 1) (b := b) rfl
        have heq1 : a + (b + 1) = a + b + 1 := by omega
        have heq2 : (a + 1) + b = a + b + 1 := by omega
        apply curryLeft_injective
        ext x : 1
        have hsum_eq : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
        have hrhs :
            (((a + 1 + (b + 1)).choose (a + 1)) • dividedPow ω (a + 1 + (b + 1))).curryLeft x =
            ((a + 1 + (b + 1)).choose (a + 1)) •
              ((wedge (ω.curryLeft x) (dividedPow ω (a + b + 1))).domDomCongr
                (finCongr (show 1 + 2 * (a + b + 1) = 2 * ((a + 1) + b) + 1 by omega))) := by
          rw [← curryLeftLinearMap_apply, _root_.map_nsmul, curryLeftLinearMap_apply,
            LinearMap.smul_apply, dividedPow_congr_deg ω hsum_eq,
            curryLeft_domDomCongr_finCongr, curryLeft_dividedPow_succ,
            domDomCongr_finCongr_trans]
        have hpow : (-1 : ℤ) ^ (2 * a + 1 + 1) = 1 := by
          rw [show 2 * a + 1 + 1 = 2 * (a + 1) by omega, pow_mul]; simp
        rw [curryLeft_domDomCongr_finCongr,
          curryLeft_wedge (dividedPow ω (a + 1)) (dividedPow ω (b + 1)) x,
          show (-1 : ℤ) ^ (Nat.mul 2 a + 1 + 1) = 1 from hpow, one_smul,
          domDomCongr_add, domDomCongr_finCongr_trans, curryLeft_dividedPow_succ,
          curryLeft_dividedPow_succ]
        have ht1 :
            ((wedge ((wedge (ω.curryLeft x) (dividedPow ω a)).domDomCongr
              (finCongr (Nat.add_comm 1 (2 * a)))) (dividedPow ω (b + 1))).domDomCongr
                (finCongr (show (2 * a + 1) + 2 * (b + 1) = 2 * ((a + 1) + b) + 1 by omega))) =
            (a + (b + 1)).choose a •
              (wedge (ω.curryLeft x) (dividedPow ω (a + (b + 1)))).domDomCongr
                (finCongr (show 1 + 2 * (a + (b + 1)) = 2 * ((a + 1) + b) + 1 by omega)) := by
          rw [wedge_domDomCongr_finCongr_left, domDomCongr_finCongr_trans]
          have hassoc := congrArg
            (domDomCongr (finCongr
              (show 1 + (2 * a + 2 * (b + 1)) = 2 * ((a + 1) + b) + 1 by omega)))
            (wedge_assoc (ω.curryLeft x) (dividedPow ω a) (dividedPow ω (b + 1)))
          rw [domDomCongr_finCongr_trans] at hassoc
          have hih := congrArg
            (fun η ↦ (wedge (ω.curryLeft x) η).domDomCongr
              (finCongr (show 1 + 2 * (a + (b + 1)) = 2 * ((a + 1) + b) + 1 by omega))) ih1
          rw [wedge_domDomCongr_finCongr_right, domDomCongr_finCongr_trans, wedge_nsmul_right,
            domDomCongr_smul] at hih
          exact hassoc.trans hih
        have ht2 :
            (wedge (dividedPow ω (a + 1))
              ((wedge (ω.curryLeft x) (dividedPow ω b)).domDomCongr
                (finCongr (Nat.add_comm 1 (2 * b))))).domDomCongr
              (finCongr (show 2 * (a + 1) + (2 * b + 1) = 2 * ((a + 1) + b) + 1 by omega)) =
            ((a + 1) + b).choose (a + 1) •
              (wedge (ω.curryLeft x) (dividedPow ω ((a + 1) + b))).domDomCongr
                (finCongr (show 1 + 2 * ((a + 1) + b) = 2 * ((a + 1) + b) + 1 by omega)) := by
          rw [wedge_domDomCongr_finCongr_right, domDomCongr_finCongr_trans]
          have hassoc1 := (congrArg
            (domDomCongr (finCongr
              (show 2 * (a + 1) + (1 + 2 * b) = 2 * ((a + 1) + b) + 1 by omega)))
            (wedge_assoc (dividedPow ω (a + 1)) (ω.curryLeft x) (dividedPow ω b))).symm
          rw [domDomCongr_finCongr_trans, ← wedge_comm_one_even (ω.curryLeft x)
            (dividedPow ω (a + 1)), wedge_domDomCongr_finCongr_left,
            domDomCongr_finCongr_trans] at hassoc1
          have hassoc2 := congrArg
            (domDomCongr (finCongr
              (show 1 + (2 * (a + 1) + 2 * b) = 2 * ((a + 1) + b) + 1 by omega)))
            (wedge_assoc (ω.curryLeft x) (dividedPow ω (a + 1)) (dividedPow ω b))
          rw [domDomCongr_finCongr_trans] at hassoc2
          have hih := congrArg
            (fun η ↦ (wedge (ω.curryLeft x) η).domDomCongr
              (finCongr (show 1 + 2 * ((a + 1) + b) = 2 * ((a + 1) + b) + 1 by omega))) ih2
          rw [wedge_domDomCongr_finCongr_right, domDomCongr_finCongr_trans, wedge_nsmul_right,
            domDomCongr_smul] at hih
          exact hassoc1.trans (hassoc2.trans hih)
        rw [ht1, ht2, hrhs]
        clear ht1 ht2 hrhs ih1 ih2 ih hab
        rw [dividedPow_congr_deg ω heq1, dividedPow_congr_deg ω heq2,
          wedge_domDomCongr_finCongr_right, wedge_domDomCongr_finCongr_right,
          domDomCongr_finCongr_trans, domDomCongr_finCongr_trans, ← add_smul]
        congr 1
        rw [heq1, heq2, hsum_eq, Nat.choose_succ_succ (a + b + 1) a]

/-- **Factorial comparison.** For every `2`-form `ω` valued in a commutative `R`-algebra `A` and
all `m : ℕ`, `ω^{∧ m} = m! • γ_m(ω)`. -/
theorem wedgePow_two_eq_factorial_smul_dividedPow (ω : M [⋀^Fin 2]→ₗ[R] A) (m : ℕ) :
    wedgePow ω m = m.factorial • dividedPow ω m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [wedgePow_succ, ih, wedge_nsmul_right, domDomCongr_smul]
    have hprod := wedge_dividedPow ω 1 m
    rw [dividedPow_one] at hprod
    have h1m : 1 + m = m + 1 := Nat.add_comm 1 m
    have hprod' :
        (wedge ω (dividedPow ω m)).domDomCongr (finCongr (show 2 + 2 * m = 2 * (m + 1) by ring)) =
          (m + 1) • dividedPow ω (m + 1) := by
      rw [dividedPow_congr_deg ω h1m] at hprod
      have h := congrArg (domDomCongr (finCongr (show 2 * (1 + m) = 2 * (m + 1) by omega))) hprod
      rw [domDomCongr_finCongr_trans, domDomCongr_smul, domDomCongr_finCongr_trans,
        finCongr_refl, domDomCongr_refl] at h
      rw [h]
      congr 1
      rw [h1m, Nat.choose_one_right]
    rw [hprod', smul_smul]
    congr 1
    rw [mul_comm, ← Nat.factorial_succ]

private def binomSummand (ω₁ ω₂ : M [⋀^Fin 2]→ₗ[R] A) (n : ℕ) (i : Fin (n + 1)) :
    M [⋀^Fin (2 * n)]→ₗ[R] A :=
  (wedge (dividedPow ω₁ i.val) (dividedPow ω₂ (n - i.val))).domDomCongr (finCongr (by omega))

private theorem curryLeft_binomSummand_zero (ω₁ ω₂ : M [⋀^Fin 2]→ₗ[R] A) (n : ℕ) (x : M) :
    (binomSummand ω₁ ω₂ (n + 1) 0).curryLeft x =
      (wedge (ω₂.curryLeft x) (binomSummand ω₁ ω₂ n 0)).domDomCongr
        (finCongr (Nat.add_comm 1 (2 * n))) := by
  have h0 : binomSummand ω₁ ω₂ (n + 1) 0 = dividedPow ω₂ (n + 1) := by
    simpa [binomSummand] using unitForm_wedge (dividedPow ω₂ (n + 1))
  have h0' : binomSummand ω₁ ω₂ n 0 = dividedPow ω₂ n := by
    simpa [binomSummand] using unitForm_wedge (dividedPow ω₂ n)
  rw [h0, h0', curryLeft_dividedPow_succ]

private theorem binomSummand_last (ω₁ ω₂ : M [⋀^Fin 2]→ₗ[R] A) (n : ℕ) :
    binomSummand ω₁ ω₂ n (Fin.last n) = dividedPow ω₁ n := by
  dsimp [binomSummand]
  rw [dividedPow_congr_deg ω₂ (Nat.sub_self n), wedge_domDomCongr_finCongr_right,
    domDomCongr_finCongr_trans, dividedPow_zero, wedge_unitForm, finCongr_refl, domDomCongr_refl]

private theorem curryLeft_binomSummand_last (ω₁ ω₂ : M [⋀^Fin 2]→ₗ[R] A) (n : ℕ) (x : M) :
    (binomSummand ω₁ ω₂ (n + 1) (Fin.last (n + 1))).curryLeft x =
      (wedge (ω₁.curryLeft x) (binomSummand ω₁ ω₂ n (Fin.last n))).domDomCongr
        (finCongr (Nat.add_comm 1 (2 * n))) := by
  rw [binomSummand_last, binomSummand_last, curryLeft_dividedPow_succ]

private theorem curryLeft_binomSummand_interior (ω₁ ω₂ : M [⋀^Fin 2]→ₗ[R] A) (n : ℕ)
    (j : Fin n) (x : M) :
    (binomSummand ω₁ ω₂ (n + 1) j.castSucc.succ).curryLeft x =
      (wedge (ω₁.curryLeft x) (binomSummand ω₁ ω₂ n j.castSucc)).domDomCongr
        (finCongr (Nat.add_comm 1 (2 * n))) +
      (wedge (ω₂.curryLeft x) (binomSummand ω₁ ω₂ n j.succ)).domDomCongr
        (finCongr (Nat.add_comm 1 (2 * n))) := by
  obtain ⟨q, hq⟩ : ∃ q, n - j.val = q + 1 := ⟨n - 1 - j.val, by omega⟩
  have hsub1 : n + 1 - (j.val + 1) = q + 1 := by omega
  have hsub2 : n - (j.val + 1) = q := by omega
  have hterm :
      binomSummand ω₁ ω₂ (n + 1) j.castSucc.succ =
        (wedge (dividedPow ω₁ (j.val + 1)) (dividedPow ω₂ (q + 1))).domDomCongr
          (finCongr (by omega)) := by
    dsimp [binomSummand]
    rw [dividedPow_congr_deg ω₂ hsub1, wedge_domDomCongr_finCongr_right,
      domDomCongr_finCongr_trans]
  have htermL :
      binomSummand ω₁ ω₂ n j.castSucc =
        (wedge (dividedPow ω₁ j.val) (dividedPow ω₂ (q + 1))).domDomCongr
          (finCongr (by omega)) := by
    dsimp [binomSummand]
    rw [dividedPow_congr_deg ω₂ hq, wedge_domDomCongr_finCongr_right,
      domDomCongr_finCongr_trans]
  have htermR :
      binomSummand ω₁ ω₂ n j.succ =
        (wedge (dividedPow ω₁ (j.val + 1)) (dividedPow ω₂ q)).domDomCongr
          (finCongr (by omega)) := by
    dsimp [binomSummand]
    rw [dividedPow_congr_deg ω₂ hsub2, wedge_domDomCongr_finCongr_right,
      domDomCongr_finCongr_trans]
  have hpow : (-1 : ℤ) ^ (2 * j.val + 1 + 1) = 1 := by
    rw [show 2 * j.val + 1 + 1 = 2 * (j.val + 1) by omega, pow_mul]; simp
  rw [hterm, htermL, htermR, curryLeft_domDomCongr_finCongr,
    curryLeft_wedge (dividedPow ω₁ (j.val + 1)) (dividedPow ω₂ (q + 1)) x,
    show (-1 : ℤ) ^ (Nat.mul 2 j.val + 1 + 1) = 1 from hpow, one_smul,
    domDomCongr_add, domDomCongr_finCongr_trans, curryLeft_dividedPow_succ,
    curryLeft_dividedPow_succ]
  congr 1
  · rw [wedge_domDomCongr_finCongr_left, wedge_domDomCongr_finCongr_right,
      domDomCongr_finCongr_trans, domDomCongr_finCongr_trans]
    have hassoc := congrArg
      (domDomCongr (finCongr (show 1 + (2 * j.val + 2 * (q + 1)) = 2 * n + 1 by omega)))
      (wedge_assoc (ω₁.curryLeft x) (dividedPow ω₁ j.val) (dividedPow ω₂ (q + 1)))
    rwa [domDomCongr_finCongr_trans] at hassoc
  · rw [wedge_domDomCongr_finCongr_right, wedge_domDomCongr_finCongr_right,
      domDomCongr_finCongr_trans, domDomCongr_finCongr_trans]
    have hassoc1 := (congrArg
      (domDomCongr (finCongr (show 2 * (j.val + 1) + (1 + 2 * q) = 2 * n + 1 by omega)))
      (wedge_assoc (dividedPow ω₁ (j.val + 1)) (ω₂.curryLeft x) (dividedPow ω₂ q))).symm
    rw [domDomCongr_finCongr_trans, ← wedge_comm_one_even (ω₂.curryLeft x)
      (dividedPow ω₁ (j.val + 1)), wedge_domDomCongr_finCongr_left,
      domDomCongr_finCongr_trans] at hassoc1
    have hassoc2 := congrArg
      (domDomCongr (finCongr (show 1 + (2 * (j.val + 1) + 2 * q) = 2 * n + 1 by omega)))
      (wedge_assoc (ω₂.curryLeft x) (dividedPow ω₁ (j.val + 1)) (dividedPow ω₂ q))
    rw [domDomCongr_finCongr_trans] at hassoc2
    exact hassoc1.trans hassoc2

/-- **Divided-power binomial identity** indexed over `Fin (m + 1)`. -/
theorem dividedPow_add (ω₁ ω₂ : M [⋀^Fin 2]→ₗ[R] A) (m : ℕ) :
    dividedPow (ω₁ + ω₂) m =
      ∑ i : Fin (m + 1),
        (wedge (dividedPow ω₁ i.val) (dividedPow ω₂ (m - i.val))).domDomCongr
          (finCongr (by omega)) := by
  change dividedPow (ω₁ + ω₂) m = ∑ i : Fin (m + 1), binomSummand ω₁ ω₂ m i
  induction m with
  | zero =>
    simp [binomSummand]
  | succ n ih =>
    apply curryLeft_injective
    ext x : 1
    have hsum_curry :
        (∑ i : Fin (n + 2), binomSummand ω₁ ω₂ (n + 1) i).curryLeft x =
          ∑ i : Fin (n + 2), (binomSummand ω₁ ω₂ (n + 1) i).curryLeft x := by
      ext v; simp
    have hw_sum (α : M [⋀^Fin 1]→ₗ[R] A) :
        (wedge α (∑ i : Fin (n + 1), binomSummand ω₁ ω₂ n i)).domDomCongr
          (finCongr (Nat.add_comm 1 (2 * n))) =
        ∑ i : Fin (n + 1),
          (wedge α (binomSummand ω₁ ω₂ n i)).domDomCongr (finCongr (Nat.add_comm 1 (2 * n))) := by
      ext v
      simp only [domDomCongr_apply, sum_apply, ← wedgeBilin_apply, map_sum]
    rw [curryLeft_dividedPow_succ, curryLeft_add, LinearMap.add_apply, ih, wedge_add_left,
      domDomCongr_add, hw_sum, hw_sum, hsum_curry]
    rw [Fin.sum_univ_succ (f := fun i : Fin (n + 2) ↦ (binomSummand ω₁ ω₂ (n + 1) i).curryLeft x),
      Fin.sum_univ_castSucc (f := fun k : Fin (n + 1) ↦
        (binomSummand ω₁ ω₂ (n + 1) k.succ).curryLeft x)]
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := by rfl
    rw [hlast, curryLeft_binomSummand_zero, curryLeft_binomSummand_last]
    simp only [curryLeft_binomSummand_interior, Finset.sum_add_distrib]
    rw [Fin.sum_univ_castSucc (f := fun i : Fin (n + 1) ↦
        (wedge (ω₁.curryLeft x) (binomSummand ω₁ ω₂ n i)).domDomCongr _),
      Fin.sum_univ_succ (f := fun i : Fin (n + 1) ↦
        (wedge (ω₂.curryLeft x) (binomSummand ω₁ ω₂ n i)).domDomCongr _)]
    abel

/-- **Divided-power binomial identity** indexed over `(Finset.antidiagonal m).attach`. -/
theorem dividedPow_add_antidiagonal (ω₁ ω₂ : M [⋀^Fin 2]→ₗ[R] A) (m : ℕ) :
    dividedPow (ω₁ + ω₂) m =
      ∑ pq ∈ (Finset.antidiagonal m).attach,
        (wedge (dividedPow ω₁ pq.val.1) (dividedPow ω₂ pq.val.2)).domDomCongr
          (finCongr (by have := Finset.mem_antidiagonal.mp pq.property; omega)) := by
  rw [dividedPow_add]
  refine Finset.sum_bij
    (fun (i : Fin (m + 1)) _ ↦ ⟨(i.val, m - i.val), Finset.mem_antidiagonal.mpr (by omega)⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun i j _ _ h ↦ Fin.ext (congrArg (Prod.fst ∘ Subtype.val) h))
    (fun ⟨⟨p, q⟩, hpq⟩ _ ↦
      ⟨⟨p, by have := Finset.mem_antidiagonal.mp hpq; omega⟩, Finset.mem_univ _,
        Subtype.ext (Prod.ext rfl (by have := Finset.mem_antidiagonal.mp hpq; dsimp; omega))⟩)
    fun _ _ ↦ rfl

/-- **Algebra-scalar homogeneity** `γ_m(a • ω) = a^m • γ_m(ω)` for `a : A`. -/
@[simp]
theorem dividedPow_smul_algebra (a : A) (ω : M [⋀^Fin 2]→ₗ[R] A) (m : ℕ) :
    dividedPow (a • ω) m = a ^ m • dividedPow ω m := by
  induction m with
  | zero => simp
  | succ m ih =>
    apply curryLeft_injective
    ext x : 1
    have hc1 : (a • ω).curryLeft x = a • ω.curryLeft x := by ext; rfl
    have hc2 : (a ^ (m + 1) • dividedPow ω (m + 1)).curryLeft x =
        a ^ (m + 1) • (dividedPow ω (m + 1)).curryLeft x := by ext; rfl
    rw [curryLeft_dividedPow_succ, hc1, ih, wedge_smul_algebra_left, wedge_smul_algebra_right,
      hc2, curryLeft_dividedPow_succ]
    ext v
    simp [pow_succ', mul_smul]

/-- **Base-ring scalar homogeneity** `γ_m(c • ω) = c^m • γ_m(ω)` for `c : R`. -/
@[simp]
theorem dividedPow_smul (c : R) (ω : M [⋀^Fin 2]→ₗ[R] A) (m : ℕ) :
    dividedPow (c • ω) m = c ^ m • dividedPow ω m := by
  induction m with
  | zero => simp
  | succ m ih =>
    apply curryLeft_injective
    ext x : 1
    have hc1 : (c • ω).curryLeft x = c • ω.curryLeft x := by ext; rfl
    have hc2 : (c ^ (m + 1) • dividedPow ω (m + 1)).curryLeft x =
        c ^ (m + 1) • (dividedPow ω (m + 1)).curryLeft x := by ext; rfl
    rw [curryLeft_dividedPow_succ, hc1, ih, wedge_smul_left, wedge_smul_right, hc2,
      curryLeft_dividedPow_succ]
    ext v
    simp [pow_succ', mul_smul]

/-- Vanishing of positive divided exterior powers on the zero `2`-form. -/
@[simp] theorem dividedPow_zero_form_succ (m : ℕ) :
    dividedPow (0 : M [⋀^Fin 2]→ₗ[R] A) (m + 1) = 0 := by
  simpa [zero_pow (Nat.succ_ne_zero m)] using
    dividedPow_smul_algebra (0 : A) (0 : M [⋀^Fin 2]→ₗ[R] A) (m + 1)

variable {M' : Type*} [AddCommMonoid M'] [Module R M'] in
/-- **Pullback naturality** of `AlternatingMap.dividedPow` along `g : M' →ₗ[R] M`. -/
@[simp]
theorem dividedPow_compLinearMap (ω : M [⋀^Fin 2]→ₗ[R] A) (g : M' →ₗ[R] M) (m : ℕ) :
    (dividedPow ω m).compLinearMap g = dividedPow (ω.compLinearMap g) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    apply curryLeft_injective
    ext x : 1
    have hc : ∀ {k : ℕ} (η : M [⋀^Fin (k + 1)]→ₗ[R] A),
        (η.compLinearMap g).curryLeft x = (η.curryLeft (g x)).compLinearMap g := by
      intro k η; ext v
      simp only [curryLeft_apply_apply, compLinearMap_apply]
      exact congrArg η (funext fun i ↦ by cases i using Fin.cases <;> rfl)
    have hd : ∀ {a b : ℕ} (h : a = b) (η : M [⋀^Fin a]→ₗ[R] A),
        (η.domDomCongr (finCongr h)).compLinearMap g =
          (η.compLinearMap g).domDomCongr (finCongr h) := by
      intro a b h η; subst h; rfl
    rw [hc, curryLeft_dividedPow_succ, hd, wedge_compLinearMap, ← hc, ih,
      curryLeft_dividedPow_succ]

variable {B : Type*} [CommRing B] [Algebra R B] in
/-- **Algebra-homomorphism functoriality** of `AlternatingMap.dividedPow` along `Φ : A →ₐ[R] B`. -/
@[simp]
theorem algHom_compAlternatingMap_dividedPow (Φ : A →ₐ[R] B) (ω : M [⋀^Fin 2]→ₗ[R] A) (m : ℕ) :
    Φ.toLinearMap.compAlternatingMap (dividedPow ω m) =
      dividedPow (Φ.toLinearMap.compAlternatingMap ω) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    apply curryLeft_injective
    ext x : 1
    have hd : ∀ {a b : ℕ} (h : a = b) (η : M [⋀^Fin a]→ₗ[R] A),
        Φ.toLinearMap.compAlternatingMap (η.domDomCongr (finCongr h)) =
          (Φ.toLinearMap.compAlternatingMap η).domDomCongr (finCongr h) := by
      intro a b h η; subst h; rfl
    rw [curryLeft_compAlternatingMap, curryLeft_dividedPow_succ, hd,
      algHom_compAlternatingMap_wedge, ← curryLeft_compAlternatingMap, ih,
      curryLeft_dividedPow_succ]

end DividedPower
end AlternatingMap

/-! ### Endomorphism derivation chain rule on divided exterior powers -/

namespace LinearMap

section DividedPowerDerivation

variable {R M A : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [CommRing A] [Algebra R A]

/-- **Endomorphism derivation chain rule** `D_f(γ_{m+1}(ω)) = (D_f ω) ∧ γ_m(ω)` for divided
exterior powers of a `2`-form `ω`. -/
theorem alternatingDerivation_dividedPow_succ (f : M →ₗ[R] M)
    (ω : M [⋀^Fin 2]→ₗ[R] A) (m : ℕ) :
    f.alternatingDerivation (AlternatingMap.dividedPow ω (m + 1)) =
      (AlternatingMap.wedge (f.alternatingDerivation ω)
        (AlternatingMap.dividedPow ω m)).domDomCongr (finCongr (Nat.add_comm 2 (2 * m))) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    apply AlternatingMap.curryLeft_injective
    ext x : 1
    have hdom {a b : ℕ} (hab : a = b) (η : M [⋀^Fin a]→ₗ[R] A) :
        f.alternatingDerivation (η.domDomCongr (finCongr hab)) =
          (f.alternatingDerivation η).domDomCongr (finCongr hab) := by subst hab; rfl
    have hwdomL {a b l : ℕ} (hab : a = b) (φ : M [⋀^Fin a]→ₗ[R] A) (ψ : M [⋀^Fin l]→ₗ[R] A) :
        AlternatingMap.wedge (φ.domDomCongr (finCongr hab)) ψ =
          (AlternatingMap.wedge φ ψ).domDomCongr (finCongr (by omega)) :=
      AlternatingMap.pairedWedge_domDomCongr_finCongr_left hab (LinearMap.mul R A) φ ψ
    have hwdomR {k a b : ℕ} (hab : a = b) (φ : M [⋀^Fin k]→ₗ[R] A) (ψ : M [⋀^Fin a]→ₗ[R] A) :
        AlternatingMap.wedge φ (ψ.domDomCongr (finCongr hab)) =
          (AlternatingMap.wedge φ ψ).domDomCongr (finCongr (by omega)) :=
      AlternatingMap.pairedWedge_domDomCongr_finCongr_right hab (LinearMap.mul R A) φ ψ
    rw [f.curryLeft_alternatingDerivation, AlternatingMap.curryLeft_dividedPow_succ,
      AlternatingMap.curryLeft_dividedPow_succ, hdom, AlternatingMap.wedge_def,
      f.alternatingDerivation_pairedWedge, ← AlternatingMap.wedge_def,
      ← AlternatingMap.wedge_def, AlternatingMap.domDomCongr_add, ih,
      AlternatingMap.curryLeft_domDomCongr_finCongr, AlternatingMap.curryLeft_wedge,
      AlternatingMap.curryLeft_dividedPow_succ]
    have hpow : (-1 : ℤ) ^ (1 + 1) = 1 := by rfl
    rw [hpow, one_smul, AlternatingMap.domDomCongr_add, AlternatingMap.domDomCongr_finCongr_trans,
      f.curryLeft_alternatingDerivation, AlternatingMap.wedge_add_left,
      AlternatingMap.domDomCongr_add]
    have hcomm :
        (AlternatingMap.wedge (ω.curryLeft x)
          ((AlternatingMap.wedge (f.alternatingDerivation ω)
            (AlternatingMap.dividedPow ω m)).domDomCongr
              (finCongr (Nat.add_comm 2 (2 * m))))).domDomCongr
          (finCongr (Nat.add_comm 1 (2 * (m + 1)))) =
        (AlternatingMap.wedge (f.alternatingDerivation ω)
          ((AlternatingMap.wedge (ω.curryLeft x) (AlternatingMap.dividedPow ω m)).domDomCongr
            (finCongr (Nat.add_comm 1 (2 * m))))).domDomCongr
          (finCongr (Nat.succ.inj (Nat.add_comm 2 (2 * (m + 1))))) := by
      rw [hwdomR, hwdomR, AlternatingMap.domDomCongr_finCongr_trans,
        AlternatingMap.domDomCongr_finCongr_trans]
      have ha1 := (congrArg
        (AlternatingMap.domDomCongr (finCongr (show 1 + (2 + 2 * m) = 2 * (m + 1) + 1 by omega)))
        (AlternatingMap.wedge_assoc (ω.curryLeft x) (f.alternatingDerivation ω)
          (AlternatingMap.dividedPow ω m))).symm
      have hc12 :
          AlternatingMap.wedge (ω.curryLeft x) (f.alternatingDerivation ω) =
          (AlternatingMap.wedge (f.alternatingDerivation ω) (ω.curryLeft x)).domDomCongr
            (finCongr (Nat.add_comm 2 1)) := by
        simpa using (AlternatingMap.wedge_comm (ω.curryLeft x) (f.alternatingDerivation ω)).symm
      rw [AlternatingMap.domDomCongr_finCongr_trans, hc12, hwdomL,
        AlternatingMap.domDomCongr_finCongr_trans] at ha1
      have ha2 := congrArg
        (AlternatingMap.domDomCongr (finCongr (show 2 + (1 + 2 * m) = 2 * (m + 1) + 1 by omega)))
        (AlternatingMap.wedge_assoc (f.alternatingDerivation ω) (ω.curryLeft x)
          (AlternatingMap.dividedPow ω m))
      rw [AlternatingMap.domDomCongr_finCongr_trans] at ha2
      exact ha1.trans ha2
    rw [hcomm]
    abel

end DividedPowerDerivation
end LinearMap

/-! ### Characteristic-2 separation between exterior powers and divided exterior powers -/

namespace AlternatingMap

section CharTwoWitness

private def charTwoSymplecticBilin :
    (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2)
    (fun u v ↦ (u 0 * v 1 - u 1 * v 0) + (u 2 * v 3 - u 3 * v 2))
    (fun u₁ u₂ v ↦ by simp only [Pi.add_apply]; ring)
    (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by simp only [Pi.add_apply]; ring)
    (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The standard symplectic `2`-form `ω(u, v) = (u₀ v₁ - u₁ v₀) + (u₂ v₃ - u₃ v₂)` on
`(Fin 4 → ZMod 2)` in characteristic `2`. -/
def charTwoSymplecticTwoForm : (Fin 4 → ZMod 2) [⋀^Fin 2]→ₗ[ZMod 2] ZMod 2 :=
  uncurryLeft
    ((ofSubsingletonLinearEquiv (ZMod 2) (Fin 4 → ZMod 2) (ZMod 2) (ZMod 2)
      (0 : Fin 1)).toLinearMap ∘ₗ charTwoSymplecticBilin)
    fun x ↦ by
      ext v
      simp only [curryLeft_apply_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_toLinearMap, ofSubsingletonLinearEquiv_apply, Matrix.cons_val_zero,
        charTwoSymplecticBilin, LinearMap.mk₂_apply, zero_apply]
      ring

/-- Pointwise evaluation formula for `AlternatingMap.charTwoSymplecticTwoForm`. -/
@[simp]
theorem charTwoSymplecticTwoForm_apply (u v : Fin 4 → ZMod 2) :
    charTwoSymplecticTwoForm ![u, v] = (u 0 * v 1 - u 1 * v 0) + (u 2 * v 3 - u 3 * v 2) := by
  simp [charTwoSymplecticTwoForm, charTwoSymplecticBilin]

/-- **Characteristic-`2` separation witness.** On `Fin 4 → ZMod 2`, the symplectic `2`-form
`charTwoSymplecticTwoForm` satisfies `wedgePow ω 2 = 0` (`ω ∧ ω = 0`), whereas its second divided
exterior power `dividedPow ω 2` evaluates to `1 ≠ 0` on the standard basis `(e₀, e₁, e₂, e₃)`. -/
theorem exists_char_two_wedgePow_eq_zero_and_dividedPow_ne_zero :
    ∃ ω : (Fin 4 → ZMod 2) [⋀^Fin 2]→ₗ[ZMod 2] ZMod 2,
      wedgePow ω 2 = 0 ∧
        dividedPow ω 2 ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1] = 1 ∧
        dividedPow ω 2 ≠ 0 := by
  have heval : dividedPow charTwoSymplecticTwoForm 2
      ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1] = 1 := by
    rw [dividedPow_two_apply]
    simp only [charTwoSymplecticTwoForm_apply]
    decide
  refine ⟨charTwoSymplecticTwoForm, ?_, heval, fun h0 ↦ ?_⟩
  · rw [wedgePow_two_eq_factorial_smul_dividedPow, Nat.factorial_two, two_smul]
    ext v
    have hz : ∀ z : ZMod 2, z + z = 0 := by decide
    exact hz _
  · have hz : dividedPow charTwoSymplecticTwoForm 2
        ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1] = 0 := by rw [h0]; rfl
    exact one_ne_zero (heval.symm.trans hz)

/-- Positive `[Nontrivial]` non-vacuity witness: over any nontrivial commutative ring `R₀`, the
canonical symplectic `2`-form `ω` on `Fin 4 → R₀` has `dividedPow ω 2 ≠ 0`, evaluating to `1` on
the standard basis `(e₀, e₁, e₂, e₃)`. -/
theorem exists_dividedPow_two_ne_zero {R₀ : Type*} [CommRing R₀] [Nontrivial R₀] :
    ∃ ω : (Fin 4 → R₀) [⋀^Fin 2]→ₗ[R₀] R₀,
      dividedPow ω 2 ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1] = 1 ∧
        dividedPow ω 2 ≠ 0 := by
  let B : (Fin 4 → R₀) →ₗ[R₀] (Fin 4 → R₀) →ₗ[R₀] R₀ :=
    LinearMap.mk₂ R₀ (fun u v ↦ (u 0 * v 1 - u 1 * v 0) + (u 2 * v 3 - u 3 * v 2))
      (fun u₁ u₂ v ↦ by simp only [Pi.add_apply]; ring)
      (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun u v₁ v₂ ↦ by simp only [Pi.add_apply]; ring)
      (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  let ω : (Fin 4 → R₀) [⋀^Fin 2]→ₗ[R₀] R₀ :=
    uncurryLeft ((ofSubsingletonLinearEquiv R₀ (Fin 4 → R₀) R₀ R₀ (0 : Fin 1)).toLinearMap ∘ₗ B)
      fun x ↦ by
        ext v
        simp only [curryLeft_apply_apply, LinearMap.coe_comp, Function.comp_apply,
          LinearEquiv.coe_toLinearMap, ofSubsingletonLinearEquiv_apply, Matrix.cons_val_zero, B,
          LinearMap.mk₂_apply, zero_apply]
        ring
  have hω : ∀ u v : Fin 4 → R₀,
      ω ![u, v] = (u 0 * v 1 - u 1 * v 0) + (u 2 * v 3 - u 3 * v 2) := fun u v ↦ by
    simp [ω, B]
  have heval : dividedPow ω 2 ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1] =
      1 := by
    rw [dividedPow_two_apply, hω, hω, hω, hω, hω, hω]
    simp
  refine ⟨ω, heval, fun h0 ↦ ?_⟩
  have hz : dividedPow ω 2 ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1] =
      0 := by rw [h0]; rfl
  exact one_ne_zero (heval.symm.trans hz)

/-- Negative `[Nontrivial]` non-tautology witness: over any nontrivial commutative ring `R₀`,
there exists a nonzero alternating `2`-form `ω₀` on `Fin 4 → R₀` (the rank-`2` coordinate form
`u, v ↦ u 0 * v 1 - u 1 * v 0`) whose second divided exterior power `dividedPow ω₀ 2` vanishes. -/
theorem exists_ne_zero_dividedPow_two_eq_zero {R₀ : Type*} [CommRing R₀] [Nontrivial R₀] :
    ∃ ω : (Fin 4 → R₀) [⋀^Fin 2]→ₗ[R₀] R₀, ω ≠ 0 ∧ dividedPow ω 2 = 0 := by
  let B : (Fin 4 → R₀) →ₗ[R₀] (Fin 4 → R₀) →ₗ[R₀] R₀ :=
    LinearMap.mk₂ R₀ (fun u v ↦ u 0 * v 1 - u 1 * v 0)
      (fun u₁ u₂ v ↦ by simp only [Pi.add_apply]; ring)
      (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun u v₁ v₂ ↦ by simp only [Pi.add_apply]; ring)
      (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  let ω : (Fin 4 → R₀) [⋀^Fin 2]→ₗ[R₀] R₀ :=
    uncurryLeft ((ofSubsingletonLinearEquiv R₀ (Fin 4 → R₀) R₀ R₀ (0 : Fin 1)).toLinearMap ∘ₗ B)
      fun x ↦ by
        ext v
        simp only [curryLeft_apply_apply, LinearMap.coe_comp, Function.comp_apply,
          LinearEquiv.coe_toLinearMap, ofSubsingletonLinearEquiv_apply, Matrix.cons_val_zero, B,
          LinearMap.mk₂_apply, zero_apply]
        ring
  have hω : ∀ u v : Fin 4 → R₀, ω ![u, v] = u 0 * v 1 - u 1 * v 0 := fun u v ↦ by simp [ω, B]
  refine ⟨ω, fun h0 ↦ ?_, ?_⟩
  · have h1 : ω ![Pi.single 0 1, Pi.single 1 1] = 0 := by rw [h0]; rfl
    rw [hω] at h1
    simp at h1
  · ext v
    have hv : v = ![v 0, v 1, v 2, v 3] := by
      ext i
      fin_cases i <;> rfl
    rw [hv, dividedPow_two_apply, hω, hω, hω, hω, hω, hω, zero_apply]
    ring

end CharTwoWitness

end AlternatingMap
