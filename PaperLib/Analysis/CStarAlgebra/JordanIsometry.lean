module

public import PaperLib.Analysis.VonNeumannAlgebra.JordanStarHom
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Jordan Isomorphisms, Multiplicative Spectrum Preservation, and Kadison's Banach–Stone Theorem

This module develops (under standard Lean axioms) the Jordan algebra structure on the self-adjoint
part `selfAdjoint A` of a real or complex $*$-algebra, complexification into Jordan
$*$-homomorphisms (`VonNeumannAlgebra.IsJordanStarHom`), multiplicative spectrum preservation
$\sigma(J(a) J(b)) = \sigma(ab)$ for bijective Jordan homomorphisms via Bergman's identity,
Kadison's unital order/Jordan theorem via Bernstein's operator Cauchy–Schwarz inequality,
Kadison's Banach–Stone theorem on `selfAdjoint A` for surjective linear isometries between unital
$C^*$-algebras, and the concrete $2 \times 2$ matrix transpose witness on
`CStarMatrix (Fin 2) (Fin 2) ℂ`.

## Main declarations

* Jordan product on `selfAdjoint A`: `selfAdjoint.jordanMul`, `selfAdjoint.val_jordanMul`,
  `selfAdjoint.jordanMul_comm`, `selfAdjoint.jordanMul_one`, `selfAdjoint.one_jordanMul`,
  `selfAdjoint.jordanMul_self`, `selfAdjoint.jordanMul_comm_jordanMul_sq`.
* Jordan homomorphisms and isomorphisms: `selfAdjoint.IsJordanHom`, `selfAdjoint.IsJordanIso`,
  `selfAdjoint.IsJordanHom.map_sq`, `selfAdjoint.isJordanHom_iff_map_sq`,
  `selfAdjoint.IsJordanHom.map_one_of_surjective`, `selfAdjoint.IsJordanIso.map_one`,
  `selfAdjoint.IsJordanIso.symm`, `selfAdjoint.IsJordanIso.comp`.
* Complexification and multiplicative spectrum preservation: `selfAdjoint.complexify`,
  `selfAdjoint.complexify_coe`, `selfAdjoint.complexify_star`,
  `selfAdjoint.existsUnique_complexLinear_extension`,
  `selfAdjoint.isJordanStarHom_complexify_iff`, `selfAdjoint.bijective_complexify_iff`,
  `selfAdjoint.IsJordanIso.spectrum_mul_eq`, `selfAdjoint.IsJordanIso.norm_map_eq`.
* Kadison's unital and general Banach–Stone theorems on `selfAdjoint A`:
  `CStarAlgebra.nonneg_map_iff_of_linearIsometryEquiv_of_map_one`,
  `CStarAlgebra.le_map_iff_of_linearIsometryEquiv_of_map_one`,
  `CStarAlgebra.isJordanIso_of_linearIsometryEquiv_of_map_one`,
  `CStarAlgebra.kadisonJordanEquiv`,
  `CStarAlgebra.exists_centralSymmetry_jordanIso_of_linearIsometryEquiv`.
* Concrete non-commutative witness: `CStarAlgebra.cstarMatrixTwoTranspose`,
  `CStarAlgebra.isJordanIso_cstarMatrixTwoTranspose`,
  `CStarAlgebra.cstarMatrixTwoTranspose_witness`.

## References

* Michiya Mori, Shiho Oi, *Multiplicatively spectrum-preserving maps on $C^{*}$-algebras*,
  arXiv:2404.04563 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped ComplexStarModule

namespace selfAdjoint

/-! ### Section 1: Self-Adjoint Jordan Multiplication -/

section JordanMul

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

/-- The symmetrized Jordan product $a \circ b = \tfrac{1}{2}(ab + ba)$ on the self-adjoint part
`selfAdjoint A` of a real $*$-algebra $A$. -/
noncomputable def jordanMul (a b : selfAdjoint A) : selfAdjoint A :=
  ⟨(2⁻¹ : ℝ) • ((a : A) * (b : A) + (b : A) * (a : A)), by
    rw [selfAdjoint.mem_iff, star_smul, star_trivial, star_add, star_mul, star_mul,
      a.property.star_eq, b.property.star_eq, add_comm]⟩

/-- Definitional unfolding of `selfAdjoint.jordanMul`. -/
theorem jordanMul_def (a b : selfAdjoint A) :
    jordanMul a b = ⟨(2⁻¹ : ℝ) • ((a : A) * (b : A) + (b : A) * (a : A)),
      (jordanMul a b).property⟩ := rfl

@[simp, grind =]
theorem val_jordanMul (a b : selfAdjoint A) :
    (jordanMul a b : A) = (2⁻¹ : ℝ) • ((a : A) * (b : A) + (b : A) * (a : A)) := rfl

/-- The Jordan product on `selfAdjoint A` is commutative. -/
theorem jordanMul_comm (a b : selfAdjoint A) : jordanMul a b = jordanMul b a :=
  Subtype.ext <| by simp only [val_jordanMul, add_comm]

@[simp, grind =]
theorem jordanMul_zero (a : selfAdjoint A) : jordanMul a 0 = 0 :=
  Subtype.ext <| by simp

@[simp, grind =]
theorem zero_jordanMul (a : selfAdjoint A) : jordanMul 0 a = 0 :=
  Subtype.ext <| by simp

@[simp, grind =]
theorem jordanMul_one (a : selfAdjoint A) : jordanMul a 1 = a :=
  Subtype.ext <| by
    simp only [val_jordanMul, val_one, mul_one, one_mul, ← two_smul ℝ (a : A), smul_smul]
    norm_num

@[simp, grind =]
theorem one_jordanMul (a : selfAdjoint A) : jordanMul 1 a = a := by
  rw [jordanMul_comm, jordanMul_one]

/-- The Jordan square $a \circ a$ coincides in $A$ with the associative square $a^2 = a \cdot a$. -/
theorem jordanMul_self (a : selfAdjoint A) : (jordanMul a a : A) = (a : A) * (a : A) := by
  simp only [val_jordanMul, ← two_smul ℝ ((a : A) * (a : A)), smul_smul]
  norm_num

/-- The Jordan square $a \circ a$ equals `a ^ 2` in `selfAdjoint A`. -/
theorem jordanMul_self_eq_sq (a : selfAdjoint A) : jordanMul a a = a ^ 2 :=
  Subtype.ext <| (jordanMul_self a).trans (sq (a : A)).symm

/-- Left distributivity of `selfAdjoint.jordanMul` over addition. -/
theorem jordanMul_add (a b c : selfAdjoint A) :
    jordanMul a (b + c) = jordanMul a b + jordanMul a c :=
  Subtype.ext <| by
    simp only [val_jordanMul, AddSubgroup.coe_add, mul_add, add_mul, smul_add]
    abel

/-- Right distributivity of `selfAdjoint.jordanMul` over addition. -/
theorem add_jordanMul (a b c : selfAdjoint A) :
    jordanMul (a + b) c = jordanMul a c + jordanMul b c := by
  rw [jordanMul_comm, jordanMul_add, jordanMul_comm c, jordanMul_comm c]

/-- Scalar associativity of `selfAdjoint.jordanMul` in the first argument. -/
theorem smul_jordanMul (r : ℝ) (a b : selfAdjoint A) :
    jordanMul (r • a) b = r • jordanMul a b :=
  Subtype.ext <| by
    simp only [val_jordanMul, val_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, smul_comm r]

/-- Scalar associativity of `selfAdjoint.jordanMul` in the second argument. -/
theorem jordanMul_smul (r : ℝ) (a b : selfAdjoint A) :
    jordanMul a (r • b) = r • jordanMul a b := by
  rw [jordanMul_comm, smul_jordanMul, jordanMul_comm]

/-- The commutative Jordan identity $(a \circ b) \circ (a \circ a) = a \circ (b \circ (a \circ a))$
on `selfAdjoint A`. -/
theorem jordanMul_comm_jordanMul_sq (a b : selfAdjoint A) :
    jordanMul (jordanMul a b) (jordanMul a a) = jordanMul a (jordanMul b (jordanMul a a)) :=
  Subtype.ext <| by
    rw [val_jordanMul (jordanMul a b) (jordanMul a a),
      val_jordanMul a (jordanMul b (jordanMul a a)),
      val_jordanMul a b, val_jordanMul b (jordanMul a a), jordanMul_self a]
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, smul_add, smul_smul, mul_assoc]
    abel

end JordanMul

/-! ### Section 2: Jordan Homomorphisms and Isomorphisms on `selfAdjoint` -/

section JordanHom

variable {A B C : Type*}
  [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
  [Ring B] [StarRing B] [Algebra ℝ B] [StarModule ℝ B]
  [Ring C] [StarRing C] [Algebra ℝ C] [StarModule ℝ C]

/-- An $\mathbb{R}$-linear map $J : A_{\mathrm{sa}} \to B_{\mathrm{sa}}$ is a **Jordan
homomorphism** if it preserves the symmetrized Jordan product $a \circ b$. -/
def IsJordanHom (J : selfAdjoint A →ₗ[ℝ] selfAdjoint B) : Prop :=
  ∀ a b : selfAdjoint A, J (jordanMul a b) = jordanMul (J a) (J b)

/-- Definitional unfolding of `selfAdjoint.IsJordanHom`. -/
theorem isJordanHom_def (J : selfAdjoint A →ₗ[ℝ] selfAdjoint B) :
    IsJordanHom J = (∀ a b : selfAdjoint A, J (jordanMul a b) = jordanMul (J a) (J b)) := rfl

@[simp, grind =]
theorem isJordanHom_iff (J : selfAdjoint A →ₗ[ℝ] selfAdjoint B) :
    IsJordanHom J ↔ ∀ a b : selfAdjoint A, J (jordanMul a b) = jordanMul (J a) (J b) := Iff.rfl

/-- An $\mathbb{R}$-linear map $J : A_{\mathrm{sa}} \to B_{\mathrm{sa}}$ is a **Jordan
isomorphism** if it is a bijective Jordan homomorphism. -/
def IsJordanIso (J : selfAdjoint A →ₗ[ℝ] selfAdjoint B) : Prop :=
  IsJordanHom J ∧ Function.Bijective J

/-- Definitional unfolding of `selfAdjoint.IsJordanIso`. -/
theorem isJordanIso_def (J : selfAdjoint A →ₗ[ℝ] selfAdjoint B) :
    IsJordanIso J = (IsJordanHom J ∧ Function.Bijective J) := rfl

@[simp, grind =]
theorem isJordanIso_iff (J : selfAdjoint A →ₗ[ℝ] selfAdjoint B) :
    IsJordanIso J ↔ IsJordanHom J ∧ Function.Bijective J := Iff.rfl

/-- A Jordan homomorphism preserves associative squares of self-adjoint elements. -/
theorem IsJordanHom.map_sq {J : selfAdjoint A →ₗ[ℝ] selfAdjoint B} (hJ : IsJordanHom J)
    (a : selfAdjoint A) : (J (jordanMul a a) : B) = (J a : B) * (J a : B) := by
  rw [hJ a a, jordanMul_self]

/-- A Jordan homomorphism preserves `a ^ 2` in `selfAdjoint`. -/
theorem IsJordanHom.map_pow_two {J : selfAdjoint A →ₗ[ℝ] selfAdjoint B} (hJ : IsJordanHom J)
    (a : selfAdjoint A) : J (a ^ 2) = (J a) ^ 2 := by
  rw [← jordanMul_self_eq_sq, ← jordanMul_self_eq_sq, hJ a a]

/-- Polarization criterion: an $\mathbb{R}$-linear map preserving squares on `selfAdjoint` is a
Jordan homomorphism. -/
theorem isJordanHom_of_map_sq {J : selfAdjoint A →ₗ[ℝ] selfAdjoint B}
    (h : ∀ a : selfAdjoint A, (J (a ^ 2) : B) = (J a : B) ^ 2) : IsJordanHom J := by
  intro a b
  have hpol : (a + b) ^ 2 = a ^ 2 + b ^ 2 + (2 : ℝ) • jordanMul a b :=
    Subtype.ext <| by
      simp only [val_pow, AddSubgroup.coe_add, val_smul, val_jordanMul, sq, add_mul, mul_add,
        smul_smul]
      norm_num
      abel
  have hmap := congrArg Subtype.val (congrArg J hpol)
  simp only [map_add, map_smul, AddSubgroup.coe_add, val_smul] at hmap
  rw [h (a + b), h a, h b, map_add, AddSubgroup.coe_add] at hmap
  have h2 : (2 : ℝ) • (J (jordanMul a b) : B) = (J a : B) * (J b : B) + (J b : B) * (J a : B) := by
    simp only [sq, add_mul, mul_add] at hmap
    calc (2 : ℝ) • (J (jordanMul a b) : B)
        = ((J a : B) * (J a : B) + (J b : B) * (J b : B) + (2 : ℝ) • (J (jordanMul a b) : B)) -
            (J a : B) * (J a : B) - (J b : B) * (J b : B) := by abel
      _ = _ := by rw [← hmap]; abel
  apply Subtype.ext
  simpa [val_jordanMul, smul_smul] using congrArg ((2⁻¹ : ℝ) • ·) h2

/-- Characterization of `selfAdjoint.IsJordanHom` by preservation of squares. -/
theorem isJordanHom_iff_map_sq (J : selfAdjoint A →ₗ[ℝ] selfAdjoint B) :
    IsJordanHom J ↔ ∀ a : selfAdjoint A, (J (a ^ 2) : B) = (J a : B) ^ 2 :=
  ⟨fun hJ a ↦ by rw [hJ.map_pow_two, val_pow], isJordanHom_of_map_sq⟩

/-- Automatic unitality: every surjective Jordan homomorphism between unital real $*$-algebras maps
`1` to `1`. -/
theorem IsJordanHom.map_one_of_surjective {J : selfAdjoint A →ₗ[ℝ] selfAdjoint B}
    (hJ : IsJordanHom J) (hsurj : Function.Surjective J) : J 1 = 1 := by
  obtain ⟨a, ha⟩ := hsurj 1
  calc J 1 = jordanMul (J 1) 1 := (jordanMul_one (J 1)).symm
    _ = jordanMul (J 1) (J a) := by rw [ha]
    _ = J (jordanMul 1 a) := (hJ 1 a).symm
    _ = J a := by rw [one_jordanMul]
    _ = 1 := ha

/-- Every Jordan isomorphism between unital real $*$-algebras maps `1` to `1`. -/
theorem IsJordanIso.map_one {J : selfAdjoint A →ₗ[ℝ] selfAdjoint B} (hJ : IsJordanIso J) :
    J 1 = 1 :=
  hJ.1.map_one_of_surjective hJ.2.2

/-- The identity linear map on `selfAdjoint A` is a Jordan homomorphism. -/
theorem isJordanHom_id : IsJordanHom (LinearMap.id : selfAdjoint A →ₗ[ℝ] selfAdjoint A) :=
  fun _ _ ↦ rfl

/-- The identity linear map on `selfAdjoint A` is a Jordan isomorphism. -/
theorem isJordanIso_id : IsJordanIso (LinearMap.id : selfAdjoint A →ₗ[ℝ] selfAdjoint A) :=
  ⟨isJordanHom_id, Function.bijective_id⟩

/-- Composition of Jordan homomorphisms is a Jordan homomorphism. -/
theorem IsJordanHom.comp {J₂ : selfAdjoint B →ₗ[ℝ] selfAdjoint C}
    {J₁ : selfAdjoint A →ₗ[ℝ] selfAdjoint B} (h₂ : IsJordanHom J₂) (h₁ : IsJordanHom J₁) :
    IsJordanHom (J₂.comp J₁) :=
  fun a b ↦ by simp only [LinearMap.comp_apply, h₁ a b, h₂ (J₁ a) (J₁ b)]

/-- Composition of Jordan isomorphisms is a Jordan isomorphism. -/
theorem IsJordanIso.comp {J₂ : selfAdjoint B →ₗ[ℝ] selfAdjoint C}
    {J₁ : selfAdjoint A →ₗ[ℝ] selfAdjoint B} (h₂ : IsJordanIso J₂) (h₁ : IsJordanIso J₁) :
    IsJordanIso (J₂.comp J₁) :=
  ⟨h₂.1.comp h₁.1, h₂.2.comp h₁.2⟩

/-- The inverse linear map of a Jordan isomorphism is a Jordan isomorphism. -/
theorem IsJordanIso.symm {J : selfAdjoint A →ₗ[ℝ] selfAdjoint B} (hJ : IsJordanIso J) :
    IsJordanIso (LinearEquiv.ofBijective J hJ.2).symm.toLinearMap := by
  let e := LinearEquiv.ofBijective J hJ.2
  refine ⟨fun x y ↦ e.injective ?_, e.symm.bijective⟩
  change e (e.symm (jordanMul x y)) = J (jordanMul (e.symm x) (e.symm y))
  rw [e.apply_symm_apply, hJ.1]
  change jordanMul x y = jordanMul (e (e.symm x)) (e (e.symm y))
  rw [e.apply_symm_apply, e.apply_symm_apply]

end JordanHom

/-! ### Section 3: Complexification and Multiplicative Spectrum Preservation -/

section Complexify

variable {A B : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- Complexification of an $\mathbb{R}$-linear map $J : A_{\mathrm{sa}} \to B_{\mathrm{sa}}$ to a
$\mathbb{C}$-linear map $\Phi : A \to B$ via Cartesian decomposition
$\Phi(x) = J(\Re x) + i J(\Im x)$. -/
noncomputable def complexify (J : selfAdjoint A →ₗ[ℝ] selfAdjoint B) : A →ₗ[ℂ] B where
  toFun x := (J (ℜ x) : B) + Complex.I • (J (ℑ x) : B)
  map_add' x y := by
    simp only [map_add, AddSubgroup.coe_add, smul_add]
    abel
  map_smul' z x := by
    simp only [realPart_smul, imaginaryPart_smul, map_add, map_sub, map_smul,
      AddSubgroup.coe_add, AddSubgroup.coe_sub, val_smul, RingHom.id_apply]
    conv_rhs => rw [← Complex.re_add_im z]
    have hII : (z.im : ℂ) * Complex.I * Complex.I = -(z.im : ℂ) := by
      rw [mul_assoc, Complex.I_mul_I, mul_neg, mul_one]
    simp only [← Complex.coe_smul]
    rw [smul_add, add_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, hII]
    module

/-- Definitional unfolding of `selfAdjoint.complexify` at an element `x : A`. -/
theorem complexify_def (J : selfAdjoint A →ₗ[ℝ] selfAdjoint B) (x : A) :
    complexify J x = (J (ℜ x) : B) + Complex.I • (J (ℑ x) : B) := rfl

@[simp, grind =]
theorem complexify_coe (J : selfAdjoint A →ₗ[ℝ] selfAdjoint B) (a : selfAdjoint A) :
    complexify J (a : A) = (J a : B) := by
  simp [complexify_def]

/-- The real part of `complexify J x` is `J (ℜ x)`. -/
theorem realPart_complexify (J : selfAdjoint A →ₗ[ℝ] selfAdjoint B) (x : A) :
    ℜ (complexify J x) = J (ℜ x) := by
  simp [complexify_def]

/-- The imaginary part of `complexify J x` is `J (ℑ x)`. -/
theorem imaginaryPart_complexify (J : selfAdjoint A →ₗ[ℝ] selfAdjoint B) (x : A) :
    ℑ (complexify J x) = J (ℑ x) := by
  simp [complexify_def]

/-- The complexification of any $\mathbb{R}$-linear map $A_{\mathrm{sa}} \to B_{\mathrm{sa}}$ is
$*$-preserving on $A$. -/
theorem complexify_star (J : selfAdjoint A →ₗ[ℝ] selfAdjoint B) (x : A) :
    complexify J (star x) = star (complexify J x) := by
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart x]
  simp only [star_add, star_smul, (ℜ x).property.star_eq, (ℑ x).property.star_eq, Complex.star_def,
    Complex.conj_I, neg_smul, ← sub_eq_add_neg, map_sub, map_smul, complexify_coe]
  rw [complexify_def, star_add, star_smul, (J (ℜ x)).property.star_eq, (J (ℑ x)).property.star_eq,
    Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]

/-- Uniqueness of complexification: any $\mathbb{C}$-linear map extending $J$ on `selfAdjoint A`
equals `complexify J`. -/
theorem eq_complexify_of_coe_eq {J : selfAdjoint A →ₗ[ℝ] selfAdjoint B} {Φ : A →ₗ[ℂ] B}
    (h : ∀ a : selfAdjoint A, Φ (a : A) = (J a : B)) : Φ = complexify J := by
  ext x
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart x]
  rw [map_add, map_smul, h (ℜ x), h (ℑ x), complexify_def]

/-- Every $\mathbb{R}$-linear map $J : A_{\mathrm{sa}} \to B_{\mathrm{sa}}$ extends to a unique
$\mathbb{C}$-linear map $\Phi : A \to B$ agreeing with $J$ on `selfAdjoint A`. -/
theorem existsUnique_complexLinear_extension (J : selfAdjoint A →ₗ[ℝ] selfAdjoint B) :
    ∃! Φ : A →ₗ[ℂ] B, ∀ a : selfAdjoint A, Φ (a : A) = (J a : B) :=
  ⟨complexify J, complexify_coe J, fun _ hΦ ↦ eq_complexify_of_coe_eq hΦ⟩

/-- The complexification of $J : A_{\mathrm{sa}} \to B_{\mathrm{sa}}$ is a Jordan
$*$-homomorphism if and only if $J$ is a Jordan homomorphism. -/
@[grind =]
theorem isJordanStarHom_complexify_iff (J : selfAdjoint A →ₗ[ℝ] selfAdjoint B) :
    VonNeumannAlgebra.IsJordanStarHom (complexify J) ↔ IsJordanHom J := by
  rw [VonNeumannAlgebra.isJordanStarHom_iff]
  refine ⟨fun hΦ a b ↦ Subtype.ext ?_, fun hJ ↦ ⟨complexify_star J, fun x hx ↦ ?_⟩⟩
  · rw [← complexify_coe, val_jordanMul, ← Complex.coe_smul, map_smul, hΦ.2 |> fun _ ↦
      (VonNeumannAlgebra.isJordanStarHom_iff (complexify J) |>.mpr hΦ).map_anticommutator,
      complexify_coe, complexify_coe, Complex.coe_smul, val_jordanMul]
  · let a : selfAdjoint A := ⟨x, hx⟩
    change complexify J ((a : A) * (a : A)) = complexify J (a : A) * complexify J (a : A)
    rw [← jordanMul_self a, complexify_coe, hJ.map_sq, complexify_coe]

/-- The complexification of a Jordan homomorphism preserves the complex Jordan product
$\tfrac{1}{2}(xy + yx)$ on all of $A$. -/
theorem IsJordanHom.complexify_anticommutator {J : selfAdjoint A →ₗ[ℝ] selfAdjoint B}
    (hJ : IsJordanHom J) (x y : A) :
    complexify J ((2⁻¹ : ℂ) • (x * y + y * x)) =
      (2⁻¹ : ℂ) • (complexify J x * complexify J y + complexify J y * complexify J x) := by
  rw [map_smul, ((isJordanStarHom_complexify_iff J).mpr hJ).map_anticommutator]

@[simp, grind =]
theorem injective_complexify_iff (J : selfAdjoint A →ₗ[ℝ] selfAdjoint B) :
    Function.Injective (complexify J) ↔ Function.Injective J := by
  refine ⟨fun hinj a b hab ↦ Subtype.ext <| hinj ?_, fun hinj x y hxy ↦ ?_⟩
  · rw [complexify_coe, complexify_coe, hab]
  · refine ComplexStarModule.ext (hinj ?_) (hinj ?_)
    · rw [← realPart_complexify, ← realPart_complexify, hxy]
    · rw [← imaginaryPart_complexify, ← imaginaryPart_complexify, hxy]

@[simp, grind =]
theorem surjective_complexify_iff (J : selfAdjoint A →ₗ[ℝ] selfAdjoint B) :
    Function.Surjective (complexify J) ↔ Function.Surjective J := by
  refine ⟨fun hsurj b ↦ ?_, fun hsurj y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hsurj (b : B)
    exact ⟨ℜ x, by rw [← realPart_complexify, hx, selfAdjoint.realPart_coe]⟩
  · obtain ⟨a₁, ha₁⟩ := hsurj (ℜ y)
    obtain ⟨a₂, ha₂⟩ := hsurj (ℑ y)
    refine ⟨(a₁ : A) + Complex.I • (a₂ : A), ?_⟩
    rw [map_add, map_smul, complexify_coe, complexify_coe, ha₁, ha₂,
      realPart_add_I_smul_imaginaryPart]

@[simp, grind =]
theorem bijective_complexify_iff (J : selfAdjoint A →ₗ[ℝ] selfAdjoint B) :
    Function.Bijective (complexify J) ↔ Function.Bijective J :=
  and_congr (injective_complexify_iff J) (surjective_complexify_iff J)

private lemma isUnit_of_left_and_right_inv {R : Type*} [Monoid R] {x l r : R}
    (hl : l * x = 1) (hr : x * r = 1) : IsUnit x := by
  have hlr : l = r := by calc
    l = l * (x * r) := by rw [hr, mul_one]
    _ = (l * x) * r := (mul_assoc l x r).symm
    _ = r := by rw [hl, one_mul]
  exact ⟨⟨x, r, hr, hlr ▸ hl⟩, rfl⟩

private lemma bergman_identity {R : Type*} [Ring R] (x y z : R) :
    (1 - x * y) * z * (1 - y * x) = z - (x * y * z + z * y * x) + x * (y * z * y) * x := by
  simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]
  abel

private lemma jacobson_isUnit_comm {R : Type*} [Ring R] {x y : R} (h : IsUnit (1 - x * y)) :
    IsUnit (1 - y * x) := by
  let u : R := ↑h.unit⁻¹
  have huR : (1 - x * y) * u = 1 := h.mul_val_inv
  have huL : u * (1 - x * y) = 1 := h.val_inv_mul
  refine ⟨⟨1 - y * x, 1 + y * u * x, ?_, ?_⟩, rfl⟩
  · have key : y * ((1 - x * y) * u) * x = y * u * x - y * x * (y * u * x) := by
      simp only [sub_mul, one_mul, mul_sub, mul_assoc]
    calc (1 - y * x) * (1 + y * u * x)
        = 1 - y * x + (y * u * x - y * x * (y * u * x)) := by
            simp only [mul_add, sub_mul, mul_one, one_mul, mul_assoc]
      _ = 1 - y * x + y * ((1 - x * y) * u) * x := by rw [key]
      _ = 1 := by rw [huR, mul_one, sub_add_cancel]
  · have key : y * (u * (1 - x * y)) * x = y * u * x - y * u * x * (y * x) := by
      simp only [mul_sub, mul_one, sub_mul, mul_assoc]
    calc (1 + y * u * x) * (1 - y * x)
        = 1 - y * x + (y * u * x - y * u * x * (y * x)) := by
            simp only [add_mul, mul_sub, mul_one, one_mul, mul_assoc]; abel
      _ = 1 - y * x + y * (u * (1 - x * y)) * x := by rw [key]
      _ = 1 := by rw [huL, mul_one, sub_add_cancel]

private lemma isUnit_one_sub_mul_iff_exists_bergman {R : Type*} [Ring R] (x y : R) :
    IsUnit (1 - x * y) ↔ ∃ z : R, (1 - x * y) * z * (1 - y * x) = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · have hyx : IsUnit (1 - y * x) := jacobson_isUnit_comm h
    refine ⟨↑h.unit⁻¹ * ↑hyx.unit⁻¹, ?_⟩
    rw [← mul_assoc (1 - x * y), h.mul_val_inv, one_mul, hyx.val_inv_mul]
  · let r : R := z * (1 - y * x)
    have hr : (1 - x * y) * r = 1 := by simpa only [r, mul_assoc] using hz
    have hR_yx : (1 - y * x) * (1 + y * r * x) = 1 := by
      have key : y * ((1 - x * y) * r) * x = y * r * x - y * x * (y * r * x) := by
        simp only [sub_mul, one_mul, mul_sub, mul_assoc]
      calc (1 - y * x) * (1 + y * r * x)
          = 1 - y * x + (y * r * x - y * x * (y * r * x)) := by
              simp only [mul_add, sub_mul, mul_one, one_mul, mul_assoc]
        _ = 1 - y * x + y * ((1 - x * y) * r) * x := by rw [key]
        _ = 1 := by rw [hr, mul_one, sub_add_cancel]
    have hyx : IsUnit (1 - y * x) := isUnit_of_left_and_right_inv hz hR_yx
    exact jacobson_isUnit_comm hyx

private lemma isSelfAdjoint_isUnit_mul_iff {R : Type*} [Ring R] [StarRing R] {a b : R}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    IsUnit (a * b) ↔ IsUnit a ∧ IsUnit b := by
  refine ⟨fun hab ↦ ?_, fun ⟨hua, hub⟩ ↦ hua.mul hub⟩
  let u : R := ↑hab.unit⁻¹
  have hR : a * b * u = 1 := hab.mul_val_inv
  have hL : u * (a * b) = 1 := hab.val_inv_mul
  have haR : a * (b * u) = 1 := by rwa [mul_assoc] at hR
  have haL : star (b * u) * a = 1 := by
    simpa only [star_mul, ha.star_eq, star_one] using congrArg star haR
  have hbL : (u * a) * b = 1 := by rwa [← mul_assoc] at hL
  have hbR : b * star (u * a) = 1 := by
    simpa only [star_mul, hb.star_eq, star_one] using congrArg star hbL
  exact ⟨isUnit_of_left_and_right_inv haL haR, isUnit_of_left_and_right_inv hbL hbR⟩

omit [StarModule ℂ B] in
private lemma isJordanStarHom_isUnit_of_map_one {Φ : A →ₗ[ℂ] B}
    (hΦ : VonNeumannAlgebra.IsJordanStarHom Φ) (h1 : Φ 1 = 1) {u : A} (hu : IsUnit u) :
    IsUnit (Φ u) := by
  let v : A := ↑hu.unit⁻¹
  have huvu : u * (v * v) * u = 1 := by
    calc u * (v * v) * u = (u * v) * (v * u) := by simp only [mul_assoc]
      _ = 1 := by rw [hu.mul_val_inv, hu.val_inv_mul, mul_one]
  have hΦu : Φ u * Φ (v * v) * Φ u = 1 := by rw [← hΦ.map_aba, huvu, h1]
  exact isUnit_of_left_and_right_inv hΦu (by rwa [mul_assoc] at hΦu)

omit [StarModule ℂ B] in
private lemma isJordanStarHom_bergman_map {Φ : A →ₗ[ℂ] B}
    (hΦ : VonNeumannAlgebra.IsJordanStarHom Φ) (x y z : A) :
    Φ ((1 - x * y) * z * (1 - y * x)) = (1 - Φ x * Φ y) * Φ z * (1 - Φ y * Φ x) := by
  rw [bergman_identity x y z, map_add, map_sub, hΦ.map_abc_add_cba x y z,
    hΦ.map_aba x (y * z * y), hΦ.map_aba y z, ← bergman_identity (Φ x) (Φ y) (Φ z)]

/-- **Multiplicative spectrum preservation:** any Jordan isomorphism
$J : A_{\mathrm{sa}} \to B_{\mathrm{sa}}$ between the self-adjoint parts of unital complex
$*$-algebras preserves the spectrum of the associative product of any pair of self-adjoint
elements: $\sigma_{\mathbb{C}}(J(a) J(b)) = \sigma_{\mathbb{C}}(ab)$. -/
theorem IsJordanIso.spectrum_mul_eq {J : selfAdjoint A →ₗ[ℝ] selfAdjoint B}
    (hJ : IsJordanIso J) (a b : selfAdjoint A) :
    spectrum ℂ ((J a : B) * (J b : B)) = spectrum ℂ ((a : A) * (b : A)) := by
  let Φ : A →ₗ[ℂ] B := complexify J
  have hΦ : VonNeumannAlgebra.IsJordanStarHom Φ := (isJordanStarHom_complexify_iff J).mpr hJ.1
  have hbij : Function.Bijective Φ := (bijective_complexify_iff J).mpr hJ.2
  have hΦ1 : Φ 1 = 1 := by
    change complexify J ((1 : selfAdjoint A) : A) = 1
    rw [complexify_coe, hJ.map_one, val_one]
  let J_inv : selfAdjoint B →ₗ[ℝ] selfAdjoint A :=
    (LinearEquiv.ofBijective J hJ.2).symm.toLinearMap
  have hJ_inv : IsJordanIso J_inv := hJ.symm
  let Ψ : B →ₗ[ℂ] A := complexify J_inv
  have hΨ : VonNeumannAlgebra.IsJordanStarHom Ψ :=
    (isJordanStarHom_complexify_iff J_inv).mpr hJ_inv.1
  have hΨ1 : Ψ 1 = 1 := by
    change complexify J_inv ((1 : selfAdjoint B) : B) = 1
    rw [complexify_coe, hJ_inv.map_one, val_one]
  have hΨΦ (x : A) : Ψ (Φ x) = x := by
    have hcomp : Ψ.comp Φ = LinearMap.id := by
      ext z
      conv_rhs => rw [← realPart_add_I_smul_imaginaryPart z]
      have hcoe (w : selfAdjoint A) : (Ψ.comp Φ) (w : A) = (w : A) := by
        simp only [LinearMap.comp_apply, Φ, Ψ, complexify_coe]
        exact congrArg Subtype.val ((LinearEquiv.ofBijective J hJ.2).symm_apply_apply w)
      conv_lhs => rw [← realPart_add_I_smul_imaginaryPart z]
      rw [map_add, map_smul, hcoe (ℜ z), hcoe (ℑ z), LinearMap.id_apply]
    exact LinearMap.congr_fun hcomp x
  have hunit_iff (u : A) : IsUnit (Φ u) ↔ IsUnit u :=
    ⟨fun hu ↦ hΨΦ u ▸ isJordanStarHom_isUnit_of_map_one hΨ hΨ1 hu,
      isJordanStarHom_isUnit_of_map_one hΦ hΦ1⟩
  have hone_sub_iff (x y : A) : IsUnit (1 - Φ x * Φ y) ↔ IsUnit (1 - x * y) := by
    rw [isUnit_one_sub_mul_iff_exists_bergman, isUnit_one_sub_mul_iff_exists_bergman]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ⟨Φ z, ?_⟩⟩
    · obtain ⟨z, rfl⟩ := hbij.2 w
      refine ⟨z, hbij.1 ?_⟩
      rw [isJordanStarHom_bergman_map hΦ, hw, hΦ1]
    · rw [← isJordanStarHom_bergman_map hΦ, hz, hΦ1]
  ext μ
  simp only [spectrum.mem_iff, not_iff_not]
  by_cases hμ : μ = 0
  · subst hμ
    simp only [map_zero, zero_sub, IsUnit.neg_iff]
    rw [isSelfAdjoint_isUnit_mul_iff (J a).property (J b).property,
      isSelfAdjoint_isUnit_mul_iff a.property b.property, ← complexify_coe J a, ← complexify_coe J
          b,
      hunit_iff (a : A), hunit_iff (b : A)]
  · rw [← complexify_coe J a, ← complexify_coe J b]
    change IsUnit (algebraMap ℂ B μ - Φ (a : A) * Φ (b : A)) ↔
      IsUnit (algebraMap ℂ A μ - (a : A) * (b : A))
    have hμA : IsUnit (algebraMap ℂ A μ) := (IsUnit.mk0 μ hμ).map (algebraMap ℂ A)
    have hμB : IsUnit (algebraMap ℂ B μ) := (IsUnit.mk0 μ hμ).map (algebraMap ℂ B)
    have hrewA : algebraMap ℂ A μ - (a : A) * (b : A) =
        algebraMap ℂ A μ * (1 - (μ⁻¹ • (a : A)) * (b : A)) := by
      rw [mul_sub, mul_one, ← Algebra.smul_def, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hμ,
        one_smul]
    have hrewB : algebraMap ℂ B μ - Φ (a : A) * Φ (b : A) =
        algebraMap ℂ B μ * (1 - Φ (μ⁻¹ • (a : A)) * Φ (b : A)) := by
      rw [map_smul, mul_sub, mul_one, ← Algebra.smul_def, smul_mul_assoc, smul_smul,
        mul_inv_cancel₀ hμ, one_smul]
    rw [hrewA, hrewB, hμB.mul_left_iff, hμA.mul_left_iff, hone_sub_iff]

end Complexify

section NormIso

variable {C D : Type*} [CStarAlgebra C] [CStarAlgebra D]

private lemma isJordanHom_norm_map_le {K : selfAdjoint C →ₗ[ℝ] selfAdjoint D}
    (hK : IsJordanHom K) (x : selfAdjoint C) : ‖K x‖ ≤ ‖x‖ := by
  have hΦ : VonNeumannAlgebra.IsJordanStarHom (complexify K) :=
    (isJordanStarHom_complexify_iff K).mpr hK
  have h := hΦ.norm_map_le_of_isSelfAdjoint x.property
  rwa [complexify_coe] at h

/-- Every Jordan isomorphism between the self-adjoint parts of unital $C^*$-algebras is
isometric. -/
theorem IsJordanIso.norm_map_eq {J : selfAdjoint C →ₗ[ℝ] selfAdjoint D}
    (hJ : IsJordanIso J) (a : selfAdjoint C) : ‖J a‖ = ‖a‖ := by
  refine le_antisymm (isJordanHom_norm_map_le hJ.1 a) ?_
  let e := LinearEquiv.ofBijective J hJ.2
  have h := isJordanHom_norm_map_le hJ.symm.1 (J a)
  simpa [e] using h

end NormIso

end selfAdjoint

namespace CStarAlgebra

open selfAdjoint

/-! ### Section 4: Kadison's Unital Order/Jordan Theorem and Banach–Stone Theorem -/

section KadisonOrder

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

private lemma norm_one_le_one_cstar (C : Type*) [CStarAlgebra C] : ‖(1 : C)‖ ≤ 1 := by
  obtain (_ | _) := subsingleton_or_nontrivial C
  · simp [Subsingleton.elim (1 : C) 0]
  · simp

private lemma nonneg_map_of_linearIsometryEquiv_of_map_one
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    (L : selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B) (hL1 : L 1 = 1) {a : selfAdjoint A}
    (ha : 0 ≤ (a : A)) : 0 ≤ (L a : B) := by
  by_cases ha0 : ‖a‖ = 0
  · rw [norm_eq_zero.mp ha0, map_zero, AddSubgroup.coe_zero]
  · have hapos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
    let y : selfAdjoint A := ‖a‖⁻¹ • a
    have hy0 : 0 ≤ (y : A) := smul_nonneg (inv_nonneg.mpr (norm_nonneg a)) ha
    have hy_norm : ‖(y : A)‖ ≤ 1 := by
      change ‖y‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hapos), inv_mul_cancel₀ ha0]
    have hy1 : (y : A) ≤ 1 := (norm_le_one_iff_of_nonneg (y : A) hy0).mp hy_norm
    have hmid_norm : ‖y - (2⁻¹ : ℝ) • (1 : selfAdjoint A)‖ ≤ 2⁻¹ := by
      change ‖(y : A) - (2⁻¹ : ℝ) • (1 : A)‖ ≤ 2⁻¹
      have hlow : -((2⁻¹ : ℝ) • (1 : A)) ≤ (y : A) - (2⁻¹ : ℝ) • (1 : A) := by
        simpa using sub_le_sub_right hy0 ((2⁻¹ : ℝ) • (1 : A))
      have hhigh : (y : A) - (2⁻¹ : ℝ) • (1 : A) ≤ (2⁻¹ : ℝ) • (1 : A) := by
        have h1 : (1 : A) = (2⁻¹ : ℝ) • (1 : A) + (2⁻¹ : ℝ) • (1 : A) := by
          rw [← add_smul]; norm_num
        exact sub_le_iff_le_add.mpr (hy1.trans_eq h1)
      have hc_norm : ‖(2⁻¹ : ℝ) • (1 : A)‖ ≤ 2⁻¹ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
        exact mul_le_of_le_one_right (by positivity) (norm_one_le_one_cstar A)
      have hsa : IsSelfAdjoint ((y : A) - (2⁻¹ : ℝ) • (1 : A)) :=
        (y - (2⁻¹ : ℝ) • (1 : selfAdjoint A)).property
      calc ‖(y : A) - (2⁻¹ : ℝ) • (1 : A)‖
          ≤ max ‖-((2⁻¹ : ℝ) • (1 : A))‖ ‖(2⁻¹ : ℝ) • (1 : A)‖ :=
            hsa.norm_le_max_of_le_of_le hlow hhigh
        _ ≤ 2⁻¹ := by rw [norm_neg, max_self]; exact hc_norm
    have hLy_norm : ‖(2⁻¹ : ℝ) • (1 : B) - (L y : B)‖ ≤ 2⁻¹ := by
      rw [norm_sub_rev]
      have heq : (L y : B) - (2⁻¹ : ℝ) • (1 : B) =
          (L (y - (2⁻¹ : ℝ) • (1 : selfAdjoint A)) : B) := by
        rw [map_sub L y _, map_smul L (2⁻¹ : ℝ) 1, hL1, AddSubgroup.coe_sub, val_smul, val_one]
      rw [heq]
      change ‖L (y - (2⁻¹ : ℝ) • (1 : selfAdjoint A))‖ ≤ 2⁻¹
      rwa [L.norm_map]
    have hLy0 : 0 ≤ (L y : B) := by
      let w : B := (2⁻¹ : ℝ) • (1 : B) - (L y : B)
      have hw_sa : IsSelfAdjoint w := ((2⁻¹ : ℝ) • (1 : selfAdjoint B) - L y).property
      have hw_le : w ≤ (2⁻¹ : ℝ) • (1 : B) := by
        calc w ≤ algebraMap ℝ B ‖w‖ := hw_sa.le_algebraMap_norm_self
          _ = ‖w‖ • (1 : B) := Algebra.algebraMap_eq_smul_one ‖w‖
          _ ≤ (2⁻¹ : ℝ) • (1 : B) := smul_le_smul_of_nonneg_right hLy_norm zero_le_one
      exact sub_le_self_iff ((2⁻¹ : ℝ) • (1 : B)) |>.mp hw_le
    have ha_eq : a = ‖a‖ • y :=
      Subtype.ext <| by
        dsimp only [y]
        rw [val_smul, val_smul, smul_smul, mul_inv_cancel₀ ha0, one_smul]
    rw [ha_eq, map_smul, val_smul]
    exact smul_nonneg (norm_nonneg a) hLy0

/-- A unital surjective $\mathbb{R}$-linear isometry between the self-adjoint parts of unital
$C^*$-algebras preserves and reflects positivity. -/
theorem nonneg_map_iff_of_linearIsometryEquiv_of_map_one
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    (L : selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B) (hL1 : L 1 = 1) (a : selfAdjoint A) :
    0 ≤ (L a : B) ↔ 0 ≤ (a : A) := by
  refine ⟨fun hLa ↦ ?_, nonneg_map_of_linearIsometryEquiv_of_map_one L hL1⟩
  have hsymm1 : L.symm 1 = 1 := by rw [← hL1, L.symm_apply_apply]
  simpa using nonneg_map_of_linearIsometryEquiv_of_map_one L.symm hsymm1 hLa

/-- A unital surjective $\mathbb{R}$-linear isometry between the self-adjoint parts of unital
$C^*$-algebras is an order isomorphism. -/
theorem le_map_iff_of_linearIsometryEquiv_of_map_one
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    (L : selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B) (hL1 : L 1 = 1) (a b : selfAdjoint A) :
    (L a : B) ≤ (L b : B) ↔ (a : A) ≤ (b : A) := by
  rw [← sub_nonneg (b := (L a : B)), ← sub_nonneg (b := (a : A))]
  simpa only [map_sub, AddSubgroup.coe_sub] using
    nonneg_map_iff_of_linearIsometryEquiv_of_map_one L hL1 (b - a)

end KadisonOrder

section KadisonBanachStone

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

private lemma bernstein_sum_eq_one {R : Type*} [Ring R] [Algebra ℝ R] (x : R) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) • (x ^ k * (1 - x) ^ (m - k)) = 1 := by
  have hcomm : Commute x (1 - x) := (Commute.one_right x).sub_right (Commute.refl x)
  have h1 : (x + (1 - x)) ^ m = 1 := by simp
  rw [hcomm.add_pow m] at h1
  conv_rhs => rw [← h1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, (Nat.cast_commute (m.choose k) _).eq]

private lemma bernstein_first_moment {R : Type*} [Ring R] [Algebra ℝ R] (x : R) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1 + 1),
        ((k : ℝ) * ((m + 1).choose k : ℝ)) • (x ^ k * (1 - x) ^ (m + 1 - k)) =
      ((m + 1 : ℕ) : ℝ) • x := by
  rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_smul, add_zero]
  have hterm (j : ℕ) :
      (((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ)) •
          (x ^ (j + 1) * (1 - x) ^ (m + 1 - (j + 1))) =
        ((m + 1 : ℕ) : ℝ) • (x * ((m.choose j : ℝ) • (x ^ j * (1 - x) ^ (m - j)))) := by
    have hchoose : (j + 1) * (m + 1).choose (j + 1) = (m + 1) * m.choose j := by
      rw [mul_comm, ← Nat.add_one_mul_choose_eq]
    have hchooseR : ((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by exact_mod_cast hchoose
    rw [hchooseR, Nat.add_sub_add_right, pow_succ' x, mul_assoc x, mul_smul, mul_smul_comm]
  simp_rw [hterm, ← Finset.smul_sum, ← Finset.mul_sum, bernstein_sum_eq_one x m, mul_one]

private lemma bernstein_second_factorial_moment {R : Type*} [Ring R] [Algebra ℝ R]
    (x : R) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 2 + 1),
        ((k : ℝ) * ((k : ℝ) - 1) * ((m + 2).choose k : ℝ)) • (x ^ k * (1 - x) ^ (m + 2 - k)) =
      (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) • (x ^ 2) := by
  rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, zero_smul, add_zero,
    Finset.sum_range_succ', Nat.cast_one, sub_self, mul_zero, zero_mul, zero_smul, add_zero]
  have hterm (j : ℕ) :
      (((j + 1 + 1 : ℕ) : ℝ) * (((j + 1 + 1 : ℕ) : ℝ) - 1) * ((m + 2).choose (j + 1 + 1) : ℝ)) •
          (x ^ (j + 1 + 1) * (1 - x) ^ (m + 2 - (j + 1 + 1))) =
        (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) •
          (x ^ 2 * ((m.choose j : ℝ) • (x ^ j * (1 - x) ^ (m - j)))) := by
    have hchoose : (j + 2) * (j + 1) * (m + 2).choose (j + 2) =
        (m + 2) * (m + 1) * m.choose j := by
      calc (j + 2) * (j + 1) * (m + 2).choose (j + 2)
          = (j + 1) * ((m + 2).choose (j + 2) * (j + 2)) := by ring
        _ = (j + 1) * ((m + 2) * (m + 1).choose (j + 1)) := by
              rw [← Nat.add_one_mul_choose_eq (m + 1) (j + 1)]
        _ = (m + 2) * ((m + 1).choose (j + 1) * (j + 1)) := by ring
        _ = (m + 2) * ((m + 1) * m.choose j) := by rw [← Nat.add_one_mul_choose_eq m j]
        _ = (m + 2) * (m + 1) * m.choose j := by ring
    have hchooseR : (((j + 1 + 1 : ℕ) : ℝ) * (((j + 1 + 1 : ℕ) : ℝ) - 1) *
        ((m + 2).choose (j + 1 + 1) : ℝ)) =
        ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
      have hsub : ((j + 1 + 1 : ℕ) : ℝ) - 1 = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hsub]
      exact_mod_cast hchoose
    have hpow : x ^ (j + 1 + 1) * (1 - x) ^ (m + 2 - (j + 1 + 1)) =
        x ^ 2 * (x ^ j * (1 - x) ^ (m - j)) := by
      have hsub_nat : m + 2 - (j + 1 + 1) = m - j := by omega
      rw [hsub_nat, pow_add x j 2, (Commute.pow_pow_self x j 2).eq, mul_assoc]
    rw [hchooseR, hpow, mul_smul, mul_smul_comm]
  simp_rw [hterm, ← Finset.smul_sum, ← Finset.mul_sum, bernstein_sum_eq_one x m, mul_one]

private lemma bernstein_second_moment {R : Type*} [Ring R] [Algebra ℝ R] (x : R) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 2 + 1),
        (((k : ℝ) ^ 2) * ((m + 2).choose k : ℝ)) • (x ^ k * (1 - x) ^ (m + 2 - k)) =
      (((m + 2 : ℕ) : ℝ) ^ 2) • (x ^ 2) + ((m + 2 : ℕ) : ℝ) • (x - x ^ 2) := by
  have hsplit (k : ℕ) :
      (((k : ℝ) ^ 2) * ((m + 2).choose k : ℝ)) • (x ^ k * (1 - x) ^ (m + 2 - k)) =
        ((k : ℝ) * ((k : ℝ) - 1) * ((m + 2).choose k : ℝ)) • (x ^ k * (1 - x) ^ (m + 2 - k)) +
          ((k : ℝ) * ((m + 2).choose k : ℝ)) • (x ^ k * (1 - x) ^ (m + 2 - k)) := by
    rw [← add_smul]
    congr 1
    ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, bernstein_second_factorial_moment x m,
    bernstein_first_moment x (m + 1)]
  have hcast : ((m + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; ring
  rw [hcast]
  module

private lemma map_sq_le_of_unitInterval [PartialOrder A] [StarOrderedRing A]
    [PartialOrder B] [StarOrderedRing B]
    (L : selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B) (hL1 : L 1 = 1) {u : selfAdjoint A}
    (hu0 : 0 ≤ (u : A)) (hu1 : (u : A) ≤ 1) :
    (L u : B) ^ 2 ≤ (L (u ^ 2) : B) := by
  let x : A := (u : A)
  let y : B := (L u : B)
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hu1
  have hcomm (k l : ℕ) : Commute (x ^ k) ((1 - x) ^ l) :=
    ((Commute.one_right x).sub_right (Commute.refl x)).pow_pow k l
  let p (N k : ℕ) : selfAdjoint A :=
    ⟨(N.choose k : ℝ) • (x ^ k * (1 - x) ^ (N - k)), by
      have h0 : 0 ≤ (N.choose k : ℝ) • (x ^ k * (1 - x) ^ (N - k)) :=
        smul_nonneg (Nat.cast_nonneg _)
          ((hcomm k (N - k)).mul_nonneg (pow_nonneg x k hu0) (pow_nonneg (1 - x) (N - k) hx1))
      exact h0.isSelfAdjoint⟩
  have hp_nonneg (N k : ℕ) : 0 ≤ (L (p N k) : B) :=
    (nonneg_map_iff_of_linearIsometryEquiv_of_map_one L hL1 (p N k)).mpr
      (smul_nonneg (Nat.cast_nonneg _)
        ((hcomm k (N - k)).mul_nonneg (pow_nonneg x k hu0) (pow_nonneg (1 - x) (N - k) hx1)))
  have hbound (m : ℕ) :
      0 ≤ ((L (u ^ 2) : B) - y ^ 2) + ((m + 2 : ℕ) : ℝ)⁻¹ • (L (u - u ^ 2) : B) := by
    let N : ℕ := m + 2
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    let S : B := ∑ k ∈ Finset.range (N + 1),
      ((N : ℝ) • y - (k : ℝ) • (1 : B)) * (L (p N k) : B) * ((N : ℝ) • y - (k : ℝ) • (1 : B))
    have hS_nonneg : 0 ≤ S := by
      refine Finset.sum_nonneg fun k _ ↦ ?_
      have hsa : star ((N : ℝ) • y - (k : ℝ) • (1 : B)) = (N : ℝ) • y - (k : ℝ) • (1 : B) :=
        ((N : ℝ) • L u - (k : ℝ) • (1 : selfAdjoint B)).property.star_eq
      nth_rw 1 [← hsa]
      exact star_left_conjugate_nonneg (hp_nonneg N k) _
    have hcoe_sumA (s : Finset ℕ) (f : ℕ → selfAdjoint A) :
        ((∑ k ∈ s, f k : selfAdjoint A) : A) = ∑ k ∈ s, (f k : A) :=
      map_sum (selfAdjoint A).subtype f s
    have hcoe_sumB (s : Finset ℕ) (f : ℕ → selfAdjoint B) :
        ((∑ k ∈ s, f k : selfAdjoint B) : B) = ∑ k ∈ s, (f k : B) :=
      map_sum (selfAdjoint B).subtype f s
    have hsum0 : ∑ k ∈ Finset.range (N + 1), (L (p N k) : B) = 1 := by
      have hp0 : ∑ k ∈ Finset.range (N + 1), p N k = 1 :=
        Subtype.ext <| by rw [hcoe_sumA]; exact bernstein_sum_eq_one x N
      rw [← hcoe_sumB, ← map_sum, hp0, hL1, val_one]
    have hsum1 : ∑ k ∈ Finset.range (N + 1), (k : ℝ) • (L (p N k) : B) = (N : ℝ) • y := by
      have hp1 : ∑ k ∈ Finset.range (N + 1), (k : ℝ) • p N k = (N : ℝ) • u :=
        Subtype.ext <| by
          rw [hcoe_sumA]
          simpa only [val_smul, p, N, smul_smul] using bernstein_first_moment x (m + 1)
      simp_rw [← val_smul, ← L.map_smul]
      rw [← hcoe_sumB, ← map_sum, hp1, L.map_smul, val_smul]
    have hsum2 : ∑ k ∈ Finset.range (N + 1), ((k : ℝ) ^ 2) • (L (p N k) : B) =
        ((N : ℝ) ^ 2) • (L (u ^ 2) : B) + (N : ℝ) • (L (u - u ^ 2) : B) := by
      have hp2 : ∑ k ∈ Finset.range (N + 1), ((k : ℝ) ^ 2) • p N k =
          ((N : ℝ) ^ 2) • (u ^ 2) + (N : ℝ) • (u - u ^ 2) :=
        Subtype.ext <| by
          rw [hcoe_sumA]
          simpa only [val_smul, p, N, smul_smul, AddSubgroup.coe_add, AddSubgroup.coe_sub,
            val_pow] using bernstein_second_moment x m
      simp_rw [← val_smul, ← L.map_smul]
      rw [← hcoe_sumB, ← map_sum, hp2, L.map_add, L.map_smul, L.map_smul,
        AddSubgroup.coe_add, val_smul, val_smul]
    have hS_eq : S = ((N : ℝ) ^ 2) • ((L (u ^ 2) : B) - y ^ 2) +
        (N : ℝ) • (L (u - u ^ 2) : B) := by
      have hexp (k : ℕ) :
          ((N : ℝ) • y - (k : ℝ) • (1 : B)) * (L (p N k) : B) *
              ((N : ℝ) • y - (k : ℝ) • (1 : B)) =
            ((N : ℝ) ^ 2) • (y * (L (p N k) : B) * y) -
              (N : ℝ) • (y * ((k : ℝ) • (L (p N k) : B)) + ((k : ℝ) • (L (p N k) : B)) * y) +
              ((k : ℝ) ^ 2) • (L (p N k) : B) := by
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
          smul_add, smul_smul, sq]
        module
      dsimp only [S]
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
        Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hsum0, mul_one, hsum1, hsum2, ← sq y]
      simp only [mul_smul_comm, smul_mul_assoc, ← sq y, smul_add, smul_sub, smul_smul]
      have hscal : (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 := (sq (N : ℝ)).symm
      rw [hscal]
      module
    have hscaled : 0 ≤ (((N : ℝ) ^ 2)⁻¹) • S := smul_nonneg (by positivity) hS_nonneg
    rw [hS_eq, smul_add, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hN_pos.ne'), one_smul,
      smul_smul] at hscaled
    have hinv : ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) = (N : ℝ)⁻¹ := by
      rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hN_pos.ne', mul_one]
    rwa [hinv] at hscaled
  have htend : Tendsto (fun m : ℕ ↦
      ((L (u ^ 2) : B) - y ^ 2) + ((m + 2 : ℕ) : ℝ)⁻¹ • (L (u - u ^ 2) : B))
      atTop (𝓝 ((L (u ^ 2) : B) - y ^ 2)) := by
    have hinv0 : Tendsto (fun m : ℕ ↦ (((m + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun m ↦ ?_
      simp only [Function.comp_apply, one_div]
      congr 1
      push_cast
      ring
    have hsum_tend := tendsto_const_nhds (x := (L (u ^ 2) : B) - y ^ 2).add
      (hinv0.smul_const (L (u - u ^ 2) : B))
    rwa [zero_smul, add_zero] at hsum_tend
  have hclosed : IsClosed (Set.Ici (0 : B)) := isClosed_Ici
  exact sub_nonneg.mp (hclosed.mem_of_tendsto htend (Eventually.of_forall hbound))

/-- **Kadison's unital order/Jordan theorem:** every surjective $\mathbb{R}$-linear isometry
$L : A_{\mathrm{sa}} \simeq_{\ell i} B_{\mathrm{sa}}$ between the self-adjoint parts of unital
$C^*$-algebras satisfying $L(1) = 1$ is a Jordan isomorphism. -/
theorem isJordanIso_of_linearIsometryEquiv_of_map_one
    (L : selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B) (hL1 : L 1 = 1) :
    IsJordanIso L.toLinearMap := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  let _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  have hsymm1 : L.symm 1 = 1 := by rw [← hL1, L.symm_apply_apply]
  have hunit_sq (u : selfAdjoint A) (hu0 : 0 ≤ (u : A)) (hu1 : (u : A) ≤ 1) :
      (L u : B) ^ 2 = (L (u ^ 2) : B) := by
    have hle1 : (L u : B) ^ 2 ≤ (L (u ^ 2) : B) := map_sq_le_of_unitInterval L hL1 hu0 hu1
    have hLu0 : 0 ≤ (L u : B) :=
      (nonneg_map_iff_of_linearIsometryEquiv_of_map_one L hL1 u).mpr hu0
    have hLu1 : (L u : B) ≤ 1 := by
      simpa [hL1] using (le_map_iff_of_linearIsometryEquiv_of_map_one L hL1 u 1).mpr hu1
    have hle2_A : (u ^ 2 : A) ≤ (L.symm ((L u) ^ 2) : A) := by
      have hsymm_sq := map_sq_le_of_unitInterval L.symm hsymm1 hLu0 hLu1
      simpa only [L.symm_apply_apply, val_pow] using hsymm_sq
    have hle2 : (L (u ^ 2) : B) ≤ (L u : B) ^ 2 := by
      have h := (le_map_iff_of_linearIsometryEquiv_of_map_one L hL1
        (u ^ 2) (L.symm ((L u) ^ 2))).mpr hle2_A
      simpa only [L.apply_symm_apply, val_pow] using h
    exact le_antisymm hle1 hle2
  refine ⟨(isJordanHom_iff_map_sq L.toLinearMap).mpr fun a ↦ ?_, L.bijective⟩
  let r : ℝ := ‖(a : A)‖ + 1
  have hr_pos : 0 < r := by positivity
  have h2r_pos : 0 < 2 * r := by positivity
  let u : selfAdjoint A := (2 * r)⁻¹ • (a + r • 1)
  have hr_ge : ‖(a : A)‖ ≤ r := by dsimp [r]; linarith
  have hu0 : 0 ≤ (u : A) := by
    have ha_ge : -(r • (1 : A)) ≤ (a : A) := by
      calc -(r • (1 : A)) ≤ -(‖(a : A)‖ • (1 : A)) :=
            neg_le_neg (smul_le_smul_of_nonneg_right hr_ge zero_le_one)
        _ = -algebraMap ℝ A ‖(a : A)‖ := by rw [Algebra.algebraMap_eq_smul_one]
        _ ≤ (a : A) := a.property.neg_algebraMap_norm_le_self
    exact smul_nonneg (inv_nonneg.mpr h2r_pos.le) (neg_le_iff_add_nonneg.mp ha_ge)
  have hu1 : (u : A) ≤ 1 := by
    have ha_le : (a : A) + r • (1 : A) ≤ (2 * r) • (1 : A) := by
      have h1 : (a : A) ≤ r • (1 : A) := by
        calc (a : A) ≤ algebraMap ℝ A ‖(a : A)‖ := a.property.le_algebraMap_norm_self
          _ = ‖(a : A)‖ • (1 : A) := Algebra.algebraMap_eq_smul_one _
          _ ≤ r • (1 : A) := smul_le_smul_of_nonneg_right hr_ge zero_le_one
      calc (a : A) + r • (1 : A) ≤ r • (1 : A) + r • (1 : A) := add_le_add h1 le_rfl
        _ = (2 * r) • (1 : A) := by rw [← add_smul, two_mul]
    calc (u : A) = (2 * r)⁻¹ • ((a : A) + r • (1 : A)) := rfl
      _ ≤ (2 * r)⁻¹ • ((2 * r) • (1 : A)) := smul_le_smul_of_nonneg_left ha_le (by positivity)
      _ = 1 := by rw [smul_smul, inv_mul_cancel₀ h2r_pos.ne', one_smul]
  have hu_sq := hunit_sq u hu0 hu1
  have ha_eq : a = (2 * r) • u - r • 1 := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ h2r_pos.ne', one_smul, add_sub_cancel_right]
  change (L (a ^ 2) : B) = (L a : B) ^ 2
  have ha_sq_eq : a ^ 2 = ((2 * r) ^ 2) • (u ^ 2) - (4 * r ^ 2) • u + (r ^ 2) • 1 :=
    Subtype.ext <| by
      rw [ha_eq]
      simp only [val_pow, AddSubgroup.coe_sub, AddSubgroup.coe_add, val_smul, val_one, sq,
        sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub, smul_smul]
      module
  rw [ha_sq_eq, map_add L, map_sub L, map_smul L ((2 * r) ^ 2) (u ^ 2),
    map_smul L (4 * r ^ 2) u, map_smul L (r ^ 2) 1, hL1,
    AddSubgroup.coe_add, AddSubgroup.coe_sub, val_smul, val_smul, val_smul, val_one, ← hu_sq]
  conv_rhs => rw [ha_eq, map_sub L, map_smul L (2 * r) u, map_smul L r 1, hL1]
  simp only [AddSubgroup.coe_sub, val_smul, val_one, sq, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, smul_sub, smul_smul]
  module

/-- For any surjective $\mathbb{R}$-linear isometry $L : A_{\mathrm{sa}} \simeq_{\ell i}
B_{\mathrm{sa}}$ between the self-adjoint parts of unital $C^*$-algebras, $s = L(1)$ satisfies
$s^2 = 1$ in $B$. -/
theorem map_one_sq_eq_one_of_linearIsometryEquiv (L : selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B) :
    (L 1 : B) ^ 2 = 1 := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  let _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  have hextrA (w₁ w₂ : selfAdjoint A) (hw₁ : ‖w₁‖ ≤ 1) (hw₂ : ‖w₂‖ ≤ 1)
      (hmid : (2⁻¹ : ℝ) • (w₁ + w₂) = 1) : w₁ = 1 := by
    have hle (w : selfAdjoint A) (hw : ‖w‖ ≤ 1) : 0 ≤ 1 - (w : A) := by
      have hw' : ‖(w : A)‖ ≤ 1 := hw
      refine sub_nonneg.mpr ?_
      calc (w : A) ≤ algebraMap ℝ A ‖(w : A)‖ := w.property.le_algebraMap_norm_self
        _ = ‖(w : A)‖ • (1 : A) := Algebra.algebraMap_eq_smul_one _
        _ ≤ 1 := by
              simpa only [one_smul] using smul_le_smul_of_nonneg_right hw' (zero_le_one' A)
    have h1 : 0 ≤ 1 - (w₁ : A) := hle w₁ hw₁
    have h2 : 0 ≤ 1 - (w₂ : A) := hle w₂ hw₂
    have hsum0 : (1 - (w₁ : A)) + (1 - (w₂ : A)) = 0 := by
      have hm := congrArg (fun x : selfAdjoint A ↦ (2 : ℝ) • (x : A)) hmid
      simp only [val_smul, AddSubgroup.coe_add, val_one, smul_smul] at hm
      norm_num at hm
      calc (1 - (w₁ : A)) + (1 - (w₂ : A)) = (2 : ℝ) • (1 : A) - ((w₁ : A) + (w₂ : A)) := by
            rw [two_smul]; abel
        _ = 0 := sub_eq_zero.mpr hm.symm
    have heq0 : 1 - (w₁ : A) = 0 := le_antisymm (by calc
      1 - (w₁ : A) ≤ (1 - (w₁ : A)) + (1 - (w₂ : A)) := le_add_of_nonneg_right h2
      _ = 0 := hsum0) h1
    exact Subtype.ext (sub_eq_zero.mp heq0).symm
  let s : selfAdjoint B := L 1
  have hs_norm : ‖s‖ ≤ 1 := by
    rw [L.norm_map]
    exact norm_one_le_one_cstar A
  have hs_normB : ‖(s : B)‖ ≤ 1 := hs_norm
  have hs_le1 : (s : B) ≤ 1 := by
    calc (s : B) ≤ algebraMap ℝ B ‖(s : B)‖ := s.property.le_algebraMap_norm_self
      _ = ‖(s : B)‖ • (1 : B) := Algebra.algebraMap_eq_smul_one _
      _ ≤ 1 := by
            simpa only [one_smul] using smul_le_smul_of_nonneg_right hs_normB (zero_le_one' B)
  have hs_ge_neg1 : (-1 : B) ≤ (s : B) := by
    calc (-1 : B) ≤ -(‖(s : B)‖ • (1 : B)) := by
          refine neg_le_neg ?_
          simpa only [one_smul] using smul_le_smul_of_nonneg_right hs_normB (zero_le_one' B)
      _ = -algebraMap ℝ B ‖(s : B)‖ := by rw [Algebra.algebraMap_eq_smul_one]
      _ ≤ (s : B) := s.property.neg_algebraMap_norm_le_self
  have h1_sub_sq : 0 ≤ 1 - (s : B) ^ 2 := by
    have hsq0 : 0 ≤ (s : B) ^ 2 := by
      rw [sq]
      nth_rw 1 [← s.property.star_eq]
      exact star_mul_self_nonneg (s : B)
    have hsq_norm : ‖(s : B) ^ 2‖ ≤ 1 := by
      calc ‖(s : B) ^ 2‖ ≤ ‖(s : B)‖ ^ 2 := norm_pow_le' _ (by norm_num)
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs_norm 2
        _ = 1 := one_pow 2
    exact sub_nonneg.mpr ((norm_le_one_iff_of_nonneg _ hsq0).mp hsq_norm)
  let d : selfAdjoint B := (2⁻¹ : ℝ) • (1 - s ^ 2)
  let u : selfAdjoint B := s + d
  let v : selfAdjoint B := s - d
  have hnorm_of_bounds (w : selfAdjoint B) (hlow : (-1 : B) ≤ (w : B)) (hhigh : (w : B) ≤ 1) :
      ‖w‖ ≤ 1 := by
    calc ‖(w : B)‖ ≤ max ‖(-1 : B)‖ ‖(1 : B)‖ := w.property.norm_le_max_of_le_of_le hlow hhigh
      _ ≤ 1 := by rw [norm_neg, max_self]; exact norm_one_le_one_cstar B
  have hu_norm : ‖u‖ ≤ 1 := by
    refine hnorm_of_bounds u ?_ ?_
    · rw [← sub_nonneg]
      have hrew : (u : B) - (-1 : B) = (1 + (s : B)) + (2⁻¹ : ℝ) • (1 - (s : B) ^ 2) := by
        simp only [u, d, AddSubgroup.coe_add, val_smul, AddSubgroup.coe_sub, val_one, val_pow]
        abel
      rw [hrew]
      exact add_nonneg (neg_le_iff_add_nonneg'.mp hs_ge_neg1)
        (smul_nonneg (by positivity) h1_sub_sq)
    · rw [← sub_nonneg]
      have hrew : 1 - (u : B) = (2⁻¹ : ℝ) • (star (1 - (s : B)) * (1 - (s : B))) := by
        simp only [u, d, AddSubgroup.coe_add, val_smul, AddSubgroup.coe_sub, val_one, val_pow,
          star_sub, star_one, s.property.star_eq, sub_mul, mul_sub, one_mul, mul_one]
        rw [← sq (s : B)]
        nth_rw 1 [← one_smul ℝ (1 : B)]
        module
      rw [hrew]
      exact smul_nonneg (by positivity) (star_mul_self_nonneg _)
  have hv_norm : ‖v‖ ≤ 1 := by
    refine hnorm_of_bounds v ?_ ?_
    · rw [← sub_nonneg]
      have hrew : (v : B) - (-1 : B) = (2⁻¹ : ℝ) • (star (1 + (s : B)) * (1 + (s : B))) := by
        simp only [v, d, AddSubgroup.coe_sub, val_smul, val_one, val_pow, star_add, star_one,
          s.property.star_eq, sub_neg_eq_add, add_mul, mul_add, one_mul, mul_one]
        rw [← sq (s : B)]
        nth_rw 2 [← one_smul ℝ (1 : B)]
        module
      rw [hrew]
      exact smul_nonneg (by positivity) (star_mul_self_nonneg _)
    · rw [← sub_nonneg]
      have hrew : 1 - (v : B) = (1 - (s : B)) + (2⁻¹ : ℝ) • (1 - (s : B) ^ 2) := by
        simp only [v, d, AddSubgroup.coe_sub, val_smul, val_one, val_pow]
        abel
      rw [hrew]
      exact add_nonneg (sub_nonneg.mpr hs_le1) (smul_nonneg (by positivity) h1_sub_sq)
  have hmid : (2⁻¹ : ℝ) • (L.symm u + L.symm v) = 1 := by
    apply L.injective
    rw [map_smul, map_add, L.apply_symm_apply, L.apply_symm_apply]
    change (2⁻¹ : ℝ) • ((s + d) + (s - d)) = s
    rw [add_add_sub_cancel, ← two_smul ℝ s, smul_smul]
    norm_num
  have hu_eq_s : u = s := by
    have h := hextrA (L.symm u) (L.symm v) (by rwa [L.symm.norm_map])
      (by rwa [L.symm.norm_map]) hmid
    simpa [s] using congrArg L h
  have hd0 : (1 : B) - (s : B) ^ 2 = 0 := by
    have h0 : d = 0 := add_eq_left.mp hu_eq_s
    have hval := congrArg (fun x : selfAdjoint B ↦ (2 : ℝ) • (x : B)) h0
    simp only [d, val_smul, AddSubgroup.coe_sub, val_one, val_pow, AddSubgroup.coe_zero,
      smul_zero, smul_smul] at hval
    norm_num at hval
    exact hval
  exact (sub_eq_zero.mp hd0).symm

/-- For any surjective $\mathbb{R}$-linear isometry $L : A_{\mathrm{sa}} \simeq_{\ell i}
B_{\mathrm{sa}}$ between the self-adjoint parts of unital $C^*$-algebras, $L(1)$ is a unitary
element of $B$. -/
theorem map_one_mem_unitary_of_linearIsometryEquiv (L : selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B) :
    (L 1 : B) ∈ unitary B := by
  rw [Unitary.mem_iff, (L 1).property.star_eq, ← sq]
  exact ⟨map_one_sq_eq_one_of_linearIsometryEquiv L, map_one_sq_eq_one_of_linearIsometryEquiv L⟩

/-- For any surjective $\mathbb{R}$-linear isometry $L : A_{\mathrm{sa}} \simeq_{\ell i}
B_{\mathrm{sa}}$ between the self-adjoint parts of unital $C^*$-algebras, $L(1)$ lies in the
center of $B$. -/
theorem map_one_mem_center_of_linearIsometryEquiv (L : selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B) :
    (L 1 : B) ∈ Subring.center B := by
  let s : selfAdjoint B := L 1
  have hs_sq : (s : B) * (s : B) = 1 := by
    simpa [sq] using map_one_sq_eq_one_of_linearIsometryEquiv L
  have hsa_comm (y : selfAdjoint B) : (s : B) * (y : B) = (y : B) * (s : B) := by
    let z : B := Complex.I • ((s : B) * (y : B) - (y : B) * (s : B))
    have hz_sa : IsSelfAdjoint z := by
      change star z = z
      simp only [z, star_smul, star_sub, star_mul, s.property.star_eq, y.property.star_eq,
        Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
    have hanti : (s : B) * z + z * (s : B) = 0 := by
      simp only [z, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, ← smul_add]
      have hcancel : (s : B) * ((s : B) * (y : B)) - (s : B) * ((y : B) * (s : B)) +
          ((s : B) * (y : B) * (s : B) - (y : B) * (s : B) * (s : B)) = 0 := by
        simp only [← mul_assoc, hs_sq, one_mul]
        rw [mul_assoc (y : B) (s : B) (s : B), hs_sq, mul_one]
        abel
      rw [hcancel, smul_zero]
    have hz0 : z = 0 := by
      by_contra hz_ne
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      let z₁ : selfAdjoint B := ‖z‖⁻¹ • ⟨z, hz_sa⟩
      have hz₁_norm : ‖z₁‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos)]
        exact inv_mul_cancel₀ hz_pos.ne'
      have hz₁_anti : (s : B) * (z₁ : B) + (z₁ : B) * (s : B) = 0 := by
        simp only [z₁, val_smul, mul_smul_comm, smul_mul_assoc, ← smul_add, hanti, smul_zero]
      let a : selfAdjoint A := L.symm z₁
      have ha_norm : ‖(a : A)‖ = 1 := by
        change ‖a‖ = 1
        rw [L.symm.norm_map, hz₁_norm]
      have hA_nontriv : Nontrivial A :=
        ⟨(a : A), 0, fun h0 ↦ by rw [h0, norm_zero] at ha_norm; norm_num at ha_norm⟩
      have hspec := norm_or_neg_norm_mem_spectrum (a : A) a.property
      rw [ha_norm] at hspec
      have hB_one : ‖(1 : B)‖ ≤ 1 := by
        obtain (_ | _) := subsingleton_or_nontrivial B
        · simp [Subsingleton.elim (1 : B) 0]
        · simp
      rcases hspec with hpos | hneg
      · have h2spec : (2 : ℝ) ∈ spectrum ℝ ((1 : A) + (a : A)) := by
          rw [spectrum.mem_iff] at hpos ⊢
          have heq : algebraMap ℝ A 2 - ((1 : A) + (a : A)) = algebraMap ℝ A 1 - (a : A) := by
            rw [(by norm_num : (2 : ℝ) = 1 + 1), map_add, map_one]
            abel
          rwa [heq]
        have h2le : 2 ≤ ‖(1 : A) + (a : A)‖ := by
          simpa using spectrum.norm_le_norm_of_mem h2spec
        have hL_norm : ‖(1 : A) + (a : A)‖ = ‖(s : B) + (z₁ : B)‖ := by
          calc ‖(1 : A) + (a : A)‖ = ‖(1 + a : selfAdjoint A)‖ := rfl
            _ = ‖L (1 + a)‖ := (L.norm_map _).symm
            _ = ‖(s : B) + (z₁ : B)‖ := by simp [s, a]
        rw [hL_norm] at h2le
        have hsq_le : ‖(s : B) + (z₁ : B)‖ ^ 2 ≤ 2 := by
          rw [sq, ← CStarRing.norm_star_mul_self, star_add, s.property.star_eq, z₁.property.star_eq]
          have hexp : ((s : B) + (z₁ : B)) * ((s : B) + (z₁ : B)) =
              (1 : B) + (z₁ : B) * (z₁ : B) := by
            calc ((s : B) + (z₁ : B)) * ((s : B) + (z₁ : B))
                = (s : B) * (s : B) + ((s : B) * (z₁ : B) + (z₁ : B) * (s : B)) +
                    (z₁ : B) * (z₁ : B) := by simp only [add_mul, mul_add]; abel
              _ = (1 : B) + (z₁ : B) * (z₁ : B) := by rw [hs_sq, hz₁_anti, add_zero]
          rw [hexp]
          calc ‖(1 : B) + (z₁ : B) * (z₁ : B)‖
              ≤ ‖(1 : B)‖ + ‖(z₁ : B) * (z₁ : B)‖ := norm_add_le _ _
            _ ≤ 1 + ‖(z₁ : B)‖ * ‖(z₁ : B)‖ := add_le_add hB_one (norm_mul_le _ _)
            _ = 2 := by change 1 + ‖z₁‖ * ‖z₁‖ = 2; rw [hz₁_norm]; norm_num
        nlinarith [norm_nonneg ((s : B) + (z₁ : B))]
      · have h2spec : (2 : ℝ) ∈ spectrum ℝ ((1 : A) - (a : A)) := by
          rw [spectrum.mem_iff] at hneg ⊢
          have heq : algebraMap ℝ A 2 - ((1 : A) - (a : A)) =
              -(algebraMap ℝ A (-1) - (a : A)) := by
            rw [(by norm_num : (2 : ℝ) = 1 + 1), map_add, map_neg, map_one]
            abel
          rwa [heq, IsUnit.neg_iff]
        have h2le : 2 ≤ ‖(1 : A) - (a : A)‖ := by
          simpa using spectrum.norm_le_norm_of_mem h2spec
        have hL_norm : ‖(1 : A) - (a : A)‖ = ‖(s : B) - (z₁ : B)‖ := by
          calc ‖(1 : A) - (a : A)‖ = ‖(1 - a : selfAdjoint A)‖ := rfl
            _ = ‖L (1 - a)‖ := (L.norm_map _).symm
            _ = ‖(s : B) - (z₁ : B)‖ := by simp [s, a]
        rw [hL_norm] at h2le
        have hsq_le : ‖(s : B) - (z₁ : B)‖ ^ 2 ≤ 2 := by
          rw [sq, ← CStarRing.norm_star_mul_self, star_sub, s.property.star_eq, z₁.property.star_eq]
          have hexp : ((s : B) - (z₁ : B)) * ((s : B) - (z₁ : B)) =
              (1 : B) + (z₁ : B) * (z₁ : B) := by
            calc ((s : B) - (z₁ : B)) * ((s : B) - (z₁ : B))
                = (s : B) * (s : B) - ((s : B) * (z₁ : B) + (z₁ : B) * (s : B)) +
                    (z₁ : B) * (z₁ : B) := by simp only [sub_mul, mul_sub]; abel
              _ = (1 : B) + (z₁ : B) * (z₁ : B) := by rw [hs_sq, hz₁_anti, sub_zero]
          rw [hexp]
          calc ‖(1 : B) + (z₁ : B) * (z₁ : B)‖
              ≤ ‖(1 : B)‖ + ‖(z₁ : B) * (z₁ : B)‖ := norm_add_le _ _
            _ ≤ 1 + ‖(z₁ : B)‖ * ‖(z₁ : B)‖ := add_le_add hB_one (norm_mul_le _ _)
            _ = 2 := by change 1 + ‖z₁‖ * ‖z₁‖ = 2; rw [hz₁_norm]; norm_num
        nlinarith [norm_nonneg ((s : B) - (z₁ : B))]
    have hsub0 : (s : B) * (y : B) - (y : B) * (s : B) = 0 :=
      (smul_eq_zero.mp hz0).resolve_left Complex.I_ne_zero
    exact sub_eq_zero.mp hsub0
  rw [Subring.mem_center_iff]
  intro x
  change x * (s : B) = (s : B) * x
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart x]
  conv_rhs => rw [← realPart_add_I_smul_imaginaryPart x]
  rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hsa_comm (ℜ x), hsa_comm (ℑ x)]

/-- The canonical unital Jordan isometric equivalence $J(a) = L(1) L(a)$ extracted from an
arbitrary surjective $\mathbb{R}$-linear isometry $L : A_{\mathrm{sa}} \simeq_{\ell i}
B_{\mathrm{sa}}$ between the self-adjoint parts of unital $C^*$-algebras. -/
noncomputable def kadisonJordanEquiv (L : selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B) :
    selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B := by
  let s : selfAdjoint B := L 1
  have hs_sq : (s : B) * (s : B) = 1 := by
    simpa [sq] using map_one_sq_eq_one_of_linearIsometryEquiv L
  have hs_center : ∀ b : B, b * (s : B) = (s : B) * b :=
    Subring.mem_center_iff.mp (map_one_mem_center_of_linearIsometryEquiv L)
  have hs_sa (y : selfAdjoint B) : IsSelfAdjoint ((s : B) * (y : B)) := by
    rw [IsSelfAdjoint, star_mul, y.property.star_eq, s.property.star_eq, hs_center (y : B)]
  have hs_norm : ‖(s : B)‖ ≤ 1 := by
    change ‖L 1‖ ≤ 1
    rw [L.norm_map]
    change ‖(1 : A)‖ ≤ 1
    obtain (_ | _) := subsingleton_or_nontrivial A
    · simp [Subsingleton.elim (1 : A) 0]
    · simp
  let mulS : selfAdjoint B ≃ₗᵢ[ℝ] selfAdjoint B :=
    { toFun := fun y ↦ ⟨(s : B) * (y : B), hs_sa y⟩
      invFun := fun y ↦ ⟨(s : B) * (y : B), hs_sa y⟩
      left_inv := fun y ↦ Subtype.ext <| by simp [← mul_assoc, hs_sq]
      right_inv := fun y ↦ Subtype.ext <| by simp [← mul_assoc, hs_sq]
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| mul_add (s : B) (y₁ : B) (y₂ : B)
      map_smul' := fun r y ↦ Subtype.ext <| mul_smul_comm r (s : B) (y : B)
      norm_map' := fun y ↦ by
        apply le_antisymm
        · calc ‖(s : B) * (y : B)‖ ≤ ‖(s : B)‖ * ‖(y : B)‖ := norm_mul_le _ _
            _ ≤ 1 * ‖(y : B)‖ := mul_le_mul_of_nonneg_right hs_norm (norm_nonneg _)
            _ = ‖y‖ := one_mul _
        · calc ‖(y : B)‖ = ‖(s : B) * ((s : B) * (y : B))‖ := by rw [← mul_assoc, hs_sq, one_mul]
            _ ≤ ‖(s : B)‖ * ‖(s : B) * (y : B)‖ := norm_mul_le _ _
            _ ≤ 1 * ‖(s : B) * (y : B)‖ := mul_le_mul_of_nonneg_right hs_norm (norm_nonneg _)
            _ = ‖(s : B) * (y : B)‖ := one_mul _ }
  exact L.trans mulS

/-- Unfolding of `CStarAlgebra.kadisonJordanEquiv` in $B$. -/
theorem kadisonJordanEquiv_def (L : selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B) (a : selfAdjoint A) :
    (kadisonJordanEquiv L a : B) = (L 1 : B) * (L a : B) := rfl

@[simp, grind =]
theorem val_kadisonJordanEquiv_apply (L : selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B)
    (a : selfAdjoint A) :
    (kadisonJordanEquiv L a : B) = (L 1 : B) * (L a : B) := rfl

@[simp, grind =]
theorem kadisonJordanEquiv_one (L : selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B) :
    kadisonJordanEquiv L 1 = 1 :=
  Subtype.ext <| by simpa [sq] using map_one_sq_eq_one_of_linearIsometryEquiv L

/-- The normalized isometric equivalence `kadisonJordanEquiv L` is a Jordan isomorphism. -/
theorem isJordanIso_kadisonJordanEquiv (L : selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B) :
    IsJordanIso (kadisonJordanEquiv L).toLinearMap :=
  isJordanIso_of_linearIsometryEquiv_of_map_one (kadisonJordanEquiv L) (kadisonJordanEquiv_one L)

/-- Factorization $L(a) = L(1) \cdot J(a)$ of a surjective self-adjoint linear isometry $L$ into the
central self-adjoint unitary $L(1)$ and the unital Jordan isomorphism `kadisonJordanEquiv L`. -/
theorem coe_apply_eq_map_one_mul_kadisonJordanEquiv (L : selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B)
    (a : selfAdjoint A) :
    (L a : B) = (L 1 : B) * (kadisonJordanEquiv L a : B) := by
  have hs_sq : (L 1 : B) * (L 1 : B) = 1 := by
    simpa [sq] using map_one_sq_eq_one_of_linearIsometryEquiv L
  rw [val_kadisonJordanEquiv_apply, ← mul_assoc, hs_sq, one_mul]

/-- **Kadison's Banach–Stone theorem on self-adjoint parts:** every surjective $\mathbb{R}$-linear
isometry $L : A_{\mathrm{sa}} \simeq_{\ell i} B_{\mathrm{sa}}$ between the self-adjoint parts of
unital $C^*$-algebras factors as $L(a) = s \cdot J(a)$, where $s = L(1) \in B_{\mathrm{sa}}$ is a
central self-adjoint unitary ($s^2 = 1$, $s \in \mathcal{U}(B) \cap Z(B)$) and
$J : A_{\mathrm{sa}} \simeq_{\ell i} B_{\mathrm{sa}}$ is a unital isometric Jordan isomorphism. -/
theorem exists_centralSymmetry_jordanIso_of_linearIsometryEquiv
    (L : selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B) :
    ∃ (s : selfAdjoint B) (J : selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint B),
      s = L 1 ∧ (s : B) ^ 2 = 1 ∧ (s : B) ∈ unitary B ∧ (s : B) ∈ Subring.center B ∧
      J 1 = 1 ∧ IsJordanIso J.toLinearMap ∧
      ∀ a : selfAdjoint A, (L a : B) = (s : B) * (J a : B) :=
  ⟨L 1, kadisonJordanEquiv L, rfl, map_one_sq_eq_one_of_linearIsometryEquiv L,
    map_one_mem_unitary_of_linearIsometryEquiv L, map_one_mem_center_of_linearIsometryEquiv L,
    kadisonJordanEquiv_one L, isJordanIso_kadisonJordanEquiv L,
    coe_apply_eq_map_one_mul_kadisonJordanEquiv L⟩

end KadisonBanachStone

/-! ### Section 5: Concrete Non-Commutative Witness on $2 \times 2$ $C^*$-Matrices -/

section MatrixTwoWitness

/-- The matrix transpose $M \mapsto M^{\mathsf{T}}$ restricted to the self-adjoint part of the
unital $C^*$-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
def cstarMatrixTwoTranspose :
    selfAdjoint (CStarMatrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ]
      selfAdjoint (CStarMatrix (Fin 2) (Fin 2) ℂ) where
  toFun M := ⟨(M : CStarMatrix (Fin 2) (Fin 2) ℂ).transpose, by
    rw [selfAdjoint.mem_iff]
    ext i j
    rw [CStarMatrix.star_apply, CStarMatrix.transpose_apply,
      CStarMatrix.star_apply_of_isSelfAdjoint M.property, CStarMatrix.transpose_apply]⟩
  map_add' M₁ M₂ := Subtype.ext <| CStarMatrix.ext fun _ _ ↦ rfl
  map_smul' r M := Subtype.ext <| CStarMatrix.ext fun _ _ ↦ rfl

/-- Unfolding of `CStarAlgebra.cstarMatrixTwoTranspose` in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem cstarMatrixTwoTranspose_def (M : selfAdjoint (CStarMatrix (Fin 2) (Fin 2) ℂ)) :
    (cstarMatrixTwoTranspose M : CStarMatrix (Fin 2) (Fin 2) ℂ) =
      (M : CStarMatrix (Fin 2) (Fin 2) ℂ).transpose := rfl

@[simp, grind =]
theorem val_cstarMatrixTwoTranspose_apply (M : selfAdjoint (CStarMatrix (Fin 2) (Fin 2) ℂ)) :
    (cstarMatrixTwoTranspose M : CStarMatrix (Fin 2) (Fin 2) ℂ) =
      (M : CStarMatrix (Fin 2) (Fin 2) ℂ).transpose := rfl

/-- The transpose map on `selfAdjoint (CStarMatrix (Fin 2) (Fin 2) ℂ)` is a Jordan isomorphism. -/
theorem isJordanIso_cstarMatrixTwoTranspose : IsJordanIso cstarMatrixTwoTranspose := by
  have htr_mul (X Y : CStarMatrix (Fin 2) (Fin 2) ℂ) :
      (X * Y).transpose = Y.transpose * X.transpose := by
    ext i k
    simp only [CStarMatrix.transpose_apply, CStarMatrix.mul_apply, mul_comm]
  have hinvol : Function.Involutive cstarMatrixTwoTranspose :=
    fun M ↦ Subtype.ext <| CStarMatrix.ext fun _ _ ↦ rfl
  refine ⟨fun a b ↦ Subtype.ext ?_, hinvol.bijective⟩
  ext i j
  let aM : CStarMatrix (Fin 2) (Fin 2) ℂ := a
  let bM : CStarMatrix (Fin 2) (Fin 2) ℂ := b
  have hab : (aM * bM + bM * aM).transpose =
      aM.transpose * bM.transpose + bM.transpose * aM.transpose := by
    calc (aM * bM + bM * aM).transpose
        = (aM * bM).transpose + (bM * aM).transpose := CStarMatrix.ext fun _ _ ↦ rfl
      _ = _ := by rw [htr_mul, htr_mul, add_comm]
  simp only [val_cstarMatrixTwoTranspose_apply, val_jordanMul]
  change (2⁻¹ : ℝ) • ((aM * bM + bM * aM).transpose i j) = _
  rw [hab]
  rfl

/-- Concrete non-commutative witness: `cstarMatrixTwoTranspose` on
`selfAdjoint (CStarMatrix (Fin 2) (Fin 2) ℂ)` is a Jordan isomorphism whose complexification is not
multiplicative. -/
theorem cstarMatrixTwoTranspose_witness :
    IsJordanIso cstarMatrixTwoTranspose ∧
      ∃ X Y : CStarMatrix (Fin 2) (Fin 2) ℂ,
        complexify cstarMatrixTwoTranspose (X * Y) ≠
          complexify cstarMatrixTwoTranspose X * complexify cstarMatrixTwoTranspose Y := by
  let trLin : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
    { toFun := CStarMatrix.transpose
      map_add' := fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ rfl }
  have htr_eq : complexify cstarMatrixTwoTranspose = trLin :=
    (eq_complexify_of_coe_eq fun M ↦ rfl).symm
  refine ⟨isJordanIso_cstarMatrixTwoTranspose,
    CStarMatrix.ofMatrix (Matrix.single 0 1 (1 : ℂ)),
    CStarMatrix.ofMatrix (Matrix.single 1 0 (1 : ℂ)), fun hmul ↦ ?_⟩
  rw [htr_eq] at hmul
  have h00 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hmul
  simp [trLin, CStarMatrix.mul_apply, Matrix.single] at h00

end MatrixTwoWitness

end CStarAlgebra
