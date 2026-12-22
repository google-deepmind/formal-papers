module

public import TauCeti.RepresentationTheory.InvariantForm.Hermitian

import TauCeti.LinearAlgebra.SesquilinearForm.Separating
import TauCeti.RepresentationTheory.ContravariantForm

/-!
# Sesquilinear Pairings, Contravariant Forms, and Hermitian Semisimplicity

This module defines the conjugate-transpose flip `PaperLib.LinearMap.sesqAdjoint` of a sesquilinear
pairing `S : V →ₗ⋆[R] W →ₗ[R] R`, develops contravariant sesquilinear pairings on star-monoid
representations, extends the functorial and radical theory of
`TauCeti.Representation.IsInvariantSesqForm`, and proves irreducible nondegeneracy, Schur
uniqueness, complex Cartesian Hermitian decomposition, and orthogonal-complement semisimplicity
under anisotropic invariant Hermitian forms, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.LinearMap.sesqAdjoint`, `PaperLib.LinearMap.sesqOrthogonal`,
  `PaperLib.LinearMap.hermitianRealPart`, `PaperLib.LinearMap.hermitianImagPart`:
  conjugate-transpose flip, sesquilinear orthogonal complement, and Cartesian Hermitian real and
  imaginary parts.
* `PaperLib.Representation.IsContravariantSesqPairing`,
  `PaperLib.Representation.IsContravariantSesqForm`,
  `PaperLib.Representation.contravariantSesqPairings`: contravariant sesquilinear pairings and
  forms on star-monoid representations.
* `PaperLib.Representation.invariantSesqFormsCongr`,
  `PaperLib.Representation.IsInvariantSesqForm.kerSubrepresentation`,
  `PaperLib.Representation.IsInvariantSesqForm.sesqAdjointKerSubrepresentation`,
  `PaperLib.Representation.IsContravariantSesqPairing.kerSubrepresentation`,
  `PaperLib.Representation.IsContravariantSesqPairing.sesqAdjointKerSubrepresentation`:
  congruence transport and left and right radical subrepresentations.
* `PaperLib.Representation.IsInvariantSesqForm.orthogonalSubrepresentation`,
  `PaperLib.Representation.IsContravariantSesqForm.orthogonalSubrepresentation`: orthogonal
  complement subrepresentations for invariant and contravariant sesquilinear forms.

## Main results

* `PaperLib.LinearMap.isSymm_iff_sesqAdjoint_eq_self`,
  `PaperLib.LinearMap.eq_hermitianRealPart_and_eq_hermitianImagPart_iff`: Hermitian symmetry and
  uniqueness of the Cartesian Hermitian decomposition.
* `PaperLib.Representation.IsContravariantSesqForm.exists_eq_smul`,
  `PaperLib.Representation.IsInvariantSesqForm.exists_eq_smul`,
  `PaperLib.Representation.IsInvariantSesqForm.invariantSesqForms_eq_span`,
  `PaperLib.Representation.finiteDimensional_invariantSesqForms`,
  `PaperLib.Representation.finrank_invariantSesqForms_le_one`,
  `PaperLib.Representation.invariantSesqForms_ne_bot_iff_exists_isSymm`: Schur uniqueness,
  one-dimensionality on irreducibles, and Hermitian reduction over `ℂ`.
* `PaperLib.Representation.IsInvariantSesqForm.isCompl_orthogonalSubrepresentation`,
  `PaperLib.Representation.IsInvariantSesqForm.isSemisimpleRepresentation`,
  `PaperLib.Representation.isSemisimpleRepresentation_complex_of_finite`: orthogonal-complement
  splitting and Maschke-Weyl semisimplicity over `ℂ`.

## References

* Nicolas Bourbaki, *Algèbre. Chapitre IX*, Springer, 2007, ISBN 978-3-540-35338-6.
* Winfried Scharlau, *Quadratic and Hermitian Forms*, Springer, 1985,
  `doi:10.1007/978-3-642-69971-9`.
* Jean-Pierre Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics,
  Vol. 42, Springer, 1977, `ISBN 978-0-387-90190-9`, `doi:10.1007/978-1-4684-9458-7`.
* I. Martin Isaacs, *Character Theory of Finite Groups*, American Mathematical Society, 2006,
  `ISBN 9780821842294`, `doi:10.1090/chel/359`.
* William Fulton and Joe Harris, *Representation Theory: A First Course*, Graduate Texts in
  Mathematics, Vol. 129, Springer, 2004, `ISBN 0-387-97495-4`, `doi:10.1007/978-1-4612-0979-9`.
-/

public section

open scoped MonoidAlgebra

/-! ### Conjugate-transpose flip, Cartesian Hermitian parts, and sesquilinear orthogonality -/

namespace PaperLib.LinearMap

section SesqAdjoint

variable {R V W : Type*} [CommSemiring R] [StarRing R]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- The **conjugate-transpose flip** of a sesquilinear pairing `S : V →ₗ⋆[R] W →ₗ[R] R`, sending
`(w, v)` to `star (S v w)`. -/
def sesqAdjoint (S : V →ₗ⋆[R] W →ₗ[R] R) : W →ₗ⋆[R] V →ₗ[R] R :=
  S.flip.compr₂ₛₗ (starRingEnd R).toSemilinearMap

/-- Unfolding formula for `PaperLib.LinearMap.sesqAdjoint`. -/
theorem sesqAdjoint_def (S : V →ₗ⋆[R] W →ₗ[R] R) :
    sesqAdjoint S = S.flip.compr₂ₛₗ (starRingEnd R).toSemilinearMap := (rfl)

/-- Pointwise evaluation of `PaperLib.LinearMap.sesqAdjoint`. -/
@[simp, grind =]
theorem sesqAdjoint_apply (S : V →ₗ⋆[R] W →ₗ[R] R) (w : W) (v : V) :
    sesqAdjoint S w v = star (S v w) := (rfl)

/-- The conjugate-transpose flip is involutive. -/
@[simp]
theorem sesqAdjoint_sesqAdjoint (S : V →ₗ⋆[R] W →ₗ[R] R) :
    sesqAdjoint (sesqAdjoint S) = S := by ext v w; simp

/-- The conjugate-transpose flip of the zero sesquilinear pairing is zero. -/
@[simp]
theorem sesqAdjoint_zero : sesqAdjoint (0 : V →ₗ⋆[R] W →ₗ[R] R) = 0 := by ext w v; simp

/-- The conjugate-transpose flip distributes over addition of sesquilinear pairings. -/
theorem sesqAdjoint_add (S T : V →ₗ⋆[R] W →ₗ[R] R) :
    sesqAdjoint (S + T) = sesqAdjoint S + sesqAdjoint T := by ext w v; simp

/-- Scaling a sesquilinear pairing by `c` scales its conjugate-transpose flip by `star c`. -/
theorem sesqAdjoint_smul (c : R) (S : V →ₗ⋆[R] W →ₗ[R] R) :
    sesqAdjoint (c • S) = star c • sesqAdjoint S := by ext w v; simp

/-- The conjugate-transpose flip `sesqAdjoint S` vanishes if and only if `S` vanishes. -/
@[simp]
theorem sesqAdjoint_eq_zero {S : V →ₗ⋆[R] W →ₗ[R] R} : sesqAdjoint S = 0 ↔ S = 0 :=
  ⟨fun h ↦ by rw [← sesqAdjoint_sesqAdjoint S, h, sesqAdjoint_zero],
    fun h ↦ by rw [h, sesqAdjoint_zero]⟩

/-- A sesquilinear form `H : V →ₗ⋆[R] V →ₗ[R] R` is Hermitian (`IsSymm`) if and only if it equals
its own conjugate-transpose flip `sesqAdjoint H`. -/
theorem isSymm_iff_sesqAdjoint_eq_self {H : V →ₗ⋆[R] V →ₗ[R] R} :
    H.IsSymm ↔ sesqAdjoint H = H := by
  rw [_root_.LinearMap.isSymm_def, _root_.LinearMap.ext_iff₂]
  exact ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

/-- The conjugate-transpose flip of a Hermitian sesquilinear form is Hermitian. -/
theorem isSymm_sesqAdjoint {H : V →ₗ⋆[R] V →ₗ[R] R} (hH : H.IsSymm) :
    (sesqAdjoint H).IsSymm := by rwa [isSymm_iff_sesqAdjoint_eq_self.mp hH]

/-- The conjugate-transpose flip `sesqAdjoint H` is Hermitian if and only if `H` is Hermitian. -/
@[simp]
theorem isSymm_sesqAdjoint_iff {H : V →ₗ⋆[R] V →ₗ[R] R} :
    (sesqAdjoint H).IsSymm ↔ H.IsSymm := by
  rw [isSymm_iff_sesqAdjoint_eq_self, sesqAdjoint_sesqAdjoint,
    isSymm_iff_sesqAdjoint_eq_self, eq_comm]

end SesqAdjoint

section SesqAdjointGroup

variable {R V W : Type*} [CommRing R] [StarRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The conjugate-transpose flip commutes with negation of sesquilinear pairings. -/
@[simp]
theorem sesqAdjoint_neg (S : V →ₗ⋆[R] W →ₗ[R] R) :
    sesqAdjoint (-S) = -sesqAdjoint S := by ext; simp

/-- The conjugate-transpose flip commutes with subtraction of sesquilinear pairings. -/
theorem sesqAdjoint_sub (S T : V →ₗ⋆[R] W →ₗ[R] R) :
    sesqAdjoint (S - T) = sesqAdjoint S - sesqAdjoint T := by ext w v; simp

end SesqAdjointGroup

section CartesianHermitian

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The **Cartesian Hermitian real part** `(2⁻¹ : ℂ) • (H + sesqAdjoint H)` of `H`. -/
noncomputable def hermitianRealPart (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
  (2⁻¹ : ℂ) • (H + sesqAdjoint H)

/-- Unfolding formula for `PaperLib.LinearMap.hermitianRealPart`. -/
theorem hermitianRealPart_def (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) :
    hermitianRealPart H = (2⁻¹ : ℂ) • (H + sesqAdjoint H) := (rfl)

/-- Pointwise evaluation of `PaperLib.LinearMap.hermitianRealPart`. -/
@[simp, grind =]
theorem hermitianRealPart_apply (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (x y : V) :
    hermitianRealPart H x y = 2⁻¹ * (H x y + star (H y x)) := (rfl)

/-- The **Cartesian Hermitian imaginary part** `(-I / 2) • (H - sesqAdjoint H)` of `H`. -/
noncomputable def hermitianImagPart (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
  ((-Complex.I / 2) : ℂ) • (H - sesqAdjoint H)

/-- Unfolding formula for `PaperLib.LinearMap.hermitianImagPart`. -/
theorem hermitianImagPart_def (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) :
    hermitianImagPart H = ((-Complex.I / 2) : ℂ) • (H - sesqAdjoint H) := (rfl)

/-- Pointwise evaluation of `PaperLib.LinearMap.hermitianImagPart`. -/
@[simp, grind =]
theorem hermitianImagPart_apply (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (x y : V) :
    hermitianImagPart H x y = (-Complex.I / 2) * (H x y - star (H y x)) := (rfl)

/-- The Cartesian Hermitian real part of any complex sesquilinear form is Hermitian (`IsSymm`). -/
theorem isSymm_hermitianRealPart (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : (hermitianRealPart H).IsSymm := by
  rw [isSymm_iff_sesqAdjoint_eq_self, hermitianRealPart_def, sesqAdjoint_smul, sesqAdjoint_add,
    sesqAdjoint_sesqAdjoint, add_comm]
  congr 1; simp

/-- The Cartesian Hermitian imaginary part of any complex sesquilinear form is Hermitian. -/
theorem isSymm_hermitianImagPart (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : (hermitianImagPart H).IsSymm where
  eq x y := by
    simp only [hermitianImagPart_apply, Complex.star_def, map_mul, map_div₀, map_neg, map_sub,
      Complex.conj_conj, Complex.conj_I, map_ofNat]
    ring

/-- Every `H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ` splits as `hermitianRealPart H + I • hermitianImagPart H`. -/
@[simp]
theorem hermitianRealPart_add_I_smul_hermitianImagPart (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) :
    hermitianRealPart H + Complex.I • hermitianImagPart H = H := by
  ext x y
  simp only [_root_.LinearMap.add_apply, _root_.LinearMap.smul_apply, hermitianRealPart_apply,
    hermitianImagPart_apply, smul_eq_mul]
  have hI : Complex.I * (-Complex.I / 2) = (2⁻¹ : ℂ) := by
    calc Complex.I * (-Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
      _ = 2⁻¹ := by rw [Complex.I_mul_I]; norm_num
  rw [← mul_assoc, hI]; ring

/-- **Uniqueness of the Cartesian Hermitian decomposition**: for Hermitian (`IsSymm`) complex
sesquilinear forms `H₁` and `H₂`, `H₁ + I • H₂ = H` holds if and only if
`H₁ = hermitianRealPart H` and `H₂ = hermitianImagPart H`. -/
theorem eq_hermitianRealPart_and_eq_hermitianImagPart_iff
    {H H₁ H₂ : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hH₁ : H₁.IsSymm) (hH₂ : H₂.IsSymm) :
    H₁ + Complex.I • H₂ = H ↔ H₁ = hermitianRealPart H ∧ H₂ = hermitianImagPart H := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by
    rw [h₁, h₂, hermitianRealPart_add_I_smul_hermitianImagPart]⟩
  have hadj : H₁ - Complex.I • H₂ = sesqAdjoint H := by
    calc H₁ - Complex.I • H₂
        = sesqAdjoint H₁ + sesqAdjoint (Complex.I • H₂) := by
          rw [isSymm_iff_sesqAdjoint_eq_self.mp hH₁, sesqAdjoint_smul,
            isSymm_iff_sesqAdjoint_eq_self.mp hH₂, Complex.star_def, Complex.conj_I, neg_smul,
            sub_eq_add_neg]
      _ = sesqAdjoint H := by rw [← sesqAdjoint_add, h]
  refine ⟨_root_.LinearMap.ext₂ fun x y ↦ ?_, _root_.LinearMap.ext₂ fun x y ↦ ?_⟩
  · have hxy := DFunLike.congr_fun (DFunLike.congr_fun h x) y
    have hyx := DFunLike.congr_fun (DFunLike.congr_fun hadj x) y
    simp only [_root_.LinearMap.add_apply, _root_.LinearMap.sub_apply,
      _root_.LinearMap.smul_apply, smul_eq_mul, sesqAdjoint_apply] at hxy hyx
    rw [hermitianRealPart_apply]; linear_combination (hxy + hyx) / 2
  · have hxy := DFunLike.congr_fun (DFunLike.congr_fun h x) y
    have hyx := DFunLike.congr_fun (DFunLike.congr_fun hadj x) y
    simp only [_root_.LinearMap.add_apply, _root_.LinearMap.sub_apply,
      _root_.LinearMap.smul_apply, smul_eq_mul, sesqAdjoint_apply] at hxy hyx
    rw [hermitianImagPart_apply]
    linear_combination (-Complex.I / 2) * (hxy - hyx) + H₂ x y * Complex.I_sq

end CartesianHermitian

section SesqOrthogonal

variable {R V : Type*} [CommSemiring R] [StarRing R] [AddCommMonoid V] [Module R V]

/-- The right **sesquilinear orthogonal complement** `{v : V | ∀ w ∈ W, H w v = 0}` of `W ≤ V`. -/
def sesqOrthogonal (H : V →ₗ⋆[R] V →ₗ[R] R) (W : Submodule R V) : Submodule R V :=
  W.orthogonalBilin H

/-- Unfolding formula for `PaperLib.LinearMap.sesqOrthogonal`. -/
theorem sesqOrthogonal_def (H : V →ₗ⋆[R] V →ₗ[R] R) (W : Submodule R V) :
    sesqOrthogonal H W = W.orthogonalBilin H := (rfl)

/-- Membership criterion for `PaperLib.LinearMap.sesqOrthogonal`. -/
@[simp, grind =]
theorem mem_sesqOrthogonal {H : V →ₗ⋆[R] V →ₗ[R] R} {W : Submodule R V} {v : V} :
    v ∈ sesqOrthogonal H W ↔ ∀ w ∈ W, H w v = 0 := Iff.rfl

/-- The sesquilinear orthogonal complement of `⊥` is `⊤`. -/
@[simp]
theorem sesqOrthogonal_bot (H : V →ₗ⋆[R] V →ₗ[R] R) : sesqOrthogonal H ⊥ = ⊤ :=
  Submodule.orthogonalBilin_bot

/-- Larger submodules have smaller sesquilinear orthogonal complements. -/
theorem sesqOrthogonal_anti {H : V →ₗ⋆[R] V →ₗ[R] R} {W₁ W₂ : Submodule R V} (h : W₁ ≤ W₂) :
    sesqOrthogonal H W₂ ≤ sesqOrthogonal H W₁ :=
  Submodule.orthogonalBilin_le h

end SesqOrthogonal

end PaperLib.LinearMap

/-! ### Contravariant sesquilinear pairings and Schur's lemma -/

namespace PaperLib.Representation

open _root_.Representation
open TauCeti.Representation

section ContravariantMonoid

variable {R G V W : Type*} [CommSemiring R] [StarRing R] [Monoid G] [StarMul G]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- A sesquilinear pairing `S : V →ₗ⋆[R] W →ₗ[R] R` is **contravariant** when
`S (ρ g v) w = S v (σ (star g) w)` for all `g`, `v`, `w`. -/
def IsContravariantSesqPairing (ρ : Representation R G V) (σ : Representation R G W)
    (S : V →ₗ⋆[R] W →ₗ[R] R) : Prop :=
  ∀ (g : G) (v : V) (w : W), S (ρ g v) w = S v (σ (star g) w)

/-- A sesquilinear form `H : V →ₗ⋆[R] V →ₗ[R] R` on a representation `ρ` of a star-monoid `G` is
**contravariant** when `H (ρ g v) w = H v (ρ (star g) w)` for all `g`, `v`, `w`. -/
def IsContravariantSesqForm (ρ : Representation R G V) (H : V →ₗ⋆[R] V →ₗ[R] R) : Prop :=
  IsContravariantSesqPairing ρ ρ H

variable {ρ : Representation R G V} {σ : Representation R G W} {S T : V →ₗ⋆[R] W →ₗ[R] R}
  {H K : V →ₗ⋆[R] V →ₗ[R] R}

/-- Characterization of `IsContravariantSesqPairing` by its pointwise adjointness identity. -/
theorem isContravariantSesqPairing_iff :
    IsContravariantSesqPairing ρ σ S ↔
      ∀ (g : G) (v : V) (w : W), S (ρ g v) w = S v (σ (star g) w) := Iff.rfl

/-- Unfolding formula for `IsContravariantSesqForm` in terms of `IsContravariantSesqPairing`. -/
theorem isContravariantSesqForm_def :
    IsContravariantSesqForm ρ H ↔ IsContravariantSesqPairing ρ ρ H := Iff.rfl

/-- Characterization of `IsContravariantSesqForm` by its pointwise adjointness identity. -/
theorem isContravariantSesqForm_iff :
    IsContravariantSesqForm ρ H ↔ ∀ (g : G) (v w : V), H (ρ g v) w = H v (ρ (star g) w) := Iff.rfl

/-- Moving `ρ g` across a contravariant sesquilinear pairing produces `σ (star g)`. -/
theorem IsContravariantSesqPairing.apply (hS : IsContravariantSesqPairing ρ σ S) (g : G) (v : V)
    (w : W) : S (ρ g v) w = S v (σ (star g) w) := hS g v w

/-- Moving `ρ g` across a contravariant sesquilinear form produces `ρ (star g)`. -/
@[grind =]
theorem IsContravariantSesqForm.apply (hH : IsContravariantSesqForm ρ H) (g : G) (v w : V) :
    H (ρ g v) w = H v (ρ (star g) w) := hH g v w

/-- Moving `σ g` from right to left across a contravariant pairing replaces `g` by `star g`. -/
theorem IsContravariantSesqPairing.apply_right (hS : IsContravariantSesqPairing ρ σ S) (g : G)
    (v : V) (w : W) : S v (σ g w) = S (ρ (star g) v) w := by
  simpa only [star_star] using (hS.apply (star g) v w).symm

/-- The submodule of contravariant sesquilinear pairings from `ρ` to `σ`. -/
def contravariantSesqPairings (ρ : Representation R G V) (σ : Representation R G W) :
    Submodule R (V →ₗ⋆[R] W →ₗ[R] R) where
  carrier := {S | IsContravariantSesqPairing ρ σ S}
  zero_mem' _ _ _ := rfl
  add_mem' hS hT g v w := by
    simp only [_root_.LinearMap.add_apply, hS.apply g v w, hT.apply g v w]
  smul_mem' c _ hS g v w := by simp only [_root_.LinearMap.smul_apply, hS.apply g v w]

/-- Membership criterion for `contravariantSesqPairings`. -/
@[simp]
theorem mem_contravariantSesqPairings :
    S ∈ contravariantSesqPairings ρ σ ↔ IsContravariantSesqPairing ρ σ S := Iff.rfl

/-- The zero sesquilinear pairing is contravariant. -/
@[simp]
theorem isContravariantSesqPairing_zero :
    IsContravariantSesqPairing ρ σ (0 : V →ₗ⋆[R] W →ₗ[R] R) := fun _ _ _ ↦ rfl

/-- The zero sesquilinear form is contravariant. -/
@[simp]
theorem isContravariantSesqForm_zero : IsContravariantSesqForm ρ (0 : V →ₗ⋆[R] V →ₗ[R] R) :=
  isContravariantSesqPairing_zero

/-- The sum of two contravariant sesquilinear pairings is contravariant. -/
theorem IsContravariantSesqPairing.add (hS : IsContravariantSesqPairing ρ σ S)
    (hT : IsContravariantSesqPairing ρ σ T) : IsContravariantSesqPairing ρ σ (S + T) :=
  fun g v w ↦ by simp only [_root_.LinearMap.add_apply, hS.apply g v w, hT.apply g v w]

/-- The sum of two contravariant sesquilinear forms is contravariant. -/
theorem IsContravariantSesqForm.add (hH : IsContravariantSesqForm ρ H)
    (hK : IsContravariantSesqForm ρ K) : IsContravariantSesqForm ρ (H + K) :=
  IsContravariantSesqPairing.add hH hK

/-- A scalar multiple of a contravariant sesquilinear pairing is contravariant. -/
theorem IsContravariantSesqPairing.smul (c : R) (hS : IsContravariantSesqPairing ρ σ S) :
    IsContravariantSesqPairing ρ σ (c • S) :=
  fun g v w ↦ by simp only [_root_.LinearMap.smul_apply, hS.apply g v w]

/-- A scalar multiple of a contravariant sesquilinear form is contravariant. -/
theorem IsContravariantSesqForm.smul (c : R) (hH : IsContravariantSesqForm ρ H) :
    IsContravariantSesqForm ρ (c • H) :=
  IsContravariantSesqPairing.smul c hH

/-- Pulling back a contravariant sesquilinear pairing along intertwining maps `f : ρ' → ρ` and
`k : σ' → σ` yields a contravariant sesquilinear pairing between `ρ'` and `σ'`. -/
theorem IsContravariantSesqPairing.compl₁₂ {V' W' : Type*}
    [AddCommMonoid V'] [Module R V'] [AddCommMonoid W'] [Module R W']
    {ρ' : Representation R G V'} {σ' : Representation R G W'}
    (hS : IsContravariantSesqPairing ρ σ S) (f : IntertwiningMap ρ' ρ)
    (k : IntertwiningMap σ' σ) :
    IsContravariantSesqPairing ρ' σ' ((S.comp f.toLinearMap).compl₂ k.toLinearMap) :=
  fun g v w ↦ by
    simp only [_root_.LinearMap.compl₂_apply, _root_.LinearMap.comp_apply,
      IntertwiningMap.coe_toLinearMap]
    rw [f.isIntertwining, k.isIntertwining]
    exact hS.apply g (f v) (k w)

/-- Restricting a contravariant sesquilinear pairing to subrepresentations `P` of `ρ` and `Q` of
`σ` yields a contravariant sesquilinear pairing on `P.toRepresentation` and `Q.toRepresentation`. -/
theorem IsContravariantSesqPairing.domRestrict₁₂ (hS : IsContravariantSesqPairing ρ σ S)
    (P : Subrepresentation ρ) (Q : Subrepresentation σ) :
    IsContravariantSesqPairing P.toRepresentation Q.toRepresentation
      (S.domRestrict₁₂ P.toSubmodule Q.toSubmodule) :=
  fun g v w ↦ hS.apply g v.val w.val

/-- Restricting a contravariant sesquilinear form to a subrepresentation yields a contravariant
sesquilinear form on the subrepresentation. -/
theorem IsContravariantSesqForm.restrict (hH : IsContravariantSesqForm ρ H)
    (P : Subrepresentation ρ) :
    IsContravariantSesqForm P.toRepresentation (H.domRestrict₁₂ P.toSubmodule P.toSubmodule) :=
  IsContravariantSesqPairing.domRestrict₁₂ hH P P

/-- Taking the conjugate-transpose flip exchanges contravariant sesquilinear pairings from `(ρ, σ)`
to `(σ, ρ)`. -/
theorem IsContravariantSesqPairing.sesqAdjoint (hS : IsContravariantSesqPairing ρ σ S) :
    IsContravariantSesqPairing σ ρ (PaperLib.LinearMap.sesqAdjoint S) := fun g w v ↦ by
  simp only [PaperLib.LinearMap.sesqAdjoint_apply, hS.apply_right g v w]

/-- The conjugate-transpose flip `PaperLib.LinearMap.sesqAdjoint S` is contravariant between
`(σ, ρ)` if and only if `S` is contravariant between `(ρ, σ)`. -/
@[simp]
theorem isContravariantSesqPairing_sesqAdjoint_iff :
    IsContravariantSesqPairing σ ρ (PaperLib.LinearMap.sesqAdjoint S) ↔
      IsContravariantSesqPairing ρ σ S :=
  ⟨fun h ↦ by simpa using h.sesqAdjoint, IsContravariantSesqPairing.sesqAdjoint⟩

/-- The conjugate-transpose flip of a contravariant sesquilinear form is contravariant. -/
theorem IsContravariantSesqForm.sesqAdjoint (hH : IsContravariantSesqForm ρ H) :
    IsContravariantSesqForm ρ (PaperLib.LinearMap.sesqAdjoint H) :=
  IsContravariantSesqPairing.sesqAdjoint hH

/-- The conjugate-transpose flip `PaperLib.LinearMap.sesqAdjoint H` is contravariant for `ρ` if
and only if `H` is contravariant for `ρ`. -/
@[simp]
theorem isContravariantSesqForm_sesqAdjoint_iff :
    IsContravariantSesqForm ρ (PaperLib.LinearMap.sesqAdjoint H) ↔ IsContravariantSesqForm ρ H :=
  isContravariantSesqPairing_sesqAdjoint_iff

/-- **Left radical** (`LinearMap.ker S`) of a contravariant pairing without group inverses. -/
def IsContravariantSesqPairing.kerSubrepresentation (hS : IsContravariantSesqPairing ρ σ S) :
    Subrepresentation ρ where
  toSubmodule := _root_.LinearMap.ker S
  apply_mem_toSubmodule g v hv := by
    rw [_root_.LinearMap.mem_ker] at hv ⊢
    ext w
    rw [_root_.LinearMap.zero_apply, hS.apply, _root_.LinearMap.congr_fun hv (σ (star g) w),
      _root_.LinearMap.zero_apply]

/-- The underlying submodule of `hS.kerSubrepresentation` is `LinearMap.ker S`. -/
@[simp, grind =]
theorem IsContravariantSesqPairing.toSubmodule_kerSubrepresentation
    (hS : IsContravariantSesqPairing ρ σ S) :
    hS.kerSubrepresentation.toSubmodule = _root_.LinearMap.ker S := (rfl)

/-- Membership criterion for `IsContravariantSesqPairing.kerSubrepresentation`. -/
@[simp, grind =]
theorem IsContravariantSesqPairing.mem_kerSubrepresentation
    (hS : IsContravariantSesqPairing ρ σ S) {v : V} :
    v ∈ hS.kerSubrepresentation ↔ ∀ w : W, S v w = 0 := by
  rw [← Subrepresentation.mem_toSubmodule, hS.toSubmodule_kerSubrepresentation,
    _root_.LinearMap.mem_ker, _root_.LinearMap.ext_iff]
  rfl

/-- **Right radical** (`LinearMap.ker (PaperLib.LinearMap.sesqAdjoint S)`) of a contravariant
pairing. -/
def IsContravariantSesqPairing.sesqAdjointKerSubrepresentation
    (hS : IsContravariantSesqPairing ρ σ S) : Subrepresentation σ :=
  hS.sesqAdjoint.kerSubrepresentation

/-- Unfolding formula for `IsContravariantSesqPairing.sesqAdjointKerSubrepresentation`. -/
theorem IsContravariantSesqPairing.sesqAdjointKerSubrepresentation_def
    (hS : IsContravariantSesqPairing ρ σ S) :
    hS.sesqAdjointKerSubrepresentation = hS.sesqAdjoint.kerSubrepresentation := (rfl)

/-- The underlying submodule of `hS.sesqAdjointKerSubrepresentation` is
`LinearMap.ker (PaperLib.LinearMap.sesqAdjoint S)`. -/
@[simp, grind =]
theorem IsContravariantSesqPairing.toSubmodule_sesqAdjointKerSubrepresentation
    (hS : IsContravariantSesqPairing ρ σ S) :
    hS.sesqAdjointKerSubrepresentation.toSubmodule =
      _root_.LinearMap.ker (PaperLib.LinearMap.sesqAdjoint S) := (rfl)

end ContravariantMonoid

section ContravariantRing

variable {R G V W : Type*} [CommRing R] [StarRing R] [Monoid G] [StarMul G]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {ρ : Representation R G V} {σ : Representation R G W}
  {S T : V →ₗ⋆[R] W →ₗ[R] R} {H K : V →ₗ⋆[R] V →ₗ[R] R}

/-- The negation of a contravariant sesquilinear pairing is contravariant. -/
theorem IsContravariantSesqPairing.neg (hS : IsContravariantSesqPairing ρ σ S) :
    IsContravariantSesqPairing ρ σ (-S) :=
  fun g v w ↦ by simp only [_root_.LinearMap.neg_apply, hS.apply g v w]

/-- Negating a sesquilinear pairing preserves contravariance in both directions. -/
@[simp]
theorem isContravariantSesqPairing_neg_iff :
    IsContravariantSesqPairing ρ σ (-S) ↔ IsContravariantSesqPairing ρ σ S :=
  ⟨fun h ↦ neg_neg S ▸ h.neg, IsContravariantSesqPairing.neg⟩

/-- The difference of two contravariant sesquilinear pairings is contravariant. -/
theorem IsContravariantSesqPairing.sub (hS : IsContravariantSesqPairing ρ σ S)
    (hT : IsContravariantSesqPairing ρ σ T) : IsContravariantSesqPairing ρ σ (S - T) :=
  fun g v w ↦ by simp only [_root_.LinearMap.sub_apply, hS.apply g v w, hT.apply g v w]

/-- The negation of a contravariant sesquilinear form is contravariant. -/
theorem IsContravariantSesqForm.neg (hH : IsContravariantSesqForm ρ H) :
    IsContravariantSesqForm ρ (-H) :=
  IsContravariantSesqPairing.neg hH

/-- The difference of two contravariant sesquilinear forms is contravariant. -/
theorem IsContravariantSesqForm.sub (hH : IsContravariantSesqForm ρ H)
    (hK : IsContravariantSesqForm ρ K) : IsContravariantSesqForm ρ (H - K) :=
  IsContravariantSesqPairing.sub hH hK

end ContravariantRing

section ContravariantSchur

variable {𝕜 G V W : Type*} [Field 𝕜] [StarRing 𝕜] [Monoid G] [StarMul G]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
  {ρ : Representation 𝕜 G V} {σ : Representation 𝕜 G W}

/-- **Bundled intertwining-map representation of a contravariant pairing.** Every contravariant
pairing `S` with a finite-dimensional `ρ` carrying a right-separating contravariant form `B` has
the form `S = B.compl₂ T.toLinearMap` (`exists_intertwiningMap_forall_apply_eq_apply`). -/
theorem IsContravariantSesqForm.exists_intertwiningMap_eq [FiniteDimensional 𝕜 V]
    {B : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜} (hB : IsContravariantSesqForm ρ B) (hBsep : B.SeparatingRight)
    {S : V →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜} (hS : IsContravariantSesqPairing ρ σ S) :
    ∃ T : IntertwiningMap σ ρ, S = B.compl₂ T.toLinearMap := by
  obtain ⟨T, hT⟩ := exists_intertwiningMap_forall_apply_eq_apply ρ σ hBsep hB hS
  exact ⟨T, _root_.LinearMap.ext₂ hT⟩

/-- **Bundled Schur's lemma for contravariant pairings of nonisomorphic irreducibles**
(bridging `Representation.eq_zero_of_isEmpty_equiv`). -/
theorem IsContravariantSesqForm.eq_zero_of_isEmpty_equiv [FiniteDimensional 𝕜 V]
    [ρ.IsIrreducible] [σ.IsIrreducible] {B : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜}
    (hB : IsContravariantSesqForm ρ B) (hBsep : B.SeparatingRight)
    {S : V →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜} (hS : IsContravariantSesqPairing ρ σ S)
    (hne : IsEmpty (σ.Equiv ρ)) : S = 0 :=
  Representation.eq_zero_of_isEmpty_equiv ρ σ hBsep hB hS hne

/-- **Bundled Schur uniqueness for contravariant sesquilinear forms** over an algebraically closed
field (bridging `Representation.exists_forall_apply_eq_mul_apply`). -/
theorem IsContravariantSesqForm.exists_eq_smul [IsAlgClosed 𝕜] [FiniteDimensional 𝕜 V]
    [ρ.IsIrreducible] {B K : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜} (hB : IsContravariantSesqForm ρ B)
    (hBsep : B.SeparatingRight) (hK : IsContravariantSesqForm ρ K) :
    ∃ c : 𝕜, K = c • B := by
  obtain ⟨c, hc⟩ := Representation.exists_forall_apply_eq_mul_apply ρ hBsep hB hK
  exact ⟨c, _root_.LinearMap.ext₂ fun x y ↦ hc x y⟩

end ContravariantSchur

/-! ### Functoriality, group adjointness, and radicals of invariant sesquilinear forms -/

section InvariantMonoid

variable {R G V W : Type*} [CommSemiring R] [StarRing R] [Monoid G]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
  {ρ : Representation R G V} {σ : Representation R G W} {H K : V →ₗ⋆[R] V →ₗ[R] R}

/-- Every sesquilinear form is invariant for the trivial representation. -/
@[simp]
theorem isInvariantSesqForm_trivial (H : V →ₗ⋆[R] V →ₗ[R] R) :
    IsInvariantSesqForm (Representation.trivial R G V) H := by
  rw [isInvariantSesqForm_iff]; intro g x y; simp

/-- Restricting a representation along `f : M →* G` preserves invariant sesquilinear forms. -/
theorem IsInvariantSesqForm.comp {M : Type*} [Monoid M] (hH : IsInvariantSesqForm ρ H)
    (f : M →* G) : IsInvariantSesqForm (ρ.comp f) H := by
  rw [isInvariantSesqForm_iff]; exact fun m x y ↦ hH.apply (f m) x y

/-- Restricting an invariant sesquilinear form to `S : Subrepresentation ρ` preserves invariance. -/
theorem IsInvariantSesqForm.restrict (hH : IsInvariantSesqForm ρ H) (S : Subrepresentation ρ) :
    IsInvariantSesqForm S.toRepresentation (H.domRestrict₁₂ S.toSubmodule S.toSubmodule) := by
  rw [isInvariantSesqForm_iff]; exact fun g x y ↦ hH.apply g x.val y.val

/-- Taking the conjugate-transpose flip preserves invariance of a sesquilinear form. -/
theorem IsInvariantSesqForm.sesqAdjoint (hH : IsInvariantSesqForm ρ H) :
    IsInvariantSesqForm ρ (PaperLib.LinearMap.sesqAdjoint H) := by
  rw [isInvariantSesqForm_iff]
  intro g x y
  simp only [PaperLib.LinearMap.sesqAdjoint_apply, hH.apply g y x]

/-- The conjugate-transpose flip `PaperLib.LinearMap.sesqAdjoint H` is `ρ`-invariant if and only
if `H` is `ρ`-invariant. -/
@[simp]
theorem isInvariantSesqForm_sesqAdjoint_iff :
    IsInvariantSesqForm ρ (PaperLib.LinearMap.sesqAdjoint H) ↔ IsInvariantSesqForm ρ H :=
  ⟨fun h ↦ by simpa using IsInvariantSesqForm.sesqAdjoint h, IsInvariantSesqForm.sesqAdjoint⟩

/-- Pulling back an invariant sesquilinear form along `f : IntertwiningMap ρ σ`. -/
theorem IsInvariantSesqForm.compl₁₂ {H' : W →ₗ⋆[R] W →ₗ[R] R} (hH : IsInvariantSesqForm σ H')
    (f : IntertwiningMap ρ σ) :
    IsInvariantSesqForm ρ ((H'.comp f.toLinearMap).compl₂ f.toLinearMap) := by
  rw [isInvariantSesqForm_iff]
  intro g x y
  simp only [_root_.LinearMap.compl₂_apply, _root_.LinearMap.comp_apply,
    IntertwiningMap.coe_toLinearMap]
  rw [f.isIntertwining, f.isIntertwining]
  exact hH.apply g (f x) (f y)

/-- **Equivalence transport of invariant sesquilinear forms** along `e : ρ.Equiv σ`. -/
def invariantSesqFormsCongr (e : ρ.Equiv σ) :
    invariantSesqForms σ ≃ₗ[R] invariantSesqForms ρ where
  toFun H := ⟨(H.val.comp e.toLinearMap).compl₂ e.toLinearMap,
    mem_invariantSesqForms.mpr
      (IsInvariantSesqForm.compl₁₂ (mem_invariantSesqForms.mp H.property) e.toIntertwiningMap)⟩
  invFun H := ⟨(H.val.comp e.symm.toLinearMap).compl₂ e.symm.toLinearMap,
    mem_invariantSesqForms.mpr
      (IsInvariantSesqForm.compl₁₂ (mem_invariantSesqForms.mp H.property) e.symm.toIntertwiningMap)⟩
  map_add' _ _ := by ext x y; simp
  map_smul' _ _ := by ext x y; simp
  left_inv _ := by ext x y; simp
  right_inv _ := by ext x y; simp

/-- Pointwise evaluation of `invariantSesqFormsCongr`. -/
@[simp, grind =]
theorem invariantSesqFormsCongr_apply_apply (e : ρ.Equiv σ) (H : invariantSesqForms σ)
    (x y : V) :
    (invariantSesqFormsCongr e H : V →ₗ⋆[R] V →ₗ[R] R) x y =
      (H : W →ₗ⋆[R] W →ₗ[R] R) (e x) (e y) := (rfl)

/-- The inverse of `invariantSesqFormsCongr e` is `invariantSesqFormsCongr e.symm`. -/
@[simp]
theorem invariantSesqFormsCongr_symm (e : ρ.Equiv σ) :
    (invariantSesqFormsCongr e).symm = invariantSesqFormsCongr e.symm := (rfl)

/-- Transporting invariant sesquilinear forms along the identity equivalence is the identity. -/
@[simp]
theorem invariantSesqFormsCongr_refl :
    invariantSesqFormsCongr (.refl ρ) = LinearEquiv.refl R (invariantSesqForms ρ) := by ext; simp

/-- Equivalence transport of invariant sesquilinear forms is contravariantly functorial. -/
theorem invariantSesqFormsCongr_trans {U : Type*} [AddCommMonoid U] [Module R U]
    {τ : Representation R G U} (e₁ : ρ.Equiv σ) (e₂ : σ.Equiv τ) :
    invariantSesqFormsCongr (e₁.trans e₂) =
      (invariantSesqFormsCongr e₂).trans (invariantSesqFormsCongr e₁) := by
  ext H x y; simp

end InvariantMonoid

section InvariantRing

variable {R G V : Type*} [CommRing R] [StarRing R] [Monoid G] [AddCommGroup V] [Module R V]
  {ρ : Representation R G V} {H K : V →ₗ⋆[R] V →ₗ[R] R}

/-- The negation of an invariant sesquilinear form is invariant. -/
theorem IsInvariantSesqForm.neg (hH : IsInvariantSesqForm ρ H) : IsInvariantSesqForm ρ (-H) := by
  rw [isInvariantSesqForm_iff]
  exact fun g x y ↦ by simp only [_root_.LinearMap.neg_apply, hH.apply g x y]

/-- Negating a sesquilinear form preserves `ρ`-invariance in both directions. -/
@[simp]
theorem isInvariantSesqForm_neg_iff : IsInvariantSesqForm ρ (-H) ↔ IsInvariantSesqForm ρ H :=
  ⟨fun h ↦ neg_neg H ▸ IsInvariantSesqForm.neg h, IsInvariantSesqForm.neg⟩

/-- The difference of two invariant sesquilinear forms is invariant. -/
theorem IsInvariantSesqForm.sub (hH : IsInvariantSesqForm ρ H) (hK : IsInvariantSesqForm ρ K) :
    IsInvariantSesqForm ρ (H - K) := by
  rw [isInvariantSesqForm_iff]
  exact fun g x y ↦ by simp only [_root_.LinearMap.sub_apply, hH.apply g x y, hK.apply g x y]

end InvariantRing

section InvariantGroup

variable {R G V : Type*} [CommSemiring R] [StarRing R] [Group G] [AddCommMonoid V] [Module R V]
  {ρ : Representation R G V} {H : V →ₗ⋆[R] V →ₗ[R] R}

/-- Moving `ρ g` from the left argument to the right argument replaces `g` by `g⁻¹`. -/
theorem IsInvariantSesqForm.apply_left (hH : IsInvariantSesqForm ρ H) (g : G) (x y : V) :
    H (ρ g x) y = H x (ρ g⁻¹ y) := by
  conv_lhs => rw [← Representation.self_inv_apply ρ g y]
  exact hH.apply g x (ρ g⁻¹ y)

/-- Moving `ρ g` from the right argument to the left argument replaces `g` by `g⁻¹`. -/
theorem IsInvariantSesqForm.apply_right (hH : IsInvariantSesqForm ρ H) (g : G) (x y : V) :
    H x (ρ g y) = H (ρ g⁻¹ x) y := by
  conv_lhs => rw [← Representation.self_inv_apply ρ g x]
  exact hH.apply g (ρ g⁻¹ x) y

/-- **Left radical subrepresentation** (`LinearMap.ker H`) of an invariant sesquilinear form. -/
def IsInvariantSesqForm.kerSubrepresentation (hH : IsInvariantSesqForm ρ H) :
    Subrepresentation ρ where
  toSubmodule := _root_.LinearMap.ker H
  apply_mem_toSubmodule g v hv := by
    rw [_root_.LinearMap.mem_ker] at hv ⊢
    ext y
    rw [_root_.LinearMap.zero_apply, IsInvariantSesqForm.apply_left hH,
      _root_.LinearMap.congr_fun hv (ρ g⁻¹ y), _root_.LinearMap.zero_apply]

/-- The underlying submodule of `IsInvariantSesqForm.kerSubrepresentation hH` is
`LinearMap.ker H`. -/
@[simp, grind =]
theorem IsInvariantSesqForm.toSubmodule_kerSubrepresentation (hH : IsInvariantSesqForm ρ H) :
    (IsInvariantSesqForm.kerSubrepresentation hH).toSubmodule = _root_.LinearMap.ker H := (rfl)

/-- Membership criterion for `IsInvariantSesqForm.kerSubrepresentation`. -/
@[simp, grind =]
theorem IsInvariantSesqForm.mem_kerSubrepresentation (hH : IsInvariantSesqForm ρ H) {v : V} :
    v ∈ IsInvariantSesqForm.kerSubrepresentation hH ↔ ∀ y : V, H v y = 0 := by
  rw [← Subrepresentation.mem_toSubmodule, IsInvariantSesqForm.toSubmodule_kerSubrepresentation,
    _root_.LinearMap.mem_ker, _root_.LinearMap.ext_iff]
  rfl

/-- **Right radical subrepresentation** (`LinearMap.ker (PaperLib.LinearMap.sesqAdjoint H)`)
of an invariant form. -/
def IsInvariantSesqForm.sesqAdjointKerSubrepresentation (hH : IsInvariantSesqForm ρ H) :
    Subrepresentation ρ :=
  IsInvariantSesqForm.kerSubrepresentation (IsInvariantSesqForm.sesqAdjoint hH)

/-- Unfolding formula for `IsInvariantSesqForm.sesqAdjointKerSubrepresentation`. -/
theorem IsInvariantSesqForm.sesqAdjointKerSubrepresentation_def (hH : IsInvariantSesqForm ρ H) :
    IsInvariantSesqForm.sesqAdjointKerSubrepresentation hH =
      IsInvariantSesqForm.kerSubrepresentation (IsInvariantSesqForm.sesqAdjoint hH) := (rfl)

/-- The underlying submodule of `IsInvariantSesqForm.sesqAdjointKerSubrepresentation hH` is
`LinearMap.ker (PaperLib.LinearMap.sesqAdjoint H)`. -/
@[simp, grind =]
theorem IsInvariantSesqForm.toSubmodule_sesqAdjointKerSubrepresentation
    (hH : IsInvariantSesqForm ρ H) :
    (IsInvariantSesqForm.sesqAdjointKerSubrepresentation hH).toSubmodule =
      _root_.LinearMap.ker (PaperLib.LinearMap.sesqAdjoint H) := (rfl)

/-- Membership criterion for `IsInvariantSesqForm.sesqAdjointKerSubrepresentation`. -/
@[simp, grind =]
theorem IsInvariantSesqForm.mem_sesqAdjointKerSubrepresentation
    (hH : IsInvariantSesqForm ρ H) {v : V} :
    v ∈ IsInvariantSesqForm.sesqAdjointKerSubrepresentation hH ↔ ∀ x : V, H x v = 0 := by
  rw [IsInvariantSesqForm.sesqAdjointKerSubrepresentation_def,
    IsInvariantSesqForm.mem_kerSubrepresentation]
  simp [star_eq_zero]

end InvariantGroup

/-! ### Irreducible nondegeneracy, Schur uniqueness, and complex Hermitian decomposition -/

section IrreducibleUniqueness

variable {𝕜 G V : Type*} [Field 𝕜] [StarRing 𝕜] [Group G] [AddCommGroup V] [Module 𝕜 V]
  {ρ : Representation 𝕜 G V} {H K : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜}

/-- **A nonzero invariant sesquilinear form on an irreducible representation has trivial ker.** -/
theorem IsInvariantSesqForm.ker_eq_bot [ρ.IsIrreducible] (hH : IsInvariantSesqForm ρ H)
    (hH0 : H ≠ 0) : _root_.LinearMap.ker H = ⊥ := by
  rcases eq_bot_or_eq_top (IsInvariantSesqForm.kerSubrepresentation hH) with hbot | htop
  · exact congrArg Subrepresentation.toSubmodule hbot
  · exact False.elim
      (hH0 (_root_.LinearMap.ker_eq_top.mp (congrArg Subrepresentation.toSubmodule htop)))

/-- **A nonzero invariant sesquilinear form on an irreducible representation separates left.** -/
theorem IsInvariantSesqForm.separatingLeft [ρ.IsIrreducible] (hH : IsInvariantSesqForm ρ H)
    (hH0 : H ≠ 0) : H.SeparatingLeft :=
  _root_.LinearMap.separatingLeft_iff_ker_eq_bot.mpr (IsInvariantSesqForm.ker_eq_bot hH hH0)

/-- **A nonzero invariant sesquilinear form on an irreducible representation separates right.** -/
theorem IsInvariantSesqForm.separatingRight [ρ.IsIrreducible] (hH : IsInvariantSesqForm ρ H)
    (hH0 : H ≠ 0) : H.SeparatingRight := by
  have hAdjSep :=
    IsInvariantSesqForm.separatingLeft (IsInvariantSesqForm.sesqAdjoint hH)
      (PaperLib.LinearMap.sesqAdjoint_eq_zero.not.mpr hH0)
  exact fun y hy ↦ hAdjSep y fun x ↦ by
    rw [PaperLib.LinearMap.sesqAdjoint_apply, hy x, star_zero]

/-- **A nonzero invariant sesquilinear form on an irreducible representation is nondegenerate.** -/
theorem IsInvariantSesqForm.nondegenerate [ρ.IsIrreducible] (hH : IsInvariantSesqForm ρ H)
    (hH0 : H ≠ 0) : H.Nondegenerate :=
  ⟨IsInvariantSesqForm.separatingLeft hH hH0, IsInvariantSesqForm.separatingRight hH hH0⟩

/-- **Schur uniqueness of invariant sesquilinear forms** over an algebraically closed field in
finite dimensions. -/
theorem IsInvariantSesqForm.exists_eq_smul [IsAlgClosed 𝕜] [FiniteDimensional 𝕜 V]
    [ρ.IsIrreducible] (hH : IsInvariantSesqForm ρ H) (hH0 : H ≠ 0)
    (hK : IsInvariantSesqForm ρ K) : ∃ c : 𝕜, K = c • H := by
  have hSepR := IsInvariantSesqForm.separatingRight hH hH0
  obtain ⟨T, hT⟩ := _root_.LinearMap.exists_linearMap_forall_apply_eq_apply hSepR K
  have hTint : ∀ (g : G) (y : V), T (ρ g y) = ρ g (T y) := fun g y ↦ by
    refine sub_eq_zero.mp (hSepR _ fun x ↦ ?_)
    rw [map_sub, ← hT x (ρ g y), IsInvariantSesqForm.apply_right hK, hT (ρ g⁻¹ x) y,
      ← IsInvariantSesqForm.apply_right hH, sub_self]
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).surjective (T.intertwiningMap_of_isIntertwiningMap ρ ρ hTint)
  refine ⟨c, _root_.LinearMap.ext₂ fun x y ↦ ?_⟩
  have hcy : T y = c • y := by
    simpa [IntertwiningMap.algebraMap_apply] using (DFunLike.congr_fun hc y).symm
  rw [hT x y, hcy, map_smul, _root_.LinearMap.smul_apply, _root_.LinearMap.smul_apply]

/-- **Span of a nonzero invariant sesquilinear form** on a finite-dimensional irreducible group
representation over an algebraically closed field. -/
theorem IsInvariantSesqForm.invariantSesqForms_eq_span [IsAlgClosed 𝕜] [FiniteDimensional 𝕜 V]
    [ρ.IsIrreducible] (hH : IsInvariantSesqForm ρ H) (hH0 : H ≠ 0) :
    invariantSesqForms ρ = Submodule.span 𝕜 {H} := by
  refine le_antisymm (fun K hK ↦ ?_)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_invariantSesqForms.mpr hH)))
  obtain ⟨c, rfl⟩ := IsInvariantSesqForm.exists_eq_smul hH hH0 (mem_invariantSesqForms.mp hK)
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self H)

/-- Over an algebraically closed field, `invariantSesqForms ρ` on a finite-dimensional irreducible
group representation is finite-dimensional. -/
scoped instance finiteDimensional_invariantSesqForms [IsAlgClosed 𝕜] [FiniteDimensional 𝕜 V]
    (ρ : Representation 𝕜 G V) [ρ.IsIrreducible] :
    FiniteDimensional 𝕜 (invariantSesqForms ρ) := by
  let _ : AddCommGroup (V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜) := _root_.LinearMap.addCommGroup
  by_cases hbot : invariantSesqForms ρ = ⊥
  · rw [hbot]; infer_instance
  · obtain ⟨H, hHmem, hH0⟩ := (Submodule.ne_bot_iff _).mp hbot
    rw [IsInvariantSesqForm.invariantSesqForms_eq_span (mem_invariantSesqForms.mp hHmem) hH0]
    infer_instance

/-- **Dimension bound on invariant sesquilinear forms** (`finrank ≤ 1`) over an algebraically
closed field. -/
theorem finrank_invariantSesqForms_le_one [IsAlgClosed 𝕜] [FiniteDimensional 𝕜 V]
    (ρ : Representation 𝕜 G V) [ρ.IsIrreducible] :
    Module.finrank 𝕜 (invariantSesqForms ρ) ≤ 1 := by
  let _ : AddCommGroup (V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜) := _root_.LinearMap.addCommGroup
  by_cases hbot : invariantSesqForms ρ = ⊥
  · rw [hbot, finrank_bot]; exact Nat.zero_le 1
  · obtain ⟨H, hHmem, hH0⟩ := (Submodule.ne_bot_iff _).mp hbot
    rw [IsInvariantSesqForm.invariantSesqForms_eq_span (mem_invariantSesqForms.mp hHmem) hH0]
    exact (finrank_span_singleton hH0).le

end IrreducibleUniqueness

section ComplexHermitianDecomposition

variable {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} {H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}

/-- The Cartesian Hermitian real part of an invariant complex sesquilinear form is invariant. -/
theorem IsInvariantSesqForm.hermitianRealPart (hH : IsInvariantSesqForm ρ H) :
    IsInvariantSesqForm ρ (PaperLib.LinearMap.hermitianRealPart H) := by
  rw [PaperLib.LinearMap.hermitianRealPart_def]
  exact (hH.add (IsInvariantSesqForm.sesqAdjoint hH)).smul (2⁻¹ : ℂ)

/-- The Cartesian Hermitian imaginary part of an invariant complex form is invariant. -/
theorem IsInvariantSesqForm.hermitianImagPart (hH : IsInvariantSesqForm ρ H) :
    IsInvariantSesqForm ρ (PaperLib.LinearMap.hermitianImagPart H) := by
  rw [PaperLib.LinearMap.hermitianImagPart_def]
  exact (IsInvariantSesqForm.sub hH
    (IsInvariantSesqForm.sesqAdjoint hH)).smul ((-Complex.I / 2) : ℂ)

/-- **Hermitian reduction for complex invariant sesquilinear forms.** A complex representation of
any monoid `G` carries a nonzero invariant sesquilinear form if and only if it carries a nonzero
invariant Hermitian (`IsSymm`) sesquilinear form. -/
theorem invariantSesqForms_ne_bot_iff_exists_isSymm (ρ : Representation ℂ G V) :
    invariantSesqForms ρ ≠ ⊥ ↔
      ∃ H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, IsInvariantSesqForm ρ H ∧ H.IsSymm ∧ H ≠ 0 := by
  constructor
  · intro hne
    obtain ⟨K, hKmem, hK0⟩ := (Submodule.ne_bot_iff _).mp hne
    have hK : IsInvariantSesqForm ρ K := mem_invariantSesqForms.mp hKmem
    by_cases hR : PaperLib.LinearMap.hermitianRealPart K = 0
    · refine ⟨PaperLib.LinearMap.hermitianImagPart K, IsInvariantSesqForm.hermitianImagPart hK,
        PaperLib.LinearMap.isSymm_hermitianImagPart K, fun hI ↦ hK0 ?_⟩
      rw [← PaperLib.LinearMap.hermitianRealPart_add_I_smul_hermitianImagPart K, hR, hI,
        smul_zero, add_zero]
    · exact ⟨PaperLib.LinearMap.hermitianRealPart K, IsInvariantSesqForm.hermitianRealPart hK,
        PaperLib.LinearMap.isSymm_hermitianRealPart K, hR⟩
  · rintro ⟨H, hH, -, hH0⟩
    exact (Submodule.ne_bot_iff _).mpr ⟨H, mem_invariantSesqForms.mpr hH, hH0⟩

end ComplexHermitianDecomposition

/-! ### Sesquilinear orthogonal complements and anisotropic Hermitian semisimplicity -/

section OrthogonalInvariant

variable {R G V : Type*} [CommSemiring R] [StarRing R] [Group G] [AddCommMonoid V] [Module R V]
  {ρ : Representation R G V} {H : V →ₗ⋆[R] V →ₗ[R] R}

/-- **Orthogonal complement subrepresentation**
(`PaperLib.LinearMap.sesqOrthogonal H S.toSubmodule`) for an invariant sesquilinear form of a
group representation. -/
def IsInvariantSesqForm.orthogonalSubrepresentation (hH : IsInvariantSesqForm ρ H)
    (S : Subrepresentation ρ) : Subrepresentation ρ where
  toSubmodule := PaperLib.LinearMap.sesqOrthogonal H S.toSubmodule
  apply_mem_toSubmodule g v hv w hw := by
    rw [IsInvariantSesqForm.apply_right hH, hv (ρ g⁻¹ w) (S.apply_mem_toSubmodule g⁻¹ hw)]

/-- The underlying submodule of `IsInvariantSesqForm.orthogonalSubrepresentation hH S` is
`PaperLib.LinearMap.sesqOrthogonal H S.toSubmodule`. -/
@[simp, grind =]
theorem IsInvariantSesqForm.toSubmodule_orthogonalSubrepresentation
    (hH : IsInvariantSesqForm ρ H) (S : Subrepresentation ρ) :
    (IsInvariantSesqForm.orthogonalSubrepresentation hH S).toSubmodule =
      PaperLib.LinearMap.sesqOrthogonal H S.toSubmodule := (rfl)

/-- Membership criterion for `IsInvariantSesqForm.orthogonalSubrepresentation`. -/
@[simp, grind =]
theorem IsInvariantSesqForm.mem_orthogonalSubrepresentation (hH : IsInvariantSesqForm ρ H)
    (S : Subrepresentation ρ) {v : V} :
    v ∈ IsInvariantSesqForm.orthogonalSubrepresentation hH S ↔ ∀ w ∈ S, H w v = 0 := Iff.rfl

end OrthogonalInvariant

section OrthogonalContravariant

variable {R G V : Type*} [CommSemiring R] [StarRing R] [Monoid G] [StarMul G]
  [AddCommMonoid V] [Module R V] {ρ : Representation R G V} {H : V →ₗ⋆[R] V →ₗ[R] R}

/-- **Orthogonal complement subrepresentation**
(`PaperLib.LinearMap.sesqOrthogonal H S.toSubmodule`) for a contravariant sesquilinear form of
a star-monoid representation. -/
def IsContravariantSesqForm.orthogonalSubrepresentation (hH : IsContravariantSesqForm ρ H)
    (S : Subrepresentation ρ) : Subrepresentation ρ where
  toSubmodule := PaperLib.LinearMap.sesqOrthogonal H S.toSubmodule
  apply_mem_toSubmodule g v hv w hw := by
    rw [IsContravariantSesqPairing.apply_right hH, hv (ρ (star g) w)
      (S.apply_mem_toSubmodule (star g) hw)]

/-- The underlying submodule of `hH.orthogonalSubrepresentation S` is
`PaperLib.LinearMap.sesqOrthogonal H S.toSubmodule`. -/
@[simp, grind =]
theorem IsContravariantSesqForm.toSubmodule_orthogonalSubrepresentation
    (hH : IsContravariantSesqForm ρ H) (S : Subrepresentation ρ) :
    (hH.orthogonalSubrepresentation S).toSubmodule =
      PaperLib.LinearMap.sesqOrthogonal H S.toSubmodule := (rfl)

/-- Membership criterion for `IsContravariantSesqForm.orthogonalSubrepresentation`. -/
@[simp, grind =]
theorem IsContravariantSesqForm.mem_orthogonalSubrepresentation (hH : IsContravariantSesqForm ρ H)
    (S : Subrepresentation ρ) {v : V} :
    v ∈ hH.orthogonalSubrepresentation S ↔ ∀ w ∈ S, H w v = 0 := Iff.rfl

end OrthogonalContravariant

section Semisimple

variable {𝕜 G V : Type*} [Field 𝕜] [StarRing 𝕜] [Group G] [AddCommGroup V] [Module 𝕜 V]
  [FiniteDimensional 𝕜 V] {ρ : Representation 𝕜 G V} {H : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜}

/-- **Orthogonal splitting under an anisotropic invariant Hermitian form** in finite dimensions. -/
theorem IsInvariantSesqForm.isCompl_orthogonalSubrepresentation
    (hH : IsInvariantSesqForm ρ H) (hSymm : H.IsSymm)
    (hani : ∀ x : V, x ≠ 0 → H x x ≠ 0) (S : Subrepresentation ρ) :
    IsCompl S (IsInvariantSesqForm.orthogonalSubrepresentation hH S) := by
  rw [← Subrepresentation.isCompl_toSubmodule,
    IsInvariantSesqForm.toSubmodule_orthogonalSubrepresentation]
  have hWSep : (H.domRestrict₁₂ S.toSubmodule S.toSubmodule).SeparatingRight := fun y hy ↦ by
    ext; by_contra hy0; exact hani y.val hy0 (hy y)
  obtain ⟨P, hP⟩ := _root_.LinearMap.exists_linearMap_forall_apply_eq_apply hWSep
    ((PaperLib.LinearMap.sesqAdjoint H).domRestrict S.toSubmodule)
  refine ⟨Submodule.disjoint_def.mpr fun x hxS hxO ↦ ?_, codisjoint_iff.mpr ?_⟩
  · by_contra hx0; exact hani x hx0 (hxO x hxS)
  · rw [Submodule.eq_top_iff']
    intro v
    rw [Submodule.mem_sup]
    refine ⟨(P v : V), (P v).property, v - (P v : V), ?_, add_sub_cancel _ _⟩
    rw [PaperLib.LinearMap.mem_sesqOrthogonal]
    intro w hw
    rw [map_sub, sub_eq_zero]
    have hPw := hP ⟨w, hw⟩ v
    simp only [_root_.LinearMap.domRestrict_apply, PaperLib.LinearMap.sesqAdjoint_apply,
      _root_.LinearMap.domRestrict₁₂_apply] at hPw
    have hvw : star (H v w) = H w v := hSymm.eq v w
    rwa [hvw] at hPw

/-- **Anisotropic Hermitian semisimplicity.** Every finite-dimensional group representation carrying
an anisotropic invariant Hermitian sesquilinear form is semisimple. -/
theorem IsInvariantSesqForm.isSemisimpleRepresentation
    (hH : IsInvariantSesqForm ρ H) (hSymm : H.IsSymm)
    (hani : ∀ x : V, x ≠ 0 → H x x ≠ 0) :
    Representation.IsSemisimpleRepresentation ρ :=
  ⟨fun S ↦ ⟨IsInvariantSesqForm.orthogonalSubrepresentation hH S,
    IsInvariantSesqForm.isCompl_orthogonalSubrepresentation hH hSymm hani S⟩⟩

/-- **Anisotropic Hermitian module semisimplicity** of `ρ.asModule`. -/
theorem IsInvariantSesqForm.isSemisimpleModule_asModule
    (hH : IsInvariantSesqForm ρ H) (hSymm : H.IsSymm)
    (hani : ∀ x : V, x ≠ 0 → H x x ≠ 0) :
    IsSemisimpleModule 𝕜[G] ρ.asModule :=
  (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp
    (IsInvariantSesqForm.isSemisimpleRepresentation hH hSymm hani)

end Semisimple

section ComplexFiniteSemisimple

open scoped ComplexOrder

/-- **Complex Maschke semisimplicity via the unitarian trick.** Every finite-dimensional complex
representation of a finite group `G` is semisimple. -/
theorem isSemisimpleRepresentation_complex_of_finite {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    Representation.IsSemisimpleRepresentation ρ := by
  obtain ⟨H, hH, hPos, hani⟩ := exists_isInvariantSesqForm_isPosSemidef_apply_self_ne_zero ρ
  exact IsInvariantSesqForm.isSemisimpleRepresentation hH hPos.isSymm hani

end ComplexFiniteSemisimple

/-! ### Active `[Nontrivial]` witnesses on `ℂ × ℂ` -/

section Witnesses

private def intUnitsDiagRep : Representation ℂ ℤˣ (ℂ × ℂ) where
  toFun u :=
    { toFun p := (p.1, u • p.2)
      map_add' p q := by ext <;> simp [smul_add]
      map_smul' c p := by ext <;> simp [Units.smul_def, zsmul_eq_mul, mul_left_comm] }
  map_one' := _root_.LinearMap.ext fun p ↦ by simp
  map_mul' u v := _root_.LinearMap.ext fun p ↦ by simp [mul_smul]

@[simp]
private lemma intUnitsDiagRep_apply (u : ℤˣ) (p : ℂ × ℂ) :
    intUnitsDiagRep u p = (p.1, u • p.2) := rfl

private lemma intUnitsDiagRep_injective : Function.Injective intUnitsDiagRep := by
  intro u₁ u₂ hu
  rcases Int.units_eq_one_or u₁ with rfl | rfl <;> rcases Int.units_eq_one_or u₂ with rfl | rfl
  · rfl
  · have h01 := _root_.LinearMap.congr_fun hu (0, 1); norm_num [Units.smul_def] at h01
  · have h01 := _root_.LinearMap.congr_fun hu (0, 1); norm_num [Units.smul_def] at h01
  · rfl

private def fstSndHermitianForm : (ℂ × ℂ) →ₗ⋆[ℂ] (ℂ × ℂ) →ₗ[ℂ] ℂ :=
  _root_.LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun p q ↦ star p.1 * q.1 + star p.2 * q.2)
    (fun p q r ↦ by simp only [Prod.fst_add, Prod.snd_add, star_add]; ring)
    (fun c p q ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, star_mul', starRingEnd_apply]; ring)
    (fun p q r ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c p q ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)

@[simp]
private lemma fstSndHermitianForm_apply (p q : ℂ × ℂ) :
    fstSndHermitianForm p q = star p.1 * q.1 + star p.2 * q.2 := rfl

private def crossHermitianForm : (ℂ × ℂ) →ₗ⋆[ℂ] (ℂ × ℂ) →ₗ[ℂ] ℂ :=
  _root_.LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun p q ↦ star p.1 * q.2 + star p.2 * q.1)
    (fun p q r ↦ by simp only [Prod.fst_add, Prod.snd_add, star_add]; ring)
    (fun c p q ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, star_mul', starRingEnd_apply]; ring)
    (fun p q r ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c p q ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)

@[simp]
private lemma crossHermitianForm_apply (p q : ℂ × ℂ) :
    crossHermitianForm p q = star p.1 * q.2 + star p.2 * q.1 := rfl

private lemma isSymm_fstSndHermitianForm : fstSndHermitianForm.IsSymm where
  eq p q := by
    simp only [fstSndHermitianForm_apply, starRingEnd_apply, star_add, star_mul', star_star]; ring

private lemma fstSndHermitianForm_ne_zero : fstSndHermitianForm ≠ 0 := fun h ↦ by
  have h1 : fstSndHermitianForm (1, 0) (1, 0) = 0 := by rw [h]; rfl
  norm_num at h1

private lemma crossHermitianForm_ne_zero : crossHermitianForm ≠ 0 := fun h ↦ by
  have h1 : crossHermitianForm (1, 0) (0, 1) = 0 := by rw [h]; rfl
  norm_num at h1

private lemma isInvariantSesqForm_fstSndHermitianForm :
    IsInvariantSesqForm intUnitsDiagRep fstSndHermitianForm :=
  isInvariantSesqForm_iff.mpr fun u p q ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.smul_def]

private lemma not_isInvariantSesqForm_crossHermitianForm :
    ¬ IsInvariantSesqForm intUnitsDiagRep crossHermitianForm := fun h ↦ by
  have h1 := h.apply (-1 : ℤˣ) (1, 0) (0, 1); norm_num [Units.smul_def] at h1

private lemma isContravariantSesqForm_fstSndHermitianForm :
    IsContravariantSesqForm intUnitsDiagRep fstSndHermitianForm :=
  isContravariantSesqForm_iff.mpr fun u p q ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.smul_def]

private lemma not_isContravariantSesqForm_crossHermitianForm :
    ¬ IsContravariantSesqForm intUnitsDiagRep crossHermitianForm := fun h ↦ by
  have h1 := h.apply (-1 : ℤˣ) (1, 0) (0, 1); norm_num [Units.smul_def] at h1

/-- Active `[Nontrivial]` positive and negative witness bundle on a faithful representation of
`ℤˣ` on `ℂ × ℂ` for both `IsInvariantSesqForm` and `IsContravariantSesqForm`. -/
private theorem exists_nontrivial_sesqForm_witnesses :
    ∃ ρ : Representation ℂ ℤˣ (ℂ × ℂ), Function.Injective ρ ∧
      (∃ H, IsInvariantSesqForm ρ H ∧ H.IsSymm ∧ H ≠ 0) ∧
      (∃ K, K ≠ 0 ∧ ¬ IsInvariantSesqForm ρ K) ∧
      (∃ H, IsContravariantSesqForm ρ H ∧ H.IsSymm ∧ H ≠ 0) ∧
      (∃ K, K ≠ 0 ∧ ¬ IsContravariantSesqForm ρ K) :=
  ⟨intUnitsDiagRep, intUnitsDiagRep_injective,
   ⟨fstSndHermitianForm, isInvariantSesqForm_fstSndHermitianForm,
      isSymm_fstSndHermitianForm, fstSndHermitianForm_ne_zero⟩,
   ⟨crossHermitianForm, crossHermitianForm_ne_zero,
      not_isInvariantSesqForm_crossHermitianForm⟩,
   ⟨fstSndHermitianForm, isContravariantSesqForm_fstSndHermitianForm,
      isSymm_fstSndHermitianForm, fstSndHermitianForm_ne_zero⟩,
   ⟨crossHermitianForm, crossHermitianForm_ne_zero,
      not_isContravariantSesqForm_crossHermitianForm⟩⟩

end Witnesses

end PaperLib.Representation
