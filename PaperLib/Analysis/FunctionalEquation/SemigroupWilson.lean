module

public import PaperLib.Analysis.FunctionalEquation.SemigroupCharacter
public import PaperLib.Analysis.FunctionalEquation.SemigroupSineExt

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Semigroup Variants of d'Alembert's and Wilson's Functional Equations

This module establishes the complete two-way classifications over an algebraically closed field `K`
with `(2 : K) ≠ 0` of Stetkær's semigroup variant of d'Alembert's functional equation
\[
  f(xy) + f(\sigma(y)x) = 2 f(x) f(y)
\]
and its Wilson generalization (Aserrar–Chahbi–Elqorachi)
\[
  f(xy) + f(\sigma(y)x) = 2 f(x) g(y)
\]
on an arbitrary semigroup `S` (not assumed commutative or unital) equipped with an involutive
endomorphism `σ : S →ₙ* S`.

## Main declarations

- `FunctionalEquation.IsSemigroupDAlembert`, `FunctionalEquation.isSemigroupDAlembert_def`,
  `FunctionalEquation.isSemigroupDAlembert_iff`
- `FunctionalEquation.IsSemigroupWilson`, `FunctionalEquation.isSemigroupWilson_def`,
  `FunctionalEquation.isSemigroupWilson_iff`,
  `FunctionalEquation.isSemigroupWilson_self_iff_isSemigroupDAlembert`
- `FunctionalEquation.dAlembertVariant_classification`,
  `FunctionalEquation.dAlembertVariant_abelian`
- `FunctionalEquation.wilsonVariant_classification`, `FunctionalEquation.wilsonVariant_abelian`

## References

* Youssef Aserrar, Elhoucien Elqorachi, *Kannappan-Wilson and Van Vleck-Wilson functional
  equations on semigroups*, arXiv:2405.03835 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace FunctionalEquation

section Definitions

/-- Stetkær's semigroup variant of d'Alembert's functional equation relative to `σ : S → S`:
`f (x * y) + f (σ y * x) = 2 * f x * f y` for all `x, y : S`. -/
@[expose] def IsSemigroupDAlembert {S K : Type*} [Mul S] [Add K] [Mul K] [OfNat K 2]
    (σ : S → S) (f : S → K) : Prop :=
  Semigroup.IsTwistedDAlembert σ f

/-- Definitional unfolding of `FunctionalEquation.IsSemigroupDAlembert`. -/
theorem isSemigroupDAlembert_def {S K : Type*} [Mul S] [Add K] [Mul K] [OfNat K 2]
    (σ : S → S) (f : S → K) :
    IsSemigroupDAlembert σ f = ∀ x y : S, f (x * y) + f (σ y * x) = 2 * f x * f y :=
  rfl

/-- Simp characterization of `FunctionalEquation.IsSemigroupDAlembert`. -/
@[simp, grind =]
theorem isSemigroupDAlembert_iff {S K : Type*} [Mul S] [Add K] [Mul K] [OfNat K 2]
    (σ : S → S) (f : S → K) :
    IsSemigroupDAlembert σ f ↔ ∀ x y : S, f (x * y) + f (σ y * x) = 2 * f x * f y :=
  Iff.rfl

/-- Semigroup variant of Wilson's functional equation relative to `σ : S → S`:
`f (x * y) + f (σ y * x) = 2 * f x * g y` for all `x, y : S`. -/
@[expose] def IsSemigroupWilson {S K : Type*} [Mul S] [Add K] [Mul K] [OfNat K 2]
    (σ : S → S) (f g : S → K) : Prop :=
  Semigroup.IsTwistedWilson σ f g

/-- Definitional unfolding of `FunctionalEquation.IsSemigroupWilson`. -/
theorem isSemigroupWilson_def {S K : Type*} [Mul S] [Add K] [Mul K] [OfNat K 2]
    (σ : S → S) (f g : S → K) :
    IsSemigroupWilson σ f g = ∀ x y : S, f (x * y) + f (σ y * x) = 2 * f x * g y :=
  rfl

/-- Simp characterization of `FunctionalEquation.IsSemigroupWilson`. -/
@[simp, grind =]
theorem isSemigroupWilson_iff {S K : Type*} [Mul S] [Add K] [Mul K] [OfNat K 2]
    (σ : S → S) (f g : S → K) :
    IsSemigroupWilson σ f g ↔ ∀ x y : S, f (x * y) + f (σ y * x) = 2 * f x * g y :=
  Iff.rfl

/-- Wilson's semigroup equation with `g = f` coincides with Stetkær's d'Alembert variant. -/
theorem isSemigroupWilson_self_iff_isSemigroupDAlembert {S K : Type*} [Mul S] [Add K] [Mul K]
    [OfNat K 2] (σ : S → S) (f : S → K) :
    IsSemigroupWilson σ f f ↔ IsSemigroupDAlembert σ f :=
  Iff.rfl

end Definitions

section ParityDecomposition

/-- Parity decomposition identities for any solution `(f, g)` of `IsSemigroupWilson σ f g` when
`σ : S →ₙ* S` is involutive and `(2 : K) ≠ 0`. -/
private theorem wilson_parity_relations {S K : Type*} [Semigroup S] [Field K] (h2 : (2 : K) ≠ 0)
    {σ : S →ₙ* S} (hσ : Function.Involutive σ) {f g : S → K}
    (hw : IsSemigroupWilson σ f g) :
    (∀ x y : S, oddPart f σ (x * y) = f x * g y - f (σ y) * g x) ∧
    (∀ x y : S, evenPart f σ x * evenPart g σ y = evenPart f σ y * evenPart g σ x) ∧
    (∀ x y : S, oddPart f σ x * oddPart g σ y + oddPart f σ y * oddPart g σ x = 0) := by
  have hodd : ∀ x y : S, oddPart f σ (x * y) = f x * g y - f (σ y) * g x := fun x y ↦ by
    have h1 := hw x y
    have h2xy := hw (σ y) x
    rw [← map_mul σ] at h2xy
    simp only [oddPart_apply]
    field_simp [h2]
    linear_combination h1 - h2xy
  have hcomb : ∀ x y : S,
      evenPart f σ x * evenPart g σ y - evenPart f σ y * evenPart g σ x +
        (oddPart f σ x * oddPart g σ y + oddPart f σ y * oddPart g σ x) = 0 := by
    intro x y
    have hxy := hodd x y
    have hsxsy := hodd (σ x) (σ y)
    rw [← map_mul σ, oddPart_comp_involutive f hσ (x * y), hσ y] at hsxsy
    have hsum : (f x * g y - f (σ y) * g x) + (f (σ x) * g (σ y) - f y * g (σ x)) = 0 := by
      linear_combination -hxy - hsxsy
    have hfx := (evenPart_add_oddPart h2 f σ x).symm
    have hfsx := (evenPart_sub_oddPart h2 f σ x).symm
    have hfy := (evenPart_add_oddPart h2 f σ y).symm
    have hfsy := (evenPart_sub_oddPart h2 f σ y).symm
    have hgx := (evenPart_add_oddPart h2 g σ x).symm
    have hgsx := (evenPart_sub_oddPart h2 g σ x).symm
    have hgy := (evenPart_add_oddPart h2 g σ y).symm
    have hgsy := (evenPart_sub_oddPart h2 g σ y).symm
    rw [hfx, hfsx, hfy, hfsy, hgx, hgsx, hgy, hgsy] at hsum
    have h2eq : (2 : K) * (evenPart f σ x * evenPart g σ y - evenPart f σ y * evenPart g σ x +
        (oddPart f σ x * oddPart g σ y + oddPart f σ y * oddPart g σ x)) = 0 := by
      linear_combination hsum
    exact (mul_eq_zero.mp h2eq).resolve_left h2
  refine ⟨hodd, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have h1 := hcomb x y
    have h2y := hcomb x (σ y)
    rw [evenPart_comp_involutive g hσ y, evenPart_comp_involutive f hσ y,
      oddPart_comp_involutive g hσ y, oddPart_comp_involutive f hσ y] at h2y
    have h2even : (2 : K) * (evenPart f σ x * evenPart g σ y -
        evenPart f σ y * evenPart g σ x) = 0 := by
      linear_combination h1 + h2y
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2even).resolve_left h2)
  · have h1 := hcomb x y
    have h2y := hcomb x (σ y)
    rw [evenPart_comp_involutive g hσ y, evenPart_comp_involutive f hσ y,
      oddPart_comp_involutive g hσ y, oddPart_comp_involutive f hσ y] at h2y
    have h2odd : (2 : K) * (oddPart f σ x * oddPart g σ y +
        oddPart f σ y * oddPart g σ x) = 0 := by
      linear_combination h1 - h2y
    exact (mul_eq_zero.mp h2odd).resolve_left h2

end ParityDecomposition

section DAlembert

/-- **Classification of Stetkær's semigroup d'Alembert equation**: over an algebraically closed
field `K` with `(2 : K) ≠ 0`, given a semigroup `S` and an involutive endomorphism `σ : S →ₙ* S`,
`f : S → K` satisfies `f (x * y) + f (σ y * x) = 2 * f x * f y` for all `x, y : S` if and only if
there exists a multiplicative map `χ : S →ₙ* K` (possibly `0` when `f = 0`) such that
`f x = (χ x + χ (σ x)) / 2` for all `x : S`. -/
theorem dAlembertVariant_classification {S K : Type*} [Semigroup S] [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) {σ : S →ₙ* S} (hσ : Function.Involutive σ) (f : S → K) :
    IsSemigroupDAlembert σ f ↔ ∃ χ : S →ₙ* K, ∀ x : S, f x = (χ x + χ (σ x)) / 2 := by
  constructor
  · intro hdf
    obtain ⟨_, _, hodd_sep⟩ :=
      wilson_parity_relations h2 hσ ((isSemigroupWilson_self_iff_isSemigroupDAlembert σ f).mpr hdf)
    have hfo_zero : oddPart f σ = 0 := by
      rcases eq_zero_or_eq_zero_of_mul_add_mul_comm_eq_zero h2 hodd_sep with h | h <;> exact h
    have hf_even : ∀ x : S, f (σ x) = f x := fun x ↦ by
      have hx : (f x - f (σ x)) / 2 = 0 := congrFun hfo_zero x
      field_simp [h2] at hx
      linear_combination -hx
    let Φ : S → S → K := fun x y ↦ f (x * y) - f x * f y
    by_cases hΦ : ∀ x y : S, Φ x y = 0
    · have hmul : IsMultiplicative f := fun x y ↦ sub_eq_zero.mp (hΦ x y)
      refine ⟨hmul.toMulHom, fun x ↦ ?_⟩
      dsimp only [IsMultiplicative.toMulHom_apply]
      rw [hf_even x]
      field_simp [h2]
      ring
    · obtain ⟨x₀, y₀, hxy₀⟩ : ∃ x₀ y₀ : S, Φ x₀ y₀ ≠ 0 := by
        by_contra! hall
        exact hΦ hall
      have hΦ_symm1 : ∀ a b : S, Φ (σ b) a = -Φ a b := fun a b ↦ by
        dsimp only [Φ]
        have hab := hdf a b
        rw [hf_even b]
        linear_combination hab
      have hΦ_symm2 : ∀ a b : S, Φ a (σ b) = -Φ b a := fun a b ↦ by
        have h := hΦ_symm1 a (σ b)
        rw [hσ b] at h
        linear_combination h
      have hcocycle : ∀ a b c : S,
          Φ (a * b) c - Φ a (b * c) = f a * Φ b c - f c * Φ a b := fun a b c ↦ by
        dsimp only [Φ]
        rw [mul_assoc a b c]
        ring
      have hsineΦ : ∀ y w x : S, Φ (w * x) y = Φ w y * f x + Φ x y * f w := by
        intro y w x
        have e1 := hcocycle x y (σ w)
        have e2 := hcocycle w x y
        have e3 := hcocycle (σ y) w x
        have hs1 : Φ (x * y) (σ w) = -Φ w (x * y) := hΦ_symm2 (x * y) w
        have hs2 : Φ (σ y * w) x = -Φ x (y * σ w) := by
          have h := hΦ_symm1 x (y * σ w)
          rwa [map_mul σ, hσ w] at h
        have hs3 : Φ y (σ w) = -Φ w y := hΦ_symm2 y w
        have hs4 : Φ (σ y) (w * x) = -Φ (w * x) y := hΦ_symm1 (w * x) y
        have hs5 : Φ (σ y) w = -Φ w y := hΦ_symm1 w y
        rw [hs1, hs3, hf_even w] at e1
        rw [hs2, hs4, hs5, hf_even y] at e3
        have h2eq : (2 : K) * Φ (w * x) y = (2 : K) * (Φ w y * f x + Φ x y * f w) := by
          linear_combination e2 + e3 - e1
        exact mul_left_cancel₀ h2 h2eq
      let g₀ : S → K := fun x ↦ Φ x y₀
      have hg₀_ne : g₀ ≠ 0 := fun hz ↦ hxy₀ (congrFun hz x₀)
      rcases (sineAddition_classification h2 hg₀_ne).mp (hsineΦ y₀) with
        ⟨hf_mul, _⟩ | ⟨χ₁, χ₂, _, hχne, _, _, hf_form⟩
      · exact False.elim (hxy₀ (sub_eq_zero.mpr (hf_mul x₀ y₀)))
      · have hrel : ∀ x y : S,
            (χ₁ (σ y) - χ₂ y) * χ₁ x + (χ₂ (σ y) - χ₁ y) * χ₂ x = 0 := fun x y ↦ by
          have hxy := hdf x y
          rw [hf_form (x * y), hf_form (σ y * x), hf_form x, hf_form y,
            map_mul χ₁, map_mul χ₂, map_mul χ₁, map_mul χ₂] at hxy
          field_simp [h2] at hxy
          linear_combination hxy
        have h₁_ne : ∃ x : S, χ₁ x ≠ 0 := by
          by_contra! h₁0
          have h₂_ne : ∃ x : S, χ₂ x ≠ 0 := by
            by_contra! h₂0
            exact hχne (MulHom.ext fun x ↦ by rw [h₁0 x, h₂0 x])
          obtain ⟨z₀, hz₀⟩ := h₂_ne
          have hzz := hrel z₀ (σ z₀)
          rw [h₁0 (σ (σ z₀)), h₁0 (σ z₀), h₁0 z₀, hσ z₀] at hzz
          simp only [zero_sub, mul_zero, sub_zero, zero_add] at hzz
          exact hz₀ (mul_self_eq_zero.mp hzz)
        have h₂_ne : ∃ x : S, χ₂ x ≠ 0 := by
          by_contra! h₂0
          obtain ⟨z₀, hz₀⟩ := h₁_ne
          have hzz := hrel z₀ (σ z₀)
          rw [h₂0 (σ (σ z₀)), h₂0 (σ z₀), h₂0 z₀, hσ z₀] at hzz
          simp only [sub_zero, zero_sub, mul_zero, add_zero] at hzz
          exact hz₀ (mul_self_eq_zero.mp hzz)
        have hχ₂_eq : ∀ y : S, χ₂ y = χ₁ (σ y) := fun y ↦ by
          have hy := (MulHom.smul_add_smul_eq_zero_iff hχne h₁_ne h₂_ne).mp fun x ↦ hrel x y
          exact (sub_eq_zero.mp hy.1).symm
        exact ⟨χ₁, fun x ↦ by rw [hf_form x, hχ₂_eq x]⟩
  · rintro ⟨χ, hf⟩ x y
    simp only [hf, map_mul]
    rw [hσ y]
    field_simp [h2]
    ring

/-- Every solution `f : S → K` of Stetkær's semigroup d'Alembert equation over an algebraically
closed field `K` with `(2 : K) ≠ 0` is abelian. -/
theorem dAlembertVariant_abelian {S K : Type*} [Semigroup S] [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) {σ : S →ₙ* S} (hσ : Function.Involutive σ) {f : S → K}
    (hdf : IsSemigroupDAlembert σ f) : IsAbelian f := by
  obtain ⟨χ, hf⟩ := (dAlembertVariant_classification h2 hσ f).mp hdf
  have ha1 : IsAbelian (χ : S → K) := IsAbelian.of_isMultiplicative (isMultiplicative_mulHom χ)
  have ha2 : IsAbelian (fun x ↦ χ (σ x)) := ha1.comp_mulHom σ
  have hffun : f = fun x ↦ (2 : K)⁻¹ * (χ x + χ (σ x)) := funext fun x ↦ by
    rw [hf x, div_eq_inv_mul, mul_comm]
  rw [hffun]
  exact (ha1.add ha2).smul (2 : K)⁻¹

end DAlembert

section Wilson

/-- **Classification of the semigroup Wilson functional equation** (Aserrar–Chahbi–Elqorachi):
over an algebraically closed field `K` with `(2 : K) ≠ 0`, given a semigroup `S`, an involutive
endomorphism `σ : S →ₙ* S`, and `f, g : S → K` with `g ≠ 0`, the pair `(f, g)` satisfies
`f (x * y) + f (σ y * x) = 2 * f x * g y` for all `x, y : S` if and only if one of the following
holds:
1. `f = 0`;
2. there exist a nonzero multiplicative map `χ : S →ₙ* K` and constants `α, β : K`, not both zero,
   such that `f x = α * χ x + β * χ (σ x)` and `g x = (χ x + χ (σ x)) / 2` for all `x : S`;
3. there exist a nonzero `σ`-invariant multiplicative map `χ : S →ₙ* K` (`χ.comp σ = χ`), a nonzero
   odd map `φ : S → K` (`φ ∘ σ = -φ`) satisfying `IsSpecialSineAddition φ χ`, and `γ₁ : K` such that
   `f x = γ₁ * χ x + φ x` and `g x = χ x` for all `x : S`. -/
theorem wilsonVariant_classification {S K : Type*} [Semigroup S] [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) {σ : S →ₙ* S} (hσ : Function.Involutive σ) {f g : S → K}
    (hg_ne : g ≠ 0) :
    IsSemigroupWilson σ f g ↔
      f = 0 ∨
      (∃ (χ : S →ₙ* K) (α β : K), (∃ x, χ x ≠ 0) ∧ (α ≠ 0 ∨ β ≠ 0) ∧
        (∀ x, f x = α * χ x + β * χ (σ x)) ∧ ∀ x, g x = (χ x + χ (σ x)) / 2) ∨
      (∃ (χ : S →ₙ* K) (φ : S → K) (γ₁ : K), (∃ x, χ x ≠ 0) ∧ φ ≠ 0 ∧
        IsSpecialSineAddition φ χ ∧ χ.comp σ = χ ∧ (∀ x, φ (σ x) = -φ x) ∧
        (∀ x, f x = γ₁ * χ x + φ x) ∧ ∀ x, g x = χ x) := by
  constructor
  · intro hw
    by_cases hf0 : f = 0
    · exact Or.inl hf0
    obtain ⟨hodd, heven_sep, hodd_sep⟩ := wilson_parity_relations h2 hσ hw
    by_cases hfo0 : oddPart f σ = 0
    · have hf_even : ∀ x : S, f (σ x) = f x := fun x ↦ by
        have hx : (f x - f (σ x)) / 2 = 0 := congrFun hfo0 x
        field_simp [h2] at hx
        linear_combination -hx
      have hprop : ∀ x y : S, f x * g y = g x * f y := fun x y ↦ by
        have hxy := hodd x y
        rw [hfo0, Pi.zero_apply, hf_even y] at hxy
        linear_combination -hxy
      obtain ⟨c, hc⟩ := exists_eq_smul_of_mul_eq_mul hf0 hprop
      have hc_ne : c ≠ 0 := fun hc0 ↦ hg_ne (funext fun x ↦ by simp [hc x, hc0])
      have hdA : IsSemigroupDAlembert σ g := fun x y ↦ by
        rw [hc (x * y), hc (σ y * x), hc x]
        have hxy := hw x y
        linear_combination c * hxy
      obtain ⟨χ, hg_form⟩ := (dAlembertVariant_classification h2 hσ g).mp hdA
      have hχ_ne : ∃ x : S, χ x ≠ 0 := by
        by_contra! hχ0
        exact hg_ne (funext fun x ↦ by simp [hg_form x, hχ0])
      have ha_ne : (2 * c)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero h2 hc_ne)
      refine Or.inr (Or.inl ⟨χ, (2 * c)⁻¹, (2 * c)⁻¹, hχ_ne, Or.inl ha_ne, fun x ↦ ?_, hg_form⟩)
      have hgx := hg_form x
      rw [hc x] at hgx
      field_simp [h2, hc_ne] at hgx ⊢
      linear_combination hgx
    · have hgo0 : oddPart g σ = 0 :=
        (eq_zero_or_eq_zero_of_mul_add_mul_comm_eq_zero h2 hodd_sep).resolve_left hfo0
      have hg_even : ∀ x : S, g (σ x) = g x := fun x ↦ by
        have hx : (g x - g (σ x)) / 2 = 0 := congrFun hgo0 x
        field_simp [h2] at hx
        linear_combination -hx
      have hge_eq : ∀ x : S, evenPart g σ x = g x := fun x ↦ by
        simp only [evenPart_apply, hg_even x]
        field_simp [h2]
        ring
      have hprop_even : ∀ x y : S, g x * evenPart f σ y = evenPart f σ x * g y := fun x y ↦ by
        have hxy := heven_sep x y
        rw [hge_eq y, hge_eq x] at hxy
        linear_combination -hxy
      obtain ⟨γ₁, hγ₁⟩ := exists_eq_smul_of_mul_eq_mul hg_ne hprop_even
      have hf_decomp : ∀ x : S, f x = γ₁ * g x + oddPart f σ x := fun x ↦ by
        rw [← evenPart_add_oddPart h2 f σ x, hγ₁ x]
      have hfs_decomp : ∀ x : S, f (σ x) = γ₁ * g x - oddPart f σ x := fun x ↦ by
        rw [← evenPart_sub_oddPart h2 f σ x, hγ₁ x]
      have hsine : ∀ x y : S,
          oddPart f σ (x * y) = oddPart f σ x * g y + oddPart f σ y * g x := fun x y ↦ by
        have hxy := hodd x y
        rw [hf_decomp x, hfs_decomp y] at hxy
        linear_combination hxy
      rcases (sineAddition_classification h2 hfo0).mp hsine with
        ⟨hg_mul, hsp⟩ | ⟨χ₁, χ₂, c, hχne, hc_ne, hfo_form, hg_form⟩
      · refine Or.inr (Or.inr ⟨hg_mul.toMulHom, oddPart f σ, γ₁, ?_, hfo0, hsp, ?_,
            oddPart_comp_involutive f hσ, hf_decomp, fun _ ↦ rfl⟩)
        · exact Function.ne_iff.mp hg_ne
        · ext x
          exact hg_even x
      · have hχ₂_eq : ∀ x : S, χ₂ x = χ₁ (σ x) := fun x ↦ by
          have h1 : χ₁ (σ x) - χ₂ (σ x) = -(χ₁ x - χ₂ x) := by
            have hox := oddPart_comp_involutive f hσ x
            rw [hfo_form (σ x), hfo_form x] at hox
            have hm : c * (χ₁ (σ x) - χ₂ (σ x)) = c * (-(χ₁ x - χ₂ x)) := by
              linear_combination hox
            exact mul_left_cancel₀ hc_ne hm
          have h2eq : χ₁ (σ x) + χ₂ (σ x) = χ₁ x + χ₂ x := by
            have hgx := hg_even x
            rw [hg_form (σ x), hg_form x] at hgx
            field_simp [h2] at hgx
            exact hgx
          have h2x : (2 : K) * χ₂ x = (2 : K) * χ₁ (σ x) := by linear_combination -(h1 + h2eq)
          exact mul_left_cancel₀ h2 h2x
        have hχ₁_ne : ∃ x : S, χ₁ x ≠ 0 := by
          by_contra! hχ₁0
          exact hg_ne (funext fun x ↦ by simp [hg_form x, hχ₂_eq x, hχ₁0])
        have hab_ne : γ₁ / 2 + c ≠ 0 ∨ γ₁ / 2 - c ≠ 0 := by
          by_contra! hab0
          have h2c : (2 : K) * c = 0 := by linear_combination hab0.1 - hab0.2
          exact hc_ne ((mul_eq_zero.mp h2c).resolve_left h2)
        refine Or.inr (Or.inl ⟨χ₁, γ₁ / 2 + c, γ₁ / 2 - c, hχ₁_ne, hab_ne, fun x ↦ ?_,
          fun x ↦ by rw [hg_form x, hχ₂_eq x]⟩)
        rw [hf_decomp x, hg_form x, hfo_form x, hχ₂_eq x]
        field_simp [h2]
        ring
  · rintro (rfl | ⟨χ, α, β, _, _, hf, hg⟩ | ⟨χ, φ, γ₁, _, _, hsp, hχσ, hφσ, hf, hg⟩) x y
    · simp
    · simp only [hf, hg, map_mul]
      rw [hσ y]
      field_simp [h2]
      ring
    · have hχinv : ∀ z, χ (σ z) = χ z := fun z ↦ by
        simpa [MulHom.coe_comp] using DFunLike.congr_fun hχσ z
      rw [hf (x * y), hf (σ y * x), hf x, hg y, map_mul χ, map_mul χ, hsp x y, hsp (σ y) x,
        hχinv y, hφσ y]
      ring

/-- Every solution `(f, g)` of `IsSemigroupWilson σ f g` with `f ≠ 0` and `g ≠ 0` over an
algebraically closed field `K` with `(2 : K) ≠ 0` consists of abelian functions. -/
theorem wilsonVariant_abelian {S K : Type*} [Semigroup S] [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) {σ : S →ₙ* S} (hσ : Function.Involutive σ) {f g : S → K}
    (hf_ne : f ≠ 0) (hg_ne : g ≠ 0) (hw : IsSemigroupWilson σ f g) :
    IsAbelian f ∧ IsAbelian g := by
  rcases (wilsonVariant_classification h2 hσ hg_ne).mp hw with
    rfl | ⟨χ, α, β, _, _, hf, hg⟩ | ⟨χ, φ, γ₁, _, _, hsp, _, _, hf, hg⟩
  · exact False.elim (hf_ne rfl)
  · have ha1 : IsAbelian (χ : S → K) := IsAbelian.of_isMultiplicative (isMultiplicative_mulHom χ)
    have ha2 : IsAbelian (fun x ↦ χ (σ x)) := ha1.comp_mulHom σ
    refine ⟨?_, ?_⟩
    · have hffun : f = fun x ↦ α * χ x + β * χ (σ x) := funext hf
      rw [hffun]
      exact (ha1.smul α).add (ha2.smul β)
    · have hgfun : g = fun x ↦ (2 : K)⁻¹ * (χ x + χ (σ x)) := funext fun x ↦ by
        rw [hg x, div_eq_inv_mul, mul_comm]
      rw [hgfun]
      exact (ha1.add ha2).smul (2 : K)⁻¹
  · have haχ : IsAbelian (χ : S → K) := IsAbelian.of_isMultiplicative (isMultiplicative_mulHom χ)
    have haφ : IsAbelian φ := hsp.isAbelian (isMultiplicative_mulHom χ)
    refine ⟨?_, ?_⟩
    · have hffun : f = fun x ↦ γ₁ * χ x + φ x := funext hf
      rw [hffun]
      exact (haχ.smul γ₁).add haφ
    · have hgfun : g = fun x ↦ χ x := funext hg
      rwa [hgfun]

end Wilson

section Witnesses

/-- Concrete non-abelian, non-monoidal semigroup `Equiv.Perm (Fin 3) × Multiplicative (ℕ+ × ℕ+)`
with a non-identity involutive automorphism `σ` witnessing:
1. `S` is non-commutative and has neither a left nor a right identity element;
2. a nonzero solution `(f₂, g₂)` in Wilson Family (2) with `χ ≠ χ.comp σ`;
3. a nonzero solution `(f₃, g₃)` in Wilson Family (3) with non-constant `χ` and `φ ≠ 0`; and
4. a function `h : S → ℂ` that is not central (hence not abelian) and satisfies neither
   `IsSemigroupDAlembert σ h` nor `IsSemigroupWilson σ h g` for any `g ≠ 0`. -/
private theorem nonAbelianNonMonoidal_wilson_witnesses :
    let S := Equiv.Perm (Fin 3) × Multiplicative (ℕ+ × ℕ+)
    ∃ (σ : S →ₙ* S) (f₂ g₂ f₃ g₃ h : S → ℂ),
      Function.Involutive σ ∧
      (∃ x y : S, x * y ≠ y * x) ∧
      (¬ ∃ e : S, ∀ x : S, e * x = x) ∧
      (¬ ∃ e : S, ∀ x : S, x * e = x) ∧
      (f₂ ≠ 0 ∧ g₂ ≠ 0 ∧ f₂ ≠ g₂ ∧ IsSemigroupWilson σ f₂ g₂) ∧
      (f₃ ≠ 0 ∧ g₃ ≠ 0 ∧ f₃ ≠ g₃ ∧ IsSemigroupWilson σ f₃ g₃) ∧
      (¬ IsCentral h ∧ ¬ IsSemigroupDAlembert σ h ∧
        ∀ g : S → ℂ, g ≠ 0 → ¬ IsSemigroupWilson σ h g) := by
  let S := Equiv.Perm (Fin 3) × Multiplicative (ℕ+ × ℕ+)
  let τ₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hτ₀_sq : τ₀ * τ₀ = 1 := Equiv.swap_mul_self 0 1
  let σ : S →ₙ* S :=
    { toFun := fun x ↦ (τ₀ * x.1 * τ₀, Multiplicative.ofAdd x.2.toAdd.swap)
      map_mul' := fun x y ↦ by
        refine Prod.ext ?_ rfl
        dsimp only [Prod.fst_mul]
        calc
          τ₀ * (x.1 * y.1) * τ₀ = (τ₀ * x.1) * (τ₀ * τ₀) * (y.1 * τ₀) := by
            rw [hτ₀_sq, mul_one]; group
          _ = (τ₀ * x.1 * τ₀) * (τ₀ * y.1 * τ₀) := by group }
  have hσ : Function.Involutive σ := fun x ↦ by
    refine Prod.ext ?_ ?_
    · dsimp only [σ, MulHom.coe_mk]
      calc
        τ₀ * (τ₀ * x.1 * τ₀) * τ₀ = (τ₀ * τ₀) * x.1 * (τ₀ * τ₀) := by group
        _ = x.1 := by rw [hτ₀_sq, one_mul, mul_one]
    · exact Multiplicative.toAdd.injective (Prod.swap_swap _)
  let χ : S →ₙ* ℂ :=
    { toFun := fun x ↦ (2 : ℂ) ^ (x.2.toAdd.1 : ℕ)
      map_mul' := fun x y ↦ by
        change (2 : ℂ) ^ ((x.2.toAdd.1 + y.2.toAdd.1 : ℕ+) : ℕ) = _
        rw [PNat.add_coe, pow_add] }
  let χ₀ : S →ₙ* ℂ :=
    { toFun := fun x ↦ (2 : ℂ) ^ ((x.2.toAdd.1 : ℕ) + (x.2.toAdd.2 : ℕ))
      map_mul' := fun x y ↦ by
        change (2 : ℂ) ^ (((x.2.toAdd.1 + y.2.toAdd.1 : ℕ+) : ℕ) +
          ((x.2.toAdd.2 + y.2.toAdd.2 : ℕ+) : ℕ)) = _
        rw [PNat.add_coe, PNat.add_coe]
        have hadd : (x.2.toAdd.1 : ℕ) + (y.2.toAdd.1 : ℕ) +
            ((x.2.toAdd.2 : ℕ) + (y.2.toAdd.2 : ℕ)) =
            ((x.2.toAdd.1 : ℕ) + (x.2.toAdd.2 : ℕ)) +
            ((y.2.toAdd.1 : ℕ) + (y.2.toAdd.2 : ℕ)) := by omega
        rw [hadd, pow_add] }
  let φ : S → ℂ := fun x ↦ (((x.2.toAdd.1 : ℕ) : ℂ) - ((x.2.toAdd.2 : ℕ) : ℂ)) * χ₀ x
  let f₂ : S → ℂ := fun x ↦ 2 * χ x + χ (σ x)
  let g₂ : S → ℂ := fun x ↦ (χ x + χ (σ x)) / 2
  let f₃ : S → ℂ := fun x ↦ χ₀ x + φ x
  let g₃ : S → ℂ := fun x ↦ χ₀ x
  let h : S → ℂ := fun x ↦ if x.1 0 = 1 then 1 else 0
  let p11 : S := (1, Multiplicative.ofAdd (1, 1))
  let p21 : S := (1, Multiplicative.ofAdd (2, 1))
  refine ⟨σ, f₂, g₂, f₃, g₃, h, hσ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(Equiv.swap 0 1, Multiplicative.ofAdd (1, 1)),
      (Equiv.swap 1 2, Multiplicative.ofAdd (1, 1)), ?_⟩
    intro heq
    have hperm : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) : Equiv.Perm (Fin 3)) 0 =
        ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) : Equiv.Perm (Fin 3)) 0 :=
      Equiv.Perm.ext_iff.mp (congrArg Prod.fst heq) 0
    have h1 : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) : Equiv.Perm (Fin 3)) 0 = 1 := by
      decide
    have h2 : ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) : Equiv.Perm (Fin 3)) 0 = 2 := by
      decide
    rw [h1, h2] at hperm
    exact absurd hperm (by decide)
  · rintro ⟨e, he⟩
    have h1 : (e * p11).2.toAdd.1 = p11.2.toAdd.1 := by rw [he p11]
    change (e.2.toAdd.1 + 1 : ℕ+) = 1 at h1
    have hnat : (e.2.toAdd.1 : ℕ) + 1 = 1 := by
      simpa [PNat.add_coe] using congrArg PNat.val h1
    exact e.2.toAdd.1.ne_zero (by omega)
  · rintro ⟨e, he⟩
    have h1 : (p11 * e).2.toAdd.1 = p11.2.toAdd.1 := by rw [he p11]
    change (1 + e.2.toAdd.1 : ℕ+) = 1 at h1
    have hnat : 1 + (e.2.toAdd.1 : ℕ) = 1 := by
      simpa [PNat.add_coe] using congrArg PNat.val h1
    exact e.2.toAdd.1.ne_zero (by omega)
  · have hf₂_p11 : f₂ p11 = 6 := by norm_num [f₂, χ, σ, p11]
    have hg₂_p11 : g₂ p11 = 2 := by norm_num [g₂, χ, σ, p11]
    have hf₂_ne : f₂ ≠ 0 := fun hz ↦ by rw [hz] at hf₂_p11; norm_num at hf₂_p11
    have hg₂_ne : g₂ ≠ 0 := fun hz ↦ by rw [hz] at hg₂_p11; norm_num at hg₂_p11
    have hfg₂_ne : f₂ ≠ g₂ := fun heq ↦ by rw [heq, hg₂_p11] at hf₂_p11; norm_num at hf₂_p11
    have hw₂ : IsSemigroupWilson σ f₂ g₂ :=
      (wilsonVariant_classification two_ne_zero hσ hg₂_ne).mpr
        (Or.inr (Or.inl ⟨χ, 2, 1, ⟨p11, by norm_num [χ, p11]⟩, Or.inl two_ne_zero,
          fun x ↦ by simp [f₂], fun _ ↦ rfl⟩))
    exact ⟨hf₂_ne, hg₂_ne, hfg₂_ne, hw₂⟩
  · have hf₃_p21 : f₃ p21 = 16 := by norm_num [f₃, φ, χ₀, p21]
    have hg₃_p21 : g₃ p21 = 8 := by norm_num [g₃, χ₀, p21]
    have hf₃_ne : f₃ ≠ 0 := fun hz ↦ by rw [hz] at hf₃_p21; norm_num at hf₃_p21
    have hg₃_ne : g₃ ≠ 0 := fun hz ↦ by rw [hz] at hg₃_p21; norm_num at hg₃_p21
    have hfg₃_ne : f₃ ≠ g₃ := fun heq ↦ by rw [heq, hg₃_p21] at hf₃_p21; norm_num at hf₃_p21
    have hsp : IsSpecialSineAddition φ χ₀ := fun x y ↦ by
      dsimp only [φ]
      rw [map_mul χ₀]
      change ((((x.2.toAdd.1 + y.2.toAdd.1 : ℕ+) : ℕ) : ℂ) -
          (((x.2.toAdd.2 + y.2.toAdd.2 : ℕ+) : ℕ) : ℂ)) * (χ₀ x * χ₀ y) = _
      rw [PNat.add_coe, PNat.add_coe]
      push_cast
      ring
    have hχ₀σ : χ₀.comp σ = χ₀ := by
      ext x
      simp only [MulHom.coe_comp, Function.comp_def, χ₀, σ, MulHom.coe_mk,
        toAdd_ofAdd, Prod.fst_swap, Prod.snd_swap]
      rw [add_comm]
    have hφσ : ∀ x : S, φ (σ x) = -φ x := fun x ↦ by
      have hχx : χ₀ (σ x) = χ₀ x := DFunLike.congr_fun hχ₀σ x
      dsimp only [φ]
      rw [hχx]
      simp only [σ, MulHom.coe_mk, toAdd_ofAdd, Prod.fst_swap, Prod.snd_swap]
      ring
    have hφ_ne : φ ≠ 0 := fun hz ↦ by
      have hp : φ p21 = 0 := congrFun hz p21
      norm_num [φ, χ₀, p21] at hp
    have hw₃ : IsSemigroupWilson σ f₃ g₃ :=
      (wilsonVariant_classification two_ne_zero hσ hg₃_ne).mpr
        (Or.inr (Or.inr ⟨χ₀, φ, 1, ⟨p11, by norm_num [χ₀, p11]⟩, hφ_ne, hsp, hχ₀σ, hφσ,
          fun x ↦ by simp [f₃], fun _ ↦ rfl⟩))
    exact ⟨hf₃_ne, hg₃_ne, hfg₃_ne, hw₃⟩
  · have hnot_cent : ¬ IsCentral h := by
      intro hcent
      have hc := hcent (Equiv.swap 0 1, Multiplicative.ofAdd (1, 1))
        (Equiv.swap 1 2, Multiplicative.ofAdd (1, 1))
      have h1 : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) : Equiv.Perm (Fin 3)) 0 = 1 := by
        decide
      have h2 : ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) : Equiv.Perm (Fin 3)) 0 = 2 := by
        decide
      change (if ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) : Equiv.Perm (Fin 3)) 0 = 1
          then (1 : ℂ) else 0) =
        if ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) : Equiv.Perm (Fin 3)) 0 = 1
          then 1 else 0 at hc
      rw [h1, h2] at hc
      norm_num at hc
    have hh_ne : h ≠ 0 := fun hz ↦ by
      have hp : h (Equiv.swap 0 1, Multiplicative.ofAdd (1, 1)) = 0 := congrFun hz _
      have h01 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
      dsimp only [h] at hp
      rw [h01] at hp
      norm_num at hp
    refine ⟨hnot_cent, fun hd ↦ hnot_cent (dAlembertVariant_abelian two_ne_zero hσ hd).1,
      fun g hg hw ↦ hnot_cent (wilsonVariant_abelian two_ne_zero hσ hh_ne hg hw).1.1⟩

end Witnesses

end FunctionalEquation
