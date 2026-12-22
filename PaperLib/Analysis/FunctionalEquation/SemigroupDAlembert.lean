module

public import PaperLib.Analysis.FunctionalEquation.SemigroupCharacter
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Stetkær's d'Alembert Variant and Cosine–Sine Difference Equation on Semigroups

Algebraic and topological classification of Stetkær's variant of d'Alembert's functional equation
`f (x * y) + f (σ y * x) = 2 * f x * f y` for an involutive semigroup automorphism `σ : S ≃* S`,
and of the Stetkær–Ebanks cosine–sine difference specialization
`f (x * y) = f x * g y + f y * g x - g x * g y` on an arbitrary semigroup `S`.

## Main declarations

- `Semigroup.IsAbelian.apply_mul_four`: four-factor middle swap invariance under an abelian map.
- `Semigroup.IsStetkaerDAlembert`, `Semigroup.isStetkaerDAlembert_def`,
  `Semigroup.isStetkaerDAlembert_iff`, `Semigroup.isStetkaerDAlembert_const_zero`,
  `Semigroup.isStetkaerDAlembert_half_add_comp`, `Semigroup.IsStetkaerDAlembert.isAbelian`,
  `Semigroup.isStetkaerDAlembert_iff_exists_mulHom`,
  `Semigroup.continuous_mulHom_of_eq_half_add`,
  `Semigroup.isStetkaerDAlembert_continuous_exists_mulHom`:
  Stetkær's d'Alembert equation, abelianness, character average theorem, and continuity.
- `Semigroup.IsCosineSineDiff`, `Semigroup.isCosineSineDiff_def`,
  `Semigroup.isCosineSineDiff_iff`, `Semigroup.IsCosineSineDiff.eq_zero_or_two_smul_of_sqSet`,
  `Semigroup.exists_idealLayerExt_of_mul_add_eq`, `Semigroup.isCosineSineDiff_iff_phi_cases`,
  `Semigroup.isCosineSineDiff_iff_cases`, `Semigroup.isCosineSineDiff_cases_disjoint`,
  `Semigroup.IsCosineSineDiff.isAbelian`, `Semigroup.IsCosineSineDiff.continuous_right`,
  `Semigroup.continuous_mulHom_pair_of_eq_linComb`,
  `Semigroup.continuous_character_sine_of_eq_half_add`,
  `Semigroup.continuous_character_sine_of_eq_add`,
  `Semigroup.continuous_idealLayerExt_of_eq_half_add`,
  `Semigroup.continuous_idealLayerExt_of_eq_add`, `Semigroup.IsCosineSineDiff.continuous_cases`:
  cosine–sine difference specialization, seven-family classifications, disjointness, abelianness,
  and automatic continuity.

## References

* Youssef Aserrar, Elhoucien Elqorachi, *Five Trigonometric addition laws on semigroups*,
  arXiv:2210.06181 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Semigroup

section AbelianHelper

variable {S α : Type*} [Semigroup S]

/-- Middle-factor swap on a four-factor product under an abelian function. -/
theorem IsAbelian.apply_mul_four {f : S → α} (hf : IsAbelian f) (a b c d : S) :
    f (a * b * (c * d)) = f (a * c * (b * d)) :=
  calc f (a * b * (c * d)) = f (a * b * c * d) := by rw [← mul_assoc]
    _ = f (c * (a * b) * d) := (hf.apply_mul_left_comm (a * b) c d).symm
    _ = f (c * a * (b * d)) := by rw [← mul_assoc c a b, mul_assoc (c * a) b d]
    _ = f (a * c * (b * d)) := hf.apply_mul_left_comm a c (b * d)

end AbelianHelper

section StetkaerDAlembert

variable {S : Type*} [Semigroup S]

/-- A function `f : S → ℂ` satisfies **Stetkær's variant of d'Alembert's functional equation**
with respect to a semigroup automorphism `σ : S ≃* S` if
`f (x * y) + f (σ y * x) = 2 * f x * f y` for all `x, y : S`. -/
@[expose] def IsStetkaerDAlembert (σ : S ≃* S) (f : S → ℂ) : Prop :=
  Semigroup.IsTwistedDAlembert σ f

/-- Definitional equality for `Semigroup.IsStetkaerDAlembert`. -/
theorem isStetkaerDAlembert_def (σ : S ≃* S) (f : S → ℂ) :
    IsStetkaerDAlembert σ f = ∀ x y : S, f (x * y) + f (σ y * x) = 2 * f x * f y := rfl

theorem isStetkaerDAlembert_iff (σ : S ≃* S) (f : S → ℂ) :
    IsStetkaerDAlembert σ f ↔ ∀ x y : S, f (x * y) + f (σ y * x) = 2 * f x * f y := Iff.rfl

/-- The identically zero function solves Stetkær's d'Alembert equation. -/
theorem isStetkaerDAlembert_const_zero (σ : S ≃* S) : IsStetkaerDAlembert σ 0 := fun _ _ ↦ by simp

/-- Every central, `σ`-even solution of Stetkær's d'Alembert equation for an involutive
automorphism `σ : S ≃* S` is abelian on `S`. -/
theorem IsStetkaerDAlembert.isAbelian {σ : S ≃* S} (hσ : Function.Involutive σ) {f : S → ℂ}
    (hf : IsStetkaerDAlembert σ f) (hcent : IsCentral f) (heven : ∀ x, f (σ x) = f x) :
    IsAbelian f := by
  have hc := (isCentral_iff f).mp hcent
  refine ⟨hcent, fun x y z ↦ ?_⟩
  let Δ : S → S → S → ℂ := fun a b c ↦ f (a * b * c) - f (a * c * b)
  have hright : ∀ u v, f (u * v) + f (u * σ v) = 2 * f u * f v := fun u v ↦ by
    rw [hc u (σ v)]; exact hf u v
  have hswap23 : ∀ a b c, Δ a c b = -Δ a b c := fun a b c ↦ by simp only [Δ]; ring
  have hcycle : ∀ a b c, Δ b c a = Δ a b c := fun a b c ↦ by
    simp only [Δ, show f (b * c * a) = f (a * b * c) by rw [hc (b * c) a, mul_assoc],
      show f (b * a * c) = f (a * c * b) by rw [mul_assoc b a c, hc b (a * c)]]
  have hswap12 : ∀ a b c, Δ b a c = -Δ a b c := fun a b c ↦ by rw [← hcycle a b c, hswap23]
  have hsig_all : ∀ a b c, Δ (σ a) (σ b) (σ c) = Δ a b c := fun a b c ↦ by
    simp only [Δ, ← map_mul σ, heven]
  have hsig23 : ∀ a b c, Δ a (σ b) (σ c) = -Δ a b c := fun a b c ↦ by
    have hbc := hright a (b * c); have hcb := hright a (c * b)
    simp only [map_mul, ← mul_assoc] at hbc hcb
    simp only [Δ]; linear_combination hbc - hcb + 2 * f a * hc b c
  have hsig1 : ∀ a b c, Δ (σ a) b c = -Δ a b c := fun a b c ↦ by
    rw [← hsig_all (σ a) b c, hσ a, hsig23]
  have hway1 : Δ x (σ y) z = -Δ x y z := by
    rw [show Δ x (σ y) z = -Δ (σ y) x z by linear_combination hswap12 x (σ y) z,
      hsig1 y x z, neg_neg, hswap12 x y z]
  have hway2 : Δ x (σ y) z = Δ x y z := by
    calc Δ x (σ y) z = Δ z x (σ y) := ((hcycle (σ y) z x).trans (hcycle x (σ y) z)).symm
      _ = Δ (σ z) (σ x) y := by rw [← hsig_all z x (σ y), hσ y]
      _ = -Δ (σ x) y z := by rw [hsig1 z (σ x) y, ← hcycle z (σ x) y]
      _ = Δ x y z := by rw [hsig1 x y z, neg_neg]
  rw [hway1] at hway2; exact sub_eq_zero.mp (by linear_combination -hway2 / 2)

/-- Every average `(χ x + χ (σ x)) / 2` of a multiplicative character `χ : S →ₙ* ℂ` and its
composition with an involutive automorphism `σ : S ≃* S` satisfies Stetkær's d'Alembert
equation. -/
theorem isStetkaerDAlembert_half_add_comp {σ : S ≃* S} (hσ : Function.Involutive σ)
    (χ : S →ₙ* ℂ) : IsStetkaerDAlembert σ (fun x ↦ (χ x + χ (σ x)) / 2) := fun x y ↦ by
  simp only [map_mul, hσ y]; ring

private lemma stetkaerDAlembert_three_mul {σ : S ≃* S} (hσ : Function.Involutive σ) {f : S → ℂ}
    (hf : IsStetkaerDAlembert σ f) (hab : IsAbelian f) (heven : ∀ x, f (σ x) = f x)
    (x z w : S) : 2 * f (x * z * w) =
      2 * f w * f (x * z) + 2 * f z * f (w * x) + 2 * f x * f (z * w) -
        4 * f x * f z * f w := by
  have hright : ∀ u v, f (u * v) + f (u * σ v) = 2 * f u * f v := fun u v ↦ by
    rw [hab.apply_mul_comm u (σ v)]; exact hf u v
  have h1 : 2 * f w * f (x * z) = f (x * z * w) + f (x * z * σ w) := by
    have eq1 := hright w (x * z)
    rw [hab.apply_mul_comm w (x * z), show f (w * σ (x * z)) = f (x * z * σ w) by
      rw [← heven (w * σ (x * z)), map_mul, hσ (x * z), hab.apply_mul_comm (σ w) (x * z)]] at eq1
    exact eq1.symm
  have h2 : 2 * f z * f (w * x) = f (x * z * w) + f (x * σ z * w) := by
    have eq2 := hright z (w * x)
    rw [show f (z * (w * x)) = f (x * z * w) by
        rw [← mul_assoc, hab.apply_mul_left_comm w z x, hab.apply_mul_comm (w * z) x,
          ← mul_assoc, hab.apply_mul_right_comm x w z],
      show f (z * σ (w * x)) = f (x * σ z * w) by
        rw [← heven (z * σ (w * x)), map_mul, hσ (w * x), ← mul_assoc,
          hab.apply_mul_left_comm w (σ z) x, hab.apply_mul_comm (w * σ z) x,
          ← mul_assoc, hab.apply_mul_right_comm x w (σ z)]] at eq2
    exact eq2.symm
  have h3 : 2 * f x * f (z * w) = f (x * z * w) + f (x * σ z * σ w) := by
    have eq3 := hright x (z * w); simp only [map_mul, ← mul_assoc] at eq3; exact eq3.symm
  have h4 : f (x * z * w) + f (x * z * σ w) + (f (x * σ z * w) + f (x * σ z * σ w)) =
      4 * f x * f z * f w := by
    rw [hright (x * z) w, hright (x * σ z) w]; linear_combination 2 * f w * hright x z
  linear_combination -h1 - h2 - h3 - h4

/-- **Stetkær's characterization** of nonzero, central, `σ`-even solutions of
`f (x * y) + f (σ y * x) = 2 * f x * f y` on an arbitrary semigroup `S` for an involutive
automorphism `σ : S ≃* S`: they are precisely the averages `(χ + χ ∘ σ) / 2` of nonzero
multiplicative characters `χ : S →ₙ* ℂ`. -/
theorem isStetkaerDAlembert_iff_exists_mulHom {σ : S ≃* S} (hσ : Function.Involutive σ)
    {f : S → ℂ} (hf : f ≠ 0) (hcent : IsCentral f) (heven : ∀ x, f (σ x) = f x) :
    IsStetkaerDAlembert σ f ↔
      ∃ χ : S →ₙ* ℂ, (χ : S → ℂ) ≠ 0 ∧ ∀ x, f x = (χ x + χ (σ x)) / 2 := by
  refine ⟨fun hsd ↦ ?_, fun ⟨χ, _, hfeq⟩ x y ↦ by
    rw [hfeq (x * y), hfeq (σ y * x), hfeq x, hfeq y]
    exact isStetkaerDAlembert_half_add_comp hσ χ x y⟩
  have hc := (isCentral_iff f).mp hcent; have hab : IsAbelian f := hsd.isAbelian hσ hcent heven
  have hright : ∀ u v, f (u * v) + f (u * σ v) = 2 * f u * f v := fun u v ↦ by
    rw [hc u (σ v)]; exact hsd u v
  let δ : S → S → ℂ := fun y x ↦ f (x * y) - f x * f y
  have hδ_symm : ∀ x y, δ x y = δ y x := fun x y ↦ by simp only [δ, hc y x, mul_comm]
  have hδ_sig : ∀ u v, f (u * σ v) = f u * f v - δ v u := fun u v ↦ by
    have hv := hright u v; simp only [δ]; linear_combination hv
  have hδ_prod : ∀ x y z, δ y x * δ y z = δ y y * δ z x := fun x y z ↦ by
    have hLHS : 2 * f (x * y) * f (z * y) + 2 * f (x * σ y) * f (z * σ y) =
        4 * f x * f z * f y ^ 2 + 4 * δ y x * δ y z := by
      rw [show f (x * y) = f x * f y + δ y x by simp only [δ]; ring,
        show f (z * y) = f z * f y + δ y z by simp only [δ]; ring,
        hδ_sig x y, hδ_sig z y]; ring
    have hRHS1 : 2 * f (x * y) * f (z * y) + 2 * f (x * σ y) * f (z * σ y) =
        2 * f (x * z) * f (y * y) + 2 * f (x * σ z) * f (y * σ y) := by
      have e1 := hright (x * y) (z * y); have e2 := hright (x * σ y) (z * σ y)
      have e3 := hright (x * z) (y * y); have e4 := hright (x * σ z) (y * σ y)
      rw [map_mul σ z y, hab.apply_mul_four x y z y, hab.apply_mul_four x y (σ z) (σ y)] at e1
      rw [map_mul σ z (σ y), hσ y, hab.apply_mul_four x (σ y) z (σ y),
        hab.apply_mul_four x (σ y) (σ z) y] at e2
      rw [map_mul σ y y] at e3; rw [map_mul σ y (σ y), hσ y] at e4
      linear_combination -e1 - e2 + e3 + e4
    have hRHS2 : 2 * f (x * z) * f (y * y) + 2 * f (x * σ z) * f (y * σ y) =
        4 * f x * f z * f y ^ 2 + 4 * δ z x * δ y y := by
      rw [show f (x * z) = f x * f z + δ z x by simp only [δ]; ring,
        show f (y * y) = f y * f y + δ y y by simp only [δ]; ring,
        hδ_sig x z, hδ_sig y y]; ring
    linear_combination (hLHS.symm.trans (hRHS1.trans hRHS2)) / 4
  by_cases hdiag : ∀ y, δ y y = 0
  · exact ⟨⟨f, fun x y ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      rw [sq, hδ_prod x y x, hdiag y, hdiag x, mul_zero]))⟩, hf,
      fun x ↦ by simp only [MulHom.coe_mk, heven x]; ring⟩
  push Not at hdiag; obtain ⟨y₀, hy₀⟩ := hdiag
  obtain ⟨c, hc2⟩ := IsAlgClosed.exists_pow_nat_eq (δ y₀ y₀) (n := 2) Nat.zero_lt_two
  have hc0 : c ≠ 0 := fun hc ↦ hy₀ (by rw [← hc2, hc, sq, mul_zero])
  let ψ : S → ℂ := fun x ↦ δ y₀ x / c
  have hψy₀ : ψ y₀ = c := by simp only [ψ, ← hc2]; field_simp [hc0]
  have hf_mul : ∀ x z, f (x * z) = f x * f z + ψ x * ψ z := fun x z ↦ by
    have hp : ψ x * ψ z = δ z x := by
      simp only [ψ]; rw [show δ y₀ x / c * (δ y₀ z / c) = (δ y₀ x * δ y₀ z) / c ^ 2 by ring,
        hδ_prod x y₀ z, hc2, mul_div_cancel_left₀ _ hy₀]
    rw [hp]; simp only [δ]; ring
  have hψ_odd : ∀ x, ψ (σ x) = -ψ x := fun x ↦ by
    have hsig_δ : δ y₀ (σ x) = -δ y₀ x := by
      rw [hδ_symm y₀ (σ x), hδ_symm y₀ x]
      have hx := hright y₀ x; simp only [δ, heven x]; linear_combination hx
    simp only [ψ, hsig_δ, neg_div]
  have hψ_sine : ∀ x z, ψ (x * z) = f x * ψ z + f z * ψ x := fun x z ↦ by
    have h3 := stetkaerDAlembert_three_mul hσ hsd hab heven x z y₀
    rw [hf_mul (x * z) y₀, hf_mul x z, hf_mul y₀ x, hf_mul z y₀] at h3
    exact mul_right_cancel₀ (hψy₀ ▸ hc0) (by linear_combination h3 / 2)
  let χ : S →ₙ* ℂ := ⟨fun x ↦ f x + ψ x, fun x z ↦ by rw [hf_mul x z, hψ_sine x z]; ring⟩
  refine ⟨χ, fun hχ0 ↦ hf (funext fun x ↦ ?_), fun x ↦ ?_⟩
  · have hx := congrFun hχ0 x; have hσx := congrFun hχ0 (σ x)
    simp only [χ, MulHom.coe_mk, Pi.zero_apply, heven x, hψ_odd x] at hx hσx ⊢
    linear_combination (hx + hσx) / 2
  · simp only [χ, MulHom.coe_mk, heven x, hψ_odd x]; ring

section Continuity

variable [TopologicalSpace S] [ContinuousMul S]

/-- Automatic continuity of the multiplicative character `χ` and `χ ∘ σ` when `f = (χ + χ ∘ σ) / 2`
is continuous on a topological semigroup `S`. -/
theorem continuous_mulHom_of_eq_half_add {σ : S ≃* S} {χ : S →ₙ* ℂ} {f : S → ℂ}
    (hχ : (χ : S → ℂ) ≠ 0) (hf : Continuous f) (heq : ∀ x, f x = (χ x + χ (σ x)) / 2) :
    Continuous (χ : S → ℂ) ∧ Continuous (fun x ↦ χ (σ x)) := by
  let χ' : S →ₙ* ℂ := χ.comp σ.toMulHom
  have hχ' : (χ' : S → ℂ) ≠ 0 := fun h0 ↦ hχ (funext fun x ↦ by
    simpa [χ', MulHom.coe_comp, MulEquiv.coe_toMulHom] using congrFun h0 (σ.symm x))
  by_cases hsame : χ = χ'
  · have hcontχ : Continuous (χ : S → ℂ) := (funext fun x ↦ by
      have h1 : χ x = χ (σ x) := DFunLike.congr_fun hsame x; rw [heq x, ← h1]; ring :
      (χ : S → ℂ) = f) ▸ hf
    rw [show (fun x ↦ χ (σ x)) = (χ : S → ℂ) from
      funext fun x ↦ (DFunLike.congr_fun hsame x).symm]
    exact ⟨hcontχ, hcontχ⟩
  · exact MulHom.continuous_of_continuous_pair_sum hχ hχ' hsame (a := 1) (b := 1)
      one_ne_zero one_ne_zero ((continuous_const (y := (2 : ℂ))).mul hf) fun x ↦ by
        simp only [Pi.mul_apply, χ', MulHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMulHom,
          one_mul]
        rw [heq x]; ring

/-- Topological refinement of `Semigroup.isStetkaerDAlembert_iff_exists_mulHom`: if `f` is also
continuous on a topological semigroup `S`, then both `χ` and `χ ∘ σ` are continuous. -/
theorem isStetkaerDAlembert_continuous_exists_mulHom {σ : S ≃* S} (hσ : Function.Involutive σ)
    {f : S → ℂ} (hf : f ≠ 0) (hcent : IsCentral f) (heven : ∀ x, f (σ x) = f x)
    (hsd : IsStetkaerDAlembert σ f) (hcont : Continuous f) :
    ∃ χ : S →ₙ* ℂ, (χ : S → ℂ) ≠ 0 ∧ (∀ x, f x = (χ x + χ (σ x)) / 2) ∧
      Continuous (χ : S → ℂ) ∧ Continuous (fun x ↦ χ (σ x)) := by
  obtain ⟨χ, hχ, heq⟩ := (isStetkaerDAlembert_iff_exists_mulHom hσ hf hcent heven).mp hsd
  exact ⟨χ, hχ, heq, continuous_mulHom_of_eq_half_add hχ hcont heq⟩

end Continuity

end StetkaerDAlembert

section CosineSineDiff

variable {S : Type*} [Semigroup S]

/-- A pair `(f, g)` of complex-valued functions on a semigroup `S` satisfies the **cosine–sine
difference functional equation** if `f (x * y) = f x * g y + f y * g x - g x * g y` for all
`x, y : S`. -/
@[expose] def IsCosineSineDiff (f g : S → ℂ) : Prop :=
  ∀ x y : S, f (x * y) = f x * g y + f y * g x - g x * g y

/-- Definitional equality for `Semigroup.IsCosineSineDiff`. -/
theorem isCosineSineDiff_def (f g : S → ℂ) :
    IsCosineSineDiff f g = ∀ x y : S, f (x * y) = f x * g y + f y * g x - g x * g y := rfl

theorem isCosineSineDiff_iff (f g : S → ℂ) :
    IsCosineSineDiff f g ↔ ∀ x y : S, f (x * y) = f x * g y + f y * g x - g x * g y := Iff.rfl

/-- If `(f, g)` satisfies the cosine–sine difference equation and `f` vanishes on `sqSet Set.univ`,
then either `g = 0` or `g = 2 • f`. -/
theorem IsCosineSineDiff.eq_zero_or_two_smul_of_sqSet {f g : S → ℂ}
    (h : IsCosineSineDiff f g) (hsq : ∀ z ∈ sqSet (Set.univ : Set S), f z = 0) :
    g = 0 ∨ ∀ x, g x = 2 * f x := by
  by_cases hf0 : f = 0
  · exact Or.inl (funext fun x ↦ by
      have hx := h x x; rw [hf0] at hx
      simp only [Pi.zero_apply, zero_mul, add_zero, zero_sub] at hx
      exact sq_eq_zero_iff.mp (by linear_combination hx))
  · have hprod : ∀ x y, (g x - f x) * (g y - f y) = f x * f y := fun x y ↦ by
      have hxy := h x y; rw [hsq _ (mul_mem_sqSet trivial trivial)] at hxy
      linear_combination hxy
    obtain ⟨y₀, hy₀⟩ : ∃ y₀ : S, f y₀ ≠ 0 := by by_contra! hcon; exact hf0 (funext hcon)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa [sq] using hprod y₀ y₀) with hpos | hneg
    · exact Or.inr fun x ↦ by
        have hxy := hprod x y₀; rw [hpos] at hxy; linear_combination mul_right_cancel₀ hy₀ hxy
    · exact Or.inl (funext fun x ↦ by
        have hxy := hprod x y₀; rw [hneg] at hxy
        have hcancel : -(g x - f x) = f x := mul_right_cancel₀ hy₀ (by linear_combination hxy)
        simp only [Pi.zero_apply]; linear_combination -hcancel)

/-- Every solution `ϕ : S → ℂ` of the character-sine equation `ϕ (x * y) = ϕ x * χ y + ϕ y * χ x`
is an ideal-layer extension `χ.idealLayerExt A ρ` satisfying additivity on
`χ.nonNullSubsemigroup`, the prime-layer multiplier law `(I)`, and non-prime annihilation
`(II)`. -/
theorem exists_idealLayerExt_of_mul_add_eq {χ : S →ₙ* ℂ} {ϕ : S → ℂ}
    (hϕ : ∀ x y : S, ϕ (x * y) = ϕ x * χ y + ϕ y * χ x) :
    ∃ (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
      IsAdditive A ∧ χ.IsPrimeLayerMultiplier ρ ∧ χ.IsNonPrimeAnnihilated ρ ∧
        ϕ = χ.idealLayerExt A ρ :=
  MulHom.exists_idealLayerExt_of_mul_eq_add_mul hϕ

private lemma isCosineSineDiff_assoc_const {f g : S → ℂ} (h : IsCosineSineDiff f g)
    (hfg : f ≠ g) :
    ∃ lam : ℂ, ∀ x y : S, g (x * y) = g x * g y + lam * (f x - g x) * (f y - g y) := by
  let u : S → ℂ := fun x ↦ f x - g x
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : S, u z₀ ≠ 0 := by
    by_contra! hcon; exact hfg (funext fun x ↦ sub_eq_zero.mp (hcon x))
  have hassoc : ∀ x y z : S,
      u x * (g (y * z) - g y * g z) = u z * (g (x * y) - g x * g y) := fun x y z ↦ by
    have h1 := h (x * y) z; have h2 := h x (y * z)
    rw [mul_assoc, h x y] at h1; rw [h y z] at h2; simp only [u]; linear_combination h1 - h2
  let k : S → ℂ := fun y ↦ (g (y * z₀) - g y * g z₀) / u z₀
  have hgk : ∀ x y : S, g (x * y) - g x * g y = u x * k y := fun x y ↦ by
    have hxz := hassoc x y z₀; simp only [k]; field_simp [hz₀]; linear_combination -hxz
  have hsymm : ∀ y : S, u z₀ * k y = u y * k z₀ := fun y ↦ by
    have h1 := hassoc z₀ z₀ y; rw [hgk z₀ y, hgk z₀ z₀] at h1
    exact mul_left_cancel₀ hz₀ (by linear_combination h1)
  refine ⟨k z₀ / u z₀, fun x y ↦ ?_⟩
  have hky : k y = k z₀ / u z₀ * u y := by rw [← mul_div_cancel_left₀ (k y) hz₀, hsymm y]; ring
  have hxy := hgk x y; rw [hky] at hxy; simp only [u] at hxy ⊢; linear_combination hxy

private lemma isCosineSineDiff_beta_branch {f g : S → ℂ} {lam : ℂ} (hlam0 : lam ≠ 0)
    (hu_ne : (fun x ↦ f x - g x) ≠ 0) (ψ : S →ₙ* ℂ) (a b : ℂ) (hb0 : b ≠ 0)
    (hab_sum : a + b = -lam) (hab_prod : a * b = -lam) (hab_diff : a - b ≠ 0)
    (hψ : ∀ x, ψ x = g x + a * (f x - g x)) (h0 : ∀ x, g x + b * (f x - g x) = 0) :
    (ψ : S → ℂ) ≠ 0 ∧ ∃ β : ℂ, β ≠ 0 ∧ β ≠ 1 / 2 ∧
      (∀ x, f x = β ^ 2 / (2 * β - 1) * ψ x) ∧ (∀ x, g x = β * ψ x) := by
  have hψ0 : (ψ : S → ℂ) ≠ 0 := fun hψz ↦ hu_ne (funext fun x ↦ by
    have h1 := congrFun hψz x; simp only [Pi.zero_apply, hψ x] at h1 ⊢
    exact mul_left_cancel₀ hab_diff (by linear_combination h1 - h0 x))
  let β : ℂ := -b / (a - b)
  have hβ_half : β ≠ 1 / 2 := fun hhalf ↦ hlam0 (by
    have := congrArg (· * (a - b)) hhalf; simp only [β, div_mul_cancel₀ _ hab_diff] at this
    have hmul : -b = (a - b) / 2 := by rw [this]; ring
    linear_combination hab_sum + 2 * hmul)
  have h2β : 2 * β - 1 = lam / (a - b) := by
    simp only [β]; field_simp [hab_diff]; linear_combination -hab_sum
  refine ⟨hψ0, β, div_ne_zero (neg_ne_zero.mpr hb0) hab_diff, hβ_half, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hb_sq : b ^ 2 = lam * (1 - b) := by linear_combination b * hab_sum - hab_prod
    have hx1 : ψ x = (a - b) * (f x - g x) := by linear_combination hψ x + h0 x
    have hfx : f x = (1 - b) * (f x - g x) := by linear_combination h0 x
    rw [hfx, hx1, h2β]; simp only [β]; field_simp [hab_diff, hlam0]
    linear_combination -(f x - g x) * hb_sq
  · have hx1 : ψ x = (a - b) * (f x - g x) := by linear_combination hψ x + h0 x
    have hx2 : g x = -b * (f x - g x) := by linear_combination h0 x
    rw [hx2, hx1]; simp only [β]; field_simp [hab_diff]

private lemma isCosineSineDiff_of_sqSet_ne_zero {f g : S → ℂ} (h : IsCosineSineDiff f g)
    (hsq_ne : ∃ z ∈ sqSet (Set.univ : Set S), f z ≠ 0) :
    (∃ (χ : S →ₙ* ℂ) (β : ℂ), (χ : S → ℂ) ≠ 0 ∧ β ≠ 0 ∧ β ≠ 1 / 2 ∧
      (∀ x, f x = β ^ 2 / (2 * β - 1) * χ x) ∧ (∀ x, g x = β * χ x)) ∨
    (∃ (χ₁ χ₂ : S →ₙ* ℂ) (c₁ : ℂ),
      (χ₁ : S → ℂ) ≠ 0 ∧ (χ₂ : S → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧ c₁ ≠ 0 ∧ c₁ ≠ -1 ∧ c₁ ≠ 1 ∧
      (∀ x, f x = (χ₁ x + χ₂ x) / 2 + (c₁ ^ 2 + 1) / (2 * c₁) * ((χ₁ x - χ₂ x) / 2)) ∧
      (∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2))) ∨
    (∃ (χ : S →ₙ* ℂ) (ϕ : S → ℂ), (χ : S → ℂ) ≠ 0 ∧ ϕ ≠ 0 ∧
      (∀ x y, ϕ (x * y) = ϕ x * χ y + ϕ y * χ x) ∧
      (∀ x, f x = (1 / 2 : ℂ) * ϕ x + χ x) ∧ (∀ x, g x = ϕ x + χ x)) ∨
    (∃ (χ : S →ₙ* ℂ) (ϕ : S → ℂ), (χ : S → ℂ) ≠ 0 ∧ ϕ ≠ 0 ∧
      (∀ x y, ϕ (x * y) = ϕ x * χ y + ϕ y * χ x) ∧
      (∀ x, f x = ϕ x + χ x) ∧ (∀ x, g x = χ x)) := by
  have hf_ne : f ≠ 0 := by
    obtain ⟨_, ⟨x, _, y, _, rfl⟩, hxy⟩ := hsq_ne; exact fun hf0 ↦ hxy (by rw [hf0]; rfl)
  by_cases hfg : f = g
  · exact Or.inl ⟨⟨f, fun x y ↦ by rw [h x y, ← hfg]; ring⟩, 1, hf_ne, one_ne_zero,
      by norm_num, fun x ↦ by simp only [MulHom.coe_mk]; norm_num, fun x ↦ by simp [← hfg]⟩
  obtain ⟨lam, hlam⟩ := isCosineSineDiff_assoc_const h hfg
  let u : S → ℂ := fun x ↦ f x - g x
  have hu_ne : u ≠ 0 := fun hu0 ↦ hfg (funext fun x ↦ sub_eq_zero.mp (congrFun hu0 x))
  have hu_mul : ∀ x y : S, u (x * y) = u x * g y + u y * g x - lam * u x * u y := fun x y ↦ by
    have h1 := h x y; have h2 := hlam x y; simp only [u] at h2 ⊢; linear_combination h1 - h2
  have hmul_quad : ∀ c : ℂ, c ^ 2 + lam * c - lam = 0 →
      ∀ x y : S, g (x * y) + c * u (x * y) = (g x + c * u x) * (g y + c * u y) :=
    fun c hc x y ↦ by rw [hlam x y, hu_mul x y]; linear_combination -(u x * u y) * hc
  by_cases hlam0 : lam = 0
  · refine Or.inr (Or.inr (Or.inr ⟨⟨g, fun x y ↦ by simpa [hlam0] using hlam x y⟩, u, ?_, hu_ne,
      fun x y ↦ by simpa [hlam0] using hu_mul x y, fun x ↦ by simp [u], fun _ ↦ rfl⟩))
    intro hg0; obtain ⟨_, ⟨x, _, y, _, rfl⟩, hxy⟩ := hsq_ne
    have hfx := h x y; simp only [MulHom.coe_mk] at hg0; rw [hg0] at hfx
    simp only [Pi.zero_apply, mul_zero, add_zero, sub_zero] at hfx; exact hxy hfx
  · by_cases hlam4 : lam = -4
    · let χ : S →ₙ* ℂ := ⟨fun x ↦ 2 * f x - g x, fun x y ↦ by
        have hsub : ∀ t, g t + 2 * u t = 2 * f t - g t := fun t ↦ by simp only [u]; ring
        simpa only [hsub] using hmul_quad 2 (by rw [hlam4]; norm_num) x y⟩
      have hχ0 : (χ : S → ℂ) ≠ 0 := fun h2f ↦ by
        obtain ⟨_, ⟨x, _, y, _, rfl⟩, hxy⟩ := hsq_ne
        have h2 : ∀ t, g t = 2 * f t := fun t ↦ by
          have := congrFun h2f t; simp only [χ, MulHom.coe_mk, Pi.zero_apply] at this
          linear_combination -this
        have hfx := h x y; rw [h2 x, h2 y] at hfx; exact hxy (by linear_combination hfx)
      let ϕ : S → ℂ := fun x ↦ 2 * (g x - f x)
      have hϕ0 : ϕ ≠ 0 := fun h0 ↦ hu_ne (funext fun x ↦ by
        have := congrFun h0 x; simp only [ϕ, Pi.zero_apply] at this
        simp only [u, Pi.zero_apply]; linear_combination -this / 2)
      refine Or.inr (Or.inr (Or.inl ⟨χ, ϕ, hχ0, hϕ0, fun x y ↦ ?_,
        fun x ↦ by simp only [ϕ, χ, MulHom.coe_mk]; ring,
        fun x ↦ by simp only [ϕ, χ, MulHom.coe_mk]; ring⟩))
      have h1 := hu_mul x y; rw [hlam4] at h1
      simp only [ϕ, χ, MulHom.coe_mk, u] at h1 ⊢; linear_combination -2 * h1
    · obtain ⟨d, hd2⟩ :=
        IsAlgClosed.exists_pow_nat_eq (lam ^ 2 + 4 * lam) (n := 2) Nat.zero_lt_two
      have hd0 : d ≠ 0 := fun hd ↦ (mul_eq_zero.mp (by
        linear_combination -hd2 + hd * d : lam * (lam + 4) = 0)).elim hlam0
        fun h4 ↦ hlam4 (by linear_combination h4)
      set r₁ : ℂ := (-lam + d) / 2; set r₂ : ℂ := (-lam - d) / 2
      have hr_sum : r₁ + r₂ = -lam := by simp only [r₁, r₂]; ring
      have hr_prod : r₁ * r₂ = -lam := by simp only [r₁, r₂]; linear_combination -hd2 / 4
      have hr_diff : r₁ - r₂ = d := by simp only [r₁, r₂]; ring
      have hr_diff_ne : r₁ - r₂ ≠ 0 := hr_diff.symm ▸ hd0
      have hr1_ne : r₁ ≠ 0 := fun h1 ↦ by
        rw [h1, zero_mul] at hr_prod; exact hlam0 (neg_eq_zero.mp hr_prod.symm)
      have hr2_ne : r₂ ≠ 0 := fun h2 ↦ by
        rw [h2, mul_zero] at hr_prod; exact hlam0 (neg_eq_zero.mp hr_prod.symm)
      let χ₁ : S →ₙ* ℂ := ⟨fun x ↦ g x + r₁ * u x,
        hmul_quad r₁ (by linear_combination r₁ * hr_sum - hr_prod)⟩
      let χ₂ : S →ₙ* ℂ := ⟨fun x ↦ g x + r₂ * u x,
        hmul_quad r₂ (by linear_combination r₂ * hr_sum - hr_prod)⟩
      by_cases hχ₂0 : (χ₂ : S → ℂ) = 0
      · obtain ⟨hψ0, β, hβ0, hβh, hf_eq, hg_eq⟩ := isCosineSineDiff_beta_branch hlam0 hu_ne
          χ₁ r₁ r₂ hr2_ne hr_sum hr_prod hr_diff_ne (fun _ ↦ rfl) (fun x ↦ congrFun hχ₂0 x)
        exact Or.inl ⟨χ₁, β, hψ0, hβ0, hβh, hf_eq, hg_eq⟩
      by_cases hχ₁0 : (χ₁ : S → ℂ) = 0
      · obtain ⟨hψ0, β, hβ0, hβh, hf_eq, hg_eq⟩ := isCosineSineDiff_beta_branch hlam0 hu_ne
          χ₂ r₂ r₁ hr1_ne (add_comm r₁ r₂ ▸ hr_sum) (mul_comm r₁ r₂ ▸ hr_prod)
          (fun h ↦ hr_diff_ne (by linear_combination -h)) (fun _ ↦ rfl) (fun x ↦ congrFun hχ₁0 x)
        exact Or.inl ⟨χ₂, β, hψ0, hβ0, hβh, hf_eq, hg_eq⟩
      have hχ_ne : χ₁ ≠ χ₂ := fun heq ↦ hu_ne (funext fun x ↦ by
        have hx := DFunLike.congr_fun heq x
        simp only [χ₁, χ₂, MulHom.coe_mk, Pi.zero_apply] at hx ⊢
        exact mul_left_cancel₀ hr_diff_ne (by linear_combination hx))
      let c₁ : ℂ := lam / d
      have hc₁_m1 : c₁ ≠ -1 := fun hm1 ↦ hr2_ne (by
        have hmul : lam = -d := by simpa [c₁, div_eq_iff hd0] using hm1
        simp only [r₂]; linear_combination -hmul / 2)
      have hc₁_1 : c₁ ≠ 1 := fun h1 ↦ hr1_ne (by
        have hmul : lam = d := by simpa [c₁, div_eq_iff hd0] using h1
        simp only [r₁]; linear_combination -hmul / 2)
      have hc1_id : (c₁ ^ 2 + 1) / (2 * c₁) = c₁ + 2 / d := by
        simp only [c₁]; field_simp [hd0, hlam0]; linear_combination hd2
      refine Or.inr (Or.inl ⟨χ₁, χ₂, c₁, hχ₁0, hχ₂0, hχ_ne, div_ne_zero hlam0 hd0,
        hc₁_m1, hc₁_1, fun x ↦ ?_, fun x ↦ ?_⟩)
      · rw [hc1_id]; simp only [c₁, χ₁, χ₂, MulHom.coe_mk, r₁, r₂, u]; field_simp [hd0]; ring
      · simp only [c₁, χ₁, χ₂, MulHom.coe_mk, r₁, r₂, u]; field_simp [hd0]; ring

/-- Seven-family classification of solutions `(f, g)` of the cosine–sine difference functional
equation `f (x * y) = f x * g y + f y * g x - g x * g y` in terms of character-sine maps `ϕ`
(Stetkær 2022 / Ebanks 2022). -/
theorem isCosineSineDiff_iff_phi_cases {f g : S → ℂ} :
    IsCosineSineDiff f g ↔
      (f = 0 ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧ ∀ x, g x = 2 * f x) ∨
      (∃ (χ : S →ₙ* ℂ) (β : ℂ), (χ : S → ℂ) ≠ 0 ∧ β ≠ 0 ∧ β ≠ 1 / 2 ∧
        (∀ x, f x = β ^ 2 / (2 * β - 1) * χ x) ∧ (∀ x, g x = β * χ x)) ∨
      (∃ (χ₁ χ₂ : S →ₙ* ℂ) (c₁ : ℂ),
        (χ₁ : S → ℂ) ≠ 0 ∧ (χ₂ : S → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧ c₁ ≠ 0 ∧ c₁ ≠ -1 ∧ c₁ ≠ 1 ∧
        (∀ x, f x = (χ₁ x + χ₂ x) / 2 + (c₁ ^ 2 + 1) / (2 * c₁) * ((χ₁ x - χ₂ x) / 2)) ∧
        (∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2))) ∨
      (∃ (χ : S →ₙ* ℂ) (ϕ : S → ℂ), (χ : S → ℂ) ≠ 0 ∧ ϕ ≠ 0 ∧
        (∀ x y, ϕ (x * y) = ϕ x * χ y + ϕ y * χ x) ∧
        (∀ x, f x = (1 / 2 : ℂ) * ϕ x + χ x) ∧ (∀ x, g x = ϕ x + χ x)) ∨
      (∃ (χ : S →ₙ* ℂ) (ϕ : S → ℂ), (χ : S → ℂ) ≠ 0 ∧ ϕ ≠ 0 ∧
        (∀ x y, ϕ (x * y) = ϕ x * χ y + ϕ y * χ x) ∧
        (∀ x, f x = ϕ x + χ x) ∧ (∀ x, g x = χ x)) := by
  constructor
  · intro h
    by_cases hf0 : f = 0
    · refine Or.inl ⟨hf0, funext fun x ↦ ?_⟩
      have hx := h x x; rw [hf0] at hx
      simp only [Pi.zero_apply, zero_mul, add_zero, zero_sub] at hx
      exact sq_eq_zero_iff.mp (by linear_combination hx)
    · by_cases hsq : ∀ z ∈ sqSet (Set.univ : Set S), f z = 0
      · rcases h.eq_zero_or_two_smul_of_sqSet hsq with hg0 | hg2
        · exact Or.inr (Or.inl ⟨hf0, hsq, hg0⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hf0, hsq, hg2⟩))
      · push Not at hsq
        exact Or.inr (Or.inr (Or.inr (isCosineSineDiff_of_sqSet_ne_zero h hsq)))
  · rintro (⟨rfl, rfl⟩ | ⟨_, hsq, rfl⟩ | ⟨_, hsq, hg⟩ |
        ⟨χ, β, _, _, hβ_half, hf, hg⟩ |
        ⟨χ₁, χ₂, c₁, _, _, _, hc₁0, _, _, hf, hg⟩ |
        ⟨χ, ϕ, _, _, hϕ, hf, hg⟩ | ⟨χ, ϕ, _, _, hϕ, hf, hg⟩) x y
    · simp
    · simp [hsq _ (mul_mem_sqSet trivial trivial)]
    · rw [hsq _ (mul_mem_sqSet trivial trivial), hg x, hg y]; ring
    · have h2β : 2 * β - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hβ_half (by linear_combination h / 2))
      have hsc : 2 * (β ^ 2 / (2 * β - 1)) * β - β ^ 2 = β ^ 2 / (2 * β - 1) :=
        (eq_div_iff h2β).mpr (by
          rw [show (2 * (β ^ 2 / (2 * β - 1)) * β - β ^ 2) * (2 * β - 1) =
              2 * β * ((β ^ 2 / (2 * β - 1)) * (2 * β - 1)) - β ^ 2 * (2 * β - 1) by ring,
            div_mul_cancel₀ _ h2β]; ring)
      rw [hf (x * y), hf x, hf y, hg x, hg y, map_mul,
        show β ^ 2 / (2 * β - 1) * (χ x * χ y) =
            (2 * (β ^ 2 / (2 * β - 1)) * β - β ^ 2) * (χ x * χ y) by rw [hsc]]
      ring
    · rw [hf (x * y), hf x, hf y, hg x, hg y, map_mul, map_mul]; field_simp [hc₁0]; ring
    · rw [hf (x * y), hf x, hf y, hg x, hg y, hϕ x y, map_mul]; ring
    · rw [hf (x * y), hf x, hf y, hg x, hg y, hϕ x y, map_mul]; ring

private lemma exists_character_sine_iff_idealLayerExt (P : (S →ₙ* ℂ) → (S → ℂ) → Prop) :
    (∃ (χ : S →ₙ* ℂ) (ϕ : S → ℂ), (χ : S → ℂ) ≠ 0 ∧ ϕ ≠ 0 ∧
      (∀ x y, ϕ (x * y) = ϕ x * χ y + ϕ y * χ x) ∧ P χ ϕ) ↔
    (∃ (χ : S →ₙ* ℂ) (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
      (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ χ.IsPrimeLayerMultiplier ρ ∧
      χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧ P χ (χ.idealLayerExt A ρ)) := by
  refine ⟨fun ⟨χ, ϕ, hχ, hϕ0, hϕ, hP⟩ ↦ ?_, fun ⟨χ, A, ρ, hχ, hA, hρ, hII, hne, hP⟩ ↦
    ⟨χ, χ.idealLayerExt A ρ, hχ, (MulHom.idealLayerExt_ne_zero_iff χ A ρ).mpr hne,
      MulHom.idealLayerExt_mul_eq_iff.mpr ⟨hA, hρ, hII⟩, hP⟩⟩
  obtain ⟨A, ρ, hA, hρ, hII, rfl⟩ := exists_idealLayerExt_of_mul_add_eq hϕ
  exact ⟨χ, A, ρ, hχ, hA, hρ, hII, (MulHom.idealLayerExt_ne_zero_iff χ A ρ).mp hϕ0, hP⟩

/-- Seven-family ideal-layer classification of solutions `(f, g)` of the cosine–sine difference
functional equation `f (x * y) = f x * g y + f y * g x - g x * g y` on an arbitrary semigroup
`S`. -/
theorem isCosineSineDiff_iff_cases {f g : S → ℂ} :
    IsCosineSineDiff f g ↔
      (f = 0 ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧ ∀ x, g x = 2 * f x) ∨
      (∃ (χ : S →ₙ* ℂ) (β : ℂ), (χ : S → ℂ) ≠ 0 ∧ β ≠ 0 ∧ β ≠ 1 / 2 ∧
        (∀ x, f x = β ^ 2 / (2 * β - 1) * χ x) ∧ (∀ x, g x = β * χ x)) ∨
      (∃ (χ₁ χ₂ : S →ₙ* ℂ) (c₁ : ℂ),
        (χ₁ : S → ℂ) ≠ 0 ∧ (χ₂ : S → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧ c₁ ≠ 0 ∧ c₁ ≠ -1 ∧ c₁ ≠ 1 ∧
        (∀ x, f x = (χ₁ x + χ₂ x) / 2 + (c₁ ^ 2 + 1) / (2 * c₁) * ((χ₁ x - χ₂ x) / 2)) ∧
        (∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2))) ∨
      (∃ (χ : S →ₙ* ℂ) (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
        (∀ x, f x = (1 / 2 : ℂ) * χ.idealLayerExt A ρ x + χ x) ∧
        (∀ x, g x = χ.idealLayerExt A ρ x + χ x)) ∨
      (∃ (χ : S →ₙ* ℂ) (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
        (∀ x, f x = χ.idealLayerExt A ρ x + χ x) ∧
        (∀ x, g x = χ x)) := by
  rw [isCosineSineDiff_iff_phi_cases]
  refine or_congr_right (or_congr_right (or_congr_right (or_congr_right (or_congr_right ?_))))
  exact or_congr
    (exists_character_sine_iff_idealLayerExt
      (fun χ ϕ ↦ (∀ x, f x = (1 / 2 : ℂ) * ϕ x + χ x) ∧ (∀ x, g x = ϕ x + χ x)))
    (exists_character_sine_iff_idealLayerExt
      (fun χ ϕ ↦ (∀ x, f x = ϕ x + χ x) ∧ (∀ x, g x = χ x)))

private lemma not_isMul_linComb_mulHom {χ₁ χ₂ : S →ₙ* ℂ} (h₁ : (χ₁ : S → ℂ) ≠ 0)
    (h₂ : (χ₂ : S → ℂ) ≠ 0) (hne : χ₁ ≠ χ₂) {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) :
    ¬∀ x y : S, p * χ₁ (x * y) + q * χ₂ (x * y) =
      (p * χ₁ x + q * χ₂ x) * (p * χ₁ y + q * χ₂ y) := fun hmul ↦ by
  have hcoeff1 : ∀ y : S, p * (1 - p) * χ₁ y - p * q * χ₂ y = 0 := fun y ↦
    (MulHom.eq_zero_of_add_mul_eq_zero h₁ h₂ hne (b := q * (1 - q) * χ₂ y - p * q * χ₁ y)
      fun x ↦ by
        have h := hmul x y; simp only [map_mul] at h; linear_combination h).1
  have h0 := (MulHom.eq_zero_of_add_mul_eq_zero h₁ h₂ hne (a := p * (1 - p)) (b := -(p * q))
    fun y ↦ by linear_combination hcoeff1 y).2
  exact mul_ne_zero hp hq (neg_eq_zero.mp h0)

private lemma linearIndependent_character_sine {χ : S →ₙ* ℂ} {ϕ : S → ℂ}
    (hχ : (χ : S → ℂ) ≠ 0) (hϕ0 : ϕ ≠ 0) (hϕ : ∀ x y, ϕ (x * y) = ϕ x * χ y + ϕ y * χ x) :
    ∀ a b : ℂ, a • ϕ + b • (χ : S → ℂ) = 0 → a = 0 ∧ b = 0 := by
  intro a b hab
  by_cases ha : a = 0
  · refine ⟨ha, by_contra fun hb ↦ hχ (funext fun x ↦ (mul_eq_zero.mp (by
      rw [ha, zero_smul, zero_add] at hab; simpa using congrFun hab x)).resolve_left hb)⟩
  · have hϕeq : ∀ x, ϕ x = (-b / a) * χ x := fun x ↦ by
      have hx := congrFun hab x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
      field_simp [ha]; linear_combination hx
    have hba : -b / a ≠ 0 := fun h0 ↦ hϕ0 (funext fun x ↦ by
      simp only [Pi.zero_apply]; rw [hϕeq x, h0, zero_mul])
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, χ x₀ ≠ 0 := by by_contra! hcon; exact hχ (funext hcon)
    have heq := hϕ x₀ x₀; rw [hϕeq (x₀ * x₀), hϕeq x₀, map_mul] at heq
    exact False.elim (mul_ne_zero hba (mul_ne_zero hx₀ hx₀) (by linear_combination -heq))

private lemma exists_sqSet_ne_zero_of_character_sine {χ : S →ₙ* ℂ} {ϕ : S → ℂ}
    (hχ : (χ : S → ℂ) ≠ 0) (hϕ : ∀ x y, ϕ (x * y) = ϕ x * χ y + ϕ y * χ x)
    {c : ℂ} {f : S → ℂ} (hf : ∀ x, f x = c * ϕ x + χ x) :
    ∃ z ∈ sqSet (Set.univ : Set S), f z ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, χ x₀ ≠ 0 := by by_contra! hcon; exact hχ (funext hcon)
  by_contra! hsq
  have h2 := hsq (x₀ * x₀) (mul_mem_sqSet trivial trivial)
  have h3 := hsq (x₀ * x₀ * x₀) (mul_mem_sqSet trivial trivial)
  rw [hf (x₀ * x₀), hϕ x₀ x₀, map_mul] at h2
  rw [hf (x₀ * x₀ * x₀), hϕ (x₀ * x₀) x₀, hϕ x₀ x₀] at h3; simp only [map_mul] at h3
  rcases mul_eq_zero.mp (by linear_combination h3 - χ x₀ * h2 : c * ϕ x₀ * χ x₀ ^ 2 = 0) with
    h1 | hpow
  · exact hx₀ (sq_eq_zero_iff.mp (by linear_combination h2 - 2 * χ x₀ * h1))
  · exact hx₀ (sq_eq_zero_iff.mp hpow)

private lemma linIndep_of_character_sine_pair {f g ϕ : S → ℂ} {χ : S →ₙ* ℂ} {c₁ c₂ d₁ d₂ : ℂ}
    (hχ : (χ : S → ℂ) ≠ 0) (hϕ0 : ϕ ≠ 0) (hϕ : ∀ x y, ϕ (x * y) = ϕ x * χ y + ϕ y * χ x)
    (hf : ∀ x, f x = c₁ * ϕ x + c₂ * χ x) (hg : ∀ x, g x = d₁ * ϕ x + d₂ * χ x)
    (hdet : c₁ * d₂ - c₂ * d₁ ≠ 0) : ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0 := by
  intro a b hab
  have hlin := linearIndependent_character_sine hχ hϕ0 hϕ (a * c₁ + b * d₁) (a * c₂ + b * d₂)
    (funext fun x ↦ by
      have hx := congrFun hab x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hf x, hg x] at hx ⊢
      linear_combination hx)
  have ha : a = 0 := (mul_eq_zero.mp (by
    linear_combination d₂ * hlin.1 - d₁ * hlin.2 : a * (c₁ * d₂ - c₂ * d₁) = 0)).resolve_right hdet
  have hb : b = 0 := (mul_eq_zero.mp (by
    linear_combination c₁ * hlin.2 - c₂ * hlin.1 : b * (c₁ * d₂ - c₂ * d₁) = 0)).resolve_right hdet
  exact ⟨ha, hb⟩

/-- Pairwise separating invariants for the seven families of `isCosineSineDiff_iff_phi_cases`
(and hence also of `isCosineSineDiff_iff_cases`), showing that the seven families are mutually
disjoint. -/
theorem isCosineSineDiff_cases_disjoint {f g : S → ℂ} :
    (f ≠ 0 → (∀ x, g x = 2 * f x) → g ≠ 0) ∧
    (∀ (χ : S →ₙ* ℂ) (β : ℂ), (χ : S → ℂ) ≠ 0 → β ≠ 0 → β ≠ 1 / 2 →
      (∀ x, f x = β ^ 2 / (2 * β - 1) * χ x) → (∀ x, g x = β * χ x) →
      (∃ z ∈ sqSet (Set.univ : Set S), f z ≠ 0) ∧
        ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a • f + b • g = 0) ∧
    (∀ (χ₁ χ₂ : S →ₙ* ℂ) (c₁ : ℂ),
      (χ₁ : S → ℂ) ≠ 0 → (χ₂ : S → ℂ) ≠ 0 → χ₁ ≠ χ₂ → c₁ ≠ 0 → c₁ ≠ -1 → c₁ ≠ 1 →
      (∀ x, f x = (χ₁ x + χ₂ x) / 2 + (c₁ ^ 2 + 1) / (2 * c₁) * ((χ₁ x - χ₂ x) / 2)) →
      (∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2)) →
      (∃ z ∈ sqSet (Set.univ : Set S), f z ≠ 0) ∧
        (∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0) ∧
        (¬∀ x y, g (x * y) = g x * g y) ∧
        (¬∀ x y, ((2 : ℂ) • f - g) (x * y) = ((2 : ℂ) • f - g) x * ((2 : ℂ) • f - g) y)) ∧
    (∀ (χ : S →ₙ* ℂ) (ϕ : S → ℂ), (χ : S → ℂ) ≠ 0 → ϕ ≠ 0 →
      (∀ x y, ϕ (x * y) = ϕ x * χ y + ϕ y * χ x) →
      (∀ x, f x = (1 / 2 : ℂ) * ϕ x + χ x) → (∀ x, g x = ϕ x + χ x) →
      (∃ z ∈ sqSet (Set.univ : Set S), f z ≠ 0) ∧
        (∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0) ∧
        (¬∀ x y, g (x * y) = g x * g y) ∧
        (∀ x y, ((2 : ℂ) • f - g) (x * y) = ((2 : ℂ) • f - g) x * ((2 : ℂ) • f - g) y)) ∧
    (∀ (χ : S →ₙ* ℂ) (ϕ : S → ℂ), (χ : S → ℂ) ≠ 0 → ϕ ≠ 0 →
      (∀ x y, ϕ (x * y) = ϕ x * χ y + ϕ y * χ x) →
      (∀ x, f x = ϕ x + χ x) → (∀ x, g x = χ x) →
      (∃ z ∈ sqSet (Set.univ : Set S), f z ≠ 0) ∧
        (∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0) ∧
        (∀ x y, g (x * y) = g x * g y) ∧
        (¬∀ x y, ((2 : ℂ) • f - g) (x * y) = ((2 : ℂ) • f - g) x * ((2 : ℂ) • f - g) y)) := by
  refine ⟨fun hf0 hg hg0 ↦ hf0 (funext fun x ↦ by
      have := congrFun hg0 x; simp only [Pi.zero_apply] at this ⊢; rw [hg x] at this
      linear_combination this / 2), ?_, ?_, ?_, ?_⟩
  · intro χ β hχ hβ0 hβ_half hf hg
    have h2β : 2 * β - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hβ_half (by linear_combination h / 2))
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, χ x₀ ≠ 0 := by by_contra! h0; exact hχ (funext h0)
    refine ⟨⟨x₀ * x₀, mul_mem_sqSet trivial trivial, by
        rw [hf (x₀ * x₀), map_mul]
        exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 hβ0) h2β) (mul_ne_zero hx₀ hx₀)⟩,
      2 * β - 1, -β, Or.inr (neg_ne_zero.mpr hβ0), funext fun x ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hf x, hg x]
        field_simp [h2β]; ring⟩
  · intro χ₁ χ₂ c₁ h₁ h₂ hne hc₁0 hc₁m1 hc₁1 hf hg
    have hc1p : (1 + c₁) / 2 ≠ 0 :=
      div_ne_zero (fun h ↦ hc₁m1 (by linear_combination h)) two_ne_zero
    have hc1m : (1 - c₁) / 2 ≠ 0 :=
      div_ne_zero (fun h ↦ hc₁1 (by linear_combination -h)) two_ne_zero
    have h2fp : (1 + 1 / c₁) / 2 ≠ 0 := fun h ↦
      hc₁m1 (by field_simp [hc₁0] at h; linear_combination h)
    have h2fm : (1 - 1 / c₁) / 2 ≠ 0 := fun h ↦
      hc₁1 (by field_simp [hc₁0] at h; linear_combination h)
    have ha_ne : (c₁ + 1) ^ 2 / (4 * c₁) ≠ 0 := div_ne_zero
      (pow_ne_zero 2 fun h ↦ hc₁m1 (by linear_combination h)) (mul_ne_zero (by norm_num) hc₁0)
    refine ⟨?_, ?_, fun hmul ↦ ?_, fun hmul ↦ ?_⟩
    · by_contra! hsq
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, χ₁ x₀ ≠ 0 := by by_contra! h0; exact h₁ (funext h0)
      exact mul_ne_zero ha_ne hx₀ (MulHom.eq_zero_of_add_mul_eq_zero h₁ h₂ hne
        (a := (c₁ + 1) ^ 2 / (4 * c₁) * χ₁ x₀) (b := -((c₁ - 1) ^ 2 / (4 * c₁)) * χ₂ x₀)
        fun x ↦ by
          have hxy := hsq (x * x₀) (mul_mem_sqSet trivial trivial)
          rw [hf (x * x₀), map_mul, map_mul] at hxy
          field_simp [hc₁0] at hxy ⊢; linear_combination hxy).1
    · intro a b hab
      let A₁ : ℂ := a * ((c₁ + 1) ^ 2 / (4 * c₁)) + b * ((1 + c₁) / 2)
      let A₂ : ℂ := a * -((c₁ - 1) ^ 2 / (4 * c₁)) + b * ((1 - c₁) / 2)
      obtain ⟨hp1, hp2⟩ := MulHom.eq_zero_of_add_mul_eq_zero h₁ h₂ hne (a := A₁) (b := A₂)
        fun x ↦ by
        have hx := congrFun hab x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hf x, hg x] at hx
        rw [← hx]; simp only [A₁, A₂]; field_simp [hc₁0]; ring
      have h1 : a * (c₁ + 1) ^ 2 + 2 * c₁ * b * (1 + c₁) = 0 := by
        rw [← mul_zero (4 * c₁), ← hp1]; simp only [A₁]; field_simp [hc₁0]; ring
      have h2 : -a * (c₁ - 1) ^ 2 + 2 * c₁ * b * (1 - c₁) = 0 := by
        rw [← mul_zero (4 * c₁), ← hp2]; simp only [A₂]; field_simp [hc₁0]; ring
      have ha0 : a = 0 := (mul_eq_zero.mp (by
        linear_combination (1 - c₁) * h1 - (1 + c₁) * h2 : (1 - c₁ ^ 2) * 2 * a = 0)).resolve_left
        (mul_ne_zero (fun h ↦ (sq_eq_one_iff.mp (by linear_combination -h)).elim hc₁1 hc₁m1)
          two_ne_zero)
      exact ⟨ha0, (mul_eq_zero.mp (by simpa [A₁, ha0] using hp1)).resolve_right hc1p⟩
    · exact not_isMul_linComb_mulHom h₁ h₂ hne hc1p hc1m fun x y ↦ by
        have h := hmul x y; simp only [hg (x * y), hg x, hg y, map_mul] at h ⊢
        linear_combination h
    · exact not_isMul_linComb_mulHom h₁ h₂ hne h2fp h2fm fun x y ↦ by
        have h := hmul x y
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hf, hg, map_mul] at h ⊢
        field_simp [hc₁0] at h ⊢; linear_combination h
  · intro χ ϕ hχ hϕ0 hϕ hf hg
    refine ⟨exists_sqSet_ne_zero_of_character_sine hχ hϕ hf,
      linIndep_of_character_sine_pair hχ hϕ0 hϕ (c₁ := 1 / 2) (c₂ := 1) (d₁ := 1) (d₂ := 1)
        (fun x ↦ by simp only [hf, one_mul]) (fun x ↦ by simp only [hg, one_mul]) (by norm_num),
      fun hmul ↦ ?_,
      fun x y ↦ by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hf, hg, map_mul]; ring⟩
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, ϕ x₀ ≠ 0 := by by_contra! h0; exact hϕ0 (funext h0)
    have h0 := hmul x₀ x₀; rw [hg (x₀ * x₀), hg x₀, hϕ x₀ x₀, map_mul] at h0
    exact hx₀ (sq_eq_zero_iff.mp (by linear_combination -h0))
  · intro χ ϕ hχ hϕ0 hϕ hf hg
    refine ⟨exists_sqSet_ne_zero_of_character_sine hχ hϕ (c := 1)
        (fun x ↦ by simpa only [one_mul] using hf x),
      linIndep_of_character_sine_pair hχ hϕ0 hϕ (c₁ := 1) (c₂ := 1) (d₁ := 0) (d₂ := 1)
        (fun x ↦ by simp only [hf, one_mul])
        (fun x ↦ by simp only [hg, zero_mul, zero_add, one_mul]) (by norm_num),
      fun x y ↦ by simp only [hg, map_mul], fun hmul ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, ϕ x₀ ≠ 0 := by by_contra! h0; exact hϕ0 (funext h0)
    have h0 := hmul x₀ x₀
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hf, hg, hϕ x₀ x₀, map_mul] at h0
    exact hx₀ (sq_eq_zero_iff.mp (by linear_combination -h0 / 4))

private lemma isAbelian_of_mul_add_eq {χ : S →ₙ* ℂ} {ϕ : S → ℂ}
    (hϕ : ∀ x y : S, ϕ (x * y) = ϕ x * χ y + ϕ y * χ x) : IsAbelian ϕ := by
  obtain ⟨A, ρ, hA, hρ, hII, rfl⟩ := exists_idealLayerExt_of_mul_add_eq hϕ
  exact MulHom.isAbelian_idealLayerExt hA hρ hII

/-- Every solution `(f, g)` of the cosine–sine difference functional equation consists of abelian
functions on `S`. -/
theorem IsCosineSineDiff.isAbelian {f g : S → ℂ} (h : IsCosineSineDiff f g) :
    IsAbelian f ∧ IsAbelian g := by
  rcases isCosineSineDiff_iff_phi_cases.mp h with ⟨rfl, rfl⟩ | ⟨_, hsq, rfl⟩ | ⟨_, hsq, hg⟩ |
      ⟨χ, β, _, _, _, hf, hg⟩ | ⟨χ₁, χ₂, c₁, _, _, _, _, _, _, hf, hg⟩ |
      ⟨χ, ϕ, _, _, hϕ, hf, hg⟩ | ⟨χ, ϕ, _, _, hϕ, hf, hg⟩
  · exact ⟨isAbelian_zero, isAbelian_zero⟩
  · exact ⟨IsAbelian.of_eq_zero_on_sqSet hsq, isAbelian_zero⟩
  · have hfab := IsAbelian.of_eq_zero_on_sqSet hsq
    exact ⟨hfab, (show g = (2 : ℂ) • f from funext hg) ▸ hfab.smul 2⟩
  · rw [show f = (β ^ 2 / (2 * β - 1)) • (χ : S → ℂ) from funext hf,
      show g = β • (χ : S → ℂ) from funext hg]
    exact ⟨χ.isAbelian.smul _, χ.isAbelian.smul _⟩
  · have hm : IsAbelian (fun x ↦ (χ₁ x + χ₂ x) / 2) :=
      (show (fun x ↦ (χ₁ x + χ₂ x) / 2) = (1 / 2 : ℂ) • ((χ₁ : S → ℂ) + (χ₂ : S → ℂ)) from
        funext fun x ↦ by simp; ring) ▸ (χ₁.isAbelian.add χ₂.isAbelian).smul _
    have hd : IsAbelian (fun x ↦ (χ₁ x - χ₂ x) / 2) :=
      (show (fun x ↦ (χ₁ x - χ₂ x) / 2) = (1 / 2 : ℂ) • ((χ₁ : S → ℂ) - (χ₂ : S → ℂ)) from
        funext fun x ↦ by simp; ring) ▸ (χ₁.isAbelian.sub χ₂.isAbelian).smul _
    rw [show f = (fun x ↦ (χ₁ x + χ₂ x) / 2) +
          ((c₁ ^ 2 + 1) / (2 * c₁)) • (fun x ↦ (χ₁ x - χ₂ x) / 2) from funext hf,
      show g = (fun x ↦ (χ₁ x + χ₂ x) / 2) + c₁ • (fun x ↦ (χ₁ x - χ₂ x) / 2) from funext hg]
    exact ⟨hm.add (hd.smul _), hm.add (hd.smul _)⟩
  · have habϕ := isAbelian_of_mul_add_eq hϕ
    rw [show f = (1 / 2 : ℂ) • ϕ + (χ : S → ℂ) from funext hf,
      show g = ϕ + (χ : S → ℂ) from funext hg]
    exact ⟨(habϕ.smul _).add χ.isAbelian, habϕ.add χ.isAbelian⟩
  · have habϕ := isAbelian_of_mul_add_eq hϕ
    rw [show f = ϕ + (χ : S → ℂ) from funext hf, show g = (χ : S → ℂ) from funext hg]
    exact ⟨habϕ.add χ.isAbelian, χ.isAbelian⟩

section Continuity

variable [TopologicalSpace S]

/-- Automatic continuity of `g` from continuity of `f` for solutions `(f, g)` of the cosine–sine
difference equation on a topological semigroup `S`. -/
theorem IsCosineSineDiff.continuous_right [ContinuousMul S] {f g : S → ℂ}
    (h : IsCosineSineDiff f g) (hf : Continuous f) : Continuous g := by
  by_cases hfg : f = g
  · rwa [← hfg]
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : S, f y₀ - g y₀ ≠ 0 := by
    by_contra! hcon; exact hfg (funext fun x ↦ sub_eq_zero.mp (hcon x))
  rw [show g = fun x ↦ (f (x * y₀) - g y₀ * f x) / (f y₀ - g y₀) from funext fun x ↦ by
    have hxy := h x y₀; field_simp [hy₀]; linear_combination -hxy]
  exact ((hf.comp (continuous_mul_const y₀)).sub (continuous_const.mul hf)).div_const _

/-- Automatic continuity of the pair `(χ₁, χ₂)` in family `(v)` of the cosine–sine difference
classification from continuity of `g` on a topological semigroup `S`. -/
theorem continuous_mulHom_pair_of_eq_linComb [ContinuousMul S] {χ₁ χ₂ : S →ₙ* ℂ} {g : S → ℂ}
    {c₁ : ℂ} (h₁ : (χ₁ : S → ℂ) ≠ 0) (h₂ : (χ₂ : S → ℂ) ≠ 0) (hne : χ₁ ≠ χ₂)
    (hc₁m1 : c₁ ≠ -1) (hc₁1 : c₁ ≠ 1) (hg : Continuous g)
    (heq : ∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2)) :
    Continuous (χ₁ : S → ℂ) ∧ Continuous (χ₂ : S → ℂ) :=
  MulHom.continuous_of_continuous_pair_sum h₁ h₂ hne (a := (1 + c₁) / 2) (b := (1 - c₁) / 2)
    (div_ne_zero (fun h ↦ hc₁m1 (by linear_combination h)) two_ne_zero)
    (div_ne_zero (fun h ↦ hc₁1 (by linear_combination -h)) two_ne_zero)
    hg fun x ↦ by rw [heq x]; ring

/-- Continuity of `χ` and `ϕ` in family `(vi)` of the cosine–sine difference classification. -/
theorem continuous_character_sine_of_eq_half_add {χ : S →ₙ* ℂ} {ϕ f g : S → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hfeq : ∀ x, f x = (1 / 2 : ℂ) * ϕ x + χ x)
    (hgeq : ∀ x, g x = ϕ x + χ x) : Continuous (χ : S → ℂ) ∧ Continuous ϕ := by
  have hχ : Continuous (χ : S → ℂ) := (show (χ : S → ℂ) = fun x ↦ 2 * f x - g x from
    funext fun x ↦ by rw [hfeq x, hgeq x]; ring) ▸ (continuous_const.mul hf).sub hg
  exact ⟨hχ, (show ϕ = fun x ↦ g x - χ x from funext fun x ↦ by rw [hgeq x]; ring) ▸ hg.sub hχ⟩

/-- Continuity of `χ` and `ϕ` in family `(vii)` of the cosine–sine difference classification. -/
theorem continuous_character_sine_of_eq_add {χ : S →ₙ* ℂ} {ϕ f g : S → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hfeq : ∀ x, f x = ϕ x + χ x)
    (hgeq : ∀ x, g x = χ x) : Continuous (χ : S → ℂ) ∧ Continuous ϕ :=
  ⟨(show (χ : S → ℂ) = g from funext fun x ↦ (hgeq x).symm) ▸ hg,
    (show ϕ = fun x ↦ f x - g x from funext fun x ↦ by rw [hfeq x, hgeq x]; ring) ▸ hf.sub hg⟩

/-- Continuity of `χ`, `χ.idealLayerExt A ρ`, `A`, and `ρ` in family `(vi)` of the cosine–sine
difference classification. -/
theorem continuous_idealLayerExt_of_eq_half_add {χ : S →ₙ* ℂ}
    {A : ↥χ.nonNullSubsemigroup → ℂ} {ρ : ↥χ.primeLayer → ℂ} {f g : S → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hfeq : ∀ x, f x = (1 / 2 : ℂ) * χ.idealLayerExt A ρ x + χ x)
    (hgeq : ∀ x, g x = χ.idealLayerExt A ρ x + χ x) :
    Continuous (χ : S → ℂ) ∧ Continuous (χ.idealLayerExt A ρ) ∧ Continuous A ∧ Continuous ρ :=
  let ⟨hχ, hϕ⟩ := continuous_character_sine_of_eq_half_add hf hg hfeq hgeq
  let ⟨hA, hρ⟩ := MulHom.continuous_of_continuous_idealLayerExt hϕ hχ; ⟨hχ, hϕ, hA, hρ⟩

/-- Continuity of `χ`, `χ.idealLayerExt A ρ`, `A`, and `ρ` in family `(vii)` of the cosine–sine
difference classification. -/
theorem continuous_idealLayerExt_of_eq_add {χ : S →ₙ* ℂ}
    {A : ↥χ.nonNullSubsemigroup → ℂ} {ρ : ↥χ.primeLayer → ℂ} {f g : S → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hfeq : ∀ x, f x = χ.idealLayerExt A ρ x + χ x) (hgeq : ∀ x, g x = χ x) :
    Continuous (χ : S → ℂ) ∧ Continuous (χ.idealLayerExt A ρ) ∧ Continuous A ∧ Continuous ρ :=
  let ⟨hχ, hϕ⟩ := continuous_character_sine_of_eq_add hf hg hfeq hgeq
  let ⟨hA, hρ⟩ := MulHom.continuous_of_continuous_idealLayerExt hϕ hχ; ⟨hχ, hϕ, hA, hρ⟩

/-- Full topological classification for continuous solutions `f` of the cosine–sine difference
equation on a topological semigroup `S`: `g` is continuous and all characters and ideal-layer
components in families `(iv)`–`(vii)` are continuous. -/
theorem IsCosineSineDiff.continuous_cases [ContinuousMul S] {f g : S → ℂ}
    (h : IsCosineSineDiff f g) (hf : Continuous f) :
    Continuous g ∧
      ((f = 0 ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧ g = 0) ∨
      (f ≠ 0 ∧ (∀ z ∈ sqSet (Set.univ : Set S), f z = 0) ∧ ∀ x, g x = 2 * f x) ∨
      (∃ (χ : S →ₙ* ℂ) (β : ℂ), (χ : S → ℂ) ≠ 0 ∧ β ≠ 0 ∧ β ≠ 1 / 2 ∧
        (∀ x, f x = β ^ 2 / (2 * β - 1) * χ x) ∧ (∀ x, g x = β * χ x) ∧
        Continuous (χ : S → ℂ)) ∨
      (∃ (χ₁ χ₂ : S →ₙ* ℂ) (c₁ : ℂ),
        (χ₁ : S → ℂ) ≠ 0 ∧ (χ₂ : S → ℂ) ≠ 0 ∧ χ₁ ≠ χ₂ ∧ c₁ ≠ 0 ∧ c₁ ≠ -1 ∧ c₁ ≠ 1 ∧
        (∀ x, f x = (χ₁ x + χ₂ x) / 2 + (c₁ ^ 2 + 1) / (2 * c₁) * ((χ₁ x - χ₂ x) / 2)) ∧
        (∀ x, g x = (χ₁ x + χ₂ x) / 2 + c₁ * ((χ₁ x - χ₂ x) / 2)) ∧
        Continuous (χ₁ : S → ℂ) ∧ Continuous (χ₂ : S → ℂ)) ∨
      (∃ (χ : S →ₙ* ℂ) (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
        (∀ x, f x = (1 / 2 : ℂ) * χ.idealLayerExt A ρ x + χ x) ∧
        (∀ x, g x = χ.idealLayerExt A ρ x + χ x) ∧
        Continuous (χ : S → ℂ) ∧ Continuous (χ.idealLayerExt A ρ) ∧
        Continuous A ∧ Continuous ρ) ∨
      (∃ (χ : S →ₙ* ℂ) (A : ↥χ.nonNullSubsemigroup → ℂ) (ρ : ↥χ.primeLayer → ℂ),
        (χ : S → ℂ) ≠ 0 ∧ IsAdditive A ∧ χ.IsPrimeLayerMultiplier ρ ∧
        χ.IsNonPrimeAnnihilated ρ ∧ (A ≠ 0 ∨ ρ ≠ 0) ∧
        (∀ x, f x = χ.idealLayerExt A ρ x + χ x) ∧
        (∀ x, g x = χ x) ∧
        Continuous (χ : S → ℂ) ∧ Continuous (χ.idealLayerExt A ρ) ∧
        Continuous A ∧ Continuous ρ)) := by
  have hg : Continuous g := h.continuous_right hf
  refine ⟨hg, ?_⟩
  rcases isCosineSineDiff_iff_cases.mp h with c1 | c2 | c3 |
      ⟨χ, β, hχ, hβ0, hβh, hfeq, hgeq⟩ |
      ⟨χ₁, χ₂, c₁, h₁, h₂, hne, hc₁0, hc₁m1, hc₁1, hfeq, hgeq⟩ |
      ⟨χ, A, ρ, hχ, hA, hρ, hII, hne, hfeq, hgeq⟩ |
      ⟨χ, A, ρ, hχ, hA, hρ, hII, hne, hfeq, hgeq⟩
  · exact Or.inl c1
  · exact Or.inr (Or.inl c2)
  · exact Or.inr (Or.inr (Or.inl c3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨χ, β, hχ, hβ0, hβh, hfeq, hgeq,
      (show (χ : S → ℂ) = fun x ↦ β⁻¹ * g x from funext fun x ↦ by
        rw [hgeq x, inv_mul_cancel_left₀ hβ0]) ▸ continuous_const.mul hg⟩)))
  · obtain ⟨hc1, hc2⟩ := continuous_mulHom_pair_of_eq_linComb h₁ h₂ hne hc₁m1 hc₁1 hg hgeq
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨χ₁, χ₂, c₁, h₁, h₂, hne, hc₁0, hc₁m1, hc₁1, hfeq, hgeq, hc1, hc2⟩))))
  · obtain ⟨hχc, hϕc, hAc, hρc⟩ := continuous_idealLayerExt_of_eq_half_add hf hg hfeq hgeq
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨χ, A, ρ, hχ, hA, hρ, hII, hne, hfeq, hgeq, hχc, hϕc, hAc, hρc⟩)))))
  · obtain ⟨hχc, hϕc, hAc, hρc⟩ := continuous_idealLayerExt_of_eq_add hf hg hfeq hgeq
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨χ, A, ρ, hχ, hA, hρ, hII, hne, hfeq, hgeq, hχc, hϕc, hAc, hρc⟩)))))

end Continuity

end CosineSineDiff

section Witnesses

/-- Concrete non-multiplicative witness for Stetkær's d'Alembert equation on `Multiplicative ℤ`
with negation involution `n ↦ -n` and `χ (ofAdd n) = 2 ^ n`. -/
theorem isStetkaerDAlembert_multiplicative_int_two_pow :
    let σ : Multiplicative ℤ ≃* Multiplicative ℤ :=
      { toFun := fun x ↦ Multiplicative.ofAdd (-Multiplicative.toAdd x)
        invFun := fun x ↦ Multiplicative.ofAdd (-Multiplicative.toAdd x)
        left_inv := fun x ↦ by simp
        right_inv := fun x ↦ by simp
        map_mul' := fun x y ↦ by simp [mul_comm] }
    let χ : Multiplicative ℤ →ₙ* ℂ :=
      { toFun := fun x ↦ (2 : ℂ) ^ Multiplicative.toAdd x
        map_mul' := fun x y ↦ by simp [zpow_add₀ (two_ne_zero : (2 : ℂ) ≠ 0)] }
    IsStetkaerDAlembert σ (fun x ↦ (χ x + χ (σ x)) / 2) := by
  intro σ χ; exact isStetkaerDAlembert_half_add_comp (fun x ↦ by simp [σ]) χ

/-- Concrete ideal-layer witness in family `(vi)` of `IsCosineSineDiff` on
`Semigroup.TruncAddThree` with `A = 0` and `ρ = 1`. -/
theorem truncAddThree_isCosineSineDiff_family_vi :
    IsCosineSineDiff
      (fun x ↦ (1 / 2 : ℂ) * TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1) x +
        TruncAddThree.indicatorChar x)
      (fun x ↦ TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1) x +
        TruncAddThree.indicatorChar x) := fun x y ↦ by
  simp only [map_mul, TruncAddThree.idealLayerExt_const_one_mul_eq x y]; ring

/-- Concrete ideal-layer witness in family `(vii)` of `IsCosineSineDiff` on
`Semigroup.TruncAddThree` with `A = 0` and `ρ = 1`. -/
theorem truncAddThree_isCosineSineDiff_family_vii :
    IsCosineSineDiff
      (fun x ↦ TruncAddThree.indicatorChar.idealLayerExt 0 (fun _ ↦ 1) x +
        TruncAddThree.indicatorChar x)
      TruncAddThree.indicatorChar := fun x y ↦ by
  simp only [map_mul, TruncAddThree.idealLayerExt_const_one_mul_eq x y]; ring

end Witnesses

end Semigroup
