module

public import PaperLib.Analysis.FunctionalEquation.SemigroupCharacter
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Algebra.Monoid.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.ContinuousOn

/-!
# Sine Addition and Subtraction Laws on Semigroups

Algebraic and topological theory of complex-valued multiplicative (`MulHom`), additive, and sine
addition/subtraction functional equations on an arbitrary semigroup `S` equipped with an involutive
automorphism `σ : S ≃* S`:
$$F(x\,\sigma(y)) = F(x)\,G(y) - F(y)\,G(x) \qquad (x, y \in S).$$

## Main declarations

* `SemigroupFunctionalEquation.IsExponential`: predicate asserting that a multiplicative map
  `χ : S →ₙ* ℂ` is nonzero (`∃ x, χ x ≠ 0`).
* `SemigroupFunctionalEquation.IsAddHomOn`: predicate asserting that `A : S → ℂ` satisfies
  `A (x * y) = A x + A y` on a subset `T : Set S`.
* `SemigroupFunctionalEquation.nullSpace`, `SemigroupFunctionalEquation.mulSq`,
  `SemigroupFunctionalEquation.ebanksPrimeSet`: the null space
  $I_\chi = \{x \in S \mid \chi(x) = 0\}$, the product square $T^2$, and Ebanks's prime-like
  subset $P_\chi \subseteq I_\chi \setminus I_\chi^2$.
* `SemigroupFunctionalEquation.ebanksPrimeSet_mul_mem`: stability of $P_\chi$ under left, right,
  and two-sided multiplication by elements of $S \setminus I_\chi$.
* `SemigroupFunctionalEquation.mulEquiv_mem_ebanksPrimeSet`: invariance of $I_\chi$, $I_\chi^2$,
  $S \setminus I_\chi$, $P_\chi$, and $I_\chi \setminus P_\chi$ under an involutive automorphism
  $\sigma$ satisfying $\chi \circ \sigma = \chi$.
* `SemigroupFunctionalEquation.linearIndependent_exponentials`: Artin–Dedekind linear independence
  of pairwise distinct exponential maps on a semigroup `S`.
* `SemigroupFunctionalEquation.linearIndependent_mul_addHom_on_compl_nullSpace`: linear
  independence of `χ * A` and `χ` on $S \setminus I_\chi$ when $A$ is nonzero and additive on
  $S \setminus I_\chi$.
* `SemigroupFunctionalEquation.ebanksPsi`: Ebanks's piecewise sine-addition extension
  $\Psi_{A\chi, \rho} : S \to \mathbb{C}$ combining $A\chi$ on $S \setminus I_\chi$, $\rho$ on
  $P_\chi$, and $0$ on $I_\chi \setminus P_\chi$.
* `SemigroupFunctionalEquation.sineSubtraction_classification`: complete classification of linearly
  independent solutions `(F, G)` of the sine subtraction law $F(x\sigma(y)) = F(x)G(y) - F(y)G(x)$
  on a semigroup `S` with involutive automorphism $\sigma$.

## Source correspondence

* B. Ebanks, *The sine addition and subtraction formulas on semigroups*, Acta Math. Hungar.
  **167** (2021), no. 2, 533–555.
* B. Ebanks, *Around the Sine Addition Law and d'Alembert's Equation on Semigroups*, Results Math.
  **77** (2022), Article 11, Theorem 3.1(B).
* B. Ebanks, *Sine Subtraction Laws on Semigroups*, Ann. Math. Sil. **37** (2023), no. 1, 49–66,
  Theorem 4.2.
* H. Stetkær, *Functional Equations on Groups*, World Scientific (2013), Theorem 3.18.
* O. Ajebbar and E. Elqorachi, *The Cosine-Sine functional equation on a semigroup with an
  involutive automorphism*, Aequationes Math. **91** (2017), 1115–1146, Lemma 4.4.
* Y. Aserrar, A. Chahbi, and E. Elqorachi, *A variant of Wilson's functional equation on
  semigroups*, Commun. Korean Math. Soc. **38** (2023), no. 4, 1063–1074, Lemma 3.2.

## References

* Ahmed Jafar, Omar Ajebbar, Elhoucien Elqorachi, *A Kannappan-sine subtraction law on
  semigroups*, arXiv:2401.06147 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SemigroupFunctionalEquation

section SetsAndMaps

variable {S : Type*}

/-- A multiplicative map `χ : S →ₙ* ℂ` is an *exponential* if it does not vanish identically. -/
@[expose] def IsExponential [Mul S] (χ : S →ₙ* ℂ) : Prop :=
  MulHom.IsExponential χ

/-- Characterization of `IsExponential`. -/
theorem isExponential_iff [Mul S] (χ : S →ₙ* ℂ) :
    IsExponential χ ↔ ∃ x : S, χ x ≠ 0 := Iff.rfl

/-- Precomposing an exponential map with a multiplicative equivalence yields an exponential map. -/
theorem IsExponential.comp_mulEquiv [Mul S] {χ : S →ₙ* ℂ} (hχ : IsExponential χ)
    (σ : S ≃* S) : IsExponential (χ.comp σ.toMulHom) :=
  MulHom.IsExponential.comp_mulEquiv hχ σ

/-- A function `A : S → ℂ` is *additive* on a subset `T : Set S` if `A (x * y) = A x + A y` for
all `x, y ∈ T`. -/
@[expose] def IsAddHomOn [Mul S] (T : Set S) (A : S → ℂ) : Prop :=
  Semigroup.IsAdditiveOn T A

/-- Characterization of `IsAddHomOn`. -/
theorem isAddHomOn_iff [Mul S] (T : Set S) (A : S → ℂ) :
    IsAddHomOn T A ↔ ∀ x ∈ T, ∀ y ∈ T, A (x * y) = A x + A y := Iff.rfl

/-- The null space `I_χ = {x ∈ S | χ x = 0}` of a multiplicative function `χ : S →ₙ* ℂ`. -/
@[expose] def nullSpace [Mul S] (χ : S →ₙ* ℂ) : Set S :=
  χ.nullIdeal

/-- Membership in `nullSpace χ`. -/
@[simp]
theorem mem_nullSpace_iff [Mul S] (χ : S →ₙ* ℂ) (x : S) :
    x ∈ nullSpace χ ↔ χ x = 0 := Iff.rfl

/-- Membership in the complement `(nullSpace χ)ᶜ`. -/
theorem mem_compl_nullSpace_iff [Mul S] (χ : S →ₙ* ℂ) (x : S) :
    x ∈ (nullSpace χ)ᶜ ↔ χ x ≠ 0 := Iff.rfl

/-- An exponential map has nonempty complement `(nullSpace χ)ᶜ`. -/
theorem IsExponential.compl_nullSpace_nonempty [Mul S] {χ : S →ₙ* ℂ} (hχ : IsExponential χ) :
    (nullSpace χ)ᶜ.Nonempty := hχ

/-- If `χ` is multiplicative, `(nullSpace χ)ᶜ` is closed under multiplication. -/
theorem mul_mem_compl_nullSpace [Mul S] (χ : S →ₙ* ℂ) {x y : S}
    (hx : x ∈ (nullSpace χ)ᶜ) (hy : y ∈ (nullSpace χ)ᶜ) :
    x * y ∈ (nullSpace χ)ᶜ :=
  χ.nonNullSubsemigroup.mul_mem hx hy

/-- If `χ` is multiplicative, `nullSpace χ` is a two-sided ideal (closed under left/right
multiplication by arbitrary elements of `S`). -/
theorem mul_mem_nullSpace_left [Mul S] (χ : S →ₙ* ℂ) (x : S) {y : S} (hy : y ∈ nullSpace χ) :
    x * y ∈ nullSpace χ :=
  χ.mul_mem_nullIdeal_left x hy

/-- Right multiplication preserves `nullSpace χ`. -/
theorem mul_mem_nullSpace_right [Mul S] (χ : S →ₙ* ℂ) {x : S} (hx : x ∈ nullSpace χ) (y : S) :
    x * y ∈ nullSpace χ :=
  χ.mul_mem_nullIdeal_right y hx

/-- The product square `T² = {x * y | x ∈ T, y ∈ T}` of a subset `T : Set S`. -/
@[expose] def mulSq [Mul S] (T : Set S) : Set S :=
  Semigroup.sqSet T

/-- Membership in `mulSq T`. -/
theorem mem_mulSq_iff [Mul S] (T : Set S) (z : S) :
    z ∈ mulSq T ↔ ∃ x ∈ T, ∃ y ∈ T, z = x * y :=
  ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x, hx, y, hy, h.symm⟩,
   fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x, hx, y, hy, h.symm⟩⟩

/-- The square `(nullSpace χ)²` is contained in `nullSpace χ`. -/
theorem mulSq_nullSpace_subset [Mul S] (χ : S →ₙ* ℂ) :
    mulSq (nullSpace χ) ⊆ nullSpace χ := by
  rintro _ ⟨x, hx, y, _, rfl⟩
  exact mul_mem_nullSpace_right χ hx y

/-- `(nullSpace χ)²` is closed under left and right multiplication by arbitrary elements of `S`. -/
theorem mul_mem_mulSq_nullSpace_left [Semigroup S] (χ : S →ₙ* ℂ) (u : S) {z : S}
    (hz : z ∈ mulSq (nullSpace χ)) : u * z ∈ mulSq (nullSpace χ) := by
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  exact ⟨u * x, mul_mem_nullSpace_left χ u hx, y, hy, mul_assoc u x y⟩

/-- Right multiplication by any element of `S` preserves `(nullSpace χ)²`. -/
theorem mul_mem_mulSq_nullSpace_right [Semigroup S] (χ : S →ₙ* ℂ) {z : S}
    (hz : z ∈ mulSq (nullSpace χ)) (v : S) : z * v ∈ mulSq (nullSpace χ) := by
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  exact ⟨x, hx, y * v, mul_mem_nullSpace_right χ hy v, (mul_assoc x y v).symm⟩

/-- Ebanks's prime-like subset `P_χ` of `I_χ \ I_χ²`, consisting of elements `p ∈ I_χ \ I_χ²`
such that `u * p`, `p * v`, and `u * p * v` all remain in `I_χ \ I_χ²` for all `u, v ∈ S \ I_χ`. -/
@[expose] def ebanksPrimeSet [Semigroup S] (χ : S →ₙ* ℂ) : Set S :=
  χ.primeLayer

/-- Membership in `ebanksPrimeSet χ`. -/
theorem mem_ebanksPrimeSet_iff [Semigroup S] (χ : S →ₙ* ℂ) (p : S) :
    p ∈ ebanksPrimeSet χ ↔ p ∈ nullSpace χ \ mulSq (nullSpace χ) ∧
      ∀ u ∈ (nullSpace χ)ᶜ, ∀ v ∈ (nullSpace χ)ᶜ,
        u * p ∈ nullSpace χ \ mulSq (nullSpace χ) ∧
        p * v ∈ nullSpace χ \ mulSq (nullSpace χ) ∧
        u * p * v ∈ nullSpace χ \ mulSq (nullSpace χ) := Iff.rfl

/-- `ebanksPrimeSet χ` is a subset of `nullSpace χ`. -/
theorem ebanksPrimeSet_subset_nullSpace [Semigroup S] (χ : S →ₙ* ℂ) :
    ebanksPrimeSet χ ⊆ nullSpace χ := χ.primeLayer_subset_nullIdeal

/-- `ebanksPrimeSet χ` is disjoint from `mulSq (nullSpace χ)`. -/
theorem ebanksPrimeSet_disjoint_mulSq [Semigroup S] (χ : S →ₙ* ℂ) :
    Disjoint (ebanksPrimeSet χ) (mulSq (nullSpace χ)) :=
  χ.disjoint_primeLayer_sqSet_nullIdeal

/-- Left multiplication by an element of `(nullSpace χ)ᶜ` preserves `ebanksPrimeSet χ`. -/
theorem mul_mem_ebanksPrimeSet_left [Semigroup S] (χ : S →ₙ* ℂ) {p : S}
    (hp : p ∈ ebanksPrimeSet χ) {u : S} (hu : u ∈ (nullSpace χ)ᶜ) :
    u * p ∈ ebanksPrimeSet χ :=
  χ.mul_left_mem_primeLayer hp hu

/-- Right multiplication by an element of `(nullSpace χ)ᶜ` preserves `ebanksPrimeSet χ`. -/
theorem mul_mem_ebanksPrimeSet_right [Semigroup S] (χ : S →ₙ* ℂ) {p : S}
    (hp : p ∈ ebanksPrimeSet χ) {v : S} (hv : v ∈ (nullSpace χ)ᶜ) :
    p * v ∈ ebanksPrimeSet χ :=
  χ.mul_right_mem_primeLayer hp hv

/-- Two-sided multiplication by elements of `(nullSpace χ)ᶜ` preserves `ebanksPrimeSet χ`. -/
theorem ebanksPrimeSet_mul_mem [Semigroup S] (χ : S →ₙ* ℂ) {p : S}
    (hp : p ∈ ebanksPrimeSet χ) {u v : S}
    (hu : u ∈ (nullSpace χ)ᶜ) (hv : v ∈ (nullSpace χ)ᶜ) :
    u * p ∈ ebanksPrimeSet χ ∧ p * v ∈ ebanksPrimeSet χ ∧ u * p * v ∈ ebanksPrimeSet χ :=
  ⟨χ.mul_left_mem_primeLayer hp hu, χ.mul_right_mem_primeLayer hp hv,
    χ.mul_lr_mem_primeLayer hp hu hv⟩

end SetsAndMaps

section InvolutiveAutomorphism

variable {S : Type*} [Semigroup S]

/-- If `σ` is an automorphism of `S` with `χ ∘ σ = χ`, then `σ` preserves `nullSpace χ`. -/
theorem mulEquiv_mem_nullSpace {σ : S ≃* S} {χ : S →ₙ* ℂ}
    (hχσ : ∀ x : S, χ (σ x) = χ x) {x : S} (hx : x ∈ nullSpace χ) :
    σ x ∈ nullSpace χ :=
  (MulHom.mem_nullIdeal_apply_iff (MulHom.ext hχσ)).mpr hx

/-- If `σ` is an automorphism of `S` with `χ ∘ σ = χ`, then `σ` preserves `mulSq (nullSpace χ)`. -/
theorem mulEquiv_mem_mulSq_nullSpace {σ : S ≃* S} {χ : S →ₙ* ℂ}
    (hχσ : ∀ x : S, χ (σ x) = χ x) {x : S} (hx : x ∈ mulSq (nullSpace χ)) :
    σ x ∈ mulSq (nullSpace χ) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  exact ⟨σ a, mulEquiv_mem_nullSpace hχσ ha, σ b, mulEquiv_mem_nullSpace hχσ hb,
    (map_mul σ a b).symm⟩

/-- If `σ` is an automorphism of `S` with `χ ∘ σ = χ`, then `σ` preserves `(nullSpace χ)ᶜ`. -/
theorem mulEquiv_mem_compl_nullSpace {σ : S ≃* S} {χ : S →ₙ* ℂ}
    (hχσ : ∀ x : S, χ (σ x) = χ x) {x : S} (hx : x ∈ (nullSpace χ)ᶜ) :
    σ x ∈ (nullSpace χ)ᶜ :=
  (MulHom.mem_nullIdeal_apply_iff (MulHom.ext hχσ)).not.mpr hx

/-- If `σ` is an involutive automorphism of `S` with `χ ∘ σ = χ`, then `σ` preserves
`ebanksPrimeSet χ`. -/
theorem mulEquiv_mem_ebanksPrimeSet {σ : S ≃* S} (hσ : Function.Involutive σ) {χ : S →ₙ* ℂ}
    (hχσ : ∀ x : S, χ (σ x) = χ x) {x : S} (hx : x ∈ ebanksPrimeSet χ) :
    σ x ∈ ebanksPrimeSet χ := by
  have _ := hσ
  exact (MulHom.mem_primeLayer_apply_iff (MulHom.ext hχσ)).mpr hx

/-- If `σ` is an involutive automorphism of `S` with `χ ∘ σ = χ`, then `σ` preserves
`nullSpace χ \ ebanksPrimeSet χ`. -/
theorem mulEquiv_mem_nullSpace_diff_ebanksPrimeSet {σ : S ≃* S} (hσ : Function.Involutive σ)
    {χ : S →ₙ* ℂ} (hχσ : ∀ x : S, χ (σ x) = χ x) {x : S}
    (hx : x ∈ nullSpace χ \ ebanksPrimeSet χ) :
    σ x ∈ nullSpace χ \ ebanksPrimeSet χ := by
  have _ := hσ
  exact ⟨mulEquiv_mem_nullSpace hχσ hx.1,
    fun hp ↦ hx.2 ((MulHom.mem_primeLayer_apply_iff (MulHom.ext hχσ)).mp hp)⟩

end InvolutiveAutomorphism

section LinearIndependence

variable {S : Type*} [Semigroup S]

/-- Artin–Dedekind linear independence of pairwise distinct exponential functions on a
semigroup `S`. -/
theorem linearIndependent_exponentials {ι : Type*} (χ : ι → S →ₙ* ℂ)
    (hχ : ∀ i, IsExponential (χ i)) (hinj : Function.Injective χ) :
    LinearIndependent ℂ (fun i x ↦ χ i x) :=
  MulHom.linearIndependent_of_ne_zero hinj
    (fun i ↦ (MulHom.isExponential_iff_ne_zero (χ i)).mp (hχ i))

/-- For an exponential `χ : S →ₙ* ℂ` and a nonzero additive function `A : S → ℂ` on
`(nullSpace χ)ᶜ`, the functions `x ↦ χ x * A x` and `x ↦ χ x` are `ℂ`-linearly independent on
`(nullSpace χ)ᶜ`. -/
theorem linearIndependent_mul_addHom_on_compl_nullSpace {χ : S →ₙ* ℂ} (hχ : IsExponential χ)
    {A : S → ℂ} (hA : IsAddHomOn (nullSpace χ)ᶜ A) (hAne : ∃ x ∈ (nullSpace χ)ᶜ, A x ≠ 0) :
    LinearIndependent ℂ (fun i : Fin 2 ↦ fun x : {y : S // y ∈ (nullSpace χ)ᶜ} ↦
      if i = 0 then χ x.val * A x.val else χ x.val) := by
  have _ := hχ
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hrel : ∀ x ∈ (nullSpace χ)ᶜ, c 0 * A x + c 1 = 0 := by
    intro x hx
    have h0 := congr_fun hc ⟨x, hx⟩
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    have hχx : χ x ≠ 0 := hx
    have h1 : χ x * (c 0 * A x + c 1) = 0 := by linear_combination h0
    exact (mul_eq_zero.mp h1).resolve_left hχx
  obtain ⟨x₀, hx₀, hAx₀⟩ := hAne
  have hx₀sq : x₀ * x₀ ∈ (nullSpace χ)ᶜ := mul_mem_compl_nullSpace χ hx₀ hx₀
  have h2x₀ : c 0 * A (x₀ * x₀) + c 1 = 0 := hrel (x₀ * x₀) hx₀sq
  rw [hA x₀ hx₀ x₀ hx₀] at h2x₀
  have hc0A : c 0 * A x₀ = 0 := by linear_combination h2x₀ - hrel x₀ hx₀
  have hc0 : c 0 = 0 := (mul_eq_zero.mp hc0A).resolve_right hAx₀
  have hc1 : c 1 = 0 := by
    have := hrel x₀ hx₀
    rw [hc0, zero_mul, zero_add] at this
    exact this
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

end LinearIndependence

section EbanksPsi

variable {S : Type*} [Semigroup S]

/-- Structural conditions ensuring that Ebanks's piecewise extension `ebanksPsi χ A ρ` solves
the sine addition law `Ψ(x * y) = Ψ(x) * χ(y) + χ(x) * Ψ(y)` on all of `S`. -/
@[expose] def IsEbanksExtension (χ : S →ₙ* ℂ) (A : S → ℂ) (ρ : S → ℂ) : Prop :=
  IsExponential χ ∧
  IsAddHomOn (nullSpace χ)ᶜ A ∧
  (∀ x ∈ nullSpace χ \ ebanksPrimeSet χ, ∀ y ∈ (nullSpace χ)ᶜ,
    (x * y ∈ ebanksPrimeSet χ → ρ (x * y) = 0) ∧ (y * x ∈ ebanksPrimeSet χ → ρ (y * x) = 0)) ∧
  (∀ x ∈ ebanksPrimeSet χ, ∀ y ∈ (nullSpace χ)ᶜ,
    ρ (x * y) = ρ x * χ y ∧ ρ (y * x) = χ y * ρ x)

/-- Characterization of `IsEbanksExtension`. -/
theorem isEbanksExtension_iff (χ : S →ₙ* ℂ) (A : S → ℂ) (ρ : S → ℂ) :
    IsEbanksExtension χ A ρ ↔
      IsExponential χ ∧
      IsAddHomOn (nullSpace χ)ᶜ A ∧
      (∀ x ∈ nullSpace χ \ ebanksPrimeSet χ, ∀ y ∈ (nullSpace χ)ᶜ,
        (x * y ∈ ebanksPrimeSet χ → ρ (x * y) = 0) ∧
        (y * x ∈ ebanksPrimeSet χ → ρ (y * x) = 0)) ∧
      (∀ x ∈ ebanksPrimeSet χ, ∀ y ∈ (nullSpace χ)ᶜ,
        ρ (x * y) = ρ x * χ y ∧ ρ (y * x) = χ y * ρ x) := Iff.rfl

/-- Ebanks's piecewise sine-addition extension `Ψ_{Aχ, ρ} : S → ℂ` defined by `A x * χ x` on
`S \ I_χ`, `ρ x` on `P_χ`, and `0` on `I_χ \ P_χ`. -/
@[expose] noncomputable def ebanksPsi (χ : S →ₙ* ℂ) (A : S → ℂ) (ρ : S → ℂ) (x : S) : ℂ :=
  χ.idealLayerExt (fun u ↦ A u.val) (fun p ↦ ρ p.val) x

/-- Value of `ebanksPsi χ A ρ` on `S \ I_χ`. -/
@[simp]
theorem ebanksPsi_of_not_mem_nullSpace {χ : S →ₙ* ℂ} {A ρ : S → ℂ} {x : S}
    (hx : x ∉ nullSpace χ) :
    ebanksPsi χ A ρ x = A x * χ x := by
  rw [ebanksPsi, χ.idealLayerExt_of_not_mem_nullIdeal _ _ hx, mul_comm]

/-- Value of `ebanksPsi χ A ρ` on `P_χ`. -/
@[simp]
theorem ebanksPsi_of_mem_ebanksPrimeSet {χ : S →ₙ* ℂ} {A ρ : S → ℂ} {x : S}
    (hx : x ∈ ebanksPrimeSet χ) :
    ebanksPsi χ A ρ x = ρ x :=
  χ.idealLayerExt_of_mem_primeLayer _ _ hx

/-- Value of `ebanksPsi χ A ρ` on `I_χ \ P_χ`. -/
@[simp]
theorem ebanksPsi_of_mem_nullSpace_diff {χ : S →ₙ* ℂ} {A ρ : S → ℂ} {x : S}
    (hx : x ∈ nullSpace χ \ ebanksPrimeSet χ) :
    ebanksPsi χ A ρ x = 0 :=
  χ.idealLayerExt_of_mem_nullIdeal_diff_primeLayer _ _ hx

/-- `ebanksPsi χ A ρ` satisfies the sine addition law `Ψ(x * y) = Ψ(x) * χ(y) + χ(x) * Ψ(y)`
for all `x, y ∈ S`. -/
theorem ebanksPsi_mul {χ : S →ₙ* ℂ} {A ρ : S → ℂ} (hdata : IsEbanksExtension χ A ρ)
    (x y : S) :
    ebanksPsi χ A ρ (x * y) = ebanksPsi χ A ρ x * χ y + χ x * ebanksPsi χ A ρ y := by
  have hmul : ∀ a b : S, χ.idealLayerExt (fun u ↦ A u.val) (fun p ↦ ρ p.val) (a * b) =
      χ.idealLayerExt (fun u ↦ A u.val) (fun p ↦ ρ p.val) a * χ b +
        χ.idealLayerExt (fun u ↦ A u.val) (fun p ↦ ρ p.val) b * χ a := by
    refine MulHom.idealLayerExt_mul_eq_iff.mpr
      ⟨(χ.isAdditiveOn_compl_nullIdeal_iff A).mp hdata.2.1, fun p u v ↦ ?_, fun a ha b hb ↦ ?_⟩
    · have hup := (hdata.2.2.2 p.val p.property u.val u.property).2
      have hpv := (hdata.2.2.2 p.val p.property v.val v.property).1
      have hupv := (hdata.2.2.2 (u.val * p.val)
        (χ.mul_left_mem_primeLayer p.property u.property) v.val v.property).1
      dsimp only
      refine ⟨by rw [hup, mul_comm], hpv, ?_⟩
      rw [hupv, hup, map_mul]; ring
    · exact ⟨fun hxy ↦ (hdata.2.2.1 a ha b hb).1 hxy, fun hyx ↦ (hdata.2.2.1 a ha b hb).2 hyx⟩
  simpa only [ebanksPsi, mul_comm (χ x)] using hmul x y

/-- Under `χ ∘ σ = χ`, `A ∘ σ = -A` on `S \ I_χ`, and `ρ ∘ σ = -ρ` on `P_χ`, the extension
`ebanksPsi χ A ρ` is odd with respect to `σ`. -/
theorem ebanksPsi_comp_involutive {σ : S ≃* S} (hσ : Function.Involutive σ)
    {χ : S →ₙ* ℂ} {A ρ : S → ℂ} (hχσ : ∀ x : S, χ (σ x) = χ x)
    (hAσ : ∀ x ∈ (nullSpace χ)ᶜ, A (σ x) = -A x)
    (hρσ : ∀ x ∈ ebanksPrimeSet χ, ρ (σ x) = -ρ x) (x : S) :
    ebanksPsi χ A ρ (σ x) = -ebanksPsi χ A ρ x := by
  by_cases hx : x ∈ nullSpace χ
  · by_cases hpx : x ∈ ebanksPrimeSet χ
    · have hσpx : σ x ∈ ebanksPrimeSet χ := mulEquiv_mem_ebanksPrimeSet hσ hχσ hpx
      rw [ebanksPsi_of_mem_ebanksPrimeSet hσpx, ebanksPsi_of_mem_ebanksPrimeSet hpx, hρσ x hpx]
    · have hxdiff : x ∈ nullSpace χ \ ebanksPrimeSet χ := ⟨hx, hpx⟩
      have hσdiff : σ x ∈ nullSpace χ \ ebanksPrimeSet χ :=
        mulEquiv_mem_nullSpace_diff_ebanksPrimeSet hσ hχσ hxdiff
      rw [ebanksPsi_of_mem_nullSpace_diff hσdiff, ebanksPsi_of_mem_nullSpace_diff hxdiff, neg_zero]
  · have hσx : σ x ∈ (nullSpace χ)ᶜ := mulEquiv_mem_compl_nullSpace hχσ hx
    rw [ebanksPsi_of_not_mem_nullSpace hσx, ebanksPsi_of_not_mem_nullSpace hx, hAσ x hx, hχσ x]
    ring

/-- Consequently, `ebanksPsi χ A ρ` satisfies the sine subtraction law with `χ`. -/
theorem ebanksPsi_sineSubtraction {σ : S ≃* S} (hσ : Function.Involutive σ)
    {χ : S →ₙ* ℂ} {A ρ : S → ℂ} (hdata : IsEbanksExtension χ A ρ)
    (hχσ : ∀ x : S, χ (σ x) = χ x)
    (hAσ : ∀ x ∈ (nullSpace χ)ᶜ, A (σ x) = -A x)
    (hρσ : ∀ x ∈ ebanksPrimeSet χ, ρ (σ x) = -ρ x) (x y : S) :
    ebanksPsi χ A ρ (x * σ y) =
      ebanksPsi χ A ρ x * χ y - χ x * ebanksPsi χ A ρ y := by
  rw [ebanksPsi_mul hdata x (σ y), hχσ y, ebanksPsi_comp_involutive hσ hχσ hAσ hρσ y]
  ring

/-- `ebanksPsi χ A ρ ≠ 0` if and only if either `A` is nonzero on `S \ I_χ` or `ρ` is nonzero
on `P_χ`. -/
theorem ebanksPsi_ne_zero_iff {χ : S →ₙ* ℂ} {A ρ : S → ℂ} :
    ebanksPsi χ A ρ ≠ 0 ↔
      (∃ x ∈ (nullSpace χ)ᶜ, A x ≠ 0) ∨ (∃ x ∈ ebanksPrimeSet χ, ρ x ≠ 0) := by
  change χ.idealLayerExt (fun u ↦ A u.val) (fun p ↦ ρ p.val) ≠ 0 ↔ _
  rw [χ.idealLayerExt_ne_zero_iff]
  simp only [Function.ne_iff, Pi.zero_apply, Subtype.exists, MulHom.mem_nonNullSubsemigroup_iff,
    mem_compl_nullSpace_iff, ebanksPrimeSet]
  exact or_congr (exists_congr fun _ ↦ exists_prop) (exists_congr fun _ ↦ exists_prop)

end EbanksPsi

section SineSubtractionClassification

variable {S : Type*} [Semigroup S]

private lemma complex_exists_quad_root (c₁ d : ℂ) :
    ∃ μ₁ μ₂ : ℂ, μ₁ + μ₂ = c₁ ∧ μ₁ * μ₂ = -d ∧
      (∀ μ ∈ ({μ₁, μ₂} : Set ℂ), μ ^ 2 - c₁ * μ - d = 0) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (c₁ ^ 2 + 4 * d) (n := 2) Nat.zero_lt_two
  refine ⟨(c₁ + r) / 2, (c₁ - r) / 2, by ring, ?_, ?_⟩
  · calc
      (c₁ + r) / 2 * ((c₁ - r) / 2) = (c₁ ^ 2 - r ^ 2) / 4 := by ring
      _ = (c₁ ^ 2 - (c₁ ^ 2 + 4 * d)) / 4 := by rw [hr]
      _ = -d := by ring
  · intro μ hμ
    rcases hμ with rfl | hμ
    · calc
        ((c₁ + r) / 2) ^ 2 - c₁ * ((c₁ + r) / 2) - d = (r ^ 2 - (c₁ ^ 2 + 4 * d)) / 4 := by ring
        _ = 0 := by rw [hr, sub_self, zero_div]
    · rw [Set.mem_singleton_iff] at hμ
      subst hμ
      calc
        ((c₁ - r) / 2) ^ 2 - c₁ * ((c₁ - r) / 2) - d = (r ^ 2 - (c₁ ^ 2 + 4 * d)) / 4 := by ring
        _ = 0 := by rw [hr, sub_self, zero_div]

private lemma ebanksPsi_of_sineAddition {χ : S →ₙ* ℂ} (hχ : IsExponential χ) {F : S → ℂ}
    (hF : ∀ x y : S, F (x * y) = F x * χ y + χ x * F y) :
    ∃ A ρ : S → ℂ, IsEbanksExtension χ A ρ ∧ F = ebanksPsi χ A ρ := by
  classical
  obtain ⟨A₀, ρ₀, hA₀, hρ₀, hII₀, rfl⟩ := MulHom.exists_idealLayerExt_of_mul_eq_add_mul
    (χ := χ) (f := F) (fun x y ↦ by rw [hF x y, mul_comm (χ x)])
  let A : S → ℂ := fun x ↦ if hx : x ∈ χ.nonNullSubsemigroup then A₀ ⟨x, hx⟩ else 0
  let ρ : S → ℂ := fun x ↦ if hx : x ∈ χ.primeLayer then ρ₀ ⟨x, hx⟩ else 0
  have hA_val : ∀ u : ↥χ.nonNullSubsemigroup, A u.val = A₀ u := fun u ↦ by
    have hu : u.val ∈ χ.nonNullSubsemigroup := u.property
    dsimp only [A]; split_ifs; rfl
  have hρ_val : ∀ {x : S} (hx : x ∈ χ.primeLayer), ρ x = ρ₀ ⟨x, hx⟩ := fun hx ↦ by
    dsimp only [ρ]; split_ifs; rfl
  have hext : χ.idealLayerExt A₀ ρ₀ = ebanksPsi χ A ρ := by
    ext x
    by_cases hx : x ∈ χ.nonNullSubsemigroup
    · rw [MulHom.idealLayerExt_of_mem_nonNull _ _ _ hx, ebanksPsi_of_not_mem_nullSpace hx,
        hA_val ⟨x, hx⟩, mul_comm]
    · have hx_null : x ∈ nullSpace χ := by simpa [nullSpace] using hx
      by_cases hp : x ∈ χ.primeLayer
      · rw [MulHom.idealLayerExt_of_mem_primeLayer _ _ _ hp, ebanksPsi_of_mem_ebanksPrimeSet hp,
          hρ_val hp]
      · simp only [MulHom.idealLayerExt_of_mem_nullIdeal_diff_primeLayer _ _ _ ⟨hx_null, hp⟩,
          ebanksPsi_of_mem_nullSpace_diff ⟨hx_null, hp⟩]
  refine ⟨A, ρ, ⟨hχ, (χ.isAdditiveOn_compl_nullIdeal_iff A).mpr fun u v ↦ ?_,
    fun x hx y hy ↦ ⟨fun hxy ↦ ?_, fun hyx ↦ ?_⟩,
    fun x hx y hy ↦ ⟨?_, ?_⟩⟩, hext⟩
  · dsimp only; rw [hA_val (u * v), hA_val u, hA_val v]; exact hA₀ u v
  · rw [hρ_val hxy]; exact (hII₀ x hx y hy).1 hxy
  · rw [hρ_val hyx]; exact (hII₀ x hx y hy).2 hyx
  · rw [hρ_val (χ.mul_right_mem_primeLayer hx hy), hρ_val hx]
    exact (hρ₀ ⟨x, hx⟩ ⟨y, hy⟩ ⟨y, hy⟩).2.1
  · rw [hρ_val (χ.mul_left_mem_primeLayer hx hy), hρ_val hx,
      (hρ₀ ⟨x, hx⟩ ⟨y, hy⟩ ⟨y, hy⟩).1, mul_comm]

/-- **Ebanks's Sine Subtraction Law on Semigroups** (Ebanks 2023, Theorem 4.2):
Let `S` be a semigroup, `σ : S ≃* S` an involutive automorphism, and `F, G : S → ℂ` linearly
independent functions solving $F(x\sigma(y)) = F(x)G(y) - F(y)G(x)$ for all $x, y \in S$.
Then `(F, G)` belongs to one of two families:
1. $F = b(\chi - \chi \circ \sigma)$ and $G = \frac{\chi + \chi \circ \sigma}{2} +
   c\frac{\chi - \chi \circ \sigma}{2}$ for some $b \in \mathbb{C}^*$, $c \in \mathbb{C}$, and
   exponential $\chi$ with $\chi \circ \sigma \ne \chi$; or
2. $F = \Psi_{A\chi, \rho} \ne 0$ and $G = \chi + c \Psi_{A\chi, \rho}$ for some $c \in \mathbb{C}$,
   exponential $\chi$, additive $A : S \setminus I_\chi \to \mathbb{C}$, and $\rho : P_\chi \to
   \mathbb{C}$ satisfying $\chi \circ \sigma = \chi$, $A \circ \sigma = -A$, and
   $\rho \circ \sigma = -\rho$. -/
theorem sineSubtraction_classification {σ : S ≃* S} (hσ : Function.Involutive σ)
    {F G : S → ℂ} (hli : LinearIndependent ℂ ![F, G])
    (heq : ∀ x y : S, F (x * σ y) = F x * G y - F y * G x) :
    (∃ (b c : ℂ) (χ : S →ₙ* ℂ), b ≠ 0 ∧ IsExponential χ ∧ (∃ x : S, χ (σ x) ≠ χ x) ∧
      (∀ x : S, F x = b * (χ x - χ (σ x))) ∧
      (∀ x : S, G x = (χ x + χ (σ x)) / 2 + c * (χ x - χ (σ x)) / 2)) ∨
    (∃ (c : ℂ) (χ : S →ₙ* ℂ) (A ρ : S → ℂ),
      IsEbanksExtension χ A ρ ∧ ebanksPsi χ A ρ ≠ 0 ∧
      (∀ x : S, χ (σ x) = χ x) ∧
      (∀ x ∈ (nullSpace χ)ᶜ, A (σ x) = -A x) ∧
      (∀ x ∈ ebanksPrimeSet χ, ρ (σ x) = -ρ x) ∧
      (∀ x : S, F x = ebanksPsi χ A ρ x) ∧
      (∀ x : S, G x = χ x + c * ebanksPsi χ A ρ x)) := by
  have hlin0 : ∀ a b : ℂ, (∀ x : S, a * F x + b * G x = 0) → a = 0 ∧ b = 0 := by
    intro a b hab
    rw [Fintype.linearIndependent_iff] at hli
    have hsum : ∑ i : Fin 2, (![a, b] i) • (![F, G] i) = 0 := by
      ext x
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact hab x
    have hzero := hli ![a, b] hsum
    exact ⟨hzero 0, hzero 1⟩
  have hF_ne : ∃ y₀ : S, F y₀ ≠ 0 := by
    by_contra! hF0
    have := (hlin0 1 0 (fun x ↦ by simp [hF0 x])).1
    exact one_ne_zero this
  obtain ⟨y₀, hy₀⟩ := hF_ne
  -- Fundamental identity: F x * (G (z * y) - G z * G y) + F y * G (x * σ z)
  -- = G x * (F (z * y) - F z * G y)
  have hfund : ∀ x y z : S,
      F x * (G (z * y) - G z * G y) + F y * G (x * σ z) = G x * (F (z * y) - F z * G y) := by
    intro x y z
    have h1 := heq x (z * y)
    have h2 : F (x * σ (z * y)) = F ((x * σ z) * σ y) := by
      rw [map_mul, mul_assoc]
    rw [h2, heq (x * σ z) y, heq x z] at h1
    linear_combination -h1
  let α : S → ℂ := fun z ↦ (F (z * y₀) - F z * G y₀) / F y₀
  let β : S → ℂ := fun z ↦ -(G (z * y₀) - G z * G y₀) / F y₀
  have hG_shift : ∀ x z : S, G (x * σ z) = α z * G x + β z * F x := by
    intro x z
    have h := hfund x y₀ z
    dsimp [α, β]
    field_simp [hy₀]
    linear_combination h
  have hFG_mul : ∀ y z : S,
      F (z * y) = F z * G y + F y * α z ∧ G (z * y) = G z * G y - F y * β z := by
    intro y z
    have h := hlin0 (G (z * y) - G z * G y + F y * β z) (-(F (z * y) - F z * G y) + F y * α z)
      (fun x ↦ by
        have hx := hfund x y z
        rw [hG_shift x z] at hx
        linear_combination hx)
    exact ⟨by linear_combination -h.2, by linear_combination h.1⟩
  have hF_mul : ∀ z y : S, F (z * y) = F z * G y + F y * α z := fun z y ↦ (hFG_mul y z).1
  have hG_mul : ∀ z y : S, G (z * y) = G z * G y - F y * β z := fun z y ↦ (hFG_mul y z).2
  -- Identity: F x * (G y - G (σ y)) + α x * F y + F (σ y) * G x = 0
  have h7 : ∀ x y : S, F x * (G y - G (σ y)) + α x * F y + F (σ y) * G x = 0 := by
    intro x y
    have h1 := hF_mul x y
    have h2 := heq x (σ y)
    rw [hσ y] at h2
    dsimp [α] at h1 ⊢
    field_simp [hy₀] at h1 ⊢
    linear_combination F y₀ * h2 - h1
  let c₁ : ℂ := -(G y₀ - G (σ y₀)) / F y₀
  let c₂ : ℂ := -F (σ y₀) / F y₀
  have hα_form : ∀ x : S, α x = c₁ * F x + c₂ * G x := by
    intro x
    have h := h7 x y₀
    dsimp [c₁, c₂]
    field_simp [hy₀]
    linear_combination h
  have h8 : ∀ y : S, F (σ y) = -c₂ * F y ∧ G (σ y) = G y + c₁ * F y := by
    intro y
    have h := hlin0 (G y - G (σ y) + c₁ * F y) (c₂ * F y + F (σ y))
      (fun x ↦ by
        have hx := h7 x y
        rw [hα_form x] at hx
        linear_combination hx)
    exact ⟨by linear_combination h.2, by linear_combination -h.1⟩
  have hc2_sq : c₂ ^ 2 = 1 := by
    have h := (h8 (σ y₀)).1
    rw [hσ y₀, (h8 y₀).1] at h
    have hmul : (c₂ ^ 2 - 1) * F y₀ = 0 := by linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hy₀)
  have hc1_c2 : c₁ * (1 - c₂) = 0 := by
    have h := (h8 (σ y₀)).2
    rw [hσ y₀, (h8 y₀).2, (h8 y₀).1] at h
    have hmul : c₁ * (1 - c₂) * F y₀ = 0 := by linear_combination -h
    exact (mul_eq_zero.mp hmul).resolve_right hy₀
  have hc2_cases : c₂ = 1 ∨ c₂ = -1 := by
    have : (c₂ - 1) * (c₂ + 1) = 0 := by linear_combination hc2_sq
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  rcases hc2_cases with hc2 | hc2
  · -- Case A: c₂ = 1, so F (σ y) = -F y and G (σ y) = G y + c₁ * F y
    have hFσ : ∀ y : S, F (σ y) = -F y := fun y ↦ by
      have := (h8 y).1
      rw [hc2] at this
      linear_combination this
    have hGσ : ∀ y : S, G (σ y) = G y + c₁ * F y := fun y ↦ (h8 y).2
    have hα : ∀ x : S, α x = c₁ * F x + G x := fun x ↦ by
      have := hα_form x
      rw [hc2] at this
      linear_combination this
    have hF_add_law : ∀ x z : S,
        F (x * z) = F x * G z + G x * F z + c₁ * F x * F z := by
      intro x z
      rw [hF_mul x z, hα x]
      ring
    have hβ_symm : ∀ x z : S, β (σ z) * F x = -β x * F z := by
      intro x z
      have h1 := hG_shift x (σ z)
      rw [hσ z, hα (σ z), hGσ z, hFσ z] at h1
      have h2 := hG_mul x z
      dsimp [β] at h1 h2 ⊢
      field_simp [hy₀] at h1 h2 ⊢
      linear_combination h2 - h1
    let d : ℂ := -β y₀ / F y₀
    have hβ_form : ∀ z : S, β z = -d * F z := by
      intro z
      have h := hβ_symm y₀ (σ z)
      rw [hσ z, hFσ z] at h
      dsimp [d, β] at h ⊢
      field_simp [hy₀] at h ⊢
      linear_combination h
    have hG_mul_law : ∀ x z : S, G (x * z) = G x * G z + d * F x * F z := by
      intro x z
      rw [hG_mul x z, hβ_form x]
      ring
    obtain ⟨μ₁, μ₂, hμ_sum, _, hμ_quad⟩ := complex_exists_quad_root c₁ d
    have hμ₁_sq : d + μ₁ * c₁ = μ₁ ^ 2 := by
      have := hμ_quad μ₁ (by simp)
      linear_combination -this
    have hμ₂_sq : d + μ₂ * c₁ = μ₂ ^ 2 := by
      have := hμ_quad μ₂ (by simp)
      linear_combination -this
    let χ₁ : S →ₙ* ℂ := {
      toFun := fun x ↦ G x + μ₁ * F x
      map_mul' := fun x z ↦ by
        rw [hG_mul_law x z, hF_add_law x z]
        calc
          G x * G z + d * F x * F z + μ₁ * (F x * G z + G x * F z + c₁ * F x * F z)
              = G x * G z + μ₁ * (F x * G z + G x * F z) + (d + μ₁ * c₁) * F x * F z := by ring
          _ = G x * G z + μ₁ * (F x * G z + G x * F z) + μ₁ ^ 2 * F x * F z := by rw [hμ₁_sq]
          _ = (G x + μ₁ * F x) * (G z + μ₁ * F z) := by ring
    }
    let χ₂ : S →ₙ* ℂ := {
      toFun := fun x ↦ G x + μ₂ * F x
      map_mul' := fun x z ↦ by
        rw [hG_mul_law x z, hF_add_law x z]
        calc
          G x * G z + d * F x * F z + μ₂ * (F x * G z + G x * F z + c₁ * F x * F z)
              = G x * G z + μ₂ * (F x * G z + G x * F z) + (d + μ₂ * c₁) * F x * F z := by ring
          _ = G x * G z + μ₂ * (F x * G z + G x * F z) + μ₂ ^ 2 * F x * F z := by rw [hμ₂_sq]
          _ = (G x + μ₂ * F x) * (G z + μ₂ * F z) := by ring
    }
    have hχ₁_exp : IsExponential χ₁ := by
      by_contra h0
      simp only [isExponential_iff, not_exists, not_not] at h0
      have := hlin0 μ₁ 1 (fun x ↦ by
        have := h0 x
        change G x + μ₁ * F x = 0 at this
        linear_combination this)
      exact one_ne_zero this.2
    have hχ₁σ : ∀ x : S, χ₁ (σ x) = χ₂ x := by
      intro x
      change G (σ x) + μ₁ * F (σ x) = G x + μ₂ * F x
      rw [hGσ x, hFσ x]
      have hμ₂ : μ₂ = c₁ - μ₁ := by linear_combination hμ_sum
      rw [hμ₂]
      ring
    by_cases hμ_eq : μ₁ = μ₂
    · -- Subcase A2: μ₁ = μ₂ = c₁ / 2, giving Family (ii)
      subst hμ_eq
      have hc₁_eq : c₁ = 2 * μ₁ := by linear_combination -hμ_sum
      have hχ₁_inv : ∀ x : S, χ₁ (σ x) = χ₁ x := hχ₁σ
      have hF_sineAdd : ∀ x z : S, F (x * z) = F x * χ₁ z + χ₁ x * F z := by
        intro x z
        change F (x * z) = F x * (G z + μ₁ * F z) + (G x + μ₁ * F x) * F z
        rw [hF_add_law x z, hc₁_eq]
        ring
      obtain ⟨A, ρ, hdata, hFeq⟩ := ebanksPsi_of_sineAddition hχ₁_exp hF_sineAdd
      refine Or.inr ⟨-μ₁, χ₁, A, ρ, hdata, ?_, hχ₁_inv, ?_, ?_, fun x ↦ congr_fun hFeq x, ?_⟩
      · intro h0
        rw [hFeq, h0] at hy₀
        exact hy₀ rfl
      · intro x hx
        have h1 := hFσ x
        rw [hFeq, ebanksPsi_of_not_mem_nullSpace (mulEquiv_mem_compl_nullSpace hχ₁_inv hx),
          ebanksPsi_of_not_mem_nullSpace hx, hχ₁_inv x] at h1
        have hmul : (A (σ x) + A x) * χ₁ x = 0 := by linear_combination h1
        exact add_eq_zero_iff_eq_neg.mp ((mul_eq_zero.mp hmul).resolve_right hx)
      · intro x hx
        have h1 := hFσ x
        rw [hFeq, ebanksPsi_of_mem_ebanksPrimeSet (mulEquiv_mem_ebanksPrimeSet hσ hχ₁_inv hx),
          ebanksPsi_of_mem_ebanksPrimeSet hx] at h1
        exact h1
      · intro x
        rw [← hFeq]
        change G x = (G x + μ₁ * F x) + -μ₁ * F x
        ring
    · -- Subcase A1: μ₁ ≠ μ₂, giving Family (i)
      have hdiff_ne : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hμ_eq
      refine Or.inl ⟨1 / (μ₁ - μ₂), -(μ₁ + μ₂) / (μ₁ - μ₂), χ₁, one_div_ne_zero hdiff_ne,
        hχ₁_exp, ?_, ?_, ?_⟩
      · by_contra! hall
        have hlin : ∀ x : S, (μ₁ - μ₂) * F x + 0 * G x = 0 := fun x ↦ by
          have := hall x
          rw [hχ₁σ x] at this
          change G x + μ₂ * F x = G x + μ₁ * F x at this
          linear_combination -(1 : ℂ) * this
        exact hdiff_ne (hlin0 (μ₁ - μ₂) 0 hlin).1
      · intro x
        rw [hχ₁σ x]
        change F x = 1 / (μ₁ - μ₂) * ((G x + μ₁ * F x) - (G x + μ₂ * F x))
        field_simp [hdiff_ne]
        ring
      · intro x
        rw [hχ₁σ x]
        change G x = ((G x + μ₁ * F x) + (G x + μ₂ * F x)) / 2 +
          -(μ₁ + μ₂) / (μ₁ - μ₂) * ((G x + μ₁ * F x) - (G x + μ₂ * F x)) / 2
        field_simp [hdiff_ne]
        ring
  · -- Case B: c₂ = -1, impossible by linear independence of F and G
    exfalso
    have hc1_zero : c₁ = 0 := by
      have : c₁ * (1 - (-1 : ℂ)) = 0 := by
        rw [← hc2]
        exact hc1_c2
      linear_combination (1 / 2 : ℂ) * this
    have hFσ : ∀ y : S, F (σ y) = F y := fun y ↦ by
      have := (h8 y).1
      rw [hc2] at this
      linear_combination this
    have hGσ : ∀ y : S, G (σ y) = G y := fun y ↦ by
      have := (h8 y).2
      rw [hc1_zero] at this
      linear_combination this
    have hα : ∀ x : S, α x = -G x := fun x ↦ by
      have := hα_form x
      rw [hc1_zero, hc2] at this
      linear_combination this
    have hβ_symm : ∀ x z : S, 2 * G x * G z = β x * F z + β z * F x := by
      intro x z
      have h1 := hG_shift x z
      rw [hα z] at h1
      have h2 := hG_mul x (σ z)
      rw [hGσ z, hFσ z] at h2
      linear_combination h1 - h2
    let p : ℂ := 2 * G y₀ / F y₀
    let q : ℂ := -β y₀ / F y₀
    have hβ_form : ∀ x : S, β x = p * G x + q * F x := by
      intro x
      have h := hβ_symm x y₀
      dsimp [p, q]
      field_simp [hy₀]
      linear_combination -h
    have hquad : ∀ x z : S,
        (-p * G z - 2 * q * F z) * F x + (2 * G z - p * F z) * G x = 0 := by
      intro x z
      have h := hβ_symm x z
      rw [hβ_form x, hβ_form z] at h
      linear_combination h
    have hcoeff_y₀ := hlin0 (-p * G y₀ - 2 * q * F y₀) (2 * G y₀ - p * F y₀) (fun x ↦ hquad x y₀)
    have hGy₀ : G y₀ = p / 2 * F y₀ := by
      have : 2 * G y₀ - p * F y₀ = 0 := hcoeff_y₀.2
      linear_combination (1 / 2 : ℂ) * this
    have hq_val : q = -p ^ 2 / 4 := by
      have h2 : -p * G y₀ - 2 * q * F y₀ = 0 := hcoeff_y₀.1
      rw [hGy₀] at h2
      have hmul : (q + p ^ 2 / 4) * F y₀ = 0 := by linear_combination -(1 / 2 : ℂ) * h2
      have hadd0 : q + p ^ 2 / 4 = 0 := (mul_eq_zero.mp hmul).resolve_right hy₀
      linear_combination hadd0
    have hdep : ∀ x : S, G x = p / 2 * F x := by
      intro x
      have hx := hquad x x
      rw [hq_val] at hx
      have hsq : (G x - p / 2 * F x) ^ 2 = 0 := by linear_combination (1 / 2 : ℂ) * hx
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have : (1 : ℂ) = 0 := (hlin0 (-p / 2) 1 (fun x ↦ by
      rw [hdep x]
      ring)).2
    exact one_ne_zero this

end SineSubtractionClassification

section Continuity

variable {S : Type*} [Semigroup S] [TopologicalSpace S] [ContinuousMul S]

/-- If `F = b * (χ - χ ∘ σ)` is continuous on a topological semigroup `S` with `b ≠ 0`,
`χ : S →ₙ* ℂ` multiplicative, and `χ ∘ σ ≠ χ`, then both `χ` and `χ ∘ σ` are continuous. -/
theorem continuous_of_sineSubtraction_family_one {σ : S ≃* S} {b : ℂ} (hb : b ≠ 0)
    {χ : S →ₙ* ℂ} (hχσ : ∃ y₀ : S, χ (σ y₀) ≠ χ y₀) {F : S → ℂ}
    (hF_cont : Continuous F) (hF_eq : ∀ x : S, F x = b * (χ x - χ (σ x))) :
    Continuous χ ∧ Continuous (fun x ↦ χ (σ x)) := by
  obtain ⟨y₀, hy₀⟩ := hχσ
  let Δ : ℂ := b ^ 2 * (χ (σ y₀) - χ y₀)
  have hΔ : Δ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hb) (sub_ne_zero.mpr hy₀)
  have hχ_formula : ∀ x : S,
      χ x = (b * χ (σ y₀) * F x - b * F (x * y₀)) / Δ := by
    intro x
    have h1 := hF_eq x
    have h2 := hF_eq (x * y₀)
    rw [χ.map_mul x y₀, σ.map_mul x y₀, χ.map_mul (σ x) (σ y₀)] at h2
    dsimp [Δ]
    field_simp [hΔ]
    linear_combination h2 - χ (σ y₀) * h1
  have hχσ_formula : ∀ x : S,
      χ (σ x) = (b * χ y₀ * F x - b * F (x * y₀)) / Δ := by
    intro x
    have h1 := hF_eq x
    have h2 := hF_eq (x * y₀)
    rw [χ.map_mul x y₀, σ.map_mul x y₀, χ.map_mul (σ x) (σ y₀)] at h2
    dsimp [Δ]
    field_simp [hΔ]
    linear_combination h2 - χ y₀ * h1
  have hFy₀ : Continuous (fun x : S ↦ F (x * y₀)) :=
    hF_cont.comp (continuous_id.mul continuous_const)
  refine ⟨?_, ?_⟩
  · rw [show (χ : S → ℂ) = fun x ↦ (b * χ (σ y₀) * F x - b * F (x * y₀)) / Δ from
      funext hχ_formula]
    exact ((continuous_const.mul hF_cont).sub (continuous_const.mul hFy₀)).div_const Δ
  · rw [show (fun x : S ↦ χ (σ x)) = fun x ↦ (b * χ y₀ * F x - b * F (x * y₀)) / Δ from
      funext hχσ_formula]
    exact ((continuous_const.mul hF_cont).sub (continuous_const.mul hFy₀)).div_const Δ

omit [ContinuousMul S] in
/-- If `χ` and `ebanksPsi χ A ρ` are continuous on a topological semigroup `S` with `χ ∘ σ = χ`,
then `χ ∘ σ`, `A` on `(nullSpace χ)ᶜ`, and `ρ` on `ebanksPrimeSet χ` are continuous. -/
theorem continuous_of_ebanksPsi {σ : S ≃* S} {χ : S →ₙ* ℂ} {A ρ : S → ℂ}
    (hχσ : ∀ x : S, χ (σ x) = χ x) (hχ_cont : Continuous χ)
    (hΨ_cont : Continuous (ebanksPsi χ A ρ)) :
    Continuous (fun x ↦ χ (σ x)) ∧
      ContinuousOn A (nullSpace χ)ᶜ ∧
      ContinuousOn ρ (ebanksPrimeSet χ) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hχσ] using hχ_cont
  · have hA_eq : Set.EqOn A (fun x ↦ ebanksPsi χ A ρ x / χ x) (nullSpace χ)ᶜ := by
      intro x hx
      dsimp only
      rw [ebanksPsi_of_not_mem_nullSpace hx, mul_div_cancel_right₀ _ hx]
    exact (hΨ_cont.continuousOn.div hχ_cont.continuousOn (fun _ hx ↦ hx)).congr hA_eq
  · have hρ_eq : Set.EqOn ρ (ebanksPsi χ A ρ) (ebanksPrimeSet χ) :=
      fun _ hx ↦ (ebanksPsi_of_mem_ebanksPrimeSet hx).symm
    exact hΨ_cont.continuousOn.congr hρ_eq

end Continuity

end SemigroupFunctionalEquation
