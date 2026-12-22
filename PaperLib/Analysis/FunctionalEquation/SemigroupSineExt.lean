module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import PaperLib.Analysis.FunctionalEquation.SemigroupCharacter

/-!
# Semigroup Characters, Additive Maps, and Sine Addition Laws

This module develops foundational algebraic theory for functional equations on semigroups `S`
taking values in a field or domain `K` (typically `K = ℂ`), without requiring an identity element:

1. **Dedekind independence for semigroup multiplicative maps (`MulHom.linearIndepOn_ne_zero`)**:
   nonzero multiplicative homomorphisms `S →ₙ* L` into an integral domain `L` are linearly
   independent, giving weighted finite-sum coefficient uniqueness (`MulHom.sum_smul_apply_eq_iff`,
   `MulHom.sum_smul_apply_eq_zero_iff`) and two-character independence
   (`MulHom.smul_add_smul_eq_zero_iff`, `MulHom.smul_add_smul_eq_iff`). Unlike monoid
   homomorphisms, the zero homomorphism `0 : S →ₙ* L` can exist on any semigroup and must be
   excluded (`MulHom.not_linearIndependent_with_zero`).
2. **Semigroup structural predicates and involutive splitting**:
   `FunctionalEquation.IsMultiplicative`, `FunctionalEquation.IsAdditive`,
   `FunctionalEquation.IsCentral`, `FunctionalEquation.IsAbelian`,
   `FunctionalEquation.IsSpecialSineAddition`, `FunctionalEquation.evenPart`, and
   `FunctionalEquation.oddPart`, together with closure and invariance lemmas.
3. **Separation, proportionality, and linear-dependence lemmas**:
   Stetkær's cross-symmetry vanishing lemma
   `FunctionalEquation.eq_zero_or_eq_zero_of_mul_add_mul_comm_eq_zero`, proportionality lemmas, and
   `FunctionalEquation.exists_nontrivial_linear_comb_eq_zero_of_apply_mul_eq_sub` for
   `F (x * y) = F x * G y - F y * G x`.
4. **General semigroup sine addition and odd sine subtraction laws**:
   complete two-way classifications (`FunctionalEquation.sineAddition_classification` and
   `FunctionalEquation.odd_sineSubtraction_classification`) and abelianness of nonzero solutions.

## Main declarations

- `MulHom.linearIndepOn_ne_zero`, `MulHom.sum_smul_apply_eq_iff`,
  `MulHom.sum_smul_apply_eq_zero_iff`, `MulHom.smul_add_smul_eq_zero_iff`,
  `MulHom.smul_add_smul_eq_iff`, `MulHom.add_comp_involutive_ne_zero`,
  `MulHom.not_linearIndependent_with_zero`
- `FunctionalEquation.IsMultiplicative`, `FunctionalEquation.IsAdditive`,
  `FunctionalEquation.IsCentral`, `FunctionalEquation.IsAbelian`,
  `FunctionalEquation.IsSpecialSineAddition`, `FunctionalEquation.evenPart`,
  `FunctionalEquation.oddPart`
- `FunctionalEquation.eq_zero_or_eq_zero_of_mul_add_mul_comm_eq_zero`,
  `FunctionalEquation.exists_fun_eq_smul_of_bilinear_mul_eq`,
  `FunctionalEquation.exists_eq_smul_of_mul_eq_mul`,
  `FunctionalEquation.exists_nontrivial_linear_comb_eq_zero_of_apply_mul_eq_sub`,
  `FunctionalEquation.not_linearIndependent_pair_of_apply_mul_eq_sub`
- `FunctionalEquation.sineAddition_classification`, `FunctionalEquation.sineAddition_abelian`,
  `FunctionalEquation.odd_sineSubtraction_classification`,
  `FunctionalEquation.odd_sineSubtraction_abelian`

## References

* Youssef Aserrar, Elhoucien Elqorachi, *Kannappan-Wilson and Van Vleck-Wilson functional
  equations on semigroups*, arXiv:2405.03835 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace MulHom

/-- The zero multiplicative homomorphism from any magma `S` into a ring `L`. -/
private def zeroHom (S L : Type*) [Mul S] [NonUnitalNonAssocSemiring L] : S →ₙ* L where
  toFun := fun _ ↦ 0
  map_mul' := fun _ _ ↦ (zero_mul 0).symm

section Domain

variable {S L : Type*} [Mul S] [CommRing L] [IsDomain L]

/-- **Dedekind's linear independence of characters for semigroups**: the set of nonzero
multiplicative homomorphisms `S →ₙ* L` into an integral domain `L` is `L`-linearly independent
inside `S → L`. -/
theorem linearIndepOn_ne_zero :
    LinearIndepOn L (fun f : S →ₙ* L ↦ (f : S → L)) { f : S →ₙ* L | ∃ x : S, f x ≠ 0 } :=
  linearIndependent_of_ne_zero Subtype.val_injective fun f ↦ Function.ne_iff.mpr f.property

/-- Over an integral domain `L`, two `L`-weighted sums over a finite set `s` of nonzero
multiplicative homomorphisms `S →ₙ* L` agree pointwise if and only if their coefficients agree on
every `f ∈ s`. -/
theorem sum_smul_apply_eq_iff {s : Finset (S →ₙ* L)} {c d : (S →ₙ* L) → L}
    (hs : ∀ f ∈ s, ∃ x : S, f x ≠ 0) :
    (∀ x, ∑ f ∈ s, c f * f x = ∑ f ∈ s, d f * f x) ↔ ∀ f ∈ s, c f = d f := by
  refine ⟨fun h f hf ↦ ?_, fun h x ↦ Finset.sum_congr rfl fun f hf ↦ by rw [h f hf]⟩
  have hsub : ∀ f ∈ s, (c - d) f = 0 := by
    refine (linearIndepOn_iff'.mp (linearIndepOn_ne_zero (S := S) (L := L)))
      s (c - d) (fun f hf ↦ hs f hf) ?_
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, sub_smul, smul_eq_mul,
      Finset.sum_sub_distrib, Pi.zero_apply, sub_eq_zero]
    exact h x
  exact sub_eq_zero.mp (hsub f hf)

/-- A finite `L`-linear combination of nonzero multiplicative homomorphisms `S →ₙ* L` into a
domain `L` vanishes pointwise on `S` if and only if every coefficient vanishes on `s`. -/
theorem sum_smul_apply_eq_zero_iff {s : Finset (S →ₙ* L)} {c : (S →ₙ* L) → L}
    (hs : ∀ f ∈ s, ∃ x : S, f x ≠ 0) :
    (∀ x, ∑ f ∈ s, c f * f x = 0) ↔ ∀ f ∈ s, c f = 0 := by
  simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] using
    (sum_smul_apply_eq_iff (S := S) (L := L) (s := s) (c := c) (d := 0) hs)

/-- Two distinct nonzero multiplicative homomorphisms `χ₁, χ₂ : S →ₙ* L` into a domain `L` satisfy
`∀ x, a * χ₁ x + b * χ₂ x = 0` if and only if `a = 0` and `b = 0`. -/
theorem smul_add_smul_eq_zero_iff {χ₁ χ₂ : S →ₙ* L} (hne : χ₁ ≠ χ₂)
    (h₁ : ∃ x, χ₁ x ≠ 0) (h₂ : ∃ x, χ₂ x ≠ 0) {a b : L} :
    (∀ x, a * χ₁ x + b * χ₂ x = 0) ↔ a = 0 ∧ b = 0 :=
  ⟨fun h ↦ MulHom.eq_zero_of_add_mul_eq_zero (Function.ne_iff.mpr h₁) (Function.ne_iff.mpr h₂)
      hne h,
    fun ⟨ha, hb⟩ x ↦ by simp [ha, hb]⟩

/-- Two distinct nonzero multiplicative homomorphisms `χ₁, χ₂ : S →ₙ* L` into a domain `L` satisfy
`∀ x, a₁ * χ₁ x + b₁ * χ₂ x = a₂ * χ₁ x + b₂ * χ₂ x` if and only if `a₁ = a₂` and `b₁ = b₂`. -/
theorem smul_add_smul_eq_iff {χ₁ χ₂ : S →ₙ* L} (hne : χ₁ ≠ χ₂)
    (h₁ : ∃ x, χ₁ x ≠ 0) (h₂ : ∃ x, χ₂ x ≠ 0) {a₁ b₁ a₂ b₂ : L} :
    (∀ x, a₁ * χ₁ x + b₁ * χ₂ x = a₂ * χ₁ x + b₂ * χ₂ x) ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  have hsub :
      (∀ x, a₁ * χ₁ x + b₁ * χ₂ x = a₂ * χ₁ x + b₂ * χ₂ x) ↔
        ∀ x, (a₁ - a₂) * χ₁ x + (b₁ - b₂) * χ₂ x = 0 :=
    forall_congr' fun x ↦ by
      rw [← sub_eq_zero]
      exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  rw [hsub, smul_add_smul_eq_zero_iff hne h₁ h₂, sub_eq_zero, sub_eq_zero]

/-- If `(2 : L) ≠ 0` in a domain `L` and `χ : S →ₙ* L` is nonzero, then for any multiplicative
endomorphism `σ : S →ₙ* S` the sum `x ↦ χ x + χ (σ x)` cannot vanish identically on `S`. -/
theorem add_comp_involutive_ne_zero (h2 : (2 : L) ≠ 0) {σ : S →ₙ* S} {χ : S →ₙ* L}
    (hχ : ∃ x, χ x ≠ 0) : ∃ x : S, χ x + χ (σ x) ≠ 0 := by
  obtain ⟨x, hx⟩ := hχ
  by_contra! hall
  have hneg : ∀ y, χ (σ y) = -χ y := fun y ↦ eq_neg_of_add_eq_zero_right (hall y)
  have h1 : χ (σ (x * x)) = -(χ x * χ x) := by rw [hneg (x * x), map_mul χ]
  have h2sq : χ (σ (x * x)) = χ x * χ x := by rw [map_mul σ, map_mul χ, hneg x, neg_mul_neg]
  have h2eq : (2 : L) * (χ x * χ x) = 0 := by
    have : χ x * χ x + χ x * χ x = 0 := by linear_combination h2sq.symm - h1.symm
    simpa [two_mul] using this
  rcases mul_eq_zero.mp h2eq with h2z | hxx
  · exact h2 h2z
  · rcases mul_eq_zero.mp hxx with hx0 | hx0 <;> exact hx hx0

end Domain

/-- Sharpness witness showing why zero maps must be excluded in `MulHom.linearIndepOn_ne_zero`:
including the zero multiplicative homomorphism `0 : ZMod 2 →ₙ* ℂ` destroys linear independence. -/
theorem not_linearIndependent_with_zero :
    ¬ LinearIndependent ℂ (fun f : ZMod 2 →ₙ* ℂ ↦ (f : ZMod 2 → ℂ)) := by
  intro hli
  have hz : (1 : ℂ) • ((zeroHom (ZMod 2) ℂ : ZMod 2 →ₙ* ℂ) : ZMod 2 → ℂ) = 0 := by
    ext x
    simp [zeroHom]
  have h0 : (1 : ℂ) = 0 := (linearIndependent_iff.mp hli) (Finsupp.single _ 1) (by simpa using hz)
    |> fun h ↦ by simpa using DFunLike.congr_fun h (zeroHom (ZMod 2) ℂ)
  exact one_ne_zero h0

end MulHom

namespace FunctionalEquation

section Predicates

/-- A function `f : S → K` is **multiplicative** if `f (x * y) = f x * f y` for all `x, y : S`. -/
@[expose] def IsMultiplicative {S K : Type*} [Mul S] [Mul K] (f : S → K) : Prop :=
  Semigroup.IsMultiplicative f

/-- Definitional unfolding of `FunctionalEquation.IsMultiplicative`. -/
theorem isMultiplicative_def {S K : Type*} [Mul S] [Mul K] (f : S → K) :
    IsMultiplicative f = ∀ x y : S, f (x * y) = f x * f y :=
  rfl

/-- Simp characterization of `FunctionalEquation.IsMultiplicative`. -/
@[simp, grind =]
theorem isMultiplicative_iff {S K : Type*} [Mul S] [Mul K] (f : S → K) :
    IsMultiplicative f ↔ ∀ x y : S, f (x * y) = f x * f y :=
  Iff.rfl

/-- Bundles a multiplicative function `f : S → K` as a `MulHom` (`S →ₙ* K`). -/
@[expose] def IsMultiplicative.toMulHom {S K : Type*} [Mul S] [Mul K] {f : S → K}
    (hf : IsMultiplicative f) : S →ₙ* K :=
  Semigroup.IsMultiplicative.toMulHom hf

@[simp, grind =]
theorem IsMultiplicative.toMulHom_apply {S K : Type*} [Mul S] [Mul K] {f : S → K}
    (hf : IsMultiplicative f) (x : S) : hf.toMulHom x = f x :=
  rfl

/-- Any `χ : S →ₙ* K` is multiplicative in the sense of `FunctionalEquation.IsMultiplicative`. -/
theorem isMultiplicative_mulHom {S K : Type*} [Mul S] [Mul K] (χ : S →ₙ* K) :
    IsMultiplicative χ :=
  Semigroup.isMultiplicative_mulHom χ

/-- The zero function is multiplicative when `0 * 0 = 0`. -/
theorem isMultiplicative_zero {S K : Type*} [Mul S] [MulZeroClass K] :
    IsMultiplicative (fun _ : S ↦ (0 : K)) :=
  Semigroup.isMultiplicative_zero S K

/-- The constant function `1` is multiplicative when `1 * 1 = 1`. -/
theorem isMultiplicative_one {S K : Type*} [Mul S] [MulOneClass K] :
    IsMultiplicative (fun _ : S ↦ (1 : K)) :=
  Semigroup.isMultiplicative_one S K

/-- Precomposing a multiplicative map with a magma homomorphism yields a multiplicative map. -/
theorem IsMultiplicative.comp_mulHom {S T K : Type*} [Mul S] [Mul T] [Mul K]
    {f : T → K} (hf : IsMultiplicative f) (σ : S →ₙ* T) :
    IsMultiplicative (fun x ↦ f (σ x)) :=
  Semigroup.IsMultiplicative.comp_mulHom hf σ

/-- A function `f : S → K` is **additive** if `f (x * y) = f x + f y` for all `x, y : S`. -/
@[expose] def IsAdditive {S K : Type*} [Mul S] [Add K] (f : S → K) : Prop :=
  Semigroup.IsAdditive f

/-- Definitional unfolding of `FunctionalEquation.IsAdditive`. -/
theorem isAdditive_def {S K : Type*} [Mul S] [Add K] (f : S → K) :
    IsAdditive f = ∀ x y : S, f (x * y) = f x + f y :=
  rfl

/-- Simp characterization of `FunctionalEquation.IsAdditive`. -/
@[simp, grind =]
theorem isAdditive_iff {S K : Type*} [Mul S] [Add K] (f : S → K) :
    IsAdditive f ↔ ∀ x y : S, f (x * y) = f x + f y :=
  Iff.rfl

/-- The identically zero function is additive. -/
theorem isAdditive_zero {S K : Type*} [Mul S] [AddZeroClass K] :
    IsAdditive (fun _ : S ↦ (0 : K)) :=
  Semigroup.isAdditive_zero

/-- Scalar multiples of additive maps are additive. -/
theorem IsAdditive.smul {S K : Type*} [Mul S] [NonUnitalNonAssocSemiring K]
    {f : S → K} (hf : IsAdditive f) (c : K) : IsAdditive (fun x ↦ c * f x) :=
  fun x y ↦ by dsimp only; rw [hf, mul_add]

/-- Precomposing an additive map with a magma homomorphism yields an additive map. -/
theorem IsAdditive.comp_mulHom {S T K : Type*} [Mul S] [Mul T] [Add K]
    {f : T → K} (hf : IsAdditive f) (σ : S →ₙ* T) :
    IsAdditive (fun x ↦ f (σ x)) :=
  Semigroup.IsAdditive.comp_mulHom hf σ

/-- A function `f : S → K` is **central** if `f (x * y) = f (y * x)` for all `x, y : S`. -/
@[expose] def IsCentral {S K : Type*} [Mul S] (f : S → K) : Prop :=
  Semigroup.IsCentral f

/-- Definitional unfolding of `FunctionalEquation.IsCentral`. -/
theorem isCentral_def {S K : Type*} [Mul S] (f : S → K) :
    IsCentral f = ∀ x y : S, f (x * y) = f (y * x) :=
  rfl

/-- Simp characterization of `FunctionalEquation.IsCentral`. -/
@[simp, grind =]
theorem isCentral_iff {S K : Type*} [Mul S] (f : S → K) :
    IsCentral f ↔ ∀ x y : S, f (x * y) = f (y * x) :=
  Iff.rfl

/-- Constant functions are central. -/
theorem isCentral_const {S K : Type*} [Mul S] (c : K) : IsCentral (fun _ : S ↦ c) :=
  Semigroup.isCentral_const c

/-- Multiplicative functions into a commutative magma are central. -/
theorem IsCentral.of_isMultiplicative {S K : Type*} [Mul S] [CommMagma K]
    {f : S → K} (hf : IsMultiplicative f) : IsCentral f :=
  Semigroup.IsMultiplicative.isCentral hf

/-- Additive functions into an additive commutative magma are central. -/
theorem IsCentral.of_isAdditive {S K : Type*} [Mul S] [AddCommMagma K]
    {f : S → K} (hf : IsAdditive f) : IsCentral f :=
  Semigroup.IsAdditive.isCentral hf

/-- Sums of central functions are central. -/
theorem IsCentral.add {S K : Type*} [Mul S] [Add K] {f g : S → K}
    (hf : IsCentral f) (hg : IsCentral g) : IsCentral (fun x ↦ f x + g x) :=
  Semigroup.IsCentral.add hf hg

/-- Scalar multiples of central functions are central. -/
theorem IsCentral.smul {α S K : Type*} [Mul S] [SMul α K] {f : S → K}
    (hf : IsCentral f) (c : α) : IsCentral (fun x ↦ c • f x) :=
  Semigroup.IsCentral.smul c hf

/-- Precomposing a central map with a magma homomorphism yields a central map. -/
theorem IsCentral.comp_mulHom {S T K : Type*} [Mul S] [Mul T] {f : T → K}
    (hf : IsCentral f) (σ : S →ₙ* T) : IsCentral (fun x ↦ f (σ x)) :=
  Semigroup.IsCentral.comp_mulHom hf σ

/-- A function `f : S → K` is **abelian** if it is central and satisfies Kannappan's condition
`f (x * y * z) = f (x * z * y)` for all `x, y, z : S`. -/
@[expose] def IsAbelian {S K : Type*} [Mul S] (f : S → K) : Prop :=
  Semigroup.IsAbelian f

/-- Definitional unfolding of `FunctionalEquation.IsAbelian`. -/
theorem isAbelian_def {S K : Type*} [Mul S] (f : S → K) :
    IsAbelian f = (IsCentral f ∧ ∀ x y z : S, f (x * y * z) = f (x * z * y)) :=
  rfl

/-- Simp characterization of `FunctionalEquation.IsAbelian`. -/
@[simp, grind =]
theorem isAbelian_iff {S K : Type*} [Mul S] (f : S → K) :
    IsAbelian f ↔ IsCentral f ∧ ∀ x y z : S, f (x * y * z) = f (x * z * y) :=
  Iff.rfl

/-- Constant functions are abelian. -/
theorem isAbelian_const {S K : Type*} [Mul S] (c : K) : IsAbelian (fun _ : S ↦ c) :=
  Semigroup.isAbelian_const c

/-- Multiplicative functions into a commutative semigroup are abelian. -/
theorem IsAbelian.of_isMultiplicative {S K : Type*} [Mul S] [CommSemigroup K]
    {f : S → K} (hf : IsMultiplicative f) : IsAbelian f :=
  Semigroup.IsMultiplicative.isAbelian hf

/-- Additive functions into an additive commutative semigroup are abelian. -/
theorem IsAbelian.of_isAdditive {S K : Type*} [Mul S] [AddCommSemigroup K]
    {f : S → K} (hf : IsAdditive f) : IsAbelian f :=
  Semigroup.IsAdditive.isAbelian hf

/-- Sums of abelian functions are abelian. -/
theorem IsAbelian.add {S K : Type*} [Mul S] [Add K] {f g : S → K}
    (hf : IsAbelian f) (hg : IsAbelian g) : IsAbelian (fun x ↦ f x + g x) :=
  Semigroup.IsAbelian.add hf hg

/-- Differences of abelian functions are abelian. -/
theorem IsAbelian.sub {S K : Type*} [Mul S] [Sub K] {f g : S → K}
    (hf : IsAbelian f) (hg : IsAbelian g) : IsAbelian (fun x ↦ f x - g x) :=
  Semigroup.IsAbelian.sub hf hg

/-- Negatives of abelian functions are abelian. -/
theorem IsAbelian.neg {S K : Type*} [Mul S] [Neg K] {f : S → K}
    (hf : IsAbelian f) : IsAbelian (fun x ↦ -f x) :=
  Semigroup.IsAbelian.neg hf

/-- Scalar multiples of abelian functions are abelian. -/
theorem IsAbelian.smul {α S K : Type*} [Mul S] [SMul α K] {f : S → K}
    (hf : IsAbelian f) (c : α) : IsAbelian (fun x ↦ c • f x) :=
  Semigroup.IsAbelian.smul c hf

/-- Precomposing an abelian map with a magma homomorphism yields an abelian map. -/
theorem IsAbelian.comp_mulHom {S T K : Type*} [Mul S] [Mul T] {f : T → K}
    (hf : IsAbelian f) (σ : S →ₙ* T) : IsAbelian (fun x ↦ f (σ x)) :=
  Semigroup.IsAbelian.comp_mulHom hf σ

/-- Pointwise post-composition preserves abelianness. -/
theorem IsAbelian.comp {S K L : Type*} [Mul S] {f : S → K} (hf : IsAbelian f) (h : K → L) :
    IsAbelian (h ∘ f) :=
  ⟨fun x y ↦ congrArg h (hf.1 x y), fun x y z ↦ congrArg h (hf.2 x y z)⟩

/-- A pair `(φ, χ)` satisfies the **special sine addition law** if
`φ (x * y) = φ x * χ y + φ y * χ x` for all `x, y : S`. -/
@[expose] def IsSpecialSineAddition {S K : Type*} [Mul S] [Add K] [Mul K] (φ χ : S → K) : Prop :=
  Semigroup.IsSineAddition φ χ

/-- Definitional unfolding of `FunctionalEquation.IsSpecialSineAddition`. -/
theorem isSpecialSineAddition_def {S K : Type*} [Mul S] [Add K] [Mul K] (φ χ : S → K) :
    IsSpecialSineAddition φ χ = ∀ x y : S, φ (x * y) = φ x * χ y + φ y * χ x :=
  rfl

/-- Simp characterization of `FunctionalEquation.IsSpecialSineAddition`. -/
@[simp, grind =]
theorem isSpecialSineAddition_iff {S K : Type*} [Mul S] [Add K] [Mul K] (φ χ : S → K) :
    IsSpecialSineAddition φ χ ↔ ∀ x y : S, φ (x * y) = φ x * χ y + φ y * χ x :=
  Iff.rfl

/-- The special sine addition law with `χ = 1` reduces to `FunctionalEquation.IsAdditive`. -/
theorem isSpecialSineAddition_const_one_iff_isAdditive {S K : Type*} [Mul S]
    [NonAssocSemiring K] (φ : S → K) :
    IsSpecialSineAddition φ (fun _ ↦ 1) ↔ IsAdditive φ := by
  simp only [isSpecialSineAddition_iff, isAdditive_iff, mul_one]

/-- Every solution `φ` of the special sine addition law relative to a multiplicative map `χ` into
a commutative semiring is abelian. -/
theorem IsSpecialSineAddition.isAbelian {S K : Type*} [Semigroup S] [CommSemiring K]
    {φ χ : S → K} (hφ : IsSpecialSineAddition φ χ) (hχ : IsMultiplicative χ) :
    IsAbelian φ := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [hφ, hφ, add_comm]
  · rw [hφ (x * y) z, hφ x y, hφ (x * z) y, hφ x z, hχ x y, hχ x z]
    ring

/-- The **even part** of `f : S → K` relative to `σ : S → S`, defined by
`(f x + f (σ x)) / 2`. -/
@[expose] def evenPart {S K : Type*} [Add K] [Div K] [OfNat K 2] (f : S → K) (σ : S → S)
    (x : S) : K :=
  Semigroup.involutionEvenPart σ f x

/-- Definitional unfolding of `FunctionalEquation.evenPart`. -/
theorem evenPart_def {S K : Type*} [Add K] [Div K] [OfNat K 2] (f : S → K) (σ : S → S) :
    evenPart f σ = fun x ↦ (f x + f (σ x)) / 2 :=
  rfl

/-- Simp evaluation of `FunctionalEquation.evenPart`. -/
@[simp, grind =]
theorem evenPart_apply {S K : Type*} [Add K] [Div K] [OfNat K 2] (f : S → K) (σ : S → S)
    (x : S) : evenPart f σ x = (f x + f (σ x)) / 2 :=
  rfl

/-- The **odd part** of `f : S → K` relative to `σ : S → S`, defined by
`(f x - f (σ x)) / 2`. -/
@[expose] def oddPart {S K : Type*} [Sub K] [Div K] [OfNat K 2] (f : S → K) (σ : S → S)
    (x : S) : K :=
  Semigroup.involutionOddPart σ f x

/-- Definitional unfolding of `FunctionalEquation.oddPart`. -/
theorem oddPart_def {S K : Type*} [Sub K] [Div K] [OfNat K 2] (f : S → K) (σ : S → S) :
    oddPart f σ = fun x ↦ (f x - f (σ x)) / 2 :=
  rfl

/-- Simp evaluation of `FunctionalEquation.oddPart`. -/
@[simp, grind =]
theorem oddPart_apply {S K : Type*} [Sub K] [Div K] [OfNat K 2] (f : S → K) (σ : S → S)
    (x : S) : oddPart f σ x = (f x - f (σ x)) / 2 :=
  rfl

/-- Reconstruction of `f` from its even and odd parts: `evenPart f σ x + oddPart f σ x = f x`. -/
theorem evenPart_add_oddPart {S K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (f : S → K) (σ : S → S)
    (x : S) : evenPart f σ x + oddPart f σ x = f x :=
  haveI : NeZero (2 : K) := ⟨h2⟩
  Semigroup.involutionEvenPart_add_involutionOddPart σ f x

/-- Involution evaluation from even and odd parts:
`evenPart f σ x - oddPart f σ x = f (σ x)`. -/
theorem evenPart_sub_oddPart {S K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (f : S → K) (σ : S → S)
    (x : S) : evenPart f σ x - oddPart f σ x = f (σ x) :=
  haveI : NeZero (2 : K) := ⟨h2⟩
  Semigroup.involutionEvenPart_sub_involutionOddPart σ f x

/-- When `σ` is an involution, `evenPart f σ` is invariant under `σ`. -/
theorem evenPart_comp_involutive {S K : Type*} [AddCommMonoid K] [Div K] [OfNat K 2]
    (f : S → K) {σ : S → S} (hσ : Function.Involutive σ) (x : S) :
    evenPart f σ (σ x) = evenPart f σ x :=
  Semigroup.isInvolutionEven_involutionEvenPart hσ f x

/-- When `σ` is an involution, `oddPart f σ` changes sign under `σ`. -/
theorem oddPart_comp_involutive {S K : Type*} [DivisionRing K]
    (f : S → K) {σ : S → S} (hσ : Function.Involutive σ) (x : S) :
    oddPart f σ (σ x) = -oddPart f σ x :=
  Semigroup.isInvolutionOdd_involutionOddPart hσ f x

/-- If an even function equals an odd function relative to `σ` in a field with `(2 : K) ≠ 0`,
both functions are identically zero. -/
theorem eq_zero_of_even_eq_odd {S K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {σ : S → S}
    {f g : S → K} (hf : ∀ x, f (σ x) = f x) (hg : ∀ x, g (σ x) = -g x)
    (heq : ∀ x, f x = g x) : f = 0 ∧ g = 0 := by
  have hf0 : f = 0 := funext fun x ↦ by
    have h1 := heq x
    have h2x := heq (σ x)
    rw [hf x, hg x] at h2x
    have hsum : (2 : K) * f x = 0 := by linear_combination h1 + h2x
    exact (mul_eq_zero.mp hsum).resolve_left h2
  have hg0 : g = 0 := funext fun x ↦ by rw [← heq x, hf0]
  exact ⟨hf0, hg0⟩

end Predicates

section SeparationAndLV

/-- Stetkær's symmetric bilinear separation lemma: in an integral domain `K` with `(2 : K) ≠ 0`,
if `f x * g y + f y * g x = 0` for all `x, y : α`, then `f = 0 ∨ g = 0`. -/
theorem eq_zero_or_eq_zero_of_mul_add_mul_comm_eq_zero {α K : Type*} [CommRing K] [IsDomain K]
    (h2 : (2 : K) ≠ 0) {f g : α → K} (h : ∀ x y : α, f x * g y + f y * g x = 0) :
    f = 0 ∨ g = 0 :=
  Semigroup.eq_zero_or_eq_zero_of_mul_add_mul_comm_eq_zero h2 h

/-- Bilinear proportionality lemma: if `f x * v y = g y * u x` for all `x : α`, `y : β` over a
field `K` and `g ≠ 0`, then `u` is a constant multiple of `f`. -/
theorem exists_fun_eq_smul_of_bilinear_mul_eq {α β K : Type*} [Field K]
    {f u : α → K} {g v : β → K} (hg : g ≠ 0) (h : ∀ x y, f x * v y = g y * u x) :
    ∃ c : K, ∀ x : α, u x = c * f x := by
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : β, g y₀ ≠ 0 := Function.ne_iff.mp hg
  refine ⟨v y₀ / g y₀, fun x ↦ ?_⟩
  have hx := h x y₀
  field_simp [hy₀]
  linear_combination -hx

/-- Symmetric proportionality lemma: if `f x * g y = g x * f y` for all `x, y : α` over a field
`K` and `f ≠ 0`, then `g` is a constant multiple of `f`. -/
theorem exists_eq_smul_of_mul_eq_mul {α K : Type*} [Field K]
    {f g : α → K} (hf : f ≠ 0) (h : ∀ x y : α, f x * g y = g x * f y) :
    ∃ c : K, ∀ x : α, g x = c * f x :=
  exists_fun_eq_smul_of_bilinear_mul_eq hf fun x y ↦ by rw [h x y, mul_comm]

/-- For a semigroup `S` and field `K` with `(2 : K) ≠ 0`, any solution `F, G : S → K` of
`F (x * y) = F x * G y - F y * G x` is linearly dependent: there exist constants `a, b : K`, not
both zero, such that `a * F x + b * G x = 0` for all `x : S`. -/
theorem exists_nontrivial_linear_comb_eq_zero_of_apply_mul_eq_sub {S K : Type*} [Semigroup S]
    [Field K] (h2 : (2 : K) ≠ 0) {F G : S → K}
    (hFG : ∀ x y : S, F (x * y) = F x * G y - F y * G x) :
    ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ x : S, a * F x + b * G x = 0 := by
  by_cases hF : F = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, fun x ↦ by simp [hF]⟩
  by_cases hG : G = 0
  · exact ⟨0, 1, Or.inr one_ne_zero, fun x ↦ by simp [hG]⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, F x₀ ≠ 0 := Function.ne_iff.mp hF
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : S, G y₀ ≠ 0 := Function.ne_iff.mp hG
  let A : S → K := fun y ↦ (G (x₀ * y) + G y * G x₀) / F x₀
  have hGmul : ∀ y z : S, G (y * z) = G y * G z - F z * A y := by
    intro y z
    have hassoc : F ((x₀ * y) * z) = F (x₀ * (y * z)) := congrArg F (mul_assoc x₀ y z)
    rw [hFG (x₀ * y) z, hFG x₀ y, hFG x₀ (y * z), hFG y z] at hassoc
    have hmul : F x₀ * (G y * G z - G (y * z)) = F z * (G (x₀ * y) + G y * G x₀) := by
      linear_combination hassoc
    have hdiv : G y * G z - G (y * z) = F z * A y := by
      dsimp only [A]
      field_simp [hx₀]
      linear_combination hmul
    linear_combination -hdiv
  have hsymm : ∀ x y : S, F x * A y + F y * A x = 2 * (G x * G y) := by
    intro x y
    have hassoc : F ((x * y) * x₀) = F (x * (y * x₀)) := congrArg F (mul_assoc x y x₀)
    rw [hFG (x * y) x₀, hFG x y, hFG x (y * x₀), hFG y x₀] at hassoc
    have h1 : F x * (G y * G x₀ - G (y * x₀)) = F x₀ * (G (x * y) + G y * G x) := by
      linear_combination hassoc
    rw [hGmul y x₀, hGmul x y] at h1
    have h2eq : F x₀ * (F x * A y + F y * A x) = F x₀ * (2 * (G x * G y)) := by
      linear_combination h1
    exact mul_left_cancel₀ hx₀ h2eq
  have hdiag : ∀ x : S, F x * A x = G x * G x := fun x ↦ by
    have h2d : (2 : K) * (F x * A x) = (2 : K) * (G x * G x) := by
      linear_combination hsymm x x
    exact mul_left_cancel₀ h2 h2d
  refine ⟨G y₀, -F y₀, Or.inl hy₀, fun x ↦ ?_⟩
  have hsq : (G y₀ * F x + (-F y₀) * G x) * (G y₀ * F x + (-F y₀) * G x) = 0 := by
    have hxy₀ := hsymm x y₀
    have hdx := hdiag x
    have hdy₀ := hdiag y₀
    linear_combination (F x * F y₀) * hxy₀ - (F y₀ ^ 2) * hdx - (F x ^ 2) * hdy₀
  exact mul_self_eq_zero.mp hsq

/-- `LinearIndependent` formulation of
`FunctionalEquation.exists_nontrivial_linear_comb_eq_zero_of_apply_mul_eq_sub`. -/
theorem not_linearIndependent_pair_of_apply_mul_eq_sub {S K : Type*} [Semigroup S]
    [Field K] (h2 : (2 : K) ≠ 0) {F G : S → K}
    (hFG : ∀ x y : S, F (x * y) = F x * G y - F y * G x) :
    ¬ LinearIndependent K (![F, G] : Fin 2 → S → K) := by
  intro hli
  rw [LinearIndependent.pair_iff] at hli
  obtain ⟨a, b, hab, hcomb⟩ :=
    exists_nontrivial_linear_comb_eq_zero_of_apply_mul_eq_sub h2 hFG
  obtain ⟨ha, hb⟩ := hli a b (funext fun x ↦ by simpa [smul_eq_mul] using hcomb x)
  exact hab.elim (fun h ↦ h ha) (fun h ↦ h hb)

end SeparationAndLV

section SineAddition

/-- **Classification of the general semigroup sine addition law**: over an algebraically closed
field `K` with `(2 : K) ≠ 0`, a nonzero function `g : S → K` and a function `H : S → K` satisfy
`g (x * y) = g x * H y + g y * H x` for all `x, y : S` if and only if either:
1. `H` is multiplicative (`IsMultiplicative H`) and `g` satisfies the special sine addition law
   relative to `H`; or
2. there exist distinct multiplicative maps `χ₁, χ₂ : S →ₙ* K` and `c ≠ 0` such that
   `g x = c * (χ₁ x - χ₂ x)` and `H x = (χ₁ x + χ₂ x) / 2`. -/
theorem sineAddition_classification {S K : Type*} [Semigroup S] [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) {g H : S → K} (hg_ne : g ≠ 0) :
    (∀ x y : S, g (x * y) = g x * H y + g y * H x) ↔
      (IsMultiplicative H ∧ IsSpecialSineAddition g H) ∨
      (∃ (χ₁ χ₂ : S →ₙ* K) (c : K), χ₁ ≠ χ₂ ∧ c ≠ 0 ∧
        (∀ x, g x = c * (χ₁ x - χ₂ x)) ∧ ∀ x, H x = (χ₁ x + χ₂ x) / 2) := by
  constructor
  · intro heq
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, g x₀ ≠ 0 := Function.ne_iff.mp hg_ne
    let ψ : S → K := fun y ↦ (H y * H x₀ - H (y * x₀)) / g x₀
    have hsep1 : ∀ x y : S, H x * H y - H (x * y) = g x * ψ y := by
      intro x y
      have hassoc : g ((x * y) * x₀) = g (x * (y * x₀)) := congrArg g (mul_assoc x y x₀)
      rw [heq (x * y) x₀, heq x y, heq x (y * x₀), heq y x₀] at hassoc
      have hmul : g x₀ * (H x * H y - H (x * y)) = g x * (H y * H x₀ - H (y * x₀)) := by
        linear_combination -hassoc
      dsimp only [ψ]
      field_simp [hx₀]
      linear_combination hmul
    have hsep2 : ∀ y z : S, H y * H z - H (y * z) = g z * ψ y := by
      intro y z
      have hassoc : g ((x₀ * y) * z) = g (x₀ * (y * z)) := congrArg g (mul_assoc x₀ y z)
      rw [heq (x₀ * y) z, heq x₀ y, heq x₀ (y * z), heq y z] at hassoc
      have hmul : g x₀ * (H y * H z - H (y * z)) = g z * (H x₀ * H y - H (x₀ * y)) := by
        linear_combination hassoc
      have hx₀y : H x₀ * H y - H (x₀ * y) = g x₀ * ψ y := hsep1 x₀ y
      rw [hx₀y] at hmul
      have hmul' : g x₀ * (H y * H z - H (y * z)) = g x₀ * (g z * ψ y) := by
        linear_combination hmul
      exact mul_left_cancel₀ hx₀ hmul'
    have hmul_eq : ∀ x y : S, g x * ψ y = ψ x * g y := fun x y ↦ by
      rw [← hsep1 x y, hsep2 x y, mul_comm]
    obtain ⟨α, hα⟩ := exists_eq_smul_of_mul_eq_mul hg_ne hmul_eq
    have hHmul : ∀ x y : S, H (x * y) = H x * H y - α * (g x * g y) := fun x y ↦ by
      have h1 := hsep1 x y
      rw [hα y] at h1
      linear_combination -h1
    by_cases hα0 : α = 0
    · refine Or.inl ⟨fun x y ↦ ?_, heq⟩
      simpa [hα0] using hHmul x y
    · obtain ⟨β, hβ⟩ := IsAlgClosed.isSquare (-α)
      have hβ_ne : β ≠ 0 := fun hb0 ↦ by
        rw [hb0, mul_zero] at hβ
        exact hα0 (neg_eq_zero.mp hβ)
      let χ₁ : S →ₙ* K :=
        { toFun := fun x ↦ H x + β * g x
          map_mul' := fun x y ↦ by
            rw [hHmul, heq]
            have hsq : β * β = -α := hβ.symm
            linear_combination -(g x * g y) * hsq }
      let χ₂ : S →ₙ* K :=
        { toFun := fun x ↦ H x - β * g x
          map_mul' := fun x y ↦ by
            rw [hHmul, heq]
            have hsq : β * β = -α := hβ.symm
            linear_combination -(g x * g y) * hsq }
      have hχne : χ₁ ≠ χ₂ := fun heqχ ↦ by
        have hval := DFunLike.congr_fun heqχ x₀
        dsimp only [χ₁, χ₂, MulHom.coe_mk] at hval
        have h2bg : (2 : K) * (β * g x₀) = 0 := by linear_combination hval
        have hbg := (mul_eq_zero.mp h2bg).resolve_left h2
        rcases mul_eq_zero.mp hbg with hb0 | hg0
        · exact hβ_ne hb0
        · exact hx₀ hg0
      have hc_ne : (2 * β)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero h2 hβ_ne)
      refine Or.inr ⟨χ₁, χ₂, (2 * β)⁻¹, hχne, hc_ne, fun x ↦ ?_, fun x ↦ ?_⟩
      · dsimp only [χ₁, χ₂, MulHom.coe_mk]
        field_simp [h2, hβ_ne]
        ring
      · dsimp only [χ₁, χ₂, MulHom.coe_mk]
        field_simp [h2]
        ring
  · rintro (⟨_, hsp⟩ | ⟨χ₁, χ₂, c, _, _, hg, hH⟩)
    · exact hsp
    · intro x y
      rw [hg, hg, hg, hH, hH, map_mul χ₁, map_mul χ₂]
      field_simp [h2]
      ring

/-- Every solution `(g, H)` with `g ≠ 0` of `g (x * y) = g x * H y + g y * H x` over an
algebraically closed field `K` with `(2 : K) ≠ 0` consists of abelian functions. -/
theorem sineAddition_abelian {S K : Type*} [Semigroup S] [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) {g H : S → K} (hg_ne : g ≠ 0)
    (heq : ∀ x y : S, g (x * y) = g x * H y + g y * H x) :
    IsAbelian g ∧ IsAbelian H := by
  rcases (sineAddition_classification h2 hg_ne).mp heq with
    ⟨hH, hg⟩ | ⟨χ₁, χ₂, c, _, _, hg, hH⟩
  · exact ⟨hg.isAbelian hH, IsAbelian.of_isMultiplicative hH⟩
  · have ha1 : IsAbelian (χ₁ : S → K) := IsAbelian.of_isMultiplicative (isMultiplicative_mulHom χ₁)
    have ha2 : IsAbelian (χ₂ : S → K) := IsAbelian.of_isMultiplicative (isMultiplicative_mulHom χ₂)
    refine ⟨?_, ?_⟩
    · have hgfun : g = fun x ↦ c * (χ₁ x - χ₂ x) := funext hg
      rw [hgfun]
      exact (ha1.sub ha2).smul c
    · have hHfun : H = fun x ↦ (2 : K)⁻¹ * (χ₁ x + χ₂ x) := funext fun x ↦ by
        rw [hH x, div_eq_inv_mul, mul_comm]
      rw [hHfun]
      exact (ha1.add ha2).smul (2 : K)⁻¹

/-- **Classification of the odd semigroup sine subtraction law** (Aserrar–Elqorachi): over an
algebraically closed field `K` with `(2 : K) ≠ 0`, given an involutive semigroup endomorphism `σ`
and a nonzero odd function `g : S → K`, a function `k : S → K` satisfies
`g (x * σ y) = g x * k y - g y * k x` for all `x, y : S` if and only if either:
1. `g x = α₁ * (χ x - χ (σ x))` and `k x = (χ x + χ (σ x)) / 2 + α₂ * (χ x - χ (σ x)) / 2` for
   some multiplicative `χ : S →ₙ* K` with `χ ≠ χ.comp σ` and constants `α₁ ≠ 0`, `α₂ : K`; or
2. `g` satisfies `IsSpecialSineAddition g χ` and `k x = χ x + c * g x` for some `σ`-invariant
   multiplicative `χ : S →ₙ* K` (`χ.comp σ = χ`, possibly `χ = 0`) and constant `c : K`. -/
theorem odd_sineSubtraction_classification {S K : Type*} [Semigroup S] [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) {σ : S →ₙ* S} (hσ : Function.Involutive σ) {g k : S → K}
    (hg_ne : g ≠ 0) (hg_odd : ∀ x, g (σ x) = -g x) :
    (∀ x y : S, g (x * σ y) = g x * k y - g y * k x) ↔
      (∃ (χ : S →ₙ* K) (α₁ α₂ : K), χ ≠ χ.comp σ ∧ α₁ ≠ 0 ∧
        (∀ x, g x = α₁ * (χ x - χ (σ x))) ∧
        ∀ x, k x = (χ x + χ (σ x)) / 2 + α₂ * (χ x - χ (σ x)) / 2) ∨
      (∃ (χ : S →ₙ* K) (c : K), χ.comp σ = χ ∧ IsSpecialSineAddition g χ ∧
        ∀ x, k x = χ x + c * g x) := by
  constructor
  · intro heq
    have hmul : ∀ x y : S, g (x * y) = g x * k (σ y) + g y * k x := fun x y ↦ by
      have hsub := heq x (σ y)
      rwa [hσ y, hg_odd y, neg_mul, sub_neg_eq_add] at hsub
    have heven_odd : ∀ x y : S, g x * oddPart k σ y = oddPart k σ x * g y := by
      intro x y
      have h1 := hmul (σ x) (σ y)
      rw [← map_mul σ, hg_odd (x * y), hmul x y, hg_odd x, hg_odd y, hσ y] at h1
      have h2eq : g x * (k y - k (σ y)) = (k x - k (σ x)) * g y := by
        linear_combination h1
      simp only [oddPart_apply]
      field_simp [h2]
      linear_combination h2eq
    obtain ⟨c, hc⟩ := exists_eq_smul_of_mul_eq_mul hg_ne heven_odd
    have hsine : ∀ x y : S, g (x * y) = g x * evenPart k σ y + g y * evenPart k σ x := by
      intro x y
      have hxy := hmul x y
      have hkx : k x = evenPart k σ x + oddPart k σ x := (evenPart_add_oddPart h2 k σ x).symm
      have hksy : k (σ y) = evenPart k σ y - oddPart k σ y :=
        (evenPart_sub_oddPart h2 k σ y).symm
      rw [hkx, hksy, hc x, hc y] at hxy
      linear_combination hxy
    have hk_decomp : ∀ x, k x = evenPart k σ x + c * g x := fun x ↦ by
      rw [← evenPart_add_oddPart h2 k σ x, hc x]
    rcases (sineAddition_classification h2 hg_ne).mp hsine with
      ⟨hE, hg_sp⟩ | ⟨χ₁, χ₂, α₁, hχne, hα₁_ne, hg_form, hE_form⟩
    · refine Or.inr ⟨hE.toMulHom, c, ?_, hg_sp, hk_decomp⟩
      ext x
      exact evenPart_comp_involutive k hσ x
    · have hχ₂_eq : χ₂ = χ₁.comp σ := by
        ext x
        have h1 : χ₁ (σ x) - χ₂ (σ x) = -(χ₁ x - χ₂ x) := by
          have hgx := hg_odd x
          rw [hg_form (σ x), hg_form x] at hgx
          have hmul_eq : α₁ * (χ₁ (σ x) - χ₂ (σ x)) = α₁ * (-(χ₁ x - χ₂ x)) := by
            linear_combination hgx
          exact mul_left_cancel₀ hα₁_ne hmul_eq
        have h2eq : χ₁ (σ x) + χ₂ (σ x) = χ₁ x + χ₂ x := by
          have hEx := evenPart_comp_involutive k hσ x
          rw [hE_form (σ x), hE_form x] at hEx
          have hmul_eq : (χ₁ (σ x) + χ₂ (σ x)) / 2 = (χ₁ x + χ₂ x) / 2 := hEx
          field_simp [h2] at hmul_eq
          exact hmul_eq
        have h2x : (2 : K) * χ₂ x = (2 : K) * χ₁ (σ x) := by linear_combination -(h1 + h2eq)
        exact mul_left_cancel₀ h2 h2x
      have hg_form' : ∀ x, g x = α₁ * (χ₁ x - χ₁ (σ x)) := fun x ↦ by
        rw [hg_form x, hχ₂_eq]; rfl
      refine Or.inl ⟨χ₁, α₁, 2 * c * α₁, hχ₂_eq ▸ hχne, hα₁_ne, hg_form', fun x ↦ ?_⟩
      rw [hk_decomp x, hE_form x, hχ₂_eq, hg_form x, hχ₂_eq]
      dsimp only [MulHom.coe_comp, Function.comp_def]
      field_simp [h2]
  · rintro (⟨χ, α₁, α₂, _, _, hg, hk⟩ | ⟨χ, c, hχσ, hg, hk⟩) x y
    · rw [hg, hg, hg, hk, hk, map_mul χ, map_mul σ, hσ y, map_mul χ]
      field_simp [h2]
      ring
    · have hχinv : ∀ z, χ (σ z) = χ z := fun z ↦ by
        simpa [MulHom.coe_comp] using DFunLike.congr_fun hχσ z
      rw [hk, hk, hg x (σ y), hχinv y, hg_odd y]
      ring

/-- Every solution `(g, k)` of `g (x * σ y) = g x * k y - g y * k x` with `g ≠ 0` and
`g ∘ σ = -g` over an algebraically closed field `K` with `(2 : K) ≠ 0` consists of abelian
functions. -/
theorem odd_sineSubtraction_abelian {S K : Type*} [Semigroup S] [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) {σ : S →ₙ* S} (hσ : Function.Involutive σ) {g k : S → K}
    (hg_ne : g ≠ 0) (hg_odd : ∀ x, g (σ x) = -g x)
    (heq : ∀ x y : S, g (x * σ y) = g x * k y - g y * k x) :
    IsAbelian g ∧ IsAbelian k := by
  rcases (odd_sineSubtraction_classification h2 hσ hg_ne hg_odd).mp heq with
    ⟨χ, α₁, α₂, _, _, hg, hk⟩ | ⟨χ, c, _, hg, hk⟩
  · have ha1 : IsAbelian (χ : S → K) := IsAbelian.of_isMultiplicative (isMultiplicative_mulHom χ)
    have ha2 : IsAbelian (fun x ↦ χ (σ x)) := ha1.comp_mulHom σ
    refine ⟨?_, ?_⟩
    · have hgfun : g = fun x ↦ α₁ * (χ x - χ (σ x)) := funext hg
      rw [hgfun]
      exact (ha1.sub ha2).smul α₁
    · have hkfun : k = fun x ↦ (2 : K)⁻¹ * (χ x + χ (σ x)) + (2 : K)⁻¹ * α₂ * (χ x - χ (σ x)) :=
        funext fun x ↦ by rw [hk x]; field_simp [h2]
      rw [hkfun]
      exact ((ha1.add ha2).smul (2 : K)⁻¹).add ((ha1.sub ha2).smul ((2 : K)⁻¹ * α₂))
  · have haχ : IsAbelian (χ : S → K) := IsAbelian.of_isMultiplicative (isMultiplicative_mulHom χ)
    have hag : IsAbelian g := hg.isAbelian (isMultiplicative_mulHom χ)
    refine ⟨hag, ?_⟩
    have hkfun : k = fun x ↦ χ x + c * g x := funext hk
    rw [hkfun]
    exact haχ.add (hag.smul c)

/-- Concrete zero-character sharpness witness showing why `∃ x, χ x ≠ 0` cannot be added to Case 2
of `FunctionalEquation.odd_sineSubtraction_classification` on general semigroups: on a 3-element
zero semigroup (`Option Bool` with constant product `none`) and the involutive automorphism swapping
`some true ↔ some false`, `g = (none ↦ 0, some true ↦ 1, some false ↦ -1)` and `k = 0` satisfy
`g (x * σ y) = g x * k y - g y * k x` only with the identically zero character `χ = 0`. -/
private theorem odd_sineSubtraction_zero_char_witness :
    ¬ ∀ (S : Type) [Semigroup S] (σ : S →ₙ* S) (g k : S → ℂ),
        Function.Involutive σ → g ≠ 0 → (∀ x, g (σ x) = -g x) →
        (∀ x y : S, g (x * σ y) = g x * k y - g y * k x) →
        ((∃ (χ : S →ₙ* ℂ) (α₁ α₂ : ℂ), χ ≠ χ.comp σ ∧ α₁ ≠ 0 ∧
            (∀ x, g x = α₁ * (χ x - χ (σ x))) ∧
            ∀ x, k x = (χ x + χ (σ x)) / 2 + α₂ * (χ x - χ (σ x)) / 2) ∨
          ∃ (χ : S →ₙ* ℂ) (c : ℂ), (∃ x, χ x ≠ 0) ∧ χ.comp σ = χ ∧
            IsSpecialSineAddition g χ ∧ ∀ x, k x = χ x + c * g x) := by
  intro hfalse
  let _ : Semigroup (Option Bool) :=
    { mul := fun _ _ ↦ none
      mul_assoc := fun _ _ _ ↦ rfl }
  let σ : Option Bool →ₙ* Option Bool :=
    { toFun := fun x ↦ Option.map Bool.not x
      map_mul' := fun _ _ ↦ rfl }
  let g : Option Bool → ℂ := fun
    | none => 0
    | some true => 1
    | some false => -1
  let k : Option Bool → ℂ := fun _ ↦ 0
  have hσ : Function.Involutive σ := fun x ↦ by cases x with
    | none => rfl
    | some b => cases b <;> rfl
  have hg_ne : g ≠ 0 := fun hg0 ↦ one_ne_zero (congrFun hg0 (some true))
  have hg_odd : ∀ x, g (σ x) = -g x := fun x ↦ by cases x with
    | none => simp [σ, g]
    | some b => cases b <;> simp [σ, g]
  have heq : ∀ x y : Option Bool, g (x * σ y) = g x * k y - g y * k x := fun _ _ ↦ by
    change g none = _
    simp [g, k]
  rcases hfalse (Option Bool) σ g k hσ hg_ne hg_odd heq with
    ⟨χ, _, _, hχne, _, _, _⟩ | ⟨χ, _, ⟨x₀, hx₀⟩, _, hsp, _⟩
  · apply hχne
    ext x
    have hconst : ∀ a b : Option Bool, χ a = χ b := fun a b ↦ by
      by_cases ha : χ a = 0
      · have hnone : χ none = 0 := by
          have hm : χ (a * a) = χ a * χ a := map_mul χ a a
          change χ none = _ at hm
          rw [hm, ha, mul_zero]
        have hsq : χ b * χ b = 0 := by
          have hm : χ (b * b) = χ b * χ b := map_mul χ b b
          change χ none = _ at hm
          rw [← hm, hnone]
        rw [ha, mul_self_eq_zero.mp hsq]
      · have h1 : χ a * χ b = χ a * χ a := by
          have hm1 : χ (a * b) = χ a * χ b := map_mul χ a b
          have hm2 : χ (a * a) = χ a * χ a := map_mul χ a a
          change χ none = _ at hm1 hm2
          rw [← hm1, hm2]
        exact (mul_left_cancel₀ ha h1).symm
    exact hconst x (σ x)
  · have hnone : χ none = 0 := by
      have h1 := hsp none (some true)
      change g none = g none * χ (some true) + g (some true) * χ none at h1
      simpa [g] using h1.symm
    have hsq : χ x₀ * χ x₀ = 0 := by
      have hm : χ (x₀ * x₀) = χ x₀ * χ x₀ := map_mul χ x₀ x₀
      change χ none = _ at hm
      rw [← hm, hnone]
    exact hx₀ (mul_self_eq_zero.mp hsq)

end SineAddition

end FunctionalEquation
