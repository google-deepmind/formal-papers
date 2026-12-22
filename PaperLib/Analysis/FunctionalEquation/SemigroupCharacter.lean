module

public import Mathlib.Analysis.Complex.Basic

/-!
# Semigroup Characters, Central and Abelian Functions, and Ideal Layers

Algebraic and topological theory of multiplicative characters, central and abelian functions,
additive maps, involution-parity decompositions, shared semigroup functional-equation predicates,
and ideal-layer piecewise extensions on a semigroup `S`.

## Main declarations

- `Semigroup.sqSet`, `Semigroup.IsCentral`, `Semigroup.IsAbelian`, `Semigroup.IsAdditive`,
  `Semigroup.IsAdditiveOn`, `Semigroup.IsMultiplicative`, `MulHom.isCentral`, `MulHom.isAbelian`,
  `MulHom.IsExponential`: square set, central, abelian, additive, multiplicative, and exponential
  predicates.
- `Semigroup.IsInvolutionEven`, `Semigroup.IsInvolutionOdd`, `Semigroup.involutionEvenPart`,
  `Semigroup.involutionOddPart`: involution-parity predicates and projections.
- `Semigroup.IsSineAddition`, `Semigroup.IsSymmSineAddition`, `Semigroup.IsChiAdditive`,
  `Semigroup.IsTwistedDAlembert`, `Semigroup.IsTwistedWilson`: shared semigroup functional-equation
  predicates.
- `MulHom.linearIndependent_of_ne_zero`, `MulHom.eq_zero_of_add_mul_eq_zero`,
  `MulHom.eq_comp_of_add_comp_eq_add_comp`, `MulHom.continuous_of_continuous_sum`,
  `MulHom.continuous_of_continuous_pair_sum`: linear independence and automatic continuity of
  semigroup characters.
- `MulHom.nullIdeal`, `MulHom.nonNullSubsemigroup`, `MulHom.primeLayer`,
  `MulHom.nonNullEquiv`, `MulHom.primeLayerEquiv`: ideal layers and automorphism invariance.
- `MulHom.IsPrimeLayerMultiplier`, `MulHom.IsNonPrimeAnnihilated`, `MulHom.idealLayerExt`,
  `MulHom.idealLayerExt_mul_eq_iff`, `MulHom.isAbelian_idealLayerExt`,
  `MulHom.continuous_of_continuous_idealLayerExt`, `MulHom.exists_idealLayerExt_of_mul_eq_add_mul`:
  piecewise ideal-layer extension theory.
- `Semigroup.TruncAddThree`, `Semigroup.TruncAddThree.indicatorChar`: concrete 3-element
  commutative semigroup witness with nonempty prime layer and zero non-null additive maps.

## References

* Youssef Aserrar, Elhoucien Elqorachi, *Five Trigonometric addition laws on semigroups*,
  arXiv:2210.06181 (2022) (source licensed under CC BY 4.0). -/

public section

namespace Semigroup

section Basic

variable {S α : Type*}
section
variable [Mul S]

/-- The set of pairwise products `x * y` with `x, y ∈ T`. -/
@[expose] def sqSet (T : Set S) : Set S := {z : S | ∃ x ∈ T, ∃ y ∈ T, x * y = z}

/-- Definitional equality for `Semigroup.sqSet`. -/
theorem sqSet_def (T : Set S) : sqSet T = {z : S | ∃ x ∈ T, ∃ y ∈ T, x * y = z} := rfl

@[simp, grind =]
theorem mem_sqSet_iff {T : Set S} {z : S} : z ∈ sqSet T ↔ ∃ x ∈ T, ∃ y ∈ T, x * y = z := Iff.rfl

/-- A product of two elements of `T` belongs to `sqSet T`. -/
theorem mul_mem_sqSet {T : Set S} {x y : S} (hx : x ∈ T) (hy : y ∈ T) : x * y ∈ sqSet T :=
  ⟨x, hx, y, hy, rfl⟩

/-- Monotonicity of `Semigroup.sqSet` with respect to set inclusion. -/
theorem sqSet_mono {T₁ T₂ : Set S} (h : T₁ ⊆ T₂) : sqSet T₁ ⊆ sqSet T₂ := by
  rintro z ⟨x, hx, y, hy, rfl⟩; exact ⟨x, h hx, y, h hy, rfl⟩

/-- Image of `sqSet T` under a multiplicative automorphism `σ : S ≃* S`. -/
theorem image_sqSet_mulEquiv (σ : S ≃* S) (T : Set S) : σ '' sqSet T = sqSet (σ '' T) := by
  ext z; constructor
  · rintro ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨σ x, ⟨x, hx, rfl⟩, σ y, ⟨y, hy, rfl⟩, (map_mul σ x y).symm⟩
  · rintro ⟨u, ⟨x, hx, rfl⟩, v, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, map_mul σ x y⟩

/-- A function `f : S → α` on a magma `S` is **central** if `f (x * y) = f (y * x)` for
all `x, y : S`. -/
@[expose] def IsCentral (f : S → α) : Prop := ∀ x y : S, f (x * y) = f (y * x)

/-- Definitional equality for `Semigroup.IsCentral`. -/
theorem isCentral_def (f : S → α) : IsCentral f = ∀ x y : S, f (x * y) = f (y * x) := rfl

@[simp, grind =]
theorem isCentral_iff (f : S → α) : IsCentral f ↔ ∀ x y : S, f (x * y) = f (y * x) := Iff.rfl

/-- The zero function is central. -/
theorem isCentral_zero [Zero α] : IsCentral (0 : S → α) := fun _ _ ↦ rfl

/-- Constant functions are central. -/
theorem isCentral_const (c : α) : IsCentral (fun _ : S ↦ c) := fun _ _ ↦ rfl

/-- Pointwise sum of central functions is central. -/
theorem IsCentral.add [Add α] {f g : S → α} (hf : IsCentral f) (hg : IsCentral g) :
    IsCentral (f + g) := fun x y ↦ congrArg₂ (· + ·) (hf x y) (hg x y)

/-- Pointwise negation of a central function is central. -/
theorem IsCentral.neg [Neg α] {f : S → α} (hf : IsCentral f) : IsCentral (-f) :=
  fun x y ↦ congrArg Neg.neg (hf x y)

/-- Pointwise difference of central functions is central. -/
theorem IsCentral.sub [Sub α] {f g : S → α} (hf : IsCentral f) (hg : IsCentral g) :
    IsCentral (f - g) := fun x y ↦ congrArg₂ (· - ·) (hf x y) (hg x y)

/-- Scalar multiple of a central function is central. -/
theorem IsCentral.smul {R : Type*} [SMul R α] {f : S → α} (c : R) (hf : IsCentral f) :
    IsCentral (c • f) := fun x y ↦ congrArg (c • ·) (hf x y)

/-- Precomposing a central function with a magma homomorphism is central. -/
theorem IsCentral.comp_mulHom {S' : Type*} [Mul S'] {f : S → α} (hf : IsCentral f)
    (σ : S' →ₙ* S) : IsCentral (f ∘ σ) :=
  fun x y ↦ by simp only [Function.comp_apply, map_mul, hf (σ x) (σ y)]

/-- Precomposing a central function with a multiplicative equivalence is central. -/
theorem IsCentral.comp_mulEquiv {S' : Type*} [Mul S'] {f : S → α} (hf : IsCentral f)
    (σ : S' ≃* S) : IsCentral (f ∘ σ) := hf.comp_mulHom σ.toMulHom

/-- Precomposing with a multiplicative equivalence preserves centrality. -/
theorem isCentral_comp_mulEquiv_iff {S' : Type*} [Mul S'] {f : S → α} (σ : S' ≃* S) :
    IsCentral (f ∘ σ) ↔ IsCentral f := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ h.comp_mulEquiv σ⟩
  simpa only [Function.comp_apply, map_mul, MulEquiv.apply_symm_apply] using h (σ.symm x) (σ.symm y)

/-- A function `f : S → α` on a magma `S` is **abelian** if it is central and satisfies
`f (x * y * z) = f (x * z * y)` for all `x, y, z : S`. -/
@[expose] def IsAbelian (f : S → α) : Prop :=
  IsCentral f ∧ ∀ x y z : S, f (x * y * z) = f (x * z * y)

/-- Definitional equality for `Semigroup.IsAbelian`. -/
theorem isAbelian_def (f : S → α) :
    IsAbelian f = (IsCentral f ∧ ∀ x y z : S, f (x * y * z) = f (x * z * y)) := rfl

@[simp, grind =]
theorem isAbelian_iff (f : S → α) :
    IsAbelian f ↔ IsCentral f ∧ ∀ x y z : S, f (x * y * z) = f (x * z * y) := Iff.rfl

/-- An abelian function is central. -/
theorem IsAbelian.isCentral {f : S → α} (hf : IsAbelian f) : IsCentral f := hf.1

/-- Commutativity of two-factor products under an abelian function. -/
theorem IsAbelian.apply_mul_comm {f : S → α} (hf : IsAbelian f) (x y : S) :
    f (x * y) = f (y * x) := hf.1 x y

/-- Right-commutativity of three-factor products under an abelian function. -/
theorem IsAbelian.apply_mul_right_comm {f : S → α} (hf : IsAbelian f) (x y z : S) :
    f (x * y * z) = f (x * z * y) := hf.2 x y z

end
section
variable [Semigroup S]
/-- Left-commutativity of three-factor products under an abelian function on a semigroup. -/
theorem IsAbelian.apply_mul_left_comm {f : S → α} (hf : IsAbelian f) (x y z : S) :
    f (y * x * z) = f (x * y * z) := by
  rw [hf.apply_mul_comm (y * x) z, ← mul_assoc z y x, hf.apply_mul_right_comm z y x,
    mul_assoc z x y, hf.apply_mul_comm z (x * y)]
end
section
variable [Mul S]

/-- The zero function is abelian. -/
theorem isAbelian_zero [Zero α] : IsAbelian (0 : S → α) := ⟨isCentral_zero, fun _ _ _ ↦ rfl⟩

/-- Constant functions are abelian. -/
theorem isAbelian_const (c : α) : IsAbelian (fun _ : S ↦ c) := ⟨isCentral_const c, fun _ _ _ ↦ rfl⟩

/-- Pointwise sum of abelian functions is abelian. -/
theorem IsAbelian.add [Add α] {f g : S → α} (hf : IsAbelian f) (hg : IsAbelian g) :
    IsAbelian (f + g) :=
  ⟨hf.isCentral.add hg.isCentral,
    fun x y z ↦ congrArg₂ (· + ·) (hf.apply_mul_right_comm x y z) (hg.apply_mul_right_comm x y z)⟩

/-- Pointwise negation of an abelian function is abelian. -/
theorem IsAbelian.neg [Neg α] {f : S → α} (hf : IsAbelian f) : IsAbelian (-f) :=
  ⟨hf.isCentral.neg, fun x y z ↦ congrArg Neg.neg (hf.apply_mul_right_comm x y z)⟩

/-- Pointwise difference of abelian functions is abelian. -/
theorem IsAbelian.sub [Sub α] {f g : S → α} (hf : IsAbelian f) (hg : IsAbelian g) :
    IsAbelian (f - g) :=
  ⟨hf.isCentral.sub hg.isCentral,
    fun x y z ↦ congrArg₂ (· - ·) (hf.apply_mul_right_comm x y z) (hg.apply_mul_right_comm x y z)⟩

/-- Scalar multiple of an abelian function is abelian. -/
theorem IsAbelian.smul {R : Type*} [SMul R α] {f : S → α} (c : R) (hf : IsAbelian f) :
    IsAbelian (c • f) :=
  ⟨hf.isCentral.smul c, fun x y z ↦ congrArg (c • ·) (hf.apply_mul_right_comm x y z)⟩

/-- Precomposing an abelian function with a magma homomorphism is abelian. -/
theorem IsAbelian.comp_mulHom {S' : Type*} [Mul S'] {f : S → α} (hf : IsAbelian f)
    (σ : S' →ₙ* S) : IsAbelian (f ∘ σ) :=
  ⟨hf.isCentral.comp_mulHom σ, fun x y z ↦ by
    simp only [Function.comp_apply, map_mul, hf.apply_mul_right_comm (σ x) (σ y) (σ z)]⟩

/-- Precomposing an abelian function with a multiplicative equivalence is abelian. -/
theorem IsAbelian.comp_mulEquiv {S' : Type*} [Mul S'] {f : S → α} (hf : IsAbelian f)
    (σ : S' ≃* S) : IsAbelian (f ∘ σ) := hf.comp_mulHom σ.toMulHom

/-- Precomposing with a multiplicative equivalence preserves abelianity. -/
theorem isAbelian_comp_mulEquiv_iff {S' : Type*} [Mul S'] {f : S → α} (σ : S' ≃* S) :
    IsAbelian (f ∘ σ) ↔ IsAbelian f := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, fun h ↦ h.comp_mulEquiv σ⟩
  · simpa only [Function.comp_apply, map_mul, MulEquiv.apply_symm_apply] using
      h.apply_mul_comm (σ.symm x) (σ.symm y)
  · simpa only [Function.comp_apply, map_mul, MulEquiv.apply_symm_apply] using
      h.apply_mul_right_comm (σ.symm x) (σ.symm y) (σ.symm z)

/-- A function vanishing on all pairwise products `sqSet Set.univ` is abelian. -/
theorem IsAbelian.of_eq_zero_on_sqSet [Zero α] {f : S → α}
    (hf : ∀ z ∈ sqSet (Set.univ : Set S), f z = 0) : IsAbelian f :=
  ⟨fun x y ↦ by rw [hf _ (mul_mem_sqSet trivial trivial), hf _ (mul_mem_sqSet trivial trivial)],
    fun x y z ↦ by rw [hf _ (mul_mem_sqSet trivial trivial), hf _ (mul_mem_sqSet trivial trivial)]⟩

/-- A function `A : S → α` on a magma `S` is **additive** if `A (x * y) = A x + A y` for
all `x, y : S`. -/
@[expose] def IsAdditive [Add α] (A : S → α) : Prop := ∀ x y : S, A (x * y) = A x + A y

/-- Definitional equality for `Semigroup.IsAdditive`. -/
theorem isAdditive_def [Add α] (A : S → α) : IsAdditive A = ∀ x y : S, A (x * y) = A x + A y := rfl

@[simp, grind =]
theorem isAdditive_iff [Add α] (A : S → α) : IsAdditive A ↔ ∀ x y : S, A (x * y) = A x + A y :=
  Iff.rfl

/-- The zero function is additive. -/
theorem isAdditive_zero [AddZeroClass α] : IsAdditive (0 : S → α) :=
  fun _ _ ↦ (zero_add (0 : α)).symm

/-- Pointwise sum of additive functions into an additive commutative semigroup is additive. -/
theorem IsAdditive.add [AddCommSemigroup α] {A B : S → α} (hA : IsAdditive A) (hB : IsAdditive B) :
    IsAdditive (A + B) :=
  fun x y ↦ by simp only [Pi.add_apply, hA x y, hB x y, add_add_add_comm]

/-- Pointwise negation of an additive function into an additive commutative group is additive. -/
theorem IsAdditive.neg [AddCommGroup α] {A : S → α} (hA : IsAdditive A) : IsAdditive (-A) :=
  fun x y ↦ by simp only [Pi.neg_apply, hA x y, neg_add]

/-- Pointwise difference of additive functions into an additive commutative group is additive. -/
theorem IsAdditive.sub [AddCommGroup α] {A B : S → α} (hA : IsAdditive A) (hB : IsAdditive B) :
    IsAdditive (A - B) :=
  fun x y ↦ by simp only [Pi.sub_apply, hA x y, hB x y]; abel

/-- Scalar multiple of an additive function in a distributive action is additive. -/
theorem IsAdditive.smul {R : Type*} [AddCommMonoid α] [DistribSMul R α] {A : S → α}
    (c : R) (hA : IsAdditive A) : IsAdditive (c • A) :=
  fun x y ↦ by simp only [Pi.smul_apply, hA x y, smul_add]

/-- Precomposing an additive function with a magma homomorphism is additive. -/
theorem IsAdditive.comp_mulHom {S' : Type*} [Mul S'] [Add α] {A : S → α} (hA : IsAdditive A)
    (σ : S' →ₙ* S) : IsAdditive (A ∘ σ) :=
  fun x y ↦ by simp only [Function.comp_apply, map_mul, hA (σ x) (σ y)]

/-- Every additive function into an additive commutative magma is central. -/
theorem IsAdditive.isCentral [AddCommMagma α] {A : S → α} (hA : IsAdditive A) :
    IsCentral A := fun x y ↦ by rw [hA x y, hA y x, add_comm]

/-- Every additive function into an additive commutative semigroup is abelian. -/
theorem IsAdditive.isAbelian [AddCommSemigroup α] {A : S → α} (hA : IsAdditive A) :
    IsAbelian A :=
  ⟨hA.isCentral, fun x y z ↦ by rw [hA (x * y) z, hA x y, hA (x * z) y, hA x z, add_right_comm]⟩

/-- A function `A : S → α` is **additive on a subset** `T : Set S` if `A (x * y) = A x + A y`
for all `x, y ∈ T`. -/
@[expose] def IsAdditiveOn [Add α] (T : Set S) (A : S → α) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, A (x * y) = A x + A y

/-- Definitional equality for `Semigroup.IsAdditiveOn`. -/
theorem isAdditiveOn_def [Add α] (T : Set S) (A : S → α) :
    IsAdditiveOn T A = ∀ x ∈ T, ∀ y ∈ T, A (x * y) = A x + A y := rfl

/-- Characterization of `Semigroup.IsAdditiveOn`. -/
theorem isAdditiveOn_iff [Add α] (T : Set S) (A : S → α) :
    IsAdditiveOn T A ↔ ∀ x ∈ T, ∀ y ∈ T, A (x * y) = A x + A y := Iff.rfl

/-- A function `f : S → R` is **multiplicative** if `f (x * y) = f x * f y` for all `x, y : S`. -/
@[expose] def IsMultiplicative {R : Type*} [Mul R] (f : S → R) : Prop :=
  ∀ x y : S, f (x * y) = f x * f y

/-- Definitional equality for `Semigroup.IsMultiplicative`. -/
theorem isMultiplicative_def {R : Type*} [Mul R] (f : S → R) :
    IsMultiplicative f = ∀ x y : S, f (x * y) = f x * f y := rfl

@[simp, grind =]
theorem isMultiplicative_iff {R : Type*} [Mul R] (f : S → R) :
    IsMultiplicative f ↔ ∀ x y : S, f (x * y) = f x * f y := Iff.rfl

/-- Pointwise congruence for `Semigroup.IsMultiplicative`. -/
theorem isMultiplicative_congr {R : Type*} [Mul R] {f₁ f₂ : S → R} (h : ∀ x : S, f₁ x = f₂ x) :
    IsMultiplicative f₁ ↔ IsMultiplicative f₂ := by
  simp only [isMultiplicative_iff, h]

/-- Bundles a multiplicative function `f : S → R` as a `MulHom` (`S →ₙ* R`). -/
@[expose] def IsMultiplicative.toMulHom {R : Type*} [Mul R] {f : S → R}
    (hf : IsMultiplicative f) : S →ₙ* R where
  toFun := f
  map_mul' := hf

@[simp, grind =]
theorem IsMultiplicative.toMulHom_apply {R : Type*} [Mul R] {f : S → R}
    (hf : IsMultiplicative f) (x : S) : hf.toMulHom x = f x := rfl

/-- Any `χ : S →ₙ* R` is multiplicative. -/
theorem isMultiplicative_mulHom {R : Type*} [Mul R] (χ : S →ₙ* R) :
    IsMultiplicative (χ : S → R) := fun x y ↦ map_mul χ x y

/-- The zero function into a `MulZeroClass` is multiplicative. -/
theorem isMultiplicative_zero (S R : Type*) [Mul S] [MulZeroClass R] :
    IsMultiplicative (fun _ : S ↦ (0 : R)) := fun _ _ ↦ (zero_mul 0).symm

/-- The constant function `1` into a `MulOneClass` is multiplicative. -/
theorem isMultiplicative_one (S R : Type*) [Mul S] [MulOneClass R] :
    IsMultiplicative (fun _ : S ↦ (1 : R)) := fun _ _ ↦ (mul_one 1).symm

/-- Product of two multiplicative functions into a commutative semigroup is multiplicative. -/
theorem IsMultiplicative.mul {R : Type*} [CommSemigroup R] {f g : S → R}
    (hf : IsMultiplicative f) (hg : IsMultiplicative g) :
    IsMultiplicative (fun x ↦ f x * g x) := fun x y ↦ by
  dsimp only; rw [hf x y, hg x y, mul_mul_mul_comm]

/-- Precomposition of a multiplicative function with a magma homomorphism is multiplicative. -/
theorem IsMultiplicative.comp_mulHom {S' R : Type*} [Mul S'] [Mul R] {f : S → R}
    (hf : IsMultiplicative f) (σ : S' →ₙ* S) : IsMultiplicative (f ∘ σ) :=
  fun x y ↦ by simp only [Function.comp_apply, map_mul]; exact hf (σ x) (σ y)

/-- Multiplicative functions into a commutative magma are central. -/
theorem IsMultiplicative.isCentral {R : Type*} [CommMagma R] {f : S → R}
    (hf : IsMultiplicative f) : IsCentral f := fun x y ↦ by rw [hf, hf, mul_comm]

/-- Multiplicative functions into a commutative semigroup are abelian. -/
theorem IsMultiplicative.isAbelian {R : Type*} [CommSemigroup R] {f : S → R}
    (hf : IsMultiplicative f) : IsAbelian f :=
  ⟨hf.isCentral, fun x y z ↦ by rw [hf, hf, hf, hf, mul_right_comm]⟩

/-- A function `f : α → M` is **even** with respect to `σ : α → α` if `f (σ x) = f x`. -/
@[expose] def IsInvolutionEven {α M : Type*} (σ : α → α) (f : α → M) : Prop :=
  ∀ x : α, f (σ x) = f x

@[simp, grind =]
theorem isInvolutionEven_iff {α M : Type*} (σ : α → α) (f : α → M) :
    IsInvolutionEven σ f ↔ ∀ x : α, f (σ x) = f x := Iff.rfl

/-- A function `f : α → M` is **odd** with respect to `σ : α → α` if `f (σ x) = -f x`. -/
@[expose] def IsInvolutionOdd {α M : Type*} [Neg M] (σ : α → α) (f : α → M) : Prop :=
  ∀ x : α, f (σ x) = -f x

@[simp, grind =]
theorem isInvolutionOdd_iff {α M : Type*} [Neg M] (σ : α → α) (f : α → M) :
    IsInvolutionOdd σ f ↔ ∀ x : α, f (σ x) = -f x := Iff.rfl

/-- The **even part** of `f : α → K` relative to `σ : α → α`, defined by `(f x + f (σ x)) / 2`. -/
@[expose] def involutionEvenPart {α K : Type*} [Add K] [Div K] [OfNat K 2]
    (σ : α → α) (f : α → K) (x : α) : K := (f x + f (σ x)) / 2

@[simp, grind =]
theorem involutionEvenPart_apply {α K : Type*} [Add K] [Div K] [OfNat K 2]
    (σ : α → α) (f : α → K) (x : α) : involutionEvenPart σ f x = (f x + f (σ x)) / 2 := rfl

/-- The **odd part** of `f : α → K` relative to `σ : α → α`, defined by `(f x - f (σ x)) / 2`. -/
@[expose] def involutionOddPart {α K : Type*} [Sub K] [Div K] [OfNat K 2]
    (σ : α → α) (f : α → K) (x : α) : K := (f x - f (σ x)) / 2

@[simp, grind =]
theorem involutionOddPart_apply {α K : Type*} [Sub K] [Div K] [OfNat K 2]
    (σ : α → α) (f : α → K) (x : α) : involutionOddPart σ f x = (f x - f (σ x)) / 2 := rfl

/-- Reconstruction `involutionEvenPart σ f x + involutionOddPart σ f x = f x`. -/
theorem involutionEvenPart_add_involutionOddPart {α K : Type*} [Field K] [NeZero (2 : K)]
    (σ : α → α) (f : α → K) (x : α) :
    involutionEvenPart σ f x + involutionOddPart σ f x = f x := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  simp only [involutionEvenPart_apply, involutionOddPart_apply]
  field_simp [h2]; ring

/-- Reflected decomposition `involutionEvenPart σ f x - involutionOddPart σ f x = f (σ x)`. -/
theorem involutionEvenPart_sub_involutionOddPart {α K : Type*} [Field K] [NeZero (2 : K)]
    (σ : α → α) (f : α → K) (x : α) :
    involutionEvenPart σ f x - involutionOddPart σ f x = f (σ x) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  simp only [involutionEvenPart_apply, involutionOddPart_apply]
  field_simp [h2]; ring

/-- When `σ` is an involution, `involutionEvenPart σ f` is `σ`-even. -/
theorem isInvolutionEven_involutionEvenPart {α K : Type*} [AddCommMonoid K] [Div K] [OfNat K 2]
    {σ : α → α} (hσ : Function.Involutive σ) (f : α → K) :
    IsInvolutionEven σ (involutionEvenPart σ f) := fun x ↦ by
  simp only [involutionEvenPart_apply, hσ x, add_comm]

/-- When `σ` is an involution, `involutionOddPart σ f` is `σ`-odd. -/
theorem isInvolutionOdd_involutionOddPart {α K : Type*} [DivisionRing K]
    {σ : α → α} (hσ : Function.Involutive σ) (f : α → K) :
    IsInvolutionOdd σ (involutionOddPart σ f) := fun x ↦ by
  simp only [involutionOddPart_apply, hσ x, ← neg_div, neg_sub]

/-- A pair `(f, g)` satisfies the **sine addition law** if
`f (x * y) = f x * g y + f y * g x` for all `x, y : S`. -/
@[expose] def IsSineAddition {R : Type*} [Add R] [Mul R] (f g : S → R) : Prop :=
  ∀ x y : S, f (x * y) = f x * g y + f y * g x

/-- Definitional equality for `Semigroup.IsSineAddition`. -/
theorem isSineAddition_def {R : Type*} [Add R] [Mul R] (f g : S → R) :
    IsSineAddition f g = ∀ x y : S, f (x * y) = f x * g y + f y * g x := rfl

@[simp, grind =]
theorem isSineAddition_iff {R : Type*} [Add R] [Mul R] (f g : S → R) :
    IsSineAddition f g ↔ ∀ x y : S, f (x * y) = f x * g y + f y * g x := Iff.rfl

/-- Symmetric-factor sine addition law `φ (x * y) = φ x * ψ y + ψ x * φ y`. -/
@[expose] def IsSymmSineAddition {R : Type*} [Add R] [Mul R] (φ ψ : S → R) : Prop :=
  ∀ x y : S, φ (x * y) = φ x * ψ y + ψ x * φ y

@[simp, grind =]
theorem isSymmSineAddition_iff {R : Type*} [Add R] [Mul R] (φ ψ : S → R) :
    IsSymmSineAddition φ ψ ↔ ∀ x y : S, φ (x * y) = φ x * ψ y + ψ x * φ y := Iff.rfl

/-- Over a commutative codomain, `IsSymmSineAddition` and `IsSineAddition` coincide. -/
theorem isSymmSineAddition_iff_isSineAddition {R : Type*} [Add R] [CommMagma R] (φ ψ : S → R) :
    IsSymmSineAddition φ ψ ↔ IsSineAddition φ ψ := by
  simp only [isSymmSineAddition_iff, isSineAddition_iff, mul_comm]

/-- A function `φ : S → R` is **`χ`-additive** if `χ` is multiplicative and
`φ (x * y) = φ x * χ y + χ x * φ y` for all `x, y : S`. -/
@[expose] def IsChiAdditive {R : Type*} [NonUnitalNonAssocSemiring R] (χ φ : S → R) : Prop :=
  IsMultiplicative χ ∧ ∀ x y : S, φ (x * y) = φ x * χ y + χ x * φ y

@[simp, grind =]
theorem isChiAdditive_iff {R : Type*} [NonUnitalNonAssocSemiring R] (χ φ : S → R) :
    IsChiAdditive χ φ ↔
      (IsMultiplicative χ ∧ ∀ x y : S, φ (x * y) = φ x * χ y + χ x * φ y) := Iff.rfl

/-- Twisted d'Alembert functional equation `f (x * y) + f (σ y * x) = 2 * f x * f y`. -/
@[expose] def IsTwistedDAlembert {K : Type*} [Add K] [Mul K] [OfNat K 2]
    (σ : S → S) (f : S → K) : Prop :=
  ∀ x y : S, f (x * y) + f (σ y * x) = 2 * f x * f y

/-- Definitional equality for `Semigroup.IsTwistedDAlembert`. -/
theorem isTwistedDAlembert_def {K : Type*} [Add K] [Mul K] [OfNat K 2]
    (σ : S → S) (f : S → K) :
    IsTwistedDAlembert σ f = ∀ x y : S, f (x * y) + f (σ y * x) = 2 * f x * f y := rfl

@[simp, grind =]
theorem isTwistedDAlembert_iff {K : Type*} [Add K] [Mul K] [OfNat K 2]
    (σ : S → S) (f : S → K) :
    IsTwistedDAlembert σ f ↔ ∀ x y : S, f (x * y) + f (σ y * x) = 2 * f x * f y := Iff.rfl

/-- Twisted Wilson functional equation `f (x * y) + f (σ y * x) = 2 * f x * g y`. -/
@[expose] def IsTwistedWilson {K : Type*} [Add K] [Mul K] [OfNat K 2]
    (σ : S → S) (f g : S → K) : Prop :=
  ∀ x y : S, f (x * y) + f (σ y * x) = 2 * f x * g y

/-- Definitional equality for `Semigroup.IsTwistedWilson`. -/
theorem isTwistedWilson_def {K : Type*} [Add K] [Mul K] [OfNat K 2]
    (σ : S → S) (f g : S → K) :
    IsTwistedWilson σ f g = ∀ x y : S, f (x * y) + f (σ y * x) = 2 * f x * g y := rfl

@[simp, grind =]
theorem isTwistedWilson_iff {K : Type*} [Add K] [Mul K] [OfNat K 2]
    (σ : S → S) (f g : S → K) :
    IsTwistedWilson σ f g ↔ ∀ x y : S, f (x * y) + f (σ y * x) = 2 * f x * g y := Iff.rfl

/-- Symmetric bilinear separation lemma: in an integral domain `K` with `2 ≠ 0`,
`f x * g y + f y * g x = 0` for all `x, y` implies `f = 0 ∨ g = 0`. -/
theorem eq_zero_or_eq_zero_of_mul_add_mul_comm_eq_zero {α K : Type*} [CommRing K] [IsDomain K]
    (h2 : (2 : K) ≠ 0) {f g : α → K} (h : ∀ x y : α, f x * g y + f y * g x = 0) :
    f = 0 ∨ g = 0 := by
  by_cases hf : f = 0
  · exact Or.inl hf
  · right
    have hex : ∃ x₀ : α, f x₀ ≠ 0 := Function.ne_iff.mp hf
    obtain ⟨x₀, hx₀⟩ := hex
    have hg₀ : g x₀ = 0 := by
      have hxx : (2 : K) * f x₀ * g x₀ = 0 := by linear_combination h x₀ x₀
      exact (mul_eq_zero.mp hxx).resolve_left (mul_ne_zero h2 hx₀)
    ext y
    have hxy := h x₀ y
    rw [hg₀, mul_zero, add_zero] at hxy
    exact (mul_eq_zero.mp hxy).resolve_left hx₀

end

end Basic

end Semigroup

namespace MulHom

section CommCodomain

variable {S α : Type*} [Mul S]

/-- Every magma homomorphism into a commutative magma is central. -/
theorem isCentral [CommMagma α] (χ : S →ₙ* α) : Semigroup.IsCentral (χ : S → α) :=
  fun x y ↦ by simp only [map_mul, mul_comm]

/-- Every magma homomorphism into a commutative semigroup is abelian. -/
theorem isAbelian [CommSemigroup α] (χ : S →ₙ* α) : Semigroup.IsAbelian (χ : S → α) :=
  ⟨χ.isCentral, fun x y z ↦ by simp only [map_mul, mul_right_comm]⟩

end CommCodomain

section LinearIndependence

variable {S R : Type*} [Mul S] [CommRing R] [IsDomain R]

/-- Artin–Dedekind linear independence for distinct nonzero magma homomorphisms
`χ : ι → (S →ₙ* R)` into an integral domain. -/
theorem linearIndependent_of_ne_zero {ι : Type*} {χ : ι → (S →ₙ* R)}
    (hinj : Function.Injective χ) (hne : ∀ i, (χ i : S → R) ≠ 0) :
    LinearIndependent R (fun i ↦ (χ i : S → R)) := by
  classical
  let : MulAction R R := DistribMulAction.toMulAction
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    intro c hc
    have hvanish : ∀ i ∈ s, c i = 0 := by
      intro i his
      have hne_i : χ i ≠ χ i₀ := fun h ↦ hi₀ (hinj h ▸ his)
      obtain ⟨a, ha⟩ : ∃ a : S, χ i a ≠ χ i₀ a := by
        by_contra! hcon; exact hne_i (MulHom.ext hcon)
      have hsum : ∑ j ∈ s, (c j * χ j a - c j * χ i₀ a) • (χ j : S → R) = 0 := by
        ext x
        calc
          (∑ j ∈ s, (c j * χ j a - c j * χ i₀ a) • (χ j : S → R)) x
              = (∑ j ∈ s, c j * χ j a * χ j x) - ∑ j ∈ s, c j * χ i₀ a * χ j x := by simp [sub_mul]
          _ = (∑ j ∈ insert i₀ s, c j * χ j a * χ j x) -
                ∑ j ∈ insert i₀ s, c j * χ i₀ a * χ j x := by simp [Finset.sum_insert hi₀]
          _ = (∑ j ∈ insert i₀ s, c j * (χ j a * χ j x)) -
                ∑ j ∈ insert i₀ s, χ i₀ a * (c j * χ j x) := by
                  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (∑ j ∈ insert i₀ s, c j • (χ j : S → R)) (a * x) -
                χ i₀ a * (∑ j ∈ insert i₀ s, c j • (χ j : S → R)) x := by simp [Finset.mul_sum]
          _ = 0 := by rw [hc]; simp
      have hzero := ih (fun j ↦ c j * χ j a - c j * χ i₀ a) hsum i his
      exact (mul_eq_zero.mp (by linear_combination hzero)).resolve_right (sub_ne_zero.mpr ha)
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · have hsum_s : ∑ i ∈ s, c i • (χ i : S → R) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hvanish i hi, zero_smul]
      have hsing := hc
      rw [Finset.sum_insert hi₀, hsum_s, add_zero] at hsing
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, χ j x₀ ≠ 0 := by by_contra! h0; exact hne j (funext h0)
      exact (mul_eq_zero.mp (by simpa using congrFun hsing x₀)).resolve_right hx₀
    · exact hvanish j hjs

/-- Two distinct nonzero magma homomorphisms `χ₁, χ₂ : S →ₙ* R` into an integral domain with
`2 ≠ 0` satisfying `χ₁ x + χ₁ (σ x) = χ₂ x + χ₂ (σ x)` for all `x` and a multiplicative
automorphism `σ : S ≃* S` must satisfy `χ₁ = χ₂.comp σ.toMulHom`. -/
theorem eq_comp_of_add_comp_eq_add_comp [NeZero (2 : R)] {χ₁ χ₂ : S →ₙ* R}
    (h₁ : (χ₁ : S → R) ≠ 0) (h₂ : (χ₂ : S → R) ≠ 0) (hne : χ₁ ≠ χ₂) (σ : S ≃* S)
    (h : ∀ x, χ₁ x + χ₁ (σ x) = χ₂ x + χ₂ (σ x)) :
    χ₁ = χ₂.comp σ.toMulHom := by
  classical
  by_contra hcomp
  have hne_comp : ∀ {ψ : S →ₙ* R}, (ψ : S → R) ≠ 0 → (ψ.comp σ.toMulHom : S → R) ≠ 0 :=
    fun hψ h0 ↦ hψ (funext fun x ↦ by
      simpa only [coe_comp, Function.comp_apply, MulEquiv.coe_toMulHom,
        MulEquiv.apply_symm_apply, Pi.zero_apply] using congrFun h0 (σ.symm x))
  let u₁ : {ψ : S →ₙ* R // (ψ : S → R) ≠ 0} := ⟨χ₁, h₁⟩
  let u₂ : {ψ : S →ₙ* R // (ψ : S → R) ≠ 0} := ⟨χ₁.comp σ.toMulHom, hne_comp h₁⟩
  let u₃ : {ψ : S →ₙ* R // (ψ : S → R) ≠ 0} := ⟨χ₂, h₂⟩
  let u₄ : {ψ : S →ₙ* R // (ψ : S → R) ≠ 0} := ⟨χ₂.comp σ.toMulHom, hne_comp h₂⟩
  let U : Finset {ψ : S →ₙ* R // (ψ : S → R) ≠ 0} := {u₁, u₂, u₃, u₄}
  let c : {ψ : S →ₙ* R // (ψ : S → R) ≠ 0} → R := fun u ↦
    (if u = u₁ then 1 else 0) + (if u = u₂ then 1 else 0) -
      (if u = u₃ then 1 else 0) - (if u = u₄ then 1 else 0)
  have hsingle : ∀ v ∈ U,
      ∑ u ∈ U, (if u = v then (1 : R) else 0) • (u.val : S → R) = (v.val : S → R) := by
    intro v hv
    rw [Finset.sum_eq_single v]
    · simp
    · intro _ _ hneu; simp [hneu]
    · intro hnot; exact absurd hv hnot
  have hsum : ∑ u ∈ U, c u • (u.val : S → R) = 0 := by
    calc
      ∑ u ∈ U, c u • (u.val : S → R)
          = (∑ u ∈ U, (if u = u₁ then (1 : R) else 0) • (u.val : S → R)) +
              (∑ u ∈ U, (if u = u₂ then (1 : R) else 0) • (u.val : S → R)) -
              (∑ u ∈ U, (if u = u₃ then (1 : R) else 0) • (u.val : S → R)) -
              (∑ u ∈ U, (if u = u₄ then (1 : R) else 0) • (u.val : S → R)) := by
                simp [c, add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (u₁.val : S → R) + (u₂.val : S → R) - (u₃.val : S → R) - (u₄.val : S → R) := by
            rw [hsingle u₁ (by simp [U]), hsingle u₂ (by simp [U]),
              hsingle u₃ (by simp [U]), hsingle u₄ (by simp [U])]
      _ = 0 := funext fun x ↦ by
            simp only [u₁, u₂, u₃, u₄, Pi.add_apply, Pi.sub_apply, coe_comp,
              Function.comp_apply, MulEquiv.coe_toMulHom, Pi.zero_apply]
            linear_combination h x
  have hli : LinearIndependent R (fun u : {ψ : S →ₙ* R // (ψ : S → R) ≠ 0} ↦ (u.val : S → R)) :=
    linearIndependent_of_ne_zero Subtype.coe_injective (fun u ↦ u.property)
  have hc1 : c u₁ = 0 := linearIndependent_iff'.mp hli U c hsum u₁ (by simp [U])
  have hu13 : u₁ ≠ u₃ := fun h13 ↦ hne (congrArg Subtype.val h13)
  have hu14 : u₁ ≠ u₄ := fun h14 ↦ hcomp (congrArg Subtype.val h14)
  simp only [c, ↓reduceIte, hu13, hu14] at hc1
  by_cases h12 : u₁ = u₂
  · rw [ite_eq_left h12] at hc1; exact NeZero.ne (2 : R) (by linear_combination hc1)
  · rw [ite_eq_right h12] at hc1; exact one_ne_zero (by linear_combination hc1)

/-- Two distinct nonzero magma homomorphisms `χ₁, χ₂ : S →ₙ* R` into an integral domain have
trivial linear-combination kernel: `∀ x, a * χ₁ x + b * χ₂ x = 0` implies `a = 0` and `b = 0`. -/
theorem eq_zero_of_add_mul_eq_zero {χ₁ χ₂ : S →ₙ* R}
    (h₁ : (χ₁ : S → R) ≠ 0) (h₂ : (χ₂ : S → R) ≠ 0) (hne : χ₁ ≠ χ₂)
    {a b : R} (h : ∀ x, a * χ₁ x + b * χ₂ x = 0) : a = 0 ∧ b = 0 := by
  let ψ : Bool → (S →ₙ* R) := fun t ↦ bif t then χ₁ else χ₂
  have hinj : Function.Injective ψ := fun t₁ t₂ ht ↦ by
    cases t₁ <;> cases t₂ <;> first | rfl | exact absurd ht hne | exact absurd ht.symm hne
  have hneψ : ∀ t : Bool, (ψ t : S → R) ≠ 0 := fun t ↦ by
    cases t <;> [exact h₂; exact h₁]
  have hli := linearIndependent_of_ne_zero hinj hneψ
  let c : Bool → R := fun t ↦ bif t then a else b
  have hzero : ∑ t ∈ (Finset.univ : Finset Bool), c t • (ψ t : S → R) = 0 := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_bool, c, ψ,
      Bool.cond_true, Bool.cond_false, Pi.zero_apply]
    simpa [add_comm] using h x
  have hcoeff := linearIndependent_iff'.mp hli Finset.univ c hzero
  exact ⟨hcoeff true (Finset.mem_univ _), hcoeff false (Finset.mem_univ _)⟩

end LinearIndependence

section Continuity

variable {S : Type*} [Semigroup S] [TopologicalSpace S] [ContinuousMul S]

/-- Stetkær's automatic continuity theorem: if a finite linear combination with nonzero complex
coefficients of pairwise distinct nonzero characters `S →ₙ* ℂ` is continuous on a topological
semigroup `S`, then each character appearing in the sum is continuous. -/
theorem continuous_of_continuous_sum {ι : Type*} (s : Finset ι) {χ : ι → (S →ₙ* ℂ)}
    {c : ι → ℂ} (hinj : Set.InjOn χ s) (hne : ∀ i ∈ s, (χ i : S → ℂ) ≠ 0)
    (hc : ∀ i ∈ s, c i ≠ 0) (hcont : Continuous (fun x ↦ ∑ i ∈ s, c i * χ i x)) :
    ∀ i ∈ s, Continuous (χ i : S → ℂ) := by
  classical
  have hstrong : ∀ n : ℕ, ∀ (t : Finset ι) (c' : ι → ℂ),
      t.card = n → Set.InjOn χ t → (∀ i ∈ t, (χ i : S → ℂ) ≠ 0) →
      (∀ i ∈ t, c' i ≠ 0) → Continuous (fun x ↦ ∑ i ∈ t, c' i * χ i x) →
      ∀ i ∈ t, Continuous (χ i : S → ℂ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t c' hcard htinj htne htc' htcont i₁ hi₁
      by_cases hempty : (t.erase i₁).Nonempty
      · obtain ⟨i₀, hi₀_erase⟩ := hempty
        have hi₀ : i₀ ∈ t := Finset.mem_of_mem_erase hi₀_erase
        have hi₀_ne : i₀ ≠ i₁ := Finset.ne_of_mem_erase hi₀_erase
        have hχne : χ i₁ ≠ χ i₀ := fun h ↦ hi₀_ne.symm (htinj hi₁ hi₀ h)
        obtain ⟨a, ha⟩ : ∃ a : S, χ i₁ a ≠ χ i₀ a := by
          by_contra! hcon; exact hχne (MulHom.ext hcon)
        let t' : Finset ι := (t.erase i₀).filter (fun j ↦ χ j a ≠ χ i₀ a)
        let c'' : ι → ℂ := fun j ↦ c' j * (χ j a - χ i₀ a)
        have ht'_sub_erase : t' ⊆ t.erase i₀ := Finset.filter_subset _ _
        have ht'_sub : t' ⊆ t := ht'_sub_erase.trans (Finset.erase_subset _ _)
        have ht'_card : t'.card < n := hcard ▸
          lt_of_le_of_lt (Finset.card_le_card ht'_sub_erase) (Finset.card_erase_lt_of_mem hi₀)
        have hi₁_t' : i₁ ∈ t' :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hi₀_ne.symm, hi₁⟩, ha⟩
        have hsum_t' : (fun x ↦ ∑ j ∈ t', c'' j * χ j x) =
            fun x ↦ (∑ j ∈ t, c' j * χ j (x * a)) - χ i₀ a * (∑ j ∈ t, c' j * χ j x) := by
          ext x
          have hfilter : ∑ j ∈ t', c'' j * χ j x = ∑ j ∈ t.erase i₀, c'' j * χ j x := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs with hj
            · rfl
            · push Not at hj; simp [c'', hj]
          have herase : ∑ j ∈ t.erase i₀, c'' j * χ j x = ∑ j ∈ t, c'' j * χ j x :=
            (Finset.sum_erase_eq_sub hi₀).trans (by simp [c''])
          rw [hfilter, herase, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [c'', map_mul]; ring
        have ht'cont : Continuous (fun x ↦ ∑ j ∈ t', c'' j * χ j x) := by
          rw [hsum_t']
          exact (htcont.comp (continuous_mul_const a)).sub (continuous_const.mul htcont)
        exact ih t'.card ht'_card t' c'' rfl (htinj.mono ht'_sub)
          (fun j hj ↦ htne j (ht'_sub hj))
          (fun j hj ↦ mul_ne_zero (htc' j (ht'_sub hj))
            (sub_ne_zero.mpr (Finset.mem_filter.mp hj).2))
          ht'cont i₁ hi₁_t'
      · rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hsing : t = {i₁} := by
          ext j; simp only [Finset.mem_singleton]
          refine ⟨fun hj ↦ ?_, fun hj ↦ hj ▸ hi₁⟩
          by_contra hne_j
          exact Finset.notMem_empty j (hempty ▸ Finset.mem_erase.mpr ⟨hne_j, hj⟩)
        have hfun : (χ i₁ : S → ℂ) = fun x ↦ (c' i₁)⁻¹ * ∑ j ∈ t, c' j * χ j x :=
          funext fun x ↦ by rw [hsing, Finset.sum_singleton, inv_mul_cancel_left₀ (htc' i₁ hi₁)]
        rw [hfun]; exact continuous_const.mul htcont
  exact hstrong s.card s c rfl hinj hne hc hcont

/-- Automatic continuity of two distinct nonzero complex characters appearing with nonzero
coefficients in a continuous linear combination on a topological semigroup `S`. -/
theorem continuous_of_continuous_pair_sum {χ₁ χ₂ : S →ₙ* ℂ} {g : S → ℂ} {a b : ℂ}
    (h₁ : (χ₁ : S → ℂ) ≠ 0) (h₂ : (χ₂ : S → ℂ) ≠ 0) (hne : χ₁ ≠ χ₂)
    (ha : a ≠ 0) (hb : b ≠ 0) (hg : Continuous g)
    (heq : ∀ x, g x = a * χ₁ x + b * χ₂ x) :
    Continuous (χ₁ : S → ℂ) ∧ Continuous (χ₂ : S → ℂ) := by
  let ψ : Bool → (S →ₙ* ℂ) := fun t ↦ bif t then χ₁ else χ₂
  let coef : Bool → ℂ := fun t ↦ bif t then a else b
  have hinj : Set.InjOn ψ (Finset.univ : Finset Bool) := fun t₁ _ t₂ _ ht ↦ by
    cases t₁ <;> cases t₂ <;> first | rfl | exact absurd ht hne | exact absurd ht.symm hne
  have hsum : Continuous (fun x ↦ ∑ t ∈ (Finset.univ : Finset Bool), coef t * ψ t x) := by
    rw [show (fun x ↦ ∑ t ∈ (Finset.univ : Finset Bool), coef t * ψ t x) = g from funext fun x ↦ by
      simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, coef, ψ, heq x]]
    exact hg
  have hres := continuous_of_continuous_sum Finset.univ hinj (fun t _ ↦ Bool.rec h₂ h₁ t)
    (fun t _ ↦ Bool.rec hb ha t) hsum
  exact ⟨hres true (Finset.mem_univ _), hres false (Finset.mem_univ _)⟩

end Continuity

section IdealLayerCore

variable {S R : Type*} [Mul S]

/-- A multiplicative map `χ : S →ₙ* R` is **exponential** if it does not vanish identically. -/
@[expose] def IsExponential [Mul R] [Zero R] (χ : S →ₙ* R) : Prop := ∃ x : S, χ x ≠ 0

/-- Characterization of `MulHom.IsExponential`. -/
theorem isExponential_iff [Mul R] [Zero R] (χ : S →ₙ* R) :
    χ.IsExponential ↔ ∃ x : S, χ x ≠ 0 := Iff.rfl

/-- `χ.IsExponential` is equivalent to `(χ : S → R) ≠ 0`. -/
theorem isExponential_iff_ne_zero [Mul R] [Zero R] (χ : S →ₙ* R) :
    χ.IsExponential ↔ (χ : S → R) ≠ 0 := Function.ne_iff.symm

/-- Precomposing an exponential map with a multiplicative equivalence yields an exponential map. -/
theorem IsExponential.comp_mulEquiv [Mul R] [Zero R] {χ : S →ₙ* R} (hχ : χ.IsExponential)
    (σ : S ≃* S) : (χ.comp σ.toMulHom).IsExponential :=
  let ⟨x, hx⟩ := hχ; ⟨σ.symm x, by simpa only [coe_comp, Function.comp_apply,
    MulEquiv.coe_toMulHom, MulEquiv.apply_symm_apply] using hx⟩

/-- The **null ideal** `I_χ = {x : S | χ x = 0}` of a magma homomorphism `χ : S →ₙ* R`. -/
@[expose] def nullIdeal [Mul R] [Zero R] (χ : S →ₙ* R) : Set S := {x : S | χ x = 0}

/-- Definitional equality for `MulHom.nullIdeal`. -/
theorem nullIdeal_def [Mul R] [Zero R] (χ : S →ₙ* R) : χ.nullIdeal = {x : S | χ x = 0} := rfl

@[simp, grind =]
theorem mem_nullIdeal_iff [Mul R] [Zero R] (χ : S →ₙ* R) {x : S} : x ∈ χ.nullIdeal ↔ χ x = 0 :=
  Iff.rfl

/-- Left ideal absorption for `MulHom.nullIdeal`. -/
theorem mul_mem_nullIdeal_left [MulZeroClass R] (χ : S →ₙ* R) (u : S) {x : S}
    (hx : x ∈ χ.nullIdeal) : u * x ∈ χ.nullIdeal := by
  simp only [mem_nullIdeal_iff, map_mul] at hx ⊢; rw [hx, mul_zero]

/-- Right ideal absorption for `MulHom.nullIdeal`. -/
theorem mul_mem_nullIdeal_right [MulZeroClass R] (χ : S →ₙ* R) {x : S} (v : S)
    (hx : x ∈ χ.nullIdeal) : x * v ∈ χ.nullIdeal := by
  simp only [mem_nullIdeal_iff, map_mul] at hx ⊢; rw [hx, zero_mul]

/-- Primality of `MulHom.nullIdeal` over a domain without zero divisors. -/
theorem mul_mem_nullIdeal_iff [MulZeroClass R] [NoZeroDivisors R] (χ : S →ₙ* R) {x y : S} :
    x * y ∈ χ.nullIdeal ↔ x ∈ χ.nullIdeal ∨ y ∈ χ.nullIdeal := by
  simp only [mem_nullIdeal_iff, map_mul, mul_eq_zero]

/-- The **non-null subsemigroup** `S \ I_χ` of elements where `χ` is nonzero. -/
@[expose] def nonNullSubsemigroup [MulZeroClass R] [NoZeroDivisors R] (χ : S →ₙ* R) :
    Subsemigroup S where
  carrier := {x : S | χ x ≠ 0}
  mul_mem' hx hy := by simp only [Set.mem_ofPred_eq, map_mul] at hx hy ⊢; exact mul_ne_zero hx hy

@[simp]
theorem coe_nonNullSubsemigroup [MulZeroClass R] [NoZeroDivisors R] (χ : S →ₙ* R) :
    (χ.nonNullSubsemigroup : Set S) = (χ.nullIdeal)ᶜ := rfl

@[simp, grind =]
theorem mem_nonNullSubsemigroup_iff [MulZeroClass R] [NoZeroDivisors R] (χ : S →ₙ* R) {x : S} :
    x ∈ χ.nonNullSubsemigroup ↔ χ x ≠ 0 := Iff.rfl

/-- Restricted additivity on `(χ.nullIdeal)ᶜ` is equivalent to `Semigroup.IsAdditive` on
`↥χ.nonNullSubsemigroup`. -/
theorem isAdditiveOn_compl_nullIdeal_iff [MulZeroClass R] [NoZeroDivisors R] {α : Type*} [Add α]
    (χ : S →ₙ* R) (A : S → α) :
    Semigroup.IsAdditiveOn (χ.nullIdeal)ᶜ A ↔
      Semigroup.IsAdditive (fun u : ↥χ.nonNullSubsemigroup ↦ A u.val) := by
  constructor
  · intro hA u v; exact hA u.val u.property v.val v.property
  · intro hA x hx y hy; exact hA ⟨x, hx⟩ ⟨y, hy⟩

/-- The **prime layer** `P_χ` of `χ`: elements `p ∈ I_χ \ I_χ²` such that `u * p`, `p * v`, and
`u * p * v` remain in `I_χ \ I_χ²` for all `u, v ∉ I_χ`. -/
@[expose] def primeLayer [Mul R] [Zero R] (χ : S →ₙ* R) : Set S :=
  {p : S | p ∈ χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal ∧
    ∀ u ∉ χ.nullIdeal, ∀ v ∉ χ.nullIdeal,
      u * p ∈ χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal ∧
      p * v ∈ χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal ∧
      u * p * v ∈ χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal}

/-- Definitional equality for `MulHom.primeLayer`. -/
theorem primeLayer_def [Mul R] [Zero R] (χ : S →ₙ* R) :
    χ.primeLayer =
      {p : S | p ∈ χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal ∧
        ∀ u ∉ χ.nullIdeal, ∀ v ∉ χ.nullIdeal,
          u * p ∈ χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal ∧
          p * v ∈ χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal ∧
          u * p * v ∈ χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal} := rfl

/-- Membership characterization for `MulHom.primeLayer`. -/
theorem mem_primeLayer_iff [Mul R] [Zero R] (χ : S →ₙ* R) {p : S} :
    p ∈ χ.primeLayer ↔
      p ∈ χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal ∧
      ∀ u ∉ χ.nullIdeal, ∀ v ∉ χ.nullIdeal,
        u * p ∈ χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal ∧
        p * v ∈ χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal ∧
        u * p * v ∈ χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal := Iff.rfl

/-- Every element of `χ.primeLayer` lies in `χ.nullIdeal`. -/
theorem primeLayer_subset_nullIdeal [Mul R] [Zero R] (χ : S →ₙ* R) :
    χ.primeLayer ⊆ χ.nullIdeal := fun _ hp ↦ hp.1.1

/-- `χ.primeLayer` is disjoint from `Semigroup.sqSet χ.nullIdeal`. -/
theorem disjoint_primeLayer_sqSet_nullIdeal [Mul R] [Zero R] (χ : S →ₙ* R) :
    Disjoint χ.primeLayer (Semigroup.sqSet χ.nullIdeal) :=
  Set.disjoint_left.mpr fun _ hp ↦ hp.1.2

end IdealLayerCore

section PrimeLayerClosure

variable {S R : Type*} [Semigroup S] [MulZeroClass R] [NoZeroDivisors R]

private lemma mul_notMem_nullIdeal {χ : S →ₙ* R} {u v : S}
    (hu : u ∉ χ.nullIdeal) (hv : v ∉ χ.nullIdeal) : u * v ∉ χ.nullIdeal :=
  (χ.mul_mem_nullIdeal_iff).not.mpr (not_or.mpr ⟨hu, hv⟩)

/-- Left multiplication by a non-null element preserves `χ.primeLayer`. -/
theorem mul_left_mem_primeLayer (χ : S →ₙ* R) {p u : S}
    (hp : p ∈ χ.primeLayer) (hu : u ∉ χ.nullIdeal) : u * p ∈ χ.primeLayer := by
  refine ⟨(hp.2 u hu u hu).1, fun u' hu' v' hv' ↦ ⟨?_, (hp.2 u hu v' hv').2.2, ?_⟩⟩
  · rw [← mul_assoc]; exact (hp.2 (u' * u) (mul_notMem_nullIdeal hu' hu) v' hv').1
  · rw [← mul_assoc]; exact (hp.2 (u' * u) (mul_notMem_nullIdeal hu' hu) v' hv').2.2

/-- Right multiplication by a non-null element preserves `χ.primeLayer`. -/
theorem mul_right_mem_primeLayer (χ : S →ₙ* R) {p v : S}
    (hp : p ∈ χ.primeLayer) (hv : v ∉ χ.nullIdeal) : p * v ∈ χ.primeLayer := by
  refine ⟨(hp.2 v hv v hv).2.1, fun u' hu' v' hv' ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [← mul_assoc]; exact (hp.2 u' hu' v hv).2.2
  · rw [mul_assoc]; exact (hp.2 u' hu' (v * v') (mul_notMem_nullIdeal hv hv')).2.1
  · have heq : u' * (p * v) * v' = u' * p * (v * v') := by
      rw [← mul_assoc u' p v, mul_assoc (u' * p) v v']
    rw [heq]; exact (hp.2 u' hu' (v * v') (mul_notMem_nullIdeal hv hv')).2.2

/-- Two-sided multiplication by non-null elements preserves `χ.primeLayer`. -/
theorem mul_lr_mem_primeLayer (χ : S →ₙ* R) {p u v : S}
    (hp : p ∈ χ.primeLayer) (hu : u ∉ χ.nullIdeal) (hv : v ∉ χ.nullIdeal) :
    u * p * v ∈ χ.primeLayer :=
  χ.mul_right_mem_primeLayer (χ.mul_left_mem_primeLayer hp hu) hv

end PrimeLayerClosure

section Invariance

variable {S R : Type*} [Mul S] [Mul R] [Zero R] {χ : S →ₙ* R} {σ : S ≃* S}

/-- An automorphism `σ` satisfying `χ ∘ σ = χ` preserves membership in `χ.nullIdeal`. -/
theorem mem_nullIdeal_apply_iff (hχ : χ.comp σ.toMulHom = χ) {x : S} :
    σ x ∈ χ.nullIdeal ↔ x ∈ χ.nullIdeal := by
  have h := DFunLike.congr_fun hχ x
  simp only [mem_nullIdeal_iff, coe_comp, Function.comp_apply, MulEquiv.coe_toMulHom] at h ⊢
  rw [h]

/-- Set-image invariance of `χ.nullIdeal` under a `χ`-preserving automorphism. -/
theorem image_nullIdeal (hχ : χ.comp σ.toMulHom = χ) : σ '' χ.nullIdeal = χ.nullIdeal := by
  ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (mem_nullIdeal_apply_iff hχ).mpr hx, fun hy ↦ ?_⟩
  exact ⟨σ.symm y, (mem_nullIdeal_apply_iff hχ).mp
    (by simpa only [MulEquiv.apply_symm_apply] using hy), σ.apply_symm_apply y⟩

/-- Set-image invariance of `Set.univ \ χ.nullIdeal` under a `χ`-preserving automorphism. -/
theorem image_compl_nullIdeal (hχ : χ.comp σ.toMulHom = χ) :
    σ '' (Set.univ \ χ.nullIdeal) = Set.univ \ χ.nullIdeal := by
  rw [Set.image_sdiff σ.injective, Set.image_univ_of_surjective σ.surjective, image_nullIdeal hχ]

/-- Set-image invariance of `(χ.nullIdeal)ᶜ` under a `χ`-preserving automorphism. -/
theorem image_nullIdeal_compl (hχ : χ.comp σ.toMulHom = χ) :
    σ '' (χ.nullIdeal)ᶜ = (χ.nullIdeal)ᶜ := by
  rw [Set.image_compl_eq σ.bijective, image_nullIdeal hχ]

/-- Set-image invariance of `χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal` under `σ`. -/
theorem image_nullIdeal_diff_sqSet (hχ : χ.comp σ.toMulHom = χ) :
    σ '' (χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal) =
      χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal := by
  rw [Set.image_sdiff σ.injective, image_nullIdeal hχ, Semigroup.image_sqSet_mulEquiv,
    image_nullIdeal hχ]

private lemma mem_nullIdeal_diff_sqSet_apply_iff (hχ : χ.comp σ.toMulHom = χ) {x : S} :
    σ x ∈ χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal ↔
      x ∈ χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal := by
  refine ⟨fun h ↦ σ.injective.mem_set_image.mp ?_, fun h ↦ ?_⟩
  · rwa [image_nullIdeal_diff_sqSet hχ]
  · rw [← image_nullIdeal_diff_sqSet hχ]; exact ⟨x, h, rfl⟩

/-- An automorphism `σ` satisfying `χ ∘ σ = χ` preserves membership in `χ.primeLayer`. -/
theorem mem_primeLayer_apply_iff (hχ : χ.comp σ.toMulHom = χ) {x : S} :
    σ x ∈ χ.primeLayer ↔ x ∈ χ.primeLayer := by
  constructor
  · intro hσx
    refine ⟨(mem_nullIdeal_diff_sqSet_apply_iff hχ).mp hσx.1, fun u hu v hv ↦ ?_⟩
    have h := hσx.2 (σ u) (fun hu' ↦ hu ((mem_nullIdeal_apply_iff hχ).mp hu'))
      (σ v) (fun hv' ↦ hv ((mem_nullIdeal_apply_iff hχ).mp hv'))
    refine ⟨?_, ?_, ?_⟩
    · rw [← mem_nullIdeal_diff_sqSet_apply_iff hχ, map_mul]; exact h.1
    · rw [← mem_nullIdeal_diff_sqSet_apply_iff hχ, map_mul]; exact h.2.1
    · rw [← mem_nullIdeal_diff_sqSet_apply_iff hχ, map_mul, map_mul]; exact h.2.2
  · intro hx
    refine ⟨(mem_nullIdeal_diff_sqSet_apply_iff hχ).mpr hx.1, fun u' hu' v' hv' ↦ ?_⟩
    have hu : σ.symm u' ∉ χ.nullIdeal := fun h ↦
      hu' (by simpa only [MulEquiv.apply_symm_apply] using (mem_nullIdeal_apply_iff hχ).mpr h)
    have hv : σ.symm v' ∉ χ.nullIdeal := fun h ↦
      hv' (by simpa only [MulEquiv.apply_symm_apply] using (mem_nullIdeal_apply_iff hχ).mpr h)
    have h := hx.2 (σ.symm u') hu (σ.symm v') hv
    exact ⟨by simpa only [map_mul, MulEquiv.apply_symm_apply] using
        (mem_nullIdeal_diff_sqSet_apply_iff hχ).mpr h.1,
      by simpa only [map_mul, MulEquiv.apply_symm_apply] using
        (mem_nullIdeal_diff_sqSet_apply_iff hχ).mpr h.2.1,
      by simpa only [map_mul, MulEquiv.apply_symm_apply] using
        (mem_nullIdeal_diff_sqSet_apply_iff hχ).mpr h.2.2⟩

/-- Set-image invariance of `χ.primeLayer` under a `χ`-preserving automorphism. -/
theorem image_primeLayer (hχ : χ.comp σ.toMulHom = χ) : σ '' χ.primeLayer = χ.primeLayer := by
  ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (mem_primeLayer_apply_iff hχ).mpr hx, fun hy ↦ ?_⟩
  exact ⟨σ.symm y, (mem_primeLayer_apply_iff hχ).mp
    (by simpa only [MulEquiv.apply_symm_apply] using hy), σ.apply_symm_apply y⟩

/-- Set-image invariance of `χ.nullIdeal \ χ.primeLayer` under a `χ`-preserving automorphism. -/
theorem image_nullIdeal_diff_primeLayer (hχ : χ.comp σ.toMulHom = χ) :
    σ '' (χ.nullIdeal \ χ.primeLayer) = χ.nullIdeal \ χ.primeLayer := by
  rw [Set.image_sdiff σ.injective, image_nullIdeal hχ, image_primeLayer hχ]

/-- Equivalence of `↥χ.primeLayer` induced by a `χ`-preserving semigroup automorphism. -/
@[expose] def primeLayerEquiv (χ : S →ₙ* R) (σ : S ≃* S) (hχ : χ.comp σ.toMulHom = χ) :
    ↥χ.primeLayer ≃ ↥χ.primeLayer where
  toFun p := ⟨σ p.val, (mem_primeLayer_apply_iff hχ).mpr p.property⟩
  invFun p := ⟨σ.symm p.val, (mem_primeLayer_apply_iff hχ).mp
    (by simpa only [MulEquiv.apply_symm_apply] using p.property)⟩
  left_inv p := Subtype.ext (σ.symm_apply_apply p.val)
  right_inv p := Subtype.ext (σ.apply_symm_apply p.val)

@[simp]
theorem coe_primeLayerEquiv_apply (χ : S →ₙ* R) (σ : S ≃* S) (hχ : χ.comp σ.toMulHom = χ)
    (p : ↥χ.primeLayer) : ((χ.primeLayerEquiv σ hχ p : ↥χ.primeLayer) : S) = σ p.val := rfl

@[simp]
theorem coe_primeLayerEquiv_symm_apply (χ : S →ₙ* R) (σ : S ≃* S) (hχ : χ.comp σ.toMulHom = χ)
    (p : ↥χ.primeLayer) : (((χ.primeLayerEquiv σ hχ).symm p : ↥χ.primeLayer) : S) = σ.symm p.val :=
  rfl

/-- Forward evaluation of `MulHom.primeLayerEquiv`. -/
theorem primeLayerEquiv_apply (χ : S →ₙ* R) (σ : S ≃* S) (hχ : χ.comp σ.toMulHom = χ)
    (p : ↥χ.primeLayer) :
    χ.primeLayerEquiv σ hχ p = ⟨σ p.val, (mem_primeLayer_apply_iff hχ).mpr p.property⟩ := rfl

/-- Inverse evaluation of `MulHom.primeLayerEquiv`. -/
theorem primeLayerEquiv_symm_apply (χ : S →ₙ* R) (σ : S ≃* S) (hχ : χ.comp σ.toMulHom = χ)
    (p : ↥χ.primeLayer) :
    (χ.primeLayerEquiv σ hχ).symm p =
      ⟨σ.symm p.val, (mem_primeLayer_apply_iff hχ).mp
        (by simpa only [MulEquiv.apply_symm_apply] using p.property)⟩ := rfl

end Invariance

section NonNullEquiv

variable {S R : Type*} [Mul S] [MulZeroClass R] [NoZeroDivisors R]

/-- Semigroup automorphism of `↥χ.nonNullSubsemigroup` induced by a `χ`-preserving semigroup
automorphism of `S`. -/
@[expose] def nonNullEquiv (χ : S →ₙ* R) (σ : S ≃* S) (hχ : χ.comp σ.toMulHom = χ) :
    ↥χ.nonNullSubsemigroup ≃* ↥χ.nonNullSubsemigroup where
  toFun u := ⟨σ u.val, fun h ↦ u.property ((mem_nullIdeal_apply_iff hχ).mp h)⟩
  invFun u := ⟨σ.symm u.val, fun h ↦ u.property (by
    have h' : σ (σ.symm u.val) ∈ χ.nullIdeal := (mem_nullIdeal_apply_iff hχ).mpr h
    rwa [MulEquiv.apply_symm_apply] at h')⟩
  left_inv u := Subtype.ext (σ.symm_apply_apply u.val)
  right_inv u := Subtype.ext (σ.apply_symm_apply u.val)
  map_mul' u v := Subtype.ext (map_mul σ u.val v.val)

@[simp]
theorem coe_nonNullEquiv_apply (χ : S →ₙ* R) (σ : S ≃* S) (hχ : χ.comp σ.toMulHom = χ)
    (u : ↥χ.nonNullSubsemigroup) :
    ((χ.nonNullEquiv σ hχ u : ↥χ.nonNullSubsemigroup) : S) = σ u.val := rfl

@[simp]
theorem coe_nonNullEquiv_symm_apply (χ : S →ₙ* R) (σ : S ≃* S) (hχ : χ.comp σ.toMulHom = χ)
    (u : ↥χ.nonNullSubsemigroup) :
    (((χ.nonNullEquiv σ hχ).symm u : ↥χ.nonNullSubsemigroup) : S) = σ.symm u.val := rfl

/-- Forward evaluation of `MulHom.nonNullEquiv`. -/
theorem nonNullEquiv_apply (χ : S →ₙ* R) (σ : S ≃* S) (hχ : χ.comp σ.toMulHom = χ)
    (u : ↥χ.nonNullSubsemigroup) :
    χ.nonNullEquiv σ hχ u = ⟨σ u.val, fun h ↦ u.property ((mem_nullIdeal_apply_iff hχ).mp h)⟩ :=
  Subtype.ext rfl

/-- Inverse evaluation of `MulHom.nonNullEquiv`. -/
theorem nonNullEquiv_symm_apply (χ : S →ₙ* R) (σ : S ≃* S) (hχ : χ.comp σ.toMulHom = χ)
    (u : ↥χ.nonNullSubsemigroup) :
    (χ.nonNullEquiv σ hχ).symm u =
      ⟨σ.symm u.val, fun h ↦ u.property (by
        have h' : σ (σ.symm u.val) ∈ χ.nullIdeal := (mem_nullIdeal_apply_iff hχ).mpr h
        rwa [MulEquiv.apply_symm_apply] at h')⟩ := Subtype.ext rfl

end NonNullEquiv

section NonPrimeAnnihilated

variable {S R : Type*} [Mul S]

/-- Non-prime annihilation condition (Condition `(II)`) for `ρ : ↥χ.primeLayer → R`: products of
elements of `I_χ \ P_χ` with non-null elements vanish whenever they land in `P_χ`. -/
@[expose] def IsNonPrimeAnnihilated [Mul R] [Zero R] (χ : S →ₙ* R) (ρ : ↥χ.primeLayer → R) :
    Prop :=
  ∀ x ∈ χ.nullIdeal \ χ.primeLayer, ∀ y ∉ χ.nullIdeal,
    (∀ hxy : x * y ∈ χ.primeLayer, ρ ⟨x * y, hxy⟩ = 0) ∧
    (∀ hyx : y * x ∈ χ.primeLayer, ρ ⟨y * x, hyx⟩ = 0)

/-- Definitional equality for `MulHom.IsNonPrimeAnnihilated`. -/
theorem isNonPrimeAnnihilated_def [Mul R] [Zero R] (χ : S →ₙ* R) (ρ : ↥χ.primeLayer → R) :
    χ.IsNonPrimeAnnihilated ρ =
      ∀ x ∈ χ.nullIdeal \ χ.primeLayer, ∀ y ∉ χ.nullIdeal,
        (∀ hxy : x * y ∈ χ.primeLayer, ρ ⟨x * y, hxy⟩ = 0) ∧
        (∀ hyx : y * x ∈ χ.primeLayer, ρ ⟨y * x, hyx⟩ = 0) := rfl

@[simp, grind =]
theorem isNonPrimeAnnihilated_iff [Mul R] [Zero R] (χ : S →ₙ* R) (ρ : ↥χ.primeLayer → R) :
    χ.IsNonPrimeAnnihilated ρ ↔
      ∀ x ∈ χ.nullIdeal \ χ.primeLayer, ∀ y ∉ χ.nullIdeal,
        (∀ hxy : x * y ∈ χ.primeLayer, ρ ⟨x * y, hxy⟩ = 0) ∧
        (∀ hyx : y * x ∈ χ.primeLayer, ρ ⟨y * x, hyx⟩ = 0) := Iff.rfl

end NonPrimeAnnihilated

section PiecewiseExtensionDefs

variable {S R : Type*} [Mul S] [CommRing R] [IsDomain R]

/-- Piecewise ideal-layer extension `f : S → R` attached to a character `χ : S →ₙ* R`, an
additive function `A : ↥χ.nonNullSubsemigroup → R`, and a prime-layer profile
`ρ : ↥χ.primeLayer → R`, equal to `χ x * A ⟨x, hx⟩` off `I_χ`, `ρ ⟨x, hp⟩` on `P_χ`, and `0` on
`I_χ \ P_χ`. -/
@[expose] noncomputable def idealLayerExt (χ : S →ₙ* R) (A : ↥χ.nonNullSubsemigroup → R)
    (ρ : ↥χ.primeLayer → R) (x : S) : R := by
  classical
  exact if hx : x ∈ χ.nonNullSubsemigroup then χ x * A ⟨x, hx⟩
    else if hp : x ∈ χ.primeLayer then ρ ⟨x, hp⟩ else 0

/-- Definitional equality for `MulHom.idealLayerExt`. -/
theorem idealLayerExt_def (χ : S →ₙ* R) (A : ↥χ.nonNullSubsemigroup → R)
    (ρ : ↥χ.primeLayer → R) (x : S) :
    χ.idealLayerExt A ρ x = by
      classical
      exact if hx : x ∈ χ.nonNullSubsemigroup then χ x * A ⟨x, hx⟩
        else if hp : x ∈ χ.primeLayer then ρ ⟨x, hp⟩ else 0 := rfl

@[simp]
theorem idealLayerExt_of_mem_nonNull (χ : S →ₙ* R) (A : ↥χ.nonNullSubsemigroup → R)
    (ρ : ↥χ.primeLayer → R) {x : S} (hx : x ∈ χ.nonNullSubsemigroup) :
    χ.idealLayerExt A ρ x = χ x * A ⟨x, hx⟩ := by
  classical exact dite_eq_left hx

/-- Evaluation of `MulHom.idealLayerExt` outside `χ.nullIdeal`. -/
theorem idealLayerExt_of_not_mem_nullIdeal (χ : S →ₙ* R) (A : ↥χ.nonNullSubsemigroup → R)
    (ρ : ↥χ.primeLayer → R) {x : S} (hx : x ∉ χ.nullIdeal) :
    χ.idealLayerExt A ρ x = χ x * A ⟨x, hx⟩ :=
  χ.idealLayerExt_of_mem_nonNull A ρ hx

@[simp]
theorem idealLayerExt_of_mem_primeLayer (χ : S →ₙ* R) (A : ↥χ.nonNullSubsemigroup → R)
    (ρ : ↥χ.primeLayer → R) {x : S} (hx : x ∈ χ.primeLayer) :
    χ.idealLayerExt A ρ x = ρ ⟨x, hx⟩ := by
  classical
  have hnot : x ∉ χ.nonNullSubsemigroup := by
    rw [mem_nonNullSubsemigroup_iff, not_not]; exact χ.primeLayer_subset_nullIdeal hx
  rw [idealLayerExt, dite_eq_right hnot, dite_eq_left hx]

@[simp]
theorem idealLayerExt_of_mem_nullIdeal_diff_primeLayer (χ : S →ₙ* R)
    (A : ↥χ.nonNullSubsemigroup → R) (ρ : ↥χ.primeLayer → R) {x : S}
    (hx : x ∈ χ.nullIdeal \ χ.primeLayer) :
    χ.idealLayerExt A ρ x = 0 := by
  classical
  have hnot₁ : x ∉ χ.nonNullSubsemigroup := by
    rw [mem_nonNullSubsemigroup_iff, not_not]; exact hx.1
  rw [idealLayerExt, dite_eq_right hnot₁, dite_eq_right hx.2]

@[simp]
theorem idealLayerExt_zero_zero (χ : S →ₙ* R) : χ.idealLayerExt 0 0 = 0 := by
  ext x; classical dsimp [idealLayerExt]; split_ifs <;> simp

@[simp]
theorem idealLayerExt_ne_zero_iff (χ : S →ₙ* R) (A : ↥χ.nonNullSubsemigroup → R)
    (ρ : ↥χ.primeLayer → R) :
    χ.idealLayerExt A ρ ≠ 0 ↔ A ≠ 0 ∨ ρ ≠ 0 := by
  refine ⟨fun hne ↦ ?_, ?_⟩
  · by_contra hcon; push Not at hcon
    exact hne (by rw [hcon.1, hcon.2, idealLayerExt_zero_zero])
  · rintro (hA | hρ) h0
    · exact hA (funext fun u ↦ by
        have hu := congrFun h0 u.val
        rw [idealLayerExt_of_mem_nonNull _ _ _ u.property, Pi.zero_apply, mul_eq_zero] at hu
        exact hu.resolve_left u.property)
    · exact hρ (funext fun p ↦ by
        have hp := congrFun h0 p.val
        rwa [idealLayerExt_of_mem_primeLayer _ _ _ p.property, Pi.zero_apply] at hp)

/-- Equivalence between `MulHom.IsNonPrimeAnnihilated` and annihilation of mixed products under
`MulHom.idealLayerExt`. -/
theorem isNonPrimeAnnihilated_iff_idealLayerExt (χ : S →ₙ* R)
    (A : ↥χ.nonNullSubsemigroup → R) (ρ : ↥χ.primeLayer → R) :
    χ.IsNonPrimeAnnihilated ρ ↔
      ∀ x ∈ χ.nullIdeal \ χ.primeLayer, ∀ y ∉ χ.nullIdeal,
        χ.idealLayerExt A ρ (x * y) = 0 ∧ χ.idealLayerExt A ρ (y * x) = 0 := by
  constructor
  · intro h x hx y hy
    refine ⟨?_, ?_⟩
    · by_cases hxy : x * y ∈ χ.primeLayer
      · rw [idealLayerExt_of_mem_primeLayer _ _ _ hxy]; exact (h x hx y hy).1 hxy
      · exact idealLayerExt_of_mem_nullIdeal_diff_primeLayer _ _ _
          ⟨χ.mul_mem_nullIdeal_right y hx.1, hxy⟩
    · by_cases hyx : y * x ∈ χ.primeLayer
      · rw [idealLayerExt_of_mem_primeLayer _ _ _ hyx]; exact (h x hx y hy).2 hyx
      · exact idealLayerExt_of_mem_nullIdeal_diff_primeLayer _ _ _
          ⟨χ.mul_mem_nullIdeal_left y hx.1, hyx⟩
  · intro h x hx y hy
    refine ⟨fun hxy ↦ ?_, fun hyx ↦ ?_⟩
    · simpa only [idealLayerExt_of_mem_primeLayer _ _ _ hxy] using (h x hx y hy).1
    · simpa only [idealLayerExt_of_mem_primeLayer _ _ _ hyx] using (h x hx y hy).2

end PiecewiseExtensionDefs

section PiecewiseExtension

variable {S R : Type*} [Semigroup S] [CommRing R] [IsDomain R]

/-- Prime-layer multiplier compatibility condition (Condition `(I)`) for `ρ : ↥χ.primeLayer → R`:
multiplying `p ∈ P_χ` on the left, right, or both sides by non-null elements multiplies `ρ p` by
the corresponding character values. -/
@[expose] def IsPrimeLayerMultiplier (χ : S →ₙ* R) (ρ : ↥χ.primeLayer → R) : Prop :=
  ∀ (p : ↥χ.primeLayer) (u v : ↥χ.nonNullSubsemigroup),
    ρ ⟨u.val * p.val, χ.mul_left_mem_primeLayer p.property u.property⟩ = ρ p * χ u.val ∧
    ρ ⟨p.val * v.val, χ.mul_right_mem_primeLayer p.property v.property⟩ = ρ p * χ v.val ∧
    ρ ⟨u.val * p.val * v.val, χ.mul_lr_mem_primeLayer p.property u.property v.property⟩ =
      ρ p * χ (u.val * v.val)

/-- Definitional equality for `MulHom.IsPrimeLayerMultiplier`. -/
theorem isPrimeLayerMultiplier_def (χ : S →ₙ* R) (ρ : ↥χ.primeLayer → R) :
    χ.IsPrimeLayerMultiplier ρ =
      ∀ (p : ↥χ.primeLayer) (u v : ↥χ.nonNullSubsemigroup),
        ρ ⟨u.val * p.val, χ.mul_left_mem_primeLayer p.property u.property⟩ = ρ p * χ u.val ∧
        ρ ⟨p.val * v.val, χ.mul_right_mem_primeLayer p.property v.property⟩ = ρ p * χ v.val ∧
        ρ ⟨u.val * p.val * v.val, χ.mul_lr_mem_primeLayer p.property u.property v.property⟩ =
          ρ p * χ (u.val * v.val) := rfl

@[simp, grind =]
theorem isPrimeLayerMultiplier_iff (χ : S →ₙ* R) (ρ : ↥χ.primeLayer → R) :
    χ.IsPrimeLayerMultiplier ρ ↔
      ∀ (p : ↥χ.primeLayer) (u v : ↥χ.nonNullSubsemigroup),
        ρ ⟨u.val * p.val, χ.mul_left_mem_primeLayer p.property u.property⟩ = ρ p * χ u.val ∧
        ρ ⟨p.val * v.val, χ.mul_right_mem_primeLayer p.property v.property⟩ = ρ p * χ v.val ∧
        ρ ⟨u.val * p.val * v.val, χ.mul_lr_mem_primeLayer p.property u.property v.property⟩ =
          ρ p * χ (u.val * v.val) := Iff.rfl

/-- Characterization of when `χ.idealLayerExt A ρ` solves the character-sine functional equation
`f (x * y) = f x * χ y + f y * χ x` with `χ`. -/
theorem idealLayerExt_mul_eq_iff {χ : S →ₙ* R}
    {A : ↥χ.nonNullSubsemigroup → R} {ρ : ↥χ.primeLayer → R} :
    (∀ x y : S, χ.idealLayerExt A ρ (x * y) =
      χ.idealLayerExt A ρ x * χ y + χ.idealLayerExt A ρ y * χ x) ↔
      Semigroup.IsAdditive A ∧ χ.IsPrimeLayerMultiplier ρ ∧ χ.IsNonPrimeAnnihilated ρ := by
  constructor
  · intro heq
    refine ⟨fun u v ↦ ?_, fun p u v ↦ ?_, ?_⟩
    · have h := heq u.val v.val
      rw [idealLayerExt_of_mem_nonNull _ _ _ (χ.nonNullSubsemigroup.mul_mem u.property v.property),
        idealLayerExt_of_mem_nonNull _ _ _ u.property,
          idealLayerExt_of_mem_nonNull _ _ _ v.property,
        map_mul] at h
      exact mul_left_cancel₀ (mul_ne_zero u.property v.property) (by linear_combination h)
    · have hp0 : χ p.val = 0 := χ.primeLayer_subset_nullIdeal p.property
      have hup := heq u.val p.val
      rw [idealLayerExt_of_mem_primeLayer _ _ _ (χ.mul_left_mem_primeLayer p.property u.property),
        idealLayerExt_of_mem_primeLayer _ _ _ p.property, hp0, mul_zero, zero_add] at hup
      have hpv := heq p.val v.val
      rw [idealLayerExt_of_mem_primeLayer _ _ _ (χ.mul_right_mem_primeLayer p.property v.property),
        idealLayerExt_of_mem_primeLayer _ _ _ p.property, hp0, mul_zero, add_zero] at hpv
      have hupv := heq (u.val * p.val) v.val
      have hup_mem := χ.mul_left_mem_primeLayer p.property u.property
      have hup0 : χ (u.val * p.val) = 0 := χ.primeLayer_subset_nullIdeal hup_mem
      rw [idealLayerExt_of_mem_primeLayer _ _ _
        (χ.mul_lr_mem_primeLayer p.property u.property v.property),
        idealLayerExt_of_mem_primeLayer _ _ _ hup_mem, hup0, mul_zero, add_zero, hup] at hupv
      refine ⟨hup, hpv, ?_⟩
      calc
        ρ ⟨u.val * p.val * v.val, χ.mul_lr_mem_primeLayer p.property u.property v.property⟩
            = ρ p * χ u.val * χ v.val := hupv
        _ = ρ p * (χ u.val * χ v.val) := mul_assoc _ _ _
        _ = ρ p * χ (u.val * v.val) := by rw [map_mul]
    · rw [isNonPrimeAnnihilated_iff_idealLayerExt (A := A)]
      intro x hx y _hy
      have hx0 : χ x = 0 := hx.1
      have hfx := idealLayerExt_of_mem_nullIdeal_diff_primeLayer χ A ρ hx
      exact ⟨by simpa [hfx, hx0] using heq x y, by simpa [hfx, hx0] using heq y x⟩
  · rintro ⟨hA, hρ, hII⟩ x y
    by_cases hx : x ∈ χ.nullIdeal <;> by_cases hy : y ∈ χ.nullIdeal
    · have hxy_not_p : x * y ∉ χ.primeLayer := fun h ↦
        Set.disjoint_left.mp χ.disjoint_primeLayer_sqSet_nullIdeal h (Semigroup.mul_mem_sqSet hx hy)
      have hx0 : χ x = 0 := hx
      have hy0 : χ y = 0 := hy
      rw [idealLayerExt_of_mem_nullIdeal_diff_primeLayer _ _ _
        ⟨χ.mul_mem_nullIdeal_left x hy, hxy_not_p⟩, hx0, hy0, mul_zero, mul_zero, add_zero]
    · have hy_nn : y ∈ χ.nonNullSubsemigroup := hy
      have hx0 : χ x = 0 := hx
      by_cases hxp : x ∈ χ.primeLayer
      · rw [idealLayerExt_of_mem_primeLayer _ _ _ (χ.mul_right_mem_primeLayer hxp hy),
          idealLayerExt_of_mem_primeLayer _ _ _ hxp, hx0, mul_zero, add_zero]
        exact (hρ ⟨x, hxp⟩ ⟨y, hy_nn⟩ ⟨y, hy_nn⟩).2.1
      · rw [((isNonPrimeAnnihilated_iff_idealLayerExt χ A ρ).mp hII x ⟨hx, hxp⟩ y hy).1,
          idealLayerExt_of_mem_nullIdeal_diff_primeLayer _ _ _ ⟨hx, hxp⟩,
          hx0, zero_mul, mul_zero, add_zero]
    · have hx_nn : x ∈ χ.nonNullSubsemigroup := hx
      have hy0 : χ y = 0 := hy
      by_cases hyp : y ∈ χ.primeLayer
      · rw [idealLayerExt_of_mem_primeLayer _ _ _ (χ.mul_left_mem_primeLayer hyp hx),
          idealLayerExt_of_mem_primeLayer _ _ _ hyp, hy0, mul_zero, zero_add]
        exact (hρ ⟨y, hyp⟩ ⟨x, hx_nn⟩ ⟨x, hx_nn⟩).1
      · rw [((isNonPrimeAnnihilated_iff_idealLayerExt χ A ρ).mp hII y ⟨hy, hyp⟩ x hx).2,
          idealLayerExt_of_mem_nullIdeal_diff_primeLayer _ _ _ ⟨hy, hyp⟩,
          hy0, mul_zero, zero_mul, add_zero]
    · have hx_nn : x ∈ χ.nonNullSubsemigroup := hx
      have hy_nn : y ∈ χ.nonNullSubsemigroup := hy
      have hxy_nn : x * y ∈ χ.nonNullSubsemigroup := χ.nonNullSubsemigroup.mul_mem hx_nn hy_nn
      rw [idealLayerExt_of_mem_nonNull _ _ _ hxy_nn, idealLayerExt_of_mem_nonNull _ _ _ hx_nn,
        idealLayerExt_of_mem_nonNull _ _ _ hy_nn, map_mul,
        show (⟨x * y, hxy_nn⟩ : ↥χ.nonNullSubsemigroup) = ⟨x, hx_nn⟩ * ⟨y, hy_nn⟩ from rfl,
        hA ⟨x, hx_nn⟩ ⟨y, hy_nn⟩]
      ring

/-- Reconstruction of every field-valued solution of the character-sine equation
`f (x * y) = f x * χ y + f y * χ x` as a piecewise ideal-layer extension `χ.idealLayerExt A ρ`
with additive `A`, Condition `(I)` for `ρ`, and Condition `(II)` for `ρ`. -/
theorem exists_idealLayerExt_of_mul_eq_add_mul {S K : Type*} [Semigroup S] [Field K]
    {χ : S →ₙ* K} {f : S → K} (hf : ∀ x y : S, f (x * y) = f x * χ y + f y * χ x) :
    ∃ (A : ↥χ.nonNullSubsemigroup → K) (ρ : ↥χ.primeLayer → K),
      Semigroup.IsAdditive A ∧ χ.IsPrimeLayerMultiplier ρ ∧ χ.IsNonPrimeAnnihilated ρ ∧
        f = χ.idealLayerExt A ρ := by
  let A : ↥χ.nonNullSubsemigroup → K := fun u ↦ f u.val / χ u.val
  let ρ : ↥χ.primeLayer → K := fun p ↦ f p.val
  have hsq : ∀ z ∈ Semigroup.sqSet χ.nullIdeal, f z = 0 := fun z ⟨a, ha, b, hb, hab⟩ ↦ by
    rw [← hab, hf a b, χ.mem_nullIdeal_iff.mp ha, χ.mem_nullIdeal_iff.mp hb]; ring
  have hdiff : ∀ x ∈ χ.nullIdeal \ χ.primeLayer, f x = 0 := by
    intro x hx
    by_cases hx_sq : x ∈ Semigroup.sqSet χ.nullIdeal
    · exact hsq x hx_sq
    · have hnot : ¬ ∀ u ∉ χ.nullIdeal, ∀ v ∉ χ.nullIdeal,
          u * x ∈ χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal ∧
          x * v ∈ χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal ∧
          u * x * v ∈ χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal :=
        fun hall ↦ hx.2 ((χ.mem_primeLayer_iff).mpr ⟨⟨hx.1, hx_sq⟩, hall⟩)
      push Not at hnot
      obtain ⟨u, hu, v, hv, hfail⟩ := hnot
      have hx0 : χ x = 0 := χ.mem_nullIdeal_iff.mp hx.1
      have hu0 : χ u ≠ 0 := fun h ↦ hu (χ.mem_nullIdeal_iff.mpr h)
      have hv0 : χ v ≠ 0 := fun h ↦ hv (χ.mem_nullIdeal_iff.mpr h)
      by_cases hux : u * x ∈ χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal
      · by_cases hxv : x * v ∈ χ.nullIdeal \ Semigroup.sqSet χ.nullIdeal
        · have h0 := hsq _ (by
            by_contra hnot_sq
            exact hfail hux hxv ⟨χ.mul_mem_nullIdeal_right v (χ.mul_mem_nullIdeal_left u hx.1),
              hnot_sq⟩)
          rw [hf (u * x) v, hf u x, map_mul, hx0] at h0
          exact (mul_eq_zero.mp (by linear_combination h0)).resolve_right (mul_ne_zero hu0 hv0)
        · have h0 := hsq _ (by
            by_contra hnot_sq; exact hxv ⟨χ.mul_mem_nullIdeal_right v hx.1, hnot_sq⟩)
          rw [hf x v, hx0] at h0
          exact (mul_eq_zero.mp (by linear_combination h0)).resolve_right hv0
      · have h0 := hsq _ (by
          by_contra hnot_sq; exact hux ⟨χ.mul_mem_nullIdeal_left u hx.1, hnot_sq⟩)
        rw [hf u x, hx0] at h0
        exact (mul_eq_zero.mp (by linear_combination h0)).resolve_right hu0
  have heq : f = χ.idealLayerExt A ρ := by
    ext x
    by_cases hx : x ∈ χ.nonNullSubsemigroup
    · rw [χ.idealLayerExt_of_mem_nonNull A ρ hx]
      simp only [A, mul_div_cancel₀ _ (χ.mem_nonNullSubsemigroup_iff.mp hx)]
    · have hx_null : x ∈ χ.nullIdeal := by
        rw [MulHom.mem_nullIdeal_iff]; by_contra hne
        exact hx (χ.mem_nonNullSubsemigroup_iff.mpr hne)
      by_cases hp : x ∈ χ.primeLayer
      · rw [χ.idealLayerExt_of_mem_primeLayer A ρ hp]
      · rw [χ.idealLayerExt_of_mem_nullIdeal_diff_primeLayer A ρ ⟨hx_null, hp⟩]
        exact hdiff x ⟨hx_null, hp⟩
  have hcond := χ.idealLayerExt_mul_eq_iff.mp (fun x y ↦ by rw [← heq]; exact hf x y)
  exact ⟨A, ρ, hcond.1, hcond.2.1, hcond.2.2, heq⟩

/-- Every ideal-layer extension satisfying additivity on `S \ I_χ`, Condition `(I)`, and
Condition `(II)` is abelian on `S`. -/
theorem isAbelian_idealLayerExt {χ : S →ₙ* R} {A : ↥χ.nonNullSubsemigroup → R}
    {ρ : ↥χ.primeLayer → R} (hA : Semigroup.IsAdditive A) (hρ : χ.IsPrimeLayerMultiplier ρ)
    (hII : χ.IsNonPrimeAnnihilated ρ) :
    Semigroup.IsAbelian (χ.idealLayerExt A ρ) := by
  have heq := idealLayerExt_mul_eq_iff.mpr ⟨hA, hρ, hII⟩
  refine ⟨fun x y ↦ by rw [heq x y, heq y x, add_comm], fun x y z ↦ ?_⟩
  rw [heq (x * y) z, heq x y, map_mul, heq (x * z) y, heq x z, map_mul]; ring

end PiecewiseExtension

section ComplexContinuity

variable {S : Type*} [Semigroup S] [TopologicalSpace S]

/-- On a topological space `S`, continuity of `χ.idealLayerExt A ρ` and `χ : S → ℂ` forces
continuity of `A` on `↥χ.nonNullSubsemigroup` and `ρ` on `↥χ.primeLayer`. -/
theorem continuous_of_continuous_idealLayerExt {χ : S →ₙ* ℂ} {A : ↥χ.nonNullSubsemigroup → ℂ}
    {ρ : ↥χ.primeLayer → ℂ} (hf : Continuous (χ.idealLayerExt A ρ))
    (hχ : Continuous (χ : S → ℂ)) :
    Continuous A ∧ Continuous ρ := by
  refine ⟨?_, ?_⟩
  · have hA_eq : A = fun u : ↥χ.nonNullSubsemigroup ↦ χ.idealLayerExt A ρ u.val / χ u.val :=
      funext fun u ↦ by rw [idealLayerExt_of_mem_nonNull _ _ _ u.property,
        mul_div_cancel_left₀ _ u.property]
    rw [hA_eq]
    exact (hf.comp continuous_subtypeVal).div (hχ.comp continuous_subtypeVal) (fun u ↦ u.property)
  · have hρ_eq : ρ = fun p : ↥χ.primeLayer ↦ χ.idealLayerExt A ρ p.val :=
      funext fun p ↦ (idealLayerExt_of_mem_primeLayer _ _ _ p.property).symm
    rw [hρ_eq]
    exact hf.comp continuous_subtypeVal

end ComplexContinuity

end MulHom

namespace Semigroup

/-- Concrete 3-element commutative semigroup on `Fin 3` with truncated addition `min (a + b) 2`. -/
@[ext]
structure TruncAddThree where
  /-- Underlying coordinate in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

namespace TruncAddThree

/-- Element `0` (multiplicative identity) of `TruncAddThree`. -/
@[expose] def zero : TruncAddThree := ⟨0⟩

/-- Element `1` (prime-layer generator) of `TruncAddThree`. -/
@[expose] def one : TruncAddThree := ⟨1⟩

/-- Element `2` (absorbing element) of `TruncAddThree`. -/
@[expose] def two : TruncAddThree := ⟨2⟩

/-- `TruncAddThree` is finite with `3` elements via `Fin 3`. -/
instance instFintype : Fintype TruncAddThree :=
  Fintype.ofEquiv (Fin 3) ⟨fun i ↦ ⟨i⟩, TruncAddThree.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Truncated addition `min (a + b) 2` on `TruncAddThree`. -/
instance instMul : Mul TruncAddThree where
  mul a b := ⟨⟨min (a.val.val + b.val.val) 2, by omega⟩⟩

@[simp]
theorem val_mul_val (a b : TruncAddThree) :
    (a * b).val.val = min (a.val.val + b.val.val) 2 := rfl

/-- Commutative semigroup structure on `TruncAddThree`. -/
instance instCommSemigroup : CommSemigroup TruncAddThree where
  mul_assoc a b c := by ext; simp only [val_mul_val]; omega
  mul_comm a b := by ext; simp only [val_mul_val]; omega

@[simp]
theorem mul_zero (x : TruncAddThree) : x * zero = x := by
  ext; change min (x.val.val + 0) 2 = x.val.val; omega

@[simp]
theorem zero_mul (x : TruncAddThree) : zero * x = x := by
  ext; change min (0 + x.val.val) 2 = x.val.val; omega

@[simp] theorem one_mul_one : one * one = two := rfl

@[simp] theorem one_mul_two : one * two = two := rfl

@[simp] theorem two_mul_one : two * one = two := rfl

@[simp] theorem two_mul_two : two * two = two := rfl

/-- Exhaustive case split on elements of `TruncAddThree`. -/
theorem eq_zero_or_one_or_two (x : TruncAddThree) : x = zero ∨ x = one ∨ x = two := by
  obtain ⟨v⟩ := x; fin_cases v <;> simp [zero, one, two]

/-- Indicator character `χ₀ : TruncAddThree →ₙ* ℂ` sending `zero ↦ 1` and `one, two ↦ 0`. -/
@[expose] def indicatorChar : TruncAddThree →ₙ* ℂ where
  toFun x := if x = zero then 1 else 0
  map_mul' x y := by
    have h10 : one ≠ zero := by decide
    have h20 : two ≠ zero := by decide
    rcases eq_zero_or_one_or_two x with rfl | rfl | rfl <;>
      rcases eq_zero_or_one_or_two y with rfl | rfl | rfl <;> simp [h10, h20]

@[simp]
theorem indicatorChar_zero : indicatorChar zero = 1 := by
  change (if zero = zero then (1 : ℂ) else 0) = 1; exact ite_eq_left rfl

@[simp]
theorem indicatorChar_one : indicatorChar one = 0 := by
  change (if one = zero then (1 : ℂ) else 0) = 0; exact ite_eq_right (by decide)

@[simp]
theorem indicatorChar_two : indicatorChar two = 0 := by
  change (if two = zero then (1 : ℂ) else 0) = 0; exact ite_eq_right (by decide)

/-- The null ideal of `indicatorChar` is `{one, two}`. -/
theorem nullIdeal_indicatorChar : indicatorChar.nullIdeal = {one, two} := by
  ext x; rcases eq_zero_or_one_or_two x with rfl | rfl | rfl
  · simp only [MulHom.mem_nullIdeal_iff, indicatorChar_zero, one_ne_zero,
      Set.mem_insert_iff, Set.mem_singleton_iff, false_iff]; decide
  · simp
  · simp

/-- The square set of `indicatorChar.nullIdeal` is `{two}`. -/
theorem sqSet_nullIdeal_indicatorChar : sqSet indicatorChar.nullIdeal = {two} := by
  rw [nullIdeal_indicatorChar]
  ext z; constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  · rintro rfl; exact ⟨one, by simp, one, by simp, rfl⟩

/-- The prime layer of `indicatorChar` is `{one}`. -/
theorem primeLayer_indicatorChar : indicatorChar.primeLayer = {one} := by
  ext p
  rw [MulHom.mem_primeLayer_iff]
  have hsq := sqSet_nullIdeal_indicatorChar
  rw [nullIdeal_indicatorChar] at hsq ⊢; rw [hsq]
  refine ⟨fun ⟨⟨hp_mem, hp_sq⟩, _⟩ ↦ ?_, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp_mem hp_sq ⊢
    exact hp_mem.resolve_right hp_sq
  · rintro rfl
    have hone_ne_two : one ≠ two := by decide
    refine ⟨⟨by simp, by simpa using hone_ne_two⟩, fun u hu v hv ↦ ?_⟩
    rcases eq_zero_or_one_or_two u with rfl | rfl | rfl <;>
      rcases eq_zero_or_one_or_two v with rfl | rfl | rfl <;> simp_all

/-- The prime layer of `indicatorChar` is nonempty. -/
theorem primeLayer_indicatorChar_nonempty : indicatorChar.primeLayer.Nonempty := by
  rw [primeLayer_indicatorChar]; exact Set.singleton_nonempty one

private lemma val_eq_zero_of_mem_nonNull (u : ↥indicatorChar.nonNullSubsemigroup) :
    u.val = zero := by
  have hmem : u.val ∉ indicatorChar.nullIdeal := u.property
  rw [nullIdeal_indicatorChar] at hmem
  rcases eq_zero_or_one_or_two u.val with h | h | h <;> simp_all

/-- Every additive function on `↥indicatorChar.nonNullSubsemigroup` is identically zero. -/
theorem eq_zero_of_isAdditive_on_nonNull
    {A : ↥indicatorChar.nonNullSubsemigroup → ℂ} (hA : IsAdditive A) : A = 0 := by
  ext u
  have hu_mul : u * u = u := Subtype.ext (by
    change u.val * u.val = u.val; rw [val_eq_zero_of_mem_nonNull u, zero_mul])
  have hadd := hA u u
  rw [hu_mul] at hadd; rw [Pi.zero_apply]; linear_combination -hadd

/-- The constant prime-layer profile `ρ = 1` induces a nonzero ideal-layer extension
`indicatorChar.idealLayerExt 0 (fun _ ↦ 1)`. -/
theorem idealLayerExt_const_one_ne_zero :
    indicatorChar.idealLayerExt 0 (fun _ ↦ 1) ≠ 0 := by
  rw [MulHom.idealLayerExt_ne_zero_iff]
  refine Or.inr fun h0 ↦ ?_
  obtain ⟨p, hp⟩ := primeLayer_indicatorChar_nonempty
  have hp0 := congrFun h0 ⟨p, hp⟩
  norm_num at hp0

/-- The ideal-layer extension `indicatorChar.idealLayerExt 0 (fun _ ↦ 1)` satisfies the
character-sine equation with `indicatorChar`. -/
theorem idealLayerExt_const_one_mul_eq (x y : TruncAddThree) :
    indicatorChar.idealLayerExt 0 (fun _ ↦ 1) (x * y) =
      indicatorChar.idealLayerExt 0 (fun _ ↦ 1) x * indicatorChar y +
        indicatorChar.idealLayerExt 0 (fun _ ↦ 1) y * indicatorChar x := by
  refine MulHom.idealLayerExt_mul_eq_iff.mpr ⟨isAdditive_zero, ?_, ?_⟩ x y
  · intro _p u v; dsimp only
    rw [val_eq_zero_of_mem_nonNull u, val_eq_zero_of_mem_nonNull v]; simp
  · intro a ha b hb
    rw [nullIdeal_indicatorChar, primeLayer_indicatorChar] at ha
    rw [nullIdeal_indicatorChar] at hb
    have ha_eq : a = two := by
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      exact ha.1.resolve_left ha.2
    have hb_eq : b = zero := by
      rcases eq_zero_or_one_or_two b with rfl | rfl | rfl <;> simp_all
    subst ha_eq hb_eq
    have htwo_ne_one : two ≠ one := by decide
    refine ⟨fun hxy ↦ ?_, fun hyx ↦ ?_⟩
    · rw [primeLayer_indicatorChar] at hxy; simp [htwo_ne_one] at hxy
    · rw [primeLayer_indicatorChar] at hyx; simp [htwo_ne_one] at hyx
end TruncAddThree
end Semigroup
