module

public import TauCeti.KnotTheory.TemperleyLieb

import Mathlib.Tactic.LinearCombination

/-!
# Temperley--Lieb Generator Pairs and Kauffman Braid Representations

This module formalizes the Artin braid relation on arbitrary multiplicative types, adjacent
Temperley--Lieb cup-cap generator pairs `(e₁, e₂)` in arbitrary algebras, their universal
three-strand classification via `TauCeti.TemperleyLieb R δ 3`, and Kauffman's invertible crossing
elements, Hecke and skein relations, symmetric triple-product formula, and induced three-strand
braid group representations factoring through the universal Jones representation.

## Main declarations

* `TauCeti.SatisfiesArtinBraid`: the Artin braid relation `a * b * a = b * a * b` on any `[Mul M]`,
  with symmetry, reflexivity, multiplicative functoriality, unit reflection, group inversion, and
  bridge `TauCeti.BraidGroup.satisfiesArtinBraid_sigma`.
* `TauCeti.IsTemperleyLiebPair`: predicate that `(e₁, e₂)` in a semiring `A` with `SMul R A`
  satisfies `e₁ ^ 2 = δ • e₁`, `e₂ ^ 2 = δ • e₂`, `e₁ * e₂ * e₁ = e₁`, and `e₂ * e₁ * e₂ = e₂`,
  together with symmetry, loop-sign negation, and algebra homomorphism transport.
* `TauCeti.TemperleyLieb.isTemperleyLiebPair_e`, `TauCeti.TemperleyLieb.liftThree`,
  `TauCeti.TemperleyLieb.liftThreeEquiv`: canonical generator pairs in `TemperleyLieb R δ n` and
  universal bijection
  `(TemperleyLieb R δ 3 →ₐ[R] A) ≃ {p : A × A // IsTemperleyLiebPair δ p.1 p.2}`.
* `TauCeti.kauffmanLoopParam`, `TauCeti.kauffmanBraid`, `TauCeti.kauffmanBraidInv`,
  `TauCeti.kauffmanBraidUnit`: Kauffman loop parameter `-(q ^ 2 + qInv ^ 2)`, crossing element
  `q • 1 + qInv • e`, formal inverse `qInv • 1 + q • e`, linear skein identity, quadratic Hecke
  relation, and bundled unit in `Aˣ`.
* `TauCeti.IsTemperleyLiebPair.kauffmanBraid_triple_mul`,
  `TauCeti.IsTemperleyLiebPair.kauffmanBraidRep`,
  `TauCeti.IsTemperleyLiebPair.kauffmanBraidMonoidHom`,
  `TauCeti.IsTemperleyLiebPair.kauffmanBraidRep_eq_comp_jones`: symmetric triple-product formulas,
  induced three-strand Artin braid group representations `BraidGroup 3 →* Aˣ` and
  `BraidGroup 3 →* A`, and universal factorization through `TauCeti.TemperleyLieb.jones 3`.

## References

* Cansu Özdemir, Ilmar Gahramanov, *Algebraic Structures Behind the Yang-Baxterization Process*,
  arXiv:2305.03011 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TauCeti

/-! ### Artin braid relation -/

section ArtinBraid

/-- An ordered pair `(a, b)` in a type `M` equipped with a binary multiplication satisfies the Artin
braid relation if `(a * b) * a = (b * a) * b`. -/
def SatisfiesArtinBraid {M : Type*} [Mul M] (a b : M) : Prop :=
  a * b * a = b * a * b

/-- Definitional unfolding of `TauCeti.SatisfiesArtinBraid`. -/
theorem satisfiesArtinBraid_def {M : Type*} [Mul M] (a b : M) :
    SatisfiesArtinBraid a b = (a * b * a = b * a * b) := rfl

/-- Characterization of `TauCeti.SatisfiesArtinBraid` by `a * b * a = b * a * b`. -/
@[grind =]
theorem satisfiesArtinBraid_iff {M : Type*} [Mul M] {a b : M} :
    SatisfiesArtinBraid a b ↔ a * b * a = b * a * b := Iff.rfl

/-- Symmetry of the Artin braid relation under swapping `a` and `b`. -/
@[symm]
theorem SatisfiesArtinBraid.symm {M : Type*} [Mul M] {a b : M} (h : SatisfiesArtinBraid a b) :
    SatisfiesArtinBraid b a := Eq.symm h

/-- Symmetric equivalence of `TauCeti.SatisfiesArtinBraid` under swapping `a` and `b`. -/
theorem satisfiesArtinBraid_comm {M : Type*} [Mul M] {a b : M} :
    SatisfiesArtinBraid a b ↔ SatisfiesArtinBraid b a :=
  ⟨SatisfiesArtinBraid.symm, SatisfiesArtinBraid.symm⟩

/-- Every identical pair `(a, a)` tautologically satisfies the Artin braid relation. -/
@[simp, grind .]
theorem satisfiesArtinBraid_self {M : Type*} [Mul M] (a : M) :
    SatisfiesArtinBraid a a := Eq.refl _

/-- Any multiplicative map preserves the Artin braid relation. -/
theorem SatisfiesArtinBraid.map {F M N : Type*} [Mul M] [Mul N] [FunLike F M N]
    [MulHomClass F M N] (f : F) {a b : M} (h : SatisfiesArtinBraid a b) :
    SatisfiesArtinBraid (f a) (f b) := by
  simpa only [satisfiesArtinBraid_iff, ← map_mul] using congrArg f h

/-- Any injective multiplicative map preserves and reflects the Artin braid relation. -/
theorem satisfiesArtinBraid_map_iff_of_injective {F M N : Type*} [Mul M] [Mul N] [FunLike F M N]
    [MulHomClass F M N] (f : F) (hf : Function.Injective f) {a b : M} :
    SatisfiesArtinBraid (f a) (f b) ↔ SatisfiesArtinBraid a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f⟩
  rw [satisfiesArtinBraid_iff] at h ⊢
  apply hf
  simpa only [map_mul] using h

/-- Multiplicative equivalences preserve and reflect the Artin braid relation. -/
@[simp, grind =]
theorem MulEquiv.satisfiesArtinBraid_iff {M N : Type*} [Mul M] [Mul N] (e : M ≃* N)
    {a b : M} :
    SatisfiesArtinBraid (e a) (e b) ↔ SatisfiesArtinBraid a b :=
  satisfiesArtinBraid_map_iff_of_injective e e.injective

/-- Coercion from units `Mˣ` to `M` preserves and reflects the Artin braid relation. -/
@[simp, grind =]
theorem Units.satisfiesArtinBraid_val_iff {M : Type*} [Monoid M] {u v : Mˣ} :
    SatisfiesArtinBraid (u : M) (v : M) ↔ SatisfiesArtinBraid u v := by
  simp only [satisfiesArtinBraid_iff, ← Units.val_mul, Units.ext_iff]

/-- In any group, inverting both elements preserves the Artin braid relation. -/
theorem SatisfiesArtinBraid.inv {G : Type*} [Group G] {a b : G} (h : SatisfiesArtinBraid a b) :
    SatisfiesArtinBraid a⁻¹ b⁻¹ := by
  rw [satisfiesArtinBraid_iff] at h ⊢
  calc
    a⁻¹ * b⁻¹ * a⁻¹ = (a * b * a)⁻¹ := by simp [mul_assoc]
    _ = (b * a * b)⁻¹ := by rw [h]
    _ = b⁻¹ * a⁻¹ * b⁻¹ := by simp [mul_assoc]

/-- Adjacent elementary braids in `TauCeti.BraidGroup n` satisfy the Artin braid relation. -/
theorem BraidGroup.satisfiesArtinBraid_sigma {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    SatisfiesArtinBraid (BraidGroup.sigma i) (BraidGroup.sigma j) :=
  BraidGroup.sigma_braid h

/-- Nontrivial positive witness: `TauCeti.BraidGroup 3` contains distinct elements satisfying the
Artin braid relation. -/
theorem exists_satisfiesArtinBraid_braidGroup_three :
    ∃ a b : BraidGroup 3, a ≠ b ∧ SatisfiesArtinBraid a b := by
  refine ⟨BraidGroup.sigma 0, BraidGroup.sigma 1, ?_,
    BraidGroup.satisfiesArtinBraid_sigma (Or.inl rfl)⟩
  intro h
  exact BraidGroup.not_commute_sigma (n := 3) (i := 0) (j := 1) (Or.inl rfl) (h ▸ Commute.refl _)

/-- Nontrivial negative witness: `ℤ` contains pairs not satisfying the Artin braid relation. -/
theorem exists_not_satisfiesArtinBraid_int :
    ∃ a b : ℤ, ¬ SatisfiesArtinBraid a b :=
  ⟨2, 1, by rw [satisfiesArtinBraid_iff]; decide⟩

end ArtinBraid

/-! ### Adjacent Temperley--Lieb generator pairs -/

section TemperleyLiebPair

/-- A pair `(e₁, e₂)` in a semiring `A` equipped with a scalar action of `R` is an adjacent
Temperley--Lieb pair of loop parameter `δ` if `e₁ ^ 2 = δ • e₁`, `e₂ ^ 2 = δ • e₂`,
`e₁ * e₂ * e₁ = e₁`, and `e₂ * e₁ * e₂ = e₂`. -/
def IsTemperleyLiebPair {R A : Type*} [Semiring A] [SMul R A] (δ : R) (e₁ e₂ : A) : Prop :=
  e₁ ^ 2 = δ • e₁ ∧ e₂ ^ 2 = δ • e₂ ∧ e₁ * e₂ * e₁ = e₁ ∧ e₂ * e₁ * e₂ = e₂

/-- Definitional unfolding of `TauCeti.IsTemperleyLiebPair`. -/
theorem isTemperleyLiebPair_def {R A : Type*} [Semiring A] [SMul R A] (δ : R) (e₁ e₂ : A) :
    IsTemperleyLiebPair δ e₁ e₂ =
      (e₁ ^ 2 = δ • e₁ ∧ e₂ ^ 2 = δ • e₂ ∧
        e₁ * e₂ * e₁ = e₁ ∧ e₂ * e₁ * e₂ = e₂) :=
  rfl

/-- Characterization of `TauCeti.IsTemperleyLiebPair` by its four defining equations. -/
@[grind =]
theorem isTemperleyLiebPair_iff {R A : Type*} [Semiring A] [SMul R A] {δ : R} {e₁ e₂ : A} :
    IsTemperleyLiebPair δ e₁ e₂ ↔
      e₁ ^ 2 = δ • e₁ ∧ e₂ ^ 2 = δ • e₂ ∧
        e₁ * e₂ * e₁ = e₁ ∧ e₂ * e₁ * e₂ = e₂ :=
  Iff.rfl

/-- Equivalent characterization of `TauCeti.IsTemperleyLiebPair` writing squares as products. -/
theorem isTemperleyLiebPair_iff_mul_self {R A : Type*} [Semiring A] [SMul R A] {δ : R}
    {e₁ e₂ : A} :
    IsTemperleyLiebPair δ e₁ e₂ ↔
      e₁ * e₁ = δ • e₁ ∧ e₂ * e₂ = δ • e₂ ∧
        e₁ * e₂ * e₁ = e₁ ∧ e₂ * e₁ * e₂ = e₂ := by
  rw [isTemperleyLiebPair_iff, sq, sq]

/-- First quadratic relation `e₁ ^ 2 = δ • e₁` of a Temperley--Lieb pair. -/
theorem IsTemperleyLiebPair.sq_left {R A : Type*} [Semiring A] [SMul R A] {δ : R} {e₁ e₂ : A}
    (h : IsTemperleyLiebPair δ e₁ e₂) : e₁ ^ 2 = δ • e₁ :=
  h.1

/-- Second quadratic relation `e₂ ^ 2 = δ • e₂` of a Temperley--Lieb pair. -/
theorem IsTemperleyLiebPair.sq_right {R A : Type*} [Semiring A] [SMul R A] {δ : R} {e₁ e₂ : A}
    (h : IsTemperleyLiebPair δ e₁ e₂) : e₂ ^ 2 = δ • e₂ :=
  h.2.1

/-- First quadratic relation `e₁ * e₁ = δ • e₁` of a Temperley--Lieb pair in product form. -/
theorem IsTemperleyLiebPair.mul_self_left {R A : Type*} [Semiring A] [SMul R A] {δ : R}
    {e₁ e₂ : A} (h : IsTemperleyLiebPair δ e₁ e₂) : e₁ * e₁ = δ • e₁ := by
  simpa only [sq] using h.sq_left

/-- Second quadratic relation `e₂ * e₂ = δ • e₂` of a Temperley--Lieb pair in product form. -/
theorem IsTemperleyLiebPair.mul_self_right {R A : Type*} [Semiring A] [SMul R A] {δ : R}
    {e₁ e₂ : A} (h : IsTemperleyLiebPair δ e₁ e₂) : e₂ * e₂ = δ • e₂ := by
  simpa only [sq] using h.sq_right

/-- First cubic absorption relation `e₁ * e₂ * e₁ = e₁` of a Temperley--Lieb pair. -/
theorem IsTemperleyLiebPair.absorb_left {R A : Type*} [Semiring A] [SMul R A] {δ : R}
    {e₁ e₂ : A} (h : IsTemperleyLiebPair δ e₁ e₂) : e₁ * e₂ * e₁ = e₁ :=
  h.2.2.1

/-- Second cubic absorption relation `e₂ * e₁ * e₂ = e₂` of a Temperley--Lieb pair. -/
theorem IsTemperleyLiebPair.absorb_right {R A : Type*} [Semiring A] [SMul R A] {δ : R}
    {e₁ e₂ : A} (h : IsTemperleyLiebPair δ e₁ e₂) : e₂ * e₁ * e₂ = e₂ :=
  h.2.2.2

/-- Symmetry of `TauCeti.IsTemperleyLiebPair` under swapping `e₁` and `e₂`. -/
@[symm]
theorem IsTemperleyLiebPair.symm {R A : Type*} [Semiring A] [SMul R A] {δ : R} {e₁ e₂ : A}
    (h : IsTemperleyLiebPair δ e₁ e₂) : IsTemperleyLiebPair δ e₂ e₁ :=
  ⟨h.sq_right, h.sq_left, h.absorb_right, h.absorb_left⟩

/-- Symmetric equivalence of `TauCeti.IsTemperleyLiebPair` under swapping `e₁` and `e₂`. -/
theorem isTemperleyLiebPair_comm {R A : Type*} [Semiring A] [SMul R A] {δ : R} {e₁ e₂ : A} :
    IsTemperleyLiebPair δ e₁ e₂ ↔ IsTemperleyLiebPair δ e₂ e₁ :=
  ⟨IsTemperleyLiebPair.symm, IsTemperleyLiebPair.symm⟩

/-- In any semiring `A` with zero-preserving scalar action of `R`, `(0, 0)` is a Temperley--Lieb
pair of loop parameter `δ`. -/
@[simp, grind .]
theorem isTemperleyLiebPair_zero {R A : Type*} [Semiring A] [SMulZeroClass R A] (δ : R) :
    IsTemperleyLiebPair δ (0 : A) (0 : A) := by
  simp [isTemperleyLiebPair_iff]

/-- Negating both elements of a Temperley--Lieb pair of parameter `δ` in a ring `A` over a ring `R`
yields a Temperley--Lieb pair of parameter `-δ`. -/
theorem IsTemperleyLiebPair.neg {R A : Type*} [Ring R] [Ring A] [Module R A] {δ : R}
    {e₁ e₂ : A} (h : IsTemperleyLiebPair δ e₁ e₂) : IsTemperleyLiebPair (-δ) (-e₁) (-e₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [neg_sq, neg_smul, smul_neg, neg_neg, h.sq_left]
  · rw [neg_sq, neg_smul, smul_neg, neg_neg, h.sq_right]
  · rw [neg_mul_neg, mul_neg, h.absorb_left]
  · rw [neg_mul_neg, mul_neg, h.absorb_right]

/-- Simultaneous negation of `(δ, e₁, e₂)` preserves and reflects `TauCeti.IsTemperleyLiebPair`. -/
@[simp, grind =]
theorem isTemperleyLiebPair_neg_iff {R A : Type*} [Ring R] [Ring A] [Module R A] {δ : R}
    {e₁ e₂ : A} :
    IsTemperleyLiebPair (-δ) (-e₁) (-e₂) ↔ IsTemperleyLiebPair δ e₁ e₂ :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsTemperleyLiebPair.neg⟩

/-- Any `R`-algebra homomorphism preserves Temperley--Lieb pairs of loop parameter `δ`. -/
theorem IsTemperleyLiebPair.map {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] (f : A →ₐ[R] B) {δ : R} {e₁ e₂ : A}
    (h : IsTemperleyLiebPair δ e₁ e₂) : IsTemperleyLiebPair δ (f e₁) (f e₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← map_pow, h.sq_left, map_smul]
  · rw [← map_pow, h.sq_right, map_smul]
  · rw [← map_mul, ← map_mul, h.absorb_left]
  · rw [← map_mul, ← map_mul, h.absorb_right]

/-- Any injective `R`-algebra homomorphism preserves and reflects Temperley--Lieb pairs. -/
theorem isTemperleyLiebPair_map_iff_of_injective {R A B : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] [Algebra R B] (f : A →ₐ[R] B) (hf : Function.Injective f)
    {δ : R} {e₁ e₂ : A} :
    IsTemperleyLiebPair δ (f e₁) (f e₂) ↔ IsTemperleyLiebPair δ e₁ e₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f⟩
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨hf ?_, hf ?_, hf ?_, hf ?_⟩
  · simpa only [map_pow, map_smul] using h1
  · simpa only [map_pow, map_smul] using h2
  · simpa only [map_mul] using h3
  · simpa only [map_mul] using h4

/-- `R`-algebra equivalences preserve and reflect Temperley--Lieb pairs. -/
@[simp, grind =]
theorem AlgEquiv.isTemperleyLiebPair_iff {R A B : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] [Algebra R B] (e : A ≃ₐ[R] B) {δ : R} {e₁ e₂ : A} :
    IsTemperleyLiebPair δ (e e₁) (e e₂) ↔ IsTemperleyLiebPair δ e₁ e₂ :=
  isTemperleyLiebPair_map_iff_of_injective e.toAlgHom e.injective

end TemperleyLiebPair

/-! ### Universal three-strand classification of Temperley--Lieb pairs -/

namespace TemperleyLieb

section LiftThree

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Any two adjacent canonical generators `(e δ i, e δ j)` in `TemperleyLieb R δ n` form a
Temperley--Lieb pair of loop parameter `δ`. -/
theorem isTemperleyLiebPair_e (δ : R) {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    IsTemperleyLiebPair δ (TemperleyLieb.e (R := R) δ i) (TemperleyLieb.e (R := R) δ j) := by
  rw [isTemperleyLiebPair_iff_mul_self]
  exact ⟨e_mul_self i, e_mul_self j, e_mul_e_mul_e h, e_mul_e_mul_e h.symm⟩

/-- On three strands, the two canonical generators `(e δ 0, e δ 1)` form a Temperley--Lieb pair of
loop parameter `δ`. -/
theorem isTemperleyLiebPair_e_three (δ : R) :
    IsTemperleyLiebPair δ (TemperleyLieb.e (R := R) (n := 3) δ 0)
      (TemperleyLieb.e (R := R) (n := 3) δ 1) :=
  isTemperleyLiebPair_e δ (Or.inl rfl)

/-- Universal `R`-algebra homomorphism `TemperleyLieb R δ 3 →ₐ[R] A` induced by a
Temperley--Lieb pair `(e₁, e₂)` of loop parameter `δ`, sending `e δ 0 ↦ e₁` and `e δ 1 ↦ e₂`. -/
def liftThree {δ : R} {e₁ e₂ : A} (h : IsTemperleyLiebPair δ e₁ e₂) :
    TemperleyLieb R δ 3 →ₐ[R] A :=
  lift (n := 3) (Fin.cases (motive := fun _ ↦ A) e₁ (fun _ ↦ e₂))
    (fun i ↦ by
      fin_cases i
      · exact h.mul_self_left
      · exact h.mul_self_right)
    (fun {i j} hij ↦ by
      fin_cases i <;> fin_cases j
      · simp at hij
      · exact h.absorb_left
      · exact h.absorb_right
      · simp at hij)
    (fun {i j} hij ↦ by
      have hi := i.isLt
      have hj := j.isLt
      omega)

/-- Evaluation formula for `TauCeti.TemperleyLieb.liftThree` on any generator `e δ i`. -/
theorem liftThree_def {δ : R} {e₁ e₂ : A} (h : IsTemperleyLiebPair δ e₁ e₂)
    (i : Fin (3 - 1)) :
    liftThree h (e δ i) = Fin.cases (motive := fun _ ↦ A) e₁ (fun _ ↦ e₂) i :=
  lift_e _ _ _ _ i

/-- `TauCeti.TemperleyLieb.liftThree` sends the first generator `e δ 0` to `e₁`. -/
@[simp, grind =]
theorem liftThree_e_zero {δ : R} {e₁ e₂ : A} (h : IsTemperleyLiebPair δ e₁ e₂) :
    liftThree h (e δ 0) = e₁ := by
  rw [liftThree_def]
  rfl

/-- `TauCeti.TemperleyLieb.liftThree` sends the second generator `e δ 1` to `e₂`. -/
@[simp, grind =]
theorem liftThree_e_one {δ : R} {e₁ e₂ : A} (h : IsTemperleyLiebPair δ e₁ e₂) :
    liftThree h (e δ 1) = e₂ := by
  rw [liftThree_def]
  rfl

/-- Two `R`-algebra homomorphisms out of `TemperleyLieb R δ 3` are equal if they agree on `e δ 0`
and `e δ 1`. -/
theorem hom_ext_three {δ : R} {F G : TemperleyLieb R δ 3 →ₐ[R] A}
    (h0 : F (e δ 0) = G (e δ 0)) (h1 : F (e δ 1) = G (e δ 1)) : F = G := by
  refine hom_ext fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1

/-- Uniqueness of `TauCeti.TemperleyLieb.liftThree`: any `R`-algebra homomorphism sending
`e δ 0 ↦ e₁` and `e δ 1 ↦ e₂` equals `liftThree h`. -/
theorem liftThree_unique {δ : R} {e₁ e₂ : A} (h : IsTemperleyLiebPair δ e₁ e₂)
    {F : TemperleyLieb R δ 3 →ₐ[R] A} (h0 : F (e δ 0) = e₁) (h1 : F (e δ 1) = e₂) :
    F = liftThree h :=
  hom_ext_three (h0.trans (liftThree_e_zero h).symm) (h1.trans (liftThree_e_one h).symm)

end LiftThree

section LiftThreeEquiv

/-- Universal classification bijection identifying `R`-algebra homomorphisms
`TemperleyLieb R δ 3 →ₐ[R] A` with Temperley--Lieb pairs of loop parameter `δ` in `A`. -/
def liftThreeEquiv (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] (δ : R) :
    (TemperleyLieb R δ 3 →ₐ[R] A) ≃ {p : A × A // IsTemperleyLiebPair δ p.1 p.2} where
  toFun F := ⟨(F (e δ 0), F (e δ 1)), (isTemperleyLiebPair_e_three δ).map F⟩
  invFun p := liftThree p.property
  left_inv F := (liftThree_unique ((isTemperleyLiebPair_e_three δ).map F) rfl rfl).symm
  right_inv p := Subtype.ext <| Prod.ext (liftThree_e_zero p.property) (liftThree_e_one p.property)

/-- Forward evaluation of `TauCeti.TemperleyLieb.liftThreeEquiv` on `(e δ 0, e δ 1)`. -/
@[simp, grind =]
theorem liftThreeEquiv_apply_coe {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (δ : R) (F : TemperleyLieb R δ 3 →ₐ[R] A) :
    ((liftThreeEquiv R A δ F : {p : A × A // IsTemperleyLiebPair δ p.1 p.2}) : A × A) =
      (F (e δ 0), F (e δ 1)) :=
  rfl

/-- Inverse of `TauCeti.TemperleyLieb.liftThreeEquiv` evaluated at `e δ 0`. -/
@[simp, grind =]
theorem liftThreeEquiv_symm_apply_e_zero {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (δ : R) (p : {p : A × A // IsTemperleyLiebPair δ p.1 p.2}) :
    (liftThreeEquiv R A δ).symm p (e δ 0) = p.val.1 :=
  liftThree_e_zero p.property

/-- Inverse of `TauCeti.TemperleyLieb.liftThreeEquiv` evaluated at `e δ 1`. -/
@[simp, grind =]
theorem liftThreeEquiv_symm_apply_e_one {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (δ : R) (p : {p : A × A // IsTemperleyLiebPair δ p.1 p.2}) :
    (liftThreeEquiv R A δ).symm p (e δ 1) = p.val.2 :=
  liftThree_e_one p.property

end LiftThreeEquiv

end TemperleyLieb

section TemperleyLiebPairWitnesses

/-- In any nontrivial `R`-module semiring `A`, `(1, 1)` is not a Temperley--Lieb pair of loop
parameter `0`. -/
theorem not_isTemperleyLiebPair_zero_one_one {R A : Type*} [Semiring R] [Semiring A] [Module R A]
    [Nontrivial A] : ¬ IsTemperleyLiebPair (0 : R) (1 : A) (1 : A) := by
  intro h
  have h1 : (1 : A) = 0 := by simpa only [one_pow, zero_smul] using h.sq_left
  exact one_ne_zero h1

/-- Positive witness in `TemperleyLieb ℤ 0 3`: there exists a Temperley--Lieb pair of loop
parameter `0`. -/
theorem exists_isTemperleyLiebPair_three_int :
    ∃ e₁ e₂ : TemperleyLieb ℤ 0 3, IsTemperleyLiebPair (0 : ℤ) e₁ e₂ :=
  ⟨TemperleyLieb.e 0 0, TemperleyLieb.e 0 1, TemperleyLieb.isTemperleyLiebPair_e_three 0⟩

/-- Negative witness on `ℤ`: there exist integers not forming a Temperley--Lieb pair of loop
parameter `0`. -/
theorem exists_not_isTemperleyLiebPair_int :
    ∃ e₁ e₂ : ℤ, ¬ IsTemperleyLiebPair (0 : ℤ) e₁ e₂ :=
  ⟨1, 1, not_isTemperleyLiebPair_zero_one_one⟩

end TemperleyLiebPairWitnesses

/-! ### Kauffman loop parameter and crossing elements -/

section KauffmanLoopParam

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Kauffman loop parameter `δ(q, qInv) := -(q ^ 2 + qInv ^ 2)`. -/
def kauffmanLoopParam (q qInv : R) : R :=
  -(q ^ 2 + qInv ^ 2)

/-- Definitional unfolding of `TauCeti.kauffmanLoopParam`. -/
theorem kauffmanLoopParam_def (q qInv : R) :
    kauffmanLoopParam q qInv = -(q ^ 2 + qInv ^ 2) := rfl

/-- `TauCeti.kauffmanLoopParam` vanishes at `(0, 0)`. -/
@[simp, grind =]
theorem kauffmanLoopParam_zero : kauffmanLoopParam (0 : R) 0 = 0 := by
  simp [kauffmanLoopParam_def]

/-- `TauCeti.kauffmanLoopParam` is symmetric in `q` and `qInv`. -/
theorem kauffmanLoopParam_comm (q qInv : R) :
    kauffmanLoopParam q qInv = kauffmanLoopParam qInv q := by
  rw [kauffmanLoopParam_def, kauffmanLoopParam_def, add_comm]

/-- `TauCeti.kauffmanLoopParam` is invariant under negating its first argument. -/
@[simp, grind =]
theorem kauffmanLoopParam_neg_left (q qInv : R) :
    kauffmanLoopParam (-q) qInv = kauffmanLoopParam q qInv := by
  simp [kauffmanLoopParam_def]

/-- `TauCeti.kauffmanLoopParam` is invariant under negating its second argument. -/
@[simp, grind =]
theorem kauffmanLoopParam_neg_right (q qInv : R) :
    kauffmanLoopParam q (-qInv) = kauffmanLoopParam q qInv := by
  simp [kauffmanLoopParam_def]

/-- Any ring homomorphism preserves `TauCeti.kauffmanLoopParam`. -/
@[simp, grind =]
theorem map_kauffmanLoopParam (f : R →+* S) (q qInv : R) :
    f (kauffmanLoopParam q qInv) = kauffmanLoopParam (f q) (f qInv) := by
  simp [kauffmanLoopParam_def]

/-- On a unit `a : Rˣ` and its inverse, `TauCeti.kauffmanLoopParam` agrees with
`TauCeti.TemperleyLieb.jonesDelta a`. -/
@[simp, grind =]
theorem kauffmanLoopParam_unit (a : Rˣ) :
    kauffmanLoopParam (a : R) ((a⁻¹ : Rˣ) : R) = TemperleyLieb.jonesDelta a := by
  rw [kauffmanLoopParam_def, TemperleyLieb.jonesDelta_def]

end KauffmanLoopParam

section KauffmanBraidSemiring

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- Kauffman braid crossing element `σ(e) := q • 1 + qInv • e` in an `R`-algebra `A`. -/
def kauffmanBraid (q qInv : R) (e : A) : A :=
  q • 1 + qInv • e

/-- Formal inverse Kauffman braid crossing element `σ⁻¹(e) := qInv • 1 + q • e` in `A`. -/
def kauffmanBraidInv (q qInv : R) (e : A) : A :=
  qInv • 1 + q • e

/-- Definitional unfolding of `TauCeti.kauffmanBraid`. -/
theorem kauffmanBraid_def (q qInv : R) (e : A) :
    kauffmanBraid q qInv e = q • 1 + qInv • e := rfl

/-- Definitional unfolding of `TauCeti.kauffmanBraidInv`. -/
theorem kauffmanBraidInv_def (q qInv : R) (e : A) :
    kauffmanBraidInv q qInv e = qInv • 1 + q • e := rfl

/-- `TauCeti.kauffmanBraidInv` is obtained from `TauCeti.kauffmanBraid` by swapping `q` and
`qInv`. -/
theorem kauffmanBraidInv_eq_kauffmanBraid_swap (q qInv : R) (e : A) :
    kauffmanBraidInv q qInv e = kauffmanBraid qInv q e := rfl

/-- Evaluating `TauCeti.kauffmanBraid` at `0` yields `q • 1`. -/
@[simp, grind =]
theorem kauffmanBraid_zero (q qInv : R) :
    kauffmanBraid q qInv (0 : A) = q • (1 : A) := by
  simp [kauffmanBraid_def]

/-- Evaluating `TauCeti.kauffmanBraidInv` at `0` yields `qInv • 1`. -/
@[simp, grind =]
theorem kauffmanBraidInv_zero (q qInv : R) :
    kauffmanBraidInv q qInv (0 : A) = qInv • (1 : A) := by
  simp [kauffmanBraidInv_def]

/-- Any `R`-algebra homomorphism preserves `TauCeti.kauffmanBraid`. -/
@[simp, grind =]
theorem map_kauffmanBraid (f : A →ₐ[R] B) (q qInv : R) (e : A) :
    f (kauffmanBraid q qInv e) = kauffmanBraid q qInv (f e) := by
  simp [kauffmanBraid_def]

/-- Any `R`-algebra homomorphism preserves `TauCeti.kauffmanBraidInv`. -/
@[simp, grind =]
theorem map_kauffmanBraidInv (f : A →ₐ[R] B) (q qInv : R) (e : A) :
    f (kauffmanBraidInv q qInv e) = kauffmanBraidInv q qInv (f e) := by
  simp [kauffmanBraidInv_def]

/-- On canonical generators `e δ i` of `TemperleyLieb R δ n`, `TauCeti.kauffmanBraid` agrees with
`TauCeti.TemperleyLieb.crossing δ q qInv i`. -/
@[simp, grind =]
theorem TemperleyLieb.kauffmanBraid_e (δ q qInv : R) {n : ℕ} (i : Fin (n - 1)) :
    kauffmanBraid q qInv (TemperleyLieb.e (R := R) δ i) = TemperleyLieb.crossing δ q qInv i := by
  rw [kauffmanBraid_def, TemperleyLieb.crossing_def]

/-- On canonical generators `e δ i` of `TemperleyLieb R δ n`, `TauCeti.kauffmanBraidInv` agrees
with `TauCeti.TemperleyLieb.crossing δ qInv q i`. -/
@[simp, grind =]
theorem TemperleyLieb.kauffmanBraidInv_e (δ q qInv : R) {n : ℕ} (i : Fin (n - 1)) :
    kauffmanBraidInv q qInv (TemperleyLieb.e (R := R) δ i) =
      TemperleyLieb.crossing δ qInv q i := by
  rw [kauffmanBraidInv_def, TemperleyLieb.crossing_def]

/-- Four-term bilinear expansion of the product of two Kauffman braid elements. -/
theorem kauffmanBraid_mul_kauffmanBraid (q qInv r rInv : R) (e₁ e₂ : A) :
    kauffmanBraid q qInv e₁ * kauffmanBraid r rInv e₂ =
      (q * r) • (1 : A) + (q * rInv) • e₂ + (qInv * r) • e₁ +
        (qInv * rInv) • (e₁ * e₂) := by
  rw [kauffmanBraid_def, kauffmanBraid_def]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

end KauffmanBraidSemiring

/-! ### Skein and Hecke relations, invertibility, and induced three-strand braid representation -/

section KauffmanBraidRing

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Linear Kauffman skein identity: when `q * qInv = 1`,
`q • σ(e) - qInv • σ⁻¹(e) = (q ^ 2 - qInv ^ 2) • 1`. -/
theorem kauffmanBraid_linear_skein {q qInv : R} (hq : q * qInv = 1) (e : A) :
    q • kauffmanBraid q qInv e - qInv • kauffmanBraidInv q qInv e =
      (q ^ 2 - qInv ^ 2) • (1 : A) := by
  rw [kauffmanBraid_def, kauffmanBraidInv_def]
  have hcancel : (q * qInv - qInv * q) • e = 0 := by
    have h0 : q * qInv - qInv * q = 0 := by linear_combination hq - hq
    rw [h0, zero_smul]
  calc
    q • (q • (1 : A) + qInv • e) - qInv • (qInv • (1 : A) + q • e)
        = (q ^ 2 - qInv ^ 2) • (1 : A) + (q * qInv - qInv * q) • e := by module
    _ = (q ^ 2 - qInv ^ 2) • (1 : A) := by rw [hcancel, add_zero]

/-- Quadratic Hecke relation for `TauCeti.kauffmanBraid`: if `q * qInv = 1` and
`e ^ 2 = kauffmanLoopParam q qInv • e`, then `(σ(e) - q • 1) * (σ(e) + qInv ^ 3 • 1) = 0`. -/
theorem kauffmanBraid_hecke {q qInv : R} {e : A} (hq : q * qInv = 1)
    (he : e ^ 2 = kauffmanLoopParam q qInv • e) :
    (kauffmanBraid q qInv e - q • 1) * (kauffmanBraid q qInv e + (qInv ^ 3) • 1) = 0 := by
  have he' : e * e = kauffmanLoopParam q qInv • e := by simpa only [sq] using he
  have hcoeff : qInv * (q + qInv ^ 3) + qInv * qInv * kauffmanLoopParam q qInv = 0 := by
    rw [kauffmanLoopParam_def]
    linear_combination (-q * qInv) * hq
  calc
    (kauffmanBraid q qInv e - q • 1) * (kauffmanBraid q qInv e + (qInv ^ 3) • 1)
        = (qInv • e) * ((q + qInv ^ 3) • (1 : A) + qInv • e) := by
            rw [kauffmanBraid_def, add_sub_cancel_left]
            congr 1
            module
    _ = (qInv * (q + qInv ^ 3) + qInv * qInv * kauffmanLoopParam q qInv) • e := by
            simp only [mul_add, smul_mul_assoc, mul_smul_comm, mul_one, he', smul_smul]
            module
    _ = 0 := by rw [hcoeff, zero_smul]

/-- Right inverse identity `σ(e) * σ⁻¹(e) = 1` when `q * qInv = 1` and
`e ^ 2 = kauffmanLoopParam q qInv • e`. -/
theorem kauffmanBraid_mul_kauffmanBraidInv {q qInv : R} {e : A} (hq : q * qInv = 1)
    (he : e ^ 2 = kauffmanLoopParam q qInv • e) :
    kauffmanBraid q qInv e * kauffmanBraidInv q qInv e = 1 := by
  have he' : e * e = kauffmanLoopParam q qInv • e := by simpa only [sq] using he
  have hcoeff : q * q + qInv * qInv + qInv * q * kauffmanLoopParam q qInv = 0 := by
    rw [kauffmanLoopParam_def]
    linear_combination -(q ^ 2 + qInv ^ 2) * hq
  rw [kauffmanBraidInv_eq_kauffmanBraid_swap, kauffmanBraid_mul_kauffmanBraid, he', smul_smul]
  calc
    (q * qInv) • (1 : A) + (q * q) • e + (qInv * qInv) • e +
        (qInv * q * kauffmanLoopParam q qInv) • e
        = (q * qInv) • (1 : A) +
            (q * q + qInv * qInv + qInv * q * kauffmanLoopParam q qInv) • e := by module
    _ = 1 := by rw [hq, one_smul, hcoeff, zero_smul, add_zero]

/-- Left inverse identity `σ⁻¹(e) * σ(e) = 1` when `q * qInv = 1` and
`e ^ 2 = kauffmanLoopParam q qInv • e`. -/
theorem kauffmanBraidInv_mul_kauffmanBraid {q qInv : R} {e : A} (hq : q * qInv = 1)
    (he : e ^ 2 = kauffmanLoopParam q qInv • e) :
    kauffmanBraidInv q qInv e * kauffmanBraid q qInv e = 1 := by
  have hq' : qInv * q = 1 := mul_comm q qInv ▸ hq
  have he' : e ^ 2 = kauffmanLoopParam qInv q • e := kauffmanLoopParam_comm q qInv ▸ he
  exact kauffmanBraid_mul_kauffmanBraidInv hq' he'

/-- Bundled unit `σˣ(e) : Aˣ` with underlying element `kauffmanBraid q qInv e` and inverse
`kauffmanBraidInv q qInv e`. -/
def kauffmanBraidUnit {q qInv : R} {e : A} (hq : q * qInv = 1)
    (he : e ^ 2 = kauffmanLoopParam q qInv • e) : Aˣ where
  val := kauffmanBraid q qInv e
  inv := kauffmanBraidInv q qInv e
  val_inv := kauffmanBraid_mul_kauffmanBraidInv hq he
  inv_val := kauffmanBraidInv_mul_kauffmanBraid hq he

/-- Underlying algebra element of `TauCeti.kauffmanBraidUnit`. -/
@[simp, grind =]
theorem val_kauffmanBraidUnit {q qInv : R} {e : A} (hq : q * qInv = 1)
    (he : e ^ 2 = kauffmanLoopParam q qInv • e) :
    ((kauffmanBraidUnit hq he : Aˣ) : A) = kauffmanBraid q qInv e := rfl

/-- Underlying algebra element of `(TauCeti.kauffmanBraidUnit hq he)⁻¹`. -/
@[simp, grind =]
theorem val_inv_kauffmanBraidUnit {q qInv : R} {e : A} (hq : q * qInv = 1)
    (he : e ^ 2 = kauffmanLoopParam q qInv • e) :
    (((kauffmanBraidUnit hq he)⁻¹ : Aˣ) : A) = kauffmanBraidInv q qInv e := rfl

/-- First Kauffman braid unit `σ₁ˣ ∈ Aˣ` associated to a Temperley--Lieb pair `(e₁, e₂)` of
loop parameter `kauffmanLoopParam q qInv`. -/
def IsTemperleyLiebPair.kauffmanUnitLeft {q qInv : R} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1) : Aˣ :=
  kauffmanBraidUnit hq hpair.sq_left

/-- Second Kauffman braid unit `σ₂ˣ ∈ Aˣ` associated to a Temperley--Lieb pair `(e₁, e₂)` of
loop parameter `kauffmanLoopParam q qInv`. -/
def IsTemperleyLiebPair.kauffmanUnitRight {q qInv : R} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1) : Aˣ :=
  kauffmanBraidUnit hq hpair.sq_right

/-- Underlying algebra element of `hpair.kauffmanUnitLeft hq` is `kauffmanBraid q qInv e₁`. -/
@[simp, grind =]
theorem IsTemperleyLiebPair.val_kauffmanUnitLeft {q qInv : R} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1) :
    ((hpair.kauffmanUnitLeft hq : Aˣ) : A) = kauffmanBraid q qInv e₁ := rfl

/-- Underlying algebra element of `(hpair.kauffmanUnitLeft hq)⁻¹` is
`kauffmanBraidInv q qInv e₁`. -/
@[simp, grind =]
theorem IsTemperleyLiebPair.val_inv_kauffmanUnitLeft {q qInv : R} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1) :
    (((hpair.kauffmanUnitLeft hq)⁻¹ : Aˣ) : A) = kauffmanBraidInv q qInv e₁ := rfl

/-- Underlying algebra element of `hpair.kauffmanUnitRight hq` is `kauffmanBraid q qInv e₂`. -/
@[simp, grind =]
theorem IsTemperleyLiebPair.val_kauffmanUnitRight {q qInv : R} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1) :
    ((hpair.kauffmanUnitRight hq : Aˣ) : A) = kauffmanBraid q qInv e₂ := rfl

/-- Underlying algebra element of `(hpair.kauffmanUnitRight hq)⁻¹` is
`kauffmanBraidInv q qInv e₂`. -/
@[simp, grind =]
theorem IsTemperleyLiebPair.val_inv_kauffmanUnitRight {q qInv : R} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1) :
    (((hpair.kauffmanUnitRight hq)⁻¹ : Aˣ) : A) = kauffmanBraidInv q qInv e₂ := rfl

/-- Symmetric triple-product expansion of `σ(e₁) * σ(e₂) * σ(e₁)` for a Temperley--Lieb pair
of loop parameter `kauffmanLoopParam q qInv` with `q * qInv = 1`. -/
theorem IsTemperleyLiebPair.kauffmanBraid_triple_mul {q qInv : R} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1) :
    kauffmanBraid q qInv e₁ * kauffmanBraid q qInv e₂ * kauffmanBraid q qInv e₁ =
      (q ^ 3) • (1 : A) + q • (e₁ + e₂) + qInv • (e₁ * e₂ + e₂ * e₁) := by
  have he₁ : e₁ * e₁ = kauffmanLoopParam q qInv • e₁ := hpair.mul_self_left
  have h121 : e₁ * e₂ * e₁ = e₁ := hpair.absorb_left
  have hc1 : 2 * q ^ 2 * qInv + q * qInv ^ 2 * kauffmanLoopParam q qInv + qInv ^ 3 = q := by
    rw [kauffmanLoopParam_def]
    linear_combination (-q ^ 2 * qInv + q - qInv ^ 3) * hq
  have hc2 : q ^ 2 * qInv = q := by linear_combination q * hq
  have hc3 : q * qInv ^ 2 = qInv := by linear_combination qInv * hq
  have hexp :
      kauffmanBraid q qInv e₁ * kauffmanBraid q qInv e₂ * kauffmanBraid q qInv e₁ =
        (q ^ 3) • (1 : A) +
          (2 * q ^ 2 * qInv + q * qInv ^ 2 * kauffmanLoopParam q qInv + qInv ^ 3) • e₁ +
          (q ^ 2 * qInv) • e₂ + (q * qInv ^ 2) • (e₁ * e₂) +
          (q * qInv ^ 2) • (e₂ * e₁) := by
    rw [kauffmanBraid_mul_kauffmanBraid, kauffmanBraid_def]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
      he₁, h121]
    module
  rw [hexp, hc1, hc2, hc3]
  module

/-- Homogeneous degree-3 form of the symmetric triple-product expansion for a Temperley--Lieb
pair. -/
theorem IsTemperleyLiebPair.kauffmanBraid_triple_mul_homog {q qInv : R} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1) :
    kauffmanBraid q qInv e₁ * kauffmanBraid q qInv e₂ * kauffmanBraid q qInv e₁ =
      (q ^ 3) • (1 : A) + (q ^ 2 * qInv) • (e₁ + e₂) +
        (q * qInv ^ 2) • (e₁ * e₂ + e₂ * e₁) := by
  have hc2 : q ^ 2 * qInv = q := by linear_combination q * hq
  have hc3 : q * qInv ^ 2 = qInv := by linear_combination qInv * hq
  rw [hc2, hc3, hpair.kauffmanBraid_triple_mul hq]

/-- Kauffman crossing elements `(σ(e₁), σ(e₂))` of a Temperley--Lieb pair satisfy the Artin
braid relation in `A`. -/
theorem IsTemperleyLiebPair.satisfiesArtinBraid_kauffmanBraid {q qInv : R} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1) :
    SatisfiesArtinBraid (kauffmanBraid q qInv e₁) (kauffmanBraid q qInv e₂) := by
  rw [satisfiesArtinBraid_iff, hpair.kauffmanBraid_triple_mul hq,
    hpair.symm.kauffmanBraid_triple_mul hq, add_comm e₂ e₁,
    add_comm (e₂ * e₁) (e₁ * e₂)]

/-- Formal inverse Kauffman crossing elements `(σ⁻¹(e₁), σ⁻¹(e₂))` of a Temperley--Lieb pair
satisfy the Artin braid relation in `A`. -/
theorem IsTemperleyLiebPair.satisfiesArtinBraid_kauffmanBraidInv {q qInv : R} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1) :
    SatisfiesArtinBraid (kauffmanBraidInv q qInv e₁) (kauffmanBraidInv q qInv e₂) := by
  have hpair' : IsTemperleyLiebPair (kauffmanLoopParam qInv q) e₁ e₂ :=
    kauffmanLoopParam_comm q qInv ▸ hpair
  have hq' : qInv * q = 1 := mul_comm q qInv ▸ hq
  exact hpair'.satisfiesArtinBraid_kauffmanBraid hq'

/-- Bundled Kauffman braid units `(σ₁ˣ, σ₂ˣ)` of a Temperley--Lieb pair satisfy the Artin
braid relation in `Aˣ`. -/
theorem IsTemperleyLiebPair.satisfiesArtinBraid_kauffmanUnit {q qInv : R} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1) :
    SatisfiesArtinBraid (hpair.kauffmanUnitLeft hq) (hpair.kauffmanUnitRight hq) := by
  rw [← Units.satisfiesArtinBraid_val_iff]
  exact hpair.satisfiesArtinBraid_kauffmanBraid hq

/-- Induced three-strand Artin braid group representation `BraidGroup 3 →* Aˣ` sending
`sigma 0 ↦ hpair.kauffmanUnitLeft hq` and `sigma 1 ↦ hpair.kauffmanUnitRight hq`. -/
def IsTemperleyLiebPair.kauffmanBraidRep {q qInv : R} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1) :
    BraidGroup 3 →* Aˣ :=
  BraidGroup.lift (n := 3)
    (Fin.cases (motive := fun _ ↦ Aˣ) (hpair.kauffmanUnitLeft hq)
      (fun _ ↦ hpair.kauffmanUnitRight hq))
    (fun {i j} hij ↦ by
      have hi := i.isLt
      have hj := j.isLt
      omega)
    (fun {i j} hij ↦ by
      fin_cases i <;> fin_cases j
      · simp at hij
      · exact satisfiesArtinBraid_iff.mp (hpair.satisfiesArtinBraid_kauffmanUnit hq)
      · exact satisfiesArtinBraid_iff.mp (hpair.satisfiesArtinBraid_kauffmanUnit hq).symm
      · simp at hij)

/-- `IsTemperleyLiebPair.kauffmanBraidRep` sends `sigma 0` to `hpair.kauffmanUnitLeft hq`. -/
@[simp, grind =]
theorem IsTemperleyLiebPair.kauffmanBraidRep_sigma_zero {q qInv : R} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1) :
    hpair.kauffmanBraidRep hq (BraidGroup.sigma 0) = hpair.kauffmanUnitLeft hq := by
  simp [IsTemperleyLiebPair.kauffmanBraidRep]

/-- `IsTemperleyLiebPair.kauffmanBraidRep` sends `sigma 1` to `hpair.kauffmanUnitRight hq`. -/
@[simp, grind =]
theorem IsTemperleyLiebPair.kauffmanBraidRep_sigma_one {q qInv : R} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1) :
    hpair.kauffmanBraidRep hq (BraidGroup.sigma 1) = hpair.kauffmanUnitRight hq := by
  rw [IsTemperleyLiebPair.kauffmanBraidRep, BraidGroup.lift_sigma]
  rfl

/-- Underlying algebra value of `hpair.kauffmanBraidRep hq (sigma 0)⁻¹`. -/
@[grind =]
theorem IsTemperleyLiebPair.val_kauffmanBraidRep_sigma_zero_inv {q qInv : R} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1) :
    ((hpair.kauffmanBraidRep hq (BraidGroup.sigma 0)⁻¹ : Aˣ) : A) =
      kauffmanBraidInv q qInv e₁ := by
  rw [map_inv, kauffmanBraidRep_sigma_zero, val_inv_kauffmanUnitLeft]

/-- Underlying algebra value of `hpair.kauffmanBraidRep hq (sigma 1)⁻¹`. -/
@[grind =]
theorem IsTemperleyLiebPair.val_kauffmanBraidRep_sigma_one_inv {q qInv : R} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1) :
    ((hpair.kauffmanBraidRep hq (BraidGroup.sigma 1)⁻¹ : Aˣ) : A) =
      kauffmanBraidInv q qInv e₂ := by
  rw [map_inv, kauffmanBraidRep_sigma_one, val_inv_kauffmanUnitRight]

/-- Uniqueness of `IsTemperleyLiebPair.kauffmanBraidRep`: any group homomorphism
`BraidGroup 3 →* Aˣ` agreeing with `kauffmanUnitLeft` and `kauffmanUnitRight` on `sigma 0` and
`sigma 1` equals `hpair.kauffmanBraidRep hq`. -/
theorem IsTemperleyLiebPair.kauffmanBraidRep_unique {q qInv : R} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1)
    {ρ : BraidGroup 3 →* Aˣ} (h0 : ρ (BraidGroup.sigma 0) = hpair.kauffmanUnitLeft hq)
    (h1 : ρ (BraidGroup.sigma 1) = hpair.kauffmanUnitRight hq) :
    ρ = hpair.kauffmanBraidRep hq := by
  refine BraidGroup.hom_ext fun i ↦ ?_
  fin_cases i
  · exact h0.trans (hpair.kauffmanBraidRep_sigma_zero hq).symm
  · exact h1.trans (hpair.kauffmanBraidRep_sigma_one hq).symm

/-- Induced monoid homomorphism `BraidGroup 3 →* A` obtained by composing
`IsTemperleyLiebPair.kauffmanBraidRep` with `Units.coeHom A`. -/
def IsTemperleyLiebPair.kauffmanBraidMonoidHom {q qInv : R} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1) :
    BraidGroup 3 →* A :=
  (Units.coeHom A).comp (hpair.kauffmanBraidRep hq)

/-- Definitional unfolding of `IsTemperleyLiebPair.kauffmanBraidMonoidHom`. -/
theorem IsTemperleyLiebPair.kauffmanBraidMonoidHom_apply {q qInv : R} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1)
    (b : BraidGroup 3) :
    hpair.kauffmanBraidMonoidHom hq b = ((hpair.kauffmanBraidRep hq b : Aˣ) : A) :=
  rfl

/-- `IsTemperleyLiebPair.kauffmanBraidMonoidHom` sends `sigma 0` to `kauffmanBraid q qInv e₁`. -/
@[simp, grind =]
theorem IsTemperleyLiebPair.kauffmanBraidMonoidHom_sigma_zero {q qInv : R} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1) :
    hpair.kauffmanBraidMonoidHom hq (BraidGroup.sigma 0) = kauffmanBraid q qInv e₁ := by
  simp [kauffmanBraidMonoidHom_apply]

/-- `IsTemperleyLiebPair.kauffmanBraidMonoidHom` sends `sigma 1` to `kauffmanBraid q qInv e₂`. -/
@[simp, grind =]
theorem IsTemperleyLiebPair.kauffmanBraidMonoidHom_sigma_one {q qInv : R} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (kauffmanLoopParam q qInv) e₁ e₂) (hq : q * qInv = 1) :
    hpair.kauffmanBraidMonoidHom hq (BraidGroup.sigma 1) = kauffmanBraid q qInv e₂ := by
  simp [kauffmanBraidMonoidHom_apply]

/-- Re-indexing a Temperley--Lieb pair of loop parameter `TemperleyLieb.jonesDelta a` as a
Temperley--Lieb pair of loop parameter `kauffmanLoopParam (a : R) ((a⁻¹ : Rˣ) : R)`. -/
theorem IsTemperleyLiebPair.ofJonesDelta {a : Rˣ} {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (TemperleyLieb.jonesDelta a) e₁ e₂) :
    IsTemperleyLiebPair (kauffmanLoopParam (a : R) ((a⁻¹ : Rˣ) : R)) e₁ e₂ :=
  (kauffmanLoopParam_unit a).symm ▸ hpair

/-- Universal Jones factorization: for any unit `a : Rˣ` and Temperley--Lieb pair `(e₁, e₂)` of
loop parameter `TemperleyLieb.jonesDelta a`, the Kauffman braid representation factors through the
universal three-strand Jones representation `TemperleyLieb.jones 3 a` along
`TemperleyLieb.liftThree hpair`. -/
theorem IsTemperleyLiebPair.kauffmanBraidRep_eq_comp_jones (a : Rˣ) {e₁ e₂ : A}
    (hpair : IsTemperleyLiebPair (TemperleyLieb.jonesDelta a) e₁ e₂) :
    hpair.ofJonesDelta.kauffmanBraidRep a.mul_inv =
      (Units.map (TemperleyLieb.liftThree hpair).toMonoidHom).comp (TemperleyLieb.jones 3 a) := by
  symm
  refine hpair.ofJonesDelta.kauffmanBraidRep_unique a.mul_inv ?_ ?_
  · apply Units.ext
    simp [TemperleyLieb.jones_sigma, TemperleyLieb.jonesUnit_val, kauffmanBraid_def]
  · apply Units.ext
    simp [TemperleyLieb.jones_sigma, TemperleyLieb.jonesUnit_val, kauffmanBraid_def]

end KauffmanBraidRing

end TauCeti
