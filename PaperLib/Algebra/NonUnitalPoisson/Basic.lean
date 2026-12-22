module

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.NonAssoc.SpecialUniversalEnvelope
public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra

/-!
# Non-Unital Poisson Algebras, Ideals, Quotients, and the Dedekind Criterion

Foundational theory of non-unital algebraic Poisson algebras over an arbitrary commutative ring `R`,
where the commutative associative multiplication is not assumed to carry an identity element and the
Lie bracket `B : P →ₗ[R] P →ₗ[R] P` is explicitly alternating (`B x x = 0`), ensuring soundness in
characteristic `2`.

## Main declarations

- `NonAssocAlgebra.IsNilpotentElem`: associative-style nilpotency predicate via positive
  `NonAssocAlgebra.principalPow`.
- `LinearMap.IsNonUnitalPoissonBracket`, `LinearMap.isNonUnitalPoissonBracket_iff_isPoissonBracket`,
  `LinearMap.IsNonUnitalPoissonBracket.mem_lieCenter_of_isIdempotent`: non-unital Poisson brackets,
  unital compatibility, and arbitrary-characteristic Lie-centrality of idempotents.
- `LinearMap.lieCenter`, `LinearMap.derivedSubmodule`, `LinearMap.IsMixedPoisson`: Lie center,
  derived submodule `[P, P]`, and mixed Poisson condition (`P^2 ≠ ⊥ ∧ [P, P] ≠ ⊥`).
- `LinearMap.IsNonUnitalPoissonSubalgebra`, `LinearMap.restrictNonUnitalSubalgebra`,
  `LinearMap.IsNonUnitalPoissonIdeal`, `LinearMap.IsNonUnitalPoissonIdeal.toTwoSidedIdeal`:
  Poisson subalgebras, restricted brackets, and Poisson ideals.
- `LinearMap.IsNonUnitalPoissonBracket.isNonUnitalPoissonIdeal_squareSubmodule`,
  `LinearMap.IsNonUnitalPoissonBracket.isNonUnitalPoissonIdeal_annihilator`: Poisson ideal
  properties of `P^2` and `Ann(P(+,\cdot))`.
- `LinearMap.poissonAdjoin`,
  `LinearMap.IsNonUnitalPoissonBracket.poissonAdjoin_singleton_eq_adjoin`,
  `LinearMap.IsNonUnitalPoissonBracket.poissonAdjoin_singleton_eq_span_principalPow`,
  `LinearMap.IsNonUnitalPoissonBracket.apply_eq_zero_of_mem_poissonAdjoin_singleton`:
  generated Poisson subalgebras and structure of one-generated Poisson subalgebras.
- `LinearMap.IsDedekindPoisson`,
  `LinearMap.isDedekindPoisson_iff_forall_poissonAdjoin_singleton`: Dedekind Poisson algebras and
  the cyclic Dedekind criterion.
- `LinearMap.IsNonUnitalPoissonAlgHom`, `LinearMap.IsNonUnitalPoissonBracket.quotient`,
  `LinearMap.IsDedekindPoisson.quotient`: Poisson homomorphisms, quotient Poisson algebras modulo
  Poisson ideals, and quotient/surjective permanence of the Dedekind property.
- Separation witnesses over `[Nontrivial R]` on `R`, `R × R`, and
  `SymmetricAlgebra R (TauCeti.heisenberg R)`.

## References

* A. I. Plakosh, O. O. Pypka, *Dedekind Poisson Algebras over Arbitrary Fields*,
  arXiv:2609.13767 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace NonAssocAlgebra

section NilpotentElem

variable {A : Type*} [Mul A] [Zero A]

/-- An element `x : A` is *nilpotent* if some positive principal power `principalPow x k` (`k ≥ 1`)
equals `0`. -/
def IsNilpotentElem (x : A) : Prop :=
  ∃ k ≥ 1, principalPow x k = 0

/-- Definitional unfolding of `NonAssocAlgebra.IsNilpotentElem`. -/
theorem isNilpotentElem_def (x : A) :
    IsNilpotentElem x = (∃ k ≥ 1, principalPow x k = 0) := rfl

/-- Characterization of `NonAssocAlgebra.IsNilpotentElem`. -/
@[simp, grind =]
theorem isNilpotentElem_iff (x : A) :
    IsNilpotentElem x ↔ ∃ k ≥ 1, principalPow x k = 0 := Iff.rfl

/-- Zero is nilpotent in any `MulZeroClass`. -/
theorem isNilpotentElem_zero {M : Type*} [MulZeroClass M] : IsNilpotentElem (0 : M) :=
  ⟨1, le_rfl, rfl⟩

/-- Every element of a principal-nil algebra is nilpotent. -/
theorem IsPrincipalNil.isNilpotentElem (h : IsPrincipalNil A) (x : A) : IsNilpotentElem x :=
  h x

/-- Characterization of `IsPrincipalNil` via elementwise nilpotency. -/
theorem isPrincipalNil_iff_forall_isNilpotentElem :
    IsPrincipalNil A ↔ ∀ x : A, IsNilpotentElem x := Iff.rfl

/-- Compatibility with Mathlib's `_root_.IsNilpotent` on a `MonoidWithZero`: for `x : M`,
`IsNilpotentElem x ↔ _root_.IsNilpotent x`. -/
theorem isNilpotentElem_iff_isNilpotent {M : Type*} [MonoidWithZero M] (x : M) :
    IsNilpotentElem x ↔ _root_.IsNilpotent x := by
  have hpow : ∀ n : ℕ, 1 ≤ n → principalPow x n = x ^ n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    induction m with
    | zero => simp
    | succ m ih => rw [principalPow_succ x (by omega), ih, ← pow_succ]
  constructor
  · rintro ⟨k, hk, h0⟩
    exact ⟨k, hpow k hk ▸ h0⟩
  · rintro ⟨k, h0⟩
    rcases k with _ | k
    · rw [pow_zero] at h0
      exact ⟨1, le_rfl, by rw [principalPow_one, ← mul_one x, h0, mul_zero]⟩
    · exact ⟨k + 1, by omega, (hpow (k + 1) (by omega)).trans h0⟩

end NilpotentElem

end NonAssocAlgebra

namespace LinearMap

section NonUnitalPoissonDefs

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]

/-- An `R`-bilinear map `B : P →ₗ[R] P →ₗ[R] P` on a (possibly non-unital) commutative associative
`R`-algebra `P` is a *non-unital Poisson bracket* if it is alternating (`B f f = 0`), satisfies the
Jacobi identity, and acts as a derivation in its second argument. -/
def IsNonUnitalPoissonBracket (B : P →ₗ[R] P →ₗ[R] P) : Prop :=
  (∀ f : P, B f f = 0) ∧
    (∀ f g h : P, B f (B g h) + B g (B h f) + B h (B f g) = 0) ∧
    (∀ f g h : P, B f (g * h) = B f g * h + g * B f h)

/-- Definitional unfolding of `LinearMap.IsNonUnitalPoissonBracket`. -/
theorem isNonUnitalPoissonBracket_def (B : P →ₗ[R] P →ₗ[R] P) :
    B.IsNonUnitalPoissonBracket =
      ((∀ f : P, B f f = 0) ∧
        (∀ f g h : P, B f (B g h) + B g (B h f) + B h (B f g) = 0) ∧
        (∀ f g h : P, B f (g * h) = B f g * h + g * B f h)) := rfl

/-- Characterization of `LinearMap.IsNonUnitalPoissonBracket`. -/
@[simp, grind =]
theorem isNonUnitalPoissonBracket_iff (B : P →ₗ[R] P →ₗ[R] P) :
    B.IsNonUnitalPoissonBracket ↔
      (∀ f : P, B f f = 0) ∧
        (∀ f g h : P, B f (B g h) + B g (B h f) + B h (B f g) = 0) ∧
        (∀ f g h : P, B f (g * h) = B f g * h + g * B f h) :=
  Iff.rfl

/-- Alternating property `B f f = 0` of a non-unital Poisson bracket. -/
theorem IsNonUnitalPoissonBracket.apply_self {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) (f : P) : B f f = 0 := hB.1 f

/-- Jacobi identity of a non-unital Poisson bracket. -/
theorem IsNonUnitalPoissonBracket.jacobi {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) (f g h : P) :
    B f (B g h) + B g (B h f) + B h (B f g) = 0 := hB.2.1 f g h

/-- Right Leibniz rule of a non-unital Poisson bracket. -/
theorem IsNonUnitalPoissonBracket.leibniz_right {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) (f g h : P) :
    B f (g * h) = B f g * h + g * B f h := hB.2.2 f g h

/-- Skew-symmetry `B f g = -B g f` of a non-unital Poisson bracket in arbitrary characteristic. -/
theorem IsNonUnitalPoissonBracket.skew {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) (f g : P) : B f g = -B g f := by
  have h := hB.apply_self (f + g)
  simp only [map_add, LinearMap.add_apply, hB.apply_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Left Leibniz rule `B (f * g) h = f * B g h + g * B f h` of a non-unital Poisson bracket. -/
theorem IsNonUnitalPoissonBracket.leibniz_left {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) (f g h : P) :
    B (f * g) h = f * B g h + g * B f h := by
  rw [hB.skew (f * g) h, hB.leibniz_right h f g, hB.skew h f, hB.skew h g]
  simp only [neg_add, mul_neg, neg_mul, neg_neg]
  rw [mul_comm (B f h) g, add_comm]

/-- Adjoint derivation identity `B f (B g h) = B (B f g) h + B g (B f h)` for a non-unital
Poisson bracket. -/
theorem IsNonUnitalPoissonBracket.leibniz_bracket {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) (f g h : P) :
    B f (B g h) = B (B f g) h + B g (B f h) := by
  calc
    B f (B g h) = B f (B g h) + B g (B h f) + B h (B f g) - B g (B h f) - B h (B f g) := by abel
    _ = 0 - B g (-B f h) - -B (B f g) h := by
      rw [hB.jacobi f g h, hB.skew h f, hB.skew h (B f g)]
    _ = B (B f g) h + B g (B f h) := by simp only [map_neg]; abel

/-- The zero `R`-bilinear map is a non-unital Poisson bracket. -/
theorem isNonUnitalPoissonBracket_zero : (0 : P →ₗ[R] P →ₗ[R] P).IsNonUnitalPoissonBracket :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- The negation `-B` of a non-unital Poisson bracket is a non-unital Poisson bracket. -/
theorem IsNonUnitalPoissonBracket.neg {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) : (-B).IsNonUnitalPoissonBracket := by
  refine ⟨fun f ↦ by simp [hB.apply_self], fun f g h ↦ ?_, fun f g h ↦ ?_⟩
  · simpa only [LinearMap.neg_apply, map_neg, neg_neg] using hB.jacobi f g h
  · simp only [LinearMap.neg_apply, hB.leibniz_right, neg_add, mul_neg, neg_mul]

/-- Scaling a non-unital Poisson bracket by `r : R` yields a non-unital Poisson bracket. -/
theorem IsNonUnitalPoissonBracket.smul [SMulCommClass R P P] [IsScalarTower R P P]
    {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsNonUnitalPoissonBracket) (r : R) :
    (r • B).IsNonUnitalPoissonBracket := by
  refine ⟨fun f ↦ by simp [hB.apply_self], fun f g h ↦ ?_, fun f g h ↦ ?_⟩
  · simp only [LinearMap.smul_apply, map_smul]
    rw [← smul_add, ← smul_add, ← smul_add, ← smul_add, hB.jacobi, smul_zero, smul_zero]
  · simp only [LinearMap.smul_apply, hB.leibniz_right, smul_add, smul_mul_assoc, mul_smul_comm]

/-- Compatibility with unital `LinearMap.IsPoissonBracket`: on a unital commutative `R`-algebra
`P`, a bilinear map is a non-unital Poisson bracket iff it is a unital Poisson bracket. -/
theorem isNonUnitalPoissonBracket_iff_isPoissonBracket {P : Type*} [CommRing P] [Algebra R P]
    (B : P →ₗ[R] P →ₗ[R] P) :
    B.IsNonUnitalPoissonBracket ↔ B.IsPoissonBracket :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ (isPoissonBracket_iff B).mpr ⟨h1, h2, h3⟩,
   fun h ↦ let ⟨h1, h2, h3⟩ := (isPoissonBracket_iff B).mp h; ⟨h1, h2, h3⟩⟩

/-- Over a nontrivial unital commutative `R`-algebra `P`, ring multiplication fails to be a
non-unital Poisson bracket. -/
theorem not_isNonUnitalPoissonBracket_mul {P : Type*} [CommRing P] [Algebra R P] [Nontrivial P] :
    ¬ (LinearMap.mul R P).IsNonUnitalPoissonBracket :=
  fun h ↦ not_isPoissonBracket_mul ((isNonUnitalPoissonBracket_iff_isPoissonBracket _).mp h)

/-- Square-bracket identity `B (a * a) x = (2 : ℕ) • (a * B a x)`. -/
theorem IsNonUnitalPoissonBracket.apply_mul_self_left {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) (a x : P) :
    B (a * a) x = (2 : ℕ) • (a * B a x) := by
  rw [hB.leibniz_left, two_nsmul]

/-- Positive-power derivation formula
`B (principalPow a (n + 1)) x = (n + 1) • (principalPow a n * B a x)` for `1 ≤ n`, avoiding any
unital identity element. -/
theorem IsNonUnitalPoissonBracket.apply_principalPow_succ {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) (a x : P) {n : ℕ} (hn : 1 ≤ n) :
    B (NonAssocAlgebra.principalPow a (n + 1)) x =
      (n + 1) • (NonAssocAlgebra.principalPow a n * B a x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simpa using hB.apply_mul_self_left a x
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hpow : a * (NonAssocAlgebra.principalPow a (m + 1) * B a x) =
        NonAssocAlgebra.principalPow a (m + 1 + 1) * B a x := by
      rw [← mul_assoc, mul_comm a (NonAssocAlgebra.principalPow a (m + 1)),
        ← NonAssocAlgebra.principalPow_succ a hm1]
    rw [NonAssocAlgebra.principalPow_succ a (by omega), hB.leibniz_left, ih,
      mul_smul_comm, hpow]
    exact (succ_nsmul' (NonAssocAlgebra.principalPow a (m + 1 + 1) * B a x) (m + 1 + 1)).symm

/-- Every positive power of `a` commutes with `a` under a non-unital Poisson bracket. -/
theorem IsNonUnitalPoissonBracket.apply_principalPow_self_left {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) (a : P) {m : ℕ} (hm : 1 ≤ m) :
    B (NonAssocAlgebra.principalPow a m) a = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction k with
  | zero => exact hB.apply_self a
  | succ k _ => rw [hB.apply_principalPow_succ a a (by omega), hB.apply_self a, mul_zero, smul_zero]

/-- Any two positive powers of the same element have zero bracket in any non-unital Poisson
algebra. -/
theorem IsNonUnitalPoissonBracket.apply_principalPow_principalPow {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) (a : P) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    B (NonAssocAlgebra.principalPow a m) (NonAssocAlgebra.principalPow a n) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => exact hB.apply_principalPow_self_left a hm
  | succ k ih =>
    rw [NonAssocAlgebra.principalPow_succ a (by omega), hB.leibniz_right, ih,
      hB.apply_principalPow_self_left a hm, mul_zero, zero_mul, add_zero]

/-- **Idempotent centrality**: every idempotent `e * e = e` of a non-unital Poisson algebra over
an arbitrary commutative ring `R` (including characteristic `2`) is Lie-central: `B e x = 0` for
all `x : P`. -/
theorem IsNonUnitalPoissonBracket.apply_eq_zero_of_isIdempotent {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) {e : P} (he : e * e = e) (x : P) : B e x = 0 := by
  have hd : B e x = (2 : ℕ) • (e * B e x) := by
    calc
      B e x = B (e * e) x := by rw [he]
      _ = (2 : ℕ) • (e * B e x) := hB.apply_mul_self_left e x
  have hed2 : e * B e x = (2 : ℕ) • (e * B e x) := by
    calc
      e * B e x = e * ((2 : ℕ) • (e * B e x)) := by conv_lhs => rw [hd]
      _ = (2 : ℕ) • (e * (e * B e x)) := by simp only [two_nsmul, mul_add]
      _ = (2 : ℕ) • (e * B e x) := by rw [← mul_assoc, he]
  have hed0 : e * B e x = 0 := by
    rw [two_nsmul] at hed2
    exact left_eq_add.mp hed2
  rw [hd, hed0, smul_zero]

/-- The Lie center `{z : P | ∀ x : P, B z x = 0}` of `(P, B)` as an `R`-submodule. -/
def lieCenter (B : P →ₗ[R] P →ₗ[R] P) : Submodule R P where
  carrier := {z : P | ∀ x : P, B z x = 0}
  add_mem' {a b} ha hb x := by simp only [map_add, LinearMap.add_apply, ha x, hb x, add_zero]
  zero_mem' x := by simp only [map_zero, LinearMap.zero_apply]
  smul_mem' r {z} hz x := by simp only [map_smul, LinearMap.smul_apply, hz x, smul_zero]

/-- Definitional carrier equality for `LinearMap.lieCenter`. -/
theorem lieCenter_def (B : P →ₗ[R] P →ₗ[R] P) :
    (B.lieCenter : Set P) = {z : P | ∀ x : P, B z x = 0} := rfl

/-- Membership in `LinearMap.lieCenter`. -/
@[simp, grind =]
theorem mem_lieCenter_iff {B : P →ₗ[R] P →ₗ[R] P} {z : P} :
    z ∈ B.lieCenter ↔ ∀ x : P, B z x = 0 := Iff.rfl

/-- Every idempotent `e * e = e` belongs to `B.lieCenter`. -/
theorem IsNonUnitalPoissonBracket.mem_lieCenter_of_isIdempotent {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) {e : P} (he : e * e = e) : e ∈ B.lieCenter :=
  hB.apply_eq_zero_of_isIdempotent he

/-- `LinearMap.lieCenter` is closed under multiplication. -/
theorem IsNonUnitalPoissonBracket.mul_mem_lieCenter {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) {z₁ z₂ : P} (hz₁ : z₁ ∈ B.lieCenter)
    (hz₂ : z₂ ∈ B.lieCenter) : z₁ * z₂ ∈ B.lieCenter := fun x ↦ by
  simp [hB.leibniz_left, hz₂ x, hz₁ x]

/-- The derived submodule `[P, P] = span_R {B x y | x, y : P}` of a bilinear bracket. -/
def derivedSubmodule (B : P →ₗ[R] P →ₗ[R] P) : Submodule R P :=
  Submodule.span R {z : P | ∃ x y : P, B x y = z}

/-- Definitional unfolding of `LinearMap.derivedSubmodule`. -/
theorem derivedSubmodule_def (B : P →ₗ[R] P →ₗ[R] P) :
    B.derivedSubmodule = Submodule.span R {z : P | ∃ x y : P, B x y = z} := rfl

/-- Every bracket `B x y` belongs to `B.derivedSubmodule`. -/
theorem apply_mem_derivedSubmodule (B : P →ₗ[R] P →ₗ[R] P) (x y : P) :
    B x y ∈ B.derivedSubmodule :=
  Submodule.subset_span ⟨x, y, rfl⟩

/-- `B.derivedSubmodule ≤ T` iff `B x y ∈ T` for all `x, y : P`. -/
@[simp, grind =]
theorem derivedSubmodule_le_iff {B : P →ₗ[R] P →ₗ[R] P} {T : Submodule R P} :
    B.derivedSubmodule ≤ T ↔ ∀ x y : P, B x y ∈ T := by
  rw [derivedSubmodule_def, Submodule.span_le]
  exact ⟨fun h x y ↦ h ⟨x, y, rfl⟩, fun h _ ⟨x, y, hz⟩ ↦ hz ▸ h x y⟩

/-- `B.derivedSubmodule = ⊥` iff `B` is identically zero. -/
theorem derivedSubmodule_eq_bot_iff {B : P →ₗ[R] P →ₗ[R] P} :
    B.derivedSubmodule = ⊥ ↔ ∀ x y : P, B x y = 0 := by
  rw [← le_bot_iff, derivedSubmodule_le_iff]
  simp only [Submodule.mem_bot]

/-- A non-unital Poisson algebra `(P, B)` is *mixed* if both multiplications are nonzero, i.e.,
`P^2 ≠ ⊥` and `[P, P] ≠ ⊥`. -/
def IsMixedPoisson (B : P →ₗ[R] P →ₗ[R] P) : Prop :=
  NonAssocAlgebra.squareSubmodule R P ≠ ⊥ ∧ B.derivedSubmodule ≠ ⊥

/-- Definitional unfolding of `LinearMap.IsMixedPoisson`. -/
theorem isMixedPoisson_def (B : P →ₗ[R] P →ₗ[R] P) :
    B.IsMixedPoisson = (NonAssocAlgebra.squareSubmodule R P ≠ ⊥ ∧ B.derivedSubmodule ≠ ⊥) := rfl

/-- Characterization of `LinearMap.IsMixedPoisson`. -/
@[simp, grind =]
theorem isMixedPoisson_iff {B : P →ₗ[R] P →ₗ[R] P} :
    B.IsMixedPoisson ↔ NonAssocAlgebra.squareSubmodule R P ≠ ⊥ ∧ B.derivedSubmodule ≠ ⊥ := Iff.rfl

/-- Elementwise characterization of `LinearMap.IsMixedPoisson`: there exist `a, b` with `a * b ≠ 0`
and `x, y` with `B x y ≠ 0`. -/
theorem isMixedPoisson_iff_exists_mul_ne_zero_and_apply_ne_zero {B : P →ₗ[R] P →ₗ[R] P} :
    B.IsMixedPoisson ↔ (∃ a b : P, a * b ≠ 0) ∧ (∃ x y : P, B x y ≠ 0) := by
  have hsq : NonAssocAlgebra.squareSubmodule R P ≠ ⊥ ↔ ∃ a b : P, a * b ≠ 0 := by
    rw [ne_eq, ← le_bot_iff, NonAssocAlgebra.squareSubmodule_def,
      NonAssocAlgebra.mulSubmodule_le_iff]
    push Not
    simp
  have hder : B.derivedSubmodule ≠ ⊥ ↔ ∃ x y : P, B x y ≠ 0 := by
    rw [ne_eq, derivedSubmodule_eq_bot_iff]
    push Not
    rfl
  rw [isMixedPoisson_iff, hsq, hder]

end NonUnitalPoissonDefs

section SubalgebrasIdealsDedekind

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]

/-- An `R`-submodule `H : Submodule R P` is a *non-unital Poisson subalgebra* for `B` if it is
closed under associative multiplication and the Poisson bracket `B`. -/
def IsNonUnitalPoissonSubalgebra (B : P →ₗ[R] P →ₗ[R] P) (H : Submodule R P) : Prop :=
  (∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) ∧ (∀ x ∈ H, ∀ y ∈ H, B x y ∈ H)

/-- Definitional unfolding of `LinearMap.IsNonUnitalPoissonSubalgebra`. -/
theorem isNonUnitalPoissonSubalgebra_def (B : P →ₗ[R] P →ₗ[R] P) (H : Submodule R P) :
    B.IsNonUnitalPoissonSubalgebra H =
      ((∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) ∧ (∀ x ∈ H, ∀ y ∈ H, B x y ∈ H)) := rfl

/-- Characterization of `LinearMap.IsNonUnitalPoissonSubalgebra`. -/
@[simp, grind =]
theorem isNonUnitalPoissonSubalgebra_iff {B : P →ₗ[R] P →ₗ[R] P} {H : Submodule R P} :
    B.IsNonUnitalPoissonSubalgebra H ↔
      (∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) ∧ (∀ x ∈ H, ∀ y ∈ H, B x y ∈ H) := Iff.rfl

/-- `⊥` is a non-unital Poisson subalgebra. -/
theorem isNonUnitalPoissonSubalgebra_bot (B : P →ₗ[R] P →ₗ[R] P) :
    B.IsNonUnitalPoissonSubalgebra ⊥ := by
  simp

/-- `⊤` is a non-unital Poisson subalgebra. -/
theorem isNonUnitalPoissonSubalgebra_top (B : P →ₗ[R] P →ₗ[R] P) :
    B.IsNonUnitalPoissonSubalgebra ⊤ := by
  simp

/-- Intersection of two non-unital Poisson subalgebras is a non-unital Poisson subalgebra. -/
theorem IsNonUnitalPoissonSubalgebra.inf {B : P →ₗ[R] P →ₗ[R] P} {H₁ H₂ : Submodule R P}
    (h₁ : B.IsNonUnitalPoissonSubalgebra H₁) (h₂ : B.IsNonUnitalPoissonSubalgebra H₂) :
    B.IsNonUnitalPoissonSubalgebra (H₁ ⊓ H₂) :=
  ⟨fun x hx y hy ↦ ⟨h₁.1 x hx.1 y hy.1, h₂.1 x hx.2 y hy.2⟩,
   fun x hx y hy ↦ ⟨h₁.2 x hx.1 y hy.1, h₂.2 x hx.2 y hy.2⟩⟩

/-- Arbitrary infimum `sInf` of non-unital Poisson subalgebras is a non-unital Poisson
subalgebra. -/
theorem isNonUnitalPoissonSubalgebra_sInf {B : P →ₗ[R] P →ₗ[R] P} {S : Set (Submodule R P)}
    (hS : ∀ H ∈ S, B.IsNonUnitalPoissonSubalgebra H) :
    B.IsNonUnitalPoissonSubalgebra (sInf S) := by
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [Submodule.mem_sInf] at hx hy ⊢
    exact fun H hH ↦ (hS H hH).1 x (hx H hH) y (hy H hH)
  · rw [Submodule.mem_sInf] at hx hy ⊢
    exact fun H hH ↦ (hS H hH).2 x (hx H hH) y (hy H hH)

/-- Promote a `Submodule R P` satisfying `IsNonUnitalPoissonSubalgebra` to a
`NonUnitalSubalgebra`. -/
def IsNonUnitalPoissonSubalgebra.toNonUnitalSubalgebra {B : P →ₗ[R] P →ₗ[R] P}
    {H : Submodule R P} (hH : B.IsNonUnitalPoissonSubalgebra H) : NonUnitalSubalgebra R P :=
  H.toNonUnitalSubalgebra fun {x y} hx hy ↦ hH.1 x hx y hy

/-- Membership in `hH.toNonUnitalSubalgebra` coincides with membership in `H`. -/
@[simp, grind =]
theorem IsNonUnitalPoissonSubalgebra.mem_toNonUnitalSubalgebra {B : P →ₗ[R] P →ₗ[R] P}
    {H : Submodule R P} (hH : B.IsNonUnitalPoissonSubalgebra H) {x : P} :
    x ∈ hH.toNonUnitalSubalgebra ↔ x ∈ H := Iff.rfl

/-- A `NonUnitalSubalgebra R P` gives a Poisson subalgebra iff its underlying submodule is closed
under `B`. -/
theorem isNonUnitalPoissonSubalgebra_toSubmodule_iff {B : P →ₗ[R] P →ₗ[R] P}
    (S : NonUnitalSubalgebra R P) :
    B.IsNonUnitalPoissonSubalgebra S.toSubmodule ↔ ∀ x ∈ S, ∀ y ∈ S, B x y ∈ S :=
  ⟨fun h x hx y hy ↦ h.2 x hx y hy, fun h ↦ ⟨fun _ hx _ hy ↦ S.mul_mem hx hy, h⟩⟩

/-- Restrict the bracket `B` to a `NonUnitalSubalgebra R P` closed under `B`. -/
def restrictNonUnitalSubalgebra (B : P →ₗ[R] P →ₗ[R] P) (S : NonUnitalSubalgebra R P)
    (hS : ∀ x ∈ S, ∀ y ∈ S, B x y ∈ S) : S →ₗ[R] S →ₗ[R] S where
  toFun x :=
    { toFun := fun y ↦ ⟨B x.val y.val, hS x.val x.property y.val y.property⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add (B x.val) y₁.val y₂.val)
      map_smul' := fun r y ↦ Subtype.ext (map_smul (B x.val) r y.val) }
  map_add' x₁ x₂ := by ext y; simp
  map_smul' r x := by ext y; simp

/-- Definitional evaluation of `restrictNonUnitalSubalgebra`. -/
theorem restrictNonUnitalSubalgebra_def (B : P →ₗ[R] P →ₗ[R] P) (S : NonUnitalSubalgebra R P)
    (hS : ∀ x ∈ S, ∀ y ∈ S, B x y ∈ S) (x y : S) :
    restrictNonUnitalSubalgebra B S hS x y =
        ⟨B x.val y.val, hS x.val x.property y.val y.property⟩ := rfl

/-- Evaluation of `restrictNonUnitalSubalgebra`. -/
@[simp, grind =]
theorem coe_restrictNonUnitalSubalgebra_apply (B : P →ₗ[R] P →ₗ[R] P)
    (S : NonUnitalSubalgebra R P) (hS : ∀ x ∈ S, ∀ y ∈ S, B x y ∈ S) (x y : S) :
    ((restrictNonUnitalSubalgebra B S hS x y : S) : P) = B x.val y.val := rfl

/-- The restricted bracket on a Poisson subalgebra is a non-unital Poisson bracket. -/
theorem IsNonUnitalPoissonBracket.restrictNonUnitalSubalgebra {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) (S : NonUnitalSubalgebra R P)
    (hS : ∀ x ∈ S, ∀ y ∈ S, B x y ∈ S) :
    (restrictNonUnitalSubalgebra B S hS).IsNonUnitalPoissonBracket := by
  refine ⟨fun x ↦ Subtype.ext (hB.apply_self x.val), fun x y z ↦ Subtype.ext ?_,
    fun x y z ↦ Subtype.ext ?_⟩
  · simpa using hB.jacobi x.val y.val z.val
  · simpa using hB.leibniz_right x.val y.val z.val

/-- An `R`-submodule `I : Submodule R P` is a *non-unital Poisson ideal* for `B` if `P * I ⊆ I`
and `B P I ⊆ I` (by commutativity and skew-symmetry, both sides are absorbed). -/
def IsNonUnitalPoissonIdeal (B : P →ₗ[R] P →ₗ[R] P) (I : Submodule R P) : Prop :=
  (∀ x : P, ∀ y ∈ I, x * y ∈ I) ∧ (∀ x : P, ∀ y ∈ I, B x y ∈ I)

/-- Definitional unfolding of `LinearMap.IsNonUnitalPoissonIdeal`. -/
theorem isNonUnitalPoissonIdeal_def (B : P →ₗ[R] P →ₗ[R] P) (I : Submodule R P) :
    B.IsNonUnitalPoissonIdeal I =
      ((∀ x : P, ∀ y ∈ I, x * y ∈ I) ∧ (∀ x : P, ∀ y ∈ I, B x y ∈ I)) := rfl

/-- Characterization of `LinearMap.IsNonUnitalPoissonIdeal`. -/
@[simp, grind =]
theorem isNonUnitalPoissonIdeal_iff {B : P →ₗ[R] P →ₗ[R] P} {I : Submodule R P} :
    B.IsNonUnitalPoissonIdeal I ↔
      (∀ x : P, ∀ y ∈ I, x * y ∈ I) ∧ (∀ x : P, ∀ y ∈ I, B x y ∈ I) := Iff.rfl

/-- `⊥` is a non-unital Poisson ideal. -/
theorem isNonUnitalPoissonIdeal_bot (B : P →ₗ[R] P →ₗ[R] P) :
    B.IsNonUnitalPoissonIdeal ⊥ := by
  simp

/-- `⊤` is a non-unital Poisson ideal. -/
theorem isNonUnitalPoissonIdeal_top (B : P →ₗ[R] P →ₗ[R] P) :
    B.IsNonUnitalPoissonIdeal ⊤ := by
  simp

/-- Every non-unital Poisson ideal is a non-unital Poisson subalgebra. -/
theorem IsNonUnitalPoissonIdeal.isNonUnitalPoissonSubalgebra {B : P →ₗ[R] P →ₗ[R] P}
    {I : Submodule R P} (hI : B.IsNonUnitalPoissonIdeal I) : B.IsNonUnitalPoissonSubalgebra I :=
  ⟨fun x _ y hy ↦ hI.1 x y hy, fun x _ y hy ↦ hI.2 x y hy⟩

/-- Every non-unital Poisson ideal is a two-sided associative ideal submodule of `P`. -/
theorem IsNonUnitalPoissonIdeal.isTwoSidedIdealSubmodule {B : P →ₗ[R] P →ₗ[R] P}
    {I : Submodule R P} (hI : B.IsNonUnitalPoissonIdeal I) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R I :=
  ⟨fun x y hy ↦ hI.1 x y hy, fun y hy x ↦ mul_comm x y ▸ hI.1 x y hy⟩

/-- The sum `I ⊔ J` of two non-unital Poisson ideals is a non-unital Poisson ideal. -/
theorem IsNonUnitalPoissonIdeal.sup {B : P →ₗ[R] P →ₗ[R] P} {I J : Submodule R P}
    (hI : B.IsNonUnitalPoissonIdeal I) (hJ : B.IsNonUnitalPoissonIdeal J) :
    B.IsNonUnitalPoissonIdeal (I ⊔ J) := by
  refine ⟨fun x z hz ↦ ?_, fun x z hz ↦ ?_⟩
  · rcases Submodule.mem_sup.mp hz with ⟨a, ha, b, hb, rfl⟩
    rw [mul_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hI.1 x a ha))
      (Submodule.mem_sup_right (hJ.1 x b hb))
  · rcases Submodule.mem_sup.mp hz with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hI.2 x a ha))
      (Submodule.mem_sup_right (hJ.2 x b hb))

/-- Arbitrary supremum `sSup` of non-unital Poisson ideals is a non-unital Poisson ideal. -/
theorem isNonUnitalPoissonIdeal_sSup [SMulCommClass R P P] {B : P →ₗ[R] P →ₗ[R] P}
    {S : Set (Submodule R P)} (hS : ∀ I ∈ S, B.IsNonUnitalPoissonIdeal I) :
    B.IsNonUnitalPoissonIdeal (sSup S) := by
  let S' : Submodule R P :=
    { carrier := {z : P | z ∈ sSup S ∧ ∀ x : P, x * z ∈ sSup S ∧ B x z ∈ sSup S}
      zero_mem' := ⟨zero_mem _, fun x ↦ ⟨by simp, by simp⟩⟩
      add_mem' := fun {a b} ha hb ↦ ⟨add_mem ha.1 hb.1, fun x ↦
        ⟨by rw [mul_add]; exact add_mem (ha.2 x).1 (hb.2 x).1,
         by rw [map_add]; exact add_mem (ha.2 x).2 (hb.2 x).2⟩⟩
      smul_mem' := fun r {a} ha ↦ ⟨Submodule.smul_mem _ r ha.1, fun x ↦
        ⟨by rw [mul_smul_comm]; exact Submodule.smul_mem _ r (ha.2 x).1,
         by rw [map_smul]; exact Submodule.smul_mem _ r (ha.2 x).2⟩⟩ }
  have hSsub : sSup S ≤ S' := by
    refine sSup_le fun I hI y hy ↦ ⟨le_sSup hI hy, fun x ↦ ?_⟩
    exact ⟨le_sSup hI ((hS I hI).1 x y hy), le_sSup hI ((hS I hI).2 x y hy)⟩
  exact ⟨fun x y hy ↦ ((hSsub hy).2 x).1, fun x y hy ↦ ((hSsub hy).2 x).2⟩

/-- Convert a commutative associative ideal submodule `I` into a `TwoSidedIdeal P`. -/
def toTwoSidedIdealOfIsMulIdeal (I : Submodule R P) (hI : ∀ x : P, ∀ y ∈ I, x * y ∈ I) :
    TwoSidedIdeal P :=
  TwoSidedIdeal.mk' I I.zero_mem I.add_mem I.neg_mem
    (fun {x y} hy ↦ hI x y hy) (fun {x y} hx ↦ mul_comm x y ▸ hI y x hx)

/-- Membership in `toTwoSidedIdealOfIsMulIdeal I hI` agrees with membership in `I`. -/
@[simp, grind =]
theorem mem_toTwoSidedIdealOfIsMulIdeal (I : Submodule R P) (hI : ∀ x : P, ∀ y ∈ I, x * y ∈ I)
    {x : P} : x ∈ toTwoSidedIdealOfIsMulIdeal I hI ↔ x ∈ I := by
  change x - 0 ∈ I ↔ x ∈ I
  rw [sub_zero]

/-- `toTwoSidedIdealOfIsMulIdeal I hI` is `R`-scalar-invariant. -/
instance instIsSMulInvariantToTwoSidedIdealOfIsMulIdeal (I : Submodule R P)
    (hI : ∀ x : P, ∀ y ∈ I, x * y ∈ I) :
    (toTwoSidedIdealOfIsMulIdeal I hI).IsSMulInvariant R :=
  ⟨fun r {_} hx ↦ (mem_toTwoSidedIdealOfIsMulIdeal I hI).mpr
    (I.smul_mem r ((mem_toTwoSidedIdealOfIsMulIdeal I hI).mp hx))⟩

/-- Underlying `TwoSidedIdeal P` of a non-unital Poisson ideal `I`. -/
def IsNonUnitalPoissonIdeal.toTwoSidedIdeal {B : P →ₗ[R] P →ₗ[R] P} {I : Submodule R P}
    (hI : B.IsNonUnitalPoissonIdeal I) : TwoSidedIdeal P :=
  toTwoSidedIdealOfIsMulIdeal I hI.1

/-- Membership in `hI.toTwoSidedIdeal` coincides with membership in `I`. -/
@[simp, grind =]
theorem IsNonUnitalPoissonIdeal.mem_toTwoSidedIdeal {B : P →ₗ[R] P →ₗ[R] P} {I : Submodule R P}
    (hI : B.IsNonUnitalPoissonIdeal I) {x : P} : x ∈ hI.toTwoSidedIdeal ↔ x ∈ I :=
  mem_toTwoSidedIdealOfIsMulIdeal I hI.1

/-- `IsNonUnitalPoissonIdeal.toTwoSidedIdeal` is `R`-scalar-invariant. -/
instance IsNonUnitalPoissonIdeal.instIsSMulInvariant {B : P →ₗ[R] P →ₗ[R] P} {I : Submodule R P}
    (hI : B.IsNonUnitalPoissonIdeal I) : hI.toTwoSidedIdeal.IsSMulInvariant R :=
  instIsSMulInvariantToTwoSidedIdealOfIsMulIdeal I hI.1

/-- `P^2` (`NonAssocAlgebra.squareSubmodule R P`) is a non-unital Poisson ideal for every
non-unital Poisson algebra `(P, B)`. -/
theorem IsNonUnitalPoissonBracket.isNonUnitalPoissonIdeal_squareSubmodule
    [SMulCommClass R P P] {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) :
    B.IsNonUnitalPoissonIdeal (NonAssocAlgebra.squareSubmodule R P) := by
  refine ⟨fun x y hy ↦ ?_, fun x y hy ↦ ?_⟩
  · induction hy using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨a, _, b, _, rfl⟩
      rw [← mul_assoc]
      exact NonAssocAlgebra.mul_mem_squareSubmodule (x * a) b
    | zero => rw [mul_zero]; exact zero_mem _
    | add u v _ _ ihu ihv => rw [mul_add]; exact add_mem ihu ihv
    | smul r u _ ihu => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ihu
  · induction hy using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨a, _, b, _, rfl⟩
      rw [hB.leibniz_right]
      exact add_mem (NonAssocAlgebra.mul_mem_squareSubmodule (B x a) b)
        (NonAssocAlgebra.mul_mem_squareSubmodule a (B x b))
    | zero => rw [map_zero]; exact zero_mem _
    | add u v _ _ ihu ihv => rw [map_add]; exact add_mem ihu ihv
    | smul r u _ ihu => rw [map_smul]; exact Submodule.smul_mem _ r ihu

/-- `Ann(P(+,\cdot))` (`NonAssocAlgebra.annihilator R P`) is a non-unital Poisson ideal for every
non-unital Poisson algebra `(P, B)`. -/
theorem IsNonUnitalPoissonBracket.isNonUnitalPoissonIdeal_annihilator
    [IsScalarTower R P P] [SMulCommClass R P P] {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) :
    B.IsNonUnitalPoissonIdeal (NonAssocAlgebra.annihilator R P) := by
  refine ⟨fun x a ha y ↦ ⟨?_, ?_⟩, fun x a ha y ↦ ?_⟩
  · rw [mul_assoc, (ha y).1, mul_zero]
  · rw [mul_comm x a, ← mul_assoc, (ha y).2, zero_mul]
  · have hy : a * y = 0 := (ha y).1
    have h0 : (0 : P) = a * B y x + y * B a x := by
      calc
        (0 : P) = B (0 : P) x := by simp
        _ = B (a * y) x := by rw [hy]
        _ = a * B y x + y * B a x := hB.leibniz_left a y x
    have hay : a * B y x = 0 := (ha (B y x)).1
    rw [hay, zero_add] at h0
    have hyba : y * B a x = 0 := h0.symm
    have hbay : B a x * y = 0 := by rw [mul_comm]; exact hyba
    have hneg : -(B a x) * y = 0 ∧ y * -(B a x) = 0 := by
      rw [neg_mul, mul_neg, hbay, hyba, neg_zero]
      exact ⟨rfl, rfl⟩
    rw [hB.skew x a]
    exact hneg

/-- The non-unital Poisson subalgebra `poissonAdjoin B X` generated by `X : Set P`. -/
def poissonAdjoin (B : P →ₗ[R] P →ₗ[R] P) (X : Set P) : Submodule R P :=
  sInf {H : Submodule R P | X ⊆ H ∧ B.IsNonUnitalPoissonSubalgebra H}

/-- Definitional unfolding of `LinearMap.poissonAdjoin`. -/
theorem poissonAdjoin_def (B : P →ₗ[R] P →ₗ[R] P) (X : Set P) :
    B.poissonAdjoin X = sInf {H : Submodule R P | X ⊆ H ∧ B.IsNonUnitalPoissonSubalgebra H} := rfl

/-- `X` is contained in `B.poissonAdjoin X`. -/
theorem subset_poissonAdjoin (B : P →ₗ[R] P →ₗ[R] P) (X : Set P) :
    X ⊆ B.poissonAdjoin X := by
  intro x hx
  rw [poissonAdjoin_def, SetLike.mem_coe, Submodule.mem_sInf]
  exact fun _ hH ↦ hH.1 hx

/-- Any `x ∈ X` belongs to `B.poissonAdjoin X`. -/
theorem mem_poissonAdjoin_of_mem {B : P →ₗ[R] P →ₗ[R] P} {X : Set P} {x : P} (hx : x ∈ X) :
    x ∈ B.poissonAdjoin X :=
  subset_poissonAdjoin B X hx

/-- `a ∈ B.poissonAdjoin {a}`. -/
@[simp]
theorem mem_poissonAdjoin_singleton_self (B : P →ₗ[R] P →ₗ[R] P) (a : P) :
    a ∈ B.poissonAdjoin {a} :=
  subset_poissonAdjoin B {a} (Set.mem_singleton a)

/-- `B.poissonAdjoin X` is a non-unital Poisson subalgebra. -/
theorem isNonUnitalPoissonSubalgebra_poissonAdjoin (B : P →ₗ[R] P →ₗ[R] P) (X : Set P) :
    B.IsNonUnitalPoissonSubalgebra (B.poissonAdjoin X) :=
  isNonUnitalPoissonSubalgebra_sInf fun _ hH ↦ hH.2

/-- `B.poissonAdjoin X ≤ H` whenever `X ⊆ H` and `H` is a non-unital Poisson subalgebra. -/
theorem poissonAdjoin_le {B : P →ₗ[R] P →ₗ[R] P} {X : Set P} {H : Submodule R P}
    (hX : X ⊆ H) (hH : B.IsNonUnitalPoissonSubalgebra H) :
    B.poissonAdjoin X ≤ H :=
  sInf_le ⟨hX, hH⟩

/-- Universal characterization of `LinearMap.poissonAdjoin`. -/
theorem poissonAdjoin_le_iff {B : P →ₗ[R] P →ₗ[R] P} {X : Set P} {H : Submodule R P}
    (hH : B.IsNonUnitalPoissonSubalgebra H) :
    B.poissonAdjoin X ≤ H ↔ X ⊆ H :=
  ⟨fun h ↦ (subset_poissonAdjoin B X).trans h, fun hX ↦ poissonAdjoin_le hX hH⟩

/-- Monotonicity of `LinearMap.poissonAdjoin`. -/
@[gcongr]
theorem poissonAdjoin_mono (B : P →ₗ[R] P →ₗ[R] P) {X Y : Set P} (hXY : X ⊆ Y) :
    B.poissonAdjoin X ≤ B.poissonAdjoin Y :=
  poissonAdjoin_le (hXY.trans (subset_poissonAdjoin B Y))
    (isNonUnitalPoissonSubalgebra_poissonAdjoin B Y)

private theorem principalPow_add_of_assoc {A : Type*} [Semigroup A] (a : A) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    NonAssocAlgebra.principalPow a (m + n) =
      NonAssocAlgebra.principalPow a m * NonAssocAlgebra.principalPow a n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => rw [NonAssocAlgebra.principalPow_one, NonAssocAlgebra.principalPow_succ a hm]
  | succ k ih =>
    have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hmk : 1 ≤ m + (k + 1) := le_trans hm (Nat.le_add_right m (k + 1))
    rw [show m + (k + 1 + 1) = (m + (k + 1)) + 1 by omega,
      NonAssocAlgebra.principalPow_succ a hmk, ih,
      NonAssocAlgebra.principalPow_succ a hk, mul_assoc]

private theorem closure_singleton_eq_setOf_principalPow {A : Type*} [Semigroup A] (a : A) :
    (Subsemigroup.closure ({a} : Set A) : Set A) =
      {z : A | ∃ n ≥ 1, NonAssocAlgebra.principalPow a n = z} := by
  ext z
  constructor
  · intro hz
    induction hz using Subsemigroup.closure_induction with
    | mem _ h =>
      rw [Set.mem_singleton_iff] at h
      subst h
      exact ⟨1, le_rfl, rfl⟩
    | mul _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨m, hm, rfl⟩
      rcases ih₂ with ⟨n, hn, rfl⟩
      exact ⟨m + n, by omega, principalPow_add_of_assoc a hm hn⟩
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    induction k with
    | zero => exact Subsemigroup.subset_closure (Set.mem_singleton a)
    | succ k ih =>
      rw [NonAssocAlgebra.principalPow_succ a (Nat.succ_le_succ (Nat.zero_le k))]
      exact Subsemigroup.mul_mem _ ih (Subsemigroup.subset_closure (Set.mem_singleton a))

/-- For any element `a : P`, the one-generated Poisson subalgebra `B.poissonAdjoin {a}` equals the
underlying `R`-submodule of the non-unital associative subalgebra
`NonUnitalAlgebra.adjoin R {a}`. -/
theorem IsNonUnitalPoissonBracket.poissonAdjoin_singleton_eq_adjoin
    [IsScalarTower R P P] [SMulCommClass R P P] {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) (a : P) :
    B.poissonAdjoin {a} = (NonUnitalAlgebra.adjoin R ({a} : Set P)).toSubmodule := by
  apply le_antisymm
  · refine poissonAdjoin_le ?_ ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      exact hx ▸ NonUnitalAlgebra.self_mem_adjoin_singleton R a
    · exact (NonUnitalAlgebra.adjoin R ({a} : Set P)).mul_mem hx hy
    · have hx' : x ∈ Submodule.span R (Subsemigroup.closure ({a} : Set P) : Set P) := by
        simpa only [← NonUnitalAlgebra.adjoin_eq_span] using hx
      have hy' : y ∈ Submodule.span R (Subsemigroup.closure ({a} : Set P) : Set P) := by
        simpa only [← NonUnitalAlgebra.adjoin_eq_span] using hy
      clear hx hy
      change B x y ∈ (NonUnitalAlgebra.adjoin R ({a} : Set P)).toSubmodule
      rw [NonUnitalAlgebra.adjoin_eq_span]
      revert hy'
      induction hx' using Submodule.span_induction with
      | mem u hu =>
        intro hy'
        rw [closure_singleton_eq_setOf_principalPow] at hu
        rcases hu with ⟨m, hm, rfl⟩
        induction hy' using Submodule.span_induction with
        | mem v hv =>
          rw [closure_singleton_eq_setOf_principalPow] at hv
          rcases hv with ⟨n, hn, rfl⟩
          rw [hB.apply_principalPow_principalPow a hm hn]
          exact zero_mem _
        | zero => rw [map_zero]; exact zero_mem _
        | add v₁ v₂ _ _ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
        | smul r v _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
      | zero => intro _; rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
      | add u₁ u₂ _ _ ih₁ ih₂ =>
        intro hy'
        rw [map_add, LinearMap.add_apply]
        exact add_mem (ih₁ hy') (ih₂ hy')
      | smul r u _ ih =>
        intro hy'
        rw [map_smul, LinearMap.smul_apply]
        exact Submodule.smul_mem _ r (ih hy')
  · have hsub := isNonUnitalPoissonSubalgebra_poissonAdjoin B {a}
    exact NonUnitalAlgebra.adjoin_le (S := hsub.toNonUnitalSubalgebra)
      fun x hx ↦ subset_poissonAdjoin B {a} hx

/-- Span representation `B.poissonAdjoin {a} = span_R {a, a^2, a^3, ...}`. -/
theorem IsNonUnitalPoissonBracket.poissonAdjoin_singleton_eq_span_principalPow
    [IsScalarTower R P P] [SMulCommClass R P P] {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) (a : P) :
    B.poissonAdjoin {a} =
      Submodule.span R {z : P | ∃ n ≥ 1, NonAssocAlgebra.principalPow a n = z} := by
  rw [hB.poissonAdjoin_singleton_eq_adjoin a, NonUnitalAlgebra.adjoin_eq_span,
    closure_singleton_eq_setOf_principalPow]

/-- On every one-generated Poisson subalgebra `B.poissonAdjoin {a}`, the Poisson bracket `B`
vanishes identically: `[⟨a⟩_P, ⟨a⟩_P] = 0`. -/
theorem IsNonUnitalPoissonBracket.apply_eq_zero_of_mem_poissonAdjoin_singleton
    [IsScalarTower R P P] [SMulCommClass R P P] {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) (a : P) {x y : P}
    (hx : x ∈ B.poissonAdjoin {a}) (hy : y ∈ B.poissonAdjoin {a}) : B x y = 0 := by
  rw [hB.poissonAdjoin_singleton_eq_span_principalPow a] at hx hy
  revert hy
  induction hx using Submodule.span_induction with
  | mem u hu =>
    intro hy
    rcases hu with ⟨m, hm, rfl⟩
    induction hy using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨n, hn, rfl⟩
      exact hB.apply_principalPow_principalPow a hm hn
    | zero => simp
    | add v₁ v₂ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
    | smul r v _ ih => rw [map_smul, ih, smul_zero]
  | zero => intro _; simp
  | add u₁ u₂ _ _ ih₁ ih₂ =>
    intro hy
    rw [map_add, LinearMap.add_apply, ih₁ hy, ih₂ hy, add_zero]
  | smul r u _ ih =>
    intro hy
    rw [map_smul, LinearMap.smul_apply, ih hy, smul_zero]

/-- A non-unital Poisson `R`-algebra `(P, B)` is *Dedekind* if every non-unital Poisson subalgebra
of `(P, B)` is a non-unital Poisson ideal of `(P, B)`. -/
def IsDedekindPoisson (B : P →ₗ[R] P →ₗ[R] P) : Prop :=
  ∀ H : Submodule R P, B.IsNonUnitalPoissonSubalgebra H → B.IsNonUnitalPoissonIdeal H

/-- Definitional unfolding of `LinearMap.IsDedekindPoisson`. -/
theorem isDedekindPoisson_def (B : P →ₗ[R] P →ₗ[R] P) :
    B.IsDedekindPoisson =
      (∀ H : Submodule R P, B.IsNonUnitalPoissonSubalgebra H → B.IsNonUnitalPoissonIdeal H) := rfl

/-- Characterization of `LinearMap.IsDedekindPoisson`. -/
@[simp, grind =]
theorem isDedekindPoisson_iff {B : P →ₗ[R] P →ₗ[R] P} :
    B.IsDedekindPoisson ↔
      ∀ H : Submodule R P, B.IsNonUnitalPoissonSubalgebra H → B.IsNonUnitalPoissonIdeal H := Iff.rfl

/-- **Cyclic criterion**: a non-unital Poisson algebra `(P, B)` is Dedekind if and only if every
one-generated Poisson subalgebra `B.poissonAdjoin {a}` is a Poisson ideal. -/
theorem isDedekindPoisson_iff_forall_poissonAdjoin_singleton (B : P →ₗ[R] P →ₗ[R] P) :
    B.IsDedekindPoisson ↔ ∀ a : P, B.IsNonUnitalPoissonIdeal (B.poissonAdjoin {a}) := by
  refine ⟨fun hD a ↦ hD _ (isNonUnitalPoissonSubalgebra_poissonAdjoin B {a}), fun hC H hH ↦ ?_⟩
  refine ⟨fun x y hy ↦ ?_, fun x y hy ↦ ?_⟩
  · have hsub : B.poissonAdjoin {y} ≤ H := poissonAdjoin_le (Set.singleton_subset_iff.mpr hy) hH
    exact hsub ((hC y).1 x y (mem_poissonAdjoin_singleton_self B y))
  · have hsub : B.poissonAdjoin {y} ≤ H := poissonAdjoin_le (Set.singleton_subset_iff.mpr hy) hH
    exact hsub ((hC y).2 x y (mem_poissonAdjoin_singleton_self B y))

end SubalgebrasIdealsDedekind

section HomomorphismsAndQuotients

variable {R P₁ P₂ P₃ : Type*} [CommRing R]
  [NonUnitalCommRing P₁] [Module R P₁]
  [NonUnitalCommRing P₂] [Module R P₂]
  [NonUnitalCommRing P₃] [Module R P₃]

/-- A non-unital `R`-algebra homomorphism `φ : P₁ →ₙₐ[R] P₂` is a *non-unital Poisson algebra
homomorphism* from `(P₁, B₁)` to `(P₂, B₂)` if `φ (B₁ x y) = B₂ (φ x) (φ y)` for all
`x, y : P₁`. -/
def IsNonUnitalPoissonAlgHom (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁) (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂)
    (φ : P₁ →ₙₐ[R] P₂) : Prop :=
  ∀ x y : P₁, φ (B₁ x y) = B₂ (φ x) (φ y)

/-- Definitional unfolding of `LinearMap.IsNonUnitalPoissonAlgHom`. -/
theorem isNonUnitalPoissonAlgHom_def (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁) (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂)
    (φ : P₁ →ₙₐ[R] P₂) :
    IsNonUnitalPoissonAlgHom B₁ B₂ φ = (∀ x y : P₁, φ (B₁ x y) = B₂ (φ x) (φ y)) := rfl

/-- Characterization of `LinearMap.IsNonUnitalPoissonAlgHom`. -/
@[simp, grind =]
theorem isNonUnitalPoissonAlgHom_iff {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁} {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂}
    {φ : P₁ →ₙₐ[R] P₂} :
    IsNonUnitalPoissonAlgHom B₁ B₂ φ ↔ ∀ x y : P₁, φ (B₁ x y) = B₂ (φ x) (φ y) := Iff.rfl

/-- The identity non-unital algebra homomorphism is a Poisson homomorphism. -/
theorem isNonUnitalPoissonAlgHom_id (B : P₁ →ₗ[R] P₁ →ₗ[R] P₁) :
    IsNonUnitalPoissonAlgHom B B (NonUnitalAlgHom.id R P₁) :=
  fun _ _ ↦ rfl

/-- Composition of non-unital Poisson algebra homomorphisms is a Poisson homomorphism. -/
theorem IsNonUnitalPoissonAlgHom.comp {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁} {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂}
    {B₃ : P₃ →ₗ[R] P₃ →ₗ[R] P₃} {ψ : P₂ →ₙₐ[R] P₃} {φ : P₁ →ₙₐ[R] P₂}
    (hψ : IsNonUnitalPoissonAlgHom B₂ B₃ ψ) (hφ : IsNonUnitalPoissonAlgHom B₁ B₂ φ) :
    IsNonUnitalPoissonAlgHom B₁ B₃ (ψ.comp φ) :=
  fun x y ↦ by simp only [NonUnitalAlgHom.comp_apply, hφ x y, hψ (φ x) (φ y)]

/-- The inverse `e.symm` of a non-unital `R`-algebra equivalence `e : P₁ ≃ₙₐ[R] P₂` whose forward
map preserves the bracket is also a non-unital Poisson algebra homomorphism. -/
theorem IsNonUnitalPoissonAlgHom.symm_of_nonUnitalAlgEquiv {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁}
    {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂} {e : P₁ ≃ₙₐ[R] P₂}
    (he : IsNonUnitalPoissonAlgHom B₁ B₂ e.toNonUnitalAlgHom) :
    IsNonUnitalPoissonAlgHom B₂ B₁ e.symm.toNonUnitalAlgHom := by
  intro x y
  apply e.injective
  simpa using (he (e.symm x) (e.symm y)).symm

/-- Preimage of a non-unital Poisson subalgebra under a Poisson homomorphism is a non-unital
Poisson subalgebra. -/
theorem IsNonUnitalPoissonAlgHom.isNonUnitalPoissonSubalgebra_comap {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁}
    {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂} {φ : P₁ →ₙₐ[R] P₂}
    (hφ : IsNonUnitalPoissonAlgHom B₁ B₂ φ) {K : Submodule R P₂}
    (hK : B₂.IsNonUnitalPoissonSubalgebra K) :
    B₁.IsNonUnitalPoissonSubalgebra (K.comap (φ : P₁ →ₗ[R] P₂)) := by
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · change φ (x * y) ∈ K
    rw [map_mul]
    exact hK.1 (φ x) hx (φ y) hy
  · change φ (B₁ x y) ∈ K
    rw [hφ x y]
    exact hK.2 (φ x) hx (φ y) hy

/-- Preimage of a non-unital Poisson ideal under a Poisson homomorphism is a non-unital Poisson
ideal. -/
theorem IsNonUnitalPoissonAlgHom.isNonUnitalPoissonIdeal_comap {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁}
    {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂} {φ : P₁ →ₙₐ[R] P₂}
    (hφ : IsNonUnitalPoissonAlgHom B₁ B₂ φ) {K : Submodule R P₂}
    (hK : B₂.IsNonUnitalPoissonIdeal K) :
    B₁.IsNonUnitalPoissonIdeal (K.comap (φ : P₁ →ₗ[R] P₂)) := by
  refine ⟨fun x y hy ↦ ?_, fun x y hy ↦ ?_⟩
  · change φ (x * y) ∈ K
    rw [map_mul]
    exact hK.1 (φ x) (φ y) hy
  · change φ (B₁ x y) ∈ K
    rw [hφ x y]
    exact hK.2 (φ x) (φ y) hy

/-- Surjective image of a Dedekind Poisson algebra along a Poisson homomorphism is Dedekind. -/
theorem IsDedekindPoisson.of_surjective {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁}
    {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂} {φ : P₁ →ₙₐ[R] P₂}
    (hD₁ : B₁.IsDedekindPoisson) (hφ : IsNonUnitalPoissonAlgHom B₁ B₂ φ)
    (hsurj : Function.Surjective φ) : B₂.IsDedekindPoisson := by
  intro K hK
  have hI : B₁.IsNonUnitalPoissonIdeal (K.comap (φ : P₁ →ₗ[R] P₂)) :=
    hD₁ _ (hφ.isNonUnitalPoissonSubalgebra_comap hK)
  refine ⟨fun y k hk ↦ ?_, fun y k hk ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨h, hh, rfl⟩ : ∃ h ∈ K.comap (φ : P₁ →ₗ[R] P₂), φ h = k := by
      obtain ⟨h, rfl⟩ := hsurj k
      exact ⟨h, hk, rfl⟩
    rw [← map_mul]
    exact hI.1 x h hh
  · obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨h, hh, rfl⟩ : ∃ h ∈ K.comap (φ : P₁ →ₗ[R] P₂), φ h = k := by
      obtain ⟨h, rfl⟩ := hsurj k
      exact ⟨h, hk, rfl⟩
    rw [← hφ x h]
    exact hI.2 x h hh

/-- The Dedekind property is invariant under non-unital Poisson algebra equivalence. -/
theorem isDedekindPoisson_iff_of_nonUnitalAlgEquiv {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁}
    {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂} {e : P₁ ≃ₙₐ[R] P₂}
    (he : IsNonUnitalPoissonAlgHom B₁ B₂ e.toNonUnitalAlgHom) :
    B₁.IsDedekindPoisson ↔ B₂.IsDedekindPoisson :=
  ⟨fun h₁ ↦ h₁.of_surjective he e.surjective,
   fun h₂ ↦ h₂.of_surjective he.symm_of_nonUnitalAlgEquiv e.symm.surjective⟩

end HomomorphismsAndQuotients

end LinearMap

end -- close @[expose] public section

public section

namespace LinearMap

section Quotient

variable (R : Type*) [CommRing R] {P : Type*} [NonUnitalCommRing P] [Module R P]

private def quotientMkLinear (I : TwoSidedIdeal P) [I.IsSMulInvariant R] :
    P →ₗ[R] (P ⧸ I) where
  toFun := TwoSidedIdeal.Quotient.mk I
  map_add' := map_add _
  map_smul' r x := TwoSidedIdeal.Quotient.mk_smul I r x

private theorem quotientMkLinear_apply (I : TwoSidedIdeal P) [I.IsSMulInvariant R] (x : P) :
    quotientMkLinear R I x = TwoSidedIdeal.Quotient.mk I x := rfl

variable {R}

private def quotientLiftLinear {M : Type*} [AddCommGroup M] [Module R M]
    (I : TwoSidedIdeal P) [I.IsSMulInvariant R] (f : P →ₗ[R] M) (hf : ∀ x ∈ I, f x = 0) :
    (P ⧸ I) →ₗ[R] M where
  toFun := QuotientAddGroup.lift (AddSubgroup.ofClass I) f.toAddMonoidHom hf
  map_add' := (QuotientAddGroup.lift (AddSubgroup.ofClass I) f.toAddMonoidHom hf).map_add
  map_smul' r q := by
    obtain ⟨x, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q
    rw [← TwoSidedIdeal.Quotient.mk_smul, ← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk,
      ← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]
    exact f.map_smul r x

private theorem quotientLiftLinear_mk {M : Type*} [AddCommGroup M] [Module R M]
    (I : TwoSidedIdeal P) [I.IsSMulInvariant R] (f : P →ₗ[R] M) (hf : ∀ x ∈ I, f x = 0)
    (x : P) : quotientLiftLinear I f hf (TwoSidedIdeal.Quotient.mk I x) = f x := by
  rw [← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]
  rfl

private def quotientRight (B : P →ₗ[R] P →ₗ[R] P) (I : TwoSidedIdeal P) [I.IsSMulInvariant R]
    (hI : ∀ x : P, ∀ y ∈ I, B x y ∈ I) : P →ₗ[R] (P ⧸ I) →ₗ[R] (P ⧸ I) where
  toFun x := quotientLiftLinear I ((quotientMkLinear R I).comp (B x)) fun y hy ↦ by
    simp only [comp_apply, quotientMkLinear_apply]
    exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (hI x y hy)
  map_add' x₁ x₂ := by
    ext q
    obtain ⟨y, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q
    simp only [quotientLiftLinear_mk, LinearMap.add_apply, comp_apply, quotientMkLinear_apply,
      map_add]
  map_smul' r x := by
    ext q
    obtain ⟨y, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q
    simp only [quotientLiftLinear_mk, LinearMap.smul_apply, comp_apply, quotientMkLinear_apply,
      RingHom.id_apply, map_smul]

/-- Quotient `R`-bilinear bracket on `P ⧸ I` induced by a non-unital Poisson bracket `B` and an
`R`-scalar-invariant two-sided ideal `I` satisfying `B x y ∈ I` for `y ∈ I`. -/
def IsNonUnitalPoissonBracket.quotient {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsNonUnitalPoissonBracket)
    (I : TwoSidedIdeal P) [I.IsSMulInvariant R] (hI : ∀ x : P, ∀ y ∈ I, B x y ∈ I) :
    (P ⧸ I) →ₗ[R] (P ⧸ I) →ₗ[R] (P ⧸ I) :=
  quotientLiftLinear I (quotientRight B I hI) fun x hx ↦ by
    ext q
    obtain ⟨y, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q
    simp only [quotientRight, LinearMap.coe_mk, AddHom.coe_mk, quotientLiftLinear_mk, comp_apply,
      quotientMkLinear_apply, LinearMap.zero_apply]
    rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, hB.skew x y]
    exact I.neg_mem (hI y x hx)

/-- Evaluation of `IsNonUnitalPoissonBracket.quotient` on quotient cosets. -/
@[simp, grind =]
theorem IsNonUnitalPoissonBracket.quotient_mk_mk {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) (I : TwoSidedIdeal P) [I.IsSMulInvariant R]
    (hI : ∀ x : P, ∀ y ∈ I, B x y ∈ I) (x y : P) :
    hB.quotient I hI (TwoSidedIdeal.Quotient.mk I x) (TwoSidedIdeal.Quotient.mk I y) =
      TwoSidedIdeal.Quotient.mk I (B x y) := by
  change quotientLiftLinear I (quotientRight B I hI) _ (TwoSidedIdeal.Quotient.mk I x)
    (TwoSidedIdeal.Quotient.mk I y) = TwoSidedIdeal.Quotient.mk I (B x y)
  rw [quotientLiftLinear_mk]
  simp only [quotientRight, LinearMap.coe_mk, AddHom.coe_mk, quotientLiftLinear_mk, comp_apply,
    quotientMkLinear_apply]

/-- The quotient bracket on `P ⧸ I` is a non-unital Poisson bracket. -/
theorem IsNonUnitalPoissonBracket.isNonUnitalPoissonBracket_quotient {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) (I : TwoSidedIdeal P) [I.IsSMulInvariant R]
    (hI : ∀ x : P, ∀ y ∈ I, B x y ∈ I) :
    (hB.quotient I hI).IsNonUnitalPoissonBracket := by
  refine ⟨fun q ↦ ?_, fun q₁ q₂ q₃ ↦ ?_, fun q₁ q₂ q₃ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q
    rw [quotient_mk_mk, hB.apply_self, map_zero]
  · obtain ⟨x, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q₁
    obtain ⟨y, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q₂
    obtain ⟨z, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q₃
    simp only [quotient_mk_mk, ← map_add, hB.jacobi, map_zero]
  · obtain ⟨x, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q₁
    obtain ⟨y, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q₂
    obtain ⟨z, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I q₃
    rw [← map_mul (TwoSidedIdeal.Quotient.mk I), quotient_mk_mk, quotient_mk_mk, quotient_mk_mk,
      hB.leibniz_right, map_add, map_mul, map_mul]

/-- The canonical quotient homomorphism `TwoSidedIdeal.Quotient.mkNonUnitalAlgHom R I` is a
non-unital Poisson algebra homomorphism onto `(P ⧸ I, hB.quotient I hI)`. -/
theorem IsNonUnitalPoissonBracket.isNonUnitalPoissonAlgHom_mkNonUnitalAlgHom
    {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsNonUnitalPoissonBracket) (I : TwoSidedIdeal P)
    [I.IsSMulInvariant R] (hI : ∀ x : P, ∀ y ∈ I, B x y ∈ I) :
    IsNonUnitalPoissonAlgHom B (hB.quotient I hI)
      (TwoSidedIdeal.Quotient.mkNonUnitalAlgHom R I) :=
  fun x y ↦ by simp [quotient_mk_mk]

/-- **Quotients of Dedekind Poisson algebras**: if `(P, B)` is Dedekind and `I` is a Poisson
ideal, then `P ⧸ I` with the quotient Poisson bracket is Dedekind. -/
theorem IsDedekindPoisson.quotient
    {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsNonUnitalPoissonBracket)
    (hD : B.IsDedekindPoisson) (I : Submodule R P) (hI : B.IsNonUnitalPoissonIdeal I) :
    (hB.quotient hI.toTwoSidedIdeal
      (fun x y hy ↦ hI.mem_toTwoSidedIdeal.mpr
        (hI.2 x y (hI.mem_toTwoSidedIdeal.mp hy)))).IsDedekindPoisson :=
  hD.of_surjective
    (hB.isNonUnitalPoissonAlgHom_mkNonUnitalAlgHom hI.toTwoSidedIdeal
      fun x y hy ↦ hI.mem_toTwoSidedIdeal.mpr (hI.2 x y (hI.mem_toTwoSidedIdeal.mp hy)))
    (TwoSidedIdeal.Quotient.mkNonUnitalAlgHom_surjective hI.toTwoSidedIdeal)

end Quotient

section Witnesses

variable (R : Type*) [CommRing R]

/-- Over any commutative ring `R`, `R` with standard multiplication and zero bracket is a Dedekind
non-unital Poisson algebra. -/
theorem isNonUnitalPoissonBracket_zero_ring :
    (0 : R →ₗ[R] R →ₗ[R] R).IsNonUnitalPoissonBracket :=
  isNonUnitalPoissonBracket_zero

/-- Over any commutative ring `R`, `R` with zero bracket is Dedekind (every `R`-submodule is an
ideal). -/
theorem isDedekindPoisson_zero_ring :
    (0 : R →ₗ[R] R →ₗ[R] R).IsDedekindPoisson := by
  intro H _
  refine ⟨fun x y hy ↦ ?_, fun _ _ _ ↦ zero_mem _⟩
  rw [← smul_eq_mul]
  exact H.smul_mem x hy

/-- Over any nontrivial commutative ring `R`, `R × R` with zero bracket is not a Dedekind Poisson
algebra (the diagonal `R • (1, 1)` is a Poisson subalgebra that fails to be an ideal). -/
theorem not_isDedekindPoisson_zero_prod [Nontrivial R] :
    ¬ (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R)).IsDedekindPoisson := by
  intro hD
  let H : Submodule R (R × R) := Submodule.span R {(1, 1)}
  have hH : (0 : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R)).IsNonUnitalPoissonSubalgebra H := by
    refine ⟨fun x hx y hy ↦ ?_, fun _ _ _ _ ↦ zero_mem _⟩
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨a * b, ?_⟩
    ext <;> simp
  have hmem : ((1, 0) : R × R) * (1, 1) ∈ H :=
    (hD H hH).1 (1, 0) (1, 1) (Submodule.subset_span (Set.mem_singleton _))
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have h1 : c = 1 := by simpa using congrArg Prod.fst hc
  have h2 : c = 0 := by simpa using congrArg Prod.snd hc
  exact one_ne_zero (h1.symm.trans h2)

/-- Over any nontrivial commutative ring `R`, `SymmetricAlgebra R (TauCeti.heisenberg R)` carries
a nonzero non-unital Poisson bracket `SymmetricAlgebra.liePoissonBracket`. -/
theorem exists_ne_zero_liePoissonBracket_heisenberg [Nontrivial R] :
    (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R)).IsNonUnitalPoissonBracket ∧
      SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R) ≠ 0 := by
  refine ⟨(isNonUnitalPoissonBracket_iff_isPoissonBracket _).mpr
    SymmetricAlgebra.isPoissonBracket_liePoissonBracket, ?_⟩
  exact SymmetricAlgebra.liePoissonBracket_heisenberg_ne_zero R

end Witnesses

end LinearMap

end
