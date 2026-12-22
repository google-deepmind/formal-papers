module

public import PaperLib.Algebra.NonAssociative.IdealQuotient
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Order.Irreducible

/-!
# Abelian, Prime, Semiprime Ideals and Subdirect Products for Non-Associative Algebras

Reusable theory of abelian (zero-square), completely prime, prime, and semiprime two-sided ideals
and algebras over an arbitrary commutative ring `R`, together with subdirect-product decompositions
extending `PaperLib.Algebra.NonAssociative.IdealQuotient`:

1. **Abelian ideals** (`PaperLib.NonAssocIdeal.IsAbelian`,
   `PaperLib.NonAssocIdeal.isAbelian_iff`, `PaperLib.NonAssocIdeal.isAbelian_iff_mul_eq_zero`,
   `PaperLib.NonAssocIdeal.isAbelian_bot`, `PaperLib.NonAssocIdeal.IsAbelian.mono`,
   `PaperLib.NonAssocIdeal.IsAbelian.map_of_surjective`,
   `PaperLib.NonUnitalAlgEquiv.isAbelian_map_iff`): ideals `I` with `I * I = ⊥` and invariance
   under algebra equivalences.
2. **Completely prime, prime, and semiprime ideals** (`PaperLib.NonAssocIdeal.IsCompletelyPrime`,
   `PaperLib.NonAssocIdeal.IsPrime`, `PaperLib.NonAssocIdeal.IsSemiprime`,
   `PaperLib.NonAssocIdeal.IsCompletelyPrime.isPrime`,
   `PaperLib.NonAssocIdeal.IsPrime.isSemiprime`, `PaperLib.NonAssocIdeal.IsPrime.infPrime`,
   `PaperLib.NonAssocIdeal.isSemiprime_sInf`, `PaperLib.NonAssocIdeal.isSemiprime_iInf`,
   `PaperLib.NonAssocIdeal.comap_isCompletelyPrime_iff_of_surjective`,
   `PaperLib.NonAssocIdeal.comap_isPrime_iff_of_surjective`,
   `PaperLib.NonAssocIdeal.comap_isSemiprime_iff_of_surjective`): complete hierarchy and
   surjective pullback invariance.
3. **Prime and semiprime non-associative algebras** (`PaperLib.NonAssocAlg.IsPrime`,
   `PaperLib.NonAssocAlg.IsSemiprime`, `PaperLib.NonAssocAlg.isPrime_iff`,
   `PaperLib.NonAssocAlg.isSemiprime_iff_forall_isAbelian`,
   `PaperLib.NonAssocIdeal.isPrime_iff_isPrime_quotient`,
   `PaperLib.NonAssocIdeal.isSemiprime_iff_isSemiprime_quotient`): quotient characterization of
   prime and semiprime ideals.
4. **Subdirect products** (`PaperLib.NonAssocAlg.piQuotientHom`,
   `PaperLib.NonAssocAlg.IsSubdirectProduct`,
   `PaperLib.NonAssocAlg.isSubdirectProduct_piQuotientHom`,
   `PaperLib.NonAssocAlg.IsSubdirectProduct.isSemiprime`): diagonal quotient homomorphisms,
   subdirect-product realizations from `⨅ i, I i = ⊥`, and semiprimality of subdirect products
   of semiprime algebras.
5. **Non-associative separating witnesses**: primality of `ℚ`, primality (yet non-complete
   primality) of the left Novikov algebra `GelfandDorfman Polynomial.derivative' 0` over `ℚ[X]`,
   semiprimality and subdirect decomposition (yet non-primality) of its direct square, and
   non-semiprimality of a non-abelian left Novikov product with a nonzero abelian ideal.

## Main declarations

- `PaperLib.NonAssocIdeal.IsAbelian`, `PaperLib.NonAssocIdeal.isAbelian_iff`,
  `PaperLib.NonAssocIdeal.isAbelian_iff_mul_eq_zero`,
  `PaperLib.NonUnitalAlgEquiv.isAbelian_map_iff`.
- `PaperLib.NonAssocIdeal.IsCompletelyPrime`, `PaperLib.NonAssocIdeal.IsPrime`,
  `PaperLib.NonAssocIdeal.IsSemiprime`, `PaperLib.NonAssocIdeal.IsCompletelyPrime.isPrime`,
  `PaperLib.NonAssocIdeal.IsPrime.isSemiprime`, `PaperLib.NonAssocIdeal.IsPrime.infPrime`,
  `PaperLib.NonAssocIdeal.isSemiprime_sInf`,
  `PaperLib.NonAssocIdeal.comap_isPrime_iff_of_surjective`,
  `PaperLib.NonAssocIdeal.comap_isSemiprime_iff_of_surjective`.
- `PaperLib.NonAssocAlg.IsPrime`, `PaperLib.NonAssocAlg.IsSemiprime`,
  `PaperLib.NonAssocAlg.isPrime_iff`, `PaperLib.NonAssocAlg.isSemiprime_iff_forall_isAbelian`,
  `PaperLib.NonAssocIdeal.isPrime_iff_isPrime_quotient`,
  `PaperLib.NonAssocIdeal.isSemiprime_iff_isSemiprime_quotient`.
- `PaperLib.NonAssocAlg.piQuotientHom`, `PaperLib.NonAssocAlg.IsSubdirectProduct`,
  `PaperLib.NonAssocAlg.isSubdirectProduct_piQuotientHom`,
  `PaperLib.NonAssocAlg.IsSubdirectProduct.isSemiprime`.

## References

* Alexander S. Panasenko, *The Kothe Radical in Novikov Algebras*, arXiv:2610.36903 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped NonUnitalAlgEquiv

namespace PaperLib

namespace NonAssocIdeal

section Abelian

variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing B] [Module R B]

/-- A two-sided ideal `I` of a non-associative `R`-algebra is *abelian* (has zero multiplication)
if `I * I = ⊥`. -/
def IsAbelian (I : NonAssocIdeal R A) : Prop :=
  I * I = ⊥

/-- Unfolding equation for `NonAssocIdeal.IsAbelian`. -/
theorem isAbelian_def (I : NonAssocIdeal R A) : I.IsAbelian = (I * I = ⊥) := by rfl

/-- Characterization of `NonAssocIdeal.IsAbelian` as `I * I = ⊥`. -/
@[simp, grind =]
theorem isAbelian_iff (I : NonAssocIdeal R A) : I.IsAbelian ↔ I * I = ⊥ := by rfl

/-- Elementwise characterization of `NonAssocIdeal.IsAbelian`: `x * y = 0` for all `x, y ∈ I`. -/
theorem isAbelian_iff_mul_eq_zero (I : NonAssocIdeal R A) :
    I.IsAbelian ↔ ∀ x ∈ I, ∀ y ∈ I, x * y = 0 := by
  rw [isAbelian_iff, ← le_bot_iff, mul_le]
  simp_rw [mem_bot]

/-- In an abelian ideal `I`, every product of elements of `I` vanishes. -/
theorem IsAbelian.mul_eq_zero {I : NonAssocIdeal R A} (hI : I.IsAbelian) {x y : A}
    (hx : x ∈ I) (hy : y ∈ I) : x * y = 0 :=
  (isAbelian_iff_mul_eq_zero I).mp hI x hx y hy

/-- The zero ideal `⊥` is abelian. -/
theorem isAbelian_bot : (⊥ : NonAssocIdeal R A).IsAbelian := by
  rw [isAbelian_iff, bot_mul]

/-- Any two-sided ideal contained in an abelian ideal is abelian. -/
theorem IsAbelian.mono {I J : NonAssocIdeal R A} (hJ : J.IsAbelian) (hIJ : I ≤ J) :
    I.IsAbelian := by
  rw [isAbelian_iff, ← le_bot_iff]
  exact (mul_mono hIJ hIJ).trans (isAbelian_iff J |>.mp hJ).le

/-- Pushing forward an abelian ideal along a surjective algebra homomorphism yields an abelian
ideal. -/
theorem IsAbelian.map_of_surjective {f : A →ₙₐ[R] B} (hf : Function.Surjective f)
    {I : NonAssocIdeal R A} (hI : I.IsAbelian) : (I.map f).IsAbelian := by
  rw [isAbelian_iff, ← map_mul_of_surjective f hf, (isAbelian_iff I).mp hI, map_bot]

end Abelian

end NonAssocIdeal

namespace NonUnitalAlgEquiv

/-- A non-unital `R`-algebra equivalence preserves and reflects abelianness of two-sided
ideals. -/
theorem isAbelian_map_iff {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [NonUnitalNonAssocRing B] [Module R B] (e : A ≃ₙₐ[R] B) (I : NonAssocIdeal R A) :
    (I.map e.toNonUnitalAlgHom).IsAbelian ↔ I.IsAbelian := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_of_surjective e.surjective⟩
  rw [NonAssocIdeal.isAbelian_iff_mul_eq_zero] at h ⊢
  intro x hx y hy
  apply e.injective
  rw [map_mul, map_zero]
  exact h (e x) ((NonAssocIdeal.mem_map_iff_of_surjective _ e.surjective).mpr ⟨x, hx, rfl⟩)
    (e y) ((NonAssocIdeal.mem_map_iff_of_surjective _ e.surjective).mpr ⟨y, hy, rfl⟩)

end NonUnitalAlgEquiv

namespace NonAssocIdeal

section CompletelyPrime

variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing B] [Module R B]

/-- A two-sided ideal `P` of a non-associative `R`-algebra `A` is *completely prime* if `P ≠ ⊤`
and `a * b ∈ P → a ∈ P ∨ b ∈ P` for all `a, b : A`. -/
class IsCompletelyPrime (P : NonAssocIdeal R A) : Prop where
  /-- A completely prime two-sided ideal is proper. -/
  ne_top' : P ≠ ⊤
  /-- Elementwise primality: `a * b ∈ P` implies `a ∈ P` or `b ∈ P`. -/
  mem_or_mem' : ∀ {a b : A}, a * b ∈ P → a ∈ P ∨ b ∈ P

/-- Characterization of `NonAssocIdeal.IsCompletelyPrime`. -/
theorem isCompletelyPrime_iff (P : NonAssocIdeal R A) :
    P.IsCompletelyPrime ↔ P ≠ ⊤ ∧ ∀ a b : A, a * b ∈ P → a ∈ P ∨ b ∈ P :=
  ⟨fun h ↦ ⟨h.ne_top', @h.mem_or_mem'⟩, fun h ↦ ⟨h.1, @h.2⟩⟩

/-- Every completely prime two-sided ideal is proper (`P ≠ ⊤`). -/
theorem IsCompletelyPrime.ne_top {P : NonAssocIdeal R A} (hP : P.IsCompletelyPrime) : P ≠ ⊤ :=
  hP.ne_top'

/-- If `P` is completely prime and `a * b ∈ P`, then `a ∈ P` or `b ∈ P`. -/
theorem IsCompletelyPrime.mem_or_mem {P : NonAssocIdeal R A} (hP : P.IsCompletelyPrime)
    {a b : A} (hab : a * b ∈ P) : a ∈ P ∨ b ∈ P :=
  hP.mem_or_mem' hab

/-- The improper ideal `⊤` is not completely prime. -/
@[simp]
theorem not_isCompletelyPrime_top : ¬ (⊤ : NonAssocIdeal R A).IsCompletelyPrime :=
  fun h ↦ h.ne_top rfl

/-- A two-sided ideal `P` is completely prime if and only if `A ⧸ P` is nontrivial and has no
nonzero zero divisors. -/
theorem isCompletelyPrime_iff_nontrivial_and_noZeroDivisors_quotient (P : NonAssocIdeal R A) :
    P.IsCompletelyPrime ↔ Nontrivial (A ⧸ P) ∧ NoZeroDivisors (A ⧸ P) := by
  rw [isCompletelyPrime_iff, nontrivial_quotient_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun {x y} hxy ↦ ?_⟩, fun _ a b hab ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := Quotient.mk_surjective P x
    obtain ⟨b, rfl⟩ := Quotient.mk_surjective P y
    rw [← map_mul, Quotient.mk_eq_zero_iff] at hxy
    exact (h a b hxy).imp Quotient.mk_eq_zero_iff.mpr Quotient.mk_eq_zero_iff.mpr
  · have h0 : Quotient.mk P a * Quotient.mk P b = 0 := by
      rw [← map_mul, Quotient.mk_eq_zero_iff]; exact hab
    exact (mul_eq_zero.mp h0).imp Quotient.mk_eq_zero_iff.mp Quotient.mk_eq_zero_iff.mp

/-- Pullback of a two-sided ideal along a surjective homomorphism `f` is completely prime if and
only if the target ideal is completely prime. -/
theorem comap_isCompletelyPrime_iff_of_surjective (f : A →ₙₐ[R] B) (hf : Function.Surjective f)
    {Q : NonAssocIdeal R B} : (Q.comap f).IsCompletelyPrime ↔ Q.IsCompletelyPrime := by
  rw [isCompletelyPrime_iff, isCompletelyPrime_iff]
  have htop : Q.comap f ≠ ⊤ ↔ Q ≠ ⊤ := by
    refine not_congr ⟨fun h ↦ ?_, fun h ↦ h ▸ comap_top f⟩
    rw [← map_comap_of_surjective f hf Q, h, map_top_of_surjective f hf]
  refine and_congr htop ⟨fun h x y hxy ↦ ?_, fun h a b hab ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    simpa only [mem_comap, map_mul] using h a b (by simpa [mem_comap, map_mul] using hxy)
  · exact h (f a) (f b) (by simpa [mem_comap, map_mul] using hab)

end CompletelyPrime

section PrimeAndSemiprime

variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing B] [Module R B]

/-- A two-sided ideal `P` of a non-associative `R`-algebra `A` is *prime* if `P ≠ ⊤` and
`I * J ≤ P → I ≤ P ∨ J ≤ P` for all two-sided ideals `I, J : NonAssocIdeal R A`. -/
class IsPrime (P : NonAssocIdeal R A) : Prop where
  /-- A prime two-sided ideal is proper. -/
  ne_top' : P ≠ ⊤
  /-- Ideal-product primality: `I * J ≤ P` implies `I ≤ P` or `J ≤ P`. -/
  le_or_le' : ∀ {I J : NonAssocIdeal R A}, I * J ≤ P → I ≤ P ∨ J ≤ P

/-- Characterization of `NonAssocIdeal.IsPrime`. -/
theorem isPrime_iff (P : NonAssocIdeal R A) :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ I J : NonAssocIdeal R A, I * J ≤ P → I ≤ P ∨ J ≤ P :=
  ⟨fun h ↦ ⟨h.ne_top', @h.le_or_le'⟩, fun h ↦ ⟨h.1, @h.2⟩⟩

/-- Every prime two-sided ideal is proper (`P ≠ ⊤`). -/
theorem IsPrime.ne_top {P : NonAssocIdeal R A} (hP : P.IsPrime) : P ≠ ⊤ :=
  hP.ne_top'

/-- If `P` is prime and `I * J ≤ P`, then `I ≤ P` or `J ≤ P`. -/
theorem IsPrime.le_or_le {P I J : NonAssocIdeal R A} (hP : P.IsPrime) (h : I * J ≤ P) :
    I ≤ P ∨ J ≤ P :=
  hP.le_or_le' h

/-- The improper two-sided ideal `⊤` is not prime. -/
@[simp]
theorem not_isPrime_top : ¬ (⊤ : NonAssocIdeal R A).IsPrime :=
  fun h ↦ h.ne_top rfl

/-- Every prime two-sided ideal satisfies `I ⊓ J ≤ P → I ≤ P ∨ J ≤ P`. -/
theorem IsPrime.le_or_le_of_inf_le {P I J : NonAssocIdeal R A} (hP : P.IsPrime)
    (h : I ⊓ J ≤ P) : I ≤ P ∨ J ≤ P :=
  hP.le_or_le ((mul_le_inf (I := I) (J := J)).trans h)

/-- Every prime two-sided ideal is `InfPrime` in the complete lattice `NonAssocIdeal R A`. -/
theorem IsPrime.infPrime {P : NonAssocIdeal R A} (hP : P.IsPrime) : InfPrime P :=
  ⟨fun hmax ↦ hP.ne_top (isMax_iff_eq_top.mp hmax), fun _ _ h ↦ hP.le_or_le_of_inf_le h⟩

/-- Every completely prime two-sided ideal is prime. -/
theorem IsCompletelyPrime.isPrime {P : NonAssocIdeal R A} (hP : P.IsCompletelyPrime) :
    P.IsPrime where
  ne_top' := hP.ne_top
  le_or_le' {I J} hIJ := by
    by_cases hI : I ≤ P
    · exact Or.inl hI
    · right
      obtain ⟨x, hxI, hxP⟩ : ∃ x ∈ I, x ∉ P := by
        by_contra! hle
        exact hI hle
      exact fun y hyJ ↦ (hP.mem_or_mem (hIJ (mul_mem_mul hxI hyJ))).resolve_left hxP

/-- Instance upgrading a completely prime two-sided ideal to a prime two-sided ideal. -/
instance (priority := 100) IsCompletelyPrime.instIsPrime (P : NonAssocIdeal R A)
    [hP : P.IsCompletelyPrime] : P.IsPrime :=
  hP.isPrime

/-- A two-sided ideal `I` of a non-associative `R`-algebra `A` is *semiprime* if `J * J ≤ I`
implies `J ≤ I` for every two-sided ideal `J : NonAssocIdeal R A`. -/
class IsSemiprime (I : NonAssocIdeal R A) : Prop where
  /-- Ideal-square semiprimality: `J * J ≤ I` implies `J ≤ I`. -/
  le_of_mul_self_le' : ∀ {J : NonAssocIdeal R A}, J * J ≤ I → J ≤ I

/-- Characterization of `NonAssocIdeal.IsSemiprime`. -/
theorem isSemiprime_iff (I : NonAssocIdeal R A) :
    I.IsSemiprime ↔ ∀ J : NonAssocIdeal R A, J * J ≤ I → J ≤ I :=
  ⟨fun h ↦ @h.le_of_mul_self_le', fun h ↦ ⟨@h⟩⟩

/-- If `I` is semiprime and `J * J ≤ I`, then `J ≤ I`. -/
theorem IsSemiprime.le_of_mul_self_le {I J : NonAssocIdeal R A} (hI : I.IsSemiprime)
    (h : J * J ≤ I) : J ≤ I :=
  hI.le_of_mul_self_le' h

/-- Every prime two-sided ideal is semiprime. -/
theorem IsPrime.isSemiprime {P : NonAssocIdeal R A} (hP : P.IsPrime) : P.IsSemiprime where
  le_of_mul_self_le' h := (hP.le_or_le h).elim id id

/-- Instance upgrading a prime two-sided ideal to a semiprime two-sided ideal. -/
instance (priority := 100) IsPrime.instIsSemiprime (P : NonAssocIdeal R A) [hP : P.IsPrime] :
    P.IsSemiprime :=
  hP.isSemiprime

/-- The improper ideal `⊤` is semiprime. -/
instance instIsSemiprimeTop : (⊤ : NonAssocIdeal R A).IsSemiprime where
  le_of_mul_self_le' _ := le_top

/-- The infimum `sInf S` of any family of semiprime two-sided ideals is semiprime. -/
theorem isSemiprime_sInf {S : Set (NonAssocIdeal R A)} (hS : ∀ J ∈ S, J.IsSemiprime) :
    (sInf S).IsSemiprime where
  le_of_mul_self_le' h := le_sInf fun K hK ↦ (hS K hK).le_of_mul_self_le (h.trans (sInf_le hK))

/-- The indexed infimum `⨅ i, I i` of semiprime two-sided ideals is semiprime. -/
theorem isSemiprime_iInf {ι : Sort*} {I : ι → NonAssocIdeal R A}
    (hI : ∀ i, (I i).IsSemiprime) : (⨅ i, I i).IsSemiprime where
  le_of_mul_self_le' h := le_iInf fun i ↦ (hI i).le_of_mul_self_le (h.trans (iInf_le I i))

/-- The meet `I ⊓ J` of two semiprime two-sided ideals is semiprime. -/
instance instIsSemiprimeInf (I J : NonAssocIdeal R A) [hI : I.IsSemiprime]
    [hJ : J.IsSemiprime] : (I ⊓ J).IsSemiprime where
  le_of_mul_self_le' h :=
    le_inf (hI.le_of_mul_self_le (h.trans inf_le_left))
      (hJ.le_of_mul_self_le (h.trans inf_le_right))

/-- Pullback of an ideal along a surjective algebra homomorphism is prime if and only if the
target ideal is prime. -/
theorem comap_isPrime_iff_of_surjective (f : A →ₙₐ[R] B) (hf : Function.Surjective f)
    {Q : NonAssocIdeal R B} : (Q.comap f).IsPrime ↔ Q.IsPrime := by
  rw [isPrime_iff, isPrime_iff]
  have htop : Q.comap f ≠ ⊤ ↔ Q ≠ ⊤ := by
    refine not_congr ⟨fun h ↦ ?_, fun h ↦ h ▸ comap_top f⟩
    rw [← map_comap_of_surjective f hf Q, h, map_top_of_surjective f hf]
  refine and_congr htop ⟨fun h I' J' hIJ' ↦ ?_, fun h I J hIJ ↦ ?_⟩
  · have hmul : (I'.comap f) * (J'.comap f) ≤ Q.comap f := by
      rw [← map_le_iff_le_comap, map_mul_of_surjective f hf,
        map_comap_of_surjective f hf I', map_comap_of_surjective f hf J']
      exact hIJ'
    rcases h (I'.comap f) (J'.comap f) hmul with hI' | hJ'
    · exact Or.inl ((map_comap_of_surjective f hf I').symm ▸ (map_le_iff_le_comap f).mpr hI')
    · exact Or.inr ((map_comap_of_surjective f hf J').symm ▸ (map_le_iff_le_comap f).mpr hJ')
  · have hmul : (I.map f) * (J.map f) ≤ Q := by
      rw [← map_mul_of_surjective f hf, map_le_iff_le_comap]
      exact hIJ
    exact (h (I.map f) (J.map f) hmul).imp
      (map_le_iff_le_comap f).mp (map_le_iff_le_comap f).mp

/-- Pushforward of an ideal containing `ker f` along a surjective algebra homomorphism is prime if
and only if the ideal itself is prime. -/
theorem map_isPrime_iff_of_ker_le (f : A →ₙₐ[R] B) (hf : Function.Surjective f)
    {P : NonAssocIdeal R A} (hker : ker f ≤ P) : (P.map f).IsPrime ↔ P.IsPrime := by
  rw [← comap_isPrime_iff_of_surjective f hf, comap_map_eq_self_of_ker_le f hf hker]

/-- Pullback of an ideal along a surjective algebra homomorphism is semiprime if and only if the
target ideal is semiprime. -/
theorem comap_isSemiprime_iff_of_surjective (f : A →ₙₐ[R] B) (hf : Function.Surjective f)
    {Q : NonAssocIdeal R B} : (Q.comap f).IsSemiprime ↔ Q.IsSemiprime := by
  rw [isSemiprime_iff, isSemiprime_iff]
  refine ⟨fun h J' hJJ' ↦ ?_, fun h J hJJ ↦ ?_⟩
  · have hmul : (J'.comap f) * (J'.comap f) ≤ Q.comap f := by
      rw [← map_le_iff_le_comap, map_mul_of_surjective f hf, map_comap_of_surjective f hf J']
      exact hJJ'
    exact (map_comap_of_surjective f hf J').symm ▸
      (map_le_iff_le_comap f).mpr (h (J'.comap f) hmul)
  · have hmul : (J.map f) * (J.map f) ≤ Q := by
      rw [← map_mul_of_surjective f hf, map_le_iff_le_comap]
      exact hJJ
    exact (map_le_iff_le_comap f).mp (h (J.map f) hmul)

/-- Pushforward of an ideal containing `ker f` along a surjective algebra homomorphism is semiprime
if and only if the ideal itself is semiprime. -/
theorem map_isSemiprime_iff_of_ker_le (f : A →ₙₐ[R] B) (hf : Function.Surjective f)
    {I : NonAssocIdeal R A} (hker : ker f ≤ I) : (I.map f).IsSemiprime ↔ I.IsSemiprime := by
  rw [← comap_isSemiprime_iff_of_surjective f hf, comap_map_eq_self_of_ker_le f hf hker]

/-- `(⊥ : NonAssocIdeal R A) ≠ ⊤` if and only if `A` is nontrivial. -/
theorem bot_ne_top_iff_nontrivial : (⊥ : NonAssocIdeal R A) ≠ ⊤ ↔ Nontrivial A := by
  rw [← not_subsingleton_iff_nontrivial]
  refine not_congr ⟨fun h ↦ subsingleton_iff.mpr fun x y ↦ ?_, fun h ↦ ?_⟩
  · rw [← sub_eq_zero, ← mem_bot (R := R), h]
    exact mem_top
  · rw [NonAssocIdeal.eq_top_iff]
    intro x
    rw [mem_bot]
    exact Subsingleton.elim x 0

/-- The zero ideal `⊥` of a non-associative `R`-algebra `A` is completely prime if and only if
`A` is nontrivial and has no zero divisors. -/
theorem isCompletelyPrime_bot_iff :
    (⊥ : NonAssocIdeal R A).IsCompletelyPrime ↔ Nontrivial A ∧ NoZeroDivisors A := by
  rw [isCompletelyPrime_iff, bot_ne_top_iff_nontrivial]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun {a b} hab ↦ ?_⟩, fun _ a b hab ↦ ?_⟩
  · exact (h a b (mem_bot.mpr hab)).imp mem_bot.mp mem_bot.mp
  · exact (mul_eq_zero.mp (mem_bot.mp hab)).imp mem_bot.mpr mem_bot.mpr

/-- In a nontrivial non-associative `R`-algebra with no zero divisors, the zero ideal `⊥` is
completely prime. -/
theorem isCompletelyPrime_bot [Nontrivial A] [NoZeroDivisors A] :
    (⊥ : NonAssocIdeal R A).IsCompletelyPrime :=
  isCompletelyPrime_bot_iff.mpr ⟨inferInstance, inferInstance⟩

end PrimeAndSemiprime

end NonAssocIdeal

namespace NonAssocAlg

section AlgebraPrimeAndSemiprime

/-- A non-associative `R`-algebra `A` is *prime* if `(⊥ : NonAssocIdeal R A)` is a prime
two-sided ideal (`A` is nontrivial and `I * J = ⊥ → I = ⊥ ∨ J = ⊥` for two-sided ideals). -/
def IsPrime (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A] : Prop :=
  (⊥ : NonAssocIdeal R A).IsPrime

/-- Unfolding equation for `NonAssocAlg.IsPrime`. -/
theorem isPrime_def (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A] :
    IsPrime R A = (⊥ : NonAssocIdeal R A).IsPrime := by rfl

/-- A non-associative `R`-algebra `A` is *semiprime* if `(⊥ : NonAssocIdeal R A)` is a semiprime
two-sided ideal (`J * J = ⊥ → J = ⊥`). -/
def IsSemiprime (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A] : Prop :=
  (⊥ : NonAssocIdeal R A).IsSemiprime

/-- Unfolding equation for `NonAssocAlg.IsSemiprime`. -/
theorem isSemiprime_def (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A] :
    IsSemiprime R A = (⊥ : NonAssocIdeal R A).IsSemiprime := by rfl

section

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- Characterization of `NonAssocAlg.IsPrime` as primality of `(⊥ : NonAssocIdeal R A)`. -/
theorem isPrime_iff_isPrime_bot : IsPrime R A ↔ (⊥ : NonAssocIdeal R A).IsPrime := by rfl

/-- A non-associative `R`-algebra `A` is prime if and only if `A` is nontrivial and
`I * J = ⊥ → I = ⊥ ∨ J = ⊥` for all two-sided ideals `I, J : NonAssocIdeal R A`. -/
theorem isPrime_iff :
    IsPrime R A ↔ Nontrivial A ∧ ∀ I J : NonAssocIdeal R A, I * J = ⊥ → I = ⊥ ∨ J = ⊥ := by
  rw [isPrime_iff_isPrime_bot, NonAssocIdeal.isPrime_iff,
    NonAssocIdeal.bot_ne_top_iff_nontrivial]
  simp_rw [le_bot_iff]

/-- Every prime non-associative `R`-algebra is nontrivial. -/
theorem IsPrime.nontrivial (h : IsPrime R A) : Nontrivial A :=
  (isPrime_iff.mp h).1

/-- Every nontrivial non-associative `R`-algebra with no zero divisors is prime. -/
theorem isPrime_of_noZeroDivisors [Nontrivial A] [NoZeroDivisors A] : IsPrime R A :=
  isPrime_iff_isPrime_bot.mpr NonAssocIdeal.isCompletelyPrime_bot.isPrime

/-- Characterization of `NonAssocAlg.IsSemiprime` as semiprimality of `(⊥ : NonAssocIdeal R A)`.
-/
theorem isSemiprime_iff_isSemiprime_bot :
    IsSemiprime R A ↔ (⊥ : NonAssocIdeal R A).IsSemiprime := by rfl

/-- Every prime non-associative `R`-algebra is semiprime. -/
theorem IsPrime.isSemiprime (h : IsPrime R A) : IsSemiprime R A :=
  NonAssocIdeal.IsPrime.isSemiprime h

/-- A non-associative `R`-algebra `A` is semiprime if and only if it contains no nonzero abelian
two-sided ideals. -/
theorem isSemiprime_iff_forall_isAbelian :
    IsSemiprime R A ↔ ∀ I : NonAssocIdeal R A, I.IsAbelian → I = ⊥ := by
  rw [isSemiprime_iff_isSemiprime_bot, NonAssocIdeal.isSemiprime_iff]
  simp_rw [le_bot_iff, NonAssocIdeal.isAbelian_iff]

end

end AlgebraPrimeAndSemiprime

end NonAssocAlg

namespace NonAssocIdeal

section QuotientBridges

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- `(⊥ : NonAssocIdeal R A).IsPrime` holds if and only if `NonAssocAlg.IsPrime R A`. -/
theorem isPrime_bot_iff : (⊥ : NonAssocIdeal R A).IsPrime ↔ NonAssocAlg.IsPrime R A := by rfl

/-- `(⊥ : NonAssocIdeal R A).IsSemiprime` holds if and only if `NonAssocAlg.IsSemiprime R A`. -/
theorem isSemiprime_bot_iff :
    (⊥ : NonAssocIdeal R A).IsSemiprime ↔ NonAssocAlg.IsSemiprime R A := by rfl

/-- A two-sided ideal `P : NonAssocIdeal R A` is prime if and only if `A ⧸ P` is a prime
`R`-algebra. -/
theorem isPrime_iff_isPrime_quotient (P : NonAssocIdeal R A) :
    P.IsPrime ↔ NonAssocAlg.IsPrime R (A ⧸ P) := by
  rw [NonAssocAlg.isPrime_iff_isPrime_bot,
    ← comap_isPrime_iff_of_surjective (Quotient.mk P) (Quotient.mk_surjective P),
    comap_bot_eq_ker, Quotient.ker_mk]

/-- A two-sided ideal `I : NonAssocIdeal R A` is semiprime if and only if `A ⧸ I` is a semiprime
`R`-algebra. -/
theorem isSemiprime_iff_isSemiprime_quotient (I : NonAssocIdeal R A) :
    I.IsSemiprime ↔ NonAssocAlg.IsSemiprime R (A ⧸ I) := by
  rw [NonAssocAlg.isSemiprime_iff_isSemiprime_bot,
    ← comap_isSemiprime_iff_of_surjective (Quotient.mk I) (Quotient.mk_surjective I),
    comap_bot_eq_ker, Quotient.ker_mk]

end QuotientBridges

end NonAssocIdeal

namespace NonUnitalAlgEquiv

/-- A non-unital `R`-algebra equivalence preserves and reflects `NonAssocAlg.IsPrime`. -/
theorem isPrime_iff {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [NonUnitalNonAssocRing B] [Module R B] (e : A ≃ₙₐ[R] B) :
    NonAssocAlg.IsPrime R A ↔ NonAssocAlg.IsPrime R B := by
  rw [NonAssocAlg.isPrime_iff_isPrime_bot, NonAssocAlg.isPrime_iff_isPrime_bot,
    ← NonAssocIdeal.comap_isPrime_iff_of_surjective e.toNonUnitalAlgHom e.surjective,
    NonAssocIdeal.comap_bot_eq_ker,
    (NonAssocIdeal.injective_iff_ker_eq_bot e.toNonUnitalAlgHom).mp e.injective]

/-- A non-unital `R`-algebra equivalence preserves and reflects `NonAssocAlg.IsSemiprime`. -/
theorem isSemiprime_iff {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [NonUnitalNonAssocRing B] [Module R B] (e : A ≃ₙₐ[R] B) :
    NonAssocAlg.IsSemiprime R A ↔ NonAssocAlg.IsSemiprime R B := by
  rw [NonAssocAlg.isSemiprime_iff_isSemiprime_bot, NonAssocAlg.isSemiprime_iff_isSemiprime_bot,
    ← NonAssocIdeal.comap_isSemiprime_iff_of_surjective e.toNonUnitalAlgHom e.surjective,
    NonAssocIdeal.comap_bot_eq_ker,
    (NonAssocIdeal.injective_iff_ker_eq_bot e.toNonUnitalAlgHom).mp e.injective]

end NonUnitalAlgEquiv

namespace NonAssocAlg

section SubdirectProduct

/-- A non-unital `R`-algebra homomorphism `f : A →ₙₐ[R] ∀ i, B i` realizes `A` as a *subdirect
product* of the family `(B i)` if `f` is injective and every coordinate projection `a ↦ f a i` is
surjective. -/
def IsSubdirectProduct (R : Type*) {A ι : Type*} {B : ι → Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A]
    [∀ i, NonUnitalNonAssocRing (B i)] [∀ i, Module R (B i)]
    (f : A →ₙₐ[R] ∀ i, B i) : Prop :=
  Function.Injective f ∧ ∀ i : ι, Function.Surjective (fun a : A ↦ f a i)

/-- Unfolding equation for `NonAssocAlg.IsSubdirectProduct`. -/
theorem isSubdirectProduct_def (R : Type*) {A ι : Type*} {B : ι → Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A]
    [∀ i, NonUnitalNonAssocRing (B i)] [∀ i, Module R (B i)] (f : A →ₙₐ[R] ∀ i, B i) :
    IsSubdirectProduct R f =
      (Function.Injective f ∧ ∀ i : ι, Function.Surjective (fun a : A ↦ f a i)) := by rfl

/-- Characterization of `NonAssocAlg.IsSubdirectProduct`. -/
theorem isSubdirectProduct_iff (R : Type*) {A ι : Type*} {B : ι → Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A]
    [∀ i, NonUnitalNonAssocRing (B i)] [∀ i, Module R (B i)] (f : A →ₙₐ[R] ∀ i, B i) :
    IsSubdirectProduct R f ↔
      Function.Injective f ∧ ∀ i : ι, Function.Surjective (fun a : A ↦ f a i) := by rfl

section

variable {R A ι : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- Canonical diagonal quotient homomorphism `A →ₙₐ[R] ∀ i, A ⧸ I i` associated with a family
of two-sided ideals `I : ι → NonAssocIdeal R A`. -/
def piQuotientHom (I : ι → NonAssocIdeal R A) : A →ₙₐ[R] ∀ i, A ⧸ I i where
  toFun a i := NonAssocIdeal.Quotient.mk (I i) a
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp
  map_mul' a b := by ext i; simp
  map_smul' r a := by ext i; simp

@[simp, grind =]
theorem piQuotientHom_apply (I : ι → NonAssocIdeal R A) (a : A) (i : ι) :
    piQuotientHom I a i = NonAssocIdeal.Quotient.mk (I i) a := by rfl

/-- The kernel of `piQuotientHom I` equals the indexed intersection `⨅ i, I i`. -/
@[simp, grind =]
theorem ker_piQuotientHom (I : ι → NonAssocIdeal R A) :
    NonAssocIdeal.ker (piQuotientHom I) = ⨅ i, I i := by
  ext x
  simp [funext_iff]

/-- `piQuotientHom I` is injective if and only if `⨅ i, I i = ⊥`. -/
theorem piQuotientHom_injective_iff (I : ι → NonAssocIdeal R A) :
    Function.Injective (piQuotientHom I) ↔ (⨅ i, I i) = ⊥ := by
  rw [NonAssocIdeal.injective_iff_ker_eq_bot, ker_piQuotientHom]

/-- If `⨅ i, I i = ⊥`, then `piQuotientHom I : A →ₙₐ[R] ∀ i, A ⧸ I i` realizes `A` as a
subdirect product of the quotient algebras `A ⧸ I i`. -/
theorem isSubdirectProduct_piQuotientHom {I : ι → NonAssocIdeal R A}
    (h : (⨅ i, I i) = ⊥) : IsSubdirectProduct R (piQuotientHom I) :=
  ⟨(piQuotientHom_injective_iff I).mpr h,
    fun i q ↦ NonAssocIdeal.Quotient.mk_surjective (I i) q⟩

/-- `piQuotientHom I` is a subdirect-product realization if and only if `⨅ i, I i = ⊥`. -/
theorem isSubdirectProduct_piQuotientHom_iff (I : ι → NonAssocIdeal R A) :
    IsSubdirectProduct R (piQuotientHom I) ↔ (⨅ i, I i) = ⊥ :=
  ⟨fun h ↦ (piQuotientHom_injective_iff I).mp h.1, isSubdirectProduct_piQuotientHom⟩

section

variable {B : ι → Type*} [∀ i, NonUnitalNonAssocRing (B i)] [∀ i, Module R (B i)]

/-- Injectivity component of a subdirect-product realization. -/
theorem IsSubdirectProduct.injective
    {f : A →ₙₐ[R] ∀ i, B i} (h : IsSubdirectProduct R f) : Function.Injective f :=
  h.1

/-- Coordinate surjectivity component of a subdirect-product realization. -/
theorem IsSubdirectProduct.surjective_eval
    {f : A →ₙₐ[R] ∀ i, B i} (h : IsSubdirectProduct R f) (i : ι) :
    Function.Surjective (fun a : A ↦ f a i) :=
  h.2 i

private def coordHom (f : A →ₙₐ[R] ∀ i, B i) (i : ι) : A →ₙₐ[R] B i where
  toFun a := f a i
  map_zero' := by simp
  map_add' a b := by simp
  map_mul' a b := by simp
  map_smul' r a := by simp

/-- Every algebra admitting a subdirect-product realization into semiprime algebras is
semiprime. -/
theorem IsSubdirectProduct.isSemiprime
    {f : A →ₙₐ[R] ∀ i, B i} (hf : IsSubdirectProduct R f)
    (hB : ∀ i : ι, IsSemiprime R (B i)) : IsSemiprime R A := by
  rw [isSemiprime_iff_forall_isAbelian]
  intro I hI
  rw [NonAssocIdeal.eq_bot_iff]
  intro a ha
  apply hf.injective
  rw [map_zero]
  ext i
  have hmap : (I.map (coordHom f i)).IsAbelian := hI.map_of_surjective (hf.surjective_eval i)
  have hbot : I.map (coordHom f i) = ⊥ :=
    (isSemiprime_iff_forall_isAbelian.mp (hB i)) _ hmap
  have hmem : f a i ∈ I.map (coordHom f i) :=
    (NonAssocIdeal.mem_map_iff_of_surjective _ (hf.surjective_eval i)).mpr ⟨a, ha, rfl⟩
  rw [hbot, NonAssocIdeal.mem_bot] at hmem
  exact hmem

end

end

end SubdirectProduct

section Witnesses

open scoped Polynomial

private noncomputable abbrev wittNovikovRat :=
  GelfandDorfman (Polynomial.derivative' (R := ℚ)) (0 : ℚ[X])

/-- Over `ℚ`, `(⊥ : NonAssocIdeal ℚ ℚ)` is completely prime (and hence `ℚ` is a prime
`ℚ`-algebra). -/
theorem isCompletelyPrime_bot_rat : (⊥ : NonAssocIdeal ℚ ℚ).IsCompletelyPrime :=
  NonAssocIdeal.isCompletelyPrime_bot

/-- `ℚ` is a prime non-associative `ℚ`-algebra. -/
theorem isPrime_rat : IsPrime ℚ ℚ :=
  isPrime_of_noZeroDivisors

/-- The left Novikov algebra `GelfandDorfman Polynomial.derivative' 0` over `ℚ[X]` is a prime
(and non-associative, non-commutative) `ℚ`-algebra. -/
theorem isPrime_wittNovikov_rat :
    IsPrime ℚ (GelfandDorfman (Polynomial.derivative' (R := ℚ)) (0 : ℚ[X])) := by
  change IsPrime ℚ wittNovikovRat
  rw [isPrime_iff]
  refine ⟨inferInstance, fun I J hIJ ↦ ?_⟩
  by_contra hboth
  rw [not_or] at hboth
  obtain ⟨hI, hJ⟩ := hboth
  obtain ⟨a, haI, ha0⟩ : ∃ a ∈ I, a ≠ 0 := by
    by_contra! hcon
    exact hI ((NonAssocIdeal.eq_bot_iff I).mpr hcon)
  obtain ⟨b, hbJ, hb0⟩ : ∃ b ∈ J, b ≠ 0 := by
    by_contra! hcon
    exact hJ ((NonAssocIdeal.eq_bot_iff J).mpr hcon)
  let p : ℚ[X] := GelfandDorfman.toGelfandDorfman a
  let q : ℚ[X] := GelfandDorfman.toGelfandDorfman b
  have hp0 : p ≠ 0 :=
    fun hp ↦ ha0 (GelfandDorfman.toGelfandDorfman.injective (by simpa [p] using hp))
  have hq0 : q ≠ 0 :=
    fun hq ↦ hb0 (GelfandDorfman.toGelfandDorfman.injective (by simpa [q] using hq))
  obtain ⟨b', hb'J, hdq'⟩ : ∃ b' ∈ J, Polynomial.derivative' (R := ℚ)
      (GelfandDorfman.toGelfandDorfman b') ≠ 0 := by
    by_cases hdq : Polynomial.derivative' (R := ℚ) q = 0
    · refine ⟨b * GelfandDorfman.ofGelfandDorfman (Polynomial.X ^ 2), J.mul_mem_right _ hbJ, ?_⟩
      have hmul : GelfandDorfman.toGelfandDorfman
          (b * GelfandDorfman.ofGelfandDorfman (D := Polynomial.derivative' (R := ℚ)) (c := 0)
            (Polynomial.X ^ 2)) = q * (2 * Polynomial.X) := by
        rw [GelfandDorfman.toGelfandDorfman_mul, GelfandDorfman.toGelfandDorfman_ofGelfandDorfman]
        simp [q, pow_two, two_mul]
      rw [hmul, (Polynomial.derivative' (R := ℚ)).leibniz, hdq]
      simp [hq0]
    · exact ⟨b, hbJ, hdq⟩
  have hmul_zero : a * b' = 0 := by
    rw [← NonAssocIdeal.mem_bot (R := ℚ), ← hIJ]
    exact NonAssocIdeal.mul_mem_mul haI hb'J
  have hprod : p * Polynomial.derivative' (R := ℚ) (GelfandDorfman.toGelfandDorfman b') = 0 := by
    have hto := congrArg (GelfandDorfman.toGelfandDorfman
      (D := Polynomial.derivative' (R := ℚ)) (c := (0 : ℚ[X]))) hmul_zero
    simpa [GelfandDorfman.toGelfandDorfman_mul, p] using hto
  rcases mul_eq_zero.mp hprod with hp_zero | hd_zero
  · exact hp0 hp_zero
  · exact hdq' hd_zero

/-- The zero ideal of the prime left Novikov algebra `GelfandDorfman Polynomial.derivative' 0`
over `ℚ[X]` is not completely prime, since `(ofGelfandDorfman 1) ^ 2 = 0`. -/
theorem not_isCompletelyPrime_bot_wittNovikov :
    ¬ (⊥ : NonAssocIdeal ℚ
        (GelfandDorfman (Polynomial.derivative' (R := ℚ)) (0 : ℚ[X]))).IsCompletelyPrime := by
  change ¬ (⊥ : NonAssocIdeal ℚ wittNovikovRat).IsCompletelyPrime
  intro h
  have h1 : GelfandDorfman.ofGelfandDorfman (D := Polynomial.derivative' (R := ℚ)) (c := (0 : ℚ[X]))
      (1 : ℚ[X]) *
      GelfandDorfman.ofGelfandDorfman (1 : ℚ[X]) ∈ (⊥ : NonAssocIdeal ℚ wittNovikovRat) := by
    rw [NonAssocIdeal.mem_bot, GelfandDorfman.ofGelfandDorfman_mul]
    simp
  have hne : (GelfandDorfman.ofGelfandDorfman (D := Polynomial.derivative' (R := ℚ)) (c := 0)
      (1 : ℚ[X])) ≠ 0 := by
    intro h0
    have := congrArg GelfandDorfman.toGelfandDorfman h0
    simp at this
  rcases h.mem_or_mem h1 with hmem | hmem <;>
    exact hne (NonAssocIdeal.mem_bot.mp hmem)

private def prodDiagHom (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A] :
    A × A →ₙₐ[R] Fin 2 → A where
  toFun x i := match i with | ⟨0, _⟩ => x.1 | ⟨1, _⟩ => x.2
  map_zero' := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_mul' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl

/-- The direct square of `GelfandDorfman Polynomial.derivative' 0` over `ℚ[X]` is a semiprime
non-associative `ℚ`-algebra (as a subdirect product of prime algebras). -/
theorem isSemiprime_prod_wittNovikov_rat :
    IsSemiprime ℚ
      (GelfandDorfman (Polynomial.derivative' (R := ℚ)) (0 : ℚ[X]) ×
        GelfandDorfman (Polynomial.derivative' (R := ℚ)) (0 : ℚ[X])) := by
  change IsSemiprime ℚ (wittNovikovRat × wittNovikovRat)
  have hsub : IsSubdirectProduct ℚ (prodDiagHom ℚ wittNovikovRat) := by
    refine ⟨fun x y hxy ↦ Prod.ext ?_ ?_, fun i ↦ ?_⟩
    · simpa [prodDiagHom] using congrFun hxy 0
    · simpa [prodDiagHom] using congrFun hxy 1
    · fin_cases i
      · exact fun a ↦ ⟨(a, 0), rfl⟩
      · exact fun b ↦ ⟨(0, b), rfl⟩
  exact hsub.isSemiprime fun _ ↦ isPrime_wittNovikov_rat.isSemiprime

/-- The direct square of `GelfandDorfman Polynomial.derivative' 0` over `ℚ[X]` is semiprime yet
not prime. -/
theorem not_isPrime_prod_wittNovikov_rat :
    ¬ IsPrime ℚ
      (GelfandDorfman (Polynomial.derivative' (R := ℚ)) (0 : ℚ[X]) ×
        GelfandDorfman (Polynomial.derivative' (R := ℚ)) (0 : ℚ[X])) := by
  change ¬ IsPrime ℚ (wittNovikovRat × wittNovikovRat)
  rw [isPrime_iff]
  rintro ⟨_, hprime⟩
  let fstHom : wittNovikovRat × wittNovikovRat →ₙₐ[ℚ] wittNovikovRat :=
    { toFun := Prod.fst, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let sndHom : wittNovikovRat × wittNovikovRat →ₙₐ[ℚ] wittNovikovRat :=
    { toFun := Prod.snd, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hprod : NonAssocIdeal.ker fstHom * NonAssocIdeal.ker sndHom = ⊥ := by
    rw [← le_bot_iff, NonAssocIdeal.mul_le]
    intro x hx y hy
    rw [NonAssocIdeal.mem_ker] at hx hy
    rw [NonAssocIdeal.mem_bot]
    refine Prod.ext ?_ ?_
    · have hx1 : x.1 = 0 := hx; exact show x.1 * y.1 = 0 from by rw [hx1, zero_mul]
    · have hy2 : y.2 = 0 := hy; exact show x.2 * y.2 = 0 from by rw [hy2, mul_zero]
  rcases hprime (NonAssocIdeal.ker fstHom) (NonAssocIdeal.ker sndHom) hprod with h1 | h2
  · have hmem : ((0 : wittNovikovRat), GelfandDorfman.ofGelfandDorfman (1 : ℚ[X])) ∈
        NonAssocIdeal.ker fstHom := rfl
    rw [h1, NonAssocIdeal.mem_bot, Prod.ext_iff] at hmem
    have := congrArg GelfandDorfman.toGelfandDorfman hmem.2
    simp at this
  · have hmem : (GelfandDorfman.ofGelfandDorfman (1 : ℚ[X]), (0 : wittNovikovRat)) ∈
        NonAssocIdeal.ker sndHom := rfl
    rw [h2, NonAssocIdeal.mem_bot, Prod.ext_iff] at hmem
    have := congrArg GelfandDorfman.toGelfandDorfman hmem.1
    simp at this

/-- A non-associative, non-abelian left Novikov `ℚ`-algebra
(`GelfandDorfman Polynomial.derivative' 0 × GelfandDorfman 0 0`) that fails to be semiprime because
it contains a nonzero abelian ideal. -/
theorem not_isSemiprime_prod_wittNovikov_zeroDeriv :
    ¬ IsSemiprime ℚ
      (GelfandDorfman (Polynomial.derivative' (R := ℚ)) (0 : ℚ[X]) ×
        GelfandDorfman (0 : Derivation ℚ ℚ ℚ) 0) := by
  change ¬ IsSemiprime ℚ (wittNovikovRat × GelfandDorfman (0 : Derivation ℚ ℚ ℚ) 0)
  rw [isSemiprime_iff_forall_isAbelian]
  push Not
  let fstHom : wittNovikovRat × GelfandDorfman (0 : Derivation ℚ ℚ ℚ) 0 →ₙₐ[ℚ] wittNovikovRat :=
    { toFun := Prod.fst, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine ⟨NonAssocIdeal.ker fstHom, ?_, ?_⟩
  · rw [NonAssocIdeal.isAbelian_iff_mul_eq_zero]
    intro x hx y hy
    rw [NonAssocIdeal.mem_ker] at hx hy
    refine Prod.ext ?_ ?_
    · have hx1 : x.1 = 0 := hx; exact show x.1 * y.1 = 0 from by rw [hx1, zero_mul]
    · apply GelfandDorfman.ext; simp [GelfandDorfman.mul_val]
  · intro hbot
    have hmem : ((0 : wittNovikovRat), GelfandDorfman.ofGelfandDorfman (1 : ℚ)) ∈
        NonAssocIdeal.ker fstHom := rfl
    rw [hbot, NonAssocIdeal.mem_bot, Prod.ext_iff] at hmem
    have := congrArg GelfandDorfman.toGelfandDorfman hmem.2
    simp at this

end Witnesses

end NonAssocAlg

end PaperLib
