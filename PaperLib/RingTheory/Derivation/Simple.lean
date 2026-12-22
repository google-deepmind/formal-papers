module

public import PaperLib.RingTheory.Derivation.Prime
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.RingTheory.Derivation.Wronskian.Basic

import PaperLib.RingTheory.Derivation.Wronskian
import Mathlib.Algebra.Field.ZMod
import TauCeti.RingTheory.Derivation.Idempotent
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Simple Differential Rings, Constant Subfields, and Fraction Constants

Building on `PaperLib.RingTheory.Derivation.Prime` and
`PaperLib.RingTheory.Derivation.Wronskian`, this module develops simple differential rings,
maximal differential ideals, constant subrings and subfields, polynomial derivative simplicity
versus positive-characteristic obstructions, fraction-field constant rigidity, and the Wronskian
linear-independence criterion for simple differential domains:

1. **Simple differential rings, maximal differential ideals, and constant rings**
   (`Derivation.IsSimpleDifferentialRing`, `Ideal.IsMaximalDifferential`,
   `Derivation.constantSubsemiring`, `Derivation.constantSubring`, `Derivation.constantSubfield`):
   simplicity and maximality over commutative semirings, invariance across intertwining ring and
   algebra equivalences, equivalence with `Ideal.IsMaximalDisjointDifferential` at
   `(⊥ : Submonoid A)`, and the constant subsemiring, subring, and subfield `ker D` with
   unit-inversion closure.
2. **Zorn existence, quotient simplicity, constant field, connected spectrum, and `ℚ`-algebra
   domain theorem** (`Ideal.exists_le_isMaximalDifferential`,
   `Ideal.Quotient.isSimpleDifferentialRing_quotient_iff`,
   `Derivation.IsSimpleDifferentialRing.isField_constantSubring`,
   `Derivation.IsSimpleDifferentialRing.connectedSpace_primeSpectrum`,
   `Derivation.IsSimpleDifferentialRing.isDomain`): every proper differential ideal extends to a
   maximal differential ideal; `(A ⧸ I, D.quotient I hI)` is simple if and only if `I` is a maximal
   differential ideal; in any simple differential ring `A`, `D.constantSubring` is a field, all
   idempotents of `A` are trivial, and `PrimeSpectrum A` is connected; and over a `ℚ`-algebra,
   maximal differential ideals are differential primes and simple differential rings are
   characteristic-zero integral domains.
3. **Polynomial derivative simplicity versus characteristic-`p` obstruction**
   (`Polynomial.isSimpleDifferentialRing_derivative'`,
   `Polynomial.isSimpleDifferentialRing_derivative'_and_not_isField`,
   `Polynomial.isDifferential_span_X_pow_char`,
   `Polynomial.not_isSimpleDifferentialRing_derivative'_of_charP`): over a characteristic-zero
   field `K`, `(K[X], d/dX)` is a simple differential domain despite `K[X]` not being a field,
   whereas over a field `F` of prime characteristic `p`, `(X ^ p)` is a proper nonzero differential
   ideal obstructing simplicity.
4. **Fraction-field constants and Wronskian criterion**
   (`Derivation.wronskian_ne_zero_iff_linearIndependent_constantSubfield`,
   `Derivation.IsSimpleDifferentialRing.exists_mem_constantSubring_of_mem_constantSubfield`,
   `Derivation.IsSimpleDifferentialRing.constantSubringEquivConstantSubfield`,
   `Derivation.IsSimpleDifferentialRing.wronskian_ne_zero_iff`): over an integral domain `A` with
   fraction field `K`, `D.wronskian f ≠ 0` is equivalent to linear independence of
   `algebraMap A K ∘ f` over `(D.localization (nonZeroDivisors A) K).constantSubfield`; when
   `(A, D)` is simple, the transporter ideal identifies `D.constantSubring` isomorphically with
   `(D.localization (nonZeroDivisors A) K).constantSubfield`, yielding
   `D.wronskian f ≠ 0 ↔ LinearIndependent R f` when `R` acts faithfully and exhausts constants.
5. **Domain-authentic `[Nontrivial]` witnesses**: positive and negative witnesses on `ℚ[X]`,
   `(ZMod 2)[X]`, and `(ℤ, 0)` for `Derivation.IsSimpleDifferentialRing` and
   `Ideal.IsMaximalDifferential`.

## Main declarations

- `Derivation.IsSimpleDifferentialRing`, `RingEquiv.isSimpleDifferentialRing_iff`,
  `AlgEquiv.isSimpleDifferentialRing_iff`: simple differential rings and equivalence invariance.
- `Ideal.IsMaximalDifferential`,
  `Ideal.isMaximalDifferential_iff_isMaximalDisjointDifferential_bot`,
  `Ideal.IsMaximalDifferential.isPrimeDifferential`, `Ideal.isMaximalDifferential_bot_iff`,
  `RingEquiv.isMaximalDifferential_comap_iff`, `AlgEquiv.isMaximalDifferential_comap_iff`: maximal
  differential ideals and equivalence transport.
- `Derivation.constantSubsemiring`, `Derivation.constantSubring`, `Derivation.constantSubfield`,
  `Derivation.inv_mem_constantSubring_of_isUnit`, `Units.inv_mem_constantSubring`: constant
  subsemiring, subring, and subfield of a derivation.
- `Ideal.exists_le_isMaximalDifferential`, `Ideal.exists_isMaximalDifferential`,
  `Ideal.Quotient.isSimpleDifferentialRing_quotient_iff`: Zorn existence of maximal differential
  ideals and quotient simplicity criterion.
- `Derivation.IsSimpleDifferentialRing.isUnit_of_apply_eq_zero`,
  `Derivation.IsSimpleDifferentialRing.isField_constantSubring`,
  `Derivation.IsSimpleDifferentialRing.eq_zero_or_eq_one_of_isIdempotentElem`,
  `Derivation.IsSimpleDifferentialRing.connectedSpace_primeSpectrum`,
  `Ideal.IsMaximalDifferential.isPrime`, `Ideal.IsMaximalDifferential.isDifferentialPrime`,
  `Derivation.IsSimpleDifferentialRing.isDomain`,
  `Derivation.IsSimpleDifferentialRing.charZero`: constant field, idempotent rigidity, spectral
  connectedness, and `ℚ`-algebra domain theorems.
- `Polynomial.isSimpleDifferentialRing_derivative'`,
  `Polynomial.isSimpleDifferentialRing_derivative'_and_not_isField`,
  `Polynomial.isDifferential_span_X_pow_char`,
  `Polynomial.not_isSimpleDifferentialRing_derivative'_of_charP`: formal polynomial derivative
  simplicity in characteristic zero and `(X ^ p)` obstruction in prime characteristic `p`.
- `Derivation.wronskian_ne_zero_iff_linearIndependent_constantSubfield`,
  `Derivation.IsSimpleDifferentialRing.exists_mem_constantSubring_of_mem_constantSubfield`,
  `Derivation.IsSimpleDifferentialRing.constantSubringEquivConstantSubfield`,
  `Derivation.IsSimpleDifferentialRing.wronskian_ne_zero_iff`: fraction-field Wronskian bridge,
  fraction-constant descent, constant ring isomorphism, and simple-domain Wronskian criterion.
-/

@[expose] public section

open scoped Polynomial

/-! ### Simple differential rings, maximal differential ideals, and constant rings -/

namespace Derivation

section SimpleSemiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- A differential algebra $(A, D)$ over a commutative semiring $R$ is a simple differential ring
if $A$ is nontrivial ($0 \ne 1$) and every $D$-differential ideal of $A$ equals $\bot$ or $\top$. -/
def IsSimpleDifferentialRing (D : Derivation R A A) : Prop :=
  Nontrivial A ∧ ∀ ⦃I : Ideal A⦄, I.IsDifferential D → I = ⊥ ∨ I = ⊤

/-- Definitional unfolding of `Derivation.IsSimpleDifferentialRing`. -/
theorem isSimpleDifferentialRing_def (D : Derivation R A A) :
    D.IsSimpleDifferentialRing =
      (Nontrivial A ∧ ∀ ⦃I : Ideal A⦄, I.IsDifferential D → I = ⊥ ∨ I = ⊤) := rfl

@[simp low, grind =]
theorem isSimpleDifferentialRing_iff {D : Derivation R A A} :
    D.IsSimpleDifferentialRing ↔
      Nontrivial A ∧ ∀ ⦃I : Ideal A⦄, I.IsDifferential D → I = ⊥ ∨ I = ⊤ := Iff.rfl

/-- Every simple differential ring is nontrivial ($0 \ne 1$). -/
theorem IsSimpleDifferentialRing.nontrivial {D : Derivation R A A}
    (hD : D.IsSimpleDifferentialRing) : Nontrivial A := hD.1

/-- Every differential ideal in a simple differential ring equals $\bot$ or $\top$. -/
theorem IsSimpleDifferentialRing.eq_bot_or_eq_top {D : Derivation R A A}
    (hD : D.IsSimpleDifferentialRing) {I : Ideal A} (hI : I.IsDifferential D) :
    I = ⊥ ∨ I = ⊤ := hD.2 hI

/-- Every proper differential ideal in a simple differential ring is the zero ideal $\bot$. -/
theorem IsSimpleDifferentialRing.eq_bot_of_ne_top {D : Derivation R A A}
    (hD : D.IsSimpleDifferentialRing) {I : Ideal A} (hI : I.IsDifferential D) (hne : I ≠ ⊤) :
    I = ⊥ := (hD.eq_bot_or_eq_top hI).resolve_right hne

/-- Every nonzero differential ideal in a simple differential ring is the unit ideal $\top$. -/
theorem IsSimpleDifferentialRing.eq_top_of_ne_bot {D : Derivation R A A}
    (hD : D.IsSimpleDifferentialRing) {I : Ideal A} (hI : I.IsDifferential D) (hne : I ≠ ⊥) :
    I = ⊤ := (hD.eq_bot_or_eq_top hI).resolve_left hne

end SimpleSemiring

end Derivation

namespace RingEquiv

/-- Simplicity of a differential semiring is preserved across any ring isomorphism intertwining the
derivations. -/
theorem isSimpleDifferentialRing_iff {R S A B : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring A] [CommSemiring B] [Algebra R A] [Algebra S B] (e : A ≃+* B)
    {D : Derivation R A A} {E : Derivation S B B} (he : ∀ a : A, e (D a) = E (e a)) :
    D.IsSimpleDifferentialRing ↔ E.IsSimpleDifferentialRing := by
  have he_symm : ∀ b : B, e.symm (E b) = D (e.symm b) := fun b ↦
    e.injective (by rw [e.apply_symm_apply, he (e.symm b), e.apply_symm_apply])
  rw [Derivation.isSimpleDifferentialRing_iff, Derivation.isSimpleDifferentialRing_iff]
  refine ⟨fun ⟨hnt, hsim⟩ ↦ ⟨e.toEquiv.nontrivial_congr.mp hnt, fun J hJ ↦ ?_⟩,
    fun ⟨hnt, hsim⟩ ↦ ⟨e.toEquiv.nontrivial_congr.mpr hnt, fun I hI ↦ ?_⟩⟩
  · refine (hsim (hJ.comap he)).imp (fun hbot ↦ ?_) fun htop ↦ ?_
    · rw [← Ideal.map_comap_of_surjective (e : A →+* B) e.surjective J, hbot, Ideal.map_bot]
    · rw [← Ideal.map_comap_of_surjective (e : A →+* B) e.surjective J, htop, Ideal.map_top]
  · refine (hsim (hI.comap he_symm)).imp (fun hbot ↦ ?_) fun htop ↦ ?_
    · rw [← Ideal.map_comap_of_surjective (e.symm : B →+* A) e.symm.surjective I, hbot,
        Ideal.map_bot]
    · rw [← Ideal.map_comap_of_surjective (e.symm : B →+* A) e.symm.surjective I, htop,
        Ideal.map_top]

end RingEquiv

namespace AlgEquiv

/-- Simplicity of a differential algebra is preserved across any $R$-algebra isomorphism
intertwining the derivations. -/
theorem isSimpleDifferentialRing_iff {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B)
    {D : Derivation R A A} {E : Derivation R B B} (he : ∀ a : A, e (D a) = E (e a)) :
    D.IsSimpleDifferentialRing ↔ E.IsSimpleDifferentialRing :=
  e.toRingEquiv.isSimpleDifferentialRing_iff he

end AlgEquiv

namespace Ideal

section MaximalSemiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- An ideal $\mathfrak{m} \subseteq A$ of a commutative $R$-algebra $A$ is a maximal differential
ideal with respect to $D : A \to A$ if $\mathfrak{m} \ne \top$, $\mathfrak{m}$ is $D$-differential,
and every $D$-differential ideal strictly containing $\mathfrak{m}$ equals $\top$. -/
def IsMaximalDifferential (m : Ideal A) (D : Derivation R A A) : Prop :=
  m ≠ ⊤ ∧ m.IsDifferential D ∧ ∀ ⦃J : Ideal A⦄, J.IsDifferential D → m < J → J = ⊤

/-- Definitional unfolding of `Ideal.IsMaximalDifferential`. -/
theorem isMaximalDifferential_def (m : Ideal A) (D : Derivation R A A) :
    m.IsMaximalDifferential D =
      (m ≠ ⊤ ∧ m.IsDifferential D ∧ ∀ ⦃J : Ideal A⦄, J.IsDifferential D → m < J → J = ⊤) := rfl

/-- Characterization of `Ideal.IsMaximalDifferential`: an ideal is maximal differential iff it is
proper, $D$-differential, and every strictly larger $D$-differential ideal equals $\top$. -/
theorem isMaximalDifferential_iff {m : Ideal A} {D : Derivation R A A} :
    m.IsMaximalDifferential D ↔
      m ≠ ⊤ ∧ m.IsDifferential D ∧ ∀ ⦃J : Ideal A⦄, J.IsDifferential D → m < J → J = ⊤ := Iff.rfl

/-- Every maximal differential ideal is proper ($\mathfrak{m} \ne \top$). -/
theorem IsMaximalDifferential.ne_top {m : Ideal A} {D : Derivation R A A}
    (hm : m.IsMaximalDifferential D) : m ≠ ⊤ := hm.1

/-- Every maximal differential ideal is a $D$-differential ideal. -/
theorem IsMaximalDifferential.isDifferential {m : Ideal A} {D : Derivation R A A}
    (hm : m.IsMaximalDifferential D) : m.IsDifferential D := hm.2.1

/-- Any $D$-differential ideal strictly containing a maximal differential ideal equals $\top$. -/
theorem IsMaximalDifferential.eq_top_of_lt {m J : Ideal A} {D : Derivation R A A}
    (hm : m.IsMaximalDifferential D) (hJ : J.IsDifferential D) (hlt : m < J) : J = ⊤ :=
  hm.2.2 hJ hlt

/-- Any $D$-differential ideal containing a maximal differential ideal $\mathfrak{m}$ equals
either $\mathfrak{m}$ or $\top$. -/
theorem IsMaximalDifferential.eq_or_eq_top_of_le {m J : Ideal A} {D : Derivation R A A}
    (hm : m.IsMaximalDifferential D) (hJ : J.IsDifferential D) (hle : m ≤ J) :
    J = m ∨ J = ⊤ :=
  (eq_or_lt_of_le hle).imp Eq.symm (hm.eq_top_of_lt hJ)

private lemma disjoint_bot_submonoid_iff_ne_top {I : Ideal A} :
    Disjoint (I : Set A) ((⊥ : Submonoid A) : Set A) ↔ I ≠ ⊤ := by
  rw [Submonoid.coe_bot, Set.disjoint_singleton_right, SetLike.mem_coe, Ne, Ideal.eq_top_iff_one]

/-- An ideal $\mathfrak{m}$ is a maximal differential ideal if and only if $\mathfrak{m}$ is
maximal among $D$-differential ideals disjoint from the trivial submonoid $\{1\}$
(`⊥ : Submonoid A`). -/
theorem isMaximalDifferential_iff_isMaximalDisjointDifferential_bot
    {m : Ideal A} {D : Derivation R A A} :
    m.IsMaximalDifferential D ↔ m.IsMaximalDisjointDifferential D (⊥ : Submonoid A) := by
  rw [isMaximalDifferential_iff, isMaximalDisjointDifferential_iff,
    disjoint_bot_submonoid_iff_ne_top]
  refine ⟨fun ⟨hne, hdiff, hmax⟩ ↦ ⟨hdiff, hne, fun J hJ hJdisj hle ↦ ?_⟩,
    fun ⟨hdiff, hne, hmax⟩ ↦ ⟨hne, hdiff, fun J hJ hlt ↦ ?_⟩⟩
  · refine (eq_or_lt_of_le hle).elim Eq.symm fun hlt ↦
      absurd (hmax hJ hlt) (disjoint_bot_submonoid_iff_ne_top.mp hJdisj)
  · by_contra hJne
    exact hlt.ne' (hmax hJ (disjoint_bot_submonoid_iff_ne_top.mpr hJne) hlt.le)

/-- Every maximal differential ideal is a prime differential ideal. -/
theorem IsMaximalDifferential.isPrimeDifferential {m : Ideal A} {D : Derivation R A A}
    (hm : m.IsMaximalDifferential D) : m.IsPrimeDifferential D :=
  (isMaximalDifferential_iff_isMaximalDisjointDifferential_bot.mp hm).isPrimeDifferential

/-- The zero ideal $\bot$ is a maximal $D$-differential ideal if and only if $(A, D)$ is a simple
differential ring. -/
@[simp]
theorem isMaximalDifferential_bot_iff {D : Derivation R A A} :
    (⊥ : Ideal A).IsMaximalDifferential D ↔ D.IsSimpleDifferentialRing := by
  rw [isMaximalDifferential_iff, Derivation.isSimpleDifferentialRing_iff]
  refine ⟨fun ⟨hne, _, hmax⟩ ↦ ⟨?_, fun J hJ ↦ (eq_bot_or_bot_lt J).imp id (hmax hJ)⟩,
    fun ⟨_, hsim⟩ ↦ ⟨bot_ne_top, isDifferential_bot D, fun J hJ hlt ↦
      (hsim hJ).resolve_left hlt.ne'⟩⟩
  exact nontrivial_of_ne 0 1 fun h01 ↦
    hne ((Ideal.eq_top_iff_one (⊥ : Ideal A)).mpr (h01 ▸ Submodule.zero_mem ⊥))

end MaximalSemiring

end Ideal

namespace RingEquiv

/-- Maximality of a differential ideal is preserved under contraction along any ring isomorphism
intertwining the derivations. -/
theorem isMaximalDifferential_comap_iff {R S A B : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring A] [CommSemiring B] [Algebra R A] [Algebra S B] (e : A ≃+* B)
    {D : Derivation R A A} {E : Derivation S B B} (he : ∀ a : A, e (D a) = E (e a))
    {J : Ideal B} :
    (J.comap (e : A →+* B)).IsMaximalDifferential D ↔ J.IsMaximalDifferential E := by
  have he_symm : ∀ b : B, e.symm (E b) = D (e.symm b) := fun b ↦
    e.injective (by rw [e.apply_symm_apply, he (e.symm b), e.apply_symm_apply])
  have hmap_comap (K : Ideal B) : (K.comap (e : A →+* B)).map (e : A →+* B) = K :=
    Ideal.map_comap_of_surjective (e : A →+* B) e.surjective K
  have hcomap_symm (I : Ideal A) : (I.comap (e.symm : B →+* A)).comap (e : A →+* B) = I := by
    ext x; simp only [Ideal.mem_comap, RingHom.coe_coe, e.symm_apply_apply]
  rw [Ideal.isMaximalDifferential_iff, Ideal.isMaximalDifferential_iff]
  refine ⟨fun ⟨hne, hdiff, hmax⟩ ↦ ⟨fun htop ↦ hne (htop ▸ Ideal.comap_top), ?_, fun K hK hJK ↦ ?_⟩,
    fun ⟨hne, hdiff, hmax⟩ ↦ ⟨fun htop ↦ hne ?_, hdiff.comap he, fun I hI hlt ↦ ?_⟩⟩
  · have h1 := hdiff.comap he_symm
    have h2 : (J.comap (e : A →+* B)).comap (e.symm : B →+* A) = J := by
      ext y; simp only [Ideal.mem_comap, RingHom.coe_coe, e.apply_symm_apply]
    rwa [h2] at h1
  · have hlt : J.comap (e : A →+* B) < K.comap (e : A →+* B) :=
      lt_of_le_of_ne (Ideal.comap_mono hJK.le) fun heq ↦
        hJK.ne (by rw [← hmap_comap J, ← hmap_comap K, heq])
    rw [← hmap_comap K, hmax (hK.comap he) hlt, Ideal.map_top]
  · rw [← hmap_comap J, htop, Ideal.map_top]
  · set K : Ideal B := I.comap (e.symm : B →+* A)
    have hJK : J < K := lt_of_le_of_ne
      (fun y hy ↦ hlt.le (by simpa only [Ideal.mem_comap, RingHom.coe_coe, e.apply_symm_apply]
        using hy))
      (fun heq ↦ hlt.ne (by rw [← hcomap_symm I]; exact congrArg (Ideal.comap (e : A →+* B)) heq))
    rw [← hcomap_symm I, hmax (hI.comap he_symm) hJK, Ideal.comap_top]

end RingEquiv

namespace AlgEquiv

/-- Maximality of a differential ideal is preserved under contraction along any $R$-algebra
isomorphism intertwining the derivations. -/
theorem isMaximalDifferential_comap_iff {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B)
    {D : Derivation R A A} {E : Derivation R B B} (he : ∀ a : A, e (D a) = E (e a))
    {J : Ideal B} :
    (J.comap (e : A →+* B)).IsMaximalDifferential D ↔ J.IsMaximalDifferential E :=
  e.toRingEquiv.isMaximalDifferential_comap_iff he

end AlgEquiv

namespace Derivation

section ConstantSubsemiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The constant subsemiring $A^D = \{a \in A \mid D(a) = 0\}$ of an $R$-derivation $D : A \to A$
over a commutative semiring. -/
def constantSubsemiring (D : Derivation R A A) : Subsemiring A where
  carrier := {a : A | D a = 0}
  zero_mem' := map_zero D
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by change D (a + b) = 0; rw [map_add, ha, hb, add_zero]
  mul_mem' {a b} ha hb := by
    change D (a * b) = 0; rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]

/-- Definitional unfolding of `Derivation.constantSubsemiring`. -/
theorem constantSubsemiring_def (D : Derivation R A A) :
    (D.constantSubsemiring : Set A) = {a : A | D a = 0} := rfl

@[simp, grind =]
theorem mem_constantSubsemiring_iff {D : Derivation R A A} {a : A} :
    a ∈ D.constantSubsemiring ↔ D a = 0 := Iff.rfl

/-- Scalar images of `R` lie in `D.constantSubsemiring`. -/
theorem algebraMap_mem_constantSubsemiring (D : Derivation R A A) (r : R) :
    algebraMap R A r ∈ D.constantSubsemiring := D.map_algebraMap r

end ConstantSubsemiring

section ConstantSubring

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

/-- The constant subring $A^D = \{a \in A \mid D(a) = 0\}$ of an $R$-derivation $D : A \to A$ on a
commutative ring $A$. -/
def constantSubring (D : Derivation R A A) : Subring A where
  __ := D.constantSubsemiring
  neg_mem' {a} ha := by change D (-a) = 0; rw [map_neg, ha, neg_zero]

/-- Definitional unfolding of `Derivation.constantSubring`. -/
theorem constantSubring_def (D : Derivation R A A) :
    (D.constantSubring : Set A) = {a : A | D a = 0} := rfl

@[simp, grind =]
theorem mem_constantSubring_iff {D : Derivation R A A} {a : A} :
    a ∈ D.constantSubring ↔ D a = 0 := Iff.rfl

/-- Scalar images of `R` lie in `D.constantSubring`. -/
theorem algebraMap_mem_constantSubring (D : Derivation R A A) (r : R) :
    algebraMap R A r ∈ D.constantSubring := D.map_algebraMap r

/-- If $c \cdot u = 1$ in $A$ and $c \in A^D$, then its multiplicative inverse $u$ also belongs to
$A^D$. -/
theorem inv_mem_constantSubring_of_mul_eq_one {D : Derivation R A A} {c u : A}
    (hcu : c * u = 1) (hc : c ∈ D.constantSubring) : u ∈ D.constantSubring := by
  rw [mem_constantSubring_iff] at hc ⊢
  have h1 := congrArg D hcu
  rw [D.leibniz, D.map_one_eq_zero, hc, smul_zero, add_zero, smul_eq_mul] at h1
  calc
    D u = 1 * D u := (one_mul (D u)).symm
    _ = (u * c) * D u := by rw [mul_comm u c, hcu]
    _ = u * (c * D u) := mul_assoc u c (D u)
    _ = 0 := by rw [h1, mul_zero]

/-- For any unit $c \in A$ belonging to `D.constantSubring`, `Ring.inverse c` belongs to
`D.constantSubring`. -/
theorem inv_mem_constantSubring_of_isUnit {D : Derivation R A A} {c : A} (hu : IsUnit c)
    (hc : c ∈ D.constantSubring) : Ring.inverse c ∈ D.constantSubring :=
  inv_mem_constantSubring_of_mul_eq_one (Ring.mul_inverse_cancel c hu) hc

end ConstantSubring

end Derivation

namespace Units

/-- For any unit $u \in A^\times$ whose underlying element lies in `D.constantSubring`, its inverse
`↑u⁻¹` also lies in `D.constantSubring`. -/
theorem inv_mem_constantSubring {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
    {D : Derivation R A A} {u : Aˣ} (hu : (u : A) ∈ D.constantSubring) :
    (↑u⁻¹ : A) ∈ D.constantSubring :=
  Derivation.inv_mem_constantSubring_of_mul_eq_one u.mul_inv hu

end Units

namespace Derivation

section ConstantSubfield

variable {R K : Type*} [CommSemiring R] [Field K] [Algebra R K]

/-- The constant subfield $K^D = \{x \in K \mid D(x) = 0\}$ of an $R$-derivation $D : K \to K$ on
a field $K$. -/
def constantSubfield (D : Derivation R K K) : Subfield K where
  __ := D.constantSubring
  inv_mem' {x} hx := by
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]; exact D.constantSubring.zero_mem
    · exact inv_mem_constantSubring_of_mul_eq_one (mul_inv_cancel₀ hx0) hx

/-- Definitional unfolding of `Derivation.constantSubfield`. -/
theorem constantSubfield_def (D : Derivation R K K) :
    (D.constantSubfield : Set K) = {x : K | D x = 0} := rfl

@[simp, grind =]
theorem mem_constantSubfield_iff {D : Derivation R K K} {x : K} :
    x ∈ D.constantSubfield ↔ D x = 0 := Iff.rfl

/-- Scalar images of `R` lie in `D.constantSubfield`. -/
theorem algebraMap_mem_constantSubfield (D : Derivation R K K) (r : R) :
    algebraMap R K r ∈ D.constantSubfield := D.map_algebraMap r

end ConstantSubfield

end Derivation

/-! ### Zorn existence of maximal differential ideals and quotient simplicity -/

namespace Ideal

section ZornSemiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Every proper $D$-differential ideal $I \subsetneq A$ is contained in a maximal $D$-differential
ideal $\mathfrak{m} \subseteq A$. -/
theorem exists_le_isMaximalDifferential {I : Ideal A} {D : Derivation R A A} (hne : I ≠ ⊤)
    (hI : I.IsDifferential D) : ∃ m : Ideal A, I ≤ m ∧ m.IsMaximalDifferential D := by
  obtain ⟨m, hIm, hm⟩ := exists_le_isMaximalDisjointDifferential (⊥ : Submonoid A) hI
    (disjoint_bot_submonoid_iff_ne_top.mpr hne)
  exact ⟨m, hIm, isMaximalDifferential_iff_isMaximalDisjointDifferential_bot.mpr hm⟩

/-- Every nontrivial differential algebra $(A, D)$ admits at least one maximal $D$-differential
ideal. -/
theorem exists_isMaximalDifferential [Nontrivial A] (D : Derivation R A A) :
    ∃ m : Ideal A, m.IsMaximalDifferential D := by
  obtain ⟨m, _, hm⟩ := exists_le_isMaximalDifferential (I := (⊥ : Ideal A)) bot_ne_top
    (isDifferential_bot D)
  exact ⟨m, hm⟩

end ZornSemiring

namespace Quotient

section CommRing

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- For any $D$-differential ideal $I \subseteq A$ of a commutative $R$-algebra $A$, the quotient
differential ring $(A / I, \overline{D}_I)$ is simple if and only if $I$ is a maximal
$D$-differential ideal of $A$. -/
@[simp]
theorem isSimpleDifferentialRing_quotient_iff {D : Derivation R A A} {I : Ideal A}
    (hI : I.IsDifferential D) :
    (D.quotient I hI).IsSimpleDifferentialRing ↔ I.IsMaximalDifferential D := by
  rw [Derivation.isSimpleDifferentialRing_iff, Ideal.isMaximalDifferential_iff]
  refine ⟨fun ⟨hnt, hsim⟩ ↦ ⟨Ideal.Quotient.nontrivial_iff.mp hnt, hI, fun J hJ hlt ↦ ?_⟩,
    fun ⟨hne, _, hmax⟩ ↦ ⟨Ideal.Quotient.nontrivial_iff.mpr hne, fun Q hQ ↦ ?_⟩⟩
  · have hcomap : (J.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = J := by
      rw [Ideal.comap_map_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hlt.le]
    have hJmap : (J.map (Ideal.Quotient.mk I)).IsDifferential (D.quotient I hI) :=
      (Ideal.Quotient.isDifferential_comap_mk_iff hI _).mp (hcomap.symm ▸ hJ)
    rcases hsim hJmap with hbot | htop
    · exact absurd (by rw [← hcomap, hbot, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]) hlt.ne'
    · rw [← hcomap, htop, Ideal.comap_top]
  · set J : Ideal A := Q.comap (Ideal.Quotient.mk I)
    have hJ : J.IsDifferential D := (Ideal.Quotient.isDifferential_comap_mk_iff hI Q).mpr hQ
    have hIJ : I ≤ J := by
      rw [← Ideal.mk_ker (I := I), RingHom.ker_eq_comap_bot]; exact Ideal.comap_mono bot_le
    have hmap : J.map (Ideal.Quotient.mk I) = Q :=
      Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective Q
    refine (eq_or_lt_of_le hIJ).imp (fun hIJ_eq ↦ ?_) fun hlt ↦ ?_
    · rw [← hmap, ← hIJ_eq, Ideal.map_quotient_self]
    · rw [← hmap, hmax hJ hlt, Ideal.map_top]

end CommRing

end Quotient

end Ideal

/-! ### Constant field, idempotent rigidity, connected spectrum, and `ℚ`-algebra domain theorem -/

namespace Derivation.IsSimpleDifferentialRing

section CommRing

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] {D : Derivation R A A}

/-- In a simple differential ring $(A, D)$, every nonzero constant $c \in A^D \setminus \{0\}$ is a
unit in $A$. -/
theorem isUnit_of_apply_eq_zero (hD : D.IsSimpleDifferentialRing) {c : A} (hc : D c = 0)
    (hc0 : c ≠ 0) : IsUnit c := by
  rw [← Ideal.span_singleton_eq_top]
  refine hD.eq_top_of_ne_bot (Ideal.isDifferential_span_singleton_of_apply_eq_zero hc) fun hbot ↦ ?_
  exact hc0 (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton c)))

/-- In a simple differential ring $(A, D)$, every nonzero constant $c \in A^D \setminus \{0\}$
admits a multiplicative inverse $u \in A$ that is also a constant of $D$. -/
theorem exists_mul_eq_one_of_apply_eq_zero (hD : D.IsSimpleDifferentialRing) {c : A}
    (hc : D c = 0) (hc0 : c ≠ 0) : ∃ u : A, c * u = 1 ∧ D u = 0 := by
  obtain ⟨u, hcu⟩ := (hD.isUnit_of_apply_eq_zero hc hc0).exists_right_inv
  exact ⟨u, hcu, mem_constantSubring_iff.mp
    (inv_mem_constantSubring_of_mul_eq_one hcu (mem_constantSubring_iff.mpr hc))⟩

/-- The constant subring `D.constantSubring` of any simple differential ring $(A, D)$ is a field. -/
theorem isField_constantSubring (hD : D.IsSimpleDifferentialRing) :
    IsField D.constantSubring where
  exists_pair_ne := by
    have := hD.nontrivial
    exact ⟨0, 1, fun h01 ↦ zero_ne_one (congrArg Subtype.val h01)⟩
  mul_comm := mul_comm
  mul_inv_cancel {a} ha := by
    obtain ⟨u, hcu, hu⟩ :=
        hD.exists_mul_eq_one_of_apply_eq_zero a.property fun h0 ↦ ha (Subtype.ext h0)
    exact ⟨⟨u, hu⟩, Subtype.ext hcu⟩

/-- In a simple differential ring $(A, D)$, every idempotent element $e \in A$ ($e^2 = e$) equals
$0$ or $1$. -/
theorem eq_zero_or_eq_one_of_isIdempotentElem (hD : D.IsSimpleDifferentialRing) {e : A}
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  by_cases he0 : e = 0
  · exact Or.inl he0
  · obtain ⟨u, heu, _⟩ :=
      hD.exists_mul_eq_one_of_apply_eq_zero (D.apply_eq_zero_of_isIdempotentElem he) he0
    exact Or.inr <| by calc
      e = e * (e * u) := by rw [heu, mul_one]
      _ = 1 := by rw [← mul_assoc, he.eq, heu]

/-- The prime spectrum $\mathrm{Spec}(A)$ of any simple differential ring $(A, D)$ is connected. -/
theorem connectedSpace_primeSpectrum (hD : D.IsSimpleDifferentialRing) :
    ConnectedSpace (PrimeSpectrum A) := by
  have := hD.nontrivial
  exact TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mpr fun _ he ↦
    hD.eq_zero_or_eq_one_of_isIdempotentElem he

end CommRing

end Derivation.IsSimpleDifferentialRing

namespace Ideal.IsMaximalDifferential

section RatAlgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra ℚ A]

/-- Over a commutative $\mathbb{Q}$-algebra $A$, every maximal $D$-differential ideal
$\mathfrak{m} \subseteq A$ is an ordinary prime ideal of $A$. -/
theorem isPrime {m : Ideal A} {D : Derivation R A A} (hm : m.IsMaximalDifferential D) :
    m.IsPrime :=
  (Ideal.isMaximalDifferential_iff_isMaximalDisjointDifferential_bot.mp hm).isPrime

/-- Over a commutative $\mathbb{Q}$-algebra $A$, every maximal $D$-differential ideal
$\mathfrak{m} \subseteq A$ is a differential prime ideal of $(A, D)$. -/
theorem isDifferentialPrime {m : Ideal A} {D : Derivation R A A}
    (hm : m.IsMaximalDifferential D) : m.IsDifferentialPrime D :=
  ⟨hm.isPrime, hm.isDifferential⟩

end RatAlgebra

end Ideal.IsMaximalDifferential

namespace Derivation.IsSimpleDifferentialRing

section RatAlgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra ℚ A] {D : Derivation R A A}

/-- Every simple differential $\mathbb{Q}$-algebra $(A, D)$ is an integral domain (without any
Noetherianity assumption). -/
theorem isDomain (hD : D.IsSimpleDifferentialRing) : IsDomain A := by
  have := hD.nontrivial
  have hbot_prime : (⊥ : Ideal A).IsPrime := (Ideal.isMaximalDifferential_bot_iff.mpr hD).isPrime
  have : NoZeroDivisors A :=
    { eq_zero_or_eq_zero_of_mul_eq_zero := fun {a b} hab ↦
        (hbot_prime.mem_or_mem (Ideal.mem_bot.mpr hab)).imp Ideal.mem_bot.mp Ideal.mem_bot.mp }
  exact NoZeroDivisors.to_isDomain A

/-- Every simple differential $\mathbb{Q}$-algebra $(A, D)$ has characteristic zero (torsion-free
over $\mathbb{Z}$). -/
theorem charZero (hD : D.IsSimpleDifferentialRing) : CharZero A := by
  have := hD.nontrivial
  refine ⟨fun m n hmn ↦ Nat.cast_injective (R := ℚ) ((RingHom.injective (algebraMap ℚ A)) ?_)⟩
  rw [_root_.map_natCast, _root_.map_natCast, hmn]

end RatAlgebra

end Derivation.IsSimpleDifferentialRing

/-! ### Polynomial derivative simplicity versus characteristic-`p` obstruction -/

namespace Polynomial

section CharZero

variable {K : Type*} [Field K] [CharZero K]

/-- Over any field $K$ of characteristic zero, the polynomial ring $K[X]$ equipped with the formal
derivative $\frac{d}{dX}$ (`Polynomial.derivative'`) is a simple differential ring. -/
theorem isSimpleDifferentialRing_derivative' :
    (Polynomial.derivative' : Derivation K K[X] K[X]).IsSimpleDifferentialRing := by
  classical
  rw [Derivation.isSimpleDifferentialRing_iff]
  refine ⟨inferInstance, fun I hI ↦ ?_⟩
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨f₀, hf₀I, hf₀0⟩ := (Submodule.ne_bot_iff I).mp hbot
    let d : ℕ := f₀.natDegree
    have hd_mem : (⇑(Polynomial.derivative' : Derivation K K[X] K[X]))^[d] f₀ ∈ I :=
      hI.iterate_mem hf₀I d
    have hd_eq : (⇑(Polynomial.derivative' : Derivation K K[X] K[X]))^[d] f₀ =
        C ((d.factorial : K) * f₀.leadingCoeff) := by
      have hfn : (⇑(Polynomial.derivative' : Derivation K K[X] K[X]) : K[X] → K[X]) =
          Polynomial.derivative := rfl
      rw [hfn]
      ext k
      rw [coeff_iterate_derivative, coeff_C]
      split_ifs with hk
      · subst hk; rw [zero_add, Nat.descFactorial_self, nsmul_eq_mul, leadingCoeff]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : f₀.natDegree < k + d), smul_zero]
    rw [hd_eq] at hd_mem
    have hfac : (d.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    exact Ideal.eq_top_of_isUnit_mem I hd_mem
      (isUnit_C.mpr (IsUnit.mk0 _ (mul_ne_zero hfac (leadingCoeff_ne_zero.mpr hf₀0))))

/-- Over a characteristic-zero field $K$, $(K[X], \frac{d}{dX})$ is a simple differential ring even
though $K[X]$ is not a field. -/
theorem isSimpleDifferentialRing_derivative'_and_not_isField :
    (Polynomial.derivative' : Derivation K K[X] K[X]).IsSimpleDifferentialRing ∧
      ¬ IsField K[X] :=
  ⟨isSimpleDifferentialRing_derivative', Polynomial.not_isField K⟩

end CharZero

section CharP

/-- Over a commutative semiring $F$ of characteristic $p$, the principal ideal
$(X^p) \subseteq F[X]$ is a differential ideal under `Polynomial.derivative'`. -/
theorem isDifferential_span_X_pow_char {F : Type*} [CommSemiring F] (p : ℕ) [CharP F p] :
    (Ideal.span {(Polynomial.X ^ p : F[X])}).IsDifferential
      (Polynomial.derivative' : Derivation F F[X] F[X]) := by
  refine Ideal.isDifferential_span_singleton_of_apply_eq_zero ?_
  rw [Polynomial.derivative'_apply, Polynomial.derivative_X_pow, CharP.cast_eq_zero (R := F) p,
    map_zero, zero_mul]

/-- Over any field $F$ of prime characteristic $p$, $(F[X], \frac{d}{dX})$ is not a simple
differential ring because $(X^p)$ is a proper nonzero differential ideal. -/
theorem not_isSimpleDifferentialRing_derivative'_of_charP {F : Type*} [Field F] (p : ℕ)
    [Fact p.Prime] [CharP F p] :
    ¬ (Polynomial.derivative' : Derivation F F[X] F[X]).IsSimpleDifferentialRing := by
  intro hS
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  rcases hS.eq_bot_or_eq_top (isDifferential_span_X_pow_char p) with hbot | htop
  · exact pow_ne_zero p Polynomial.X_ne_zero
      (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton _)))
  · obtain ⟨q, hq⟩ :=
      Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : F[X]) ∈ _)
    have hev := congrArg (Polynomial.eval 0) hq
    simp [zero_pow hp_pos.ne'] at hev

end CharP

end Polynomial

/-! ### Fraction-field constants and Wronskian criterion for simple differential domains -/

namespace Derivation

section FractionWronskianBridge

variable {R A K : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [Field K] [Algebra R K] [Algebra A K] [IsScalarTower R A K] [IsFractionRing A K]

/-- Over a commutative ring $A$ admitting a fraction field $K$ (`[IsFractionRing A K]`), the
Wronskian `D.wronskian f` of `f : Fin n → A` is nonzero in $A$ if and only if
`algebraMap A K ∘ f` is linearly independent over the constant subfield
`(D.localization (nonZeroDivisors A) K).constantSubfield` of the canonical extended derivation on
$K$. -/
theorem wronskian_ne_zero_iff_linearIndependent_constantSubfield
    (D : Derivation R A A) {n : ℕ} (f : Fin n → A) :
    D.wronskian f ≠ 0 ↔
      LinearIndependent (D.localization (nonZeroDivisors A) K).constantSubfield
        (algebraMap A K ∘ f) :=
  D.wronskian_ne_zero_iff_linearIndependent_subfield
    (D.localization (nonZeroDivisors A) K)
    (D.localization_algebraMap (nonZeroDivisors A) K)
    (D.localization (nonZeroDivisors A) K).constantSubfield
    (fun _ ↦ Iff.rfl) f

end FractionWronskianBridge

namespace IsSimpleDifferentialRing

section FractionConstants

variable {R A K : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A]
  [Field K] [Algebra R K] [Algebra A K] [IsScalarTower R A K] [IsFractionRing A K]

/-- In a simple differential integral domain $(A, D)$ with fraction field $K$, every constant
$q \in K^{D_K}$ of the canonical extended derivation `D.localization (nonZeroDivisors A) K` already
lies in the image of `D.constantSubring` under `algebraMap A K`. -/
theorem exists_mem_constantSubring_of_mem_constantSubfield {D : Derivation R A A}
    (hD : D.IsSimpleDifferentialRing) {q : K}
    (hq : q ∈ (D.localization (nonZeroDivisors A) K).constantSubfield) :
    ∃ c ∈ D.constantSubring, algebraMap A K c = q := by
  let J : Ideal A :=
    { carrier := {y : A | ∃ x : A, algebraMap A K y * q = algebraMap A K x}
      add_mem' := fun {y₁ y₂} ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦
        ⟨x₁ + x₂, by rw [map_add, add_mul, hx₁, hx₂, map_add]⟩
      zero_mem' := ⟨0, by rw [map_zero, zero_mul]⟩
      smul_mem' := fun a {y} ⟨x, hx⟩ ↦
        ⟨a * x, by rw [smul_eq_mul, map_mul, mul_assoc, hx, map_mul]⟩ }
  have hJ_diff : J.IsDifferential D := by
    rw [Ideal.isDifferential_iff]
    intro y ⟨x, hx⟩
    refine ⟨D x, ?_⟩
    have hd := congrArg (D.localization (nonZeroDivisors A) K) hx
    rw [Derivation.leibniz, D.localization_algebraMap (nonZeroDivisors A) K y,
      D.localization_algebraMap (nonZeroDivisors A) K x, mem_constantSubfield_iff.mp hq,
      smul_zero, zero_add, smul_eq_mul, mul_comm q] at hd
    exact hd
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) q
  have hb_mem : (b : A) ∈ J := ⟨a, by rw [mul_comm, hab]⟩
  have hJ_ne_bot : J ≠ ⊥ := fun hbot ↦
    nonZeroDivisors.ne_zero b.property (Ideal.mem_bot.mp (hbot ▸ hb_mem))
  obtain ⟨c, hc⟩ : (1 : A) ∈ J := (hD.eq_top_of_ne_bot hJ_diff hJ_ne_bot) ▸ Submodule.mem_top
  rw [map_one, one_mul] at hc
  refine ⟨c, mem_constantSubring_iff.mpr (IsFractionRing.injective A K ?_), hc.symm⟩
  rw [map_zero, ← D.localization_algebraMap (nonZeroDivisors A) K c, ← hc,
    mem_constantSubfield_iff.mp hq]

end FractionConstants

section ConstantEquiv

variable {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A]

/-- Canonical ring isomorphism $A^D \simeq K^{D_K}$ between the constant subring `D.constantSubring`
of a simple differential integral domain $(A, D)$ and the constant subfield
`(D.localization (nonZeroDivisors A) K).constantSubfield` of its fraction field $K$. -/
noncomputable def constantSubringEquivConstantSubfield (K : Type*) [Field K] [Algebra R K]
    [Algebra A K] [IsScalarTower R A K] [IsFractionRing A K]
    {D : Derivation R A A} (hD : D.IsSimpleDifferentialRing) :
    D.constantSubring ≃+* (D.localization (nonZeroDivisors A) K).constantSubfield :=
  RingEquiv.ofBijective
    ((algebraMap A K).restrict D.constantSubring
      (D.localization (nonZeroDivisors A) K).constantSubfield fun c hc ↦ by
        rw [mem_constantSubfield_iff, D.localization_algebraMap (nonZeroDivisors A) K c,
          mem_constantSubring_iff.mp hc, map_zero])
    ⟨fun _ _ h ↦ Subtype.ext (IsFractionRing.injective A K (congrArg Subtype.val h)),
      fun q ↦ by
        obtain ⟨c, hc, hcq⟩ := hD.exists_mem_constantSubring_of_mem_constantSubfield q.property
        exact ⟨⟨c, hc⟩, Subtype.ext hcq⟩⟩

/-- Definitional unfolding of
`Derivation.IsSimpleDifferentialRing.constantSubringEquivConstantSubfield`. -/
theorem constantSubringEquivConstantSubfield_def (K : Type*) [Field K] [Algebra R K]
    [Algebra A K] [IsScalarTower R A K] [IsFractionRing A K]
    {D : Derivation R A A} (hD : D.IsSimpleDifferentialRing) :
    hD.constantSubringEquivConstantSubfield K =
      RingEquiv.ofBijective
        ((algebraMap A K).restrict D.constantSubring
          (D.localization (nonZeroDivisors A) K).constantSubfield fun c hc ↦ by
            rw [mem_constantSubfield_iff, D.localization_algebraMap (nonZeroDivisors A) K c,
              mem_constantSubring_iff.mp hc, map_zero])
        ⟨fun _ _ h ↦ Subtype.ext (IsFractionRing.injective A K (congrArg Subtype.val h)),
          fun q ↦ by
            obtain ⟨c, hc, hcq⟩ := hD.exists_mem_constantSubring_of_mem_constantSubfield q.property
            exact ⟨⟨c, hc⟩, Subtype.ext hcq⟩⟩ := rfl

@[simp, grind =]
theorem constantSubringEquivConstantSubfield_apply (K : Type*) [Field K] [Algebra R K]
    [Algebra A K] [IsScalarTower R A K] [IsFractionRing A K]
    {D : Derivation R A A} (hD : D.IsSimpleDifferentialRing) (c : D.constantSubring) :
    ((hD.constantSubringEquivConstantSubfield K c :
      (D.localization (nonZeroDivisors A) K).constantSubfield) : K) =
      algebraMap A K (c : A) := rfl

@[simp]
theorem constantSubringEquivConstantSubfield_symm_apply_algebraMap (K : Type*) [Field K]
    [Algebra R K] [Algebra A K] [IsScalarTower R A K] [IsFractionRing A K]
    {D : Derivation R A A} (hD : D.IsSimpleDifferentialRing) (c : A)
    (hc : algebraMap A K c ∈ (D.localization (nonZeroDivisors A) K).constantSubfield) :
    ((hD.constantSubringEquivConstantSubfield K).symm ⟨algebraMap A K c, hc⟩ : A) = c := by
  have hcA : c ∈ D.constantSubring := mem_constantSubring_iff.mpr <|
    IsFractionRing.injective A K <| by
      rw [map_zero, ← D.localization_algebraMap (nonZeroDivisors A) K c,
        mem_constantSubfield_iff.mp hc]
  have heq : (⟨algebraMap A K c, hc⟩ :
      (D.localization (nonZeroDivisors A) K).constantSubfield) =
      hD.constantSubringEquivConstantSubfield K ⟨c, hcA⟩ := Subtype.ext rfl
  rw [heq, RingEquiv.symm_apply_apply]

end ConstantEquiv

section SimpleWronskian

variable {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] [FaithfulSMul R A]

/-- In a simple differential integral domain $(A, D)$ over a faithfully acting base ring $R$, if
every constant $c \in A^D$ comes from $R$, then the Wronskian `D.wronskian f` of `f : Fin n → A` is
nonzero if and only if $f$ is $R$-linearly independent in $A$. -/
theorem wronskian_ne_zero_iff {D : Derivation R A A} (hD : D.IsSimpleDifferentialRing)
    (hconst : ∀ c : A, D c = 0 → ∃ r : R, algebraMap R A r = c) {n : ℕ} (f : Fin n → A) :
    D.wronskian f ≠ 0 ↔ LinearIndependent R f := by
  refine D.wronskian_ne_zero_iff_linearIndependent_of_isFractionRing
    (D.localization (nonZeroDivisors A) (FractionRing A))
    (D.localization_algebraMap (nonZeroDivisors A) (FractionRing A))
    (fun q hq ↦ ?_) f
  obtain ⟨c, hc, rfl⟩ := hD.exists_mem_constantSubring_of_mem_constantSubfield
    (K := FractionRing A) (mem_constantSubfield_iff.mpr hq)
  obtain ⟨r, rfl⟩ := hconst c (mem_constantSubring_iff.mp hc)
  exact ⟨r, (IsScalarTower.algebraMap_apply R A (FractionRing A) r).symm⟩

end SimpleWronskian

end IsSimpleDifferentialRing

end Derivation

/-! ### Concrete `[Nontrivial]` non-vacuity and separation witnesses -/

section ConcreteWitnesses

/-- Concrete positive witness for `Derivation.IsSimpleDifferentialRing`: $(\mathbb{Q}[X],
\frac{d}{dX})$ is a simple differential ring. -/
theorem Polynomial.isSimpleDifferentialRing_derivative'_rat :
    (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).IsSimpleDifferentialRing :=
  Polynomial.isSimpleDifferentialRing_derivative'

/-- Concrete characteristic-$2$ negative witness for `Derivation.IsSimpleDifferentialRing`:
$((\mathbb{Z}/2\mathbb{Z})[X], \frac{d}{dX})$ is not a simple differential ring because $(X^2)$ is
a proper nonzero differential ideal. -/
theorem Polynomial.not_isSimpleDifferentialRing_derivative'_zmod_two :
    ¬ (Polynomial.derivative' :
        Derivation (ZMod 2) (ZMod 2)[X] (ZMod 2)[X]).IsSimpleDifferentialRing := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Polynomial.not_isSimpleDifferentialRing_derivative'_of_charP 2

/-- Concrete negative witness on $(\mathbb{Z}, 0)$: $\mathbb{Z}$ equipped with the zero derivation
is not a simple differential ring because $(2)$ is a proper nonzero differential ideal. -/
theorem Derivation.not_isSimpleDifferentialRing_zero_int :
    ¬ (0 : Derivation ℤ ℤ ℤ).IsSimpleDifferentialRing := by
  intro hS
  rcases hS.eq_bot_or_eq_top (Ideal.span {(2 : ℤ)}).isDifferential_zero with hbot | htop
  · exact absurd (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton _))) (by decide)
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
    omega

/-- Concrete positive witness for `Ideal.IsMaximalDifferential`: the zero ideal $\bot$ of
$\mathbb{Q}[X]$ is a maximal differential ideal under `Polynomial.derivative'`. -/
theorem Ideal.isMaximalDifferential_bot_derivative'_rat :
    (⊥ : Ideal ℚ[X]).IsMaximalDifferential (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]) :=
  Ideal.isMaximalDifferential_bot_iff.mpr Polynomial.isSimpleDifferentialRing_derivative'_rat

/-- Concrete negative witness for `Ideal.IsMaximalDifferential` on $(\mathbb{Z}, 0)$: the zero
ideal $\bot \subseteq \mathbb{Z}$ is not a maximal differential ideal under the zero derivation. -/
theorem Ideal.not_isMaximalDifferential_bot_zero_int :
    ¬ (⊥ : Ideal ℤ).IsMaximalDifferential (0 : Derivation ℤ ℤ ℤ) :=
  fun hmax ↦ Derivation.not_isSimpleDifferentialRing_zero_int
    (Ideal.isMaximalDifferential_bot_iff.mp hmax)

/-- Concrete positive-characteristic non-prime witness for `Ideal.IsMaximalDifferential`: on
$(\mathbb{Z}/2\mathbb{Z})[X]$ under `Polynomial.derivative'`, $(X^2)$ is a maximal differential
ideal that is not a prime ideal. -/
theorem Ideal.isMaximalDifferential_span_X_sq_derivative'_zmod_two :
    let D : Derivation (ZMod 2) (ZMod 2)[X] (ZMod 2)[X] := Polynomial.derivative'
    let I : Ideal (ZMod 2)[X] := Ideal.span {Polynomial.X ^ 2}
    I.IsMaximalDifferential D ∧ ¬ I.IsPrime := by
  intro D I
  obtain ⟨hI, hsimple, hbot_pdiff, _, _⟩ :=
    Ideal.charTwo_quotient_span_X_sq_bot_isPrimeDifferential_not_isPrime
  have hnt : Nontrivial ((ZMod 2)[X] ⧸ I) := by
    refine nontrivial_of_ne (0 : (ZMod 2)[X] ⧸ I) 1 fun h01 ↦ hbot_pdiff.ne_top ?_
    have : Subsingleton ((ZMod 2)[X] ⧸ I) := subsingleton_of_zero_eq_one h01
    exact Subsingleton.elim (⊥ : Ideal ((ZMod 2)[X] ⧸ I)) ⊤
  have hmax : I.IsMaximalDifferential D :=
    (Ideal.Quotient.isSimpleDifferentialRing_quotient_iff hI).mp
      (Derivation.isSimpleDifferentialRing_iff.mpr ⟨hnt, fun K hK ↦ hsimple K hK⟩)
  refine ⟨hmax, fun hpr ↦ ?_⟩
  have hX2 : (Polynomial.X : (ZMod 2)[X]) * Polynomial.X ∈ I := by
    rw [← sq]; exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp ((hpr.mem_or_mem hX2).elim id id)
  have hc := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 1) hq
  simp [sq, mul_assoc] at hc

end ConcreteWitnesses
