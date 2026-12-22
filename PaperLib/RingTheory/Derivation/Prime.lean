module

public import PaperLib.RingTheory.Derivation.Ideal

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Derivation.Nilpotent

/-!
# Radical Differential Ideals, Keigher Special Ideals, and Differential Primes

Building on `PaperLib.RingTheory.Derivation.Ideal`, this module develops the prime, radical, and
Keigher-closure theory of differential ideals for commutative `R`-algebras `A` equipped with an
`R`-derivation `D : Derivation R A A` over commutative semirings, commutative rings, and
`ℚ`-algebras:

1. **Differential primes, prime differential ideals, and Keigher's `♯`-closure**
   (`Ideal.IsDifferentialPrime`, `Ideal.IsPrimeDifferential`, `Ideal.keigherClosure`,
   `Ideal.IsKeigherSpecial`, `Ideal.IsMaximalDisjointDifferential`): ordinary prime ideals closed
   under `D`, proper differential ideals prime for differential ideal products, Keigher's
   `♯`-closure `I_♯ = (I.differentialCore D).radical`, Keigher special differential ideals, and
   maximal submonoid-disjoint differential ideals.
2. **Differential prime cores and Zorn existence**: every differential prime ideal is both prime
   differential and Keigher special; for any prime `P`, `P.differentialCore D` is prime
   differential (`Ideal.isPrimeDifferential_differentialCore_of_isPrime`) and ordinary prime in
   residual characteristic zero (`Ideal.isPrime_differentialCore_of_intCast_mem_imp_zero`); and
   Zorn's lemma produces maximal `S`-disjoint differential ideals, which are prime differential
   (`Ideal.exists_le_isMaximalDisjointDifferential`,
   `Ideal.IsMaximalDisjointDifferential.isPrimeDifferential`).
3. **Ritt–Kaplansky–Seidenberg theorems**: minimal primes of residual characteristic zero over
   differential ideals are differential primes; over `ℚ`-algebras, radicals, minimal primes, and
   `I.keigherClosure D` are differential (`Ideal.IsDifferential.radical`,
   `Ideal.isKeigherSpecial_keigherClosure`), maximal `S`-disjoint differential ideals are prime
   (`Ideal.IsMaximalDisjointDifferential.isPrime`), `I.radical` is the infimum of differential
   primes over `I` (`Ideal.IsDifferential.radical_eq_sInf_isDifferentialPrime`), and Noetherian
   prime differential ideals are prime (`Ideal.isPrimeDifferential_iff_isDifferentialPrime`).
4. **Positive-characteristic sharpness and `[Nontrivial]` separation witnesses**: characteristic-`2`
   counterexamples on `(ZMod 2)[X]` and `(ZMod 2)[X] ⧸ (X ^ 2)`
   (`Ideal.charTwo_span_X_sq_not_isDifferential_radical`,
   `Ideal.charTwo_quotient_span_X_sq_bot_isPrimeDifferential_not_isPrime`), together with positive
   and negative witnesses on `ℚ[X]` under the Euler derivation `X • Polynomial.derivative'`.

## Main declarations

- `Ideal.IsDifferentialPrime`, `Ideal.IsPrimeDifferential`, `Ideal.keigherClosure`,
  `Ideal.IsKeigherSpecial`, `Ideal.IsMaximalDisjointDifferential`: differential prime ideals, prime
  differential ideals, Keigher `♯`-closure, Keigher special differential ideals, and maximal
  submonoid-disjoint differential ideals.
- `Ideal.isPrimeDifferential_differentialCore_of_isPrime`,
  `Ideal.isPrime_differentialCore_of_intCast_mem_imp_zero`,
  `Ideal.isDifferentialPrime_differentialCore_of_isPrime`,
  `Ideal.exists_le_isMaximalDisjointDifferential`,
  `Ideal.IsMaximalDisjointDifferential.isPrimeDifferential`: prime differential cores, residual
  characteristic zero prime cores, and Zorn existence/primality of maximal disjoint differential
  ideals.
- `Ideal.IsDifferential.of_mem_minimalPrimes_of_intCast_mem_imp_zero`,
  `Ideal.IsDifferential.radical`, `Ideal.isKeigherSpecial_keigherClosure`,
  `Ideal.isDifferential_nilradical`,
  `Ideal.IsDifferential.isDifferentialPrime_of_mem_minimalPrimes`,
  `Ideal.IsMaximalDisjointDifferential.isPrime`,
  `Ideal.IsDifferential.radical_eq_sInf_isDifferentialPrime`,
  `Ideal.isPrimeDifferential_iff_isDifferentialPrime`: the Ritt–Kaplansky–Seidenberg radical,
  minimal-prime, intersection, and Noetherian prime-equivalence theorems.
- `Ideal.charTwo_span_X_sq_not_isDifferential_radical`,
  `Ideal.charTwo_quotient_span_X_sq_bot_isPrimeDifferential_not_isPrime`,
  `Ideal.isDifferentialPrime_span_X_euler_rat`,
  `Ideal.not_isPrimeDifferential_span_X_sq_euler_rat`,
  `Ideal.not_isKeigherSpecial_span_X_sq_euler_rat`: characteristic-`2` counterexamples and
  characteristic-zero `[Nontrivial]` separation witnesses.
-/

@[expose] public section

namespace Ideal

/-! ### Differential primes, prime differential ideals, and Keigher's `♯`-closure -/

section CommSemiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- An ideal $\mathfrak{p} \subseteq A$ of a commutative $R$-algebra $A$ is a differential prime
ideal with respect to an $R$-derivation $D : A \to A$ if $\mathfrak{p}$ is both a prime ideal of $A$
and a $D$-differential ideal. -/
def IsDifferentialPrime (p : Ideal A) (D : Derivation R A A) : Prop :=
  p.IsPrime ∧ p.IsDifferential D

/-- Definitional unfolding of `Ideal.IsDifferentialPrime`. -/
theorem isDifferentialPrime_def (p : Ideal A) (D : Derivation R A A) :
    p.IsDifferentialPrime D = (p.IsPrime ∧ p.IsDifferential D) := rfl

@[simp low, grind =]
theorem isDifferentialPrime_iff {p : Ideal A} {D : Derivation R A A} :
    p.IsDifferentialPrime D ↔ p.IsPrime ∧ p.IsDifferential D := Iff.rfl

/-- Every differential prime ideal is an ordinary prime ideal. -/
theorem IsDifferentialPrime.isPrime {p : Ideal A} {D : Derivation R A A}
    (hp : p.IsDifferentialPrime D) : p.IsPrime := hp.1

/-- Every differential prime ideal is a $D$-differential ideal. -/
theorem IsDifferentialPrime.isDifferential {p : Ideal A} {D : Derivation R A A}
    (hp : p.IsDifferentialPrime D) : p.IsDifferential D := hp.2

/-- Every differential prime ideal is proper ($\mathfrak{p} \ne \top$). -/
theorem IsDifferentialPrime.ne_top {p : Ideal A} {D : Derivation R A A}
    (hp : p.IsDifferentialPrime D) : p ≠ ⊤ := hp.isPrime.ne_top

/-- An ideal $\mathfrak{q} \subseteq A$ is a prime differential ideal with respect to an
$R$-derivation $D : A \to A$ if $\mathfrak{q} \ne \top$, $\mathfrak{q}$ is $D$-differential, and for
all $D$-differential ideals $I, J \subseteq A$, $I \cdot J \le \mathfrak{q}$ implies
$I \le \mathfrak{q}$ or $J \le \mathfrak{q}$. -/
def IsPrimeDifferential (q : Ideal A) (D : Derivation R A A) : Prop :=
  q ≠ ⊤ ∧ q.IsDifferential D ∧
    ∀ ⦃I J : Ideal A⦄, I.IsDifferential D → J.IsDifferential D → I * J ≤ q → I ≤ q ∨ J ≤ q

/-- Definitional unfolding of `Ideal.IsPrimeDifferential`. -/
theorem isPrimeDifferential_def (q : Ideal A) (D : Derivation R A A) :
    q.IsPrimeDifferential D =
      (q ≠ ⊤ ∧ q.IsDifferential D ∧
        ∀ ⦃I J : Ideal A⦄, I.IsDifferential D → J.IsDifferential D → I * J ≤ q → I ≤ q ∨ J ≤ q) :=
  rfl

/-- Characterization of `Ideal.IsPrimeDifferential`. -/
theorem isPrimeDifferential_iff {q : Ideal A} {D : Derivation R A A} :
    q.IsPrimeDifferential D ↔
      q ≠ ⊤ ∧ q.IsDifferential D ∧
        ∀ ⦃I J : Ideal A⦄, I.IsDifferential D → J.IsDifferential D → I * J ≤ q → I ≤ q ∨ J ≤ q :=
  Iff.rfl

/-- Every prime differential ideal is proper ($\mathfrak{q} \ne \top$). -/
theorem IsPrimeDifferential.ne_top {q : Ideal A} {D : Derivation R A A}
    (hq : q.IsPrimeDifferential D) : q ≠ ⊤ := hq.1

/-- Every prime differential ideal is a $D$-differential ideal. -/
theorem IsPrimeDifferential.isDifferential {q : Ideal A} {D : Derivation R A A}
    (hq : q.IsPrimeDifferential D) : q.IsDifferential D := hq.2.1

/-- Product primality among $D$-differential ideals for a prime differential ideal
$\mathfrak{q}$. -/
theorem IsPrimeDifferential.mul_le {q : Ideal A} {D : Derivation R A A}
    (hq : q.IsPrimeDifferential D) {I J : Ideal A} (hI : I.IsDifferential D)
    (hJ : J.IsDifferential D) (hIJ : I * J ≤ q) : I ≤ q ∨ J ≤ q :=
  hq.2.2 hI hJ hIJ

/-- If a power $I^n$ ($n \in \mathbb{N}$) of a $D$-differential ideal $I$ is contained in a prime
differential ideal $\mathfrak{q}$, then $I \le \mathfrak{q}$. -/
theorem IsPrimeDifferential.pow_le {q : Ideal A} {D : Derivation R A A}
    (hq : q.IsPrimeDifferential D) {I : Ideal A} (hI : I.IsDifferential D) {n : ℕ}
    (hn : I ^ n ≤ q) : I ≤ q := by
  induction n with
  | zero =>
    exact absurd (top_unique (by simpa only [pow_zero, Ideal.one_eq_top] using hn)) hq.ne_top
  | succ n ih => exact (hq.mul_le (hI.pow n) hI (pow_succ I n ▸ hn)).elim ih id

private lemma isDifferential_finset_prod {ι : Type*} {D : Derivation R A A} (s : Finset ι)
    {f : ι → Ideal A} (hf : ∀ i ∈ s, (f i).IsDifferential D) :
    (∏ i ∈ s, f i).IsDifferential D := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top]
    exact isDifferential_top D
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- If a finite product $\prod_{i \in s} f(i)$ of $D$-differential ideals is contained in a prime
differential ideal $\mathfrak{q}$, then $f(i) \le \mathfrak{q}$ for some $i \in s$. -/
theorem IsPrimeDifferential.exists_le_of_finset_prod_le {ι : Type*} {q : Ideal A}
    {D : Derivation R A A} (hq : q.IsPrimeDifferential D) {s : Finset ι} {f : ι → Ideal A}
    (hf : ∀ i ∈ s, (f i).IsDifferential D) (hprod : ∏ i ∈ s, f i ≤ q) :
    ∃ i ∈ s, f i ≤ q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact absurd (top_unique (by simpa only [Finset.prod_empty, Ideal.one_eq_top] using hprod))
      hq.ne_top
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hprod
    have ha_diff : (f a).IsDifferential D := hf a (Finset.mem_insert_self a s)
    have hs_diff : (∏ i ∈ s, f i).IsDifferential D :=
      isDifferential_finset_prod s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rcases hq.mul_le ha_diff hs_diff hprod with hfa | hrest
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · obtain ⟨i, his, hfi⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hrest
      exact ⟨i, Finset.mem_insert_of_mem his, hfi⟩

/-- Keigher's $\sharp$-closure $I_\sharp = \sqrt{I_D}$ of an ideal $I \subseteq A$ with respect to
an $R$-derivation $D : A \to A$, defined as the radical of the differential core
`I.differentialCore D`. -/
def keigherClosure (D : Derivation R A A) (I : Ideal A) : Ideal A :=
  (I.differentialCore D).radical

/-- Definitional unfolding of `Ideal.keigherClosure`. -/
theorem keigherClosure_def (D : Derivation R A A) (I : Ideal A) :
    I.keigherClosure D = (I.differentialCore D).radical := rfl

@[simp, grind =]
theorem mem_keigherClosure_iff {D : Derivation R A A} {I : Ideal A} {a : A} :
    a ∈ I.keigherClosure D ↔ ∃ m : ℕ, a ^ m ∈ I.differentialCore D := Ideal.mem_radical_iff

/-- The differential core `I.differentialCore D` is contained in `I.keigherClosure D`. -/
theorem differentialCore_le_keigherClosure (D : Derivation R A A) (I : Ideal A) :
    I.differentialCore D ≤ I.keigherClosure D := Ideal.le_radical

/-- `I.keigherClosure D` is always a radical ideal. -/
theorem isRadical_keigherClosure (D : Derivation R A A) (I : Ideal A) :
    (I.keigherClosure D).IsRadical :=
  Ideal.radical_isRadical (I.differentialCore D)

/-- `Ideal.keigherClosure D` is monotone with respect to ideal inclusion. -/
theorem keigherClosure_mono (D : Derivation R A A) {I J : Ideal A} (hIJ : I ≤ J) :
    I.keigherClosure D ≤ J.keigherClosure D :=
  Ideal.radical_mono (differentialCore_mono D hIJ)

/-- For a $D$-differential ideal $I$, Keigher's $\sharp$-closure `I.keigherClosure D` coincides with
the ordinary radical `I.radical`. -/
theorem keigherClosure_eq_radical {D : Derivation R A A} {I : Ideal A} (hI : I.IsDifferential D) :
    I.keigherClosure D = I.radical := by
  rw [keigherClosure_def, differentialCore_eq_self_iff.mpr hI]

/-- The Keigher $\sharp$-closure of the unit ideal $\top$ is $\top$. -/
@[simp]
theorem keigherClosure_top (D : Derivation R A A) :
    (⊤ : Ideal A).keigherClosure D = ⊤ := by
  rw [keigherClosure_def, differentialCore_top, Ideal.radical_top]

/-- An ideal $I \subseteq A$ is a Keigher special differential ideal of $(A, D)$ if $I$ is both a
$D$-differential ideal and a radical ideal (equivalently, $I$ is $D$-differential and satisfies
$I_\sharp = I$). -/
def IsKeigherSpecial (I : Ideal A) (D : Derivation R A A) : Prop :=
  I.IsDifferential D ∧ I.IsRadical

/-- Definitional unfolding of `Ideal.IsKeigherSpecial`. -/
theorem isKeigherSpecial_def (I : Ideal A) (D : Derivation R A A) :
    I.IsKeigherSpecial D = (I.IsDifferential D ∧ I.IsRadical) := rfl

@[simp low, grind =]
theorem isKeigherSpecial_iff {I : Ideal A} {D : Derivation R A A} :
    I.IsKeigherSpecial D ↔ I.IsDifferential D ∧ I.IsRadical := Iff.rfl

/-- Every Keigher special differential ideal is a $D$-differential ideal. -/
theorem IsKeigherSpecial.isDifferential {I : Ideal A} {D : Derivation R A A}
    (hI : I.IsKeigherSpecial D) : I.IsDifferential D := hI.1

/-- Every Keigher special differential ideal is a radical ideal. -/
theorem IsKeigherSpecial.isRadical {I : Ideal A} {D : Derivation R A A}
    (hI : I.IsKeigherSpecial D) : I.IsRadical := hI.2

/-- Equivalence with Keigher's $\sharp$-fixed-point characterization: an ideal $I$ is Keigher
special if and only if $I$ is $D$-differential and `I.keigherClosure D = I`. -/
theorem isKeigherSpecial_iff_keigherClosure_eq_self {I : Ideal A} {D : Derivation R A A} :
    I.IsKeigherSpecial D ↔ I.IsDifferential D ∧ I.keigherClosure D = I := by
  refine ⟨fun ⟨hD, hrad⟩ ↦ ⟨hD, (keigherClosure_eq_radical hD).trans hrad.radical⟩,
    fun ⟨hD, heq⟩ ↦ ⟨hD, ?_⟩⟩
  rw [← heq]
  exact isRadical_keigherClosure D I

/-- The unit ideal $\top$ is a Keigher special differential ideal. -/
@[simp]
theorem isKeigherSpecial_top (D : Derivation R A A) :
    (⊤ : Ideal A).IsKeigherSpecial D :=
  ⟨isDifferential_top D, by rw [Ideal.IsRadical, Ideal.radical_top]⟩

/-- Binary intersection of Keigher special differential ideals is Keigher special. -/
theorem IsKeigherSpecial.inf {I J : Ideal A} {D : Derivation R A A}
    (hI : I.IsKeigherSpecial D) (hJ : J.IsKeigherSpecial D) :
    (I ⊓ J).IsKeigherSpecial D :=
  ⟨hI.isDifferential.inf hJ.isDifferential, fun _ ⟨m, ham⟩ ↦
    ⟨hI.isRadical ⟨m, ham.1⟩, hJ.isRadical ⟨m, ham.2⟩⟩⟩

/-- Arbitrary infimum of Keigher special differential ideals is Keigher special. -/
theorem isKeigherSpecial_sInf {𝒜 : Set (Ideal A)} {D : Derivation R A A}
    (h𝒜 : ∀ I ∈ 𝒜, I.IsKeigherSpecial D) : (sInf 𝒜).IsKeigherSpecial D := by
  refine ⟨isDifferential_sInf fun I hI ↦ (h𝒜 I hI).isDifferential, fun a ⟨m, ham⟩ ↦ ?_⟩
  rw [Submodule.mem_sInf] at ham ⊢
  exact fun I hI ↦ (h𝒜 I hI).isRadical ⟨m, ham I hI⟩

/-- Indexed infimum of Keigher special differential ideals is Keigher special. -/
theorem isKeigherSpecial_iInf {ι : Sort*} {I : ι → Ideal A} {D : Derivation R A A}
    (hI : ∀ i, (I i).IsKeigherSpecial D) : (⨅ i, I i).IsKeigherSpecial D := by
  refine ⟨isDifferential_iInf fun i ↦ (hI i).isDifferential, fun a ⟨m, ham⟩ ↦ ?_⟩
  rw [Submodule.mem_iInf] at ham ⊢
  exact fun i ↦ (hI i).isRadical ⟨m, ham i⟩

/-- An ideal $\mathfrak{q} \subseteq A$ is maximal among $D$-differential ideals disjoint from a
multiplicative submonoid $S \subseteq A$ if $\mathfrak{q}$ is $D$-differential, disjoint from $S$,
and every $D$-differential ideal $J \supseteq \mathfrak{q}$ disjoint from $S$ equals $\mathfrak{q}$.
-/
def IsMaximalDisjointDifferential (q : Ideal A) (D : Derivation R A A) (S : Submonoid A) : Prop :=
  q.IsDifferential D ∧ Disjoint (q : Set A) (S : Set A) ∧
    ∀ ⦃J : Ideal A⦄, J.IsDifferential D → Disjoint (J : Set A) (S : Set A) → q ≤ J → J = q

/-- Definitional unfolding of `Ideal.IsMaximalDisjointDifferential`. -/
theorem isMaximalDisjointDifferential_def (q : Ideal A) (D : Derivation R A A) (S : Submonoid A) :
    q.IsMaximalDisjointDifferential D S =
      (q.IsDifferential D ∧ Disjoint (q : Set A) (S : Set A) ∧
        ∀ ⦃J : Ideal A⦄, J.IsDifferential D → Disjoint (J : Set A) (S : Set A) → q ≤ J → J = q) :=
  rfl

/-- Characterization of `Ideal.IsMaximalDisjointDifferential`. -/
theorem isMaximalDisjointDifferential_iff {q : Ideal A} {D : Derivation R A A} {S : Submonoid A} :
    q.IsMaximalDisjointDifferential D S ↔
      q.IsDifferential D ∧ Disjoint (q : Set A) (S : Set A) ∧
        ∀ ⦃J : Ideal A⦄, J.IsDifferential D → Disjoint (J : Set A) (S : Set A) → q ≤ J → J = q :=
  Iff.rfl

/-- A maximal $S$-disjoint differential ideal is $D$-differential. -/
theorem IsMaximalDisjointDifferential.isDifferential {q : Ideal A} {D : Derivation R A A}
    {S : Submonoid A} (hq : q.IsMaximalDisjointDifferential D S) : q.IsDifferential D :=
  hq.1

/-- A maximal $S$-disjoint differential ideal is disjoint from $S$. -/
theorem IsMaximalDisjointDifferential.disjoint {q : Ideal A} {D : Derivation R A A}
    {S : Submonoid A} (hq : q.IsMaximalDisjointDifferential D S) :
    Disjoint (q : Set A) (S : Set A) := hq.2.1

/-- Maximality elimination rule for `Ideal.IsMaximalDisjointDifferential`. -/
theorem IsMaximalDisjointDifferential.eq_of_le {q J : Ideal A} {D : Derivation R A A}
    {S : Submonoid A} (hq : q.IsMaximalDisjointDifferential D S) (hJ : J.IsDifferential D)
    (hJS : Disjoint (J : Set A) (S : Set A)) (hle : q ≤ J) : J = q := hq.2.2 hJ hJS hle

/-- Every maximal $S$-disjoint differential ideal is proper ($\mathfrak{q} \ne \top$) because
$1 \in S$. -/
theorem IsMaximalDisjointDifferential.ne_top {q : Ideal A} {D : Derivation R A A}
    {S : Submonoid A} (hq : q.IsMaximalDisjointDifferential D S) : q ≠ ⊤ := by
  rintro rfl
  exact Set.disjoint_left.mp hq.disjoint Submodule.mem_top S.one_mem

/-! ### Differential prime cores and Zorn existence of prime differential ideals -/

/-- Every differential prime ideal is a prime differential ideal. -/
theorem IsDifferentialPrime.isPrimeDifferential {p : Ideal A} {D : Derivation R A A}
    (hp : p.IsDifferentialPrime D) : p.IsPrimeDifferential D :=
  ⟨hp.ne_top, hp.isDifferential, fun _ _ _ _ hIJ ↦ hp.isPrime.mul_le.mp hIJ⟩

/-- Every differential prime ideal is a Keigher special differential ideal. -/
theorem IsDifferentialPrime.isKeigherSpecial {p : Ideal A} {D : Derivation R A A}
    (hp : p.IsDifferentialPrime D) : p.IsKeigherSpecial D :=
  ⟨hp.isDifferential, hp.isPrime.isRadical⟩

/-- Every differential prime ideal is fixed by Keigher's $\sharp$-closure. -/
theorem IsDifferentialPrime.keigherClosure_eq_self {p : Ideal A} {D : Derivation R A A}
    (hp : p.IsDifferentialPrime D) : p.keigherClosure D = p :=
  (isKeigherSpecial_iff_keigherClosure_eq_self.mp hp.isKeigherSpecial).2

/-- For every prime ideal $P \subseteq A$, its differential core `P.differentialCore D` is a prime
differential ideal of $(A, D)$. -/
theorem isPrimeDifferential_differentialCore_of_isPrime (D : Derivation R A A) (P : Ideal A)
    [hP : P.IsPrime] : (P.differentialCore D).IsPrimeDifferential D := by
  refine ⟨fun htop ↦ hP.ne_top (top_unique (htop ▸ P.differentialCore_le D)),
    P.isDifferential_differentialCore D, fun I J hI hJ hIJ ↦ ?_⟩
  rw [le_differentialCore_iff hI, le_differentialCore_iff hJ]
  exact hP.mul_le.mp (hIJ.trans (P.differentialCore_le D))

/-- Zorn existence of maximal $S$-disjoint differential ideals: for any $D$-differential ideal
$I \subseteq A$ disjoint from a multiplicative submonoid $S \subseteq A$, there exists a
$D$-differential ideal $\mathfrak{q} \supseteq I$ maximal among $D$-differential ideals disjoint
from $S$. -/
theorem exists_le_isMaximalDisjointDifferential {I : Ideal A} {D : Derivation R A A}
    (S : Submonoid A) (hI : I.IsDifferential D) (hdisj : Disjoint (I : Set A) (S : Set A)) :
    ∃ q : Ideal A, I ≤ q ∧ q.IsMaximalDisjointDifferential D S := by
  let ℱ : Set (Ideal A) := {J : Ideal A | J.IsDifferential D ∧ Disjoint (J : Set A) (S : Set A)}
  have hchain_ub : ∀ c ⊆ ℱ, IsChain (· ≤ ·) c → ∀ J₀ ∈ c, ∃ ub ∈ ℱ, ∀ J ∈ c, J ≤ ub := by
    intro c hc hchain J₀ hJ₀
    have : Nonempty c := ⟨⟨J₀, hJ₀⟩⟩
    refine ⟨sSup c, ⟨isDifferential_sSup fun J hJ ↦ (hc hJ).1,
      Set.disjoint_left.mpr fun x hx ↦ ?_⟩, fun J hJ ↦ le_sSup hJ⟩
    rw [sSup_eq_iSup'] at hx
    obtain ⟨⟨J, hJc⟩, hxJ⟩ := (Submodule.mem_iSup_of_directed _ hchain.directed).mp hx
    exact Set.disjoint_left.mp (hc hJc).2 hxJ
  obtain ⟨q, hIq, hqmax⟩ := zorn_le_nonempty₀ ℱ hchain_ub I ⟨hI, hdisj⟩
  exact ⟨q, hIq, hqmax.prop.1, hqmax.prop.2, fun J hJ hJS hqJ ↦
    le_antisymm (hqmax.le_of_ge ⟨hJ, hJS⟩ hqJ) hqJ⟩

/-- Every maximal $S$-disjoint $D$-differential ideal $\mathfrak{q}$ is a prime differential ideal
of $(A, D)$. -/
theorem IsMaximalDisjointDifferential.isPrimeDifferential {q : Ideal A} {D : Derivation R A A}
    {S : Submonoid A} (hq : q.IsMaximalDisjointDifferential D S) :
    q.IsPrimeDifferential D := by
  refine ⟨hq.ne_top, hq.isDifferential, fun J₁ J₂ hJ₁ hJ₂ hmul ↦ ?_⟩
  by_contra! hnot
  obtain ⟨h₁, h₂⟩ := hnot
  have hlt₁ : ¬ Disjoint ((q ⊔ J₁ : Ideal A) : Set A) (S : Set A) := fun hd₁ ↦
    h₁ (le_sup_right.trans_eq (hq.eq_of_le (hq.isDifferential.sup hJ₁) hd₁ le_sup_left))
  have hlt₂ : ¬ Disjoint ((q ⊔ J₂ : Ideal A) : Set A) (S : Set A) := fun hd₂ ↦
    h₂ (le_sup_right.trans_eq (hq.eq_of_le (hq.isDifferential.sup hJ₂) hd₂ le_sup_left))
  obtain ⟨s₁, hs₁q, hs₁S⟩ := Set.not_disjoint_iff.mp hlt₁
  obtain ⟨s₂, hs₂q, hs₂S⟩ := Set.not_disjoint_iff.mp hlt₂
  rcases Submodule.mem_sup.mp hs₁q with ⟨q₁, hq₁, x₁, hx₁, rfl⟩
  rcases Submodule.mem_sup.mp hs₂q with ⟨q₂, hq₂, x₂, hx₂, rfl⟩
  have hprod_q : (q₁ + x₁) * (q₂ + x₂) ∈ q := by
    rw [show (q₁ + x₁) * (q₂ + x₂) = q₁ * (q₂ + x₂) + x₁ * q₂ + x₁ * x₂ by ring]
    exact q.add_mem (q.add_mem (q.mul_mem_right _ hq₁) (q.mul_mem_left _ hq₂))
      (hmul (Ideal.mul_mem_mul hx₁ hx₂))
  exact Set.disjoint_left.mp hq.disjoint hprod_q (S.mul_mem hs₁S hs₂S)

end CommSemiring

section CommRing

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- If a prime ideal $P \subseteq A$ has residual characteristic zero
($\forall m \in \mathbb{Z},\, m \cdot 1_A \in P \implies m = 0$), then its differential core
`P.differentialCore D` is an ordinary prime ideal of $A$. -/
theorem isPrime_differentialCore_of_intCast_mem_imp_zero (D : Derivation R A A) (P : Ideal A)
    [hP : P.IsPrime] (hchar : ∀ m : ℤ, (m : A) ∈ P → m = 0) :
    (P.differentialCore D).IsPrime := by
  refine ⟨fun htop ↦ hP.ne_top (top_unique (htop ▸ P.differentialCore_le D)), fun {a b} hab ↦ ?_⟩
  by_contra! hnot
  obtain ⟨ha, hb⟩ := hnot
  rw [mem_differentialCore_iff, not_forall] at ha hb
  classical
  let r : ℕ := Nat.find ha
  let s : ℕ := Nat.find hb
  have hr_notMem : (⇑D)^[r] a ∉ P := Nat.find_spec ha
  have hs_notMem : (⇑D)^[s] b ∉ P := Nat.find_spec hb
  have hr_lt : ∀ i < r, (⇑D)^[i] a ∈ P := fun i hi ↦ of_not_not (Nat.find_min ha hi)
  have hs_lt : ∀ j < s, (⇑D)^[j] b ∈ P := fun j hj ↦ of_not_not (Nat.find_min hb hj)
  have hsum_mem : (⇑D)^[r + s] (a * b) ∈ P := mem_differentialCore_iff.mp hab (r + s)
  rw [D.iterate_apply_mul] at hsum_mem
  have hrs_mem : (r, s) ∈ Finset.antidiagonal (r + s) := Finset.mem_antidiagonal.mpr rfl
  rw [← Finset.add_sum_erase _ _ hrs_mem] at hsum_mem
  have herase_mem : ∑ ij ∈ (Finset.antidiagonal (r + s)).erase (r, s),
      (r + s).choose ij.1 • ((⇑D)^[ij.1] a * (⇑D)^[ij.2] b) ∈ P := by
    refine P.sum_mem fun ij hij ↦ nsmul_mem ?_ _
    have hne : ij ≠ (r, s) := Finset.ne_of_mem_erase hij
    have hadd : ij.1 + ij.2 = r + s := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hij)
    rcases lt_trichotomy ij.1 r with hlt | heq | hgt
    · exact P.mul_mem_right _ (hr_lt ij.1 hlt)
    · exact absurd (Prod.ext heq (by omega)) hne
    · exact P.mul_mem_left _ (hs_lt ij.2 (by omega))
  have hmid : (((r + s).choose r : ℕ) : A) * ((⇑D)^[r] a * (⇑D)^[s] b) ∈ P := by
    have hsub := P.sub_mem hsum_mem herase_mem
    rwa [add_sub_cancel_right, nsmul_eq_mul] at hsub
  have hchoose_notMem : (((r + s).choose r : ℕ) : A) ∉ P := fun hc ↦
    (Nat.choose_pos (Nat.le_add_right r s)).ne'
      (Int.ofNat_eq_zero.mp (hchar _ (by simpa only [Int.cast_natCast] using hc)))
  have hab_mem : (⇑D)^[r] a * (⇑D)^[s] b ∈ P :=
    (hP.mem_or_mem hmid).resolve_left hchoose_notMem
  exact (hP.mem_or_mem hab_mem).elim hr_notMem hs_notMem

/-- If a prime ideal $P \subseteq A$ has residual characteristic zero, then its differential core
`P.differentialCore D` is a differential prime ideal of $(A, D)$. -/
theorem isDifferentialPrime_differentialCore_of_intCast_mem_imp_zero (D : Derivation R A A)
    (P : Ideal A) [P.IsPrime] (hchar : ∀ m : ℤ, (m : A) ∈ P → m = 0) :
    (P.differentialCore D).IsDifferentialPrime D :=
  ⟨isPrime_differentialCore_of_intCast_mem_imp_zero D P hchar, P.isDifferential_differentialCore D⟩

/-! ### Ritt–Kaplansky–Seidenberg radical and minimal-prime theorems -/

/-- Ritt–Seidenberg minimal-prime theorem in residual characteristic zero: for any $D$-differential
ideal $I \subseteq A$, every minimal prime $\mathfrak{p} \in \mathrm{Min}(I)$ containing no nonzero
integer is a $D$-differential ideal. -/
theorem IsDifferential.of_mem_minimalPrimes_of_intCast_mem_imp_zero {D : Derivation R A A}
    {I p : Ideal A} (hI : I.IsDifferential D) (hp_min : p ∈ I.minimalPrimes)
    (hchar : ∀ m : ℤ, (m : A) ∈ p → m = 0) :
    p.IsDifferential D := by
  have hp : p.IsPrime := hp_min.isPrime
  rw [isDifferential_iff]
  intro a ha
  have hrad_loc : algebraMap A (Localization.AtPrime p) a ∈
      (I.map (algebraMap A (Localization.AtPrime p))).radical := by
    rw [IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (Localization.AtPrime p) p I hp_min]
    exact Ideal.mem_map_of_mem _ ha
  obtain ⟨m, hm⟩ := hrad_loc
  rw [← map_pow, IsLocalization.mem_map_algebraMap_iff p.primeCompl (Localization.AtPrime p)] at hm
  obtain ⟨⟨x, b⟩, hxb⟩ := hm
  rw [← map_mul, IsLocalization.eq_iff_exists p.primeCompl] at hxb
  obtain ⟨c, hcb⟩ := hxb
  let s : A := c.val * b.val
  have hs_notMem : s ∉ p := (c * b).property
  have hsam : s * a ^ m ∈ I := by
    have hmul : s * a ^ m = c.val * x.val := by
      dsimp [s]
      rw [show c.val * b.val * a ^ m = c.val * (a ^ m * b.val) by ring, hcb]
    exact hmul ▸ I.mul_mem_left c.val x.property
  have hsa_pow : (s * a) ^ (m + 1) ∈ I := by
    rw [show (s * a) ^ (m + 1) = (s ^ m * a) * (s * a ^ m) by ring]
    exact I.mul_mem_left _ hsam
  let π := Ideal.Quotient.mk I
  let pQ : Ideal (A ⧸ I) := p.map π
  have hker_le : RingHom.ker π ≤ p := Ideal.mk_ker.trans_le hp_min.le
  have hp_comap : pQ.comap π = p :=
    (Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective p).trans
      (sup_eq_left.mpr (RingHom.ker_eq_comap_bot π ▸ hker_le))
  have hpQ : pQ.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker_le
  have hcharQ : ∀ n : ℕ, (n : A ⧸ I) ∈ pQ → n = 0 := by
    intro n hn
    have hn_mem : ((n : ℤ) : A) ∈ p := by
      rw [← hp_comap, Ideal.mem_comap]
      simpa using hn
    exact Int.ofNat_eq_zero.mp (hchar n hn_mem)
  have hnil : IsNilpotent (π (s * a)) :=
    ⟨m + 1, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hsa_pow⟩
  have hDsa_mem : D (s * a) ∈ p := by
    rw [← hp_comap, Ideal.mem_comap, ← D.quotient_mk I hI (s * a)]
    exact (D.quotient I hI).apply_mem_of_isNilpotent hcharQ hnil
  have hexp : D (s * a) = s * D a + a * D s := by
    simpa only [smul_eq_mul] using D.leibniz s a
  have hsDa : s * D a ∈ p := by
    have hsub := p.sub_mem hDsa_mem (p.mul_mem_right (D s) ha)
    rwa [hexp, add_sub_cancel_right] at hsub
  exact (hp.mem_or_mem hsDa).resolve_left hs_notMem

/-- Bundled differential-prime form of
`Ideal.IsDifferential.of_mem_minimalPrimes_of_intCast_mem_imp_zero`: every minimal prime
$\mathfrak{p} \in \mathrm{Min}(I)$ of residual characteristic zero over a $D$-differential ideal $I$
is a differential prime ideal of $(A, D)$. -/
theorem IsDifferential.isDifferentialPrime_of_mem_minimalPrimes_of_intCast_mem_imp_zero
    {D : Derivation R A A} {I p : Ideal A} (hI : I.IsDifferential D)
    (hp_min : p ∈ I.minimalPrimes) (hchar : ∀ m : ℤ, (m : A) ∈ p → m = 0) :
    p.IsDifferentialPrime D :=
  ⟨hp_min.isPrime, hI.of_mem_minimalPrimes_of_intCast_mem_imp_zero hp_min hchar⟩

end CommRing

section RatAlgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra ℚ A]

private lemma intCast_mem_imp_zero_of_isPrime {p : Ideal A} [hp : p.IsPrime] {m : ℤ}
    (hm : (m : A) ∈ p) : m = 0 := by
  by_contra hm0
  have hunit : IsUnit (m : A) := by
    simpa only [map_intCast] using
      (IsUnit.mk0 (m : ℚ) (Int.cast_ne_zero.mpr hm0)).map (algebraMap ℚ A)
  exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p hm hunit)

/-- Over a commutative $\mathbb{Q}$-algebra $A$, the differential core `P.differentialCore D` of
every prime ideal $P \subseteq A$ is an ordinary prime ideal. -/
theorem isPrime_differentialCore_of_isPrime (D : Derivation R A A) (P : Ideal A) [P.IsPrime] :
    (P.differentialCore D).IsPrime :=
  isPrime_differentialCore_of_intCast_mem_imp_zero D P fun _ hm ↦
    intCast_mem_imp_zero_of_isPrime hm

/-- Over a commutative $\mathbb{Q}$-algebra $A$, the differential core `P.differentialCore D` of
every prime ideal $P \subseteq A$ is a differential prime ideal of $(A, D)$. -/
theorem isDifferentialPrime_differentialCore_of_isPrime (D : Derivation R A A) (P : Ideal A)
    [P.IsPrime] : (P.differentialCore D).IsDifferentialPrime D :=
  ⟨isPrime_differentialCore_of_isPrime D P, P.isDifferential_differentialCore D⟩

/-- Kaplansky's radical theorem: over a commutative $\mathbb{Q}$-algebra $A$, the radical
`I.radical` of every $D$-differential ideal $I \subseteq A$ is a $D$-differential ideal. -/
theorem IsDifferential.radical {D : Derivation R A A} {I : Ideal A}
    (hI : I.IsDifferential D) : I.radical.IsDifferential D := by
  rw [isDifferential_iff]
  intro a ⟨m, ham⟩
  let π := Ideal.Quotient.mk I
  have hnil : IsNilpotent (π a) :=
    ⟨m, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact ham⟩
  obtain ⟨k, hk⟩ := (D.quotient I hI).isNilpotent_apply_of_isNilpotent hnil
  refine ⟨k, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, ← D.quotient_mk I hI a]
  exact hk

/-- Over a commutative $\mathbb{Q}$-algebra $A$, the radical `I.radical` of every $D$-differential
ideal $I$ is a Keigher special differential ideal. -/
theorem IsDifferential.isKeigherSpecial_radical {D : Derivation R A A} {I : Ideal A}
    (hI : I.IsDifferential D) : I.radical.IsKeigherSpecial D :=
  ⟨hI.radical, Ideal.radical_isRadical I⟩

/-- Over a commutative $\mathbb{Q}$-algebra $A$, Keigher's $\sharp$-closure `I.keigherClosure D` of
any ideal $I \subseteq A$ is a $D$-differential ideal. -/
theorem isDifferential_keigherClosure (D : Derivation R A A) (I : Ideal A) :
    (I.keigherClosure D).IsDifferential D := (I.isDifferential_differentialCore D).radical

/-- Over a commutative $\mathbb{Q}$-algebra $A$, Keigher's $\sharp$-closure `I.keigherClosure D` of
any ideal $I \subseteq A$ is a Keigher special differential ideal. -/
theorem isKeigherSpecial_keigherClosure (D : Derivation R A A) (I : Ideal A) :
    (I.keigherClosure D).IsKeigherSpecial D :=
  ⟨isDifferential_keigherClosure D I, isRadical_keigherClosure D I⟩

/-- Idempotence of `Ideal.keigherClosure` over a commutative $\mathbb{Q}$-algebra. -/
@[simp]
theorem keigherClosure_idem (D : Derivation R A A) (I : Ideal A) :
    (I.keigherClosure D).keigherClosure D = I.keigherClosure D :=
  (isKeigherSpecial_iff_keigherClosure_eq_self.mp (isKeigherSpecial_keigherClosure D I)).2

/-- Over a commutative $\mathbb{Q}$-algebra $A$, the nilradical `nilradical A` is a $D$-differential
ideal for every derivation $D$. -/
theorem isDifferential_nilradical (D : Derivation R A A) :
    (nilradical A).IsDifferential D := (isDifferential_bot D).radical

/-- Over a commutative $\mathbb{Q}$-algebra $A$, the nilradical `nilradical A` is a Keigher special
differential ideal for every derivation $D$. -/
theorem isKeigherSpecial_nilradical (D : Derivation R A A) :
    (nilradical A).IsKeigherSpecial D := (isDifferential_bot D).isKeigherSpecial_radical

/-- Over a commutative $\mathbb{Q}$-algebra $A$, every minimal prime $\mathfrak{p} \in
\mathrm{Min}(I)$ over a $D$-differential ideal $I \subseteq A$ is a $D$-differential ideal. -/
theorem IsDifferential.of_mem_minimalPrimes {D : Derivation R A A} {I p : Ideal A}
    (hI : I.IsDifferential D) (hp : p ∈ I.minimalPrimes) :
    p.IsDifferential D := by
  have : p.IsPrime := hp.isPrime
  exact hI.of_mem_minimalPrimes_of_intCast_mem_imp_zero hp fun _ hm ↦
    intCast_mem_imp_zero_of_isPrime hm

/-- Over a commutative $\mathbb{Q}$-algebra $A$, every minimal prime $\mathfrak{p} \in
\mathrm{Min}(I)$ over a $D$-differential ideal $I \subseteq A$ is a differential prime ideal of
$(A, D)$. -/
theorem IsDifferential.isDifferentialPrime_of_mem_minimalPrimes {D : Derivation R A A}
    {I p : Ideal A} (hI : I.IsDifferential D) (hp : p ∈ I.minimalPrimes) :
    p.IsDifferentialPrime D :=
  ⟨hp.isPrime, hI.of_mem_minimalPrimes hp⟩

/-- Over a commutative $\mathbb{Q}$-algebra $A$, every minimal prime ideal $\mathfrak{p} \in
\mathrm{minimalPrimes}\,A$ of $A$ is a differential prime ideal of $(A, D)$. -/
theorem isDifferentialPrime_of_mem_minimalPrimes (D : Derivation R A A) {p : Ideal A}
    (hp : p ∈ minimalPrimes A) : p.IsDifferentialPrime D :=
  (isDifferential_bot D).isDifferentialPrime_of_mem_minimalPrimes hp

/-- Kaplansky–Krull theorem for maximal disjoint differential ideals: over a commutative
$\mathbb{Q}$-algebra $A$, every ideal $\mathfrak{q}$ maximal among $D$-differential ideals disjoint
from a multiplicative submonoid $S \subseteq A$ is an ordinary prime ideal of $A$. -/
theorem IsMaximalDisjointDifferential.isPrime {q : Ideal A} {D : Derivation R A A}
    {S : Submonoid A} (hq : q.IsMaximalDisjointDifferential D S) : q.IsPrime := by
  obtain ⟨P, hP_prime, hqP, hP_disj⟩ := q.exists_le_prime_disjoint S hq.disjoint
  have hcore_disj : Disjoint ((P.differentialCore D : Ideal A) : Set A) (S : Set A) :=
    hP_disj.mono_left (P.differentialCore_le D)
  have hq_le_core : q ≤ P.differentialCore D :=
    (le_differentialCore_iff hq.isDifferential).mpr hqP
  have hcore_eq : P.differentialCore D = q :=
    hq.eq_of_le (P.isDifferential_differentialCore D) hcore_disj hq_le_core
  exact hcore_eq ▸ isPrime_differentialCore_of_isPrime D P

/-- Over a commutative $\mathbb{Q}$-algebra $A$, every maximal $S$-disjoint $D$-differential ideal
is a differential prime ideal of $(A, D)$. -/
theorem IsMaximalDisjointDifferential.isDifferentialPrime {q : Ideal A} {D : Derivation R A A}
    {S : Submonoid A} (hq : q.IsMaximalDisjointDifferential D S) :
    q.IsDifferentialPrime D := ⟨hq.isPrime, hq.isDifferential⟩

/-- Kaplansky's radical intersection theorem: over a commutative $\mathbb{Q}$-algebra $A$, the
radical `I.radical` of any $D$-differential ideal $I \subseteq A$ equals the intersection of all
differential prime ideals of $(A, D)$ containing $I$. -/
theorem IsDifferential.radical_eq_sInf_isDifferentialPrime {D : Derivation R A A} {I : Ideal A}
    (hI : I.IsDifferential D) :
    I.radical = sInf {p : Ideal A | I ≤ p ∧ p.IsDifferentialPrime D} := by
  refine le_antisymm (le_sInf fun p ⟨hIp, hp⟩ ↦ hp.isPrime.radical_le_iff.mpr hIp) fun a ha ↦ ?_
  by_contra ha_notMem
  have hdisj : Disjoint (I : Set A) (Submonoid.powers a : Set A) :=
    Set.disjoint_left.mpr fun x hxI ⟨m, hm⟩ ↦
      ha_notMem ⟨m, by dsimp only at hm; rw [hm]; exact hxI⟩
  obtain ⟨p, hIp, hpmax⟩ := exists_le_isMaximalDisjointDifferential (Submonoid.powers a) hI hdisj
  have hp_mem : a ∈ p :=
    Submodule.mem_sInf.mp ha p ⟨hIp, hpmax.isDifferentialPrime⟩
  exact Set.disjoint_left.mp hpmax.disjoint hp_mem (Submonoid.mem_powers a)

/-- Over a commutative $\mathbb{Q}$-algebra $A$, Keigher's $\sharp$-closure `I.keigherClosure D` of
any ideal $I \subseteq A$ equals the intersection of all differential prime ideals containing
`I.differentialCore D`. -/
theorem keigherClosure_eq_sInf_isDifferentialPrime (D : Derivation R A A) (I : Ideal A) :
    I.keigherClosure D =
      sInf {p : Ideal A | I.differentialCore D ≤ p ∧ p.IsDifferentialPrime D} :=
  (I.isDifferential_differentialCore D).radical_eq_sInf_isDifferentialPrime

/-- Ritt–Kaplansky equivalence over Noetherian $\mathbb{Q}$-algebras: if $A$ is a Noetherian
commutative $\mathbb{Q}$-algebra, an ideal $\mathfrak{q} \subseteq A$ is a prime differential ideal
of $(A, D)$ if and only if $\mathfrak{q}$ is a differential prime ideal of $(A, D)$. -/
theorem isPrimeDifferential_iff_isDifferentialPrime [IsNoetherianRing A] {q : Ideal A}
    {D : Derivation R A A} :
    q.IsPrimeDifferential D ↔ q.IsDifferentialPrime D := by
  refine ⟨fun hq ↦ ⟨?_, hq.isDifferential⟩, fun hq ↦ hq.isPrimeDifferential⟩
  have hrad_diff : q.radical.IsDifferential D := hq.isDifferential.radical
  obtain ⟨m, hm⟩ := q.exists_radical_pow_le_of_fg (IsNoetherian.noetherian q.radical)
  have hrad_eq : q.radical = q := le_antisymm (hq.pow_le hrad_diff hm) Ideal.le_radical
  have hfin : q.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing A q
  classical
  let s : Finset (Ideal A) := hfin.toFinset
  have hprod_le : ∏ p ∈ s, p ≤ q := by
    refine Ideal.prod_le_inf.trans ?_
    rw [← hrad_eq, ← Ideal.sInf_minimalPrimes]
    exact le_sInf fun p hp ↦ Finset.inf_le (hfin.mem_toFinset.mpr hp)
  have hs_diff : ∀ p ∈ s, p.IsDifferential D := fun p hp ↦
    hq.isDifferential.of_mem_minimalPrimes (hfin.mem_toFinset.mp hp)
  obtain ⟨p, hps, hpq⟩ := hq.exists_le_of_finset_prod_le hs_diff hprod_le
  have hp_min : p ∈ q.minimalPrimes := hfin.mem_toFinset.mp hps
  exact (le_antisymm hpq hp_min.le) ▸ hp_min.isPrime

end RatAlgebra

/-! ### Positive-characteristic sharpness and `[Nontrivial]` separation witnesses -/

section PolynomialWitnesses

open Polynomial

private lemma isPrime_span_X_field {K : Type*} [Field K] : (Ideal.span {(X : K[X])}).IsPrime := by
  have hker : (Ideal.span {(X : K[X])} : Ideal K[X]) = RingHom.ker (evalRingHom (0 : K)) := by
    refine le_antisymm ?_ fun f hf ↦ Ideal.mem_span_singleton.mpr ?_
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      simp
    · have hf0 : eval 0 f = 0 := hf
      rw [← coeff_zero_eq_eval_zero] at hf0
      exact X_dvd_iff.mpr hf0
  exact hker ▸ RingHom.ker_isPrime _

private lemma X_notMem_span_X_sq {K : Type*} [Field K] :
    (X : K[X]) ∉ (Ideal.span {(X ^ 2 : K[X])} : Ideal K[X]) := by
  intro hx
  obtain ⟨f, hf⟩ := Ideal.mem_span_singleton.mp hx
  have h1 := congrArg (fun p : K[X] ↦ p.coeff 1) hf
  simp [sq, mul_assoc] at h1

private lemma charTwo_isDifferential_span_X_sq :
    (Ideal.span {(X ^ 2 : (ZMod 2)[X])}).IsDifferential
      (derivative' : Derivation (ZMod 2) (ZMod 2)[X] (ZMod 2)[X]) := by
  refine isDifferential_span_singleton_of_apply_eq_zero ?_
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    change algebraMap (ZMod 2) (ZMod 2)[X] 2 = 0
    rw [show (2 : ZMod 2) = 0 from rfl, map_zero]
  simp [derivative'_apply, h2]

private lemma charTwo_quotient_span_X_sq_basis
    (u : (ZMod 2)[X] ⧸ (Ideal.span {(X ^ 2 : (ZMod 2)[X])} : Ideal (ZMod 2)[X])) :
    let I : Ideal (ZMod 2)[X] := Ideal.span {X ^ 2}
    let ε := Ideal.Quotient.mk I X
    ∃ c₀ c₁ : ZMod 2, u = algebraMap (ZMod 2) _ c₀ + algebraMap (ZMod 2) _ c₁ * ε := by
  intro I ε
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  induction f using Polynomial.induction_on with
  | C c =>
    refine ⟨c, 0, by simp only [map_zero, zero_mul, add_zero]; rw [← algebraMap_eq,
      ← Ideal.Quotient.mkₐ_eq_mk (ZMod 2), AlgHom.commutes]⟩
  | add p q ihp ihq =>
    obtain ⟨a₀, a₁, hp⟩ := ihp; obtain ⟨b₀, b₁, hq⟩ := ihq
    exact ⟨a₀ + b₀, a₁ + b₁, by rw [map_add, hp, hq]; simp only [map_add]; ring⟩
  | monomial n c _ =>
    refine ⟨0, if n = 0 then c else 0, ?_⟩
    cases n with
    | zero =>
      simp only [↓reduceIte, zero_add, pow_one, map_zero, map_mul]
      rw [← algebraMap_eq, ← Ideal.Quotient.mkₐ_eq_mk (ZMod 2), AlgHom.commutes,
        Ideal.Quotient.mkₐ_eq_mk]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, map_zero, zero_mul,
        add_zero]
      rw [Ideal.Quotient.eq_zero_iff_mem,
        show m + 1 + 1 = 2 + m by omega, pow_add, ← mul_assoc, mul_comm (C c) (X ^ 2), mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

/-- Positive-characteristic sharpness of radical and minimal-prime differential closure: on
$\mathbb{F}_2[X]$ (`(ZMod 2)[X]`) under $\frac{d}{dX}$ (`Polynomial.derivative'`), the principal
ideal $I = (X^2)$ is a differential ideal satisfying $\sqrt{I} = (X)$ and
$(X) \in \mathrm{Min}(I)$, yet $\sqrt{I}$ is not a differential ideal. -/
theorem charTwo_span_X_sq_not_isDifferential_radical :
    let D : Derivation (ZMod 2) (ZMod 2)[X] (ZMod 2)[X] := derivative'
    let I : Ideal (ZMod 2)[X] := Ideal.span {X ^ 2}
    I.IsDifferential D ∧
      I.radical = Ideal.span {X} ∧
      Ideal.span {X} ∈ I.minimalPrimes ∧
      ¬ I.radical.IsDifferential D := by
  intro D I
  let p : Ideal (ZMod 2)[X] := Ideal.span {X}
  have hp_prime : p.IsPrime := isPrime_span_X_field
  have hI_le_p : I ≤ p := by
    rw [Ideal.span_le, Set.singleton_subset_iff, sq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  have hrad : I.radical = p := by
    refine le_antisymm (hp_prime.radical_le_iff.mpr hI_le_p) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact ⟨2, Ideal.subset_span (Set.mem_singleton _)⟩
  have hp_min : p ∈ I.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, hrad,
      @Ideal.minimalPrimes_eq_subsingleton_self _ _ p hp_prime]
    exact Set.mem_singleton p
  have hnot_p : ¬ p.IsDifferential D := by
    rw [isDifferential_iff]
    intro hpD
    have h1 : (1 : (ZMod 2)[X]) ∈ p := by
      simpa [D, derivative'_apply] using hpD (Ideal.subset_span (Set.mem_singleton X))
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h1
    have hev := congrArg (eval 0) hq
    simp at hev
  exact ⟨charTwo_isDifferential_span_X_sq, hrad, hp_min, hrad ▸ hnot_p⟩

/-- Positive-characteristic failure of `IsPrimeDifferential → IsPrime`: on
$Q = \mathbb{F}_2[X] / (X^2)$ equipped with the quotient derivation $\overline{D}$ of
$\frac{d}{dX}$, $Q$ has no nontrivial proper $\overline{D}$-differential ideals, so the zero ideal
$\bot$ is a prime differential ideal of $(Q, \overline{D})$, yet $\bot$ is neither prime nor
radical. -/
theorem charTwo_quotient_span_X_sq_bot_isPrimeDifferential_not_isPrime :
    let D : Derivation (ZMod 2) (ZMod 2)[X] (ZMod 2)[X] := derivative'
    let I : Ideal (ZMod 2)[X] := Ideal.span {X ^ 2}
    ∃ hI : I.IsDifferential D,
      (∀ K : Ideal ((ZMod 2)[X] ⧸ I), K.IsDifferential (D.quotient I hI) → K = ⊥ ∨ K = ⊤) ∧
      (⊥ : Ideal ((ZMod 2)[X] ⧸ I)).IsPrimeDifferential (D.quotient I hI) ∧
      ¬ (⊥ : Ideal ((ZMod 2)[X] ⧸ I)).IsPrime ∧
      ¬ (⊥ : Ideal ((ZMod 2)[X] ⧸ I)).IsRadical := by
  intro D I
  have hI : I.IsDifferential D := charTwo_isDifferential_span_X_sq
  let DQ := D.quotient I hI
  have hnt : Nontrivial ((ZMod 2)[X] ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
      X_notMem_span_X_sq (show (X : (ZMod 2)[X]) ∈ I by rw [htop]; trivial)
  have hsimple : ∀ K : Ideal ((ZMod 2)[X] ⧸ I), K.IsDifferential DQ → K = ⊥ ∨ K = ⊤ := by
    intro K hK
    refine or_iff_not_imp_left.mpr fun hKne ↦ ?_
    obtain ⟨u, huK, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
    obtain ⟨c₀, c₁, hu_eq⟩ := charTwo_quotient_span_X_sq_basis u
    let ε : (ZMod 2)[X] ⧸ I := Ideal.Quotient.mk I X
    have hDε : DQ ε = 1 := by
      dsimp [DQ, ε]
      rw [D.quotient_mk I hI X]
      simp [D, derivative'_apply]
    have hDu_mem : DQ u ∈ K := hK.apply_mem huK
    have hDu_eq : DQ u = algebraMap (ZMod 2) _ c₁ := by
      rw [hu_eq, map_add, Derivation.map_algebraMap, zero_add, ← Algebra.smul_def,
        DQ.map_smul c₁ ε, hDε, Algebra.algebraMap_eq_smul_one]
    by_cases hc₁ : c₁ = 0
    · have hc₀ : c₀ ≠ 0 := fun hc₀ ↦ hu0 (by simp [hu_eq, hc₀, hc₁])
      exact Ideal.eq_top_of_isUnit_mem K (by simpa [hu_eq, hc₁] using huK)
        ((IsUnit.mk0 c₀ hc₀).map (algebraMap (ZMod 2) _))
    · exact Ideal.eq_top_of_isUnit_mem K (hDu_eq ▸ hDu_mem)
        ((IsUnit.mk0 c₁ hc₁).map (algebraMap (ZMod 2) _))
  have hbot_pdiff : (⊥ : Ideal ((ZMod 2)[X] ⧸ I)).IsPrimeDifferential DQ := by
    refine ⟨bot_ne_top, isDifferential_bot DQ, fun J₁ J₂ hJ₁ hJ₂ hmul ↦ ?_⟩
    rcases hsimple J₁ hJ₁ with rfl | rfl
    · exact Or.inl le_rfl
    · rcases hsimple J₂ hJ₂ with rfl | rfl
      · exact Or.inr le_rfl
      · exact Or.inl (by simpa only [Ideal.top_mul] using hmul)
  let ε : (ZMod 2)[X] ⧸ I := Ideal.Quotient.mk I X
  have hε0 : ε ≠ 0 := fun h0 ↦
    X_notMem_span_X_sq (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hnot_prime : ¬ (⊥ : Ideal ((ZMod 2)[X] ⧸ I)).IsPrime := fun hpr ↦ by
    have hε2 : ε * ε ∈ (⊥ : Ideal ((ZMod 2)[X] ⧸ I)) := by
      rw [Ideal.mem_bot, ← map_mul, ← sq, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    exact hε0 (Ideal.mem_bot.mp ((hpr.mem_or_mem hε2).elim id id))
  have hnot_rad : ¬ (⊥ : Ideal ((ZMod 2)[X] ⧸ I)).IsRadical := fun hrad ↦ by
    have hε_mem : ε ∈ (⊥ : Ideal ((ZMod 2)[X] ⧸ I)) := hrad ⟨2, by
      rw [Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)⟩
    exact hε0 (Ideal.mem_bot.mp hε_mem)
  exact ⟨hI, hsimple, hbot_pdiff, hnot_prime, hnot_rad⟩

/-- Positive `[Nontrivial]` witness on $\mathbb{Q}[X]$: under the Euler derivation
$X \frac{d}{dX}$, the nonzero proper principal ideal $(X)$ is a differential prime ideal (hence also
a prime differential ideal and a Keigher special differential ideal). -/
theorem isDifferentialPrime_span_X_euler_rat :
    (Ideal.span {(X : ℚ[X])}).IsDifferentialPrime
      ((X : ℚ[X]) • (derivative' : Derivation ℚ ℚ[X] ℚ[X])) :=
  ⟨isPrime_span_X_field, by
    simpa only [Nat.zero_add, pow_one] using isDifferential_span_X_pow_succ_euler 0⟩

/-- Negative `[Nontrivial]` witness for `Ideal.IsPrimeDifferential` on $\mathbb{Q}[X]$: under the
Euler derivation $X \frac{d}{dX}$, $(X^2)$ is a proper nonzero differential ideal that is not a
prime differential ideal. -/
theorem not_isPrimeDifferential_span_X_sq_euler_rat :
    let D : Derivation ℚ ℚ[X] ℚ[X] := (X : ℚ[X]) • derivative'
    let q : Ideal ℚ[X] := Ideal.span {X ^ 2}
    q ≠ ⊥ ∧ q ≠ ⊤ ∧ q.IsDifferential D ∧ ¬ q.IsPrimeDifferential D := by
  intro D q
  have hq_diff : q.IsDifferential D := isDifferential_span_X_pow_succ_euler 1
  have hq_ne_bot : q ≠ ⊥ := fun hbot ↦ by
    have hmem : (X ^ 2 : ℚ[X]) ∈ q := Ideal.subset_span (Set.mem_singleton _)
    rw [hbot, Ideal.mem_bot] at hmem
    exact pow_ne_zero 2 X_ne_zero hmem
  have hq_ne_top : q ≠ ⊤ := fun htop ↦
    X_notMem_span_X_sq (by rw [show Ideal.span {(X ^ 2 : ℚ[X])} = q from rfl, htop]; trivial)
  refine ⟨hq_ne_bot, hq_ne_top, hq_diff, fun hqp ↦ ?_⟩
  have hpr : q.IsPrime := (isPrimeDifferential_iff_isDifferentialPrime.mp hqp).isPrime
  have hx2 : (X : ℚ[X]) * X ∈ q := by
    rw [← sq]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact X_notMem_span_X_sq ((hpr.mem_or_mem hx2).elim id id)

/-- Negative `[Nontrivial]` witness for `Ideal.IsKeigherSpecial` on $\mathbb{Q}[X]$: under the Euler
derivation $X \frac{d}{dX}$, $(X^2)$ is a proper nonzero differential ideal that is not Keigher
special. -/
theorem not_isKeigherSpecial_span_X_sq_euler_rat :
    let D : Derivation ℚ ℚ[X] ℚ[X] := (X : ℚ[X]) • derivative'
    let q : Ideal ℚ[X] := Ideal.span {X ^ 2}
    q.IsDifferential D ∧ ¬ q.IsKeigherSpecial D := by
  intro D q
  refine ⟨isDifferential_span_X_pow_succ_euler 1, fun hks ↦ ?_⟩
  exact X_notMem_span_X_sq (hks.isRadical ⟨2, Ideal.subset_span (Set.mem_singleton _)⟩)

/-- Positive `[Nontrivial]` witness for `Ideal.IsMaximalDisjointDifferential` on $\mathbb{Q}[X]$:
under $X \frac{d}{dX}$, $(X)$ is maximal among differential ideals disjoint from the multiplicative
submonoid `{1}` (`⊥ : Submonoid ℚ[X]`). -/
theorem isMaximalDisjointDifferential_span_X_euler_rat :
    (Ideal.span {(X : ℚ[X])}).IsMaximalDisjointDifferential
      ((X : ℚ[X]) • (derivative' : Derivation ℚ ℚ[X] ℚ[X])) (⊥ : Submonoid ℚ[X]) := by
  let p : Ideal ℚ[X] := Ideal.span {X}
  have hp_max : p.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  have hp_diff : p.IsDifferential ((X : ℚ[X]) • (derivative' : Derivation ℚ ℚ[X] ℚ[X])) :=
    isDifferentialPrime_span_X_euler_rat.isDifferential
  have hp_disj : Disjoint (p : Set ℚ[X]) ((⊥ : Submonoid ℚ[X]) : Set ℚ[X]) := by
    rw [Submonoid.coe_bot, Set.disjoint_singleton_right]
    exact fun h1 ↦ hp_max.ne_top ((p.eq_top_iff_one).mpr h1)
  refine ⟨hp_diff, hp_disj, fun J _ hJ_disj hpJ ↦
    (hp_max.eq_of_le (fun htop ↦ ?_) hpJ).symm⟩
  exact Set.disjoint_left.mp hJ_disj (htop ▸ Submodule.mem_top) (Submonoid.one_mem ⊥)

/-- Negative `[Nontrivial]` witness for `Ideal.IsMaximalDisjointDifferential` on $\mathbb{Q}[X]$:
under $X \frac{d}{dX}$, $(X^2)$ is differential and disjoint from `{1}`, yet not maximal among
differential ideals disjoint from `{1}` (since $(X^2) \subsetneq (X)$). -/
theorem not_isMaximalDisjointDifferential_span_X_sq_euler_rat :
    let D : Derivation ℚ ℚ[X] ℚ[X] := (X : ℚ[X]) • derivative'
    let q : Ideal ℚ[X] := Ideal.span {X ^ 2}
    q.IsDifferential D ∧
      Disjoint (q : Set ℚ[X]) ((⊥ : Submonoid ℚ[X]) : Set ℚ[X]) ∧
      ¬ q.IsMaximalDisjointDifferential D (⊥ : Submonoid ℚ[X]) := by
  intro D q
  have hmax_X := isMaximalDisjointDifferential_span_X_euler_rat
  have hq_le_X : q ≤ Ideal.span {(X : ℚ[X])} := by
    rw [Ideal.span_le, Set.singleton_subset_iff, sq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  refine ⟨isDifferential_span_X_pow_succ_euler 1, hmax_X.disjoint.mono_left hq_le_X,
    fun hq_max ↦ ?_⟩
  have heq : Ideal.span {(X : ℚ[X])} = q :=
    hq_max.eq_of_le hmax_X.isDifferential hmax_X.disjoint hq_le_X
  have hx_mem : (X : ℚ[X]) ∈ q := by
    rw [← heq]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact X_notMem_span_X_sq hx_mem

end PolynomialWitnesses

end Ideal
