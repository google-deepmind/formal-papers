module

public import PaperLib.Algebra.Semiring.TwoSidedPrime
public import PaperLib.RingTheory.TwoSidedIdeal.PrimeRadical
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Nilpotent.Lemmas

import TauCeti.RingTheory.Ideal.Operations

/-!
# McCoy `m`-Systems, Strongly Nilpotent Elements, and the Baer–McCoy Prime Radical

We develop the noncommutative prime radical and elementwise strong nilpotency theory for general
(not necessarily commutative) associative unital semirings and monoids with zero:

1. **McCoy `m`-systems, `m`-sequences, and strongly nilpotent elements**:
   - Multiplicative `m`-sequences (`Ring.IsMSequence`), the range bridge
     `Ring.IsMSequence.isMSystem_range` into `Ring.IsMSystem`
     (`PaperLib.RingTheory.TwoSidedIdeal.PrimeRadical`), and dyadic power instances
     (`Ring.isMSystem_singleton_one`, `Ring.isMSequence_pow_two_pow`).
   - Strongly nilpotent elements (`IsStronglyNilpotent`), nilpotency implication
     `IsStronglyNilpotent.isNilpotent`, equivalence invariance `MulEquiv.isStronglyNilpotent_iff`,
     and commutative collapse `CommMonoidWithZero.isStronglyNilpotent_iff_isNilpotent`.
2. **Two-sided semiprime ideals and the Baer–McCoy prime radical**:
   - Arbitrary-supremum closure `Ideal.isTwoSided_sSup` for two-sided ideals, complement `m`-system
     characterization `Ideal.isTwoSidedPrime_iff_compl_isMSystem` of `Ideal.IsTwoSidedPrime`, and
     ideal-power absorption `Ideal.IsTwoSidedPrime.le_of_pow_le`.
   - Two-sided semiprime ideals (`Ideal.IsTwoSidedSemiprime`), McCoy's elementwise criterion
     `Ideal.isTwoSidedSemiprime_iff_forall_mul_mem`, and commutative radical equivalence
     `Ideal.isTwoSidedSemiprime_iff_isRadical`.
   - The relative and absolute Baer–McCoy prime radicals (`Ideal.primeRadical`,
     `Ring.primeRadical`), Zorn separation from `m`-systems, the `m`-system and `m`-sequence
     Baer–McCoy theorems (`Ideal.mem_primeRadical_iff_forall_isMSystem`,
     `Ideal.mem_primeRadical_iff_forall_isMSequence`,
     `Ring.mem_primeRadical_iff_isStronglyNilpotent`), semiprime fixed-point characterization
     `Ideal.isTwoSidedSemiprime_iff_primeRadical_eq_self`, idempotence `Ideal.primeRadical_idem`,
     and commutative bridges `Ideal.primeRadical_eq_radical` and `Ring.primeRadical_eq_nilradical`.
3. **Concrete `[Nontrivial]` witnesses on `ℤ` and `ZMod 4`**:
   - Positive and negative witnesses for `Ring.IsMSystem`, `Ring.IsMSequence`,
     `IsStronglyNilpotent`, `Ideal.IsTwoSidedSemiprime`, and explicit prime radical evaluations
     `Ring.primeRadical_int`, `Ring.primeRadical_zmod_four`, and
     `Ring.primeRadical_zmod_four_ne_bot`.

## Main declarations

* `Ring.IsMSequence`, `Ring.IsMSequence.isMSystem_range`: McCoy `m`-sequences and their range
  bridge to `Ring.IsMSystem` (`PaperLib.RingTheory.TwoSidedIdeal.PrimeRadical`).
* `IsStronglyNilpotent`, `IsStronglyNilpotent.isNilpotent`, `MulEquiv.isStronglyNilpotent_iff`,
  `CommMonoidWithZero.isStronglyNilpotent_iff_isNilpotent`: strongly nilpotent elements.
* `Ideal.isTwoSided_sSup`, `Ideal.isTwoSidedPrime_iff_compl_isMSystem`,
  `Ideal.IsTwoSidedPrime.isMSystem_compl`, `Ideal.IsTwoSidedPrime.le_of_pow_le`: two-sided ideal
  supremum closure and `m`-system complement characterization of two-sided prime ideals.
* `Ideal.IsTwoSidedSemiprime`, `Ideal.isTwoSidedSemiprime_iff_forall_mul_mem`,
  `Ideal.isTwoSidedSemiprime_iff_isRadical`: two-sided semiprime ideals.
* `Ideal.primeRadical`, `Ideal.mem_primeRadical_iff_forall_isMSystem`,
  `Ideal.mem_primeRadical_iff_forall_isMSequence`,
  `Ideal.isTwoSidedSemiprime_iff_primeRadical_eq_self`, `Ideal.primeRadical_idem`,
  `Ideal.primeRadical_eq_radical`: relative Baer–McCoy prime radical and characterizations.
* `Ring.primeRadical`, `Ring.mem_primeRadical_iff_isStronglyNilpotent`,
  `Ring.le_primeRadical_of_isNilpotent`, `Ring.primeRadical_le_of_isTwoSidedSemiprime`,
  `Ring.primeRadical_eq_nilradical`: absolute Baer–McCoy prime radical.
* `Ring.primeRadical_int`, `Ring.primeRadical_zmod_four`, `Ring.primeRadical_zmod_four_ne_bot`,
  `exists_isStronglyNilpotent_and_not_isStronglyNilpotent_zmod_four`,
  `Ring.exists_isMSystem_and_not_isMSystem_int`,
  `Ring.exists_isMSequence_and_not_isMSequence_int`,
  `Ideal.exists_isTwoSidedSemiprime_and_not_isTwoSidedSemiprime_int`: `[Nontrivial]` witnesses.
-/

@[expose] public section

/-! ### McCoy `m`-Systems and `m`-Sequences -/

namespace Ring

section Mul
variable {R : Type*} [Mul R]

/-- A sequence `f : ℕ → R` is an `m`-sequence if `∀ n, ∃ x : R, f (n + 1) = f n * x * f n`. -/
def IsMSequence (f : ℕ → R) : Prop := ∀ n, ∃ x : R, f (n + 1) = f n * x * f n

/-- Definitional unfolding of `Ring.IsMSequence`. -/
theorem isMSequence_def (f : ℕ → R) :
    IsMSequence f = ∀ n, ∃ x : R, f (n + 1) = f n * x * f n := rfl

/-- Characterization of `Ring.IsMSequence f`: for every `n`, `f (n + 1) = f n * x * f n` for some
`x : R`. -/
@[grind =] theorem isMSequence_iff {f : ℕ → R} :
    IsMSequence f ↔ ∀ n, ∃ x : R, f (n + 1) = f n * x * f n := Iff.rfl

end Mul

section Semigroup
variable {R : Type*} [Semigroup R]

private theorem isMSequence_add_succ {f : ℕ → R} (hf : IsMSequence f) (m : ℕ) :
    ∀ d : ℕ, ∃ y : R, f (m + d + 1) = f m * y * f m
  | 0 => hf m
  | d + 1 => by
    obtain ⟨y, hy⟩ := isMSequence_add_succ hf m d; obtain ⟨x, hx⟩ := hf (m + d + 1)
    exact ⟨y * f m * x * f m * y, by rw [← Nat.add_assoc m d 1, hx, hy]; simp only [mul_assoc]⟩

/-- In a semigroup, the range of any `m`-sequence is an `m`-system. -/
theorem IsMSequence.isMSystem_range {f : ℕ → R} (hf : IsMSequence f) :
    IsMSystem (Set.range f) := by
  rw [isMSystem_iff]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    obtain ⟨y, hy⟩ := isMSequence_add_succ hf i d; obtain ⟨z, hz⟩ := hf (i + d + 1)
    exact ⟨y * f i * z, i + d + 2, by rw [hz]; nth_rw 1 [hy]; simp only [mul_assoc]⟩
  · obtain ⟨x, hx⟩ := hf i; exact ⟨x, i + 1, hx⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hji
    obtain ⟨y, hy⟩ := isMSequence_add_succ hf j d; obtain ⟨z, hz⟩ := hf (j + d + 1)
    exact ⟨z * f j * y, j + d + 2, by rw [hz]; nth_rw 2 [hy]; simp only [mul_assoc]⟩

end Semigroup

section Monoid
variable {R : Type*} [Monoid R]

/-- The singleton `{1}` in a monoid is an `m`-system. -/
theorem isMSystem_singleton_one : IsMSystem ({(1 : R)} : Set R) := by
  rw [isMSystem_iff]
  rintro _ rfl _ rfl; exact ⟨1, by simp⟩

/-- In a monoid, the dyadic power sequence `n ↦ a ^ (2 ^ n)` is an `m`-sequence for every `a`. -/
theorem isMSequence_pow_two_pow (a : R) : IsMSequence (fun n ↦ a ^ (2 ^ n)) :=
  fun n ↦ ⟨1, by dsimp only; rw [pow_succ, mul_two, pow_add, mul_one]⟩

end Monoid
end Ring

/-! ### Strongly Nilpotent Elements -/

section MonoidWithZero
variable {R : Type*} [MonoidWithZero R]

/-- An element `a` of a monoid with zero is strongly nilpotent if every `m`-sequence starting at `a`
eventually hits `0`. -/
def IsStronglyNilpotent (a : R) : Prop := ∀ f : ℕ → R, f 0 = a → Ring.IsMSequence f → ∃ n, f n = 0

/-- Definitional unfolding of `IsStronglyNilpotent`. -/
theorem isStronglyNilpotent_def (a : R) :
    IsStronglyNilpotent a = ∀ f : ℕ → R, f 0 = a → Ring.IsMSequence f → ∃ n, f n = 0 := rfl

/-- Characterization of `IsStronglyNilpotent a`: every `m`-sequence starting at `a` eventually
reaches `0`. -/
@[grind =] theorem isStronglyNilpotent_iff {a : R} :
    IsStronglyNilpotent a ↔ ∀ f : ℕ → R, f 0 = a → Ring.IsMSequence f → ∃ n, f n = 0 := Iff.rfl

/-- Zero is strongly nilpotent in any monoid with zero. -/
theorem IsStronglyNilpotent.zero : IsStronglyNilpotent (0 : R) := fun _ hf0 _ ↦ ⟨0, hf0⟩

/-- Every strongly nilpotent element is nilpotent, tested via `n ↦ a ^ (2 ^ n)`. -/
theorem IsStronglyNilpotent.isNilpotent {a : R} (ha : IsStronglyNilpotent a) : IsNilpotent a := by
  obtain ⟨n, hn⟩ := ha (fun k ↦ a ^ (2 ^ k)) (by simp) (Ring.isMSequence_pow_two_pow a)
  exact ⟨2 ^ n, hn⟩

/-- In a nontrivial monoid with zero, `1` is not strongly nilpotent. -/
theorem not_isStronglyNilpotent_one [Nontrivial R] : ¬ IsStronglyNilpotent (1 : R) :=
  fun h ↦ not_isNilpotent_one h.isNilpotent

private theorem isStronglyNilpotent_map_mulEquiv {S : Type*} [MonoidWithZero S] (e : R ≃* S)
    {a : R} (ha : IsStronglyNilpotent a) : IsStronglyNilpotent (e a) := fun f hf0 hf ↦ by
  obtain ⟨n, hn⟩ := ha (fun k ↦ e.symm (f k)) (by simp [hf0]) fun k ↦ by
    obtain ⟨y, hy⟩ := hf k
    exact ⟨e.symm y, by simp [hy]⟩
  exact ⟨n, (map_eq_zero_iff e.symm e.symm.injective).mp hn⟩

/-- Multiplicative equivalences of monoids with zero preserve and reflect strong nilpotence. -/
theorem MulEquiv.isStronglyNilpotent_iff {S : Type*} [MonoidWithZero S] (e : R ≃* S) {a : R} :
    IsStronglyNilpotent (e a) ↔ IsStronglyNilpotent a :=
  ⟨fun h ↦ e.symm_apply_apply a ▸ isStronglyNilpotent_map_mulEquiv e.symm h,
    isStronglyNilpotent_map_mulEquiv e⟩

end MonoidWithZero

section CommMonoidWithZero
variable {R : Type*} [CommMonoidWithZero R]

private theorem isMSequence_eq_pow_two_pow_mul {a : R} {f : ℕ → R} (hf0 : f 0 = a)
    (hf : Ring.IsMSequence f) : ∀ n : ℕ, ∃ c : R, f n = a ^ (2 ^ n) * c
  | 0 => ⟨1, by rw [hf0, pow_zero, pow_one, mul_one]⟩
  | n + 1 => by
    obtain ⟨c, hc⟩ := isMSequence_eq_pow_two_pow_mul hf0 hf n; obtain ⟨x, hx⟩ := hf n
    refine ⟨c * x * c, ?_⟩; rw [hx, hc, pow_succ, mul_two, pow_add]
    calc
      a ^ 2 ^ n * c * x * (a ^ 2 ^ n * c)
        = a ^ 2 ^ n * (c * x * a ^ 2 ^ n) * c := by simp only [mul_assoc]
      _ = a ^ 2 ^ n * (a ^ 2 ^ n * (c * x)) * c := by rw [mul_comm (c * x) (a ^ 2 ^ n)]
      _ = a ^ 2 ^ n * a ^ 2 ^ n * (c * x * c) := by simp only [mul_assoc]

/-- Over a commutative monoid with zero, strong nilpotence coincides with ordinary nilpotence. -/
theorem CommMonoidWithZero.isStronglyNilpotent_iff_isNilpotent {a : R} :
    IsStronglyNilpotent a ↔ IsNilpotent a := by
  refine ⟨IsStronglyNilpotent.isNilpotent, fun ⟨m, hm⟩ f hf0 hf ↦ ?_⟩
  obtain ⟨c, hc⟩ := isMSequence_eq_pow_two_pow_mul hf0 hf m
  exact ⟨m, by rw [hc, pow_eq_zero_of_le m.lt_two_pow_self.le hm, zero_mul]⟩

end CommMonoidWithZero

/-! ### Two-Sided Semiprime Ideals and the Baer–McCoy Prime Radical -/

namespace Ideal

section SemiringHelpers
variable {R : Type*} [Semiring R]

/-- The supremum `sSup s` of any family `s` of two-sided ideals is a two-sided ideal. -/
theorem isTwoSided_sSup {s : Set (Ideal R)} (hs : ∀ I ∈ s, I.IsTwoSided) :
    (sSup s).IsTwoSided := by
  let K : Ideal R :=
    { carrier := {x : R | ∀ b : R, x * b ∈ sSup s}
      zero_mem' := fun b ↦ by rw [zero_mul]; exact (sSup s).zero_mem
      add_mem' := fun hx hy b ↦ by rw [add_mul]; exact (sSup s).add_mem (hx b) (hy b)
      smul_mem' := fun r {x} hx b ↦ by
        rw [smul_eq_mul, mul_assoc]; exact (sSup s).mul_mem_left r (hx b) }
  have hle : sSup s ≤ K := sSup_le fun I hIs x hxI b ↦
    mem_sSup_of_mem hIs (@Ideal.mul_mem_right R x b _ I (hs I hIs) hxI)
  exact ⟨fun b ha ↦ hle ha b⟩

/-- A two-sided ideal `P` is two-sided prime iff `P ≠ ⊤` and `(P : Set R)ᶜ` is an `m`-system. -/
theorem isTwoSidedPrime_iff_compl_isMSystem {P : Ideal R} [h2 : P.IsTwoSided] :
    P.IsTwoSidedPrime ↔ P ≠ ⊤ ∧ Ring.IsMSystem (P : Set R)ᶜ := by
  rw [isTwoSidedPrime_iff_forall_mul_mem, Ring.isMSystem_iff]
  refine ⟨fun ⟨_, hne, hmccoy⟩ ↦ ⟨hne, fun a ha b hb ↦ ?_⟩,
    fun ⟨hne, hsys⟩ ↦ ⟨h2, hne, fun a b hab ↦ ?_⟩⟩
  · by_contra! hall
    exact (hmccoy a b fun x ↦ by by_contra hxP; exact hall x hxP).elim ha hb
  · by_contra! hnot; obtain ⟨x, hx⟩ := hsys hnot.1 hnot.2; exact hx (hab x)

/-- The complement `(P : Set R)ᶜ` of a two-sided prime ideal `P` is an `m`-system. -/
theorem IsTwoSidedPrime.isMSystem_compl (P : Ideal R) [hP : P.IsTwoSidedPrime] :
    Ring.IsMSystem (P : Set R)ᶜ := (isTwoSidedPrime_iff_compl_isMSystem.mp hP).2

/-- If `J ^ m ≤ P` for a two-sided ideal `J` and two-sided prime ideal `P`, then `J ≤ P`. -/
theorem IsTwoSidedPrime.le_of_pow_le {P J : Ideal R} [hP : P.IsTwoSidedPrime] [J.IsTwoSided] :
    ∀ {m : ℕ}, J ^ m ≤ P → J ≤ P
  | 0, hm => False.elim <| hP.ne_top <| top_unique <| by
      simpa only [Submodule.pow_zero, Ideal.one_eq_top] using hm
  | m + 1, hm => (hP.le_or_le_of_mul_le (Ideal.IsTwoSided.pow_succ (I := J) m ▸ hm)).elim id
      IsTwoSidedPrime.le_of_pow_le

end SemiringHelpers

section TwoSidedSemiprime
variable {S : Type*} [Semiring S]

/-- A left ideal `I` of `S` is two-sided semiprime if `I.IsTwoSided` and `J * J ≤ I → J ≤ I` for
every two-sided ideal `J`. -/
class IsTwoSidedSemiprime (I : Ideal S) : Prop extends I.IsTwoSided where
  /-- Two-sided semiprimality: `J * J ≤ I → J ≤ I` for every two-sided ideal `J`. -/
  le_of_sq_le : ∀ {J : Ideal S} [J.IsTwoSided], J * J ≤ I → J ≤ I

/-- Characterization of `Ideal.IsTwoSidedSemiprime I`: `I` is two-sided and `J * J ≤ I → J ≤ I`
for every two-sided ideal `J`. -/
@[grind =] theorem isTwoSidedSemiprime_iff {I : Ideal S} :
    I.IsTwoSidedSemiprime ↔ I.IsTwoSided ∧ ∀ ⦃J : Ideal S⦄ [J.IsTwoSided], J * J ≤ I → J ≤ I :=
  ⟨fun h ↦ ⟨h.toIsTwoSided, fun _ _ hsq ↦ h.le_of_sq_le hsq⟩,
    fun h ↦ @IsTwoSidedSemiprime.mk S _ I h.1 fun hsq ↦ h.2 hsq⟩

/-- McCoy's elementwise characterization of two-sided semiprime ideals: `I` is two-sided semiprime
if and only if `I.IsTwoSided` and `(∀ x : S, a * x * a ∈ I) → a ∈ I` for all `a : S`. -/
theorem isTwoSidedSemiprime_iff_forall_mul_mem {I : Ideal S} :
    I.IsTwoSidedSemiprime ↔ I.IsTwoSided ∧ ∀ a : S, (∀ x : S, a * x * a ∈ I) → a ∈ I := by
  refine ⟨fun hI ↦ ⟨hI.toIsTwoSided, fun a ha ↦ ?_⟩,
    fun ⟨h2, hmccoy⟩ ↦ @IsTwoSidedSemiprime.mk S _ I h2 fun {J} _ hJJ a haJ ↦
      hmccoy a fun x ↦ hJJ (Submodule.mul_mem_mul (J.mul_mem_right x haJ) haJ)⟩
  let J : Ideal S := Ideal.span {a} * ⊤
  have haJ : a ∈ J := mul_one a ▸ Submodule.mul_mem_mul (mem_span_singleton_self a) trivial
  have hmul : J * J ≤ I := Ideal.mul_le.mpr fun u hu v hv ↦
    Submodule.mul_induction_on hu
      (fun r hr x _ ↦ by
        obtain ⟨r', rfl⟩ := mem_span_singleton'.mp hr
        exact Submodule.mul_induction_on hv
          (fun s hs y _ ↦ by
            obtain ⟨s', rfl⟩ := mem_span_singleton'.mp hs
            have heq : r' * a * x * (s' * a * y) = r' * (a * (x * s') * a) * y := by
              simp only [mul_assoc]
            exact heq ▸ I.mul_mem_right y (I.mul_mem_left r' (ha (x * s'))))
          (fun _ _ hz hw ↦ mul_add (r' * a * x) _ _ ▸ I.add_mem hz hw))
      (fun _ _ hx hy ↦ add_mul _ _ v ▸ I.add_mem hx hy)
  exact hI.le_of_sq_le hmul haJ

/-- Every two-sided prime ideal is two-sided semiprime. -/
instance IsTwoSidedPrime.toIsTwoSidedSemiprime {P : Ideal S} [hP : P.IsTwoSidedPrime] :
    P.IsTwoSidedSemiprime where
  toIsTwoSided := hP.toIsTwoSided
  le_of_sq_le hJJ := (hP.le_or_le_of_mul_le hJJ).elim id id

/-- The top ideal `⊤` is two-sided semiprime in any semiring. -/
instance instIsTwoSidedSemiprimeTop : (⊤ : Ideal S).IsTwoSidedSemiprime where
  le_of_sq_le _ := le_top

end TwoSidedSemiprime

/-- Over a commutative semiring, two-sided semiprime ideals coincide with radical ideals. -/
theorem isTwoSidedSemiprime_iff_isRadical {S : Type*} [CommSemiring S] {I : Ideal S} :
    I.IsTwoSidedSemiprime ↔ I.IsRadical := by
  rw [isTwoSidedSemiprime_iff_forall_mul_mem, I.isRadical_iff_pow_one_lt 2 one_lt_two]
  refine ⟨fun ⟨_, hmccoy⟩ a ha ↦ hmccoy a fun x ↦ ?_,
    fun hrad ↦ ⟨inferInstance, fun a ha ↦ hrad a (by simpa only [sq, mul_one] using ha 1)⟩⟩
  have heq : a * x * a = x * a ^ 2 := by rw [mul_comm a x, mul_assoc, sq]
  exact heq ▸ I.mul_mem_left x ha

section PrimeRadical
variable {R : Type*} [Semiring R]

/-- The relative Baer–McCoy prime radical of `I`, defined as the intersection of all two-sided
prime ideals containing `I`. -/
def primeRadical (I : Ideal R) : Ideal R := sInf {P : Ideal R | P.IsTwoSidedPrime ∧ I ≤ P}

/-- Definitional unfolding of `Ideal.primeRadical`. -/
theorem primeRadical_def (I : Ideal R) :
    I.primeRadical = sInf {P : Ideal R | P.IsTwoSidedPrime ∧ I ≤ P} := rfl

/-- Membership in `I.primeRadical`: `a ∈ I.primeRadical` if and only if `a` belongs to every
two-sided prime ideal `P` containing `I`. -/
@[grind =] theorem mem_primeRadical_iff {I : Ideal R} {a : R} :
    a ∈ I.primeRadical ↔ ∀ P : Ideal R, P.IsTwoSidedPrime → I ≤ P → a ∈ P := by
  simp only [primeRadical_def, mem_sInf, Set.mem_ofPred_eq, and_imp]

/-- `I.primeRadical` is always a two-sided ideal. -/
instance instIsTwoSidedPrimeRadical (I : Ideal R) : I.primeRadical.IsTwoSided where
  mul_mem_of_left {a} b ha := mem_primeRadical_iff.mpr fun P hP hIP ↦
    @Ideal.mul_mem_right R a b _ P hP.toIsTwoSided (mem_primeRadical_iff.mp ha P hP hIP)

/-- Every ideal is contained in its Baer–McCoy prime radical (`I ≤ I.primeRadical`). -/
theorem le_primeRadical (I : Ideal R) : I ≤ I.primeRadical :=
  fun _ ha ↦ mem_primeRadical_iff.mpr fun _ _ hIP ↦ hIP ha

/-- If `P` is a two-sided prime ideal with `I ≤ P`, then `I.primeRadical ≤ P`. -/
theorem primeRadical_le_of_isTwoSidedPrime {I P : Ideal R} [hP : P.IsTwoSidedPrime] (hIP : I ≤ P) :
    I.primeRadical ≤ P := sInf_le ⟨hP, hIP⟩

/-- Monotonicity of `Ideal.primeRadical`. -/
theorem primeRadical_mono {I J : Ideal R} (hIJ : I ≤ J) : I.primeRadical ≤ J.primeRadical :=
  fun _ ha ↦ mem_primeRadical_iff.mpr fun P hP hJP ↦
    mem_primeRadical_iff.mp ha P hP (hIJ.trans hJP)

/-- The prime radical of the top ideal `⊤` is `⊤`. -/
@[simp] theorem primeRadical_top : (⊤ : Ideal R).primeRadical = ⊤ :=
  top_unique (le_primeRadical ⊤)

/-- `I.primeRadical` is always two-sided semiprime. -/
instance instIsTwoSidedSemiprimePrimeRadical (I : Ideal R) :
    I.primeRadical.IsTwoSidedSemiprime where
  le_of_sq_le hJJ := le_sInf fun _ ⟨hP, hIP⟩ ↦
    hP.toIsTwoSidedSemiprime.le_of_sq_le (hJJ.trans (sInf_le ⟨hP, hIP⟩))

private theorem exists_isTwoSidedPrime_le_disjoint_isMSystem {I : Ideal R} [hI : I.IsTwoSided]
    {S : Set R} (hS_ne : S.Nonempty) (hS : Ring.IsMSystem S) (hdisj : Disjoint S (I : Set R)) :
    ∃ P : Ideal R, P.IsTwoSidedPrime ∧ I ≤ P ∧ Disjoint S (P : Set R) := by
  let 𝒞 : Set (Ideal R) := {K : Ideal R | K.IsTwoSided ∧ I ≤ K ∧ Disjoint S (K : Set R)}
  obtain ⟨P, hIP, hm⟩ := zorn_le_nonempty₀ 𝒞
    (fun c hc hcc y hyc ↦ by
      refine ⟨sSup c, ⟨isTwoSided_sSup fun K hKc ↦ (hc hKc).1,
        (hc hyc).2.1.trans (le_sSup hyc), Set.disjoint_left.mpr fun s hsS hsSup ↦ ?_⟩,
        fun _ ↦ le_sSup⟩
      obtain ⟨K, hKc, hsK⟩ := (Submodule.mem_sSup_of_directed ⟨y, hyc⟩ hcc.directedOn).mp hsSup
      exact Set.disjoint_left.mp (hc hKc).2.2 hsS hsK)
    I ⟨hI, le_rfl, hdisj⟩
  rcases hm.prop with ⟨hP2, _, hPdisj⟩
  have : P.IsTwoSided := hP2
  have hP_ne_top : P ≠ ⊤ := by
    rintro rfl; obtain ⟨s₀, hs₀⟩ := hS_ne; exact Set.disjoint_left.mp hPdisj hs₀ trivial
  refine ⟨P, @IsTwoSidedPrime.mk R _ P hP2 hP_ne_top fun {J₁ J₂} _ _ hmul ↦ ?_, hIP, hPdisj⟩
  by_contra! hnot; rcases hnot with ⟨hJ₁, hJ₂⟩
  have hlt₁ : P < P ⊔ J₁ := lt_of_le_not_ge le_sup_left (fun hle ↦ hJ₁ (le_sup_right.trans hle))
  have hlt₂ : P < P ⊔ J₂ := lt_of_le_not_ge le_sup_left (fun hle ↦ hJ₂ (le_sup_right.trans hle))
  have hnot₁ : ¬ Disjoint S ((P ⊔ J₁ : Ideal R) : Set R) := fun hd ↦
    hlt₁.ne (hm.eq_of_le ⟨Ideal.isTwoSided_sup P J₁, hIP.trans le_sup_left, hd⟩ le_sup_left)
  have hnot₂ : ¬ Disjoint S ((P ⊔ J₂ : Ideal R) : Set R) := fun hd ↦
    hlt₂.ne (hm.eq_of_le ⟨Ideal.isTwoSided_sup P J₂, hIP.trans le_sup_left, hd⟩ le_sup_left)
  obtain ⟨s₁, hs₁S, hs₁PJ⟩ := Set.not_disjoint_iff.mp hnot₁
  obtain ⟨s₂, hs₂S, hs₂PJ⟩ := Set.not_disjoint_iff.mp hnot₂
  obtain ⟨p₁, hp₁, j₁, hj₁, rfl⟩ := Submodule.mem_sup.mp hs₁PJ
  obtain ⟨p₂, hp₂, j₂, hj₂, rfl⟩ := Submodule.mem_sup.mp hs₂PJ
  obtain ⟨x, hxS⟩ := hS.exists_mul_mul_mem hs₁S hs₂S
  have hxP : (p₁ + j₁) * x * (p₂ + j₂) ∈ P := by
    rw [add_mul, add_mul, mul_add (j₁ * x) p₂ j₂]
    exact P.add_mem (P.mul_mem_right _ (P.mul_mem_right _ hp₁))
      (P.add_mem (P.mul_mem_left (j₁ * x) hp₂) (hmul (j₁ * x) (J₁.mul_mem_right x hj₁) j₂ hj₂))
  exact Set.disjoint_left.mp hPdisj hxS hxP

/-- **Baer–McCoy Theorem (`m`-system form)**: for a two-sided ideal `I` of `R`, `a ∈ I.primeRadical`
if and only if every `m`-system containing `a` meets `I`. -/
theorem mem_primeRadical_iff_forall_isMSystem {I : Ideal R} [I.IsTwoSided] {a : R} :
    a ∈ I.primeRadical ↔ ∀ S : Set R, Ring.IsMSystem S → a ∈ S → (S ∩ I).Nonempty := by
  refine ⟨fun ha S hS haS ↦ ?_, fun h ↦ mem_primeRadical_iff.mpr fun P hP hIP ↦ ?_⟩
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hne
    obtain ⟨P, hP, hIP, hPdisj⟩ := exists_isTwoSidedPrime_le_disjoint_isMSystem ⟨a, haS⟩ hS hne
    exact Set.disjoint_left.mp hPdisj haS (mem_primeRadical_iff.mp ha P hP hIP)
  · by_contra haP
    obtain ⟨x, hxP, hxI⟩ := h (P : Set R)ᶜ (@IsTwoSidedPrime.isMSystem_compl R _ P hP) haP
    exact hxP (hIP hxI)

private noncomputable def mSequenceOutside {I : Ideal R}
    (hstep : ∀ s : R, s ∉ I → ∃ x : R, s * x * s ∉ I) (a : R) (ha : a ∉ I) :
    ℕ → {s : R // s ∉ I}
  | 0 => ⟨a, ha⟩
  | n + 1 =>
    let cur := mSequenceOutside hstep a ha n
    ⟨cur.val * Classical.choose (hstep cur.val cur.property) * cur.val,
      Classical.choose_spec (hstep cur.val cur.property)⟩

/-- **Baer–McCoy Theorem (`m`-sequence form)**: for a two-sided ideal `I` of `R`,
`a ∈ I.primeRadical` if and only if every `m`-sequence starting at `a` eventually enters `I`. -/
theorem mem_primeRadical_iff_forall_isMSequence {I : Ideal R} [I.IsTwoSided] {a : R} :
    a ∈ I.primeRadical ↔ ∀ f : ℕ → R, f 0 = a → Ring.IsMSequence f → ∃ n, f n ∈ I := by
  refine ⟨fun ha f hf0 hf ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨y, ⟨n, rfl⟩, hyI⟩ :=
      mem_primeRadical_iff_forall_isMSystem.mp ha (Set.range f) hf.isMSystem_range ⟨0, hf0⟩
    exact ⟨n, hyI⟩
  · by_contra ha_rad; rw [mem_primeRadical_iff] at ha_rad; push Not at ha_rad
    obtain ⟨P, hP, hIP, haP⟩ := ha_rad
    have hstep : ∀ s : R, s ∉ P → ∃ x : R, s * x * s ∉ P := fun s hs ↦
      (@IsTwoSidedPrime.isMSystem_compl R _ P hP).exists_mul_mul_mem hs hs
    let g := mSequenceOutside hstep a haP
    obtain ⟨n, hnI⟩ := h (fun k ↦ (g k).val) rfl
      fun n ↦ ⟨Classical.choose (hstep (g n).val (g n).property), rfl⟩
    exact (g n).property (hIP hnI)

/-- An ideal `I` of `R` is two-sided semiprime if and only if `I.primeRadical = I`. -/
theorem isTwoSidedSemiprime_iff_primeRadical_eq_self {I : Ideal R} :
    I.IsTwoSidedSemiprime ↔ I.primeRadical = I := by
  refine ⟨fun hI ↦ le_antisymm (fun a ha_rad ↦ ?_) (le_primeRadical I), fun h ↦ h ▸ inferInstance⟩
  have h2 : I.IsTwoSided := hI.toIsTwoSided
  have hmccoy := (isTwoSidedSemiprime_iff_forall_mul_mem.mp hI).2
  by_contra haI
  have hstep : ∀ s : R, s ∉ I → ∃ x : R, s * x * s ∉ I := fun s hsI ↦ by
    by_contra! hall; exact hsI (hmccoy s hall)
  let g := mSequenceOutside hstep a haI
  obtain ⟨n, hnI⟩ := mem_primeRadical_iff_forall_isMSequence.mp ha_rad (fun k ↦ (g k).val) rfl
    fun n ↦ ⟨Classical.choose (hstep (g n).val (g n).property), rfl⟩
  exact (g n).property hnI

/-- Idempotence of the relative Baer–McCoy prime radical. -/
@[simp] theorem primeRadical_idem (I : Ideal R) : I.primeRadical.primeRadical = I.primeRadical :=
  isTwoSidedSemiprime_iff_primeRadical_eq_self.mp inferInstance

end PrimeRadical

/-- Over a commutative semiring, `I.primeRadical` coincides with the usual radical `I.radical`. -/
theorem primeRadical_eq_radical {R : Type*} [CommSemiring R] (I : Ideal R) :
    I.primeRadical = I.radical := by
  rw [primeRadical_def, I.radical_eq_sInf]; congr 1; ext P
  simp only [Set.mem_ofPred_eq, isTwoSidedPrime_iff_isPrime, and_comm]

end Ideal

/-! ### Absolute Baer–McCoy Prime Radical of a Semiring -/

namespace Ring

section SemiringPrimeRadical
variable {R : Type*} [Semiring R]

variable (R) in
/-- The Baer–McCoy prime radical `(⊥ : Ideal R).primeRadical` of a unital semiring `R`. -/
def primeRadical : Ideal R := (⊥ : Ideal R).primeRadical

variable (R) in
/-- Definitional unfolding of `Ring.primeRadical`. -/
theorem primeRadical_def : Ring.primeRadical R = (⊥ : Ideal R).primeRadical := rfl

/-- Membership in `Ring.primeRadical R`: `a ∈ Ring.primeRadical R` if and only if `a` belongs to
every two-sided prime ideal of `R`. -/
@[grind =] theorem mem_primeRadical_iff {a : R} :
    a ∈ Ring.primeRadical R ↔ ∀ P : Ideal R, P.IsTwoSidedPrime → a ∈ P := by
  simp only [primeRadical_def, Ideal.mem_primeRadical_iff, bot_le, forall_const]

variable (R) in
/-- `Ring.primeRadical R` is a two-sided ideal of `R`. -/
instance instIsTwoSidedPrimeRadical : (Ring.primeRadical R).IsTwoSided :=
  inferInstanceAs (⊥ : Ideal R).primeRadical.IsTwoSided

variable (R) in
/-- `Ring.primeRadical R` is a two-sided semiprime ideal of `R`. -/
instance instIsTwoSidedSemiprimePrimeRadical : (Ring.primeRadical R).IsTwoSidedSemiprime :=
  inferInstanceAs (⊥ : Ideal R).primeRadical.IsTwoSidedSemiprime

/-- **Baer–McCoy Theorem (absolute elementwise form)**: `a ∈ Ring.primeRadical R` if and only if
`IsStronglyNilpotent a`. -/
theorem mem_primeRadical_iff_isStronglyNilpotent {a : R} :
    a ∈ Ring.primeRadical R ↔ IsStronglyNilpotent a := by
  simp only [Ring.primeRadical_def, Ideal.mem_primeRadical_iff_forall_isMSequence, Ideal.mem_bot,
    isStronglyNilpotent_iff]

/-- Every two-sided semiprime ideal of `R` contains `Ring.primeRadical R`. -/
theorem primeRadical_le_of_isTwoSidedSemiprime {I : Ideal R} [I.IsTwoSidedSemiprime] :
    Ring.primeRadical R ≤ I :=
  primeRadical_def R ▸ (Ideal.primeRadical_mono (bot_le : (⊥ : Ideal R) ≤ I)).trans_eq
    (Ideal.isTwoSidedSemiprime_iff_primeRadical_eq_self.mp inferInstance)

/-- Every nilpotent two-sided ideal of `R` is contained in `Ring.primeRadical R`. -/
theorem le_primeRadical_of_isNilpotent {J : Ideal R} [J.IsTwoSided] (hJ : IsNilpotent J) :
    J ≤ Ring.primeRadical R := by
  obtain ⟨m, hm⟩ := hJ; refine fun a ha ↦ mem_primeRadical_iff.mpr fun P hP ↦ ?_
  have hbot : J ^ m ≤ P := by rw [hm, Ideal.zero_eq_bot]; exact bot_le
  exact (@Ideal.IsTwoSidedPrime.le_of_pow_le R _ P J hP _ m hbot) ha

end SemiringPrimeRadical

/-- Over a commutative semiring, `Ring.primeRadical R = nilradical R`. -/
theorem primeRadical_eq_nilradical (R : Type*) [CommSemiring R] :
    Ring.primeRadical R = nilradical R := by
  ext a; rw [Ring.mem_primeRadical_iff_isStronglyNilpotent,
    CommMonoidWithZero.isStronglyNilpotent_iff_isNilpotent, mem_nilradical]

end Ring

/-! ### `[Nontrivial]` Witnesses on `ℤ` and `ZMod 4` -/

section Witnesses

/-- The Baer–McCoy prime radical of `ℤ` is `⊥`. -/
theorem Ring.primeRadical_int : Ring.primeRadical ℤ = ⊥ := by
  rw [Ring.primeRadical_eq_nilradical, nilradical_eq_zero, Ideal.zero_eq_bot]

/-- `(2 : ZMod 4)` is a nonzero strongly nilpotent element of `ZMod 4`. -/
theorem isStronglyNilpotent_two_zmod_four : IsStronglyNilpotent (2 : ZMod 4) :=
  CommMonoidWithZero.isStronglyNilpotent_iff_isNilpotent.mpr ⟨2, by decide⟩

/-- `(1 : ZMod 4)` is not strongly nilpotent in `ZMod 4`. -/
theorem not_isStronglyNilpotent_one_zmod_four : ¬ IsStronglyNilpotent (1 : ZMod 4) := by
  have : Fact (1 < 4) := ⟨by decide⟩; exact not_isStronglyNilpotent_one

/-- Positive and negative `[Nontrivial]` witnesses for `IsStronglyNilpotent` on `ZMod 4`. -/
theorem exists_isStronglyNilpotent_and_not_isStronglyNilpotent_zmod_four :
    (∃ a : ZMod 4, a ≠ 0 ∧ IsStronglyNilpotent a) ∧ ∃ b : ZMod 4, ¬ IsStronglyNilpotent b :=
  ⟨⟨2, by decide, isStronglyNilpotent_two_zmod_four⟩, ⟨1, not_isStronglyNilpotent_one_zmod_four⟩⟩

/-- The Baer–McCoy prime radical of `ZMod 4` is `Ideal.span {(2 : ZMod 4)}`. -/
theorem Ring.primeRadical_zmod_four :
    Ring.primeRadical (ZMod 4) = Ideal.span {(2 : ZMod 4)} := by
  have : Fact (1 < 4) := ⟨by decide⟩
  have hcases : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rw [Ring.primeRadical_eq_nilradical]; ext x; rw [mem_nilradical, Ideal.mem_span_singleton']
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨2, ?_⟩⟩
  · rcases hcases x with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact False.elim (not_isNilpotent_one hx)
    · exact ⟨1, by decide⟩
    · exact False.elim ((isUnit_iff_exists_inv.mpr ⟨3, by decide⟩).not_isNilpotent hx)
  · rw [← hc, mul_pow, show (2 : ZMod 4) ^ 2 = 0 by decide, mul_zero]

/-- The Baer–McCoy prime radical of `ZMod 4` is nonzero (`≠ ⊥`). -/
theorem Ring.primeRadical_zmod_four_ne_bot : Ring.primeRadical (ZMod 4) ≠ ⊥ := by
  rw [Ring.primeRadical_zmod_four]
  intro hbot
  have h2 : (2 : ZMod 4) = 0 :=
    Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self (2 : ZMod 4))
  exact absurd h2 (by decide)

/-- Negative `[Nontrivial]` witness: `{(2 : ℤ)}` is not an `m`-system in `ℤ`. -/
theorem Ring.not_isMSystem_singleton_two_int : ¬ Ring.IsMSystem ({(2 : ℤ)} : Set ℤ) := by
  rw [Ring.isMSystem_iff]; push Not
  exact ⟨2, rfl, 2, rfl, fun x hx ↦ by rw [Set.mem_singleton_iff] at hx; omega⟩

/-- Positive and negative `[Nontrivial]` witnesses for `Ring.IsMSystem` on `ℤ`. -/
theorem Ring.exists_isMSystem_and_not_isMSystem_int :
    (∃ S : Set ℤ, S.Nonempty ∧ Ring.IsMSystem S) ∧ ∃ T : Set ℤ, T.Nonempty ∧ ¬ Ring.IsMSystem T :=
  ⟨⟨{1}, Set.singleton_nonempty 1, Ring.isMSystem_singleton_one⟩,
    ⟨{2}, Set.singleton_nonempty 2, Ring.not_isMSystem_singleton_two_int⟩⟩

/-- Negative `[Nontrivial]` witness: `n ↦ (2 : ℤ)` is not an `m`-sequence. -/
theorem Ring.not_isMSequence_const_two_int : ¬ Ring.IsMSequence (fun _ : ℕ ↦ (2 : ℤ)) := by
  rw [Ring.isMSequence_iff]; push Not; exact ⟨0, fun x hx ↦ by omega⟩

/-- Positive and negative `[Nontrivial]` witnesses for `Ring.IsMSequence` on `ℤ`. -/
theorem Ring.exists_isMSequence_and_not_isMSequence_int :
    (∃ f : ℕ → ℤ, Ring.IsMSequence f) ∧ ∃ g : ℕ → ℤ, ¬ Ring.IsMSequence g :=
  ⟨⟨fun n ↦ (2 : ℤ) ^ (2 ^ n), Ring.isMSequence_pow_two_pow 2⟩,
    ⟨fun _ ↦ 2, Ring.not_isMSequence_const_two_int⟩⟩

/-- Positive and negative `[Nontrivial]` witnesses for `Ideal.IsTwoSidedSemiprime` on `ℤ`. -/
theorem Ideal.exists_isTwoSidedSemiprime_and_not_isTwoSidedSemiprime_int :
    (∃ I : Ideal ℤ, I ≠ ⊤ ∧ I.IsTwoSidedSemiprime) ∧ ∃ J : Ideal ℤ, ¬ J.IsTwoSidedSemiprime := by
  refine ⟨⟨⊥, bot_ne_top, Ideal.isTwoSidedSemiprime_iff_isRadical.mpr Ideal.isRadical_bot⟩,
    ⟨Ideal.span {(4 : ℤ)}, fun hJ ↦ ?_⟩⟩
  have h2 : (2 : ℤ) ∈ Ideal.span {(4 : ℤ)} :=
    (Ideal.isTwoSidedSemiprime_iff_forall_mul_mem.mp hJ).2 2 fun x ↦
      Ideal.mem_span_singleton.mpr ⟨x, by ring⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h2; omega

end Witnesses

end
