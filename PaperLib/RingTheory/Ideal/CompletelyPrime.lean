module

public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Jacobson.Ideal

import Mathlib.Data.Nat.Prime.Int

/-!
# Completely Prime Left Ideals and Left Radicals

This module develops Reyes' and Alon--Paran's notion of completely prime left ideals over
noncommutative associative semirings and rings, together with the left radical closure operator:

* A left ideal `P : Ideal R` of a semiring `R` is *completely prime* (`Ideal.IsCompletelyPrimeLeft`)
  if `P ≠ ⊤` and whenever `b : R` belongs to the idealizer `{b | ∀ p ∈ P, p * b ∈ P}` and
  `a * b ∈ P`, we have `a ∈ P ∨ b ∈ P`.
* Every maximal left ideal is completely prime
  (`Ideal.IsMaximal.isCompletelyPrimeLeft`), over commutative semirings complete left primality
  coincides with `Ideal.IsPrime` (`Ideal.isCompletelyPrimeLeft_iff_isPrime`), for two-sided ideals
  over a ring it coincides with `TwoSidedIdeal.IsCompletelyPrime`
  (`Ideal.isCompletelyPrimeLeft_iff_toTwoSided_isCompletelyPrime`), and contraction along any
  central homomorphism out of a commutative semiring yields a prime ideal
  (`Ideal.isPrime_comap_of_isCompletelyPrimeLeft`).
* The left radical `Ideal.leftRadical I` is the intersection of all completely prime left ideals
  containing `I`. Over any ring it lies inside `I.jacobson` (`Ideal.leftRadical_le_jacobson`), and
  over any commutative semiring it coincides with `I.radical` (`Ideal.leftRadical_eq_radical`).
* Explicit noncommutative matrix witnesses in `Matrix (Fin 2) (Fin 2) ℚ` and arithmetic witnesses
  in `ℤ` verify that maximal left ideals need not be elementwise prime and that without a
  two-sidedness hypothesis `a ^ n ∈ I` does not force `a ∈ I.leftRadical`.

## Main declarations

* `Ideal.IsCompletelyPrimeLeft`, `Ideal.isCompletelyPrimeLeft_iff`,
  `Ideal.not_isCompletelyPrimeLeft_top`: completely prime left ideals via the right idealizer.
* `Ideal.IsMaximal.isCompletelyPrimeLeft`, `Ideal.IsMaximal.instIsCompletelyPrimeLeft`,
  `Ideal.isCompletelyPrimeLeft_iff_isPrime`,
  `Ideal.isCompletelyPrimeLeft_iff_toTwoSided_isCompletelyPrime`,
  `Ideal.IsCompletelyPrimeLeft.mem_of_pow_mem_of_isTwoSided`,
  `Ideal.isPrime_comap_of_isCompletelyPrimeLeft`,
  `Ideal.comap_isCompletelyPrimeLeft_iff_of_surjective`,
  `Ideal.map_ringEquiv_isCompletelyPrimeLeft_iff`: maximality, specialization, central contraction,
  and isomorphism bridges.
* `Ideal.leftRadical`, `Ideal.leftRadical_def`, `Ideal.mem_leftRadical_iff`,
  `Ideal.le_leftRadical`, `Ideal.leftRadical_mono`, `Ideal.leftRadical_idem`,
  `Ideal.leftRadical_top`, `Ideal.leftRadical_eq_top_iff`,
  `Ideal.IsCompletelyPrimeLeft.leftRadical_eq_self`, `Ideal.leftRadical_le_jacobson`,
  `Ideal.leftRadical_eq_radical`: the left radical closure operator and bridges to `Ideal.jacobson`
  and `Ideal.radical`.
* `Ideal.colZeroLeftIdeal`, `Ideal.isMaximal_colZeroLeftIdeal`,
  `Ideal.isCompletelyPrimeLeft_colZeroLeftIdeal`, `Ideal.not_pairwise_prime_colZeroLeftIdeal`,
  `Ideal.single_zero_one_sq_eq_zero_and_notMem_leftRadical`,
  `Ideal.not_isCompletelyPrimeLeft_span_four_int`, `Ideal.leftRadical_span_four_int`:
  noncommutative matrix and arithmetic separating witnesses.

## References

* Masood Aryapoor, *Hilbert's Nullstellensatz over quaternions*, arXiv:2312.10799 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Ideal

/-! ### Completely prime left ideals -/

section Semiring

variable {R : Type*} [Semiring R]

/-- A left ideal `P : Ideal R` of a semiring `R` is *completely prime* (in the one-sided sense of
Reyes and Alon--Paran) if `P ≠ ⊤` and whenever `b` lies in the right idealizer `{b | ∀ p ∈ P,
p * b ∈ P}` and `a * b ∈ P`, we have `a ∈ P` or `b ∈ P`. -/
class IsCompletelyPrimeLeft (P : Ideal R) : Prop where
  /-- A completely prime left ideal is proper. -/
  ne_top' : P ≠ ⊤
  /-- One-sided primality restricted to the right idealizer of `P`. -/
  mem_or_mem_of_rightMul' : ∀ {a b : R}, (∀ p ∈ P, p * b ∈ P) → a * b ∈ P → a ∈ P ∨ b ∈ P

/-- Equivalence characterization of `Ideal.IsCompletelyPrimeLeft`. -/
@[grind =]
theorem isCompletelyPrimeLeft_iff {P : Ideal R} :
    P.IsCompletelyPrimeLeft ↔
      P ≠ ⊤ ∧ ∀ ⦃a b : R⦄, (∀ p ∈ P, p * b ∈ P) → a * b ∈ P → a ∈ P ∨ b ∈ P :=
  ⟨fun h ↦ ⟨h.ne_top', @h.mem_or_mem_of_rightMul'⟩, fun h ↦ ⟨h.1, @h.2⟩⟩

/-- A completely prime left ideal is proper (`P ≠ ⊤`). -/
theorem IsCompletelyPrimeLeft.ne_top {P : Ideal R} (hP : P.IsCompletelyPrimeLeft) : P ≠ ⊤ :=
  hP.ne_top'

/-- If `P` is a completely prime left ideal, `b` stabilizes `P` on the right (`∀ p ∈ P, p * b ∈ P`),
and `a * b ∈ P`, then `a ∈ P` or `b ∈ P`. -/
theorem IsCompletelyPrimeLeft.mem_or_mem_of_rightMul {P : Ideal R} (hP : P.IsCompletelyPrimeLeft)
    {a b : R} (hb : ∀ p ∈ P, p * b ∈ P) (hab : a * b ∈ P) : a ∈ P ∨ b ∈ P :=
  hP.mem_or_mem_of_rightMul' hb hab

/-- The unit ideal `⊤` is never a completely prime left ideal. -/
@[simp]
theorem not_isCompletelyPrimeLeft_top : ¬ (⊤ : Ideal R).IsCompletelyPrimeLeft :=
  fun h ↦ h.ne_top rfl

/-- Every maximal left ideal `P` of a semiring `R` is a completely prime left ideal. -/
theorem IsMaximal.isCompletelyPrimeLeft {P : Ideal R} (hP : P.IsMaximal) :
    P.IsCompletelyPrimeLeft where
  ne_top' := hP.ne_top
  mem_or_mem_of_rightMul' {a b} hb hab := by
    by_cases hbP : b ∈ P
    · exact Or.inr hbP
    · left
      let Q : Ideal R :=
        { carrier := {x : R | x * b ∈ P}
          zero_mem' := by simp
          add_mem' := fun hx hy ↦ by simpa [add_mul] using P.add_mem hx hy
          smul_mem' := fun r x hx ↦ by
            simpa [smul_eq_mul, mul_assoc] using P.mul_mem_left r hx }
      have hPQ : P ≤ Q := fun p hp ↦ hb p hp
      have hQne : Q ≠ ⊤ := by
        intro hQ
        have h1 : (1 : R) ∈ Q := hQ ▸ Submodule.mem_top
        exact hbP (by simpa [Q] using h1)
      have hQP : Q = P := (hP.eq_of_le hQne hPQ).symm
      exact hQP ▸ hab

/-- Every maximal left ideal is automatically a completely prime left ideal. -/
instance (priority := 100) IsMaximal.instIsCompletelyPrimeLeft {P : Ideal R} [hP : P.IsMaximal] :
    P.IsCompletelyPrimeLeft :=
  hP.isCompletelyPrimeLeft

/-- Contracting a completely prime left ideal along a homomorphism `f : C →+* R` from a
commutative semiring `C` whose image is central in `R` produces a prime ideal of `C`. -/
theorem isPrime_comap_of_isCompletelyPrimeLeft {C : Type*} [CommSemiring C] (f : C →+* R)
    (hf : ∀ c : C, ∀ r : R, f c * r = r * f c) {P : Ideal R} (hP : P.IsCompletelyPrimeLeft) :
    (P.comap f).IsPrime := by
  refine ⟨fun htop ↦ hP.ne_top ?_, fun {x y} hxy ↦ ?_⟩
  · have h1 : (1 : C) ∈ P.comap f := htop ▸ Submodule.mem_top
    rw [mem_comap, map_one] at h1
    exact (eq_top_iff_one P).mpr h1
  · rw [mem_comap, map_mul] at hxy
    have hy : ∀ p ∈ P, p * f y ∈ P := fun p hp ↦ by
      rw [← hf y p]
      exact P.mul_mem_left (f y) hp
    exact (hP.mem_or_mem_of_rightMul hy hxy).imp mem_comap.mpr mem_comap.mpr

/-- Pulling back a left ideal along a surjective ring homomorphism preserves and reflects complete
left primality. -/
theorem comap_isCompletelyPrimeLeft_iff_of_surjective {S : Type*} [Semiring S] (f : R →+* S)
    (hf : Function.Surjective f) {Q : Ideal S} :
    (Q.comap f).IsCompletelyPrimeLeft ↔ Q.IsCompletelyPrimeLeft := by
  rw [isCompletelyPrimeLeft_iff, isCompletelyPrimeLeft_iff]
  have htop : Q.comap f ≠ ⊤ ↔ Q ≠ ⊤ := by
    rw [ne_top_iff_one, ne_top_iff_one, mem_comap, map_one]
  refine and_congr htop ⟨fun h a' b' hb' hab' ↦ ?_, fun h a b hb hab ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hf a'
    obtain ⟨b, rfl⟩ := hf b'
    have hb : ∀ p ∈ Q.comap f, p * b ∈ Q.comap f := fun p hp ↦ by
      rw [mem_comap, map_mul]
      exact hb' (f p) hp
    exact (h hb (by simpa [mem_comap, map_mul] using hab')).imp id id
  · have hb' : ∀ q ∈ Q, q * f b ∈ Q := fun q hq ↦ by
      obtain ⟨p, rfl⟩ := hf q
      simpa [mem_comap, map_mul] using hb p hq
    exact h hb' (by simpa [mem_comap, map_mul] using hab)

/-- Pushing forward a left ideal along a ring equivalence preserves and reflects complete left
primality. -/
theorem map_ringEquiv_isCompletelyPrimeLeft_iff {S : Type*} [Semiring S] (e : R ≃+* S)
    {P : Ideal R} :
    (P.map e.toRingHom).IsCompletelyPrimeLeft ↔ P.IsCompletelyPrimeLeft := by
  have heq : (P.map e.toRingHom).comap e.toRingHom = P := by
    ext x
    rw [mem_comap]
    refine ⟨fun hx ↦ ?_, fun hx ↦ mem_map_of_mem e.toRingHom hx⟩
    obtain ⟨y, hy, hyx⟩ := (mem_map_iff_of_surjective e.toRingHom e.surjective).mp hx
    exact e.injective hyx.symm ▸ hy
  rw [← comap_isCompletelyPrimeLeft_iff_of_surjective e.toRingHom e.surjective, heq]

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Over a commutative semiring `R`, completely prime left ideals coincide with prime ideals. -/
theorem isCompletelyPrimeLeft_iff_isPrime {P : Ideal R} : P.IsCompletelyPrimeLeft ↔ P.IsPrime := by
  rw [isCompletelyPrimeLeft_iff, isPrime_iff]
  refine and_congr_right fun _ ↦ ⟨fun h a b hab ↦ h (fun p hp ↦ ?_) hab, fun h a b _ hab ↦ h hab⟩
  rw [mul_comm]
  exact P.mul_mem_left b hp

end CommSemiring

section TwoSided

variable {R : Type*} [Ring R]

/-- A two-sided ideal `P : Ideal R` of a ring `R` is a completely prime left ideal if and only if
the corresponding `TwoSidedIdeal R` is completely prime. -/
theorem isCompletelyPrimeLeft_iff_toTwoSided_isCompletelyPrime {P : Ideal R} [P.IsTwoSided] :
    P.IsCompletelyPrimeLeft ↔ P.toTwoSided.IsCompletelyPrime := by
  rw [isCompletelyPrimeLeft_iff, TwoSidedIdeal.isCompletelyPrime_iff]
  have htop : P ≠ ⊤ ↔ P.toTwoSided ≠ ⊤ := not_congr <| by
    rw [eq_top_iff_one, ← mem_toTwoSided, P.toTwoSided.one_mem_iff]
  refine and_congr htop ⟨fun h a b hab ↦ ?_, fun h a b _ hab ↦ ?_⟩
  · simpa [mem_toTwoSided] using h (fun p hp ↦ P.mul_mem_right b hp) (mem_toTwoSided.mp hab)
  · simpa [mem_toTwoSided] using h (mem_toTwoSided.mpr hab)

/-- If `P` is a two-sided completely prime left ideal of a ring `R` and `a ^ n ∈ P` for some
`n ≠ 0`, then `a ∈ P`. -/
theorem IsCompletelyPrimeLeft.mem_of_pow_mem_of_isTwoSided {P : Ideal R} [P.IsTwoSided]
    (hP : P.IsCompletelyPrimeLeft) {a : R} {n : ℕ} (hn : n ≠ 0) (ha : a ^ n ∈ P) : a ∈ P := by
  induction n with
  | zero => contradiction
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simpa using ha
    · rw [pow_succ] at ha
      rcases hP.mem_or_mem_of_rightMul (fun p hp ↦ P.mul_mem_right a hp) ha with ha_k | ha_1
      · exact ih hk ha_k
      · exact ha_1

end TwoSided

/-! ### Left radicals and right-power sums -/

section LeftRadical

variable {R : Type*} [Semiring R]

/-- The *left radical* `I.leftRadical` of a left ideal `I : Ideal R` is the intersection of all
completely prime left ideals of `R` containing `I`. -/
def leftRadical (I : Ideal R) : Ideal R :=
  sInf {P : Ideal R | I ≤ P ∧ P.IsCompletelyPrimeLeft}

/-- Definitional expansion of `Ideal.leftRadical`. -/
theorem leftRadical_def (I : Ideal R) :
    I.leftRadical = sInf {P : Ideal R | I ≤ P ∧ P.IsCompletelyPrimeLeft} :=
  rfl

/-- An element `x : R` belongs to `I.leftRadical` iff `x ∈ P` for every completely prime left
ideal `P ≥ I`. -/
@[simp, grind =]
theorem mem_leftRadical_iff {I : Ideal R} {x : R} :
    x ∈ I.leftRadical ↔ ∀ P : Ideal R, I ≤ P → P.IsCompletelyPrimeLeft → x ∈ P := by
  simp only [leftRadical_def, mem_sInf, Set.mem_ofPred_eq, and_imp]

/-- Every left ideal is contained in its left radical. -/
theorem le_leftRadical (I : Ideal R) : I ≤ I.leftRadical :=
  fun _ hx ↦ mem_leftRadical_iff.mpr fun _ hIP _ ↦ hIP hx

/-- `Ideal.leftRadical` is monotone on left ideals. -/
theorem leftRadical_mono {I J : Ideal R} (h : I ≤ J) : I.leftRadical ≤ J.leftRadical :=
  fun _ hx ↦ mem_leftRadical_iff.mpr fun P hJP hP ↦ mem_leftRadical_iff.mp hx P (h.trans hJP) hP

/-- Taking the left radical is idempotent. -/
@[simp, grind =]
theorem leftRadical_idem (I : Ideal R) : I.leftRadical.leftRadical = I.leftRadical := by
  refine le_antisymm ?_ (le_leftRadical _)
  intro x hx
  refine mem_leftRadical_iff.mpr fun P hIP hP ↦ ?_
  have hradP : I.leftRadical ≤ P := fun y hy ↦ mem_leftRadical_iff.mp hy P hIP hP
  exact mem_leftRadical_iff.mp hx P hradP hP

/-- The left radical of `⊤` is `⊤`. -/
@[simp]
theorem leftRadical_top : (⊤ : Ideal R).leftRadical = ⊤ :=
  eq_top_iff.mpr (le_leftRadical ⊤)

/-- The left radical of `I` equals `⊤` if and only if `I = ⊤`. -/
@[simp]
theorem leftRadical_eq_top_iff {I : Ideal R} : I.leftRadical = ⊤ ↔ I = ⊤ := by
  refine ⟨fun htop ↦ ?_, fun htop ↦ by rw [htop, leftRadical_top]⟩
  by_contra hne
  obtain ⟨M, hM, hIM⟩ := exists_le_maximal I hne
  have hMrad : I.leftRadical ≤ M := sInf_le ⟨hIM, hM.isCompletelyPrimeLeft⟩
  exact hM.ne_top (top_unique (htop ▸ hMrad))

/-- Every completely prime left ideal equals its own left radical. -/
theorem IsCompletelyPrimeLeft.leftRadical_eq_self {P : Ideal R} (hP : P.IsCompletelyPrimeLeft) :
    P.leftRadical = P :=
  le_antisymm (sInf_le ⟨le_rfl, hP⟩) (le_leftRadical P)

end LeftRadical

section JacobsonAndComm

/-- Over any ring `R`, `I.leftRadical` is contained in `I.jacobson`. -/
theorem leftRadical_le_jacobson {R : Type*} [Ring R] (I : Ideal R) :
    I.leftRadical ≤ I.jacobson :=
  sInf_le_sInf fun _ ⟨hIM, hM⟩ ↦ ⟨hIM, hM.isCompletelyPrimeLeft⟩

/-- Over any commutative semiring `R`, `I.leftRadical` coincides with `I.radical`. -/
@[simp]
theorem leftRadical_eq_radical {R : Type*} [CommSemiring R] (I : Ideal R) :
    I.leftRadical = I.radical := by
  rw [leftRadical_def, radical_eq_sInf]
  congr 1
  ext P
  simp [isCompletelyPrimeLeft_iff_isPrime]

end JacobsonAndComm

/-! ### Noncommutative matrix and arithmetic separating witnesses -/

section Witnesses

/-- In `Matrix (Fin 2) (Fin 2) ℚ`, the left ideal of matrices whose column `c` vanishes. -/
def colZeroLeftIdeal (c : Fin 2) : Ideal (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {A | A 0 c = 0 ∧ A 1 c = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  smul_mem' B A hA := ⟨by simp [smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2],
    by simp [smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2]⟩

/-- Membership criterion for `Ideal.colZeroLeftIdeal c`. -/
@[simp, grind =]
theorem mem_colZeroLeftIdeal_iff (c : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℚ) :
    A ∈ colZeroLeftIdeal c ↔ A 0 c = 0 ∧ A 1 c = 0 :=
  Iff.rfl

private lemma colZeroLeftIdeal_elim {c r : Fin 2} {B : Matrix (Fin 2) (Fin 2) ℚ}
    (hB : B r c ≠ 0) :
    1 - Matrix.single c r (B r c)⁻¹ * B ∈ colZeroLeftIdeal c := by
  rw [mem_colZeroLeftIdeal_iff]
  fin_cases c <;> fin_cases r <;>
    simp_all [Matrix.mul_apply, Matrix.single_apply]

/-- In `Matrix (Fin 2) (Fin 2) ℚ`, each column-vanishing left ideal `colZeroLeftIdeal c` is
maximal. -/
theorem isMaximal_colZeroLeftIdeal (c : Fin 2) : (colZeroLeftIdeal c).IsMaximal := by
  rw [isMaximal_iff]
  refine ⟨?_, fun J B hPJ hBP hBJ ↦ ?_⟩
  · rw [mem_colZeroLeftIdeal_iff]
    fin_cases c <;> decide
  · rw [mem_colZeroLeftIdeal_iff] at hBP
    by_cases h0 : B 0 c = 0
    · have h1 : B 1 c ≠ 0 := fun h1' ↦ hBP ⟨h0, h1'⟩
      let L : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single c (1 : Fin 2) (B 1 c)⁻¹
      have hsub : 1 - L * B ∈ J := hPJ (colZeroLeftIdeal_elim h1)
      have hmul : L * B ∈ J := J.mul_mem_left L hBJ
      simpa using J.add_mem hsub hmul
    · let L : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single c (0 : Fin 2) (B 0 c)⁻¹
      have hsub : 1 - L * B ∈ J := hPJ (colZeroLeftIdeal_elim h0)
      have hmul : L * B ∈ J := J.mul_mem_left L hBJ
      simpa using J.add_mem hsub hmul

/-- Each column-vanishing left ideal in `Matrix (Fin 2) (Fin 2) ℚ` is a completely prime left
ideal. -/
theorem isCompletelyPrimeLeft_colZeroLeftIdeal (c : Fin 2) :
    (colZeroLeftIdeal c).IsCompletelyPrimeLeft :=
  (isMaximal_colZeroLeftIdeal c).isCompletelyPrimeLeft

/-- Separating witness: the maximal (hence completely prime) left ideal `colZeroLeftIdeal 0` in
`Matrix (Fin 2) (Fin 2) ℚ` is not elementwise prime (`E₀₀ * E₁₀ = 0 ∈ P` while `E₀₀, E₁₀ ∉ P`). -/
theorem not_pairwise_prime_colZeroLeftIdeal :
    ∃ a b : Matrix (Fin 2) (Fin 2) ℚ,
      a * b ∈ colZeroLeftIdeal 0 ∧ a ∉ colZeroLeftIdeal 0 ∧ b ∉ colZeroLeftIdeal 0 := by
  refine ⟨Matrix.single 0 0 1, Matrix.single 1 0 1, ?_, ?_, ?_⟩
  · rw [mem_colZeroLeftIdeal_iff]
    simp [Matrix.mul_apply, Matrix.single_apply]
  · simp [mem_colZeroLeftIdeal_iff]
  · simp [mem_colZeroLeftIdeal_iff]

/-- Sharpness witness: in `Matrix (Fin 2) (Fin 2) ℚ`, the nilpotent matrix `E₀₁` satisfies
`E₀₁ ^ 2 = 0`, yet `E₀₁ ∉ (⊥).leftRadical`. Thus two-sidedness cannot be dropped from
`Ideal.IsCompletelyPrimeLeft.mem_of_pow_mem_of_isTwoSided`. -/
theorem single_zero_one_sq_eq_zero_and_notMem_leftRadical :
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) ^ 2 = 0 ∧
      (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) ∉
        (⊥ : Ideal (Matrix (Fin 2) (Fin 2) ℚ)).leftRadical := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Matrix.single_apply]
  · intro hmem
    have h1 := mem_leftRadical_iff.mp hmem (colZeroLeftIdeal 1) bot_le
      (isCompletelyPrimeLeft_colZeroLeftIdeal 1)
    rw [mem_colZeroLeftIdeal_iff] at h1
    simp at h1

/-- Arithmetic separation witness on `ℤ`: `(4)` is not a completely prime left ideal. -/
theorem not_isCompletelyPrimeLeft_span_four_int :
    ¬ (span {(4 : ℤ)}).IsCompletelyPrimeLeft := by
  rw [isCompletelyPrimeLeft_iff_isPrime]
  intro hP
  have h22 : (2 : ℤ) * 2 ∈ span {(4 : ℤ)} := mem_span_singleton.mpr ⟨1, by norm_num⟩
  rcases hP.mem_or_mem h22 with h2 | h2 <;>
    exact absurd (mem_span_singleton.mp h2) (by rintro ⟨k, hk⟩; omega)

/-- Arithmetic computation witness on `ℤ`: `(4).leftRadical = (2)`. -/
theorem leftRadical_span_four_int :
    (span {(4 : ℤ)}).leftRadical = span {(2 : ℤ)} := by
  rw [leftRadical_eq_radical]
  refine le_antisymm ?_ ?_
  · rw [← leftRadical_eq_radical]
    refine sInf_le ⟨span_singleton_le_span_singleton.mpr ⟨2, by norm_num⟩, ?_⟩
    rw [isCompletelyPrimeLeft_iff_isPrime, span_singleton_prime (by decide)]
    exact Int.prime_two
  · rw [span_singleton_le_iff_mem, mem_radical_iff]
    exact ⟨2, mem_span_singleton.mpr ⟨1, by norm_num⟩⟩

end Witnesses

end Ideal
