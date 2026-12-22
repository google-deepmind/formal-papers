module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.NormNum.Prime

/-!
# Artin's Primitive Root Conjecture, Local Progression Obstructions, and Admissible Progressions

This module formalizes the foundational theory of primitive roots modulo primes and Artin's
primitive root conjecture (1927) under standard Lean axioms, together with the local congruence
and quadratic-reciprocity obstructions and Chinese Remainder constructions of admissible
progressions for Heath-Brown's theorem on prime triples (1986).

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- Unit-group, prime-divisor, and quadratic-residue characterizations (`namespace ZMod`):
  `ZMod.orderOf_eq_sub_one_iff_exists_units`, `ZMod.orderOf_intCast_eq_sub_one_tfae`,
  `ZMod.orderOf_intCast_eq_sub_one_iff`, `ZMod.orderOf_intCast_eq_sub_one_iff_exists_units`,
  `ZMod.orderOf_dvd_half_sub_one_of_isSquare`, `ZMod.orderOf_ne_sub_one_of_isSquare`,
  `ZMod.setOf_prime_orderOf_neg_one_eq`.
- Artin primitive-root bases, canonical open conjecture, and unconditional necessity
  (`namespace Int`):
  `Int.IsArtinPrimitiveRoot`, `Int.isArtinPrimitiveRoot_def`, `Int.isArtinPrimitiveRoot_iff`,
  `Int.isArtinPrimitiveRoot_iff_forall_exists_gt`, `Int.isArtinPrimitiveRoot_iff_frequently`,
  `Int.IsArtinPrimitiveRoot.exists_prime_gt`, `Int.ArtinPrimitiveRootConjecture`,
  `Int.artinPrimitiveRootConjecture_def`, `Int.artinPrimitiveRootConjecture_iff`,
  `Int.ArtinPrimitiveRootConjecture.isArtinPrimitiveRoot`,
  `Int.ArtinPrimitiveRootConjecture.isArtinPrimitiveRoot_prime`,
  `Int.setOf_prime_orderOf_neg_one_eq`, `Int.not_isArtinPrimitiveRoot_neg_one`,
  `Int.orderOf_zmod_ne_sub_one_of_isSquare`,
  `Int.setOf_prime_orderOf_eq_sub_one_subset_two_of_isSquare`,
  `Int.not_isArtinPrimitiveRoot_of_isSquare`, `Int.not_isArtinPrimitiveRoot_zero`,
  `Int.not_isArtinPrimitiveRoot_one`,
  `Int.ArtinPrimitiveRootConjecture.isArtinPrimitiveRoot_iff`.
- Dual fixed-prime infinitude via Dirichlet's theorem (`namespace Nat`):
  `Nat.infinite_prime_primitiveRoot_mod_of_prime`.
- Local progression obstructions and quadratic-reciprocity sharpness witness (`namespace Nat`):
  `Nat.finite_prime_modEq_zero_primitiveRoot`,
  `Nat.finite_prime_modEq_primitiveRoot_of_not_coprime`,
  `Nat.jacobiSym_two_eq_of_modEq`, `Nat.jacobiSym_prime_eq_of_modEq`,
  `Nat.setOf_prime_modEq_primitiveRoot_eq_empty_of_jacobiSym_eq_one`,
  `Nat.setOf_prime_modEq_primitiveRoot_three_five_seven_eq_empty`,
  `Nat.heathBrown_jacobi_obstruction_three_five_seven`.
- Admissible Heath-Brown progressions and conditional consequences (`namespace Nat`):
  `Nat.exists_heathBrown_progression_of_three_primes`,
  `Nat.heathBrown_progression_five_thirteen_seventeen`,
  `Nat.HeathBrownThreePrimesProperty`, `Nat.heathBrownThreePrimesProperty_def`,
  `Nat.heathBrownThreePrimesProperty_iff`,
  `Nat.HeathBrownThreePrimesProperty.exists_isArtinPrimitiveRoot_of_three_primes`,
  `Nat.HeathBrownThreePrimesProperty.at_most_two_exceptional_primes`,
  `Nat.HeathBrownThreePrimesProperty.infinite_mutual_primitive_root_primes`.

## References

* Craig Costello, Gaurish Korpal, *On pairs of primes with small order reciprocity*,
  arXiv:2608.03268 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Unit-Group and Quadratic-Residue Characterizations of Primitive Roots -/

namespace ZMod

/-- For a prime `p`, a residue `x : ZMod p` has multiplicative order `p - 1` in the monoid with
zero `ZMod p` if and only if it lifts to a unit `u : (ZMod p)ˣ` of multiplicative order `p - 1`. -/
theorem orderOf_eq_sub_one_iff_exists_units {p : ℕ} (hp : p.Prime) (x : ZMod p) :
    orderOf x = p - 1 ↔ ∃ u : (ZMod p)ˣ, (u : ZMod p) = x ∧ orderOf u = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [orderOf_zero] at hx
      have := hp.one_lt
      omega
    refine ⟨Units.mk0 x hx0, Units.val_mk0 hx0, ?_⟩
    rwa [← orderOf_units, Units.val_mk0 hx0]
  · rintro ⟨u, rfl, hu⟩
    rwa [orderOf_units]

/-- Three-way equivalence characterizing when an integer `a : ℤ` is a primitive root modulo a
prime `p`:
1. `orderOf (a : ZMod p) = p - 1`.
2. `¬ (p : ℤ) ∣ a`, `(a : ZMod p) ^ (p - 1) = 1`, and `(a : ZMod p) ^ ((p - 1) / l) ≠ 1` for every
   prime divisor `l ∣ p - 1`.
3. `(a : ZMod p)` lifts to a unit `u : (ZMod p)ˣ` of multiplicative order `p - 1`. -/
theorem orderOf_intCast_eq_sub_one_tfae {p : ℕ} (hp : p.Prime) (a : ℤ) :
    List.TFAE
      [ orderOf (a : ZMod p) = p - 1,
        ¬ (p : ℤ) ∣ a ∧ (a : ZMod p) ^ (p - 1) = 1 ∧
          ∀ l : ℕ, l.Prime → l ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / l) ≠ 1,
        ∃ u : (ZMod p)ˣ, (u : ZMod p) = (a : ZMod p) ∧ orderOf u = p - 1 ] := by
  have : Fact p.Prime := ⟨hp⟩
  tfae_have 1 ↔ 3 := orderOf_eq_sub_one_iff_exists_units hp (a : ZMod p)
  tfae_have 1 → 2 := by
    intro hord
    have hp1 : 0 < p - 1 := by
      have := hp.one_lt
      omega
    have ha0 : (a : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, orderOf_zero] at hord
      omega
    refine ⟨?_, ?_, ?_⟩
    · rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    · rw [← hord, pow_orderOf_eq_one]
    · intro l hl hlp hpow
      have hdiv_pos : 0 < (p - 1) / l := Nat.div_pos (Nat.le_of_dvd hp1 hlp) hl.pos
      have hdiv_lt : (p - 1) / l < p - 1 := Nat.div_lt_self hp1 hl.one_lt
      have hle : orderOf (a : ZMod p) ≤ (p - 1) / l := orderOf_le_of_pow_eq_one hdiv_pos hpow
      omega
  tfae_have 2 → 1 := by
    intro h
    exact orderOf_eq_of_pow_and_pow_div_prime h.2.1 h.2.2
  tfae_finish

/-- Prime-divisor characterization of `orderOf (a : ZMod p) = p - 1` for a prime `p` and `a : ℤ`. -/
theorem orderOf_intCast_eq_sub_one_iff {p : ℕ} (hp : p.Prime) (a : ℤ) :
    orderOf (a : ZMod p) = p - 1 ↔
      ¬ (p : ℤ) ∣ a ∧ (a : ZMod p) ^ (p - 1) = 1 ∧
        ∀ l : ℕ, l.Prime → l ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / l) ≠ 1 :=
  (orderOf_intCast_eq_sub_one_tfae hp a).out 1 2

/-- Unit-group characterization of `orderOf (a : ZMod p) = p - 1` for a prime `p` and `a : ℤ`. -/
theorem orderOf_intCast_eq_sub_one_iff_exists_units {p : ℕ} (hp : p.Prime) (a : ℤ) :
    orderOf (a : ZMod p) = p - 1 ↔
      ∃ u : (ZMod p)ˣ, (u : ZMod p) = (a : ZMod p) ∧ orderOf u = p - 1 :=
  (orderOf_intCast_eq_sub_one_tfae hp a).out 1 3

/-- For an odd prime `p`, every nonzero square `x : ZMod p` has multiplicative order dividing
`(p - 1) / 2`. -/
theorem orderOf_dvd_half_sub_one_of_isSquare {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {x : ZMod p}
    (hx0 : x ≠ 0) (hx : IsSquare x) : orderOf x ∣ (p - 1) / 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, rfl⟩ := hx
  have hr0 : r ≠ 0 := fun hr ↦ hx0 (by simp [hr])
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  have hmul : 2 * ((p - 1) / 2) = p - 1 := by omega
  apply orderOf_dvd_of_pow_eq_one
  calc
    (r * r) ^ ((p - 1) / 2) = (r ^ 2) ^ ((p - 1) / 2) := by rw [sq]
    _ = r ^ (2 * ((p - 1) / 2)) := (pow_mul r 2 ((p - 1) / 2)).symm
    _ = r ^ (p - 1) := by rw [hmul]
    _ = 1 := ZMod.pow_card_sub_one_eq_one hr0

/-- For an odd prime `p`, no square `x : ZMod p` (zero or nonzero) can have multiplicative order
`p - 1`. -/
theorem orderOf_ne_sub_one_of_isSquare {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {x : ZMod p}
    (hx : IsSquare x) : orderOf x ≠ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  by_cases hx0 : x = 0
  · rw [hx0, orderOf_zero]
    omega
  · have hdvd : orderOf x ∣ (p - 1) / 2 := orderOf_dvd_half_sub_one_of_isSquare hp hp2 hx0 hx
    have hle : orderOf x ≤ (p - 1) / 2 := Nat.le_of_dvd (by omega) hdvd
    omega

/-- The primes `p` for which `-1 : ZMod p` has multiplicative order `p - 1` are precisely `2` and
`3`. -/
theorem setOf_prime_orderOf_neg_one_eq :
    {p : ℕ | p.Prime ∧ orderOf (-1 : ZMod p) = p - 1} = {2, 3} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hord⟩
    have hdvd : orderOf (-1 : ZMod p) ∣ 2 := orderOf_dvd_of_pow_eq_one neg_one_sq
    rw [hord] at hdvd
    have hle : p - 1 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hp2 := hp.two_le
    omega
  · rintro (rfl | rfl)
    · refine ⟨Nat.prime_two, ?_⟩
      have h1 : (-1 : ZMod 2) = 1 := by decide
      rw [h1, orderOf_one]
    · refine ⟨Nat.prime_three, ?_⟩
      refine orderOf_eq_of_pow_and_pow_div_prime neg_one_sq fun l hl hl2 ↦ ?_
      have hle : l ≤ 2 := Nat.le_of_dvd (by decide) hl2
      have hl_ge := hl.two_le
      have hl_eq : l = 2 := by omega
      rw [hl_eq]
      decide

end ZMod

/-! ### 2. Artin's Primitive Root Conjecture and Unconditional Necessity -/

namespace Int

/-- An integer `a : ℤ` is an *Artin primitive-root base* if `a mod p` has multiplicative order
`p - 1` in `ZMod p` (generating `(ZMod p)ˣ`) for infinitely many prime numbers `p`. -/
def IsArtinPrimitiveRoot (a : ℤ) : Prop :=
  {p : ℕ | p.Prime ∧ orderOf (a : ZMod p) = p - 1}.Infinite

/-- Definitional equality for `Int.IsArtinPrimitiveRoot`. -/
theorem isArtinPrimitiveRoot_def (a : ℤ) :
    IsArtinPrimitiveRoot a = {p : ℕ | p.Prime ∧ orderOf (a : ZMod p) = p - 1}.Infinite :=
  rfl

@[simp, grind =]
theorem isArtinPrimitiveRoot_iff {a : ℤ} :
    IsArtinPrimitiveRoot a ↔ {p : ℕ | p.Prime ∧ orderOf (a : ZMod p) = p - 1}.Infinite :=
  Iff.rfl

/-- Universal quantifier characterization of `Int.IsArtinPrimitiveRoot`: above every natural bound
`n`, there exists a prime `p > n` modulo which `a` has multiplicative order `p - 1`. -/
theorem isArtinPrimitiveRoot_iff_forall_exists_gt {a : ℤ} :
    IsArtinPrimitiveRoot a ↔ ∀ n : ℕ, ∃ p > n, p.Prime ∧ orderOf (a : ZMod p) = p - 1 := by
  rw [isArtinPrimitiveRoot_iff, Set.infinite_iff_exists_gt]
  exact forall_congr' fun n ↦ ⟨fun ⟨p, hp, hgt⟩ ↦ ⟨p, hgt, hp⟩, fun ⟨p, hgt, hp⟩ ↦ ⟨p, hp, hgt⟩⟩

/-- Filter `Frequently` characterization of `Int.IsArtinPrimitiveRoot`. -/
theorem isArtinPrimitiveRoot_iff_frequently {a : ℤ} :
    IsArtinPrimitiveRoot a ↔ ∃ᶠ p : ℕ in Filter.atTop, p.Prime ∧ orderOf (a : ZMod p) = p - 1 := by
  rw [isArtinPrimitiveRoot_iff_forall_exists_gt, Filter.frequently_atTop']

/-- An Artin primitive-root base `a` has multiplicative order `p - 1` modulo some prime `p > n`
above every natural threshold `n`. -/
theorem IsArtinPrimitiveRoot.exists_prime_gt {a : ℤ} (ha : IsArtinPrimitiveRoot a) (n : ℕ) :
    ∃ p > n, p.Prime ∧ orderOf (a : ZMod p) = p - 1 :=
  isArtinPrimitiveRoot_iff_forall_exists_gt.mp ha n

/-- **Artin's Primitive Root Conjecture (1927)**: every integer `a : ℤ` other than `-1` and
perfect squares in `ℤ` is an Artin primitive-root base, i.e., generates `(ZMod p)ˣ` for
infinitely many prime numbers `p`.

Stated as a canonical standard Lean axioms `Prop` following Mathlib's `RiemannHypothesis` pattern.
-/
def ArtinPrimitiveRootConjecture : Prop :=
  ∀ a : ℤ, a ≠ -1 → ¬ IsSquare a → Int.IsArtinPrimitiveRoot a

/-- Definitional equality for `Int.ArtinPrimitiveRootConjecture`. -/
theorem artinPrimitiveRootConjecture_def :
    ArtinPrimitiveRootConjecture =
      (∀ a : ℤ, a ≠ -1 → ¬ IsSquare a → Int.IsArtinPrimitiveRoot a) :=
  rfl

@[simp, grind =]
theorem artinPrimitiveRootConjecture_iff :
    ArtinPrimitiveRootConjecture ↔
      ∀ a : ℤ, a ≠ -1 → ¬ IsSquare a → Int.IsArtinPrimitiveRoot a :=
  Iff.rfl

/-- Conditional instantiation of `Int.ArtinPrimitiveRootConjecture` at a non-square integer
`a ≠ -1`. -/
theorem ArtinPrimitiveRootConjecture.isArtinPrimitiveRoot (h : ArtinPrimitiveRootConjecture)
    {a : ℤ} (ha₁ : a ≠ -1) (ha₂ : ¬ IsSquare a) : IsArtinPrimitiveRoot a :=
  h a ha₁ ha₂

private lemma not_isSquare_natCast_of_prime {q : ℕ} (hq : q.Prime) : ¬ IsSquare (q : ℤ) := by
  rintro ⟨r, hr⟩
  have habs : q = r.natAbs * r.natAbs := by
    have h1 := congr_arg Int.natAbs hr
    rwa [Int.natAbs_natCast, Int.natAbs_mul] at h1
  rcases hq.eq_one_or_self_of_dvd r.natAbs ⟨r.natAbs, habs⟩ with h1 | hself
  · rw [h1] at habs
    exact hq.ne_one habs
  · rw [hself] at habs
    have hlt : q * 1 < q * q := Nat.mul_lt_mul_of_pos_left hq.one_lt hq.pos
    omega

/-- Conditional instantiation of `Int.ArtinPrimitiveRootConjecture` at any prime number `q : ℕ`:
since `(q : ℤ) ≠ -1` and no prime number is a square in `ℤ`, `h` yields
`Int.IsArtinPrimitiveRoot (q : ℤ)`. -/
theorem ArtinPrimitiveRootConjecture.isArtinPrimitiveRoot_prime
    (h : ArtinPrimitiveRootConjecture) {q : ℕ} (hq : q.Prime) :
    IsArtinPrimitiveRoot (q : ℤ) :=
  h (q : ℤ) (by omega) (not_isSquare_natCast_of_prime hq)

/-- Exact prime modulus set for the integer base `-1`: `-1` has multiplicative order `p - 1` modulo
a prime `p` if and only if `p ∈ {2, 3}`. -/
theorem setOf_prime_orderOf_neg_one_eq :
    {p : ℕ | p.Prime ∧ orderOf ((-1 : ℤ) : ZMod p) = p - 1} = {2, 3} := by
  simpa using ZMod.setOf_prime_orderOf_neg_one_eq

/-- Unconditional necessity of `a ≠ -1` in Artin's conjecture: `-1` is not an Artin primitive-root
base. -/
theorem not_isArtinPrimitiveRoot_neg_one : ¬ IsArtinPrimitiveRoot (-1) := by
  rw [isArtinPrimitiveRoot_iff, setOf_prime_orderOf_neg_one_eq]
  simp

/-- If `a : ℤ` is a perfect square, then `(a : ZMod p)` never has multiplicative order `p - 1` for
any odd prime `p`. -/
theorem orderOf_zmod_ne_sub_one_of_isSquare {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a : ℤ}
    (ha : IsSquare a) : orderOf (a : ZMod p) ≠ p - 1 :=
  ZMod.orderOf_ne_sub_one_of_isSquare hp hp2 (ha.map (Int.castRingHom (ZMod p)))

/-- If `a : ℤ` is a perfect square, the set of primes `p` modulo which `a` has multiplicative order
`p - 1` is contained in `{2}`. -/
theorem setOf_prime_orderOf_eq_sub_one_subset_two_of_isSquare {a : ℤ} (ha : IsSquare a) :
    {p : ℕ | p.Prime ∧ orderOf (a : ZMod p) = p - 1} ⊆ {2} := by
  intro p hp
  rw [Set.mem_singleton_iff]
  by_contra hp2
  exact orderOf_zmod_ne_sub_one_of_isSquare hp.1 hp2 ha hp.2

/-- Unconditional necessity of `¬ IsSquare a` in Artin's conjecture: no perfect square in `ℤ` is an
Artin primitive-root base. -/
theorem not_isArtinPrimitiveRoot_of_isSquare {a : ℤ} (ha : IsSquare a) :
    ¬ IsArtinPrimitiveRoot a := by
  rw [isArtinPrimitiveRoot_iff, Set.not_infinite]
  exact (Set.finite_singleton 2).subset (setOf_prime_orderOf_eq_sub_one_subset_two_of_isSquare ha)

/-- Zero is not an Artin primitive-root base. -/
theorem not_isArtinPrimitiveRoot_zero : ¬ IsArtinPrimitiveRoot 0 :=
  not_isArtinPrimitiveRoot_of_isSquare IsSquare.zero

/-- One is not an Artin primitive-root base. -/
theorem not_isArtinPrimitiveRoot_one : ¬ IsArtinPrimitiveRoot 1 :=
  not_isArtinPrimitiveRoot_of_isSquare IsSquare.one

/-- Under `Int.ArtinPrimitiveRootConjecture`, an integer `a : ℤ` is an Artin primitive-root base if
and only if `a ≠ -1` and `a` is not a square in `ℤ`. -/
theorem ArtinPrimitiveRootConjecture.isArtinPrimitiveRoot_iff
    (h : ArtinPrimitiveRootConjecture) {a : ℤ} :
    IsArtinPrimitiveRoot a ↔ a ≠ -1 ∧ ¬ IsSquare a := by
  refine ⟨fun ha ↦ ⟨?_, ?_⟩, fun ⟨ha₁, ha₂⟩ ↦ h a ha₁ ha₂⟩
  · rintro rfl
    exact not_isArtinPrimitiveRoot_neg_one ha
  · intro hsq
    exact not_isArtinPrimitiveRoot_of_isSquare hsq ha

end Int

/-! ### 3. Dual Fixed-Prime Infinitude via Dirichlet's Theorem -/

namespace Nat

/-- Dual fixed-modulus counterpart to Artin's conjecture: for every fixed prime `p`, there exist
infinitely many prime numbers `q` that are primitive roots modulo `p` (i.e., satisfy
`orderOf (q : ZMod p) = p - 1`). -/
theorem infinite_prime_primitiveRoot_mod_of_prime {p : ℕ} (hp : p.Prime) :
    {q : ℕ | q.Prime ∧ orderOf (q : ZMod p) = p - 1}.Infinite := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hg_ord : orderOf (g : ZMod p) = p - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units p]
  refine (Nat.infinite_setOfPred_prime_and_eq_mod g.isUnit).mono fun q hq ↦ ?_
  refine ⟨hq.1, ?_⟩
  rw [hq.2]
  exact hg_ord

/-! ### 4. Local Obstructions for Primitive Roots in Arithmetic Progressions -/

/-- Degenerate modulus obstruction (`L = 0`): for any `b : ℕ` and `a : ℤ`, at most one prime `p`
satisfies `p ≡ b [MOD 0]`, so the set of primes `p ≡ b [MOD 0]` with `orderOf (a : ZMod p) = p - 1`
is finite. -/
theorem finite_prime_modEq_zero_primitiveRoot (b : ℕ) (a : ℤ) :
    {p : ℕ | p.Prime ∧ p ≡ b [MOD 0] ∧ orderOf (a : ZMod p) = p - 1}.Finite :=
  (Set.finite_singleton b).subset fun p hp ↦ by
    simpa [Nat.ModEq] using hp.2.1

/-- Non-coprime residue obstruction (`¬ b.Coprime L`): when `gcd(b, L) ≠ 1`, at most one prime
(`gcd(b, L)`) lies in the progression `p ≡ b [MOD L]`, so the set of primes `p ≡ b [MOD L]` with
`orderOf (a : ZMod p) = p - 1` is finite for every `a : ℤ`. -/
theorem finite_prime_modEq_primitiveRoot_of_not_coprime {L b : ℕ} (hb : ¬ b.Coprime L) (a : ℤ) :
    {p : ℕ | p.Prime ∧ p ≡ b [MOD L] ∧ orderOf (a : ZMod p) = p - 1}.Finite := by
  refine (Set.finite_singleton (b.gcd L)).subset fun p hp ↦ ?_
  rw [Set.mem_singleton_iff]
  have hd_mod : p ≡ b [MOD b.gcd L] := hp.2.1.of_dvd (Nat.gcd_dvd_right b L)
  have hd_dvd_p : b.gcd L ∣ p :=
    (Nat.ModEq.dvd_iff hd_mod.symm dvd_rfl).mp (Nat.gcd_dvd_left b L)
  rcases hp.1.eq_one_or_self_of_dvd (b.gcd L) hd_dvd_p with h1 | hself
  · exact False.elim (hb h1)
  · exact hself.symm

private lemma odd_of_even_dvd_of_coprime {L b : ℕ} (h2 : 2 ∣ L) (hb : b.Coprime L) : Odd b := by
  rw [Nat.odd_iff]
  by_contra hmod
  have h2b : 2 ∣ b := by omega
  have h2g : 2 ∣ b.gcd L := Nat.dvd_gcd h2b h2
  rw [hb.gcd_eq_one] at h2g
  omega

/-- Jacobi symbol invariance at `2` along arithmetic progressions modulo a multiple of `8`: if `p`
is an odd prime with `p ≡ b [MOD L]`, `8 ∣ L`, and `b.Coprime L`, then
`jacobiSym 2 p = jacobiSym 2 b`. -/
theorem jacobiSym_two_eq_of_modEq {L b p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h8 : 8 ∣ L)
    (hb : b.Coprime L) (hpb : p ≡ b [MOD L]) :
    jacobiSym 2 p = jacobiSym 2 b := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hb_odd : Odd b := odd_of_even_dvd_of_coprime (dvd_trans (by decide : 2 ∣ 8) h8) hb
  have hmod8 : p % (4 * 2) = b % (4 * 2) := hpb.of_dvd h8
  simpa using (jacobiSym.mod_right' 2 hp_odd).trans (hmod8 ▸ (jacobiSym.mod_right' 2 hb_odd).symm)

/-- Jacobi symbol invariance at an odd prime `q` along arithmetic progressions modulo a common
multiple of `4` and `q`: if `p` is an odd prime with `p ≡ b [MOD L]`, `4 ∣ L`, `q ∣ L`, and
`b.Coprime L`, then `jacobiSym (q : ℤ) p = jacobiSym (q : ℤ) b`. -/
theorem jacobiSym_prime_eq_of_modEq {L b p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime)
    (hq2 : q ≠ 2) (h4 : 4 ∣ L) (hqL : q ∣ L) (hb : b.Coprime L) (hpb : p ≡ b [MOD L]) :
    jacobiSym (q : ℤ) p = jacobiSym (q : ℤ) b := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hb_odd : Odd b := odd_of_even_dvd_of_coprime (dvd_trans (by decide : 2 ∣ 4) h4) hb
  have hcop4q : Nat.Coprime 4 q := by
    have hcop2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm
    exact hcop2q.pow_left 2
  have h4q : 4 * q ∣ L := hcop4q.mul_dvd_of_dvd_of_dvd h4 hqL
  have hmod : p % (4 * q) = b % (4 * q) := hpb.of_dvd h4q
  rw [jacobiSym.mod_right' q hp_odd, jacobiSym.mod_right' q hb_odd, hmod]

/-- Quadratic-reciprocity obstruction in progressions: if `q` is prime, `16 ∣ L`, `q ∣ L`,
`b.Coprime L`, and `jacobiSym (q : ℤ) b = 1`, then no prime `p ≡ b [MOD L]` can have `q` as a
primitive root modulo `p`. -/
theorem setOf_prime_modEq_primitiveRoot_eq_empty_of_jacobiSym_eq_one {q L b : ℕ} (hq : q.Prime)
    (h16 : 16 ∣ L) (hqL : q ∣ L) (hb : b.Coprime L) (hjac : jacobiSym (q : ℤ) b = 1) :
    {p : ℕ | p.Prime ∧ p ≡ b [MOD L] ∧ orderOf (q : ZMod p) = p - 1} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  have h2L : 2 ∣ L := dvd_trans (by decide : 2 ∣ 16) h16
  have hb_odd : Odd b := odd_of_even_dvd_of_coprime h2L hb
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hmod2 : 2 % 2 = b % 2 := hp.2.1.of_dvd h2L
    rw [Nat.odd_iff] at hb_odd
    omega
  have hjp : jacobiSym (q : ℤ) p = 1 := by
    rcases eq_or_ne q 2 with rfl | hq2
    · rw [Nat.cast_ofNat] at hjac ⊢
      exact (jacobiSym_two_eq_of_modEq hp.1 hp2 (dvd_trans (by decide : 8 ∣ 16) h16) hb
        hp.2.1).trans hjac
    · exact (jacobiSym_prime_eq_of_modEq hp.1 hp2 hq hq2 (dvd_trans (by decide : 4 ∣ 16) h16) hqL
        hb hp.2.1).trans hjac
  have : Fact p.Prime := ⟨hp.1⟩
  have hsq : IsSquare (q : ZMod p) := by
    simpa using ZMod.isSquare_of_jacobiSym_eq_one hjp
  exact ZMod.orderOf_ne_sub_one_of_isSquare hp.1 hp2 hsq hp.2.2

private lemma jacobiSym_two_neg_one {b : ℕ} (hb : Odd b) (h : b % 8 = 3 ∨ b % 8 = 5) :
    jacobiSym 2 b = -1 := by
  rw [jacobiSym.at_two hb, ZMod.χ₈_nat_eq_if_mod_eight]
  have hb2 : b % 2 ≠ 0 := by
    rw [Nat.odd_iff] at hb
    omega
  rcases h with h8 | h8 <;> simp [hb2, h8]

private lemma jacobiSym_three_899 : jacobiSym 3 899 = 1 := by
  have h1 : jacobiSym ((3 : ℕ) : ℤ) 899 = -jacobiSym 899 3 :=
    jacobiSym.quadratic_reciprocity_three_mod_four (by omega) (by omega)
  rw [Nat.cast_ofNat] at h1
  rw [h1, jacobiSym.mod_left 899 3]
  have hmod : (899 : ℤ) % (3 : ℕ) = 2 := by omega
  rw [hmod, jacobiSym_two_neg_one ⟨1, by omega⟩ (Or.inl (by omega))]
  omega

private lemma jacobiSym_five_899 : jacobiSym 5 899 = 1 := by
  have h1 : jacobiSym ((5 : ℕ) : ℤ) 899 = jacobiSym 899 5 :=
    jacobiSym.quadratic_reciprocity_one_mod_four (by omega) ⟨449, by omega⟩
  rw [Nat.cast_ofNat] at h1
  rw [h1, jacobiSym.mod_left 899 5]
  have hmod : (899 : ℤ) % (5 : ℕ) = 4 := by omega
  rw [hmod]
  exact jacobiSym.at_four ⟨2, by omega⟩

private lemma jacobiSym_seven_899 : jacobiSym 7 899 = 1 := by
  have h1 : jacobiSym ((7 : ℕ) : ℤ) 899 = -jacobiSym 899 7 :=
    jacobiSym.quadratic_reciprocity_three_mod_four (by omega) (by omega)
  have h2 : jacobiSym ((3 : ℕ) : ℤ) 7 = -jacobiSym 7 3 :=
    jacobiSym.quadratic_reciprocity_three_mod_four (by omega) (by omega)
  rw [Nat.cast_ofNat] at h1 h2
  rw [h1, jacobiSym.mod_left 899 7]
  have hmod1 : (899 : ℤ) % (7 : ℕ) = 3 := by omega
  have hmod2 : (7 : ℤ) % (3 : ℕ) = 1 := by omega
  rw [hmod1, h2, jacobiSym.mod_left 7 3, hmod2, jacobiSym.one_left]
  omega

/-- For the progression `p ≡ 899 [MOD 1680]`, none of the primes `q ∈ {3, 5, 7}` is a primitive
root modulo any prime `p` in the progression. -/
theorem setOf_prime_modEq_primitiveRoot_three_five_seven_eq_empty :
    ∀ q ∈ ({3, 5, 7} : Finset ℕ),
      {p : ℕ | p.Prime ∧ p ≡ 899 [MOD 1680] ∧ orderOf (q : ZMod p) = p - 1} = ∅ := by
  have hcop : Nat.Coprime 899 1680 := by norm_num
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact setOf_prime_modEq_primitiveRoot_eq_empty_of_jacobiSym_eq_one Nat.prime_three
      (by omega) (by omega) hcop jacobiSym_three_899
  · exact setOf_prime_modEq_primitiveRoot_eq_empty_of_jacobiSym_eq_one Nat.prime_five
      (by omega) (by omega) hcop jacobiSym_five_899
  · exact setOf_prime_modEq_primitiveRoot_eq_empty_of_jacobiSym_eq_one Nat.prime_seven
      (by omega) (by omega) hcop jacobiSym_seven_899

/-- Concrete sharpness witness `(q₁, q₂, q₃, L, b) = (3, 5, 7, 1680, 899)` for Heath-Brown's
progression theorem: every arithmetic and divisibility hypothesis holds (`3, 5, 7` are pairwise
distinct primes dividing `1680`, `16 ∣ 1680`, `gcd(899, 1680) = 1`, `gcd(898, 1680) = 2`), yet
`jacobiSym q 899 = 1` for each `q ∈ {3, 5, 7}`, and consequently no `q ∈ {3, 5, 7}` is a
primitive root modulo infinitely many primes `p ≡ 899 [MOD 1680]`. -/
theorem heathBrown_jacobi_obstruction_three_five_seven :
    Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧
      (3 : ℕ) ≠ 5 ∧ (3 : ℕ) ≠ 7 ∧ (5 : ℕ) ≠ 7 ∧
      0 < 1680 ∧ 16 ∣ 1680 ∧ 3 ∣ 1680 ∧ 5 ∣ 1680 ∧ 7 ∣ 1680 ∧
      Nat.Coprime 899 1680 ∧ (899 - 1).gcd 1680 = 2 ∧
      jacobiSym 3 899 = 1 ∧ jacobiSym 5 899 = 1 ∧ jacobiSym 7 899 = 1 ∧
      ∀ q ∈ ({3, 5, 7} : Finset ℕ),
        ¬ {p : ℕ | p.Prime ∧ p ≡ 899 [MOD 1680] ∧ orderOf (q : ZMod p) = p - 1}.Infinite := by
  refine ⟨Nat.prime_three, Nat.prime_five, Nat.prime_seven, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by norm_num, by norm_num,
    jacobiSym_three_899, jacobiSym_five_899, jacobiSym_seven_899, ?_⟩
  intro q hq
  rw [setOf_prime_modEq_primitiveRoot_three_five_seven_eq_empty q hq]
  simp

/-! ### 5. Admissible Progressions for Prime Triples -/

private def oddPrimeFactor (q : ℕ) : ℕ :=
  if q = 2 then 1 else q

private lemma oddPrimeFactor_pos {q : ℕ} (hq : q.Prime) : 0 < oddPrimeFactor q := by
  unfold oddPrimeFactor
  split_ifs
  · exact Nat.one_pos
  · exact hq.pos

private lemma coprime_sixteen_oddPrimeFactor {q : ℕ} (hq : q.Prime) :
    Nat.Coprime 16 (oddPrimeFactor q) := by
  unfold oddPrimeFactor
  split_ifs with hq2
  · exact Nat.coprime_one_right 16
  · exact ((Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)).pow_left 4

private lemma coprime_oddPrimeFactor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Nat.Coprime (oddPrimeFactor p) (oddPrimeFactor q) := by
  unfold oddPrimeFactor
  split_ifs with hp2 hq2
  · exact Nat.coprime_one_left 1
  · exact Nat.coprime_one_left q
  · exact Nat.coprime_one_right p
  · exact (Nat.coprime_primes hp hq).mpr hpq

private lemma exists_residue_for_oddPrimeFactor {q : ℕ} (hq : q.Prime) :
    ∃ r : ℕ, (q ≠ 2 → jacobiSym (r : ℤ) q = -1) := by
  by_cases hq2 : q = 2
  · exact ⟨0, fun h ↦ absurd hq2 h⟩
  · have : Fact q.Prime := ⟨hq⟩
    have hchar : ringChar (ZMod q) ≠ 2 := by
      rwa [ZMod.ringChar_zmod_n q]
    obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare (F := ZMod q) hchar
    refine ⟨x.val, fun _ ↦ ?_⟩
    rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
    simpa [ZMod.natCast_zmod_val] using hx

private lemma coprime_and_jacobi_of_crt {q b r : ℕ} (hq : q.Prime)
    (hb16 : b ≡ 5 [MOD 16]) (hbr : b ≡ r [MOD oddPrimeFactor q])
    (hr : q ≠ 2 → jacobiSym (r : ℤ) q = -1) :
    b.Coprime (oddPrimeFactor q) ∧ (b - 1).Coprime (oddPrimeFactor q) ∧
      jacobiSym (q : ℤ) b = -1 := by
  have hb_mod16 : b % 16 = 5 := hb16
  have hb_ge1 : 1 ≤ b := by omega
  have hb_odd : Odd b := ⟨b / 2, by omega⟩
  by_cases hq2 : q = 2
  · subst hq2
    refine ⟨by simp [oddPrimeFactor], by simp [oddPrimeFactor], ?_⟩
    rw [Nat.cast_ofNat, jacobiSym.at_two hb_odd, ZMod.χ₈_nat_eq_if_mod_eight]
    have hb2 : b % 2 ≠ 0 := by omega
    have hb8 : b % 8 = 5 := by omega
    simp [hb2, hb8]
  · have hfac : oddPrimeFactor q = q := ite_eq_right hq2
    rw [hfac] at hbr ⊢
    have hrq : jacobiSym (r : ℤ) q = -1 := hr hq2
    have hbmod : (b : ℤ) % q = (r : ℤ) % q := by
      exact_mod_cast hbr
    have hjbq : jacobiSym (b : ℤ) q = -1 := by
      rw [jacobiSym.mod_left' hbmod]
      exact hrq
    have hcop_bq : b.Coprime q := by
      rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
      intro hqb
      have h0 : (b : ℤ) % q = 0 := Int.emod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mpr hqb)
      rw [jacobiSym.mod_left, h0, jacobiSym.zero_left hq.one_lt] at hjbq
      omega
    have hcop_b1q : (b - 1).Coprime q := by
      rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
      intro hqb1
      obtain ⟨k, hk⟩ := hqb1
      have hbeq : b = q * k + 1 := by omega
      have h1 : (b : ℤ) % q = 1 % q := by
        rw [hbeq, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Int.mul_add_emod_self_left]
      rw [jacobiSym.mod_left, h1, ← jacobiSym.mod_left, jacobiSym.one_left] at hjbq
      omega
    have hq_odd : Odd q := hq.odd_of_ne_two hq2
    have hb_mod4 : b % 4 = 1 := by omega
    have hjqb : jacobiSym (q : ℤ) b = -1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hq_odd hb_mod4]
      exact hjbq
    exact ⟨hcop_bq, hcop_b1q, hjqb⟩

private lemma gcd_mul_right_of_coprime {c m n : ℕ} (hcn : c.Coprime n) :
    c.gcd (m * n) = c.gcd m := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left c (m * n)) ?_
    have hd_cop : (c.gcd (m * n)).Coprime n := hcn.coprime_dvd_left (Nat.gcd_dvd_left c (m * n))
    have hd_dvd : c.gcd (m * n) ∣ n * m := mul_comm m n ▸ Nat.gcd_dvd_right c (m * n)
    exact hd_cop.dvd_of_dvd_mul_left hd_dvd
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left c m) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right c m) n)

/-- For any three pairwise distinct prime numbers `q₁, q₂, q₃`, there exist a modulus `L > 0` and
a residue `b` satisfying all hypotheses of Heath-Brown's progression theorem (with
`gcd(b - 1, L) = 4` and `jacobiSym (qᵢ : ℤ) b = -1` for each `i ∈ {1, 2, 3}`). -/
theorem exists_heathBrown_progression_of_three_primes {q₁ q₂ q₃ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₃ : q₃.Prime)
    (h₁₂ : q₁ ≠ q₂) (h₁₃ : q₁ ≠ q₃) (h₂₃ : q₂ ≠ q₃) :
    ∃ L b : ℕ, 0 < L ∧ 16 ∣ L ∧ q₁ ∣ L ∧ q₂ ∣ L ∧ q₃ ∣ L ∧
      b.Coprime L ∧ (b - 1).gcd L = 4 ∧
      jacobiSym (q₁ : ℤ) b = -1 ∧ jacobiSym (q₂ : ℤ) b = -1 ∧ jacobiSym (q₃ : ℤ) b = -1 := by
  obtain ⟨r₁, hr₁⟩ := exists_residue_for_oddPrimeFactor hq₁
  obtain ⟨r₂, hr₂⟩ := exists_residue_for_oddPrimeFactor hq₂
  obtain ⟨r₃, hr₃⟩ := exists_residue_for_oddPrimeFactor hq₃
  let m₁ := oddPrimeFactor q₁
  let m₂ := oddPrimeFactor q₂
  let m₃ := oddPrimeFactor q₃
  have hcop₂₃ : m₂.Coprime m₃ := coprime_oddPrimeFactor hq₂ hq₃ h₂₃
  have hcop₁_₂₃ : m₁.Coprime (m₂ * m₃) :=
    (coprime_oddPrimeFactor hq₁ hq₂ h₁₂).mul_right (coprime_oddPrimeFactor hq₁ hq₃ h₁₃)
  let M := m₁ * (m₂ * m₃)
  have hcop16_M : Nat.Coprime 16 M :=
    (coprime_sixteen_oddPrimeFactor hq₁).mul_right
      ((coprime_sixteen_oddPrimeFactor hq₂).mul_right (coprime_sixteen_oddPrimeFactor hq₃))
  let c₂₃ := Nat.chineseRemainder hcop₂₃ r₂ r₃
  let c₁₂₃ := Nat.chineseRemainder hcop₁_₂₃ r₁ c₂₃.val
  let b := (Nat.chineseRemainder hcop16_M 5 c₁₂₃.val).val
  have hb16 : b ≡ 5 [MOD 16] := (Nat.chineseRemainder hcop16_M 5 c₁₂₃.val).prop.1
  have hbM : b ≡ c₁₂₃.val [MOD M] := (Nat.chineseRemainder hcop16_M 5 c₁₂₃.val).prop.2
  have hb₁ : b ≡ r₁ [MOD m₁] :=
    (hbM.of_dvd (dvd_mul_right m₁ (m₂ * m₃))).trans c₁₂₃.prop.1
  have hb_c₂₃ : b ≡ c₂₃.val [MOD m₂ * m₃] :=
    (hbM.of_dvd (dvd_mul_left (m₂ * m₃) m₁)).trans c₁₂₃.prop.2
  have hb₂ : b ≡ r₂ [MOD m₂] := (hb_c₂₃.of_dvd (dvd_mul_right m₂ m₃)).trans c₂₃.prop.1
  have hb₃ : b ≡ r₃ [MOD m₃] := (hb_c₂₃.of_dvd (dvd_mul_left m₃ m₂)).trans c₂₃.prop.2
  obtain ⟨hcop_b₁, hcop_b1_₁, hj₁⟩ := coprime_and_jacobi_of_crt hq₁ hb16 hb₁ hr₁
  obtain ⟨hcop_b₂, hcop_b1_₂, hj₂⟩ := coprime_and_jacobi_of_crt hq₂ hb16 hb₂ hr₂
  obtain ⟨hcop_b₃, hcop_b1_₃, hj₃⟩ := coprime_and_jacobi_of_crt hq₃ hb16 hb₃ hr₃
  refine ⟨16 * M, b, ?_, dvd_mul_right 16 M, ?_, ?_, ?_, ?_, ?_, hj₁, hj₂, hj₃⟩
  · have hm₁ : 0 < m₁ := oddPrimeFactor_pos hq₁
    have hm₂ : 0 < m₂ := oddPrimeFactor_pos hq₂
    have hm₃ : 0 < m₃ := oddPrimeFactor_pos hq₃
    positivity
  · by_cases h : q₁ = 2
    · rw [h]
      exact dvd_mul_of_dvd_left (by decide : 2 ∣ 16) M
    · have hm : m₁ = q₁ := ite_eq_right h
      exact dvd_mul_of_dvd_right (hm ▸ dvd_mul_right m₁ (m₂ * m₃)) 16
  · by_cases h : q₂ = 2
    · rw [h]
      exact dvd_mul_of_dvd_left (by decide : 2 ∣ 16) M
    · have hm : m₂ = q₂ := ite_eq_right h
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hm ▸ dvd_mul_right m₂ m₃) m₁) 16
  · by_cases h : q₃ = 2
    · rw [h]
      exact dvd_mul_of_dvd_left (by decide : 2 ∣ 16) M
    · have hm : m₃ = q₃ := ite_eq_right h
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hm ▸ dvd_mul_left m₃ m₂) m₁) 16
  · have hb_cop16 : b.Coprime 16 := by
      have hmod2 : b % 2 = 1 := by
        have h16 : b % 16 = 5 := hb16
        omega
      have hcop2 : b.Coprime 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      exact hcop2.pow_right 4
    exact hb_cop16.mul_right (hcop_b₁.mul_right (hcop_b₂.mul_right hcop_b₃))
  · have hcop_b1_M : (b - 1).Coprime M := hcop_b1_₁.mul_right (hcop_b1_₂.mul_right hcop_b1_₃)
    rw [gcd_mul_right_of_coprime hcop_b1_M]
    have h16 : b % 16 = 5 := hb16
    have hb1_mod16 : (b - 1) % 16 = 4 := by omega
    rw [Nat.gcd_comm, Nat.gcd_rec, hb1_mod16]
    decide

private lemma jacobiSym_five_7347 : jacobiSym 5 7347 = -1 := by
  have h1 : jacobiSym ((5 : ℕ) : ℤ) 7347 = jacobiSym 7347 5 :=
    jacobiSym.quadratic_reciprocity_one_mod_four (by omega) ⟨3673, by omega⟩
  rw [Nat.cast_ofNat] at h1
  rw [h1, jacobiSym.mod_left 7347 5]
  have hmod : (7347 : ℤ) % (5 : ℕ) = 2 := by omega
  rw [hmod]
  exact jacobiSym_two_neg_one ⟨2, by omega⟩ (Or.inr (by omega))

private lemma jacobiSym_thirteen_7347 : jacobiSym 13 7347 = -1 := by
  have h1 : jacobiSym ((13 : ℕ) : ℤ) 7347 = jacobiSym 7347 13 :=
    jacobiSym.quadratic_reciprocity_one_mod_four (by omega) ⟨3673, by omega⟩
  rw [Nat.cast_ofNat] at h1
  rw [h1, jacobiSym.mod_left 7347 13]
  have hmod : (7347 : ℤ) % (13 : ℕ) = 2 := by omega
  rw [hmod]
  exact jacobiSym_two_neg_one ⟨6, by omega⟩ (Or.inr (by omega))

private lemma jacobiSym_seventeen_7347 : jacobiSym 17 7347 = -1 := by
  have h1 : jacobiSym ((17 : ℕ) : ℤ) 7347 = jacobiSym 7347 17 :=
    jacobiSym.quadratic_reciprocity_one_mod_four (by omega) ⟨3673, by omega⟩
  have h2 : jacobiSym ((3 : ℕ) : ℤ) 17 = jacobiSym 17 3 :=
    jacobiSym.quadratic_reciprocity_one_mod_four' ⟨1, by omega⟩ (by omega)
  rw [Nat.cast_ofNat] at h1 h2
  rw [h1, jacobiSym.mod_left 7347 17]
  have hmod1 : (7347 : ℤ) % (17 : ℕ) = 3 := by omega
  have hmod2 : (17 : ℤ) % (3 : ℕ) = 2 := by omega
  rw [hmod1, h2, jacobiSym.mod_left 17 3, hmod2]
  exact jacobiSym_two_neg_one ⟨1, by omega⟩ (Or.inl (by omega))

private lemma orderOf_two_zmod_five : orderOf (2 : ZMod 5) = 4 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun l hl hl4 ↦ ?_
  have hl2 : l ∣ 2 := hl.dvd_of_dvd_pow (show l ∣ 2 ^ 2 from hl4)
  have hle : l ≤ 2 := Nat.le_of_dvd (by decide) hl2
  have hl_ge := hl.two_le
  have hleq : l = 2 := by omega
  rw [hleq]
  decide

private lemma orderOf_two_zmod_thirteen : orderOf (2 : ZMod 13) = 12 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun l hl hl12 ↦ ?_
  have hl_cases : l = 2 ∨ l = 3 := by
    rcases hl.dvd_mul.mp (show l ∣ 4 * 3 from hl12) with hl4 | hl3
    · have hl2 : l ∣ 2 := hl.dvd_of_dvd_pow (show l ∣ 2 ^ 2 from hl4)
      have hle : l ≤ 2 := Nat.le_of_dvd (by decide) hl2
      have hl_ge := hl.two_le
      exact Or.inl (by omega)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp hl3)
  rcases hl_cases with rfl | rfl <;> decide

private lemma orderOf_three_zmod_seventeen : orderOf (3 : ZMod 17) = 16 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun l hl hl16 ↦ ?_
  have hl2 : l ∣ 2 := hl.dvd_of_dvd_pow (show l ∣ 2 ^ 4 from hl16)
  have hle : l ≤ 2 := Nat.le_of_dvd (by decide) hl2
  have hl_ge := hl.two_le
  have hleq : l = 2 := by omega
  rw [hleq]
  decide

/-- Explicit admissible mutual primitive-root progression for `(q₁, q₂, q₃) = (5, 13, 17)` at
modulus `L = 17680 = 16 · 5 · 13 · 17` and residue `b = 7347`: all hypotheses of Heath-Brown's
progression theorem hold (with `gcd(7346, 17680) = 2` and Jacobi symbols `-1`), and every `p`
satisfying `p ≡ 7347 [MOD 17680]` is simultaneously a primitive root modulo each
`q ∈ {5, 13, 17}`. -/
theorem heathBrown_progression_five_thirteen_seventeen :
    Nat.Prime 5 ∧ Nat.Prime 13 ∧ Nat.Prime 17 ∧
      0 < 17680 ∧ 16 ∣ 17680 ∧ 5 ∣ 17680 ∧ 13 ∣ 17680 ∧ 17 ∣ 17680 ∧
      Nat.Coprime 7347 17680 ∧ (7347 - 1).gcd 17680 = 2 ∧
      jacobiSym 5 7347 = -1 ∧ jacobiSym 13 7347 = -1 ∧ jacobiSym 17 7347 = -1 ∧
      ∀ q ∈ ({5, 13, 17} : Finset ℕ),
        ∀ p : ℕ, p ≡ 7347 [MOD 17680] → orderOf (p : ZMod q) = q - 1 := by
  refine ⟨Nat.prime_five, by norm_num, by norm_num, by omega, by omega, by omega, by omega,
    by omega, by norm_num, by norm_num, jacobiSym_five_7347, jacobiSym_thirteen_7347,
    jacobiSym_seventeen_7347, ?_⟩
  intro q hq p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · have hp5 : p ≡ 2 [MOD 5] :=
      (hp.of_dvd (by omega : 5 ∣ 17680)).trans (by change 7347 % 5 = 2 % 5; omega)
    have hcast : (p : ZMod 5) = 2 := by
      simpa using (ZMod.natCast_eq_natCast_iff p 2 5).mpr hp5
    rw [hcast]
    exact orderOf_two_zmod_five
  · have hp13 : p ≡ 2 [MOD 13] :=
      (hp.of_dvd (by omega : 13 ∣ 17680)).trans (by change 7347 % 13 = 2 % 13; omega)
    have hcast : (p : ZMod 13) = 2 := by
      simpa using (ZMod.natCast_eq_natCast_iff p 2 13).mpr hp13
    rw [hcast]
    exact orderOf_two_zmod_thirteen
  · have hp17 : p ≡ 3 [MOD 17] :=
      (hp.of_dvd (by omega : 17 ∣ 17680)).trans (by change 7347 % 17 = 3 % 17; omega)
    have hcast : (p : ZMod 17) = 3 := by
      simpa using (ZMod.natCast_eq_natCast_iff p 3 17).mpr hp17
    rw [hcast]
    exact orderOf_three_zmod_seventeen

/-! ### 6. Heath-Brown's Three-Prime Progression Property and Corollaries -/

/-- The statement of Heath-Brown's theorem on Artin's primitive root conjecture for prime triples
in admissible arithmetic progressions (D. R. Heath-Brown, *Quart. J. Math. Oxford Ser. (2)* 37
(1986), 27–38, Theorem 1): for any pairwise distinct primes `q₁, q₂, q₃`, modulus `L > 0`
divisible by `16 * q₁ * q₂ * q₃`, and residue `b` coprime to `L` with `gcd(b - 1, L) ∈ {2, 4}`
and Jacobi symbols `(qᵢ / b) = -1`, at least one `q ∈ {q₁, q₂, q₃}` is a primitive root modulo
infinitely many primes `p ≡ b [MOD L]`. -/
def HeathBrownThreePrimesProperty : Prop :=
  ∀ (q₁ q₂ q₃ L b : ℕ),
    q₁.Prime → q₂.Prime → q₃.Prime →
    q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
    0 < L → 16 ∣ L → q₁ ∣ L → q₂ ∣ L → q₃ ∣ L →
    b.Coprime L → ((b - 1).gcd L = 2 ∨ (b - 1).gcd L = 4) →
    jacobiSym (q₁ : ℤ) b = -1 → jacobiSym (q₂ : ℤ) b = -1 → jacobiSym (q₃ : ℤ) b = -1 →
    ∃ q ∈ ({q₁, q₂, q₃} : Finset ℕ),
      {p : ℕ | p.Prime ∧ p ≡ b [MOD L] ∧ orderOf (q : ZMod p) = p - 1}.Infinite

/-- Definitional equality for `Nat.HeathBrownThreePrimesProperty`. -/
theorem heathBrownThreePrimesProperty_def :
    HeathBrownThreePrimesProperty =
      (∀ (q₁ q₂ q₃ L b : ℕ),
        q₁.Prime → q₂.Prime → q₃.Prime →
        q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
        0 < L → 16 ∣ L → q₁ ∣ L → q₂ ∣ L → q₃ ∣ L →
        b.Coprime L → ((b - 1).gcd L = 2 ∨ (b - 1).gcd L = 4) →
        jacobiSym (q₁ : ℤ) b = -1 → jacobiSym (q₂ : ℤ) b = -1 → jacobiSym (q₃ : ℤ) b = -1 →
        ∃ q ∈ ({q₁, q₂, q₃} : Finset ℕ),
          {p : ℕ | p.Prime ∧ p ≡ b [MOD L] ∧ orderOf (q : ZMod p) = p - 1}.Infinite) :=
  rfl

@[simp, grind =]
theorem heathBrownThreePrimesProperty_iff :
    HeathBrownThreePrimesProperty ↔
      ∀ (q₁ q₂ q₃ L b : ℕ),
        q₁.Prime → q₂.Prime → q₃.Prime →
        q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
        0 < L → 16 ∣ L → q₁ ∣ L → q₂ ∣ L → q₃ ∣ L →
        b.Coprime L → ((b - 1).gcd L = 2 ∨ (b - 1).gcd L = 4) →
        jacobiSym (q₁ : ℤ) b = -1 → jacobiSym (q₂ : ℤ) b = -1 → jacobiSym (q₃ : ℤ) b = -1 →
        ∃ q ∈ ({q₁, q₂, q₃} : Finset ℕ),
          {p : ℕ | p.Prime ∧ p ≡ b [MOD L] ∧ orderOf (q : ZMod p) = p - 1}.Infinite :=
  Iff.rfl

/-- Given `Nat.HeathBrownThreePrimesProperty`, among any three pairwise distinct prime numbers
`q₁, q₂, q₃`, at least one is an Artin primitive-root base. -/
theorem HeathBrownThreePrimesProperty.exists_isArtinPrimitiveRoot_of_three_primes
    (hHB : HeathBrownThreePrimesProperty) {q₁ q₂ q₃ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₃ : q₃.Prime)
    (h₁₂ : q₁ ≠ q₂) (h₁₃ : q₁ ≠ q₃) (h₂₃ : q₂ ≠ q₃) :
    ∃ q ∈ ({q₁, q₂, q₃} : Finset ℕ), Int.IsArtinPrimitiveRoot (q : ℤ) := by
  obtain ⟨L, b, hL, h16, hq₁L, hq₂L, hq₃L, hbL, hb1L, hj₁, hj₂, hj₃⟩ :=
    exists_heathBrown_progression_of_three_primes hq₁ hq₂ hq₃ h₁₂ h₁₃ h₂₃
  obtain ⟨q, hq_mem, hinf⟩ := hHB q₁ q₂ q₃ L b hq₁ hq₂ hq₃ h₁₂ h₁₃ h₂₃ hL h16 hq₁L hq₂L hq₃L
    hbL (Or.inr hb1L) hj₁ hj₂ hj₃
  refine ⟨q, hq_mem, hinf.mono fun p hp ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hp ⊢
  exact ⟨hp.1, by simpa using hp.2.2⟩

/-- Given `Nat.HeathBrownThreePrimesProperty`, at most two prime numbers fail to be Artin
primitive-root bases. -/
theorem HeathBrownThreePrimesProperty.at_most_two_exceptional_primes
    (hHB : HeathBrownThreePrimesProperty) :
    ∃ q₁ q₂ : ℕ, ∀ q : ℕ, q.Prime → ¬ Int.IsArtinPrimitiveRoot (q : ℤ) → q = q₁ ∨ q = q₂ := by
  by_cases h1 : ∃ q₁ : ℕ, q₁.Prime ∧ ¬ Int.IsArtinPrimitiveRoot (q₁ : ℤ)
  · obtain ⟨q₁, hq₁, hnot₁⟩ := h1
    by_cases h2 : ∃ q₂ : ℕ, q₂.Prime ∧ ¬ Int.IsArtinPrimitiveRoot (q₂ : ℤ) ∧ q₂ ≠ q₁
    · obtain ⟨q₂, hq₂, hnot₂, h₂₁⟩ := h2
      refine ⟨q₁, q₂, fun q hq hnot ↦ ?_⟩
      by_contra hne
      push Not at hne
      obtain ⟨r, hr_mem, hr_artin⟩ :=
        hHB.exists_isArtinPrimitiveRoot_of_three_primes hq₁ hq₂ hq h₂₁.symm hne.1.symm hne.2.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
      rcases hr_mem with rfl | rfl | rfl
      · exact hnot₁ hr_artin
      · exact hnot₂ hr_artin
      · exact hnot hr_artin
    · push Not at h2
      exact ⟨q₁, q₁, fun q hq hnot ↦ Or.inl (h2 q hq hnot)⟩
  · push Not at h1
    refine ⟨0, 0, fun q hq hnot ↦ ?_⟩
    rw [Int.isArtinPrimitiveRoot_iff, Set.not_infinite] at hnot
    exact False.elim (h1 q hq hnot)

/-- Given `Nat.HeathBrownThreePrimesProperty`, there exist infinitely many pairs of distinct
primes `(p, q)` that are primitive roots modulo each other (`orderOf (p : ZMod q) = q - 1` and
`orderOf (q : ZMod p) = p - 1`). -/
theorem HeathBrownThreePrimesProperty.infinite_mutual_primitive_root_primes
    (hHB : HeathBrownThreePrimesProperty) :
    {pair : ℕ × ℕ | pair.1.Prime ∧ pair.2.Prime ∧ pair.1 ≠ pair.2 ∧
      orderOf (pair.1 : ZMod pair.2) = pair.2 - 1 ∧
      orderOf (pair.2 : ZMod pair.1) = pair.1 - 1}.Infinite := by
  obtain ⟨h5, h13, h17, hL, h16, h5L, h13L, h17L, hcop, hgcd, hj5, hj13, hj17, hmut⟩ :=
    heathBrown_progression_five_thirteen_seventeen
  obtain ⟨q, hq_mem, hinf⟩ := hHB 5 13 17 17680 7347 h5 h13 h17 (by decide) (by decide) (by decide)
    hL h16 h5L h13L h17L hcop (Or.inl hgcd) hj5 hj13 hj17
  have hq_prime : q.Prime := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
    rcases hq_mem with rfl | rfl | rfl <;> assumption
  have hq_dvd : q ∣ 17680 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
    rcases hq_mem with rfl | rfl | rfl <;> assumption
  refine (hinf.image (f := fun p ↦ (p, q)) (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)).mono ?_
  rintro _ ⟨p, ⟨hp, hmod, hord_qp⟩, rfl⟩
  simp only [Set.mem_ofPred_eq]
  refine ⟨hp, hq_prime, ?_, hmut q hq_mem p hmod, ?_⟩
  · intro hpq
    subst hpq
    have hdvd : p ∣ 7347 := (hmod.dvd_iff hq_dvd).mp dvd_rfl
    have h1 : p ∣ (7347 : ℕ).gcd 17680 := Nat.dvd_gcd hdvd hq_dvd
    rw [hcop.gcd_eq_one] at h1
    exact hq_prime.ne_one (Nat.dvd_one.mp h1)
  · simpa using hord_qp

end Nat
