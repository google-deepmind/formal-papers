module


public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Number
public import TauCeti.LinearAlgebra.RootSystem.NumberOfRoots

/-!
# Coxeter Numbers, Torsion Primes, and Parity--Tilting Prime Bounds

This module develops Springer--Steinberg torsion (bad) primes, good characteristics, numerical
good-prime bounds, Juteau--Mautner--Williamson parity--tilting prime bounds, and additional
Coxeter-number comparisons over `TauCeti.DynkinType.coxeterNumber` (from
`TauCeti.LinearAlgebra.RootSystem.Coxeter.Number`), together with finite-lattice group bounds on
`Finset TauCeti.DynkinType`.

For every Cartan--Killing Dynkin symbol `t : TauCeti.DynkinType`, we prove standard-rank Coxeter
and parity--tilting comparisons under `t.Valid`, the equivalence between good characteristics and
numerical good-prime bounds for primes `p : ℕ`, sufficient good-prime criteria from
`t.badPrimeBound < ℓ` and `t.coxeterNumber < ℓ`, and factorwise lattice characterizations of
`IsAboveBadPrimeBound`.

## Main declarations

- `TauCeti.DynkinType.coxeterNumber_def`: case-split formula for `TauCeti.DynkinType.coxeterNumber`.
- `TauCeti.DynkinType.IsBadPrime`: torsion (bad) primes of a Dynkin type (`∅` for `Aₙ`, `{2}` for
  `Bₙ, Cₙ, Dₙ`, `{2, 3}` for `E₆, E₇, F₄, G₂`, and `{2, 3, 5}` for `E₈`).
- `TauCeti.DynkinType.IsGoodCharacteristic`: primes that are not bad primes of a Dynkin type.
- `TauCeti.DynkinType.IsGoodPrimeBound`: numerical bound `True` (`Aₙ`), `2 < ℓ` (`Bₙ, Cₙ, Dₙ`),
  `3 < ℓ` (`E₆, E₇, F₄, G₂`), and `5 < ℓ` (`E₈`).
- `TauCeti.DynkinType.badPrimeBound`: the Juteau--Mautner--Williamson parity--tilting prime bound
  `b(Φ)` (`1` for `Aₙ`, `2` for `Bₙ, Dₙ`, `n` for `Cₙ`, `3` for `E₆, F₄, G₂`, `19` for `E₇`, and
  `31` for `E₈`).
- `TauCeti.DynkinType.groupBadPrimeBound`: finite-supremum group bound `factors.sup badPrimeBound`.
- `TauCeti.DynkinType.IsAboveBadPrimeBound`: strict group bound `groupBadPrimeBound factors < ℓ`.
- `TauCeti.DynkinType.isGoodCharacteristic_iff_isGoodPrimeBound`: for prime `p`,
  `t.IsGoodCharacteristic p ↔ t.IsGoodPrimeBound p`.
- `TauCeti.DynkinType.isAboveBadPrimeBound_iff_forall_lt`: unconditional factorwise criterion for
  `IsAboveBadPrimeBound factors ℓ`.
-/

@[expose] public section

namespace TauCeti.DynkinType

/-! ### Coxeter numbers -/

/-- Case-split formula for `TauCeti.DynkinType.coxeterNumber`. -/
theorem coxeterNumber_def (t : DynkinType) :
    t.coxeterNumber =
      match t with
      | .A n => n + 1
      | .B n | .C n => 2 * n
      | .D n => 2 * (n - 1)
      | .E6 => 12
      | .E7 => 18
      | .E8 => 30
      | .F4 => 12
      | .G2 => 6 := by
  cases t <;> simp

/-! ### Bad primes, good characteristics, and numerical good-prime bounds -/

/-- A natural number `p` is a *bad prime* (Springer--Steinberg torsion prime) of a Dynkin type `t`
if `p` is prime and belongs to `∅` for `A n`, `{2}` for `B n`, `C n`, `D n`, `{2, 3}` for `E6`,
`E7`, `F4`, `G2`, and `{2, 3, 5}` for `E8`. -/
def IsBadPrime (t : DynkinType) (p : ℕ) : Prop :=
  Nat.Prime p ∧
    match t with
    | .A _ => False
    | .B _ | .C _ | .D _ => p = 2
    | .E6 | .E7 | .F4 | .G2 => p = 2 ∨ p = 3
    | .E8 => p = 2 ∨ p = 3 ∨ p = 5

/-- Definitional characterization of `TauCeti.DynkinType.IsBadPrime`. -/
theorem isBadPrime_def (t : DynkinType) (p : ℕ) :
    t.IsBadPrime p ↔
      Nat.Prime p ∧
        match t with
        | .A _ => False
        | .B _ | .C _ | .D _ => p = 2
        | .E6 | .E7 | .F4 | .G2 => p = 2 ∨ p = 3
        | .E8 => p = 2 ∨ p = 3 ∨ p = 5 :=
  Iff.rfl

/-- Decidability of `TauCeti.DynkinType.IsBadPrime`. -/
instance instDecidablePredIsBadPrime (t : DynkinType) : DecidablePred t.IsBadPrime := fun p ↦
  match t with
  | .A _ => inferInstanceAs (Decidable (Nat.Prime p ∧ False))
  | .B _ | .C _ | .D _ => inferInstanceAs (Decidable (Nat.Prime p ∧ p = 2))
  | .E6 | .E7 | .F4 | .G2 => inferInstanceAs (Decidable (Nat.Prime p ∧ (p = 2 ∨ p = 3)))
  | .E8 => inferInstanceAs (Decidable (Nat.Prime p ∧ (p = 2 ∨ p = 3 ∨ p = 5)))

/-- Every bad prime of a Dynkin type is prime. -/
theorem IsBadPrime.prime {t : DynkinType} {p : ℕ} (h : t.IsBadPrime p) : Nat.Prime p := h.1

/-- Type `A n` has no bad primes. -/
@[simp, grind .]
theorem not_isBadPrime_A (n p : ℕ) : ¬ (A n).IsBadPrime p := fun h ↦ h.2

/-- The only bad prime of type `B n` is `2`. -/
@[simp, grind =]
theorem isBadPrime_B (n p : ℕ) : (B n).IsBadPrime p ↔ p = 2 :=
  ⟨fun h ↦ h.2, by rintro rfl; exact ⟨Nat.prime_two, rfl⟩⟩

/-- The only bad prime of type `C n` is `2`. -/
@[simp, grind =]
theorem isBadPrime_C (n p : ℕ) : (C n).IsBadPrime p ↔ p = 2 :=
  ⟨fun h ↦ h.2, by rintro rfl; exact ⟨Nat.prime_two, rfl⟩⟩

/-- The only bad prime of type `D n` is `2`. -/
@[simp, grind =]
theorem isBadPrime_D (n p : ℕ) : (D n).IsBadPrime p ↔ p = 2 :=
  ⟨fun h ↦ h.2, by rintro rfl; exact ⟨Nat.prime_two, rfl⟩⟩

/-- The bad primes of type `E6` are `2` and `3`. -/
@[simp, grind =]
theorem isBadPrime_E6 (p : ℕ) : E6.IsBadPrime p ↔ p = 2 ∨ p = 3 :=
  ⟨fun h ↦ h.2, by
    rintro (rfl | rfl)
    · exact ⟨Nat.prime_two, Or.inl rfl⟩
    · exact ⟨Nat.prime_three, Or.inr rfl⟩⟩

/-- The bad primes of type `E7` are `2` and `3`. -/
@[simp, grind =]
theorem isBadPrime_E7 (p : ℕ) : E7.IsBadPrime p ↔ p = 2 ∨ p = 3 :=
  ⟨fun h ↦ h.2, by
    rintro (rfl | rfl)
    · exact ⟨Nat.prime_two, Or.inl rfl⟩
    · exact ⟨Nat.prime_three, Or.inr rfl⟩⟩

/-- The bad primes of type `E8` are `2`, `3`, and `5`. -/
@[simp, grind =]
theorem isBadPrime_E8 (p : ℕ) : E8.IsBadPrime p ↔ p = 2 ∨ p = 3 ∨ p = 5 :=
  ⟨fun h ↦ h.2, by
    rintro (rfl | rfl | rfl)
    · exact ⟨Nat.prime_two, Or.inl rfl⟩
    · exact ⟨Nat.prime_three, Or.inr (Or.inl rfl)⟩
    · exact ⟨by decide, Or.inr (Or.inr rfl)⟩⟩

/-- The bad primes of type `F4` are `2` and `3`. -/
@[simp, grind =]
theorem isBadPrime_F4 (p : ℕ) : F4.IsBadPrime p ↔ p = 2 ∨ p = 3 :=
  ⟨fun h ↦ h.2, by
    rintro (rfl | rfl)
    · exact ⟨Nat.prime_two, Or.inl rfl⟩
    · exact ⟨Nat.prime_three, Or.inr rfl⟩⟩

/-- The bad primes of type `G2` are `2` and `3`. -/
@[simp, grind =]
theorem isBadPrime_G2 (p : ℕ) : G2.IsBadPrime p ↔ p = 2 ∨ p = 3 :=
  ⟨fun h ↦ h.2, by
    rintro (rfl | rfl)
    · exact ⟨Nat.prime_two, Or.inl rfl⟩
    · exact ⟨Nat.prime_three, Or.inr rfl⟩⟩

/-- A natural number `p` is a *good characteristic* for a Dynkin type `t` if `p` is prime and is
not a bad prime of `t`. -/
def IsGoodCharacteristic (t : DynkinType) (p : ℕ) : Prop :=
  Nat.Prime p ∧ ¬ t.IsBadPrime p

/-- Definitional unfolding of `TauCeti.DynkinType.IsGoodCharacteristic`. -/
theorem isGoodCharacteristic_def (t : DynkinType) (p : ℕ) :
    t.IsGoodCharacteristic p = (Nat.Prime p ∧ ¬ t.IsBadPrime p) :=
  rfl

/-- Decidability of `TauCeti.DynkinType.IsGoodCharacteristic`. -/
instance instDecidablePredIsGoodCharacteristic (t : DynkinType) :
    DecidablePred t.IsGoodCharacteristic := fun p ↦
  inferInstanceAs (Decidable (Nat.Prime p ∧ ¬ t.IsBadPrime p))

/-- Characterization of `t.IsGoodCharacteristic p` as `Nat.Prime p ∧ ¬ t.IsBadPrime p`. -/
@[simp, grind =]
theorem isGoodCharacteristic_iff (t : DynkinType) (p : ℕ) :
    t.IsGoodCharacteristic p ↔ Nat.Prime p ∧ ¬ t.IsBadPrime p :=
  Iff.rfl

/-- Every good characteristic of a Dynkin type is prime. -/
theorem IsGoodCharacteristic.prime {t : DynkinType} {p : ℕ} (h : t.IsGoodCharacteristic p) :
    Nat.Prime p :=
  h.1

/-- A good characteristic of a Dynkin type is never a bad prime of that type. -/
theorem IsGoodCharacteristic.not_isBadPrime {t : DynkinType} {p : ℕ}
    (h : t.IsGoodCharacteristic p) : ¬ t.IsBadPrime p :=
  h.2

/-- For a prime `p`, being a good characteristic for `t` is equivalent to not being a bad prime of
`t`. -/
theorem isGoodCharacteristic_iff_not_isBadPrime {t : DynkinType} {p : ℕ} (hp : Nat.Prime p) :
    t.IsGoodCharacteristic p ↔ ¬ t.IsBadPrime p :=
  and_iff_right hp

/-- Numerical good-prime lower bound for a Dynkin type `t`: unconditional (`True`) for `A n`,
`2 < ℓ` for `B n`, `C n`, `D n`, `3 < ℓ` for `E6`, `E7`, `F4`, `G2`, and `5 < ℓ` for `E8`. -/
def IsGoodPrimeBound : DynkinType → ℕ → Prop
  | .A _, _ => True
  | .B _, ℓ | .C _, ℓ | .D _, ℓ => 2 < ℓ
  | .E6, ℓ | .E7, ℓ | .F4, ℓ | .G2, ℓ => 3 < ℓ
  | .E8, ℓ => 5 < ℓ

/-- Definitional unfolding of `TauCeti.DynkinType.IsGoodPrimeBound`. -/
theorem isGoodPrimeBound_def (t : DynkinType) (ℓ : ℕ) :
    t.IsGoodPrimeBound ℓ =
      match t with
      | .A _ => True
      | .B _ | .C _ | .D _ => 2 < ℓ
      | .E6 | .E7 | .F4 | .G2 => 3 < ℓ
      | .E8 => 5 < ℓ := by
  cases t <;> rfl

/-- Characterization of `TauCeti.DynkinType.IsGoodPrimeBound` by Dynkin-type cases. -/
@[grind =]
theorem isGoodPrimeBound_iff (t : DynkinType) (ℓ : ℕ) :
    t.IsGoodPrimeBound ℓ ↔
      match t with
      | .A _ => True
      | .B _ | .C _ | .D _ => 2 < ℓ
      | .E6 | .E7 | .F4 | .G2 => 3 < ℓ
      | .E8 => 5 < ℓ := by
  cases t <;> rfl

/-- Decidability of `TauCeti.DynkinType.IsGoodPrimeBound`. -/
instance instDecidablePredIsGoodPrimeBound (t : DynkinType) :
    DecidablePred t.IsGoodPrimeBound := fun ℓ ↦
  match t with
  | .A _ => inferInstanceAs (Decidable True)
  | .B _ | .C _ | .D _ => inferInstanceAs (Decidable (2 < ℓ))
  | .E6 | .E7 | .F4 | .G2 => inferInstanceAs (Decidable (3 < ℓ))
  | .E8 => inferInstanceAs (Decidable (5 < ℓ))

/-- Every natural number `ℓ` satisfies the numerical good-prime bound for type `A n`. -/
@[simp, grind .] theorem isGoodPrimeBound_A (n ℓ : ℕ) : (A n).IsGoodPrimeBound ℓ := trivial

/-- The numerical good-prime bound for type `B n` is `2 < ℓ`. -/
@[simp, grind =] theorem isGoodPrimeBound_B (n ℓ : ℕ) : (B n).IsGoodPrimeBound ℓ ↔ 2 < ℓ := Iff.rfl

/-- The numerical good-prime bound for type `C n` is `2 < ℓ`. -/
@[simp, grind =] theorem isGoodPrimeBound_C (n ℓ : ℕ) : (C n).IsGoodPrimeBound ℓ ↔ 2 < ℓ := Iff.rfl

/-- The numerical good-prime bound for type `D n` is `2 < ℓ`. -/
@[simp, grind =] theorem isGoodPrimeBound_D (n ℓ : ℕ) : (D n).IsGoodPrimeBound ℓ ↔ 2 < ℓ := Iff.rfl

/-- The numerical good-prime bound for type `E6` is `3 < ℓ`. -/
@[simp, grind =] theorem isGoodPrimeBound_E6 (ℓ : ℕ) : E6.IsGoodPrimeBound ℓ ↔ 3 < ℓ := Iff.rfl

/-- The numerical good-prime bound for type `E7` is `3 < ℓ`. -/
@[simp, grind =] theorem isGoodPrimeBound_E7 (ℓ : ℕ) : E7.IsGoodPrimeBound ℓ ↔ 3 < ℓ := Iff.rfl

/-- The numerical good-prime bound for type `E8` is `5 < ℓ`. -/
@[simp, grind =] theorem isGoodPrimeBound_E8 (ℓ : ℕ) : E8.IsGoodPrimeBound ℓ ↔ 5 < ℓ := Iff.rfl

/-- The numerical good-prime bound for type `F4` is `3 < ℓ`. -/
@[simp, grind =] theorem isGoodPrimeBound_F4 (ℓ : ℕ) : F4.IsGoodPrimeBound ℓ ↔ 3 < ℓ := Iff.rfl

/-- The numerical good-prime bound for type `G2` is `3 < ℓ`. -/
@[simp, grind =] theorem isGoodPrimeBound_G2 (ℓ : ℕ) : G2.IsGoodPrimeBound ℓ ↔ 3 < ℓ := Iff.rfl

/-- Upward monotonicity of `TauCeti.DynkinType.IsGoodPrimeBound` in the numerical parameter `ℓ`. -/
theorem IsGoodPrimeBound.mono {t : DynkinType} {ℓ₁ ℓ₂ : ℕ} (h : t.IsGoodPrimeBound ℓ₁)
    (hℓ : ℓ₁ ≤ ℓ₂) : t.IsGoodPrimeBound ℓ₂ := by
  cases t with
  | A _ => trivial
  | B _ | C _ | D _ =>
    simp only [isGoodPrimeBound_B, isGoodPrimeBound_C, isGoodPrimeBound_D] at h ⊢
    omega
  | E6 | E7 | F4 | G2 =>
    simp only [isGoodPrimeBound_E6, isGoodPrimeBound_E7, isGoodPrimeBound_F4,
      isGoodPrimeBound_G2] at h ⊢
    omega
  | E8 =>
    simp only [isGoodPrimeBound_E8] at h ⊢
    omega

/-! ### Juteau--Mautner--Williamson parity--tilting prime bounds and group bounds -/

/-- The Juteau--Mautner--Williamson parity--tilting prime bound `b(Φ)` of a Dynkin type:
`1` for `A n`, `2` for `B n` and `D n`, `n` for `C n`, `3` for `E6`, `F4`, `G2`, `19` for `E7`,
and `31` for `E8`. -/
def badPrimeBound : DynkinType → ℕ
  | .A _ => 1
  | .B _ | .D _ => 2
  | .C n => n
  | .E6 | .F4 | .G2 => 3
  | .E7 => 19
  | .E8 => 31

/-- Definitional unfolding of `TauCeti.DynkinType.badPrimeBound`. -/
theorem badPrimeBound_def (t : DynkinType) :
    t.badPrimeBound =
      match t with
      | .A _ => 1
      | .B _ | .D _ => 2
      | .C n => n
      | .E6 | .F4 | .G2 => 3
      | .E7 => 19
      | .E8 => 31 :=
  rfl

/-- The parity--tilting prime bound of type `A n` is `1`. -/
@[simp, grind =] theorem badPrimeBound_A (n : ℕ) : (A n).badPrimeBound = 1 := rfl

/-- The parity--tilting prime bound of type `B n` is `2`. -/
@[simp, grind =] theorem badPrimeBound_B (n : ℕ) : (B n).badPrimeBound = 2 := rfl

/-- The parity--tilting prime bound of type `C n` is `n`. -/
@[simp, grind =] theorem badPrimeBound_C (n : ℕ) : (C n).badPrimeBound = n := rfl

/-- The parity--tilting prime bound of type `D n` is `2`. -/
@[simp, grind =] theorem badPrimeBound_D (n : ℕ) : (D n).badPrimeBound = 2 := rfl

/-- The parity--tilting prime bound of type `E6` is `3`. -/
@[simp, grind =] theorem badPrimeBound_E6 : E6.badPrimeBound = 3 := rfl

/-- The parity--tilting prime bound of type `E7` is `19`. -/
@[simp, grind =] theorem badPrimeBound_E7 : E7.badPrimeBound = 19 := rfl

/-- The parity--tilting prime bound of type `E8` is `31`. -/
@[simp, grind =] theorem badPrimeBound_E8 : E8.badPrimeBound = 31 := rfl

/-- The parity--tilting prime bound of type `F4` is `3`. -/
@[simp, grind =] theorem badPrimeBound_F4 : F4.badPrimeBound = 3 := rfl

/-- The parity--tilting prime bound of type `G2` is `3`. -/
@[simp, grind =] theorem badPrimeBound_G2 : G2.badPrimeBound = 3 := rfl

/-- The group bad-prime bound `b(Σ) = sup_{Φ ∈ Σ} b(Φ)` of a finite set of Dynkin types (with
`groupBadPrimeBound ∅ = 0`). -/
def groupBadPrimeBound (factors : Finset DynkinType) : ℕ :=
  factors.sup badPrimeBound

/-- Definitional unfolding of `TauCeti.DynkinType.groupBadPrimeBound`. -/
theorem groupBadPrimeBound_def (factors : Finset DynkinType) :
    groupBadPrimeBound factors = factors.sup badPrimeBound :=
  rfl

/-- The group bad-prime bound of the empty factor set is `0`. -/
@[simp, grind =]
theorem groupBadPrimeBound_empty : groupBadPrimeBound ∅ = 0 :=
  Finset.sup_empty

/-- The group bad-prime bound of a singleton `{t}` is `t.badPrimeBound`. -/
@[simp, grind =]
theorem groupBadPrimeBound_singleton (t : DynkinType) :
    groupBadPrimeBound {t} = t.badPrimeBound :=
  Finset.sup_singleton

/-- Inserting a Dynkin factor takes the maximum of its bound with `groupBadPrimeBound factors`. -/
@[simp, grind =]
theorem groupBadPrimeBound_insert (t : DynkinType) (factors : Finset DynkinType) :
    groupBadPrimeBound (insert t factors) = t.badPrimeBound ⊔ groupBadPrimeBound factors :=
  Finset.sup_insert

/-- The group bad-prime bound of a binary union is the maximum of the two group bounds. -/
@[simp, grind =]
theorem groupBadPrimeBound_union (factors₁ factors₂ : Finset DynkinType) :
    groupBadPrimeBound (factors₁ ∪ factors₂) =
      groupBadPrimeBound factors₁ ⊔ groupBadPrimeBound factors₂ :=
  Finset.sup_union

/-- Inclusion monotonicity of `TauCeti.DynkinType.groupBadPrimeBound` across finite sets of Dynkin
factors. -/
theorem groupBadPrimeBound_mono {factors₁ factors₂ : Finset DynkinType}
    (h : factors₁ ⊆ factors₂) :
    groupBadPrimeBound factors₁ ≤ groupBadPrimeBound factors₂ :=
  Finset.sup_mono h

/-- Every member of `factors` has parity--tilting bound at most `groupBadPrimeBound factors`. -/
theorem badPrimeBound_le_groupBadPrimeBound {factors : Finset DynkinType} {t : DynkinType}
    (ht : t ∈ factors) :
    t.badPrimeBound ≤ groupBadPrimeBound factors :=
  Finset.le_sup ht

/-- Predicate asserting that `ℓ : ℕ` lies strictly above the group bad-prime bound of `factors`,
i.e. `groupBadPrimeBound factors < ℓ`. -/
def IsAboveBadPrimeBound (factors : Finset DynkinType) (ℓ : ℕ) : Prop :=
  groupBadPrimeBound factors < ℓ

/-- Definitional unfolding of `TauCeti.DynkinType.IsAboveBadPrimeBound`. -/
theorem isAboveBadPrimeBound_def (factors : Finset DynkinType) (ℓ : ℕ) :
    IsAboveBadPrimeBound factors ℓ = (groupBadPrimeBound factors < ℓ) :=
  rfl

/-- Decidability of `TauCeti.DynkinType.IsAboveBadPrimeBound`. -/
instance instDecidablePredIsAboveBadPrimeBound (factors : Finset DynkinType) :
    DecidablePred (IsAboveBadPrimeBound factors) := fun ℓ ↦
  inferInstanceAs (Decidable (groupBadPrimeBound factors < ℓ))

/-- Characterization of `IsAboveBadPrimeBound factors ℓ` as `groupBadPrimeBound factors < ℓ`. -/
@[grind =]
theorem isAboveBadPrimeBound_iff (factors : Finset DynkinType) (ℓ : ℕ) :
    IsAboveBadPrimeBound factors ℓ ↔ groupBadPrimeBound factors < ℓ :=
  Iff.rfl

/-- For the empty factor set, `IsAboveBadPrimeBound ∅ ℓ` holds iff `0 < ℓ`. -/
@[simp, grind =]
theorem isAboveBadPrimeBound_empty_iff (ℓ : ℕ) :
    IsAboveBadPrimeBound ∅ ℓ ↔ 0 < ℓ := by
  rw [isAboveBadPrimeBound_iff, groupBadPrimeBound_empty]

/-- For a singleton `{t}`, `IsAboveBadPrimeBound {t} ℓ` holds iff `t.badPrimeBound < ℓ`. -/
@[simp, grind =]
theorem isAboveBadPrimeBound_singleton_iff (t : DynkinType) (ℓ : ℕ) :
    IsAboveBadPrimeBound {t} ℓ ↔ t.badPrimeBound < ℓ := by
  rw [isAboveBadPrimeBound_iff, groupBadPrimeBound_singleton]

/-- Characterization of `IsAboveBadPrimeBound (insert t factors) ℓ` as the conjunction of
`t.badPrimeBound < ℓ` and `IsAboveBadPrimeBound factors ℓ`. -/
@[simp, grind =]
theorem isAboveBadPrimeBound_insert_iff (t : DynkinType) (factors : Finset DynkinType) (ℓ : ℕ) :
    IsAboveBadPrimeBound (insert t factors) ℓ ↔
      t.badPrimeBound < ℓ ∧ IsAboveBadPrimeBound factors ℓ := by
  rw [isAboveBadPrimeBound_iff, groupBadPrimeBound_insert, sup_lt_iff, isAboveBadPrimeBound_iff]

/-- Characterization of `IsAboveBadPrimeBound (factors₁ ∪ factors₂) ℓ` as the conjunction of the
bounds on `factors₁` and `factors₂`. -/
@[simp, grind =]
theorem isAboveBadPrimeBound_union_iff (factors₁ factors₂ : Finset DynkinType) (ℓ : ℕ) :
    IsAboveBadPrimeBound (factors₁ ∪ factors₂) ℓ ↔
      IsAboveBadPrimeBound factors₁ ℓ ∧ IsAboveBadPrimeBound factors₂ ℓ := by
  rw [isAboveBadPrimeBound_iff, groupBadPrimeBound_union, sup_lt_iff, isAboveBadPrimeBound_iff,
    isAboveBadPrimeBound_iff]

/-! ### Coxeter comparisons and good-prime criteria -/

/-- For `n ≥ 1`, casting the Coxeter number `2 * (n - 1)` of `D n` to `ℤ` yields `2 * n - 2`. -/
theorem intCast_coxeterNumber_D {n : ℕ} (hn : 1 ≤ n) :
    (((D n).coxeterNumber : ℕ) : ℤ) = 2 * (n : ℤ) - 2 := by
  rw [coxeterNumber_D]
  omega

/-- For every valid Dynkin type, the rank is strictly less than the Coxeter number. -/
theorem rank_lt_coxeterNumber {t : DynkinType} (ht : t.Valid) : t.rank < t.coxeterNumber := by
  cases t with
  | A n =>
    simp only [rank_A, coxeterNumber_A]
    omega
  | B n =>
    simp only [valid_B] at ht
    simp only [rank_B, coxeterNumber_B]
    omega
  | C n =>
    simp only [valid_C] at ht
    simp only [rank_C, coxeterNumber_C]
    omega
  | D n =>
    simp only [valid_D] at ht
    simp only [rank_D, coxeterNumber_D]
    omega
  | E6 | E7 | E8 | F4 | G2 => simp

/-- Every valid Dynkin type has parity--tilting prime bound at least `1`. -/
theorem one_le_badPrimeBound {t : DynkinType} (ht : t.Valid) : 1 ≤ t.badPrimeBound := by
  cases t with
  | C n =>
    simp only [valid_C] at ht
    simp only [badPrimeBound_C]
    omega
  | A _ | B _ | D _ | E6 | E7 | E8 | F4 | G2 =>
    simp only [badPrimeBound_A, badPrimeBound_B, badPrimeBound_D, badPrimeBound_E6,
      badPrimeBound_E7, badPrimeBound_E8, badPrimeBound_F4, badPrimeBound_G2]
    omega

/-- Every valid Dynkin type other than `E7` and `E8` satisfies
`t.badPrimeBound < t.coxeterNumber`. -/
theorem badPrimeBound_lt_coxeterNumber {t : DynkinType} (ht : t.Valid) (hE7 : t ≠ .E7)
    (hE8 : t ≠ .E8) : t.badPrimeBound < t.coxeterNumber := by
  cases t with
  | A n =>
    simp only [valid_A] at ht
    simp only [badPrimeBound_A, coxeterNumber_A]
    omega
  | B n =>
    simp only [valid_B] at ht
    simp only [badPrimeBound_B, coxeterNumber_B]
    omega
  | C n =>
    simp only [valid_C] at ht
    simp only [badPrimeBound_C, coxeterNumber_C]
    omega
  | D n =>
    simp only [valid_D] at ht
    simp only [badPrimeBound_D, coxeterNumber_D]
    omega
  | E6 | F4 | G2 => simp
  | E7 => exact absurd rfl hE7
  | E8 => exact absurd rfl hE8

/-- In type `E7`, the parity--tilting prime bound `19` equals `E7.coxeterNumber + 1`. -/
theorem badPrimeBound_E7_eq_coxeterNumber_add_one :
    E7.badPrimeBound = E7.coxeterNumber + 1 := by
  simp

/-- In type `E8`, the parity--tilting prime bound `31` equals `E8.coxeterNumber + 1`. -/
theorem badPrimeBound_E8_eq_coxeterNumber_add_one :
    E8.badPrimeBound = E8.coxeterNumber + 1 := by
  simp

/-- For a prime `p`, `p` is not a bad prime of `t` if and only if `p` satisfies the numerical
good-prime bound `t.IsGoodPrimeBound p`. -/
theorem not_isBadPrime_iff_isGoodPrimeBound {t : DynkinType} {p : ℕ} (hp : Nat.Prime p) :
    ¬ t.IsBadPrime p ↔ t.IsGoodPrimeBound p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp4 : p ≠ 4 := by
    rintro rfl
    exact absurd hp (by decide)
  cases t with
  | A _ => simp
  | B _ | C _ | D _ =>
    simp only [isBadPrime_B, isBadPrime_C, isBadPrime_D, isGoodPrimeBound_B, isGoodPrimeBound_C,
      isGoodPrimeBound_D]
    omega
  | E6 | E7 | F4 | G2 =>
    simp only [isBadPrime_E6, isBadPrime_E7, isBadPrime_F4, isBadPrime_G2, isGoodPrimeBound_E6,
      isGoodPrimeBound_E7, isGoodPrimeBound_F4, isGoodPrimeBound_G2]
    omega
  | E8 =>
    simp only [isBadPrime_E8, isGoodPrimeBound_E8]
    omega

/-- For a prime `p`, `p` is a good characteristic for `t` if and only if `p` satisfies the
numerical good-prime bound `t.IsGoodPrimeBound p`. -/
theorem isGoodCharacteristic_iff_isGoodPrimeBound {t : DynkinType} {p : ℕ} (hp : Nat.Prime p) :
    t.IsGoodCharacteristic p ↔ t.IsGoodPrimeBound p :=
  (isGoodCharacteristic_iff_not_isBadPrime hp).trans (not_isBadPrime_iff_isGoodPrimeBound hp)

/-- If `t.badPrimeBound < ℓ` and `2 ≤ n` whenever `t = C n`, then `t.IsGoodPrimeBound ℓ` holds. -/
theorem isGoodPrimeBound_of_badPrimeBound_lt {t : DynkinType} {ℓ : ℕ} (hℓ : t.badPrimeBound < ℓ)
    (hC : ∀ n, t = .C n → 2 ≤ n) : t.IsGoodPrimeBound ℓ := by
  cases t with
  | A _ => trivial
  | B _ => exact hℓ
  | C n =>
    have hn : 2 ≤ n := hC n rfl
    simp only [badPrimeBound_C] at hℓ
    simp only [isGoodPrimeBound_C]
    omega
  | D _ => exact hℓ
  | E6 | F4 | G2 => exact hℓ
  | E7 =>
    simp only [badPrimeBound_E7] at hℓ
    simp only [isGoodPrimeBound_E7]
    omega
  | E8 =>
    simp only [badPrimeBound_E8] at hℓ
    simp only [isGoodPrimeBound_E8]
    omega

/-- For any valid Dynkin type `t`, `t.badPrimeBound < ℓ` implies `t.IsGoodPrimeBound ℓ`. -/
theorem isGoodPrimeBound_of_valid_of_badPrimeBound_lt {t : DynkinType} {ℓ : ℕ} (ht : t.Valid)
    (hℓ : t.badPrimeBound < ℓ) : t.IsGoodPrimeBound ℓ :=
  isGoodPrimeBound_of_badPrimeBound_lt hℓ (by
    rintro n rfl
    simp only [valid_C] at ht
    omega)

/-- If `p` is prime, `t.badPrimeBound < p`, and `2 ≤ n` whenever `t = C n`, then `p` is a good
characteristic for `t`. -/
theorem isGoodCharacteristic_of_badPrimeBound_lt {t : DynkinType} {p : ℕ} (hp : Nat.Prime p)
    (hp_gt : t.badPrimeBound < p) (hC : ∀ n, t = .C n → 2 ≤ n) :
    t.IsGoodCharacteristic p :=
  (isGoodCharacteristic_iff_isGoodPrimeBound hp).mpr (isGoodPrimeBound_of_badPrimeBound_lt hp_gt hC)

/-- For any valid Dynkin type `t` and prime `p`, `t.badPrimeBound < p` implies that `p` is a good
characteristic for `t`. -/
theorem isGoodCharacteristic_of_valid_of_badPrimeBound_lt {t : DynkinType} {p : ℕ} (ht : t.Valid)
    (hp : Nat.Prime p) (hp_gt : t.badPrimeBound < p) : t.IsGoodCharacteristic p :=
  (isGoodCharacteristic_iff_isGoodPrimeBound hp).mpr
    (isGoodPrimeBound_of_valid_of_badPrimeBound_lt ht hp_gt)

/-- If `t.coxeterNumber < ℓ` with `1 ≤ n` in types `B n`, `C n` and `2 ≤ n` in type `D n`, then
`t.IsGoodPrimeBound ℓ` holds. -/
theorem isGoodPrimeBound_of_coxeterNumber_lt {t : DynkinType} {ℓ : ℕ} (hℓ : t.coxeterNumber < ℓ)
    (hB : ∀ n, t = .B n → 1 ≤ n) (hC : ∀ n, t = .C n → 1 ≤ n)
    (hD : ∀ n, t = .D n → 2 ≤ n) : t.IsGoodPrimeBound ℓ := by
  cases t with
  | A _ => trivial
  | B n =>
    have hn : 1 ≤ n := hB n rfl
    simp only [coxeterNumber_B] at hℓ
    simp only [isGoodPrimeBound_B]
    omega
  | C n =>
    have hn : 1 ≤ n := hC n rfl
    simp only [coxeterNumber_C] at hℓ
    simp only [isGoodPrimeBound_C]
    omega
  | D n =>
    have hn : 2 ≤ n := hD n rfl
    simp only [coxeterNumber_D] at hℓ
    simp only [isGoodPrimeBound_D]
    omega
  | E6 | E7 | F4 | G2 =>
    simp only [coxeterNumber_E6, coxeterNumber_E7, coxeterNumber_F4, coxeterNumber_G2] at hℓ
    simp only [isGoodPrimeBound_E6, isGoodPrimeBound_E7, isGoodPrimeBound_F4, isGoodPrimeBound_G2]
    omega
  | E8 =>
    simp only [coxeterNumber_E8] at hℓ
    simp only [isGoodPrimeBound_E8]
    omega

/-- For any valid Dynkin type `t`, `t.coxeterNumber < ℓ` implies `t.IsGoodPrimeBound ℓ`. -/
theorem isGoodPrimeBound_of_valid_of_coxeterNumber_lt {t : DynkinType} {ℓ : ℕ} (ht : t.Valid)
    (hℓ : t.coxeterNumber < ℓ) : t.IsGoodPrimeBound ℓ :=
  isGoodPrimeBound_of_coxeterNumber_lt hℓ
    (by rintro n rfl; simp only [valid_B] at ht; omega)
    (by rintro n rfl; simp only [valid_C] at ht; omega)
    (by rintro n rfl; simp only [valid_D] at ht; omega)

/-- If `p` is prime and `t.coxeterNumber < p` with `1 ≤ n` in types `B n`, `C n` and `2 ≤ n` in
type `D n`, then `p` is a good characteristic for `t`. -/
theorem isGoodCharacteristic_of_coxeterNumber_lt {t : DynkinType} {p : ℕ} (hp : Nat.Prime p)
    (hp_gt : t.coxeterNumber < p) (hB : ∀ n, t = .B n → 1 ≤ n)
    (hC : ∀ n, t = .C n → 1 ≤ n) (hD : ∀ n, t = .D n → 2 ≤ n) :
    t.IsGoodCharacteristic p :=
  (isGoodCharacteristic_iff_isGoodPrimeBound hp).mpr
    (isGoodPrimeBound_of_coxeterNumber_lt hp_gt hB hC hD)

/-- For any valid Dynkin type `t` and prime `p`, `t.coxeterNumber < p` implies that `p` is a good
characteristic for `t`. -/
theorem isGoodCharacteristic_of_valid_of_coxeterNumber_lt {t : DynkinType} {p : ℕ} (ht : t.Valid)
    (hp : Nat.Prime p) (hp_gt : t.coxeterNumber < p) : t.IsGoodCharacteristic p :=
  (isGoodCharacteristic_iff_isGoodPrimeBound hp).mpr
    (isGoodPrimeBound_of_valid_of_coxeterNumber_lt ht hp_gt)

/-! ### Finite-lattice monotonicity, factorwise characterizations, and positivity -/

/-- Contravariant monotonicity of `IsAboveBadPrimeBound` under subset inclusion of Dynkin factor
sets. -/
theorem IsAboveBadPrimeBound.mono_factors {factors₁ factors₂ : Finset DynkinType} {ℓ : ℕ}
    (h : IsAboveBadPrimeBound factors₂ ℓ) (hsub : factors₁ ⊆ factors₂) :
    IsAboveBadPrimeBound factors₁ ℓ :=
  lt_of_le_of_lt (groupBadPrimeBound_mono hsub) h

/-- Covariant monotonicity of `IsAboveBadPrimeBound` in the numerical parameter `ℓ`. -/
theorem IsAboveBadPrimeBound.mono_prime {factors : Finset DynkinType} {ℓ₁ ℓ₂ : ℕ}
    (h : IsAboveBadPrimeBound factors ℓ₁) (hℓ : ℓ₁ ≤ ℓ₂) :
    IsAboveBadPrimeBound factors ℓ₂ :=
  lt_of_lt_of_le h hℓ

/-- Any `ℓ` strictly above a group bad-prime bound is positive. -/
theorem IsAboveBadPrimeBound.pos {factors : Finset DynkinType} {ℓ : ℕ}
    (h : IsAboveBadPrimeBound factors ℓ) : 0 < ℓ :=
  Nat.pos_of_ne_zero (by
    rintro rfl
    exact Nat.not_lt_zero _ h)

/-- Every factor `t ∈ factors` has `t.badPrimeBound < ℓ` whenever `IsAboveBadPrimeBound factors ℓ`
holds. -/
theorem IsAboveBadPrimeBound.badPrimeBound_lt {factors : Finset DynkinType} {ℓ : ℕ}
    (h : IsAboveBadPrimeBound factors ℓ) {t : DynkinType} (ht : t ∈ factors) :
    t.badPrimeBound < ℓ :=
  lt_of_le_of_lt (badPrimeBound_le_groupBadPrimeBound ht) h

/-- Unconditional factorwise characterization: `IsAboveBadPrimeBound factors ℓ` holds if and only
if `0 < ℓ` and `t.badPrimeBound < ℓ` for every `t ∈ factors`. -/
theorem isAboveBadPrimeBound_iff_forall_lt (factors : Finset DynkinType) (ℓ : ℕ) :
    IsAboveBadPrimeBound factors ℓ ↔ 0 < ℓ ∧ ∀ t ∈ factors, t.badPrimeBound < ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [isAboveBadPrimeBound_iff]
  · rw [isAboveBadPrimeBound_iff, groupBadPrimeBound_def, Finset.sup_lt_iff hℓ]
    exact (and_iff_right hℓ).symm

/-- For `0 < ℓ`, `IsAboveBadPrimeBound factors ℓ` holds if and only if `t.badPrimeBound < ℓ` for
all `t ∈ factors`. -/
theorem isAboveBadPrimeBound_iff_forall_lt_of_pos {factors : Finset DynkinType} {ℓ : ℕ}
    (hℓ : 0 < ℓ) :
    IsAboveBadPrimeBound factors ℓ ↔ ∀ t ∈ factors, t.badPrimeBound < ℓ := by
  rw [isAboveBadPrimeBound_iff_forall_lt, and_iff_right hℓ]

/-- For prime `p`, `IsAboveBadPrimeBound factors p` holds if and only if `t.badPrimeBound < p` for
all `t ∈ factors`. -/
theorem isAboveBadPrimeBound_iff_forall_lt_of_prime {factors : Finset DynkinType} {p : ℕ}
    (hp : Nat.Prime p) :
    IsAboveBadPrimeBound factors p ↔ ∀ t ∈ factors, t.badPrimeBound < p :=
  isAboveBadPrimeBound_iff_forall_lt_of_pos hp.pos

/-- For nonempty `factors`, `IsAboveBadPrimeBound factors ℓ` holds if and only if
`t.badPrimeBound < ℓ` for all `t ∈ factors`. -/
theorem isAboveBadPrimeBound_iff_forall_lt_of_nonempty {factors : Finset DynkinType}
    (hne : factors.Nonempty) (ℓ : ℕ) :
    IsAboveBadPrimeBound factors ℓ ↔ ∀ t ∈ factors, t.badPrimeBound < ℓ := by
  rw [isAboveBadPrimeBound_iff_forall_lt]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨t₀, ht₀⟩ := hne
  exact lt_of_le_of_lt (Nat.zero_le _) (h t₀ ht₀)

/-- If `factors` is nonempty and every `t ∈ factors` is valid, then
`1 ≤ groupBadPrimeBound factors`. -/
theorem one_le_groupBadPrimeBound_of_nonempty {factors : Finset DynkinType}
    (hne : factors.Nonempty) (hvalid : ∀ t ∈ factors, t.Valid) :
    1 ≤ groupBadPrimeBound factors := by
  obtain ⟨t₀, ht₀⟩ := hne
  exact le_trans (one_le_badPrimeBound (hvalid t₀ ht₀)) (badPrimeBound_le_groupBadPrimeBound ht₀)

/-- If `factors` is nonempty, every `t ∈ factors` is valid, and `IsAboveBadPrimeBound factors ℓ`,
then `2 ≤ ℓ`. -/
theorem IsAboveBadPrimeBound.two_le_of_nonempty {factors : Finset DynkinType} {ℓ : ℕ}
    (h : IsAboveBadPrimeBound factors ℓ) (hne : factors.Nonempty)
    (hvalid : ∀ t ∈ factors, t.Valid) :
    2 ≤ ℓ := by
  have h1 : 1 ≤ groupBadPrimeBound factors := one_le_groupBadPrimeBound_of_nonempty hne hvalid
  have hlt : groupBadPrimeBound factors < ℓ := h
  omega

/-- If `IsAboveBadPrimeBound factors ℓ`, then every valid member `t ∈ factors` satisfies the
numerical good-prime bound `t.IsGoodPrimeBound ℓ`. -/
theorem IsAboveBadPrimeBound.isGoodPrimeBound {factors : Finset DynkinType} {ℓ : ℕ}
    (h : IsAboveBadPrimeBound factors ℓ) {t : DynkinType} (ht : t ∈ factors)
    (ht_valid : t.Valid) :
    t.IsGoodPrimeBound ℓ :=
  isGoodPrimeBound_of_valid_of_badPrimeBound_lt ht_valid (h.badPrimeBound_lt ht)

/-- If `IsAboveBadPrimeBound factors ℓ` and every `t ∈ factors` is valid, then every `t ∈ factors`
satisfies `t.IsGoodPrimeBound ℓ`. -/
theorem IsAboveBadPrimeBound.forall_isGoodPrimeBound {factors : Finset DynkinType} {ℓ : ℕ}
    (h : IsAboveBadPrimeBound factors ℓ) (hvalid : ∀ t ∈ factors, t.Valid) :
    ∀ t ∈ factors, t.IsGoodPrimeBound ℓ :=
  fun _ ht ↦ h.isGoodPrimeBound ht (hvalid _ ht)

/-- If `IsAboveBadPrimeBound factors p` for a prime `p`, then `p` is a good characteristic for
every valid member `t ∈ factors`. -/
theorem IsAboveBadPrimeBound.isGoodCharacteristic {factors : Finset DynkinType} {p : ℕ}
    (h : IsAboveBadPrimeBound factors p) (hp : Nat.Prime p) {t : DynkinType} (ht : t ∈ factors)
    (ht_valid : t.Valid) :
    t.IsGoodCharacteristic p :=
  isGoodCharacteristic_of_valid_of_badPrimeBound_lt ht_valid hp (h.badPrimeBound_lt ht)

/-- If `IsAboveBadPrimeBound factors p` for a prime `p` and every `t ∈ factors` is valid, then `p`
is a good characteristic for every `t ∈ factors`. -/
theorem IsAboveBadPrimeBound.forall_isGoodCharacteristic {factors : Finset DynkinType} {p : ℕ}
    (h : IsAboveBadPrimeBound factors p) (hp : Nat.Prime p)
    (hvalid : ∀ t ∈ factors, t.Valid) :
    ∀ t ∈ factors, t.IsGoodCharacteristic p :=
  fun _ ht ↦ h.isGoodCharacteristic hp ht (hvalid _ ht)

/-! ### Explicit positive and negative witnesses -/

/-- Witness: `5` is a bad prime of `E8`. -/
theorem isBadPrime_E8_five : E8.IsBadPrime 5 := by decide

/-- Witness: `7` is not a bad prime of `E8`. -/
theorem not_isBadPrime_E8_seven : ¬ E8.IsBadPrime 7 := by simp

/-- Witness: `7` is a good characteristic for `E8`. -/
theorem isGoodCharacteristic_E8_seven : E8.IsGoodCharacteristic 7 := by decide

/-- Witness: `5` is not a good characteristic for `E8`. -/
theorem not_isGoodCharacteristic_E8_five : ¬ E8.IsGoodCharacteristic 5 :=
  fun h ↦ h.not_isBadPrime isBadPrime_E8_five

/-- Witness: `7` satisfies the numerical good-prime bound for `E8`. -/
theorem isGoodPrimeBound_E8_seven : E8.IsGoodPrimeBound 7 := by simp

/-- Witness: `5` fails the numerical good-prime bound for `E8`. -/
theorem not_isGoodPrimeBound_E8_five : ¬ E8.IsGoodPrimeBound 5 := by simp

/-- Witness: `37` lies strictly above the singleton `E8` parity--tilting prime bound `31`. -/
theorem isAboveBadPrimeBound_E8_thirtySeven : IsAboveBadPrimeBound {.E8} 37 := by simp

/-- Witness: `31` does not lie strictly above the singleton `E8` parity--tilting prime bound
`31`. -/
theorem not_isAboveBadPrimeBound_E8_thirtyOne : ¬ IsAboveBadPrimeBound {.E8} 31 := by simp

end TauCeti.DynkinType
