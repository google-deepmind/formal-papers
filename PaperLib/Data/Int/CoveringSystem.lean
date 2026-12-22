module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Data.Int.ChineseRemainder

/-!
# Covering Systems of `ℤ` and the Mirsky–Newman Theorem

This module develops periodic congruence classes over `ℤ` (`Int.CongruenceClass`, with signed
representative `residue : ℤ` and `modulus : ℕ`), the unconditional Chinese Remainder Theorem
characterization of disjointness, covering systems of `ℤ` and their harmonic density lower bound,
disjoint (exact) covering systems across `ℤ_{>0}`, `ℕ`, `ℤ`, and `Fin M`, and the root-of-unity
character-sum proof of the Mirsky–Newman–Davenport–Rado theorem.

## Main declarations

- `Int.CongruenceClass`, `Int.CongruenceClass.canonicalResidue`, `Int.CongruenceClass.Covers`,
  `Int.CongruenceClass.Disjoint`: congruence classes `a (mod m)`, canonical residue in `ℕ`, unified
  `ℤ`-coverage (`z ≡ c.residue [ZMOD c.modulus]`), and disjointness.
- `Int.CongruenceClass.disjoint_iff_not_modEq_gcd`, `Int.CongruenceClass.disjoint_iff_emod_gcd_ne`,
  `Int.CongruenceClass.disjoint_iff_forall_nat`, `Int.CongruenceClass.Disjoint.one_lt_gcd`:
  unconditional Chinese Remainder Theorem disjointness criteria and GCD lower bound.
- `Int.CongruenceClass.coveredFinset`, `Int.CongruenceClass.coveredFinsetEquiv`,
  `Int.CongruenceClass.card_coveredFinset`, `Int.CongruenceClass.IsCoveringSystem`,
  `Int.CongruenceClass.IsCoveringSystem.one_le_sum_inv_moduli`: finite covered sets in `Fin M` with
  explicit quotient equivalence, covering systems of `ℤ`, and `1 ≤ ∑ (1 / mᵢ : ℚ)`.
- `Int.CongruenceClass.CoversUniquelyPosNat`, `Int.CongruenceClass.CoversUniquelyNat`,
  `Int.CongruenceClass.CoversUniquelyInt`, `Int.CongruenceClass.CoversUniquelyFin`,
  `Int.CongruenceClass.coversUniquelyDomains_tfae`: unique coverage across `ℤ_{>0}`, `ℕ`, `ℤ`, and
  `Fin M`, and their 4-way `List.TFAE` equivalence.
- `Int.CongruenceClass.IsDisjointCoveringSystem`,
  `Int.CongruenceClass.IsDisjointCoveringSystem.disjoint`,
  `Int.CongruenceClass.isDisjointCoveringSystem_iff_toFinset`,
  `Int.CongruenceClass.IsDisjointCoveringSystem.perm_iff`,
  `Int.CongruenceClass.IsDisjointCoveringSystem.sum_inv_moduli_eq_one`,
  `Int.CongruenceClass.sum_coveredFinset_pow_eq_ite`,
  `Int.CongruenceClass.sum_ite_dvd_modulus_eq_zero`,
  `Int.CongruenceClass.IsDisjointCoveringSystem.exists_ne_and_dvd_modulus`,
  `Int.CongruenceClass.IsDisjointCoveringSystem.not_nodup_moduli`,
  `Int.CongruenceClass.IsDisjointCoveringSystem.modulus_eq_of_sorted`,
  `Int.CongruenceClass.IsDisjointCoveringSystem.modulus_eq_of_append_two`: disjoint covering
  systems, unordered `Finset` characterization, exact harmonic density, character sums, and the
  Mirsky–Newman–Davenport–Rado theorem.

## References

* Hao Pan, Li-Lu Zhao, *Clique Numbers of Graphs and Irreducible Exact m-Covers of Z*,
  arXiv:0804.0901 (2008) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace Int

/-- An arithmetic progression (or congruence class) `a (mod m)`, specified by an integer
representative `residue : ℤ` and a `modulus : ℕ`. -/
@[ext]
structure CongruenceClass where
  /-- The integer representative residue `a` of the congruence class `a (mod m)`. -/
  residue : ℤ
  /-- The modulus `m` of the congruence class `a (mod m)`. -/
  modulus : ℕ

namespace CongruenceClass

/-- Decidable equality on `Int.CongruenceClass`, decided componentwise on `residue` and
`modulus`. -/
@[instance_reducible, instance]
def instDecidableEq : DecidableEq CongruenceClass := fun x y ↦
  if h : x.residue = y.residue ∧ x.modulus = y.modulus then isTrue (CongruenceClass.ext h.1 h.2)
  else isFalse fun hxy ↦ h ⟨congrArg CongruenceClass.residue hxy,
    congrArg CongruenceClass.modulus hxy⟩

/-- `Int.CongruenceClass` is nontrivial since `0 (mod 2)` and `1 (mod 2)` have distinct residues. -/
instance instNontrivial : Nontrivial CongruenceClass :=
  ⟨⟨0, 2⟩, ⟨1, 2⟩, fun h ↦ by injection h with hr _; omega⟩

section CongruenceAndDisjointness

/-- The canonical nonnegative remainder `(c.residue % c.modulus).toNat ∈ ℕ` of `c` (the unique
natural number `< c.modulus` congruent to `c.residue` when `0 < c.modulus`). -/
def canonicalResidue (c : CongruenceClass) : ℕ := (c.residue % (c.modulus : ℤ)).toNat

/-- Definitional equality for `Int.CongruenceClass.canonicalResidue`. -/
lemma canonicalResidue_def (c : CongruenceClass) :
    c.canonicalResidue = (c.residue % (c.modulus : ℤ)).toNat := rfl

/-- For a cast natural residue `(a : ℤ)`, `canonicalResidue` agrees with `a % m` in `ℕ`. -/
@[simp, grind =] theorem canonicalResidue_natCast (a m : ℕ) :
    (⟨(a : ℤ), m⟩ : CongruenceClass).canonicalResidue = a % m := by
  simp only [canonicalResidue, ← Int.natCast_emod, Int.toNat_natCast]

/-- When `0 < c.modulus`, `c.canonicalResidue` is strictly less than `c.modulus`. -/
theorem canonicalResidue_lt {c : CongruenceClass} (hm : 0 < c.modulus) :
    c.canonicalResidue < c.modulus :=
  (Int.toNat_lt (Int.emod_nonneg _ (Nat.cast_pos.mpr hm).ne')).mpr
    (Int.emod_lt_of_pos _ (Nat.cast_pos.mpr hm))

/-- When `0 < c.modulus`, casting `c.canonicalResidue` to `ℤ` recovers `c.residue % c.modulus`. -/
theorem natCast_canonicalResidue {c : CongruenceClass} (hm : 0 < c.modulus) :
    (c.canonicalResidue : ℤ) = c.residue % c.modulus :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_pos.mpr hm).ne')

/-- An integer `z : ℤ` is covered by `c` if `z ≡ c.residue [ZMOD c.modulus]` (`z = c.residue` at
modulus `0`). -/
def Covers (c : CongruenceClass) (z : ℤ) : Prop := z ≡ c.residue [ZMOD (c.modulus : ℤ)]

/-- Definitional equality for `Int.CongruenceClass.Covers`. -/
lemma covers_def (c : CongruenceClass) (z : ℤ) :
    c.Covers z = (z ≡ c.residue [ZMOD (c.modulus : ℤ)]) := rfl

/-- Characterization of `Int.CongruenceClass.Covers` as integer congruence modulo `c.modulus`. -/
@[simp, grind =]
lemma covers_iff (c : CongruenceClass) (z : ℤ) :
    c.Covers z ↔ z ≡ c.residue [ZMOD (c.modulus : ℤ)] := Iff.rfl

/-- Decidability of `Int.CongruenceClass.Covers`. -/
instance instDecidableCovers (c : CongruenceClass) (z : ℤ) : Decidable (c.Covers z) :=
  inferInstanceAs (Decidable (z ≡ c.residue [ZMOD (c.modulus : ℤ)]))

/-- Every congruence class covers its own representative residue. -/
theorem covers_residue (c : CongruenceClass) : c.Covers c.residue := Int.ModEq.refl c.residue

/-- For `0 < c.modulus`, `c` covers `(n : ℤ)` iff `n % c.modulus = c.canonicalResidue`. -/
theorem covers_natCast_iff_mod_eq {c : CongruenceClass} (hm : 0 < c.modulus) (n : ℕ) :
    c.Covers (n : ℤ) ↔ n % c.modulus = c.canonicalResidue := by
  rw [covers_iff, Int.ModEq, ← Int.natCast_emod, ← natCast_canonicalResidue hm]
  exact Nat.cast_inj

/-- Periodicity of coverage: if `(c.modulus : ℤ) ∣ M`, `c` covers `z + M` iff `c` covers `z`. -/
theorem covers_add_multiple_iff {c : CongruenceClass} {M : ℤ} (h : (c.modulus : ℤ) ∣ M) (z : ℤ) :
    c.Covers (z + M) ↔ c.Covers z := by
  rcases h with ⟨k, rfl⟩; simp only [covers_iff, Int.ModEq, Int.add_mul_emod_self_left]

/-- Canonical `toNat` remainder reduction: if `0 < M` and `c.modulus ∣ M`, then `c` covers
`(z % M).toNat` if and only if `c` covers `z`. -/
theorem covers_emod_toNat_iff {c : CongruenceClass} {M : ℕ} (hM : 0 < M)
    (h : c.modulus ∣ M) (z : ℤ) : c.Covers ((z % (M : ℤ)).toNat : ℤ) ↔ c.Covers z := by
  have hmod : ((z % (M : ℤ)).toNat : ℤ) ≡ z [ZMOD (c.modulus : ℤ)] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg z (Nat.cast_pos.mpr hM).ne')]
    exact (Int.mod_modEq z M).of_dvd (Int.natCast_dvd_natCast.mpr h)
  exact ⟨hmod.symm.trans, hmod.trans⟩

/-- Canonical `natAbs` remainder reduction: if `0 < M` and `c.modulus ∣ M`, then `c` covers
`|(z % M)|` if and only if `c` covers `z`. -/
theorem covers_emod_natAbs_iff {c : CongruenceClass} {M : ℕ} (hM : 0 < M)
    (h : c.modulus ∣ M) (z : ℤ) : c.Covers ((z % (M : ℤ)).natAbs : ℤ) ↔ c.Covers z := by
  have hnn := Int.emod_nonneg z (Nat.cast_pos.mpr hM).ne'
  rw [show (z % (M : ℤ)).natAbs = (z % (M : ℤ)).toNat by omega, covers_emod_toNat_iff hM h z]

/-- Two congruence classes `c₁, c₂` are disjoint if no integer belongs to both. -/
def Disjoint (c₁ c₂ : CongruenceClass) : Prop := ∀ z : ℤ, ¬ (c₁.Covers z ∧ c₂.Covers z)

/-- Definitional equality for `Int.CongruenceClass.Disjoint`. -/
lemma disjoint_def (c₁ c₂ : CongruenceClass) :
    c₁.Disjoint c₂ = ∀ z : ℤ, ¬ (c₁.Covers z ∧ c₂.Covers z) := rfl

/-- Characterization of `Int.CongruenceClass.Disjoint` as having no common covered integer. -/
@[simp, grind =]
lemma disjoint_iff (c₁ c₂ : CongruenceClass) :
    c₁.Disjoint c₂ ↔ ∀ z : ℤ, ¬ (c₁.Covers z ∧ c₂.Covers z) := Iff.rfl

/-- Unconditional Chinese Remainder Theorem characterization of disjointness: two congruence classes
`c₁, c₂` (with arbitrary integer residues and natural moduli, including `0`) are disjoint if and
only if their residues are not congruent modulo `gcd(c₁.modulus, c₂.modulus)`. -/
theorem disjoint_iff_not_modEq_gcd (c₁ c₂ : CongruenceClass) :
    c₁.Disjoint c₂ ↔ ¬ (c₁.residue ≡ c₂.residue [ZMOD (Nat.gcd c₁.modulus c₂.modulus : ℤ)]) := by
  rw [disjoint_iff, ← not_exists]
  exact not_congr (by simpa only [covers_iff, Int.gcd_natCast_natCast] using
    Int.exists_modEq_and_modEq_iff_modEq_gcd (m := c₁.modulus) (n := c₂.modulus))

/-- Remainder characterization of disjointness: two congruence classes are disjoint if and only if
their integer residues have distinct Euclidean remainders modulo `gcd(c₁.modulus, c₂.modulus)`. -/
theorem disjoint_iff_emod_gcd_ne (c₁ c₂ : CongruenceClass) :
    c₁.Disjoint c₂ ↔ c₁.residue % (Nat.gcd c₁.modulus c₂.modulus : ℤ) ≠
      c₂.residue % (Nat.gcd c₁.modulus c₂.modulus : ℤ) :=
  disjoint_iff_not_modEq_gcd c₁ c₂

/-- Decidability of `Int.CongruenceClass.Disjoint` via the GCD remainder criterion. -/
instance instDecidableRelDisjoint : DecidableRel CongruenceClass.Disjoint := fun c₁ c₂ ↦
  decidable_of_iff _ (disjoint_iff_emod_gcd_ne c₁ c₂).symm

/-- When both moduli are positive, disjointness over `ℤ` is equivalent to disjointness over `ℕ`. -/
theorem disjoint_iff_forall_nat {c₁ c₂ : CongruenceClass}
    (h₁ : 0 < c₁.modulus) (h₂ : 0 < c₂.modulus) :
    c₁.Disjoint c₂ ↔ ∀ n : ℕ, ¬ (c₁.Covers (n : ℤ) ∧ c₂.Covers (n : ℤ)) := by
  refine ⟨fun h n hn ↦ h n hn, fun h z ⟨hz₁, hz₂⟩ ↦ ?_⟩
  have hM : 0 < Nat.lcm c₁.modulus c₂.modulus := Nat.lcm_pos h₁ h₂
  exact h (z % (Nat.lcm c₁.modulus c₂.modulus : ℤ)).toNat
    ⟨(covers_emod_toNat_iff hM (Nat.dvd_lcm_left _ _) z).mpr hz₁,
      (covers_emod_toNat_iff hM (Nat.dvd_lcm_right _ _) z).mpr hz₂⟩

/-- If two congruence classes are disjoint and the first modulus is positive, then the greatest
common divisor of their moduli is strictly greater than `1`. -/
theorem Disjoint.one_lt_gcd {c₁ c₂ : CongruenceClass} (h : c₁.Disjoint c₂)
    (h₁ : 0 < c₁.modulus) : 1 < Nat.gcd c₁.modulus c₂.modulus := by
  have hpos : 0 < Nat.gcd c₁.modulus c₂.modulus := Nat.gcd_pos_of_pos_left c₂.modulus h₁
  have hne := (disjoint_iff_emod_gcd_ne c₁ c₂).mp h
  by_contra hle
  have hgcd1 : Nat.gcd c₁.modulus c₂.modulus = 1 := by omega
  rw [hgcd1, Nat.cast_one, Int.emod_one, Int.emod_one] at hne; exact hne rfl

/-- The congruence class `0 (mod 1)` covers `0`. -/
theorem covers_zero_one : (⟨0, 1⟩ : CongruenceClass).Covers 0 := by decide

/-- The congruence class `0 (mod 2)` does not cover `1`. -/
theorem not_covers_one_zero_two : ¬ (⟨0, 2⟩ : CongruenceClass).Covers 1 := by decide

/-- Positive witness for `Int.CongruenceClass.Covers`. -/
theorem exists_covers : ∃ (c : CongruenceClass) (z : ℤ), c.Covers z := ⟨⟨0, 1⟩, 0, covers_zero_one⟩

/-- Negative witness for `Int.CongruenceClass.Covers`. -/
theorem exists_not_covers : ∃ (c : CongruenceClass) (z : ℤ), ¬ c.Covers z :=
  ⟨⟨0, 2⟩, 1, not_covers_one_zero_two⟩

/-- The congruence classes `0 (mod 2)` and `1 (mod 2)` are disjoint. -/
theorem disjoint_zero_two_one_two : CongruenceClass.Disjoint ⟨0, 2⟩ ⟨1, 2⟩ := by decide

/-- The congruence classes `-1 (mod 2)` and `0 (mod 2)` are disjoint. -/
theorem disjoint_neg_one_two_zero_two : CongruenceClass.Disjoint ⟨-1, 2⟩ ⟨0, 2⟩ := by decide

/-- The congruence classes `0 (mod 2)` and `0 (mod 3)` are not disjoint. -/
theorem not_disjoint_zero_two_zero_three : ¬ CongruenceClass.Disjoint ⟨0, 2⟩ ⟨0, 3⟩ := by decide

/-- Positive witness for `Int.CongruenceClass.Disjoint` on distinct congruence classes. -/
theorem exists_disjoint : ∃ c₁ c₂ : CongruenceClass, c₁ ≠ c₂ ∧ c₁.Disjoint c₂ :=
  ⟨⟨0, 2⟩, ⟨1, 2⟩, by decide, disjoint_zero_two_one_two⟩

/-- Negative witness for `Int.CongruenceClass.Disjoint` on distinct congruence classes. -/
theorem exists_not_disjoint : ∃ c₁ c₂ : CongruenceClass, c₁ ≠ c₂ ∧ ¬ c₁.Disjoint c₂ :=
  ⟨⟨0, 2⟩, ⟨0, 3⟩, by decide, not_disjoint_zero_two_zero_three⟩

end CongruenceAndDisjointness

section CoveringSystems

/-- The list of moduli of a sequence of congruence classes. -/
def moduli (S : List CongruenceClass) : List ℕ := S.map CongruenceClass.modulus

/-- Definitional equality for `Int.CongruenceClass.moduli`. -/
lemma moduli_def (S : List CongruenceClass) : moduli S = S.map CongruenceClass.modulus := rfl

/-- The list of moduli of the empty sequence is empty. -/
@[simp, grind =]
lemma moduli_nil : moduli [] = [] := rfl

/-- The list of moduli of `c :: S` is `c.modulus :: moduli S`. -/
@[simp, grind =]
lemma moduli_cons (c : CongruenceClass) (S : List CongruenceClass) :
    moduli (c :: S) = c.modulus :: moduli S := rfl

/-- The length of `moduli S` equals the length of `S`. -/
@[simp, grind =]
lemma length_moduli (S : List CongruenceClass) : (moduli S).length = S.length :=
  List.length_map CongruenceClass.modulus

/-- The least common multiple of all moduli in a sequence of congruence classes `S`. -/
def lcmModuli (S : List CongruenceClass) : ℕ := (moduli S).foldr Nat.lcm 1

/-- Definitional equality for `Int.CongruenceClass.lcmModuli`. -/
lemma lcmModuli_def (S : List CongruenceClass) : lcmModuli S = (moduli S).foldr Nat.lcm 1 := rfl

/-- The least common multiple of the moduli of the empty sequence is `1`. -/
@[simp, grind =]
lemma lcmModuli_nil : lcmModuli [] = 1 := rfl

/-- The least common multiple of the moduli of `c :: S` is `Nat.lcm c.modulus (lcmModuli S)`. -/
@[simp, grind =]
lemma lcmModuli_cons (c : CongruenceClass) (S : List CongruenceClass) :
    lcmModuli (c :: S) = Nat.lcm c.modulus (lcmModuli S) := rfl

/-- Every congruence class in `S` has modulus dividing `lcmModuli S`. -/
theorem dvd_lcmModuli {S : List CongruenceClass} {c : CongruenceClass} (hc : c ∈ S) :
    c.modulus ∣ lcmModuli S := by
  induction S with
  | nil => contradiction
  | cons d S ih =>
    exact (List.mem_cons.mp hc).elim (fun h ↦ h ▸ Nat.dvd_lcm_left d.modulus (lcmModuli S))
      fun h ↦ (ih h).trans (Nat.dvd_lcm_right _ _)

/-- If every congruence class in `S` has positive modulus, then `0 < lcmModuli S`. -/
theorem lcmModuli_pos {S : List CongruenceClass} (hpos : ∀ c ∈ S, 0 < c.modulus) :
    0 < lcmModuli S := by
  induction S with
  | nil => decide
  | cons c S ih =>
    exact Nat.lcm_pos (hpos c List.mem_cons_self)
      (ih fun d hd ↦ hpos d (List.mem_cons_of_mem c hd))

/-- A sequence `S` covers all integers if every `z : ℤ` belongs to `S[i]` for some index `i`. -/
def CoversAllInt (S : List CongruenceClass) : Prop :=
  ∀ z : ℤ, ∃ i : Fin S.length, (S.get i).Covers z

/-- Definitional equality for `Int.CongruenceClass.CoversAllInt`. -/
lemma coversAllInt_def (S : List CongruenceClass) :
    CoversAllInt S = ∀ z : ℤ, ∃ i : Fin S.length, (S.get i).Covers z := rfl

/-- Characterization of `Int.CongruenceClass.CoversAllInt` by pointwise coverage on `ℤ`. -/
@[simp, grind =]
lemma coversAllInt_iff (S : List CongruenceClass) :
    CoversAllInt S ↔ ∀ z : ℤ, ∃ i : Fin S.length, (S.get i).Covers z := Iff.rfl

/-- A sequence `S` covers all of `Fin M` if every `x : Fin M` belongs to `S[i]` for some `i`. -/
def CoversAllFin (S : List CongruenceClass) (M : ℕ) : Prop :=
  ∀ x : Fin M, ∃ i : Fin S.length, (S.get i).Covers (x.val : ℤ)

/-- Definitional equality for `Int.CongruenceClass.CoversAllFin`. -/
lemma coversAllFin_def (S : List CongruenceClass) (M : ℕ) :
    CoversAllFin S M = ∀ x : Fin M, ∃ i : Fin S.length, (S.get i).Covers (x.val : ℤ) := rfl

/-- Characterization of `Int.CongruenceClass.CoversAllFin` by pointwise coverage on `Fin M`. -/
@[simp, grind =]
lemma coversAllFin_iff (S : List CongruenceClass) (M : ℕ) :
    CoversAllFin S M ↔ ∀ x : Fin M, ∃ i : Fin S.length, (S.get i).Covers (x.val : ℤ) := Iff.rfl

/-- Any sequence covering all of `ℤ` covers all of `Fin M` for every `M : ℕ`. -/
theorem coversAllFin_of_coversAllInt {S : List CongruenceClass} {M : ℕ}
    (h : CoversAllInt S) : CoversAllFin S M := fun x ↦ h (x.val : ℤ)

/-- A covering system of `ℤ` is a sequence of congruence classes with positive moduli that covers
every integer `z : ℤ`. -/
def IsCoveringSystem (S : List CongruenceClass) : Prop :=
  (∀ c ∈ S, 0 < c.modulus) ∧ CoversAllInt S

/-- Definitional equality for `Int.CongruenceClass.IsCoveringSystem`. -/
lemma isCoveringSystem_def (S : List CongruenceClass) :
    IsCoveringSystem S = ((∀ c ∈ S, 0 < c.modulus) ∧ CoversAllInt S) := rfl

/-- Characterization of `Int.CongruenceClass.IsCoveringSystem` via positive moduli and
`CoversAllInt`. -/
@[simp, grind =]
lemma isCoveringSystem_iff (S : List CongruenceClass) :
    IsCoveringSystem S ↔ (∀ c ∈ S, 0 < c.modulus) ∧ CoversAllInt S := Iff.rfl

/-- A sequence `S` uniquely covers all positive natural numbers if every `n > 0` belongs to `S[i]`
for a unique index `i`. -/
def CoversUniquelyPosNat (S : List CongruenceClass) : Prop :=
  ∀ n : ℕ, 0 < n → ∃! i : Fin S.length, (S.get i).Covers (n : ℤ)

/-- Definitional equality for `Int.CongruenceClass.CoversUniquelyPosNat`. -/
lemma coversUniquelyPosNat_def (S : List CongruenceClass) :
    CoversUniquelyPosNat S = ∀ n : ℕ, 0 < n → ∃! i : Fin S.length, (S.get i).Covers (n : ℤ) := rfl

/-- Characterization of `Int.CongruenceClass.CoversUniquelyPosNat` by unique coverage of positive
natural numbers. -/
@[simp, grind =]
lemma coversUniquelyPosNat_iff (S : List CongruenceClass) :
    CoversUniquelyPosNat S ↔ ∀ n : ℕ, 0 < n → ∃! i : Fin S.length, (S.get i).Covers (n : ℤ) :=
  Iff.rfl

/-- A sequence `S` uniquely covers all natural numbers if every `n : ℕ` belongs to `S[i]` for a
unique index `i`. -/
def CoversUniquelyNat (S : List CongruenceClass) : Prop :=
  ∀ n : ℕ, ∃! i : Fin S.length, (S.get i).Covers (n : ℤ)

/-- Definitional equality for `Int.CongruenceClass.CoversUniquelyNat`. -/
lemma coversUniquelyNat_def (S : List CongruenceClass) :
    CoversUniquelyNat S = ∀ n : ℕ, ∃! i : Fin S.length, (S.get i).Covers (n : ℤ) := rfl

/-- Characterization of `Int.CongruenceClass.CoversUniquelyNat` by unique coverage on `ℕ`. -/
@[simp, grind =]
lemma coversUniquelyNat_iff (S : List CongruenceClass) :
    CoversUniquelyNat S ↔ ∀ n : ℕ, ∃! i : Fin S.length, (S.get i).Covers (n : ℤ) := Iff.rfl

/-- A sequence `S` uniquely covers all integers if every `z : ℤ` belongs to `S[i]` for a unique
index `i`. -/
def CoversUniquelyInt (S : List CongruenceClass) : Prop :=
  ∀ z : ℤ, ∃! i : Fin S.length, (S.get i).Covers z

/-- Definitional equality for `Int.CongruenceClass.CoversUniquelyInt`. -/
lemma coversUniquelyInt_def (S : List CongruenceClass) :
    CoversUniquelyInt S = ∀ z : ℤ, ∃! i : Fin S.length, (S.get i).Covers z := rfl

/-- Characterization of `Int.CongruenceClass.CoversUniquelyInt` by unique coverage on `ℤ`. -/
@[simp, grind =]
lemma coversUniquelyInt_iff (S : List CongruenceClass) :
    CoversUniquelyInt S ↔ ∀ z : ℤ, ∃! i : Fin S.length, (S.get i).Covers z := Iff.rfl

/-- A sequence `S` uniquely covers `Fin M` if every `x : Fin M` belongs to `S[i]` for a unique
index `i`. -/
def CoversUniquelyFin (S : List CongruenceClass) (M : ℕ) : Prop :=
  ∀ x : Fin M, ∃! i : Fin S.length, (S.get i).Covers (x.val : ℤ)

/-- Definitional equality for `Int.CongruenceClass.CoversUniquelyFin`. -/
lemma coversUniquelyFin_def (S : List CongruenceClass) (M : ℕ) :
    CoversUniquelyFin S M = ∀ x : Fin M, ∃! i : Fin S.length, (S.get i).Covers (x.val : ℤ) := rfl

/-- Characterization of `Int.CongruenceClass.CoversUniquelyFin` by unique coverage on `Fin M`. -/
@[simp, grind =]
lemma coversUniquelyFin_iff (S : List CongruenceClass) (M : ℕ) :
    CoversUniquelyFin S M ↔ ∀ x : Fin M, ∃! i : Fin S.length, (S.get i).Covers (x.val : ℤ) :=
  Iff.rfl

private lemma coversUniquelyFin_of_coversUniquelyPosNat {S : List CongruenceClass} {M : ℕ}
    (hM : 0 < M) (hdvd : ∀ c ∈ S, c.modulus ∣ M) (h : CoversUniquelyPosNat S) :
    CoversUniquelyFin S M := fun x ↦ by
  obtain ⟨i, hi, huniq⟩ := h (x.val + M) (Nat.add_pos_right x.val hM)
  have hcov (j : Fin S.length) :
      (S.get j).Covers ((x.val + M : ℕ) : ℤ) ↔ (S.get j).Covers x.val := by
    rw [Nat.cast_add]
    exact covers_add_multiple_iff (Int.natCast_dvd_natCast.mpr (hdvd _ (S.get_mem j))) x.val
  exact ⟨i, (hcov i).mp hi, fun j hj ↦ huniq j ((hcov j).mpr hj)⟩

private lemma coversUniquelyInt_of_coversUniquelyFin {S : List CongruenceClass} {M : ℕ}
    (hM : 0 < M) (hdvd : ∀ c ∈ S, c.modulus ∣ M) (h : CoversUniquelyFin S M) :
    CoversUniquelyInt S := fun z ↦ by
  have hM0 : (0 : ℤ) < M := Nat.cast_pos.mpr hM
  obtain ⟨i, hi, huniq⟩ := h ⟨(z % (M : ℤ)).toNat,
    (Int.toNat_lt (Int.emod_nonneg z hM0.ne')).mpr (Int.emod_lt_of_pos z hM0)⟩
  have hcov (j : Fin S.length) := covers_emod_toNat_iff hM (hdvd _ (S.get_mem j)) z
  exact ⟨i, (hcov i).mp hi, fun j hj ↦ huniq j ((hcov j).mpr hj)⟩

private lemma coversUniquelyNat_of_coversUniquelyInt {S : List CongruenceClass}
    (h : CoversUniquelyInt S) : CoversUniquelyNat S := fun n ↦ h (n : ℤ)

private lemma coversUniquelyPosNat_of_coversUniquelyNat {S : List CongruenceClass}
    (h : CoversUniquelyNat S) : CoversUniquelyPosNat S := fun n _ ↦ h n

/-- Four-way equivalence (`List.TFAE`) between unique coverage of positive integers, natural
numbers, integers, and `Fin M` for any positive common multiple `M` of the moduli of `S`. -/
theorem coversUniquelyDomains_tfae {S : List CongruenceClass} {M : ℕ} (hM : 0 < M)
    (hdvd : ∀ c ∈ S, c.modulus ∣ M) :
    List.TFAE [CoversUniquelyPosNat S, CoversUniquelyNat S,
      CoversUniquelyInt S, CoversUniquelyFin S M] := by
  tfae_have 1 → 4 := coversUniquelyFin_of_coversUniquelyPosNat hM hdvd
  tfae_have 4 → 3 := coversUniquelyInt_of_coversUniquelyFin hM hdvd
  tfae_have 3 → 2 := coversUniquelyNat_of_coversUniquelyInt
  tfae_have 2 → 1 := coversUniquelyPosNat_of_coversUniquelyNat
  tfae_finish

/-- If every congruence class in `S` has a positive modulus, unique coverage on `ℤ_{>0}` is
equivalent to unique coverage on `ℕ`. -/
theorem coversUniquelyPosNat_iff_coversUniquelyNat {S : List CongruenceClass}
    (hpos : ∀ c ∈ S, 0 < c.modulus) : CoversUniquelyPosNat S ↔ CoversUniquelyNat S :=
  (coversUniquelyDomains_tfae (lcmModuli_pos hpos) fun _ hc ↦ dvd_lcmModuli hc).out 1 2

/-- If every congruence class in `S` has a positive modulus, unique coverage on `ℤ_{>0}` is
equivalent to unique coverage on `ℤ`. -/
theorem coversUniquelyPosNat_iff_coversUniquelyInt {S : List CongruenceClass}
    (hpos : ∀ c ∈ S, 0 < c.modulus) : CoversUniquelyPosNat S ↔ CoversUniquelyInt S :=
  (coversUniquelyDomains_tfae (lcmModuli_pos hpos) fun _ hc ↦ dvd_lcmModuli hc).out 1 3

/-- A disjoint covering system of `ℤ` is a finite sequence of congruence classes with positive
moduli such that every integer `z : ℤ` belongs to a unique congruence class in the sequence. -/
def IsDisjointCoveringSystem (S : List CongruenceClass) : Prop :=
  (∀ c ∈ S, 0 < c.modulus) ∧ CoversUniquelyInt S

/-- Definitional equality for `Int.CongruenceClass.IsDisjointCoveringSystem`. -/
lemma isDisjointCoveringSystem_def (S : List CongruenceClass) :
    IsDisjointCoveringSystem S = ((∀ c ∈ S, 0 < c.modulus) ∧ CoversUniquelyInt S) := rfl

/-- Characterization of `Int.CongruenceClass.IsDisjointCoveringSystem` via positive moduli and
`CoversUniquelyInt`. -/
@[simp, grind =]
lemma isDisjointCoveringSystem_iff (S : List CongruenceClass) :
    IsDisjointCoveringSystem S ↔ (∀ c ∈ S, 0 < c.modulus) ∧ CoversUniquelyInt S := Iff.rfl

/-- Characterization of `IsDisjointCoveringSystem` via unique coverage on `ℤ_{>0}`. -/
theorem isDisjointCoveringSystem_iff_coversUniquelyPosNat (S : List CongruenceClass) :
    IsDisjointCoveringSystem S ↔ (∀ c ∈ S, 0 < c.modulus) ∧ CoversUniquelyPosNat S :=
  ⟨fun ⟨hpos, h⟩ ↦ ⟨hpos, (coversUniquelyPosNat_iff_coversUniquelyInt hpos).mpr h⟩,
    fun ⟨hpos, h⟩ ↦ ⟨hpos, (coversUniquelyPosNat_iff_coversUniquelyInt hpos).mp h⟩⟩

/-- Characterization of `IsDisjointCoveringSystem` via unique coverage on `ℕ`. -/
theorem isDisjointCoveringSystem_iff_coversUniquelyNat (S : List CongruenceClass) :
    IsDisjointCoveringSystem S ↔ (∀ c ∈ S, 0 < c.modulus) ∧ CoversUniquelyNat S :=
  ⟨fun ⟨hpos, h⟩ ↦ ⟨hpos, coversUniquelyNat_of_coversUniquelyInt h⟩,
    fun ⟨hpos, h⟩ ↦ ⟨hpos, (coversUniquelyPosNat_iff_coversUniquelyInt hpos).mp
      (coversUniquelyPosNat_of_coversUniquelyNat h)⟩⟩

/-- Characterization of `IsDisjointCoveringSystem` via unique coverage on `Fin M` for any positive
common multiple `M` of the moduli of `S`. -/
theorem isDisjointCoveringSystem_iff_coversUniquelyFin {S : List CongruenceClass} {M : ℕ}
    (hM : 0 < M) (hdvd : ∀ c ∈ S, c.modulus ∣ M) :
    IsDisjointCoveringSystem S ↔ (∀ c ∈ S, 0 < c.modulus) ∧ CoversUniquelyFin S M :=
  ⟨fun ⟨hpos, h⟩ ↦ ⟨hpos, ((coversUniquelyDomains_tfae hM hdvd).out 3 4).mp h⟩,
    fun ⟨hpos, h⟩ ↦ ⟨hpos, coversUniquelyInt_of_coversUniquelyFin hM hdvd h⟩⟩

private lemma nodup_of_coversUniquelyInt {S : List CongruenceClass} (h : CoversUniquelyInt S) :
    S.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro i j hij
  have hself : (S.get i).Covers (S.get i).residue := covers_residue (S.get i)
  obtain ⟨_, -, huniq⟩ := h (S.get i).residue
  exact (huniq i hself).trans (huniq j (hij ▸ hself)).symm

/-- Equivalence between `CoversUniquelyInt` on `S` and `S.Nodup` with unique coverage on
`S.toFinset`. -/
theorem coversUniquelyInt_iff_toFinset (S : List CongruenceClass) :
    CoversUniquelyInt S ↔
      S.Nodup ∧ ∀ z : ℤ, ∃! c : CongruenceClass, c ∈ S.toFinset ∧ c.Covers z := by
  refine ⟨fun h ↦ ⟨nodup_of_coversUniquelyInt h, fun z ↦ ?_⟩, fun ⟨hnod, h⟩ z ↦ ?_⟩
  · obtain ⟨i, hi, huniq⟩ := h z
    refine ⟨S.get i, ⟨List.mem_toFinset.mpr (S.get_mem i), hi⟩, fun c ⟨hc, hcz⟩ ↦ ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hc)
    rw [huniq j hcz]
  · obtain ⟨c, ⟨hc, hcz⟩, huniq⟩ := h z
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hc)
    exact ⟨i, hcz, fun j hjz ↦ (List.nodup_iff_injective_get.mp hnod)
      (huniq (S.get j) ⟨List.mem_toFinset.mpr (S.get_mem j), hjz⟩)⟩

/-- Every disjoint covering system has pairwise distinct congruence-class entries (`S.Nodup`). -/
theorem IsDisjointCoveringSystem.nodup {S : List CongruenceClass} (h : IsDisjointCoveringSystem S) :
    S.Nodup := nodup_of_coversUniquelyInt h.2

/-- Unordered finite-set characterization of `IsDisjointCoveringSystem`: `S.Nodup`, positive moduli
on `S.toFinset`, and unique coverage of every `z : ℤ` in `S.toFinset`. -/
theorem isDisjointCoveringSystem_iff_toFinset (S : List CongruenceClass) :
    IsDisjointCoveringSystem S ↔ S.Nodup ∧ (∀ c ∈ S.toFinset, 0 < c.modulus) ∧
      ∀ z : ℤ, ∃! c : CongruenceClass, c ∈ S.toFinset ∧ c.Covers z := by
  rw [isDisjointCoveringSystem_iff, coversUniquelyInt_iff_toFinset]
  simp only [List.mem_toFinset]; tauto

/-- Permutation invariance of `IsDisjointCoveringSystem`. -/
theorem IsDisjointCoveringSystem.perm_iff {S₁ S₂ : List CongruenceClass} (hp : S₁.Perm S₂) :
    IsDisjointCoveringSystem S₁ ↔ IsDisjointCoveringSystem S₂ := by
  have hfin : S₁.toFinset = S₂.toFinset := by ext c; simp only [List.mem_toFinset, hp.mem_iff]
  rw [isDisjointCoveringSystem_iff_toFinset, isDisjointCoveringSystem_iff_toFinset,
    hp.nodup_iff, hfin]

/-- Any disjoint covering system uniquely covers all positive natural numbers. -/
theorem IsDisjointCoveringSystem.coversUniquelyPosNat {S : List CongruenceClass}
    (h : IsDisjointCoveringSystem S) : CoversUniquelyPosNat S :=
  ((isDisjointCoveringSystem_iff_coversUniquelyPosNat S).mp h).2

/-- Any disjoint covering system uniquely covers `ℕ`. -/
theorem IsDisjointCoveringSystem.coversUniquelyNat {S : List CongruenceClass}
    (h : IsDisjointCoveringSystem S) : CoversUniquelyNat S :=
  coversUniquelyNat_of_coversUniquelyInt h.2

/-- Any disjoint covering system uniquely covers `Fin M` for every positive common multiple `M` of
its moduli. -/
theorem IsDisjointCoveringSystem.coversUniquelyFin {S : List CongruenceClass} {M : ℕ}
    (h : IsDisjointCoveringSystem S) (hM : 0 < M) (hdvd : ∀ c ∈ S, c.modulus ∣ M) :
    CoversUniquelyFin S M :=
  coversUniquelyFin_of_coversUniquelyPosNat hM hdvd h.coversUniquelyPosNat

/-- Every disjoint covering system is a covering system of `ℤ`. -/
theorem IsDisjointCoveringSystem.isCoveringSystem {S : List CongruenceClass}
    (h : IsDisjointCoveringSystem S) : IsCoveringSystem S :=
  ⟨h.1, fun z ↦ let ⟨i, hi, _⟩ := h.2 z; ⟨i, hi⟩⟩

/-- No disjoint covering system is empty. -/
theorem IsDisjointCoveringSystem.ne_nil {S : List CongruenceClass}
    (h : IsDisjointCoveringSystem S) : S ≠ [] := by
  rintro rfl; obtain ⟨i, -, -⟩ := h.2 0; exact Fin.elim0 i

/-- In any sequence that uniquely covers `ℤ`, entries at distinct indices are disjoint on `ℤ`. -/
theorem disjoint_of_coversUniquelyInt {S : List CongruenceClass} (h : CoversUniquelyInt S)
    {i j : Fin S.length} (hij : i ≠ j) : (S.get i).Disjoint (S.get j) := by
  rintro z ⟨hi, hj⟩; obtain ⟨_, -, huniq⟩ := h z; exact hij ((huniq i hi).trans (huniq j hj).symm)

/-- In any disjoint covering system `S`, entries at distinct indices are disjoint on `ℤ`. -/
theorem IsDisjointCoveringSystem.disjoint {S : List CongruenceClass}
    (hS : IsDisjointCoveringSystem S) {i j : Fin S.length} (hij : i ≠ j) :
    (S.get i).Disjoint (S.get j) :=
  disjoint_of_coversUniquelyInt hS.2 hij

/-- In any disjoint covering system `S`, entries at distinct indices are disjoint on `ℕ`. -/
theorem IsDisjointCoveringSystem.disjoint_nat {S : List CongruenceClass}
    (hS : IsDisjointCoveringSystem S) {i j : Fin S.length} (hij : i ≠ j) :
    ∀ n : ℕ, ¬ ((S.get i).Covers n ∧ (S.get j).Covers n) :=
  fun n hn ↦ hS.disjoint hij n hn

/-- In any disjoint covering system, the moduli of any two entries at distinct indices have greatest
common divisor strictly greater than `1`. -/
theorem IsDisjointCoveringSystem.one_lt_gcd {S : List CongruenceClass}
    (h : IsDisjointCoveringSystem S) {i j : Fin S.length} (hij : i ≠ j) :
    1 < Nat.gcd (S.get i).modulus (S.get j).modulus :=
  (h.disjoint hij).one_lt_gcd (h.1 (S.get i) (S.get_mem i))

/-- In any disjoint covering system of length at least `2`, every congruence class has modulus at
least `2`. -/
theorem IsDisjointCoveringSystem.two_le_modulus_of_two_le_length
    {S : List CongruenceClass} (hS : IsDisjointCoveringSystem S) (hlen : 2 ≤ S.length)
    {c : CongruenceClass} (hc : c ∈ S) : 2 ≤ c.modulus := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
  have hpos : 0 < (S.get i).modulus := hS.1 (S.get i) (S.get_mem i)
  by_contra hlt
  have heq1 : (S.get i).modulus = 1 := by omega
  let j : Fin S.length := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := fun h ↦ by
    have hval := congrArg Fin.val h; dsimp only [j] at hval
    split_ifs at hval <;> dsimp only at hval <;> omega
  have hgcd := hS.one_lt_gcd hij
  rw [heq1, Nat.gcd_one_left] at hgcd; omega

end CoveringSystems

section HarmonicDensityAndMirskyNewman

/-- The finite set of elements in `Fin M` covered by a congruence class `c`. -/
def coveredFinset (c : CongruenceClass) (M : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun x : Fin M ↦ c.Covers (x.val : ℤ)

/-- Definitional equality for `Int.CongruenceClass.coveredFinset`. -/
lemma coveredFinset_def (c : CongruenceClass) (M : ℕ) :
    c.coveredFinset M = Finset.univ.filter fun x : Fin M ↦ c.Covers (x.val : ℤ) := rfl

/-- Membership characterization for `Int.CongruenceClass.coveredFinset`. -/
@[simp, grind =]
lemma mem_coveredFinset (c : CongruenceClass) (M : ℕ) (x : Fin M) :
    x ∈ c.coveredFinset M ↔ c.Covers (x.val : ℤ) := by
  simp only [coveredFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- For `0 < c.modulus`, `c.modulus ∣ M`, and `q < M / c.modulus`,
`q * c.modulus + c.canonicalResidue < M`. -/
theorem mul_modulus_add_canonicalResidue_lt {c : CongruenceClass} {M q : ℕ}
    (hm : 0 < c.modulus) (hdvd : c.modulus ∣ M) (hq : q < M / c.modulus) :
    q * c.modulus + c.canonicalResidue < M :=
  calc q * c.modulus + c.canonicalResidue
    _ < q * c.modulus + c.modulus := Nat.add_lt_add_left (c.canonicalResidue_lt hm) _
    _ = (q + 1) * c.modulus := (Nat.succ_mul q c.modulus).symm
    _ ≤ (M / c.modulus) * c.modulus := Nat.mul_le_mul_right _ hq
    _ = M := Nat.div_mul_cancel hdvd

/-- For `0 < c.modulus`, `c` covers `(q * c.modulus + c.canonicalResidue : ℕ)` for every `q : ℕ`. -/
theorem covers_mul_modulus_add_canonicalResidue {c : CongruenceClass} (hm : 0 < c.modulus)
    (q : ℕ) : c.Covers ((q * c.modulus + c.canonicalResidue : ℕ) : ℤ) :=
  (covers_natCast_iff_mod_eq hm _).mpr
    (by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (c.canonicalResidue_lt hm)])

/-- Explicit bijection `Fin (M / c.modulus) ≃ {x : Fin M // x ∈ c.coveredFinset M}` for
`0 < c.modulus` and `c.modulus ∣ M`, sending `q` to `q.1 * c.modulus + c.canonicalResidue` with
inverse `x ↦ x.1.1 / c.modulus`. -/
def coveredFinsetEquiv {c : CongruenceClass} {M : ℕ} (hm : 0 < c.modulus)
    (hdvd : c.modulus ∣ M) : Fin (M / c.modulus) ≃ {x : Fin M // x ∈ c.coveredFinset M} where
  toFun q :=
    ⟨⟨q.val * c.modulus + c.canonicalResidue, c.mul_modulus_add_canonicalResidue_lt hm hdvd q.isLt⟩,
      (c.mem_coveredFinset M _).mpr (c.covers_mul_modulus_add_canonicalResidue hm q.val)⟩
  invFun x :=
    ⟨x.val.val / c.modulus,
      (Nat.div_lt_iff_lt_mul hm).mpr ((Nat.div_mul_cancel hdvd).symm ▸ x.val.isLt)⟩
  left_inv q := Fin.ext (by
    dsimp only; rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (c.canonicalResidue_lt hm),
      add_zero])
  right_inv x := Subtype.ext (Fin.ext (by
    dsimp only
    rw [← (covers_natCast_iff_mod_eq hm x.val.val).mp ((mem_coveredFinset c M x.val).mp x.property)]
    exact Nat.div_add_mod' x.val.val c.modulus))

/-- Definitional formula for the forward map of `Int.CongruenceClass.coveredFinsetEquiv`. -/
lemma coveredFinsetEquiv_def {c : CongruenceClass} {M : ℕ} (hm : 0 < c.modulus)
    (hdvd : c.modulus ∣ M) :
    ⇑(c.coveredFinsetEquiv hm hdvd) = fun q ↦
      ⟨⟨q.val * c.modulus +
        c.canonicalResidue, c.mul_modulus_add_canonicalResidue_lt hm hdvd q.isLt⟩,
        (c.mem_coveredFinset M _).mpr (c.covers_mul_modulus_add_canonicalResidue hm q.val)⟩ := rfl

/-- Underlying natural value of applying `Int.CongruenceClass.coveredFinsetEquiv`. -/
@[simp, grind =]
lemma coveredFinsetEquiv_apply {c : CongruenceClass} {M : ℕ} (hm : 0 < c.modulus)
    (hdvd : c.modulus ∣ M) (q : Fin (M / c.modulus)) :
    ((c.coveredFinsetEquiv hm hdvd q).val : ℕ) = q.val * c.modulus + c.canonicalResidue := rfl

/-- Underlying natural value of applying `(Int.CongruenceClass.coveredFinsetEquiv ...).symm`. -/
@[simp, grind =]
lemma coveredFinsetEquiv_symm_apply {c : CongruenceClass} {M : ℕ}
    (hm : 0 < c.modulus) (hdvd : c.modulus ∣ M) (x : {x : Fin M // x ∈ c.coveredFinset M}) :
    ((c.coveredFinsetEquiv hm hdvd).symm x : ℕ) = x.val.val / c.modulus := rfl

/-- Reindexing a sum over `c.coveredFinset M` (`0 < c.modulus`, `c.modulus ∣ M`) rewrites it over
`Finset.range (M / c.modulus)` via `q ↦ q * c.modulus + c.canonicalResidue`. -/
theorem sum_coveredFinset_eq_sum_range {α : Type*} [AddCommMonoid α]
    {c : CongruenceClass} {M : ℕ} (hm : 0 < c.modulus) (hdvd : c.modulus ∣ M) (f : ℕ → α) :
    (∑ x ∈ c.coveredFinset M, f x.val) =
      ∑ q ∈ Finset.range (M / c.modulus), f (q * c.modulus + c.canonicalResidue) := by
  rw [← Finset.sum_coe_sort (c.coveredFinset M) (fun x ↦ f x.val),
    ← Equiv.sum_comp (c.coveredFinsetEquiv hm hdvd) (fun x ↦ f x.val.val),
      ← Fin.sum_univ_eq_sum_range]
  rfl

/-- For `0 < c.modulus` and `c.modulus ∣ M`, `(c.coveredFinset M).card = M / c.modulus`. -/
theorem card_coveredFinset {c : CongruenceClass} {M : ℕ} (hm : 0 < c.modulus)
    (hdvd : c.modulus ∣ M) : (c.coveredFinset M).card = M / c.modulus := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (c.coveredFinsetEquiv hm hdvd), Fintype.card_fin]

private lemma sum_fin_moduli_eq_sum_map {α : Type*} [AddCommMonoid α] (S : List CongruenceClass)
    (f : ℕ → α) : (∑ i : Fin S.length, f (S.get i).modulus) = ((moduli S).map f).sum := by
  induction S with
  | nil => simp
  | cons c S ih =>
    exact (Fin.sum_univ_succ fun i ↦ f ((c :: S).get i).modulus).trans
      (congrArg (f c.modulus + ·) ih)

private lemma biUnion_coveredFinset_eq_univ_of_coversAllFin {S : List CongruenceClass} {M : ℕ}
    (hcov : CoversAllFin S M) :
    Finset.univ.biUnion (fun i : Fin S.length ↦ (S.get i).coveredFinset M) = Finset.univ := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, mem_coveredFinset, true_and, iff_true]
  exact hcov x

/-- If `S` covers all of `Fin M` with positive moduli dividing `M`, then `M ≤ ∑ᵢ (M / mᵢ)`. -/
theorem le_sum_div_moduli_of_coversAllFin {S : List CongruenceClass} {M : ℕ}
    (hpos : ∀ c ∈ S, 0 < c.modulus) (hdvd : ∀ c ∈ S, c.modulus ∣ M)
    (hcov : CoversAllFin S M) : M ≤ ((moduli S).map (M / ·)).sum := by
  rw [← sum_fin_moduli_eq_sum_map]
  calc M
    _ = (Finset.univ : Finset (Fin M)).card := by simp only [Finset.card_univ, Fintype.card_fin]
    _ = (Finset.univ.biUnion fun i : Fin S.length ↦ (S.get i).coveredFinset M).card := by
      rw [biUnion_coveredFinset_eq_univ_of_coversAllFin hcov]
    _ ≤ ∑ i : Fin S.length, ((S.get i).coveredFinset M).card := Finset.card_biUnion_le
    _ = ∑ i : Fin S.length, M / (S.get i).modulus := Finset.sum_congr rfl fun i _ ↦
      card_coveredFinset (hpos _ (S.get_mem i)) (hdvd _ (S.get_mem i))

/-- In any covering system of `ℤ`, if every modulus divides `M`, then `M ≤ ∑ᵢ (M / mᵢ)`. -/
theorem IsCoveringSystem.le_sum_div_moduli {S : List CongruenceClass} {M : ℕ}
    (hS : IsCoveringSystem S) (hdvd : ∀ c ∈ S, c.modulus ∣ M) :
    M ≤ ((moduli S).map (M / ·)).sum :=
  le_sum_div_moduli_of_coversAllFin hS.1 hdvd (coversAllFin_of_coversAllInt hS.2)

private lemma cast_sum_div_moduli_eq {S : List CongruenceClass} {M : ℕ}
    (hpos : ∀ c ∈ S, 0 < c.modulus) (hdvd : ∀ c ∈ S, c.modulus ∣ M) :
    ((((moduli S).map (M / ·)).sum : ℕ) : ℚ) =
      (M : ℚ) * ((moduli S).map fun m : ℕ ↦ (1 : ℚ) / (m : ℚ)).sum := by
  induction S with
  | nil => simp only [moduli_nil, List.map_nil, List.sum_nil, Nat.cast_zero, mul_zero]
  | cons c S ih =>
    have hm0 : (c.modulus : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos c List.mem_cons_self).ne'
    have hdiv : ((M / c.modulus : ℕ) : ℚ) = (M : ℚ) * ((1 : ℚ) / (c.modulus : ℚ)) := by
      rw [Nat.cast_div (hdvd c List.mem_cons_self) hm0, div_eq_mul_one_div]
    simp only [moduli_cons, List.map_cons, List.sum_cons, Nat.cast_add, hdiv,
      ih (fun d hd ↦ hpos d (List.mem_cons_of_mem c hd))
        (fun d hd ↦ hdvd d (List.mem_cons_of_mem c hd))]
    ring

/-- Harmonic density lower bound for covering systems of `ℤ`: `1 ≤ ∑_{m ∈ moduli S} (1 / m : ℚ)`. -/
theorem IsCoveringSystem.one_le_sum_inv_moduli {S : List CongruenceClass}
    (hS : IsCoveringSystem S) : 1 ≤ ((moduli S).map fun m : ℕ ↦ (1 : ℚ) / (m : ℚ)).sum := by
  have hMq : (0 : ℚ) < lcmModuli S := Nat.cast_pos.mpr (lcmModuli_pos hS.1)
  have hdvd : ∀ c ∈ S, c.modulus ∣ lcmModuli S := fun _ hc ↦ dvd_lcmModuli hc
  have hle : ((lcmModuli S : ℕ) : ℚ) ≤ (((moduli S).map (lcmModuli S / ·)).sum : ℚ) :=
    Nat.cast_le.mpr (hS.le_sum_div_moduli hdvd)
  rw [cast_sum_div_moduli_eq hS.1 hdvd] at hle
  exact _root_.le_of_mul_le_mul_left (by rwa [mul_one]) hMq

private lemma biUnion_coveredFinset_eq_univ {S : List CongruenceClass} {M : ℕ}
    (hcov : CoversUniquelyFin S M) :
    Finset.univ.biUnion (fun i : Fin S.length ↦ (S.get i).coveredFinset M) = Finset.univ :=
  biUnion_coveredFinset_eq_univ_of_coversAllFin fun x ↦ let ⟨i, hi, _⟩ := hcov x; ⟨i, hi⟩

private lemma pairwiseDisjoint_coveredFinset {S : List CongruenceClass} {M : ℕ}
    (hcov : CoversUniquelyFin S M) : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin S.length)))
      (fun i : Fin S.length ↦ (S.get i).coveredFinset M) := fun i _ j _ hij ↦
  Finset.disjoint_left.mpr fun x hxi hxj ↦ by
    obtain ⟨_, -, huniq⟩ := hcov x
    exact hij ((huniq i ((mem_coveredFinset _ _ _).mp hxi)).trans
      (huniq j ((mem_coveredFinset _ _ _).mp hxj)).symm)

/-- If `S` uniquely covers `Fin M` with positive moduli dividing `M`, then `∑ᵢ (M / mᵢ) = M`. -/
theorem sum_div_moduli_eq_of_coversUniquelyFin {S : List CongruenceClass} {M : ℕ}
    (hpos : ∀ c ∈ S, 0 < c.modulus) (hdvd : ∀ c ∈ S, c.modulus ∣ M)
    (hcov : CoversUniquelyFin S M) : ((moduli S).map (M / ·)).sum = M := by
  rw [← sum_fin_moduli_eq_sum_map]
  calc (∑ i : Fin S.length, M / (S.get i).modulus)
    _ = ∑ i : Fin S.length, ((S.get i).coveredFinset M).card := Finset.sum_congr rfl fun i _ ↦
      (card_coveredFinset (hpos _ (S.get_mem i)) (hdvd _ (S.get_mem i))).symm
    _ = (Finset.univ.biUnion fun i : Fin S.length ↦ (S.get i).coveredFinset M).card :=
      (Finset.card_biUnion (pairwiseDisjoint_coveredFinset hcov)).symm
    _ = (Finset.univ : Finset (Fin M)).card := by rw [biUnion_coveredFinset_eq_univ hcov]
    _ = M := by simp only [Finset.card_univ, Fintype.card_fin]

/-- Exact harmonic density identity for a disjoint covering system:
`∑_{m ∈ moduli S} (1 / m : ℚ) = 1`. -/
theorem IsDisjointCoveringSystem.sum_inv_moduli_eq_one {S : List CongruenceClass}
    (hS : IsDisjointCoveringSystem S) :
    ((moduli S).map fun m : ℕ ↦ (1 : ℚ) / (m : ℚ)).sum = 1 := by
  have hM : 0 < lcmModuli S := lcmModuli_pos hS.1
  have hdvd : ∀ c ∈ S, c.modulus ∣ lcmModuli S := fun _ hc ↦ dvd_lcmModuli hc
  have hcast := cast_sum_div_moduli_eq hS.1 hdvd
  rw [sum_div_moduli_eq_of_coversUniquelyFin hS.1 hdvd (hS.coversUniquelyFin hM hdvd)] at hcast
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hM.ne')
    (hcast.symm.trans (mul_one (lcmModuli S : ℚ)).symm)

/-- When `S` uniquely covers `Fin M`, a sum over `Fin M` decomposes over the pairwise disjoint
covered subsets `(S.get j).coveredFinset M`. -/
theorem sum_fin_eq_sum_coveredFinset {α : Type*} [AddCommMonoid α]
    {S : List CongruenceClass} {M : ℕ} (hcov : CoversUniquelyFin S M) (f : ℕ → α) :
    (∑ x : Fin M, f x.val) = ∑ j : Fin S.length, ∑ x ∈ (S.get j).coveredFinset M, f x.val := by
  rw [← Finset.sum_biUnion (pairwiseDisjoint_coveredFinset hcov),
    biUnion_coveredFinset_eq_univ hcov]

/-- Factorization of `∑ x ∈ c.coveredFinset M, ζ ^ x.1` for `0 < c.modulus` and `c.modulus ∣ M`. -/
theorem sum_coveredFinset_pow {R : Type*} [CommSemiring R]
    {c : CongruenceClass} {M : ℕ} (hm : 0 < c.modulus) (hdvd : c.modulus ∣ M) (ζ : R) :
    (∑ x ∈ c.coveredFinset M, ζ ^ x.val) =
      ζ ^ c.canonicalResidue * ∑ q ∈ Finset.range (M / c.modulus), (ζ ^ c.modulus) ^ q := by
  rw [c.sum_coveredFinset_eq_sum_range hm hdvd fun n ↦ ζ ^ n, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [pow_add, mul_comm (ζ ^ c.canonicalResidue), pow_mul']

private lemma geom_sum_pow_div_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {M m : ℕ} {ζ : R} (hdvd : m ∣ M) (hζM : ζ ^ M = 1) (hζm : ζ ^ m ≠ 1) :
    (∑ q ∈ Finset.range (M / m), (ζ ^ m) ^ q) = 0 := by
  have hmul : (∑ q ∈ Finset.range (M / m), (ζ ^ m) ^ q) * (ζ ^ m - 1) = 0 := by
    rw [geom_sum_mul, ← pow_mul, Nat.mul_div_cancel' hdvd, hζM, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζm)

/-- For a primitive `d`-th root of unity `ζ` in an integral domain `R` with `d ∣ M` and positive
modulus `c.modulus ∣ M`, `∑ x ∈ c.coveredFinset M, ζ ^ x.1` equals
`ζ ^ c.canonicalResidue * (M / c.modulus)` if `d ∣ c.modulus`, and `0` otherwise. -/
theorem sum_coveredFinset_pow_eq_ite {R : Type*} [CommRing R] [IsDomain R]
    {c : CongruenceClass} {M d : ℕ} {ζ : R} (hm : 0 < c.modulus) (hdvd : c.modulus ∣ M)
    (hdM : d ∣ M) (hζ : IsPrimitiveRoot ζ d) :
    (∑ x ∈ c.coveredFinset M, ζ ^ x.val) =
      if d ∣ c.modulus then ζ ^ c.canonicalResidue * ((M / c.modulus : ℕ) : R) else 0 := by
  rw [c.sum_coveredFinset_pow hm hdvd ζ]
  split_ifs with hdc
  · have h1 : ζ ^ c.modulus = 1 := (hζ.pow_eq_one_iff_dvd c.modulus).mpr hdc
    simp only [h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hne1 : ζ ^ c.modulus ≠ 1 := fun h1 ↦ hdc ((hζ.pow_eq_one_iff_dvd c.modulus).mp h1)
    rw [geom_sum_pow_div_eq_zero hdvd ((hζ.pow_eq_one_iff_dvd M).mpr hdM) hne1, mul_zero]

/-- Character-sum identity for finite covering systems: if `S` uniquely covers `Fin M`, every
modulus in `S` is positive and divides `M`, and `ζ` is a primitive `d`-th root of unity in an
integral domain `R` for some `d > 1` dividing `M`, then
`∑_{j : d ∣ mⱼ} ζ ^ (S.get j).canonicalResidue * (M / mⱼ) = 0`. -/
theorem sum_ite_dvd_modulus_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {S : List CongruenceClass} {M d : ℕ} {ζ : R}
    (hpos : ∀ c ∈ S, 0 < c.modulus) (hdvd : ∀ c ∈ S, c.modulus ∣ M)
    (hcov : CoversUniquelyFin S M) (hd : 1 < d) (hdM : d ∣ M) (hζ : IsPrimitiveRoot ζ d) :
    (∑ j : Fin S.length,
      if d ∣ (S.get j).modulus then
        ζ ^ (S.get j).canonicalResidue * ((M / (S.get j).modulus : ℕ) : R)
      else 0) = 0 := by
  rw [Finset.sum_congr rfl fun j _ ↦ (sum_coveredFinset_pow_eq_ite
      (hpos _ (S.get_mem j)) (hdvd _ (S.get_mem j)) hdM hζ).symm,
    ← sum_fin_eq_sum_coveredFinset hcov fun n ↦ ζ ^ n,
    Fin.sum_univ_eq_sum_range (fun n ↦ ζ ^ n) M]
  have hζ1 : ζ ^ 1 ≠ 1 := by rw [pow_one]; exact hζ.ne_one hd
  simpa only [Nat.div_one, pow_one] using
    geom_sum_pow_div_eq_zero (one_dvd M) ((hζ.pow_eq_one_iff_dvd M).mpr hdM) hζ1

/-- Key divisibility theorem for disjoint covering systems: for every index `i₀` whose modulus is
strictly greater than `1`, there exists a distinct index `j ≠ i₀` whose modulus is divisible by
`(S.get i₀).modulus`. -/
theorem IsDisjointCoveringSystem.exists_ne_and_dvd_modulus
    {S : List CongruenceClass} (hS : IsDisjointCoveringSystem S)
    (i₀ : Fin S.length) (hd : 1 < (S.get i₀).modulus) :
    ∃ j : Fin S.length, j ≠ i₀ ∧ (S.get i₀).modulus ∣ (S.get j).modulus := by
  by_contra hno; push Not at hno
  set M := lcmModuli S
  set d := (S.get i₀).modulus
  have hM : 0 < M := lcmModuli_pos hS.1
  have hdvd : ∀ c ∈ S, c.modulus ∣ M := fun _ hc ↦ dvd_lcmModuli hc
  have hdM : d ∣ M := hdvd (S.get i₀) (S.get_mem i₀)
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / d)) d :=
    Complex.isPrimitiveRoot_exp d (by omega)
  have hsum := sum_ite_dvd_modulus_eq_zero hS.1 hdvd (hS.coversUniquelyFin hM hdvd) hd hdM hζ
  rw [Finset.sum_eq_single i₀
    (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hno j hj h))
    fun hi₀ ↦ False.elim (hi₀ (Finset.mem_univ i₀))] at hsum
  simp only [dvd_refl, ↓reduceIte, d] at hsum
  have hdiv_pos : 0 < M / d := Nat.div_pos (Nat.le_of_dvd hM hdM) (by omega)
  exact mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _))
    (Nat.cast_ne_zero.mpr hdiv_pos.ne') hsum

/-- If `i₀` achieves the maximum modulus in a disjoint covering system `S` of length at least `2`,
then there exists a distinct index `j ≠ i₀` with the same modulus. -/
theorem IsDisjointCoveringSystem.exists_ne_and_modulus_eq_of_max
    {S : List CongruenceClass} (hS : IsDisjointCoveringSystem S) (hlen : 2 ≤ S.length)
    (i₀ : Fin S.length) (hmax : ∀ c ∈ S, c.modulus ≤ (S.get i₀).modulus) :
    ∃ j : Fin S.length, j ≠ i₀ ∧ (S.get j).modulus = (S.get i₀).modulus := by
  have hd2 := hS.two_le_modulus_of_two_le_length hlen (S.get_mem i₀)
  obtain ⟨j, hjne, hdvd⟩ := hS.exists_ne_and_dvd_modulus i₀ (by omega)
  exact ⟨j, hjne, le_antisymm (hmax _ (S.get_mem j)) (Nat.le_of_dvd (hS.1 _ (S.get_mem j)) hdvd)⟩

private lemma exists_index_max_modulus {S : List CongruenceClass} (hne : S ≠ []) :
    ∃ i₀ : Fin S.length, ∀ c ∈ S, c.modulus ≤ (S.get i₀).modulus := by
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin S.length ↦ (S.get i).modulus) ⟨⟨0, List.length_pos_iff.mpr hne⟩, Finset.mem_univ _⟩
  exact ⟨i₀, fun c hc ↦ let ⟨j, hj⟩ := List.mem_iff_get.mp hc; hj ▸ hmax j (Finset.mem_univ _)⟩

/-- **Mirsky–Newman–Davenport–Rado Theorem**: in any disjoint covering system `S` of length at
least `2`, the moduli cannot be pairwise distinct. -/
theorem IsDisjointCoveringSystem.not_nodup_moduli {S : List CongruenceClass}
    (hS : IsDisjointCoveringSystem S) (hlen : 2 ≤ S.length) : ¬ (moduli S).Nodup := by
  intro hnodup
  obtain ⟨i₀, hmax⟩ := exists_index_max_modulus (S := S) (by rintro rfl; simp at hlen)
  obtain ⟨j, hjne, heq⟩ := hS.exists_ne_and_modulus_eq_of_max hlen i₀ hmax
  have hget : (moduli S).get ⟨j.val, by simp only [length_moduli, j.isLt]⟩ =
      (moduli S).get ⟨i₀.val, by simp only [length_moduli, i₀.isLt]⟩ := by
    simp only [moduli, List.get_eq_getElem, List.getElem_map]; exact heq
  exact hjne (Fin.ext (congrArg (Fin.val : Fin (moduli S).length → ℕ)
    ((List.Nodup.get_inj_iff hnodup).mp hget)))

private lemma modulus_le_modulus_of_sorted {S : List CongruenceClass}
    (hsort : (moduli S).Pairwise (· ≤ ·)) {i j : Fin S.length} (hij : i ≤ j) :
    (S.get i).modulus ≤ (S.get j).modulus := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · simpa only [moduli, List.get_eq_getElem, List.getElem_map] using
      (List.pairwise_iff_getElem.mp hsort) i.val j.val (by simp only [length_moduli, i.isLt])
        (by simp only [length_moduli, j.isLt]) hlt

/-- **Mirsky–Newman–Davenport–Rado Theorem (sorted index form)**: in any disjoint covering system
`S` with moduli sorted in non-decreasing order (`(moduli S).Pairwise (· ≤ ·)`), the penultimate
index `i` (`i.1 + 2 = S.length`) and last index `j` (`j.1 + 1 = S.length`) have equal moduli. -/
theorem IsDisjointCoveringSystem.modulus_eq_of_sorted {S : List CongruenceClass}
    (hS : IsDisjointCoveringSystem S) (hsort : (moduli S).Pairwise (· ≤ ·))
    (i j : Fin S.length) (hi : i.val + 2 = S.length) (hj : j.val + 1 = S.length) :
    (S.get i).modulus = (S.get j).modulus := by
  have hmax : ∀ c ∈ S, c.modulus ≤ (S.get j).modulus := fun c hc ↦ by
    obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hc
    exact modulus_le_modulus_of_sorted hsort (by rw [Fin.le_iff_val_le_val]; omega)
  obtain ⟨r, hrne, heq⟩ := hS.exists_ne_and_modulus_eq_of_max (by omega) j hmax
  have hr_le_i : r ≤ i := by
    rw [Fin.le_iff_val_le_val]; have : r.val ≠ j.val := fun h ↦ hrne (Fin.ext h); have :=
      r.isLt; omega
  exact le_antisymm (modulus_le_modulus_of_sorted hsort (by rw [Fin.le_iff_val_le_val]; omega))
    (heq ▸ modulus_le_modulus_of_sorted hsort hr_le_i)

/-- **Mirsky–Newman–Davenport–Rado Theorem (structural tail form)**: if `init ++ [c₁, c₂]` is a
disjoint covering system whose moduli are sorted in non-decreasing order, then `c₁` and `c₂` have
equal moduli. -/
theorem IsDisjointCoveringSystem.modulus_eq_of_append_two
    {init : List CongruenceClass} {c₁ c₂ : CongruenceClass}
    (hS : IsDisjointCoveringSystem (init ++ [c₁, c₂]))
    (hsort : (moduli (init ++ [c₁, c₂])).Pairwise (· ≤ ·)) : c₁.modulus = c₂.modulus := by
  have hlen : (init ++ [c₁, c₂]).length = init.length + 2 := by simp
  let i : Fin (init ++ [c₁, c₂]).length := ⟨init.length, by omega⟩
  let j : Fin (init ++ [c₁, c₂]).length := ⟨init.length + 1, by omega⟩
  simpa [i, j] using hS.modulus_eq_of_sorted hsort i j (by dsimp [i]; omega) (by dsimp [j]; omega)

end HarmonicDensityAndMirskyNewman

section ExamplesAndWitnesses

/-- The singleton congruence class `[0 (mod 1)]` is a disjoint covering system of `ℤ`. -/
theorem isDisjointCoveringSystem_zero_one : IsDisjointCoveringSystem [⟨0, 1⟩] :=
  ⟨by simp, fun z ↦ ⟨⟨0, by simp⟩, Int.modEq_one, fun ⟨i, hi⟩ _ ↦ Fin.ext (by simp at hi; omega)⟩⟩

/-- The parity covering system `[0 (mod 2), 1 (mod 2)]` of length `2`. -/
def parityCoveringSystem : List CongruenceClass := [⟨0, 2⟩, ⟨1, 2⟩]

/-- Definitional equality for `Int.CongruenceClass.parityCoveringSystem`. -/
lemma parityCoveringSystem_def :
    parityCoveringSystem = ([⟨0, 2⟩, ⟨1, 2⟩] : List CongruenceClass) := rfl

/-- The parity covering system has length `2`. -/
@[simp, grind =]
lemma length_parityCoveringSystem : parityCoveringSystem.length = 2 := rfl

/-- `parityCoveringSystem` uniquely covers `Fin 2`. -/
theorem coversUniquelyFin_parityCoveringSystem : CoversUniquelyFin parityCoveringSystem 2 := by
  intro x; fin_cases x
  · refine ⟨⟨0, by decide⟩, by decide, fun j hj ↦ ?_⟩
    fin_cases j <;> first | rfl | (revert hj; decide)
  · refine ⟨⟨1, by decide⟩, by decide, fun j hj ↦ ?_⟩
    fin_cases j <;> first | rfl | (revert hj; decide)

/-- `parityCoveringSystem` is a disjoint covering system of `ℤ` of length `2`. -/
theorem isDisjointCoveringSystem_parityCoveringSystem :
    IsDisjointCoveringSystem parityCoveringSystem :=
  ⟨by decide, coversUniquelyInt_of_coversUniquelyFin (M := 2) (by decide) (by decide)
    coversUniquelyFin_parityCoveringSystem⟩

/-- The singleton progression `[0 (mod 2)]` does not cover all of `Fin 2`. -/
theorem not_coversAllFin_zero_two : ¬ CoversAllFin [⟨0, 2⟩] 2 := by
  intro h; obtain ⟨⟨i, hi⟩, hcov⟩ := h ⟨1, by decide⟩
  obtain rfl : i = 0 := by simp at hi; omega
  exact not_covers_one_zero_two hcov

/-- The singleton progression `[0 (mod 2)]` does not cover all integers. -/
theorem not_coversAllInt_zero_two : ¬ CoversAllInt [⟨0, 2⟩] :=
  fun h ↦ not_coversAllFin_zero_two (coversAllFin_of_coversAllInt h)

/-- The singleton progression `[0 (mod 2)]` is not a covering system of `ℤ`. -/
theorem not_isCoveringSystem_zero_two : ¬ IsCoveringSystem [⟨0, 2⟩] :=
  fun h ↦ not_coversAllInt_zero_two h.2

/-- The singleton progression `[0 (mod 2)]` does not uniquely cover positive natural numbers. -/
theorem not_coversUniquelyPosNat_zero_two : ¬ CoversUniquelyPosNat [⟨0, 2⟩] := by
  intro h; obtain ⟨⟨i, hi⟩, hcov, -⟩ := h 1 Nat.one_pos
  obtain rfl : i = 0 := by simp at hi; omega
  exact not_covers_one_zero_two hcov

/-- The singleton progression `[0 (mod 2)]` does not uniquely cover `ℕ`. -/
theorem not_coversUniquelyNat_zero_two : ¬ CoversUniquelyNat [⟨0, 2⟩] :=
  fun h ↦ not_coversUniquelyPosNat_zero_two (coversUniquelyPosNat_of_coversUniquelyNat h)

/-- The singleton progression `[0 (mod 2)]` does not uniquely cover `ℤ`. -/
theorem not_coversUniquelyInt_zero_two : ¬ CoversUniquelyInt [⟨0, 2⟩] :=
  fun h ↦ not_coversUniquelyNat_zero_two (coversUniquelyNat_of_coversUniquelyInt h)

/-- The singleton progression `[0 (mod 2)]` does not uniquely cover `Fin 2`. -/
theorem not_coversUniquelyFin_zero_two : ¬ CoversUniquelyFin [⟨0, 2⟩] 2 :=
  fun h ↦ not_coversAllFin_zero_two fun x ↦ let ⟨i, hi, _⟩ := h x; ⟨i, hi⟩

/-- The singleton progression `[0 (mod 2)]` is not a disjoint covering system of `ℤ`. -/
theorem not_isDisjointCoveringSystem_zero_two : ¬ IsDisjointCoveringSystem [⟨0, 2⟩] :=
  fun h ↦ not_coversUniquelyInt_zero_two h.2

/-- Non-degenerate positive witness for `CoversAllInt` of length at least `2`. -/
theorem exists_coversAllInt : ∃ S : List CongruenceClass, 2 ≤ S.length ∧ CoversAllInt S :=
  ⟨parityCoveringSystem, by decide,
    isDisjointCoveringSystem_parityCoveringSystem.isCoveringSystem.2⟩

/-- Nonempty negative witness for `CoversAllInt`. -/
theorem exists_not_coversAllInt : ∃ S : List CongruenceClass, S ≠ [] ∧ ¬ CoversAllInt S :=
  ⟨[⟨0, 2⟩], List.cons_ne_nil _ _, not_coversAllInt_zero_two⟩

/-- Non-degenerate positive witness for `CoversAllFin` with `1 < M`. -/
theorem exists_coversAllFin : ∃ (S : List CongruenceClass) (M : ℕ), 1 < M ∧ CoversAllFin S M :=
  ⟨parityCoveringSystem, 2, by decide,
    coversAllFin_of_coversAllInt isDisjointCoveringSystem_parityCoveringSystem.isCoveringSystem.2⟩

/-- Non-degenerate negative witness for `CoversAllFin` with `1 < M`. -/
theorem exists_not_coversAllFin :
    ∃ (S : List CongruenceClass) (M : ℕ), 1 < M ∧ ¬ CoversAllFin S M :=
  ⟨[⟨0, 2⟩], 2, by decide, not_coversAllFin_zero_two⟩

/-- Non-degenerate positive witness for `IsCoveringSystem` of length at least `2`. -/
theorem exists_isCoveringSystem : ∃ S : List CongruenceClass, 2 ≤ S.length ∧ IsCoveringSystem S :=
  ⟨parityCoveringSystem, by decide, isDisjointCoveringSystem_parityCoveringSystem.isCoveringSystem⟩

/-- Nonempty negative witness for `IsCoveringSystem`. -/
theorem exists_not_isCoveringSystem : ∃ S : List CongruenceClass, S ≠ [] ∧ ¬ IsCoveringSystem S :=
  ⟨[⟨0, 2⟩], List.cons_ne_nil _ _, not_isCoveringSystem_zero_two⟩

/-- Non-degenerate positive witness for `CoversUniquelyPosNat` of length at least `2`. -/
theorem exists_coversUniquelyPosNat :
    ∃ S : List CongruenceClass, 2 ≤ S.length ∧ CoversUniquelyPosNat S :=
  ⟨parityCoveringSystem, by decide,
    isDisjointCoveringSystem_parityCoveringSystem.coversUniquelyPosNat⟩

/-- Nonempty negative witness for `CoversUniquelyPosNat`. -/
theorem exists_not_coversUniquelyPosNat :
    ∃ S : List CongruenceClass, S ≠ [] ∧ ¬ CoversUniquelyPosNat S :=
  ⟨[⟨0, 2⟩], List.cons_ne_nil _ _, not_coversUniquelyPosNat_zero_two⟩

/-- Non-degenerate positive witness for `CoversUniquelyNat` of length at least `2`. -/
theorem exists_coversUniquelyNat : ∃ S : List CongruenceClass, 2 ≤ S.length ∧ CoversUniquelyNat S :=
  ⟨parityCoveringSystem, by decide, isDisjointCoveringSystem_parityCoveringSystem.coversUniquelyNat⟩

/-- Nonempty negative witness for `CoversUniquelyNat`. -/
theorem exists_not_coversUniquelyNat : ∃ S : List CongruenceClass, S ≠ [] ∧ ¬ CoversUniquelyNat S :=
  ⟨[⟨0, 2⟩], List.cons_ne_nil _ _, not_coversUniquelyNat_zero_two⟩

/-- Non-degenerate positive witness for `CoversUniquelyInt` of length at least `2`. -/
theorem exists_coversUniquelyInt : ∃ S : List CongruenceClass, 2 ≤ S.length ∧ CoversUniquelyInt S :=
  ⟨parityCoveringSystem, by decide, isDisjointCoveringSystem_parityCoveringSystem.2⟩

/-- Nonempty negative witness for `CoversUniquelyInt`. -/
theorem exists_not_coversUniquelyInt : ∃ S : List CongruenceClass, S ≠ [] ∧ ¬ CoversUniquelyInt S :=
  ⟨[⟨0, 2⟩], List.cons_ne_nil _ _, not_coversUniquelyInt_zero_two⟩

/-- Non-degenerate positive witness for `CoversUniquelyFin` with `1 < M`. -/
theorem exists_coversUniquelyFin :
    ∃ (S : List CongruenceClass) (M : ℕ), 1 < M ∧ CoversUniquelyFin S M :=
  ⟨parityCoveringSystem, 2, by decide, coversUniquelyFin_parityCoveringSystem⟩

/-- Non-degenerate negative witness for `CoversUniquelyFin` with `1 < M`. -/
theorem exists_not_coversUniquelyFin :
    ∃ (S : List CongruenceClass) (M : ℕ), 1 < M ∧ ¬ CoversUniquelyFin S M :=
  ⟨[⟨0, 2⟩], 2, by decide, not_coversUniquelyFin_zero_two⟩

/-- Non-degenerate positive witness for `IsDisjointCoveringSystem` of length at least `2`. -/
theorem exists_isDisjointCoveringSystem :
    ∃ S : List CongruenceClass, 2 ≤ S.length ∧ IsDisjointCoveringSystem S :=
  ⟨parityCoveringSystem, by decide, isDisjointCoveringSystem_parityCoveringSystem⟩

/-- Nonempty negative witness for `IsDisjointCoveringSystem`. -/
theorem exists_not_isDisjointCoveringSystem :
    ∃ S : List CongruenceClass, S ≠ [] ∧ ¬ IsDisjointCoveringSystem S :=
  ⟨[⟨0, 2⟩], List.cons_ne_nil _ _, not_isDisjointCoveringSystem_zero_two⟩

end ExamplesAndWitnesses

end CongruenceClass

end Int
