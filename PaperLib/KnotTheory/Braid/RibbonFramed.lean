module

public import PaperLib.KnotTheory.JonesPolynomial.Basic
public import TauCeti.KnotTheory.Markov.Framed

/-!
# Writhe Parity, Balanced Ribbon Equivalence, and Seifert-Framed Classification

This module develops crossing writhe, strand count, and Bennequin's algebraic self-linking number
on Artin braids and Markov braids, proves the permutation-sign and writhe–strand–component parity
laws, introduces balanced double-stabilization ribbon moves and ribbon equivalence together with the
invariance of unnormalized Jimbo and Temperley–Lieb quantum traces, and establishes Seifert-framed
multiset and total-framing invariants along with the complete classification of Seifert-framed
Markov equivalence classes over knot presentations.

## Main declarations

- `PaperLib.BraidGroup.writhe`: algebraic crossing writhe (exponent sum) on `BraidGroup n`, with
  `BraidGroup.writhe_def`, `BraidGroup.writhe_one`, `BraidGroup.writhe_mul`,
  `BraidGroup.writhe_inv`, `BraidGroup.writhe_pow`, `BraidGroup.writhe_zpow`,
  `BraidGroup.writhe_sigma`, `BraidGroup.writhe_strandIncl`, `BraidGroup.writhe_castAdd`,
  `BraidGroup.writhe_natAdd`, `BraidGroup.writhe_mirror`, `BraidGroup.writhe_reverse`, and
  `BraidGroup.sign_permHom`.
- `PaperLib.MarkovBraid.strands`, `PaperLib.MarkovBraid.writhe`, `PaperLib.MarkovBraid.selfLinking`:
  strand count $s(\beta) = n + 1$, crossing writhe $w(\beta)$, and Bennequin self-linking number
  $\mathrm{sl}(\beta) = w(\beta) - s(\beta)$ on `MarkovBraid`, with conjugation, stabilization,
  mirror, reversal, and parity laws (`MarkovBraid.neg_one_zpow_writhe`,
  `MarkovBraid.even_writhe_iff`, `MarkovBraid.two_dvd_writhe_iff`,
  `MarkovBraid.even_selfLinking_add_componentCount`,
  `MarkovBraid.two_dvd_selfLinking_add_componentCount`, `MarkovBraid.IsKnot.odd_selfLinking`,
  `MarkovBraid.IsKnot.even_writhe_iff_odd_strands`,
  `MarkovBraid.IsKnot.odd_writhe_of_even_strands`,
  `MarkovBraid.IsKnot.writhe_ne_zero_of_even_strands`,
  `MarkovEquiv.strands_modEq_two_of_writhe_eq`, `MarkovEquiv.even_strands_iff_of_writhe_eq`).
- `PaperLib.IsRibbonMove`, `PaperLib.RibbonEquiv`, `PaperLib.MarkovBraid.rawJonesTrace`: elementary
  balanced ribbon moves, balanced ribbon equivalence, and the unnormalized Temperley–Lieb Jones
  trace, with ribbon invariance of writhe, strand and self-linking parity, Turaev's unnormalized
  Jimbo weighted trace (`IsRibbonMove.jimboWeightedTrace_eq`, `RibbonEquiv.jimboWeightedTrace_eq`),
  and `MarkovBraid.rawJonesTrace` (`IsRibbonMove.rawJonesTrace_eq`, `RibbonEquiv.rawJonesTrace_eq`),
  plus nontriviality and strictness witnesses (`ribbonEquiv_stabilizePosNeg_unknot`,
  `markovEquiv_double_pos_stabilize_unknot`, `not_ribbonEquiv_double_pos_stabilize_unknot`).
- `PaperLib.FramedMarkovBraid.framingMultiset`, `PaperLib.FramedMarkovBraid.totalFraming`,
  `PaperLib.FramedMarkovBraid.twistInvariant`: Seifert-framed component coefficient multiset, total
  framing, and framing-twisted invariants, their invariance under `FramedMarkovEquiv`
  (`FramedMarkovEquiv.framingMultiset_eq`, `FramedMarkovEquiv.totalFraming_eq`,
  `FramedMarkovEquiv.twistInvariant_eq`), the complete classification of framed knot presentations
  (`FramedMarkovBraid.framedMarkovEquiv_iff_of_isKnot`), and the two-component unlink counterexample
  (`FramedMarkovBraid.twoUnlinkSignedFraming`, `FramedMarkovBraid.twoUnlinkZeroFraming`,
  `FramedMarkovBraid.not_framedMarkovEquiv_twoUnlinkSignedFraming`).
-/

public section

namespace PaperLib

open TauCeti

/-! ### Crossing writhe and permutation sign on Artin braid groups -/

namespace BraidGroup

open TauCeti.BraidGroup

/-- The algebraic crossing writhe (exponent sum) of an Artin braid `b : BraidGroup n`, sending each
standard generator `sigma i` to `1 : ℤ`. -/
def writhe {n : ℕ} (b : BraidGroup n) : ℤ :=
  Multiplicative.toAdd (ArtinGroup.exponentSum _ b)

/-- Defining equation for `BraidGroup.writhe` via `ArtinGroup.exponentSum`. -/
theorem writhe_def {n : ℕ} (b : BraidGroup n) :
    writhe b = Multiplicative.toAdd (ArtinGroup.exponentSum _ b) := (rfl)

/-- The trivial braid has crossing writhe `0`. -/
@[simp, grind =] theorem writhe_one {n : ℕ} : writhe (1 : BraidGroup n) = 0 := by
  rw [writhe_def, map_one, toAdd_one]

/-- Crossing writhe is additive under braid multiplication. -/
@[simp, grind =] theorem writhe_mul {n : ℕ} (a b : BraidGroup n) :
    writhe (a * b) = writhe a + writhe b := by
  rw [writhe_def, writhe_def, writhe_def, map_mul, toAdd_mul]

/-- Inverting a braid negates its crossing writhe. -/
@[simp, grind =] theorem writhe_inv {n : ℕ} (b : BraidGroup n) : writhe b⁻¹ = -writhe b := by
  rw [writhe_def, writhe_def, map_inv, toAdd_inv]

/-- Raising a braid to a natural power multiplies its crossing writhe by `k`. -/
@[simp, grind =] theorem writhe_pow {n : ℕ} (b : BraidGroup n) (k : ℕ) :
    writhe (b ^ k) = k * writhe b := by
  rw [writhe_def, writhe_def, map_pow, toAdd_pow, nsmul_eq_mul]

/-- Raising a braid to an integer power multiplies its crossing writhe by `k`. -/
@[simp, grind =] theorem writhe_zpow {n : ℕ} (b : BraidGroup n) (k : ℤ) :
    writhe (b ^ k) = k * writhe b := by
  rw [writhe_def, writhe_def, map_zpow, toAdd_zpow, zsmul_eq_mul, Int.cast_id]

/-- Every standard positive generator `sigma i` has crossing writhe `1`. -/
@[simp, grind =] theorem writhe_sigma {n : ℕ} (i : Fin (n - 1)) : writhe (sigma i) = 1 := by
  rw [writhe_def, exponentSum_sigma, toAdd_ofAdd]

/-- Adding an uncrossed top strand preserves crossing writhe. -/
@[simp, grind =] theorem writhe_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    writhe (strandIncl b) = writhe b := by
  rw [writhe_def, writhe_def, exponentSum_strandIncl]

/-- Placing a braid on the bottom `n + 1` strands preserves crossing writhe. -/
@[simp, grind =] theorem writhe_castAdd {n : ℕ} (m : ℕ) (b : BraidGroup (n + 1)) :
    writhe (castAdd m b) = writhe b := by
  have h : (ArtinGroup.exponentSum (CoxeterMatrix.A (n + m + 1 - 1))).comp (castAdd m) =
      ArtinGroup.exponentSum (CoxeterMatrix.A (n + 1 - 1)) :=
    hom_ext fun i ↦ by
      rw [MonoidHom.comp_apply, castAdd_sigma, exponentSum_sigma, exponentSum_sigma]
  rw [writhe_def, writhe_def, ← DFunLike.congr_fun h b, MonoidHom.comp_apply]

/-- Shifting a braid onto the top `m + 1` strands preserves crossing writhe. -/
@[simp, grind =] theorem writhe_natAdd (n : ℕ) {m : ℕ} (b : BraidGroup (m + 1)) :
    writhe (natAdd n b) = writhe b := by
  have h : (ArtinGroup.exponentSum (CoxeterMatrix.A (n + m + 1 - 1))).comp (natAdd n) =
      ArtinGroup.exponentSum (CoxeterMatrix.A (m + 1 - 1)) :=
    hom_ext fun i ↦ by
      rw [MonoidHom.comp_apply, natAdd_sigma, exponentSum_sigma, exponentSum_sigma]
  rw [writhe_def, writhe_def, ← DFunLike.congr_fun h b, MonoidHom.comp_apply]

/-- Mirror reflection negates crossing writhe. -/
@[simp, grind =] theorem writhe_mirror {n : ℕ} (b : BraidGroup n) :
    writhe (mirror b) = -writhe b := by
  rw [writhe_def, writhe_def, exponentSum_mirror, toAdd_inv]

/-- Orientation reversal preserves crossing writhe. -/
@[simp, grind =] theorem writhe_reverse {n : ℕ} (b : BraidGroup n) :
    writhe (reverse b) = writhe b := by
  rw [writhe_def, writhe_def, exponentSum_reverse]

/-- For every `s : ℕ` and `g : BraidGroup s`, the sign of the underlying strand permutation equals
`(-1 : ℤˣ) ^ writhe g`. -/
theorem sign_permHom {s : ℕ} (g : BraidGroup s) :
    Equiv.Perm.sign (permHom s g) = (-1 : ℤˣ) ^ writhe g := by
  induction g using sigma_induction_on with
  | sigma i =>
    rw [permHom_sigma, transposition_eq_swap, Equiv.Perm.sign_swap (strand_ne_strandSucc i),
      writhe_sigma, zpow_one]
  | one => simp
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb, writhe_mul, zpow_add]
  | inv b hb => rw [map_inv, map_inv, hb, writhe_inv, zpow_neg]

end BraidGroup

/-! ### Strand count, writhe, self-linking number, and parity laws on Markov braids -/

namespace MarkovBraid

open TauCeti.MarkovBraid TauCeti.BraidGroup BraidGroup

/-- The number of strands `n + 1` of a Markov braid `β = ⟨n, b⟩`. -/
def strands (β : MarkovBraid) : ℕ := β.predStrands + 1

/-- Defining equation for `MarkovBraid.strands`. -/
theorem strands_def (β : MarkovBraid) : strands β = β.predStrands + 1 := (rfl)

/-- Strand count of the pair constructor `⟨n, b⟩` is `n + 1`. -/
@[simp, grind =] theorem strands_mk (n : ℕ) (b : BraidGroup (n + 1)) : strands ⟨n, b⟩ = n + 1 :=
  (rfl)

/-- Every Markov braid has a positive number of strands. -/
theorem strands_pos (β : MarkovBraid) : 0 < strands β := by rw [strands_def]; omega

/-- Every Markov braid has at least one strand. -/
theorem one_le_strands (β : MarkovBraid) : 1 ≤ strands β := strands_pos β

/-- The closure component count of a Markov braid never exceeds its strand count. -/
theorem componentCount_le_strands (β : MarkovBraid) : β.componentCount ≤ strands β := by
  rw [componentCount_eq_orbitCount, strands_def]
  simpa using (permHom (β.predStrands + 1) β.braid).orbitCount_le_card

/-- Mirror reflection preserves the strand count of a Markov braid. -/
@[simp] theorem strands_mirror (β : MarkovBraid) : strands β.mirror = strands β := by
  rw [strands_def, strands_def, predStrands_mirror]

/-- Orientation reversal preserves the strand count of a Markov braid. -/
@[simp] theorem strands_reverse (β : MarkovBraid) : strands β.reverse = strands β := by
  rw [strands_def, strands_def, predStrands_reverse]

/-- The crossing writhe of a Markov braid `β`, defined as `BraidGroup.writhe β.braid`. -/
def writhe (β : MarkovBraid) : ℤ := BraidGroup.writhe β.braid

/-- Defining equation for `MarkovBraid.writhe`. -/
theorem writhe_def (β : MarkovBraid) : writhe β = BraidGroup.writhe β.braid := (rfl)

/-- Crossing writhe of the pair constructor `⟨n, b⟩` is `BraidGroup.writhe b`. -/
@[simp, grind =] theorem writhe_mk (n : ℕ) (b : BraidGroup (n + 1)) :
    writhe ⟨n, b⟩ = BraidGroup.writhe b := (rfl)

/-- Mirror reflection negates the crossing writhe of a Markov braid. -/
@[simp] theorem writhe_mirror (β : MarkovBraid) : writhe β.mirror = -writhe β := by
  rcases β with ⟨n, b⟩; simp

/-- Orientation reversal preserves the crossing writhe of a Markov braid. -/
@[simp] theorem writhe_reverse (β : MarkovBraid) : writhe β.reverse = writhe β := by
  rcases β with ⟨n, b⟩; simp

/-- Conjugation preserves the writhe of a Markov braid. -/
theorem writhe_conj {n : ℕ} (b c : BraidGroup (n + 1)) :
    writhe ⟨n, c * b * c⁻¹⟩ = writhe ⟨n, b⟩ := by simp

/-- Positive stabilization increases the writhe of a Markov braid by `1`. -/
theorem writhe_stabilize {n : ℕ} (b : BraidGroup (n + 1)) :
    writhe ⟨n + 1, strandIncl b * sigma (Fin.last n)⟩ = writhe ⟨n, b⟩ + 1 := by simp

/-- Negative stabilization decreases the writhe of a Markov braid by `1`. -/
theorem writhe_stabilizeInv {n : ℕ} (b : BraidGroup (n + 1)) :
    writhe ⟨n + 1, strandIncl b * (sigma (Fin.last n))⁻¹⟩ = writhe ⟨n, b⟩ - 1 := by
  simp [sub_eq_add_neg]

/-- The algebraic Bennequin self-linking number `w(β) - s(β)` of a Markov braid `β`. -/
def selfLinking (β : MarkovBraid) : ℤ := writhe β - strands β

/-- Defining equation for `MarkovBraid.selfLinking`. -/
theorem selfLinking_def (β : MarkovBraid) : selfLinking β = writhe β - strands β := (rfl)

/-- Algebraic Bennequin self-linking number of the pair constructor `⟨n, b⟩`. -/
@[simp, grind =] theorem selfLinking_mk (n : ℕ) (b : BraidGroup (n + 1)) :
    selfLinking ⟨n, b⟩ = BraidGroup.writhe b - (n + 1 : ℤ) := by
  rw [selfLinking_def, writhe_mk, strands_mk, Nat.cast_add, Nat.cast_one]

/-- Conjugation preserves Bennequin's self-linking number. -/
theorem selfLinking_conj {n : ℕ} (b c : BraidGroup (n + 1)) :
    selfLinking ⟨n, c * b * c⁻¹⟩ = selfLinking ⟨n, b⟩ := by
  rw [selfLinking_def, selfLinking_def, writhe_conj, strands_mk, strands_mk]

/-- Positive stabilization preserves Bennequin's self-linking number, since both writhe and strand
count increase by `1`. -/
theorem selfLinking_stabilize {n : ℕ} (b : BraidGroup (n + 1)) :
    selfLinking ⟨n + 1, strandIncl b * sigma (Fin.last n)⟩ = selfLinking ⟨n, b⟩ := by
  rw [selfLinking_def, selfLinking_def, writhe_stabilize, strands_mk, strands_mk]
  push_cast; ring

/-- Negative stabilization decreases Bennequin's self-linking number by `2`. -/
theorem selfLinking_stabilizeInv {n : ℕ} (b : BraidGroup (n + 1)) :
    selfLinking ⟨n + 1, strandIncl b * (sigma (Fin.last n))⁻¹⟩ = selfLinking ⟨n, b⟩ - 2 := by
  rw [selfLinking_def, selfLinking_def, writhe_stabilizeInv, strands_mk, strands_mk]
  push_cast; ring

/-- Mirror reflection sends `selfLinking` to `-w(β) - s(β)`. -/
theorem selfLinking_mirror (β : MarkovBraid) :
    selfLinking β.mirror = -writhe β - strands β := by
  rw [selfLinking_def, writhe_mirror, strands_mirror]

/-- Orientation reversal preserves Bennequin's algebraic self-linking number. -/
@[simp] theorem selfLinking_reverse (β : MarkovBraid) :
    selfLinking β.reverse = selfLinking β := by
  rw [selfLinking_def, selfLinking_def, writhe_reverse, strands_reverse]

private theorem neg_one_zpow_eq_one_iff (k : ℤ) : (-1 : ℤˣ) ^ k = 1 ↔ Even k := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2 : m + m = 2 * m := by ring
    rw [h2, zpow_mul]; simp
  · have hodd : ¬ Even (2 * m + 1) := Int.not_even_iff_odd.mpr ⟨m, rfl⟩
    rw [zpow_add, zpow_mul]; simp [hodd]

private theorem neg_one_pow_eq_one_iff (k : ℕ) : (-1 : ℤˣ) ^ k = 1 ↔ Even k := by
  simpa only [zpow_natCast, Int.even_natCast] using neg_one_zpow_eq_one_iff (k : ℤ)

/-- For every Markov braid `β`, `(-1) ^ w(β) = (-1) ^ (s(β) - c(β))` in `ℤˣ`. -/
theorem neg_one_zpow_writhe (β : MarkovBraid) :
    (-1 : ℤˣ) ^ writhe β = (-1 : ℤˣ) ^ (strands β - β.componentCount) := by
  rw [writhe_def, strands_def, componentCount_eq_orbitCount, ← BraidGroup.sign_permHom,
    Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, Fintype.card_fin]

/-- The crossing writhe of `β` is even if and only if `s(β) - c(β)` is even. -/
theorem even_writhe_iff (β : MarkovBraid) :
    Even (writhe β) ↔ Even (strands β - β.componentCount) := by
  rw [← neg_one_zpow_eq_one_iff, ← neg_one_pow_eq_one_iff, neg_one_zpow_writhe]

/-- Integer-cast form of `MarkovBraid.even_writhe_iff`: `w(β)` is even if and only if
`(s(β) : ℤ) - c(β)` is even. -/
theorem even_writhe_iff_int (β : MarkovBraid) :
    Even (writhe β) ↔ Even ((strands β : ℤ) - β.componentCount) := by
  rw [even_writhe_iff, ← Int.even_natCast, Nat.cast_sub (componentCount_le_strands β)]

/-- Two divides `w(β)` in `ℤ` if and only if `2` divides `s(β) - c(β)` in `ℕ`. -/
theorem two_dvd_writhe_iff (β : MarkovBraid) :
    (2 : ℤ) ∣ writhe β ↔ 2 ∣ (strands β - β.componentCount) := by
  rw [← even_iff_two_dvd, ← even_iff_two_dvd, even_writhe_iff]

/-- For every Markov braid `β`, `sl(β) + c(β)` is even. -/
theorem even_selfLinking_add_componentCount (β : MarkovBraid) :
    Even (selfLinking β + β.componentCount) := by
  have heq : selfLinking β + β.componentCount =
      writhe β - ((strands β : ℤ) - β.componentCount) := by
    rw [selfLinking_def]; ring
  rw [heq, Int.even_sub]
  exact even_writhe_iff_int β

/-- For every Markov braid `β`, `2` divides `sl(β) + c(β)` in `ℤ`. -/
theorem two_dvd_selfLinking_add_componentCount (β : MarkovBraid) :
    (2 : ℤ) ∣ (selfLinking β + β.componentCount) :=
  even_iff_two_dvd.mp (even_selfLinking_add_componentCount β)

/-- Every Markov braid presenting a knot has odd Bennequin self-linking number. -/
theorem IsKnot.odd_selfLinking {β : MarkovBraid} (hβ : β.IsKnot) :
    Odd (selfLinking β) := by
  have hev := even_selfLinking_add_componentCount β
  rw [(isKnot_iff β).mp hβ, Nat.cast_one, Int.even_add_one] at hev
  exact Int.not_even_iff_odd.mp hev

/-- For a knot presentation `β`, the writhe `w(β)` is even if and only if the strand count `s(β)`
is odd. -/
theorem IsKnot.even_writhe_iff_odd_strands {β : MarkovBraid} (hβ : β.IsKnot) :
    Even (writhe β) ↔ Odd (strands β) := by
  rw [even_writhe_iff_int β, (isKnot_iff β).mp hβ, Nat.cast_one, Int.even_sub_one,
    Int.not_even_iff_odd, Int.odd_natCast]

/-- A knot presentation on an even number of strands has odd writhe. -/
theorem IsKnot.odd_writhe_of_even_strands {β : MarkovBraid} (hβ : β.IsKnot)
    (hs : Even (strands β)) : Odd (writhe β) := by
  rw [← Int.not_even_iff_odd, IsKnot.even_writhe_iff_odd_strands hβ, ← Nat.not_even_iff_odd]
  exact not_not.mpr hs

/-- A knot presentation on an even number of strands cannot have zero writhe. -/
theorem IsKnot.writhe_ne_zero_of_even_strands {β : MarkovBraid} (hβ : β.IsKnot)
    (hs : Even (strands β)) : writhe β ≠ 0 := by
  intro hw
  have hodd := IsKnot.odd_writhe_of_even_strands hβ hs
  rw [hw] at hodd
  exact Int.not_even_iff_odd.mpr hodd Even.zero

end MarkovBraid

/-- Markov-equivalent braids with equal writhe have strand counts of the same parity. -/
theorem MarkovEquiv.even_strands_iff_of_writhe_eq {β γ : MarkovBraid}
    (h : MarkovEquiv β γ) (hw : MarkovBraid.writhe β = MarkovBraid.writhe γ) :
    Even (MarkovBraid.strands β) ↔ Even (MarkovBraid.strands γ) := by
  have hev : Even ((MarkovBraid.strands β : ℤ) - β.componentCount) ↔
      Even ((MarkovBraid.strands γ : ℤ) - γ.componentCount) := by
    rw [← MarkovBraid.even_writhe_iff_int β, ← MarkovBraid.even_writhe_iff_int γ, hw]
  rw [h.componentCount_eq, Int.even_sub, Int.even_sub] at hev
  rw [← Int.even_natCast, ← Int.even_natCast]
  tauto

/-- Markov-equivalent braids with equal writhe have strand counts congruent modulo `2`. -/
theorem MarkovEquiv.strands_modEq_two_of_writhe_eq {β γ : MarkovBraid}
    (h : MarkovEquiv β γ) (hw : MarkovBraid.writhe β = MarkovBraid.writhe γ) :
    MarkovBraid.strands β ≡ MarkovBraid.strands γ [MOD 2] := by
  have hev := MarkovEquiv.even_strands_iff_of_writhe_eq h hw
  rw [Nat.even_iff, Nat.even_iff] at hev
  rw [Nat.ModEq]; omega

/-! ### Balanced ribbon moves, ribbon equivalence, and unnormalized quantum traces -/

/-- An elementary balanced ribbon move on `MarkovBraid`: either braid conjugation within a fixed
strand count, or one of the two opposite-sign double stabilizations pairing a positive and a
negative Markov stabilization. -/
inductive IsRibbonMove : MarkovBraid → MarkovBraid → Prop
  /-- Conjugation inside `BraidGroup (n + 1)`. -/
  | conj {n : ℕ} (b c : BraidGroup (n + 1)) : IsRibbonMove ⟨n, c * b * c⁻¹⟩ ⟨n, b⟩
  /-- Positive stabilization followed by negative stabilization. -/
  | stabilizePosNeg {n : ℕ} (b : BraidGroup (n + 1)) :
      IsRibbonMove
        ⟨n + 2, BraidGroup.strandIncl (BraidGroup.strandIncl b * BraidGroup.sigma (Fin.last n)) *
          (BraidGroup.sigma (Fin.last (n + 1)))⁻¹⟩
        ⟨n, b⟩
  /-- Negative stabilization followed by positive stabilization. -/
  | stabilizeNegPos {n : ℕ} (b : BraidGroup (n + 1)) :
      IsRibbonMove
        ⟨n + 2, BraidGroup.strandIncl
            (BraidGroup.strandIncl b * (BraidGroup.sigma (Fin.last n))⁻¹) *
          BraidGroup.sigma (Fin.last (n + 1))⟩
        ⟨n, b⟩

/-- Balanced ribbon equivalence on `MarkovBraid`, generated by `IsRibbonMove`. -/
def RibbonEquiv : MarkovBraid → MarkovBraid → Prop := Relation.EqvGen IsRibbonMove

/-- Every single balanced ribbon move gives a balanced ribbon equivalence. -/
theorem IsRibbonMove.ribbonEquiv {β γ : MarkovBraid} (h : IsRibbonMove β γ) : RibbonEquiv β γ :=
  Relation.EqvGen.rel _ _ h

namespace RibbonEquiv

/-- Balanced ribbon equivalence is an equivalence relation. -/
theorem equivalence : Equivalence RibbonEquiv := Relation.EqvGen.equivalence IsRibbonMove

/-- Balanced ribbon equivalence is reflexive. -/
@[refl] theorem refl (β : MarkovBraid) : RibbonEquiv β β := Relation.EqvGen.refl β

/-- Balanced ribbon equivalence is symmetric. -/
@[symm] theorem symm {β γ : MarkovBraid} (h : RibbonEquiv β γ) : RibbonEquiv γ β :=
  Relation.EqvGen.symm _ _ h

/-- Balanced ribbon equivalence is transitive. -/
@[trans] theorem trans {β γ δ : MarkovBraid} (h : RibbonEquiv β γ) (h' : RibbonEquiv γ δ) :
    RibbonEquiv β δ := Relation.EqvGen.trans _ _ _ h h'

/-- Induction principle for balanced ribbon equivalence. -/
theorem induction {motive : MarkovBraid → MarkovBraid → Prop}
    (move : ∀ {β γ : MarkovBraid}, IsRibbonMove β γ → motive β γ)
    (refl : ∀ β : MarkovBraid, motive β β)
    (symm : ∀ {β γ : MarkovBraid}, RibbonEquiv β γ → motive β γ → motive γ β)
    (trans : ∀ {β γ δ : MarkovBraid}, RibbonEquiv β γ → RibbonEquiv γ δ →
      motive β γ → motive γ δ → motive β δ)
    {β γ : MarkovBraid} (h : RibbonEquiv β γ) : motive β γ := by
  induction h with
  | rel _ _ hm => exact move hm
  | refl β => exact refl β
  | symm _ _ h ih => exact symm h ih
  | trans _ _ _ h h' ih ih' => exact trans h h' ih ih'

end RibbonEquiv

/-- Every elementary balanced ribbon move induces an ordinary Markov equivalence. -/
theorem IsRibbonMove.markovEquiv {β γ : MarkovBraid} (h : IsRibbonMove β γ) :
    MarkovEquiv β γ := by
  cases h with
  | conj b c => exact (IsMarkovMove.conj b c).markovEquiv
  | stabilizePosNeg b =>
    exact (IsMarkovMove.stabilizeInv _).markovEquiv.trans (IsMarkovMove.stabilize b).markovEquiv
  | stabilizeNegPos b =>
    exact (IsMarkovMove.stabilize _).markovEquiv.trans (IsMarkovMove.stabilizeInv b).markovEquiv

/-- Balanced ribbon equivalence refines ordinary Markov equivalence. -/
theorem RibbonEquiv.markovEquiv {β γ : MarkovBraid} (h : RibbonEquiv β γ) : MarkovEquiv β γ :=
  h.induction IsRibbonMove.markovEquiv MarkovEquiv.refl
    (fun _ ih ↦ ih.symm) (fun _ _ ih ih' ↦ ih.trans ih')

/-- Every elementary balanced ribbon move preserves crossing writhe. -/
theorem IsRibbonMove.writhe_eq {β γ : MarkovBraid} (h : IsRibbonMove β γ) :
    MarkovBraid.writhe β = MarkovBraid.writhe γ := by
  cases h with
  | conj b c => exact MarkovBraid.writhe_conj b c
  | stabilizePosNeg b =>
    rw [MarkovBraid.writhe_stabilizeInv, MarkovBraid.writhe_stabilize]; ring
  | stabilizeNegPos b =>
    rw [MarkovBraid.writhe_stabilize, MarkovBraid.writhe_stabilizeInv]; ring

/-- Balanced ribbon equivalence preserves crossing writhe. -/
theorem RibbonEquiv.writhe_eq {β γ : MarkovBraid} (h : RibbonEquiv β γ) :
    MarkovBraid.writhe β = MarkovBraid.writhe γ :=
  h.induction IsRibbonMove.writhe_eq (fun _ ↦ rfl)
    (fun _ ih ↦ ih.symm) (fun _ _ ih ih' ↦ ih.trans ih')

/-- Balanced ribbon equivalence preserves strand-count parity modulo `2`. -/
theorem RibbonEquiv.strands_modEq_two {β γ : MarkovBraid} (h : RibbonEquiv β γ) :
    MarkovBraid.strands β ≡ MarkovBraid.strands γ [MOD 2] :=
  MarkovEquiv.strands_modEq_two_of_writhe_eq h.markovEquiv h.writhe_eq

/-- Balanced ribbon equivalence preserves Bennequin self-linking parity modulo `2`. -/
theorem RibbonEquiv.selfLinking_modEq_two {β γ : MarkovBraid} (h : RibbonEquiv β γ) :
    MarkovBraid.selfLinking β ≡ MarkovBraid.selfLinking γ [ZMOD 2] := by
  have hs : (MarkovBraid.strands β : ℤ) ≡ (MarkovBraid.strands γ : ℤ) [ZMOD 2] :=
    Int.natCast_modEq_iff.mpr h.strands_modEq_two
  rw [MarkovBraid.selfLinking_def, MarkovBraid.selfLinking_def, h.writhe_eq]
  exact Int.ModEq.rfl.sub hs

namespace MarkovBraid

open TauCeti.MarkovBraid TemperleyLieb

/-- The unnormalized Temperley–Lieb Jones trace of a Markov braid `β` at unit parameter `A : Rˣ`,
defined as the Temperley–Lieb Markov trace of the Jones representation of `β.braid` without the
`(-A ^ 3) ^ (-w(β))` writhe normalization factor. -/
def rawJonesTrace {R : Type*} [CommRing R] (β : MarkovBraid) (A : Rˣ) : R :=
  markovTrace (A ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq A)
    (jones (β.predStrands + 1) A β.braid :
      TemperleyLieb R (jonesDelta A) (β.predStrands + 1))

/-- Defining equation for `MarkovBraid.rawJonesTrace`. -/
theorem rawJonesTrace_def {R : Type*} [CommRing R] (β : MarkovBraid) (A : Rˣ) :
    rawJonesTrace β A =
      markovTrace (A ^ 2) (jonesDelta_eq_neg_sq_add_inv_sq A)
        (jones (β.predStrands + 1) A β.braid :
          TemperleyLieb R (jonesDelta A) (β.predStrands + 1)) := (rfl)

/-- The writhe-normalized Jones trace equals `(-A ^ 3) ^ (-w(β))` times `rawJonesTrace β A`. -/
theorem jonesTrace_eq_mul_rawJonesTrace {R : Type*} [CommRing R] (β : MarkovBraid) (A : Rˣ) :
    β.jonesTrace A = (((-A ^ 3) ^ (-writhe β) : Rˣ) : R) * rawJonesTrace β A := by
  rw [jonesTrace_def, rawJonesTrace_def, writhe_def, BraidGroup.writhe_def]

private theorem rawJonesTrace_eq_mul_jonesTrace {R : Type*} [CommRing R] (β : MarkovBraid)
    (A : Rˣ) :
    rawJonesTrace β A = (((-A ^ 3) ^ writhe β : Rˣ) : R) * β.jonesTrace A := by
  rw [jonesTrace_eq_mul_rawJonesTrace, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel,
    zpow_zero, Units.val_one, one_mul]

/-- Conjugation preserves the unnormalized Temperley–Lieb Jones trace. -/
theorem rawJonesTrace_conj {R : Type*} [CommRing R] {n : ℕ} (A : Rˣ)
    (b c : BraidGroup (n + 1)) :
    rawJonesTrace ⟨n, c * b * c⁻¹⟩ A = rawJonesTrace ⟨n, b⟩ A := by
  rw [rawJonesTrace_eq_mul_jonesTrace, rawJonesTrace_eq_mul_jonesTrace, writhe_conj,
    jonesTrace_conj]

/-- Positive stabilization scales `rawJonesTrace` by `-A ^ 3`. -/
theorem rawJonesTrace_stabilize {R : Type*} [CommRing R] {n : ℕ} (A : Rˣ)
    (b : BraidGroup (n + 1)) :
    rawJonesTrace ⟨n + 1, BraidGroup.strandIncl b * BraidGroup.sigma (Fin.last n)⟩ A =
      ((-A ^ 3 : Rˣ) : R) * rawJonesTrace ⟨n, b⟩ A := by
  rw [rawJonesTrace_eq_mul_jonesTrace, rawJonesTrace_eq_mul_jonesTrace, writhe_stabilize,
    jonesTrace_stabilize, zpow_add_one, mul_comm ((-A ^ 3) ^ writhe ⟨n, b⟩), Units.val_mul,
    mul_assoc]

/-- Negative stabilization scales `rawJonesTrace` by `(-A ^ 3)⁻¹`. -/
theorem rawJonesTrace_stabilizeInv {R : Type*} [CommRing R] {n : ℕ} (A : Rˣ)
    (b : BraidGroup (n + 1)) :
    rawJonesTrace ⟨n + 1, BraidGroup.strandIncl b * (BraidGroup.sigma (Fin.last n))⁻¹⟩ A =
      (((-A ^ 3 : Rˣ)⁻¹ : Rˣ) : R) * rawJonesTrace ⟨n, b⟩ A := by
  rw [rawJonesTrace_eq_mul_jonesTrace, rawJonesTrace_eq_mul_jonesTrace, writhe_stabilizeInv,
    jonesTrace_stabilizeInv, zpow_sub_one, mul_comm ((-A ^ 3) ^ writhe ⟨n, b⟩), Units.val_mul,
    mul_assoc]

/-- The unnormalized Temperley–Lieb Jones trace of the trivial braid on `n + 1` strands equals
`jonesDelta A ^ (n + 1)`. -/
@[simp] theorem rawJonesTrace_one {R : Type*} [CommRing R] (n : ℕ) (A : Rˣ) :
    rawJonesTrace ⟨n, 1⟩ A = jonesDelta A ^ (n + 1) := by
  rw [rawJonesTrace_def, map_one, Units.val_one, markovTrace_one]

end MarkovBraid

/-- Every elementary balanced ribbon move preserves Turaev's unnormalized Jimbo weighted trace. -/
theorem IsRibbonMove.jimboWeightedTrace_eq {R : Type*} [CommRing R] {N : ℕ}
    {β γ : MarkovBraid} (h : IsRibbonMove β γ) (q : Rˣ) :
    KnotTheory.jimboWeightedTrace (N := N) q β.braid =
      KnotTheory.jimboWeightedTrace (N := N) q γ.braid := by
  cases h with
  | conj b c => exact KnotTheory.jimboWeightedTrace_conj q b c
  | stabilizePosNeg b =>
    rw [KnotTheory.jimboWeightedTrace_stabilizeInv, KnotTheory.jimboWeightedTrace_stabilize,
      ← mul_assoc, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one, one_mul]
  | stabilizeNegPos b =>
    rw [KnotTheory.jimboWeightedTrace_stabilize, KnotTheory.jimboWeightedTrace_stabilizeInv,
      ← mul_assoc, ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one, one_mul]

/-- Balanced ribbon equivalence preserves Turaev's unnormalized Jimbo weighted trace. -/
theorem RibbonEquiv.jimboWeightedTrace_eq {R : Type*} [CommRing R] {N : ℕ}
    {β γ : MarkovBraid} (h : RibbonEquiv β γ) (q : Rˣ) :
    KnotTheory.jimboWeightedTrace (N := N) q β.braid =
      KnotTheory.jimboWeightedTrace (N := N) q γ.braid :=
  h.induction (fun hm ↦ hm.jimboWeightedTrace_eq q) (fun _ ↦ rfl)
    (fun _ ih ↦ ih.symm) (fun _ _ ih ih' ↦ ih.trans ih')

/-- Every elementary balanced ribbon move preserves the unnormalized Temperley–Lieb Jones trace. -/
theorem IsRibbonMove.rawJonesTrace_eq {R : Type*} [CommRing R]
    {β γ : MarkovBraid} (h : IsRibbonMove β γ) (A : Rˣ) :
    MarkovBraid.rawJonesTrace β A = MarkovBraid.rawJonesTrace γ A := by
  cases h with
  | conj b c => exact MarkovBraid.rawJonesTrace_conj A b c
  | stabilizePosNeg b =>
    rw [MarkovBraid.rawJonesTrace_stabilizeInv, MarkovBraid.rawJonesTrace_stabilize,
      ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  | stabilizeNegPos b =>
    rw [MarkovBraid.rawJonesTrace_stabilize, MarkovBraid.rawJonesTrace_stabilizeInv,
      ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- Balanced ribbon equivalence preserves the unnormalized Temperley–Lieb Jones trace. -/
theorem RibbonEquiv.rawJonesTrace_eq {R : Type*} [CommRing R]
    {β γ : MarkovBraid} (h : RibbonEquiv β γ) (A : Rˣ) :
    MarkovBraid.rawJonesTrace β A = MarkovBraid.rawJonesTrace γ A :=
  h.induction (fun hm ↦ hm.rawJonesTrace_eq A) (fun _ ↦ rfl)
    (fun _ ih ↦ ih.symm) (fun _ _ ih ih' ↦ ih.trans ih')

/-- Positive–negative double stabilization on the one-strand unknot is an elementary balanced
ribbon move from the three-strand presentation to `⟨0, 1⟩`. -/
theorem isRibbonMove_stabilizePosNeg_unknot :
    IsRibbonMove
      ⟨2, BraidGroup.strandIncl (BraidGroup.sigma (n := 2) 0) *
        (BraidGroup.sigma (n := 3) 1)⁻¹⟩
      ⟨0, 1⟩ := by
  simpa using IsRibbonMove.stabilizePosNeg (1 : BraidGroup 1)

/-- Positive–negative double stabilization on the one-strand unknot yields a nontrivial balanced
ribbon equivalence between three-strand and one-strand presentations. -/
theorem ribbonEquiv_stabilizePosNeg_unknot :
    RibbonEquiv
      ⟨2, BraidGroup.strandIncl (BraidGroup.sigma (n := 2) 0) *
        (BraidGroup.sigma (n := 3) 1)⁻¹⟩
      ⟨0, 1⟩ :=
  isRibbonMove_stabilizePosNeg_unknot.ribbonEquiv

/-- Double positive stabilization on the one-strand unknot is Markov equivalent to `⟨0, 1⟩`. -/
theorem markovEquiv_double_pos_stabilize_unknot :
    MarkovEquiv
      ⟨2, BraidGroup.strandIncl (BraidGroup.sigma (n := 2) 0) *
        BraidGroup.sigma (n := 3) 1⟩
      ⟨0, 1⟩ := by
  have h1 := (IsMarkovMove.stabilize (BraidGroup.sigma (n := 2) 0)).markovEquiv
  have h2 : MarkovEquiv ⟨1, BraidGroup.sigma (n := 2) 0⟩ ⟨0, 1⟩ := by
    simpa using (IsMarkovMove.stabilize (1 : BraidGroup 1)).markovEquiv
  exact (by simpa using h1 : MarkovEquiv _ ⟨1, BraidGroup.sigma (n := 2) 0⟩).trans h2

/-- Double positive stabilization on the one-strand unknot has odd strand count `3 ≡ 1 [MOD 2]`,
matching `⟨0, 1⟩` modulo `2`. -/
theorem strands_double_pos_stabilize_unknot_modEq_two :
    MarkovBraid.strands
        ⟨2, BraidGroup.strandIncl (BraidGroup.sigma (n := 2) 0) *
          BraidGroup.sigma (n := 3) 1⟩ ≡
      MarkovBraid.strands ⟨0, 1⟩ [MOD 2] := by
  decide

/-- Double positive stabilization on the one-strand unknot is not balanced-ribbon equivalent to
`⟨0, 1⟩`, witnessing that `RibbonEquiv` is strictly finer than `MarkovEquiv` even among braids of
equal strand-count parity. -/
theorem not_ribbonEquiv_double_pos_stabilize_unknot :
    ¬ RibbonEquiv
      ⟨2, BraidGroup.strandIncl (BraidGroup.sigma (n := 2) 0) *
        BraidGroup.sigma (n := 3) 1⟩
      ⟨0, 1⟩ := by
  intro h
  have hw := h.writhe_eq
  simp at hw

/-- Double positive stabilization on the one-strand unknot is not an elementary balanced ribbon
move to `⟨0, 1⟩`. -/
theorem not_isRibbonMove_double_pos_stabilize_unknot :
    ¬ IsRibbonMove
      ⟨2, BraidGroup.strandIncl (BraidGroup.sigma (n := 2) 0) *
        BraidGroup.sigma (n := 3) 1⟩
      ⟨0, 1⟩ :=
  fun h ↦ not_ribbonEquiv_double_pos_stabilize_unknot h.ribbonEquiv

/-! ### Seifert-framed multisets, total framing, and framed knot classification -/

/-- A knot presentation has a subsingleton type of closure components. -/
theorem MarkovBraid.IsKnot.subsingleton_components {β : MarkovBraid} (hβ : β.IsKnot) :
    Subsingleton β.Components := by
  rw [← Finite.card_le_one_iff_subsingleton, ← β.componentCount_eq_card_components,
    (TauCeti.MarkovBraid.isKnot_iff β).mp hβ]

namespace FramedMarkovBraid

open TauCeti.FramedMarkovBraid

/-- The multiset of Seifert-relative integer framing coefficients across all closure components of
a framed Markov braid `β`. -/
noncomputable def framingMultiset (β : FramedMarkovBraid) : Multiset ℤ :=
  (Fintype.ofFinite β.forgetFraming.Components).elems.val.map β.framing

/-- Defining equation for `FramedMarkovBraid.framingMultiset`. -/
theorem framingMultiset_def (β : FramedMarkovBraid) :
    framingMultiset β =
      (Fintype.ofFinite β.forgetFraming.Components).elems.val.map β.framing := (rfl)

/-- The cardinality of `framingMultiset β` equals the closure component count of `β`. -/
@[simp] theorem card_framingMultiset (β : FramedMarkovBraid) :
    (framingMultiset β).card = β.forgetFraming.componentCount := by
  let _ := Fintype.ofFinite β.forgetFraming.Components
  change ((Finset.univ : Finset β.forgetFraming.Components).val.map β.framing).card = _
  rw [Multiset.card_map, Finset.card_val, TauCeti.MarkovBraid.componentCount_eq_card_components,
    Nat.card_eq_fintype_card, Finset.card_univ]

/-- An integer `k` belongs to `framingMultiset β` if and only if some closure component of `β` has
framing coefficient `k`. -/
theorem mem_framingMultiset_iff (β : FramedMarkovBraid) (k : ℤ) :
    k ∈ framingMultiset β ↔ ∃ q : β.forgetFraming.Components, β.framing q = k := by
  let _ := Fintype.ofFinite β.forgetFraming.Components
  change k ∈ (Finset.univ : Finset β.forgetFraming.Components).val.map β.framing ↔ _
  simp

/-- The total Seifert-relative framing of `β`, defined as the sum of the framing coefficients over
all closure components of `β`. -/
noncomputable def totalFraming (β : FramedMarkovBraid) : ℤ :=
  (Fintype.ofFinite β.forgetFraming.Components).elems.sum β.framing

/-- Defining equation for `FramedMarkovBraid.totalFraming`. -/
theorem totalFraming_def (β : FramedMarkovBraid) :
    totalFraming β = (Fintype.ofFinite β.forgetFraming.Components).elems.sum β.framing := (rfl)

/-- Summing `framingMultiset β` recovers `totalFraming β`. -/
@[simp] theorem sum_framingMultiset (β : FramedMarkovBraid) :
    (framingMultiset β).sum = totalFraming β := (rfl)

/-- The framing-twisted invariant `v ^ tf(β) • I(β.forgetFraming)` associated to an unframed braid
function `I : MarkovBraid → M` and a unit `v : Rˣ` acting on an `R`-module `M`. -/
noncomputable def twistInvariant {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (I : MarkovBraid → M) (v : Rˣ) (β : FramedMarkovBraid) : M :=
  ((v ^ totalFraming β : Rˣ) : R) • I β.forgetFraming

/-- Defining equation for `FramedMarkovBraid.twistInvariant`. -/
theorem twistInvariant_def {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (I : MarkovBraid → M) (v : Rˣ) (β : FramedMarkovBraid) :
    twistInvariant I v β = ((v ^ totalFraming β : Rˣ) : R) • I β.forgetFraming := (rfl)

/-- On any knot presentation `β`, the total framing equals the framing coefficient of its unique
closure component. -/
theorem totalFraming_eq_framing_of_isKnot {β : FramedMarkovBraid}
    (hβ : β.forgetFraming.IsKnot) (q : β.forgetFraming.Components) :
    totalFraming β = β.framing q := by
  let _ := Fintype.ofFinite β.forgetFraming.Components
  have huniv : (Finset.univ : Finset β.forgetFraming.Components) = {q} := by
    ext x; simp [(MarkovBraid.IsKnot.subsingleton_components hβ).elim x q]
  change (Finset.univ : Finset β.forgetFraming.Components).sum β.framing = β.framing q
  rw [huniv, Finset.sum_singleton]

/-- On the one-strand unknot `⟨0, 1⟩`, total framing evaluates `f` at the unique component. -/
@[simp] theorem totalFraming_unknot (f : (⟨0, 1⟩ : MarkovBraid).Components → ℤ) :
    totalFraming ⟨⟨0, 1⟩, f⟩ = f (Quotient.mk _ 0) :=
  totalFraming_eq_framing_of_isKnot TauCeti.MarkovBraid.isKnot_unknot (Quotient.mk _ 0)

end FramedMarkovBraid

/-- Seifert-framed Markov equivalence preserves the multiset of component framing coefficients. -/
theorem FramedMarkovEquiv.framingMultiset_eq {β γ : FramedMarkovBraid}
    (h : FramedMarkovEquiv β γ) :
    FramedMarkovBraid.framingMultiset β = FramedMarkovBraid.framingMultiset γ := by
  obtain ⟨e, he⟩ := h.exists_componentsEquiv
  let _ := Fintype.ofFinite β.forgetFraming.Components
  let _ := Fintype.ofFinite γ.forgetFraming.Components
  change (Finset.univ : Finset β.forgetFraming.Components).val.map β.framing =
    (Finset.univ : Finset γ.forgetFraming.Components).val.map γ.framing
  have hmap : (Finset.univ : Finset γ.forgetFraming.Components).val =
      (Finset.univ : Finset β.forgetFraming.Components).val.map e := by
    simpa only [Finset.map_val, Equiv.coe_toEmbedding] using
      (congrArg Finset.val (Finset.map_univ_equiv e)).symm
  rw [hmap, Multiset.map_map]
  exact congrArg (fun g ↦ (Finset.univ : Finset β.forgetFraming.Components).val.map g)
    (funext fun q ↦ (he q).symm)

/-- Seifert-framed Markov equivalence preserves total framing. -/
theorem FramedMarkovEquiv.totalFraming_eq {β γ : FramedMarkovBraid}
    (h : FramedMarkovEquiv β γ) :
    FramedMarkovBraid.totalFraming β = FramedMarkovBraid.totalFraming γ := by
  rw [← FramedMarkovBraid.sum_framingMultiset β, ← FramedMarkovBraid.sum_framingMultiset γ,
    FramedMarkovEquiv.framingMultiset_eq h]

/-- Any Markov-invariant function `I : MarkovBraid → M` yields a framed Markov invariant upon
twisting by `v ^ tf(β)`. -/
theorem FramedMarkovEquiv.twistInvariant_eq {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {I : MarkovBraid → M} (hI : ∀ {β₀ γ₀}, MarkovEquiv β₀ γ₀ → I β₀ = I γ₀)
    (v : Rˣ) {β γ : FramedMarkovBraid} (h : FramedMarkovEquiv β γ) :
    FramedMarkovBraid.twistInvariant I v β = FramedMarkovBraid.twistInvariant I v γ := by
  rw [FramedMarkovBraid.twistInvariant_def, FramedMarkovBraid.twistInvariant_def,
    FramedMarkovEquiv.totalFraming_eq h, hI h.forgetFraming]

namespace FramedMarkovBraid

open TauCeti.FramedMarkovBraid

/-- Conjugating a framed Markov braid preserves its total framing. -/
@[simp] theorem totalFraming_conj (β : FramedMarkovBraid)
    (c : BraidGroup (β.forgetFraming.predStrands + 1)) :
    totalFraming (β.conj c) = totalFraming β :=
  FramedMarkovEquiv.totalFraming_eq (IsFramedMarkovMove.conj β c).framedMarkovEquiv

/-- Positively stabilizing a framed Markov braid preserves its total framing. -/
@[simp] theorem totalFraming_stabilize (β : FramedMarkovBraid) :
    totalFraming β.stabilize = totalFraming β :=
  FramedMarkovEquiv.totalFraming_eq (IsFramedMarkovMove.stabilize β).framedMarkovEquiv

/-- Negatively stabilizing a framed Markov braid preserves its total framing. -/
@[simp] theorem totalFraming_stabilizeInv (β : FramedMarkovBraid) :
    totalFraming β.stabilizeInv = totalFraming β :=
  FramedMarkovEquiv.totalFraming_eq (IsFramedMarkovMove.stabilizeInv β).framedMarkovEquiv

/-- Over knot presentations (`β.forgetFraming.IsKnot`), Seifert-framed Markov equivalence is
completely classified by ordinary Markov equivalence of the underlying braids together with
equality of total framings. -/
theorem framedMarkovEquiv_iff_of_isKnot {β γ : FramedMarkovBraid}
    (hβ : β.forgetFraming.IsKnot) :
    FramedMarkovEquiv β γ ↔
      MarkovEquiv β.forgetFraming γ.forgetFraming ∧ totalFraming β = totalFraming γ := by
  refine ⟨fun h ↦ ⟨h.forgetFraming, FramedMarkovEquiv.totalFraming_eq h⟩, ?_⟩
  rcases β with ⟨β₀, fβ⟩
  rcases γ with ⟨γ₀, fγ⟩
  rintro ⟨hm, htf⟩
  have hγ : γ₀.IsKnot := hm.isKnot_iff.mp hβ
  obtain ⟨g, hg⟩ := hm.exists_framedMarkovEquiv fβ
  have hgtf : totalFraming (⟨γ₀, g⟩ : FramedMarkovBraid) =
      totalFraming (⟨γ₀, fγ⟩ : FramedMarkovBraid) :=
    (FramedMarkovEquiv.totalFraming_eq hg.symm).trans htf
  have hfg : g = fγ := funext fun q ↦ by
    have h1 := totalFraming_eq_framing_of_isKnot (β := ⟨γ₀, g⟩) hγ q
    have h2 := totalFraming_eq_framing_of_isKnot (β := ⟨γ₀, fγ⟩) hγ q
    exact h1.symm.trans (hgtf.trans h2)
  rwa [hfg] at hg

private theorem twoUnlink_sameCycle_eq {x y : Fin 2}
    (hxy : (TauCeti.BraidGroup.permHom 2 (1 : BraidGroup 2)).SameCycle x y) : x = y := by
  rw [map_one, Equiv.Perm.sameCycle_one] at hxy; exact hxy

private noncomputable def twoUnlinkComponentsEquiv :
    Fin 2 ≃ (⟨1, 1⟩ : MarkovBraid).Components :=
  Equiv.ofBijective (Quotient.mk _)
    ⟨fun _ _ hxy ↦ twoUnlink_sameCycle_eq (Quotient.exact hxy), Quotient.mk_surjective⟩

/-- Two-strand trivial braid equipped with Seifert-relative framing `+1` on strand `0` and `-1` on
strand `1`. -/
def twoUnlinkSignedFraming : FramedMarkovBraid where
  forgetFraming := ⟨1, 1⟩
  framing := Quotient.lift (fun i : Fin 2 ↦ if i = 0 then (1 : ℤ) else -1) fun _ _ hxy ↦ by
    rw [twoUnlink_sameCycle_eq hxy]

/-- Two-strand trivial braid equipped with the identically zero Seifert-relative framing. -/
def twoUnlinkZeroFraming : FramedMarkovBraid := ⟨⟨1, 1⟩, 0⟩

/-- Underlying unframed Markov braid of `twoUnlinkSignedFraming`. -/
@[simp] theorem forgetFraming_twoUnlinkSignedFraming :
    twoUnlinkSignedFraming.forgetFraming = ⟨1, 1⟩ := (rfl)

/-- Underlying unframed Markov braid of `twoUnlinkZeroFraming`. -/
@[simp] theorem forgetFraming_twoUnlinkZeroFraming :
    twoUnlinkZeroFraming.forgetFraming = ⟨1, 1⟩ := (rfl)

/-- Both `twoUnlinkSignedFraming` and `twoUnlinkZeroFraming` have the same underlying two-strand
trivial braid `⟨1, 1⟩`. -/
theorem forgetFraming_twoUnlinkSignedFraming_eq_twoUnlinkZeroFraming :
    twoUnlinkSignedFraming.forgetFraming = twoUnlinkZeroFraming.forgetFraming := (rfl)

/-- The signed framing `(+1, -1)` on the two-component unlink has total framing `0`. -/
@[simp] theorem totalFraming_twoUnlinkSignedFraming :
    totalFraming twoUnlinkSignedFraming = 0 := by
  let f : (⟨1, 1⟩ : MarkovBraid).Components → ℤ :=
    Quotient.lift (fun i : Fin 2 ↦ if i = 0 then (1 : ℤ) else -1) fun _ _ hxy ↦ by
      rw [twoUnlink_sameCycle_eq hxy]
  change totalFraming ⟨⟨1, 1⟩, f⟩ = 0
  let _ := Fintype.ofFinite (⟨1, 1⟩ : MarkovBraid).Components
  change ∑ q : (⟨1, 1⟩ : MarkovBraid).Components, f q = 0
  rw [← twoUnlinkComponentsEquiv.sum_comp]
  decide

/-- The zero framing `(0, 0)` on the two-component unlink has total framing `0`. -/
@[simp] theorem totalFraming_twoUnlinkZeroFraming :
    totalFraming twoUnlinkZeroFraming = 0 := by
  let _ := Fintype.ofFinite (⟨1, 1⟩ : MarkovBraid).Components
  change ∑ _q : (⟨1, 1⟩ : MarkovBraid).Components, (0 : ℤ) = 0
  simp

/-- The framing multisets `{1, -1}` and `{0, 0}` on the two-component unlink are distinct. -/
theorem framingMultiset_twoUnlinkSignedFraming_ne :
    framingMultiset twoUnlinkSignedFraming ≠ framingMultiset twoUnlinkZeroFraming := by
  intro h
  have hmem : (1 : ℤ) ∈ framingMultiset twoUnlinkSignedFraming := by
    rw [mem_framingMultiset_iff]
    exact ⟨Quotient.mk _ 0, rfl⟩
  rw [h, mem_framingMultiset_iff] at hmem
  rcases hmem with ⟨_, h0⟩
  exact Int.zero_ne_one h0

/-- Although `twoUnlinkSignedFraming` and `twoUnlinkZeroFraming` have the same underlying braid and
both have `totalFraming = 0`, they are not Seifert-framed Markov equivalent. -/
theorem not_framedMarkovEquiv_twoUnlinkSignedFraming :
    ¬ FramedMarkovEquiv twoUnlinkSignedFraming twoUnlinkZeroFraming := fun h ↦
  framingMultiset_twoUnlinkSignedFraming_ne (FramedMarkovEquiv.framingMultiset_eq h)

end FramedMarkovBraid

end PaperLib
