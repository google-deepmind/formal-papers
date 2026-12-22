module

public import PaperLib.KnotTheory.TwoBridge.EvenContinuedFraction
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Schubert Normal Form, Mirror Symmetry, Genus, and Crossing Number of Two-Bridge Knots

Formalizes Schubert's classification of oriented two-bridge knots as the quotient `TwoBridgeKnot`
of odd-denominator rationals `OddDenRat` by the equivalence relation `SchubertEquiv`, its
bijection with even-length nonzero integer lists modulo reversal-negation, mirror image and
amphicheirality (`TwoBridgeKnotUpToMirror`), canonical Seifert genus and crossing number derived
from even continued fractions and `posCFSum`, finiteness of fixed crossing-number slices, and
concrete knot witnesses (unknot, trefoil, figure-eight). All proofs use only standard Lean axioms.

## Main declarations

- `EvenCFList.neg`, `EvenCFList.reverse`, `EvenCFList.negReverse`
- `OddDenRat`, `SchubertEquiv`, `schubertEquiv_def`, `schubertEquiv_iff`, `schubertSetoid`
- `TwoBridgeKnot`, `TwoBridgeKnot.mk`, `TwoBridgeKnot.ofRat`, `TwoBridgeKnot.mk_eq_iff`,
  `existsUnique_canonicalEvenRep`, `TwoBridgeKnot.ofEvenCF`, `TwoBridgeKnot.ofEvenCF_surjective`,
  `TwoBridgeKnot.ofEvenCF_eq_iff`
- `TwoBridgeKnot.mirror`, `TwoBridgeKnot.mirror_mk`, `TwoBridgeKnot.mirror_mirror`,
  `TwoBridgeKnot.mirror_ofEvenCF`, `TwoBridgeKnot.mirror_ofEvenCF_reverse`,
  `TwoBridgeKnot.IsAmphicheiral`, `TwoBridgeKnot.isAmphicheiral_def`,
  `TwoBridgeKnot.isAmphicheiral_iff`, `TwoBridgeKnot.isAmphicheiral_ofEvenCF_iff`
- `TwoBridgeKnot.MirrorEquiv`, `TwoBridgeKnot.mirrorEquiv_def`, `TwoBridgeKnot.mirrorEquiv_iff`,
  `TwoBridgeKnot.mirrorSetoid`, `TwoBridgeKnotUpToMirror`, `TwoBridgeKnotUpToMirror.mk`,
  `TwoBridgeKnotUpToMirror.mk_surjective`, `TwoBridgeKnotUpToMirror.mk_eq_iff`,
  `TwoBridgeKnotUpToMirror.ofEvenCF`, `TwoBridgeKnotUpToMirror.ofEvenCF_surjective`,
  `TwoBridgeKnotUpToMirror.ofEvenCF_eq_iff`
- `TwoBridgeKnot.genus`, `TwoBridgeKnot.genus_ofEvenCF`, `TwoBridgeKnot.genus_mirror`,
  `TwoBridgeKnot.crossingNumber`, `TwoBridgeKnot.crossingNumber_ofEvenCF`,
  `TwoBridgeKnot.crossingNumber_mirror`, `TwoBridgeKnot.unknot`,
  `TwoBridgeKnot.crossingNumber_eq_zero_iff`,
  `TwoBridgeKnot.three_le_crossingNumber_of_ne_unknot`,
  `TwoBridgeKnot.two_mul_genus_add_one_le_crossingNumber`,
  `TwoBridgeKnot.not_isAmphicheiral_of_odd_crossingNumber`
- `TwoBridgeKnotUpToMirror.genus`, `TwoBridgeKnotUpToMirror.crossingNumber`,
  `TwoBridgeKnotUpToMirror.genus_mk`, `TwoBridgeKnotUpToMirror.crossingNumber_mk`,
  `TwoBridgeKnotUpToMirror.genus_ofEvenCF`, `TwoBridgeKnotUpToMirror.crossingNumber_ofEvenCF`
- `TwoBridgeKnot.finite_crossingNumber`, `TwoBridgeKnotUpToMirror.finite_crossingNumber`
- `TwoBridgeKnot.trefoil`, `TwoBridgeKnot.figureEight`, `TwoBridgeKnot.genus_unknot`,
  `TwoBridgeKnot.crossingNumber_unknot`, `TwoBridgeKnot.isAmphicheiral_unknot`,
  `TwoBridgeKnot.genus_trefoil`, `TwoBridgeKnot.crossingNumber_trefoil`,
  `TwoBridgeKnot.not_isAmphicheiral_trefoil`, `TwoBridgeKnot.genus_figureEight`,
  `TwoBridgeKnot.crossingNumber_figureEight`, `TwoBridgeKnot.isAmphicheiral_figureEight`

## References

* Masaaki Suzuki, Anh T. Tran, *Genera and crossing numbers of $2$-bridge knots*,
  arXiv:2204.09238 (2022) (source licensed under CC BY 4.0).
-/

namespace KnotTheory.TwoBridge

open KnotTheory

public section

section EvenCFListOps

/-- Entrywise negation of an even continued-fraction list. -/
def EvenCFList.neg (L : EvenCFList) : EvenCFList :=
  ⟨L.val.map (- ·), by simpa using L.property.1, fun a ha ↦ by
    rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
    exact neg_ne_zero.mpr (L.property.2 b hb)⟩

/-- Underlying list of `EvenCFList.neg`. -/
@[simp, grind =] lemma EvenCFList.neg_val (L : EvenCFList) :
    L.neg.val = L.val.map (- ·) := by rfl

/-- Negating an even continued-fraction list twice is the identity. -/
@[simp, grind =] lemma EvenCFList.neg_neg (L : EvenCFList) :
    L.neg.neg = L := by
  apply Subtype.ext
  simp [List.map_map]

/-- Reversal of an even continued-fraction list. -/
def EvenCFList.reverse (L : EvenCFList) : EvenCFList :=
  ⟨L.val.reverse, by simpa using L.property.1, fun a ha ↦ L.property.2 a (List.mem_reverse.mp ha)⟩

/-- Underlying list of `EvenCFList.reverse`. -/
@[simp, grind =] lemma EvenCFList.reverse_val (L : EvenCFList) :
    L.reverse.val = L.val.reverse := by rfl

/-- Reversing an even continued-fraction list twice is the identity. -/
@[simp, grind =] lemma EvenCFList.reverse_reverse (L : EvenCFList) :
    L.reverse.reverse = L := by
  apply Subtype.ext
  simp

/-- Reversal-negation involution on even continued-fraction lists. -/
def EvenCFList.negReverse (L : EvenCFList) : EvenCFList :=
  L.neg.reverse

/-- Underlying list of `EvenCFList.negReverse`. -/
@[simp, grind =] lemma EvenCFList.negReverse_val (L : EvenCFList) :
    L.negReverse.val = (L.val.map (- ·)).reverse := by rfl

/-- Reversal-negation is an involution on `EvenCFList`. -/
@[simp, grind =] lemma EvenCFList.negReverse_negReverse (L : EvenCFList) :
    L.negReverse.negReverse = L := by
  apply Subtype.ext
  simp [List.map_reverse, List.map_map]

end EvenCFListOps

section SchubertClassification

/-- Rational numbers whose reduced denominator is odd, parametrizing oriented two-bridge knots. -/
@[expose] def OddDenRat : Type := { r : ℚ // Odd r.den }

/-- Schubert equivalence relation on odd-denominator rational numbers: two rationals define the
same oriented two-bridge knot iff they share the same reduced denominator $p$ and their reduced
numerators are congruent or multiplicative inverses modulo $p$. -/
def SchubertEquiv (r₁ r₂ : OddDenRat) : Prop :=
  r₁.val.den = r₂.val.den ∧
    ((r₁.val.num : ZMod r₁.val.den) = r₂.val.num ∨ (r₁.val.num : ZMod r₁.val.den) * r₂.val.num = 1)

/-- Definitional expansion of `SchubertEquiv`. -/
lemma schubertEquiv_def :
    SchubertEquiv = fun r₁ r₂ ↦
      r₁.val.den = r₂.val.den ∧
        ((r₁.val.num : ZMod r₁.val.den) = r₂.val.num ∨
          (r₁.val.num : ZMod r₁.val.den) * r₂.val.num = 1) := by
  rfl

/-- Membership characterization of `SchubertEquiv`. -/
@[simp, grind =] lemma schubertEquiv_iff (r₁ r₂ : OddDenRat) :
    SchubertEquiv r₁ r₂ ↔
      r₁.val.den = r₂.val.den ∧
        ((r₁.val.num : ZMod r₁.val.den) = r₂.val.num ∨
          (r₁.val.num : ZMod r₁.val.den) * r₂.val.num = 1) := by
  rfl

private lemma schubertEquiv_refl (r : OddDenRat) : SchubertEquiv r r :=
  ⟨rfl, Or.inl rfl⟩

private lemma schubertEquiv_symm {r₁ r₂ : OddDenRat} (h : SchubertEquiv r₁ r₂) :
    SchubertEquiv r₂ r₁ := by
  rcases h with ⟨hden, hnum⟩
  refine ⟨hden.symm, ?_⟩
  generalize hr₁ : r₁.val.den = d₁ at hden hnum ⊢
  generalize hr₂ : r₂.val.den = d₂ at hden ⊢
  subst hden
  rcases hnum with heq | hmul
  · exact Or.inl heq.symm
  · exact Or.inr (by rw [mul_comm]; exact hmul)

private lemma schubertEquiv_trans {r₁ r₂ r₃ : OddDenRat}
    (h₁₂ : SchubertEquiv r₁ r₂) (h₂₃ : SchubertEquiv r₂ r₃) :
    SchubertEquiv r₁ r₃ := by
  rcases h₁₂ with ⟨hd₁₂, hn₁₂⟩
  rcases h₂₃ with ⟨hd₂₃, hn₂₃⟩
  refine ⟨hd₁₂.trans hd₂₃, ?_⟩
  generalize hr₁ : r₁.val.den = d₁ at hd₁₂ hn₁₂ ⊢
  generalize hr₂ : r₂.val.den = d₂ at hd₁₂ hd₂₃ hn₂₃ ⊢
  generalize hr₃ : r₃.val.den = d₃ at hd₂₃ ⊢
  subst hd₁₂
  subst hd₂₃
  rcases hn₁₂ with h₁ | h₁ <;> rcases hn₂₃ with h₂ | h₂
  · exact Or.inl (h₁.trans h₂)
  · exact Or.inr (by rw [h₁]; exact h₂)
  · exact Or.inr (by rw [← h₂]; exact h₁)
  · exact Or.inl (by calc
      (r₁.val.num : ZMod d₁) = (r₁.val.num : ZMod d₁) * ((r₂.val.num : ZMod d₁) * r₃.val.num) := by
        rw [h₂, mul_one]
      _ = ((r₁.val.num : ZMod d₁) * r₂.val.num) * r₃.val.num := by rw [mul_assoc]
      _ = r₃.val.num := by rw [h₁, one_mul])

/-- Setoid of odd-denominator rationals modulo `SchubertEquiv`. -/
def schubertSetoid : Setoid OddDenRat where
  r := SchubertEquiv
  iseqv := ⟨schubertEquiv_refl, schubertEquiv_symm, schubertEquiv_trans⟩

/-- Oriented two-bridge knots, classified via Schubert's normal form as odd-denominator rationals
modulo `SchubertEquiv`. -/
@[expose] def TwoBridgeKnot : Type := Quotient schubertSetoid

/-- Decidable equality on `TwoBridgeKnot` inherited from decidability of `SchubertEquiv`. -/
instance TwoBridgeKnot.instDecidableEq : DecidableEq TwoBridgeKnot :=
  @Quotient.decidableEq OddDenRat schubertSetoid fun r₁ r₂ ↦
    inferInstanceAs
      (Decidable
        (r₁.val.den = r₂.val.den ∧
          ((r₁.val.num : ZMod r₁.val.den) = r₂.val.num ∨
            (r₁.val.num : ZMod r₁.val.den) * r₂.val.num = 1)))

/-- Quotient projection from an odd-denominator rational to its oriented two-bridge knot. -/
def TwoBridgeKnot.mk (r : OddDenRat) : TwoBridgeKnot :=
  Quotient.mk schubertSetoid r

/-- Construct an oriented two-bridge knot from a rational number with odd denominator. -/
def TwoBridgeKnot.ofRat (r : ℚ) (hr : Odd r.den) : TwoBridgeKnot :=
  TwoBridgeKnot.mk ⟨r, hr⟩

/-- Definitional relation between `TwoBridgeKnot.ofRat` and `TwoBridgeKnot.mk`. -/
@[simp, grind =] lemma TwoBridgeKnot.ofRat_eq_mk (r : ℚ) (hr : Odd r.den) :
    TwoBridgeKnot.ofRat r hr = TwoBridgeKnot.mk ⟨r, hr⟩ := by rfl

/-- Equality of two-bridge knots coincides with Schubert equivalence of their slopes. -/
theorem TwoBridgeKnot.mk_eq_iff {r₁ r₂ : OddDenRat} :
    TwoBridgeKnot.mk r₁ = TwoBridgeKnot.mk r₂ ↔ SchubertEquiv r₁ r₂ :=
  Quotient.eq (r := schubertSetoid)

private lemma int_gcd_rat_num_den (r : ℚ) : Int.gcd r.num (r.den : ℤ) = 1 := by
  rw [Int.gcd, Int.natAbs_natCast]
  exact r.reduced.gcd_eq_one

private lemma rat_num_den_of_coprime_pos {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : Int.gcd p q = 1) :
    ((p : ℚ) / (q : ℚ)).num = p ∧ ((p : ℚ) / (q : ℚ)).den = q := by
  have hqZ : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  set r : ℚ := (p : ℚ) / (q : ℚ)
  have hr : r.num * (q : ℤ) = p * (r.den : ℤ) := by
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
    have hd_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt r.den_pos)
    have hmul : (r.num : ℚ) / (r.den : ℚ) = (p : ℚ) / (q : ℚ) := r.num_div_den
    rw [div_eq_div_iff hd_ne hq_ne] at hmul
    exact_mod_cast hmul
  have hd_dvd : (r.den : ℤ) ∣ (q : ℤ) := by
    have hcop_r : IsCoprime r.num (r.den : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (int_gcd_rat_num_den r)
    exact hcop_r.symm.dvd_of_dvd_mul_left ⟨p, by linarith⟩
  have hq_dvd : (q : ℤ) ∣ (r.den : ℤ) := by
    have hcop_p : IsCoprime p (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hcop
    exact hcop_p.symm.dvd_of_dvd_mul_left ⟨r.num, by linarith⟩
  have hdenZ : (r.den : ℤ) = (q : ℤ) :=
    Int.dvd_antisymm (Nat.cast_nonneg _) (Nat.cast_nonneg _) hd_dvd hq_dvd
  have hden : r.den = q := by exact_mod_cast hdenZ
  have hnum : r.num = p := by
    rw [hdenZ] at hr
    exact mul_right_cancel₀ hqZ hr
  exact ⟨hnum, hden⟩

private lemma abs_num_lt_den_of_abs_lt_one {r : ℚ} (habs : |r| < 1) :
    |r.num| < (r.den : ℤ) := by
  have hd_pos : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.den_pos
  have h1 : |(r.num : ℚ)| / (r.den : ℚ) < 1 := by
    rw [← abs_of_pos hd_pos, ← abs_div, r.num_div_den]
    exact habs
  rw [div_lt_one hd_pos] at h1
  exact_mod_cast h1

private lemma canonicalEvenRep_unique {p : ℕ} (hp : Odd p)
    {r₁ r₂ : { q : ℚ // |q| < 1 ∧ Odd q.den ∧ Even q.num }}
    (hd₁ : r₁.val.den = p) (hd₂ : r₂.val.den = p)
    (hmod : (r₁.val.num : ZMod p) = (r₂.val.num : ZMod p)) :
    r₁ = r₂ := by
  have hsub0 : ((r₁.val.num - r₂.val.num : ℤ) : ZMod p) = 0 := by
    push_cast
    exact sub_eq_zero.mpr hmod
  have hdvd : (p : ℤ) ∣ (r₁.val.num - r₂.val.num) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub0
  rcases hdvd with ⟨k, hk⟩
  have h1 : |r₁.val.num| < (p : ℤ) := hd₁ ▸ abs_num_lt_den_of_abs_lt_one r₁.property.1
  have h2 : |r₂.val.num| < (p : ℤ) := hd₂ ▸ abs_num_lt_den_of_abs_lt_one r₂.property.1
  have hev : Even (r₁.val.num - r₂.val.num) := r₁.property.2.2.sub r₂.property.2.2
  have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr (hd₁ ▸ r₁.val.den_pos)
  have hk_lt : k < 2 := by
    by_contra hge
    have hk2 : 2 ≤ k := by omega
    have hmul : 2 * (p : ℤ) ≤ (p : ℤ) * k := by nlinarith
    rw [abs_lt] at h1 h2
    linarith
  have hk_gt : -2 < k := by
    by_contra hle
    have hk2 : k ≤ -2 := by omega
    have hmul : (p : ℤ) * k ≤ -2 * (p : ℤ) := by nlinarith
    rw [abs_lt] at h1 h2
    linarith
  have hk0 : k = 0 := by
    have hp_oddZ : Odd (p : ℤ) := by
      rcases hp with ⟨m, hm⟩
      exact ⟨(m : ℤ), by exact_mod_cast hm⟩
    have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [mul_neg_one] at hk
      have hodd : Odd (r₁.val.num - r₂.val.num) := hk ▸ hp_oddZ.neg
      exact absurd hev (Int.not_even_iff_odd.mpr hodd)
    · rfl
    · rw [mul_one] at hk
      have hodd : Odd (r₁.val.num - r₂.val.num) := hk ▸ hp_oddZ
      exact absurd hev (Int.not_even_iff_odd.mpr hodd)
  have hnum_eq : r₁.val.num = r₂.val.num := by rw [hk0, mul_zero] at hk; omega
  apply Subtype.ext
  rw [← r₁.val.num_div_den, ← r₂.val.num_div_den, hnum_eq, hd₁, hd₂]

/-- Every odd-denominator rational number admits a unique canonical representative in $(-1, 1)$
with the same odd denominator, even numerator, and congruent numerator modulo the denominator. -/
theorem existsUnique_canonicalEvenRep (r : OddDenRat) :
    ∃! r₀ : { q : ℚ // |q| < 1 ∧ Odd q.den ∧ Even q.num },
      r₀.val.den = r.val.den ∧ (r₀.val.num : ZMod r.val.den) = r.val.num := by
  set p : ℕ := r.val.den
  have hp_odd : Odd p := r.property
  have hp_pos : 0 < p := r.val.den_pos
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp_pos
  set m : ℤ := r.val.num % (p : ℤ)
  have hm_nonneg : 0 ≤ m := Int.emod_nonneg r.val.num (ne_of_gt hpZ_pos)
  have hm_lt : m < (p : ℤ) := Int.emod_lt_of_pos r.val.num hpZ_pos
  set q₀ : ℤ := if Even m then m else m - (p : ℤ)
  have hq₀_abs : |q₀| < (p : ℤ) := by
    dsimp [q₀]
    split_ifs with hev
    · rw [abs_of_nonneg hm_nonneg]
      exact hm_lt
    · have hm_pos : 0 < m := by
        rcases eq_or_lt_of_le hm_nonneg with h0 | hpos
        · exact absurd (h0 ▸ (⟨0, rfl⟩ : Even (0 : ℤ))) hev
        · exact hpos
      rw [abs_of_neg (by omega)]
      omega
  have hq₀_even : Even q₀ := by
    dsimp [q₀]
    split_ifs with hev
    · exact hev
    · have hm_odd : Odd m := Int.not_even_iff_odd.mp hev
      have hp_oddZ : Odd (p : ℤ) := by
        rcases hp_odd with ⟨k, hk⟩
        exact ⟨(k : ℤ), by exact_mod_cast hk⟩
      exact hm_odd.sub_odd hp_oddZ
  have hq₀_dvd : (p : ℤ) ∣ (q₀ - r.val.num) := by
    have hm_dvd : (p : ℤ) ∣ (m - r.val.num) := by
      refine ⟨-(r.val.num / (p : ℤ)), ?_⟩
      have hdiv := Int.emod_add_mul_ediv r.val.num (p : ℤ)
      linarith
    dsimp [q₀]
    split_ifs
    · exact hm_dvd
    · rcases hm_dvd with ⟨k, hk⟩
      exact ⟨k - 1, by linarith⟩
  have hq₀_mod : (q₀ : ZMod p) = (r.val.num : ZMod p) := by
    have h0 : ((q₀ - r.val.num : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq₀_dvd
    push_cast at h0
    exact sub_eq_zero.mp h0
  have hcop : Int.gcd q₀ (p : ℤ) = 1 := by
    rcases hq₀_dvd with ⟨k, hk⟩
    have hq₀_eq : q₀ = r.val.num + k * (p : ℤ) := by linarith
    rw [hq₀_eq, Int.gcd_add_mul_right_left]
    exact int_gcd_rat_num_den r.val
  set r₀q : ℚ := (q₀ : ℚ) / (p : ℚ)
  have hnd : r₀q.num = q₀ ∧ r₀q.den = p := rat_num_den_of_coprime_pos hp_pos hcop
  have hr₀_abs : |r₀q| < 1 := by
    rw [show r₀q = (q₀ : ℚ) / (p : ℚ) from rfl, abs_div,
      abs_of_pos (a := (p : ℚ)) (Nat.cast_pos.mpr hp_pos),
      div_lt_one (Nat.cast_pos.mpr hp_pos)]
    exact_mod_cast hq₀_abs
  refine ⟨⟨r₀q, hr₀_abs, hnd.2.symm ▸ hp_odd, hnd.1.symm ▸ hq₀_even⟩,
    ⟨hnd.2, hnd.1.symm ▸ hq₀_mod⟩, ?_⟩
  intro y ⟨hyd, hym⟩
  exact canonicalEvenRep_unique hp_odd hyd hnd.2 (hym.trans (hnd.1.symm ▸ hq₀_mod).symm)

private noncomputable def canonicalEvenRep (r : OddDenRat) :
    { q : ℚ // |q| < 1 ∧ Odd q.den ∧ Even q.num } :=
  (existsUnique_canonicalEvenRep r).choose

private lemma canonicalEvenRep_den (r : OddDenRat) :
    (canonicalEvenRep r).val.den = r.val.den :=
  (existsUnique_canonicalEvenRep r).choose_spec.1.1

private lemma canonicalEvenRep_num_mod (r : OddDenRat) :
    ((canonicalEvenRep r).val.num : ZMod r.val.den) = (r.val.num : ZMod r.val.den) :=
  (existsUnique_canonicalEvenRep r).choose_spec.1.2

private lemma canonicalEvenRep_eq_of_mem {r : OddDenRat}
    {r₀ : { q : ℚ // |q| < 1 ∧ Odd q.den ∧ Even q.num }}
    (hd : r₀.val.den = r.val.den) (hm : (r₀.val.num : ZMod r.val.den) = r.val.num) :
    canonicalEvenRep r = r₀ :=
  ((existsUnique_canonicalEvenRep r).choose_spec.2 r₀ ⟨hd, hm⟩).symm

private lemma canonicalEvenRep_schubertEquiv (r : OddDenRat) :
    SchubertEquiv (⟨(canonicalEvenRep r).val, (canonicalEvenRep r).property.2.1⟩ : OddDenRat)
      r := by
  have hden : (canonicalEvenRep r).val.den = r.val.den := canonicalEvenRep_den r
  have hnum : ((canonicalEvenRep r).val.num : ZMod r.val.den) = (r.val.num : ZMod r.val.den) :=
    canonicalEvenRep_num_mod r
  refine ⟨hden, Or.inl ?_⟩
  change ((canonicalEvenRep r).val.num : ZMod (canonicalEvenRep r).val.den) = (r.val.num : ZMod _)
  generalize hd1 : (canonicalEvenRep r).val.den = d₁ at hden ⊢
  generalize hd2 : r.val.den = d₂ at hden hnum ⊢
  subst hden
  exact hnum

/-- Construct an oriented two-bridge knot from an even-length nonzero integer list via its even
continued fraction. -/
def TwoBridgeKnot.ofEvenCF (L : EvenCFList) : TwoBridgeKnot :=
  TwoBridgeKnot.mk ⟨evenCFVal L.val, (evenCFVal_parity_of_even L.property.1 L.property.2).1⟩

/-- Every oriented two-bridge knot is represented by an even continued fraction. -/
theorem TwoBridgeKnot.ofEvenCF_surjective : Function.Surjective TwoBridgeKnot.ofEvenCF := by
  intro K
  obtain ⟨r, rfl⟩ := Quotient.exists_rep K
  set r₀ := canonicalEvenRep r
  set L : EvenCFList := evenCFEquiv.symm r₀
  refine ⟨L, ?_⟩
  have hval : evenCFVal L.val = r₀.val := evenCFVal_evenCFEquiv_symm r₀
  have heq :
      (⟨evenCFVal L.val, (evenCFVal_parity_of_even L.property.1 L.property.2).1⟩ : OddDenRat) =
      (⟨r₀.val, r₀.property.2.1⟩ : OddDenRat) := Subtype.ext hval
  change TwoBridgeKnot.mk ⟨evenCFVal L.val, _⟩ = TwoBridgeKnot.mk r
  rw [heq]
  exact TwoBridgeKnot.mk_eq_iff.mpr (canonicalEvenRep_schubertEquiv r)

/-- Two even-length nonzero integer lists define the same oriented two-bridge knot iff they are
equal or related by reversal-negation. -/
theorem TwoBridgeKnot.ofEvenCF_eq_iff (L₁ L₂ : EvenCFList) :
    TwoBridgeKnot.ofEvenCF L₁ = TwoBridgeKnot.ofEvenCF L₂ ↔
      L₁.val = L₂.val ∨ L₁.val = (L₂.val.map (- ·)).reverse := by
  let r₁ : OddDenRat := ⟨evenCFVal L₁.val, (evenCFVal_parity_of_even L₁.property.1 L₁.property.2).1⟩
  let r₂ : OddDenRat := ⟨evenCFVal L₂.val, (evenCFVal_parity_of_even L₂.property.1 L₂.property.2).1⟩
  change TwoBridgeKnot.mk r₁ = TwoBridgeKnot.mk r₂ ↔ _
  rw [TwoBridgeKnot.mk_eq_iff, schubertEquiv_iff]
  change (evenCFVal L₁.val).den = (evenCFVal L₂.val).den ∧
      (((evenCFVal L₁.val).num : ZMod (evenCFVal L₁.val).den) = (evenCFVal L₂.val).num ∨
       ((evenCFVal L₁.val).num : ZMod (evenCFVal L₁.val).den) * (evenCFVal L₂.val).num = 1) ↔ _
  constructor
  · rintro ⟨hden, hnum⟩
    rcases hnum with heq | hmul
    · have hrep := canonicalEvenRep_unique (evenCFVal_parity_of_even L₁.property.1 L₁.property.2).1
        (r₁ := evenCFEquiv L₁) (r₂ := evenCFEquiv L₂)
        (by rw [evenCFEquiv_apply]) (by rw [evenCFEquiv_apply, hden])
        (by simpa [evenCFEquiv_apply] using heq)
      have hval : evenCFVal L₁.val = evenCFVal L₂.val := by
        simpa [evenCFEquiv_apply] using congrArg Subtype.val hrep
      exact Or.inl (evenCFVal_injective L₁.property.2 L₂.property.2 hval)
    · have hden' : (evenCFVal L₂.negReverse.val).den = (evenCFVal L₂.val).den :=
        evenCFVal_neg_reverse_den L₂.property.1 L₂.property.2
      have hmul' : ((evenCFVal L₂.val).num : ZMod (evenCFVal L₂.val).den) *
          ((evenCFVal L₂.negReverse.val).num : ZMod (evenCFVal L₂.val).den) = 1 :=
        evenCFVal_neg_reverse_mul_mod L₂.property.1 L₂.property.2
      have heq_mod : ((evenCFVal L₁.val).num : ZMod (evenCFVal L₁.val).den) =
          ((evenCFVal L₂.negReverse.val).num : ZMod (evenCFVal L₁.val).den) := by
        generalize hd1 : (evenCFVal L₁.val).den = d₁ at hden hmul ⊢
        generalize hd2 : (evenCFVal L₂.val).den = d₂ at hden hmul' ⊢
        subst hden
        calc
          ((evenCFVal L₁.val).num : ZMod d₁)
              = ((evenCFVal L₁.val).num : ZMod d₁) *
                  (((evenCFVal L₂.val).num : ZMod d₁) * (evenCFVal L₂.negReverse.val).num) := by
                rw [hmul', mul_one]
          _ = (((evenCFVal L₁.val).num : ZMod d₁) * (evenCFVal L₂.val).num) *
                (evenCFVal L₂.negReverse.val).num := by rw [mul_assoc]
          _ = (evenCFVal L₂.negReverse.val).num := by rw [hmul, one_mul]
      have hrep := canonicalEvenRep_unique (evenCFVal_parity_of_even L₁.property.1 L₁.property.2).1
        (r₁ := evenCFEquiv L₁) (r₂ := evenCFEquiv L₂.negReverse)
        (by rw [evenCFEquiv_apply]) (by rw [evenCFEquiv_apply, hden', hden])
        (by simpa [evenCFEquiv_apply] using heq_mod)
      have hval : evenCFVal L₁.val = evenCFVal L₂.negReverse.val := by
        simpa [evenCFEquiv_apply] using congrArg Subtype.val hrep
      exact Or.inr (evenCFVal_injective L₁.property.2 L₂.negReverse.property.2 hval)
  · rintro (h | h)
    · have hL : L₁ = L₂ := Subtype.ext h
      subst hL
      exact ⟨rfl, Or.inl rfl⟩
    · have hden' : (evenCFVal L₁.val).den = (evenCFVal L₂.val).den := by
        rw [h]
        exact evenCFVal_neg_reverse_den L₂.property.1 L₂.property.2
      have hmul' : ((evenCFVal L₂.val).num : ZMod (evenCFVal L₂.val).den) *
          ((evenCFVal L₁.val).num : ZMod (evenCFVal L₂.val).den) = 1 := by
        rw [h]
        exact evenCFVal_neg_reverse_mul_mod L₂.property.1 L₂.property.2
      refine ⟨hden', Or.inr ?_⟩
      generalize hd1 : (evenCFVal L₁.val).den = d₁ at hden' ⊢
      generalize hd2 : (evenCFVal L₂.val).den = d₂ at hden' hmul' ⊢
      subst hden'
      rw [mul_comm]
      exact hmul'

end SchubertClassification

section MirrorSymmetry

private lemma schubertEquiv_neg {r₁ r₂ : OddDenRat} (h : SchubertEquiv r₁ r₂) :
    SchubertEquiv ⟨-r₁.val, by simpa using r₁.property⟩ ⟨-r₂.val, by simpa using r₂.property⟩ := by
  rcases h with ⟨hden, hnum⟩
  refine ⟨by simpa using hden, ?_⟩
  simp only [Rat.neg_den, Rat.neg_num, Int.cast_neg]
  rcases hnum with heq | hmul
  · exact Or.inl (congrArg (- ·) heq)
  · exact Or.inr (by rw [neg_mul_neg]; exact hmul)

/-- Mirror image of an oriented two-bridge knot, induced by negating the rational slope. -/
def TwoBridgeKnot.mirror : TwoBridgeKnot → TwoBridgeKnot :=
  Quotient.lift (fun r : OddDenRat ↦ TwoBridgeKnot.mk ⟨-r.val, by simpa using r.property⟩)
    (fun _ _ h ↦ TwoBridgeKnot.mk_eq_iff.mpr (schubertEquiv_neg h))

/-- Action of `TwoBridgeKnot.mirror` on slope representatives. -/
@[simp, grind =] lemma TwoBridgeKnot.mirror_mk (r : OddDenRat) :
    (TwoBridgeKnot.mk r).mirror = TwoBridgeKnot.mk ⟨-r.val, by simpa using r.property⟩ := by rfl

/-- Mirror reflection is an involution on oriented two-bridge knots. -/
@[simp, grind =] theorem TwoBridgeKnot.mirror_mirror (K : TwoBridgeKnot) :
    K.mirror.mirror = K := by
  induction K using Quotient.inductionOn with
  | h r =>
    change TwoBridgeKnot.mk ⟨-(-r.val), _⟩ = TwoBridgeKnot.mk r
    congr 1
    exact Subtype.ext (neg_neg r.val)

/-- Mirroring an oriented two-bridge knot negates its even continued-fraction list. -/
theorem TwoBridgeKnot.mirror_ofEvenCF (L : EvenCFList) :
    (TwoBridgeKnot.ofEvenCF L).mirror = TwoBridgeKnot.ofEvenCF L.neg := by
  let r : OddDenRat := ⟨evenCFVal L.val, (evenCFVal_parity_of_even L.property.1 L.property.2).1⟩
  let r' : OddDenRat :=
    ⟨evenCFVal L.neg.val, (evenCFVal_parity_of_even L.neg.property.1 L.neg.property.2).1⟩
  change (TwoBridgeKnot.mk r).mirror = TwoBridgeKnot.mk r'
  rw [TwoBridgeKnot.mirror_mk]
  congr 1
  exact Subtype.ext (evenCFVal_map_neg L.val).symm

/-- Mirroring an oriented two-bridge knot also reverses its even continued-fraction list. -/
theorem TwoBridgeKnot.mirror_ofEvenCF_reverse (L : EvenCFList) :
    (TwoBridgeKnot.ofEvenCF L).mirror = TwoBridgeKnot.ofEvenCF L.reverse := by
  rw [TwoBridgeKnot.mirror_ofEvenCF, TwoBridgeKnot.ofEvenCF_eq_iff]
  right
  simp [List.map_reverse]

/-- An oriented two-bridge knot is amphicheiral if it is isotopic to its mirror image. -/
def TwoBridgeKnot.IsAmphicheiral (K : TwoBridgeKnot) : Prop :=
  K.mirror = K

/-- Amphicheirality of a two-bridge knot is decidable. -/
instance TwoBridgeKnot.instDecidablePredIsAmphicheiral :
    DecidablePred TwoBridgeKnot.IsAmphicheiral := fun K ↦
  inferInstanceAs (Decidable (K.mirror = K))

/-- Definitional expansion of `TwoBridgeKnot.IsAmphicheiral`. -/
lemma TwoBridgeKnot.isAmphicheiral_def :
    TwoBridgeKnot.IsAmphicheiral = fun K ↦ K.mirror = K := by rfl

/-- Characterization of amphicheirality via `TwoBridgeKnot.mirror`. -/
@[simp, grind =] lemma TwoBridgeKnot.isAmphicheiral_iff (K : TwoBridgeKnot) :
    K.IsAmphicheiral ↔ K.mirror = K := by rfl

/-- An oriented two-bridge knot given by an even continued fraction is amphicheiral iff its list
of partial-quotient halves is palindromic. -/
theorem TwoBridgeKnot.isAmphicheiral_ofEvenCF_iff (L : EvenCFList) :
    (TwoBridgeKnot.ofEvenCF L).IsAmphicheiral ↔ L.val = L.val.reverse := by
  rw [TwoBridgeKnot.isAmphicheiral_iff, TwoBridgeKnot.mirror_ofEvenCF_reverse,
    TwoBridgeKnot.ofEvenCF_eq_iff]
  constructor
  · rintro (h | h)
    · exact h.symm
    · have hmap : L.val = L.val.map (- ·) := List.reverse_injective h
      cases hL : L.val with
      | nil => simp
      | cons a t =>
        rw [hL, List.map_cons, List.cons.injEq] at hmap
        have ha : a = 0 := by omega
        exact absurd ha (L.property.2 a (hL ▸ List.mem_cons_self))
  · intro h
    exact Or.inl h.symm

/-- Equivalence relation identifying each oriented two-bridge knot with its mirror image. -/
def TwoBridgeKnot.MirrorEquiv (K₁ K₂ : TwoBridgeKnot) : Prop :=
  K₁ = K₂ ∨ K₁ = K₂.mirror

/-- Definitional expansion of `TwoBridgeKnot.MirrorEquiv`. -/
lemma TwoBridgeKnot.mirrorEquiv_def :
    TwoBridgeKnot.MirrorEquiv = fun K₁ K₂ ↦ K₁ = K₂ ∨ K₁ = K₂.mirror := by rfl

/-- Characterization of `TwoBridgeKnot.MirrorEquiv`. -/
@[simp, grind =] lemma TwoBridgeKnot.mirrorEquiv_iff (K₁ K₂ : TwoBridgeKnot) :
    TwoBridgeKnot.MirrorEquiv K₁ K₂ ↔ K₁ = K₂ ∨ K₁ = K₂.mirror := by rfl

/-- Setoid of oriented two-bridge knots modulo mirror reflection. -/
def TwoBridgeKnot.mirrorSetoid : Setoid TwoBridgeKnot where
  r := TwoBridgeKnot.MirrorEquiv
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ by
       rcases h with rfl | rfl
       · exact Or.inl rfl
       · exact Or.inr (by simp),
     fun h₁ h₂ ↦ by
       rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
       · exact Or.inl rfl
       · exact Or.inr rfl
       · exact Or.inr rfl
       · exact Or.inl (by simp)⟩

/-- Unoriented (mirror-identified) two-bridge knots. -/
@[expose] def TwoBridgeKnotUpToMirror : Type := Quotient TwoBridgeKnot.mirrorSetoid

/-- Decidable equality on `TwoBridgeKnotUpToMirror`. -/
instance TwoBridgeKnotUpToMirror.instDecidableEq : DecidableEq TwoBridgeKnotUpToMirror :=
  @Quotient.decidableEq TwoBridgeKnot TwoBridgeKnot.mirrorSetoid fun K₁ K₂ ↦
    inferInstanceAs (Decidable (K₁ = K₂ ∨ K₁ = K₂.mirror))

/-- Quotient projection from oriented two-bridge knots to two-bridge knots up to mirror image. -/
def TwoBridgeKnotUpToMirror.mk : TwoBridgeKnot → TwoBridgeKnotUpToMirror :=
  Quotient.mk TwoBridgeKnot.mirrorSetoid

/-- `TwoBridgeKnotUpToMirror.mk` is surjective. -/
theorem TwoBridgeKnotUpToMirror.mk_surjective :
    Function.Surjective TwoBridgeKnotUpToMirror.mk :=
  Quotient.mk_surjective

/-- Equality in `TwoBridgeKnotUpToMirror` holds iff the knots are equal or mirror images. -/
theorem TwoBridgeKnotUpToMirror.mk_eq_iff {K₁ K₂ : TwoBridgeKnot} :
    TwoBridgeKnotUpToMirror.mk K₁ = TwoBridgeKnotUpToMirror.mk K₂ ↔
      K₁ = K₂ ∨ K₁ = K₂.mirror :=
  Quotient.eq (r := TwoBridgeKnot.mirrorSetoid)

/-- Construct a two-bridge knot up to mirror image from an even continued-fraction list. -/
def TwoBridgeKnotUpToMirror.ofEvenCF (L : EvenCFList) : TwoBridgeKnotUpToMirror :=
  TwoBridgeKnotUpToMirror.mk (TwoBridgeKnot.ofEvenCF L)

/-- Every two-bridge knot up to mirror image is represented by an even continued fraction. -/
theorem TwoBridgeKnotUpToMirror.ofEvenCF_surjective :
    Function.Surjective TwoBridgeKnotUpToMirror.ofEvenCF :=
  TwoBridgeKnotUpToMirror.mk_surjective.comp TwoBridgeKnot.ofEvenCF_surjective

/-- Two even-length nonzero integer lists define the same two-bridge knot up to mirror image iff
they lie in the same orbit of the Klein four-group generated by entrywise negation and reversal. -/
theorem TwoBridgeKnotUpToMirror.ofEvenCF_eq_iff (L₁ L₂ : EvenCFList) :
    TwoBridgeKnotUpToMirror.ofEvenCF L₁ = TwoBridgeKnotUpToMirror.ofEvenCF L₂ ↔
      L₁.val = L₂.val ∨ L₁.val = (L₂.val.map (- ·)).reverse ∨
        L₁.val = L₂.val.map (- ·) ∨ L₁.val = L₂.val.reverse := by
  rw [TwoBridgeKnotUpToMirror.ofEvenCF, TwoBridgeKnotUpToMirror.ofEvenCF,
    TwoBridgeKnotUpToMirror.mk_eq_iff, TwoBridgeKnot.mirror_ofEvenCF,
    TwoBridgeKnot.ofEvenCF_eq_iff, TwoBridgeKnot.ofEvenCF_eq_iff]
  simp only [EvenCFList.neg_val, List.map_map, Function.comp_def, neg_neg, List.map_id', or_assoc]

end MirrorSymmetry

section GenusAndCrossingNumber

private lemma sum_two_mul_natAbs_map_neg (L : List ℤ) :
    ((L.map (- ·)).map (fun a ↦ 2 * a.natAbs)).sum =
      (L.map (fun a ↦ 2 * a.natAbs)).sum := by
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun x _ ↦ by simp

private lemma sum_two_mul_natAbs_reverse (L : List ℤ) :
    (L.reverse.map (fun a ↦ 2 * a.natAbs)).sum =
      (L.map (fun a ↦ 2 * a.natAbs)).sum := by
  rw [List.map_reverse, List.sum_reverse]

private lemma ofEvenCF_canonicalEvenRep (r : OddDenRat) :
    TwoBridgeKnot.ofEvenCF (evenCFEquiv.symm (canonicalEvenRep r)) = TwoBridgeKnot.mk r := by
  set r₀ := canonicalEvenRep r
  set L : EvenCFList := evenCFEquiv.symm r₀
  have hval : evenCFVal L.val = r₀.val := evenCFVal_evenCFEquiv_symm r₀
  have heq :
      (⟨evenCFVal L.val, (evenCFVal_parity_of_even L.property.1 L.property.2).1⟩ : OddDenRat) =
      (⟨r₀.val, r₀.property.2.1⟩ : OddDenRat) := Subtype.ext hval
  change TwoBridgeKnot.mk ⟨evenCFVal L.val, _⟩ = TwoBridgeKnot.mk r
  rw [heq]
  exact TwoBridgeKnot.mk_eq_iff.mpr (canonicalEvenRep_schubertEquiv r)

private lemma canonicalEvenRep_ofEvenCF (L : EvenCFList) :
    canonicalEvenRep ⟨evenCFVal L.val, (evenCFVal_parity_of_even L.property.1 L.property.2).1⟩ =
      evenCFEquiv L := by
  apply canonicalEvenRep_eq_of_mem
  · rw [evenCFEquiv_apply]
  · rw [evenCFEquiv_apply]

/-- Canonical Seifert genus of an oriented two-bridge knot, equal to half the length of its
even continued-fraction expansion. -/
noncomputable def TwoBridgeKnot.genus : TwoBridgeKnot → ℕ :=
  Quotient.lift
    (fun r : OddDenRat ↦ (evenCFEquiv.symm (canonicalEvenRep r)).val.length / 2)
    (fun r₁ r₂ h ↦ by
      set L₁ := evenCFEquiv.symm (canonicalEvenRep r₁)
      set L₂ := evenCFEquiv.symm (canonicalEvenRep r₂)
      have hK : TwoBridgeKnot.ofEvenCF L₁ = TwoBridgeKnot.ofEvenCF L₂ := by
        rw [ofEvenCF_canonicalEvenRep, ofEvenCF_canonicalEvenRep, TwoBridgeKnot.mk_eq_iff]
        exact h
      rcases (TwoBridgeKnot.ofEvenCF_eq_iff L₁ L₂).mp hK with heq | heq <;> simp [heq])

/-- The genus of the oriented two-bridge knot associated to an even continued-fraction list $L$
equals $|L| / 2$. -/
theorem TwoBridgeKnot.genus_ofEvenCF (L : EvenCFList) :
    (TwoBridgeKnot.ofEvenCF L).genus = L.val.length / 2 := by
  change (evenCFEquiv.symm
    (canonicalEvenRep
      ⟨evenCFVal L.val, (evenCFVal_parity_of_even L.property.1 L.property.2).1⟩)).val.length / 2 =
    L.val.length / 2
  rw [canonicalEvenRep_ofEvenCF, Equiv.symm_apply_apply]

/-- Mirror reflection preserves the genus of an oriented two-bridge knot. -/
@[simp, grind =] theorem TwoBridgeKnot.genus_mirror (K : TwoBridgeKnot) :
    K.mirror.genus = K.genus := by
  obtain ⟨L, rfl⟩ := TwoBridgeKnot.ofEvenCF_surjective K
  rw [TwoBridgeKnot.mirror_ofEvenCF, TwoBridgeKnot.genus_ofEvenCF, TwoBridgeKnot.genus_ofEvenCF]
  simp

/-- Canonical crossing number of an oriented two-bridge knot, defined as the positive
continued-fraction partial-quotient sum of its canonical even-numerator representative in
$(-1, 1)$. -/
noncomputable def TwoBridgeKnot.crossingNumber : TwoBridgeKnot → ℕ :=
  Quotient.lift
    (fun r : OddDenRat ↦
      posCFSum (canonicalEvenRep r).val.num.natAbs (canonicalEvenRep r).val.den)
    (fun r₁ r₂ h ↦ by
      set L₁ := evenCFEquiv.symm (canonicalEvenRep r₁)
      set L₂ := evenCFEquiv.symm (canonicalEvenRep r₂)
      have hval₁ : (canonicalEvenRep r₁).val = evenCFVal L₁.val :=
        (evenCFVal_evenCFEquiv_symm (canonicalEvenRep r₁)).symm
      have hval₂ : (canonicalEvenRep r₂).val = evenCFVal L₂.val :=
        (evenCFVal_evenCFEquiv_symm (canonicalEvenRep r₂)).symm
      rw [hval₁, hval₂, posCFSum_evenCFVal L₁.property.2, posCFSum_evenCFVal L₂.property.2]
      have hK : TwoBridgeKnot.ofEvenCF L₁ = TwoBridgeKnot.ofEvenCF L₂ := by
        rw [ofEvenCF_canonicalEvenRep, ofEvenCF_canonicalEvenRep, TwoBridgeKnot.mk_eq_iff]
        exact h
      rcases (TwoBridgeKnot.ofEvenCF_eq_iff L₁ L₂).mp hK with heq | heq
      · rw [heq]
      · rw [heq, sum_two_mul_natAbs_reverse, sum_two_mul_natAbs_map_neg,
          signChanges_reverse, signChanges_map_neg])

/-- Crossing number of a two-bridge knot in terms of its even continued-fraction list. -/
theorem TwoBridgeKnot.crossingNumber_ofEvenCF (L : EvenCFList) :
    (TwoBridgeKnot.ofEvenCF L).crossingNumber =
      (L.val.map (fun a ↦ 2 * a.natAbs)).sum - signChanges L.val := by
  change posCFSum
    (canonicalEvenRep
      ⟨evenCFVal L.val, (evenCFVal_parity_of_even L.property.1 L.property.2).1⟩).val.num.natAbs
    (canonicalEvenRep
      ⟨evenCFVal L.val, (evenCFVal_parity_of_even L.property.1 L.property.2).1⟩).val.den = _
  rw [canonicalEvenRep_ofEvenCF, evenCFEquiv_apply]
  exact posCFSum_evenCFVal L.property.2

/-- Mirror reflection preserves the crossing number of an oriented two-bridge knot. -/
@[simp, grind =] theorem TwoBridgeKnot.crossingNumber_mirror (K : TwoBridgeKnot) :
    K.mirror.crossingNumber = K.crossingNumber := by
  obtain ⟨L, rfl⟩ := TwoBridgeKnot.ofEvenCF_surjective K
  rw [TwoBridgeKnot.mirror_ofEvenCF, TwoBridgeKnot.crossingNumber_ofEvenCF,
    TwoBridgeKnot.crossingNumber_ofEvenCF, EvenCFList.neg_val,
    sum_two_mul_natAbs_map_neg, signChanges_map_neg]

/-- The unknot, represented by rational slope $0$. -/
def TwoBridgeKnot.unknot : TwoBridgeKnot :=
  TwoBridgeKnot.ofRat 0 (by simp)

private def nilEvenCF : EvenCFList :=
  ⟨[], ⟨0, rfl⟩, fun _ h ↦ by simp at h⟩

private lemma unknot_eq_ofEvenCF :
    TwoBridgeKnot.unknot = TwoBridgeKnot.ofEvenCF nilEvenCF := by
  change TwoBridgeKnot.mk ⟨0, _⟩ = TwoBridgeKnot.mk ⟨evenCFVal [], _⟩
  congr 1
  exact Subtype.ext evenCFVal_nil.symm

private lemma two_mul_length_le_sum {L : List ℤ} (hL : ∀ a ∈ L, a ≠ 0) :
    2 * L.length ≤ (L.map (fun a ↦ 2 * a.natAbs)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha : 1 ≤ a.natAbs := Int.natAbs_pos.mpr (hL a List.mem_cons_self)
    have ht := ih (fun x hx ↦ hL x (List.mem_cons_of_mem a hx))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Every nontrivial two-bridge knot satisfies $2 g(K) + 1 \le c(K)$. -/
theorem TwoBridgeKnot.two_mul_genus_add_one_le_crossingNumber {K : TwoBridgeKnot}
    (hK : K ≠ TwoBridgeKnot.unknot) :
    2 * K.genus + 1 ≤ K.crossingNumber := by
  obtain ⟨L, rfl⟩ := TwoBridgeKnot.ofEvenCF_surjective K
  have hne : L.val ≠ [] := by
    intro hnil
    apply hK
    rw [unknot_eq_ofEvenCF, TwoBridgeKnot.ofEvenCF_eq_iff]
    exact Or.inl hnil
  have hlen_pos : 1 ≤ L.val.length := List.length_pos_of_ne_nil hne
  have hsum := two_mul_length_le_sum L.property.2
  have hsc := signChanges_le_length_sub_one L.val
  rcases L.property.1 with ⟨g, hg⟩
  rw [TwoBridgeKnot.genus_ofEvenCF, TwoBridgeKnot.crossingNumber_ofEvenCF]
  omega

/-- Every nontrivial two-bridge knot has crossing number at least $3$. -/
theorem TwoBridgeKnot.three_le_crossingNumber_of_ne_unknot {K : TwoBridgeKnot}
    (hK : K ≠ TwoBridgeKnot.unknot) :
    3 ≤ K.crossingNumber := by
  obtain ⟨L, rfl⟩ := TwoBridgeKnot.ofEvenCF_surjective K
  have hne : L.val ≠ [] := by
    intro hnil
    apply hK
    rw [unknot_eq_ofEvenCF, TwoBridgeKnot.ofEvenCF_eq_iff]
    exact Or.inl hnil
  have hlen_pos : 1 ≤ L.val.length := List.length_pos_of_ne_nil hne
  rcases L.property.1 with ⟨g, hg⟩
  have hg1 : 1 ≤ g := by omega
  have hbound := TwoBridgeKnot.two_mul_genus_add_one_le_crossingNumber hK
  rw [TwoBridgeKnot.genus_ofEvenCF] at hbound
  omega

/-- A two-bridge knot has crossing number $0$ iff it is the unknot. -/
theorem TwoBridgeKnot.crossingNumber_eq_zero_iff {K : TwoBridgeKnot} :
    K.crossingNumber = 0 ↔ K = TwoBridgeKnot.unknot := by
  constructor
  · intro h0
    by_contra hne
    have h3 := TwoBridgeKnot.three_le_crossingNumber_of_ne_unknot hne
    omega
  · rintro rfl
    rw [unknot_eq_ofEvenCF, TwoBridgeKnot.crossingNumber_ofEvenCF]
    simp [nilEvenCF]

private lemma signChanges_append_pair (L : List ℤ) (a b : ℤ) :
    signChanges (L ++ [a, b]) =
      signChanges (L ++ [a]) + (if (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) then 1 else 0) := by
  match L with
  | [] => simp
  | [c] => simp
  | c :: d :: t =>
    simp only [List.cons_append, signChanges_cons_cons]
    rw [show d :: (t ++ [a, b]) = (d :: t) ++ [a, b] from rfl,
      signChanges_append_pair (d :: t) a b,
      show (d :: t) ++ [a] = d :: (t ++ [a]) from rfl, add_assoc]

private lemma signChanges_append_reverse (M : List ℤ) :
    signChanges (M ++ M.reverse) = 2 * signChanges M := by
  match M with
  | [] => simp
  | [a] =>
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      signChanges_cons_cons, signChanges_singleton, mul_zero]
    have h : ¬ ((0 < a ∧ a < 0) ∨ (a < 0 ∧ 0 < a)) := by omega
    simp [h]
  | a :: b :: t =>
    have ih := signChanges_append_reverse (b :: t)
    have hsplit : (a :: b :: t) ++ (a :: b :: t).reverse =
        a :: (((b :: t) ++ t.reverse) ++ [b, a]) := by
      simp [List.reverse_cons, List.append_assoc]
    have hmid : ((b :: t) ++ t.reverse) ++ [b] = (b :: t) ++ (b :: t).reverse := by
      simp [List.reverse_cons, List.append_assoc]
    have hhead : a :: (((b :: t) ++ t.reverse) ++ [b, a]) =
        (a :: ((b :: t) ++ t.reverse)) ++ [b, a] := rfl
    rw [hsplit, hhead, signChanges_append_pair]
    have hfront : (a :: ((b :: t) ++ t.reverse)) ++ [b] =
        a :: ((b :: t) ++ (b :: t).reverse) := by
      rw [← hmid]
      rfl
    rw [hfront]
    have hcons : a :: ((b :: t) ++ (b :: t).reverse) =
        a :: b :: (t ++ (b :: t).reverse) := rfl
    rw [hcons, signChanges_cons_cons]
    change (if (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) then 1 else 0) +
        signChanges ((b :: t) ++ (b :: t).reverse) +
        (if (0 < b ∧ a < 0) ∨ (b < 0 ∧ 0 < a) then 1 else 0) =
      2 * signChanges (a :: b :: t)
    rw [ih, signChanges_cons_cons]
    have hiff : ((0 < b ∧ a < 0) ∨ (b < 0 ∧ 0 < a)) ↔
        ((0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)) := by omega
    rw [if_congr hiff rfl rfl]
    omega

private lemma even_list_eq_append_reverse {L : List ℤ} (heven : Even L.length)
    (hpal : L = L.reverse) :
    ∃ M : List ℤ, L = M ++ M.reverse := by
  rcases heven with ⟨k, hk⟩
  set M := L.take k
  set N := L.drop k
  have hMN : M ++ N = L := List.take_append_drop k L
  have hM_len : M.length = k := by simp [M, hk]
  have hN_len : N.length = k := by simp [N, hk]
  have heq : M ++ N = N.reverse ++ M.reverse := by
    calc
      M ++ N = L := hMN
      _ = L.reverse := hpal
      _ = (M ++ N).reverse := by rw [hMN]
      _ = N.reverse ++ M.reverse := List.reverse_append
  have hlen_eq : M.length = N.reverse.length := by simp [hM_len, hN_len]
  have ⟨_, hN_eq⟩ := List.append_inj heq hlen_eq
  exact ⟨M, by rw [← hMN, hN_eq]⟩

private lemma even_sum_two_mul_natAbs (L : List ℤ) :
    Even (L.map (fun a ↦ 2 * a.natAbs)).sum := by
  induction L with
  | nil => exact ⟨0, rfl⟩
  | cons a t ih =>
    rcases ih with ⟨m, hm⟩
    refine ⟨a.natAbs + m, ?_⟩
    simp only [List.map_cons, List.sum_cons, hm]
    omega

/-- No two-bridge knot with odd crossing number is amphicheiral. -/
theorem TwoBridgeKnot.not_isAmphicheiral_of_odd_crossingNumber {K : TwoBridgeKnot}
    (hodd : Odd K.crossingNumber) : ¬ K.IsAmphicheiral := by
  obtain ⟨L, rfl⟩ := TwoBridgeKnot.ofEvenCF_surjective K
  intro hamp
  have hpal : L.val = L.val.reverse := (TwoBridgeKnot.isAmphicheiral_ofEvenCF_iff L).mp hamp
  obtain ⟨M, hM⟩ := even_list_eq_append_reverse L.property.1 hpal
  have hsc_even : Even (signChanges L.val) := by
    rw [hM, signChanges_append_reverse]
    exact ⟨signChanges M, by omega⟩
  have hsum_even : Even (L.val.map (fun a ↦ 2 * a.natAbs)).sum := even_sum_two_mul_natAbs L.val
  have hle : signChanges L.val ≤ (L.val.map (fun a ↦ 2 * a.natAbs)).sum :=
    signChanges_le_sum_two_mul_natAbs L.property.2
  rw [TwoBridgeKnot.crossingNumber_ofEvenCF] at hodd
  rcases hsum_even with ⟨x, hx⟩
  rcases hsc_even with ⟨y, hy⟩
  rcases hodd with ⟨z, hz⟩
  omega

/-- Canonical Seifert genus of a two-bridge knot up to mirror image. -/
noncomputable def TwoBridgeKnotUpToMirror.genus : TwoBridgeKnotUpToMirror → ℕ :=
  Quotient.lift TwoBridgeKnot.genus (fun _ _ h ↦ by
    rcases h with rfl | rfl
    · rfl
    · exact TwoBridgeKnot.genus_mirror _)

/-- Canonical crossing number of a two-bridge knot up to mirror image. -/
noncomputable def TwoBridgeKnotUpToMirror.crossingNumber : TwoBridgeKnotUpToMirror → ℕ :=
  Quotient.lift TwoBridgeKnot.crossingNumber (fun _ _ h ↦ by
    rcases h with rfl | rfl
    · rfl
    · exact TwoBridgeKnot.crossingNumber_mirror _)

/-- Projection compatibility of genus on `TwoBridgeKnotUpToMirror`. -/
@[simp, grind =] theorem TwoBridgeKnotUpToMirror.genus_mk (K : TwoBridgeKnot) :
    (TwoBridgeKnotUpToMirror.mk K).genus = K.genus := by rfl

/-- Projection compatibility of crossing number on `TwoBridgeKnotUpToMirror`. -/
@[simp, grind =] theorem TwoBridgeKnotUpToMirror.crossingNumber_mk (K : TwoBridgeKnot) :
    (TwoBridgeKnotUpToMirror.mk K).crossingNumber = K.crossingNumber := by rfl

/-- Genus of a mirror-identified two-bridge knot in terms of an even continued-fraction list. -/
theorem TwoBridgeKnotUpToMirror.genus_ofEvenCF (L : EvenCFList) :
    (TwoBridgeKnotUpToMirror.ofEvenCF L).genus = L.val.length / 2 :=
  TwoBridgeKnot.genus_ofEvenCF L

/-- Crossing number of a mirror-identified two-bridge knot in terms of an even continued-fraction
list. -/
theorem TwoBridgeKnotUpToMirror.crossingNumber_ofEvenCF (L : EvenCFList) :
    (TwoBridgeKnotUpToMirror.ofEvenCF L).crossingNumber =
      (L.val.map (fun a ↦ 2 * a.natAbs)).sum - signChanges L.val :=
  TwoBridgeKnot.crossingNumber_ofEvenCF L

end GenusAndCrossingNumber

section Finiteness

private lemma two_mul_natAbs_add_length_le_sum {L : List ℤ} (hL : ∀ x ∈ L, x ≠ 0)
    {a : ℤ} (ha : a ∈ L) :
    2 * a.natAbs + 2 * (L.length - 1) ≤ (L.map (fun x ↦ 2 * x.natAbs)).sum := by
  induction L with
  | nil => simp at ha
  | cons b t ih =>
    have hb : 1 ≤ b.natAbs := Int.natAbs_pos.mpr (hL b List.mem_cons_self)
    have ht : ∀ x ∈ t, x ≠ 0 := fun x hx ↦ hL x (List.mem_cons_of_mem b hx)
    rcases List.mem_cons.mp ha with rfl | hat
    · have htsum := two_mul_length_le_sum ht
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
    · have hrec := ih ht hat
      have ht_pos : 1 ≤ t.length := List.length_pos_of_mem hat
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

private lemma finite_lists_length_le {α : Type*} {S : Set α} (hS : S.Finite) :
    ∀ n : ℕ, { L : List α | L.length ≤ n ∧ ∀ a ∈ L, a ∈ S }.Finite
  | 0 => by
    refine (Set.finite_singleton ([] : List α)).subset ?_
    intro L ⟨hlen, _⟩
    cases L with
    | nil => exact Set.mem_singleton []
    | cons _ _ => simp at hlen
  | n + 1 => by
    have ih := finite_lists_length_le hS n
    have hunion :
        ({([] : List α)} ∪
          (fun p : α × List α ↦ p.1 :: p.2) ''
            (S ×ˢ { L : List α | L.length ≤ n ∧ ∀ a ∈ L, a ∈ S })).Finite :=
      (Set.finite_singleton []).union ((hS.prod ih).image _)
    refine hunion.subset ?_
    intro L ⟨hlen, hmem⟩
    cases L with
    | nil => exact Or.inl (Set.mem_singleton [])
    | cons a t =>
      refine Or.inr ⟨(a, t), ⟨?_, ?_, ?_⟩, rfl⟩
      · exact hmem a List.mem_cons_self
      · simp at hlen; omega
      · exact fun x hx ↦ hmem x (List.mem_cons_of_mem a hx)

/-- There are only finitely many oriented two-bridge knots of any given crossing number. -/
theorem TwoBridgeKnot.finite_crossingNumber (c : ℕ) :
    { K : TwoBridgeKnot | K.crossingNumber = c }.Finite := by
  classical
  set S : Set ℤ := Set.Icc (-(c : ℤ)) (c : ℤ)
  have hS : S.Finite := Set.finite_Icc (-(c : ℤ)) (c : ℤ)
  set B : Set (List ℤ) := { L : List ℤ | L.length ≤ c ∧ ∀ a ∈ L, a ∈ S }
  have hB : B.Finite := finite_lists_length_le hS c
  let f : List ℤ → TwoBridgeKnot := fun L ↦
    if h : Even L.length ∧ ∀ a ∈ L, a ≠ 0 then TwoBridgeKnot.ofEvenCF ⟨L, h⟩
    else TwoBridgeKnot.unknot
  refine (hB.image f).subset ?_
  intro K hK
  obtain ⟨L, rfl⟩ := TwoBridgeKnot.ofEvenCF_surjective K
  have hc : (L.val.map (fun a ↦ 2 * a.natAbs)).sum - signChanges L.val = c := by
    rw [← TwoBridgeKnot.crossingNumber_ofEvenCF]
    exact hK
  have hsc : signChanges L.val ≤ L.val.length - 1 := signChanges_le_length_sub_one L.val
  have hsum : 2 * L.val.length ≤ (L.val.map (fun a ↦ 2 * a.natAbs)).sum :=
    two_mul_length_le_sum L.property.2
  have hlen : L.val.length ≤ c := by omega
  have hmem : ∀ a ∈ L.val, a ∈ S := by
    intro a ha
    have hbound := two_mul_natAbs_add_length_le_sum L.property.2 ha
    have ha_le : a.natAbs ≤ c := by omega
    simp only [S, Set.mem_Icc]
    omega
  refine ⟨L.val, ⟨hlen, hmem⟩, ?_⟩
  dsimp only [f]
  split_ifs with h
  · rfl
  · exact absurd L.property h

/-- There are only finitely many two-bridge knots up to mirror image of any given crossing
number. -/
theorem TwoBridgeKnotUpToMirror.finite_crossingNumber (c : ℕ) :
    { K : TwoBridgeKnotUpToMirror | K.crossingNumber = c }.Finite := by
  refine ((TwoBridgeKnot.finite_crossingNumber c).image TwoBridgeKnotUpToMirror.mk).subset ?_
  intro K hK
  obtain ⟨K₀, rfl⟩ := TwoBridgeKnotUpToMirror.mk_surjective K
  exact ⟨K₀, hK, rfl⟩

end Finiteness

section ConcreteWitnesses

/-- The trefoil knot, represented by rational slope $2 / 3$. -/
def TwoBridgeKnot.trefoil : TwoBridgeKnot :=
  TwoBridgeKnot.ofRat (2 / 3) ⟨1, by norm_num⟩

/-- The figure-eight knot, represented by rational slope $2 / 5$. -/
def TwoBridgeKnot.figureEight : TwoBridgeKnot :=
  TwoBridgeKnot.ofRat (2 / 5) ⟨2, by norm_num⟩

private def trefoilEvenCF : EvenCFList :=
  ⟨[1, -1], ⟨1, rfl⟩, by decide⟩

private def figureEightEvenCF : EvenCFList :=
  ⟨[1, 1], ⟨1, rfl⟩, by decide⟩

private lemma trefoil_eq_ofEvenCF :
    TwoBridgeKnot.trefoil = TwoBridgeKnot.ofEvenCF trefoilEvenCF := by
  change TwoBridgeKnot.mk ⟨2 / 3, _⟩ = TwoBridgeKnot.mk ⟨evenCFVal [1, -1], _⟩
  congr 1
  exact Subtype.ext evenCFVal_one_neg_one.symm

private lemma figureEight_eq_ofEvenCF :
    TwoBridgeKnot.figureEight = TwoBridgeKnot.ofEvenCF figureEightEvenCF := by
  change TwoBridgeKnot.mk ⟨2 / 5, _⟩ = TwoBridgeKnot.mk ⟨evenCFVal [1, 1], _⟩
  congr 1
  exact Subtype.ext evenCFVal_one_one.symm

/-- The unknot has genus $0$. -/
theorem TwoBridgeKnot.genus_unknot : TwoBridgeKnot.unknot.genus = 0 := by
  rw [unknot_eq_ofEvenCF, TwoBridgeKnot.genus_ofEvenCF]
  rfl

/-- The unknot has crossing number $0$. -/
theorem TwoBridgeKnot.crossingNumber_unknot : TwoBridgeKnot.unknot.crossingNumber = 0 := by
  rw [unknot_eq_ofEvenCF, TwoBridgeKnot.crossingNumber_ofEvenCF]
  simp [nilEvenCF]

/-- The unknot is amphicheiral. -/
theorem TwoBridgeKnot.isAmphicheiral_unknot : TwoBridgeKnot.unknot.IsAmphicheiral := by
  rw [unknot_eq_ofEvenCF, TwoBridgeKnot.isAmphicheiral_ofEvenCF_iff]
  rfl

/-- The trefoil knot has genus $1$. -/
theorem TwoBridgeKnot.genus_trefoil : TwoBridgeKnot.trefoil.genus = 1 := by
  rw [trefoil_eq_ofEvenCF, TwoBridgeKnot.genus_ofEvenCF]
  rfl

/-- The trefoil knot has crossing number $3$. -/
theorem TwoBridgeKnot.crossingNumber_trefoil : TwoBridgeKnot.trefoil.crossingNumber = 3 := by
  rw [trefoil_eq_ofEvenCF, TwoBridgeKnot.crossingNumber_ofEvenCF]
  change (([1, -1] : List ℤ).map (fun a ↦ 2 * a.natAbs)).sum - signChanges [1, -1] = 3
  rw [signChanges_one_neg_one]
  norm_num

/-- The trefoil knot is chiral (not amphicheiral). -/
theorem TwoBridgeKnot.not_isAmphicheiral_trefoil : ¬ TwoBridgeKnot.trefoil.IsAmphicheiral := by
  rw [trefoil_eq_ofEvenCF, TwoBridgeKnot.isAmphicheiral_ofEvenCF_iff]
  decide

/-- The figure-eight knot has genus $1$. -/
theorem TwoBridgeKnot.genus_figureEight : TwoBridgeKnot.figureEight.genus = 1 := by
  rw [figureEight_eq_ofEvenCF, TwoBridgeKnot.genus_ofEvenCF]
  rfl

/-- The figure-eight knot has crossing number $4$. -/
theorem TwoBridgeKnot.crossingNumber_figureEight :
    TwoBridgeKnot.figureEight.crossingNumber = 4 := by
  rw [figureEight_eq_ofEvenCF, TwoBridgeKnot.crossingNumber_ofEvenCF]
  change (([1, 1] : List ℤ).map (fun a ↦ 2 * a.natAbs)).sum - signChanges [1, 1] = 4
  rw [signChanges_one_one]
  norm_num

/-- The figure-eight knot is amphicheiral. -/
theorem TwoBridgeKnot.isAmphicheiral_figureEight : TwoBridgeKnot.figureEight.IsAmphicheiral := by
  rw [figureEight_eq_ofEvenCF, TwoBridgeKnot.isAmphicheiral_ofEvenCF_iff]
  decide

end ConcreteWitnesses

end
end KnotTheory.TwoBridge
