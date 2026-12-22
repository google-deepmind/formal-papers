module

public import PaperLib.Logic.Constructive.Omniscience.Principles
public import Mathlib.Data.Rat.Defs

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Constructive Bishop Real Numbers and Choice-Free Omniscience Equivalences

This module constructs Bishop's real numbers `PaperLib.ConstructiveLogic.BishopReal` as the
quotient of Bishop-regular rational Cauchy sequences `PaperLib.ConstructiveLogic.BishopCauchySeq`
(`IsBishopRegular`) modulo Bishop equivalence `bishopEquiv`, using exact integer
cross-multiplication (`q.num : ℤ`, `q.den : ℕ`) without `Rat.add`, `Rat.sub`, `Rat.mul`,
`Rat.div`, Mathlib's `ℝ`, or `Classical.choice`.

We define the strict order `<` (`BishopReal.instLT`), tight apartness `bishopApart`, binary
encodings `binaryBishopReal` and `altBinaryBishopReal`, and establish full choice-free
constructive equivalences (`↔`) on `BishopReal` for `LPO`, `MarkovPrinciple`, and `LLPO`.

Every definition and theorem in this module is proved constructively without `Classical.choice`
(relying only on `propext` and `Quot.sound` at most) and tagged `@[constructive_zf]`.

## Main definitions

* `PaperLib.ConstructiveLogic.ratDiffNum`, `PaperLib.ConstructiveLogic.IsBishopRegular`,
  `PaperLib.ConstructiveLogic.bishopEquiv`, `PaperLib.ConstructiveLogic.BishopCauchySeq`,
  `PaperLib.ConstructiveLogic.bishopSetoid`, `PaperLib.ConstructiveLogic.BishopReal`:
  Bishop-regular rational sequences and the Bishop real line.
* `PaperLib.ConstructiveLogic.bishopSeqLt`, `PaperLib.ConstructiveLogic.BishopReal.lt`,
  `PaperLib.ConstructiveLogic.bishopApart`: strict order and tight apartness on `BishopReal`.
* `PaperLib.ConstructiveLogic.binaryBishopReal`, `PaperLib.ConstructiveLogic.altBinaryBishopReal`:
  unsigned and alternating signed binary-sequence encodings into `BishopReal`.

## Main results

* `PaperLib.ConstructiveLogic.bishopReal_lt_trans`,
  `PaperLib.ConstructiveLogic.bishopReal_lt_cotrans`,
  `PaperLib.ConstructiveLogic.bishopApart_cotrans`,
  `PaperLib.ConstructiveLogic.bishopApart_tight`: order and tight apartness axioms on `BishopReal`.
* `PaperLib.ConstructiveLogic.lpo_iff_forall_bishopReal_eq_or_apart`,
  `PaperLib.ConstructiveLogic.lpo_iff_forall_bishopReal_eq_or_apart_two`,
  `PaperLib.ConstructiveLogic.mp_iff_forall_bishopReal_apart_of_ne`,
  `PaperLib.ConstructiveLogic.mp_iff_forall_bishopReal_apart_of_ne_two`,
  `PaperLib.ConstructiveLogic.llpo_iff_forall_bishopReal_not_lt_or`,
  `PaperLib.ConstructiveLogic.llpo_iff_forall_bishopReal_not_lt_or_two`: full choice-free
  Bishop--Bridges equivalences over `BishopReal`.

## References

* E. Bishop, *Foundations of Constructive Analysis*, McGraw-Hill, 1967.
* E. Bishop and D. Bridges, *Constructive Analysis*, Springer, 1985.
  DOI: 10.1007/978-3-642-61667-9.
* D. Bridges and F. Richman, *Varieties of Constructive Mathematics*, Cambridge Univ. Press, 1987.
  DOI: 10.1017/cbo9780511565663.
* A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics: An Introduction*, Vol. I,
  North-Holland, 1988. DOI: 10.1016/s0049-237x(09)x7019-9.
* D. S. Bridges and L. S. Vîță, *Techniques of Constructive Analysis*, Springer, 2006.
  DOI: 10.1007/978-0-387-38147-3.
* H. Ishihara, *Reverse Mathematics in Bishop's Constructive Mathematics*, Philosophia Scientiæ
  CS 6 (2006), 43–59. DOI: 10.4000/philosophiascientiae.406.
* Melanija Mitrovic, Mahouton Norbert Hounkonnou, Marian Alexandru Baroni, *Theory of
  constructive semigroups with apartness -- foundations, development and practice*,
  arXiv:2008.11008 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ConstructiveLogic

/-! ### Exact cross-multiplied rational differences and Bishop regularity -/

/-- Exact integer numerator of `p - q` over the common positive denominator `p.den * q.den`. -/
@[constructive_zf] def ratDiffNum (p q : ℚ) : ℤ := p.num * (q.den : ℤ) - q.num * (p.den : ℤ)

/-- Definitional unfolding of `ratDiffNum`. -/
@[constructive_zf]
theorem ratDiffNum_def (p q : ℚ) :
    ratDiffNum p q = p.num * (q.den : ℤ) - q.num * (p.den : ℤ) := by rw [ratDiffNum]

/-- `ratDiffNum p p = 0`. -/
@[simp, constructive_zf]
theorem ratDiffNum_self (p : ℚ) : ratDiffNum p p = 0 := by rw [ratDiffNum_def]; omega

/-- Antisymmetry of `ratDiffNum`. -/
@[constructive_zf]
theorem ratDiffNum_swap (p q : ℚ) : ratDiffNum q p = -ratDiffNum p q := by
  rw [ratDiffNum_def, ratDiffNum_def]; omega

@[constructive_zf] private theorem ratDiffNum_zero_right (q : ℚ) : ratDiffNum q 0 = q.num := by
  rw [ratDiffNum_def, Rat.zero_num, Rat.zero_den]; omega

@[constructive_zf] private theorem ratDiffNum_zero_left (q : ℚ) : ratDiffNum 0 q = -q.num := by
  rw [ratDiffNum_swap, ratDiffNum_zero_right]

@[constructive_zf] private theorem den_pos_int (q : ℚ) : (0 : ℤ) < (q.den : ℤ) :=
  Int.natCast_pos.mpr q.den_pos

@[constructive_zf] private theorem mul_le_ac_nat (c : ℕ) {a b a' b' : ℕ} (h : a ≤ b)
    (ha : a * c = a') (hb : b * c = b') : a' ≤ b' := ha ▸ hb ▸ Nat.mul_le_mul_right c h

@[constructive_zf] private theorem mul_le_ac_int (c : ℤ) {a b a' b' : ℤ} (h : a ≤ b) (hc : 0 ≤ c)
    (ha : a * c = a') (hb : b * c = b') : a' ≤ b' :=
  ha ▸ hb ▸ Int.mul_le_mul_of_nonneg_right h hc

@[constructive_zf] private theorem ratDiffNum_three_term (p q r : ℚ) :
    ratDiffNum p r * (q.den : ℤ) =
      ratDiffNum p q * (r.den : ℤ) + ratDiffNum q r * (p.den : ℤ) := by
  rw [ratDiffNum_def, ratDiffNum_def, ratDiffNum_def, Int.sub_mul, Int.sub_mul, Int.sub_mul,
    show p.num * (r.den : ℤ) * (q.den : ℤ) = p.num * (q.den : ℤ) * (r.den : ℤ) by ac_rfl,
    show q.num * (p.den : ℤ) * (r.den : ℤ) = q.num * (r.den : ℤ) * (p.den : ℤ) by ac_rfl,
    show r.num * (p.den : ℤ) * (q.den : ℤ) = r.num * (q.den : ℤ) * (p.den : ℤ) by ac_rfl]; omega

@[constructive_zf] private theorem ratDiffNum_four_term (p q r s : ℚ) :
    ratDiffNum p s * (q.den : ℤ) * (r.den : ℤ) =
      ratDiffNum p q * (r.den : ℤ) * (s.den : ℤ) + ratDiffNum q r * (p.den : ℤ) * (s.den : ℤ) +
      ratDiffNum r s * (p.den : ℤ) * (q.den : ℤ) := by
  have h1 := congrArg (· * (r.den : ℤ)) (ratDiffNum_three_term p q s)
  have h2 := congrArg (· * (p.den : ℤ)) (ratDiffNum_three_term q r s)
  rw [Int.add_mul] at h1 h2
  rw [show ratDiffNum q s * (p.den : ℤ) * (r.den : ℤ) =
      ratDiffNum q s * (r.den : ℤ) * (p.den : ℤ) by ac_rfl,
    show ratDiffNum p q * (s.den : ℤ) * (r.den : ℤ) =
      ratDiffNum p q * (r.den : ℤ) * (s.den : ℤ) by ac_rfl] at h1
  rw [show ratDiffNum q r * (s.den : ℤ) * (p.den : ℤ) =
      ratDiffNum q r * (p.den : ℤ) * (s.den : ℤ) by ac_rfl,
    show ratDiffNum r s * (q.den : ℤ) * (p.den : ℤ) =
      ratDiffNum r s * (p.den : ℤ) * (q.den : ℤ) by ac_rfl] at h2; omega

@[constructive_zf] private theorem ratDiffNum_natAbs_triangle (p q r : ℚ) :
    (ratDiffNum p r).natAbs * q.den ≤
      (ratDiffNum p q).natAbs * r.den + (ratDiffNum q r).natAbs * p.den := by
  have hmul : ∀ (z : ℤ) (d : ℕ), (z * (d : ℤ)).natAbs = z.natAbs * d := fun _ _ ↦ by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [← hmul, ratDiffNum_three_term p q r]
  exact Nat.le_trans (Int.natAbs_add_le _ _) (by rw [hmul, hmul]; exact Nat.le_refl _)

@[constructive_zf]
private theorem neg_le_of_natAbs_mul_le {z : ℤ} {a b : ℕ} (h : z.natAbs * a ≤ b) :
    -(b : ℤ) ≤ z * (a : ℤ) := by
  have hcast : ((z.natAbs : ℤ) * (a : ℤ)) ≤ (b : ℤ) := by exact_mod_cast h
  have hz : -(z.natAbs : ℤ) ≤ z := by rcases Int.natAbs_eq z with _ | _ <;> omega
  have hmul := Int.mul_le_mul_of_nonneg_right hz (Int.natCast_nonneg a)
  rw [Int.neg_mul] at hmul
  exact Int.le_trans (Int.neg_le_neg hcast) hmul

/-- A rational sequence `f : ℕ → ℚ` is *Bishop-regular* if `|f m - f n| ≤ 1/(m+1) + 1/(n+1)` for
all `m, n : ℕ`, expressed constructively by exact integer cross-multiplication. -/
@[constructive_zf]
def IsBishopRegular (f : ℕ → ℚ) : Prop :=
  ∀ m n : ℕ, (ratDiffNum (f m) (f n)).natAbs * ((m + 1) * (n + 1)) ≤
    (m + n + 2) * ((f m).den * (f n).den)

/-- Definitional unfolding of `IsBishopRegular`. -/
@[constructive_zf]
theorem isBishopRegular_def (f : ℕ → ℚ) :
    IsBishopRegular f = ∀ m n : ℕ, (ratDiffNum (f m) (f n)).natAbs * ((m + 1) * (n + 1)) ≤
      (m + n + 2) * ((f m).den * (f n).den) := by rw [IsBishopRegular]

/-- Logical equivalence unfolding `IsBishopRegular`. -/
@[constructive_zf]
theorem isBishopRegular_iff {f : ℕ → ℚ} :
    IsBishopRegular f ↔ ∀ m n : ℕ, (ratDiffNum (f m) (f n)).natAbs * ((m + 1) * (n + 1)) ≤
      (m + n + 2) * ((f m).den * (f n).den) := Iff.rfl

/-- Bishop equivalence of rational sequences: `|f n - g n| ≤ 2 / (n + 1)` for all `n : ℕ`. -/
@[constructive_zf]
def bishopEquiv (f g : ℕ → ℚ) : Prop :=
  ∀ n : ℕ, (ratDiffNum (f n) (g n)).natAbs * (n + 1) ≤ 2 * ((f n).den * (g n).den)

/-- Definitional unfolding of `bishopEquiv`. -/
@[constructive_zf]
theorem bishopEquiv_def (f g : ℕ → ℚ) :
    bishopEquiv f g = ∀ n : ℕ, (ratDiffNum (f n) (g n)).natAbs * (n + 1) ≤
      2 * ((f n).den * (g n).den) := by rw [bishopEquiv]

/-- Logical equivalence unfolding `bishopEquiv`. -/
@[constructive_zf]
theorem bishopEquiv_iff {f g : ℕ → ℚ} :
    bishopEquiv f g ↔ ∀ n : ℕ, (ratDiffNum (f n) (g n)).natAbs * (n + 1) ≤
      2 * ((f n).den * (g n).den) := Iff.rfl

/-- Reflexivity of `bishopEquiv`. -/
@[constructive_zf]
theorem bishopEquiv_refl (f : ℕ → ℚ) : bishopEquiv f f := fun _ ↦ by
  simp only [ratDiffNum_self, Int.natAbs_zero, Nat.zero_mul]; exact Nat.zero_le _

/-- Symmetry of `bishopEquiv`. -/
@[constructive_zf]
theorem bishopEquiv_symm {f g : ℕ → ℚ} (h : bishopEquiv f g) : bishopEquiv g f := fun n ↦ by
  rw [ratDiffNum_swap, Int.natAbs_neg, Nat.mul_comm (g n).den (f n).den]; exact h n

/-- Transitivity of `bishopEquiv` on Bishop-regular rational sequences without
`Classical.choice`. -/
@[constructive_zf]
theorem bishopEquiv_trans {f g h : ℕ → ℚ} (hf : IsBishopRegular f) (hh : IsBishopRegular h)
    (hfg : bishopEquiv f g) (hgh : bishopEquiv g h) : bishopEquiv f h := fun m ↦
  Nat.le_of_not_lt fun hlt ↦ by
    let n := 6 * (m + 1) * (f m).den * (h m).den
    have hfn_pos : 0 < (f n).den * (g n).den * (h n).den :=
      Nat.mul_pos (Nat.mul_pos (f n).den_pos (g n).den_pos) (h n).den_pos
    have hfmn := hf m n; have hfgn := hfg n; have hghn := hgh n; have hhnm := hh n m
    have ht1 := Nat.mul_le_mul_right ((g n).den * (h n).den)
      (ratDiffNum_natAbs_triangle (f m) (f n) (h m))
    have ht2 := Nat.mul_le_mul_right ((f m).den * (h n).den)
      (ratDiffNum_natAbs_triangle (f n) (g n) (h m))
    have ht3 := Nat.mul_le_mul_right ((f m).den * (f n).den)
      (ratDiffNum_natAbs_triangle (g n) (h n) (h m))
    set df := (f m).den; set dh := (h m).den; set fn := (f n).den; set gn := (g n).den
    set hn := (h n).den; set P := df * dh * fn * gn * hn; set K := (m + 1) * (n + 1)
    rw [Nat.add_mul] at ht1 ht2 ht3
    rw [show (ratDiffNum (f n) (h m)).natAbs * df * (gn * hn) =
      (ratDiffNum (f n) (h m)).natAbs * gn * (df * hn) by ac_rfl] at ht1
    rw [show (ratDiffNum (g n) (h m)).natAbs * fn * (df * hn) =
      (ratDiffNum (g n) (h m)).natAbs * hn * (df * fn) by ac_rfl] at ht2
    have hmul := Nat.mul_le_mul_right K (show (ratDiffNum (f m) (h m)).natAbs * fn * (gn * hn) ≤
      (ratDiffNum (f m) (f n)).natAbs * dh * (gn * hn) +
      (ratDiffNum (f n) (g n)).natAbs * dh * (df * hn) +
      (ratDiffNum (g n) (h n)).natAbs * dh * (df * fn) +
      (ratDiffNum (h n) (h m)).natAbs * gn * (df * fn) by omega)
    rw [Nat.add_mul _ _ K, Nat.add_mul _ _ K, Nat.add_mul _ _ K] at hmul
    have t1 : (ratDiffNum (f m) (f n)).natAbs * dh * (gn * hn) * K ≤ (m + n + 2) * P :=
      mul_le_ac_nat (dh * gn * hn) hfmn (by ac_rfl) (by simp only [P]; ac_rfl)
    have t2 : (ratDiffNum (f n) (g n)).natAbs * dh * (df * hn) * K ≤ 2 * (m + 1) * P :=
      mul_le_ac_nat ((m + 1) * dh * df * hn) hfgn (by simp only [K]; ac_rfl)
        (by simp only [P]; ac_rfl)
    have t3 : (ratDiffNum (g n) (h n)).natAbs * dh * (df * fn) * K ≤ 2 * (m + 1) * P :=
      mul_le_ac_nat ((m + 1) * dh * df * fn) hghn (by simp only [K]; ac_rfl)
        (by simp only [P]; ac_rfl)
    have t4 : (ratDiffNum (h n) (h m)).natAbs * gn * (df * fn) * K ≤ (m + n + 2) * P :=
      mul_le_ac_nat (gn * df * fn) hhnm (by simp only [K]; ac_rfl)
        (by rw [show n + m + 2 = m + n + 2 by omega]; simp only [P]; ac_rfl)
    have hlhs : 2 * (n + 1) * P + (n + 1) * (fn * gn * hn) ≤
        (ratDiffNum (f m) (h m)).natAbs * fn * (gn * hn) * K :=
      mul_le_ac_nat ((n + 1) * (fn * gn * hn))
        (by omega : 2 * (df * dh) + 1 ≤ (ratDiffNum (f m) (h m)).natAbs * (m + 1))
        (by rw [Nat.add_mul, Nat.one_mul]; congr 1; simp only [P]; ac_rfl)
        (by simp only [K]; ac_rfl)
    have hsum : (m + n + 2) * P + 2 * (m + 1) * P + 2 * (m + 1) * P + (m + n + 2) * P =
        n * (fn * gn * hn) + 2 * (n + 1) * P := by
      rw [show n * (fn * gn * hn) = 6 * (m + 1) * P by simp only [P, n, df, dh]; ac_rfl,
        ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
    have hle : n + 1 ≤ n := Nat.le_of_mul_le_mul_right (by omega) hfn_pos
    omega

/-- A Bishop-regular Cauchy sequence of rationals (`|f m - f n| ≤ 1/(m+1) + 1/(n+1)`). -/
@[expose, constructive_zf]
def BishopCauchySeq : Type := { f : ℕ → ℚ // IsBishopRegular f }

namespace BishopCauchySeq

/-- Definitional unfolding of `BishopCauchySeq`. -/
@[constructive_zf]
theorem bishopCauchySeq_def :
    BishopCauchySeq = { f : ℕ → ℚ // IsBishopRegular f } := by rw [BishopCauchySeq]

/-- Construct a `BishopCauchySeq` from a rational sequence and its regularity proof. -/
@[constructive_zf] def mk (f : ℕ → ℚ) (hf : IsBishopRegular f) : BishopCauchySeq := ⟨f, hf⟩

/-- Underlying rational sequence of a `BishopCauchySeq`. -/
@[constructive_zf] def seq (f : BishopCauchySeq) : ℕ → ℚ := f.val

/-- Regularity proof of a `BishopCauchySeq`. -/
@[constructive_zf] theorem regular (f : BishopCauchySeq) : IsBishopRegular f.seq := f.property

/-- Simplification of `(BishopCauchySeq.mk f hf).seq`. -/
@[simp, constructive_zf]
theorem seq_mk (f : ℕ → ℚ) (hf : IsBishopRegular f) : (mk f hf).seq = f := by rw [seq, mk]

end BishopCauchySeq

/-- Setoid of Bishop-regular rational Cauchy sequences modulo Bishop equivalence. -/
@[expose, constructive_zf]
def bishopSetoid : Setoid BishopCauchySeq where
  r f g := bishopEquiv f.seq g.seq
  iseqv :=
    { refl := fun f ↦ bishopEquiv_refl f.seq
      symm := fun h ↦ bishopEquiv_symm h
      trans := fun {f _ h} hfg hgh ↦ bishopEquiv_trans f.regular h.regular hfg hgh }

/-- Equivalence relation unfolding for `bishopSetoid`. -/
@[simp, constructive_zf]
theorem bishopSetoid_r_iff {f g : BishopCauchySeq} :
    bishopSetoid.r f g ↔ bishopEquiv f.seq g.seq := Iff.rfl

/-! ### Bishop's constructive real numbers -/

/-- Bishop's constructive real numbers: the quotient of Bishop-regular rational Cauchy sequences
modulo Bishop equivalence, constructed without `Classical.choice`. -/
@[expose, constructive_zf]
def BishopReal : Type := Quotient bishopSetoid

namespace BishopReal

/-- Definitional unfolding of `BishopReal`. -/
@[constructive_zf]
theorem bishopReal_def : BishopReal = Quotient bishopSetoid := by rw [BishopReal]

/-- Quotient constructor sending a `BishopCauchySeq` to its equivalence class in `BishopReal`. -/
@[constructive_zf] def mk (f : BishopCauchySeq) : BishopReal := Quotient.mk bishopSetoid f

/-- Definitional unfolding of `BishopReal.mk`. -/
@[constructive_zf]
theorem mk_def (f : BishopCauchySeq) : mk f = Quotient.mk bishopSetoid f := by rw [mk]

/-- Equality of quotient classes in `BishopReal` is equivalent to `bishopEquiv`. -/
@[simp, constructive_zf]
theorem mk_eq_iff {f g : BishopCauchySeq} : mk f = mk g ↔ bishopEquiv f.seq g.seq := by
  rw [mk_def, mk_def]; exact ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

/-- Constant rational Cauchy sequence. -/
@[constructive_zf]
def constSeq (q : ℚ) : BishopCauchySeq :=
  BishopCauchySeq.mk (fun _ ↦ q) (isBishopRegular_iff.mpr fun _ _ ↦ by
    simp only [ratDiffNum_self, Int.natAbs_zero, Nat.zero_mul]; exact Nat.zero_le _)

/-- Underlying sequence of `constSeq q`. -/
@[simp, constructive_zf]
theorem seq_constSeq (q : ℚ) : (constSeq q).seq = fun _ ↦ q := by
  rw [constSeq, BishopCauchySeq.seq_mk]

/-- Additive identity `0` in `BishopReal`. -/
@[constructive_zf] def zero : BishopReal := mk (constSeq 0)

/-- Definitional unfolding of `BishopReal.zero`. -/
@[constructive_zf] theorem zero_def : zero = mk (constSeq 0) := by rw [zero]

/-- Multiplicative identity `1` in `BishopReal`. -/
@[constructive_zf] def one : BishopReal := mk (constSeq 1)

/-- Definitional unfolding of `BishopReal.one`. -/
@[constructive_zf] theorem one_def : one = mk (constSeq 1) := by rw [one]

/-- `Zero` instance on `BishopReal`. -/
@[constructive_zf] instance instZero : Zero BishopReal := ⟨zero⟩

/-- `One` instance on `BishopReal`. -/
@[constructive_zf] instance instOne : One BishopReal := ⟨one⟩

/-- Characterization of `0 : BishopReal` as the class of `constSeq 0`. -/
@[constructive_zf]
theorem zero_eq_mk : (0 : BishopReal) = mk (constSeq 0) := by
  change zero = mk (constSeq 0); rw [zero_def]

/-- Characterization of `1 : BishopReal` as the class of `constSeq 1`. -/
@[constructive_zf]
theorem one_eq_mk : (1 : BishopReal) = mk (constSeq 1) := by
  change one = mk (constSeq 1); rw [one_def]

end BishopReal

/-! ### Strict order and tight apartness on `BishopReal` -/

/-- Strict order on rational sequences: `∃ n, g n - f n > 2 / (n + 1)` in exact integer
cross-multiplied form. -/
@[constructive_zf]
def bishopSeqLt (f g : ℕ → ℚ) : Prop :=
  ∃ n : ℕ, (2 : ℤ) * ((f n).den : ℤ) * ((g n).den : ℤ) <
    ratDiffNum (g n) (f n) * ((n + 1 : ℕ) : ℤ)

/-- Definitional unfolding of `bishopSeqLt`. -/
@[constructive_zf]
theorem bishopSeqLt_def (f g : ℕ → ℚ) :
    bishopSeqLt f g = ∃ n : ℕ, (2 : ℤ) * ((f n).den : ℤ) * ((g n).den : ℤ) <
      ratDiffNum (g n) (f n) * ((n + 1 : ℕ) : ℤ) := by rw [bishopSeqLt]

/-- Logical equivalence unfolding `bishopSeqLt`. -/
@[constructive_zf]
theorem bishopSeqLt_iff {f g : ℕ → ℚ} :
    bishopSeqLt f g ↔ ∃ n : ℕ, (2 : ℤ) * ((f n).den : ℤ) * ((g n).den : ℤ) <
      ratDiffNum (g n) (f n) * ((n + 1 : ℕ) : ℤ) := Iff.rfl

@[constructive_zf]
private theorem bishopSeqLt_zero_left_iff (f : ℕ → ℚ) :
    bishopSeqLt (fun _ ↦ 0) f ↔
      ∃ k : ℕ, (2 : ℤ) * ((f k).den : ℤ) < (f k).num * ((k + 1 : ℕ) : ℤ) :=
  exists_congr fun _ ↦
    ⟨fun h ↦ by rw [ratDiffNum_zero_right, Rat.zero_den] at h; omega,
     fun h ↦ by rw [ratDiffNum_zero_right, Rat.zero_den]; omega⟩

@[constructive_zf]
private theorem bishopSeqLt_zero_right_iff (f : ℕ → ℚ) :
    bishopSeqLt f (fun _ ↦ 0) ↔
      ∃ k : ℕ, (2 : ℤ) * ((f k).den : ℤ) < -(f k).num * ((k + 1 : ℕ) : ℤ) :=
  exists_congr fun _ ↦
    ⟨fun h ↦ by rw [ratDiffNum_zero_left, Rat.zero_den] at h; omega,
     fun h ↦ by rw [ratDiffNum_zero_left, Rat.zero_den]; omega⟩

@[constructive_zf]
private theorem bishopSeqLt_gap {f g : ℕ → ℚ} (hf : IsBishopRegular f) (hg : IsBishopRegular g)
    (h : bishopSeqLt f g) :
    ∃ D : ℕ, 0 < D ∧ ∀ m : ℕ,
      (((m + 1 : ℕ) : ℤ) - 2 * (D : ℤ)) * ((f m).den : ℤ) * ((g m).den : ℤ) ≤
        ratDiffNum (g m) (f m) * (D : ℤ) * ((m + 1 : ℕ) : ℤ) := by
  rcases h with ⟨n, hn⟩
  let D : ℕ := (f n).den * (g n).den * (n + 1)
  refine ⟨D, Nat.mul_pos (Nat.mul_pos (f n).den_pos (g n).den_pos) (Nat.succ_pos n), fun m ↦ ?_⟩
  have hfour := ratDiffNum_four_term (g m) (g n) (f n) (f m)
  have hgm := neg_le_of_natAbs_mul_le (hg m n)
  have hfm := neg_le_of_natAbs_mul_le (hf n m)
  have hDcast : (D : ℤ) = ((f n).den : ℤ) * ((g n).den : ℤ) * ((n + 1 : ℕ) : ℤ) := by
    simp only [D, Int.natCast_mul]
  simp only [Int.natCast_mul] at hgm hfm
  set df : ℤ := ((f n).den : ℤ); set dg : ℤ := ((g n).den : ℤ)
  set dfm : ℤ := ((f m).den : ℤ); set dgm : ℤ := ((g m).den : ℤ)
  set N : ℤ := ((n + 1 : ℕ) : ℤ); set M : ℤ := ((m + 1 : ℕ) : ℤ)
  set Q : ℤ := df * dg * dfm * dgm
  have hid := congrArg (· * (N * M)) hfour
  rw [Int.add_mul, Int.add_mul, show ratDiffNum (g m) (f m) * dg * df * (N * M) =
    ratDiffNum (g m) (f m) * (D : ℤ) * M by rw [hDcast]; ac_rfl] at hid
  have hmid : 2 * M * Q + M * dfm * dgm ≤ ratDiffNum (g n) (f n) * dgm * dfm * (N * M) :=
    mul_le_ac_int (M * dfm * dgm) (by omega : 2 * df * dg + 1 ≤ ratDiffNum (g n) (f n) * N)
      (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        (Int.natCast_nonneg _))
      (by rw [Int.add_mul, Int.one_mul]; congr 1; simp only [Q]; ac_rfl) (by ac_rfl)
  have hg_lb : -(((m + n + 2 : ℕ) : ℤ) * Q) ≤ ratDiffNum (g m) (g n) * df * dfm * (N * M) :=
    mul_le_ac_int (dfm * df) hgm (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      (by rw [Int.neg_mul]; congr 1; simp only [Q]; ac_rfl) (by ac_rfl)
  have hf_lb : -(((m + n + 2 : ℕ) : ℤ) * Q) ≤ ratDiffNum (f n) (f m) * dgm * dg * (N * M) :=
    mul_le_ac_int (dg * dgm) hfm (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      (by rw [show n + m + 2 = m + n + 2 by omega, Int.neg_mul]; congr 1; simp only [Q]; ac_rfl)
      (by ac_rfl)
  have eqTarget : (M - 2 * (D : ℤ)) * dfm * dgm = M * dfm * dgm - 2 * N * Q := by
    rw [Int.sub_mul, Int.sub_mul, hDcast]; congr 1; simp only [Q]; ac_rfl
  have eqCoeff : 2 * M * Q - ((m + n + 2 : ℕ) : ℤ) * Q - ((m + n + 2 : ℕ) : ℤ) * Q =
      -(2 * N * Q) := by
    rw [show ((m + n + 2 : ℕ) : ℤ) = M + N by simp only [M, N]; omega, Int.add_mul,
      Int.mul_assoc 2, Int.mul_assoc 2]; omega
  omega

@[constructive_zf]
private theorem bishopSeqLt_of_equiv {f g f' g' : ℕ → ℚ}
    (hf : IsBishopRegular f) (hg : IsBishopRegular g)
    (hff' : bishopEquiv f f') (hgg' : bishopEquiv g g')
    (hlt : bishopSeqLt f g) : bishopSeqLt f' g' := by
  rcases bishopSeqLt_gap hf hg hlt with ⟨D, hDpos, hgap⟩
  let m := 8 * D; refine ⟨m, ?_⟩
  have hfour := ratDiffNum_four_term (g' m) (g m) (f m) (f' m)
  have hg' := neg_le_of_natAbs_mul_le (bishopEquiv_symm hgg' m)
  have hf' := neg_le_of_natAbs_mul_le (hff' m); have hgm := hgap m
  simp only [Int.natCast_mul] at hg' hf'
  have hdfm := den_pos_int (f m); have hdgm := den_pos_int (g m)
  have hdfm' := den_pos_int (f' m); have hdgm' := den_pos_int (g' m)
  have hD_pos : (0 : ℤ) < (D : ℤ) := Int.natCast_pos.mpr hDpos
  set dfm : ℤ := ((f m).den : ℤ); set dgm : ℤ := ((g m).den : ℤ)
  set dfm' : ℤ := ((f' m).den : ℤ); set dgm' : ℤ := ((g' m).den : ℤ)
  set M : ℤ := ((m + 1 : ℕ) : ℤ); set R : ℤ := dfm * dgm * dfm' * dgm'
  have hR_pos : 0 < R := Int.mul_pos (Int.mul_pos (Int.mul_pos hdfm hdgm) hdfm') hdgm'
  have hid := congrArg (· * ((D : ℤ) * M)) hfour
  rw [Int.add_mul, Int.add_mul, show ratDiffNum (g' m) (f' m) * dgm * dfm * ((D : ℤ) * M) =
    ratDiffNum (g' m) (f' m) * M * (dfm * dgm * (D : ℤ)) by ac_rfl] at hid
  have hg'_lb : -(2 * (D : ℤ) * R) ≤ ratDiffNum (g' m) (g m) * dfm * dfm' * ((D : ℤ) * M) :=
    mul_le_ac_int ((D : ℤ) * dfm' * dfm) hg' (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hD_pos)
      (Int.le_of_lt hdfm')) (Int.le_of_lt hdfm))
      (by rw [Int.neg_mul]; congr 1; simp only [R]; ac_rfl) (by ac_rfl)
  have hf'_lb : -(2 * (D : ℤ) * R) ≤ ratDiffNum (f m) (f' m) * dgm' * dgm * ((D : ℤ) * M) :=
    mul_le_ac_int ((D : ℤ) * dgm * dgm') hf' (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hD_pos)
      (Int.le_of_lt hdgm)) (Int.le_of_lt hdgm'))
      (by rw [Int.neg_mul]; congr 1; simp only [R]; ac_rfl) (by ac_rfl)
  have hmid_lb : (M - 2 * (D : ℤ)) * R ≤ ratDiffNum (g m) (f m) * dgm' * dfm' * ((D : ℤ) * M) :=
    mul_le_ac_int (dfm' * dgm') hgm (Int.mul_nonneg (Int.le_of_lt hdfm') (Int.le_of_lt hdgm'))
      (by simp only [R]; ac_rfl) (by ac_rfl)
  have hm_eq : (M - 2 * (D : ℤ)) * R - 2 * (D : ℤ) * R - 2 * (D : ℤ) * R =
      2 * dfm' * dgm' * (dfm * dgm * (D : ℤ)) + R := by
    have hm8 : M = 8 * (D : ℤ) + 1 := by
      change ((8 * D + 1 : ℕ) : ℤ) = 8 * (D : ℤ) + 1
      simp only [Int.natCast_add, Int.natCast_mul]; rfl
    rw [hm8, ← Int.sub_mul, ← Int.sub_mul,
      show 8 * (D : ℤ) + 1 - 2 * (D : ℤ) - 2 * (D : ℤ) - 2 * (D : ℤ) = 2 * (D : ℤ) + 1 by omega,
      Int.add_mul, Int.one_mul]; congr 1; simp only [R]; ac_rfl
  exact Int.lt_of_mul_lt_mul_right (by omega : 2 * dfm' * dgm' * (dfm * dgm * (D : ℤ)) <
    ratDiffNum (g' m) (f' m) * M * (dfm * dgm * (D : ℤ)))
    (Int.le_of_lt (Int.mul_pos (Int.mul_pos hdfm hdgm) hD_pos))

/-- Strict order on `BishopReal`, lifted from `bishopSeqLt`. -/
@[constructive_zf]
def BishopReal.lt (x y : BishopReal) : Prop :=
  Quotient.lift₂ (fun f g : BishopCauchySeq ↦ bishopSeqLt f.seq g.seq)
    (fun f₁ g₁ f₂ g₂ hf hg ↦ propext
      ⟨bishopSeqLt_of_equiv f₁.regular g₁.regular hf hg,
       bishopSeqLt_of_equiv f₂.regular g₂.regular (bishopEquiv_symm hf) (bishopEquiv_symm hg)⟩)
    x y

/-- `LT` instance on `BishopReal`. -/
@[constructive_zf]
instance BishopReal.instLT : LT BishopReal := ⟨BishopReal.lt⟩

/-- Unfolding `BishopReal.mk f < BishopReal.mk g` as `bishopSeqLt f.seq g.seq`. -/
@[simp, constructive_zf]
theorem BishopReal.mk_lt_mk_iff {f g : BishopCauchySeq} :
    BishopReal.mk f < BishopReal.mk g ↔ bishopSeqLt f.seq g.seq := by
  change BishopReal.lt (mk f) (mk g) ↔ bishopSeqLt f.seq g.seq
  rw [BishopReal.lt, mk_def, mk_def]; rfl

/-- Irreflexivity of `<` on `BishopReal`. -/
@[constructive_zf]
theorem bishopReal_lt_irrefl (x : BishopReal) : ¬ x < x := by
  rcases Quotient.exists_rep x with ⟨f, rfl⟩; rintro ⟨n, hn⟩
  rw [ratDiffNum_self, Int.zero_mul] at hn
  have hpos : (0 : ℤ) < 2 * ((f.seq n).den : ℤ) * ((f.seq n).den : ℤ) :=
    Int.mul_pos (Int.mul_pos (by omega) (den_pos_int _)) (den_pos_int _)
  omega

/-- Transitivity of `<` on `BishopReal`. -/
@[constructive_zf]
theorem bishopReal_lt_trans {x y z : BishopReal} (hxy : x < y) (hyz : y < z) : x < z := by
  rcases Quotient.exists_rep x with ⟨f, rfl⟩; rcases Quotient.exists_rep y with ⟨g, rfl⟩
  rcases Quotient.exists_rep z with ⟨h, rfl⟩
  rcases bishopSeqLt_gap f.regular g.regular hxy with ⟨D₁, hD₁, hg₁⟩
  rcases bishopSeqLt_gap g.regular h.regular hyz with ⟨D₂, hD₂, hg₂⟩
  let m := 6 * D₁ * D₂; refine ⟨m, ?_⟩
  have hthree := ratDiffNum_three_term (h.seq m) (g.seq m) (f.seq m)
  have hb₁ := hg₁ m; have hb₂ := hg₂ m
  have hdfm := den_pos_int (f.seq m); have hdgm := den_pos_int (g.seq m)
  have hdhm := den_pos_int (h.seq m)
  have hD₁_pos : (0 : ℤ) < (D₁ : ℤ) := Int.natCast_pos.mpr hD₁
  have hD₂_pos : (0 : ℤ) < (D₂ : ℤ) := Int.natCast_pos.mpr hD₂
  set dfm : ℤ := ((f.seq m).den : ℤ); set dgm : ℤ := ((g.seq m).den : ℤ)
  set dhm : ℤ := ((h.seq m).den : ℤ); set M : ℤ := ((m + 1 : ℕ) : ℤ)
  set S : ℤ := dfm * dgm * dhm
  have hS_pos : 0 < S := Int.mul_pos (Int.mul_pos hdfm hdgm) hdhm
  have hmul := congrArg (· * ((D₁ : ℤ) * (D₂ : ℤ) * M)) hthree
  rw [Int.add_mul, show ratDiffNum (h.seq m) (f.seq m) * dgm * ((D₁ : ℤ) * (D₂ : ℤ) * M) =
    ratDiffNum (h.seq m) (f.seq m) * M * ((D₁ : ℤ) * (D₂ : ℤ) * dgm) by ac_rfl] at hmul
  have h1 : (M - 2 * (D₂ : ℤ)) * (D₁ : ℤ) * S ≤
      ratDiffNum (h.seq m) (g.seq m) * dfm * ((D₁ : ℤ) * (D₂ : ℤ) * M) :=
    mul_le_ac_int ((D₁ : ℤ) * dfm) hb₂ (Int.mul_nonneg (Int.le_of_lt hD₁_pos) (Int.le_of_lt hdfm))
      (by simp only [S]; ac_rfl) (by ac_rfl)
  have h2 : (M - 2 * (D₁ : ℤ)) * (D₂ : ℤ) * S ≤
      ratDiffNum (g.seq m) (f.seq m) * dhm * ((D₁ : ℤ) * (D₂ : ℤ) * M) :=
    mul_le_ac_int ((D₂ : ℤ) * dhm) hb₁ (Int.mul_nonneg (Int.le_of_lt hD₂_pos) (Int.le_of_lt hdhm))
      (by simp only [S]; ac_rfl) (by ac_rfl)
  have hsum_coeff : 2 * ((D₁ : ℤ) * (D₂ : ℤ)) <
      (M - 2 * (D₂ : ℤ)) * (D₁ : ℤ) + (M - 2 * (D₁ : ℤ)) * (D₂ : ℤ) := by
    have hD12_pos : 0 < (D₁ : ℤ) * (D₂ : ℤ) := Int.mul_pos hD₁_pos hD₂_pos
    have hm_eq : M = 6 * ((D₁ : ℤ) * (D₂ : ℤ)) + 1 := by
      change ((6 * D₁ * D₂ + 1 : ℕ) : ℤ) = 6 * ((D₁ : ℤ) * (D₂ : ℤ)) + 1
      simp only [Int.natCast_add, Int.natCast_mul, Int.mul_assoc]; rfl
    have hm_ge : (6 * ((D₁ : ℤ) * (D₂ : ℤ)) + 1) * 2 ≤ M * ((D₁ : ℤ) + (D₂ : ℤ)) := by
      rw [hm_eq]; exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.sub_mul, Int.sub_mul, Int.mul_add] at *
    rw [show 2 * (D₂ : ℤ) * (D₁ : ℤ) = 2 * ((D₁ : ℤ) * (D₂ : ℤ)) by ac_rfl,
      show 2 * (D₁ : ℤ) * (D₂ : ℤ) = 2 * ((D₁ : ℤ) * (D₂ : ℤ)) by ac_rfl]; omega
  have hltS := Int.mul_lt_mul_of_pos_right hsum_coeff hS_pos
  rw [Int.add_mul, show 2 * ((D₁ : ℤ) * (D₂ : ℤ)) * S =
    2 * dfm * dhm * ((D₁ : ℤ) * (D₂ : ℤ) * dgm) by simp only [S]; ac_rfl] at hltS
  exact Int.lt_of_mul_lt_mul_right (by omega : 2 * dfm * dhm * ((D₁ : ℤ) * (D₂ : ℤ) * dgm) <
    ratDiffNum (h.seq m) (f.seq m) * M * ((D₁ : ℤ) * (D₂ : ℤ) * dgm))
    (Int.le_of_lt (Int.mul_pos (Int.mul_pos hD₁_pos hD₂_pos) hdgm))

/-- Asymmetry of `<` on `BishopReal`. -/
@[constructive_zf]
theorem bishopReal_lt_asymm {x y : BishopReal} (hxy : x < y) : ¬ y < x :=
  fun hyx ↦ bishopReal_lt_irrefl x (bishopReal_lt_trans hxy hyx)

/-- Cotransitivity of `<` on `BishopReal`: if `x < z`, then `x < y ∨ y < z` for every `y`. -/
@[constructive_zf]
theorem bishopReal_lt_cotrans {x z : BishopReal} (hxz : x < z) (y : BishopReal) :
    x < y ∨ y < z := by
  rcases Quotient.exists_rep x with ⟨f, rfl⟩; rcases Quotient.exists_rep y with ⟨g, rfl⟩
  rcases Quotient.exists_rep z with ⟨h, rfl⟩
  rcases bishopSeqLt_gap f.regular h.regular hxz with ⟨D, hD, hgap⟩
  let m := 6 * D
  have hthree := ratDiffNum_three_term (h.seq m) (g.seq m) (f.seq m); have hgm0 := hgap m
  have hdfm := den_pos_int (f.seq m); have hdgm := den_pos_int (g.seq m)
  have hdhm := den_pos_int (h.seq m)
  have hD_pos : (0 : ℤ) < (D : ℤ) := Int.natCast_pos.mpr hD
  set dfm : ℤ := ((f.seq m).den : ℤ); set dgm : ℤ := ((g.seq m).den : ℤ)
  set dhm : ℤ := ((h.seq m).den : ℤ); set M : ℤ := ((m + 1 : ℕ) : ℤ)
  set S : ℤ := dfm * dgm * dhm
  have hS_pos : 0 < S := Int.mul_pos (Int.mul_pos hdfm hdgm) hdhm
  set X : ℤ := ratDiffNum (g.seq m) (f.seq m) * M * ((D : ℤ) * dhm)
  set Y : ℤ := ratDiffNum (h.seq m) (g.seq m) * M * ((D : ℤ) * dfm)
  have hXY : (4 * (D : ℤ) + 1) * S ≤ X + Y := by
    have hmul := congrArg (· * ((D : ℤ) * M)) hthree
    rw [Int.add_mul, show ratDiffNum (h.seq m) (g.seq m) * dfm * ((D : ℤ) * M) = Y by
      simp only [Y]; ac_rfl, show ratDiffNum (g.seq m) (f.seq m) * dhm * ((D : ℤ) * M) = X by
      simp only [X]; ac_rfl] at hmul
    have hm6 : M - 2 * (D : ℤ) = 4 * (D : ℤ) + 1 := by
      have : M = 6 * (D : ℤ) + 1 := by
        change ((6 * D + 1 : ℕ) : ℤ) = 6 * (D : ℤ) + 1
        simp only [Int.natCast_add, Int.natCast_mul]; rfl
      omega
    have hgm : (4 * (D : ℤ) + 1) * S ≤ ratDiffNum (h.seq m) (f.seq m) * dgm * ((D : ℤ) * M) :=
      mul_le_ac_int dgm (hm6 ▸ hgm0) (Int.le_of_lt hdgm) (by simp only [S]; ac_rfl) (by ac_rfl)
    omega
  by_cases hX : 2 * (D : ℤ) * S < X
  · refine Or.inl ⟨m, Int.lt_of_mul_lt_mul_right ?_ (Int.le_of_lt (Int.mul_pos hD_pos hdhm))⟩
    change 2 * dfm * dgm * ((D : ℤ) * dhm) < X
    rwa [show 2 * dfm * dgm * ((D : ℤ) * dhm) = 2 * (D : ℤ) * S by simp only [S]; ac_rfl]
  · refine Or.inr ⟨m, Int.lt_of_mul_lt_mul_right ?_ (Int.le_of_lt (Int.mul_pos hD_pos hdfm))⟩
    change 2 * dgm * dhm * ((D : ℤ) * dfm) < Y
    have h4 : (4 * (D : ℤ) + 1) * S = 2 * (D : ℤ) * S + 2 * (D : ℤ) * S + S := by
      rw [Int.add_mul, Int.one_mul, ← Int.add_mul]; congr 2; omega
    rw [show 2 * dgm * dhm * ((D : ℤ) * dfm) = 2 * (D : ℤ) * S by simp only [S]; ac_rfl]; omega

/-- Canonical tight apartness on `BishopReal`: `x < y ∨ y < x`. -/
@[constructive_zf]
def bishopApart (x y : BishopReal) : Prop := x < y ∨ y < x

/-- Definitional unfolding of `bishopApart`. -/
@[constructive_zf] theorem bishopApart_def (x y : BishopReal) :
    bishopApart x y = (x < y ∨ y < x) := by rw [bishopApart]

/-- Logical equivalence unfolding `bishopApart`. -/
@[simp, constructive_zf] theorem bishopApart_iff {x y : BishopReal} :
    bishopApart x y ↔ x < y ∨ y < x := Iff.rfl

/-- Irreflexivity of `bishopApart`. -/
@[constructive_zf] theorem bishopApart_irrefl (x : BishopReal) : ¬ bishopApart x x :=
  fun h ↦ h.elim (bishopReal_lt_irrefl x) (bishopReal_lt_irrefl x)

/-- Symmetry of `bishopApart`. -/
@[constructive_zf] theorem bishopApart_symm {x y : BishopReal} (h : bishopApart x y) :
    bishopApart y x := h.elim Or.inr Or.inl

/-- Cotransitivity of `bishopApart`. -/
@[constructive_zf] theorem bishopApart_cotrans {x z : BishopReal} (h : bishopApart x z)
    (y : BishopReal) : bishopApart x y ∨ bishopApart y z :=
  h.elim (fun hxz ↦ (bishopReal_lt_cotrans hxz y).elim (Or.inl ∘ Or.inl) (Or.inr ∘ Or.inl))
    (fun hzx ↦ (bishopReal_lt_cotrans hzx y).elim (Or.inr ∘ Or.inr) (Or.inl ∘ Or.inr))

/-- Apart Bishop real numbers are unequal. -/
@[constructive_zf] theorem bishopReal_ne_of_apart {x y : BishopReal} (h : bishopApart x y) :
    x ≠ y := fun heq ↦ bishopApart_irrefl x (heq ▸ h)

@[constructive_zf] private theorem bishopApart_mk_of_gt_witness {f g : BishopCauchySeq} {n : ℕ}
    (h : 2 * ((f.seq n).den * (g.seq n).den) <
      (ratDiffNum (f.seq n) (g.seq n)).natAbs * (n + 1)) :
    bishopApart (BishopReal.mk f) (BishopReal.mk g) := by
  have hcast : (2 : ℤ) * ((f.seq n).den : ℤ) * ((g.seq n).den : ℤ) <
      ((ratDiffNum (f.seq n) (g.seq n)).natAbs : ℤ) * ((n + 1 : ℕ) : ℤ) := by
    have h0 : ((2 * ((f.seq n).den * (g.seq n).den) : ℕ) : ℤ) <
        (((ratDiffNum (f.seq n) (g.seq n)).natAbs * (n + 1) : ℕ) : ℤ) := by exact_mod_cast h
    simp only [Int.natCast_mul, Int.mul_assoc] at h0 ⊢; exact h0
  have hswap := ratDiffNum_swap (f.seq n) (g.seq n)
  rcases Int.natAbs_eq (ratDiffNum (f.seq n) (g.seq n)) with hpos | hneg
  · refine Or.inr ⟨n, ?_⟩
    rw [← hpos] at hcast; rwa [Int.mul_right_comm 2 ((g.seq n).den : ℤ) ((f.seq n).den : ℤ)]
  · refine Or.inl ⟨n, ?_⟩
    rwa [show ((ratDiffNum (f.seq n) (g.seq n)).natAbs : ℤ) = ratDiffNum (g.seq n) (f.seq n) by
      omega] at hcast

/-- Tightness of `bishopApart`: `¬ bishopApart x y → x = y`. -/
@[constructive_zf] theorem bishopApart_tight {x y : BishopReal} (h : ¬ bishopApart x y) : x = y :=
  Quotient.ind₂ (fun _ _ h ↦
    Quotient.sound fun _ ↦ Nat.le_of_not_lt fun hlt ↦ h (bishopApart_mk_of_gt_witness hlt)) x y h

/-! ### Constructive binary-sequence encodings in `BishopReal` -/

@[constructive_zf] private theorem two_pow_pos (k : ℕ) : 0 < 2 ^ k := Nat.pow_pos (by decide)

@[constructive_zf] private theorem succ_le_two_pow_succ (r : ℕ) : r + 1 ≤ 2 ^ (r + 1) := by
  induction r with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

@[constructive_zf] private def ratSignedInvTwoPow (s : ℤ) (hs : s.natAbs = 1) (k : ℕ) : ℚ :=
  Rat.mk' s (2 ^ k) (Nat.ne_of_gt (two_pow_pos k)) (by rw [hs]; exact Nat.coprime_one_left (2 ^ k))

@[constructive_zf] private def signedBinaryRatSeq (sign : ℕ → ℤ) (hsign : ∀ m, (sign m).natAbs = 1)
    (a : ℕ → Bool) (k : ℕ) : ℚ :=
  match firstTrueBelow a k with
  | some m => ratSignedInvTwoPow (sign m) (hsign m) (m + 1)
  | none => 0

@[constructive_zf] private theorem signedBinaryRatSeq_bound_none_some (sign : ℕ → ℤ)
    (hsign : ∀ m, (sign m).natAbs = 1) {a : ℕ → Bool} {m n r : ℕ}
    (hfm : firstTrueBelow a m = none) (hfn : firstTrueBelow a n = some r) :
    (ratDiffNum (signedBinaryRatSeq sign hsign a m)
      (signedBinaryRatSeq sign hsign a n)).natAbs * ((m + 1) * (n + 1)) ≤
      (m + n + 2) * ((signedBinaryRatSeq sign hsign a m).den *
        (signedBinaryRatSeq sign hsign a n).den) := by
  have hmr : m ≤ r := Nat.le_of_not_lt fun hlt ↦ by
    have := (firstTrueBelow_eq_none_iff a m).mp hfm r hlt
    rw [((firstTrueBelow_eq_some_iff a).mp hfn).2.1] at this; cases this
  dsimp only [signedBinaryRatSeq]; rw [hfm, hfn, ratDiffNum_zero_left, Int.natAbs_neg, Rat.zero_den]
  change (sign r).natAbs * ((m + 1) * (n + 1)) ≤ (m + n + 2) * (1 * 2 ^ (r + 1))
  rw [hsign r, Nat.one_mul, Nat.one_mul, Nat.mul_comm (m + n + 2)]
  exact Nat.mul_le_mul (Nat.le_trans (Nat.add_le_add_right hmr 1) (succ_le_two_pow_succ r))
    (by omega)

@[constructive_zf]
private theorem isBishopRegular_signedBinaryRatSeq (sign : ℕ → ℤ)
    (hsign : ∀ m, (sign m).natAbs = 1) (a : ℕ → Bool) :
    IsBishopRegular (signedBinaryRatSeq sign hsign a) := fun m n ↦ by
  cases hfm : firstTrueBelow a m with
  | none =>
    cases hfn : firstTrueBelow a n with
    | none =>
      dsimp only [signedBinaryRatSeq]; rw [hfm, hfn, ratDiffNum_self, Int.natAbs_zero, Nat.zero_mul]
      exact Nat.zero_le _
    | some _ => exact signedBinaryRatSeq_bound_none_some sign hsign hfm hfn
  | some r₁ =>
    cases hfn : firstTrueBelow a n with
    | none =>
      have h := signedBinaryRatSeq_bound_none_some sign hsign hfn hfm
      rwa [ratDiffNum_swap, Int.natAbs_neg, Nat.mul_comm (n + 1),
        Nat.mul_comm (signedBinaryRatSeq _ _ _ n).den, show n + m + 2 = m + n + 2 by omega] at h
    | some r₂ =>
      have hr₁ := (firstTrueBelow_eq_some_iff a).mp hfm
      have hr₂ := (firstTrueBelow_eq_some_iff a).mp hfn
      have hreq : r₁ = r₂ := by
        rcases Nat.lt_trichotomy r₁ r₂ with hlt | heq | hgt
        · have := hr₂.2.2 r₁ hlt; rw [hr₁.2.1] at this; cases this
        · exact heq
        · have := hr₁.2.2 r₂ hgt; rw [hr₂.2.1] at this; cases this
      subst hreq; dsimp only [signedBinaryRatSeq]
      rw [hfm, hfn, ratDiffNum_self, Int.natAbs_zero, Nat.zero_mul]; exact Nat.zero_le _

@[constructive_zf]
private theorem signedBinaryRatSeq_pos_iff (sign : ℕ → ℤ) (hsign : ∀ m, (sign m).natAbs = 1)
    (a : ℕ → Bool) :
    bishopSeqLt (fun _ ↦ 0) (signedBinaryRatSeq sign hsign a) ↔
      ∃ m : ℕ, a m = true ∧ (∀ j < m, a j = false) ∧ sign m = 1 := by
  rw [bishopSeqLt_zero_left_iff]; constructor
  · rintro ⟨k, hk⟩; dsimp only [signedBinaryRatSeq] at hk
    cases hft : firstTrueBelow a k with
    | none => rw [hft, Rat.zero_num, Rat.zero_den] at hk; exact False.elim (by omega)
    | some m =>
      rw [hft] at hk; have hm := (firstTrueBelow_eq_some_iff a).mp hft
      have hpos : (0 : ℤ) < ((2 ^ (m + 1) : ℕ) : ℤ) := Int.natCast_pos.mpr (two_pow_pos (m + 1))
      have hsm := hsign m
      change (2 : ℤ) * ((2 ^ (m + 1) : ℕ) : ℤ) < sign m * ((k + 1 : ℕ) : ℤ) at hk
      refine ⟨m, hm.2.1, hm.2.2, ?_⟩
      rcases Int.natAbs_eq (sign m) with h1 | hneg
      · rw [hsm] at h1; exact h1
      · rw [hsm] at hneg; rw [hneg] at hk; omega
  · rintro ⟨m, ham, hmin, hs1⟩
    have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hft : firstTrueBelow a (2 ^ (m + 2)) = some m :=
      (firstTrueBelow_eq_some_iff a).mpr ⟨by have := succ_le_two_pow_succ m; omega, ham, hmin⟩
    refine ⟨2 ^ (m + 2), ?_⟩; dsimp only [signedBinaryRatSeq]; rw [hft]
    change (2 : ℤ) * ((2 ^ (m + 1) : ℕ) : ℤ) < sign m * ((2 ^ (m + 2) + 1 : ℕ) : ℤ)
    rw [hs1, hpow]; omega

@[constructive_zf]
private theorem signedBinaryRatSeq_neg_iff (sign : ℕ → ℤ) (hsign : ∀ m, (sign m).natAbs = 1)
    (a : ℕ → Bool) :
    bishopSeqLt (signedBinaryRatSeq sign hsign a) (fun _ ↦ 0) ↔
      ∃ m : ℕ, a m = true ∧ (∀ j < m, a j = false) ∧ sign m = -1 := by
  have hneg : ∀ m, (-sign m).natAbs = 1 := fun m ↦ by rw [Int.natAbs_neg, hsign m]
  have heq : bishopSeqLt (signedBinaryRatSeq sign hsign a) (fun _ ↦ 0) ↔
      bishopSeqLt (fun _ ↦ 0) (signedBinaryRatSeq (fun m ↦ -sign m) hneg a) := by
    rw [bishopSeqLt_zero_right_iff, bishopSeqLt_zero_left_iff]
    refine exists_congr fun k ↦ ?_; dsimp only [signedBinaryRatSeq]
    cases firstTrueBelow a k with
    | none => rw [Rat.zero_num, Rat.zero_den]; exact Iff.rfl
    | some _ => exact Iff.rfl
  rw [heq, signedBinaryRatSeq_pos_iff]
  exact exists_congr fun _ ↦
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by rw [← Int.neg_neg (sign _), h3]⟩,
     fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by rw [h3]; rfl⟩⟩

@[constructive_zf]
private theorem signedBinaryReal_apart_zero_iff (sign : ℕ → ℤ) (hsign : ∀ m, (sign m).natAbs = 1)
    (a : ℕ → Bool) :
    bishopApart (BishopReal.mk (BishopCauchySeq.mk (signedBinaryRatSeq sign hsign a)
      (isBishopRegular_signedBinaryRatSeq sign hsign a))) 0 ↔ ∃ n : ℕ, a n = true := by
  rw [bishopApart_iff, BishopReal.zero_eq_mk, BishopReal.mk_lt_mk_iff, BishopReal.mk_lt_mk_iff]
  change bishopSeqLt (signedBinaryRatSeq sign hsign a) (fun _ ↦ 0) ∨
    bishopSeqLt (fun _ ↦ 0) (signedBinaryRatSeq sign hsign a) ↔ _
  rw [signedBinaryRatSeq_neg_iff, signedBinaryRatSeq_pos_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨m, ham, _⟩ ↦ ⟨m, ham⟩) (fun ⟨m, ham, _⟩ ↦ ⟨m, ham⟩),
    fun ⟨_, han⟩ ↦ ?_⟩
  rcases exists_least_true_of_true han with ⟨m, _, ham, hmin⟩; have hsm := hsign m
  rcases Int.natAbs_eq (sign m) with _ | _
  · exact Or.inr ⟨m, ham, hmin, by omega⟩
  · exact Or.inl ⟨m, ham, hmin, by omega⟩

@[constructive_zf]
private theorem signedBinaryReal_eq_zero_iff (sign : ℕ → ℤ) (hsign : ∀ m, (sign m).natAbs = 1)
    (a : ℕ → Bool) :
    BishopReal.mk (BishopCauchySeq.mk (signedBinaryRatSeq sign hsign a)
      (isBishopRegular_signedBinaryRatSeq sign hsign a)) = 0 ↔ ∀ n : ℕ, a n = false := by
  constructor
  · intro h0 n; cases han : a n with
    | false => rfl
    | true =>
      have hap := (signedBinaryReal_apart_zero_iff sign hsign a).mpr ⟨n, han⟩
      rw [h0] at hap; exact False.elim (bishopApart_irrefl 0 hap)
  · intro hall; rw [BishopReal.zero_eq_mk, BishopReal.mk_eq_iff]; intro k
    have hft := (firstTrueBelow_eq_none_iff a k).mpr fun j _ ↦ hall j
    change (ratDiffNum (signedBinaryRatSeq sign hsign a k) 0).natAbs * (k + 1) ≤ _
    dsimp only [signedBinaryRatSeq]; rw [hft, ratDiffNum_self, Int.natAbs_zero, Nat.zero_mul]
    exact Nat.zero_le _

/-- Bishop-regular Cauchy sequence encoding `a : ℕ → Bool` via `2^{-(m+1)}` at the least `true`
index `m`. -/
@[constructive_zf]
def binaryBishopSeq (a : ℕ → Bool) : BishopCauchySeq :=
  BishopCauchySeq.mk (signedBinaryRatSeq (fun _ ↦ 1) (fun _ ↦ rfl) a)
    (isBishopRegular_signedBinaryRatSeq (fun _ ↦ 1) (fun _ ↦ rfl) a)

/-- Constructive Bishop real encoding a binary sequence `a : ℕ → Bool`. -/
@[constructive_zf]
def binaryBishopReal (a : ℕ → Bool) : BishopReal := BishopReal.mk (binaryBishopSeq a)

/-- Definitional unfolding of `binaryBishopReal`. -/
@[constructive_zf]
theorem binaryBishopReal_def (a : ℕ → Bool) :
    binaryBishopReal a = BishopReal.mk (binaryBishopSeq a) := by rw [binaryBishopReal]

/-- `binaryBishopReal a` is never strictly negative. -/
@[constructive_zf]
theorem not_binaryBishopReal_lt_zero (a : ℕ → Bool) : ¬ binaryBishopReal a < 0 := by
  rw [binaryBishopReal_def, BishopReal.zero_eq_mk, BishopReal.mk_lt_mk_iff]; intro hlt
  rcases (signedBinaryRatSeq_neg_iff (fun _ ↦ 1) (fun _ ↦ rfl) a).mp hlt with ⟨_, _, _, h⟩; omega

/-- `0 < binaryBishopReal a` if and only if `a` attains `true` at some index. -/
@[constructive_zf]
theorem binaryBishopReal_pos_iff (a : ℕ → Bool) :
    0 < binaryBishopReal a ↔ ∃ n : ℕ, a n = true := by
  rw [binaryBishopReal_def, BishopReal.zero_eq_mk, BishopReal.mk_lt_mk_iff]
  change bishopSeqLt (fun _ ↦ 0) (signedBinaryRatSeq (fun _ ↦ 1) (fun _ ↦ rfl) a) ↔ _
  rw [signedBinaryRatSeq_pos_iff]
  refine ⟨fun ⟨m, ham, _⟩ ↦ ⟨m, ham⟩, fun ⟨_, han⟩ ↦ ?_⟩
  rcases exists_least_true_of_true han with ⟨m, _, ham, hmin⟩; exact ⟨m, ham, hmin, rfl⟩

/-- `binaryBishopReal a` is apart from `0` if and only if `a` attains `true`. -/
@[constructive_zf]
theorem binaryBishopReal_apart_zero_iff (a : ℕ → Bool) :
    bishopApart (binaryBishopReal a) 0 ↔ ∃ n : ℕ, a n = true :=
  signedBinaryReal_apart_zero_iff (fun _ ↦ 1) (fun _ ↦ rfl) a

/-- `binaryBishopReal a = 0` if and only if `a n = false` for all `n`. -/
@[constructive_zf]
theorem binaryBishopReal_eq_zero_iff (a : ℕ → Bool) :
    binaryBishopReal a = 0 ↔ ∀ n : ℕ, a n = false :=
  signedBinaryReal_eq_zero_iff (fun _ ↦ 1) (fun _ ↦ rfl) a

@[constructive_zf] private def altSign (m : ℕ) : ℤ := if m % 2 = 0 then 1 else -1

@[constructive_zf]
private theorem altSign_natAbs (m : ℕ) : (altSign m).natAbs = 1 := by
  dsimp only [altSign]; split <;> rfl

/-- Alternating Bishop-regular Cauchy sequence encoding `a : ℕ → Bool` via `(-1)^m / 2^(m+1)` at
the least `true` index `m`. -/
@[constructive_zf]
def altBinaryBishopSeq (a : ℕ → Bool) : BishopCauchySeq :=
  BishopCauchySeq.mk (signedBinaryRatSeq altSign altSign_natAbs a)
    (isBishopRegular_signedBinaryRatSeq altSign altSign_natAbs a)

/-- Constructive Bishop real whose sign encodes the parity of the least `true` index of `a`. -/
@[constructive_zf]
def altBinaryBishopReal (a : ℕ → Bool) : BishopReal := BishopReal.mk (altBinaryBishopSeq a)

/-- Definitional unfolding of `altBinaryBishopReal`. -/
@[constructive_zf]
theorem altBinaryBishopReal_def (a : ℕ → Bool) :
    altBinaryBishopReal a = BishopReal.mk (altBinaryBishopSeq a) := by rw [altBinaryBishopReal]

/-- `0 < altBinaryBishopReal a` if and only if the least `true` index of `a` exists and is even. -/
@[constructive_zf]
theorem altBinaryBishopReal_pos_iff (a : ℕ → Bool) :
    0 < altBinaryBishopReal a ↔
      ∃ m : ℕ, a m = true ∧ (∀ j < m, a j = false) ∧ m % 2 = 0 := by
  rw [altBinaryBishopReal_def, BishopReal.zero_eq_mk, BishopReal.mk_lt_mk_iff]
  change bishopSeqLt (fun _ ↦ 0) (signedBinaryRatSeq altSign altSign_natAbs a) ↔ _
  rw [signedBinaryRatSeq_pos_iff]
  constructor <;> rintro ⟨m, ham, hmin, h⟩ <;> refine ⟨m, ham, hmin, ?_⟩
  · dsimp only [altSign] at h; split at h <;> first | assumption | omega
  · simp only [altSign, h, ↓reduceIte]

/-- `altBinaryBishopReal a < 0` if and only if the least `true` index of `a` exists and is odd. -/
@[constructive_zf]
theorem altBinaryBishopReal_lt_zero_iff (a : ℕ → Bool) :
    altBinaryBishopReal a < 0 ↔
      ∃ m : ℕ, a m = true ∧ (∀ j < m, a j = false) ∧ m % 2 = 1 := by
  rw [altBinaryBishopReal_def, BishopReal.zero_eq_mk, BishopReal.mk_lt_mk_iff]
  change bishopSeqLt (signedBinaryRatSeq altSign altSign_natAbs a) (fun _ ↦ 0) ↔ _
  rw [signedBinaryRatSeq_neg_iff]
  constructor <;> rintro ⟨m, ham, hmin, h⟩ <;> refine ⟨m, ham, hmin, ?_⟩
  · dsimp only [altSign] at h; split at h <;> omega
  · have hne : m % 2 ≠ 0 := by omega
    simp only [altSign, hne, ↓reduceIte]

/-- `altBinaryBishopReal a` is apart from `0` if and only if `a` attains `true`. -/
@[constructive_zf]
theorem altBinaryBishopReal_apart_zero_iff (a : ℕ → Bool) :
    bishopApart (altBinaryBishopReal a) 0 ↔ ∃ n : ℕ, a n = true :=
  signedBinaryReal_apart_zero_iff altSign altSign_natAbs a

/-- `altBinaryBishopReal a = 0` if and only if `a n = false` for all `n`. -/
@[constructive_zf]
theorem altBinaryBishopReal_eq_zero_iff (a : ℕ → Bool) :
    altBinaryBishopReal a = 0 ↔ ∀ n : ℕ, a n = false :=
  signedBinaryReal_eq_zero_iff altSign altSign_natAbs a

/-! ### Full choice-free Bishop--Bridges equivalences on `BishopReal` -/

@[constructive_zf] private def apartHit (f g : BishopCauchySeq) (n : ℕ) : Bool :=
  decide (2 * ((f.seq n).den * (g.seq n).den) <
    (ratDiffNum (f.seq n) (g.seq n)).natAbs * (n + 1))

@[constructive_zf] private theorem eq_of_forall_apartHit_false {f g : BishopCauchySeq}
    (hall : ∀ n : ℕ, apartHit f g n = false) : BishopReal.mk f = BishopReal.mk g :=
  Quotient.sound fun n ↦ Nat.le_of_not_lt (by
    simpa only [apartHit, decide_eq_false_iff_not] using hall n)

@[constructive_zf] private theorem apart_of_apartHit_true {f g : BishopCauchySeq} {n : ℕ}
    (hn : apartHit f g n = true) : bishopApart (BishopReal.mk f) (BishopReal.mk g) :=
  bishopApart_mk_of_gt_witness (by simpa only [apartHit, decide_eq_true_eq] using hn)

@[constructive_zf] private def seqLtHit (f g : BishopCauchySeq) (n : ℕ) : Bool :=
  decide ((2 : ℤ) * ((f.seq n).den : ℤ) * ((g.seq n).den : ℤ) <
    ratDiffNum (g.seq n) (f.seq n) * ((n + 1 : ℕ) : ℤ))

/-- Choice-free reversal to `LPO` on `BishopReal`. -/
@[constructive_zf] theorem lpo_of_forall_bishopReal_eq_or_apart
    (h : ∀ x : BishopReal, x = 0 ∨ bishopApart x 0) : LPO := lpo_iff.mpr fun a ↦
  (h (binaryBishopReal a)).elim (Or.inl ∘ (binaryBishopReal_eq_zero_iff a).mp)
    (Or.inr ∘ (binaryBishopReal_apart_zero_iff a).mp)

/-- Full choice-free equivalence between `LPO` and equality-or-apartness for pairs of Bishop
reals. -/
@[constructive_zf] theorem lpo_iff_forall_bishopReal_eq_or_apart_two :
    LPO ↔ ∀ x y : BishopReal, x = y ∨ bishopApart x y :=
  ⟨fun hlpo x y ↦ Quotient.ind₂ (fun f g ↦
      (lpo_iff.mp hlpo (apartHit f g)).elim (Or.inl ∘ eq_of_forall_apartHit_false)
        (fun ⟨_, hn⟩ ↦ Or.inr (apart_of_apartHit_true hn))) x y,
   fun h ↦ lpo_of_forall_bishopReal_eq_or_apart fun x ↦ h x 0⟩

/-- Full choice-free equivalence between `LPO` and `∀ x : BishopReal, x = 0 ∨ bishopApart x 0`. -/
@[constructive_zf] theorem lpo_iff_forall_bishopReal_eq_or_apart :
    LPO ↔ ∀ x : BishopReal, x = 0 ∨ bishopApart x 0 :=
  ⟨fun hlpo x ↦ lpo_iff_forall_bishopReal_eq_or_apart_two.mp hlpo x 0,
   lpo_of_forall_bishopReal_eq_or_apart⟩

/-- Choice-free reversal to `MarkovPrinciple` on `BishopReal`. -/
@[constructive_zf] theorem mp_of_forall_bishopReal_apart_of_ne
    (h : ∀ x : BishopReal, x ≠ 0 → bishopApart x 0) : MarkovPrinciple :=
  markovPrinciple_iff.mpr fun a hnot ↦ (binaryBishopReal_apart_zero_iff a).mp
    (h (binaryBishopReal a) fun h0 ↦ hnot ((binaryBishopReal_eq_zero_iff a).mp h0))

/-- Full choice-free equivalence between `MarkovPrinciple` and stability of apartness for pairs of
Bishop reals. -/
@[constructive_zf] theorem mp_iff_forall_bishopReal_apart_of_ne_two :
    MarkovPrinciple ↔ ∀ x y : BishopReal, x ≠ y → bishopApart x y :=
  ⟨fun hmp x y ↦ Quotient.ind₂ (fun f g hne ↦ by
      rcases markovPrinciple_iff.mp hmp (apartHit f g)
        (fun hall ↦ hne (eq_of_forall_apartHit_false hall)) with ⟨_, hn⟩
      exact apart_of_apartHit_true hn) x y,
   fun h ↦ mp_of_forall_bishopReal_apart_of_ne fun x hx ↦ h x 0 hx⟩

/-- Full choice-free equivalence between `MarkovPrinciple` and
`∀ x : BishopReal, x ≠ 0 → bishopApart x 0`. -/
@[constructive_zf] theorem mp_iff_forall_bishopReal_apart_of_ne :
    MarkovPrinciple ↔ ∀ x : BishopReal, x ≠ 0 → bishopApart x 0 :=
  ⟨fun hmp x hx ↦ mp_iff_forall_bishopReal_apart_of_ne_two.mp hmp x 0 hx,
   mp_of_forall_bishopReal_apart_of_ne⟩

/-- Choice-free reversal to `LLPO` on `BishopReal`. -/
@[constructive_zf] theorem llpo_of_forall_bishopReal_not_lt_or
    (h : ∀ x : BishopReal, ¬ x < 0 ∨ ¬ 0 < x) : LLPO := llpo_iff.mpr fun a huniq ↦ by
  have hmin : ∀ k : ℕ, a k = true → ∀ j < k, a j = false := fun k hk j hj ↦ by
    cases haj : a j with
    | false => rfl
    | true => have := huniq j k haj hk; omega
  rcases h (altBinaryBishopReal a) with hnotneg | hnotpos
  · refine Or.inr fun n ↦ ?_; cases hodd : a (2 * n + 1) with
    | false => rfl
    | true => exact False.elim (hnotneg ((altBinaryBishopReal_lt_zero_iff a).mpr
        ⟨2 * n + 1, hodd, hmin _ hodd, by omega⟩))
  · refine Or.inl fun n ↦ ?_; cases heven : a (2 * n) with
    | false => rfl
    | true => exact False.elim (hnotpos ((altBinaryBishopReal_pos_iff a).mpr
        ⟨2 * n, heven, hmin _ heven, by omega⟩))

/-- Full choice-free equivalence between `LLPO` and `∀ x y : BishopReal, ¬ x < y ∨ ¬ y < x`. -/
@[constructive_zf] theorem llpo_iff_forall_bishopReal_not_lt_or_two :
    LLPO ↔ ∀ x y : BishopReal, ¬ x < y ∨ ¬ y < x := by
  refine ⟨fun hllpo x y ↦ Quotient.ind₂ (fun f g ↦ ?_) x y,
    fun h ↦ llpo_of_forall_bishopReal_not_lt_or fun x ↦ h x 0⟩
  have hdisj : ¬ ((∃ m : ℕ, seqLtHit f g m = true) ∧ (∃ n : ℕ, seqLtHit g f n = true)) := by
    rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact bishopReal_lt_asymm (x := BishopReal.mk f) (y := BishopReal.mk g)
      ⟨m, by simpa only [seqLtHit, decide_eq_true_eq] using hm⟩
      ⟨n, by simpa only [seqLtHit, decide_eq_true_eq] using hn⟩
  rcases llpo_iff_forall_not_and_exists.mp hllpo (seqLtHit f g) (seqLtHit g f) hdisj with h1 | h2
  · exact Or.inl fun ⟨m, hm⟩ ↦ by
      have h : seqLtHit f g m = true := by simpa only [seqLtHit, decide_eq_true_eq] using hm
      rw [h1 m] at h; cases h
  · exact Or.inr fun ⟨n, hn⟩ ↦ by
      have h : seqLtHit g f n = true := by simpa only [seqLtHit, decide_eq_true_eq] using hn
      rw [h2 n] at h; cases h

/-- Full choice-free equivalence between `LLPO` and `∀ x : BishopReal, ¬ x < 0 ∨ ¬ 0 < x`. -/
@[constructive_zf] theorem llpo_iff_forall_bishopReal_not_lt_or :
    LLPO ↔ ∀ x : BishopReal, ¬ x < 0 ∨ ¬ 0 < x :=
  ⟨fun hllpo x ↦ llpo_iff_forall_bishopReal_not_lt_or_two.mp hllpo x 0,
   llpo_of_forall_bishopReal_not_lt_or⟩

/-! ### Benchmark witnesses -/

/-- `0 < 1` in `BishopReal`. -/
@[constructive_zf] theorem bishopReal_zero_lt_one : (0 : BishopReal) < 1 := by
  rw [BishopReal.zero_eq_mk, BishopReal.one_eq_mk, BishopReal.mk_lt_mk_iff]
  change bishopSeqLt (fun _ ↦ 0) (fun _ ↦ 1)
  rw [bishopSeqLt_zero_left_iff]; exact ⟨2, by rw [Rat.one_num, Rat.one_den]; omega⟩

/-- `0` and `1` are constructively apart in `BishopReal`. -/
@[constructive_zf] theorem bishopApart_zero_one : bishopApart (0 : BishopReal) 1 :=
  Or.inl bishopReal_zero_lt_one

/-- The all-`false` binary sequence encodes `0 : BishopReal`. -/
@[constructive_zf] theorem binaryBishopReal_const_false :
    binaryBishopReal (fun _ ↦ false) = 0 := (binaryBishopReal_eq_zero_iff _).mpr fun _ ↦ rfl

/-- The indicator sequence of `3` encodes a strictly positive Bishop real. -/
@[constructive_zf] theorem binaryBishopReal_indicator_three_pos :
    0 < binaryBishopReal (fun n ↦ decide (n = 3)) :=
  (binaryBishopReal_pos_iff _).mpr ⟨3, by decide⟩

end PaperLib.ConstructiveLogic

end
