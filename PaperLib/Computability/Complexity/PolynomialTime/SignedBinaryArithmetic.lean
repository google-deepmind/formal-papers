module

public import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Signed Binary Arithmetic and Dyadic Rounding

This module defines the canonical sign-magnitude binary encoding
  `Computability.encodeSignedBinaryInt`
for integers (`[]` for `0`, and `decide (z < 0) :: encodeBinaryNat z.natAbs` for `z ≠ 0`), proves
its injectivity and logarithmic bit-length bound, establishes polynomial-time computability of
signed integer operations (`Nat.cast`, `Int.natAbs`, `Int.toNat`, negation, addition, subtraction,
multiplication, Euclidean division, and order comparisons), and formalizes exact nearest-integer
dyadic rounding `Computability.roundDivPow2`.

## Main declarations

- **Canonical signed binary encoding**: `Computability.encodeSignedBinaryInt`,
  `Computability.encodeSignedBinaryInt_def`, `Computability.encodeSignedBinaryInt_zero`,
  `Computability.encodeSignedBinaryInt_injective`, `Computability.length_encodeSignedBinaryInt_le`.
- **Signed integer arithmetic & comparisons**: `Computability.computableInPolyTime_natCast_int`,
  `Computability.computableInPolyTime_natAbs_int`,
  `Computability.computableInPolyTime_toNat_int`, `Computability.computableInPolyTime_neg_int`,
  `Computability.computableInPolyTime_add_int`, `Computability.computableInPolyTime_sub_int`,
  `Computability.computableInPolyTime_mul_int`, `Computability.computableInPolyTime_ediv_int`,
  `Computability.computableInPolyTime_le_int`, `Computability.computableInPolyTime_lt_int`.
- **Dyadic rounding**: `Computability.roundDivPow2`, `Computability.roundDivPow2_def`,
  `Computability.abs_sub_roundDivPow2_le`, `Computability.computableInPolyTime_roundDivPow2`.

## References

* Aras Bacho, Svetlana Selivanova, Martin Ziegler, *What is a POLYNOMIAL-TIME Computable
  L2-Function?*, arXiv:2601.17078 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

section CombHelpers

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma pid [Finite αΓ] : ComputableInPolyTime ea ea id :=
  computableInPolyTime_id ea

private lemma paddU {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pcons {b : α → Bool} {f : α → List Bool}
    (hb : ComputableInPolyTime ea encodeBool b)
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons

private lemma toIdOut {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    ComputableInPolyTime ea (id : List βΓ → List βΓ) (eb ∘ f) := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩

private lemma ofIdOut {f : α → β}
    (hf : ComputableInPolyTime ea (id : List βΓ → List βΓ) (eb ∘ f)) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩

end CombHelpers

/-- Canonical sign-magnitude binary encoding of an integer `z : ℤ`: `[]` for `0`, and
`decide (z < 0) :: encodeBinaryNat z.natAbs` for `z ≠ 0`. -/
def encodeSignedBinaryInt (z : ℤ) : List Bool :=
  if z = 0 then [] else decide (z < 0) :: encodeBinaryNat z.natAbs

/-- Definitional unfolding of `Computability.encodeSignedBinaryInt`. -/
lemma encodeSignedBinaryInt_def (z : ℤ) :
    encodeSignedBinaryInt z = if z = 0 then [] else decide (z < 0) :: encodeBinaryNat z.natAbs :=
      rfl

/-- The canonical signed binary encoding of `0 : ℤ` is the empty bit list `[]`. -/
@[simp, grind =]
lemma encodeSignedBinaryInt_zero : encodeSignedBinaryInt 0 = [] := by simp [encodeSignedBinaryInt]

/-- `encodeSignedBinaryInt` is injective on `ℤ`. -/
theorem encodeSignedBinaryInt_injective : Function.Injective encodeSignedBinaryInt := by
  intro z₁ z₂ h
  by_cases hz₁ : z₁ = 0 <;> by_cases hz₂ : z₂ = 0
  · subst hz₁; subst hz₂; rfl
  · simp [encodeSignedBinaryInt_def, hz₁, hz₂] at h
  · simp [encodeSignedBinaryInt_def, hz₁, hz₂] at h
  · simp only [encodeSignedBinaryInt_def, hz₁, hz₂, ↓reduceIte, List.cons.injEq,
    decide_eq_decide] at h
    have habs : z₁.natAbs = z₂.natAbs := encodeBinaryNat_injective h.2
    omega

/-- Logarithmic bit-length bound `(encodeSignedBinaryInt z).length ≤ Nat.log 2 z.natAbs + 2`. -/
theorem length_encodeSignedBinaryInt_le (z : ℤ) :
    (encodeSignedBinaryInt z).length ≤ Nat.log 2 z.natAbs + 2 := by
  by_cases hz : z = 0
  · subst hz; simp
  · simp only [encodeSignedBinaryInt_def, hz, ↓reduceIte, List.length_cons]
    have := length_encodeBinaryNat_le z.natAbs
    omega

private def mkSignedInt (neg : Bool) (mag : ℕ) : ℤ :=
  if mag = 0 then 0 else if neg then -(mag : ℤ) else (mag : ℤ)

private lemma encodeSignedBinaryInt_mkSignedInt (neg : Bool) (mag : ℕ) :
    encodeSignedBinaryInt (mkSignedInt neg mag) =
      if mag = 0 then [] else neg :: encodeBinaryNat mag := by
  by_cases hm : mag = 0
  · subst hm; simp [mkSignedInt]
  · cases neg
    · have hpos : (0 : ℤ) < (mag : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hlt : ¬ ((mag : ℤ) < 0) := by omega
      simp [mkSignedInt, hm, encodeSignedBinaryInt_def, hlt]
    · have hpos : (0 : ℤ) < (mag : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hne : (-(mag : ℤ)) ≠ 0 := by linarith
      simp [mkSignedInt, hm, encodeSignedBinaryInt_def, hne, Nat.pos_of_ne_zero hm]

private lemma computableInPolyTime_mkSignedInt :
    ComputableInPolyTime (encodeProdList encodeBool encodeBinaryNat) encodeSignedBinaryInt
      (fun p : Bool × ℕ ↦ mkSignedInt p.1 p.2) := by
  let enc := encodeProdList encodeBool encodeBinaryNat
  have hzero : ComputableInPolyTime enc encodeBool (fun p : Bool × ℕ ↦ decide (p.2 = 0)) :=
    ((psnd (ea := encodeBool) (eb := encodeBinaryNat)).prodMk (pconst 0)).comp
      computableInPolyTime_eq_nat_binary
  have hnonempty : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : Bool × ℕ ↦ p.1 :: encodeBinaryNat p.2) :=
    pcons (pfst (ea := encodeBool) (eb := encodeBinaryNat))
      (toIdOut (psnd (ea := encodeBool) (eb := encodeBinaryNat)))
  refine ofIdOut ((ComputableInPolyTime.ite hzero (pconst []) hnonempty).of_eq fun ⟨neg, mag⟩ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [encodeSignedBinaryInt_mkSignedInt]
  by_cases hm : mag = 0 <;> simp [hm]

private lemma computableInPolyTime_isNeg_int :
    ComputableInPolyTime encodeSignedBinaryInt encodeBool (fun z : ℤ ↦ decide (z < 0)) := by
  have hhead : ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun L : List Bool ↦ L.headD false) := computableInPolyTime_list_headD
  rcases computableInPolyTime_iff.mp hhead with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun z ↦ ?_ }⟩
  have heq : (encodeSignedBinaryInt z).headD false = decide (z < 0) := by
    by_cases hz : z = 0
    · subst hz; simp
    · simp [encodeSignedBinaryInt_def, hz]
  have hout := M.outputsFun (encodeSignedBinaryInt z)
  rwa [heq] at hout

private lemma int_eq_natCast_or_neg_succ (z : ℤ) :
    (∃ a : ℕ, z = (a : ℤ)) ∨ (∃ a : ℕ, z = -(↑(a + 1) : ℤ)) := by
  rcases z with a | a
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr ⟨a, Int.negSucc_eq a⟩

/-- Canonical embedding `n ↦
  (n : ℤ)` from `encodeBinaryNat` to `encodeSignedBinaryInt` is computable
in polynomial time. -/
theorem computableInPolyTime_natCast_int :
    ComputableInPolyTime encodeBinaryNat encodeSignedBinaryInt (fun n : ℕ ↦ (n : ℤ)) :=
  (((pconst false).prodMk (pid (ea := encodeBinaryNat))).comp
    computableInPolyTime_mkSignedInt).of_eq fun n ↦ by
      cases n <;> simp [mkSignedInt]

/-- Integer magnitude `Int.natAbs : ℤ → ℕ` from `encodeSignedBinaryInt` to `encodeBinaryNat` is
computable in polynomial time. -/
theorem computableInPolyTime_natAbs_int :
    ComputableInPolyTime encodeSignedBinaryInt encodeBinaryNat Int.natAbs := by
  have htail : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      List.tail := computableInPolyTime_list_tail
  rcases computableInPolyTime_iff.mp htail with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun z ↦ ?_ }⟩
  have heq : (encodeSignedBinaryInt z).tail = encodeBinaryNat z.natAbs := by
    by_cases hz : z = 0
    · subst hz; simp
    · simp [encodeSignedBinaryInt_def, hz]
  have hout := M.outputsFun (encodeSignedBinaryInt z)
  rwa [heq] at hout

/-- Truncating cast `Int.toNat :
  ℤ → ℕ` from `encodeSignedBinaryInt` to `encodeBinaryNat` is computable
in polynomial time. -/
theorem computableInPolyTime_toNat_int :
    ComputableInPolyTime encodeSignedBinaryInt encodeBinaryNat Int.toNat :=
  (ComputableInPolyTime.ite computableInPolyTime_isNeg_int (pconst 0)
    computableInPolyTime_natAbs_int).of_eq fun z ↦ by
      by_cases hz : z < 0
      · simp [hz, Int.toNat_of_nonpos (le_of_lt hz)]
      · simp [hz]; omega

/-- Integer negation `z ↦ -z` under `encodeSignedBinaryInt` is computable in polynomial time. -/
theorem computableInPolyTime_neg_int :
    ComputableInPolyTime encodeSignedBinaryInt encodeSignedBinaryInt (- ·) :=
  ((computableInPolyTime_isNeg_int.not.prodMk computableInPolyTime_natAbs_int).comp
    computableInPolyTime_mkSignedInt).of_eq fun z ↦ by
      dsimp only [Function.comp_apply, mkSignedInt]
      by_cases hz : z = 0
      · subst hz; simp
      · have hne : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
        by_cases hneg : z < 0 <;> simp [hne, hneg] <;> omega

private abbrev encIntPair := encodeProdList encodeSignedBinaryInt encodeSignedBinaryInt

private lemma computableInPolyTime_fstIsNeg :
    ComputableInPolyTime encIntPair encodeBool (fun p : ℤ × ℤ ↦ decide (p.1 < 0)) :=
  (pfst (ea := encodeSignedBinaryInt) (eb :=
    encodeSignedBinaryInt)).comp computableInPolyTime_isNeg_int

private lemma computableInPolyTime_sndIsNeg :
    ComputableInPolyTime encIntPair encodeBool (fun p : ℤ × ℤ ↦ decide (p.2 < 0)) :=
  (psnd (ea := encodeSignedBinaryInt) (eb :=
    encodeSignedBinaryInt)).comp computableInPolyTime_isNeg_int

private lemma computableInPolyTime_fstNatAbs :
    ComputableInPolyTime encIntPair encodeBinaryNat (fun p : ℤ × ℤ ↦ p.1.natAbs) :=
  (pfst (ea := encodeSignedBinaryInt) (eb :=
    encodeSignedBinaryInt)).comp computableInPolyTime_natAbs_int

private lemma computableInPolyTime_sndNatAbs :
    ComputableInPolyTime encIntPair encodeBinaryNat (fun p : ℤ × ℤ ↦ p.2.natAbs) :=
  (psnd (ea := encodeSignedBinaryInt) (eb :=
    encodeSignedBinaryInt)).comp computableInPolyTime_natAbs_int

/-- Signed integer addition `(x,
  y) ↦ x + y` under `encodeSignedBinaryInt` is computable in polynomial
time. -/
theorem computableInPolyTime_add_int :
    ComputableInPolyTime (encodeProdList encodeSignedBinaryInt encodeSignedBinaryInt)
      encodeSignedBinaryInt
      (fun p : ℤ × ℤ ↦ p.1 + p.2) := by
  let enc := encIntPair
  have hxNeg := computableInPolyTime_fstIsNeg
  have hyNeg := computableInPolyTime_sndIsNeg
  have hxAbs := computableInPolyTime_fstNatAbs
  have hyAbs := computableInPolyTime_sndNatAbs
  have hsame : ComputableInPolyTime enc encodeSignedBinaryInt
      (fun p : ℤ × ℤ ↦ mkSignedInt (decide (p.1 < 0)) (p.1.natAbs + p.2.natAbs)) :=
    (hxNeg.prodMk ((hxAbs.prodMk hyAbs).comp computableInPolyTime_add_nat_binary)).comp
      computableInPolyTime_mkSignedInt
  have hdiff1 : ComputableInPolyTime enc encodeSignedBinaryInt
      (fun p : ℤ × ℤ ↦ mkSignedInt (decide (p.1 < 0)) (p.1.natAbs - p.2.natAbs)) :=
    (hxNeg.prodMk ((hxAbs.prodMk hyAbs).comp computableInPolyTime_sub_nat_binary)).comp
      computableInPolyTime_mkSignedInt
  have hdiff2 : ComputableInPolyTime enc encodeSignedBinaryInt
      (fun p : ℤ × ℤ ↦ mkSignedInt (decide (p.2 < 0)) (p.2.natAbs - p.1.natAbs)) :=
    (hyNeg.prodMk ((hyAbs.prodMk hxAbs).comp computableInPolyTime_sub_nat_binary)).comp
      computableInPolyTime_mkSignedInt
  have hdiff := ComputableInPolyTime.ite
    ((hyAbs.prodMk hxAbs).comp computableInPolyTime_le_nat_binary) hdiff1 hdiff2
  refine (ComputableInPolyTime.ite (hxNeg.beq_bool hyNeg) hsame hdiff).of_eq fun ⟨x, y⟩ ↦ ?_
  dsimp only [Function.comp_apply, mkSignedInt]
  rcases int_eq_natCast_or_neg_succ x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases int_eq_natCast_or_neg_succ y with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have hx0 : decide ((a : ℤ) < 0) = false := decide_eq_false (by omega)
    have hy0 : decide ((b : ℤ) < 0) = false := decide_eq_false (by omega)
    simp only [hx0, hy0, Int.natAbs_natCast, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
    by_cases hab : a + b = 0 <;> simp [hab] <;> omega
  · have hx0 : decide ((a : ℤ) < 0) = false := decide_eq_false (by omega)
    have hy0 : decide (-(↑(b + 1) : ℤ) < 0) = true := decide_eq_true (by omega)
    simp only [hx0, hy0, Int.natAbs_natCast, Int.natAbs_neg, Bool.false_eq_true, ↓reduceIte]
    by_cases hle : b + 1 ≤ a
    · simp only [hle, decide_true, ↓reduceIte]
      by_cases hsub : a - (b + 1) = 0 <;> simp [hsub] <;> omega
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hsub : b + 1 - a = 0 <;> simp [hsub] <;> omega
  · have hx0 : decide (-(↑(a + 1) : ℤ) < 0) = true := decide_eq_true (by omega)
    have hy0 : decide ((b : ℤ) < 0) = false := decide_eq_false (by omega)
    simp only [hx0, hy0, Int.natAbs_neg, Int.natAbs_natCast, Bool.false_eq_true, ↓reduceIte]
    by_cases hle : b ≤ a + 1
    · simp only [hle, decide_true, ↓reduceIte]
      by_cases hsub : a + 1 - b = 0 <;> simp [hsub] <;> omega
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hsub : b - (a + 1) = 0 <;> simp [hsub] <;> omega
  · have hx0 : decide (-(↑(a + 1) : ℤ) < 0) = true := decide_eq_true (by omega)
    have hy0 : decide (-(↑(b + 1) : ℤ) < 0) = true := decide_eq_true (by omega)
    simp only [hx0, hy0, Int.natAbs_neg, Int.natAbs_natCast, beq_self_eq_true, ↓reduceIte]
    simp; ring

/-- Signed integer subtraction `(x, y) ↦ x - y` under `encodeSignedBinaryInt` is computable in
polynomial time. -/
theorem computableInPolyTime_sub_int :
    ComputableInPolyTime (encodeProdList encodeSignedBinaryInt encodeSignedBinaryInt)
      encodeSignedBinaryInt
      (fun p : ℤ × ℤ ↦ p.1 - p.2) :=
  (((pfst (ea := encodeSignedBinaryInt) (eb := encodeSignedBinaryInt)).prodMk
    ((psnd (ea := encodeSignedBinaryInt) (eb := encodeSignedBinaryInt)).comp
      computableInPolyTime_neg_int)).comp computableInPolyTime_add_int).of_eq
    fun ⟨x, y⟩ ↦ sub_eq_add_neg x y

/-- Signed integer multiplication `(x, y) ↦ x * y` under `encodeSignedBinaryInt` is computable in
polynomial time. -/
theorem computableInPolyTime_mul_int :
    ComputableInPolyTime (encodeProdList encodeSignedBinaryInt encodeSignedBinaryInt)
      encodeSignedBinaryInt
      (fun p : ℤ × ℤ ↦ p.1 * p.2) := by
  have hxNeg := computableInPolyTime_fstIsNeg
  have hyNeg := computableInPolyTime_sndIsNeg
  have hxAbs := computableInPolyTime_fstNatAbs
  have hyAbs := computableInPolyTime_sndNatAbs
  refine (((hxNeg.beq_bool hyNeg).not.prodMk
    ((hxAbs.prodMk hyAbs).comp computableInPolyTime_mul_nat_binary)).comp
    computableInPolyTime_mkSignedInt).of_eq fun ⟨x, y⟩ ↦ ?_
  dsimp only [Function.comp_apply, mkSignedInt]
  rcases int_eq_natCast_or_neg_succ x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases int_eq_natCast_or_neg_succ y with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have hx0 : decide ((a : ℤ) < 0) = false := decide_eq_false (by omega)
    have hy0 : decide ((b : ℤ) < 0) = false := decide_eq_false (by omega)
    simp only [hx0, hy0, Int.natAbs_natCast, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    by_cases hmul : a * b = 0
    · rcases Nat.mul_eq_zero.mp hmul with rfl | rfl <;> simp
    · simp [hmul]
  · have hx0 : decide ((a : ℤ) < 0) = false := decide_eq_false (by omega)
    have hy0 : decide (-(↑(b + 1) : ℤ) < 0) = true := decide_eq_true (by omega)
    simp only [hx0, hy0, Int.natAbs_natCast, Int.natAbs_neg]
    by_cases ha : a = 0
    · subst ha; simp
    · have hmul : a * (b + 1) ≠ 0 := Nat.mul_ne_zero ha (by omega)
      simp [hmul]; ring
  · have hx0 : decide (-(↑(a + 1) : ℤ) < 0) = true := decide_eq_true (by omega)
    have hy0 : decide ((b : ℤ) < 0) = false := decide_eq_false (by omega)
    simp only [hx0, hy0, Int.natAbs_neg, Int.natAbs_natCast]
    by_cases hb : b = 0
    · subst hb; simp
    · have hmul : (a + 1) * b ≠ 0 := Nat.mul_ne_zero (by omega) hb
      simp [hmul]; ring
  · have hx0 : decide (-(↑(a + 1) : ℤ) < 0) = true := decide_eq_true (by omega)
    have hy0 : decide (-(↑(b + 1) : ℤ) < 0) = true := decide_eq_true (by omega)
    simp only [hx0, hy0, Int.natAbs_neg, Int.natAbs_natCast, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    have hmul : (a + 1) * (b + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    simp [hmul]; ring

/-- Signed Euclidean integer division `(x,
  y) ↦ x / y` under `encodeSignedBinaryInt` is computable in
polynomial time. -/
theorem computableInPolyTime_ediv_int :
    ComputableInPolyTime (encodeProdList encodeSignedBinaryInt encodeSignedBinaryInt)
      encodeSignedBinaryInt
      (fun p : ℤ × ℤ ↦ p.1 / p.2) := by
  let enc := encIntPair
  have hxNeg := computableInPolyTime_fstIsNeg
  have hyNeg := computableInPolyTime_sndIsNeg
  have hxAbs := computableInPolyTime_fstNatAbs
  have hyAbs := computableInPolyTime_sndNatAbs
  have hq : ComputableInPolyTime enc encodeBinaryNat (fun p : ℤ × ℤ ↦ p.1.natAbs / p.2.natAbs) :=
    (hxAbs.prodMk hyAbs).comp computableInPolyTime_div_nat_binary
  have hr : ComputableInPolyTime enc encodeBinaryNat (fun p : ℤ × ℤ ↦ p.1.natAbs % p.2.natAbs) :=
    (hxAbs.prodMk hyAbs).comp computableInPolyTime_mod_nat_binary
  have hy0 : ComputableInPolyTime enc encodeBool (fun p : ℤ × ℤ ↦ decide (p.2.natAbs = 0)) :=
    (hyAbs.prodMk (pconst 0)).comp computableInPolyTime_eq_nat_binary
  have hr0 : ComputableInPolyTime enc encodeBool
      (fun p : ℤ × ℤ ↦ decide (p.1.natAbs % p.2.natAbs = 0)) :=
    (hr.prodMk (pconst 0)).comp computableInPolyTime_eq_nat_binary
  have hmag : ComputableInPolyTime enc encodeBinaryNat
      (fun p : ℤ × ℤ ↦
        if decide (p.1 < 0) && !(decide (p.1.natAbs % p.2.natAbs = 0)) then
          p.1.natAbs / p.2.natAbs + 1
        else p.1.natAbs / p.2.natAbs) :=
    ComputableInPolyTime.ite (hxNeg.and hr0.not) (hq.comp computableInPolyTime_succ_nat_binary) hq
  have hnonzero : ComputableInPolyTime enc encodeSignedBinaryInt
      (fun p : ℤ × ℤ ↦
        mkSignedInt ((decide (p.1 < 0)) != (decide (p.2 < 0)))
          (if decide (p.1 < 0) && !(decide (p.1.natAbs % p.2.natAbs = 0)) then
            p.1.natAbs / p.2.natAbs + 1
          else p.1.natAbs / p.2.natAbs)) :=
    ((hxNeg.beq_bool hyNeg).not.prodMk hmag).comp computableInPolyTime_mkSignedInt
  refine (ComputableInPolyTime.ite hy0 (pconst 0) hnonzero).of_eq fun ⟨x, y⟩ ↦ ?_
  dsimp only [Function.comp_apply, mkSignedInt]
  have hdiv_succ : ∀ a b : ℕ,
      (if (!decide ((a + 1) % (b + 1) = 0)) = true then (a + 1) / (b + 1) + 1
        else (a + 1) / (b + 1)) = a / (b + 1) + 1 := fun a b ↦ by
    have hdm : (b + 1) * (a / (b + 1)) + a % (b + 1) = a := Nat.div_add_mod a (b + 1)
    have hrem : a % (b + 1) < b + 1 := Nat.mod_lt a (Nat.succ_pos b)
    by_cases htop : a % (b + 1) = b
    · have ha1 : a + 1 = (b + 1) * (a / (b + 1) + 1) := by linarith
      have hm0 : (a + 1) % (b + 1) = 0 := by rw [ha1, Nat.mul_mod_right]
      have hd0 : (a + 1) / (b + 1) = a / (b + 1) + 1 := by
        rw [ha1, Nat.mul_div_cancel_left _ (Nat.succ_pos b)]
      simp [hm0, hd0]
    · have ha1 : a + 1 = (b + 1) * (a / (b + 1)) + (a % (b + 1) + 1) := by linarith
      have hrem1 : a % (b + 1) + 1 < b + 1 := by omega
      have hm1 : (a + 1) % (b + 1) = a % (b + 1) + 1 := by
        rw [ha1, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem1]
      have hd1 : (a + 1) / (b + 1) = a / (b + 1) := by
        rw [ha1, Nat.mul_add_div (Nat.succ_pos b), Nat.div_eq_of_lt hrem1, add_zero]
      simp [hm1, hd1]
  have hneg_ediv_pos : ∀ a b : ℕ,
      (-(↑(a + 1) : ℤ)) / (↑(b + 1) : ℤ) = -(↑(a / (b + 1) + 1) : ℤ) := fun a b ↦ by
    have hdm : (b + 1) * (a / (b + 1)) + a % (b + 1) = a := Nat.div_add_mod a (b + 1)
    have hrem : a % (b + 1) < b + 1 := Nat.mod_lt a (Nat.succ_pos b)
    have hdecomp : -(↑(a + 1) : ℤ) =
        (↑(b - a % (b + 1)) : ℤ) + (↑(b + 1) : ℤ) * (-(↑(a / (b + 1) + 1) : ℤ)) := by
      have hz : ((b + 1) * (a / (b + 1)) + a % (b + 1) : ℤ) = (a : ℤ) := by exact_mod_cast hdm
      have hsub : ((b - a % (b + 1) : ℕ) : ℤ) = (b : ℤ) - (a % (b + 1) : ℤ) :=
        Int.ofNat_sub (by omega)
      push_cast; rw [hsub]; linarith
    rw [hdecomp, Int.add_mul_ediv_left _ _ (by omega : (↑(b + 1) : ℤ) ≠ 0),
      Int.ediv_eq_zero_of_lt (by positivity)
        (by exact_mod_cast (by omega : b - a % (b + 1) < b + 1)),
      zero_add]
  rcases int_eq_natCast_or_neg_succ x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases int_eq_natCast_or_neg_succ y with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · by_cases hb : b = 0
    · subst hb; simp
    · have hx0 : decide ((a : ℤ) < 0) = false := decide_eq_false (by omega)
      have hy0 : decide ((b : ℤ) < 0) = false := decide_eq_false (by omega)
      have hyAbs0 : decide ((b : ℤ).natAbs = 0) = false := by
        rw [Int.natAbs_natCast]; exact decide_eq_false hb
      rw [hyAbs0, hx0, hy0, Int.natAbs_natCast, Int.natAbs_natCast, Int.ofNat_ediv_ofNat]
      change (if a / b = 0 then (0 : ℤ) else ↑(a / b)) = ↑(a / b)
      by_cases hq : a / b = 0 <;> simp [hq]
  · have hx0 : decide ((a : ℤ) < 0) = false := decide_eq_false (by omega)
    have hy0 : decide (-(↑(b + 1) : ℤ) < 0) = true := decide_eq_true (by omega)
    have hyAbs0 : decide ((-(↑(b + 1) : ℤ)).natAbs = 0) = false := by
      rw [Int.natAbs_neg, Int.natAbs_natCast]; exact decide_eq_false (by omega)
    rw [hyAbs0, hx0, hy0, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_natCast,
      Int.ediv_neg, Int.ofNat_ediv_ofNat]
    change (if a / (b + 1) = 0 then (0 : ℤ) else -↑(a / (b + 1))) = -↑(a / (b + 1))
    by_cases hq : a / (b + 1) = 0 <;> simp [hq]
  · by_cases hb : b = 0
    · subst hb; simp
    · obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
      have hx0 : decide (-(↑(a + 1) : ℤ) < 0) = true := decide_eq_true (by omega)
      have hy0 : decide ((↑(b' + 1) : ℤ) < 0) = false := decide_eq_false (by omega)
      have hyAbs0 : decide (((↑(b' + 1) : ℤ)).natAbs = 0) = false := by
        rw [Int.natAbs_natCast]; exact decide_eq_false (by omega)
      rw [hyAbs0, hx0, hy0, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast, hneg_ediv_pos]
      change (if (if (!decide ((a + 1) % (b' + 1) = 0)) = true then (a + 1) / (b' + 1) + 1
          else (a + 1) / (b' + 1)) = 0 then (0 : ℤ)
        else -↑(if (!decide ((a + 1) % (b' + 1) = 0)) = true then (a + 1) / (b' + 1) + 1
          else (a + 1) / (b' + 1))) = -↑(a / (b' + 1) + 1)
      rw [hdiv_succ]; simp
  · have hx0 : decide (-(↑(a + 1) : ℤ) < 0) = true := decide_eq_true (by omega)
    have hy0 : decide (-(↑(b + 1) : ℤ) < 0) = true := decide_eq_true (by omega)
    have hyAbs0 : decide ((-(↑(b + 1) : ℤ)).natAbs = 0) = false := by
      rw [Int.natAbs_neg, Int.natAbs_natCast]; exact decide_eq_false (by omega)
    rw [hyAbs0, hx0, hy0, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_natCast,
      Int.ediv_neg, hneg_ediv_pos, neg_neg]
    change (if (if (!decide ((a + 1) % (b + 1) = 0)) = true then (a + 1) / (b + 1) + 1
        else (a + 1) / (b + 1)) = 0 then (0 : ℤ)
      else ↑(if (!decide ((a + 1) % (b + 1) = 0)) = true then (a + 1) / (b + 1) + 1
        else (a + 1) / (b + 1))) = ↑(a / (b + 1) + 1)
    rw [hdiv_succ]; simp

/-- Signed integer less-or-equal comparison `(x,
  y) ↦ decide (x ≤ y)` under `encodeSignedBinaryInt` is
computable in polynomial time. -/
theorem computableInPolyTime_le_int :
    ComputableInPolyTime (encodeProdList encodeSignedBinaryInt encodeSignedBinaryInt) encodeBool
      (fun p : ℤ × ℤ ↦ decide (p.1 ≤ p.2)) := by
  have hxNeg := computableInPolyTime_fstIsNeg
  have hyNeg := computableInPolyTime_sndIsNeg
  have hxAbs := computableInPolyTime_fstNatAbs
  have hyAbs := computableInPolyTime_sndNatAbs
  have hnegBranch := ComputableInPolyTime.ite hyNeg
    ((hyAbs.prodMk hxAbs).comp computableInPolyTime_le_nat_binary) (pconst true)
  have hposBranch := ComputableInPolyTime.ite hyNeg
    (pconst false) ((hxAbs.prodMk hyAbs).comp computableInPolyTime_le_nat_binary)
  refine (ComputableInPolyTime.ite hxNeg hnegBranch hposBranch).of_eq fun ⟨x, y⟩ ↦ ?_
  by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> simp [hx, hy] <;> omega

/-- Signed integer strict less-than comparison `(x,
  y) ↦ decide (x < y)` under `encodeSignedBinaryInt`
is computable in polynomial time. -/
theorem computableInPolyTime_lt_int :
    ComputableInPolyTime (encodeProdList encodeSignedBinaryInt encodeSignedBinaryInt) encodeBool
      (fun p : ℤ × ℤ ↦ decide (p.1 < p.2)) :=
  ((((psnd (ea := encodeSignedBinaryInt) (eb := encodeSignedBinaryInt)).prodMk
      (pfst (ea := encodeSignedBinaryInt) (eb := encodeSignedBinaryInt))).comp
    computableInPolyTime_le_int).not).of_eq fun ⟨x, y⟩ ↦ by
      by_cases h : x < y
      · simp [h]
      · simp [h]; omega

/-- Nearest-integer dyadic rounding `roundDivPow2 z k := (2 * z + 2 ^ k) / 2 ^ (k + 1)`
(rounding half-integers upward). -/
def roundDivPow2 (z : ℤ) (k : ℕ) : ℤ :=
  (2 * z + 2 ^ k) / (2 ^ (k + 1) : ℤ)

/-- Definitional unfolding of `Computability.roundDivPow2`. -/
lemma roundDivPow2_def (z : ℤ) (k : ℕ) :
    roundDivPow2 z k = (2 * z + 2 ^ k) / (2 ^ (k + 1) : ℤ) := rfl

/-- Approximation error bound `|(z : ℝ) / 2 ^ k - roundDivPow2 z k| ≤ 1 / 2`. -/
theorem abs_sub_roundDivPow2_le (z : ℤ) (k : ℕ) :
    |(z : ℝ) / (2 : ℝ) ^ k - (roundDivPow2 z k : ℝ)| ≤ (1 / 2 : ℝ) := by
  dsimp only [roundDivPow2]
  set D : ℤ := (2 : ℤ) ^ (k + 1)
  have hDpos : (0 : ℤ) < D := pow_pos (by decide) (k + 1)
  have hDne : D ≠ 0 := ne_of_gt hDpos
  set q : ℤ := (2 * z + 2 ^ k) / D
  set r : ℤ := (2 * z + 2 ^ k) % D
  have hdm : D * q + r = 2 * z + 2 ^ k := Int.mul_ediv_add_emod _ _
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hDne
  have hrlt : r < D := Int.emod_lt_of_pos _ hDpos
  have hD_eq : D = 2 * (2 : ℤ) ^ k := by dsimp [D]; rw [pow_succ']
  have hlo : -(2 : ℤ) ^ k ≤ 2 * z - D * q := by omega
  have hhi : 2 * z - D * q ≤ (2 : ℤ) ^ k := by omega
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k1_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hloR : -((2 : ℝ) ^ k) ≤ 2 * (z : ℝ) - 2 * (2 : ℝ) ^ k * (q : ℝ) := by
    have hcast : (((-(2 : ℤ) ^ k : ℤ) : ℝ)) ≤ (((2 * z - D * q : ℤ) : ℝ)) := by exact_mod_cast hlo
    dsimp [D] at hcast
    push_cast at hcast
    rw [pow_succ'] at hcast
    linarith
  have hhiR : 2 * (z : ℝ) - 2 * (2 : ℝ) ^ k * (q : ℝ) ≤ (2 : ℝ) ^ k := by
    have hcast : (((2 * z - D * q : ℤ) : ℝ)) ≤ ((((2 : ℤ) ^ k : ℤ) : ℝ)) := by exact_mod_cast hhi
    dsimp [D] at hcast
    push_cast at hcast
    rw [pow_succ'] at hcast
    linarith
  rw [abs_le]
  have hdiff : (z : ℝ) / (2 : ℝ) ^ k - (q : ℝ) =
      (2 * (z : ℝ) - 2 * (2 : ℝ) ^ k * (q : ℝ)) / (2 : ℝ) ^ (k + 1) := by
    rw [pow_succ']
    field_simp
  rw [hdiff]
  constructor
  · rw [le_div_iff₀ h2k1_pos, pow_succ']; linarith
  · rw [div_le_iff₀ h2k1_pos, pow_succ']; linarith

/-- Nearest-integer dyadic rounding `(z, k) ↦ roundDivPow2 z k` (with `z` in binary and `k` in
unary) is computable in polynomial time. -/
theorem computableInPolyTime_roundDivPow2 :
    ComputableInPolyTime (encodeProdList encodeSignedBinaryInt unaryUnit) encodeSignedBinaryInt
      (fun p : ℤ × ℕ ↦ roundDivPow2 p.1 p.2) := by
  let enc := encodeProdList encodeSignedBinaryInt unaryUnit
  have hz : ComputableInPolyTime enc encodeSignedBinaryInt (fun p : ℤ × ℕ ↦ p.1) :=
    pfst (ea := encodeSignedBinaryInt) (eb := unaryUnit)
  have hk : ComputableInPolyTime enc unaryUnit (fun p : ℤ × ℕ ↦ p.2) :=
    psnd (ea := encodeSignedBinaryInt) (eb := unaryUnit)
  have h2z : ComputableInPolyTime enc encodeSignedBinaryInt (fun p : ℤ × ℕ ↦ 2 * p.1) :=
    ((hz.prodMk hz).comp computableInPolyTime_add_int).of_eq fun p ↦ by
      dsimp only [Function.comp_apply]; omega
  have hpow0 : ComputableInPolyTime enc encodeSignedBinaryInt (fun p : ℤ × ℕ ↦ (2 ^ p.2 : ℤ)) :=
    ((hk.comp computableInPolyTime_two_pow_unary_to_binary).comp
      computableInPolyTime_natCast_int).of_eq fun _ ↦ by simp
  have hpow1 : ComputableInPolyTime enc encodeSignedBinaryInt (fun p : ℤ × ℕ ↦ (2 ^ (p.2 +
    1) : ℤ)) :=
    (((paddU hk (pconst 1)).comp computableInPolyTime_two_pow_unary_to_binary).comp
      computableInPolyTime_natCast_int).of_eq fun _ ↦ by simp
  exact (((h2z.prodMk hpow0).comp computableInPolyTime_add_int).prodMk hpow1).comp
    computableInPolyTime_ediv_int

end Computability
