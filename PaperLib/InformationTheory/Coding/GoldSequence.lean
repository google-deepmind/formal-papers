module

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gold Sequences, Three-Valued Cross-Correlation, and Coherence Bounds

Binary trace $m$-sequences, the Gold dictionary of cyclic shifts over finite fields of
characteristic $2$, Gold's (1967) three-valued cross-correlation theorem, existence for all
dimensions $n \ge 3$ with $4 \nmid n$, standard-basis augmentation without loss of mutual
coherence, and impossibility/sharpness bounds for excluded dimensions $n \in \{1, 2, 4\}$.

## Main declarations

* `InformationTheory.goldCorrBound`: Gold bound $t(n) = 1 + 2^{\lfloor (n + 2) / 2 \rfloor}$.
* `InformationTheory.mSeqTrace`, `InformationTheory.goldSequence`, `InformationTheory.goldFamily`,
  `InformationTheory.goldColEquiv`: binary trace $m$-sequences, the $2^n + 1$ Gold sequences, the
  unit-normalized Gold dictionary matrix, and its cyclic-shift bijection.
* `InformationTheory.goldCharSum`, `InformationTheory.goldDerivLin`,
  `InformationTheory.goldCharSum_mem_three_values`,
  `InformationTheory.goldCharSum_exists_three_values`,
  `InformationTheory.mutualCoherence_goldFamily`: Gold's three-valued cross-correlation theorem
  and exact mutual coherence $t(n) / (2^n - 1)$.
* `InformationTheory.exists_goldDictionary_of_not_four_dvd`: explicit dictionary existence via
  `GaloisField 2 n` for all $n \ge 3$ with $n \bmod 4 \ne 0$.
* `InformationTheory.mutualCoherence_fromCols_goldFamily_basis`: standard-basis augmentation to
  $2^{2n}$ columns preserving mutual coherence.
* Excluded-dimension bounds for $n \in \{1, 2\}$ and an explicit $\mathbb{F}_{16}$ `decide`
  refutation for $n = 4$ transferred to `GaloisField 2 4`.

All results are proved under standard Lean axioms, corresponding 1-to-1.

## References

* Madhusudan Kumar Sinha, Arun Pachai Kannu, *Generalized Sparse Regression Codes for Short
  Block Lengths*, arXiv:2303.13860 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace InformationTheory

/-! ### Section 1: The Gold Correlation Bound `t(n)` -/

section GoldCorrBound

/-- The Gold cross-correlation magnitude bound `t(n) = 1 + 2^((n+2)/2)` for even `n` and
`1 + 2^((n+1)/2)` for odd `n`. -/
def goldCorrBound (n : ℕ) : ℕ :=
  1 + 2 ^ (if Even n then (n + 2) / 2 else (n + 1) / 2)

/-- Definitional expansion of `InformationTheory.goldCorrBound`. -/
theorem goldCorrBound_def (n : ℕ) :
    goldCorrBound n = 1 + 2 ^ (if Even n then (n + 2) / 2 else (n + 1) / 2) := rfl

/-- Evaluation of `goldCorrBound` for even `n`. -/
@[simp] theorem goldCorrBound_of_even {n : ℕ} (hn : Even n) :
    goldCorrBound n = 1 + 2 ^ ((n + 2) / 2) := by simp [goldCorrBound_def, hn]

/-- Evaluation of `goldCorrBound` for odd `n`. -/
@[simp] theorem goldCorrBound_of_odd {n : ℕ} (hn : Odd n) :
    goldCorrBound n = 1 + 2 ^ ((n + 1) / 2) := by
  simp [goldCorrBound_def, Nat.not_even_iff_odd.mpr hn]

/-- For every `n : ℕ`, `3 ≤ goldCorrBound n`. -/
theorem three_le_goldCorrBound (n : ℕ) : 3 ≤ goldCorrBound n := by
  rw [goldCorrBound_def]; split_ifs with h
  · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ (n + 2) / 2); omega
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp h
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ (2 * m + 1 + 1) / 2); omega

/-- For `3 ≤ n`, `5 ≤ goldCorrBound n`. -/
theorem five_le_goldCorrBound {n : ℕ} (hn : 3 ≤ n) : 5 ≤ goldCorrBound n := by
  rw [goldCorrBound_def]; split_ifs with h
  · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ (n + 2) / 2); omega
  · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ (n + 1) / 2); omega

/-- Strict inequality `1 / √(2^n - 1) < goldCorrBound n / (2^n - 1)` for all `1 ≤ n`. -/
theorem inv_sqrt_lt_goldCorrBound_div {n : ℕ} (hn : 1 ≤ n) :
    1 / Real.sqrt (2 ^ n - 1 : ℕ) < (goldCorrBound n : ℝ) / (2 ^ n - 1 : ℕ) := by
  have h2n : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hNpos : (0 : ℝ) < (2 ^ n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (2 ^ n - 1 : ℕ) := Real.sqrt_pos.mpr hNpos
  let m := if Even n then (n + 2) / 2 else (n + 1) / 2
  have hm : n + 1 ≤ 2 * m := by
    dsimp [m]; split_ifs with h
    · omega
    · obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp h; omega
  have hlt_nat : 2 ^ n - 1 < goldCorrBound n ^ 2 := by
    rw [show goldCorrBound n = 1 + 2 ^ m from rfl]
    calc 2 ^ n - 1 < 2 ^ n := Nat.sub_lt (Nat.pow_pos (by decide)) one_pos
      _ < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)
      _ ≤ (2 ^ m) ^ 2 := by
        rw [← pow_mul, mul_comm m 2]; exact Nat.pow_le_pow_right (by decide) hm
      _ < (1 + 2 ^ m) ^ 2 := by nlinarith [Nat.one_le_pow m 2 (by decide)]
  have hgb_pos : (0 : ℝ) < goldCorrBound n :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (three_le_goldCorrBound n))
  have hsqrt_lt : Real.sqrt (2 ^ n - 1 : ℕ) < (goldCorrBound n : ℝ) :=
    (Real.sqrt_lt' hgb_pos).mpr (by exact_mod_cast hlt_nat)
  rw [show 1 / Real.sqrt (2 ^ n - 1 : ℕ) = Real.sqrt (2 ^ n - 1 : ℕ) / (2 ^ n - 1 : ℕ) by
    rw [div_eq_div_iff hsqrt_pos.ne' hNpos.ne', one_mul, Real.mul_self_sqrt hNpos.le]]
  exact div_lt_div_of_pos_right hsqrt_lt hNpos

/-- Non-strict inequality `1 / √(2^n - 1) ≤ goldCorrBound n / (2^n - 1)` for all `1 ≤ n`. -/
theorem inv_sqrt_le_goldCorrBound_div {n : ℕ} (hn : 1 ≤ n) :
    1 / Real.sqrt (2 ^ n - 1 : ℕ) ≤ (goldCorrBound n : ℝ) / (2 ^ n - 1 : ℕ) :=
  (inv_sqrt_lt_goldCorrBound_div hn).le

end GoldCorrBound

/-! ### Section 2: Binary Trace `m`-Sequences and the Gold Dictionary -/

section GoldDictionary

private def zmodTwoSign (c : ZMod 2) : ℤ := if c = 0 then 1 else -1

private lemma zmodTwoSign_add (a b : ZMod 2) :
    zmodTwoSign (a + b) = zmodTwoSign a * zmodTwoSign b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma coe_zmodTwoSign (c : ZMod 2) :
    (zmodTwoSign c : ℝ) = if c = 0 then 1 else -1 := by fin_cases c <;> simp [zmodTwoSign]

private lemma zmodTwoSign_mul_real (u v : ZMod 2) :
    (if u = 0 then (1 : ℝ) else -1) * (if v = 0 then (1 : ℝ) else -1) =
      if u + v = 0 then 1 else -1 := by
  rw [← coe_zmodTwoSign, ← coe_zmodTwoSign, ← Int.cast_mul, ← zmodTwoSign_add, coe_zmodTwoSign]

private lemma pow_mod_card_sub_one {F : Type*} [Field F] [Fintype F] {α : F} (hα : α ≠ 0)
    (m : ℕ) : α ^ m = α ^ (m % (Fintype.card F - 1)) := by
  conv_lhs => rw [← Nat.div_add_mod m (Fintype.card F - 1)]
  rw [pow_add, pow_mul, FiniteField.pow_card_sub_one_eq_one α hα, one_pow, one_mul]

/-- Every finite field `F` satisfies `NeZero (Fintype.card F - 1)`. -/
theorem neZero_card_sub_one (F : Type*) [Field F] [Fintype F] : NeZero (Fintype.card F - 1) :=
  ⟨Nat.sub_ne_zero_of_lt Fintype.one_lt_card⟩

/-- Every finite field `F` possesses a primitive element `α` generating `Fˣ`. -/
theorem exists_isPrimitiveRoot_card_sub_one (F : Type*) [Field F] [Fintype F] :
    ∃ α : F, IsPrimitiveRoot α (Fintype.card F - 1) := by
  classical
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  exact ⟨(u : F), IsPrimitiveRoot.coe_units_iff.mpr <|
    (by rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
      Fintype.card_units] : orderOf u = Fintype.card F - 1) ▸ IsPrimitiveRoot.orderOf u⟩

section MSeq
variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- Binary trace `m`-sequence `(-1)^{Tr(c * α^t)}` over a field `F` of characteristic `2`. -/
noncomputable def mSeqTrace (α c : F) (t : ℕ) : ℝ :=
  if Algebra.trace (ZMod 2) F (c * α ^ t) = 0 then 1 else -1

/-- Definitional equation for `InformationTheory.mSeqTrace`. -/
theorem mSeqTrace_def (α c : F) (t : ℕ) :
    mSeqTrace α c t = if Algebra.trace (ZMod 2) F (c * α ^ t) = 0 then 1 else -1 := rfl

/-- Squaring `mSeqTrace` always yields `1`. -/
@[simp] theorem mSeqTrace_sq (α c : F) (t : ℕ) : mSeqTrace α c t ^ 2 = 1 := by
  rw [mSeqTrace_def]; split_ifs <;> norm_num

/-- Absolute value of `mSeqTrace` is always `1`. -/
@[simp] theorem abs_mSeqTrace (α c : F) (t : ℕ) : |mSeqTrace α c t| = 1 := by
  rw [mSeqTrace_def]; split_ifs <;> norm_num

/-- Decimating `mSeqTrace α 1` by `d` is `mSeqTrace (α ^ d) 1`. -/
@[simp] theorem mSeqTrace_pow_one (α : F) (d t : ℕ) :
    mSeqTrace (α ^ d) 1 t = mSeqTrace α 1 (d * t) := by simp [mSeqTrace_def, pow_mul]

/-- Product of two `mSeqTrace` values in characteristic `2` adds their trace arguments. -/
theorem mSeqTrace_mul_mSeqTrace (α c₁ c₂ : F) (t : ℕ) :
    mSeqTrace α c₁ t * mSeqTrace α c₂ t = mSeqTrace α (c₁ + c₂) t := by
  rw [mSeqTrace_def, mSeqTrace_def, mSeqTrace_def, add_mul, map_add]
  exact zmodTwoSign_mul_real _ _

end MSeq

variable {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]

/-- Periodicity of `mSeqTrace` when `α ≠ 0`. -/
theorem mSeqTrace_add_period {α : F} (hα : α ≠ 0) (c : F) (t : ℕ) :
    mSeqTrace α c (t + (Fintype.card F - 1)) = mSeqTrace α c t := by
  simp only [mSeqTrace_def, pow_add, FiniteField.pow_card_sub_one_eq_one α hα, mul_one]

/-- Periodicity modulo `Fintype.card F - 1` of `mSeqTrace` when `α ≠ 0`. -/
theorem mSeqTrace_mod_period {α : F} (hα : α ≠ 0) (c : F) (t : ℕ) :
    mSeqTrace α c (t % (Fintype.card F - 1)) = mSeqTrace α c t := by
  rw [mSeqTrace_def, mSeqTrace_def, ← pow_mod_card_sub_one hα t]

/-- Unit-normalized Gold dictionary matrix indexed by cyclic time `ZMod (|F| - 1)` and nonzero
pairs `p : {p : F × F // p ≠ 0}`. -/
noncomputable def goldFamily (α : F) (d : ℕ) :
    Matrix (ZMod (Fintype.card F - 1)) {p : F × F // p ≠ 0} ℝ :=
  Matrix.of fun t p ↦ (Real.sqrt ((Fintype.card F - 1 : ℕ) : ℝ))⁻¹ *
    if Algebra.trace (ZMod 2) F (p.val.1 * α ^ (d * t.val) + p.val.2 * α ^ t.val) = 0 then 1 else -1

/-- Definitional equation for `InformationTheory.goldFamily`. -/
theorem goldFamily_def (α : F) (d : ℕ) :
    goldFamily α d = Matrix.of fun t p ↦ (Real.sqrt ((Fintype.card F - 1 : ℕ) : ℝ))⁻¹ *
      if Algebra.trace (ZMod 2) F (p.val.1 * α ^ (d * t.val) + p.val.2 * α ^ t.val) = 0
      then 1 else -1 := rfl

/-- Entrywise evaluation of `InformationTheory.goldFamily`. -/
@[simp, grind =] theorem goldFamily_apply (α : F) (d : ℕ) (t : ZMod (Fintype.card F - 1))
    (p : {p : F × F // p ≠ 0}) :
    goldFamily α d t p = (Real.sqrt ((Fintype.card F - 1 : ℕ) : ℝ))⁻¹ *
      if Algebra.trace (ZMod 2) F (p.val.1 * α ^ (d * t.val) + p.val.2 * α ^ t.val) = 0
      then 1 else -1 := rfl

/-- The `|F| + 1` unnormalized Gold sequences (two `m`-sequences and `|F| - 1` XOR shifts). -/
noncomputable def goldSequence (α : F) (d : ℕ) :
    Unit ⊕ Unit ⊕ ZMod (Fintype.card F - 1) → ℕ → ℝ
  | Sum.inl (), t => mSeqTrace α 1 t
  | Sum.inr (Sum.inl ()), t => mSeqTrace α 1 (d * t)
  | Sum.inr (Sum.inr r), t => mSeqTrace α 1 t * mSeqTrace α 1 (d * (t + r.val))

/-- Definitional characterization of `InformationTheory.goldSequence`. -/
theorem goldSequence_def (α : F) (d : ℕ)
    (i : Unit ⊕ Unit ⊕ ZMod (Fintype.card F - 1)) (t : ℕ) :
    goldSequence α d i t = match i with
      | Sum.inl () => mSeqTrace α 1 t
      | Sum.inr (Sum.inl ()) => mSeqTrace α 1 (d * t)
      | Sum.inr (Sum.inr r) => mSeqTrace α 1 t * mSeqTrace α 1 (d * (t + r.val)) := by
  rcases i with ⟨⟩ | ⟨⟨⟩⟩ | r <;> rfl

@[simp, grind =] theorem goldSequence_inl (α : F) (d t : ℕ) :
    goldSequence α d (Sum.inl ()) t = mSeqTrace α 1 t := rfl

@[simp, grind =] theorem goldSequence_inr_inl (α : F) (d t : ℕ) :
    goldSequence α d (Sum.inr (Sum.inl ())) t = mSeqTrace α 1 (d * t) := rfl

@[simp, grind =] theorem goldSequence_inr_inr (α : F) (d : ℕ)
    (r : ZMod (Fintype.card F - 1)) (t : ℕ) :
    goldSequence α d (Sum.inr (Sum.inr r)) t =
      mSeqTrace α 1 t * mSeqTrace α 1 (d * (t + r.val)) := rfl

/-- Periodicity of `goldSequence` when `α ≠ 0`. -/
theorem goldSequence_mod_period {α : F} (hα : α ≠ 0) (d : ℕ)
    (i : Unit ⊕ Unit ⊕ ZMod (Fintype.card F - 1)) (t : ℕ) :
    goldSequence α d i (t % (Fintype.card F - 1)) = goldSequence α d i t := by
  rcases i with ⟨⟩ | ⟨⟨⟩⟩ | r
  · exact mSeqTrace_mod_period hα 1 t
  · simp only [goldSequence_inr_inl, mSeqTrace_def]; congr 3
    rw [pow_mod_card_sub_one hα (d * (t % _)), Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
      ← pow_mod_card_sub_one hα (d * t)]
  · simp only [goldSequence_inr_inr, mSeqTrace_def]
    rw [← pow_mod_card_sub_one hα t, pow_mod_card_sub_one hα (d * (t % _ + r.val)), Nat.mul_mod,
      Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod, ← pow_mod_card_sub_one hα]

/-- Bijection between `ZMod (|F| - 1)` and `{x : F // x ≠ 0}` induced by `α`. -/
noncomputable def primitivePowEquiv {α : F}
    (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    ZMod (Fintype.card F - 1) ≃ {x : F // x ≠ 0} := by
  classical
  have : NeZero (Fintype.card F - 1) := neZero_card_sub_one F
  exact Equiv.ofBijective (fun s ↦ ⟨α ^ s.val, pow_ne_zero _ (hα.ne_zero (NeZero.ne _))⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun s₁ s₂ hs ↦ ZMod.val_injective _
      (hα.pow_inj (ZMod.val_lt s₁) (ZMod.val_lt s₂) (congr_arg Subtype.val hs)),
      by rw [ZMod.card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]⟩)

omit [Algebra (ZMod 2) F] in
@[simp] theorem primitivePowEquiv_apply {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1))
    (s : ZMod (Fintype.card F - 1)) : (primitivePowEquiv hα s : F) = α ^ s.val := rfl

/-- Explicit bijection between cyclic shifts of the `|F| + 1` Gold sequences and nonzero parameter
pairs `{p : F × F // p ≠ 0}`. -/
noncomputable def goldColEquiv {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1))
    {d : ℕ} (hd : Nat.Coprime d (Fintype.card F - 1)) :
    (Unit ⊕ Unit ⊕ ZMod (Fintype.card F - 1)) × ZMod (Fintype.card F - 1) ≃
      {p : F × F // p ≠ 0} := by
  classical
  have : NeZero (Fintype.card F - 1) := neZero_card_sub_one F
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne _)
  let uD : (ZMod (Fintype.card F - 1))ˣ := ZMod.unitOfCoprime d hd
  let toFun : (Unit ⊕ Unit ⊕ ZMod (Fintype.card F - 1)) × ZMod (Fintype.card F - 1) →
      {p : F × F // p ≠ 0} := fun
    | (Sum.inl (), s) => ⟨(0, α ^ s.val), fun h ↦ pow_ne_zero _ hα0 (congr_arg Prod.snd h)⟩
    | (Sum.inr (Sum.inl ()), s) =>
        ⟨(α ^ (d * s.val), 0), fun h ↦ pow_ne_zero _ hα0 (congr_arg Prod.fst h)⟩
    | (Sum.inr (Sum.inr r), s) =>
        ⟨(α ^ (d * (r + s).val), α ^ s.val), fun h ↦ pow_ne_zero _ hα0 (congr_arg Prod.snd h)⟩
  have hpow_cop : ∀ s₁ s₂ : ZMod (Fintype.card F - 1),
      α ^ (d * s₁.val) = α ^ (d * s₂.val) → s₁ = s₂ := fun s₁ s₂ h ↦ by
    have hpow : ∀ s : ZMod (Fintype.card F - 1),
        α ^ (d * s.val) = α ^ (((uD : ZMod (Fintype.card F - 1)) * s).val) := fun s ↦ by
      rw [pow_mod_card_sub_one hα0 (d * s.val), ZMod.val_mul, ZMod.coe_unitOfCoprime,
        ZMod.val_natCast, Nat.mod_mul_mod]
    rw [hpow s₁, hpow s₂] at h
    exact uD.isUnit.mul_left_cancel
      (ZMod.val_injective _ (hα.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h))
  have hinj : Function.Injective toFun := fun ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ h ↦ by
    rcases i₁ with ⟨⟩ | ⟨⟨⟩⟩ | r₁ <;> rcases i₂ with ⟨⟩ | ⟨⟨⟩⟩ | r₂ <;>
      dsimp only [toFun] at h <;> simp only [Subtype.mk.injEq, Prod.mk.injEq] at h <;>
      try first
        | exact absurd h.1 (pow_ne_zero _ hα0) | exact absurd h.1.symm (pow_ne_zero _ hα0)
        | exact absurd h.2 (pow_ne_zero _ hα0) | exact absurd h.2.symm (pow_ne_zero _ hα0)
    · rw [ZMod.val_injective _ (hα.pow_inj (ZMod.val_lt s₁) (ZMod.val_lt s₂) h.2)]
    · rw [hpow_cop s₁ s₂ h.1]
    · have hs' := ZMod.val_injective _ (hα.pow_inj (ZMod.val_lt s₁) (ZMod.val_lt s₂) h.2)
      rw [show r₁ = r₂ by linear_combination hpow_cop (r₁ + s₁) (r₂ + s₂) h.1 - hs', hs']
  have hcard : Fintype.card ((Unit ⊕ Unit ⊕ ZMod (Fintype.card F - 1)) ×
      ZMod (Fintype.card F - 1)) = Fintype.card {p : F × F // p ≠ 0} := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, ZMod.card,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod, ← sq]
    zify [Fintype.card_pos, Nat.one_le_pow 2 _ Fintype.card_pos]; ring
  exact Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)

/-- Every column of `goldFamily α d` is the unit-normalized cyclic shift of the corresponding
Gold sequence. -/
theorem goldFamily_apply_goldColEquiv {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1))
    {d : ℕ} (hd : Nat.Coprime d (Fintype.card F - 1))
    (i : Unit ⊕ Unit ⊕ ZMod (Fintype.card F - 1)) (s t : ZMod (Fintype.card F - 1)) :
    goldFamily α d t (goldColEquiv hα hd (i, s)) =
      (Real.sqrt ((Fintype.card F - 1 : ℕ) : ℝ))⁻¹ * goldSequence α d i (t + s).val := by
  have : NeZero (Fintype.card F - 1) := neZero_card_sub_one F
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne _)
  have hts : α ^ (t + s).val = α ^ s.val * α ^ t.val := by
    rw [ZMod.val_add, ← pow_mod_card_sub_one hα0 (t.val + s.val), pow_add, mul_comm]
  rcases i with ⟨⟩ | ⟨⟨⟩⟩ | r
  · change goldFamily α d t ⟨(0, α ^ s.val), _⟩ = _ * mSeqTrace α 1 (t + s).val
    simp only [goldFamily_apply, mSeqTrace_def, zero_mul, zero_add, one_mul, hts]
  · change goldFamily α d t ⟨(α ^ (d * s.val), 0), _⟩ = _ * mSeqTrace α 1 (d * (t + s).val)
    simp only [goldFamily_apply, mSeqTrace_def, zero_mul, add_zero, one_mul, pow_mul', hts,
      mul_pow]
  · change goldFamily α d t ⟨(α ^ (d * (r + s).val), α ^ s.val), _⟩ =
      _ * (mSeqTrace α 1 (t + s).val * mSeqTrace α 1 (d * ((t + s).val + r.val)))
    have hsum : α ^ ((t + s).val + r.val) = α ^ (r + s).val * α ^ t.val := by
      rw [pow_add, hts, mul_right_comm, ← pow_add, pow_mod_card_sub_one hα0 (s.val + r.val),
        add_comm s.val r.val, ← ZMod.val_add]
    rw [goldFamily_apply]; congr 1
    simp only [mSeqTrace_def, one_mul, hts, pow_mul', hsum, mul_pow]
    rw [zmodTwoSign_mul_real, ← map_add, add_comm (α ^ s.val * α ^ t.val)]

/-- Variant of `goldFamily_apply_goldColEquiv` expressed directly at `t.val + s.val`. -/
theorem goldFamily_apply_goldColEquiv_add_val {α : F}
    (hα : IsPrimitiveRoot α (Fintype.card F - 1))
    {d : ℕ} (hd : Nat.Coprime d (Fintype.card F - 1))
    (i : Unit ⊕ Unit ⊕ ZMod (Fintype.card F - 1)) (s t : ZMod (Fintype.card F - 1)) :
    goldFamily α d t (goldColEquiv hα hd (i, s)) =
      (Real.sqrt ((Fintype.card F - 1 : ℕ) : ℝ))⁻¹ * goldSequence α d i (t.val + s.val) := by
  have : NeZero (Fintype.card F - 1) := neZero_card_sub_one F
  rw [goldFamily_apply_goldColEquiv hα hd,
    ← goldSequence_mod_period (hα.ne_zero (NeZero.ne _)) d i (t.val + s.val), ← ZMod.val_add]

end GoldDictionary

/-! ### Section 3: Gold (1967) Three-Valued Cross-Correlation Theorem -/

section GoldCorrelation

/-- The unshifted character sum `S(a, b) = ∑ x : F, (-1)^{Tr(a*x^d + b*x)}` over a finite field
`F` of characteristic `2`. -/
noncomputable def goldCharSum {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (a b : F) (d : ℕ) : ℤ :=
  ∑ x : F, if Algebra.trace (ZMod 2) F (a * x ^ d + b * x) = 0 then 1 else -1

/-- Definitional equation for `InformationTheory.goldCharSum`. -/
theorem goldCharSum_def {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (a b : F) (d : ℕ) :
    goldCharSum a b d =
      ∑ x : F, if Algebra.trace (ZMod 2) F (a * x ^ d + b * x) = 0 then 1 else -1 := rfl

private lemma charTwo_add_self {F : Type*} [Field F] [Algebra (ZMod 2) F] (x : F) :
    x + x = 0 := by
  have : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  rw [← two_mul, show (2 : F) = 0 by simpa using (CharP.cast_eq_zero_iff F 2 2).mpr dvd_rfl,
    zero_mul]

private lemma charTwo_add_eq_zero {F : Type*} [Field F] [Algebra (ZMod 2) F] {x y : F} :
    x + y = 0 ↔ x = y := by
  rw [add_eq_zero_iff_eq_neg, neg_eq_iff_add_eq_zero.mpr (charTwo_add_self y)]

private lemma add_snd_ne_zero_of_add_fst_eq_zero {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {p q : {p : F × F // p ≠ 0}} (hpq : p ≠ q) (ha : p.val.1 + q.val.1 = 0) :
    p.val.2 + q.val.2 ≠ 0 := fun hb ↦
  hpq <| Subtype.ext <| Prod.ext (charTwo_add_eq_zero.mp ha) (charTwo_add_eq_zero.mp hb)

private lemma charTwo_add_pow_two_pow {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (j : ℕ) (x y : F) : (x + y) ^ (2 ^ j) = x ^ (2 ^ j) + y ^ (2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_sq, mul_assoc 2, two_mul,
      charTwo_add_self, add_zero]

private lemma charTwo_pow_two_pow_inj {F : Type*} [Field F] [Algebra (ZMod 2) F] (j : ℕ) :
    Function.Injective (fun x : F ↦ x ^ (2 ^ j)) := fun x y h ↦
  charTwo_add_eq_zero.mp (eq_zero_of_pow_eq_zero (by
    rw [charTwo_add_pow_two_pow, show x ^ 2 ^ j = y ^ 2 ^ j from h, charTwo_add_self]))

private lemma trace_pow_two_pow {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (j : ℕ) (x : F) : Algebra.trace (ZMod 2) F (x ^ (2 ^ j)) = Algebra.trace (ZMod 2) F x := by
  have htwo : ∀ u : F, Algebra.trace (ZMod 2) F (u ^ 2) = Algebra.trace (ZMod 2) F u := fun u ↦ by
    apply (algebraMap (ZMod 2) F).injective
    rw [FiniteField.algebraMap_trace_zmod_eq_sum_range_pow,
      FiniteField.algebraMap_trace_zmod_eq_sum_Icc_pow,
      show Finset.Icc 1 (Module.finrank (ZMod 2) F) =
        Finset.image (· + 1) (Finset.range (Module.finrank (ZMod 2) F)) from by
        ext r; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨_, _⟩ ↦ ⟨r - 1, by omega, by omega⟩, fun ⟨a, _, _⟩ ↦ ⟨by omega, by omega⟩⟩,
      Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← pow_mul, pow_succ']
  induction j with | zero => simp | succ j ih => rw [pow_succ, pow_mul, htwo, ih]

private lemma sum_zmodTwoSign_addHom {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G →+ ZMod 2) [Decidable (f = 0)] :
    ∑ x : G, zmodTwoSign (f x) = if f = 0 then (Fintype.card G : ℤ) else 0 := by
  split_ifs with hf
  · subst hf; simp [zmodTwoSign]
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : G, f x₀ ≠ 0 := by by_contra! h; exact hf (AddMonoidHom.ext h)
    have hx₀1 : f x₀ = 1 := by
      generalize f x₀ = y at hx₀; fin_cases y <;> first | exact absurd rfl hx₀ | rfl
    have hshift : ∑ x : G, zmodTwoSign (f x) = - ∑ x : G, zmodTwoSign (f x) := by
      conv_lhs => rw [← Fintype.sum_equiv (Equiv.addRight x₀) _ _ fun _ ↦ rfl]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Equiv.coe_addRight]; rw [map_add, hx₀1, zmodTwoSign_add]
      change zmodTwoSign (f x) * (-1) = _; ring
    omega

private lemma sum_traceSign_mul {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    [DecidableEq F] (c : F) :
    ∑ x : F, zmodTwoSign (Algebra.trace (ZMod 2) F (c * x)) =
      if c = 0 then (Fintype.card F : ℤ) else 0 := by
  classical
  let f : F →+ ZMod 2 :=
    { toFun := fun x ↦ Algebra.trace (ZMod 2) F (c * x)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [mul_add] }
  change ∑ x : F, zmodTwoSign (f x) = _; rw [sum_zmodTwoSign_addHom f]
  have hf0 : f = 0 ↔ c = 0 := ⟨fun h ↦ (traceForm_nondegenerate (ZMod 2) F).1 c fun x ↦ by
    simpa [f] using congr_fun (congr_arg DFunLike.coe h) x, fun h ↦ by subst h; ext x; simp [f]⟩
  simp [hf0]

private lemma exists_ne_zero_ne {F : Type*} [Fintype F] [Zero F]
    (h2 : 2 < Fintype.card F) (a : F) : ∃ x : F, x ≠ 0 ∧ x ≠ a := by
  classical
  by_contra! h
  have hle := (Finset.card_le_card (fun x _ ↦ if hx0 : x = 0 then by simp [hx0]
    else by simp [h x hx0] : (Finset.univ : Finset F) ⊆ {0, a})).trans Finset.card_le_two
  rw [Finset.card_univ] at hle; omega

/-- The Gold linearized derivative operator `L_a(z) = a * z^(2^k) + (a * z)^(2^(n - k % n))`
as a `ZMod 2`-linear endomorphism of `F`. -/
noncomputable def goldDerivLin {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (a : F) (k n : ℕ) : F →ₗ[ZMod 2] F where
  toFun z := a * z ^ (2 ^ k) + (a * z) ^ (2 ^ (n - k % n))
  map_add' x y := by rw [mul_add, charTwo_add_pow_two_pow, charTwo_add_pow_two_pow, mul_add]; ring
  map_smul' c z := by
    obtain rfl | rfl : c = 0 ∨ c = 1 := by revert c; decide
    · simp [zero_pow (pow_ne_zero _ (by decide : 2 ≠ 0))]
    · simp

/-- Definitional equation for `InformationTheory.goldDerivLin`. -/
theorem goldDerivLin_def {F : Type*} [Field F] [Algebra (ZMod 2) F] (a : F) (k n : ℕ) :
    (goldDerivLin a k n : F → F) =
      fun z ↦ a * z ^ (2 ^ k) + (a * z) ^ (2 ^ (n - k % n)) := rfl

/-- Evaluation of `InformationTheory.goldDerivLin`. -/
@[simp, grind =] theorem goldDerivLin_apply {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (a : F) (k n : ℕ) (z : F) :
    goldDerivLin a k n z = a * z ^ (2 ^ k) + (a * z) ^ (2 ^ (n - k % n)) := rfl

private lemma trace_gold_crossTerm {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n : ℕ} (hcard : Fintype.card F = 2 ^ n) (hn : 0 < n) (a : F) (k : ℕ) (x z : F) :
    Algebra.trace (ZMod 2) F (a * (z ^ (2 ^ k) * x + z * x ^ (2 ^ k))) =
      Algebra.trace (ZMod 2) F (x * goldDerivLin a k n z) := by
  rw [mul_add, map_add, goldDerivLin_apply, mul_add, map_add]
  refine congrArg₂ (· + ·) (congrArg _ (by ring)) ?_
  have hxk : x ^ (2 ^ k) = x ^ (2 ^ (k % n)) := by
    conv_lhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul 2 n (k / n), pow_mul, ← hcard,
      FiniteField.pow_card_pow (k / n) x]
  rw [← trace_pow_two_pow (n - k % n) (a * (z * x ^ (2 ^ k))), ← mul_assoc, mul_pow, hxk,
    ← pow_mul, ← pow_add, Nat.add_sub_of_le (Nat.mod_lt k hn).le, ← hcard,
    FiniteField.pow_card, mul_comm]

private lemma trace_gold_eval_add_of_mem_ker {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {n : ℕ} (hcard : Fintype.card F = 2 ^ n) (hn : 0 < n)
    (a b : F) (k : ℕ) {z₁ : F} (hz₁ : z₁ ∈ LinearMap.ker (goldDerivLin a k n)) (z₂ : F) :
    Algebra.trace (ZMod 2) F (a * (z₁ + z₂) ^ (2 ^ k + 1) + b * (z₁ + z₂)) =
      Algebra.trace (ZMod 2) F (a * z₁ ^ (2 ^ k + 1) + b * z₁) +
      Algebra.trace (ZMod 2) F (a * z₂ ^ (2 ^ k + 1) + b * z₂) := by
  have hexp : (z₁ + z₂) ^ (2 ^ k + 1) =
      z₁ ^ (2 ^ k + 1) + z₂ ^ (2 ^ k + 1) + (z₁ ^ (2 ^ k) * z₂ + z₁ * z₂ ^ (2 ^ k)) := by
    rw [pow_succ, charTwo_add_pow_two_pow, pow_succ, pow_succ]; ring
  rw [show a * (z₁ + z₂) ^ (2 ^ k + 1) + b * (z₁ + z₂) = (a * z₁ ^ (2 ^ k + 1) + b * z₁) +
      (a * z₂ ^ (2 ^ k + 1) + b * z₂) + a * (z₁ ^ (2 ^ k) * z₂ + z₁ * z₂ ^ (2 ^ k)) from by
      rw [hexp]; ring, map_add, map_add, trace_gold_crossTerm hcard hn a k z₂ z₁,
    LinearMap.mem_ker.mp hz₁, mul_zero, map_zero, add_zero]

private lemma gold_param_facts {n k : ℕ} (hn : 3 ≤ n)
    (hk : (Odd n ∧ Nat.Coprime k n) ∨ (n % 4 = 2 ∧ Nat.gcd k n = 2)) :
    let e := Nat.gcd (2 * k) n; let r := k % n
    (e = 1 ∨ e = 2) ∧ 0 < r ∧ r < n ∧ e = Nat.gcd (2 * r) n ∧ (2 ^ e - 1) ∣ (2 ^ r - 1) ∧
      (Odd n ∧ e = 1 ∨ n % 4 = 2 ∧ e = 2) := by
  have hrlt : k % n < n := Nat.mod_lt k (by omega)
  have hgcd_le : Nat.gcd k n ≤ 2 := by rcases hk with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hrpos : 0 < k % n := by_contra fun h0 ↦ by
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right k (by omega : 0 < n))
      (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) dvd_rfl); omega
  have hgcd_mod : Nat.gcd (2 * k) n = Nat.gcd (2 * (k % n)) n := by
    have := Nat.div_add_mod k n
    rw [show 2 * k = 2 * (k % n) + (2 * (k / n)) * n by nlinarith, Nat.gcd_comm,
      Nat.gcd_add_mul_right_right, Nat.gcd_comm]
  rcases hk with ⟨hodd, hcop⟩ | ⟨hmod4, hgcd2⟩
  · have he1 : Nat.gcd (2 * k) n = 1 :=
      (Nat.Coprime.mul_left (Nat.coprime_two_left.mpr hodd) hcop).gcd_eq_one
    exact ⟨Or.inl he1, hrpos, hrlt, hgcd_mod, by rw [he1]; simp, Or.inl ⟨hodd, he1⟩⟩
  · obtain ⟨n', rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : n % 2 = 0)
    obtain ⟨k', rfl⟩ := hgcd2 ▸ Nat.gcd_dvd_left k _
    have hcop' : Nat.Coprime k' n' := by
      have h2 := hgcd2; rw [Nat.gcd_mul_left] at h2; change Nat.gcd k' n' = 1; omega
    have he2 : Nat.gcd (2 * (2 * k')) (2 * n') = 2 := by
      rw [Nat.gcd_mul_left, ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))).mul_left
        hcop').gcd_eq_one, mul_one]
    obtain ⟨m, hm⟩ :=
      (by rw [Nat.mul_mod_mul_left]; exact dvd_mul_right 2 _ : 2 ∣ (2 * k') % (2 * n'))
    refine ⟨Or.inr he2, hrpos, hrlt, hgcd_mod, ?_, Or.inr ⟨hmod4, he2⟩⟩
    rw [he2, hm, show (2 : ℕ) ^ 2 - 1 = 4 - 1 by decide, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    simpa using Nat.sub_dvd_pow_sub_pow 4 1 m

private lemma nat_card_ker_goldDerivLin {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n k : ℕ} (hcard : Fintype.card F = 2 ^ n) (hn : 3 ≤ n)
    (hk : (Odd n ∧ Nat.Coprime k n) ∨ (n % 4 = 2 ∧ Nat.gcd k n = 2)) {a : F} (ha : a ≠ 0) :
    Nat.card (LinearMap.ker (goldDerivLin a k n)) = 2 ^ Nat.gcd (2 * k) n := by
  classical
  set e := Nat.gcd (2 * k) n; set r := k % n
  obtain ⟨he12, _, hrlt, hgcd_r, hedvd, _⟩ := gold_param_facts hn hk
  have hker_iff : ∀ z : F, z ∈ LinearMap.ker (goldDerivLin a k n) ↔
      a ^ (2 ^ r) * z ^ (2 ^ (2 * r)) = a * z := fun z ↦ by
    rw [LinearMap.mem_ker, goldDerivLin_apply, charTwo_add_eq_zero,
      show z ^ (2 ^ k) = z ^ (2 ^ r) by conv_lhs => rw [← Nat.div_add_mod k n, pow_add,
        pow_mul 2 n (k / n), pow_mul, ← hcard, FiniteField.pow_card_pow (k / n) z]]
    have hL : (a * z ^ (2 ^ r)) ^ (2 ^ r) = a ^ (2 ^ r) * z ^ (2 ^ (2 * r)) := by
      rw [mul_pow, ← pow_mul, ← pow_add, ← two_mul]
    have hR : ((a * z) ^ (2 ^ (n - r))) ^ (2 ^ r) = a * z := by
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hrlt.le, ← hcard, FiniteField.pow_card]
    exact ⟨fun h ↦ by have h1 := congrArg (· ^ (2 ^ r)) h; rwa [hL, hR] at h1,
      fun h ↦ charTwo_pow_two_pow_inj r (by dsimp only; rwa [hL, hR])⟩
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_card_sub_one F
  set M := Fintype.card F - 1; set e' := 2 ^ e - 1
  have hMpos : 0 < M := Nat.sub_pos_of_lt (hcard ▸ Nat.one_lt_two_pow (by omega))
  have he'pos : 0 < e' :=
    Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by rcases he12 with h | h <;> omega))
  have hgcd_M : Nat.gcd (2 ^ (2 * r) - 1) M = e' := by
    rw [show M = 2 ^ n - 1 from hcard ▸ rfl, Nat.pow_sub_one_gcd_pow_sub_one, ← hgcd_r]
  obtain ⟨M', hMM'⟩ := hgcd_M ▸ Nat.gcd_dvd_right (2 ^ (2 * r) - 1) M
  obtain ⟨q, hQq⟩ := hgcd_M ▸ Nat.gcd_dvd_left (2 ^ (2 * r) - 1) M
  obtain ⟨t, hRt⟩ := hedvd
  have hM'pos : 0 < M' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hMM'; omega
  have : NeZero M := ⟨hMpos.ne'⟩; have : NeZero M' := ⟨hM'pos.ne'⟩
  have hcop : Nat.Coprime q M' := Nat.eq_of_mul_eq_mul_left he'pos <| by
    simpa using (by rw [← Nat.gcd_mul_left, ← hQq, ← hMM', hgcd_M] : e' * Nat.gcd q M' = e')
  obtain ⟨j₀, hj₀⟩ := (primitivePowEquiv hα).surjective ⟨a, ha⟩
  have hj₀val : α ^ j₀.val = a := congr_arg Subtype.val hj₀
  have hα0 : α ≠ 0 := hα.ne_zero hMpos.ne'
  let uQ : (ZMod M')ˣ := ZMod.unitOfCoprime q hcop
  let solZMod : ZMod M' := -(((uQ⁻¹ : (ZMod M')ˣ) : ZMod M') * ((t * j₀.val : ℕ) : ZMod M'))
  let m₀ : ℕ := solZMod.val; have hm₀lt : m₀ < M' := ZMod.val_lt solZMod
  have hsol_iff : ∀ j : ZMod M,
      a ^ (2 ^ r) * (α ^ j.val) ^ (2 ^ (2 * r)) = a * (α ^ j.val) ↔ j.val % M' = m₀ := fun j ↦ by
    have hs : ∀ e m : ℕ, 1 ≤ 2 ^ e → m + (2 ^ e - 1) * m = m * 2 ^ e :=
      fun e m h ↦ by zify [h]; ring
    rw [show a ^ (2 ^ r) * (α ^ j.val) ^ (2 ^ (2 * r)) =
        (a * α ^ j.val) * α ^ ((2 ^ r - 1) * j₀.val + (2 ^ (2 * r) - 1) * j.val) by
      rw [← hj₀val, ← pow_mul, ← pow_mul, ← hs r j₀.val (Nat.one_le_pow _ 2 (by decide)),
        ← hs (2 * r) j.val (Nat.one_le_pow _ 2 (by decide)), pow_add, pow_add, pow_add]; ring]
    calc (a * α ^ j.val) * α ^ ((2 ^ r - 1) * j₀.val + (2 ^ (2 * r) - 1) * j.val) = a * α ^ j.val
        ↔ α ^ ((2 ^ r - 1) * j₀.val + (2 ^ (2 * r) - 1) * j.val) = 1 :=
          ⟨fun h ↦ mul_left_cancel₀ (mul_ne_zero ha (pow_ne_zero _ hα0)) (by simpa using h),
            fun h ↦ by rw [h, mul_one]⟩
      _ ↔ M ∣ ((2 ^ r - 1) * j₀.val + (2 ^ (2 * r) - 1) * j.val) := hα.pow_eq_one_iff_dvd _
      _ ↔ M' ∣ (t * j₀.val + q * j.val) := by
          have hdiv : ∀ x, M ∣ x ↔ e' * M' ∣ x := fun x ↦ hMM' ▸ Iff.rfl
          rw [hRt, hQq, show e' * t * j₀.val + e' * q * j.val = e' * (t * j₀.val + q * j.val)
            by ring, hdiv, Nat.mul_dvd_mul_iff_left he'pos]
      _ ↔ ((q : ZMod M') * (j.val : ZMod M') + ((t * j₀.val : ℕ) : ZMod M') = 0) := by
          rw [add_comm (t * j₀.val), ← ZMod.natCast_eq_zero_iff]; push_cast; rfl
      _ ↔ (j.val : ZMod M') = solZMod := by
          rw [← ZMod.coe_unitOfCoprime q hcop]
          refine ⟨fun h ↦ ?_, fun h ↦ by
            rw [h]; dsimp only [solZMod]
            rw [mul_neg, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
              neg_add_cancel]⟩
          have h2 := congrArg (((uQ⁻¹ : (ZMod M')ˣ) : ZMod M') * ·) (eq_neg_of_add_eq_zero_left h)
          dsimp only [solZMod]; rwa [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            one_mul, mul_neg] at h2
      _ ↔ j.val % M' = m₀ := by
          rw [← ZMod.val_natCast (n := M') j.val, (ZMod.val_injective M').eq_iff]
  let toKer : Unit ⊕ Fin e' → LinearMap.ker (goldDerivLin a k n) := fun
    | Sum.inl () => ⟨0, Submodule.zero_mem _⟩
    | Sum.inr u => ⟨α ^ (u.val * M' + m₀), (hker_iff _).mpr <| by
        have hjval : ((u.val * M' + m₀ : ℕ) : ZMod M).val = u.val * M' + m₀ := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by nlinarith [u.isLt, hMM'])]
        rw [← hjval, hsol_iff, hjval, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt hm₀lt]⟩
  have hinj : Function.Injective toKer := fun x₁ x₂ hx ↦ by
    have hx' := congr_arg Subtype.val hx
    rcases x₁ with ⟨⟩ | u₁ <;> rcases x₂ with ⟨⟩ | u₂ <;> first
      | rfl | exact absurd hx'.symm (pow_ne_zero _ hα0) | exact absurd hx' (pow_ne_zero _ hα0)
      | (have := hα.pow_inj (by nlinarith [u₁.isLt, hMM']) (by nlinarith [u₂.isLt, hMM']) hx'
         exact congrArg Sum.inr (Fin.ext (Nat.eq_of_mul_eq_mul_right hM'pos (by omega))))
  have hsurj : Function.Surjective toKer := fun ⟨z, hz⟩ ↦ by
    by_cases hz0 : z = 0
    · exact ⟨Sum.inl (), Subtype.ext hz0.symm⟩
    · obtain ⟨j, hj⟩ := (primitivePowEquiv hα).surjective ⟨z, hz0⟩
      have hjval : α ^ j.val = z := congr_arg Subtype.val hj
      refine ⟨Sum.inr ⟨j.val / M', Nat.div_lt_of_lt_mul
        (by rw [mul_comm, ← hMM']; exact ZMod.val_lt j)⟩, Subtype.ext ?_⟩
      change α ^ (j.val / M' * M' + m₀) = z
      rw [← (hsol_iff j).mp (hjval.symm ▸ (hker_iff z).mp hz), mul_comm (j.val / M') M',
        Nat.div_add_mod, hjval]
  rw [Nat.card_eq_fintype_card, ← Fintype.card_of_bijective ⟨hinj, hsurj⟩, Fintype.card_sum,
    Fintype.card_unit, Fintype.card_fin]; omega

/-- Squaring formula for `goldCharSum`: `S(a, b)^2` is either `0` or `(goldCorrBound n - 1)^2`. -/
theorem goldCharSum_sq_mem {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n k : ℕ} (hcard : Fintype.card F = 2 ^ n) (hn : 3 ≤ n)
    (hk : (Odd n ∧ Nat.Coprime k n) ∨ (n % 4 = 2 ∧ Nat.gcd k n = 2))
    {a : F} (ha : a ≠ 0) (b : F) :
    goldCharSum a b (2 ^ k + 1) ^ 2 = 0 ∨
      goldCharSum a b (2 ^ k + 1) ^ 2 = ((goldCorrBound n - 1 : ℕ) : ℤ) ^ 2 := by
  classical
  have hn0 : 0 < n := by omega
  let d := 2 ^ k + 1; let χ : F → ℤ := fun y ↦ zmodTwoSign (Algebra.trace (ZMod 2) F y)
  have hsq : goldCharSum a b d ^ 2 =
      ∑ z : F, χ (a * z ^ d + b * z) * ∑ x : F, χ (x * goldDerivLin a k n z) := by
    rw [goldCharSum_def, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x _ ↦ (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun z ↦ by
      simp only [Equiv.coe_addLeft]
      change χ (a * z ^ d + b * z) * χ (x * goldDerivLin a k n z) =
        χ (a * x ^ d + b * x) * χ (a * (x + z) ^ d + b * (x + z))
      have hexp : (x + z) ^ d = x ^ d + z ^ d + (z ^ (2 ^ k) * x + z * x ^ (2 ^ k)) := by
        dsimp [d]; rw [pow_succ, charTwo_add_pow_two_pow, pow_succ, pow_succ]; ring
      have hterm : (a * z ^ d + b * z) + a * (z ^ (2 ^ k) * x + z * x ^ (2 ^ k)) =
          (a * x ^ d + b * x) + (a * (x + z) ^ d + b * (x + z)) := by
        rw [hexp, ← zero_add ((a * z ^ d + b * z) + a * (z ^ (2 ^ k) * x + z * x ^ (2 ^ k))),
          ← charTwo_add_self (a * x ^ d + b * x)]; ring
      dsimp only [χ]; rw [← trace_gold_crossTerm hcard hn0 a k x z]
      simp_rw [← zmodTwoSign_add, ← map_add]; rw [hterm]).symm, Finset.sum_comm]
  have htr_sum : ∀ z : F, ∑ x : F, χ (x * goldDerivLin a k n z) =
      if goldDerivLin a k n z = 0 then (Fintype.card F : ℤ) else 0 := fun z ↦ by
    simp only [χ, mul_comm _ (goldDerivLin a k n z), sum_traceSign_mul]
  let g : LinearMap.ker (goldDerivLin a k n) →+ ZMod 2 :=
    { toFun := fun z ↦ Algebra.trace (ZMod 2) F (a * z.val ^ d + b * z.val)
      map_zero' := by simp [d]
      map_add' := fun z₁ z₂ ↦ trace_gold_eval_add_of_mem_ker hcard hn0 a b k z₁.property z₂.val }
  have hfilter : goldCharSum a b d ^ 2 = (Fintype.card F : ℤ) * ∑ z, zmodTwoSign (g z) := by
    simp_rw [htr_sum, show ∀ z : F, χ (a * z ^ d + b * z) *
        (if goldDerivLin a k n z = 0 then (Fintype.card F : ℤ) else 0) =
        if goldDerivLin a k n z = 0 then (Fintype.card F : ℤ) * χ (a * z ^ d + b * z) else 0
      from fun z ↦ by split_ifs <;> ring] at hsq
    rw [hsq, ← Finset.sum_filter, ← Finset.mul_sum, ← Finset.sum_coe_sort]
    exact congrArg _ (Fintype.sum_equiv (Equiv.subtypeEquivRight fun z ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker]) _ _
      fun _ ↦ rfl)
  change goldCharSum a b d ^ 2 = _ at hfilter
  rw [hfilter, sum_zmodTwoSign_addHom g]; split_ifs
  · right; simp_rw [← Nat.card_eq_fintype_card]
    rw [nat_card_ker_goldDerivLin hcard hn hk ha, Nat.card_eq_fintype_card, hcard]
    rcases (gold_param_facts hn hk).2.2.2.2.2 with ⟨hodd, he1⟩ | ⟨hmod4, he2⟩
    · rw [he1, goldCorrBound_of_odd hodd, Nat.add_sub_cancel_left]
      have := Nat.odd_iff.mp hodd; norm_cast; rw [← pow_add, ← pow_mul]; congr 1; omega
    · rw [he2, goldCorrBound_of_even (Nat.even_iff.mpr (by omega)), Nat.add_sub_cancel_left]
      norm_cast; rw [← pow_add, ← pow_mul]; congr 1; omega
  · left; simp

/-- Gold's (1967) three-valued cross-correlation theorem: every `S(a, b)` for `a ≠ 0` lies in
`{0, M, -M}` with `M = goldCorrBound n - 1`. -/
theorem goldCharSum_mem_three_values {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n k : ℕ} (hcard : Fintype.card F = 2 ^ n) (hn : 3 ≤ n)
    (hk : (Odd n ∧ Nat.Coprime k n) ∨ (n % 4 = 2 ∧ Nat.gcd k n = 2))
    {a : F} (ha : a ≠ 0) (b : F) :
    goldCharSum a b (2 ^ k + 1) = 0 ∨
      goldCharSum a b (2 ^ k + 1) = ((goldCorrBound n - 1 : ℕ) : ℤ) ∨
      goldCharSum a b (2 ^ k + 1) = -((goldCorrBound n - 1 : ℕ) : ℤ) := by
  rcases goldCharSum_sq_mem hcard hn hk ha b with h0 | hM
  · exact Or.inl (sq_eq_zero_iff.mp h0)
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hM with h | h <;> simp [h]

/-- First moment of `goldCharSum`: `∑ b : F, S(a, b) = 2 ^ n` for any `0 < d`. -/
theorem sum_goldCharSum_eq {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n : ℕ} (hcard : Fintype.card F = 2 ^ n) (a : F) {d : ℕ} (hd : 0 < d) :
    ∑ b : F, goldCharSum a b d = (2 ^ n : ℤ) := by
  classical
  simp only [goldCharSum_def]; rw [Finset.sum_comm]
  have hinner : ∀ x : F, (∑ b : F, if Algebra.trace (ZMod 2) F (a * x ^ d + b * x) = 0
        then (1 : ℤ) else -1) = zmodTwoSign (Algebra.trace (ZMod 2) F (a * x ^ d)) *
          (if x = 0 then (Fintype.card F : ℤ) else 0) := fun x ↦ by
    rw [← sum_traceSign_mul x, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    change zmodTwoSign _ = _; rw [map_add, zmodTwoSign_add, mul_comm b x]
  simp_rw [hinner]
  rw [Finset.sum_eq_single 0 (fun _ _ hx ↦ by simp [hx]) (fun h ↦ absurd (mem_univ 0) h)]
  simp [zero_pow hd.ne', zmodTwoSign, hcard]

/-- Second moment of `goldCharSum`: `∑ b : F, S(a, b)^2 = 2 ^ (2 * n)`. -/
theorem sum_goldCharSum_sq_eq {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n : ℕ} (hcard : Fintype.card F = 2 ^ n) (a : F) (d : ℕ) :
    ∑ b : F, goldCharSum a b d ^ 2 = (2 ^ (2 * n) : ℤ) := by
  classical
  let χ : F → ℤ := fun y ↦ zmodTwoSign (Algebra.trace (ZMod 2) F y)
  have hexpand : ∀ b : F, goldCharSum a b d ^ 2 =
      ∑ x : F, ∑ y : F, χ (a * (x ^ d + y ^ d)) * χ ((x + y) * b) := fun b ↦ by
    rw [goldCharSum_def, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    change χ (a * x ^ d + b * x) * χ (a * y ^ d + b * y) = _
    dsimp only [χ]; rw [← zmodTwoSign_add, ← zmodTwoSign_add, ← map_add, ← map_add]
    congr 2; ring
  simp_rw [hexpand]; rw [Finset.sum_comm]
  have hinner : ∀ x : F, ∑ b : F, ∑ y : F,
      χ (a * (x ^ d + y ^ d)) * χ ((x + y) * b) = (Fintype.card F : ℤ) := fun x ↦ by
    rw [Finset.sum_comm]
    refine (Finset.sum_eq_single x (fun y _ hy ↦ ?_) (fun h ↦ absurd (mem_univ x) h)).trans ?_
    · rw [← Finset.mul_sum]
      simp [χ, sum_traceSign_mul, mt charTwo_add_eq_zero.mp (Ne.symm hy)]
    · rw [← Finset.mul_sum]; simp [χ, charTwo_add_self, zmodTwoSign]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Int.nsmul_eq_mul, hcard]
  push_cast; rw [← pow_add, two_mul]

/-- When `3 ≤ n` and `a ≠ 0`, all three values `{0, M, -M}` occur as `b` ranges over `F`. -/
theorem goldCharSum_exists_three_values {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n k : ℕ} (hcard : Fintype.card F = 2 ^ n) (hn : 3 ≤ n)
    (hk : (Odd n ∧ Nat.Coprime k n) ∨ (n % 4 = 2 ∧ Nat.gcd k n = 2))
    {a : F} (ha : a ≠ 0) :
    (∃ b : F, goldCharSum a b (2 ^ k + 1) = 0) ∧
      (∃ b : F, goldCharSum a b (2 ^ k + 1) = ((goldCorrBound n - 1 : ℕ) : ℤ)) ∧
      (∃ b : F, goldCharSum a b (2 ^ k + 1) = -((goldCorrBound n - 1 : ℕ) : ℤ)) := by
  let M : ℤ := ((goldCorrBound n - 1 : ℕ) : ℤ)
  have hM_bounds : (2 ^ n : ℤ) < M ^ 2 ∧ M ^ 2 < (2 ^ (2 * n) : ℤ) := by
    obtain ⟨e, he, hlt1, hlt2⟩ : ∃ e, M = (2 : ℤ) ^ e ∧ n < e * 2 ∧ e * 2 < 2 * n := by
      rcases hk with ⟨hodd, _⟩ | ⟨hmod4, _⟩
      · have := Nat.odd_iff.mp hodd
        refine ⟨(n + 1) / 2, ?_, by omega, by omega⟩
        dsimp [M]; rw [goldCorrBound_of_odd hodd, Nat.add_sub_cancel_left]; norm_cast
      · refine ⟨(n + 2) / 2, ?_, by omega, by omega⟩
        dsimp [M]; rw [goldCorrBound_of_even (Nat.even_iff.mpr (by omega)),
          Nat.add_sub_cancel_left]; norm_cast
    rw [he, ← pow_mul]
    exact ⟨by exact_mod_cast Nat.pow_lt_pow_right (by decide) hlt1,
      by exact_mod_cast Nat.pow_lt_pow_right (by decide) hlt2⟩
  have h1 := sum_goldCharSum_eq hcard a (Nat.succ_pos (2 ^ k))
  have h2 := sum_goldCharSum_sq_eq hcard a (2 ^ k + 1)
  have hval := fun b ↦ goldCharSum_mem_three_values hcard hn hk ha b
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hno
    have hsq : ∀ b : F, goldCharSum a b (2 ^ k + 1) ^ 2 = M ^ 2 := fun b ↦ by
      rcases hval b with h0 | hp | hm
      · exact absurd h0 (hno b)
      · rw [hp]
      · rw [hm, neg_sq]
    have hsum : (2 ^ n : ℤ) * M ^ 2 = 2 ^ (2 * n) := by simpa [hsq, hcard] using h2
    linarith [mul_left_cancel₀ (by positivity : (2 : ℤ) ^ n ≠ 0)
      (hsum.trans (by rw [← pow_add, two_mul])), hM_bounds.1]
  · by_contra! hno
    have hMpos : 0 < M := by have := five_le_goldCorrBound hn; dsimp [M]; omega
    have hle : ∑ b : F, goldCharSum a b (2 ^ k + 1) ≤ 0 := Finset.sum_nonpos fun b _ ↦ by
      rcases hval b with h0 | hp | hm <;> first | exact absurd hp (hno b) | linarith
    rw [h1] at hle
    have : (0 : ℤ) < 2 ^ n := by positivity
    omega
  · by_contra! hno
    have hquad : ∀ b : F, goldCharSum a b (2 ^ k + 1) ^ 2 = M * goldCharSum a b (2 ^ k + 1) :=
      fun b ↦ by rcases hval b with h0 | hp | hm <;>
        [simp [h0]; (rw [hp]; dsimp [M]; rw [sq]); exact absurd hm (hno b)]
    have hsum : (2 ^ (2 * n) : ℤ) = M * 2 ^ n := by
      rw [← h2, ← h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ hquad b
    have hM : M = 2 ^ n := mul_right_cancel₀ (by positivity : (2 : ℤ) ^ n ≠ 0)
      (by linarith [show (2 : ℤ) ^ (2 * n) = 2 ^ n * 2 ^ n by rw [← pow_add, two_mul]])
    rw [hM, ← pow_mul, mul_comm n 2] at hM_bounds; exact hM_bounds.2.false

/-- For `a = 0` and `b ≠ 0`, `goldCharSum 0 b d = 0`. -/
theorem goldCharSum_zero_left {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {b : F} (hb : b ≠ 0) (d : ℕ) : goldCharSum 0 b d = 0 := by
  classical
  simp only [goldCharSum_def, zero_mul, zero_add]
  have h := sum_traceSign_mul b; simp only [hb, ↓reduceIte] at h
  simpa [zmodTwoSign, mul_comm b] using h

/-- Admissible Gold exponents `d = 2^k + 1` are always coprime to `2^n - 1`. -/
theorem nat_coprime_two_pow_add_one_two_pow_sub_one {n k : ℕ} (hn : 3 ≤ n)
    (hk : (Odd n ∧ Nat.Coprime k n) ∨ (n % 4 = 2 ∧ Nat.gcd k n = 2)) :
    Nat.Coprime (2 ^ k + 1) (2 ^ n - 1) := by
  obtain ⟨_, _, _, _, _, hcase⟩ := gold_param_facts hn hk
  set g := Nat.gcd (2 ^ k + 1) (2 ^ n - 1)
  have hdvd_2k : g ∣ 2 ^ (2 * k) - 1 := by
    rw [show 2 ^ (2 * k) - 1 = (2 ^ k - 1) * (2 ^ k + 1) from by
      zify [Nat.one_le_pow k 2 (by decide), Nat.one_le_pow (2 * k) 2 (by decide)]
      rw [mul_comm 2 k, pow_mul]; ring]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have hdvd_e : g ∣ 2 ^ (Nat.gcd (2 * k) n) - 1 := by
    rw [← Nat.pow_sub_one_gcd_pow_sub_one]; exact Nat.dvd_gcd hdvd_2k (Nat.gcd_dvd_right _ _)
  rcases hcase with ⟨_, he1⟩ | ⟨_, he2⟩
  · rw [he1] at hdvd_e; exact Nat.dvd_one.mp hdvd_e
  · rw [he2] at hdvd_e
    obtain ⟨m, rfl⟩ : 2 ∣ k := by
      rcases hk with ⟨hodd, _⟩ | ⟨_, hgcd2⟩
      · exact absurd (Nat.odd_iff.mp hodd) (by omega)
      · exact hgcd2 ▸ Nat.gcd_dvd_left k n
    have hnot3 : ¬ (3 ∣ 2 ^ (2 * m) + 1) := by
      have : (2 ^ (2 * m) + 1) % 3 = 2 := by
        rw [pow_mul, show 2 ^ 2 = 4 by decide, Nat.add_mod, Nat.pow_mod]; simp
      omega
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (by simpa using hdvd_e : g ∣ 3) with
      h1 | h3'
    · exact h1
    · exact absurd (h3' ▸ Nat.gcd_dvd_left _ _) hnot3

section GoldFamilyCoherence

variable (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]

/-- Every column of `goldFamily α d` has unit Euclidean norm. -/
theorem norm_colEuclidean_goldFamily [NeZero (Fintype.card F - 1)] (α : F) (d : ℕ)
    (p : {p : F × F // p ≠ 0}) : ‖(goldFamily α d).colEuclidean p‖ = 1 := by
  have hNpos : (0 : ℝ) < (Fintype.card F - 1 : ℕ) := Nat.cast_pos.mpr (NeZero.pos _)
  refine (sq_eq_one_iff.mp ?_).resolve_right
    (by linarith [norm_nonneg ((goldFamily α d).colEuclidean p)])
  rw [EuclideanSpace.norm_sq_eq]; simp [hNpos.ne']

/-- Every column of `goldFamily α d` has unit frame-column norm (`Matrix.frameCol`). -/
theorem norm_frameCol_goldFamily [NeZero (Fintype.card F - 1)] (α : F) (d : ℕ)
    (p : {p : F × F // p ≠ 0}) : ‖(goldFamily α d).frameCol p‖ = 1 :=
  norm_colEuclidean_goldFamily F α d p

/-- Exact Euclidean inner product between columns of `goldFamily α d` via `goldCharSum`. -/
theorem inner_colEuclidean_goldFamily_eq [NeZero (Fintype.card F - 1)] {α : F}
    (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {d : ℕ} (hd : 0 < d)
    (p q : {p : F × F // p ≠ 0}) :
    ⟪(goldFamily α d).colEuclidean p, (goldFamily α d).colEuclidean q⟫_ℝ =
      ((goldCharSum (p.val.1 + q.val.1) (p.val.2 +
          q.val.2) d : ℝ) - 1) / (Fintype.card F - 1 : ℕ) := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card F - 1 : ℕ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [PiLp.inner_apply]
  let f : F → ℤ := fun x ↦
    if Algebra.trace (ZMod 2) F ((p.val.1 + q.val.1) * x ^ d + (p.val.2 + q.val.2) * x) =
        0 then 1 else -1
  have hterm : ∀ t : ZMod (Fintype.card F - 1),
      inner ℝ ((goldFamily α d).colEuclidean p t) ((goldFamily α d).colEuclidean q t) =
        ((Fintype.card F - 1 : ℕ) : ℝ)⁻¹ * (f (α ^ t.val) : ℝ) := fun t ↦ by
    rw [Matrix.colEuclidean_apply, Matrix.colEuclidean_apply, real_inner_eq_re_inner,
      RCLike.inner_apply, conj_trivial, RCLike.re_to_real, goldFamily_apply, goldFamily_apply,
      mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt hNpos.le, zmodTwoSign_mul_real, ← map_add,
      show (q.val.1 * α ^ (d * t.val) + q.val.2 * α ^ t.val) + (p.val.1 * α ^ (d * t.val) +
        p.val.2 * α ^ t.val) =
            (p.val.1 + q.val.1) * (α ^ t.val) ^ d + (p.val.2 + q.val.2) * α ^ t.val
        from by rw [← pow_mul']; ring, ← coe_zmodTwoSign]; rfl
  simp_rw [hterm, ← Finset.mul_sum, div_eq_inv_mul]; congr 1; norm_cast
  have hsplit : ∑ x : F, f x = 1 + ∑ x : {x : F // x ≠ 0}, f x.val := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : F)),
      ← Finset.sum_coe_sort (Finset.univ.erase (0 : F)) f]
    exact congrArg₂ (· + ·) (by simp [f, zero_pow hd.ne'])
      (Fintype.sum_equiv (Equiv.subtypeEquivRight fun x ↦ by simp) _ _ fun _ ↦ rfl)
  rw [Fintype.sum_equiv (primitivePowEquiv hα) (fun t ↦ f (α ^ t.val))
    (fun x : {x : F // x ≠ 0} ↦ f x.val) (fun _ ↦ rfl), goldCharSum_def]
  change _ = (∑ x : F, f x) - 1; linarith

private lemma exists_distinct_cols_inner_eq [NeZero (Fintype.card F - 1)]
    (h2 : 2 < Fintype.card F) {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1))
    {d : ℕ} (hd : 0 < d) {a : F} (ha : a ≠ 0) :
    ∃ p : {p : F × F // p ≠ 0}, ∃ q : F → {p : F × F // p ≠ 0}, (∀ b : F, p ≠ q b) ∧
      ∀ b : F, ⟪(goldFamily α d).colEuclidean p, (goldFamily α d).colEuclidean (q b)⟫_ℝ =
        ((goldCharSum a b d : ℝ) - 1) / (Fintype.card F - 1 : ℕ) := by
  obtain ⟨a₁, ha₁0, ha₁a⟩ := exists_ne_zero_ne h2 a
  have haa₁ : a + a₁ ≠ 0 := fun h0 ↦ ha₁a (charTwo_add_eq_zero.mp h0).symm
  refine ⟨⟨(a₁, 0), fun h ↦ ha₁0 (congr_arg Prod.fst h)⟩,
    fun b ↦ ⟨(a + a₁, b), fun h ↦ haa₁ (congr_arg Prod.fst h)⟩, fun b h ↦ ?_, fun b ↦ ?_⟩
  · have ha0 := congrArg (· + a₁) (congr_arg (Prod.fst ∘ Subtype.val) h)
    dsimp only [Function.comp_apply] at ha0
    rw [charTwo_add_self, add_assoc, charTwo_add_self, add_zero] at ha0; exact ha ha0.symm
  · have h := inner_colEuclidean_goldFamily_eq F hα hd
      ⟨(a₁, 0), fun h ↦ ha₁0 (congr_arg Prod.fst h)⟩
      ⟨(a + a₁, b), fun h ↦ haa₁ (congr_arg Prod.fst h)⟩
    rwa [show a₁ + (a + a₁) = a by rw [add_comm a a₁, ← add_assoc, charTwo_add_self, zero_add],
      zero_add] at h

/-- All off-diagonal Euclidean inner products of `goldFamily α d` lie in
`{-1/N, -t(n)/N, (t(n)-2)/N}`. -/
theorem inner_colEuclidean_goldFamily_mem_three_values [NeZero (Fintype.card F - 1)]
    {n k : ℕ} (hcard : Fintype.card F = 2 ^ n) (hn : 3 ≤ n)
    (hk : (Odd n ∧ Nat.Coprime k n) ∨ (n % 4 = 2 ∧ Nat.gcd k n = 2))
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {p q : {p : F × F // p ≠ 0}}
    (hpq : p ≠ q) :
    ⟪(goldFamily α (2 ^ k + 1)).colEuclidean p,
        (goldFamily α (2 ^ k + 1)).colEuclidean q⟫_ℝ = (-1 : ℝ) / (2 ^ n - 1 : ℕ) ∨
      ⟪(goldFamily α (2 ^ k + 1)).colEuclidean p, (goldFamily α (2 ^ k + 1)).colEuclidean q⟫_ℝ =
        -((goldCorrBound n : ℝ) / (2 ^ n - 1 : ℕ)) ∨
      ⟪(goldFamily α (2 ^ k + 1)).colEuclidean p, (goldFamily α (2 ^ k + 1)).colEuclidean q⟫_ℝ =
        ((goldCorrBound n : ℝ) - 2) / (2 ^ n - 1 : ℕ) := by
  have hinner := inner_colEuclidean_goldFamily_eq F hα (Nat.succ_pos (2 ^ k)) p q
  rw [show ((Fintype.card F - 1 : ℕ) : ℝ) = ((2 ^ n - 1 : ℕ) : ℝ) by rw [hcard]] at hinner
  by_cases ha : p.val.1 + q.val.1 = 0
  · rw [ha, goldCharSum_zero_left (add_snd_ne_zero_of_add_fst_eq_zero hpq ha)] at hinner
    left; simpa using hinner
  · have hgb : 1 ≤ goldCorrBound n := le_trans (by decide) (three_le_goldCorrBound n)
    rcases goldCharSum_mem_three_values hcard hn hk ha (p.val.2 + q.val.2) with h0 | hpos | hneg
    · left; rw [h0] at hinner; simpa using hinner
    · right; right; rw [hpos] at hinner; push_cast [hgb] at hinner; rw [hinner]; ring
    · right; left; rw [hneg] at hinner; push_cast [hgb] at hinner; rw [hinner]; ring

/-- All three correlation values `{-1/N, -t(n)/N, (t(n)-2)/N}` are attained by distinct columns
of `goldFamily α (2^k + 1)` when `3 ≤ n`. -/
theorem inner_colEuclidean_goldFamily_exists_three_values [NeZero (Fintype.card F - 1)]
    {n k : ℕ} (hcard : Fintype.card F = 2 ^ n) (hn : 3 ≤ n)
    (hk : (Odd n ∧ Nat.Coprime k n) ∨ (n % 4 = 2 ∧ Nat.gcd k n = 2))
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    (∃ p q : {p : F × F // p ≠ 0}, p ≠ q ∧
      ⟪(goldFamily α (2 ^ k + 1)).colEuclidean p,
        (goldFamily α (2 ^ k + 1)).colEuclidean q⟫_ℝ = (-1 : ℝ) / (2 ^ n - 1 : ℕ)) ∧
    (∃ p q : {p : F × F // p ≠ 0}, p ≠ q ∧
      ⟪(goldFamily α (2 ^ k + 1)).colEuclidean p, (goldFamily α (2 ^ k + 1)).colEuclidean q⟫_ℝ =
        -((goldCorrBound n : ℝ) / (2 ^ n - 1 : ℕ))) ∧
    (∃ p q : {p : F × F // p ≠ 0}, p ≠ q ∧
      ⟪(goldFamily α (2 ^ k + 1)).colEuclidean p, (goldFamily α (2 ^ k + 1)).colEuclidean q⟫_ℝ =
        ((goldCorrBound n : ℝ) - 2) / (2 ^ n - 1 : ℕ)) := by
  have h2lt : 2 < Fintype.card F :=
    hcard ▸ lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hn)
  obtain ⟨p, q, hpq, hinner⟩ :=
    exists_distinct_cols_inner_eq F h2lt hα (Nat.succ_pos (2 ^ k)) (one_ne_zero (α := F))
  have hN : ((Fintype.card F - 1 : ℕ) : ℝ) = ((2 ^ n - 1 : ℕ) : ℝ) := by rw [hcard]
  obtain ⟨⟨b0, hb0⟩, ⟨bpos, hbpos⟩, ⟨bneg, hbneg⟩⟩ :=
    goldCharSum_exists_three_values hcard hn hk (one_ne_zero (α := F))
  have hgb : 1 ≤ goldCorrBound n := le_trans (by decide) (three_le_goldCorrBound n)
  refine ⟨⟨p, q b0, hpq b0, ?_⟩, ⟨p, q bneg, hpq bneg, ?_⟩, ⟨p, q bpos, hpq bpos, ?_⟩⟩
  · rw [hinner b0, hN, hb0]; simp
  · rw [hinner bneg, hN, hbneg]; push_cast [hgb]; ring
  · rw [hinner bpos, hN, hbpos]; push_cast [hgb]; ring

/-- Exact mutual coherence of the Gold dictionary:
`(goldFamily α (2^k + 1)).mutualCoherence = goldCorrBound n / (2^n - 1)`. -/
theorem mutualCoherence_goldFamily [NeZero (Fintype.card F - 1)]
    {n k : ℕ} (hcard : Fintype.card F = 2 ^ n) (hn : 3 ≤ n)
    (hk : (Odd n ∧ Nat.Coprime k n) ∨ (n % 4 = 2 ∧ Nat.gcd k n = 2))
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    (goldFamily α (2 ^ k + 1)).mutualCoherence = (goldCorrBound n : ℝ) / (2 ^ n - 1 : ℕ) := by
  have hNpos : (0 : ℝ) < (2 ^ n - 1 : ℕ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega)))
  have hgb5 : (5 : ℝ) ≤ (goldCorrBound n : ℝ) := by exact_mod_cast five_le_goldCorrBound hn
  refine le_antisymm ?_ ?_
  · rw [Matrix.mutualCoherence_le_iff _ (by positivity)]; intro p q hpq
    rw [norm_colEuclidean_goldFamily F, norm_colEuclidean_goldFamily F, mul_one, div_one]
    rcases inner_colEuclidean_goldFamily_mem_three_values F hcard hn hk hα hpq with
      h1 | hneg | hpos
    · rw [h1, abs_div, abs_neg, abs_one, abs_of_pos hNpos]
      exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    · rw [hneg, abs_neg, abs_of_pos (div_pos (by linarith) hNpos)]
    · rw [hpos, abs_div, abs_of_pos (by linarith), abs_of_pos hNpos]
      exact div_le_div_of_nonneg_right (by linarith) hNpos.le
  · obtain ⟨_, ⟨p, q, hpq, hinner⟩, _⟩ :=
      inner_colEuclidean_goldFamily_exists_three_values F hcard hn hk hα
    have hle := Matrix.abs_inner_colEuclidean_le_mutualCoherence (goldFamily α (2 ^ k + 1)) hpq
    rwa [norm_colEuclidean_goldFamily F, norm_colEuclidean_goldFamily F, mul_one, mul_one,
      hinner, abs_neg, abs_of_pos (div_pos (by linarith) hNpos)] at hle

end GoldFamilyCoherence

end GoldCorrelation

/-! ### Section 4: Existence for All `n ≥ 3` with `n % 4 ≠ 0` -/

section Existence

private lemma norm_colEuclidean_submatrix {m m' n n' : Type*} [Fintype m] [Fintype m']
    (A : Matrix m n ℝ) (e₁ : m' ≃ m) (e₂ : n' → n) (j : n') :
    ‖(A.submatrix e₁ e₂).colEuclidean j‖ = ‖A.colEuclidean (e₂ j)‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp_rw [EuclideanSpace.norm_sq_eq, Matrix.colEuclidean_apply]
    exact Fintype.sum_equiv e₁ _ _ fun _ ↦ rfl

private lemma inner_colEuclidean_submatrix {m m' n n' : Type*} [Fintype m] [Fintype m']
    (A : Matrix m n ℝ) (e₁ : m' ≃ m) (e₂ : n' → n) (j₁ j₂ : n') :
    ⟪(A.submatrix e₁ e₂).colEuclidean j₁, (A.submatrix e₁ e₂).colEuclidean j₂⟫_ℝ =
      ⟪A.colEuclidean (e₂ j₁), A.colEuclidean (e₂ j₂)⟫_ℝ := by
  simp_rw [PiLp.inner_apply, Matrix.colEuclidean_apply]
  exact Fintype.sum_equiv e₁ _ _ fun _ ↦ rfl

private lemma mutualCoherence_submatrix_le {m m' n n' : Type*} [Fintype m] [Fintype m']
    (A : Matrix m n ℝ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (A.submatrix e₁ e₂).mutualCoherence ≤ A.mutualCoherence := by
  rw [Matrix.mutualCoherence_le_iff _ (Matrix.mutualCoherence_nonneg A)]; intro i j hij
  rw [inner_colEuclidean_submatrix, norm_colEuclidean_submatrix, norm_colEuclidean_submatrix]
  by_cases h0 : ‖A.colEuclidean (e₂ i)‖ * ‖A.colEuclidean (e₂ j)‖ = 0
  · rw [h0, div_zero]; exact Matrix.mutualCoherence_nonneg A
  · rw [div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm h0)), ← mul_assoc]
    exact Matrix.abs_inner_colEuclidean_le_mutualCoherence A (e₂.injective.ne hij)

private lemma mutualCoherence_submatrix_equiv {m m' n n' : Type*} [Fintype m] [Fintype m']
    (A : Matrix m n ℝ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (A.submatrix e₁ e₂).mutualCoherence = A.mutualCoherence := by
  have hle := mutualCoherence_submatrix_le (A.submatrix e₁ e₂) e₁.symm e₂.symm
  rw [show (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = A by ext; simp] at hle
  exact le_antisymm (mutualCoherence_submatrix_le A e₁ e₂) hle

/-- Existence of a `(2^n - 1) × (2^(2n) - 1)` real Gold dictionary for every dimension `n ≥ 3`
with `n % 4 ≠ 0`, with unit-norm columns, three-valued inner products, and exact mutual
coherence `goldCorrBound n / (2^n - 1)`. -/
theorem exists_goldDictionary_of_not_four_dvd {n : ℕ} (hn3 : 3 ≤ n) (hn4 : n % 4 ≠ 0) :
    ∃ A : Matrix (Fin (2 ^ n - 1)) (Fin (2 ^ (2 * n) - 1)) ℝ,
      (∀ j, ‖A.colEuclidean j‖ = 1) ∧
      (∀ i j, i ≠ j →
        ⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ = (-1 : ℝ) / (2 ^ n - 1 : ℕ) ∨
        ⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ = -((goldCorrBound n : ℝ) / (2 ^ n - 1 : ℕ)) ∨
        ⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ = ((goldCorrBound n : ℝ) - 2) / (2 ^ n - 1 : ℕ)) ∧
      (∃ i j, i ≠ j ∧ ⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ = (-1 : ℝ) / (2 ^ n - 1 : ℕ)) ∧
      (∃ i j, i ≠ j ∧
        ⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ = -((goldCorrBound n : ℝ) / (2 ^ n - 1 : ℕ))) ∧
      (∃ i j, i ≠ j ∧
        ⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ = ((goldCorrBound n : ℝ) - 2) / (2 ^ n - 1 : ℕ)) ∧
      A.mutualCoherence = (goldCorrBound n : ℝ) / (2 ^ n - 1 : ℕ) := by
  classical
  let F := GaloisField 2 n; let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ n :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 n (by omega))
  have : NeZero (Fintype.card F - 1) := neZero_card_sub_one F
  have : NeZero (2 ^ n - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow (by omega))⟩
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_card_sub_one F
  let k := if n % 2 = 1 then 1 else 2
  have hk : (Odd n ∧ Nat.Coprime k n) ∨ (n % 4 = 2 ∧ Nat.gcd k n = 2) := by
    by_cases hodd : n % 2 = 1
    · exact Or.inl ⟨Nat.odd_iff.mpr hodd, by simp [k, hodd]⟩
    · exact Or.inr ⟨by omega,
        by simp only [k, hodd, ↓reduceIte]; exact Nat.gcd_eq_left (by omega)⟩
  let eRow : Fin (2 ^ n - 1) ≃ ZMod (Fintype.card F - 1) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, ZMod.card, hcard])
  let eCol : Fin (2 ^ (2 * n) - 1) ≃ {p : F × F // p ≠ 0} := Fintype.equivOfCardEq <| by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod,
      hcard, ← pow_add, two_mul]
  let A := (goldFamily α (2 ^ k + 1)).submatrix eRow eCol
  obtain ⟨⟨p1, q1, hpq1, h1⟩, ⟨p2, q2, hpq2, h2⟩, ⟨p3, q3, hpq3, h3⟩⟩ :=
    inner_colEuclidean_goldFamily_exists_three_values F hcard hn3 hk hα
  have hwit : ∀ {p q : {p : F × F // p ≠ 0}} {v : ℝ}, p ≠ q →
      ⟪(goldFamily α (2 ^ k + 1)).colEuclidean p,
        (goldFamily α (2 ^ k + 1)).colEuclidean q⟫_ℝ = v →
      ∃ i j, i ≠ j ∧ ⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ = v := fun hpq hv ↦
    ⟨eCol.symm _, eCol.symm _, eCol.symm.injective.ne hpq, by
      dsimp only [A]; rwa [inner_colEuclidean_submatrix, eCol.apply_symm_apply,
        eCol.apply_symm_apply]⟩
  exact ⟨A, fun j ↦ (norm_colEuclidean_submatrix _ eRow eCol j).trans
      (norm_colEuclidean_goldFamily F α (2 ^ k + 1) _),
    fun i j hij ↦ (inner_colEuclidean_submatrix _ eRow eCol i j).symm ▸
      inner_colEuclidean_goldFamily_mem_three_values F hcard hn3 hk hα (eCol.injective.ne hij),
    hwit hpq1 h1, hwit hpq2 h2, hwit hpq3 h3,
    (mutualCoherence_submatrix_equiv _ eRow eCol).trans
      (mutualCoherence_goldFamily F hcard hn3 hk hα)⟩

end Existence

/-! ### Section 5: Standard Basis Augmentation Preserves Mutual Coherence -/

section BasisAugmentation

/-- Appending one standard basis column yields `2 ^ (2 * n)` columns in total. -/
theorem card_goldFamily_sum_unit {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hcard : Fintype.card F = 2 ^ n) :
    Nat.card ({p : F × F // p ≠ 0} ⊕ Unit) = 2 ^ (2 * n) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Fintype.card_prod, Fintype.card_unit, hcard, ← pow_add, ← two_mul]
  exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))

variable (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]

/-- Every column of the augmented matrix `[goldFamily α d | e_{t₀}]` has unit Euclidean norm. -/
theorem norm_colEuclidean_fromCols_goldFamily_basis [NeZero (Fintype.card F - 1)]
    (α : F) (d : ℕ) (t₀ : ZMod (Fintype.card F - 1)) (j : {p : F × F // p ≠ 0} ⊕ Unit) :
    ‖(Matrix.fromCols (goldFamily α d)
        (Matrix.of fun t (_ : Unit) ↦ if t = t₀ then (1 : ℝ) else 0)).colEuclidean j‖ = 1 := by
  classical
  let B := Matrix.fromCols (goldFamily α d)
    (Matrix.of fun t (_ : Unit) ↦ if t = t₀ then (1 : ℝ) else 0)
  rcases j with p | u
  · rw [show B.colEuclidean (Sum.inl p) = (goldFamily α d).colEuclidean p by ext t; simp [B]]
    exact norm_colEuclidean_goldFamily F α d p
  · refine (sq_eq_one_iff.mp ?_).resolve_right
      (by linarith [norm_nonneg (B.colEuclidean (Sum.inr u))])
    rw [EuclideanSpace.norm_sq_eq]; simp [Matrix.colEuclidean_apply]

/-- Appending a standard basis column `e_{t₀}` to `goldFamily α (2^k + 1)` preserves mutual
coherence `goldCorrBound n / (2^n - 1)` while increasing column count to `2 ^ (2 * n)`. -/
theorem mutualCoherence_fromCols_goldFamily_basis [NeZero (Fintype.card F - 1)]
    {n k : ℕ} (hcard : Fintype.card F = 2 ^ n) (hn : 3 ≤ n)
    (hk : (Odd n ∧ Nat.Coprime k n) ∨ (n % 4 = 2 ∧ Nat.gcd k n = 2))
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (t₀ : ZMod (Fintype.card F - 1)) :
    (Matrix.fromCols (goldFamily α (2 ^ k + 1))
        (Matrix.of fun t (_ : Unit) ↦ if t = t₀ then (1 : ℝ) else 0)).mutualCoherence =
      (goldCorrBound n : ℝ) / (2 ^ n - 1 : ℕ) := by
  classical
  let e₀ : Matrix (ZMod (Fintype.card F - 1)) Unit ℝ :=
    Matrix.of fun t _ ↦ if t = t₀ then 1 else 0
  let B := Matrix.fromCols (goldFamily α (2 ^ k + 1)) e₀
  have hNpos : (0 : ℝ) < (2 ^ n - 1 : ℕ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega)))
  have hgb5 : (5 : ℝ) ≤ (goldCorrBound n : ℝ) := by exact_mod_cast five_le_goldCorrBound hn
  have hcol_inner : ∀ p q, ⟪B.colEuclidean (Sum.inl p), B.colEuclidean (Sum.inl q)⟫_ℝ =
      ⟪(goldFamily α (2 ^ k + 1)).colEuclidean p,
        (goldFamily α (2 ^ k + 1)).colEuclidean q⟫_ℝ := fun _ _ ↦ rfl
  have hinner_basis : ∀ p, ⟪B.colEuclidean (Sum.inl p), B.colEuclidean (Sum.inr ())⟫_ℝ =
      goldFamily α (2 ^ k + 1) t₀ p := fun p ↦ by
    rw [PiLp.inner_apply, Finset.sum_eq_single t₀ (fun t _ ht ↦ by simp [B, e₀, ht,
      Matrix.colEuclidean_apply]) (fun h ↦ absurd (Finset.mem_univ t₀) h)]
    simp [B, e₀, Matrix.colEuclidean_apply]
  refine le_antisymm ?_ ?_
  · rw [Matrix.mutualCoherence_le_iff _ (by positivity)]; intro j₁ j₂ hj
    rw [norm_colEuclidean_fromCols_goldFamily_basis F,
      norm_colEuclidean_fromCols_goldFamily_basis F, mul_one, div_one]
    have hin_bound : ∀ p, |⟪B.colEuclidean (Sum.inl p), B.colEuclidean (Sum.inr ())⟫_ℝ| ≤
        (goldCorrBound n : ℝ) / (2 ^ n - 1 : ℕ) := fun p ↦ by
      rw [hinner_basis p, goldFamily_apply, show ((Fintype.card F - 1 : ℕ) : ℝ) =
        ((2 ^ n - 1 : ℕ) : ℝ) by rw [hcard], abs_mul, abs_inv,
        abs_of_nonneg (Real.sqrt_nonneg _), show |if Algebra.trace (ZMod 2) F _ = 0 then (1 : ℝ)
          else -1| = 1 by split_ifs <;> norm_num, mul_one, ← one_div]
      exact inv_sqrt_le_goldCorrBound_div (by omega)
    rcases j₁ with p | ⟨⟨⟩⟩ <;> rcases j₂ with q | ⟨⟨⟩⟩
    · rw [hcol_inner]
      have hle := Matrix.abs_inner_colEuclidean_le_mutualCoherence (goldFamily α (2 ^ k + 1))
        (fun h ↦ hj (congrArg Sum.inl h))
      rwa [norm_colEuclidean_goldFamily F, norm_colEuclidean_goldFamily F, mul_one, mul_one,
        mutualCoherence_goldFamily F hcard hn hk hα] at hle
    · exact hin_bound p
    · rw [real_inner_comm]; exact hin_bound q
    · exact absurd rfl hj
  · obtain ⟨_, ⟨p, q, hpq, hinner⟩, _⟩ :=
      inner_colEuclidean_goldFamily_exists_three_values F hcard hn hk hα
    have hle := Matrix.abs_inner_colEuclidean_le_mutualCoherence B
      (by simp [hpq] : Sum.inl p ≠ Sum.inl q)
    rwa [norm_colEuclidean_fromCols_goldFamily_basis F,
      norm_colEuclidean_fromCols_goldFamily_basis F,
      mul_one, mul_one, hcol_inner, hinner, abs_neg,
      abs_of_pos (div_pos (by linarith) hNpos)] at hle

end BasisAugmentation

/-! ### Section 6: Excluded Dimensions `n = 1, 2` and Explicit `GF(16)` Refutation for `n = 4` -/

section ExcludedDimensions

/-- For `n = 1`, `goldCorrBound 1 / (2^1 - 1) = 3 > 1`. -/
theorem one_lt_goldCorrBound_div_one :
    (1 : ℝ) < (goldCorrBound 1 : ℝ) / (2 ^ 1 - 1 : ℕ) := by
  rw [show goldCorrBound 1 = 3 by rw [goldCorrBound_of_odd (by decide)]; norm_num]; norm_num

/-- For `n = 2`, `goldCorrBound 2 / (2^2 - 1) = 5 / 3 > 1`. -/
theorem one_lt_goldCorrBound_div_two :
    (1 : ℝ) < (goldCorrBound 2 : ℝ) / (2 ^ 2 - 1 : ℕ) := by
  rw [show goldCorrBound 2 = 5 by rw [goldCorrBound_of_even (by decide)]; norm_num]; norm_num

/-- No real matrix can attain mutual coherence `goldCorrBound n / (2^n - 1)` when `n ∈ {1, 2}`. -/
theorem mutualCoherence_ne_goldCorrBound_div_of_le_two {m κ : Type*} [Fintype m]
    (A : Matrix m κ ℝ) {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    A.mutualCoherence ≠ (goldCorrBound n : ℝ) / (2 ^ n - 1 : ℕ) := by
  have hle : A.mutualCoherence ≤ 1 := Matrix.mutualCoherence_le_one A
  interval_cases n <;> linarith [one_lt_goldCorrBound_div_one, one_lt_goldCorrBound_div_two]

/-! #### Explicit `F_16 = F_2[X]/(X^4+X+1)` arithmetic and `decide` refutation for `n = 4` -/

private def xor4 (a b : ℕ) : ℕ :=
  (a + b) % 2 + 2 * ((a / 2 + b / 2) % 2) + 4 * ((a / 4 + b / 4) % 2) +
    8 * ((a / 8 + b / 8) % 2)

private def gf16Step (x : ℕ) : ℕ := if 8 ≤ x then xor4 ((x - 8) * 2) 3 else x * 2

private def gf16Mul16 (a b : ℕ) : ℕ :=
  let x1 := gf16Step a; let x2 := gf16Step x1; let x3 := gf16Step x2
  let p0 := if b % 2 = 1 then a else 0
  let p1 := xor4 p0 (if (b / 2) % 2 = 1 then x1 else 0)
  let p2 := xor4 p1 (if (b / 4) % 2 = 1 then x2 else 0)
  xor4 p2 (if (b / 8) % 2 = 1 then x3 else 0)

private def gf16Pow16 (a : ℕ) : ℕ → ℕ | 0 => 1 | k + 1 => gf16Mul16 (gf16Pow16 a k) a

private def gf16PowFast (x d : ℕ) : ℕ :=
  let x2 := gf16Mul16 x x; let x4 := gf16Mul16 x2 x2; let x8 := gf16Mul16 x4 x4
  let p0 := if d % 2 = 1 then x else 1
  let p1 := if (d / 2) % 2 = 1 then gf16Mul16 p0 x2 else p0
  let p2 := if (d / 4) % 2 = 1 then gf16Mul16 p1 x4 else p1
  if (d / 8) % 2 = 1 then gf16Mul16 p2 x8 else p2

private def gf16Trace16 (x : ℕ) : Bool :=
  let x2 := gf16Mul16 x x; let x4 := gf16Mul16 x2 x2; let x8 := gf16Mul16 x4 x4
  xor4 (xor4 x x2) (xor4 x4 x8) == 0

private def gf16Loop (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0 | k + 1 => gf16Loop f k + if f k then 1 else 0

private def gf16Count (a b d : ℕ) : ℕ :=
  gf16Loop (fun x ↦ gf16Trace16 (xor4 (gf16Mul16 a (gf16Pow16 x d)) (gf16Mul16 b x))) 16

private def gf16CountFast (a b d : ℕ) : ℕ :=
  gf16Loop (fun x ↦ decide (xor4 (gf16Mul16 a (gf16PowFast x d)) (gf16Mul16 b x) < 8)) 16

private structure GF16 where
  val : Fin 16
  deriving DecidableEq

private instance instFintypeGF16 : Fintype GF16 :=
  Fintype.ofEquiv (Fin 16) ⟨GF16.mk, GF16.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

private lemma xor4_lt_16 (a b : ℕ) : xor4 a b < 16 := by dsimp [xor4]; omega
private def gf16Zero : GF16 := ⟨0⟩
private def gf16One : GF16 := ⟨1⟩
private def gf16Add (a b : GF16) : GF16 := ⟨⟨xor4 a.val.val b.val.val, xor4_lt_16 _ _⟩⟩
private def gf16Mul (a b : GF16) : GF16 := ⟨⟨gf16Mul16 a.val.val b.val.val, xor4_lt_16 _ _⟩⟩
private def gf16Pow (a : GF16) : ℕ → GF16
  | 0 => gf16One | k + 1 => gf16Mul (gf16Pow a k) a
private def gf16Inv (a : GF16) : GF16 :=
  let a2 := gf16Mul a a; let a4 := gf16Mul a2 a2; gf16Mul a2 (gf16Mul a4 (gf16Mul a4 a4))
private lemma gf16_ext {a b : GF16} (h : a.val.val = b.val.val) : a = b := by
  cases a; cases b; congr; exact Fin.ext h

private lemma gf16_add_laws :
    (∀ a b c : GF16, gf16Add (gf16Add a b) c = gf16Add a (gf16Add b c)) ∧
    (∀ a : GF16, gf16Add gf16Zero a = a) ∧ (∀ a : GF16, gf16Add a gf16Zero = a) ∧
    (∀ a b : GF16, gf16Add a b = gf16Add b a) ∧ (∀ a : GF16, gf16Add a a = gf16Zero) := by decide
private lemma gf16_mul_assoc :
    ∀ a b c : GF16, gf16Mul (gf16Mul a b) c = gf16Mul a (gf16Mul b c) := by decide
private lemma gf16_left_distrib :
    ∀ a b c : GF16, gf16Mul a (gf16Add b c) = gf16Add (gf16Mul a b) (gf16Mul a c) := by decide
private lemma gf16_mul_laws :
    (∀ a : GF16, gf16Mul gf16Zero a = gf16Zero) ∧ (∀ a : GF16, gf16Mul a gf16Zero = gf16Zero) ∧
    (∀ a : GF16, gf16Mul gf16One a = a) ∧ (∀ a : GF16, gf16Mul a gf16One = a) ∧
    (∀ a b : GF16, gf16Mul a b = gf16Mul b a) ∧
    (∀ a : GF16, a ≠ gf16Zero → gf16Mul a (gf16Inv a) = gf16One) ∧
    gf16Inv gf16Zero = gf16Zero := by decide

private lemma gf16_parity_succ (n : ℕ) (a : GF16) :
    (if (n + 1) % 2 = 0 then gf16Zero else a) =
      gf16Add (if n % 2 = 0 then gf16Zero else a) a := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
    simp [Nat.add_mod, h, gf16_add_laws.2.1, gf16_add_laws.2.2.2.2]

private instance instFieldGF16 : Field GF16 where
  zero := gf16Zero; one := gf16One; add := gf16Add; neg := id; sub := gf16Add
  mul := gf16Mul; inv := gf16Inv; nsmul n a := if n % 2 = 0 then gf16Zero else a
  nsmul_zero _ := rfl; nsmul_succ := gf16_parity_succ
  zsmul n a := if n.natAbs % 2 = 0 then gf16Zero else a; zsmul_zero' _ := rfl
  zsmul_succ' n a := by
    change (if (↑n + 1 : ℤ).natAbs % 2 = 0 then gf16Zero else a) =
      gf16Add (if (↑n : ℤ).natAbs % 2 = 0 then gf16Zero else a) a
    rw [show (↑n + 1 : ℤ).natAbs = n + 1 by omega, Int.natAbs_natCast]; exact gf16_parity_succ n a
  zsmul_neg' n a := by
    change (if (Int.negSucc n).natAbs % 2 = 0 then gf16Zero else a) =
      if (↑n + 1 : ℤ).natAbs % 2 = 0 then gf16Zero else a
    rw [Int.natAbs_negSucc, show (↑n + 1 : ℤ).natAbs = n + 1 by omega]
  npow n a := gf16Pow a n; npow_zero _ := rfl; npow_succ _ _ := rfl
  natCast n := if n % 2 = 0 then gf16Zero else gf16One; natCast_zero := rfl
  natCast_succ n := gf16_parity_succ n gf16One; add_assoc := gf16_add_laws.1
  zero_add := gf16_add_laws.2.1; add_zero := gf16_add_laws.2.2.1
  add_comm := gf16_add_laws.2.2.2.1; neg_add_cancel := gf16_add_laws.2.2.2.2
  sub_eq_add_neg _ _ := rfl; mul_assoc := gf16_mul_assoc; zero_mul := gf16_mul_laws.1
  mul_zero := gf16_mul_laws.2.1; one_mul := gf16_mul_laws.2.2.1; mul_one := gf16_mul_laws.2.2.2.1
  mul_comm := gf16_mul_laws.2.2.2.2.1; left_distrib := gf16_left_distrib
  right_distrib a b c := by
    change gf16Mul (gf16Add a b) c = gf16Add (gf16Mul a c) (gf16Mul b c)
    rw [gf16_mul_laws.2.2.2.2.1, gf16_left_distrib, gf16_mul_laws.2.2.2.2.1 c a,
      gf16_mul_laws.2.2.2.2.1 c b]
  exists_pair_ne := ⟨gf16Zero, gf16One, by decide⟩; mul_inv_cancel := gf16_mul_laws.2.2.2.2.2.1
  inv_zero := gf16_mul_laws.2.2.2.2.2.2; nnqsmul := _; qsmul := _

private instance instCharPGF16 : CharP GF16 2 where
  cast_eq_zero_iff n := by
    change (if n % 2 = 0 then gf16Zero else gf16One) = gf16Zero ↔ 2 ∣ n
    rw [Nat.dvd_iff_mod_eq_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp only [h] <;> decide

private instance instAlgebraZMod2GF16 : Algebra (ZMod 2) GF16 := ZMod.algebra GF16 2
private lemma gf16_card : Fintype.card GF16 = 16 := by decide

private lemma gf16Loop_eq (f : ℕ → Bool) (m : ℕ) :
    ∑ i ∈ Finset.range m, (if f i then (1 : ℤ) else -1) = 2 * (gf16Loop f m : ℤ) - m := by
  induction m with
  | zero => simp [gf16Loop]
  | succ k ih => rw [Finset.sum_range_succ, ih, gf16Loop]; cases f k <;> simp <;> ring

private lemma gf16_pow16_eq (x : GF16) (d : ℕ) : gf16Pow16 x.val.val d = (x ^ d).val.val := by
  induction d with
  | zero => rfl
  | succ k ih =>
    change gf16Mul16 (gf16Pow16 x.val.val k) x.val.val = (gf16Pow x (k + 1)).val.val; rw [ih]; rfl

private lemma gf16_trace16_decide :
    ∀ x : GF16, gf16Trace16 x.val.val = decide (x + x ^ 2 + x ^ 4 + x ^ 8 = 0) := by decide

private lemma gf16_trace16_iff (x : GF16) :
    gf16Trace16 x.val.val = true ↔ Algebra.trace (ZMod 2) GF16 x = 0 := by
  have hfin : Module.finrank (ZMod 2) GF16 = 4 := (Nat.pow_right_injective (by decide : 1 < 2)
    ((by decide : (2 : ℕ) ^ 4 = 16).trans
      (by have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := GF16)
          rwa [ZMod.card, gf16_card] at hc))).symm
  have htr := FiniteField.algebraMap_trace_zmod_eq_sum_range_pow 2 x
  rw [hfin] at htr
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at htr
  rw [show x ^ 2 ^ 2 = x ^ 4 by norm_num, show x ^ 2 ^ 3 = x ^ 8 by norm_num] at htr
  rw [gf16_trace16_decide, decide_eq_true_eq,
    ← map_eq_zero_iff (algebraMap (ZMod 2) GF16) (algebraMap (ZMod 2) GF16).injective, htr]

private lemma gf16Count_eq_goldCharSum (a b : GF16) (d : ℕ) :
    2 * (gf16Count a.val.val b.val.val d : ℤ) - 16 = goldCharSum a b d := by
  have hloop := gf16Loop_eq (fun x ↦
    gf16Trace16 (xor4 (gf16Mul16 a.val.val (gf16Pow16 x d)) (gf16Mul16 b.val.val x))) 16
  rw [gf16Count, show (16 : ℤ) = ((16 : ℕ) : ℤ) from rfl, ← hloop,
    ← Fin.sum_univ_eq_sum_range, goldCharSum_def]
  refine (Fintype.sum_equiv ⟨fun x : GF16 ↦ x.val, fun i : Fin 16 ↦ ⟨i⟩,
    fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun x ↦ ?_).symm
  have harg : xor4 (gf16Mul16 a.val.val (gf16Pow16 x.val.val d)) (gf16Mul16 b.val.val x.val.val) =
      (a * x ^ d + b * x).val.val := by rw [gf16_pow16_eq]; rfl
  change (if Algebra.trace (ZMod 2) GF16 (a * x ^ d + b * x) = 0 then (1 : ℤ) else -1) =
    if gf16Trace16 (xor4 (gf16Mul16 a.val.val (gf16Pow16 x.val.val d))
        (gf16Mul16 b.val.val x.val.val)) = true
    then 1 else -1
  rw [harg]; simp only [gf16_trace16_iff]

private lemma gf16Trace16_eq_lt8 : ∀ x < 16, gf16Trace16 x = decide (x < 8) := by decide
private lemma gf16PowFast_eq :
    ∀ x < 16, ∀ d ∈ Finset.Icc 1 14, gf16Pow16 x d = gf16PowFast x d := by decide

private lemma gf16Loop_congr {f g : ℕ → Bool} {m : ℕ} (h : ∀ k < m, f k = g k) :
    gf16Loop f m = gf16Loop g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [gf16Loop, ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h m (Nat.lt_succ_self m)]

private lemma gf16Count_eq_fast {a b d : ℕ} (hd : d ∈ Finset.Icc 1 14) :
    gf16Count a b d = gf16CountFast a b d :=
  gf16Loop_congr fun k hk ↦ by
    rw [gf16PowFast_eq k hk d hd]; exact gf16Trace16_eq_lt8 _ (xor4_lt_16 _ _)

private def gf16Witness (d : ℕ) : ℕ × ℕ :=
  if d = 3 ∨ d = 6 ∨ d = 9 ∨ d = 12 then (2, 0)
  else if d = 7 ∨ d = 11 ∨ d = 13 ∨ d = 14 then (1, 8)
  else if d = 5 ∨ d = 10 then (1, 0) else (1, 1)

private lemma gf16_no_threeValued_decide :
    ∀ d ∈ Finset.Icc 1 14, let w := gf16Witness d
      0 < w.1 ∧ w.1 < 16 ∧ w.2 < 16 ∧
        let s : ℤ := 2 * (gf16Count w.1 w.2 d : ℤ) - 17; s ≠ -1 ∧ s ≠ -9 ∧ s ≠ 7 := by decide

private lemma gf16Witness_fst_of_coprime :
    ∀ d ∈ Finset.Icc 1 14, Nat.Coprime d 15 → (gf16Witness d).1 = 1 := by decide

private lemma gf16_no_coherence_nine_coprime_decide :
    ∀ d ∈ Finset.Icc 1 14, Nat.Coprime d 15 →
      9 < Int.natAbs (2 * (gf16CountFast 1 1 d : ℤ) - 17) ∨
        ∀ a ∈ Finset.Icc 1 15, ∀ b ∈ Finset.range 16,
          5 ≤ gf16CountFast a b d ∧ gf16CountFast a b d ≤ 12 := by decide

private lemma goldCharSum_algEquiv_gf16 {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (e : F ≃ₐ[ZMod 2] GF16) (a b : GF16) (d : ℕ) :
    goldCharSum (e.symm a) (e.symm b) d = goldCharSum a b d := by
  rw [goldCharSum_def, goldCharSum_def]; refine Fintype.sum_equiv e _ _ fun x ↦ ?_
  simp only [EquivLike.coe_coe, show Algebra.trace (ZMod 2) GF16 (a * e x ^ d + b * e x) =
      Algebra.trace (ZMod 2) F (e.symm a * x ^ d + e.symm b * x) by
    rw [← Algebra.trace_eq_of_algEquiv e]; simp [AlgEquiv.apply_symm_apply]]

private lemma goldCharSum_eq_gf16Count {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (e : F ≃ₐ[ZMod 2] GF16) (a b : F) (d : ℕ) :
    goldCharSum a b d = 2 * (gf16Count (e a).val.val (e b).val.val d : ℤ) - 16 := by
  conv_lhs =>
    rw [← e.symm_apply_apply a, ← e.symm_apply_apply b, goldCharSum_algEquiv_gf16,
      ← gf16Count_eq_goldCharSum]

private lemma goldCharSum_witness_not_mem {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (e : F ≃ₐ[ZMod 2] GF16) {a b d : ℕ} (ha16 : a < 16) (hb16 : b < 16)
    (hne : let s : ℤ := 2 * (gf16Count a b d : ℤ) - 17; s ≠ -1 ∧ s ≠ -9 ∧ s ≠ 7) :
    goldCharSum (e.symm ⟨⟨a, ha16⟩⟩) (e.symm ⟨⟨b, hb16⟩⟩) d - 1 ∉
      ({-1, -9, 7} : Finset ℤ) := by
  rw [goldCharSum_eq_gf16Count e, e.apply_symm_apply, e.apply_symm_apply]
  change 2 * (gf16Count a b d : ℤ) - 16 - 1 ∉ _
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro (h | h | h) <;>
    [exact hne.1 (by linarith); exact hne.2.1 (by linarith); exact hne.2.2 (by linarith)]

/-- Over any finite field `F` of characteristic `2` and cardinality `16`, NO decimation
`d ∈ {1..14}` produces three-valued cross-correlations in `{-1, -9, 7}` over all nonzero pairs. -/
theorem not_threeValued_goldCharSum_of_card_eq_sixteen {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hcard : Fintype.card F = 16) {d : ℕ} (hd : d ∈ Finset.Icc 1 14) :
    ∃ a b : F, a ≠ 0 ∧ goldCharSum a b d - 1 ∉ ({-1, -9, 7} : Finset ℤ) := by
  let e : F ≃ₐ[ZMod 2] GF16 := FiniteField.algEquivOfCardEq 2 (hcard.trans gf16_card.symm)
  obtain ⟨ha0, ha16, hb16, hne⟩ := gf16_no_threeValued_decide d hd
  refine ⟨e.symm ⟨⟨(gf16Witness d).1, ha16⟩⟩, e.symm ⟨⟨(gf16Witness d).2, hb16⟩⟩, fun h ↦ by
    have := congrArg (fun z : GF16 ↦ z.val.val) (by simpa using congrArg e h :
      (⟨⟨(gf16Witness d).1, ha16⟩⟩ : GF16) = 0)
    change (gf16Witness d).1 = 0 at this; omega, goldCharSum_witness_not_mem e ha16 hb16 hne⟩

/-- Over `GaloisField 2 4`, NO decimation `d ∈ {1..14}` produces three-valued cross-correlations
`{-1, -9, 7}`. -/
theorem not_threeValued_goldCharSum_galoisField_four {d : ℕ} (hd : d ∈ Finset.Icc 1 14) :
    ∃ a b : GaloisField 2 4, a ≠ 0 ∧ let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite _
      goldCharSum a b d - 1 ∉ ({-1, -9, 7} : Finset ℤ) := by
  let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite _
  exact not_threeValued_goldCharSum_of_card_eq_sixteen
    (by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)]; norm_num) hd

/-- Over any finite field `F` of characteristic `2` and cardinality `16`, for every decimation
`d ∈ {1..14}` and primitive element `α`, `goldFamily α d` fails to have all distinct-column
inner products in `{-1/15, -9/15, 7/15}`. -/
theorem not_threeValued_goldFamily_of_card_eq_sixteen (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod 2) F] [NeZero (Fintype.card F - 1)] (hcard : Fintype.card F = 16)
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {d : ℕ} (hd : d ∈ Finset.Icc 1 14) :
    ∃ p q : {p : F × F // p ≠ 0}, p ≠ q ∧
      ⟪(goldFamily α d).colEuclidean p, (goldFamily α d).colEuclidean q⟫_ℝ ≠ (-1 : ℝ) / 15 ∧
      ⟪(goldFamily α d).colEuclidean p, (goldFamily α d).colEuclidean q⟫_ℝ ≠ (-9 : ℝ) / 15 ∧
      ⟪(goldFamily α d).colEuclidean p, (goldFamily α d).colEuclidean q⟫_ℝ ≠ (7 : ℝ) / 15 := by
  obtain ⟨a, b, ha, hnot⟩ := not_threeValued_goldCharSum_of_card_eq_sixteen hcard hd
  obtain ⟨p, q, hpq, hinner⟩ :=
    exists_distinct_cols_inner_eq F (by omega : 2 < Fintype.card F) hα
      (Finset.mem_Icc.mp hd).1 ha
  have hq := (hinner b).trans (by rw [show ((Fintype.card F - 1 : ℕ) : ℝ) = 15 by
    rw [hcard]; norm_num])
  refine ⟨p, q b, hpq b, ?_, ?_, ?_⟩ <;> intro heq <;> rw [heq] at hq <;>
    apply hnot <;> simp only [Finset.mem_insert, Finset.mem_singleton]
  · left; exact_mod_cast (by linarith : (goldCharSum a b d : ℝ) - 1 = -1)
  · right; left; exact_mod_cast (by linarith : (goldCharSum a b d : ℝ) - 1 = -9)
  · right; right; exact_mod_cast (by linarith : (goldCharSum a b d : ℝ) - 1 = 7)

/-- Over any characteristic-`2` field of size `16`, every coprime decimation `d ∈ {1..14}`
already fails three-valuedness `{-1, -9, 7}` at `a = 1`. -/
theorem not_threeValued_goldCharSum_one_of_card_eq_sixteen {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hcard : Fintype.card F = 16) {d : ℕ}
    (hd : d ∈ Finset.Icc 1 14) (hcop : Nat.Coprime d 15) :
    ∃ b : F, goldCharSum (1 : F) b d - 1 ∉ ({-1, -9, 7} : Finset ℤ) := by
  let e : F ≃ₐ[ZMod 2] GF16 := FiniteField.algEquivOfCardEq 2 (hcard.trans gf16_card.symm)
  obtain ⟨_, ha16, hb16, hne⟩ := gf16_no_threeValued_decide d hd
  have h1 := gf16Witness_fst_of_coprime d hd hcop
  refine ⟨e.symm ⟨⟨(gf16Witness d).2, hb16⟩⟩, ?_⟩
  rw [show (1 : F) = e.symm ⟨⟨(gf16Witness d).1, ha16⟩⟩ from
    e.injective (by rw [map_one, e.apply_symm_apply]; exact gf16_ext h1.symm)]
  exact goldCharSum_witness_not_mem e ha16 hb16 hne

/-- Over any characteristic-`2` field of size `16`, NO coprime decimation `d ∈ {1..14}` yields a
`goldFamily α d` matrix with mutual coherence `goldCorrBound 4 / (2^4 - 1) = 9 / 15`. -/
theorem mutualCoherence_goldFamily_ne_nine_div_fifteen_of_coprime (F : Type*) [Field F]
    [Fintype F] [Algebra (ZMod 2) F] [NeZero (Fintype.card F - 1)] (hcard : Fintype.card F = 16)
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1))
    {d : ℕ} (hd : d ∈ Finset.Icc 1 14) (hcop : Nat.Coprime d 15) :
    (goldFamily α d).mutualCoherence ≠ (goldCorrBound 4 : ℝ) / (2 ^ 4 - 1 : ℕ) := by
  rw [show (goldCorrBound 4 : ℝ) / (2 ^ 4 - 1 : ℕ) = 9 / 15 by
    rw [goldCorrBound_of_even (by decide)]; norm_num]
  let e : F ≃ₐ[ZMod 2] GF16 := FiniteField.algEquivOfCardEq 2 (hcard.trans gf16_card.symm)
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hN : ((Fintype.card F - 1 : ℕ) : ℝ) = 15 := by rw [hcard]; norm_num
  rcases gf16_no_coherence_nine_coprime_decide d hd hcop with hgt | hlt
  · obtain ⟨p, q, hpq, hinner⟩ :=
      exists_distinct_cols_inner_eq F (by omega : 2 < Fintype.card F) hα hdpos
        (one_ne_zero (α := F))
    have hle := Matrix.abs_inner_colEuclidean_le_mutualCoherence (goldFamily α d) (hpq 1)
    rw [norm_colEuclidean_goldFamily F, norm_colEuclidean_goldFamily F, mul_one, mul_one,
      hinner 1, hN, goldCharSum_eq_gf16Count e, map_one, gf16Count_eq_fast hd, abs_div,
      show |(15 : ℝ)| = 15 by norm_num] at hle
    have hgt' : (9 : ℝ) < |2 * (gf16CountFast 1 1 d : ℝ) - 17| := by
      exact_mod_cast (Int.natCast_natAbs _ ▸ Int.ofNat_lt.mpr hgt :
        (9 : ℤ) < |2 * (gf16CountFast 1 1 d : ℤ) - 17|)
    push_cast at hle; change |2 * (gf16CountFast 1 1 d : ℝ) - 16 - 1| / 15 ≤ _ at hle
    rw [sub_sub, show (16 : ℝ) + 1 = 17 by norm_num] at hle; linarith
  · have hbound : (goldFamily α d).mutualCoherence ≤ 8 / 15 := by
      rw [Matrix.mutualCoherence_le_iff _ (by positivity)]; intro p q hpq
      rw [norm_colEuclidean_goldFamily F, norm_colEuclidean_goldFamily F, mul_one, div_one,
        inner_colEuclidean_goldFamily_eq F hα hdpos p q, hN, abs_div,
        show |(15 : ℝ)| = 15 by norm_num]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      by_cases ha : p.val.1 + q.val.1 = 0
      · rw [ha, goldCharSum_zero_left (add_snd_ne_zero_of_add_fst_eq_zero hpq ha)]; norm_num
      · set u := e (p.val.1 + q.val.1); set v := e (p.val.2 + q.val.2)
        have hu0 : u.val.val ≠ 0 := fun h0 ↦ ha ((map_eq_zero_iff e e.injective).mp (gf16_ext h0))
        obtain ⟨hc1, hc2⟩ := hlt u.val.val (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hu0,
          Nat.lt_succ_iff.mp u.val.isLt⟩) v.val.val (Finset.mem_range.mpr v.val.isLt)
        rw [goldCharSum_eq_gf16Count e, gf16Count_eq_fast hd]; push_cast; rw [abs_le]
        constructor <;> linarith [show (5 : ℝ) ≤ (gf16CountFast u.val.val v.val.val d : ℝ) from
          by exact_mod_cast hc1, show (gf16CountFast u.val.val v.val.val d : ℝ) ≤ 12 from
          by exact_mod_cast hc2]
    linarith

end ExcludedDimensions

end InformationTheory
