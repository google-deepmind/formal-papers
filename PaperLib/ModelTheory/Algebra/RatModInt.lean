module

public import PaperLib.Computability.EffectiveAlgebra.Basic
public import PaperLib.Computability.Primrec.Arithmetic
public import PaperLib.ModelTheory.Algebra.DivisibleGroup
public import PaperLib.ModelTheory.Decidability.EffectiveProof
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.LinearOrder.EffectiveQE

import all PaperLib.ModelTheory.Decidability.EffectiveSyntax
import all TauCeti.ModelTheory.Algebra.Group.Basic

/-!
# Effective Quantifier Elimination and Decidability for `ℚ / ℤ`

This module formalizes the canonical unit-interval representative carrier
`FirstOrder.Language.group.RatModInt` for the rational circle group `ℚ / ℤ`, its additive and
multiplicative group isomorphisms with `ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)`, divisibility, exact
`m`-torsion cardinality `m`, `Primcodable` and computable group operations, its recursively
enumerable constant-expanded axiomatization `FirstOrder.Language.Theory.ratModIntWithConstants`,
computable quantifier elimination via Bézout reduction and Inclusion–Exclusion over torsion cosets,
completeness, and Szmielew-type Turing decidability (`FirstOrder.Language.Theory.IsDecidable`).

## Main declarations
- `FirstOrder.Language.group.RatModInt`, `FirstOrder.Language.group.RatModInt.equivQuotient`,
  `FirstOrder.Language.group.RatModInt.card_torsion`, `FirstOrder.Language.group.RatModIntGrp`.
- `FirstOrder.Language.group.RatModInt.instPrimcodable`,
  `FirstOrder.Language.group.RatModInt.instIsComputableAddGroup`,
  `FirstOrder.Language.group.languageEquivQuotient`.
- `FirstOrder.Language.Theory.ratModIntWithConstants`,
  `FirstOrder.Language.group.isRE_ratModIntWithConstants`,
  `FirstOrder.Language.group.ratModIntEffectiveQE`,
  `FirstOrder.Language.group.isSound_ratModIntEffectiveQE`.
- `FirstOrder.Language.group.hasQuantifierElimination_ratModIntWithConstants`,
  `FirstOrder.Language.group.isComplete_ratModIntWithConstants`,
  `FirstOrder.Language.group.isDecidable_completeTheory_ratModInt`,
  `FirstOrder.Language.group.isDecidable_completeTheory_ratModIntGrp`.

## References
- W. Szmielew, *Elementary properties of Abelian groups*, Fund. Math. 41 (1955), 203–271.
- W. Hodges, *Model Theory*, Cambridge University Press (1993), Section A.2.
* Rachel Greenfeld, Terence Tao, *Some variants of the periodic tiling conjecture*,
  arXiv:2505.06757 (2025) (source licensed under CC BY 4.0).

## Formalization notes
None.
-/

public section

open PaperLib.AddCommGroup PaperLib.AddSubgroup
namespace FirstOrder.Language.group
open FirstOrder FirstOrder.Language BoundedFormula TauCeti

/-! ### 1. Canonical Representative Carrier, Torsion Structure, and Computability of `ℚ / ℤ` -/

/-- Canonical `[0, 1)` rational representative carrier for the circle group `ℚ / ℤ`. -/
@[ext] structure RatModInt where
  /-- Underlying canonical rational representative in `[0, 1)`. -/
  val : ℚ
  /-- Nonnegativity of the canonical representative (`0 ≤ val`). -/
  nonneg : 0 ≤ val
  /-- Strict upper bound of the canonical representative (`val < 1`). -/
  lt_one : val < 1

namespace RatModInt
/-- Decidable equality on `RatModInt` induced by rational equality on canonical representatives. -/
instance instDecidableEq : DecidableEq RatModInt :=
  fun x y ↦ decidable_of_iff (x.val = y.val) RatModInt.ext_iff.symm
/-- Canonical projection `ℚ → RatModInt` sending `q` to its fractional part `Int.fract q`. -/
def ofRat (q : ℚ) : RatModInt := ⟨Int.fract q, Int.fract_nonneg q, Int.fract_lt_one q⟩
lemma ofRat_def (q : ℚ) : ofRat q = ⟨Int.fract q, Int.fract_nonneg q, Int.fract_lt_one q⟩ := by rfl
@[simp, grind =] theorem val_ofRat (q : ℚ) : (ofRat q).val = Int.fract q := by rfl
@[simp, grind =] theorem ofRat_val (x : RatModInt) : ofRat x.val = x :=
  RatModInt.ext (Int.fract_eq_self.mpr ⟨x.nonneg, x.lt_one⟩)
/-- Two rationals differ by an integer iff they have equal fractional parts. -/
theorem sub_mem_zmultiples_one_iff {q₁ q₂ : ℚ} :
    q₁ - q₂ ∈ AddSubgroup.zmultiples (1 : ℚ) ↔ Int.fract q₁ = Int.fract q₂ := by
  rw [AddSubgroup.mem_zmultiples_iff]
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ ⟨⌊q₁⌋ - ⌊q₂⌋, ?_⟩⟩
  · have hz' : (z : ℚ) = q₁ - q₂ := by simpa using hz
    rw [show q₁ = q₂ + (z : ℚ) by linarith, Int.fract_add_intCast]
  · simp only [zsmul_one, Int.cast_sub]
    have h₁ : Int.fract q₁ = q₁ - ⌊q₁⌋ := rfl; have h₂ : Int.fract q₂ = q₂ - ⌊q₂⌋ := rfl; linarith
/-- Two rationals have equal `ofRat` image iff their difference lies in `zmultiples (1 : ℚ)`. -/
theorem ofRat_eq_ofRat_iff {q₁ q₂ : ℚ} :
    ofRat q₁ = ofRat q₂ ↔ q₁ - q₂ ∈ AddSubgroup.zmultiples (1 : ℚ) := by
  rw [RatModInt.ext_iff, val_ofRat, val_ofRat, sub_mem_zmultiples_one_iff]
private lemma mem_zmultiples_one_of_int (z : ℤ) {q : ℚ} (hq : (z : ℚ) = q) :
    q ∈ AddSubgroup.zmultiples (1 : ℚ) := ⟨z, by simpa using hq⟩
/-- Canonical `AddCommGroup` structure on `RatModInt` given by addition modulo `1`. -/
instance instAddCommGroup : AddCommGroup RatModInt where
  zero := ⟨0, le_rfl, zero_lt_one⟩
  add x y := ofRat (x.val + y.val)
  neg x := ofRat (-x.val)
  sub x y := ofRat (x.val - y.val)
  nsmul n x := ofRat (n • x.val)
  zsmul z x := ofRat (z • x.val)
  add_assoc x y z := ofRat_eq_ofRat_iff.mpr (by
    change (Int.fract (x.val + y.val) + z.val) - (x.val + Int.fract (y.val + z.val)) ∈ _
    refine mem_zmultiples_one_of_int (⌊y.val + z.val⌋ - ⌊x.val + y.val⌋) ?_
    have h1 : Int.fract (x.val + y.val) = x.val + y.val - ⌊x.val + y.val⌋ := rfl
    have h2 : Int.fract (y.val + z.val) = y.val + z.val - ⌊y.val + z.val⌋ := rfl
    push_cast; linarith)
  zero_add x := by change ofRat (0 + x.val) = x; rw [zero_add, ofRat_val]
  add_zero x := by change ofRat (x.val + 0) = x; rw [add_zero, ofRat_val]
  neg_add_cancel x := by
    change ofRat (Int.fract (-x.val) + x.val) = ⟨0, le_rfl, zero_lt_one⟩
    rw [show (⟨0, le_rfl, zero_lt_one⟩ : RatModInt) = ofRat 0 by ext; simp]
    refine ofRat_eq_ofRat_iff.mpr (mem_zmultiples_one_of_int (-⌊-x.val⌋) ?_)
    have h1 : Int.fract (-x.val) = -x.val - ⌊-x.val⌋ := rfl; push_cast; linarith
  add_comm x y := by change ofRat (x.val + y.val) = ofRat (y.val + x.val); rw [add_comm]
  sub_eq_add_neg x y := ofRat_eq_ofRat_iff.mpr (by
    change (x.val - y.val) - (x.val + Int.fract (-y.val)) ∈ _
    refine mem_zmultiples_one_of_int ⌊-y.val⌋ ?_
    have h1 : Int.fract (-y.val) = -y.val - ⌊-y.val⌋ := rfl; linarith)
  nsmul_zero x := by change ofRat ((0 : ℕ) • x.val) = ⟨0, le_rfl, zero_lt_one⟩; ext; simp
  nsmul_succ n x := ofRat_eq_ofRat_iff.mpr (by
    change ((n + 1 : ℕ) • x.val) - (Int.fract (n • x.val) + x.val) ∈ _
    refine mem_zmultiples_one_of_int ⌊n • x.val⌋ ?_
    have h1 : Int.fract (n • x.val) = n • x.val - ⌊n • x.val⌋ := rfl
    rw [add_nsmul, one_nsmul, h1]; ring)
  zsmul_zero' x := by change ofRat ((0 : ℤ) • x.val) = ⟨0, le_rfl, zero_lt_one⟩; ext; simp
  zsmul_succ' n x := ofRat_eq_ofRat_iff.mpr (by
    change ((n.succ : ℤ) • x.val) - (Int.fract ((n : ℤ) • x.val) + x.val) ∈ _
    refine mem_zmultiples_one_of_int ⌊(n : ℤ) • x.val⌋ ?_
    have h1 : Int.fract ((n : ℤ) • x.val) = (n : ℤ) • x.val - ⌊(n : ℤ) • x.val⌋ := rfl
    have hs : (n.succ : ℤ) = (n : ℤ) + 1 := rfl; rw [hs, add_zsmul, one_zsmul, h1]; ring)
  zsmul_neg' n x := ofRat_eq_ofRat_iff.mpr (by
    change (Int.negSucc n • x.val) - (-Int.fract ((n.succ : ℤ) • x.val)) ∈ _
    refine mem_zmultiples_one_of_int (-⌊(n.succ : ℤ) • x.val⌋) ?_
    have h1 : Int.fract ((n.succ : ℤ) • x.val) =
        (n.succ : ℤ) • x.val - ⌊(n.succ : ℤ) • x.val⌋ := rfl
    rw [Int.negSucc_eq n, neg_zsmul, h1]; push_cast; ring)
@[simp, grind =] theorem val_zero : (0 : RatModInt).val = 0 := by rfl
@[simp, grind =] theorem val_add (x y : RatModInt) : (x + y).val = Int.fract (x.val + y.val) := by
  rfl
@[simp, grind =] theorem val_neg (x : RatModInt) : (-x).val = Int.fract (-x.val) := by rfl
@[simp, grind =] theorem val_sub (x y : RatModInt) : (x - y).val = Int.fract (x.val - y.val) := by
  rfl
@[simp, grind =] theorem val_nsmul (n : ℕ) (x : RatModInt) :
    (n • x).val = Int.fract (n • x.val) := by rfl
@[simp, grind =] theorem val_zsmul (z : ℤ) (x : RatModInt) :
    (z • x).val = Int.fract (z • x.val) := by rfl
@[simp, grind =] theorem ofRat_zero : ofRat 0 = 0 := by ext; simp
@[simp, grind =] theorem ofRat_intCast (z : ℤ) : ofRat (z : ℚ) = 0 := by
  rw [← ofRat_zero, ofRat_eq_ofRat_iff, sub_zero]; exact ⟨z, by simp⟩
@[simp, grind =] theorem ofRat_natCast (n : ℕ) : ofRat (n : ℚ) = 0 := by
  simpa using ofRat_intCast (n : ℤ)
@[simp, grind =] theorem ofRat_one : ofRat 1 = 0 := by simpa using ofRat_natCast 1
@[simp, grind =] theorem ofRat_add (q₁ q₂ : ℚ) : ofRat (q₁ + q₂) = ofRat q₁ + ofRat q₂ :=
  ofRat_eq_ofRat_iff.mpr (mem_zmultiples_one_of_int (⌊q₁⌋ + ⌊q₂⌋) (by
    have h1 : Int.fract q₁ = q₁ - ⌊q₁⌋ := rfl; have h2 : Int.fract q₂ = q₂ - ⌊q₂⌋ := rfl
    change ((⌊q₁⌋ + ⌊q₂⌋ : ℤ) : ℚ) = (q₁ + q₂) - (Int.fract q₁ + Int.fract q₂)
    push_cast; linarith))
/-- Bundled additive group homomorphism `ℚ →+ RatModInt` given by `ofRat`. -/
def ofRatAddHom : ℚ →+ RatModInt := ⟨⟨ofRat, ofRat_zero⟩, ofRat_add⟩
lemma ofRatAddHom_def : (ofRatAddHom : ℚ → RatModInt) = ofRat := by rfl
@[simp, grind =] theorem ofRatAddHom_apply (q : ℚ) : ofRatAddHom q = ofRat q := by rfl
@[simp, grind =] theorem ofRat_neg (q : ℚ) : ofRat (-q) = -ofRat q := ofRatAddHom.map_neg q
@[simp, grind =] theorem ofRat_sub (q₁ q₂ : ℚ) : ofRat (q₁ - q₂) = ofRat q₁ - ofRat q₂ :=
  ofRatAddHom.map_sub q₁ q₂
@[grind =] theorem ofRat_nsmul (n : ℕ) (q : ℚ) : ofRat (n • q) = n • ofRat q :=
  map_nsmul ofRatAddHom n q
@[grind =] theorem ofRat_zsmul (z : ℤ) (q : ℚ) : ofRat (z • q) = z • ofRat q :=
  map_zsmul ofRatAddHom z q
/-- `ofRat` is surjective (`ofRat x.val = x`). -/
theorem ofRat_surjective : Function.Surjective ofRat := fun x ↦ ⟨x.val, ofRat_val x⟩
/-- The kernel of `ofRatAddHom : ℚ →+ RatModInt` is `AddSubgroup.zmultiples (1 : ℚ)`. -/
theorem ker_ofRatAddHom : ofRatAddHom.ker = AddSubgroup.zmultiples (1 : ℚ) := by
  ext q; rw [AddMonoidHom.mem_ker, ofRatAddHom_apply, ← ofRat_zero, ofRat_eq_ofRat_iff, sub_zero]
/-- Canonical additive group isomorphism `RatModInt ≃+ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))`. -/
def equivQuotient : RatModInt ≃+ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) where
  toFun x := QuotientAddGroup.mk x.val
  invFun := QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ)) ofRatAddHom fun q hq ↦ by
    rwa [← ker_ofRatAddHom, AddMonoidHom.mem_ker] at hq
  left_inv x := ofRat_val x
  right_inv q := by
    induction q using QuotientAddGroup.induction_on with
    | H q =>
      change QuotientAddGroup.mk (Int.fract q) = QuotientAddGroup.mk q
      rw [QuotientAddGroup.eq]; refine mem_zmultiples_one_of_int ⌊q⌋ ?_
      have h1 : Int.fract q = q - ⌊q⌋ := rfl; linarith
  map_add' x y := by
    change QuotientAddGroup.mk (Int.fract (x.val + y.val)) =
      QuotientAddGroup.mk x.val + QuotientAddGroup.mk y.val
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
    refine mem_zmultiples_one_of_int ⌊x.val + y.val⌋ ?_
    have h1 : Int.fract (x.val + y.val) = x.val + y.val - ⌊x.val + y.val⌋ := rfl; linarith
lemma equivQuotient_def (x : RatModInt) : equivQuotient x = QuotientAddGroup.mk x.val := by rfl
@[simp, grind =] theorem equivQuotient_apply (x : RatModInt) :
    equivQuotient x = QuotientAddGroup.mk x.val := by rfl
@[simp, grind =] theorem equivQuotient_symm_mk (q : ℚ) :
    equivQuotient.symm (QuotientAddGroup.mk q) = ofRat q := by rfl
@[grind =] theorem equivQuotient_ofRat (q : ℚ) :
    equivQuotient (ofRat q) = QuotientAddGroup.mk q :=
  equivQuotient.symm.injective (by rw [equivQuotient.symm_apply_apply, equivQuotient_symm_mk])
/-- `RatModInt` is nontrivial (`ofRat (1 / 2) ≠ 0`). -/
instance instNontrivial : Nontrivial RatModInt := ⟨⟨ofRat (1 / 2), 0, fun h ↦ by
  have hv := congrArg RatModInt.val h
  rw [val_ofRat, val_zero, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩] at hv
  norm_num at hv⟩⟩
/-- `RatModInt` is infinite, witnessed by `k ↦ ofRat (1 / (k + 2))`. -/
instance instInfinite : Infinite RatModInt := by
  refine Infinite.of_injective (fun k : ℕ ↦ ofRat (1 / ((k : ℚ) + 2))) fun i j hij ↦ ?_
  have hi : 0 ≤ (1 : ℚ) / ((i : ℚ) + 2) ∧ (1 : ℚ) / ((i : ℚ) + 2) < 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hj : 0 ≤ (1 : ℚ) / ((j : ℚ) + 2) ∧ (1 : ℚ) / ((j : ℚ) + 2) < 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hv := congrArg RatModInt.val hij
  rw [val_ofRat, val_ofRat, Int.fract_eq_self.mpr hi, Int.fract_eq_self.mpr hj,
    one_div, one_div, inv_inj] at hv
  exact Nat.cast_injective (R := ℚ) (by linarith)
/-- `RatModInt` is divisible: for `m > 0` and `x`, there exists `y` with `m • y = x`. -/
theorem exists_nsmul_eq {m : ℕ} (hm : 0 < m) (x : RatModInt) : ∃ y : RatModInt, m • y = x :=
  ⟨ofRat (x.val / (m : ℚ)), by
    rw [← ofRat_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'), ofRat_val]⟩
/-- `PaperLib.AddCommGroup.IsDivisible` instance on `RatModInt`. -/
instance instIsDivisible : PaperLib.AddCommGroup.IsDivisible RatModInt :=
  ⟨fun x {_} hm ↦ exists_nsmul_eq hm x⟩
/-- The `k`-th canonical `m`-torsion element `(k : ℚ) / m mod 1` of `RatModInt`. -/
def ofFinTorsion (m : ℕ) (k : Fin m) : RatModInt := ofRat ((k.val : ℚ) / (m : ℚ))
lemma ofFinTorsion_def (m : ℕ) (k : Fin m) :
    ofFinTorsion m k = ofRat ((k.val : ℚ) / (m : ℚ)) := by rfl
@[simp, grind =] theorem val_ofFinTorsion {m : ℕ} (k : Fin m) :
    (ofFinTorsion m k).val = (k.val : ℚ) / (m : ℚ) := by
  have hm : (0 : ℚ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos k).ne')
  exact Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hm).mpr (Nat.cast_lt.mpr k.isLt)⟩
@[simp, grind =] theorem nsmul_ofFinTorsion (m : ℕ) (k : Fin m) : m • ofFinTorsion m k = 0 := by
  have hm : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos k).ne'
  rw [ofFinTorsion_def, ← ofRat_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hm, ofRat_natCast]
/-- `ofFinTorsion m : Fin m → RatModInt` is injective for every `m : ℕ`. -/
theorem ofFinTorsion_injective (m : ℕ) : Function.Injective (ofFinTorsion m) := fun i j hij ↦ by
  have hv := congrArg RatModInt.val hij
  rw [val_ofFinTorsion, val_ofFinTorsion, div_left_inj₀ (Nat.cast_ne_zero.mpr (Fin.pos i).ne')]
    at hv
  exact Fin.ext (Nat.cast_injective (R := ℚ) hv)
/-- Characterization of `m`-torsion (`m > 0`): `m • x = 0 ↔ ∃ k : Fin m, x = ofFinTorsion m k`. -/
theorem nsmul_eq_zero_iff {m : ℕ} (hm : 0 < m) (x : RatModInt) :
    m • x = 0 ↔ ∃ k : Fin m, x = ofFinTorsion m k := by
  refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ nsmul_ofFinTorsion m k⟩
  have hmem : (m : ℚ) * x.val - 0 ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rw [← ofRat_eq_ofRat_iff, ofRat_zero, ← nsmul_eq_mul, ofRat_nsmul, ofRat_val, hx]
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp (sub_zero ((m : ℚ) * x.val) ▸ hmem)
  have hz' : (z : ℚ) = (m : ℚ) * x.val := by simpa using hz
  have hm_pos : (0 : ℚ) < m := Nat.cast_pos.mpr hm
  have hz_nonneg : 0 ≤ z := by
    exact_mod_cast (hz'.symm ▸ mul_nonneg hm_pos.le x.nonneg : (0 : ℚ) ≤ z)
  have hz_lt : z < (m : ℤ) := by
    exact_mod_cast (show (z : ℚ) < m by
      calc (z : ℚ) = (m : ℚ) * x.val := hz'
        _ < (m : ℚ) * 1 := mul_lt_mul_of_pos_left x.lt_one hm_pos
        _ = m := mul_one _)
  refine ⟨⟨z.toNat, by omega⟩, RatModInt.ext ?_⟩
  rw [val_ofFinTorsion, eq_div_iff hm_pos.ne', mul_comm, ← hz']
  exact_mod_cast (Int.toNat_of_nonneg hz_nonneg).symm
/-- Explicit equivalence `{x : RatModInt // m • x = 0} ≃ Fin m` for `m > 0`. -/
noncomputable def torsionEquivFin (m : ℕ) (hm : 0 < m) : {x : RatModInt // m • x = 0} ≃ Fin m :=
  (Equiv.ofBijective (fun k : Fin m ↦ (⟨ofFinTorsion m k, nsmul_ofFinTorsion m k⟩ :
      {x : RatModInt // m • x = 0}))
    ⟨fun _ _ h ↦ ofFinTorsion_injective m (congrArg Subtype.val h),
      fun ⟨x, hx⟩ ↦ by obtain ⟨k, rfl⟩ := (nsmul_eq_zero_iff hm x).mp hx; exact ⟨k, rfl⟩⟩).symm
@[simp, grind =] theorem torsionEquivFin_symm_apply {m : ℕ} (hm : 0 < m) (k : Fin m) :
    ((torsionEquivFin m hm).symm k).val = ofFinTorsion m k := by rfl
/-- For `m > 0`, `{x : RatModInt // m • x = 0}` has exact cardinality `m`. -/
theorem card_torsion (m : ℕ) (hm : 0 < m) : Nat.card {x : RatModInt // m • x = 0} = m := by
  rw [Nat.card_congr (torsionEquivFin m hm), Nat.card_fin]
/-- Bijection between `RatModInt` and `{p : ℕ × ℕ // p.1 < p.2 ∧ p.1.Coprime p.2}`. -/
def equivReducedNatPair : RatModInt ≃ {p : ℕ × ℕ // p.1 < p.2 ∧ p.1.Coprime p.2} where
  toFun x := ⟨(x.val.num.toNat, x.val.den), by
    have hnn : 0 ≤ x.val.num := Rat.num_nonneg.mpr x.nonneg
    have hd : (0 : ℚ) < x.val.den := Nat.cast_pos.mpr x.val.den_pos
    have hlt : x.val.num < (x.val.den : ℤ) := by
      exact_mod_cast ((div_lt_one hd).mp (x.val.num_div_den.symm ▸ x.lt_one) :
        (x.val.num : ℚ) < x.val.den)
    exact ⟨by omega, (show x.val.num.natAbs = x.val.num.toNat by omega) ▸ x.val.reduced⟩⟩
  invFun p := ⟨⟨(p.val.1 : ℤ), p.val.2,
      (Nat.zero_lt_of_lt p.property.1).ne', by simpa using p.property.2⟩,
    Rat.num_nonneg.mp (Int.natCast_nonneg p.val.1), by
      let q : ℚ := ⟨(p.val.1 : ℤ), p.val.2,
          (Nat.zero_lt_of_lt p.property.1).ne', by simpa using p.property.2⟩
      change q < 1; rw [← q.num_div_den, div_lt_one (Nat.cast_pos.mpr
          (Nat.zero_lt_of_lt p.property.1))]
      exact Nat.cast_lt.mpr p.property.1⟩
  left_inv x := by ext1; exact Rat.ext (Int.toNat_of_nonneg (Rat.num_nonneg.mpr x.nonneg)) rfl
  right_inv p := by ext <;> simp
/-- Explicit `Primcodable` instance on `RatModInt` via reduced proper fraction pairs. -/
instance instPrimcodable : Primcodable RatModInt :=
  let instSub : Primcodable {p : ℕ × ℕ // p.1 < p.2 ∧ p.1.Coprime p.2} :=
    Primcodable.subtype ((Primrec.nat_lt.comp Primrec.fst Primrec.snd).and Primrec.nat_coprime)
  @Primcodable.ofEquiv _ _ instSub equivReducedNatPair
/-- Extracting the canonical rational representative `val : RatModInt → ℚ` is computable. -/
theorem computable_val : Computable RatModInt.val := by
  let _ : Primcodable {p : ℕ × ℕ // p.1 < p.2 ∧ p.1.Coprime p.2} :=
    Primcodable.subtype ((Primrec.nat_lt.comp Primrec.fst Primrec.snd).and Primrec.nat_coprime)
  have hpair : Primrec fun x : RatModInt ↦ (equivReducedNatPair x).val :=
    Primrec.subtypeVal.comp (Primrec.of_equiv (e := equivReducedNatPair))
  refine (Computability.computable_divInt.comp
    (Computability.primrec_int_ofNat.to_comp.comp (Primrec.fst.comp hpair).to_comp)
    (Computability.primrec_int_ofNat.to_comp.comp (Primrec.snd.comp hpair).to_comp)).of_eq
    fun x ↦ ?_
  change Rat.divInt (x.val.num.toNat : ℤ) (x.val.den : ℤ) = x.val
  rw [Int.toNat_of_nonneg (Rat.num_nonneg.mpr x.nonneg), Rat.num_divInt_den]
private lemma computable_rat_floor : Computable (Int.floor : ℚ → ℤ) := by
  have hc : Computable fun p : ℚ × ℕ ↦ ((Denumerable.ofNat ℤ p.2 : ℤ) : ℚ) :=
    Computability.computable_rat_ofInt.comp ((Primrec.ofNat ℤ).to_comp.comp Computable.snd)
  have hle : ComputablePred fun p : ℚ × ℕ ↦ ((Denumerable.ofNat ℤ p.2 : ℤ) : ℚ) ≤ p.1 :=
    computablePred_comp Computability.computablePred_rat_le (hc.pair Computable.fst)
  have hlt : ComputablePred fun p : ℚ × ℕ ↦ p.1 < ((Denumerable.ofNat ℤ p.2 : ℤ) : ℚ) + 1 :=
    computablePred_comp Computability.computablePred_rat_lt
      (Computable.fst.pair (Computability.computable_rat_add.comp hc (Computable.const (1 : ℚ))))
  have hex : ∀ q : ℚ, ∃ n : ℕ, ((Denumerable.ofNat ℤ n : ℤ) : ℚ) ≤ q ∧
      q < ((Denumerable.ofNat ℤ n : ℤ) : ℚ) + 1 := fun q ↦
    ⟨@Encodable.encode ℤ Int.encodable ⌊q⌋, by
      rw [show Denumerable.ofNat ℤ (@Encodable.encode ℤ Int.encodable ⌊q⌋) = ⌊q⌋ from
        Equiv.intEquivNat.symm_apply_apply ⌊q⌋]
      exact ⟨Int.floor_le q, Int.lt_floor_add_one q⟩⟩
  exact ((Primrec.ofNat ℤ).to_comp.comp
    (Computable.find (computablePred_and hle hlt) hex)).of_eq fun q ↦
      (Int.floor_eq_iff.mpr (Nat.find_spec (hex q))).symm
private lemma computable_rat_fract : Computable (Int.fract : ℚ → ℚ) :=
  (Computability.computable_rat_sub.comp Computable.id
    (Computability.computable_rat_ofInt.comp computable_rat_floor)).of_eq fun _ ↦ rfl
private lemma computable_of_computable_val {α : Type*} [Primcodable α]
    {f : α → RatModInt} (hf : Computable fun a ↦ (f a).val) : Computable f := by
  have hpred : ComputablePred fun p : α × ℕ ↦
      (((Encodable.decode (α := RatModInt) p.2).map fun x ↦
        decide (x.val = (f p.1).val)).getD false) = true :=
    Computable.computablePred <| Computable.option_getD
      (Computable.option_map ((Primrec.decode (α := RatModInt)).to_comp.comp Computable.snd)
        (Computable.computablePred_eq (computable_val.comp Computable.snd)
          (hf.comp (Computable.fst.comp Computable.fst))).decide.to₂) (Computable.const false)
  have hex : ∀ a : α, ∃ n : ℕ, (((Encodable.decode (α := RatModInt) n).map fun x ↦
      decide (x.val = (f a).val)).getD false) = true :=
    fun a ↦ ⟨Encodable.encode (f a), by simp [Encodable.encodek]⟩
  refine (Computable.option_getD
    ((Primrec.decode (α := RatModInt)).to_comp.comp (Computable.find hpred hex))
    (Computable.const (0 : RatModInt))).of_eq fun a ↦ ?_
  have hspec := Nat.find_spec (hex a)
  cases hd : Encodable.decode (α := RatModInt) (Nat.find (hex a)) with
  | none => simp [hd] at hspec
  | some x =>
    simp only [hd, Option.map_some, Option.getD_some, decide_eq_true_eq] at hspec ⊢
    exact RatModInt.ext hspec
/-- The canonical projection `ofRat : ℚ → RatModInt` is computable. -/
theorem computable_ofRat : Computable ofRat := computable_of_computable_val computable_rat_fract
/-- `RatModInt` is a computable additive group under `instPrimcodable`. -/
instance instIsComputableAddGroup : IsComputableAddGroup RatModInt :=
  isComputableAddGroup_iff.mpr
    ⟨computable_of_computable_val (computable_rat_fract.comp
      (Computability.computable_rat_add.comp (computable_val.comp Computable.fst)
        (computable_val.comp Computable.snd))),
    computable_of_computable_val
      (computable_rat_fract.comp (Computability.computable_rat_neg.comp computable_val))⟩
/-- `Multiplicative RatModInt` is a computable group. -/
instance instIsComputableGroupMultiplicative : IsComputableGroup (Multiplicative RatModInt) :=
  isComputableGroup_iff.mpr
    ⟨(Primrec.of_equiv_symm (e := Multiplicative.toAdd)).to_comp.comp
      (computable₂_add.comp
        ((Primrec.of_equiv (e := Multiplicative.toAdd)).to_comp.comp Computable.fst)
        ((Primrec.of_equiv (e := Multiplicative.toAdd)).to_comp.comp Computable.snd)),
    (Primrec.of_equiv_symm (e := Multiplicative.toAdd)).to_comp.comp
      (computable_neg.comp (Primrec.of_equiv (e := Multiplicative.toAdd)).to_comp)⟩
end RatModInt

/-- Multiplicative quotient carrier `Multiplicative (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))`. -/
abbrev RatModIntGrp : Type := Multiplicative (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))
/-- Multiplicative group isomorphism `Multiplicative RatModInt ≃* RatModIntGrp`. -/
def mulEquivQuotient : Multiplicative RatModInt ≃* RatModIntGrp :=
  AddEquiv.toMultiplicative RatModInt.equivQuotient
lemma mulEquivQuotient_def :
    mulEquivQuotient = AddEquiv.toMultiplicative RatModInt.equivQuotient := by rfl
@[simp, grind =] theorem mulEquivQuotient_apply (x : Multiplicative RatModInt) :
    mulEquivQuotient x =
      Multiplicative.ofAdd (RatModInt.equivQuotient (Multiplicative.toAdd x)) := by rfl
@[simp, grind =] theorem mulEquivQuotient_symm_apply (y : RatModIntGrp) :
    mulEquivQuotient.symm y =
      Multiplicative.ofAdd (RatModInt.equivQuotient.symm (Multiplicative.toAdd y)) := by rfl
/-- Non-orphan canonical `Language.group.Structure` instance on `Multiplicative RatModInt`. -/
instance instGroupStructureMultiplicativeRatModInt :
    Language.group.Structure (Multiplicative RatModInt) :=
  TauCeti.Group.structureOfGroup (Multiplicative RatModInt)
section QuotientLanguageEquiv
attribute [local instance] TauCeti.Group.structureOfGroup
/-- First-order `Language.group`-isomorphism `Multiplicative RatModInt ≃[...] RatModIntGrp`. -/
def languageEquivQuotient : Multiplicative RatModInt ≃[Language.group] RatModIntGrp :=
  groupLanguageEquiv.symm mulEquivQuotient
end QuotientLanguageEquiv

/-! ### 2. Constant-Expanded Language, Explicit RE Axiomatization, and Model Extraction -/

/-- Group language expanded by constants for every element of `Multiplicative RatModInt`. -/
abbrev ratModIntLang : Language.{0, 0} := Language.group[[Multiplicative RatModInt]]
/-- Constant term in `ratModIntLang` naming `a : Multiplicative RatModInt`. -/
def ratModIntConst (a : Multiplicative RatModInt) {α : Type*} : ratModIntLang.Term α :=
  (Language.group.con a).term
lemma ratModIntConst_def (a : Multiplicative RatModInt) {α : Type*} :
    (ratModIntConst a : ratModIntLang.Term α) = (Language.group.con a).term := by rfl
/-- Right-associated natural-number power `t ^ n` on `ratModIntLang.Term α`. -/
def ratModIntTermNpow {α : Type*} (t : ratModIntLang.Term α) : ℕ → ratModIntLang.Term α
  | 0 => 1
  | n + 1 => ratModIntTermNpow t n * t
/-- Non-orphan `Pow` instance for natural exponents on `ratModIntLang.Term α`. -/
instance instPowRatModIntTermNat {α : Type*} : Pow (ratModIntLang.Term α) ℕ := ⟨ratModIntTermNpow⟩
lemma ratModIntTermNpow_def {α : Type*} (t : ratModIntLang.Term α) (n : ℕ) :
    t ^ n = ratModIntTermNpow t n := by rfl
@[simp, grind =] theorem ratModIntTermNpow_zero {α : Type*} (t : ratModIntLang.Term α) :
    ratModIntTermNpow t 0 = 1 := by rfl
@[simp, grind =] theorem ratModIntTermNpow_succ {α : Type*} (t : ratModIntLang.Term α) (n : ℕ) :
    ratModIntTermNpow t (n + 1) = ratModIntTermNpow t n * t := by rfl
/-- Integer power `t ^ z` on `ratModIntLang.Term α`. -/
def ratModIntTermZpow {α : Type*} (t : ratModIntLang.Term α) : ℤ → ratModIntLang.Term α
  | .ofNat n => ratModIntTermNpow t n
  | .negSucc n => (ratModIntTermNpow t (n + 1))⁻¹
/-- Non-orphan `Pow` instance for integer exponents on `ratModIntLang.Term α`. -/
instance instPowRatModIntTermInt {α : Type*} : Pow (ratModIntLang.Term α) ℤ := ⟨ratModIntTermZpow⟩
lemma ratModIntTermZpow_def {α : Type*} (t : ratModIntLang.Term α) (z : ℤ) :
    t ^ z = ratModIntTermZpow t z := by rfl
@[simp, grind =] theorem ratModIntTermZpow_natCast {α : Type*} (t : ratModIntLang.Term α) (n : ℕ) :
    ratModIntTermZpow t (n : ℤ) = ratModIntTermNpow t n := by rfl
@[simp, grind =] theorem ratModIntTermZpow_negSucc {α : Type*} (t : ratModIntLang.Term α) (n : ℕ) :
    ratModIntTermZpow t (.negSucc n) = (ratModIntTermNpow t (n + 1))⁻¹ := by rfl

section RealizeRatModIntTermPow
variable {G : Type*} [Group G] [(Language.constantsOn (Multiplicative RatModInt)).Structure G]
attribute [local instance] TauCeti.Group.structureOfGroup
@[simp, grind =] theorem realize_ratModIntConst {α : Type*} (v : α → G)
    (a : Multiplicative RatModInt) :
    (ratModIntConst a : ratModIntLang.Term α).realize v = (Language.group.con a : G) :=
  Term.realize_constants
@[simp, grind =] theorem realize_ratModIntTermNpow {α : Type*} (v : α → G)
    (t : ratModIntLang.Term α) (n : ℕ) : (t ^ n).realize v = (t.realize v) ^ n := by
  rw [ratModIntTermNpow_def]; induction n with
  | zero => rw [ratModIntTermNpow_zero, TauCeti.Group.realize_coeff_one, pow_zero]
  | succ n ih => rw [ratModIntTermNpow_succ, TauCeti.Group.realize_coeff_mul, ih, pow_succ]
@[simp, grind =] theorem realize_ratModIntTermZpow {α : Type*} (v : α → G)
    (t : ratModIntLang.Term α) (z : ℤ) : (t ^ z).realize v = (t.realize v) ^ z := by
  rw [ratModIntTermZpow_def]; cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, ratModIntTermZpow_natCast, zpow_natCast, ← ratModIntTermNpow_def,
      realize_ratModIntTermNpow]
  | negSucc n =>
    rw [ratModIntTermZpow_negSucc, TauCeti.Group.realize_coeff_inv, zpow_negSucc,
      ← ratModIntTermNpow_def, realize_ratModIntTermNpow]
end RealizeRatModIntTermPow

/-- The `(n + 1)`-divisibility axiom `∀ x ∃ y, y ^ (n + 1) = x` in `ratModIntLang`. -/
def ratModIntDivisibleSentence (n : ℕ) : ratModIntLang.Sentence :=
  ∀' ∃' ((((&1 : ratModIntLang.Term (Empty ⊕ Fin 2)) ^ (n + 1)) =' &0))
lemma ratModIntDivisibleSentence_def (n : ℕ) : ratModIntDivisibleSentence n =
    ∀' ∃' ((((&1 : ratModIntLang.Term (Empty ⊕ Fin 2)) ^ (n + 1)) =' &0)) := by rfl
/-- The `(n + 1)`-torsion characterization sentence in `ratModIntLang`. -/
def ratModIntTorsionSentence (n : ℕ) : ratModIntLang.Sentence :=
  ∀' ((((&0 : ratModIntLang.Term (Empty ⊕ Fin 1)) ^ (n + 1)) =' 1) ⇔
    listSup ((List.finRange (n + 1)).map fun k ↦ (&0 : ratModIntLang.Term (Empty ⊕ Fin 1)) ='
      ratModIntConst (Multiplicative.ofAdd (RatModInt.ofFinTorsion (n + 1) k))))
lemma ratModIntTorsionSentence_def (n : ℕ) : ratModIntTorsionSentence n =
    ∀' ((((&0 : ratModIntLang.Term (Empty ⊕ Fin 1)) ^ (n + 1)) =' 1) ⇔
      listSup ((List.finRange (n + 1)).map fun k ↦ (&0 : ratModIntLang.Term (Empty ⊕ Fin 1)) ='
        ratModIntConst (Multiplicative.ofAdd (RatModInt.ofFinTorsion (n + 1) k)))) := by rfl
/-- Constant identity diagram axiom `c_1 = 1` in `ratModIntLang`. -/
def ratModIntConstOneSentence : ratModIntLang.Sentence :=
  (ratModIntConst 1 : ratModIntLang.Term (Empty ⊕ Fin 0)) =' 1
/-- Constant inversion diagram axiom `c_{a⁻¹} = (c_a)⁻¹` in `ratModIntLang`. -/
def ratModIntConstInvSentence (a : Multiplicative RatModInt) : ratModIntLang.Sentence :=
  (ratModIntConst a⁻¹ : ratModIntLang.Term (Empty ⊕ Fin 0)) =' (ratModIntConst a)⁻¹
/-- Constant multiplication diagram axiom `c_{a * b} = c_a * c_b` in `ratModIntLang`. -/
def ratModIntConstMulSentence
    (p : Multiplicative RatModInt × Multiplicative RatModInt) : ratModIntLang.Sentence :=
  (ratModIntConst (p.1 * p.2) : ratModIntLang.Term (Empty ⊕ Fin 0)) ='
    (ratModIntConst p.1 * ratModIntConst p.2)
/-- Quantifier-free constant diagram of `Multiplicative RatModInt` in `ratModIntLang`. -/
def ratModIntConstDiagram : ratModIntLang.Theory :=
  {ratModIntConstOneSentence} ∪ Set.range ratModIntConstInvSentence ∪
    Set.range ratModIntConstMulSentence ∪
    {σ | ∃ a b : Multiplicative RatModInt, a ≠ b ∧
      σ = ∼((ratModIntConst a : ratModIntLang.Term (Empty ⊕ Fin 0)) =' ratModIntConst b)}
end FirstOrder.Language.group

namespace FirstOrder.Language.Theory
open FirstOrder.Language.group
/-- Complete RE first-order axiomatization of `ℚ / ℤ` with constants for `Multiplicative RatModInt`:
abelian group axioms, divisibility schema, `m`-torsion schema, and constant diagram. -/
def ratModIntWithConstants : Language.group[[Multiplicative RatModInt]].Theory :=
  (Language.group.lhomWithConstants (Multiplicative RatModInt)).onTheory Theory.commGroup ∪
    Set.range ratModIntDivisibleSentence ∪ Set.range ratModIntTorsionSentence ∪
    ratModIntConstDiagram
lemma ratModIntWithConstants_def : Theory.ratModIntWithConstants =
    (Language.group.lhomWithConstants (Multiplicative RatModInt)).onTheory Theory.commGroup ∪
      Set.range ratModIntDivisibleSentence ∪ Set.range ratModIntTorsionSentence ∪
      ratModIntConstDiagram := by rfl
end FirstOrder.Language.Theory

namespace FirstOrder.Language.group
open FirstOrder FirstOrder.Language BoundedFormula TauCeti

private lemma fin_snoc_0 {α : Type*} (x : α) :
    Fin.snoc (α := fun _ ↦ α) (default : Fin 0 → α) x = ![x] := by ext i; fin_cases i; rfl
private lemma fin_snoc_1 {α : Type*} (a b : α) :
    Fin.snoc (α := fun _ ↦ α) ![a] b = ![a, b] := by ext i; fin_cases i <;> rfl
/-- `Multiplicative RatModInt` models `Theory.ratModIntWithConstants`. -/
instance instModelsRatModIntWithConstants :
    Multiplicative RatModInt ⊨ Theory.ratModIntWithConstants := by
  rw [Theory.ratModIntWithConstants_def, Theory.model_union_iff, Theory.model_union_iff,
    Theory.model_union_iff]
  have hc : ∀ a : Multiplicative RatModInt,
      (Language.group.con a : Multiplicative RatModInt) = a := fun _ ↦ rfl
  refine ⟨⟨⟨(LHom.onTheory_model _ _).mpr instModelCommGroup, ?_⟩, ?_⟩, ?_⟩
  · rw [Theory.model_iff]; rintro _ ⟨n, rfl⟩
    simp only [ratModIntDivisibleSentence_def, Sentence.Realize, Formula.Realize, realize_all,
      realize_ex, realize_bdEqual, realize_ratModIntTermNpow]
    intro x; obtain ⟨y, hy⟩ := RatModInt.exists_nsmul_eq (Nat.succ_pos n) (Multiplicative.toAdd x)
    refine ⟨Multiplicative.ofAdd y, ?_⟩; rw [fin_snoc_0, fin_snoc_1]
    exact Multiplicative.toAdd.injective (by simpa [toAdd_pow] using hy)
  · rw [Theory.model_iff]; rintro _ ⟨n, rfl⟩
    simp only [ratModIntTorsionSentence_def, Sentence.Realize, Formula.Realize, realize_all,
      realize_iff, realize_bdEqual, realize_ratModIntTermNpow, TauCeti.Group.realize_coeff_one,
      realize_listSup, List.mem_map, List.mem_finRange, true_and, exists_exists_eq_and,
      realize_ratModIntConst, hc]
    intro z; rw [fin_snoc_0]
    change z ^ (n + 1) = 1 ↔
      ∃ k : Fin (n + 1), z = Multiplicative.ofAdd (RatModInt.ofFinTorsion (n + 1) k)
    have htor := RatModInt.nsmul_eq_zero_iff (Nat.succ_pos n) (Multiplicative.toAdd z)
    refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · obtain ⟨k, hk⟩ := htor.mp (by simpa [toAdd_pow] using congrArg Multiplicative.toAdd hz)
      exact ⟨k, Multiplicative.toAdd.injective (by simpa using hk)⟩
    · subst hk; apply Multiplicative.toAdd.injective; simp [toAdd_pow]
  · rw [ratModIntConstDiagram, Theory.model_union_iff, Theory.model_union_iff,
      Theory.model_union_iff, Theory.model_singleton_iff]
    refine ⟨⟨⟨by simp [ratModIntConstOneSentence, Sentence.Realize, Formula.Realize, hc], ?_⟩,
      ?_⟩, ?_⟩
    · rw [Theory.model_iff]; rintro _ ⟨a, rfl⟩
      simp [ratModIntConstInvSentence, Sentence.Realize, Formula.Realize, hc]
    · rw [Theory.model_iff]; rintro _ ⟨p, rfl⟩
      simp [ratModIntConstMulSentence, Sentence.Realize, Formula.Realize, hc]
    · rw [Theory.model_iff]; rintro _ ⟨a, b, hab, rfl⟩
      simpa [Sentence.Realize, Formula.Realize, hc] using hab
/-- `Theory.ratModIntWithConstants` is satisfiable. -/
theorem isSatisfiable_ratModIntWithConstants : Theory.ratModIntWithConstants.IsSatisfiable :=
  Theory.Model.isSatisfiable (Multiplicative RatModInt)

section ModelExtraction
universe w
private def constMapOfStructure (M : Type w) [ratModIntLang.Structure M] :
    Multiplicative RatModInt → M :=
  fun a ↦ @Language.Structure.funMap ratModIntLang M _ 0 (Sum.inr a) Fin.elim0
/-- Canonical `CommGroup` structure extracted from any model of `Theory.ratModIntWithConstants`. -/
@[instance_reducible] def commGroupOfModelRatModInt (M : Type w) [ratModIntLang.Structure M]
    [hM : M ⊨ Theory.ratModIntWithConstants] : CommGroup M :=
  let S₀ : Language.group.Structure M :=
    (Language.group.lhomWithConstants (Multiplicative RatModInt)).reduct M
  have h0 : @Theory.Model Language.group M S₀ Theory.commGroup :=
    (LHom.onTheory_model (Language.group.lhomWithConstants (Multiplicative RatModInt))
      Theory.commGroup).mp
      (hM.mono (((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left)))
  @commGroupOfModelCommGroup M S₀ h0
private lemma withConstantsStructure_eq_of_model (M : Type w) [S : ratModIntLang.Structure M]
    [M ⊨ Theory.ratModIntWithConstants] :
    @Language.withConstantsStructure Language.group M
      (@TauCeti.Group.structureOfGroup M (commGroupOfModelRatModInt M).toOne
        (commGroupOfModelRatModInt M).toInv (commGroupOfModelRatModInt M).toMul)
      (Multiplicative RatModInt) (Language.constantsOn.structure (constMapOfStructure M)) = S := by
  let S₀ : Language.group.Structure M :=
    (Language.group.lhomWithConstants (Multiplicative RatModInt)).reduct M
  have h0 : @Theory.Model Language.group M S₀ Theory.commGroup :=
    (LHom.onTheory_model (Language.group.lhomWithConstants (Multiplicative RatModInt))
      Theory.commGroup).mp ((‹M ⊨ Theory.ratModIntWithConstants›).mono
        (((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left)))
  have hS₀ : @TauCeti.Group.structureOfGroup M (commGroupOfModelRatModInt M).toOne
      (commGroupOfModelRatModInt M).toInv (commGroupOfModelRatModInt M).toMul = S₀ :=
    @structureOfGroup_commGroupOfModelCommGroup M S₀ h0
  apply Language.Structure.ext
  · funext n f xs; rcases f with f | f
    · change @Language.Structure.funMap Language.group M
          (@TauCeti.Group.structureOfGroup M (commGroupOfModelRatModInt M).toOne
            (commGroupOfModelRatModInt M).toInv (commGroupOfModelRatModInt M).toMul) n f xs =
        @Language.Structure.funMap ratModIntLang M S n (Sum.inl f) xs
      rw [hS₀]; rfl
    · cases n with
      | zero =>
        change constMapOfStructure M f =
          @Language.Structure.funMap ratModIntLang M S 0 (Sum.inr f) xs
        dsimp only [constMapOfStructure]
        exact congrArg _ (Subsingleton.elim (α := Fin 0 → M) _ _)
      | succ _ => exact PEmpty.elim f
  · funext n r _; rcases r with r | r <;> exact Empty.elim r
/-- Canonical group homomorphism `Multiplicative RatModInt →* M` in any model `M`. -/
def constHomOfModelRatModInt (M : Type w) [S_orig : ratModIntLang.Structure M]
    [hM : M ⊨ Theory.ratModIntWithConstants] :
    let _ : CommGroup M := commGroupOfModelRatModInt M
    Multiplicative RatModInt →* M := by
  let _ : CommGroup M := commGroupOfModelRatModInt M
  have hDiag : @Theory.Model ratModIntLang M S_orig ratModIntConstDiagram :=
    hM.mono Set.subset_union_right
  let _ : Language.group.Structure M := TauCeti.Group.structureOfGroup M
  let _ : (Language.constantsOn (Multiplicative RatModInt)).Structure M :=
    Language.constantsOn.structure (@constMapOfStructure M S_orig)
  have hEq : @Language.withConstantsStructure Language.group M _ _ _ = S_orig :=
    @withConstantsStructure_eq_of_model M S_orig hM
  refine { toFun := @constMapOfStructure M S_orig, map_one' := ?_, map_mul' := fun a b ↦ ?_ }
  · have h1 := hDiag.realize_of_mem _ (Set.mem_union_left _ (Set.mem_union_left _
      (Set.mem_union_left _ (Set.mem_singleton _))))
    rw [← hEq] at h1
    simp only [ratModIntConstOneSentence, Sentence.Realize, Formula.Realize, realize_bdEqual,
      realize_ratModIntConst, TauCeti.Group.realize_coeff_one] at h1
    exact h1
  · have hmul := hDiag.realize_of_mem _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨(a, b), rfl⟩))
    rw [← hEq] at hmul
    simp only [ratModIntConstMulSentence, Sentence.Realize, Formula.Realize, realize_bdEqual,
      realize_ratModIntConst, TauCeti.Group.realize_coeff_mul] at hmul
    exact hmul
/-- `constHomOfModelRatModInt M` is injective in every model `M ⊨ Theory.ratModIntWithConstants`. -/
theorem constHomOfModelRatModInt_injective (M : Type w) [S_orig : ratModIntLang.Structure M]
    [hM : M ⊨ Theory.ratModIntWithConstants] :
    Function.Injective (constHomOfModelRatModInt M) := by
  let _ : CommGroup M := commGroupOfModelRatModInt M
  have hDiag : @Theory.Model ratModIntLang M S_orig ratModIntConstDiagram :=
    hM.mono Set.subset_union_right
  let _ : Language.group.Structure M := TauCeti.Group.structureOfGroup M
  let _ : (Language.constantsOn (Multiplicative RatModInt)).Structure M :=
    Language.constantsOn.structure (@constMapOfStructure M S_orig)
  have hEq : @Language.withConstantsStructure Language.group M _ _ _ = S_orig :=
    @withConstantsStructure_eq_of_model M S_orig hM
  intro a b hab; by_contra hne
  have hmem := hDiag.realize_of_mem _ (Set.mem_union_right _ ⟨a, b, hne, rfl⟩)
  rw [← hEq] at hmem
  simp only [Sentence.Realize, Formula.Realize, realize_not, realize_bdEqual,
    realize_ratModIntConst] at hmem
  exact hmem hab
/-- Every model of `Theory.ratModIntWithConstants` is infinite (`Infinite M`). -/
theorem infinite_of_model_ratModIntWithConstants (M : Type w) [ratModIntLang.Structure M]
    [M ⊨ Theory.ratModIntWithConstants] : Infinite M :=
  have _ : Infinite (Multiplicative RatModInt) :=
    (Equiv.infinite_iff Multiplicative.toAdd).mpr inferInstance
  Infinite.of_injective (constHomOfModelRatModInt M) (constHomOfModelRatModInt_injective M)
private lemma unpacked_div_and_torsion (M : Type w) [S_orig : ratModIntLang.Structure M]
    [hM : M ⊨ Theory.ratModIntWithConstants] :
    let _ : CommGroup M := commGroupOfModelRatModInt M
    (∀ m > 0, ∀ x : M, ∃ y : M, y ^ m = x) ∧
    (∀ m > 0, ∀ z : M, z ^ m = 1 ↔ ∃ k : Fin m,
      z = constHomOfModelRatModInt M (Multiplicative.ofAdd (RatModInt.ofFinTorsion m k))) := by
  let _ : CommGroup M := commGroupOfModelRatModInt M
  let _ : Language.group.Structure M := TauCeti.Group.structureOfGroup M
  let _ : (Language.constantsOn (Multiplicative RatModInt)).Structure M :=
    Language.constantsOn.structure (@constMapOfStructure M S_orig)
  have hEq : @Language.withConstantsStructure Language.group M _ _ _ = S_orig :=
    @withConstantsStructure_eq_of_model M S_orig hM
  refine ⟨fun m hm x ↦ ?_, fun m hm z ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hd := hM.realize_of_mem _ (Set.mem_union_left _ (Set.mem_union_left _
      (Set.mem_union_right _ ⟨n, rfl⟩)))
    rw [← hEq] at hd; have hdx := hd x
    simp only [BoundedFormula.realize_ex, realize_bdEqual, realize_ratModIntTermNpow] at hdx
    obtain ⟨y, hy⟩ := hdx; rw [fin_snoc_0, fin_snoc_1] at hy; exact ⟨y, hy⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have ht := hM.realize_of_mem _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨n, rfl⟩))
    rw [← hEq] at ht; have hz := ht z
    simp only [BoundedFormula.realize_iff, realize_bdEqual, realize_ratModIntTermNpow,
      TauCeti.Group.realize_coeff_one, realize_listSup, List.mem_map, List.mem_finRange, true_and,
      exists_exists_eq_and, realize_ratModIntConst] at hz
    rwa [fin_snoc_0] at hz
private lemma exists_root_finset_of_model (M : Type w) [ratModIntLang.Structure M]
    [M ⊨ Theory.ratModIntWithConstants] {m : ℕ} (hm : 0 < m) (u : M) :
    let _ : CommGroup M := commGroupOfModelRatModInt M
    ∃ Y : Finset M, Y.card = m ∧ ∀ y : M, y ∈ Y ↔ y ^ m = u := by
  let _ : CommGroup M := commGroupOfModelRatModInt M
  obtain ⟨hdiv, htor⟩ := unpacked_div_and_torsion M
  obtain ⟨y₀, hy₀⟩ := hdiv m hm u
  let f : Fin m ↪ M :=
    ⟨fun k ↦ constHomOfModelRatModInt M (Multiplicative.ofAdd (RatModInt.ofFinTorsion m k)) * y₀,
      fun _ _ hij ↦ RatModInt.ofFinTorsion_injective m <| Multiplicative.ofAdd.injective <|
        constHomOfModelRatModInt_injective M (mul_right_cancel hij)⟩
  refine ⟨Finset.univ.map f, by simp, fun y ↦ ?_⟩
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  change (∃ a : Fin m,
      constHomOfModelRatModInt M (Multiplicative.ofAdd (RatModInt.ofFinTorsion m a)) * y₀ = y) ↔
    y ^ m = u
  have hpow : y ^ m = u ↔ (y * y₀⁻¹) ^ m = 1 := by
    rw [← hy₀, mul_pow, inv_pow]
    exact ⟨fun h ↦ by rw [h, mul_inv_cancel], fun h ↦ eq_of_mul_inv_eq_one h⟩
  rw [hpow, htor m hm (y * y₀⁻¹)]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk]; group⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk]; group⟩⟩
end ModelExtraction

/-! ### 3. Computable Enumerability (`Theory.IsRE`) of `Theory.ratModIntWithConstants` -/

section ComputableEnumerability
private lemma primrec_encodeFunc_const :
    Primrec fun a : Multiplicative RatModInt ↦
      ComputableLanguage.encodeFunc (L := ratModIntLang) (n := 0) (Sum.inr a) :=
  (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.encode (α := Multiplicative RatModInt)))
    (Primrec.const 1)).of_eq fun _ ↦ rfl
private lemma primrec_encodeTerm_const {k : ℕ} :
    Primrec fun a : Multiplicative RatModInt ↦
      encodeTerm (ratModIntConst a : ratModIntLang.Term (Empty ⊕ Fin k)) :=
  (primrec_funcCode.comp (((Primrec.const 0).pair primrec_encodeFunc_const).pair
    (Primrec.const (Encodable.encode ([] : List ℕ))))).of_eq fun a ↦ by
      rw [ratModIntConst_def, Constants.term, encodeTerm_func]; rfl
private def npowTermCodeAux (oneSym mulSym base : ℕ) : ℕ → ℕ
  | 0 => funcCode 0 oneSym (Encodable.encode ([] : List ℕ))
  | n + 1 => funcCode 2 mulSym (Encodable.encode [npowTermCodeAux oneSym mulSym base n, base])
private lemma primrec₂_npowTermCodeAux (oneSym mulSym : ℕ) :
    Primrec₂ (npowTermCodeAux oneSym mulSym) :=
  (Primrec.nat_rec (Primrec.const (funcCode 0 oneSym (Encodable.encode ([] : List ℕ))))
    ((primrec_funcCode.comp (((Primrec.const 2).pair (Primrec.const mulSym)).pair
      (Primrec.encode.comp (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.list_cons.comp Primrec.fst (Primrec.const [])))))).to₂)).of_eq fun _ n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => dsimp only [npowTermCodeAux] at ih ⊢; rw [ih]
private def ratModIntOneFunc : ratModIntLang.Functions 0 :=
  (Language.group.lhomWithConstants (Multiplicative RatModInt)).onFunction TauCeti.Group.oneFunc
private def ratModIntInvFunc : ratModIntLang.Functions 1 :=
  (Language.group.lhomWithConstants (Multiplicative RatModInt)).onFunction TauCeti.Group.invFunc
private def ratModIntMulFunc : ratModIntLang.Functions 2 :=
  (Language.group.lhomWithConstants (Multiplicative RatModInt)).onFunction TauCeti.Group.mulFunc
private def ratModIntOneSym : ℕ := ComputableLanguage.encodeFunc ratModIntOneFunc
private def ratModIntInvSym : ℕ := ComputableLanguage.encodeFunc ratModIntInvFunc
private def ratModIntMulSym : ℕ := ComputableLanguage.encodeFunc ratModIntMulFunc
private lemma encodeTerm_ratModInt_one {k : ℕ} :
    encodeTerm (1 : ratModIntLang.Term (Empty ⊕ Fin k)) =
      funcCode 0 ratModIntOneSym (Encodable.encode ([] : List ℕ)) := by
  change encodeTerm (Term.func ratModIntOneFunc Fin.elim0) = _; rw [encodeTerm_func]; rfl
private lemma encodeTerm_ratModInt_inv {k : ℕ} (t : ratModIntLang.Term (Empty ⊕ Fin k)) :
    encodeTerm t⁻¹ = funcCode 1 ratModIntInvSym (Encodable.encode [encodeTerm t]) := by
  change encodeTerm (Term.func ratModIntInvFunc ![t]) = _; rw [encodeTerm_func]; rfl
private lemma encodeTerm_ratModInt_mul {k : ℕ} (t₁ t₂ : ratModIntLang.Term (Empty ⊕ Fin k)) :
    encodeTerm (t₁ * t₂) =
      funcCode 2 ratModIntMulSym (Encodable.encode [encodeTerm t₁, encodeTerm t₂]) := by
  change encodeTerm (Term.func ratModIntMulFunc ![t₁, t₂]) = _; rw [encodeTerm_func]; rfl
private lemma npowTermCodeAux_eq {k : ℕ} (t : ratModIntLang.Term (Empty ⊕ Fin k)) (n : ℕ) :
    npowTermCodeAux ratModIntOneSym ratModIntMulSym (encodeTerm t) n = encodeTerm (t ^ n) := by
  rw [ratModIntTermNpow_def]; induction n with
  | zero => rw [npowTermCodeAux, ratModIntTermNpow_zero, encodeTerm_ratModInt_one]
  | succ n ih => rw [npowTermCodeAux, ratModIntTermNpow_succ, encodeTerm_ratModInt_mul, ih]
private lemma encodeBoundedFormula_listSup {k : ℕ}
    (l : List (ratModIntLang.BoundedFormula Empty k)) :
    encodeBoundedFormula (listSup l) = (l.map encodeBoundedFormula).foldr orCode falsumCode := by
  induction l with
  | nil => rw [listSup_nil, List.map_nil, List.foldr_nil, encodeBoundedFormula_bot]
  | cons φ ls ih => rw [listSup_cons, List.map_cons, List.foldr_cons, encodeBoundedFormula_sup, ih]
private lemma finite_commGroupWithConstants :
    ((Language.group.lhomWithConstants (Multiplicative RatModInt)).onTheory
      Theory.commGroup).Finite :=
  ((([TauCeti.GroupAxiom.mulAssoc, .oneMul, .invMulCancel].finite_toSet.image
    TauCeti.GroupAxiom.toSentence).subset (by rintro _ ⟨a, rfl⟩; cases a <;> simp)).union
    (Set.finite_singleton _)).image _
private lemma computable_ofFinTorsion_nat :
    Computable fun p : ℕ × ℕ ↦
      Multiplicative.ofAdd (RatModInt.ofRat ((p.2 : ℚ) / (p.1 : ℚ))) :=
  (Primrec.of_equiv_symm (e := Multiplicative.toAdd)).to_comp.comp <|
    RatModInt.computable_ofRat.comp <| Computability.computable_rat_div.comp
      (Computability.computable_rat_ofNat.comp Computable.snd)
      (Computability.computable_rat_ofNat.comp Computable.fst)
private lemma isRE_range_of_computable {α : Type} [Primcodable α] (d : α)
    (f : α → ratModIntLang.Sentence) (hf : Computable fun a : α ↦ encodeSentence (f a)) :
    Theory.IsRE (Set.range f) := by
  have hseq : Set.range f = Set.range fun n : ℕ ↦ f ((Encodable.decode (α := α) n).getD d) := by
    ext σ; simp only [Set.mem_range]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨Encodable.encode a, by rw [Encodable.encodek]; exact ha⟩,
      fun ⟨n, hn⟩ ↦ ⟨_, hn⟩⟩
  rw [hseq]; exact Theory.IsRE.of_computable_range
    (hf.comp (Computable.option_getD (Primrec.decode (α := α)).to_comp (Computable.const d)))
/-- `Theory.ratModIntWithConstants` is recursively enumerable (`Theory.IsRE`). -/
theorem isRE_ratModIntWithConstants : Theory.ratModIntWithConstants.IsRE := by
  rw [Theory.ratModIntWithConstants_def]
  refine (((Theory.IsRE.of_finite finite_commGroupWithConstants).union ?_).union ?_).union ?_
  · refine Theory.IsRE.of_computable_range ?_
    let v0 : ℕ := encodeTerm (&0 : ratModIntLang.Term (Empty ⊕ Fin 2))
    let v1 : ℕ := encodeTerm (&1 : ratModIntLang.Term (Empty ⊕ Fin 2))
    refine (primrec_allCode.comp <| primrec_exCode.comp <| primrec₂_equalCode.comp
      ((primrec₂_npowTermCodeAux ratModIntOneSym ratModIntMulSym).comp
        (Primrec.const v1) Primrec.succ) (Primrec.const v0)).to_comp.of_eq fun n ↦ ?_
    rw [encodeSentence_def, encodeFormula_def, ratModIntDivisibleSentence_def,
      encodeBoundedFormula_all, encodeBoundedFormula_ex, encodeBoundedFormula_bdEqual,
      npowTermCodeAux_eq]
  · refine Theory.IsRE.of_computable_range ?_
    let v0 : ℕ := encodeTerm (&0 : ratModIntLang.Term (Empty ⊕ Fin 1))
    let c1 : ℕ := encodeTerm (1 : ratModIntLang.Term (Empty ⊕ Fin 1))
    let itemFn : ℕ → ℕ → ℕ := fun n k ↦ equalCode v0 (encodeTerm (ratModIntConst
      (Multiplicative.ofAdd (RatModInt.ofRat ((k : ℚ) / ((n + 1 : ℕ) : ℚ)))) :
        ratModIntLang.Term (Empty ⊕ Fin 1)))
    have hitem : Computable₂ itemFn :=
      (primrec₂_equalCode.to_comp.comp (Computable.const v0)
        ((primrec_encodeTerm_const (k := 1)).to_comp.comp (computable_ofFinTorsion_nat.comp
          ((Primrec.succ.to_comp.comp Computable.fst).pair Computable.snd)))).to₂
    have hlist : Computable fun n : ℕ ↦
        ((List.range (n + 1)).map (itemFn n)).foldr orCode falsumCode :=
      (Computable.list_foldr primrec₂_orCode.to_comp falsumCode).comp
        (Computable.list_map (Primrec.list_range.comp Primrec.succ).to_comp hitem)
    have hlhs : Computable fun n : ℕ ↦
        equalCode (npowTermCodeAux ratModIntOneSym ratModIntMulSym v0 (n + 1)) c1 :=
      (primrec₂_equalCode.comp ((primrec₂_npowTermCodeAux ratModIntOneSym ratModIntMulSym).comp
        (Primrec.const v0) Primrec.succ) (Primrec.const c1)).to_comp
    have hiff : Computable₂ fun a b : ℕ ↦ andCode (impCode a b) (impCode b a) :=
      (primrec₂_andCode.comp primrec₂_impCode
        (primrec₂_impCode.comp Primrec.snd Primrec.fst)).to₂.to_comp
    refine (primrec_allCode.to_comp.comp (hiff.comp hlhs hlist)).of_eq fun n ↦ ?_
    rw [encodeSentence_def, encodeFormula_def, ratModIntTorsionSentence_def,
      encodeBoundedFormula_all]
    refine congrArg allCode ?_
    change andCode _ _ = encodeBoundedFormula (_ ⇔ _)
    rw [BoundedFormula.iff, encodeBoundedFormula_inf, encodeBoundedFormula_imp,
      encodeBoundedFormula_imp, encodeBoundedFormula_bdEqual, npowTermCodeAux_eq,
      encodeBoundedFormula_listSup]
    have hmap : ((List.finRange (n + 1)).map fun k ↦
          (&0 : ratModIntLang.Term (Empty ⊕ Fin 1)) ='
            ratModIntConst (Multiplicative.ofAdd (RatModInt.ofFinTorsion (n + 1) k))).map
          encodeBoundedFormula = (List.range (n + 1)).map (itemFn n) := by
      rw [List.map_map, ← List.map_coe_finRange_eq_range, List.map_map]; rfl
    rw [hmap]
  · rw [ratModIntConstDiagram]
    have hc0 := (primrec_encodeTerm_const (k := 0)).to_comp
    have hOne : Theory.IsRE ({ratModIntConstOneSentence} : ratModIntLang.Theory) :=
      Theory.IsRE.of_finite (Set.finite_singleton _)
    have hInv : Theory.IsRE (Set.range ratModIntConstInvSentence : ratModIntLang.Theory) := by
      have hinvTerm : Computable fun c : ℕ ↦ funcCode 1 ratModIntInvSym (Encodable.encode [c]) :=
        (primrec_funcCode.comp (((Primrec.const 1).pair (Primrec.const ratModIntInvSym)).pair
          (Primrec.encode.comp (Primrec.list_cons.comp Primrec.id (Primrec.const []))))).to_comp
      refine isRE_range_of_computable 1 ratModIntConstInvSentence
        ((primrec₂_equalCode.to_comp.comp (hc0.comp computable_inv) (hinvTerm.comp hc0)).of_eq
          fun a ↦ ?_)
      rw [encodeSentence_def, encodeFormula_def, ratModIntConstInvSentence,
        encodeBoundedFormula_bdEqual, encodeTerm_ratModInt_inv]
    have hMul : Theory.IsRE (Set.range ratModIntConstMulSentence : ratModIntLang.Theory) := by
      have hmulTerm : Computable₂ fun c₁ c₂ : ℕ ↦
          funcCode 2 ratModIntMulSym (Encodable.encode [c₁, c₂]) :=
        (primrec_funcCode.comp (((Primrec.const 2).pair (Primrec.const ratModIntMulSym)).pair
          (Primrec.encode.comp (Primrec.list_cons.comp Primrec.fst
            (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))).to₂.to_comp
      refine isRE_range_of_computable (1, 1) ratModIntConstMulSentence
        ((primrec₂_equalCode.to_comp.comp (hc0.comp computable₂_mul)
          (hmulTerm.comp (hc0.comp Computable.fst) (hc0.comp Computable.snd))).of_eq fun p ↦ ?_)
      rw [encodeSentence_def, encodeFormula_def, ratModIntConstMulSentence,
        encodeBoundedFormula_bdEqual, encodeTerm_ratModInt_mul]
    let neFn : Multiplicative RatModInt × Multiplicative RatModInt → ratModIntLang.Sentence :=
      fun p ↦ if p.1 = p.2 then ratModIntConstOneSentence
        else ∼((ratModIntConst p.1 : ratModIntLang.Term (Empty ⊕ Fin 0)) =' ratModIntConst p.2)
    have hNe : Theory.IsRE (Set.range neFn) := by
      let oneSentCode : ℕ := encodeSentence ratModIntConstOneSentence
      have heqP : ComputablePred
          fun p : Multiplicative RatModInt × Multiplicative RatModInt ↦ p.1 = p.2 :=
        Computable.computablePred_eq Computable.fst Computable.snd
      have helse : Computable fun p : Multiplicative RatModInt × Multiplicative RatModInt ↦
          negCode (equalCode
            (encodeTerm (ratModIntConst p.1 : ratModIntLang.Term (Empty ⊕ Fin 0)))
            (encodeTerm (ratModIntConst p.2 : ratModIntLang.Term (Empty ⊕ Fin 0)))) :=
        primrec_negCode.to_comp.comp
          (primrec₂_equalCode.to_comp.comp (hc0.comp Computable.fst) (hc0.comp Computable.snd))
      refine isRE_range_of_computable (1, 1) neFn
        ((Computable.cond heqP.decide (Computable.const oneSentCode) helse).of_eq fun p ↦ ?_)
      dsimp only [neFn]; by_cases h : p.1 = p.2
      · simp [h, oneSentCode]
      · simp only [h, decide_false, Bool.cond_false, ↓reduceIte, encodeSentence_def,
          encodeFormula_def, encodeBoundedFormula_not, encodeBoundedFormula_bdEqual]
    have hunion : ({ratModIntConstOneSentence} ∪ Set.range ratModIntConstInvSentence ∪
          Set.range ratModIntConstMulSentence ∪
          {σ | ∃ a b : Multiplicative RatModInt, a ≠ b ∧
            σ = ∼((ratModIntConst a : ratModIntLang.Term (Empty ⊕ Fin 0)) ='
              ratModIntConst b)}) =
        ({ratModIntConstOneSentence} ∪ Set.range ratModIntConstInvSentence ∪
          Set.range ratModIntConstMulSentence) ∪ Set.range neFn := by
      ext σ; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_range,
        neFn]
      refine ⟨?_, ?_⟩
      · rintro (((rfl | h) | h) | ⟨a, b, hab, rfl⟩)
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨(a, b), by simp [hab]⟩
      · rintro (((rfl | h) | h) | ⟨p, rfl⟩)
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · by_cases hp : p.1 = p.2 <;> [simp [hp]; exact Or.inr ⟨p.1, p.2, hp, by simp [hp]⟩]
    rw [hunion]; exact ((hOne.union hInv).union hMul).union hNe
end ComputableEnumerability

/-! ### 4. Bézout + Inclusion–Exclusion Effective Quantifier Elimination -/

/-- Splits a `ratModIntLang`-term in `(α, n + 1)` into `(z, u)` representing `y ^ z * u(x̄)`. -/
def splitLastRatModIntTerm {α : Type*} {n : ℕ} :
    ratModIntLang.Term (α ⊕ Fin (n + 1)) → ℤ × ratModIntLang.Term (α ⊕ Fin n)
  | .var (.inl a) => (0, .var (.inl a))
  | .var (.inr i) => if h : i = Fin.last n then (1, 1) else (0, .var (.inr (i.castPred h)))
  | .func (l := _) (.inl .one) _ => (0, 1)
  | .func (l := _) (.inl .inv) ts => let p := splitLastRatModIntTerm (ts 0); (-p.1, p.2⁻¹)
  | .func (l := _) (.inl .mul) ts =>
    let p₁ := splitLastRatModIntTerm (ts 0); let p₂ := splitLastRatModIntTerm (ts 1)
    (p₁.1 + p₂.1, p₁.2 * p₂.2)
  | .func (l := 0) (.inr c) _ => (0, ratModIntConst c)
  | .func (l := _ + 1) (.inr c) _ => PEmpty.elim c
/-- Normalizes an atomic equality `t₁ = t₂` over `(α, n + 1)` into `(m, w)` (`y ^ m = w(x̄)`). -/
def normalizeRatModIntAtom {α : Type*} {n : ℕ}
    (t₁ t₂ : ratModIntLang.Term (α ⊕ Fin (n + 1))) : ℕ × ratModIntLang.Term (α ⊕ Fin n) :=
  let p₁ := splitLastRatModIntTerm t₁; let p₂ := splitLastRatModIntTerm t₂
  let d : ℤ := p₁.1 - p₂.1; let u := p₂.2 * p₁.2⁻¹
  if 0 ≤ d then (d.toNat, u) else ((-d).toNat, u⁻¹)
private lemma bezout_pow_eq_iff {G : Type*} [CommGroup G] (y u₁ u₂ : G) (m₁ m₂ : ℕ) :
    let g := Nat.gcd m₁ m₂
    let w := u₁ ^ Nat.gcdA m₁ m₂ * u₂ ^ Nat.gcdB m₁ m₂
    (y ^ m₁ = u₁ ∧ y ^ m₂ = u₂) ↔ (y ^ g = w ∧ w ^ (m₁ / g) = u₁ ∧ w ^ (m₂ / g) = u₂) := by
  dsimp only; set g := Nat.gcd m₁ m₂; set w := u₁ ^ Nat.gcdA m₁ m₂ * u₂ ^ Nat.gcdB m₁ m₂
  have hd₁ : g * (m₁ / g) = m₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left m₁ m₂)
  have hd₂ : g * (m₂ / g) = m₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right m₁ m₂)
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨hg, hw₁, hw₂⟩ ↦
    ⟨by rw [← hw₁, ← hg, ← pow_mul, hd₁], by rw [← hw₂, ← hg, ← pow_mul, hd₂]⟩⟩
  have hg : y ^ g = w := by
    dsimp only [w]; rw [← h₁, ← h₂, ← zpow_natCast y g, Nat.gcd_eq_gcd_ab m₁ m₂, zpow_add,
      zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  exact ⟨hg, by rw [← hg, ← pow_mul, hd₁, h₁], by rw [← hg, ← pow_mul, hd₂, h₂]⟩
private abbrev PosState (α : Type*) (n : ℕ) :=
  ℕ × ratModIntLang.Term (α ⊕ Fin n) × ratModIntLang.BoundedFormula α n
private def bezoutStep {α : Type*} {n : ℕ} (acc : PosState α n)
    (lit : ℕ × ratModIntLang.Term (α ⊕ Fin n)) : PosState α n :=
  let g := Nat.gcd acc.1 lit.1
  let w := acc.2.1 ^ Nat.gcdA acc.1 lit.1 * lit.2 ^ Nat.gcdB acc.1 lit.1
  (g, w, acc.2.2 ⊓ ((w ^ (acc.1 / g)) =' acc.2.1) ⊓ ((w ^ (lit.1 / g)) =' lit.2))
private def ieTerms {α : Type*} {n : ℕ} (acc : PosState α n) :
    List (ℕ × ratModIntLang.Term (α ⊕ Fin n)) → List (ℤ × ratModIntLang.BoundedFormula α n)
  | [] => [((acc.1 : ℤ), acc.2.2)]
  | p :: ps => ieTerms acc ps ++ (ieTerms (bezoutStep acc p) ps).map fun q ↦ (-q.1, q.2)
private def intLinearNonzeroFormula {α : Type*} {n : ℕ} (acc : ℤ) :
    List (ℤ × ratModIntLang.BoundedFormula α n) → ratModIntLang.BoundedFormula α n
  | [] => if acc = 0 then ⊥ else ⊤
  | (c, ψ) :: rest =>
    (ψ ⊓ intLinearNonzeroFormula (acc + c) rest) ⊔ (∼ψ ⊓ intLinearNonzeroFormula acc rest)
private abbrev RawRatModIntLit (α : Type*) (k : ℕ) :=
  Bool × ratModIntLang.Term (α ⊕ Fin k) × ratModIntLang.Term (α ⊕ Fin k)
private def elimRawClause {α : Type*} {n : ℕ}
    (c : List (RawRatModIntLit α (n + 1))) : ratModIntLang.BoundedFormula α n :=
  let posLits := (c.filter fun l ↦ l.1).map fun l ↦ normalizeRatModIntAtom l.2.1 l.2.2
  let negLits := (c.filter fun l ↦ !l.1).map fun l ↦ normalizeRatModIntAtom l.2.1 l.2.2
  let negZeroCond := listInf ((negLits.filter fun p ↦ p.1 == 0).map fun p ↦ ∼(1 =' p.2))
  let negPos := negLits.filter fun p ↦ p.1 != 0
  let folded := posLits.foldl bezoutStep (0, 1, ⊤)
  if folded.1 = 0 then (1 =' folded.2.1) ⊓ folded.2.2 ⊓ negZeroCond
  else negZeroCond ⊓ intLinearNonzeroFormula 0 (ieTerms folded negPos)
private def dnfAnd {α : Type*} {k : ℕ}
    (d₁ d₂ : List (List (RawRatModIntLit α k))) : List (List (RawRatModIntLit α k)) :=
  d₁.flatMap fun c₁ ↦ d₂.map fun c₂ ↦ c₁ ++ c₂
private def toDNFPair {α : Type*} {k : ℕ} : ratModIntLang.BoundedFormula α k →
    List (List (RawRatModIntLit α k)) × List (List (RawRatModIntLit α k))
  | .falsum => ([], [ [] ])
  | .equal t₁ t₂ => ([ [(true, t₁, t₂)] ], [ [(false, t₁, t₂)] ])
  | .rel r _ => by rcases r with r | r <;> exact Empty.elim r
  | .imp φ₁ φ₂ =>
    let (p₁, n₁) := toDNFPair φ₁; let (p₂, n₂) := toDNFPair φ₂; (n₁ ++ p₂, dnfAnd p₁ n₂)
  | .all _ => ([], [ [] ])
/-- Computable single-existential QE operator on `ratModIntLang` via Bézout + IE. -/
def elimExRatModInt {α : Type*} {n : ℕ}
    (ψ : ratModIntLang.BoundedFormula α (n + 1)) : ratModIntLang.BoundedFormula α n :=
  listSup (((toDNFPair ψ).1).map elimRawClause)
/-- Computable closed-equation decision procedure on `ratModIntLang.Term Empty`. -/
def decideRatModIntEq (t₁ t₂ : ratModIntLang.Term Empty) : Bool :=
  decide (t₁.realize (Empty.elim : Empty → Multiplicative RatModInt) =
    t₂.realize (Empty.elim : Empty → Multiplicative RatModInt))
/-- Canonical `EffectiveQE` bundle for `Theory.ratModIntWithConstants`. -/
def ratModIntEffectiveQE : Theory.ratModIntWithConstants.EffectiveQE :=
  Theory.EffectiveQE.ofElimEx elimExRatModInt decideRatModIntEq
    (fun r _ ↦ by rcases r with r | r <;> exact Empty.elim r)

section EffectiveQESoundness
private lemma isQF_bezoutStep {α : Type*} {n : ℕ} {acc : PosState α n}
    (h : acc.2.2.IsQF) (lit : ℕ × ratModIntLang.Term (α ⊕ Fin n)) :
    (bezoutStep acc lit).2.2.IsQF :=
  (h.inf (IsAtomic.equal _ _).isQF).inf (IsAtomic.equal _ _).isQF
private lemma isQF_foldl_bezoutStep {α : Type*} {n : ℕ}
    (l : List (ℕ × ratModIntLang.Term (α ⊕ Fin n))) {acc : PosState α n} (h : acc.2.2.IsQF) :
    (l.foldl bezoutStep acc).2.2.IsQF := by
  induction l generalizing acc with
  | nil => exact h
  | cons p _ ih => exact ih (isQF_bezoutStep h p)
private lemma isQF_ieTerms {α : Type*} {n : ℕ}
    (bad : List (ℕ × ratModIntLang.Term (α ⊕ Fin n))) {acc : PosState α n} (h : acc.2.2.IsQF) :
    ∀ q ∈ ieTerms acc bad, q.2.IsQF := by
  induction bad generalizing acc with
  | nil => intro q hq; rcases List.mem_singleton.mp hq with rfl; exact h
  | cons p _ ih =>
    intro q hq; rcases List.mem_append.mp hq with h₁ | h₂
    · exact ih h q h₁
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp h₂; exact ih (isQF_bezoutStep h p) q' hq'
private lemma isQF_intLinearNonzeroFormula {α : Type*} {n : ℕ} (acc : ℤ)
    (l : List (ℤ × ratModIntLang.BoundedFormula α n)) (hl : ∀ q ∈ l, q.2.IsQF) :
    (intLinearNonzeroFormula acc l).IsQF := by
  induction l generalizing acc with
  | nil => dsimp only [intLinearNonzeroFormula]; split_ifs <;> [exact isQF_bot; exact isQF_bot.not]
  | cons hd tl ih =>
    rcases hd with ⟨c, ψ⟩; have hψ : ψ.IsQF := hl (c, ψ) List.mem_cons_self
    have htl : ∀ q ∈ tl, q.2.IsQF := fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
    exact (hψ.inf (ih (acc + c) htl)).sup (hψ.not.inf (ih acc htl))
private lemma isQF_elimExRatModInt {α : Type*} {n : ℕ}
    (ψ : ratModIntLang.BoundedFormula α (n + 1)) : (elimExRatModInt ψ).IsQF := by
  refine IsQF.listSup ?_; simp only [List.mem_map]; rintro _ ⟨c, _, rfl⟩
  dsimp only [elimRawClause]
  have hnz : (listInf ((((c.filter fun l ↦ !l.1).map fun l ↦ normalizeRatModIntAtom l.2.1 l.2.2
      ).filter fun p ↦ p.1 == 0).map fun p ↦ ∼(1 =' p.2))).IsQF := by
    refine IsQF.listInf ?_; simp only [List.mem_map]
    rintro _ ⟨_, _, rfl⟩; exact (IsAtomic.equal _ _).isQF.not
  have hf := isQF_foldl_bezoutStep
    ((c.filter fun l ↦ l.1).map fun l ↦ normalizeRatModIntAtom l.2.1 l.2.2)
    (acc := (0, 1, ⊤)) isQF_bot.not
  split_ifs <;> [exact (((IsAtomic.equal _ _).isQF).inf hf).inf hnz;
    exact hnz.inf (isQF_intLinearNonzeroFormula 0 _ (isQF_ieTerms _ hf))]

section InCommGroupWithConsts
variable {G : Type*} [CommGroup G] [(Language.constantsOn (Multiplicative RatModInt)).Structure G]
attribute [local instance] TauCeti.Group.structureOfGroup
/-- Realizing `t` on `Sum.elim v (Fin.snoc xs y)` factors as `y ^ z * u(x̄)` in commutative `G`. -/
@[simp, grind =] theorem realize_splitLastRatModIntTerm {α : Type*} {n : ℕ}
    (t : ratModIntLang.Term (α ⊕ Fin (n + 1))) (v : α → G) (xs : Fin n → G) (y : G) :
    t.realize (Sum.elim v (Fin.snoc xs y)) =
      y ^ (splitLastRatModIntTerm t).1 *
        ((splitLastRatModIntTerm t).2).realize (Sum.elim v xs) := by
  induction t with
  | var w =>
    rcases w with a | i
    · simp [splitLastRatModIntTerm]
    · dsimp only [splitLastRatModIntTerm]; split_ifs with h
      · subst h; simp [TauCeti.Group.realize_coeff_one]
      · simp only [Term.realize_var, Sum.elim_inr, zpow_zero, one_mul]
        conv_lhs => rw [← Fin.castSucc_castPred i h]
        exact Fin.snoc_castSucc (α := fun _ ↦ G) y xs (i.castPred h)
  | @func l f ts ih =>
    rcases f with f | c
    · cases f with
      | one =>
        change @Language.Structure.funMap Language.group G _ 0 TauCeti.Group.oneFunc
          (fun i ↦ (ts i).realize (Sum.elim v (Fin.snoc xs y))) = _
        simp [splitLastRatModIntTerm, TauCeti.Group.funMap_one, TauCeti.Group.realize_coeff_one]
      | inv =>
        change @Language.Structure.funMap Language.group G _ 1 TauCeti.Group.invFunc
          (fun i ↦ (ts i).realize (Sum.elim v (Fin.snoc xs y))) = _
        simp only [splitLastRatModIntTerm, TauCeti.Group.funMap_inv,
          TauCeti.Group.realize_coeff_inv]
        rw [ih 0, mul_inv, zpow_neg]
      | mul =>
        change @Language.Structure.funMap Language.group G _ 2 TauCeti.Group.mulFunc
          (fun i ↦ (ts i).realize (Sum.elim v (Fin.snoc xs y))) = _
        simp only [splitLastRatModIntTerm, TauCeti.Group.funMap_mul,
          TauCeti.Group.realize_coeff_mul]
        rw [ih 0, ih 1, zpow_add]; ac_rfl
    · cases l with
      | zero =>
        dsimp only [splitLastRatModIntTerm, ratModIntConst, Constants.term, Term.realize]
        rw [zpow_zero, one_mul]; exact congrArg _ (Subsingleton.elim (α := Fin 0 → G) _ _)
      | succ _ => exact PEmpty.elim c
/-- Semantic equivalence of `t₁ = t₂` in `ratModIntLang` with normalized `y ^ m = w(x̄)`. -/
theorem realize_normalizeRatModIntAtom {α : Type*} {n : ℕ}
    (t₁ t₂ : ratModIntLang.Term (α ⊕ Fin (n + 1))) (v : α → G) (xs : Fin n → G) (y : G) :
    (t₁.realize (Sum.elim v (Fin.snoc xs y)) = t₂.realize (Sum.elim v (Fin.snoc xs y))) ↔
      y ^ (normalizeRatModIntAtom t₁ t₂).1 =
        ((normalizeRatModIntAtom t₁ t₂).2).realize (Sum.elim v xs) := by
  rw [realize_splitLastRatModIntTerm t₁, realize_splitLastRatModIntTerm t₂]
  set z₁ := (splitLastRatModIntTerm t₁).1; set z₂ := (splitLastRatModIntTerm t₂).1
  set u₁ := ((splitLastRatModIntTerm t₁).2).realize (Sum.elim v xs)
  set u₂ := ((splitLastRatModIntTerm t₂).2).realize (Sum.elim v xs)
  have h1 : y ^ z₁ * u₁ = y ^ z₂ * u₂ ↔ y ^ (z₁ - z₂) = u₂ * u₁⁻¹ := by
    rw [zpow_sub]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc y ^ z₁ * (y ^ z₂)⁻¹ = (y ^ z₁ * u₁) * u₁⁻¹ * (y ^ z₂)⁻¹ := by group
        _ = (y ^ z₂ * u₂) * u₁⁻¹ * (y ^ z₂)⁻¹ := by rw [h]
        _ = u₂ * u₁⁻¹ := by rw [show y ^ z₂ * u₂ * u₁⁻¹ * (y ^ z₂)⁻¹ =
            (y ^ z₂ * (y ^ z₂)⁻¹) * (u₂ * u₁⁻¹) by ac_rfl, mul_inv_cancel, one_mul]
    · calc y ^ z₁ * u₁ = (y ^ z₁ * (y ^ z₂)⁻¹) * y ^ z₂ * u₁ := by group
        _ = (u₂ * u₁⁻¹) * y ^ z₂ * u₁ := by rw [h]
        _ = y ^ z₂ * u₂ := by rw [show (u₂ * u₁⁻¹) * y ^ z₂ * u₁ =
            y ^ z₂ * u₂ * (u₁⁻¹ * u₁) by ac_rfl, inv_mul_cancel, mul_one]
  rw [h1]; dsimp only [normalizeRatModIntAtom]; split_ifs with hd
  · simp only [TauCeti.Group.realize_coeff_mul, TauCeti.Group.realize_coeff_inv]
    rw [← zpow_natCast, Int.toNat_of_nonneg hd]
  · simp only [TauCeti.Group.realize_coeff_inv, TauCeti.Group.realize_coeff_mul]
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -(z₁ - z₂)), zpow_neg, inv_inj]
private lemma realize_bezoutStep {α : Type*} {n : ℕ} (acc : PosState α n)
    (lit : ℕ × ratModIntLang.Term (α ⊕ Fin n)) (v : α → G) (xs : Fin n → G) (y : G) :
    (y ^ (bezoutStep acc lit).1 = (bezoutStep acc lit).2.1.realize (Sum.elim v xs) ∧
        (bezoutStep acc lit).2.2.Realize v xs) ↔
      (y ^ acc.1 = acc.2.1.realize (Sum.elim v xs) ∧ acc.2.2.Realize v xs) ∧
        y ^ lit.1 = lit.2.realize (Sum.elim v xs) := by
  dsimp only [bezoutStep]; simp only [realize_inf, realize_bdEqual, realize_ratModIntTermNpow,
    TauCeti.Group.realize_coeff_mul, realize_ratModIntTermZpow]
  have hb := bezout_pow_eq_iff y (acc.2.1.realize (Sum.elim v xs))
    (lit.2.realize (Sum.elim v xs)) acc.1 lit.1
  dsimp only at hb; tauto
private lemma realize_foldl_bezoutStep {α : Type*} {n : ℕ}
    (l : List (ℕ × ratModIntLang.Term (α ⊕ Fin n))) (acc : PosState α n)
    (v : α → G) (xs : Fin n → G) (y : G) :
    (y ^ (l.foldl bezoutStep acc).1 = (l.foldl bezoutStep acc).2.1.realize (Sum.elim v xs) ∧
        (l.foldl bezoutStep acc).2.2.Realize v xs) ↔
      (y ^ acc.1 = acc.2.1.realize (Sum.elim v xs) ∧ acc.2.2.Realize v xs) ∧
        ∀ p ∈ l, y ^ p.1 = p.2.realize (Sum.elim v xs) := by
  induction l generalizing acc with
  | nil => simp
  | cons p ps ih => simp only [List.foldl_cons, ih, realize_bezoutStep, List.forall_mem_cons]; tauto
private noncomputable def evalLinearTerms {α : Type*} {n : ℕ} (v : α → G) (xs : Fin n → G) :
    List (ℤ × ratModIntLang.BoundedFormula α n) → ℤ
  | [] => 0
  | (c, ψ) :: rest =>
    @ite _ (ψ.Realize v xs) (Classical.propDecidable _) c 0 + evalLinearTerms v xs rest
private lemma evalLinearTerms_append {α : Type*} {n : ℕ} (v : α → G) (xs : Fin n → G)
    (l₁ l₂ : List (ℤ × ratModIntLang.BoundedFormula α n)) :
    evalLinearTerms v xs (l₁ ++ l₂) = evalLinearTerms v xs l₁ + evalLinearTerms v xs l₂ := by
  induction l₁ with
  | nil => simp [evalLinearTerms]
  | cons _ _ ih => simp [evalLinearTerms, ih, add_assoc]
private lemma evalLinearTerms_map_neg {α : Type*} {n : ℕ} (v : α → G) (xs : Fin n → G)
    (l : List (ℤ × ratModIntLang.BoundedFormula α n)) :
    evalLinearTerms v xs (l.map fun q ↦ (-q.1, q.2)) = -evalLinearTerms v xs l := by
  induction l with
  | nil => simp [evalLinearTerms]
  | cons hd _ ih =>
    rcases hd with ⟨c, ψ⟩; dsimp only [List.map, evalLinearTerms]; rw [ih]; split_ifs <;> ring
private lemma realize_intLinearNonzeroFormula {α : Type*} {n : ℕ} (v : α → G) (xs : Fin n → G)
    (acc : ℤ) (l : List (ℤ × ratModIntLang.BoundedFormula α n)) :
    (intLinearNonzeroFormula acc l).Realize v xs ↔ acc + evalLinearTerms v xs l ≠ 0 := by
  induction l generalizing acc with
  | nil =>
    dsimp only [intLinearNonzeroFormula, evalLinearTerms]; rw [add_zero]; split_ifs <;> simp [*]
  | cons hd _ ih =>
    rcases hd with ⟨c, ψ⟩; dsimp only [intLinearNonzeroFormula, evalLinearTerms]
    simp only [realize_sup, realize_inf, realize_not, ih]
    by_cases hψ : ψ.Realize v xs <;> simp [hψ, add_assoc]
private lemma ieTerms_card_spec
    (hroots : ∀ {m : ℕ}, 0 < m → ∀ u : G, ∃ Y : Finset G, Y.card = m ∧ ∀ y : G, y ∈ Y ↔ y ^ m = u)
    {α : Type*} {n : ℕ} (v : α → G) (xs : Fin n → G)
    (bad : List (ℕ × ratModIntLang.Term (α ⊕ Fin n))) :
    ∀ (acc : PosState α n), 0 < acc.1 → ∃ F : Finset G,
      (∀ y : G, y ∈ F ↔ (y ^ acc.1 = acc.2.1.realize (Sum.elim v xs) ∧ acc.2.2.Realize v xs) ∧
        ∀ p ∈ bad, y ^ p.1 ≠ p.2.realize (Sum.elim v xs)) ∧
      (F.card : ℤ) = evalLinearTerms v xs (ieTerms acc bad) := by
  induction bad with
  | nil =>
    intro acc hm; obtain ⟨Y, hYc, hYm⟩ := hroots hm (acc.2.1.realize (Sum.elim v xs))
    by_cases hΦ : acc.2.2.Realize v xs
    · exact ⟨Y, fun y ↦ by simp [hYm y, hΦ], by simp [ieTerms, evalLinearTerms, hΦ, hYc]⟩
    · exact ⟨∅, fun y ↦ by simp [hΦ], by simp [ieTerms, evalLinearTerms, hΦ]⟩
  | cons p ps ih =>
    intro acc hm; obtain ⟨F₁, hF₁, hC₁⟩ := ih acc hm
    obtain ⟨F₂, hF₂, hC₂⟩ := ih (bezoutStep acc p) (Nat.gcd_pos_of_pos_left p.1 hm)
    let _ : DecidableEq G := Classical.decEq G
    let Q : G → Prop := fun y ↦ y ^ p.1 = p.2.realize (Sum.elim v xs)
    let _ : DecidablePred Q := Classical.decPred Q
    let _ : ∀ y, Decidable (¬ Q y) := fun y ↦ Classical.propDecidable (¬ Q y)
    let F := F₁.filter fun y ↦ ¬ Q y
    have hF₂_eq : F₁.filter Q = F₂ := by
      ext y; simp only [Finset.mem_filter, hF₁, hF₂, realize_bezoutStep, Q]; tauto
    have hsum : F₂.card + F.card = F₁.card := hF₂_eq ▸ Finset.card_filter_add_card_filter_not Q
    refine ⟨F, fun y ↦ by simp only [F, Finset.mem_filter, hF₁, List.forall_mem_cons, Q]; tauto, ?_⟩
    rw [ieTerms, evalLinearTerms_append, evalLinearTerms_map_neg, ← hC₁, ← hC₂]; omega
private def evalRawLit {α : Type*} {k : ℕ} (v : α → G) (xs : Fin k → G)
    (lit : RawRatModIntLit α k) : Prop :=
  if lit.1 then lit.2.1.realize (Sum.elim v xs) = lit.2.2.realize (Sum.elim v xs)
  else lit.2.1.realize (Sum.elim v xs) ≠ lit.2.2.realize (Sum.elim v xs)
private def evalDNF {α : Type*} {k : ℕ} (v : α → G) (xs : Fin k → G)
    (d : List (List (RawRatModIntLit α k))) : Prop :=
  ∃ c ∈ d, ∀ lit ∈ c, evalRawLit v xs lit
private lemma realize_elimRawClause [Infinite G]
    (hroots : ∀ {m : ℕ}, 0 < m → ∀ u : G, ∃ Y : Finset G, Y.card = m ∧ ∀ y : G, y ∈ Y ↔ y ^ m = u)
    {α : Type*} {n : ℕ} (c : List (RawRatModIntLit α (n + 1))) (v : α → G) (xs : Fin n → G) :
    (elimRawClause c).Realize v xs ↔ ∃ y : G, ∀ lit ∈ c, evalRawLit v (Fin.snoc xs y) lit := by
  let posLits := (c.filter fun l ↦ l.1).map fun l ↦ normalizeRatModIntAtom l.2.1 l.2.2
  let negLits := (c.filter fun l ↦ !l.1).map fun l ↦ normalizeRatModIntAtom l.2.1 l.2.2
  let negZero := negLits.filter fun p ↦ p.1 == 0; let negPos := negLits.filter fun p ↦ p.1 != 0
  let negZeroCond := listInf (negZero.map fun p ↦ ∼(1 =' p.2))
  let folded := posLits.foldl bezoutStep (0, 1, ⊤)
  have hlit_split : ∀ y : G, (∀ lit ∈ c, evalRawLit v (Fin.snoc xs y) lit) ↔
      (∀ p ∈ posLits, y ^ p.1 = p.2.realize (Sum.elim v xs)) ∧
      (∀ p ∈ negZero, y ^ p.1 ≠ p.2.realize (Sum.elim v xs)) ∧
      (∀ p ∈ negPos, y ^ p.1 ≠ p.2.realize (Sum.elim v xs)) := fun y ↦ by
    have hpn : (∀ lit ∈ c, evalRawLit v (Fin.snoc xs y) lit) ↔
        (∀ p ∈ posLits, y ^ p.1 = p.2.realize (Sum.elim v xs)) ∧
        (∀ p ∈ negLits, y ^ p.1 ≠ p.2.realize (Sum.elim v xs)) := by
      refine ⟨fun h ↦ ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩, fun ⟨hp, hn⟩ l hl ↦ ?_⟩
      · obtain ⟨l, hlf, rfl⟩ := List.mem_map.mp hp; obtain ⟨hlc, ht⟩ := List.mem_filter.mp hlf
        have hraw := h l hlc; simp only [evalRawLit, ht, ↓reduceIte] at hraw
        exact (realize_normalizeRatModIntAtom l.2.1 l.2.2 v xs y).mp hraw
      · obtain ⟨l, hlf, rfl⟩ := List.mem_map.mp hp; obtain ⟨hlc, hf⟩ := List.mem_filter.mp hlf
        have hfl : l.1 = false := by simpa using hf
        have hraw := h l hlc; simp only [evalRawLit, hfl, Bool.false_eq_true, ↓reduceIte] at hraw
        exact mt (realize_normalizeRatModIntAtom l.2.1 l.2.2 v xs y).mpr hraw
      · cases hb : l.1
        · simp only [evalRawLit, hb, Bool.false_eq_true, ↓reduceIte]
          exact mt (realize_normalizeRatModIntAtom l.2.1 l.2.2 v xs y).mp
            (hn _ (List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, by simp [hb]⟩, rfl⟩))
        · simp only [evalRawLit, hb, ↓reduceIte]
          exact (realize_normalizeRatModIntAtom l.2.1 l.2.2 v xs y).mpr
            (hp _ (List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, hb⟩, rfl⟩))
    rw [hpn]; refine and_congr_right fun _ ↦
      ⟨fun h ↦ ⟨fun p hp ↦ h p (List.mem_of_mem_filter hp),
        fun p hp ↦ h p (List.mem_of_mem_filter hp)⟩, fun ⟨h₀, hp⟩ p hmem ↦ ?_⟩
    by_cases hm : p.1 = 0 <;> [exact h₀ p (List.mem_filter.mpr ⟨hmem, by simp [hm]⟩);
      exact hp p (List.mem_filter.mpr ⟨hmem, by simp [hm]⟩)]
  have hnz_iff : ∀ y : G, negZeroCond.Realize v xs ↔
      ∀ p ∈ negZero, y ^ p.1 ≠ p.2.realize (Sum.elim v xs) := fun y ↦ by
    simp only [negZeroCond, realize_listInf, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, realize_not, realize_bdEqual, TauCeti.Group.realize_coeff_one]
    refine forall_congr' fun p ↦ imp_congr_right fun hp ↦ ?_
    rw [(show p.1 = 0 by simpa [negZero] using (List.mem_filter.mp hp).2), pow_zero]
  have hfold_iff : ∀ y : G,
      (y ^ folded.1 = folded.2.1.realize (Sum.elim v xs) ∧ folded.2.2.Realize v xs) ↔
        ∀ p ∈ posLits, y ^ p.1 = p.2.realize (Sum.elim v xs) := fun y ↦ by
    rw [realize_foldl_bezoutStep]; simp [TauCeti.Group.realize_coeff_one]
  dsimp only [elimRawClause]
  change (if folded.1 = 0 then (1 =' folded.2.1) ⊓ folded.2.2 ⊓ negZeroCond
      else negZeroCond ⊓ intLinearNonzeroFormula 0 (ieTerms folded negPos)).Realize v xs ↔ _
  split_ifs with hm0
  · simp only [realize_inf, realize_bdEqual, TauCeti.Group.realize_coeff_one]
    refine ⟨fun ⟨⟨hu, hfc⟩, hnz⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have hfin : (⋃ p ∈ negPos, {y : G | y ^ p.1 = p.2.realize (Sum.elim v xs)}).Finite := by
        refine (List.finite_toSet negPos).biUnion fun p hp ↦ ?_
        obtain ⟨Y, _, hYm⟩ := hroots
          (Nat.pos_of_ne_zero (by simpa [negPos] using (List.mem_filter.mp hp).2))
          (p.2.realize (Sum.elim v xs))
        exact Y.finite_toSet.subset fun y hy ↦ (hYm y).mpr hy
      obtain ⟨y, -, hy⟩ := (Set.infinite_univ.sdiff hfin).nonempty
      exact ⟨y, (hlit_split y).mpr ⟨(hfold_iff y).mp ⟨by rw [hm0, pow_zero, hu], hfc⟩,
        (hnz_iff y).mp hnz, fun p hp heq ↦ hy (Set.mem_iUnion₂.mpr ⟨p, hp, heq⟩)⟩⟩
    · obtain ⟨hp, hnz, _⟩ := (hlit_split y).mp hy; obtain ⟨hu, hfc⟩ := (hfold_iff y).mpr hp
      rw [hm0, pow_zero] at hu; exact ⟨⟨hu, hfc⟩, (hnz_iff y).mpr hnz⟩
  · obtain ⟨F, hFmem, hFcard⟩ :=
      ieTerms_card_spec hroots v xs negPos folded (Nat.pos_of_ne_zero hm0)
    rw [realize_inf, realize_intLinearNonzeroFormula, zero_add, ← hFcard, Int.natCast_ne_zero,
      Finset.card_ne_zero]
    refine ⟨fun ⟨hnz, ⟨y, hyF⟩⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · obtain ⟨hfy, hnp⟩ := (hFmem y).mp hyF
      exact ⟨y, (hlit_split y).mpr ⟨(hfold_iff y).mp hfy, (hnz_iff y).mp hnz, hnp⟩⟩
    · obtain ⟨hp, hnz, hnp⟩ := (hlit_split y).mp hy
      exact ⟨(hnz_iff y).mpr hnz, ⟨y, (hFmem y).mpr ⟨(hfold_iff y).mpr hp, hnp⟩⟩⟩
private lemma evalDNF_append {α : Type*} {k : ℕ} (v : α → G) (xs : Fin k → G)
    (d₁ d₂ : List (List (RawRatModIntLit α k))) :
    evalDNF v xs (d₁ ++ d₂) ↔ evalDNF v xs d₁ ∨ evalDNF v xs d₂ := by
  simp only [evalDNF, List.mem_append]
  exact ⟨fun ⟨c, hc, h⟩ ↦ hc.elim (fun h₁ ↦ .inl ⟨c, h₁, h⟩) (fun h₂ ↦ .inr ⟨c, h₂, h⟩),
    fun h ↦ h.elim (fun ⟨c, h₁, hc⟩ ↦ ⟨c, .inl h₁, hc⟩) (fun ⟨c, h₂, hc⟩ ↦ ⟨c, .inr h₂, hc⟩)⟩
private lemma evalDNF_dnfAnd {α : Type*} {k : ℕ} (v : α → G) (xs : Fin k → G)
    (d₁ d₂ : List (List (RawRatModIntLit α k))) :
    evalDNF v xs (dnfAnd d₁ d₂) ↔ evalDNF v xs d₁ ∧ evalDNF v xs d₂ := by
  simp only [evalDNF, dnfAnd, List.mem_flatMap, List.mem_map]
  refine ⟨fun ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, h⟩ ↦ ?_,
    fun ⟨⟨c₁, hc₁, h₁⟩, ⟨c₂, hc₂, h₂⟩⟩ ↦
      ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, List.forall_mem_append.mpr ⟨h₁, h₂⟩⟩⟩
  rw [List.forall_mem_append] at h; exact ⟨⟨c₁, hc₁, h.1⟩, ⟨c₂, hc₂, h.2⟩⟩
private lemma evalDNF_toDNFPair {α : Type*} {k : ℕ} {φ : ratModIntLang.BoundedFormula α k}
    (hφ : φ.IsQF) (v : α → G) (xs : Fin k → G) :
    (evalDNF v xs (toDNFPair φ).1 ↔ φ.Realize v xs) ∧
      (evalDNF v xs (toDNFPair φ).2 ↔ ¬ φ.Realize v xs) := by
  induction hφ with
  | falsum => dsimp only [toDNFPair, BoundedFormula.Realize]; simp [evalDNF]
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ =>
      dsimp only [Term.bdEqual, toDNFPair, BoundedFormula.Realize]; simp [evalDNF, evalRawLit]
    | rel r _ => rcases r with r | r <;> exact Empty.elim r
  | imp _ _ ih₁ ih₂ =>
    dsimp only [toDNFPair]
    rw [evalDNF_append, evalDNF_dnfAnd, ih₁.1, ih₁.2, ih₂.1, ih₂.2, realize_imp]; tauto
private lemma realize_elimExRatModInt_group [Infinite G]
    (hroots : ∀ {m : ℕ}, 0 < m → ∀ u : G, ∃ Y : Finset G, Y.card = m ∧ ∀ y : G, y ∈ Y ↔ y ^ m = u)
    {α : Type*} {n : ℕ} {ψ : ratModIntLang.BoundedFormula α (n + 1)} (hψ : ψ.IsQF)
    (v : α → G) (xs : Fin n → G) :
    (elimExRatModInt ψ).Realize v xs ↔ ∃ y : G, ψ.Realize v (Fin.snoc xs y) := by
  simp only [elimExRatModInt, realize_listSup, List.mem_map, exists_exists_and_eq_and]
  calc (∃ c ∈ (toDNFPair ψ).1, (elimRawClause c).Realize v xs)
      ↔ ∃ c ∈ (toDNFPair ψ).1, ∃ y : G, ∀ lit ∈ c, evalRawLit v (Fin.snoc xs y) lit :=
        exists_congr fun c ↦ and_congr_right fun _ ↦ realize_elimRawClause hroots c v xs
    _ ↔ ∃ y : G, evalDNF v (Fin.snoc xs y) (toDNFPair ψ).1 :=
        ⟨fun ⟨c, hc, y, hy⟩ ↦ ⟨y, c, hc, hy⟩, fun ⟨y, c, hc, hy⟩ ↦ ⟨c, hc, y, hy⟩⟩
    _ ↔ ∃ y : G, ψ.Realize v (Fin.snoc xs y) :=
        exists_congr fun y ↦ (evalDNF_toDNFPair hψ v (Fin.snoc xs y)).1
end InCommGroupWithConsts

private lemma realize_ratModIntModel_eq {M : Type*} [S : ratModIntLang.Structure M]
    [M ⊨ Theory.ratModIntWithConstants] {α : Type*} {k : ℕ}
    (φ : ratModIntLang.BoundedFormula α k) (v : α → M) (xs : Fin k → M) :
    @BoundedFormula.Realize ratModIntLang M S α k φ v xs ↔
      @BoundedFormula.Realize ratModIntLang M
        (@Language.withConstantsStructure Language.group M
          (@TauCeti.Group.structureOfGroup M (commGroupOfModelRatModInt M).toOne
            (commGroupOfModelRatModInt M).toInv (commGroupOfModelRatModInt M).toMul)
          (Multiplicative RatModInt)
          (Language.constantsOn.structure (@constMapOfStructure M S))) α k φ v xs :=
  Eq.to_iff (congrArg (fun S' ↦ @BoundedFormula.Realize ratModIntLang M S' α k φ v xs)
    (withConstantsStructure_eq_of_model M).symm)
private lemma constHom_realize_closedTerm (M : Type*) [S_orig : ratModIntLang.Structure M]
    [hM : M ⊨ Theory.ratModIntWithConstants] (t : ratModIntLang.Term Empty) :
    constHomOfModelRatModInt M (t.realize (Empty.elim : Empty → Multiplicative RatModInt)) =
      t.realize (default : Empty → M) := by
  let _ : CommGroup M := commGroupOfModelRatModInt M
  let fHom : Multiplicative RatModInt →* M := @constHomOfModelRatModInt M S_orig hM
  change fHom (t.realize (Empty.elim : Empty → Multiplicative RatModInt)) = _
  let S_grp : Language.group.Structure M := TauCeti.Group.structureOfGroup M
  let S_con : (Language.constantsOn (Multiplicative RatModInt)).Structure M :=
    Language.constantsOn.structure (@constMapOfStructure M S_orig)
  let S_wc : ratModIntLang.Structure M :=
    @Language.withConstantsStructure Language.group M S_grp (Multiplicative RatModInt) S_con
  have hEq : S_wc = S_orig := @withConstantsStructure_eq_of_model M S_orig hM
  suffices fHom (t.realize (Empty.elim : Empty → Multiplicative RatModInt)) =
      @Term.realize ratModIntLang M S_wc Empty (default : Empty → M) t by rwa [hEq] at this
  induction t with
  | var e => exact e.elim
  | @func l f ts ih =>
    rcases f with f | c
    · cases f with
      | one => exact map_one fHom
      | inv =>
        change fHom ((ts 0).realize Empty.elim)⁻¹ =
          (@Term.realize ratModIntLang M S_wc _ default (ts 0))⁻¹
        rw [map_inv, ih 0]
      | mul =>
        change fHom ((ts 0).realize Empty.elim * (ts 1).realize Empty.elim) =
          (@Term.realize ratModIntLang M S_wc _ default (ts 0)) *
            (@Term.realize ratModIntLang M S_wc _ default (ts 1))
        rw [map_mul, ih 0, ih 1]
    · cases l with
      | zero => rfl
      | succ _ => exact PEmpty.elim c
/-- `ratModIntEffectiveQE` is sound over `Theory.ratModIntWithConstants`. -/
theorem isSound_ratModIntEffectiveQE : ratModIntEffectiveQE.IsSound := by
  refine Theory.EffectiveQE.IsSound.ofElimEx elimExRatModInt
    (fun ψ _ ↦ isQF_elimExRatModInt ψ) (fun ψ hψ M v xs ↦ ?_) decideRatModIntEq _
    (fun t₁ t₂ M ↦ ?_) (fun r _ _ ↦ by rcases r with r | r <;> exact Empty.elim r)
  · have _ : (M : Type _) ⊨ Theory.ratModIntWithConstants := M.is_model
    rw [BoundedFormula.realize_iff, BoundedFormula.realize_ex,
      realize_ratModIntModel_eq (M := (M : Type _))]
    simp_rw [realize_ratModIntModel_eq (M := (M : Type _))]
    have _ : Infinite (M : Type _) := infinite_of_model_ratModIntWithConstants (M : Type _)
    let _ : CommGroup (M : Type _) := commGroupOfModelRatModInt (M : Type _)
    let _ : Language.group.Structure (M : Type _) := TauCeti.Group.structureOfGroup (M : Type _)
    let _ : (Language.constantsOn (Multiplicative RatModInt)).Structure (M : Type _) :=
      Language.constantsOn.structure (@constMapOfStructure (M : Type _) M.struc)
    exact (realize_elimExRatModInt_group
      (fun hm u ↦ exists_root_finset_of_model (M : Type _) hm u) hψ v xs).symm
  · have _ : (M : Type _) ⊨ Theory.ratModIntWithConstants := M.is_model
    rw [decideRatModIntEq, decide_eq_true_eq, ← constHom_realize_closedTerm (M : Type _) t₁,
      ← constHom_realize_closedTerm (M : Type _) t₂]
    exact (constHomOfModelRatModInt_injective (M : Type _)).eq_iff
end EffectiveQESoundness

/-! ### 5. Completeness, Szmielew Decidability, Quotient Transfer, and Sentence Benchmarks -/

/-- `Theory.ratModIntWithConstants` admits quantifier elimination. -/
theorem hasQuantifierElimination_ratModIntWithConstants :
    Theory.ratModIntWithConstants.HasQuantifierElimination :=
  ratModIntEffectiveQE.hasQuantifierElimination isSound_ratModIntEffectiveQE
/-- `Theory.ratModIntWithConstants` is model-complete. -/
theorem isModelComplete_ratModIntWithConstants : Theory.ratModIntWithConstants.IsModelComplete :=
  ratModIntEffectiveQE.isModelComplete isSound_ratModIntEffectiveQE
/-- `Theory.ratModIntWithConstants` is complete. -/
theorem isComplete_ratModIntWithConstants : Theory.ratModIntWithConstants.IsComplete :=
  ratModIntEffectiveQE.isComplete isSound_ratModIntEffectiveQE isSatisfiable_ratModIntWithConstants
/-- `Theory.ratModIntWithConstants` axiomatizes the complete `ratModIntLang`-theory of `ℚ / ℤ`. -/
theorem eq_completeTheory_ratModIntWithConstants :
    {φ : ratModIntLang.Sentence | Theory.ratModIntWithConstants ⊨ᵇ φ} =
      ratModIntLang.completeTheory (Multiplicative RatModInt) :=
  ratModIntEffectiveQE.eq_completeTheory isSound_ratModIntEffectiveQE (Multiplicative RatModInt)
/-- Truth of `φ` in `Multiplicative RatModInt` agrees with `ratModIntEffectiveQE.decideSentence`. -/
theorem realize_sentence_multiplicative_ratModInt_iff_decideSentence (φ : ratModIntLang.Sentence) :
    Multiplicative RatModInt ⊨ φ ↔ ratModIntEffectiveQE.decideSentence φ = true :=
  ratModIntEffectiveQE.realize_sentence_iff_decideSentence isSound_ratModIntEffectiveQE _ φ
/-- Computable `DecidablePred` for sentence satisfaction in `Multiplicative RatModInt`. -/
@[instance_reducible] def decidableRealizeRatModIntWithConstants :
    DecidablePred (fun φ : ratModIntLang.Sentence ↦ Multiplicative RatModInt ⊨ φ) :=
  ratModIntEffectiveQE.decidableRealize isSound_ratModIntEffectiveQE (Multiplicative RatModInt)
/-- **Turing decidability** of `Theory.ratModIntWithConstants` (`Theory.IsDecidable`). -/
theorem isDecidable_ratModIntWithConstants : Theory.ratModIntWithConstants.IsDecidable :=
  Theory.isDecidable_of_isComplete_of_isRE isComplete_ratModIntWithConstants
    isRE_ratModIntWithConstants
private lemma completeTheory_models_sentence_iff {L : Language} (M : Type*) [L.Structure M]
    [Nonempty M] (σ : L.Sentence) : (L.completeTheory M ⊨ᵇ σ) ↔ M ⊨ σ :=
  have _ : M ⊨ L.completeTheory M := ⟨fun _ h ↦ h⟩
  ⟨fun h ↦ h.realize_sentence M,
    fun h ↦ Theory.models_sentence_iff.mpr fun N ↦ N.is_model.realize_of_mem σ h⟩
/-- **Turing decidability** of the complete `ratModIntLang`-theory of `Multiplicative RatModInt`. -/
theorem isDecidable_completeTheory_ratModIntWithConstants :
    (ratModIntLang.completeTheory (Multiplicative RatModInt)).IsDecidable := by
  rw [Theory.isDecidable_iff]
  refine isDecidable_ratModIntWithConstants.of_eq fun _ ↦ exists_congr fun σ ↦
    and_congr_left fun _ ↦ ?_
  rw [completeTheory_models_sentence_iff]
  exact (isComplete_ratModIntWithConstants.realize_sentence_iff σ (Multiplicative RatModInt)).symm
/-- Group-sentence truth in `Multiplicative RatModInt` reduces to `decideSentence`. -/
theorem realize_groupSentence_multiplicative_ratModInt_iff_decideSentence
    (φ : Language.group.Sentence) :
    Multiplicative RatModInt ⊨ φ ↔ ratModIntEffectiveQE.decideSentence
      ((Language.group.lhomWithConstants (Multiplicative RatModInt)).onSentence φ) = true := by
  rw [← realize_sentence_multiplicative_ratModInt_iff_decideSentence]
  exact ((Language.group.lhomWithConstants (Multiplicative RatModInt)).realize_onSentence _ φ).symm
/-- **Szmielew decidability for `ℚ / ℤ`** in the parameter-free group language `Language.group`. -/
theorem isDecidable_completeTheory_ratModInt :
    (Language.group.completeTheory (Multiplicative RatModInt)).IsDecidable := by
  refine Theory.isDecidable_of_lhom (Language.group.lhomWithConstants (Multiplicative RatModInt))
    (fun _ c ↦ 2 * c) (fun _ c ↦ 2 * c)
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂
    (fun _ ↦ rfl) (fun r ↦ nomatch r) (fun σ ↦ ?_) isDecidable_ratModIntWithConstants
  rw [completeTheory_models_sentence_iff,
    ← isComplete_ratModIntWithConstants.realize_sentence_iff _ (Multiplicative RatModInt),
    (Language.group.lhomWithConstants (Multiplicative RatModInt)).realize_onSentence _ σ]
/-- `Multiplicative RatModInt` satisfies the `2`-divisibility sentence `∀ x ∃ y, y ^ 2 = x`. -/
theorem models_divisibleSentence_two_ratModInt :
    Multiplicative RatModInt ⊨ divisibleSentence 2 := by
  rw [realize_divisibleSentence_iff]; intro x
  obtain ⟨y, hy⟩ := RatModInt.exists_nsmul_eq (by decide : 0 < 2) (Multiplicative.toAdd x)
  exact ⟨Multiplicative.ofAdd y, Multiplicative.toAdd.injective (by simpa [toAdd_pow] using hy)⟩
/-- `ratModIntEffectiveQE.decideSentence` evaluates lifted `divisibleSentence 2` to `true`. -/
theorem decideSentence_divisibleSentence_two :
    ratModIntEffectiveQE.decideSentence
      ((Language.group.lhomWithConstants (Multiplicative RatModInt)).onSentence
        (divisibleSentence 2)) = true :=
  (realize_groupSentence_multiplicative_ratModInt_iff_decideSentence _).mp
    models_divisibleSentence_two_ratModInt
/-- `Multiplicative RatModInt` refutes `torsionFreeSentence 2` (witnessed by `1 / 2 mod 1`). -/
theorem not_models_torsionFreeSentence_two_ratModInt :
    ¬ Multiplicative RatModInt ⊨ torsionFreeSentence 2 := by
  rw [realize_torsionFreeSentence_iff]; push Not
  refine ⟨Multiplicative.ofAdd (RatModInt.ofFinTorsion 2 ⟨1, by decide⟩),
    Multiplicative.toAdd.injective (by simp [toAdd_pow]), fun h ↦ ?_⟩
  have hv := congrArg (fun x : Multiplicative RatModInt ↦ (Multiplicative.toAdd x).val) h
  simp [RatModInt.val_ofFinTorsion] at hv
/-- `ratModIntEffectiveQE.decideSentence` evaluates lifted `torsionFreeSentence 2` to `false`. -/
theorem decideSentence_torsionFreeSentence_two :
    ratModIntEffectiveQE.decideSentence
      ((Language.group.lhomWithConstants (Multiplicative RatModInt)).onSentence
        (torsionFreeSentence 2)) = false := by
  rw [Bool.eq_false_iff, Ne, ← realize_groupSentence_multiplicative_ratModInt_iff_decideSentence]
  exact not_models_torsionFreeSentence_two_ratModInt

section QuotientTransfer
attribute [local instance] TauCeti.Group.structureOfGroup
/-- Elementary equivalence `Multiplicative RatModInt ≅[Language.group] RatModIntGrp`. -/
theorem elementarilyEquivalent_ratModIntGrp :
    Multiplicative RatModInt ≅[Language.group] RatModIntGrp :=
  StrongHomClass.elementarilyEquivalent languageEquivQuotient
/-- Complete `Language.group`-theories of `Multiplicative RatModInt` and `RatModIntGrp` coincide. -/
theorem completeTheory_ratModInt_eq_ratModIntGrp :
    Language.group.completeTheory (Multiplicative RatModInt) =
      Language.group.completeTheory RatModIntGrp := elementarilyEquivalent_ratModIntGrp
/-- **Szmielew decidability** transferred to `RatModIntGrp` over `Language.group`. -/
theorem isDecidable_completeTheory_ratModIntGrp :
    (Language.group.completeTheory RatModIntGrp).IsDecidable :=
  completeTheory_ratModInt_eq_ratModIntGrp ▸ isDecidable_completeTheory_ratModInt
/-- Sentence satisfaction on `RatModIntGrp` reduces to `ratModIntEffectiveQE.decideSentence`. -/
theorem realize_groupSentence_ratModIntGrp_iff_decideSentence (φ : Language.group.Sentence) :
    RatModIntGrp ⊨ φ ↔ ratModIntEffectiveQE.decideSentence
      ((Language.group.lhomWithConstants (Multiplicative RatModInt)).onSentence φ) = true := by
  rw [← elementarilyEquivalent_iff.mp elementarilyEquivalent_ratModIntGrp φ,
    realize_groupSentence_multiplicative_ratModInt_iff_decideSentence]
/-- `Multiplicative (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))` satisfies `divisibleSentence 2`. -/
theorem models_divisibleSentence_two_ratModIntGrp : RatModIntGrp ⊨ divisibleSentence 2 :=
  (elementarilyEquivalent_iff.mp elementarilyEquivalent_ratModIntGrp _).mp
    models_divisibleSentence_two_ratModInt
/-- `Multiplicative (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))` refutes `torsionFreeSentence 2`. -/
theorem not_models_torsionFreeSentence_two_ratModIntGrp : ¬ RatModIntGrp ⊨ torsionFreeSentence 2 :=
  mt (elementarilyEquivalent_iff.mp elementarilyEquivalent_ratModIntGrp _).mpr
    not_models_torsionFreeSentence_two_ratModInt
end QuotientTransfer

end FirstOrder.Language.group
