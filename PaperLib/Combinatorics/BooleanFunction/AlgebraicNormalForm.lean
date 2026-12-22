module

public import PaperLib.Algebra.Category.BoolRing
public import PaperLib.Combinatorics.BooleanFunction.CNFFormula
public import PaperLib.Combinatorics.BooleanFunction.DNFFormula

/-!
# Algebraic Normal Form, Boolean Ring Join Calculus, and Dual CNF Encoding

Develops $\mathbb{F}_2$-algebraic bridges for Boolean functions, general Boolean ring join
calculus, Zhegalkin / Algebraic Normal Form (ANF) inversion, Post–Quine DNF completeness, and the
dual polynomial encoding of clauses and CNF formulas.

## Main declarations

- `BooleanFunction.boolEquivZMod2`, `BooleanFunction.boolEquivZMod2Dual`,
  `BooleanFunction.boolFunEquivZMod2`, `BooleanFunction.boolFunEquivZMod2Dual`,
  `BooleanFunction.asBoolRingEquivZMod2`, `BooleanFunction.asBoolRingFunEquivZMod2`: standard and
  dual `Bool` ↔ `ZMod 2` bridges and ring isomorphisms.
- `BooleanFunction.boolJoin`, `BooleanFunction.finBoolJoin`, `BooleanFunction.listBoolJoin`,
  `BooleanFunction.finBoolJoin_eq_sum_of_pairwise_mul_eq_zero`,
  `BooleanFunction.listBoolJoin_eq_sum_of_pairwise_mul_eq_zero`: Boolean ring join calculus and
  orthogonal sum reduction.
- `BooleanFunction.mintermPoly`, `BooleanFunction.mintermFun`,
  `BooleanFunction.IsMultilinearPoly`, `BooleanFunction.anfCoeff`, `BooleanFunction.anfPoly`,
  `BooleanFunction.eval_anfPoly`, `BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq`,
  `BooleanFunction.booleanizationMvPolynomialEquiv`, `BooleanFunction.DNFFormula.fullMinterm`,
  `BooleanFunction.DNFFormula.ofTruthTable`, `BooleanFunction.DNFFormula.computes_ofTruthTable`:
  Zhegalkin / ANF Möbius inversion, Booleanization isomorphism, and Post–Quine DNF completeness.
- `BooleanFunction.literalDualPoly`, `BooleanFunction.clauseDualPoly`,
  `BooleanFunction.cnfDualPoly`, `BooleanFunction.literalDualFun`, `BooleanFunction.clauseDualFun`,
  `BooleanFunction.cnfDualFun`, `BooleanFunction.IsPairwiseComplementary`,
  `BooleanFunction.IsCNFSatisfiable`,
  `BooleanFunction.isCNFSatisfiable_iff_exists_cnfDualFun_eq_zero`,
  `BooleanFunction.cnfDualFun_eq_sum_of_isPairwiseComplementary`,
  `BooleanFunction.cnfDualFun_eq_mul_of_mem_all`: dual polynomial encoding of clauses and CNFs.

## References

* Pelle Brooke Borgeke, *SAT Solving by Multiplication in and Addition out of Clauses*,
  arXiv:2610.30523 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BooleanFunction

/-! ### Standard and Dual `Bool` ↔ `ZMod 2` Bridges -/

section BoolZMod2

/-- Standard equivalence `Bool ≃ ZMod 2` sending `true ↦ 1` and `false ↦ 0`. -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := z == 1
  left_inv b := by cases b <;> rfl
  right_inv z := by fin_cases z <;> rfl

lemma boolEquivZMod2_def :
    boolEquivZMod2 = ⟨fun b ↦ if b then 1 else 0, fun z ↦ z == 1,
      fun b ↦ by cases b <;> rfl, fun z ↦ by fin_cases z <;> rfl⟩ := rfl

@[simp, grind =] lemma boolEquivZMod2_apply (b : Bool) :
    boolEquivZMod2 b = if b then 1 else 0 := rfl

@[simp, grind =] lemma boolEquivZMod2_symm_apply (z : ZMod 2) :
    boolEquivZMod2.symm z = (z == 1) := rfl

/-- Under `boolEquivZMod2`, negation corresponds to adding `1` in `ZMod 2`. -/
lemma boolEquivZMod2_not (b : Bool) : boolEquivZMod2 (!b) = boolEquivZMod2 b + 1 := by
  cases b <;> decide

/-- Under `boolEquivZMod2`, conjunction corresponds to multiplication. -/
lemma boolEquivZMod2_and (a b : Bool) :
    boolEquivZMod2 (a && b) = boolEquivZMod2 a * boolEquivZMod2 b := by
  cases a <;> cases b <;> decide

/-- Under `boolEquivZMod2`, disjunction corresponds to `a * b + a + b`. -/
lemma boolEquivZMod2_or (a b : Bool) : boolEquivZMod2 (a || b) =
    boolEquivZMod2 a * boolEquivZMod2 b + boolEquivZMod2 a + boolEquivZMod2 b := by
  cases a <;> cases b <;> decide

/-- Under `boolEquivZMod2`, exclusive-or corresponds to addition in `ZMod 2`. -/
lemma boolEquivZMod2_xor (a b : Bool) :
    boolEquivZMod2 (a ^^ b) = boolEquivZMod2 a + boolEquivZMod2 b := by
  cases a <;> cases b <;> decide

/-- Under `boolEquivZMod2`, Boolean equality corresponds to `a + b + 1`. -/
lemma boolEquivZMod2_beq (a b : Bool) :
    boolEquivZMod2 (a == b) = boolEquivZMod2 a + boolEquivZMod2 b + 1 := by
  cases a <;> cases b <;> decide

/-- Dual equivalence `Bool ≃ ZMod 2` sending `true ↦ 0` and `false ↦ 1`. -/
def boolEquivZMod2Dual : Bool ≃ ZMod 2 where
  toFun b := if b then 0 else 1
  invFun z := z == 0
  left_inv b := by cases b <;> rfl
  right_inv z := by fin_cases z <;> rfl

lemma boolEquivZMod2Dual_def :
    boolEquivZMod2Dual = ⟨fun b ↦ if b then 0 else 1, fun z ↦ z == 0,
      fun b ↦ by cases b <;> rfl, fun z ↦ by fin_cases z <;> rfl⟩ := rfl

@[simp, grind =] lemma boolEquivZMod2Dual_apply (b : Bool) :
    boolEquivZMod2Dual b = if b then 0 else 1 := rfl

@[simp, grind =] lemma boolEquivZMod2Dual_symm_apply (z : ZMod 2) :
    boolEquivZMod2Dual.symm z = (z == 0) := rfl

/-- `boolEquivZMod2Dual` shifts `boolEquivZMod2` by `1` in `ZMod 2`. -/
lemma boolEquivZMod2Dual_eq_add_one (b : Bool) :
    boolEquivZMod2Dual b = boolEquivZMod2 b + 1 := by cases b <;> decide

/-- Under `boolEquivZMod2Dual`, negation corresponds to adding `1` in `ZMod 2`. -/
lemma boolEquivZMod2Dual_not (b : Bool) :
    boolEquivZMod2Dual (!b) = boolEquivZMod2Dual b + 1 := by cases b <;> decide

/-- Under `boolEquivZMod2Dual`, disjunction corresponds to multiplication in `ZMod 2`. -/
lemma boolEquivZMod2Dual_or (a b : Bool) :
    boolEquivZMod2Dual (a || b) = boolEquivZMod2Dual a * boolEquivZMod2Dual b := by
  cases a <;> cases b <;> decide

/-- Under `boolEquivZMod2Dual`, conjunction corresponds to `a * b + a + b`. -/
lemma boolEquivZMod2Dual_and (a b : Bool) : boolEquivZMod2Dual (a && b) =
    boolEquivZMod2Dual a * boolEquivZMod2Dual b + boolEquivZMod2Dual a + boolEquivZMod2Dual b := by
  cases a <;> cases b <;> decide

/-- Under `boolEquivZMod2Dual`, conjunction equals `(a + 1) * (b + 1) + 1`. -/
lemma boolEquivZMod2Dual_and_eq_compl_mul_compl (a b : Bool) : boolEquivZMod2Dual (a && b) =
    (boolEquivZMod2Dual a + 1) * (boolEquivZMod2Dual b + 1) + 1 := by cases a <;> cases b <;> decide

/-- Under `boolEquivZMod2Dual`, Boolean equality corresponds to addition in `ZMod 2`. -/
lemma boolEquivZMod2Dual_beq (a b : Bool) :
    boolEquivZMod2Dual (a == b) = boolEquivZMod2Dual a + boolEquivZMod2Dual b := by
  cases a <;> cases b <;> decide

/-- Under `boolEquivZMod2Dual`, exclusive-or corresponds to `a + b + 1`. -/
lemma boolEquivZMod2Dual_xor (a b : Bool) :
    boolEquivZMod2Dual (a ^^ b) = boolEquivZMod2Dual a + boolEquivZMod2Dual b + 1 := by
  cases a <;> cases b <;> decide

/-- Coordinatewise standard equivalence `(σ → Bool) ≃ (σ → ZMod 2)`. -/
def boolFunEquivZMod2 (σ : Type*) : (σ → Bool) ≃ (σ → ZMod 2) :=
  Equiv.piCongrRight fun _ ↦ boolEquivZMod2

lemma boolFunEquivZMod2_def (σ : Type*) :
    boolFunEquivZMod2 σ = Equiv.piCongrRight fun _ ↦ boolEquivZMod2 := rfl

@[simp, grind =] lemma boolFunEquivZMod2_apply {σ : Type*} (x : σ → Bool) (i : σ) :
    boolFunEquivZMod2 σ x i = boolEquivZMod2 (x i) := rfl

@[simp, grind =] lemma boolFunEquivZMod2_symm_apply {σ : Type*} (u : σ → ZMod 2) (i : σ) :
    (boolFunEquivZMod2 σ).symm u i = boolEquivZMod2.symm (u i) := rfl

/-- Coordinatewise dual equivalence `(σ → Bool) ≃ (σ → ZMod 2)`. -/
def boolFunEquivZMod2Dual (σ : Type*) : (σ → Bool) ≃ (σ → ZMod 2) :=
  Equiv.piCongrRight fun _ ↦ boolEquivZMod2Dual

lemma boolFunEquivZMod2Dual_def (σ : Type*) :
    boolFunEquivZMod2Dual σ = Equiv.piCongrRight fun _ ↦ boolEquivZMod2Dual := rfl

@[simp, grind =] lemma boolFunEquivZMod2Dual_apply {σ : Type*} (x : σ → Bool) (i : σ) :
    boolFunEquivZMod2Dual σ x i = boolEquivZMod2Dual (x i) := rfl

@[simp, grind =] lemma boolFunEquivZMod2Dual_symm_apply {σ : Type*} (u : σ → ZMod 2) (i : σ) :
    (boolFunEquivZMod2Dual σ).symm u i = boolEquivZMod2Dual.symm (u i) := rfl

/-- Canonical ring isomorphism `AsBoolRing Bool ≃+* ZMod 2`. -/
def asBoolRingEquivZMod2 : AsBoolRing Bool ≃+* ZMod 2 where
  toEquiv := ofBoolRing.trans boolEquivZMod2
  map_mul' a b := by
    change boolEquivZMod2 (ofBoolRing (a * b)) =
      boolEquivZMod2 (ofBoolRing a) * boolEquivZMod2 (ofBoolRing b)
    rw [ofBoolRing_mul]
    exact boolEquivZMod2_and (ofBoolRing a) (ofBoolRing b)
  map_add' a b := by
    change boolEquivZMod2 (ofBoolRing (a + b)) =
      boolEquivZMod2 (ofBoolRing a) + boolEquivZMod2 (ofBoolRing b)
    rw [ofBoolRing_add]
    have h : ∀ x y : Bool,
        boolEquivZMod2 (symmDiff x y) = boolEquivZMod2 x + boolEquivZMod2 y := by
      intro x y; cases x <;> cases y <;> decide
    exact h (ofBoolRing a) (ofBoolRing b)

lemma asBoolRingEquivZMod2_def :
    asBoolRingEquivZMod2.toEquiv = ofBoolRing.trans boolEquivZMod2 := rfl

@[simp, grind =] lemma asBoolRingEquivZMod2_apply (b : AsBoolRing Bool) :
    asBoolRingEquivZMod2 b = boolEquivZMod2 (ofBoolRing b) := rfl

@[simp, grind =] lemma asBoolRingEquivZMod2_symm_apply (z : ZMod 2) :
    asBoolRingEquivZMod2.symm z = toBoolRing (boolEquivZMod2.symm z) := rfl

/-- Canonical ring isomorphism `AsBoolRing (Ω → Bool) ≃+* (Ω → ZMod 2)`. -/
def asBoolRingFunEquivZMod2 (Ω : Type*) : AsBoolRing (Ω → Bool) ≃+* (Ω → ZMod 2) where
  toEquiv := ofBoolRing.trans (boolFunEquivZMod2 Ω)
  map_mul' f g := by
    ext ω
    change boolEquivZMod2 (ofBoolRing (f * g) ω) =
      boolEquivZMod2 (ofBoolRing f ω) * boolEquivZMod2 (ofBoolRing g ω)
    rw [ofBoolRing_mul]
    exact boolEquivZMod2_and (ofBoolRing f ω) (ofBoolRing g ω)
  map_add' f g := by
    ext ω
    change boolEquivZMod2 (ofBoolRing (f + g) ω) =
      boolEquivZMod2 (ofBoolRing f ω) + boolEquivZMod2 (ofBoolRing g ω)
    rw [ofBoolRing_add]
    have h : ∀ x y : Bool,
        boolEquivZMod2 (symmDiff x y) = boolEquivZMod2 x + boolEquivZMod2 y := by
      intro x y; cases x <;> cases y <;> decide
    exact h (ofBoolRing f ω) (ofBoolRing g ω)

lemma asBoolRingFunEquivZMod2_def (Ω : Type*) :
    (asBoolRingFunEquivZMod2 Ω).toEquiv = ofBoolRing.trans (boolFunEquivZMod2 Ω) := rfl

@[simp, grind =] lemma asBoolRingFunEquivZMod2_apply {Ω : Type*} (f : AsBoolRing (Ω → Bool))
    (ω : Ω) : asBoolRingFunEquivZMod2 Ω f ω = boolEquivZMod2 (ofBoolRing f ω) := rfl

@[simp, grind =] lemma asBoolRingFunEquivZMod2_symm_apply {Ω : Type*} (g : Ω → ZMod 2) :
    (asBoolRingFunEquivZMod2 Ω).symm g = toBoolRing ((boolFunEquivZMod2 Ω).symm g) := rfl

end BoolZMod2

/-! ### Boolean Ring Join Calculus -/

section BoolJoinCalculus

/-- Pointwise product of Boolean rings is a Boolean ring. -/
instance instBooleanRingPi {ι : Type*} {β : ι → Type*} [∀ i, BooleanRing (β i)] :
    BooleanRing (∀ i, β i) where
  isIdempotentElem f := funext fun i ↦ BooleanRing.isIdempotentElem (f i)

section RingHelpers

variable {R : Type*} [BooleanRing R]

/-- Any positive natural power of an element in a Boolean ring equals itself. -/
lemma pow_eq_self_of_pos {a : R} {n : ℕ} (hn : 0 < n) : a ^ n = a := by
  induction n, hn using Nat.le_induction with
  | base => exact pow_one a
  | succ _ _ ih => rw [pow_succ, ih, BooleanRing.mul_self]

/-- Every even natural scalar multiple vanishes in a Boolean ring. -/
lemma even_nsmul_eq_zero {n : ℕ} (hn : Even n) (a : R) : n • a = 0 := by
  rcases hn with ⟨k, rfl⟩; rw [← two_mul, mul_nsmul, two_nsmul, BooleanRing.add_self, nsmul_zero]

/-- Every odd natural scalar multiple equals the element itself in a Boolean ring. -/
lemma odd_nsmul_eq_self {n : ℕ} (hn : Odd n) (a : R) : n • a = a := by
  rcases hn with ⟨k, rfl⟩; rw [add_nsmul, even_nsmul_eq_zero (even_two_mul k), zero_add, one_nsmul]

/-- Complementing twice in a Boolean ring returns the original element: `(a + 1) + 1 = a`. -/
lemma add_one_add_one (a : R) : (a + 1) + 1 = a := by rw [add_assoc, BooleanRing.add_self, add_zero]

/-- Every element of a Boolean ring is orthogonal to its complement: `a * (a + 1) = 0`. -/
lemma mul_add_one_self (a : R) : a * (a + 1) = 0 := by
  rw [add_comm a 1, BooleanRing.mul_one_add_self]

/-- The Boolean ring join operation $a \vee b := a b + a + b$ in any Boolean ring `R`. -/
def boolJoin (a b : R) : R := a * b + a + b

lemma boolJoin_def (a b : R) : boolJoin a b = a * b + a + b := rfl

/-- De Morgan expression `boolJoin a b = (a + 1) * (b + 1) + 1`. -/
lemma boolJoin_eq_compl_mul_compl (a b : R) : boolJoin a b = (a + 1) * (b + 1) + 1 := by
  calc boolJoin a b = a * b + a + b + (1 + 1) := by
        rw [boolJoin_def, BooleanRing.add_self, add_zero]
    _ = (a + 1) * (b + 1) + 1 := by ring

/-- Disjoint-minterm expansion `boolJoin a b = a * b + a * (b + 1) + (a + 1) * b`. -/
lemma boolJoin_eq_mul_add_mul_compl_add (a b : R) :
    boolJoin a b = a * b + a * (b + 1) + (a + 1) * b := by
  calc boolJoin a b = (a * b + a * b) + (a * b + a + b) := by
        rw [boolJoin_def, BooleanRing.add_self, zero_add]
    _ = a * b + a * (b + 1) + (a + 1) * b := by ring

/-- Left-complemented expression `boolJoin a b = a * (b + 1) + b`. -/
lemma boolJoin_eq_mul_compl_add (a b : R) : boolJoin a b = a * (b + 1) + b := by
  rw [boolJoin_def]; ring

/-- Right-complemented expression `boolJoin a b = (a + 1) * b + a`. -/
lemma boolJoin_eq_compl_mul_add (a b : R) : boolJoin a b = (a + 1) * b + a := by
  rw [boolJoin_def]; ring

/-- Commutativity of `BooleanFunction.boolJoin`. -/
lemma boolJoin_comm (a b : R) : boolJoin a b = boolJoin b a := by simp only [boolJoin_def]; ring

/-- Associativity of `BooleanFunction.boolJoin`. -/
lemma boolJoin_assoc (a b c : R) : boolJoin (boolJoin a b) c = boolJoin a (boolJoin b c) := by
  simp only [boolJoin_def]; ring

/-- Idempotence of `BooleanFunction.boolJoin`. -/
@[simp, grind =] lemma boolJoin_self (a : R) : boolJoin a a = a := by
  rw [boolJoin_def, BooleanRing.mul_self, add_assoc, BooleanRing.add_self, add_zero]

/-- Right identity `0` for `BooleanFunction.boolJoin`. -/
@[simp, grind =] lemma boolJoin_zero (a : R) : boolJoin a 0 = a := by
  rw [boolJoin_def, mul_zero, zero_add, add_zero]

/-- Left identity `0` for `BooleanFunction.boolJoin`. -/
@[simp, grind =] lemma zero_boolJoin (a : R) : boolJoin 0 a = a := by
  rw [boolJoin_comm, boolJoin_zero]

/-- Right absorbing element `1` for `BooleanFunction.boolJoin`. -/
@[simp, grind =] lemma boolJoin_one (a : R) : boolJoin a 1 = 1 := by
  rw [boolJoin_eq_compl_mul_compl, BooleanRing.add_self, mul_zero, zero_add]

/-- Left absorbing element `1` for `BooleanFunction.boolJoin`. -/
@[simp, grind =] lemma one_boolJoin (a : R) : boolJoin 1 a = 1 := by
  rw [boolJoin_comm, boolJoin_one]

/-- Left distributivity of multiplication over `BooleanFunction.boolJoin`. -/
lemma mul_boolJoin (c a b : R) : c * boolJoin a b = boolJoin (c * a) (c * b) := by
  calc c * boolJoin a b = (c * c) * a * b + c * a + c * b := by
        rw [boolJoin_def, BooleanRing.mul_self]; ring
    _ = boolJoin (c * a) (c * b) := by rw [boolJoin_def]; ring

/-- Right distributivity of multiplication over `BooleanFunction.boolJoin`. -/
lemma boolJoin_mul (a b c : R) : boolJoin a b * c = boolJoin (a * c) (b * c) := by
  rw [mul_comm, mul_boolJoin, mul_comm c a, mul_comm c b]

/-- A binary Boolean join vanishes if and only if both arguments vanish. -/
lemma boolJoin_eq_zero_iff {a b : R} : boolJoin a b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, boolJoin_zero]⟩
  · have h1 : a * boolJoin a b = a * a * b + a * a + a * b := by rw [boolJoin_def]; ring
    rw [h, mul_zero, BooleanRing.mul_self, add_right_comm, BooleanRing.add_self, zero_add] at h1
    exact h1.symm
  · have h1 : b * boolJoin a b = b * b * a + b * b + b * a := by
      rw [boolJoin_comm, boolJoin_def]; ring
    rw [h, mul_zero, BooleanRing.mul_self, add_right_comm, BooleanRing.add_self, zero_add] at h1
    exact h1.symm

/-- When `a * b = 0`, `BooleanFunction.boolJoin a b` reduces to `a + b`. -/
lemma boolJoin_eq_add_of_mul_eq_zero {a b : R} (h : a * b = 0) : boolJoin a b = a + b := by
  rw [boolJoin_def, h, zero_add]

/-- Bridge identifying `BooleanFunction.boolJoin` with the supremum in `AsBoolAlg R`. -/
lemma boolJoin_eq_ofBoolAlg_sup (a b : R) :
    boolJoin a b = ofBoolAlg (toBoolAlg a ⊔ toBoolAlg b) := by
  rw [boolJoin_def, ofBoolAlg_sup, ofBoolAlg_toBoolAlg, ofBoolAlg_toBoolAlg]; ring

end RingHelpers

section FinBoolJoin

variable {ι R : Type*} [BooleanRing R]

/-- Finite iterated Boolean join over a `Finset`, defined by `1 + ∏ i ∈ s, (1 + f i)`. -/
def finBoolJoin (s : Finset ι) (f : ι → R) : R := 1 + ∏ i ∈ s, (1 + f i)

lemma finBoolJoin_def (s : Finset ι) (f : ι → R) :
    finBoolJoin s f = 1 + ∏ i ∈ s, (1 + f i) := rfl

/-- The finite Boolean join over the empty finset is `0`. -/
@[simp, grind =] lemma finBoolJoin_empty (f : ι → R) : finBoolJoin (∅ : Finset ι) f = 0 := by
  rw [finBoolJoin_def, Finset.prod_empty, BooleanRing.add_self]

/-- The finite Boolean join over a singleton `{i}` equals `f i`. -/
@[simp, grind =] lemma finBoolJoin_singleton (i : ι) (f : ι → R) :
    finBoolJoin ({i} : Finset ι) f = f i := by
  rw [finBoolJoin_def, Finset.prod_singleton, add_comm 1 (f i), add_comm 1 (f i + 1),
    add_one_add_one]

/-- Inserting a fresh element into `BooleanFunction.finBoolJoin` applies `boolJoin`. -/
@[simp] lemma finBoolJoin_insert [DecidableEq ι] {i : ι} {s : Finset ι} (hi : i ∉ s) (f : ι → R) :
    finBoolJoin (insert i s) f = boolJoin (f i) (finBoolJoin s f) := by
  rw [finBoolJoin_def, Finset.prod_insert hi, boolJoin_eq_compl_mul_compl, finBoolJoin_def,
    add_comm 1 (∏ j ∈ s, _), add_one_add_one, add_comm (f i) 1, add_comm _ 1]

private lemma boolJoin_finBoolJoin_of_mem {i : ι} {s : Finset ι} (hi : i ∈ s) (f : ι → R) :
    boolJoin (f i) (finBoolJoin s f) = finBoolJoin s f := by
  classical
  rw [← Finset.insert_erase hi, finBoolJoin_insert (Finset.notMem_erase i s),
    ← boolJoin_assoc, boolJoin_self]

/-- `BooleanFunction.finBoolJoin` turns finset union into binary `boolJoin`. -/
lemma finBoolJoin_union [DecidableEq ι] (s t : Finset ι) (f : ι → R) :
    finBoolJoin (s ∪ t) f = boolJoin (finBoolJoin s f) (finBoolJoin t f) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.empty_union, finBoolJoin_empty, zero_boolJoin]
  | insert a s ha ih =>
    rw [Finset.insert_union, finBoolJoin_insert ha, boolJoin_assoc, ← ih]
    by_cases hat : a ∈ t
    · have hat' : a ∈ s ∪ t := Finset.mem_union_right s hat
      rw [Finset.insert_eq_of_mem hat', boolJoin_finBoolJoin_of_mem hat']
    · have hat' : a ∉ s ∪ t := fun h ↦ (Finset.mem_union.mp h).elim ha hat
      exact finBoolJoin_insert hat' f

/-- A finite Boolean join vanishes if and only if every term vanishes on `s`. -/
lemma finBoolJoin_eq_zero_iff (s : Finset ι) (f : ι → R) :
    finBoolJoin s f = 0 ↔ ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [finBoolJoin_insert ha, boolJoin_eq_zero_iff, ih, Finset.forall_mem_insert]

/-- Left multiplication distributes across `BooleanFunction.finBoolJoin`. -/
lemma finBoolJoin_mul_left (s : Finset ι) (a : R) (f : ι → R) :
    finBoolJoin s (fun i ↦ a * f i) = a * finBoolJoin s f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [finBoolJoin_insert hi, finBoolJoin_insert hi, ih, mul_boolJoin]

/-- Orthogonal sum reduction: if `f i * f j = 0` for all distinct `i, j ∈ s`, then
`BooleanFunction.finBoolJoin` collapses to `∑ i ∈ s, f i`. -/
theorem finBoolJoin_eq_sum_of_pairwise_mul_eq_zero {s : Finset ι} {f : ι → R}
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * f j = 0) : finBoolJoin s f = ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [finBoolJoin_insert ha, Finset.sum_insert ha,
      ih fun i hi j hj ↦ h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)]
    refine boolJoin_eq_add_of_mul_eq_zero ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j hj ↦
      h a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) (fun h' ↦ ha (h' ▸ hj))

end FinBoolJoin

section ListBoolJoin

variable {R : Type*} [BooleanRing R]

/-- List iterated Boolean join, defined by folding `BooleanFunction.boolJoin` from `0`. -/
def listBoolJoin (l : List R) : R := l.foldr boolJoin 0

lemma listBoolJoin_def (l : List R) : listBoolJoin l = l.foldr boolJoin 0 := rfl

@[simp, grind =] lemma listBoolJoin_nil : listBoolJoin ([] : List R) = 0 := rfl

@[simp, grind =] lemma listBoolJoin_cons (a : R) (l : List R) :
    listBoolJoin (a :: l) = boolJoin a (listBoolJoin l) := rfl

/-- `BooleanFunction.listBoolJoin` turns list append into `BooleanFunction.boolJoin`. -/
lemma listBoolJoin_append (l₁ l₂ : List R) :
    listBoolJoin (l₁ ++ l₂) = boolJoin (listBoolJoin l₁) (listBoolJoin l₂) := by
  induction l₁ with | nil => simp | cons a l₁ ih => simp [ih, boolJoin_assoc]

/-- Product-complement representation: `listBoolJoin l = 1 + (l.map (1 + ·)).prod`. -/
lemma listBoolJoin_eq_one_add_prod (l : List R) :
    listBoolJoin l = 1 + (l.map fun a ↦ 1 + a).prod := by
  induction l with
  | nil => simp [BooleanRing.add_self]
  | cons a l ih =>
    rw [listBoolJoin_cons, ih, List.map_cons, List.prod_cons, boolJoin_eq_compl_mul_compl,
      add_comm 1 (List.map _ l).prod, add_one_add_one, add_comm a 1, add_comm _ 1]

/-- `BooleanFunction.listBoolJoin` is invariant under list permutations. -/
lemma listBoolJoin_perm {l₁ l₂ : List R} (h : l₁.Perm l₂) :
    listBoolJoin l₁ = listBoolJoin l₂ := by
  rw [listBoolJoin_eq_one_add_prod, listBoolJoin_eq_one_add_prod, (h.map _).prod_eq]

/-- Reversing a list preserves `BooleanFunction.listBoolJoin`. -/
lemma listBoolJoin_reverse (l : List R) : listBoolJoin l.reverse = listBoolJoin l :=
  listBoolJoin_perm l.reverse_perm

/-- A list Boolean join vanishes if and only if every element of the list vanishes. -/
lemma listBoolJoin_eq_zero_iff (l : List R) : listBoolJoin l = 0 ↔ ∀ a ∈ l, a = 0 := by
  induction l with | nil => simp | cons a l ih => simp [boolJoin_eq_zero_iff, ih]

/-- Left multiplication distributes across `BooleanFunction.listBoolJoin`. -/
lemma listBoolJoin_map_mul_left (a : R) (l : List R) :
    listBoolJoin (l.map (a * ·)) = a * listBoolJoin l := by
  induction l with | nil => simp | cons b l ih => simp [ih, mul_boolJoin]

private lemma mul_list_sum_eq_zero {a : R} {l : List R} (h : ∀ b ∈ l, a * b = 0) :
    a * l.sum = 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.sum_cons, mul_add, h b List.mem_cons_self,
      ih fun c hc ↦ h c (List.mem_cons_of_mem b hc), zero_add]

/-- Pairwise orthogonal sum reduction: if `l.Pairwise fun a b ↦ a * b = 0`, then
`BooleanFunction.listBoolJoin` collapses to `l.sum`. -/
theorem listBoolJoin_eq_sum_of_pairwise_mul_eq_zero {l : List R}
    (h : l.Pairwise fun a b ↦ a * b = 0) : listBoolJoin l = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases List.pairwise_cons.mp h with ⟨ha, hl⟩
    rw [listBoolJoin_cons, ih hl, List.sum_cons]
    exact boolJoin_eq_add_of_mul_eq_zero (mul_list_sum_eq_zero ha)

end ListBoolJoin

end BoolJoinCalculus

/-! ### Unit Minterms, Zhegalkin / ANF Isomorphism, and Post–Quine DNF Completeness -/

section ZhegalkinAndPostQuine

section MintermsAndANF

variable {σ : Type*}

/-- A polynomial `p : MvPolynomial σ (ZMod 2)` is multilinear if every variable has exponent at
most `1` in every monomial in `p.support`. -/
def IsMultilinearPoly (p : MvPolynomial σ (ZMod 2)) : Prop := ∀ m ∈ p.support, ∀ i : σ, m i ≤ 1

lemma isMultilinearPoly_def (p : MvPolynomial σ (ZMod 2)) :
    IsMultilinearPoly p = (∀ m ∈ p.support, ∀ i : σ, m i ≤ 1) := rfl

@[simp, grind =] lemma isMultilinearPoly_iff (p : MvPolynomial σ (ZMod 2)) :
    IsMultilinearPoly p ↔ ∀ m ∈ p.support, ∀ i : σ, m i ≤ 1 := Iff.rfl

private lemma isMultilinearPoly_zero : IsMultilinearPoly (0 : MvPolynomial σ (ZMod 2)) := by
  intro m hm; simp at hm

private lemma isMultilinearPoly_add {p q : MvPolynomial σ (ZMod 2)}
    (hp : IsMultilinearPoly p) (hq : IsMultilinearPoly q) : IsMultilinearPoly (p + q) := by
  classical
  intro m hm i
  exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim
    (fun h ↦ hp m h i) (fun h ↦ hq m h i)

private lemma isMultilinearPoly_sub {p q : MvPolynomial σ (ZMod 2)}
    (hp : IsMultilinearPoly p) (hq : IsMultilinearPoly q) : IsMultilinearPoly (p - q) := by
  classical
  rw [sub_eq_add_neg]
  exact isMultilinearPoly_add hp fun m hm i ↦ hq m (MvPolynomial.support_neg (p := q) ▸ hm) i

/-- Uniqueness of vanishing multilinear polynomials over `ZMod 2`. -/
theorem eq_zero_of_isMultilinearPoly_of_eval_eq_zero {p : MvPolynomial σ (ZMod 2)}
    (hp : IsMultilinearPoly p) (heq : ∀ x : σ → ZMod 2, MvPolynomial.eval x p = 0) :
    p = 0 := by
  classical
  by_contra hp0
  obtain ⟨m, hm, hmin⟩ := p.support.exists_min_image
    (fun m' : σ →₀ ℕ ↦ m'.support.card) (MvPolynomial.support_nonempty.mpr hp0)
  let x : σ → ZMod 2 := fun i ↦ if i ∈ m.support then 1 else 0
  have heval : MvPolynomial.eval x p = p.coeff m := by
    rw [MvPolynomial.eval_eq]
    refine (Finset.sum_eq_single m (fun m' hm' hne' ↦ ?_) (fun h ↦ absurd hm h)).trans ?_
    · have hnsub : ¬ m'.support ⊆ m.support := by
        intro hsub
        by_cases heq_supp : m'.support = m.support
        · apply hne'; ext i
          have hmi := hp m hm i; have hm'i := hp m' hm' i
          have him : i ∈ m.support ↔ i ∈ m'.support := by rw [heq_supp]
          simp only [Finsupp.mem_support_iff, ne_eq] at him; omega
        · exact Nat.not_lt.mpr (hmin m' hm')
            (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq_supp⟩))
      obtain ⟨i, him', him⟩ := Finset.not_subset.mp hnsub
      have hmi_pos : 0 < m' i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp him')
      rw [Finset.prod_eq_zero him' (by simp only [x, him, ↓reduceIte, zero_pow hmi_pos.ne']),
        mul_zero]
    · rw [Finset.prod_eq_one (fun i hi ↦ by simp only [x, hi, ↓reduceIte, one_pow]), mul_one]
  exact (MvPolynomial.mem_support_iff.mp hm) (heval ▸ heq x)

/-- Uniqueness of multilinear polynomials over `ZMod 2`. -/
theorem eq_of_isMultilinearPoly_of_eval_eq {p q : MvPolynomial σ (ZMod 2)}
    (hp : IsMultilinearPoly p) (hq : IsMultilinearPoly q)
    (heq : ∀ x : σ → ZMod 2, MvPolynomial.eval x p = MvPolynomial.eval x q) : p = q :=
  sub_eq_zero.mp (eq_zero_of_isMultilinearPoly_of_eval_eq_zero (isMultilinearPoly_sub hp hq)
    fun x ↦ by rw [map_sub, heq x, sub_self])

private lemma prod_X_eq_monomial (S : Finset σ) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial σ (ZMod 2))) =
      MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma finset_sum_single_apply [DecidableEq σ] (S : Finset σ) (i : σ) :
    (∑ j ∈ S, Finsupp.single j (1 : ℕ)) i = if i ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih]
    by_cases hia : i = a
    · subst hia; simp [ha]
    · simp [hia]

private lemma isMultilinearPoly_prod_X (S : Finset σ) :
    IsMultilinearPoly (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial σ (ZMod 2))) := by
  classical
  rw [prod_X_eq_monomial]; intro m hm i
  have hm_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hm_eq; rw [finset_sum_single_apply]; split_ifs <;> omega

private lemma isMultilinearPoly_C_mul {c : ZMod 2} {p : MvPolynomial σ (ZMod 2)}
    (hp : IsMultilinearPoly p) : IsMultilinearPoly (MvPolynomial.C c * p) := by
  by_cases hc : c = 0
  · subst hc; rw [map_zero, zero_mul]; exact isMultilinearPoly_zero
  · have hc1 : c = 1 := by fin_cases c <;> [exact absurd rfl hc; rfl]
    intro m hm i; rw [hc1, map_one, one_mul] at hm; exact hp m hm i

private lemma isMultilinearPoly_sum {α : Type*} (s : Finset α)
    (f : α → MvPolynomial σ (ZMod 2)) (hf : ∀ a ∈ s, IsMultilinearPoly (f a)) :
    IsMultilinearPoly (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isMultilinearPoly_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isMultilinearPoly_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private noncomputable def multilinearReduce (p : MvPolynomial σ (ZMod 2)) :
    MvPolynomial σ (ZMod 2) :=
  ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) * ∏ i ∈ m.support, MvPolynomial.X i

private lemma isMultilinearPoly_multilinearReduce (p : MvPolynomial σ (ZMod 2)) :
    IsMultilinearPoly (multilinearReduce p) :=
  isMultilinearPoly_sum p.support _ fun _ _ ↦ isMultilinearPoly_C_mul (isMultilinearPoly_prod_X _)

private lemma eval_multilinearReduce (p : MvPolynomial σ (ZMod 2)) (x : σ → ZMod 2) :
    MvPolynomial.eval x (multilinearReduce p) = MvPolynomial.eval x p := by
  rw [multilinearReduce, map_sum, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod]; congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [MvPolynomial.eval_X, pow_eq_self_of_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))]

private lemma mk_multilinearReduce (p : MvPolynomial σ (ZMod 2)) :
    CommRingCat.Booleanization.mk (MvPolynomial σ (ZMod 2)) (multilinearReduce p) =
      CommRingCat.Booleanization.mk (MvPolynomial σ (ZMod 2)) p := by
  rw [multilinearReduce, map_sum]; conv_rhs => rw [MvPolynomial.as_sum p, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, map_prod, MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]; congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [map_pow, pow_eq_self_of_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))]

/-- Evaluation ring homomorphism `MvPolynomial σ (ZMod 2) →+* ((σ → ZMod 2) → ZMod 2)`. -/
noncomputable def mvPolynomialEvalRingHom :
    MvPolynomial σ (ZMod 2) →+* ((σ → ZMod 2) → ZMod 2) where
  toFun p x := MvPolynomial.eval x p
  map_one' := funext fun _ ↦ map_one _
  map_mul' p q := funext fun x ↦ map_mul (MvPolynomial.eval x) p q
  map_zero' := funext fun _ ↦ map_zero _
  map_add' p q := funext fun x ↦ map_add (MvPolynomial.eval x) p q

/-- Definitional equation for `mvPolynomialEvalRingHom`. -/
lemma mvPolynomialEvalRingHom_def :
    (mvPolynomialEvalRingHom : MvPolynomial σ (ZMod 2) →+* ((σ → ZMod 2) → ZMod 2)) =
      { toFun := fun p x ↦ MvPolynomial.eval x p
        map_one' := funext fun _ ↦ map_one _
        map_mul' := fun p q ↦ funext fun x ↦ map_mul (MvPolynomial.eval x) p q
        map_zero' := funext fun _ ↦ map_zero _
        map_add' := fun p q ↦ funext fun x ↦ map_add (MvPolynomial.eval x) p q } :=
  rfl

/-- Applying `mvPolynomialEvalRingHom` evaluates a multivariate polynomial at `x`. -/
@[simp, grind =] lemma mvPolynomialEvalRingHom_apply (p : MvPolynomial σ (ZMod 2))
    (x : σ → ZMod 2) :
    mvPolynomialEvalRingHom p x = MvPolynomial.eval x p := rfl

/-- Zhegalkin / ANF Möbius inversion coefficient of `g : (σ → ZMod 2) → ZMod 2` at `S`. -/
def anfCoeff [DecidableEq σ] (g : (σ → ZMod 2) → ZMod 2) (S : Finset σ) : ZMod 2 :=
  ∑ T ∈ S.powerset, g (fun i ↦ if i ∈ T then 1 else 0)

lemma anfCoeff_def [DecidableEq σ] (g : (σ → ZMod 2) → ZMod 2) (S : Finset σ) :
    anfCoeff g S = ∑ T ∈ S.powerset, g (fun i ↦ if i ∈ T then 1 else 0) := rfl

section FintypeMinterms

variable [Fintype σ]

/-- Unit minterm polynomial $\prod_{i \in \sigma} (X_i \text{ if } a_i \text{ else } X_i + 1)$. -/
noncomputable def mintermPoly (a : σ → Bool) : MvPolynomial σ (ZMod 2) :=
  ∏ i : σ, if a i then MvPolynomial.X i else MvPolynomial.X i + 1

lemma mintermPoly_def (a : σ → Bool) :
    mintermPoly a = ∏ i : σ, if a i then MvPolynomial.X i else MvPolynomial.X i + 1 := rfl

/-- The unit minterm function `(σ → ZMod 2) → ZMod 2` evaluating `mintermPoly a`. -/
noncomputable def mintermFun (a : σ → Bool) (x : σ → ZMod 2) : ZMod 2 :=
  MvPolynomial.eval x (mintermPoly a)

lemma mintermFun_def (a : σ → Bool) (x : σ → ZMod 2) :
    mintermFun a x = MvPolynomial.eval x (mintermPoly a) := rfl

@[simp, grind =] lemma mintermFun_apply (a : σ → Bool) (x : σ → ZMod 2) :
    mintermFun a x = ∏ i : σ, if a i then x i else x i + 1 := by
  rw [mintermFun_def, mintermPoly_def, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by cases a i <;> simp

/-- Kronecker indicator characterization of `BooleanFunction.mintermFun`. -/
lemma mintermFun_apply_eq_ite (a : σ → Bool) (x : σ → ZMod 2) :
    mintermFun a x = if x = boolFunEquivZMod2 σ a then 1 else 0 := by
  classical
  rw [mintermFun_apply]
  have hfac : ∀ i : σ, (if a i then x i else x i + 1) =
      if x i = boolFunEquivZMod2 σ a i then (1 : ZMod 2) else 0 := fun i ↦ by
    rw [boolFunEquivZMod2_apply, boolEquivZMod2_apply]
    cases a i <;> (generalize x i = z; fin_cases z <;> decide)
  simp_rw [hfac]; split_ifs with hx
  · subst hx; exact Finset.prod_eq_one fun i _ ↦ by simp only [↓reduceIte]
  · have hex : ∃ i : σ, x i ≠ boolFunEquivZMod2 σ a i := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ↓reduceIte])

/-- `BooleanFunction.mintermFun a` evaluates to `1` at `boolFunEquivZMod2 σ a`. -/
@[grind =]
lemma mintermFun_apply_self (a : σ → Bool) : mintermFun a (boolFunEquivZMod2 σ a) = 1 := by
  classical rw [mintermFun_apply_eq_ite]; simp only [↓reduceIte]

/-- `BooleanFunction.mintermFun a` vanishes at every `x ≠ boolFunEquivZMod2 σ a`. -/
lemma mintermFun_apply_ne {a : σ → Bool} {x : σ → ZMod 2}
    (hx : x ≠ boolFunEquivZMod2 σ a) : mintermFun a x = 0 := by
  classical rw [mintermFun_apply_eq_ite]; simp only [hx, ↓reduceIte]

/-- Distinct unit minterm functions are orthogonal: `mintermFun a * mintermFun b = 0`. -/
lemma mintermFun_mul_of_ne {a b : σ → Bool} (hab : a ≠ b) : mintermFun a * mintermFun b = 0 := by
  classical
  ext x; simp only [Pi.mul_apply, Pi.zero_apply, mintermFun_apply_eq_ite]
  split_ifs with hxa hxb
  · exact absurd ((boolFunEquivZMod2 σ).injective (hxa.symm.trans hxb)) hab
  · exact mul_zero 1
  · exact zero_mul _
  · exact zero_mul _

/-- Every unit minterm function is idempotent. -/
@[simp] lemma mintermFun_mul_self (a : σ → Bool) : mintermFun a * mintermFun a = mintermFun a :=
  BooleanRing.mul_self (mintermFun a)

/-- The unit minterm functions form a partition of unity: `∑ a : σ → Bool, mintermFun a = 1`. -/
theorem sum_mintermFun [DecidableEq σ] : (∑ a : σ → Bool, mintermFun a) = 1 := by
  ext x; simp only [Finset.sum_apply, Pi.one_apply, mintermFun_apply_eq_ite]
  have heq : (fun a : σ → Bool ↦ if x = boolFunEquivZMod2 σ a then (1 : ZMod 2) else 0) =
      fun a ↦ if a = (boolFunEquivZMod2 σ).symm x then 1 else 0 := by
    ext a; by_cases ha : a = (boolFunEquivZMod2 σ).symm x
    · subst ha; simp only [Equiv.apply_symm_apply, ↓reduceIte]
    · have hx : x ≠ boolFunEquivZMod2 σ a := fun h ↦ ha (by subst h; simp)
      simp only [ha, hx, ↓reduceIte]
  rw [heq]; simp

/-- Canonical minterm expansion of an arbitrary function `g : (σ → ZMod 2) → ZMod 2`. -/
theorem fun_eq_sum_mintermFun [DecidableEq σ] (g : (σ → ZMod 2) → ZMod 2) :
    g = ∑ a : σ → Bool, g (boolFunEquivZMod2 σ a) • mintermFun a := by
  ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mintermFun_apply_eq_ite]
  have heq : (fun a : σ → Bool ↦
      g (boolFunEquivZMod2 σ a) * if x = boolFunEquivZMod2 σ a then 1 else 0) =
      fun a ↦ if a = (boolFunEquivZMod2 σ).symm x then g x else 0 := by
    ext a; by_cases ha : a = (boolFunEquivZMod2 σ).symm x
    · subst ha; simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]
    · have hx : x ≠ boolFunEquivZMod2 σ a := fun h ↦ ha (by subst h; simp)
      simp only [ha, hx, ↓reduceIte, mul_zero]
  rw [heq]; simp

end FintypeMinterms

private lemma zmod2_two_pow_cast (k : ℕ) : ((2 ^ k : ℕ) : ZMod 2) = if k = 0 then 1 else 0 := by
  cases k with | zero => decide | succ k => simp [show (2 : ZMod 2) = 0 by decide]

private lemma card_filter_subset_powerset [DecidableEq σ] (U T : Finset σ) (hTU : T ⊆ U) :
    (U.powerset.filter (T ⊆ ·)).card = 2 ^ (U \ T).card := by
  rw [← Finset.card_powerset (U \ T)]
  refine Finset.card_bij (fun S _ ↦ S \ T) ?_ ?_ ?_
  · intro S hS; exact Finset.mem_powerset.mpr
      (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) le_rfl)
  · intro S₁ hS₁ S₂ hS₂ heq; rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₁).2,
      ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₂).2, heq]
  · intro R hR; rw [Finset.mem_powerset] at hR
    refine ⟨T ∪ R, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset hTU (hR.trans Finset.sdiff_subset)), Finset.subset_union_left⟩, ?_⟩
    exact Finset.union_sdiff_cancel_left
      (Finset.disjoint_left.mpr fun _ hx hr ↦ (Finset.mem_sdiff.mp (hR hr)).2 hx)

section ANFSection

variable [Fintype σ] [DecidableEq σ]

/-- The Zhegalkin / Algebraic Normal Form (ANF) polynomial of `g : (σ → ZMod 2) → ZMod 2`. -/
noncomputable def anfPoly (g : (σ → ZMod 2) → ZMod 2) : MvPolynomial σ (ZMod 2) :=
  ∑ S : Finset σ, MvPolynomial.C (anfCoeff g S) * ∏ i ∈ S, MvPolynomial.X i

lemma anfPoly_def (g : (σ → ZMod 2) → ZMod 2) :
    anfPoly g = ∑ S : Finset σ, MvPolynomial.C (anfCoeff g S) * ∏ i ∈ S, MvPolynomial.X i := rfl

/-- Every Zhegalkin / ANF polynomial `BooleanFunction.anfPoly g` is multilinear. -/
theorem isMultilinearPoly_anfPoly (g : (σ → ZMod 2) → ZMod 2) : IsMultilinearPoly (anfPoly g) :=
  isMultilinearPoly_sum Finset.univ _ fun S _ ↦ isMultilinearPoly_C_mul (isMultilinearPoly_prod_X S)

/-- Exact Möbius inversion theorem: evaluating `BooleanFunction.anfPoly g` at `x` recovers
`g x`. -/
@[simp, grind =] theorem eval_anfPoly (g : (σ → ZMod 2) → ZMod 2) (x : σ → ZMod 2) :
    MvPolynomial.eval x (anfPoly g) = g x := by
  let U : Finset σ := Finset.univ.filter fun i ↦ x i = 1
  have hx_eq : x = fun i ↦ if i ∈ U then 1 else 0 := by
    ext i; by_cases hi : x i = 1
    · simp [U, hi]
    · have hi0 : x i = 0 := by
        generalize x i = z at hi ⊢; fin_cases z <;> [rfl; exact absurd rfl hi]
      simp [U, hi0]
  have hprod : ∀ S : Finset σ, (∏ i ∈ S, x i) = if S ⊆ U then (1 : ZMod 2) else 0 := fun S ↦ by
    split_ifs with hSU
    · exact Finset.prod_eq_one fun i hi ↦ (Finset.mem_filter.mp (hSU hi)).2
    · obtain ⟨i, hiS, hiU⟩ := Finset.not_subset.mp hSU
      have hne1 : x i ≠ 1 := fun h ↦ hiU (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have hxi0 : x i = 0 := by
        generalize x i = z at hne1; fin_cases z <;> [rfl; exact absurd rfl hne1]
      exact Finset.prod_eq_zero hiS hxi0
  rw [anfPoly_def, map_sum]
  simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, hprod, mul_ite, mul_one,
    mul_zero, ← Finset.sum_filter]
  have hfilt : (Finset.univ : Finset (Finset σ)).filter (· ⊆ U) = U.powerset := by ext S; simp
  rw [hfilt]
  let hfun : Finset σ → ZMod 2 := fun T ↦ g (fun i ↦ if i ∈ T then 1 else 0)
  calc ∑ S ∈ U.powerset, anfCoeff g S
      = ∑ S ∈ U.powerset, ∑ T ∈ S.powerset, hfun T := Finset.sum_congr rfl fun _ _ ↦ rfl
    _ = ∑ S ∈ U.powerset, ∑ T ∈ U.powerset, (if T ⊆ S then hfun T else 0) := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          rw [← Finset.sum_filter]; congr 1; ext T
          simp only [Finset.mem_powerset, Finset.mem_filter]
          exact ⟨fun hTS ↦ ⟨hTS.trans (Finset.mem_powerset.mp hS), hTS⟩, fun h ↦ h.2⟩
    _ = ∑ T ∈ U.powerset, ∑ S ∈ U.powerset, (if T ⊆ S then hfun T else 0) := Finset.sum_comm
    _ = ∑ T ∈ U.powerset, ((U.powerset.filter (T ⊆ ·)).card : ZMod 2) * hfun T :=
          Finset.sum_congr rfl fun T _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ T ∈ U.powerset, if T = U then hfun T else 0 := by
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          have hTU : T ⊆ U := Finset.mem_powerset.mp hT
          rw [card_filter_subset_powerset U T hTU, zmod2_two_pow_cast]
          have hcard0 : (U \ T).card = 0 ↔ T = U := by
            rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
            exact ⟨Finset.Subset.antisymm hTU, fun h ↦ h ▸ le_rfl⟩
          split_ifs with h1 h2 h2
          · simp
          · exact absurd (hcard0.mp h1) h2
          · exact absurd (hcard0.mpr h2) h1
          · simp
    _ = hfun U := by simp
    _ = g x := by dsimp only [hfun]; rw [← hx_eq]

/-- Applying `BooleanFunction.anfPoly` to the evaluation of a multilinear polynomial recovers it. -/
theorem anfPoly_eval_eq_self {p : MvPolynomial σ (ZMod 2)} (hp : IsMultilinearPoly p) :
    anfPoly (fun x ↦ MvPolynomial.eval x p) = p :=
  eq_of_isMultilinearPoly_of_eval_eq (isMultilinearPoly_anfPoly _) hp (eval_anfPoly _)

end ANFSection

/-- Canonical ring isomorphism identifying the Booleanization of `MvPolynomial σ (ZMod 2)` with
`(σ → ZMod 2) → ZMod 2` via polynomial evaluation and Zhegalkin / ANF inversion. -/
noncomputable def booleanizationMvPolynomialEquiv [Finite σ] :
    CommRingCat.Booleanization (MvPolynomial σ (ZMod 2)) ≃+* ((σ → ZMod 2) → ZMod 2) :=
  RingEquiv.ofBijective
    (CommRingCat.Booleanization.lift (B := (σ → ZMod 2) → ZMod 2) mvPolynomialEvalRingHom)
    (by
      let _ : Fintype σ := Fintype.ofFinite σ
      classical
      refine ⟨fun a b hab ↦ ?_, fun g ↦ ?_⟩
      · obtain ⟨p, rfl⟩ := CommRingCat.Booleanization.mk_surjective (MvPolynomial σ (ZMod 2)) a
        obtain ⟨q, rfl⟩ := CommRingCat.Booleanization.mk_surjective (MvPolynomial σ (ZMod 2)) b
        simp only [CommRingCat.Booleanization.lift_mk] at hab
        have hml : multilinearReduce p = multilinearReduce q :=
          eq_of_isMultilinearPoly_of_eval_eq (isMultilinearPoly_multilinearReduce p)
            (isMultilinearPoly_multilinearReduce q) fun x ↦ by
              rw [eval_multilinearReduce, eval_multilinearReduce]; exact congr_fun hab x
        rw [← mk_multilinearReduce p, ← mk_multilinearReduce q, hml]
      · refine ⟨CommRingCat.Booleanization.mk (MvPolynomial σ (ZMod 2)) (anfPoly g), ?_⟩
        ext x; simp only [CommRingCat.Booleanization.lift_mk]; exact eval_anfPoly g x)

lemma booleanizationMvPolynomialEquiv_def [Finite σ] :
    (booleanizationMvPolynomialEquiv (σ := σ)).toRingHom =
      CommRingCat.Booleanization.lift (B := (σ → ZMod 2) → ZMod 2) mvPolynomialEvalRingHom :=
  rfl

/-- Evaluating `BooleanFunction.booleanizationMvPolynomialEquiv` on `Booleanization.mk _ p`. -/
@[simp, grind =] lemma booleanizationMvPolynomialEquiv_apply_mk [Finite σ]
    (p : MvPolynomial σ (ZMod 2)) (x : σ → ZMod 2) :
    booleanizationMvPolynomialEquiv (CommRingCat.Booleanization.mk _ p) x =
      MvPolynomial.eval x p := rfl

/-- Evaluating the inverse of `BooleanFunction.booleanizationMvPolynomialEquiv` on `g`. -/
@[simp, grind =] lemma booleanizationMvPolynomialEquiv_symm_apply [Fintype σ] [DecidableEq σ]
    (g : (σ → ZMod 2) → ZMod 2) :
    booleanizationMvPolynomialEquiv.symm g =
      CommRingCat.Booleanization.mk (MvPolynomial σ (ZMod 2)) (anfPoly g) := by
  apply booleanizationMvPolynomialEquiv.injective
  rw [RingEquiv.apply_symm_apply]; ext x
  rw [booleanizationMvPolynomialEquiv_apply_mk, eval_anfPoly]

/-- Positive non-vacuity witness on `Fin 2`: there exists a multilinear polynomial over `ZMod 2`. -/
lemma exists_isMultilinearPoly_fin_two :
    ∃ p : MvPolynomial (Fin 2) (ZMod 2), IsMultilinearPoly p :=
  ⟨MvPolynomial.X 0 * MvPolynomial.X 1, by
    simpa [← Fin.prod_univ_two] using isMultilinearPoly_prod_X (Finset.univ : Finset (Fin 2))⟩

/-- Negative witness on `Fin 2`: `(X 0) ^ 2` is not multilinear. -/
lemma exists_not_isMultilinearPoly_fin_two :
    ∃ p : MvPolynomial (Fin 2) (ZMod 2), ¬ IsMultilinearPoly p := by
  refine ⟨MvPolynomial.X 0 ^ 2, fun h ↦ ?_⟩
  have hmem : Finsupp.single (0 : Fin 2) 2 ∈
      (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)).support := by
    rw [MvPolynomial.X_pow_eq_monomial]; simp [MvPolynomial.support_monomial]
  have hle := h _ hmem 0; simp at hle

end MintermsAndANF

/-! ### Post–Quine Functional Completeness on `DNFFormula k` -/

namespace DNFFormula

variable {k : ℕ}

/-- The full minterm conjunctive term on `Fin k` isolating the Boolean tuple `a : Fin k → Bool`. -/
def fullMinterm (a : Fin k → Bool) : Finset (Literal k) := Finset.univ.image fun i ↦ ⟨i, a i⟩

lemma fullMinterm_def (a : Fin k → Bool) :
    fullMinterm a = Finset.univ.image fun i ↦ ⟨i, a i⟩ := rfl

/-- Membership characterization for `BooleanFunction.DNFFormula.fullMinterm`. -/
@[simp, grind =] lemma mem_fullMinterm_iff {a : Fin k → Bool} {l : Literal k} :
    l ∈ fullMinterm a ↔ l.polarity = a l.var := by
  rw [fullMinterm_def, Finset.mem_image]
  exact ⟨fun ⟨i, _, hi⟩ ↦ hi ▸ rfl, fun h ↦ ⟨l.var, Finset.mem_univ _, Literal.ext rfl h.symm⟩⟩

/-- Every full minterm on `Fin k` has cardinality `k`. -/
@[simp, grind =] lemma card_fullMinterm (a : Fin k → Bool) : (fullMinterm a).card = k := by
  rw [fullMinterm_def, Finset.card_image_of_injective _ fun i j h ↦ congrArg Literal.var h,
    Finset.card_univ, Fintype.card_fin]

/-- Every full minterm has distinct variables across its literals. -/
lemma hasDistinctVars_fullMinterm (a : Fin k → Bool) : Term.HasDistinctVars (fullMinterm a) := by
  intro l₁ hl₁ l₂ hl₂ hvar; rw [mem_fullMinterm_iff] at hl₁ hl₂
  exact Literal.ext hvar (hl₁.trans ((congrArg a hvar).trans hl₂.symm))

/-- Evaluating `fullMinterm a` at `z` yields `decide (z = a)`. -/
@[simp, grind =] lemma eval_fullMinterm (a z : Fin k → Bool) :
    Term.eval (fullMinterm a) z = decide (z = a) := by
  rw [Bool.eq_iff_iff, Term.eval_eq_true_iff, decide_eq_true_eq]
  refine ⟨fun h ↦ funext fun i ↦
      (Literal.eval_eq_true_iff _ _).mp (h ⟨i, a i⟩ (mem_fullMinterm_iff.mpr rfl)),
    fun h l hl ↦ by
      subst h; exact (Literal.eval_eq_true_iff _ _).mpr (mem_fullMinterm_iff.mp hl).symm⟩

/-- Post–Quine canonical DNF synthesis from a truth table `f : (Fin k → Bool) → Bool`. -/
noncomputable def ofTruthTable (f : (Fin k → Bool) → Bool) : DNFFormula k where
  terms := (Finset.univ.filter fun a : Fin k → Bool ↦ f a = true).toList.map fullMinterm

lemma ofTruthTable_def (f : (Fin k → Bool) → Bool) : ofTruthTable f =
    ⟨(Finset.univ.filter fun a : Fin k → Bool ↦ f a = true).toList.map fullMinterm⟩ := rfl

/-- Membership characterization for `(ofTruthTable f).terms`. -/
lemma mem_terms_ofTruthTable {f : (Fin k → Bool) → Bool} {T : Finset (Literal k)} :
    T ∈ (ofTruthTable f).terms ↔ ∃ a : Fin k → Bool, f a = true ∧ fullMinterm a = T := by
  simp [ofTruthTable_def, Finset.mem_toList]

/-- Post–Quine functional completeness: `DNFFormula.ofTruthTable f` computes `f`. -/
theorem computes_ofTruthTable (f : (Fin k → Bool) → Bool) : (ofTruthTable f).Computes f := by
  intro z; rw [Bool.eq_iff_iff, eval_eq_true_iff]
  refine ⟨fun ⟨T, hT, hz⟩ ↦ ?_, fun hf ↦ ⟨fullMinterm z, mem_terms_ofTruthTable.mpr ⟨z, hf, rfl⟩,
    by simp⟩⟩
  rcases mem_terms_ofTruthTable.mp hT with ⟨a, ha, rfl⟩
  rw [eval_fullMinterm, decide_eq_true_eq] at hz; rwa [hz]

/-- Every term of `DNFFormula.ofTruthTable f` has exact width `k`. -/
theorem hasExactWidth_ofTruthTable (f : (Fin k → Bool) → Bool) :
    (ofTruthTable f).HasExactWidth k := fun _ hT ↦
  let ⟨a, _, ha⟩ := mem_terms_ofTruthTable.mp hT; ha ▸ card_fullMinterm a

/-- Every term of `DNFFormula.ofTruthTable f` has distinct variables. -/
theorem hasDistinctTermVars_ofTruthTable (f : (Fin k → Bool) → Bool) :
    (ofTruthTable f).HasDistinctTermVars := fun _ hT ↦
  let ⟨a, _, ha⟩ := mem_terms_ofTruthTable.mp hT; ha ▸ hasDistinctVars_fullMinterm a

end DNFFormula

end ZhegalkinAndPostQuine

/-! ### Dual Algebraic Encoding of Clauses and CNF Formulas -/

section DualCNFEncoding

variable {k : ℕ}

/-- Dual polynomial encoding of a Boolean literal `l : Literal k` over `ZMod 2`. -/
noncomputable def literalDualPoly (l : Literal k) : MvPolynomial (Fin k) (ZMod 2) :=
  if l.polarity then MvPolynomial.X l.var else MvPolynomial.X l.var + 1

lemma literalDualPoly_def (l : Literal k) : literalDualPoly l =
    if l.polarity then MvPolynomial.X l.var else MvPolynomial.X l.var + 1 := rfl

/-- Dual polynomial encoding of a disjunctive clause `C : Finset (Literal k)`. -/
noncomputable def clauseDualPoly (C : Finset (Literal k)) : MvPolynomial (Fin k) (ZMod 2) :=
  ∏ l ∈ C, literalDualPoly l

lemma clauseDualPoly_def (C : Finset (Literal k)) :
    clauseDualPoly C = ∏ l ∈ C, literalDualPoly l := rfl

/-- Dual polynomial encoding of a CNF formula `clauses : List (Finset (Literal k))`. -/
noncomputable def cnfDualPoly (clauses : List (Finset (Literal k))) :
    MvPolynomial (Fin k) (ZMod 2) :=
  1 + (clauses.map fun C ↦ clauseDualPoly C + 1).prod

lemma cnfDualPoly_def (clauses : List (Finset (Literal k))) :
    cnfDualPoly clauses = 1 + (clauses.map fun C ↦ clauseDualPoly C + 1).prod := rfl

/-- Function evaluation of `BooleanFunction.literalDualPoly l` on `Fin k → ZMod 2`. -/
noncomputable def literalDualFun (l : Literal k) (x : Fin k → ZMod 2) : ZMod 2 :=
  MvPolynomial.eval x (literalDualPoly l)

lemma literalDualFun_def (l : Literal k) (x : Fin k → ZMod 2) :
    literalDualFun l x = MvPolynomial.eval x (literalDualPoly l) := rfl

@[simp, grind =] lemma literalDualFun_apply (l : Literal k) (x : Fin k → ZMod 2) :
    literalDualFun l x = if l.polarity then x l.var else x l.var + 1 := by
  rw [literalDualFun_def, literalDualPoly_def]; cases l.polarity <;> simp

/-- Function evaluation of `BooleanFunction.clauseDualPoly C` on `Fin k → ZMod 2`. -/
noncomputable def clauseDualFun (C : Finset (Literal k)) (x : Fin k → ZMod 2) : ZMod 2 :=
  MvPolynomial.eval x (clauseDualPoly C)

lemma clauseDualFun_def (C : Finset (Literal k)) (x : Fin k → ZMod 2) :
    clauseDualFun C x = MvPolynomial.eval x (clauseDualPoly C) := rfl

@[simp, grind =] lemma clauseDualFun_apply (C : Finset (Literal k)) (x : Fin k → ZMod 2) :
    clauseDualFun C x = ∏ l ∈ C, literalDualFun l x := by
  rw [clauseDualFun_def, clauseDualPoly_def, map_prod]; rfl

/-- Function evaluation of `BooleanFunction.cnfDualPoly clauses` on `Fin k → ZMod 2`. -/
noncomputable def cnfDualFun (clauses : List (Finset (Literal k))) (x : Fin k → ZMod 2) :
    ZMod 2 := MvPolynomial.eval x (cnfDualPoly clauses)

lemma cnfDualFun_def (clauses : List (Finset (Literal k))) (x : Fin k → ZMod 2) :
    cnfDualFun clauses x = MvPolynomial.eval x (cnfDualPoly clauses) := rfl

/-- A list of clauses is pairwise complementary if every distinct-position pair shares a literal
appearing with opposite polarities. -/
def IsPairwiseComplementary (clauses : List (Finset (Literal k))) : Prop :=
  clauses.Pairwise fun C₁ C₂ ↦ ∃ l ∈ C₁, l.negate ∈ C₂

lemma isPairwiseComplementary_def (clauses : List (Finset (Literal k))) :
    IsPairwiseComplementary clauses = clauses.Pairwise fun C₁ C₂ ↦ ∃ l ∈ C₁, l.negate ∈ C₂ := rfl

@[simp, grind =] lemma isPairwiseComplementary_iff (clauses : List (Finset (Literal k))) :
    IsPairwiseComplementary clauses ↔ clauses.Pairwise fun C₁ C₂ ↦ ∃ l ∈ C₁, l.negate ∈ C₂ :=
  Iff.rfl

/-- A CNF formula `clauses` is satisfiable if some Boolean assignment satisfies every clause. -/
def IsCNFSatisfiable (clauses : List (Finset (Literal k))) : Prop :=
  ∃ v : Fin k → Bool, ∀ C ∈ clauses, evalClause C v = true

lemma isCNFSatisfiable_def (clauses : List (Finset (Literal k))) :
    IsCNFSatisfiable clauses = ∃ v : Fin k → Bool, ∀ C ∈ clauses, evalClause C v = true := rfl

@[simp, grind =] lemma isCNFSatisfiable_iff (clauses : List (Finset (Literal k))) :
    IsCNFSatisfiable clauses ↔ ∃ v : Fin k → Bool, ∀ C ∈ clauses, evalClause C v = true :=
  Iff.rfl

/-- Evaluating `literalDualPoly l` at the dual encoding of `v` equals
`boolEquivZMod2Dual (l.eval v)`. -/
lemma eval_literalDualPoly_eq (l : Literal k) (v : Fin k → Bool) :
    MvPolynomial.eval (boolFunEquivZMod2Dual (Fin k) v) (literalDualPoly l) =
      boolEquivZMod2Dual (l.eval v) := by
  rw [← literalDualFun_def, literalDualFun_apply, boolFunEquivZMod2Dual_apply]
  rcases l with ⟨i, b⟩
  cases b <;> cases h : v i <;>
    simp [Literal.eval_mk_false, Literal.eval_mk_true, h, BooleanRing.add_self]

/-- `literalDualPoly l` vanishes at the dual encoding of `v` iff `l.eval v = true`. -/
@[simp, grind =] theorem eval_literalDualPoly_eq_zero_iff (l : Literal k) (v : Fin k → Bool) :
    MvPolynomial.eval (boolFunEquivZMod2Dual (Fin k) v) (literalDualPoly l) = 0 ↔
      l.eval v = true := by
  rw [eval_literalDualPoly_eq]; cases l.eval v <;> decide

/-- Evaluating `clauseDualPoly C` at the dual encoding of `v` equals
`boolEquivZMod2Dual (evalClause C v)`. -/
lemma eval_clauseDualPoly_eq (C : Finset (Literal k)) (v : Fin k → Bool) :
    MvPolynomial.eval (boolFunEquivZMod2Dual (Fin k) v) (clauseDualPoly C) =
      boolEquivZMod2Dual (evalClause C v) := by
  rw [clauseDualPoly_def, map_prod]; simp_rw [eval_literalDualPoly_eq]
  by_cases hC : evalClause C v = true
  · rcases evalClause_eq_true_iff.mp hC with ⟨l, hl, hltrue⟩
    simp only [hC, boolEquivZMod2Dual_apply, ↓reduceIte]
    exact Finset.prod_eq_zero hl (by rw [hltrue]; decide)
  · have hCf : evalClause C v = false := Bool.eq_false_iff.mpr hC
    simp only [hCf, boolEquivZMod2Dual_apply, Bool.false_eq_true, ↓reduceIte]
    exact Finset.prod_eq_one fun l hl ↦ by rw [evalClause_eq_false_iff.mp hCf l hl]; decide

/-- `clauseDualPoly C` vanishes at the dual encoding of `v` iff `evalClause C v = true`. -/
@[simp, grind =] theorem eval_clauseDualPoly_eq_zero_iff (C : Finset (Literal k))
    (v : Fin k → Bool) :
    MvPolynomial.eval (boolFunEquivZMod2Dual (Fin k) v) (clauseDualPoly C) = 0 ↔
      evalClause C v = true := by
  rw [eval_clauseDualPoly_eq]; cases evalClause C v <;> decide

/-- `cnfDualPoly clauses` vanishes at the dual encoding of `v` iff every clause evaluates to
`true` at `v`. -/
@[simp, grind =] theorem eval_cnfDualPoly_eq_zero_iff (clauses : List (Finset (Literal k)))
    (v : Fin k → Bool) :
    MvPolynomial.eval (boolFunEquivZMod2Dual (Fin k) v) (cnfDualPoly clauses) = 0 ↔
      ∀ C ∈ clauses, evalClause C v = true := by
  induction clauses with
  | nil => simp [cnfDualPoly_def, BooleanRing.add_self]
  | cons C cs ih =>
    rw [cnfDualPoly_def, List.map_cons, List.prod_cons, map_add, map_one, map_mul, map_add,
      map_one, eval_clauseDualPoly_eq, List.forall_mem_cons]
    have h1 : MvPolynomial.eval (boolFunEquivZMod2Dual (Fin k) v)
        (cs.map fun D ↦ clauseDualPoly D + 1).prod =
        MvPolynomial.eval (boolFunEquivZMod2Dual (Fin k) v) (cnfDualPoly cs) + 1 := by
      rw [cnfDualPoly_def, map_add, map_one, add_comm 1 _, add_one_add_one]
    rw [h1]
    cases evalClause C v
    · simp [boolEquivZMod2Dual_apply, BooleanRing.add_self]
    · simp only [boolEquivZMod2Dual_apply, ↓reduceIte, zero_add, one_mul, true_and]
      rw [add_comm 1 _, add_one_add_one]; exact ih

/-- `BooleanFunction.cnfDualFun clauses` equals `listBoolJoin (clauses.map clauseDualFun)`. -/
theorem cnfDualFun_eq_listBoolJoin (clauses : List (Finset (Literal k))) :
    cnfDualFun clauses = listBoolJoin (clauses.map clauseDualFun) := by
  induction clauses with
  | nil => ext x; simp [cnfDualFun_def, cnfDualPoly_def, BooleanRing.add_self]
  | cons C cs ih =>
    rw [List.map_cons, listBoolJoin_cons, ← ih, boolJoin_eq_compl_mul_compl]
    ext x
    simp only [cnfDualFun_def, cnfDualPoly_def, List.map_cons, List.prod_cons, map_add, map_one,
      map_mul, Pi.add_apply, Pi.mul_apply, Pi.one_apply, clauseDualFun_def]
    rw [add_comm 1 (MvPolynomial.eval x _), add_one_add_one, add_comm 1 _]

/-- A CNF formula is satisfiable iff `BooleanFunction.cnfDualFun clauses` has a root in
`Fin k → ZMod 2`. -/
theorem isCNFSatisfiable_iff_exists_cnfDualFun_eq_zero (clauses : List (Finset (Literal k))) :
    IsCNFSatisfiable clauses ↔ ∃ x : Fin k → ZMod 2, cnfDualFun clauses x = 0 := by
  rw [isCNFSatisfiable_iff]; constructor
  · rintro ⟨v, hv⟩
    exact ⟨boolFunEquivZMod2Dual (Fin k) v, by
      rw [cnfDualFun_def, eval_cnfDualPoly_eq_zero_iff]; exact hv⟩
  · rintro ⟨x, hx⟩
    refine ⟨(boolFunEquivZMod2Dual (Fin k)).symm x, ?_⟩
    rw [← eval_cnfDualPoly_eq_zero_iff]
    simpa [cnfDualFun_def] using hx

/-- Complementary literals are orthogonal: `literalDualFun l * literalDualFun l.negate = 0`. -/
lemma literalDualFun_mul_negate (l : Literal k) :
    literalDualFun l * literalDualFun l.negate = 0 := by
  ext x; simp only [Pi.mul_apply, Pi.zero_apply, literalDualFun_apply, Literal.var_negate,
    Literal.polarity_negate]
  rcases l with ⟨i, _ | _⟩ <;> simp [mul_comm, mul_add_one_self]

/-- If `C₁` and `C₂` share a complementary literal pair, then
`clauseDualFun C₁ * clauseDualFun C₂ = 0`. -/
lemma clauseDualFun_mul_eq_zero_of_exists_negate {C₁ C₂ : Finset (Literal k)}
    (h : ∃ l ∈ C₁, l.negate ∈ C₂) : clauseDualFun C₁ * clauseDualFun C₂ = 0 := by
  rcases h with ⟨l, hl₁, hl₂⟩
  ext x; simp only [Pi.mul_apply, Pi.zero_apply, clauseDualFun_apply]
  rw [← Finset.mul_prod_erase C₁ _ hl₁, ← Finset.mul_prod_erase C₂ _ hl₂]
  have h0 : literalDualFun l x * literalDualFun l.negate x = 0 :=
    congr_fun (literalDualFun_mul_negate l) x
  calc (literalDualFun l x * ∏ j ∈ C₁.erase l, literalDualFun j x) *
        (literalDualFun l.negate x * ∏ j ∈ C₂.erase l.negate, literalDualFun j x)
      = (literalDualFun l x * literalDualFun l.negate x) *
          ((∏ j ∈ C₁.erase l, literalDualFun j x) *
            ∏ j ∈ C₂.erase l.negate, literalDualFun j x) := by ring
    _ = 0 := by rw [h0, zero_mul]

/-- For a pairwise complementary CNF formula, `cnfDualFun` collapses to
`(clauses.map clauseDualFun).sum`. -/
theorem cnfDualFun_eq_sum_of_isPairwiseComplementary {clauses : List (Finset (Literal k))}
    (h : IsPairwiseComplementary clauses) :
    cnfDualFun clauses = (clauses.map clauseDualFun).sum := by
  rw [cnfDualFun_eq_listBoolJoin]
  exact listBoolJoin_eq_sum_of_pairwise_mul_eq_zero
    (h.map clauseDualFun fun _ _ hpair ↦ clauseDualFun_mul_eq_zero_of_exists_negate hpair)

/-- If `l` belongs to every clause in `clauses`, then `literalDualFun l` factors out of
`cnfDualFun clauses`. -/
theorem cnfDualFun_eq_mul_of_mem_all {clauses : List (Finset (Literal k))} {l : Literal k}
    (hl : ∀ C ∈ clauses, l ∈ C) :
    cnfDualFun clauses =
      literalDualFun l * listBoolJoin (clauses.map fun C ↦ clauseDualFun (C.erase l)) := by
  rw [cnfDualFun_eq_listBoolJoin, ← listBoolJoin_map_mul_left, List.map_map]
  congr 1; refine List.map_congr_left fun C hC ↦ ?_; ext x
  simp only [Function.comp_def, Pi.mul_apply, clauseDualFun_apply]
  exact (Finset.mul_prod_erase C (fun m ↦ literalDualFun m x) (hl C hC)).symm

/-- Every assignment `v` satisfying a literal `l` common to all clauses is a root of
`cnfDualFun clauses`. -/
theorem eval_cnfDualFun_eq_zero_of_mem_all {clauses : List (Finset (Literal k))} {l : Literal k}
    (hl : ∀ C ∈ clauses, l ∈ C) {v : Fin k → Bool} (hv : l.eval v = true) :
    cnfDualFun clauses (boolFunEquivZMod2Dual (Fin k) v) = 0 := by
  rw [cnfDualFun_eq_mul_of_mem_all hl, Pi.mul_apply, literalDualFun_def,
    (eval_literalDualPoly_eq_zero_iff l v).mpr hv, zero_mul]

/-- Positive non-vacuity witness on `Fin 2`: there exists a satisfiable CNF formula. -/
lemma exists_isCNFSatisfiable_fin_two :
    ∃ clauses : List (Finset (Literal 2)), IsCNFSatisfiable clauses :=
  ⟨[{⟨0, true⟩}], ⟨fun _ ↦ true, fun C hC ↦ by rcases List.mem_singleton.mp hC with rfl; simp⟩⟩

/-- Negative witness on `Fin 2`: there exists an unsatisfiable CNF formula. -/
lemma exists_not_isCNFSatisfiable_fin_two :
    ∃ clauses : List (Finset (Literal 2)), ¬ IsCNFSatisfiable clauses := by
  refine ⟨[{⟨0, true⟩}, {⟨0, false⟩}], fun ⟨v, hv⟩ ↦ ?_⟩
  have h1 := hv {⟨0, true⟩} (by simp); have h2 := hv {⟨0, false⟩} (by simp)
  simp only [evalClause_eq_true_iff, Finset.mem_singleton, exists_eq_left,
    Literal.eval_mk_true, Literal.eval_mk_false, Bool.not_eq_true'] at h1 h2
  rw [h1] at h2; exact Bool.noConfusion h2

/-- Positive non-vacuity witness on `Fin 2`: there exists a pairwise complementary CNF. -/
lemma exists_isPairwiseComplementary_fin_two :
    ∃ clauses : List (Finset (Literal 2)), IsPairwiseComplementary clauses :=
  ⟨[{⟨0, true⟩}, {⟨0, false⟩}], by
    rw [isPairwiseComplementary_iff, List.pairwise_cons]
    refine ⟨fun C hC ↦ ?_, List.pairwise_singleton _ _⟩
    rcases List.mem_singleton.mp hC with rfl
    exact ⟨⟨0, true⟩, Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩⟩

/-- Negative witness on `Fin 2`: there exists a non-pairwise-complementary CNF. -/
lemma exists_not_isPairwiseComplementary_fin_two :
    ∃ clauses : List (Finset (Literal 2)), ¬ IsPairwiseComplementary clauses := by
  refine ⟨[{⟨0, true⟩}, {⟨1, true⟩}], fun h ↦ ?_⟩
  rw [isPairwiseComplementary_iff, List.pairwise_cons] at h
  rcases h.1 {⟨1, true⟩} (by simp) with ⟨l, hl₁, hl₂⟩
  rw [Finset.mem_singleton] at hl₁ hl₂; subst hl₁
  have hv := congrArg Literal.var hl₂; simp at hv

end DualCNFEncoding

end BooleanFunction
