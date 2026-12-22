module

public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Grossman--Katz Non-Newtonian Real Arithmetic, Order, Norm, and Series

This module develops under standard Lean axioms Grossman--Katz non-Newtonian real arithmetic
`PaperLib.NonNewtonianReal α` for an arbitrary injective generator `α : ℝ ↪ ℝ` with realm
`Set.range α ⊆ ℝ`, transported along the canonical bijection
`PaperLib.NonNewtonianReal.toReal : PaperLib.NonNewtonianReal α → ℝ` (`α⁻¹`) and
`PaperLib.NonNewtonianReal.ofReal α : ℝ → PaperLib.NonNewtonianReal α` (`x ↦ α(x)`).

## Main definitions

* `PaperLib.NonNewtonianReal`, `PaperLib.NonNewtonianReal.realm`,
  `PaperLib.NonNewtonianReal.ofReal`, `PaperLib.NonNewtonianReal.toReal`,
  `PaperLib.NonNewtonianReal.equivReal`: the subtype of reals in `Set.range α`, canonical
  forward/inverse maps (`α` and `α⁻¹`), and bundled equivalence
  `PaperLib.NonNewtonianReal α ≃ ℝ`.
* `PaperLib.NonNewtonianReal.instField`, `PaperLib.NonNewtonianReal.equivRealRingEquiv`:
  transported `+`, `-`, `*`, `⁻¹`, `/`, casts, powers, and scalar multiplications forming a
  `Field (PaperLib.NonNewtonianReal α)` with ring isomorphism
  `PaperLib.NonNewtonianReal α ≃+* ℝ`.
* `PaperLib.NonNewtonianReal.instLinearOrder`,
  `PaperLib.NonNewtonianReal.instIsStrictOrderedRing`,
  `PaperLib.NonNewtonianReal.instDenselyOrdered`, `PaperLib.NonNewtonianReal.instArchimedean`,
  `PaperLib.NonNewtonianReal.toRealOrderRingIso`,
  `PaperLib.NonNewtonianReal.ofRealOrderRingIso`: transported ordered-field structure and order-ring
  isomorphisms with `ℝ`.
* `PaperLib.NonNewtonianReal.instNormedField`,
  `PaperLib.NonNewtonianReal.instDenselyNormedField`,
  `PaperLib.NonNewtonianReal.instCompleteSpace`, `PaperLib.NonNewtonianReal.instOrderTopology`:
  induced normed-field, completeness, and order-topology structures on
  `PaperLib.NonNewtonianReal α`.
* `PaperLib.NonNewtonianReal.iota`, `PaperLib.NonNewtonianReal.nnSqrt`: canonical transition
  order-ring isomorphism `PaperLib.NonNewtonianReal α ≃+*o PaperLib.NonNewtonianReal β`
  (`u ↦ β(α⁻¹(u))`) and non-Newtonian square root `y ↦ β(√(β⁻¹(y)))`.
* `PaperLib.NonNewtonianReal.idGenerator`, `PaperLib.NonNewtonianReal.expGenerator`,
  `PaperLib.NonNewtonianReal.idOrderRingIso`: concrete identity (`id`) and geometric (`exp`)
  generator witnesses.

## Main results

* `PaperLib.NonNewtonianReal.toReal_ofReal`, `PaperLib.NonNewtonianReal.ofReal_toReal`,
  `PaperLib.NonNewtonianReal.ofReal_injective`, `PaperLib.NonNewtonianReal.toReal_injective`:
  bijection, inverse, and injectivity laws for `ofReal` and `toReal`.
* `PaperLib.NonNewtonianReal.isometry_toReal`, `PaperLib.NonNewtonianReal.isometry_ofReal`,
  `PaperLib.NonNewtonianReal.norm_eq_abs`, `PaperLib.NonNewtonianReal.toReal_abs`,
  `PaperLib.NonNewtonianReal.nnAbs_eq_ite`, `PaperLib.NonNewtonianReal.dist_eq_toReal_abs`:
  isometry, norm, and non-Newtonian absolute-value identities.
* `PaperLib.NonNewtonianReal.iota_isometry`, `PaperLib.NonNewtonianReal.iota_continuous`,
  `PaperLib.NonNewtonianReal.nnSqrt_sq`, `PaperLib.NonNewtonianReal.sq_nnSqrt`,
  `PaperLib.NonNewtonianReal.nnSqrt_mul`, `PaperLib.NonNewtonianReal.continuous_nnSqrt`:
  isometry and continuity of `iota`, plus algebraic, order, and continuity laws for `nnSqrt`.
* `PaperLib.NonNewtonianReal.tendsto_iff_abs_sub_lt`,
  `PaperLib.NonNewtonianReal.cauchySeq_iff_abs_sub_lt`,
  `PaperLib.NonNewtonianReal.tendsto_iff_toReal`,
  `PaperLib.NonNewtonianReal.cauchySeq_iff_toReal`,
  `PaperLib.NonNewtonianReal.hasSum_iff_toReal`,
  `PaperLib.NonNewtonianReal.summable_iff_toReal`, `PaperLib.NonNewtonianReal.tsum_toReal`,
  `PaperLib.NonNewtonianReal.hasSum_geometric_of_lt_one`,
  `PaperLib.NonNewtonianReal.summable_geometric_of_lt_one`,
  `PaperLib.NonNewtonianReal.tsum_geometric_of_lt_one`,
  `PaperLib.NonNewtonianReal.summable_one_div_two_pow`,
  `PaperLib.NonNewtonianReal.tsum_one_div_two_pow`: sequence convergence, Cauchyness,
  summability, and geometric series identities.
* `PaperLib.NonNewtonianReal.val_idGenerator`, `PaperLib.NonNewtonianReal.val_expGenerator`,
  `PaperLib.NonNewtonianReal.toReal_expGenerator`,
  `PaperLib.NonNewtonianReal.expGenerator_zero_val`,
  `PaperLib.NonNewtonianReal.expGenerator_add_val`: classical value formulas for the identity and
  exponential generators.

## References

* M. Grossman and R. Katz, *Non-Newtonian Calculus*, Lee Press, Pigeon Cove, MA, 1972.
* D. Stanley, *A Multiplicative Calculus*, PRIMUS (1999), `doi:10.1080/10511979908965937`.
* A. E. Bashirov, E. M. Kurpınar, and A. Özyapıcı, *Multiplicative calculus and its applications*,
  J. Math. Anal. Appl. 337 (2008), no. 1, 36–48, `doi:10.1016/j.jmaa.2007.03.081`.
* A. F. Çakmak and F. Başar, *Some new results on sequence spaces with respect to non-Newtonian
  calculus*, J. Inequal. Appl. (2012), Art. ID 228, `doi:10.1186/1029-242x-2012-228`.
* C. Duyar and M. Erdoğan, *On non-Newtonian real number series*, IOSR Journal of Mathematics
  **12** (2016), no. 6, 34–48.
* Nilay Değirmen, *Non-Newtonian Approach to C-Algebras*, arXiv:2107.07010 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-- A non-Newtonian real number in the `α`-arithmetic associated to an injective generator
`α : ℝ ↪ ℝ`, represented as a real number `val` in the realm `Set.range α`. -/
@[ext]
structure NonNewtonianReal (α : ℝ ↪ ℝ) where
  /-- The underlying real value in `Set.range α`. -/
  val : ℝ
  /-- Proof that `val` belongs to the realm `Set.range α`. -/
  mem : val ∈ Set.range α

namespace NonNewtonianReal

open Filter
open scoped Topology NNReal

/-! ### 1. Realm, Embedding, and Inverse -/

section Core

/-- The realm `Set.range α ⊆ ℝ` of the non-Newtonian arithmetic generated by `α`. -/
def realm (α : ℝ ↪ ℝ) : Set ℝ :=
  Set.range α

/-- Definitional expansion of `NonNewtonianReal.realm`. -/
theorem realm_def (α : ℝ ↪ ℝ) : realm α = Set.range α := by
  rfl

/-- Characterization of membership in `NonNewtonianReal.realm`. -/
theorem mem_realm_iff {α : ℝ ↪ ℝ} {x : ℝ} : x ∈ realm α ↔ ∃ t : ℝ, α t = x :=
  Iff.rfl

/-- Every element of `NonNewtonianReal α` has value in `realm α`. -/
theorem val_mem_realm {α : ℝ ↪ ℝ} (y : NonNewtonianReal α) : y.val ∈ realm α :=
  y.mem

@[simp]
theorem apply_mem_realm (α : ℝ ↪ ℝ) (x : ℝ) : α x ∈ realm α :=
  ⟨x, rfl⟩

/-- Embed a classical real number `x` into `NonNewtonianReal α` as `α x` (`\dot{x}`). -/
@[expose]
def ofReal (α : ℝ ↪ ℝ) (x : ℝ) : NonNewtonianReal α :=
  ⟨α x, x, rfl⟩

/-- Definitional expansion of `NonNewtonianReal.ofReal`. -/
theorem ofReal_def (α : ℝ ↪ ℝ) (x : ℝ) : ofReal α x = ⟨α x, x, rfl⟩ :=
  rfl

/-- Project a non-Newtonian real number `y : NonNewtonianReal α` to `ℝ` via `α⁻¹(y)`. -/
noncomputable def toReal {α : ℝ ↪ ℝ} (y : NonNewtonianReal α) : ℝ :=
  Classical.choose y.mem

/-- Definitional expansion of `NonNewtonianReal.toReal`. -/
theorem toReal_def {α : ℝ ↪ ℝ} (y : NonNewtonianReal α) :
    y.toReal = Classical.choose y.mem := by
  rfl

@[simp]
theorem val_ofReal (α : ℝ ↪ ℝ) (x : ℝ) : (ofReal α x).val = α x :=
  rfl

@[simp]
theorem toReal_ofReal (α : ℝ ↪ ℝ) (x : ℝ) : (ofReal α x).toReal = x :=
  α.injective (Classical.choose_spec (ofReal α x).mem)

@[simp]
theorem ofReal_toReal {α : ℝ ↪ ℝ} (y : NonNewtonianReal α) : ofReal α y.toReal = y := by
  ext
  exact Classical.choose_spec y.mem

@[simp]
theorem val_toReal {α : ℝ ↪ ℝ} (y : NonNewtonianReal α) : y.val = α y.toReal :=
  (Classical.choose_spec y.mem).symm

/-- `ofReal α` is injective. -/
theorem ofReal_injective (α : ℝ ↪ ℝ) : Function.Injective (ofReal α) := fun _ _ h ↦
  α.injective (congrArg val h)

@[simp]
theorem ofReal_inj {α : ℝ ↪ ℝ} {x y : ℝ} : ofReal α x = ofReal α y ↔ x = y :=
  (ofReal_injective α).eq_iff

/-- `toReal` is injective on `NonNewtonianReal α`. -/
theorem toReal_injective (α : ℝ ↪ ℝ) : Function.Injective (toReal (α := α)) := fun x y h ↦ by
  rw [← ofReal_toReal x, ← ofReal_toReal y, h]

@[simp]
theorem toReal_inj {α : ℝ ↪ ℝ} {x y : NonNewtonianReal α} : x.toReal = y.toReal ↔ x = y :=
  (toReal_injective α).eq_iff

/-- The canonical bijection between `NonNewtonianReal α` and `ℝ`. -/
@[expose]
noncomputable def equivReal (α : ℝ ↪ ℝ) : NonNewtonianReal α ≃ ℝ where
  toFun := toReal
  invFun := ofReal α
  left_inv := ofReal_toReal
  right_inv := toReal_ofReal α

@[simp]
theorem equivReal_apply (α : ℝ ↪ ℝ) (y : NonNewtonianReal α) : equivReal α y = y.toReal :=
  rfl

@[simp]
theorem equivReal_symm_apply (α : ℝ ↪ ℝ) (x : ℝ) : (equivReal α).symm x = ofReal α x :=
  rfl

end Core

/-! ### 2. Transported Arithmetic Operations and Field Structure -/

section Arithmetic

/-- The additive identity `\dot{0} = α 0` in `NonNewtonianReal α`. -/
instance instZero (α : ℝ ↪ ℝ) : Zero (NonNewtonianReal α) where
  zero := ofReal α 0

/-- The multiplicative identity `\dot{1} = α 1` in `NonNewtonianReal α`. -/
instance instOne (α : ℝ ↪ ℝ) : One (NonNewtonianReal α) where
  one := ofReal α 1

/-- Grossman--Katz non-Newtonian addition `y \dot{+} z = α(α⁻¹ y + α⁻¹ z)`. -/
noncomputable instance instAdd (α : ℝ ↪ ℝ) : Add (NonNewtonianReal α) where
  add x y := ofReal α (x.toReal + y.toReal)

/-- Grossman--Katz non-Newtonian negation `\dot{-} y = α(- α⁻¹ y)`. -/
noncomputable instance instNeg (α : ℝ ↪ ℝ) : Neg (NonNewtonianReal α) where
  neg x := ofReal α (-x.toReal)

/-- Grossman--Katz non-Newtonian subtraction `y \dot{-} z = α(α⁻¹ y - α⁻¹ z)`. -/
noncomputable instance instSub (α : ℝ ↪ ℝ) : Sub (NonNewtonianReal α) where
  sub x y := ofReal α (x.toReal - y.toReal)

/-- Grossman--Katz non-Newtonian multiplication `y \dot{×} z = α(α⁻¹ y * α⁻¹ z)`. -/
noncomputable instance instMul (α : ℝ ↪ ℝ) : Mul (NonNewtonianReal α) where
  mul x y := ofReal α (x.toReal * y.toReal)

/-- Grossman--Katz non-Newtonian multiplicative inverse `y⁻¹_α = α((α⁻¹ y)⁻¹)`. -/
noncomputable instance instInv (α : ℝ ↪ ℝ) : Inv (NonNewtonianReal α) where
  inv x := ofReal α x.toReal⁻¹

/-- Grossman--Katz non-Newtonian division `y \dot{/} z = α(α⁻¹ y / α⁻¹ z)`. -/
noncomputable instance instDiv (α : ℝ ↪ ℝ) : Div (NonNewtonianReal α) where
  div x y := ofReal α (x.toReal / y.toReal)

/-- Natural-number cast `n ↦ α(n)` in `NonNewtonianReal α`. -/
instance instNatCast (α : ℝ ↪ ℝ) : NatCast (NonNewtonianReal α) where
  natCast n := ofReal α n

/-- Integer cast `n ↦ α(n)` in `NonNewtonianReal α`. -/
instance instIntCast (α : ℝ ↪ ℝ) : IntCast (NonNewtonianReal α) where
  intCast n := ofReal α n

/-- Nonnegative rational cast `q ↦ α(q)` in `NonNewtonianReal α`. -/
instance instNNRatCast (α : ℝ ↪ ℝ) : NNRatCast (NonNewtonianReal α) where
  nnratCast q := ofReal α q

/-- Rational cast `q ↦ α(q)` in `NonNewtonianReal α`. -/
instance instRatCast (α : ℝ ↪ ℝ) : RatCast (NonNewtonianReal α) where
  ratCast q := ofReal α q

/-- Natural-number power in `NonNewtonianReal α`. -/
noncomputable instance instPowNat (α : ℝ ↪ ℝ) : Pow (NonNewtonianReal α) ℕ where
  pow x n := ofReal α (x.toReal ^ n)

/-- Integer power in `NonNewtonianReal α`. -/
noncomputable instance instPowInt (α : ℝ ↪ ℝ) : Pow (NonNewtonianReal α) ℤ where
  pow x n := ofReal α (x.toReal ^ n)

/-- Natural scalar multiplication in `NonNewtonianReal α`. -/
noncomputable instance instSMulNat (α : ℝ ↪ ℝ) : SMul ℕ (NonNewtonianReal α) where
  smul n x := ofReal α (n • x.toReal)

/-- Integer scalar multiplication in `NonNewtonianReal α`. -/
noncomputable instance instSMulInt (α : ℝ ↪ ℝ) : SMul ℤ (NonNewtonianReal α) where
  smul n x := ofReal α (n • x.toReal)

/-- Nonnegative rational scalar multiplication in `NonNewtonianReal α`. -/
noncomputable instance instSMulNNRat (α : ℝ ↪ ℝ) : SMul ℚ≥0 (NonNewtonianReal α) where
  smul q x := ofReal α (q • x.toReal)

/-- Rational scalar multiplication in `NonNewtonianReal α`. -/
noncomputable instance instSMulRat (α : ℝ ↪ ℝ) : SMul ℚ (NonNewtonianReal α) where
  smul q x := ofReal α (q • x.toReal)

@[simp]
theorem toReal_zero (α : ℝ ↪ ℝ) : (0 : NonNewtonianReal α).toReal = 0 :=
  toReal_ofReal α 0

@[simp]
theorem toReal_one (α : ℝ ↪ ℝ) : (1 : NonNewtonianReal α).toReal = 1 :=
  toReal_ofReal α 1

@[simp]
theorem toReal_add {α : ℝ ↪ ℝ} (x y : NonNewtonianReal α) : (x + y).toReal = x.toReal + y.toReal :=
  toReal_ofReal α _

@[simp]
theorem toReal_neg {α : ℝ ↪ ℝ} (x : NonNewtonianReal α) : (-x).toReal = -x.toReal :=
  toReal_ofReal α _

@[simp]
theorem toReal_sub {α : ℝ ↪ ℝ} (x y : NonNewtonianReal α) : (x - y).toReal = x.toReal - y.toReal :=
  toReal_ofReal α _

@[simp]
theorem toReal_mul {α : ℝ ↪ ℝ} (x y : NonNewtonianReal α) : (x * y).toReal = x.toReal * y.toReal :=
  toReal_ofReal α _

@[simp]
theorem toReal_inv {α : ℝ ↪ ℝ} (x : NonNewtonianReal α) : x⁻¹.toReal = x.toReal⁻¹ :=
  toReal_ofReal α _

@[simp]
theorem toReal_div {α : ℝ ↪ ℝ} (x y : NonNewtonianReal α) : (x / y).toReal = x.toReal / y.toReal :=
  toReal_ofReal α _

@[simp]
theorem toReal_natCast (α : ℝ ↪ ℝ) (n : ℕ) : (n : NonNewtonianReal α).toReal = n :=
  toReal_ofReal α n

@[simp]
theorem toReal_intCast (α : ℝ ↪ ℝ) (n : ℤ) : (n : NonNewtonianReal α).toReal = n :=
  toReal_ofReal α n

@[simp]
theorem toReal_nnratCast (α : ℝ ↪ ℝ) (q : ℚ≥0) : (q : NonNewtonianReal α).toReal = q :=
  toReal_ofReal α q

@[simp]
theorem toReal_ratCast (α : ℝ ↪ ℝ) (q : ℚ) : (q : NonNewtonianReal α).toReal = q :=
  toReal_ofReal α q

@[simp]
theorem toReal_pow {α : ℝ ↪ ℝ} (x : NonNewtonianReal α) (n : ℕ) :
    (x ^ n).toReal = x.toReal ^ n :=
  toReal_ofReal α _

@[simp]
theorem toReal_zpow {α : ℝ ↪ ℝ} (x : NonNewtonianReal α) (n : ℤ) :
    (x ^ n).toReal = x.toReal ^ n :=
  toReal_ofReal α _

/-- Natural scalar multiplication commutes with `toReal`. -/
theorem toReal_nsmul {α : ℝ ↪ ℝ} (n : ℕ) (x : NonNewtonianReal α) :
    (n • x).toReal = n • x.toReal :=
  toReal_ofReal α _

/-- Integer scalar multiplication commutes with `toReal`. -/
theorem toReal_zsmul {α : ℝ ↪ ℝ} (n : ℤ) (x : NonNewtonianReal α) :
    (n • x).toReal = n • x.toReal :=
  toReal_ofReal α _

@[simp]
theorem toReal_nnqsmul {α : ℝ ↪ ℝ} (q : ℚ≥0) (x : NonNewtonianReal α) :
    (q • x).toReal = q • x.toReal :=
  toReal_ofReal α _

@[simp]
theorem toReal_qsmul {α : ℝ ↪ ℝ} (q : ℚ) (x : NonNewtonianReal α) :
    (q • x).toReal = q • x.toReal :=
  toReal_ofReal α _

/-- The transported field structure on `NonNewtonianReal α` using the explicit Grossman--Katz
operations. -/
noncomputable instance instField (α : ℝ ↪ ℝ) : Field (NonNewtonianReal α) :=
  (equivReal α).injective.field toReal
    (toReal_zero α) (toReal_one α) toReal_add toReal_mul toReal_neg toReal_sub toReal_inv toReal_div
    toReal_nsmul toReal_zsmul toReal_nnqsmul toReal_qsmul toReal_pow toReal_zpow
    (toReal_natCast α) (toReal_intCast α) (toReal_nnratCast α) (toReal_ratCast α)

@[simp]
theorem toReal_ofNat (α : ℝ ↪ ℝ) (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : NonNewtonianReal α).toReal = OfNat.ofNat n :=
  toReal_natCast α n

/-- The canonical ring isomorphism `NonNewtonianReal α ≃+* ℝ` given by `toReal` and `ofReal α`. -/
@[expose]
noncomputable def equivRealRingEquiv (α : ℝ ↪ ℝ) : NonNewtonianReal α ≃+* ℝ where
  toEquiv := equivReal α
  map_mul' := toReal_mul
  map_add' := toReal_add

@[simp]
theorem equivRealRingEquiv_apply (α : ℝ ↪ ℝ) (y : NonNewtonianReal α) :
    equivRealRingEquiv α y = y.toReal :=
  rfl

@[simp]
theorem equivRealRingEquiv_symm_apply (α : ℝ ↪ ℝ) (x : ℝ) :
    (equivRealRingEquiv α).symm x = ofReal α x :=
  rfl

end Arithmetic

/-! ### 3. Order Structure and Ordered Field Properties -/

section Order

/-- Non-Newtonian total order `x \dot{≤} y ↔ α⁻¹ x ≤ α⁻¹ y`. -/
instance instLE (α : ℝ ↪ ℝ) : LE (NonNewtonianReal α) where
  le x y := x.toReal ≤ y.toReal

/-- Non-Newtonian strict order `x \dot{<} y ↔ α⁻¹ x < α⁻¹ y`. -/
instance instLT (α : ℝ ↪ ℝ) : LT (NonNewtonianReal α) where
  lt x y := x.toReal < y.toReal

/-- Minimum in `NonNewtonianReal α`. -/
noncomputable instance instMin (α : ℝ ↪ ℝ) : Min (NonNewtonianReal α) where
  min x y := ofReal α (min x.toReal y.toReal)

/-- Maximum in `NonNewtonianReal α`. -/
noncomputable instance instMax (α : ℝ ↪ ℝ) : Max (NonNewtonianReal α) where
  max x y := ofReal α (max x.toReal y.toReal)

/-- Order comparison on `NonNewtonianReal α`. -/
noncomputable instance instOrd (α : ℝ ↪ ℝ) : Ord (NonNewtonianReal α) where
  compare x y := compare x.toReal y.toReal

/-- Definitional characterization of `≤` on `NonNewtonianReal α`. -/
theorem le_def {α : ℝ ↪ ℝ} {x y : NonNewtonianReal α} : x ≤ y ↔ x.toReal ≤ y.toReal :=
  Iff.rfl

/-- Definitional characterization of `<` on `NonNewtonianReal α`. -/
theorem lt_def {α : ℝ ↪ ℝ} {x y : NonNewtonianReal α} : x < y ↔ x.toReal < y.toReal :=
  Iff.rfl

@[simp]
theorem toReal_min {α : ℝ ↪ ℝ} (x y : NonNewtonianReal α) :
    (min x y).toReal = min x.toReal y.toReal :=
  toReal_ofReal α _

@[simp]
theorem toReal_max {α : ℝ ↪ ℝ} (x y : NonNewtonianReal α) :
    (max x y).toReal = max x.toReal y.toReal :=
  toReal_ofReal α _

@[simp]
theorem ofReal_le_ofReal {α : ℝ ↪ ℝ} {x y : ℝ} : ofReal α x ≤ ofReal α y ↔ x ≤ y := by
  simp [le_def]

@[simp]
theorem ofReal_lt_ofReal {α : ℝ ↪ ℝ} {x y : ℝ} : ofReal α x < ofReal α y ↔ x < y := by
  simp [lt_def]

/-- The transported linear order on `NonNewtonianReal α`. -/
noncomputable instance instLinearOrder (α : ℝ ↪ ℝ) : LinearOrder (NonNewtonianReal α) where
  toPartialOrder := (toReal_injective α).partialOrder toReal Iff.rfl Iff.rfl
  le_total x y := le_total x.toReal y.toReal
  toDecidableLE x y := inferInstanceAs (Decidable (x.toReal ≤ y.toReal))
  toDecidableEq x y := decidable_of_iff (x.toReal = y.toReal) (toReal_injective α).eq_iff
  toDecidableLT x y := inferInstanceAs (Decidable (x.toReal < y.toReal))
  min_def x y := by
    simp only [← toReal_inj, toReal_min, min_def, le_def]
    split_ifs <;> rfl
  max_def x y := by
    simp only [← toReal_inj, toReal_max, max_def, le_def]
    split_ifs <;> rfl
  compare_eq_compareOfLessAndEq x y := by
    change compare x.toReal y.toReal = _
    rw [LinearOrder.compare_eq_compareOfLessAndEq]
    rcases lt_trichotomy x.toReal y.toReal with h | h | h
    · simp [compareOfLessAndEq, h, lt_def]
    · simp [compareOfLessAndEq, toReal_inj.1 h]
    · simp [compareOfLessAndEq, h.not_gt, h.ne', lt_def, ← toReal_inj]

/-- `NonNewtonianReal α` is a strictly ordered ring. -/
instance instIsStrictOrderedRing (α : ℝ ↪ ℝ) : IsStrictOrderedRing (NonNewtonianReal α) :=
  Function.Injective.isStrictOrderedRing toReal (toReal_zero α) (toReal_one α)
    toReal_add toReal_mul Iff.rfl Iff.rfl

/-- `NonNewtonianReal α` is densely ordered. -/
instance instDenselyOrdered (α : ℝ ↪ ℝ) : DenselyOrdered (NonNewtonianReal α) where
  dense x y h := by
    obtain ⟨r, hxr, hry⟩ := exists_between (show x.toReal < y.toReal from h)
    exact ⟨ofReal α r, by simpa [lt_def] using hxr, by simpa [lt_def] using hry⟩

/-- `NonNewtonianReal α` is Archimedean. -/
instance instArchimedean (α : ℝ ↪ ℝ) : Archimedean (NonNewtonianReal α) where
  arch x y hy := by
    obtain ⟨n, hn⟩ := Archimedean.arch x.toReal (show (0 : ℝ) < y.toReal by simpa [lt_def] using hy)
    exact ⟨n, by simpa [le_def] using hn⟩

/-- The canonical order-ring isomorphism `NonNewtonianReal α ≃+*o ℝ`. -/
noncomputable def toRealOrderRingIso (α : ℝ ↪ ℝ) : NonNewtonianReal α ≃+*o ℝ where
  toRingEquiv := equivRealRingEquiv α
  map_le_map_iff' := Iff.rfl

/-- The canonical order-ring isomorphism `ℝ ≃+*o NonNewtonianReal α`. -/
noncomputable def ofRealOrderRingIso (α : ℝ ↪ ℝ) : ℝ ≃+*o NonNewtonianReal α :=
  (toRealOrderRingIso α).symm

@[simp]
theorem toRealOrderRingIso_apply (α : ℝ ↪ ℝ) (y : NonNewtonianReal α) :
    toRealOrderRingIso α y = y.toReal := by
  rfl

@[simp]
theorem toRealOrderRingIso_symm_apply (α : ℝ ↪ ℝ) (x : ℝ) :
    (toRealOrderRingIso α).symm x = ofReal α x := by
  rfl

@[simp]
theorem ofRealOrderRingIso_apply (α : ℝ ↪ ℝ) (x : ℝ) :
    ofRealOrderRingIso α x = ofReal α x := by
  rfl

@[simp]
theorem ofRealOrderRingIso_symm_apply (α : ℝ ↪ ℝ) (y : NonNewtonianReal α) :
    (ofRealOrderRingIso α).symm y = y.toReal := by
  rfl

end Order

/-! ### 4. Normed Field, Completeness, Order Topology, and Absolute Value -/

section Normed

/-- The canonical `NormedField` structure on `NonNewtonianReal α`, induced from `ℝ` via
`equivRealRingEquiv α`. -/
noncomputable instance instNormedField (α : ℝ ↪ ℝ) : NormedField (NonNewtonianReal α) :=
  NormedField.induced (NonNewtonianReal α) ℝ
    (equivRealRingEquiv α).toRingHom (equivReal α).injective

/-- `NonNewtonianReal α` is a densely normed field (and hence a `NontriviallyNormedField`). -/
noncomputable instance instDenselyNormedField (α : ℝ ↪ ℝ) :
    DenselyNormedField (NonNewtonianReal α) where
  lt_norm_lt r₁ r₂ h₀ hr := by
    obtain ⟨a, ha₁, ha₂⟩ := DenselyNormedField.lt_norm_lt (α := ℝ) r₁ r₂ h₀ hr
    refine ⟨ofReal α a, ?_⟩
    have hn : ‖ofReal α a‖ = ‖a‖ := congrArg norm (toReal_ofReal α a)
    rw [hn]
    exact ⟨ha₁, ha₂⟩

/-- `toReal : NonNewtonianReal α → ℝ` is an isometry. -/
theorem isometry_toReal (α : ℝ ↪ ℝ) : Isometry (toReal (α := α)) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- `ofReal α : ℝ → NonNewtonianReal α` is an isometry. -/
theorem isometry_ofReal (α : ℝ ↪ ℝ) : Isometry (ofReal α) :=
  Isometry.of_dist_eq fun x y ↦ by
    change dist (ofReal α x).toReal (ofReal α y).toReal = dist x y
    simp

/-- `NonNewtonianReal α` is a complete metric space. -/
instance instCompleteSpace (α : ℝ ↪ ℝ) : CompleteSpace (NonNewtonianReal α) :=
  ((isometry_toReal α).isUniformInducing.completeSpace_congr
    (equivReal α).surjective).2 inferInstance

/-- The metric topology on `NonNewtonianReal α` coincides with the order topology. -/
instance instOrderTopology (α : ℝ ↪ ℝ) : OrderTopology (NonNewtonianReal α) := by
  have h_ind : (inferInstance : TopologicalSpace (NonNewtonianReal α)) =
      TopologicalSpace.induced (toReal (α := α)) inferInstance :=
    (isometry_toReal α).isUniformInducing.isInducing.eq_induced
  have h_ord : @OrderTopology (NonNewtonianReal α)
      (TopologicalSpace.induced (toReal (α := α)) inferInstance) _ :=
    induced_orderTopology toReal Iff.rfl fun {x y} hxy ↦
      ⟨ofReal α ((x + y) / 2), by simp; constructor <;> linarith⟩
  exact ⟨h_ind.trans h_ord.topology_eq_generate_intervals⟩

/-- The norm of `x : NonNewtonianReal α` equals the classical absolute value `|x.toReal|`. -/
theorem norm_eq_abs {α : ℝ ↪ ℝ} (x : NonNewtonianReal α) : ‖x‖ = |x.toReal| :=
  Real.norm_eq_abs x.toReal

/-- The `toReal` projection commutes with non-Newtonian absolute value. -/
@[simp]
theorem toReal_abs {α : ℝ ↪ ℝ} (x : NonNewtonianReal α) : |x|.toReal = |x.toReal| :=
  map_abs (toRealOrderRingIso α) x

/-- The non-Newtonian absolute value `|x|` equals `ofReal α |x.toReal|`. -/
theorem abs_eq_ofReal {α : ℝ ↪ ℝ} (x : NonNewtonianReal α) : |x| = ofReal α |x.toReal| := by
  ext
  simp

/-- The three-way piecewise characterization of non-Newtonian absolute value. -/
theorem nnAbs_eq_ite {α : ℝ ↪ ℝ} (x : NonNewtonianReal α) :
    |x| = if 0 < x then x else if 0 = x then 0 else 0 - x := by
  rcases lt_trichotomy 0 x with h | h | h
  · simp [h, abs_of_pos]
  · simp [← h]
  · have hx0 : ¬ 0 < x := not_lt.2 h.le
    have h0x : 0 ≠ x := h.ne'
    simp [hx0, h0x, abs_of_neg h]

/-- The distance between `x, y : NonNewtonianReal α` equals `|x.toReal - y.toReal|`. -/
theorem dist_eq_toReal_abs {α : ℝ ↪ ℝ} (x y : NonNewtonianReal α) :
    dist x y = |x.toReal - y.toReal| :=
  Real.dist_eq x.toReal y.toReal

end Normed

/-! ### 5. Transition Isomorphism `iota` -/

section Iota

/-- The canonical Grossman--Katz transition order-ring isomorphism
`NonNewtonianReal α ≃+*o NonNewtonianReal β`, mapping `u ↦ β(α⁻¹(u))`. -/
noncomputable def iota (α β : ℝ ↪ ℝ) : NonNewtonianReal α ≃+*o NonNewtonianReal β where
  toFun u := ofReal β u.toReal
  invFun v := ofReal α v.toReal
  left_inv u := by simp
  right_inv v := by simp
  map_mul' u v := by ext; simp
  map_add' u v := by ext; simp
  map_le_map_iff' := by simp [le_def]

/-- Definitional evaluation of `iota α β`. -/
theorem iota_apply (α β : ℝ ↪ ℝ) (u : NonNewtonianReal α) :
    iota α β u = ofReal β u.toReal := by
  rfl

@[simp]
theorem iota_symm (α β : ℝ ↪ ℝ) : (iota α β).symm = iota β α := by
  rfl

@[simp]
theorem iota_ofReal (α β : ℝ ↪ ℝ) (x : ℝ) : iota α β (ofReal α x) = ofReal β x := by
  simp [iota_apply]

@[simp]
theorem toReal_iota (α β : ℝ ↪ ℝ) (u : NonNewtonianReal α) : (iota α β u).toReal = u.toReal := by
  simp [iota_apply]

@[simp]
theorem iota_refl (α : ℝ ↪ ℝ) : iota α α = OrderRingIso.refl (NonNewtonianReal α) := by
  ext u
  simp [iota_apply]

@[simp]
theorem iota_trans (α β γ : ℝ ↪ ℝ) :
    (iota α β).trans (iota β γ) = iota α γ := by
  ext u
  simp

/-- `iota α β` sends integer casts in `NonNewtonianReal α` to integer casts in
`NonNewtonianReal β`. -/
theorem iota_intCast (α β : ℝ ↪ ℝ) (n : ℤ) :
    iota α β (n : NonNewtonianReal α) = (n : NonNewtonianReal β) :=
  map_intCast (iota α β) n

/-- `iota α β` preserves norms. -/
@[simp]
theorem iota_norm (α β : ℝ ↪ ℝ) (u : NonNewtonianReal α) : ‖iota α β u‖ = ‖u‖ := by
  simp [norm_eq_abs]

/-- `iota α β` preserves distances. -/
@[simp]
theorem iota_dist (α β : ℝ ↪ ℝ) (u v : NonNewtonianReal α) :
    dist (iota α β u) (iota α β v) = dist u v := by
  simp [dist_eq_toReal_abs]

/-- `iota α β` is an isometry. -/
theorem iota_isometry (α β : ℝ ↪ ℝ) : Isometry (iota α β) :=
  Isometry.of_dist_eq (iota_dist α β)

/-- `iota α β` is continuous. -/
@[continuity, fun_prop]
theorem iota_continuous (α β : ℝ ↪ ℝ) : Continuous (iota α β) :=
  (iota_isometry α β).continuous

end Iota

/-! ### 6. Non-Newtonian Square Root `nnSqrt` -/

section Sqrt

/-- The non-Newtonian square root `y ↦ β(√(β⁻¹(y)))` on `NonNewtonianReal β`, returning
`\dot{0}` for non-positive arguments. -/
noncomputable def nnSqrt {β : ℝ ↪ ℝ} (y : NonNewtonianReal β) : NonNewtonianReal β :=
  ofReal β (Real.sqrt y.toReal)

/-- Definitional expansion of `NonNewtonianReal.nnSqrt`. -/
theorem nnSqrt_def {β : ℝ ↪ ℝ} (y : NonNewtonianReal β) :
    nnSqrt y = ofReal β (Real.sqrt y.toReal) := by
  rfl

@[simp]
theorem toReal_nnSqrt {β : ℝ ↪ ℝ} (y : NonNewtonianReal β) :
    (nnSqrt y).toReal = Real.sqrt y.toReal :=
  toReal_ofReal β _

@[simp]
theorem nnSqrt_ofReal (β : ℝ ↪ ℝ) (x : ℝ) :
    nnSqrt (ofReal β x) = ofReal β (Real.sqrt x) := by
  ext
  simp

@[simp]
theorem nnSqrt_zero (β : ℝ ↪ ℝ) : nnSqrt (0 : NonNewtonianReal β) = 0 := by
  ext
  simp

@[simp]
theorem nnSqrt_one (β : ℝ ↪ ℝ) : nnSqrt (1 : NonNewtonianReal β) = 1 := by
  ext
  simp

@[simp]
theorem nnSqrt_nonneg {β : ℝ ↪ ℝ} (y : NonNewtonianReal β) : 0 ≤ nnSqrt y := by
  simp [le_def]

@[simp]
theorem nnSqrt_sq {β : ℝ ↪ ℝ} {y : NonNewtonianReal β} (hy : 0 ≤ y) : nnSqrt (y ^ 2) = y := by
  ext
  simp [Real.sqrt_sq (by simpa [le_def] using hy)]

@[simp]
theorem sq_nnSqrt {β : ℝ ↪ ℝ} {y : NonNewtonianReal β} (hy : 0 ≤ y) : nnSqrt y ^ 2 = y := by
  ext
  simp [Real.sq_sqrt (by simpa [le_def] using hy)]

@[simp]
theorem nnSqrt_mul {β : ℝ ↪ ℝ} {x : NonNewtonianReal β} (hx : 0 ≤ x) (y : NonNewtonianReal β) :
    nnSqrt (x * y) = nnSqrt x * nnSqrt y := by
  ext
  simp [Real.sqrt_mul (by simpa [le_def] using hx)]

/-- Monotonicity of `nnSqrt`. -/
@[bound, gcongr]
theorem nnSqrt_le_nnSqrt {β : ℝ ↪ ℝ} {x y : NonNewtonianReal β} (h : x ≤ y) :
    nnSqrt x ≤ nnSqrt y := by
  rw [le_def, toReal_nnSqrt, toReal_nnSqrt]
  exact Real.sqrt_le_sqrt (by simpa [le_def] using h)

@[simp]
theorem nnSqrt_eq_zero {β : ℝ ↪ ℝ} {y : NonNewtonianReal β} (hy : 0 ≤ y) :
    nnSqrt y = 0 ↔ y = 0 := by
  simp [← toReal_inj, Real.sqrt_eq_zero (by simpa [le_def] using hy)]

@[simp]
theorem mul_self_nnSqrt {β : ℝ ↪ ℝ} {y : NonNewtonianReal β} (hy : 0 ≤ y) :
    nnSqrt y * nnSqrt y = y := by
  rw [← sq, sq_nnSqrt hy]

/-- Square root of `y * y` is `y` for nonnegative `y`. -/
theorem nnSqrt_mul_self {β : ℝ ↪ ℝ} {y : NonNewtonianReal β} (hy : 0 ≤ y) :
    nnSqrt (y * y) = y := by
  rw [← sq, nnSqrt_sq hy]

@[simp]
theorem nnSqrt_pos {β : ℝ ↪ ℝ} {y : NonNewtonianReal β} : 0 < nnSqrt y ↔ 0 < y := by
  simp [lt_def]

@[simp]
theorem nnSqrt_inj {β : ℝ ↪ ℝ} {x y : NonNewtonianReal β} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    nnSqrt x = nnSqrt y ↔ x = y := by
  simp [← toReal_inj, Real.sqrt_inj (by simpa [le_def] using hx) (by simpa [le_def] using hy)]

/-- Continuity of `nnSqrt` on `NonNewtonianReal β`. -/
@[continuity, fun_prop]
theorem continuous_nnSqrt (β : ℝ ↪ ℝ) : Continuous (nnSqrt (β := β)) :=
  (isometry_ofReal β).continuous.comp (Real.continuous_sqrt.comp (isometry_toReal β).continuous)

end Sqrt

/-! ### 7. Non-Newtonian Sequences and Series (Duyar--Erdoğan) -/

section SequencesAndSeries

/-- Convergence in `NonNewtonianReal α` is equivalent to classical convergence of `toReal`. -/
theorem tendsto_iff_toReal {α : ℝ ↪ ℝ} {ι : Type*} {l : Filter ι}
    {a : ι → NonNewtonianReal α} {L : NonNewtonianReal α} :
    Tendsto a l (𝓝 L) ↔ Tendsto (fun i ↦ (a i).toReal) l (𝓝 L.toReal) :=
  (isometry_toReal α).isEmbedding.tendsto_nhds_iff

/-- Cauchyness in `NonNewtonianReal α` is equivalent to classical Cauchyness of `toReal`. -/
theorem cauchySeq_iff_toReal {α : ℝ ↪ ℝ} {ι : Type*} [Preorder ι]
    {a : ι → NonNewtonianReal α} :
    CauchySeq a ↔ CauchySeq (fun i ↦ (a i).toReal) := by
  change Cauchy (Filter.map a atTop) ↔ Cauchy (Filter.map (toReal ∘ a) atTop)
  rw [← Filter.map_map]
  exact (isometry_toReal α).isUniformInducing.cauchy_map_iff.symm

/-- Epsilon-`N` characterization of convergence in `NonNewtonianReal α` using non-Newtonian
absolute value. -/
theorem tendsto_iff_abs_sub_lt {α : ℝ ↪ ℝ} {ι : Type*} [Nonempty ι] [SemilatticeSup ι]
    {a : ι → NonNewtonianReal α} {L : NonNewtonianReal α} :
    Tendsto a atTop (𝓝 L) ↔ ∀ ε > (0 : NonNewtonianReal α), ∃ N, ∀ n ≥ N, |a n - L| < ε := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε.toReal (by simpa [lt_def] using hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    simpa [lt_def, dist_eq_toReal_abs] using hN n hn
  · intro h δ hδ
    obtain ⟨N, hN⟩ := h (ofReal α δ) (by simpa [lt_def] using hδ)
    refine ⟨N, fun n hn ↦ ?_⟩
    simpa [lt_def, dist_eq_toReal_abs] using hN n hn

/-- Epsilon-`N` characterization of Cauchy sequences in `NonNewtonianReal α` using non-Newtonian
absolute value. -/
theorem cauchySeq_iff_abs_sub_lt {α : ℝ ↪ ℝ} {ι : Type*} [Nonempty ι] [SemilatticeSup ι]
    {a : ι → NonNewtonianReal α} :
    CauchySeq a ↔
      ∀ ε > (0 : NonNewtonianReal α), ∃ N, ∀ m ≥ N, ∀ n ≥ N, |a m - a n| < ε := by
  rw [Metric.cauchySeq_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε.toReal (by simpa [lt_def] using hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    simpa [lt_def, dist_eq_toReal_abs] using hN m hm n hn
  · intro h δ hδ
    obtain ⟨N, hN⟩ := h (ofReal α δ) (by simpa [lt_def] using hδ)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    simpa [lt_def, dist_eq_toReal_abs] using hN m hm n hn

/-- Non-Newtonian `HasSum` is equivalent to classical `HasSum` of `toReal`. -/
theorem hasSum_iff_toReal {α : ℝ ↪ ℝ} {ι : Type*} {f : ι → NonNewtonianReal α}
    {L : NonNewtonianReal α} :
    HasSum f L ↔ HasSum (fun i ↦ (f i).toReal) L.toReal :=
  ((isometry_toReal α).isUniformInducing.isInducing.hasSum_iff
    (g := (equivRealRingEquiv α).toAddMonoidHom) f L).symm

/-- Non-Newtonian summability is equivalent to classical summability of `toReal`. -/
theorem summable_iff_toReal {α : ℝ ↪ ℝ} {ι : Type*} {f : ι → NonNewtonianReal α} :
    Summable f ↔ Summable (fun i ↦ (f i).toReal) :=
  (Summable.map_iff_of_equiv (equivRealRingEquiv α).toAddEquiv
    (isometry_toReal α).continuous (isometry_ofReal α).continuous).symm

/-- The `toReal` projection commutes with infinite sums `tsum`. -/
@[simp]
theorem tsum_toReal {α : ℝ ↪ ℝ} {ι : Type*} (f : ι → NonNewtonianReal α) :
    (∑' i, f i).toReal = ∑' i, (f i).toReal :=
  Function.LeftInverse.map_tsum f (g := (equivRealRingEquiv α).toAddMonoidHom)
    (isometry_toReal α).continuous (isometry_ofReal α).continuous ofReal_toReal

/-- Sum of a convergent non-Newtonian geometric series. -/
theorem hasSum_geometric_of_lt_one {α : ℝ ↪ ℝ} {r : NonNewtonianReal α} (hr₀ : 0 ≤ r)
    (hr₁ : r < 1) : HasSum (fun n : ℕ ↦ r ^ n) (1 - r)⁻¹ :=
  hasSum_iff_toReal.2 <| by
    simpa using _root_.hasSum_geometric_of_lt_one (by simpa [le_def] using hr₀)
      (by simpa [lt_def] using hr₁)

/-- Summability of a non-Newtonian geometric series with ratio `0 ≤ r < 1`. -/
theorem summable_geometric_of_lt_one {α : ℝ ↪ ℝ} {r : NonNewtonianReal α} (hr₀ : 0 ≤ r)
    (hr₁ : r < 1) : Summable fun n : ℕ ↦ r ^ n :=
  ⟨_, hasSum_geometric_of_lt_one hr₀ hr₁⟩

/-- Value of a convergent non-Newtonian geometric series. -/
theorem tsum_geometric_of_lt_one {α : ℝ ↪ ℝ} {r : NonNewtonianReal α} (hr₀ : 0 ≤ r)
    (hr₁ : r < 1) : (∑' n : ℕ, r ^ n) = (1 - r)⁻¹ :=
  (hasSum_geometric_of_lt_one hr₀ hr₁).tsum_eq

/-- Summability of `∑' k : ℕ, ((2 : NonNewtonianReal β) ^ k)⁻¹`. -/
theorem summable_one_div_two_pow (β : ℝ ↪ ℝ) :
    Summable fun k : ℕ ↦ ((2 : NonNewtonianReal β) ^ k)⁻¹ := by
  have h : (fun k : ℕ ↦ ((2 : NonNewtonianReal β) ^ k)⁻¹) =
      fun k : ℕ ↦ ((2 : NonNewtonianReal β)⁻¹) ^ k :=
    funext fun k ↦ (inv_pow (2 : NonNewtonianReal β) k).symm
  rw [h]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

/-- Exact value of the geometric series `∑' k : ℕ, ((2 : NonNewtonianReal β) ^ k)⁻¹`. -/
theorem tsum_one_div_two_pow (β : ℝ ↪ ℝ) :
    (∑' k : ℕ, ((2 : NonNewtonianReal β) ^ k)⁻¹) = 2 := by
  have h : (fun k : ℕ ↦ ((2 : NonNewtonianReal β) ^ k)⁻¹) =
      fun k : ℕ ↦ ((2 : NonNewtonianReal β)⁻¹) ^ k :=
    funext fun k ↦ (inv_pow (2 : NonNewtonianReal β) k).symm
  rw [h, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

end SequencesAndSeries

/-! ### 8. Concrete Generator Witnesses -/

section ConcreteGenerators

/-- The identity generator `id : ℝ ↪ ℝ`, recovering classical real arithmetic. -/
@[expose]
def idGenerator : ℝ ↪ ℝ :=
  Function.Embedding.refl ℝ

/-- Definitional expansion of `idGenerator`. -/
theorem idGenerator_def : idGenerator = Function.Embedding.refl ℝ :=
  rfl

@[simp]
theorem idGenerator_apply (x : ℝ) : idGenerator x = x :=
  rfl

@[simp]
theorem realm_idGenerator : realm idGenerator = Set.univ :=
  Set.range_id

/-- For the identity generator, `x.val = x.toReal` for all `x : NonNewtonianReal idGenerator`. -/
theorem val_idGenerator (x : NonNewtonianReal idGenerator) : x.val = x.toReal := by
  simp

/-- The canonical order-ring isomorphism `NonNewtonianReal idGenerator ≃+*o ℝ`. -/
noncomputable def idOrderRingIso : NonNewtonianReal idGenerator ≃+*o ℝ :=
  toRealOrderRingIso idGenerator

@[simp]
theorem idOrderRingIso_apply (x : NonNewtonianReal idGenerator) : idOrderRingIso x = x.toReal := by
  rfl

@[simp]
theorem idOrderRingIso_symm_apply (r : ℝ) :
    idOrderRingIso.symm r = ofReal idGenerator r := by
  rfl

/-- `idOrderRingIso x` coincides with the underlying real value `x.val`. -/
theorem idOrderRingIso_eq_val (x : NonNewtonianReal idGenerator) : idOrderRingIso x = x.val :=
  (val_idGenerator x).symm

/-- The exponential generator `exp : ℝ ↪ ℝ`, generating geometric arithmetic on `(0, ∞)`. -/
@[expose]
noncomputable def expGenerator : ℝ ↪ ℝ :=
  ⟨Real.exp, Real.exp_injective⟩

/-- Definitional expansion of `expGenerator`. -/
theorem expGenerator_def : expGenerator = ⟨Real.exp, Real.exp_injective⟩ :=
  rfl

@[simp]
theorem expGenerator_apply (x : ℝ) : expGenerator x = Real.exp x :=
  rfl

@[simp]
theorem realm_expGenerator : realm expGenerator = Set.Ioi 0 :=
  Real.range_exp

/-- For the exponential generator, `x.val = Real.exp x.toReal`. -/
theorem val_expGenerator (x : NonNewtonianReal expGenerator) : x.val = Real.exp x.toReal := by
  simp

/-- Every value in `NonNewtonianReal expGenerator` is strictly positive. -/
theorem val_pos_expGenerator (x : NonNewtonianReal expGenerator) : 0 < x.val := by
  rw [val_expGenerator]
  exact Real.exp_pos _

/-- For the exponential generator, `x.toReal = Real.log x.val`. -/
theorem toReal_expGenerator (x : NonNewtonianReal expGenerator) :
    x.toReal = Real.log x.val := by
  rw [val_expGenerator, Real.log_exp]

/-- In geometric (`exp`) arithmetic, the additive identity has classical real value `1`. -/
theorem expGenerator_zero_val : (0 : NonNewtonianReal expGenerator).val = 1 := by
  simp

/-- In geometric (`exp`) arithmetic, addition corresponds to classical real multiplication. -/
theorem expGenerator_add_val (x y : NonNewtonianReal expGenerator) :
    (x + y).val = x.val * y.val := by
  simp [Real.exp_add]

end ConcreteGenerators

end NonNewtonianReal

end PaperLib
