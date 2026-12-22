module

public import Mathlib.Analysis.Real.Hyperreal
public import Mathlib.FieldTheory.IsRealClosed.Real

import PaperLib.FieldTheory.IsRealClosed.Basic
import TauCeti.Algebra.Polynomial.RealClosed.Map

/-!
# Ultraproducts, Ultrapowers, and Non-Archimedean Real Closed Fields

This module develops the algebraic and order-theoretic infrastructure for dependent filter reduced
products `Filter.Product` and ultraproducts along an ultrafilter `φ : Ultrafilter α`, establishes
preservation of semireality under reduced products and the sharp bidirectional Łoś-type
ultraproduct criterion for `IsRealClosed`, transfers these results across the canonical ring
equivalence `Filter.Germ.productRingEquiv` to filter-germ ultrapowers `Filter.Germ`, and deduces
that the hyperreal field `ℝ*` (`Hyperreal`) is a non-Archimedean real closed field.

1. **Dependent filter products `l.Product R` and ultraproducts `(φ : Filter α).Product R`**:
   pointwise ring operations (`Zero`, `One`, `Add`, `Neg`, `Sub`, `Mul`, `Pow · ℕ`, `NatCast`,
   `IntCast`, `CommRing`) and order instances (`LE`, `Preorder`, `PartialOrder`,
   `IsOrderedAddMonoid`, `IsOrderedRing`) on `l.Product R` for any filter `l : Filter α`, together
   with division-ring and linear-order instances (`Inv`, `Div`, `Pow · ℤ`, `Field`, `LinearOrder`,
   `IsStrictOrderedRing`) on `(φ : Filter α).Product R`, a complete `@[simp, grind =]` quotient
   coercion API (`coe_eq`, `coe_zero`, `coe_one`, `coe_add`, `coe_neg`, `coe_sub`, `coe_mul`,
   `coe_pow`, `coe_natCast`, `coe_intCast`, `coe_sum`, `coe_inv`, `coe_div`, `coe_le`, `coe_lt`,
   `isSquare_coe_iff`), coordinatewise polynomial lifting and evaluation
   (`Filter.Product.exists_lift_poly`, `Filter.Product.eval_coe_eq_of_lift`), and semireality of
   reduced products (`Filter.Product.eventually_isSumSq_of_isSumSq`,
   `Filter.Product.isSemireal_of_frequently`, `Filter.Product.instIsSemireal`).
2. **Sharp ultraproduct characterization of `IsRealClosed`**:
   for any family of fields `R : α → Type*` and ultrafilter `φ : Ultrafilter α`,
   `Filter.Product.isRealClosed_iff` proves that `(φ : Filter α).Product R` is real closed if and
   only if each finite sum-of-squares non-vanishing condition `1 + ∑ j : Fin k, s j ^ 2 ≠ 0`,
   the square-or-negative-square dichotomy, and odd-degree root existence for each odd degree `d`
   hold `φ`-eventually, yielding `Filter.Product.isRealClosed_of_eventually` and
   `Filter.Product.instIsRealClosed`.
3. **Ultrapowers `Filter.Germ` and the hyperreal field `ℝ*`**:
   the canonical ring isomorphism `Filter.Germ.productRingEquiv` identifying `Germ l β` with the
   constant-fiber filter product `l.Product (fun _ ↦ β)`, transfer of semireality, squares, real
   closedness, and algebraic root rigidity (`Filter.Germ.eventually_isSumSq_of_isSumSq`,
   `Filter.Germ.instIsSemireal`, `Filter.Germ.isSquare_coe_iff`, `Filter.Germ.instIsRealClosed`,
   `Filter.Germ.isRealClosed_iff`, `Filter.Germ.constRingHom`,
   `Filter.Germ.mem_range_constRingHom_of_isRoot`), and the non-Archimedean real closed structure
   on `ℝ*` (`Hyperreal.instIsRealClosed`, `Hyperreal.not_archimedean`,
   `Hyperreal.isRealClosed_and_not_archimedean`, `Filter.Germ.not_isRealClosed_hyperfilter_rat`).

## Main declarations
- `Filter.Product.ofPi`, `Filter.Product.ofPi_def`
- `Filter.Product.inductionOn`, `Filter.Product.inductionOn₂`, `Filter.Product.inductionOn₃`
- `Filter.Product.coeRingHom`, `Filter.Product.coeRingHom_def`
- `Filter.Product.instCommRing`, `Filter.Product.instPartialOrder`,
  `Filter.Product.instIsOrderedAddMonoid`, `Filter.Product.instIsOrderedRing`
- `Filter.Product.exists_lift_poly`, `Filter.Product.eval_coe_eq_of_lift`
- `Filter.Product.eventually_isSumSq_of_isSumSq`, `Filter.Product.isSemireal_of_frequently`,
  `Filter.Product.instIsSemireal`
- `Filter.Product.instField`, `Filter.Product.instLinearOrder`,
  `Filter.Product.instIsStrictOrderedRing`, `Filter.Product.isSquare_coe_iff`
- `Filter.Product.isRealClosed_iff`, `Filter.Product.isRealClosed_of_eventually`,
  `Filter.Product.instIsRealClosed`
- `Filter.Germ.productRingEquiv`, `Filter.Germ.productRingEquiv_def`,
  `Filter.Germ.productRingEquiv_coe`, `Filter.Germ.productRingEquiv_symm_coe`
- `Filter.Germ.eventually_isSumSq_of_isSumSq`, `Filter.Germ.instIsSemireal`,
  `Filter.Germ.isSquare_coe_iff`, `Filter.Germ.instIsRealClosed`, `Filter.Germ.isRealClosed_iff`
- `Filter.Germ.constRingHom`, `Filter.Germ.constRingHom_def`,
  `Filter.Germ.mem_range_constRingHom_of_isRoot`, `Filter.Germ.const_lt_natCast_of_le_cofinite`,
  `Filter.Germ.not_archimedean_real_of_le_cofinite`,
  `Filter.Germ.isSemireal_and_not_isRealClosed_rat`,
  `Filter.Germ.not_isRealClosed_hyperfilter_rat`
- `Hyperreal.instIsRealClosed`, `Hyperreal.not_archimedean`,
  `Hyperreal.isRealClosed_and_not_archimedean`

## References

* Manuel Bodirsky, Mario Kummer, Andreas Thom, *Spectrahedral Shadows and Completely Positive
  Maps on Real Closed Fields*, arXiv:2206.06312 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Polynomial

private lemma exists_fin_sum_sq_of_isSumSq {S : Type*} [CommRing S] {x : S} (hx : IsSumSq x) :
    ∃ (k : ℕ) (s : Fin k → S), x = ∑ j : Fin k, s j ^ 2 := by
  induction hx using IsSumSq.rec' with
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | sq_add ha _ ih =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨k, s, rfl⟩ := ih
    exact ⟨k + 1, Fin.cons a s, by rw [Fin.sum_univ_succ]; simp [sq]⟩

/-! ### Dependent Filter Products and Ultraproducts -/

namespace Filter.Product

section CoercionAndInduction

variable {α : Type*} {l : Filter α} {R : α → Type*}

/-- Canonical quotient projection from dependent sections `(i : α) → R i` to `l.Product R`. -/
@[coe, expose]
def ofPi (f : (i : α) → R i) : l.Product R :=
  @Quotient.mk' _ (l.productSetoid R) f

/-- Definitional unfolding of `Filter.Product.ofPi` via `Quotient.mk'`. -/
theorem ofPi_def (f : (i : α) → R i) :
    ofPi (l := l) f = @Quotient.mk' _ (l.productSetoid R) f :=
  rfl

/-- Canonical coercion from dependent sections `(i : α) → R i` to `l.Product R` via `ofPi`. -/
instance instCoeTC : CoeTC ((i : α) → R i) (l.Product R) :=
  ⟨ofPi⟩

/-- `Quot.mk` on `(i : α) → R i` simplifies to coercion `(f : l.Product R)`. -/
@[simp]
theorem quot_mk_eq_coe (l : Filter α) (f : (i : α) → R i) :
    Quot.mk _ f = (f : l.Product R) := rfl

/-- `Quotient.mk'` on `l.productSetoid R` simplifies to coercion `(f : l.Product R)`. -/
@[simp]
theorem mk'_eq_coe (l : Filter α) (f : (i : α) → R i) :
    @Quotient.mk' _ (l.productSetoid R) f = (f : l.Product R) := rfl

/-- Unary quotient induction principle for `l.Product R`. -/
@[elab_as_elim]
theorem inductionOn (x : l.Product R) {p : l.Product R → Prop}
    (h : ∀ f : (i : α) → R i, p f) : p x :=
  Quotient.inductionOn x h

/-- Binary quotient induction principle for `l.Product R`. -/
@[elab_as_elim]
theorem inductionOn₂ (x y : l.Product R) {p : l.Product R → l.Product R → Prop}
    (h : ∀ f g : (i : α) → R i, p f g) : p x y :=
  Quotient.inductionOn₂ x y h

/-- Ternary quotient induction principle for `l.Product R`. -/
@[elab_as_elim]
theorem inductionOn₃ (x y z : l.Product R)
    {p : l.Product R → l.Product R → l.Product R → Prop}
    (h : ∀ f g k : (i : α) → R i, p f g k) : p x y z :=
  Quotient.inductionOn₃ x y z h

/-- Two dependent sections define the same element of `l.Product R` iff they agree `l`-eventually.
-/
@[simp, grind =]
theorem coe_eq {f g : (i : α) → R i} : (f : l.Product R) = g ↔ ∀ᶠ i in l, f i = g i :=
  Quotient.eq''

end CoercionAndInduction

section RingAndOrder

variable {α : Type*} {l : Filter α} {R : α → Type*}

/-- Pointwise zero element in `l.Product R`. -/
instance instZero [∀ i, Zero (R i)] : Zero (l.Product R) := ⟨((0 : (i : α) → R i) : l.Product R)⟩

/-- Pointwise multiplicative identity in `l.Product R`. -/
instance instOne [∀ i, One (R i)] : One (l.Product R) := ⟨((1 : (i : α) → R i) : l.Product R)⟩

/-- Pointwise addition on `l.Product R`. -/
instance instAdd [∀ i, Add (R i)] : Add (l.Product R) where
  add := @Quotient.map₂' _ _ _ (l.productSetoid R) (l.productSetoid R) (l.productSetoid R)
    (· + ·) fun _ _ hf _ _ hg ↦ hg.mp <| hf.mono fun _ hfi hgi ↦ congrArg₂ (· + ·) hfi hgi

/-- Pointwise negation on `l.Product R`. -/
instance instNeg [∀ i, Neg (R i)] : Neg (l.Product R) where
  neg := @Quotient.map' _ _ (l.productSetoid R) (l.productSetoid R)
    (fun f i ↦ -f i) fun _ _ hf ↦ hf.mono fun _ hfi ↦ congrArg Neg.neg hfi

/-- Pointwise subtraction on `l.Product R`. -/
instance instSub [∀ i, Sub (R i)] : Sub (l.Product R) where
  sub := @Quotient.map₂' _ _ _ (l.productSetoid R) (l.productSetoid R) (l.productSetoid R)
    (· - ·) fun _ _ hf _ _ hg ↦ hg.mp <| hf.mono fun _ hfi hgi ↦ congrArg₂ (· - ·) hfi hgi

/-- Pointwise multiplication on `l.Product R`. -/
instance instMul [∀ i, Mul (R i)] : Mul (l.Product R) where
  mul := @Quotient.map₂' _ _ _ (l.productSetoid R) (l.productSetoid R) (l.productSetoid R)
    (· * ·) fun _ _ hf _ _ hg ↦ hg.mp <| hf.mono fun _ hfi hgi ↦ congrArg₂ (· * ·) hfi hgi

/-- Pointwise multiplicative inverse on `l.Product R`. -/
instance instInv [∀ i, Inv (R i)] : Inv (l.Product R) where
  inv := @Quotient.map' _ _ (l.productSetoid R) (l.productSetoid R)
    (fun f i ↦ (f i)⁻¹) fun _ _ hf ↦ hf.mono fun _ hfi ↦ congrArg Inv.inv hfi

/-- Pointwise division on `l.Product R`. -/
instance instDiv [∀ i, Div (R i)] : Div (l.Product R) where
  div := @Quotient.map₂' _ _ _ (l.productSetoid R) (l.productSetoid R) (l.productSetoid R)
    (· / ·) fun _ _ hf _ _ hg ↦ hg.mp <| hf.mono fun _ hfi hgi ↦ congrArg₂ (· / ·) hfi hgi

/-- Pointwise natural-number power operation on `l.Product R`. -/
instance instPowNat [∀ i, Pow (R i) ℕ] : Pow (l.Product R) ℕ where
  pow x n := @Quotient.map' _ _ (l.productSetoid R) (l.productSetoid R)
    (fun f i ↦ f i ^ n) (fun _ _ hf ↦ hf.mono fun _ hfi ↦ congrArg (· ^ n) hfi) x

/-- Pointwise integer power operation on `l.Product R`. -/
instance instPowInt [∀ i, Pow (R i) ℤ] : Pow (l.Product R) ℤ where
  pow x z := @Quotient.map' _ _ (l.productSetoid R) (l.productSetoid R)
    (fun f i ↦ f i ^ z) (fun _ _ hf ↦ hf.mono fun _ hfi ↦ congrArg (· ^ z) hfi) x

/-- Pointwise natural-number cast into `l.Product R`. -/
instance instNatCast [∀ i, NatCast (R i)] : NatCast (l.Product R) :=
  ⟨fun n ↦ ((n : (i : α) → R i) : l.Product R)⟩

/-- Pointwise integer cast into `l.Product R`. -/
instance instIntCast [∀ i, IntCast (R i)] : IntCast (l.Product R) :=
  ⟨fun z ↦ ((z : (i : α) → R i) : l.Product R)⟩

/-- Pointwise scalar multiplication by `ℕ` on `l.Product R`. -/
instance instSMulNat [∀ i, SMul ℕ (R i)] : SMul ℕ (l.Product R) where
  smul n := @Quotient.map' _ _ (l.productSetoid R) (l.productSetoid R)
    (fun f i ↦ n • f i) fun _ _ hf ↦ hf.mono fun _ hfi ↦ congrArg (n • ·) hfi

/-- Pointwise scalar multiplication by `ℤ` on `l.Product R`. -/
instance instSMulInt [∀ i, SMul ℤ (R i)] : SMul ℤ (l.Product R) where
  smul z := @Quotient.map' _ _ (l.productSetoid R) (l.productSetoid R)
    (fun f i ↦ z • f i) fun _ _ hf ↦ hf.mono fun _ hfi ↦ congrArg (z • ·) hfi

/-- Canonical commutative ring structure on the filter product `l.Product R` of commutative rings.
-/
instance instCommRing [∀ i, CommRing (R i)] : CommRing (l.Product R) :=
  Function.Surjective.commRing (ofPi (l := l) (R := R))
    Quot.mk_surjective rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Coercing the zero section `0` to `l.Product R` yields `0`. -/
@[simp, grind =]
theorem coe_zero [∀ i, Zero (R i)] : ((0 : (i : α) → R i) : l.Product R) = 0 := rfl

/-- Coercing the unit section `1` to `l.Product R` yields `1`. -/
@[simp, grind =]
theorem coe_one [∀ i, One (R i)] : ((1 : (i : α) → R i) : l.Product R) = 1 := rfl

/-- Coercion from `(i : α) → R i` to `l.Product R` preserves addition. -/
@[simp, grind =]
theorem coe_add [∀ i, Add (R i)] (f g : (i : α) → R i) : ↑(f + g) = (f + g : l.Product R) := rfl

/-- Coercion from `(i : α) → R i` to `l.Product R` preserves negation. -/
@[simp, grind =]
theorem coe_neg [∀ i, Neg (R i)] (f : (i : α) → R i) : ↑(-f) = (-f : l.Product R) := rfl

/-- Coercion from `(i : α) → R i` to `l.Product R` preserves subtraction. -/
@[simp, grind =]
theorem coe_sub [∀ i, Sub (R i)] (f g : (i : α) → R i) : ↑(f - g) = (f - g : l.Product R) := rfl

/-- Coercion from `(i : α) → R i` to `l.Product R` preserves multiplication. -/
@[simp, grind =]
theorem coe_mul [∀ i, Mul (R i)] (f g : (i : α) → R i) : ↑(f * g) = (f * g : l.Product R) := rfl

/-- Coercion from `(i : α) → R i` to `l.Product R` commutes with pointwise inversion. -/
@[simp, grind =]
theorem coe_inv [∀ i, Inv (R i)] (f : (i : α) → R i) : ↑f⁻¹ = (f⁻¹ : l.Product R) := rfl

/-- Coercion from `(i : α) → R i` to `l.Product R` commutes with pointwise division. -/
@[simp, grind =]
theorem coe_div [∀ i, Div (R i)] (f g : (i : α) → R i) : ↑(f / g) = (f / g : l.Product R) := rfl

/-- Coercion from `(i : α) → R i` to `l.Product R` commutes with natural-number powers. -/
@[simp, grind =]
theorem coe_pow [∀ i, Pow (R i) ℕ] (f : (i : α) → R i) (n : ℕ) :
    ↑(f ^ n) = (f : l.Product R) ^ n := rfl

/-- Coercing a pointwise natural-number cast section to `l.Product R` yields `(n : l.Product R)`. -/
@[simp, grind =]
theorem coe_natCast [∀ i, NatCast (R i)] (n : ℕ) : ((n : (i : α) → R i) : l.Product R) = n := rfl

/-- Coercing a pointwise integer cast section to `l.Product R` yields `(z : l.Product R)`. -/
@[simp, grind =]
theorem coe_intCast [∀ i, IntCast (R i)] (z : ℤ) : ((z : (i : α) → R i) : l.Product R) = z := rfl

/-- Canonical quotient ring homomorphism `((i : α) → R i) →+* l.Product R`. -/
@[expose]
def coeRingHom (l : Filter α) (R : α → Type*) [∀ i, CommRing (R i)] :
    ((i : α) → R i) →+* l.Product R where
  toFun := ofPi
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `Filter.Product.coeRingHom` on underlying functions as `ofPi`. -/
theorem coeRingHom_def (l : Filter α) (R : α → Type*) [∀ i, CommRing (R i)] :
    (coeRingHom l R : ((i : α) → R i) → l.Product R) = ofPi := rfl

/-- Definitional evaluation of `Filter.Product.coeRingHom` as quotient coercion. -/
@[simp, grind =]
theorem coeRingHom_apply [∀ i, CommRing (R i)] (f : (i : α) → R i) :
    coeRingHom l R f = (f : l.Product R) := rfl

/-- Coercion from `(i : α) → R i` to `l.Product R` commutes with finite sums. -/
@[simp, grind =]
theorem coe_sum [∀ i, CommRing (R i)] {ι : Type*} (s : Finset ι) (f : ι → (i : α) → R i) :
    ((∑ j ∈ s, f j : (i : α) → R i) : l.Product R) = ∑ j ∈ s, (f j : l.Product R) :=
  map_sum (coeRingHom l R) f s

/-- Eventual coordinatewise inequality relation `≤` on `l.Product R`. -/
instance instLE [∀ i, LE (R i)] : LE (l.Product R) where
  le := @Quotient.lift₂ _ _ _ (l.productSetoid R) (l.productSetoid R)
    (fun f g ↦ ∀ᶠ i in l, f i ≤ g i) fun _ _ _ _ hf hg ↦
      propext <| eventually_congr <| hg.mp <| hf.mono fun _ hfi hgi ↦ hfi ▸ hgi ▸ Iff.rfl

/-- `(f : l.Product R) ≤ g` holds if and only if `f i ≤ g i` holds `l`-eventually. -/
@[simp, grind =]
theorem coe_le [∀ i, LE (R i)] {f g : (i : α) → R i} :
    (f : l.Product R) ≤ g ↔ ∀ᶠ i in l, f i ≤ g i := Iff.rfl

/-- Preorder on `l.Product R` induced by `l`-eventual coordinatewise inequality. -/
instance instPreorder [∀ i, Preorder (R i)] : Preorder (l.Product R) where
  le_refl x := inductionOn x fun f ↦ Eventually.of_forall fun i ↦ le_refl (f i)
  le_trans x y z := inductionOn₃ x y z fun _ _ _ hxy hyz ↦ hyz.mp <| hxy.mono fun _ ↦ le_trans

/-- Partial order on `l.Product R` induced by `l`-eventual coordinatewise inequality. -/
instance instPartialOrder [∀ i, PartialOrder (R i)] : PartialOrder (l.Product R) where
  le_antisymm x y := inductionOn₂ x y fun _ _ hxy hyx ↦
    coe_eq.mpr <| hyx.mp <| hxy.mono fun _ ↦ le_antisymm

/-- Ordered additive monoid structure on `l.Product R` for ordered commutative ring factors. -/
instance instIsOrderedAddMonoid [∀ i, CommRing (R i)] [∀ i, PartialOrder (R i)]
    [∀ i, IsOrderedAddMonoid (R i)] : IsOrderedAddMonoid (l.Product R) where
  add_le_add_left x y := inductionOn₂ x y fun _ _ hxy z ↦ inductionOn z fun c ↦
    coe_le.mpr <| (coe_le.mp hxy).mono fun i hi ↦ add_le_add_left hi (c i)

/-- Ordered ring structure on `l.Product R` for ordered commutative ring factors. -/
instance instIsOrderedRing [∀ i, CommRing (R i)] [∀ i, PartialOrder (R i)]
    [∀ i, IsOrderedRing (R i)] : IsOrderedRing (l.Product R) where
  zero_le_one := coe_le.mpr <| Eventually.of_forall fun _ ↦ zero_le_one
  mul_le_mul_of_nonneg_left x := inductionOn x fun _ hx y z ↦ inductionOn₂ y z fun _ _ hyz ↦
    coe_le.mpr <| (coe_le.mp hx).mp <| (coe_le.mp hyz).mono fun _ ↦ mul_le_mul_of_nonneg_left
  mul_le_mul_of_nonneg_right x := inductionOn x fun _ hx y z ↦ inductionOn₂ y z fun _ _ hyz ↦
    coe_le.mpr <| (coe_le.mp hx).mp <| (coe_le.mp hyz).mono fun _ ↦ mul_le_mul_of_nonneg_right

end RingAndOrder

section Polynomial

variable {α : Type*} {l : Filter α} {R : α → Type*}

/-- Every polynomial over a filter product `l.Product R` admits a coordinatewise coefficient lift
`c : ℕ → (i : α) → R i` vanishing above `p.natDegree`. -/
theorem exists_lift_poly [∀ i, CommRing (R i)] (p : (l.Product R)[X]) :
    ∃ c : ℕ → (i : α) → R i,
      (∀ k, p.coeff k = (c k : l.Product R)) ∧ (∀ k > p.natDegree, c k = 0) := by
  classical
  have hsurj : ∀ k, ∃ f : (i : α) → R i, (f : l.Product R) = p.coeff k :=
    fun k ↦ inductionOn (p.coeff k) fun f ↦ ⟨f, rfl⟩
  refine ⟨fun k ↦ if k ≤ p.natDegree then (hsurj k).choose else 0, fun k ↦ ?_, fun k hk ↦ ?_⟩
  · by_cases hk : k ≤ p.natDegree
    · simp only [ite_eq_left hk]
      exact (hsurj k).choose_spec.symm
    · simp only [ite_eq_right hk, coeff_eq_zero_of_natDegree_lt (not_le.mp hk), coe_zero]
  · exact ite_eq_right (not_le.mpr hk)

/-- Evaluating a polynomial `p` over a filter product `l.Product R` at a coerced section
`(x : l.Product R)` computes coordinatewise from any coefficient lift `c` of `p`. -/
theorem eval_coe_eq_of_lift [∀ i, CommRing (R i)]
    (p : (l.Product R)[X]) (c : ℕ → (i : α) → R i)
    (hc : ∀ k, p.coeff k = (c k : l.Product R)) (x : (i : α) → R i) :
    p.eval (x : l.Product R) =
      ((fun i ↦ ∑ k ∈ Finset.range (p.natDegree + 1), c k i * x i ^ k : (i : α) → R i) :
        l.Product R) := by
  rw [eval_eq_sum_range]
  simp_rw [hc]
  have hterm : ∀ k, (c k : l.Product R) * (x : l.Product R) ^ k =
      ((fun i ↦ c k i * x i ^ k : (i : α) → R i) : l.Product R) := by
    intro k; rw [← coe_pow, ← coe_mul]; rfl
  simp_rw [hterm, ← coe_sum]
  congr 1; ext i; simp [Finset.sum_apply]

end Polynomial

/-! ### Semireality of Reduced Filter Products -/

section Semireal

variable {α : Type*} {l : Filter α} {R : α → Type*}

/-- If the equivalence class of `f : (i : α) → R i` in `l.Product R` is a sum of squares, then
`f i` is a sum of squares `l`-eventually. -/
theorem eventually_isSumSq_of_isSumSq [∀ i, Mul (R i)] [∀ i, Add (R i)] [∀ i, Zero (R i)]
    {f : (i : α) → R i} (hf : IsSumSq (f : l.Product R)) : ∀ᶠ i in l, IsSumSq (f i) := by
  have key : ∀ (x : l.Product R), IsSumSq x →
      ∀ g : (i : α) → R i, x = g → ∀ᶠ i in l, IsSumSq (g i) := by
    intro x hx
    induction hx using IsSumSq.rec' with
    | zero => exact fun _ hg ↦ (coe_eq.mp hg).mono fun _ hi ↦ hi ▸ IsSumSq.zero
    | sq_add ha _ ih =>
      obtain ⟨y, rfl⟩ := ha
      induction y using inductionOn with
      | h a =>
        rename_i s _
        induction s using inductionOn with
        | h b =>
          intro g hg
          rw [← coe_mul, ← coe_add, coe_eq] at hg
          filter_upwards [hg, ih b rfl] with i hi hbi using hi ▸ IsSumSq.sq_add (a i) hbi
  exact key (f : l.Product R) hf f rfl

/-- If `R i` is semireal `l`-frequently (`∃ᶠ i in l, IsSemireal (R i)`), then `l.Product R` is
semireal. -/
theorem isSemireal_of_frequently [∀ i, CommRing (R i)]
    (h : ∃ᶠ i in l, IsSemireal (R i)) : IsSemireal (l.Product R) := by
  refine IsSemireal.of_not_isSumSq_neg_one fun hneg ↦ ?_
  rw [← coe_one, ← coe_neg] at hneg
  exact h ((eventually_isSumSq_of_isSumSq hneg).mono fun i hi hsr ↦
    @IsSemireal.not_isSumSq_neg_one (R i) _ _ _ hsr hi)

/-- For any `[l.NeBot]`, a filter reduced product of semireal commutative rings is semireal. -/
instance instIsSemireal [l.NeBot] [∀ i, CommRing (R i)] [∀ i, IsSemireal (R i)] :
    IsSemireal (l.Product R) :=
  isSemireal_of_frequently (Frequently.of_forall fun _ ↦ inferInstance)

end Semireal

/-! ### Ultraproduct Field, Linear Order, and Sharp `IsRealClosed` Criterion -/

section Ultraproduct

variable {α : Type*} {φ : Ultrafilter α} {R : α → Type*}

/-- Canonical field structure on the ultraproduct `(φ : Filter α).Product R` of fields. -/
instance instField [∀ i, Field (R i)] : Field ((φ : Filter α).Product R) where
  exists_pair_ne := ⟨0, 1, fun h ↦ Filter.NeBot.ne inferInstance <|
    eventually_false_iff_eq_bot.mp <| (coe_eq.mp h).mono fun _ ↦ zero_ne_one⟩
  mul_inv_cancel x := inductionOn x fun f hf ↦ coe_eq.mpr <|
    (φ.em fun i ↦ f i = 0).elim (fun h0 ↦ (hf (coe_eq.mpr h0)).elim)
      (fun hne ↦ hne.mono fun _ ↦ mul_inv_cancel₀)
  inv_zero := coe_eq.mpr <| Eventually.of_forall fun _ ↦ inv_zero
  div_eq_mul_inv x y := inductionOn₂ x y fun f g ↦
    coe_eq.mpr <| Eventually.of_forall fun i ↦ div_eq_mul_inv (f i) (g i)
  zpow z x := x ^ z
  zpow_zero' x := inductionOn x fun f ↦
    coe_eq.mpr <| Eventually.of_forall fun i ↦ DivInvMonoid.zpow_zero' (f i)
  zpow_succ' n x := inductionOn x fun f ↦
    coe_eq.mpr <| Eventually.of_forall fun i ↦ DivInvMonoid.zpow_succ' n (f i)
  zpow_neg' n x := inductionOn x fun f ↦
    coe_eq.mpr <| Eventually.of_forall fun i ↦ DivInvMonoid.zpow_neg' n (f i)
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

/-- Canonical linear order on the ultraproduct `(φ : Filter α).Product R` of linear orders. -/
noncomputable instance instLinearOrder [∀ i, LinearOrder (R i)] :
    LinearOrder ((φ : Filter α).Product R) where
  __ := instPartialOrder
  le_total x y := inductionOn₂ x y fun f g ↦
    Ultrafilter.eventually_or.mp <| Eventually.of_forall fun i ↦ le_total (f i) (g i)
  toDecidableLE := fun _ _ ↦ Classical.propDecidable _

/-- `(f : (φ : Filter α).Product R) < g` holds if and only if `f i < g i` holds `φ`-eventually. -/
@[simp, grind =]
theorem coe_lt [∀ i, Preorder (R i)] {f g : (i : α) → R i} :
    (f : (φ : Filter α).Product R) < g ↔ ∀ᶠ i in (φ : Filter α), f i < g i := by
  simp only [lt_iff_le_not_ge, coe_le, ← Ultrafilter.eventually_not, ← eventually_and]

/-- Strictly ordered commutative ring structure on `(φ : Filter α).Product R`. -/
instance instIsStrictOrderedRing [∀ i, CommRing (R i)] [∀ i, PartialOrder (R i)]
    [∀ i, IsStrictOrderedRing (R i)] : IsStrictOrderedRing ((φ : Filter α).Product R) where
  exists_pair_ne := ⟨0, 1, fun h ↦ Filter.NeBot.ne inferInstance <|
    eventually_false_iff_eq_bot.mp <| (coe_eq.mp h).mono fun _ ↦ zero_ne_one⟩
  mul_lt_mul_of_pos_left x := inductionOn x fun _ hx y z ↦ inductionOn₂ y z fun _ _ hyz ↦
    coe_lt.mpr <| (coe_lt.mp hx).mp <| (coe_lt.mp hyz).mono fun _ ↦ mul_lt_mul_of_pos_left
  mul_lt_mul_of_pos_right x := inductionOn x fun _ hx y z ↦ inductionOn₂ y z fun _ _ hyz ↦
    coe_lt.mpr <| (coe_lt.mp hx).mp <| (coe_lt.mp hyz).mono fun _ ↦ mul_lt_mul_of_pos_right

/-- In `(φ : Filter α).Product R`, `(f : (φ : Filter α).Product R)` is a square iff `f i` is a
square `φ`-eventually. -/
@[simp, grind =]
theorem isSquare_coe_iff [∀ i, Mul (R i)] {f : (i : α) → R i} :
    IsSquare (f : (φ : Filter α).Product R) ↔ ∀ᶠ i in (φ : Filter α), IsSquare (f i) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, hx⟩
    induction x using inductionOn with | h g => exact (coe_eq.mp hx).mono fun i hi ↦ ⟨g i, hi⟩
  · classical
    let g : (i : α) → R i := fun i ↦ if hi : IsSquare (f i) then hi.choose else f i
    refine ⟨g, coe_eq.mpr ?_⟩
    filter_upwards [h] with i hi
    change f i = g i * g i
    simp only [g, dite_eq_left hi]
    exact hi.choose_spec

private lemma odd_roots_eventually_of_isRealClosed [∀ i, Field (R i)]
    [IsRealClosed ((φ : Filter α).Product R)] {d : ℕ} (hd : Odd d) :
    ∀ᶠ i in (φ : Filter α), ∀ f : (R i)[X], f.natDegree = d → ∃ x : R i, f.IsRoot x := by
  by_contra hnot
  rw [← Ultrafilter.eventually_not] at hnot
  simp only [not_forall, not_exists] at hnot
  classical
  let F : (i : α) → (R i)[X] := fun i ↦
    if hi : ∃ f : (R i)[X], f.natDegree = d ∧ ∀ x : R i, ¬ f.IsRoot x then hi.choose else X ^ d
  let c : ℕ → (i : α) → R i := fun k i ↦ (F i).coeff k
  let P : ((φ : Filter α).Product R)[X] :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.monomial k (c k : (φ : Filter α).Product R)
  have hdegF : ∀ i, (F i).natDegree = d := fun i ↦ by
    by_cases hi : ∃ f : (R i)[X], f.natDegree = d ∧ ∀ x : R i, ¬ f.IsRoot x
    · simp only [F, dite_eq_left hi]; exact hi.choose_spec.1
    · simp only [F, dite_eq_right hi, natDegree_X_pow]
  have hP_coeff : ∀ k ≤ d, P.coeff k = (c k : (φ : Filter α).Product R) := fun k hk ↦ by
    simp [P, Finsupp.single_apply, Nat.lt_succ_of_le hk]
  have hP_deg_le : P.natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hP_top : P.coeff d ≠ 0 := by
    rw [hP_coeff d le_rfl]
    intro h0
    obtain ⟨i, hi0⟩ := (coe_eq.mp h0).exists
    have hlc : (F i).leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (hdegF i ▸ hd.pos))
    rw [leadingCoeff, hdegF i] at hlc
    exact hlc hi0
  have hP_deg : P.natDegree = d := le_antisymm hP_deg_le (le_natDegree_of_ne_zero hP_top)
  obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (hP_deg.symm ▸ hd)
  induction r using inductionOn with
  | h x =>
    have hPc : ∀ k, P.coeff k =
        ((fun i ↦ if k ≤ d then c k i else 0 : (i : α) → R i) : (φ : Filter α).Product R) := by
      intro k
      by_cases hk : k ≤ d
      · rw [hP_coeff k hk]; congr 1; ext i; exact (ite_eq_left hk).symm
      · rw [coeff_eq_zero_of_natDegree_lt (hP_deg.symm ▸ not_le.mp hk), ← coe_zero]
        congr 1; ext i; exact (ite_eq_right hk).symm
    have heval := eval_coe_eq_of_lift P (fun k i ↦ if k ≤ d then c k i else 0) hPc x
    rw [hP_deg] at heval
    rw [IsRoot.def, heval, ← coe_zero, coe_eq] at hr
    obtain ⟨i, hi, hri⟩ := (hnot.and hr).exists
    have hi' : ∃ f : (R i)[X], f.natDegree = d ∧ ∀ y : R i, ¬ f.IsRoot y :=
      let ⟨f, hfd, hfn⟩ := hi; ⟨f, hfd, hfn⟩
    have hFi_eval : (F i).eval (x i) = 0 := by
      rw [eval_eq_sum_range, hdegF i]
      refine Eq.trans ?_ hri
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    have hno : ∀ y : R i, ¬ (F i).IsRoot y := by
      simp only [F, dite_eq_left hi']; exact hi'.choose_spec.2
    exact hno (x i) hFi_eval

private lemma exists_isRoot_of_odd_eventually [∀ i, Field (R i)]
    (hodd : ∀ d : ℕ, Odd d → ∀ᶠ i in (φ : Filter α),
      ∀ f : (R i)[X], f.natDegree = d → ∃ x : R i, f.IsRoot x)
    {p : ((φ : Filter α).Product R)[X]} (hp : Odd p.natDegree) :
    ∃ x : (φ : Filter α).Product R, p.IsRoot x := by
  set d := p.natDegree
  obtain ⟨c, hc, -⟩ := exists_lift_poly p
  have hcd_ne : (c d : (φ : Filter α).Product R) ≠ 0 := by
    rw [← hc d]; exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp.pos)
  have hev_ne : ∀ᶠ i in (φ : Filter α), c d i ≠ 0 :=
    Ultrafilter.eventually_not.mpr fun h0 ↦ hcd_ne (coe_eq.mpr h0)
  let F : (i : α) → (R i)[X] := fun i ↦ ∑ k ∈ Finset.range (d + 1), monomial k (c k i)
  have hev_deg : ∀ᶠ i in (φ : Filter α), (F i).natDegree = d := by
    filter_upwards [hev_ne] with i hi
    refine le_antisymm (natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) ?_
    exact le_natDegree_of_ne_zero (by simpa [F, Finsupp.single_apply, Finset.mem_range] using hi)
  have hev_root : ∀ᶠ i in (φ : Filter α), ∃ x : R i, (F i).IsRoot x := by
    filter_upwards [hodd d hp, hev_deg] with i hi hdi using hi (F i) hdi
  classical
  let x : (i : α) → R i := fun i ↦ if hi : ∃ y : R i, (F i).IsRoot y then hi.choose else 0
  refine ⟨x, ?_⟩
  rw [IsRoot.def, eval_coe_eq_of_lift p c hc x, ← coe_zero, coe_eq]
  filter_upwards [hev_root, hev_deg] with i hi hdi
  change ∑ k ∈ Finset.range (p.natDegree + 1), c k i * x i ^ k = 0
  have hroot : (F i).eval (x i) = 0 := by simp only [x, dite_eq_left hi]; exact hi.choose_spec
  rw [← hroot, eval_eq_sum_range, hdi]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp [F, Finsupp.single_apply, Finset.mem_range.mp hk]

/-- **Sharp ultraproduct characterization of real closed fields**: for any family of fields
`R : α → Type*` and ultrafilter `φ : Ultrafilter α`, `(φ : Filter α).Product R` is real closed iff:
1. for each `k : ℕ`, `φ`-eventually `1 + ∑ j : Fin k, s j ^ 2 ≠ 0` for all `s : Fin k → R i`;
2. `φ`-eventually every `x : R i` satisfies `IsSquare x ∨ IsSquare (-x)`;
3. for each odd `d : ℕ`, `φ`-eventually every polynomial `f : (R i)[X]` of `natDegree` `d` has a
   root in `R i`. -/
theorem isRealClosed_iff [∀ i, Field (R i)] :
    IsRealClosed ((φ : Filter α).Product R) ↔
      (∀ k : ℕ, ∀ᶠ i in (φ : Filter α), ∀ s : Fin k → R i, 1 + ∑ j, s j ^ 2 ≠ 0) ∧
      (∀ᶠ i in (φ : Filter α), ∀ x : R i, IsSquare x ∨ IsSquare (-x)) ∧
      (∀ d : ℕ, Odd d → ∀ᶠ i in (φ : Filter α),
        ∀ f : (R i)[X], f.natDegree = d → ∃ x : R i, f.IsRoot x) := by
  refine ⟨fun hrc ↦ ⟨?_, ?_, fun _ hd ↦ odd_roots_eventually_of_isRealClosed hd⟩,
    fun ⟨hsem, hsq, hodd⟩ ↦ ?_⟩
  · intro k
    by_contra hnot
    rw [← Ultrafilter.eventually_not] at hnot
    simp only [not_forall, Classical.not_not] at hnot
    classical
    let s : Fin k → (i : α) → R i := fun j i ↦
      if hi : ∃ t : Fin k → R i, 1 + ∑ m, t m ^ 2 = 0 then hi.choose j else 0
    have hsum : (1 : (φ : Filter α).Product R) + ∑ j : Fin k, (s j : (φ : Filter α).Product R) ^ 2 =
        0 := by
      have h1 : (1 : (φ : Filter α).Product R) + ∑ j : Fin k, (s j : (φ : Filter α).Product R) ^ 2 =
          ((fun i ↦ 1 + ∑ j : Fin k, s j i ^ 2 : (i : α) → R i) : (φ : Filter α).Product R) := by
        simp_rw [← coe_pow, ← coe_sum, ← coe_one, ← coe_add]
        congr 1; ext i; simp [Finset.sum_apply]
      rw [h1, ← coe_zero, coe_eq]
      filter_upwards [hnot] with i hi
      simp only [s, dite_eq_left hi]; exact hi.choose_spec
    exact IsSumSq.one_add_ne_zero (IsSumSq.sum_sq Finset.univ _) hsum
  · by_contra hnot
    rw [← Ultrafilter.eventually_not] at hnot
    simp only [not_forall, not_or] at hnot
    classical
    let f : (i : α) → R i := fun i ↦
      if hi : ∃ x : R i, ¬ IsSquare x ∧ ¬ IsSquare (-x) then hi.choose else 0
    rcases IsRealClosed.isSquare_or_isSquare_neg (f : (φ : Filter α).Product R) with hf | hf
    · rw [isSquare_coe_iff] at hf
      obtain ⟨i, hi, hfi⟩ := (hnot.and hf).exists
      simp only [f, dite_eq_left hi] at hfi; exact hi.choose_spec.1 hfi
    · rw [← coe_neg, isSquare_coe_iff] at hf
      obtain ⟨i, hi, hfi⟩ := (hnot.and hf).exists
      simp only [Pi.neg_apply, f, dite_eq_left hi] at hfi; exact hi.choose_spec.2 hfi
  · have hsemi : IsSemireal ((φ : Filter α).Product R) := by
      refine IsSemireal.of_not_isSumSq_neg_one fun hneg ↦ ?_
      obtain ⟨k, t, ht⟩ := exists_fin_sum_sq_of_isSumSq hneg
      have hrep : ∀ j, ∃ f : (i : α) → R i, (f : (φ : Filter α).Product R) = t j :=
        fun j ↦ inductionOn (t j) fun f ↦ ⟨f, rfl⟩
      choose s hs using hrep
      have hsum : ((fun i ↦ 1 + ∑ j : Fin k, s j i ^ 2 : (i : α) → R i) :
          (φ : Filter α).Product R) = 0 := by
        have h1 : ((fun i ↦ 1 + ∑ j : Fin k, s j i ^ 2 : (i : α) → R i) :
            (φ : Filter α).Product R) =
            1 + ∑ j : Fin k, (s j : (φ : Filter α).Product R) ^ 2 := by
          simp_rw [← coe_pow, ← coe_sum, ← coe_one, ← coe_add]
          congr 1; ext i; simp [Finset.sum_apply]
        rw [h1]
        simp_rw [hs]
        rw [← ht, add_neg_cancel]
      obtain ⟨i, hi, hi0⟩ := ((hsem k).and (coe_eq.mp hsum)).exists
      exact hi (fun j ↦ s j i) hi0
    refine {
      toIsSemireal := hsemi
      isSquare_or_isSquare_neg := fun x ↦ inductionOn x fun f ↦ ?_
      exists_isRoot_of_odd_natDegree := exists_isRoot_of_odd_eventually hodd
    }
    rw [← coe_neg, isSquare_coe_iff, isSquare_coe_iff, ← Ultrafilter.eventually_or]
    exact hsq.mono fun i hi ↦ hi (f i)

/-- If `R i` is real closed `φ`-eventually, then `(φ : Filter α).Product R` is real closed. -/
theorem isRealClosed_of_eventually [∀ i, Field (R i)]
    (h : ∀ᶠ i in (φ : Filter α), IsRealClosed (R i)) :
    IsRealClosed ((φ : Filter α).Product R) := by
  rw [isRealClosed_iff]
  refine ⟨fun k ↦ h.mono fun i hrc s ↦
      @IsSumSq.one_add_ne_zero (R i) _ _ _ _ hrc.toIsSemireal _ (IsSumSq.sum_sq Finset.univ s),
    h.mono fun i hrc x ↦ @IsRealClosed.isSquare_or_isSquare_neg (R i) _ hrc x,
    fun d hd ↦ h.mono fun i hrc f hfd ↦
      @IsRealClosed.exists_isRoot_of_odd_natDegree (R i) _ hrc f (hfd.symm ▸ hd)⟩

/-- Any ultraproduct of real closed fields along an ultrafilter `φ` is real closed. -/
instance instIsRealClosed [∀ i, Field (R i)] [∀ i, IsRealClosed (R i)] :
    IsRealClosed ((φ : Filter α).Product R) :=
  isRealClosed_of_eventually (Eventually.of_forall fun _ ↦ inferInstance)

end Ultraproduct

end Filter.Product

/-! ### Ultrapowers `Filter.Germ` and Algebraic Root Rigidity -/

namespace Filter.Germ

section ProductEquivAndSemireal

variable {α β : Type*}

/-- Canonical ring isomorphism between `Germ l β` and `l.Product (fun _ : α ↦ β)`. -/
@[expose]
def productRingEquiv (l : Filter α) (β : Type*) [CommRing β] :
    Germ l β ≃+* l.Product (fun _ : α ↦ β) where
  toFun := @Quotient.map' _ _ (germSetoid l β) (l.productSetoid fun _ ↦ β) id fun _ _ h ↦ h
  invFun := @Quotient.map' _ _ (l.productSetoid fun _ ↦ β) (germSetoid l β) id fun _ _ h ↦ h
  left_inv x := Germ.inductionOn x fun _ ↦ rfl
  right_inv x := Quotient.inductionOn x fun _ ↦ rfl
  map_mul' x y := Germ.inductionOn₂ x y fun _ _ ↦ rfl
  map_add' x y := Germ.inductionOn₂ x y fun _ _ ↦ rfl

/-- Definitional unfolding of `Filter.Germ.productRingEquiv` via `Quotient.map' id`. -/
theorem productRingEquiv_def (l : Filter α) (β : Type*) [CommRing β] :
    (productRingEquiv l β : Germ l β → l.Product (fun _ : α ↦ β)) =
      @Quotient.map' _ _ (germSetoid l β) (l.productSetoid fun _ ↦ β) id (fun _ _ h ↦ h) := rfl

/-- `Filter.Germ.productRingEquiv` maps `(f : Germ l β)` to `(f : l.Product (fun _ ↦ β))`. -/
@[simp, grind =]
theorem productRingEquiv_coe (l : Filter α) (β : Type*) [CommRing β] (f : α → β) :
    productRingEquiv l β (f : Germ l β) = (f : l.Product (fun _ : α ↦ β)) := rfl

/-- `(Filter.Germ.productRingEquiv l β).symm` maps `(f : l.Product (fun _ ↦ β))` back to
`(f : Germ l β)`. -/
@[simp, grind =]
theorem productRingEquiv_symm_coe (l : Filter α) (β : Type*) [CommRing β] (f : α → β) :
    (productRingEquiv l β).symm (f : l.Product (fun _ : α ↦ β)) = (f : Germ l β) := rfl

/-- If `(f : Germ l β)` is a sum of squares, then `f i` is a sum of squares `l`-eventually. -/
theorem eventually_isSumSq_of_isSumSq {l : Filter α} [Mul β] [Add β] [Zero β] {f : α → β}
    (hf : IsSumSq (f : Germ l β)) : ∀ᶠ i in l, IsSumSq (f i) := by
  have key : ∀ (x : Germ l β), IsSumSq x → ∀ g : α → β, x = g → ∀ᶠ i in l, IsSumSq (g i) := by
    intro x hx
    induction hx using IsSumSq.rec' with
    | zero => exact fun _ hg ↦ (coe_eq.mp hg).mono fun _ hi ↦ hi ▸ IsSumSq.zero
    | sq_add ha _ ih =>
      obtain ⟨y, rfl⟩ := ha
      induction y using Germ.inductionOn with
      | h a =>
        rename_i s _
        induction s using Germ.inductionOn with
        | h b =>
          intro g hg
          rw [← coe_mul, ← coe_add, coe_eq] at hg
          filter_upwards [hg, ih b rfl] with i hi hbi using hi ▸ IsSumSq.sq_add (a i) hbi
  exact key (f : Germ l β) hf f rfl

/-- For any `[l.NeBot]` and semireal commutative ring `β`, `Germ l β` is semireal. -/
instance instIsSemireal {l : Filter α} [l.NeBot] [CommRing β] [IsSemireal β] :
    IsSemireal (Germ l β) := by
  refine IsSemireal.of_not_isSumSq_neg_one fun hneg ↦ ?_
  have h1 : (-1 : Germ l β) = ((fun _ : α ↦ (-1 : β)) : Germ l β) := rfl
  rw [h1] at hneg
  exact IsSemireal.not_isSumSq_neg_one β (eventually_const.mp (eventually_isSumSq_of_isSumSq hneg))

end ProductEquivAndSemireal

section Ultrapower

variable {α β : Type*} {φ : Ultrafilter α}

/-- Over `φ : Ultrafilter α`, `(f : Germ (φ : Filter α) β)` is a square iff `f i` is a square
`φ`-eventually. -/
@[simp, grind =]
theorem isSquare_coe_iff [Mul β] {f : α → β} :
    IsSquare (f : Germ (φ : Filter α) β) ↔ ∀ᶠ i in (φ : Filter α), IsSquare (f i) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, hx⟩
    induction x using Germ.inductionOn with | h g => exact (coe_eq.mp hx).mono fun i hi ↦ ⟨g i, hi⟩
  · classical
    let g : α → β := fun i ↦ if hi : IsSquare (f i) then hi.choose else f i
    refine ⟨g, coe_eq.mpr ?_⟩
    filter_upwards [h] with i hi
    simp only [g, dite_eq_left hi]
    exact hi.choose_spec

/-- Any ultrapower `Germ (φ : Filter α) β` of a real closed field `β` is real closed. -/
instance instIsRealClosed [Field β] [IsRealClosed β] : IsRealClosed (Germ (φ : Filter α) β) :=
  (productRingEquiv (φ : Filter α) β).symm.isRealClosed

/-- An ultrapower `Germ (φ : Filter α) β` of a field `β` along `φ` is real closed iff `β` is real
closed. -/
@[simp]
theorem isRealClosed_iff [Field β] : IsRealClosed (Germ (φ : Filter α) β) ↔ IsRealClosed β := by
  refine ⟨fun hrc ↦ ?_, fun _ ↦ inferInstance⟩
  have hprod : IsRealClosed ((φ : Filter α).Product (fun _ : α ↦ β)) :=
    (productRingEquiv (φ : Filter α) β).isRealClosed
  obtain ⟨hsem, hsq, hodd⟩ := (Product.isRealClosed_iff (φ := φ) (R := fun _ : α ↦ β)).mp hprod
  simp only [eventually_const] at hsem hsq hodd
  have hsemi : IsSemireal β := by
    refine IsSemireal.of_not_isSumSq_neg_one fun hneg ↦ ?_
    obtain ⟨k, s, hs⟩ := exists_fin_sum_sq_of_isSumSq hneg
    exact hsem k s (by rw [← hs, add_neg_cancel])
  exact {
    toIsSemireal := hsemi
    isSquare_or_isSquare_neg := hsq
    exists_isRoot_of_odd_natDegree := fun {f} hf ↦ hodd f.natDegree hf f rfl
  }

/-- Canonical ring homomorphism embedding constant elements `β` into `Germ l β`. -/
@[expose]
def constRingHom {l : Filter α} [NonAssocSemiring β] : β →+* Germ l β where
  toFun := const
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `Filter.Germ.constRingHom` on underlying functions as `Germ.const`. -/
theorem constRingHom_def {l : Filter α} [NonAssocSemiring β] :
    (constRingHom (l := l) : β → Germ l β) = const := rfl

/-- Applying `Filter.Germ.constRingHom` to `b : β` yields `(↑b : Germ l β)`. -/
@[simp, grind =]
theorem constRingHom_apply {l : Filter α} [NonAssocSemiring β] (b : β) :
    constRingHom b = (↑b : Germ l β) := rfl

/-- **Algebraic root rigidity in real closed ultrapowers**: over a real closed field `β` and an
ultrafilter `φ : Ultrafilter α`, every root in `Germ (φ : Filter α) β` of a nonzero polynomial
`p : β[X]` mapped along `Filter.Germ.constRingHom` lies in `Set.range constRingHom`. -/
theorem mem_range_constRingHom_of_isRoot [Field β] [IsRealClosed β] {p : β[X]} (hp : p ≠ 0)
    {x : Germ (φ : Filter α) β} (hx : (p.map (constRingHom (l := (φ : Filter α)))).IsRoot x) :
    x ∈ Set.range (constRingHom (l := (φ : Filter α)) (β := β)) := by
  obtain ⟨o, ho⟩ := IsSemireal.exists_linearOrder (K := (Germ (φ : Filter α) β))
  let := o
  exact Polynomial.mem_range_of_isRoot_map_of_isRealClosed hp hx

/-- Along any nonprincipal ultrafilter `u : Ultrafilter ℕ` (`(u : Filter ℕ) ≤ cofinite`), the
diagonal sequence `(Nat.cast : ℕ → ℝ)` defines an infinite element in `Germ (u : Filter ℕ) ℝ`
strictly exceeding every constant real `(↑r : Germ (u : Filter ℕ) ℝ)`. -/
theorem const_lt_natCast_of_le_cofinite {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ cofinite)
    (r : ℝ) :
    (↑r : Germ (u : Filter ℕ) ℝ) < ((Nat.cast : ℕ → ℝ) : Germ (u : Filter ℕ) ℝ) := by
  refine Germ.coe_lt.mpr (Filter.Eventually.filter_mono (hu.trans_eq Nat.cofinite_eq_atTop) ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt r
  rw [eventually_atTop]
  exact ⟨N, fun n hn ↦ hN.trans_le (Nat.cast_le.mpr hn)⟩

/-- Along any nonprincipal ultrafilter `u : Ultrafilter ℕ` (`(u : Filter ℕ) ≤ cofinite`), the real
ultrapower `Germ (u : Filter ℕ) ℝ` is a real closed field that is not Archimedean. -/
theorem not_archimedean_real_of_le_cofinite {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ cofinite) :
    IsRealClosed (Germ (u : Filter ℕ) ℝ) ∧ ¬ Archimedean (Germ (u : Filter ℕ) ℝ) := by
  refine ⟨inferInstance, fun harch ↦ ?_⟩
  let ωu : Germ (u : Filter ℕ) ℝ := ((Nat.cast : ℕ → ℝ) : Germ (u : Filter ℕ) ℝ)
  obtain ⟨m, hm⟩ := harch.arch ωu (zero_lt_one' (Germ (u : Filter ℕ) ℝ))
  have hm_eq : m • (1 : Germ (u : Filter ℕ) ℝ) = (↑(m : ℝ) : Germ (u : Filter ℕ) ℝ) := by
    rw [nsmul_one, ← map_natCast (constRingHom (l := (u : Filter ℕ)) (β := ℝ)) m,
      constRingHom_apply]
  rw [hm_eq] at hm
  exact (const_lt_natCast_of_le_cofinite hu (m : ℝ)).not_ge hm

/-- Along any ultrafilter `u : Ultrafilter α`, the rational ultrapower `Germ (u : Filter α) ℚ` is a
semireal field that is not real closed. -/
theorem isSemireal_and_not_isRealClosed_rat (u : Ultrafilter α) :
    IsSemireal (Germ (u : Filter α) ℚ) ∧ ¬ IsRealClosed (Germ (u : Filter α) ℚ) := by
  rw [isRealClosed_iff]
  exact ⟨inferInstance, IsRealClosed.rat_isSemireal_and_not_isRealClosed.2⟩

/-- Separating witness: `Germ (hyperfilter ℕ : Filter ℕ) ℚ` is an ordered field that is not real
closed because `ℚ` is not real closed. -/
theorem not_isRealClosed_hyperfilter_rat :
    ¬ IsRealClosed (Germ (hyperfilter ℕ : Filter ℕ) ℚ) :=
  (isSemireal_and_not_isRealClosed_rat (hyperfilter ℕ)).2

end Ultrapower

end Filter.Germ

/-! ### The Hyperreal Field `ℝ*` as a Non-Archimedean Real Closed Field -/

namespace Hyperreal

/-- The field `ℝ*` of hyperreal numbers is a real closed field. -/
instance instIsRealClosed : IsRealClosed ℝ* :=
  inferInstanceAs (IsRealClosed (Germ (hyperfilter ℕ : Filter ℕ) ℝ))

/-- The hyperreal field `ℝ*` is not Archimedean, witnessed by `Hyperreal.omega` exceeding every
standard real (and hence every natural number). -/
theorem not_archimedean : ¬ Archimedean ℝ* := by
  intro h
  obtain ⟨n, hn⟩ := exists_nat_gt (ω : ℝ*)
  have hcast : ((n : ℝ) : ℝ*) = (n : ℝ*) := map_natCast coeRingHom n
  exact not_lt_of_ge hn.le (hcast ▸ coe_lt_omega (n : ℝ))

/-- Non-vacuity and separating witness: `ℝ*` is a real closed field that is not Archimedean. -/
theorem isRealClosed_and_not_archimedean : IsRealClosed ℝ* ∧ ¬ Archimedean ℝ* :=
  ⟨inferInstance, not_archimedean⟩

end Hyperreal

end
