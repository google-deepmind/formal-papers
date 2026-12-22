module

public import PaperLib.Algebra.Quandle.Composition
public import PaperLib.Algebra.Quandle.EnvelopingGroup
public import PaperLib.Algebra.Quandle.Subrack
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic

import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Iterated Quandle Operations, Finite Type, and Latin / $n$-Connectedness Criteria

Building on `PaperLib.Algebra.Quandle.Basic`, `Subrack`, `Constructions`, `Composition`, and
`EnvelopingGroup`, this module develops integer-iterated rack and quandle operations
`Quandle.Iter n Q`, Winker's association identities, $n$-quandles and extended-natural type
`Quandle.type Q : ℕ∞`, $k$-step connectedness `Quandle.IsWithinConnected` and
`Quandle.IsNConnected`, the single-column Latin criterion and Lages--Lopes--Vojtěchovský's
distinct-cycle-length Latin theorem, and the canonical open conjecture
`Quandle.InfiniteTypeIterNonIsoConjecture`.

## Main declarations

- `Rack.act_act_invAct`, `Rack.invAct_act_act`, `Rack.foldAct`, `Rack.foldZAct`,
  `Rack.zpow_innerAut_foldZAct`: Winker's association identities and canonical left-associated rack
  word reduction.
- `Quandle.Iter`, `Quandle.Iter.equiv`, `Quandle.Iter.instRack`, `Quandle.Iter.instQuandle`,
  `Quandle.Iter.map`, `Quandle.Iter.mapEquiv`, `Quandle.Iter.zeroEquivTrivial`,
  `Quandle.Iter.oneEquiv`, `Quandle.Iter.conjEquivConjN`, `Quandle.Iter.mulEquivComp`,
  `Quandle.Iter.envelHom`, `Quandle.Iter.toEnvelConjHom`, `Quandle.Iter.toInnerAutConjHom`:
  iterated rack/quandle structures for `n : ℤ`, functoriality, identifications at `0`, `1`, and
  `Conj`, and induced enveloping-group / inner-automorphism homomorphisms.
- `Quandle.IsNQuandle`, `Quandle.type`, `Quandle.IsNQuandle.mul`,
  `Quandle.Iter.equivAddOfIsNQuandle`, `Quandle.Iter.type_eq_top_of_type_eq_top`,
  `Quandle.InfiniteTypeIterNonIsoConjecture`: $n$-quandles, quandle type in `ℕ∞`, type
  preservation under nonzero iteration, and the infinite-type non-isomorphism conjecture.
- `Quandle.IsWithinConnected`, `Quandle.IsNConnected`, `Quandle.isNConnected_of_point`,
  `Shelf.isLatin_iff_exists_bijective`,
  `Shelf.isLatin_of_pairwise_distinct_cycleLengths_of_unique_fix`: $n$-connectedness criteria and
  necessary/sufficient conditions for a quandle to be Latin.
-/

@[expose] public section

open scoped Quandles

/-! ### Left-Association Identity and Iterated Inner Automorphisms -/

namespace Rack

section AssocAndPow
variable {R : Type*} [Rack R]

/-- Winker's association identity in a rack: `(x ◃ y) ◃ z = x ◃ (y ◃ (x ◃⁻¹ z))`. -/
theorem act_act_invAct (x y z : R) : (x ◃ y) ◃ z = x ◃ (y ◃ (x ◃⁻¹ z)) := by
  rw [self_distrib, act_invAct_eq]

/-- Inverse-action variant of Winker's association identity:
`(x ◃⁻¹ y) ◃ z = x ◃⁻¹ (y ◃ (x ◃ z))`. -/
theorem invAct_act_act (x y z : R) : (x ◃⁻¹ y) ◃ z = x ◃⁻¹ (y ◃ (x ◃ z)) := by
  rw [← left_cancel x, act_invAct_eq, self_distrib, act_invAct_eq]

/-- Folded action of a list `l : List R` on `a : R`, applying elements from head to tail:
`[z₁, ..., z_k] ↦ z_k ◃ ... ◃ z₁ ◃ a`. -/
def foldAct (a : R) (l : List R) : R :=
  l.foldl (fun acc z ↦ z ◃ acc) a

/-- Definitional unfolding of `Rack.foldAct`. -/
theorem foldAct_def (a : R) (l : List R) :
    foldAct a l = l.foldl (fun acc z ↦ z ◃ acc) a := rfl

/-- `Rack.foldAct` on the empty list is the identity. -/
@[simp, grind =] theorem foldAct_nil (a : R) : foldAct a [] = a := rfl

/-- `Rack.foldAct` on `z :: l` acts by `z` first and then folds `l`. -/
@[simp, grind =] theorem foldAct_cons (a z : R) (l : List R) :
    foldAct a (z :: l) = foldAct (z ◃ a) l := rfl

/-- `Rack.foldAct` over list concatenation composes sequentially. -/
@[simp] theorem foldAct_append (a : R) (l₁ l₂ : List R) :
    foldAct a (l₁ ++ l₂) = foldAct (foldAct a l₁) l₂ := List.foldl_append

/-- A single-step `Rack.foldAct a [z]` equals `z ◃ a`. -/
@[simp] theorem foldAct_singleton (a z : R) : foldAct a [z] = z ◃ a := rfl

/-- Every shelf homomorphism commutes with `Rack.foldAct`. -/
theorem map_foldAct {R₁ R₂ : Type*} [Rack R₁] [Rack R₂] (f : R₁ →◃ R₂)
    (a : R₁) (l : List R₁) : f (foldAct a l) = foldAct (f a) (l.map f) := by
  induction l generalizing a with
  | nil => rfl
  | cons z l ih => simp only [foldAct_cons, List.map_cons, ih, f.map_act]

/-- Signed/integer-exponent folded rack action of `l : List (ℤ × R)` on `a : R`, applying
`Rack.innerAut p.2 ^ p.1` from head to tail. -/
def foldZAct (a : R) (l : List (ℤ × R)) : R :=
  l.foldl (fun acc p ↦ (innerAut p.2 ^ p.1) acc) a

/-- Definitional unfolding of `Rack.foldZAct`. -/
theorem foldZAct_def (a : R) (l : List (ℤ × R)) :
    foldZAct a l = l.foldl (fun acc p ↦ (innerAut p.2 ^ p.1) acc) a := rfl

/-- `Rack.foldZAct` on the empty list is the identity. -/
@[simp, grind =] theorem foldZAct_nil (a : R) : foldZAct a [] = a := rfl

/-- `Rack.foldZAct` on `(e, z) :: l` applies `innerAut z ^ e` first and then folds `l`. -/
@[simp, grind =] theorem foldZAct_cons (a : R) (e : ℤ) (z : R) (l : List (ℤ × R)) :
    foldZAct a ((e, z) :: l) = foldZAct ((innerAut z ^ e) a) l := rfl

/-- `Rack.foldZAct` over list concatenation composes sequentially. -/
@[simp] theorem foldZAct_append (a : R) (l₁ l₂ : List (ℤ × R)) :
    foldZAct a (l₁ ++ l₂) = foldZAct (foldZAct a l₁) l₂ := List.foldl_append

/-- A single-step `Rack.foldZAct a [(e, z)]` equals `(innerAut z ^ e) a`. -/
@[simp] theorem foldZAct_singleton (a : R) (e : ℤ) (z : R) :
    foldZAct a [(e, z)] = (innerAut z ^ e) a := rfl

private def wordAut (l : List (ℤ × R)) : R ≃◃ R :=
  (l.map fun p ↦ innerAut p.2 ^ p.1).reverse.prod

private lemma wordAut_apply (a : R) (l : List (ℤ × R)) :
    wordAut l a = foldZAct a l := by
  induction l generalizing a with
  | nil => rfl
  | cons p l ih =>
    simp only [wordAut, List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, ShelfEquiv.mul_apply]
    exact ih _

private lemma wordAut_inv_apply (a : R) (l : List (ℤ × R)) :
    (wordAut l)⁻¹ a = foldZAct a (l.reverse.map fun p ↦ (-p.1, p.2)) := by
  induction l generalizing a with
  | nil => rfl
  | cons p l ih =>
    have hstep : wordAut (p :: l) = wordAut l * (innerAut p.2 ^ p.1) := by
      simp [wordAut]
    rw [hstep, mul_inv_rev, ShelfEquiv.mul_apply, ih, ← zpow_neg]
    simp

private lemma innerAut_foldZAct (b : R) (l : List (ℤ × R)) :
    innerAut (foldZAct b l) = wordAut l * innerAut b * (wordAut l)⁻¹ := by
  induction l generalizing b with
  | nil => simp [wordAut]
  | cons p l ih =>
    rw [foldZAct_cons, ih, ← conj_innerAut (innerAut p.2 ^ p.1) b]
    simp only [wordAut, List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
    group

/-- Winker's general word-reduction identity for racks: acting on `a` by
`(innerAut (foldZAct b l) ^ e)` expands to a single folded word `l⁻¹ ++ [(e, b)] ++ l`. -/
theorem zpow_innerAut_foldZAct (a b : R) (e : ℤ) (l : List (ℤ × R)) :
    (innerAut (foldZAct b l) ^ e) a =
      foldZAct a ((l.reverse.map fun p ↦ (-p.1, p.2)) ++ [(e, b)] ++ l) := by
  have hpow : innerAut (foldZAct b l) ^ e = wordAut l * (innerAut b ^ e) * (wordAut l)⁻¹ := by
    rw [innerAut_foldZAct, conj_zpow]
  rw [hpow, ShelfEquiv.mul_apply, ShelfEquiv.mul_apply, wordAut_apply, foldZAct_append,
    foldZAct_append, foldZAct_singleton, wordAut_inv_apply]

/-- Evaluating `innerAut x ^ (n : ℕ)` as `Nat.iterate (x ◃ ·) n`. -/
theorem pow_innerAut_apply (x y : R) (n : ℕ) :
    (innerAut x ^ n) y = (x ◃ ·)^[n] y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', ShelfEquiv.mul_apply, innerAut_apply, Function.iterate_succ_apply', ih]

/-- Evaluating `innerAut x ^ (n : ℤ)` on a generator of `EnvelGroup R`. -/
theorem toEnvelGroup_zpow_innerAut (x y : R) (n : ℤ) :
    toEnvelGroup R ((innerAut x ^ n) y) =
      toEnvelGroup R x ^ n * toEnvelGroup R y * (toEnvelGroup R x ^ n)⁻¹ := by
  have h := conj_toEnvelGroup (toEnvelGroup R x ^ n) y
  rw [map_zpow, envelAutAction_toEnvelGroup] at h
  exact h.symm

end AssocAndPow

end Rack

namespace Quandle

/-- Every integer power of `Rack.innerAut x` fixes `x` in a quandle `Q`. -/
@[simp, grind =]
theorem zpow_innerAut_fix {Q : Type*} [Quandle Q] (x : Q) (n : ℤ) :
    (Rack.innerAut x ^ n) x = x := by
  have h1 : (Rack.innerAut x) x = x := fix
  have hinv : (Rack.innerAut x)⁻¹ x = x := by
    apply (Rack.innerAut x).injective
    rw [ShelfEquiv.apply_inv_self, h1]
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [zpow_add, zpow_one, ShelfEquiv.mul_apply, h1, ih]
  | pred k ih => rw [zpow_sub, zpow_one, ShelfEquiv.mul_apply, hinv, ih]

/-! ### Iterated Quandle Structures (`Quandle.Iter`) -/

/-- Type wrapper equipping a rack or quandle `Q` with the `n`-times iterated operation
`x ◃_n y = (Rack.innerAut x ^ n) y` for `n : ℤ`. -/
@[ext] structure Iter (n : ℤ) (Q : Type*) where
  /-- Wraps an element of `Q` into `Quandle.Iter n Q`. -/
  ofVal ::
  /-- Extracts the underlying element of `Q`. -/
  val : Q

namespace Iter

section Carrier
variable {n : ℤ} {Q : Type*}

/-- Extracting `.val` after `Quandle.Iter.ofVal` recovers `q`. -/
@[simp] theorem val_ofVal (q : Q) : (ofVal q : Iter n Q).val = q := rfl

/-- Wrapping `x.val` via `Quandle.Iter.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val (x : Iter n Q) : ofVal x.val = x := rfl

variable (n Q) in
/-- Canonical bijection between `Quandle.Iter n Q` and `Q`. -/
def equiv : Iter n Q ≃ Q := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Quandle.Iter.equiv n Q`. -/
@[simp, grind =] theorem equiv_apply (x : Iter n Q) : equiv n Q x = x.val := rfl

/-- Evaluation of `(Quandle.Iter.equiv n Q).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (q : Q) : (equiv n Q).symm q = ofVal q := rfl

/-- `Quandle.Iter n Q` is nonempty whenever `Q` is nonempty. -/
instance instNonempty [h : Nonempty Q] : Nonempty (Iter n Q) := h.map ofVal

/-- `Quandle.Iter n Q` is inhabited whenever `Q` is inhabited. -/
instance instInhabited [Inhabited Q] : Inhabited (Iter n Q) := ⟨ofVal default⟩

/-- `Quandle.Iter n Q` is a subsingleton whenever `Q` is a subsingleton. -/
instance instSubsingleton [Subsingleton Q] : Subsingleton (Iter n Q) :=
  (equiv n Q).injective.subsingleton

/-- `Quandle.Iter n Q` is nontrivial whenever `Q` is nontrivial. -/
instance instNontrivial [Nontrivial Q] : Nontrivial (Iter n Q) :=
  (equiv n Q).symm.injective.nontrivial

/-- `Quandle.Iter n Q` is finite whenever `Q` is finite. -/
instance instFinite [Finite Q] : Finite (Iter n Q) := Finite.of_equiv Q (equiv n Q).symm

/-- `Quandle.Iter n Q` carries a canonical `Fintype` structure whenever `Q` does. -/
instance instFintype [Fintype Q] : Fintype (Iter n Q) := Fintype.ofEquiv Q (equiv n Q).symm

/-- `Quandle.Iter n Q` inherits decidable equality from `Q`. -/
instance instDecidableEq [DecidableEq Q] : DecidableEq (Iter n Q) := (equiv n Q).decidableEq

end Carrier

section Rack
variable (n : ℤ) {R₁ R₂ R₃ : Type*} [Rack R₁] [Rack R₂] [Rack R₃]

/-- Iterated rack structure on `Quandle.Iter n R₁` with `x ◃ y = (Rack.innerAut x ^ n) y`. -/
instance instRack : Rack (Iter n R₁) where
  act x y := ofVal ((Rack.innerAut x.val ^ n) y.val)
  invAct x y := ofVal ((Rack.innerAut x.val ^ (-n)) y.val)
  self_distrib {x y z} := Iter.ext <| by
    have hconj : (Rack.innerAut x.val ^ n) * Rack.innerAut y.val * (Rack.innerAut x.val ^ n)⁻¹ =
        Rack.innerAut ((Rack.innerAut x.val ^ n) y.val) :=
      Rack.conj_innerAut (Rack.innerAut x.val ^ n) y.val
    have hpow : (Rack.innerAut x.val ^ n) * (Rack.innerAut y.val ^ n) *
        (Rack.innerAut x.val ^ n)⁻¹ = Rack.innerAut ((Rack.innerAut x.val ^ n) y.val) ^ n := by
      rw [← conj_zpow, hconj]
    have hmul : (Rack.innerAut x.val ^ n) * (Rack.innerAut y.val ^ n) =
        (Rack.innerAut ((Rack.innerAut x.val ^ n) y.val) ^ n) * (Rack.innerAut x.val ^ n) :=
      (eq_mul_inv_iff_mul_eq.mp hpow.symm).symm
    exact DFunLike.congr_fun hmul z.val
  left_inv x y := Iter.ext <| by
    dsimp; rw [← ShelfEquiv.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
  right_inv x y := Iter.ext <| by
    dsimp; rw [← ShelfEquiv.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl

/-- Forward action on `Quandle.Iter n R₁`: `(Rack.innerAut x.val ^ n) y.val`. -/
@[simp, grind =] theorem act_eq {n : ℤ} (x y : Iter n R₁) :
    x ◃ y = ofVal ((Rack.innerAut x.val ^ n) y.val) := rfl

/-- Inverse action on `Quandle.Iter n R₁`: `(Rack.innerAut x.val ^ (-n)) y.val`. -/
@[simp, grind =] theorem invAct_eq {n : ℤ} (x y : Iter n R₁) :
    x ◃⁻¹ y = ofVal ((Rack.innerAut x.val ^ (-n)) y.val) := rfl

/-- Functorial action of `Quandle.Iter n` on shelf homomorphisms `f : R₁ →◃ R₂`. -/
def map (f : R₁ →◃ R₂) : Iter n R₁ →◃ Iter n R₂ where
  toFun x := ofVal (f x.val)
  map_act' {x y} := Iter.ext <| by
    dsimp
    have hpow : ∀ (k : ℤ) (a b : R₁),
        f ((Rack.innerAut a ^ k) b) = (Rack.innerAut (f a) ^ k) (f b) := by
      intro k a b
      induction k using Int.induction_on generalizing b with
      | zero => rfl
      | succ k ih =>
        simp only [zpow_add, zpow_one, ShelfEquiv.mul_apply, Rack.innerAut_apply]
        rw [ih (a ◃ b), f.map_act]
      | pred k ih =>
        simp only [zpow_sub, zpow_one, ShelfEquiv.mul_apply, Rack.innerAut_inv_apply]
        rw [ih (a ◃⁻¹ b), f.map_invAct]
    exact hpow n x.val y.val

/-- Evaluation of `Quandle.Iter.map n f`. -/
@[simp, grind =] theorem map_apply (f : R₁ →◃ R₂) (x : Iter n R₁) :
    map n f x = ofVal (f x.val) := rfl

/-- `Quandle.Iter.map n` sends `ShelfHom.id R₁` to `ShelfHom.id (Iter n R₁)`. -/
@[simp] theorem map_id : map n (ShelfHom.id R₁) = ShelfHom.id (Iter n R₁) := by ext x; rfl

/-- Functoriality of `Quandle.Iter.map n` under composition. -/
theorem map_comp (g : R₂ →◃ R₃) (f : R₁ →◃ R₂) :
    map n (g.comp f) = (map n g).comp (map n f) := by ext x; rfl

/-- Every rack isomorphism `e : R₁ ≃◃ R₂` induces `Iter n R₁ ≃◃ Iter n R₂`. -/
def mapEquiv (e : R₁ ≃◃ R₂) : Iter n R₁ ≃◃ Iter n R₂ :=
  { (equiv n R₁).trans (e.toEquiv.trans (equiv n R₂).symm) with
    map_act' := (map n e.toShelfHom).map_act' }

/-- Evaluation of `Quandle.Iter.mapEquiv n e`. -/
@[simp, grind =] theorem mapEquiv_apply (e : R₁ ≃◃ R₂) (x : Iter n R₁) :
    mapEquiv n e x = ofVal (e x.val) := rfl

/-- Evaluation of `(Quandle.Iter.mapEquiv n e).symm`. -/
@[simp, grind =] theorem mapEquiv_symm_apply (e : R₁ ≃◃ R₂) (y : Iter n R₂) :
    (mapEquiv n e).symm y = ofVal (e.symm y.val) := rfl

/-- `Quandle.Iter.mapEquiv n` preserves `ShelfEquiv.refl R₁`. -/
@[simp] theorem mapEquiv_refl : mapEquiv n (ShelfEquiv.refl R₁) = ShelfEquiv.refl (Iter n R₁) := by
  ext x; rfl

/-- Functoriality of `Quandle.Iter.mapEquiv n` under equivalence composition. -/
theorem mapEquiv_trans (e₁ : R₁ ≃◃ R₂) (e₂ : R₂ ≃◃ R₃) :
    mapEquiv n (e₁.trans e₂) = (mapEquiv n e₁).trans (mapEquiv n e₂) := by ext x; rfl

/-- Canonical isomorphism `Iter 0 R ≃◃ Shelf.Trivial R`. -/
def zeroEquivTrivial (R : Type*) [Rack R] : Iter 0 R ≃◃ Shelf.Trivial R :=
  { (equiv 0 R).trans (Shelf.Trivial.equiv R).symm with
    map_act' := by intro x y; ext; simp }

/-- Evaluation of `Quandle.Iter.zeroEquivTrivial R`. -/
@[simp, grind =] theorem zeroEquivTrivial_apply (x : Iter 0 R₁) :
    zeroEquivTrivial R₁ x = Shelf.Trivial.ofVal x.val := rfl

/-- Evaluation of `(Quandle.Iter.zeroEquivTrivial R).symm`. -/
@[simp, grind =] theorem zeroEquivTrivial_symm_apply (y : Shelf.Trivial R₁) :
    (zeroEquivTrivial R₁).symm y = ofVal y.val := rfl

/-- Canonical isomorphism `Iter 1 R ≃◃ R`. -/
def oneEquiv (R : Type*) [Rack R] : Iter 1 R ≃◃ R :=
  { equiv 1 R with map_act' := by intro x y; simp }

/-- Evaluation of `Quandle.Iter.oneEquiv R`. -/
@[simp, grind =] theorem oneEquiv_apply (x : Iter 1 R₁) : oneEquiv R₁ x = x.val := rfl

/-- Evaluation of `(Quandle.Iter.oneEquiv R).symm`. -/
@[simp, grind =] theorem oneEquiv_symm_apply (y : R₁) : (oneEquiv R₁).symm y = ofVal y := rfl

/-- Composition of iterated rack operations: `Iter m (Iter n R) ≃◃ Iter (m * n) R`. -/
def mulEquivComp (m n : ℤ) (R : Type*) [Rack R] : Iter m (Iter n R) ≃◃ Iter (m * n) R where
  toFun x := ofVal x.val.val
  invFun y := ofVal (ofVal y.val)
  left_inv _ := rfl
  right_inv _ := rfl
  map_act' {x y} := by
    apply Iter.ext
    have hpow : ∀ (k : ℤ) (z : R),
        ((Rack.innerAut x.val ^ k) (ofVal z)).val = (Rack.innerAut x.val.val ^ (k * n)) z := by
      intro k z
      induction k using Int.induction_on generalizing z with
      | zero => simp
      | succ k ih =>
        rw [zpow_add, zpow_one, ShelfEquiv.mul_apply, Rack.innerAut_apply, act_eq]
        rw [ih ((Rack.innerAut x.val.val ^ n) z), add_mul, one_mul,
          ← ShelfEquiv.mul_apply, ← zpow_add, add_comm]
      | pred k ih =>
        rw [zpow_sub, zpow_one, ShelfEquiv.mul_apply, Rack.innerAut_inv_apply, invAct_eq]
        rw [ih ((Rack.innerAut x.val.val ^ (-n)) z), sub_mul, one_mul,
          ← ShelfEquiv.mul_apply, ← zpow_add, sub_eq_add_neg]
    simp only [act_eq, val_ofVal]
    exact hpow m y.val.val

/-- Evaluation of `Quandle.Iter.mulEquivComp m n R₁`. -/
@[simp, grind =] theorem mulEquivComp_apply (m n : ℤ) (x : Iter m (Iter n R₁)) :
    mulEquivComp m n R₁ x = ofVal x.val.val := rfl

/-- Evaluation of `(Quandle.Iter.mulEquivComp m n R₁).symm`. -/
@[simp, grind =] theorem mulEquivComp_symm_apply (m n : ℤ) (y : Iter (m * n) R₁) :
    (mulEquivComp m n R₁).symm y = ofVal (ofVal y.val) := rfl

end Rack

section Quandle
variable {n : ℤ} {Q : Type*} [Quandle Q]

/-- Iterated quandle structure on `Quandle.Iter n Q`. -/
instance instQuandle : Quandle (Iter n Q) where
  fix {x} := Iter.ext (zpow_innerAut_fix x.val n)

/-- Inner automorphism evaluation on `Quandle.Iter n Q`. -/
theorem innerAut_eq (x y : Iter n Q) :
    (Rack.innerAut x y).val = (Rack.innerAut x.val ^ n) y.val := rfl

end Quandle

section ConjAndEnvel
variable (n : ℤ)

/-- Canonical quandle isomorphism identifying `Iter n (Conj G)` with `ConjN n G`. -/
def conjEquivConjN (G : Type*) [Group G] : Iter n (Conj G) ≃◃ ConjN n G where
  toFun x := ConjN.ofVal (x.val : G)
  invFun y := ofVal (y.val : Conj G)
  left_inv _ := rfl
  right_inv _ := rfl
  map_act' {x y} := ConjN.ext <| by
    have hpow : ∀ (k : ℤ) (z : Conj G),
        ((Rack.innerAut x.val ^ k) z : G) = (x.val : G) ^ k * (z : G) * (x.val : G) ^ (-k) := by
      intro k z
      induction k using Int.induction_on generalizing z with
      | zero => simp
      | succ k ih =>
        rw [zpow_add, zpow_one, ShelfEquiv.mul_apply, Rack.innerAut_apply,
          ih (x.val ◃ z), conj_act_eq_conj, zpow_add_one]
        group
      | pred k ih =>
        rw [zpow_sub, zpow_one, ShelfEquiv.mul_apply, Rack.innerAut_inv_apply,
          ih (x.val ◃⁻¹ z), conj_invAct_eq]
        have hsub : (x.val : G) ^ (-(k : ℤ) - 1) = (x.val : G) ^ (-(k : ℤ)) * (x.val : G)⁻¹ := by
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
        have hneg : (x.val : G) ^ (-(-(k : ℤ) - 1)) = (x.val : G) * (x.val : G) ^ (k : ℤ) := by
          rw [show -(-(k : ℤ) - 1) = 1 + (k : ℤ) by ring, zpow_add, zpow_one]
        simp only [hsub, hneg]
        group
    simp only [act_eq, val_ofVal, ConjN.act_eq, ConjN.val_ofVal]
    exact hpow n y.val

/-- Evaluation of `Quandle.Iter.conjEquivConjN n G`. -/
@[simp, grind =] theorem conjEquivConjN_apply {G : Type*} [Group G] (x : Iter n (Conj G)) :
    conjEquivConjN n G x = ConjN.ofVal (x.val : G) := rfl

/-- Evaluation of `(Quandle.Iter.conjEquivConjN n G).symm`. -/
@[simp, grind =] theorem conjEquivConjN_symm_apply {G : Type*} [Group G] (y : ConjN n G) :
    (conjEquivConjN n G).symm y = ofVal (y.val : Conj G) := rfl

/-- Canonical quandle homomorphism `Iter n R →◃ Conj (EnvelGroup R)` sending `x` to
`toEnvelGroup R x.val ^ n`. -/
def toEnvelConjHom (R : Type*) [Rack R] : Iter n R →◃ Conj (Rack.EnvelGroup R) where
  toFun x := (Rack.toEnvelGroup R x.val ^ n : Rack.EnvelGroup R)
  map_act' {x y} := by
    change Rack.toEnvelGroup R ((Rack.innerAut x.val ^ n) y.val) ^ n =
      (Rack.toEnvelGroup R x.val ^ n) * (Rack.toEnvelGroup R y.val ^ n) *
        (Rack.toEnvelGroup R x.val ^ n)⁻¹
    rw [Rack.toEnvelGroup_zpow_innerAut, conj_zpow]

/-- Evaluation of `Quandle.Iter.toEnvelConjHom n R`. -/
@[simp, grind =] theorem toEnvelConjHom_apply {R : Type*} [Rack R] (x : Iter n R) :
    (toEnvelConjHom n R x : Rack.EnvelGroup R) = Rack.toEnvelGroup R x.val ^ n := rfl

/-- Induced group homomorphism `EnvelGroup (Iter n R) →* EnvelGroup R` sending each generator
`toEnvelGroup (Iter n R) x` to `toEnvelGroup R x.val ^ n`. -/
def envelHom (R : Type*) [Rack R] : Rack.EnvelGroup (Iter n R) →* Rack.EnvelGroup R :=
  Rack.toEnvelGroup.map (toEnvelConjHom n R)

/-- Evaluation of `Quandle.Iter.envelHom n R` on a generator `toEnvelGroup (Iter n R) x`. -/
@[simp, grind =] theorem envelHom_toEnvelGroup {R : Type*} [Rack R] (x : Iter n R) :
    envelHom n R (Rack.toEnvelGroup (Iter n R) x) = Rack.toEnvelGroup R x.val ^ n :=
  Rack.toEnvelGroup.map_toEnvelGroup (toEnvelConjHom n R) x

/-- Canonical quandle homomorphism `Iter n R →◃ Conj (R ≃◃ R)` sending `x` to
`Rack.innerAut x.val ^ n`. -/
def toInnerAutConjHom (R : Type*) [Rack R] : Iter n R →◃ Conj (R ≃◃ R) :=
  (Conj.map (Rack.envelAutAction R)).comp (toEnvelConjHom n R)

/-- Evaluation of `Quandle.Iter.toInnerAutConjHom n R`. -/
@[simp, grind =] theorem toInnerAutConjHom_apply {R : Type*} [Rack R] (x : Iter n R) :
    (toInnerAutConjHom n R x : R ≃◃ R) = Rack.innerAut x.val ^ n := by
  simp [toInnerAutConjHom]

end ConjAndEnvel

end Iter

/-! ### $n$-Quandles, Type in `ℕ∞`, and Open Non-Isomorphism Conjecture -/

/-- A quandle `Q` is an `n`-quandle if every left translation `x ◃ ·` has order dividing `n`, i.e.,
`(Rack.innerAut x ^ n) y = y` for all `x y : Q`. -/
def IsNQuandle (n : ℕ) (Q : Type*) [Quandle Q] : Prop :=
  ∀ x y : Q, (Rack.innerAut x ^ n) y = y

/-- Definitional unfolding of `Quandle.IsNQuandle`. -/
theorem isNQuandle_def (n : ℕ) (Q : Type*) [Quandle Q] :
    IsNQuandle n Q = ∀ x y : Q, (Rack.innerAut x ^ n) y = y := rfl

/-- Characterization of `Quandle.IsNQuandle n Q` using iterated rack actions. -/
@[simp, grind =] theorem isNQuandle_iff {n : ℕ} {Q : Type*} [Quandle Q] :
    IsNQuandle n Q ↔ ∀ x y : Q, (Rack.innerAut x ^ n) y = y := Iff.rfl

/-- An `n`-quandle is equivalent to `Iter (n : ℤ) Q` being a trivial quandle. -/
theorem isNQuandle_iff_isTrivial_iter {n : ℕ} {Q : Type*} [Quandle Q] :
    IsNQuandle n Q ↔ Shelf.IsTrivial (Iter (n : ℤ) Q) := by
  rw [isNQuandle_iff, Shelf.isTrivial_iff]
  refine ⟨fun h x y ↦ Iter.ext (by simpa using h x.val y.val), fun h x y ↦ ?_⟩
  simpa using congrArg Iter.val (h (.ofVal x) (.ofVal y))

/-- Being an `n`-quandle is invariant under quandle isomorphism. -/
theorem isNQuandle_congr {n : ℕ} {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] (e : Q₁ ≃◃ Q₂) :
    IsNQuandle n Q₁ ↔ IsNQuandle n Q₂ := by
  rw [isNQuandle_iff_isTrivial_iter, isNQuandle_iff_isTrivial_iter]
  exact Shelf.isTrivial_congr (Iter.mapEquiv (n : ℤ) e)

/-- If `Q` is an `n`-quandle, then it is also an `(n * m)`-quandle for every `m : ℕ`. -/
theorem IsNQuandle.mul {n m : ℕ} {Q : Type*} [Quandle Q] (h : IsNQuandle n Q) :
    IsNQuandle (n * m) Q := by
  intro x y
  induction m generalizing y with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, ShelfEquiv.mul_apply, ih _, h x y]

/-- Every core quandle `Quandle.Core G` is a `2`-quandle. -/
theorem isNQuandle_two_core (G : Type*) [Group G] : IsNQuandle 2 (Core G) := by
  intro x y
  rw [pow_two, ShelfEquiv.mul_apply, Rack.innerAut_apply, Rack.innerAut_apply]
  exact Rack.isInvolutory_core x y

/-- Every trivial quandle is a `1`-quandle. -/
theorem isNQuandle_one_of_isTrivial {Q : Type*} [Quandle Q] (h : Shelf.IsTrivial Q) :
    IsNQuandle 1 Q := fun x y ↦ by simpa using h x y

/-- In an `n`-quandle `Q`, `Iter (m + n : ℤ) Q` is isomorphic to `Iter m Q`. -/
def Iter.equivAddOfIsNQuandle {n : ℕ} {Q : Type*} [Quandle Q] (h : IsNQuandle n Q) (m : ℤ) :
    Iter (m + n) Q ≃◃ Iter m Q where
  toFun x := ofVal x.val
  invFun y := ofVal y.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_act' {x y} := by
    apply Iter.ext
    change (Rack.innerAut x.val ^ (m + (n : ℤ))) y.val = (Rack.innerAut x.val ^ m) y.val
    rw [zpow_add, ShelfEquiv.mul_apply, zpow_natCast, h x.val y.val]

/-- Evaluation of `Quandle.Iter.equivAddOfIsNQuandle`. -/
@[simp, grind =] theorem Iter.equivAddOfIsNQuandle_apply {n : ℕ} {Q : Type*} [Quandle Q]
    (h : IsNQuandle n Q) (m : ℤ) (x : Iter (m + n) Q) :
    equivAddOfIsNQuandle h m x = ofVal x.val := rfl

/-- Evaluation of `(Quandle.Iter.equivAddOfIsNQuandle h m).symm`. -/
@[simp, grind =] theorem Iter.equivAddOfIsNQuandle_symm_apply {n : ℕ} {Q : Type*} [Quandle Q]
    (h : IsNQuandle n Q) (m : ℤ) (y : Iter m Q) :
    (equivAddOfIsNQuandle h m).symm y = ofVal y.val := rfl

/-- The type of a quandle `Q` in `ℕ∞`: the least positive integer `n ≥ 1` such that `Q` is an
`n`-quandle, or `⊤` (`∞`) when no such `n` exists. -/
noncomputable def type (Q : Type*) [Quandle Q] : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 0 < n ∧ IsNQuandle n Q), (n : ℕ∞)

/-- Definitional unfolding of `Quandle.type`. -/
theorem type_def (Q : Type*) [Quandle Q] :
    type Q = ⨅ (n : ℕ) (_ : 0 < n ∧ IsNQuandle n Q), (n : ℕ∞) := rfl

/-- `Quandle.type Q = ⊤` iff `Q` is not an `n`-quandle for any positive `n : ℕ`. -/
theorem type_eq_top_iff {Q : Type*} [Quandle Q] :
    type Q = ⊤ ↔ ∀ n : ℕ, 0 < n → ¬ IsNQuandle n Q := by
  simp only [type, iInf_eq_top, ENat.natCast_ne_top, imp_false, not_and]

/-- `Quandle.type Q = n` (for `n : ℕ`) iff `0 < n`, `IsNQuandle n Q`, and `n` is minimal. -/
theorem type_eq_coe_iff {Q : Type*} [Quandle Q] {n : ℕ} :
    type Q = (n : ℕ∞) ↔ 0 < n ∧ IsNQuandle n Q ∧ ∀ m : ℕ, 0 < m → IsNQuandle m Q → n ≤ m := by
  classical
  by_cases h : ∃ m : ℕ, 0 < m ∧ IsNQuandle m Q
  · let k : ℕ := Nat.find h
    have hk : 0 < k ∧ IsNQuandle k Q := Nat.find_spec h
    have hk_min : ∀ m : ℕ, 0 < m → IsNQuandle m Q → k ≤ m := fun m hm₁ hm₂ ↦
      Nat.find_min' h ⟨hm₁, hm₂⟩
    have htype : type Q = (k : ℕ∞) := by
      apply le_antisymm
      · exact iInf₂_le k hk
      · exact le_iInf₂ fun m (hm : 0 < m ∧ IsNQuandle m Q) ↦ Nat.cast_le.mpr (hk_min m hm.1 hm.2)
    rw [htype, Nat.cast_inj]
    refine ⟨fun hkn ↦ ?_, fun ⟨hn1, hn2, hn3⟩ ↦ ?_⟩
    · subst hkn; exact ⟨hk.1, hk.2, hk_min⟩
    · exact le_antisymm (hk_min n hn1 hn2) (hn3 k hk.1 hk.2)
  · have htop : type Q = ⊤ := type_eq_top_iff.mpr fun m hm hn ↦ h ⟨m, hm, hn⟩
    rw [htop]
    refine ⟨fun hfalse ↦ absurd hfalse.symm (ENat.natCast_ne_top n), fun ⟨hn1, hn2, _⟩ ↦ ?_⟩
    exact absurd ⟨n, hn1, hn2⟩ h

/-- If `e : Q₁ ≃◃ Q₂`, then `Quandle.type Q₁ = Quandle.type Q₂`. -/
theorem type_congr {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] (e : Q₁ ≃◃ Q₂) :
    type Q₁ = type Q₂ := by
  simp only [type, isNQuandle_congr e]

/-- Every finite quandle has finite type (`type Q ≠ ⊤`). -/
theorem type_ne_top_of_finite (Q : Type*) [Quandle Q] [Finite Q] : type Q ≠ ⊤ := by
  classical
  have hfin : Finite (Q ≃◃ Q) := Finite.of_injective _ (ShelfEquiv.toPermHom_injective Q)
  let _inst : Fintype (Q ≃◃ Q) := Fintype.ofFinite (Q ≃◃ Q)
  have hpos : 0 < Fintype.card (Q ≃◃ Q) := Fintype.card_pos
  have hnq : IsNQuandle (Fintype.card (Q ≃◃ Q)) Q := by
    intro x y
    have hpow : Rack.innerAut x ^ Fintype.card (Q ≃◃ Q) = 1 := pow_card_eq_one
    rw [hpow, ShelfEquiv.one_apply]
  intro htop
  exact (type_eq_top_iff.mp htop) (Fintype.card (Q ≃◃ Q)) hpos hnq

/-- If `Q` has infinite type (`type Q = ⊤`) and `n ≠ 0`, then `Iter n Q` also has infinite
type. -/
theorem Iter.type_eq_top_of_type_eq_top {Q : Type*} [Quandle Q] (hQ : type Q = ⊤)
    {n : ℤ} (hn : n ≠ 0) : type (Iter n Q) = ⊤ := by
  rw [type_eq_top_iff] at hQ ⊢
  intro m hm hiter
  refine hQ (m * n.natAbs) (Nat.mul_pos hm (Int.natAbs_pos.mpr hn)) fun x y ↦ ?_
  have him : ((Rack.innerAut (Iter.ofVal x : Iter n Q) ^ m) (Iter.ofVal y)).val = y :=
    congrArg Iter.val (hiter (.ofVal x) (.ofVal y))
  have hpow : ∀ (k : ℕ) (z : Q),
      ((Rack.innerAut (Iter.ofVal x : Iter n Q) ^ k) (.ofVal z)).val =
        (Rack.innerAut x ^ ((k : ℤ) * n)) z := by
    intro k z
    induction k generalizing z with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ShelfEquiv.mul_apply, Rack.innerAut_apply, Iter.act_eq, val_ofVal, ih,
        Nat.cast_succ, add_mul, one_mul, add_comm ((k : ℤ) * n) n, zpow_add, ShelfEquiv.mul_apply]
  rw [hpow m y] at him
  rcases Int.natAbs_eq n with hpos | hneg
  · rw [← zpow_natCast, Nat.cast_mul, ← hpos, him]
  · have hneg' : -(n.natAbs : ℤ) = n := by omega
    have hexp : (-((m * n.natAbs : ℕ) : ℤ)) = (m : ℤ) * n := by
      calc
        (-((m * n.natAbs : ℕ) : ℤ)) = (m : ℤ) * (-(n.natAbs : ℤ)) := by push_cast; ring
        _ = (m : ℤ) * n := by rw [hneg']
    have hinv : (Rack.innerAut x ^ (-((m * n.natAbs : ℕ) : ℤ))) y = y := by
      rw [hexp]; exact him
    have hpos_pow : (Rack.innerAut x ^ ((m * n.natAbs : ℕ) : ℤ)) y = y := by
      apply (Rack.innerAut x ^ (-((m * n.natAbs : ℕ) : ℤ))).injective
      rw [← ShelfEquiv.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, ShelfEquiv.one_apply,
        hinv]
    simpa only [zpow_natCast] using hpos_pow

section Conjecture
universe u

/-- Conjecture (Lopes and Singh, *Constructing an infinite family of quandles from a quandle*,
2022): if a quandle `Q` has infinite type (`type Q = ⊤`), then the iterated quandles `Iter m Q` and
`Iter n Q` are pairwise non-isomorphic for distinct positive integers `m ≠ n`. -/
def InfiniteTypeIterNonIsoConjecture : Prop :=
  ∀ (Q : Type u) [Quandle Q], type Q = ⊤ →
    ∀ m n : ℕ, 0 < m → 0 < n → m ≠ n → IsEmpty (Iter (m : ℤ) Q ≃◃ Iter (n : ℤ) Q)

/-- Definitional unfolding of `Quandle.InfiniteTypeIterNonIsoConjecture`. -/
theorem infiniteTypeIterNonIsoConjecture_def :
    InfiniteTypeIterNonIsoConjecture.{u} =
      (∀ (Q : Type u) [Quandle Q], type Q = ⊤ →
        ∀ m n : ℕ, 0 < m → 0 < n → m ≠ n → IsEmpty (Iter (m : ℤ) Q ≃◃ Iter (n : ℤ) Q)) := rfl

/-- Characterization of `Quandle.InfiniteTypeIterNonIsoConjecture`. -/
theorem infiniteTypeIterNonIsoConjecture_iff :
    InfiniteTypeIterNonIsoConjecture.{u} ↔
      ∀ (Q : Type u) [Quandle Q], type Q = ⊤ →
        ∀ m n : ℕ, 0 < m → 0 < n → m ≠ n → IsEmpty (Iter (m : ℤ) Q ≃◃ Iter (n : ℤ) Q) := Iff.rfl

end Conjecture

end Quandle

/-! ### $n$-Connectedness and Latin Criteria -/

namespace Quandle

/-- A quandle `Q` is within-`n`-connected (`IsWithinConnected n Q`) if every `y : Q` can be reached
from every `x : Q` by a nonempty sequence of at most `n` left actions (`1 ≤ l.length ≤ n`). -/
def IsWithinConnected (n : ℕ) (Q : Type*) [Quandle Q] : Prop :=
  ∀ x y : Q, ∃ l : List Q, 1 ≤ l.length ∧ l.length ≤ n ∧ Rack.foldAct x l = y

/-- Definitional unfolding of `Quandle.IsWithinConnected`. -/
theorem isWithinConnected_def (n : ℕ) (Q : Type*) [Quandle Q] :
    IsWithinConnected n Q =
      (∀ x y : Q, ∃ l : List Q, 1 ≤ l.length ∧ l.length ≤ n ∧ Rack.foldAct x l = y) := rfl

/-- Characterization of `Quandle.IsWithinConnected 1 Q` as surjectivity of every map
`z ↦ z ◃ x`. -/
theorem isWithinConnected_one_iff {Q : Type*} [Quandle Q] :
    IsWithinConnected 1 Q ↔ ∀ x : Q, Function.Surjective (fun z : Q ↦ z ◃ x) := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · obtain ⟨l, hl1, hl2, hl3⟩ := h x y
    rcases l with _ | ⟨z, _ | ⟨_, _⟩⟩
    · simp at hl1
    · exact ⟨z, by simpa using hl3⟩
    · simp at hl2
  · obtain ⟨z, hz⟩ := h x y
    exact ⟨[z], by simp, by simp, by simpa using hz⟩

/-- `Quandle.IsWithinConnected` is monotone in `n`. -/
theorem IsWithinConnected.mono {m n : ℕ} {Q : Type*} [Quandle Q] (hmn : m ≤ n)
    (hm : IsWithinConnected m Q) : IsWithinConnected n Q := fun x y ↦
  let ⟨l, hl1, hl2, hl3⟩ := hm x y
  ⟨l, hl1, hl2.trans hmn, hl3⟩

/-- `Quandle.IsWithinConnected n` is invariant under quandle isomorphism. -/
theorem isWithinConnected_congr {n : ℕ} {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] (e : Q₁ ≃◃ Q₂) :
    IsWithinConnected n Q₁ ↔ IsWithinConnected n Q₂ := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · obtain ⟨l, hl1, hl2, hl3⟩ := h (e.symm x) (e.symm y)
    refine ⟨l.map e, by simpa using hl1, by simpa using hl2, ?_⟩
    have hm := Rack.map_foldAct e.toShelfHom (e.symm x) l
    simpa [hl3] using hm.symm
  · obtain ⟨l, hl1, hl2, hl3⟩ := h (e x) (e y)
    refine ⟨l.map e.symm, by simpa using hl1, by simpa using hl2, ?_⟩
    have hm := Rack.map_foldAct e.symm.toShelfHom (e x) l
    simpa [hl3] using hm.symm

/-- A quandle `Q` is `n`-connected (`IsNConnected n Q`) if `1 ≤ n`, `Q` is within-`n`-connected,
and `Q` is not within-`k`-connected for any `1 ≤ k < n`. -/
def IsNConnected (n : ℕ) (Q : Type*) [Quandle Q] : Prop :=
  1 ≤ n ∧ IsWithinConnected n Q ∧ ∀ k : ℕ, 1 ≤ k → k < n → ¬ IsWithinConnected k Q

/-- Definitional unfolding of `Quandle.IsNConnected`. -/
theorem isNConnected_def (n : ℕ) (Q : Type*) [Quandle Q] :
    IsNConnected n Q =
      (1 ≤ n ∧ IsWithinConnected n Q ∧ ∀ k : ℕ, 1 ≤ k → k < n → ¬ IsWithinConnected k Q) := rfl

/-- `Quandle.IsNConnected 1 Q` holds iff every map `z ↦ z ◃ x` is surjective. -/
theorem isNConnected_one_iff {Q : Type*} [Quandle Q] :
    IsNConnected 1 Q ↔ ∀ x : Q, Function.Surjective (fun z : Q ↦ z ◃ x) := by
  simp only [IsNConnected, le_refl, true_and, isWithinConnected_one_iff, and_iff_left_iff_imp]
  intro _ k hk1 hk2
  omega

/-- `Quandle.IsNConnected n` is invariant under quandle isomorphism. -/
theorem isNConnected_congr {n : ℕ} {Q₁ Q₂ : Type*} [Quandle Q₁] [Quandle Q₂] (e : Q₁ ≃◃ Q₂) :
    IsNConnected n Q₁ ↔ IsNConnected n Q₂ := by
  simp only [IsNConnected, isWithinConnected_congr e]

/-- Every `n`-connected nonempty quandle is connected (`Rack.IsConnected`). -/
theorem IsNConnected.isConnected {n : ℕ} {Q : Type*} [Quandle Q] [Nonempty Q]
    (h : IsNConnected n Q) : Rack.IsConnected Q := by
  rw [Rack.isConnected_iff]
  refine ⟨inferInstance, fun x y ↦ ?_⟩
  obtain ⟨l, _, _, hl⟩ := h.2.1 x y
  suffices hs : ∀ (a : Q) (m : List Q),
      ∃ g : Rack.innerAutSubgroup Q, g • a = Rack.foldAct a m from hs x l |>.imp fun g hg ↦
    hg.trans hl
  intro a m
  induction m generalizing a with
  | nil => exact ⟨1, rfl⟩
  | cons z m ih =>
    obtain ⟨⟨g, hg⟩, hga⟩ := ih (z ◃ a)
    refine ⟨⟨g * Rack.innerAut z, Subgroup.mul_mem _ hg (Rack.innerAut_mem_innerAutSubgroup z)⟩, ?_⟩
    simpa [Rack.foldAct_cons] using hga

/-- Single-point criterion for `n`-connectedness (Lopes--Singh): if a basepoint `x : Q` can reach
every `a : Q` in `1 ≤ l.length ≤ n` steps, and `Q` is not within-`k`-connected for `1 ≤ k < n`,
then `Q` is `n`-connected. -/
theorem isNConnected_of_point {n : ℕ} (hn : 1 ≤ n) {Q : Type*} [Quandle Q] (x : Q)
    (hreach : ∀ a : Q, ∃ l : List Q, 1 ≤ l.length ∧ l.length ≤ n ∧ Rack.foldAct x l = a)
    (hnot : ∀ k : ℕ, 1 ≤ k → k < n → ¬ IsWithinConnected k Q) : IsNConnected n Q := by
  refine ⟨hn, fun y z ↦ ?_, hnot⟩
  obtain ⟨l₁, hl₁_pos, hl₁_le, hl₁_eq⟩ := hreach y
  let φ : Q ≃◃ Q := (l₁.map Rack.innerAut).reverse.prod
  have hφ_x : φ x = y := by
    have hfold : ∀ (a : Q) (m : List Q),
        (m.map Rack.innerAut).reverse.prod a = Rack.foldAct a m := by
      intro a m
      induction m generalizing a with
      | nil => simp [Rack.foldAct]
      | cons w m ih =>
        simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
          List.prod_nil, mul_one, ShelfEquiv.mul_apply, Rack.innerAut_apply, Rack.foldAct_cons]
        exact ih (w ◃ a)
    exact (hfold x l₁).trans hl₁_eq
  obtain ⟨l₂, hl₂_pos, hl₂_le, hl₂_eq⟩ := hreach (φ⁻¹ z)
  refine ⟨l₂.map φ, by simpa using hl₂_pos, by simpa using hl₂_le, ?_⟩
  have hmap := Rack.map_foldAct φ.toShelfHom x l₂
  change φ (Rack.foldAct x l₂) = Rack.foldAct (φ x) (l₂.map φ) at hmap
  rw [hl₂_eq, hφ_x, ShelfEquiv.apply_inv_self] at hmap
  exact hmap.symm

end Quandle

namespace Shelf

/-- Necessary and sufficient condition for a nonempty quandle `Q` to be Latin (Lopes--Singh): `Q`
is Latin if and only if there exists `x : Q` such that `y ↦ y ◃ x` is bijective. -/
theorem isLatin_iff_exists_bijective {Q : Type*} [Quandle Q] [Nonempty Q] :
    IsLatin Q ↔ ∃ x : Q, Function.Bijective (fun y : Q ↦ y ◃ x) := by
  refine ⟨fun h ↦ let x := Classical.arbitrary Q; ⟨x, h x⟩, fun ⟨x, hx⟩ y ↦ ?_⟩
  obtain ⟨α, hα⟩ := hx.surjective y
  dsimp only at hα
  refine ⟨fun b₁ b₂ h₁₂ ↦ ?_, fun a ↦ ?_⟩
  · dsimp only at h₁₂
    rw [← Rack.act_invAct_eq α b₁, ← Rack.act_invAct_eq α b₂]
    congr 1
    apply hx.injective
    dsimp only
    apply (Rack.left_cancel α).mp
    calc
      α ◃ ((α ◃⁻¹ b₁) ◃ x) = (α ◃ (α ◃⁻¹ b₁)) ◃ (α ◃ x) := self_distrib
      _ = b₁ ◃ y := by rw [Rack.act_invAct_eq, hα]
      _ = b₂ ◃ y := h₁₂
      _ = (α ◃ (α ◃⁻¹ b₂)) ◃ (α ◃ x) := by rw [Rack.act_invAct_eq, hα]
      _ = α ◃ ((α ◃⁻¹ b₂) ◃ x) := self_distrib.symm
  · obtain ⟨β, hβ⟩ := hx.surjective (α ◃⁻¹ a)
    dsimp only at hβ
    refine ⟨α ◃ β, ?_⟩
    dsimp only
    calc
      (α ◃ β) ◃ y = (α ◃ β) ◃ (α ◃ x) := by rw [hα]
      _ = α ◃ (β ◃ x) := self_distrib.symm
      _ = α ◃ (α ◃⁻¹ a) := by rw [hβ]
      _ = a := Rack.act_invAct_eq α a

private def autFixedSubquandle {Q : Type*} [Quandle Q] (τ : Q ≃◃ Q) : Subrack Q where
  carrier := {z : Q | τ z = z}
  act_mem' {a b} ha hb := by change τ (a ◃ b) = a ◃ b; rw [τ.map_act, ha, hb]
  invAct_mem' {a b} ha hb := by change τ (a ◃⁻¹ b) = a ◃⁻¹ b; rw [τ.map_invAct, ha, hb]

private theorem isLatin_of_pairwise_distinct_cycleLengths_aux :
    ∀ n : ℕ, ∀ (Q : Type*) [Quandle Q] [Finite Q], Nat.card Q ≤ n →
      ∀ x : Q,
        (∀ y z : Q,
          Function.minimalPeriod (Rack.act' x) y = Function.minimalPeriod (Rack.act' x) z →
            Equiv.Perm.SameCycle (Rack.act' x) y z) →
        (∀ y z : Q, y ◃ z = z → z = y) →
        IsLatin Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q _ _ hcard x hdist hfix
    have : Nonempty Q := ⟨x⟩
    rw [isLatin_iff_exists_bijective]
    let L : Q → Q := fun y ↦ y ◃ x
    let σ : Equiv.Perm Q := Rack.act' x
    have hL_comm : ∀ y : Q, L (σ y) = σ (L y) := fun y ↦ by
      change (x ◃ y) ◃ x = x ◃ (y ◃ x)
      rw [self_distrib, Quandle.fix]
    have hL_comm_inv : ∀ y : Q, L (σ⁻¹ y) = σ⁻¹ (L y) := fun y ↦
      σ.injective <| by
        change σ (L (σ⁻¹ y)) = σ (σ⁻¹ (L y))
        rw [← hL_comm]
        simp
    have hL_zpow : ∀ (i : ℤ) (y : Q), L ((σ ^ i) y) = (σ ^ i) (L y) := by
      intro i y
      induction i using Int.induction_on generalizing y with
      | zero => rfl
      | succ k hk =>
        rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk (σ y), hL_comm]
      | pred k hk =>
        rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk (σ⁻¹ y), hL_comm_inv]
    have hper : ∀ y : Q, y ∈ Function.periodicPts (⇑σ) := fun y ↦
      Function.Injective.mem_periodicPts σ.injective y
    have hper_pos : ∀ y : Q, 0 < Function.minimalPeriod (⇑σ) y := fun y ↦
      Function.minimalPeriod_pos_of_mem_periodicPts (hper y)
    have hL_dvd : ∀ y : Q, Function.minimalPeriod (⇑σ) (L y) ∣ Function.minimalPeriod (⇑σ) y :=
      fun y ↦ ((Function.isPeriodicPt_minimalPeriod (⇑σ) y).map hL_comm).minimalPeriod_dvd
    have hL_period_eq : ∀ y : Q,
        Function.minimalPeriod (⇑σ) (L y) = Function.minimalPeriod (⇑σ) y := by
      intro y
      by_contra hne
      have hlt : Function.minimalPeriod (⇑σ) (L y) < Function.minimalPeriod (⇑σ) y :=
        lt_of_le_of_ne (Nat.le_of_dvd (hper_pos y) (hL_dvd y)) hne
      let d : ℕ := Function.minimalPeriod (⇑σ) (L y)
      let τ : Q ≃◃ Q := Rack.innerAut x ^ d
      have hτ_apply : ∀ z : Q, τ z = (σ ^ d) z := fun z ↦ by
        change (Rack.innerAut x ^ d) z = (σ ^ d) z
        induction d generalizing z with
        | zero => rfl
        | succ k hk =>
          rw [pow_succ', pow_succ', ShelfEquiv.mul_apply, Equiv.Perm.mul_apply,
            Rack.innerAut_apply, hk]
          rfl
      let S : Subrack Q := autFixedSubquandle τ
      have hxS : x ∈ S := by
        change τ x = x
        simpa only [τ, ← zpow_natCast] using Quandle.zpow_innerAut_fix x (d : ℤ)
      have hLxS : L y ∈ S := by
        change τ (L y) = L y
        rw [hτ_apply]
        exact Function.isPeriodicPt_minimalPeriod (⇑σ) (L y)
      have hyNotS : y ∉ S := by
        intro hyS
        have hper_y : Function.IsPeriodicPt (⇑σ) d y := by
          change (σ ^ d) y = y
          rw [← hτ_apply]
          exact hyS
        have hdvd := hper_y.minimalPeriod_dvd
        have hle := Nat.le_of_dvd (hper_pos (L y)) hdvd
        exact absurd hlt (not_lt_of_ge hle)
      let _instFinQ : Fintype Q := Fintype.ofFinite Q
      let _instFinS : Fintype S := Fintype.ofFinite S
      have hcardS : Nat.card S < n := by
        refine lt_of_lt_of_le ?_ hcard
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
          (by simpa using hyNotS)
      have hS_latin : IsLatin S := by
        refine ih (Nat.card S) hcardS S le_rfl ⟨x, hxS⟩ ?_ ?_
        · intro a b hab
          have hσ_sub : ∀ (k : ℕ) (u : S),
              (((Rack.act' (⟨x, hxS⟩ : S) ^ k) u : S) : Q) = (σ ^ k) u.val := by
            intro k u
            induction k generalizing u with
            | zero => rfl
            | succ k hk =>
              rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
              change ((⟨x, hxS⟩ : S) ◃ (Rack.act' ⟨x, hxS⟩ ^ k) u).val = σ ((σ ^ k) u.val)
              rw [Subrack.coe_act, hk u]
              rfl
          have hper_sub : ∀ u : S,
              Function.minimalPeriod (⇑(Rack.act' (⟨x, hxS⟩ : S))) u =
                Function.minimalPeriod (⇑σ) u.val := by
            intro u
            apply dvd_antisymm
            · have hp : Function.IsPeriodicPt (⇑(Rack.act' (⟨x, hxS⟩ : S)))
                  (Function.minimalPeriod (⇑σ) u.val) u := by
                change ((Rack.act' (⟨x, hxS⟩ : S) ^ Function.minimalPeriod (⇑σ) u.val) u) = u
                apply Subtype.ext
                rw [hσ_sub]
                exact Function.isPeriodicPt_minimalPeriod (⇑σ) u.val
              exact hp.minimalPeriod_dvd
            · have hp : Function.IsPeriodicPt (⇑σ)
                  (Function.minimalPeriod (⇑(Rack.act' (⟨x, hxS⟩ : S))) u) u.val := by
                change (σ ^ Function.minimalPeriod (⇑(Rack.act' (⟨x, hxS⟩ : S))) u) u.val = u.val
                rw [← hσ_sub]
                exact congrArg Subtype.val
                  (Function.isPeriodicPt_minimalPeriod (⇑(Rack.act' (⟨x, hxS⟩ : S))) u)
              exact hp.minimalPeriod_dvd
          rw [hper_sub a, hper_sub b] at hab
          obtain ⟨i, hi⟩ := hdist a.val b.val hab
          have hmpos : 0 < Function.minimalPeriod (⇑σ) a.val := hper_pos a.val
          let k : ℕ := Int.toNat (i % (Function.minimalPeriod (⇑σ) a.val : ℤ))
          have hk_eq : (k : ℤ) = i % (Function.minimalPeriod (⇑σ) a.val : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg i (by omega))
          have hk_act : (σ ^ (k : ℤ)) a.val = (σ ^ i) a.val := by
            let m : ℤ := Function.minimalPeriod (⇑σ) a.val
            have hi_eq : m * (i / m) + (k : ℤ) = i := by
              rw [hk_eq]
              exact Int.mul_ediv_add_emod i m
            have hpow_fix : (σ ^ m) a.val = a.val := by
              change (σ ^ (Function.minimalPeriod (⇑σ) a.val : ℤ)) a.val = a.val
              rw [zpow_natCast]
              exact Function.isPeriodicPt_minimalPeriod (⇑σ) a.val
            have hzpow_fix : ∀ q : ℤ, (σ ^ (m * q)) a.val = a.val := by
              intro q
              rw [zpow_mul]
              induction q using Int.induction_on with
              | zero => simp
              | succ r hr => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hpow_fix, hr]
              | pred r hr =>
                have hinv : (σ ^ m)⁻¹ a.val = a.val := by
                  apply (σ ^ m).injective
                  change (σ ^ m) ((σ ^ m)⁻¹ a.val) = (σ ^ m) a.val
                  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hpow_fix]
                rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, hinv, hr]
            conv_rhs => rw [← hi_eq, add_comm]
            rw [zpow_add, Equiv.Perm.mul_apply, hzpow_fix (i / m)]
          refine ⟨(k : ℤ), ?_⟩
          apply Subtype.ext
          rw [zpow_natCast, hσ_sub, ← zpow_natCast, hk_act, hi]
        · intro a b hab
          exact Subtype.ext (hfix a.val b.val (congrArg Subtype.val hab))
      obtain ⟨⟨y', hy'S⟩, hy'eq⟩ := (hS_latin ⟨x, hxS⟩).surjective ⟨L y, hLxS⟩
      have hy'_act : y' ◃ x = L y := congrArg Subtype.val hy'eq
      have hτ_y' : τ y' = y' := hy'S
      have hcomm_y' : τ * Rack.innerAut y' = Rack.innerAut y' * τ := by
        have hc := Rack.conj_innerAut τ y'
        rw [hτ_y'] at hc
        exact mul_inv_eq_iff_eq_mul.mp hc
      have hconj_y' : Rack.innerAut y' * Rack.innerAut x * (Rack.innerAut y')⁻¹ =
          Rack.innerAut (L y) := by
        rw [Rack.conj_innerAut, Rack.innerAut_apply, hy'_act]
      have hpow_y' : Rack.innerAut (L y) ^ d = τ := by
        calc
          Rack.innerAut (L y) ^ d =
              (Rack.innerAut y' * Rack.innerAut x * (Rack.innerAut y')⁻¹) ^ d := by
            rw [hconj_y']
          _ = Rack.innerAut y' * τ * (Rack.innerAut y')⁻¹ := conj_pow
          _ = τ * Rack.innerAut y' * (Rack.innerAut y')⁻¹ := by rw [hcomm_y']
          _ = τ := mul_inv_cancel_right _ _
      have hconj_y : Rack.innerAut y * Rack.innerAut x * (Rack.innerAut y)⁻¹ =
          Rack.innerAut (L y) := by
        rw [Rack.conj_innerAut, Rack.innerAut_apply]
      have hcomm_y : Rack.innerAut y * τ = τ * Rack.innerAut y := by
        have h : Rack.innerAut y * τ * (Rack.innerAut y)⁻¹ = τ := by
          calc
            Rack.innerAut y * τ * (Rack.innerAut y)⁻¹ =
                (Rack.innerAut y * Rack.innerAut x * (Rack.innerAut y)⁻¹) ^ d := conj_pow.symm
            _ = Rack.innerAut (L y) ^ d := by rw [hconj_y]
            _ = τ := hpow_y'
        exact (eq_mul_inv_iff_mul_eq.mp h.symm).symm
      have hinner_eq : Rack.innerAut (τ y) = Rack.innerAut y := by
        rw [← Rack.conj_innerAut τ y, ← hcomm_y, mul_inv_cancel_right]
      have hfix_ty : τ y ◃ y = y := by
        have := DFunLike.congr_fun hinner_eq y
        simpa [Rack.innerAut_apply, Quandle.fix] using this
      exact hyNotS (hfix (τ y) y hfix_ty).symm
    have hsurj : Function.Surjective L := fun z ↦ by
      obtain ⟨i, hi⟩ := hdist (L z) z (hL_period_eq z)
      exact ⟨(σ ^ i) z, by rw [hL_zpow, hi]⟩
    exact ⟨x, Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- Sufficient condition for a finite quandle `Q` to be Latin (Lages--Lopes--Vojtěchovský /
Lopes--Singh): if for some `x : Q` the cycles of `Rack.act' x` have pairwise distinct lengths and
for every `y : Q`, `Rack.act' y` has a unique fixed point, then `Q` is Latin. -/
theorem isLatin_of_pairwise_distinct_cycleLengths_of_unique_fix
    {Q : Type*} [Quandle Q] [Finite Q] (x : Q)
    (hdist : ∀ y z : Q,
      Function.minimalPeriod (Rack.act' x) y = Function.minimalPeriod (Rack.act' x) z →
        Equiv.Perm.SameCycle (Rack.act' x) y z)
    (hfix : ∀ y z : Q, y ◃ z = z → z = y) : IsLatin Q :=
  isLatin_of_pairwise_distinct_cycleLengths_aux (Nat.card Q) Q le_rfl x hdist hfix

end Shelf
