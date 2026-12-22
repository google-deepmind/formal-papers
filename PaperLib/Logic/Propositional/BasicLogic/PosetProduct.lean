module

public import PaperLib.Logic.Propositional.BasicLogic.Specialization
public import PaperLib.Logic.Intuitionistic.Kripke
public import Mathlib.Order.CompleteLatticeIntervals

/-!
# Poset Products of BL-Algebras, Baaz Delta, and BL-Chain Separation

This module constructs the poset product `PosetProduct W A` of a family of Basic Logic algebras
`(A w)_{w ∈ W}` indexed by a preorder `(W, ≤)` — the subalgebra of the direct product consisting
of *sloping* sections `f : ∀ w, A w` satisfying `w < v → f w ≠ 0 → f v = 1` — together with the
Baaz delta operator `BLAlgebra.baazDelta` and the sloping infimum `BLAlgebra.slopingInf`.

Over any preorder `W`, `PosetProduct W A` forms a bounded distributive commutative residuated
lattice (`CommResiduatedLattice`) with pointwise lattice and monoid operations and residuation
given by `slopingInf` of pointwise residua; on `[0, 1]`-valued `t`-algebras `TAlgebra T`, this
sloping infimum coincides with the Kripke-style formula `min (f w) (sInf {baazDelta (f v) | w < v})`
in `unitInterval`. When `W` is an upward-linear partial order (for instance, a forest or a linear
order) and every fiber `A w` is totally ordered, `PosetProduct W A` satisfies prelinearity and forms
a `BLAlgebra`. When `W` is a `LinearOrder`, `PosetProduct W A` is itself a totally ordered
`BLAlgebra` (a BL-chain). Finally, we prove order-isomorphism invariance (`PosetProduct.orderCongr`)
and separate the prelinear forest/chain case from arbitrary posets (`Order.ForkPoset`) as well as
from the MV-algebra and Gödel-algebra subvarieties (`Fin 2` over `TAlgebra TNorm.lukasiewicz`).

## Main declarations

- `BLAlgebra.baazDelta`: the Baaz projection operator sending `1` to `1` and all other elements to
  `0`, with lattice/monoid homomorphism properties and `TAlgebra.val_baazDelta`.
- `BLAlgebra.IsSloping`, `BLAlgebra.slopingInf`, `BLAlgebra.slopingInf_unitInterval_eq_min_sInf`:
  the sloping condition, the sloping infimum operator, and its `[0, 1]` Kripke-infimum formula.
- `PosetProduct`: the bundled type of sloping sections `∀ w, A w`, endowed with `Lattice`,
  `BoundedOrder`, `Zero`, `CommMonoid`, `PosetProduct.resid`, and `CommResiduatedLattice`.
- `Order.IsUpwardLinear.toPosetProductBLAlgebra`, `PosetProduct.instBLAlgebra`,
  `PosetProduct.instIsTotal`: BL-algebra structure on upward-linear partial orders with total
  fibers, and canonical BL-chain structure over linear orders.
- `PosetProduct.orderIsoCongr`, `PosetProduct.orderCongr`, `PosetProduct.orderCongrConst`:
  order-isomorphism and BL-isomorphism invariance along `W ≃o W'`.
- `PosetProduct.not_prelinear_forkPoset`, `PosetProduct.not_isMVAlgebra_finTwo_lukasiewicz`,
  `PosetProduct.not_isGodelAlgebra_finTwo_lukasiewicz`: separation witnesses on `Order.ForkPoset`
  and `Fin 2`.

## References

* Andrew Lewis-Smith, *A Kripke Semantics for Hajek's BL*, arXiv:2308.04518 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

section BaazDeltaAndSloping

namespace BLAlgebra

section BaazDelta

variable {L : Type*} [BLAlgebra L]

/-- Baaz's projection operator $\Delta$ on a BL-algebra: $\Delta(1) = 1$ and $\Delta(x) = 0$ for
all $x \neq 1$. -/
@[expose]
noncomputable def baazDelta (x : L) : L :=
  by classical exact if x = 1 then 1 else 0

/-- Definitional unfolding of `BLAlgebra.baazDelta`. -/
lemma baazDelta_def (x : L) :
    baazDelta x = (by classical exact if x = 1 then 1 else 0) := rfl

/-- Baaz delta fixes the top/unit element `1`: `baazDelta 1 = 1`. -/
@[simp, grind =]
lemma baazDelta_one : baazDelta (1 : L) = 1 := by
  classical rw [baazDelta_def]; simp

/-- Baaz delta vanishes on every element `x ≠ 1`. -/
lemma baazDelta_of_ne_one {x : L} (hx : x ≠ 1) : baazDelta x = 0 := by
  classical rw [baazDelta_def]; simp [hx]

/-- In a nontrivial BL-algebra, `baazDelta x = 1` if and only if `x = 1`. -/
lemma baazDelta_eq_one_iff [Nontrivial L] {x : L} : baazDelta x = 1 ↔ x = 1 := by
  classical
  rw [baazDelta_def]
  split_ifs with hx
  · simp [hx]
  · simp [hx, zero_ne_one_of_nontrivial]

/-- In a nontrivial BL-algebra, `baazDelta x = 0` if and only if `x ≠ 1`. -/
lemma baazDelta_eq_zero_iff [Nontrivial L] {x : L} : baazDelta x = 0 ↔ x ≠ 1 := by
  classical
  rw [baazDelta_def]
  split_ifs with hx
  · simp [hx, (zero_ne_one_of_nontrivial (L := L)).symm]
  · simp [hx]

/-- In a nontrivial BL-algebra, `baazDelta 0 = 0`. -/
@[simp, grind =]
lemma baazDelta_zero [Nontrivial L] : baazDelta (0 : L) = 0 :=
  baazDelta_of_ne_one zero_ne_one_of_nontrivial

/-- Baaz delta is below its argument: `baazDelta x ≤ x`. -/
lemma baazDelta_le (x : L) : baazDelta x ≤ x := by
  classical
  rw [baazDelta_def]
  split_ifs with hx
  · subst hx; exact le_rfl
  · exact zero_le x

/-- Baaz delta is order-preserving: `x ≤ y → baazDelta x ≤ baazDelta y`. -/
lemma baazDelta_mono {x y : L} (h : x ≤ y) : baazDelta x ≤ baazDelta y := by
  classical
  rw [baazDelta_def, baazDelta_def]
  split_ifs with hx hy
  · exact le_rfl
  · subst hx; exact False.elim (hy (one_le_iff.mp h))
  · exact zero_le _
  · exact zero_le _

/-- Baaz delta is idempotent: `baazDelta (baazDelta x) = baazDelta x`. -/
@[simp, grind =]
lemma baazDelta_idem (x : L) : baazDelta (baazDelta x) = baazDelta x := by
  classical
  by_cases hx : x = 1
  · rw [hx, baazDelta_one, baazDelta_one]
  · rw [baazDelta_of_ne_one hx]
    by_cases h01 : (0 : L) = 1
    · rw [h01, baazDelta_one]
    · exact baazDelta_of_ne_one h01

/-- Baaz delta commutes with monoid multiplication:
`baazDelta (x * y) = baazDelta x * baazDelta y`. -/
lemma baazDelta_mul (x y : L) : baazDelta (x * y) = baazDelta x * baazDelta y := by
  classical
  by_cases hx : x = 1 <;> by_cases hy : y = 1
  · subst hx; subst hy; simp
  · have hxy : x * y ≠ 1 := fun h ↦ hy (mul_eq_one_iff.mp h).2
    rw [baazDelta_of_ne_one hxy, baazDelta_of_ne_one hy, mul_zero]
  · have hxy : x * y ≠ 1 := fun h ↦ hx (mul_eq_one_iff.mp h).1
    rw [baazDelta_of_ne_one hxy, baazDelta_of_ne_one hx, zero_mul]
  · have hxy : x * y ≠ 1 := fun h ↦ hx (mul_eq_one_iff.mp h).1
    rw [baazDelta_of_ne_one hxy, baazDelta_of_ne_one hx, zero_mul]

/-- Baaz delta commutes with lattice meet: `baazDelta (x ⊓ y) = baazDelta x ⊓ baazDelta y`. -/
lemma baazDelta_inf (x y : L) : baazDelta (x ⊓ y) = baazDelta x ⊓ baazDelta y := by
  classical
  by_cases hx : x = 1 <;> by_cases hy : y = 1
  · subst hx; subst hy; simp
  · have hxy : x ⊓ y ≠ 1 := fun h ↦ hy (one_le_iff.mp (h ▸ inf_le_right))
    rw [baazDelta_of_ne_one hxy, baazDelta_of_ne_one hy, zero_eq_bot, inf_bot_eq]
  · have hxy : x ⊓ y ≠ 1 := fun h ↦ hx (one_le_iff.mp (h ▸ inf_le_left))
    rw [baazDelta_of_ne_one hxy, baazDelta_of_ne_one hx, zero_eq_bot, bot_inf_eq]
  · have hxy : x ⊓ y ≠ 1 := fun h ↦ hx (one_le_iff.mp (h ▸ inf_le_left))
    rw [baazDelta_of_ne_one hxy, baazDelta_of_ne_one hx, zero_eq_bot, bot_inf_eq]

/-- In a totally ordered BL-algebra, Baaz delta commutes with lattice join:
`baazDelta (x ⊔ y) = baazDelta x ⊔ baazDelta y`. -/
lemma baazDelta_sup [Std.Total (α := L) (· ≤ ·)] (x y : L) :
    baazDelta (x ⊔ y) = baazDelta x ⊔ baazDelta y := by
  rcases total_of (· ≤ ·) x y with hxy | hyx
  · rw [sup_eq_right.mpr hxy, sup_eq_right.mpr (baazDelta_mono hxy)]
  · rw [sup_eq_left.mpr hyx, sup_eq_left.mpr (baazDelta_mono hyx)]

end BaazDelta

end BLAlgebra

namespace TAlgebra

/-- In `TAlgebra T` for a continuous triangular norm `T`, the underlying `unitInterval` value of
`BLAlgebra.baazDelta a` equals `1` if `a.val = 1` and `0` otherwise. -/
@[simp, grind =]
lemma val_baazDelta {T : TNorm}
    [Fact (Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))] (a : TAlgebra T) :
    (BLAlgebra.baazDelta a).val = (by classical exact if a.val = 1 then 1 else 0) := by
  classical
  by_cases ha : a.val = 1
  · have ha1 : a = 1 := TAlgebra.ext ha
    rw [ha1, BLAlgebra.baazDelta_one, val_one]
    simp
  · have ha1 : a ≠ 1 := fun h ↦ ha (congrArg TAlgebra.val h)
    rw [BLAlgebra.baazDelta_of_ne_one ha1, val_zero]
    simp [ha]

end TAlgebra

namespace BLAlgebra

section SlopingFunctions

variable {W : Type*} [Preorder W] {A : W → Type*} [∀ w, BLAlgebra (A w)]

/-- A section `f : ∀ w, A w` over a preorder `W` is *sloping* if whenever `w < v` and
`f w ≠ 0`, one has `f v = 1`. -/
@[expose]
def IsSloping (f : ∀ w : W, A w) : Prop :=
  ∀ ⦃w v : W⦄, w < v → f w ≠ 0 → f v = 1

/-- Definitional unfolding of `BLAlgebra.IsSloping`. -/
lemma isSloping_def (f : ∀ w : W, A w) :
    IsSloping f = (∀ ⦃w v : W⦄, w < v → f w ≠ 0 → f v = 1) := rfl

/-- Characterization of `BLAlgebra.IsSloping`. -/
lemma isSloping_iff {f : ∀ w : W, A w} :
    IsSloping f ↔ ∀ ⦃w v : W⦄, w < v → f w ≠ 0 → f v = 1 := Iff.rfl

/-- Lattice-order characterization of `BLAlgebra.IsSloping` in terms of `⊥ < f w` and `⊤`. -/
lemma isSloping_iff_bot_lt {f : ∀ w : W, A w} :
    IsSloping f ↔ ∀ ⦃w v : W⦄, w < v → ⊥ < f w → f v = ⊤ := by
  refine forall₃_congr fun w v _ ↦ ?_
  have h0 : f w ≠ 0 ↔ ⊥ < f w := by rw [zero_eq_bot, bot_lt_iff_ne_bot]
  have h1 : f v = 1 ↔ f v = ⊤ := by rw [one_eq_top]
  rw [h0, h1]

/-- Forward step of a sloping section: if `w < v` and `f w ≠ 0`, then `f v = 1`. -/
lemma IsSloping.eq_one_of_lt {f : ∀ w : W, A w} (hf : IsSloping f) {w v : W}
    (hwv : w < v) (hw : f w ≠ 0) : f v = 1 :=
  hf hwv hw

/-- Backward step of a sloping section: if `w < v` and `f v ≠ 1`, then `f w = 0`. -/
lemma IsSloping.eq_zero_of_lt_of_ne_one {f : ∀ w : W, A w} (hf : IsSloping f) {w v : W}
    (hwv : w < v) (hv : f v ≠ 1) : f w = 0 := by
  by_contra hw
  exact hv (hf hwv hw)

/-- The constant-zero section is sloping. -/
lemma IsSloping.const_zero : IsSloping (fun w : W ↦ (0 : A w)) :=
  fun _ _ _ h0 ↦ (h0 rfl).elim

/-- The constant-one section is sloping. -/
lemma IsSloping.const_one : IsSloping (fun w : W ↦ (1 : A w)) :=
  fun _ _ _ _ ↦ rfl

/-- Pointwise meet of two sloping sections is sloping. -/
lemma IsSloping.inf {f g : ∀ w : W, A w} (hf : IsSloping f) (hg : IsSloping g) :
    IsSloping (fun w ↦ f w ⊓ g w) := fun w v hwv hne ↦ by
  change f w ⊓ g w ≠ 0 at hne
  change f v ⊓ g v = 1
  have hfw : f w ≠ 0 := fun h ↦ hne (by rw [h, zero_eq_bot, bot_inf_eq])
  have hgw : g w ≠ 0 := fun h ↦ hne (by rw [h, zero_eq_bot, inf_bot_eq])
  rw [hf hwv hfw, hg hwv hgw, one_eq_top, inf_idem]

/-- Pointwise join of two sloping sections is sloping. -/
lemma IsSloping.sup {f g : ∀ w : W, A w} (hf : IsSloping f) (hg : IsSloping g) :
    IsSloping (fun w ↦ f w ⊔ g w) := fun w v hwv hne ↦ by
  change f w ⊔ g w ≠ 0 at hne
  change f v ⊔ g v = 1
  by_cases hfw : f w = 0
  · have hgw : g w ≠ 0 := fun h ↦ hne (by rw [hfw, h, zero_eq_bot, sup_idem])
    rw [hg hwv hgw, one_eq_top, sup_top_eq]
  · rw [hf hwv hfw, one_eq_top, top_sup_eq]

/-- Pointwise monoid product of two sloping sections is sloping. -/
lemma IsSloping.mul {f g : ∀ w : W, A w} (hf : IsSloping f) (hg : IsSloping g) :
    IsSloping (fun w ↦ f w * g w) := fun w v hwv hne ↦ by
  change f w * g w ≠ 0 at hne
  change f v * g v = 1
  have hfw : f w ≠ 0 := fun h ↦ hne (by rw [h, zero_mul])
  have hgw : g w ≠ 0 := fun h ↦ hne (by rw [h, mul_zero])
  rw [hf hwv hfw, hg hwv hgw, one_mul]

/-- The indicator function of a principal upset `Set.Ici p` taking values `1` on `Set.Ici p` and
`0` outside is sloping. -/
lemma IsSloping.ici {L : Type*} [BLAlgebra L] (p : W) [∀ w, Decidable (p ≤ w)] :
    IsSloping (A := fun _ ↦ L) (fun w : W ↦ if p ≤ w then (1 : L) else 0) := by
  intro w v hwv hw
  change (if p ≤ w then (1 : L) else 0) ≠ 0 at hw
  change (if p ≤ v then (1 : L) else 0) = 1
  by_cases hpv : p ≤ v
  · rw [ite_eq_left_iff]
    intro hnot
    exact (hnot hpv).elim
  · exfalso
    apply hw
    by_cases hpw : p ≤ w
    · exact (hpv (hpw.trans hwv.le)).elim
    · rw [ite_eq_right_iff]
      intro h
      exact (hpw h).elim

/-- The sloping infimum `slopingInf f` of a section `f : ∀ w, A w` agrees with `f w` whenever
`f v = 1` for all `v > w`, and drops to `0` otherwise. -/
@[expose]
noncomputable def slopingInf (f : ∀ w : W, A w) (w : W) : A w :=
  by classical exact if ∀ v, w < v → f v = 1 then f w else 0

/-- Definitional unfolding of `BLAlgebra.slopingInf`. -/
lemma slopingInf_def (f : ∀ w : W, A w) (w : W) :
    slopingInf f w = (by classical exact if ∀ v, w < v → f v = 1 then f w else 0) := rfl

/-- When `f v = 1` for all strict successors `v > w`, `slopingInf f w = f w`. -/
lemma slopingInf_of_forall {f : ∀ w : W, A w} {w : W} (h : ∀ v, w < v → f v = 1) :
    slopingInf f w = f w := by
  classical
  rw [slopingInf_def]
  split_ifs
  rfl

/-- When some strict successor `v > w` satisfies `f v ≠ 1`, `slopingInf f w = 0`. -/
lemma slopingInf_of_exists {f : ∀ w : W, A w} {w : W} (h : ∃ v, w < v ∧ f v ≠ 1) :
    slopingInf f w = 0 := by
  classical
  rw [slopingInf_def]
  rcases h with ⟨v, hwv, hv⟩
  split_ifs with hall
  · exact (hv (hall v hwv)).elim
  · rfl

/-- The sloping infimum lies below the original section: `slopingInf f w ≤ f w`. -/
lemma slopingInf_le (f : ∀ w : W, A w) (w : W) : slopingInf f w ≤ f w := by
  classical
  rw [slopingInf_def]
  split_ifs
  · exact le_rfl
  · exact zero_le (f w)

/-- For every section `f : ∀ w, A w`, `slopingInf f` is sloping. -/
theorem isSloping_slopingInf (f : ∀ w : W, A w) : IsSloping (slopingInf f) := by
  classical
  intro w v hwv hne
  by_cases hall : ∀ u, w < u → f u = 1
  · have hv1 : f v = 1 := hall v hwv
    have hallv : ∀ u, v < u → f u = 1 := fun u hvu ↦ hall u (hwv.trans hvu)
    rw [slopingInf_of_forall hallv, hv1]
  · push Not at hall
    exact (hne (slopingInf_of_exists hall)).elim

/-- Every sloping section is fixed by `slopingInf`: `slopingInf f = f`. -/
lemma IsSloping.slopingInf_eq {f : ∀ w : W, A w} (hf : IsSloping f) : slopingInf f = f := by
  classical
  funext w
  by_cases hall : ∀ v, w < v → f v = 1
  · exact slopingInf_of_forall hall
  · push Not at hall
    rcases hall with ⟨v, hwv, hv⟩
    rw [slopingInf_of_exists ⟨v, hwv, hv⟩, hf.eq_zero_of_lt_of_ne_one hwv hv]

/-- For a continuous triangular norm `T` on `[0, 1]` and any section `f : W → TAlgebra T` over a
preorder `W`, `(slopingInf f w).val` agrees with the fuzzy Kripke infimum formula
`min (f w).val (sInf ((fun v ↦ (baazDelta (f v)).val) '' {v : W | w < v}))` in `unitInterval`. -/
theorem slopingInf_unitInterval_eq_min_sInf {T : TNorm}
    [Fact (Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))]
    (f : W → TAlgebra T) (w : W) :
    (slopingInf f w).val =
      min (f w).val (sInf ((fun v ↦ (baazDelta (f v)).val) '' {v : W | w < v})) := by
  classical
  set S : Set unitInterval := (fun v ↦ (baazDelta (f v)).val) '' {v : W | w < v}
  by_cases hall : ∀ v, w < v → f v = 1
  · have hsInf : sInf S = 1 := by
      apply le_antisymm unitInterval.le_one'
      refine le_sInf fun x hx ↦ ?_
      rcases hx with ⟨v, hwv, rfl⟩
      change 1 ≤ (baazDelta (f v)).val
      rw [hall v hwv, baazDelta_one, TAlgebra.val_one]
    rw [slopingInf_of_forall hall, hsInf, min_eq_left unitInterval.le_one']
  · push Not at hall
    rcases hall with ⟨v, hwv, hv⟩
    have h0mem : (0 : unitInterval) ∈ S := by
      refine ⟨v, hwv, ?_⟩
      change (baazDelta (f v)).val = 0
      rw [baazDelta_of_ne_one hv, TAlgebra.val_zero]
    have hsInf : sInf S = 0 :=
      le_antisymm (sInf_le h0mem) unitInterval.nonneg'
    rw [slopingInf_of_exists ⟨v, hwv, hv⟩, TAlgebra.val_zero, hsInf,
      min_eq_right unitInterval.nonneg']

end SlopingFunctions

section SlopingMonotone

/-- Over a partial order `W`, every sloping function `f : W → L` into a BL-algebra is
monotone. -/
lemma IsSloping.monotone {W : Type*} [PartialOrder W] {L : Type*} [BLAlgebra L]
    {f : W → L} (hf : IsSloping f) : Monotone f := fun w v hwv ↦ by
  rcases eq_or_lt_of_le hwv with rfl | hlt
  · exact le_rfl
  · by_cases hw : f w = 0
    · rw [hw]; exact zero_le (f v)
    · rw [hf hlt hw]; exact le_one (f w)

end SlopingMonotone

end BLAlgebra

end BaazDeltaAndSloping

section PosetProductCore

/-- The poset product `PosetProduct W A` of a family of BL-algebras `(A w)_{w ∈ W}` indexed by
a preorder `(W, ≤)`: the type of sloping sections `f : ∀ w, A w` satisfying
`w < v → f w ≠ 0 → f v = 1`. -/
structure PosetProduct (W : Type*) [Preorder W] (A : W → Type*) [∀ w, BLAlgebra (A w)] where
  /-- Underlying dependent section assigning a value in `A w` to each world `w : W`. -/
  toFun : ∀ w : W, A w
  /-- Sloping invariant: nonzero values strictly propagate to `1` at strictly larger worlds. -/
  isSloping' : BLAlgebra.IsSloping toFun

namespace PosetProduct

section GeneralPreorder

variable {W : Type*} [Preorder W] {A : W → Type*} [∀ w, BLAlgebra (A w)]

/-- Underlying function of a `PosetProduct` element. -/
@[expose, coe]
def coeFn (f : PosetProduct W A) : ∀ w : W, A w := f.toFun

/-- Coercion of a `PosetProduct` element to its underlying dependent section `∀ w, A w`. -/
instance instCoeFun : CoeFun (PosetProduct W A) (fun _ ↦ ∀ w : W, A w) where
  coe := coeFn

/-- Coercion of `PosetProduct.mk f hf` equals `f`. -/
@[simp, grind =]
lemma coe_mk (f : ∀ w : W, A w) (hf : BLAlgebra.IsSloping f) :
    ((⟨f, hf⟩ : PosetProduct W A) : ∀ w : W, A w) = f := rfl

/-- Pointwise evaluation of `PosetProduct.mk f hf` at world `w` equals `f w`. -/
lemma mk_apply (f : ∀ w : W, A w) (hf : BLAlgebra.IsSloping f) (w : W) :
    (⟨f, hf⟩ : PosetProduct W A) w = f w := rfl

/-- The underlying `toFun` field agrees with the function coercion. -/
@[simp, grind =]
lemma toFun_eq_coe (f : PosetProduct W A) : f.toFun = ⇑f := rfl

/-- Pointwise extensionality for `PosetProduct`: two sloping sections are equal if and only if they
agree at every world `w : W`. -/
@[ext]
lemma ext {f g : PosetProduct W A} (h : ∀ w : W, f w = g w) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact funext h

/-- Every element of `PosetProduct W A` satisfies `BLAlgebra.IsSloping`. -/
lemma isSloping (f : PosetProduct W A) : BLAlgebra.IsSloping f := f.isSloping'

/-- Pointwise lattice structure on `PosetProduct W A`. -/
instance instLattice : Lattice (PosetProduct W A) where
  le f g := ∀ w : W, f w ≤ g w
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ w := le_trans (h₁ w) (h₂ w)
  le_antisymm _ _ h₁ h₂ := ext fun w ↦ le_antisymm (h₁ w) (h₂ w)
  sup f g := ⟨fun w ↦ f w ⊔ g w, f.isSloping.sup g.isSloping⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ hf hg w := sup_le (hf w) (hg w)
  inf f g := ⟨fun w ↦ f w ⊓ g w, f.isSloping.inf g.isSloping⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ hf hg w := le_inf (hf w) (hg w)

/-- Pointwise characterization of `≤` in `PosetProduct W A`. -/
@[grind =]
lemma le_iff {f g : PosetProduct W A} : f ≤ g ↔ ∀ w : W, f w ≤ g w := Iff.rfl

/-- Pointwise characterization of `<` in `PosetProduct W A`. -/
@[grind =]
lemma lt_iff {f g : PosetProduct W A} :
    f < g ↔ (∀ w : W, f w ≤ g w) ∧ ∃ w : W, ¬ g w ≤ f w := by
  rw [lt_iff_le_not_ge, le_iff, le_iff, not_forall]

/-- Constant-zero element `0` of `PosetProduct W A`. -/
instance instZero : Zero (PosetProduct W A) where
  zero := ⟨fun _ ↦ 0, BLAlgebra.IsSloping.const_zero⟩

/-- Bounded-order structure on `PosetProduct W A` with least element `0` and greatest element `1`.
-/
instance instBoundedOrder : BoundedOrder (PosetProduct W A) where
  top := ⟨fun _ ↦ 1, BLAlgebra.IsSloping.const_one⟩
  le_top f w := BLAlgebra.le_one (f w)
  bot := ⟨fun _ ↦ 0, BLAlgebra.IsSloping.const_zero⟩
  bot_le f w := BLAlgebra.zero_le (f w)

/-- Pointwise commutative monoid structure on `PosetProduct W A` with unit `1`. -/
instance instCommMonoid : CommMonoid (PosetProduct W A) where
  mul f g := ⟨fun w ↦ f w * g w, f.isSloping.mul g.isSloping⟩
  mul_assoc f g h := ext fun w ↦ mul_assoc (f w) (g w) (h w)
  one := ⟨fun _ ↦ 1, BLAlgebra.IsSloping.const_one⟩
  one_mul f := ext fun w ↦ one_mul (f w)
  mul_one f := ext fun w ↦ mul_one (f w)
  mul_comm f g := ext fun w ↦ mul_comm (f w) (g w)

/-- Evaluation of `0 : PosetProduct W A` at world `w` equals `0 : A w`. -/
@[simp, grind =]
lemma apply_zero (w : W) : (0 : PosetProduct W A) w = 0 := rfl

/-- Evaluation of `1 : PosetProduct W A` at world `w` equals `1 : A w`. -/
@[simp, grind =]
lemma apply_one (w : W) : (1 : PosetProduct W A) w = 1 := rfl

/-- Evaluation of `⊥ : PosetProduct W A` at world `w` equals `⊥ : A w`. -/
@[simp, grind =]
lemma apply_bot (w : W) : (⊥ : PosetProduct W A) w = ⊥ := BLAlgebra.zero_eq_bot

/-- Evaluation of `⊤ : PosetProduct W A` at world `w` equals `⊤ : A w`. -/
@[simp, grind =]
lemma apply_top (w : W) : (⊤ : PosetProduct W A) w = ⊤ := BLAlgebra.one_eq_top

/-- In `PosetProduct W A`, `⊥` equals `0`. -/
lemma bot_eq_zero : (⊥ : PosetProduct W A) = 0 := rfl

/-- In `PosetProduct W A`, `⊤` equals `1`. -/
lemma top_eq_one : (⊤ : PosetProduct W A) = 1 := rfl

/-- Evaluation of monoid multiplication `f * g` in `PosetProduct W A` is pointwise. -/
@[simp, grind =]
lemma apply_mul (f g : PosetProduct W A) (w : W) : (f * g) w = f w * g w := rfl

/-- Evaluation of lattice meet `f ⊓ g` in `PosetProduct W A` is pointwise. -/
@[simp, grind =]
lemma apply_inf (f g : PosetProduct W A) (w : W) : (f ⊓ g) w = f w ⊓ g w := rfl

/-- Evaluation of lattice join `f ⊔ g` in `PosetProduct W A` is pointwise. -/
@[simp, grind =]
lemma apply_sup (f g : PosetProduct W A) (w : W) : (f ⊔ g) w = f w ⊔ g w := rfl

/-- Residuation operation on `PosetProduct W A`, defined as the sloping infimum of the pointwise
residua `fun w ↦ BLAlgebra.resid (f w) (g w)`. -/
@[expose]
noncomputable def resid (f g : PosetProduct W A) : PosetProduct W A :=
  ⟨BLAlgebra.slopingInf (fun w ↦ BLAlgebra.resid (f w) (g w)),
    BLAlgebra.isSloping_slopingInf _⟩

/-- Definitional unfolding of `PosetProduct.resid`. -/
lemma resid_def (f g : PosetProduct W A) :
    resid f g = ⟨BLAlgebra.slopingInf (fun w ↦ BLAlgebra.resid (f w) (g w)),
      BLAlgebra.isSloping_slopingInf _⟩ := rfl

/-- Underlying section of `PosetProduct.resid f g` equals `BLAlgebra.slopingInf` of pointwise
residua. -/
lemma resid_eq_slopingInf (f g : PosetProduct W A) :
    ⇑(resid f g) = BLAlgebra.slopingInf (fun w ↦ BLAlgebra.resid (f w) (g w)) := rfl

/-- Evaluation of `PosetProduct.resid f g` at world `w`. -/
@[simp, grind =]
lemma resid_apply (f g : PosetProduct W A) (w : W) :
    resid f g w = BLAlgebra.slopingInf (fun v ↦ BLAlgebra.resid (f v) (g v)) w := rfl

/-- When `f v ≤ g v` (equivalently, `BLAlgebra.resid (f v) (g v) = 1`) for all `v > w`,
`resid f g w = BLAlgebra.resid (f w) (g w)`. -/
lemma resid_apply_of_forall {f g : PosetProduct W A} {w : W}
    (h : ∀ v, w < v → BLAlgebra.resid (f v) (g v) = 1) :
    resid f g w = BLAlgebra.resid (f w) (g w) :=
  BLAlgebra.slopingInf_of_forall h

/-- When `f v ≰ g v` (equivalently, `BLAlgebra.resid (f v) (g v) ≠ 1`) for some `v > w`,
`resid f g w = 0`. -/
lemma resid_apply_of_exists {f g : PosetProduct W A} {w : W}
    (h : ∃ v, w < v ∧ BLAlgebra.resid (f v) (g v) ≠ 1) :
    resid f g w = 0 :=
  BLAlgebra.slopingInf_of_exists h

/-- Residuation adjunction in `PosetProduct W A`: `c ≤ resid a b ↔ c * a ≤ b`. -/
theorem le_resid_iff (a b c : PosetProduct W A) : c ≤ resid a b ↔ c * a ≤ b := by
  constructor
  · intro h w
    have hw : c w ≤ BLAlgebra.resid (a w) (b w) :=
      (h w).trans (BLAlgebra.slopingInf_le (fun v ↦ BLAlgebra.resid (a v) (b v)) w)
    exact (BLAlgebra.le_resid_iff (a w) (b w) (c w)).mp hw
  · intro h w
    by_cases hall : ∀ v, w < v → BLAlgebra.resid (a v) (b v) = 1
    · rw [resid_apply_of_forall hall, BLAlgebra.le_resid_iff]
      exact h w
    · push Not at hall
      rcases hall with ⟨v, hwv, hv⟩
      rw [resid_apply_of_exists ⟨v, hwv, hv⟩]
      by_cases hcw : c w = 0
      · rw [hcw]
      · have hcv : c v = 1 := c.isSloping hwv hcw
        have hcv_le : c v ≤ BLAlgebra.resid (a v) (b v) :=
          (BLAlgebra.le_resid_iff (a v) (b v) (c v)).mpr (h v)
        rw [hcv, BLAlgebra.one_le_iff] at hcv_le
        exact (hv hcv_le).elim

/-- Divisibility identity in `PosetProduct W A`: `a ⊓ b = a * resid a b`. -/
theorem inf_eq_mul_resid (a b : PosetProduct W A) : a ⊓ b = a * resid a b := by
  ext w
  rw [apply_inf, apply_mul]
  by_cases hall : ∀ v, w < v → BLAlgebra.resid (a v) (b v) = 1
  · rw [resid_apply_of_forall hall, ← BLAlgebra.inf_eq_mul_resid]
  · push Not at hall
    rcases hall with ⟨v, hwv, hv⟩
    have hbv : b v ≠ 1 := fun hbv1 ↦ by
      apply hv
      rw [BLAlgebra.resid_eq_one_iff, hbv1]
      exact BLAlgebra.le_one (a v)
    have hbw : b w = 0 := b.isSloping.eq_zero_of_lt_of_ne_one hwv hbv
    rw [resid_apply_of_exists ⟨v, hwv, hv⟩, BLAlgebra.mul_zero, hbw, BLAlgebra.zero_eq_bot,
      inf_bot_eq]

/-- Over any preorder `W`, `PosetProduct W A` is a commutative residuated lattice with Heyting
implication `PosetProduct.resid`, sharing its `Lattice` and `CommMonoid` instances definitionally.
-/
noncomputable instance instCommResiduatedLattice :
    CommResiduatedLattice (PosetProduct W A) where
  himp := resid
  mul_le_iff_le_himp {a b c} := by rw [mul_comm, ← le_resid_iff]

/-- In `CommResiduatedLattice (PosetProduct W A)`, `a ⇨ b` agrees with `PosetProduct.resid a b`.
-/
lemma himp_eq_resid (a b : PosetProduct W A) : (a ⇨ b) = resid a b := rfl

/-- Pointwise evaluation of `a ⇨ b` in `CommResiduatedLattice (PosetProduct W A)`. -/
@[simp, grind =]
lemma himp_apply (a b : PosetProduct W A) (w : W) :
    (a ⇨ b) w = BLAlgebra.slopingInf (fun v ↦ BLAlgebra.resid (a v) (b v)) w := rfl

/-- `PosetProduct W A` is nontrivial if and only if at least one fiber `A w` is nontrivial. -/
theorem nontrivial_iff : Nontrivial (PosetProduct W A) ↔ ∃ w : W, Nontrivial (A w) := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · obtain ⟨f, g, hfg⟩ := exists_pair_ne (PosetProduct W A)
    have hne : ∃ w : W, f w ≠ g w := by
      by_contra hall
      push Not at hall
      exact hfg (ext hall)
    rcases hne with ⟨w, hfw⟩
    exact ⟨w, ⟨⟨f w, g w, hfw⟩⟩⟩
  · refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
    exact @BLAlgebra.zero_ne_one_of_nontrivial (A w) _ hw
      (congrArg (fun x : PosetProduct W A ↦ x w) h01)

/-- `PosetProduct W A` is nontrivial whenever some fiber `A w` is nontrivial. -/
theorem nontrivial_of_exists (h : ∃ w : W, Nontrivial (A w)) : Nontrivial (PosetProduct W A) :=
  nontrivial_iff.mpr h

/-- If the base preorder `W` is nonempty and every fiber `A w` is nontrivial, then
`PosetProduct W A` is nontrivial. -/
instance instNontrivial [Nonempty W] [∀ w, Nontrivial (A w)] :
    Nontrivial (PosetProduct W A) :=
  nontrivial_of_exists (let ⟨w⟩ := ‹Nonempty W›; ⟨w, inferInstance⟩)

end GeneralPreorder

end PosetProduct

end PosetProductCore

section ForestAndLinearOrderBLAlgebra

open BLAlgebra

/-- On an upward-linear partial order `W` with totally ordered BL-algebra fibers `A w`, the
poset product satisfies prelinearity: `PosetProduct.resid f g ⊔ PosetProduct.resid g f = 1`. -/
theorem Order.IsUpwardLinear.posetProduct_resid_sup_resid
    {W : Type*} [PartialOrder W] {A : W → Type*} [∀ w, BLAlgebra (A w)]
    [∀ w, Std.Total (α := A w) (· ≤ ·)] (hlin : Order.IsUpwardLinear W)
    (f g : PosetProduct W A) :
    PosetProduct.resid f g ⊔ PosetProduct.resid g f = 1 := by
  ext w
  rw [PosetProduct.apply_sup, PosetProduct.apply_one]
  by_cases hfg : ∀ v, w < v → (f v ↠ g v) = 1
  · by_cases hgf : ∀ v, w < v → (g v ↠ f v) = 1
    · rw [PosetProduct.resid_apply_of_forall hfg, PosetProduct.resid_apply_of_forall hgf,
        resid_sup_resid]
    · push Not at hgf
      rcases hgf with ⟨v, hwv, hgv⟩
      have hfv1 : f v ≠ 1 := fun h1 ↦ hgv (resid_eq_one_iff.mpr (h1 ▸ le_one (g v)))
      have hfw0 : f w = 0 := f.isSloping.eq_zero_of_lt_of_ne_one hwv hfv1
      rw [PosetProduct.resid_apply_of_forall hfg, hfw0, zero_resid, one_eq_top, top_sup_eq]
  · push Not at hfg
    rcases hfg with ⟨u, hwu, hfu⟩
    by_cases hgf : ∀ v, w < v → (g v ↠ f v) = 1
    · have hgu1 : g u ≠ 1 := fun h1 ↦ hfu (resid_eq_one_iff.mpr (h1 ▸ le_one (f u)))
      have hgw0 : g w = 0 := g.isSloping.eq_zero_of_lt_of_ne_one hwu hgu1
      rw [PosetProduct.resid_apply_of_forall hgf, hgw0, zero_resid, one_eq_top, sup_top_eq]
    · push Not at hgf
      rcases hgf with ⟨v, hwv, hgv⟩
      have hnfg : ¬ (f u ≤ g u) := fun h ↦ hfu (resid_eq_one_iff.mpr h)
      have hngf : ¬ (g v ≤ f v) := fun h ↦ hgv (resid_eq_one_iff.mpr h)
      rcases hlin hwu.le hwv.le with huv | hvu
      · rcases eq_or_lt_of_le huv with rfl | hultv
        · exact ((total_of (· ≤ ·) (f u) (g u)).elim hnfg hngf).elim
        · have hfu0 : f u ≠ 0 := fun h0 ↦ hnfg (h0 ▸ zero_le (g u))
          have hfv1 : f v = 1 := f.isSloping hultv hfu0
          exact (hngf (hfv1 ▸ le_one (g v))).elim
      · rcases eq_or_lt_of_le hvu with rfl | hvltu
        · exact ((total_of (· ≤ ·) (f v) (g v)).elim hnfg hngf).elim
        · have hgv0 : g v ≠ 0 := fun h0 ↦ hngf (h0 ▸ zero_le (f v))
          have hgu1 : g u = 1 := g.isSloping hvltu hgv0
          exact (hnfg (hgu1 ▸ le_one (f u))).elim

/-- On an upward-linear partial order `W` with totally ordered BL-algebra fibers `A w`, the poset
product carries a `BLAlgebra` structure extending its `Lattice`, `BoundedOrder`, `Zero`, and
`CommMonoid` instances with `resid := PosetProduct.resid`. -/
@[expose, instance_reducible]
noncomputable def Order.IsUpwardLinear.toPosetProductBLAlgebra
    {W : Type*} [PartialOrder W] {A : W → Type*} [∀ w, BLAlgebra (A w)]
    [∀ w, Std.Total (α := A w) (· ≤ ·)] (hlin : Order.IsUpwardLinear W) :
    BLAlgebra (PosetProduct W A) where
  zero_eq_bot := rfl
  one_eq_top := rfl
  resid := PosetProduct.resid
  le_resid_iff := PosetProduct.le_resid_iff
  inf_eq_mul_resid := PosetProduct.inf_eq_mul_resid
  resid_sup_resid := Order.IsUpwardLinear.posetProduct_resid_sup_resid hlin

end ForestAndLinearOrderBLAlgebra

namespace TAlgebra

/-- Every `t`-algebra `TAlgebra T` on `[0, 1]` is totally ordered under `a.val ≤ b.val`. -/
instance instIsTotal {T : TNorm} : Std.Total (α := TAlgebra T) (· ≤ ·) :=
  ⟨fun a b ↦ le_total a.val b.val⟩

end TAlgebra

namespace PosetProduct

section LinearOrderBLChain

variable {W : Type*} [LinearOrder W] {A : W → Type*} [∀ w, BLAlgebra (A w)]
  [∀ w, Std.Total (α := A w) (· ≤ ·)]

/-- Over a linear order `W` with totally ordered BL-algebra fibers `A w`, `PosetProduct W A` is a
BL-algebra with residuation given by `PosetProduct.resid`. -/
noncomputable instance instBLAlgebra : BLAlgebra (PosetProduct W A) :=
  Order.IsUpwardLinear.toPosetProductBLAlgebra (Order.isUpwardLinear_of_linearOrder (L := W))

/-- Over a linear order `W` with totally ordered BL-algebra fibers `A w`, `PosetProduct W A` is
totally ordered, making it a BL-chain. -/
instance instIsTotal : Std.Total (α := PosetProduct W A) (· ≤ ·) := ⟨fun f g ↦ by
  by_cases hfg : f ≤ g
  · exact Or.inl hfg
  · right
    rw [le_iff] at hfg ⊢
    push Not at hfg
    rcases hfg with ⟨w, hw⟩
    have hgw : g w < f w := ((total_of (· ≤ ·) (f w) (g w)).resolve_left hw).lt_of_not_ge hw
    intro v
    rcases lt_trichotomy v w with hvw | rfl | hwv
    · have hgw1 : g w ≠ 1 := fun h1 ↦ hgw.not_ge (h1 ▸ BLAlgebra.le_one (f w))
      rw [g.isSloping.eq_zero_of_lt_of_ne_one hvw hgw1]
      exact BLAlgebra.zero_le (f v)
    · exact hgw.le
    · have hfw0 : f w ≠ 0 := fun h0 ↦ (BLAlgebra.zero_le (g w)).not_gt (h0 ▸ hgw)
      rw [f.isSloping hwv hfw0]
      exact BLAlgebra.le_one (g v)⟩

/-- In `BLAlgebra (PosetProduct W A)` over a linear order `W`, `BLAlgebra.resid` agrees with
`PosetProduct.resid`. -/
lemma blResid_eq_resid (f g : PosetProduct W A) : BLAlgebra.resid f g = resid f g := rfl

/-- Evaluation of `BLAlgebra.resid f g` in `PosetProduct W A` over a linear order `W`. -/
@[simp, grind =]
lemma blResid_apply (f g : PosetProduct W A) (w : W) :
    BLAlgebra.resid f g w =
      BLAlgebra.slopingInf (fun v ↦ BLAlgebra.resid (f v) (g v)) w := rfl

/-- Evaluation of residual negation `BLAlgebra.neg f` in `PosetProduct W A` over a linear order
`W`. -/
@[simp, grind =]
lemma neg_apply (f : PosetProduct W A) (w : W) :
    BLAlgebra.neg f w = BLAlgebra.slopingInf (fun v ↦ BLAlgebra.neg (f v)) w := rfl

/-- When `f v = 0` for all `v > w`, `(BLAlgebra.neg f) w = BLAlgebra.neg (f w)`. -/
lemma neg_apply_of_forall {f : PosetProduct W A} {w : W} (h : ∀ v, w < v → f v = 0) :
    BLAlgebra.neg f w = BLAlgebra.neg (f w) := by
  rw [neg_apply]
  exact BLAlgebra.slopingInf_of_forall fun v hwv ↦ by rw [h v hwv, BLAlgebra.neg_zero]

/-- When `f v ≠ 0` for some `v > w`, `(BLAlgebra.neg f) w = 0`. -/
lemma neg_apply_of_exists {f : PosetProduct W A} {w : W} (h : ∃ v, w < v ∧ f v ≠ 0) :
    BLAlgebra.neg f w = 0 := by
  rw [neg_apply]
  rcases h with ⟨v, hwv, hv⟩
  refine BLAlgebra.slopingInf_of_exists ⟨v, hwv, fun hneg ↦ hv ?_⟩
  rw [BLAlgebra.neg_def, BLAlgebra.resid_eq_one_iff, BLAlgebra.le_zero_iff] at hneg
  exact hneg

end LinearOrderBLChain

section OrderCongruence

private lemma eq_rec_le_iff_transport {W' : Type*} {A : W' → Type*} [∀ w', Preorder (A w')]
    {a b : W'} (h : a = b) (x y : A a) :
    (h ▸ x) ≤ (h ▸ y) ↔ x ≤ y := by
  subst h; rfl

private lemma eq_rec_zero {W' : Type*} {A : W' → Type*} [∀ w', BLAlgebra (A w')]
    {a b : W'} (h : a = b) : (h ▸ (0 : A a)) = (0 : A b) := by
  subst h; rfl

private lemma eq_rec_one {W' : Type*} {A : W' → Type*} [∀ w', BLAlgebra (A w')]
    {a b : W'} (h : a = b) : (h ▸ (1 : A a)) = (1 : A b) := by
  subst h; rfl

private lemma eq_rec_mul {W' : Type*} {A : W' → Type*} [∀ w', BLAlgebra (A w')]
    {a b : W'} (h : a = b) (x y : A a) :
    (h ▸ (x * y)) = (h ▸ x) * (h ▸ y) := by
  subst h; rfl

private lemma eq_rec_resid {W' : Type*} {A : W' → Type*} [∀ w', BLAlgebra (A w')]
    {a b : W'} (h : a = b) (x y : A a) :
    (h ▸ BLAlgebra.resid x y) = BLAlgebra.resid (h ▸ x) (h ▸ y) := by
  subst h; rfl

private lemma eq_rec_apply_symm {W W' : Type*} [LE W] [LE W'] (e : W ≃o W') (A : W' → Type*)
    (f : ∀ w : W, A (e w)) (w : W) :
    (e.apply_symm_apply (e w) ▸ f (e.symm (e w))) = f w := by
  have hu : e.symm (e w) = w := e.symm_apply_apply w
  generalize e.apply_symm_apply (e w) = he
  revert he
  rw [hu]
  intro he
  rfl

private lemma eq_rec_eval {W' : Type*} (A : W' → Type*) (g : ∀ w' : W', A w')
    {v w' : W'} (hv : v = w') :
    (hv ▸ g v) = g w' := by
  subst hv; rfl

/-- Order isomorphism `PosetProduct W (fun w ↦ A (e w)) ≃o PosetProduct W' A` induced by an
order isomorphism `e : W ≃o W'` of base preorders. -/
@[expose]
def orderIsoCongr {W W' : Type*} [Preorder W] [Preorder W']
    (A : W' → Type*) [∀ w', BLAlgebra (A w')] (e : W ≃o W') :
    PosetProduct W (fun w ↦ A (e w)) ≃o PosetProduct W' A where
  toFun f := ⟨fun w' ↦ e.apply_symm_apply w' ▸ f (e.symm w'), by
    intro w' v' hwv' hne
    change (e.apply_symm_apply w' ▸ f (e.symm w')) ≠ 0 at hne
    change (e.apply_symm_apply v' ▸ f (e.symm v')) = 1
    have hlt : e.symm w' < e.symm v' := e.symm.lt_iff_lt.mpr hwv'
    have hne' : f (e.symm w') ≠ 0 := fun h0 ↦ hne (by
      rw [h0, eq_rec_zero (e.apply_symm_apply w')])
    rw [f.isSloping hlt hne', eq_rec_one (e.apply_symm_apply v')]⟩
  invFun g := ⟨fun w ↦ g (e w), by
    intro _ _ hwv hne
    exact g.isSloping (e.lt_iff_lt.mpr hwv) hne⟩
  left_inv f := by
    refine ext fun w ↦ ?_
    exact eq_rec_apply_symm e A f w
  right_inv g := by
    refine ext fun w' ↦ ?_
    exact eq_rec_eval A g (e.apply_symm_apply w')
  map_rel_iff' {f g} := by
    refine ⟨fun h w ↦ ?_, fun h w' ↦ ?_⟩
    · have hw := h (e w)
      change (e.apply_symm_apply (e w) ▸ f (e.symm (e w))) ≤
        (e.apply_symm_apply (e w) ▸ g (e.symm (e w))) at hw
      rwa [eq_rec_apply_symm e A f w, eq_rec_apply_symm e A g w] at hw
    · exact (eq_rec_le_iff_transport (e.apply_symm_apply w') _ _).mpr (h (e.symm w'))

/-- Evaluation of `PosetProduct.orderIsoCongr A e` at `w' : W'`. -/
@[simp, grind =]
lemma orderIsoCongr_apply {W W' : Type*} [Preorder W] [Preorder W']
    {A : W' → Type*} [∀ w', BLAlgebra (A w')] (e : W ≃o W')
    (f : PosetProduct W (fun w ↦ A (e w))) (w' : W') :
    orderIsoCongr A e f w' = (e.apply_symm_apply w' ▸ f (e.symm w')) := rfl

/-- Evaluation of `PosetProduct.orderIsoCongr A e` at `e w` simplifies directly to `f w`. -/
@[grind =]
lemma orderIsoCongr_apply_apply {W W' : Type*} [Preorder W] [Preorder W']
    {A : W' → Type*} [∀ w', BLAlgebra (A w')] (e : W ≃o W')
    (f : PosetProduct W (fun w ↦ A (e w))) (w : W) :
    orderIsoCongr A e f (e w) = f w :=
  eq_rec_apply_symm e A f w

/-- Evaluation of the inverse `(PosetProduct.orderIsoCongr A e).symm` at `w : W`. -/
@[simp, grind =]
lemma orderIsoCongr_symm_apply {W W' : Type*} [Preorder W] [Preorder W']
    {A : W' → Type*} [∀ w', BLAlgebra (A w')] (e : W ≃o W')
    (g : PosetProduct W' A) (w : W) :
    (orderIsoCongr A e).symm g w = g (e w) := rfl

/-- BL-algebra isomorphism `BLEquiv (PosetProduct W (fun w ↦ A (e w))) (PosetProduct W' A)`
induced by an order isomorphism `e : W ≃o W'` between linear orders with totally ordered fibers. -/
@[expose]
noncomputable def orderCongr {W W' : Type*} [LinearOrder W] [LinearOrder W']
    (A : W' → Type*) [∀ w', BLAlgebra (A w')] [∀ w', Std.Total (α := A w') (· ≤ ·)]
    (e : W ≃o W') :
    BLEquiv (PosetProduct W (fun w ↦ A (e w))) (PosetProduct W' A) where
  toEquiv := (orderIsoCongr A e).toEquiv
  map_zero' := by
    refine ext fun w' ↦ ?_
    change (e.apply_symm_apply w' ▸ (0 : A (e (e.symm w')))) = 0
    exact eq_rec_zero (e.apply_symm_apply w')
  map_mul' f g := by
    refine ext fun w' ↦ ?_
    change (e.apply_symm_apply w' ▸ (f (e.symm w') * g (e.symm w'))) =
      (e.apply_symm_apply w' ▸ f (e.symm w')) * (e.apply_symm_apply w' ▸ g (e.symm w'))
    exact eq_rec_mul (e.apply_symm_apply w') _ _
  map_resid' f g := by
    refine ext fun w' ↦ ?_
    change (e.apply_symm_apply w' ▸ BLAlgebra.resid f g (e.symm w')) =
      BLAlgebra.resid (orderIsoCongr A e f) (orderIsoCongr A e g) w'
    have hiff :
        (∀ v : W, e.symm w' < v → BLAlgebra.resid (f v) (g v) = 1) ↔
        (∀ v' : W', w' < v' →
          BLAlgebra.resid (orderIsoCongr A e f v') (orderIsoCongr A e g v') = 1) := by
      constructor
      · intro h v' hwv'
        have hlt : e.symm w' < e.symm v' := e.symm.lt_iff_lt.mpr hwv'
        have hv1 : BLAlgebra.resid (f (e.symm v')) (g (e.symm v')) = 1 := h (e.symm v') hlt
        rw [orderIsoCongr_apply, orderIsoCongr_apply,
          ← eq_rec_resid (e.apply_symm_apply v'), hv1, eq_rec_one]
      · intro h v hwv
        have hlt : w' < e v := by simpa only [e.apply_symm_apply] using e.lt_iff_lt.mpr hwv
        have hv1 := h (e v) hlt
        simpa only [orderIsoCongr_apply_apply] using hv1
    by_cases hall : ∀ v : W, e.symm w' < v → BLAlgebra.resid (f v) (g v) = 1
    · have hall' : ∀ v' : W', w' < v' →
          BLAlgebra.resid (orderIsoCongr A e f v') (orderIsoCongr A e g v') = 1 :=
        hiff.mp hall
      rw [blResid_apply, BLAlgebra.slopingInf_of_forall hall,
        blResid_apply, BLAlgebra.slopingInf_of_forall hall',
        orderIsoCongr_apply, orderIsoCongr_apply, eq_rec_resid (e.apply_symm_apply w')]
    · have hall' : ¬ (∀ v' : W', w' < v' →
          BLAlgebra.resid (orderIsoCongr A e f v') (orderIsoCongr A e g v') = 1) :=
        fun h ↦ hall (hiff.mpr h)
      push Not at hall hall'
      rw [blResid_apply, BLAlgebra.slopingInf_of_exists hall,
        blResid_apply, BLAlgebra.slopingInf_of_exists hall', eq_rec_zero (e.apply_symm_apply w')]

/-- Evaluation of `PosetProduct.orderCongr A e` at `w' : W'`. -/
@[simp, grind =]
lemma orderCongr_apply {W W' : Type*} [LinearOrder W] [LinearOrder W']
    {A : W' → Type*} [∀ w', BLAlgebra (A w')] [∀ w', Std.Total (α := A w') (· ≤ ·)]
    (e : W ≃o W') (f : PosetProduct W (fun w ↦ A (e w))) (w' : W') :
    orderCongr A e f w' = (e.apply_symm_apply w' ▸ f (e.symm w')) := rfl

/-- Evaluation of `PosetProduct.orderCongr A e` at `e w` equals `f w`. -/
@[grind =]
lemma orderCongr_apply_apply {W W' : Type*} [LinearOrder W] [LinearOrder W']
    {A : W' → Type*} [∀ w', BLAlgebra (A w')] [∀ w', Std.Total (α := A w') (· ≤ ·)]
    (e : W ≃o W') (f : PosetProduct W (fun w ↦ A (e w))) (w : W) :
    orderCongr A e f (e w) = f w :=
  eq_rec_apply_symm e A f w

/-- Evaluation of the inverse `(PosetProduct.orderCongr A e).symm` at `w : W`. -/
@[simp, grind =]
lemma orderCongr_symm_apply {W W' : Type*} [LinearOrder W] [LinearOrder W']
    {A : W' → Type*} [∀ w', BLAlgebra (A w')] [∀ w', Std.Total (α := A w') (· ≤ ·)]
    (e : W ≃o W') (g : PosetProduct W' A) (w : W) :
    (orderCongr A e).symm g w = g (e w) := rfl

/-- Constant-fiber specialization of `PosetProduct.orderCongr` yielding a BL-algebra isomorphism
between `PosetProduct W (fun _ ↦ L)` and `PosetProduct W' (fun _ ↦ L)`. -/
@[expose]
noncomputable def orderCongrConst {W W' : Type*} [LinearOrder W] [LinearOrder W']
    (L : Type*) [BLAlgebra L] [Std.Total (α := L) (· ≤ ·)] (e : W ≃o W') :
    BLEquiv (PosetProduct W (fun _ ↦ L)) (PosetProduct W' (fun _ ↦ L)) :=
  orderCongr (fun _ ↦ L) e

/-- Definitional unfolding of `PosetProduct.orderCongrConst`. -/
lemma orderCongrConst_def {W W' : Type*} [LinearOrder W] [LinearOrder W']
    (L : Type*) [BLAlgebra L] [Std.Total (α := L) (· ≤ ·)] (e : W ≃o W') :
    orderCongrConst L e = orderCongr (fun _ ↦ L) e := rfl

private lemma eq_rec_const {W' L : Type*} {v w' : W'} (h : v = w') (x : L) :
    (@Eq.ndrec W' v (fun _ ↦ L) x w' h) = x := by
  subst h; rfl

/-- Evaluation of `PosetProduct.orderCongrConst L e` at `w' : W'`. -/
@[simp, grind =]
lemma orderCongrConst_apply {W W' : Type*} [LinearOrder W] [LinearOrder W']
    {L : Type*} [BLAlgebra L] [Std.Total (α := L) (· ≤ ·)]
    (e : W ≃o W') (f : PosetProduct W (fun _ ↦ L)) (w' : W') :
    orderCongrConst L e f w' = f (e.symm w') := by
  rw [orderCongrConst_def, orderCongr_apply]
  exact eq_rec_const (e.apply_symm_apply w') (f (e.symm w'))

/-- Evaluation of the inverse `(PosetProduct.orderCongrConst L e).symm` at `w : W`. -/
@[simp, grind =]
lemma orderCongrConst_symm_apply {W W' : Type*} [LinearOrder W] [LinearOrder W']
    {L : Type*} [BLAlgebra L] [Std.Total (α := L) (· ≤ ·)]
    (e : W ≃o W') (g : PosetProduct W' (fun _ ↦ L)) (w : W) :
    (orderCongrConst L e).symm g w = g (e w) := rfl

end OrderCongruence

section SeparationWitnesses

/-- On the three-world fork poset `Order.ForkPoset`, for any nontrivial BL-algebra `L`, the poset
product `PosetProduct Order.ForkPoset (fun _ ↦ L)` fails prelinearity for `PosetProduct.resid`. -/
theorem not_prelinear_forkPoset_of_nontrivial {L : Type*} [BLAlgebra L] [Nontrivial L] :
    ∃ f g : PosetProduct Order.ForkPoset (fun _ ↦ L),
      PosetProduct.resid f g ⊔ PosetProduct.resid g f ≠ 1 := by
  classical
  let f : PosetProduct Order.ForkPoset (fun _ ↦ L) :=
    ⟨fun w ↦ if Order.ForkPoset.left ≤ w then 1 else 0,
      BLAlgebra.IsSloping.ici Order.ForkPoset.left⟩
  let g : PosetProduct Order.ForkPoset (fun _ ↦ L) :=
    ⟨fun w ↦ if Order.ForkPoset.right ≤ w then 1 else 0,
      BLAlgebra.IsSloping.ici Order.ForkPoset.right⟩
  refine ⟨f, g, fun h1 ↦ ?_⟩
  have hroot := congrArg (fun x : PosetProduct Order.ForkPoset (fun _ ↦ L) ↦ x Order.ForkPoset.root)
    h1
  have hlt_l : Order.ForkPoset.root < Order.ForkPoset.left := WithBot.bot_lt_coe _
  have hlt_r : Order.ForkPoset.root < Order.ForkPoset.right := WithBot.bot_lt_coe _
  have hfl : f Order.ForkPoset.left = 1 := by
    change (if Order.ForkPoset.left ≤ Order.ForkPoset.left then (1 : L) else 0) = 1
    split_ifs with h
    · rfl
    · exact (h le_rfl).elim
  have hgl : g Order.ForkPoset.left = 0 := by
    change (if Order.ForkPoset.right ≤ Order.ForkPoset.left then (1 : L) else 0) = 0
    split_ifs with h
    · exact (Order.ForkPoset.not_right_le_left h).elim
    · rfl
  have hgr : g Order.ForkPoset.right = 1 := by
    change (if Order.ForkPoset.right ≤ Order.ForkPoset.right then (1 : L) else 0) = 1
    split_ifs with h
    · rfl
    · exact (h le_rfl).elim
  have hfr : f Order.ForkPoset.right = 0 := by
    change (if Order.ForkPoset.left ≤ Order.ForkPoset.right then (1 : L) else 0) = 0
    split_ifs with h
    · exact (Order.ForkPoset.not_left_le_right h).elim
    · rfl
  have hrfg : PosetProduct.resid f g Order.ForkPoset.root = 0 := by
    refine PosetProduct.resid_apply_of_exists ⟨Order.ForkPoset.left, hlt_l, ?_⟩
    rw [hfl, hgl, BLAlgebra.one_resid]
    exact BLAlgebra.zero_ne_one_of_nontrivial
  have hrgf : PosetProduct.resid g f Order.ForkPoset.root = 0 := by
    refine PosetProduct.resid_apply_of_exists ⟨Order.ForkPoset.right, hlt_r, ?_⟩
    rw [hgr, hfr, BLAlgebra.one_resid]
    exact BLAlgebra.zero_ne_one_of_nontrivial
  rw [apply_sup, apply_one, hrfg, hrgf, BLAlgebra.zero_eq_bot, sup_idem,
    ← BLAlgebra.zero_eq_bot] at hroot
  exact BLAlgebra.zero_ne_one_of_nontrivial hroot

/-- On the three-world fork poset `Order.ForkPoset`, the poset product over
`TAlgebra TNorm.lukasiewicz` fails prelinearity for `PosetProduct.resid`. -/
theorem not_prelinear_forkPoset :
    ∃ f g : PosetProduct Order.ForkPoset (fun _ ↦ TAlgebra TNorm.lukasiewicz),
      PosetProduct.resid f g ⊔ PosetProduct.resid g f ≠ 1 :=
  not_prelinear_forkPoset_of_nontrivial

/-- On the three-world fork poset `Order.ForkPoset`, the poset product over `Bool` fails
prelinearity for `PosetProduct.resid`. -/
theorem not_prelinear_forkPoset_bool :
    ∃ f g : PosetProduct Order.ForkPoset (fun _ ↦ Bool),
      PosetProduct.resid f g ⊔ PosetProduct.resid g f ≠ 1 :=
  not_prelinear_forkPoset_of_nontrivial

/-- The two-point poset product BL-chain `PosetProduct (Fin 2) (fun _ ↦ TAlgebra TNorm.lukasiewicz)`
is not an MV-algebra (`neg (neg f) = 1 ≠ f` for `f 0 = 0, f 1 = 1`). -/
theorem not_isMVAlgebra_finTwo_lukasiewicz :
    ¬ BLAlgebra.IsMVAlgebra (PosetProduct (Fin 2) (fun _ ↦ TAlgebra TNorm.lukasiewicz)) := by
  classical
  intro hMV
  let fFun : Fin 2 → TAlgebra TNorm.lukasiewicz := fun i ↦ if i = 0 then 0 else 1
  have hfSloping : BLAlgebra.IsSloping fFun := by
    intro i j hij hi0
    by_cases hi : i = 0
    · subst hi; exact (hi0 (by simp [fFun])).elim
    · have hi1 : i = 1 :=
        Fin.ext (by have := i.isLt; have h0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); omega)
      subst hi1; exfalso; have hj1 : 1 < j.val := hij; have hj2 : j.val < 2 := j.isLt; omega
  let f : PosetProduct (Fin 2) (fun _ ↦ TAlgebra TNorm.lukasiewicz) := ⟨fFun, hfSloping⟩
  have hf0 : f 0 = 0 := by simp [f, fFun]
  have hf1 : f 1 = 1 := by simp [f, fFun]
  have hnegf : BLAlgebra.neg f = 0 := by
    ext i
    rw [apply_zero]
    by_cases hi : i = 0
    · subst hi
      rw [neg_apply, BLAlgebra.slopingInf_of_exists]
      refine ⟨1, (by decide : (0 : Fin 2) < 1), ?_⟩
      rw [hf1, BLAlgebra.neg_one]
      exact BLAlgebra.zero_ne_one_of_nontrivial
    · have hi1 : i = 1 :=
        Fin.ext (by have := i.isLt; have h0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); omega)
      subst hi1
      rw [neg_apply, BLAlgebra.slopingInf_of_forall, hf1, BLAlgebra.neg_one]
      intro v hv
      exfalso; have hv1 : 1 < v.val := hv; have hv2 : v.val < 2 := v.isLt; omega
  have hnn : BLAlgebra.neg (BLAlgebra.neg f) = 1 := by rw [hnegf, BLAlgebra.neg_zero]
  have h1f : (1 : PosetProduct (Fin 2) (fun _ ↦ TAlgebra TNorm.lukasiewicz)) = f :=
    hnn.symm.trans (hMV f)
  have h01 := congrArg (fun x : PosetProduct (Fin 2) (fun _ ↦ TAlgebra TNorm.lukasiewicz) ↦ x 0)
    h1f
  rw [apply_one, hf0] at h01
  exact BLAlgebra.zero_ne_one_of_nontrivial h01.symm

/-- The two-point poset product BL-chain `PosetProduct (Fin 2) (fun _ ↦ TAlgebra TNorm.lukasiewicz)`
is not a Gödel algebra (`g * g ≠ g` for `g 0 = 0, g 1 = 1/2`). -/
theorem not_isGodelAlgebra_finTwo_lukasiewicz :
    ¬ BLAlgebra.IsGodelAlgebra (PosetProduct (Fin 2) (fun _ ↦ TAlgebra TNorm.lukasiewicz)) := by
  classical
  intro hG
  let gFun : Fin 2 → TAlgebra TNorm.lukasiewicz :=
    fun i ↦ if i = 0 then 0 else ⟨halfUnitInterval⟩
  have hgSloping : BLAlgebra.IsSloping gFun := by
    intro i j hij hi0
    by_cases hi : i = 0
    · subst hi; exact (hi0 (by simp [gFun])).elim
    · have hi1 : i = 1 :=
        Fin.ext (by have := i.isLt; have h0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); omega)
      subst hi1; exfalso; have hj1 : 1 < j.val := hij; have hj2 : j.val < 2 := j.isLt; omega
  let g : PosetProduct (Fin 2) (fun _ ↦ TAlgebra TNorm.lukasiewicz) := ⟨gFun, hgSloping⟩
  have hg1 : g 1 = ⟨halfUnitInterval⟩ := by simp [g, gFun]
  have hgg := congrArg (fun x : PosetProduct (Fin 2) (fun _ ↦ TAlgebra TNorm.lukasiewicz) ↦ x 1)
    (hG g)
  rw [apply_mul, hg1] at hgg
  have hmul : (⟨halfUnitInterval⟩ : TAlgebra TNorm.lukasiewicz) * ⟨halfUnitInterval⟩ = 0 := by
    apply TAlgebra.ext; apply Subtype.ext
    simp only [TAlgebra.val_mul, TNorm.coe_lukasiewicz, coe_halfUnitInterval, TAlgebra.val_zero,
      Set.Icc.coe_zero]
    rw [add_halves, sub_self, max_self]
  exact halfUnitInterval_ne_zero (congrArg TAlgebra.val (hmul.symm.trans hgg)).symm

/-- Existence of a nontrivial BL-chain (`BLAlgebra`, `Std.Total`, `Nontrivial`) that is neither an
MV-algebra nor a Gödel algebra, witnessed by `PosetProduct (Fin 2) (fun _ ↦ TAlgebra
TNorm.lukasiewicz)`. -/
theorem exists_nontrivial_blChain_not_isMVAlgebra_not_isGodelAlgebra :
    ∃ (L : Type) (_ : BLAlgebra L) (_ : Std.Total (α := L) (· ≤ ·)) (_ : Nontrivial L),
      ¬ BLAlgebra.IsMVAlgebra L ∧ ¬ BLAlgebra.IsGodelAlgebra L :=
  ⟨PosetProduct (Fin 2) (fun _ ↦ TAlgebra TNorm.lukasiewicz), inferInstance, inferInstance,
    inferInstance, not_isMVAlgebra_finTwo_lukasiewicz, not_isGodelAlgebra_finTwo_lukasiewicz⟩

end SeparationWitnesses

end PosetProduct

end PaperLib
