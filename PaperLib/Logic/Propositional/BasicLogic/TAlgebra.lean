module

public import PaperLib.Logic.Propositional.BasicLogic.Defs
public import PaperLib.Order.Lattice.ResiduatedTriangularNorm

/-!
# Continuous Triangular Norm Algebras and the Esteva–Godo Continuity Theorem

This module constructs the `t`-algebra `TAlgebra T` on the real unit interval `[0, 1]` associated
with a triangular norm `T : TNorm`, proves that every continuous triangular norm endows `TAlgebra T`
with a `BLAlgebra` structure (yielding the canonical Łukasiewicz, Gödel, and product `t`-algebras),
establishes the strict order-residuation inequalities for totally ordered BL-algebras, proves the
Esteva–Godo continuity theorem (`BLAlgebra.continuous_mul_of_total`) asserting joint continuity of
multiplication in any totally ordered, densely ordered BL-algebra equipped with the order topology,
and deduces the converse characterization on `[0, 1]` (`BLAlgebra.isTNorm_mul_unitInterval`,
`BLAlgebra.continuous_mul_unitInterval`).

## Main declarations

- `TAlgebra`: the carrier `[0, 1]` tagged by a triangular norm `T : TNorm`, equipped with the
  standard bounded lattice order on `unitInterval` and monoid multiplication induced by `T`.
- `TAlgebra.equivUnitInterval`: canonical order isomorphism `TAlgebra T ≃o unitInterval`.
- `TAlgebra.blAlgebra`, `TAlgebra.instBLAlgebra`: `BLAlgebra` structure on `TAlgebra T` for any
  continuous triangular norm `T`, with residuum `T.resid`.
- `TAlgebra.instBLAlgebraLukasiewicz`, `TAlgebra.instBLAlgebraGodel`,
  `TAlgebra.instBLAlgebraProduct`: canonical `BLAlgebra` instances for the Łukasiewicz, Gödel, and
  product triangular norms on `[0, 1]`.
- `BLAlgebra.resid_lt_of_lt_mul`, `BLAlgebra.lt_resid_of_mul_lt`,
  `BLAlgebra.exists_lt_lt_mul_gt_of_lt_mul`, `BLAlgebra.exists_open_nhds_le_of_mul_lt`: strict
  residuation bounds and open-neighborhood separation in totally ordered BL-algebras.
- `BLAlgebra.continuous_mul_of_total`: Esteva–Godo continuity theorem for multiplication in totally
  ordered, densely ordered BL-algebras with the order topology.
- `BLAlgebra.isTNorm_mul_unitInterval`, `BLAlgebra.toTNormUnitInterval`,
  `BLAlgebra.continuous_mul_unitInterval`: every BL-algebra on `unitInterval` compatible with the
  standard order has endpoints `0` and `1` and multiplication given by a continuous triangular norm.

## References

* Petr Hájek (1998), Metamathematics of Fuzzy Logic, Trends in Logic vol. 4, Kluwer — standard
  monograph exposition of Basic Logic, BL-algebras, and continuous t-norm algebras (alluded to
  anonymously in annotations).
* Roberto Cignoli, Francesc Esteva, Lluís Godo, Antoni Torrens (2000), Basic Fuzzy Logic is the
  Logic of Continuous t-Norms and Their Residua, Soft Computing 4(2), 106–112 — primary
  reference for the Esteva–Godo continuity theorem (`BLAlgebra.continuous_mul_of_total`) and
  characterization on [0, 1].
* Petr Hájek (1998) / F. Esteva and L. Godo (2001), standard literature on the three fundamental
  continuous t-norms (Łukasiewicz, Gödel, product) and their residua.
* Ana Cruz, Alexandre Madeira, LuÂ-Ã-s Soares Barbosa, *Paraconsistent Transition Systems*,
  arXiv:2303.13254 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

section TAlgebraInstances

open unitInterval

/-- The `t`-algebra `TAlgebra T` associated with a triangular norm `T` on the real unit interval
`[0, 1]`, carrying the standard bounded linear lattice order of `unitInterval` and monoid
multiplication given by `T`. -/
@[ext]
structure TAlgebra (T : TNorm) where
  /-- Underlying element of the real unit interval `[0, 1]`. -/
  val : unitInterval

namespace TAlgebra

variable {T : TNorm}

/-- Lattice structure on `TAlgebra T` inherited from the standard linear order on `[0, 1]`. -/
instance instLattice : Lattice (TAlgebra T) where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl a := le_refl a.val
  le_trans a b c h₁ h₂ := le_trans (a := a.val) (b := b.val) (c := c.val) h₁ h₂
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := a.val) (b := b.val)
  le_antisymm a b h₁ h₂ := TAlgebra.ext (le_antisymm (a := a.val) (b := b.val) h₁ h₂)
  sup a b := ⟨a.val ⊔ b.val⟩
  le_sup_left a b := le_sup_left (a := a.val) (b := b.val)
  le_sup_right a b := le_sup_right (a := a.val) (b := b.val)
  sup_le a b c h₁ h₂ := sup_le (a := a.val) (b := b.val) (c := c.val) h₁ h₂
  inf a b := ⟨a.val ⊓ b.val⟩
  inf_le_left a b := inf_le_left (a := a.val) (b := b.val)
  inf_le_right a b := inf_le_right (a := a.val) (b := b.val)
  le_inf a b c h₁ h₂ := le_inf (a := b.val) (b := c.val) (c := a.val) h₁ h₂

/-- Bounded-order structure on `TAlgebra T` with least element `0` and greatest element `1`. -/
instance instBoundedOrder : BoundedOrder (TAlgebra T) where
  top := ⟨1⟩
  le_top a := le_one a.val
  bot := ⟨0⟩
  bot_le a := nonneg a.val

/-- Zero element `0 ∈ [0, 1]` in `TAlgebra T`. -/
instance instZero : Zero (TAlgebra T) where
  zero := ⟨0⟩

/-- Commutative monoid structure on `TAlgebra T` with multiplication given by `T` and neutral
element `1`. -/
instance instCommMonoid : CommMonoid (TAlgebra T) where
  mul a b := ⟨T a.val b.val⟩
  mul_assoc a b c := TAlgebra.ext (T.assoc a.val b.val c.val)
  one := ⟨1⟩
  one_mul a := TAlgebra.ext (T.one_left a.val)
  mul_one a := TAlgebra.ext (T.one_right a.val)
  mul_comm a b := TAlgebra.ext (T.comm a.val b.val)

/-- Every `t`-algebra on `[0, 1]` is nontrivial since `0 ≠ 1` in `unitInterval`. -/
instance instNontrivial : Nontrivial (TAlgebra T) where
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg TAlgebra.val h)⟩

variable (T) in
/-- Canonical order isomorphism `TAlgebra T ≃o unitInterval` forgetting the triangular norm tag. -/
@[expose]
def equivUnitInterval : TAlgebra T ≃o unitInterval where
  toFun := TAlgebra.val
  invFun := TAlgebra.mk
  left_inv a := (rfl : (⟨a.val⟩ : TAlgebra T) = a)
  right_inv x := (rfl : (⟨x⟩ : TAlgebra T).val = x)
  map_rel_iff' := Iff.rfl

variable (T) in
/-- Definitional unfolding of the canonical order isomorphism `TAlgebra.equivUnitInterval T`. -/
lemma equivUnitInterval_def :
    equivUnitInterval T =
      ⟨⟨TAlgebra.val, TAlgebra.mk, fun a ↦ (rfl : (⟨a.val⟩ : TAlgebra T) = a),
        fun x ↦ (rfl : (⟨x⟩ : TAlgebra T).val = x)⟩, Iff.rfl⟩ := rfl

/-- Evaluating `TAlgebra.equivUnitInterval T` extracts the underlying element of `unitInterval`. -/
@[simp, grind =]
lemma equivUnitInterval_apply (a : TAlgebra T) : equivUnitInterval T a = a.val := rfl

/-- Evaluating the inverse of `TAlgebra.equivUnitInterval T` wraps an element of `unitInterval` in
`TAlgebra.mk`. -/
@[simp, grind =]
lemma equivUnitInterval_symm_apply (x : unitInterval) :
    (equivUnitInterval T).symm x = ⟨x⟩ := rfl

/-- Order comparison on underlying `unitInterval` values agrees with `≤` on `TAlgebra T`. -/
@[simp, grind =]
lemma val_le_val_iff {a b : TAlgebra T} : a.val ≤ b.val ↔ a ≤ b := Iff.rfl

/-- Strict order comparison on underlying `unitInterval` values agrees with `<` on `TAlgebra T`. -/
@[simp, grind =]
lemma val_lt_val_iff {a b : TAlgebra T} : a.val < b.val ↔ a < b := Iff.rfl

/-- The underlying `unitInterval` value of `0 : TAlgebra T` is `0`. -/
@[simp, grind =]
lemma val_zero : (0 : TAlgebra T).val = 0 := rfl

/-- The underlying `unitInterval` value of `1 : TAlgebra T` is `1`. -/
@[simp, grind =]
lemma val_one : (1 : TAlgebra T).val = 1 := rfl

/-- The underlying `unitInterval` value of `⊥ : TAlgebra T` is `0`. -/
@[simp, grind =]
lemma val_bot : (⊥ : TAlgebra T).val = 0 := rfl

/-- The underlying `unitInterval` value of `⊤ : TAlgebra T` is `1`. -/
@[simp, grind =]
lemma val_top : (⊤ : TAlgebra T).val = 1 := rfl

/-- The underlying `unitInterval` value of `a * b` in `TAlgebra T` is `T a.val b.val`. -/
@[simp, grind =]
lemma val_mul (a b : TAlgebra T) : (a * b).val = T a.val b.val := rfl

/-- The underlying `unitInterval` value of `a ⊓ b` in `TAlgebra T` is `min a.val b.val`. -/
@[simp, grind =]
lemma val_inf (a b : TAlgebra T) : (a ⊓ b).val = min a.val b.val := rfl

/-- The underlying `unitInterval` value of `a ⊔ b` in `TAlgebra T` is `max a.val b.val`. -/
@[simp, grind =]
lemma val_sup (a b : TAlgebra T) : (a ⊔ b).val = max a.val b.val := rfl

/-- Rewrapping `a.val` with `TAlgebra.mk` recovers `a`. -/
@[simp, grind =]
lemma mk_val (a : TAlgebra T) : (⟨a.val⟩ : TAlgebra T) = a := rfl

/-- Any continuous triangular norm `T` on `[0, 1]` endows `TAlgebra T` with a `BLAlgebra`
structure whose residuum is `T.resid`. -/
@[expose, instance_reducible]
noncomputable def blAlgebra
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)) :
    BLAlgebra (TAlgebra T) where
  zero_eq_bot := rfl
  one_eq_top := rfl
  resid a b := ⟨T.resid a.val b.val⟩
  le_resid_iff a b c := T.le_resid_iff hT a.val b.val c.val
  inf_eq_mul_resid a b := TAlgebra.ext (T.min_eq_mul_resid hT a.val b.val)
  resid_sup_resid a b := TAlgebra.ext (T.resid_max_resid hT a.val b.val)

/-- Typeclass witness recording joint continuity of the Łukasiewicz triangular norm. -/
scoped instance instFactContinuousLukasiewicz :
    Fact (Continuous (fun p : unitInterval × unitInterval ↦ TNorm.lukasiewicz p.1 p.2)) :=
  ⟨TNorm.continuous_lukasiewicz⟩

/-- Typeclass witness recording joint continuity of the Gödel triangular norm. -/
scoped instance instFactContinuousGodel :
    Fact (Continuous (fun p : unitInterval × unitInterval ↦ TNorm.godel p.1 p.2)) :=
  ⟨TNorm.continuous_godel⟩

/-- Typeclass witness recording joint continuity of the product triangular norm. -/
scoped instance instFactContinuousProduct :
    Fact (Continuous (fun p : unitInterval × unitInterval ↦ TNorm.product p.1 p.2)) :=
  ⟨TNorm.continuous_product⟩

/-- Canonical `BLAlgebra` instance on `TAlgebra T` for a continuous triangular norm `T`. -/
noncomputable instance instBLAlgebra
    [hT : Fact (Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))] :
    BLAlgebra (TAlgebra T) :=
  blAlgebra hT.out

/-- The Łukasiewicz `t`-algebra on `[0, 1]` is a BL-algebra. -/
noncomputable instance instBLAlgebraLukasiewicz : BLAlgebra (TAlgebra TNorm.lukasiewicz) :=
  blAlgebra TNorm.continuous_lukasiewicz

/-- The Gödel `t`-algebra on `[0, 1]` is a BL-algebra. -/
noncomputable instance instBLAlgebraGodel : BLAlgebra (TAlgebra TNorm.godel) :=
  blAlgebra TNorm.continuous_godel

/-- The product `t`-algebra on `[0, 1]` is a BL-algebra. -/
noncomputable instance instBLAlgebraProduct : BLAlgebra (TAlgebra TNorm.product) :=
  blAlgebra TNorm.continuous_product

/-- In `TAlgebra T` for a continuous triangular norm `T`, the underlying value of
`BLAlgebra.resid a b` is `T.resid a.val b.val`. -/
@[simp, grind =]
lemma val_resid [Fact (Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))]
    (a b : TAlgebra T) : (BLAlgebra.resid a b).val = T.resid a.val b.val := rfl

/-- In `TAlgebra T` for a continuous triangular norm `T`, the underlying value of
`BLAlgebra.neg a` is `T.resid a.val 0`. -/
@[simp, grind =]
lemma val_neg [Fact (Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))]
    (a : TAlgebra T) : (BLAlgebra.neg a).val = T.resid a.val 0 := by
  rw [BLAlgebra.neg_def, val_resid, val_zero]

end TAlgebra

end TAlgebraInstances

namespace BLAlgebra

section EstevaGodoContinuity

private lemma lt_of_not_ge_of_total {L : Type*} [PartialOrder L] [Std.Total (α := L) (· ≤ ·)]
    {a b : L} (h : ¬ b ≤ a) : a < b :=
  ((total_of (· ≤ ·) a b).resolve_right h).lt_of_not_ge h

/-- In a totally ordered BL-algebra, if `m < a * b`, then `b ↠ m < a`. -/
lemma resid_lt_of_lt_mul {L : Type*} [BLAlgebra L] [Std.Total (α := L) (· ≤ ·)] {a b m : L}
    (h : m < a * b) : b ↠ m < a := by
  have hprod : (b ↠ m) * b = m := resid_mul_eq_of_le (h.le.trans (mul_le_right a b))
  exact lt_of_not_ge_of_total fun hge ↦ h.not_ge (hprod ▸ mul_le_mul_right hge b)

/-- In a totally ordered BL-algebra, if `a * b < m` and `a < 1`, then `a < b ↠ m`. -/
lemma lt_resid_of_mul_lt {L : Type*} [BLAlgebra L] [Std.Total (α := L) (· ≤ ·)] {a b m : L}
    (h : a * b < m) (ha : a < 1) : a < b ↠ m := by
  refine lt_of_not_ge_of_total fun hge ↦ ?_
  rcases total_of (· ≤ ·) b m with hbm | hmb
  · rw [le_iff_resid_eq_one.mp hbm] at hge
    exact ha.not_ge hge
  · have hprod : (b ↠ m) * b = m := resid_mul_eq_of_le hmb
    exact h.not_ge (hprod ▸ mul_le_mul_right hge b)

/-- In a totally ordered, densely ordered BL-algebra, if `c < a * b`, there exist `x < a` and
`y < b` such that `c < x * y`. -/
lemma exists_lt_lt_mul_gt_of_lt_mul {L : Type*} [BLAlgebra L] [Std.Total (α := L) (· ≤ ·)]
    [DenselyOrdered L] {a b c : L} (h : c < a * b) : ∃ x < a, ∃ y < b, c < x * y := by
  rcases exists_between h with ⟨m₂, hcm₂, hm₂⟩
  rcases exists_between hcm₂ with ⟨m₁, hcm₁, hm₁⟩
  have hx : b ↠ m₂ < a := resid_lt_of_lt_mul hm₂
  have hxprod : (b ↠ m₂) * b = m₂ := resid_mul_eq_of_le (hm₂.le.trans (mul_le_right a b))
  have hm₁' : m₁ < b * (b ↠ m₂) := by rwa [mul_comm, hxprod]
  have hy : (b ↠ m₂) ↠ m₁ < b := resid_lt_of_lt_mul hm₁'
  have hyprod : ((b ↠ m₂) ↠ m₁) * (b ↠ m₂) = m₁ :=
    resid_mul_eq_of_le (hm₁'.le.trans (mul_le_right b (b ↠ m₂)))
  refine ⟨b ↠ m₂, hx, (b ↠ m₂) ↠ m₁, hy, ?_⟩
  rwa [mul_comm, hyprod]

/-- In a totally ordered BL-algebra equipped with the order topology, for any `x₀, y₀, m ∈ L` with
`x₀ * y₀ < m`, there exist `x₂ ∈ L` with `x₂ * y₀ ≤ m` and an open neighborhood `U` of `x₀` such
that `x ≤ x₂` for all `x ∈ U`. -/
lemma exists_open_nhds_le_of_mul_lt {L : Type*} [BLAlgebra L] [Std.Total (α := L) (· ≤ ·)]
    [TopologicalSpace L] [OrderTopology L] {x₀ y₀ m : L} (h : x₀ * y₀ < m) :
    ∃ x₂ : L, x₂ * y₀ ≤ m ∧ ∃ U : Set L, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U, x ≤ x₂ := by
  refine ⟨y₀ ↠ m, resid_mul_le y₀ m, ?_⟩
  by_cases hx₀ : x₀ = 1
  · refine ⟨Set.univ, isOpen_univ, Set.mem_univ x₀, ?_⟩
    simp only [Set.mem_univ, forall_true_left]
    have hy₀m : y₀ ≤ m := by subst hx₀; simpa only [one_mul] using h.le
    rw [le_iff_resid_eq_one.mp hy₀m]
    exact le_one
  · have hx₀lt : x₀ < 1 := lt_of_le_of_ne (le_one x₀) hx₀
    have hlt : x₀ < y₀ ↠ m := lt_resid_of_mul_lt h hx₀lt
    exact ⟨Set.Iio (y₀ ↠ m), isOpen_Iio' (y₀ ↠ m), hlt, fun x hx ↦ le_of_lt hx⟩

/-- Esteva–Godo continuity theorem: in every totally ordered, densely ordered BL-algebra equipped
with the order topology, monoid multiplication `(x, y) ↦ x * y` is continuous on `L × L`. -/
theorem continuous_mul_of_total {L : Type*} [BLAlgebra L] [Std.Total (α := L) (· ≤ ·)]
    [DenselyOrdered L] [TopologicalSpace L] [OrderTopology L] :
    Continuous (fun p : L × L ↦ p.1 * p.2) := by
  rw [OrderTopology.continuous_iff]
  intro c
  constructor
  · rw [isOpen_iff_mem_nhds]
    rintro ⟨x₀, y₀⟩ (h : c < x₀ * y₀)
    obtain ⟨x₁, hx₁, y₁, hy₁, hc⟩ := exists_lt_lt_mul_gt_of_lt_mul h
    rw [mem_nhds_prod_iff]
    refine ⟨Set.Ioi x₁, (isOpen_Ioi' x₁).mem_nhds hx₁,
      Set.Ioi y₁, (isOpen_Ioi' y₁).mem_nhds hy₁, ?_⟩
    rintro ⟨x, y⟩ ⟨hx : x₁ < x, hy : y₁ < y⟩
    exact hc.trans_le (mul_le_mul hx.le hy.le)
  · rw [isOpen_iff_mem_nhds]
    rintro ⟨x₀, y₀⟩ (h : x₀ * y₀ < c)
    rcases exists_between h with ⟨m₁, hm₁, hm₁c⟩
    rcases exists_between hm₁c with ⟨m₂, hm₁₂, hm₂c⟩
    obtain ⟨x₂, hx₂, U, hUopen, hx₀U, hUle⟩ := exists_open_nhds_le_of_mul_lt hm₁
    have hy₀x₂ : y₀ * x₂ < m₂ := by
      rw [mul_comm]; exact hx₂.trans_lt hm₁₂
    obtain ⟨y₂, hy₂, V, hVopen, hy₀V, hVle⟩ := exists_open_nhds_le_of_mul_lt hy₀x₂
    rw [mem_nhds_prod_iff]
    refine ⟨U, hUopen.mem_nhds hx₀U, V, hVopen.mem_nhds hy₀V, ?_⟩
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hxy : x * y ≤ x₂ * y₂ := mul_le_mul (hUle x hx) (hVle y hy)
    rw [mul_comm y₂ x₂] at hy₂
    exact (hxy.trans hy₂).trans_lt hm₂c

end EstevaGodoContinuity

section UnitIntervalConverse

/-- If a `BLAlgebra` structure on `unitInterval` has the standard order `≤` on `[0, 1]`, then its
underlying `Lattice` coincides with the standard linear-order lattice on `unitInterval`. -/
lemma toLattice_eq_of_le_iff (B : BLAlgebra unitInterval)
    (hle : ∀ x y : unitInterval, B.le x y ↔ x ≤ y) :
    B.toLattice = LinearOrder.toLattice :=
  Lattice.ext hle

/-- In any `BLAlgebra` structure on `unitInterval` whose lattice order agrees with the standard
order on `[0, 1]`, the least element `B.zero` equals `0 ∈ [0, 1]`. -/
lemma zero_eq_zero_unitInterval (B : BLAlgebra unitInterval)
    (hle : ∀ x y : unitInterval, B.le x y ↔ x ≤ y) : B.zero = 0 :=
  le_antisymm ((hle B.zero 0).mp (@BLAlgebra.zero_le unitInterval B 0)) (unitInterval.nonneg B.zero)

/-- In any `BLAlgebra` structure on `unitInterval` whose lattice order agrees with the standard
order on `[0, 1]`, the greatest element `B.one` equals `1 ∈ [0, 1]`. -/
lemma one_eq_one_unitInterval (B : BLAlgebra unitInterval)
    (hle : ∀ x y : unitInterval, B.le x y ↔ x ≤ y) : B.one = 1 :=
  le_antisymm (unitInterval.le_one B.one) ((hle 1 B.one).mp (@BLAlgebra.le_one unitInterval B 1))

/-- When `unitInterval` is endowed with a `BLAlgebra` structure whose lattice order agrees with the
standard order on `[0, 1]`, its multiplication operation satisfies `IsTNorm`. -/
theorem isTNorm_mul_unitInterval (B : BLAlgebra unitInterval)
    (hle : ∀ x y : unitInterval, B.le x y ↔ x ≤ y) : IsTNorm B.mul :=
  isTNorm_iff.mpr ⟨B.mul_assoc, B.mul_comm,
    fun x₁ x₂ y₁ y₂ hx₁₂ hy₁₂ ↦ (hle (B.mul x₁ y₁) (B.mul x₂ y₂)).mp
      (@BLAlgebra.mul_le_mul unitInterval B x₁ x₂ y₁ y₂
        ((hle x₁ x₂).mpr hx₁₂) ((hle y₁ y₂).mpr hy₁₂)),
    fun x ↦ one_eq_one_unitInterval B hle ▸ B.one_mul x⟩

/-- Bundled triangular norm on `[0, 1]` induced by a `BLAlgebra` structure on `unitInterval` whose
lattice order agrees with the standard order. -/
@[expose]
def toTNormUnitInterval (B : BLAlgebra unitInterval)
    (hle : ∀ x y : unitInterval, B.le x y ↔ x ≤ y) : TNorm :=
  TNorm.ofIsTNorm B.mul (isTNorm_mul_unitInterval B hle)

/-- Definitional unfolding of `BLAlgebra.toTNormUnitInterval`. -/
lemma toTNormUnitInterval_def (B : BLAlgebra unitInterval)
    (hle : ∀ x y : unitInterval, B.le x y ↔ x ≤ y) :
    toTNormUnitInterval B hle = TNorm.ofIsTNorm B.mul (isTNorm_mul_unitInterval B hle) := rfl

/-- Evaluation of the induced triangular norm `BLAlgebra.toTNormUnitInterval B hle` equals
`B.mul`. -/
@[simp, grind =]
lemma toTNormUnitInterval_apply (B : BLAlgebra unitInterval)
    (hle : ∀ x y : unitInterval, B.le x y ↔ x ≤ y) (x y : unitInterval) :
    toTNormUnitInterval B hle x y = B.mul x y :=
  TNorm.ofIsTNorm_apply B.mul (isTNorm_mul_unitInterval B hle) x y

/-- When `unitInterval` is endowed with a `BLAlgebra` structure whose lattice order agrees with the
standard order on `[0, 1]`, its multiplication operation is continuous on `[0, 1] × [0, 1]`. -/
theorem continuous_mul_unitInterval (B : BLAlgebra unitInterval)
    (hle : ∀ x y : unitInterval, B.le x y ↔ x ≤ y) :
    Continuous (fun p : unitInterval × unitInterval ↦ B.mul p.1 p.2) := by
  have hlat := toLattice_eq_of_le_iff B hle
  have hpre : B.toPartialOrder.toPreorder =
      (LinearOrder.toLattice (α := unitInterval)).toPartialOrder.toPreorder := by rw [hlat]
  have hle' : @LE.le unitInterval B.toLE = (· ≤ ·) := by rw [hlat]
  exact @continuous_mul_of_total unitInterval B
    (hle' ▸ inferInstance) (hpre ▸ inferInstance) inferInstance (hpre ▸ inferInstance)

end UnitIntervalConverse

end BLAlgebra

end PaperLib
