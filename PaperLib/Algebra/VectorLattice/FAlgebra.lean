module

public import PaperLib.Algebra.Order.ArchimedeanLatticeGroup
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $f$-Algebras, Semiprime and Square-Root-Closed $f$-Algebras, and Geometric-Mean Limits

This module develops (not necessarily unital) $f$-algebras (`IsFAlgebra`), Zaanen's commutativity
theorem (`IsFAlgebra.mul_comm`), semiprime $f$-algebras (`IsSemiprimeFAlgebra`), positive square
roots (`HasPosSqrt`, `posSqrt`), order continuity of multiplication (`IsFAlgebra.isGLB_mul_left`,
`IsFAlgebra.isGLB_mul_right`), and square-root-closed $f$-algebras (`IsSqrtClosedFAlgebra`) with
the Buskes–Schwanke geometric-mean characterizations.
-/

@[expose] public section

namespace VectorLattice

section FAlgebraDef
/-- A (not necessarily unital) lattice-ordered ring `F` is an *$f$-algebra* if products of
nonnegative elements are nonnegative and multiplication on either side by `z ≥ 0` preserves
disjointness (`x ⊓ y = 0`). -/
class IsFAlgebra (F : Type*) [NonUnitalRing F] [Lattice F] : Prop where
  /-- Products of nonnegative elements are nonnegative. -/
  mul_nonneg : ∀ ⦃x y : F⦄, 0 ≤ x → 0 ≤ y → 0 ≤ x * y
  /-- Left multiplication by a nonnegative element preserves disjointness. -/
  mul_left_inf_eq_zero : ∀ ⦃x y z : F⦄, x ⊓ y = 0 → 0 ≤ z → (z * x) ⊓ y = 0
  /-- Right multiplication by a nonnegative element preserves disjointness. -/
  mul_right_inf_eq_zero : ∀ ⦃x y z : F⦄, x ⊓ y = 0 → 0 ≤ z → (x * z) ⊓ y = 0

/-- Unfolding characterization of `VectorLattice.IsFAlgebra`. -/
@[simp, grind =] theorem isFAlgebra_iff {F : Type*} [NonUnitalRing F] [Lattice F] :
    IsFAlgebra F ↔ (∀ ⦃x y : F⦄, 0 ≤ x → 0 ≤ y → 0 ≤ x * y) ∧
      (∀ ⦃x y z : F⦄, x ⊓ y = 0 → 0 ≤ z → (z * x) ⊓ y = 0) ∧
      (∀ ⦃x y z : F⦄, x ⊓ y = 0 → 0 ≤ z → (x * z) ⊓ y = 0) :=
  ⟨fun h ↦ ⟨h.mul_nonneg, h.mul_left_inf_eq_zero, h.mul_right_inf_eq_zero⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- `ℝ` is an $f$-algebra under its standard order and multiplication. -/
instance instIsFAlgebraReal : IsFAlgebra ℝ where
  mul_nonneg _ _ hx hy := _root_.mul_nonneg hx hy
  mul_left_inf_eq_zero _ _ _ hxy hz := by
    rcases min_eq_iff.mp hxy with ⟨rfl, hy⟩ | ⟨rfl, hx⟩ <;> simp [*, _root_.mul_nonneg]
  mul_right_inf_eq_zero _ _ _ hxy hz := by
    rcases min_eq_iff.mp hxy with ⟨rfl, hy⟩ | ⟨rfl, hx⟩ <;> simp [*, _root_.mul_nonneg]

/-- Binary products of $f$-algebras are $f$-algebras under coordinatewise operations. -/
instance instIsFAlgebraProd {F G : Type*} [NonUnitalRing F] [Lattice F] [IsFAlgebra F]
    [NonUnitalRing G] [Lattice G] [IsFAlgebra G] : IsFAlgebra (F × G) where
  mul_nonneg _ _ hx hy := ⟨IsFAlgebra.mul_nonneg hx.1 hy.1, IsFAlgebra.mul_nonneg hx.2 hy.2⟩
  mul_left_inf_eq_zero _ _ _ hxy hz := Prod.ext
    (IsFAlgebra.mul_left_inf_eq_zero (congrArg Prod.fst hxy) hz.1)
    (IsFAlgebra.mul_left_inf_eq_zero (congrArg Prod.snd hxy) hz.2)
  mul_right_inf_eq_zero _ _ _ hxy hz := Prod.ext
    (IsFAlgebra.mul_right_inf_eq_zero (congrArg Prod.fst hxy) hz.1)
    (IsFAlgebra.mul_right_inf_eq_zero (congrArg Prod.snd hxy) hz.2)

/-- Coordinatewise ordered `ℝ × ℝ` with `(a, b) * (c, d) = (a * c, b * c)`, witnessing a
non-commutative Archimedean right-$f$-algebra that is not an $f$-algebra. -/
structure RightFAlgebraProd where
  /-- First coordinate. -/
  fst : ℝ
  /-- Second coordinate. -/
  snd : ℝ
namespace RightFAlgebraProd
/-- Coordinatewise extensionality for `RightFAlgebraProd`. -/
@[ext] theorem ext {x y : RightFAlgebraProd} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

/-- Non-unital ring structure `(a, b) * (c, d) = (a * c, b * c)` on `RightFAlgebraProd`. -/
instance instNonUnitalRing : NonUnitalRing RightFAlgebraProd :=
  let _ : Zero RightFAlgebraProd := ⟨⟨0, 0⟩⟩
  let _ : Add RightFAlgebraProd := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
  let _ : Neg RightFAlgebraProd := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
  let _ : Sub RightFAlgebraProd := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
  let _ : SMul ℕ RightFAlgebraProd := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩
  let _ : SMul ℤ RightFAlgebraProd := ⟨fun z x ↦ ⟨z • x.fst, z • x.snd⟩⟩
  { (show Function.Injective (fun x : RightFAlgebraProd ↦ (x.fst, x.snd)) from
      fun _ _ h ↦ ext (congrArg Prod.fst h) (congrArg Prod.snd h)).addCommGroup
      _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) with
    mul := fun x y ↦ ⟨x.fst * y.fst, x.snd * y.fst⟩,
    left_distrib := fun _ _ _ ↦ ext (mul_add _ _ _) (mul_add _ _ _),
    right_distrib := fun _ _ _ ↦ ext (add_mul _ _ _) (add_mul _ _ _),
    zero_mul := fun _ ↦ ext (zero_mul _) (zero_mul _),
    mul_zero := fun _ ↦ ext (mul_zero _) (mul_zero _),
    mul_assoc := fun _ _ _ ↦ ext (mul_assoc _ _ _) (mul_assoc _ _ _) }

/-- Coordinatewise lattice structure on `RightFAlgebraProd`. -/
instance instLattice : Lattice RightFAlgebraProd :=
  { PartialOrder.lift (fun x : RightFAlgebraProd ↦ (x.fst, x.snd))
      (fun _ _ h ↦ ext (congrArg Prod.fst h) (congrArg Prod.snd h)) with
    sup := fun x y ↦ ⟨x.fst ⊔ y.fst, x.snd ⊔ y.snd⟩,
    inf := fun x y ↦ ⟨x.fst ⊓ y.fst, x.snd ⊓ y.snd⟩,
    le_sup_left := fun _ _ ↦ ⟨le_sup_left, le_sup_left⟩,
    le_sup_right := fun _ _ ↦ ⟨le_sup_right, le_sup_right⟩,
    sup_le := fun _ _ _ h1 h2 ↦ ⟨sup_le h1.1 h2.1, sup_le h1.2 h2.2⟩,
    inf_le_left := fun _ _ ↦ ⟨inf_le_left, inf_le_left⟩,
    inf_le_right := fun _ _ ↦ ⟨inf_le_right, inf_le_right⟩,
    le_inf := fun _ _ _ h1 h2 ↦ ⟨le_inf h1.1 h2.1, le_inf h1.2 h2.2⟩ }

@[simp, grind =] lemma zero_fst : (0 : RightFAlgebraProd).fst = 0 := rfl

@[simp, grind =] lemma zero_snd : (0 : RightFAlgebraProd).snd = 0 := rfl

@[simp, grind =] lemma mul_fst (x y : RightFAlgebraProd) : (x * y).fst = x.fst * y.fst := rfl

@[simp, grind =] lemma mul_snd (x y : RightFAlgebraProd) : (x * y).snd = x.snd * y.fst := rfl

@[simp, grind =] lemma inf_fst (x y : RightFAlgebraProd) : (x ⊓ y).fst = x.fst ⊓ y.fst := rfl

@[simp, grind =] lemma inf_snd (x y : RightFAlgebraProd) : (x ⊓ y).snd = x.snd ⊓ y.snd := rfl

@[simp, grind =] theorem le_iff {x y : RightFAlgebraProd} :
    x ≤ y ↔ x.fst ≤ y.fst ∧ x.snd ≤ y.snd := Iff.rfl

/-- Coordinatewise translation monotonicity on `RightFAlgebraProd`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid RightFAlgebraProd where
  add_le_add_left _ _ h c := ⟨add_le_add_left h.1 c.fst, add_le_add_left h.2 c.snd⟩

/-- `RightFAlgebraProd` is an Archimedean $\ell$-group. -/
instance instIsArchimedeanLatticeGroup : IsArchimedeanLatticeGroup RightFAlgebraProd where
  eq_zero_of_forall_nsmul_le _ _ hx hy hb := ext
    (IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hx.1 hy.1 fun n ↦ (hb n).1)
    (IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hx.2 hy.2 fun n ↦ (hb n).2)

/-- `RightFAlgebraProd` has nonnegative multiplication on the positive cone. -/
theorem mul_nonneg ⦃x y : RightFAlgebraProd⦄ (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y :=
  ⟨_root_.mul_nonneg hx.1 hy.1, _root_.mul_nonneg hx.2 hy.1⟩

/-- `RightFAlgebraProd` satisfies the right disjointness axiom `mul_right_inf_eq_zero`. -/
theorem mul_right_inf_eq_zero ⦃x y z : RightFAlgebraProd⦄ (hxy : x ⊓ y = 0) (hz : 0 ≤ z) :
    (x * z) ⊓ y = 0 := ext (IsFAlgebra.mul_right_inf_eq_zero (congrArg fst hxy) hz.1)
  (IsFAlgebra.mul_right_inf_eq_zero (congrArg snd hxy) hz.1)

/-- `RightFAlgebraProd` fails the left disjointness axiom and hence is not an $f$-algebra. -/
theorem not_isFAlgebra : ¬ IsFAlgebra RightFAlgebraProd := fun h ↦ by
  let x : RightFAlgebraProd := ⟨1, 0⟩; let y : RightFAlgebraProd := ⟨0, 1⟩
  exact one_ne_zero (α := ℝ) (by simpa [x, y] using congrArg snd (h.mul_left_inf_eq_zero
    (ext (by norm_num [x, y]) (by norm_num [x, y]) : x ⊓ y = 0)
    (le_iff.mpr ⟨by norm_num [y], by norm_num [y]⟩ : 0 ≤ y)))

/-- Multiplication in `RightFAlgebraProd` is non-commutative. -/
theorem exists_mul_ne : ∃ x y : RightFAlgebraProd, x * y ≠ y * x :=
  ⟨⟨1, 0⟩, ⟨0, 1⟩, fun h ↦ zero_ne_one (α := ℝ) (by simpa using congrArg snd h)⟩
end RightFAlgebraProd
end FAlgebraDef

section BasicProperties
private lemma nsmul_mul_left {F : Type*} [NonUnitalRing F] (n : ℕ) (a b : F) :
    (n • a) * b = n • (a * b) := by
  induction n with | zero => simp | succ _ ih => simp [succ_nsmul, add_mul, ih]

private lemma mul_nsmul_right {F : Type*} [NonUnitalRing F] (n : ℕ) (a b : F) :
    a * (n • b) = n • (a * b) := by
  induction n with | zero => simp | succ _ ih => simp [succ_nsmul, mul_add, ih]

private lemma map_sup_of_disj {F : Type*} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    (f : F →+ F) (hf : ∀ ⦃x y : F⦄, x ⊓ y = 0 → f x ⊓ y = 0) (a b : F) : f (a ⊔ b) = f a ⊔ f b := by
  set d := a - b
  have h1 : d⁺ ⊓ f d⁻ = 0 := by
    rw [inf_comm]; exact hf (by rw [inf_comm, posPart_inf_negPart_eq_zero])
  exact sub_eq_zero.mp <| by
    rw [sub_eq_add_neg, neg_sup, add_inf, ← sub_eq_add_neg, ← sub_eq_add_neg, ← map_sub, ← map_sub,
      show a ⊔ b - a = d⁻ by rw [sup_sub, sub_self, negPart_def, neg_sub, sup_comm],
      show a ⊔ b - b = d⁺ by rw [sup_sub, sub_self, posPart_def], inf_comm, hf h1]
variable {F : Type*} [NonUnitalRing F] [Lattice F] [IsFAlgebra F]
/-- Disjoint positive elements of an $f$-algebra multiply to zero. -/
theorem mul_eq_zero_of_inf_eq_zero {x y : F} (h : x ⊓ y = 0) : x * y = 0 := by
  have h1 : x ⊓ (x * y) = 0 := by
    rw [inf_comm]; exact IsFAlgebra.mul_left_inf_eq_zero (inf_comm x y ▸ h) (h ▸ inf_le_left)
  have h2 := IsFAlgebra.mul_right_inf_eq_zero h1 (h ▸ inf_le_right); rwa [inf_idem] at h2
variable [IsOrderedAddMonoid F]
/-- Positive and negative parts multiply to zero: `x⁺ * x⁻ = 0`. -/
@[simp] theorem posPart_mul_negPart (x : F) : x⁺ * x⁻ = 0 :=
  mul_eq_zero_of_inf_eq_zero (posPart_inf_negPart_eq_zero x)

/-- Negative and positive parts multiply to zero: `x⁻ * x⁺ = 0`. -/
@[simp] theorem negPart_mul_posPart (x : F) : x⁻ * x⁺ = 0 :=
  mul_eq_zero_of_inf_eq_zero (by rw [inf_comm, posPart_inf_negPart_eq_zero])

/-- Left multiplication by a nonnegative element in an $f$-algebra is monotone. -/
theorem mul_mono_left {a b c : F} (ha : 0 ≤ a) (hbc : b ≤ c) : a * b ≤ a * c := by
  have h := IsFAlgebra.mul_nonneg ha (sub_nonneg.mpr hbc); rwa [mul_sub, sub_nonneg] at h

/-- Right multiplication by a nonnegative element in an $f$-algebra is monotone. -/
theorem mul_mono_right {a b c : F} (hbc : b ≤ c) (ha : 0 ≤ a) : b * a ≤ c * a := by
  have h := IsFAlgebra.mul_nonneg (sub_nonneg.mpr hbc) ha; rwa [sub_mul, sub_nonneg] at h

/-- Monotonicity of multiplication on both sides in an $f$-algebra. -/
theorem mul_le_mul {a b c d : F} (hac : a ≤ c) (hbd : b ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b ≤ c * d := (mul_mono_right hac hb).trans (mul_mono_left hc hbd)

private lemma mul_self_eq_posPart_add_negPart (x : F) : x * x = x⁺ * x⁺ + x⁻ * x⁻ := by
  conv_lhs => rw [← posPart_sub_negPart x]
  rw [sub_mul, mul_sub, mul_sub, posPart_mul_negPart, negPart_mul_posPart, sub_zero, zero_sub,
    sub_neg_eq_add]

/-- Squares of arbitrary elements in an $f$-algebra are nonnegative. -/
theorem mul_self_nonneg (x : F) : 0 ≤ x * x :=
  (mul_self_eq_posPart_add_negPart x).symm ▸ add_nonneg
    (IsFAlgebra.mul_nonneg (posPart_nonneg x) (posPart_nonneg x))
    (IsFAlgebra.mul_nonneg (negPart_nonneg x) (negPart_nonneg x))

/-- In any $f$-algebra, `|x| * |x| = x * x`. -/
@[simp] theorem mul_self_abs (x : F) : |x| * |x| = x * x := by
  rw [← posPart_add_negPart x, add_mul, mul_add, mul_add, posPart_mul_negPart,
    negPart_mul_posPart, add_zero, zero_add, ← mul_self_eq_posPart_add_negPart]

/-- Left multiplication by a nonnegative element distributes over binary suprema. -/
theorem mul_sup_of_nonneg {a b c : F} (hc : 0 ≤ c) : c * (a ⊔ b) = (c * a) ⊔ (c * b) :=
  map_sup_of_disj (AddMonoidHom.mulLeft c) (fun _ _ h ↦ IsFAlgebra.mul_left_inf_eq_zero h hc) a b

/-- Right multiplication by a nonnegative element distributes over binary suprema. -/
theorem sup_mul_of_nonneg {a b c : F} (hc : 0 ≤ c) : (a ⊔ b) * c = (a * c) ⊔ (b * c) :=
  map_sup_of_disj (AddMonoidHom.mulRight c) (fun _ _ h ↦ IsFAlgebra.mul_right_inf_eq_zero h hc) a b

/-- Left multiplication by a nonnegative element distributes over binary infima. -/
theorem mul_inf_of_nonneg {a b c : F} (hc : 0 ≤ c) : c * (a ⊓ b) = (c * a) ⊓ (c * b) :=
  neg_injective (by rw [← mul_neg, neg_inf, mul_sup_of_nonneg hc, mul_neg, mul_neg, neg_inf])

/-- Right multiplication by a nonnegative element distributes over binary infima. -/
theorem inf_mul_of_nonneg {a b c : F} (hc : 0 ≤ c) : (a ⊓ b) * c = (a * c) ⊓ (b * c) :=
  neg_injective (by rw [← neg_mul, neg_inf, sup_mul_of_nonneg hc, neg_mul, neg_mul, neg_inf])

/-- In any $f$-algebra, `|x * y| = |x| * |y|`. -/
theorem abs_mul (x y : F) : |x * y| = |x| * |y| := by
  set u := x⁺ * y⁺ + x⁻ * y⁻; set v := x⁺ * y⁻ + x⁻ * y⁺
  have hpp := IsFAlgebra.mul_nonneg (posPart_nonneg x) (posPart_nonneg y)
  have hnn := IsFAlgebra.mul_nonneg (negPart_nonneg x) (negPart_nonneg y)
  have hpn := IsFAlgebra.mul_nonneg (posPart_nonneg x) (negPart_nonneg y)
  have hnp := IsFAlgebra.mul_nonneg (negPart_nonneg x) (posPart_nonneg y)
  have huv : u ⊓ v = 0 := le_antisymm ((inf_add_le_add_inf hpp hnn (add_nonneg hpn hnp)).trans <|
    (add_le_add (by simpa only [inf_comm _ (x⁺ * y⁺)] using inf_add_le_add_inf hpn hnp hpp)
      (by simpa only [inf_comm _ (x⁻ * y⁻)] using inf_add_le_add_inf hpn hnp hnn)).trans_eq (by
        rw [← mul_inf_of_nonneg (posPart_nonneg x), ← inf_mul_of_nonneg (posPart_nonneg y),
          ← inf_mul_of_nonneg (negPart_nonneg y), ← mul_inf_of_nonneg (negPart_nonneg x),
          inf_comm x⁻, inf_comm y⁻, posPart_inf_negPart_eq_zero, posPart_inf_negPart_eq_zero]
        simp only [mul_zero, zero_mul, add_zero]))
    (le_inf (add_nonneg hpp hnn) (add_nonneg hpn hnp))
  obtain ⟨hpos, hneg⟩ := (posPart_and_negPart_eq_iff (g := x * y) (a := u) (b := v)).mp ⟨huv, by
    conv_lhs => rw [← posPart_sub_negPart x, ← posPart_sub_negPart y]
    rw [sub_mul, mul_sub, mul_sub]; dsimp only [u, v]; abel⟩
  rw [← posPart_add_negPart (x * y), ← hpos, ← hneg, ← posPart_add_negPart x,
    ← posPart_add_negPart y, add_mul, mul_add, mul_add]; dsimp only [u, v]; abel
end BasicProperties

section Commutativity
private lemma lattice_abs_eq_zero {F : Type*} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    {x : F} (h : |x| = 0) : x = 0 :=
  le_antisymm ((le_abs_self x).trans h.le) (neg_nonpos.mp ((neg_le_abs x).trans h.le))

private lemma lattice_abs_sum_le {F ι : Type*} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    (s : Finset ι) (f : ι → F) : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := by
  classical induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (abs_add_le _ _).trans (by gcongr)

private def slice {F : Type*} [AddCommGroup F] [Lattice F] (n : ℕ) (u w : F) (k : ℕ) : F :=
  (n • w - k • u)⁺ ⊓ u

private lemma slice_antitone {F : Type*} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    {u : F} (hu : 0 ≤ u) (n : ℕ) (w : F) (k : ℕ) : slice n u w (k + 1) ≤ slice n u w k :=
  inf_le_inf_right u (posPart_mono (by rw [succ_nsmul, sub_add_eq_sub_sub]; exact sub_le_self _ hu))

private lemma posPart_sub_shift {F : Type*} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    {u : F} (hu : 0 ≤ u) (n : ℕ) (w : F) (k : ℕ) :
    ((n • w - k • u)⁺ - u)⁺ = (n • w - (k + 1) • u)⁺ := by
  rw [posPart_def, posPart_def, posPart_def, sup_sub, zero_sub, sup_assoc,
    sup_eq_right.mpr (neg_nonpos.mpr hu), succ_nsmul, sub_add_eq_sub_sub]

private lemma sum_slice {F : Type*} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    {u w : F} (hw : 0 ≤ w) (hwu : w ≤ u) (n : ℕ) : ∑ k ∈ Finset.range n, slice n u w k = n • w := by
  simp_rw [show ∀ k : ℕ, slice n u w k = (n • w - k • u)⁺ - (n • w - (k + 1) • u)⁺ from fun k ↦ by
    rw [← show (n • w - k • u)⁺ - slice n u w k = (n • w - (k + 1) • u)⁺ by
      rw [slice, sub_inf, sub_self, sup_comm, ← posPart_def, posPart_sub_shift (hw.trans hwu)],
      sub_sub_cancel]]
  rw [Finset.sum_range_sub' (fun k ↦ (n • w - k • u)⁺) n, zero_nsmul, sub_zero,
    posPart_eq_self.mpr (nsmul_nonneg hw n),
    posPart_eq_zero.mpr (sub_nonpos.mpr (nsmul_le_nsmul_right hwu n)), sub_zero]

private lemma u_sub_slice_inf_slice_succ {F : Type*} [AddCommGroup F] [Lattice F]
    [IsOrderedAddMonoid F] {u : F} (hu : 0 ≤ u) (n : ℕ) (w : F) (k : ℕ) :
    (u - slice n u w k) ⊓ slice n u w (k + 1) = 0 := by
  refine le_antisymm ?_ (le_inf (sub_nonneg.mpr inf_le_right) (le_inf (posPart_nonneg _) hu))
  rw [show u - slice n u w k = ((n • w - k • u)⁺ - u)⁻ by
    rw [slice, sub_inf, sub_self, negPart_def, neg_sub, sup_comm]]
  exact (inf_le_inf_left _ (show slice n u w (k + 1) ≤ ((n • w - k • u)⁺ - u)⁺ by
    rw [slice, posPart_sub_shift hu]; exact inf_le_left)).trans
      (by rw [inf_comm, posPart_inf_negPart_eq_zero])

/-- **Zaanen's commutativity theorem**: every Archimedean $f$-algebra is commutative. -/
theorem IsFAlgebra.mul_comm {F : Type*} [NonUnitalRing F] [Lattice F] [IsOrderedAddMonoid F]
    [IsArchimedeanLatticeGroup F] [IsFAlgebra F] (x y : F) : x * y = y * x := by
  have hle : ∀ ⦃w u : F⦄, 0 ≤ w → w ≤ u → u * w = w * u := fun w u hw hwu ↦ by
    have hu : 0 ≤ u := hw.trans hwu
    refine sub_eq_zero.mp <| lattice_abs_eq_zero <|
      IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le
        (abs_nonneg _) (nsmul_nonneg (mul_self_nonneg u) 2) fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn; · simpa using nsmul_nonneg (mul_self_nonneg u) 2
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    set s := slice (m + 1) u w; have hs0 : ∀ k, 0 ≤ s k := fun _ ↦ le_inf (posPart_nonneg _) hu
    have hIcc : ∀ {a b c d : F}, c ≤ a → a ≤ d → c ≤ b → b ≤ d → |a - b| ≤ d - c :=
      fun hca had hcb hbd ↦
        abs_le'.mpr ⟨sub_le_sub had hcb, (neg_sub _ _).trans_le (sub_le_sub hbd hca)⟩
    have hstep : ∀ k, |u * s (k + 1) - s (k + 1) * u| ≤ s k * s k - s (k + 1) * s (k + 1) :=
      fun k ↦ by
        have hd := u_sub_slice_inf_slice_succ hu (m + 1) w k
        exact hIcc (mul_mono_right inf_le_right (hs0 (k + 1)))
          ((sub_eq_zero.mp (sub_mul u (s k) (s (k + 1)) ▸ mul_eq_zero_of_inf_eq_zero hd) :
              u * s (k + 1) = s k * s (k + 1)) ▸
            mul_mono_left (hs0 k) (slice_antitone hu (m + 1) w k))
          (mul_mono_left (hs0 (k + 1)) inf_le_right)
          ((sub_eq_zero.mp (mul_sub (s (k + 1)) u (s k) ▸
              mul_eq_zero_of_inf_eq_zero (by rw [inf_comm, hd])) :
              s (k + 1) * u = s (k + 1) * s k) ▸
            mul_mono_right (slice_antitone hu (m + 1) w k) (hs0 k))
    have h0 : |u * s 0 - s 0 * u| ≤ u * u := by
      simpa only [sub_zero] using hIcc (IsFAlgebra.mul_nonneg hu (hs0 0))
        (mul_mono_left hu inf_le_right) (IsFAlgebra.mul_nonneg (hs0 0) hu)
        (mul_mono_right inf_le_right hu)
    calc (m + 1) • |u * w - w * u|
        = |∑ k ∈ Finset.range (m + 1), (u * s k - s k * u)| := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_slice hw hwu (m + 1),
            mul_nsmul_right, nsmul_mul_left, ← nsmul_sub, abs_nsmul_of_addGroup]
      _ ≤ |u * s 0 - s 0 * u| + ∑ k ∈ Finset.range m, |u * s (k + 1) - s (k + 1) * u| :=
          (lattice_abs_sum_le _ _).trans_eq (by rw [Finset.sum_range_succ', add_comm])
      _ ≤ u * u + (s 0 * s 0 - s m * s m) := (add_le_add h0 (Finset.sum_le_sum fun k _ ↦ hstep k)
          ).trans_eq (by rw [Finset.sum_range_sub' (fun k ↦ s k * s k) m])
      _ ≤ 2 • (u * u) := by
          rw [two_nsmul]; gcongr
          exact (sub_le_self _ (mul_self_nonneg _)).trans
            (mul_le_mul inf_le_right inf_le_right (hs0 0) hu)
  have hnn : ∀ ⦃a b : F⦄, 0 ≤ a → 0 ≤ b → a * b = b * a := fun a b ha hb ↦ by
    simpa [add_mul, mul_add] using (hle ha (le_add_of_nonneg_right hb)).symm
  conv_lhs => rw [← posPart_sub_negPart x, ← posPart_sub_negPart y]
  conv_rhs => rw [← posPart_sub_negPart x, ← posPart_sub_negPart y]
  rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub,
    hnn (posPart_nonneg x) (posPart_nonneg y), hnn (posPart_nonneg x) (negPart_nonneg y),
    hnn (negPart_nonneg x) (posPart_nonneg y), hnn (negPart_nonneg x) (negPart_nonneg y)]; abel
end Commutativity

section SemiprimeFAlgebra
/-- A *semiprime $f$-algebra* is an $f$-algebra with no nonzero square-zero elements. -/
class IsSemiprimeFAlgebra (F : Type*) [NonUnitalRing F] [Lattice F] : Prop extends
    IsFAlgebra F where
  /-- Absence of nonzero square-zero elements. -/
  eq_zero_of_mul_self_eq_zero : ∀ ⦃x : F⦄, x * x = 0 → x = 0

/-- Unfolding characterization of `VectorLattice.IsSemiprimeFAlgebra`. -/
@[simp, grind =] theorem isSemiprimeFAlgebra_iff {F : Type*} [NonUnitalRing F] [Lattice F] :
    IsSemiprimeFAlgebra F ↔ IsFAlgebra F ∧ ∀ ⦃x : F⦄, x * x = 0 → x = 0 :=
  ⟨fun h ↦ ⟨h.toIsFAlgebra, h.eq_zero_of_mul_self_eq_zero⟩,
    fun ⟨hF, h0⟩ ↦ { toIsFAlgebra := hF, eq_zero_of_mul_self_eq_zero := h0 }⟩

/-- `ℝ` is a semiprime $f$-algebra. -/
instance instIsSemiprimeFAlgebraReal : IsSemiprimeFAlgebra ℝ where
  eq_zero_of_mul_self_eq_zero _ hx := mul_self_eq_zero.mp hx

/-- Binary products of semiprime $f$-algebras are semiprime $f$-algebras. -/
instance instIsSemiprimeFAlgebraProd {F G : Type*} [NonUnitalRing F] [Lattice F]
    [IsSemiprimeFAlgebra F] [NonUnitalRing G] [Lattice G] [IsSemiprimeFAlgebra G] :
    IsSemiprimeFAlgebra (F × G) where
  eq_zero_of_mul_self_eq_zero _ hx := Prod.ext
    (IsSemiprimeFAlgebra.eq_zero_of_mul_self_eq_zero (congrArg Prod.fst hx))
    (IsSemiprimeFAlgebra.eq_zero_of_mul_self_eq_zero (congrArg Prod.snd hx))

/-- In any unital semiprime $f$-algebra, `IsReduced` holds. -/
theorem IsSemiprimeFAlgebra.toIsReduced {F : Type*} [Ring F] [Lattice F] [IsSemiprimeFAlgebra F] :
    IsReduced F := ⟨fun x ⟨n, hn⟩ ↦ by
  have hpow2 : ∀ k : ℕ, ∀ y : F, y ^ 2 ^ k = 0 → y = 0 := fun k ↦ by
    induction k with | zero => exact fun _ hy ↦ by simpa using hy | succ k ih =>
      exact fun y hy ↦ ih y (IsSemiprimeFAlgebra.eq_zero_of_mul_self_eq_zero
        (by rw [← sq]; rwa [Nat.pow_succ, pow_mul] at hy))
  exact hpow2 n x (pow_eq_zero_of_le (Nat.lt_pow_self one_lt_two).le hn)⟩

/-- Any reduced unital $f$-algebra is a semiprime $f$-algebra. -/
theorem IsSemiprimeFAlgebra.of_isReduced {F : Type*} [Ring F] [Lattice F] [IsFAlgebra F]
    [IsReduced F] : IsSemiprimeFAlgebra F where
  eq_zero_of_mul_self_eq_zero _ hx := eq_zero_of_pow_eq_zero (n := 2) (by rwa [sq])

private lemma mul_eq_zero_of_mul_self_eq_zero {F : Type*} [NonUnitalRing F] [Lattice F]
    [IsOrderedAddMonoid F] [IsArchimedeanLatticeGroup F] [IsFAlgebra F] {u z : F}
    (hu : 0 ≤ u) (huu : u * u = 0) (hz : 0 ≤ z) : u * z = 0 := by
  refine IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (IsFAlgebra.mul_nonneg hu hz)
    (IsFAlgebra.mul_nonneg hz hz) fun n ↦ ?_
  set p := (n • u - z)⁺; set q := (n • u - z)⁻
  have hpu : p ≤ n • u := sup_le (sub_le_self _ hz) (nsmul_nonneg hu n)
  have hnu_sq : (n • u) * (n • u) = 0 := by
    rw [nsmul_mul_left, mul_nsmul_right, huu, nsmul_zero, nsmul_zero]
  have hpz : p * z = 0 := by
    have h1 : p * (n • u) = 0 := le_antisymm
      ((mul_mono_right hpu (nsmul_nonneg hu n)).trans_eq hnu_sq)
      (IsFAlgebra.mul_nonneg (posPart_nonneg _) (nsmul_nonneg hu n))
    have h2 : p * p = 0 := le_antisymm
      ((mul_le_mul hpu hpu (posPart_nonneg _) (nsmul_nonneg hu n)).trans_eq hnu_sq)
      (mul_self_nonneg p)
    rw [show z = n • u - (p - q) by rw [posPart_sub_negPart, sub_sub_cancel],
      mul_sub, mul_sub, h1, h2, posPart_mul_negPart, sub_zero, sub_zero]
  exact (nsmul_mul_left n u z).symm.trans_le
    ((mul_mono_right (sub_le_iff_le_add'.mp (le_posPart _) : n • u ≤ z + p) hz).trans_eq
      (by rw [add_mul, hpz, add_zero]))

/-- Every unital Archimedean $f$-algebra is automatically semiprime. -/
theorem IsFAlgebra.toIsSemiprimeFAlgebra_of_ring {F : Type*} [Ring F] [Lattice F]
    [IsOrderedAddMonoid F] [IsArchimedeanLatticeGroup F] [IsFAlgebra F] :
    IsSemiprimeFAlgebra F where
  eq_zero_of_mul_self_eq_zero x hx := lattice_abs_eq_zero <| by
    simpa using mul_eq_zero_of_mul_self_eq_zero (abs_nonneg x) ((mul_self_abs x).trans hx)
      (by simpa using mul_self_nonneg (1 : F) : (0 : F) ≤ 1)

section SquareOrder
variable {F : Type*} [NonUnitalRing F] [Lattice F] [IsOrderedAddMonoid F] [IsSemiprimeFAlgebra F]
/-- **Zaanen–Beukers–Huijsmans**: in a semiprime $f$-algebra, `a ≤ b ↔ a * a ≤ b * b` (nonneg). -/
theorem le_iff_mul_self_le {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : a ≤ b ↔ a * a ≤ b * b := by
  refine ⟨fun hab ↦ mul_le_mul hab hab ha hb, fun hsq ↦ ?_⟩
  set m := a ⊓ b; set c := a - m; set d := b - m
  have hm0 : 0 ≤ m := le_inf ha hb; have hc0 : 0 ≤ c := sub_nonneg.mpr inf_le_left
  have hcd : c ⊓ d = 0 := by rw [← inf_sub, sub_self]
  have hcb2 : c * (b * b) = c * (m * m) := by
    rw [show b = m + d from (add_sub_cancel m b).symm]
    simp only [add_mul, mul_add, ← mul_assoc, mul_eq_zero_of_inf_eq_zero hcd, zero_mul,
      mul_eq_zero_of_inf_eq_zero (IsFAlgebra.mul_right_inf_eq_zero hcd hm0), add_zero]
  have hca2 : c * (m * m) + c * c * c ≤ c * (a * a) := by
    rw [show c * (a * a) = c * (m * m) + (c * m * c + c * c * m) + c * c * c by
      rw [show a = m + c from (add_sub_cancel m a).symm, mul_add, add_mul, add_mul, mul_add,
        mul_add, mul_add]; simp only [mul_assoc]; abel]
    exact add_le_add_left (le_add_of_nonneg_right (add_nonneg
      (IsFAlgebra.mul_nonneg (IsFAlgebra.mul_nonneg hc0 hm0) hc0)
      (IsFAlgebra.mul_nonneg (mul_self_nonneg c) hm0))) (c * c * c)
  have hle := hca2.trans ((mul_mono_left hc0 hsq).trans_eq hcb2)
  have hccc0 : c * c * c = 0 := le_antisymm (by simpa using add_le_add_left hle (-(c * (m * m))))
    (IsFAlgebra.mul_nonneg (mul_self_nonneg c) hc0)
  have hcc : c * c = 0 :=
    IsSemiprimeFAlgebra.eq_zero_of_mul_self_eq_zero (by rw [← mul_assoc, hccc0, zero_mul])
  exact inf_eq_left.mp (sub_eq_zero.mp (IsSemiprimeFAlgebra.eq_zero_of_mul_self_eq_zero hcc)).symm

/-- In a semiprime $f$-algebra, `a = b ↔ a * a = b * b` for nonnegative `a, b`. -/
theorem eq_iff_mul_self_eq {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : a = b ↔ a * a = b * b := by
  simp only [le_antisymm_iff, le_iff_mul_self_le ha hb, le_iff_mul_self_le hb ha]

/-- Unital `^ 2` version of `VectorLattice.le_iff_mul_self_le`. -/
theorem le_iff_sq_le_sq {R : Type*} [Ring R] [Lattice R] [IsOrderedAddMonoid R]
    [IsSemiprimeFAlgebra R] {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : a ≤ b ↔ a ^ 2 ≤ b ^ 2 := by
  simpa only [sq] using le_iff_mul_self_le ha hb

/-- Unital `^ 2` version of `VectorLattice.eq_iff_mul_self_eq`. -/
theorem eq_iff_sq_eq_sq {R : Type*} [Ring R] [Lattice R] [IsOrderedAddMonoid R]
    [IsSemiprimeFAlgebra R] {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : a = b ↔ a ^ 2 = b ^ 2 := by
  simpa only [sq] using eq_iff_mul_self_eq ha hb
end SquareOrder

section PosSqrtAPI
/-- Existence of a nonnegative square root `b ≥ 0` with `b * b = a`. -/
def HasPosSqrt {F : Type*} [Mul F] [Zero F] [LE F] (a : F) : Prop := ∃ b : F, 0 ≤ b ∧ b * b = a

/-- Definitional unfolding of `VectorLattice.HasPosSqrt`. -/
lemma hasPosSqrt_def {F : Type*} [Mul F] [Zero F] [LE F] (a : F) :
    HasPosSqrt a = ∃ b : F, 0 ≤ b ∧ b * b = a := rfl

/-- Characterization of `VectorLattice.HasPosSqrt`. -/
@[simp, grind =] theorem hasPosSqrt_iff {F : Type*} [Mul F] [Zero F] [LE F] {a : F} :
    HasPosSqrt a ↔ ∃ b : F, 0 ≤ b ∧ b * b = a := Iff.rfl

/-- Canonical nonnegative square root `posSqrt a` of `a`, defaulting to `0` if none exists. -/
noncomputable def posSqrt {F : Type*} [Mul F] [Zero F] [LE F] (a : F) : F := by
  classical exact if h : HasPosSqrt a then Classical.choose h else 0

/-- Definitional unfolding of `VectorLattice.posSqrt`. -/
lemma posSqrt_def {F : Type*} [Mul F] [Zero F] [LE F] (a : F) :
    posSqrt a = by classical exact if h : HasPosSqrt a then Classical.choose h else 0 := rfl

/-- `posSqrt a` is always nonnegative. -/
theorem posSqrt_nonneg {F : Type*} [Mul F] [Zero F] [Preorder F] (a : F) : 0 ≤ posSqrt a := by
  classical rw [posSqrt_def]; split_ifs with h; exacts [(Classical.choose_spec h).1, le_rfl]

/-- When `HasPosSqrt a` holds, `posSqrt a * posSqrt a = a`. -/
theorem posSqrt_mul_self {F : Type*} [Mul F] [Zero F] [LE F] {a : F} (ha : HasPosSqrt a) :
    posSqrt a * posSqrt a = a := by
  classical rw [posSqrt_def, dite_eq_left_of_eq_true (eq_true ha)]
  exact (Classical.choose_spec ha).2

/-- Unital `^ 2` version of `VectorLattice.posSqrt_mul_self`. -/
theorem posSqrt_sq {R : Type*} [Ring R] [LE R] {a : R} (ha : HasPosSqrt a) : posSqrt a ^ 2 = a := by
  rw [sq, posSqrt_mul_self ha]

/-- In a semiprime $f$-algebra, `posSqrt a` equals any nonnegative element `b` with `b * b = a`. -/
theorem posSqrt_eq_of_mul_self {F : Type*} [NonUnitalRing F] [Lattice F] [IsOrderedAddMonoid F]
    [IsSemiprimeFAlgebra F] {a b : F} (hb : 0 ≤ b) (hab : b * b = a) : posSqrt a = b :=
  (eq_iff_mul_self_eq (posSqrt_nonneg a) hb).mpr ((posSqrt_mul_self ⟨b, hb, hab⟩).trans hab.symm)

/-- In a semiprime $f$-algebra, `posSqrt` is order-reflecting on elements with positive roots. -/
theorem posSqrt_le_posSqrt_iff {F : Type*} [NonUnitalRing F] [Lattice F] [IsOrderedAddMonoid F]
    [IsSemiprimeFAlgebra F] {a b : F} (ha : HasPosSqrt a) (hb : HasPosSqrt b) :
    posSqrt a ≤ posSqrt b ↔ a ≤ b := by
  rw [le_iff_mul_self_le (posSqrt_nonneg a) (posSqrt_nonneg b), posSqrt_mul_self ha,
    posSqrt_mul_self hb]

/-- In a semiprime $f$-algebra, `posSqrt 0 = 0`. -/
@[simp] theorem posSqrt_zero {F : Type*} [NonUnitalRing F] [Lattice F] [IsOrderedAddMonoid F]
    [IsSemiprimeFAlgebra F] : posSqrt (0 : F) = 0 := posSqrt_eq_of_mul_self le_rfl (zero_mul 0)

/-- On `ℝ`, `posSqrt x` coincides with `Real.sqrt x` for every `x : ℝ`. -/
theorem posSqrt_real (x : ℝ) : posSqrt x = Real.sqrt x := by
  rcases le_total 0 x with hx | hx
  · exact posSqrt_eq_of_mul_self (Real.sqrt_nonneg x) (Real.mul_self_sqrt hx)
  · rcases eq_or_lt_of_le hx with rfl | hlt; · rw [posSqrt_zero, Real.sqrt_zero]
    classical rw [posSqrt_def, dite_eq_right_of_eq_false (eq_false fun ⟨b, _, hbb⟩ ↦
      hlt.not_ge (hbb ▸ _root_.mul_self_nonneg b)), Real.sqrt_eq_zero_of_nonpos hx]
end PosSqrtAPI

/-- `ℝ` with zero multiplication, witnessing an Archimedean $f$-algebra that is not semiprime. -/
structure ZeroMulReal where
  /-- Underlying real number. -/
  toReal : ℝ
namespace ZeroMulReal
/-- Extensionality for `ZeroMulReal`. -/
@[ext] theorem ext {x y : ZeroMulReal} (h : x.toReal = y.toReal) : x = y := by
  cases x; cases y; cases h; rfl

/-- Non-unital ring structure on `ZeroMulReal` with zero multiplication. -/
instance instNonUnitalRing : NonUnitalRing ZeroMulReal :=
  let _ : Zero ZeroMulReal := ⟨⟨0⟩⟩
  let _ : Neg ZeroMulReal := ⟨fun x ↦ ⟨-x.toReal⟩⟩
  let _ : Add ZeroMulReal := ⟨fun x y ↦ ⟨x.toReal + y.toReal⟩⟩
  let _ : Sub ZeroMulReal := ⟨fun x y ↦ ⟨x.toReal - y.toReal⟩⟩
  let _ : SMul ℕ ZeroMulReal := ⟨fun n x ↦ ⟨n • x.toReal⟩⟩
  let _ : SMul ℤ ZeroMulReal := ⟨fun z x ↦ ⟨z • x.toReal⟩⟩
  { (show Function.Injective toReal from fun _ _ h ↦ ext h).addCommGroup
      _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) with
    mul := fun _ _ ↦ ⟨0⟩, left_distrib := fun _ _ _ ↦ ext (add_zero (0 : ℝ)).symm,
    right_distrib := fun _ _ _ ↦ ext (add_zero (0 : ℝ)).symm,
    zero_mul := fun _ ↦ rfl, mul_zero := fun _ ↦ rfl, mul_assoc := fun _ _ _ ↦ rfl }

/-- Linear order on `ZeroMulReal` lifted from `ℝ`. -/
noncomputable instance instLinearOrder : LinearOrder ZeroMulReal :=
  LinearOrder.lift' toReal fun _ _ h ↦ ext h

@[simp, grind =] lemma zero_toReal : (0 : ZeroMulReal).toReal = 0 := rfl

@[simp, grind =] lemma mul_eq_zero (x y : ZeroMulReal) : x * y = 0 := rfl

@[simp, grind =] theorem le_iff {x y : ZeroMulReal} : x ≤ y ↔ x.toReal ≤ y.toReal := Iff.rfl

/-- Translation monotonicity on `ZeroMulReal`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid ZeroMulReal where
  add_le_add_left _ _ h c := add_le_add_left (α := ℝ) h c.toReal

/-- `ZeroMulReal` is an Archimedean $\ell$-group. -/
instance instIsArchimedeanLatticeGroup : IsArchimedeanLatticeGroup ZeroMulReal where
  eq_zero_of_forall_nsmul_le _ _ hx hy hb :=
    ext (IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hx hy fun n ↦ hb n)

/-- `ZeroMulReal` is an $f$-algebra. -/
instance instIsFAlgebra : IsFAlgebra ZeroMulReal where
  mul_nonneg _ _ _ _ := le_rfl
  mul_left_inf_eq_zero _ y _ hxy _ := by
    simpa [mul_eq_zero] using inf_of_le_left (hxy ▸ inf_le_right : 0 ≤ y)
  mul_right_inf_eq_zero _ y _ hxy _ := by
    simpa [mul_eq_zero] using inf_of_le_left (hxy ▸ inf_le_right : 0 ≤ y)

/-- `ZeroMulReal` is not a semiprime $f$-algebra. -/
theorem not_isSemiprimeFAlgebra : ¬ IsSemiprimeFAlgebra ZeroMulReal := fun h ↦
  one_ne_zero (congrArg toReal (h.eq_zero_of_mul_self_eq_zero (x := ⟨1⟩) rfl))
end ZeroMulReal
end SemiprimeFAlgebra

section OrderContinuity
private lemma isGLB_mul_aux {F : Type*} [NonUnitalRing F] [Lattice F] [IsOrderedAddMonoid F]
    [IsArchimedeanLatticeGroup F] [Module ℝ F] [PosSMulMono ℝ F]
    {S : Set F} {a : F} (hS : IsGLB S a) (f : F →+ F)
    (hf_mono : ∀ ⦃x y : F⦄, x ≤ y → f x ≤ f y) (hf_inf : ∀ ⦃x y : F⦄, x ⊓ y = 0 → f x ⊓ y = 0)
    (hf_smul : ∀ (r : ℝ) (x : F), f (r • x) = r • f x) : IsGLB (f '' S) (f a) := by
  refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact hf_mono (hS.1 hs), fun b hb ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨_, _⟩
  · have htop : ∀ y : F, y ≤ a := fun y ↦ hS.2 fun _ h ↦ False.elim h
    have h0 : ∀ y : F, y = 0 := fun y ↦ le_antisymm
      (by simpa using add_le_add_left (htop (a + y)) (-a))
      (neg_nonpos.mp (by simpa using add_le_add_left (htop (a - y)) (-a)))
    rw [h0 b, h0 (f a)]
  · set u := (b - f a)⁺
    have hfu0 : 0 ≤ f u := by simpa [map_zero] using hf_mono (posPart_nonneg (b - f a))
    refine sub_nonpos.mp (posPart_eq_zero.mp
      (IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (posPart_nonneg _) hfu0 fun n ↦ ?_))
    rcases Nat.eq_zero_or_pos n with rfl | hn; · simpa using hfu0
    set r : ℝ := (n : ℝ)⁻¹; set c := r • u; set v := (u - r • f u)⁺
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hr_pos : 0 < r := inv_pos.mpr hn_pos
    have hvu : v ≤ u := sup_le (sub_le_self u (smul_nonneg hr_pos.le hfu0)) (posPart_nonneg _)
    have hrv_le_v : r • v ≤ v := by
      simpa only [one_smul] using smul_le_smul_of_nonneg_right
        (inv_le_one_of_one_le₀ (by exact_mod_cast hn) : r ≤ 1) (posPart_nonneg (u - r • f u))
    have hsub_mem : ∀ s ∈ S, a + r • v ≤ s := fun s hs ↦ by
      set x := s - a; have hx0 : 0 ≤ x := sub_nonneg.mpr (hS.1 hs)
      set p := (x - c)⁺; set q := (x - c)⁻
      have hux : u ≤ f x := sup_le
        (by simpa only [x, map_sub] using sub_le_sub_right (hb ⟨s, hs, rfl⟩) (f a))
        (by simpa [map_zero] using hf_mono hx0)
      have hfx : f x ≤ r • f u + f p := by
        rw [show f x = f (x ⊓ c) + f p by
          rw [← map_add, show (x ⊓ c) + p = x by
            rw [show p = x - (x ⊓ c) by rw [sub_inf, sub_self, sup_comm, ← posPart_def],
              add_sub_cancel]]]
        exact add_le_add_left (hf_smul r u ▸ hf_mono inf_le_right) (f p)
      have hrvq : (r • v) ⊓ (c - x)⁺ = 0 := by
        simpa only [q, negPart_def, neg_sub, ← posPart_def] using (le_antisymm
          ((inf_le_inf_right q (hrv_le_v.trans (sup_le (sub_le_iff_le_add'.mpr (hux.trans hfx))
            (by simpa [map_zero] using hf_mono (posPart_nonneg _))))).trans
            (hf_inf (posPart_inf_negPart_eq_zero (x - c))).le)
          (le_inf (smul_nonneg hr_pos.le (posPart_nonneg _)) (negPart_nonneg _)) : (r • v) ⊓ q = 0)
      exact add_le_of_le_sub_left (sub_nonpos.mp (posPart_eq_zero.mp (le_antisymm ((le_inf
        (sup_le (sub_le_self _ hx0) (smul_nonneg hr_pos.le (posPart_nonneg _)))
        (posPart_mono (sub_le_sub_right (smul_le_smul_of_nonneg_left hvu hr_pos.le) x))).trans
          hrvq.le) (posPart_nonneg _))))
    have hv0 : v = 0 := le_antisymm (le_of_smul_le_smul_left
      (by simpa [smul_zero] using (by simpa using add_le_add_left (hS.2 hsub_mem) (-a) : r • v ≤ 0))
        hr_pos) (posPart_nonneg _)
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    simpa only [r, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul] using
      smul_le_smul_of_nonneg_left (sub_nonpos.mp (posPart_eq_zero.mp hv0)) hn_pos.le

/-- **Order continuity of left multiplication**: `w * ·` (`w ≥ 0`) preserves GLBs. -/
theorem IsFAlgebra.isGLB_mul_left {F : Type*} [NonUnitalRing F] [Lattice F] [IsOrderedAddMonoid F]
    [IsArchimedeanLatticeGroup F] [IsFAlgebra F] [Module ℝ F] [PosSMulMono ℝ F]
    [SMulCommClass ℝ F F] {S : Set F} {a w : F} (hS : IsGLB S a) (hw : 0 ≤ w) :
    IsGLB ((w * ·) '' S) (w * a) :=
  isGLB_mul_aux hS (AddMonoidHom.mulLeft w) (fun _ _ h ↦ mul_mono_left hw h)
    (fun _ _ h ↦ IsFAlgebra.mul_left_inf_eq_zero h hw) (fun r x ↦ mul_smul_comm r w x)

/-- **Order continuity of right multiplication**: `· * w` (`w ≥ 0`) preserves GLBs. -/
theorem IsFAlgebra.isGLB_mul_right {F : Type*} [NonUnitalRing F] [Lattice F] [IsOrderedAddMonoid F]
    [IsArchimedeanLatticeGroup F] [IsFAlgebra F] [Module ℝ F] [PosSMulMono ℝ F]
    [IsScalarTower ℝ F F] {S : Set F} {a w : F} (hS : IsGLB S a) (hw : 0 ≤ w) :
    IsGLB ((· * w) '' S) (a * w) :=
  isGLB_mul_aux hS (AddMonoidHom.mulRight w) (fun _ _ h ↦ mul_mono_right h hw)
    (fun _ _ h ↦ IsFAlgebra.mul_right_inf_eq_zero h hw) (fun r x ↦ smul_mul_assoc r x w)
end OrderContinuity

section SqrtClosedFAlgebra
/-- A semiprime $f$-algebra is *square-root closed* if every `a ≥ 0` has a square root `≥ 0`. -/
class IsSqrtClosedFAlgebra (F : Type*) [NonUnitalRing F] [Lattice F] : Prop extends
    IsSemiprimeFAlgebra F where
  /-- Existence of nonnegative square roots on the positive cone. -/
  hasPosSqrt : ∀ ⦃a : F⦄, 0 ≤ a → HasPosSqrt a

/-- Unfolding characterization of `VectorLattice.IsSqrtClosedFAlgebra`. -/
@[simp, grind =] theorem isSqrtClosedFAlgebra_iff {F : Type*} [NonUnitalRing F] [Lattice F] :
    IsSqrtClosedFAlgebra F ↔ IsSemiprimeFAlgebra F ∧ ∀ ⦃a : F⦄, 0 ≤ a → HasPosSqrt a :=
  ⟨fun h ↦ ⟨h.toIsSemiprimeFAlgebra, h.hasPosSqrt⟩,
    fun ⟨hS, hsq⟩ ↦ { toIsSemiprimeFAlgebra := hS, hasPosSqrt := hsq }⟩

/-- `ℝ` is a square-root-closed $f$-algebra. -/
instance instIsSqrtClosedFAlgebraReal : IsSqrtClosedFAlgebra ℝ where
  hasPosSqrt _ ha := ⟨Real.sqrt _, Real.sqrt_nonneg _, Real.mul_self_sqrt ha⟩

/-- Binary products of square-root-closed $f$-algebras are square-root closed. -/
instance instIsSqrtClosedFAlgebraProd {F G : Type*} [NonUnitalRing F] [Lattice F]
    [IsSqrtClosedFAlgebra F] [NonUnitalRing G] [Lattice G] [IsSqrtClosedFAlgebra G] :
    IsSqrtClosedFAlgebra (F × G) where
  hasPosSqrt _ ha :=
    let ⟨b1, hb1, h1⟩ := IsSqrtClosedFAlgebra.hasPosSqrt ha.1
    let ⟨b2, hb2, h2⟩ := IsSqrtClosedFAlgebra.hasPosSqrt ha.2
    ⟨(b1, b2), ⟨hb1, hb2⟩, Prod.ext h1 h2⟩

/-- Real sequences decaying at least as fast as `C / (n + 1)`, witnessing an Archimedean
semiprime $f$-algebra that is not square-root closed. -/
def InvDecaySeq : Type := {f : ℕ → ℝ // ∃ C : ℝ, ∀ n : ℕ, |f n| ≤ C / (n + 1 : ℝ)}
namespace InvDecaySeq
/-- Construct an `InvDecaySeq` from a sequence and its `O(1 / (n + 1))` bound. -/
def mk (f : ℕ → ℝ) (hf : ∃ C : ℝ, ∀ n : ℕ, |f n| ≤ C / (n + 1 : ℝ)) : InvDecaySeq := ⟨f, hf⟩

/-- Underlying sequence `ℕ → ℝ` of an element of `InvDecaySeq`. -/
def val (f : InvDecaySeq) : ℕ → ℝ := Subtype.val f

/-- Bound certificate for `InvDecaySeq`. -/
theorem bound (f : InvDecaySeq) : ∃ C : ℝ, ∀ n : ℕ, |f.val n| ≤ C / (n + 1 : ℝ) := f.property

/-- Extensionality for `InvDecaySeq`. -/
@[ext] theorem ext {f g : InvDecaySeq} (h : ∀ n : ℕ, f.val n = g.val n) : f = g :=
  Subtype.ext (funext h)

/-- Pointwise `NonUnitalRing` structure on `InvDecaySeq`. -/
instance instNonUnitalRing : NonUnitalRing InvDecaySeq :=
  let _ : Zero InvDecaySeq := ⟨mk 0 ⟨0, fun _ ↦ by simp⟩⟩
  let _ : Add InvDecaySeq := ⟨fun f g ↦ mk (f.val + g.val) <|
    let ⟨C1, h1⟩ := f.bound; let ⟨C2, h2⟩ := g.bound
    ⟨C1 + C2, fun n ↦ (abs_add_le _ _).trans (add_div C1 C2 _ ▸ add_le_add (h1 n) (h2 n))⟩⟩
  let _ : Neg InvDecaySeq := ⟨fun f ↦ mk (-f.val) <|
    let ⟨C, h⟩ := f.bound; ⟨C, fun n ↦ by simpa [abs_neg] using h n⟩⟩
  let _ : Sub InvDecaySeq := ⟨fun f g ↦ mk (f.val - g.val) <|
    let ⟨C1, h1⟩ := f.bound; let ⟨C2, h2⟩ := g.bound
    ⟨C1 + C2, fun n ↦ (abs_sub _ _).trans (add_div C1 C2 _ ▸ add_le_add (h1 n) (h2 n))⟩⟩
  let _ : SMul ℕ InvDecaySeq := ⟨fun k f ↦ mk (k • f.val) <|
    let ⟨C, h⟩ := f.bound; ⟨k * C, fun n ↦ by
      simpa [nsmul_eq_mul, _root_.abs_mul, Nat.abs_cast, mul_div_assoc] using
        _root_.mul_le_mul_of_nonneg_left (h n) (Nat.cast_nonneg k)⟩⟩
  let _ : SMul ℤ InvDecaySeq := ⟨fun z f ↦ mk (z • f.val) <|
    let ⟨C, h⟩ := f.bound; ⟨|z| * C, fun n ↦ by
      simpa [zsmul_eq_mul, _root_.abs_mul, Int.cast_abs, mul_div_assoc] using
        _root_.mul_le_mul_of_nonneg_left (h n) (abs_nonneg (z : ℝ))⟩⟩
  { (show Function.Injective val from fun _ _ h ↦ ext (congrFun h)).addCommGroup _ rfl
      (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) with
    mul := fun f g ↦ mk (fun n ↦ f.val n * g.val n) <| by
      obtain ⟨C1, h1⟩ := f.bound; obtain ⟨C2, h2⟩ := g.bound
      have hC1 : 0 ≤ C1 := (abs_nonneg _).trans (by simpa using h1 0)
      have hC2 : 0 ≤ C2 := (abs_nonneg _).trans (by simpa using h2 0)
      exact ⟨C1 * C2, fun n ↦ ((_root_.abs_mul _ _).trans_le
        (_root_.mul_le_mul (h1 n) (h2 n) (abs_nonneg _) (by positivity))).trans <|
        (_root_.mul_le_mul_of_nonneg_left
          (div_le_self hC2 (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity)).trans_eq
            (by ring)⟩,
    left_distrib := fun _ _ _ ↦ ext fun _ ↦ mul_add _ _ _,
    right_distrib := fun _ _ _ ↦ ext fun _ ↦ add_mul _ _ _,
    zero_mul := fun _ ↦ ext fun _ ↦ zero_mul _, mul_zero := fun _ ↦ ext fun _ ↦ mul_zero _,
    mul_assoc := fun _ _ _ ↦ ext fun _ ↦ mul_assoc _ _ _ }

/-- Pointwise lattice structure on `InvDecaySeq`. -/
instance instLattice : Lattice InvDecaySeq :=
  let hb (f g : InvDecaySeq) (h : ℕ → ℝ) (hc : ∀ n, h n = f.val n ∨ h n = g.val n) :
      ∃ C : ℝ, ∀ n : ℕ, |h n| ≤ C / (n + 1 : ℝ) := by
    obtain ⟨C1, h1⟩ := f.bound; obtain ⟨C2, h2⟩ := g.bound; refine ⟨max C1 C2, fun n ↦ ?_⟩
    rcases hc n with heq | heq <;> rw [heq]
    · exact (h1 n).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (h2 n).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  { PartialOrder.lift val (fun _ _ h ↦ ext (congrFun h)) with
    sup := fun f g ↦ mk (f.val ⊔ g.val) (hb f g _ fun n ↦ max_choice (f.val n) (g.val n)),
    inf := fun f g ↦ mk (f.val ⊓ g.val) (hb f g _ fun n ↦ min_choice (f.val n) (g.val n)),
    le_sup_left := fun _ _ _ ↦ le_sup_left, le_sup_right := fun _ _ _ ↦ le_sup_right,
    sup_le := fun _ _ _ h1 h2 n ↦ sup_le (h1 n) (h2 n),
    inf_le_left := fun _ _ _ ↦ inf_le_left, inf_le_right := fun _ _ _ ↦ inf_le_right,
    le_inf := fun _ _ _ h1 h2 n ↦ le_inf (h1 n) (h2 n) }

@[simp, grind =] lemma mk_val (f : ℕ → ℝ) (hf : ∃ C : ℝ, ∀ n : ℕ, |f n| ≤ C / (n + 1 : ℝ)) :
    (mk f hf).val = f := rfl

@[simp, grind =] lemma val_zero (n : ℕ) : (0 : InvDecaySeq).val n = 0 := rfl

@[simp, grind =] lemma val_mul (f g : InvDecaySeq) (n : ℕ) :
    (f * g).val n = f.val n * g.val n := rfl

@[simp, grind =] theorem le_iff {f g : InvDecaySeq} : f ≤ g ↔ ∀ n : ℕ, f.val n ≤ g.val n := Iff.rfl

/-- Pointwise translation monotonicity on `InvDecaySeq`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid InvDecaySeq where
  add_le_add_left _ _ h c n := add_le_add_left (h n) (c.val n)

/-- `InvDecaySeq` is an Archimedean $\ell$-group. -/
instance instIsArchimedeanLatticeGroup : IsArchimedeanLatticeGroup InvDecaySeq where
  eq_zero_of_forall_nsmul_le _ _ hx hy hb := ext fun n ↦
    IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (hx n) (hy n) fun k ↦ hb k n

/-- `InvDecaySeq` is a semiprime $f$-algebra. -/
instance instIsSemiprimeFAlgebra : IsSemiprimeFAlgebra InvDecaySeq where
  mul_nonneg _ _ hx hy n := _root_.mul_nonneg (hx n) (hy n)
  mul_left_inf_eq_zero _ _ _ hxy hz := ext fun n ↦
    IsFAlgebra.mul_left_inf_eq_zero (congrFun (congrArg val hxy) n) (hz n)
  mul_right_inf_eq_zero _ _ _ hxy hz := ext fun n ↦
    IsFAlgebra.mul_right_inf_eq_zero (congrFun (congrArg val hxy) n) (hz n)
  eq_zero_of_mul_self_eq_zero _ hx := ext fun n ↦
    mul_self_eq_zero.mp (congrFun (congrArg val hx) n)

/-- `InvDecaySeq` is not square-root closed (`n ↦ (n + 1)⁻¹` has no square root in it). -/
theorem not_isSqrtClosedFAlgebra : ¬ IsSqrtClosedFAlgebra InvDecaySeq := fun h ↦ by
  let a : InvDecaySeq := mk (fun n ↦ (n + 1 : ℝ)⁻¹)
    ⟨1, fun n ↦ by rw [abs_of_pos (inv_pos.mpr (by positivity)), one_div]⟩
  obtain ⟨b, _, hbb⟩ := h.hasPosSqrt (le_iff.mpr fun _ ↦ inv_nonneg.mpr (by positivity) : 0 ≤ a)
  obtain ⟨C, hC⟩ := b.bound; obtain ⟨N, hN⟩ := exists_nat_gt (C ^ 2)
  have hpos : (0 : ℝ) < N + 1 := by positivity
  have hmul := _root_.mul_le_mul_of_nonneg_left (show (N + 1 : ℝ)⁻¹ ≤ (C / (N + 1 : ℝ)) ^ 2 by
    rw [show (N + 1 : ℝ)⁻¹ = |b.val N| ^ 2 by
      simpa [a, sq, abs_mul_abs_self] using (congrFun (congrArg val hbb) N).symm]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC N) 2) (pow_pos hpos 2).le
  rw [div_pow] at hmul; field_simp [hpos.ne'] at hmul; linarith
end InvDecaySeq

section GeometricMean
private lemma mul_mul_mul_comm {F : Type*} [NonUnitalRing F] [Lattice F] [IsOrderedAddMonoid F]
    [IsArchimedeanLatticeGroup F] [IsFAlgebra F] (a b c d : F) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  calc (a * b) * (c * d) = a * ((b * c) * d) := by simp only [mul_assoc]
    _ = a * ((c * b) * d) := by rw [IsFAlgebra.mul_comm b c]
    _ = (a * c) * (b * d) := by simp only [mul_assoc]

private lemma geomMean_slice_band_le
    {F : Type*} [NonUnitalRing F] [Lattice F] [IsOrderedAddMonoid F]
    [IsArchimedeanLatticeGroup F] [IsFAlgebra F]
    [Module ℝ F] [PosSMulMono ℝ F] [SMulCommClass ℝ F F] [IsScalarTower ℝ F F]
    {a b g : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hbound : ∀ θ : ℝ, 0 < θ → (2 : ℝ) • g ≤ θ • a + θ⁻¹ • b)
    {N j : ℕ} (h1Nm1 : (1 : ℝ) ≤ (N : ℝ) - 1) (hjN : (j : ℝ) ≤ N)
    {p : ℕ → F} (hp0 : ∀ k, 0 ≤ p k)
    (hpe : ∑ k ∈ Finset.range (N + 1), p k = a + b)
    (hpa : ∑ k ∈ Finset.range (N + 1), (k : ℝ) • p k = (N : ℝ) • a)
    (hp_adj : ∀ {i k}, p i * p k ≠ 0 → |(i : ℝ) - k| ≤ 1) :
    (p j * (a + b)) * (g * g - a * b) ≤
      (9 / ((N : ℝ) - 1)) • ((p j * (a + b)) * ((a + b) * (a + b))) := by
  set e := a + b; have he0 : 0 ≤ e := add_nonneg ha hb
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := lt_of_lt_of_le zero_lt_one h1Nm1
  have hN_pos : (0 : ℝ) < N := by linarith
  set t : ℝ := max 1 (min (j : ℝ) ((N : ℝ) - 1))
  have ht1 : 1 ≤ t := le_max_left _ _
  have htN1 : t ≤ (N : ℝ) - 1 := max_le h1Nm1 (min_le_right _ _)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hNt_pos : 0 < (N : ℝ) - t := sub_pos.mpr (by linarith)
  have htj : |(j : ℝ) - t| ≤ 1 := _root_.abs_le.mpr
    ⟨by linarith [(max_le (by linarith [Nat.cast_nonneg (α := ℝ) j])
          (min_le_of_left_le (by linarith : (j : ℝ) ≤ (j : ℝ) + 1)) : t ≤ (j : ℝ) + 1)],
     by linarith [((le_min (by linarith) (by linarith : (j : ℝ) - 1 ≤ (N : ℝ) - 1)).trans
          (le_max_right _ _) : (j : ℝ) - 1 ≤ t)]⟩
  set θ : ℝ := Real.sqrt (((N : ℝ) - t) / t)
  have hθ_pos : 0 < θ := Real.sqrt_pos.mpr (div_pos hNt_pos ht_pos)
  have hθ_sq : θ * θ = ((N : ℝ) - t) / t := Real.mul_self_sqrt (div_pos hNt_pos ht_pos).le
  have hth_t : (θ + θ⁻¹) / N * t = θ⁻¹ := by
    have hc : θ * t = θ⁻¹ * ((N : ℝ) - t) := by
      rw [eq_inv_mul_iff_mul_eq₀ hθ_pos.ne', ← mul_assoc, hθ_sq]; field_simp [ht_pos.ne']
    rw [div_mul_eq_mul_div, add_mul, hc, ← mul_add, sub_add_cancel,
      mul_div_cancel_right₀ _ hN_pos.ne']
  have hquad : (4 : ℝ) • (g * g - a * b) ≤ (θ • a - θ⁻¹ • b) * (θ • a - θ⁻¹ • b) := by
    have h2g0 : 0 ≤ (2 : ℝ) • g := smul_nonneg (by norm_num) hg
    have hsq := mul_le_mul (hbound θ hθ_pos) (hbound θ hθ_pos) h2g0 (h2g0.trans (hbound θ hθ_pos))
    rw [show ((2 : ℝ) • g) * ((2 : ℝ) • g) = (4 : ℝ) • (g * g) by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num,
        show (θ • a + θ⁻¹ • b) * (θ • a + θ⁻¹ • b) =
            (4 : ℝ) • (a * b) + (θ • a - θ⁻¹ • b) * (θ • a - θ⁻¹ • b) by
          rw [add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub]
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, IsFAlgebra.mul_comm b a,
            mul_inv_cancel₀ hθ_pos.ne', inv_mul_cancel₀ hθ_pos.ne', one_smul]; module] at hsq
    rw [smul_sub]; exact sub_le_iff_le_add'.mpr hsq
  set c : ℝ := 3 * (θ + θ⁻¹) / N
  have h_diff_abs : ∀ m : ℕ, |(m : ℝ) - t| ≤ 2 → |p m * (θ • a - θ⁻¹ • b)| ≤ c • (p m * e) :=
    fun m hmt ↦ by
      have ha_bd : |(N : ℝ) • (p m * a) - t • (p m * e)| ≤ (3 : ℝ) • (p m * e) := by
        rw [show (N : ℝ) • (p m * a) - t • (p m * e) =
              ∑ i ∈ Finset.range (N + 1), ((i : ℝ) - t) • (p m * p i) by
            rw [← mul_smul_comm, ← mul_smul_comm, ← hpa, ← hpe, Finset.mul_sum, Finset.smul_sum,
              Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, mul_smul_comm, ← sub_smul]]
        refine (lattice_abs_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
          (by rw [← Finset.smul_sum (r := (3 : ℝ)), ← Finset.mul_sum, hpe]))
        by_cases hzero : p m * p i = 0; · simp [hzero]
        have hit : |(i : ℝ) - t| ≤ 3 := by
          have him := hp_adj (by rwa [IsFAlgebra.mul_comm] : p i * p m ≠ 0)
          linarith [show |(i : ℝ) - t| ≤ |(i : ℝ) - m| + |(m : ℝ) - t| by
            simpa [sub_add_sub_cancel] using _root_.abs_add_le ((i : ℝ) - m) ((m : ℝ) - t)]
        have hpos := IsFAlgebra.mul_nonneg (hp0 m) (hp0 i)
        exact abs_le'.mpr ⟨smul_le_smul_of_nonneg_right (_root_.abs_le.mp hit).2 hpos, by
          rw [← neg_smul]
          exact smul_le_smul_of_nonneg_right (neg_le.mp (_root_.abs_le.mp hit).1) hpos⟩
      rw [show p m * (θ • a - θ⁻¹ • b) =
          ((θ + θ⁻¹) / N) • ((N : ℝ) • (p m * a) - t • (p m * e)) by
        rw [show b = e - a from eq_sub_of_add_eq' rfl, smul_sub, sub_sub_eq_add_sub, ← add_smul,
          mul_sub, mul_smul_comm, mul_smul_comm, smul_sub, smul_smul, smul_smul,
          div_mul_cancel₀ _ hN_pos.ne', hth_t]]
      exact (abs_le'.mpr ⟨smul_le_smul_of_nonneg_left (abs_le'.mp ha_bd).1 (by positivity), by
        rw [← smul_neg]
        exact smul_le_smul_of_nonneg_left (abs_le'.mp ha_bd).2 (by positivity)⟩).trans_eq
        (by rw [smul_smul]; congr 1; simp only [c]; ring)
  have hcoeff : c * c ≤ 4 * (9 / ((N : ℝ) - 1)) := by
    have hsq_val : (θ + θ⁻¹) ^ 2 = (N : ℝ) ^ 2 / (t * ((N : ℝ) - t)) := by
      rw [add_sq, sq, sq, hθ_sq, ← mul_inv, hθ_sq, inv_div, mul_assoc,
        mul_inv_cancel₀ hθ_pos.ne', mul_one]; field_simp [ht_pos.ne', hNt_pos.ne']; ring
    rw [show c * c = 9 / (t * ((N : ℝ) - t)) by
          rw [show c * c = 9 * ((θ + θ⁻¹) ^ 2 / (N : ℝ) ^ 2) by simp only [c]; ring, hsq_val]
          field_simp [hN_pos.ne'], mul_div_assoc']
    exact (div_le_div_of_nonneg_left (by norm_num) hNm1_pos
      (by nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr htN1)])).trans
      (div_le_div_of_nonneg_right (by norm_num) hNm1_pos.le)
  rw [← show ∑ k ∈ Finset.range (N + 1), (p j * p k) * (g * g - a * b) =
        (p j * e) * (g * g - a * b) by simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hpe],
      ← show ∑ k ∈ Finset.range (N + 1), (9 / ((N : ℝ) - 1)) • ((p j * e) * (p k * e)) =
        (9 / ((N : ℝ) - 1)) • ((p j * e) * (e * e)) by
          simp_rw [← Finset.smul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hpe]]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hzero : p j * p k = 0
  · rw [hzero, zero_mul]
    exact smul_nonneg (div_nonneg (by norm_num) hNm1_pos.le) (IsFAlgebra.mul_nonneg
      (IsFAlgebra.mul_nonneg (hp0 j) he0) (IsFAlgebra.mul_nonneg (hp0 k) he0))
  have htk : |(k : ℝ) - t| ≤ 2 := by
    have hkj := hp_adj (by rwa [IsFAlgebra.mul_comm] : p k * p j ≠ 0)
    linarith [show |(k : ℝ) - t| ≤ |(k : ℝ) - j| + |(j : ℝ) - t| by
      simpa [sub_add_sub_cancel] using _root_.abs_add_le ((k : ℝ) - j) ((j : ℝ) - t)]
  set d := θ • a - θ⁻¹ • b
  exact le_of_smul_le_smul_left ((((by
    rw [← mul_smul_comm, ← mul_mul_mul_comm (p j) (p k) d d]
    exact mul_mono_left (IsFAlgebra.mul_nonneg (hp0 j) (hp0 k)) hquad :
      (4 : ℝ) • ((p j * p k) * (g * g - a * b)) ≤ (p j * d) * (p k * d)).trans
    (((le_abs_self _).trans_eq (abs_mul (p j * d) (p k * d))).trans
      ((mul_le_mul (h_diff_abs j (by linarith)) (h_diff_abs k htk) (abs_nonneg _)
        (smul_nonneg (by positivity) (IsFAlgebra.mul_nonneg (hp0 j) he0))).trans_eq
          (by rw [smul_mul_assoc, mul_smul_comm, smul_smul])))).trans
    ((smul_le_smul_of_nonneg_right hcoeff (IsFAlgebra.mul_nonneg (IsFAlgebra.mul_nonneg (hp0 j)
      he0) (IsFAlgebra.mul_nonneg (hp0 k) he0))).trans_eq (smul_smul _ _ _).symm)))
    (by norm_num : (0 : ℝ) < 4)

/-- **Buskes–Schwanke geometric-mean lower bound**: if `0 ≤ g` satisfies
`(2 : ℝ) • g ≤ θ • a + θ⁻¹ • b` for all `θ > 0` (`a, b ≥ 0`), then `g * g ≤ a * b`. -/
theorem IsFAlgebra.mul_self_le_mul_of_isLowerBound_geomMeanSet
    {F : Type*} [NonUnitalRing F] [Lattice F] [IsOrderedAddMonoid F]
    [IsArchimedeanLatticeGroup F] [IsFAlgebra F]
    [Module ℝ F] [PosSMulMono ℝ F] [SMulCommClass ℝ F F] [IsScalarTower ℝ F F]
    {a b g : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hbound : ∀ θ : ℝ, 0 < θ → (2 : ℝ) • g ≤ θ • a + θ⁻¹ • b) : g * g ≤ a * b := by
  set e := a + b; set u := (g * g - a * b)⁺
  have he0 : 0 ≤ e := add_nonneg ha hb; have hae : a ≤ e := le_add_of_nonneg_right hb
  have hu0 : 0 ≤ u := posPart_nonneg _
  have hu_gg : u ≤ g * g := sup_le (sub_le_self _ (IsFAlgebra.mul_nonneg ha hb)) (mul_self_nonneg g)
  suffices harch : ∀ M : ℕ, M • ((e * e) * u) ≤ 9 • ((e * e) * (e * e)) by
    have hge : g ≤ e := le_of_smul_le_smul_left ((by simpa using hbound 1 zero_lt_one :
      (2 : ℝ) • g ≤ e).trans (by simpa only [one_smul] using
      smul_le_smul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) he0)) (by norm_num : (0 : ℝ) < 2)
    have hug : u * g = 0 := mul_eq_zero_of_mul_self_eq_zero hu0 (le_antisymm
      ((mul_mono_right (hu_gg.trans (mul_le_mul hge hge hg he0)) hu0).trans_eq
        (IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le
          (IsFAlgebra.mul_nonneg (mul_self_nonneg e) hu0)
          (nsmul_nonneg (mul_self_nonneg (e * e)) 9) harch)) (mul_self_nonneg u)) hg
    refine sub_nonpos.mp (posPart_eq_zero.mp
      (IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hu0 hg fun n ↦ ?_))
    set p := (n • u - g)⁺; set q := (n • u - g)⁻
    have hpu : p ≤ n • u := sup_le (sub_le_self _ hg) (nsmul_nonneg hu0 n)
    have hnug : (n • u) * g = 0 := by rw [nsmul_mul_left, hug, nsmul_zero]
    have hpg : p * g = 0 := le_antisymm ((mul_mono_right hpu hg).trans_eq hnug)
      (IsFAlgebra.mul_nonneg (posPart_nonneg _) hg)
    have hpu_inf : p ⊓ u = 0 := le_antisymm ((inf_le_inf_left p hu_gg).trans_eq (by
      rw [(congrArg (· * g) (by rw [posPart_sub_negPart, sub_sub_cancel] :
            g = n • u - (p - q))).trans
          (by rw [sub_mul, sub_mul, hnug, hpg, zero_sub, zero_sub, neg_neg] :
            (n • u - (p - q)) * g = q * g), inf_comm]
      exact IsFAlgebra.mul_right_inf_eq_zero (by rw [inf_comm, posPart_inf_negPart_eq_zero]) hg))
      (le_inf (posPart_nonneg _) hu0)
    exact sub_nonpos.mp (posPart_eq_zero.mp (by
      have h := nsmul_inf_nsmul_eq_zero hpu_inf 1 n; rwa [one_nsmul, inf_eq_left.mpr hpu] at h))
  intro M; rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa using nsmul_nonneg (mul_self_nonneg (e * e)) 9
  set N := M + 1
  have h1Nm1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    simp only [N, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; exact hM1
  let y : ℕ → F | 0 => e | k + 1 => slice N e a k
  have hy0 : ∀ m, 0 ≤ y m | 0 => he0 | _ + 1 => le_inf (posPart_nonneg _) he0
  have hy_anti : ∀ k, y (k + 1) ≤ y k | 0 => inf_le_right | k + 1 => slice_antitone he0 N a k
  have hy_N1 : y (N + 1) = 0 := by
    change (N • a - N • e)⁺ ⊓ e = 0
    rw [posPart_eq_zero.mpr (sub_nonpos.mpr (nsmul_le_nsmul_right hae N)), inf_of_le_left he0]
  have hy_disj : ∀ k, (e - y k) ⊓ y (k + 1) = 0
    | 0 => by simpa [y] using inf_of_le_left (hy0 1)
    | k + 1 => u_sub_slice_inf_slice_succ he0 N a k
  let p : ℕ → F := fun k ↦ y k - y (k + 1)
  have hp0 : ∀ k, 0 ≤ p k := fun k ↦ sub_nonneg.mpr (hy_anti k)
  have hpe : ∑ k ∈ Finset.range (N + 1), p k = e := by
    simpa [p, y, hy_N1] using Finset.sum_range_sub' y (N + 1)
  have hpa : ∑ k ∈ Finset.range (N + 1), (k : ℝ) • p k = (N : ℝ) • a := by
    have hparts : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (k : ℝ) • (y k - y (k + 1)) =
        (∑ k ∈ Finset.range m, y (k + 1)) - (m : ℝ) • y (m + 1) := fun m ↦ by
      induction m with | zero => simp | succ m ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; push_cast
        rw [smul_sub, add_smul, one_smul]; abel
    simpa [p, hy_N1] using (hparts N).trans (by
      rw [hy_N1, smul_zero, sub_zero]
      exact (sum_slice ha hae N).trans (Nat.cast_smul_eq_nsmul ℝ N a).symm)
  have hp_disj : ∀ j k, j + 2 ≤ k → p j * p k = 0 := fun j k hjk ↦ mul_eq_zero_of_inf_eq_zero <|
    le_antisymm ((inf_le_inf
      (sub_le_sub_right (by cases j with | zero => exact le_rfl | succ _ => exact inf_le_right) _)
      ((sub_le_self _ (hy0 (k + 1))).trans (antitone_nat_of_succ_le hy_anti hjk))).trans_eq
        (hy_disj (j + 1))) (le_inf (hp0 j) (hp0 k))
  have hp_adj : ∀ {i k}, p i * p k ≠ 0 → |(i : ℝ) - k| ≤ 1 := fun {i k} hne ↦ by
    have h1 : ¬ i + 2 ≤ k := fun h ↦ hne (hp_disj i k h)
    have h2 : ¬ k + 2 ≤ i := fun h ↦ hne (by rw [IsFAlgebra.mul_comm]; exact hp_disj k i h)
    exact _root_.abs_le.mpr
      ⟨by linarith [show (k : ℝ) - i ≤ 1 by exact_mod_cast (by omega : (k : ℤ) - i ≤ 1)],
       by exact_mod_cast (by omega : (i : ℤ) - k ≤ 1)⟩
  have hsum_all : (e * e) * (g * g - a * b) ≤ (9 / ((N : ℝ) - 1)) • ((e * e) * (e * e)) := by
    rw [← show ∑ j ∈ Finset.range (N + 1), (p j * e) * (g * g - a * b) =
          (e * e) * (g * g - a * b) by simp_rw [← Finset.sum_mul, hpe],
        ← show ∑ j ∈ Finset.range (N + 1), (9 / ((N : ℝ) - 1)) • ((p j * e) * (e * e)) =
          (9 / ((N : ℝ) - 1)) • ((e * e) * (e * e)) by
            simp_rw [← Finset.smul_sum, ← Finset.sum_mul, hpe]]
    exact Finset.sum_le_sum fun j hj ↦ geomMean_slice_band_le ha hb hg hbound h1Nm1
      (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hp0 hpe hpa hp_adj
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hmulM := smul_le_smul_of_nonneg_left hsum_all hM_pos.le
  rw [smul_smul, show (N : ℝ) - 1 = M by simp [N], mul_div_cancel₀ _ hM_pos.ne',
    Nat.cast_smul_eq_nsmul ℝ, show (9 : ℝ) • ((e * e) * (e * e)) = 9 • ((e * e) * (e * e)) by
      norm_cast] at hmulM
  simpa only [nsmul_posPart, show ((e * e) * (g * g - a * b))⁺ = (e * e) * u by
    simpa [u, posPart_def] using
      (mul_sup_of_nonneg (mul_self_nonneg e) (a := g * g - a * b) (b := 0)).symm] using
    (posPart_mono hmulM).trans_eq (posPart_eq_self.mpr (nsmul_nonneg (mul_self_nonneg (e * e)) 9))

/-- **Buskes–Schwanke GLB equality**: if `IsGLB {θ • a + θ⁻¹ • b | θ > 0} ((2 : ℝ) • g)`
(`a, b ≥ 0`), then `g * g = a * b`. -/
theorem IsFAlgebra.mul_self_eq_mul_of_isGLB_geomMeanSet
    {F : Type*} [NonUnitalRing F] [Lattice F] [IsOrderedAddMonoid F]
    [IsArchimedeanLatticeGroup F] [IsFAlgebra F]
    [Module ℝ F] [PosSMulMono ℝ F] [SMulCommClass ℝ F F] [IsScalarTower ℝ F F]
    {a b g : F} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hGLB : IsGLB {z : F | ∃ θ : ℝ, 0 < θ ∧ z = θ • a + θ⁻¹ • b} ((2 : ℝ) • g)) :
    g * g = a * b := by
  have hg0 : 0 ≤ g := le_of_smul_le_smul_left (by
    simpa [smul_zero] using hGLB.2 fun _ ⟨θ, hθ, h⟩ ↦
      h ▸ add_nonneg (smul_nonneg hθ.le ha) (smul_nonneg (inv_nonneg.mpr hθ.le) hb))
    (by norm_num : (0 : ℝ) < 2)
  have hge_smul : (4 : ℝ) • (a * b) ≤ ((2 : ℝ) • g) * ((2 : ℝ) • g) :=
    (IsFAlgebra.isGLB_mul_left hGLB (smul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hg0)).2 <| by
      rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩; dsimp only; rw [IsFAlgebra.mul_comm ((2 : ℝ) • g)]
      refine (IsFAlgebra.isGLB_mul_left hGLB (add_nonneg (smul_nonneg hθ.le ha)
        (smul_nonneg (inv_nonneg.mpr hθ.le) hb))).2 ?_
      rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      set r : ℝ := Real.sqrt (θ * φ); have hr_pos : 0 < r := Real.sqrt_pos.mpr (mul_pos hθ hφ)
      have hr_sq : r * r = θ * φ := Real.mul_self_sqrt (mul_pos hθ hφ).le
      have hdiff : (θ • a + θ⁻¹ • b) * (φ • a + φ⁻¹ • b) - (4 : ℝ) • (a * b) =
          (r • a - r⁻¹ • b) * (r • a - r⁻¹ • b) + ((θ - φ) ^ 2 / (θ * φ)) • (a * b) := by
        have h1 : φ⁻¹ * θ + φ * θ⁻¹ - 4 = -2 + (θ - φ) ^ 2 / (θ * φ) := by
          field_simp [hθ.ne', hφ.ne']; ring
        rw [add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, IsFAlgebra.mul_comm b a, hr_sq,
          ← mul_inv, mul_inv_cancel₀ hr_pos.ne', inv_mul_cancel₀ hr_pos.ne', one_smul, mul_comm φ θ]
        rw [show (θ * φ) • (a * a) + (φ⁻¹ * θ) • (a * b) +
              ((φ * θ⁻¹) • (a * b) + (θ * φ)⁻¹ • (b * b)) - (4 : ℝ) • (a * b) =
              (θ * φ) • (a * a) + (φ⁻¹ * θ + φ * θ⁻¹ - 4) • (a * b) + (θ * φ)⁻¹ • (b * b) by
                module, h1]; module
      exact sub_nonneg.mp (hdiff ▸ add_nonneg (mul_self_nonneg _)
        (smul_nonneg (div_nonneg (sq_nonneg _) (mul_pos hθ hφ).le) (IsFAlgebra.mul_nonneg ha hb)))
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, show (2 : ℝ) * 2 = 4 by norm_num] at hge_smul
  exact le_antisymm
    (IsFAlgebra.mul_self_le_mul_of_isLowerBound_geomMeanSet ha hb hg0 fun θ hθ ↦
      hGLB.1 ⟨θ, hθ, rfl⟩)
    (le_of_smul_le_smul_left hge_smul (by norm_num : (0 : ℝ) < 4))

/-- **Buskes–Schwanke square-root-closed characterization**: `(2 : ℝ) • posSqrt (a * b)` is the
GLB of `{θ • a + θ⁻¹ • b | θ > 0}` (`a, b ≥ 0`). -/
theorem IsSqrtClosedFAlgebra.isGLB_geomMeanSet_two_smul_posSqrt_mul
    {F : Type*} [NonUnitalRing F] [Lattice F] [IsOrderedAddMonoid F]
    [IsArchimedeanLatticeGroup F] [IsSqrtClosedFAlgebra F]
    [Module ℝ F] [PosSMulMono ℝ F] [SMulCommClass ℝ F F] [IsScalarTower ℝ F F]
    {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsGLB {z : F | ∃ θ : ℝ, 0 < θ ∧ z = θ • a + θ⁻¹ • b} ((2 : ℝ) • posSqrt (a * b)) := by
  set u := posSqrt a; set v := posSqrt b; set s := posSqrt (a * b)
  have huu : u * u = a := posSqrt_mul_self (IsSqrtClosedFAlgebra.hasPosSqrt ha)
  have hvv : v * v = b := posSqrt_mul_self (IsSqrtClosedFAlgebra.hasPosSqrt hb)
  have hss : s * s = a * b :=
    posSqrt_mul_self (IsSqrtClosedFAlgebra.hasPosSqrt (IsFAlgebra.mul_nonneg ha hb))
  have hs_eq : s = u * v := (eq_iff_mul_self_eq (posSqrt_nonneg _)
    (IsFAlgebra.mul_nonneg (posSqrt_nonneg _) (posSqrt_nonneg _))).mpr
      ((hss.trans (by rw [← huu, ← hvv])).trans (mul_mul_mul_comm u u v v))
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    set r : ℝ := Real.sqrt θ; have hr_pos : 0 < r := Real.sqrt_pos.mpr hθ
    have hr_sq : r * r = θ := Real.mul_self_sqrt hθ.le
    have hdiff : θ • a + θ⁻¹ • b - (2 : ℝ) • s = (r • u - r⁻¹ • v) * (r • u - r⁻¹ • v) := by
      rw [sub_mul, mul_sub, mul_sub]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, IsFAlgebra.mul_comm v u,
        hr_sq, ← mul_inv, mul_inv_cancel₀ hr_pos.ne', inv_mul_cancel₀ hr_pos.ne',
        one_smul, huu, hvv, hs_eq]; module
    exact sub_nonneg.mp (hdiff ▸ mul_self_nonneg _)
  · set g : F := (2⁻¹ : ℝ) • y⁺; have hg0 : 0 ≤ g := smul_nonneg (by norm_num) (posPart_nonneg y)
    have h2g : (2 : ℝ) • g = y⁺ := by
      rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
    exact (le_posPart y).trans (h2g ▸ smul_le_smul_of_nonneg_left
      ((le_iff_mul_self_le hg0 (posSqrt_nonneg _)).mpr (hss.symm ▸
        IsFAlgebra.mul_self_le_mul_of_isLowerBound_geomMeanSet ha hb hg0 fun θ hθ ↦
          h2g.symm ▸ sup_le (hy ⟨θ, hθ, rfl⟩)
            (add_nonneg (smul_nonneg hθ.le ha) (smul_nonneg (inv_nonneg.mpr hθ.le) hb))))
      (by norm_num))
end GeometricMean
end SqrtClosedFAlgebra
end VectorLattice
