module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.GaloisConnection.Defs
public import Mathlib.Topology.UnitInterval

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Barycentric Algebras, Subalgebras, Homomorphisms, and Pointwise Constructions

Core equational theory of barycentric algebras $(A, I^\circ)$ (Stone 1949; Kneser 1952;
Romanowska--Smith 1985/1990/2002) and their algebraic constructions:

* **Unit interval calculus**: complementation $p' = 1 - p$, dual product $p \circ q = p + q - p q$
  on $I^\circ = (0, 1)$ and on $I = [0, 1]$, and skew-associativity ratios
  $q / (p \circ q)$ and $p(1 - q) / (1 - pq)$ in $I^\circ$.
* **Barycentric algebras (`Barycentric.Algebra`)**: types equipped with binary weighted-mean
  operations $\underline{p} : A \to A \to A$ for $p \in I^\circ$ satisfying idempotence,
  skew-commutativity, and skew-associativity; the derived entropic/medial law `Barycentric.entropic`
  proved unconditionally from the axioms; and cancellativity (`Barycentric.IsCancellative`).
* **Subalgebras, homomorphisms, isomorphisms, products, and function spaces**:
  `Barycentric.Subalgebra`, `Barycentric.Subalgebra.span`, `Barycentric.Hom`, `Barycentric.Equiv`,
  `Pi.instBarycentricAlgebra`, `Prod.instBarycentricAlgebra`, `Unit.instBarycentricAlgebra`, and
  pointwise hom-algebras `Barycentric.Hom.instAlgebra`.

## Main declarations

* `Barycentric.comp`, `Barycentric.dualMul`, `Barycentric.skewDiv`, `Barycentric.mulOpen`,
  `Barycentric.skewDivRight`, `unitInterval.dualMul`.
* `Barycentric.Algebra`, `Barycentric.Algebra.op`, `Barycentric.Algebra.idem`,
  `Barycentric.Algebra.skew_comm`, `Barycentric.Algebra.skew_assoc`,
  `Barycentric.skew_assoc_right`, `Barycentric.entropic`, `Barycentric.IsCancellative`,
  `Barycentric.cancel_right`.
* `Barycentric.Subalgebra`, `Barycentric.Subalgebra.span`, `Barycentric.Subalgebra.gi`,
  `Barycentric.Subalgebra.span_induction`, `Barycentric.Hom`, `Barycentric.Equiv`,
  `Barycentric.Hom.barycentricSubalgebra`, `Barycentric.Hom.instAlgebra`,
  `Pi.instBarycentricAlgebra`, `Prod.instBarycentricAlgebra`, `Unit.instBarycentricAlgebra`.

## References

* Anna B. Romanowska, Jonathan D. H. Smith, Anna Zamojska-Dzienio, *On the intrinsic geometry of
  polyhedra: Convex polygon coordinates*, arXiv:2603.08757 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Set

namespace Barycentric

/-! ### Open and Closed Unit Interval Operations -/

/-- Complementation $p' = 1 - p$ on the open unit interval $I^\circ = (0, 1)$. -/
def comp (p : Set.Ioo (0 : ℝ) 1) : Set.Ioo (0 : ℝ) 1 :=
  ⟨1 - p.val, sub_pos.mpr p.property.2, sub_lt_self 1 p.property.1⟩

/-- Definitional unfolding of `Barycentric.comp`. -/
theorem comp_def (p : Set.Ioo (0 : ℝ) 1) :
    comp p = ⟨1 - p.val, sub_pos.mpr p.property.2, sub_lt_self 1 p.property.1⟩ := by rfl

@[simp, grind =] theorem comp_coe (p : Set.Ioo (0 : ℝ) 1) : (comp p).val = 1 - p.val := by rfl

@[simp] theorem comp_comp (p : Set.Ioo (0 : ℝ) 1) : comp (comp p) = p := by
  ext; simp

/-- Dual product $p \circ q = p + q - p q$ on the open unit interval $I^\circ = (0, 1)$. -/
def dualMul (p q : Set.Ioo (0 : ℝ) 1) : Set.Ioo (0 : ℝ) 1 :=
  ⟨p.val + q.val - p.val * q.val,
    by nlinarith [p.property.1, p.property.2, q.property.1, q.property.2],
    by nlinarith [p.property.1, p.property.2, q.property.1, q.property.2]⟩

/-- Definitional unfolding of `Barycentric.dualMul`. -/
theorem dualMul_def (p q : Set.Ioo (0 : ℝ) 1) :
    dualMul p q = ⟨p.val + q.val - p.val * q.val,
      by nlinarith [p.property.1, p.property.2, q.property.1, q.property.2],
      by nlinarith [p.property.1, p.property.2, q.property.1, q.property.2]⟩ := by rfl

@[simp, grind =] theorem dualMul_coe (p q : Set.Ioo (0 : ℝ) 1) :
    (dualMul p q).val = p.val + q.val - p.val * q.val := by rfl

/-- De Morgan complement expression $(p' q')'$ for `Barycentric.dualMul`. -/
theorem comp_dualMul (p q : Set.Ioo (0 : ℝ) 1) :
    comp (dualMul p q) = ⟨(comp p).val * (comp q).val,
      mul_pos (comp p).property.1 (comp q).property.1,
      by rw [comp_coe, comp_coe]; nlinarith [p.property.1, p.property.2, q.property.1,
        q.property.2]⟩ := by
  ext; simp; ring

/-- Commutativity of `Barycentric.dualMul`. -/
theorem dualMul_comm (p q : Set.Ioo (0 : ℝ) 1) : dualMul p q = dualMul q p := by
  ext; simp; ring

/-- Associativity of `Barycentric.dualMul`. -/
theorem dualMul_assoc (p q r : Set.Ioo (0 : ℝ) 1) :
    dualMul (dualMul p q) r = dualMul p (dualMul q r) := by
  ext; simp; ring

/-- Skew-associativity ratio $q / (p \circ q)$ on $I^\circ = (0, 1)$. -/
noncomputable def skewDiv (p q : Set.Ioo (0 : ℝ) 1) : Set.Ioo (0 : ℝ) 1 :=
  ⟨q.val / (dualMul p q).val,
    div_pos q.property.1 (dualMul p q).property.1,
    (div_lt_one (dualMul p q).property.1).mpr (by
      rw [dualMul_coe]; nlinarith [p.property.1, p.property.2, q.property.1, q.property.2])⟩

/-- Definitional unfolding of `Barycentric.skewDiv`. -/
theorem skewDiv_def (p q : Set.Ioo (0 : ℝ) 1) :
    skewDiv p q = ⟨q.val / (dualMul p q).val,
      div_pos q.property.1 (dualMul p q).property.1,
      (div_lt_one (dualMul p q).property.1).mpr (by
        rw [dualMul_coe]; nlinarith [p.property.1, p.property.2, q.property.1, q.property.2])⟩ := by
          rfl

@[simp, grind =] theorem skewDiv_coe (p q : Set.Ioo (0 : ℝ) 1) :
    (skewDiv p q).val = q.val / (p.val + q.val - p.val * q.val) := by rfl

/-- Ordinary product $p q$ on $I^\circ = (0, 1)$. -/
def mulOpen (p q : Set.Ioo (0 : ℝ) 1) : Set.Ioo (0 : ℝ) 1 :=
  ⟨p.val * q.val, mul_pos p.property.1 q.property.1, by nlinarith [p.property.1, p.property.2,
    q.property.1, q.property.2]⟩

/-- Definitional unfolding of `Barycentric.mulOpen`. -/
theorem mulOpen_def (p q : Set.Ioo (0 : ℝ) 1) :
    mulOpen p q = ⟨p.val * q.val, mul_pos p.property.1 q.property.1,
      by nlinarith [p.property.1, p.property.2, q.property.1, q.property.2]⟩ := by rfl

@[simp, grind =] theorem mulOpen_coe (p q : Set.Ioo (0 : ℝ) 1) :
    (mulOpen p q).val = p.val * q.val := by rfl

/-- Dual ratio $p(1 - q) / (1 - pq)$ appearing in right-nested skew-associativity. -/
noncomputable def skewDivRight (p q : Set.Ioo (0 : ℝ) 1) : Set.Ioo (0 : ℝ) 1 :=
  comp (skewDiv (comp q) (comp p))

/-- Definitional unfolding of `Barycentric.skewDivRight`. -/
theorem skewDivRight_def (p q : Set.Ioo (0 : ℝ) 1) :
    skewDivRight p q = comp (skewDiv (comp q) (comp p)) := by rfl

@[simp, grind =] theorem skewDivRight_coe (p q : Set.Ioo (0 : ℝ) 1) :
    (skewDivRight p q).val = (p.val * (1 - q.val)) / (1 - p.val * q.val) := by
  simp only [skewDivRight, comp_coe, skewDiv_coe]
  have hden : (1 - q.val) + (1 - p.val) - (1 - q.val) * (1 - p.val) = 1 - p.val * q.val := by ring
  have hne : 1 - p.val * q.val ≠ 0 := by
    nlinarith [p.property.1, p.property.2, q.property.1, q.property.2]
  rw [hden, one_sub_div hne]
  ring

private theorem comp_dualMul_comp (p q : Set.Ioo (0 : ℝ) 1) :
    comp (dualMul (comp q) (comp p)) = mulOpen p q := by
  ext; simp; ring

end Barycentric

/-- Dual product $p \circ q = p + q - p q$ on the closed unit interval $I = [0, 1]$. -/
def unitInterval.dualMul (p q : unitInterval) : unitInterval :=
  ⟨p.val + q.val - p.val * q.val,
    by nlinarith [p.property.1, p.property.2, q.property.1, q.property.2],
    by nlinarith [p.property.1, p.property.2, q.property.1, q.property.2]⟩

/-- Definitional unfolding of `unitInterval.dualMul`. -/
theorem unitInterval.dualMul_def (p q : unitInterval) :
    unitInterval.dualMul p q = ⟨p.val + q.val - p.val * q.val,
      by nlinarith [p.property.1, p.property.2, q.property.1, q.property.2],
      by nlinarith [p.property.1, p.property.2, q.property.1, q.property.2]⟩ := by rfl

@[simp, grind =] theorem unitInterval.dualMul_coe (p q : unitInterval) :
    (unitInterval.dualMul p q : ℝ) = (p : ℝ) + (q : ℝ) - (p : ℝ) * (q : ℝ) := by rfl

/-- Commutativity of `unitInterval.dualMul`. -/
theorem unitInterval.dualMul_comm (p q : unitInterval) :
    unitInterval.dualMul p q = unitInterval.dualMul q p := by
  ext; simp; ring

/-- Associativity of `unitInterval.dualMul`. -/
theorem unitInterval.dualMul_assoc (p q r : unitInterval) :
    unitInterval.dualMul (unitInterval.dualMul p q) r =
      unitInterval.dualMul p (unitInterval.dualMul q r) := by
  ext; simp; ring

namespace Barycentric

/-! ### Barycentric Algebras, Entropic Identity, and Cancellativity -/

/-- A **barycentric algebra** $(A, I^\circ)$ is a type equipped with binary weighted-mean
operations $\underline{p}$ for $p \in I^\circ = (0, 1)$ satisfying idempotence,
skew-commutativity, and skew-associativity. -/
class Algebra (A : Type*) where
  /-- Binary barycentric operation `op p x y` ($x y \underline{p}$) for $p \in (0, 1)$. -/
  op : Set.Ioo (0 : ℝ) 1 → A → A → A
  /-- Idempotence: $x x \underline{p} = x$. -/
  idem : ∀ (p : Set.Ioo (0 : ℝ) 1) (x : A), op p x x = x
  /-- Skew-commutativity: $x y \underline{p} = y x \underline{p'}$. -/
  skew_comm : ∀ (p : Set.Ioo (0 : ℝ) 1) (x y : A), op p x y = op (comp p) y x
  /-- Skew-associativity: left-nested weighted means reassociate with weights
  $p \circ q$ and $q / (p \circ q)$. -/
  skew_assoc : ∀ (p q : Set.Ioo (0 : ℝ) 1) (x y z : A),
    op q (op p x y) z = op (dualMul p q) x (op (skewDiv p q) y z)

attribute [simp] Algebra.idem

/-- Right-nested skew-associativity derived from `Algebra.skew_comm` and `Algebra.skew_assoc`. -/
theorem skew_assoc_right {A : Type*} [Algebra A] (p q : Set.Ioo (0 : ℝ) 1) (x y z : A) :
    Algebra.op p x (Algebra.op q y z) =
      Algebra.op (mulOpen p q) (Algebra.op (skewDivRight p q) x y) z := by
  rw [Algebra.skew_comm p x (Algebra.op q y z), Algebra.skew_comm q y z,
    Algebra.skew_assoc (comp q) (comp p) z y x,
    Algebra.skew_comm (dualMul (comp q) (comp p)) z,
    Algebra.skew_comm (skewDiv (comp q) (comp p)) y x, comp_dualMul_comp]
  rfl

private lemma one_sub_skewDiv_mul_pos (p q : Set.Ioo (0 : ℝ) 1) :
    0 < 1 - q.val / (p.val + q.val - p.val * q.val) * p.val := by
  have hpq : 0 < p.val + q.val - p.val * q.val := (dualMul p q).property.1
  have hnum : 0 < (p.val + q.val - p.val * q.val) - q.val * p.val := by
    nlinarith [p.property.1, p.property.2, q.property.1, q.property.2]
  have h := div_pos hnum hpq
  have heq : ((p.val + q.val - p.val * q.val) - q.val * p.val) / (p.val + q.val - p.val * q.val) =
      1 - q.val / (p.val + q.val - p.val * q.val) * p.val := by field_simp [hpq.ne']
  linarith

private lemma entropic_denom_simp (p q : Set.Ioo (0 : ℝ) 1) :
    let r : ℝ := q.val / (p.val + q.val - p.val * q.val)
    (1 - r * (1 - p.val) / (1 - r * p.val)) + r * p.val -
      (1 - r * (1 - p.val) / (1 - r * p.val)) * (r * p.val) = 1 - r * (1 - p.val) := by
  intro r
  have hr : 1 - r * p.val ≠ 0 := (one_sub_skewDiv_mul_pos p q).ne'
  field_simp [hr]; ring

private lemma entropic_prod_simp (p q : Set.Ioo (0 : ℝ) 1) :
    (p.val + q.val - p.val * q.val) * (1 - (q.val / (p.val + q.val - p.val * q.val)) *
      (1 - p.val)) =
      p.val := by
  have hpq : p.val + q.val - p.val * q.val ≠ 0 := (dualMul p q).property.1.ne'
  have hr_mul : (q.val / (p.val + q.val - p.val * q.val)) * (p.val + q.val - p.val * q.val) =
    q.val :=
    div_mul_cancel₀ q.val hpq
  calc (p.val + q.val - p.val * q.val) * (1 - (q.val / (p.val +
    q.val - p.val * q.val)) * (1 - p.val))
      = (p.val + q.val - p.val * q.val) -
          ((q.val / (p.val + q.val - p.val * q.val)) * (p.val +
            q.val - p.val * q.val)) * (1 - p.val) := by ring
    _ = (p.val + q.val - p.val * q.val) - q.val * (1 - p.val) := by rw [hr_mul]
    _ = p.val := by ring

private theorem entropic_weight_u (p q : Set.Ioo (0 : ℝ) 1) :
    skewDiv (comp (skewDivRight (skewDiv p q) p)) (mulOpen (skewDiv p q) p) = q := by
  ext
  simp only [skewDiv_coe, comp_coe, skewDivRight_coe, mulOpen_coe]
  rw [entropic_denom_simp p q]
  have hpq : p.val + q.val - p.val * q.val ≠ 0 := (dualMul p q).property.1.ne'
  have hden : 1 - q.val / (p.val + q.val - p.val * q.val) * (1 - p.val) =
      p.val / (p.val + q.val - p.val * q.val) := by
    rw [eq_div_iff hpq, mul_comm, entropic_prod_simp p q]
  rw [hden, div_eq_iff (div_ne_zero p.property.1.ne' hpq)]
  ring

private theorem entropic_weight_outer (p q : Set.Ioo (0 : ℝ) 1) :
    mulOpen (dualMul p q)
      (dualMul (comp (skewDivRight (skewDiv p q) p)) (mulOpen (skewDiv p q) p)) = p := by
  ext
  simp only [mulOpen_coe, dualMul_coe, comp_coe, skewDivRight_coe, skewDiv_coe]
  rw [entropic_denom_simp p q]
  exact entropic_prod_simp p q

private theorem entropic_weight_inner (p q : Set.Ioo (0 : ℝ) 1) :
    skewDivRight (dualMul p q)
      (dualMul (comp (skewDivRight (skewDiv p q) p)) (mulOpen (skewDiv p q) p)) = q := by
  ext
  simp only [skewDivRight_coe, dualMul_coe, comp_coe, skewDiv_coe, mulOpen_coe]
  rw [entropic_denom_simp p q, entropic_prod_simp p q]
  have hpq : p.val + q.val - p.val * q.val ≠ 0 := (dualMul p q).property.1.ne'
  have hp_lt : 1 - p.val ≠ 0 := (comp p).property.1.ne'
  rw [div_eq_iff hp_lt]
  have hr_mul : (q.val / (p.val + q.val - p.val * q.val)) * (p.val + q.val - p.val * q.val) =
    q.val :=
    div_mul_cancel₀ q.val hpq
  calc (p.val + q.val - p.val * q.val) * (1 - (1 - q.val / (p.val +
    q.val - p.val * q.val) * (1 - p.val)))
      = ((q.val / (p.val + q.val - p.val * q.val)) * (p.val +
        q.val - p.val * q.val)) * (1 - p.val) := by ring
    _ = q.val * (1 - p.val) := by rw [hr_mul]

/-- **Entropic (medial) law** for every barycentric algebra:
$(x y \underline{p})(z w \underline{p})\underline{q} =
(x z \underline{q})(y w \underline{q})\underline{p}$. -/
theorem entropic {A : Type*} [Algebra A] (p q : Set.Ioo (0 : ℝ) 1) (x y z w : A) :
    Algebra.op q (Algebra.op p x y) (Algebra.op p z w) =
      Algebra.op p (Algebra.op q x z) (Algebra.op q y w) := by
  rw [Algebra.skew_assoc p q x y (Algebra.op p z w),
    skew_assoc_right (skewDiv p q) p y z w,
    Algebra.skew_comm (skewDivRight (skewDiv p q) p) y z,
    Algebra.skew_assoc (comp (skewDivRight (skewDiv p q) p)) (mulOpen (skewDiv p q) p) z y w,
    entropic_weight_u p q,
    skew_assoc_right (dualMul p q)
      (dualMul (comp (skewDivRight (skewDiv p q) p)) (mulOpen (skewDiv p q) p)) x z
      (Algebra.op q y w),
    entropic_weight_outer p q, entropic_weight_inner p q]

/-- A barycentric algebra is **cancellative** if $x y \underline{p} = x z \underline{p}$
implies $y = z$ for all $p \in I^\circ$ and $x, y, z \in A$. -/
class IsCancellative (A : Type*) [Algebra A] : Prop where
  /-- Left cancellation along every open weight $p \in I^\circ$. -/
  cancel_left : ∀ (p : Set.Ioo (0 : ℝ) 1) {x y z : A},
    Algebra.op p x y = Algebra.op p x z → y = z

/-- Right cancellation in a cancellative barycentric algebra, derived via `Algebra.skew_comm`. -/
theorem cancel_right {A : Type*} [Algebra A] [IsCancellative A]
    (p : Set.Ioo (0 : ℝ) 1) {x y z : A} (h : Algebra.op p x z = Algebra.op p y z) : x = y := by
  rw [Algebra.skew_comm p x z, Algebra.skew_comm p y z] at h
  exact IsCancellative.cancel_left (comp p) h

/-! ### Subalgebras, Closure, and Generated Subalgebras -/

/-- A **barycentric subalgebra** of $(A, I^\circ)$ is a subset closed under all operations
$\underline{p}$ for $p \in I^\circ$. -/
structure Subalgebra (A : Type*) [Algebra A] where
  /-- The underlying carrier subset of `A`. -/
  carrier : Set A
  /-- Closure under all barycentric operations $\underline{p}$ for $p \in I^\circ$. -/
  op_mem' : ∀ (p : Set.Ioo (0 : ℝ) 1) {x y : A},
    x ∈ carrier → y ∈ carrier → Algebra.op p x y ∈ carrier

namespace Subalgebra

section Basics

variable {A : Type*} [Algebra A]

/-- Coercion from `Barycentric.Subalgebra A` to `Set A`. -/
instance instSetLike : SetLike (Subalgebra A) A where
  coe B := B.carrier
  coe_injective B₁ B₂ h := by cases B₁; cases B₂; congr

@[simp] theorem mem_carrier {B : Subalgebra A} {x : A} : x ∈ B.carrier ↔ x ∈ B := by rfl

@[ext] theorem ext {B₁ B₂ : Subalgebra A} (h : ∀ x, x ∈ B₁ ↔ x ∈ B₂) : B₁ = B₂ :=
  SetLike.ext h

/-- Closure of a barycentric subalgebra under `Barycentric.Algebra.op`. -/
theorem op_mem (B : Subalgebra A) (p : Set.Ioo (0 : ℝ) 1) {x y : A}
    (hx : x ∈ B) (hy : y ∈ B) : Algebra.op p x y ∈ B :=
  B.op_mem' p hx hy

/-- A barycentric subalgebra is a barycentric algebra in its own right. -/
instance instAlgebra (B : Subalgebra A) : Algebra B where
  op p x y := ⟨Algebra.op p x.val y.val, B.op_mem p x.property y.property⟩
  idem p x := Subtype.ext (Algebra.idem p x.val)
  skew_comm p x y := Subtype.ext (Algebra.skew_comm p x.val y.val)
  skew_assoc p q x y z := Subtype.ext (Algebra.skew_assoc p q x.val y.val z.val)

@[simp, grind =] theorem coe_op (B : Subalgebra A) (p : Set.Ioo (0 : ℝ) 1) (x y : B) :
    ((Algebra.op p x y : B) : A) = Algebra.op p x.val y.val := by rfl

/-- Any subalgebra of a cancellative barycentric algebra is cancellative. -/
instance instIsCancellative (B : Subalgebra A) [IsCancellative A] : IsCancellative B where
  cancel_left p {_ _ _} h :=
    Subtype.ext (IsCancellative.cancel_left p (congrArg Subtype.val h))

/-- Complete lattice structure on `Barycentric.Subalgebra A` ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (Subalgebra A) where
  le B₁ B₂ := (B₁ : Set A) ⊆ B₂
  lt B₁ B₂ := (B₁ : Set A) ⊂ B₂
  le_refl _ := Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := SetLike.coe_injective (Subset.antisymm h₁ h₂)
  lt_iff_le_not_ge _ _ := ssubset_iff_subset_ne.trans
    ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 (Subset.antisymm h1 h3)⟩,
     fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 (h3 ▸ Subset.rfl)⟩⟩
  top := ⟨Set.univ, fun _ _ _ _ _ ↦ trivial⟩
  le_top _ _ _ := trivial
  bot := ⟨∅, fun _ _ _ hx _ ↦ hx.elim⟩
  bot_le _ _ hx := hx.elim
  sup B₁ B₂ :=
    { carrier := ⋂ (B : Subalgebra A) (_ : (B₁ : Set A) ∪ B₂ ⊆ B), (B : Set A)
      op_mem' := fun p _ _ hx hy ↦ Set.mem_iInter₂.mpr fun B hB ↦
        B.op_mem p (Set.mem_iInter₂.mp hx B hB) (Set.mem_iInter₂.mp hy B hB) }
  le_sup_left _ _ _ hx := Set.mem_iInter₂.mpr fun _ hB ↦ hB (Or.inl hx)
  le_sup_right _ _ _ hx := Set.mem_iInter₂.mpr fun _ hB ↦ hB (Or.inr hx)
  sup_le _ _ B h₁ h₂ _ hx := Set.mem_iInter₂.mp hx B (Set.union_subset h₁ h₂)
  inf B₁ B₂ := ⟨(B₁ : Set A) ∩ B₂, fun p _ _ hx hy ↦
    ⟨B₁.op_mem p hx.1 hy.1, B₂.op_mem p hx.2 hy.2⟩⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  sSup S :=
    { carrier := ⋂ (B : Subalgebra A) (_ : (⋃ B' ∈ S, (B' : Set A)) ⊆ B), (B : Set A)
      op_mem' := fun p _ _ hx hy ↦ Set.mem_iInter₂.mpr fun B hB ↦
        B.op_mem p (Set.mem_iInter₂.mp hx B hB) (Set.mem_iInter₂.mp hy B hB) }
  isLUB_sSup _ := ⟨fun _ hB₁ _ hx ↦
    Set.mem_iInter₂.mpr fun _ hB ↦ hB (Set.mem_biUnion hB₁ hx),
    fun _ hB _ hx ↦ Set.mem_iInter₂.mp hx _ (Set.iUnion₂_subset fun _ hB' ↦ hB hB')⟩
  sInf S :=
    { carrier := ⋂ B ∈ S, (B : Set A)
      op_mem' := fun p _ _ hx hy ↦ Set.mem_iInter₂.mpr fun B hB ↦
        B.op_mem p (Set.mem_iInter₂.mp hx B hB) (Set.mem_iInter₂.mp hy B hB) }
  isGLB_sInf _ := ⟨fun _ hB ↦ Set.biInter_subset_of_mem hB, fun _ hB ↦ Set.subset_iInter₂ hB⟩

@[simp] theorem mem_iInf {ι : Type*} {f : ι → Subalgebra A} {x : A} :
    x ∈ iInf f ↔ ∀ i, x ∈ f i := by
  change x ∈ (⋂ B ∈ Set.range f, (B : Set A)) ↔ ∀ i, x ∈ f i
  simp

/-- The barycentric subalgebra $\langle S \rangle$ generated by a subset $S \subseteq A$,
defined as the intersection of all subalgebras containing $S$. -/
def span (S : Set A) : Subalgebra A where
  carrier := ⋂ (B : Subalgebra A) (_ : S ⊆ B), (B : Set A)
  op_mem' p _ _ hx hy := Set.mem_iInter₂.mpr fun B hB ↦
    B.op_mem p (Set.mem_iInter₂.mp hx B hB) (Set.mem_iInter₂.mp hy B hB)

/-- Definitional unfolding of `Barycentric.Subalgebra.span`. -/
theorem span_def (S : Set A) :
    (span S : Set A) = ⋂ (B : Subalgebra A) (_ : S ⊆ B), (B : Set A) := by rfl

/-- Every generating subset `S` is contained in `span S`. -/
theorem subset_span {S : Set A} : S ⊆ span S := fun _ hx ↦
  Set.mem_iInter₂.mpr fun _ hB ↦ hB hx

/-- Any element of `S` belongs to `span S`. -/
theorem mem_span_of_mem {S : Set A} {x : A} (hx : x ∈ S) : x ∈ span S :=
  subset_span hx

/-- Least-subalgebra universal property of `span S`. -/
theorem span_le {S : Set A} {B : Subalgebra A} : span S ≤ B ↔ S ⊆ B :=
  ⟨fun h ↦ subset_span.trans h, fun h _ hx ↦ Set.mem_iInter₂.mp hx B h⟩

theorem mem_span_iff {S : Set A} {x : A} :
    x ∈ span S ↔ ∀ B : Subalgebra A, S ⊆ B → x ∈ B :=
  Set.mem_iInter₂

@[simp] theorem span_empty : span (∅ : Set A) = ⊥ :=
  le_antisymm (span_le.mpr (Set.empty_subset _)) bot_le

/-- Induction principle for membership in the generated subalgebra `span S`. -/
@[elab_as_elim]
theorem span_induction {S : Set A} {p : A → Prop}
    (mem : ∀ x ∈ S, p x)
    (op : ∀ (q : Set.Ioo (0 : ℝ) 1) {x y : A}, p x → p y → p (Algebra.op q x y))
    {x : A} (hx : x ∈ span S) : p x := by
  let B : Subalgebra A := { carrier := {z | p z}, op_mem' := op }
  exact mem_span_iff.mp hx B mem

end Basics

/-- Galois insertion between `span` and coercion to `Set A`. -/
def gi (A : Type*) [Algebra A] :
    GaloisInsertion (span : Set A → Subalgebra A) (fun B ↦ (B : Set A)) where
  choice S _ := span S
  gc _ _ := span_le
  le_l_u _ := subset_span
  choice_eq _ _ := rfl

end Subalgebra

/-! ### Homomorphisms, Isomorphisms, Products, and Function Spaces -/

/-- A **barycentric algebra homomorphism** $f : A \to A'$ preserves all barycentric operations
$\underline{p}$ for $p \in I^\circ$. -/
@[ext]
structure Hom (A A' : Type*) [Algebra A] [Algebra A'] where
  /-- The underlying function of a barycentric homomorphism. -/
  toFun : A → A'
  /-- Preservation of every open barycentric operation $\underline{p}$. -/
  map_op' : ∀ (p : Set.Ioo (0 : ℝ) 1) (x y : A),
    toFun (Algebra.op p x y) = Algebra.op p (toFun x) (toFun y)

namespace Hom

section API

variable {A A' A'' : Type*} [Algebra A] [Algebra A'] [Algebra A'']

/-- `FunLike` coercion for barycentric homomorphisms. -/
instance instFunLike : FunLike (Hom A A') A A' where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem coe_mk (f : A → A') (hf) : ((⟨f, hf⟩ : Hom A A') : A → A') = f := by rfl

@[simp, grind =] theorem map_op (f : Hom A A') (p : Set.Ioo (0 : ℝ) 1) (x y : A) :
    f (Algebra.op p x y) = Algebra.op p (f x) (f y) :=
  f.map_op' p x y

/-- Composition of barycentric homomorphisms. -/
def comp (g : Hom A' A'') (f : Hom A A') : Hom A A'' where
  toFun := g ∘ f
  map_op' p x y := by simp

@[simp] theorem comp_apply (g : Hom A' A'') (f : Hom A A') (x : A) :
    (g.comp f) x = g (f x) := by rfl

/-- Inclusion of a barycentric subalgebra as a barycentric homomorphism. -/
def subtype (B : Subalgebra A) : Hom B A where
  toFun := Subtype.val
  map_op' _ _ _ := rfl

@[simp] theorem subtype_apply (B : Subalgebra A) (x : B) : subtype B x = x.val := by rfl

/-- Range of a barycentric homomorphism, as a subalgebra of the codomain. -/
def range (f : Hom A A') : Subalgebra A' where
  carrier := Set.range f
  op_mem' p _ _ := by
    rintro ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨Algebra.op p x y, f.map_op p x y⟩

@[simp] theorem mem_range {f : Hom A A'} {y : A'} : y ∈ range f ↔ ∃ x, f x = y := by rfl

end API

/-- The identity barycentric homomorphism on `A`. -/
def id (A : Type*) [Algebra A] : Hom A A where
  toFun := _root_.id
  map_op' _ _ _ := rfl

@[simp] theorem id_apply {A : Type*} [Algebra A] (x : A) : id A x = x := by rfl

@[simp] theorem id_comp {A A' : Type*} [Algebra A] [Algebra A'] (f : Hom A A') :
    (id A').comp f = f := by ext; rfl

@[simp] theorem comp_id {A A' : Type*} [Algebra A] [Algebra A'] (f : Hom A A') :
    f.comp (id A) = f := by ext; rfl

/-- Constant map into a barycentric algebra, as a barycentric homomorphism. -/
def const (A : Type*) {A' : Type*} [Algebra A] [Algebra A'] (c : A') : Hom A A' where
  toFun _ := c
  map_op' p _ _ := (Algebra.idem p c).symm

@[simp] theorem const_apply {A A' : Type*} [Algebra A] [Algebra A'] (c : A') (x : A) :
    const A c x = c := by rfl

end Hom

/-- A **barycentric algebra isomorphism** (`Barycentric.Equiv A A'`) is a bijective barycentric
homomorphism. -/
structure Equiv (A A' : Type*) [Algebra A] [Algebra A'] where
  /-- The underlying bijection between `A` and `A'`. -/
  toEquiv : A ≃ A'
  /-- Preservation of every open barycentric operation $\underline{p}$. -/
  map_op' : ∀ (p : Set.Ioo (0 : ℝ) 1) (x y : A),
    toEquiv (Algebra.op p x y) = Algebra.op p (toEquiv x) (toEquiv y)

namespace Equiv

section API

variable {A A' A'' : Type*} [Algebra A] [Algebra A'] [Algebra A'']

/-- `EquivLike` instance for barycentric algebra isomorphisms. -/
instance instEquivLike : EquivLike (Equiv A A') A A' where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv
  right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂
    congr
    exact DFunLike.coe_injective h₁

@[ext] theorem ext {e₁ e₂ : Equiv A A'} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp] theorem coe_toEquiv (e : Equiv A A') : ⇑e.toEquiv = e := by rfl

@[simp, grind =] theorem map_op (e : Equiv A A') (p : Set.Ioo (0 : ℝ) 1) (x y : A) :
    e (Algebra.op p x y) = Algebra.op p (e x) (e y) :=
  e.map_op' p x y

/-- Underlying barycentric homomorphism of a barycentric algebra isomorphism. -/
def toHom (e : Equiv A A') : Hom A A' where
  toFun := e
  map_op' := e.map_op

theorem coe_toHom (e : Equiv A A') : (e.toHom : A → A') = e := by rfl

/-- Symmetric inverse of a barycentric algebra isomorphism. -/
def symm (e : Equiv A A') : Equiv A' A where
  toEquiv := e.toEquiv.symm
  map_op' p x y := e.toEquiv.injective <| by
    change e (e.toEquiv.symm (Algebra.op p x y)) =
      e (Algebra.op p (e.toEquiv.symm x) (e.toEquiv.symm y))
    have h1 : e (e.toEquiv.symm (Algebra.op p x y)) = Algebra.op p x y :=
      e.toEquiv.apply_symm_apply _
    have h2 : e (e.toEquiv.symm x) = x := e.toEquiv.apply_symm_apply x
    have h3 : e (e.toEquiv.symm y) = y := e.toEquiv.apply_symm_apply y
    rw [h1, e.map_op, h2, h3]

@[simp] theorem apply_symm_apply (e : Equiv A A') (y : A') : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

@[simp] theorem symm_apply_apply (e : Equiv A A') (x : A) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

/-- Composition of barycentric algebra isomorphisms. -/
def trans (e₁ : Equiv A A') (e₂ : Equiv A' A'') : Equiv A A'' where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_op' p x y := by
    change e₂ (e₁ (Algebra.op p x y)) = Algebra.op p (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [e₁.map_op, e₂.map_op]

/-- A bijective barycentric homomorphism is a barycentric algebra isomorphism. -/
noncomputable def ofBijective (f : Hom A A') (hf : Function.Bijective f) : Equiv A A' where
  toEquiv := _root_.Equiv.ofBijective f hf
  map_op' := f.map_op'

end API

/-- Identity barycentric algebra isomorphism on `A`. -/
def refl (A : Type*) [Algebra A] : Equiv A A where
  toEquiv := _root_.Equiv.refl A
  map_op' _ _ _ := rfl

end Equiv

namespace Subalgebra

section Maps

variable {A A' : Type*} [Algebra A] [Algebra A']

/-- Image of a barycentric subalgebra under a barycentric homomorphism. -/
def map (f : Hom A A') (B : Subalgebra A) : Subalgebra A' where
  carrier := f '' B
  op_mem' p _ _ := by
    rintro ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨Algebra.op p x y, B.op_mem p hx hy, f.map_op p x y⟩

@[simp] theorem mem_map {f : Hom A A'} {B : Subalgebra A} {y : A'} :
    y ∈ B.map f ↔ ∃ x ∈ B, f x = y := by rfl

/-- Preimage of a barycentric subalgebra under a barycentric homomorphism. -/
def comap (f : Hom A A') (B : Subalgebra A') : Subalgebra A where
  carrier := f ⁻¹' B
  op_mem' p _ _ hx hy := by
    change f (Algebra.op p _ _) ∈ B
    rw [f.map_op]
    exact B.op_mem p hx hy

@[simp] theorem mem_comap {f : Hom A A'} {B : Subalgebra A'} {x : A} :
    x ∈ B.comap f ↔ f x ∈ B := by rfl

/-- Homomorphisms commute with `Subalgebra.span`. -/
theorem map_span (f : Hom A A') (S : Set A) : (span S).map f = span (f '' S) := by
  refine le_antisymm ?_ (span_le.mpr ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact (span_le.mpr (fun z hz ↦ mem_span_of_mem ⟨z, hz, rfl⟩) :
      span S ≤ (span (f '' S)).comap f) hx
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, mem_span_of_mem hx, rfl⟩

end Maps

end Subalgebra

end Barycentric

/-! ### Pointwise Function Spaces, Hom-Sets, and Direct Products -/

/-- Pointwise barycentric algebra structure on a dependent function space `∀ i, B i`. -/
instance Pi.instBarycentricAlgebra {ι : Type*} {B : ι → Type*}
    [∀ i, Barycentric.Algebra (B i)] : Barycentric.Algebra (∀ i, B i) where
  op p f g i := Barycentric.Algebra.op p (f i) (g i)
  idem p f := funext fun i ↦ Barycentric.Algebra.idem p (f i)
  skew_comm p f g := funext fun i ↦ Barycentric.Algebra.skew_comm p (f i) (g i)
  skew_assoc p q f g h := funext fun i ↦ Barycentric.Algebra.skew_assoc p q (f i) (g i) (h i)

@[simp, grind =] theorem Pi.barycentricAlgebra_op_apply {ι : Type*} {B : ι → Type*}
    [∀ i, Barycentric.Algebra (B i)] (p : Set.Ioo (0 : ℝ) 1) (f g : ∀ i, B i) (i : ι) :
    Barycentric.Algebra.op p f g i = Barycentric.Algebra.op p (f i) (g i) := by rfl

/-- Pointwise cancellativity on a dependent function space `∀ i, B i`. -/
instance Pi.instBarycentricIsCancellative {ι : Type*} {B : ι → Type*}
    [∀ i, Barycentric.Algebra (B i)] [∀ i, Barycentric.IsCancellative (B i)] :
    Barycentric.IsCancellative (∀ i, B i) where
  cancel_left p {_ _ _} h := funext fun i ↦
    Barycentric.IsCancellative.cancel_left p (congrFun h i)

/-- Direct product of two barycentric algebras with componentwise operations. -/
instance Prod.instBarycentricAlgebra {A A' : Type*}
    [Barycentric.Algebra A] [Barycentric.Algebra A'] : Barycentric.Algebra (A × A') where
  op p x y := (Barycentric.Algebra.op p x.1 y.1, Barycentric.Algebra.op p x.2 y.2)
  idem p x := Prod.ext (Barycentric.Algebra.idem p x.1) (Barycentric.Algebra.idem p x.2)
  skew_comm p x y :=
    Prod.ext (Barycentric.Algebra.skew_comm p x.1 y.1) (Barycentric.Algebra.skew_comm p x.2 y.2)
  skew_assoc p q x y z := Prod.ext
    (Barycentric.Algebra.skew_assoc p q x.1 y.1 z.1)
    (Barycentric.Algebra.skew_assoc p q x.2 y.2 z.2)

@[simp, grind =] theorem Prod.barycentricAlgebra_op {A A' : Type*}
    [Barycentric.Algebra A] [Barycentric.Algebra A'] (p : Set.Ioo (0 : ℝ) 1) (x y : A × A') :
    Barycentric.Algebra.op p x y =
      (Barycentric.Algebra.op p x.1 y.1, Barycentric.Algebra.op p x.2 y.2) := by rfl

/-- Direct product of cancellative barycentric algebras is cancellative. -/
instance Prod.instBarycentricIsCancellative {A A' : Type*}
    [Barycentric.Algebra A] [Barycentric.Algebra A']
    [Barycentric.IsCancellative A] [Barycentric.IsCancellative A'] :
    Barycentric.IsCancellative (A × A') where
  cancel_left p {_ _ _} h := Prod.ext
    (Barycentric.IsCancellative.cancel_left p (congrArg Prod.fst h))
    (Barycentric.IsCancellative.cancel_left p (congrArg Prod.snd h))

/-- The unique barycentric algebra structure on `Unit`. -/
instance Unit.instBarycentricAlgebra : Barycentric.Algebra Unit where
  op _ _ _ := ()
  idem _ _ := rfl
  skew_comm _ _ _ := rfl
  skew_assoc _ _ _ _ _ := rfl

/-- The one-element barycentric algebra `Unit` is cancellative. -/
instance Unit.instBarycentricIsCancellative : Barycentric.IsCancellative Unit where
  cancel_left _ {_ _ _} _ := rfl

namespace Barycentric.Hom

/-- The hom-set `Barycentric.Hom A A'` as a subalgebra of `A → A'` under pointwise
barycentric operations (closed by `Barycentric.entropic`). -/
def barycentricSubalgebra (A A' : Type*) [Algebra A] [Algebra A'] : Subalgebra (A → A') where
  carrier := { f : A → A' | ∀ (q : Set.Ioo (0 : ℝ) 1) (x y : A),
    f (Algebra.op q x y) = Algebra.op q (f x) (f y) }
  op_mem' p f g hf hg q x y := by
    change Algebra.op p (f (Algebra.op q x y)) (g (Algebra.op q x y)) =
      Algebra.op q (Algebra.op p (f x) (g x)) (Algebra.op p (f y) (g y))
    rw [hf q x y, hg q x y]
    exact (entropic p q (f x) (g x) (f y) (g y)).symm

/-- Pointwise barycentric algebra structure on `Barycentric.Hom A A'`. -/
instance instAlgebra {A A' : Type*} [Algebra A] [Algebra A'] : Algebra (Hom A A') where
  op p f g :=
    { toFun := fun x ↦ Algebra.op p (f x) (g x)
      map_op' := fun q x y ↦ by
        simp only [Hom.map_op]
        exact (entropic p q (f x) (g x) (f y) (g y)).symm }
  idem p f := Hom.ext (funext fun x ↦ Algebra.idem p (f x))
  skew_comm p f g := Hom.ext (funext fun x ↦ Algebra.skew_comm p (f x) (g x))
  skew_assoc p q f g h := Hom.ext (funext fun x ↦ Algebra.skew_assoc p q (f x) (g x) (h x))

@[simp, grind =] theorem op_apply {A A' : Type*} [Algebra A] [Algebra A']
    (p : Set.Ioo (0 : ℝ) 1) (f g : Hom A A') (x : A) :
    (Algebra.op p f g : Hom A A') x = Algebra.op p (f x) (g x) := by
  change (instAlgebra.op p f g : A → A') x = Algebra.op p (f x) (g x)
  rfl

end Barycentric.Hom

end
