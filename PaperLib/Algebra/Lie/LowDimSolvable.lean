module

public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import TauCeti.Algebra.Lie.Heisenberg.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Low-Dimensional Solvable and Filiform Nilpotent Lie Algebras

This module constructs three canonical low-dimensional Lie algebras over an arbitrary commutative
ring `R` (Patera--Winternitz types $\mathbf{A_{4.1}}$, $\mathbf{A_{3.2}}$, and
$\mathbf{A_{3.2}} \oplus \mathbf{A_1}$) and establishes their structural invariants without any
characteristic restriction:

1. **The 4-dimensional Engel filiform nilpotent Lie algebra `LieAlgebra.Engel R`**
   ($\mathbf{A_{4.1}}$): free of rank `4` on `e1, e2, e3, e4` with nonvanishing brackets
   `⁅e2, e4⁆ = e1` and `⁅e3, e4⁆ = e2`. Its derived ideal is spanned by `e1, e2` (rank `2`),
   `derivedSeries R (Engel R) 2 = ⊥` (solvable), its lower central series descends strictly as
   `span {e1, e2}`, `span {e1}`, `⊥` (nilpotent of class `3` over `[Nontrivial R]`), and its
   center is `span {e1}` (rank `1`).
2. **The 3-dimensional Jordan solvable Lie algebra `LieAlgebra.JordanSolvable3 R`**
   ($\mathbf{A_{3.2}}$): free of rank `3` on `e1, e2, e3` with nonvanishing brackets
   `⁅e1, e3⁆ = e1`, `⁅e2, e3⁆ = e1 + e2`. Its derived ideal is `span {e1, e2}` (rank `2`),
   `derivedSeries R (JordanSolvable3 R) 2 = ⊥` (solvable), its lower central series stabilizes
   at `derivedSeries R (JordanSolvable3 R) 1` for all `n + 1` (non-nilpotent over
   `[Nontrivial R]`), its center is `⊥`, and it is not isomorphic to `TauCeti.heisenberg R` over
   `[Nontrivial R]`.
3. **The 4-dimensional central extension `LieAlgebra.JordanSolvable3Ext R`**
   ($\mathbf{A_{3.2}} \oplus \mathbf{A_1}$): free of rank `4` on `e1, e2, e3, e4` with brackets
   `⁅e1, e3⁆ = e1`, `⁅e2, e3⁆ = e1 + e2`, and `e4` central. Its derived ideal is spanned by
   `e1, e2` (rank `2`), `derivedSeries R (JordanSolvable3Ext R) 2 = ⊥` (solvable), its lower
   central series stabilizes at `derivedSeries R (JordanSolvable3Ext R) 1` for all `n + 1`
   (non-nilpotent over `[Nontrivial R]`), its center is `span {e4}` (rank `1`), and it is not
   isomorphic to `Engel R` over `[Nontrivial R]`.

## Main declarations

* `LieAlgebra.Engel`, `LieAlgebra.Engel.basis`, `LieAlgebra.Engel.finrank_engel`,
  `LieAlgebra.Engel.mem_derivedSeries_one_iff`, `LieAlgebra.Engel.derivedSeries_two_eq_bot`,
  `LieAlgebra.Engel.lowerCentralSeries_one_eq_derivedSeries_one`,
  `LieAlgebra.Engel.mem_lowerCentralSeries_two_iff`,
  `LieAlgebra.Engel.lowerCentralSeries_three_eq_bot`, `LieAlgebra.Engel.mem_center_iff`,
  `LieAlgebra.Engel.finrank_derivedSeries_one`, `LieAlgebra.Engel.finrank_center`,
  `LieAlgebra.Engel.not_isLieAbelian`, `LieAlgebra.Engel.lowerCentralSeries_two_ne_bot`.
* `LieAlgebra.JordanSolvable3`, `LieAlgebra.JordanSolvable3.basis`,
  `LieAlgebra.JordanSolvable3.finrank_jordanSolvable3`,
  `LieAlgebra.JordanSolvable3.mem_derivedSeries_one_iff`,
  `LieAlgebra.JordanSolvable3.derivedSeries_two_eq_bot`,
  `LieAlgebra.JordanSolvable3.lowerCentralSeries_succ_eq_derivedSeries_one`,
  `LieAlgebra.JordanSolvable3.not_isNilpotent`, `LieAlgebra.JordanSolvable3.center_eq_bot`,
  `LieAlgebra.JordanSolvable3.finrank_derivedSeries_one`,
  `LieAlgebra.JordanSolvable3.isEmpty_lieEquiv_heisenberg`.
* `LieAlgebra.JordanSolvable3Ext`, `LieAlgebra.JordanSolvable3Ext.basis`,
  `LieAlgebra.JordanSolvable3Ext.finrank_jordanSolvable3Ext`,
  `LieAlgebra.JordanSolvable3Ext.mem_derivedSeries_one_iff`,
  `LieAlgebra.JordanSolvable3Ext.derivedSeries_two_eq_bot`,
  `LieAlgebra.JordanSolvable3Ext.lowerCentralSeries_succ_eq_derivedSeries_one`,
  `LieAlgebra.JordanSolvable3Ext.not_isNilpotent`,
  `LieAlgebra.JordanSolvable3Ext.mem_center_iff`,
  `LieAlgebra.JordanSolvable3Ext.finrank_derivedSeries_one`,
  `LieAlgebra.JordanSolvable3Ext.finrank_center`,
  `LieAlgebra.JordanSolvable3Ext.isEmpty_engel_lieEquiv`.
-/

@[expose] public section

namespace LieAlgebra

/-! ### The 4-dimensional Engel filiform nilpotent Lie algebra (`A₄.₁`) -/

/-- **The 4-dimensional Engel filiform nilpotent Lie algebra** ($\mathbf{A_{4.1}}$) over `R`.
Free of rank `4` on `e1, e2, e3, e4` with nonvanishing brackets `⁅e2, e4⁆ = e1` and
`⁅e3, e4⁆ = e2`. -/
@[ext]
structure Engel (R : Type*) where
  /-- Coordinate along the central generator `e1`. -/
  c1 : R
  /-- Coordinate along `e2`. -/
  c2 : R
  /-- Coordinate along `e3`. -/
  c3 : R
  /-- Coordinate along the filiform acting element `e4`. -/
  c4 : R

namespace Engel

section ModuleStructure

/-- Componentwise scalar multiplication on `Engel R`. -/
instance {S R : Type*} [SMul S R] : SMul S (Engel R) :=
  ⟨fun s x ↦ ⟨s • x.c1, s • x.c2, s • x.c3, s • x.c4⟩⟩

@[simp, grind =] theorem smul_c1 {S R : Type*} [SMul S R] (s : S) (x : Engel R) :
    (s • x).c1 = s • x.c1 := rfl

@[simp, grind =] theorem smul_c2 {S R : Type*} [SMul S R] (s : S) (x : Engel R) :
    (s • x).c2 = s • x.c2 := rfl

@[simp, grind =] theorem smul_c3 {S R : Type*} [SMul S R] (s : S) (x : Engel R) :
    (s • x).c3 = s • x.c3 := rfl

@[simp, grind =] theorem smul_c4 {S R : Type*} [SMul S R] (s : S) (x : Engel R) :
    (s • x).c4 = s • x.c4 := rfl

variable {R : Type*} [AddCommGroup R]

/-- Zero element of `Engel R`. -/
instance : Zero (Engel R) := ⟨⟨0, 0, 0, 0⟩⟩

/-- Componentwise addition on `Engel R`. -/
instance : Add (Engel R) :=
  ⟨fun x y ↦ ⟨x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4⟩⟩

/-- Componentwise negation on `Engel R`. -/
instance : Neg (Engel R) := ⟨fun x ↦ ⟨-x.c1, -x.c2, -x.c3, -x.c4⟩⟩

/-- Componentwise subtraction on `Engel R`. -/
instance : Sub (Engel R) :=
  ⟨fun x y ↦ ⟨x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3, x.c4 - y.c4⟩⟩

@[simp, grind =] theorem zero_c1 : (0 : Engel R).c1 = 0 := rfl

@[simp, grind =] theorem zero_c2 : (0 : Engel R).c2 = 0 := rfl

@[simp, grind =] theorem zero_c3 : (0 : Engel R).c3 = 0 := rfl

@[simp, grind =] theorem zero_c4 : (0 : Engel R).c4 = 0 := rfl

@[simp, grind =] theorem add_c1 (x y : Engel R) : (x + y).c1 = x.c1 + y.c1 := rfl

@[simp, grind =] theorem add_c2 (x y : Engel R) : (x + y).c2 = x.c2 + y.c2 := rfl

@[simp, grind =] theorem add_c3 (x y : Engel R) : (x + y).c3 = x.c3 + y.c3 := rfl

@[simp, grind =] theorem add_c4 (x y : Engel R) : (x + y).c4 = x.c4 + y.c4 := rfl

@[simp, grind =] theorem neg_c1 (x : Engel R) : (-x).c1 = -x.c1 := rfl

@[simp, grind =] theorem neg_c2 (x : Engel R) : (-x).c2 = -x.c2 := rfl

@[simp, grind =] theorem neg_c3 (x : Engel R) : (-x).c3 = -x.c3 := rfl

@[simp, grind =] theorem neg_c4 (x : Engel R) : (-x).c4 = -x.c4 := rfl

@[simp, grind =] theorem sub_c1 (x y : Engel R) : (x - y).c1 = x.c1 - y.c1 := rfl

@[simp, grind =] theorem sub_c2 (x y : Engel R) : (x - y).c2 = x.c2 - y.c2 := rfl

@[simp, grind =] theorem sub_c3 (x y : Engel R) : (x - y).c3 = x.c3 - y.c3 := rfl

@[simp, grind =] theorem sub_c4 (x y : Engel R) : (x - y).c4 = x.c4 - y.c4 := rfl

/-- Componentwise additive commutative group structure on `Engel R`. -/
instance : AddCommGroup (Engel R) :=
  Function.Injective.addCommGroup
    (fun x : Engel R ↦ ((x.c1, x.c2), (x.c3, x.c4)))
    (fun x y h ↦ by
      cases x; cases y; simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise `S`-module structure on `Engel R`. -/
instance {S : Type*} [Semiring S] [Module S R] : Module S (Engel R) where
  one_smul x := by ext <;> simp
  mul_smul r s x := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r x y := by ext <;> simp [smul_add]
  add_smul r s x := by ext <;> simp [add_smul]
  zero_smul x := by ext <;> simp

end ModuleStructure

section LieStructure

variable {R : Type*} [CommRing R]

/-- The filiform Lie bracket on `Engel R`. -/
instance : Bracket (Engel R) (Engel R) where
  bracket x y := ⟨x.c2 * y.c4 - x.c4 * y.c2, x.c3 * y.c4 - x.c4 * y.c3, 0, 0⟩

@[simp, grind =] theorem lie_c1 (x y : Engel R) : ⁅x, y⁆.c1 = x.c2 * y.c4 - x.c4 * y.c2 := rfl

@[simp, grind =] theorem lie_c2 (x y : Engel R) : ⁅x, y⁆.c2 = x.c3 * y.c4 - x.c4 * y.c3 := rfl

@[simp, grind =] theorem lie_c3 (x y : Engel R) : ⁅x, y⁆.c3 = 0 := rfl

@[simp, grind =] theorem lie_c4 (x y : Engel R) : ⁅x, y⁆.c4 = 0 := rfl

/-- Lie ring structure on `Engel R`. -/
instance : LieRing (Engel R) where
  add_lie x y z := by ext <;> simp <;> ring
  lie_add x y z := by ext <;> simp <;> ring
  lie_self x := by ext <;> simp [mul_comm]
  leibniz_lie x y z := by ext <;> simp; ring

/-- `R`-Lie algebra structure on `Engel R`. -/
instance : LieAlgebra R (Engel R) where
  lie_smul r x y := by ext <;> simp <;> ring

variable (R)

/-- Canonical first basis vector `e1 = ⟨1, 0, 0, 0⟩` of `Engel R` (central generator). -/
def e1 : Engel R := ⟨1, 0, 0, 0⟩

/-- Canonical second basis vector `e2 = ⟨0, 1, 0, 0⟩` of `Engel R`. -/
def e2 : Engel R := ⟨0, 1, 0, 0⟩

/-- Canonical third basis vector `e3 = ⟨0, 0, 1, 0⟩` of `Engel R`. -/
def e3 : Engel R := ⟨0, 0, 1, 0⟩

/-- Canonical fourth basis vector `e4 = ⟨0, 0, 0, 1⟩` of `Engel R`. -/
def e4 : Engel R := ⟨0, 0, 0, 1⟩

theorem e1_def : e1 R = ⟨1, 0, 0, 0⟩ := rfl

theorem e2_def : e2 R = ⟨0, 1, 0, 0⟩ := rfl

theorem e3_def : e3 R = ⟨0, 0, 1, 0⟩ := rfl

theorem e4_def : e4 R = ⟨0, 0, 0, 1⟩ := rfl

@[simp] theorem e1_lie (x : Engel R) : ⁅e1 R, x⁆ = 0 := by ext <;> simp [e1_def]

@[simp] theorem lie_e1 (x : Engel R) : ⁅x, e1 R⁆ = 0 := by ext <;> simp [e1_def]

@[simp] theorem lie_e2_e3 : ⁅e2 R, e3 R⁆ = 0 := by ext <;> simp [e2_def, e3_def]

@[simp] theorem lie_e3_e2 : ⁅e3 R, e2 R⁆ = 0 := by ext <;> simp [e2_def, e3_def]

@[simp] theorem lie_e2_e4 : ⁅e2 R, e4 R⁆ = e1 R := by ext <;> simp [e1_def, e2_def, e4_def]

@[simp] theorem lie_e4_e2 : ⁅e4 R, e2 R⁆ = -e1 R := by ext <;> simp [e1_def, e2_def, e4_def]

@[simp] theorem lie_e3_e4 : ⁅e3 R, e4 R⁆ = e2 R := by ext <;> simp [e2_def, e3_def, e4_def]

@[simp] theorem lie_e4_e3 : ⁅e4 R, e3 R⁆ = -e2 R := by ext <;> simp [e2_def, e3_def, e4_def]

/-- Coordinate `R`-linear equivalence `Engel R ≃ₗ[R] (Fin 4 → R)`. -/
def toFunLinearEquiv : Engel R ≃ₗ[R] (Fin 4 → R) where
  toFun x := ![x.c1, x.c2, x.c3, x.c4]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

theorem toFunLinearEquiv_def (x : Engel R) :
    toFunLinearEquiv R x = ![x.c1, x.c2, x.c3, x.c4] := rfl

@[simp, grind =] theorem toFunLinearEquiv_apply (x : Engel R) :
    toFunLinearEquiv R x = ![x.c1, x.c2, x.c3, x.c4] := rfl

@[simp, grind =] theorem toFunLinearEquiv_symm_apply (v : Fin 4 → R) :
    (toFunLinearEquiv R).symm v = ⟨v 0, v 1, v 2, v 3⟩ := rfl

/-- Canonical `R`-basis `(e1, e2, e3, e4)` of `Engel R`. -/
noncomputable def basis : Module.Basis (Fin 4) R (Engel R) :=
  Module.Basis.ofEquivFun (toFunLinearEquiv R)

theorem basis_def : basis R = Module.Basis.ofEquivFun (toFunLinearEquiv R) := rfl

@[simp] theorem basis_equivFun : (basis R).equivFun = toFunLinearEquiv R :=
  Module.Basis.equivFun_ofEquivFun _

@[simp] theorem basis_zero : basis R 0 = e1 R := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [e1_def]

@[simp] theorem basis_one : basis R 1 = e2 R := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [e2_def]

@[simp] theorem basis_two : basis R 2 = e3 R := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [e3_def]

@[simp] theorem basis_three : basis R 3 = e4 R := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [e4_def]

/-- `Engel R` is a free `R`-module of rank `4`. -/
instance : Module.Free R (Engel R) := Module.Free.of_equiv (toFunLinearEquiv R).symm

/-- `Engel R` is a finite `R`-module. -/
instance : Module.Finite R (Engel R) := Module.Finite.equiv (toFunLinearEquiv R).symm

/-- `Engel R` is nontrivial whenever `R` is nontrivial. -/
instance [Nontrivial R] : Nontrivial (Engel R) := (toFunLinearEquiv R).symm.injective.nontrivial

/-- `Engel R` has rank `4` over any commutative ring with the strong rank condition. -/
@[simp] theorem finrank_eq_four [StrongRankCondition R] : Module.finrank R (Engel R) = 4 := by
  rw [(toFunLinearEquiv R).finrank_eq, Module.finrank_fin_fun]

/-- Over a field `K`, the Engel Lie algebra has dimension `4`. -/
theorem finrank_engel (K : Type*) [Field K] : Module.finrank K (Engel K) = 4 := finrank_eq_four K

variable {R}

/-- Exact coordinate characterization of the first derived ideal of `Engel R`:
`x ∈ [Engel R, Engel R]` if and only if `x.c3 = 0 ∧ x.c4 = 0`. -/
theorem mem_derivedSeries_one_iff (x : Engel R) :
    x ∈ derivedSeries R (Engel R) 1 ↔ x.c3 = 0 ∧ x.c4 = 0 := by
  constructor
  · intro hx
    rw [← LieSubmodule.mem_toSubmodule, derivedSeries_def, derivedSeriesOfIdeal_succ,
      derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    refine Submodule.span_induction (p := fun y _ ↦ y.c3 = 0 ∧ y.c4 = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, -, b, -, rfl⟩; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · rintro y z _ _ ⟨hy3, hy4⟩ ⟨hz3, hz4⟩; simp [hy3, hy4, hz3, hz4]
    · rintro r y _ ⟨hy3, hy4⟩; simp [hy3, hy4]
  · rintro ⟨hc3, hc4⟩
    have hx : x = x.c1 • ⁅e2 R, e4 R⁆ + x.c2 • ⁅e3 R, e4 R⁆ := by
      rw [lie_e2_e4, lie_e3_e4]; ext <;> simp [e1_def, e2_def, hc3, hc4]
    rw [hx, derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    exact add_mem (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial))
      (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial))

/-- Exact coordinate characterization of the first lower central ideal of `Engel R`. -/
theorem mem_lowerCentralSeries_one_iff (x : Engel R) :
    x ∈ LieModule.lowerCentralSeries R (Engel R) (Engel R) 1 ↔ x.c3 = 0 ∧ x.c4 = 0 :=
  mem_derivedSeries_one_iff x

/-- Exact coordinate characterization of the second lower central ideal of `Engel R`:
`x ∈ C²(Engel R)` if and only if `x.c2 = 0 ∧ x.c3 = 0 ∧ x.c4 = 0`. -/
theorem mem_lowerCentralSeries_two_iff (x : Engel R) :
    x ∈ LieModule.lowerCentralSeries R (Engel R) (Engel R) 2 ↔
      x.c2 = 0 ∧ x.c3 = 0 ∧ x.c4 = 0 := by
  constructor
  · intro hx
    rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    refine Submodule.span_induction (p := fun y _ ↦ y.c2 = 0 ∧ y.c3 = 0 ∧ y.c4 = 0)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, -, b, hb, rfl⟩
      obtain ⟨hb3, hb4⟩ := (mem_lowerCentralSeries_one_iff b).mp hb; simp [hb3, hb4]
    · exact ⟨rfl, rfl, rfl⟩
    · rintro y z _ _ ⟨hy2, hy3, hy4⟩ ⟨hz2, hz3, hz4⟩; simp [hy2, hy3, hy4, hz2, hz3, hz4]
    · rintro r y _ ⟨hy2, hy3, hy4⟩; simp [hy2, hy3, hy4]
  · rintro ⟨hc2, hc3, hc4⟩
    have he2 : e2 R ∈ LieModule.lowerCentralSeries R (Engel R) (Engel R) 1 :=
      (mem_lowerCentralSeries_one_iff (e2 R)).mpr ⟨rfl, rfl⟩
    have hx : x = x.c1 • ⁅-(e4 R), e2 R⁆ := by
      rw [neg_lie, lie_e4_e2, neg_neg]; ext <;> simp [e1_def, hc2, hc3, hc4]
    rw [hx, LieModule.lowerCentralSeries_succ]
    exact Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial he2)

/-- Exact coordinate characterization of the center of `Engel R`:
`x ∈ center R (Engel R)` if and only if `x.c2 = 0 ∧ x.c3 = 0 ∧ x.c4 = 0`. -/
theorem mem_center_iff (x : Engel R) :
    x ∈ center R (Engel R) ↔ x.c2 = 0 ∧ x.c3 = 0 ∧ x.c4 = 0 := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hx
    have h4 := hx (e4 R); have h2 := hx (e2 R)
    exact ⟨by simpa [e4_def] using congrArg c1 h4, by simpa [e4_def] using congrArg c2 h4,
      by simpa [e2_def] using congrArg c1 h2⟩
  · rintro ⟨hc2, hc3, hc4⟩ y; ext <;> simp [hc2, hc3, hc4]

variable (R)

/-- The second derived ideal of `Engel R` vanishes. -/
theorem derivedSeries_two_eq_bot : derivedSeries R (Engel R) 2 = ⊥ := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, LieSubmodule.lie_eq_bot_iff]
  intro x hx y hy
  obtain ⟨hx3, hx4⟩ := (mem_derivedSeries_one_iff x).mp hx
  obtain ⟨hy3, hy4⟩ := (mem_derivedSeries_one_iff y).mp hy
  ext <;> simp [hx3, hx4, hy3, hy4]

/-- `Engel R` is solvable (of derived length at most `2`). -/
instance instIsSolvable : LieAlgebra.IsSolvable (Engel R) :=
  LieAlgebra.IsSolvable.mk (R := R) (derivedSeries_two_eq_bot R)

/-- The first term of the lower central series of `Engel R` equals its first derived ideal. -/
theorem lowerCentralSeries_one_eq_derivedSeries_one :
    LieModule.lowerCentralSeries R (Engel R) (Engel R) 1 = derivedSeries R (Engel R) 1 := rfl

/-- The third term of the lower central series of `Engel R` vanishes. -/
theorem lowerCentralSeries_three_eq_bot :
    LieModule.lowerCentralSeries R (Engel R) (Engel R) 3 = ⊥ := by
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]
  intro x _ y hy
  obtain ⟨hy2, hy3, hy4⟩ := (mem_lowerCentralSeries_two_iff y).mp hy
  ext <;> simp [hy2, hy3, hy4]

/-- `Engel R` is nilpotent (of class at most `3`, and exactly `3` over `[Nontrivial R]`). -/
instance instIsNilpotent : LieRing.IsNilpotent (Engel R) :=
  (LieModule.isNilpotent_iff R _ _).mpr ⟨3, lowerCentralSeries_three_eq_bot R⟩

/-- The first derived ideal of `Engel R` is linearly isomorphic to `Fin 2 → R`. -/
def derivedSeriesOneEquivFun : (derivedSeries R (Engel R) 1) ≃ₗ[R] (Fin 2 → R) where
  toFun x := ![x.val.c1, x.val.c2]
  invFun v := ⟨⟨v 0, v 1, 0, 0⟩, (mem_derivedSeries_one_iff _).mpr ⟨rfl, rfl⟩⟩
  left_inv x := Subtype.ext (by
    obtain ⟨hc3, hc4⟩ := (mem_derivedSeries_one_iff x.val).mp x.property; ext <;> simp [hc3, hc4])
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

/-- The center of `Engel R` is linearly isomorphic to `R`. -/
def centerEquiv : (center R (Engel R)) ≃ₗ[R] R where
  toFun x := x.val.c1
  invFun r := ⟨⟨r, 0, 0, 0⟩, (mem_center_iff _).mpr ⟨rfl, rfl, rfl⟩⟩
  left_inv x := Subtype.ext (by
    obtain ⟨hc2, hc3, hc4⟩ := (mem_center_iff x.val).mp x.property; ext <;> simp [hc2, hc3, hc4])
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The derived ideal of `Engel K` has dimension `2` over any field `K`. -/
theorem finrank_derivedSeries_one (K : Type*) [Field K] :
    Module.finrank K (derivedSeries K (Engel K) 1) = 2 := by
  rw [(derivedSeriesOneEquivFun K).finrank_eq, Module.finrank_fin_fun]

/-- The center of `Engel K` has dimension `1` over any field `K`. -/
theorem finrank_center (K : Type*) [Field K] :
    Module.finrank K (center K (Engel K)) = 1 := by
  rw [(centerEquiv K).finrank_eq, Module.finrank_self]

/-- Over a nontrivial commutative ring, `Engel R` is non-abelian. -/
theorem not_isLieAbelian [Nontrivial R] : ¬ IsLieAbelian (Engel R) := fun h ↦
  one_ne_zero (congrArg c1 ((lie_e2_e4 R).symm.trans (h.trivial (e2 R) (e4 R))))

/-- Over a nontrivial commutative ring, `C²(Engel R) ≠ ⊥` (so the nilpotency class is `3`). -/
theorem lowerCentralSeries_two_ne_bot [Nontrivial R] :
    LieModule.lowerCentralSeries R (Engel R) (Engel R) 2 ≠ ⊥ := by
  intro h
  have hmem : e1 R ∈ LieModule.lowerCentralSeries R (Engel R) (Engel R) 2 :=
    (mem_lowerCentralSeries_two_iff (e1 R)).mpr ⟨rfl, rfl, rfl⟩
  rw [h, LieSubmodule.mem_bot] at hmem
  exact one_ne_zero (congrArg c1 hmem)

end LieStructure

end Engel

/-! ### The 3-dimensional Jordan solvable Lie algebra (`A₃.₂`) -/

/-- **The 3-dimensional Jordan solvable Lie algebra** ($\mathbf{A_{3.2}}$) over `R`.
Free of rank `3` on `e1, e2, e3` with nonvanishing brackets `⁅e1, e3⁆ = e1` and
`⁅e2, e3⁆ = e1 + e2`. -/
@[ext]
structure JordanSolvable3 (R : Type*) where
  /-- Coordinate along `e1`. -/
  c1 : R
  /-- Coordinate along `e2`. -/
  c2 : R
  /-- Coordinate along the acting generator `e3`. -/
  c3 : R

namespace JordanSolvable3

section ModuleStructure

/-- Componentwise scalar multiplication on `JordanSolvable3 R`. -/
instance {S R : Type*} [SMul S R] : SMul S (JordanSolvable3 R) :=
  ⟨fun s x ↦ ⟨s • x.c1, s • x.c2, s • x.c3⟩⟩

@[simp, grind =] theorem smul_c1 {S R : Type*} [SMul S R] (s : S) (x : JordanSolvable3 R) :
    (s • x).c1 = s • x.c1 := rfl

@[simp, grind =] theorem smul_c2 {S R : Type*} [SMul S R] (s : S) (x : JordanSolvable3 R) :
    (s • x).c2 = s • x.c2 := rfl

@[simp, grind =] theorem smul_c3 {S R : Type*} [SMul S R] (s : S) (x : JordanSolvable3 R) :
    (s • x).c3 = s • x.c3 := rfl

variable {R : Type*} [AddCommGroup R]

/-- Zero element of `JordanSolvable3 R`. -/
instance : Zero (JordanSolvable3 R) := ⟨⟨0, 0, 0⟩⟩

/-- Componentwise addition on `JordanSolvable3 R`. -/
instance : Add (JordanSolvable3 R) := ⟨fun x y ↦ ⟨x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩⟩

/-- Componentwise negation on `JordanSolvable3 R`. -/
instance : Neg (JordanSolvable3 R) := ⟨fun x ↦ ⟨-x.c1, -x.c2, -x.c3⟩⟩

/-- Componentwise subtraction on `JordanSolvable3 R`. -/
instance : Sub (JordanSolvable3 R) := ⟨fun x y ↦ ⟨x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩⟩

@[simp, grind =] theorem zero_c1 : (0 : JordanSolvable3 R).c1 = 0 := rfl

@[simp, grind =] theorem zero_c2 : (0 : JordanSolvable3 R).c2 = 0 := rfl

@[simp, grind =] theorem zero_c3 : (0 : JordanSolvable3 R).c3 = 0 := rfl

@[simp, grind =] theorem add_c1 (x y : JordanSolvable3 R) : (x + y).c1 = x.c1 + y.c1 := rfl

@[simp, grind =] theorem add_c2 (x y : JordanSolvable3 R) : (x + y).c2 = x.c2 + y.c2 := rfl

@[simp, grind =] theorem add_c3 (x y : JordanSolvable3 R) : (x + y).c3 = x.c3 + y.c3 := rfl

@[simp, grind =] theorem neg_c1 (x : JordanSolvable3 R) : (-x).c1 = -x.c1 := rfl

@[simp, grind =] theorem neg_c2 (x : JordanSolvable3 R) : (-x).c2 = -x.c2 := rfl

@[simp, grind =] theorem neg_c3 (x : JordanSolvable3 R) : (-x).c3 = -x.c3 := rfl

@[simp, grind =] theorem sub_c1 (x y : JordanSolvable3 R) : (x - y).c1 = x.c1 - y.c1 := rfl

@[simp, grind =] theorem sub_c2 (x y : JordanSolvable3 R) : (x - y).c2 = x.c2 - y.c2 := rfl

@[simp, grind =] theorem sub_c3 (x y : JordanSolvable3 R) : (x - y).c3 = x.c3 - y.c3 := rfl

/-- Componentwise additive commutative group structure on `JordanSolvable3 R`. -/
instance : AddCommGroup (JordanSolvable3 R) :=
  Function.Injective.addCommGroup
    (fun x : JordanSolvable3 R ↦ (x.c1, x.c2, x.c3))
    (fun x y h ↦ by
      cases x; cases y; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise `S`-module structure on `JordanSolvable3 R`. -/
instance {S : Type*} [Semiring S] [Module S R] : Module S (JordanSolvable3 R) where
  one_smul x := by ext <;> simp
  mul_smul r s x := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r x y := by ext <;> simp [smul_add]
  add_smul r s x := by ext <;> simp [add_smul]
  zero_smul x := by ext <;> simp

end ModuleStructure

section LieStructure

variable {R : Type*} [CommRing R]

/-- The Jordan solvable Lie bracket on `JordanSolvable3 R`. -/
instance : Bracket (JordanSolvable3 R) (JordanSolvable3 R) where
  bracket x y :=
    ⟨(x.c1 + x.c2) * y.c3 - x.c3 * (y.c1 + y.c2), x.c2 * y.c3 - x.c3 * y.c2, 0⟩

@[simp, grind =] theorem lie_c1 (x y : JordanSolvable3 R) :
    ⁅x, y⁆.c1 = (x.c1 + x.c2) * y.c3 - x.c3 * (y.c1 + y.c2) := rfl

@[simp, grind =] theorem lie_c2 (x y : JordanSolvable3 R) :
    ⁅x, y⁆.c2 = x.c2 * y.c3 - x.c3 * y.c2 := rfl

@[simp, grind =] theorem lie_c3 (x y : JordanSolvable3 R) : ⁅x, y⁆.c3 = 0 := rfl

/-- Lie ring structure on `JordanSolvable3 R`. -/
instance : LieRing (JordanSolvable3 R) where
  add_lie x y z := by ext <;> simp <;> ring
  lie_add x y z := by ext <;> simp <;> ring
  lie_self x := by ext <;> simp [mul_comm]
  leibniz_lie x y z := by ext <;> simp <;> ring

/-- `R`-Lie algebra structure on `JordanSolvable3 R`. -/
instance : LieAlgebra R (JordanSolvable3 R) where
  lie_smul r x y := by ext <;> simp <;> ring

variable (R)

/-- Canonical first basis vector `e1 = ⟨1, 0, 0⟩` of `JordanSolvable3 R`. -/
def e1 : JordanSolvable3 R := ⟨1, 0, 0⟩

/-- Canonical second basis vector `e2 = ⟨0, 1, 0⟩` of `JordanSolvable3 R`. -/
def e2 : JordanSolvable3 R := ⟨0, 1, 0⟩

/-- Canonical third basis vector `e3 = ⟨0, 0, 1⟩` of `JordanSolvable3 R`. -/
def e3 : JordanSolvable3 R := ⟨0, 0, 1⟩

theorem e1_def : e1 R = ⟨1, 0, 0⟩ := rfl

theorem e2_def : e2 R = ⟨0, 1, 0⟩ := rfl

theorem e3_def : e3 R = ⟨0, 0, 1⟩ := rfl

@[simp] theorem lie_e1_e2 : ⁅e1 R, e2 R⁆ = 0 := by ext <;> simp [e1_def, e2_def]

@[simp] theorem lie_e2_e1 : ⁅e2 R, e1 R⁆ = 0 := by ext <;> simp [e1_def, e2_def]

@[simp] theorem lie_e1_e3 : ⁅e1 R, e3 R⁆ = e1 R := by ext <;> simp [e1_def, e3_def]

@[simp] theorem lie_e3_e1 : ⁅e3 R, e1 R⁆ = -e1 R := by ext <;> simp [e1_def, e3_def]

@[simp] theorem lie_e2_e3 : ⁅e2 R, e3 R⁆ = e1 R + e2 R := by
  ext <;> simp [e1_def, e2_def, e3_def]

@[simp] theorem lie_e3_e2 : ⁅e3 R, e2 R⁆ = -(e1 R + e2 R) := by
  ext <;> simp [e1_def, e2_def, e3_def]

/-- Coordinate `R`-linear equivalence `JordanSolvable3 R ≃ₗ[R] (Fin 3 → R)`. -/
def toFunLinearEquiv : JordanSolvable3 R ≃ₗ[R] (Fin 3 → R) where
  toFun x := ![x.c1, x.c2, x.c3]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

theorem toFunLinearEquiv_def (x : JordanSolvable3 R) :
    toFunLinearEquiv R x = ![x.c1, x.c2, x.c3] := rfl

@[simp, grind =] theorem toFunLinearEquiv_apply (x : JordanSolvable3 R) :
    toFunLinearEquiv R x = ![x.c1, x.c2, x.c3] := rfl

@[simp, grind =] theorem toFunLinearEquiv_symm_apply (v : Fin 3 → R) :
    (toFunLinearEquiv R).symm v = ⟨v 0, v 1, v 2⟩ := rfl

/-- Canonical `R`-basis `(e1, e2, e3)` of `JordanSolvable3 R`. -/
noncomputable def basis : Module.Basis (Fin 3) R (JordanSolvable3 R) :=
  Module.Basis.ofEquivFun (toFunLinearEquiv R)

theorem basis_def : basis R = Module.Basis.ofEquivFun (toFunLinearEquiv R) := rfl

@[simp] theorem basis_equivFun : (basis R).equivFun = toFunLinearEquiv R :=
  Module.Basis.equivFun_ofEquivFun _

@[simp] theorem basis_zero : basis R 0 = e1 R := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [e1_def]

@[simp] theorem basis_one : basis R 1 = e2 R := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [e2_def]

@[simp] theorem basis_two : basis R 2 = e3 R := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [e3_def]

/-- `JordanSolvable3 R` is a free `R`-module of rank `3`. -/
instance : Module.Free R (JordanSolvable3 R) := Module.Free.of_equiv (toFunLinearEquiv R).symm

/-- `JordanSolvable3 R` is a finite `R`-module. -/
instance : Module.Finite R (JordanSolvable3 R) := Module.Finite.equiv (toFunLinearEquiv R).symm

/-- `JordanSolvable3 R` is nontrivial whenever `R` is nontrivial. -/
instance [Nontrivial R] : Nontrivial (JordanSolvable3 R) :=
  (toFunLinearEquiv R).symm.injective.nontrivial

/-- `JordanSolvable3 R` has rank `3` over any commutative ring with the strong rank condition. -/
@[simp] theorem finrank_eq_three [StrongRankCondition R] :
    Module.finrank R (JordanSolvable3 R) = 3 := by
  rw [(toFunLinearEquiv R).finrank_eq, Module.finrank_fin_fun]

/-- Over a field `K`, `JordanSolvable3 K` has dimension `3`. -/
theorem finrank_jordanSolvable3 (K : Type*) [Field K] :
    Module.finrank K (JordanSolvable3 K) = 3 := finrank_eq_three K

variable {R}

/-- Exact coordinate characterization of the first derived ideal of `JordanSolvable3 R`:
`x ∈ [JordanSolvable3 R, JordanSolvable3 R]` if and only if `x.c3 = 0`. -/
theorem mem_derivedSeries_one_iff (x : JordanSolvable3 R) :
    x ∈ derivedSeries R (JordanSolvable3 R) 1 ↔ x.c3 = 0 := by
  constructor
  · intro hx
    rw [← LieSubmodule.mem_toSubmodule, derivedSeries_def, derivedSeriesOfIdeal_succ,
      derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    refine Submodule.span_induction (p := fun y _ ↦ y.c3 = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, -, b, -, rfl⟩; rfl
    · rfl
    · rintro y z _ _ hy hz; simp [hy, hz]
    · rintro r y _ hy; simp [hy]
  · intro hc3
    have hx : x = (x.c1 - x.c2) • ⁅e1 R, e3 R⁆ + x.c2 • ⁅e2 R, e3 R⁆ := by
      rw [lie_e1_e3, lie_e2_e3]; ext <;> simp [e1_def, e2_def, hc3]
    rw [hx, derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    exact add_mem (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial))
      (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial))

variable (R)

/-- The second derived ideal of `JordanSolvable3 R` vanishes. -/
theorem derivedSeries_two_eq_bot : derivedSeries R (JordanSolvable3 R) 2 = ⊥ := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, LieSubmodule.lie_eq_bot_iff]
  intro x hx y hy
  have hx3 := (mem_derivedSeries_one_iff x).mp hx
  have hy3 := (mem_derivedSeries_one_iff y).mp hy
  ext <;> simp [hx3, hy3]

/-- `JordanSolvable3 R` is solvable (of derived length at most `2`). -/
instance instIsSolvable : LieAlgebra.IsSolvable (JordanSolvable3 R) :=
  LieAlgebra.IsSolvable.mk (R := R) (derivedSeries_two_eq_bot R)

/-- Every positive term of the lower central series of `JordanSolvable3 R` equals its first
derived ideal. -/
theorem lowerCentralSeries_succ_eq_derivedSeries_one (n : ℕ) :
    LieModule.lowerCentralSeries R (JordanSolvable3 R) (JordanSolvable3 R) (n + 1) =
      derivedSeries R (JordanSolvable3 R) 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply le_antisymm
    · rw [LieModule.lowerCentralSeries_succ, ih]
      exact LieSubmodule.mono_lie_right ⊤ (le_top : derivedSeries R (JordanSolvable3 R) 1 ≤ ⊤)
    · intro x hx
      have hc3 := (mem_derivedSeries_one_iff x).mp hx
      have he1 : e1 R ∈ derivedSeries R (JordanSolvable3 R) 1 :=
        (mem_derivedSeries_one_iff (e1 R)).mpr rfl
      have he2 : e2 R ∈ derivedSeries R (JordanSolvable3 R) 1 :=
        (mem_derivedSeries_one_iff (e2 R)).mpr rfl
      have hdecomp : x = (x.c1 - x.c2) • ⁅-(e3 R), e1 R⁆ + x.c2 • ⁅-(e3 R), e2 R⁆ := by
        rw [neg_lie, lie_e3_e1, neg_neg, neg_lie, lie_e3_e2, neg_neg]
        ext <;> simp [e1_def, e2_def, hc3]
      rw [hdecomp, LieModule.lowerCentralSeries_succ, ih]
      exact add_mem (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial he1))
        (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial he2))

/-- Over any nontrivial commutative ring, `JordanSolvable3 R` is not nilpotent. -/
theorem not_isNilpotent [Nontrivial R] : ¬ LieRing.IsNilpotent (JordanSolvable3 R) := by
  intro h
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff R _ _).mp h
  have h1 : LieModule.lowerCentralSeries R (JordanSolvable3 R) (JordanSolvable3 R) (k + 1) = ⊥ :=
    eq_bot_iff.mpr (hk ▸ LieModule.antitone_lowerCentralSeries R _ _ (Nat.le_succ k))
  rw [lowerCentralSeries_succ_eq_derivedSeries_one] at h1
  have hmem : e1 R ∈ derivedSeries R (JordanSolvable3 R) 1 :=
    (mem_derivedSeries_one_iff (e1 R)).mpr rfl
  rw [h1, LieSubmodule.mem_bot] at hmem
  exact one_ne_zero (congrArg c1 hmem)

/-- The center of `JordanSolvable3 R` is trivial over every commutative ring `R`. -/
@[simp] theorem center_eq_bot : center R (JordanSolvable3 R) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [LieModule.mem_maxTrivSubmodule] at hx
  have hc3 : x.c3 = 0 := by simpa [e1_def] using congrArg c1 (hx (e1 R))
  have hc2 : x.c2 = 0 := by simpa [e3_def] using congrArg c2 (hx (e3 R))
  have hc1 : x.c1 = 0 := by simpa [e3_def, hc2] using congrArg c1 (hx (e3 R))
  rw [LieSubmodule.mem_bot]
  ext <;> simp [hc1, hc2, hc3]

/-- The first derived ideal of `JordanSolvable3 R` is linearly isomorphic to `Fin 2 → R`. -/
def derivedSeriesOneEquivFun : (derivedSeries R (JordanSolvable3 R) 1) ≃ₗ[R] (Fin 2 → R) where
  toFun x := ![x.val.c1, x.val.c2]
  invFun v := ⟨⟨v 0, v 1, 0⟩, (mem_derivedSeries_one_iff _).mpr rfl⟩
  left_inv x := Subtype.ext (by ext <;> simp [(mem_derivedSeries_one_iff x.val).mp x.property])
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

/-- The derived ideal of `JordanSolvable3 K` has dimension `2` over any field `K`. -/
theorem finrank_derivedSeries_one (K : Type*) [Field K] :
    Module.finrank K (derivedSeries K (JordanSolvable3 K) 1) = 2 := by
  rw [(derivedSeriesOneEquivFun K).finrank_eq, Module.finrank_fin_fun]

/-- Over a nontrivial commutative ring, `JordanSolvable3 R` is non-abelian. -/
theorem not_isLieAbelian [Nontrivial R] : ¬ IsLieAbelian (JordanSolvable3 R) := fun h ↦
  one_ne_zero (congrArg c1 ((lie_e1_e3 R).symm.trans (h.trivial (e1 R) (e3 R))))

/-- Over any nontrivial commutative ring, `JordanSolvable3 R` is not isomorphic to
`TauCeti.heisenberg R` (the former is non-nilpotent whereas the latter is nilpotent). -/
theorem isEmpty_lieEquiv_heisenberg [Nontrivial R] :
    IsEmpty (JordanSolvable3 R ≃ₗ⁅R⁆ TauCeti.heisenberg R) :=
  ⟨fun e ↦ not_isNilpotent R ((LieEquiv.nilpotent_iff_equiv_nilpotent e).mpr inferInstance)⟩

end LieStructure

end JordanSolvable3

/-! ### The 4-dimensional central extension `A₃.₂ ⊕ A₁` -/

/-- **The 4-dimensional solvable Lie algebra** $\mathbf{A_{3.2}} \oplus \mathbf{A_1}$ over `R`:
the trivial 1-dimensional central extension of `JordanSolvable3 R`, free of rank `4` on
`e1, e2, e3, e4` with `⁅e1, e3⁆ = e1`, `⁅e2, e3⁆ = e1 + e2`, and `e4` central. -/
@[ext]
structure JordanSolvable3Ext (R : Type*) where
  /-- Coordinate along `e1`. -/
  c1 : R
  /-- Coordinate along `e2`. -/
  c2 : R
  /-- Coordinate along `e3`. -/
  c3 : R
  /-- Coordinate along the central generator `e4`. -/
  c4 : R

namespace JordanSolvable3Ext

section ModuleStructure

/-- Componentwise scalar multiplication on `JordanSolvable3Ext R`. -/
instance {S R : Type*} [SMul S R] : SMul S (JordanSolvable3Ext R) :=
  ⟨fun s x ↦ ⟨s • x.c1, s • x.c2, s • x.c3, s • x.c4⟩⟩

@[simp, grind =] theorem smul_c1 {S R : Type*} [SMul S R] (s : S) (x : JordanSolvable3Ext R) :
    (s • x).c1 = s • x.c1 := rfl

@[simp, grind =] theorem smul_c2 {S R : Type*} [SMul S R] (s : S) (x : JordanSolvable3Ext R) :
    (s • x).c2 = s • x.c2 := rfl

@[simp, grind =] theorem smul_c3 {S R : Type*} [SMul S R] (s : S) (x : JordanSolvable3Ext R) :
    (s • x).c3 = s • x.c3 := rfl

@[simp, grind =] theorem smul_c4 {S R : Type*} [SMul S R] (s : S) (x : JordanSolvable3Ext R) :
    (s • x).c4 = s • x.c4 := rfl

variable {R : Type*} [AddCommGroup R]

/-- Zero element of `JordanSolvable3Ext R`. -/
instance : Zero (JordanSolvable3Ext R) := ⟨⟨0, 0, 0, 0⟩⟩

/-- Componentwise addition on `JordanSolvable3Ext R`. -/
instance : Add (JordanSolvable3Ext R) :=
  ⟨fun x y ↦ ⟨x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4⟩⟩

/-- Componentwise negation on `JordanSolvable3Ext R`. -/
instance : Neg (JordanSolvable3Ext R) := ⟨fun x ↦ ⟨-x.c1, -x.c2, -x.c3, -x.c4⟩⟩

/-- Componentwise subtraction on `JordanSolvable3Ext R`. -/
instance : Sub (JordanSolvable3Ext R) :=
  ⟨fun x y ↦ ⟨x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3, x.c4 - y.c4⟩⟩

@[simp, grind =] theorem zero_c1 : (0 : JordanSolvable3Ext R).c1 = 0 := rfl

@[simp, grind =] theorem zero_c2 : (0 : JordanSolvable3Ext R).c2 = 0 := rfl

@[simp, grind =] theorem zero_c3 : (0 : JordanSolvable3Ext R).c3 = 0 := rfl

@[simp, grind =] theorem zero_c4 : (0 : JordanSolvable3Ext R).c4 = 0 := rfl

@[simp, grind =] theorem add_c1 (x y : JordanSolvable3Ext R) : (x + y).c1 = x.c1 + y.c1 := rfl

@[simp, grind =] theorem add_c2 (x y : JordanSolvable3Ext R) : (x + y).c2 = x.c2 + y.c2 := rfl

@[simp, grind =] theorem add_c3 (x y : JordanSolvable3Ext R) : (x + y).c3 = x.c3 + y.c3 := rfl

@[simp, grind =] theorem add_c4 (x y : JordanSolvable3Ext R) : (x + y).c4 = x.c4 + y.c4 := rfl

@[simp, grind =] theorem neg_c1 (x : JordanSolvable3Ext R) : (-x).c1 = -x.c1 := rfl

@[simp, grind =] theorem neg_c2 (x : JordanSolvable3Ext R) : (-x).c2 = -x.c2 := rfl

@[simp, grind =] theorem neg_c3 (x : JordanSolvable3Ext R) : (-x).c3 = -x.c3 := rfl

@[simp, grind =] theorem neg_c4 (x : JordanSolvable3Ext R) : (-x).c4 = -x.c4 := rfl

@[simp, grind =] theorem sub_c1 (x y : JordanSolvable3Ext R) : (x - y).c1 = x.c1 - y.c1 := rfl

@[simp, grind =] theorem sub_c2 (x y : JordanSolvable3Ext R) : (x - y).c2 = x.c2 - y.c2 := rfl

@[simp, grind =] theorem sub_c3 (x y : JordanSolvable3Ext R) : (x - y).c3 = x.c3 - y.c3 := rfl

@[simp, grind =] theorem sub_c4 (x y : JordanSolvable3Ext R) : (x - y).c4 = x.c4 - y.c4 := rfl

/-- Componentwise additive commutative group structure on `JordanSolvable3Ext R`. -/
instance : AddCommGroup (JordanSolvable3Ext R) :=
  Function.Injective.addCommGroup
    (fun x : JordanSolvable3Ext R ↦ ((x.c1, x.c2), (x.c3, x.c4)))
    (fun x y h ↦ by
      cases x; cases y; simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise `S`-module structure on `JordanSolvable3Ext R`. -/
instance {S : Type*} [Semiring S] [Module S R] : Module S (JordanSolvable3Ext R) where
  one_smul x := by ext <;> simp
  mul_smul r s x := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r x y := by ext <;> simp [smul_add]
  add_smul r s x := by ext <;> simp [add_smul]
  zero_smul x := by ext <;> simp

end ModuleStructure

section LieStructure

variable {R : Type*} [CommRing R]

/-- The Lie bracket on `JordanSolvable3Ext R` (`A₃.₂ ⊕ A₁`). -/
instance : Bracket (JordanSolvable3Ext R) (JordanSolvable3Ext R) where
  bracket x y :=
    ⟨(x.c1 + x.c2) * y.c3 - x.c3 * (y.c1 + y.c2), x.c2 * y.c3 - x.c3 * y.c2, 0, 0⟩

@[simp, grind =] theorem lie_c1 (x y : JordanSolvable3Ext R) :
    ⁅x, y⁆.c1 = (x.c1 + x.c2) * y.c3 - x.c3 * (y.c1 + y.c2) := rfl

@[simp, grind =] theorem lie_c2 (x y : JordanSolvable3Ext R) :
    ⁅x, y⁆.c2 = x.c2 * y.c3 - x.c3 * y.c2 := rfl

@[simp, grind =] theorem lie_c3 (x y : JordanSolvable3Ext R) : ⁅x, y⁆.c3 = 0 := rfl

@[simp, grind =] theorem lie_c4 (x y : JordanSolvable3Ext R) : ⁅x, y⁆.c4 = 0 := rfl

/-- Lie ring structure on `JordanSolvable3Ext R`. -/
instance : LieRing (JordanSolvable3Ext R) where
  add_lie x y z := by ext <;> simp <;> ring
  lie_add x y z := by ext <;> simp <;> ring
  lie_self x := by ext <;> simp [mul_comm]
  leibniz_lie x y z := by ext <;> simp <;> ring

/-- `R`-Lie algebra structure on `JordanSolvable3Ext R`. -/
instance : LieAlgebra R (JordanSolvable3Ext R) where
  lie_smul r x y := by ext <;> simp <;> ring

variable (R)

/-- Canonical first basis vector `e1 = ⟨1, 0, 0, 0⟩` of `JordanSolvable3Ext R`. -/
def e1 : JordanSolvable3Ext R := ⟨1, 0, 0, 0⟩

/-- Canonical second basis vector `e2 = ⟨0, 1, 0, 0⟩` of `JordanSolvable3Ext R`. -/
def e2 : JordanSolvable3Ext R := ⟨0, 1, 0, 0⟩

/-- Canonical third basis vector `e3 = ⟨0, 0, 1, 0⟩` of `JordanSolvable3Ext R`. -/
def e3 : JordanSolvable3Ext R := ⟨0, 0, 1, 0⟩

/-- Canonical fourth basis vector `e4 = ⟨0, 0, 0, 1⟩` of `JordanSolvable3Ext R` (central). -/
def e4 : JordanSolvable3Ext R := ⟨0, 0, 0, 1⟩

theorem e1_def : e1 R = ⟨1, 0, 0, 0⟩ := rfl

theorem e2_def : e2 R = ⟨0, 1, 0, 0⟩ := rfl

theorem e3_def : e3 R = ⟨0, 0, 1, 0⟩ := rfl

theorem e4_def : e4 R = ⟨0, 0, 0, 1⟩ := rfl

@[simp] theorem e4_lie (x : JordanSolvable3Ext R) : ⁅e4 R, x⁆ = 0 := by ext <;> simp [e4_def]

@[simp] theorem lie_e4 (x : JordanSolvable3Ext R) : ⁅x, e4 R⁆ = 0 := by ext <;> simp [e4_def]

@[simp] theorem lie_e1_e2 : ⁅e1 R, e2 R⁆ = 0 := by ext <;> simp [e1_def, e2_def]

@[simp] theorem lie_e2_e1 : ⁅e2 R, e1 R⁆ = 0 := by ext <;> simp [e1_def, e2_def]

@[simp] theorem lie_e1_e3 : ⁅e1 R, e3 R⁆ = e1 R := by ext <;> simp [e1_def, e3_def]

@[simp] theorem lie_e3_e1 : ⁅e3 R, e1 R⁆ = -e1 R := by ext <;> simp [e1_def, e3_def]

@[simp] theorem lie_e2_e3 : ⁅e2 R, e3 R⁆ = e1 R + e2 R := by
  ext <;> simp [e1_def, e2_def, e3_def]

@[simp] theorem lie_e3_e2 : ⁅e3 R, e2 R⁆ = -(e1 R + e2 R) := by
  ext <;> simp [e1_def, e2_def, e3_def]

/-- Coordinate `R`-linear equivalence `JordanSolvable3Ext R ≃ₗ[R] (Fin 4 → R)`. -/
def toFunLinearEquiv : JordanSolvable3Ext R ≃ₗ[R] (Fin 4 → R) where
  toFun x := ![x.c1, x.c2, x.c3, x.c4]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

theorem toFunLinearEquiv_def (x : JordanSolvable3Ext R) :
    toFunLinearEquiv R x = ![x.c1, x.c2, x.c3, x.c4] := rfl

@[simp, grind =] theorem toFunLinearEquiv_apply (x : JordanSolvable3Ext R) :
    toFunLinearEquiv R x = ![x.c1, x.c2, x.c3, x.c4] := rfl

@[simp, grind =] theorem toFunLinearEquiv_symm_apply (v : Fin 4 → R) :
    (toFunLinearEquiv R).symm v = ⟨v 0, v 1, v 2, v 3⟩ := rfl

/-- Canonical `R`-basis `(e1, e2, e3, e4)` of `JordanSolvable3Ext R`. -/
noncomputable def basis : Module.Basis (Fin 4) R (JordanSolvable3Ext R) :=
  Module.Basis.ofEquivFun (toFunLinearEquiv R)

theorem basis_def : basis R = Module.Basis.ofEquivFun (toFunLinearEquiv R) := rfl

@[simp] theorem basis_equivFun : (basis R).equivFun = toFunLinearEquiv R :=
  Module.Basis.equivFun_ofEquivFun _

@[simp] theorem basis_zero : basis R 0 = e1 R := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [e1_def]

@[simp] theorem basis_one : basis R 1 = e2 R := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [e2_def]

@[simp] theorem basis_two : basis R 2 = e3 R := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [e3_def]

@[simp] theorem basis_three : basis R 3 = e4 R := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [e4_def]

/-- `JordanSolvable3Ext R` is a free `R`-module of rank `4`. -/
instance : Module.Free R (JordanSolvable3Ext R) := Module.Free.of_equiv (toFunLinearEquiv R).symm

/-- `JordanSolvable3Ext R` is a finite `R`-module. -/
instance : Module.Finite R (JordanSolvable3Ext R) := Module.Finite.equiv (toFunLinearEquiv R).symm

/-- `JordanSolvable3Ext R` is nontrivial whenever `R` is nontrivial. -/
instance [Nontrivial R] : Nontrivial (JordanSolvable3Ext R) :=
  (toFunLinearEquiv R).symm.injective.nontrivial

/-- `JordanSolvable3Ext R` has rank `4` over any commutative ring with the strong rank
condition. -/
@[simp] theorem finrank_eq_four [StrongRankCondition R] :
    Module.finrank R (JordanSolvable3Ext R) = 4 := by
  rw [(toFunLinearEquiv R).finrank_eq, Module.finrank_fin_fun]

/-- Over a field `K`, `JordanSolvable3Ext K` has dimension `4`. -/
theorem finrank_jordanSolvable3Ext (K : Type*) [Field K] :
    Module.finrank K (JordanSolvable3Ext K) = 4 := finrank_eq_four K

variable {R}

/-- Exact coordinate characterization of the first derived ideal of `JordanSolvable3Ext R`:
`x ∈ [JordanSolvable3Ext R, JordanSolvable3Ext R]` if and only if `x.c3 = 0 ∧ x.c4 = 0`. -/
theorem mem_derivedSeries_one_iff (x : JordanSolvable3Ext R) :
    x ∈ derivedSeries R (JordanSolvable3Ext R) 1 ↔ x.c3 = 0 ∧ x.c4 = 0 := by
  constructor
  · intro hx
    rw [← LieSubmodule.mem_toSubmodule, derivedSeries_def, derivedSeriesOfIdeal_succ,
      derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    refine Submodule.span_induction (p := fun y _ ↦ y.c3 = 0 ∧ y.c4 = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, -, b, -, rfl⟩; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · rintro y z _ _ ⟨hy3, hy4⟩ ⟨hz3, hz4⟩; simp [hy3, hy4, hz3, hz4]
    · rintro r y _ ⟨hy3, hy4⟩; simp [hy3, hy4]
  · rintro ⟨hc3, hc4⟩
    have hx : x = (x.c1 - x.c2) • ⁅e1 R, e3 R⁆ + x.c2 • ⁅e2 R, e3 R⁆ := by
      rw [lie_e1_e3, lie_e2_e3]; ext <;> simp [e1_def, e2_def, hc3, hc4]
    rw [hx, derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    exact add_mem (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial))
      (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial))

/-- Exact coordinate characterization of the center of `JordanSolvable3Ext R`:
`x ∈ center R (JordanSolvable3Ext R)` if and only if `x.c1 = 0 ∧ x.c2 = 0 ∧ x.c3 = 0`. -/
theorem mem_center_iff (x : JordanSolvable3Ext R) :
    x ∈ center R (JordanSolvable3Ext R) ↔ x.c1 = 0 ∧ x.c2 = 0 ∧ x.c3 = 0 := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hx
    have hc3 : x.c3 = 0 := by simpa [e1_def] using congrArg c1 (hx (e1 R))
    have hc2 : x.c2 = 0 := by simpa [e3_def] using congrArg c2 (hx (e3 R))
    have hc1 : x.c1 = 0 := by simpa [e3_def, hc2] using congrArg c1 (hx (e3 R))
    exact ⟨hc1, hc2, hc3⟩
  · rintro ⟨hc1, hc2, hc3⟩ y; ext <;> simp [hc1, hc2, hc3]

variable (R)

/-- The second derived ideal of `JordanSolvable3Ext R` vanishes. -/
theorem derivedSeries_two_eq_bot : derivedSeries R (JordanSolvable3Ext R) 2 = ⊥ := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, LieSubmodule.lie_eq_bot_iff]
  intro x hx y hy
  obtain ⟨hx3, _⟩ := (mem_derivedSeries_one_iff x).mp hx
  obtain ⟨hy3, _⟩ := (mem_derivedSeries_one_iff y).mp hy
  ext <;> simp [hx3, hy3]

/-- `JordanSolvable3Ext R` is solvable (of derived length at most `2`). -/
instance instIsSolvable : LieAlgebra.IsSolvable (JordanSolvable3Ext R) :=
  LieAlgebra.IsSolvable.mk (R := R) (derivedSeries_two_eq_bot R)

/-- Every positive term of the lower central series of `JordanSolvable3Ext R` equals its first
derived ideal. -/
theorem lowerCentralSeries_succ_eq_derivedSeries_one (n : ℕ) :
    LieModule.lowerCentralSeries R (JordanSolvable3Ext R) (JordanSolvable3Ext R) (n + 1) =
      derivedSeries R (JordanSolvable3Ext R) 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply le_antisymm
    · rw [LieModule.lowerCentralSeries_succ, ih]
      exact LieSubmodule.mono_lie_right ⊤
        (le_top : derivedSeries R (JordanSolvable3Ext R) 1 ≤ ⊤)
    · intro x hx
      obtain ⟨hc3, hc4⟩ := (mem_derivedSeries_one_iff x).mp hx
      have he1 : e1 R ∈ derivedSeries R (JordanSolvable3Ext R) 1 :=
        (mem_derivedSeries_one_iff (e1 R)).mpr ⟨rfl, rfl⟩
      have he2 : e2 R ∈ derivedSeries R (JordanSolvable3Ext R) 1 :=
        (mem_derivedSeries_one_iff (e2 R)).mpr ⟨rfl, rfl⟩
      have hdecomp : x = (x.c1 - x.c2) • ⁅-(e3 R), e1 R⁆ + x.c2 • ⁅-(e3 R), e2 R⁆ := by
        rw [neg_lie, lie_e3_e1, neg_neg, neg_lie, lie_e3_e2, neg_neg]
        ext <;> simp [e1_def, e2_def, hc3, hc4]
      rw [hdecomp, LieModule.lowerCentralSeries_succ, ih]
      exact add_mem (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial he1))
        (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial he2))

/-- Over any nontrivial commutative ring, `JordanSolvable3Ext R` is not nilpotent. -/
theorem not_isNilpotent [Nontrivial R] : ¬ LieRing.IsNilpotent (JordanSolvable3Ext R) := by
  intro h
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff R _ _).mp h
  have h1 :
      LieModule.lowerCentralSeries R (JordanSolvable3Ext R) (JordanSolvable3Ext R) (k + 1) = ⊥ :=
    eq_bot_iff.mpr (hk ▸ LieModule.antitone_lowerCentralSeries R _ _ (Nat.le_succ k))
  rw [lowerCentralSeries_succ_eq_derivedSeries_one] at h1
  have hmem : e1 R ∈ derivedSeries R (JordanSolvable3Ext R) 1 :=
    (mem_derivedSeries_one_iff (e1 R)).mpr ⟨rfl, rfl⟩
  rw [h1, LieSubmodule.mem_bot] at hmem
  exact one_ne_zero (congrArg c1 hmem)

/-- The first derived ideal of `JordanSolvable3Ext R` is linearly isomorphic to `Fin 2 → R`. -/
def derivedSeriesOneEquivFun :
    (derivedSeries R (JordanSolvable3Ext R) 1) ≃ₗ[R] (Fin 2 → R) where
  toFun x := ![x.val.c1, x.val.c2]
  invFun v := ⟨⟨v 0, v 1, 0, 0⟩, (mem_derivedSeries_one_iff _).mpr ⟨rfl, rfl⟩⟩
  left_inv x := Subtype.ext (by
    obtain ⟨hc3, hc4⟩ := (mem_derivedSeries_one_iff x.val).mp x.property; ext <;> simp [hc3, hc4])
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

/-- The center of `JordanSolvable3Ext R` is linearly isomorphic to `R`. -/
def centerEquiv : (center R (JordanSolvable3Ext R)) ≃ₗ[R] R where
  toFun x := x.val.c4
  invFun r := ⟨⟨0, 0, 0, r⟩, (mem_center_iff _).mpr ⟨rfl, rfl, rfl⟩⟩
  left_inv x := Subtype.ext (by
    obtain ⟨hc1, hc2, hc3⟩ := (mem_center_iff x.val).mp x.property; ext <;> simp [hc1, hc2, hc3])
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The derived ideal of `JordanSolvable3Ext K` has dimension `2` over any field `K`. -/
theorem finrank_derivedSeries_one (K : Type*) [Field K] :
    Module.finrank K (derivedSeries K (JordanSolvable3Ext K) 1) = 2 := by
  rw [(derivedSeriesOneEquivFun K).finrank_eq, Module.finrank_fin_fun]

/-- The center of `JordanSolvable3Ext K` has dimension `1` over any field `K`. -/
theorem finrank_center (K : Type*) [Field K] :
    Module.finrank K (center K (JordanSolvable3Ext K)) = 1 := by
  rw [(centerEquiv K).finrank_eq, Module.finrank_self]

/-- Over a nontrivial commutative ring, `JordanSolvable3Ext R` is non-abelian. -/
theorem not_isLieAbelian [Nontrivial R] : ¬ IsLieAbelian (JordanSolvable3Ext R) := fun h ↦
  one_ne_zero (congrArg c1 ((lie_e1_e3 R).symm.trans (h.trivial (e1 R) (e3 R))))

/-- Over any nontrivial commutative ring, `Engel R` is not isomorphic to `JordanSolvable3Ext R`
(the former is nilpotent whereas the latter is not nilpotent). -/
theorem isEmpty_engel_lieEquiv [Nontrivial R] :
    IsEmpty (Engel R ≃ₗ⁅R⁆ JordanSolvable3Ext R) :=
  ⟨fun e ↦ not_isNilpotent R ((LieEquiv.nilpotent_iff_equiv_nilpotent e).mp inferInstance)⟩

end LieStructure

end JordanSolvable3Ext

end LieAlgebra
