module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bianchi--Behr Classification of 3-Dimensional Real Lie Algebras

This module formalizes the Bianchi--Behr classification of 3-dimensional real Lie algebras into
unimodular Class A (`I`, `II`, `VI₀`, `VII₀`, `VIII`, `IX`) and non-unimodular Class B (`III`,
`IV`, `V`, `VIh`, `VIIh`), together with Bianchi's canonical Table 2 Jordan-normal-form family and
exact structural invariants.

## Main declarations

* `LieAlgebra.BianchiType`, `LieAlgebra.BianchiType.isClassA`, `LieAlgebra.BianchiType.isClassB`:
  the eleven Bianchi--Behr types and their Class A / Class B parity.
* `LieAlgebra.BianchiParams`, `LieAlgebra.BianchiParams.structConst`,
  `LieAlgebra.BianchiType.params`, `LieAlgebra.BianchiType.jacobi`: Behr's structure parameters
  `(a, n₁, n₂, n₃)`, the induced structure constants on `Fin 3`, and the Jacobi identity
  `a * n₁ = 0`.
* `LieAlgebra.BianchiLie`, `LieAlgebra.BianchiAlgebra`: the 3-dimensional real Lie algebra
  associated to any `p : BianchiParams` satisfying `p.a * p.n₁ = 0`, equipped with `LieRing`,
  `LieAlgebra ℝ`, canonical basis `e₁, e₂, e₃` (`BianchiLie.basis`), and `finrank = 3`.
* `LieAlgebra.BianchiAlgebra.derivedDim`, `LieAlgebra.BianchiAlgebra.finrank_derivedSeries_one`,
  `LieAlgebra.BianchiAlgebra.isLieAbelian_iff`, `LieAlgebra.BianchiAlgebra.isNilpotent_iff`,
  `LieAlgebra.BianchiAlgebra.isSolvable_iff`: exact dimension of the derived ideal `[L, L]` and
  iff characterizations of abelian, nilpotent, and solvable Bianchi algebras.
* `LieAlgebra.BianchiTable2Type`, `LieAlgebra.BianchiTable2Algebra`: Bianchi's canonical Table 2
  structure constants (`I` through `IX`, including `VI_λ` for `λ ≠ 0, 1` and `VII_λ` for
  `λ^2 < 4`) with `LieRing`, `LieAlgebra ℝ`, canonical `basis`, and `finrank = 3`.

## References

* Robbert W. Scholtens, Marcello Seri, Holger Waalkens, Rien van de Weygaert, *Fundamental
  Cosmic Anisotropy and its Ramifications I: Killing vector fields and constructing their
  metric*, arXiv:2408.04938 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LieAlgebra

/-! ### Bianchi--Behr types and Class A / Class B partition -/

/-- The eleven Bianchi--Behr types of 3-dimensional real Lie algebras, partitioned into
unimodular Class A (`I`, `II`, `VI₀`, `VII₀`, `VIII`, `IX`) and non-unimodular Class B
(`III`, `IV`, `V`, `VIh`, `VIIh`). -/
inductive BianchiType : Type
  /-- Bianchi type I (abelian, Class A). -/
  | I
  /-- Bianchi type II (Heisenberg, Class A). -/
  | II
  /-- Bianchi type VI₀ (solvable, Class A). -/
  | VI₀
  /-- Bianchi type VII₀ (Euclidean `e(2)`, Class A). -/
  | VII₀
  /-- Bianchi type VIII (`sl(2, ℝ)`, Class A). -/
  | VIII
  /-- Bianchi type IX (`so(3) ≅ su(2)`, Class A). -/
  | IX
  /-- Bianchi type III (Class B, `a = 1, n = (0, 1, -1)`). -/
  | III
  /-- Bianchi type IV (Class B, `a = 1, n = (0, 0, 1)`). -/
  | IV
  /-- Bianchi type V (Class B, `a = 1, n = (0, 0, 0)`). -/
  | V
  /-- Bianchi type VI_h (`h < 0`, `h ≠ -1`, Class B). -/
  | VIh (h : ℝ) (hh0 : h < 0) (hh1 : h ≠ -1)
  /-- Bianchi type VII_h (`h > 0`, Class B). -/
  | VIIh (h : ℝ) (hh : 0 < h)

namespace BianchiType

/-- Predicate testing whether a Bianchi--Behr type belongs to unimodular Class A (`a = 0`). -/
def isClassA : BianchiType → Bool
  | .I | .II | .VI₀ | .VII₀ | .VIII | .IX => true
  | .III | .IV | .V | .VIh _ _ _ | .VIIh _ _ => false

/-- Predicate testing whether a Bianchi--Behr type belongs to non-unimodular Class B (`a ≠ 0`). -/
def isClassB : BianchiType → Bool
  | .I | .II | .VI₀ | .VII₀ | .VIII | .IX => false
  | .III | .IV | .V | .VIh _ _ _ | .VIIh _ _ => true

@[simp] theorem isClassA_I : BianchiType.I.isClassA = true := rfl

@[simp] theorem isClassA_II : BianchiType.II.isClassA = true := rfl

@[simp] theorem isClassA_VI₀ : BianchiType.VI₀.isClassA = true := rfl

@[simp] theorem isClassA_VII₀ : BianchiType.VII₀.isClassA = true := rfl

@[simp] theorem isClassA_VIII : BianchiType.VIII.isClassA = true := rfl

@[simp] theorem isClassA_IX : BianchiType.IX.isClassA = true := rfl

@[simp] theorem isClassA_III : BianchiType.III.isClassA = false := rfl

@[simp] theorem isClassA_IV : BianchiType.IV.isClassA = false := rfl

@[simp] theorem isClassA_V : BianchiType.V.isClassA = false := rfl

@[simp] theorem isClassA_VIh (h : ℝ) (hh0 : h < 0) (hh1 : h ≠ -1) :
    (BianchiType.VIh h hh0 hh1).isClassA = false := rfl

@[simp] theorem isClassA_VIIh (h : ℝ) (hh : 0 < h) : (BianchiType.VIIh h hh).isClassA = false := rfl

@[simp] theorem isClassB_eq_not_isClassA (T : BianchiType) :
    T.isClassB = !T.isClassA := by cases T <;> rfl

end BianchiType

/-! ### Behr structure parameters and structure constants -/

/-- Behr's four structure parameters `(a, n₁, n₂, n₃)` for a 3-dimensional real Lie algebra,
subject to the Jacobi identity `a * n₁ = 0`. -/
@[ext]
structure BianchiParams : Type where
  /-- Trace / Class B parameter `a`. -/
  a : ℝ
  /-- First diagonal structure parameter `n₁`. -/
  n₁ : ℝ
  /-- Second diagonal structure parameter `n₂`. -/
  n₂ : ℝ
  /-- Third diagonal structure parameter `n₃`. -/
  n₃ : ℝ

namespace BianchiParams

/-- Structure constants `C^k_{ij}` (0-indexed on `Fin 3`) encoding the Bianchi--Behr brackets
`[e₀, e₁] = n₃ e₂ - a e₁`, `[e₁, e₂] = n₁ e₀`, and `[e₂, e₀] = n₂ e₁ + a e₂`, skew-symmetric in
`i` and `j`. -/
def structConst (p : BianchiParams) (i j k : Fin 3) : ℝ :=
  match i, j with
  | 0, 1 => ![0, -p.a, p.n₃] k | 1, 0 => ![0, p.a, -p.n₃] k
  | 1, 2 => ![p.n₁, 0, 0] k | 2, 1 => ![-p.n₁, 0, 0] k
  | 2, 0 => ![0, p.n₂, p.a] k | 0, 2 => ![0, -p.n₂, -p.a] k
  | _, _ => 0

theorem structConst_def (p : BianchiParams) :
    p.structConst = fun i j k ↦ match i, j with
      | 0, 1 => ![0, -p.a, p.n₃] k | 1, 0 => ![0, p.a, -p.n₃] k
      | 1, 2 => ![p.n₁, 0, 0] k | 2, 1 => ![-p.n₁, 0, 0] k
      | 2, 0 => ![0, p.n₂, p.a] k | 0, 2 => ![0, -p.n₂, -p.a] k | _, _ => 0 := rfl

theorem structConst_antisymm (p : BianchiParams) (i j k : Fin 3) :
    p.structConst j i k = -p.structConst i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [structConst]

@[simp] theorem structConst_self (p : BianchiParams) (i k : Fin 3) :
    p.structConst i i k = 0 := by fin_cases i <;> simp [structConst]

@[simp] theorem structConst_zero_one (p : BianchiParams) (k : Fin 3) :
    p.structConst 0 1 k = ![0, -p.a, p.n₃] k := rfl

@[simp] theorem structConst_one_zero (p : BianchiParams) (k : Fin 3) :
    p.structConst 1 0 k = ![0, p.a, -p.n₃] k := rfl

@[simp] theorem structConst_one_two (p : BianchiParams) (k : Fin 3) :
    p.structConst 1 2 k = ![p.n₁, 0, 0] k := rfl

@[simp] theorem structConst_two_one (p : BianchiParams) (k : Fin 3) :
    p.structConst 2 1 k = ![-p.n₁, 0, 0] k := rfl

@[simp] theorem structConst_two_zero (p : BianchiParams) (k : Fin 3) :
    p.structConst 2 0 k = ![0, p.n₂, p.a] k := rfl

@[simp] theorem structConst_zero_two (p : BianchiParams) (k : Fin 3) :
    p.structConst 0 2 k = ![0, -p.n₂, -p.a] k := rfl

end BianchiParams

namespace BianchiType

/-- Canonical Behr parameters `(a, n₁, n₂, n₃)` assigned to each Bianchi--Behr type. -/
noncomputable def params : BianchiType → BianchiParams
  | .I => ⟨0, 0, 0, 0⟩ | .II => ⟨0, 1, 0, 0⟩ | .VI₀ => ⟨0, 0, 1, -1⟩
  | .VII₀ => ⟨0, 0, 1, 1⟩ | .VIII => ⟨0, -1, 1, 1⟩ | .IX => ⟨0, 1, 1, 1⟩
  | .III => ⟨1, 0, 1, -1⟩ | .IV => ⟨1, 0, 0, 1⟩ | .V => ⟨1, 0, 0, 0⟩
  | .VIh h _ _ => ⟨Real.sqrt (-h), 0, 1, -1⟩
  | .VIIh h _ => ⟨Real.sqrt h, 0, 1, 1⟩

@[simp] theorem params_I : BianchiType.I.params = ⟨0, 0, 0, 0⟩ := rfl

@[simp] theorem params_II : BianchiType.II.params = ⟨0, 1, 0, 0⟩ := rfl

@[simp] theorem params_VI₀ : BianchiType.VI₀.params = ⟨0, 0, 1, -1⟩ := rfl

@[simp] theorem params_VII₀ : BianchiType.VII₀.params = ⟨0, 0, 1, 1⟩ := rfl

@[simp] theorem params_VIII : BianchiType.VIII.params = ⟨0, -1, 1, 1⟩ := rfl

@[simp] theorem params_IX : BianchiType.IX.params = ⟨0, 1, 1, 1⟩ := rfl

@[simp] theorem params_III : BianchiType.III.params = ⟨1, 0, 1, -1⟩ := rfl

@[simp] theorem params_IV : BianchiType.IV.params = ⟨1, 0, 0, 1⟩ := rfl

@[simp] theorem params_V : BianchiType.V.params = ⟨1, 0, 0, 0⟩ := rfl

@[simp] theorem params_VIh (h : ℝ) (hh0 : h < 0) (hh1 : h ≠ -1) :
    (BianchiType.VIh h hh0 hh1).params = ⟨Real.sqrt (-h), 0, 1, -1⟩ := rfl

@[simp] theorem params_VIIh (h : ℝ) (hh : 0 < h) :
    (BianchiType.VIIh h hh).params = ⟨Real.sqrt h, 0, 1, 1⟩ := rfl

/-- Every Bianchi--Behr type satisfies the Jacobi identity constraint `a * n₁ = 0`. -/
theorem jacobi (T : BianchiType) : T.params.a * T.params.n₁ = 0 := by cases T <;> simp

/-- The Class B parameter `a` is nonnegative for every Bianchi--Behr type. -/
theorem params_a_nonneg (T : BianchiType) : 0 ≤ T.params.a := by
  cases T <;> simp [Real.sqrt_nonneg]

/-- A Bianchi--Behr type belongs to Class A if and only if `a = 0`. -/
theorem params_a_eq_zero_iff (T : BianchiType) : T.params.a = 0 ↔ T.isClassA = true := by
  cases T with
  | VIh h hh0 _ =>
    simp only [params_VIh, isClassA_VIh, Bool.false_eq_true, iff_false]
    exact ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hh0))
  | VIIh h hh =>
    simp only [params_VIIh, isClassA_VIIh, Bool.false_eq_true, iff_false]
    exact ne_of_gt (Real.sqrt_pos.mpr hh)
  | _ => simp

end BianchiType

/-! ### The 3-dimensional Lie algebra `BianchiLie` and `BianchiAlgebra` -/

/-- The 3-dimensional real Lie algebra determined by Behr parameters `p = (a, n₁, n₂, n₃)`
satisfying `p.a * p.n₁ = 0`. -/
@[ext]
structure BianchiLie (p : BianchiParams) (_hp : p.a * p.n₁ = 0) : Type where
  /-- Coordinate along the first basis vector `e₁`. -/
  x₁ : ℝ
  /-- Coordinate along the second basis vector `e₂`. -/
  x₂ : ℝ
  /-- Coordinate along the third basis vector `e₃`. -/
  x₃ : ℝ

namespace BianchiLie

section ModuleStructure

variable {p : BianchiParams} {hp : p.a * p.n₁ = 0}

/-- Componentwise scalar multiplication on `BianchiLie p hp`. -/
instance {S : Type*} [SMul S ℝ] : SMul S (BianchiLie p hp) :=
  ⟨fun s x ↦ ⟨s • x.x₁, s • x.x₂, s • x.x₃⟩⟩

@[simp, grind =] theorem smul_x₁ {S : Type*} [SMul S ℝ] (s : S) (x : BianchiLie p hp) :
    (s • x).x₁ = s • x.x₁ := rfl

@[simp, grind =] theorem smul_x₂ {S : Type*} [SMul S ℝ] (s : S) (x : BianchiLie p hp) :
    (s • x).x₂ = s • x.x₂ := rfl

@[simp, grind =] theorem smul_x₃ {S : Type*} [SMul S ℝ] (s : S) (x : BianchiLie p hp) :
    (s • x).x₃ = s • x.x₃ := rfl

/-- Zero element of `BianchiLie p hp`. -/
instance : Zero (BianchiLie p hp) := ⟨⟨0, 0, 0⟩⟩

/-- Componentwise addition on `BianchiLie p hp`. -/
instance : Add (BianchiLie p hp) := ⟨fun x y ↦ ⟨x.x₁ + y.x₁, x.x₂ + y.x₂, x.x₃ + y.x₃⟩⟩

/-- Componentwise negation on `BianchiLie p hp`. -/
instance : Neg (BianchiLie p hp) := ⟨fun x ↦ ⟨-x.x₁, -x.x₂, -x.x₃⟩⟩

/-- Componentwise subtraction on `BianchiLie p hp`. -/
instance : Sub (BianchiLie p hp) := ⟨fun x y ↦ ⟨x.x₁ - y.x₁, x.x₂ - y.x₂, x.x₃ - y.x₃⟩⟩

@[simp, grind =] theorem zero_x₁ : (0 : BianchiLie p hp).x₁ = 0 := rfl

@[simp, grind =] theorem zero_x₂ : (0 : BianchiLie p hp).x₂ = 0 := rfl

@[simp, grind =] theorem zero_x₃ : (0 : BianchiLie p hp).x₃ = 0 := rfl

@[simp, grind =] theorem add_x₁ (x y : BianchiLie p hp) : (x + y).x₁ = x.x₁ + y.x₁ := rfl

@[simp, grind =] theorem add_x₂ (x y : BianchiLie p hp) : (x + y).x₂ = x.x₂ + y.x₂ := rfl

@[simp, grind =] theorem add_x₃ (x y : BianchiLie p hp) : (x + y).x₃ = x.x₃ + y.x₃ := rfl

@[simp, grind =] theorem neg_x₁ (x : BianchiLie p hp) : (-x).x₁ = -x.x₁ := rfl

@[simp, grind =] theorem neg_x₂ (x : BianchiLie p hp) : (-x).x₂ = -x.x₂ := rfl

@[simp, grind =] theorem neg_x₃ (x : BianchiLie p hp) : (-x).x₃ = -x.x₃ := rfl

@[simp, grind =] theorem sub_x₁ (x y : BianchiLie p hp) : (x - y).x₁ = x.x₁ - y.x₁ := rfl

@[simp, grind =] theorem sub_x₂ (x y : BianchiLie p hp) : (x - y).x₂ = x.x₂ - y.x₂ := rfl

@[simp, grind =] theorem sub_x₃ (x y : BianchiLie p hp) : (x - y).x₃ = x.x₃ - y.x₃ := rfl

/-- Componentwise additive commutative group structure on `BianchiLie p hp`. -/
instance : AddCommGroup (BianchiLie p hp) :=
  Function.Injective.addCommGroup (fun x : BianchiLie p hp ↦ (x.x₁, x.x₂, x.x₃))
    (fun x y h ↦ by
      cases x; cases y; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise `S`-module structure on `BianchiLie p hp`. -/
instance {S : Type*} [Semiring S] [Module S ℝ] : Module S (BianchiLie p hp) where
  one_smul x := by ext <;> simp
  mul_smul r s x := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r x y := by ext <;> simp [smul_add]
  add_smul r s x := by ext <;> simp [add_smul]
  zero_smul x := by ext <;> simp

end ModuleStructure

section LieStructure

variable {p : BianchiParams} {hp : p.a * p.n₁ = 0}

/-- The Bianchi--Behr Lie bracket on `BianchiLie p hp`. -/
instance : Bracket (BianchiLie p hp) (BianchiLie p hp) where
  bracket x y :=
    ⟨p.n₁ * (x.x₂ * y.x₃ - x.x₃ * y.x₂),
     p.n₂ * (x.x₃ * y.x₁ - x.x₁ * y.x₃) - p.a * (x.x₁ * y.x₂ - x.x₂ * y.x₁),
     p.n₃ * (x.x₁ * y.x₂ - x.x₂ * y.x₁) + p.a * (x.x₃ * y.x₁ - x.x₁ * y.x₃)⟩

@[simp, grind =] theorem lie_x₁ (x y : BianchiLie p hp) :
    ⁅x, y⁆.x₁ = p.n₁ * (x.x₂ * y.x₃ - x.x₃ * y.x₂) := rfl

@[simp, grind =] theorem lie_x₂ (x y : BianchiLie p hp) :
    ⁅x, y⁆.x₂ = p.n₂ * (x.x₃ * y.x₁ - x.x₁ * y.x₃) - p.a * (x.x₁ * y.x₂ - x.x₂ * y.x₁) := rfl

@[simp, grind =] theorem lie_x₃ (x y : BianchiLie p hp) :
    ⁅x, y⁆.x₃ = p.n₃ * (x.x₁ * y.x₂ - x.x₂ * y.x₁) + p.a * (x.x₃ * y.x₁ - x.x₁ * y.x₃) := rfl

/-- Lie ring structure on `BianchiLie p hp`. -/
instance : LieRing (BianchiLie p hp) where
  add_lie x y z := by ext <;> simp only [lie_x₁, lie_x₂, lie_x₃, add_x₁, add_x₂, add_x₃] <;> ring
  lie_add x y z := by ext <;> simp only [lie_x₁, lie_x₂, lie_x₃, add_x₁, add_x₂, add_x₃] <;> ring
  lie_self x := by ext <;> simp only [lie_x₁, lie_x₂, lie_x₃, zero_x₁, zero_x₂, zero_x₃] <;> ring
  leibniz_lie x y z := by
    ext
    · refine sub_eq_zero.mp ?_
      calc
        ⁅x, ⁅y, z⁆⁆.x₁ - (⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆).x₁
          = 2 * (x.x₁ * y.x₂ * z.x₃ - x.x₁ * y.x₃ * z.x₂ - x.x₂ * y.x₁ * z.x₃ +
              x.x₂ * y.x₃ * z.x₁ + x.x₃ * y.x₁ * z.x₂ - x.x₃ * y.x₂ * z.x₁) * (p.a * p.n₁) := by
            simp only [lie_x₁, lie_x₂, lie_x₃, add_x₁]; ring
        _ = 0 := by rw [hp, mul_zero]
    · simp only [lie_x₁, lie_x₂, lie_x₃, add_x₂]; ring
    · simp only [lie_x₁, lie_x₂, lie_x₃, add_x₃]; ring

/-- Real Lie algebra structure on `BianchiLie p hp`. -/
instance : LieAlgebra ℝ (BianchiLie p hp) where
  lie_smul r x y := by
    ext <;> simp only [lie_x₁, lie_x₂, lie_x₃, smul_x₁, smul_x₂, smul_x₃, smul_eq_mul] <;> ring

variable (p hp)

/-- Canonical first basis vector `e₁ = ⟨1, 0, 0⟩` of `BianchiLie p hp`. -/
def e₁ : BianchiLie p hp := ⟨1, 0, 0⟩

/-- Canonical second basis vector `e₂ = ⟨0, 1, 0⟩` of `BianchiLie p hp`. -/
def e₂ : BianchiLie p hp := ⟨0, 1, 0⟩

/-- Canonical third basis vector `e₃ = ⟨0, 0, 1⟩` of `BianchiLie p hp`. -/
def e₃ : BianchiLie p hp := ⟨0, 0, 1⟩

theorem e₁_def : e₁ p hp = ⟨1, 0, 0⟩ := rfl

theorem e₂_def : e₂ p hp = ⟨0, 1, 0⟩ := rfl

theorem e₃_def : e₃ p hp = ⟨0, 0, 1⟩ := rfl

@[simp] theorem e₁_x₁ : (e₁ p hp).x₁ = 1 := rfl

@[simp] theorem e₁_x₂ : (e₁ p hp).x₂ = 0 := rfl

@[simp] theorem e₁_x₃ : (e₁ p hp).x₃ = 0 := rfl

@[simp] theorem e₂_x₁ : (e₂ p hp).x₁ = 0 := rfl

@[simp] theorem e₂_x₂ : (e₂ p hp).x₂ = 1 := rfl

@[simp] theorem e₂_x₃ : (e₂ p hp).x₃ = 0 := rfl

@[simp] theorem e₃_x₁ : (e₃ p hp).x₁ = 0 := rfl

@[simp] theorem e₃_x₂ : (e₃ p hp).x₂ = 0 := rfl

@[simp] theorem e₃_x₃ : (e₃ p hp).x₃ = 1 := rfl

@[simp] theorem lie_e₁_e₂ : ⁅e₁ p hp, e₂ p hp⁆ = p.n₃ • e₃ p hp - p.a • e₂ p hp := by ext <;> simp

@[simp] theorem lie_e₂_e₁ : ⁅e₂ p hp, e₁ p hp⁆ = p.a • e₂ p hp - p.n₃ • e₃ p hp := by ext <;> simp

@[simp] theorem lie_e₂_e₃ : ⁅e₂ p hp, e₃ p hp⁆ = p.n₁ • e₁ p hp := by ext <;> simp

@[simp] theorem lie_e₃_e₂ : ⁅e₃ p hp, e₂ p hp⁆ = -(p.n₁ • e₁ p hp) := by ext <;> simp

@[simp] theorem lie_e₃_e₁ : ⁅e₃ p hp, e₁ p hp⁆ = p.n₂ • e₂ p hp + p.a • e₃ p hp := by ext <;> simp

@[simp] theorem lie_e₁_e₃ :
    ⁅e₁ p hp, e₃ p hp⁆ = -(p.n₂ • e₂ p hp + p.a • e₃ p hp) := by ext <;> simp

/-- Coordinate `ℝ`-linear equivalence `BianchiLie p hp ≃ₗ[ℝ] (Fin 3 → ℝ)`. -/
def toFunLinearEquiv : BianchiLie p hp ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![x.x₁, x.x₂, x.x₃]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

theorem toFunLinearEquiv_def (x : BianchiLie p hp) :
    toFunLinearEquiv p hp x = ![x.x₁, x.x₂, x.x₃] := rfl

@[simp, grind =] theorem toFunLinearEquiv_apply (x : BianchiLie p hp) :
    toFunLinearEquiv p hp x = ![x.x₁, x.x₂, x.x₃] := rfl

@[simp, grind =] theorem toFunLinearEquiv_symm_apply (v : Fin 3 → ℝ) :
    (toFunLinearEquiv p hp).symm v = ⟨v 0, v 1, v 2⟩ := rfl

/-- Canonical `ℝ`-basis `(e₁, e₂, e₃)` of `BianchiLie p hp`. -/
noncomputable def basis : Module.Basis (Fin 3) ℝ (BianchiLie p hp) :=
  Module.Basis.ofEquivFun (toFunLinearEquiv p hp)

theorem basis_def : basis p hp = Module.Basis.ofEquivFun (toFunLinearEquiv p hp) := rfl

@[simp] theorem basis_equivFun : (basis p hp).equivFun = toFunLinearEquiv p hp :=
  Module.Basis.equivFun_ofEquivFun _

@[simp] theorem basis_zero : basis p hp 0 = e₁ p hp := by ext <;> simp [basis]

@[simp] theorem basis_one : basis p hp 1 = e₂ p hp := by ext <;> simp [basis]

@[simp] theorem basis_two : basis p hp 2 = e₃ p hp := by ext <;> simp [basis]

/-- `BianchiLie p hp` is a free `ℝ`-module of rank `3`. -/
instance : Module.Free ℝ (BianchiLie p hp) := Module.Free.of_equiv (toFunLinearEquiv p hp).symm

/-- `BianchiLie p hp` is a finite-dimensional `ℝ`-vector space. -/
instance : Module.Finite ℝ (BianchiLie p hp) := Module.Finite.equiv (toFunLinearEquiv p hp).symm

/-- `BianchiLie p hp` is nontrivial. -/
instance : Nontrivial (BianchiLie p hp) := (toFunLinearEquiv p hp).symm.injective.nontrivial

/-- `BianchiLie p hp` has real dimension `3`. -/
@[simp] theorem finrank_bianchiLie : Module.finrank ℝ (BianchiLie p hp) = 3 := by
  rw [(toFunLinearEquiv p hp).finrank_eq, Module.finrank_fin_fun]

/-- The Lie bracket of canonical basis vectors in `BianchiLie p hp` is given by
`p.structConst i j k`. -/
theorem lie_basis_eq_sum (i j : Fin 3) :
    ⁅basis p hp i, basis p hp j⁆ = ∑ k, p.structConst i j k • basis p hp k := by
  fin_cases i <;> fin_cases j <;> ext <;> simp [Fin.sum_univ_three]

end LieStructure

end BianchiLie

/-- The canonical 3-dimensional real Lie algebra of Bianchi--Behr type `T`. -/
abbrev BianchiAlgebra (T : BianchiType) : Type := BianchiLie T.params T.jacobi

/-! ### Structural invariants of `BianchiAlgebra T` -/

namespace BianchiAlgebra

/-- Dimension of the first derived ideal `[L, L]` of `BianchiAlgebra T`. -/
def derivedDim : BianchiType → ℕ
  | .I => 0
  | .II | .III => 1
  | .VI₀ | .VII₀ | .IV | .V | .VIh _ _ _ | .VIIh _ _ => 2
  | .VIII | .IX => 3

@[simp] theorem derivedDim_I : derivedDim .I = 0 := rfl

@[simp] theorem derivedDim_II : derivedDim .II = 1 := rfl

@[simp] theorem derivedDim_III : derivedDim .III = 1 := rfl

@[simp] theorem derivedDim_VI₀ : derivedDim .VI₀ = 2 := rfl

@[simp] theorem derivedDim_VII₀ : derivedDim .VII₀ = 2 := rfl

@[simp] theorem derivedDim_IV : derivedDim .IV = 2 := rfl

@[simp] theorem derivedDim_V : derivedDim .V = 2 := rfl

@[simp] theorem derivedDim_VIh (h : ℝ) (hh0 : h < 0) (hh1 : h ≠ -1) :
    derivedDim (.VIh h hh0 hh1) = 2 := rfl

@[simp] theorem derivedDim_VIIh (h : ℝ) (hh : 0 < h) : derivedDim (.VIIh h hh) = 2 := rfl

@[simp] theorem derivedDim_VIII : derivedDim .VIII = 3 := rfl

@[simp] theorem derivedDim_IX : derivedDim .IX = 3 := rfl

private lemma mem_derivedSeries_one_of_n₁_eq_zero (p : BianchiParams) (hp : p.a * p.n₁ = 0)
    (hn₁ : p.n₁ = 0) {x : BianchiLie p hp}
    (hx : x ∈ LieAlgebra.derivedSeries ℝ (BianchiLie p hp) 1) : x.x₁ = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, derivedSeries_def, derivedSeriesOfIdeal_succ,
    derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
  refine Submodule.span_induction (p := fun y _ ↦ y.x₁ = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, -, b, -, rfl⟩; simp [hn₁]
  · rfl
  · rintro y z _ _ hy hz; simp [hy, hz]
  · rintro r y _ hy; simp [hy]

private lemma span_lie_mem_derivedSeries_one (p : BianchiParams) (hp : p.a * p.n₁ = 0)
    (c₁ c₂ : ℝ) :
    c₁ • ⁅BianchiLie.e₃ p hp, BianchiLie.e₁ p hp⁆ +
      c₂ • ⁅BianchiLie.e₁ p hp, BianchiLie.e₂ p hp⁆ ∈
      LieAlgebra.derivedSeries ℝ (BianchiLie p hp) 1 := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  exact add_mem (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial))
    (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial))

private lemma mem_derivedSeries_one_of_det_ne_zero (p : BianchiParams) (hp : p.a * p.n₁ = 0)
    (hn₁ : p.n₁ = 0) (hdet : p.n₂ * p.n₃ + p.a ^ 2 ≠ 0) (x : BianchiLie p hp) :
    x ∈ LieAlgebra.derivedSeries ℝ (BianchiLie p hp) 1 ↔ x.x₁ = 0 := by
  refine ⟨mem_derivedSeries_one_of_n₁_eq_zero p hp hn₁, fun hx₁ ↦ ?_⟩
  set D := p.n₂ * p.n₃ + p.a ^ 2
  have he₂ : BianchiLie.e₂ p hp = (p.n₃ / D) • ⁅BianchiLie.e₃ p hp, BianchiLie.e₁ p hp⁆ +
      (-p.a / D) • ⁅BianchiLie.e₁ p hp, BianchiLie.e₂ p hp⁆ := by
    ext <;> simp
    · field_simp [hdet]; ring
    · ring
  have he₃ : BianchiLie.e₃ p hp = (p.a / D) • ⁅BianchiLie.e₃ p hp, BianchiLie.e₁ p hp⁆ +
      (p.n₂ / D) • ⁅BianchiLie.e₁ p hp, BianchiLie.e₂ p hp⁆ := by
    ext <;> simp
    · ring
    · field_simp [hdet]; ring
  have hx : x = x.x₂ • BianchiLie.e₂ p hp + x.x₃ • BianchiLie.e₃ p hp := by ext <;> simp [hx₁]
  rw [hx]
  exact add_mem (Submodule.smul_mem _ _ (he₂ ▸ span_lie_mem_derivedSeries_one p hp _ _))
    (Submodule.smul_mem _ _ (he₃ ▸ span_lie_mem_derivedSeries_one p hp _ _))

private lemma mem_derivedSeries_one_II (p : BianchiParams) (hp : p.a * p.n₁ = 0)
    (ha : p.a = 0) (hn₁ : p.n₁ = 1) (hn₂ : p.n₂ = 0) (hn₃ : p.n₃ = 0) (x : BianchiLie p hp) :
    x ∈ LieAlgebra.derivedSeries ℝ (BianchiLie p hp) 1 ↔ x.x₂ = 0 ∧ x.x₃ = 0 := by
  constructor
  · intro hx
    rw [← LieSubmodule.mem_toSubmodule, derivedSeries_def, derivedSeriesOfIdeal_succ,
      derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    refine Submodule.span_induction (p := fun y _ ↦ y.x₂ = 0 ∧ y.x₃ = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, -, b, -, rfl⟩; simp [ha, hn₂, hn₃]
    · exact ⟨rfl, rfl⟩
    · rintro y z _ _ ⟨hy2, hy3⟩ ⟨hz2, hz3⟩; simp [hy2, hy3, hz2, hz3]
    · rintro r y _ ⟨hy2, hy3⟩; simp [hy2, hy3]
  · rintro ⟨hx2, hx3⟩
    have hx : x = x.x₁ • ⁅BianchiLie.e₂ p hp, BianchiLie.e₃ p hp⁆ := by
      ext <;> simp [hn₁, hx2, hx3]
    rw [hx, derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    exact Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial)

private lemma mem_derivedSeries_one_III (p : BianchiParams) (hp : p.a * p.n₁ = 0)
    (ha : p.a = 1) (hn₁ : p.n₁ = 0) (hn₂ : p.n₂ = 1) (hn₃ : p.n₃ = -1) (x : BianchiLie p hp) :
    x ∈ LieAlgebra.derivedSeries ℝ (BianchiLie p hp) 1 ↔ x.x₁ = 0 ∧ x.x₂ = x.x₃ := by
  constructor
  · intro hx
    rw [← LieSubmodule.mem_toSubmodule, derivedSeries_def, derivedSeriesOfIdeal_succ,
      derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    refine Submodule.span_induction (p := fun y _ ↦ y.x₁ = 0 ∧ y.x₂ = y.x₃) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, -, b, -, rfl⟩; simp [ha, hn₁, hn₂, hn₃]; ring
    · exact ⟨rfl, rfl⟩
    · rintro y z _ _ ⟨hy1, hy23⟩ ⟨hz1, hz23⟩; simp [hy1, hz1, hy23, hz23]
    · rintro r y _ ⟨hy1, hy23⟩; simp [hy1, hy23]
  · rintro ⟨hx1, hx23⟩
    have hx : x = x.x₂ • ⁅BianchiLie.e₃ p hp, BianchiLie.e₁ p hp⁆ +
        (0 : ℝ) • ⁅BianchiLie.e₁ p hp, BianchiLie.e₂ p hp⁆ := by
      ext <;> simp [ha, hn₂, hx1, hx23]
    rw [hx]
    exact span_lie_mem_derivedSeries_one p hp x.x₂ 0

private lemma finrank_derivedSeries_one_eq_zero_of_eq_bot (L : Type*) [LieRing L] [LieAlgebra ℝ L]
    (hbot : LieAlgebra.derivedSeries ℝ L 1 = ⊥) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = 0 := by
  have hsub : Subsingleton (LieAlgebra.derivedSeries ℝ L 1) := by rw [hbot]; infer_instance
  let e : (LieAlgebra.derivedSeries ℝ L 1) ≃ₗ[ℝ] (Fin 0 → ℝ) :=
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0, left_inv := fun _ ↦ Subsingleton.elim _ _,
      right_inv := fun _ ↦ Subsingleton.elim _ _, map_add' := fun _ _ ↦ Subsingleton.elim _ _,
      map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma finrank_derivedSeries_one_of_iff_x₁ (p : BianchiParams) (hp : p.a * p.n₁ = 0)
    (hmem : ∀ x : BianchiLie p hp,
      x ∈ LieAlgebra.derivedSeries ℝ (BianchiLie p hp) 1 ↔ x.x₁ = 0) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (BianchiLie p hp) 1) = 2 := by
  let e : (LieAlgebra.derivedSeries ℝ (BianchiLie p hp) 1) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x ↦ ![x.val.x₂, x.val.x₃], invFun := fun v ↦ ⟨⟨0, v 0, v 1⟩, (hmem _).mpr rfl⟩,
      left_inv := fun x ↦ Subtype.ext (by ext <;> simp [(hmem x.val).mp x.property]),
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl,
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl,
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma derivedSeries_one_eq_top_of_simple (p : BianchiParams) (hp : p.a * p.n₁ = 0)
    (ha : p.a = 0) (hn₁ : p.n₁ ^ 2 = 1) (hn₂ : p.n₂ = 1) (hn₃ : p.n₃ = 1) :
    LieAlgebra.derivedSeries ℝ (BianchiLie p hp) 1 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = (p.n₁ * x.x₁) • ⁅BianchiLie.e₂ p hp, BianchiLie.e₃ p hp⁆ +
      (x.x₂ • ⁅BianchiLie.e₃ p hp, BianchiLie.e₁ p hp⁆ +
       x.x₃ • ⁅BianchiLie.e₁ p hp, BianchiLie.e₂ p hp⁆) := by
    ext
    · simp only [BianchiLie.lie_e₂_e₃, BianchiLie.lie_e₃_e₁, BianchiLie.lie_e₁_e₂,
        BianchiLie.add_x₁, BianchiLie.sub_x₁, BianchiLie.smul_x₁, BianchiLie.e₁_x₁,
        BianchiLie.e₂_x₁, BianchiLie.e₃_x₁, smul_eq_mul, mul_zero, add_zero, sub_zero]
      calc x.x₁ = x.x₁ * 1 := (mul_one _).symm
        _ = x.x₁ * p.n₁ ^ 2 := by rw [hn₁]
        _ = p.n₁ * x.x₁ * (p.n₁ * 1) := by ring
    · simp [ha, hn₂, hn₃]
    · simp [ha, hn₂, hn₃]
  rw [hx, derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  exact add_mem (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial))
    (add_mem (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial))
      (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial)))

private lemma finrank_derivedSeries_one_of_simple (p : BianchiParams) (hp : p.a * p.n₁ = 0)
    (ha : p.a = 0) (hn₁ : p.n₁ ^ 2 = 1) (hn₂ : p.n₂ = 1) (hn₃ : p.n₃ = 1) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (BianchiLie p hp) 1) = 3 := by
  rw [derivedSeries_one_eq_top_of_simple p hp ha hn₁ hn₂ hn₃]
  exact (LinearEquiv.ofTop (⊤ : Submodule ℝ (BianchiLie p hp)) rfl).finrank_eq.trans
    (BianchiLie.finrank_bianchiLie p hp)

/-- The real dimension of the first derived ideal `[L, L]` of `BianchiAlgebra T` equals
`derivedDim T`. -/
theorem finrank_derivedSeries_one (T : BianchiType) :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ (BianchiAlgebra T) 1) = derivedDim T := by
  cases T with
  | I =>
    rw [derivedDim_I]
    refine finrank_derivedSeries_one_eq_zero_of_eq_bot _ ?_
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, LieSubmodule.lie_eq_bot_iff]
    intro x _ y _; ext <;> simp
  | II =>
    have hmem :=
      mem_derivedSeries_one_II BianchiType.II.params BianchiType.II.jacobi rfl rfl rfl rfl
    let e : (LieAlgebra.derivedSeries ℝ (BianchiAlgebra .II) 1) ≃ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x.val.x₁, invFun := fun r ↦ ⟨⟨r, 0, 0⟩, (hmem _).mpr ⟨rfl, rfl⟩⟩,
        left_inv := fun x ↦ Subtype.ext (by
          obtain ⟨h2, h3⟩ := (hmem x.val).mp x.property; ext <;> simp [h2, h3]),
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_self, derivedDim_II]
  | III =>
    have hmem :=
      mem_derivedSeries_one_III BianchiType.III.params BianchiType.III.jacobi rfl rfl rfl rfl
    let e : (LieAlgebra.derivedSeries ℝ (BianchiAlgebra .III) 1) ≃ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x.val.x₂, invFun := fun r ↦ ⟨⟨0, r, r⟩, (hmem _).mpr ⟨rfl, rfl⟩⟩,
        left_inv := fun x ↦ Subtype.ext (by
          obtain ⟨h1, h23⟩ := (hmem x.val).mp x.property; ext <;> simp [h1, h23]),
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_self, derivedDim_III]
  | VI₀ | VII₀ | IV | V =>
    exact finrank_derivedSeries_one_of_iff_x₁ _ _
      (mem_derivedSeries_one_of_det_ne_zero _ _ rfl (by norm_num))
  | VIh h hh0 hh1 =>
    refine finrank_derivedSeries_one_of_iff_x₁ _ _ (mem_derivedSeries_one_of_det_ne_zero _ _ rfl ?_)
    have hsq : Real.sqrt (-h) ^ 2 = -h := Real.sq_sqrt (by linarith)
    intro h0; simp only [BianchiType.params_VIh] at h0; rw [hsq] at h0; exact hh1 (by linarith)
  | VIIh h hh =>
    refine finrank_derivedSeries_one_of_iff_x₁ _ _ (mem_derivedSeries_one_of_det_ne_zero _ _ rfl ?_)
    simp only [BianchiType.params_VIIh]; positivity
  | VIII | IX => exact finrank_derivedSeries_one_of_simple _ _ rfl (by norm_num) rfl rfl

/-- `BianchiAlgebra T` is abelian if and only if `T = .I`. -/
theorem isLieAbelian_iff (T : BianchiType) : IsLieAbelian (BianchiAlgebra T) ↔ T = .I := by
  constructor
  · intro h
    have hzero : derivedDim T = 0 := by
      rw [← finrank_derivedSeries_one T]
      refine finrank_derivedSeries_one_eq_zero_of_eq_bot _ ?_
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, LieSubmodule.lie_eq_bot_iff]
      intro x _ y _; exact h.trivial x y
    cases T <;> simp at hzero ⊢
  · rintro rfl
    exact ⟨fun x y ↦ by ext <;> simp⟩

private lemma pow_ad_eq_smul_of_lie {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {x v : L} {c : ℝ} (hxv : ⁅x, v⁆ = c • v) (k : ℕ) :
    ((LieAlgebra.ad ℝ L x) ^ k) v = c ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LieAlgebra.ad_apply, hxv, smul_smul, pow_succ]

private lemma not_isNilpotent_of_ad_eig {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (x v : L) (c : ℝ) (hc : c ≠ 0) (hv : v ≠ 0) (hxv : ⁅x, v⁆ = c • v) :
    ¬ LieRing.IsNilpotent L := by
  intro hnil
  obtain ⟨k, hk⟩ := LieAlgebra.nilpotent_ad_of_nilpotent_algebra ℝ L
  have h0 : ((LieAlgebra.ad ℝ L x) ^ k) v = 0 := by rw [hk x]; rfl
  rw [pow_ad_eq_smul_of_lie hxv k, smul_eq_zero] at h0
  rcases h0 with hc0 | hv0
  · exact pow_ne_zero k hc hc0
  · exact hv hv0

private lemma not_isNilpotent_of_hyperbolic (p : BianchiParams) (hp : p.a * p.n₁ = 0)
    (ha : 0 ≤ p.a) (hn₁ : p.n₁ = 0) (hn₂ : p.n₂ = 1) (hn₃ : p.n₃ = -1) :
    ¬ LieRing.IsNilpotent (BianchiLie p hp) := by
  refine not_isNilpotent_of_ad_eig (BianchiLie.e₁ p hp) ⟨0, 1, 1⟩ (-(p.a + 1))
    (by linarith) (by intro h0; simpa using congrArg BianchiLie.x₂ h0) ?_
  ext <;> simp [hn₁, hn₂, hn₃]; ring

private lemma not_isNilpotent_of_a_one_n₂_zero (p : BianchiParams) (hp : p.a * p.n₁ = 0)
    (ha : p.a = 1) (hn₁ : p.n₁ = 0) (hn₂ : p.n₂ = 0) :
    ¬ LieRing.IsNilpotent (BianchiLie p hp) := by
  refine not_isNilpotent_of_ad_eig (BianchiLie.e₁ p hp) ⟨0, 0, 1⟩ (-1)
    (by norm_num) (by intro h0; simpa using congrArg BianchiLie.x₃ h0) ?_
  ext <;> simp [ha, hn₁, hn₂]

private lemma not_isNilpotent_of_n₂_one_n₃_one (p : BianchiParams) (hp : p.a * p.n₁ = 0)
    (hn₂ : p.n₂ = 1) (hn₃ : p.n₃ = 1) : ¬ LieRing.IsNilpotent (BianchiLie p hp) := by
  intro hnil
  obtain ⟨k, hk⟩ := LieAlgebra.nilpotent_ad_of_nilpotent_algebra ℝ (BianchiLie p hp)
  have hnorm : ∀ n : ℕ,
      let y := ((LieAlgebra.ad ℝ (BianchiLie p hp) (BianchiLie.e₁ p hp)) ^ n) (BianchiLie.e₂ p hp)
      y.x₁ = 0 ∧ y.x₂ ^ 2 + y.x₃ ^ 2 = (p.a ^ 2 + 1) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨_, ih2⟩ := ih
      rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
      set y := ((LieAlgebra.ad ℝ (BianchiLie p hp) (BianchiLie.e₁ p hp)) ^ n) (BianchiLie.e₂ p hp)
      refine ⟨by simp, ?_⟩
      simp only [BianchiLie.lie_x₂, BianchiLie.lie_x₃, BianchiLie.e₁_x₁, BianchiLie.e₁_x₂,
        BianchiLie.e₁_x₃, hn₂, hn₃]
      calc (1 * (0 * y.x₁ - 1 * y.x₃) - p.a * (1 * y.x₂ - 0 * y.x₁)) ^ 2 +
            (1 * (1 * y.x₂ - 0 * y.x₁) + p.a * (0 * y.x₁ - 1 * y.x₃)) ^ 2
          = (p.a ^ 2 + 1) * (y.x₂ ^ 2 + y.x₃ ^ 2) := by ring
        _ = (p.a ^ 2 + 1) ^ (n + 1) := by rw [ih2]; ring
  obtain ⟨_, hpos⟩ := hnorm k
  have h0 : ((LieAlgebra.ad ℝ (BianchiLie p hp) (BianchiLie.e₁ p hp)) ^ k)
      (BianchiLie.e₂ p hp) = 0 := by rw [hk _]; rfl
  rw [h0] at hpos
  simp only [BianchiLie.zero_x₂, BianchiLie.zero_x₃, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at hpos
  have hgt : (0 : ℝ) < (p.a ^ 2 + 1) ^ k := by positivity
  linarith

private lemma not_isNilpotent_VIII (p : BianchiParams) (hp : p.a * p.n₁ = 0)
    (ha : p.a = 0) (hn₁ : p.n₁ = -1) (hn₂ : p.n₂ = 1) :
    ¬ LieRing.IsNilpotent (BianchiLie p hp) := by
  refine not_isNilpotent_of_ad_eig (BianchiLie.e₃ p hp) ⟨1, 1, 0⟩ 1
    one_ne_zero (by intro h0; simpa using congrArg BianchiLie.x₁ h0) ?_
  ext <;> simp [ha, hn₁, hn₂]

/-- `BianchiAlgebra T` is nilpotent if and only if `T = .I` or `T = .II`. -/
theorem isNilpotent_iff (T : BianchiType) :
    LieRing.IsNilpotent (BianchiAlgebra T) ↔ T = .I ∨ T = .II := by
  constructor
  · intro hnil
    cases T with
    | I => exact Or.inl rfl
    | II => exact Or.inr rfl
    | III | VI₀ => exact absurd hnil (not_isNilpotent_of_hyperbolic _ _ (by norm_num) rfl rfl rfl)
    | IV | V => exact absurd hnil (not_isNilpotent_of_a_one_n₂_zero _ _ rfl rfl rfl)
    | VIh h hh0 _ =>
      exact absurd hnil (not_isNilpotent_of_hyperbolic _ _ (Real.sqrt_nonneg (-h)) rfl rfl rfl)
    | VII₀ | VIIh _ _ | IX => exact absurd hnil (not_isNilpotent_of_n₂_one_n₃_one _ _ rfl rfl)
    | VIII => exact absurd hnil (not_isNilpotent_VIII _ _ rfl rfl rfl)
  · rintro (rfl | rfl)
    · have : IsLieAbelian (BianchiAlgebra .I) := (isLieAbelian_iff .I).mpr rfl
      exact LieModule.trivialIsNilpotent _ _
    · refine (LieModule.isNilpotent_iff ℝ (BianchiAlgebra .II) (BianchiAlgebra .II)).mpr ⟨2, ?_⟩
      rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]
      intro x _ y hy
      have hy' : y ∈ LieAlgebra.derivedSeries ℝ (BianchiAlgebra .II) 1 := hy
      obtain ⟨hy2, hy3⟩ :=
        (mem_derivedSeries_one_II BianchiType.II.params BianchiType.II.jacobi rfl rfl rfl rfl y).mp
          hy'
      ext <;> simp [hy2, hy3]

private lemma derivedSeries_two_eq_bot_of_n₁_eq_zero (p : BianchiParams) (hp : p.a * p.n₁ = 0)
    (hn₁ : p.n₁ = 0) : LieAlgebra.derivedSeries ℝ (BianchiLie p hp) 2 = ⊥ := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, LieSubmodule.lie_eq_bot_iff]
  intro x hx y hy
  have hx₁ := mem_derivedSeries_one_of_n₁_eq_zero p hp hn₁ hx
  have hy₁ := mem_derivedSeries_one_of_n₁_eq_zero p hp hn₁ hy
  ext <;> simp [hn₁, hx₁, hy₁]

/-- `BianchiAlgebra T` is solvable if and only if `T ≠ .VIII` and `T ≠ .IX`. -/
theorem isSolvable_iff (T : BianchiType) :
    LieAlgebra.IsSolvable (BianchiAlgebra T) ↔ T ≠ .VIII ∧ T ≠ .IX := by
  constructor
  · intro hsolv
    refine ⟨?_, ?_⟩
    · rintro rfl
      have htop := derivedSeries_one_eq_top_of_simple
        BianchiType.VIII.params BianchiType.VIII.jacobi rfl (by norm_num) rfl rfl
      exact lt_irrefl _ (htop ▸
        LieAlgebra.derivedSeries_lt_top_of_solvable (R := ℝ) (L := BianchiAlgebra .VIII))
    · rintro rfl
      have htop := derivedSeries_one_eq_top_of_simple
        BianchiType.IX.params BianchiType.IX.jacobi rfl (by norm_num) rfl rfl
      exact lt_irrefl _ (htop ▸
        LieAlgebra.derivedSeries_lt_top_of_solvable (R := ℝ) (L := BianchiAlgebra .IX))
  · rintro ⟨h8, h9⟩
    cases T with
    | VIII => exact absurd rfl h8
    | IX => exact absurd rfl h9
    | II =>
      refine LieAlgebra.IsSolvable.mk (R := ℝ) (k := 2) ?_
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, LieSubmodule.lie_eq_bot_iff]
      intro x hx y hy
      have hmem :=
        mem_derivedSeries_one_II BianchiType.II.params BianchiType.II.jacobi rfl rfl rfl rfl
      obtain ⟨hx2, hx3⟩ := (hmem x).mp hx
      obtain ⟨hy2, hy3⟩ := (hmem y).mp hy
      ext <;> simp [hx2, hx3, hy2, hy3]
    | _ => exact LieAlgebra.IsSolvable.mk (R := ℝ) (derivedSeries_two_eq_bot_of_n₁_eq_zero _ _ rfl)

end BianchiAlgebra

/-! ### Canonical Table 2 Jordan-normal-form parameterization -/

/-- The nine Bianchi types in Bianchi's Table 2 (Jordan-normal-form) parameterization. -/
inductive BianchiTable2Type : Type
  /-- Bianchi type I (abelian). -/
  | I
  /-- Bianchi type II (Heisenberg: `C^1_{23} = 1`). -/
  | II
  /-- Bianchi type III (`C^1_{13} = 1`). -/
  | III
  /-- Bianchi type IV (`C^1_{13} = C^1_{23} = C^2_{23} = 1`). -/
  | IV
  /-- Bianchi type V (`C^1_{13} = C^2_{23} = 1`). -/
  | V
  /-- Bianchi type VI_λ (`λ ≠ 0, 1`: `C^1_{13} = 1, C^2_{23} = λ`). -/
  | VI (lam : ℝ) (h0 : lam ≠ 0) (h1 : lam ≠ 1)
  /-- Bianchi type VII_λ (`λ^2 < 4`: `C^2_{13} = C^1_{32} = 1, C^2_{23} = λ`). -/
  | VII (lam : ℝ) (h : lam ^ 2 < 4)
  /-- Bianchi type VIII (`sl(2, ℝ)`: `C^1_{23} = -1, C^2_{31} = 1, C^3_{12} = 1`). -/
  | VIII
  /-- Bianchi type IX (`so(3)`: `C^1_{23} = C^2_{31} = C^3_{12} = 1`). -/
  | IX

namespace BianchiTable2Type

/-- Canonical Table 2 structure constants `C^k_{ij}` (0-indexed on `Fin 3`, skew-symmetric in
`i` and `j`). -/
def structConst (T : BianchiTable2Type) (i j k : Fin 3) : ℝ :=
  match i, j with
  | 0, 1 => match T with | .VIII | .IX => ![0, 0, 1] k | _ => 0
  | 1, 0 => match T with | .VIII | .IX => ![0, 0, -1] k | _ => 0
  | 1, 2 => match T with
    | .II => ![1, 0, 0] k | .IV => ![1, 1, 0] k | .V => ![0, 1, 0] k
    | .VI lam _ _ => ![0, lam, 0] k | .VII lam _ => ![-1, lam, 0] k
    | .VIII => ![-1, 0, 0] k | .IX => ![1, 0, 0] k | _ => 0
  | 2, 1 => match T with
    | .II => ![-1, 0, 0] k | .IV => ![-1, -1, 0] k | .V => ![0, -1, 0] k
    | .VI lam _ _ => ![0, -lam, 0] k | .VII lam _ => ![1, -lam, 0] k
    | .VIII => ![1, 0, 0] k | .IX => ![-1, 0, 0] k | _ => 0
  | 2, 0 => match T with
    | .III | .IV | .V | .VI _ _ _ => ![-1, 0, 0] k
    | .VII _ _ => ![0, -1, 0] k | .VIII | .IX => ![0, 1, 0] k | _ => 0
  | 0, 2 => match T with
    | .III | .IV | .V | .VI _ _ _ => ![1, 0, 0] k
    | .VII _ _ => ![0, 1, 0] k | .VIII | .IX => ![0, -1, 0] k | _ => 0
  | _, _ => 0

@[simp] theorem structConst_self (T : BianchiTable2Type) (i k : Fin 3) :
    T.structConst i i k = 0 := by fin_cases i <;> simp [structConst]

theorem structConst_antisymm (T : BianchiTable2Type) (i j k : Fin 3) :
    T.structConst j i k = -T.structConst i j k := by
  fin_cases i <;> fin_cases j <;> (try exact neg_zero.symm) <;>
    cases T <;> fin_cases k <;> simp [structConst]

end BianchiTable2Type

/-- The 3-dimensional real Lie algebra associated to a Table 2 Bianchi type `T`. -/
@[ext]
structure BianchiTable2Algebra (T : BianchiTable2Type) : Type where
  /-- Coordinate along the first basis vector `e₁`. -/
  x₁ : ℝ
  /-- Coordinate along the second basis vector `e₂`. -/
  x₂ : ℝ
  /-- Coordinate along the third basis vector `e₃`. -/
  x₃ : ℝ

namespace BianchiTable2Algebra

section ModuleStructure
variable {T : BianchiTable2Type}

/-- Componentwise scalar multiplication on `BianchiTable2Algebra T`. -/
instance {S : Type*} [SMul S ℝ] : SMul S (BianchiTable2Algebra T) :=
  ⟨fun s x ↦ ⟨s • x.x₁, s • x.x₂, s • x.x₃⟩⟩

@[simp, grind =] theorem smul_x₁ {S : Type*} [SMul S ℝ] (s : S) (x : BianchiTable2Algebra T) :
    (s • x).x₁ = s • x.x₁ := rfl

@[simp, grind =] theorem smul_x₂ {S : Type*} [SMul S ℝ] (s : S) (x : BianchiTable2Algebra T) :
    (s • x).x₂ = s • x.x₂ := rfl

@[simp, grind =] theorem smul_x₃ {S : Type*} [SMul S ℝ] (s : S) (x : BianchiTable2Algebra T) :
    (s • x).x₃ = s • x.x₃ := rfl

/-- Zero element of `BianchiTable2Algebra T`. -/
instance : Zero (BianchiTable2Algebra T) := ⟨⟨0, 0, 0⟩⟩

/-- Componentwise addition on `BianchiTable2Algebra T`. -/
instance : Add (BianchiTable2Algebra T) := ⟨fun x y ↦ ⟨x.x₁ + y.x₁, x.x₂ + y.x₂, x.x₃ + y.x₃⟩⟩

/-- Componentwise negation on `BianchiTable2Algebra T`. -/
instance : Neg (BianchiTable2Algebra T) := ⟨fun x ↦ ⟨-x.x₁, -x.x₂, -x.x₃⟩⟩

/-- Componentwise subtraction on `BianchiTable2Algebra T`. -/
instance : Sub (BianchiTable2Algebra T) := ⟨fun x y ↦ ⟨x.x₁ - y.x₁, x.x₂ - y.x₂, x.x₃ - y.x₃⟩⟩

@[simp, grind =] theorem zero_x₁ : (0 : BianchiTable2Algebra T).x₁ = 0 := rfl

@[simp, grind =] theorem zero_x₂ : (0 : BianchiTable2Algebra T).x₂ = 0 := rfl

@[simp, grind =] theorem zero_x₃ : (0 : BianchiTable2Algebra T).x₃ = 0 := rfl

@[simp, grind =] theorem add_x₁ (x y : BianchiTable2Algebra T) : (x + y).x₁ = x.x₁ + y.x₁ := rfl

@[simp, grind =] theorem add_x₂ (x y : BianchiTable2Algebra T) : (x + y).x₂ = x.x₂ + y.x₂ := rfl

@[simp, grind =] theorem add_x₃ (x y : BianchiTable2Algebra T) : (x + y).x₃ = x.x₃ + y.x₃ := rfl

@[simp, grind =] theorem neg_x₁ (x : BianchiTable2Algebra T) : (-x).x₁ = -x.x₁ := rfl

@[simp, grind =] theorem neg_x₂ (x : BianchiTable2Algebra T) : (-x).x₂ = -x.x₂ := rfl

@[simp, grind =] theorem neg_x₃ (x : BianchiTable2Algebra T) : (-x).x₃ = -x.x₃ := rfl

@[simp, grind =] theorem sub_x₁ (x y : BianchiTable2Algebra T) : (x - y).x₁ = x.x₁ - y.x₁ := rfl

@[simp, grind =] theorem sub_x₂ (x y : BianchiTable2Algebra T) : (x - y).x₂ = x.x₂ - y.x₂ := rfl

@[simp, grind =] theorem sub_x₃ (x y : BianchiTable2Algebra T) : (x - y).x₃ = x.x₃ - y.x₃ := rfl

/-- Componentwise additive commutative group structure on `BianchiTable2Algebra T`. -/
instance : AddCommGroup (BianchiTable2Algebra T) :=
  Function.Injective.addCommGroup (fun x : BianchiTable2Algebra T ↦ (x.x₁, x.x₂, x.x₃))
    (fun x y h ↦ by
      cases x; cases y; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise `S`-module structure on `BianchiTable2Algebra T`. -/
instance {S : Type*} [Semiring S] [Module S ℝ] : Module S (BianchiTable2Algebra T) where
  one_smul x := by ext <;> simp
  mul_smul r s x := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r x y := by ext <;> simp [smul_add]
  add_smul r s x := by ext <;> simp [add_smul]
  zero_smul x := by ext <;> simp
end ModuleStructure

section LieStructure
/-- Canonical Table 2 Lie bracket on `BianchiTable2Algebra T`. -/
instance (T : BianchiTable2Type) : Bracket (BianchiTable2Algebra T) (BianchiTable2Algebra T) where
  bracket x y := match T with
    | .I => ⟨0, 0, 0⟩
    | .II => ⟨x.x₂ * y.x₃ - x.x₃ * y.x₂, 0, 0⟩
    | .III => ⟨x.x₁ * y.x₃ - x.x₃ * y.x₁, 0, 0⟩
    | .IV => ⟨(x.x₁ + x.x₂) * y.x₃ - x.x₃ * (y.x₁ + y.x₂), x.x₂ * y.x₃ - x.x₃ * y.x₂, 0⟩
    | .V => ⟨x.x₁ * y.x₃ - x.x₃ * y.x₁, x.x₂ * y.x₃ - x.x₃ * y.x₂, 0⟩
    | .VI lam _ _ => ⟨x.x₁ * y.x₃ - x.x₃ * y.x₁, lam * (x.x₂ * y.x₃ - x.x₃ * y.x₂), 0⟩
    | .VII lam _ =>
      ⟨x.x₃ * y.x₂ - x.x₂ * y.x₃,
       (x.x₁ * y.x₃ - x.x₃ * y.x₁) + lam * (x.x₂ * y.x₃ - x.x₃ * y.x₂), 0⟩
    | .VIII => ⟨-(x.x₂ * y.x₃ - x.x₃ * y.x₂), x.x₃ * y.x₁ - x.x₁ * y.x₃, x.x₁ * y.x₂ - x.x₂ * y.x₁⟩
    | .IX => ⟨x.x₂ * y.x₃ - x.x₃ * y.x₂, x.x₃ * y.x₁ - x.x₁ * y.x₃, x.x₁ * y.x₂ - x.x₂ * y.x₁⟩

/-- Lie ring structure on `BianchiTable2Algebra T`. -/
instance (T : BianchiTable2Type) : LieRing (BianchiTable2Algebra T) where
  add_lie x y z := by
    cases T <;> ext <;> simp only [Bracket.bracket, add_x₁, add_x₂, add_x₃] <;> ring
  lie_add x y z := by
    cases T <;> ext <;> simp only [Bracket.bracket, add_x₁, add_x₂, add_x₃] <;> ring
  lie_self x := by
    cases T <;> ext <;> simp only [Bracket.bracket, zero_x₁, zero_x₂, zero_x₃] <;> ring
  leibniz_lie x y z := by
    cases T <;> ext <;> simp only [Bracket.bracket, add_x₁, add_x₂, add_x₃] <;> ring

/-- Real Lie algebra structure on `BianchiTable2Algebra T`. -/
instance (T : BianchiTable2Type) : LieAlgebra ℝ (BianchiTable2Algebra T) where
  lie_smul r x y := by
    cases T <;> ext <;> simp only [Bracket.bracket, smul_x₁, smul_x₂, smul_x₃, smul_eq_mul] <;> ring

variable (T : BianchiTable2Type)

/-- Canonical first basis vector `e₁ = ⟨1, 0, 0⟩` of `BianchiTable2Algebra T`. -/
def e₁ : BianchiTable2Algebra T := ⟨1, 0, 0⟩

/-- Canonical second basis vector `e₂ = ⟨0, 1, 0⟩` of `BianchiTable2Algebra T`. -/
def e₂ : BianchiTable2Algebra T := ⟨0, 1, 0⟩

/-- Canonical third basis vector `e₃ = ⟨0, 0, 1⟩` of `BianchiTable2Algebra T`. -/
def e₃ : BianchiTable2Algebra T := ⟨0, 0, 1⟩

theorem e₁_def : e₁ T = ⟨1, 0, 0⟩ := rfl

theorem e₂_def : e₂ T = ⟨0, 1, 0⟩ := rfl

theorem e₃_def : e₃ T = ⟨0, 0, 1⟩ := rfl

/-- Coordinate `ℝ`-linear equivalence `BianchiTable2Algebra T ≃ₗ[ℝ] (Fin 3 → ℝ)`. -/
def toFunLinearEquiv : BianchiTable2Algebra T ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![x.x₁, x.x₂, x.x₃]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

theorem toFunLinearEquiv_def (x : BianchiTable2Algebra T) :
    toFunLinearEquiv T x = ![x.x₁, x.x₂, x.x₃] := rfl

@[simp, grind =] theorem toFunLinearEquiv_apply (x : BianchiTable2Algebra T) :
    toFunLinearEquiv T x = ![x.x₁, x.x₂, x.x₃] := rfl

@[simp, grind =] theorem toFunLinearEquiv_symm_apply (v : Fin 3 → ℝ) :
    (toFunLinearEquiv T).symm v = ⟨v 0, v 1, v 2⟩ := rfl

/-- Canonical `ℝ`-basis `(e₁, e₂, e₃)` of `BianchiTable2Algebra T`. -/
noncomputable def basis : Module.Basis (Fin 3) ℝ (BianchiTable2Algebra T) :=
  Module.Basis.ofEquivFun (toFunLinearEquiv T)

theorem basis_def : basis T = Module.Basis.ofEquivFun (toFunLinearEquiv T) := rfl

@[simp] theorem basis_equivFun : (basis T).equivFun = toFunLinearEquiv T :=
  Module.Basis.equivFun_ofEquivFun _

@[simp] theorem basis_zero : basis T 0 = e₁ T := by ext <;> simp [basis, e₁_def]

@[simp] theorem basis_one : basis T 1 = e₂ T := by ext <;> simp [basis, e₂_def]

@[simp] theorem basis_two : basis T 2 = e₃ T := by ext <;> simp [basis, e₃_def]

/-- `BianchiTable2Algebra T` is a free `ℝ`-module of rank `3`. -/
instance : Module.Free ℝ (BianchiTable2Algebra T) := Module.Free.of_equiv (toFunLinearEquiv T).symm

/-- `BianchiTable2Algebra T` is a finite-dimensional `ℝ`-vector space. -/
instance : Module.Finite ℝ (BianchiTable2Algebra T) := Module.Finite.equiv (toFunLinearEquiv T).symm

/-- `BianchiTable2Algebra T` is nontrivial. -/
instance : Nontrivial (BianchiTable2Algebra T) := (toFunLinearEquiv T).symm.injective.nontrivial

/-- `BianchiTable2Algebra T` has real dimension `3`. -/
@[simp] theorem finrank_bianchiTable2Algebra : Module.finrank ℝ (BianchiTable2Algebra T) = 3 := by
  rw [(toFunLinearEquiv T).finrank_eq, Module.finrank_fin_fun]

/-- The Lie bracket of canonical basis vectors in `BianchiTable2Algebra T` is given by
`T.structConst i j k`. -/
theorem lie_basis_eq_sum (i j : Fin 3) :
    ⁅basis T i, basis T j⁆ = ∑ k, T.structConst i j k • basis T k := by
  cases T <;> fin_cases i <;> fin_cases j <;> ext <;>
    simp [Fin.sum_univ_three, BianchiTable2Type.structConst, Bracket.bracket,
      e₁_def, e₂_def, e₃_def]
end LieStructure

end BianchiTable2Algebra

end LieAlgebra
