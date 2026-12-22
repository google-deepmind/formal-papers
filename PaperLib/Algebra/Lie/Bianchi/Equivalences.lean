module

public import PaperLib.Algebra.Lie.Bianchi.Defs
public import PaperLib.Algebra.Lie.LowDimSolvable
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
public import TauCeti.Algebra.Lie.Sl2.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Model Isomorphisms and Table 1 <-> Table 2 Equivalences for Bianchi Algebras

This module establishes explicit real Lie algebra isomorphisms (`≃ₗ⁅ℝ⁆`) connecting the
Bianchi--Behr algebras `BianchiAlgebra T` to canonical matrix and low-dimensional Lie algebras as
well as Bianchi's Table 2 Jordan-normal-form family `BianchiTable2Algebra S`.

## Main declarations

* `LieAlgebra.bianchiIIEquivHeisenberg`: `BianchiAlgebra .II ≃ₗ⁅ℝ⁆ TauCeti.heisenberg ℝ`.
* `LieAlgebra.bianchiIIIEquivAffineLineProd`:
  `BianchiAlgebra .III ≃ₗ⁅ℝ⁆ TauCeti.LieAlgebra.AffineLine ℝ × ℝ`.
* `LieAlgebra.bianchiIVEquivJordanSolvable3`:
  `BianchiAlgebra .IV ≃ₗ⁅ℝ⁆ LieAlgebra.JordanSolvable3 ℝ`.
* `LieAlgebra.bianchiVIIIEquivSl2`:
  `BianchiAlgebra .VIII ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ`.
* `LieAlgebra.bianchiIXEquivSo3`:
  `BianchiAlgebra .IX ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 3) ℝ`.
* `LieAlgebra.BianchiType.toTable2`, `LieAlgebra.bianchiAlgebraEquivTable2`,
  `LieAlgebra.exists_bianchiType_lieEquiv_table2`: explicit bidirectional equivalence between the
  Bianchi--Behr classification (`BianchiType`) and Bianchi's Table 2 parameterization
  (`BianchiTable2Type`).

## References

* Robbert W. Scholtens, Marcello Seri, Holger Waalkens, Rien van de Weygaert, *Fundamental
  Cosmic Anisotropy and its Ramifications I: Killing vector fields and constructing their
  metric*, arXiv:2408.04938 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

@[simp] private theorem bianchiLie_add_x₁ {p : BianchiParams} {hp : p.a * p.n₁ = 0}
    (x y : BianchiLie p hp) : (x + y).x₁ = x.x₁ + y.x₁ := rfl

@[simp] private theorem bianchiLie_add_x₂ {p : BianchiParams} {hp : p.a * p.n₁ = 0}
    (x y : BianchiLie p hp) : (x + y).x₂ = x.x₂ + y.x₂ := rfl

@[simp] private theorem bianchiLie_add_x₃ {p : BianchiParams} {hp : p.a * p.n₁ = 0}
    (x y : BianchiLie p hp) : (x + y).x₃ = x.x₃ + y.x₃ := rfl

@[simp] private theorem bianchiLie_smul_x₁ {p : BianchiParams} {hp : p.a * p.n₁ = 0}
    (r : ℝ) (x : BianchiLie p hp) : (r • x).x₁ = r * x.x₁ := rfl

@[simp] private theorem bianchiLie_smul_x₂ {p : BianchiParams} {hp : p.a * p.n₁ = 0}
    (r : ℝ) (x : BianchiLie p hp) : (r • x).x₂ = r * x.x₂ := rfl

@[simp] private theorem bianchiLie_smul_x₃ {p : BianchiParams} {hp : p.a * p.n₁ = 0}
    (r : ℝ) (x : BianchiLie p hp) : (r • x).x₃ = r * x.x₃ := rfl

@[simp] private theorem table2_add_x₁ {T : BianchiTable2Type}
    (x y : BianchiTable2Algebra T) : (x + y).x₁ = x.x₁ + y.x₁ := rfl

@[simp] private theorem table2_add_x₂ {T : BianchiTable2Type}
    (x y : BianchiTable2Algebra T) : (x + y).x₂ = x.x₂ + y.x₂ := rfl

@[simp] private theorem table2_add_x₃ {T : BianchiTable2Type}
    (x y : BianchiTable2Algebra T) : (x + y).x₃ = x.x₃ + y.x₃ := rfl

@[simp] private theorem table2_smul_x₁ {T : BianchiTable2Type}
    (r : ℝ) (x : BianchiTable2Algebra T) : (r • x).x₁ = r * x.x₁ := rfl

@[simp] private theorem table2_smul_x₂ {T : BianchiTable2Type}
    (r : ℝ) (x : BianchiTable2Algebra T) : (r • x).x₂ = r * x.x₂ := rfl

@[simp] private theorem table2_smul_x₃ {T : BianchiTable2Type}
    (r : ℝ) (x : BianchiTable2Algebra T) : (r • x).x₃ = r * x.x₃ := rfl

/-! ### Canonical matrix and low-dimensional Lie algebra models -/

/-- Explicit real Lie algebra isomorphism between `BianchiAlgebra .II` and the 3-dimensional
Heisenberg Lie algebra `TauCeti.heisenberg ℝ`. -/
def bianchiIIEquivHeisenberg : BianchiAlgebra .II ≃ₗ⁅ℝ⁆ TauCeti.heisenberg ℝ where
  toFun x :=
    x.x₂ • TauCeti.heisenbergX ℝ + x.x₃ • TauCeti.heisenbergY ℝ + x.x₁ • TauCeti.heisenbergZ ℝ
  invFun A :=
    let v := TauCeti.heisenbergEquivFun ℝ A
    ⟨v 2, v 0, v 1⟩
  left_inv x := by ext; all_goals simp
  right_inv A := by
    simpa using (TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A).symm
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_smul' r x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_lie' {x y} := by
    rw [TauCeti.lie_eq_smul_heisenbergZ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp; ring

@[simp]
theorem bianchiIIEquivHeisenberg_apply (x : BianchiAlgebra .II) :
    bianchiIIEquivHeisenberg x =
      x.x₂ • TauCeti.heisenbergX ℝ + x.x₃ • TauCeti.heisenbergY ℝ +
        x.x₁ • TauCeti.heisenbergZ ℝ := rfl

@[simp]
theorem bianchiIIEquivHeisenberg_symm_apply (A : TauCeti.heisenberg ℝ) :
    bianchiIIEquivHeisenberg.symm A =
      ⟨(A : Matrix (Fin 3) (Fin 3) ℝ) 0 2, (A : Matrix (Fin 3) (Fin 3) ℝ) 0 1,
        (A : Matrix (Fin 3) (Fin 3) ℝ) 1 2⟩ := by
  change (⟨TauCeti.heisenbergEquivFun ℝ A 2, TauCeti.heisenbergEquivFun ℝ A 0,
    TauCeti.heisenbergEquivFun ℝ A 1⟩ : BianchiAlgebra .II) = _
  simp

/-- Explicit real Lie algebra isomorphism between `BianchiAlgebra .III` and the direct product
`TauCeti.LieAlgebra.AffineLine ℝ × ℝ`. -/
noncomputable def bianchiIIIEquivAffineLineProd :
    BianchiAlgebra .III ≃ₗ⁅ℝ⁆ TauCeti.LieAlgebra.AffineLine ℝ × ℝ where
  toFun x := ((-2 * x.x₁, x.x₂ + x.x₃), x.x₂ - x.x₃)
  invFun u := ⟨-u.1.1 / 2, (u.1.2 + u.2) / 2, (u.1.2 - u.2) / 2⟩
  left_inv x := by ext; all_goals simp
  right_inv u := by
    rcases u with ⟨⟨a, b⟩, c⟩
    ext; all_goals (simp; ring)
  map_add' x y := by ext; all_goals (simp; ring)
  map_smul' r x := by ext; all_goals (simp; ring)
  map_lie' {x y} := by
    ext
    · simp
    · change ⁅x, y⁆.x₂ + ⁅x, y⁆.x₃ =
        ⁅(-2 * x.x₁, x.x₂ + x.x₃), (-2 * y.x₁, y.x₂ + y.x₃)⁆.2
      simp only [TauCeti.LieAlgebra.AffineLine.snd_lie, BianchiLie.lie_x₂, BianchiLie.lie_x₃,
        BianchiType.params_III]
      ring
    · change ⁅x, y⁆.x₂ - ⁅x, y⁆.x₃ = ⁅x.x₂ - x.x₃, y.x₂ - y.x₃⁆
      simp only [LieRing.of_associative_ring_bracket, BianchiLie.lie_x₂, BianchiLie.lie_x₃,
        BianchiType.params_III]
      ring

@[simp]
theorem bianchiIIIEquivAffineLineProd_apply (x : BianchiAlgebra .III) :
    bianchiIIIEquivAffineLineProd x = ((-2 * x.x₁, x.x₂ + x.x₃), x.x₂ - x.x₃) := rfl

@[simp]
theorem bianchiIIIEquivAffineLineProd_symm_apply (u : TauCeti.LieAlgebra.AffineLine ℝ × ℝ) :
    bianchiIIIEquivAffineLineProd.symm u =
      ⟨-u.1.1 / 2, (u.1.2 + u.2) / 2, (u.1.2 - u.2) / 2⟩ := rfl

/-- Explicit real Lie algebra isomorphism between `BianchiAlgebra .IV` and the 3-dimensional
Jordan solvable Lie algebra `LieAlgebra.JordanSolvable3 ℝ`. -/
def bianchiIVEquivJordanSolvable3 : BianchiAlgebra .IV ≃ₗ⁅ℝ⁆ LieAlgebra.JordanSolvable3 ℝ where
  toFun x := ⟨x.x₃, -x.x₂, x.x₁⟩
  invFun y := ⟨y.c3, -y.c2, y.c1⟩
  left_inv x := by ext; all_goals simp
  right_inv y := by ext; all_goals simp
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' r x := by ext; all_goals simp
  map_lie' {x y} := by ext <;> simp <;> ring

@[simp]
theorem bianchiIVEquivJordanSolvable3_apply (x : BianchiAlgebra .IV) :
    bianchiIVEquivJordanSolvable3 x = ⟨x.x₃, -x.x₂, x.x₁⟩ := rfl

@[simp]
theorem bianchiIVEquivJordanSolvable3_symm_apply (y : LieAlgebra.JordanSolvable3 ℝ) :
    bianchiIVEquivJordanSolvable3.symm y = ⟨y.c3, -y.c2, y.c1⟩ := rfl

/-- Explicit real Lie algebra isomorphism between `BianchiAlgebra .VIII` and
`LieAlgebra.SpecialLinear.sl (Fin 2) ℝ`. -/
noncomputable def bianchiVIIIEquivSl2 :
    BianchiAlgebra .VIII ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ where
  toFun x :=
    ⟨!![x.x₂ / 2, (x.x₃ - x.x₁) / 2; (x.x₃ + x.x₁) / 2, -x.x₂ / 2], by
      simp [Matrix.trace_fin_two]; ring⟩
  invFun A := ⟨A.val 1 0 - A.val 0 1, A.val 0 0 - A.val 1 1, A.val 0 1 + A.val 1 0⟩
  left_inv x := by ext <;> simp <;> ring
  right_inv A := by
    refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_add' x y := by
    refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;> (simp; ring)
  map_smul' r x := by
    refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;> (simp; ring)
  map_lie' {x y} := by
    refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LieRing.of_associative_ring_bracket] <;> ring

@[simp]
theorem coe_bianchiVIIIEquivSl2_apply (x : BianchiAlgebra .VIII) :
    (bianchiVIIIEquivSl2 x : Matrix (Fin 2) (Fin 2) ℝ) =
      !![x.x₂ / 2, (x.x₃ - x.x₁) / 2; (x.x₃ + x.x₁) / 2, -x.x₂ / 2] := rfl

@[simp]
theorem bianchiVIIIEquivSl2_symm_apply (A : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    bianchiVIIIEquivSl2.symm A =
      ⟨A.val 1 0 - A.val 0 1, 2 * A.val 0 0, A.val 0 1 + A.val 1 0⟩ := by
  change (⟨A.val 1 0 - A.val 0 1, A.val 0 0 - A.val 1 1, A.val 0 1 + A.val 1 0⟩ :
    BianchiAlgebra .VIII) = _
  ext
  · simp
  · simp; ring
  · simp

theorem bianchiVIIIEquivSl2_symm_apply_eq (A : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    bianchiVIIIEquivSl2.symm A =
      ⟨A.val 1 0 - A.val 0 1, A.val 0 0 - A.val 1 1, A.val 0 1 + A.val 1 0⟩ := rfl

/-- Explicit real Lie algebra isomorphism between `BianchiAlgebra .IX` and
`LieAlgebra.Orthogonal.so (Fin 3) ℝ` via the cross-product hat map `TauCeti.soThreeEquiv ℝ`. -/
def bianchiIXEquivSo3 : BianchiAlgebra .IX ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 3) ℝ where
  toFun x := TauCeti.soThreeEquiv ℝ ![x.x₁, x.x₂, x.x₃]
  invFun A :=
    ⟨(TauCeti.soThreeEquiv ℝ).symm A 0, (TauCeti.soThreeEquiv ℝ).symm A 1,
      (TauCeti.soThreeEquiv ℝ).symm A 2⟩
  left_inv x := by
    have h0 : (TauCeti.soThreeEquiv ℝ).symm (TauCeti.soThreeEquiv ℝ ![x.x₁, x.x₂, x.x₃]) =
        ![x.x₁, x.x₂, x.x₃] := LinearEquiv.symm_apply_apply _ _
    ext; all_goals simp [h0]
  right_inv A := by
    change (TauCeti.soThreeEquiv ℝ)
      ![(TauCeti.soThreeEquiv ℝ).symm A 0, (TauCeti.soThreeEquiv ℝ).symm A 1,
        (TauCeti.soThreeEquiv ℝ).symm A 2] = A
    have hvec :
        ![(TauCeti.soThreeEquiv ℝ).symm A 0, (TauCeti.soThreeEquiv ℝ).symm A 1,
          (TauCeti.soThreeEquiv ℝ).symm A 2] = (TauCeti.soThreeEquiv ℝ).symm A := by
      ext i; fin_cases i <;> rfl
    rw [hvec, LinearEquiv.apply_symm_apply]
  map_add' x y := by
    change TauCeti.soThreeEquiv ℝ ![x.x₁ + y.x₁, x.x₂ + y.x₂, x.x₃ + y.x₃] =
      TauCeti.soThreeEquiv ℝ ![x.x₁, x.x₂, x.x₃] + TauCeti.soThreeEquiv ℝ ![y.x₁, y.x₂, y.x₃]
    have hvec : ![x.x₁ + y.x₁, x.x₂ + y.x₂, x.x₃ + y.x₃] =
        ![x.x₁, x.x₂, x.x₃] + ![y.x₁, y.x₂, y.x₃] := by
      ext i; fin_cases i <;> rfl
    rw [hvec, map_add]
  map_smul' r x := by
    change TauCeti.soThreeEquiv ℝ ![r * x.x₁, r * x.x₂, r * x.x₃] =
      r • TauCeti.soThreeEquiv ℝ ![x.x₁, x.x₂, x.x₃]
    have hvec : ![r * x.x₁, r * x.x₂, r * x.x₃] = r • ![x.x₁, x.x₂, x.x₃] := by
      ext i; fin_cases i <;> rfl
    rw [hvec, map_smul]
  map_lie' {x y} := by
    change TauCeti.soThreeEquiv ℝ ![⁅x, y⁆.x₁, ⁅x, y⁆.x₂, ⁅x, y⁆.x₃] =
      ⁅TauCeti.soThreeEquiv ℝ ![x.x₁, x.x₂, x.x₃], TauCeti.soThreeEquiv ℝ ![y.x₁, y.x₂, y.x₃]⁆
    rw [TauCeti.lie_soThreeEquiv]
    congr 1
    ext i
    fin_cases i <;> simp [cross_apply]

@[simp]
theorem bianchiIXEquivSo3_apply (x : BianchiAlgebra .IX) :
    bianchiIXEquivSo3 x = TauCeti.soThreeEquiv ℝ ![x.x₁, x.x₂, x.x₃] := rfl

@[simp]
theorem bianchiIXEquivSo3_symm_apply (A : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    bianchiIXEquivSo3.symm A =
      ⟨(TauCeti.soThreeEquiv ℝ).symm A 0, (TauCeti.soThreeEquiv ℝ).symm A 1,
        (TauCeti.soThreeEquiv ℝ).symm A 2⟩ := rfl

/-! ### Table 1 <-> Table 2 equivalences -/

namespace BianchiType

theorem sqrt_neg_sub_one_ne_zero {h : ℝ} (hh0 : h < 0) (hh1 : h ≠ -1) :
    Real.sqrt (-h) - 1 ≠ 0 := by
  intro h0
  have hsq : Real.sqrt (-h) ^ 2 = -h := Real.sq_sqrt (by linarith)
  have ha1 : Real.sqrt (-h) = 1 := sub_eq_zero.mp h0
  rw [ha1, one_pow] at hsq
  exact hh1 (by linarith)

theorem toTable2_VIh_ne_zero {h : ℝ} (hh0 : h < 0) (hh1 : h ≠ -1) :
    (Real.sqrt (-h) + 1) / (Real.sqrt (-h) - 1) ≠ 0 :=
  div_ne_zero (by positivity) (sqrt_neg_sub_one_ne_zero hh0 hh1)

theorem toTable2_VIh_ne_one {h : ℝ} (hh0 : h < 0) (hh1 : h ≠ -1) :
    (Real.sqrt (-h) + 1) / (Real.sqrt (-h) - 1) ≠ 1 := by
  have ha1 : Real.sqrt (-h) - 1 ≠ 0 := sqrt_neg_sub_one_ne_zero hh0 hh1
  intro h1
  rw [div_eq_one_iff_eq ha1] at h1
  linarith

theorem toTable2_VIIh_sq_lt_four {h : ℝ} (hh : 0 < h) :
    (-2 * Real.sqrt h / Real.sqrt (h + 1)) ^ 2 < 4 := by
  have hsq1 : Real.sqrt h ^ 2 = h := Real.sq_sqrt (by linarith)
  have hsq2 : Real.sqrt (h + 1) ^ 2 = h + 1 := Real.sq_sqrt (by linarith)
  have hpos : 0 < h + 1 := by linarith
  calc
    (-2 * Real.sqrt h / Real.sqrt (h + 1)) ^ 2
      = 4 * Real.sqrt h ^ 2 / Real.sqrt (h + 1) ^ 2 := by ring
    _ = 4 * h / (h + 1) := by rw [hsq1, hsq2]
    _ < 4 := (div_lt_iff₀ hpos).mpr (by linarith)

/-- Canonical map sending each Bianchi--Behr type `T` to its corresponding Table 2 type
`T.toTable2`. -/
noncomputable def toTable2 : BianchiType → BianchiTable2Type
  | .I => .I
  | .II => .II
  | .III => .III
  | .IV => .IV
  | .V => .V
  | .VI₀ => .VI (-1) (by norm_num) (by norm_num)
  | .VII₀ => .VII 0 (by norm_num)
  | .VIh h hh0 hh1 =>
    .VI ((Real.sqrt (-h) + 1) / (Real.sqrt (-h) - 1))
      (toTable2_VIh_ne_zero hh0 hh1) (toTable2_VIh_ne_one hh0 hh1)
  | .VIIh h hh => .VII (-2 * Real.sqrt h / Real.sqrt (h + 1)) (toTable2_VIIh_sq_lt_four hh)
  | .VIII => .VIII
  | .IX => .IX

@[simp] theorem toTable2_I : BianchiType.I.toTable2 = .I := rfl

@[simp] theorem toTable2_II : BianchiType.II.toTable2 = .II := rfl

@[simp] theorem toTable2_III : BianchiType.III.toTable2 = .III := rfl

@[simp] theorem toTable2_IV : BianchiType.IV.toTable2 = .IV := rfl

@[simp] theorem toTable2_V : BianchiType.V.toTable2 = .V := rfl

@[simp] theorem toTable2_VI₀ :
    BianchiType.VI₀.toTable2 = .VI (-1) (by norm_num) (by norm_num) := rfl

@[simp] theorem toTable2_VII₀ : BianchiType.VII₀.toTable2 = .VII 0 (by norm_num) := rfl

@[simp] theorem toTable2_VIII : BianchiType.VIII.toTable2 = .VIII := rfl

@[simp] theorem toTable2_IX : BianchiType.IX.toTable2 = .IX := rfl

end BianchiType

/-- Explicit real Lie algebra isomorphism between `BianchiAlgebra .I` and
`BianchiTable2Algebra .I`. -/
noncomputable def table2EquivI : BianchiAlgebra .I ≃ₗ⁅ℝ⁆ BianchiTable2Algebra .I where
  toFun x := ⟨x.x₁, x.x₂, x.x₃⟩
  invFun y := ⟨y.x₁, y.x₂, y.x₃⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {x y} := by ext; all_goals simp [Bracket.bracket]

/-- Explicit real Lie algebra isomorphism between `BianchiAlgebra .II` and
`BianchiTable2Algebra .II`. -/
noncomputable def table2EquivII : BianchiAlgebra .II ≃ₗ⁅ℝ⁆ BianchiTable2Algebra .II where
  toFun x := ⟨x.x₁, x.x₂, x.x₃⟩
  invFun y := ⟨y.x₁, y.x₂, y.x₃⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {x y} := by ext; all_goals simp [Bracket.bracket]

/-- Explicit real Lie algebra isomorphism between `BianchiAlgebra .III` and
`BianchiTable2Algebra .III`. -/
noncomputable def table2EquivIII : BianchiAlgebra .III ≃ₗ⁅ℝ⁆ BianchiTable2Algebra .III where
  toFun x := ⟨-(x.x₂ + x.x₃) / 2, (x.x₂ - x.x₃) / 2, 2 * x.x₁⟩
  invFun y := ⟨y.x₃ / 2, y.x₂ - y.x₁, -(y.x₁ + y.x₂)⟩
  left_inv x := by ext <;> simp <;> ring
  right_inv y := by ext <;> simp <;> ring
  map_add' x y := by ext; all_goals (simp; ring)
  map_smul' r x := by ext; all_goals (simp; ring)
  map_lie' {x y} := by ext <;> simp [Bracket.bracket] <;> ring

/-- Explicit real Lie algebra isomorphism between `BianchiAlgebra .IV` and
`BianchiTable2Algebra .IV`. -/
noncomputable def table2EquivIV : BianchiAlgebra .IV ≃ₗ⁅ℝ⁆ BianchiTable2Algebra .IV where
  toFun x := ⟨x.x₃, -x.x₂, x.x₁⟩
  invFun y := ⟨y.x₃, -y.x₂, y.x₁⟩
  left_inv x := by ext; all_goals simp
  right_inv y := by ext; all_goals simp
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' r x := by ext; all_goals simp
  map_lie' {x y} := by ext <;> simp [Bracket.bracket] <;> ring

/-- Explicit real Lie algebra isomorphism between `BianchiAlgebra .V` and
`BianchiTable2Algebra .V`. -/
noncomputable def table2EquivV : BianchiAlgebra .V ≃ₗ⁅ℝ⁆ BianchiTable2Algebra .V where
  toFun x := ⟨x.x₂, x.x₃, x.x₁⟩
  invFun y := ⟨y.x₃, y.x₁, y.x₂⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {x y} := by ext; all_goals simp [Bracket.bracket]

/-- Explicit real Lie algebra isomorphism between `BianchiAlgebra .VI₀` and
`BianchiTable2Algebra (.VI (-1) ...)`. -/
noncomputable def table2EquivVI₀ :
    BianchiAlgebra .VI₀ ≃ₗ⁅ℝ⁆ BianchiTable2Algebra (.VI (-1) (by norm_num) (by norm_num)) where
  toFun x := ⟨(x.x₂ + x.x₃) / 2, (x.x₂ - x.x₃) / 2, x.x₁⟩
  invFun y := ⟨y.x₃, y.x₁ + y.x₂, y.x₁ - y.x₂⟩
  left_inv x := by ext <;> simp <;> ring
  right_inv y := by ext; all_goals simp
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp <;> ring
  map_lie' {x y} := by ext <;> simp [Bracket.bracket] <;> ring

/-- Explicit real Lie algebra isomorphism between `BianchiAlgebra .VII₀` and
`BianchiTable2Algebra (.VII 0 ...)`. -/
noncomputable def table2EquivVII₀ :
    BianchiAlgebra .VII₀ ≃ₗ⁅ℝ⁆ BianchiTable2Algebra (.VII 0 (by norm_num)) where
  toFun x := ⟨x.x₂, x.x₃, -x.x₁⟩
  invFun y := ⟨-y.x₃, y.x₁, y.x₂⟩
  left_inv x := by ext; all_goals simp
  right_inv y := by ext; all_goals simp
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' r x := by ext; all_goals simp
  map_lie' {x y} := by ext <;> simp [Bracket.bracket] <;> ring

/-- Explicit real Lie algebra isomorphism between `BianchiAlgebra (.VIh h hh0 hh1)` and
`BianchiTable2Algebra (BianchiType.VIh h hh0 hh1).toTable2`. -/
noncomputable def table2EquivVIh (h : ℝ) (hh0 : h < 0) (hh1 : h ≠ -1) :
    BianchiAlgebra (.VIh h hh0 hh1) ≃ₗ⁅ℝ⁆
      BianchiTable2Algebra (BianchiType.VIh h hh0 hh1).toTable2 :=
  let a := Real.sqrt (-h)
  have ha1 : a - 1 ≠ 0 := BianchiType.sqrt_neg_sub_one_ne_zero hh0 hh1
  { toFun := fun x ↦ ⟨(x.x₂ - x.x₃) / 2, (x.x₂ + x.x₃) / 2, (a - 1) * x.x₁⟩
    invFun := fun y ↦ ⟨y.x₃ / (a - 1), y.x₁ + y.x₂, y.x₂ - y.x₁⟩
    left_inv := fun x ↦ by
      ext
      · simp; field_simp [ha1]
      · simp; ring
      · simp; ring
    right_inv := fun y ↦ by
      ext
      · simp; ring
      · simp; ring
      · simp; field_simp [ha1]
    map_add' := fun x y ↦ by ext; all_goals (simp; ring)
    map_smul' := fun r x ↦ by ext; all_goals (simp; ring)
    map_lie' := fun {x y} ↦ by
      ext
      · simp only [Bracket.bracket, BianchiType.params_VIh, BianchiType.toTable2]
        ring
      · simp only [Bracket.bracket, BianchiType.params_VIh, BianchiType.toTable2]
        change ((1 * (x.x₃ * y.x₁ - x.x₁ * y.x₃) - a * (x.x₁ * y.x₂ - x.x₂ * y.x₁)) +
          ((-1) * (x.x₁ * y.x₂ - x.x₂ * y.x₁) + a * (x.x₃ * y.x₁ - x.x₁ * y.x₃))) / 2 =
          (a + 1) / (a - 1) * ((x.x₂ + x.x₃) / 2 * ((a - 1) * y.x₁) -
            (a - 1) * x.x₁ * ((y.x₂ + y.x₃) / 2))
        field_simp [ha1]
        ring
      · simp only [Bracket.bracket, BianchiType.params_VIh, BianchiType.toTable2]
        ring }

/-- Explicit real Lie algebra isomorphism between `BianchiAlgebra (.VIIh h hh)` and
`BianchiTable2Algebra (BianchiType.VIIh h hh).toTable2`. -/
noncomputable def table2EquivVIIh (h : ℝ) (hh : 0 < h) :
    BianchiAlgebra (.VIIh h hh) ≃ₗ⁅ℝ⁆ BianchiTable2Algebra (BianchiType.VIIh h hh).toTable2 :=
  let a := Real.sqrt h
  let s := Real.sqrt (h + 1)
  have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  have hsqa : a ^ 2 = h := Real.sq_sqrt (by linarith)
  have hsqs : s ^ 2 = h + 1 := Real.sq_sqrt (by linarith)
  { toFun := fun x ↦ ⟨x.x₂ + a * x.x₃, s * x.x₃, -s * x.x₁⟩
    invFun := fun y ↦ ⟨-y.x₃ / s, y.x₁ - (a / s) * y.x₂, y.x₂ / s⟩
    left_inv := fun x ↦ by
      ext
      · simp; field_simp [hs]
      · simp; field_simp [hs]; ring
      · simp; field_simp [hs]
    right_inv := fun y ↦ by
      ext
      · simp; field_simp [hs]; ring
      · simp; field_simp [hs]
      · simp; field_simp [hs]
    map_add' := fun x y ↦ by ext; all_goals (simp; ring)
    map_smul' := fun r x ↦ by ext; all_goals (simp; ring)
    map_lie' := fun {x y} ↦ by
      ext
      · simp only [Bracket.bracket, BianchiType.params_VIIh, BianchiType.toTable2]
        calc
          1 * (x.x₃ * y.x₁ - x.x₁ * y.x₃) - √h * (x.x₁ * y.x₂ - x.x₂ * y.x₁) +
              a * (1 * (x.x₁ * y.x₂ - x.x₂ * y.x₁) + √h * (x.x₃ * y.x₁ - x.x₁ * y.x₃))
            = (a ^ 2 + 1) * (x.x₃ * y.x₁ - x.x₁ * y.x₃) := by ring
          _ = s ^ 2 * (x.x₃ * y.x₁ - x.x₁ * y.x₃) := by rw [hsqa, hsqs]
          _ = -s * x.x₁ * (s * y.x₃) - s * x.x₃ * (-s * y.x₁) := by ring
      · simp only [Bracket.bracket, BianchiType.params_VIIh, BianchiType.toTable2]
        field_simp [hs]
        ring
      · simp only [Bracket.bracket, BianchiType.params_VIIh, BianchiType.toTable2]
        ring }

/-- Explicit real Lie algebra isomorphism between `BianchiAlgebra .VIII` and
`BianchiTable2Algebra .VIII`. -/
noncomputable def table2EquivVIII : BianchiAlgebra .VIII ≃ₗ⁅ℝ⁆ BianchiTable2Algebra .VIII where
  toFun x := ⟨x.x₁, x.x₂, x.x₃⟩
  invFun y := ⟨y.x₁, y.x₂, y.x₃⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {x y} := by ext; all_goals simp [Bracket.bracket]

/-- Explicit real Lie algebra isomorphism between `BianchiAlgebra .IX` and
`BianchiTable2Algebra .IX`. -/
noncomputable def table2EquivIX : BianchiAlgebra .IX ≃ₗ⁅ℝ⁆ BianchiTable2Algebra .IX where
  toFun x := ⟨x.x₁, x.x₂, x.x₃⟩
  invFun y := ⟨y.x₁, y.x₂, y.x₃⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {x y} := by ext; all_goals simp [Bracket.bracket]

/-- Explicit real Lie algebra isomorphism from `BianchiAlgebra T` to
`BianchiTable2Algebra T.toTable2` for every Bianchi--Behr type `T`. -/
noncomputable def bianchiAlgebraEquivTable2 (T : BianchiType) :
    BianchiAlgebra T ≃ₗ⁅ℝ⁆ BianchiTable2Algebra T.toTable2 :=
  match T with
  | .I => table2EquivI
  | .II => table2EquivII
  | .III => table2EquivIII
  | .IV => table2EquivIV
  | .V => table2EquivV
  | .VI₀ => table2EquivVI₀
  | .VII₀ => table2EquivVII₀
  | .VIh h hh0 hh1 => table2EquivVIh h hh0 hh1
  | .VIIh h hh => table2EquivVIIh h hh
  | .VIII => table2EquivVIII
  | .IX => table2EquivIX

private noncomputable def table2VISwapEquiv (lam : ℝ) (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    BianchiTable2Algebra (.VI lam h0 h1) ≃ₗ⁅ℝ⁆
      BianchiTable2Algebra (.VI (1 / lam) (one_div_ne_zero h0)
        (fun h ↦ h1 (by rw [one_div, inv_eq_one] at h; exact h))) where
  toFun y := ⟨y.x₂, y.x₁, lam * y.x₃⟩
  invFun z := ⟨z.x₂, z.x₁, z.x₃ / lam⟩
  left_inv y := by
    ext
    · simp
    · simp
    · simp; field_simp [h0]
  right_inv z := by
    ext
    · simp
    · simp
    · simp; field_simp [h0]
  map_add' y₁ y₂ := by ext <;> simp [mul_add]
  map_smul' r y := by ext <;> simp [mul_left_comm]
  map_lie' {y₁ y₂} := by
    ext <;> simp only [Bracket.bracket]
    · ring
    · field_simp [h0]
    · ring

private def table2VIINegEquiv (lam : ℝ) (h : lam ^ 2 < 4) :
    BianchiTable2Algebra (.VII lam h) ≃ₗ⁅ℝ⁆
      BianchiTable2Algebra (.VII (-lam) (by simpa using h)) where
  toFun y := ⟨-y.x₁, y.x₂, -y.x₃⟩
  invFun z := ⟨-z.x₁, z.x₂, -z.x₃⟩
  left_inv y := by ext; all_goals simp
  right_inv z := by ext; all_goals simp
  map_add' y₁ y₂ := by ext <;> simp [add_comm]
  map_smul' r y := by ext; all_goals simp
  map_lie' {y₁ y₂} := by ext; all_goals (simp only [Bracket.bracket]; ring)

private noncomputable def equivOfToTable2Eq {T : BianchiType} {S : BianchiTable2Type}
    (h : T.toTable2 = S) : BianchiTable2Algebra S ≃ₗ⁅ℝ⁆ BianchiAlgebra T := by
  subst h
  exact (bianchiAlgebraEquivTable2 T).symm

/-- Every Table 2 Bianchi Lie algebra `BianchiTable2Algebra S` is isomorphic as a real Lie algebra
to `BianchiAlgebra T` for some Bianchi--Behr type `T`. -/
theorem exists_bianchiType_lieEquiv_table2 (S : BianchiTable2Type) :
    ∃ T : BianchiType, Nonempty (BianchiTable2Algebra S ≃ₗ⁅ℝ⁆ BianchiAlgebra T) := by
  cases S with
  | I => exact ⟨.I, ⟨equivOfToTable2Eq rfl⟩⟩
  | II => exact ⟨.II, ⟨equivOfToTable2Eq rfl⟩⟩
  | III => exact ⟨.III, ⟨equivOfToTable2Eq rfl⟩⟩
  | IV => exact ⟨.IV, ⟨equivOfToTable2Eq rfl⟩⟩
  | V => exact ⟨.V, ⟨equivOfToTable2Eq rfl⟩⟩
  | VIII => exact ⟨.VIII, ⟨equivOfToTable2Eq rfl⟩⟩
  | IX => exact ⟨.IX, ⟨equivOfToTable2Eq rfl⟩⟩
  | VI lam h0 h1 =>
    by_cases hlam : lam = -1
    · subst hlam
      exact ⟨.VI₀, ⟨equivOfToTable2Eq rfl⟩⟩
    · have h1m : lam - 1 ≠ 0 := sub_ne_zero.mpr h1
      have h1p : lam + 1 ≠ 0 := fun h ↦ hlam (by linarith)
      set q := (lam + 1) / (lam - 1)
      have hq0 : q ≠ 0 := div_ne_zero h1p h1m
      set h := -q ^ 2
      have hh0 : h < 0 := neg_lt_zero.mpr (sq_pos_of_ne_zero hq0)
      have hh1 : h ≠ -1 := by
        intro hh
        have hqsq : q ^ 2 = 1 := by linarith
        rcases sq_eq_one_iff.mp hqsq with hq1 | hq1
        · have : lam + 1 = lam - 1 := (div_eq_one_iff_eq h1m).mp hq1
          linarith
        · have : lam + 1 = -(lam - 1) := by linear_combination (div_eq_iff h1m).mp hq1
          exact h0 (by linarith)
      rcases lt_or_gt_of_ne hq0 with hq_neg | hq_pos
      · have hsqrt : Real.sqrt (-h) = -q := by
          rw [show -h = (-q) ^ 2 by ring, Real.sqrt_sq (by linarith)]
        have hnum : -((lam + 1) / (lam - 1)) + 1 = -2 / (lam - 1) := by
          field_simp [h1m]; ring
        have hden : -((lam + 1) / (lam - 1)) - 1 = -2 * lam / (lam - 1) := by
          field_simp [h1m]; ring
        have hlam_eq : (Real.sqrt (-h) + 1) / (Real.sqrt (-h) - 1) = 1 / lam := by
          rw [hsqrt]
          dsimp [q]
          rw [hnum, hden]
          field_simp [h0, h1m]
        have hT : (BianchiType.VIh h hh0 hh1).toTable2 =
            .VI (1 / lam) (one_div_ne_zero h0)
              (fun h' ↦ h1 (by rw [one_div, inv_eq_one] at h'; exact h')) := by
          simp [BianchiType.toTable2, hlam_eq]
        exact ⟨.VIh h hh0 hh1,
          ⟨(table2VISwapEquiv lam h0 h1).trans (equivOfToTable2Eq hT)⟩⟩
      · have hsqrt : Real.sqrt (-h) = q := by
          rw [show -h = q ^ 2 by ring, Real.sqrt_sq (le_of_lt hq_pos)]
        have hlam_eq : (Real.sqrt (-h) + 1) / (Real.sqrt (-h) - 1) = lam := by
          rw [hsqrt]
          dsimp [q]
          field_simp [h1m]
          ring
        have hT : (BianchiType.VIh h hh0 hh1).toTable2 = .VI lam h0 h1 := by
          simp [BianchiType.toTable2, hlam_eq]
        exact ⟨.VIh h hh0 hh1, ⟨equivOfToTable2Eq hT⟩⟩
  | VII lam hlam =>
    by_cases hlam0 : lam = 0
    · subst hlam0
      exact ⟨.VII₀, ⟨equivOfToTable2Eq rfl⟩⟩
    · have h4 : 0 < 4 - lam ^ 2 := sub_pos.mpr hlam
      set h := lam ^ 2 / (4 - lam ^ 2)
      have hh : 0 < h := div_pos (sq_pos_of_ne_zero hlam0) h4
      have hh1_eq : h + 1 = 2 ^ 2 / (4 - lam ^ 2) := by
        dsimp [h]
        field_simp
        ring
      have hsqrt_h : Real.sqrt h = Real.sqrt (lam ^ 2) / Real.sqrt (4 - lam ^ 2) :=
        Real.sqrt_div (sq_nonneg lam) (4 - lam ^ 2)
      have hsqrt_h1 : Real.sqrt (h + 1) = 2 / Real.sqrt (4 - lam ^ 2) := by
        rw [hh1_eq, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
      have hs4 : Real.sqrt (4 - lam ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h4)
      have hmu_abs : -(2 * Real.sqrt h) / Real.sqrt (h + 1) = -Real.sqrt (lam ^ 2) := by
        rw [hsqrt_h, hsqrt_h1]
        field_simp [hs4]
      rcases lt_or_gt_of_ne hlam0 with hneg | hpos
      · have hmu : -(2 * Real.sqrt h) / Real.sqrt (h + 1) = lam := by
          rw [hmu_abs, show lam ^ 2 = (-lam) ^ 2 by ring, Real.sqrt_sq (by linarith)]
          ring
        have hT : (BianchiType.VIIh h hh).toTable2 = .VII lam hlam := by
          simp only [BianchiType.toTable2, neg_mul]
          congr 1
        exact ⟨.VIIh h hh, ⟨equivOfToTable2Eq hT⟩⟩
      · have hmu : -(2 * Real.sqrt h) / Real.sqrt (h + 1) = -lam := by
          rw [hmu_abs, Real.sqrt_sq (le_of_lt hpos)]
        have hT : (BianchiType.VIIh h hh).toTable2 = .VII (-lam) (by simpa using hlam) := by
          simp only [BianchiType.toTable2, neg_mul]
          congr 1
        exact ⟨.VIIh h hh, ⟨(table2VIINegEquiv lam hlam).trans (equivOfToTable2Eq hT)⟩⟩

end LieAlgebra
