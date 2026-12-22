/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.GaudinModel.MultiSl2
public import PaperLib.Algebra.QuantumGroup.GaudinModel.RMatrix

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Gaudin Lax Matrix, Algebraic Transfer Matrix, and Commuting Gaudin Hamiltonians

This module develops the inhomogeneous Gaudin Lax operator, the algebraic transfer matrix, and the
mutual commutativity of the Gaudin Hamiltonians over `MultiSl2UEA ℂ ι`:

* `GaudinModel.laxT11`, `GaudinModel.laxT12`, `GaudinModel.laxT21`, `GaudinModel.laxT22`,
  `GaudinModel.laxMatrix`: entries and $2 \times 2$ Lax operator $\mathcal{T}(u)$ over
  `MultiSl2UEA ℂ ι`.
* `GaudinModel.laxMatrix_comm_rMatrix`: the linear Lax $r$-matrix commutator identity
  $[\mathcal{T}_1(u), \mathcal{T}_2(v)] = [\mathcal{T}_2(v), r_{12}(u,v)] -
  [\mathcal{T}_1(u), r_{21}(v,u)]$.
* `GaudinModel.transferMatrix`, `GaudinModel.gaudinTheta`, `GaudinModel.gaudinOp`: algebraic
  transfer matrix $t(u) = \mathrm{tr}\,\mathcal{T}(u)^2$, two-site Gaudin interactions
  $\theta_{jk}$, and Gaudin Hamiltonians $\mathcal{T}_j$.
* `GaudinModel.transferMatrix_eq_sum_gaudinOp`: partial-fraction decomposition of $t(u)$ into
  scalars, local Casimir operators, and Gaudin Hamiltonians $\mathcal{T}_j$.
* `GaudinModel.commute_gaudinOp`, `GaudinModel.sum_gaudinOp`, `GaudinModel.commute_transferMatrix`:
  pairwise commutativity $[\mathcal{T}_j, \mathcal{T}_k] = 0$, global sum identity, and
  transfer-matrix commutativity $[t(u), t(v)] = 0$.

## References

* Jon Links, *The Yang-Baxter paradox*, arXiv:2105.02437 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace GaudinModel

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

section RComm

variable {R : Type*} [Ring R]

private def rcomm (x y : R) : R := x * y - y * x

private theorem rcomm_eq_zero_iff (x y : R) : rcomm x y = 0 ↔ Commute x y := sub_eq_zero

private theorem rcomm_add_left (x y z : R) : rcomm (x + y) z = rcomm x z + rcomm y z := by
  dsimp [rcomm]; noncomm_ring

private theorem rcomm_add_right (x y z : R) : rcomm x (y + z) = rcomm x y + rcomm x z := by
  dsimp [rcomm]; noncomm_ring

private theorem rcomm_sub_right (x y z : R) : rcomm x (y - z) = rcomm x y - rcomm x z := by
  dsimp [rcomm]; noncomm_ring

private theorem rcomm_smul_left [Module ℂ R] [IsScalarTower ℂ R R] [SMulCommClass ℂ R R]
    (c : ℂ) (x y : R) : rcomm (c • x) y = c • rcomm x y := by
  dsimp [rcomm]; rw [smul_mul_assoc, mul_smul_comm, smul_sub]

private theorem rcomm_smul_right [Module ℂ R] [IsScalarTower ℂ R R] [SMulCommClass ℂ R R]
    (c : ℂ) (x y : R) : rcomm x (c • y) = c • rcomm x y := by
  dsimp [rcomm]; rw [mul_smul_comm, smul_mul_assoc, smul_sub]

private theorem rcomm_of_commute {x y : R} (h : Commute x y) : rcomm x y = 0 := sub_eq_zero.mpr h.eq

private theorem rcomm_skew (x y : R) : rcomm x y = -rcomm y x := by dsimp [rcomm]; abel

private theorem rcomm_mul_left_leibniz (a b c : R) :
    rcomm (a * b) c = a * rcomm b c + rcomm a c * b := by dsimp [rcomm]; noncomm_ring

private theorem rcomm_factor_left {a b c : R} (ha : Commute a c) :
    rcomm (a * b) c = a * rcomm b c := by
  rw [rcomm_mul_left_leibniz, rcomm_of_commute ha, zero_mul, add_zero]

private theorem rcomm_factor_right_left {a b c : R} (ha : Commute c a) :
    rcomm c (a * b) = a * rcomm c b := by
  rw [rcomm_skew c (a * b), rcomm_factor_left ha.symm, rcomm_skew b c, mul_neg, neg_neg]

private theorem rcomm_factor_right {a b c : R} (hb : Commute b c) :
    rcomm (a * b) c = rcomm a c * b := by
  rw [rcomm_mul_left_leibniz, rcomm_of_commute hb, mul_zero, zero_add]

private theorem rcomm_factor_right_right {a b c : R} (hb : Commute c b) :
    rcomm c (a * b) = rcomm c a * b := by
  rw [rcomm_skew c (a * b), rcomm_factor_right hb.symm, rcomm_skew a c, neg_mul, neg_neg]

private theorem rcomm_mul_mid {a b₁ b₂ c : R}
    (hab : Commute a b₂) (hac : Commute a c) (hbc : Commute b₁ c) :
    rcomm (a * b₁) (b₂ * c) = a * rcomm b₁ b₂ * c := by
  dsimp [rcomm]
  calc a * b₁ * (b₂ * c) - b₂ * c * (a * b₁)
      = a * b₁ * b₂ * c - b₂ * (c * a) * b₁ := by simp only [mul_assoc]
    _ = a * b₁ * b₂ * c - b₂ * (a * c) * b₁ := by rw [hac.symm.eq]
    _ = a * b₁ * b₂ * c - (b₂ * a) * c * b₁ := by simp only [mul_assoc]
    _ = a * b₁ * b₂ * c - (a * b₂) * c * b₁ := by rw [hab.symm.eq]
    _ = a * b₁ * b₂ * c - a * b₂ * (c * b₁) := by simp only [mul_assoc]
    _ = a * b₁ * b₂ * c - a * b₂ * (b₁ * c) := by rw [hbc.symm.eq]
    _ = a * (b₁ * b₂ - b₂ * b₁) * c := by noncomm_ring

private theorem rcomm_mul_right {a b₁ c b₂ : R}
    (hac : Commute a c) (hab : Commute a b₂) (hbc : Commute b₁ c) :
    rcomm (a * b₁) (c * b₂) = (a * c) * rcomm b₁ b₂ := by
  dsimp [rcomm]
  calc a * b₁ * (c * b₂) - c * b₂ * (a * b₁)
      = a * (b₁ * c) * b₂ - c * (b₂ * a) * b₁ := by simp only [mul_assoc]
    _ = (a * c) * b₁ * b₂ - (c * a) * b₂ * b₁ := by
          rw [hbc.eq, hab.symm.eq]; simp only [mul_assoc]
    _ = (a * c) * (b₁ * b₂ - b₂ * b₁) := by rw [hac.eq]; noncomm_ring

private theorem rcomm_mul_outer {a₁ b c a₂ : R}
    (hac : Commute a₁ c) (hbc : Commute b c) (hba : Commute b a₂) :
    rcomm (a₁ * b) (c * a₂) = c * rcomm a₁ a₂ * b := by
  dsimp [rcomm]
  calc a₁ * b * (c * a₂) - c * a₂ * (a₁ * b)
      = a₁ * (b * c) * a₂ - c * a₂ * a₁ * b := by simp only [mul_assoc]
    _ = (a₁ * c) * (b * a₂) - c * a₂ * a₁ * b := by rw [hbc.eq]; simp only [mul_assoc]
    _ = c * (a₁ * a₂ - a₂ * a₁) * b := by rw [hac.eq, hba.eq]; noncomm_ring

end RComm

section GaudinLax

variable {ι : Type*} [DecidableEq ι]

section LaxDefs

variable [Fintype ι]

/-- Entry $T_{11}(u) = \alpha + \sum_j \frac{2u^2}{u^2 - \varepsilon_j^2} S^z_j$ of the Gaudin
Lax matrix. -/
noncomputable def laxT11 (α : ℂ) (ε : ι → ℂ) (u : ℂ) : MultiSl2UEA ℂ ι :=
  α • 1 + ∑ j : ι, (2 * u ^ 2 / (u ^ 2 - (ε j) ^ 2)) • sl2Z j

/-- Entry $T_{12}(u) = u\beta + \sum_j \frac{2u\varepsilon_j}{u^2 - \varepsilon_j^2} S^+_j$ of the
Gaudin Lax matrix. -/
noncomputable def laxT12 (β : ℂ) (ε : ι → ℂ) (u : ℂ) : MultiSl2UEA ℂ ι :=
  (u * β) • 1 + ∑ j : ι, (2 * u * ε j / (u ^ 2 - (ε j) ^ 2)) • sl2Plus j

/-- Entry $T_{21}(u) = u\beta + \sum_j \frac{2u\varepsilon_j}{u^2 - \varepsilon_j^2} S^-_j$ of the
Gaudin Lax matrix. -/
noncomputable def laxT21 (β : ℂ) (ε : ι → ℂ) (u : ℂ) : MultiSl2UEA ℂ ι :=
  (u * β) • 1 + ∑ j : ι, (2 * u * ε j / (u ^ 2 - (ε j) ^ 2)) • sl2Minus j

/-- Entry $T_{22}(u) = -\alpha - \sum_j \frac{2u^2}{u^2 - \varepsilon_j^2} S^z_j$ of the Gaudin
Lax matrix. -/
noncomputable def laxT22 (α : ℂ) (ε : ι → ℂ) (u : ℂ) : MultiSl2UEA ℂ ι :=
  (-α) • 1 - ∑ j : ι, (2 * u ^ 2 / (u ^ 2 - (ε j) ^ 2)) • sl2Z j

/-- Definitional equality for `GaudinModel.laxT11`. -/
theorem laxT11_def (α : ℂ) (ε : ι → ℂ) (u : ℂ) :
    laxT11 α ε u = α • 1 + ∑ j : ι, (2 * u ^ 2 / (u ^ 2 - (ε j) ^ 2)) • sl2Z j := by rfl

/-- Definitional equality for `GaudinModel.laxT12`. -/
theorem laxT12_def (β : ℂ) (ε : ι → ℂ) (u : ℂ) :
    laxT12 β ε u = (u * β) • 1 + ∑ j : ι, (2 * u * ε j / (u ^ 2 - (ε j) ^ 2)) • sl2Plus j := by
  rfl

/-- Definitional equality for `GaudinModel.laxT21`. -/
theorem laxT21_def (β : ℂ) (ε : ι → ℂ) (u : ℂ) :
    laxT21 β ε u = (u * β) • 1 + ∑ j : ι, (2 * u * ε j / (u ^ 2 - (ε j) ^ 2)) • sl2Minus j := by
  rfl

/-- Definitional equality for `GaudinModel.laxT22`. -/
theorem laxT22_def (α : ℂ) (ε : ι → ℂ) (u : ℂ) :
    laxT22 α ε u = (-α) • 1 - ∑ j : ι, (2 * u ^ 2 / (u ^ 2 - (ε j) ^ 2)) • sl2Z j := by rfl

@[simp] theorem laxT22_eq_neg_laxT11 (α : ℂ) (ε : ι → ℂ) (u : ℂ) :
    laxT22 α ε u = -laxT11 α ε u := by
  simp only [laxT22_def, laxT11_def, neg_add, neg_smul]; abel

/-- The $2 \times 2$ Gaudin Lax matrix
$\mathcal{T}(u) = \begin{pmatrix} T_{11}(u) & T_{21}(u) \\ T_{12}(u) & T_{22}(u) \end{pmatrix}$
over `MultiSl2UEA ℂ ι`. -/
noncomputable def laxMatrix (α β : ℂ) (ε : ι → ℂ) (u : ℂ) :
    Matrix (Fin 2) (Fin 2) (MultiSl2UEA ℂ ι) :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => laxT11 α ε u
    | 0, 1 => laxT21 β ε u
    | 1, 0 => laxT12 β ε u
    | _, _ => laxT22 α ε u

/-- Definitional equality for `GaudinModel.laxMatrix`. -/
theorem laxMatrix_def (α β : ℂ) (ε : ι → ℂ) (u : ℂ) :
    laxMatrix α β ε u = Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 0 => laxT11 α ε u
      | 0, 1 => laxT21 β ε u
      | 1, 0 => laxT12 β ε u
      | _, _ => laxT22 α ε u := by rfl

@[simp] theorem laxMatrix_zero_zero (α β : ℂ) (ε : ι → ℂ) (u : ℂ) :
    laxMatrix α β ε u 0 0 = laxT11 α ε u := by rfl

@[simp] theorem laxMatrix_zero_one (α β : ℂ) (ε : ι → ℂ) (u : ℂ) :
    laxMatrix α β ε u 0 1 = laxT21 β ε u := by rfl

@[simp] theorem laxMatrix_one_zero (α β : ℂ) (ε : ι → ℂ) (u : ℂ) :
    laxMatrix α β ε u 1 0 = laxT12 β ε u := by rfl

@[simp] theorem laxMatrix_one_one (α β : ℂ) (ε : ι → ℂ) (u : ℂ) :
    laxMatrix α β ε u 1 1 = laxT22 α ε u := by rfl

end LaxDefs

private noncomputable def siteLaxGen {A : Type*} [Ring A] [Algebra ℂ A]
    (sz sp sm : A) (u e : ℂ) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => (2 * u ^ 2 / (u ^ 2 - e ^ 2)) • sz
    | 0, 1 => (2 * u * e / (u ^ 2 - e ^ 2)) • sm
    | 1, 0 => (2 * u * e / (u ^ 2 - e ^ 2)) • sp
    | _, _ => -((2 * u ^ 2 / (u ^ 2 - e ^ 2)) • sz)

private theorem siteLaxGen_zero_zero {A : Type*} [Ring A] [Algebra ℂ A] (sz sp sm : A) (u e : ℂ) :
    siteLaxGen sz sp sm u e 0 0 = (2 * u ^ 2 / (u ^ 2 - e ^ 2)) • sz := by rfl

private theorem siteLaxGen_zero_one {A : Type*} [Ring A] [Algebra ℂ A] (sz sp sm : A) (u e : ℂ) :
    siteLaxGen sz sp sm u e 0 1 = (2 * u * e / (u ^ 2 - e ^ 2)) • sm := by rfl

private theorem siteLaxGen_one_zero {A : Type*} [Ring A] [Algebra ℂ A] (sz sp sm : A) (u e : ℂ) :
    siteLaxGen sz sp sm u e 1 0 = (2 * u * e / (u ^ 2 - e ^ 2)) • sp := by rfl

private theorem siteLaxGen_one_one {A : Type*} [Ring A] [Algebra ℂ A] (sz sp sm : A) (u e : ℂ) :
    siteLaxGen sz sp sm u e 1 1 = -((2 * u ^ 2 / (u ^ 2 - e ^ 2)) • sz) := by rfl

private noncomputable def siteLaxMat (ε : ι → ℂ) (u : ℂ) (j : ι) :
    Matrix (Fin 2) (Fin 2) (MultiSl2UEA ℂ ι) :=
  siteLaxGen (sl2Z j) (sl2Plus j) (sl2Minus j) u (ε j)

private theorem laxMatrix_eq_boundary_add_sum [Fintype ι] (α β : ℂ) (ε : ι → ℂ) (u : ℂ) :
    laxMatrix α β ε u =
      (boundaryMat α β u).map (algebraMap ℂ (MultiSl2UEA ℂ ι)) +
        ∑ j : ι, siteLaxMat ε u j := by
  ext a b; rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
  · simp [laxT11_def, siteLaxMat, siteLaxGen_zero_zero, Algebra.algebraMap_eq_smul_one,
      Matrix.sum_apply]
  · simp [laxT21_def, siteLaxMat, siteLaxGen_zero_one, Algebra.algebraMap_eq_smul_one,
      Matrix.sum_apply]
  · simp [laxT12_def, siteLaxMat, siteLaxGen_one_zero, Algebra.algebraMap_eq_smul_one,
      Matrix.sum_apply]
  · simp [laxT11_def, siteLaxMat, siteLaxGen_one_one, Algebra.algebraMap_eq_smul_one,
      sub_eq_add_neg, neg_smul, Matrix.sum_apply]; abel

private theorem siteLaxMat_comm_of_ne (ε : ι → ℂ) (u v : ℂ) {j k : ι} (hjk : j ≠ k)
    (a b c d : Fin 2) : Commute (siteLaxMat ε u j a c) (siteLaxMat ε v k b d) := by
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    rcases fin2_cases c with rfl | rfl <;> rcases fin2_cases d with rfl | rfl <;>
    simp only [siteLaxMat, siteLaxGen_zero_zero, siteLaxGen_zero_one, siteLaxGen_one_zero,
      siteLaxGen_one_one] <;>
    first
    | exact ((commute_sl2Z (K := ℂ) j k).smul_right _).smul_left _
    | exact (((commute_sl2Z (K := ℂ) j k).smul_right _).smul_left _).neg_right
    | exact (((commute_sl2Z (K := ℂ) j k).smul_right _).smul_left _).neg_left
    | exact (((commute_sl2Z (K := ℂ) j k).smul_right _).smul_left _).neg_left.neg_right
    | exact ((commute_sl2Z_sl2Plus_of_ne (K := ℂ) hjk).smul_right _).smul_left _
    | exact (((commute_sl2Z_sl2Plus_of_ne (K := ℂ) hjk).smul_right _).smul_left _).neg_left
    | exact ((commute_sl2Z_sl2Minus_of_ne (K := ℂ) hjk).smul_right _).smul_left _
    | exact (((commute_sl2Z_sl2Minus_of_ne (K := ℂ) hjk).smul_right _).smul_left _).neg_left
    | exact ((commute_sl2Plus_sl2Z_of_ne (K := ℂ) hjk).smul_right _).smul_left _
    | exact (((commute_sl2Plus_sl2Z_of_ne (K := ℂ) hjk).smul_right _).smul_left _).neg_right
    | exact ((commute_sl2Minus_sl2Z_of_ne (K := ℂ) hjk).smul_right _).smul_left _
    | exact (((commute_sl2Minus_sl2Z_of_ne (K := ℂ) hjk).smul_right _).smul_left _).neg_right
    | exact ((commute_sl2Plus (K := ℂ) j k).smul_right _).smul_left _
    | exact ((commute_sl2Minus (K := ℂ) j k).smul_right _).smul_left _
    | exact ((commute_sl2Plus_sl2Minus_of_ne (K := ℂ) hjk).smul_right _).smul_left _
    | exact ((commute_sl2Minus_sl2Plus_of_ne (K := ℂ) hjk).smul_right _).smul_left _

private theorem leg1_mul_leg2_apply {R : Type*} [NonUnitalNonAssocSemiring R]
    (A B : Matrix (Fin 2) (Fin 2) R) (p q : Fin 2 × Fin 2) :
    (leg1 A * leg2 B) p q = A p.1 q.1 * B p.2 q.2 := by
  rw [leg1_mul_apply]; rcases fin2_cases q.1 with h | h <;> simp [h, leg2_apply]

private theorem leg2_mul_leg1_apply {R : Type*} [NonUnitalNonAssocSemiring R]
    (A B : Matrix (Fin 2) (Fin 2) R) (p q : Fin 2 × Fin 2) :
    (leg2 B * leg1 A) p q = B p.2 q.2 * A p.1 q.1 := by
  rw [leg2_mul_apply]; rcases fin2_cases q.2 with h | h <;> simp [h, leg1_apply]

private theorem siteLaxGen_comm_rMatrix {A : Type*} [Ring A] [Algebra ℂ A]
    (sz sp sm : A) (hzp : sz * sp = sp * sz + sp) (hzm : sz * sm = sm * sz - sm)
    (hmp : sm * sp = sp * sm - (2 : ℂ) • sz) {u v e : ℂ}
    (huv : u ^ 2 ≠ v ^ 2) (hu : u ^ 2 ≠ e ^ 2) (hv : v ^ 2 ≠ e ^ 2) :
    (leg1 (siteLaxGen sz sp sm u e) * leg2 (siteLaxGen sz sp sm v e) -
      leg2 (siteLaxGen sz sp sm v e) * leg1 (siteLaxGen sz sp sm u e)) =
    (leg2 (siteLaxGen sz sp sm v e) * (skrypnykRMatrix u v).map (algebraMap ℂ A) -
      (skrypnykRMatrix u v).map (algebraMap ℂ A) * leg2 (siteLaxGen sz sp sm v e)) -
    (leg1 (siteLaxGen sz sp sm u e) * (swapLeg (skrypnykRMatrix v u)).map (algebraMap ℂ A) -
      (swapLeg (skrypnykRMatrix v u)).map (algebraMap ℂ A) * leg1 (siteLaxGen sz sp sm u e)) := by
  have huv' : u ^ 2 - v ^ 2 ≠ 0 := sub_ne_zero.mpr huv
  have hvu' : v ^ 2 - u ^ 2 ≠ 0 := sub_ne_zero.mpr huv.symm
  have hu' : u ^ 2 - e ^ 2 ≠ 0 := sub_ne_zero.mpr hu
  have hv' : v ^ 2 - e ^ 2 ≠ 0 := sub_ne_zero.mpr hv
  rw [swapLeg_skrypnykRMatrix]; ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.sub_apply]; rw [leg1_mul_leg2_apply, leg2_mul_leg1_apply]
  simp only [leg2_mul_apply, mul_leg2_apply, leg1_mul_apply, mul_leg1_apply, Matrix.map_apply,
    Algebra.algebraMap_eq_smul_one, Fin.isValue]
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    rcases fin2_cases c with rfl | rfl <;> rcases fin2_cases d with rfl | rfl <;>
    (simp only [siteLaxGen_zero_zero, siteLaxGen_zero_one, siteLaxGen_one_zero, siteLaxGen_one_one,
      skrypnykRMatrix_apply, Prod.swap_prod_mk, Prod.mk.injEq, Fin.isValue, zero_ne_one,
      one_ne_zero, and_true, and_false, ↓reduceIte, mul_zero, zero_mul, smul_mul_assoc,
      mul_smul_comm, mul_one, one_mul, neg_mul, mul_neg, hzp, hzm, hmp, smul_add, smul_sub,
      smul_smul];
     match_scalars <;> field_simp [huv', hvu', hu', hv'] <;> ring)

omit [DecidableEq ι] in
private theorem matrix_sum_rcomm_eq {A : Type*} [Ring A] [Fintype ι]
    (J_u J_v : Matrix (Fin 2) (Fin 2) A) (R₁₂ R₂₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A)
    (S_u S_v : ι → Matrix (Fin 2) (Fin 2) A)
    (hJ1 : ∀ B, leg1 J_u * leg2 B = leg2 B * leg1 J_u)
    (hJ2 : ∀ B, leg1 B * leg2 J_v = leg2 J_v * leg1 B)
    (hJ_compat : (leg2 J_v * R₁₂ - R₁₂ * leg2 J_v) - (leg1 J_u * R₂₁ - R₂₁ * leg1 J_u) = 0)
    (hcomm : ∀ j k, j ≠ k → leg1 (S_u j) * leg2 (S_v k) = leg2 (S_v k) * leg1 (S_u j))
    (hsite : ∀ j,
      (leg1 (S_u j) * leg2 (S_v j) - leg2 (S_v j) * leg1 (S_u j)) =
      (leg2 (S_v j) * R₁₂ - R₁₂ * leg2 (S_v j)) -
      (leg1 (S_u j) * R₂₁ - R₂₁ * leg1 (S_u j))) :
    (leg1 (J_u + ∑ j, S_u j) * leg2 (J_v + ∑ k, S_v k) -
      leg2 (J_v + ∑ k, S_v k) * leg1 (J_u + ∑ j, S_u j)) =
    (leg2 (J_v + ∑ k, S_v k) * R₁₂ - R₁₂ * leg2 (J_v + ∑ k, S_v k)) -
    (leg1 (J_u + ∑ j, S_u j) * R₂₁ - R₂₁ * leg1 (J_u + ∑ j, S_u j)) := by
  classical
  have h1a : ∀ X Y : Matrix (Fin 2) (Fin 2) A, leg1 (X + Y) = leg1 X + leg1 Y := fun X Y ↦ by
    ext p q; simp only [leg1_apply, Matrix.add_apply]; split_ifs <;> simp
  have h2a : ∀ X Y : Matrix (Fin 2) (Fin 2) A, leg2 (X + Y) = leg2 X + leg2 Y := fun X Y ↦ by
    ext p q; simp only [leg2_apply, Matrix.add_apply]; split_ifs <;> simp
  have h1s : ∀ f : ι → Matrix (Fin 2) (Fin 2) A, leg1 (∑ j, f j) = ∑ j, leg1 (f j) := fun f ↦ by
    ext p q; simp only [leg1_apply, Matrix.sum_apply]; split_ifs <;> simp
  have h2s : ∀ f : ι → Matrix (Fin 2) (Fin 2) A, leg2 (∑ j, f j) = ∑ j, leg2 (f j) := fun f ↦ by
    ext p q; simp only [leg2_apply, Matrix.sum_apply]; split_ifs <;> simp
  rw [h1a, h2a, h1s, h2s]
  have hlhs :
      (leg1 J_u + ∑ j, leg1 (S_u j)) * (leg2 J_v + ∑ k, leg2 (S_v k)) -
      (leg2 J_v + ∑ k, leg2 (S_v k)) * (leg1 J_u + ∑ j, leg1 (S_u j)) =
      ∑ j, (leg1 (S_u j) * leg2 (S_v j) - leg2 (S_v j) * leg1 (S_u j)) := by
    simp only [add_mul, mul_add]
    rw [hJ1 J_v, ← h2s, hJ1 (∑ k, S_v k), h2s, ← h1s, hJ2 (∑ j, S_u j), h1s]
    have hcancel :
        (leg2 J_v * leg1 J_u + leg2 J_v * ∑ j, leg1 (S_u j) +
            ((∑ j, leg2 (S_v j)) * leg1 J_u + (∑ j, leg1 (S_u j)) * ∑ j, leg2 (S_v j))) -
          (leg2 J_v * leg1 J_u + (∑ j, leg2 (S_v j)) * leg1 J_u +
            (leg2 J_v * ∑ j, leg1 (S_u j) + (∑ j, leg2 (S_v j)) * ∑ j, leg1 (S_u j))) =
          (∑ j, leg1 (S_u j)) * (∑ k, leg2 (S_v k)) -
            (∑ k, leg2 (S_v k)) * (∑ j, leg1 (S_u j)) := by abel
    rw [hcancel, Finset.sum_mul_sum, Finset.sum_mul_sum,
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun k j ↦ leg2 (S_v k) * leg1 (S_u j)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_single j (fun k _ hkj ↦ sub_eq_zero.mpr (hcomm j k hkj.symm))
      (fun hj ↦ (hj (Finset.mem_univ _)).elim)
  have hrhs :
      (leg2 J_v + ∑ k, leg2 (S_v k)) * R₁₂ - R₁₂ * (leg2 J_v + ∑ k, leg2 (S_v k)) -
      ((leg1 J_u + ∑ j, leg1 (S_u j)) * R₂₁ - R₂₁ * (leg1 J_u + ∑ j, leg1 (S_u j))) =
      ∑ j, ((leg2 (S_v j) * R₁₂ - R₁₂ * leg2 (S_v j)) -
        (leg1 (S_u j) * R₂₁ - R₂₁ * leg1 (S_u j))) := by
    simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
    have hsplit :
        (leg2 J_v * R₁₂ + ∑ x, leg2 (S_v x) * R₁₂ - (R₁₂ * leg2 J_v + ∑ x, R₁₂ * leg2 (S_v x))) -
          (leg1 J_u * R₂₁ + ∑ x, leg1 (S_u x) * R₂₁ -
            (R₂₁ * leg1 J_u + ∑ x, R₂₁ * leg1 (S_u x))) =
        ((leg2 J_v * R₁₂ - R₁₂ * leg2 J_v) - (leg1 J_u * R₂₁ - R₂₁ * leg1 J_u)) +
          ((∑ x, leg2 (S_v x) * R₁₂ - ∑ x, R₁₂ * leg2 (S_v x)) -
            (∑ x, leg1 (S_u x) * R₂₁ - ∑ x, R₂₁ * leg1 (S_u x))) := by abel
    rw [hsplit, hJ_compat, zero_add]
    simp only [← Finset.sum_sub_distrib]
  rw [hlhs, hrhs]; exact Finset.sum_congr rfl fun j _ ↦ hsite j

/-- **Lax $r$-matrix commutator identity**:
$[\mathcal{T}_1(u), \mathcal{T}_2(v)] = [\mathcal{T}_2(v), r_{12}(u,v)] -
[\mathcal{T}_1(u), r_{21}(v,u)]$ for all $u, v \in \mathbb{C}$ away from $u^2 = v^2$ and
$u^2 = \varepsilon_j^2$, $v^2 = \varepsilon_j^2$. -/
theorem laxMatrix_comm_rMatrix [Fintype ι] (α β : ℂ) (ε : ι → ℂ) {u v : ℂ}
    (huv : u ^ 2 ≠ v ^ 2) (hu : ∀ j, u ^ 2 ≠ (ε j) ^ 2) (hv : ∀ j, v ^ 2 ≠ (ε j) ^ 2) :
    (leg1 (laxMatrix α β ε u) * leg2 (laxMatrix α β ε v) -
      leg2 (laxMatrix α β ε v) * leg1 (laxMatrix α β ε u)) =
    (leg2 (laxMatrix α β ε v) * (skrypnykRMatrix u v).map (algebraMap ℂ (MultiSl2UEA ℂ ι)) -
      (skrypnykRMatrix u v).map (algebraMap ℂ (MultiSl2UEA ℂ ι)) * leg2 (laxMatrix α β ε v)) -
    (leg1 (laxMatrix α β ε u) *
        (swapLeg (skrypnykRMatrix v u)).map (algebraMap ℂ (MultiSl2UEA ℂ ι)) -
      (swapLeg (skrypnykRMatrix v u)).map (algebraMap ℂ (MultiSl2UEA ℂ ι)) *
        leg1 (laxMatrix α β ε u)) := by
  have hJ1 : ∀ B : Matrix (Fin 2) (Fin 2) (MultiSl2UEA ℂ ι),
      leg1 ((boundaryMat α β u).map (algebraMap ℂ (MultiSl2UEA ℂ ι))) * leg2 B =
        leg2 B * leg1 ((boundaryMat α β u).map (algebraMap ℂ (MultiSl2UEA ℂ ι))) := fun B ↦ by
    ext p q; simp only [leg1_mul_leg2_apply, leg2_mul_leg1_apply, Matrix.map_apply]
    exact (Algebra.commute_algebraMap_left _ _).eq
  have hJ2 : ∀ B : Matrix (Fin 2) (Fin 2) (MultiSl2UEA ℂ ι),
      leg1 B * leg2 ((boundaryMat α β v).map (algebraMap ℂ (MultiSl2UEA ℂ ι))) =
        leg2 ((boundaryMat α β v).map (algebraMap ℂ (MultiSl2UEA ℂ ι))) * leg1 B := fun B ↦ by
    ext p q; simp only [leg1_mul_leg2_apply, leg2_mul_leg1_apply, Matrix.map_apply]
    exact (Algebra.commute_algebraMap_left _ _).symm.eq
  have hJ_compat :
      (leg2 ((boundaryMat α β v).map (algebraMap ℂ (MultiSl2UEA ℂ ι))) *
          (skrypnykRMatrix u v).map (algebraMap ℂ (MultiSl2UEA ℂ ι)) -
        (skrypnykRMatrix u v).map (algebraMap ℂ (MultiSl2UEA ℂ ι)) *
          leg2 ((boundaryMat α β v).map (algebraMap ℂ (MultiSl2UEA ℂ ι)))) -
      (leg1 ((boundaryMat α β u).map (algebraMap ℂ (MultiSl2UEA ℂ ι))) *
          (swapLeg (skrypnykRMatrix v u)).map (algebraMap ℂ (MultiSl2UEA ℂ ι)) -
        (swapLeg (skrypnykRMatrix v u)).map (algebraMap ℂ (MultiSl2UEA ℂ ι)) *
          leg1 ((boundaryMat α β u).map (algebraMap ℂ (MultiSl2UEA ℂ ι)))) = 0 := by
    let f := algebraMap ℂ (MultiSl2UEA ℂ ι)
    have h1 : ∀ M, leg1 (M.map f) = (leg1 M).map f := fun M ↦ by
      ext p q; simp only [leg1_apply, Matrix.map_apply]; split_ifs <;> simp
    have h2 : ∀ M, leg2 (M.map f) = (leg2 M).map f := fun M ↦ by
      ext p q; simp only [leg2_apply, Matrix.map_apply]; split_ifs <;> simp
    have hmul : ∀ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        A.map f * B.map f = (A * B).map f := fun A B ↦ by
      ext p q; simp [Matrix.mul_apply, map_sum]
    have hsub : ∀ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        A.map f - B.map f = (A - B).map f := fun A B ↦ by
      ext p q; simp
    change (leg2 ((boundaryMat α β v).map f) * (skrypnykRMatrix u v).map f -
        (skrypnykRMatrix u v).map f * leg2 ((boundaryMat α β v).map f)) -
      (leg1 ((boundaryMat α β u).map f) * (swapLeg (skrypnykRMatrix v u)).map f -
        (swapLeg (skrypnykRMatrix v u)).map f * leg1 ((boundaryMat α β u).map f)) = 0
    rw [h2, h1, hmul, hmul, hmul, hmul, hsub, hsub, hsub, boundaryMat_comm_rMatrix α β huv]
    ext p q; simp
  have hcomm : ∀ j k : ι, j ≠ k →
      leg1 (siteLaxMat ε u j) * leg2 (siteLaxMat ε v k) =
        leg2 (siteLaxMat ε v k) * leg1 (siteLaxMat ε u j) := fun j k hjk ↦ by
    ext p q; simp only [leg1_mul_leg2_apply, leg2_mul_leg1_apply]
    exact (siteLaxMat_comm_of_ne ε u v hjk p.1 p.2 q.1 q.2).eq
  rw [laxMatrix_eq_boundary_add_sum α β ε u, laxMatrix_eq_boundary_add_sum α β ε v]
  exact matrix_sum_rcomm_eq _ _ _ _ (siteLaxMat ε u) (siteLaxMat ε v) hJ1 hJ2 hJ_compat hcomm
    (fun j ↦ siteLaxGen_comm_rMatrix (sl2Z j) (sl2Plus j) (sl2Minus j)
      (sl2Z_mul_sl2Plus_self j) (sl2Z_mul_sl2Minus_self j) (sl2Minus_mul_sl2Plus_self j)
      huv (hu j) (hv j))

/-- The algebraic Gaudin transfer matrix
$t(u) = \mathrm{tr}\,\mathcal{T}(u)^2 = \sum_{a,b} \mathcal{T}_{ab}(u)\mathcal{T}_{ba}(u)
\in U(\mathfrak{sl}_2^{\oplus \iota})$. -/
noncomputable def transferMatrix [Fintype ι] (α β : ℂ) (ε : ι → ℂ) (u : ℂ) : MultiSl2UEA ℂ ι :=
  ∑ a : Fin 2, ∑ b : Fin 2, laxMatrix α β ε u a b * laxMatrix α β ε u b a

/-- Definitional equality for `GaudinModel.transferMatrix`. -/
theorem transferMatrix_def [Fintype ι] (α β : ℂ) (ε : ι → ℂ) (u : ℂ) :
    transferMatrix α β ε u =
      ∑ a : Fin 2, ∑ b : Fin 2, laxMatrix α β ε u a b * laxMatrix α β ε u b a := by rfl

/-- Explicit expansion of `GaudinModel.transferMatrix` in terms of the Lax entries. -/
theorem transferMatrix_eq [Fintype ι] (α β : ℂ) (ε : ι → ℂ) (u : ℂ) :
    transferMatrix α β ε u =
      laxT11 α ε u ^ 2 + laxT12 β ε u * laxT21 β ε u +
        laxT21 β ε u * laxT12 β ε u + laxT22 α ε u ^ 2 := by
  simp only [transferMatrix_def, Fin.sum_univ_two, Fin.isValue,
    laxMatrix_zero_zero, laxMatrix_zero_one, laxMatrix_one_zero, laxMatrix_one_one, sq]; abel

/-- Two-site Gaudin interaction operator $\theta_{jk}$. -/
noncomputable def gaudinTheta (ε : ι → ℂ) (j k : ι) : MultiSl2UEA ℂ ι :=
  (4 * (ε j) ^ 2 / ((ε j) ^ 2 - (ε k) ^ 2)) • (sl2Z j * sl2Z k) +
    (2 * ε j * ε k / ((ε j) ^ 2 - (ε k) ^ 2)) • (sl2Plus j * sl2Minus k + sl2Minus j * sl2Plus k)

/-- Definitional equality for `GaudinModel.gaudinTheta`. -/
theorem gaudinTheta_def (ε : ι → ℂ) (j k : ι) :
    gaudinTheta ε j k =
      (4 * (ε j) ^ 2 / ((ε j) ^ 2 - (ε k) ^ 2)) • (sl2Z j * sl2Z k) +
        (2 * ε j * ε k / ((ε j) ^ 2 - (ε k) ^ 2)) •
          (sl2Plus j * sl2Minus k + sl2Minus j * sl2Plus k) := by rfl

/-- The $j$-th Gaudin Hamiltonian
$\mathcal{T}_j = 2(S^z_j)^2 + 2\alpha S^z_j + \beta\varepsilon_j(S^+_j + S^-_j) +
\sum_{k \neq j} \theta_{jk}$. -/
noncomputable def gaudinOp [Fintype ι] (α β : ℂ) (ε : ι → ℂ) (j : ι) : MultiSl2UEA ℂ ι :=
  2 * (sl2Z j) ^ 2 + (2 * α) • sl2Z j + (β * ε j) • (sl2Plus j + sl2Minus j) +
    ∑ k ∈ Finset.univ.erase j, gaudinTheta ε j k

/-- Definitional equality for `GaudinModel.gaudinOp`. -/
theorem gaudinOp_def [Fintype ι] (α β : ℂ) (ε : ι → ℂ) (j : ι) :
    gaudinOp α β ε j =
      2 * (sl2Z j) ^ 2 + (2 * α) • sl2Z j + (β * ε j) • (sl2Plus j + sl2Minus j) +
        ∑ k ∈ Finset.univ.erase j, gaudinTheta ε j k := by rfl

private theorem sum_smul_mul_sum_smul [Fintype ι] (a b : ι → ℂ) (A B : ι → MultiSl2UEA ℂ ι) :
    (∑ j : ι, a j • A j) * (∑ k : ι, b k • B k) =
      (∑ j : ι, (a j * b j) • (A j * B j)) +
        ∑ j : ι, ∑ k ∈ Finset.univ.erase j, (a j * b k) • (A j * B k) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  congr 1
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_mul_assoc, mul_smul_comm, smul_smul]

private theorem sum_erase_swap [Fintype ι] {M : Type*} [AddCommMonoid M] (f : ι → ι → M) :
    (∑ j : ι, ∑ k ∈ Finset.univ.erase j, f j k) =
      ∑ j : ι, ∑ k ∈ Finset.univ.erase j, f k j := by
  have h1 : ∀ g : ι → ι → M, (∑ j : ι, ∑ k ∈ Finset.univ.erase j, g j k) =
      ∑ j : ι, ∑ k : ι, if k ≠ j then g j k else 0 := fun g ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.filter_ne' Finset.univ j, Finset.sum_filter]
  rw [h1 f, h1 (fun j k ↦ f k j), Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    by_cases h : j = k <;> simp [h, eq_comm]

private theorem two_smul_sum_erase [Fintype ι] {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : ι → ι → M) :
    (2 : ℂ) • (∑ j : ι, ∑ k ∈ Finset.univ.erase j, f j k) =
      ∑ j : ι, ∑ k ∈ Finset.univ.erase j, (f j k + f k j) := by
  rw [two_smul ℂ]; nth_rw 2 [sum_erase_swap f]; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_add_distrib.symm

/-- **Partial-fraction expansion of the algebraic transfer matrix**: when
$\varepsilon_j^2 \neq \varepsilon_k^2$ for all $j \neq k$ and $u^2 \neq \varepsilon_j^2$ for all
$j$, $t(u)$ decomposes into a scalar term, local Casimir operators, and the Gaudin Hamiltonians
$\mathcal{T}_j$. -/
theorem transferMatrix_eq_sum_gaudinOp [Fintype ι] (α β : ℂ) (ε : ι → ℂ) {u : ℂ}
    (hε : ∀ j k, j ≠ k → (ε j) ^ 2 ≠ (ε k) ^ 2) (hu : ∀ j, u ^ 2 ≠ (ε j) ^ 2) :
    transferMatrix α β ε u =
      (2 * α ^ 2 + 2 * u ^ 2 * β ^ 2) • (1 : MultiSl2UEA ℂ ι) +
        ∑ j : ι, (4 * u ^ 2 * (ε j) ^ 2 / (u ^ 2 - (ε j) ^ 2) ^ 2) • casimir j +
        ∑ j : ι, (4 * u ^ 2 / (u ^ 2 - (ε j) ^ 2)) • gaudinOp α β ε j := by
  have hu' : ∀ j, u ^ 2 - (ε j) ^ 2 ≠ 0 := fun j ↦ sub_ne_zero.mpr (hu j)
  set cz : ι → ℂ := fun j ↦ 2 * u ^ 2 / (u ^ 2 - (ε j) ^ 2)
  set cp : ι → ℂ := fun j ↦ 2 * u * ε j / (u ^ 2 - (ε j) ^ 2)
  have h2 : ∀ X : MultiSl2UEA ℂ ι, 2 * X = (2 : ℂ) • X := fun X ↦ by rw [two_mul, two_smul]
  have hT11_sq :
      laxT11 α ε u ^ 2 + laxT22 α ε u ^ 2 =
        (2 * α ^ 2) • (1 : MultiSl2UEA ℂ ι) + ∑ j, (8 * α * u ^ 2 / (u ^ 2 - (ε j) ^ 2)) • sl2Z j +
          ∑ j, (2 * cz j ^ 2) • (sl2Z j) ^ 2 +
          ∑ j, ∑ k ∈ Finset.univ.erase j, (2 * cz j * cz k) • (sl2Z j * sl2Z k) := by
    rw [laxT22_eq_neg_laxT11, neg_sq, ← two_mul, laxT11_def, sq]
    simp only [add_mul, mul_add]
    rw [sum_smul_mul_sum_smul]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, Finset.mul_sum, h2,
      smul_add, smul_smul, Finset.smul_sum]
    have hconst : (2 * (α * α)) • (1 : MultiSl2UEA ℂ ι) = (2 * α ^ 2) • 1 := by rw [sq]
    have hlin : (∑ x : ι, (2 * (α * cz x)) • sl2Z (K := ℂ) x) +
        (∑ x : ι, (2 * (cz x * α)) • sl2Z x) =
        ∑ j : ι, (8 * α * u ^ 2 / (u ^ 2 - (ε j) ^ 2)) • sl2Z j := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_smul]; congr 1; dsimp [cz]; field_simp [hu' j]; ring
    have hqd : (∑ x : ι, (2 * (cz x * cz x)) • (sl2Z (K := ℂ) x * sl2Z x)) =
        ∑ j : ι, (2 * cz j ^ 2) • (sl2Z j) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [sq, sq]
    have hqo : (∑ x : ι, ∑ k ∈ Finset.univ.erase x,
        (2 * (cz x * cz k)) • (sl2Z (K := ℂ) x * sl2Z k)) =
        ∑ j : ι, ∑ k ∈ Finset.univ.erase j, (2 * cz j * cz k) • (sl2Z j * sl2Z k) :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc]
    rw [hconst, ← hqo, ← hqd, ← hlin]; abel
  have hT12_T21 :
      laxT12 β ε u * laxT21 β ε u + laxT21 β ε u * laxT12 β ε u =
        (2 * u ^ 2 * β ^ 2) • (1 : MultiSl2UEA ℂ ι) +
          ∑ j, (4 * u ^ 2 * β * ε j / (u ^ 2 - (ε j) ^ 2)) • (sl2Plus j + sl2Minus j) +
          ∑ j, (cp j ^ 2) • (sl2Plus j * sl2Minus j + sl2Minus j * sl2Plus j) +
          ∑ j, ∑ k ∈ Finset.univ.erase j,
            (cp j * cp k) • (sl2Plus j * sl2Minus k + sl2Minus j * sl2Plus k) := by
    rw [laxT12_def, laxT21_def]
    simp only [add_mul, mul_add]
    rw [sum_smul_mul_sum_smul, sum_smul_mul_sum_smul]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, Finset.mul_sum, Finset.smul_sum,
      smul_smul]
    have hconst : (u * β * (u * β)) • (1 : MultiSl2UEA ℂ ι) + (u * β * (u * β)) • 1 =
        (2 * u ^ 2 * β ^ 2) • 1 := by
      rw [← add_smul]; exact congrArg (· • (1 : MultiSl2UEA ℂ ι)) (by ring)
    have hlin : (∑ x : ι, (u * β * cp x) • sl2Minus (K := ℂ) x) +
        (∑ x : ι, (cp x * (u * β)) • sl2Plus x) +
        ((∑ x : ι, (u * β * cp x) • sl2Plus x) + (∑ x : ι, (cp x * (u * β)) • sl2Minus x)) =
        ∑ j : ι, (4 * u ^ 2 * β * ε j / (u ^ 2 - (ε j) ^ 2)) • (sl2Plus j + sl2Minus j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc : u * β * cp j + cp j * (u * β) = 4 * u ^ 2 * β * ε j / (u ^ 2 - (ε j) ^ 2) := by
        dsimp [cp]; field_simp [hu' j]; ring
      rw [smul_add, ← hc]; simp only [add_smul]; abel
    have hqd : (∑ j, (cp j * cp j) • (sl2Plus (K := ℂ) j * sl2Minus j)) +
        (∑ j, (cp j * cp j) • (sl2Minus j * sl2Plus j)) =
        ∑ j, (cp j ^ 2) • (sl2Plus j * sl2Minus j + sl2Minus j * sl2Plus j) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [sq, ← smul_add]
    have hqo : (∑ j, ∑ k ∈ Finset.univ.erase j, (cp j * cp k) •
          (sl2Plus (K := ℂ) j * sl2Minus k)) +
        (∑ j, ∑ k ∈ Finset.univ.erase j, (cp j * cp k) • (sl2Minus j * sl2Plus k)) =
        ∑ j, ∑ k ∈ Finset.univ.erase j,
          (cp j * cp k) • (sl2Plus j * sl2Minus k + sl2Minus j * sl2Plus k) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ (smul_add _ _ _).symm
    rw [← hconst, ← hlin, ← hqd, ← hqo]; abel
  have hdiag_match :
      (∑ j : ι, (8 * α * u ^ 2 / (u ^ 2 - (ε j) ^ 2)) • sl2Z (K := ℂ) j) +
        (∑ j : ι, (2 * cz j ^ 2) • (sl2Z (K := ℂ) j) ^ 2) +
        ((∑ j : ι, (4 * u ^ 2 * β * ε j / (u ^ 2 - (ε j) ^ 2)) • (sl2Plus j + sl2Minus j)) +
          (∑ j : ι, (cp j ^ 2) • (sl2Plus j * sl2Minus j + sl2Minus j * sl2Plus j))) =
        (∑ j : ι, (4 * u ^ 2 * (ε j) ^ 2 / (u ^ 2 - (ε j) ^ 2) ^ 2) • casimir j) +
          ∑ j : ι, (4 * u ^ 2 / (u ^ 2 - (ε j) ^ 2)) •
            (2 * (sl2Z j) ^ 2 + (2 * α) • sl2Z j + (β * ε j) • (sl2Plus j + sl2Minus j)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcas : sl2Plus (K := ℂ) j * sl2Minus j + sl2Minus j * sl2Plus j =
        casimir j - 2 * (sl2Z j) ^ 2 := by
      rw [casimir_def]; abel
    rw [hcas, h2 ((sl2Z j) ^ 2)]
    simp only [smul_sub, smul_add, smul_smul]
    have hc1 : cp j ^ 2 = 4 * u ^ 2 * (ε j) ^ 2 / (u ^ 2 - (ε j) ^ 2) ^ 2 := by
      dsimp [cp]; field_simp [hu' j]; ring
    have hc2 : 2 * cz j ^ 2 - cp j ^ 2 * 2 = 4 * u ^ 2 / (u ^ 2 - (ε j) ^ 2) * 2 := by
      dsimp [cz, cp]; field_simp [hu' j]; ring
    have hc3 : 8 * α * u ^ 2 / (u ^ 2 - (ε j) ^ 2) = 4 * u ^ 2 / (u ^ 2 - (ε j) ^ 2) * (2 * α) := by
      field_simp [hu' j]; ring
    have hc4 : 4 * u ^ 2 * β * ε j / (u ^ 2 - (ε j) ^ 2) =
        4 * u ^ 2 / (u ^ 2 - (ε j) ^ 2) * (β * ε j) := by field_simp [hu' j]
    rw [← hc2, sub_smul, hc1, hc3, hc4]; abel
  have hoff_match :
      (∑ j : ι, ∑ k ∈ Finset.univ.erase j, (2 * cz j * cz k) • (sl2Z (K := ℂ) j * sl2Z k)) +
        (∑ j : ι, ∑ k ∈ Finset.univ.erase j,
          (cp j * cp k) • (sl2Plus j * sl2Minus k + sl2Minus j * sl2Plus k)) =
        ∑ j : ι, (4 * u ^ 2 / (u ^ 2 - (ε j) ^ 2)) •
          ∑ k ∈ Finset.univ.erase j, gaudinTheta ε j k := by
    apply smul_right_injective (MultiSl2UEA ℂ ι) (two_ne_zero : (2 : ℂ) ≠ 0)
    dsimp only; rw [smul_add, two_smul_sum_erase, two_smul_sum_erase]
    have hrhs_push : (2 : ℂ) • (∑ j : ι, (4 * u ^ 2 / (u ^ 2 - (ε j) ^ 2)) •
          ∑ k ∈ Finset.univ.erase j, gaudinTheta ε j k) =
        (2 : ℂ) • (∑ j : ι, ∑ k ∈ Finset.univ.erase j,
          (4 * u ^ 2 / (u ^ 2 - (ε j) ^ 2)) • gaudinTheta ε j k) := by
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ Finset.smul_sum
    rw [hrhs_push, two_smul_sum_erase, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
    have hεjk : (ε j) ^ 2 - (ε k) ^ 2 ≠ 0 := sub_ne_zero.mpr (hε j k hjk)
    have hεkj : (ε k) ^ 2 - (ε j) ^ 2 ≠ 0 := sub_ne_zero.mpr (hε k j hjk.symm)
    simp only [gaudinTheta_def]
    rw [(commute_sl2Z k j).eq, (commute_sl2Plus_sl2Minus_of_ne hjk.symm).eq,
      (commute_sl2Minus_sl2Plus_of_ne hjk.symm).eq, add_comm (sl2Minus j * sl2Plus k)]
    simp only [smul_add, smul_smul, ← add_smul]
    have hcz : 2 * cz j * cz k + 2 * cz k * cz j =
        4 * u ^ 2 / (u ^ 2 - (ε j) ^ 2) * (4 * (ε j) ^ 2 / ((ε j) ^ 2 - (ε k) ^ 2)) +
          4 * u ^ 2 / (u ^ 2 - (ε k) ^ 2) * (4 * (ε k) ^ 2 / ((ε k) ^ 2 - (ε j) ^ 2)) := by
      dsimp [cz]; field_simp [hu' j, hu' k, hεjk, hεkj]; ring
    have hcp : cp j * cp k + cp k * cp j =
        4 * u ^ 2 / (u ^ 2 - (ε j) ^ 2) * (2 * ε j * ε k / ((ε j) ^ 2 - (ε k) ^ 2)) +
          4 * u ^ 2 / (u ^ 2 - (ε k) ^ 2) * (2 * ε k * ε j / ((ε k) ^ 2 - (ε j) ^ 2)) := by
      dsimp [cp]; field_simp [hu' j, hu' k, hεjk, hεkj]; ring
    have hcp1 :
        (cp j * cp k) • (sl2Plus (K := ℂ) j * sl2Minus k) +
          (cp k * cp j) • (sl2Plus j * sl2Minus k) =
        (4 * u ^ 2 / (u ^ 2 - (ε j) ^ 2) * (2 * ε j * ε k / ((ε j) ^ 2 - (ε k) ^ 2))) •
            (sl2Plus j * sl2Minus k) +
          (4 * u ^ 2 / (u ^ 2 - (ε k) ^ 2) * (2 * ε k * ε j / ((ε k) ^ 2 - (ε j) ^ 2))) •
            (sl2Plus j * sl2Minus k) := by
      rw [← add_smul, hcp, add_smul]
    have hcp2 :
        (cp j * cp k) • (sl2Minus (K := ℂ) j * sl2Plus k) +
          (cp k * cp j) • (sl2Minus j * sl2Plus k) =
        (4 * u ^ 2 / (u ^ 2 - (ε j) ^ 2) * (2 * ε j * ε k / ((ε j) ^ 2 - (ε k) ^ 2))) •
            (sl2Minus j * sl2Plus k) +
          (4 * u ^ 2 / (u ^ 2 - (ε k) ^ 2) * (2 * ε k * ε j / ((ε k) ^ 2 - (ε j) ^ 2))) •
            (sl2Minus j * sl2Plus k) := by
      rw [← add_smul, hcp, add_smul]
    have hsum_cp :
        (cp j * cp k) • (sl2Plus (K := ℂ) j * sl2Minus k) +
            (cp j * cp k) • (sl2Minus j * sl2Plus k) +
          ((cp k * cp j) • (sl2Plus j * sl2Minus k) +
            (cp k * cp j) • (sl2Minus j * sl2Plus k)) =
        (4 * u ^ 2 / (u ^ 2 - (ε j) ^ 2) * (2 * ε j * ε k / ((ε j) ^ 2 - (ε k) ^ 2))) •
            (sl2Plus j * sl2Minus k) +
          (4 * u ^ 2 / (u ^ 2 - (ε j) ^ 2) * (2 * ε j * ε k / ((ε j) ^ 2 - (ε k) ^ 2))) •
            (sl2Minus j * sl2Plus k) +
          ((4 * u ^ 2 / (u ^ 2 - (ε k) ^ 2) * (2 * ε k * ε j / ((ε k) ^ 2 - (ε j) ^ 2))) •
              (sl2Plus j * sl2Minus k) +
            (4 * u ^ 2 / (u ^ 2 - (ε k) ^ 2) * (2 * ε k * ε j / ((ε k) ^ 2 - (ε j) ^ 2))) •
              (sl2Minus j * sl2Plus k)) := by
      calc
        _ = ((cp j * cp k) • (sl2Plus (K := ℂ) j * sl2Minus k) +
              (cp k * cp j) • (sl2Plus j * sl2Minus k)) +
            ((cp j * cp k) • (sl2Minus j * sl2Plus k) +
              (cp k * cp j) • (sl2Minus j * sl2Plus k)) := by abel
        _ = _ := by rw [hcp1, hcp2]; abel
    have hsplit :
        (2 * cz j * cz k + 2 * cz k * cz j) • (sl2Z (K := ℂ) j * sl2Z k) +
            ((cp j * cp k) • (sl2Plus j * sl2Minus k) +
              (cp j * cp k) • (sl2Minus j * sl2Plus k) +
            ((cp k * cp j) • (sl2Plus j * sl2Minus k) +
              (cp k * cp j) • (sl2Minus j * sl2Plus k))) =
          ((4 * u ^ 2 / (u ^ 2 - (ε j) ^ 2) * (4 * (ε j) ^ 2 / ((ε j) ^ 2 - (ε k) ^ 2))) •
              (sl2Z j * sl2Z k) +
            ((4 * u ^ 2 / (u ^ 2 - (ε j) ^ 2) * (2 * ε j * ε k / ((ε j) ^ 2 - (ε k) ^ 2))) •
                (sl2Plus j * sl2Minus k) +
              (4 * u ^ 2 / (u ^ 2 - (ε j) ^ 2) * (2 * ε j * ε k / ((ε j) ^ 2 - (ε k) ^ 2))) •
                (sl2Minus j * sl2Plus k))) +
          ((4 * u ^ 2 / (u ^ 2 - (ε k) ^ 2) * (4 * (ε k) ^ 2 / ((ε k) ^ 2 - (ε j) ^ 2))) •
              (sl2Z j * sl2Z k) +
            ((4 * u ^ 2 / (u ^ 2 - (ε k) ^ 2) * (2 * ε k * ε j / ((ε k) ^ 2 - (ε j) ^ 2))) •
                (sl2Plus j * sl2Minus k) +
              (4 * u ^ 2 / (u ^ 2 - (ε k) ^ 2) * (2 * ε k * ε j / ((ε k) ^ 2 - (ε j) ^ 2))) •
                (sl2Minus j * sl2Plus k))) := by
      rw [hcz, add_smul, hsum_cp]; abel
    exact hsplit
  have htr : transferMatrix α β ε u =
      (laxT11 α ε u ^ 2 + laxT22 α ε u ^ 2) +
        (laxT12 β ε u * laxT21 β ε u + laxT21 β ε u * laxT12 β ε u) := by
    rw [transferMatrix_eq]; abel
  rw [htr, hT11_sq, hT12_T21]
  have hgaudin_split : (∑ j : ι, (4 * u ^ 2 / (u ^ 2 - (ε j) ^ 2)) • gaudinOp α β ε j) =
      (∑ j : ι, (4 * u ^ 2 / (u ^ 2 - (ε j) ^ 2)) •
        (2 * (sl2Z j) ^ 2 + (2 * α) • sl2Z j + (β * ε j) • (sl2Plus j + sl2Minus j))) +
      ∑ j : ι, (4 * u ^ 2 / (u ^ 2 - (ε j) ^ 2)) •
        ∑ k ∈ Finset.univ.erase j, gaudinTheta ε j k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [gaudinOp_def, smul_add]
  calc
    _ = ((2 * α ^ 2) • (1 : MultiSl2UEA ℂ ι) + (2 * u ^ 2 * β ^ 2) • 1) +
          ((∑ j, (8 * α * u ^ 2 / (u ^ 2 - (ε j) ^ 2)) • sl2Z j +
              ∑ j, (2 * cz j ^ 2) • (sl2Z j) ^ 2) +
            (∑ j, (4 * u ^ 2 * β * ε j / (u ^ 2 - (ε j) ^ 2)) • (sl2Plus j + sl2Minus j) +
              ∑ j, cp j ^ 2 • (sl2Plus j * sl2Minus j + sl2Minus j * sl2Plus j))) +
          ((∑ j, ∑ k ∈ Finset.univ.erase j, (2 * cz j * cz k) • (sl2Z j * sl2Z k)) +
            ∑ j, ∑ k ∈ Finset.univ.erase j,
              (cp j * cp k) • (sl2Plus j * sl2Minus k + sl2Minus j * sl2Plus k)) := by abel
    _ = _ := by rw [← add_smul, hdiag_match, hoff_match, hgaudin_split]; abel

private noncomputable def siteDiag (α β : ℂ) (ε : ι → ℂ) (j : ι) : MultiSl2UEA ℂ ι :=
  2 * (sl2Z j) ^ 2 + (2 * α) • sl2Z j + (β * ε j) • (sl2Plus j + sl2Minus j)

private theorem commute_gaudinTheta_of_commute (ε : ι → ℂ) {k l : ι}
    {X : MultiSl2UEA ℂ ι} (h1 : Commute X (sl2Z k)) (h2 : Commute X (sl2Z l))
    (h3 : Commute X (sl2Plus k)) (h4 : Commute X (sl2Plus l))
    (h5 : Commute X (sl2Minus k)) (h6 : Commute X (sl2Minus l)) :
    Commute X (gaudinTheta ε k l) := by
  rw [gaudinTheta_def]
  exact ((h1.mul_right h2).smul_right _).add_right
    (((h3.mul_right h6).add_right (h5.mul_right h4)).smul_right _)

private theorem commute_siteDiag_theta_of_ne (α β : ℂ) (ε : ι → ℂ) {j k l : ι}
    (hjk : j ≠ k) (hjl : j ≠ l) :
    Commute (siteDiag α β ε j) (gaudinTheta ε k l) := by
  have hz := commute_gaudinTheta_of_commute ε (commute_sl2Z j k) (commute_sl2Z j l)
    (commute_sl2Z_sl2Plus_of_ne hjk) (commute_sl2Z_sl2Plus_of_ne hjl)
    (commute_sl2Z_sl2Minus_of_ne hjk) (commute_sl2Z_sl2Minus_of_ne hjl)
  have hp := commute_gaudinTheta_of_commute ε (commute_sl2Plus_sl2Z_of_ne hjk)
    (commute_sl2Plus_sl2Z_of_ne hjl) (commute_sl2Plus j k) (commute_sl2Plus j l)
    (commute_sl2Plus_sl2Minus_of_ne hjk) (commute_sl2Plus_sl2Minus_of_ne hjl)
  have hm := commute_gaudinTheta_of_commute ε (commute_sl2Minus_sl2Z_of_ne hjk)
    (commute_sl2Minus_sl2Z_of_ne hjl) (commute_sl2Minus_sl2Plus_of_ne hjk)
    (commute_sl2Minus_sl2Plus_of_ne hjl) (commute_sl2Minus j k) (commute_sl2Minus j l)
  rw [siteDiag, two_mul ((sl2Z j) ^ 2)]
  exact (((hz.pow_left 2).add_left (hz.pow_left 2)).add_left
    (hz.smul_left _)).add_left ((hp.add_left hm).smul_left _)

private theorem commute_theta_of_disjoint (ε : ι → ℂ) {j l k m : ι}
    (hjk : j ≠ k) (hjm : j ≠ m) (hlk : l ≠ k) (hlm : l ≠ m) :
    Commute (gaudinTheta ε j l) (gaudinTheta ε k m) := by
  have hc_z : ∀ a : ι, a ≠ k → a ≠ m → Commute (sl2Z a) (gaudinTheta ε k m) :=
    fun a hak ham ↦ commute_gaudinTheta_of_commute ε (commute_sl2Z a k) (commute_sl2Z a m)
      (commute_sl2Z_sl2Plus_of_ne hak) (commute_sl2Z_sl2Plus_of_ne ham)
      (commute_sl2Z_sl2Minus_of_ne hak) (commute_sl2Z_sl2Minus_of_ne ham)
  have hc_p : ∀ a : ι, a ≠ k → a ≠ m → Commute (sl2Plus a) (gaudinTheta ε k m) :=
    fun a hak ham ↦ commute_gaudinTheta_of_commute ε (commute_sl2Plus_sl2Z_of_ne hak)
      (commute_sl2Plus_sl2Z_of_ne ham) (commute_sl2Plus a k) (commute_sl2Plus a m)
      (commute_sl2Plus_sl2Minus_of_ne hak) (commute_sl2Plus_sl2Minus_of_ne ham)
  have hc_m : ∀ a : ι, a ≠ k → a ≠ m → Commute (sl2Minus a) (gaudinTheta ε k m) :=
    fun a hak ham ↦ commute_gaudinTheta_of_commute ε (commute_sl2Minus_sl2Z_of_ne hak)
      (commute_sl2Minus_sl2Z_of_ne ham) (commute_sl2Minus_sl2Plus_of_ne hak)
      (commute_sl2Minus_sl2Plus_of_ne ham) (commute_sl2Minus a k) (commute_sl2Minus a m)
  rw [gaudinTheta_def]
  exact (((hc_z j hjk hjm).mul_left (hc_z l hlk hlm)).smul_left _).add_left
    ((((hc_p j hjk hjm).mul_left (hc_m l hlk hlm)).add_left
      ((hc_m j hjk hjm).mul_left (hc_p l hlk hlm))).smul_left _)

private theorem commute_siteDiag_left (α β : ℂ) (ε : ι → ℂ) {j : ι} {Y : MultiSl2UEA ℂ ι}
    (hz : Commute (sl2Z j) Y) (hp : Commute (sl2Plus j) Y) (hm : Commute (sl2Minus j) Y) :
    Commute (siteDiag α β ε j) Y := by
  rw [siteDiag, two_mul ((sl2Z j) ^ 2)]
  exact (((hz.pow_left 2).add_left (hz.pow_left 2)).add_left (hz.smul_left (2 * α))).add_left
    ((hp.add_left hm).smul_left (β * ε j))

private theorem commute_siteDiag_of_ne (α β : ℂ) (ε : ι → ℂ) {j k : ι} (hjk : j ≠ k) :
    Commute (siteDiag α β ε j) (siteDiag α β ε k) :=
  commute_siteDiag_left α β ε
    (commute_siteDiag_left α β ε (commute_sl2Z k j)
      (commute_sl2Plus_sl2Z_of_ne hjk.symm) (commute_sl2Minus_sl2Z_of_ne hjk.symm)).symm
    (commute_siteDiag_left α β ε (commute_sl2Z_sl2Plus_of_ne hjk.symm)
      (commute_sl2Plus k j) (commute_sl2Minus_sl2Plus_of_ne hjk.symm)).symm
    (commute_siteDiag_left α β ε (commute_sl2Z_sl2Minus_of_ne hjk.symm)
      (commute_sl2Plus_sl2Minus_of_ne hjk.symm) (commute_sl2Minus k j)).symm

private theorem rcomm_sl2Z_sl2Plus {a : ι} : rcomm (sl2Z (K := ℂ) a) (sl2Plus a) = sl2Plus a := by
  have h := sl2Z_mul_sl2Plus_sub (K := ℂ) a a; simp only [↓reduceIte] at h; exact h

private theorem rcomm_sl2Z_sl2Minus {a : ι} :
    rcomm (sl2Z (K := ℂ) a) (sl2Minus a) = -sl2Minus a := by
  have h := sl2Z_mul_sl2Minus_sub (K := ℂ) a a; simp only [↓reduceIte] at h; exact h

private theorem rcomm_sl2Plus_sl2Minus {a : ι} :
    rcomm (sl2Plus (K := ℂ) a) (sl2Minus a) = (2 : ℂ) • sl2Z a := by
  have h := sl2Plus_mul_sl2Minus_sub (K := ℂ) a a
  simp only [↓reduceIte, ← Nat.cast_smul_eq_nsmul ℂ 2, Nat.cast_ofNat] at h; exact h

private theorem commute_siteDiag_add_theta (α β : ℂ) (ε : ι → ℂ) {j k : ι}
    (hjk : j ≠ k) (hε : (ε j) ^ 2 ≠ (ε k) ^ 2) :
    Commute (siteDiag α β ε j + gaudinTheta ε j k)
      (siteDiag α β ε k + gaudinTheta ε k j) := by
  rw [← rcomm_eq_zero_iff]
  have hεjk : (ε j) ^ 2 - (ε k) ^ 2 ≠ 0 := sub_ne_zero.mpr hε
  have hεkj : (ε k) ^ 2 - (ε j) ^ 2 ≠ 0 := sub_ne_zero.mpr hε.symm
  set ajk := 4 * (ε j) ^ 2 / ((ε j) ^ 2 - (ε k) ^ 2)
  set akj := 4 * (ε k) ^ 2 / ((ε k) ^ 2 - (ε j) ^ 2)
  set b := 2 * ε j * ε k / ((ε j) ^ 2 - (ε k) ^ 2)
  set X : MultiSl2UEA ℂ ι := sl2Z j * sl2Z k
  set Y : MultiSl2UEA ℂ ι := sl2Plus j * sl2Minus k + sl2Minus j * sl2Plus k
  set Pj : MultiSl2UEA ℂ ι := sl2Plus j + sl2Minus j
  set Pk : MultiSl2UEA ℂ ι := sl2Plus k + sl2Minus k
  set Mj : MultiSl2UEA ℂ ι := sl2Plus j - sl2Minus j
  set Mk : MultiSl2UEA ℂ ι := sl2Plus k - sl2Minus k
  have hth_kj : gaudinTheta ε k j = akj • X - b • Y := by
    have hb : 2 * ε k * ε j / ((ε k) ^ 2 - (ε j) ^ 2) = -b := by
      dsimp [b]; field_simp [hεjk, hεkj]; ring
    rw [gaudinTheta_def, (commute_sl2Z (K := ℂ) k j).eq,
      (commute_sl2Plus_sl2Minus_of_ne (K := ℂ) hjk.symm).eq,
      (commute_sl2Minus_sl2Plus_of_ne (K := ℂ) hjk.symm).eq, add_comm (sl2Minus j * sl2Plus k), hb,
      neg_smul]; dsimp [akj, X, Y]; abel
  have h_z_X_j : Commute (sl2Z j) X := (Commute.refl _).mul_right (commute_sl2Z (K := ℂ) j k)
  have h_X_z_k : Commute X (sl2Z k) := (commute_sl2Z (K := ℂ) j k).mul_left (Commute.refl _)
  have h_P_X : rcomm Pj X = -(Mj * sl2Z k) := by
    dsimp [Pj, X, Mj]; rw [rcomm_add_left,
      rcomm_factor_right_right (commute_sl2Plus_sl2Z_of_ne (K := ℂ) hjk),
      rcomm_factor_right_right (commute_sl2Minus_sl2Z_of_ne (K := ℂ) hjk), rcomm_skew (sl2Plus j),
      rcomm_skew (sl2Minus j), rcomm_sl2Z_sl2Plus, rcomm_sl2Z_sl2Minus]; noncomm_ring
  have h_X_P : rcomm X Pk = sl2Z j * Mk := by
    dsimp [Pk, X, Mk]; rw [rcomm_add_right,
      rcomm_factor_left (commute_sl2Z_sl2Plus_of_ne (K := ℂ) hjk),
      rcomm_factor_left (commute_sl2Z_sl2Minus_of_ne (K := ℂ) hjk), rcomm_sl2Z_sl2Plus,
      rcomm_sl2Z_sl2Minus]; noncomm_ring
  have h_z_Y_j : rcomm (sl2Z j) Y = sl2Plus j * sl2Minus k - sl2Minus j * sl2Plus k := by
    dsimp [Y]; rw [rcomm_add_right,
      rcomm_factor_right_right (commute_sl2Z_sl2Minus_of_ne (K := ℂ) hjk),
      rcomm_factor_right_right (commute_sl2Z_sl2Plus_of_ne (K := ℂ) hjk), rcomm_sl2Z_sl2Plus,
      rcomm_sl2Z_sl2Minus]; noncomm_ring
  have h_z_Y_k : rcomm (sl2Z k) Y = -(sl2Plus j * sl2Minus k - sl2Minus j * sl2Plus k) := by
    dsimp [Y]; rw [rcomm_add_right,
      rcomm_factor_right_left (commute_sl2Z_sl2Plus_of_ne (K := ℂ) hjk.symm),
      rcomm_factor_right_left (commute_sl2Z_sl2Minus_of_ne (K := ℂ) hjk.symm), rcomm_sl2Z_sl2Minus,
      rcomm_sl2Z_sl2Plus]; noncomm_ring
  have h_z_Y : rcomm (sl2Z j) Y - rcomm Y (sl2Z k) = 0 := by
    rw [rcomm_skew Y (sl2Z k), h_z_Y_j, h_z_Y_k]; abel
  have h_P_Y : rcomm Pj Y = (2 : ℂ) • (sl2Z j * Mk) := by
    dsimp [Pj, Y, Mk]; rw [rcomm_add_left, rcomm_add_right, rcomm_add_right,
      rcomm_factor_right_right (commute_sl2Plus_sl2Minus_of_ne (K := ℂ) hjk),
      rcomm_factor_right_right (commute_sl2Plus (K := ℂ) j k),
      rcomm_factor_right_right (commute_sl2Minus (K := ℂ) j k),
      rcomm_factor_right_right (commute_sl2Minus_sl2Plus_of_ne (K := ℂ) hjk),
      rcomm_of_commute (Commute.refl _), rcomm_of_commute (Commute.refl _),
      rcomm_sl2Plus_sl2Minus, rcomm_skew (sl2Minus j), rcomm_sl2Plus_sl2Minus]
    simp only [mul_sub, smul_mul_assoc, neg_mul, zero_mul, smul_sub]; module
  have h_Y_P : rcomm Y Pk = -((2 : ℂ) • (Mj * sl2Z k)) := by
    dsimp [Pk, Y, Mj]; rw [rcomm_add_left, rcomm_add_right, rcomm_add_right,
      rcomm_factor_left (commute_sl2Plus (K := ℂ) j k),
      rcomm_factor_left (commute_sl2Plus_sl2Minus_of_ne (K := ℂ) hjk),
      rcomm_factor_left (commute_sl2Minus_sl2Plus_of_ne (K := ℂ) hjk),
      rcomm_factor_left (commute_sl2Minus (K := ℂ) j k),
      rcomm_of_commute (Commute.refl _), rcomm_of_commute (Commute.refl _),
      rcomm_skew (sl2Minus k), rcomm_sl2Plus_sl2Minus]
    simp only [sub_mul, mul_smul_comm, mul_neg, mul_zero, smul_sub]; module
  have h_quad :
      rcomm (2 * (sl2Z j) ^ 2) Y - rcomm Y (2 * (sl2Z k) ^ 2) + (4 : ℂ) • rcomm X Y = 0 := by
    set W : MultiSl2UEA ℂ ι := sl2Plus j * sl2Minus k - sl2Minus j * sl2Plus k
    have h2 : ∀ Z : MultiSl2UEA ℂ ι, 2 * Z = (2 : ℂ) • Z := fun Z ↦ by rw [two_mul, two_smul]
    have h4 : ∀ Z : MultiSl2UEA ℂ ι, (4 : ℂ) • Z = (2 : ℂ) • ((2 : ℂ) • Z) := fun Z ↦ by
      rw [smul_smul]; congr 1; norm_num
    have hWj : rcomm W (sl2Z j) = -Y := by
      rw [rcomm_skew W (sl2Z j)]
      dsimp [W, Y]; rw [rcomm_sub_right,
        rcomm_factor_right_right (commute_sl2Z_sl2Minus_of_ne (K := ℂ) hjk),
        rcomm_factor_right_right (commute_sl2Z_sl2Plus_of_ne (K := ℂ) hjk), rcomm_sl2Z_sl2Plus,
        rcomm_sl2Z_sl2Minus]; noncomm_ring
    have hWk : rcomm W (sl2Z k) = Y := by
      rw [rcomm_skew W (sl2Z k)]
      dsimp [W, Y]; rw [rcomm_sub_right,
        rcomm_factor_right_left (commute_sl2Z_sl2Plus_of_ne (K := ℂ) hjk.symm),
        rcomm_factor_right_left (commute_sl2Z_sl2Minus_of_ne (K := ℂ) hjk.symm),
        rcomm_sl2Z_sl2Minus, rcomm_sl2Z_sl2Plus]; noncomm_ring
    have hXY : rcomm X Y = -(sl2Z j * W) + W * sl2Z k := by
      dsimp [X]; rw [rcomm_mul_left_leibniz, h_z_Y_j, h_z_Y_k]; noncomm_ring
    rw [h2, h2, h4, rcomm_smul_left, rcomm_smul_right, rcomm_skew Y ((sl2Z k) ^ 2),
      sq, sq, rcomm_mul_left_leibniz (sl2Z j), rcomm_mul_left_leibniz (sl2Z k),
      h_z_Y_j, h_z_Y_k, hXY]
    have hcancel : (sl2Z j * W + W * sl2Z j) - -(sl2Z k * -W + -W * sl2Z k) +
        (2 : ℂ) • (-(sl2Z j * W) + W * sl2Z k) = rcomm W (sl2Z j) + rcomm W (sl2Z k) := by
      dsimp [rcomm]; simp only [mul_neg, neg_mul, smul_add, smul_neg]; module
    rw [← smul_sub, ← smul_add, hcancel, hWj, hWk, neg_add_cancel, smul_zero]
  have htheta : rcomm (ajk • X + b • Y) (akj • X - b • Y) = -((4 * b) • rcomm X Y) := by
    rw [rcomm_add_left, rcomm_sub_right, rcomm_sub_right,
      rcomm_smul_left, rcomm_smul_right, rcomm_of_commute (Commute.refl _), smul_zero, smul_zero,
      rcomm_smul_left, rcomm_smul_right, rcomm_smul_left, rcomm_smul_right, rcomm_skew Y X,
      rcomm_smul_left, rcomm_smul_right, rcomm_of_commute (Commute.refl _)]
    have ha : ajk + akj = 4 := by dsimp [ajk, akj]; field_simp [hεjk, hεkj]; ring
    simp only [smul_neg, smul_zero, smul_smul, zero_sub, sub_zero]
    have hcomb : -((ajk * b) • rcomm X Y) + -((b * akj) • rcomm X Y) =
        -((ajk + akj) * b) • rcomm X Y := by
      rw [mul_comm b akj]; simp only [← neg_smul, ← add_smul, neg_add, add_mul]
    rw [hcomb, ha, neg_smul]
  change rcomm (siteDiag α β ε j + (ajk • X + b • Y)) (siteDiag α β ε k + gaudinTheta ε k j) = 0
  rw [hth_kj, rcomm_add_left, rcomm_add_right, rcomm_add_right,
    rcomm_of_commute (commute_siteDiag_of_ne α β ε hjk), zero_add, htheta]
  have h1 :
      rcomm (siteDiag α β ε j) (akj • X - b • Y) + rcomm (ajk • X + b • Y) (siteDiag α β ε k) =
      b • (-(rcomm (2 * (sl2Z j) ^ 2) Y - rcomm Y (2 * (sl2Z k) ^ 2))) +
        (2 * α * b) • (-(rcomm (sl2Z j) Y - rcomm Y (sl2Z k))) +
        (-(β * ε j * akj + 2 * (b * (β * ε k)))) • (Mj * sl2Z k) +
        (-2 * (β * ε j * b) + ajk * (β * ε k)) • (sl2Z j * Mk) := by
    have h2 : ∀ Z : MultiSl2UEA ℂ ι, 2 * Z = (2 : ℂ) • Z := fun Z ↦ by rw [two_mul, two_smul]
    dsimp [siteDiag]
    rw [h2 ((sl2Z j) ^ 2), h2 ((sl2Z k) ^ 2),
      rcomm_add_left, rcomm_add_left, rcomm_add_right, rcomm_add_right,
      rcomm_sub_right, rcomm_sub_right, rcomm_sub_right,
      rcomm_add_left, rcomm_add_left, rcomm_add_left]
    simp only [rcomm_smul_left, rcomm_smul_right]
    rw [rcomm_of_commute (h_z_X_j.pow_left 2), rcomm_of_commute h_z_X_j, h_P_X, h_P_Y,
      rcomm_of_commute (h_X_z_k.pow_right 2), rcomm_of_commute h_X_z_k, h_X_P, h_Y_P]
    dsimp [Mj, Mk]
    simp only [sub_mul, mul_sub, smul_sub, neg_mul, neg_sub]; module
  have hβ1 : -(β * ε j * akj + 2 * (b * (β * ε k))) = 0 := by
    dsimp [akj, b]; field_simp [hεjk, hεkj]; ring
  have hβ2 : -2 * (β * ε j * b) + ajk * (β * ε k) = 0 := by
    dsimp [ajk, b]; field_simp [hεjk, hεkj]; ring
  rw [← add_assoc, h1, h_z_Y, neg_zero, smul_zero, hβ1, hβ2, zero_smul, zero_smul,
    add_zero, add_zero, add_zero]
  have hfinal :
      b • (-(rcomm (2 * (sl2Z j) ^ 2) Y - rcomm Y (2 * (sl2Z k) ^ 2))) + -((4 * b) • rcomm X Y) =
        -(b • (rcomm (2 * (sl2Z j) ^ 2) Y - rcomm Y (2 * (sl2Z k) ^ 2) + (4 : ℂ) • rcomm X Y)) := by
    rw [smul_add, smul_neg, smul_smul, neg_add, mul_comm 4 b]
  rw [hfinal, h_quad, smul_zero, neg_zero]

private theorem rcomm_Y_Y_mid {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    rcomm (sl2Plus (K := ℂ) a * sl2Minus b + sl2Minus a * sl2Plus b)
      (sl2Plus b * sl2Minus c + sl2Minus b * sl2Plus c) =
      -((2 : ℂ) • (sl2Plus a * sl2Z b * sl2Minus c - sl2Minus a * sl2Z b * sl2Plus c)) := by
  rw [rcomm_add_left, rcomm_add_right, rcomm_add_right,
    rcomm_mul_mid (commute_sl2Plus a b) (commute_sl2Plus_sl2Minus_of_ne hac)
      (commute_sl2Minus b c),
    rcomm_mul_mid (commute_sl2Plus_sl2Minus_of_ne hab) (commute_sl2Plus a c)
      (commute_sl2Minus_sl2Plus_of_ne hbc),
    rcomm_mul_mid (commute_sl2Minus_sl2Plus_of_ne hab) (commute_sl2Minus a c)
      (commute_sl2Plus_sl2Minus_of_ne hbc),
    rcomm_mul_mid (commute_sl2Minus a b) (commute_sl2Minus_sl2Plus_of_ne hac)
      (commute_sl2Plus b c),
    rcomm_of_commute (Commute.refl _), rcomm_of_commute (Commute.refl _),
    rcomm_skew (sl2Minus b), rcomm_sl2Plus_sl2Minus]
  simp only [mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul, mul_zero, zero_mul,
    mul_assoc, smul_sub, neg_sub]; module

private theorem rcomm_Y_Y_right {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    rcomm (sl2Plus (K := ℂ) a * sl2Minus c + sl2Minus a * sl2Plus c)
      (sl2Plus b * sl2Minus c + sl2Minus b * sl2Plus c) =
      -((2 : ℂ) • ((sl2Plus a * sl2Minus b - sl2Minus a * sl2Plus b) * sl2Z c)) := by
  rw [rcomm_add_left, rcomm_add_right, rcomm_add_right,
    rcomm_mul_right (commute_sl2Plus a b) (commute_sl2Plus_sl2Minus_of_ne hac)
      (commute_sl2Minus_sl2Plus_of_ne hbc.symm),
    rcomm_mul_right (commute_sl2Plus_sl2Minus_of_ne hab) (commute_sl2Plus a c)
      (commute_sl2Minus c b),
    rcomm_mul_right (commute_sl2Minus_sl2Plus_of_ne hab) (commute_sl2Minus a c)
      (commute_sl2Plus c b),
    rcomm_mul_right (commute_sl2Minus a b) (commute_sl2Minus_sl2Plus_of_ne hac)
      (commute_sl2Plus_sl2Minus_of_ne hbc.symm),
    rcomm_of_commute (Commute.refl _), rcomm_of_commute (Commute.refl _),
    rcomm_skew (sl2Minus c), rcomm_sl2Plus_sl2Minus]
  simp only [sub_mul, mul_smul_comm, mul_neg, mul_zero, mul_assoc, smul_sub, neg_sub]; module

private theorem theta_cybe (ε : ι → ℂ) {j k l : ι}
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hεjk : (ε j) ^ 2 ≠ (ε k) ^ 2) (hεjl : (ε j) ^ 2 ≠ (ε l) ^ 2)
    (hεkl : (ε k) ^ 2 ≠ (ε l) ^ 2) :
    rcomm (gaudinTheta ε j k) (gaudinTheta ε k l) +
      rcomm (gaudinTheta ε j l) (gaudinTheta ε k j) +
      rcomm (gaudinTheta ε j l) (gaudinTheta ε k l) = 0 := by
  have hεjk' : (ε j) ^ 2 - (ε k) ^ 2 ≠ 0 := sub_ne_zero.mpr hεjk
  have hεkj' : (ε k) ^ 2 - (ε j) ^ 2 ≠ 0 := sub_ne_zero.mpr hεjk.symm
  have hεjl' : (ε j) ^ 2 - (ε l) ^ 2 ≠ 0 := sub_ne_zero.mpr hεjl
  have hεkl' : (ε k) ^ 2 - (ε l) ^ 2 ≠ 0 := sub_ne_zero.mpr hεkl
  set ajk := 4 * (ε j) ^ 2 / ((ε j) ^ 2 - (ε k) ^ 2)
  set bjk := 2 * ε j * ε k / ((ε j) ^ 2 - (ε k) ^ 2)
  set akl := 4 * (ε k) ^ 2 / ((ε k) ^ 2 - (ε l) ^ 2)
  set bkl := 2 * ε k * ε l / ((ε k) ^ 2 - (ε l) ^ 2)
  set ajl := 4 * (ε j) ^ 2 / ((ε j) ^ 2 - (ε l) ^ 2)
  set bjl := 2 * ε j * ε l / ((ε j) ^ 2 - (ε l) ^ 2)
  set akj := 4 * (ε k) ^ 2 / ((ε k) ^ 2 - (ε j) ^ 2)
  set bkj := 2 * ε k * ε j / ((ε k) ^ 2 - (ε j) ^ 2)
  set O₁ : MultiSl2UEA ℂ ι := sl2Z j * (sl2Plus k * sl2Minus l - sl2Minus k * sl2Plus l)
  set O₂ : MultiSl2UEA ℂ ι := (sl2Plus j * sl2Minus k - sl2Minus j * sl2Plus k) * sl2Z l
  set O₃ : MultiSl2UEA ℂ ι := sl2Plus j * sl2Z k * sl2Minus l - sl2Minus j * sl2Z k * sl2Plus l
  have h1 : rcomm (sl2Z j * sl2Z k) (sl2Plus k * sl2Minus l + sl2Minus k * sl2Plus l) = O₁ := by
    rw [rcomm_add_right,
      rcomm_mul_mid (commute_sl2Z_sl2Plus_of_ne hjk) (commute_sl2Z_sl2Minus_of_ne hjl)
        (commute_sl2Z_sl2Minus_of_ne hkl),
      rcomm_mul_mid (commute_sl2Z_sl2Minus_of_ne hjk) (commute_sl2Z_sl2Plus_of_ne hjl)
        (commute_sl2Z_sl2Plus_of_ne hkl), rcomm_sl2Z_sl2Plus, rcomm_sl2Z_sl2Minus]
    dsimp [O₁]; noncomm_ring
  have h2 : rcomm (sl2Plus j * sl2Minus k + sl2Minus j * sl2Plus k) (sl2Z k * sl2Z l) = O₂ := by
    rw [rcomm_add_left,
      rcomm_mul_mid (commute_sl2Plus_sl2Z_of_ne hjk) (commute_sl2Plus_sl2Z_of_ne hjl)
        (commute_sl2Minus_sl2Z_of_ne hkl),
      rcomm_mul_mid (commute_sl2Minus_sl2Z_of_ne hjk) (commute_sl2Minus_sl2Z_of_ne hjl)
        (commute_sl2Plus_sl2Z_of_ne hkl),
      rcomm_skew (sl2Minus k), rcomm_skew (sl2Plus k), rcomm_sl2Z_sl2Plus, rcomm_sl2Z_sl2Minus]
    dsimp [O₂]; noncomm_ring
  have h4 : rcomm (sl2Z j * sl2Z l) (sl2Plus k * sl2Minus j + sl2Minus k * sl2Plus j) = O₂ := by
    rw [rcomm_add_right,
      rcomm_mul_outer (commute_sl2Z_sl2Plus_of_ne hjk) (commute_sl2Z_sl2Plus_of_ne hkl.symm)
        (commute_sl2Z_sl2Minus_of_ne hjl.symm),
      rcomm_mul_outer (commute_sl2Z_sl2Minus_of_ne hjk) (commute_sl2Z_sl2Minus_of_ne hkl.symm)
        (commute_sl2Z_sl2Plus_of_ne hjl.symm), rcomm_sl2Z_sl2Plus, rcomm_sl2Z_sl2Minus]
    simp only [mul_neg, neg_mul]
    rw [(commute_sl2Plus_sl2Minus_of_ne (K := ℂ) hjk.symm).eq,
      (commute_sl2Minus_sl2Plus_of_ne (K := ℂ) hjk.symm).eq]
    dsimp [O₂]; noncomm_ring
  have h5 : rcomm (sl2Plus j * sl2Minus l + sl2Minus j * sl2Plus l) (sl2Z k * sl2Z j) = -O₃ := by
    rw [rcomm_add_left,
      rcomm_mul_outer (commute_sl2Plus_sl2Z_of_ne hjk) (commute_sl2Minus_sl2Z_of_ne hkl.symm)
        (commute_sl2Minus_sl2Z_of_ne hjl.symm),
      rcomm_mul_outer (commute_sl2Minus_sl2Z_of_ne hjk) (commute_sl2Plus_sl2Z_of_ne hkl.symm)
        (commute_sl2Plus_sl2Z_of_ne hjl.symm),
      rcomm_skew (sl2Plus j), rcomm_skew (sl2Minus j), rcomm_sl2Z_sl2Plus, rcomm_sl2Z_sl2Minus]
    have ha : sl2Z (K := ℂ) k * sl2Plus j * sl2Minus l = sl2Plus j * sl2Z k * sl2Minus l := by
      rw [(commute_sl2Z_sl2Plus_of_ne (K := ℂ) hjk.symm).eq]
    have hb : sl2Z (K := ℂ) k * sl2Minus j * sl2Plus l = sl2Minus j * sl2Z k * sl2Plus l := by
      rw [(commute_sl2Z_sl2Minus_of_ne (K := ℂ) hjk.symm).eq]
    dsimp [O₃]; simp only [neg_neg, neg_mul, mul_neg, ha, hb]; abel
  have h6 : rcomm (sl2Plus j * sl2Minus l + sl2Minus j * sl2Plus l)
      (sl2Plus k * sl2Minus j + sl2Minus k * sl2Plus j) = (2 : ℂ) • O₁ := by
    rw [rcomm_skew, rcomm_Y_Y_mid hjk.symm hkl hjl, neg_neg]
    have ha : sl2Plus (K := ℂ) k * sl2Z j * sl2Minus l = sl2Z j * (sl2Plus k * sl2Minus l) := by
      rw [(commute_sl2Plus_sl2Z_of_ne (K := ℂ) hjk.symm).eq, mul_assoc]
    have hb : sl2Minus (K := ℂ) k * sl2Z j * sl2Plus l = sl2Z j * (sl2Minus k * sl2Plus l) := by
      rw [(commute_sl2Minus_sl2Z_of_ne (K := ℂ) hjk.symm).eq, mul_assoc]
    dsimp [O₁]; rw [ha, hb, mul_sub]
  have h7 : rcomm (sl2Z j * sl2Z l) (sl2Plus k * sl2Minus l + sl2Minus k * sl2Plus l) = -O₁ := by
    rw [rcomm_add_right,
      rcomm_mul_right (commute_sl2Z_sl2Plus_of_ne hjk) (commute_sl2Z_sl2Minus_of_ne hjl)
        (commute_sl2Z_sl2Plus_of_ne hkl.symm),
      rcomm_mul_right (commute_sl2Z_sl2Minus_of_ne hjk) (commute_sl2Z_sl2Plus_of_ne hjl)
        (commute_sl2Z_sl2Minus_of_ne hkl.symm), rcomm_sl2Z_sl2Plus, rcomm_sl2Z_sl2Minus]
    dsimp [O₁]; noncomm_ring
  have h8 : rcomm (sl2Plus j * sl2Minus l + sl2Minus j * sl2Plus l) (sl2Z k * sl2Z l) = O₃ := by
    rw [rcomm_add_left,
      rcomm_mul_right (commute_sl2Plus_sl2Z_of_ne hjk) (commute_sl2Plus_sl2Z_of_ne hjl)
        (commute_sl2Minus_sl2Z_of_ne hkl.symm),
      rcomm_mul_right (commute_sl2Minus_sl2Z_of_ne hjk) (commute_sl2Minus_sl2Z_of_ne hjl)
        (commute_sl2Plus_sl2Z_of_ne hkl.symm),
      rcomm_skew (sl2Minus l), rcomm_skew (sl2Plus l), rcomm_sl2Z_sl2Plus, rcomm_sl2Z_sl2Minus]
    dsimp [O₃]; simp only [mul_neg, neg_neg]; abel
  have hexp : ∀ (a₁ b₁ a₂ b₂ : ℂ) (x₁ y₁ x₂ y₂ : MultiSl2UEA ℂ ι), Commute x₁ x₂ →
      rcomm (a₁ • x₁ + b₁ • y₁) (a₂ • x₂ + b₂ • y₂) =
        (a₁ * b₂) • rcomm x₁ y₂ + (b₁ * a₂) • rcomm y₁ x₂ + (b₁ * b₂) • rcomm y₁ y₂ := by
    intro a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hx
    rw [rcomm_add_left, rcomm_add_right, rcomm_add_right,
      rcomm_smul_left, rcomm_smul_right, rcomm_of_commute hx,
      rcomm_smul_left, rcomm_smul_right, rcomm_smul_left, rcomm_smul_right,
      rcomm_smul_left, rcomm_smul_right]
    simp only [smul_zero, zero_add, smul_smul, add_assoc]
  rw [gaudinTheta_def, gaudinTheta_def, gaudinTheta_def, gaudinTheta_def,
    hexp ajk bjk akl bkl _ _ _ _ ((commute_sl2Z j k).mul_right (commute_sl2Z j l)
      |>.mul_left ((commute_sl2Z k k).mul_right (commute_sl2Z k l))),
    hexp ajl bjl akj bkj _ _ _ _ ((commute_sl2Z j k).mul_right (commute_sl2Z j j)
      |>.mul_left ((commute_sl2Z l k).mul_right (commute_sl2Z l j))),
    hexp ajl bjl akl bkl _ _ _ _ ((commute_sl2Z j k).mul_right (commute_sl2Z j l)
      |>.mul_left ((commute_sl2Z l k).mul_right (commute_sl2Z l l))),
    h1, h2, rcomm_Y_Y_mid hjk hjl hkl, h4, h5, h6, h7, h8, rcomm_Y_Y_right hjk hjl hkl]
  have hc1 : ajk * bkl + bjl * bkj * 2 + -(ajl * bkl) = 0 := by
    dsimp [ajk, bkl, bjl, bkj, ajl]; field_simp [hεjk', hεkj', hεjl', hεkl']; ring
  have hc2 : bjk * akl + ajl * bkj + -(bjl * bkl * 2) = 0 := by
    dsimp [bjk, akl, ajl, bkj, bjl, bkl]; field_simp [hεjk', hεkj', hεjl', hεkl']; ring
  have hc3 : -(bjk * bkl * 2) + -(bjl * akj) + bjl * akl = 0 := by
    dsimp [bjk, bkl, bjl, akj, akl]; field_simp [hεjk', hεkj', hεjl', hεkl']; ring
  calc
    (ajk * bkl) • O₁ + (bjk * akl) • O₂ + (bjk * bkl) • -((2 : ℂ) • O₃) +
        ((ajl * bkj) • O₂ + (bjl * akj) • -O₃ + (bjl * bkj) • (2 : ℂ) • O₁) +
        ((ajl * bkl) • -O₁ + (bjl * akl) • O₃ + (bjl * bkl) • -((2 : ℂ) • O₂))
      = (ajk * bkl + bjl * bkj * 2 + -(ajl * bkl)) • O₁ +
          (bjk * akl + ajl * bkj + -(bjl * bkl * 2)) • O₂ +
          (-(bjk * bkl * 2) + -(bjl * akj) + bjl * akl) • O₃ := by module
    _ = 0 := by rw [hc1, hc2, hc3]; simp only [zero_smul, add_zero]

/-- **Mutual commutativity of Gaudin Hamiltonians**: whenever $\varepsilon_a^2 \neq \varepsilon_b^2$
for all $a \neq b$, the Gaudin Hamiltonians $\mathcal{T}_j$ commute pairwise. -/
theorem commute_gaudinOp [Fintype ι] (α β : ℂ) (ε : ι → ℂ)
    (hε : ∀ a b, a ≠ b → (ε a) ^ 2 ≠ (ε b) ^ 2) (j k : ι) :
    Commute (gaudinOp α β ε j) (gaudinOp α β ε k) := by
  by_cases hjk : j = k
  · subst hjk; exact Commute.refl _
  · rw [← rcomm_eq_zero_iff]
    set S := (Finset.univ.erase j).erase k
    have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ _⟩
    have hj_mem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ _⟩
    have hTj : gaudinOp α β ε j =
        (siteDiag α β ε j + gaudinTheta ε j k) + ∑ l ∈ S, gaudinTheta ε j l := by
      rw [gaudinOp_def, ← Finset.add_sum_erase _ _ hk_mem]
      change siteDiag α β ε j + (gaudinTheta ε j k + ∑ l ∈ S, gaudinTheta ε j l) = _; abel
    have hTk : gaudinOp α β ε k =
        (siteDiag α β ε k + gaudinTheta ε k j) + ∑ l ∈ S, gaudinTheta ε k l := by
      rw [gaudinOp_def, ← Finset.add_sum_erase _ _ hj_mem, Finset.erase_right_comm]
      change siteDiag α β ε k + (gaudinTheta ε k j + ∑ l ∈ S, gaudinTheta ε k l) = _; abel
    have rcomm_sum_l : ∀ (s : Finset ι) (f : ι → MultiSl2UEA ℂ ι) (y : MultiSl2UEA ℂ ι),
        rcomm (∑ x ∈ s, f x) y = ∑ x ∈ s, rcomm (f x) y := fun s f y ↦ by
      dsimp [rcomm]; rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    have rcomm_sum_r : ∀ (x : MultiSl2UEA ℂ ι) (s : Finset ι) (g : ι → MultiSl2UEA ℂ ι),
        rcomm x (∑ y ∈ s, g y) = ∑ y ∈ s, rcomm x (g y) := fun x s g ↦ by
      dsimp [rcomm]; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
    rw [hTj, hTk, rcomm_add_left, rcomm_add_right,
      rcomm_of_commute (commute_siteDiag_add_theta α β ε hjk (hε j k hjk)), zero_add,
      rcomm_add_right]
    simp only [rcomm_sum_l, rcomm_sum_r]
    have hdiag :
        (∑ x ∈ S, ∑ y ∈ S, rcomm (gaudinTheta ε j x) (gaudinTheta ε k y)) =
          ∑ l ∈ S, rcomm (gaudinTheta ε j l) (gaudinTheta ε k l) :=
      Finset.sum_congr rfl fun l hl ↦
        Finset.sum_eq_single l (fun m hm hml ↦ rcomm_of_commute (commute_theta_of_disjoint ε
          hjk (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1.symm
          (Finset.mem_erase.mp hl).1 hml.symm)) (fun h ↦ (h hl).elim)
    rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
    have hlj : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    rw [rcomm_add_left, rcomm_add_right,
      rcomm_of_commute (commute_siteDiag_theta_of_ne α β ε hjk hlj.symm),
      rcomm_of_commute (commute_siteDiag_theta_of_ne α β ε (Ne.symm hjk) hlk.symm).symm,
      zero_add, zero_add, ← add_assoc]
    exact theta_cybe ε hjk hlj.symm hlk.symm (hε j k hjk) (hε j l hlj.symm) (hε k l hlk.symm)

/-- **Global sum identity for Gaudin Hamiltonians**: when $\varepsilon_j^2 \neq \varepsilon_k^2$
for all $j \neq k$, $\sum_j \mathcal{T}_j = 2(\sum_j S^z_j)^2 +
\sum_j (2\alpha S^z_j + \beta\varepsilon_j(S^+_j + S^-_j))$. -/
theorem sum_gaudinOp [Fintype ι] (α β : ℂ) (ε : ι → ℂ)
    (hε : ∀ j k, j ≠ k → (ε j) ^ 2 ≠ (ε k) ^ 2) :
    ∑ j : ι, gaudinOp α β ε j =
      2 * (∑ j : ι, sl2Z j) ^ 2 +
        ∑ j : ι, ((2 * α) • sl2Z j + (β * ε j) • (sl2Plus j + sl2Minus j)) := by
  have htheta_sum :
      (∑ j : ι, ∑ k ∈ Finset.univ.erase j, gaudinTheta ε j k) =
        ∑ j : ι, ∑ k ∈ Finset.univ.erase j, (2 : ℂ) • (sl2Z j * sl2Z k) := by
    apply smul_right_injective (MultiSl2UEA ℂ ι) (two_ne_zero : (2 : ℂ) ≠ 0)
    dsimp only; rw [two_smul_sum_erase, two_smul_sum_erase]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
    have hεjk : (ε j) ^ 2 - (ε k) ^ 2 ≠ 0 := sub_ne_zero.mpr (hε j k hjk)
    have hεkj : (ε k) ^ 2 - (ε j) ^ 2 ≠ 0 := sub_ne_zero.mpr (hε k j hjk.symm)
    simp only [gaudinTheta_def]
    rw [(commute_sl2Z k j).eq, (commute_sl2Plus_sl2Minus_of_ne hjk.symm).eq,
      (commute_sl2Minus_sl2Plus_of_ne hjk.symm).eq, add_comm (sl2Minus j * sl2Plus k)]
    have hc1 : 4 * (ε j) ^ 2 / ((ε j) ^ 2 - (ε k) ^ 2) +
        4 * (ε k) ^ 2 / ((ε k) ^ 2 - (ε j) ^ 2) = 2 + 2 := by field_simp [hεjk, hεkj]; ring
    have hc2 : 2 * ε j * ε k / ((ε j) ^ 2 - (ε k) ^ 2) +
        2 * ε k * ε j / ((ε k) ^ 2 - (ε j) ^ 2) = 0 := by field_simp [hεjk, hεkj]; ring
    set Zjk : MultiSl2UEA ℂ ι := sl2Z j * sl2Z k
    set Yjk : MultiSl2UEA ℂ ι := sl2Plus j * sl2Minus k + sl2Minus j * sl2Plus k
    calc
      (4 * (ε j) ^ 2 / ((ε j) ^ 2 - (ε k) ^ 2)) • Zjk +
          (2 * ε j * ε k / ((ε j) ^ 2 - (ε k) ^ 2)) • Yjk +
        ((4 * (ε k) ^ 2 / ((ε k) ^ 2 - (ε j) ^ 2)) • Zjk +
          (2 * ε k * ε j / ((ε k) ^ 2 - (ε j) ^ 2)) • Yjk)
        = (2 + 2 : ℂ) • Zjk + (0 : ℂ) • Yjk := by rw [← hc1, ← hc2]; module
      _ = (2 : ℂ) • Zjk + (2 : ℂ) • Zjk := by rw [zero_smul, add_zero, add_smul]
  have hsq :
      2 * (∑ j : ι, sl2Z (K := ℂ) j) ^ 2 =
        (∑ j : ι, 2 * (sl2Z j) ^ 2) +
          ∑ j : ι, ∑ k ∈ Finset.univ.erase j, (2 : ℂ) • (sl2Z j * sl2Z k) := by
    have h2 : ∀ X : MultiSl2UEA ℂ ι, 2 * X = (2 : ℂ) • X := fun X ↦ by rw [two_mul, two_smul]
    rw [sq, Finset.sum_mul_sum, h2 (∑ i : ι, ∑ j : ι, sl2Z (K := ℂ) i * sl2Z j),
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), h2 ((sl2Z j) ^ 2), sq]
  simp only [gaudinOp_def, Finset.sum_add_distrib, htheta_sum, hsq]; abel

/-- **Commutativity of algebraic transfer matrices**: whenever
$\varepsilon_j^2 \neq \varepsilon_k^2$ for all $j \neq k$, the transfer matrices $t(u)$ and $t(v)$
commute for all $u, v \in \mathbb{C}$ away from the poles $u^2 = \varepsilon_j^2$ and
$v^2 = \varepsilon_j^2$. -/
theorem commute_transferMatrix [Fintype ι] (α β : ℂ) (ε : ι → ℂ) {u v : ℂ}
    (hε : ∀ j k, j ≠ k → (ε j) ^ 2 ≠ (ε k) ^ 2)
    (hu : ∀ j, u ^ 2 ≠ (ε j) ^ 2) (hv : ∀ j, v ^ 2 ≠ (ε j) ^ 2) :
    Commute (transferMatrix α β ε u) (transferMatrix α β ε v) := by
  rw [transferMatrix_eq_sum_gaudinOp α β ε hε hu, transferMatrix_eq_sum_gaudinOp α β ε hε hv]
  have h1 : ∀ (c : ℂ) (X : MultiSl2UEA ℂ ι), Commute (c • (1 : MultiSl2UEA ℂ ι)) X := fun c X ↦ by
    rw [← Algebra.algebraMap_eq_smul_one]; exact Algebra.commute_algebraMap_left c X
  refine ((h1 _ _).add_left (Commute.sum_left _ _ _ fun j _ ↦
    (commute_casimir j _).smul_left _)).add_left ?_
  refine ((h1 _ _).symm.add_right (Commute.sum_right _ _ _ fun k _ ↦
    (commute_casimir k _).symm.smul_right _)).add_right ?_
  exact Commute.sum_left _ _ _ fun j _ ↦ Commute.sum_right _ _ _ fun k _ ↦
    ((commute_gaudinOp α β ε hε j k).smul_left _).smul_right _

end GaudinLax

end GaudinModel
