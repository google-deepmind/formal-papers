/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.JetBundle.JetSpace

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# PDE Point Vector Fields, Jet Prolongations, and Lie Point Symmetries

Point vector fields on $\mathbb{R}^m \times \mathbb{R}^n$, their Lie bracket, recursive jet
prolongation coefficients, Olver's prolongation recurrence, explicit closed forms up to order 3,
and on-shell PDE Lie point symmetries:

1. **Point vector fields and Lie bracket**: `Manifold.PdePointVectorField`, vector-space
   operations, coordinate basis fields (`indepBasis`, `depBasis`, `vertical`), base action
   `Manifold.PdePointVectorField.actionBase`, and Lie bracket
   `Manifold.PdePointVectorField.lieBracket`.
2. **Recursive jet prolongations**: `Manifold.PdePointVectorField.prolongCoeff`, evolutionary
   characteristic `Manifold.PdePointVectorField.characteristic`, Olver's prolongation recurrence
   `Manifold.PdePointVectorField.prolongCoeff_addSingle`, smoothness `contDiff_prolongCoeff`,
   linearity, and explicit closed forms up to order 3
   (`prolong1Coeff_eq`, `prolong2Coeff_eq`, `prolong3Coeff_eq`).
3. **Prolongation action and PDE symmetries**: `Manifold.PdePointVectorField.prolongAction`,
   on-shell infinitesimal Lie point symmetry predicate `Manifold.IsPdePointSymmetryOn`, subspace
   closure under scalar multiplication and finite sums, and positive/negative 1D heat-equation
   witnesses (`heatEquationPde`).

## Main definitions

- `Manifold.PdePointVectorField`, `Manifold.PdePointVectorField.indepBasis`,
  `Manifold.PdePointVectorField.depBasis`, `Manifold.PdePointVectorField.vertical`,
  `Manifold.PdePointVectorField.actionBase`, `Manifold.PdePointVectorField.lieBracket`.
- `Manifold.PdePointVectorField.characteristic`, `Manifold.PdePointVectorField.prolongCoeff`,
  `Manifold.PdePointVectorField.prolongAction`, `Manifold.IsPdePointSymmetryOn`.
- `Manifold.heatEquationPde`, `Manifold.heatSpaceTrans`, `Manifold.heatDepScale`,
  `Manifold.heatSpaceTimeScale`, `Manifold.heatSqVertical`.

## Main results

- `Manifold.PdePointVectorField.lieBracket_skew`,
  `Manifold.PdePointVectorField.lieBracket_add_left`,
  `Manifold.PdePointVectorField.lieBracket_add_right`,
  `Manifold.PdePointVectorField.lieBracket_coord_sum`.
- `Manifold.PdePointVectorField.prolongCoeff_castLe`,
  `Manifold.PdePointVectorField.prolongCoeff_addSingle`,
  `Manifold.PdePointVectorField.contDiff_prolongCoeff`,
  `Manifold.PdePointVectorField.prolongCoeff_add`,
  `Manifold.PdePointVectorField.prolongCoeff_sum`,
  `Manifold.PdePointVectorField.prolong1Coeff_eq`,
  `Manifold.PdePointVectorField.prolong2Coeff_eq`,
  `Manifold.PdePointVectorField.prolong3Coeff_eq`.
- `Manifold.IsPdePointSymmetryOn.smul`, `Manifold.IsPdePointSymmetryOn.add`,
  `Manifold.isPdePointSymmetryOn_sum`, and heat-equation symmetry/non-symmetry witnesses.

## References

- Peter J. Olver, *Applications of Lie Groups to Differential Equations*, 2nd ed., Graduate Texts
  in Mathematics 107, Springer-Verlag, New York, 1993. doi:10.1007/978-1-4612-4350-2
* Yadollah AryaNejad, Nishteman Zandi, *2D viscoelastic equation from the perspective of Lie
  groups*, arXiv:2110.06849 (2021) (source licensed under CC0 1.0).
-/

public section

open scoped ContDiff

namespace Manifold

/-! ### 1. Point vector fields on `ℝᵐ × ℝⁿ` and their Lie bracket -/

/-- A point vector field `∑ i, ξ^i(x, u) ∂_{x^i} + ∑ α, φ^α(x, u) ∂_{u^α}` on
`(Fin m → ℝ) × (Fin n → ℝ)`. -/
@[ext]
structure PdePointVectorField (m n : ℕ) where
  /-- Components along the independent variables `x : Fin m → ℝ`. -/
  xi : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)
  /-- Components along the dependent variables `u : Fin n → ℝ`. -/
  phi : (Fin m → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)

namespace PdePointVectorField

section Algebra

variable {m n : ℕ}

instance instZero : Zero (PdePointVectorField m n) := ⟨⟨0, 0⟩⟩

instance instAdd : Add (PdePointVectorField m n) :=
  ⟨fun V W ↦ ⟨V.xi + W.xi, V.phi + W.phi⟩⟩

instance instNeg : Neg (PdePointVectorField m n) := ⟨fun V ↦ ⟨-V.xi, -V.phi⟩⟩

instance instSub : Sub (PdePointVectorField m n) :=
  ⟨fun V W ↦ ⟨V.xi - W.xi, V.phi - W.phi⟩⟩

instance instSMul : SMul ℝ (PdePointVectorField m n) :=
  ⟨fun c V ↦ ⟨c • V.xi, c • V.phi⟩⟩

section SimpFields
variable (c : ℝ) (V W : PdePointVectorField m n) (x : Fin m → ℝ) (u : Fin n → ℝ)
@[simp] theorem zero_xi : (0 : PdePointVectorField m n).xi x u = 0 := rfl

@[simp] theorem zero_phi : (0 : PdePointVectorField m n).phi x u = 0 := rfl

@[simp] theorem add_xi : (V + W).xi x u = V.xi x u + W.xi x u := rfl

@[simp] theorem add_phi : (V + W).phi x u = V.phi x u + W.phi x u := rfl

@[simp] theorem neg_xi : (-V).xi x u = -V.xi x u := rfl

@[simp] theorem neg_phi : (-V).phi x u = -V.phi x u := rfl

@[simp] theorem sub_xi : (V - W).xi x u = V.xi x u - W.xi x u := rfl

@[simp] theorem sub_phi : (V - W).phi x u = V.phi x u - W.phi x u := rfl

@[simp] theorem smul_xi : (c • V).xi x u = c • V.xi x u := rfl

@[simp] theorem smul_phi : (c • V).phi x u = c • V.phi x u := rfl
end SimpFields

instance instAddCommGroup : AddCommGroup (PdePointVectorField m n) where
  add_assoc a b c := by ext x u <;> simp [add_assoc]
  zero_add a := by ext x u <;> simp
  add_zero a := by ext x u <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x u <;> simp
  add_comm a b := by ext x u <;> simp [add_comm]
  sub_eq_add_neg a b := by ext x u <;> simp [sub_eq_add_neg]

instance instModule : Module ℝ (PdePointVectorField m n) where
  one_smul a := by ext x u <;> simp
  mul_smul a b v := by ext x u <;> simp [mul_assoc]
  smul_zero a := by ext x u <;> simp
  smul_add a v w := by ext x u <;> simp [mul_add]
  add_smul a b v := by ext x u <;> simp [add_mul]
  zero_smul v := by ext x u <;> simp

/-- Independent-variable component of a finite sum of point vector fields. -/
@[simp] theorem sum_xi {ι : Type*} (s : Finset ι) (f : ι → PdePointVectorField m n)
    (x : Fin m → ℝ) (u : Fin n → ℝ) :
    (∑ a ∈ s, f a).xi x u = ∑ a ∈ s, (f a).xi x u := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, add_xi, ih]

/-- Dependent-variable component of a finite sum of point vector fields. -/
@[simp] theorem sum_phi {ι : Type*} (s : Finset ι) (f : ι → PdePointVectorField m n)
    (x : Fin m → ℝ) (u : Fin n → ℝ) :
    (∑ a ∈ s, f a).phi x u = ∑ a ∈ s, (f a).phi x u := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, add_phi, ih]

/-- Independent-variable coordinate basis field `∂_{x^i}`. -/
@[expose] def indepBasis (i : Fin m) : PdePointVectorField m n :=
  ⟨fun _ _ ↦ Pi.single i 1, fun _ _ ↦ 0⟩

/-- Dependent-variable coordinate basis field `∂_{u^α}`. -/
@[expose] def depBasis (α : Fin n) : PdePointVectorField m n :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ Pi.single α 1⟩

/-- Vertical (evolutionary) point vector field `∑ α, W^α(x, u) ∂_{u^α}` with `ξ = 0`. -/
@[expose] def vertical (W : (Fin m → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : PdePointVectorField m n :=
  ⟨fun _ _ ↦ 0, W⟩

@[simp] theorem indepBasis_xi (i : Fin m) (x : Fin m → ℝ) (u : Fin n → ℝ) :
    (indepBasis (n := n) i).xi x u = Pi.single i 1 := rfl

@[simp] theorem indepBasis_phi (i : Fin m) (x : Fin m → ℝ) (u : Fin n → ℝ) :
    (indepBasis (n := n) i).phi x u = 0 := rfl

@[simp] theorem depBasis_xi (α : Fin n) (x : Fin m → ℝ) (u : Fin n → ℝ) :
    (depBasis (m := m) α).xi x u = 0 := rfl

@[simp] theorem depBasis_phi (α : Fin n) (x : Fin m → ℝ) (u : Fin n → ℝ) :
    (depBasis (m := m) α).phi x u = Pi.single α 1 := rfl

@[simp] theorem vertical_xi (W : (Fin m → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin m → ℝ) (u : Fin n → ℝ) : (vertical W).xi x u = 0 := rfl

@[simp] theorem vertical_phi (W : (Fin m → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin m → ℝ) (u : Fin n → ℝ) : (vertical W).phi x u = W x u := rfl

end Algebra

section BaseActionAndBracket

variable {m n : ℕ}

/-- Coordinate expansion of the Fréchet derivative on `(Fin m → ℝ) × (Fin n → ℝ)`. -/
theorem fderiv_base_eq_coord_sum (F : (Fin m → ℝ) × (Fin n → ℝ) → ℝ)
    (x δx : Fin m → ℝ) (u δu : Fin n → ℝ) :
    fderiv ℝ F (x, u) (δx, δu) =
      ∑ i : Fin m, fderiv ℝ F (x, u) (Pi.single i 1, 0) * δx i +
        ∑ α : Fin n, fderiv ℝ F (x, u) (0, Pi.single α 1) * δu α :=
  fderiv_prod_coord_sum F x δx u δu

/-- Directional derivative `V(F)(x, u) = dF_{(x, u)}(ξ(x, u), φ(x, u))` on base functions. -/
@[expose] noncomputable def actionBase (V : PdePointVectorField m n)
    (F : (Fin m → ℝ) × (Fin n → ℝ) → ℝ) (x : Fin m → ℝ) (u : Fin n → ℝ) : ℝ :=
  fderiv ℝ F (x, u) (V.xi x u, V.phi x u)

/-- Defining formula for `PdePointVectorField.actionBase`. -/
theorem actionBase_def (V : PdePointVectorField m n)
    (F : (Fin m → ℝ) × (Fin n → ℝ) → ℝ) (x : Fin m → ℝ) (u : Fin n → ℝ) :
    V.actionBase F x u = fderiv ℝ F (x, u) (V.xi x u, V.phi x u) := rfl

section ActionSimp
variable (c : ℝ) (V W : PdePointVectorField m n) (F : (Fin m → ℝ) × (Fin n → ℝ) → ℝ)
  (x : Fin m → ℝ) (u : Fin n → ℝ)
@[simp] theorem actionBase_zero_left : (0 : PdePointVectorField m n).actionBase F x u = 0 := by
  rw [actionBase_def, zero_xi, zero_phi]; exact map_zero _

@[simp] theorem actionBase_add_left :
    (V + W).actionBase F x u = V.actionBase F x u + W.actionBase F x u := by
  simp only [actionBase_def, add_xi, add_phi, ← Prod.mk_add_mk, map_add]

@[simp] theorem actionBase_smul_left :
    (c • V).actionBase F x u = c * V.actionBase F x u := by
  simp only [actionBase_def, smul_xi, smul_phi, ← Prod.smul_mk, map_smul, smul_eq_mul]

@[simp] theorem actionBase_zero_right :
    V.actionBase (0 : (Fin m → ℝ) × (Fin n → ℝ) → ℝ) x u = 0 := by simp [actionBase_def]

@[simp] theorem actionBase_const_right :
    V.actionBase (fun _ : (Fin m → ℝ) × (Fin n → ℝ) ↦ c) x u = 0 := by simp [actionBase_def]

@[simp] theorem actionBase_smul_right :
    V.actionBase (fun p ↦ c * F p) x u = c * V.actionBase F x u := by
  rw [actionBase_def, actionBase_def]
  simp only [← smul_eq_mul, ← Pi.smul_def, fderiv_const_smul_field, Pi.smul_apply, smul_apply]
end ActionSimp

/-- Right additivity of `actionBase` on differentiable base functions. -/
theorem actionBase_add_right (V : PdePointVectorField m n)
    {F G : (Fin m → ℝ) × (Fin n → ℝ) → ℝ} {x : Fin m → ℝ} {u : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F (x, u)) (hG : DifferentiableAt ℝ G (x, u)) :
    V.actionBase (fun p ↦ F p + G p) x u = V.actionBase F x u + V.actionBase G x u := by
  rw [actionBase_def, fderiv_fun_add hF hG, add_apply]; rfl

/-- Coordinate expansion of `actionBase` into independent and dependent partial derivatives. -/
theorem actionBase_eq_coord_sum (V : PdePointVectorField m n)
    (F : (Fin m → ℝ) × (Fin n → ℝ) → ℝ) (x : Fin m → ℝ) (u : Fin n → ℝ) :
    V.actionBase F x u =
      ∑ i : Fin m, fderiv ℝ F (x, u) (Pi.single i 1, 0) * V.xi x u i +
        ∑ α : Fin n, fderiv ℝ F (x, u) (0, Pi.single α 1) * V.phi x u α :=
  fderiv_prod_coord_sum F x (V.xi x u) u (V.phi x u)

/-- Lie bracket `[V, W]` of two point vector fields on `ℝᵐ × ℝⁿ`. -/
@[expose] noncomputable def lieBracket (V W : PdePointVectorField m n) :
    PdePointVectorField m n where
  xi x u i := V.actionBase (fun p ↦ W.xi p.1 p.2 i) x u -
    W.actionBase (fun p ↦ V.xi p.1 p.2 i) x u
  phi x u α := V.actionBase (fun p ↦ W.phi p.1 p.2 α) x u -
    W.actionBase (fun p ↦ V.phi p.1 p.2 α) x u

section LieSimp
variable (c : ℝ) (V W : PdePointVectorField m n) (x : Fin m → ℝ) (u : Fin n → ℝ)
  (i : Fin m) (α : Fin n)
@[simp] theorem lieBracket_xi : (V.lieBracket W).xi x u i =
    V.actionBase (fun p ↦ W.xi p.1 p.2 i) x u -
      W.actionBase (fun p ↦ V.xi p.1 p.2 i) x u := rfl

@[simp] theorem lieBracket_phi : (V.lieBracket W).phi x u α =
    V.actionBase (fun p ↦ W.phi p.1 p.2 α) x u -
      W.actionBase (fun p ↦ V.phi p.1 p.2 α) x u := rfl

/-- Skew-symmetry of the Lie bracket: `[V, W] = -[W, V]`. -/
theorem lieBracket_skew : V.lieBracket W = -(W.lieBracket V) := by ext x u <;> simp [neg_sub]

@[simp] theorem lieBracket_self : V.lieBracket V = 0 := by ext x u <;> simp

@[simp] theorem lieBracket_zero_left : (0 : PdePointVectorField m n).lieBracket W = 0 := by
  ext x u <;> simp

@[simp] theorem lieBracket_zero_right : V.lieBracket 0 = 0 := by
  rw [lieBracket_skew, lieBracket_zero_left, neg_zero]

@[simp] theorem lieBracket_smul_left : (c • V).lieBracket W = c • (V.lieBracket W) := by
  ext x u <;> simp [mul_sub]

@[simp] theorem lieBracket_smul_right : V.lieBracket (c • W) = c • (V.lieBracket W) := by
  rw [lieBracket_skew, lieBracket_smul_left, ← smul_neg, ← lieBracket_skew]
end LieSimp

/-- Left additivity of `lieBracket` on differentiable point vector fields. -/
theorem lieBracket_add_left {V W Z : PdePointVectorField m n}
    (hVxi : ∀ i, Differentiable ℝ (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.xi p.1 p.2 i))
    (hWxi : ∀ i, Differentiable ℝ (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ W.xi p.1 p.2 i))
    (hVphi : ∀ α, Differentiable ℝ (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.phi p.1 p.2 α))
    (hWphi : ∀ α, Differentiable ℝ (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ W.phi p.1 p.2 α)) :
    (V + W).lieBracket Z = V.lieBracket Z + W.lieBracket Z := by
  ext x u
  · simp only [lieBracket_xi, add_xi, actionBase_add_left, Pi.add_apply]
    rw [actionBase_add_right Z (hVxi _ (x, u)) (hWxi _ (x, u))]; ring
  · simp only [lieBracket_phi, add_phi, actionBase_add_left, Pi.add_apply]
    rw [actionBase_add_right Z (hVphi _ (x, u)) (hWphi _ (x, u))]; ring

/-- Right additivity of `lieBracket` on differentiable point vector fields. -/
theorem lieBracket_add_right {V W Z : PdePointVectorField m n}
    (hWxi : ∀ i, Differentiable ℝ (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ W.xi p.1 p.2 i))
    (hZxi : ∀ i, Differentiable ℝ (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ Z.xi p.1 p.2 i))
    (hWphi : ∀ α, Differentiable ℝ (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ W.phi p.1 p.2 α))
    (hZphi : ∀ α, Differentiable ℝ (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ Z.phi p.1 p.2 α)) :
    V.lieBracket (W + Z) = V.lieBracket W + V.lieBracket Z := by
  rw [lieBracket_skew, lieBracket_add_left hWxi hZxi hWphi hZphi, neg_add, ← lieBracket_skew,
    ← lieBracket_skew]

/-- Coordinate sum expansion of both `xi` and `phi` components of `[V, W]`. -/
theorem lieBracket_coord_sum (V W : PdePointVectorField m n) (x : Fin m → ℝ) (u : Fin n → ℝ) :
    (∀ j : Fin m, (V.lieBracket W).xi x u j =
      (∑ i : Fin m, fderiv ℝ (fun p ↦ W.xi p.1 p.2 j) (x, u) (Pi.single i 1, 0) * V.xi x u i +
        ∑ α : Fin n, fderiv ℝ (fun p ↦ W.xi p.1 p.2 j) (x, u) (0, Pi.single α 1) * V.phi x u α) -
      (∑ i : Fin m, fderiv ℝ (fun p ↦ V.xi p.1 p.2 j) (x, u) (Pi.single i 1, 0) * W.xi x u i +
        ∑ α : Fin n, fderiv ℝ (fun p ↦ V.xi p.1 p.2 j) (x, u) (0, Pi.single α 1) *
          W.phi x u α)) ∧
    (∀ β : Fin n, (V.lieBracket W).phi x u β =
      (∑ i : Fin m, fderiv ℝ (fun p ↦ W.phi p.1 p.2 β) (x, u) (Pi.single i 1, 0) * V.xi x u i +
        ∑ α : Fin n, fderiv ℝ (fun p ↦ W.phi p.1 p.2 β) (x, u) (0, Pi.single α 1) * V.phi x u α) -
      (∑ i : Fin m, fderiv ℝ (fun p ↦ V.phi p.1 p.2 β) (x, u) (Pi.single i 1, 0) * W.xi x u i +
        ∑ α : Fin n, fderiv ℝ (fun p ↦ V.phi p.1 p.2 β) (x, u) (0, Pi.single α 1) *
          W.phi x u α)) :=
  ⟨fun j ↦ by rw [lieBracket_xi, actionBase_eq_coord_sum V, actionBase_eq_coord_sum W],
   fun β ↦ by rw [lieBracket_phi, actionBase_eq_coord_sum V, actionBase_eq_coord_sum W]⟩

end BaseActionAndBracket

/-! ### 2. Recursive jet prolongations and Olver's recurrence -/

section Prolongation

variable {m n : ℕ}

private lemma one_add_degree_le {r : ℕ} (J : JetMultiIndex m r) :
    MultiIndex.degree J.val + 1 ≤ r + 1 := by
  rw [MultiIndex.degree_def]; exact Nat.add_le_add_right J.property 1

/-- Recursive `r`-th prolongation coefficients `φ^{(r)α}_J` of a point vector field `V`. -/
@[expose] noncomputable def prolongCoeff (V : PdePointVectorField m n) :
    (r : ℕ) → JetPoint m n r → JetMultiIndex m r → Fin n → ℝ
  | 0, w, _, α => V.phi w.1 (w.2 0) α
  | r + 1, w, J, α =>
      if hJ : J.order ≤ r then
        prolongCoeff V r (truncJet (Nat.le_succ r) w) ⟨J.val, hJ⟩ α
      else
        let hpos : 0 < J.order := by have := J.order_le; omega
        let i := JetMultiIndex.firstPosIndex J hpos
        let J' := JetMultiIndex.peelSingle J i (JetMultiIndex.firstPosIndex_pos J hpos)
        totalDeriv i (fun z ↦ prolongCoeff V r z J' α) w -
          ∑ k : Fin m, w.2 (J'.addSingle k) α *
            totalDeriv i (liftBase (fun p ↦ V.xi p.1 p.2 k)) w

/-- Prolongation coefficients are invariant under lowering the ambient truncation order. -/
theorem prolongCoeff_castLe (V : PdePointVectorField m n) {r s : ℕ} (hrs : r ≤ s)
    (w : JetPoint m n s) (J : JetMultiIndex m r) (α : Fin n) :
    V.prolongCoeff s w (J.castLe hrs) α = V.prolongCoeff r (truncJet hrs w) J α := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
  induction d with
  | zero => simp
  | succ d ih =>
    have hord : (J.castLe (by omega : r ≤ r + (d + 1))).order ≤ r + d :=
      J.order_le.trans (Nat.le_add_right r d)
    change (if hJ : (J.castLe _).order ≤ r + d then _ else _) = _
    split_ifs with hJ
    · exact (ih (Nat.le_add_right r d) (truncJet (Nat.le_succ (r + d)) w)).trans (by simp)
    · exact absurd hord hJ

/-- The order-zero prolongation coefficient agrees with `V.phi`. -/
@[simp] theorem prolongCoeff_zero_order (V : PdePointVectorField m n) (r : ℕ)
    (w : JetPoint m n r) (α : Fin n) :
    V.prolongCoeff r w 0 α = V.phi w.1 (w.2 0) α := by
  have hz : (0 : JetMultiIndex m r) = (0 : JetMultiIndex m 0).castLe (Nat.zero_le r) := by
    ext; rfl
  rw [hz, prolongCoeff_castLe]; simp [prolongCoeff]

/-- Prolongation coefficients of the zero point vector field vanish identically. -/
@[simp] theorem prolongCoeff_zero_left (r : ℕ) (w : JetPoint m n r)
    (J : JetMultiIndex m r) (α : Fin n) :
    (0 : PdePointVectorField m n).prolongCoeff r w J α = 0 := by
  induction r with
  | zero => simp [prolongCoeff]
  | succ r ih =>
    change (if hJ : J.order ≤ r then _ else _) = 0
    split_ifs with hJ
    · exact ih _ _
    · simp [ih, liftBase_const_fun]

/-- Scalar homogeneity of prolongation coefficients. -/
@[simp] theorem prolongCoeff_smul (c : ℝ) (V : PdePointVectorField m n) (r : ℕ)
    (w : JetPoint m n r) (J : JetMultiIndex m r) (α : Fin n) :
    (c • V).prolongCoeff r w J α = c * V.prolongCoeff r w J α := by
  induction r with
  | zero => simp [prolongCoeff]
  | succ r ih =>
    change (if hJ : J.order ≤ r then _ else _) = c * (if hJ : J.order ≤ r then _ else _)
    split_ifs with hJ
    · exact ih _ _
    · have hpos : 0 < J.order := by have := J.order_le; omega
      let i := J.firstPosIndex hpos
      let J' := J.peelSingle i (J.firstPosIndex_pos hpos)
      have hxi : ∀ k : Fin m,
          totalDeriv i (liftBase (r := r) (fun p ↦ c * V.xi p.1 p.2 k)) w =
            c * totalDeriv i (liftBase (r := r) (fun p ↦ V.xi p.1 p.2 k)) w := fun k ↦
        totalDeriv_const_mul i c (liftBase (r := r) (fun p ↦ V.xi p.1 p.2 k)) w
      change totalDeriv i (fun z ↦ (c • V).prolongCoeff r z J' α) w -
          ∑ k : Fin m, w.2 (J'.addSingle k) α *
            totalDeriv i (liftBase (r := r) (fun p ↦ c * V.xi p.1 p.2 k)) w =
        c * (totalDeriv i (fun z ↦ V.prolongCoeff r z J' α) w -
          ∑ k : Fin m, w.2 (J'.addSingle k) α *
            totalDeriv i (liftBase (r := r) (fun p ↦ V.xi p.1 p.2 k)) w)
      simp_rw [ih, totalDeriv_const_mul, hxi]
      have hmul :
          (∑ k : Fin m, w.2 (J'.addSingle k) α *
            (c * totalDeriv i (liftBase fun p ↦ V.xi p.1 p.2 k) w)) =
          c * ∑ k : Fin m, w.2 (J'.addSingle k) α *
            totalDeriv i (liftBase fun p ↦ V.xi p.1 p.2 k) w := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hmul, ← mul_sub]

/-- Explicit first-order prolongation coefficient:
`φ^{[1]α}_i = D_i(φ^α) - ∑ k, u^α_k D_i(ξ^k)`. -/
theorem prolong1Coeff_eq (V : PdePointVectorField m n) (w : JetPoint m n 1)
    (i : Fin m) (α : Fin n) :
    V.prolongCoeff 1 w (JetMultiIndex.single i) α =
      totalDeriv i (liftBase (fun p ↦ V.phi p.1 p.2 α)) w -
        ∑ k : Fin m, w.2 (JetMultiIndex.single k) α *
          totalDeriv i (liftBase (fun p ↦ V.xi p.1 p.2 k)) w := by
  change (if hJ : (JetMultiIndex.single (r := 0) i).order ≤ 0 then _ else _) = _
  split_ifs with hJ
  · simp at hJ
  · dsimp only
    have hi : JetMultiIndex.firstPosIndex (JetMultiIndex.single (r := 0) i) (by simp) = i :=
      JetMultiIndex.firstPosIndex_single i _
    have hpeel : ∀ (k : Fin m) (hk : 0 < (JetMultiIndex.single (r := 0) i) k),
        JetMultiIndex.peelSingle (JetMultiIndex.single (r := 0) i) k hk = 0 := fun _ _ ↦
      JetMultiIndex.eq_zero_of_zero _
    have h0 : (fun z : JetPoint m n 0 ↦ V.prolongCoeff 0 z 0 α) =
        liftBase (fun p ↦ V.phi p.1 p.2 α) := rfl
    rw [hpeel _ _]
    simp only [h0, hi, JetMultiIndex.zero_addSingle]

/-- Evolutionary characteristic `Q^α(x, u^{(1)}) = φ^α(x, u) - ∑ k, u^α_k ξ^k(x, u)` on `J^1`. -/
@[expose] noncomputable def characteristic (V : PdePointVectorField m n) (α : Fin n)
    (z : JetPoint m n 1) : ℝ :=
  V.phi z.1 (z.2 0) α - ∑ k : Fin m, z.2 (JetMultiIndex.single k) α * V.xi z.1 (z.2 0) k

/-- Defining formula for `PdePointVectorField.characteristic`. -/
theorem characteristic_def (V : PdePointVectorField m n) (α : Fin n) (z : JetPoint m n 1) :
    V.characteristic α z =
      V.phi z.1 (z.2 0) α - ∑ k : Fin m, z.2 (JetMultiIndex.single k) α * V.xi z.1 (z.2 0) k :=
  rfl

private theorem contDiff_characteristic {r : ℕ} (V : PdePointVectorField m n)
    (hxi : ContDiff ℝ (r : ℕ∞ω) (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ (r : ℕ∞ω) (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.phi p.1 p.2))
    (α : Fin n) : ContDiff ℝ (r : ℕ∞ω) (V.characteristic α) :=
  (contDiff_liftBase_coord hphi α).sub
    (ContDiff.sum fun k _ ↦ (jetCoordCLM (JetMultiIndex.single k) α).contDiff.mul
      (contDiff_liftBase_coord hxi k))

private theorem prolongCoeff_step_eq_char {r : ℕ} (V : PdePointVectorField m n)
    (hxi : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞ω)
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞ω)
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.phi p.1 p.2))
    (ih : ∀ (w' : JetPoint m n (r + 1)) (J : JetMultiIndex m r) (α : Fin n),
      V.prolongCoeff r (truncJet (Nat.le_succ r) w') J α =
        totalDerivList (multiIndexToList J.val) (V.characteristic α)
          (truncJet (by rw [length_multiIndexToList]; exact one_add_degree_le J) w') +
          ∑ k : Fin m, V.xi w'.1 (w'.2 0) k * w'.2 (J.addSingle k) α)
    (i : Fin m) (J : JetMultiIndex m r) (α : Fin n) (w'' : JetPoint m n (r + 2)) :
    totalDeriv i (fun z ↦ V.prolongCoeff r z J α) (truncJet (Nat.le_succ (r + 1)) w'') -
        ∑ k : Fin m, (truncJet (Nat.le_succ (r + 1)) w'').2 (J.addSingle k) α *
          totalDeriv i (liftBase (fun p ↦ V.xi p.1 p.2 k))
            (truncJet (Nat.le_succ (r + 1)) w'') =
      totalDerivList (multiIndexToList (J.addSingle i).val) (V.characteristic α)
          (truncJet (by rw [length_multiIndexToList]; exact one_add_degree_le (J.addSingle i))
            w'') +
        ∑ k : Fin m, V.xi w''.1 (w''.2 0) k * w''.2 ((J.addSingle i).addSingle k) α := by
  have hQ := contDiff_characteristic V hxi hphi α
  let l := multiIndexToList J.val
  have hlen : l.length ≤ r := by
    simp only [l, length_multiIndexToList, MultiIndex.degree_def]; exact J.property
  have hle1 : l.length + 1 ≤ r + 1 := Nat.add_le_add_right hlen 1
  have hQ_l1 : ContDiff ℝ 1 (totalDerivList l (V.characteristic α)) :=
    (contDiff_totalDerivList hQ l (hlen.trans (Nat.le_succ r))).of_le
      (by exact_mod_cast (by omega : 1 ≤ r + 1 - l.length))
  have hdiff_Q : Differentiable ℝ (fun z' : JetPoint m n (r + 1) ↦
      totalDerivList l (V.characteristic α) (truncJet hle1 z')) :=
    (hQ_l1.comp (truncJet hle1).contDiff).differentiable one_ne_zero
  have hdiff_xi : ∀ k : Fin m,
      Differentiable ℝ (liftBase (r := r + 1) (fun p ↦ V.xi p.1 p.2 k)) := fun k ↦
    ((contDiff_liftBase_coord hxi k).of_le
      (by exact_mod_cast Nat.le_add_left 1 r)).differentiable one_ne_zero
  have hdiff_term : ∀ k : Fin m, Differentiable ℝ (fun z' : JetPoint m n (r + 1) ↦
      z'.2 (J.addSingle k) α * liftBase (r := r + 1) (fun p ↦ V.xi p.1 p.2 k) z') :=
    fun k ↦ (jetCoordCLM (J.addSingle k) α).differentiable.mul (hdiff_xi k)
  rw [← totalDeriv_comp_truncJet (Nat.le_succ r) (fun z ↦ V.prolongCoeff r z J α) w'']
  have hfun : (fun z' : JetPoint m n (r + 1) ↦ V.prolongCoeff r (truncJet (Nat.le_succ r) z') J α) =
      fun z' ↦ totalDerivList l (V.characteristic α) (truncJet hle1 z') +
        ∑ k : Fin m, z'.2 (J.addSingle k) α *
          liftBase (r := r + 1) (fun p ↦ V.xi p.1 p.2 k) z' := by
    funext z'; rw [ih z' J α]; simp [l, liftBase_def, mul_comm]
  rw [hfun, totalDeriv_add (hdiff_Q _) (Differentiable.fun_sum (fun k _ ↦ hdiff_term k) _),
    totalDeriv_comp_truncJet hle1,
    totalDeriv_sum_jet_mul i α (fun k ↦ J.addSingle k)
      (fun k z' ↦ liftBase (r := r + 1) (fun p ↦ V.xi p.1 p.2 k) z') w''
      (fun k ↦ (hdiff_xi k) _)]
  have hcancel : ∀ k : Fin m,
      (truncJet (Nat.le_succ (r + 1)) w'').2 (J.addSingle k) α *
        totalDeriv i (liftBase (fun p ↦ V.xi p.1 p.2 k)) (truncJet (Nat.le_succ (r + 1)) w'') =
      w''.2 ((J.addSingle k).castLe (Nat.le_succ (r + 1))) α *
        totalDeriv i (liftBase (r := r + 1) (fun p ↦ V.xi p.1 p.2 k)) w'' := fun k ↦ by
    rw [← totalDeriv_comp_truncJet (Nat.le_succ r)
      (liftBase (r := r) (fun p ↦ V.xi p.1 p.2 k)) w'']
    simp only [liftBase_truncJet, truncJet_snd_apply]
  simp_rw [hcancel]
  simp_rw [liftBase_def, truncJet_fst, truncJet_snd_apply, JetMultiIndex.castLe_zero]
  have hp : (i :: l).Perm (multiIndexToList (J.addSingle i).val) :=
      perm_cons_multiIndexToList J.val i
  let w_len : JetPoint m n ((i :: l).length + 1) :=
    truncJet (by simp only [List.length_cons]; exact Nat.add_le_add_right hle1 1) w''
  have hperm := totalDerivList_perm hp hQ (by simp only [List.length_cons]; omega) w_len
  have hcast : hp.length_eq ▸ w_len =
      truncJet (by rw [length_multiIndexToList]; exact one_add_degree_le (J.addSingle i)) w'' := by
    have haux : ∀ {a b : ℕ} (hab : a = b) (ha : a + 1 ≤ r + 2) (hb : b + 1 ≤ r + 2),
        hab ▸ truncJet ha w'' = truncJet hb w'' := by rintro a _ rfl ha hb; rfl
    exact haux _ _ _
  have hperm' : totalDeriv i (totalDerivList l (V.characteristic α))
      (truncJet (Nat.add_le_add_right hle1 1) w'') =
      totalDerivList (multiIndexToList (J.addSingle i).val) (V.characteristic α)
        (truncJet (by rw [length_multiIndexToList]; exact one_add_degree_le (J.addSingle i))
          w'') := by
    change totalDerivList (i :: l) (V.characteristic α) w_len = _; rw [hperm, hcast]
  rw [hperm']
  have hlb_eq : ∀ k : Fin m,
      (fun z' : JetPoint m n (r + 1) ↦ V.xi z'.1 (z'.2 0) k) =
        liftBase (r := r + 1) (fun p ↦ V.xi p.1 p.2 k) := fun _ ↦ rfl
  have hsum_comm :
      ∑ k : Fin m, w''.2 ((J.addSingle k).addSingle i) α * V.xi w''.1 (w''.2 0) k =
        ∑ k : Fin m, V.xi w''.1 (w''.2 0) k * w''.2 ((J.addSingle i).addSingle k) α :=
    Finset.sum_congr rfl fun k _ ↦ by rw [JetMultiIndex.addSingle_comm J k i, mul_comm]
  simp_rw [hlb_eq]; rw [hsum_comm]; ring

private theorem prolongCoeff_eq_characteristic (V : PdePointVectorField m n) :
    ∀ (r : ℕ),
      ContDiff ℝ (r : ℕ∞ω) (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.xi p.1 p.2) →
      ContDiff ℝ (r : ℕ∞ω) (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.phi p.1 p.2) →
      ∀ (w' : JetPoint m n (r + 1)) (J : JetMultiIndex m r) (α : Fin n),
        V.prolongCoeff r (truncJet (Nat.le_succ r) w') J α =
          totalDerivList (multiIndexToList J.val) (V.characteristic α)
            (truncJet (by rw [length_multiIndexToList]; exact one_add_degree_le J) w') +
            ∑ k : Fin m, V.xi w'.1 (w'.2 0) k * w'.2 (J.addSingle k) α
  | 0, _, _, w', J, α => by
    have hJ := JetMultiIndex.eq_zero_of_zero J; subst hJ
    have hl0 : multiIndexToList (0 : JetMultiIndex m 0).val = [] := multiIndexToList_zero
    rw [totalDerivList_eq_of_eq_nil hl0]
    simp only [prolongCoeff, truncJet_fst, truncJet_snd_apply, JetMultiIndex.castLe_zero,
      characteristic_def, JetMultiIndex.zero_addSingle]
    simp_rw [mul_comm (w'.2 _ α)]; ring
  | r + 1, hxi, hphi, w'', K, α => by
    have ih := prolongCoeff_eq_characteristic V r
      (hxi.of_le (Nat.cast_le.mpr (Nat.le_succ r)))
      (hphi.of_le (Nat.cast_le.mpr (Nat.le_succ r)))
    change (if hK : K.order ≤ r then _ else _) = _
    split_ifs with hK
    · let K' : JetMultiIndex m r := ⟨K.val, hK⟩
      have hih := ih (truncJet (Nat.le_succ (r + 1)) w'') K' α
      have hKcast : K'.castLe (Nat.le_succ r) = K := rfl
      simpa only [truncJet_truncJet, truncJet_fst, truncJet_snd_apply,
        JetMultiIndex.castLe_zero, JetMultiIndex.castLe_addSingle, hKcast] using hih
    · let hpos : 0 < K.order := by have := K.order_le; omega
      let i₀ := JetMultiIndex.firstPosIndex K hpos
      let J₀ := JetMultiIndex.peelSingle K i₀ (JetMultiIndex.firstPosIndex_pos K hpos)
      have hadd : J₀.addSingle i₀ = K := JetMultiIndex.addSingle_peelSingle K i₀ _
      have hstep := prolongCoeff_step_eq_char V hxi hphi ih i₀ J₀ α w''
      have hK_eq : ∀ {A B : JetMultiIndex m (r + 1)} (hAB : A = B)
          (hA : (multiIndexToList A.val).length + 1 ≤ r + 2)
          (hB : (multiIndexToList B.val).length + 1 ≤ r + 2),
          totalDerivList (multiIndexToList A.val) (V.characteristic α) (truncJet hA w'') =
            totalDerivList (multiIndexToList B.val) (V.characteristic α) (truncJet hB w'') := by
        rintro A _ rfl hA hB; rfl
      rw [hK_eq hadd _ _, hadd] at hstep
      exact hstep

/-- **Olver's prolongation recurrence**: for `C^{r+1}` point vector fields `V`,
`φ^{(r+1)α}_{J + e_i} = D_i(φ^{(r)α}_J) - ∑ k, u^α_{J + e_k} D_i(ξ^k)` for every `i` and `J`. -/
theorem prolongCoeff_addSingle (V : PdePointVectorField m n) {r : ℕ}
    (hxi : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞ω)
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞ω)
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.phi p.1 p.2))
    (w : JetPoint m n (r + 1)) (J : JetMultiIndex m r) (i : Fin m) (α : Fin n) :
    V.prolongCoeff (r + 1) w (J.addSingle i) α =
      totalDeriv i (fun z ↦ V.prolongCoeff r z J α) w -
        ∑ k : Fin m, w.2 (J.addSingle k) α *
          totalDeriv i (liftBase (fun p ↦ V.xi p.1 p.2 k)) w := by
  let w'' := jetExtend (Nat.le_succ (r + 1)) w
  have hw : truncJet (Nat.le_succ (r + 1)) w'' = w := truncJet_jetExtend _ w
  have ih := prolongCoeff_eq_characteristic V r
    (hxi.of_le (Nat.cast_le.mpr (Nat.le_succ r)))
    (hphi.of_le (Nat.cast_le.mpr (Nat.le_succ r)))
  have h1 := prolongCoeff_eq_characteristic V (r + 1) hxi hphi w'' (J.addSingle i) α
  have h2 := prolongCoeff_step_eq_char V hxi hphi ih i J α w''
  rw [hw] at h1 h2; exact h1.trans h2.symm

/-- Smoothness of `prolongCoeff V r · J α` whenever `V` is `C^s` with `r ≤ s`. -/
theorem contDiff_prolongCoeff (V : PdePointVectorField m n) {r s : ℕ} (hrs : r ≤ s)
    (hxi : ContDiff ℝ (s : ℕ∞ω) (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ (s : ℕ∞ω) (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.phi p.1 p.2))
    (J : JetMultiIndex m r) (α : Fin n) :
    ContDiff ℝ ((s - r : ℕ) : ℕ∞ω) (fun w : JetPoint m n r ↦ V.prolongCoeff r w J α) := by
  have hle : (multiIndexToList J.val).length + 1 ≤ r + 1 := by
    rw [length_multiIndexToList]; exact one_add_degree_le J
  have hfun : (fun w : JetPoint m n r ↦ V.prolongCoeff r w J α) = fun w ↦
      totalDerivList (multiIndexToList J.val) (V.characteristic α)
        (truncJet hle (jetExtend (Nat.le_succ r) w)) +
      ∑ k : Fin m, liftBase (r := r) (fun p ↦ V.xi p.1 p.2 k) w *
        jetCoordCLM (J.addSingle k) α (jetExtend (Nat.le_succ r) w) := by
    funext w
    have h := prolongCoeff_eq_characteristic V r
      (hxi.of_le (Nat.cast_le.mpr hrs)) (hphi.of_le (Nat.cast_le.mpr hrs))
      (jetExtend (Nat.le_succ r) w) J α
    rw [truncJet_jetExtend] at h
    rw [h]
    simp only [liftBase_def, jetExtend_fst, jetExtend_snd_zero, jetCoordCLM_apply]
  rw [hfun]
  have hQ := contDiff_characteristic V hxi hphi α
  have hlen : (multiIndexToList J.val).length ≤ s := by
    rw [length_multiIndexToList]; exact J.property.trans hrs
  have hQ_l : ContDiff ℝ ((s - r : ℕ) : ℕ∞ω)
      (totalDerivList (multiIndexToList J.val) (V.characteristic α)) :=
    (contDiff_totalDerivList hQ _ hlen).of_le
      (by exact_mod_cast Nat.sub_le_sub_left (by rw [length_multiIndexToList]; exact J.property) s)
  exact (hQ_l.comp ((truncJet hle).contDiff.comp (jetExtend (Nat.le_succ r)).contDiff)).add
    (ContDiff.sum fun k _ ↦
      ((contDiff_liftBase_coord hxi k).of_le (Nat.cast_le.mpr (Nat.sub_le s r))).mul
        ((jetCoordCLM (J.addSingle k) α).comp (jetExtend (Nat.le_succ r))).contDiff)

/-- Explicit second-order prolongation coefficient:
`φ^{[2]α}_{ij} = D_j D_i(φ^α) - ∑ k, u^α_k D_j D_i(ξ^k) - ∑ k, u^α_{jk} D_i(ξ^k)
  - ∑ k, u^α_{ik} D_j(ξ^k)`. -/
theorem prolong2Coeff_eq (V : PdePointVectorField m n)
    (hxi : ContDiff ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.phi p.1 p.2))
    (w : JetPoint m n 2) (i j : Fin m) (α : Fin n) :
    V.prolongCoeff 2 w ((JetMultiIndex.single i).addSingle j) α =
      totalDeriv j (totalDeriv i (liftBase (fun p ↦ V.phi p.1 p.2 α))) w -
        ∑ k : Fin m, w.2 (JetMultiIndex.single k) α *
          totalDeriv j (totalDeriv i (liftBase (fun p ↦ V.xi p.1 p.2 k))) w -
        ∑ k : Fin m, w.2 ((JetMultiIndex.single k).addSingle j) α *
          totalDeriv i (liftBase (fun p ↦ V.xi p.1 p.2 k)) w -
        ∑ k : Fin m, w.2 ((JetMultiIndex.single i).addSingle k) α *
          totalDeriv j (liftBase (fun p ↦ V.xi p.1 p.2 k)) w := by
  rw [prolongCoeff_addSingle V hxi hphi w (JetMultiIndex.single i) j α]
  have h1 : (fun z : JetPoint m n 1 ↦ V.prolongCoeff 1 z (JetMultiIndex.single i) α) =
      fun z ↦ totalDeriv i (liftBase (fun p ↦ V.phi p.1 p.2 α)) z -
        ∑ k : Fin m, z.2 (JetMultiIndex.single k) α *
          totalDeriv i (liftBase (fun p ↦ V.xi p.1 p.2 k)) z :=
    funext fun z ↦ V.prolong1Coeff_eq z i α
  have hd_phi : Differentiable ℝ (totalDeriv i (liftBase (r := 0) (fun p ↦ V.phi p.1 p.2 α))) :=
    differentiable_totalDeriv (contDiff_liftBase_coord hphi α)
  have hd_xi : ∀ k : Fin m, Differentiable ℝ
      (totalDeriv i (liftBase (r := 0) (fun p ↦ V.xi p.1 p.2 k))) :=
    fun k ↦ differentiable_totalDeriv (contDiff_liftBase_coord hxi k)
  have hd_sum : Differentiable ℝ (fun z : JetPoint m n 1 ↦ ∑ k : Fin m,
      z.2 (JetMultiIndex.single k) α *
        totalDeriv i (liftBase (fun p ↦ V.xi p.1 p.2 k)) z) :=
    Differentiable.fun_sum fun k _ ↦ (jetCoordCLM (JetMultiIndex.single k) α).differentiable.fun_mul
      (hd_xi k)
  rw [h1, totalDeriv_sub (hd_phi _) (hd_sum _),
    totalDeriv_sum_jet_mul j α JetMultiIndex.single
      (fun k z ↦ totalDeriv i (liftBase (r := 0) (fun p ↦ V.xi p.1 p.2 k)) z) w
      (fun k ↦ hd_xi k _)]
  have hlb : ∀ k : Fin m, totalDeriv i (liftBase (r := 0) (fun p ↦ V.xi p.1 p.2 k))
      (truncJet (Nat.le_succ 1) w) = totalDeriv i (liftBase (r := 1) (fun p ↦ V.xi p.1 p.2 k)) w :=
    fun k ↦ by
      rw [← totalDeriv_comp_truncJet (Nat.le_succ 0) (liftBase (r := 0) (fun p ↦ V.xi p.1 p.2 k)) w]
      simp only [liftBase_truncJet]
  simp only [hlb, JetMultiIndex.castLe_single]; ring

/-- Explicit third-order prolongation coefficient `φ^{[3]α}_{ijl}` expressed via `totalDeriv`
of `liftBase (V.phi · · α)` and `liftBase (V.xi · · k)`. -/
theorem prolong3Coeff_eq (V : PdePointVectorField m n)
    (hxi : ContDiff ℝ 3 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.xi p.1 p.2))
    (hphi : ContDiff ℝ 3 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.phi p.1 p.2))
    (w : JetPoint m n 3) (i j l : Fin m) (α : Fin n) :
    V.prolongCoeff 3 w (((JetMultiIndex.single i).addSingle j).addSingle l) α =
      totalDeriv l (totalDeriv j (totalDeriv i (liftBase (fun p ↦ V.phi p.1 p.2 α)))) w -
        ∑ k : Fin m, w.2 (JetMultiIndex.single k) α *
          totalDeriv l (totalDeriv j (totalDeriv i (liftBase (fun p ↦ V.xi p.1 p.2 k)))) w -
        ∑ k : Fin m, w.2 ((JetMultiIndex.single k).addSingle l) α *
          totalDeriv j (totalDeriv i (liftBase (fun p ↦ V.xi p.1 p.2 k))) w -
        ∑ k : Fin m, w.2 ((JetMultiIndex.single k).addSingle j) α *
          totalDeriv l (totalDeriv i (liftBase (fun p ↦ V.xi p.1 p.2 k))) w -
        ∑ k : Fin m, w.2 ((JetMultiIndex.single i).addSingle k) α *
          totalDeriv l (totalDeriv j (liftBase (fun p ↦ V.xi p.1 p.2 k))) w -
        ∑ k : Fin m, w.2 (((JetMultiIndex.single k).addSingle j).addSingle l) α *
          totalDeriv i (liftBase (fun p ↦ V.xi p.1 p.2 k)) w -
        ∑ k : Fin m, w.2 (((JetMultiIndex.single i).addSingle k).addSingle l) α *
          totalDeriv j (liftBase (fun p ↦ V.xi p.1 p.2 k)) w -
        ∑ k : Fin m, w.2 (((JetMultiIndex.single i).addSingle j).addSingle k) α *
          totalDeriv l (liftBase (fun p ↦ V.xi p.1 p.2 k)) w := by
  have hxi2 := hxi.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  have hphi2 := hphi.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  rw [prolongCoeff_addSingle V hxi hphi w ((JetMultiIndex.single i).addSingle j) l α]
  let A : JetPoint m n 2 → ℝ :=
    totalDeriv j (totalDeriv i (liftBase (r := 0) (fun p ↦ V.phi p.1 p.2 α)))
  let B : JetPoint m n 2 → ℝ := fun z ↦ ∑ k : Fin m, z.2 (JetMultiIndex.single k) α *
    totalDeriv j (totalDeriv i (liftBase (r := 0) (fun p ↦ V.xi p.1 p.2 k))) z
  let C : JetPoint m n 2 → ℝ := fun z ↦ ∑ k : Fin m, z.2 ((JetMultiIndex.single k).addSingle j) α *
    totalDeriv i (liftBase (r := 1) (fun p ↦ V.xi p.1 p.2 k)) z
  let D : JetPoint m n 2 → ℝ := fun z ↦ ∑ k : Fin m, z.2 ((JetMultiIndex.single i).addSingle k) α *
    totalDeriv j (liftBase (r := 1) (fun p ↦ V.xi p.1 p.2 k)) z
  have h2 : (fun z : JetPoint m n 2 ↦
      V.prolongCoeff 2 z ((JetMultiIndex.single i).addSingle j) α) =
      fun z ↦ A z - B z - C z - D z :=
    funext fun z ↦ V.prolong2Coeff_eq hxi2 hphi2 z i j α
  have hd_phi : Differentiable ℝ A :=
    differentiable_totalDeriv <| contDiff_iff_contDiffAt.mpr fun _ ↦
      contDiffAt_totalDeriv (contDiff_liftBase_coord hphi α).contDiffAt
  have hd_xi2 : ∀ (r' : ℕ) (c k : Fin m), Differentiable ℝ
      (totalDeriv c (liftBase (r := r') (fun p ↦ V.xi p.1 p.2 k))) := fun r' c k ↦
    differentiable_totalDeriv ((contDiff_liftBase_coord hxi k).of_le (by norm_num))
  have hd_xi3 : ∀ k : Fin m, Differentiable ℝ
      (totalDeriv j (totalDeriv i (liftBase (r := 0) (fun p ↦ V.xi p.1 p.2 k)))) := fun k ↦
    differentiable_totalDeriv <| contDiff_iff_contDiffAt.mpr fun _ ↦
      contDiffAt_totalDeriv (contDiff_liftBase_coord hxi k).contDiffAt
  have hd_sum : ∀ (J' : Fin m → JetMultiIndex m 2) (H : Fin m → JetPoint m n 2 → ℝ),
      (∀ k, Differentiable ℝ (H k)) →
      Differentiable ℝ (fun z : JetPoint m n 2 ↦ ∑ k : Fin m, z.2 (J' k) α * H k z) :=
    fun J' H hH ↦ Differentiable.fun_sum fun k _ ↦
      (jetCoordCLM (J' k) α).differentiable.fun_mul (hH k)
  let z₀ := truncJet (Nat.le_succ 2) w
  have hs1 : Differentiable ℝ B := hd_sum (fun k ↦ JetMultiIndex.single (r := 1) k) _ hd_xi3
  have hs2 : Differentiable ℝ C :=
    hd_sum (fun k ↦ (JetMultiIndex.single k).addSingle j) _ (hd_xi2 1 i)
  have hs3 : Differentiable ℝ D :=
    hd_sum (fun k ↦ (JetMultiIndex.single i).addSingle k) _ (hd_xi2 1 j)
  rw [h2, totalDeriv_sub (F := fun z ↦ A z - B z - C z) (G := D)
      (((hd_phi.sub hs1).sub hs2) z₀) (hs3 z₀),
    totalDeriv_sub (F := fun z ↦ A z - B z) (G := C) ((hd_phi.sub hs1) z₀) (hs2 z₀),
    totalDeriv_sub (F := A) (G := B) (hd_phi z₀) (hs1 z₀)]
  simp only [A, B, C, D]
  rw [totalDeriv_sum_jet_mul l α _ _ w (fun k ↦ hd_xi3 k _),
    totalDeriv_sum_jet_mul l α _ _ w (fun k ↦ hd_xi2 1 i k _),
    totalDeriv_sum_jet_mul l α _ _ w (fun k ↦ hd_xi2 1 j k _)]
  have hshift1 : ∀ (c k : Fin m),
      totalDeriv c (liftBase (r := 1) (fun p ↦ V.xi p.1 p.2 k)) z₀ =
        totalDeriv c (liftBase (r := 2) (fun p ↦ V.xi p.1 p.2 k)) w := fun c k ↦ by
    rw [← totalDeriv_comp_truncJet (Nat.le_succ 1) (liftBase (r := 1) (fun p ↦ V.xi p.1 p.2 k)) w]
    simp only [liftBase_truncJet]
  have hshift2 : ∀ k : Fin m,
      totalDeriv j (totalDeriv i (liftBase (r := 0) (fun p ↦ V.xi p.1 p.2 k))) z₀ =
        totalDeriv j (totalDeriv i (liftBase (r := 1) (fun p ↦ V.xi p.1 p.2 k))) w := fun k ↦ by
    rw [← totalDeriv_comp_truncJet (Nat.le_succ 1)
      (totalDeriv i (liftBase (r := 0) (fun p ↦ V.xi p.1 p.2 k))) w]
    congr 1; funext z
    rw [← totalDeriv_comp_truncJet (Nat.le_succ 0) (liftBase (r := 0) (fun p ↦ V.xi p.1 p.2 k)) z]
    simp only [liftBase_truncJet]
  dsimp only [z₀] at hshift1 hshift2
  simp only [hshift1, hshift2, JetMultiIndex.castLe_addSingle, JetMultiIndex.castLe_single]; ring

/-- Linearity of `prolongCoeff` under addition of `C^r` point vector fields. -/
theorem prolongCoeff_add {V W : PdePointVectorField m n} {r : ℕ}
    (hVxi : ContDiff ℝ (r : ℕ∞ω) (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.xi p.1 p.2))
    (hWxi : ContDiff ℝ (r : ℕ∞ω) (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ W.xi p.1 p.2))
    (hVphi : ContDiff ℝ (r : ℕ∞ω) (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.phi p.1 p.2))
    (hWphi : ContDiff ℝ (r : ℕ∞ω) (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ W.phi p.1 p.2))
    (w : JetPoint m n r) (J : JetMultiIndex m r) (α : Fin n) :
    (V + W).prolongCoeff r w J α = V.prolongCoeff r w J α + W.prolongCoeff r w J α := by
  let w' := jetExtend (Nat.le_succ r) w
  have hw : truncJet (Nat.le_succ r) w' = w := truncJet_jetExtend _ w
  have hle : (multiIndexToList J.val).length ≤ r := by
    rw [length_multiIndexToList, MultiIndex.degree_def]; exact J.property
  have hch : (V + W).characteristic α = fun z ↦ V.characteristic α z + W.characteristic α z := by
    funext z; simp only [characteristic_def, add_phi, add_xi, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]; ring
  have hVW := prolongCoeff_eq_characteristic (V + W) r (hVxi.add hWxi) (hVphi.add hWphi) w' J α
  have hV := prolongCoeff_eq_characteristic V r hVxi hVphi w' J α
  have hW := prolongCoeff_eq_characteristic W r hWxi hWphi w' J α
  rw [hw] at hVW hV hW
  rw [hVW, hV, hW, hch, totalDerivList_add (contDiff_characteristic V hVxi hVphi α)
    (contDiff_characteristic W hWxi hWphi α) _ hle]
  simp only [add_xi, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

/-- Finite-sum linearity of `prolongCoeff` on `C^r` point vector fields. -/
theorem prolongCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → PdePointVectorField m n)
    {r : ℕ}
    (hxi : ∀ a ∈ s, ContDiff ℝ (r : ℕ∞ω) (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ (f a).xi p.1 p.2))
    (hphi : ∀ a ∈ s, ContDiff ℝ (r : ℕ∞ω)
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ (f a).phi p.1 p.2))
    (w : JetPoint m n r) (J : JetMultiIndex m r) (α : Fin n) :
    (∑ a ∈ s, f a).prolongCoeff r w J α = ∑ a ∈ s, (f a).prolongCoeff r w J α := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    have hsum_xi : ContDiff ℝ (r : ℕ∞ω)
        (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ (∑ b ∈ s, f b).xi p.1 p.2) := by
      simpa only [sum_xi] using
        ContDiff.sum fun b hb ↦ hxi b (Finset.mem_cons.mpr (Or.inr hb))
    have hsum_phi : ContDiff ℝ (r : ℕ∞ω)
        (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ (∑ b ∈ s, f b).phi p.1 p.2) := by
      simpa only [sum_phi] using
        ContDiff.sum fun b hb ↦ hphi b (Finset.mem_cons.mpr (Or.inr hb))
    rw [Finset.sum_cons, Finset.sum_cons,
      prolongCoeff_add (hxi a (Finset.mem_cons.mpr (Or.inl rfl))) hsum_xi
        (hphi a (Finset.mem_cons.mpr (Or.inl rfl))) hsum_phi w J α,
      ih (fun b hb ↦ hxi b (Finset.mem_cons.mpr (Or.inr hb)))
        (fun b hb ↦ hphi b (Finset.mem_cons.mpr (Or.inr hb)))]

end Prolongation

/-! ### 3. Prolongation action and on-shell PDE Lie point symmetries -/

section ProlongActionAndSymmetry

variable {m n : ℕ}

/-- `r`-th prolongation action `pr^{(r)} V(Φ)(w) = dΦ_w(ξ(x, u_0), φ^{(r)}(w))`. -/
@[expose] noncomputable def prolongAction (V : PdePointVectorField m n) (r : ℕ)
    (Φ : JetPoint m n r → ℝ) (w : JetPoint m n r) : ℝ :=
  fderiv ℝ Φ w (V.xi w.1 (w.2 0), fun J α ↦ V.prolongCoeff r w J α)

/-- Defining formula for `PdePointVectorField.prolongAction`. -/
theorem prolongAction_def (V : PdePointVectorField m n) (r : ℕ)
    (Φ : JetPoint m n r → ℝ) (w : JetPoint m n r) :
    V.prolongAction r Φ w =
      fderiv ℝ Φ w (V.xi w.1 (w.2 0), fun J α ↦ V.prolongCoeff r w J α) := rfl

section ProlongActionSimp
variable (c : ℝ) (V : PdePointVectorField m n) (r : ℕ) (Φ : JetPoint m n r → ℝ)
  (w : JetPoint m n r)
/-- The prolongation action of the zero vector field vanishes. -/
@[simp] theorem prolongAction_zero_left :
    (0 : PdePointVectorField m n).prolongAction r Φ w = 0 := by
  have hc : (fun J α ↦ (0 : PdePointVectorField m n).prolongCoeff r w J α) = 0 := by ext; simp
  rw [prolongAction_def, zero_xi, hc]; exact map_zero _

/-- The prolongation action on the zero function vanishes. -/
@[simp] theorem prolongAction_zero_right :
    V.prolongAction r (0 : JetPoint m n r → ℝ) w = 0 := by simp [prolongAction_def]

/-- The prolongation action on a constant function vanishes. -/
@[simp] theorem prolongAction_const :
    V.prolongAction r (fun _ : JetPoint m n r ↦ c) w = 0 := by simp [prolongAction_def]

/-- Left scalar homogeneity of the prolongation action. -/
@[simp] theorem prolongAction_smul_left :
    (c • V).prolongAction r Φ w = c * V.prolongAction r Φ w := by
  have hc : (fun J α ↦ (c • V).prolongCoeff r w J α) =
      c • fun J α ↦ V.prolongCoeff r w J α := by ext; simp [smul_eq_mul]
  rw [prolongAction_def, prolongAction_def, smul_xi, hc, ← Prod.smul_mk, map_smul, smul_eq_mul]

/-- Right scalar homogeneity of the prolongation action. -/
@[simp] theorem prolongAction_smul_right :
    V.prolongAction r (fun z ↦ c * Φ z) w = c * V.prolongAction r Φ w := by
  rw [prolongAction_def, prolongAction_def]
  simp only [← smul_eq_mul, ← Pi.smul_def, fderiv_const_smul_field, Pi.smul_apply, smul_apply]
end ProlongActionSimp

/-- Left additivity of `prolongAction` on `C^r` point vector fields. -/
theorem prolongAction_add_left {V W : PdePointVectorField m n} {r : ℕ}
    (hVxi : ContDiff ℝ (r : ℕ∞ω) (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.xi p.1 p.2))
    (hWxi : ContDiff ℝ (r : ℕ∞ω) (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ W.xi p.1 p.2))
    (hVphi : ContDiff ℝ (r : ℕ∞ω) (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.phi p.1 p.2))
    (hWphi : ContDiff ℝ (r : ℕ∞ω) (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ W.phi p.1 p.2))
    (Φ : JetPoint m n r → ℝ) (w : JetPoint m n r) :
    (V + W).prolongAction r Φ w = V.prolongAction r Φ w + W.prolongAction r Φ w := by
  have hc : (fun J α ↦ (V + W).prolongCoeff r w J α) =
      (fun J α ↦ V.prolongCoeff r w J α) + (fun J α ↦ W.prolongCoeff r w J α) := by
    ext J α; exact prolongCoeff_add hVxi hWxi hVphi hWphi w J α
  rw [prolongAction_def, prolongAction_def, prolongAction_def, add_xi, hc, ← Prod.mk_add_mk,
    map_add]

/-- Finite-sum left linearity of `prolongAction` on `C^r` point vector fields. -/
theorem prolongAction_sum_left {ι : Type*} (s : Finset ι) (f : ι → PdePointVectorField m n)
    {r : ℕ}
    (hxi : ∀ a ∈ s, ContDiff ℝ (r : ℕ∞ω) (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ (f a).xi p.1 p.2))
    (hphi : ∀ a ∈ s, ContDiff ℝ (r : ℕ∞ω)
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ (f a).phi p.1 p.2))
    (Φ : JetPoint m n r → ℝ) (w : JetPoint m n r) :
    (∑ a ∈ s, f a).prolongAction r Φ w = ∑ a ∈ s, (f a).prolongAction r Φ w := by
  have hc : (fun J α ↦ (∑ a ∈ s, f a).prolongCoeff r w J α) =
      ∑ a ∈ s, fun J α ↦ (f a).prolongCoeff r w J α := by
    ext J α; simpa [Finset.sum_apply] using prolongCoeff_sum s f hxi hphi w J α
  have hmk : (∑ a ∈ s, (f a).xi w.1 (w.2 0), ∑ a ∈ s, fun J α ↦ (f a).prolongCoeff r w J α) =
      ∑ a ∈ s, ((f a).xi w.1 (w.2 0), fun J α ↦ (f a).prolongCoeff r w J α) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [prolongAction_def, sum_xi, hc, hmk, map_sum]; rfl

/-- Right additivity of `prolongAction` on differentiable jet functions. -/
theorem prolongAction_add_right (V : PdePointVectorField m n) (r : ℕ)
    {Φ Ψ : JetPoint m n r → ℝ} {w : JetPoint m n r}
    (hΦ : DifferentiableAt ℝ Φ w) (hΨ : DifferentiableAt ℝ Ψ w) :
    V.prolongAction r (fun z ↦ Φ z + Ψ z) w =
      V.prolongAction r Φ w + V.prolongAction r Ψ w := by
  rw [prolongAction_def, fderiv_fun_add hΦ hΨ, add_apply]; rfl

end ProlongActionAndSymmetry

end PdePointVectorField

section PdeSymmetry

variable {m n : ℕ}

/-- On-shell infinitesimal Lie point symmetry predicate for a scalar PDE `Δ(w) = 0` on
`U ⊆ ℝᵐ × ℝⁿ`: `Δ(w) = 0 → pr^{(r)} V(Δ)(w) = 0` whenever `(w.1, w.2 0) ∈ U`. -/
@[expose] def IsPdePointSymmetryOn (U : Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (V : PdePointVectorField m n) (r : ℕ) (Δ : JetPoint m n r → ℝ) : Prop :=
  ∀ w : JetPoint m n r, (w.1, w.2 0) ∈ U → Δ w = 0 → V.prolongAction r Δ w = 0

/-- Characterization of `IsPdePointSymmetryOn`. -/
theorem isPdePointSymmetryOn_iff (U : Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (V : PdePointVectorField m n) (r : ℕ) (Δ : JetPoint m n r → ℝ) :
    IsPdePointSymmetryOn U V r Δ ↔
      ∀ w : JetPoint m n r, (w.1, w.2 0) ∈ U → Δ w = 0 → V.prolongAction r Δ w = 0 := Iff.rfl

/-- The zero point vector field is an infinitesimal symmetry of every PDE. -/
theorem isPdePointSymmetryOn_zero (U : Set ((Fin m → ℝ) × (Fin n → ℝ))) (r : ℕ)
    (Δ : JetPoint m n r → ℝ) : IsPdePointSymmetryOn U (0 : PdePointVectorField m n) r Δ :=
  fun _ _ _ ↦ by simp

/-- Scalar multiples preserve PDE point symmetries. -/
theorem IsPdePointSymmetryOn.smul {U : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    {V : PdePointVectorField m n} {r : ℕ} {Δ : JetPoint m n r → ℝ}
    (hV : IsPdePointSymmetryOn U V r Δ) (c : ℝ) :
    IsPdePointSymmetryOn U (c • V) r Δ := fun w hw hΔ ↦ by
  simp only [PdePointVectorField.prolongAction_smul_left, hV w hw hΔ, mul_zero]

/-- Sum of two `C^r` PDE point symmetries is a PDE point symmetry. -/
theorem IsPdePointSymmetryOn.add {U : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    {V W : PdePointVectorField m n} {r : ℕ} {Δ : JetPoint m n r → ℝ}
    (hV : IsPdePointSymmetryOn U V r Δ) (hW : IsPdePointSymmetryOn U W r Δ)
    (hVxi : ContDiff ℝ (r : ℕ∞ω) (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.xi p.1 p.2))
    (hWxi : ContDiff ℝ (r : ℕ∞ω) (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ W.xi p.1 p.2))
    (hVphi : ContDiff ℝ (r : ℕ∞ω) (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ V.phi p.1 p.2))
    (hWphi : ContDiff ℝ (r : ℕ∞ω) (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ W.phi p.1 p.2)) :
    IsPdePointSymmetryOn U (V + W) r Δ := fun w hw hΔ ↦ by
  rw [PdePointVectorField.prolongAction_add_left hVxi hWxi hVphi hWphi Δ w, hV w hw hΔ,
    hW w hw hΔ, add_zero]

/-- Finite sums of `C^r` PDE point symmetries are PDE point symmetries. -/
theorem isPdePointSymmetryOn_sum {ι : Type*} (s : Finset ι)
    (U : Set ((Fin m → ℝ) × (Fin n → ℝ))) (f : ι → PdePointVectorField m n) {r : ℕ}
    (Δ : JetPoint m n r → ℝ) (hf : ∀ a ∈ s, IsPdePointSymmetryOn U (f a) r Δ)
    (hxi : ∀ a ∈ s, ContDiff ℝ (r : ℕ∞ω) (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ (f a).xi p.1 p.2))
    (hphi : ∀ a ∈ s, ContDiff ℝ (r : ℕ∞ω)
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ (f a).phi p.1 p.2)) :
    IsPdePointSymmetryOn U (∑ a ∈ s, f a) r Δ := fun w hw hΔ ↦ by
  rw [PdePointVectorField.prolongAction_sum_left s f hxi hphi Δ w]
  exact Finset.sum_eq_zero fun a ha ↦ hf a ha w hw hΔ

end PdeSymmetry

/-! ### 4. Nontrivial positive and negative witnesses on the 1D heat equation -/

section HeatWitnesses

/-- The 1D heat equation `u_1 - u_{00} = 0` (`u_t - u_{xx} = 0`) on `JetPoint 2 1 2`. -/
@[expose] def heatEquationPde (w : JetPoint 2 1 2) : ℝ :=
  w.2 (JetMultiIndex.single 1) 0 - w.2 ((JetMultiIndex.single 0).addSingle 0) 0

/-- Defining formula for `heatEquationPde`. -/
theorem heatEquationPde_def (w : JetPoint 2 1 2) :
    heatEquationPde w =
      w.2 (JetMultiIndex.single 1) 0 - w.2 ((JetMultiIndex.single 0).addSingle 0) 0 := rfl

private lemma prolongAction_heatEquationPde (V : PdePointVectorField 2 1) (w : JetPoint 2 1 2) :
    V.prolongAction 2 heatEquationPde w =
      V.prolongCoeff 2 w (JetMultiIndex.single 1) 0 -
        V.prolongCoeff 2 w ((JetMultiIndex.single 0).addSingle 0) 0 := by
  let L := jetCoordCLM (m := 2) (n := 1) (r := 2) (JetMultiIndex.single 1) 0 -
    jetCoordCLM (m := 2) (n := 1) (r := 2) ((JetMultiIndex.single 0).addSingle 0) 0
  have hL : heatEquationPde = ⇑L := rfl
  rw [PdePointVectorField.prolongAction_def, hL, L.fderiv]; rfl

private lemma prolongCoeff_2_single (V : PdePointVectorField 2 1) (w : JetPoint 2 1 2)
    (i : Fin 2) :
    V.prolongCoeff 2 w (JetMultiIndex.single i) 0 =
      totalDeriv i (liftBase (r := 0) (fun p ↦ V.phi p.1 p.2 0)) (truncJet (Nat.le_succ 1) w) -
        ∑ k : Fin 2, w.2 (JetMultiIndex.single k) 0 *
          totalDeriv i (liftBase (r := 0) (fun p ↦ V.xi p.1 p.2 k))
            (truncJet (Nat.le_succ 1) w) := by
  rw [show (JetMultiIndex.single (r := 1) i : JetMultiIndex 2 2) =
      (JetMultiIndex.single (r := 0) i).castLe (Nat.le_succ 1) from rfl,
    PdePointVectorField.prolongCoeff_castLe, PdePointVectorField.prolong1Coeff_eq]
  simp

private lemma totalDeriv_totalDeriv_clm {m n r : ℕ} (i j : Fin m)
    (L : (Fin m → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ) (w : JetPoint m n (r + 2)) :
    totalDeriv i (totalDeriv j (liftBase (r := r) L)) w =
      L (0, w.2 ((JetMultiIndex.single j).addSingle i)) := by
  rw [totalDeriv_totalDeriv_liftBase i j L.contDiff.contDiffAt]
  have hf : fderiv ℝ (⇑L) = fun _ ↦ L := funext fun _ ↦ L.fderiv
  rw [hf]; simp

private lemma hasFDerivAt_clm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (p : E) :
    HasFDerivAt (fun q : E ↦ (L q) ^ 2) ((2 * L p) • L) p := by
  have hm := (L.hasFDerivAt (x := p)).fun_mul (L.hasFDerivAt (x := p))
  rw [show (fun q : E ↦ L q * L q) = fun q ↦ (L q) ^ 2 from funext fun q ↦ (pow_two _).symm]
    at hm
  convert hm using 1
  exact ContinuousLinearMap.ext fun v ↦ by simp [two_mul, add_mul]

private lemma snd_fderiv_clm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (z u : E) :
    fderiv ℝ (fderiv ℝ (fun p : E ↦ (L p) ^ 2)) z u u = 2 * (L u) ^ 2 := by
  have heq : fderiv ℝ (fun p : E ↦ (L p) ^ 2) = fun p ↦ (2 * L p) • L :=
    funext fun p ↦ (hasFDerivAt_clm_sq L p).fderiv
  rw [heq, (((L.hasFDerivAt (x := z)).const_mul 2).smul_const L).fderiv]
  simp [pow_two]; ring

/-- Spatial translation generator `∂_{x^0}` on `ℝ² × ℝ`. -/
@[expose] def heatSpaceTrans : PdePointVectorField 2 1 := PdePointVectorField.indepBasis 0

/-- Dependent-variable scaling generator `u ∂_u` on `ℝ² × ℝ`. -/
@[expose] def heatDepScale : PdePointVectorField 2 1 := PdePointVectorField.vertical (fun _ u ↦ u)

/-- Parabolic space-time scaling generator `x^0 ∂_{x^0} + 2 x^1 ∂_{x^1}` on `ℝ² × ℝ`. -/
@[expose] def heatSpaceTimeScale : PdePointVectorField 2 1 :=
  ⟨fun x _ ↦ ![x 0, 2 * x 1], fun _ _ ↦ 0⟩

/-- Nonlinear vertical generator `u² ∂_u` on `ℝ² × ℝ` (non-symmetry witness). -/
@[expose] def heatSqVertical : PdePointVectorField 2 1 :=
  PdePointVectorField.vertical (fun _ u _ ↦ (u 0) ^ 2)

/-- Positive witness: `∂_{x^0}` is a Lie point symmetry of the 1D heat equation. -/
theorem isPdePointSymmetryOn_heatSpaceTrans :
    IsPdePointSymmetryOn Set.univ heatSpaceTrans 2 heatEquationPde := by
  intro w _ _
  rw [prolongAction_heatEquationPde, prolongCoeff_2_single,
    heatSpaceTrans.prolong2Coeff_eq contDiff_const contDiff_const]
  simp [heatSpaceTrans, liftBase_const_fun, totalDeriv_const_fun]

/-- Positive witness: `u ∂_u` is a Lie point symmetry of the 1D heat equation. -/
theorem isPdePointSymmetryOn_heatDepScale :
    IsPdePointSymmetryOn Set.univ heatDepScale 2 heatEquationPde := by
  intro w _ hw
  let L : (Fin 2 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))
  have hphi : ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ heatDepScale.phi p.1 p.2) :=
    (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 1 → ℝ)).contDiff
  have hL : (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ heatDepScale.phi p.1 p.2 0) = L := rfl
  have h1 : heatDepScale.prolongCoeff 2 w (JetMultiIndex.single 1) 0 =
      w.2 (JetMultiIndex.single 1) 0 := by
    rw [prolongCoeff_2_single, hL, totalDeriv_liftBase 1 L.differentiableAt, L.fderiv]
    simp [heatDepScale, L, liftBase_const_fun]
  have h2 : heatDepScale.prolongCoeff 2 w ((JetMultiIndex.single 0).addSingle 0) 0 =
      w.2 ((JetMultiIndex.single 0).addSingle 0) 0 := by
    rw [heatDepScale.prolong2Coeff_eq contDiff_const hphi, hL, totalDeriv_totalDeriv_clm]
    simp [heatDepScale, L, liftBase_const_fun, totalDeriv_const_fun]
  rw [prolongAction_heatEquationPde, h1, h2]; exact hw

/-- Positive witness: `x^0 ∂_{x^0} + 2 x^1 ∂_{x^1}` is a Lie point symmetry of the 1D heat
equation. -/
theorem isPdePointSymmetryOn_heatSpaceTimeScale :
    IsPdePointSymmetryOn Set.univ heatSpaceTimeScale 2 heatEquationPde := by
  intro w _ hw
  let L0 : (Fin 2 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))
  let L1 : (Fin 2 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (2 : ℝ) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ)))
  have hxi0 : (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ heatSpaceTimeScale.xi p.1 p.2 0) = L0 := by
    funext p; simp [heatSpaceTimeScale, L0]
  have hxi1 : (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ heatSpaceTimeScale.xi p.1 p.2 1) = L1 := by
    funext p; simp [heatSpaceTimeScale, L1]
  have hxi : ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ heatSpaceTimeScale.xi p.1 p.2) :=
    contDiff_pi.mpr fun k ↦ by
      fin_cases k
      · simpa [hxi0] using L0.contDiff
      · simpa [hxi1] using L1.contDiff
  have hphi0 : (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ heatSpaceTimeScale.phi p.1 p.2 0) = 0 := rfl
  have h1 : heatSpaceTimeScale.prolongCoeff 2 w (JetMultiIndex.single 1) 0 =
      -2 * w.2 (JetMultiIndex.single 1) 0 := by
    rw [prolongCoeff_2_single, hphi0, liftBase_zero_fun]
    simp only [Fin.sum_univ_two, hxi0, hxi1, totalDeriv_const_fun]
    rw [totalDeriv_liftBase 1 L0.differentiableAt, totalDeriv_liftBase 1 L1.differentiableAt,
      L0.fderiv, L1.fderiv]
    simp [L0, L1]; ring
  have h2 : heatSpaceTimeScale.prolongCoeff 2 w ((JetMultiIndex.single 0).addSingle 0) 0 =
      -2 * w.2 ((JetMultiIndex.single 0).addSingle 0) 0 := by
    rw [heatSpaceTimeScale.prolong2Coeff_eq hxi contDiff_const, hphi0, liftBase_zero_fun]
    simp only [Fin.sum_univ_two, hxi0, hxi1, totalDeriv_const_fun]
    rw [totalDeriv_totalDeriv_clm, totalDeriv_totalDeriv_clm,
      totalDeriv_liftBase 0 L0.differentiableAt, totalDeriv_liftBase 0 L1.differentiableAt,
      L0.fderiv, L1.fderiv]
    simp [L0, L1]; ring
  rw [prolongAction_heatEquationPde, h1, h2]
  have hw' : w.2 (JetMultiIndex.single 1) 0 - w.2 ((JetMultiIndex.single 0).addSingle 0) 0 = 0 := hw
  linear_combination -2 * hw'

/-- Negative witness: `u² ∂_u` fails to be a Lie point symmetry of the 1D heat equation along
the 2-jet of the linear solution `u(x) = x 0` at `0`. -/
theorem not_isPdePointSymmetryOn_heatSqVertical :
    ¬ IsPdePointSymmetryOn Set.univ heatSqVertical 2 heatEquationPde := by
  intro h
  let u : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ x 0
  let w0 := jetLift 2 1 2 u 0
  let px0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  have hu0 : (fun y : Fin 2 → ℝ ↦ u y 0) = px0 := rfl
  have hw0_1 : w0.2 (JetMultiIndex.single 1) 0 = 0 := by
    have hl : multiIndexToList (JetMultiIndex.single (m := 2) (r := 1) 1).val = [1] := by
      rw [multiIndexToList_def]; simp [List.finRange_succ]
    rw [jetLift_snd, iteratedCoordDeriv_eq_iteratedFDerivAlong, hl, hu0]
    simp [px0, TauCeti.iteratedFDerivAlong_cons_apply]
  have hw0_0 : w0.2 (JetMultiIndex.single 0) 0 = 1 := by
    have hl : multiIndexToList (JetMultiIndex.single (m := 2) (r := 1) 0).val = [0] := by
      rw [multiIndexToList_def]; simp [List.finRange_succ]
    rw [jetLift_snd, iteratedCoordDeriv_eq_iteratedFDerivAlong, hl, hu0]
    simp [px0, TauCeti.iteratedFDerivAlong_cons_apply]
  have hw0_00 : w0.2 ((JetMultiIndex.single 0).addSingle 0) 0 = 0 := by
    have hl : multiIndexToList ((JetMultiIndex.single (m := 2) (r := 0) 0).addSingle 0).val =
        [0, 0] := by
      rw [multiIndexToList_def]; simp [List.finRange_succ]
    rw [jetLift_snd, iteratedCoordDeriv_eq_iteratedFDerivAlong, hl, hu0]
    simp [px0, TauCeti.iteratedFDerivAlong_cons_apply]
  have hact := h w0 (Set.mem_univ _) (by rw [heatEquationPde_def, hw0_1, hw0_00, sub_zero])
  let pU : (Fin 2 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))
  have hphi_eq : (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ heatSqVertical.phi p.1 p.2 0) =
      fun p ↦ (pU p) ^ 2 := funext fun p ↦ by simp [heatSqVertical, pU]
  have hphi : ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ heatSqVertical.phi p.1 p.2) :=
    contDiff_pi.mpr fun α ↦ by
      have : α = 0 := Fin.fin_one_eq_zero α
      subst this; rw [hphi_eq]; exact pU.contDiff.pow 2
  have h00 : w0.2 0 0 = 0 := by simp [w0, u]
  have h1 : heatSqVertical.prolongCoeff 2 w0 (JetMultiIndex.single 1) 0 = 0 := by
    let z₁ := truncJet (Nat.le_succ 1) w0
    have hd1 : DifferentiableAt ℝ (fun p ↦ (pU p) ^ 2) (z₁.1, z₁.2 0) :=
      (hasFDerivAt_clm_sq pU (z₁.1, z₁.2 0)).differentiableAt
    rw [prolongCoeff_2_single, hphi_eq, totalDeriv_liftBase 1 hd1,
      (hasFDerivAt_clm_sq pU (z₁.1, z₁.2 0)).fderiv]
    simp [heatSqVertical, pU, z₁, h00, liftBase_const_fun]
  have h2 : heatSqVertical.prolongCoeff 2 w0 ((JetMultiIndex.single 0).addSingle 0) 0 = 2 := by
    rw [heatSqVertical.prolong2Coeff_eq contDiff_const hphi, hphi_eq,
      totalDeriv_totalDeriv_liftBase 0 0 (pU.contDiff.pow 2).contDiffAt,
      snd_fderiv_clm_sq pU (w0.1, w0.2 0) (Pi.single 0 1, w0.2 (JetMultiIndex.single 0)),
      (hasFDerivAt_clm_sq pU (w0.1, w0.2 0)).fderiv]
    simp [heatSqVertical, pU, h00, hw0_0, liftBase_const_fun, totalDeriv_const_fun]
  rw [prolongAction_heatEquationPde, h1, h2] at hact; norm_num at hact

end HeatWitnesses

end Manifold
