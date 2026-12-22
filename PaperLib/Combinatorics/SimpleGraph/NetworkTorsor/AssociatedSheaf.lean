/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.NetworkTorsor.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Associated Vector Spaces and Associated Vector Sheaves of Network Torsors

Given a right $G$-torsor $P$ and a $k$-linear representation $\rho : G \to \mathrm{GL}(F)$,
the associated vector space (balanced product) $P \times_\rho F$ is the quotient of $P \times F$
by $(p_1, w_1) \sim (p_2, w_2) \iff w_1 = \rho(\langle p_1, p_2 \rangle)(w_2)$. Twisting a
network $G$-torsor $\mathcal{P}$ on a simple graph $X$ by $\rho$ yields the associated vector
sheaf $\mathcal{P} \times_\rho F$, whose global sections form a $k$-module functorial under
network $G$-torsor morphisms and isomorphisms.

All public declarations live in `namespace PaperLib` and are proved under standard Lean axioms.

## Main definitions

* **Associated vector spaces (`PaperLib.Representation.AssociatedFiber`)**:
  `PaperLib.Representation.associatedSetoid`,
  `PaperLib.Representation.AssociatedFiber`,
  `PaperLib.Representation.AssociatedFiber.mk`,
  `PaperLib.Representation.AssociatedFiber.instAddCommGroup`,
  `PaperLib.Representation.AssociatedFiber.instModule`,
  `PaperLib.Representation.AssociatedFiber.pointEquiv`,
  `PaperLib.Representation.AssociatedFiber.trivialEquiv`,
  `PaperLib.Representation.AssociatedFiber.map`,
  `PaperLib.Representation.AssociatedFiber.congr`,
  `PaperLib.Representation.AssociatedFiber.instModuleFinite`.
* **Associated vector sheaves (`PaperLib.SimpleGraph.NetworkTorsor.associatedSheaf`)**:
  `PaperLib.SimpleGraph.NetworkTorsor.associatedRes`,
  `PaperLib.SimpleGraph.NetworkTorsor.associatedSheaf`,
  `PaperLib.SimpleGraph.NetworkSheaf.Section.instAddCommGroupAssociatedSheaf`,
  `PaperLib.SimpleGraph.NetworkSheaf.Section.instModuleAssociatedSheaf`,
  `PaperLib.SimpleGraph.NetworkTorsor.Hom.associatedSheafHom`,
  `PaperLib.SimpleGraph.NetworkTorsor.Hom.associatedSheafSectionMap`,
  `PaperLib.SimpleGraph.NetworkTorsor.Iso.associatedSheafIso`,
  `PaperLib.SimpleGraph.NetworkTorsor.associatedSheafSectionEquiv`.

## Main results

* **Group torsor difference**: `PaperLib.MulOpposite.group_rightTorsorDiff`.
* **Associated vector space properties**:
  `PaperLib.Representation.associatedSetoid_iff`,
  `PaperLib.Representation.AssociatedFiber.mk_eq_mk`,
  `PaperLib.Representation.AssociatedFiber.ind`,
  `PaperLib.Representation.AssociatedFiber.exists_mk`,
  `PaperLib.Representation.AssociatedFiber.mk_rightAction`,
  `PaperLib.Representation.AssociatedFiber.mk_zero`,
  `PaperLib.Representation.AssociatedFiber.mk_add`,
  `PaperLib.Representation.AssociatedFiber.mk_add_self`,
  `PaperLib.Representation.AssociatedFiber.mk_neg`,
  `PaperLib.Representation.AssociatedFiber.mk_sub`,
  `PaperLib.Representation.AssociatedFiber.mk_smul`,
  `PaperLib.Representation.AssociatedFiber.pointEquiv_mk`,
  `PaperLib.Representation.AssociatedFiber.pointEquiv_symm_apply`,
  `PaperLib.Representation.AssociatedFiber.map_mk`,
  `PaperLib.Representation.AssociatedFiber.map_id`,
  `PaperLib.Representation.AssociatedFiber.map_comp`,
  `PaperLib.Representation.AssociatedFiber.congr_apply`,
  `PaperLib.Representation.AssociatedFiber.congr_symm_apply`,
  `PaperLib.Representation.AssociatedFiber.finrank_eq`,
  `PaperLib.Representation.AssociatedFiber.trivialEquiv_mk`,
  `PaperLib.Representation.AssociatedFiber.trivialEquiv_symm_apply`.
* **Associated vector sheaf functoriality**:
  `PaperLib.SimpleGraph.NetworkTorsor.associatedRes_mk`,
  `PaperLib.SimpleGraph.NetworkTorsor.associatedSheaf_vertexStalk`,
  `PaperLib.SimpleGraph.NetworkTorsor.associatedSheaf_edgeStalk`,
  `PaperLib.SimpleGraph.NetworkTorsor.associatedSheaf_res`,
  `PaperLib.SimpleGraph.NetworkSheaf.Section.add_val`,
  `PaperLib.SimpleGraph.NetworkSheaf.Section.zero_val`,
  `PaperLib.SimpleGraph.NetworkSheaf.Section.neg_val`,
  `PaperLib.SimpleGraph.NetworkSheaf.Section.sub_val`,
  `PaperLib.SimpleGraph.NetworkSheaf.Section.smul_val`,
  `PaperLib.SimpleGraph.NetworkTorsor.Hom.associatedSheafHom_mapV`,
  `PaperLib.SimpleGraph.NetworkTorsor.Hom.associatedSheafHom_mapE`,
  `PaperLib.SimpleGraph.NetworkTorsor.Hom.associatedSheafSectionMap_apply_val`,
  `PaperLib.SimpleGraph.NetworkTorsor.Hom.associatedSheafSectionMap_id`,
  `PaperLib.SimpleGraph.NetworkTorsor.Hom.associatedSheafSectionMap_comp`,
  `PaperLib.SimpleGraph.NetworkTorsor.associatedSheafSectionEquiv_apply_val`,
  `PaperLib.SimpleGraph.NetworkTorsor.associatedSheafSectionEquiv_symm_apply_val`,
  `PaperLib.SimpleGraph.NetworkTorsor.associatedSheafSectionEquiv_refl`,
  `PaperLib.SimpleGraph.NetworkTorsor.associatedSheafSectionEquiv_trans`.

## References

* G. E. Bredon, *Sheaf Theory*, 2nd ed., Springer, New York, 1997,
  doi:10.1007/978-1-4612-0647-7.
* T. Sunada, *Topological Crystallography*, Springer, Tokyo, 2012,
  doi:10.1007/978-4-431-54177-6.
* A. Singer, *Angular synchronization by eigenvectors and semidefinite programming*, Applied and
  Computational Harmonic Analysis **30** (2010), no. 1, 20–36,
  doi:10.1016/j.acha.2010.02.001.
* J. Hansen and R. Ghrist, *Toward a spectral theory of cellular sheaves*, Journal of Applied and
  Computational Topology **3** (2019), no. 4, 315–358, doi:10.1007/s41468-019-00038-7.
* Daiyuan Li, Shreya Arya, Robert Ghrist, *Learning from Frustration: Torsor CNNs on Graphs*,
  arXiv:2510.23288 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

universe u v w x y z v₁ v₂ v₃ w₁ w₂ w₃

open scoped RightActions Sym2 PaperLib.MulOpposite

namespace MulOpposite

/-- In a group `G` viewed as a right `G`-torsor, the right-torsor difference from `g₁` to `g₂`
is `g₁⁻¹ * g₂`. -/
@[simp, grind =]
theorem group_rightTorsorDiff {G : Type*} [Group G] (g₁ g₂ : G) :
    rightTorsorDiff g₁ g₂ = g₁⁻¹ * g₂ := by
  rw [rightTorsorDiff_def, MulOpposite.group_op_sdiv, _root_.MulOpposite.unop_op]

end MulOpposite

/-! ### Associated Vector Spaces of Right $G$-Torsors -/

namespace Representation

open _root_.Representation

section AssociatedFiber

variable {k G : Type*} [CommRing k] [Group G]

/-- The equivalence relation on `P × F` identifying `(p₁, w₁)` and `(p₂, w₂)` whenever
`w₁ = ρ (rightTorsorDiff p₁ p₂) w₂`, i.e., `(p <• g, w) ≈ (p, ρ g w)`. -/
@[expose] def associatedSetoid (P : Type*) {F : Type*} [_root_.Torsor Gᵐᵒᵖ P]
    [AddCommGroup F] [Module k F] (ρ : _root_.Representation k G F) : Setoid (P × F) where
  r x y := x.2 = ρ (rightTorsorDiff x.1 y.1) y.2
  iseqv :=
    { refl := fun x ↦ by
        rw [rightTorsorDiff_self, map_one, one_apply_eq_self]
      symm := fun {x y} h ↦ by
        rw [h, ← mul_apply_eq_comp, ← map_mul, rightTorsorDiff_trans,
          rightTorsorDiff_self, map_one, one_apply_eq_self]
      trans := fun {x y z} h₁ h₂ ↦ by
        rw [h₁, h₂, ← mul_apply_eq_comp, ← map_mul, rightTorsorDiff_trans] }

@[simp]
theorem associatedSetoid_iff {P F : Type*} [_root_.Torsor Gᵐᵒᵖ P]
    [AddCommGroup F] [Module k F] (ρ : _root_.Representation k G F) (x y : P × F) :
    (associatedSetoid P ρ).r x y ↔ x.2 = ρ (rightTorsorDiff x.1 y.1) y.2 :=
  Iff.rfl

/-- The associated vector space (balanced product) `P ×_ρ F` of a right `G`-torsor `P`
and a `k`-linear representation `ρ : Representation k G F`. -/
@[expose] def AssociatedFiber (P : Type*) {F : Type*} [_root_.Torsor Gᵐᵒᵖ P]
    [AddCommGroup F] [Module k F] (ρ : _root_.Representation k G F) : Type _ :=
  Quotient (associatedSetoid P ρ)

namespace AssociatedFiber

section Operations

variable {P F : Type*} [_root_.Torsor Gᵐᵒᵖ P] [AddCommGroup F] [Module k F]

/-- Canonical quotient constructor `mk p w` representing `[p, w] ∈ P ×_ρ F`. -/
@[expose] def mk {ρ : _root_.Representation k G F} (p : P) (w : F) : AssociatedFiber P ρ :=
  Quotient.mk (associatedSetoid P ρ) (p, w)

@[simp, grind =]
theorem mk_eq_mk {ρ : _root_.Representation k G F} {p₁ p₂ : P} {w₁ w₂ : F} :
    (mk p₁ w₁ : AssociatedFiber P ρ) = mk p₂ w₂ ↔
      w₁ = ρ (rightTorsorDiff p₁ p₂) w₂ :=
  Quotient.eq'

/-- Induction principle for `AssociatedFiber P ρ`. -/
@[elab_as_elim, cases_eliminator, induction_eliminator]
theorem ind {ρ : _root_.Representation k G F} {motive : AssociatedFiber P ρ → Prop}
    (h : ∀ (p : P) (w : F), motive (mk p w)) :
    ∀ x : AssociatedFiber P ρ, motive x :=
  Quotient.ind <| Prod.rec h

/-- Every element of `AssociatedFiber P ρ` has a representative `mk p w`. -/
theorem exists_mk {ρ : _root_.Representation k G F} (x : AssociatedFiber P ρ) :
    ∃ (p : P) (w : F), x = mk p w :=
  Quotient.inductionOn x fun ⟨p, w⟩ ↦ ⟨p, w, rfl⟩

/-- Balancing relation in `AssociatedFiber P ρ`: shifting the torsor point on the right by `g`
acts on the fiber vector by `ρ g`. -/
@[simp, grind =]
theorem mk_rightAction {ρ : _root_.Representation k G F} (p : P) (g : G) (w : F) :
    (mk (p <• g) w : AssociatedFiber P ρ) = mk p (ρ g w) := by
  rw [mk_eq_mk, rightTorsorDiff_rightAction_left, rightTorsorDiff_self, mul_one,
    inv_self_apply]

/-- Choice-free additive commutative group structure on `AssociatedFiber P ρ`. -/
noncomputable instance instAddCommGroup {ρ : _root_.Representation k G F} :
    AddCommGroup (AssociatedFiber P ρ) where
  add := Quotient.lift₂
    (fun (x y : P × F) ↦ mk x.1 (x.2 + ρ (rightTorsorDiff x.1 y.1) y.2))
    (fun x y x' y' h₁ h₂ ↦ by
      rcases x with ⟨p₁, w₁⟩
      rcases y with ⟨p₂, w₂⟩
      rcases x' with ⟨p₁', w₁'⟩
      rcases y' with ⟨p₂', w₂'⟩
      change w₁ = ρ (rightTorsorDiff p₁ p₁') w₁' at h₁
      change w₂ = ρ (rightTorsorDiff p₂ p₂') w₂' at h₂
      rw [mk_eq_mk]
      have hdiff : rightTorsorDiff p₁ p₁' * rightTorsorDiff p₁' p₂' =
          rightTorsorDiff p₁ p₂ * rightTorsorDiff p₂ p₂' := by
        rw [rightTorsorDiff_trans, rightTorsorDiff_trans]
      calc
        w₁ + ρ (rightTorsorDiff p₁ p₂) w₂
            = ρ (rightTorsorDiff p₁ p₁') w₁' +
                ρ (rightTorsorDiff p₁ p₂) (ρ (rightTorsorDiff p₂ p₂') w₂') := by
              rw [h₁, h₂]
        _ = ρ (rightTorsorDiff p₁ p₁') w₁' +
              ρ (rightTorsorDiff p₁ p₂ * rightTorsorDiff p₂ p₂') w₂' := by
              rw [map_mul, mul_apply_eq_comp]
        _ = ρ (rightTorsorDiff p₁ p₁') w₁' +
              ρ (rightTorsorDiff p₁ p₁' * rightTorsorDiff p₁' p₂') w₂' := by
              rw [hdiff]
        _ = ρ (rightTorsorDiff p₁ p₁')
              (w₁' + ρ (rightTorsorDiff p₁' p₂') w₂') := by
              rw [map_add, map_mul, mul_apply_eq_comp])
  zero := mk (Classical.arbitrary P) 0
  neg := Quotient.lift
    (fun (x : P × F) ↦ mk x.1 (-x.2))
    (fun x y h ↦ by
      rcases x with ⟨p₁, w₁⟩
      rcases y with ⟨p₂, w₂⟩
      change w₁ = ρ (rightTorsorDiff p₁ p₂) w₂ at h
      rw [mk_eq_mk, map_neg, h])
  nsmul n := Quotient.lift
    (fun (x : P × F) ↦ mk x.1 (n • x.2))
    (fun x y h ↦ by
      rcases x with ⟨p₁, w₁⟩
      rcases y with ⟨p₂, w₂⟩
      change w₁ = ρ (rightTorsorDiff p₁ p₂) w₂ at h
      rw [mk_eq_mk, map_nsmul, h])
  zsmul z := Quotient.lift
    (fun (x : P × F) ↦ mk x.1 (z • x.2))
    (fun x y h ↦ by
      rcases x with ⟨p₁, w₁⟩
      rcases y with ⟨p₂, w₂⟩
      change w₁ = ρ (rightTorsorDiff p₁ p₂) w₂ at h
      rw [mk_eq_mk, map_zsmul, h])
  add_assoc x y z := by
    induction x with
    | _ p₁ w₁ =>
      induction y with
      | _ p₂ w₂ =>
        induction z with
        | _ p₃ w₃ =>
          change mk p₁ ((w₁ + ρ (rightTorsorDiff p₁ p₂) w₂) +
              ρ (rightTorsorDiff p₁ p₃) w₃) =
            mk p₁ (w₁ + ρ (rightTorsorDiff p₁ p₂)
              (w₂ + ρ (rightTorsorDiff p₂ p₃) w₃))
          rw [map_add, ← mul_apply_eq_comp, ← map_mul, rightTorsorDiff_trans,
            add_assoc]
  zero_add x := by
    induction x with
    | _ p w =>
      have hz : (mk (Classical.arbitrary P) 0 : AssociatedFiber P ρ) = mk p 0 := by
        rw [mk_eq_mk, map_zero]
      change Quotient.lift₂ _ _ (mk (Classical.arbitrary P) 0) (mk p w) = mk p w
      rw [hz]
      change mk p (0 + ρ (rightTorsorDiff p p) w) = mk p w
      rw [rightTorsorDiff_self, map_one, one_apply_eq_self, zero_add]
  add_zero x := by
    induction x with
    | _ p w =>
      have hz : (mk (Classical.arbitrary P) 0 : AssociatedFiber P ρ) = mk p 0 := by
        rw [mk_eq_mk, map_zero]
      change Quotient.lift₂ _ _ (mk p w) (mk (Classical.arbitrary P) 0) = mk p w
      rw [hz]
      change mk p (w + ρ (rightTorsorDiff p p) 0) = mk p w
      rw [map_zero, add_zero]
  nsmul_zero x := by
    induction x with
    | _ p w =>
      change mk p (0 • w) = mk (Classical.arbitrary P) 0
      rw [zero_nsmul, mk_eq_mk, map_zero]
  nsmul_succ n x := by
    induction x with
    | _ p w =>
      change mk p ((n + 1) • w) = mk p (n • w + ρ (rightTorsorDiff p p) w)
      rw [rightTorsorDiff_self, map_one, one_apply_eq_self, succ_nsmul]
  zsmul_zero' x := by
    induction x with
    | _ p w =>
      change mk p ((0 : ℤ) • w) = mk (Classical.arbitrary P) 0
      rw [zero_zsmul, mk_eq_mk, map_zero]
  zsmul_succ' n x := by
    induction x with
    | _ p w =>
      change mk p (((n.succ : ℕ) : ℤ) • w) =
        mk p ((n : ℤ) • w + ρ (rightTorsorDiff p p) w)
      rw [rightTorsorDiff_self, map_one, one_apply_eq_self, natCast_zsmul,
        natCast_zsmul, succ_nsmul]
  zsmul_neg' n x := by
    induction x with
    | _ p w =>
      change mk p (Int.negSucc n • w) = mk p (-(((n.succ : ℕ) : ℤ) • w))
      rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
  neg_add_cancel x := by
    induction x with
    | _ p w =>
      change mk p (-w + ρ (rightTorsorDiff p p) w) = mk (Classical.arbitrary P) 0
      rw [rightTorsorDiff_self, map_one, one_apply_eq_self, neg_add_cancel,
        mk_eq_mk, map_zero]
  add_comm x y := by
    induction x with
    | _ p₁ w₁ =>
      induction y with
      | _ p₂ w₂ =>
        change mk p₁ (w₁ + ρ (rightTorsorDiff p₁ p₂) w₂) =
          mk p₂ (w₂ + ρ (rightTorsorDiff p₂ p₁) w₁)
        rw [mk_eq_mk, map_add, ← mul_apply_eq_comp, ← map_mul,
          rightTorsorDiff_trans, rightTorsorDiff_self, map_one,
          one_apply_eq_self, add_comm]

/-- Choice-free `k`-module structure on `AssociatedFiber P ρ`. -/
instance instModule {ρ : _root_.Representation k G F} :
    Module k (AssociatedFiber P ρ) where
  smul c := Quotient.lift
    (fun (x : P × F) ↦ mk x.1 (c • x.2))
    (fun x y h ↦ by
      rcases x with ⟨p₁, w₁⟩
      rcases y with ⟨p₂, w₂⟩
      change w₁ = ρ (rightTorsorDiff p₁ p₂) w₂ at h
      rw [mk_eq_mk, map_smul, h])
  one_smul x := by
    induction x with
    | _ p w =>
      change mk p ((1 : k) • w) = mk p w
      rw [one_smul]
  mul_smul c₁ c₂ x := by
    induction x with
    | _ p w =>
      change mk p ((c₁ * c₂) • w) = mk p (c₁ • (c₂ • w))
      rw [mul_smul]
  smul_zero c := by
    have hz : (0 : AssociatedFiber P ρ) = mk (Classical.arbitrary P) 0 := rfl
    rw [hz]
    change mk (Classical.arbitrary P) (c • (0 : F)) = mk (Classical.arbitrary P) 0
    rw [smul_zero]
  smul_add c x y := by
    induction x with
    | _ p₁ w₁ =>
      induction y with
      | _ p₂ w₂ =>
        change mk p₁ (c • (w₁ + ρ (rightTorsorDiff p₁ p₂) w₂)) =
          mk p₁ (c • w₁ + ρ (rightTorsorDiff p₁ p₂) (c • w₂))
        rw [smul_add, map_smul]
  add_smul c₁ c₂ x := by
    induction x with
    | _ p w =>
      change mk p ((c₁ + c₂) • w) =
        mk p (c₁ • w + ρ (rightTorsorDiff p p) (c₂ • w))
      rw [rightTorsorDiff_self, map_one, one_apply_eq_self, add_smul]
  zero_smul x := by
    induction x with
    | _ p w =>
      change mk p ((0 : k) • w) = 0
      rw [zero_smul]
      exact Quotient.sound (by simp)

@[simp]
theorem mk_zero {ρ : _root_.Representation k G F} (p : P) :
    (mk p 0 : AssociatedFiber P ρ) = 0 :=
  Quotient.sound (by simp)

@[simp]
theorem mk_add {ρ : _root_.Representation k G F} (p₁ p₂ : P) (w₁ w₂ : F) :
    (mk p₁ w₁ : AssociatedFiber P ρ) + mk p₂ w₂ =
      mk p₁ (w₁ + ρ (rightTorsorDiff p₁ p₂) w₂) :=
  rfl

theorem mk_add_self {ρ : _root_.Representation k G F} (p : P) (w₁ w₂ : F) :
    (mk p w₁ : AssociatedFiber P ρ) + mk p w₂ = mk p (w₁ + w₂) := by
  rw [mk_add, rightTorsorDiff_self, map_one, one_apply_eq_self]

@[simp]
theorem mk_neg {ρ : _root_.Representation k G F} (p : P) (w : F) :
    -(mk p w : AssociatedFiber P ρ) = mk p (-w) :=
  rfl

@[simp]
theorem mk_sub {ρ : _root_.Representation k G F} (p₁ p₂ : P) (w₁ w₂ : F) :
    (mk p₁ w₁ : AssociatedFiber P ρ) - mk p₂ w₂ =
      mk p₁ (w₁ - ρ (rightTorsorDiff p₁ p₂) w₂) := by
  rw [sub_eq_add_neg, mk_neg, mk_add, map_neg, sub_eq_add_neg]

@[simp]
theorem mk_smul {ρ : _root_.Representation k G F} (c : k) (p : P) (w : F) :
    c • (mk p w : AssociatedFiber P ρ) = mk p (c • w) :=
  rfl

/-- For any basepoint `p : P`, the canonical `k`-linear isomorphism `AssociatedFiber P ρ ≃ₗ[k] F`
sending `mk q w` to `ρ (rightTorsorDiff p q) w` with inverse `w ↦ mk p w`. -/
@[expose] def pointEquiv (ρ : _root_.Representation k G F) (p : P) :
    AssociatedFiber P ρ ≃ₗ[k] F where
  toFun := Quotient.lift
    (fun (x : P × F) ↦ ρ (rightTorsorDiff p x.1) x.2)
    (fun x y h ↦ by
      rcases x with ⟨q₁, w₁⟩
      rcases y with ⟨q₂, w₂⟩
      change w₁ = ρ (rightTorsorDiff q₁ q₂) w₂ at h
      rw [h, ← mul_apply_eq_comp, ← map_mul, rightTorsorDiff_trans])
  map_add' x y := by
    induction x with
    | _ q₁ w₁ =>
      induction y with
      | _ q₂ w₂ =>
        change ρ (rightTorsorDiff p q₁) (w₁ + ρ (rightTorsorDiff q₁ q₂) w₂) =
          ρ (rightTorsorDiff p q₁) w₁ + ρ (rightTorsorDiff p q₂) w₂
        rw [map_add, ← mul_apply_eq_comp, ← map_mul, rightTorsorDiff_trans]
  map_smul' c x := by
    induction x with
    | _ q w =>
      change ρ (rightTorsorDiff p q) (c • w) = c • ρ (rightTorsorDiff p q) w
      rw [map_smul]
  invFun w := mk p w
  left_inv x := by
    induction x with
    | _ q w =>
      change mk p (ρ (rightTorsorDiff p q) w) = mk q w
      rw [← mk_rightAction, rightAction_rightTorsorDiff]
  right_inv w := by
    change ρ (rightTorsorDiff p p) w = w
    rw [rightTorsorDiff_self, map_one, one_apply_eq_self]

@[simp]
theorem pointEquiv_mk (ρ : _root_.Representation k G F) (p q : P) (w : F) :
    pointEquiv ρ p (mk q w) = ρ (rightTorsorDiff p q) w :=
  rfl

@[simp]
theorem pointEquiv_symm_apply (ρ : _root_.Representation k G F) (p : P) (w : F) :
    (pointEquiv ρ p).symm w = mk p w :=
  rfl

private lemma rightTorsorDiff_map_eq {Q : Type*} [_root_.Torsor Gᵐᵒᵖ Q]
    (φ : P → Q) (hφ : ∀ (p : P) (g : G), φ (p <• g) = φ p <• g)
    (p₁ p₂ : P) :
    rightTorsorDiff (φ p₁) (φ p₂) = rightTorsorDiff p₁ p₂ := by
  rw [← rightTorsorDiff_rightAction (φ p₁) (rightTorsorDiff p₁ p₂), ← hφ,
    rightAction_rightTorsorDiff]

/-- Functorial `k`-linear map `AssociatedFiber P ρ →ₗ[k] AssociatedFiber Q ρ` induced by a
right `G`-equivariant map `φ : P → Q`. -/
@[expose] def map {Q : Type*} [_root_.Torsor Gᵐᵒᵖ Q] (ρ : _root_.Representation k G F)
    (φ : P → Q) (hφ : ∀ (p : P) (g : G), φ (p <• g) = φ p <• g) :
    AssociatedFiber P ρ →ₗ[k] AssociatedFiber Q ρ where
  toFun := Quotient.lift
    (fun (x : P × F) ↦ mk (φ x.1) x.2)
    (fun x y h ↦ by
      rcases x with ⟨p₁, w₁⟩
      rcases y with ⟨p₂, w₂⟩
      change w₁ = ρ (rightTorsorDiff p₁ p₂) w₂ at h
      rw [mk_eq_mk, rightTorsorDiff_map_eq φ hφ, h])
  map_add' x y := by
    induction x with
    | _ p₁ w₁ =>
      induction y with
      | _ p₂ w₂ =>
        change mk (φ p₁) (w₁ + ρ (rightTorsorDiff p₁ p₂) w₂) =
          mk (φ p₁) w₁ + mk (φ p₂) w₂
        rw [mk_add, rightTorsorDiff_map_eq φ hφ]
  map_smul' c x := by
    induction x with
    | _ p w =>
      change mk (φ p) (c • w) = c • mk (φ p) w
      rw [mk_smul]

@[simp]
theorem map_mk {Q : Type*} [_root_.Torsor Gᵐᵒᵖ Q] (ρ : _root_.Representation k G F)
    (φ : P → Q) (hφ : ∀ (p : P) (g : G), φ (p <• g) = φ p <• g)
    (p : P) (w : F) :
    map ρ φ hφ (mk p w) = mk (φ p) w :=
  rfl

@[simp]
theorem map_id (ρ : _root_.Representation k G F) :
    map ρ (id : P → P) (fun _ _ ↦ rfl) = LinearMap.id := by
  ext x
  induction x with
  | _ p w => rfl

@[simp]
theorem map_comp {Q R : Type*} [_root_.Torsor Gᵐᵒᵖ Q] [_root_.Torsor Gᵐᵒᵖ R]
    (ρ : _root_.Representation k G F)
    (ψ : Q → R) (hψ : ∀ (q : Q) (g : G), ψ (q <• g) = ψ q <• g)
    (φ : P → Q) (hφ : ∀ (p : P) (g : G), φ (p <• g) = φ p <• g) :
    map ρ (ψ ∘ φ) (fun p g ↦ by simp [hφ, hψ]) =
      (map ρ ψ hψ).comp (map ρ φ hφ) := by
  ext x
  induction x with
  | _ p w => rfl

/-- Functorial `k`-linear equivalence `AssociatedFiber P ρ ≃ₗ[k] AssociatedFiber Q ρ` induced
by a right `G`-equivariant bijection `e : P ≃ Q`. -/
@[expose] def congr {Q : Type*} [_root_.Torsor Gᵐᵒᵖ Q] (ρ : _root_.Representation k G F)
    (e : P ≃ Q) (he : ∀ (p : P) (g : G), e (p <• g) = e p <• g) :
    AssociatedFiber P ρ ≃ₗ[k] AssociatedFiber Q ρ where
  toLinearMap := map ρ e he
  invFun := map ρ e.symm fun q g ↦ e.injective (by simp [he])
  left_inv x := by
    induction x with
    | _ p w => simp
  right_inv y := by
    induction y with
    | _ q w => simp

@[simp]
theorem congr_apply {Q : Type*} [_root_.Torsor Gᵐᵒᵖ Q] (ρ : _root_.Representation k G F)
    (e : P ≃ Q) (he : ∀ (p : P) (g : G), e (p <• g) = e p <• g)
    (x : AssociatedFiber P ρ) :
    congr ρ e he x = map ρ e he x :=
  rfl

@[simp]
theorem congr_symm_apply {Q : Type*} [_root_.Torsor Gᵐᵒᵖ Q]
    (ρ : _root_.Representation k G F)
    (e : P ≃ Q) (he : ∀ (p : P) (g : G), e (p <• g) = e p <• g)
    (y : AssociatedFiber Q ρ) :
    (congr ρ e he).symm y =
      map ρ e.symm (fun q g ↦ e.injective (by simp [he])) y :=
  rfl

/-- Finite generation over `k` transfers from `F` to `AssociatedFiber P ρ`. -/
instance instModuleFinite {ρ : _root_.Representation k G F} [Module.Finite k F] :
    Module.Finite k (AssociatedFiber P ρ) :=
  Module.Finite.equiv (pointEquiv ρ (Classical.arbitrary P)).symm

/-- `AssociatedFiber P ρ` has the same `k`-rank as `F`. -/
theorem finrank_eq {ρ : _root_.Representation k G F} :
    Module.finrank k (AssociatedFiber P ρ) = Module.finrank k F :=
  (pointEquiv ρ (Classical.arbitrary P)).finrank_eq

end Operations

section Trivial

variable {F : Type*} [AddCommGroup F] [Module k F]

/-- Canonical `k`-linear trivialization `AssociatedFiber G ρ ≃ₗ[k] F` for the trivial
right `G`-torsor `G`, sending `mk g w ↦ ρ g w` with inverse `w ↦ mk 1 w`. -/
@[expose] def trivialEquiv (ρ : _root_.Representation k G F) :
    AssociatedFiber G ρ ≃ₗ[k] F where
  toFun := Quotient.lift
    (fun (x : G × F) ↦ ρ x.1 x.2)
    (fun x y h ↦ by
      rcases x with ⟨g₁, w₁⟩
      rcases y with ⟨g₂, w₂⟩
      change w₁ = ρ (rightTorsorDiff g₁ g₂) w₂ at h
      rw [MulOpposite.group_rightTorsorDiff] at h
      rw [h, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left])
  map_add' x y := by
    induction x with
    | _ g₁ w₁ =>
      induction y with
      | _ g₂ w₂ =>
        change ρ g₁ (w₁ + ρ (rightTorsorDiff g₁ g₂) w₂) = ρ g₁ w₁ + ρ g₂ w₂
        rw [MulOpposite.group_rightTorsorDiff, map_add,
          ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  map_smul' c x := by
    induction x with
    | _ g w =>
      change ρ g (c • w) = c • ρ g w
      rw [map_smul]
  invFun w := mk 1 w
  left_inv x := by
    induction x with
    | _ g w =>
      change mk (1 : G) (ρ g w) = mk g w
      rw [← mk_rightAction, MulOpposite.group_op_smul, one_mul]
  right_inv w := by
    change ρ (1 : G) w = w
    rw [map_one, one_apply_eq_self]

@[simp]
theorem trivialEquiv_mk (ρ : _root_.Representation k G F) (g : G) (w : F) :
    trivialEquiv ρ (mk g w) = ρ g w :=
  rfl

@[simp]
theorem trivialEquiv_symm_apply (ρ : _root_.Representation k G F) (w : F) :
    (trivialEquiv ρ).symm w = mk 1 w :=
  rfl

end Trivial

end AssociatedFiber

end AssociatedFiber

end Representation

/-! ### Associated Vector Sheaves of Network $G$-Torsors -/

namespace SimpleGraph

open _root_.SimpleGraph

namespace NetworkTorsor

section AssociatedSheaf

variable {V : Type u} {X : _root_.SimpleGraph V} {G : Type x} [Group G]
  (P : NetworkTorsor.{u, x, v, w} X G)
  {k : Type y} [CommRing k] {F : Type z} [AddCommGroup F] [Module k F]
  (ρ : _root_.Representation k G F)

/-- The `k`-linear restriction map on associated vector stalks induced by `P.res v e hv`. -/
@[expose] def associatedRes (v : V) (e : X.edgeSet) (hv : v ∈ (e : Sym2 V)) :
    Representation.AssociatedFiber (P.vertexStalk v) ρ →ₗ[k]
      Representation.AssociatedFiber (P.edgeStalk e) ρ :=
  Representation.AssociatedFiber.map ρ (P.res v e hv) (P.res_rightAction v e hv)

@[simp]
theorem associatedRes_mk (v : V) (e : X.edgeSet) (hv : v ∈ (e : Sym2 V))
    (p : P.vertexStalk v) (w : F) :
    P.associatedRes ρ v e hv (Representation.AssociatedFiber.mk p w) =
      Representation.AssociatedFiber.mk (P.res v e hv p) w :=
  rfl

/-- The associated vector sheaf `P ×_ρ F` on `X` obtained by twisting a network `G`-torsor `P`
by a `k`-linear representation `ρ : Representation k G F`. -/
@[expose, reducible]
def associatedSheaf : NetworkSheaf X where
  vertexStalk v := Representation.AssociatedFiber (P.vertexStalk v) ρ
  edgeStalk e := Representation.AssociatedFiber (P.edgeStalk e) ρ
  res v e hv := P.associatedRes ρ v e hv

@[simp]
theorem associatedSheaf_vertexStalk (v : V) :
    (P.associatedSheaf ρ).vertexStalk v =
      Representation.AssociatedFiber (P.vertexStalk v) ρ :=
  rfl

@[simp]
theorem associatedSheaf_edgeStalk (e : X.edgeSet) :
    (P.associatedSheaf ρ).edgeStalk e =
      Representation.AssociatedFiber (P.edgeStalk e) ρ :=
  rfl

@[simp]
theorem associatedSheaf_res (v : V) (e : X.edgeSet) (hv : v ∈ (e : Sym2 V))
    (s : Representation.AssociatedFiber (P.vertexStalk v) ρ) :
    (P.associatedSheaf ρ).res v e hv s = P.associatedRes ρ v e hv s :=
  rfl

end AssociatedSheaf

end NetworkTorsor

namespace NetworkSheaf

namespace Section

section AssociatedSheaf

variable {V : Type u} {X : _root_.SimpleGraph V} {G : Type x} [Group G]
  {P : NetworkTorsor.{u, x, v, w} X G}
  {k : Type y} [CommRing k] {F : Type z} [AddCommGroup F] [Module k F]
  {ρ : _root_.Representation k G F}

/-- Pointwise additive commutative group structure on global sections of `P.associatedSheaf ρ`. -/
noncomputable instance instAddCommGroupAssociatedSheaf :
    AddCommGroup (P.associatedSheaf ρ).Section where
  add s₁ s₂ :=
    { val := fun v ↦ s₁.val v + s₂.val v
      isCompatible' := fun e u v hu hv ↦ by
        change P.associatedRes ρ u e hu _ = P.associatedRes ρ v e hv _
        have h₁ : P.associatedRes ρ u e hu (s₁.val u) =
            P.associatedRes ρ v e hv (s₁.val v) := s₁.isCompatible e hu hv
        have h₂ : P.associatedRes ρ u e hu (s₂.val u) =
            P.associatedRes ρ v e hv (s₂.val v) := s₂.isCompatible e hu hv
        rw [map_add, map_add, h₁, h₂] }
  zero :=
    { val := fun _ ↦ 0
      isCompatible' := fun e u v hu hv ↦ by
        change P.associatedRes ρ u e hu 0 = P.associatedRes ρ v e hv 0
        rw [map_zero, map_zero] }
  neg s :=
    { val := fun v ↦ -s.val v
      isCompatible' := fun e u v hu hv ↦ by
        change P.associatedRes ρ u e hu _ = P.associatedRes ρ v e hv _
        have h : P.associatedRes ρ u e hu (s.val u) =
            P.associatedRes ρ v e hv (s.val v) := s.isCompatible e hu hv
        rw [map_neg, map_neg, h] }
  sub s₁ s₂ :=
    { val := fun v ↦ s₁.val v - s₂.val v
      isCompatible' := fun e u v hu hv ↦ by
        change P.associatedRes ρ u e hu _ = P.associatedRes ρ v e hv _
        have h₁ : P.associatedRes ρ u e hu (s₁.val u) =
            P.associatedRes ρ v e hv (s₁.val v) := s₁.isCompatible e hu hv
        have h₂ : P.associatedRes ρ u e hu (s₂.val u) =
            P.associatedRes ρ v e hv (s₂.val v) := s₂.isCompatible e hu hv
        rw [map_sub, map_sub, h₁, h₂] }
  nsmul n s :=
    { val := fun v ↦ n • s.val v
      isCompatible' := fun e u v hu hv ↦ by
        change P.associatedRes ρ u e hu _ = P.associatedRes ρ v e hv _
        have h : P.associatedRes ρ u e hu (s.val u) =
            P.associatedRes ρ v e hv (s.val v) := s.isCompatible e hu hv
        rw [map_nsmul, map_nsmul, h] }
  zsmul z s :=
    { val := fun v ↦ z • s.val v
      isCompatible' := fun e u v hu hv ↦ by
        change P.associatedRes ρ u e hu _ = P.associatedRes ρ v e hv _
        have h : P.associatedRes ρ u e hu (s.val u) =
            P.associatedRes ρ v e hv (s.val v) := s.isCompatible e hu hv
        rw [map_zsmul, map_zsmul, h] }
  add_assoc s₁ s₂ s₃ := by ext v; exact add_assoc _ _ _
  zero_add s := by ext v; exact zero_add _
  add_zero s := by ext v; exact add_zero _
  nsmul_zero s := by ext v; exact zero_nsmul _
  nsmul_succ n s := by ext v; exact succ_nsmul _ _
  zsmul_zero' s := by ext v; exact zero_zsmul _
  zsmul_succ' n s := by
    ext v
    change ((n.succ : ℕ) : ℤ) • s.val v = (n : ℤ) • s.val v + s.val v
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul]
  zsmul_neg' n s := by
    ext v
    change Int.negSucc n • s.val v = -(((n.succ : ℕ) : ℤ) • s.val v)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
  neg_add_cancel s := by ext v; exact neg_add_cancel _
  add_comm s₁ s₂ := by ext v; exact add_comm _ _
  sub_eq_add_neg s₁ s₂ := by ext v; exact sub_eq_add_neg _ _

/-- Pointwise `k`-module structure on global sections of `P.associatedSheaf ρ`. -/
noncomputable instance instModuleAssociatedSheaf :
    Module k (P.associatedSheaf ρ).Section where
  smul c s :=
    { val := fun v ↦ c • s.val v
      isCompatible' := fun e u v hu hv ↦ by
        change P.associatedRes ρ u e hu _ = P.associatedRes ρ v e hv _
        have h : P.associatedRes ρ u e hu (s.val u) =
            P.associatedRes ρ v e hv (s.val v) := s.isCompatible e hu hv
        rw [map_smul, map_smul, h] }
  one_smul s := by ext v; exact one_smul _ _
  mul_smul c₁ c₂ s := by ext v; exact mul_smul _ _ _
  smul_zero c := by ext v; exact smul_zero _
  smul_add c s₁ s₂ := by ext v; exact smul_add _ _ _
  add_smul c₁ c₂ s := by ext v; exact add_smul _ _ _
  zero_smul s := by ext v; exact zero_smul _ _

@[simp]
theorem add_val (s₁ s₂ : (P.associatedSheaf ρ).Section) (v : V) :
    (s₁ + s₂).val v = s₁.val v + s₂.val v :=
  rfl

@[simp]
theorem zero_val (v : V) :
    (0 : (P.associatedSheaf ρ).Section).val v = 0 :=
  rfl

@[simp]
theorem neg_val (s : (P.associatedSheaf ρ).Section) (v : V) :
    (-s).val v = -s.val v :=
  rfl

@[simp]
theorem sub_val (s₁ s₂ : (P.associatedSheaf ρ).Section) (v : V) :
    (s₁ - s₂).val v = s₁.val v - s₂.val v :=
  rfl

@[simp]
theorem smul_val (c : k) (s : (P.associatedSheaf ρ).Section) (v : V) :
    (c • s).val v = c • s.val v :=
  rfl

end AssociatedSheaf

end Section

end NetworkSheaf

namespace NetworkTorsor

namespace Hom

section AssociatedSheaf

variable {V : Type u} {X : _root_.SimpleGraph V} {G : Type x} [Group G]
  {P₁ : NetworkTorsor.{u, x, v₁, w₁} X G}
  {P₂ : NetworkTorsor.{u, x, v₂, w₂} X G}
  {P₃ : NetworkTorsor.{u, x, v₃, w₃} X G}
  {k : Type y} [CommRing k] {F : Type z} [AddCommGroup F] [Module k F]

/-- Morphism of associated vector sheaves `P₁ ×_ρ F → P₂ ×_ρ F` induced by a morphism
of network `G`-torsors `f : P₁.Hom P₂`. -/
@[expose] def associatedSheafHom (f : P₁.Hom P₂) (ρ : _root_.Representation k G F) :
    (P₁.associatedSheaf ρ).Hom (P₂.associatedSheaf ρ) where
  mapV v := Representation.AssociatedFiber.map ρ (f.mapV v) (f.mapV_rightAction v)
  mapE e := Representation.AssociatedFiber.map ρ (f.mapE e) (f.mapE_rightAction e)
  comm' v e hv s := by
    refine Quotient.inductionOn s fun ⟨p, w⟩ ↦ ?_
    change Representation.AssociatedFiber.mk (ρ := ρ) (f.mapE e (P₁.res v e hv p)) w =
      Representation.AssociatedFiber.mk (ρ := ρ) (P₂.res v e hv (f.mapV v p)) w
    rw [f.comm]

@[simp]
theorem associatedSheafHom_mapV (f : P₁.Hom P₂) (ρ : _root_.Representation k G F) (v : V) :
    (f.associatedSheafHom ρ).mapV v =
      Representation.AssociatedFiber.map ρ (f.mapV v) (f.mapV_rightAction v) :=
  rfl

@[simp]
theorem associatedSheafHom_mapE (f : P₁.Hom P₂) (ρ : _root_.Representation k G F)
    (e : X.edgeSet) :
    (f.associatedSheafHom ρ).mapE e =
      Representation.AssociatedFiber.map ρ (f.mapE e) (f.mapE_rightAction e) :=
  rfl

/-- `k`-linear map on global sections `(P₁.associatedSheaf ρ).Section →ₗ[k]
(P₂.associatedSheaf ρ).Section` induced by a network `G`-torsor morphism `f : P₁.Hom P₂`. -/
@[expose] def associatedSheafSectionMap (f : P₁.Hom P₂)
    (ρ : _root_.Representation k G F) :
    (P₁.associatedSheaf ρ).Section →ₗ[k] (P₂.associatedSheaf ρ).Section where
  toFun := (f.associatedSheafHom ρ).mapSection
  map_add' s₁ s₂ := by
    ext v
    simp [NetworkSheaf.Hom.mapSection_val]
  map_smul' c s := by
    ext v
    simp [NetworkSheaf.Hom.mapSection_val]

@[simp]
theorem associatedSheafSectionMap_apply_val (f : P₁.Hom P₂)
    (ρ : _root_.Representation k G F) (s : (P₁.associatedSheaf ρ).Section) (v : V) :
    (f.associatedSheafSectionMap ρ s).val v =
      Representation.AssociatedFiber.map ρ (f.mapV v) (f.mapV_rightAction v) (s.val v) :=
  rfl

@[simp]
theorem associatedSheafSectionMap_id (P : NetworkTorsor.{u, x, v, w} X G)
    (ρ : _root_.Representation k G F) :
    (Hom.id P).associatedSheafSectionMap ρ = LinearMap.id := by
  ext s v
  obtain ⟨p, w, hp⟩ := Representation.AssociatedFiber.exists_mk (s.val v)
  simp [hp]

@[simp]
theorem associatedSheafSectionMap_comp (g : P₂.Hom P₃) (f : P₁.Hom P₂)
    (ρ : _root_.Representation k G F) :
    (g.comp f).associatedSheafSectionMap ρ =
      (g.associatedSheafSectionMap ρ).comp (f.associatedSheafSectionMap ρ) := by
  ext s v
  obtain ⟨p, w, hp⟩ := Representation.AssociatedFiber.exists_mk (s.val v)
  simp [hp]

end AssociatedSheaf

end Hom

namespace Iso

section AssociatedSheaf

variable {V : Type u} {X : _root_.SimpleGraph V} {G : Type x} [Group G]
  {P₁ : NetworkTorsor.{u, x, v₁, w₁} X G}
  {P₂ : NetworkTorsor.{u, x, v₂, w₂} X G}
  {k : Type y} [CommRing k] {F : Type z} [AddCommGroup F] [Module k F]

/-- Isomorphism of associated vector sheaves `P₁ ×_ρ F ≃ P₂ ×_ρ F` induced by an
isomorphism of network `G`-torsors `φ : P₁.Iso P₂`. -/
@[expose] noncomputable def associatedSheafIso (φ : P₁.Iso P₂)
    (ρ : _root_.Representation k G F) :
    (P₁.associatedSheaf ρ).Iso (P₂.associatedSheaf ρ) where
  equivV v :=
    (Representation.AssociatedFiber.congr ρ (φ.equivV v)
      (φ.equivV_rightAction v)).toEquiv
  equivE e :=
    (Representation.AssociatedFiber.congr ρ (φ.equivE e)
      (φ.equivE_rightAction e)).toEquiv
  comm' v e hv s := by
    obtain ⟨p, w, hp⟩ := Representation.AssociatedFiber.exists_mk s
    rw [hp]
    change Representation.AssociatedFiber.mk (ρ := ρ) (φ.equivE e (P₁.res v e hv p)) w =
      Representation.AssociatedFiber.mk (ρ := ρ) (P₂.res v e hv (φ.equivV v p)) w
    rw [φ.comm]

end AssociatedSheaf

end Iso

section Functoriality

variable {V : Type u} {X : _root_.SimpleGraph V} {G : Type x} [Group G]
  {k : Type y} [CommRing k] {F : Type z} [AddCommGroup F] [Module k F]

/-- Canonical `k`-linear equivalence on global sections `(P₁.associatedSheaf ρ).Section ≃ₗ[k]
(P₂.associatedSheaf ρ).Section` induced by a network `G`-torsor isomorphism `φ : P₁.Iso P₂`. -/
@[expose] def associatedSheafSectionEquiv
    (P₁ : NetworkTorsor.{u, x, v₁, w₁} X G)
    (P₂ : NetworkTorsor.{u, x, v₂, w₂} X G)
    (ρ : _root_.Representation k G F)
    (φ : P₁.Iso P₂) :
    (P₁.associatedSheaf ρ).Section ≃ₗ[k] (P₂.associatedSheaf ρ).Section where
  toLinearMap := φ.toHom.associatedSheafSectionMap ρ
  invFun := φ.symm.toHom.associatedSheafSectionMap ρ
  left_inv s := by
    ext v
    obtain ⟨p, w, hp⟩ := Representation.AssociatedFiber.exists_mk (s.val v)
    simp [hp]
  right_inv s := by
    ext v
    obtain ⟨p, w, hp⟩ := Representation.AssociatedFiber.exists_mk (s.val v)
    simp [hp]

@[simp]
theorem associatedSheafSectionEquiv_apply_val
    (P₁ : NetworkTorsor.{u, x, v₁, w₁} X G)
    (P₂ : NetworkTorsor.{u, x, v₂, w₂} X G)
    (ρ : _root_.Representation k G F)
    (φ : P₁.Iso P₂)
    (s : (P₁.associatedSheaf ρ).Section) (v : V) :
    (P₁.associatedSheafSectionEquiv P₂ ρ φ s).val v =
      Representation.AssociatedFiber.map ρ (φ.equivV v)
        (φ.equivV_rightAction v) (s.val v) :=
  rfl

@[simp]
theorem associatedSheafSectionEquiv_symm_apply_val
    (P₁ : NetworkTorsor.{u, x, v₁, w₁} X G)
    (P₂ : NetworkTorsor.{u, x, v₂, w₂} X G)
    (ρ : _root_.Representation k G F)
    (φ : P₁.Iso P₂)
    (s : (P₂.associatedSheaf ρ).Section) (v : V) :
    ((P₁.associatedSheafSectionEquiv P₂ ρ φ).symm s).val v =
      Representation.AssociatedFiber.map ρ (φ.symm.equivV v)
        (φ.symm.equivV_rightAction v) (s.val v) :=
  rfl

@[simp]
theorem associatedSheafSectionEquiv_refl
    (P : NetworkTorsor.{u, x, v, w} X G)
    (ρ : _root_.Representation k G F) :
    P.associatedSheafSectionEquiv P ρ (Iso.refl P) =
      LinearEquiv.refl k (P.associatedSheaf ρ).Section := by
  ext s v
  obtain ⟨p, w, hp⟩ := Representation.AssociatedFiber.exists_mk (s.val v)
  simp [hp]

@[simp]
theorem associatedSheafSectionEquiv_trans
    (P₁ : NetworkTorsor.{u, x, v₁, w₁} X G)
    (P₂ : NetworkTorsor.{u, x, v₂, w₂} X G)
    (P₃ : NetworkTorsor.{u, x, v₃, w₃} X G)
    (ρ : _root_.Representation k G F)
    (φ : P₁.Iso P₂) (ψ : P₂.Iso P₃) :
    P₁.associatedSheafSectionEquiv P₃ ρ (φ.trans ψ) =
      (P₁.associatedSheafSectionEquiv P₂ ρ φ).trans
        (P₂.associatedSheafSectionEquiv P₃ ρ ψ) := by
  ext s v
  obtain ⟨p, w, hp⟩ := Representation.AssociatedFiber.exists_mk (s.val v)
  simp [hp]

end Functoriality

end NetworkTorsor

end SimpleGraph

end PaperLib
