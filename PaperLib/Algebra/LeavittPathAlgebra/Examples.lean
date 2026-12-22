module

public import PaperLib.Algebra.LeavittPathAlgebra.Grading
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Combinatorics.Quiver.Line
public import TauCeti.RepresentationTheory.Quiver.OneLoop.Basic

/-!
# Discrete, Laurent, Matrix, and Leavitt Module Models of Leavitt Path Algebras

This module establishes the four fundamental classification models for Leavitt path algebras over a
commutative ring `R`: (1) finite sink-only quivers yield product algebras `E → R`; (2) the one-loop
quiver yields `LaurentPolynomial R`, identifying each `d`-th homogeneous component with `R · T^d`;
(3) `LineQuiver 2` yields `Matrix (Fin 2) (Fin 2) R`; and (4) the `n`-petal rose quiver
`RoseQuiver n` realizes Leavitt's free-module isomorphism `L_R(1, n) ≃ L_R(1, n)^n`, its `ℕ →₀ R`
shift-projection representation, and (for `n ≥ 2` over nontrivial `R`) failure of
`InvariantBasisNumber`, `IsNoetherianRing`, and commutativity.

## Main declarations

* `TauCeti.ckRelatorSet_eq_empty_of_forall_isSink`, `TauCeti.leavittIdeal_eq_bot_of_forall_isSink`,
  `TauCeti.sinkOnlyCKFamily`, `TauCeti.LeavittPathAlgebra.sinkOnlyAlgEquiv`: sink-only model.
* `TauCeti.isRegularVertex_oneLoop`, `TauCeti.oneLoopLaurentCKFamily`,
  `TauCeti.LeavittPathAlgebra.oneLoopGhostUnit`,
  `TauCeti.LeavittPathAlgebra.oneLoopLaurentAlgEquiv`,
  `TauCeti.LeavittPathAlgebra.grade_oneLoop_eq_span`,
  `TauCeti.LeavittPathAlgebra.map_grade_oneLoopLaurentAlgEquiv`,
  `TauCeti.LeavittPathAlgebra.gradeOneLoopLaurentEquiv`,
  `TauCeti.LeavittPathAlgebra.gradeOneLoopScalarEquiv`: Laurent polynomial model and homogeneous
  component identification for `OneLoop`.
* `TauCeti.lineTwoZero`, `TauCeti.lineTwoOne`, `TauCeti.lineTwoArrow`,
  `TauCeti.isRegularVertex_lineTwoZero`, `TauCeti.isSink_lineTwoOne`,
  `TauCeti.lineTwoMatrixCKFamily`, `TauCeti.LeavittPathAlgebra.lineTwoMatrixAlgEquiv`: `2 × 2`
  matrix model for `LineQuiver 2`.
* `TauCeti.RoseQuiver`, `TauCeti.RoseQuiver.petal`, `TauCeti.RoseQuiver.starEquivFin`,
  `TauCeti.leavittAlgebra`, `TauCeti.LeavittPathAlgebra.roseLeftModuleEquiv`,
  `TauCeti.LeavittPathAlgebra.roseRightModuleEquiv`, `TauCeti.LeavittPathAlgebra.roseShiftOp`,
  `TauCeti.LeavittPathAlgebra.roseProjOp`, `TauCeti.LeavittPathAlgebra.roseFinsuppCKFamily`,
  `TauCeti.LeavittPathAlgebra.roseFinsuppRep`,
  `TauCeti.LeavittPathAlgebra.instNontrivialRoseQuiver`,
  `TauCeti.LeavittPathAlgebra.not_invariantBasisNumber_roseQuiver`,
  `TauCeti.LeavittPathAlgebra.not_isNoetherianRing_roseQuiver`: Leavitt's algebra `L_R(1, n)`,
  free-module isomorphisms, `ℕ →₀ R` representation, and failure of IBN and Noetherianity.

## References

* Roozbeh Hazrat, Zachary Mesyan, Benjamin Steinberg, *Zhang twists for semigroups and
  groupoids, with applications to Steinberg algebras*, arXiv:2610.21005 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace TauCeti

open _root_.Quiver DoubledQuiver PathAlgebra

universe u v w

/-! ### 1. Sink-only quivers and finite product algebras -/

section SinkOnlyRelators
variable (R : Type w) {E : Type u} [CommRing R] [Quiver.{v} E]

/-- When every vertex of `E` is a sink, the set of Cuntz--Krieger relators is empty. -/
theorem ckRelatorSet_eq_empty_of_forall_isSink (hsink : ∀ v : E, Quiver.IsSink v) :
    ckRelatorSet R E = ∅ := by
  ext r; simp only [mem_ckRelatorSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro (⟨u, v, e, _⟩ | ⟨u, v, _, e, _, _, _⟩ | ⟨u, hu, _⟩)
  exacts [((Quiver.isSink_iff u).mp (hsink u) v).false e,
    ((Quiver.isSink_iff u).mp (hsink u) v).false e, hu.not_isSink (hsink u)]

/-- When every vertex of `E` is a sink, `leavittIdeal R E` is zero (`⊥`). -/
theorem leavittIdeal_eq_bot_of_forall_isSink (hsink : ∀ v : E, Quiver.IsSink v) :
    leavittIdeal R E = ⊥ := by
  rw [leavittIdeal_def, ckRelatorSet_eq_empty_of_forall_isSink R hsink, eq_bot_iff,
    TwoSidedIdeal.span_le]; exact Set.empty_subset _

end SinkOnlyRelators

private def sinkArrowElim {E : Type u} [Quiver.{v} E] {α : Sort*}
    (hsink : ∀ v : E, Quiver.IsSink v) {u v : E} (e : u ⟶ v) : α :=
  False.elim (((Quiver.isSink_iff u).mp (hsink u) v).false e)

section SinkOnlyAlgebra
variable (R : Type w) {E : Type u} [CommRing R] [Quiver.{v} E] [Finite E]

/-- Indicator Cuntz--Krieger `E`-family in `E → R` for a finite sink-only quiver `E` (without
requiring decidable equality on `E`). -/
noncomputable def sinkOnlyCKFamily (hsink : ∀ v : E, Quiver.IsSink v) :
    CuntzKriegerFamily E (E → R) where
  vertex v := by classical exact Pi.single v 1
  realArrow := sinkArrowElim hsink; ghostArrow := sinkArrowElim hsink
  vertex_idem v := by
    classical
    change Pi.single (M := fun _ ↦ R) v 1 * Pi.single (M := fun _ ↦ R) v 1 =
      Pi.single (M := fun _ ↦ R) v 1
    ext w; by_cases hw : w = v <;> simp [hw]
  vertex_ortho {u v} h := by
    classical ext w; by_cases hu : w = u <;> [subst hu; skip] <;> simp [*]
  sum_vertex := by intro _; classical ext w; simp [Pi.single_apply]
  vertex_mul_realArrow e := sinkArrowElim hsink e; realArrow_mul_vertex e := sinkArrowElim hsink e
  vertex_mul_ghostArrow e := sinkArrowElim hsink e; ghostArrow_mul_vertex e := sinkArrowElim hsink e
  ck_one_diag e := sinkArrowElim hsink e; ck_one_offDiag e _ _ := sinkArrowElim hsink e
  ck_two u hu := False.elim (hu.not_isSink (hsink u))

@[simp] theorem sinkOnlyCKFamily_vertex_self (hsink : ∀ v : E, Quiver.IsSink v) (v : E) :
    (sinkOnlyCKFamily R hsink).vertex v v = 1 := by classical simp [sinkOnlyCKFamily]

@[simp] theorem sinkOnlyCKFamily_vertex_of_ne (hsink : ∀ v : E, Quiver.IsSink v) {u v : E}
    (h : v ≠ u) : (sinkOnlyCKFamily R hsink).vertex u v = 0 := by
  classical simp [sinkOnlyCKFamily, Pi.single_eq_of_ne h]

namespace LeavittPathAlgebra

private noncomputable def sinkOnlyInvAlgHom : (E → R) →ₐ[R] leavittPathAlgebra R E :=
  let _ : Fintype E := Fintype.ofFinite E
  { toFun f := ∑ v : E, f v • vertex R v
    map_one' := by simp [sum_vertex]
    map_mul' f g := by
      classical
      simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp_rw [Finset.mul_sum, smul_mul_smul_comm]; rw [Finset.sum_eq_single u]
      · simp [mul_smul]
      · intro v _ hvu; rw [vertex_mul_vertex_of_ne R hvu.symm, smul_zero]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    map_zero' := by simp
    map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
    commutes' r := by
      change ∑ v : E, r • vertex R v = algebraMap R (leavittPathAlgebra R E) r
      rw [← Finset.smul_sum, sum_vertex, Algebra.algebraMap_eq_smul_one] }

/-- **Sink-only Leavitt path algebra isomorphism**: when every vertex of a finite quiver `E` is a
sink, `leavittPathAlgebra R E` is canonically isomorphic as an `R`-algebra to `E → R`. -/
noncomputable def sinkOnlyAlgEquiv (hsink : ∀ v : E, Quiver.IsSink v) :
    leavittPathAlgebra R E ≃ₐ[R] (E → R) :=
  AlgEquiv.ofAlgHom (lift R (sinkOnlyCKFamily R hsink)) (sinkOnlyInvAlgHom R)
    (by
      let _ : Fintype E := Fintype.ofFinite E
      ext f w; classical simp [sinkOnlyInvAlgHom, sinkOnlyCKFamily, Pi.single_apply])
    (by
      let _ : Fintype E := Fintype.ofFinite E
      refine algHom_ext (fun v ↦ ?_) (fun e ↦ sinkArrowElim hsink e) fun e ↦ sinkArrowElim hsink e
      classical
      simp only [AlgHom.comp_apply, AlgHom.id_apply, lift_vertex, sinkOnlyCKFamily,
        sinkOnlyInvAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hwv; simp [Pi.single_eq_of_ne hwv]
      · intro hv; exact absurd (Finset.mem_univ v) hv)

/-- Evaluating `sinkOnlyAlgEquiv` on `vertex R v` at `v` yields `1`. -/
@[simp] theorem sinkOnlyAlgEquiv_vertex_self (hsink : ∀ v : E, Quiver.IsSink v) (v : E) :
    sinkOnlyAlgEquiv R hsink (vertex R v) v = 1 := by
  rw [sinkOnlyAlgEquiv, AlgEquiv.ofAlgHom_apply, lift_vertex, sinkOnlyCKFamily_vertex_self]

/-- Evaluating `sinkOnlyAlgEquiv` on `vertex R u` at `v ≠ u` yields `0`. -/
@[simp] theorem sinkOnlyAlgEquiv_vertex_of_ne (hsink : ∀ v : E, Quiver.IsSink v) {u v : E}
    (h : v ≠ u) : sinkOnlyAlgEquiv R hsink (vertex R u) v = 0 := by
  simp [sinkOnlyAlgEquiv, sinkOnlyCKFamily_vertex_of_ne R hsink h]

end LeavittPathAlgebra
end SinkOnlyAlgebra

section SinkOnlySymm
variable (R : Type w) {E : Type u} [CommRing R] [Quiver.{v} E] [Fintype E]
namespace LeavittPathAlgebra

/-- The inverse of `sinkOnlyAlgEquiv` expands `f : E → R` in the vertex idempotent basis. -/
@[simp] theorem sinkOnlyAlgEquiv_symm_apply (hsink : ∀ v : E, Quiver.IsSink v) (f : E → R) :
    (sinkOnlyAlgEquiv R hsink).symm f = ∑ v : E, f v • vertex R v := by
  rw [sinkOnlyAlgEquiv, AlgEquiv.ofAlgHom_symm_apply]
  change @Finset.sum E _ _ (@Finset.univ E (Fintype.ofFinite E)) (fun v ↦ f v • vertex R v) = _
  exact Finset.sum_congr (congrArg (@Finset.univ E) (Subsingleton.elim _ _)) fun _ _ ↦ rfl

end LeavittPathAlgebra
end SinkOnlySymm

/-! ### 2. The one-loop Leavitt path algebra and Laurent polynomials -/

private instance uniqueStarOneLoop (u : Quiver.OneLoop) : Unique (_root_.Quiver.Star u) where
  default := ⟨Quiver.OneLoop.vertex, Quiver.OneLoop.loop⟩
  uniq := fun ⟨b, f⟩ ↦ by cases u; cases b; exact congrArg (Sigma.mk _) (Subsingleton.elim f _)

/-- The unique vertex of `TauCeti.Quiver.OneLoop` is regular. -/
theorem isRegularVertex_oneLoop : _root_.Quiver.IsRegularVertex Quiver.OneLoop.vertex :=
  ⟨⟨⟨Quiver.OneLoop.vertex, Quiver.OneLoop.loop⟩⟩, Finite.of_subsingleton⟩

section OneLoop
variable (R : Type w) [CommRing R]

/-- Cuntz--Krieger family for `Quiver.OneLoop` in `LaurentPolynomial R` (`vertex ↦ 1`,
`realArrow ↦ T⁻¹`, `ghostArrow ↦ T`). -/
noncomputable def oneLoopLaurentCKFamily :
    CuntzKriegerFamily Quiver.OneLoop (LaurentPolynomial R) where
  vertex _ := 1; realArrow _ := LaurentPolynomial.T (-1); ghostArrow _ := LaurentPolynomial.T 1
  vertex_idem _ := IsIdempotentElem.one; vertex_ortho {u v} h := absurd (Subsingleton.elim u v) h
  sum_vertex := by intro _; rw [Fintype.sum_unique]
  vertex_mul_realArrow _ := one_mul _; realArrow_mul_vertex _ := mul_one _
  vertex_mul_ghostArrow _ := one_mul _; ghostArrow_mul_vertex _ := mul_one _
  ck_one_diag _ := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  ck_one_offDiag {u v v'} e f h := by
    cases u; cases v; cases v'
    exact absurd (congrArg (Sigma.mk _) (Subsingleton.elim e f)) h
  ck_two u _ := by
    intro _
    rw [Fintype.sum_unique, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

@[simp] theorem oneLoopLaurentCKFamily_vertex (v : Quiver.OneLoop) :
    (oneLoopLaurentCKFamily R).vertex v = 1 := by rw [oneLoopLaurentCKFamily]

@[simp] theorem oneLoopLaurentCKFamily_realArrow {u v : Quiver.OneLoop} (e : u ⟶ v) :
    (oneLoopLaurentCKFamily R).realArrow e = LaurentPolynomial.T (-1) := by
  rw [oneLoopLaurentCKFamily]

@[simp] theorem oneLoopLaurentCKFamily_ghostArrow {u v : Quiver.OneLoop} (e : u ⟶ v) :
    (oneLoopLaurentCKFamily R).ghostArrow e = LaurentPolynomial.T 1 := by
  rw [oneLoopLaurentCKFamily]

namespace LeavittPathAlgebra

/-- In `leavittPathAlgebra R Quiver.OneLoop`, the single vertex idempotent equals `1`. -/
@[simp] theorem vertex_oneLoop_eq_one : vertex R Quiver.OneLoop.vertex = 1 := by
  have h := sum_vertex R (E := Quiver.OneLoop); rwa [Fintype.sum_unique] at h

/-- First Cuntz--Krieger relation `x_ℓ y_ℓ = 1` in `leavittPathAlgebra R Quiver.OneLoop`. -/
theorem realArrow_mul_ghostArrow_oneLoop :
    realArrow R Quiver.OneLoop.loop * ghostArrow R Quiver.OneLoop.loop = 1 := by
  rw [realArrow_mul_ghostArrow_self, vertex_oneLoop_eq_one]

/-- Second Cuntz--Krieger relation `y_ℓ x_ℓ = 1` in `leavittPathAlgebra R Quiver.OneLoop`. -/
@[simp] theorem ghostArrow_mul_realArrow_oneLoop :
    ghostArrow R Quiver.OneLoop.loop * realArrow R Quiver.OneLoop.loop = 1 := by
  have h := vertex_eq_sum_ghostArrow_mul_realArrow R Quiver.OneLoop.vertex isRegularVertex_oneLoop
  rw [vertex_oneLoop_eq_one, Fintype.sum_unique] at h; exact h.symm

/-- The ghost loop generator `ȳ_ℓ` packaged as a unit in `leavittPathAlgebra R Quiver.OneLoop`
with inverse `x̄_ℓ`. -/
noncomputable def oneLoopGhostUnit : (leavittPathAlgebra R Quiver.OneLoop)ˣ :=
  ⟨ghostArrow R Quiver.OneLoop.loop, realArrow R Quiver.OneLoop.loop,
    ghostArrow_mul_realArrow_oneLoop R, realArrow_mul_ghostArrow_oneLoop R⟩

@[simp] theorem val_oneLoopGhostUnit :
    (oneLoopGhostUnit R : leavittPathAlgebra R Quiver.OneLoop) =
      ghostArrow R Quiver.OneLoop.loop := by rw [oneLoopGhostUnit]

@[simp] theorem val_inv_oneLoopGhostUnit :
    (↑(oneLoopGhostUnit R)⁻¹ : leavittPathAlgebra R Quiver.OneLoop) =
      realArrow R Quiver.OneLoop.loop := by rw [oneLoopGhostUnit]; rfl

private noncomputable def oneLoopFromLaurent :
    LaurentPolynomial R →ₐ[R] leavittPathAlgebra R Quiver.OneLoop :=
  AddMonoidAlgebra.lift R (leavittPathAlgebra R Quiver.OneLoop) ℤ
    ((Units.coeHom (leavittPathAlgebra R Quiver.OneLoop)).comp
      (zpowersHom _ (oneLoopGhostUnit R)))

private theorem oneLoopFromLaurent_T (d : ℤ) :
    oneLoopFromLaurent R (LaurentPolynomial.T d) = ↑(oneLoopGhostUnit R ^ d) := by
  rw [oneLoopFromLaurent, LaurentPolynomial.T, AddMonoidAlgebra.lift_single, one_smul,
    MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, Units.coeHom_apply]

/-- **One-loop Leavitt path algebra isomorphism**: `leavittPathAlgebra R Quiver.OneLoop` is
canonically isomorphic as an `R`-algebra to `LaurentPolynomial R`. -/
noncomputable def oneLoopLaurentAlgEquiv :
    leavittPathAlgebra R Quiver.OneLoop ≃ₐ[R] LaurentPolynomial R :=
  AlgEquiv.ofAlgHom (lift R (oneLoopLaurentCKFamily R)) (oneLoopFromLaurent R)
    (by
      apply AddMonoidAlgebra.algHom_ext
      · intro d
        change lift R (oneLoopLaurentCKFamily R) (oneLoopFromLaurent R (LaurentPolynomial.T d)) =
          LaurentPolynomial.T d
        rw [oneLoopFromLaurent_T]
        rcases Int.eq_nat_or_neg d with ⟨n, rfl | rfl⟩
        · simp [zpow_natCast, map_pow]
        · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, val_inv_oneLoopGhostUnit]
          simp
      · ext)
    (by
      refine algHom_ext (fun v ↦ ?_) (fun {u v} e ↦ ?_) (fun {u v} e ↦ ?_)
      · cases v; simp
      · cases u; cases v; rw [Subsingleton.elim e Quiver.OneLoop.loop]; simp [oneLoopFromLaurent_T]
      · cases u; cases v; rw [Subsingleton.elim e Quiver.OneLoop.loop]
        simp [oneLoopFromLaurent_T])

/-- `oneLoopLaurentAlgEquiv` sends `vertex` to `1`. -/
theorem oneLoopLaurentAlgEquiv_vertex :
    oneLoopLaurentAlgEquiv R (vertex R Quiver.OneLoop.vertex) = 1 := by
  simp [oneLoopLaurentAlgEquiv]

/-- `oneLoopLaurentAlgEquiv` sends `realArrow loop` to `T⁻¹`. -/
@[simp] theorem oneLoopLaurentAlgEquiv_realArrow :
    oneLoopLaurentAlgEquiv R (realArrow R Quiver.OneLoop.loop) = LaurentPolynomial.T (-1) := by
  simp [oneLoopLaurentAlgEquiv]

/-- `oneLoopLaurentAlgEquiv` sends `ghostArrow loop` to `T`. -/
@[simp] theorem oneLoopLaurentAlgEquiv_ghostArrow :
    oneLoopLaurentAlgEquiv R (ghostArrow R Quiver.OneLoop.loop) = LaurentPolynomial.T 1 := by
  simp [oneLoopLaurentAlgEquiv]

/-- The inverse of `oneLoopLaurentAlgEquiv` sends `T^n` (`n : ℕ`) to `ȳ_ℓ ^ n`. -/
theorem oneLoopLaurentAlgEquiv_symm_T_natCast (n : ℕ) :
    (oneLoopLaurentAlgEquiv R).symm (LaurentPolynomial.T (n : ℤ)) =
      ghostArrow R Quiver.OneLoop.loop ^ n := by
  rw [oneLoopLaurentAlgEquiv, AlgEquiv.ofAlgHom_symm_apply, oneLoopFromLaurent_T,
    zpow_natCast, Units.val_pow_eq_pow_val, val_oneLoopGhostUnit]

/-- The inverse of `oneLoopLaurentAlgEquiv` sends `T^{-n}` (`n : ℕ`) to `x̄_ℓ ^ n`. -/
theorem oneLoopLaurentAlgEquiv_symm_T_neg_natCast (n : ℕ) :
    (oneLoopLaurentAlgEquiv R).symm (LaurentPolynomial.T (-(n : ℤ))) =
      realArrow R Quiver.OneLoop.loop ^ n := by
  rw [oneLoopLaurentAlgEquiv, AlgEquiv.ofAlgHom_symm_apply, oneLoopFromLaurent_T,
    zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, val_inv_oneLoopGhostUnit]

private theorem ghostPath_oneLoop_eq_pow {u v : Quiver.OneLoop} (p : Path u v) :
    ghostPath R p = ghostArrow R Quiver.OneLoop.loop ^ p.length := by
  induction p with
  | nil => cases u; rw [ghostPath_nil, Path.length_nil, pow_zero, vertex_oneLoop_eq_one]
  | @cons v w p e ih =>
    cases u; cases v; cases w
    rw [Subsingleton.elim e Quiver.OneLoop.loop, ghostPath_cons, Path.length_cons, pow_succ, ih]

private theorem realPath_oneLoop_eq_pow {u v : Quiver.OneLoop} (p : Path u v) :
    realPath R p = realArrow R Quiver.OneLoop.loop ^ p.length := by
  induction p with
  | nil => cases u; rw [realPath_nil, Path.length_nil, pow_zero, vertex_oneLoop_eq_one]
  | @cons v w p e ih =>
    cases u; cases v; cases w
    rw [Subsingleton.elim e Quiver.OneLoop.loop, realPath_cons, Path.length_cons, pow_succ', ih]

/-- `oneLoopLaurentAlgEquiv` sends `(oneLoopGhostUnit R ^ d).val` to `T^d` for every `d : ℤ`. -/
@[simp] theorem oneLoopLaurentAlgEquiv_val_zpow_oneLoopGhostUnit (d : ℤ) :
    oneLoopLaurentAlgEquiv R
      ((oneLoopGhostUnit R ^ d : (leavittPathAlgebra R Quiver.OneLoop)ˣ).val) =
      LaurentPolynomial.T d := by
  rcases Int.eq_nat_or_neg d with ⟨n, rfl | rfl⟩
  · simp [zpow_natCast]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, val_inv_oneLoopGhostUnit]; simp

/-- The inverse of `oneLoopLaurentAlgEquiv` sends `T^d` (`d : ℤ`) to
`(oneLoopGhostUnit R ^ d).val`. -/
@[simp] theorem oneLoopLaurentAlgEquiv_symm_T (d : ℤ) :
    (oneLoopLaurentAlgEquiv R).symm (LaurentPolynomial.T d) =
      (oneLoopGhostUnit R ^ d : (leavittPathAlgebra R Quiver.OneLoop)ˣ).val := by
  rw [oneLoopLaurentAlgEquiv, AlgEquiv.ofAlgHom_symm_apply, oneLoopFromLaurent_T]

/-- For every `d : ℤ`, `(oneLoopGhostUnit R ^ d).val` lies in `grade R Quiver.OneLoop d`. -/
theorem val_zpow_oneLoopGhostUnit_mem_grade (d : ℤ) :
    (oneLoopGhostUnit R ^ d : (leavittPathAlgebra R Quiver.OneLoop)ˣ).val ∈
      grade R Quiver.OneLoop d := by
  rcases Int.eq_nat_or_neg d with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, Units.val_pow_eq_pow_val, val_oneLoopGhostUnit]
    simpa using SetLike.pow_mem_graded n (ghostArrow_mem_grade_one R Quiver.OneLoop.loop)
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, val_inv_oneLoopGhostUnit]
    simpa using SetLike.pow_mem_graded n (realArrow_mem_grade_neg_one R Quiver.OneLoop.loop)

/-- The `d`-th homogeneous component `grade R Quiver.OneLoop d` is the `R`-span of
`(oneLoopGhostUnit R ^ d).val`. -/
theorem grade_oneLoop_eq_span (d : ℤ) :
    grade R Quiver.OneLoop d =
      Submodule.span R {(oneLoopGhostUnit R ^ d : (leavittPathAlgebra R Quiver.OneLoop)ˣ).val} := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (val_zpow_oneLoopGhostUnit_mem_grade R d))
  rw [grade_eq_span_ghostMonomialSetOfDeg, Submodule.span_le]
  rintro z hz
  obtain ⟨u, v, w, μ, ν, rfl, rfl⟩ := (mem_ghostMonomialSetOfDeg_iff R Quiver.OneLoop).mp hz
  have hunit : ghostPath R μ * realPath R ν =
      (oneLoopGhostUnit R ^ ((μ.length : ℤ) - (ν.length : ℤ)) :
        (leavittPathAlgebra R Quiver.OneLoop)ˣ).val := by
    rw [ghostPath_oneLoop_eq_pow, realPath_oneLoop_eq_pow, ← val_oneLoopGhostUnit,
      ← val_inv_oneLoopGhostUnit, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← Units.val_mul, ← zpow_add,
      ← sub_eq_add_neg]
  exact hunit ▸ Submodule.subset_span rfl

/-- `oneLoopLaurentAlgEquiv` identifies the `d`-th homogeneous component `grade R Quiver.OneLoop d`
with `R · T^d` (`Submodule.span R {(LaurentPolynomial.T d : LaurentPolynomial R)}`). -/
theorem map_grade_oneLoopLaurentAlgEquiv (d : ℤ) :
    (grade R Quiver.OneLoop d).map (oneLoopLaurentAlgEquiv R).toLinearMap =
      Submodule.span R {(LaurentPolynomial.T d : LaurentPolynomial R)} := by
  rw [grade_oneLoop_eq_span, Submodule.map_span, Set.image_singleton]; simp

/-- Canonical `R`-linear equivalence between `grade R Quiver.OneLoop d` and
`Submodule.span R {(LaurentPolynomial.T d : LaurentPolynomial R)}`. -/
noncomputable def gradeOneLoopLaurentEquiv (d : ℤ) :
    grade R Quiver.OneLoop d ≃ₗ[R]
      Submodule.span R {(LaurentPolynomial.T d : LaurentPolynomial R)} where
  toFun x := ⟨oneLoopLaurentAlgEquiv R x.val,
    map_grade_oneLoopLaurentAlgEquiv R d ▸ ⟨x.val, x.property, rfl⟩⟩
  map_add' x y := Subtype.ext (map_add (oneLoopLaurentAlgEquiv R) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (oneLoopLaurentAlgEquiv R) r x.val)
  invFun p := ⟨(oneLoopLaurentAlgEquiv R).symm p.val, by
    have hp : p.val ∈ (grade R Quiver.OneLoop d).map (oneLoopLaurentAlgEquiv R).toLinearMap := by
      rw [map_grade_oneLoopLaurentAlgEquiv]; exact p.property
    obtain ⟨z, hz, hzp⟩ := hp
    have heq : (oneLoopLaurentAlgEquiv R).symm p.val = z := by
      rw [← hzp]; exact (oneLoopLaurentAlgEquiv R).symm_apply_apply z
    exact heq ▸ hz⟩
  left_inv x := Subtype.ext ((oneLoopLaurentAlgEquiv R).symm_apply_apply x.val)
  right_inv p := Subtype.ext ((oneLoopLaurentAlgEquiv R).apply_symm_apply p.val)

/-- `gradeOneLoopLaurentEquiv` agrees with `oneLoopLaurentAlgEquiv` on ambient elements. -/
@[simp] theorem coe_gradeOneLoopLaurentEquiv_apply (d : ℤ) (x : grade R Quiver.OneLoop d) :
    (gradeOneLoopLaurentEquiv R d x : LaurentPolynomial R) = oneLoopLaurentAlgEquiv R x.val := by
  rw [gradeOneLoopLaurentEquiv]; rfl

/-- `(gradeOneLoopLaurentEquiv R d).symm` agrees with `(oneLoopLaurentAlgEquiv R).symm`. -/
@[simp] theorem coe_gradeOneLoopLaurentEquiv_symm_apply (d : ℤ)
    (p : Submodule.span R {(LaurentPolynomial.T d : LaurentPolynomial R)}) :
    ((gradeOneLoopLaurentEquiv R d).symm p : leavittPathAlgebra R Quiver.OneLoop) =
      (oneLoopLaurentAlgEquiv R).symm p.val := by
  rw [gradeOneLoopLaurentEquiv]; rfl

/-- Canonical `R`-linear equivalence `grade R Quiver.OneLoop d ≃ₗ[R] R` identifying each
homogeneous component `L_R(E_1)_d` with `R` via the degree-`d` Laurent coefficient. -/
noncomputable def gradeOneLoopScalarEquiv (d : ℤ) :
    grade R Quiver.OneLoop d ≃ₗ[R] R where
  toFun x := (oneLoopLaurentAlgEquiv R x.val).coeff d
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  invFun r := ⟨r • (oneLoopGhostUnit R ^ d : (leavittPathAlgebra R Quiver.OneLoop)ˣ).val,
    Submodule.smul_mem _ r (val_zpow_oneLoopGhostUnit_mem_grade R d)⟩
  left_inv x := by
    apply Subtype.ext
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ((grade_oneLoop_eq_span R d).le x.property)
    change ((oneLoopLaurentAlgEquiv R x.val).coeff d) •
      (oneLoopGhostUnit R ^ d : (leavittPathAlgebra R Quiver.OneLoop)ˣ).val = x.val
    rw [← hr, map_smul, oneLoopLaurentAlgEquiv_val_zpow_oneLoopGhostUnit]; simp
  right_inv r := by
    change (oneLoopLaurentAlgEquiv R (r • _)).coeff d = r
    rw [map_smul, oneLoopLaurentAlgEquiv_val_zpow_oneLoopGhostUnit]; simp

/-- `gradeOneLoopScalarEquiv` extracts the `d`-th Laurent coefficient. -/
@[simp] theorem gradeOneLoopScalarEquiv_apply (d : ℤ) (x : grade R Quiver.OneLoop d) :
    gradeOneLoopScalarEquiv R d x = (oneLoopLaurentAlgEquiv R x.val).coeff d := by
  rw [gradeOneLoopScalarEquiv]; rfl

/-- `(gradeOneLoopScalarEquiv R d).symm` scales `(oneLoopGhostUnit R ^ d).val`. -/
@[simp] theorem coe_gradeOneLoopScalarEquiv_symm_apply (d : ℤ) (r : R) :
    ((gradeOneLoopScalarEquiv R d).symm r : leavittPathAlgebra R Quiver.OneLoop) =
      r • (oneLoopGhostUnit R ^ d : (leavittPathAlgebra R Quiver.OneLoop)ˣ).val := by
  rw [gradeOneLoopScalarEquiv]; rfl

end LeavittPathAlgebra
end OneLoop

/-! ### 3. The `A_2` Leavitt path algebra (`LineQuiver 2`) and `2 × 2` matrices -/

/-- The initial vertex `0` of the linearly oriented two-vertex quiver `LineQuiver 2`. -/
def lineTwoZero : LineQuiver 2 :=
  OrientedQuiver.vertex (SimpleGraph.pathGraph 2) (Orientation.ofLinearOrder _) 0

/-- Explicit unfolding formula for `lineTwoZero`. -/
theorem lineTwoZero_def :
    lineTwoZero =
      OrientedQuiver.vertex (SimpleGraph.pathGraph 2) (Orientation.ofLinearOrder _) 0 := by
  rw [lineTwoZero]

/-- The terminal sink vertex `1` of `LineQuiver 2`. -/
def lineTwoOne : LineQuiver 2 :=
  OrientedQuiver.vertex (SimpleGraph.pathGraph 2) (Orientation.ofLinearOrder _) 1

/-- Explicit unfolding formula for `lineTwoOne`. -/
theorem lineTwoOne_def :
    lineTwoOne =
      OrientedQuiver.vertex (SimpleGraph.pathGraph 2) (Orientation.ofLinearOrder _) 1 := by
  rw [lineTwoOne]

@[simp] theorem vertexEquiv_symm_lineTwoZero :
    (OrientedQuiver.vertexEquiv _ _).symm lineTwoZero = 0 := by
  rw [lineTwoZero_def, OrientedQuiver.vertexEquiv_symm_vertex]

@[simp] theorem vertexEquiv_symm_lineTwoOne :
    (OrientedQuiver.vertexEquiv _ _).symm lineTwoOne = 1 := by
  rw [lineTwoOne_def, OrientedQuiver.vertexEquiv_symm_vertex]

/-- The two vertices `lineTwoZero` and `lineTwoOne` of `LineQuiver 2` are distinct. -/
theorem lineTwoZero_ne_lineTwoOne : lineTwoZero ≠ lineTwoOne := fun h ↦ by
  have h01 := congrArg (OrientedQuiver.vertexEquiv _ _).symm h
  rw [vertexEquiv_symm_lineTwoZero, vertexEquiv_symm_lineTwoOne] at h01
  exact Fin.zero_ne_one h01

/-- Every vertex of `LineQuiver 2` is either `lineTwoZero` or `lineTwoOne`. -/
theorem lineQuiverTwo_eq_zero_or_one (v : LineQuiver 2) :
    v = lineTwoZero ∨ v = lineTwoOne := by
  obtain ⟨i, rfl⟩ := (OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 2)
    (Orientation.ofLinearOrder _)).surjective v
  rw [OrientedQuiver.vertexEquiv_apply]
  fin_cases i <;> [exact Or.inl lineTwoZero_def.symm; exact Or.inr lineTwoOne_def.symm]

/-- The unique arrow `0 ⟶ 1` in `LineQuiver 2`. -/
def lineTwoArrow : lineTwoZero ⟶ lineTwoOne := by
  rw [lineTwoZero_def, lineTwoOne_def]
  exact OrientedQuiver.arrow (SimpleGraph.pathGraph 2) (Orientation.ofLinearOrder _)
    (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
    ((Orientation.mem_ofLinearOrder_iff _ _).mpr (by decide))

/-- Every arrow in `LineQuiver 2` goes from `lineTwoZero` to `lineTwoOne`. -/
theorem lineQuiverTwo_arrow_endpoints {u v : LineQuiver 2} (e : u ⟶ v) :
    u = lineTwoZero ∧ v = lineTwoOne := by
  have h := LineQuiver.index_add_one_eq e
  rcases lineQuiverTwo_eq_zero_or_one u with rfl | rfl <;>
    rcases lineQuiverTwo_eq_zero_or_one v with rfl | rfl <;>
    simp only [vertexEquiv_symm_lineTwoZero, vertexEquiv_symm_lineTwoOne,
      Fin.val_zero, Fin.val_one] at h <;> first | exact ⟨rfl, rfl⟩ | omega

/-- Vertex `0` (`lineTwoZero`) in `LineQuiver 2` is regular. -/
theorem isRegularVertex_lineTwoZero : _root_.Quiver.IsRegularVertex lineTwoZero :=
  ⟨⟨⟨lineTwoOne, lineTwoArrow⟩⟩, inferInstance⟩

/-- Vertex `1` (`lineTwoOne`) in `LineQuiver 2` is a sink. -/
theorem isSink_lineTwoOne : Quiver.IsSink lineTwoOne :=
  (Quiver.isSink_iff lineTwoOne).mpr fun _ ↦
    ⟨fun e ↦ lineTwoZero_ne_lineTwoOne (lineQuiverTwo_arrow_endpoints e).1.symm⟩

section LineTwoMatrix
variable (R : Type w) [CommRing R]

private def lineTwoIdx (v : LineQuiver 2) : Fin 2 :=
  (OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 2) (Orientation.ofLinearOrder _)).symm v

private theorem lineTwoSingle_mul {u v : LineQuiver 2} (e : u ⟶ v) :
    lineTwoIdx u = 0 ∧ lineTwoIdx v = 1 := by
  obtain ⟨rfl, rfl⟩ := lineQuiverTwo_arrow_endpoints e
  exact ⟨vertexEquiv_symm_lineTwoZero, vertexEquiv_symm_lineTwoOne⟩

/-- Standard matrix-unit Cuntz--Krieger family for `LineQuiver 2` in `Matrix (Fin 2) (Fin 2) R`
(`0 ↦ E_{0,0}`, `1 ↦ E_{1,1}`, `x_α ↦ E_{1,0}`, `y_α ↦ E_{0,1}`). -/
def lineTwoMatrixCKFamily :
    CuntzKriegerFamily (LineQuiver 2) (Matrix (Fin 2) (Fin 2) R) where
  vertex v := Matrix.single (lineTwoIdx v) (lineTwoIdx v) 1
  realArrow _ := Matrix.single 1 0 1; ghostArrow _ := Matrix.single 0 1 1
  vertex_idem v := by
    change Matrix.single _ _ _ * Matrix.single _ _ _ = _
    rw [Matrix.single_mul_single_same, mul_one]
  vertex_ortho {u v} h := by
    have hidx : lineTwoIdx u ≠ lineTwoIdx v := fun heq ↦
      h ((OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 2)
        (Orientation.ofLinearOrder _)).symm.injective heq)
    exact Matrix.single_mul_single_of_ne 1 (lineTwoIdx u) (lineTwoIdx u) (lineTwoIdx v) hidx 1
  sum_vertex := by
    intro inst
    obtain rfl : inst = OrientedQuiver.instFintypeOfFinite
        (SimpleGraph.pathGraph 2) (Orientation.ofLinearOrder _) := Subsingleton.elim _ _
    have hbij : ∑ v : LineQuiver 2, Matrix.single (lineTwoIdx v) (lineTwoIdx v) (1 : R) =
        ∑ i : Fin 2, Matrix.single i i (1 : R) :=
      Equiv.sum_comp (OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 2)
        (Orientation.ofLinearOrder _)).symm (fun i ↦ Matrix.single i i (1 : R))
    rw [hbij, Matrix.sum_single_one]
  vertex_mul_realArrow e := by rw [(lineTwoSingle_mul e).2, Matrix.single_mul_single_same, mul_one]
  realArrow_mul_vertex e := by rw [(lineTwoSingle_mul e).1, Matrix.single_mul_single_same, mul_one]
  vertex_mul_ghostArrow e := by rw [(lineTwoSingle_mul e).1, Matrix.single_mul_single_same, mul_one]
  ghostArrow_mul_vertex e := by
    rw [(lineTwoSingle_mul e).2, Matrix.single_mul_single_same, mul_one]
  ck_one_diag e := by rw [(lineTwoSingle_mul e).2, Matrix.single_mul_single_same, mul_one]
  ck_one_offDiag e f h := by
    obtain ⟨rfl, rfl⟩ := lineQuiverTwo_arrow_endpoints e
    obtain ⟨_, rfl⟩ := lineQuiverTwo_arrow_endpoints f
    exact absurd (congrArg (Sigma.mk lineTwoOne) (Subsingleton.elim e f)) h
  ck_two u hu := by
    intro _
    rcases lineQuiverTwo_eq_zero_or_one u with rfl | rfl
    · let s₀ : _root_.Quiver.Star lineTwoZero := ⟨lineTwoOne, lineTwoArrow⟩
      rw [Finset.sum_eq_single s₀]
      · simp [lineTwoIdx, Matrix.single_mul_single_same]
      · rintro ⟨_, f⟩ _ hne; obtain ⟨_, rfl⟩ := lineQuiverTwo_arrow_endpoints f
        exact absurd (congrArg (Sigma.mk lineTwoOne) (Subsingleton.elim f lineTwoArrow)) hne
      · intro hs; exact absurd (Finset.mem_univ s₀) hs
    · exact absurd isSink_lineTwoOne hu.not_isSink

@[simp] theorem lineTwoMatrixCKFamily_vertex_zero :
    (lineTwoMatrixCKFamily R).vertex lineTwoZero = Matrix.single 0 0 1 := by
  simp [lineTwoMatrixCKFamily, lineTwoIdx]

@[simp] theorem lineTwoMatrixCKFamily_vertex_one :
    (lineTwoMatrixCKFamily R).vertex lineTwoOne = Matrix.single 1 1 1 := by
  simp [lineTwoMatrixCKFamily, lineTwoIdx]

@[simp] theorem lineTwoMatrixCKFamily_realArrow {u v : LineQuiver 2} (e : u ⟶ v) :
    (lineTwoMatrixCKFamily R).realArrow e = Matrix.single 1 0 1 := by rw [lineTwoMatrixCKFamily]

@[simp] theorem lineTwoMatrixCKFamily_ghostArrow {u v : LineQuiver 2} (e : u ⟶ v) :
    (lineTwoMatrixCKFamily R).ghostArrow e = Matrix.single 0 1 1 := by rw [lineTwoMatrixCKFamily]

namespace LeavittPathAlgebra

@[simp] theorem ghostArrow_mul_realArrow_lineTwoArrow :
    ghostArrow R lineTwoArrow * realArrow R lineTwoArrow = vertex R lineTwoZero := by
  let _ : Fintype (_root_.Quiver.Star lineTwoZero) := Fintype.ofFinite _
  let s₀ : _root_.Quiver.Star lineTwoZero := ⟨lineTwoOne, lineTwoArrow⟩
  have h := vertex_eq_sum_ghostArrow_mul_realArrow R lineTwoZero isRegularVertex_lineTwoZero
  rw [Finset.sum_eq_single s₀] at h
  · exact h.symm
  · rintro ⟨_, f⟩ _ hne; obtain ⟨_, rfl⟩ := lineQuiverTwo_arrow_endpoints f
    exact absurd (congrArg (Sigma.mk lineTwoOne) (Subsingleton.elim f lineTwoArrow)) hne
  · intro hs; exact absurd (Finset.mem_univ s₀) hs

private theorem vertex_zero_mul_realArrow_lineTwoArrow :
    vertex R lineTwoZero * realArrow R lineTwoArrow = 0 := by
  simpa using (canonicalCKFamily R (LineQuiver 2)).vertex_mul_realArrow_of_ne lineTwoArrow
    lineTwoZero_ne_lineTwoOne

private theorem vertex_one_mul_ghostArrow_lineTwoArrow :
    vertex R lineTwoOne * ghostArrow R lineTwoArrow = 0 := by
  simpa using (canonicalCKFamily R (LineQuiver 2)).vertex_mul_ghostArrow_of_ne lineTwoArrow
    lineTwoZero_ne_lineTwoOne.symm

@[simp] theorem realArrow_mul_realArrow_lineTwoArrow :
    realArrow R lineTwoArrow * realArrow R lineTwoArrow = 0 := by
  nth_rw 1 [← realArrow_mul_vertex R lineTwoArrow]
  rw [mul_assoc, vertex_zero_mul_realArrow_lineTwoArrow, mul_zero]

@[simp] theorem ghostArrow_mul_ghostArrow_lineTwoArrow :
    ghostArrow R lineTwoArrow * ghostArrow R lineTwoArrow = 0 := by
  nth_rw 1 [← ghostArrow_mul_vertex R lineTwoArrow]
  rw [mul_assoc, vertex_one_mul_ghostArrow_lineTwoArrow, mul_zero]

/-- In `leavittPathAlgebra R (LineQuiver 2)`, the two vertex idempotents sum to `1`. -/
theorem vertex_lineTwoZero_add_vertex_lineTwoOne :
    vertex R lineTwoZero + vertex R lineTwoOne = 1 := by
  have hsum := sum_vertex R (E := LineQuiver 2)
  rw [← Equiv.sum_comp (OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 2)
    (Orientation.ofLinearOrder _)) (vertex R), Fin.sum_univ_two] at hsum
  simpa only [OrientedQuiver.vertexEquiv_apply, ← lineTwoZero_def, ← lineTwoOne_def] using hsum

private noncomputable def lineTwoBasis : Fin 2 → Fin 2 → leavittPathAlgebra R (LineQuiver 2)
  | 0, 0 => vertex R lineTwoZero | 0, 1 => ghostArrow R lineTwoArrow
  | 1, 0 => realArrow R lineTwoArrow | 1, 1 => vertex R lineTwoOne

private theorem lineTwoBasis_mul (i j k l : Fin 2) :
    lineTwoBasis R i j * lineTwoBasis R k l = if j = k then lineTwoBasis R i l else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [lineTwoBasis, lineTwoZero_ne_lineTwoOne, lineTwoZero_ne_lineTwoOne.symm,
      vertex_zero_mul_realArrow_lineTwoArrow, vertex_one_mul_ghostArrow_lineTwoArrow]

private noncomputable def lineTwoFromMatrix :
    Matrix (Fin 2) (Fin 2) R →ₐ[R] leavittPathAlgebra R (LineQuiver 2) where
  toFun M := M 0 0 • vertex R lineTwoZero + M 0 1 • ghostArrow R lineTwoArrow +
    M 1 0 • realArrow R lineTwoArrow + M 1 1 • vertex R lineTwoOne
  map_one' := by simp [vertex_lineTwoZero_add_vertex_lineTwoOne]
  map_mul' M N := by
    have hsum : ∀ A : Matrix (Fin 2) (Fin 2) R,
        A 0 0 • vertex R lineTwoZero + A 0 1 • ghostArrow R lineTwoArrow +
          A 1 0 • realArrow R lineTwoArrow + A 1 1 • vertex R lineTwoOne =
        ∑ i : Fin 2, ∑ j : Fin 2, A i j • lineTwoBasis R i j := by
      intro A; simp [Fin.sum_univ_two, lineTwoBasis]; abel
    rw [hsum M, hsum N, hsum (M * N)]
    simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
      lineTwoBasis_mul, Fin.sum_univ_two]
    simp [mul_smul, add_smul]; abel
  map_zero' := by simp
  map_add' M N := by simp [add_smul]; abel
  commutes' r := by
    simp [Matrix.algebraMap_matrix_apply, Algebra.algebraMap_eq_smul_one,
      ← smul_add, vertex_lineTwoZero_add_vertex_lineTwoOne]

/-- **`A_2` Leavitt path algebra matrix isomorphism**: `leavittPathAlgebra R (LineQuiver 2)` is
canonically isomorphic as an `R`-algebra to `Matrix (Fin 2) (Fin 2) R`. -/
noncomputable def lineTwoMatrixAlgEquiv :
    leavittPathAlgebra R (LineQuiver 2) ≃ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  AlgEquiv.ofAlgHom (lift R (lineTwoMatrixCKFamily R)) (lineTwoFromMatrix R)
    (by ext M i j; fin_cases i <;> fin_cases j <;> simp [lineTwoFromMatrix])
    (by
      refine algHom_ext (fun v ↦ ?_) (fun e ↦ ?_) (fun e ↦ ?_)
      · rcases lineQuiverTwo_eq_zero_or_one v with rfl | rfl <;> simp [lineTwoFromMatrix]
      · obtain ⟨rfl, rfl⟩ := lineQuiverTwo_arrow_endpoints e
        obtain rfl := Subsingleton.elim e lineTwoArrow; simp [lineTwoFromMatrix]
      · obtain ⟨rfl, rfl⟩ := lineQuiverTwo_arrow_endpoints e
        obtain rfl := Subsingleton.elim e lineTwoArrow; simp [lineTwoFromMatrix])

/-- `lineTwoMatrixAlgEquiv` sends `vertex 0` to `E_{0, 0}`. -/
@[simp] theorem lineTwoMatrixAlgEquiv_vertex_zero :
    lineTwoMatrixAlgEquiv R (vertex R lineTwoZero) = Matrix.single 0 0 1 := by
  simp [lineTwoMatrixAlgEquiv]

/-- `lineTwoMatrixAlgEquiv` sends `vertex 1` to `E_{1, 1}`. -/
@[simp] theorem lineTwoMatrixAlgEquiv_vertex_one :
    lineTwoMatrixAlgEquiv R (vertex R lineTwoOne) = Matrix.single 1 1 1 := by
  simp [lineTwoMatrixAlgEquiv]

/-- `lineTwoMatrixAlgEquiv` sends `realArrow` to `E_{1, 0}`. -/
@[simp] theorem lineTwoMatrixAlgEquiv_realArrow :
    lineTwoMatrixAlgEquiv R (realArrow R lineTwoArrow) = Matrix.single 1 0 1 := by
  simp [lineTwoMatrixAlgEquiv]

/-- `lineTwoMatrixAlgEquiv` sends `ghostArrow` to `E_{0, 1}`. -/
@[simp] theorem lineTwoMatrixAlgEquiv_ghostArrow :
    lineTwoMatrixAlgEquiv R (ghostArrow R lineTwoArrow) = Matrix.single 0 1 1 := by
  simp [lineTwoMatrixAlgEquiv]

/-- Explicit `4`-term inverse formula for `lineTwoMatrixAlgEquiv`. -/
@[simp] theorem lineTwoMatrixAlgEquiv_symm_apply (M : Matrix (Fin 2) (Fin 2) R) :
    (lineTwoMatrixAlgEquiv R).symm M =
      M 0 0 • vertex R lineTwoZero + M 0 1 • ghostArrow R lineTwoArrow +
        M 1 0 • realArrow R lineTwoArrow + M 1 1 • vertex R lineTwoOne := by
  rw [lineTwoMatrixAlgEquiv, AlgEquiv.ofAlgHom_symm_apply]; rfl

/-- Explicit `4`-term inverse formula in terms of the range idempotent `ȳ_α x̄_α = p̄_0`. -/
theorem lineTwoMatrixAlgEquiv_symm_eq_range (M : Matrix (Fin 2) (Fin 2) R) :
    (lineTwoMatrixAlgEquiv R).symm M =
      M 0 0 • (ghostArrow R lineTwoArrow * realArrow R lineTwoArrow) + M 0 1 • ghostArrow R
        lineTwoArrow + M 1 0 • realArrow R lineTwoArrow + M 1 1 • vertex R lineTwoOne := by
  rw [lineTwoMatrixAlgEquiv_symm_apply, ghostArrow_mul_realArrow_lineTwoArrow]

end LeavittPathAlgebra
end LineTwoMatrix

/-! ### 4. The rose quiver `RoseQuiver n`, Leavitt's module isomorphism, and failure of IBN -/

/-- The *`n`-petal rose quiver* `R_n`: a single vertex carrying `n` loop arrows (`Fin n`). -/
inductive RoseQuiver (n : ℕ) : Type
  /-- The unique vertex of the `n`-petal rose quiver. -/ | vertex deriving DecidableEq

namespace RoseQuiver

/-- `RoseQuiver n` has a unique vertex. -/
instance instUnique (n : ℕ) : Unique (RoseQuiver n) := ⟨⟨vertex⟩, fun v ↦ by cases v; rfl⟩

/-- `RoseQuiver n` is a `Fintype` of cardinality `1`. -/
instance instFintype (n : ℕ) : Fintype (RoseQuiver n) := Fintype.ofSubsingleton vertex

/-- `Quiver` structure on `RoseQuiver n` with `Fin n` loop arrows at the unique vertex. -/
instance instQuiver (n : ℕ) : _root_.Quiver (RoseQuiver n) where Hom _ _ := Fin n

/-- The `i`-th loop arrow (`i : Fin n`) at the unique vertex of `RoseQuiver n`. -/
def petal {n : ℕ} (i : Fin n) : (vertex : RoseQuiver n) ⟶ vertex := i

/-- Explicit unfolding formula for `RoseQuiver.petal`. -/
theorem petal_def {n : ℕ} (i : Fin n) : petal i = (i : (vertex : RoseQuiver n) ⟶ vertex) := by
  rw [petal]

/-- The petal indexing `RoseQuiver.petal : Fin n → (vertex ⟶ vertex)` is injective. -/
theorem petal_injective {n : ℕ} : Function.Injective (@petal n) := fun _ _ h ↦ h

/-- Canonical bijection between the outgoing star at `RoseQuiver.vertex` and `Fin n`. -/
def starEquivFin (n : ℕ) : _root_.Quiver.Star (vertex : RoseQuiver n) ≃ Fin n :=
  ⟨fun ⟨⟨⟩, e⟩ ↦ e, fun i ↦ ⟨vertex, petal i⟩, fun ⟨⟨⟩, _⟩ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem starEquivFin_apply_petal {n : ℕ} (i : Fin n) :
    starEquivFin n ⟨vertex, petal i⟩ = i := by rw [starEquivFin]; rfl

@[simp] theorem starEquivFin_symm_apply {n : ℕ} (i : Fin n) :
    (starEquivFin n).symm i = ⟨vertex, petal i⟩ := by rw [starEquivFin]; rfl

@[simp] theorem starEquivFin_symm_snd {n : ℕ} (i : Fin n) :
    ((starEquivFin n).symm i).2 = petal i := by rw [starEquivFin]; rfl

/-- For `n ≥ 1` (`[NeZero n]`), the unique vertex of `RoseQuiver n` is regular. -/
theorem isRegularVertex_roseQuiver {n : ℕ} [NeZero n] :
    _root_.Quiver.IsRegularVertex (vertex : RoseQuiver n) :=
  ⟨⟨⟨vertex, petal ⟨0, NeZero.pos n⟩⟩⟩, (starEquivFin n).finite_iff.mpr inferInstance⟩

/-- For `n = 0`, the unique vertex of `RoseQuiver 0` is a sink. -/
theorem isSink_roseQuiver_zero : Quiver.IsSink (vertex : RoseQuiver 0) :=
  (Quiver.isSink_iff _).mpr fun b ↦ by cases b; exact Fin.isEmpty

end RoseQuiver

/-- Leavitt's algebra `L_R(1, n) := leavittPathAlgebra R (RoseQuiver n)` on `n` petal generators. -/
noncomputable abbrev leavittAlgebra (R : Type w) [CommRing R] (n : ℕ) : Type _ :=
  leavittPathAlgebra R (RoseQuiver n)

namespace LeavittPathAlgebra
section RoseModule
variable (R : Type w) [CommRing R] (n : ℕ)

/-- In `leavittAlgebra R n`, the unique vertex idempotent equals `1`. -/
@[simp] theorem vertex_roseQuiver_eq_one : vertex R (RoseQuiver.vertex : RoseQuiver n) = 1 := by
  have h := sum_vertex R (E := RoseQuiver n); rwa [Fintype.sum_unique] at h

/-- First Cuntz--Krieger relation `x_i y_j = δ_{i, j}` in `leavittAlgebra R n`. -/
theorem rose_realArrow_mul_ghostArrow (i j : Fin n) :
    realArrow R (RoseQuiver.petal i) * ghostArrow R (RoseQuiver.petal j) =
      if i = j then 1 else 0 := by
  split_ifs with h
  · subst h; rw [realArrow_mul_ghostArrow_self, vertex_roseQuiver_eq_one]
  · exact realArrow_mul_ghostArrow_of_ne R _ _ fun hstar ↦
      h (RoseQuiver.petal_injective (eq_of_heq (Sigma.mk.inj hstar).2))

/-- Diagonal CK1 relation `x_i y_i = 1` for each petal `i : Fin n` in `leavittAlgebra R n`. -/
theorem rose_realArrow_mul_ghostArrow_self (i : Fin n) :
    realArrow R (RoseQuiver.petal i) * ghostArrow R (RoseQuiver.petal i) = 1 := by
  rw [rose_realArrow_mul_ghostArrow, ite_eq_left rfl]

/-- Off-diagonal CK1 relation `x_i y_j = 0` for distinct petals `i ≠ j` in `leavittAlgebra R n`. -/
theorem rose_realArrow_mul_ghostArrow_of_ne {i j : Fin n} (h : i ≠ j) :
    realArrow R (RoseQuiver.petal i) * ghostArrow R (RoseQuiver.petal j) = 0 := by
  rw [rose_realArrow_mul_ghostArrow, ite_eq_right h]

/-- Second Cuntz--Krieger relation `∑_{i : Fin n} y_i x_i = 1` in `leavittAlgebra R n` (`n ≥ 1`). -/
theorem sum_rose_ghostArrow_mul_realArrow [NeZero n] :
    ∑ i : Fin n, ghostArrow R (RoseQuiver.petal i) * realArrow R (RoseQuiver.petal i) = 1 := by
  let _ : Fintype (_root_.Quiver.Star (RoseQuiver.vertex : RoseQuiver n)) :=
    Fintype.ofEquiv (Fin n) (RoseQuiver.starEquivFin n).symm
  have h := vertex_eq_sum_ghostArrow_mul_realArrow R (RoseQuiver.vertex : RoseQuiver n)
    RoseQuiver.isRegularVertex_roseQuiver
  rw [vertex_roseQuiver_eq_one] at h
  have hbij := Equiv.sum_comp (RoseQuiver.starEquivFin n).symm
    (fun s : _root_.Quiver.Star (RoseQuiver.vertex : RoseQuiver n) ↦
      ghostArrow R s.2 * realArrow R s.2)
  exact (Finset.sum_congr rfl fun i _ ↦ by rw [RoseQuiver.starEquivFin_symm_snd]).trans
    (hbij.trans h.symm)

/-- **Leavitt's left-module isomorphism**: for `n ≥ 1`, `leavittAlgebra R n` is isomorphic as a
left module over itself to `Fin n → leavittAlgebra R n` (`b ↦ (i ↦ b * y_i)`). -/
noncomputable def roseLeftModuleEquiv [NeZero n] :
    leavittAlgebra R n ≃ₗ[leavittAlgebra R n] (Fin n → leavittAlgebra R n) where
  toFun b i := b * ghostArrow R (RoseQuiver.petal i)
  map_add' b₁ b₂ := by ext i; exact add_mul b₁ b₂ _
  map_smul' c b := by ext i; exact mul_assoc c b _
  invFun a := ∑ i : Fin n, a i * realArrow R (RoseQuiver.petal i)
  left_inv b := by
    simp_rw [mul_assoc, ← Finset.mul_sum, sum_rose_ghostArrow_mul_realArrow, mul_one]
  right_inv a := by
    ext i; simp only [Finset.sum_mul, mul_assoc, rose_realArrow_mul_ghostArrow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; rw [ite_eq_right hji, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp] theorem roseLeftModuleEquiv_apply [NeZero n] (b : leavittAlgebra R n) (i : Fin n) :
    roseLeftModuleEquiv R n b i = b * ghostArrow R (RoseQuiver.petal i) := by
  rw [roseLeftModuleEquiv]; rfl

@[simp] theorem roseLeftModuleEquiv_symm_apply [NeZero n] (a : Fin n → leavittAlgebra R n) :
    (roseLeftModuleEquiv R n).symm a = ∑ i : Fin n, a i * realArrow R (RoseQuiver.petal i) := by
  rw [roseLeftModuleEquiv]; rfl

/-- **Leavitt's right-module isomorphism**: for `n ≥ 1`, `Fin n → leavittAlgebra R n` is isomorphic
as a right `leavittAlgebra R n`-module (`Module (leavittAlgebra R n)ᵐᵒᵖ`) to `leavittAlgebra R n`
(`a ↦ ∑ i, y_i * a i`). -/
noncomputable def roseRightModuleEquiv [NeZero n] :
    (Fin n → leavittAlgebra R n) ≃ₗ[(leavittAlgebra R n)ᵐᵒᵖ] leavittAlgebra R n where
  toFun a := ∑ i : Fin n, ghostArrow R (RoseQuiver.petal i) * a i
  map_add' a₁ a₂ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_def, MulOpposite.smul_eq_mul_unop, RingHom.id_apply, mul_assoc,
      Finset.sum_mul]
  invFun b i := realArrow R (RoseQuiver.petal i) * b
  left_inv a := by
    ext i; simp only [Finset.mul_sum, ← mul_assoc, rose_realArrow_mul_ghostArrow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; rw [ite_eq_right hji.symm, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  right_inv b := by
    simp_rw [← mul_assoc, ← Finset.sum_mul, sum_rose_ghostArrow_mul_realArrow, one_mul]

@[simp] theorem roseRightModuleEquiv_apply [NeZero n] (a : Fin n → leavittAlgebra R n) :
    roseRightModuleEquiv R n a = ∑ i : Fin n, ghostArrow R (RoseQuiver.petal i) * a i := by
  rw [roseRightModuleEquiv]; rfl

@[simp] theorem roseRightModuleEquiv_symm_apply [NeZero n] (b : leavittAlgebra R n) (i : Fin n) :
    (roseRightModuleEquiv R n).symm b i = realArrow R (RoseQuiver.petal i) * b := by
  rw [roseRightModuleEquiv]; rfl

/-- The `i`-th arithmetic shift operator `S_i : Module.End R (ℕ →₀ R)` (`ε_k ↦ ε_{n k + i}`). -/
noncomputable def roseShiftOp (i : Fin n) : Module.End R (ℕ →₀ R) :=
  Finsupp.lmapDomain R R (fun k ↦ n * k + i.val)

/-- The `i`-th residue-class quotient operator `T_i : Module.End R (ℕ →₀ R)` (`ε_m ↦ ε_{m / n}`
when `m % n = i`, and `0` otherwise). -/
noncomputable def roseProjOp (i : Fin n) : Module.End R (ℕ →₀ R) :=
  Finsupp.linearCombination R (fun m ↦ if m % n = i.val then Finsupp.single (m / n) 1 else 0)

@[simp] theorem roseShiftOp_single (i : Fin n) (k : ℕ) (r : R) :
    roseShiftOp R n i (Finsupp.single k r) = Finsupp.single (n * k + i.val) r := by
  rw [roseShiftOp, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

@[simp] theorem roseProjOp_single (i : Fin n) (m : ℕ) (r : R) :
    roseProjOp R n i (Finsupp.single m r) =
      if m % n = i.val then Finsupp.single (m / n) r else 0 := by
  rw [roseProjOp, Finsupp.linearCombination_single]; split_ifs <;> simp

private theorem roseProjOp_mul_roseShiftOp [NeZero n] (i j : Fin n) :
    roseProjOp R n i * roseShiftOp R n j = if i = j then 1 else 0 := by
  apply Finsupp.lhom_ext; intro k r
  rw [mul_apply_eq_comp, roseShiftOp_single, roseProjOp_single, Nat.mul_add_mod,
    Nat.mod_eq_of_lt j.isLt, Nat.mul_add_div (NeZero.pos n), Nat.div_eq_of_lt j.isLt, add_zero]
  by_cases h : i = j
  · subst h; simp
  · simp [h, (Fin.val_ne_of_ne h).symm]

private theorem sum_roseShiftOp_mul_roseProjOp [NeZero n] :
    ∑ i : Fin n, roseShiftOp R n i * roseProjOp R n i = 1 := by
  apply Finsupp.lhom_ext; intro m r
  rw [LinearMap.sum_apply, one_apply_eq_self]
  let i₀ : Fin n := ⟨m % n, Nat.mod_lt m (NeZero.pos n)⟩
  rw [Finset.sum_eq_single i₀]
  · rw [mul_apply_eq_comp, roseProjOp_single, ite_eq_left rfl, roseShiftOp_single]
    exact congrArg (Finsupp.single · r) (Nat.div_add_mod m n)
  · intro i _ hi
    rw [mul_apply_eq_comp, roseProjOp_single, ite_eq_right (fun h ↦ hi (Fin.ext h.symm)), map_zero]
  · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀

/-- Cuntz--Krieger `RoseQuiver n`-family on `Module.End R (ℕ →₀ R)` (`n ≥ 1`). -/
noncomputable def roseFinsuppCKFamily [NeZero n] :
    CuntzKriegerFamily (RoseQuiver n) (Module.End R (ℕ →₀ R)) where
  vertex _ := 1; realArrow e := roseProjOp R n e; ghostArrow e := roseShiftOp R n e
  vertex_idem _ := IsIdempotentElem.one; vertex_ortho {u v} h := absurd (Subsingleton.elim u v) h
  sum_vertex := by intro _; rw [Fintype.sum_unique]
  vertex_mul_realArrow _ := one_mul _; realArrow_mul_vertex _ := mul_one _
  vertex_mul_ghostArrow _ := one_mul _; ghostArrow_mul_vertex _ := mul_one _
  ck_one_diag _ := by rw [roseProjOp_mul_roseShiftOp, ite_eq_left rfl]
  ck_one_offDiag {u v v'} e f h := by
    cases u; cases v; cases v'
    rw [roseProjOp_mul_roseShiftOp, ite_eq_right (fun heq ↦ h (congrArg (Sigma.mk _) heq))]
  ck_two u _ := by
    intro _; cases u
    have hbij : ∑ i : Fin n, roseShiftOp R n i * roseProjOp R n i =
        ∑ s : _root_.Quiver.Star (RoseQuiver.vertex : RoseQuiver n),
          roseShiftOp R n s.2 * roseProjOp R n s.2 :=
      Equiv.sum_comp (RoseQuiver.starEquivFin n).symm
        (fun s : _root_.Quiver.Star (RoseQuiver.vertex : RoseQuiver n) ↦
          roseShiftOp R n s.2 * roseProjOp R n s.2)
    rw [← hbij, sum_roseShiftOp_mul_roseProjOp]

/-- Canonical `R`-algebra representation `leavittAlgebra R n →ₐ[R] Module.End R (ℕ →₀ R)`. -/
noncomputable def roseFinsuppRep [NeZero n] :
    leavittAlgebra R n →ₐ[R] Module.End R (ℕ →₀ R) :=
  lift R (roseFinsuppCKFamily R n)

@[simp] theorem roseFinsuppRep_realArrow [NeZero n] (i : Fin n) :
    roseFinsuppRep R n (realArrow R (RoseQuiver.petal i)) = roseProjOp R n i := by
  simp [roseFinsuppRep, roseFinsuppCKFamily, RoseQuiver.petal]

@[simp] theorem roseFinsuppRep_ghostArrow [NeZero n] (i : Fin n) :
    roseFinsuppRep R n (ghostArrow R (RoseQuiver.petal i)) = roseShiftOp R n i := by
  simp [roseFinsuppRep, roseFinsuppCKFamily, RoseQuiver.petal]

/-- Whenever `R` is nontrivial and `n ≥ 1`, `leavittAlgebra R n` is nontrivial (`0 ≠ 1`). -/
instance instNontrivialRoseQuiver [Nontrivial R] [NeZero n] : Nontrivial (leavittAlgebra R n) := by
  refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
  have h := DFunLike.congr_fun (congrArg (roseFinsuppRep R n) h01) (Finsupp.single 0 (1 : R))
  simp only [map_zero, map_one, LinearMap.zero_apply, one_apply_eq_self] at h
  have hcoeff := DFunLike.congr_fun h.symm 0; simp at hcoeff

/-- Over a nontrivial commutative ring `R`, the ghost generators `y_0, …, y_{n-1}` of
`leavittAlgebra R n` (`n ≥ 1`) are pairwise distinct. -/
theorem ghostArrow_petal_injective [Nontrivial R] [NeZero n] :
    Function.Injective (fun i : Fin n ↦ ghostArrow R (RoseQuiver.petal i)) := by
  intro i j hij
  have h := DFunLike.congr_fun (congrArg (roseFinsuppRep R n) hij) (Finsupp.single 0 (1 : R))
  simp only [roseFinsuppRep_ghostArrow, roseShiftOp_single, mul_zero, zero_add] at h
  by_contra hne
  have hcoeff := DFunLike.congr_fun h i.val; simp [(Fin.val_ne_of_ne hne).symm] at hcoeff

/-- Over a nontrivial commutative ring `R` and for `n ≥ 2`, `y_0` and `y_1` in `leavittAlgebra R n`
do not commute (`y_0 y_1 ≠ y_1 y_0`). -/
theorem ghostArrow_zero_mul_one_ne_comm [Nontrivial R] (hn : 2 ≤ n) :
    ghostArrow R (RoseQuiver.petal (⟨0, by omega⟩ : Fin n)) *
        ghostArrow R (RoseQuiver.petal (⟨1, by omega⟩ : Fin n)) ≠
      ghostArrow R (RoseQuiver.petal (⟨1, by omega⟩ : Fin n)) *
        ghostArrow R (RoseQuiver.petal (⟨0, by omega⟩ : Fin n)) := by
  have _ : NeZero n := ⟨by omega⟩
  intro hcomm
  have h := DFunLike.congr_fun (congrArg (roseFinsuppRep R n) hcomm) (Finsupp.single 0 (1 : R))
  simp only [map_mul, roseFinsuppRep_ghostArrow, mul_apply_eq_comp,
    roseShiftOp_single, mul_zero, zero_add, mul_one, add_zero] at h
  have hcoeff := DFunLike.congr_fun h n
  simp [show (1 : ℕ) ≠ n by omega] at hcoeff

/-- **Failure of Invariant Basis Number**: for `2 ≤ n`, `leavittAlgebra R n` fails
`InvariantBasisNumber` (and when `[Nontrivial R]`, `leavittAlgebra R n` is nontrivial by
`instNontrivialRoseQuiver`). -/
theorem not_invariantBasisNumber_roseQuiver (hn : 2 ≤ n) :
    ¬ InvariantBasisNumber (leavittAlgebra R n) := by
  have _ : NeZero n := ⟨by omega⟩
  intro hIBN
  let e : (Fin 1 → leavittAlgebra R n) ≃ₗ[leavittAlgebra R n] (Fin n → leavittAlgebra R n) :=
    (LinearEquiv.funUnique (Fin 1) (leavittAlgebra R n) (leavittAlgebra R n)).trans
      (roseLeftModuleEquiv R n)
  have h1n : 1 = n := @InvariantBasisNumber.eq_of_fin_equiv _ _ hIBN 1 n e
  omega

/-- Whenever `R` is nontrivial and `2 ≤ n`, `leavittAlgebra R n` is not left Noetherian. -/
theorem not_isNoetherianRing_roseQuiver (hn : 2 ≤ n) [Nontrivial R] :
    ¬ IsNoetherianRing (leavittAlgebra R n) := fun _ ↦
  have _ : NeZero n := ⟨by omega⟩
  not_invariantBasisNumber_roseQuiver R n hn inferInstance

/-- Whenever `R` is nontrivial and `2 ≤ n`, `leavittAlgebra R n` is noncommutative. -/
theorem not_comm_mul_roseQuiver (hn : 2 ≤ n) [Nontrivial R] :
    ¬ Std.Commutative (α := leavittAlgebra R n) (· * ·) := fun h ↦
  ghostArrow_zero_mul_one_ne_comm R n hn (h.comm _ _)

end RoseModule
end LeavittPathAlgebra
end TauCeti
