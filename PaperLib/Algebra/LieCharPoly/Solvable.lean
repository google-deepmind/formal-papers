module

public import PaperLib.Algebra.LieCharPoly.Basic
public import PaperLib.Algebra.LieCharPoly.LinearFactors
public import PaperLib.Algebra.LieCharPoly.Sl2CharPoly
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import PaperLib.Algebra.LieCharPoly.SolvableSplitting
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import TauCeti.Algebra.Lie.GeneralLinear.Radical
import TauCeti.Algebra.Lie.LeviDecomposition.Solvable
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Algebra.Lie.Sl2.Standard
import TauCeti.Algebra.Lie.Solvable.Basic

/-!
# Hu--Zhang Solvability Criterion via Multivariable Characteristic Polynomials

This module proves the Hu--Zhang solvability criterion
(`LieModule.isSolvable_range_toEnd_iff_splitsLinear_map_charPoly` and its
kernel/faithful/adjoint/algebraically-closed corollaries) together with non-vacuity and
solvable-kernel sharpness witnesses on `TauCeti.Sl2Std ℚ 1` and `TauCeti.Sl2Std ℚ 0`.

## References

* Amin Geng, Shoumin Liu, Xumin Wang, *Characteristic polynomials and finitely dimensional
  representations of simple Lie Algebras*, arXiv:2211.00979 (2022) (source licensed under CC0
  1.0).
-/

public section

namespace LieModule

section HuZhang

open LieAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem splitsLinear_of_rename_sum_inr {E ι₁ ι₂ : Type*} [Field E] [Finite ι₁]
    [Finite ι₂] {p : MvPolynomial (Option ι₂) E} (hp_hom : p.IsHomogeneous p.totalDegree)
    (hp_eval : MvPolynomial.eval (Option.elim' (1 : E) 0) p = 1)
    (hsplit : MvPolynomial.SplitsLinear
      (MvPolynomial.rename (Option.map (Sum.inr : ι₂ → ι₁ ⊕ ι₂)) p)) :
    MvPolynomial.SplitsLinear p := by
  let _ := Fintype.ofFinite ι₁; let _ := Fintype.ofFinite ι₂
  have hcomp_ev : Option.elim' (1 : E) 0 ∘ Option.map (Sum.inr : ι₂ → ι₁ ⊕ ι₂) =
      Option.elim' (1 : E) 0 := funext fun x ↦ by cases x <;> rfl
  have hev : MvPolynomial.eval (Option.elim' (1 : E) 0)
      (MvPolynomial.rename (Option.map (Sum.inr : ι₂ → ι₁ ⊕ ι₂)) p) = 1 := by
    rw [MvPolynomial.eval_rename, hcomp_ev, hp_eval]
  obtain ⟨μ, hμ⟩ := (MvPolynomial.splitsLinear_iff_exists_weightPoly
    hp_hom.rename_isHomogeneous hev).mp hsplit
  let g : Option (ι₁ ⊕ ι₂) → MvPolynomial (Option ι₂) E := fun x ↦ match x with
    | none => MvPolynomial.X none | some (.inl _) => 0 | some (.inr j) => MvPolynomial.X (some j)
  have hcomp :
      (MvPolynomial.aeval g).comp (MvPolynomial.rename (Option.map (Sum.inr : ι₂ → ι₁ ⊕ ι₂))) =
        AlgHom.id E (MvPolynomial (Option ι₂) E) :=
    MvPolynomial.algHom_ext fun x ↦ by cases x <;> simp [g]
  have hleft : MvPolynomial.aeval g
      (MvPolynomial.rename (Option.map (Sum.inr : ι₂ → ι₁ ⊕ ι₂)) p) = p :=
    AlgHom.congr_fun hcomp p
  rw [← hleft, hμ, MvPolynomial.weightPoly_def, map_prod]
  refine MvPolynomial.splitsLinear_finsetProd _ _ fun w _ ↦ ?_; rw [map_pow]
  have hlin : MvPolynomial.aeval g (MvPolynomial.monicLinearPoly w) =
      MvPolynomial.monicLinearPoly (fun j ↦ w (.inr j)) := by
    rw [MvPolynomial.monicLinearPoly_def, MvPolynomial.monicLinearPoly_def, map_add,
      MvPolynomial.aeval_X, map_sum, Fintype.sum_sum_type,
      Finset.sum_eq_zero (fun i _ ↦ by simp [g]), zero_add]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [g]
  rw [hlin]; exact (MvPolynomial.splitsLinear_monicLinearPoly _).pow _

/-- **Hu--Zhang solvability criterion (image form)**: over a field `K` of characteristic zero and
any algebraically closed extension field `E`, `LieHom.range (toEnd K L V)` is solvable iff
`MvPolynomial.map (algebraMap K E) (charPoly K L V B)` splits linearly over `E`. -/
theorem isSolvable_range_toEnd_iff_splitsLinear_map_charPoly {K E L V ι : Type*} [Field K]
    [CharZero K] [Field E] [IsAlgClosed E] [Algebra K E] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V]
    [Fintype ι] (B : Module.Basis ι K L) :
    LieAlgebra.IsSolvable (LieHom.range (toEnd K L V)) ↔
      MvPolynomial.SplitsLinear (MvPolynomial.map (algebraMap K E) (charPoly K L V B)) := by
  refine ⟨fun h ↦ splitsLinear_map_charPoly_of_isSolvable_range B h, fun hsplit ↦ ?_⟩
  classical
  have _ : CharZero E := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K E)
  have _ : FiniteDimensional K L := Module.Finite.of_basis B
  by_contra hnot_solv
  let I : LieIdeal K L := (toEnd K L V).ker
  obtain ⟨W, hIW⟩ := Submodule.exists_isCompl I.toSubmodule
  let bI := Module.finBasis K I; let bW := Module.finBasis K W
  let B' := (bI.prod bW).map (Submodule.prodEquivOfIsCompl I.toSubmodule W hIW)
  let L₁ := LieHom.range (toEnd K L V)
  let projW : W →ₗ[K] L₁ := (toEnd K L V).rangeRestrict.toLinearMap.comp W.subtype
  have hprojW_inj : Function.Injective projW := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
    have hwI : (w : L) ∈ I := by
      simpa [I, projW, LieHom.mem_ker] using congrArg Subtype.val (LinearMap.mem_ker.mp hw)
    exact Subtype.ext (Submodule.disjoint_def.1 hIW.disjoint _ hwI w.property)
  have hprojW_surj : Function.Surjective projW := by
    rintro ⟨_, x, rfl⟩
    obtain ⟨i, hi, w, hw, hxw⟩ := Submodule.mem_sup.mp (hIW.sup_eq_top ▸ Submodule.mem_top (x := x))
    have hi0 : toEnd K L V i = 0 := (LieHom.mem_ker).mp hi
    exact ⟨⟨w, hw⟩, Subtype.ext (by
      change toEnd K L V w = toEnd K L V x; rw [← hxw, map_add, hi0, zero_add])⟩
  let B₁ := bW.map (LinearEquiv.ofBijective projW ⟨hprojW_inj, hprojW_surj⟩)
  have hB'_eq : charPoly K L V B' =
      MvPolynomial.rename (Option.map Sum.inr) (charPoly K L₁ V B₁) := by
    let φ : L →ₗ⁅K⁆ L₁ := (toEnd K L V).rangeRestrict
    let m : Matrix (Fin (Module.finrank K I) ⊕ Fin (Module.finrank K W))
        (Fin (Module.finrank K W)) K :=
      Matrix.of fun r c ↦ match r with | .inl _ => 0 | .inr j => if j = c then 1 else 0
    have hm : ∀ r, φ (B' r) = ∑ c, m r c • B₁ c := fun r ↦ by
      cases r with
      | inl i =>
        have hmem : B' (.inl i) ∈ I := by
          dsimp only [B']; rw [Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl',
            Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd]
          simp [(bI i).property]
        have h0 : φ (B' (.inl i)) = 0 := Subtype.ext ((LieHom.mem_ker).mp hmem)
        simp [h0, m]
      | inr j =>
        have hB'val : (B' (.inr j) : L) = (bW j : L) := by
          dsimp only [B']
          rw [Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl',
            Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd,
            ZeroMemClass.coe_zero, zero_add]
        have hB1val : (B₁ j : L₁) = projW (bW j) := by
          dsimp only [B₁]; rw [Module.Basis.map_apply]; rfl
        have hB'j : φ (B' (.inr j)) = B₁ j := by
          rw [hB1val]; apply Subtype.ext
          change toEnd K L V (B' (.inr j)) = toEnd K L V (bW j)
          rw [hB'val]
        rw [hB'j, Finset.sum_eq_single j]
        · simp [m]
        · intro c _ hc; simp [m, hc.symm]
        · intro hj; exact False.elim (hj (Finset.mem_univ _))
    have hcomp := charPoly_compLieHom_of_matrix (V := V) φ B' B₁ m hm
    let inst1 := LieRingModule.compLieHom V φ; let inst2 := LieModule.compLieHom V φ
    have hpoly_eq : charPoly K L V B' = (let _ := inst1; let _ := inst2; charPoly K L V B') := by
      let c := Module.Free.chooseBasis K V
      conv_lhs => rw [charPoly_eq_det_genericCharMatrix (L := L) B' c]
      let _ := inst1; let _ := inst2
      conv_rhs => rw [charPoly_eq_det_genericCharMatrix (L := L) B' c]
    have hren : MvPolynomial.charPolyRename m =
        (MvPolynomial.rename (Option.map Sum.inr) :
          MvPolynomial (Option (Fin (Module.finrank K W))) K →ₐ[K] _) := by
      refine MvPolynomial.algHom_ext fun x ↦ ?_
      cases x with
      | none => simp
      | some c =>
        simp only [MvPolynomial.charPolyRename_X_some, MvPolynomial.rename_X, Option.map_some]
        rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun i _ ↦ by simp [m]), zero_add,
          Finset.sum_eq_single c]
        · simp [m]
        · intro j _ hj; simp [m, hj]
        · intro hc; exact False.elim (hc (Finset.mem_univ _))
    rw [hren] at hcomp; exact hpoly_eq.trans hcomp
  have hsplit' :=
    (splitsLinear_map_charPoly_basisChange_iff (V := V) (algebraMap K E) B B').mpr hsplit
  rw [hB'_eq, MvPolynomial.map_rename] at hsplit'
  let q := E ⊗[K] L₁; let W_E := E ⊗[K] V
  have hp_hom : (MvPolynomial.map (algebraMap K E) (charPoly K L₁ V B₁)).IsHomogeneous
      (MvPolynomial.map (algebraMap K E) (charPoly K L₁ V B₁)).totalDegree := by
    rw [map_charPoly_baseChange (R := K) (A := E) B₁, totalDegree_charPoly]
    exact isHomogeneous_charPoly (B₁.baseChange E)
  have hp_eval : MvPolynomial.eval (Option.elim' (1 : E) 0)
      (MvPolynomial.map (algebraMap K E) (charPoly K L₁ V B₁)) = 1 := by
    have heq : (Option.elim' (1 : E) 0 : Option (Fin (Module.finrank K W)) → E) =
        fun x ↦ Option.elim x 1 0 := funext fun x ↦ by cases x <;> rfl
    rw [map_charPoly_baseChange (R := K) (A := E) B₁, heq]
    exact eval_charPoly_optionElim_one (V := W_E) (B₁.baseChange E)
  have hsplit_q : MvPolynomial.SplitsLinear (charPoly E q W_E (B₁.baseChange E)) := by
    rw [← map_charPoly_baseChange (R := K) (A := E) B₁]
    exact splitsLinear_of_rename_sum_inr hp_hom hp_eval hsplit'
  have hnot_q : ¬ LieAlgebra.IsSolvable q := by rwa [LieAlgebra.isSolvable_tensorProduct_iff]
  have _ : FiniteDimensional E q := Module.Finite.of_basis (B₁.baseChange E)
  obtain ⟨s, hs⟩ := TauCeti.exists_leviComplement E q
  have hs_ne : s ≠ ⊥ := fun hs0 ↦ by
    have hrad_top : LieAlgebra.radical E q = ⊤ := by
      rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.top_toSubmodule]
      simpa [hs0] using hs.sup_eq_top
    have _ : LieAlgebra.IsSolvable (LieAlgebra.radical E q) := inferInstance
    exact hnot_q ((LieAlgebra.solvable_iff_equiv_solvable LieIdeal.topEquiv (R := E)).mp
      (hrad_top ▸ inferInstance))
  have _ : Nontrivial ↥s := (Submodule.nontrivial_iff_ne_bot (p := s.toSubmodule)).mpr
    (fun h ↦ hs_ne (LieSubalgebra.toSubmodule_injective h))
  have _ : LieAlgebra.IsKilling E s :=
    LieAlgebra.isKilling_of_equiv ((LieAlgebra.radical E q).quotientEquivOfIsCompl s hs)
  have _ : FiniteDimensional E s := inferInstance
  obtain ⟨x₀, hx₀⟩ := LieAlgebra.exists_isCartanSubalgebra_engel E s
  let H : LieSubalgebra E s := LieSubalgebra.engel E x₀
  have _ : H.IsCartanSubalgebra := hx₀; have _ : LieModule.IsTriangularizable E H s := inferInstance
  have hH_ne : H ≠ ⊥ := fun hH0 ↦ by
    have hnorm : H.normalizer = H := LieSubalgebra.IsCartanSubalgebra.self_normalizing
    rw [hH0] at hnorm
    have htop_le : (⊤ : LieSubalgebra E s) ≤ (⊥ : LieSubalgebra E s).normalizer := fun y _ ↦ by
      rw [LieSubalgebra.mem_normalizer_iff]
      intro z hz; rw [LieSubalgebra.mem_bot] at hz ⊢; rw [hz, lie_zero]
    obtain ⟨y, hy⟩ := exists_ne (0 : ↥s)
    exact hy ((LieSubalgebra.mem_bot _).mp (by
      rw [← le_antisymm (htop_le.trans hnorm.le) bot_le]; trivial))
  have _ : Nontrivial ↥H := (Submodule.nontrivial_iff_ne_bot (p := H.toSubmodule)).mpr
    (fun h ↦ hH_ne (LieSubalgebra.toSubmodule_injective h))
  have hspan_top := LieAlgebra.IsKilling.span_weight_isNonZero_eq_top E s H
  have hnonempty : ({α : LieModule.Weight E H s | α.IsNonZero}).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Set.image_empty, Submodule.span_empty] at hspan_top
    obtain ⟨φ, hφ⟩ := exists_ne (0 : Module.Dual E ↥H)
    have hmem : φ ∈ (⊤ : Submodule E (Module.Dual E ↥H)) := trivial
    rw [← hspan_top, Submodule.mem_bot] at hmem; exact hφ hmem
  obtain ⟨α, hα⟩ := hnonempty
  obtain ⟨h, e, f, ts, _, _⟩ := LieAlgebra.IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  let tq : IsSl2Triple (h : q) (e : q) (f : q) :=
    ts.map s.incl (fun hh0 ↦ ts.h_ne_zero (Subtype.ext hh0))
  have hinj_toEnd : Function.Injective (toEnd E q W_E) := by
    let c := Module.Free.chooseBasis K V; let cE := Algebra.TensorProduct.basis E c
    let v : Fin (Module.finrank K W) →
        (Module.Free.ChooseBasisIndex K V × Module.Free.ChooseBasisIndex K V) → K :=
      fun i p ↦ LinearMap.toMatrix c c (B₁ i).val p.1 p.2
    have hv_li : LinearIndependent K v := by
      let ψ : L₁ →ₗ[K] (Module.Free.ChooseBasisIndex K V × Module.Free.ChooseBasisIndex K V → K) :=
        { toFun := fun T p ↦ LinearMap.toMatrix c c T.val p.1 p.2
          map_add' := fun _ _ ↦ by ext p; simp, map_smul' := fun _ _ ↦ by ext p; simp }
      have hψ_ker : LinearMap.ker ψ = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro T hT; apply Subtype.ext
        apply (LinearMap.toMatrix c c).injective; ext a b; simpa [ψ] using congrFun hT (a, b)
      exact B₁.linearIndependent.map' ψ hψ_ker
    have hvE_li : LinearIndependent E (fun i ↦ algebraMap K E ∘ v i) :=
      linearIndependent_algebraMap_comp_iff.mpr hv_li
    let ψE : Module.End E W_E →ₗ[E]
        (Module.Free.ChooseBasisIndex K V × Module.Free.ChooseBasisIndex K V → E) :=
      { toFun := fun T p ↦ LinearMap.toMatrix cE cE T p.1 p.2
        map_add' := fun _ _ ↦ by ext p; simp, map_smul' := fun _ _ ↦ by ext p; simp }
    have himg : ψE ∘ (fun i ↦ toEnd E q W_E (B₁.baseChange E i)) =
        fun i ↦ algebraMap K E ∘ v i := by
      ext i p; simp only [Function.comp_apply, ψE, LinearMap.coe_mk, AddHom.coe_mk,
        Module.Basis.baseChange_apply, v, cE]
      dsimp only [q, W_E]
      rw [LieModule.toEnd_baseChange, LinearMap.toMatrix_baseChange, Matrix.map_apply]; rfl
    have hB₁E_li : LinearIndependent E (fun i ↦ toEnd E q W_E (B₁.baseChange E i)) :=
      LinearIndependent.of_comp ψE (by rwa [himg])
    rw [injective_iff_map_eq_zero]; intro x hx
    have hcoeff : ∀ i, (B₁.baseChange E).repr x i = 0 := fun i ↦ by
      have h0 : ∑ j, (B₁.baseChange E).repr x j • toEnd E q W_E (B₁.baseChange E j) = 0 := by
        calc
          ∑ j, (B₁.baseChange E).repr x j • toEnd E q W_E (B₁.baseChange E j) =
              toEnd E q W_E (∑ j, (B₁.baseChange E).repr x j • B₁.baseChange E j) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun j _ ↦ (map_smul _ _ _).symm
          _ = toEnd E q W_E x := by rw [(B₁.baseChange E).sum_repr x]
          _ = 0 := hx
      exact (linearIndependent_iff'.mp hB₁E_li Finset.univ _ h0) i (Finset.mem_univ i)
    rw [← (B₁.baseChange E).sum_repr x]; simp [hcoeff]
  have hact : ∃ x ∈ tq.toLieSubalgebra E, toEnd E q W_E x ≠ 0 :=
    ⟨(h : q), tq.h_mem_toLieSubalgebra, fun hh0 ↦ tq.h_ne_zero (hinj_toEnd (by simpa using hh0))⟩
  exact not_splitsLinear_map_charPoly_of_isSl2Triple (E := E) (B₁.baseChange E) tq hact
    (by simpa only [Algebra.algebraMap_self, MvPolynomial.map_id] using hsplit_q)

section HuZhangCorollaries

variable {K L V ι : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V]
  [Fintype ι] (B : Module.Basis ι K L)

/-- **Hu--Zhang solvability criterion over `AlgebraicClosure K` (image form)**. -/
theorem isSolvable_range_toEnd_iff_splitsLinear_algClosure :
    LieAlgebra.IsSolvable (LieHom.range (toEnd K L V)) ↔
      MvPolynomial.SplitsLinear
        (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (charPoly K L V B)) :=
  isSolvable_range_toEnd_iff_splitsLinear_map_charPoly (E := AlgebraicClosure K) B

/-- **Hu--Zhang solvability criterion (general representation with solvable kernel)**. -/
theorem isSolvable_iff_splitsLinear_map_charPoly {E : Type*} [Field E] [IsAlgClosed E] [Algebra K E]
    (hker : LieAlgebra.IsSolvable (LieModule.ker K L V)) :
    LieAlgebra.IsSolvable L ↔
      MvPolynomial.SplitsLinear (MvPolynomial.map (algebraMap K E) (charPoly K L V B)) := by
  rw [← isSolvable_range_toEnd_iff_splitsLinear_map_charPoly (E := E) B]
  refine ⟨fun _ ↦ LieHom.isSolvable_range (toEnd K L V), fun hrange ↦ ?_⟩
  have hker' : LieAlgebra.IsSolvable ↥(toEnd K L V).rangeRestrict.ker := by
    have heq : (toEnd K L V).rangeRestrict.ker = (toEnd K L V).ker := by
      ext x; simp [LieHom.mem_ker, Subtype.ext_iff]
    rw [heq]; exact hker
  exact LieAlgebra.isSolvable_of_isSolvable_ker (f := (toEnd K L V).rangeRestrict) hker' hrange

/-- **Hu--Zhang solvability criterion for faithful representations**. -/
theorem isSolvable_iff_splitsLinear_map_charPoly_of_isFaithful {E : Type*} [Field E] [IsAlgClosed E]
    [Algebra K E] [LieModule.IsFaithful K L V] :
    LieAlgebra.IsSolvable L ↔
      MvPolynomial.SplitsLinear (MvPolynomial.map (algebraMap K E) (charPoly K L V B)) := by
  refine isSolvable_iff_splitsLinear_map_charPoly (E := E) B ?_
  have hbot : LieModule.ker K L V = ⊥ :=
    (LieModule.isFaithful_iff_ker_eq_bot K L V).mp inferInstance
  rw [hbot]; infer_instance

/-- **Hu--Zhang solvability criterion for the adjoint representation** (`V = L`). -/
theorem isSolvable_iff_splitsLinear_map_charPoly_adjoint {E : Type*} [Field E] [IsAlgClosed E]
    [Algebra K E] [FiniteDimensional K L] :
    LieAlgebra.IsSolvable L ↔
      MvPolynomial.SplitsLinear (MvPolynomial.map (algebraMap K E) (charPoly K L L B)) := by
  refine isSolvable_iff_splitsLinear_map_charPoly (E := E) B ?_
  have hker : LieModule.ker K L L = LieAlgebra.center K L := by
    ext x; rw [LieModule.mem_ker, LieModule.mem_maxTrivSubmodule]
    exact ⟨fun hx y ↦ by rw [← lie_skew, hx y, neg_zero],
      fun hx y ↦ by rw [← lie_skew, hx y, neg_zero]⟩
  rw [hker]; infer_instance

/-- **Hu--Zhang solvability criterion over an algebraically closed field (image form)**. -/
theorem isSolvable_range_toEnd_iff_splitsLinear_charPoly [IsAlgClosed K] :
    LieAlgebra.IsSolvable (LieHom.range (toEnd K L V)) ↔
      MvPolynomial.SplitsLinear (charPoly K L V B) := by
  simpa only [Algebra.algebraMap_self, MvPolynomial.map_id] using
    isSolvable_range_toEnd_iff_splitsLinear_map_charPoly (E := K) (V := V) B

/-- **Hu--Zhang solvability criterion over an algebraically closed field (solvable kernel)**. -/
theorem isSolvable_iff_splitsLinear_charPoly [IsAlgClosed K]
    (hker : LieAlgebra.IsSolvable (LieModule.ker K L V)) :
    LieAlgebra.IsSolvable L ↔ MvPolynomial.SplitsLinear (charPoly K L V B) := by
  simpa only [Algebra.algebraMap_self, MvPolynomial.map_id] using
    isSolvable_iff_splitsLinear_map_charPoly (E := K) (V := V) B hker

/-- **Hu--Zhang solvability criterion over an algebraically closed field (faithful form)**. -/
theorem isSolvable_iff_splitsLinear_charPoly_of_isFaithful [IsAlgClosed K]
    [LieModule.IsFaithful K L V] :
    LieAlgebra.IsSolvable L ↔ MvPolynomial.SplitsLinear (charPoly K L V B) := by
  simpa only [Algebra.algebraMap_self, MvPolynomial.map_id] using
    isSolvable_iff_splitsLinear_map_charPoly_of_isFaithful (E := K) (V := V) B

/-- **Hu--Zhang solvability criterion over an algebraically closed field (adjoint form)**. -/
theorem isSolvable_iff_splitsLinear_charPoly_adjoint [IsAlgClosed K] [FiniteDimensional K L] :
    LieAlgebra.IsSolvable L ↔ MvPolynomial.SplitsLinear (charPoly K L L B) := by
  simpa only [Algebra.algebraMap_self, MvPolynomial.map_id] using
    isSolvable_iff_splitsLinear_map_charPoly_adjoint (E := K) B

end HuZhangCorollaries

end HuZhang

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

open LieAlgebra LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem map_sl2QuadPoly' {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R) :
    MvPolynomial.map φ (MvPolynomial.sl2QuadPoly a) = MvPolynomial.sl2QuadPoly (φ a) := by
  simp [MvPolynomial.sl2QuadPoly_def]

/-- On `TauCeti.Sl2Std ℚ 1`, `charPoly` equals `MvPolynomial.sl2QuadPoly 1`. -/
theorem charPoly_sl2_sl2Std_one_witness :
    charPoly ℚ (SpecialLinear.sl (Fin 2) ℚ) (TauCeti.Sl2Std ℚ 1) (sl2StandardBasis ℚ) =
      MvPolynomial.sl2QuadPoly (1 : ℚ) := by
  have hdiag : toEnd ℚ (SpecialLinear.sl (Fin 2) ℚ) (TauCeti.Sl2Std ℚ 1)
      (sl2StandardBasis ℚ 0) = TauCeti.Sl2Std.diag ℚ 1 := by
    ext v; rw [toEnd_apply_apply, sl2StandardBasis_zero, ← TauCeti.slFinTwoBasis_two,
      TauCeti.Sl2Std.lie_slFinTwoBasis_two]
  have hbound : ∀ m : ℕ, 1 < m →
      (toEnd ℚ (SpecialLinear.sl (Fin 2) ℚ) (TauCeti.Sl2Std ℚ 1)
        (sl2StandardBasis ℚ 0)).eigenspace (m : ℚ) = ⊥ := fun m hm ↦ by
    rw [hdiag]; refine TauCeti.Sl2Std.eigenspace_diag_eq_bot fun i ↦ ?_
    fin_cases i
    · intro h; have hm1 : (m : ℚ) = 1 := by norm_num at h; linarith
      have : m = 1 := by exact_mod_cast hm1
      omega
    · intro h; have h0 : (m : ℚ) = -1 := by norm_num at h; linarith
      have hm0 : (0 : ℚ) ≤ m := Nat.cast_nonneg m; linarith
  have h0 : Module.finrank ℚ ((toEnd ℚ (SpecialLinear.sl (Fin 2) ℚ) (TauCeti.Sl2Std ℚ 1)
      (sl2StandardBasis ℚ 0)).eigenspace 0) = 0 := by
    rw [hdiag, TauCeti.Sl2Std.eigenspace_diag_eq_bot (fun i ↦ by fin_cases i <;> norm_num),
      finrank_bot]
  have h1 : Module.finrank ℚ ((toEnd ℚ (SpecialLinear.sl (Fin 2) ℚ) (TauCeti.Sl2Std ℚ 1)
      (sl2StandardBasis ℚ 0)).eigenspace (1 : ℚ)) = 1 := by
    rw [hdiag]
    have h1' := TauCeti.Sl2Std.finrank_eigenspace_diag (K := ℚ) (n := 1) 0
    rw [show ((1 : ℕ) : ℚ) - 2 * ((0 : Fin 2) : ℕ) = 1 from by norm_num] at h1'
    exact h1'
  rw [charPoly_sl2StandardBasis_eq_of_bound 1 hbound, h0, pow_zero, one_mul]; simp [h1]

/-- Hu--Zhang non-solvability witness: `sl (Fin 2) ℚ` is not solvable, witnessed directly by
non-splitting of `charPoly` on `TauCeti.Sl2Std ℚ 1` over `AlgebraicClosure ℚ`. -/
theorem not_isSolvable_sl2_via_huZhang_witness :
    ¬ LieAlgebra.IsSolvable (SpecialLinear.sl (Fin 2) ℚ) := by
  have hker_bot : LieModule.ker ℚ (SpecialLinear.sl (Fin 2) ℚ) (TauCeti.Sl2Std ℚ 1) = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [LieModule.mem_ker] at hx
    let c := (sl2StandardBasis ℚ).repr x
    have hx_sum : x = c 0 • sl2StandardBasis ℚ 0 + c 1 • sl2StandardBasis ℚ 1 +
        c 2 • sl2StandardBasis ℚ 2 := by
      have hs := (sl2StandardBasis ℚ).sum_repr x; rw [Fin.sum_univ_three] at hs; exact hs.symm
    have hrep : TauCeti.Sl2Std.rep ℚ 1 x = c 0 • TauCeti.Sl2Std.diag ℚ 1 +
        c 1 • TauCeti.Sl2Std.raise ℚ 1 + c 2 • TauCeti.Sl2Std.lower ℚ 1 := by
      conv_lhs => rw [hx_sum]
      simp [map_add, map_smul, sl2StandardBasis_zero, sl2StandardBasis_one, sl2StandardBasis_two,
        ← TauCeti.slFinTwoBasis_zero, ← TauCeti.slFinTwoBasis_one, ← TauCeti.slFinTwoBasis_two,
        TauCeti.Sl2Std.rep_apply_basis]
    have hact0 : TauCeti.Sl2Std.rep ℚ 1 x (TauCeti.Sl2Std.basis ℚ 1 0) = 0 := by
      rw [← TauCeti.Sl2Std.lie_eq_rep_apply, hx]
    have hact1 : TauCeti.Sl2Std.rep ℚ 1 x (TauCeti.Sl2Std.basis ℚ 1 1) = 0 := by
      rw [← TauCeti.Sl2Std.lie_eq_rep_apply, hx]
    have h0 : TauCeti.Sl2Std.rep ℚ 1 x (TauCeti.Sl2Std.basis ℚ 1 0) 0 = 0 := congrFun hact0 0
    have h1 : TauCeti.Sl2Std.rep ℚ 1 x (TauCeti.Sl2Std.basis ℚ 1 0) 1 = 0 := congrFun hact0 1
    have h2 : TauCeti.Sl2Std.rep ℚ 1 x (TauCeti.Sl2Std.basis ℚ 1 1) 0 = 0 := congrFun hact1 0
    rw [hrep] at h0 h1 h2
    simp only [LinearMap.add_apply, LinearMap.smul_apply, TauCeti.Sl2Std.add_apply,
      TauCeti.Sl2Std.smul_apply, TauCeti.Sl2Std.diag_apply, TauCeti.Sl2Std.raise_apply,
      TauCeti.Sl2Std.lower_apply, TauCeti.Sl2Std.basis_apply] at h0 h1 h2
    have hc0 : c 0 = 0 := by simpa using h0
    have hc2 : c 2 = 0 := by simpa using h1
    have hc1 : c 1 = 0 := by simpa using h2
    rw [hx_sum, hc0, hc1, hc2, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
    exact zero_mem _
  have _ : LieModule.IsFaithful ℚ (SpecialLinear.sl (Fin 2) ℚ) (TauCeti.Sl2Std ℚ 1) :=
    (LieModule.isFaithful_iff_ker_eq_bot ℚ (SpecialLinear.sl (Fin 2) ℚ) (TauCeti.Sl2Std ℚ 1)).mpr
      hker_bot
  rw [isSolvable_iff_splitsLinear_map_charPoly_of_isFaithful (V := TauCeti.Sl2Std ℚ 1)
    (E := AlgebraicClosure ℚ) (sl2StandardBasis ℚ), charPoly_sl2_sl2Std_one_witness,
    map_sl2QuadPoly', map_one]
  exact MvPolynomial.not_splitsLinear_sl2QuadPoly one_ne_zero

/-- Sharpness witness for the solvable-kernel hypothesis in Hu--Zhang: on `TauCeti.Sl2Std ℚ 0`,
`charPoly` splits linearly over `ℚ` even though `sl (Fin 2) ℚ` is not solvable. -/
theorem splitsLinear_sl2_trivial_sl2Std_zero_witness :
    MvPolynomial.SplitsLinear
      (charPoly ℚ (SpecialLinear.sl (Fin 2) ℚ) (TauCeti.Sl2Std ℚ 0) (sl2StandardBasis ℚ)) := by
  have htriv : LieModule.IsTrivial (SpecialLinear.sl (Fin 2) ℚ) (TauCeti.Sl2Std ℚ 0) := by
    refine ⟨fun x v ↦ ?_⟩; rw [TauCeti.Sl2Std.lie_eq_rep_apply]
    have hx : x = ∑ i : Fin 3, (TauCeti.slFinTwoBasis ℚ).repr x i • TauCeti.slFinTwoBasis ℚ i :=
      ((TauCeti.slFinTwoBasis ℚ).sum_repr x).symm
    rw [hx, map_sum]; simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      TauCeti.Sl2Std.rep_apply_basis]
    funext i; have hi : i = 0 := Fin.ext (by omega); subst hi
    simp [Fin.sum_univ_three]
  rw [charPoly_of_isTrivial (sl2StandardBasis ℚ)]
  exact (MvPolynomial.splitsLinear_X none).pow _

end Witnesses

end LieModule
