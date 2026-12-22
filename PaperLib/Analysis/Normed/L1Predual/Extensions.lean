module

public import PaperLib.Analysis.Normed.L1Predual.Basic
public import PaperLib.Analysis.Normed.L1Predual.FourBall
public import PaperLib.Analysis.Normed.L1Predual.Injective

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Operator Extension and Ball-Intersection Bridges for Real $L_1$-Preduals

This module proves the standard-Lean-axioms implications connecting operator extension into the
bidual `X**`, compact operator extension, finite-dimensional extension, and the 4-ball
intersection property:

1. `hasDoubleDualOperatorExtension_hasCompactOperatorExtension`: norm-preserving operator
   extension into `X**` implies `(1 + ε)`-extension of compact operators into `X` (via
   finite-dimensional `ℓ_∞^N` embeddings, the Principle of Local Reflexivity, finite-rank
   approximation of compact operators, and norm-convergent series extension).
2. `hasDoubleDualOperatorExtension_hasFourBallIntersectionProperty`: norm-preserving operator
   extension into `X**` implies the exact 4-ball intersection property on `X` (via finite
   universality, almost 5-ball intersection, and Cauchy-sequence iteration).
3. `hasFiniteDimExtensionProperty_hasAlmostFourBallIntersectionProperty`: Lindenstrauss's
   low-dimensional extension property implies the almost 4-ball intersection property on `X`.

## Source correspondence

* — `PaperLib.Analysis.Normed.L1Predual`.
* —
  `PaperLib.Analysis.Normed.L1Predual.hasDoubleDualOperatorExtension_hasCompactOperatorExtension`.
* —
  `hasDoubleDualOperatorExtension_hasFourBallIntersectionProperty`,
  `hasFiniteDimExtensionProperty_hasAlmostFourBallIntersectionProperty`.

## References

* J. Lindenstrauss, *Extension of compact operators*, Mem. Amer. Math. Soc. **48** (1964),
  Theorem 6.1, DOI: `10.1090/memo/0048`.
* H. E. Lacey, *The Isometric Theory of Classical Banach Spaces*, Grundlehren **208**,
  Springer (1974), Chapter 7, DOI: `10.1007/978-3-642-65762-7`.
* Abraham Rueda Zoca, *A characterisation of $L_1$-preduals in terms of extending Lipschitz
  maps*, arXiv:2104.06738 (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Metric Set Filter
open scoped BigOperators ENNReal Finset Topology

universe u v

namespace PaperLib.Analysis.Normed.L1Predual

section FiniteDimTransfer

private structure LiftedVec (n : ℕ) : Type v where
  val : ULift.{v} (Fin n → ℝ)

private instance (n : ℕ) : AddCommGroup (LiftedVec.{v} n) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  nsmul m x := ⟨m • x.val⟩
  zsmul m x := ⟨m • x.val⟩
  add_assoc _ _ _ := congrArg LiftedVec.mk (add_assoc _ _ _)
  zero_add _ := congrArg LiftedVec.mk (zero_add _)
  add_zero _ := congrArg LiftedVec.mk (add_zero _)
  neg_add_cancel _ := congrArg LiftedVec.mk (neg_add_cancel _)
  add_comm _ _ := congrArg LiftedVec.mk (add_comm _ _)
  nsmul_zero _ := congrArg LiftedVec.mk (zero_smul _ _)
  nsmul_succ _ _ := congrArg LiftedVec.mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg LiftedVec.mk (zero_smul _ _)
  zsmul_succ' _ _ := congrArg LiftedVec.mk
    (by rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_smul, one_smul]; rfl)
  zsmul_neg' n x := congrArg LiftedVec.mk (SubNegMonoid.zsmul_neg' n x.val)

private instance (n : ℕ) : Module ℝ (LiftedVec.{v} n) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := congrArg LiftedVec.mk (one_smul _ _)
  mul_smul _ _ _ := congrArg LiftedVec.mk (mul_smul _ _ _)
  smul_zero _ := congrArg LiftedVec.mk (smul_zero _)
  smul_add _ _ _ := congrArg LiftedVec.mk (smul_add _ _ _)
  add_smul _ _ _ := congrArg LiftedVec.mk (add_smul _ _ _)
  zero_smul _ := congrArg LiftedVec.mk (zero_smul _ _)

/-- Transfers a finite-dimensional real normed space `V : Type u` along a linear equivalence into
a copy in universe `v`, yielding a linearly isometric space in `Type v`. -/
private theorem exists_finiteDim_iso_in_universe
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ (V' : Type v) (h1 : NormedAddCommGroup V')
      (h2 : @NormedSpace ℝ V' _ h1.toSeminormedAddCommGroup)
      (_ : @FiniteDimensional ℝ V' _ h1.toAddCommGroup h2.toModule),
      Nonempty (V ≃ₗᵢ[ℝ] V') := by
  let n := Module.finrank ℝ V
  let b := Module.finBasis ℝ V
  let e : V ≃ₗ[ℝ] LiftedVec.{v} n :=
    { toFun := fun x ↦ ⟨ULift.up (b.equivFun x)⟩
      invFun := fun y ↦ b.equivFun.symm y.val.down
      left_inv := fun x ↦ b.equivFun.symm_apply_apply x
      right_inv := fun y ↦ by
        cases y with
        | mk u =>
          cases u with
          | up f =>
            exact congrArg (fun g ↦ LiftedVec.mk (ULift.up g)) (b.equivFun.apply_symm_apply f)
      map_add' := fun x y ↦ congrArg LiftedVec.mk (congrArg ULift.up (map_add b.equivFun x y))
      map_smul' := fun c x ↦ congrArg LiftedVec.mk (congrArg ULift.up (map_smul b.equivFun c x)) }
  let instNorm : NormedAddCommGroup (LiftedVec.{v} n) :=
    NormedAddCommGroup.induced (LiftedVec.{v} n) V e.symm.toAddMonoidHom e.symm.injective
  let instNS : @NormedSpace ℝ (LiftedVec.{v} n) _ instNorm.toSeminormedAddCommGroup :=
    { norm_smul_le := fun c y ↦ by
        change ‖e.symm (c • y)‖ ≤ ‖c‖ * ‖e.symm y‖
        rw [map_smul, norm_smul] }
  let instFD : @FiniteDimensional ℝ (LiftedVec.{v} n) _
      instNorm.toAddCommGroup instNS.toModule :=
    Module.Finite.equiv e
  let iso : @LinearIsometryEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _ V
      (LiftedVec.{v} n) _ instNorm.toSeminormedAddCommGroup _ instNS.toModule :=
    { toLinearEquiv := e
      norm_map' := fun x ↦ by
        change ‖e.symm (e x)‖ = ‖x‖
        rw [e.symm_apply_apply] }
  exact ⟨LiftedVec.{v} n, instNorm, instNS, instFD, ⟨iso⟩⟩

private theorem hasFiniteDimExtensionProperty_of_hasDoubleDualOperatorExtension
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h4 : HasDoubleDualOperatorExtension.{u, v} X)
    {Z V : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ι : Z →ₗᵢ[ℝ] V) (T : Z →L[ℝ] X) {ε : ℝ} (hε : 0 < ε) :
    ∃ T_hat : V →L[ℝ] X,
      T_hat.comp ι.toContinuousLinearMap = T ∧
      ‖T_hat‖ ≤ (1 + ε) * ‖T‖ := by
  obtain ⟨V', instN, instNS, instFD, ⟨eV⟩⟩ := exists_finiteDim_iso_in_universe.{u, v} V
  let _ : NormedAddCommGroup V' := instN
  let _ : NormedSpace ℝ V' := instNS
  let _ : FiniteDimensional ℝ V' := instFD
  let Z' : Submodule ℝ V' := LinearMap.range (eV.toLinearIsometry.comp ι).toLinearMap
  have _ : FiniteDimensional ℝ Z' := inferInstance
  have _ : CompleteSpace Z' := FiniteDimensional.completeSpace ℝ Z'
  have _ : CompleteSpace V' := FiniteDimensional.completeSpace ℝ V'
  let eZ : Z ≃ₗᵢ[ℝ] Z' := (eV.toLinearIsometry.comp ι).equivRange
  let jX : X →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) := NormedSpace.inclusionInDoubleDualLi ℝ
  let S : Z' →L[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
    (jX.toContinuousLinearMap.comp T).comp eZ.symm.toLinearIsometry.toContinuousLinearMap
  obtain ⟨R, hRext, hRnorm⟩ := h4 Z' V' Z'.subtypeₗᵢ S
  have hSnorm : ‖S‖ = ‖T‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun z' ↦ ?_
      change ‖jX (T (eZ.symm z'))‖ ≤ ‖T‖ * ‖z'‖
      rw [jX.norm_map]
      simpa only [eZ.symm.norm_map] using T.le_opNorm (eZ.symm z')
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun z ↦ ?_
      have heq : S (eZ z) = jX (T z) := by
        change jX (T (eZ.symm (eZ z))) = jX (T z)
        rw [eZ.symm_apply_apply]
      calc ‖T z‖
        _ = ‖jX (T z)‖ := (jX.norm_map _).symm
        _ = ‖S (eZ z)‖ := by rw [heq]
        _ ≤ ‖S‖ * ‖eZ z‖ := S.le_opNorm _
        _ = ‖S‖ * ‖z‖ := by rw [eZ.norm_map]
  let E : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X)) := LinearMap.range R.toLinearMap
  have hE : FiniteDimensional ℝ E := Module.Finite.range R.toLinearMap
  let YX : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X)) := LinearMap.range jX.toLinearMap
  have hloc : IsLocallyComplemented YX :=
    isLocallyComplemented_range_inclusionInDoubleDual X
  obtain ⟨P, hPfix, hPbound⟩ := hloc E hE ε hε
  let codR : V' →L[ℝ] E := R.codRestrict E (fun v ↦ LinearMap.mem_range_self R.toLinearMap v)
  let T_hat : V →L[ℝ] X :=
    (jX.equivRange.symm.toLinearIsometry.toContinuousLinearMap.comp (P.comp codR)).comp
      eV.toLinearIsometry.toContinuousLinearMap
  refine ⟨T_hat, ?_, ?_⟩
  · ext z
    have hRz : R (eV (ι z)) = jX (T z) := by
      have h1 := congrArg (fun L : Z' →L[ℝ] StrongDual ℝ (StrongDual ℝ X) ↦ L (eZ z)) hRext
      change R (eV (ι z)) = jX (T (eZ.symm (eZ z))) at h1
      rwa [eZ.symm_apply_apply] at h1
    have hmem : (codR (eV (ι z)) : StrongDual ℝ (StrongDual ℝ X)) ∈ YX := by
      change R (eV (ι z)) ∈ YX
      rw [hRz]
      exact ⟨T z, rfl⟩
    have hfix := hPfix (codR (eV (ι z))) hmem
    have hval : (P (codR (eV (ι z))) : StrongDual ℝ (StrongDual ℝ X)) = jX (T z) :=
      hfix.trans hRz
    change jX.equivRange.symm (P (codR (eV (ι z)))) = T z
    apply jX.injective
    have hj : jX (jX.equivRange.symm (P (codR (eV (ι z))))) =
        (P (codR (eV (ι z))) : StrongDual ℝ (StrongDual ℝ X)) := by
      have := jX.equivRange.apply_symm_apply (P (codR (eV (ι z))))
      exact congrArg Subtype.val this
    exact hj.trans hval
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by linarith) (norm_nonneg T))
      fun v ↦ ?_
    change ‖jX.equivRange.symm (P (codR (eV v)))‖ ≤ (1 + ε) * ‖T‖ * ‖v‖
    rw [jX.equivRange.symm.norm_map]
    calc ‖P (codR (eV v))‖
      _ ≤ (1 + ε) * ‖codR (eV v)‖ := hPbound (codR (eV v))
      _ = (1 + ε) * ‖R (eV v)‖ := rfl
      _ ≤ (1 + ε) * (‖R‖ * ‖eV v‖) := mul_le_mul_of_nonneg_left (R.le_opNorm _) (by linarith)
      _ = (1 + ε) * ‖T‖ * ‖v‖ := by rw [hRnorm, hSnorm, eV.norm_map]; ring

end FiniteDimTransfer

section CompactExtension

private lemma piLp_top_norm_le {N : ℕ} (v : PiLp ∞ (fun _ : Fin N ↦ ℝ)) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ k : Fin N, ‖v k‖ ≤ c) : ‖v‖ ≤ c := by
  rw [PiLp.norm_eq_ciSup]
  exact Real.iSup_le h hc

private lemma isCompactOperator_of_tendsto {Y : Type v} {X : Type u}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Tseq : ℕ → Y →L[ℝ] X} {T : Y →L[ℝ] X}
    (hc : ∀ n, IsCompactOperator (Tseq n))
    (hlim : Tendsto Tseq atTop (𝓝 T)) :
    IsCompactOperator T := by
  change IsCompactOperator T.toLinearMap
  rw [isCompactOperator_iff_totallyBounded_image_closedBall T.toLinearMap one_pos]
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 3) (by positivity)
  have hdist : ‖Tseq N - T‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hN N le_rfl
  have htb : TotallyBounded (Tseq N '' closedBall (0 : Y) 1) :=
    (hc N).totallyBounded_image_closedBall 1
  obtain ⟨t, htfin, htcov⟩ := Metric.totallyBounded_iff.mp htb (ε / 3) (by positivity)
  refine ⟨t, htfin, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
  have hmem := htcov ⟨y, hy, rfl⟩
  rw [mem_iUnion₂] at hmem ⊢
  obtain ⟨c, hct, hcball⟩ := hmem
  refine ⟨c, hct, ?_⟩
  rw [mem_ball] at hcball ⊢
  calc dist (T y) c
    _ ≤ dist (T y) (Tseq N y) + dist (Tseq N y) c := dist_triangle _ _ _
    _ = ‖(Tseq N - T) y‖ + dist (Tseq N y) c := by
      rw [dist_comm, dist_eq_norm, FunLike.coe_sub, Pi.sub_apply]
    _ ≤ ‖Tseq N - T‖ * ‖y‖ + dist (Tseq N y) c := by gcongr; exact (Tseq N - T).le_opNorm y
    _ ≤ ‖Tseq N - T‖ * 1 + dist (Tseq N y) c := by gcongr
    _ < ε / 3 + ε / 3 := add_lt_add (by linarith) hcball
    _ < ε := by linarith

private lemma exists_finiteRank_proj_of_hasDoubleDualOperatorExtension
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h4 : HasDoubleDualOperatorExtension.{u, v} X)
    (F : Submodule ℝ X) [FiniteDimensional ℝ F] {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : X →L[ℝ] X,
      FiniteDimensional ℝ (LinearMap.range Q.toLinearMap) ∧
      (∀ x : F, Q x = x) ∧
      ‖Q‖ ≤ 1 + ε := by
  let δ : ℝ := min (1 / 4) (ε / (3 + ε))
  have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδ14 : δ ≤ 1 / 4 := min_le_left _ _
  have hδfrac : δ ≤ ε / (3 + ε) := min_le_right _ _
  have h1mδ : 0 < 1 - δ := by linarith
  have hratio : (1 + δ) / (1 - δ) ≤ 1 + ε := by
    rw [div_le_iff₀ h1mδ]
    have hmul : δ * (3 + ε) ≤ ε :=
      (mul_le_mul_of_nonneg_right hδfrac (by linarith)).trans_eq (div_mul_cancel₀ ε (by linarith))
    nlinarith
  have _ : ProperSpace (StrongDual ℝ F) := FiniteDimensional.proper ℝ (StrongDual ℝ F)
  have hcomp : IsCompact (closedBall (0 : StrongDual ℝ F) 1) := isCompact_closedBall 0 1
  obtain ⟨s, hs_sub, hs_cov⟩ := hcomp.elim_nhds_subcover (fun f ↦ ball f δ)
    (fun f _ ↦ ball_mem_nhds f hδpos)
  let N := s.card
  let eFin : Fin N ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let fcoord (k : Fin N) : StrongDual ℝ F := (eFin k).val
  have hf_norm : ∀ k : Fin N, ‖fcoord k‖ ≤ 1 := fun k ↦
    mem_closedBall_zero_iff.mp (hs_sub (eFin k).val (eFin k).property)
  have hΦ_lower : ∀ x : F, (1 - δ) * ‖x‖ ≤
      ‖WithLp.toLp ∞ (fun k : Fin N ↦ fcoord k x)‖ := by
    intro x
    obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector'' ℝ x
    have hg_mem : g ∈ closedBall (0 : StrongDual ℝ F) 1 := mem_closedBall_zero_iff.mpr hg_norm
    have hcov := hs_cov hg_mem
    rw [mem_iUnion₂] at hcov
    obtain ⟨f, hfs, hfg⟩ := hcov
    let k : Fin N := eFin.symm ⟨f, hfs⟩
    have hfk : fcoord k = f := by simp [fcoord, k]
    have hdist : ‖g - fcoord k‖ < δ := by
      rw [hfk]
      simpa only [mem_ball, dist_eq_norm] using hfg
    have hdiff : |g x - fcoord k x| ≤ δ * ‖x‖ := by
      calc |g x - fcoord k x|
        _ = ‖(g - fcoord k) x‖ := by
          rw [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply]
        _ ≤ ‖g - fcoord k‖ * ‖x‖ := (g - fcoord k).le_opNorm x
        _ ≤ δ * ‖x‖ := mul_le_mul_of_nonneg_right hdist.le (norm_nonneg x)
    have hfk_le : |fcoord k x| ≤ ‖WithLp.toLp ∞ (fun j : Fin N ↦ fcoord j x)‖ := by
      simpa only [Real.norm_eq_abs] using
        PiLp.norm_apply_le (WithLp.toLp ∞ (fun j : Fin N ↦ fcoord j x)) k
    have hgx : g x = ‖x‖ := hg_val
    rw [abs_sub_le_iff] at hdiff
    have hle : (1 - δ) * ‖x‖ ≤ fcoord k x := by nlinarith
    exact hle.trans ((le_abs_self _).trans hfk_le)
  have hext_each : ∀ k : Fin N, ∃ g : StrongDual ℝ X,
      (∀ x : F, g x = fcoord k x) ∧ ‖g‖ = ‖fcoord k‖ := fun k ↦
    exists_extension_norm_eq F (fcoord k)
  choose gcoord hg_ext hg_norm using hext_each
  let target := ULift.{v} (PiLp ∞ (fun _ : Fin N ↦ ℝ))
  have _ : FiniteDimensional ℝ target :=
    Module.Finite.equiv (ULift.moduleEquiv (R := ℝ)).symm
  have _ : CompleteSpace target := FiniteDimensional.completeSpace ℝ target
  let G : X →L[ℝ] target :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ULift.up (WithLp.toLp ∞ (fun k : Fin N ↦ gcoord k x))
        map_add' := fun x y ↦ by
          apply ULift.ext; apply PiLp.ext; intro k; exact map_add (gcoord k) x y
        map_smul' := fun c x ↦ by
          apply ULift.ext; apply PiLp.ext; intro k; exact map_smul (gcoord k) c x }
      1 fun x ↦ by
        rw [one_mul]
        change ‖WithLp.toLp ∞ (fun k : Fin N ↦ gcoord k x)‖ ≤ ‖x‖
        refine piLp_top_norm_le _ (norm_nonneg x) fun k ↦ ?_
        calc ‖gcoord k x‖
          _ ≤ ‖gcoord k‖ * ‖x‖ := (gcoord k).le_opNorm x
          _ = ‖fcoord k‖ * ‖x‖ := by rw [hg_norm k]
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hf_norm k) (norm_nonneg x)
          _ = ‖x‖ := one_mul _
  have hG_norm : ‖G‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    change ‖WithLp.toLp ∞ (fun k : Fin N ↦ gcoord k x)‖ ≤ ‖x‖
    refine piLp_top_norm_le _ (norm_nonneg x) fun k ↦ ?_
    exact ((gcoord k).le_opNorm x).trans
      ((mul_le_mul_of_nonneg_right (hg_norm k ▸ hf_norm k) (norm_nonneg x)).trans_eq (one_mul _))
  let Φ : F →L[ℝ] target := G.comp F.subtypeL
  have hΦ_eq : ∀ x : F, (Φ x).down = WithLp.toLp ∞ (fun k : Fin N ↦ fcoord k x) := by
    intro x
    apply PiLp.ext
    intro k
    exact hg_ext k x
  have hΦ_inj : Function.Injective Φ := by
    intro x₁ x₂ h
    have h0 : Φ (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
    have hlow : (1 - δ) * ‖x₁ - x₂‖ ≤ 0 := by
      have := hΦ_lower (x₁ - x₂)
      rw [← hΦ_eq (x₁ - x₂)] at this
      have hn : ‖(Φ (x₁ - x₂)).down‖ = 0 := by rw [h0]; simp
      linarith
    have hnorm0 : ‖x₁ - x₂‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hlow h1mδ) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  let W₀ : Submodule ℝ target := LinearMap.range Φ.toLinearMap
  have _ : FiniteDimensional ℝ W₀ := inferInstance
  have _ : CompleteSpace W₀ := FiniteDimensional.completeSpace ℝ W₀
  let eΦ : F ≃ₗ[ℝ] W₀ := LinearEquiv.ofInjective Φ.toLinearMap hΦ_inj
  let jX : X →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) := NormedSpace.inclusionInDoubleDualLi ℝ
  let Slin : W₀ →ₗ[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
    (jX.toLinearMap.comp F.subtype).comp eΦ.symm.toLinearMap
  have hSbound : ∀ w : W₀, ‖Slin w‖ ≤ (1 - δ)⁻¹ * ‖w‖ := by
    intro w
    set x : F := eΦ.symm w
    have hΦx : Φ x = w.val := congrArg Subtype.val (eΦ.apply_symm_apply w)
    have hlow : (1 - δ) * ‖x‖ ≤ ‖w‖ := by
      have := hΦ_lower x
      rw [← hΦ_eq x] at this
      change (1 - δ) * ‖x‖ ≤ ‖(Φ x).down‖ at this
      rwa [hΦx] at this
    change ‖jX (x : X)‖ ≤ (1 - δ)⁻¹ * ‖w‖
    rw [jX.norm_map]
    exact (le_inv_mul_iff₀ h1mδ).mpr hlow
  let S : W₀ →L[ℝ] StrongDual ℝ (StrongDual ℝ X) := Slin.mkContinuous (1 - δ)⁻¹ hSbound
  have hSnorm : ‖S‖ ≤ (1 - δ)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) hSbound
  obtain ⟨R, hRext, hRnorm⟩ := h4 W₀ target W₀.subtypeₗᵢ S
  let E : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X)) := LinearMap.range R.toLinearMap
  have hE : FiniteDimensional ℝ E := Module.Finite.range R.toLinearMap
  let YX : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X)) := LinearMap.range jX.toLinearMap
  obtain ⟨P, hPfix, hPbound⟩ :=
    (isLocallyComplemented_range_inclusionInDoubleDual X) E hE δ hδpos
  let codR : target →L[ℝ] E := R.codRestrict E (fun v ↦ LinearMap.mem_range_self R.toLinearMap v)
  let Q : X →L[ℝ] X :=
    (jX.equivRange.symm.toLinearIsometry.toContinuousLinearMap.comp (P.comp codR)).comp G
  refine ⟨Q, ?_, ?_, ?_⟩
  · have hsub : LinearMap.range Q.toLinearMap ≤
        LinearMap.range
          (jX.equivRange.symm.toLinearIsometry.toContinuousLinearMap.comp
            (P.comp codR)).toLinearMap :=
      LinearMap.range_comp_le_range _ _
    have _ : FiniteDimensional ℝ
        (LinearMap.range
          (jX.equivRange.symm.toLinearIsometry.toContinuousLinearMap.comp
            (P.comp codR)).toLinearMap) :=
      Module.Finite.range _
    exact Submodule.finiteDimensional_of_le hsub
  · intro x
    have hRx : R (G x) = jX x := by
      have h1 := congrArg (fun L : W₀ →L[ℝ] StrongDual ℝ (StrongDual ℝ X) ↦ L (eΦ x)) hRext
      change R (Φ x) = jX ((eΦ.symm (eΦ x) : F) : X) at h1
      rw [eΦ.symm_apply_apply] at h1
      exact h1
    have hmem : (codR (G x) : StrongDual ℝ (StrongDual ℝ X)) ∈ YX := by
      change R (G x) ∈ YX
      rw [hRx]
      exact ⟨x, rfl⟩
    have hval : (P (codR (G x)) : StrongDual ℝ (StrongDual ℝ X)) = jX x :=
      (hPfix (codR (G x)) hmem).trans hRx
    change jX.equivRange.symm (P (codR (G x))) = x
    apply jX.injective
    have hj := congrArg Subtype.val (jX.equivRange.apply_symm_apply (P (codR (G x))))
    exact hj.trans hval
  · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x ↦ ?_
    change ‖jX.equivRange.symm (P (codR (G x)))‖ ≤ (1 + ε) * ‖x‖
    have hnorm : ‖jX.equivRange.symm (P (codR (G x)))‖ = ‖P (codR (G x))‖ :=
      jX.equivRange.symm.norm_map (P (codR (G x)))
    rw [hnorm]
    calc ‖P (codR (G x))‖
      _ ≤ (1 + δ) * ‖R (G x)‖ := hPbound (codR (G x))
      _ ≤ (1 + δ) * (‖R‖ * ‖G x‖) := mul_le_mul_of_nonneg_left (R.le_opNorm _) (by linarith)
      _ ≤ (1 + δ) * ((1 - δ)⁻¹ * (1 * ‖x‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        refine mul_le_mul (hRnorm.le.trans hSnorm) ?_ (norm_nonneg _) (by positivity)
        exact (G.le_opNorm x).trans (mul_le_mul_of_nonneg_right hG_norm (norm_nonneg x))
      _ = ((1 + δ) / (1 - δ)) * ‖x‖ := by ring
      _ ≤ (1 + ε) * ‖x‖ := mul_le_mul_of_nonneg_right hratio (norm_nonneg x)

private lemma exists_finiteRank_extension_of_hasDoubleDualOperatorExtension
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h4 : HasDoubleDualOperatorExtension.{u, v} X)
    {Y Z : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (ι : Y →ₗᵢ[ℝ] Z) (S : Y →L[ℝ] X)
    (hfin : FiniteDimensional ℝ (LinearMap.range S.toLinearMap)) {ε : ℝ} (hε : 0 < ε) :
    ∃ S_hat : Z →L[ℝ] X,
      FiniteDimensional ℝ (LinearMap.range S_hat.toLinearMap) ∧
      S_hat.comp ι.toContinuousLinearMap = S ∧
      ‖S_hat‖ ≤ (1 + ε) * ‖S‖ := by
  let F : Submodule ℝ X := LinearMap.range S.toLinearMap
  have _ : FiniteDimensional ℝ F := hfin
  let δ : ℝ := min (1 / 4) (ε / (3 + ε))
  have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδ14 : δ ≤ 1 / 4 := min_le_left _ _
  have hδfrac : δ ≤ ε / (3 + ε) := min_le_right _ _
  have h1mδ : 0 < 1 - δ := by linarith
  have hratio : (1 + δ) / (1 - δ) ≤ 1 + ε := by
    rw [div_le_iff₀ h1mδ]
    have hmul : δ * (3 + ε) ≤ ε :=
      (mul_le_mul_of_nonneg_right hδfrac (by linarith)).trans_eq (div_mul_cancel₀ ε (by linarith))
    nlinarith
  have _ : ProperSpace (StrongDual ℝ F) := FiniteDimensional.proper ℝ (StrongDual ℝ F)
  obtain ⟨s, hs_sub, hs_cov⟩ := (isCompact_closedBall (0 : StrongDual ℝ F) 1).elim_nhds_subcover
    (fun f ↦ ball f δ) (fun f _ ↦ ball_mem_nhds f hδpos)
  let N := s.card
  let eFin : Fin N ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let fcoord (k : Fin N) : StrongDual ℝ F := (eFin k).val
  have hf_norm : ∀ k : Fin N, ‖fcoord k‖ ≤ 1 := fun k ↦
    mem_closedBall_zero_iff.mp (hs_sub (eFin k).val (eFin k).property)
  have hΦ_lower : ∀ x : F, (1 - δ) * ‖x‖ ≤
      ‖WithLp.toLp ∞ (fun k : Fin N ↦ fcoord k x)‖ := by
    intro x
    obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector'' ℝ x
    have hcov := hs_cov (mem_closedBall_zero_iff.mpr hg_norm)
    rw [mem_iUnion₂] at hcov
    obtain ⟨f, hfs, hfg⟩ := hcov
    let k : Fin N := eFin.symm ⟨f, hfs⟩
    have hfk : fcoord k = f := by simp [fcoord, k]
    have hdist : ‖g - fcoord k‖ < δ := by
      rw [hfk]; simpa only [mem_ball, dist_eq_norm] using hfg
    have hdiff : |g x - fcoord k x| ≤ δ * ‖x‖ := by
      calc |g x - fcoord k x|
        _ = ‖(g - fcoord k) x‖ := by
          rw [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply]
        _ ≤ ‖g - fcoord k‖ * ‖x‖ := (g - fcoord k).le_opNorm x
        _ ≤ δ * ‖x‖ := mul_le_mul_of_nonneg_right hdist.le (norm_nonneg x)
    have hfk_le : |fcoord k x| ≤ ‖WithLp.toLp ∞ (fun j : Fin N ↦ fcoord j x)‖ := by
      simpa only [Real.norm_eq_abs] using
        PiLp.norm_apply_le (WithLp.toLp ∞ (fun j : Fin N ↦ fcoord j x)) k
    rw [abs_sub_le_iff] at hdiff
    have hgx : g x = ‖x‖ := hg_val
    exact (by nlinarith : (1 - δ) * ‖x‖ ≤ fcoord k x).trans ((le_abs_self _).trans hfk_le)
  let codS : Y →L[ℝ] F := S.codRestrict F (fun y ↦ LinearMap.mem_range_self S.toLinearMap y)
  let pY : Submodule ℝ Z := LinearMap.range ι.toLinearMap
  let eY : Y ≃ₗᵢ[ℝ] pY := ι.equivRange
  have hext_each : ∀ k : Fin N, ∃ g : StrongDual ℝ Z,
      (∀ y : Y, g (ι y) = fcoord k (codS y)) ∧ ‖g‖ ≤ ‖S‖ := by
    intro k
    let fkY : StrongDual ℝ pY :=
      ((fcoord k).comp codS).comp eY.symm.toLinearIsometry.toContinuousLinearMap
    obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq pY fkY
    refine ⟨g, fun y ↦ ?_, ?_⟩
    · have h1 := hg_ext (eY y)
      change g (ι y) = fcoord k (codS (eY.symm (eY y))) at h1
      rwa [eY.symm_apply_apply] at h1
    · rw [hg_norm]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun w ↦ ?_
      change ‖fcoord k (codS (eY.symm w))‖ ≤ ‖S‖ * ‖w‖
      calc ‖fcoord k (codS (eY.symm w))‖
        _ ≤ ‖fcoord k‖ * ‖S (eY.symm w)‖ := (fcoord k).le_opNorm _
        _ ≤ 1 * (‖S‖ * ‖eY.symm w‖) :=
          mul_le_mul (hf_norm k) (S.le_opNorm _) (norm_nonneg _) zero_le_one
        _ = ‖S‖ * ‖w‖ := by rw [one_mul, eY.symm.norm_map]
  choose gcoord hg_ext hg_norm using hext_each
  let target := ULift.{v} (PiLp ∞ (fun _ : Fin N ↦ ℝ))
  have _ : FiniteDimensional ℝ target :=
    Module.Finite.equiv (ULift.moduleEquiv (R := ℝ)).symm
  have _ : CompleteSpace target := FiniteDimensional.completeSpace ℝ target
  let G : Z →L[ℝ] target :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ ULift.up (WithLp.toLp ∞ (fun k : Fin N ↦ gcoord k z))
        map_add' := fun z₁ z₂ ↦ by
          apply ULift.ext; apply PiLp.ext; intro k; exact map_add (gcoord k) z₁ z₂
        map_smul' := fun c z ↦ by
          apply ULift.ext; apply PiLp.ext; intro k; exact map_smul (gcoord k) c z }
      ‖S‖ fun z ↦ by
        change ‖WithLp.toLp ∞ (fun k : Fin N ↦ gcoord k z)‖ ≤ ‖S‖ * ‖z‖
        refine piLp_top_norm_le _ (mul_nonneg (norm_nonneg S) (norm_nonneg z)) fun k ↦ ?_
        exact ((gcoord k).le_opNorm z).trans
          (mul_le_mul_of_nonneg_right (hg_norm k) (norm_nonneg z))
  have hG_norm : ‖G‖ ≤ ‖S‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun z ↦ by
    change ‖WithLp.toLp ∞ (fun k : Fin N ↦ gcoord k z)‖ ≤ ‖S‖ * ‖z‖
    refine piLp_top_norm_le _ (mul_nonneg (norm_nonneg S) (norm_nonneg z)) fun k ↦ ?_
    exact ((gcoord k).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hg_norm k) (norm_nonneg z))
  let Φ : F →L[ℝ] target :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ULift.up (WithLp.toLp ∞ (fun k : Fin N ↦ fcoord k x))
        map_add' := fun x₁ x₂ ↦ by
          apply ULift.ext; apply PiLp.ext; intro k; exact map_add (fcoord k) x₁ x₂
        map_smul' := fun c x ↦ by
          apply ULift.ext; apply PiLp.ext; intro k; exact map_smul (fcoord k) c x }
      1 fun x ↦ by
        rw [one_mul]
        change ‖WithLp.toLp ∞ (fun k : Fin N ↦ fcoord k x)‖ ≤ ‖x‖
        refine piLp_top_norm_le _ (norm_nonneg x) fun k ↦ ?_
        exact ((fcoord k).le_opNorm x).trans
          ((mul_le_mul_of_nonneg_right (hf_norm k) (norm_nonneg x)).trans_eq (one_mul _))
  have hΦ_inj : Function.Injective Φ := by
    intro x₁ x₂ h
    have h0 : Φ (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
    have hlow : (1 - δ) * ‖x₁ - x₂‖ ≤ 0 := by
      have h1 := hΦ_lower (x₁ - x₂)
      have hn : ‖WithLp.toLp ∞ (fun k : Fin N ↦ fcoord k (x₁ - x₂))‖ = 0 := by
        change ‖(Φ (x₁ - x₂)).down‖ = 0
        rw [h0]
        simp
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hlow h1mδ) (norm_nonneg _)))
  let W₀ : Submodule ℝ target := LinearMap.range Φ.toLinearMap
  have _ : FiniteDimensional ℝ W₀ := inferInstance
  have _ : CompleteSpace W₀ := FiniteDimensional.completeSpace ℝ W₀
  let eΦ : F ≃ₗ[ℝ] W₀ := LinearEquiv.ofInjective Φ.toLinearMap hΦ_inj
  let jX : X →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) := NormedSpace.inclusionInDoubleDualLi ℝ
  let S₀lin : W₀ →ₗ[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
    (jX.toLinearMap.comp F.subtype).comp eΦ.symm.toLinearMap
  have hS₀bound : ∀ w : W₀, ‖S₀lin w‖ ≤ (1 - δ)⁻¹ * ‖w‖ := by
    intro w
    set x : F := eΦ.symm w
    have hΦx : Φ x = w.val := congrArg Subtype.val (eΦ.apply_symm_apply w)
    have hlow : (1 - δ) * ‖x‖ ≤ ‖w‖ := by
      have := hΦ_lower x
      change (1 - δ) * ‖x‖ ≤ ‖(Φ x).down‖ at this
      rwa [hΦx] at this
    change ‖jX (x : X)‖ ≤ (1 - δ)⁻¹ * ‖w‖
    rw [jX.norm_map]
    exact (le_inv_mul_iff₀ h1mδ).mpr hlow
  let S₀ : W₀ →L[ℝ] StrongDual ℝ (StrongDual ℝ X) := S₀lin.mkContinuous (1 - δ)⁻¹ hS₀bound
  have hS₀norm : ‖S₀‖ ≤ (1 - δ)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) hS₀bound
  obtain ⟨R, hRext, hRnorm⟩ := h4 W₀ target W₀.subtypeₗᵢ S₀
  let E : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X)) := LinearMap.range R.toLinearMap
  have hE : FiniteDimensional ℝ E := Module.Finite.range R.toLinearMap
  let YX : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X)) := LinearMap.range jX.toLinearMap
  obtain ⟨P, hPfix, hPbound⟩ :=
    (isLocallyComplemented_range_inclusionInDoubleDual X) E hE δ hδpos
  let codR : target →L[ℝ] E := R.codRestrict E (fun v ↦ LinearMap.mem_range_self R.toLinearMap v)
  let S_hat : Z →L[ℝ] X :=
    (jX.equivRange.symm.toLinearIsometry.toContinuousLinearMap.comp (P.comp codR)).comp G
  refine ⟨S_hat, ?_, ?_, ?_⟩
  · have hsub : LinearMap.range S_hat.toLinearMap ≤
        LinearMap.range
          (jX.equivRange.symm.toLinearIsometry.toContinuousLinearMap.comp
            (P.comp codR)).toLinearMap :=
      LinearMap.range_comp_le_range _ _
    have _ : FiniteDimensional ℝ
        (LinearMap.range
          (jX.equivRange.symm.toLinearIsometry.toContinuousLinearMap.comp
            (P.comp codR)).toLinearMap) :=
      Module.Finite.range _
    exact Submodule.finiteDimensional_of_le hsub
  · ext y
    have hGy : G (ι y) = Φ (codS y) := by
      apply ULift.ext; apply PiLp.ext; intro k; exact hg_ext k y
    have hRy : R (G (ι y)) = jX (S y) := by
      rw [hGy]
      have h1 := congrArg
        (fun L : W₀ →L[ℝ] StrongDual ℝ (StrongDual ℝ X) ↦ L (eΦ (codS y))) hRext
      change R (Φ (codS y)) = jX ((eΦ.symm (eΦ (codS y)) : F) : X) at h1
      rw [eΦ.symm_apply_apply] at h1
      exact h1
    have hmem : (codR (G (ι y)) : StrongDual ℝ (StrongDual ℝ X)) ∈ YX := by
      change R (G (ι y)) ∈ YX; rw [hRy]; exact ⟨S y, rfl⟩
    have hval : (P (codR (G (ι y))) : StrongDual ℝ (StrongDual ℝ X)) = jX (S y) :=
      (hPfix (codR (G (ι y))) hmem).trans hRy
    change jX.equivRange.symm (P (codR (G (ι y)))) = S y
    apply jX.injective
    have hj := congrArg Subtype.val (jX.equivRange.apply_symm_apply (P (codR (G (ι y)))))
    exact hj.trans hval
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by linarith) (norm_nonneg S))
      fun z ↦ ?_
    change ‖jX.equivRange.symm (P (codR (G z)))‖ ≤ (1 + ε) * ‖S‖ * ‖z‖
    have hnorm : ‖jX.equivRange.symm (P (codR (G z)))‖ = ‖P (codR (G z))‖ :=
      jX.equivRange.symm.norm_map (P (codR (G z)))
    rw [hnorm]
    calc ‖P (codR (G z))‖
      _ ≤ (1 + δ) * ‖R (G z)‖ := hPbound (codR (G z))
      _ ≤ (1 + δ) * (‖R‖ * ‖G z‖) := mul_le_mul_of_nonneg_left (R.le_opNorm _) (by linarith)
      _ ≤ (1 + δ) * ((1 - δ)⁻¹ * (‖S‖ * ‖z‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        refine mul_le_mul (hRnorm.le.trans hS₀norm) ?_ (norm_nonneg _) (by positivity)
        exact (G.le_opNorm z).trans (mul_le_mul_of_nonneg_right hG_norm (norm_nonneg z))
      _ = ((1 + δ) / (1 - δ)) * ‖S‖ * ‖z‖ := by ring
      _ ≤ (1 + ε) * ‖S‖ * ‖z‖ := by gcongr

private lemma finiteDimensional_finset_biSup {X : Type u} [AddCommGroup X] [Module ℝ X]
    {ι : Type*} (s : Finset ι) (f : ι → Submodule ℝ X)
    (hf : ∀ i ∈ s, FiniteDimensional ℝ (f i)) :
    FiniteDimensional ℝ ↥(⨆ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : (⨆ i ∈ (∅ : Finset ι), f i) = ⊥ := by simp
    rw [heq]
    infer_instance
  | @insert a t hat ih =>
    have hta : ∀ i ∈ t, FiniteDimensional ℝ (f i) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have _ := hf a (Finset.mem_insert_self a t)
    have _ := ih hta
    have heq : (⨆ i ∈ insert a t, f i) = f a ⊔ (⨆ i ∈ t, f i) := by
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun i hi ↦ ?_
        rcases Finset.mem_insert.mp hi with rfl | h
        · exact le_sup_left
        · exact le_trans (le_biSup f h) le_sup_right
      · refine sup_le (le_biSup f (Finset.mem_insert_self a t)) ?_
        exact iSup₂_le fun i hi ↦ le_biSup f (Finset.mem_insert_of_mem hi)
    rw [heq]
    exact Submodule.finiteDimensional_sup (f a) (⨆ i ∈ t, f i)

/-- If every bounded linear operator into `X**` admits a norm-preserving extension, then every
compact operator into the real Banach space `X` admits a `(1 + ε)`-bounded compact extension. -/
theorem hasDoubleDualOperatorExtension_hasCompactOperatorExtension
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (h4 : HasDoubleDualOperatorExtension.{u, v} X) :
    HasCompactOperatorExtension.{u, v} X := by
  intro Y Z _ _ _ _ _ _ ι T hT ε hε
  by_cases hT0 : ‖T‖ = 0
  · have hTeq : T = 0 := norm_eq_zero.mp hT0
    refine ⟨0, ?_, ?_, ?_⟩
    · change IsCompactOperator (0 : Z →L[ℝ] X).toLinearMap
      rw [isCompactOperator_iff_totallyBounded_image_closedBall (0 : Z →L[ℝ] X).toLinearMap one_pos]
      refine (isCompact_singleton (x := (0 : X))).totallyBounded.subset ?_
      rintro _ ⟨z, -, rfl⟩
      simp
    · rw [hTeq]; ext y; simp
    · simp [hT0]
  have hTpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
  have happrox : ∀ η : ℝ, 0 < η → ∃ S : Y →L[ℝ] X,
      FiniteDimensional ℝ (LinearMap.range S.toLinearMap) ∧ ‖T - S‖ ≤ η := by
    intro η hη
    obtain ⟨W, hWfin, hWq⟩ :=
      T.exists_finiteDimensional_quotient_norm_le hT (by positivity : 0 < η / 3)
    obtain ⟨Q, hQfin, hQfix, hQnorm⟩ :=
      exists_finiteRank_proj_of_hasDoubleDualOperatorExtension h4 W (show (0 : ℝ) < 1 by norm_num)
    refine ⟨Q.comp T, ?_, ?_⟩
    · exact Submodule.finiteDimensional_of_le
        (LinearMap.range_comp_le_range T.toLinearMap Q.toLinearMap)
    · refine ContinuousLinearMap.opNorm_le_bound _ hη.le fun y ↦ ?_
      have hq : ‖W.mkQL (T y)‖ ≤ (η / 3) * ‖y‖ :=
        ((W.mkQL.comp T).le_opNorm y).trans (mul_le_mul_of_nonneg_right hWq (norm_nonneg y))
      by_cases hy : ‖y‖ = 0
      · have hy0 : y = 0 := norm_eq_zero.mp hy
        simp [hy0]
      refine le_of_forall_pos_le_add fun r hr ↦ ?_
      obtain ⟨a, ha_mk, ha_norm⟩ :=
        Submodule.Quotient.norm_mk_lt (W.mkQL (T y)) (show 0 < r / 3 by positivity)
      let w : X := T y - a
      have hwW : w ∈ W := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change Submodule.Quotient.mk (T y - a) = 0
        rw [Submodule.Quotient.mk_sub, sub_eq_zero]
        exact ha_mk.symm
      have hQw : Q w = w := hQfix ⟨w, hwW⟩
      have heq : (T - Q.comp T) y = a - Q a := by
        have hTy : T y = w + a := by dsimp only [w]; abel
        change T y - Q (T y) = a - Q a
        rw [hTy, map_add, hQw]
        abel
      calc ‖(T - Q.comp T) y‖
        _ = ‖a - Q a‖ := by rw [heq]
        _ ≤ ‖a‖ + ‖Q a‖ := norm_sub_le _ _
        _ ≤ ‖a‖ + ‖Q‖ * ‖a‖ := by gcongr; exact Q.le_opNorm a
        _ ≤ (1 + 2) * ‖a‖ := by
          have : ‖Q‖ ≤ 2 := by linarith
          nlinarith [norm_nonneg a]
        _ ≤ 3 * ((η / 3) * ‖y‖ + r / 3) := by linarith
        _ = η * ‖y‖ + r := by ring
  let δ : ℝ := min (1 / 4) (ε / 10)
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ14 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ10 : δ ≤ ε / 10 := min_le_right _ _
  have hTseq_ex : ∀ n : ℕ, ∃ A : Y →L[ℝ] X,
      FiniteDimensional ℝ (LinearMap.range A.toLinearMap) ∧
      ‖T - A‖ ≤ δ * (2 : ℝ)⁻¹ ^ (n + 1) * ‖T‖ := fun n ↦
    happrox (δ * (2 : ℝ)⁻¹ ^ (n + 1) * ‖T‖) (by positivity)
  choose A hAfin hAdiff using hTseq_ex
  let S : ℕ → Y →L[ℝ] X
    | 0 => A 0
    | n + 1 => A (n + 1) - A n
  have hSfin : ∀ n : ℕ, FiniteDimensional ℝ (LinearMap.range (S n).toLinearMap) := by
    intro n
    cases n with
    | zero => exact hAfin 0
    | succ n =>
      have hsub : LinearMap.range (A (n + 1) - A n).toLinearMap ≤
          LinearMap.range (A (n + 1)).toLinearMap ⊔ LinearMap.range (A n).toLinearMap := by
        rintro _ ⟨y, rfl⟩
        exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨y, rfl⟩)
          (Submodule.mem_sup_right ⟨y, rfl⟩)
      have _ := hAfin (n + 1)
      have _ := hAfin n
      exact Submodule.finiteDimensional_of_le hsub
  have hS0 : ‖S 0‖ ≤ (1 + δ / 2) * ‖T‖ := by
    have h0 : ‖T - A 0‖ ≤ δ * (2 : ℝ)⁻¹ * ‖T‖ := by
      simpa only [Nat.zero_add, pow_one] using hAdiff 0
    have heq : S 0 = T - (T - A 0) := by simp [S]
    rw [heq]
    calc ‖T - (T - A 0)‖
      _ ≤ ‖T‖ + ‖T - A 0‖ := norm_sub_le _ _
      _ ≤ ‖T‖ + δ * 2⁻¹ * ‖T‖ := by linarith
      _ = (1 + δ / 2) * ‖T‖ := by ring
  have hSsucc : ∀ n : ℕ, ‖S (n + 1)‖ ≤ 3 * δ * (2 : ℝ)⁻¹ ^ (n + 2) * ‖T‖ := by
    intro n
    have h1 := hAdiff (n + 1)
    have h2 := hAdiff n
    have heq : S (n + 1) = (T - A n) - (T - A (n + 1)) := by simp [S]
    rw [heq]
    calc ‖(T - A n) - (T - A (n + 1))‖
      _ ≤ ‖T - A n‖ + ‖T - A (n + 1)‖ := norm_sub_le _ _
      _ ≤ δ * (2 : ℝ)⁻¹ ^ (n + 1) * ‖T‖ + δ * (2 : ℝ)⁻¹ ^ (n + 2) * ‖T‖ := add_le_add h2 h1
      _ = 3 * δ * (2 : ℝ)⁻¹ ^ (n + 2) * ‖T‖ := by rw [pow_succ]; ring
  have hSext_ex : ∀ n : ℕ, ∃ Shat : Z →L[ℝ] X,
      FiniteDimensional ℝ (LinearMap.range Shat.toLinearMap) ∧
      Shat.comp ι.toContinuousLinearMap = S n ∧
      ‖Shat‖ ≤ (1 + δ) * ‖S n‖ := fun n ↦
    exists_finiteRank_extension_of_hasDoubleDualOperatorExtension h4 ι (S n) (hSfin n) hδpos
  choose Shat hShat_fin hShat_ext hShat_norm using hSext_ex
  have hgeom : Summable (fun n : ℕ ↦ (1 + δ) * (3 * δ * (2 : ℝ)⁻¹ ^ (n + 2) * ‖T‖)) := by
    have hbase : Summable (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h1 : Summable (fun n : ℕ ↦ ((1 + δ) * 3 * δ * (2 : ℝ)⁻¹ ^ 2 * ‖T‖) * ((2 : ℝ)⁻¹) ^ n) :=
      hbase.mul_left _
    refine h1.congr fun n ↦ ?_
    rw [pow_add]
    ring
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖Shat n‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
    exact (hShat_norm (n + 1)).trans (mul_le_mul_of_nonneg_left (hSsucc n) (by linarith))
  have hShat_summable : Summable Shat := hnorm_sum.of_norm
  let T_hat : Z →L[ℝ] X := ∑' n, Shat n
  have hpart_compact : ∀ N : ℕ,
      IsCompactOperator ((∑ n ∈ Finset.range N, Shat n : Z →L[ℝ] X) : Z → X) := by
    intro N
    set SN : Z →L[ℝ] X := ∑ n ∈ Finset.range N, Shat n
    have hfin : FiniteDimensional ℝ (LinearMap.range SN.toLinearMap) := by
      have hsub : LinearMap.range SN.toLinearMap ≤
          ⨆ n ∈ Finset.range N, LinearMap.range (Shat n).toLinearMap := by
        rintro _ ⟨z, rfl⟩
        change (∑ n ∈ Finset.range N, Shat n) z ∈ _
        rw [sum_apply]
        exact Submodule.sum_mem _ fun n hn ↦
          Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn ⟨z, rfl⟩)
      have _ : FiniteDimensional ℝ
          ↥(⨆ n ∈ Finset.range N, LinearMap.range (Shat n).toLinearMap) :=
        finiteDimensional_finset_biSup (Finset.range N)
          (fun n ↦ LinearMap.range (Shat n).toLinearMap) (fun n _ ↦ hShat_fin n)
      exact Submodule.finiteDimensional_of_le hsub
    change IsCompactOperator SN.toLinearMap
    rw [isCompactOperator_iff_totallyBounded_image_closedBall SN.toLinearMap one_pos]
    have _ : ProperSpace (LinearMap.range SN.toLinearMap) :=
      FiniteDimensional.proper ℝ (LinearMap.range SN.toLinearMap)
    have hcompK : IsCompact ((Subtype.val : LinearMap.range SN.toLinearMap → X) ''
        closedBall (0 : LinearMap.range SN.toLinearMap) ‖SN‖) :=
      (isCompact_closedBall (0 : LinearMap.range SN.toLinearMap) ‖SN‖).image continuous_subtypeVal
    refine hcompK.totallyBounded.subset ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨⟨SN z, ⟨z, rfl⟩⟩, ?_, rfl⟩
    rw [mem_closedBall_zero_iff] at hz ⊢
    change ‖SN z‖ ≤ ‖SN‖
    exact (SN.le_opNorm z).trans
      ((mul_le_mul_of_nonneg_left hz (norm_nonneg SN)).trans_eq (mul_one _))
  have hT_hat_compact : IsCompactOperator T_hat :=
    isCompactOperator_of_tendsto (Tseq := fun N ↦ ∑ n ∈ Finset.range N, Shat n)
      hpart_compact hShat_summable.hasSum.tendsto_sum_nat
  have hS_partial : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), S n = A N := by
    intro N
    induction N with
    | zero => simp [S]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp [S]
  have hA_lim : Tendsto A atTop (𝓝 T) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have hpow : Tendsto (fun n : ℕ ↦ δ * (2 : ℝ)⁻¹ ^ (n + 1) * ‖T‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h1 : Tendsto (fun n : ℕ ↦ (δ * (2 : ℝ)⁻¹ * ‖T‖) * ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) := by
        simpa only [mul_zero] using h0.const_mul (δ * (2 : ℝ)⁻¹ * ‖T‖)
      refine h1.congr fun n ↦ ?_
      rw [pow_succ]; ring
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow η hη)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : δ * (2 : ℝ)⁻¹ ^ (n + 1) * ‖T‖ < η := by
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1
    rw [dist_comm, dist_eq_norm]
    exact (hAdiff n).trans_lt hlt
  have hT_hat_ext : T_hat.comp ι.toContinuousLinearMap = T := by
    let compL : (Z →L[ℝ] X) →L[ℝ] (Y →L[ℝ] X) :=
      ContinuousLinearMap.compL ℝ Y Z X |>.flip ι.toContinuousLinearMap
    have hlim1 : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), Shat n).comp
        ι.toContinuousLinearMap) atTop (𝓝 (T_hat.comp ι.toContinuousLinearMap)) := by
      have hsum := hShat_summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      exact compL.continuous.continuousAt.tendsto.comp hsum
    have hlim2 : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), Shat n).comp
        ι.toContinuousLinearMap) atTop (𝓝 T) := by
      refine hA_lim.congr fun N ↦ ?_
      rw [← hS_partial N]
      change (∑ n ∈ Finset.range (N + 1), S n) = compL (∑ n ∈ Finset.range (N + 1), Shat n)
      rw [map_sum]
      exact Finset.sum_congr rfl fun n _ ↦ (hShat_ext n).symm
    exact tendsto_nhds_unique hlim1 hlim2
  have hT_hat_norm : ‖T_hat‖ ≤ (1 + ε) * ‖T‖ := by
    have hle1 : ‖T_hat‖ ≤ ∑' n, ‖Shat n‖ := norm_tsum_le_tsum_norm hnorm_sum
    have hsplit : ∑' n, ‖Shat n‖ = ‖Shat 0‖ + ∑' n, ‖Shat (n + 1)‖ :=
      hnorm_sum.tsum_eq_zero_add
    have htail : ∑' n, ‖Shat (n + 1)‖ ≤
        ∑' n, (1 + δ) * (3 * δ * (2 : ℝ)⁻¹ ^ (n + 2) * ‖T‖) :=
      ((summable_nat_add_iff 1).mpr hnorm_sum).tsum_le_tsum
        (fun n ↦ (hShat_norm (n + 1)).trans (mul_le_mul_of_nonneg_left (hSsucc n) (by linarith)))
        hgeom
    have hgeom_val : ∑' n : ℕ, (1 + δ) * (3 * δ * (2 : ℝ)⁻¹ ^ (n + 2) * ‖T‖) =
        (1 + δ) * (3 / 2 * δ * ‖T‖) := by
      have hfactor : ∀ n : ℕ, (1 + δ) * (3 * δ * (2 : ℝ)⁻¹ ^ (n + 2) * ‖T‖) =
          ((1 + δ) * (3 * δ * (2 : ℝ)⁻¹ ^ 2 * ‖T‖)) * ((2 : ℝ)⁻¹) ^ n := fun n ↦ by
        rw [pow_add]; ring
      rw [tsum_congr hfactor, tsum_mul_left, ← one_div, tsum_geometric_two]
      ring
    have h0 : ‖Shat 0‖ ≤ (1 + δ) * ((1 + δ / 2) * ‖T‖) :=
      (hShat_norm 0).trans (mul_le_mul_of_nonneg_left hS0 (by linarith))
    have htot : (1 + δ) * ((1 + δ / 2) * ‖T‖) + (1 + δ) * (3 / 2 * δ * ‖T‖) ≤ (1 + ε) * ‖T‖ := by
      have hfactor : (1 + δ) * ((1 + δ / 2) * ‖T‖) + (1 + δ) * (3 / 2 * δ * ‖T‖) =
          (1 + 3 * δ + 2 * δ ^ 2) * ‖T‖ := by ring
      rw [hfactor]
      have hcoef : 1 + 3 * δ + 2 * δ ^ 2 ≤ 1 + ε := by nlinarith
      exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg T)
    linarith
  exact ⟨T_hat, hT_hat_compact, hT_hat_ext, hT_hat_norm⟩

end CompactExtension

section BallIntersectionBridges

private lemma pairwise_dist_le_of_inter {X : Type u} [PseudoMetricSpace X] {n : ℕ}
    {x : Fin n → X} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hpair : ∀ i j : Fin n, i ≠ j → (closedBall (x i) (r i) ∩ closedBall (x j) (r j)).Nonempty)
    (i j : Fin n) : dist (x i) (x j) ≤ r i + r j := by
  by_cases hij : i = j
  · subst hij; rw [dist_self]; linarith [hr i]
  · obtain ⟨w, hwi, hwj⟩ := hpair i j hij
    calc dist (x i) (x j)
      _ ≤ dist (x i) w + dist w (x j) := dist_triangle _ _ _
      _ = dist w (x i) + dist w (x j) := by rw [dist_comm]
      _ ≤ r i + r j := add_le_add (mem_closedBall.mp hwi) (mem_closedBall.mp hwj)

private lemma almost_n_ball_of_hasDoubleDualOperatorExtension
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h4 : HasDoubleDualOperatorExtension.{u, v} X)
    (n : ℕ) (x : Fin (n + 1) → X) (r : Fin (n + 1) → ℝ)
    (hr : ∀ i, 0 < r i)
    (hpair : ∀ i j : Fin (n + 1), i ≠ j →
      (closedBall (x i) (r i) ∩ closedBall (x j) (r j)).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    (⋂ i : Fin (n + 1), closedBall (x i) (r i + ε)).Nonempty := by
  let x' (i : Fin (n + 1)) : X := x i - x 0
  let emb := evalLpInftyLi X
  have hpairL : ∀ i j : Fin (n + 1), i ≠ j →
      (closedBall (emb (x' i)) (r i) ∩ closedBall (emb (x' j)) (r j)).Nonempty := by
    intro i j hij
    obtain ⟨w, hwi, hwj⟩ := hpair i j hij
    refine ⟨emb (w - x 0), ?_, ?_⟩
    · rw [mem_closedBall, emb.isometry.dist_eq]
      simpa only [x', dist_eq_norm, sub_sub_sub_cancel_right] using mem_closedBall.mp hwi
    · rw [mem_closedBall, emb.isometry.dist_eq]
      simpa only [x', dist_eq_norm, sub_sub_sub_cancel_right] using mem_closedBall.mp hwj
  obtain ⟨z, hz⟩ := lp_hasBallIntersectionProperty_top _ (n + 1) (fun i ↦ emb (x' i)) r
    (fun i ↦ (hr i).le) hpairL
  let W : Submodule ℝ (lp (fun _ : closedBall (0 : StrongDual ℝ X) 1 ↦ ℝ) ⊤) :=
    Submodule.span ℝ (Set.range fun i : Fin (n + 1) ↦ emb (x' i))
  let V : Submodule ℝ (lp (fun _ : closedBall (0 : StrongDual ℝ X) 1 ↦ ℝ) ⊤) :=
    W ⊔ Submodule.span ℝ {z}
  have _ : FiniteDimensional ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have _ : FiniteDimensional ℝ V := Submodule.finiteDimensional_sup W (Submodule.span ℝ {z})
  have hWsub : W ≤ LinearMap.range emb.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact ⟨x' i, rfl⟩)
  let T : W →L[ℝ] X :=
    (emb.equivRange.symm.toLinearIsometry.toContinuousLinearMap).comp
      (W.subtypeL.codRestrict (LinearMap.range emb.toLinearMap) fun w ↦ hWsub w.property)
  have hTnorm : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    rw [one_mul]
    change ‖emb.equivRange.symm ⟨w.val, hWsub w.property⟩‖ ≤ ‖w‖
    rw [emb.equivRange.symm.norm_map]
    rfl
  let rmax : ℝ := Finset.univ.sup' Finset.univ_nonempty r
  have hrmax_pos : 0 < rmax := (hr 0).trans_le (Finset.le_sup' r (Finset.mem_univ 0))
  let δ : ℝ := ε / rmax
  have hδpos : 0 < δ := div_pos hε hrmax_pos
  let incl : W →ₗᵢ[ℝ] V :=
    { toLinearMap := Submodule.inclusion le_sup_left
      norm_map' := fun _ ↦ rfl }
  obtain ⟨T_hat, hText, hTbound⟩ :=
    hasFiniteDimExtensionProperty_of_hasDoubleDualOperatorExtension h4 incl T hδpos
  let zV : V := ⟨z, Submodule.mem_sup_right (Submodule.subset_span (mem_singleton z))⟩
  refine ⟨T_hat zV + x 0, mem_iInter.mpr fun i ↦ ?_⟩
  have hmemW : emb (x' i) ∈ W := Submodule.subset_span ⟨i, rfl⟩
  have hTw : T_hat (incl ⟨emb (x' i), hmemW⟩) = x' i := by
    have h1 := congrArg (fun L : W →L[ℝ] X ↦ L ⟨emb (x' i), hmemW⟩) hText
    change T_hat (incl ⟨emb (x' i), hmemW⟩) = emb.equivRange.symm (emb.equivRange (x' i)) at h1
    rwa [emb.equivRange.symm_apply_apply] at h1
  rw [mem_closedBall, dist_eq_norm]
  have heq : T_hat zV + x 0 - x i = T_hat (zV - incl ⟨emb (x' i), hmemW⟩) := by
    rw [map_sub, hTw]; dsimp only [x']; abel
  rw [heq]
  have hzi : ‖zV - incl ⟨emb (x' i), hmemW⟩‖ ≤ r i := by
    change ‖z - emb (x' i)‖ ≤ r i
    simpa only [mem_closedBall, dist_eq_norm] using mem_iInter.mp hz i
  calc ‖T_hat (zV - incl ⟨emb (x' i), hmemW⟩)‖
    _ ≤ ‖T_hat‖ * ‖zV - incl ⟨emb (x' i), hmemW⟩‖ := T_hat.le_opNorm _
    _ ≤ ((1 + δ) * ‖T‖) * r i :=
      mul_le_mul hTbound hzi (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg T))
    _ ≤ ((1 + δ) * 1) * r i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTnorm (by linarith)) (hr i).le
    _ = r i + δ * r i := by ring
    _ ≤ r i + δ * rmax := by
      gcongr
      exact Finset.le_sup' r (Finset.mem_univ i)
    _ = r i + ε := by dsimp only [δ]; rw [div_mul_cancel₀ _ hrmax_pos.ne']

/-- If every bounded linear operator into `X**` admits a norm-preserving extension, then the real
Banach space `X` satisfies the exact 4-ball intersection property. -/
theorem hasDoubleDualOperatorExtension_hasFourBallIntersectionProperty
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (h4 : HasDoubleDualOperatorExtension.{u, v} X) :
    HasFourBallIntersectionProperty X := by
  rw [hasFourBallIntersectionProperty_iff_forall_pos]
  intro x r hr hpair
  have hstep0 : ∃ z₀ : X, ∀ i : Fin 4, dist z₀ (x i) ≤ r i + (2 : ℝ)⁻¹ ^ (1 : ℕ) := by
    obtain ⟨z, hz⟩ := almost_n_ball_of_hasDoubleDualOperatorExtension h4 3 x r hr hpair
      (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (1 : ℕ))
    exact ⟨z, fun i ↦ mem_closedBall.mp (mem_iInter.mp hz i)⟩
  have hstep : ∀ (k : ℕ) (z : X), (∀ i : Fin 4, dist z (x i) ≤ r i + (2 : ℝ)⁻¹ ^ (k + 1)) →
      ∃ z' : X, (∀ i : Fin 4, dist z' (x i) ≤ r i + (2 : ℝ)⁻¹ ^ (k + 2)) ∧
        dist z' z ≤ (2 : ℝ)⁻¹ ^ (k + 1) + (2 : ℝ)⁻¹ ^ (k + 2) := by
    intro k z hz
    let x5 : Fin 5 → X := Fin.snoc x z
    let r5 : Fin 5 → ℝ := Fin.snoc r ((2 : ℝ)⁻¹ ^ (k + 1))
    have hr5 : ∀ i : Fin 5, 0 < r5 i := fun i ↦
      Fin.lastCases (by dsimp only [r5]; rw [Fin.snoc_last]; positivity)
        (fun j ↦ by dsimp only [r5]; rw [Fin.snoc_castSucc]; exact hr j) i
    have hpair5 : ∀ i j : Fin 5, i ≠ j →
        (closedBall (x5 i) (r5 i) ∩ closedBall (x5 j) (r5 j)).Nonempty := by
      intro i j hij
      have hdist5 : dist (x5 i) (x5 j) ≤ r5 i + r5 j := by
        cases i using Fin.lastCases with
        | last =>
          cases j using Fin.lastCases with
          | last => exact (hij rfl).elim
          | cast j' =>
            simpa only [x5, r5, Fin.snoc_last, Fin.snoc_castSucc, add_comm] using hz j'
        | cast i' =>
          cases j using Fin.lastCases with
          | last =>
            simpa only [x5, r5, Fin.snoc_last, Fin.snoc_castSucc, dist_comm] using hz i'
          | cast j' =>
            simpa only [x5, r5, Fin.snoc_castSucc] using
              pairwise_dist_le_of_inter (fun l ↦ (hr l).le) hpair i' j'
      have hri_pos : 0 < r5 i := hr5 i
      have hrj_pos : 0 < r5 j := hr5 j
      have hsum_pos : 0 < r5 i + r5 j := add_pos hri_pos hrj_pos
      let t : ℝ := r5 i / (r5 i + r5 j)
      have ht_nn : 0 ≤ t := div_nonneg hri_pos.le hsum_pos.le
      have h1mt_nn : 0 ≤ r5 j / (r5 i + r5 j) := div_nonneg hrj_pos.le hsum_pos.le
      refine ⟨(1 - t) • x5 i + t • x5 j, ?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm]
        have heq : (1 - t) • x5 i + t • x5 j - x5 i = t • (x5 j - x5 i) := by module
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nn, ← dist_eq_norm, dist_comm]
        calc t * dist (x5 i) (x5 j)
          _ ≤ t * (r5 i + r5 j) := mul_le_mul_of_nonneg_left hdist5 ht_nn
          _ = r5 i := div_mul_cancel₀ _ hsum_pos.ne'
      · rw [mem_closedBall, dist_eq_norm]
        have heq : (1 - t) • x5 i + t • x5 j - x5 j = (1 - t) • (x5 i - x5 j) := by module
        have h1mt : 1 - t = r5 j / (r5 i + r5 j) := by
          dsimp only [t]; field_simp [hsum_pos.ne']; ring
        rw [heq, norm_smul, Real.norm_eq_abs, h1mt, abs_of_nonneg h1mt_nn, ← dist_eq_norm]
        calc r5 j / (r5 i + r5 j) * dist (x5 i) (x5 j)
          _ ≤ r5 j / (r5 i + r5 j) * (r5 i + r5 j) :=
            mul_le_mul_of_nonneg_left hdist5 h1mt_nn
          _ = r5 j := div_mul_cancel₀ _ hsum_pos.ne'
    obtain ⟨z', hz'⟩ := almost_n_ball_of_hasDoubleDualOperatorExtension h4 4 x5 r5 hr5 hpair5
      (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 2))
    refine ⟨z', fun i ↦ ?_, ?_⟩
    · simpa only [x5, r5, Fin.snoc_castSucc, mem_closedBall] using
        mem_iInter.mp hz' i.castSucc
    · simpa only [x5, r5, Fin.snoc_last, mem_closedBall] using
        mem_iInter.mp hz' (Fin.last 4)
  let build : ∀ k : ℕ, { z : X // ∀ i : Fin 4, dist z (x i) ≤ r i + (2 : ℝ)⁻¹ ^ (k + 1) } :=
    Nat.rec ⟨Classical.choose hstep0, Classical.choose_spec hstep0⟩ fun k prev ↦
      ⟨Classical.choose (hstep k prev.val prev.property),
        (Classical.choose_spec (hstep k prev.val prev.property)).1⟩
  have hbuild_dist : ∀ k : ℕ, dist (build (k + 1)).val (build k).val ≤
      3 * ((2 : ℝ)⁻¹) ^ (k + 2) := by
    intro k
    have h := (Classical.choose_spec (hstep k (build k).val (build k).property)).2
    calc dist (build (k + 1)).val (build k).val
      _ ≤ (2 : ℝ)⁻¹ ^ (k + 1) + (2 : ℝ)⁻¹ ^ (k + 2) := h
      _ = 3 * ((2 : ℝ)⁻¹) ^ (k + 2) := by rw [pow_succ]; ring
  have hcauchy : CauchySeq (fun k ↦ (build k).val) := by
    refine cauchySeq_of_le_geometric (2 : ℝ)⁻¹ (3 * (2 : ℝ)⁻¹ ^ 2) (by norm_num) fun k ↦ ?_
    rw [dist_comm]
    calc dist (build (k + 1)).val (build k).val
      _ ≤ 3 * ((2 : ℝ)⁻¹) ^ (k + 2) := hbuild_dist k
      _ = (3 * (2 : ℝ)⁻¹ ^ 2) * ((2 : ℝ)⁻¹) ^ k := by rw [pow_add]; ring
  obtain ⟨z, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨z, mem_iInter.mpr fun i ↦ ?_⟩
  rw [mem_closedBall]
  have h1 : Tendsto (fun k ↦ dist (build k).val (x i)) atTop (𝓝 (dist z (x i))) :=
    hz_lim.dist tendsto_const_nhds
  have h2 : Tendsto (fun k : ℕ ↦ r i + (2 : ℝ)⁻¹ ^ (k + 1)) atTop (𝓝 (r i + 0)) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact tendsto_const_nhds.add (h0.comp (tendsto_add_atTop_nat 1))
  rw [add_zero] at h2
  exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k ↦ (build k).property i)

/-- Lindenstrauss's low-dimensional finite extension property implies the almost 4-ball
intersection property. -/
theorem hasFiniteDimExtensionProperty_hasAlmostFourBallIntersectionProperty
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h3 : HasFiniteDimExtensionProperty.{u, v} X) :
    HasAlmostFourBallIntersectionProperty X := by
  intro x r hr hpair ε hε
  let x' (i : Fin 4) : X := x i - x 0
  let emb := evalLpInftyLi X
  have hpairL : ∀ i j : Fin 4, i ≠ j →
      (closedBall (emb (x' i)) (r i) ∩ closedBall (emb (x' j)) (r j)).Nonempty := by
    intro i j hij
    obtain ⟨w, hwi, hwj⟩ := hpair i j hij
    refine ⟨emb (w - x 0), ?_, ?_⟩
    · rw [mem_closedBall, emb.isometry.dist_eq]
      simpa only [x', dist_eq_norm, sub_sub_sub_cancel_right] using mem_closedBall.mp hwi
    · rw [mem_closedBall, emb.isometry.dist_eq]
      simpa only [x', dist_eq_norm, sub_sub_sub_cancel_right] using mem_closedBall.mp hwj
  obtain ⟨z, hz⟩ := lp_hasFourBallIntersectionProperty_top _ (fun i ↦ emb (x' i)) r hpairL
  let gen : Fin 3 → lp (fun _ : closedBall (0 : StrongDual ℝ X) 1 ↦ ℝ) ⊤ :=
    fun j ↦ emb (x' j.succ)
  let W : Submodule ℝ (lp (fun _ : closedBall (0 : StrongDual ℝ X) 1 ↦ ℝ) ⊤) :=
    Submodule.span ℝ (Set.range gen)
  have hW_fin : FiniteDimensional ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range gen)
  have hW_rank : Module.finrank ℝ W ≤ 3 := by
    have hW_eq : W = LinearMap.range (Fintype.linearCombination ℝ gen) := by
      rw [Fintype.range_linearCombination]
    rw [hW_eq]
    exact (LinearMap.finrank_range_le (Fintype.linearCombination ℝ gen)).trans_eq
      (by simp)
  have hmemW : ∀ i : Fin 4, emb (x' i) ∈ W := by
    intro i
    refine Fin.cases ?_ (fun j ↦ Submodule.subset_span ⟨j, rfl⟩) i
    change emb (x 0 - x 0) ∈ W
    simp
  have hWsub : W ≤ LinearMap.range emb.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact ⟨x' j.succ, rfl⟩)
  by_cases hzW : z ∈ W
  · obtain ⟨w, hw⟩ := hWsub hzW
    have hw' : emb w = z := hw
    refine ⟨w + x 0, mem_iInter.mpr fun i ↦ ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    have hzi : dist z (emb (x' i)) ≤ r i := mem_closedBall.mp (mem_iInter.mp hz i)
    have heq : ‖w + x 0 - x i‖ = dist z (emb (x' i)) := by
      rw [← hw', emb.isometry.dist_eq, dist_eq_norm]
      dsimp only [x']; congr 1; abel
    linarith
  · let V : Submodule ℝ (lp (fun _ : closedBall (0 : StrongDual ℝ X) 1 ↦ ℝ) ⊤) :=
      W ⊔ Submodule.span ℝ {z}
    have _ : FiniteDimensional ℝ V := Submodule.finiteDimensional_sup W (Submodule.span ℝ {z})
    have hV_rank : Module.finrank ℝ V = Module.finrank ℝ W + 1 := by
      have hdisj : Disjoint W (Submodule.span ℝ {z}) := by
        rw [Submodule.disjoint_def]
        intro u huW huZ
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp huZ
        by_cases hc : c = 0
        · simp [hc]
        · exfalso
          have : z ∈ W := by
            have := W.smul_mem c⁻¹ huW
            rwa [inv_smul_smul₀ hc] at this
          exact hzW this
      have hne : z ≠ 0 := fun h ↦ hzW (h ▸ W.zero_mem)
      have h1 : Module.finrank ℝ (Submodule.span ℝ {z}) = 1 := finrank_span_singleton hne
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {z})
      rw [hdisj.eq_bot, finrank_bot, add_zero, h1] at h2
      exact h2
    obtain ⟨V', _, _, _, ⟨eV⟩⟩ := exists_finiteDim_iso_in_universe.{u, v} V
    let incl : W →ₗᵢ[ℝ] V :=
      { toLinearMap := Submodule.inclusion le_sup_left
        norm_map' := fun _ ↦ rfl }
    let W' : Submodule ℝ V' := LinearMap.range (eV.toLinearIsometry.comp incl).toLinearMap
    have _ : FiniteDimensional ℝ W' := inferInstance
    let eW : W ≃ₗᵢ[ℝ] W' := (eV.toLinearIsometry.comp incl).equivRange
    have hW'_rank : Module.finrank ℝ W' ≤ 3 := by
      rw [← eW.toLinearEquiv.finrank_eq]; exact hW_rank
    have hV'_rank : Module.finrank ℝ V' = Module.finrank ℝ W' + 1 := by
      rw [← eV.toLinearEquiv.finrank_eq, ← eW.toLinearEquiv.finrank_eq]; exact hV_rank
    let T : W' →L[ℝ] X :=
      (emb.equivRange.symm.toLinearIsometry.toContinuousLinearMap).comp
        ((W.subtypeL.codRestrict (LinearMap.range emb.toLinearMap) fun w ↦ hWsub w.property).comp
          eW.symm.toLinearIsometry.toContinuousLinearMap)
    have hTnorm : ‖T‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w' ↦ ?_
      rw [one_mul]
      change ‖emb.equivRange.symm ⟨(eW.symm w').val, hWsub (eW.symm w').property⟩‖ ≤ ‖w'‖
      rw [emb.equivRange.symm.norm_map]
      exact (eW.symm.norm_map w').le
    let rmax : ℝ := Finset.univ.sup' Finset.univ_nonempty r
    have hrmax_pos : 0 < rmax := (hr 0).trans_le (Finset.le_sup' r (Finset.mem_univ 0))
    let δ : ℝ := ε / rmax
    have hδpos : 0 < δ := div_pos hε hrmax_pos
    obtain ⟨T_hat, hText, hTbound⟩ := h3 W' V' W'.subtypeₗᵢ T hW'_rank hV'_rank δ hδpos
    let zV : V := ⟨z, Submodule.mem_sup_right (Submodule.subset_span (mem_singleton z))⟩
    refine ⟨T_hat (eV zV) + x 0, mem_iInter.mpr fun i ↦ ?_⟩
    have hTw : T_hat (eV (incl ⟨emb (x' i), hmemW i⟩)) = x' i := by
      have h1 := congrArg (fun L : W' →L[ℝ] X ↦ L (eW ⟨emb (x' i), hmemW i⟩)) hText
      have h2 : T (eW ⟨emb (x' i), hmemW i⟩) = x' i := by
        apply emb.equivRange.injective
        change emb.equivRange (emb.equivRange.symm _) = emb.equivRange (x' i)
        rw [emb.equivRange.apply_symm_apply]
        apply Subtype.ext
        exact congrArg (Subtype.val : W → _) (eW.symm_apply_apply ⟨emb (x' i), hmemW i⟩)
      exact h1.trans h2
    rw [mem_closedBall, dist_eq_norm]
    have heq : T_hat (eV zV) + x 0 - x i =
        T_hat (eV zV - eV (incl ⟨emb (x' i), hmemW i⟩)) := by
      rw [map_sub, hTw]; dsimp only [x']; abel
    rw [heq]
    have hzi : ‖eV zV - eV (incl ⟨emb (x' i), hmemW i⟩)‖ ≤ r i := by
      have hsub_eq : eV zV - eV (incl ⟨emb (x' i), hmemW i⟩) =
          eV (zV - incl ⟨emb (x' i), hmemW i⟩) := (map_sub eV _ _).symm
      rw [hsub_eq, eV.norm_map]
      change ‖z - emb (x' i)‖ ≤ r i
      simpa only [mem_closedBall, dist_eq_norm] using mem_iInter.mp hz i
    calc ‖T_hat (eV zV - eV (incl ⟨emb (x' i), hmemW i⟩))‖
      _ ≤ ‖T_hat‖ * ‖eV zV - eV (incl ⟨emb (x' i), hmemW i⟩)‖ := T_hat.le_opNorm _
      _ ≤ ((1 + δ) * ‖T‖) * r i :=
        mul_le_mul hTbound hzi (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg T))
      _ ≤ ((1 + δ) * 1) * r i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTnorm (by linarith)) (hr i).le
      _ = r i + δ * r i := by ring
      _ ≤ r i + δ * rmax := by
        gcongr
        exact Finset.le_sup' r (Finset.mem_univ i)
      _ = r i + ε := by dsimp only [δ]; rw [div_mul_cancel₀ _ hrmax_pos.ne']

end BallIntersectionBridges

end PaperLib.Analysis.Normed.L1Predual
