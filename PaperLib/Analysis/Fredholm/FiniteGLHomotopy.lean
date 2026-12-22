/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fredholm.FlagFiltration
public import PaperLib.Analysis.Fredholm.PerturbationClass
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.Topology.CWComplex.Classical.CWType
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

import PaperLib.AlgebraicTopology.Homotopy.WhiteheadDomination
import PaperLib.AlgebraicTopology.SimplicialComplex.NerveDomination
import PaperLib.Analysis.Fredholm.CubeCompression
import PaperLib.Analysis.Fredholm.FiniteGLCW
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.Basic
import TauCeti.Topology.Homotopy.Cube.Basic
import TauCeti.Topology.Homotopy.GenLoop.Homotopic
import TauCeti.Topology.Homotopy.GenLoop.Map
import TauCeti.Topology.Homotopy.HomotopyGroup.Map

/-!
# Weak Homotopy Equivalence and Palais–Švarc Homotopy Equivalence for GL(∞)

For a Banach space `E` over `𝕜` (`[RCLike 𝕜]`), a normed perturbation class `P` on `E`, and an
`ℕ`-flag `F` on `E`, this module proves that the canonical inclusion `GL(∞) → GL_P(E)`
(`F.finiteGLInfIncl P`) is a weak homotopy equivalence and in fact a genuine homotopy equivalence:

## Main results

* `PaperLib.ContinuousLinearMap.DeltaFlag.isWeakHomotopyEquivalence_finiteGLInfIncl`: combining
  full cube compression (`compress_cube_rel_boundary`) with compact factorization into finite stages
  (`exists_step_lift_of_isCompact`) yields bijections on `π_0` and on `π_{n+1}` at every basepoint.
* `PaperLib.ContinuousLinearMap.DeltaFlag.exists_cwType_homotopyDomination_fredholmGroup`:
  restricting scalars of `P.Carrier` to `ℝ` via `RestrictScalars ℝ 𝕜 P.Carrier` yields nerve
  homotopy domination of `P.openUnitOffset`, transported to `P.FredholmGroup` in the universe of
  `E`.
* `PaperLib.ContinuousLinearMap.DeltaFlag.finiteGLInfIncl_homotopyEquiv_of_natFlag`: combining the
  CW homotopy type of `F.finiteGLInf P`, the weak homotopy equivalence `F.finiteGLInfIncl P`, and
  the CW homotopy domination of `P.FredholmGroup` via Whitehead's theorem for CW-dominated
  codomains yields `e : F.finiteGLInf P ≃ₕ P.FredholmGroup` with `e.toFun = F.finiteGLInfIncl P`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* K. D. Elworthy and A. J. Tromba, *Differential structures and Fredholm maps on Banach manifolds*,
  Proc. Sympos. Pure Math. XV, AMS (1970), pp. 45–94, Theorem 1.3.
* R. S. Palais, *On the homotopy type of certain groups of operators*, Topology 3 (1965), 271–279.
* A. S. Švarc, *On the homotopic topology of Banach spaces*, Dokl. Akad. Nauk SSSR 154 (1964),
  61–63.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Proposition 4.22.
* Ahmad Reza Haj Saeedi Sadegh, Jody Trout, *Fredholm $Δ$-Filtrations of Fredholm Groups*,
  arXiv:2608.15823 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u

open Filter Set Topology
open _root_.ContinuousLinearMap _root_.ContinuousLinearMap.DeltaFlag
open scoped ContinuousMap unitInterval Topology Topology.Homotopy

namespace PaperLib.ContinuousLinearMap.DeltaFlag

section WeakHomotopyEquiv

section Helpers

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E]

private abbrev glSteps (F : NatFlag 𝕜 E) (P : NormedPerturbationClass 𝕜 E) :
    ℕ+ → Set P.FredholmGroup :=
  fun n ↦ (F.finiteGLSubgroup P n : Set P.FredholmGroup)

private lemma exists_joined_finiteGLInfIncl (P : NormedPerturbationClass 𝕜 E) (F : NatFlag 𝕜 E)
    (y : P.FredholmGroup) :
    ∃ x : F.finiteGLInf P, Joined (F.finiteGLInfIncl P x) y := by
  let f₀ : C(Fin 0 → I, P.FredholmGroup) := ContinuousMap.const (Fin 0 → I) y
  have hfB : ∀ t ∈ Cube.boundary (Fin 0), f₀ t ∈ F.finiteGLSubgroup P 1 := fun _ ht ↦ by
    rw [Cube.boundary_eq_empty] at ht
    exact ht.elim
  obtain ⟨N, -, g, hfg, hg⟩ := compress_cube_rel_boundary P F 1 0 f₀ hfB
  let x : F.finiteGLInf P :=
    Topology.InductiveLimitUnion.ofStep (glSteps F P) N ⟨g default, hg default⟩
  obtain ⟨H⟩ := hfg.homotopic
  have hjoined : Joined y (F.finiteGLInfIncl P x) :=
    ⟨{ toFun := fun s ↦ H (s, default)
       continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
       source' := by simp [f₀]
       target' := by simp [x] }⟩
  exact ⟨x, hjoined.symm⟩

private lemma joined_of_joined_finiteGLInfIncl (P : NormedPerturbationClass 𝕜 E) (F : NatFlag 𝕜 E)
    {a b : F.finiteGLInf P} (hab : Joined (F.finiteGLInfIncl P a) (F.finiteGLInfIncl P b)) :
    Joined a b := by
  obtain ⟨γ⟩ := hab
  let c : C(Fin 1 → I, P.FredholmGroup) :=
    ⟨fun t ↦ γ (t 0), γ.continuous.comp (continuous_apply 0)⟩
  obtain ⟨nₐ, ha_mem⟩ := Set.mem_iUnion.1 a.mem
  obtain ⟨nb, hb_mem⟩ := Set.mem_iUnion.1 b.mem
  let N₀ : ℕ+ := max nₐ nb
  have ha₀ : a.val ∈ F.finiteGLSubgroup P N₀ :=
    F.finiteGLSubgroup_mono_of_le P (le_max_left _ _) ha_mem
  have hb₀ : b.val ∈ F.finiteGLSubgroup P N₀ :=
    F.finiteGLSubgroup_mono_of_le P (le_max_right _ _) hb_mem
  have hcB : ∀ t ∈ Cube.boundary (Fin 1), c t ∈ F.finiteGLSubgroup P N₀ := fun t ht ↦ by
    rcases Cube.boundary_fin_one_iff.1 ht with ht0 | ht1
    · change γ (t 0) ∈ F.finiteGLSubgroup P N₀
      rw [ht0, γ.source, finiteGLInfIncl_apply]
      exact ha₀
    · change γ (t 0) ∈ F.finiteGLSubgroup P N₀
      rw [ht1, γ.target, finiteGLInfIncl_apply]
      exact hb₀
  obtain ⟨N, -, g, hcg, hg⟩ := compress_cube_rel_boundary P F N₀ 1 c hcB
  let p_step : C(I, F.finiteGLSubgroup P N) :=
    ⟨fun s ↦ ⟨g (fun _ ↦ s), hg (fun _ ↦ s)⟩,
      (g.continuous.comp (continuous_pi fun _ ↦ continuous_id)).subtype_mk _⟩
  let ιN : C(F.finiteGLSubgroup P N, F.finiteGLInf P) :=
    ⟨Topology.InductiveLimitUnion.ofStep (glSteps F P) N,
      Topology.InductiveLimitUnion.continuous_ofStep (glSteps F P) N⟩
  have h0_bd : (fun _ : Fin 1 ↦ (0 : I)) ∈ Cube.boundary (Fin 1) :=
    Cube.boundary_fin_one_iff.2 (Or.inl rfl)
  have h1_bd : (fun _ : Fin 1 ↦ (1 : I)) ∈ Cube.boundary (Fin 1) :=
    Cube.boundary_fin_one_iff.2 (Or.inr rfl)
  refine ⟨{
    toFun := fun s ↦ ιN (p_step s)
    continuous_toFun := ιN.continuous.comp p_step.continuous
    source' := by
      apply Topology.InductiveLimitUnion.ext
      dsimp only [ιN, p_step]
      rw [ContinuousMap.coe_mk, ContinuousMap.coe_mk, Topology.InductiveLimitUnion.ofStep_val]
      change g (fun _ ↦ 0) = a.val
      rw [← hcg.fst_eq_snd h0_bd]
      change γ 0 = a.val
      rw [γ.source, finiteGLInfIncl_apply]
    target' := by
      apply Topology.InductiveLimitUnion.ext
      dsimp only [ιN, p_step]
      rw [ContinuousMap.coe_mk, ContinuousMap.coe_mk, Topology.InductiveLimitUnion.ofStep_val]
      change g (fun _ ↦ 1) = b.val
      rw [← hcg.fst_eq_snd h1_bd]
      change γ 1 = b.val
      rw [γ.target, finiteGLInfIncl_apply] }⟩

private lemma surjective_homotopyGroup_finiteGLInfIncl (P : NormedPerturbationClass 𝕜 E)
    (F : NatFlag 𝕜 E) (n : ℕ) (x : F.finiteGLInf P) :
    Function.Surjective
      (HomotopyGroup.map (N := Fin (n + 1)) (F.finiteGLInfIncl P) rfl (x := x)) := by
  intro a
  induction a using Quotient.inductionOn with
  | h γ =>
    obtain ⟨N₀, hxN₀⟩ := Set.mem_iUnion.1 x.mem
    have hγB : ∀ t ∈ Cube.boundary (Fin (n + 1)),
        (γ : C(Fin (n + 1) → I, P.FredholmGroup)) t ∈ F.finiteGLSubgroup P N₀ := fun t ht ↦ by
      rw [GenLoop.coe_coe, GenLoop.boundary γ t ht, finiteGLInfIncl_apply]
      exact hxN₀
    obtain ⟨N, -, g, hγg, hg⟩ :=
      compress_cube_rel_boundary P F N₀ (n + 1)
        (γ : C(Fin (n + 1) → I, P.FredholmGroup)) hγB
    let gLift : C(Fin (n + 1) → I, F.finiteGLInf P) :=
      ⟨fun t ↦ Topology.InductiveLimitUnion.ofStep (glSteps F P) N ⟨g t, hg t⟩,
        (Topology.InductiveLimitUnion.continuous_ofStep (glSteps F P) N).comp
          (g.continuous.subtype_mk hg)⟩
    have hgLiftB : ∀ t ∈ Cube.boundary (Fin (n + 1)), gLift t = x := fun t ht ↦ by
      apply Topology.InductiveLimitUnion.ext
      have hval : (gLift t).val = g t :=
        Topology.InductiveLimitUnion.ofStep_val (S := glSteps F P) N ⟨g t, hg t⟩
      rw [hval, ← hγg.fst_eq_snd ht, GenLoop.coe_coe, GenLoop.boundary γ t ht,
        finiteGLInfIncl_apply]
    let α : Ω^ (Fin (n + 1)) (F.finiteGLInf P) x := ⟨gLift, hgLiftB⟩
    refine ⟨⟦α⟧, ?_⟩
    rw [HomotopyGroup.map_mk]
    apply Quotient.sound
    obtain ⟨H⟩ := hγg.symm
    refine GenLoop.homotopic_of_continuousMap H.toContinuousMap (fun z ↦ ?_) (fun z ↦ ?_)
      (fun t z hz ↦ ?_)
    · have hval : (gLift z).val = g z :=
        Topology.InductiveLimitUnion.ofStep_val (S := glSteps F P) N ⟨g z, hg z⟩
      rw [H.coe_toContinuousMap, H.apply_zero, GenLoop.map_apply, finiteGLInfIncl_apply]
      exact hval.symm
    · rw [H.coe_toContinuousMap, H.apply_one, GenLoop.coe_coe]
    · rw [H.coe_toContinuousMap, H.eq_fst t hz, ← hγg.fst_eq_snd hz, GenLoop.coe_coe,
        GenLoop.boundary γ z hz]

private lemma injective_homotopyGroup_finiteGLInfIncl (P : NormedPerturbationClass 𝕜 E)
    (F : NatFlag 𝕜 E) (n : ℕ) (x : F.finiteGLInf P) :
    Function.Injective
      (HomotopyGroup.map (N := Fin (n + 1)) (F.finiteGLInfIncl P) rfl (x := x)) := by
  change Function.Injective
    (HomotopyGroup.mapHom (N := Fin (n + 1)) (F.finiteGLInfIncl P) rfl (x := x))
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro a ha
  rw [MonoidHom.mem_ker, HomotopyGroup.mapHom_apply] at ha
  induction a using Quotient.inductionOn with
  | h α =>
    rw [HomotopyGroup.map_mk, HomotopyGroup.one_def] at ha
    have hHom : GenLoop.Homotopic
        (GenLoop.map (F.finiteGLInfIncl P) (rfl : F.finiteGLInfIncl P x = F.finiteGLInfIncl P x) α)
        GenLoop.const :=
      Quotient.exact ha
    obtain ⟨H⟩ := hHom
    have hH0 : ∀ z : Fin (n + 1) → I, H (0, z) = (α z).val := fun z ↦ by
      rw [H.apply_zero, GenLoop.coe_coe, GenLoop.map_apply, finiteGLInfIncl_apply]
    have hH1 : ∀ z : Fin (n + 1) → I, H (1, z) = x.val := fun z ↦ by
      rw [H.apply_one, GenLoop.coe_coe, GenLoop.const_apply, finiteGLInfIncl_apply]
    have hHb : ∀ (s : I) (z : Fin (n + 1) → I),
        z ∈ Cube.boundary (Fin (n + 1)) → H (s, z) = x.val := fun s z hz ↦ by
      rw [H.eq_fst s hz, GenLoop.coe_coe, GenLoop.map_apply, GenLoop.boundary α z hz,
        finiteGLInfIncl_apply]
    obtain ⟨N₁, α₀, hα_eq⟩ :=
      exists_step_lift_of_isCompact P F (α : C(Fin (n + 1) → I, F.finiteGLInf P))
    have hα_mem : ∀ z : Fin (n + 1) → I, (α z).val ∈ F.finiteGLSubgroup P N₁ := fun z ↦ by
      have hz := DFunLike.congr_fun hα_eq z
      change α z = Topology.InductiveLimitUnion.ofStep (glSteps F P) N₁ (α₀ z) at hz
      rw [hz, Topology.InductiveLimitUnion.ofStep_val]
      exact (α₀ z).property
    have hx_mem : x.val ∈ F.finiteGLSubgroup P N₁ := by
      have h0_bd : (0 : Fin (n + 1) → I) ∈ Cube.boundary (Fin (n + 1)) :=
        ⟨0, Or.inl rfl⟩
      have h0_eq : α 0 = x := GenLoop.boundary α 0 h0_bd
      rw [← h0_eq]
      exact hα_mem 0
    let split := TauCeti.cubeSplitHomeomorph (n + 1)
    let c : C(Fin (n + 2) → I, P.FredholmGroup) :=
      ⟨fun y ↦ H (split y), H.continuous.comp split.continuous⟩
    have hcB : ∀ y ∈ Cube.boundary (Fin (n + 2)), c y ∈ F.finiteGLSubgroup P N₁ := fun y hy ↦ by
      have hprod : split y ∈ TauCeti.Cube.prodBoundary (Fin (n + 1)) :=
        TauCeti.cubeSplitHomeomorph_mem_prodBoundary_iff.2 hy
      change H (split y) ∈ F.finiteGLSubgroup P N₁
      rcases TauCeti.Cube.mem_prodBoundary_iff.1 hprod with (hs0 | hs1) | hzb
      · have heq : split y = (0, (split y).2) := Prod.ext hs0 rfl
        rw [heq, hH0]
        exact hα_mem (split y).2
      · have heq : split y = (1, (split y).2) := Prod.ext hs1 rfl
        rw [heq, hH1]
        exact hx_mem
      · have heq : split y = ((split y).1, (split y).2) := rfl
        rw [heq, hHb (split y).1 (split y).2 hzb]
        exact hx_mem
    obtain ⟨N, -, g, hcg, hg⟩ := compress_cube_rel_boundary P F N₁ (n + 2) c hcB
    let G : C(I × (Fin (n + 1) → I), P.FredholmGroup) :=
      ⟨fun p ↦ g (split.symm p), g.continuous.comp split.symm.continuous⟩
    let GLift : C(I × (Fin (n + 1) → I), F.finiteGLInf P) :=
      ⟨fun p ↦ Topology.InductiveLimitUnion.ofStep (glSteps F P) N
          ⟨G p, hg (split.symm p)⟩,
        (Topology.InductiveLimitUnion.continuous_ofStep (glSteps F P) N).comp
          (G.continuous.subtype_mk fun p ↦ hg (split.symm p))⟩
    have hGLift_val : ∀ p : I × (Fin (n + 1) → I),
        (GLift p).val = g (split.symm p) := fun p ↦
      Topology.InductiveLimitUnion.ofStep_val N ⟨G p, hg (split.symm p)⟩
    have hG_hom : GenLoop.Homotopic α (GenLoop.const : Ω^ (Fin (n + 1)) (F.finiteGLInf P) x) := by
      refine GenLoop.homotopic_of_continuousMap GLift (fun z ↦ ?_) (fun z ↦ ?_) (fun t z hz ↦ ?_)
      · apply Topology.InductiveLimitUnion.ext
        rw [hGLift_val]
        have hbd : split.symm (0, z) ∈ Cube.boundary (Fin (n + 2)) :=
          TauCeti.cubeSplitHomeomorph_symm_mem_boundary (TauCeti.Cube.mk_zero_mem_prodBoundary z)
        rw [← hcg.fst_eq_snd hbd]
        change H (split (split.symm (0, z))) = (α z).val
        rw [split.apply_symm_apply, hH0]
      · apply Topology.InductiveLimitUnion.ext
        rw [hGLift_val]
        have hbd : split.symm (1, z) ∈ Cube.boundary (Fin (n + 2)) :=
          TauCeti.cubeSplitHomeomorph_symm_mem_boundary
            (TauCeti.Cube.mk_mem_prodBoundary (Or.inl rfl))
        rw [← hcg.fst_eq_snd hbd]
        change H (split (split.symm (1, z))) = x.val
        rw [split.apply_symm_apply, hH1]
      · apply Topology.InductiveLimitUnion.ext
        rw [hGLift_val]
        have hbd : split.symm (t, z) ∈ Cube.boundary (Fin (n + 2)) :=
          TauCeti.cubeSplitHomeomorph_symm_mem_boundary
            (TauCeti.Cube.mk_mem_prodBoundary (Or.inr hz))
        rw [← hcg.fst_eq_snd hbd]
        change H (split (split.symm (t, z))) = x.val
        rw [split.apply_symm_apply, hHb t z hz]
    rw [HomotopyGroup.one_def]
    exact Quotient.sound hG_hom

end Helpers

/-- The canonical inclusion `GL(∞) → GL_P(E)` is a weak homotopy equivalence for every `ℕ`-flag
`F` and normed perturbation class `P` on a Banach space `E`. -/
theorem isWeakHomotopyEquivalence_finiteGLInfIncl {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (P : NormedPerturbationClass 𝕜 E) (F : NatFlag 𝕜 E) :
    (F.finiteGLInfIncl P).IsWeakHomotopyEquivalence := by
  rw [ContinuousMap.isWeakHomotopyEquivalence_iff_joined]
  refine ⟨exists_joined_finiteGLInfIncl P F,
    fun _ _ h ↦ joined_of_joined_finiteGLInfIncl P F h,
    fun n x ↦ ⟨injective_homotopyGroup_finiteGLInfIncl P F n x,
      surjective_homotopyGroup_finiteGLInfIncl P F n x⟩⟩

end WeakHomotopyEquiv

section HomotopyDominationAndEquiv

/-- Every Fredholm group `GL_P(E)` on a Banach space `E : Type u` is homotopy dominated by a
Hausdorff space of CW type in universe `u`. -/
theorem exists_cwType_homotopyDomination_fredholmGroup {𝕜 : Type*} [RCLike 𝕜] {E : Type u}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (P : NormedPerturbationClass 𝕜 E) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : TauCeti.CWType Y)
      (φ : C(P.FredholmGroup, Y)) (ψ : C(Y, P.FredholmGroup)),
      (ψ.comp φ).Homotopic (ContinuousMap.id P.FredholmGroup) := by
  let eRes : RestrictScalars ℝ 𝕜 P.Carrier ≃ₜ P.Carrier :=
    { toEquiv := (RestrictScalars.addEquiv ℝ 𝕜 P.Carrier).toEquiv
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  let U : Set (RestrictScalars ℝ 𝕜 P.Carrier) := eRes ⁻¹' P.openUnitOffset
  have hU : IsOpen U := P.isOpen_openUnitOffset.preimage eRes.continuous
  let eU : P.openUnitOffset ≃ₜ U :=
    { toFun := fun x ↦ ⟨eRes.symm x.val, by simp [U]⟩
      invFun := fun y ↦ ⟨eRes y.val, y.property⟩
      left_inv := fun x ↦ Subtype.ext (eRes.apply_symm_apply x.val)
      right_inv := fun y ↦ Subtype.ext (eRes.symm_apply_apply y.val)
      continuous_toFun :=
        (eRes.symm.continuous.comp continuous_subtypeVal).subtype_mk fun x ↦ by simp [U]
      continuous_invFun :=
        (eRes.continuous.comp continuous_subtypeVal).subtype_mk fun y ↦ y.property }
  let eFG : P.FredholmGroup ≃ₜ U :=
    (NormedPerturbationClass.FredholmGroup.toOffsetHomeomorph P).trans eU
  obtain ⟨Y, hTop, hT2, hCW, φ₀, ψ₀, hdom₀⟩ :=
    @PaperLib.NormedSpace.exists_cwType_homotopyDomination_of_isOpen
      (RestrictScalars ℝ 𝕜 P.Carrier) _ (RestrictScalars.normedSpace ℝ 𝕜 P.Carrier) U hU
  let φ : C(P.FredholmGroup, Y) := φ₀.comp eFG.toContinuousMap
  let ψ : C(Y, P.FredholmGroup) := eFG.symm.toContinuousMap.comp ψ₀
  have hdom : (ψ.comp φ).Homotopic (ContinuousMap.id P.FredholmGroup) := by
    have hid : (eFG.symm.toContinuousMap.comp (ContinuousMap.id U)).comp eFG.toContinuousMap =
        ContinuousMap.id P.FredholmGroup := by
      ext x
      simp
    rw [← hid]
    change ((eFG.symm.toContinuousMap.comp ψ₀).comp (φ₀.comp eFG.toContinuousMap)).Homotopic _
    rw [ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc ψ₀]
    exact (ContinuousMap.Homotopic.refl _).comp (hdom₀.comp (ContinuousMap.Homotopic.refl _))
  exact ⟨Y, hTop, hT2, hCW, φ, ψ, hdom⟩

/-- **Palais–Švarc theorem for Fredholm groups:** for any normed perturbation class `P` and
`ℕ`-flag `F` on a Banach space `E` over `𝕜 ∈ {ℝ, ℂ}`, the canonical inclusion
`F.finiteGLInfIncl P : GL(∞) → GL_P(E)` is the forward map of a homotopy equivalence
`F.finiteGLInf P ≃ₕ P.FredholmGroup`. -/
theorem finiteGLInfIncl_homotopyEquiv_of_natFlag {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (P : NormedPerturbationClass 𝕜 E) (F : NatFlag 𝕜 E) :
    ∃ e : F.finiteGLInf P ≃ₕ P.FredholmGroup, e.toFun = F.finiteGLInfIncl P := by
  have _ : TauCeti.CWType (F.finiteGLInf P) := cwType_finiteGLInf P F
  have hweak : (F.finiteGLInfIncl P).IsWeakHomotopyEquivalence :=
    isWeakHomotopyEquivalence_finiteGLInfIncl P F
  obtain ⟨Y, _, _, _, φ, ψ, hdom⟩ := exists_cwType_homotopyDomination_fredholmGroup P
  exact PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.exists_homotopyEquiv_of_homotopyDomination
    hweak φ ψ hdom

end HomotopyDominationAndEquiv

section Witness

private theorem finiteGLInfIncl_homotopyEquiv_l2_real_witness :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let b : HilbertBasis ℕ ℝ E := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ E)
    let F : NatFlag ℝ E := hilbertBasisNatFlag b
    let P : NormedPerturbationClass ℝ E :=
      (compactBanachPerturbationClass ℝ E).toNormedPerturbationClass
    ¬ FiniteDimensional ℝ E ∧
      Nontrivial (F.finiteGLInf P) ∧
      (F.finiteGLInfIncl P).IsWeakHomotopyEquivalence ∧
      ∃ e : F.finiteGLInf P ≃ₕ P.FredholmGroup, e.toFun = F.finiteGLInfIncl P := by
  intro E b F P
  have hinf : ¬ FiniteDimensional ℝ E := F.not_finiteDimensional
  have hnt : Nontrivial (F.finiteGLInf P) := by
    let u : GL (Fin 1) ℝ := Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.mk0 2 two_ne_zero)
    let x₁ : F.finiteGLInf P :=
      Topology.InductiveLimitUnion.ofStep (glSteps F P) (1 : ℕ+)
        ((finiteGLSubgroupHomeomorphGL F P 0).symm u)
    let x₀ : F.finiteGLInf P :=
      Topology.InductiveLimitUnion.ofStep (glSteps F P) (1 : ℕ+) 1
    refine ⟨⟨x₁, x₀, fun h ↦ ?_⟩⟩
    have hval : ((finiteGLSubgroupHomeomorphGL F P 0).symm u : P.FredholmGroup) =
        ((1 : F.finiteGLSubgroup P ⟨1, Nat.succ_pos 0⟩) : P.FredholmGroup) :=
      (Topology.InductiveLimitUnion.ofStep_val (S := glSteps F P) (1 : ℕ+)
        ((finiteGLSubgroupHomeomorphGL F P 0).symm u)).symm.trans
        ((congrArg Topology.InductiveLimitUnion.val h).trans
          (Topology.InductiveLimitUnion.ofStep_val (S := glSteps F P) (1 : ℕ+) 1))
    have hsub : ((finiteGLSubgroupHomeomorphGL F P 0).symm u :
        F.finiteGLSubgroup P ⟨1, Nat.succ_pos 0⟩) = 1 := Subtype.ext hval
    have hu : u = 1 := by
      have := congrArg (finiteGLSubgroupHomeomorphGL F P 0) hsub
      simpa [map_one] using this
    have h00 := congrArg (fun g : GL (Fin 1) ℝ ↦ (g : Matrix (Fin 1) (Fin 1) ℝ) 0 0) hu
    simp [u] at h00
  exact ⟨hinf, hnt, isWeakHomotopyEquivalence_finiteGLInfIncl P F,
    finiteGLInfIncl_homotopyEquiv_of_natFlag P F⟩

end Witness

end PaperLib.ContinuousLinearMap.DeltaFlag
