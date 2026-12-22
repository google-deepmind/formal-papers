/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fredholm.BFredholmAtkinson
public import PaperLib.Analysis.Fredholm.BFredholmQuotient

import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Two-Sided B-Fredholm Equivalence and Berkani--Sarih Atkinson Theorem

Equivalence between two-sided B-Fredholm operators and simultaneous left and right B-Fredholm
operators, together with the Berkani--Sarih Atkinson-type theorem in
$\mathcal{B}(X)/\mathcal{F}(X)$ (Berkani--Sarih 2001; Hamdan--Berkani 2024):

* `ContinuousLinearMap.IsBFredholm.isLeftBFredholm`: every B-Fredholm operator is left
  B-Fredholm.
* `ContinuousLinearMap.IsBFredholm.isRightBFredholm`: every B-Fredholm operator is right
  B-Fredholm.
* `ContinuousLinearMap.isBFredholm_iff_isLeftBFredholm_and_isRightBFredholm`: $T$ is B-Fredholm
  if and only if $T$ is both left B-Fredholm and right B-Fredholm.
* `ContinuousLinearMap.isBFredholm_iff_isDrazinInvertible_finiteRankMk`: $T$ is B-Fredholm if and
  only if $\pi(T) \in \mathcal{B}(X)/\mathcal{F}(X)$ is Drazin invertible.

## Main declarations

* `ContinuousLinearMap.IsBFredholm.isLeftBFredholm`,
  `ContinuousLinearMap.IsBFredholm.isRightBFredholm`,
  `ContinuousLinearMap.isBFredholm_iff_isLeftBFredholm_and_isRightBFredholm`,
  `ContinuousLinearMap.isBFredholm_iff_isDrazinInvertible_finiteRankMk`.

## References

* Kai Yan, *On the spectral identities and fundamental properties of one-sided Drazin inverses
  in Banach algebras*, arXiv:2504.18995 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter GeneralizedInverse Module Submodule Topology

namespace ContinuousLinearMap

section TwoSidedBFredholmAtkinson

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

private lemma isLeftBFredholm_and_isRightBFredholm_of_isBFredholm {T : X →L[𝕜] X}
    (hB : T.IsBFredholm) : T.IsLeftBFredholm ∧ T.IsRightBFredholm := by
  rw [isBFredholm_iff] at hB
  rcases hB with ⟨n, hRn_closed, hTn_fred⟩
  have hRn_banach : CompleteSpace (T ^ n).range := hRn_closed.completeSpace_coe
  let Tn : (T ^ n).range →L[𝕜] (T ^ n).range := T.restrictRangePow n
  have hTn_upper : Tn.IsUpperSemiFredholm := hTn_fred.isUpperSemiFredholm
  have hTn_lower : Tn.HasClosedFiniteCoker := hTn_fred.isLowerSemiFredholm.hasClosedFiniteCoker
  have hKn_fin : FiniteDimensional 𝕜 (T.ker ⊓ (T ^ n).range : Submodule 𝕜 X) := by
    let ι : (T.ker ⊓ (T ^ n).range : Submodule 𝕜 X) →ₗ[𝕜] Tn.ker :=
      { toFun := fun x ↦ ⟨⟨x.val, x.property.2⟩, Subtype.ext x.property.1⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have : FiniteDimensional 𝕜 Tn.ker := hTn_upper.finite_ker
    exact FiniteDimensional.of_injective ι (fun a b h ↦ Subtype.ext (congrArg
        (fun z ↦ z.val.val) h))
  let f : ℕ → ℕ := fun r ↦ Module.finrank 𝕜 (T.ker ⊓ (T ^ (n + r)).range : Submodule 𝕜 X)
  have hf_anti : Antitone f := fun r₁ r₂ hr ↦ by
    have hle : T.ker ⊓ (T ^ (n + r₂)).range ≤ T.ker ⊓ (T ^ (n + r₁)).range :=
      inf_le_inf_left _ (range_pow_antitone T (by omega))
    have : FiniteDimensional 𝕜 (T.ker ⊓ (T ^ (n + r₁)).range : Submodule 𝕜 X) :=
      Submodule.finiteDimensional_of_le
        (inf_le_inf_left _ (range_pow_antitone T (Nat.le_add_right n r₁)))
    exact Submodule.finrank_mono hle
  obtain ⟨v₀, ⟨r₀, hr₀_eq⟩, hr₀_min⟩ :=
    WellFounded.has_min wellFounded_lt (Set.range f) ⟨f 0, 0, rfl⟩
  have hstab : n + r₀ ∈ T.stableIterationSet := by
    intro m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_assoc]
    have hle : T.ker ⊓ (T ^ (n + (r₀ + r))).range ≤ T.ker ⊓ (T ^ (n + r₀)).range :=
      inf_le_inf_left _ (range_pow_antitone T (by omega))
    have : FiniteDimensional 𝕜 (T.ker ⊓ (T ^ (n + r₀)).range : Submodule 𝕜 X) :=
      Submodule.finiteDimensional_of_le
        (inf_le_inf_left _ (range_pow_antitone T (Nat.le_add_right n r₀)))
    have hfin_eq : f (r₀ + r) = f r₀ :=
      le_antisymm (hf_anti (Nat.le_add_right r₀ r))
        (not_lt.mp fun hlt ↦ hr₀_min (f (r₀ + r)) ⟨r₀ + r, rfl⟩ (hr₀_eq ▸ hlt))
    exact (Submodule.eq_of_le_of_finrank_eq hle hfin_eq).symm
  have hne_set : T.stableIterationSet.Nonempty := ⟨n + r₀, hstab⟩
  have hdeg_ne_top : T.stableIterationDegree ≠ ⊤ := by
    classical
    rw [stableIterationDegree_eq_natFind hne_set]
    exact WithTop.coe_ne_top
  set d := T.stableIterationDegree.toNat
  have hd_eq : T.stableIterationDegree = d := (ENat.natCast_toNat hdeg_ne_top).symm
  have hd_set : d ∈ T.stableIterationSet := mem_stableIterationSet_of_stableIterationDegree_eq hd_eq
  set m := max n d
  have hnm : n ≤ m := le_max_left n d
  have hdm : d ≤ m := le_max_right n d
  have hfin_d : FiniteDimensional 𝕜 (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X) := by
    rw [hd_set m hdm]
    exact Submodule.finiteDimensional_of_le (inf_le_inf_left _ (range_pow_antitone T hnm))
  have hcompl_d_inf : (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X).ClosedComplemented :=
    Submodule.ClosedComplemented.of_finiteDimensional _
  have hTn_pow_upper : ∀ j : ℕ, (Tn ^ j).IsUpperSemiFredholm := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero]
      exact (ContinuousLinearEquiv.refl 𝕜 _).isFredholm.isUpperSemiFredholm
    | succ j ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def]
      exact hTn_upper.comp ih
  have hTn_pow_lower : ∀ j : ℕ, (Tn ^ j).HasClosedFiniteCoker := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero]
      exact (ContinuousLinearEquiv.refl 𝕜 _).isFredholm.isLowerSemiFredholm.hasClosedFiniteCoker
    | succ j ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def]
      exact hTn_lower.comp ih
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hnm
  have hj1_eq : n + (j + 1) = m + 1 := by omega
  have hTn_pow_coe : ∀ r : ℕ, ∀ y : (T ^ n).range,
      ((Tn ^ r) y : X) = (T ^ r) y.val := by
    intro r
    induction r with
    | zero => intro y; rfl
    | succ r ihr =>
      intro y
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      change T ((Tn ^ r) y : X) = (T ^ (r + 1)) y.val
      rw [ihr, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hRm_closed : IsClosed ((T ^ m).range : Set X) := by
    have himg : ((T ^ m).range : Set X) = Subtype.val '' ((Tn ^ j).range : Set (T ^ n).range) := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_image, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
      refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨y, ⟨z, hz⟩, hyx⟩ ↦ ?_⟩
      · refine ⟨⟨(T ^ m) u, ⟨(T ^ j) u, ?_⟩⟩, ?_, hu⟩
        · change (T ^ n) ((T ^ j) u) = (T ^ m) u
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_add, ← hj]
        · refine ⟨⟨(T ^ n) u, ⟨u, rfl⟩⟩, Subtype.ext ?_⟩
          rw [hTn_pow_coe]
          change (T ^ j) ((T ^ n) u) = (T ^ m) u
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_add,
            show j + n = m by omega]
      · rcases z.property with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        rw [← hyx, ← hz, hTn_pow_coe, ← hu]
        change (T ^ m) u = (T ^ j) ((T ^ n) u)
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_add,
          show j + n = m by omega]
    rw [himg]
    exact hRn_closed.isClosedEmbedding_subtypeVal.isClosedMap _ (hTn_pow_upper j).isClosed_range
  have hRm1_closed : IsClosed ((T ^ (m + 1)).range : Set X) := by
    have himg : ((T ^ (m + 1)).range : Set X) =
        Subtype.val '' ((Tn ^ (j + 1)).range : Set (T ^ n).range) := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_image, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
      refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨y, ⟨z, hz⟩, hyx⟩ ↦ ?_⟩
      · refine ⟨⟨(T ^ (m + 1)) u, ⟨(T ^ (j + 1)) u, ?_⟩⟩, ?_, hu⟩
        · change (T ^ n) ((T ^ (j + 1)) u) = (T ^ (m + 1)) u
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_add, hj1_eq]
        · refine ⟨⟨(T ^ n) u, ⟨u, rfl⟩⟩, Subtype.ext ?_⟩
          rw [hTn_pow_coe]
          change (T ^ (j + 1)) ((T ^ n) u) = (T ^ (m + 1)) u
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_add,
            show j + 1 + n = m + 1 by omega]
      · rcases z.property with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        rw [← hyx, ← hz, hTn_pow_coe, ← hu]
        change (T ^ (m + 1)) u = (T ^ (j + 1)) ((T ^ n) u)
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_add,
          show j + 1 + n = m + 1 by omega]
    rw [himg]
    exact hRn_closed.isClosedEmbedding_subtypeVal.isClosedMap _
      (hTn_pow_upper (j + 1)).isClosed_range
  let Rm : Submodule 𝕜 X := (T ^ m).range
  let Rm1 : Submodule 𝕜 Rm := Submodule.comap Rm.subtype (T ^ (m + 1)).range
  have hRm1_closed_sub : IsClosed (Rm1 : Set Rm) := hRm1_closed.preimage continuous_subtypeVal
  have hRm1_cofg : Rm1.CoFG := by
    let ι : Rm →ₗ[𝕜] (T ^ n).range :=
      { toFun := fun y ↦ ⟨y.val, range_pow_antitone T hnm y.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let φ : Rm →ₗ[𝕜] ((T ^ n).range ⧸ (Tn ^ (j + 1)).range) :=
      ((Tn ^ (j + 1)).range.mkQ).comp ι
    have hker_φ : LinearMap.ker φ = Rm1 := by
      ext y
      simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
        ι, LinearMap.coe_mk, AddHom.coe_mk, Rm1, Submodule.mem_comap, Submodule.coe_subtype]
      refine ⟨?_, ?_⟩
      · rintro ⟨z, hz⟩
        rcases z.property with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        have hz_val : ((Tn ^ (j + 1)) z : X) = y.val := congrArg Subtype.val hz
        rw [hTn_pow_coe, ← hu] at hz_val
        change (T ^ (j + 1)) ((T ^ n) u) = y.val at hz_val
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
          ← pow_add, show j + 1 + n = m + 1 by omega] at hz_val
        exact hz_val
      · rintro ⟨u, hu⟩
        refine ⟨⟨(T ^ n) u, ⟨u, rfl⟩⟩, Subtype.ext ?_⟩
        rw [hTn_pow_coe, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
          ← pow_add, show j + 1 + n = m + 1 by omega]
        exact hu
    let q_map : (Rm ⧸ Rm1) →ₗ[𝕜] ((T ^ n).range ⧸ (Tn ^ (j + 1)).range) :=
      Submodule.liftQ Rm1 φ (le_of_eq hker_φ.symm)
    have hq_inj : Function.Injective q_map := by
      rw [← LinearMap.ker_eq_bot]
      exact Submodule.ker_liftQ_eq_bot Rm1 φ (le_of_eq hker_φ.symm) hker_φ.le
    have : FiniteDimensional 𝕜 ((T ^ n).range ⧸ (Tn ^ (j + 1)).range) :=
      (hTn_pow_lower (j + 1)).finite_coker
    exact FiniteDimensional.of_injective q_map hq_inj
  let Φ : X →L[𝕜] Rm := (T ^ m).codRestrict Rm (fun x ↦ ⟨x, rfl⟩)
  let M_m : Submodule 𝕜 X := T.range ⊔ (T ^ m).ker
  have hcomap_Φ : Submodule.comap (Φ : X →ₗ[𝕜] Rm) Rm1 = M_m := by
    ext x
    simp only [Submodule.mem_comap, ContinuousLinearMap.coe_coe, Rm1, Submodule.coe_subtype,
      LinearMap.mem_range, M_m, Submodule.mem_sup, LinearMap.mem_ker]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu⟩
      refine ⟨T u, ⟨u, rfl⟩, x - T u, ?_, add_sub_cancel _ _⟩
      change (T ^ m) (x - T u) = 0
      have hTmu : (T ^ m) (T u) = (T ^ (m + 1)) u := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ]
      rw [map_sub, hTmu]
      change (Φ x).val - (T ^ (m + 1)) u = 0
      rw [hu, sub_self]
    · rintro ⟨_, ⟨u, rfl⟩, z, hz, rfl⟩
      refine ⟨u, ?_⟩
      change (T ^ (m + 1)) u = (T ^ m) (T u + z)
      rw [map_add, show (T ^ m) z = 0 from hz, add_zero, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.mul_def, ← pow_succ]
  have hMm_closed : IsClosed (M_m : Set X) := by
    have hpre : (M_m : Set X) = Φ ⁻¹' (Rm1 : Set Rm) := by
      ext x
      change x ∈ M_m ↔ x ∈ Submodule.comap (Φ : X →ₗ[𝕜] Rm) Rm1
      rw [hcomap_Φ]
    rw [hpre]
    exact hRm1_closed_sub.preimage Φ.continuous
  have hMm_cofg : M_m.CoFG := by
    let ψ : X →ₗ[𝕜] (Rm ⧸ Rm1) := Rm1.mkQ.comp (Φ : X →ₗ[𝕜] Rm)
    have hker_ψ : LinearMap.ker ψ = M_m := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ, hcomap_Φ]
    let e : (X ⧸ M_m) →ₗ[𝕜] (Rm ⧸ Rm1) := Submodule.liftQ M_m ψ (le_of_eq hker_ψ.symm)
    have he_inj : Function.Injective e := by
      rw [← LinearMap.ker_eq_bot]
      exact Submodule.ker_liftQ_eq_bot M_m ψ (le_of_eq hker_ψ.symm) hker_ψ.le
    have : FiniteDimensional 𝕜 (Rm ⧸ Rm1) := hRm1_cofg
    exact FiniteDimensional.of_injective e he_inj
  have hMd_eq : T.range ⊔ (T ^ d).ker = M_m :=
    (range_sup_ker_pow_eq_of_mem_stableIterationSet hd_set hdm).symm
  have hMd_closed : IsClosed ((T.range ⊔ (T ^ d).ker : Submodule 𝕜 X) : Set X) :=
    hMd_eq ▸ hMm_closed
  have hMd_cofg : (T.range ⊔ (T ^ d).ker).CoFG := hMd_eq ▸ hMm_cofg
  have hMd_compl : (T.range ⊔ (T ^ d).ker).ClosedComplemented := by
    obtain ⟨W, hMW⟩ := (T.range ⊔ (T ^ d).ker).exists_isCompl
    have : FiniteDimensional 𝕜 (X ⧸ (T.range ⊔ (T ^ d).ker)) := hMd_cofg
    have : FiniteDimensional 𝕜 W :=
      (Submodule.quotientEquivOfIsCompl _ W hMW).finiteDimensional
    exact (hMW.isTopCompl_of_isClosed hMd_closed W.isClosed_of_finiteDimensional).closedComplemented
  exact ⟨(isLeftBFredholm_iff T).mpr ⟨d, hd_eq, hfin_d, hMd_compl⟩,
    (isRightBFredholm_iff T).mpr ⟨d, hd_eq, hMd_closed, hMd_cofg, hcompl_d_inf⟩⟩

/-- Every B-Fredholm operator on a Banach space is left B-Fredholm. -/
theorem IsBFredholm.isLeftBFredholm {T : X →L[𝕜] X} (hB : T.IsBFredholm) :
    T.IsLeftBFredholm :=
  (isLeftBFredholm_and_isRightBFredholm_of_isBFredholm hB).1

/-- Every B-Fredholm operator on a Banach space is right B-Fredholm. -/
theorem IsBFredholm.isRightBFredholm {T : X →L[𝕜] X} (hB : T.IsBFredholm) :
    T.IsRightBFredholm :=
  (isLeftBFredholm_and_isRightBFredholm_of_isBFredholm hB).2

private lemma isBFredholm_of_isLeftBFredholm_and_isRightBFredholm {T : X →L[𝕜] X}
    (hL : T.IsLeftBFredholm) (hR : T.IsRightBFredholm) : T.IsBFredholm := by
  rw [isLeftBFredholm_iff] at hL
  rw [isRightBFredholm_iff] at hR
  rcases hL with ⟨d, hd_eq, hfin, hcompl⟩
  rcases hR with ⟨d', hd'_eq, _, hcofg_R, _⟩
  have hdd' : d = d' := WithTop.coe_injective (hd_eq.symm.trans hd'_eq)
  subst hdd'
  have hd_set : d ∈ T.stableIterationSet := mem_stableIterationSet_of_stableIterationDegree_eq hd_eq
  have hRd_closed : IsClosed ((T ^ d).range : Set X) :=
    isClosed_range_pow_of_leftBFredholm d T hd_set hfin hcompl
  have hd1_set : d + 1 ∈ T.stableIterationSet := stableIterationSet_upward hd_set (Nat.le_succ d)
  have hsup1 : T.range ⊔ (T ^ (d + 1)).ker = T.range ⊔ (T ^ d).ker :=
    range_sup_ker_pow_eq_of_mem_stableIterationSet hd_set (Nat.le_succ d)
  have hinf1 : T.ker ⊓ (T ^ (d + 1)).range = T.ker ⊓ (T ^ d).range :=
    (hd_set (d + 1) (Nat.le_succ d)).symm
  have hRd1_closed : IsClosed ((T ^ (d + 1)).range : Set X) :=
    isClosed_range_pow_of_leftBFredholm (d + 1) T hd1_set (hinf1 ▸ hfin) (hsup1 ▸ hcompl)
  have hRd_banach : CompleteSpace (T ^ d).range := hRd_closed.completeSpace_coe
  let Td : (T ^ d).range →L[𝕜] (T ^ d).range := T.restrictRangePow d
  have hTd_range_eq :
      (Td.range : Set (T ^ d).range) = Subtype.val ⁻¹' ((T ^ (d + 1)).range : Set X) := by
    ext y
    simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      Set.mem_preimage]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz⟩
      rcases z.property with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      have hz_val : (Td z : X) = y.val := congrArg Subtype.val hz
      rw [coe_restrictRangePow_apply, ← hu] at hz_val
      change T ((T ^ d) u) = y.val at hz_val
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ'] at hz_val
      exact hz_val
    · rintro ⟨u, hu⟩
      refine ⟨⟨(T ^ d) u, ⟨u, rfl⟩⟩, Subtype.ext ?_⟩
      rw [coe_restrictRangePow_apply]
      change T ((T ^ d) u) = y.val
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']
      exact hu
  have hTd_closed : IsClosed (Td.range : Set (T ^ d).range) :=
    hTd_range_eq ▸ hRd1_closed.preimage continuous_subtypeVal
  have hTd_ker_fin : FiniteDimensional 𝕜 Td.ker := by
    let ι : Td.ker →ₗ[𝕜] (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X) :=
      { toFun := fun y ↦ ⟨y.val.val, congrArg Subtype.val y.property, y.val.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact FiniteDimensional.of_injective ι
      (fun a b h ↦ Subtype.ext (Subtype.ext
        (congrArg (fun z : (T.ker ⊓ (T ^ d).range : Submodule 𝕜 X) ↦ (z : X)) h)))
  have hTd_upper : Td.IsUpperSemiFredholm :=
    (ContinuousLinearMap.isUpperSemiFredholm_iff_isClosed_range_and_finite_ker Td).mpr
      ⟨hTd_closed, hTd_ker_fin⟩
  have hTd_cofg : Td.range.CoFG := by
    let Φ : X →ₗ[𝕜] ((T ^ d).range ⧸ Td.range) :=
      Td.range.mkQ.comp ((T ^ d).codRestrict (T ^ d).range (fun x ↦ ⟨x, rfl⟩) :
        X →ₗ[𝕜] (T ^ d).range)
    have hΦ_surj : Function.Surjective Φ := by
      intro q
      obtain ⟨⟨_, u, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective (R := 𝕜) Td.range q
      exact ⟨u, rfl⟩
    have hker_Φ : T.range ⊔ (T ^ d).ker ≤ LinearMap.ker Φ := by
      rintro x hx
      rcases Submodule.mem_sup.mp hx with ⟨_, ⟨u, rfl⟩, z, hz, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      refine ⟨⟨(T ^ d) u, ⟨u, rfl⟩⟩, Subtype.ext ?_⟩
      change T ((T ^ d) u) = (T ^ d) (T u + z)
      rw [map_add, show (T ^ d) z = 0 from hz, add_zero, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.mul_def, ← pow_succ', pow_succ, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply]
    let ψ : (X ⧸ (T.range ⊔ (T ^ d).ker)) →ₗ[𝕜] ((T ^ d).range ⧸ Td.range) :=
      Submodule.liftQ _ Φ hker_Φ
    have hψ_surj : Function.Surjective ψ := fun q ↦
      let ⟨x, hx⟩ := hΦ_surj q
      ⟨Submodule.Quotient.mk x, hx⟩
    have : FiniteDimensional 𝕜 (X ⧸ (T.range ⊔ (T ^ d).ker)) := hcofg_R
    exact Module.Finite.of_surjective ψ hψ_surj
  have hTd_lower : Td.HasClosedFiniteCoker :=
    (ContinuousLinearMap.hasClosedFiniteCoker_iff_cofg_range Td).mpr hTd_cofg
  exact (isBFredholm_iff T).mpr
    ⟨d, hRd_closed,
      (ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker Td).mpr
        ⟨hTd_upper, hTd_lower⟩⟩

/-- A bounded linear operator on a Banach space is B-Fredholm if and only if it is both left
B-Fredholm and right B-Fredholm. -/
theorem isBFredholm_iff_isLeftBFredholm_and_isRightBFredholm (T : X →L[𝕜] X) :
    T.IsBFredholm ↔ T.IsLeftBFredholm ∧ T.IsRightBFredholm :=
  ⟨fun hB ↦ ⟨hB.isLeftBFredholm, hB.isRightBFredholm⟩,
    fun ⟨hL, hR⟩ ↦ isBFredholm_of_isLeftBFredholm_and_isRightBFredholm hL hR⟩

/-- Berkani--Sarih Atkinson-type theorem for B-Fredholm operators: a bounded linear operator
$T \in \mathcal{B}(X)$ on a Banach space $X$ is B-Fredholm if and only if its image $\pi(T)$ in
$\mathcal{B}(X)/\mathcal{F}(X)$ is Drazin invertible. -/
theorem isBFredholm_iff_isDrazinInvertible_finiteRankMk
    (T : X →L[𝕜] X) :
    T.IsBFredholm ↔ IsDrazinInvertible (finiteRankMk 𝕜 X T) := by
  rw [isBFredholm_iff_isLeftBFredholm_and_isRightBFredholm,
    isLeftBFredholm_iff_isLeftDrazinInvertible_finiteRankMk,
    isRightBFredholm_iff_isRightDrazinInvertible_finiteRankMk,
    isLeftDrazinInvertible_and_isRightDrazinInvertible_iff]

end TwoSidedBFredholmAtkinson

end ContinuousLinearMap

end
