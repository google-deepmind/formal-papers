module

public import PaperLib.Analysis.VonNeumannAlgebra.NormalTraceTomita
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.Analysis.LocallyConvex.WeakOperatorTopology

/-!
# Weights, Subadditive Weights, and Monotone Net Convergence on Von Neumann Algebras

This module develops Vigier's monotone net convergence theorem and the general theory of weights and
subadditive weights on concrete von Neumann algebras `M : VonNeumannAlgebra H`:
* `VonNeumannAlgebra.exists_isLUB_of_directedOn_of_bddAbove`,
  `VonNeumannAlgebra.tendsto_sot_of_isLUB_directedOn`, and
  `VonNeumannAlgebra.tendsto_ultraweak_of_isLUB_directedOn`: every nonempty upward-directed,
  order-bounded family of self-adjoint operators in `M` admits a least upper bound in `M` and
  converges to it in both the strong operator topology and the ultraweak ($\sigma$-weak) topology.
* `VonNeumannAlgebra.IsSubadditiveWeight`, `VonNeumannAlgebra.IsWeight`,
  `VonNeumannAlgebra.PreservesDirectedSuprema`, and
  `VonNeumannAlgebra.IsSigmaWeaklyLowerSemicontinuous`: subadditive weights, additive weights,
  directed-supremum preservation, and $\sigma$-weak lower semi-continuity on `M₊`, with full `_def`,
  `_iff`, sublevel-closedness, and net-convergence APIs.
* `IsSubadditiveWeight.preservesDirectedSuprema_of_isSigmaWeaklyLowerSemicontinuous`:
  every $\sigma$-weakly lower semi-continuous subadditive weight on `M` preserves directed suprema.
* `LinearIsometryEquiv.conjVonNeumannAlgebra`, `LinearIsometryEquiv.conjOrderIso`,
  `LinearIsometryEquiv.conjUltraweakHomeomorph`, and
  `VonNeumannAlgebra.exists_linearIsometryEquiv_lp_two_of_separable_infiniteDimensional`: unitary
  conjugation of concrete von Neumann algebras, preservation of weights and order/ultraweak
  properties, and canonical identification of any separable infinite-dimensional complex Hilbert
  space with $\ell^2(\mathbb{N}, \mathbb{C})$.
* `VonNeumannAlgebra.vectorWeight` and concrete positive/negative witnesses.

## Main declarations

* `VonNeumannAlgebra.exists_isLUB_of_directedOn_of_bddAbove`
* `VonNeumannAlgebra.tendsto_sot_of_isLUB_directedOn`
* `VonNeumannAlgebra.tendsto_ultraweak_of_isLUB_directedOn`
* `VonNeumannAlgebra.IsSubadditiveWeight`
* `VonNeumannAlgebra.IsWeight`
* `VonNeumannAlgebra.PreservesDirectedSuprema`
* `VonNeumannAlgebra.IsSigmaWeaklyLowerSemicontinuous`
* `IsSubadditiveWeight.preservesDirectedSuprema_of_isSigmaWeaklyLowerSemicontinuous`
* `LinearIsometryEquiv.conjVonNeumannAlgebra`
* `LinearIsometryEquiv.conjOrderIso`
* `LinearIsometryEquiv.conjUltraweakHomeomorph`
* `VonNeumannAlgebra.preservesDirectedSuprema_conjWeight_iff`
* `VonNeumannAlgebra.exists_linearIsometryEquiv_lp_two_of_separable_infiniteDimensional`
* `VonNeumannAlgebra.vectorWeight`

## References

* Ikhan Choi, Sunghyeon Jo, *A counterexample to Haagerup's problem on subadditive weights*,
  arXiv:2608.23896 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology TauCeti
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal

namespace VonNeumannAlgebra

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isSelfAdjoint_coe_iff {M : VonNeumannAlgebra H} {x : M} :
    IsSelfAdjoint (x : H →L[ℂ] H) ↔ IsSelfAdjoint x :=
  ⟨fun h ↦ Subtype.ext h.star_eq, fun h ↦ congrArg Subtype.val h.star_eq⟩

private lemma le_iff_re_inner_le_of_isSelfAdjoint {a b : H →L[ℂ] H}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    a ≤ b ↔ ∀ ξ : H, (⟪ξ, a ξ⟫_ℂ).re ≤ (⟪ξ, b ξ⟫_ℂ).re := by
  rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨fun h ξ ↦ ?_, fun h ↦ ?_⟩
  · have h0 := h.re_inner_nonneg_right ξ
    rw [RCLike.re_to_complex, sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg] at h0
    exact h0
  · rw [ContinuousLinearMap.isPositive_def']
    refine ⟨hb.sub ha, fun ξ ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, ← Complex.conj_re,
      inner_conj_symm, sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg]
    exact h ξ

private lemma isSelfAdjoint_of_le_of_isSelfAdjoint {M : VonNeumannAlgebra H} {a b : M}
    (ha : IsSelfAdjoint a) (hab : a ≤ b) : IsSelfAdjoint b := by
  have hpos : (0 : H →L[ℂ] H) ≤ (b - a : M) := Subtype.coe_le_coe.mpr (sub_nonneg.mpr hab)
  have hsa : IsSelfAdjoint ((b - a : M) : H →L[ℂ] H) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos).isSelfAdjoint
  have hb : (b : H →L[ℂ] H) = (a : H →L[ℂ] H) + ((b - a : M) : H →L[ℂ] H) := by
    simp
  exact isSelfAdjoint_coe_iff.mp (hb ▸ (isSelfAdjoint_coe_iff.mpr ha).add hsa)

private lemma re_inner_le_of_le {M : VonNeumannAlgebra H} {a b : M} (hab : a ≤ b) (ξ : H) :
    (⟪ξ, (a : H →L[ℂ] H) ξ⟫_ℂ).re ≤ (⟪ξ, (b : H →L[ℂ] H) ξ⟫_ℂ).re := by
  have h0 : (0 : H →L[ℂ] H) ≤ ((b - a : M) : H →L[ℂ] H) :=
    Subtype.coe_le_coe.mpr (sub_nonneg.mpr hab)
  have hre := (ContinuousLinearMap.nonneg_iff_isPositive.mp h0).re_inner_nonneg_right ξ
  rw [RCLike.re_to_complex, AddSubgroupClass.coe_sub, sub_apply, inner_sub_right,
    Complex.sub_re, sub_nonneg] at hre
  exact hre

private lemma isClosed_image_ofCLM_selfAdjoint' :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' (selfAdjoint (H →L[ℂ] H) : Set (H →L[ℂ] H))) := by
  convert isClosed_eq (X := H →WOT[ℂ] H) continuous_star continuous_id using 1
  ext A
  obtain ⟨x, rfl⟩ := ContinuousLinearMapWOT.ofCLM_surjective A
  rw [ContinuousLinearMapWOT.ofCLM_injective.mem_set_image]
  exact ContinuousLinearMapWOT.ofCLM_injective.eq_iff.symm

private lemma opNorm_sub_sq_le_of_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) (ξ : H) :
    ‖A ξ‖ ^ 2 ≤ ‖A‖ * (⟪ξ, A ξ⟫_ℂ).re := by
  set R : H →L[ℂ] H := CFC.sqrt A
  have hRsa : IsSelfAdjoint R := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hRR : R ∘L R = A := CFC.sqrt_mul_sqrt_self A hA
  have hRnorm : ‖R‖ ^ 2 = ‖A‖ := by
    have hmul : R * R = A := hRR
    have hc : ‖star R * R‖ = ‖R‖ * ‖R‖ := CStarRing.norm_star_mul_self
    rw [hRsa.star_eq, hmul, ← sq] at hc
    exact hc.symm
  have hinner : ‖R ξ‖ ^ 2 = (⟪ξ, A ξ⟫_ℂ).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, hRsa.star_eq, ← ContinuousLinearMap.comp_apply, hRR]
    rfl
  calc ‖A ξ‖ ^ 2 = ‖R (R ξ)‖ ^ 2 := by rw [← ContinuousLinearMap.comp_apply, hRR]
    _ ≤ (‖R‖ * ‖R ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm _) 2
    _ = ‖R‖ ^ 2 * ‖R ξ‖ ^ 2 := by ring
    _ = ‖A‖ * (⟪ξ, A ξ⟫_ℂ).re := by rw [hRnorm, hinner]

end Helpers

/-! ### Vigier's Monotone Net Convergence Theorem -/

section Vigier

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_isLUB_and_wotCluster_of_directedOn {M : VonNeumannAlgebra H} {S : Set M}
    (hne : S.Nonempty) (hsa : ∀ s ∈ S, IsSelfAdjoint s)
    (hdir : DirectedOn (· ≤ ·) S) (hbdd : BddAbove S) :
    ∃ x : M, IsLUB S x ∧ IsSelfAdjoint x ∧
      ∀ ξ : H, (⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ).re =
        ⨆ s : ↥(S ∩ Set.Ici hne.some), (⟪ξ, (s.val : H →L[ℂ] H) ξ⟫_ℂ).re := by
  let s₀ : M := hne.some
  have hs₀ : s₀ ∈ S := hne.some_mem
  obtain ⟨u, hu⟩ := hbdd
  let S' : Set M := S ∩ Set.Ici s₀
  have hs₀' : s₀ ∈ S' := ⟨hs₀, le_refl s₀⟩
  have : Nonempty ↥S' := ⟨⟨s₀, hs₀'⟩⟩
  have : IsDirected ↥S' (· ≤ ·) := ⟨fun a b ↦ by
    obtain ⟨c, hcS, hac, hbc⟩ := hdir a.val a.property.1 b.val b.property.1
    exact ⟨⟨c, hcS, a.property.2.trans hac⟩, hac, hbc⟩⟩
  let C : ℝ := ‖(s₀ : H →L[ℂ] H)‖ + ‖((u - s₀ : M) : H →L[ℂ] H)‖
  have hnorm_le : ∀ s : ↥S', ‖(s.val : H →L[ℂ] H)‖ ≤ C := fun s ↦ by
    have hs₀_le : s₀ ≤ s.val := s.property.2
    have hsub_nonneg : (0 : H →L[ℂ] H) ≤ ((s.val - s₀ : M) : H →L[ℂ] H) :=
      Subtype.coe_le_coe.mpr (sub_nonneg.mpr hs₀_le)
    have hsub_le : ((s.val - s₀ : M) : H →L[ℂ] H) ≤ ((u - s₀ : M) : H →L[ℂ] H) :=
      Subtype.coe_le_coe.mpr (sub_le_sub_right (hu s.property.1) s₀)
    have hnb := CStarAlgebra.norm_le_norm_of_le_of_nonneg hsub_le hsub_nonneg
    calc ‖(s.val : H →L[ℂ] H)‖
        = ‖(s₀ : H →L[ℂ] H) + ((s.val - s₀ : M) : H →L[ℂ] H)‖ := by simp
      _ ≤ ‖(s₀ : H →L[ℂ] H)‖ + ‖((s.val - s₀ : M) : H →L[ℂ] H)‖ := norm_add_le _ _
      _ ≤ C := add_le_add_right hnb _
  let fWOT : ↥S' → H →WOT[ℂ] H := fun s ↦ ContinuousLinearMapWOT.ofCLM (s.val : H →L[ℂ] H)
  let F : Filter (H →WOT[ℂ] H) := Filter.map fWOT Filter.atTop
  have : F.NeBot := Filter.map_neBot
  have hK_compact : IsCompact
      (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) C) :=
    ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall 0 C
  have hF_le : F ≤ 𝓟 (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) C) :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall fun s ↦
      ⟨(s.val : H →L[ℂ] H), mem_closedBall_zero_iff.mpr (hnorm_le s), rfl⟩))
  obtain ⟨Twot, ⟨T, _, rfl⟩, hcluster⟩ := hK_compact.exists_clusterPt hF_le
  have hT_sa : IsSelfAdjoint T := by
    let Ssa : Set (H →WOT[ℂ] H) :=
      ContinuousLinearMapWOT.ofCLM '' (selfAdjoint (H →L[ℂ] H) : Set (H →L[ℂ] H))
    have hF_sa : F ≤ 𝓟 Ssa :=
      Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall fun s ↦
        ⟨(s.val : H →L[ℂ] H), isSelfAdjoint_coe_iff.mpr (hsa s.val s.property.1), rfl⟩))
    have hmem_cl : ContinuousLinearMapWOT.ofCLM T ∈ closure Ssa :=
      mem_closure_iff_clusterPt.mpr (hcluster.mono hF_sa)
    have hmem_sa : ContinuousLinearMapWOT.ofCLM T ∈ Ssa := by
      rwa [isClosed_image_ofCLM_selfAdjoint'.closure_eq] at hmem_cl
    obtain ⟨T', hT'sa, hT'eq⟩ := hmem_sa
    exact (ContinuousLinearMapWOT.ofCLM_injective hT'eq) ▸ hT'sa
  have hT_mem : T ∈ M := by
    rw [← SetLike.mem_coe, ← M.centralizer_centralizer, Set.mem_centralizer_iff]
    intro z hz
    ext ξ
    refine ext_inner_left ℂ fun η ↦ ?_
    let Φ : (H →WOT[ℂ] H) → ℂ := fun A ↦ ⟪η, z (A.toCLM ξ)⟫_ℂ - ⟪η, A.toCLM (z ξ)⟫_ℂ
    have hΦ_cont : Continuous Φ := by
      have hid : Continuous (fun A : H →WOT[ℂ] H ↦ A) := continuous_id
      have h1 : Continuous fun A : H →WOT[ℂ] H ↦ ⟪η, z (A.toCLM ξ)⟫_ℂ := by
        have hrew : (fun A : H →WOT[ℂ] H ↦ ⟪η, z (A.toCLM ξ)⟫_ℂ) =
            fun A : H →WOT[ℂ] H ↦ ⟪z.adjoint η, A.toCLM ξ⟫_ℂ := by
          ext A
          exact (ContinuousLinearMap.adjoint_inner_left z (A.toCLM ξ) η).symm
        rw [hrew]
        exact ContinuousLinearMapWOT.continuous_inner_apply hid ξ (z.adjoint η)
      have h2 : Continuous fun A : H →WOT[ℂ] H ↦ ⟪η, A.toCLM (z ξ)⟫_ℂ :=
        ContinuousLinearMapWOT.continuous_inner_apply hid (z ξ) η
      exact h1.sub h2
    have hΦ_zero : ∀ s : ↥S', Φ (fWOT s) = 0 := fun s ↦ by
      have hcomm : z * (s.val : H →L[ℂ] H) = (s.val : H →L[ℂ] H) * z :=
        (Set.mem_centralizer_iff.mp hz (s.val : H →L[ℂ] H) s.val.property).symm
      have hcomp : z ((s.val : H →L[ℂ] H) ξ) = (s.val : H →L[ℂ] H) (z ξ) :=
        DFunLike.congr_fun hcomm ξ
      change ⟪η, z ((s.val : H →L[ℂ] H) ξ)⟫_ℂ - ⟪η, (s.val : H →L[ℂ] H) (z ξ)⟫_ℂ = 0
      rw [hcomp, sub_self]
    have htend0 : Tendsto Φ F (𝓝 (0 : ℂ)) := by
      have hfun : Φ ∘ fWOT = fun _ : ↥S' ↦ (0 : ℂ) := funext hΦ_zero
      change Tendsto (Φ ∘ fWOT) atTop (𝓝 (0 : ℂ))
      rw [hfun]
      exact tendsto_const_nhds
    have hcl0 : ClusterPt (Φ (ContinuousLinearMapWOT.ofCLM T)) (𝓝 (0 : ℂ)) :=
      hcluster.map hΦ_cont.continuousAt htend0
    have heq0 : Φ (ContinuousLinearMapWOT.ofCLM T) = 0 := eq_of_nhds_neBot hcl0
    simpa [Φ, sub_eq_zero] using heq0
  let x : M := ⟨T, hT_mem⟩
  have hx_sa : IsSelfAdjoint x := by
    rw [← isSelfAdjoint_coe_iff]
    exact hT_sa
  have hre_eq : ∀ ξ : H, (⟪ξ, T ξ⟫_ℂ).re =
      ⨆ s : ↥S', (⟪ξ, (s.val : H →L[ℂ] H) ξ⟫_ℂ).re := fun ξ ↦ by
    let g : ↥S' → ℝ := fun s ↦ (⟪ξ, (s.val : H →L[ℂ] H) ξ⟫_ℂ).re
    have hg_mono : Monotone g := fun s₁ s₂ hs₁₂ ↦ re_inner_le_of_le hs₁₂ ξ
    have hg_bdd : BddAbove (Set.range g) := by
      refine ⟨(⟪ξ, (u : H →L[ℂ] H) ξ⟫_ℂ).re, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact re_inner_le_of_le (hu s.property.1) ξ
    have hg_tend : Tendsto g atTop (𝓝 (⨆ s : ↥S', g s)) := tendsto_atTop_ciSup hg_mono hg_bdd
    let Ψ : (H →WOT[ℂ] H) → ℝ := fun A ↦ (⟪ξ, A.toCLM ξ⟫_ℂ).re
    have hid : Continuous (fun A : H →WOT[ℂ] H ↦ A) := continuous_id
    have hΨ_cont : Continuous Ψ :=
      Complex.continuous_re.comp (ContinuousLinearMapWOT.continuous_inner_apply hid ξ ξ)
    have hcl_Ψ : ClusterPt (Ψ (ContinuousLinearMapWOT.ofCLM T)) (𝓝 (⨆ s : ↥S', g s)) :=
      hcluster.map hΨ_cont.continuousAt hg_tend
    exact eq_of_nhds_neBot hcl_Ψ
  have hx_lub : IsLUB S x := by
    refine ⟨fun s hs ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨t, htS, hst, hs₀t⟩ := hdir s hs s₀ hs₀
      let t' : ↥S' := ⟨t, htS, hs₀t⟩
      have htx : t ≤ x := by
        rw [← Subtype.coe_le_coe, le_iff_re_inner_le_of_isSelfAdjoint
          (isSelfAdjoint_coe_iff.mpr (hsa t htS)) hT_sa]
        intro ξ
        rw [hre_eq ξ]
        have hg_bdd : BddAbove (Set.range fun r : ↥S' ↦ (⟪ξ, (r.val : H →L[ℂ] H) ξ⟫_ℂ).re) := by
          refine ⟨(⟪ξ, (u : H →L[ℂ] H) ξ⟫_ℂ).re, ?_⟩
          rintro _ ⟨r, rfl⟩
          exact re_inner_le_of_le (hu r.property.1) ξ
        exact le_ciSup hg_bdd t'
      exact hst.trans htx
    · have hb_sa : IsSelfAdjoint b := isSelfAdjoint_of_le_of_isSelfAdjoint (hsa s₀ hs₀) (hb hs₀)
      rw [← Subtype.coe_le_coe, le_iff_re_inner_le_of_isSelfAdjoint hT_sa
        (isSelfAdjoint_coe_iff.mpr hb_sa)]
      intro ξ
      rw [hre_eq ξ]
      exact ciSup_le fun s ↦ re_inner_le_of_le (hb s.property.1) ξ
  exact ⟨x, hx_lub, hx_sa, hre_eq⟩

/-- **Vigier's Theorem (existence of directed suprema)**: every nonempty upward-directed,
order-bounded subset `S` of self-adjoint operators in a concrete von Neumann algebra `M` has a
least upper bound `x ∈ M`, which is itself self-adjoint. -/
theorem exists_isLUB_of_directedOn_of_bddAbove {M : VonNeumannAlgebra H} {S : Set M}
    (hne : S.Nonempty) (hsa : ∀ s ∈ S, IsSelfAdjoint s)
    (hdir : DirectedOn (· ≤ ·) S) (hbdd : BddAbove S) :
    ∃ x : M, IsLUB S x ∧ IsSelfAdjoint x := by
  obtain ⟨x, hx_lub, hx_sa, _⟩ := exists_isLUB_and_wotCluster_of_directedOn hne hsa hdir hbdd
  exact ⟨x, hx_lub, hx_sa⟩

/-- **Vigier's Theorem (positive cone)**: every nonempty upward-directed, order-bounded subset `S`
of positive operators in `M` has a positive least upper bound `x ∈ M`. -/
theorem exists_isLUB_of_directedOn_of_bddAbove_nonneg {M : VonNeumannAlgebra H} {S : Set M}
    (hne : S.Nonempty) (hpos : ∀ s ∈ S, 0 ≤ s)
    (hdir : DirectedOn (· ≤ ·) S) (hbdd : BddAbove S) :
    ∃ x : M, IsLUB S x ∧ 0 ≤ x := by
  have hsa : ∀ s ∈ S, IsSelfAdjoint s := fun s hs ↦
    isSelfAdjoint_coe_iff.mp (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (Subtype.coe_le_coe.mpr (hpos s hs))).isSelfAdjoint
  obtain ⟨x, hx_lub, _⟩ := exists_isLUB_of_directedOn_of_bddAbove hne hsa hdir hbdd
  obtain ⟨s₀, hs₀⟩ := hne
  exact ⟨x, hx_lub, (hpos s₀ hs₀).trans (hx_lub.1 hs₀)⟩

/-- **Vigier's Theorem (strong operator convergence)**: a nonempty upward-directed set `S` of
self-adjoint operators in `M` with least upper bound `x` converges to `x` in the strong operator
topology along `Filter.atTop` on `↥S`. -/
theorem tendsto_sot_of_isLUB_directedOn {M : VonNeumannAlgebra H} {S : Set M} {x : M}
    (hne : S.Nonempty) (hsa : ∀ s ∈ S, IsSelfAdjoint s)
    (hdir : DirectedOn (· ≤ ·) S) (hlub : IsLUB S x) :
    Tendsto
      (fun s : ↥S ↦ ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
        (s.val : H →L[ℂ] H))
      Filter.atTop
      (𝓝 (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
        (x : H →L[ℂ] H))) := by
  let s₀ : M := hne.some
  have hs₀ : s₀ ∈ S := hne.some_mem
  obtain ⟨x', hx'_lub, _, hre_eq⟩ :=
    exists_isLUB_and_wotCluster_of_directedOn hne hsa hdir ⟨x, hlub.1⟩
  obtain rfl : x = x' := hlub.unique hx'_lub
  let S' : Set M := S ∩ Set.Ici s₀
  have hs₀' : s₀ ∈ S' := ⟨hs₀, le_refl s₀⟩
  have : Nonempty ↥S' := ⟨⟨s₀, hs₀'⟩⟩
  have : IsDirected ↥S' (· ≤ ·) := ⟨fun a b ↦ by
    obtain ⟨c, hcS, hac, hbc⟩ := hdir a.val a.property.1 b.val b.property.1
    exact ⟨⟨c, hcS, a.property.2.trans hac⟩, hac, hbc⟩⟩
  have : Nonempty ↥S := ⟨⟨s₀, hs₀⟩⟩
  have : IsDirected ↥S (· ≤ ·) := ⟨fun a b ↦ by
    obtain ⟨c, hcS, hac, hbc⟩ := hdir a.val a.property b.val b.property
    exact ⟨⟨c, hcS⟩, hac, hbc⟩⟩
  rw [(PointwiseConvergenceCLM.isEmbedding_coeFn (RingHom.id ℂ) H H).tendsto_nhds_iff,
    tendsto_pi_nhds]
  intro ξ
  let g : ↥S' → ℝ := fun s ↦ (⟪ξ, (s.val : H →L[ℂ] H) ξ⟫_ℂ).re
  have hg_mono : Monotone g := fun s₁ s₂ hs₁₂ ↦ re_inner_le_of_le hs₁₂ ξ
  have hg_bdd : BddAbove (Set.range g) := by
    refine ⟨(⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ).re, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact re_inner_le_of_le (hlub.1 s.property.1) ξ
  have hg_tend : Tendsto g Filter.atTop (𝓝 (⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ).re) := by
    have hre' : (⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ).re = ⨆ s : ↥S', g s := hre_eq ξ
    rw [hre']
    exact tendsto_atTop_ciSup hg_mono hg_bdd
  let K : ℝ := ‖((x - s₀ : M) : H →L[ℂ] H)‖
  have hK_nn : 0 ≤ K := norm_nonneg _
  have hdiff_tend : Tendsto (fun s : ↥S' ↦ (⟪ξ, ((x - s.val : M) : H →L[ℂ] H) ξ⟫_ℂ).re)
      Filter.atTop (𝓝 0) := by
    have hsub := tendsto_const_nhds (x := (⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ).re).sub hg_tend
    simpa [g, sub_apply, inner_sub_right] using hsub
  have hnorm_sq_tend : Tendsto (fun s : ↥S' ↦ ‖(s.val : H →L[ℂ] H) ξ - (x : H →L[ℂ] H) ξ‖ ^ 2)
      Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hdiff_tend.const_mul K) (fun _ ↦ sq_nonneg _) (fun s ↦ ?_)
    have hnonneg : (0 : H →L[ℂ] H) ≤ ((x - s.val : M) : H →L[ℂ] H) :=
      Subtype.coe_le_coe.mpr (sub_nonneg.mpr (hlub.1 s.property.1))
    have hle : ((x - s.val : M) : H →L[ℂ] H) ≤ ((x - s₀ : M) : H →L[ℂ] H) :=
      Subtype.coe_le_coe.mpr (sub_le_sub_left s.property.2 x)
    have hnorm : ‖((x - s.val : M) : H →L[ℂ] H)‖ ≤ K :=
      CStarAlgebra.norm_le_norm_of_le_of_nonneg hle hnonneg
    have hsq := opNorm_sub_sq_le_of_nonneg hnonneg ξ
    have hrew : ‖(s.val : H →L[ℂ] H) ξ - (x : H →L[ℂ] H) ξ‖ =
        ‖((x - s.val : M) : H →L[ℂ] H) ξ‖ := by
      rw [norm_sub_rev]; rfl
    rw [hrew]
    refine hsq.trans (mul_le_mul_of_nonneg_right hnorm ?_)
    have hre := (ContinuousLinearMap.nonneg_iff_isPositive.mp hnonneg).re_inner_nonneg_right ξ
    rwa [RCLike.re_to_complex] at hre
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hnorm_sq_tend (Metric.ball_mem_nhds 0 (sq_pos_of_pos hε)))
  refine ⟨⟨N.val, N.property.1⟩, fun s hs ↦ ?_⟩
  let s' : ↥S' := ⟨s.val, s.property, N.property.2.trans hs⟩
  have hlt : ‖(s'.val : H →L[ℂ] H) ξ - (x : H →L[ℂ] H) ξ‖ ^ 2 < ε ^ 2 := by
    have hb := hN s' hs
    rwa [mem_ball_zero_iff, Real.norm_of_nonneg (sq_nonneg _)] at hb
  rw [dist_eq_norm]
  change ‖(s'.val : H →L[ℂ] H) ξ - (x : H →L[ℂ] H) ξ‖ < ε
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt

/-- **Vigier's Theorem (ultraweak / $\sigma$-weak convergence)**: a nonempty upward-directed set `S`
of self-adjoint operators in `M` with least upper bound `x` converges to `x` in `Ultraweak M` along
`Filter.atTop` on `↥S`. -/
theorem tendsto_ultraweak_of_isLUB_directedOn {M : VonNeumannAlgebra H} {S : Set M} {x : M}
    (hne : S.Nonempty) (hsa : ∀ s ∈ S, IsSelfAdjoint s)
    (hdir : DirectedOn (· ≤ ·) S) (hlub : IsLUB S x) :
    Tendsto (fun s : ↥S ↦ Ultraweak.ofElem s.val) Filter.atTop (𝓝 (Ultraweak.ofElem x)) := by
  obtain ⟨s₀, hs₀⟩ := hne
  have : Nonempty ↥S := ⟨⟨s₀, hs₀⟩⟩
  have : IsDirected ↥S (· ≤ ·) := ⟨fun a b ↦ by
    obtain ⟨c, hcS, hac, hbc⟩ := hdir a.val a.property b.val b.property
    exact ⟨⟨c, hcS⟩, hac, hbc⟩⟩
  rw [Ultraweak.isInducing_toUltraweakCLM.tendsto_nhds_iff]
  let C : ℝ := ‖(s₀ : H →L[ℂ] H)‖ + ‖((x - s₀ : M) : H →L[ℂ] H)‖
  have hnorm_ev : ∀ᶠ s : ↥S in Filter.atTop,
      ‖(Ultraweak.toUltraweakCLM M (Ultraweak.ofElem s.val)).toCLM‖ ≤ C := by
    filter_upwards [Filter.eventually_ge_atTop (⟨s₀, hs₀⟩ : ↥S)] with s hs
    have hle0 : (0 : M) ≤ s.val - s₀ := sub_nonneg.mpr (show s₀ ≤ s.val from hs)
    have hnonneg : (0 : H →L[ℂ] H) ≤ ((s.val - s₀ : M) : H →L[ℂ] H) := Subtype.coe_le_coe.mpr hle0
    have hle : ((s.val - s₀ : M) : H →L[ℂ] H) ≤ ((x - s₀ : M) : H →L[ℂ] H) :=
      Subtype.coe_le_coe.mpr (sub_le_sub_right (hlub.1 s.property) s₀)
    have hnb := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle hnonneg
    calc ‖(Ultraweak.toUltraweakCLM M (Ultraweak.ofElem s.val)).toCLM‖
        = ‖(s.val : H →L[ℂ] H)‖ := rfl
      _ = ‖(s₀ : H →L[ℂ] H) + ((s.val - s₀ : M) : H →L[ℂ] H)‖ := by simp
      _ ≤ ‖(s₀ : H →L[ℂ] H)‖ + ‖((s.val - s₀ : M) : H →L[ℂ] H)‖ := norm_add_le _ _
      _ ≤ C := add_le_add_right hnb _
  have htend_uw : Tendsto (fun s : ↥S ↦ Ultraweak.toUltraweakCLM M (Ultraweak.ofElem s.val))
      Filter.atTop (𝓝 (Ultraweak.toUltraweakCLM M (Ultraweak.ofElem x))) := by
    rw [ContinuousLinearMapUltraweak.tendsto_iff_tendsto_toWOT_of_eventually_norm_le hnorm_ev]
    exact (ContinuousLinearMapWOT.continuous_ofPointwiseConvergenceCLM
      (σ := RingHom.id ℂ) (E := H) (F := H)).tendsto _
      |>.comp (tendsto_sot_of_isLUB_directedOn ⟨s₀, hs₀⟩ hsa hdir hlub)
  exact htend_uw

/-- Net-indexed form of Vigier's theorem: any bounded monotone net of self-adjoint operators in `M`
admits a self-adjoint least upper bound `x ∈ M`. -/
theorem exists_isLUB_range_of_monotone {ι : Type*} [Nonempty ι] [Preorder ι]
    [IsDirected ι (· ≤ ·)] {M : VonNeumannAlgebra H} (f : ι → M)
    (hsa : ∀ i, IsSelfAdjoint (f i)) (hmono : Monotone f) (hbdd : BddAbove (Set.range f)) :
    ∃ x : M, IsLUB (Set.range f) x ∧ IsSelfAdjoint x := by
  have hdir : DirectedOn (· ≤ ·) (Set.range f) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    exact ⟨f k, ⟨k, rfl⟩, hmono hik, hmono hjk⟩
  exact exists_isLUB_of_directedOn_of_bddAbove (Set.range_nonempty f)
    (by rintro _ ⟨i, rfl⟩; exact hsa i) hdir hbdd

/-- Net-indexed ultraweak convergence in Vigier's theorem: any monotone net of self-adjoint
operators in `M` with least upper bound `x` converges ultraweakly to `x`. -/
theorem tendsto_ultraweak_of_isLUB_range_of_monotone {ι : Type*} [Nonempty ι] [Preorder ι]
    [IsDirected ι (· ≤ ·)] {M : VonNeumannAlgebra H} (f : ι → M) (x : M)
    (hsa : ∀ i, IsSelfAdjoint (f i)) (hmono : Monotone f) (hlub : IsLUB (Set.range f) x) :
    Tendsto (fun i ↦ Ultraweak.ofElem (f i)) Filter.atTop (𝓝 (Ultraweak.ofElem x)) := by
  have hdir : DirectedOn (· ≤ ·) (Set.range f) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    exact ⟨f k, ⟨k, rfl⟩, hmono hik, hmono hjk⟩
  have htend := tendsto_ultraweak_of_isLUB_directedOn (Set.range_nonempty f)
    (by rintro _ ⟨i, rfl⟩; exact hsa i) hdir hlub
  have : Nonempty ↥(Set.range f) := (Set.range_nonempty f).coe_sort
  have : IsDirected ↥(Set.range f) (· ≤ ·) := ⟨fun a b ↦ by
    obtain ⟨c, hc, hac, hbc⟩ := hdir a.val a.property b.val b.property
    exact ⟨⟨c, hc⟩, hac, hbc⟩⟩
  let g : ι → ↥(Set.range f) := fun i ↦ ⟨f i, i, rfl⟩
  have hg_tend : Tendsto g Filter.atTop Filter.atTop := by
    rw [tendsto_atTop_atTop]
    rintro ⟨_, i, rfl⟩
    exact ⟨i, fun j hij ↦ hmono hij⟩
  exact htend.comp hg_tend

end Vigier

/-! ### Weights and Subadditive Weights on Concrete Von Neumann Algebras -/

section SubadditiveWeights

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma nnreal_smul_nonneg_vn {M : VonNeumannAlgebra H} (r : ℝ≥0) {x : M} (hx : 0 ≤ x) :
    0 ≤ (r : ℂ) • x := by
  have heq : (r : ℂ) • x = (r : ℝ) • x := Subtype.ext (by ext ξ; simp)
  rw [heq]
  exact smul_nonneg r.coe_nonneg hx

/-- A map `φ : M → ℝ≥0∞` on a concrete von Neumann algebra `M` is a **subadditive weight** if it
vanishes at `0` and is monotone, subadditive, and $\mathbb{R}_{\ge 0}$-positively homogeneous on
the positive cone `M₊ = {x : M | 0 ≤ x}`. -/
def IsSubadditiveWeight (M : VonNeumannAlgebra H) (φ : M → ℝ≥0∞) : Prop :=
  φ 0 = 0 ∧
  (∀ {x y : M}, 0 ≤ x → x ≤ y → φ x ≤ φ y) ∧
  (∀ {x y : M}, 0 ≤ x → 0 ≤ y → φ (x + y) ≤ φ x + φ y) ∧
  (∀ (r : ℝ≥0) {x : M}, 0 ≤ x → φ ((r : ℂ) • x) = (r : ℝ≥0∞) * φ x)

/-- Definitional unfolding of `VonNeumannAlgebra.IsSubadditiveWeight`. -/
lemma isSubadditiveWeight_def (M : VonNeumannAlgebra H) (φ : M → ℝ≥0∞) :
    M.IsSubadditiveWeight φ = (
      φ 0 = 0 ∧
      (∀ {x y : M}, 0 ≤ x → x ≤ y → φ x ≤ φ y) ∧
      (∀ {x y : M}, 0 ≤ x → 0 ≤ y → φ (x + y) ≤ φ x + φ y) ∧
      (∀ (r : ℝ≥0) {x : M}, 0 ≤ x → φ ((r : ℂ) • x) = (r : ℝ≥0∞) * φ x)) := rfl

/-- Defining equivalence for `VonNeumannAlgebra.IsSubadditiveWeight`. -/
@[grind =]
lemma isSubadditiveWeight_iff {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞} :
    M.IsSubadditiveWeight φ ↔
      φ 0 = 0 ∧
      (∀ {x y : M}, 0 ≤ x → x ≤ y → φ x ≤ φ y) ∧
      (∀ {x y : M}, 0 ≤ x → 0 ≤ y → φ (x + y) ≤ φ x + φ y) ∧
      (∀ (r : ℝ≥0) {x : M}, 0 ≤ x → φ ((r : ℂ) • x) = (r : ℝ≥0∞) * φ x) := Iff.rfl

namespace IsSubadditiveWeight

variable {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}

/-- A subadditive weight vanishes at `0`. -/
lemma map_zero (hφ : M.IsSubadditiveWeight φ) : φ 0 = 0 := hφ.1

/-- Monotonicity of a subadditive weight on `M₊`. -/
lemma mono (hφ : M.IsSubadditiveWeight φ) {x y : M} (hx : 0 ≤ x) (hxy : x ≤ y) :
    φ x ≤ φ y := hφ.2.1 hx hxy

/-- Subadditivity of a subadditive weight on `M₊`. -/
lemma map_add_le (hφ : M.IsSubadditiveWeight φ) {x y : M} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    φ (x + y) ≤ φ x + φ y := hφ.2.2.1 hx hy

/-- Positive $\mathbb{R}_{\ge 0}$-homogeneity of a subadditive weight on `M₊`. -/
lemma map_smul (hφ : M.IsSubadditiveWeight φ) (r : ℝ≥0) {x : M} (hx : 0 ≤ x) :
    φ ((r : ℂ) • x) = (r : ℝ≥0∞) * φ x := hφ.2.2.2 r hx

end IsSubadditiveWeight

/-- A map `φ : M → ℝ≥0∞` on a concrete von Neumann algebra `M` is a **weight** if it vanishes at `0`
and is additive and $\mathbb{R}_{\ge 0}$-positively homogeneous on `M₊`. -/
def IsWeight (M : VonNeumannAlgebra H) (φ : M → ℝ≥0∞) : Prop :=
  φ 0 = 0 ∧
  (∀ {x y : M}, 0 ≤ x → 0 ≤ y → φ (x + y) = φ x + φ y) ∧
  (∀ (r : ℝ≥0) {x : M}, 0 ≤ x → φ ((r : ℂ) • x) = (r : ℝ≥0∞) * φ x)

/-- Definitional unfolding of `VonNeumannAlgebra.IsWeight`. -/
lemma isWeight_def (M : VonNeumannAlgebra H) (φ : M → ℝ≥0∞) :
    M.IsWeight φ = (
      φ 0 = 0 ∧
      (∀ {x y : M}, 0 ≤ x → 0 ≤ y → φ (x + y) = φ x + φ y) ∧
      (∀ (r : ℝ≥0) {x : M}, 0 ≤ x → φ ((r : ℂ) • x) = (r : ℝ≥0∞) * φ x)) := rfl

/-- Defining equivalence for `VonNeumannAlgebra.IsWeight`. -/
@[grind =]
lemma isWeight_iff {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞} :
    M.IsWeight φ ↔
      φ 0 = 0 ∧
      (∀ {x y : M}, 0 ≤ x → 0 ≤ y → φ (x + y) = φ x + φ y) ∧
      (∀ (r : ℝ≥0) {x : M}, 0 ≤ x → φ ((r : ℂ) • x) = (r : ℝ≥0∞) * φ x) := Iff.rfl

/-- Every additive weight on `M` is a subadditive weight on `M`. -/
theorem IsWeight.isSubadditiveWeight {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : M.IsWeight φ) : M.IsSubadditiveWeight φ := by
  refine ⟨hφ.1, fun {x y} hx hxy ↦ ?_, fun hx hy ↦ (hφ.2.1 hx hy).le, hφ.2.2⟩
  rw [← add_sub_cancel x y, hφ.2.1 hx (sub_nonneg.mpr hxy)]
  exact le_self_add

/-- A map `φ : M → ℝ≥0∞` **preserves directed suprema** if `φ x = ⨆ s : S, φ s.1` whenever
`S ⊆ M₊` is a nonempty upward-directed set of positive operators with least upper bound `x ∈ M`. -/
def PreservesDirectedSuprema (M : VonNeumannAlgebra H) (φ : M → ℝ≥0∞) : Prop :=
  ∀ (S : Set M) (x : M),
    S.Nonempty → (∀ s ∈ S, 0 ≤ s) → DirectedOn (· ≤ ·) S → IsLUB S x →
    φ x = ⨆ s : S, φ s.val

/-- Definitional unfolding of `VonNeumannAlgebra.PreservesDirectedSuprema`. -/
lemma preservesDirectedSuprema_def (M : VonNeumannAlgebra H) (φ : M → ℝ≥0∞) :
    M.PreservesDirectedSuprema φ = (
      ∀ (S : Set M) (x : M),
        S.Nonempty → (∀ s ∈ S, 0 ≤ s) → DirectedOn (· ≤ ·) S → IsLUB S x →
        φ x = ⨆ s : S, φ s.val) := rfl

/-- Defining equivalence for `VonNeumannAlgebra.PreservesDirectedSuprema`. -/
@[grind =]
lemma preservesDirectedSuprema_iff {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞} :
    M.PreservesDirectedSuprema φ ↔
      ∀ (S : Set M) (x : M),
        S.Nonempty → (∀ s ∈ S, 0 ≤ s) → DirectedOn (· ≤ ·) S → IsLUB S x →
        φ x = ⨆ s : S, φ s.val := Iff.rfl

/-- If `φ` preserves directed suprema on `M`, then `φ xSup = ⨆ i, φ (x i)` for every monotone
net `x : ι → M` of positive operators indexed by a nonempty directed preorder with supremum
`xSup`. -/
theorem PreservesDirectedSuprema.map_isLUB_range {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : M.PreservesDirectedSuprema φ) {ι : Type*} [Nonempty ι] [Preorder ι]
    [IsDirected ι (· ≤ ·)] (x : ι → M) (xSup : M) (hpos : ∀ i, 0 ≤ x i)
    (hmono : Monotone x) (hlub : IsLUB (Set.range x) xSup) :
    φ xSup = ⨆ i : ι, φ (x i) := by
  have hdir : DirectedOn (· ≤ ·) (Set.range x) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    exact ⟨x k, ⟨k, rfl⟩, hmono hik, hmono hjk⟩
  have hS : φ xSup = ⨆ s : Set.range x, φ s.val :=
    hφ (Set.range x) xSup (Set.range_nonempty x) (by rintro _ ⟨i, rfl⟩; exact hpos i) hdir hlub
  exact hS.trans (iSup_range' φ x)

/-- A map `φ : M → ℝ≥0∞` preserves directed suprema if and only if it preserves the supremum of
every monotone net of positive operators in `M`. -/
theorem preservesDirectedSuprema_iff_forall_monotone_net (M : VonNeumannAlgebra H)
    (φ : M → ℝ≥0∞) :
    M.PreservesDirectedSuprema φ ↔
      ∀ {ι : Type u} [Nonempty ι] [Preorder ι] [IsDirected ι (· ≤ ·)]
        (x : ι → M) (xSup : M), (∀ i, 0 ≤ x i) → Monotone x → IsLUB (Set.range x) xSup →
        φ xSup = ⨆ i : ι, φ (x i) := by
  refine ⟨fun h ι _ _ _ x xSup hpos hmono hlub ↦ h.map_isLUB_range x xSup hpos hmono hlub, ?_⟩
  intro h S x hne hpos hdir hlub
  have : Nonempty ↥S := hne.coe_sort
  have : IsDirected ↥S (· ≤ ·) := ⟨fun a b ↦ by
    obtain ⟨c, hcS, hac, hbc⟩ := hdir a.val a.property b.val b.property
    exact ⟨⟨c, hcS⟩, hac, hbc⟩⟩
  exact h (Subtype.val : ↥S → M) x (fun s ↦ hpos s.val s.property) (fun _ _ hab ↦ hab)
    (by simpa [Subtype.range_coe] using hlub)

/-- A map `φ : M → ℝ≥0∞` is **$\sigma$-weakly lower semi-continuous** on `M₊` if its restriction to
`{x : Ultraweak M // 0 ≤ x.toElem}` is lower semi-continuous with respect to the ultraweak
topology. -/
def IsSigmaWeaklyLowerSemicontinuous (M : VonNeumannAlgebra H) (φ : M → ℝ≥0∞) : Prop :=
  LowerSemicontinuous (fun x : {y : Ultraweak M // 0 ≤ y.toElem} ↦ φ x.val.toElem)

/-- Definitional unfolding of `VonNeumannAlgebra.IsSigmaWeaklyLowerSemicontinuous`. -/
lemma isSigmaWeaklyLowerSemicontinuous_def (M : VonNeumannAlgebra H) (φ : M → ℝ≥0∞) :
    M.IsSigmaWeaklyLowerSemicontinuous φ =
      LowerSemicontinuous (fun x : {y : Ultraweak M // 0 ≤ y.toElem} ↦ φ x.val.toElem) := rfl

/-- Defining equivalence for `VonNeumannAlgebra.IsSigmaWeaklyLowerSemicontinuous`. -/
@[grind =]
lemma isSigmaWeaklyLowerSemicontinuous_iff {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞} :
    M.IsSigmaWeaklyLowerSemicontinuous φ ↔
      LowerSemicontinuous (fun x : {y : Ultraweak M // 0 ≤ y.toElem} ↦ φ x.val.toElem) := Iff.rfl

private lemma isClosed_ultraweak_nonneg (M : VonNeumannAlgebra H) :
    IsClosed {y : Ultraweak M | 0 ≤ y.toElem} := by
  have heq : {y : Ultraweak M | 0 ≤ y.toElem} =
      Ultraweak.toUltraweakCLM M ⁻¹'
        ((fun A : ContinuousLinearMapUltraweak ℂ H H ↦ ContinuousLinearMapWOT.ofCLM A.toCLM) ⁻¹'
          {T : H →WOT[ℂ] H | (ContinuousLinearMapWOT.toCLM T).IsPositive}) := by
    ext y
    rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_preimage, Set.mem_ofPred_eq,
      Ultraweak.toUltraweakCLM_apply, ← ContinuousLinearMap.nonneg_iff_isPositive]
    exact Subtype.coe_le_coe.symm
  rw [heq]
  exact (ContinuousLinearMapWOT.isClosed_setOf_isPositive.preimage
    ContinuousLinearMapUltraweak.continuous_toWOT).preimage
    Ultraweak.isInducing_toUltraweakCLM.continuous

/-- Sublevel-set characterization: `φ` is $\sigma$-weakly lower semi-continuous on `M₊` iff for
every `c : ℝ≥0∞`, the positive sublevel set `{x : M | 0 ≤ x ∧ φ x ≤ c}` is ultraweakly closed
in `M`. -/
theorem isSigmaWeaklyLowerSemicontinuous_iff_isClosed_sublevel {M : VonNeumannAlgebra H}
    {φ : M → ℝ≥0∞} :
    M.IsSigmaWeaklyLowerSemicontinuous φ ↔
      ∀ c : ℝ≥0∞, M.IsUltraweakClosed {x : M | 0 ≤ x ∧ φ x ≤ c} := by
  rw [isSigmaWeaklyLowerSemicontinuous_iff, lowerSemicontinuous_iff_isClosed_preimage]
  refine forall_congr' fun c ↦ ?_
  rw [isUltraweakClosed_iff]
  have himg : (Subtype.val : {y : Ultraweak M // 0 ≤ y.toElem} → Ultraweak M) ''
      ((fun x : {y : Ultraweak M // 0 ≤ y.toElem} ↦ φ x.val.toElem) ⁻¹' Set.Iic c) =
      (Ultraweak.toElem ⁻¹' {x : M | 0 ≤ x ∧ φ x ≤ c}) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_Iic, Subtype.exists, Set.mem_ofPred_eq,
      exists_and_right]
    exact ⟨fun ⟨a, ⟨ha0, hac⟩, hay⟩ ↦ hay ▸ ⟨ha0, hac⟩, fun ⟨hy0, hyc⟩ ↦ ⟨y, ⟨hy0, hyc⟩, rfl⟩⟩
  constructor
  · intro hc
    rw [← himg]
    exact (isClosed_ultraweak_nonneg M).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp
      hc
  · intro hc
    have hpre : (fun x : {y : Ultraweak M // 0 ≤ y.toElem} ↦ φ x.val.toElem) ⁻¹' Set.Iic c =
        Subtype.val ⁻¹' (Ultraweak.toElem ⁻¹' {x : M | 0 ≤ x ∧ φ x ≤ c}) := by
      ext ⟨y, hy⟩
      simp [hy, and_comm]
    rw [hpre]
    exact hc.preimage continuous_subtypeVal

/-- Net-convergence characterization: if `φ` is $\sigma$-weakly lower semi-continuous on `M₊`,
then `φ xLim ≤ Filter.liminf (fun i ↦ φ (x i)) l` for any net `x : ι → M` of positive elements
converging ultraweakly to `xLim` along a nontrivial filter `l`. -/
theorem IsSigmaWeaklyLowerSemicontinuous.le_liminf {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : M.IsSigmaWeaklyLowerSemicontinuous φ) {ι : Type*} {l : Filter ι}
    (x : ι → M) (xLim : M) (hpos : ∀ i, 0 ≤ x i) (hposLim : 0 ≤ xLim)
    (htend : Tendsto (fun i ↦ Ultraweak.ofElem (x i)) l (𝓝 (Ultraweak.ofElem xLim))) :
    φ xLim ≤ Filter.liminf (fun i ↦ φ (x i)) l := by
  let f : {y : Ultraweak M // 0 ≤ y.toElem} → ℝ≥0∞ := fun y ↦ φ y.val.toElem
  have hf_lsc : LowerSemicontinuous f := hφ
  let xSub : ι → {y : Ultraweak M // 0 ≤ y.toElem} := fun i ↦ ⟨Ultraweak.ofElem (x i), hpos i⟩
  let xLimSub : {y : Ultraweak M // 0 ≤ y.toElem} := ⟨Ultraweak.ofElem xLim, hposLim⟩
  have htendSub : Tendsto xSub l (𝓝 xLimSub) := tendsto_subtype_rng.mpr htend
  by_contra! hlt
  obtain ⟨y, hby, hya⟩ := exists_between hlt
  have hc : Filter.IsCoboundedUnder (· ≥ ·) l (fun i ↦ φ (x i)) :=
    ⟨⊤, fun _ _ ↦ le_top⟩
  have hev : ∀ᶠ i in l, y ≤ φ (x i) :=
    (htendSub.eventually (hf_lsc xLimSub y hya)).mono fun _ ↦ le_of_lt
  exact hby.not_ge (Filter.le_liminf_of_le hc hev)

/-- Net-convergence equivalence for $\sigma$-weak lower semi-continuity on `M₊`. -/
theorem isSigmaWeaklyLowerSemicontinuous_iff_forall_tendsto (M : VonNeumannAlgebra H)
    (φ : M → ℝ≥0∞) :
    M.IsSigmaWeaklyLowerSemicontinuous φ ↔
      ∀ {ι : Type u} {l : Filter ι} (x : ι → M) (xLim : M),
        (∀ i, 0 ≤ x i) → 0 ≤ xLim →
        Tendsto (fun i ↦ Ultraweak.ofElem (x i)) l (𝓝 (Ultraweak.ofElem xLim)) →
        φ xLim ≤ Filter.liminf (fun i ↦ φ (x i)) l := by
  refine ⟨fun hφ ι l x xLim hpos hposLim htend ↦ hφ.le_liminf x xLim hpos hposLim htend, ?_⟩
  intro h
  rw [isSigmaWeaklyLowerSemicontinuous_iff, lowerSemicontinuous_iff_le_liminf]
  rintro ⟨x, hx⟩
  exact h (fun y : {y : Ultraweak M // 0 ≤ y.toElem} ↦ y.val.toElem) x.toElem
    (fun y ↦ y.property) hx (continuous_subtypeVal.tendsto _)

/-- Every $\sigma$-weakly lower semi-continuous subadditive weight on a concrete von Neumann algebra
preserves directed suprema. -/
theorem IsSubadditiveWeight.preservesDirectedSuprema_of_isSigmaWeaklyLowerSemicontinuous
    {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : M.IsSubadditiveWeight φ) (hlsc : M.IsSigmaWeaklyLowerSemicontinuous φ) :
    M.PreservesDirectedSuprema φ := by
  intro S x hne hpos hdir hlub
  obtain ⟨s₀, hs₀⟩ := hne
  have hx_pos : 0 ≤ x := (hpos s₀ hs₀).trans (hlub.1 hs₀)
  have hsa : ∀ s ∈ S, IsSelfAdjoint s := fun s hs ↦
    isSelfAdjoint_coe_iff.mp (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (Subtype.coe_le_coe.mpr (hpos s hs))).isSelfAdjoint
  have htend : Tendsto (fun s : ↥S ↦ Ultraweak.ofElem s.val) Filter.atTop
      (𝓝 (Ultraweak.ofElem x)) :=
    tendsto_ultraweak_of_isLUB_directedOn ⟨s₀, hs₀⟩ hsa hdir hlub
  have hle_liminf : φ x ≤ Filter.liminf (fun s : ↥S ↦ φ s.val) Filter.atTop :=
    hlsc.le_liminf (fun s : ↥S ↦ s.val) x (fun s ↦ hpos s.val s.property) hx_pos htend
  have : Nonempty ↥S := ⟨⟨s₀, hs₀⟩⟩
  have : IsDirected ↥S (· ≤ ·) := ⟨fun a b ↦ by
    obtain ⟨c, hcS, hac, hbc⟩ := hdir a.val a.property b.val b.property
    exact ⟨⟨c, hcS⟩, hac, hbc⟩⟩
  have hle_iSup : Filter.liminf (fun s : ↥S ↦ φ s.val) Filter.atTop ≤ ⨆ s : ↥S, φ s.val :=
    Filter.liminf_le_of_frequently_le (Filter.Frequently.of_forall fun s ↦
      le_iSup (fun r : ↥S ↦ φ r.val) s)
  have hiSup_le : ⨆ s : ↥S, φ s.val ≤ φ x :=
    iSup_le fun s ↦ hφ.mono (hpos s.val s.property) (hlub.1 s.property)
  exact le_antisymm (hle_liminf.trans hle_iSup) hiSup_le

end SubadditiveWeights

end VonNeumannAlgebra

/-! ### Unitary Conjugation and Separable Infinite-Dimensional Hilbert Spaces -/

namespace LinearIsometryEquiv

open VonNeumannAlgebra

section UnitaryEquiv

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Unitary conjugation of bounded operators `H₁ →L[ℂ] H₁` to `H₂ →L[ℂ] H₂` induced by a linear
isometric equivalence `U : H₁ ≃ₗᵢ[ℂ] H₂`, sending `T ↦ U ∘L T ∘L U⁻¹`. -/
def conjCLMStarAlgEquiv (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    (H₁ →L[ℂ] H₁) ≃⋆ₐ[ℂ] (H₂ →L[ℂ] H₂) where
  toFun T := (U : H₁ →L[ℂ] H₂).comp (T.comp (U.symm : H₂ →L[ℂ] H₁))
  invFun S := (U.symm : H₂ →L[ℂ] H₁).comp (S.comp (U : H₁ →L[ℂ] H₂))
  left_inv T := by ext x; simp
  right_inv S := by ext y; simp
  map_mul' S T := by ext y; simp
  map_add' S T := by ext y; simp
  map_smul' c T := by ext y; exact U.map_smul c (T (U.symm y))
  map_star' T := by
    ext y
    refine ext_inner_left ℂ fun z ↦ ?_
    calc
      ⟪z, ((U : H₁ →L[ℂ] H₂).comp ((star T).comp (U.symm : H₂ →L[ℂ] H₁))) y⟫_ℂ
          = ⟪z, U ((star T) (U.symm y))⟫_ℂ := rfl
      _ = ⟪U.symm z, (star T) (U.symm y)⟫_ℂ :=
          (U.symm.inner_map_eq_flip z ((star T) (U.symm y))).symm
      _ = ⟪T (U.symm z), U.symm y⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪U (T (U.symm z)), y⟫_ℂ := (U.inner_map_eq_flip (T (U.symm z)) y).symm
      _ = ⟪z, star ((U : H₁ →L[ℂ] H₂).comp (T.comp (U.symm : H₂ →L[ℂ] H₁))) y⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
          rfl

@[simp]
theorem conjCLMStarAlgEquiv_apply (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (T : H₁ →L[ℂ] H₁) (y : H₂) :
    U.conjCLMStarAlgEquiv T y = U (T (U.symm y)) := rfl

@[simp]
theorem conjCLMStarAlgEquiv_symm_apply (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (S : H₂ →L[ℂ] H₂) (x : H₁) :
    U.conjCLMStarAlgEquiv.symm S x = U.symm (S (U x)) := rfl

/-- Unitary conjugation of a concrete von Neumann algebra `M : VonNeumannAlgebra H₁` along a
linear isometric equivalence `U : H₁ ≃ₗᵢ[ℂ] H₂`. -/
noncomputable def conjVonNeumannAlgebra (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (M : VonNeumannAlgebra H₁) : VonNeumannAlgebra H₂ where
  toStarSubalgebra := M.toStarSubalgebra.map U.conjCLMStarAlgEquiv.toStarAlgHom
  centralizer_centralizer' := by
    change (U.conjCLMStarAlgEquiv '' (M : Set (H₁ →L[ℂ] H₁))).centralizer.centralizer =
      U.conjCLMStarAlgEquiv '' (M : Set (H₁ →L[ℂ] H₁))
    ext S
    simp only [Set.mem_centralizer_iff, Set.mem_image, SetLike.mem_coe]
    constructor
    · intro h
      refine ⟨U.conjCLMStarAlgEquiv.symm S, ?_, U.conjCLMStarAlgEquiv.apply_symm_apply S⟩
      have hmem : U.conjCLMStarAlgEquiv.symm S ∈ (M : Set (H₁ →L[ℂ] H₁)) := by
        rw [← M.centralizer_centralizer, Set.mem_centralizer_iff]
        intro z hz
        have hz2 : U.conjCLMStarAlgEquiv z ∈
            Set.centralizer (U.conjCLMStarAlgEquiv '' (M : Set (H₁ →L[ℂ] H₁))) := by
          rintro _ ⟨m, hm, rfl⟩
          rw [← map_mul, ← map_mul, hz m hm]
        have hcomm := h (U.conjCLMStarAlgEquiv z) hz2
        have hcomm' := congrArg U.conjCLMStarAlgEquiv.symm hcomm
        simpa only [map_mul, StarAlgEquiv.symm_apply_apply] using hcomm'
      exact hmem
    · rintro ⟨m, hm, rfl⟩ z hz
      have hz1 : U.conjCLMStarAlgEquiv.symm z ∈ Set.centralizer (M : Set (H₁ →L[ℂ] H₁)) := by
        intro a ha
        have hcomm := hz (U.conjCLMStarAlgEquiv a) ⟨a, ha, rfl⟩
        have hcomm' := congrArg U.conjCLMStarAlgEquiv.symm hcomm
        simpa only [map_mul, StarAlgEquiv.symm_apply_apply] using hcomm'
      have hm_cc : m ∈ (M : Set (H₁ →L[ℂ] H₁)).centralizer.centralizer := by
        rw [M.centralizer_centralizer]
        exact hm
      have hcomm := hm_cc _ hz1
      have hcomm' := congrArg U.conjCLMStarAlgEquiv hcomm
      simpa only [map_mul, StarAlgEquiv.apply_symm_apply] using hcomm'

@[simp]
theorem mem_conjVonNeumannAlgebra_iff (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (M : VonNeumannAlgebra H₁) (S : H₂ →L[ℂ] H₂) :
    S ∈ U.conjVonNeumannAlgebra M ↔ U.conjCLMStarAlgEquiv.symm S ∈ M := by
  change S ∈ M.toStarSubalgebra.map U.conjCLMStarAlgEquiv.toStarAlgHom ↔ _
  rw [StarSubalgebra.mem_map]
  constructor
  · rintro ⟨T, hT, rfl⟩
    change U.conjCLMStarAlgEquiv.symm (U.conjCLMStarAlgEquiv T) ∈ M
    rw [StarAlgEquiv.symm_apply_apply]
    exact hT
  · intro hS
    exact ⟨U.conjCLMStarAlgEquiv.symm S, hS, U.conjCLMStarAlgEquiv.apply_symm_apply S⟩

@[simp]
theorem conjVonNeumannAlgebra_top (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    U.conjVonNeumannAlgebra ⊤ = ⊤ := by
  ext S
  simp

/-- Bundled $*$-algebra isomorphism `M ≃⋆ₐ[ℂ] U.conjVonNeumannAlgebra M` induced by `U`. -/
noncomputable def conjSubalgebraEquiv (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (M : VonNeumannAlgebra H₁) : M ≃⋆ₐ[ℂ] U.conjVonNeumannAlgebra M where
  toFun x := ⟨U.conjCLMStarAlgEquiv x.val, (U.mem_conjVonNeumannAlgebra_iff M _).mpr (by simp)⟩
  invFun y := ⟨U.conjCLMStarAlgEquiv.symm y.val,
      (U.mem_conjVonNeumannAlgebra_iff M _).mp y.property⟩
  left_inv x := Subtype.ext (U.conjCLMStarAlgEquiv.symm_apply_apply x.val)
  right_inv y := Subtype.ext (U.conjCLMStarAlgEquiv.apply_symm_apply y.val)
  map_mul' _ _ := Subtype.ext (U.conjCLMStarAlgEquiv.map_mul' _ _)
  map_add' _ _ := Subtype.ext (U.conjCLMStarAlgEquiv.map_add' _ _)
  map_smul' _ _ := Subtype.ext (U.conjCLMStarAlgEquiv.map_smul' _ _)
  map_star' _ := Subtype.ext (U.conjCLMStarAlgEquiv.map_star' _)

@[simp]
theorem conjSubalgebraEquiv_apply_coe (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (M : VonNeumannAlgebra H₁) (x : M) :
    (U.conjSubalgebraEquiv M x : H₂ →L[ℂ] H₂) = U.conjCLMStarAlgEquiv x.val := rfl

@[simp]
theorem conjSubalgebraEquiv_symm_apply_coe (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (M : VonNeumannAlgebra H₁) (y : U.conjVonNeumannAlgebra M) :
    ((U.conjSubalgebraEquiv M).symm y : H₁ →L[ℂ] H₁) = U.conjCLMStarAlgEquiv.symm y.val := rfl

end UnitaryEquiv

end LinearIsometryEquiv

namespace VonNeumannAlgebra

section UnitaryOrder

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private lemma conjCLMStarAlgEquiv_nonneg_iff (U : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →L[ℂ] H₁) :
    0 ≤ U.conjCLMStarAlgEquiv T ↔ 0 ≤ T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_def', ContinuousLinearMap.isPositive_def']
  refine ⟨fun ⟨hsa, hre⟩ ↦ ⟨?_, fun ξ ↦ ?_⟩, fun ⟨hsa, hre⟩ ↦ ⟨?_, fun η ↦ ?_⟩⟩
  · have hsa' : U.conjCLMStarAlgEquiv.symm (star (U.conjCLMStarAlgEquiv T)) =
        U.conjCLMStarAlgEquiv.symm (U.conjCLMStarAlgEquiv T) :=
      congrArg U.conjCLMStarAlgEquiv.symm hsa.star_eq
    rwa [map_star, StarAlgEquiv.symm_apply_apply] at hsa'
  · have hreξ := hre (U ξ)
    rw [ContinuousLinearMap.reApplyInnerSelf_apply] at hreξ ⊢
    change 0 ≤ RCLike.re ⟪U (T (U.symm (U ξ))), U ξ⟫_ℂ at hreξ
    simpa [U.inner_map_eq_flip] using hreξ
  · rw [IsSelfAdjoint, ← map_star, hsa.star_eq]
  · have hreη := hre (U.symm η)
    rw [ContinuousLinearMap.reApplyInnerSelf_apply] at hreη ⊢
    change 0 ≤ RCLike.re ⟪U (T (U.symm η)), η⟫_ℂ
    simpa [U.inner_map_eq_flip] using hreη

/-- Unitary conjugation preserves and reflects the Loewner order on `M`. -/
lemma conjSubalgebraEquiv_le_iff (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : VonNeumannAlgebra H₁)
    (a b : M) : U.conjSubalgebraEquiv M a ≤ U.conjSubalgebraEquiv M b ↔ a ≤ b := by
  have h0L : U.conjSubalgebraEquiv M a ≤ U.conjSubalgebraEquiv M b ↔
      0 ≤ U.conjSubalgebraEquiv M b - U.conjSubalgebraEquiv M a := sub_nonneg.symm
  have h0R : a ≤ b ↔ 0 ≤ b - a := sub_nonneg.symm
  rw [h0L, h0R]
  have h1 : (0 : U.conjVonNeumannAlgebra M) ≤
      U.conjSubalgebraEquiv M b - U.conjSubalgebraEquiv M a ↔
      (0 : H₂ →L[ℂ] H₂) ≤
        ((U.conjSubalgebraEquiv M b - U.conjSubalgebraEquiv M a :
          U.conjVonNeumannAlgebra M) : H₂ →L[ℂ] H₂) := Subtype.coe_le_coe.symm
  have h1' : ((U.conjSubalgebraEquiv M b - U.conjSubalgebraEquiv M a :
      U.conjVonNeumannAlgebra M) : H₂ →L[ℂ] H₂) = U.conjCLMStarAlgEquiv (b.val - a.val) := by
    simp [map_sub]
  have h2 : (0 : M) ≤ b - a ↔ (0 : H₁ →L[ℂ] H₁) ≤ b.val - a.val := Subtype.coe_le_coe.symm
  rw [h1, h1', h2]
  exact conjCLMStarAlgEquiv_nonneg_iff U (b.val - a.val)

end UnitaryOrder

end VonNeumannAlgebra

namespace LinearIsometryEquiv

section UnitaryOrderAndWeight

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Order isomorphism `M ≃o U.conjVonNeumannAlgebra M` induced by a linear isometric
equivalence `U : H₁ ≃ₗᵢ[ℂ] H₂`. -/
noncomputable def conjOrderIso (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (M : VonNeumannAlgebra H₁) : M ≃o U.conjVonNeumannAlgebra M where
  toEquiv := (U.conjSubalgebraEquiv M).toEquiv
  map_rel_iff' := VonNeumannAlgebra.conjSubalgebraEquiv_le_iff U M _ _

@[simp]
theorem conjOrderIso_apply (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : VonNeumannAlgebra H₁) (x : M) :
    U.conjOrderIso M x = U.conjSubalgebraEquiv M x := rfl

@[simp]
theorem conjOrderIso_symm_apply (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : VonNeumannAlgebra H₁)
    (y : U.conjVonNeumannAlgebra M) :
    (U.conjOrderIso M).symm y = (U.conjSubalgebraEquiv M).symm y := rfl

/-- Transport a weight `φ : M → ℝ≥0∞` along a unitary equivalence `U : H₁ ≃ₗᵢ[ℂ] H₂` to
`U.conjVonNeumannAlgebra M`. -/
noncomputable def conjWeight (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (M : VonNeumannAlgebra H₁) (φ : M → ℝ≥0∞) : U.conjVonNeumannAlgebra M → ℝ≥0∞ :=
  fun y ↦ φ ((U.conjSubalgebraEquiv M).symm y)

@[simp]
theorem conjWeight_apply (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (M : VonNeumannAlgebra H₁) (φ : M → ℝ≥0∞) (y : U.conjVonNeumannAlgebra M) :
    U.conjWeight M φ y = φ ((U.conjSubalgebraEquiv M).symm y) := rfl

/-- Evaluating `U.conjWeight M φ` on a conjugated element recovers `φ`. -/
theorem conjWeight_conj (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (M : VonNeumannAlgebra H₁) (φ : M → ℝ≥0∞) (x : M) :
    U.conjWeight M φ (U.conjSubalgebraEquiv M x) = φ x := by
  simp

end UnitaryOrderAndWeight

end LinearIsometryEquiv

namespace VonNeumannAlgebra

section UnitaryTransfer

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private def liftLpTwoEquiv (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    lp (fun _ : ℕ ↦ H₁) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ H₂) 2 where
  toFun ξ := ⟨fun n ↦ U (ξ n), by
    apply memℓp_gen
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    simpa [U.norm_map] using (lp.memℓp ξ).summable h2⟩
  invFun η := ⟨fun n ↦ U.symm (η n), by
    apply memℓp_gen
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    simpa [U.symm.norm_map] using (lp.memℓp η).summable h2⟩
  left_inv ξ := lp.ext (funext fun n ↦ U.symm_apply_apply (ξ n))
  right_inv η := lp.ext (funext fun n ↦ U.apply_symm_apply (η n))
  map_add' ξ₁ ξ₂ := lp.ext (funext fun n ↦ map_add U (ξ₁ n) (ξ₂ n))
  map_smul' c ξ := lp.ext (funext fun n ↦ map_smul U c (ξ n))
  norm_map' ξ := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
    simp [U.norm_map]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
@[simp]
private lemma liftLpTwoEquiv_apply (U : H₁ ≃ₗᵢ[ℂ] H₂) (ξ : lp (fun _ : ℕ ↦ H₁) 2) (n : ℕ) :
    liftLpTwoEquiv U ξ n = U (ξ n) := rfl

omit [CompleteSpace H₁] [CompleteSpace H₂] in
@[simp]
private lemma liftLpTwoEquiv_symm_apply (U : H₁ ≃ₗᵢ[ℂ] H₂) (η : lp (fun _ : ℕ ↦ H₂) 2) (n : ℕ) :
    (liftLpTwoEquiv U).symm η n = U.symm (η n) := rfl

/-- Unitary conjugation `U.conjSubalgebraEquiv M` is continuous with respect to the ultraweak
topology. -/
lemma continuous_conjUltraweak (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : VonNeumannAlgebra H₁) :
    Continuous (fun x : Ultraweak M ↦
      Ultraweak.ofElem (U.conjSubalgebraEquiv M x.toElem)) := by
  rw [Ultraweak.isInducing_toUltraweakCLM.continuous_iff]
  refine ContinuousLinearMapUltraweak.continuous_of_continuous_inner_ampliation_apply fun ξ η ↦ ?_
  simp only [Function.comp_apply, Ultraweak.toUltraweakCLM_apply,
    LinearIsometryEquiv.conjSubalgebraEquiv_apply_coe]
  have heq : (fun x : Ultraweak M ↦
      ⟪η, lp.ampliation ℕ 2 (U.conjCLMStarAlgEquiv x.toElem) ξ⟫_ℂ) =
      (fun x : Ultraweak M ↦
        ⟪(liftLpTwoEquiv U).symm η,
          lp.ampliation ℕ 2 (x.toElem : H₁ →L[ℂ] H₁) ((liftLpTwoEquiv U).symm ξ)⟫_ℂ) := by
    ext x
    rw [lp.inner_ampliation_apply, lp.inner_ampliation_apply]
    refine tsum_congr fun n ↦ ?_
    simp only [LinearIsometryEquiv.conjCLMStarAlgEquiv_apply, liftLpTwoEquiv_symm_apply]
    have h1 := U.inner_map_eq_flip (U.symm (η n)) (U ((x.toElem : H₁ →L[ℂ] H₁) (U.symm (ξ n))))
    simpa only [U.apply_symm_apply, U.symm_apply_apply] using h1
  rw [heq]
  exact (ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply
    ((liftLpTwoEquiv U).symm ξ) ((liftLpTwoEquiv U).symm η)).comp
    Ultraweak.isInducing_toUltraweakCLM.continuous

/-- Inverse unitary conjugation `(U.conjSubalgebraEquiv M).symm` is continuous with respect to
the ultraweak topology. -/
lemma continuous_conjUltraweak_symm (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : VonNeumannAlgebra H₁) :
    Continuous (fun y : Ultraweak (U.conjVonNeumannAlgebra M) ↦
      Ultraweak.ofElem ((U.conjSubalgebraEquiv M).symm y.toElem)) := by
  rw [Ultraweak.isInducing_toUltraweakCLM.continuous_iff]
  refine ContinuousLinearMapUltraweak.continuous_of_continuous_inner_ampliation_apply fun ξ η ↦ ?_
  simp only [Function.comp_apply, Ultraweak.toUltraweakCLM_apply,
    LinearIsometryEquiv.conjSubalgebraEquiv_symm_apply_coe]
  have heq : (fun y : Ultraweak (U.conjVonNeumannAlgebra M) ↦
      ⟪η, lp.ampliation ℕ 2 (U.conjCLMStarAlgEquiv.symm y.toElem) ξ⟫_ℂ) =
      (fun y : Ultraweak (U.conjVonNeumannAlgebra M) ↦
        ⟪liftLpTwoEquiv U η,
          lp.ampliation ℕ 2 (y.toElem : H₂ →L[ℂ] H₂) (liftLpTwoEquiv U ξ)⟫_ℂ) := by
    ext y
    rw [lp.inner_ampliation_apply, lp.inner_ampliation_apply]
    refine tsum_congr fun n ↦ ?_
    simp only [LinearIsometryEquiv.conjCLMStarAlgEquiv_symm_apply, liftLpTwoEquiv_apply]
    exact (U.inner_map_eq_flip (η n) ((y.toElem : H₂ →L[ℂ] H₂) (U (ξ n)))).symm
  rw [heq]
  exact (ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply
    (liftLpTwoEquiv U ξ) (liftLpTwoEquiv U η)).comp
    Ultraweak.isInducing_toUltraweakCLM.continuous

end UnitaryTransfer

end VonNeumannAlgebra

namespace LinearIsometryEquiv

section UnitaryUltraweak

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Homeomorphism `Ultraweak M ≃ₜ Ultraweak (U.conjVonNeumannAlgebra M)` induced by a linear
isometric equivalence `U : H₁ ≃ₗᵢ[ℂ] H₂`. -/
noncomputable def conjUltraweakHomeomorph (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : VonNeumannAlgebra H₁) :
    VonNeumannAlgebra.Ultraweak M ≃ₜ
      VonNeumannAlgebra.Ultraweak (U.conjVonNeumannAlgebra M) where
  toFun x := VonNeumannAlgebra.Ultraweak.ofElem (U.conjSubalgebraEquiv M x.toElem)
  invFun y := VonNeumannAlgebra.Ultraweak.ofElem ((U.conjSubalgebraEquiv M).symm y.toElem)
  left_inv x :=
    VonNeumannAlgebra.Ultraweak.ext ((U.conjSubalgebraEquiv M).symm_apply_apply x.toElem)
  right_inv y :=
    VonNeumannAlgebra.Ultraweak.ext ((U.conjSubalgebraEquiv M).apply_symm_apply y.toElem)
  continuous_toFun := VonNeumannAlgebra.continuous_conjUltraweak U M
  continuous_invFun := VonNeumannAlgebra.continuous_conjUltraweak_symm U M

@[simp]
theorem conjUltraweakHomeomorph_apply (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : VonNeumannAlgebra H₁)
    (x : VonNeumannAlgebra.Ultraweak M) :
    U.conjUltraweakHomeomorph M x =
      VonNeumannAlgebra.Ultraweak.ofElem (U.conjSubalgebraEquiv M x.toElem) := rfl

@[simp]
theorem conjUltraweakHomeomorph_symm_apply (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : VonNeumannAlgebra H₁)
    (y : VonNeumannAlgebra.Ultraweak (U.conjVonNeumannAlgebra M)) :
    (U.conjUltraweakHomeomorph M).symm y =
      VonNeumannAlgebra.Ultraweak.ofElem ((U.conjSubalgebraEquiv M).symm y.toElem) := rfl

end UnitaryUltraweak

end LinearIsometryEquiv

namespace VonNeumannAlgebra

section UnitaryTransfer

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Unitary conjugation preserves `IsSubadditiveWeight`. -/
theorem isSubadditiveWeight_conjWeight (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : VonNeumannAlgebra H₁)
    {φ : M → ℝ≥0∞} (hφ : M.IsSubadditiveWeight φ) :
    (U.conjVonNeumannAlgebra M).IsSubadditiveWeight (U.conjWeight M φ) := by
  have h0 : U.conjSubalgebraEquiv M 0 = 0 := map_zero (U.conjSubalgebraEquiv M)
  have hnonneg : ∀ y : U.conjVonNeumannAlgebra M,
      0 ≤ y ↔ 0 ≤ (U.conjSubalgebraEquiv M).symm y := fun y ↦ by
    rw [← conjSubalgebraEquiv_le_iff U M 0 ((U.conjSubalgebraEquiv M).symm y),
      (U.conjSubalgebraEquiv M).apply_symm_apply, h0]
  refine ⟨by simp [hφ.map_zero], fun {y₁ y₂} hy₁ hy₂ ↦ ?_, fun {y₁ y₂} hy₁ hy₂ ↦ ?_,
    fun r {y} hy ↦ ?_⟩
  · have hy12 : U.conjSubalgebraEquiv M ((U.conjSubalgebraEquiv M).symm y₁) ≤
        U.conjSubalgebraEquiv M ((U.conjSubalgebraEquiv M).symm y₂) := by
      simpa using hy₂
    exact hφ.mono ((hnonneg y₁).mp hy₁) ((conjSubalgebraEquiv_le_iff U M _ _).mp hy12)
  · have hadd : (U.conjSubalgebraEquiv M).symm (y₁ + y₂) =
        (U.conjSubalgebraEquiv M).symm y₁ + (U.conjSubalgebraEquiv M).symm y₂ :=
      Subtype.ext (map_add U.conjCLMStarAlgEquiv.symm y₁.val y₂.val)
    rw [LinearIsometryEquiv.conjWeight_apply, hadd]
    exact hφ.map_add_le ((hnonneg y₁).mp hy₁) ((hnonneg y₂).mp hy₂)
  · have hsmul : (U.conjSubalgebraEquiv M).symm ((r : ℂ) • y) =
        (r : ℂ) • (U.conjSubalgebraEquiv M).symm y :=
      Subtype.ext (map_smul U.conjCLMStarAlgEquiv.symm (r : ℂ) y.val)
    rw [LinearIsometryEquiv.conjWeight_apply, hsmul]
    exact hφ.map_smul r ((hnonneg y).mp hy)

/-- Unitary conjugation preserves and reflects `IsSubadditiveWeight`. -/
theorem isSubadditiveWeight_conjWeight_iff (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : VonNeumannAlgebra H₁)
    {φ : M → ℝ≥0∞} :
    (U.conjVonNeumannAlgebra M).IsSubadditiveWeight (U.conjWeight M φ) ↔
      M.IsSubadditiveWeight φ := by
  refine ⟨fun hconj ↦ ?_, fun hφ ↦ isSubadditiveWeight_conjWeight U M hφ⟩
  have h0 : U.conjSubalgebraEquiv M 0 = 0 := map_zero (U.conjSubalgebraEquiv M)
  have hnonneg : ∀ x : M, 0 ≤ x ↔ 0 ≤ U.conjSubalgebraEquiv M x := fun x ↦ by
    rw [← conjSubalgebraEquiv_le_iff U M 0 x, h0]
  refine ⟨?_, fun {x₁ x₂} hx₁ hx₂ ↦ ?_, fun {x₁ x₂} hx₁ hx₂ ↦ ?_, fun r {x} hx ↦ ?_⟩
  · have hmap0 := hconj.map_zero
    rw [← h0, U.conjWeight_conj] at hmap0
    exact hmap0
  · have hm := hconj.mono ((hnonneg x₁).mp hx₁) ((conjSubalgebraEquiv_le_iff U M x₁ x₂).mpr hx₂)
    simpa only [U.conjWeight_conj] using hm
  · have hadd : U.conjSubalgebraEquiv M (x₁ + x₂) =
        U.conjSubalgebraEquiv M x₁ + U.conjSubalgebraEquiv M x₂ :=
      Subtype.ext (map_add U.conjCLMStarAlgEquiv x₁.val x₂.val)
    have ha := hconj.map_add_le ((hnonneg x₁).mp hx₁) ((hnonneg x₂).mp hx₂)
    rw [← hadd, U.conjWeight_conj, U.conjWeight_conj, U.conjWeight_conj] at ha
    exact ha
  · have hsmul : U.conjSubalgebraEquiv M ((r : ℂ) • x) =
        (r : ℂ) • U.conjSubalgebraEquiv M x :=
      Subtype.ext (map_smul U.conjCLMStarAlgEquiv (r : ℂ) x.val)
    have hs := hconj.map_smul r ((hnonneg x).mp hx)
    rw [← hsmul, U.conjWeight_conj, U.conjWeight_conj] at hs
    exact hs

/-- Unitary conjugation preserves `PreservesDirectedSuprema`. -/
theorem preservesDirectedSuprema_conjWeight (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : VonNeumannAlgebra H₁)
    {φ : M → ℝ≥0∞} (hφ : M.PreservesDirectedSuprema φ) :
    (U.conjVonNeumannAlgebra M).PreservesDirectedSuprema (U.conjWeight M φ) := by
  intro S y hne hpos hdir hlub
  let e : M ≃o U.conjVonNeumannAlgebra M := U.conjOrderIso M
  let S₁ : Set M := e.symm '' S
  have hS₁_ne : S₁.Nonempty := hne.image e.symm
  have hS₁_pos : ∀ s ∈ S₁, 0 ≤ s := by
    rintro _ ⟨t, ht, rfl⟩
    exact (map_le_map_iff e).mp (by simpa [e] using hpos t ht)
  have hS₁_dir : DirectedOn (· ≤ ·) S₁ := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    obtain ⟨t₃, ht₃, ht₁₃, ht₂₃⟩ := hdir t₁ ht₁ t₂ ht₂
    exact ⟨e.symm t₃, ⟨t₃, ht₃, rfl⟩, (map_le_map_iff e.symm).mpr ht₁₃,
      (map_le_map_iff e.symm).mpr ht₂₃⟩
  have hS₁_lub : IsLUB S₁ (e.symm y) :=
    (e.isLUB_image (s := S₁) (x := y)).mp (by simpa [S₁] using hlub)
  have hmain := hφ S₁ (e.symm y) hS₁_ne hS₁_pos hS₁_dir hS₁_lub
  change φ (e.symm y) = ⨆ s : S, φ (e.symm s.val)
  change φ (e.symm y) = ⨆ s : S₁, φ s.val at hmain
  rw [hmain]
  refine le_antisymm ?_ ?_
  · refine iSup_le ?_
    rintro ⟨_, t, ht, rfl⟩
    exact le_iSup (fun s : S ↦ φ (e.symm s.val)) ⟨t, ht⟩
  · refine iSup_le ?_
    rintro ⟨t, ht⟩
    exact le_iSup (fun s : S₁ ↦ φ s.val) ⟨e.symm t, t, ht, rfl⟩

/-- Unitary conjugation preserves and reflects `PreservesDirectedSuprema`. -/
theorem preservesDirectedSuprema_conjWeight_iff (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (M : VonNeumannAlgebra H₁) {φ : M → ℝ≥0∞} :
    (U.conjVonNeumannAlgebra M).PreservesDirectedSuprema (U.conjWeight M φ) ↔
      M.PreservesDirectedSuprema φ := by
  refine ⟨fun hconj ↦ ?_, fun hφ ↦ preservesDirectedSuprema_conjWeight U M hφ⟩
  intro S x hne hpos hdir hlub
  let e : M ≃o U.conjVonNeumannAlgebra M := U.conjOrderIso M
  let S₂ : Set (U.conjVonNeumannAlgebra M) := e '' S
  have hS₂_ne : S₂.Nonempty := hne.image e
  have hS₂_pos : ∀ t ∈ S₂, 0 ≤ t := by
    rintro _ ⟨s, hs, rfl⟩
    have h0 : e 0 = 0 := by simp [e]
    rw [← h0]
    exact (map_le_map_iff e).mpr (hpos s hs)
  have hS₂_dir : DirectedOn (· ≤ ·) S₂ := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    obtain ⟨s₃, hs₃, hs₁₃, hs₂₃⟩ := hdir s₁ hs₁ s₂ hs₂
    exact ⟨e s₃, ⟨s₃, hs₃, rfl⟩, (map_le_map_iff e).mpr hs₁₃, (map_le_map_iff e).mpr hs₂₃⟩
  have hS₂_lub : IsLUB S₂ (e x) :=
    (e.isLUB_image (s := S) (x := e x)).mpr ((e.symm_apply_apply x).symm ▸ hlub)
  have hmain := hconj S₂ (e x) hS₂_ne hS₂_pos hS₂_dir hS₂_lub
  have hex : U.conjWeight M φ (e x) = φ x := U.conjWeight_conj M φ x
  rw [hex] at hmain
  rw [hmain]
  refine le_antisymm ?_ ?_
  · refine iSup_le ?_
    rintro ⟨_, s, hs, rfl⟩
    have hes : U.conjWeight M φ (e s) = φ s := U.conjWeight_conj M φ s
    exact hes.le.trans (le_iSup (fun r : S ↦ φ r.val) ⟨s, hs⟩)
  · refine iSup_le ?_
    rintro ⟨s, hs⟩
    have hes : φ s = U.conjWeight M φ (e s) := (U.conjWeight_conj M φ s).symm
    exact hes.le.trans (le_iSup (fun t : S₂ ↦ U.conjWeight M φ t.val) ⟨e s, s, hs, rfl⟩)

/-- Unitary conjugation preserves `IsSigmaWeaklyLowerSemicontinuous`. -/
theorem isSigmaWeaklyLowerSemicontinuous_conjWeight (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : VonNeumannAlgebra H₁)
    {φ : M → ℝ≥0∞} (hφ : M.IsSigmaWeaklyLowerSemicontinuous φ) :
    (U.conjVonNeumannAlgebra M).IsSigmaWeaklyLowerSemicontinuous (U.conjWeight M φ) := by
  rw [isSigmaWeaklyLowerSemicontinuous_iff] at hφ ⊢
  have h0 : U.conjSubalgebraEquiv M 0 = 0 := map_zero (U.conjSubalgebraEquiv M)
  let g : {y : Ultraweak (U.conjVonNeumannAlgebra M) // 0 ≤ y.toElem} →
      {x : Ultraweak M // 0 ≤ x.toElem} :=
    fun y ↦ ⟨Ultraweak.ofElem ((U.conjSubalgebraEquiv M).symm y.val.toElem), by
      have hy0 := y.property
      rw [← conjSubalgebraEquiv_le_iff U M 0 ((U.conjSubalgebraEquiv M).symm y.val.toElem),
        (U.conjSubalgebraEquiv M).apply_symm_apply, h0]
      exact hy0⟩
  have hg_cont : Continuous g :=
    Continuous.subtype_mk ((continuous_conjUltraweak_symm U M).comp continuous_subtypeVal) _
  exact hφ.comp hg_cont

/-- Unitary conjugation preserves and reflects `IsSigmaWeaklyLowerSemicontinuous`. -/
theorem isSigmaWeaklyLowerSemicontinuous_conjWeight_iff (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (M : VonNeumannAlgebra H₁) {φ : M → ℝ≥0∞} :
    (U.conjVonNeumannAlgebra M).IsSigmaWeaklyLowerSemicontinuous (U.conjWeight M φ) ↔
      M.IsSigmaWeaklyLowerSemicontinuous φ := by
  refine ⟨fun hconj ↦ ?_, fun hφ ↦ isSigmaWeaklyLowerSemicontinuous_conjWeight U M hφ⟩
  rw [isSigmaWeaklyLowerSemicontinuous_iff] at hconj ⊢
  have h0 : U.conjSubalgebraEquiv M 0 = 0 := map_zero (U.conjSubalgebraEquiv M)
  let f : {x : Ultraweak M // 0 ≤ x.toElem} →
      {y : Ultraweak (U.conjVonNeumannAlgebra M) // 0 ≤ y.toElem} :=
    fun x ↦ ⟨Ultraweak.ofElem (U.conjSubalgebraEquiv M x.val.toElem), by
      rw [← h0, conjSubalgebraEquiv_le_iff]
      exact x.property⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk ((continuous_conjUltraweak U M).comp continuous_subtypeVal) _
  have hcomp := hconj.comp hf_cont
  simpa only [Function.comp_def, f, U.conjWeight_conj] using hcomp

private theorem countable_of_orthonormal_separable {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [TopologicalSpace.SeparableSpace E]
    {v : ι → E} (hv : Orthonormal ℂ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun i ↦ Metric.ball (v i) (1 / 2)) ?_
    (fun _ ↦ Metric.isOpen_ball)
    (fun _ ↦ Metric.nonempty_ball.mpr (by norm_num))
  intro i j hij
  change Disjoint (Metric.ball (v i) (1 / 2)) (Metric.ball (v j) (1 / 2))
  rw [Set.disjoint_left]
  intro z hzi hzj
  have hdist_lt : dist (v i) (v j) < 1 := by
    calc dist (v i) (v j) ≤ dist (v i) z + dist z (v j) := dist_triangle _ _ _
      _ = dist z (v i) + dist z (v j) := by rw [dist_comm]
      _ < 1 / 2 + 1 / 2 := add_lt_add hzi hzj
      _ = 1 := by norm_num
  have hdist_sq : dist (v i) (v j) ^ 2 = 2 := by
    rw [dist_eq_norm, sub_eq_add_neg, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (v i) (-v j)
        (by rw [inner_neg_right, hv.2 hij, neg_zero]),
      norm_neg, hv.1 i, hv.1 j]
    norm_num
  have hsq_lt : dist (v i) (v j) ^ 2 < 1 := by
    nlinarith [dist_nonneg (x := v i) (y := v j)]
  linarith

/-- Every separable infinite-dimensional complex Hilbert space admits a linear isometric equivalence
onto $\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem exists_linearIsometryEquiv_lp_two_of_separable_infiniteDimensional
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    Nonempty (H ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
  obtain ⟨w, b, hbw⟩ := exists_hilbertBasis ℂ H
  have horth : Orthonormal ℂ ((↑) : w → H) := by
    rw [← hbw]
    exact b.orthonormal
  have hcount : Countable w := countable_of_orthonormal_separable horth
  have hinf_w : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hfd_span : FiniteDimensional ℂ (Submodule.span ℂ w) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_coe_iff.mp hfin)
    have hclosed : IsClosed (Submodule.span ℂ w : Set H) :=
      Submodule.isClosed_of_finiteDimensional _
    have hrange : Set.range b = w := by
      rw [hbw]
      exact Subtype.range_coe
    have htop : Submodule.span ℂ w = ⊤ := by
      rw [← hclosed.submodule_topologicalClosure_eq, ← hrange]
      exact b.dense_span
    have hfd_top : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := htop ▸ hfd_span
    exact hinf (Module.Finite.equiv Submodule.topEquiv)
  let e : w ≃ ℕ := @Denumerable.eqv w
    (@Denumerable.ofEncodableOfInfinite w (@Encodable.ofCountable w hcount) hinf_w)
  let b' : HilbertBasis ℕ ℂ H :=
    HilbertBasis.mk (b.orthonormal.comp e.symm e.symm.injective) (by
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
      exact b.dense_span.ge)
  exact ⟨b'.repr⟩

end UnitaryTransfer

/-! ### Concrete Positive Witnesses -/

section ConcreteWitnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Vector weight `x ↦ ⟪ξ, x ξ⟫.re` on `M₊` (set to `⊤` off `M₊`), which is a $\sigma$-weakly
lower semi-continuous weight and hence preserves directed suprema. -/
noncomputable def vectorWeight (M : VonNeumannAlgebra H) (ξ : H) (x : M) : ℝ≥0∞ :=
  ⨅ (_ : 0 ≤ x), ENNReal.ofReal (⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ).re

@[simp]
theorem vectorWeight_apply_of_nonneg {M : VonNeumannAlgebra H} {ξ : H} {x : M} (hx : 0 ≤ x) :
    vectorWeight M ξ x = ENNReal.ofReal (⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ).re :=
  iInf_pos hx

/-- `vectorWeight M ξ` is an additive weight on `M`. -/
theorem isWeight_vectorWeight (M : VonNeumannAlgebra H) (ξ : H) :
    M.IsWeight (vectorWeight M ξ) := by
  refine ⟨by simp, fun {x y} hx hy ↦ ?_, fun r {x} hx ↦ ?_⟩
  · have hxy : 0 ≤ x + y := add_nonneg hx hy
    rw [vectorWeight_apply_of_nonneg hxy, vectorWeight_apply_of_nonneg hx,
      vectorWeight_apply_of_nonneg hy]
    have hre_x : 0 ≤ (⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ).re :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (Subtype.coe_le_coe.mpr hx)).re_inner_nonneg_right ξ
    have hre_y : 0 ≤ (⟪ξ, (y : H →L[ℂ] H) ξ⟫_ℂ).re :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (Subtype.coe_le_coe.mpr hy)).re_inner_nonneg_right ξ
    have hadd : (⟪ξ, ((x + y : M) : H →L[ℂ] H) ξ⟫_ℂ).re =
        (⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ).re + (⟪ξ, (y : H →L[ℂ] H) ξ⟫_ℂ).re := by
      simp [inner_add_right]
    rw [hadd, ENNReal.ofReal_add hre_x hre_y]
  · have hrx : 0 ≤ (r : ℂ) • x := nnreal_smul_nonneg_vn r hx
    rw [vectorWeight_apply_of_nonneg hrx, vectorWeight_apply_of_nonneg hx]
    have hin : (⟪ξ, (((r : ℂ) • x : M) : H →L[ℂ] H) ξ⟫_ℂ).re =
        (r : ℝ) * (⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ).re := by
      rw [SetLike.val_smul, smul_apply, inner_smul_right]
      simp
    rw [hin, ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- `vectorWeight M ξ` is $\sigma$-weakly lower semi-continuous on `M₊`. -/
theorem isSigmaWeaklyLowerSemicontinuous_vectorWeight (M : VonNeumannAlgebra H) (ξ : H) :
    M.IsSigmaWeaklyLowerSemicontinuous (vectorWeight M ξ) := by
  rw [isSigmaWeaklyLowerSemicontinuous_iff]
  have heq : (fun x : {y : Ultraweak M // 0 ≤ y.toElem} ↦ vectorWeight M ξ x.val.toElem) =
      fun x : {y : Ultraweak M // 0 ≤ y.toElem} ↦
        ENNReal.ofReal (⟪ξ, (x.val.toElem : H →L[ℂ] H) ξ⟫_ℂ).re := by
    ext ⟨y, hy⟩
    exact vectorWeight_apply_of_nonneg hy
  rw [heq]
  have hcont : Continuous (fun x : {y : Ultraweak M // 0 ≤ y.toElem} ↦
      ENNReal.ofReal (⟪ξ, (x.val.toElem : H →L[ℂ] H) ξ⟫_ℂ).re) := by
    refine ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp ?_)
    have hwot : Continuous (fun x : {y : Ultraweak M // 0 ≤ y.toElem} ↦
        ContinuousLinearMapWOT.ofCLM (x.val.toElem : H →L[ℂ] H)) :=
      ContinuousLinearMapUltraweak.continuous_toWOT.comp
        (Ultraweak.isInducing_toUltraweakCLM.continuous.comp continuous_subtypeVal)
    exact (ContinuousLinearMapWOT.continuous_inner_apply continuous_id ξ ξ).comp hwot
  exact hcont.lowerSemicontinuous

/-- `vectorWeight M ξ` preserves directed suprema on `M`. -/
theorem preservesDirectedSuprema_vectorWeight (M : VonNeumannAlgebra H) (ξ : H) :
    M.PreservesDirectedSuprema (vectorWeight M ξ) :=
  (isWeight_vectorWeight M ξ).isSubadditiveWeight
    |>.preservesDirectedSuprema_of_isSigmaWeaklyLowerSemicontinuous
      (isSigmaWeaklyLowerSemicontinuous_vectorWeight M ξ)

end ConcreteWitnesses

end VonNeumannAlgebra
