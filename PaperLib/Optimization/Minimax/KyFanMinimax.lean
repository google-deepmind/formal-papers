/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Analysis.Convex.StdSimplex
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace.Liminf
import TauCeti.Analysis.LocallyConvex.WeakSpace.Norm
import TauCeti.Analysis.LocallyConvex.WeakSpace.RestrictScalars
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Ky Fan's Minimax Inequality and Ghoussoub's Self-Dual Variational Principle

This module develops the finite-dimensional Knaster--Kuratowski--Mazurkiewicz (KKM) lemma on the
standard probability simplex, Ky Fan's minimax inequality on nonempty compact convex subsets of
arbitrary real topological vector spaces, weak compactness of closed balls in real Hilbert spaces,
and Ghoussoub's self-dual variational principle for nonlinear operators on real Hilbert spaces
(N. Ghoussoub, *Self-Dual Partial Differential Systems and Their Variational Principles*, Springer,
2009, Theorem 12.3).

## Main declarations

* `Optimization.kkm_stdSimplex`, `Optimization.kkm_stdSimplex_of_convexHull`:
  Knaster--Kuratowski--Mazurkiewicz (KKM) closed-cover intersection theorems on the weight simplex
  `Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)`, proved via Schauder's fixed
  point theorem (`TauCeti.schauderFixedPoint_compactConvex`).
* `Optimization.kyFan_minimax_inequality`, `Optimization.kyFan_minimax_inequality_of_concaveOn`:
  Ky Fan's minimax inequality for real-valued kernels that are lower semicontinuous in the first
  variable, quasiconcave (or concave) in the second variable, and nonpositive on the diagonal,
  on a nonempty compact convex subset of an arbitrary real topological vector space.
* `Optimization.isCompact_toWeakSpace_closedBall_hilbert`: weak compactness of every closed ball
  `Metric.closedBall (0 : H) R` in a real Hilbert space `H`.
* `Optimization.IsWeaklyRegularOnBalls`, `Optimization.isWeaklyRegularOnBalls_def`,
  `Optimization.isWeaklyRegularOnBalls_iff`, `Optimization.IsWeaklyRegularOnBalls.of_weak`,
  `Optimization.IsWeaklyRegularOnBalls.of_seq_separable`: weak regularity on norm balls for a
  nonlinear operator `Λ : H → StrongDual ℝ H`, together with global weak-regularity and
  separable-Hilbert sequential weak-continuity/weak-l.s.c. criteria.
* `Optimization.ghoussoubKernel`, `Optimization.ghoussoubKernel_def`,
  `Optimization.ghoussoubKernel_self`, `Optimization.ghoussoubFunctional`,
  `Optimization.ghoussoubFunctional_def`,
  `Optimization.ghoussoubFunctional_eq_add_fenchelConjugate`,
  `Optimization.ghoussoubFunctional_nonneg`, `Optimization.ghoussoubFunctional_eq_zero_iff`:
  the Ghoussoub minimax kernel and self-dual functional, its representation via the
  Legendre--Fenchel conjugate `TauCeti.fenchelConjugate`, nonnegativity, and zero-level
  equivalence with the subdifferential inclusion
  `-Λ u ∈ TauCeti.subdifferential (topDualPairing ℝ H).flip (fun v ↦ (φ v : EReal)) u`.
* `Optimization.ghoussoub_selfDual_minimization`,
  `Optimization.ghoussoub_selfDual_minimization_of_tendsto_cobounded`: Ghoussoub's self-dual
  variational principle on real Hilbert spaces under ball-coercivity and cobounded coercivity.
* `Optimization.exists_ghoussoub_selfDual_witness_l2`,
  `Optimization.not_ghoussoub_without_coercivity`: an infinite-dimensional nonlinear witness on
  `lp (fun _ : ℕ ↦ ℝ) 2` and a sharpness counterexample on `ℝ` without coercivity.

## References

* I. Bailleul, H. Eulry, T. Robert, *Variational methods for some singular stochastic elliptic
  PDEs*, arXiv:2202.09628 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped Convexity

namespace Optimization

/-! ### Knaster--Kuratowski--Mazurkiewicz (KKM) lemma on the standard simplex -/

section KKMLemma

/-- **Knaster--Kuratowski--Mazurkiewicz (KKM) lemma on the standard simplex**: let `n > 0` and
let `C : Fin n → Set (Fin n → ℝ)` be closed sets such that every point `x` of the standard
probability simplex `Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)` lies in
`⋃ i ∈ {i | 0 < x i}, C i`. Then the simplex intersects `⋂ i, C i`. -/
theorem kkm_stdSimplex {n : ℕ} [NeZero n] {C : Fin n → Set (Fin n → ℝ)}
    (hclosed : ∀ i, IsClosed (C i))
    (hcov : ∀ x ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights),
      x ∈ ⋃ i ∈ {i : Fin n | 0 < x i}, C i) :
    (Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) ∩ ⋂ i, C i).Nonempty := by
  let S : Set (Fin n → ℝ) := Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)
  have hS_comp : IsCompact S :=
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous
  have hS_conv : Convex ℝ S := Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin n)
  have hS_ne : S.Nonempty := ⟨⇑(Convexity.StdSimplex.single (0 : Fin n)).weights, ⟨_, rfl⟩⟩
  have hne : ∀ i : Fin n, (C i).Nonempty := fun i ↦ by
    let e : Fin n → ℝ := ⇑(Convexity.StdSimplex.single i).weights
    have heS : e ∈ S := ⟨Convexity.StdSimplex.single i, rfl⟩
    obtain ⟨j, hjpos, hjC⟩ := Set.mem_iUnion₂.mp (hcov e heS)
    have hji : j = i := by
      by_contra hne
      have : e j = 0 := by
        simpa [e] using Finsupp.single_eq_of_ne hne (b := (1 : ℝ))
      exact absurd hjpos (by simp [this])
    exact ⟨e, hji ▸ hjC⟩
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  let g : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ Metric.infDist x (C i)
  have hg_nonneg : ∀ i x, 0 ≤ g i x := fun _ _ ↦ Metric.infDist_nonneg
  have hsum_pos : ∀ x ∈ S, 0 < ∑ j : Fin n, g j x := fun x hxS ↦ by
    have hnn : 0 ≤ ∑ j : Fin n, g j x := Finset.sum_nonneg fun j _ ↦ hg_nonneg j x
    refine lt_of_le_of_ne hnn fun hzero ↦ ?_
    have hall : ∀ j : Fin n, g j x = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hg_nonneg k x).mp hzero.symm j (Finset.mem_univ j)
    have hx_inter : x ∈ S ∩ ⋂ j, C j :=
      ⟨hxS, Set.mem_iInter.mpr fun j ↦ ((hclosed j).mem_iff_infDist_zero (hne j)).mpr (hall j)⟩
    rw [h_empty] at hx_inter
    exact hx_inter
  let fVal : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ g i x / ∑ j : Fin n, g j x
  have hf_mem : ∀ x ∈ S, fVal x ∈ S := fun x hxS ↦ by
    rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
    refine ⟨fun i ↦ div_nonneg (hg_nonneg i x) (hsum_pos x hxS).le, ?_⟩
    simp only [fVal, ← Finset.sum_div]
    exact div_self (hsum_pos x hxS).ne'
  let f : C(S, S) :=
    { toFun := fun x ↦ ⟨fVal x.val, hf_mem x.val x.property⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
        exact ((Metric.continuous_infDist_pt (C i)).comp continuous_subtypeVal).div
          (continuous_finsetSum _ fun j _ ↦
            (Metric.continuous_infDist_pt (C j)).comp continuous_subtypeVal)
          fun x ↦ (hsum_pos x.val x.property).ne' }
  obtain ⟨⟨xStar, hxStarS⟩, hfix⟩ :=
    TauCeti.schauderFixedPoint_compactConvex hS_comp hS_conv hS_ne f
  obtain ⟨i₀, hi₀_pos, hi₀_mem⟩ := Set.mem_iUnion₂.mp (hcov xStar hxStarS)
  have hgi₀ : g i₀ xStar = 0 := ((hclosed i₀).mem_iff_infDist_zero (hne i₀)).mp hi₀_mem
  have hfix_val : fVal xStar i₀ = xStar i₀ := congrFun (congrArg Subtype.val hfix.eq) i₀
  have hxStar_zero : xStar i₀ = 0 := by
    rw [← hfix_val]
    simp [fVal, hgi₀]
  exact lt_irrefl (0 : ℝ) (hxStar_zero ▸ hi₀_pos)

/-- **KKM lemma in convex-hull face form**: if `C : Fin n → Set (Fin n → ℝ)` is a family of closed
sets such that for every nonempty `I : Finset (Fin n)` the simplicial face spanned by
`{Pi.single i 1 | i ∈ I}` is covered by `⋃ i ∈ I, C i`, then the standard probability simplex
intersects `⋂ i, C i`. -/
theorem kkm_stdSimplex_of_convexHull {n : ℕ} [NeZero n] {C : Fin n → Set (Fin n → ℝ)}
    (hclosed : ∀ i, IsClosed (C i))
    (hface : ∀ I : Finset (Fin n), I.Nonempty →
      convexHull ℝ ((fun i : Fin n ↦ Pi.single i (1 : ℝ)) '' (I : Set (Fin n))) ⊆
        ⋃ i ∈ I, C i) :
    (Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) ∩ ⋂ i, C i).Nonempty := by
  refine kkm_stdSimplex hclosed fun x hxS ↦ ?_
  obtain ⟨hx0, hx1⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hxS
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < x i
  have hI_sum : ∑ i ∈ I, x i = 1 := by
    rw [← hx1, ← Finset.sum_subset (Finset.subset_univ I)]
    intro i _ hi
    exact le_antisymm (not_lt.mp (by simpa [I] using hi)) (hx0 i)
  have hI_ne : I.Nonempty := Finset.nonempty_of_sum_ne_zero (hI_sum.trans_ne one_ne_zero)
  have hx_face : x ∈ convexHull ℝ ((fun i : Fin n ↦ Pi.single i (1 : ℝ)) '' (I : Set (Fin n))) := by
    rw [TauCeti.mem_convexHull_pi_single_iff]
    refine ⟨hxS, fun i hi ↦ ?_⟩
    exact le_antisymm (not_lt.mp (by simpa [I] using hi)) (hx0 i)
  obtain ⟨i, hiI, hxi⟩ := Set.mem_iUnion₂.mp (hface I hI_ne hx_face)
  exact Set.mem_iUnion₂.mpr ⟨i, (Finset.mem_filter.mp hiI).2, hxi⟩

end KKMLemma

/-! ### Ky Fan's minimax inequality on compact convex subsets of topological vector spaces -/

section KyFanMinimax

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- **Ky Fan's minimax inequality**: let `K` be a nonempty compact convex subset of a real
topological vector space `E`, and let `M : E → E → ℝ` satisfy:
1. `u ↦ M u v` is lower semicontinuous on `K` for every `v ∈ K`;
2. `v ↦ M u v` is quasiconcave on `K` for every `u ∈ K`;
3. `M u u ≤ 0` for every `u ∈ K`.

Then there exists `u₀ ∈ K` such that `M u₀ v ≤ 0` for all `v ∈ K`. -/
theorem kyFan_minimax_inequality {K : Set E} (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact K) {M : E → E → ℝ}
    (hlsc : ∀ v ∈ K, LowerSemicontinuousOn (fun u ↦ M u v) K)
    (hqconc : ∀ u ∈ K, QuasiconcaveOn ℝ K (fun v ↦ M u v))
    (hdiag : ∀ u ∈ K, M u u ≤ 0) :
    ∃ u₀ ∈ K, ∀ v ∈ K, M u₀ v ≤ 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have : Nonempty K := hK_ne.to_subtype
  let F : K → Set K := fun v ↦ {u : K | M u.val v.val ≤ 0}
  have hF_closed : ∀ v : K, IsClosed (F v) := fun v ↦ by
    have heq : F v = (K.domRestrict (fun u ↦ M u v.val)) ⁻¹' Set.Iic (0 : ℝ) := rfl
    rw [heq]
    exact (lowerSemicontinuous_restrict_iff.mpr (hlsc v.val v.property)).isClosed_preimage 0
  have hF_fip : ∀ t : Finset K, (⋂ v ∈ t, F v).Nonempty := fun t ↦ by
    rcases t.eq_empty_or_nonempty with rfl | ht_ne
    · rcases hK_ne with ⟨u₀, hu₀⟩
      exact ⟨⟨u₀, hu₀⟩, by simp⟩
    · classical
      let n : ℕ := t.card
      have hn_pos : 0 < n := Finset.card_pos.mpr ht_ne
      have : NeZero n := ⟨hn_pos.ne'⟩
      let e : Fin n ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
      let v : Fin n → E := fun i ↦ (e i).val.val
      have hvK : ∀ i : Fin n, v i ∈ K := fun i ↦ (e i).val.property
      let φ : (Fin n → ℝ) → E := fun w ↦ ∑ i, w i • v i
      have hφ_cont : Continuous φ :=
        continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const
      let S : Set (Fin n → ℝ) :=
        Set.range (fun s : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑s.weights)
      have hS_comp : IsCompact S :=
        isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous
      have hφ_maps : ∀ w ∈ S, φ w ∈ K := fun w hw ↦ by
        obtain ⟨hw0, hw1⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hw
        exact hK_conv.sum_mem (fun i _ ↦ hw0 i) hw1 (fun i _ ↦ hvK i)
      let φK : S → K := fun w ↦ ⟨φ w.val, hφ_maps w.val w.property⟩
      have hφK_cont : Continuous φK :=
        (hφ_cont.comp continuous_subtypeVal).subtype_mk _
      let C : Fin n → Set (Fin n → ℝ) := fun i ↦ {w ∈ S | M (φ w) (v i) ≤ 0}
      have hC_closed : ∀ i : Fin n, IsClosed (C i) := fun i ↦ by
        have hC_eq : C i = ((↑) : S → Fin n → ℝ) '' (φK ⁻¹' F (e i).val) := by
          ext w
          simp only [C, F, φK, v, Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq,
            Subtype.exists, exists_and_right, exists_eq_right]
          tauto
        rw [hC_eq]
        have : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
        exact (((hF_closed (e i).val).preimage hφK_cont).isCompact.image
          continuous_subtypeVal).isClosed
      have hC_cov : ∀ w ∈ S, w ∈ ⋃ i ∈ {i : Fin n | 0 < w i}, C i := fun w hw ↦ by
        obtain ⟨hw0, hw1⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hw
        let I : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < w i
        have hI_sum : ∑ i ∈ I, w i = 1 := by
          rw [← hw1, ← Finset.sum_subset (Finset.subset_univ I)]
          intro i _ hi
          exact le_antisymm (not_lt.mp (by simpa [I] using hi)) (hw0 i)
        have hφ_I : φ w = ∑ i ∈ I, w i • v i := by
          dsimp only [φ]
          rw [← Finset.sum_subset (Finset.subset_univ I)]
          intro i _ hi
          have hwi0 : w i = 0 := le_antisymm (not_lt.mp (by simpa [I] using hi)) (hw0 i)
          simp [hwi0]
        by_contra hnot
        have hpos : ∀ i ∈ I, 0 < M (φ w) (v i) := fun i hi ↦ by
          have hi_pos : 0 < w i := (Finset.mem_filter.mp hi).2
          have hnotC : w ∉ C i := fun hmem ↦ hnot (Set.mem_iUnion₂.mpr ⟨i, hi_pos, hmem⟩)
          exact lt_of_not_ge fun hle ↦ hnotC ⟨hw, hle⟩
        have hpos_conv : Convex ℝ {y ∈ K | 0 < M (φ w) y} :=
          (hqconc (φ w) (hφ_maps w hw)).convex_gt 0
        have hmem_pos : ∑ i ∈ I, w i • v i ∈ {y ∈ K | 0 < M (φ w) y} :=
          hpos_conv.sum_mem (fun i _ ↦ hw0 i) hI_sum fun i hi ↦ ⟨hvK i, hpos i hi⟩
        have hlt : 0 < M (φ w) (φ w) := hφ_I.symm ▸ hmem_pos.2
        exact not_lt_of_ge (hdiag (φ w) (hφ_maps w hw)) hlt
      obtain ⟨wStar, hwStarS, hwStar_inter⟩ := kkm_stdSimplex hC_closed hC_cov
      refine ⟨φK ⟨wStar, hwStarS⟩, Set.mem_iInter₂.mpr fun x hxt ↦ ?_⟩
      let i : Fin n := e.symm ⟨x, hxt⟩
      have hwi : wStar ∈ C i := Set.mem_iInter.mp hwStar_inter i
      have hvi : v i = x.val := by simp [v, i]
      simpa [F, φK, hvi] using hwi.2
  obtain ⟨⟨u₀, hu₀K⟩, hu₀_inter⟩ := CompactSpace.iInter_nonempty hF_closed hF_fip
  exact ⟨u₀, hu₀K, fun v hv ↦ Set.mem_iInter.mp hu₀_inter ⟨v, hv⟩⟩

/-- **Ky Fan's minimax inequality for concave kernels**: specialization of
`Optimization.kyFan_minimax_inequality` when `v ↦ M u v` is concave on `K`. -/
theorem kyFan_minimax_inequality_of_concaveOn {K : Set E} (hK_ne : K.Nonempty)
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) {M : E → E → ℝ}
    (hlsc : ∀ v ∈ K, LowerSemicontinuousOn (fun u ↦ M u v) K)
    (hconc : ∀ u ∈ K, ConcaveOn ℝ K (fun v ↦ M u v))
    (hdiag : ∀ u ∈ K, M u u ≤ 0) :
    ∃ u₀ ∈ K, ∀ v ∈ K, M u₀ v ≤ 0 :=
  kyFan_minimax_inequality hK_ne hK_conv hK_comp hlsc (fun u hu ↦ (hconc u hu).quasiconcaveOn) hdiag

end KyFanMinimax

/-! ### Weak compactness of closed balls in real Hilbert spaces -/

section HilbertWeakCompact

/-- Every closed ball `Metric.closedBall (0 : H) R` in a real Hilbert space `H` is compact in the
weak topology `WeakSpace ℝ H`. -/
theorem isCompact_toWeakSpace_closedBall_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (R : ℝ) :
    IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R) :=
  TauCeti.isCompact_toWeakSpace_closedBall
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 R

end HilbertWeakCompact

/-! ### Weak regularity on balls and Ghoussoub's functional -/

section WeakRegularity

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A nonlinear operator `Λ : H → StrongDual ℝ H` is *weakly regular on balls* if for every
radius `R ≥ 0`:
1. for every `v : H`, `x ↦ Λ (x.symm) v` is weakly continuous on `closedBall 0 R`;
2. `x ↦ Λ (x.symm) (x.symm)` is weakly lower semicontinuous on `closedBall 0 R`. -/
def IsWeaklyRegularOnBalls (Λ : H → StrongDual ℝ H) : Prop :=
  ∀ R : ℝ, 0 ≤ R →
    (∀ v : H, ContinuousOn (fun x : WeakSpace ℝ H ↦ Λ ((toWeakSpace ℝ H).symm x) v)
      (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R)) ∧
    LowerSemicontinuousOn
      (fun x : WeakSpace ℝ H ↦ Λ ((toWeakSpace ℝ H).symm x) ((toWeakSpace ℝ H).symm x))
      (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R)

/-- Definitional equality for `Optimization.IsWeaklyRegularOnBalls`. -/
theorem isWeaklyRegularOnBalls_def (Λ : H → StrongDual ℝ H) :
    IsWeaklyRegularOnBalls Λ =
      (∀ R : ℝ, 0 ≤ R →
        (∀ v : H, ContinuousOn (fun x : WeakSpace ℝ H ↦ Λ ((toWeakSpace ℝ H).symm x) v)
          (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R)) ∧
        LowerSemicontinuousOn
          (fun x : WeakSpace ℝ H ↦ Λ ((toWeakSpace ℝ H).symm x) ((toWeakSpace ℝ H).symm x))
          (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R)) := by rfl

/-- Characterization of `Optimization.IsWeaklyRegularOnBalls`. -/
@[simp, grind =]
theorem isWeaklyRegularOnBalls_iff {Λ : H → StrongDual ℝ H} :
    IsWeaklyRegularOnBalls Λ ↔
      ∀ R : ℝ, 0 ≤ R →
        (∀ v : H, ContinuousOn (fun x : WeakSpace ℝ H ↦ Λ ((toWeakSpace ℝ H).symm x) v)
          (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R)) ∧
        LowerSemicontinuousOn
          (fun x : WeakSpace ℝ H ↦ Λ ((toWeakSpace ℝ H).symm x) ((toWeakSpace ℝ H).symm x))
          (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R) := by exact Iff.rfl

/-- Global weak-to-weak* continuity and global weak lower semicontinuity of the diagonal pairing
imply `Optimization.IsWeaklyRegularOnBalls`. -/
theorem IsWeaklyRegularOnBalls.of_weak {Λ : H → StrongDual ℝ H}
    (hcont : ∀ v : H, Continuous (fun x : WeakSpace ℝ H ↦ Λ ((toWeakSpace ℝ H).symm x) v))
    (hlsc : LowerSemicontinuous
      (fun x : WeakSpace ℝ H ↦ Λ ((toWeakSpace ℝ H).symm x) ((toWeakSpace ℝ H).symm x))) :
    IsWeaklyRegularOnBalls Λ :=
  fun _ _ ↦ ⟨fun v ↦ (hcont v).continuousOn, hlsc.lowerSemicontinuousOn _⟩

end WeakRegularity

section WeakRegularitySeparable

/-- On a separable real Hilbert space, sequential weak-to-weak* continuity and sequential weak
lower semicontinuity of `u ↦ Λ u u` imply `Optimization.IsWeaklyRegularOnBalls Λ`. -/
theorem IsWeaklyRegularOnBalls.of_seq_separable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {Λ : H → StrongDual ℝ H}
    (hseq_cont : ∀ (u : ℕ → H) (u₀ : H),
      Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H u₀)) →
        ∀ v : H, Tendsto (fun n ↦ Λ (u n) v) atTop (𝓝 (Λ u₀ v)))
    (hseq_lsc : ∀ (u : ℕ → H) (u₀ : H),
      Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H u₀)) →
        (Λ u₀ u₀ : EReal) ≤ liminf (fun n ↦ (Λ (u n) (u n) : EReal)) atTop) :
    IsWeaklyRegularOnBalls Λ := by
  intro R _
  let K : Set (WeakSpace ℝ H) := toWeakSpace ℝ H '' Metric.closedBall (0 : H) R
  have hK_comp : IsCompact K := isCompact_toWeakSpace_closedBall_hilbert R
  have hK_sep : TopologicalSpace.IsSeparable (Metric.closedBall (0 : H) R) :=
    TopologicalSpace.IsSeparable.of_separableSpace _
  have : TopologicalSpace.MetrizableSpace K :=
    TauCeti.metrizableSpace_toWeakSpace_of_isSeparable_of_isCompact hK_sep hK_comp
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine SeqContinuous.continuous fun x a hx ↦ ?_
    have hweak : Tendsto (fun n ↦ toWeakSpace ℝ H ((toWeakSpace ℝ H).symm (x n).val)) atTop
        (𝓝 (toWeakSpace ℝ H ((toWeakSpace ℝ H).symm a.val))) := by
      simp only [LinearEquiv.apply_symm_apply]
      exact (continuous_subtypeVal.tendsto a).comp hx
    exact hseq_cont (fun n ↦ (toWeakSpace ℝ H).symm (x n).val)
      ((toWeakSpace ℝ H).symm a.val) hweak v
  · rw [← lowerSemicontinuous_restrict_iff, lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    refine IsSeqClosed.isClosed fun x a hx hxa ↦ ?_
    have hweak : Tendsto (fun n ↦ toWeakSpace ℝ H ((toWeakSpace ℝ H).symm (x n).val)) atTop
        (𝓝 (toWeakSpace ℝ H ((toWeakSpace ℝ H).symm a.val))) := by
      simp only [LinearEquiv.apply_symm_apply]
      exact (continuous_subtypeVal.tendsto a).comp hxa
    have hle_liminf :=
      hseq_lsc (fun n ↦ (toWeakSpace ℝ H).symm (x n).val) ((toWeakSpace ℝ H).symm a.val) hweak
    have hliminf_le : liminf (fun n ↦ (Λ ((toWeakSpace ℝ H).symm (x n).val)
        ((toWeakSpace ℝ H).symm (x n).val) : EReal)) atTop ≤ (c : EReal) :=
      liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr (hx n))
    exact EReal.coe_le_coe_iff.mp (hle_liminf.trans hliminf_le)

end WeakRegularitySeparable

section GhoussoubFunctional

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Ghoussoub's minimax kernel `M(u, v) = Λ u (u - v) + φ u - φ v`. -/
def ghoussoubKernel (φ : H → ℝ) (Λ : H → StrongDual ℝ H) (u v : H) : ℝ :=
  Λ u (u - v) + φ u - φ v

/-- Definitional equality for `Optimization.ghoussoubKernel`. -/
theorem ghoussoubKernel_def (φ : H → ℝ) (Λ : H → StrongDual ℝ H) (u v : H) :
    ghoussoubKernel φ Λ u v = Λ u (u - v) + φ u - φ v := by rfl

/-- The Ghoussoub kernel vanishes along the diagonal. -/
@[simp, grind =]
theorem ghoussoubKernel_self (φ : H → ℝ) (Λ : H → StrongDual ℝ H) (u : H) :
    ghoussoubKernel φ Λ u u = 0 := by
  simp [ghoussoubKernel]

/-- Ghoussoub's self-dual variational functional
`I(u) = ⨆ v : H, (Λ u (u - v) + φ u - φ v : EReal)`. -/
noncomputable def ghoussoubFunctional (φ : H → ℝ) (Λ : H → StrongDual ℝ H) (u : H) : EReal :=
  ⨆ v : H, (ghoussoubKernel φ Λ u v : EReal)

/-- Definitional equality for `Optimization.ghoussoubFunctional`. -/
theorem ghoussoubFunctional_def (φ : H → ℝ) (Λ : H → StrongDual ℝ H) (u : H) :
    ghoussoubFunctional φ Λ u = ⨆ v : H, (ghoussoubKernel φ Λ u v : EReal) := by rfl

/-- Representation of `Optimization.ghoussoubFunctional` via the Legendre--Fenchel conjugate:
`ghoussoubFunctional φ Λ u = φ u + φ⋆ (-Λ u) + Λ u u`. -/
theorem ghoussoubFunctional_eq_add_fenchelConjugate (φ : H → ℝ) (Λ : H → StrongDual ℝ H) (u : H) :
    ghoussoubFunctional φ Λ u =
      (φ u : EReal) +
        TauCeti.fenchelConjugate (topDualPairing ℝ H).flip (fun v ↦ (φ v : EReal)) (-Λ u) +
        (Λ u u : EReal) := by
  have hterm : ∀ v : H, (ghoussoubKernel φ Λ u v : EReal) =
      (((topDualPairing ℝ H).flip v (-Λ u) : EReal) - (φ v : EReal)) -
        (-(φ u + Λ u u) : ℝ) := fun v ↦ by
    simp only [ghoussoubKernel, LinearMap.flip_apply, topDualPairing_apply, neg_apply, map_sub]
    norm_cast
    ring
  have hsup : (⨆ v : H, (ghoussoubKernel φ Λ u v : EReal)) =
      (⨆ v : H, (((topDualPairing ℝ H).flip v (-Λ u) : EReal) - (φ v : EReal))) -
        ((-(φ u + Λ u u) : ℝ) : EReal) := by
    simp_rw [hterm]
    refine le_antisymm (iSup_le fun v ↦ EReal.sub_le_sub
      (le_iSup (fun w : H ↦ ((topDualPairing ℝ H).flip w (-Λ u) : EReal) - (φ w : EReal)) v)
      le_rfl) ?_
    rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
    refine iSup_le fun v ↦ ?_
    rw [← EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
    exact le_iSup (fun w : H ↦
      (((topDualPairing ℝ H).flip w (-Λ u) : EReal) - (φ w : EReal)) -
        ((-(φ u + Λ u u) : ℝ) : EReal)) v
  rw [ghoussoubFunctional_def, hsup, ← TauCeti.fenchelConjugate_apply, sub_eq_add_neg,
    ← EReal.coe_neg, neg_neg, EReal.coe_add]
  ac_rfl

/-- Ghoussoub's self-dual functional is everywhere nonnegative. -/
theorem ghoussoubFunctional_nonneg (φ : H → ℝ) (Λ : H → StrongDual ℝ H) (u : H) :
    0 ≤ ghoussoubFunctional φ Λ u := by
  have h0 : ((0 : ℝ) : EReal) = (ghoussoubKernel φ Λ u u : EReal) := by simp
  rw [ghoussoubFunctional_def]
  exact h0.le.trans (le_iSup (fun v ↦ (ghoussoubKernel φ Λ u v : EReal)) u)

/-- Zero-level characterization of Ghoussoub's self-dual functional:
`ghoussoubFunctional φ Λ u = 0` if and only if `-Λ u ∈ ∂φ(u)`. -/
theorem ghoussoubFunctional_eq_zero_iff (φ : H → ℝ) (Λ : H → StrongDual ℝ H) (u : H) :
    ghoussoubFunctional φ Λ u = 0 ↔
      -Λ u ∈ TauCeti.subdifferential (topDualPairing ℝ H).flip (fun v ↦ (φ v : EReal)) u := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro h v
    have hle : (ghoussoubKernel φ Λ u v : EReal) ≤ 0 := by
      rw [← h, ghoussoubFunctional_def]
      exact le_iSup (fun w ↦ (ghoussoubKernel φ Λ u w : EReal)) v
    have hreal : ghoussoubKernel φ Λ u v ≤ 0 := EReal.coe_le_coe_iff.mp hle
    simp only [ghoussoubKernel, map_sub] at hreal
    rw [LinearMap.flip_apply, topDualPairing_apply, neg_apply, map_sub]
    linarith
  · intro h
    refine le_antisymm ?_ (ghoussoubFunctional_nonneg φ Λ u)
    rw [ghoussoubFunctional_def]
    refine iSup_le fun v ↦ ?_
    have hv := h v
    rw [LinearMap.flip_apply, topDualPairing_apply, neg_apply, map_sub] at hv
    have hreal : ghoussoubKernel φ Λ u v ≤ 0 := by
      simp only [ghoussoubKernel, map_sub]
      linarith
    exact EReal.coe_le_coe_iff.mpr hreal

end GhoussoubFunctional

/-! ### Ghoussoub's self-dual variational principle on real Hilbert spaces -/

section GhoussoubSelfDual

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Ghoussoub's self-dual variational principle** (Ghoussoub 2009, Theorem 12.3): let `H` be a
real Hilbert space, `φ : H → ℝ` be convex and lower semicontinuous, and `Λ : H → StrongDual ℝ H`
be weakly regular on balls. Under the coercivity bound
`∃ R₀ > 0, ∀ u, R₀ ≤ ‖u‖ → φ 0 < φ u + Λ u u`, there exists `u₀ : H` such that
`ghoussoubFunctional φ Λ u₀ = 0` and `-Λ u₀ ∈ ∂φ(u₀)`. -/
theorem ghoussoub_selfDual_minimization {φ : H → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_lsc : LowerSemicontinuous φ) {Λ : H → StrongDual ℝ H} (hΛ : IsWeaklyRegularOnBalls Λ)
    (hcoerc : ∃ R₀ > 0, ∀ u : H, R₀ ≤ ‖u‖ → φ 0 < φ u + Λ u u) :
    ∃ u₀ : H, ghoussoubFunctional φ Λ u₀ = 0 ∧
      -Λ u₀ ∈ TauCeti.subdifferential (topDualPairing ℝ H).flip (fun v ↦ (φ v : EReal)) u₀ := by
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := hcoerc
  set R : ℝ := R₀ + 1
  have hR_pos : 0 < R := by linarith
  let K : Set (WeakSpace ℝ H) := toWeakSpace ℝ H '' Metric.closedBall (0 : H) R
  have hK_ne : K.Nonempty := ⟨toWeakSpace ℝ H 0, 0, Metric.mem_closedBall_self hR_pos.le, rfl⟩
  have hK_conv : Convex ℝ K :=
    (convex_closedBall (0 : H) R).linear_image (toWeakSpace ℝ H).toLinearMap
  have hK_comp : IsCompact K := isCompact_toWeakSpace_closedBall_hilbert R
  let M : WeakSpace ℝ H → WeakSpace ℝ H → ℝ := fun x y ↦
    ghoussoubKernel φ Λ ((toWeakSpace ℝ H).symm x) ((toWeakSpace ℝ H).symm y)
  have hφ_wlsc : LowerSemicontinuous (fun x : WeakSpace ℝ H ↦ φ ((toWeakSpace ℝ H).symm x)) :=
    hφ_conv.quasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm hφ_lsc
  have hM_lsc : ∀ y ∈ K, LowerSemicontinuousOn (fun x ↦ M x y) K := fun y _ ↦ by
    obtain ⟨hΛ_cont, hΛ_lsc⟩ := hΛ R hR_pos.le
    set v : H := (toWeakSpace ℝ H).symm y
    have hfun : (fun x ↦ M x y) = fun x ↦
        (Λ ((toWeakSpace ℝ H).symm x) ((toWeakSpace ℝ H).symm x) +
          φ ((toWeakSpace ℝ H).symm x)) +
        (-Λ ((toWeakSpace ℝ H).symm x) v + (-φ v)) := by
      ext x
      simp only [M, ghoussoubKernel, map_sub, v]
      ring
    rw [hfun]
    have h1 : LowerSemicontinuousOn
        (fun x : WeakSpace ℝ H ↦
          Λ ((toWeakSpace ℝ H).symm x) ((toWeakSpace ℝ H).symm x) +
            φ ((toWeakSpace ℝ H).symm x)) K :=
      hΛ_lsc.add (hφ_wlsc.lowerSemicontinuousOn K)
    have h2 : LowerSemicontinuousOn
        (fun x : WeakSpace ℝ H ↦ -Λ ((toWeakSpace ℝ H).symm x) v + (-φ v)) K :=
      ((hΛ_cont v).neg.add continuousOn_const).lowerSemicontinuousOn
    exact h1.add h2
  have hM_conc : ∀ x ∈ K, ConcaveOn ℝ K (fun y ↦ M x y) := fun x _ ↦ by
    refine ⟨hK_conv, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    set u : H := (toWeakSpace ℝ H).symm x
    set v₁ : H := (toWeakSpace ℝ H).symm y₁
    set v₂ : H := (toWeakSpace ℝ H).symm y₂
    have hφ_ineq : φ (a • v₁ + b • v₂) ≤ a * φ v₁ + b * φ v₂ :=
      hφ_conv.2 (Set.mem_univ v₁) (Set.mem_univ v₂) ha hb hab
    have hlin : Λ u (u - (a • v₁ + b • v₂)) = a * Λ u (u - v₁) + b * Λ u (u - v₂) := by
      simp only [map_sub, map_add, map_smul, smul_eq_mul]
      have hu : Λ u u = a * Λ u u + b * Λ u u := by
        rw [← add_mul, hab, one_mul]
      linarith
    have hφu : φ u = a * φ u + b * φ u := by
      rw [← add_mul, hab, one_mul]
    simp only [M, ghoussoubKernel, map_add, map_smul, smul_eq_mul]
    linarith [hlin, hφ_ineq, hφu]
  have hM_diag : ∀ x ∈ K, M x x ≤ 0 := fun x _ ↦ by simp [M]
  obtain ⟨x₀, hx₀K, hx₀_le⟩ :=
    kyFan_minimax_inequality_of_concaveOn hK_ne hK_conv hK_comp hM_lsc hM_conc hM_diag
  obtain ⟨u₀, hu₀_ball, rfl⟩ := hx₀K
  have hu₀_le_ball : ∀ v ∈ Metric.closedBall (0 : H) R, ghoussoubKernel φ Λ u₀ v ≤ 0 :=
    fun v hv ↦ by
      simpa [M] using hx₀_le (toWeakSpace ℝ H v) ⟨v, hv, rfl⟩
  have hu₀_zero : ghoussoubKernel φ Λ u₀ 0 ≤ 0 :=
    hu₀_le_ball 0 (Metric.mem_closedBall_self hR_pos.le)
  have hu₀_norm_lt : ‖u₀‖ < R₀ := by
    by_contra hge
    have hstrict := hR₀ u₀ (not_lt.mp hge)
    simp only [ghoussoubKernel, sub_zero] at hu₀_zero
    linarith
  have hu₀_le_all : ∀ v : H, ghoussoubKernel φ Λ u₀ v ≤ 0 := fun v ↦ by
    by_cases hv : v = u₀
    · subst hv; simp
    · have hdist_pos : 0 < ‖v - u₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
      set t : ℝ := min 1 ((R - R₀) / ‖v - u₀‖)
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) hdist_pos)
      have ht_le_one : t ≤ 1 := min_le_left _ _
      have ht_norm : t * ‖v - u₀‖ ≤ R - R₀ := by
        calc t * ‖v - u₀‖ ≤ ((R - R₀) / ‖v - u₀‖) * ‖v - u₀‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hdist_pos.le
          _ = R - R₀ := div_mul_cancel₀ (R - R₀) hdist_pos.ne'
      set w : H := (1 - t) • u₀ + t • v
      have hw_eq : w = u₀ + t • (v - u₀) := by
        simp only [w, sub_smul, one_smul, smul_sub]
        abel
      have hw_ball : w ∈ Metric.closedBall (0 : H) R := by
        rw [mem_closedBall_zero_iff, hw_eq]
        calc ‖u₀ + t • (v - u₀)‖ ≤ ‖u₀‖ + ‖t • (v - u₀)‖ := norm_add_le _ _
          _ = ‖u₀‖ + t * ‖v - u₀‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          _ ≤ R₀ + (R - R₀) := add_le_add hu₀_norm_lt.le ht_norm
          _ = R := by ring
      have hw_le : ghoussoubKernel φ Λ u₀ w ≤ 0 := hu₀_le_ball w hw_ball
      have hφ_w : φ w ≤ (1 - t) * φ u₀ + t * φ v :=
        hφ_conv.2 (Set.mem_univ u₀) (Set.mem_univ v) (sub_nonneg.mpr ht_le_one) ht_pos.le
          (sub_add_cancel 1 t)
      have hΛ_w : Λ u₀ (u₀ - w) = t * Λ u₀ (u₀ - v) := by
        have hsub : u₀ - w = t • (u₀ - v) := by
          rw [hw_eq]
          simp only [smul_sub]
          abel
        rw [hsub, map_smul, smul_eq_mul]
      have hmul_le : t * ghoussoubKernel φ Λ u₀ v ≤ ghoussoubKernel φ Λ u₀ w := by
        simp only [ghoussoubKernel] at hΛ_w ⊢
        linarith
      exact nonpos_of_mul_nonpos_right (hmul_le.trans hw_le) ht_pos
  have hfunc : ghoussoubFunctional φ Λ u₀ = 0 := by
    refine le_antisymm ?_ (ghoussoubFunctional_nonneg φ Λ u₀)
    rw [ghoussoubFunctional_def]
    exact iSup_le fun v ↦ EReal.coe_le_coe_iff.mpr (hu₀_le_all v)
  exact ⟨u₀, hfunc, (ghoussoubFunctional_eq_zero_iff φ Λ u₀).mp hfunc⟩

/-- **Ghoussoub's self-dual variational principle under cobounded coercivity**: if
`φ u + Λ u u → +∞` as `‖u‖ → ∞` (along `Bornology.cobounded H`), then there exists `u₀ : H`
with `ghoussoubFunctional φ Λ u₀ = 0` and `-Λ u₀ ∈ ∂φ(u₀)`. -/
theorem ghoussoub_selfDual_minimization_of_tendsto_cobounded {φ : H → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_lsc : LowerSemicontinuous φ)
    {Λ : H → StrongDual ℝ H} (hΛ : IsWeaklyRegularOnBalls Λ)
    (hcoerc : Tendsto (fun u : H ↦ φ u + Λ u u) (Bornology.cobounded H) atTop) :
    ∃ u₀ : H, ghoussoubFunctional φ Λ u₀ = 0 ∧
      -Λ u₀ ∈ TauCeti.subdifferential (topDualPairing ℝ H).flip (fun v ↦ (φ v : EReal)) u₀ := by
  have hev : ∀ᶠ u : H in Bornology.cobounded H, φ 0 + 1 ≤ φ u + Λ u u :=
    hcoerc.eventually (Filter.eventually_ge_atTop (φ 0 + 1))
  rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : H)).eventually_iff] at hev
  obtain ⟨r, -, hr⟩ := hev
  refine ghoussoub_selfDual_minimization hφ_conv hφ_lsc hΛ ⟨max r 0 + 1, by positivity, ?_⟩
  intro u hu
  have hu_mem : u ∈ (Metric.closedBall (0 : H) r)ᶜ := by
    rw [Set.mem_compl_iff, mem_closedBall_zero_iff]
    linarith [le_max_left r 0]
  linarith [hr hu_mem]

end GhoussoubSelfDual

/-! ### Non-degenerate infinite-dimensional witness and coercivity sharpness -/

section Witnesses

/-- **Infinite-dimensional nonlinear witness on `ℓ²(ℕ, ℝ)`**: on `H = lp (fun _ : ℕ ↦ ℝ) 2`,
the convex potential `φ u = ‖u‖² / 2` and the nonlinear weakly regular operator
`Λ u = ((u 0)³ - u 1) • e₀* + (u 0) • e₁*` (combining a cubic monotone term and a skew-symmetric
rotational term on coordinates `0, 1`) satisfy all hypotheses of
`Optimization.ghoussoub_selfDual_minimization` and admit a self-dual minimizer. -/
theorem exists_ghoussoub_selfDual_witness_l2 :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ (φ : H → ℝ) (Λ : H → StrongDual ℝ H),
      ConvexOn ℝ Set.univ φ ∧ LowerSemicontinuous φ ∧ IsWeaklyRegularOnBalls Λ ∧
      (∃ R₀ > 0, ∀ u : H, R₀ ≤ ‖u‖ → φ 0 < φ u + Λ u u) ∧
      ∃ u₀ : H, ghoussoubFunctional φ Λ u₀ = 0 ∧
        -Λ u₀ ∈ TauCeti.subdifferential (topDualPairing ℝ H).flip (fun v ↦ (φ v : EReal)) u₀ := by
  intro H
  let e₀ : StrongDual ℝ H := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0
  let e₁ : StrongDual ℝ H := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 1
  let φ : H → ℝ := fun u ↦ ‖u‖ ^ 2 / 2
  let Λ : H → StrongDual ℝ H := fun u ↦
    ((e₀ u) ^ 3 - e₁ u) • e₀ + (e₀ u) • e₁
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [φ, smul_eq_mul]
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
      (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have h1 : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 := by
        have ha' : a = 1 - b := by linarith
        rw [ha']; ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
    linarith
  have hφ_lsc : LowerSemicontinuous φ :=
    ((continuous_norm.pow 2).div_const 2).lowerSemicontinuous
  have he₀_cont : Continuous (fun x : WeakSpace ℝ H ↦ e₀ ((toWeakSpace ℝ H).symm x)) := by
    simpa only [← WeakSpace.pairing_apply_apply] using
      LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ H) e₀
  have he₁_cont : Continuous (fun x : WeakSpace ℝ H ↦ e₁ ((toWeakSpace ℝ H).symm x)) := by
    simpa only [← WeakSpace.pairing_apply_apply] using
      LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ H) e₁
  have hΛ_reg : IsWeaklyRegularOnBalls Λ := by
    refine IsWeaklyRegularOnBalls.of_weak (fun v ↦ ?_) ?_
    · have hfun : (fun x : WeakSpace ℝ H ↦ Λ ((toWeakSpace ℝ H).symm x) v) =
          fun x ↦ (((e₀ ((toWeakSpace ℝ H).symm x)) ^ 3 - e₁ ((toWeakSpace ℝ H).symm x)) * e₀ v +
            e₀ ((toWeakSpace ℝ H).symm x) * e₁ v) := by
        ext x
        simp [Λ]
      rw [hfun]
      exact (((he₀_cont.pow 3).sub he₁_cont).mul continuous_const).add
        (he₀_cont.mul continuous_const)
    · have hdiag : (fun x : WeakSpace ℝ H ↦
          Λ ((toWeakSpace ℝ H).symm x) ((toWeakSpace ℝ H).symm x)) =
          fun x ↦ (e₀ ((toWeakSpace ℝ H).symm x)) ^ 4 := by
        ext x
        simp only [Λ, add_apply, smul_apply, smul_eq_mul]
        ring
      rw [hdiag]
      exact (he₀_cont.pow 4).lowerSemicontinuous
  have hcoerc : ∃ R₀ > 0, ∀ u : H, R₀ ≤ ‖u‖ → φ 0 < φ u + Λ u u := by
    refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
    have hΛ_uu : Λ u u = (e₀ u) ^ 4 := by
      simp only [Λ, add_apply, smul_apply, smul_eq_mul]
      ring
    have h4 : 0 ≤ (e₀ u) ^ 4 := by positivity
    have hsq : (1 : ℝ) ≤ ‖u‖ ^ 2 := by nlinarith
    simp only [φ, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, hΛ_uu]
    linarith
  exact ⟨φ, Λ, hφ_conv, hφ_lsc, hΛ_reg, hcoerc,
    ghoussoub_selfDual_minimization hφ_conv hφ_lsc hΛ_reg hcoerc⟩

/-- **Sharpness without coercivity**: on `ℝ`, with `φ u = 0` (convex and continuous) and
`Λ u = (-1 - u²) · id` (weakly regular on balls), the coercivity hypothesis fails and no point
`u₀ : ℝ` satisfies `ghoussoubFunctional φ Λ u₀ = 0` or `-Λ u₀ ∈ ∂φ(u₀)`. -/
theorem not_ghoussoub_without_coercivity :
    ∃ (φ : ℝ → ℝ) (Λ : ℝ → StrongDual ℝ ℝ),
      ConvexOn ℝ Set.univ φ ∧ LowerSemicontinuous φ ∧ IsWeaklyRegularOnBalls Λ ∧
      ∀ u₀ : ℝ, ghoussoubFunctional φ Λ u₀ ≠ 0 ∧
        -Λ u₀ ∉ TauCeti.subdifferential (topDualPairing ℝ ℝ).flip (fun v ↦ (φ v : EReal)) u₀ := by
  let φ : ℝ → ℝ := fun _ ↦ 0
  let Λ : ℝ → StrongDual ℝ ℝ := fun u ↦ (-1 - u ^ 2) • ContinuousLinearMap.id ℝ ℝ
  have hφ_conv : ConvexOn ℝ Set.univ φ := convexOn_const 0 convex_univ
  have hφ_lsc : LowerSemicontinuous φ := lowerSemicontinuous_const
  have hid_cont : Continuous (fun x : WeakSpace ℝ ℝ ↦
      (ContinuousLinearMap.id ℝ ℝ) ((toWeakSpace ℝ ℝ).symm x)) := by
    simpa only [← WeakSpace.pairing_apply_apply] using
      LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
  have hΛ_reg : IsWeaklyRegularOnBalls Λ := by
    refine IsWeaklyRegularOnBalls.of_weak (fun v ↦ ?_) ?_
    · have hfun : (fun x : WeakSpace ℝ ℝ ↦ Λ ((toWeakSpace ℝ ℝ).symm x) v) =
          fun x ↦ (-1 - ((ContinuousLinearMap.id ℝ ℝ) ((toWeakSpace ℝ ℝ).symm x)) ^ 2) * v := by
        ext x
        simp only [Λ, smul_apply, smul_eq_mul, ContinuousLinearMap.id_apply]
      rw [hfun]
      exact (continuous_const.sub (hid_cont.pow 2)).mul continuous_const
    · have hdiag : (fun x : WeakSpace ℝ ℝ ↦
          Λ ((toWeakSpace ℝ ℝ).symm x) ((toWeakSpace ℝ ℝ).symm x)) =
          fun x ↦ (-1 - ((ContinuousLinearMap.id ℝ ℝ) ((toWeakSpace ℝ ℝ).symm x)) ^ 2) *
            (ContinuousLinearMap.id ℝ ℝ) ((toWeakSpace ℝ ℝ).symm x) := by
        ext x
        simp only [Λ, smul_apply, smul_eq_mul, ContinuousLinearMap.id_apply]
      rw [hdiag]
      exact ((continuous_const.sub (hid_cont.pow 2)).mul hid_cont).lowerSemicontinuous
  refine ⟨φ, Λ, hφ_conv, hφ_lsc, hΛ_reg, fun u₀ ↦ ?_⟩
  have hnot_sub :
      -Λ u₀ ∉ TauCeti.subdifferential (topDualPairing ℝ ℝ).flip (fun v ↦ (φ v : EReal)) u₀ := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro h
    have h1 := h (u₀ + 1)
    rw [LinearMap.flip_apply, topDualPairing_apply] at h1
    simp only [φ, Λ, neg_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at h1
    nlinarith [sq_nonneg u₀]
  exact ⟨fun h0 ↦ hnot_sub ((ghoussoubFunctional_eq_zero_iff φ Λ u₀).mp h0), hnot_sub⟩

end Witnesses

end Optimization
