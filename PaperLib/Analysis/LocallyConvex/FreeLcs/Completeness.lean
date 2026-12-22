module

public import PaperLib.Analysis.LocallyConvex.FreeLcs.Pseudometric
public import PaperLib.Topology.Compactification.Realcompact
public import Mathlib.Analysis.LocallyConvex.Bounded

import PaperLib.Topology.Compactness.ParacompactDecomp
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Completeness, Closedness of $A(X)$ in $L(X)$, Boundedness, and Stone--Čech Comparison

This module develops the completeness, subgroup-closedness, bounded-set, and Stone--Čech
comparison theory of the free locally convex space `FreeLocallyConvexSpace X` ($L(X)$):

1. **Topological splitting and homeomorphism invariance of completeness**:
   - `FreeLocallyConvexSpace.completeSpace_iff_completeSpace_zeroSubspace`: for every `x₀ : X`,
     `FreeLocallyConvexSpace X` is complete (with respect to its canonical additive uniformity
     `IsTopologicalAddGroup.rightUniformSpace`) if and only if `zeroSubspace X` ($L_0(X)$) is
     complete.
   - `FreeLocallyConvexSpace.completeSpace_of_isEmpty` and
     `FreeLocallyConvexSpace.completeSpace_congr`: empty-space completeness and homeomorphism
     invariance of completeness.
2. **Discrete boundedness and Raikov completeness for discrete spaces**:
   - `FreeLocallyConvexSpace.exists_finset_support_of_isVonNBounded_discrete`: every von Neumann
     bounded subset of `FreeLocallyConvexSpace X` for discrete `X` has finite joint support.
   - `FreeLocallyConvexSpace.completeSpace_discreteTopology`: Raikov's theorem for discrete
     spaces — `FreeLocallyConvexSpace X` is complete for every discrete space `X` (proved via
     coordinate convergence and weighted-$\ell^1$ seminorm domination).
3. **Closedness of $A(X)$ in $L(X)$ for Tychonoff spaces (Tkachenko--Uspenskij closed embedding)**:
   - `FreeLocallyConvexSpace.isClosed_range_toFreeLcs` and
     `FreeLocallyConvexSpace.isClosedEmbedding_toFreeLcs`: for every Tychonoff (`T35Space`) space
     `X`, the canonical map `toFreeLcs X : FreeAbelianTopologicalGroup X →ₜ+
     FreeLocallyConvexSpace X` has closed range and is therefore a **closed topological
     embedding** (proved via Urysohn separation on $\beta X$ and piecewise-linear cumulative tail
     testing against the 1-Wasserstein / Arens--Eells seminorm).
4. **Boundedness of total variation and Stone--Čech comparison**:
   - `FreeLocallyConvexSpace.bddAbove_sum_abs_coeff_of_isVonNBounded`: for any Tychonoff space
     `X`, every von Neumann bounded subset `S ⊆ FreeLocallyConvexSpace X` has uniformly bounded
     $\ell^1$-mass $\sum_{x} |c_w(x)|$ (proved via Banach--Steinhaus on `StrongDual ℝ (X →ᵇ ℝ)`
     and Urysohn separation on $\beta X$).
   - `FreeLocallyConvexSpace.toStoneCech`: the canonical continuous linear map
     `FreeLocallyConvexSpace X →L[ℝ] FreeLocallyConvexSpace (StoneCech X)` induced by
     `stoneCechUnit`, which is injective with dense range on Tychonoff spaces and a topological
     embedding whenever `X` is pseudocompact (`isEmbedding_toStoneCech_of_isPseudocompact`).
5. **Non-completeness of $L(X)$ for non-compact pseudocompact spaces**:
   - `FreeLocallyConvexSpace.not_completeSpace_of_isPseudocompact_not_compact`: for any Tychonoff
     pseudocompact non-compact space `X`, `FreeLocallyConvexSpace X` is not complete.
   - `FreeLocallyConvexSpace.not_completeSpace_firstUncountableOrdinal` and
     `FreeLocallyConvexSpace.exists_t35Space_not_completeSpace`: concrete `[Nontrivial]` witness
     showing that `FreeLocallyConvexSpace TopologicalSpace.FirstUncountableOrdinal` is Hausdorff
     and locally convex on a locally compact, first-countable, countably compact $T_5$ space, yet
     fails completeness.

## Main declarations

- `FreeLocallyConvexSpace.completeSpace_iff_completeSpace_zeroSubspace`
- `FreeLocallyConvexSpace.completeSpace_of_isEmpty`
- `FreeLocallyConvexSpace.completeSpace_congr`
- `FreeLocallyConvexSpace.exists_finset_support_of_isVonNBounded_discrete`
- `FreeLocallyConvexSpace.completeSpace_discreteTopology`
- `FreeLocallyConvexSpace.isClosed_range_toFreeLcs`
- `FreeLocallyConvexSpace.isClosedEmbedding_toFreeLcs`
- `FreeLocallyConvexSpace.bddAbove_sum_abs_coeff_of_isVonNBounded`
- `FreeLocallyConvexSpace.toStoneCech`
- `FreeLocallyConvexSpace.denseRange_toStoneCech`
- `FreeLocallyConvexSpace.toStoneCech_injective`
- `FreeLocallyConvexSpace.isEmbedding_toStoneCech_of_isPseudocompact`
- `FreeLocallyConvexSpace.not_completeSpace_of_isPseudocompact_not_compact`
- `FreeLocallyConvexSpace.not_completeSpace_firstUncountableOrdinal`
- `FreeLocallyConvexSpace.exists_t35Space_not_completeSpace`

## References

* Arkady Leiderman, Vladimir Uspenskij, *Is the free locally convex space $L(X)$ nuclear?*,
  arXiv:2106.13413 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u v

open Bornology Filter Set Topology
open scoped BoundedContinuousFunction NNReal Pointwise Uniformity

namespace FreeLocallyConvexSpace

/-! ### Splitting and homeomorphism invariance of completeness -/

section SplittingAndUniformity

/-- `FreeLocallyConvexSpace X` is complete (with respect to
`IsTopologicalAddGroup.rightUniformSpace`) if and only if `zeroSubspace X` is complete, whenever
`X` is nonempty. -/
theorem completeSpace_iff_completeSpace_zeroSubspace {X : Type u} [TopologicalSpace X] (x₀ : X) :
    @CompleteSpace (FreeLocallyConvexSpace X)
      (IsTopologicalAddGroup.rightUniformSpace (FreeLocallyConvexSpace X)) ↔
      @CompleteSpace (zeroSubspace X)
        (IsTopologicalAddGroup.rightUniformSpace (zeroSubspace X)) := by
  let _ : UniformSpace (FreeLocallyConvexSpace X) :=
    IsTopologicalAddGroup.rightUniformSpace (FreeLocallyConvexSpace X)
  let _ : IsUniformAddGroup (FreeLocallyConvexSpace X) := isUniformAddGroup_of_addCommGroup
  let _ : UniformSpace (zeroSubspace X) := IsTopologicalAddGroup.rightUniformSpace (zeroSubspace X)
  let _ : IsUniformAddGroup (zeroSubspace X) := isUniformAddGroup_of_addCommGroup
  have _ : @IsUniformAddGroup (zeroSubspace X × ℝ) _ _ := inferInstance
  let e := equivZeroSubspaceProdReal x₀
  rw [e.isUniformEmbedding.isUniformInducing.completeSpace_congr e.surjective]
  exact ⟨fun _ ↦ CompleteSpace.fst_of_prod (β := ℝ), fun _ ↦ CompleteSpace.prod⟩

/-- When `X` is empty, `FreeLocallyConvexSpace X` is a `Subsingleton` and hence complete. -/
theorem completeSpace_of_isEmpty {X : Type u} [TopologicalSpace X] [IsEmpty X] :
    @CompleteSpace (FreeLocallyConvexSpace X)
      (IsTopologicalAddGroup.rightUniformSpace (FreeLocallyConvexSpace X)) := by
  let _ : UniformSpace (FreeLocallyConvexSpace X) :=
    IsTopologicalAddGroup.rightUniformSpace (FreeLocallyConvexSpace X)
  refine ⟨fun {f} _ ↦ ⟨0, ?_⟩⟩
  rw [nhds_discrete]
  intro s hs
  have hs0 : (0 : FreeLocallyConvexSpace X) ∈ s := mem_pure.mp hs
  refine Filter.mem_of_superset Filter.univ_mem fun x _ ↦ ?_
  rwa [Subsingleton.elim x 0]

/-- Homeomorphic spaces have uniformly isomorphic free locally convex spaces, so completeness of
`FreeLocallyConvexSpace` is invariant under homeomorphisms. -/
theorem completeSpace_congr {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    @CompleteSpace (FreeLocallyConvexSpace X)
      (IsTopologicalAddGroup.rightUniformSpace (FreeLocallyConvexSpace X)) ↔
      @CompleteSpace (FreeLocallyConvexSpace Y)
        (IsTopologicalAddGroup.rightUniformSpace (FreeLocallyConvexSpace Y)) := by
  let _ : UniformSpace (FreeLocallyConvexSpace X) :=
    IsTopologicalAddGroup.rightUniformSpace (FreeLocallyConvexSpace X)
  let _ : IsUniformAddGroup (FreeLocallyConvexSpace X) := isUniformAddGroup_of_addCommGroup
  let _ : UniformSpace (FreeLocallyConvexSpace Y) :=
    IsTopologicalAddGroup.rightUniformSpace (FreeLocallyConvexSpace Y)
  let _ : IsUniformAddGroup (FreeLocallyConvexSpace Y) := isUniformAddGroup_of_addCommGroup
  exact (congr e).isUniformEmbedding.isUniformInducing.completeSpace_congr (congr e).surjective

end SplittingAndUniformity

/-! ### Bounded sets and Raikov completeness for discrete spaces -/

section DiscreteCompleteness

private def weightedCoeffSeminorm {X : Type u} [TopologicalSpace X] (a : X → ℝ) :
    Seminorm ℝ (FreeLocallyConvexSpace X) where
  toFun u := ∑ x ∈ (toFinsupp u).support, |a x| * |toFinsupp u x|
  map_zero' := by simp
  add_le' u v := by
    classical
    let S : Finset X := (toFinsupp u).support ∪ (toFinsupp v).support
    have hsub_uv : (toFinsupp (u + v)).support ⊆ S := by
      intro x hx
      rw [Finsupp.mem_support_iff, map_add, add_apply] at hx
      by_contra hnot
      simp only [S, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
      exact hx (by simp [hnot.1, hnot.2])
    have hsum_uv :
        ∑ x ∈ (toFinsupp (u + v)).support, |a x| * |toFinsupp (u + v) x| =
          ∑ x ∈ S, |a x| * |toFinsupp (u + v) x| :=
      Finset.sum_subset hsub_uv fun x _ hx ↦ by
        rw [Finsupp.notMem_support_iff.mp hx, abs_zero, mul_zero]
    have hsum_u :
        ∑ x ∈ (toFinsupp u).support, |a x| * |toFinsupp u x| =
          ∑ x ∈ S, |a x| * |toFinsupp u x| :=
      Finset.sum_subset Finset.subset_union_left fun x _ hx ↦ by
        rw [Finsupp.notMem_support_iff.mp hx, abs_zero, mul_zero]
    have hsum_v :
        ∑ x ∈ (toFinsupp v).support, |a x| * |toFinsupp v x| =
          ∑ x ∈ S, |a x| * |toFinsupp v x| :=
      Finset.sum_subset Finset.subset_union_right fun x _ hx ↦ by
        rw [Finsupp.notMem_support_iff.mp hx, abs_zero, mul_zero]
    rw [hsum_uv, hsum_u, hsum_v, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [map_add, add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
  neg' u := by
    have hsupp : (toFinsupp (-u)).support = (toFinsupp u).support := by ext x; simp
    rw [hsupp]
    exact Finset.sum_congr rfl fun x _ ↦ by simp
  smul' c u := by
    by_cases hc : c = 0
    · subst hc; simp
    · have hsupp : (toFinsupp (c • u)).support = (toFinsupp u).support := by ext x; simp [hc]
      rw [hsupp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs]
      ring

private lemma weightedCoeffSeminorm_apply {X : Type u} [TopologicalSpace X] (a : X → ℝ)
    (u : FreeLocallyConvexSpace X) :
    weightedCoeffSeminorm a u = ∑ x ∈ (toFinsupp u).support, |a x| * |toFinsupp u x| := rfl

private lemma abs_mul_coeff_le_weightedCoeffSeminorm {X : Type u} [TopologicalSpace X] (a : X → ℝ)
    (u : FreeLocallyConvexSpace X) (x : X) :
    |a x| * |toFinsupp u x| ≤ weightedCoeffSeminorm a u := by
  by_cases hx : x ∈ (toFinsupp u).support
  · exact Finset.single_le_sum (f := fun y ↦ |a y| * |toFinsupp u y|)
      (fun y _ ↦ mul_nonneg (abs_nonneg (a y)) (abs_nonneg (toFinsupp u y))) hx
  · rw [Finsupp.notMem_support_iff.mp hx, abs_zero, mul_zero]
    exact apply_nonneg (weightedCoeffSeminorm a) u

/-- On a discrete space `X`, every von Neumann bounded subset `S` of `FreeLocallyConvexSpace X`
is supported on a finite subset of `X`. -/
theorem exists_finset_support_of_isVonNBounded_discrete {X : Type u} [TopologicalSpace X]
    [DiscreteTopology X] {S : Set (FreeLocallyConvexSpace X)} (hS : IsVonNBounded ℝ S) :
    ∃ F : Finset X, ∀ w ∈ S, (toFinsupp w).support ⊆ F := by
  classical
  have hfin : ({ x : X | ∃ w ∈ S, toFinsupp w x ≠ 0 } : Set X).Finite := by
    by_contra hinf
    change ({ x : X | ∃ w ∈ S, toFinsupp w x ≠ 0 } : Set X).Infinite at hinf
    let e := hinf.natEmbedding
    have hspec : ∀ n : ℕ, ∃ w ∈ S, toFinsupp w (e n).val ≠ 0 := fun n ↦ (e n).property
    choose w hwS hwne using hspec
    let a : X → ℝ := fun x ↦
      if hx : ∃ n : ℕ, (e n).val = x then
        (Classical.choose hx + 1 : ℝ) / |toFinsupp (w (Classical.choose hx)) x|
      else 0
    have ha_val : ∀ n : ℕ,
        a (e n).val = (n + 1 : ℝ) / |toFinsupp (w n) (e n).val| := fun n ↦ by
      have hex : ∃ m : ℕ, (e m).val = (e n).val := ⟨n, rfl⟩
      have hch : Classical.choose hex = n :=
        (Subtype.val_injective.comp e.injective) (Classical.choose_spec hex)
      have heq : a (e n).val =
          (Classical.choose hex + 1 : ℝ) / |toFinsupp (w (Classical.choose hex)) (e n).val| := by
        dsimp only [a]; split_ifs; rfl
      rw [heq, hch]
    let q := weightedCoeffSeminorm a
    have hq_cont : Continuous q := continuous_seminorm_of_discreteTopology q
    have hball_nhds : q.ball 0 1 ∈ 𝓝 (0 : FreeLocallyConvexSpace X) := by
      rw [q.ball_zero_eq_preimage_ball]
      exact (Metric.isOpen_ball.preimage hq_cont).mem_nhds (by simp)
    obtain ⟨M, hM_pos, hM_abs⟩ := (hS hball_nhds).exists_pos
    obtain ⟨N, hN⟩ := exists_nat_gt M
    have hsub := hM_abs M (by rw [Real.norm_eq_abs, abs_of_pos hM_pos])
    have hw_mem : w N ∈ M • q.ball 0 1 := hsub (hwS N)
    rcases hw_mem with ⟨u_b, hu_b, hw_eq⟩
    rw [Seminorm.mem_ball_zero] at hu_b
    have hleM : q (w N) < M := by
      rw [← hw_eq, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hM_pos]
      nlinarith
    have hge : (N : ℝ) + 1 ≤ q (w N) := by
      have hle := abs_mul_coeff_le_weightedCoeffSeminorm a (w N) (e N).val
      rw [ha_val N, abs_div, abs_of_pos (by positivity : (0 : ℝ) < N + 1), abs_abs,
        div_mul_cancel₀ _ (abs_ne_zero.mpr (hwne N))] at hle
      exact hle
    linarith
  refine ⟨hfin.toFinset, fun w hwS x hx ↦ hfin.mem_toFinset.mpr ⟨w, hwS, ?_⟩⟩
  exact Finsupp.mem_support_iff.mp hx

/-- Coordinate functional `u ↦ toFinsupp u x` on a discrete space `X` as a continuous linear map. -/
private def discreteCoordCLM {X : Type u} [TopologicalSpace X] [DiscreteTopology X] (x : X) :
    FreeLocallyConvexSpace X →L[ℝ] ℝ :=
  let _ : DecidablePred (· = x) := Classical.decPred _
  lift ⟨fun y ↦ if y = x then 1 else 0, continuous_of_discreteTopology⟩

private lemma discreteCoordCLM_apply {X : Type u} [TopologicalSpace X] [DiscreteTopology X]
    (x : X) (u : FreeLocallyConvexSpace X) :
    discreteCoordCLM x u = toFinsupp u x := by
  classical
  let g : X → ℝ := fun y ↦ if y = x then 1 else 0
  have hhom : discreteCoordCLM x u = evalFun g u := by
    conv_lhs => rw [eq_sum_of u]
    rw [map_sum, evalFun_eq_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    dsimp only [discreteCoordCLM, g]
    rw [lift_of, ContinuousMap.coe_mk]
  rw [hhom, evalFun_eq_sum]
  by_cases hx : x ∈ (toFinsupp u).support
  · rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [g, hy]) (fun hnot ↦ absurd hx hnot)]
    simp [g]
  · rw [Finset.sum_eq_zero fun y hy ↦ by
      have hne : y ≠ x := fun h ↦ hx (h ▸ hy)
      simp [g, hne], Finsupp.notMem_support_iff.mp hx]

private lemma finsup_sum_apply {X : Type u} {ι : Type*} (s : Finset ι) (f : ι → X →₀ ℝ) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma seminorm_sum_le {E ι : Type*} [AddCommGroup E] [Module ℝ E] (q : Seminorm ℝ E)
    (s : Finset ι) (f : ι → E) : q (∑ i ∈ s, f i) ≤ ∑ i ∈ s, q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add q _ _).trans (add_le_add le_rfl ih)

/-- **Raikov's completeness theorem for discrete spaces**: for every discrete space `X`,
`FreeLocallyConvexSpace X` is complete with respect to its canonical additive uniformity. -/
theorem completeSpace_discreteTopology {X : Type u} [TopologicalSpace X] [DiscreteTopology X] :
    @CompleteSpace (FreeLocallyConvexSpace X)
      (IsTopologicalAddGroup.rightUniformSpace (FreeLocallyConvexSpace X)) := by
  classical
  let _ : UniformSpace (FreeLocallyConvexSpace X) :=
    IsTopologicalAddGroup.rightUniformSpace (FreeLocallyConvexSpace X)
  let _ : IsUniformAddGroup (FreeLocallyConvexSpace X) := isUniformAddGroup_of_addCommGroup
  refine ⟨fun {f} hf ↦ ?_⟩
  have _ : f.NeBot := hf.1
  have hcoord_conv : ∀ x : X, ∃ c : ℝ, Tendsto (fun u ↦ toFinsupp u x) f (𝓝 c) := fun x ↦ by
    have huc : UniformContinuous (discreteCoordCLM x) := (discreteCoordCLM x).uniformContinuous
    obtain ⟨c, hc⟩ := CompleteSpace.complete (hf.map huc)
    refine ⟨c, ?_⟩
    have hfun : (fun u ↦ toFinsupp u x) = discreteCoordCLM x :=
      funext fun u ↦ (discreteCoordCLM_apply x u).symm
    rwa [hfun]
  choose c hc using hcoord_conv
  have hfin_c : ({ x : X | c x ≠ 0 } : Set X).Finite := by
    by_contra hinf
    change ({ x : X | c x ≠ 0 } : Set X).Infinite at hinf
    let e := hinf.natEmbedding
    have hc_ne : ∀ n : ℕ, c (e n).val ≠ 0 := fun n ↦ (e n).property
    let a : X → ℝ := fun x ↦
      if _ : ∃ n : ℕ, (e n).val = x then 4 / |c x| else 0
    have ha_val : ∀ n : ℕ, a (e n).val = 4 / |c (e n).val| := fun n ↦ by
      have hex : ∃ m : ℕ, (e m).val = (e n).val := ⟨n, rfl⟩
      dsimp only [a]; split_ifs; rfl
    let q := weightedCoeffSeminorm a
    have hq_cont : Continuous q := continuous_seminorm_of_discreteTopology q
    have hU : q.ball 0 1 ∈ 𝓝 (0 : FreeLocallyConvexSpace X) :=
      (q.ball_zero_eq_preimage_ball (r := 1)) ▸
        (Metric.isOpen_ball.preimage hq_cont).mem_nhds (by simp)
    have hent : { p : FreeLocallyConvexSpace X × FreeLocallyConvexSpace X |
        p.2 - p.1 ∈ q.ball 0 1 } ∈ 𝓤 (FreeLocallyConvexSpace X) := by
      rw [uniformity_eq_comap_nhds_zero']
      refine Filter.mem_of_superset (preimage_mem_comap hU) ?_
      rintro ⟨x₁, x₂⟩ hx
      simpa [sub_eq_add_neg] using hx
    obtain ⟨A, hAf, hAA⟩ := (cauchy_iff.mp hf).2 _ hent
    obtain ⟨u₀, hu₀A⟩ := Filter.nonempty_of_mem hAf
    obtain ⟨n, hn_not⟩ : ∃ n : ℕ, (e n).val ∉ (toFinsupp u₀).support := by
      by_contra hall
      push Not at hall
      let g : ℕ → (toFinsupp u₀).support := fun n ↦ ⟨(e n).val, hall n⟩
      have hinj : Function.Injective g := fun m n hmn ↦ by
        have hval : (g m).val = (g n).val := congrArg Subtype.val hmn
        exact e.injective (Subtype.ext hval)
      have hinf_supp : Infinite (toFinsupp u₀).support := Infinite.of_injective g hinj
      exact hinf_supp.not_finite inferInstance
    have hu₀_zero : toFinsupp u₀ (e n).val = 0 := Finsupp.notMem_support_iff.mp hn_not
    have hclose_c : ∀ᶠ u in f, |toFinsupp u (e n).val - c (e n).val| < |c (e n).val| / 2 := by
      have hpos : 0 < |c (e n).val| / 2 := half_pos (abs_pos.mpr (hc_ne n))
      filter_upwards [(hc (e n).val) (Metric.ball_mem_nhds (c (e n).val) hpos)] with u hu
      simpa [Metric.mem_ball, Real.dist_eq] using hu
    obtain ⟨u₁, hu₁A, hu₁_close⟩ := Filter.nonempty_of_mem (Filter.inter_mem hAf hclose_c)
    change |toFinsupp u₁ (e n).val - c (e n).val| < |c (e n).val| / 2 at hu₁_close
    have hpair : (u₀, u₁) ∈ A ×ˢ A := ⟨hu₀A, hu₁A⟩
    have hdiff_mem : u₁ - u₀ ∈ q.ball 0 1 := @hAA (u₀, u₁) hpair
    rw [Seminorm.mem_ball_zero] at hdiff_mem
    have hge_half : |c (e n).val| / 2 < |toFinsupp (u₁ - u₀) (e n).val| := by
      rw [map_sub, sub_apply, hu₀_zero, sub_zero]
      have htri : |c (e n).val| ≤
          |c (e n).val - toFinsupp u₁ (e n).val| + |toFinsupp u₁ (e n).val| := by
        simpa [sub_add_cancel] using abs_add_le (c (e n).val - toFinsupp u₁ (e n).val)
          (toFinsupp u₁ (e n).val)
      rw [abs_sub_comm] at htri
      linarith
    have hterm := abs_mul_coeff_le_weightedCoeffSeminorm a (u₁ - u₀) (e n).val
    rw [ha_val n, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_abs] at hterm
    have hpos_c : 0 < |c (e n).val| := abs_pos.mpr (hc_ne n)
    have hgt2 : (2 : ℝ) < 4 / |c (e n).val| * |toFinsupp (u₁ - u₀) (e n).val| := by
      calc (2 : ℝ) = (4 / |c (e n).val|) * (|c (e n).val| / 2) := by field_simp [hpos_c.ne']; ring
        _ < (4 / |c (e n).val|) * |toFinsupp (u₁ - u₀) (e n).val| :=
            mul_lt_mul_of_pos_left hge_half (div_pos (by norm_num) hpos_c)
    linarith
  let u_lim : FreeLocallyConvexSpace X :=
    toFinsupp.symm (Finsupp.onFinset hfin_c.toFinset c fun x hx ↦ hfin_c.mem_toFinset.mpr hx)
  have hu_lim_coeff : ∀ x : X, toFinsupp u_lim x = c x := fun x ↦ by simp [u_lim]
  let f' : Filter (FreeLocallyConvexSpace X) := Filter.map (fun u ↦ u - u_lim) f
  have _ : f'.NeBot := Filter.map_neBot
  have hf'_cauchy : Cauchy f' :=
    hf.map (uniformContinuous_id.sub uniformContinuous_const)
  have hf'_coord0 : ∀ x : X, Tendsto (fun v ↦ toFinsupp v x) f' (𝓝 0) := fun x ↦ by
    rw [tendsto_map'_iff]
    have hsub : ((fun v ↦ toFinsupp v x) ∘ fun u ↦ u - u_lim) = fun u ↦ toFinsupp u x - c x :=
      funext fun u ↦ by dsimp only [Function.comp_apply]; rw [map_sub, sub_apply,
        hu_lim_coeff]
    rw [hsub, ← sub_self (c x)]
    exact (hc x).sub tendsto_const_nhds
  suffices h0 : f' ≤ 𝓝 0 by
    refine ⟨u_lim, ?_⟩
    have h1 : Filter.map (fun v ↦ v + u_lim) f' ≤ 𝓝 (0 + u_lim) :=
      ((continuous_add_const u_lim).tendsto 0).comp h0
    have hmap : Filter.map (fun v ↦ v + u_lim) f' = f := by
      rw [Filter.map_map]
      have hid : ((fun v ↦ v + u_lim) ∘ fun u ↦ u - u_lim) = id := funext fun u ↦ sub_add_cancel u _
      rw [hid, Filter.map_id]
    simpa [hmap] using h1
  rw [(PolynormableSpace.hasBasis_zero_ball ℝ (FreeLocallyConvexSpace X)).ge_iff]
  intro q _
  let a : X → ℝ := fun x ↦ q (of x)
  let p := weightedCoeffSeminorm a
  have hp_cont : Continuous p := continuous_seminorm_of_discreteTopology p
  have hqp : q ≤ p := fun w ↦ by
    conv_lhs => rw [eq_sum_of w]
    refine (seminorm_sum_le q _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    rw [map_smul_eq_mul, Real.norm_eq_abs, mul_comm]
    exact le_of_eq (by simp [a, abs_of_nonneg (apply_nonneg q (of x))])
  let Up : Set (FreeLocallyConvexSpace X × FreeLocallyConvexSpace X) :=
    { z | z.2 - z.1 ∈ p.ball 0 (1 / 2) }
  have hUp : Up ∈ 𝓤 (FreeLocallyConvexSpace X) := by
    rw [uniformity_eq_comap_nhds_zero']
    have hp_ball : p.ball 0 (1 / 2) ∈ 𝓝 (0 : FreeLocallyConvexSpace X) := by
      rw [p.ball_zero_eq_preimage_ball]
      exact (Metric.isOpen_ball.preimage hp_cont).mem_nhds (by simp)
    refine Filter.mem_of_superset (preimage_mem_comap hp_ball) ?_
    rintro ⟨x₁, x₂⟩ hx
    simpa [Up, sub_eq_add_neg] using hx
  obtain ⟨B, hBf', hBB⟩ := (cauchy_iff.mp hf'_cauchy).2 Up hUp
  obtain ⟨v₀, hv₀B⟩ := Filter.nonempty_of_mem hBf'
  let F₀ : Finset X := (toFinsupp v₀).support
  have hhead : ∀ᶠ v in f', ∑ x ∈ F₀, |a x| * |toFinsupp v x| < 1 / 2 := by
    let M : ℝ := (∑ x ∈ F₀, |a x|) + 1
    have hM_pos : 0 < M :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
    have hall : ∀ x ∈ F₀, ∀ᶠ v in f', |toFinsupp v x| < (1 / 2) / M := fun x _ ↦ by
      have hpos : 0 < (1 / 2 : ℝ) / M := div_pos (by norm_num) hM_pos
      filter_upwards [(hf'_coord0 x) (Metric.ball_mem_nhds 0 hpos)] with v hv
      simpa [Metric.mem_ball, Real.dist_eq] using hv
    filter_upwards [(Filter.eventually_all_finset F₀).mpr hall] with v hv
    calc ∑ x ∈ F₀, |a x| * |toFinsupp v x|
        ≤ ∑ x ∈ F₀, |a x| * ((1 / 2) / M) := Finset.sum_le_sum fun x hx ↦
          mul_le_mul_of_nonneg_left (hv x hx).le (abs_nonneg _)
      _ = (∑ x ∈ F₀, |a x|) * ((1 / 2) / M) := (Finset.sum_mul _ _ _).symm
      _ < M * ((1 / 2) / M) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos (by norm_num) hM_pos)
      _ = 1 / 2 := mul_div_cancel₀ _ hM_pos.ne'
  filter_upwards [hBf', hhead] with v hvB hv_head
  rw [Seminorm.mem_ball_zero]
  refine (hqp v).trans_lt ?_
  have hpair_v : (v₀, v) ∈ B ×ˢ B := ⟨hv₀B, hvB⟩
  have hdiff : v - v₀ ∈ p.ball 0 (1 / 2) := @hBB (v₀, v) hpair_v
  rw [Seminorm.mem_ball_zero] at hdiff
  have htail_le : ∑ x ∈ (toFinsupp v).support \ F₀, |a x| * |toFinsupp v x| ≤ p (v - v₀) := by
    have hsub_supp : (toFinsupp v).support \ F₀ ⊆ (toFinsupp (v - v₀)).support := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rw [Finsupp.mem_support_iff, map_sub, sub_apply,
        Finsupp.notMem_support_iff.mp hx.2, sub_zero]
      exact Finsupp.mem_support_iff.mp hx.1
    calc ∑ x ∈ (toFinsupp v).support \ F₀, |a x| * |toFinsupp v x|
        = ∑ x ∈ (toFinsupp v).support \ F₀, |a x| * |toFinsupp (v - v₀) x| :=
          Finset.sum_congr rfl fun x hx ↦ by
            rw [Finset.mem_sdiff] at hx
            rw [map_sub, sub_apply, Finsupp.notMem_support_iff.mp hx.2, sub_zero]
      _ ≤ ∑ x ∈ (toFinsupp (v - v₀)).support, |a x| * |toFinsupp (v - v₀) x| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_supp fun _ _ _ ↦
            mul_nonneg (abs_nonneg _) (abs_nonneg _)
      _ = p (v - v₀) := rfl
  have hsplit : p v ≤ (∑ x ∈ F₀, |a x| * |toFinsupp v x|) +
      ∑ x ∈ (toFinsupp v).support \ F₀, |a x| * |toFinsupp v x| := by
    rw [weightedCoeffSeminorm_apply]
    have hunion : (toFinsupp v).support ⊆ F₀ ∪ ((toFinsupp v).support \ F₀) := fun x hx ↦ by
      by_cases hxF : x ∈ F₀
      · exact Finset.mem_union_left _ hxF
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxF⟩)
    calc ∑ x ∈ (toFinsupp v).support, |a x| * |toFinsupp v x|
        ≤ ∑ x ∈ F₀ ∪ ((toFinsupp v).support \ F₀), |a x| * |toFinsupp v x| :=
          Finset.sum_le_sum_of_subset_of_nonneg hunion fun _ _ _ ↦
            mul_nonneg (abs_nonneg _) (abs_nonneg _)
      _ = (∑ x ∈ F₀, |a x| * |toFinsupp v x|) +
            ∑ x ∈ (toFinsupp v).support \ F₀, |a x| * |toFinsupp v x| :=
          Finset.sum_union Finset.disjoint_sdiff
  linarith

end DiscreteCompleteness

/-! ### Closedness of `A(X)` in Tychonoff `L(X)` -/

section ClosednessOfFreeAbelian

private lemma dist_int_pos_of_notMem {r : ℝ} (hr : r ∉ Set.range ((↑) : ℤ → ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℤ, δ ≤ |r - z| := by
  let k : ℤ := ⌊r⌋
  have hk_lt : (k : ℝ) < r := lt_of_le_of_ne (Int.floor_le r) fun h ↦ hr ⟨k, h⟩
  have hr_lt : r < (k + 1 : ℤ) := by
    have hlt := Int.lt_floor_add_one r
    exact_mod_cast hlt
  let δ : ℝ := min (r - k) (((k + 1 : ℤ) : ℝ) - r)
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hk_lt) (sub_pos.mpr hr_lt)
  refine ⟨δ, hδ_pos, fun z ↦ ?_⟩
  rcases le_or_gt z k with hzk | hkz
  · have hcast : (z : ℝ) ≤ k := by exact_mod_cast hzk
    have hdiff : r - k ≤ r - z := by linarith
    rw [abs_of_nonneg (by linarith)]
    exact (min_le_left _ _).trans hdiff
  · have hzk1 : k + 1 ≤ z := by omega
    have hcast : ((k + 1 : ℤ) : ℝ) ≤ z := by exact_mod_cast hzk1
    have hdiff : ((k + 1 : ℤ) : ℝ) - r ≤ z - r := by linarith
    rw [abs_of_nonpos (by linarith), neg_sub]
    exact (min_le_right _ _).trans hdiff

private def clampInterval (a b x : ℝ) : ℝ := max 0 (min b x - a)

private lemma clampInterval_of_le {a b x : ℝ} (hx : x ≤ a) : clampInterval a b x = 0 :=
  max_eq_left (sub_nonpos.mpr ((min_le_right b x).trans hx))

private lemma clampInterval_of_ge {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) :
    clampInterval a b x = b - a := by
  rw [clampInterval, min_eq_left hx, max_eq_right (sub_nonneg.mpr hab)]

private lemma clampInterval_mono {a b : ℝ} : Monotone (clampInterval a b) := fun _ _ hxy ↦
  max_le_max_left 0 (sub_le_sub_right (min_le_min_left b hxy) a)

private lemma clampInterval_sub_le_max {a b x y : ℝ} (hxy : x ≤ y) :
    clampInterval a b y - clampInterval a b x ≤ max 0 (min b y - max a x) := by
  dsimp only [clampInterval]
  rcases le_total (min b y - a) 0 with hy0 | hy0
  · have hx0 : min b x - a ≤ 0 := (sub_le_sub_right (min_le_min_left b hxy) a).trans hy0
    rw [max_eq_left hy0, max_eq_left hx0, sub_zero]
    exact le_max_left _ _
  · rw [max_eq_right hy0]
    rcases le_total a x with hax | hxa
    · rw [max_eq_right hax]
      rcases le_total b x with hbx | hxb
      · have hby : b ≤ y := hbx.trans hxy
        rw [min_eq_left hby, min_eq_left hbx]
        have hba : 0 ≤ b - a := by rwa [min_eq_left hby] at hy0
        rw [max_eq_right hba, sub_self]
        exact le_max_left _ _
      · rw [min_eq_right hxb, max_eq_right (sub_nonneg.mpr hax)]
        have h_eq : min b y - a - (x - a) = min b y - x := by ring
        rw [h_eq]
        exact le_max_right _ _
    · rw [max_eq_left hxa]
      have hx_le : min b x - a ≤ 0 := sub_nonpos.mpr ((min_le_right b x).trans hxa)
      rw [max_eq_left hx_le, sub_zero]
      exact le_max_right _ _

private lemma telescoping_sum_le_sub {K : ℕ} (s : Fin (K + 1) → ℝ) (hs : Monotone s)
    {x y : ℝ} (_hxy : x ≤ y) :
    ∑ j : Fin K, max 0 (min (s j.succ) y - max (s j.castSucc) x) ≤
      max 0 (min (s (Fin.last K)) y - max (s 0) x) := by
  induction K with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    let s' : Fin (m + 1) → ℝ := fun j ↦ s j.castSucc
    have hs' : Monotone s' := fun i j hij ↦ hs (Fin.castSucc_le_castSucc_iff.mpr hij)
    have hprev := ih s' hs'
    have hs0 : s' 0 = s 0 := rfl
    have hslast : s' (Fin.last m) = s (Fin.castSucc (Fin.last m)) := rfl
    have hsucc_last : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hs0, hslast] at hprev
    rw [hsucc_last]
    set a := s 0
    set b := s (Fin.castSucc (Fin.last m))
    set c := s (Fin.last (m + 1))
    have hab : a ≤ b := hs (Fin.zero_le _)
    have hbc : b ≤ c := hs (Fin.le_last _)
    refine (add_le_add hprev le_rfl).trans ?_
    rcases le_total y b with hyb | hby
    · have hcy : min c y = y := min_eq_right (hyb.trans hbc)
      have hby' : min b y = y := min_eq_right hyb
      have h2 : min c y - max b x ≤ 0 := by rw [hcy]; linarith [le_max_left b x]
      rw [max_eq_left h2, add_zero, hby', hcy]
    · rw [min_eq_left hby]
      rcases le_total b x with hbx | hxb
      · have h1 : b - max a x ≤ 0 := by linarith [le_max_right a x]
        rw [max_eq_left h1, zero_add, max_eq_right hbx, max_eq_right (hab.trans hbx)]
      · have hax_le_b : max a x ≤ b := max_le hab hxb
        have hb_le_cy : b ≤ min c y := le_min hbc hby
        rw [max_eq_left hxb, max_eq_right (sub_nonneg.mpr hax_le_b),
          max_eq_right (sub_nonneg.mpr hb_le_cy),
          max_eq_right (sub_nonneg.mpr (hax_le_b.trans hb_le_cy))]
        linarith

private lemma le_arensEellsSeminorm_sub_of_dist_int {c δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ_int : ∀ z : ℤ, δ ≤ |c - z|) (t : FreeAbelianTopologicalGroup.zeroAddSubgroup ℝ) :
    δ ≤ arensEellsSeminorm dist IsPseudoMetric.dist
      (toFreeLcsZero ℝ t - c • ⟨of 1 - of 0, of_sub_of_mem_zeroSubspace 1 0⟩) := by
  classical
  let St := (FreeAbelianTopologicalGroup.toFreeAbelianGroup t.val).support
  let S : Finset ℝ := insert 0 (insert 1 (St.filter fun y ↦ 0 ≤ y ∧ y ≤ 1))
  have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  have h1S : (1 : ℝ) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  have hS_bounds : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1 := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact ⟨le_rfl, zero_le_one⟩
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact ⟨zero_le_one, le_rfl⟩
      · exact (Finset.mem_filter.mp hx2).2
  have hcard_ge : 2 ≤ S.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact h0S
      · rw [Finset.mem_singleton.mp hx1]; exact h1S
    have h2 : ({0, 1} : Finset ℝ).card = 2 := by norm_num
    exact h2 ▸ Finset.card_le_card hsub
  let K : ℕ := S.card - 1
  have hcard_eq : S.card = K + 1 := by omega
  let s : Fin (K + 1) ↪o ℝ := S.orderEmbOfFin hcard_eq
  have hs0 : s 0 = 0 := by
    have h0_eq : (0 : Fin (K + 1)) = ⟨0, Nat.succ_pos K⟩ := rfl
    rw [h0_eq, Finset.orderEmbOfFin_zero hcard_eq (Nat.succ_pos K)]
    exact le_antisymm (Finset.min'_le S 0 h0S) (hS_bounds _ (Finset.min'_mem S _)).1
  have hslast : s (Fin.last K) = 1 := by
    have hlast_idx : (⟨K + 1 - 1, Nat.sub_lt (Nat.succ_pos K) (Nat.succ_pos 0)⟩ : Fin (K + 1)) =
        Fin.last K := by ext; simp
    rw [← hlast_idx, Finset.orderEmbOfFin_last hcard_eq (Nat.succ_pos K)]
    exact le_antisymm (hS_bounds _ (Finset.max'_mem S _)).2 (Finset.le_max' S 1 h1S)
  let mid : Fin K → ℝ := fun j ↦ (s j.castSucc + s j.succ) / 2
  have hmid_lt : ∀ j : Fin K, s j.castSucc < mid j ∧ mid j < s j.succ := fun j ↦ by
    have hlt : s j.castSucc < s j.succ := s.strictMono (Fin.castSucc_lt_succ)
    exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  let H : Fin K → ℝ := fun j ↦
    (∑ y ∈ St, if mid j < y then
      (FreeAddCommGroup.coeff y (FreeAbelianTopologicalGroup.toFreeAbelianGroup t.val) : ℝ)
    else 0) - c
  have hH_ge : ∀ j : Fin K, δ ≤ |H j| := fun j ↦ by
    let z : ℤ := ∑ y ∈ St, if mid j < y then
      FreeAddCommGroup.coeff y (FreeAbelianTopologicalGroup.toFreeAbelianGroup t.val) else 0
    have hH_eq : H j = (z : ℝ) - c := by
      simp only [H, z, Int.cast_sum]
      congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> simp
    rw [hH_eq, abs_sub_comm]
    exact hδ_int z
  let σ : Fin K → ℝ := fun j ↦ if 0 ≤ H j then 1 else -1
  have hσ_abs : ∀ j : Fin K, |σ j| = 1 := fun j ↦ by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_mul : ∀ j : Fin K, σ j * H j = |H j| := fun j ↦ by
    dsimp only [σ]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [neg_one_mul, abs_of_neg h]
  let ψ : ℝ → ℝ := fun x ↦ ∑ j : Fin K, σ j * clampInterval (s j.castSucc) (s j.succ) x
  have hψ_lip : ∀ x y : ℝ, |ψ x - ψ y| ≤ dist x y := by
    intro x y
    have hle_ordered : ∀ a b : ℝ, a ≤ b → |ψ b - ψ a| ≤ b - a := fun a b hab ↦ by
      dsimp only [ψ]
      rw [← Finset.sum_sub_distrib]
      have h1 : |∑ j : Fin K, (σ j * clampInterval (s j.castSucc) (s j.succ) b -
          σ j * clampInterval (s j.castSucc) (s j.succ) a)| ≤
          ∑ j : Fin K, |σ j * (clampInterval (s j.castSucc) (s j.succ) b -
            clampInterval (s j.castSucc) (s j.succ) a)| := by
        simpa [mul_sub] using Finset.abs_sum_le_sum_abs
          (fun j : Fin K ↦ σ j * (clampInterval (s j.castSucc) (s j.succ) b -
            clampInterval (s j.castSucc) (s j.succ) a)) Finset.univ
      refine h1.trans ?_
      have h2 : ∑ j : Fin K, |σ j * (clampInterval (s j.castSucc) (s j.succ) b -
          clampInterval (s j.castSucc) (s j.succ) a)| =
          ∑ j : Fin K, (clampInterval (s j.castSucc) (s j.succ) b -
            clampInterval (s j.castSucc) (s j.succ) a) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, hσ_abs j, one_mul, abs_of_nonneg (sub_nonneg.mpr (clampInterval_mono hab))]
      rw [h2]
      refine (Finset.sum_le_sum fun j _ ↦ clampInterval_sub_le_max hab).trans
        ((telescoping_sum_le_sub s s.monotone hab).trans ?_)
      refine max_le (sub_nonneg.mpr hab) ?_
      linarith [min_le_right (s (Fin.last K)) b, le_max_right (s 0) a]
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
      exact hle_ordered x y hxy
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hle_ordered y x hyx
  have hclamp_eval : ∀ y : ℝ, (y ∈ St ∨ y = 0 ∨ y = 1) → ∀ j : Fin K,
      clampInterval (s j.castSucc) (s j.succ) y =
        if mid j < y then s j.succ - s j.castSucc else 0 := by
    intro y hy j
    have hs_le : s j.castSucc ≤ s j.succ := s.monotone (Fin.castSucc_le_succ j)
    have h0_le_sj : 0 ≤ s j.castSucc := hs0 ▸ s.monotone (Fin.zero_le j.castSucc)
    have hsj_le_1 : s j.succ ≤ 1 := hslast ▸ s.monotone (Fin.le_last j.succ)
    rcases lt_or_ge y 0 with hy0 | hy0
    · have hnot : ¬ mid j < y := not_lt.mpr (hy0.le.trans (h0_le_sj.trans (hmid_lt j).1.le))
      simp only [hnot, ↓reduceIte]
      exact clampInterval_of_le (hy0.le.trans h0_le_sj)
    · rcases le_or_gt y 1 with hy1 | hy1
      · have hyS : y ∈ S := by
          rcases hy with hySt | rfl | rfl
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨hySt, hy0, hy1⟩))
          · exact h0S
          · exact h1S
        have hy_range : y ∈ Set.range s := by
          rw [Finset.range_orderEmbOfFin]
          exact hyS
        rcases hy_range with ⟨i, rfl⟩
        rcases le_or_gt i j.castSucc with hij | hij
        · have hsi : s i ≤ s j.castSucc := s.monotone hij
          have hnot : ¬ mid j < s i := not_lt.mpr (hsi.trans (hmid_lt j).1.le)
          simp only [hnot, ↓reduceIte]
          exact clampInterval_of_le hsi
        · have hsucc_le : j.succ ≤ i := hij
          have hsi : s j.succ ≤ s i := s.monotone hsucc_le
          have hlt_m : mid j < s i := (hmid_lt j).2.trans_le hsi
          simp only [hlt_m, ↓reduceIte]
          exact clampInterval_of_ge hs_le hsi
      · have hlt_m : mid j < y := lt_of_le_of_lt (le_trans (hmid_lt j).2.le hsj_le_1) hy1
        simp only [hlt_m, ↓reduceIte]
        exact clampInterval_of_ge hs_le (hsj_le_1.trans hy1.le)
  have hψ0 : ψ 0 = 0 := by
    simp only [ψ, hclamp_eval 0 (Or.inr (Or.inl rfl))]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h0_le_sj : 0 ≤ s j.castSucc := hs0 ▸ s.monotone (Fin.zero_le j.castSucc)
    have h0_le : 0 ≤ mid j := h0_le_sj.trans (hmid_lt j).1.le
    simp [not_lt.mpr h0_le]
  have hψ1 : ψ 1 = ∑ j : Fin K, σ j * (s j.succ - s j.castSucc) := by
    simp only [ψ, hclamp_eval 1 (Or.inr (Or.inr rfl))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsj_le_1 : s j.succ ≤ 1 := hslast ▸ s.monotone (Fin.le_last j.succ)
    have hm_lt1 : mid j < 1 := lt_of_lt_of_le (hmid_lt j).2 hsj_le_1
    simp [hm_lt1]
  have heval_t : evalFun ψ (toFreeLcs ℝ t.val) =
      ∑ j : Fin K, σ j * (s j.succ - s j.castSucc) *
        (∑ y ∈ St, if mid j < y then
          (FreeAddCommGroup.coeff y (FreeAbelianTopologicalGroup.toFreeAbelianGroup t.val) : ℝ)
        else 0) := by
    have ht_sum : toFreeLcs ℝ t.val =
        ∑ y ∈ St, (FreeAddCommGroup.coeff y
          (FreeAbelianTopologicalGroup.toFreeAbelianGroup t.val) : ℝ) • of y := by
      apply toFinsupp.injective
      ext x
      rw [toFreeLcs_coeff, map_sum, finsup_sum_apply]
      by_cases hx : x ∈ St
      · rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy; simp [toFinsupp_of, Finsupp.single_eq_of_ne (Ne.symm hy)]
        · intro hnot; exact absurd hx hnot
      · rw [Finset.sum_eq_zero fun y hy ↦ by
          have hne : y ≠ x := fun h ↦ hx (h ▸ hy)
          simp [toFinsupp_of, Finsupp.single_eq_of_ne (Ne.symm hne)]]
        have h0 : FreeAddCommGroup.coeff x
            (FreeAbelianTopologicalGroup.toFreeAbelianGroup t.val) = 0 := by
          by_contra hne
          exact hx ((FreeAddCommGroup.mem_support_iff x _).mpr hne)
        simp [h0]
    rw [ht_sum, map_sum]
    simp only [map_smul, evalFun_of, smul_eq_mul]
    have hrew : ∀ y ∈ St,
        (FreeAddCommGroup.coeff y (FreeAbelianTopologicalGroup.toFreeAbelianGroup t.val) : ℝ) *
          ψ y = ∑ j : Fin K, σ j * (s j.succ - s j.castSucc) *
            (if mid j < y then
              (FreeAddCommGroup.coeff y (FreeAbelianTopologicalGroup.toFreeAbelianGroup t.val) : ℝ)
            else 0) := fun y hy ↦ by
      simp only [ψ, hclamp_eval y (Or.inl hy), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
  have heval_diff :
      evalFun ψ ((toFreeLcsZero ℝ t -
        c • ⟨of 1 - of 0, of_sub_of_mem_zeroSubspace 1 0⟩ : zeroSubspace ℝ) :
          FreeLocallyConvexSpace ℝ) =
      ∑ j : Fin K, |H j| * (s j.succ - s j.castSucc) := by
    push_cast
    rw [map_sub, map_smul, map_sub, evalFun_of, evalFun_of, smul_eq_mul, toFreeLcsZero_coe,
      heval_t, hψ0, sub_zero, hψ1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc σ j * (s j.succ - s j.castSucc) *
            (∑ y ∈ St, if mid j < y then
              (FreeAddCommGroup.coeff y (FreeAbelianTopologicalGroup.toFreeAbelianGroup t.val) : ℝ)
            else 0) -
          c * (σ j * (s j.succ - s j.castSucc))
        = (σ j * H j) * (s j.succ - s j.castSucc) := by dsimp only [H]; ring
      _ = |H j| * (s j.succ - s j.castSucc) := by rw [hσ_mul j]
  have hsum_len : ∑ j : Fin K, (s j.succ - s j.castSucc) = 1 := by
    have htel : ∀ m : ℕ, ∀ f : Fin (m + 1) → ℝ,
        ∑ j : Fin m, (f j.succ - f j.castSucc) = f (Fin.last m) - f 0 := by
      intro m f
      induction m with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]
        have hstep := ih (fun j ↦ f j.castSucc)
        have hcast : ∑ i : Fin n, (f i.castSucc.succ - f i.castSucc.castSucc) =
            ∑ i : Fin n, (f i.succ.castSucc - f i.castSucc.castSucc) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
        rw [hcast, hstep]
        have hlast_succ : (Fin.last n).succ = Fin.last (n + 1) := rfl
        have h0_cast : (0 : Fin (n + 1)).castSucc = 0 := rfl
        rw [hlast_succ, h0_cast]
        ring
    rw [htel K s, hslast, hs0, sub_zero]
  have hge_δ : δ ≤ ∑ j : Fin K, |H j| * (s j.succ - s j.castSucc) := by
    calc δ = δ * 1 := (mul_one δ).symm
      _ = δ * ∑ j : Fin K, (s j.succ - s j.castSucc) := by rw [hsum_len]
      _ = ∑ j : Fin K, δ * (s j.succ - s j.castSucc) := Finset.mul_sum _ _ _
      _ ≤ ∑ j : Fin K, |H j| * (s j.succ - s j.castSucc) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hH_ge j)
            (sub_nonneg.mpr (s.monotone (Fin.castSucc_le_succ j)))
  have hbd := abs_evalFun_le_arensEellsSeminorm IsPseudoMetric.dist hψ_lip
    (toFreeLcsZero ℝ t - c • ⟨of 1 - of 0, of_sub_of_mem_zeroSubspace 1 0⟩)
  rw [heval_diff, abs_of_nonneg (hδ0.trans hge_δ)] at hbd
  exact hge_δ.trans hbd

/-- **Closedness of $A(X)$ in $L(X)$ for Tychonoff spaces**: for every Tychonoff (`T35Space`) space
`X`, `Set.range (toFreeLcs X)` is closed in `FreeLocallyConvexSpace X`. -/
theorem isClosed_range_toFreeLcs {X : Type u} [TopologicalSpace X] [T35Space X] :
    IsClosed (Set.range (toFreeLcs X)) := by
  classical
  have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro u hu
  by_cases haug : augmentation X u ∈ Set.range ((↑) : ℤ → ℝ)
  · rcases haug with ⟨m, hm⟩
    have hex_nonint : ∃ x₀ : X, toFinsupp u x₀ ∉ Set.range ((↑) : ℤ → ℝ) := by
      by_contra hall
      push Not at hall
      choose k hk using hall
      let a : FreeAddCommGroup X := (FreeAddCommGroup.equivFinsupp X).symm
        (Finsupp.onFinset (toFinsupp u).support k fun x hx ↦ by
          rw [Finsupp.mem_support_iff, ← hk x]
          exact Int.cast_ne_zero.mpr hx)
      refine hu ⟨FreeAbelianTopologicalGroup.toFreeAbelianGroup.symm a, ?_⟩
      apply toFinsupp.injective
      ext x
      rw [toFreeLcs_coeff, AddEquiv.apply_symm_apply]
      change ((FreeAddCommGroup.equivFinsupp X a) x : ℝ) = toFinsupp u x
      simp [a, hk x]
    obtain ⟨x₀, hx₀⟩ := hex_nonint
    let u' : FreeLocallyConvexSpace X := u - (m : ℝ) • of x₀
    have hu'_zero : u' ∈ zeroSubspace X := by
      rw [mem_zeroSubspace_iff, map_sub, map_smul, augmentation_of, smul_eq_mul, mul_one, ← hm,
        sub_self]
    have hx₀_u' : toFinsupp u' x₀ ∉ Set.range ((↑) : ℤ → ℝ) := by
      rintro ⟨z, hz⟩
      refine hx₀ ⟨z + m, ?_⟩
      rw [map_sub, map_smul, toFinsupp_of, sub_apply, smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one] at hz
      push_cast
      linarith
    obtain ⟨δ, hδ_pos, hδ_int⟩ := dist_int_pos_of_notMem hx₀_u'
    let A : Set (StoneCech X) := {stoneCechUnit x₀}
    let B : Set (StoneCech X) :=
      stoneCechUnit '' (((toFinsupp u').support.erase x₀ : Finset X) : Set X)
    have hAB_disj : Disjoint B A := by
      rw [Set.disjoint_iff]
      rintro _ ⟨⟨y, hy, rfl⟩, hyx₀⟩
      have heq : y = x₀ := isEmbedding_stoneCechUnit.injective (Set.mem_singleton_iff.mp hyx₀)
      subst heq
      exact (Finset.mem_erase.mp hy).1 rfl
    obtain ⟨g, hgB, hgA, -⟩ := exists_continuous_zero_one_of_isClosed
      (((Finset.finite_toSet _).image stoneCechUnit).isCompact.isClosed)
      isClosed_singleton hAB_disj
    let φ : C(X, ℝ) := ⟨fun x ↦ g (stoneCechUnit x), g.continuous.comp continuous_stoneCechUnit⟩
    have hmap_u' : map φ u' = (toFinsupp u' x₀) • (of (1 : ℝ) - of 0) := by
      conv_lhs => rw [eq_sum_of u']
      rw [map_sum]
      simp only [map_smul, map_of]
      have hx₀_supp : x₀ ∈ (toFinsupp u').support := by
        rw [Finsupp.mem_support_iff]
        intro h0
        exact hx₀_u' ⟨0, by simp [h0]⟩
      rw [← Finset.insert_erase hx₀_supp, Finset.sum_insert (Finset.notMem_erase x₀ _)]
      have hg1 : φ x₀ = 1 := hgA (Set.mem_singleton _)
      have hrest : ∑ x ∈ (toFinsupp u').support.erase x₀, (toFinsupp u' x) • of (φ x) =
          (∑ x ∈ (toFinsupp u').support.erase x₀, toFinsupp u' x) • of (0 : ℝ) := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hyB : stoneCechUnit y ∈ B := ⟨y, hy, rfl⟩
        have hg0 : φ y = 0 := hgB hyB
        rw [hg0]
      have hsum0 : toFinsupp u' x₀ + ∑ x ∈ (toFinsupp u').support.erase x₀, toFinsupp u' x = 0 := by
        rw [← Finset.sum_insert (Finset.notMem_erase x₀ _), Finset.insert_erase hx₀_supp,
          ← augmentation_eq_sum]
        exact hu'_zero
      have hrest_eq : ∑ x ∈ (toFinsupp u').support.erase x₀, toFinsupp u' x = -toFinsupp u' x₀ :=
        by linarith
      rw [hg1, hrest, hrest_eq, neg_smul, smul_sub, sub_eq_add_neg]
    let p_ae : Seminorm ℝ (FreeLocallyConvexSpace ℝ) :=
      (arensEellsSeminorm dist IsPseudoMetric.dist).comp (projZeroSubspace (0 : ℝ)).toLinearMap
    have hp_ae_cont : Continuous p_ae :=
      (continuous_arensEellsSeminorm IsContinuousPseudoMetric.dist).comp
        (projZeroSubspace (0 : ℝ)).continuous
    let U : Set (FreeLocallyConvexSpace X) :=
      { w | |augmentation X (w - u)| < 1 / 2 } ∩
        { w | p_ae (map φ (w - u)) < δ }
    have hU_nhds : U ∈ 𝓝 u := by
      refine Filter.inter_mem ?_ ?_
      · have hcont1 : Continuous fun w : FreeLocallyConvexSpace X ↦ |augmentation X (w - u)| :=
          ((augmentation X).continuous.comp (continuous_id.sub continuous_const)).abs
        exact (isOpen_Iio.preimage hcont1).mem_nhds (by simp)
      · have hcont2 : Continuous fun w : FreeLocallyConvexSpace X ↦ p_ae (map φ (w - u)) :=
          hp_ae_cont.comp ((map φ).continuous.comp (continuous_id.sub continuous_const))
        exact (isOpen_Iio.preimage hcont2).mem_nhds (by simp [hδ_pos])
    refine Filter.mem_of_superset hU_nhds ?_
    rintro _ ⟨hw_aug, hw_ae⟩ ⟨t, rfl⟩
    have haug_eq : FreeAbelianTopologicalGroup.augmentation X t = m := by
      have hlt : |(FreeAbelianTopologicalGroup.augmentation X t : ℝ) - m| < 1 / 2 := by
        simpa [map_sub, augmentation_toFreeLcs, ← hm] using hw_aug
      have h1 : (FreeAbelianTopologicalGroup.augmentation X t - m : ℝ) < 1 :=
        (le_abs_self _).trans_lt (hlt.trans (by norm_num))
      have h2 : (-1 : ℝ) < (FreeAbelianTopologicalGroup.augmentation X t - m : ℝ) := by
        linarith [neg_le_abs ((FreeAbelianTopologicalGroup.augmentation X t : ℝ) - m)]
      have h1z : FreeAbelianTopologicalGroup.augmentation X t - m < 1 := by exact_mod_cast h1
      have h2z : (-1 : ℤ) < FreeAbelianTopologicalGroup.augmentation X t - m := by
        exact_mod_cast h2
      omega
    let t' : FreeAbelianTopologicalGroup X := t - m • FreeAbelianTopologicalGroup.of x₀
    let t_R : FreeAbelianTopologicalGroup ℝ := FreeAbelianTopologicalGroup.map φ t'
    have ht_R_zero : t_R ∈ FreeAbelianTopologicalGroup.zeroAddSubgroup ℝ := by
      have hcomp_aug :
          FreeAbelianTopologicalGroup.augmentation ℝ (FreeAbelianTopologicalGroup.map φ t') =
            FreeAbelianTopologicalGroup.augmentation X t' := by
        have hhom : (FreeAbelianTopologicalGroup.augmentation ℝ).comp
            (FreeAbelianTopologicalGroup.map φ) =
            FreeAbelianTopologicalGroup.augmentation X :=
          FreeAbelianTopologicalGroup.hom_ext fun x ↦ by simp
        exact DFunLike.congr_fun hhom t'
      rw [FreeAbelianTopologicalGroup.mem_zeroAddSubgroup_iff, hcomp_aug, map_sub, map_zsmul,
        FreeAbelianTopologicalGroup.augmentation_of, smul_eq_mul, mul_one, haug_eq, sub_self]
    have hmap_toFreeLcs : map φ (toFreeLcs X t') = toFreeLcs ℝ t_R := by
      let lhsHom : FreeAbelianTopologicalGroup X →ₜ+ FreeLocallyConvexSpace ℝ :=
        { toAddMonoidHom := (map φ).toAddMonoidHom.comp (toFreeLcs X).toAddMonoidHom
          continuous_toFun := (map φ).continuous.comp (toFreeLcs X).continuous }
      let rhsHom : FreeAbelianTopologicalGroup X →ₜ+ FreeLocallyConvexSpace ℝ :=
        (toFreeLcs ℝ).comp (FreeAbelianTopologicalGroup.map φ)
      have hhom : lhsHom = rhsHom := FreeAbelianTopologicalGroup.hom_ext fun x ↦ by
        change map φ (toFreeLcs X (FreeAbelianTopologicalGroup.of x)) =
          toFreeLcs ℝ (FreeAbelianTopologicalGroup.map φ (FreeAbelianTopologicalGroup.of x))
        simp
      exact DFunLike.congr_fun hhom t'
    have hdiff_eq : map φ (toFreeLcs X t - u) =
        toFreeLcs ℝ t_R - (toFinsupp u' x₀) • (of (1 : ℝ) - of 0) := by
      have htu : toFreeLcs X t - u = toFreeLcs X t' - u' := by
        dsimp only [t', u']
        rw [map_sub, map_zsmul, toFreeLcs_of, Int.cast_smul_eq_zsmul ℝ]
        abel
      rw [htu, map_sub, hmap_toFreeLcs, hmap_u']
    have hproj_eq : projZeroSubspace (0 : ℝ) (map φ (toFreeLcs X t - u)) =
        toFreeLcsZero ℝ ⟨t_R, ht_R_zero⟩ -
          (toFinsupp u' x₀) • ⟨of 1 - of 0, of_sub_of_mem_zeroSubspace 1 0⟩ := by
      ext
      rw [hdiff_eq]
      have hmem : toFreeLcs ℝ t_R - (toFinsupp u' x₀) • (of (1 : ℝ) - of 0) ∈ zeroSubspace ℝ :=
        Submodule.sub_mem _ ((toFreeLcs_zeroAddSubgroup t_R).mpr ht_R_zero)
          (Submodule.smul_mem _ _ (of_sub_of_mem_zeroSubspace 1 0))
      rw [projZeroSubspace_of_mem (0 : ℝ) ⟨_, hmem⟩]
      rfl
    have hge := le_arensEellsSeminorm_sub_of_dist_int hδ_pos.le hδ_int ⟨t_R, ht_R_zero⟩
    have hlt : arensEellsSeminorm dist IsPseudoMetric.dist
        (toFreeLcsZero ℝ ⟨t_R, ht_R_zero⟩ -
          (toFinsupp u' x₀) • ⟨of 1 - of 0, of_sub_of_mem_zeroSubspace 1 0⟩) < δ := by
      change p_ae (map φ (toFreeLcs X t - u)) < δ at hw_ae
      have hp_eq : p_ae (map φ (toFreeLcs X t - u)) =
          arensEellsSeminorm dist IsPseudoMetric.dist
            (projZeroSubspace (0 : ℝ) (map φ (toFreeLcs X t - u))) := rfl
      rwa [hp_eq, hproj_eq] at hw_ae
    exact lt_irrefl _ (hge.trans_lt hlt)
  · obtain ⟨δ, hδ_pos, hδ_int⟩ := dist_int_pos_of_notMem haug
    let U : Set (FreeLocallyConvexSpace X) := { w | |augmentation X w - augmentation X u| < δ }
    have hU_nhds : U ∈ 𝓝 u := by
      have hcont : Continuous fun w : FreeLocallyConvexSpace X ↦
          |augmentation X w - augmentation X u| :=
        ((augmentation X).continuous.sub continuous_const).abs
      exact (isOpen_Iio.preimage hcont).mem_nhds (by simp [hδ_pos])
    refine Filter.mem_of_superset hU_nhds ?_
    rintro _ hw ⟨t, rfl⟩
    change |augmentation X (toFreeLcs X t) - augmentation X u| < δ at hw
    rw [augmentation_toFreeLcs, abs_sub_comm] at hw
    exact lt_irrefl _ ((hδ_int (FreeAbelianTopologicalGroup.augmentation X t)).trans_lt hw)

/-- **Tkachenko--Uspenskij closed embedding theorem**: for every Tychonoff (`T35Space`) space `X`,
the canonical continuous homomorphism `toFreeLcs X : FreeAbelianTopologicalGroup X →ₜ+
FreeLocallyConvexSpace X` is a closed topological embedding. -/
theorem isClosedEmbedding_toFreeLcs (X : Type u) [TopologicalSpace X] [T35Space X] :
    IsClosedEmbedding (toFreeLcs X) :=
  ⟨isEmbedding_toFreeLcs X, isClosed_range_toFreeLcs⟩

end ClosednessOfFreeAbelian

/-! ### Boundedness of $\ell^1$-mass and Stone--Čech comparison -/

section StoneCechAndBoundedness

/-- For any Tychonoff (`T35Space`) space `X`, every von Neumann bounded subset
`S ⊆ FreeLocallyConvexSpace X` has uniformly bounded $\ell^1$-mass
$\sum_{x \in \mathrm{supp}(w)} |c_w(x)|$. -/
theorem bddAbove_sum_abs_coeff_of_isVonNBounded {X : Type u} [TopologicalSpace X] [T35Space X]
    {S : Set (FreeLocallyConvexSpace X)} (hS : IsVonNBounded ℝ S) :
    BddAbove ((fun w : FreeLocallyConvexSpace X ↦
      ∑ x ∈ (toFinsupp w).support, |toFinsupp w x|) '' S) := by
  classical
  have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
  let evalBCF : FreeLocallyConvexSpace X → (X →ᵇ ℝ) →L[ℝ] ℝ := fun w ↦
    LinearMap.mkContinuous
      { toFun := fun f ↦ evalFun f.toContinuousMap w
        map_add' := fun f₁ f₂ ↦ by
          rw [evalFun_eq_sum, evalFun_eq_sum, evalFun_eq_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          change toFinsupp w x * (f₁ x + f₂ x) = toFinsupp w x * f₁ x + toFinsupp w x * f₂ x
          ring
        map_smul' := fun r f ↦ by
          rw [evalFun_eq_sum, evalFun_eq_sum, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          change toFinsupp w x * (r * f x) = r * (toFinsupp w x * f x)
          ring }
      (∑ x ∈ (toFinsupp w).support, |toFinsupp w x|)
      fun f ↦ by
        rw [Real.norm_eq_abs]
        change |evalFun f.toContinuousMap w| ≤ _
        rw [evalFun_eq_sum]
        calc |∑ x ∈ (toFinsupp w).support, toFinsupp w x * f x|
            ≤ ∑ x ∈ (toFinsupp w).support, |toFinsupp w x * f x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x ∈ (toFinsupp w).support, |toFinsupp w x| * ‖f‖ :=
              Finset.sum_le_sum fun x _ ↦ by
                rw [abs_mul, ← Real.norm_eq_abs (f x)]
                exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (abs_nonneg _)
          _ = (∑ x ∈ (toFinsupp w).support, |toFinsupp w x|) * ‖f‖ :=
              (Finset.sum_mul _ _ _).symm
  have hp_bdd : ∀ f : X →ᵇ ℝ, ∃ C : ℝ, ∀ w : S, ‖evalBCF w.val f‖ ≤ C := fun f ↦ by
    have himg : IsBounded ((lift f.toContinuousMap) '' S) :=
      (NormedSpace.isVonNBounded_iff ℝ).mp (hS.image (lift f.toContinuousMap))
    obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp himg
    refine ⟨C, fun w ↦ ?_⟩
    have hmem : lift f.toContinuousMap w.val ∈ (lift f.toContinuousMap) '' S :=
      ⟨w.val, w.property, rfl⟩
    have heq_eval : evalBCF w.val f = lift f.toContinuousMap w.val := by
      have hh := hom_ext (φ := lift f.toContinuousMap)
        (ψ := { toLinearMap := evalFun f.toContinuousMap
                cont := (lift f.toContinuousMap).continuous })
        fun x ↦ by simp
      exact (DFunLike.congr_fun hh w.val).symm
    have hball := Metric.mem_closedBall.mp (hC hmem)
    rw [dist_zero_right] at hball
    rwa [heq_eval]
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun w : S ↦ evalBCF w.val) hp_bdd
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨w, hwS, rfl⟩
  let P : Set (StoneCech X) :=
    stoneCechUnit '' (((toFinsupp w).support.filter fun x ↦ 0 ≤ toFinsupp w x) : Set X)
  let N : Set (StoneCech X) :=
    stoneCechUnit '' (((toFinsupp w).support.filter fun x ↦ toFinsupp w x < 0) : Set X)
  have hP_closed : IsClosed P :=
    ((Finset.finite_toSet _).image stoneCechUnit).isCompact.isClosed
  have hN_closed : IsClosed N :=
    ((Finset.finite_toSet _).image stoneCechUnit).isCompact.isClosed
  have hPN_disj : Disjoint N P := by
    rw [Set.disjoint_iff]
    rintro _ ⟨⟨x, hxN, rfl⟩, ⟨y, hyP, hxy⟩⟩
    have heq : x = y := isEmbedding_stoneCechUnit.injective hxy.symm
    subst heq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hxN hyP
    linarith [hxN.2, hyP.2]
  obtain ⟨g, hg0, hg1, hgIcc⟩ :=
    exists_continuous_zero_one_of_isClosed hN_closed hP_closed hPN_disj
  let F : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ 2 * g (stoneCechUnit x) - 1)
    ((continuous_const.mul (g.continuous.comp continuous_stoneCechUnit)).sub continuous_const)
    1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      obtain ⟨hlo, hhi⟩ := hgIcc (stoneCechUnit x)
      exact ⟨by linarith, by linarith⟩
  have hF_norm : ‖F‖ ≤ 1 := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _
  have heval_eq : evalBCF w F = ∑ x ∈ (toFinsupp w).support, |toFinsupp w x| := by
    change evalFun F.toContinuousMap w = _
    rw [evalFun_eq_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rcases le_or_gt 0 (toFinsupp w x) with hpos | hneg
    · have hxP : stoneCechUnit x ∈ P := ⟨x, Finset.mem_filter.mpr ⟨hx, hpos⟩, rfl⟩
      have hg_val : g (stoneCechUnit x) = 1 := hg1 hxP
      change toFinsupp w x * (2 * g (stoneCechUnit x) - 1) = |toFinsupp w x|
      rw [hg_val, abs_of_nonneg hpos]; ring
    · have hxN : stoneCechUnit x ∈ N := ⟨x, Finset.mem_filter.mpr ⟨hx, hneg⟩, rfl⟩
      have hg_val : g (stoneCechUnit x) = 0 := hg0 hxN
      change toFinsupp w x * (2 * g (stoneCechUnit x) - 1) = |toFinsupp w x|
      rw [hg_val, abs_of_neg hneg]; ring
  have hle_op : |evalBCF w F| ≤ ‖evalBCF w‖ * ‖F‖ := (evalBCF w).le_opNorm F
  rw [heval_eq, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hle_op
  have hMw : ‖evalBCF w‖ ≤ max M 0 := (hM ⟨w, hwS⟩).trans (le_max_left M 0)
  calc ∑ x ∈ (toFinsupp w).support, |toFinsupp w x|
      ≤ ‖evalBCF w‖ * ‖F‖ := hle_op
    _ ≤ max M 0 * 1 := mul_le_mul hMw hF_norm (norm_nonneg _) (le_max_right M 0)
    _ = max M 0 := mul_one _

/-- Canonical continuous linear map
`FreeLocallyConvexSpace X →L[ℝ] FreeLocallyConvexSpace (StoneCech X)` induced by `stoneCechUnit`. -/
@[expose] def toStoneCech (X : Type u) [TopologicalSpace X] :
    FreeLocallyConvexSpace X →L[ℝ] FreeLocallyConvexSpace (StoneCech X) :=
  map ⟨stoneCechUnit, continuous_stoneCechUnit⟩

@[simp]
theorem toStoneCech_of {X : Type u} [TopologicalSpace X] (x : X) :
    toStoneCech X (of x) = of (stoneCechUnit x) :=
  map_of ⟨stoneCechUnit, continuous_stoneCechUnit⟩ x

/-- `toStoneCech X` has dense range for every topological space `X`. -/
theorem denseRange_toStoneCech (X : Type u) [TopologicalSpace X] :
    DenseRange (toStoneCech X) := by
  let S : Submodule ℝ (FreeLocallyConvexSpace (StoneCech X)) :=
    (LinearMap.range (toStoneCech X).toLinearMap).topologicalClosure
  have hS_closed : IsClosed (S : Set (FreeLocallyConvexSpace (StoneCech X))) :=
    Submodule.isClosed_topologicalClosure _
  have hgen_sub : Set.range (of : StoneCech X → FreeLocallyConvexSpace (StoneCech X)) ⊆ S := by
    rintro _ ⟨p, rfl⟩
    have hp : p ∈ closure (Set.range (stoneCechUnit : X → StoneCech X)) :=
      denseRange_stoneCechUnit p
    have hof_p : of p ∈ closure (of '' Set.range (stoneCechUnit : X → StoneCech X)) :=
      image_closure_subset_closure_image continuous_of ⟨p, hp, rfl⟩
    refine closure_minimal ?_ hS_closed hof_p
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact subset_closure ⟨of x, toStoneCech_of x⟩
  have hspan_le : Submodule.span ℝ
      (Set.range (of : StoneCech X → FreeLocallyConvexSpace (StoneCech X))) ≤ S :=
    Submodule.span_le.mpr hgen_sub
  rw [span_range_of, top_le_iff] at hspan_le
  intro z
  have hz : z ∈ (S : Set (FreeLocallyConvexSpace (StoneCech X))) := by
    rw [hspan_le]; trivial
  exact hz

/-- For every Tychonoff (`T35Space`) space `X`, `toStoneCech X` is injective. -/
theorem toStoneCech_injective {X : Type u} [TopologicalSpace X] [T35Space X] :
    Function.Injective (toStoneCech X) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro u hu
  apply toFinsupp.injective
  ext x
  rw [map_zero, FunLike.coe_zero, Pi.zero_apply]
  have h0 := congrArg (fun z ↦ toFinsupp z (stoneCechUnit x)) hu
  have hsum_u : toStoneCech X u =
      ∑ y ∈ (toFinsupp u).support, (toFinsupp u y) • of (stoneCechUnit y) := by
    conv_lhs => rw [eq_sum_of u]
    rw [map_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [map_smul, toStoneCech_of]
  rw [hsum_u, map_sum, finsup_sum_apply, map_zero, FunLike.coe_zero, Pi.zero_apply] at h0
  by_cases hx : x ∈ (toFinsupp u).support
  · rw [Finset.sum_eq_single x] at h0
    · simpa [toFinsupp_of] using h0
    · intro y _ hy
      have hne : stoneCechUnit y ≠ stoneCechUnit x :=
        fun h ↦ hy (isEmbedding_stoneCechUnit.injective h)
      simp [toFinsupp_of, Finsupp.single_eq_of_ne (Ne.symm hne)]
    · intro hnot; exact absurd hx hnot
  · exact Finsupp.notMem_support_iff.mp hx

private structure PseudoMetricCopy {X : Type u} [TopologicalSpace X]
    (_d : PaperLib.TopologicalSpace.ContinuousPseudometric X) where
  val : X

private lemma exists_stoneCech_extension_pseudoMetric {X : Type u} [TopologicalSpace X]
    [TopologicalSpace.IsPseudocompact X]
    (d : PaperLib.TopologicalSpace.ContinuousPseudometric X) :
    ∃ dβ : PaperLib.TopologicalSpace.ContinuousPseudometric (StoneCech X),
      ∀ x y : X, dβ.dist (stoneCechUnit x) (stoneCechUnit y) = d.dist x y := by
  let _ : PseudoMetricSpace (PseudoMetricCopy d) :=
    { dist := fun a b ↦ d.dist a.val b.val
      dist_self := fun a ↦ d.dist_self a.val
      dist_comm := fun a b ↦ d.dist_comm a.val b.val
      dist_triangle := fun a b c ↦ d.dist_triangle a.val b.val c.val }
  let toCopy : X → PseudoMetricCopy d := fun x ↦ ⟨x⟩
  have htoCopy_cont : Continuous toCopy := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hcont : Continuous fun x : X ↦ d.dist x x₀ :=
      d.continuous_dist.comp (continuous_id.prodMk continuous_const)
    exact (isOpen_Iio.preimage hcont).mem_nhds (by simp [hε])
  let qMap : X → SeparationQuotient (PseudoMetricCopy d) :=
    SeparationQuotient.mk ∘ toCopy
  have hq_cont : Continuous qMap := SeparationQuotient.continuous_mk.comp htoCopy_cont
  have hq_surj : Function.Surjective qMap := fun q ↦ by
    obtain ⟨⟨x⟩, rfl⟩ := SeparationQuotient.surjective_mk q
    exact ⟨x, rfl⟩
  have hQ_ps : TopologicalSpace.IsPseudocompact (SeparationQuotient (PseudoMetricCopy d)) :=
    TopologicalSpace.IsPseudocompact.of_continuous_surjective hq_cont hq_surj
  have _ : CompactSpace (SeparationQuotient (PseudoMetricCopy d)) :=
    hQ_ps.compactSpace_of_metrizableSpace
  let F : StoneCech X → SeparationQuotient (PseudoMetricCopy d) := stoneCechExtend hq_cont
  have hF_cont : Continuous F := continuous_stoneCechExtend hq_cont
  refine ⟨(IsContinuousPseudoMetric.dist.comp ⟨F, hF_cont⟩).toContinuousPseudometric,
    fun x y ↦ ?_⟩
  rw [IsContinuousPseudoMetric.toContinuousPseudometric_dist]
  change dist (F (stoneCechUnit x)) (F (stoneCechUnit y)) = d.dist x y
  have hFx : F (stoneCechUnit x) = qMap x := stoneCechExtend_stoneCechUnit hq_cont x
  have hFy : F (stoneCechUnit y) = qMap y := stoneCechExtend_stoneCechUnit hq_cont y
  rw [hFx, hFy]
  exact SeparationQuotient.dist_mk (toCopy x) (toCopy y)

private lemma arensEellsSeminorm_toStoneCech_eq {X : Type u} [TopologicalSpace X]
    {d : X → X → ℝ} (hd : IsPseudoMetric d) {dβ : StoneCech X → StoneCech X → ℝ}
    (hdβ : IsPseudoMetric dβ) (hext : ∀ x y : X, dβ (stoneCechUnit x) (stoneCechUnit y) = d x y)
    (v : zeroSubspace X) :
    arensEellsSeminorm dβ hdβ
        ⟨toStoneCech X v.val, by
          rw [mem_zeroSubspace_iff]
          have hhom : (augmentation (StoneCech X)).comp (toStoneCech X) = augmentation X :=
            hom_ext fun x ↦ by simp
          exact (DFunLike.congr_fun hhom v.val).trans v.property⟩ =
      arensEellsSeminorm d hd v := by
  let vβ : zeroSubspace (StoneCech X) := ⟨toStoneCech X v.val, by
    rw [mem_zeroSubspace_iff]
    have hhom : (augmentation (StoneCech X)).comp (toStoneCech X) = augmentation X :=
      hom_ext fun x ↦ by simp
    exact (DFunLike.congr_fun hhom v.val).trans v.property⟩
  rw [arensEellsSeminorm_eq_sSup_lipschitz hdβ vβ, arensEellsSeminorm_eq_sSup_lipschitz hd v]
  have heval_comp : ∀ fβ : StoneCech X → ℝ,
      evalFun fβ (vβ : FreeLocallyConvexSpace (StoneCech X)) =
        evalFun (fβ ∘ stoneCechUnit) (v : FreeLocallyConvexSpace X) := fun fβ ↦ by
    change evalFun fβ (toStoneCech X v.val) = evalFun (fβ ∘ stoneCechUnit) v.val
    conv_lhs => rw [eq_sum_of v.val]
    rw [map_sum, map_sum, evalFun_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, map_smul, toStoneCech_of, evalFun_of, smul_eq_mul, smul_eq_mul,
      Function.comp_apply]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, fun _ ↦ 0, fun _ _ ↦ by simpa using hdβ.nonneg _ _,
        by simp [evalFun_eq_sum]⟩ ?_
    rintro _ ⟨fβ, hfβ, rfl⟩
    refine le_csSup ⟨arensEellsSeminorm d hd v, by
      rintro _ ⟨f, hf, rfl⟩
      exact abs_evalFun_le_arensEellsSeminorm hd hf v⟩ ⟨fβ ∘ stoneCechUnit, fun x y ↦ ?_, ?_⟩
    · simpa only [Function.comp_apply, hext] using hfβ (stoneCechUnit x) (stoneCechUnit y)
    · rw [heval_comp]
  · by_cases hsupp : (toFinsupp (v : FreeLocallyConvexSpace X)).support.Nonempty
    · refine csSup_le ⟨0, fun _ ↦ 0, fun _ _ ↦ by simpa using hd.nonneg _ _,
          by simp [evalFun_eq_sum]⟩ ?_
      rintro _ ⟨f, hf, rfl⟩
      let Sx := (toFinsupp (v : FreeLocallyConvexSpace X)).support
      let fβ : StoneCech X → ℝ := fun p ↦
        Sx.sup' hsupp fun x ↦ f x - dβ (stoneCechUnit x) p
      have hfβ_lip : ∀ p q : StoneCech X, |fβ p - fβ q| ≤ dβ p q := fun p q ↦ by
        have hpq : ∀ a b : StoneCech X, fβ a ≤ fβ b + dβ a b := fun a b ↦
          Finset.sup'_le hsupp _ fun x hx ↦ by
            have hle_b : f x - dβ (stoneCechUnit x) b ≤ fβ b :=
              Finset.le_sup' (fun z ↦ f z - dβ (stoneCechUnit z) b) hx
            linarith [hdβ.triangle (stoneCechUnit x) a b]
        exact abs_sub_le_iff.mpr ⟨by linarith [hpq p q], by linarith [hpq q p, hdβ.symm p q]⟩
      have hfβ_eq_on : ∀ y ∈ Sx, fβ (stoneCechUnit y) = f y := fun y hy ↦ by
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le hsupp _ fun x _ ↦ ?_
          rw [hext]
          have hxy := (abs_le.mp (hf x y)).2
          linarith [hd.symm x y]
        · have h := Finset.le_sup' (fun x ↦ f x - dβ (stoneCechUnit x) (stoneCechUnit y)) hy
          simpa [hdβ.self] using h
      have heval_eq : evalFun fβ (vβ : FreeLocallyConvexSpace (StoneCech X)) =
          evalFun f (v : FreeLocallyConvexSpace X) := by
        rw [heval_comp, evalFun_eq_sum, evalFun_eq_sum]
        exact Finset.sum_congr rfl fun y hy ↦ by rw [Function.comp_apply, hfβ_eq_on y hy]
      refine le_csSup ⟨arensEellsSeminorm dβ hdβ vβ, by
        rintro _ ⟨g, hg, rfl⟩
        exact abs_evalFun_le_arensEellsSeminorm hdβ hg vβ⟩ ⟨fβ, hfβ_lip, ?_⟩
      rw [heval_eq]
    · rw [Finset.not_nonempty_iff_eq_empty] at hsupp
      have hv0 : v = 0 := by
        apply Subtype.ext
        apply toFinsupp.injective
        ext x
        have hnot : x ∉ (toFinsupp (v : FreeLocallyConvexSpace X)).support := by simp [hsupp]
        simpa using Finsupp.notMem_support_iff.mp hnot
      have hvβ0 : vβ = 0 := by
        apply Subtype.ext
        change toStoneCech X v.val = 0
        rw [hv0, Submodule.coe_zero, map_zero]
      rw [← arensEellsSeminorm_eq_sSup_lipschitz hd v,
        ← arensEellsSeminorm_eq_sSup_lipschitz hdβ vβ, hv0, hvβ0, map_zero, map_zero]

/-- **Stone--Čech embedding for pseudocompact spaces**: if `X` is a Tychonoff pseudocompact space,
`toStoneCech X : FreeLocallyConvexSpace X →L[ℝ] FreeLocallyConvexSpace (StoneCech X)` is a
topological embedding. -/
theorem isEmbedding_toStoneCech_of_isPseudocompact {X : Type u} [TopologicalSpace X] [T35Space X]
    [TopologicalSpace.IsPseudocompact X] :
    IsEmbedding (toStoneCech X) := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    refine ⟨?_, toStoneCech_injective⟩
    rw [isInducing_iff_nhds]
    intro u₀
    refine le_antisymm (map_le_iff_le_comap.mp (toStoneCech X).continuous.continuousAt) ?_
    have haug_comp : (augmentation (StoneCech X)).comp (toStoneCech X) = augmentation X :=
      hom_ext fun x ↦ by simp
    have h0 : ∀ U ∈ 𝓝 (0 : FreeLocallyConvexSpace X),
        U ∈ Filter.comap (toStoneCech X) (𝓝 0) := by
      intro U hU
      have hpre_split : (equivZeroSubspaceProdReal x₀).symm ⁻¹' U ∈
          𝓝 ((0 : zeroSubspace X), (0 : ℝ)) :=
        (equivZeroSubspaceProdReal x₀).symm.continuous.continuousAt (by simpa using hU)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre_split
      rcases hpre_split with ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩
      obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hU₂
      obtain ⟨⟨s, r₁⟩, hr₁_pos, hsr₁⟩ :=
        (withSeminorms_arensEellsSeminorm (X := X)).hasBasis_zero_ball.mem_iff.mp hU₁
      classical
      choose dβ hdβ_ext using fun d : PaperLib.TopologicalSpace.ContinuousPseudometric X ↦
        exists_stoneCech_extension_pseudoMetric d
      let pβ_fam :
          PaperLib.TopologicalSpace.ContinuousPseudometric (StoneCech X) →
            Seminorm ℝ (zeroSubspace (StoneCech X)) :=
        fun D ↦ arensEellsSeminorm D.dist D.isContinuousPseudoMetric.toIsPseudoMetric
      let sβ : Finset (PaperLib.TopologicalSpace.ContinuousPseudometric (StoneCech X)) :=
        s.image dβ
      have hball_β : (sβ.sup pβ_fam).ball 0 r₁ ∈ 𝓝 (0 : zeroSubspace (StoneCech X)) :=
        (withSeminorms_arensEellsSeminorm (X := StoneCech X)).hasBasis_zero_ball.mem_of_mem
          (i := (sβ, r₁)) hr₁_pos
      let W : Set (FreeLocallyConvexSpace (StoneCech X)) :=
        projZeroSubspace (stoneCechUnit x₀) ⁻¹' ((sβ.sup pβ_fam).ball 0 r₁) ∩
          { z | |augmentation (StoneCech X) z| < r₂ }
      have hW_nhds : W ∈ 𝓝 (0 : FreeLocallyConvexSpace (StoneCech X)) := by
        refine Filter.inter_mem ?_ ?_
        · exact (projZeroSubspace (stoneCechUnit x₀)).continuous.continuousAt
            (by simpa using hball_β)
        · exact (isOpen_Iio.preimage (augmentation (StoneCech X)).continuous.abs).mem_nhds
            (by simp [hr₂_pos])
      refine Filter.mem_of_superset (Filter.preimage_mem_comap hW_nhds) ?_
      rintro u ⟨hu₁, hu₂⟩
      have haug_u : augmentation (StoneCech X) (toStoneCech X u) = augmentation X u :=
        DFunLike.congr_fun haug_comp u
      have hproj_eq : (projZeroSubspace (stoneCechUnit x₀) (toStoneCech X u) :
          FreeLocallyConvexSpace (StoneCech X)) = toStoneCech X (projZeroSubspace x₀ u).val := by
        simp [projZeroSubspace_apply, map_sub, map_smul, toStoneCech_of, haug_u]
      have hmem_U₁ : projZeroSubspace x₀ u ∈ U₁ := by
        refine hsr₁ ?_
        change projZeroSubspace (stoneCechUnit x₀) (toStoneCech X u) ∈
          (sβ.sup pβ_fam).ball 0 r₁ at hu₁
        rw [Seminorm.mem_ball_zero] at hu₁ ⊢
        refine Seminorm.finset_sup_apply_lt hr₁_pos fun d hd_mem ↦ ?_
        have hdβ_mem : dβ d ∈ sβ := Finset.mem_image_of_mem dβ hd_mem
        have hle_sup : pβ_fam (dβ d) (projZeroSubspace (stoneCechUnit x₀) (toStoneCech X u)) ≤
            (sβ.sup pβ_fam) (projZeroSubspace (stoneCechUnit x₀) (toStoneCech X u)) :=
          (Finset.le_sup (f := pβ_fam) hdβ_mem) _
        have heq_ae : pβ_fam (dβ d) (projZeroSubspace (stoneCechUnit x₀) (toStoneCech X u)) =
            arensEellsSeminorm d.dist d.isContinuousPseudoMetric.toIsPseudoMetric
              (projZeroSubspace x₀ u) := by
          have hsub_eq : projZeroSubspace (stoneCechUnit x₀) (toStoneCech X u) =
              ⟨toStoneCech X (projZeroSubspace x₀ u).val, by
                rw [mem_zeroSubspace_iff]
                exact (DFunLike.congr_fun haug_comp _).trans (projZeroSubspace x₀ u).property⟩ :=
            Subtype.ext hproj_eq
          rw [hsub_eq]
          exact arensEellsSeminorm_toStoneCech_eq d.isContinuousPseudoMetric.toIsPseudoMetric
            (dβ d).isContinuousPseudoMetric.toIsPseudoMetric (hdβ_ext d) (projZeroSubspace x₀ u)
        exact heq_ae ▸ hle_sup.trans_lt hu₁
      have hmem_U₂ : augmentation X u ∈ U₂ := by
        refine hr₂_sub ?_
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, ← haug_u]
        exact hu₂
      have hpair : (projZeroSubspace x₀ u, augmentation X u) ∈ U₁ ×ˢ U₂ := ⟨hmem_U₁, hmem_U₂⟩
      have h_equiv : (equivZeroSubspaceProdReal x₀).symm
          (projZeroSubspace x₀ u, augmentation X u) = u :=
        (equivZeroSubspaceProdReal x₀).left_inv u
      simpa [h_equiv] using hU₁₂ hpair
    intro U hU
    have hU0 : (fun z ↦ u₀ + z) ⁻¹' U ∈ 𝓝 (0 : FreeLocallyConvexSpace X) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU)
    rcases Filter.mem_comap.mp (h0 _ hU0) with ⟨W, hW0, hWU⟩
    let W' := (fun y ↦ y - toStoneCech X u₀) ⁻¹' W
    have hW'_nhds : W' ∈ 𝓝 (toStoneCech X u₀) :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa using hW0)
    refine Filter.mem_of_superset (Filter.preimage_mem_comap hW'_nhds) fun z hz ↦ ?_
    have hz_diff : toStoneCech X (z - u₀) ∈ W := by simpa [W', map_sub] using hz
    have hmem : u₀ + (z - u₀) ∈ U := hWU hz_diff
    simpa using hmem
  · have : IsEmpty X := not_nonempty_iff.mp hX
    have : Subsingleton (FreeLocallyConvexSpace X) := inferInstance
    refine ⟨isInducing_iff_nhds.mpr fun u ↦ le_antisymm
      (map_le_iff_le_comap.mp (toStoneCech X).continuous.continuousAt) ?_,
      Function.injective_of_subsingleton _⟩
    intro U hU
    refine Filter.mem_of_superset (Filter.preimage_mem_comap Filter.univ_mem) fun b _ ↦ ?_
    rw [Subsingleton.elim b u]
    exact mem_of_mem_nhds hU

end StoneCechAndBoundedness

/-! ### Non-completeness of `L(X)` for non-compact pseudocompact spaces -/

section NonCompletenessPseudocompact

/-- **Non-completeness of $L(X)$ for non-compact pseudocompact spaces**: if `X` is a Tychonoff
(`T35Space`) pseudocompact space that is not compact, then `FreeLocallyConvexSpace X` is not
complete with respect to its canonical additive uniformity. -/
theorem not_completeSpace_of_isPseudocompact_not_compact {X : Type u} [TopologicalSpace X]
    [T35Space X] [TopologicalSpace.IsPseudocompact X] (hnot_comp : ¬ CompactSpace X) :
    ¬ @CompleteSpace (FreeLocallyConvexSpace X)
      (IsTopologicalAddGroup.rightUniformSpace (FreeLocallyConvexSpace X)) := by
  classical
  intro hcompl
  let _ : UniformSpace (FreeLocallyConvexSpace X) :=
    IsTopologicalAddGroup.rightUniformSpace (FreeLocallyConvexSpace X)
  let _ : IsUniformAddGroup (FreeLocallyConvexSpace X) := isUniformAddGroup_of_addCommGroup
  let _ : UniformSpace (FreeLocallyConvexSpace (StoneCech X)) :=
    IsTopologicalAddGroup.rightUniformSpace (FreeLocallyConvexSpace (StoneCech X))
  let _ : IsUniformAddGroup (FreeLocallyConvexSpace (StoneCech X)) :=
    isUniformAddGroup_of_addCommGroup
  have hemb : IsEmbedding (toStoneCech X) := isEmbedding_toStoneCech_of_isPseudocompact
  have hue : IsUniformEmbedding (toStoneCech X) :=
    AddMonoidHom.isUniformEmbedding_of_isEmbedding (f := (toStoneCech X).toAddMonoidHom) hemb
  have hcomplete_range : IsComplete (Set.range (toStoneCech X)) :=
    (completeSpace_iff_isComplete_range hue.isUniformInducing).mp hcompl
  have hclosed_range : IsClosed (Set.range (toStoneCech X)) := hcomplete_range.isClosed
  have hrange_univ : Set.range (toStoneCech X) = Set.univ := by
    rw [← hclosed_range.closure_eq, (denseRange_toStoneCech X).closure_eq]
  have hsurj_unit : Function.Surjective (stoneCechUnit : X → StoneCech X) := by
    intro p
    have hmem : (of p : FreeLocallyConvexSpace (StoneCech X)) ∈ Set.range (toStoneCech X) := by
      rw [hrange_univ]; trivial
    rcases hmem with ⟨u, hu⟩
    have hsupp_ne : (toFinsupp (of p : FreeLocallyConvexSpace (StoneCech X))).support.Nonempty := by
      refine ⟨p, ?_⟩
      rw [Finsupp.mem_support_iff, toFinsupp_of, Finsupp.single_eq_same]
      exact one_ne_zero
    rw [← hu] at hsupp_ne
    rcases hsupp_ne with ⟨q, hq⟩
    have hq_sum : toFinsupp (toStoneCech X u) q ≠ 0 := Finsupp.mem_support_iff.mp hq
    have hq_eq : q = p := by
      rw [hu, toFinsupp_of] at hq_sum
      by_contra hne
      exact hq_sum (Finsupp.single_eq_of_ne hne)
    subst hq_eq
    have hsum_u : toStoneCech X u =
        ∑ y ∈ (toFinsupp u).support, (toFinsupp u y) • of (stoneCechUnit y) := by
      conv_lhs => rw [eq_sum_of u]
      rw [map_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [map_smul, toStoneCech_of]
    rw [hsum_u, map_sum, finsup_sum_apply] at hq_sum
    obtain ⟨x, -, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq_sum
    refine ⟨x, ?_⟩
    by_contra hne
    rw [map_smul, toFinsupp_of, smul_apply,
      Finsupp.single_eq_of_ne (Ne.symm hne), smul_zero] at hx_ne
    exact hx_ne rfl
  exact hnot_comp (isEmbedding_stoneCechUnit.toHomeomorphOfSurjective hsurj_unit).symm.compactSpace

/-- Concrete witness on `[0, ω₁)` (`TopologicalSpace.FirstUncountableOrdinal`):
`FreeLocallyConvexSpace TopologicalSpace.FirstUncountableOrdinal` is not complete, even though
`FirstUncountableOrdinal` is nontrivial, $T_5$ (hence Tychonoff), first-countable, locally compact,
and countably compact. -/
theorem not_completeSpace_firstUncountableOrdinal :
    ¬ @CompleteSpace (FreeLocallyConvexSpace TopologicalSpace.FirstUncountableOrdinal)
      (IsTopologicalAddGroup.rightUniformSpace
        (FreeLocallyConvexSpace TopologicalSpace.FirstUncountableOrdinal)) := by
  have _ : T5Space TopologicalSpace.FirstUncountableOrdinal :=
    TopologicalSpace.t5Space_firstUncountableOrdinal
  have _ : TopologicalSpace.IsPseudocompact TopologicalSpace.FirstUncountableOrdinal :=
    TopologicalSpace.isPseudocompact_firstUncountableOrdinal
  exact not_completeSpace_of_isPseudocompact_not_compact
    TopologicalSpace.not_compactSpace_firstUncountableOrdinal

/-- Existence of a nontrivial Tychonoff locally compact first-countable space `X` whose free
locally convex space `FreeLocallyConvexSpace X` fails completeness. -/
theorem exists_t35Space_not_completeSpace :
    ∃ (X : Type 1) (_ : Nontrivial X) (t : TopologicalSpace X),
      @T35Space X t ∧ @LocallyCompactSpace X t ∧ @FirstCountableTopology X t ∧
      ¬ @CompleteSpace (@FreeLocallyConvexSpace X t)
        (@IsTopologicalAddGroup.rightUniformSpace (@FreeLocallyConvexSpace X t) _
          (@FreeLocallyConvexSpace.instTopologicalSpace X t)
          (@FreeLocallyConvexSpace.instIsTopologicalAddGroup X t)) :=
  have _ : T5Space TopologicalSpace.FirstUncountableOrdinal :=
    TopologicalSpace.t5Space_firstUncountableOrdinal
  ⟨TopologicalSpace.FirstUncountableOrdinal, inferInstance, inferInstance,
    inferInstance, TopologicalSpace.locallyCompactSpace_firstUncountableOrdinal,
    TopologicalSpace.firstCountableTopology_firstUncountableOrdinal_order,
    not_completeSpace_firstUncountableOrdinal⟩

end NonCompletenessPseudocompact

end FreeLocallyConvexSpace
