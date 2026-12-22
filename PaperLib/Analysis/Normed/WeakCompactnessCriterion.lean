module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Order.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Grothendieck's Weak Compactness Criterion

This module formalizes Grothendieck's weak compactness criterion in real Banach spaces
(Aliprantis–Burkinshaw, *Positive Operators*, Theorem 3.44), together with convex-hull
consequences, positive witnesses on `ℝ`, and a sharpness counterexample on `ℕ →ᵇ ℝ` (`ℓ^∞(ℕ)`).

A norm-bounded subset `A` of a real Banach space `X` has weakly compact closure whenever, for every
`ε > 0`, `A` is contained in `W + ε • Metric.closedBall (0 : X) 1` for some weakly compact subset
`W ⊆ X`. When the approximants `W` can be chosen convex, the convex hull of `A` and its norm
closure are also weakly compact. On `ℝ`, every norm-bounded set satisfies the criterion with
`W = closure A`. Conversely, on `ℕ →ᵇ ℝ`, the sequence of tail indicator functions
`k ↦ if n ≤ k then 1 else 0` is norm-bounded (`‖natTailIndicator n‖ = 1`) and contained in
`{0} + (1 : ℝ) • Metric.closedBall 0 1` where `{0}` is weakly compact, yet its weak closure is
not compact (separated from `0` by any nonprincipal ultrafilter limit functional), showing that the
universal quantifier `∀ ε > 0` cannot be weakened to a single radius `ε = 1`.

## Main declarations

- `Bornology.IsBounded.isCompact_closure_toWeakSpace_of_forall_subset_add_ball`:
  Grothendieck's weak compactness criterion for norm-bounded subsets of a real Banach space.
- `Bornology.IsBounded.isSeqCompact_closure_toWeakSpace_of_forall_subset_add_ball`,
  `Bornology.IsBounded.tendsto_subseq_toWeakSpace_of_forall_subset_add_ball`:
  weak sequential compactness of the weak closure and existence of weakly convergent subsequences.
- `Bornology.IsBounded.isCompact_closure_convexHull_toWeakSpace_of_forall_subset_add_ball`,
  `Bornology.IsBounded.isCompact_toWeakSpace_closure_convexHull_of_forall_subset_add_ball`:
  relative weak compactness of the convex hull and weak compactness of its norm closure when
  approximated by convex weakly compact sets.
- `Bornology.IsBounded.isCompact_closure_toWeakSpace_real`,
  `WeakSpace.isCompact_closure_Ioo_real`: positive separation witnesses on `ℝ`.
- `BoundedContinuousFunction.natTailIndicator`,
  `BoundedContinuousFunction.ultrafilterLimDual`,
  `BoundedContinuousFunction.not_isCompact_closure_toWeakSpace_range_natTailIndicator`:
  sharpness counterexample in `ℕ →ᵇ ℝ` showing `∀ ε > 0` cannot be relaxed to `ε = 1`.

## References

* Eduard Emelyanov, Nazife Erkursun-Ozcan, Svetlana Gorokhova, *Collective order boundedness of
  sets of operators between ordered vector spaces*, arXiv:2410.17030 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set Topology
open scoped Pointwise

/-! ### Grothendieck's Weak Compactness Criterion in Real Banach Spaces -/

section GrothendieckCriterion

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Grothendieck's weak compactness criterion** (Aliprantis–Burkinshaw, *Positive Operators*,
Theorem 3.44): if `A` is a norm-bounded subset of a real Banach space `X` such that for every
`ε > 0` there exists a weakly compact set `W ⊆ X` with `A ⊆ W + ε • Metric.closedBall (0 : X) 1`,
then `A` is relatively weakly compact. -/
theorem Bornology.IsBounded.isCompact_closure_toWeakSpace_of_forall_subset_add_ball
    {A : Set X} (hA : Bornology.IsBounded A)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ W : Set X,
      IsCompact (toWeakSpace ℝ X '' W) ∧ A ⊆ W + ε • Metric.closedBall (0 : X) 1) :
    IsCompact (closure (toWeakSpace ℝ X '' A)) := by
  refine NormedSpace.isCompact_closure_weakSpace_of_isBounded ℝ X (toWeakSpace ℝ X '' A) ?_ ?_
  · simpa only [preimage_image_eq _ (toWeakSpace ℝ X).injective] using hA
  · intro Φ hΦ
    let ι := NormedSpace.inclusionInDoubleDualWeak ℝ X
    let J := NormedSpace.inclusionInDoubleDualLi ℝ (E := X)
    let Φs := WeakDual.toStrongDual Φ
    have hleft (y : X) : WeakDual.toStrongDual (ι (toWeakSpace ℝ X y)) = J y := by
      ext f
      rfl
    -- For every `ε > 0`, approximate `Φ` in the weak-star bidual by `ι (toWeakSpace ℝ X w) + ψ`
    -- with `w ∈ W` and `‖WeakDual.toStrongDual ψ‖ ≤ ε`.
    have happ : ∀ ε : ℝ, 0 < ε → ∃ w : X, ‖J w - Φs‖ ≤ ε := by
      intro ε hε
      obtain ⟨W, hW_comp, hAW⟩ := happrox ε hε
      let K₁ : Set (WeakDual ℝ (StrongDual ℝ X)) := ι '' (toWeakSpace ℝ X '' W)
      let Bε : Set (WeakDual ℝ (StrongDual ℝ X)) :=
        WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) ε
      have hK₁ : IsCompact K₁ := hW_comp.image ι.continuous
      have hBε : IsCompact Bε :=
        WeakDual.isCompact_closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) ε
      have hsum_closed : IsClosed (K₁ + Bε) := (hK₁.add hBε).isClosed
      have hsub : ι '' (toWeakSpace ℝ X '' A) ⊆ K₁ + Bε := by
        rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        obtain ⟨w, hw, y, hy, rfl⟩ := Set.mem_add.mp (hAW ha)
        obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hy
        have hlin : ι (toWeakSpace ℝ X (w + ε • z)) =
            ι (toWeakSpace ℝ X w) + ι (toWeakSpace ℝ X (ε • z)) := by
          rw [map_add, map_add]
        rw [hlin]
        refine Set.add_mem_add ⟨toWeakSpace ℝ X w, ⟨w, hw, rfl⟩, rfl⟩ ?_
        rw [mem_preimage, mem_closedBall_zero_iff, hleft (ε • z), J.norm_map, norm_smul,
          Real.norm_of_nonneg hε.le]
        rw [mem_closedBall_zero_iff] at hz
        nlinarith
      obtain ⟨_, ⟨_, ⟨w, _, rfl⟩, rfl⟩, ψ, hψ, hΦeq⟩ :=
        Set.mem_add.mp (closure_minimal hsub hsum_closed hΦ)
      refine ⟨w, ?_⟩
      have hs_eq : J w + WeakDual.toStrongDual ψ = Φs := by
        have h1 := congrArg WeakDual.toStrongDual hΦeq
        rw [map_add, hleft w] at h1
        exact h1
      have hdiff : J w - Φs = -WeakDual.toStrongDual ψ := by
        rw [← hs_eq]
        abel
      rw [hdiff, norm_neg]
      simpa [Bε, mem_preimage, mem_closedBall_zero_iff] using hψ
    choose w hw using fun n : ℕ ↦ happ (1 / ((n : ℝ) + 1)) (by positivity)
    have hJlim : Tendsto (fun n ↦ J (w n)) atTop (𝓝 Φs) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hw tendsto_one_div_add_atTop_nhds_zero_nat
    have hw_cauchy : CauchySeq w := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hJlim.cauchySeq ε hε
      refine ⟨N, fun m hm k hk ↦ ?_⟩
      rw [← J.isometry.dist_eq (w m) (w k)]
      exact hN m hm k hk
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hw_cauchy
    have hJx : J x = Φs := tendsto_nhds_unique ((J.continuous.tendsto x).comp hx) hJlim
    refine ⟨toWeakSpace ℝ X x, WeakDual.toStrongDual.injective ?_⟩
    exact (hleft x).trans hJx

/-- Under Grothendieck's criterion, the weak closure of `A` is weakly sequentially compact. -/
theorem Bornology.IsBounded.isSeqCompact_closure_toWeakSpace_of_forall_subset_add_ball
    {A : Set X} (hA : Bornology.IsBounded A)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ W : Set X,
      IsCompact (toWeakSpace ℝ X '' W) ∧ A ⊆ W + ε • Metric.closedBall (0 : X) 1) :
    IsSeqCompact (closure (toWeakSpace ℝ X '' A)) := by
  have hcomp := hA.isCompact_closure_toWeakSpace_of_forall_subset_add_ball happrox
  set L : Set X := (toWeakSpace ℝ X).symm '' closure (toWeakSpace ℝ X '' A)
  have hL : toWeakSpace ℝ X '' L = closure (toWeakSpace ℝ X '' A) :=
    (toWeakSpace ℝ X).image_symm_image _
  rw [← hL] at hcomp ⊢
  exact TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcomp

/-- Under Grothendieck's criterion, every sequence in `A` admits a subsequence converging weakly
to an element of `X`. -/
theorem Bornology.IsBounded.tendsto_subseq_toWeakSpace_of_forall_subset_add_ball
    {A : Set X} (hA : Bornology.IsBounded A)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ W : Set X,
      IsCompact (toWeakSpace ℝ X '' W) ∧ A ⊆ W + ε • Metric.closedBall (0 : X) 1)
    {u : ℕ → X} (hu : ∀ n, u n ∈ A) :
    ∃ x : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ X (u (φ n))) atTop (𝓝 (toWeakSpace ℝ X x)) :=
  TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (hA.isCompact_closure_toWeakSpace_of_forall_subset_add_ball happrox) hu

/-- If a norm-bounded subset `A` of a real Banach space `X` can be approximated up to every
`ε > 0` by convex weakly compact sets `W`, then `convexHull ℝ A` is relatively weakly compact. -/
theorem Bornology.IsBounded.isCompact_closure_convexHull_toWeakSpace_of_forall_subset_add_ball
    {A : Set X} (hA : Bornology.IsBounded A)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ W : Set X,
      Convex ℝ W ∧ IsCompact (toWeakSpace ℝ X '' W) ∧ A ⊆ W + ε • Metric.closedBall (0 : X) 1) :
    IsCompact (closure (toWeakSpace ℝ X '' convexHull ℝ A)) := by
  have hconv_bdd : Bornology.IsBounded (convexHull ℝ A) := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hA
    refine isBounded_iff_forall_norm_le.mpr ⟨max R 0, ?_⟩
    have hsub : convexHull ℝ A ⊆ Metric.closedBall (0 : X) (max R 0) :=
      convexHull_min (fun x hx ↦ mem_closedBall_zero_iff.mpr ((hR x hx).trans (le_max_left R 0)))
        (convex_closedBall (0 : X) (max R 0))
    exact fun x hx ↦ mem_closedBall_zero_iff.mp (hsub hx)
  refine hconv_bdd.isCompact_closure_toWeakSpace_of_forall_subset_add_ball fun ε hε ↦ ?_
  obtain ⟨W, hW_conv, hW_comp, hAW⟩ := happrox ε hε
  refine ⟨W, hW_comp, convexHull_min hAW ?_⟩
  exact hW_conv.add ((convex_closedBall (0 : X) 1).smul ε)

/-- Under the convex-approximant form of Grothendieck's criterion, the norm closure of
`convexHull ℝ A` is weakly compact (combining Grothendieck's criterion with Mazur's theorem). -/
theorem Bornology.IsBounded.isCompact_toWeakSpace_closure_convexHull_of_forall_subset_add_ball
    {A : Set X} (hA : Bornology.IsBounded A)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ W : Set X,
      Convex ℝ W ∧ IsCompact (toWeakSpace ℝ X '' W) ∧ A ⊆ W + ε • Metric.closedBall (0 : X) 1) :
    IsCompact (toWeakSpace ℝ X '' closure (convexHull ℝ A)) := by
  rw [(convex_convexHull ℝ A).toWeakSpace_closure ℝ]
  exact hA.isCompact_closure_convexHull_toWeakSpace_of_forall_subset_add_ball happrox

end GrothendieckCriterion

/-! ### Positive Separation Witnesses on `ℝ` -/

section RealWitnesses

/-- Every norm-bounded subset of `ℝ` is relatively weakly compact, verified directly via
Grothendieck's weak compactness criterion with `W = closure A`. -/
theorem Bornology.IsBounded.isCompact_closure_toWeakSpace_real
    {A : Set ℝ} (hA : Bornology.IsBounded A) :
    IsCompact (closure (toWeakSpace ℝ ℝ '' A)) := by
  refine hA.isCompact_closure_toWeakSpace_of_forall_subset_add_ball fun ε _ ↦ ?_
  have hW : IsCompact (toWeakSpace ℝ ℝ '' closure A) :=
    hA.isCompact_closure.image WeakSpace.continuous_toWeakSpace
  refine ⟨closure A, hW, fun x hx ↦ ?_⟩
  refine Set.mem_add.mpr ⟨x, subset_closure hx, 0, ?_, add_zero x⟩
  exact ⟨0, mem_closedBall_self zero_le_one, smul_zero ε⟩

/-- Every open interval `Set.Ioo a b` in `ℝ` is relatively weakly compact. -/
theorem WeakSpace.isCompact_closure_Ioo_real (a b : ℝ) :
    IsCompact (closure (toWeakSpace ℝ ℝ '' Set.Ioo a b)) :=
  (Metric.isBounded_Ioo a b).isCompact_closure_toWeakSpace_real

end RealWitnesses

/-! ### Sharpness Counterexample in `ℕ →ᵇ ℝ` (`ℓ^∞(ℕ)`) -/

namespace BoundedContinuousFunction

/-- The `n`-th tail indicator function `k ↦ if n ≤ k then (1 : ℝ) else 0` in `ℕ →ᵇ ℝ`. -/
noncomputable def natTailIndicator (n : ℕ) : ℕ →ᵇ ℝ :=
  ofNormedAddCommGroupDiscrete (fun k : ℕ ↦ if n ≤ k then (1 : ℝ) else 0) 1 fun k ↦ by
    split_ifs <;> norm_num

/-- Definitional unfolding of `BoundedContinuousFunction.natTailIndicator`. -/
theorem natTailIndicator_def (n : ℕ) :
    natTailIndicator n =
      ofNormedAddCommGroupDiscrete (fun k : ℕ ↦ if n ≤ k then (1 : ℝ) else 0) 1 fun k ↦ by
        split_ifs <;> norm_num := by
  simp [natTailIndicator]

@[simp, grind =]
theorem natTailIndicator_apply (n k : ℕ) :
    natTailIndicator n k = if n ≤ k then 1 else 0 := by
  simp [natTailIndicator]

theorem natTailIndicator_apply_of_le {n k : ℕ} (h : n ≤ k) :
    natTailIndicator n k = 1 := by
  simp [natTailIndicator_apply, h]

theorem natTailIndicator_apply_of_lt {n k : ℕ} (h : k < n) :
    natTailIndicator n k = 0 := by
  simp [natTailIndicator_apply, not_le.mpr h]

@[simp, grind =]
theorem norm_natTailIndicator (n : ℕ) : ‖natTailIndicator n‖ = 1 := by
  refine le_antisymm ((norm_le zero_le_one).mpr fun k ↦ ?_) ?_
  · rw [natTailIndicator_apply]
    split_ifs <;> norm_num
  · calc (1 : ℝ) = ‖natTailIndicator n n‖ := by simp
      _ ≤ ‖natTailIndicator n‖ := (natTailIndicator n).norm_coe_le_norm n

/-- The sequence of tail indicator functions in `ℕ →ᵇ ℝ` is norm-bounded. -/
theorem isBounded_range_natTailIndicator :
    Bornology.IsBounded (Set.range natTailIndicator) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (norm_natTailIndicator n).le

/-- Every tail indicator function lies in `{0} + (1 : ℝ) • Metric.closedBall (0 : ℕ →ᵇ ℝ) 1`. -/
theorem range_natTailIndicator_subset_zero_add_ball :
    Set.range natTailIndicator ⊆
      ({0} : Set (ℕ →ᵇ ℝ)) + (1 : ℝ) • Metric.closedBall (0 : ℕ →ᵇ ℝ) 1 := by
  rintro _ ⟨n, rfl⟩
  refine Set.mem_add.mpr ⟨0, mem_singleton 0, natTailIndicator n, ?_, zero_add _⟩
  refine ⟨natTailIndicator n, ?_, one_smul ℝ _⟩
  rw [mem_closedBall_zero_iff]
  exact (norm_natTailIndicator n).le

/-- The singleton `{0} : Set (ℕ →ᵇ ℝ)` is weakly compact. -/
theorem isCompact_toWeakSpace_singleton_zero :
    IsCompact (toWeakSpace ℝ (ℕ →ᵇ ℝ) '' ({0} : Set (ℕ →ᵇ ℝ))) := by
  rw [Set.image_singleton]
  exact isCompact_singleton

/-- Every bounded real sequence `f : ℕ →ᵇ ℝ` converges along any ultrafilter `𝒰 : Ultrafilter ℕ`
to `limUnder 𝒰 f`. -/
theorem tendsto_ultrafilter_limUnder (𝒰 : Ultrafilter ℕ) (f : ℕ →ᵇ ℝ) :
    Tendsto f (𝒰 : Filter ℕ) (𝓝 (limUnder (𝒰 : Filter ℕ) f)) := by
  have hcomp : IsCompact (Set.Icc (-‖f‖) ‖f‖) := isCompact_Icc
  let 𝒱 : Ultrafilter ℝ := Ultrafilter.map (⇑f) 𝒰
  have hmem : Set.Icc (-‖f‖) ‖f‖ ∈ (𝒱 : Filter ℝ) := by
    rw [Ultrafilter.coe_map, Filter.mem_map]
    exact Eventually.of_forall fun k ↦
      abs_le.mp (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm k)
  obtain ⟨x, -, hx⟩ :=
    hcomp.ultrafilter_le_nhds 𝒱 (Filter.le_principal_iff.mpr hmem)
  have hlim : Tendsto f (𝒰 : Filter ℕ) (𝓝 x) := by
    simpa [𝒱, Ultrafilter.coe_map, Filter.Tendsto] using hx
  exact (Filter.Tendsto.limUnder_eq hlim).symm ▸ hlim

/-- The ultrafilter limit functional `f ↦ limUnder 𝒰 f` on `ℕ →ᵇ ℝ` as a continuous linear
functional in `StrongDual ℝ (ℕ →ᵇ ℝ)`. -/
noncomputable def ultrafilterLimDual (𝒰 : Ultrafilter ℕ) : StrongDual ℝ (ℕ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ limUnder (𝒰 : Filter ℕ) f
      map_add' := fun f g ↦ tendsto_nhds_unique (tendsto_ultrafilter_limUnder 𝒰 (f + g))
        ((tendsto_ultrafilter_limUnder 𝒰 f).add (tendsto_ultrafilter_limUnder 𝒰 g))
      map_smul' := fun c f ↦ tendsto_nhds_unique (tendsto_ultrafilter_limUnder 𝒰 (c • f))
        ((tendsto_ultrafilter_limUnder 𝒰 f).const_smul c) }
    1
    fun f ↦ by
      rw [one_mul]
      exact le_of_tendsto' (tendsto_ultrafilter_limUnder 𝒰 f).norm fun k ↦ f.norm_coe_le_norm k

@[simp, grind =]
theorem ultrafilterLimDual_apply (𝒰 : Ultrafilter ℕ) (f : ℕ →ᵇ ℝ) :
    ultrafilterLimDual 𝒰 f = limUnder (𝒰 : Filter ℕ) f := by
  simp [ultrafilterLimDual]

theorem norm_ultrafilterLimDual_le (𝒰 : Ultrafilter ℕ) :
    ‖ultrafilterLimDual 𝒰‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Along any nonprincipal ultrafilter `(𝒰 : Filter ℕ) ≤ atTop`, the ultrafilter functional
evaluates to `1` on every tail indicator function `natTailIndicator n`. -/
theorem ultrafilterLimDual_natTailIndicator {𝒰 : Ultrafilter ℕ}
    (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (n : ℕ) :
    ultrafilterLimDual 𝒰 (natTailIndicator n) = 1 := by
  refine tendsto_nhds_unique (tendsto_ultrafilter_limUnder 𝒰 (natTailIndicator n)) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h𝒰 (eventually_ge_atTop n)] with k hk
  exact (natTailIndicator_apply_of_le hk).symm

/-- **Sharpness of Grothendieck's criterion**: in `ℕ →ᵇ ℝ`, the norm-bounded set
`Set.range natTailIndicator` satisfies `Set.range natTailIndicator ⊆ {0} + (1 : ℝ) • closedBall 0 1`
with `{0}` weakly compact, yet its weak closure is not compact. Thus the `∀ ε > 0` quantifier in
Grothendieck's criterion cannot be relaxed to a single radius `ε = 1`. -/
theorem not_isCompact_closure_toWeakSpace_range_natTailIndicator :
    ¬ IsCompact (closure (toWeakSpace ℝ (ℕ →ᵇ ℝ) '' Set.range natTailIndicator)) := by
  intro hcomp
  obtain ⟨x, φ, hφ, hlim⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  -- Step 1: pointwise evaluation forces `x = 0`.
  have hx0 : x = 0 := by
    ext k
    let evalk : StrongDual ℝ (ℕ →ᵇ ℝ) :=
      LinearMap.mkContinuous
        { toFun := fun f ↦ f k
          map_add' := fun f g ↦ rfl
          map_smul' := fun c f ↦ rfl }
        1
        fun f ↦ by simpa using f.norm_coe_le_norm k
    have hweak_k : Tendsto (fun n ↦ natTailIndicator (φ n) k) atTop (𝓝 (x k)) :=
      ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ (ℕ →ᵇ ℝ)) evalk).tendsto
        (toWeakSpace ℝ (ℕ →ᵇ ℝ) x)).comp hlim
    have hzero_k : Tendsto (fun n ↦ natTailIndicator (φ n) k) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop k] with n hn
      exact (natTailIndicator_apply_of_lt (lt_of_lt_of_le hn (hφ.id_le n))).symm
    exact tendsto_nhds_unique hweak_k hzero_k
  -- Step 2: any nonprincipal ultrafilter functional separates the subsequence from `0`.
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let L := ultrafilterLimDual 𝒰
  have hweak_L : Tendsto (fun n ↦ L (natTailIndicator (φ n))) atTop (𝓝 (L x)) :=
    ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ (ℕ →ᵇ ℝ)) L).tendsto
      (toWeakSpace ℝ (ℕ →ᵇ ℝ) x)).comp hlim
  have hL_const : Tendsto (fun n ↦ L (natTailIndicator (φ n))) atTop (𝓝 1) := by
    simp_rw [L, ultrafilterLimDual_natTailIndicator h𝒰]
    exact tendsto_const_nhds
  have h10 : (1 : ℝ) = 0 := by
    have hLx : L x = 0 := by simp [hx0]
    rw [hLx] at hweak_L
    exact tendsto_nhds_unique hL_const hweak_L
  norm_num at h10

end BoundedContinuousFunction
