module

public import PaperLib.Dynamics.OrbitEquivalence.ClopenCastle
public import PaperLib.Dynamics.OrbitEquivalence.FullGroup
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Dynamical Comparison and Coinvariant Dimension Groups

We formalize the bridge from topological full groups to dynamical subequivalence, Kerr's dynamical
comparison theorem for continuous actions satisfying exact clopen almost finiteness (establishing
both existence of invariant Borel probability measures and full-group involutions witnessing
dynamical subequivalence from strict measure inequalities), the coinvariant dimension group
`K⁰(X, φ) = LocallyConstant X ℤ ⧸ coboundarySubgroup X` of a continuous `ℤ`-action, and the
Giordano–Putnam–Skau characterization of strict positivity on invariant Borel probability measures
in `K⁰(X, φ)` for minimal `ℤ`-actions on infinite compact metrizable zero-dimensional Borel spaces.

## Main declarations

- `MulAction.DynamicallySubequiv.of_mem_topologicalFullGroup`: if `g ∈ topologicalFullGroup G X`
  maps a clopen set `A` into a clopen set `B` on a compact space, then `DynamicallySubequiv G A B`.
- `MulAction.exists_isProbabilityMeasure_smulInvariantMeasure`: every continuous action of a group
  `G` satisfying exact clopen almost finiteness on a nonempty compact metrizable Borel space admits
  a `G`-invariant Borel probability measure.
- `MulAction.exists_involution_mem_topologicalFullGroup_of_measure_lt`: Kerr's dynamical comparison
  via involutions in `topologicalFullGroup G X` whenever `μ A < μ B` for all `G`-invariant Borel
  probability measures `μ`.
- `MulAction.dynamicallySubequiv_of_measure_lt`: Kerr's dynamical comparison `DynamicallySubequiv`
  conclusion under strict inequality on all `G`-invariant Borel probability measures.
- `MulAction.coboundaryHom`: integer coboundary homomorphism `h ↦ h - h ∘ φ⁻¹` on
  `LocallyConstant X ℤ`.
- `MulAction.coboundarySubgroup`: range of `MulAction.coboundaryHom` in `LocallyConstant X ℤ`.
- `MulAction.CoinvariantGroup`: quotient abelian group `LocallyConstant X ℤ ⧸ coboundarySubgroup X`.
- `MulAction.coinvariantMk`: canonical quotient homomorphism
  `LocallyConstant X ℤ →+ CoinvariantGroup X`.
- `MulAction.clopenClass`: class `[1_A] ∈ CoinvariantGroup X` of a clopen subset `A : Clopens X`.
- `MulAction.measure_lt_forall_iff_exists_clopenClass_sub_eq`: Giordano–Putnam–Skau strict
  positivity characterization in `CoinvariantGroup X` for minimal `ℤ`-actions on infinite compact
  metrizable zero-dimensional Borel spaces.
-/

public section

open BoundedContinuousFunction Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology symmDiff

namespace MulAction

/-! ### Topological full group to dynamical subequivalence bridge -/

section SubequivBridge

variable {G X : Type*} [Group G] [TopologicalSpace X] [CompactSpace X] [MulAction G X]

/-- On a compact space, if `g ∈ topologicalFullGroup G X` maps a clopen set `A` into a clopen set
`B`, then `A` is dynamically subequivalent to `B` via the clopen cocycle fibers of `g`. -/
theorem DynamicallySubequiv.of_mem_topologicalFullGroup {A B : Clopens X} {g : X ≃ₜ X}
    (hg : g ∈ topologicalFullGroup G X) (hAB : g '' (A : Set X) ⊆ (B : Set X)) :
    DynamicallySubequiv G A B := by
  obtain ⟨c, hc⟩ := mem_topologicalFullGroup_iff.mp hg
  let F : Finset G := c.range_finite.toFinset
  let e : Fin F.card ≃ {γ // γ ∈ F} := F.equivFin.symm
  let elem : Fin F.card → G := fun i ↦ (e i).val
  let piece : Fin F.card → Clopens X := fun i ↦ A ⊓ c.fiberClopens (elem i)
  have hpiece_coe (i : Fin F.card) :
      (piece i : Set X) = (A : Set X) ∩ (c.fiberClopens (elem i) : Set X) := rfl
  have himg_eq (i : Fin F.card) : elem i • (piece i : Set X) = g '' (piece i : Set X) := by
    ext y
    simp only [mem_smul_set, mem_image, hpiece_coe, mem_inter_iff]
    refine ⟨fun ⟨x, ⟨hxA, hxc⟩, hxy⟩ ↦ ⟨x, ⟨hxA, hxc⟩, ?_⟩,
      fun ⟨x, ⟨hxA, hxc⟩, hxy⟩ ↦ ⟨x, ⟨hxA, hxc⟩, ?_⟩⟩
    · rwa [hc.apply_of_mem_fiberClopens hxc]
    · rwa [hc.apply_of_mem_fiberClopens hxc] at hxy
  have hdisj : Pairwise fun i j ↦ Disjoint (piece i : Set X) (piece j : Set X) := fun i j hij ↦ by
    have hne : elem i ≠ elem j := fun h ↦ hij (e.injective (Subtype.ext h))
    dsimp only
    rw [hpiece_coe, hpiece_coe]
    exact Disjoint.mono inter_subset_right inter_subset_right
      (c.pairwiseDisjoint_coe_fiberClopens (mem_univ _) (mem_univ _) hne)
  rw [dynamicallySubequiv_iff]
  refine ⟨F.card, piece, elem, hdisj, ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · ext x
    simp only [mem_iUnion, hpiece_coe, mem_inter_iff]
    refine ⟨fun ⟨_, hxA, _⟩ ↦ hxA, fun hxA ↦ ?_⟩
    refine ⟨e.symm ⟨c x, c.range_finite.mem_toFinset.mpr ⟨x, rfl⟩⟩, hxA, ?_⟩
    simp only [elem, Equiv.apply_symm_apply, SetLike.mem_coe, LocallyConstant.mem_fiberClopens]
  · dsimp only
    rw [himg_eq, himg_eq]
    exact disjoint_image_of_injective g.injective (hdisj hij)
  · rw [himg_eq]
    exact (image_mono inter_subset_left).trans hAB

end SubequivBridge

/-! ### Kerr's dynamical comparison theorem -/

section DynamicalComparisonHelpers

private lemma abs_sum_smul_sub_sum_le {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (g : G) (h : G → ℝ) {M : ℝ} (hM : ∀ t, |h t| ≤ M) :
    |(∑ s ∈ S, h (g * s)) - ∑ s ∈ S, h s| ≤ (((g • S) ∆ S).card : ℝ) * M := by
  have hsmul_sum : ∑ s ∈ S, h (g * s) = ∑ t ∈ g • S, h t := by
    rw [Finset.smul_finset_def, Finset.sum_image]
    · rfl
    · exact fun _ _ _ _ hab ↦ mul_left_cancel hab
  rw [hsmul_sum]
  let A : Finset G := g • S
  have hA : ∑ t ∈ A, h t = (∑ t ∈ A \ S, h t) + ∑ t ∈ A ∩ S, h t := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A S), Finset.sdiff_union_inter]
  have hS : ∑ t ∈ S, h t = (∑ t ∈ S \ A, h t) + ∑ t ∈ A ∩ S, h t := by
    have hdisj : Disjoint (S \ A) (A ∩ S) := Finset.inter_comm S A ▸ Finset.disjoint_sdiff_inter S A
    have hunion : (S \ A) ∪ (A ∩ S) = S := Finset.inter_comm S A ▸ Finset.sdiff_union_inter S A
    rw [← Finset.sum_union hdisj, hunion]
  have hdisj_sd : Disjoint (A \ S) (S \ A) :=
    Finset.disjoint_left.mpr fun _ ht1 ht2 ↦
      (Finset.mem_sdiff.mp ht2).2 (Finset.mem_sdiff.mp ht1).1
  calc
    |(∑ t ∈ A, h t) - ∑ t ∈ S, h t|
        = |(∑ t ∈ A \ S, h t) - ∑ t ∈ S \ A, h t| := by rw [hA, hS, add_sub_add_right_eq_sub]
    _ ≤ |∑ t ∈ A \ S, h t| + |∑ t ∈ S \ A, h t| := abs_sub _ _
    _ ≤ (∑ t ∈ A \ S, |h t|) + ∑ t ∈ S \ A, |h t| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ t ∈ A ∆ S, |h t| := by rw [Finset.symmDiff_def, Finset.sum_union hdisj_sd]
    _ ≤ ∑ _t ∈ A ∆ S, M := Finset.sum_le_sum fun t _ ↦ hM t
    _ = ((A ∆ S).card : ℝ) * M := by simp [nsmul_eq_mul]

private noncomputable def empiricalProbMeasure {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] (S : Finset G) (hS : S.Nonempty) (x : X) : ProbabilityMeasure X :=
  ⟨(S.card : ℝ≥0∞)⁻¹ • ∑ s ∈ S, Measure.dirac (s • x),
    ⟨by
      classical
      have hsum : ∀ T : Finset G, (∑ s ∈ T, Measure.dirac (s • x)) univ = T.card := fun T ↦ by
        induction T using Finset.induction_on with
        | empty => simp
        | insert a t hat ih =>
          rw [Finset.sum_insert hat, FunLike.coe_add, Pi.add_apply,
            Measure.dirac_apply_of_mem (mem_univ _), ih,
            Finset.card_insert_of_notMem hat, Nat.cast_add, Nat.cast_one, add_comm]
      rw [smul_apply, hsum S, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hS.card_ne_zero)
        (ENNReal.natCast_ne_top _)⟩⟩

private lemma integral_empiricalProbMeasure {G X : Type*} [Group G] [TopologicalSpace X]
    [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    (S : Finset G) (hS : S.Nonempty) (x : X) (f : X → ℝ) :
    ∫ z, f z ∂(empiricalProbMeasure S hS x : Measure X) =
      (S.card : ℝ)⁻¹ * ∑ s ∈ S, f (s • x) := by
  have : T2Space X := TopologicalSpace.t2Space_of_metrizableSpace
  change ∫ z, f z ∂((S.card : ℝ≥0∞)⁻¹ • ∑ s ∈ S, Measure.dirac (s • x)) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ integral_dirac f (s • x)

private lemma exists_smulInvariant_clusterPt_empiricalProbMeasure {G X : Type*} [Group G]
    [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X]
    (S : Finset G × ℕ → Finset G) (hS : ∀ i, (S i).Nonempty)
    (hFoelner : ∀ i, IsFoelnerShape i.1 (1 / ((i.2 : ℝ) + 1)) (S i))
    (x : Finset G × ℕ → X) :
    ∃ (𝒰 : Ultrafilter (Finset G × ℕ)) (μ : ProbabilityMeasure X),
      (𝒰 : Filter (Finset G × ℕ)) ≤ atTop ∧
      Tendsto (fun i ↦ empiricalProbMeasure (S i) (hS i) (x i)) 𝒰 (𝓝 μ) ∧
      SMulInvariantMeasure G X (μ : Measure X) := by
  classical
  let ν : Finset G × ℕ → ProbabilityMeasure X := fun i ↦ empiricalProbMeasure (S i) (hS i) (x i)
  let 𝒰 : Ultrafilter (Finset G × ℕ) := Ultrafilter.of atTop
  have h𝒰_le : (𝒰 : Filter (Finset G × ℕ)) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨μ, -, hν_tendsto⟩ :=
    isCompact_univ.ultrafilter_le_nhds (𝒰.map ν) (le_principal_iff.mpr univ_mem)
  have hmap_eq : ∀ g : G, μ.map (g • ·) = μ := fun g ↦ by
    have hcont_g : Continuous (fun z : X ↦ g • z) := continuous_const_smul g
    have hlim1 : Tendsto (fun i ↦ (ν i).map (g • ·)) 𝒰 (𝓝 (μ.map (g • ·))) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ν μ hν_tendsto hcont_g
    have hlim2 : Tendsto (fun i ↦ (ν i).map (g • ·)) 𝒰 (𝓝 μ) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro f
      have hf_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_tendsto) f
      let diff : Finset G × ℕ → ℝ := fun i ↦
        (∫ z, f z ∂((ν i).map (g • ·) : Measure X)) - ∫ z, f z ∂(ν i : Measure X)
      have hdiff_atTop : Tendsto diff atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (‖f‖ / ε)
        filter_upwards [mem_atTop (({g} : Finset G), N)] with i hi
        have hgK : g ∈ i.1 := Finset.singleton_subset_iff.mp hi.1
        have hNi : (N : ℝ) ≤ (i.2 : ℝ) := Nat.cast_le.mpr hi.2
        have hpos_i : (0 : ℝ) < (i.2 : ℝ) + 1 := by positivity
        have hpos_N : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hcard_pos : (0 : ℝ) < ((S i).card : ℝ) := Nat.cast_pos.mpr (hS i).card_pos
        have hmap_int : ∫ z, f z ∂((ν i).map (g • ·) : Measure X) =
            ∫ z, f (g • z) ∂(ν i : Measure X) :=
          integral_map hcont_g.aemeasurable f.continuous.aestronglyMeasurable
        have hdiff_eq : diff i = ((S i).card : ℝ)⁻¹ *
            ((∑ s ∈ S i, f ((g * s) • x i)) - ∑ s ∈ S i, f (s • x i)) := by
          simp only [diff, hmap_int, ν, integral_empiricalProbMeasure, mul_smul, mul_sub]
        have hsd_lt := (isFoelnerShape_iff_card_symmDiff.mp (hFoelner i)) g hgK
        have habs_sum := abs_sum_smul_sub_sum_le (S i) g (fun t ↦ f (t • x i))
          fun t ↦ f.norm_coe_le_norm (t • x i)
        have habs_diff : |diff i| ≤ ‖f‖ / ((i.2 : ℝ) + 1) := by
          rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
          calc
            ((S i).card : ℝ)⁻¹ * |(∑ s ∈ S i, f ((g * s) • x i)) - ∑ s ∈ S i, f (s • x i)|
                ≤ ((S i).card : ℝ)⁻¹ * ((((g • S i) ∆ S i).card : ℝ) * ‖f‖) :=
                mul_le_mul_of_nonneg_left habs_sum (inv_nonneg.mpr hcard_pos.le)
            _ ≤ ((S i).card : ℝ)⁻¹ * (((1 / ((i.2 : ℝ) + 1)) * ((S i).card : ℝ)) * ‖f‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hsd_lt.le (norm_nonneg f))
                  (inv_nonneg.mpr hcard_pos.le)
            _ = ‖f‖ / ((i.2 : ℝ) + 1) := by field_simp [hcard_pos.ne', hpos_i.ne']
        rw [Real.dist_eq, sub_zero]
        have hle_N : ‖f‖ / ((i.2 : ℝ) + 1) ≤ ‖f‖ / ((N : ℝ) + 1) :=
          div_le_div_of_nonneg_left (norm_nonneg f) hpos_N (by linarith)
        have hlt_ε : ‖f‖ / ((N : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ hpos_N]
          have h1 : ‖f‖ < ε * (N : ℝ) := mul_comm (N : ℝ) ε ▸ (div_lt_iff₀ hε).mp hN
          linarith
        exact (habs_diff.trans hle_N).trans_lt hlt_ε
      simpa only [diff, sub_add_cancel, zero_add] using (hdiff_atTop.mono_left h𝒰_le).add hf_lim
    exact tendsto_nhds_unique hlim1 hlim2
  refine ⟨𝒰, μ, h𝒰_le, hν_tendsto, ⟨fun g A hA ↦ ?_⟩⟩
  have h1 : ((μ.map (g • ·) : ProbabilityMeasure X) : Measure X) A = (μ : Measure X) A :=
    congrArg (fun ν : ProbabilityMeasure X ↦ (ν : Measure X) A) (hmap_eq g)
  rwa [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (continuous_const_smul g).measurable hA] at h1

private noncomputable def hitProfileLC {G X : Type*} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (U : Clopens X) (S : Finset G) : LocallyConstant X (Finset G) where
  toFun x := @Finset.filter G (fun s ↦ s • x ∈ (U : Set X)) (Classical.decPred _) S
  isLocallyConstant := by
    classical
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x₀
    let V : G → Set X := fun s ↦
      if s • x₀ ∈ (U : Set X) then (s • ·) ⁻¹' (U : Set X) else ((s • ·) ⁻¹' (U : Set X))ᶜ
    have hV_open : ∀ s ∈ S, IsOpen (V s) := fun s _ ↦ by
      dsimp only [V]
      split_ifs
      · exact U.isOpen.preimage (continuous_const_smul s)
      · exact (U.isClosed.preimage (continuous_const_smul s)).isOpen_compl
    have hx₀_V : x₀ ∈ ⋂ s ∈ S, V s := mem_iInter₂.mpr fun s _ ↦ by
      dsimp only [V]; split_ifs with h <;> exact h
    refine Filter.mem_of_superset ((isOpen_biInter_finset hV_open).mem_nhds hx₀_V) fun x hx ↦ ?_
    ext s
    simp only [Finset.mem_filter]
    refine and_congr_right fun hsS ↦ ?_
    have hxs := mem_iInter₂.mp hx s hsS
    dsimp only [V] at hxs
    split_ifs at hxs with hs₀
    · exact iff_of_true hxs hs₀
    · exact iff_of_false hxs hs₀

private lemma mem_hitProfileLC_iff {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {U : Clopens X} {S : Finset G} {x : X} {s : G} :
    s ∈ hitProfileLC U S x ↔ s ∈ S ∧ s • x ∈ (U : Set X) :=
  @Finset.mem_filter G (fun r ↦ r • x ∈ (U : Set X)) (Classical.decPred _) S s

private lemma hitProfileLC_subset {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (U : Clopens X) (S : Finset G) (x : X) :
    hitProfileLC U S x ⊆ S := fun _ hs ↦ (mem_hitProfileLC_iff.mp hs).1

private noncomputable def clopenIndicatorBCF {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (U : Clopens X) : X →ᵇ ℝ :=
  mkOfCompact ⟨(U : Set X).indicator 1, U.isClopen.continuous_indicator continuous_const⟩

private lemma integral_clopenIndicatorBCF {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (U : Clopens X) (μ : Measure X) :
    ∫ z, clopenIndicatorBCF U z ∂μ = μ.real (U : Set X) :=
  integral_indicator_one U.isOpen.measurableSet

private lemma exists_clopenCastle_card_lt_of_measure_lt {G X : Type*} [Group G]
    [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [IsAlmostFinite G X] {A B : Clopens X}
    (hμ : ∀ (μ : Measure X), IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
      μ (A : Set X) < μ (B : Set X)) :
    ∃ C : ClopenCastle G X, ∀ (j : Fin C.numTowers) (x : X), x ∈ (C.tower j).base →
      (hitProfileLC A (C.tower j).shape x).card <
        (hitProfileLC B (C.tower j).shape x).card := by
  have hC_exists : ∀ i : Finset G × ℕ,
      ∃ C : ClopenCastle G X, ∀ j, IsFoelnerShape i.1 (1 / ((i.2 : ℝ) + 1)) (C.tower j).shape :=
    fun i ↦ IsAlmostFinite.exists_clopenCastle i.1 (by positivity)
  choose C hC using hC_exists
  by_contra hnot
  push Not at hnot
  choose j y _hy_base hy_card using fun i ↦ hnot (C i)
  obtain ⟨𝒰, μ, -, hν_lim, hinv⟩ := exists_smulInvariant_clusterPt_empiricalProbMeasure
    (fun i ↦ ((C i).tower (j i)).shape) (fun i ↦ (C i).nonempty_shape (j i))
    (fun i ↦ hC i (j i)) y
  have hint_filter (U : Clopens X) (i : Finset G × ℕ) :
      ∫ z, clopenIndicatorBCF U z ∂(empiricalProbMeasure (((C i).tower (j i)).shape)
          ((C i).nonempty_shape (j i)) (y i) : Measure X) =
        ((((C i).tower (j i)).shape).card : ℝ)⁻¹ *
          ((hitProfileLC U ((C i).tower (j i)).shape (y i)).card : ℝ) := by
    rw [integral_empiricalProbMeasure]
    congr 1
    simp only [clopenIndicatorBCF, mkOfCompact_apply, ContinuousMap.coe_mk, hitProfileLC,
      LocallyConstant.coe_mk]
    let _ : DecidablePred (fun s : G ↦ s • y i ∈ (U : Set X)) := Classical.decPred _
    have hsum : ∑ s ∈ ((C i).tower (j i)).shape, (U : Set X).indicator (1 : X → ℝ) (s • y i) =
        ∑ s ∈ ((C i).tower (j i)).shape, if s • y i ∈ (U : Set X) then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun s _ ↦ by by_cases hs : s • y i ∈ (U : Set X) <;> simp [hs]
    rw [hsum, Finset.sum_boole]
  have hle_i : ∀ i : Finset G × ℕ,
      ∫ z, clopenIndicatorBCF B z ∂(empiricalProbMeasure (((C i).tower (j i)).shape)
          ((C i).nonempty_shape (j i)) (y i) : Measure X) ≤
        ∫ z, clopenIndicatorBCF A z ∂(empiricalProbMeasure (((C i).tower (j i)).shape)
          ((C i).nonempty_shape (j i)) (y i) : Measure X) := fun i ↦ by
    rw [hint_filter B i, hint_filter A i]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hy_card i)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_lim
  have hle_lim := le_of_tendsto_of_tendsto' (hlim (clopenIndicatorBCF B))
    (hlim (clopenIndicatorBCF A)) hle_i
  rw [integral_clopenIndicatorBCF, integral_clopenIndicatorBCF] at hle_lim
  have hlt_real : (μ : Measure X).real (A : Set X) < (μ : Measure X).real (B : Set X) :=
    ENNReal.toReal_strict_mono (measure_ne_top (μ : Measure X) _) (hμ (μ : Measure X) μ.prop hinv)
  linarith

private noncomputable def sdiffInjection {G : Type*} [DecidableEq G] {P Q : Finset G}
    (hlt : P.card < Q.card) : ↥(P \ Q) ↪ ↥(Q \ P) :=
  have hcard_le : Fintype.card ↥(P \ Q) ≤ Fintype.card ↥(Q \ P) := by
    have h1 := Finset.card_sdiff_add_card_inter P Q
    have h2 := Finset.card_sdiff_add_card_inter Q P
    rw [Finset.inter_comm Q P] at h2
    rw [Fintype.card_coe, Fintype.card_coe]
    omega
  ((Fintype.equivFin ↥(P \ Q)).toEmbedding.trans (Fin.castLEEmb hcard_le)).trans
    (Fintype.equivFin ↥(Q \ P)).symm.toEmbedding

private noncomputable def swapInvolution {G : Type*} [DecidableEq G] (S P Q : Finset G)
    (g : G) : G :=
  if h : P ⊆ S ∧ Q ⊆ S ∧ P.card < Q.card then
    if ha : g ∈ P \ Q then
      (sdiffInjection h.2.2 ⟨g, ha⟩).val
    else if hb : ∃ a : ↥(P \ Q), (sdiffInjection h.2.2 a).val = g then
      (Classical.choose hb).val
    else
      g
  else
    g

private lemma swapInvolution_involutive {G : Type*} [DecidableEq G] (S P Q : Finset G) :
    Function.Involutive (swapInvolution S P Q) := by
  intro g
  by_cases h : P ⊆ S ∧ Q ⊆ S ∧ P.card < Q.card
  · by_cases ha : g ∈ P \ Q
    · have h1 : swapInvolution S P Q g = (sdiffInjection h.2.2 ⟨g, ha⟩).val := by
        simp only [swapInvolution, h, and_self, ha, dite_true]
      let y := (sdiffInjection h.2.2 ⟨g, ha⟩).val
      have hy_not : y ∉ P \ Q := fun hm ↦
        (Finset.mem_sdiff.mp (sdiffInjection h.2.2 ⟨g, ha⟩).property).2 (Finset.mem_sdiff.mp hm).1
      have hb : ∃ a : ↥(P \ Q), (sdiffInjection h.2.2 a).val = y := ⟨⟨g, ha⟩, rfl⟩
      have h2 : swapInvolution S P Q y = (Classical.choose hb).val := by
        simp only [swapInvolution, h, and_self, hy_not, hb, dite_true, dite_false]
      rw [h1, h2]
      exact congrArg Subtype.val
        ((sdiffInjection h.2.2).injective (Subtype.ext (Classical.choose_spec hb)))
    · by_cases hb : ∃ a : ↥(P \ Q), (sdiffInjection h.2.2 a).val = g
      · have h1 : swapInvolution S P Q g = (Classical.choose hb).val := by
          simp only [swapInvolution, h, and_self, ha, hb, dite_true, dite_false]
        let a₀ := Classical.choose hb
        have h2 : swapInvolution S P Q a₀.val =
            (sdiffInjection h.2.2 ⟨a₀.val, a₀.property⟩).val := by
          simp only [swapInvolution, h, and_self, a₀.property, dite_true]
        rw [h1, h2]
        exact Classical.choose_spec hb
      · have h1 : swapInvolution S P Q g = g := by
          simp only [swapInvolution, h, and_self, ha, hb, dite_true, dite_false]
        rw [h1, h1]
  · simp only [swapInvolution, h, dite_false]

private lemma swapInvolution_mem_of_mem {G : Type*} [DecidableEq G] (S P Q : Finset G) {s : G}
    (hs : s ∈ S) : swapInvolution S P Q s ∈ S := by
  dsimp only [swapInvolution]
  split_ifs with h ha hb
  · exact h.2.1 (Finset.sdiff_subset (sdiffInjection h.2.2 ⟨s, ha⟩).property)
  · exact h.1 (Finset.sdiff_subset (Classical.choose hb).property)
  · exact hs
  · exact hs

private lemma swapInvolution_mem_right_of_card_lt {G : Type*} [DecidableEq G]
    {S P Q : Finset G} (hPS : P ⊆ S) (hQS : Q ⊆ S) (hlt : P.card < Q.card)
    {s : G} (hs : s ∈ P) : swapInvolution S P Q s ∈ Q := by
  dsimp only [swapInvolution]
  split_ifs with h ha hb
  · exact Finset.sdiff_subset (sdiffInjection h.2.2 ⟨s, ha⟩).property
  · obtain ⟨a, ha_eq⟩ := hb
    exact absurd hs (Finset.mem_sdiff.mp (ha_eq ▸ (sdiffInjection h.2.2 a).property)).2
  · by_contra hsQ
    exact ha (Finset.mem_sdiff.mpr ⟨hs, hsQ⟩)
  · exact absurd ⟨hPS, hQS, hlt⟩ h

private lemma sigma_shape_ext {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (C : ClopenCastle G X) {j₁ j₂ : Fin C.numTowers}
    {s₁ : (C.tower j₁).shape} {s₂ : (C.tower j₂).shape} (hj : j₁ = j₂) (hs : s₁.val = s₂.val) :
    (⟨j₁, s₁⟩ : Σ j : Fin C.numTowers, (C.tower j).shape) = ⟨j₂, s₂⟩ := by
  subst hj
  exact congrArg (Sigma.mk j₁) (Subtype.ext hs)

private noncomputable def castleCoord {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (C : ClopenCastle G X) :
    LocallyConstant X (Σ j : Fin C.numTowers, (C.tower j).shape) where
  toFun z :=
    let hs := (C.exists_mem_tower z).choose_spec
    ⟨(C.exists_mem_tower z).choose, ⟨hs.choose, hs.choose_spec.1⟩⟩
  isLocallyConstant := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z₀
    let j₀ := (C.exists_mem_tower z₀).choose
    have hs₀ := (C.exists_mem_tower z₀).choose_spec
    let s₀ := hs₀.choose
    have hs₀_mem : s₀ ∈ (C.tower j₀).shape := hs₀.choose_spec.1
    obtain ⟨x₀, hx₀, hz₀_eq⟩ := hs₀.choose_spec.2
    have hz₀_lvl : z₀ ∈ ((C.tower j₀).level s₀ : Set X) := by
      rw [ClopenTower.coe_level]; exact ⟨x₀, hx₀, hz₀_eq.symm⟩
    refine Filter.mem_of_superset (((C.tower j₀).level s₀).isOpen.mem_nhds hz₀_lvl) ?_
    intro z hz
    rw [ClopenTower.coe_level] at hz
    rcases hz with ⟨x, hx, rfl⟩
    let j := (C.exists_mem_tower (s₀ • x)).choose
    have hs := (C.exists_mem_tower (s₀ • x)).choose_spec
    obtain ⟨x', hx', heq⟩ := hs.choose_spec.2
    obtain ⟨hj_eq, hs_eq, -⟩ := C.eq_of_smul_eq hs.choose_spec.1 hx' hs₀_mem hx heq.symm
    exact sigma_shape_ext C hj_eq hs_eq

private lemma castleCoord_smul_of_mem_base {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (C : ClopenCastle G X)
    {j : Fin C.numTowers} {s : G} (hs : s ∈ (C.tower j).shape) {x : X}
    (hx : x ∈ (C.tower j).base) :
    castleCoord C (s • x) = ⟨j, ⟨s, hs⟩⟩ := by
  have hs' := (C.exists_mem_tower (s • x)).choose_spec
  obtain ⟨x', hx', heq⟩ := hs'.choose_spec.2
  obtain ⟨hj_eq, hs_eq, -⟩ := C.eq_of_smul_eq hs'.choose_spec.1 hx' hs hx heq.symm
  exact sigma_shape_ext C hj_eq hs_eq

private lemma inv_smul_mem_base_castleCoord {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (C : ClopenCastle G X) (z : X) :
    (castleCoord C z).2.val⁻¹ • z ∈ (C.tower (castleCoord C z).1).base := by
  have hs := (C.exists_mem_tower z).choose_spec
  obtain ⟨x, hx, hz_eq⟩ := hs.choose_spec.2
  have hx_eq : hs.choose⁻¹ • z = x := inv_smul_eq_iff.mpr hz_eq
  change hs.choose⁻¹ • z ∈ (C.tower (C.exists_mem_tower z).choose).base
  rwa [hx_eq]

end DynamicalComparisonHelpers

section DynamicalComparison

/-- **Kerr's Dynamical Comparison Theorem (Part i)**: every continuous action of a group `G`
satisfying exact clopen almost finiteness on a nonempty compact metrizable Borel space `X` admits
a `G`-invariant Borel probability measure. -/
theorem exists_isProbabilityMeasure_smulInvariantMeasure {G X : Type*} [Group G]
    [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X] [IsAlmostFinite G X] :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ SMulInvariantMeasure G X μ := by
  have hC_exists : ∀ i : Finset G × ℕ,
      ∃ C : ClopenCastle G X, ∀ j, IsFoelnerShape i.1 (1 / ((i.2 : ℝ) + 1)) (C.tower j).shape :=
    fun i ↦ IsAlmostFinite.exists_clopenCastle i.1 (by positivity)
  choose C hC using hC_exists
  let j₀ : ∀ i : Finset G × ℕ, Fin (C i).numTowers := fun i ↦ ⟨0, (C i).numTowers_pos⟩
  obtain ⟨_, μ, -, -, hinv⟩ := exists_smulInvariant_clusterPt_empiricalProbMeasure
    (fun i ↦ ((C i).tower (j₀ i)).shape) (fun i ↦ (C i).nonempty_shape (j₀ i))
    (fun i ↦ hC i (j₀ i)) (fun i ↦ ((C i).nonempty_base (j₀ i)).some)
  exact ⟨(μ : Measure X), μ.prop, hinv⟩

/-- **Kerr's Dynamical Comparison Theorem (Part ii, involution form)**: if `G` acts continuously
and satisfies exact clopen almost finiteness on a compact metrizable Borel space `X`, and two
clopen subsets `A, B : Clopens X` satisfy `μ A < μ B` for every `G`-invariant Borel probability
measure `μ` on `X`, then there exists an involution `g ∈ topologicalFullGroup G X` (`g * g = 1`)
such that `(g : X ≃ₜ X) '' A ⊆ B`. -/
theorem exists_involution_mem_topologicalFullGroup_of_measure_lt {G X : Type*} [Group G]
    [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [IsAlmostFinite G X] {A B : Clopens X}
    (hμ : ∀ (μ : Measure X), IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
      μ (A : Set X) < μ (B : Set X)) :
    ∃ g : topologicalFullGroup G X, g * g = 1 ∧ (g : X ≃ₜ X) '' (A : Set X) ⊆ (B : Set X) := by
  classical
  obtain ⟨C, hC⟩ := exists_clopenCastle_card_lt_of_measure_lt hμ
  let c : LocallyConstant X G :=
    (castleCoord C).bind fun p ↦
      let S := (C.tower p.1).shape
      let s := p.2.val
      ((hitProfileLC A S).bind fun P ↦
        (hitProfileLC B S).map fun Q ↦ swapInvolution S P Q s * s⁻¹).comap
        (Homeomorph.smul (α := X) s⁻¹).toContinuousMap
  let gFun : X → X := fun z ↦ c z • z
  have hg_cont : Continuous gFun := continuous_iff_continuousAt.mpr fun z ↦
    ((continuous_const_smul (c z)).continuousAt).congr_of_eventuallyEq <|
      (c.isLocallyConstant.eventually_eq z).mono fun y hy ↦ by
        simp only [LocallyConstant.toFun_eq_coe] at hy; dsimp only [gFun]; rw [hy]
  have hc_eval (j : Fin C.numTowers) (s : G) (hs : s ∈ (C.tower j).shape) (x : X)
      (hx : x ∈ (C.tower j).base) :
      c (s • x) = swapInvolution (C.tower j).shape (hitProfileLC A (C.tower j).shape x)
          (hitProfileLC B (C.tower j).shape x) s * s⁻¹ := by
    have hcoord := castleCoord_smul_of_mem_base C hs hx
    dsimp only [c]
    rw [LocallyConstant.bind_apply, hcoord]
    simp only [LocallyConstant.coe_comap, Function.comp_apply, Homeomorph.coe_toContinuousMap,
      Homeomorph.smul_apply, inv_smul_smul, LocallyConstant.bind_apply, LocallyConstant.map_apply]
  have hg_invol : Function.Involutive gFun := fun z ↦ by
    let p := castleCoord C z
    let s := p.2.val
    let x := s⁻¹ • z
    have hx : x ∈ (C.tower p.1).base := inv_smul_mem_base_castleCoord C z
    have hz : z = s • x := (smul_inv_smul s z).symm
    let S := (C.tower p.1).shape
    let t := swapInvolution S (hitProfileLC A S x) (hitProfileLC B S x) s
    have ht : t ∈ S := swapInvolution_mem_of_mem S _ _ p.2.property
    have hgz : gFun z = t • x := by
      dsimp only [gFun]; rw [hz, hc_eval p.1 s p.2.property x hx, mul_smul, inv_smul_smul]
    have hgt : gFun (t • x) = s • x := by
      dsimp only [gFun]
      rw [hc_eval p.1 t ht x hx, swapInvolution_involutive S _ _ s, mul_smul, inv_smul_smul]
    rw [hgz, hgt, ← hz]
  let gHomeo : X ≃ₜ X :=
    { toFun := gFun, invFun := gFun, left_inv := hg_invol, right_inv := hg_invol,
      continuous_toFun := hg_cont, continuous_invFun := hg_cont }
  have hg_mem : gHomeo ∈ topologicalFullGroup G X :=
    mem_topologicalFullGroup_iff.mpr ⟨c, isOrbitCocycle_iff.mpr fun _ ↦ rfl⟩
  refine ⟨⟨gHomeo, hg_mem⟩, Subtype.ext (Homeomorph.ext hg_invol), ?_⟩
  rintro _ ⟨z, hzA, rfl⟩
  let p := castleCoord C z
  let s := p.2.val
  let x := s⁻¹ • z
  have hx : x ∈ (C.tower p.1).base := inv_smul_mem_base_castleCoord C z
  have hz : z = s • x := (smul_inv_smul s z).symm
  let S := (C.tower p.1).shape
  have hsP : s ∈ hitProfileLC A S x := mem_hitProfileLC_iff.mpr ⟨p.2.property, hz ▸ hzA⟩
  have htQ := swapInvolution_mem_right_of_card_lt (hitProfileLC_subset A S x)
    (hitProfileLC_subset B S x) (hC p.1 x hx) hsP
  change gFun z ∈ (B : Set X)
  dsimp only [gFun]
  rw [hz, hc_eval p.1 s p.2.property x hx, mul_smul, inv_smul_smul]
  exact (mem_hitProfileLC_iff.mp htQ).2

/-- **Kerr's Dynamical Comparison Theorem (Part ii, dynamical subequivalence)**: under exact
clopen almost finiteness on a compact metrizable Borel space `X`, if `μ A < μ B` for every
`G`-invariant Borel probability measure `μ` on `X`, then `DynamicallySubequiv G A B`. -/
theorem dynamicallySubequiv_of_measure_lt {G X : Type*} [Group G] [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [IsAlmostFinite G X] {A B : Clopens X}
    (hμ : ∀ (μ : Measure X), IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
      μ (A : Set X) < μ (B : Set X)) :
    DynamicallySubequiv G A B := by
  obtain ⟨g, -, hgAB⟩ := exists_involution_mem_topologicalFullGroup_of_measure_lt hμ
  exact DynamicallySubequiv.of_mem_topologicalFullGroup g.property hgAB

open scoped MulAction in
/-- Active `[Nontrivial]` witness for dynamical comparison on the two-point discrete space `Bool`
under `Equiv.Perm Bool`: `⊥` and `⊤` satisfy strict measure inequality across all invariant
probability measures and admit an involution in `topologicalFullGroup (Equiv.Perm Bool) Bool`. -/
theorem exists_involution_mem_topologicalFullGroup_perm_bool_bot_top :
    (∀ (μ : Measure Bool), IsProbabilityMeasure μ →
      SMulInvariantMeasure (Equiv.Perm Bool) Bool μ →
      μ ((⊥ : Clopens Bool) : Set Bool) < μ ((⊤ : Clopens Bool) : Set Bool)) ∧
    ∃ g : topologicalFullGroup (Equiv.Perm Bool) Bool,
      g * g = 1 ∧
        (g : Bool ≃ₜ Bool) '' ((⊥ : Clopens Bool) : Set Bool) ⊆
          ((⊤ : Clopens Bool) : Set Bool) := by
  have hlt : ∀ (μ : Measure Bool), IsProbabilityMeasure μ →
      SMulInvariantMeasure (Equiv.Perm Bool) Bool μ →
      μ ((⊥ : Clopens Bool) : Set Bool) < μ ((⊤ : Clopens Bool) : Set Bool) := by
    intro μ hprob _
    simp only [Clopens.coe_bot, measure_empty, Clopens.coe_top, hprob.measure_univ]
    exact zero_lt_one
  exact ⟨hlt, exists_involution_mem_topologicalFullGroup_of_measure_lt hlt⟩

end DynamicalComparison

/-! ### Coinvariant dimension group `K⁰(X, φ)` and strict positivity -/

section CoinvariantGroup

variable {X : Type*} [TopologicalSpace X] [MulAction (Multiplicative ℤ) X]
  [ContinuousConstSMul (Multiplicative ℤ) X]

/-- The integer coboundary homomorphism `LocallyConstant X ℤ →+ LocallyConstant X ℤ` sending each
locally constant integer function `h` to `x ↦ h x - h (Multiplicative.ofAdd (-1) • x)`. -/
def coboundaryHom : LocallyConstant X ℤ →+ LocallyConstant X ℤ :=
  AddMonoidHom.id (LocallyConstant X ℤ) -
    LocallyConstant.comapAddMonoidHom
      (Homeomorph.smul (α := X) (Multiplicative.ofAdd (-1 : ℤ))).toContinuousMap

/-- Point-free formula for `MulAction.coboundaryHom`. -/
theorem coboundaryHom_def (h : LocallyConstant X ℤ) :
    coboundaryHom h =
      h - h.comap (Homeomorph.smul (α := X) (Multiplicative.ofAdd (-1 : ℤ))).toContinuousMap := by
  rfl

/-- Pointwise evaluation of `MulAction.coboundaryHom`. -/
@[simp, grind =]
theorem coboundaryHom_apply (h : LocallyConstant X ℤ) (x : X) :
    coboundaryHom h x = h x - h (Multiplicative.ofAdd (-1 : ℤ) • x) := by
  rfl

variable (X) in
/-- The coboundary subgroup `B(X, φ) ≤ LocallyConstant X ℤ` consisting of all integer coboundaries
`h - h ∘ φ⁻¹`. -/
def coboundarySubgroup : AddSubgroup (LocallyConstant X ℤ) :=
  (coboundaryHom (X := X)).range

/-- Definitional characterization of `MulAction.coboundarySubgroup` as `(coboundaryHom).range`. -/
theorem coboundarySubgroup_def :
    coboundarySubgroup X = (coboundaryHom (X := X)).range := by
  rfl

/-- Membership characterization for `MulAction.coboundarySubgroup X`. -/
@[simp, grind =]
theorem mem_coboundarySubgroup_iff {f : LocallyConstant X ℤ} :
    f ∈ coboundarySubgroup X ↔ ∃ h : LocallyConstant X ℤ, coboundaryHom h = f :=
  Iff.rfl

variable (X) in
/-- The coinvariant dimension group `K⁰(X, φ) = LocallyConstant X ℤ ⧸ coboundarySubgroup X` of a
continuous `ℤ`-action on `X`. -/
abbrev CoinvariantGroup : Type _ :=
  LocallyConstant X ℤ ⧸ coboundarySubgroup X

/-- Canonical quotient homomorphism `LocallyConstant X ℤ →+ CoinvariantGroup X`. -/
def coinvariantMk : LocallyConstant X ℤ →+ CoinvariantGroup X :=
  QuotientAddGroup.mk' (coboundarySubgroup X)

/-- Definitional unfolding of `MulAction.coinvariantMk`. -/
theorem coinvariantMk_def :
    coinvariantMk (X := X) = QuotientAddGroup.mk' (coboundarySubgroup X) := by
  rfl

/-- Surjectivity of `MulAction.coinvariantMk`. -/
theorem coinvariantMk_surjective : Function.Surjective (coinvariantMk (X := X)) :=
  QuotientAddGroup.mk'_surjective (coboundarySubgroup X)

/-- A locally constant function vanishes in `MulAction.CoinvariantGroup X` if and only if it belongs
to `MulAction.coboundarySubgroup X`. -/
@[simp, grind =]
theorem coinvariantMk_eq_zero_iff {f : LocallyConstant X ℤ} :
    coinvariantMk f = 0 ↔ f ∈ coboundarySubgroup X :=
  QuotientAddGroup.eq_zero_iff f

/-- Equality in `MulAction.CoinvariantGroup X` holds if and only if the difference lies in
`MulAction.coboundarySubgroup X`. -/
theorem coinvariantMk_eq_iff {f g : LocallyConstant X ℤ} :
    coinvariantMk f = coinvariantMk g ↔ f - g ∈ coboundarySubgroup X := by
  rw [← sub_eq_zero, ← map_sub, coinvariantMk_eq_zero_iff]

/-- Every coboundary `MulAction.coboundaryHom h` vanishes in `MulAction.CoinvariantGroup X`. -/
@[simp, grind =]
theorem coinvariantMk_coboundaryHom (h : LocallyConstant X ℤ) :
    coinvariantMk (coboundaryHom h) = 0 :=
  coinvariantMk_eq_zero_iff.mpr ⟨h, rfl⟩

/-- Precomposing any locally constant integer function by the action of `Multiplicative.ofAdd n`
leaves its class in `MulAction.CoinvariantGroup X` unchanged. -/
theorem coinvariantMk_comap_smul (n : ℤ) (h : LocallyConstant X ℤ) :
    coinvariantMk (h.comap (Homeomorph.smul (α := X) (Multiplicative.ofAdd n)).toContinuousMap) =
      coinvariantMk h := by
  have hstep (f : LocallyConstant X ℤ) :
      coinvariantMk
        (f.comap (Homeomorph.smul (α := X) (Multiplicative.ofAdd (-1 : ℤ))).toContinuousMap) =
        coinvariantMk f := by
    symm; rw [coinvariantMk_eq_iff]; exact ⟨f, rfl⟩
  induction n using Int.induction_on with
  | zero =>
    have hid :
        h.comap (Homeomorph.smul (α := X) (Multiplicative.ofAdd (0 : ℤ))).toContinuousMap =
          h := by
      ext x; simp
    rw [hid]
  | succ k ih =>
    let f : LocallyConstant X ℤ :=
      h.comap (Homeomorph.smul (α := X) (Multiplicative.ofAdd ((k : ℤ) + 1))).toContinuousMap
    have hf : f.comap (Homeomorph.smul (α := X) (Multiplicative.ofAdd (-1 : ℤ))).toContinuousMap =
        h.comap (X := X)
          (Homeomorph.smul (α := X) (Multiplicative.ofAdd (k : ℤ))).toContinuousMap := by
      ext x
      simp only [f, LocallyConstant.coe_comap, Function.comp_apply, Homeomorph.coe_toContinuousMap,
        Homeomorph.smul_apply, ← mul_smul, ← ofAdd_add, add_neg_cancel_right]
    rw [show coinvariantMk f = _ from (hstep f).symm, hf, ih]
  | pred k ih =>
    let f : LocallyConstant X ℤ :=
      h.comap (Homeomorph.smul (α := X) (Multiplicative.ofAdd (-(k : ℤ)))).toContinuousMap
    have hf : f.comap (Homeomorph.smul (α := X) (Multiplicative.ofAdd (-1 : ℤ))).toContinuousMap =
        h.comap (X := X)
          (Homeomorph.smul (α := X) (Multiplicative.ofAdd (-(k : ℤ) - 1))).toContinuousMap := by
      ext x
      simp only [f, LocallyConstant.coe_comap, Function.comp_apply, Homeomorph.coe_toContinuousMap,
        Homeomorph.smul_apply, ← mul_smul, ← ofAdd_add]
      rfl
    rw [← hf, hstep f, ih]

/-- The coinvariant class `[1_A] ∈ CoinvariantGroup X` of the characteristic function of a clopen
set `A : Clopens X`. -/
noncomputable def clopenClass (A : Clopens X) : CoinvariantGroup X :=
  coinvariantMk (LocallyConstant.charFn ℤ A.isClopen)

/-- Definitional formula for `MulAction.clopenClass`. -/
theorem clopenClass_def (A : Clopens X) :
    clopenClass A = coinvariantMk (LocallyConstant.charFn ℤ A.isClopen) := by
  rfl

/-- The coinvariant class of the empty clopen set `⊥` is `0`. -/
@[simp, grind =]
theorem clopenClass_bot : clopenClass (⊥ : Clopens X) = 0 := by
  have h0 : LocallyConstant.charFn ℤ (⊥ : Clopens X).isClopen = 0 := by
    ext x; simp [LocallyConstant.coe_charFn]
  rw [clopenClass_def, h0, map_zero]

/-- Additivity of `MulAction.clopenClass` over disjoint clopen sets. -/
theorem clopenClass_sup_of_disjoint {A B : Clopens X} (hAB : Disjoint A B) :
    clopenClass (A ⊔ B) = clopenClass A + clopenClass B := by
  have hadd : LocallyConstant.charFn ℤ (A ⊔ B).isClopen =
      LocallyConstant.charFn ℤ A.isClopen + LocallyConstant.charFn ℤ B.isClopen := by
    ext x
    simp only [add_apply, LocallyConstant.coe_charFn, Clopens.coe_sup]
    exact congr($(Set.indicator_union_of_disjoint (Clopens.coe_disjoint.mpr hAB) 1) x)
  rw [clopenClass_def, clopenClass_def, clopenClass_def, hadd, map_add]

/-- Finite additivity of `MulAction.clopenClass` over pairwise disjoint clopen families. -/
theorem clopenClass_finset_sup_of_pairwiseDisjoint {α : Type*} (F : Finset α)
    (U : α → Clopens X) (hdisj : (F : Set α).PairwiseDisjoint U) :
    clopenClass (F.sup U) = ∑ a ∈ F, clopenClass (U a) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have hdisj_s : (s : Set α).PairwiseDisjoint U :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hdisj_a : Disjoint (U a) (s.sup U) := Finset.disjoint_sup_right.mpr fun b hb ↦
      hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) fun h ↦ has (h ▸ hb)
    rw [Finset.sup_insert, clopenClass_sup_of_disjoint hdisj_a, Finset.sum_insert has, ih hdisj_s]

/-- Class of a clopen set difference `B \ A` when `A ≤ B`. -/
theorem clopenClass_sdiff_of_le {A B : Clopens X} (hAB : A ≤ B) :
    clopenClass (B \ A) = clopenClass B - clopenClass A := by
  have heq : clopenClass B = clopenClass A + clopenClass (B \ A) := by
    rw [← clopenClass_sup_of_disjoint disjoint_sdiff_self_right, sup_sdiff_cancel_right hAB]
  exact eq_sub_of_add_eq' heq.symm

/-- Shift invariance of `MulAction.clopenClass` under translation by `Multiplicative.ofAdd n`. -/
theorem clopenClass_smul (n : ℤ) (W : Clopens X)
    {hW : IsClopen (Multiplicative.ofAdd n • (W : Set X))} :
    clopenClass ⟨Multiplicative.ofAdd n • (W : Set X), hW⟩ = clopenClass W := by
  have hchar : LocallyConstant.charFn ℤ hW =
      (LocallyConstant.charFn ℤ W.isClopen).comap
        (Homeomorph.smul (α := X) (Multiplicative.ofAdd (-n))).toContinuousMap := by
    ext x
    simp only [LocallyConstant.coe_comap, Function.comp_apply, Homeomorph.coe_toContinuousMap,
      Homeomorph.smul_apply, LocallyConstant.coe_charFn]
    have hmem : x ∈ Multiplicative.ofAdd n • (W : Set X) ↔
        Multiplicative.ofAdd (-n) • x ∈ (W : Set X) := by
      rw [mem_smul_set_iff_inv_smul_mem, ofAdd_neg]
    by_cases hx : Multiplicative.ofAdd (-n) • x ∈ (W : Set X)
    · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]; rfl
    · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]
  rw [clopenClass_def, hchar, coinvariantMk_comap_smul (-n), clopenClass_def]

/-- On a compact space, every element of `topologicalFullGroup (Multiplicative ℤ) X` preserves
`MulAction.clopenClass`. -/
theorem clopenClass_image_of_mem_topologicalFullGroup [CompactSpace X] {g : X ≃ₜ X}
    (hg : g ∈ topologicalFullGroup (Multiplicative ℤ) X) (A : Clopens X)
    {himg : IsClopen (g '' (A : Set X))} :
    clopenClass ⟨g '' (A : Set X), himg⟩ = clopenClass A := by
  obtain ⟨c, hc⟩ := mem_topologicalFullGroup_iff.mp hg
  let F : Finset (Multiplicative ℤ) := c.range_finite.toFinset
  let piece : Multiplicative ℤ → Clopens X := fun γ ↦ A ⊓ c.fiberClopens γ
  let imgPiece : Multiplicative ℤ → Clopens X := fun γ ↦
    ⟨Multiplicative.ofAdd γ.toAdd • (piece γ : Set X),
      ⟨(piece γ).isClosed.smul _, (piece γ).isOpen.smul _⟩⟩
  have himgPiece_coe (γ : Multiplicative ℤ) :
      (imgPiece γ : Set X) = g '' (piece γ : Set X) := by
    ext y
    simp only [imgPiece, piece, ofAdd_toAdd, Clopens.coe_mk, Clopens.coe_inf, mem_smul_set,
      mem_image, mem_inter_iff]
    refine ⟨fun ⟨x, ⟨hxA, hxc⟩, hxy⟩ ↦ ⟨x, ⟨hxA, hxc⟩, ?_⟩,
      fun ⟨x, ⟨hxA, hxc⟩, hxy⟩ ↦ ⟨x, ⟨hxA, hxc⟩, ?_⟩⟩
    · rwa [hc.apply_of_mem_fiberClopens hxc]
    · rwa [hc.apply_of_mem_fiberClopens hxc] at hxy
  have hpiece_disj : (F : Set (Multiplicative ℤ)).PairwiseDisjoint piece := fun _ _ _ _ hne ↦
    Disjoint.mono inf_le_right inf_le_right
      (c.pairwiseDisjoint_fiberClopens (mem_univ _) (mem_univ _) hne)
  have himgPiece_disj : (F : Set (Multiplicative ℤ)).PairwiseDisjoint imgPiece :=
    fun γ₁ hγ₁ γ₂ hγ₂ hne ↦ by
      change Disjoint (imgPiece γ₁) (imgPiece γ₂)
      rw [← Clopens.coe_disjoint, himgPiece_coe, himgPiece_coe]
      exact disjoint_image_of_injective g.injective
        (Clopens.coe_disjoint.mpr (hpiece_disj hγ₁ hγ₂ hne))
  have hsup_A : F.sup piece = A := by
    ext x
    simp only [piece, Clopens.coe_finset_sup, Clopens.coe_inf, SetLike.mem_coe, mem_iUnion,
      mem_inter_iff]
    exact ⟨fun ⟨_, _, hxA, _⟩ ↦ hxA, fun hxA ↦ ⟨c x, c.range_finite.mem_toFinset.mpr ⟨x, rfl⟩,
      hxA, LocallyConstant.mem_fiberClopens.mpr rfl⟩⟩
  have hsup_img : F.sup imgPiece = ⟨g '' (A : Set X), himg⟩ := by
    ext y
    simp only [Clopens.coe_finset_sup, SetLike.mem_coe, himgPiece_coe, mem_iUnion, mem_image,
      Clopens.coe_mk]
    exact ⟨fun ⟨_, _, x, hx, hxy⟩ ↦ ⟨x, hx.1, hxy⟩, fun ⟨x, hxA, hxy⟩ ↦
      ⟨c x, c.range_finite.mem_toFinset.mpr ⟨x, rfl⟩, x,
        ⟨hxA, LocallyConstant.mem_fiberClopens.mpr rfl⟩, hxy⟩⟩
  rw [← hsup_img, clopenClass_finset_sup_of_pairwiseDisjoint F imgPiece himgPiece_disj,
    ← hsup_A, clopenClass_finset_sup_of_pairwiseDisjoint F piece hpiece_disj]
  exact Finset.sum_congr rfl fun γ _ ↦ clopenClass_smul γ.toAdd (piece γ)

end CoinvariantGroup

section CoinvariantWitnesses

open scoped MulAction

/-- Non-vacuity and non-tautology witnesses for `coboundarySubgroup` and `CoinvariantGroup` on
`[Nontrivial Bool]` under the minimal flip `ℤ`-action: `charFn {true} - charFn {false}` is a
nonzero coboundary, whereas `1` is not a coboundary so `CoinvariantGroup Bool` is nontrivial. -/
theorem exists_mem_and_not_mem_coboundarySubgroup_flip_bool :
    let _ : MulAction (Multiplicative ℤ) Bool :=
      MulAction.compHom Bool
        { toFun := fun n ↦ Equiv.swap true false ^ n.toAdd
          map_one' := rfl
          map_mul' := fun m n ↦ zpow_add _ m.toAdd n.toAdd }
    (∃ f : LocallyConstant Bool ℤ, f ≠ 0 ∧ f ∈ coboundarySubgroup Bool) ∧
    (1 : LocallyConstant Bool ℤ) ∉ coboundarySubgroup Bool ∧
    Nontrivial (CoinvariantGroup Bool) := by
  let hom : Multiplicative ℤ →* Equiv.Perm Bool :=
    { toFun := fun n ↦ Equiv.swap true false ^ n.toAdd
      map_one' := rfl
      map_mul' := fun m n ↦ zpow_add _ m.toAdd n.toAdd }
  let _ : MulAction (Multiplicative ℤ) Bool := MulAction.compHom Bool hom
  have hsmul_neg1 (b : Bool) : Multiplicative.ofAdd (-1 : ℤ) • b = !b := by
    change (Equiv.swap true false ^ (-1 : ℤ)) b = !b
    rw [zpow_neg_one]; cases b <;> decide
  let h₀ : LocallyConstant Bool ℤ := ⟨fun b ↦ cond b 1 0, IsLocallyConstant.of_discrete _⟩
  have hcob_ne : coboundaryHom h₀ ≠ 0 := fun heq ↦ by
    have ht : coboundaryHom h₀ true = 0 := congr($heq true)
    rw [coboundaryHom_apply, hsmul_neg1] at ht
    exact absurd ht (by decide)
  have hone_notMem : (1 : LocallyConstant Bool ℤ) ∉ coboundarySubgroup Bool := by
    rintro ⟨h, hh⟩
    have ht : coboundaryHom h true = 1 := congr($hh true)
    have hf : coboundaryHom h false = 1 := congr($hh false)
    rw [coboundaryHom_apply, hsmul_neg1] at ht hf
    change h true - h false = 1 at ht
    change h false - h true = 1 at hf
    omega
  exact ⟨⟨coboundaryHom h₀, hcob_ne, ⟨h₀, rfl⟩⟩, hone_notMem,
    ⟨⟨coinvariantMk 1, 0, fun h0 ↦ hone_notMem (coinvariantMk_eq_zero_iff.mp h0)⟩⟩⟩

end CoinvariantWitnesses

section GPSPositivity

private lemma integrable_cast_locallyConstant {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (f : LocallyConstant X ℤ)
    (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable (fun x ↦ (f x : ℝ)) μ :=
  (continuous_of_discreteTopology.comp f.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integral_coboundaryHom_eq_zero {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction (Multiplicative ℤ) X]
    [ContinuousConstSMul (Multiplicative ℤ) X] (h : LocallyConstant X ℤ)
    (μ : Measure X) [IsFiniteMeasure μ] [SMulInvariantMeasure (Multiplicative ℤ) X μ] :
    ∫ x, ((coboundaryHom h x : ℤ) : ℝ) ∂μ = 0 := by
  let g : X ≃ₜ X := Homeomorph.smul (Multiplicative.ofAdd (-1 : ℤ))
  have hmp : MeasurePreserving g μ μ :=
    (IsOrbitCocycle.smul (Multiplicative.ofAdd (-1 : ℤ))).measurePreserving
  have hint1 : Integrable (fun x ↦ (h x : ℝ)) μ := integrable_cast_locallyConstant h μ
  have hint2 : Integrable (fun x ↦ (h (g x) : ℝ)) μ :=
    integrable_cast_locallyConstant (h.comap g.toContinuousMap) μ
  have hsub : (fun x ↦ ((coboundaryHom h x : ℤ) : ℝ)) =
      (fun x ↦ (h x : ℝ) - (h (g x) : ℝ)) := funext fun x ↦ by simp [coboundaryHom_apply, g]
  rw [hsub, integral_sub hint1 hint2,
    hmp.integral_comp g.measurableEmbedding (fun x ↦ (h x : ℝ)), sub_self]

private lemma integral_charFn_int {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (U : Clopens X) (μ : Measure X) :
    ∫ x, ((LocallyConstant.charFn ℤ U.isClopen x : ℤ) : ℝ) ∂μ = μ.real (U : Set X) := by
  have heq : (fun x : X ↦ ((LocallyConstant.charFn ℤ U.isClopen x : ℤ) : ℝ)) =
      (U : Set X).indicator (1 : X → ℝ) := funext fun x ↦ by
    simp only [LocallyConstant.coe_charFn]; by_cases hx : x ∈ (U : Set X) <;> simp [hx]
  rw [heq, integral_indicator_one U.isOpen.measurableSet]

/-- **Strict Positivity in the Coinvariant Dimension Group `K⁰(X, φ)`**
(Giordano–Putnam–Skau): for any minimal continuous `ℤ`-action on an infinite compact metrizable
zero-dimensional Borel space `X` and any clopen sets `A, B : Clopens X`, one has `μ A < μ B` for
every `ℤ`-invariant Borel probability measure `μ` on `X` if and only if there exists a nonempty
clopen set `C : Clopens X` such that `clopenClass B - clopenClass A = clopenClass C` in
`CoinvariantGroup X`. -/
theorem measure_lt_forall_iff_exists_clopenClass_sub_eq {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [ZeroDimensionalSpace X] [Infinite X]
    [MeasurableSpace X] [BorelSpace X] [MulAction (Multiplicative ℤ) X]
    [ContinuousConstSMul (Multiplicative ℤ) X] [IsMinimal (Multiplicative ℤ) X]
    {A B : Clopens X} :
    (∀ (μ : Measure X), IsProbabilityMeasure μ → SMulInvariantMeasure (Multiplicative ℤ) X μ →
      μ (A : Set X) < μ (B : Set X)) ↔
      ∃ C : Clopens X, (C : Set X).Nonempty ∧ clopenClass B - clopenClass A = clopenClass C := by
  have : T2Space X := TopologicalSpace.t2Space_of_metrizableSpace
  constructor
  · intro hμ
    obtain ⟨μ₀, hprob₀, hinv₀⟩ :=
      exists_isProbabilityMeasure_smulInvariantMeasure (G := Multiplicative ℤ) (X := X)
    obtain ⟨g, -, hgAB⟩ := exists_involution_mem_topologicalFullGroup_of_measure_lt hμ
    let imgA : Clopens X :=
      ⟨(g : X ≃ₜ X) '' (A : Set X),
        ⟨(g : X ≃ₜ X).isClosedMap _ A.isClosed, (g : X ≃ₜ X).isOpenMap _ A.isOpen⟩⟩
    have hle : imgA ≤ B := hgAB
    let C : Clopens X := B \ imgA
    have hclass : clopenClass B - clopenClass A = clopenClass C := by
      rw [clopenClass_sdiff_of_le hle]
      congr 1
      exact (clopenClass_image_of_mem_topologicalFullGroup g.property A).symm
    have hCne : (C : Set X).Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro hemp
      have hB_le_A : μ₀ (B : Set X) ≤ μ₀ (A : Set X) := by
        calc
          μ₀ (B : Set X) ≤ μ₀ ((g : X ≃ₜ X) '' (A : Set X)) :=
            measure_mono (sdiff_eq_empty.mp hemp)
          _ = μ₀ (A : Set X) := by
            let _ := hinv₀
            exact measure_image_of_mem_topologicalFullGroup g.property (A : Set X)
      exact (not_le_of_gt (hμ μ₀ hprob₀ hinv₀)) hB_le_A
    exact ⟨C, hCne, hclass⟩
  · rintro ⟨C, hCne, hclass⟩ μ hprob hinv
    let _ := hprob
    let _ := hinv
    have hsub_class :
        coinvariantMk (LocallyConstant.charFn ℤ B.isClopen -
          LocallyConstant.charFn ℤ A.isClopen - LocallyConstant.charFn ℤ C.isClopen) = 0 := by
      rw [map_sub, map_sub, ← clopenClass_def, ← clopenClass_def, ← clopenClass_def, hclass,
        sub_self]
    obtain ⟨h, hh⟩ := coinvariantMk_eq_zero_iff.mp hsub_class
    let fB := LocallyConstant.charFn ℤ B.isClopen
    let fA := LocallyConstant.charFn ℤ A.isClopen
    let fC := LocallyConstant.charFn ℤ C.isClopen
    have hintB : Integrable (fun x ↦ (fB x : ℝ)) μ := integrable_cast_locallyConstant fB μ
    have hintA : Integrable (fun x ↦ (fA x : ℝ)) μ := integrable_cast_locallyConstant fA μ
    have hintC : Integrable (fun x ↦ (fC x : ℝ)) μ := integrable_cast_locallyConstant fC μ
    have hintBA : Integrable (fun x ↦ (fB x : ℝ) - (fA x : ℝ)) μ := hintB.sub hintA
    have hpt : (fun x ↦ ((coboundaryHom h x : ℤ) : ℝ)) =
        (fun x ↦ ((fB x : ℝ) - (fA x : ℝ)) - (fC x : ℝ)) := funext fun x ↦ by
      have hx := congr($hh x)
      simp only [sub_apply] at hx
      rw [hx]; push_cast; ring
    have hint_eq : μ.real (B : Set X) - μ.real (A : Set X) - μ.real (C : Set X) = 0 := by
      have h0 := integral_coboundaryHom_eq_zero h μ
      rw [hpt, integral_sub hintBA hintC, integral_sub hintB hintA,
        integral_charFn_int, integral_charFn_int, integral_charFn_int] at h0
      exact h0
    obtain ⟨F, hFcov⟩ :=
      isCompact_univ.exists_finite_cover_smul (Multiplicative ℤ) C.isOpen hCne
    have hμC_ne : μ (C : Set X) ≠ 0 := fun h0 ↦ by
      have h1 : (1 : ℝ≥0∞) ≤ ∑ g ∈ F, μ (g • (C : Set X)) :=
        (hprob.measure_univ.symm.trans_le (measure_mono hFcov)).trans
          (measure_biUnion_finset_le F _)
      have hsum0 : ∑ g ∈ F, μ (g • (C : Set X)) = 0 := Finset.sum_eq_zero fun g _ ↦ by
        have hpre : g • (C : Set X) = (g⁻¹ • ·) ⁻¹' (C : Set X) := by
          ext x; simp [mem_smul_set_iff_inv_smul_mem]
        rw [hpre, measure_preimage_smul, h0]
      exact not_le_of_gt zero_lt_one (hsum0 ▸ h1)
    have hμC_pos : 0 < μ.real (C : Set X) := ENNReal.toReal_pos hμC_ne (measure_ne_top μ _)
    have hreal_lt : μ.real (A : Set X) < μ.real (B : Set X) := by linarith
    by_contra hnot_lt
    have hreal_le : μ.real (B : Set X) ≤ μ.real (A : Set X) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (le_of_not_gt hnot_lt)
    linarith

end GPSPositivity

end MulAction

end
