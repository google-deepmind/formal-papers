module

public import PaperLib.Optimization.Quasidifferential.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Minimax, Compact Envelope, and Piecewise Affine Quasidifferential Calculus

Pointwise extrema and parametric envelope rules in Demyanov–Rubinov quasidifferential calculus:

1. **Finite pointwise maximum and minimum rules (Property 3)**: `activeMaxSet`, `activeMinSet`,
   `HasQuasidifferentialAt.finset_sup'`, `IsQuasidifferentiableAt.finset_sup'`,
   `HasQuasidifferentialAt.sup`, `IsQuasidifferentiableAt.sup`,
   `HasQuasidifferentialAt.finset_inf'`, and `HasQuasidifferentialAt.abs` (with positive,
   negative, and zero-kink specializations) on arbitrary real inner product spaces.
2. **Parametric compact-maximum rule (Property 4 / Demyanov–Malozemov / Danskin)**:
   `compactMaxEnv`, `compactMaxActiveSet`, `HasQuasidifferentialAt.compact_max`,
   `isInfStationaryAt_compactMaxEnv_iff`, and the uniform Chebyshev absolute-deviation envelope
   rule `HasQuasidifferentialAt.compact_abs_max` on finite-dimensional real Hilbert spaces over
   nonempty compact topological parameter spaces.
3. **Affine Leaky ReLU quasidifferential**: `affineLeakyRelu`,
   `hasQuasidifferentialAt_affineLeakyRelu`, and inf-stationarity characterization across the kink
   hyperplane `⟪a, x⟫ + b = 0`.

## Main declarations

- `Optimization.activeMaxSet`, `Optimization.activeMinSet`,
  `Optimization.HasQuasidifferentialAt.finset_sup'`,
  `Optimization.IsQuasidifferentiableAt.finset_sup'`, `Optimization.HasQuasidifferentialAt.sup`,
  `Optimization.HasQuasidifferentialAt.finset_inf'`, `Optimization.HasQuasidifferentialAt.abs`.
- `Optimization.compactMaxEnv`, `Optimization.compactMaxActiveSet`,
  `Optimization.HasQuasidifferentialAt.compact_max`,
  `Optimization.isInfStationaryAt_compactMaxEnv_iff`,
  `Optimization.HasQuasidifferentialAt.compact_abs_max`.
- `Optimization.affineLeakyRelu`, `Optimization.hasQuasidifferentialAt_affineLeakyRelu`,
  `Optimization.isInfStationaryAt_affineLeakyRelu_iff_of_inner_add_eq_zero`,
  `Optimization.not_isInfStationaryAt_affineLeakyRelu_of_pos`.

## References

* Vinesha Peiris, Nadezda Sukhorukova, *Nonsmooth Optimisation and neural networks*,
  arXiv:2503.01860 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped BigOperators Pointwise RealInnerProductSpace Topology

namespace Optimization

/-! ### Finite Pointwise Maximum and Minimum Rules (Property 3) -/

section ActiveExtrema

/-- Active index subset `R(x) = {i ∈ s : f i x = s.sup' hs (f · x)}` attaining the finite
pointwise maximum at `x`. -/
@[expose] noncomputable def activeMaxSet {E : Type*} {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → E → ℝ) (x : E) : Finset ι :=
  s.filter fun i ↦ f i x = s.sup' hs (fun j ↦ f j x)

/-- Definitional unfolding of `Optimization.activeMaxSet`. -/
theorem activeMaxSet_def {E : Type*} {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → E → ℝ) (x : E) :
    activeMaxSet s hs f x = s.filter (fun i ↦ f i x = s.sup' hs (fun j ↦ f j x)) := rfl

/-- Membership characterization for `Optimization.activeMaxSet`. -/
@[simp, grind =] theorem mem_activeMaxSet_iff {E : Type*} {ι : Type*} {s : Finset ι}
    {hs : s.Nonempty} {f : ι → E → ℝ} {x : E} {i : ι} :
    i ∈ activeMaxSet s hs f x ↔ i ∈ s ∧ f i x = s.sup' hs (fun j ↦ f j x) :=
  Finset.mem_filter

/-- The active maximizer index set is a subset of `s`. -/
theorem activeMaxSet_subset {E : Type*} {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → E → ℝ) (x : E) : activeMaxSet s hs f x ⊆ s :=
  Finset.filter_subset _ s

/-- The active maximizer index set is nonempty whenever `s` is nonempty. -/
theorem activeMaxSet_nonempty {E : Type*} {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → E → ℝ) (x : E) : (activeMaxSet s hs f x).Nonempty := by
  have ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ f j x)
  exact ⟨i₀, mem_activeMaxSet_iff.2 ⟨hi₀, hmax.symm⟩⟩

/-- Active index subset `Q(x) = {i ∈ s : f i x = s.inf' hs (f · x)}` attaining the finite
pointwise minimum at `x`. -/
@[expose] noncomputable def activeMinSet {E : Type*} {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → E → ℝ) (x : E) : Finset ι :=
  s.filter fun i ↦ f i x = s.inf' hs (fun j ↦ f j x)

/-- Definitional unfolding of `Optimization.activeMinSet`. -/
theorem activeMinSet_def {E : Type*} {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → E → ℝ) (x : E) :
    activeMinSet s hs f x = s.filter (fun i ↦ f i x = s.inf' hs (fun j ↦ f j x)) := rfl

/-- Membership characterization for `Optimization.activeMinSet`. -/
@[simp, grind =] theorem mem_activeMinSet_iff {E : Type*} {ι : Type*} {s : Finset ι}
    {hs : s.Nonempty} {f : ι → E → ℝ} {x : E} {i : ι} :
    i ∈ activeMinSet s hs f x ↔ i ∈ s ∧ f i x = s.inf' hs (fun j ↦ f j x) :=
  Finset.mem_filter

/-- The active minimizer index set is a subset of `s`. -/
theorem activeMinSet_subset {E : Type*} {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → E → ℝ) (x : E) : activeMinSet s hs f x ⊆ s :=
  Finset.filter_subset _ s

/-- The active minimizer index set is nonempty whenever `s` is nonempty. -/
theorem activeMinSet_nonempty {E : Type*} {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → E → ℝ) (x : E) : (activeMinSet s hs f x).Nonempty := by
  have ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf' hs (fun j ↦ f j x)
  exact ⟨i₀, mem_activeMinSet_iff.2 ⟨hi₀, hmin.symm⟩⟩

end ActiveExtrema

section FinsetMaxHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma isCompact_convexHull_biUnion {ι : Type*} (s : Finset ι)
    {C : ι → Set E} (hne : ∀ k ∈ s, (C k).Nonempty) (hcomp : ∀ k ∈ s, IsCompact (C k))
    (hconv : ∀ k ∈ s, Convex ℝ (C k)) :
    IsCompact (convexHull ℝ (⋃ k ∈ s, C k)) := by
  classical
  have : ∀ k : s, CompactSpace (C k.val) :=
    fun k ↦ isCompact_iff_compactSpace.mp (hcomp k.val k.property)
  have : Nonempty (∀ k : s, C k.val) :=
    ⟨fun k ↦ ⟨(hne k.val k.property).choose, (hne k.val k.property).choose_spec⟩⟩
  let Φ : Convexity.StdSimplex ℝ s × (∀ k : s, C k.val) → E :=
    fun p ↦ ∑ k : s, p.1.weights k • (p.2 k).val
  have hΦ_cont : Continuous Φ := by
    have hw_cont : ∀ k : s,
        Continuous (fun p : Convexity.StdSimplex ℝ s × (∀ j : s, C j.val) ↦ p.1.weights k) :=
      fun k ↦ ((continuous_apply k).comp
        (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ s).continuous).comp continuous_fst
    have hv_cont : ∀ k : s,
        Continuous (fun p : Convexity.StdSimplex ℝ s × (∀ j : s, C j.val) ↦ (p.2 k).val) :=
      fun k ↦ continuous_subtypeVal.comp ((continuous_apply k).comp continuous_snd)
    fun_prop
  have hrange : Set.range Φ = convexHull ℝ (⋃ k ∈ s, C k) := by
    refine Set.Subset.antisymm ?_ (convexHull_min ?_ ?_)
    · rintro _ ⟨⟨w, c⟩, rfl⟩
      have htot : ∑ k : s, w.weights k = 1 := by
        have ht := w.total
        rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at ht
      refine (convex_convexHull ℝ (⋃ k ∈ s, C k)).sum_mem
        (fun k _ ↦ w.weights_nonneg k) htot fun k _ ↦ ?_
      exact subset_convexHull ℝ (⋃ j ∈ s, C j) (Set.mem_biUnion k.property (c k).property)
    · rintro u hu
      rcases Set.mem_iUnion₂.1 hu with ⟨k₀, hk₀, huC⟩
      let c₀ : ∀ k : s, C k.val := Classical.arbitrary _
      refine ⟨⟨Convexity.StdSimplex.single ⟨k₀, hk₀⟩, Function.update c₀ ⟨k₀, hk₀⟩ ⟨u, huC⟩⟩, ?_⟩
      simp [Φ, Convexity.StdSimplex.weights_single, Finsupp.single_apply]
    · rintro _ ⟨⟨w₁, c₁⟩, rfl⟩ _ ⟨⟨w₂, c₂⟩, rfl⟩ a b ha hb hab
      let c₀ : ∀ k : s, C k.val := Classical.arbitrary _
      let w : Convexity.StdSimplex ℝ s := Convexity.convexCombPair a b ha hb hab w₁ w₂
      have hw_apply : ∀ k : s, w.weights k = a * w₁.weights k + b * w₂.weights k := by
        intro k; simp [w, Convexity.StdSimplex.weights_convexCombPair]
      let c : ∀ k : s, C k.val := fun k ↦
        if hk : 0 < w.weights k then
          ⟨((a * w₁.weights k) / w.weights k) • (c₁ k).val +
            ((b * w₂.weights k) / w.weights k) • (c₂ k).val,
            hconv k.val k.property (c₁ k).property (c₂ k).property
              (div_nonneg (mul_nonneg ha (w₁.weights_nonneg k)) hk.le)
              (div_nonneg (mul_nonneg hb (w₂.weights_nonneg k)) hk.le)
              (by
                rw [← add_div, ← hw_apply k, div_self hk.ne'])⟩
        else c₀ k
      refine ⟨⟨w, c⟩, ?_⟩
      have hterm : ∀ k : s,
          w.weights k • (c k).val =
            a • (w₁.weights k • (c₁ k).val) + b • (w₂.weights k • (c₂ k).val) := by
        intro k
        have hw_eq := hw_apply k
        by_cases hk : 0 < w.weights k
        · simp only [c, dite_eq_left_of_eq_true (eq_true hk), smul_add, smul_smul,
            mul_div_cancel₀ _ hk.ne']
        · have hw0 : w.weights k = 0 := le_antisymm (not_lt.1 hk) (w.weights_nonneg k)
          have ha0 : a * w₁.weights k = 0 := by
            linarith [mul_nonneg ha (w₁.weights_nonneg k), mul_nonneg hb (w₂.weights_nonneg k)]
          have hb0 : b * w₂.weights k = 0 := by
            linarith [mul_nonneg ha (w₁.weights_nonneg k), mul_nonneg hb (w₂.weights_nonneg k)]
          simp [hw0, smul_smul, ha0, hb0]
      simp only [Φ, hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [← hrange, ← Set.image_univ]
  exact isCompact_univ.image hΦ_cont

private lemma dirSup_convexHull_biUnion {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {C : ι → Set E} (hne : ∀ k ∈ s, (C k).Nonempty) (hcomp : ∀ k ∈ s, IsCompact (C k))
    (g : E) :
    dirSup (convexHull ℝ (⋃ k ∈ s, C k)) g = s.sup' hs (fun k ↦ dirSup (C k) g) := by
  have ⟨k₀, hk₀⟩ := hs
  have hU_ne : (⋃ k ∈ s, C k).Nonempty := (hne k₀ hk₀).mono (Set.subset_biUnion_of_mem hk₀)
  have hU_comp : IsCompact (⋃ k ∈ s, C k) := s.isCompact_biUnion hcomp
  rw [dirSup_convexHull hU_ne hU_comp g]
  refine le_antisymm ?_ ?_
  · refine csSup_le (hU_ne.image _) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    rcases Set.mem_iUnion₂.1 hμ with ⟨k, hk, hμk⟩
    have hle : ⟪μ, g⟫ ≤ dirSup (C k) g :=
      le_csSup ((hcomp k hk).image (continuous_id.inner continuous_const)).bddAbove ⟨μ, hμk, rfl⟩
    exact hle.trans (Finset.le_sup' (fun j ↦ dirSup (C j) g) hk)
  · refine Finset.sup'_le hs _ fun k hk ↦ ?_
    exact csSup_le_csSup (hU_comp.image (continuous_id.inner continuous_const)).bddAbove
      ((hne k hk).image _) (Set.image_mono (Set.subset_biUnion_of_mem hk))

omit [InnerProductSpace ℝ E] in
private lemma isLocallyLipschitzAt_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → E → ℝ} {x : E} (hlip : ∀ i ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (f i) x) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ s.sup' hs (fun i ↦ f i z)) x := by
  choose K hK using fun i (hi : i ∈ s) ↦ VariationalAnalysis.isLocallyLipschitzAt_iff.1 (hlip i hi)
  choose hK0 U hU hKlip using fun i (hi : i ∈ s) ↦
    VariationalAnalysis.isLocallyLipschitzWithAt_iff.1 (hK i hi)
  let Kmax : ℝ := s.attach.sup' hs.attach fun i ↦ K i.val i.property
  have ⟨i₀, hi₀⟩ := hs
  have hKmax0 : 0 ≤ Kmax :=
    (hK0 i₀ hi₀).trans
      (Finset.le_sup' (fun j : s ↦ K j.val j.property) (Finset.mem_attach s ⟨i₀, hi₀⟩))
  refine VariationalAnalysis.isLocallyLipschitzAt_iff.2
    ⟨Kmax, VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
      ⟨hKmax0, ⋂ i : s, U i.val i.property, iInter_mem.2 fun i ↦ hU i.val i.property, ?_⟩⟩
  have hle_one : ∀ a b : E,
      a ∈ ⋂ i : s, U i.val i.property → b ∈ ⋂ i : s, U i.val i.property →
      s.sup' hs (fun i ↦ f i a) - s.sup' hs (fun i ↦ f i b) ≤ Kmax * ‖a - b‖ := by
    intro a b ha hb
    rw [Set.mem_iInter] at ha hb
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le hs _ fun i hi ↦ ?_
    have hab : f i a - f i b ≤ K i hi * ‖a - b‖ :=
      (le_abs_self _).trans (hKlip i hi a (ha ⟨i, hi⟩) b (hb ⟨i, hi⟩))
    have hKi : K i hi ≤ Kmax :=
      Finset.le_sup' (fun j : s ↦ K j.val j.property) (Finset.mem_attach s ⟨i, hi⟩)
    have hmul : K i hi * ‖a - b‖ ≤ Kmax * ‖a - b‖ :=
      mul_le_mul_of_nonneg_right hKi (norm_nonneg _)
    have hsupb : f i b ≤ s.sup' hs (fun j ↦ f j b) := Finset.le_sup' (fun j ↦ f j b) hi
    linarith
  intro y hy z hz
  have hzy := hle_one z y hz hy
  rw [norm_sub_rev] at hzy
  rw [abs_sub_le_iff]
  exact ⟨hle_one y z hy hz, hzy⟩

omit [InnerProductSpace ℝ E] in
private lemma finset_sup'_eventuallyEq_activeMaxSet {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → E → ℝ} {x : E} (hcont : ∀ i ∈ s, ContinuousAt (f i) x) :
    (fun z ↦ s.sup' hs (fun i ↦ f i z)) =ᶠ[𝓝 x]
      (fun z ↦ (activeMaxSet s hs f x).sup' (activeMaxSet_nonempty s hs f x) (fun k ↦ f k z)) := by
  classical
  set R := activeMaxSet s hs f x
  have hR : R.Nonempty := activeMaxSet_nonempty s hs f x
  by_cases hRs : s \ R = ∅
  · have hEq : s = R := Finset.Subset.antisymm
      (Finset.sdiff_eq_empty_iff_subset.1 hRs) (activeMaxSet_subset s hs f x)
    exact Filter.Eventually.of_forall fun z ↦ by
      change s.sup' hs (fun i ↦ f i z) = R.sup' hR (fun k ↦ f k z)
      simp only [hEq]
  · have hs' : (s \ R).Nonempty := Finset.ne_empty_iff_nonempty.1 hRs
    set M := s.sup' hs (fun i ↦ f i x)
    set M' := (s \ R).sup' hs' (fun j ↦ f j x)
    have hM'lt : M' < M := by
      rw [Finset.sup'_lt_iff]
      intro j hj
      obtain ⟨hjs, hjR⟩ := Finset.mem_sdiff.1 hj
      exact lt_of_le_of_ne (Finset.le_sup' (fun i ↦ f i x) hjs)
        fun h ↦ hjR (mem_activeMaxSet_iff.2 ⟨hjs, h⟩)
    set γ := M - M'
    have hγ : 0 < γ := sub_pos.2 hM'lt
    have hev_all : ∀ᶠ z in 𝓝 x, ∀ i ∈ s, |f i z - f i x| < γ / 2 :=
      (Filter.eventually_all_finset s).2 fun i hi ↦
        Metric.tendsto_nhds.1 (hcont i hi) (γ / 2) (half_pos hγ)
    filter_upwards [hev_all] with z hz
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hs _ fun i hi ↦ ?_
      by_cases hiR : i ∈ R
      · exact Finset.le_sup' (fun k ↦ f k z) hiR
      · have his' : i ∈ s \ R := Finset.mem_sdiff.2 ⟨hi, hiR⟩
        have ⟨k₀, hk₀⟩ := hR
        have hk₀s : k₀ ∈ s := activeMaxSet_subset s hs f x hk₀
        have hk₀M : f k₀ x = M := (mem_activeMaxSet_iff.1 hk₀).2
        have hiz : f i z < f i x + γ / 2 := by linarith [(abs_lt.1 (hz i hi)).2]
        have hk₀z : M - γ / 2 < f k₀ z := by linarith [(abs_lt.1 (hz k₀ hk₀s)).1, hk₀M]
        have hfiM' : f i x ≤ M' := Finset.le_sup' (fun j ↦ f j x) his'
        have hlt : f i z < f k₀ z := by linarith
        exact hlt.le.trans (Finset.le_sup' (fun k ↦ f k z) hk₀)
    · refine Finset.sup'_le hR _ fun k hk ↦ ?_
      exact Finset.le_sup' (fun i ↦ f i z) (activeMaxSet_subset s hs f x hk)

private lemma hasDirDerivAt_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → E → ℝ} {d : ι → ℝ} {x g : E}
    (hlip : ∀ i ∈ s, VariationalAnalysis.IsLocallyLipschitzAt (f i) x)
    (hd : ∀ i ∈ s, HasDirDerivAt (f i) (d i) x g) :
    HasDirDerivAt (fun z ↦ s.sup' hs (fun i ↦ f i z))
      ((activeMaxSet s hs f x).sup' (activeMaxSet_nonempty s hs f x) d) x g := by
  set R := activeMaxSet s hs f x
  have hR : R.Nonempty := activeMaxSet_nonempty s hs f x
  have hcongr := finset_sup'_eventuallyEq_activeMaxSet s hs
    fun i hi ↦ (hlip i hi).continuousAt
  refine HasDirDerivAt.congr_of_eventuallyEq ?_ hcongr.symm
  rw [hasDirDerivAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  have hev_k : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k ∈ R,
      |(f k (x + t • g) - f k x) / t - d k| < ε :=
    (Filter.eventually_all_finset R).2 fun k hk ↦
      Metric.tendsto_nhds.1 (hasDirDerivAt_iff_tendsto.1
        (hd k (activeMaxSet_subset s hs f x hk))) ε hε
  filter_upwards [self_mem_nhdsWithin, hev_k] with t (ht0 : 0 < t) hkt
  set M := s.sup' hs (fun i ↦ f i x)
  have hRM : R.sup' hR (fun k ↦ f k x) = M := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hR _ fun k hk ↦ ((mem_activeMaxSet_iff.1 hk).2).le
    · have ⟨k₀, hk₀⟩ := hR
      calc M = f k₀ x := ((mem_activeMaxSet_iff.1 hk₀).2).symm
        _ ≤ R.sup' hR (fun k ↦ f k x) := Finset.le_sup' (fun k ↦ f k x) hk₀
  have hquot : (R.sup' hR (fun k ↦ f k (x + t • g)) - R.sup' hR (fun k ↦ f k x)) / t =
      R.sup' hR (fun k ↦ (f k (x + t • g) - f k x) / t) := by
    rw [hRM, sub_div]
    have hdivM : M / t * t = M := div_mul_cancel₀ M ht0.ne'
    refine le_antisymm ?_ ?_
    · rw [sub_le_iff_le_add, div_le_iff₀ ht0, add_mul, hdivM]
      refine Finset.sup'_le hR _ fun k hk ↦ ?_
      have hkM : f k x = M := (mem_activeMaxSet_iff.1 hk).2
      have hmul : f k (x + t • g) - f k x ≤
          (R.sup' hR (fun j ↦ (f j (x + t • g) - f j x) / t)) * t :=
        (div_le_iff₀ ht0).1 (Finset.le_sup' (fun j ↦ (f j (x + t • g) - f j x) / t) hk)
      linarith
    · refine Finset.sup'_le hR _ fun k hk ↦ ?_
      have hkM : f k x = M := (mem_activeMaxSet_iff.1 hk).2
      have hdiv_num : ((R.sup' hR fun j ↦ f j (x + t • g)) / t - M / t) * t =
          (R.sup' hR fun j ↦ f j (x + t • g)) - M := by
        rw [sub_mul, div_mul_cancel₀ _ ht0.ne', div_mul_cancel₀ _ ht0.ne']
      have hle : f k (x + t • g) ≤ R.sup' hR (fun j ↦ f j (x + t • g)) :=
        Finset.le_sup' (fun j ↦ f j (x + t • g)) hk
      rw [div_le_iff₀ ht0, hdiv_num]
      linarith
  rw [hquot, Real.dist_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · have ⟨k₀, hk₀, hmax⟩ := Finset.exists_mem_eq_sup' hR d
    have h1 := (abs_lt.1 (hkt k₀ hk₀)).1
    have h2 : (f k₀ (x + t • g) - f k₀ x) / t ≤
        R.sup' hR (fun k ↦ (f k (x + t • g) - f k x) / t) :=
      Finset.le_sup' (fun k ↦ (f k (x + t • g) - f k x) / t) hk₀
    linarith
  · rw [sub_lt_iff_lt_add, Finset.sup'_lt_iff]
    intro k hk
    have h1 := (abs_lt.1 (hkt k hk)).2
    have h2 : d k ≤ R.sup' hR d := Finset.le_sup' d hk
    linarith

private lemma finset_univ_fin2_sup' (g : Fin 2 → ℝ) :
    (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty g = max (g 0) (g 1) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty g fun i _ ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup' g (Finset.mem_univ 0)) (Finset.le_sup' g (Finset.mem_univ 1))

end FinsetMaxHelpers

section FinsetMaxCalculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Finite pointwise maximum rule (Property 3 of Demyanov–Rubinov)**: for a nonempty finite
family `{f i}_{i ∈ s}` of functions quasidifferentiable at `x ∈ Ω`, with active set
`R := activeMaxSet s hs f x`, the pointwise maximum `z ↦ s.sup' hs (fun i ↦ f i z)` has
quasidifferential `[convexHull ℝ (⋃ k ∈ R, (U k - ∑ i ∈ R.erase k, V i)), ∑ k ∈ R, V k]` at `x`. -/
theorem HasQuasidifferentialAt.finset_sup' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (hs : s.Nonempty) {Ω : Set E} {f : ι → E → ℝ} {x : E} {U V : ι → Set E}
    (h : ∀ i ∈ s, HasQuasidifferentialAt Ω (f i) x (U i) (V i)) :
    let R := activeMaxSet s hs f x
    HasQuasidifferentialAt Ω (fun z ↦ s.sup' hs (fun i ↦ f i z)) x
      (convexHull ℝ (⋃ k ∈ R, (U k - ∑ i ∈ R.erase k, V i))) (∑ k ∈ R, V k) := by
  intro R
  have hR : R.Nonempty := activeMaxSet_nonempty s hs f x
  let C : ι → Set E := fun k ↦ U k - ∑ i ∈ R.erase k, V i
  have hC_ne : ∀ k ∈ R, (C k).Nonempty := by
    intro k hk
    have hks : k ∈ s := activeMaxSet_subset s hs f x hk
    refine (h k hks).sub_nonempty.sub (nonempty_finset_sum (R.erase k) fun i hi ↦ ?_)
    exact (h i (activeMaxSet_subset s hs f x (Finset.mem_of_mem_erase hi))).super_nonempty
  have hC_comp : ∀ k ∈ R, IsCompact (C k) := by
    intro k hk
    have hks : k ∈ s := activeMaxSet_subset s hs f x hk
    rw [show C k = U k + -(∑ i ∈ R.erase k, V i) by simp [C, sub_eq_add_neg]]
    refine (h k hks).isCompact_sub.add (isCompact_finset_sum (R.erase k) fun i hi ↦ ?_).neg
    exact (h i (activeMaxSet_subset s hs f x (Finset.mem_of_mem_erase hi))).isCompact_super
  have hC_conv : ∀ k ∈ R, Convex ℝ (C k) := by
    intro k hk
    have hks : k ∈ s := activeMaxSet_subset s hs f x hk
    refine (h k hks).convex_sub.sub (convex_finset_sum (R.erase k) fun i hi ↦ ?_)
    exact (h i (activeMaxSet_subset s hs f x (Finset.mem_of_mem_erase hi))).convex_super
  have hlip := isLocallyLipschitzAt_finset_sup' s hs fun i hi ↦ (h i hi).locallyLipschitzAt
  have ⟨i₀, hi₀⟩ := hs
  have ⟨k₀, hk₀⟩ := hR
  refine ⟨(h i₀ hi₀).isOpen_domain, (h i₀ hi₀).mem_domain, hlip,
    (hC_ne k₀ hk₀).mono ((Set.subset_biUnion_of_mem hk₀).trans (subset_convexHull ℝ _)),
    nonempty_finset_sum R fun i hi ↦ (h i (activeMaxSet_subset s hs f x hi)).super_nonempty,
    isCompact_convexHull_biUnion R hC_ne hC_comp hC_conv,
    isCompact_finset_sum R fun i hi ↦ (h i (activeMaxSet_subset s hs f x hi)).isCompact_super,
    convex_convexHull ℝ _,
    convex_finset_sum R fun i hi ↦ (h i (activeMaxSet_subset s hs f x hi)).convex_super,
    fun g ↦ ?_⟩
  have hdir := hasDirDerivAt_finset_sup' s hs
    (fun i hi ↦ (h i hi).locallyLipschitzAt)
    (fun i hi ↦ (h i hi).hasDirDerivAt g)
  have hsup_eq : dirSup (convexHull ℝ (⋃ k ∈ R, C k)) g + dirInf (∑ i ∈ R, V i) g =
      R.sup' hR (fun k ↦ dirSup (U k) g + dirInf (V k) g) := by
    rw [dirSup_convexHull_biUnion R hR hC_ne hC_comp g,
      dirInf_finset_sum R
        (fun i hi ↦ (h i (activeMaxSet_subset s hs f x hi)).super_nonempty)
        (fun i hi ↦ (h i (activeMaxSet_subset s hs f x hi)).isCompact_super) g]
    have hCk_sup : ∀ k ∈ R,
        dirSup (C k) g = dirSup (U k) g - ∑ i ∈ R.erase k, dirInf (V i) g := by
      intro k hk
      have hks : k ∈ s := activeMaxSet_subset s hs f x hk
      have her_ne := nonempty_finset_sum (R.erase k) fun i hi ↦
        (h i (activeMaxSet_subset s hs f x (Finset.mem_of_mem_erase hi))).super_nonempty
      have her_comp := isCompact_finset_sum (R.erase k) fun i hi ↦
        (h i (activeMaxSet_subset s hs f x (Finset.mem_of_mem_erase hi))).isCompact_super
      rw [show C k = U k - ∑ i ∈ R.erase k, V i from rfl,
        dirSup_sub (h k hks).sub_nonempty (h k hks).isCompact_sub her_ne her_comp g,
        dirInf_finset_sum (R.erase k)
          (fun i hi ↦
            (h i (activeMaxSet_subset s hs f x (Finset.mem_of_mem_erase hi))).super_nonempty)
          (fun i hi ↦
            (h i (activeMaxSet_subset s hs f x (Finset.mem_of_mem_erase hi))).isCompact_super) g]
    refine le_antisymm ?_ ?_
    · have hsub : R.sup' hR (fun k ↦ dirSup (C k) g) ≤
          (R.sup' hR fun k ↦ dirSup (U k) g + dirInf (V k) g) - ∑ i ∈ R, dirInf (V i) g := by
        refine Finset.sup'_le hR _ fun k hk ↦ ?_
        rw [hCk_sup k hk, ← Finset.add_sum_erase R (fun i ↦ dirInf (V i) g) hk]
        have hle := Finset.le_sup' (fun j ↦ dirSup (U j) g + dirInf (V j) g) hk
        linarith
      linarith
    · refine Finset.sup'_le hR _ fun k hk ↦ ?_
      have hle : dirSup (C k) g ≤ R.sup' hR (fun j ↦ dirSup (C j) g) :=
        Finset.le_sup' (fun j ↦ dirSup (C j) g) hk
      rw [hCk_sup k hk] at hle
      rw [← Finset.add_sum_erase R (fun i ↦ dirInf (V i) g) hk]
      linarith
  rw [hsup_eq]; exact hdir

/-- Closure of `IsQuasidifferentiableAt` under finite pointwise maxima. -/
theorem IsQuasidifferentiableAt.finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {Ω : Set E} {f : ι → E → ℝ} {x : E}
    (h : ∀ i ∈ s, IsQuasidifferentiableAt Ω (f i) x) :
    IsQuasidifferentiableAt Ω (fun z ↦ s.sup' hs (fun i ↦ f i z)) x := by
  classical
  let U : ι → Set E := fun i ↦ if hi : i ∈ s then (h i hi).choose else {0}
  let V : ι → Set E := fun i ↦ if hi : i ∈ s then (h i hi).choose_spec.choose else {0}
  have hUV : ∀ i ∈ s, HasQuasidifferentialAt Ω (f i) x (U i) (V i) := by
    intro i hi
    simp only [U, V, dite_eq_left_of_eq_true (eq_true hi)]
    exact (h i hi).choose_spec.choose_spec
  exact (HasQuasidifferentialAt.finset_sup' s hs hUV).isQuasidifferentiableAt

/-- Binary pointwise maximum rule for quasidifferentials: `z ↦ max (f₁ z) (f₂ z)`. -/
theorem HasQuasidifferentialAt.sup {Ω : Set E} {f₁ f₂ : E → ℝ} {x : E}
    {U₁ V₁ U₂ V₂ : Set E}
    (h₁ : HasQuasidifferentialAt Ω f₁ x U₁ V₁)
    (h₂ : HasQuasidifferentialAt Ω f₂ x U₂ V₂) :
    HasQuasidifferentialAt Ω (fun z ↦ max (f₁ z) (f₂ z)) x
      (if f₂ x < f₁ x then U₁
        else if f₁ x < f₂ x then U₂
        else convexHull ℝ ((U₁ - V₂) ∪ (U₂ - V₁)))
      (if f₂ x < f₁ x then V₁
        else if f₁ x < f₂ x then V₂
        else V₁ + V₂) := by
  let f : Fin 2 → E → ℝ := ![f₁, f₂]
  let U : Fin 2 → Set E := ![U₁, U₂]
  let V : Fin 2 → Set E := ![V₁, V₂]
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin 2)), HasQuasidifferentialAt Ω (f i) x (U i) (V i) := by
    intro i _; fin_cases i <;> assumption
  have hsup := HasQuasidifferentialAt.finset_sup' Finset.univ Finset.univ_nonempty hf
  dsimp only at hsup
  have hfun : (fun z ↦ (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty (fun i ↦ f i z)) =
      fun z ↦ max (f₁ z) (f₂ z) := by
    ext z; exact finset_univ_fin2_sup' (fun i ↦ f i z)
  rw [hfun] at hsup
  rcases lt_trichotomy (f₂ x) (f₁ x) with h21 | heq | h12
  · simp only [h21, ↓reduceIte]
    have hR : activeMaxSet Finset.univ Finset.univ_nonempty f x = {0} := by
      ext i
      rw [mem_activeMaxSet_iff, finset_univ_fin2_sup']
      fin_cases i
      · simp [f, max_eq_left h21.le]
      · simp [f, max_eq_left h21.le, h21.ne]
    rw [hR] at hsup
    simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Finset.erase_singleton,
      Finset.sum_empty, Finset.sum_singleton, sub_zero, U, V, Matrix.cons_val_zero] at hsup
    rwa [h₁.convex_sub.convexHull_eq] at hsup
  · have hnot1 : ¬ f₂ x < f₁ x := by linarith
    have hnot2 : ¬ f₁ x < f₂ x := by linarith
    simp only [hnot1, hnot2, ↓reduceIte]
    have hR : activeMaxSet Finset.univ Finset.univ_nonempty f x = Finset.univ := by
      ext i
      rw [mem_activeMaxSet_iff, finset_univ_fin2_sup']
      fin_cases i <;> simp [f, heq]
    rw [hR] at hsup
    have her0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have her1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    have hunion : (⋃ k ∈ (Finset.univ : Finset (Fin 2)),
        (U k - ∑ i ∈ (Finset.univ : Finset (Fin 2)).erase k, V i)) = (U₁ - V₂) ∪ (U₂ - V₁) := by
      ext z; simp [Fin.exists_fin_two, her0, her1, U, V]
    have hsum : (∑ k ∈ (Finset.univ : Finset (Fin 2)), V k) = V₁ + V₂ := by
      simp [Fin.sum_univ_two, V]
    rwa [hunion, hsum] at hsup
  · have hnot1 : ¬ f₂ x < f₁ x := by linarith
    simp only [hnot1, h12, ↓reduceIte]
    have hR : activeMaxSet Finset.univ Finset.univ_nonempty f x = {1} := by
      ext i
      rw [mem_activeMaxSet_iff, finset_univ_fin2_sup']
      fin_cases i
      · simp [f, max_eq_right h12.le, h12.ne]
      · simp [f, max_eq_right h12.le]
    rw [hR] at hsup
    simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Finset.erase_singleton,
      Finset.sum_empty, Finset.sum_singleton, sub_zero, U, V, Matrix.cons_val_one,
      Matrix.cons_val_zero] at hsup
    rwa [h₂.convex_sub.convexHull_eq] at hsup

/-- Closure of `IsQuasidifferentiableAt` under binary pointwise maximum. -/
theorem IsQuasidifferentiableAt.sup {Ω : Set E} {f₁ f₂ : E → ℝ} {x : E}
    (h₁ : IsQuasidifferentiableAt Ω f₁ x) (h₂ : IsQuasidifferentiableAt Ω f₂ x) :
    IsQuasidifferentiableAt Ω (fun z ↦ max (f₁ z) (f₂ z)) x :=
  let ⟨_, _, h₁'⟩ := h₁; let ⟨_, _, h₂'⟩ := h₂; (h₁'.sup h₂').isQuasidifferentiableAt

private lemma finset_inf'_eq_neg_sup'_neg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (g : ι → ℝ) : s.inf' hs g = -s.sup' hs (fun i ↦ -g i) := by
  refine le_antisymm ?_ ?_
  · rw [le_neg]
    refine Finset.sup'_le hs _ fun i hi ↦ ?_
    exact neg_le_neg (Finset.inf'_le g hi)
  · refine Finset.le_inf' hs _ fun i hi ↦ ?_
    have hle : -g i ≤ s.sup' hs (fun j ↦ -g j) := Finset.le_sup' (fun j ↦ -g j) hi
    linarith

/-- **Dual finite pointwise minimum rule**: for a nonempty finite family `{f i}_{i ∈ s}` of
functions quasidifferentiable at `x ∈ Ω`, with active minimizer set `Q := activeMinSet s hs f x`,
the pointwise minimum `z ↦ s.inf' hs (fun i ↦ f i z)` has quasidifferential
`[∑ k ∈ Q, U k, convexHull ℝ (⋃ k ∈ Q, (V k - ∑ i ∈ Q.erase k, U i))]` at `x`. -/
theorem HasQuasidifferentialAt.finset_inf' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (hs : s.Nonempty) {Ω : Set E} {f : ι → E → ℝ} {x : E} {U V : ι → Set E}
    (h : ∀ i ∈ s, HasQuasidifferentialAt Ω (f i) x (U i) (V i)) :
    let Q := activeMinSet s hs f x
    HasQuasidifferentialAt Ω (fun z ↦ s.inf' hs (fun i ↦ f i z)) x
      (∑ k ∈ Q, U k) (convexHull ℝ (⋃ k ∈ Q, (V k - ∑ i ∈ Q.erase k, U i))) := by
  intro Q
  have hneg_sup := (HasQuasidifferentialAt.finset_sup' s hs (fun i hi ↦ (h i hi).neg)).neg
  have hfun : (-fun z ↦ s.sup' hs fun i ↦ (-f i) z) = fun z ↦ s.inf' hs (fun i ↦ f i z) := by
    ext z; exact (finset_inf'_eq_neg_sup'_neg s hs (fun i ↦ f i z)).symm
  have hR : activeMaxSet s hs (fun i ↦ -f i) x = Q := by
    ext i
    simp only [mem_activeMaxSet_iff, Q, mem_activeMinSet_iff, Pi.neg_apply,
      finset_inf'_eq_neg_sup'_neg]
    exact ⟨fun ⟨his, hEq⟩ ↦ ⟨his, by linarith⟩, fun ⟨his, hEq⟩ ↦ ⟨his, by linarith⟩⟩
  rw [hfun, hR] at hneg_sup
  have hneg_finset_sum : ∀ (t : Finset ι) (W : ι → Set E), -(∑ i ∈ t, -W i) = ∑ i ∈ t, W i := by
    intro t W
    induction t using Finset.induction_on with
    | empty => simp
    | insert a u hau ih =>
      rw [Finset.sum_insert hau, Finset.sum_insert hau, neg_add_rev, add_comm, neg_neg, ih]
  have hV_eq : -convexHull ℝ (⋃ k ∈ Q, (-V k - ∑ i ∈ Q.erase k, -U i)) =
      convexHull ℝ (⋃ k ∈ Q, (V k - ∑ i ∈ Q.erase k, U i)) := by
    have hneg_hull : ∀ A : Set E, -convexHull ℝ A = convexHull ℝ (-A) := by
      intro A
      have hmap :=
        AffineMap.image_convexHull (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E).toAffineEquiv.toAffineMap A
      have himg : ∀ B : Set E,
          ((LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E).toAffineEquiv.toAffineMap '' B) = -B := by
        intro B; ext z; simp [Set.mem_neg]
      rwa [himg, himg] at hmap
    rw [hneg_hull]
    congr 1
    ext z
    simp only [Set.mem_neg, Set.mem_iUnion, exists_prop]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    have hset : -(-V k - ∑ i ∈ Q.erase k, -U i) = V k - ∑ i ∈ Q.erase k, U i := by
      ext w
      simp only [Set.mem_neg, Set.mem_sub]
      constructor
      · rintro ⟨a, ha, b, hb, hab⟩
        have ha' : -a ∈ V k := by simpa using ha
        have hb' : -b ∈ ∑ i ∈ Q.erase k, U i := by
          rw [← hneg_finset_sum]
          exact Set.mem_neg.2 (by rwa [neg_neg])
        refine ⟨-a, ha', -b, hb', ?_⟩
        calc -a - -b = -(a - b) := by abel
          _ = -(-w) := by rw [hab]
          _ = w := neg_neg w
      · rintro ⟨a, ha, b, hb, hab⟩
        have ha' : -a ∈ -V k := by simpa using ha
        have hb' : -b ∈ ∑ i ∈ Q.erase k, -U i := by
          rw [← hneg_finset_sum] at hb
          exact hb
        refine ⟨-a, ha', -b, hb', ?_⟩
        calc -a - -b = -(a - b) := by abel
          _ = -w := by rw [hab]
    rw [← hset, Set.mem_neg]
  rwa [hneg_finset_sum Q U, hV_eq] at hneg_sup

private lemma hasQuasidifferentialAt_abs_aux {Ω : Set E} {f : E → ℝ} {x : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω f x U V) :
    HasQuasidifferentialAt Ω (fun z ↦ |f z|) x
      (if -f x < f x then U
        else if f x < -f x then -V
        else convexHull ℝ ((U + U) ∪ (-V - V)))
      (if -f x < f x then V
        else if f x < -f x then -U
        else V - U) := by
  have hsup := h.sup h.neg
  have hfun : (fun z ↦ max (f z) ((-f) z)) = fun z ↦ |f z| :=
    funext fun z ↦ abs_eq_max_neg.symm
  have hU_eq : U - -U = U + U := sub_neg_eq_add U U
  have hV_eq : V + -U = V - U := (sub_eq_add_neg V U).symm
  change HasQuasidifferentialAt Ω (fun z ↦ max (f z) ((-f) z)) x
    (if -f x < f x then U
      else if f x < -f x then -V
      else convexHull ℝ ((U - -U) ∪ (-V - V)))
    (if -f x < f x then V
      else if f x < -f x then -U
      else V + -U) at hsup
  rwa [hfun, hU_eq, hV_eq] at hsup

/-- Quasidifferential of `z ↦ |f z|` when `0 < f x`. -/
theorem HasQuasidifferentialAt.abs_of_pos {Ω : Set E} {f : E → ℝ} {x : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω f x U V) (hpos : 0 < f x) :
    HasQuasidifferentialAt Ω (fun z ↦ |f z|) x U V := by
  have haux := hasQuasidifferentialAt_abs_aux h
  have hlt : -f x < f x := by linarith
  simpa only [hlt, ↓reduceIte] using haux

/-- Quasidifferential of `z ↦ |f z|` when `f x < 0`. -/
theorem HasQuasidifferentialAt.abs_of_neg {Ω : Set E} {f : E → ℝ} {x : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω f x U V) (hneg : f x < 0) :
    HasQuasidifferentialAt Ω (fun z ↦ |f z|) x (-V) (-U) := by
  have haux := hasQuasidifferentialAt_abs_aux h
  have hnot : ¬ -f x < f x := by linarith
  have hlt : f x < -f x := by linarith
  simpa only [hnot, hlt, ↓reduceIte] using haux

/-- Quasidifferential of `z ↦ |f z|` at a zero-crossing `f x = 0`. -/
theorem HasQuasidifferentialAt.abs_of_zero {Ω : Set E} {f : E → ℝ} {x : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω f x U V) (hz : f x = 0) :
    HasQuasidifferentialAt Ω (fun z ↦ |f z|) x
      (convexHull ℝ ((U + U) ∪ (-V - V))) (V - U) := by
  have haux := hasQuasidifferentialAt_abs_aux h
  have hnot1 : ¬ -f x < f x := by linarith
  have hnot2 : ¬ f x < -f x := by linarith
  simpa only [hnot1, hnot2, ↓reduceIte] using haux

/-- Combined quasidifferential rule for `z ↦ |f z|`. -/
theorem HasQuasidifferentialAt.abs {Ω : Set E} {f : E → ℝ} {x : E} {U V : Set E}
    (h : HasQuasidifferentialAt Ω f x U V) :
    HasQuasidifferentialAt Ω (fun z ↦ |f z|) x
      (if 0 < f x then U
        else if f x < 0 then -V
        else convexHull ℝ ((U + U) ∪ (-V - V)))
      (if 0 < f x then V
        else if f x < 0 then -U
        else V - U) := by
  rcases lt_trichotomy 0 (f x) with hpos | hz | hneg
  · simp only [hpos, ↓reduceIte]; exact h.abs_of_pos hpos
  · have hnot1 : ¬ 0 < f x := by linarith
    have hnot2 : ¬ f x < 0 := by linarith
    simp only [hnot1, hnot2, ↓reduceIte]; exact h.abs_of_zero hz.symm
  · have hnot1 : ¬ 0 < f x := by linarith
    simp only [hnot1, hneg, ↓reduceIte]; exact h.abs_of_neg hneg

/-- Closure of `IsQuasidifferentiableAt` under absolute value `z ↦ |f z|`. -/
theorem IsQuasidifferentiableAt.abs {Ω : Set E} {f : E → ℝ} {x : E}
    (h : IsQuasidifferentiableAt Ω f x) :
    IsQuasidifferentiableAt Ω (fun z ↦ |f z|) x :=
  let ⟨_, _, h'⟩ := h; h'.abs.isQuasidifferentiableAt

end FinsetMaxCalculus

/-! ### Parametric Compact-Maximum Rule (Property 4 / Demyanov–Malozemov / Danskin) -/

section CompactMaxDefs

/-- Parametric supremum envelope `φ(x) = sSup {f x y | y ∈ Y}` over a parameter type `Y`. -/
@[expose] noncomputable def compactMaxEnv {E Y : Type*} (f : E → Y → ℝ) (x : E) : ℝ :=
  sSup ((fun y : Y ↦ f x y) '' Set.univ)

/-- Definitional unfolding of `Optimization.compactMaxEnv`. -/
theorem compactMaxEnv_def {E Y : Type*} (f : E → Y → ℝ) (x : E) :
    compactMaxEnv f x = sSup ((fun y : Y ↦ f x y) '' Set.univ) := rfl

/-- Active maximizer set `R(x) = {y : Y | f x y = compactMaxEnv f x}` of `f x ·` on `Y`. -/
@[expose] def compactMaxActiveSet {E Y : Type*} (f : E → Y → ℝ) (x : E) : Set Y :=
  {y : Y | f x y = compactMaxEnv f x}

/-- Definitional unfolding of `Optimization.compactMaxActiveSet`. -/
theorem compactMaxActiveSet_def {E Y : Type*} (f : E → Y → ℝ) (x : E) :
    compactMaxActiveSet f x = {y : Y | f x y = compactMaxEnv f x} := rfl

/-- Membership characterization for `Optimization.compactMaxActiveSet`. -/
@[simp, grind =] theorem mem_compactMaxActiveSet_iff {E Y : Type*} {f : E → Y → ℝ} {x : E} {y : Y} :
    y ∈ compactMaxActiveSet f x ↔ f x y = compactMaxEnv f x := Iff.rfl

section CompactBounds
variable {E Y : Type*} [TopologicalSpace Y] [CompactSpace Y]

/-- Pointwise upper bound `f x y ≤ compactMaxEnv f x` when `f x` is continuous on compact `Y`. -/
theorem le_compactMaxEnv {f : E → Y → ℝ} {x : E} (hfx : Continuous (f x)) (y : Y) :
    f x y ≤ compactMaxEnv f x :=
  le_csSup (isCompact_univ.image hfx).bddAbove ⟨y, Set.mem_univ y, rfl⟩

/-- Compactness of `compactMaxActiveSet f x` when `f x` is continuous on compact `Y`. -/
theorem isCompact_compactMaxActiveSet {f : E → Y → ℝ} {x : E} (hfx : Continuous (f x)) :
    IsCompact (compactMaxActiveSet f x) :=
  (isClosed_eq hfx continuous_const).isCompact

end CompactBounds

section CompactAttainment
variable {E Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]

/-- Attainment of `compactMaxEnv f x` when `f x` is continuous on a nonempty compact space `Y`. -/
theorem compactMaxEnv_mem_range {f : E → Y → ℝ} {x : E} (hfx : Continuous (f x)) :
    ∃ y : Y, f x y = compactMaxEnv f x := by
  have hmem := (isCompact_univ.image hfx).sSup_mem (Set.univ_nonempty.image _)
  rcases hmem with ⟨y, _, hy⟩
  exact ⟨y, hy⟩

/-- Nonemptiness of `compactMaxActiveSet f x` when `f x` is continuous on nonempty compact `Y`. -/
theorem compactMaxActiveSet_nonempty {f : E → Y → ℝ} {x : E} (hfx : Continuous (f x)) :
    (compactMaxActiveSet f x).Nonempty := by
  obtain ⟨y, hy⟩ := compactMaxEnv_mem_range hfx
  exact ⟨y, hy⟩

end CompactAttainment

end CompactMaxDefs

section CompactMaxHelpers

private lemma isCompact_convexHull_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : Set E} (hG_ne : G.Nonempty)
    (hG_comp : IsCompact G) :
    IsCompact (convexHull ℝ G) := by
  classical
  have : CompactSpace G := isCompact_iff_compactSpace.mp hG_comp
  have : Nonempty G := hG_ne.to_subtype
  let n : ℕ := Module.finrank ℝ E + 1
  let Φ : Convexity.StdSimplex ℝ (Fin n) × (Fin n → G) → E :=
    fun p ↦ ∑ j : Fin n, p.1.weights j • (p.2 j).val
  have hΦ_cont : Continuous Φ := by
    have hw_cont : ∀ j : Fin n,
        Continuous (fun p : Convexity.StdSimplex ℝ (Fin n) × (Fin n → G) ↦ p.1.weights j) :=
      fun j ↦ ((continuous_apply j).comp
        (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous).comp
        continuous_fst
    have hv_cont : ∀ j : Fin n,
        Continuous (fun p : Convexity.StdSimplex ℝ (Fin n) × (Fin n → G) ↦ (p.2 j).val) :=
      fun j ↦ continuous_subtypeVal.comp ((continuous_apply j).comp continuous_snd)
    fun_prop
  have hrange : Set.range Φ = convexHull ℝ G := by
    refine Set.Subset.antisymm ?_ fun u hu ↦ ?_
    · rintro _ ⟨⟨w, v⟩, rfl⟩
      have htot : ∑ j : Fin n, w.weights j = 1 := by
        have ht := w.total
        rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at ht
      exact (convex_convexHull ℝ G).sum_mem (fun j _ ↦ w.weights_nonneg j) htot
        fun j _ ↦ subset_convexHull ℝ G (v j).property
    · rw [convexHull_eq_union] at hu
      simp only [Set.mem_iUnion, exists_prop] at hu
      obtain ⟨t, htG, haff, hut⟩ := hu
      have hcard : Fintype.card t ≤ Fintype.card (Fin n) := by
        simpa [n] using haff.card_le_finrank_succ.trans
          (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
      rw [t.convexHull_eq, Set.mem_ofPred_eq] at hut
      obtain ⟨α, hα_nonneg, hα_sum, hα_comb⟩ := hut
      let g₀ : G := Classical.arbitrary G
      let wFun : Fin n → ℝ := fun j ↦
        if hj : ∃ z : t, emb z = j then α hj.choose.val else 0
      let v : Fin n → G := fun j ↦
        if hj : ∃ z : t, emb z = j then ⟨hj.choose.val, htG hj.choose.property⟩ else g₀
      have hw_nonneg : ∀ j : Fin n, 0 ≤ wFun j := by
        intro j; dsimp only [wFun]; split_ifs with hj
        · exact hα_nonneg _ hj.choose.property
        · exact le_rfl
      have hw_sum : ∑ j : Fin n, wFun j = 1 := by
        have hsum_eq : ∑ j : Fin n, wFun j = ∑ z : t, α z.val := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)),
            Finset.sum_image (fun z₁ _ z₂ _ h ↦ emb.injective h)]
          · refine Finset.sum_congr rfl fun z _ ↦ ?_
            have hex : ∃ z' : t, emb z' = emb z := ⟨z, rfl⟩
            have hch : hex.choose = z := emb.injective hex.choose_spec
            dsimp only [wFun]; rw [dite_eq_left_of_eq_true (eq_true hex), hch]
          · intro j _ hj_not_img
            have hj : ¬∃ z : t, emb z = j := by
              rintro ⟨z, rfl⟩
              exact hj_not_img (Finset.mem_image_of_mem emb (Finset.mem_univ z))
            dsimp only [wFun]; rw [dite_eq_right_of_eq_false (eq_false hj)]
        rw [hsum_eq, Finset.sum_coe_sort t α, hα_sum]
      let w : Convexity.StdSimplex ℝ (Fin n) := ⟨Finsupp.equivFunOnFinite.symm wFun, by
        intro j; exact hw_nonneg j, by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; exact hw_sum⟩
      refine ⟨⟨w, v⟩, ?_⟩
      have hcomb_eq : ∑ j : Fin n, w.weights j • (v j).val = ∑ z : t, α z.val • z.val := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)),
          Finset.sum_image (fun z₁ _ z₂ _ h ↦ emb.injective h)]
        · refine Finset.sum_congr rfl fun z _ ↦ ?_
          have hex : ∃ z' : t, emb z' = emb z := ⟨z, rfl⟩
          have hch : hex.choose = z := emb.injective hex.choose_spec
          have hwz : w.weights (emb z) = α z.val := by
            change wFun (emb z) = α z.val
            dsimp only [wFun]; rw [dite_eq_left_of_eq_true (eq_true hex), hch]
          have hvz : (v (emb z)).val = z.val := by
            dsimp only [v]; rw [dite_eq_left_of_eq_true (eq_true hex), hch]
          rw [hwz, hvz]
        · intro j _ hj_not_img
          have hj : ¬∃ z : t, emb z = j := by
            rintro ⟨z, rfl⟩
            exact hj_not_img (Finset.mem_image_of_mem emb (Finset.mem_univ z))
          have hwj : w.weights j = 0 := by
            change wFun j = 0
            dsimp only [wFun]; rw [dite_eq_right_of_eq_false (eq_false hj)]
          rw [hwj, zero_smul]
      dsimp only [Φ]
      rw [hcomb_eq, Finset.sum_coe_sort t (fun z ↦ α z • z),
        show (∑ i ∈ t, α i • i) = t.centerMass α id from (t.centerMass_eq_of_sum_1 id hα_sum).symm]
      exact hα_comb
  rw [← hrange, ← Set.image_univ]
  exact isCompact_univ.image hΦ_cont

private lemma compactMaxEnv_isLocallyLipschitzAt {E Y : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace Y] [CompactSpace Y]
    [Nonempty Y] {Ω : Set E} (hΩ : IsOpen Ω) {f : E → Y → ℝ} {gradX : E → Y → E}
    (hcont : ContinuousOn (fun p : E × Y ↦ f p.1 p.2) (Ω ×ˢ Set.univ))
    (hgrad : ∀ x ∈ Ω, ∀ y : Y, HasGradientAt (fun z ↦ f z y) (gradX x y) x)
    (hgrad_cont : ContinuousOn (fun p : E × Y ↦ gradX p.1 p.2) (Ω ×ˢ Set.univ))
    {x : E} (hx : x ∈ Ω) :
    VariationalAnalysis.IsLocallyLipschitzAt (compactMaxEnv f) x := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1 hΩ x hx
  set r := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hcball_sub : Metric.closedBall x r ⊆ Ω := by
    intro z hz
    exact hball₀ (lt_of_le_of_lt (Metric.mem_closedBall.1 hz) (half_lt_self hr₀))
  have hK_comp : IsCompact (Metric.closedBall x r ×ˢ (Set.univ : Set Y)) :=
    (isCompact_closedBall x r).prod isCompact_univ
  have hK_ne : (Metric.closedBall x r ×ˢ (Set.univ : Set Y)).Nonempty :=
    ⟨(x, Classical.arbitrary Y), Metric.mem_closedBall_self hr.le, Set.mem_univ _⟩
  have hnorm_cont : ContinuousOn (fun p : E × Y ↦ ‖gradX p.1 p.2‖)
      (Metric.closedBall x r ×ˢ Set.univ) :=
    hgrad_cont.norm.mono (Set.prod_mono hcball_sub Set.Subset.rfl)
  obtain ⟨p₀, _, hp₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hnorm_cont
  set L := ‖gradX p₀.1 p₀.2‖
  refine VariationalAnalysis.isLocallyLipschitzAt_iff.2
    ⟨L, VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
      ⟨norm_nonneg _, Metric.ball x r, Metric.ball_mem_nhds x hr, ?_⟩⟩
  have hle_one : ∀ z₁ z₂ : E, z₁ ∈ Metric.ball x r → z₂ ∈ Metric.ball x r →
      compactMaxEnv f z₂ - compactMaxEnv f z₁ ≤ L * ‖z₂ - z₁‖ := by
    intro z₁ z₂ hz₁ hz₂
    have hz₁_cont : Continuous (f z₁) :=
      hcont.comp_continuous (continuous_const.prodMk continuous_id)
        fun y ↦ ⟨hcball_sub (Metric.ball_subset_closedBall hz₁), Set.mem_univ y⟩
    have hz₂_cont : Continuous (f z₂) :=
      hcont.comp_continuous (continuous_const.prodMk continuous_id)
        fun y ↦ ⟨hcball_sub (Metric.ball_subset_closedBall hz₂), Set.mem_univ y⟩
    obtain ⟨y₂, hy₂⟩ := compactMaxEnv_mem_range hz₂_cont
    rw [← hy₂, sub_le_iff_le_add]
    have hmv : ‖f z₂ y₂ - f z₁ y₂‖ ≤ L * ‖z₂ - z₁‖ := by
      refine (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun z ↦ f z y₂) (f' := fun z ↦ InnerProductSpace.toDual ℝ E (gradX z y₂))
        (fun z hz ↦ (hasGradientAt_iff_hasFDerivAt.1
          (hgrad z (hcball_sub (Metric.ball_subset_closedBall hz)) y₂)).hasFDerivWithinAt)
        (fun z hz ↦ ?_) hz₁ hz₂
      rw [LinearIsometryEquiv.norm_map]
      exact hp₀_max (a := (z, y₂)) ⟨Metric.ball_subset_closedBall hz, Set.mem_univ y₂⟩
    have hdiff_le : f z₂ y₂ - f z₁ y₂ ≤ L * ‖z₂ - z₁‖ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hmv)
    have hz₁_le := le_compactMaxEnv hz₁_cont y₂
    linarith
  intro y hy z hz
  rw [abs_sub_le_iff]
  exact ⟨hle_one z y hz hy, by simpa [norm_sub_rev] using hle_one y z hy hz⟩

private lemma compactMaxEnv_hasDirDerivAt {E Y : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace Y] [CompactSpace Y]
    [Nonempty Y] {Ω : Set E} (hΩ : IsOpen Ω) {f : E → Y → ℝ} {gradX : E → Y → E}
    (hcont : ContinuousOn (fun p : E × Y ↦ f p.1 p.2) (Ω ×ˢ Set.univ))
    (hgrad : ∀ x ∈ Ω, ∀ y : Y, HasGradientAt (fun z ↦ f z y) (gradX x y) x)
    (hgrad_cont : ContinuousOn (fun p : E × Y ↦ gradX p.1 p.2) (Ω ×ˢ Set.univ))
    {x : E} (hx : x ∈ Ω) (g : E) :
    HasDirDerivAt (compactMaxEnv f)
      (dirSup (convexHull ℝ ((fun y ↦ gradX x y) '' compactMaxActiveSet f x)) g) x g := by
  classical
  have hfx_cont : Continuous (f x) :=
    hcont.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨hx, Set.mem_univ y⟩
  have hgx_cont : Continuous (gradX x) :=
    hgrad_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨hx, Set.mem_univ y⟩
  have hR_ne : (compactMaxActiveSet f x).Nonempty := compactMaxActiveSet_nonempty hfx_cont
  have hR_comp : IsCompact (compactMaxActiveSet f x) := isCompact_compactMaxActiveSet hfx_cont
  set G := (fun y ↦ gradX x y) '' compactMaxActiveSet f x
  have hG_ne : G.Nonempty := hR_ne.image _
  have hG_comp : IsCompact G := hR_comp.image hgx_cont
  rw [dirSup_convexHull hG_ne hG_comp g]
  set M := dirSup G g
  obtain ⟨μ₀, ⟨y₀, hy₀R, rfl⟩, hy₀_inner, _⟩ := exists_mem_inner_eq_dirSup hG_ne hG_comp g
  rw [hasDirDerivAt_iff_tendsto, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hlim₀ := hasDirDerivAt_iff_tendsto.1 ((hgrad x hx y₀).hasDirDerivAt g)
    rw [hy₀_inner] at hlim₀
    have hline_cont : ContinuousAt (fun t : ℝ ↦ x + t • g) 0 := by fun_prop
    have hev_mem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • g ∈ Ω :=
      ((by simpa using hline_cont.tendsto : Tendsto (fun t : ℝ ↦ x + t • g) (𝓝 0) (𝓝 x)).mono_left
        nhdsWithin_le_nhds).eventually (hΩ.mem_nhds hx)
    filter_upwards [self_mem_nhdsWithin, hlim₀.eventually (Ioi_mem_nhds ha), hev_mem] with
      t (ht0 : 0 < t) hlt hxtΩ
    have hfxt_cont : Continuous (f (x + t • g)) :=
      hcont.comp_continuous (continuous_const.prodMk continuous_id)
        fun y ↦ ⟨hxtΩ, Set.mem_univ y⟩
    have hle1 : f (x + t • g) y₀ ≤ compactMaxEnv f (x + t • g) := le_compactMaxEnv hfxt_cont y₀
    have heq0 : f x y₀ = compactMaxEnv f x := hy₀R
    have hdiv_le : (f (x + t • g) y₀ - f x y₀) / t ≤
        (compactMaxEnv f (x + t • g) - compactMaxEnv f x) / t :=
      div_le_div_of_nonneg_right (by linarith) ht0.le
    exact lt_of_lt_of_le hlt hdiv_le
  · set ε := (b - M) / 2
    have hε : 0 < ε := half_pos (sub_pos.2 hb)
    have hcover : ∀ y : Y, ∃ (T : ℝ) (V : Set Y), 0 < T ∧ IsOpen V ∧ y ∈ V ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ w ∈ V,
          (f (x + t • g) w - compactMaxEnv f x) / t < M + ε := by
      intro y
      by_cases hyR : y ∈ compactMaxActiveSet f x
      · have hyM : ⟪gradX x y, g⟫ ≤ M :=
          le_csSup (hG_comp.image (continuous_id.inner continuous_const)).bddAbove
            ⟨gradX x y, ⟨y, hyR, rfl⟩, rfl⟩
        have hinner_cont : ContinuousWithinAt (fun p : E × Y ↦ ⟪gradX p.1 p.2, g⟫)
            (Ω ×ˢ Set.univ) (x, y) :=
          (hgrad_cont.inner continuousOn_const) (x, y) ⟨hx, Set.mem_univ y⟩
        have hnhds : {p : E × Y | ⟪gradX p.1 p.2, g⟫ < ⟪gradX x y, g⟫ + ε} ∈
            𝓝[(Ω ×ˢ Set.univ)] (x, y) :=
          hinner_cont (Iio_mem_nhds (lt_add_of_pos_right _ hε))
        rw [nhdsWithin_eq_nhds.2 (hΩ.prod isOpen_univ |>.mem_nhds ⟨hx, Set.mem_univ y⟩),
          nhds_prod_eq, Filter.mem_prod_iff] at hnhds
        obtain ⟨U₁, hU₁, V, hV, hUV⟩ := hnhds
        obtain ⟨δ, hδ, hballδ⟩ := Metric.isOpen_iff.1 hΩ x hx
        obtain ⟨δ₁, hδ₁, hballδ₁⟩ := Metric.mem_nhds_iff.1 hU₁
        obtain ⟨V₀, hV₀V, hV₀open, hyV₀⟩ := mem_nhds_iff.1 hV
        set δ' := min δ δ₁
        have hδ' : 0 < δ' := lt_min hδ hδ₁
        refine ⟨δ' / (‖g‖ + 1), V₀, div_pos hδ' (by positivity), hV₀open, hyV₀, ?_⟩
        intro t ht w hw
        have hline_ball : ∀ s ∈ Set.Icc (0 : ℝ) t, x + s • g ∈ Metric.ball x δ' := by
          intro s hs
          rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hs.1]
          have hst : s * ‖g‖ ≤ t * (‖g‖ + 1) :=
            mul_le_mul hs.2 (by linarith) (norm_nonneg g) ht.1.le
          have htlt : t * (‖g‖ + 1) < δ' := (lt_div_iff₀ (by positivity)).1 ht.2
          linarith
        have hderiv_s : ∀ s ∈ Set.Icc (0 : ℝ) t,
            HasDerivAt (fun τ : ℝ ↦ f (x + τ • g) w) ⟪gradX (x + s • g) w, g⟫ s := by
          intro s hs
          have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • g) g s := by
            simpa using ((hasDerivAt_id s).smul_const g).const_add x
          have hsΩ : x + s • g ∈ Ω :=
            hballδ (Metric.ball_subset_ball (min_le_left _ _) (hline_ball s hs))
          have hg : HasFDerivAt (fun z : E ↦ f z w)
              (InnerProductSpace.toDual ℝ E (gradX (x + s • g) w)) (x + s • g) :=
            (hgrad (x + s • g) hsΩ w).hasFDerivAt
          have hcomp := (hg.comp s hline.hasFDerivAt).hasDerivAt
          simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
        obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ : ℝ ↦ f (x + τ • g) w)
          (fun τ : ℝ ↦ ⟪gradX (x + τ • g) w, g⟫) ht.1
          (fun τ hτ ↦ (hderiv_s τ hτ).continuousAt.continuousWithinAt)
          (fun τ hτ ↦ hderiv_s τ (Set.Ioo_subset_Icc_self hτ))
        rw [zero_smul, add_zero, sub_zero] at hslope
        have hs_mem : (x + s • g, w) ∈ U₁ ×ˢ V :=
          ⟨hballδ₁ (Metric.ball_subset_ball (min_le_right _ _)
            (hline_ball s (Set.Ioo_subset_Icc_self hs))), hV₀V hw⟩
        have hgrad_lt1 : ⟪gradX (x + s • g) w, g⟫ < ⟪gradX x y, g⟫ + ε := hUV hs_mem
        have hgrad_lt : ⟪gradX (x + s • g) w, g⟫ < M + ε := by linarith
        have hfw_le : f x w ≤ compactMaxEnv f x := le_compactMaxEnv hfx_cont w
        have hquot_le : (f (x + t • g) w - compactMaxEnv f x) / t ≤
            (f (x + t • g) w - f x w) / t :=
          div_le_div_of_nonneg_right (by linarith) ht.1.le
        linarith
      · have hy_lt : f x y < compactMaxEnv f x :=
          lt_of_le_of_ne (le_compactMaxEnv hfx_cont y) hyR
        set η := (compactMaxEnv f x - f x y) / 3
        have hη : 0 < η := div_pos (sub_pos.2 hy_lt) (by norm_num)
        have hf_cont : ContinuousWithinAt (fun p : E × Y ↦ f p.1 p.2) (Ω ×ˢ Set.univ) (x, y) :=
          hcont (x, y) ⟨hx, Set.mem_univ y⟩
        have hnhds : {p : E × Y | f p.1 p.2 < f x y + η} ∈ 𝓝[(Ω ×ˢ Set.univ)] (x, y) :=
          hf_cont (Iio_mem_nhds (lt_add_of_pos_right _ hη))
        rw [nhdsWithin_eq_nhds.2 (hΩ.prod isOpen_univ |>.mem_nhds ⟨hx, Set.mem_univ y⟩),
          nhds_prod_eq, Filter.mem_prod_iff] at hnhds
        obtain ⟨U₁, hU₁, V, hV, hUV⟩ := hnhds
        obtain ⟨δ₁, hδ₁, hballδ₁⟩ := Metric.mem_nhds_iff.1 hU₁
        obtain ⟨V₀, hV₀V, hV₀open, hyV₀⟩ := mem_nhds_iff.1 hV
        let T := min (δ₁ / (‖g‖ + 1)) (η / (|M + ε| + 1))
        have hT : 0 < T := lt_min (div_pos hδ₁ (by positivity)) (div_pos hη (by positivity))
        refine ⟨T, V₀, hT, hV₀open, hyV₀, ?_⟩
        intro t ht w hw
        have hxt_ball : x + t • g ∈ Metric.ball x δ₁ := by
          rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.1.le]
          have h1 : t * ‖g‖ ≤ t * (‖g‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) ht.1.le
          have h2 : t * (‖g‖ + 1) < δ₁ :=
            (lt_div_iff₀ (by positivity)).1 (lt_of_lt_of_le ht.2 (min_le_left _ _))
          linarith
        have hmem_prod : (x + t • g, w) ∈ U₁ ×ˢ V := ⟨hballδ₁ hxt_ball, hV₀V hw⟩
        have hft_lt : f (x + t • g) w < f x y + η := hUV hmem_prod
        have hη_def : compactMaxEnv f x - f x y = 3 * η := by dsimp [η]; ring
        have hnum : f (x + t • g) w - compactMaxEnv f x < -2 * η := by linarith
        have ht_bound : t * (|M + ε| + 1) < η :=
          (lt_div_iff₀ (by positivity)).1 (lt_of_lt_of_le ht.2 (min_le_right _ _))
        rw [div_lt_iff₀ ht.1]
        have hneg_abs : -(|M + ε| + 1) ≤ M + ε := by linarith [neg_abs_le (M + ε)]
        nlinarith [ht.1]
    choose T V hT hVopen hyV hbound using hcover
    obtain ⟨sY, hsY_cov⟩ := isCompact_univ.elim_finite_subcover V hVopen
      fun y _ ↦ Set.mem_iUnion.2 ⟨y, hyV y⟩
    have hsY_ne : sY.Nonempty := by
      obtain ⟨y₀⟩ := ‹Nonempty Y›
      obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.1 (hsY_cov (Set.mem_univ y₀))
      exact ⟨y, hy⟩
    set Tmin := sY.inf' hsY_ne T
    have hTmin : 0 < Tmin := (Finset.lt_inf'_iff hsY_ne).2 fun y _ ↦ hT y
    have hline_cont : ContinuousAt (fun t : ℝ ↦ x + t • g) 0 := by fun_prop
    have hev_mem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • g ∈ Ω :=
      ((by simpa using hline_cont.tendsto : Tendsto (fun t : ℝ ↦ x + t • g) (𝓝 0) (𝓝 x)).mono_left
        nhdsWithin_le_nhds).eventually (hΩ.mem_nhds hx)
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hTmin, hev_mem] with
      t (ht0 : 0 < t) htIoo hxtΩ
    have hfxt_cont : Continuous (f (x + t • g)) :=
      hcont.comp_continuous (continuous_const.prodMk continuous_id)
        fun y ↦ ⟨hxtΩ, Set.mem_univ y⟩
    obtain ⟨wt, hwt⟩ := compactMaxEnv_mem_range hfxt_cont
    obtain ⟨y, hy, hwtV⟩ := Set.mem_iUnion₂.1 (hsY_cov (Set.mem_univ wt))
    have htTy : t ∈ Set.Ioo (0 : ℝ) (T y) :=
      ⟨ht0, lt_of_lt_of_le htIoo.2 (Finset.inf'_le T hy)⟩
    rw [← hwt]
    have hlt_eps : (f (x + t • g) wt - compactMaxEnv f x) / t < M + ε := hbound y t htTy wt hwtV
    have heps_lt : M + ε < b := by dsimp [ε]; linarith
    exact lt_trans hlt_eps heps_lt

end CompactMaxHelpers

section CompactMaxCalculus
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]

/-- **Demyanov–Malozemov / Danskin parametric compact-maximum rule (Property 4)**:
for jointly continuous `f : E → Y → ℝ` on `Ω ×ˢ Set.univ` with jointly continuous partial
gradient `gradX : E → Y → E` in `x`, the parametric maximum envelope `compactMaxEnv f` is
quasidifferentiable at every `x ∈ Ω` with quasidifferential
`[convexHull ℝ ((fun y ↦ gradX x y) '' compactMaxActiveSet f x), {0}]`. -/
theorem HasQuasidifferentialAt.compact_max {Ω : Set E} (hΩ : IsOpen Ω) {f : E → Y → ℝ}
    {gradX : E → Y → E}
    (hcont : ContinuousOn (fun p : E × Y ↦ f p.1 p.2) (Ω ×ˢ Set.univ))
    (hgrad : ∀ x ∈ Ω, ∀ y : Y, HasGradientAt (fun z ↦ f z y) (gradX x y) x)
    (hgrad_cont : ContinuousOn (fun p : E × Y ↦ gradX p.1 p.2) (Ω ×ˢ Set.univ))
    {x : E} (hx : x ∈ Ω) :
    HasQuasidifferentialAt Ω (compactMaxEnv f) x
      (convexHull ℝ ((fun y ↦ gradX x y) '' compactMaxActiveSet f x)) {0} := by
  have hfx_cont : Continuous (f x) :=
    hcont.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨hx, Set.mem_univ y⟩
  have hgx_cont : Continuous (gradX x) :=
    hgrad_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨hx, Set.mem_univ y⟩
  have hG_ne : ((fun y ↦ gradX x y) '' compactMaxActiveSet f x).Nonempty :=
    (compactMaxActiveSet_nonempty hfx_cont).image _
  have hG_comp : IsCompact ((fun y ↦ gradX x y) '' compactMaxActiveSet f x) :=
    (isCompact_compactMaxActiveSet hfx_cont).image hgx_cont
  exact ⟨hΩ, hx, compactMaxEnv_isLocallyLipschitzAt hΩ hcont hgrad hgrad_cont hx,
    hG_ne.mono (subset_convexHull ℝ _), Set.singleton_nonempty 0,
    isCompact_convexHull_of_finiteDimensional hG_ne hG_comp, isCompact_singleton,
    convex_convexHull ℝ _, convex_singleton 0,
    fun g ↦ by simpa [dirInf_singleton] using
      compactMaxEnv_hasDirDerivAt hΩ hcont hgrad hgrad_cont hx g⟩

/-- Inf-stationarity characterization for the parametric compact-maximum envelope:
`x ∈ Ω` is inf-stationary for `compactMaxEnv f` if and only if
`0 ∈ convexHull ℝ ((fun y ↦ gradX x y) '' compactMaxActiveSet f x)`. -/
theorem isInfStationaryAt_compactMaxEnv_iff {Ω : Set E} (hΩ : IsOpen Ω) {f : E → Y → ℝ}
    {gradX : E → Y → E}
    (hcont : ContinuousOn (fun p : E × Y ↦ f p.1 p.2) (Ω ×ˢ Set.univ))
    (hgrad : ∀ x ∈ Ω, ∀ y : Y, HasGradientAt (fun z ↦ f z y) (gradX x y) x)
    (hgrad_cont : ContinuousOn (fun p : E × Y ↦ gradX p.1 p.2) (Ω ×ˢ Set.univ))
    {x : E} (hx : x ∈ Ω) :
    IsInfStationaryAt Ω (compactMaxEnv f) x ↔
      (0 : E) ∈ convexHull ℝ ((fun y ↦ gradX x y) '' compactMaxActiveSet f x) := by
  rw [(HasQuasidifferentialAt.compact_max hΩ hcont hgrad hgrad_cont hx).isInfStationaryAt_iff]
  simp

/-- **Chebyshev uniform absolute-deviation envelope rule**: for jointly continuous `r : E → Y → ℝ`
with jointly continuous partial gradient `gradR : E → Y → E` on `Ω ×ˢ Set.univ`, the uniform
deviation `Δ(x) = compactMaxEnv (fun z y ↦ |r z y|) x` is quasidifferentiable at every `x ∈ Ω`
with subdifferential
`convexHull ℝ (((fun y ↦ gradR x y) '' {y | r x y = Δ x}) ∪
  ((fun y ↦ -gradR x y) '' {y | r x y = -Δ x}))`
and superdifferential `{0}`. -/
theorem HasQuasidifferentialAt.compact_abs_max {Ω : Set E} (hΩ : IsOpen Ω) {r : E → Y → ℝ}
    {gradR : E → Y → E}
    (hcont : ContinuousOn (fun p : E × Y ↦ r p.1 p.2) (Ω ×ˢ Set.univ))
    (hgrad : ∀ x ∈ Ω, ∀ y : Y, HasGradientAt (fun z ↦ r z y) (gradR x y) x)
    (hgrad_cont : ContinuousOn (fun p : E × Y ↦ gradR p.1 p.2) (Ω ×ˢ Set.univ))
    {x : E} (hx : x ∈ Ω) :
    let Δ := compactMaxEnv (fun z y ↦ |r z y|) x
    HasQuasidifferentialAt Ω (compactMaxEnv (fun z y ↦ |r z y|)) x
      (convexHull ℝ (((fun y ↦ gradR x y) '' {y : Y | r x y = Δ}) ∪
        ((fun y ↦ -gradR x y) '' {y : Y | r x y = -Δ}))) {0} := by
  intro Δ
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let f' : E → Y × Bool → ℝ := fun z yb ↦ sgn yb.2 * r z yb.1
  let grad' : E → Y × Bool → E := fun z yb ↦ sgn yb.2 • gradR z yb.1
  have hsgn_cont : Continuous (fun p : E × (Y × Bool) ↦ sgn p.2.2) := by
    change Continuous (sgn ∘ Prod.snd ∘ Prod.snd)
    exact continuous_of_discreteTopology.comp (continuous_snd.comp continuous_snd)
  have hf'_cont : ContinuousOn (fun p : E × (Y × Bool) ↦ f' p.1 p.2) (Ω ×ˢ Set.univ) :=
    hsgn_cont.continuousOn.mul
      (hcont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        (fun p hp ↦ ⟨hp.1, Set.mem_univ _⟩))
  have hgrad'_spec : ∀ z ∈ Ω, ∀ yb : Y × Bool,
      HasGradientAt (fun w ↦ f' w yb) (grad' z yb) z := by
    intro z hz ⟨y, b⟩
    cases b
    · rw [hasGradientAt_iff_hasFDerivAt]
      have hneg : HasFDerivAt (fun w ↦ -r w y)
          (-(InnerProductSpace.toDual ℝ E (gradR z y))) z :=
        (hgrad z hz y).hasFDerivAt.neg
      simpa [f', grad', sgn] using hneg
    · simpa [f', grad', sgn] using hgrad z hz y
  have hgrad'_cont : ContinuousOn (fun p : E × (Y × Bool) ↦ grad' p.1 p.2) (Ω ×ˢ Set.univ) :=
    hsgn_cont.continuousOn.smul
      (hgrad_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        (fun p hp ↦ ⟨hp.1, Set.mem_univ _⟩))
  have hmain := HasQuasidifferentialAt.compact_max hΩ hf'_cont hgrad'_spec hgrad'_cont hx
  have henv_eq_on : ∀ z ∈ Ω, compactMaxEnv f' z = compactMaxEnv (fun w y ↦ |r w y|) z := by
    intro z hz
    have hrz_cont : Continuous (r z) :=
      hcont.comp_continuous (continuous_const.prodMk continuous_id)
        fun y ↦ ⟨hz, Set.mem_univ y⟩
    have hf'_z_cont : Continuous (f' z) :=
      hf'_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun yb ↦ ⟨hz, Set.mem_univ yb⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.univ_nonempty.image _) ?_
      rintro _ ⟨⟨y, b⟩, _, rfl⟩
      have hle_abs : f' z (y, b) ≤ |r z y| := by
        cases b <;> simp only [f', sgn, Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul]
        · exact neg_le_abs (r z y)
        · exact le_abs_self (r z y)
      exact hle_abs.trans (le_compactMaxEnv (f := fun w y ↦ |r w y|) hrz_cont.abs y)
    · refine csSup_le (Set.univ_nonempty.image _) ?_
      rintro _ ⟨y, _, rfl⟩
      change |r z y| ≤ compactMaxEnv f' z
      rcases le_total 0 (r z y) with hnonneg | hnonpos
      · have heq : |r z y| = f' z (y, true) := by
          simp [f', sgn, _root_.abs_of_nonneg hnonneg]
        rw [heq]
        exact le_compactMaxEnv hf'_z_cont (y, true)
      · have heq : |r z y| = f' z (y, false) := by
          simp [f', sgn, _root_.abs_of_nonpos hnonpos]
        rw [heq]
        exact le_compactMaxEnv hf'_z_cont (y, false)
  have hcongr_env : compactMaxEnv f' =ᶠ[𝓝 x] compactMaxEnv (fun w y ↦ |r w y|) :=
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) henv_eq_on
  have hΔ_eq : compactMaxEnv f' x = Δ := henv_eq_on x hx
  have hset_eq : ((fun yb : Y × Bool ↦ grad' x yb) '' compactMaxActiveSet f' x) =
      ((fun y ↦ gradR x y) '' {y : Y | r x y = Δ}) ∪
        ((fun y ↦ -gradR x y) '' {y : Y | r x y = -Δ}) := by
    ext v
    simp only [Set.mem_image, mem_compactMaxActiveSet_iff, hΔ_eq, Prod.exists, Bool.exists_bool,
      f', grad', sgn, Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul, neg_one_smul,
      one_smul, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨hrn, rfl⟩ | ⟨hrp, rfl⟩⟩
      · exact Or.inr ⟨y, by linarith, rfl⟩
      · exact Or.inl ⟨y, hrp, rfl⟩
    · rintro (⟨y, hrp, rfl⟩ | ⟨y, hrn, rfl⟩)
      · exact ⟨y, Or.inr ⟨hrp, rfl⟩⟩
      · exact ⟨y, Or.inl ⟨by linarith, rfl⟩⟩
  rw [hset_eq] at hmain
  exact hmain.congr_of_eventuallyEq hcongr_env

end CompactMaxCalculus

/-! ### Affine Leaky ReLU Quasidifferential -/

section AffineLeakyRelu
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Affine Leaky ReLU activation `ℓ_{α, a, b}(x) = max (α * (⟪a, x⟫ + b)) (⟪a, x⟫ + b)` on a real
inner product space `E`. -/
@[expose] def affineLeakyRelu (α : ℝ) (a : E) (b : ℝ) (x : E) : ℝ :=
  max (α * (⟪a, x⟫ + b)) (⟪a, x⟫ + b)

/-- Definitional unfolding of `Optimization.affineLeakyRelu`. -/
theorem affineLeakyRelu_def (α : ℝ) (a : E) (b : ℝ) (x : E) :
    affineLeakyRelu α a b x = max (α * (⟪a, x⟫ + b)) (⟪a, x⟫ + b) := rfl

/-- Evaluation lemma for `Optimization.affineLeakyRelu`. -/
@[simp, grind =] theorem affineLeakyRelu_apply (α : ℝ) (a : E) (b : ℝ) (x : E) :
    affineLeakyRelu α a b x = max (α * (⟪a, x⟫ + b)) (⟪a, x⟫ + b) := rfl

section AffineLeakyReluHilbert
variable [CompleteSpace E]

/-- Exact quasidifferential of `affineLeakyRelu α a b` at every point `x` of a real Hilbert space
`E`, with superdifferential `{0}` and subdifferential `{a}` when `(1 - α) * (⟪a, x⟫ + b) > 0`,
`{α • a}` when `(1 - α) * (⟪a, x⟫ + b) < 0`, and `convexHull ℝ {α • a, a}` on the kink hyperplane
`(1 - α) * (⟪a, x⟫ + b) = 0`. -/
theorem hasQuasidifferentialAt_affineLeakyRelu (α : ℝ) (a : E) (b : ℝ) (x : E) :
    HasQuasidifferentialAt Set.univ (affineLeakyRelu α a b) x
      (if 0 < (1 - α) * (⟪a, x⟫ + b) then {a}
        else if (1 - α) * (⟪a, x⟫ + b) < 0 then {α • a}
        else convexHull ℝ {α • a, a}) {0} := by
  have hg : HasGradientAt (fun z : E ↦ ⟪a, z⟫ + b) a x := by
    have hlin : HasGradientAt (fun z : E ↦ ⟪a, z⟫) a x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hdual : InnerProductSpace.toDual ℝ E a = innerSL ℝ a := by
        ext v; simp [InnerProductSpace.toDual_apply_apply]
      rw [hdual]
      exact (innerSL ℝ a).hasFDerivAt
    exact hlin.add_const b
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt (fun z : E ↦ ⟪a, z⟫ + b) x :=
    VariationalAnalysis.isLocallyLipschitzAt_iff.2
      ⟨‖a‖, VariationalAnalysis.isLocallyLipschitzWithAt_iff.2
        ⟨norm_nonneg a, Set.univ, Filter.univ_mem, fun y _ z _ ↦ by
          change |(⟪a, y⟫ + b) - (⟪a, z⟫ + b)| ≤ ‖a‖ * ‖y - z‖
          calc |(⟪a, y⟫ + b) - (⟪a, z⟫ + b)|
              = |⟪a, y⟫ - ⟪a, z⟫| := by ring_nf
            _ = |⟪a, y - z⟫| := by rw [← inner_sub_right]
            _ ≤ ‖a‖ * ‖y - z‖ := abs_real_inner_le_norm a (y - z)⟩⟩
  have hbase : HasQuasidifferentialAt Set.univ (fun z : E ↦ ⟪a, z⟫ + b) x {a} {0} :=
    hasQuasidifferentialAt_singleton_sub_of_hasGradientAt isOpen_univ (Set.mem_univ x) hlip hg
  have hscaled : HasQuasidifferentialAt Set.univ (fun z : E ↦ α * (⟪a, z⟫ + b)) x {α • a} {0} := by
    have hfun : (α • fun z : E ↦ ⟪a, z⟫ + b) = fun z : E ↦ α * (⟪a, z⟫ + b) := rfl
    rw [← hfun]
    by_cases hα : 0 ≤ α
    · simpa only [Set.smul_set_singleton, smul_zero] using hbase.smul_of_nonneg hα
    · have hsuper := hasQuasidifferentialAt_singleton_super_of_hasGradientAt
        isOpen_univ (Set.mem_univ x) hlip hg
      simpa only [Set.smul_set_singleton, smul_zero] using hsuper.smul_of_neg (lt_of_not_ge hα)
  have hsup := hscaled.sup hbase
  have hfun : (fun z : E ↦ max (α * (⟪a, z⟫ + b)) (⟪a, z⟫ + b)) = affineLeakyRelu α a b := rfl
  have hdiff : (⟪a, x⟫ + b) - α * (⟪a, x⟫ + b) = (1 - α) * (⟪a, x⟫ + b) := by ring
  rw [hfun] at hsup
  rcases lt_trichotomy 0 ((1 - α) * (⟪a, x⟫ + b)) with hpos | heq | hneg
  · have hnot : ¬ (⟪a, x⟫ + b) < α * (⟪a, x⟫ + b) := by linarith
    have hlt : α * (⟪a, x⟫ + b) < ⟪a, x⟫ + b := by linarith
    simpa only [hpos, hnot, hlt, ↓reduceIte] using hsup
  · have hnot1 : ¬ 0 < (1 - α) * (⟪a, x⟫ + b) := by linarith
    have hnot2 : ¬ (1 - α) * (⟪a, x⟫ + b) < 0 := by linarith
    have hnot3 : ¬ (⟪a, x⟫ + b) < α * (⟪a, x⟫ + b) := by linarith
    have hnot4 : ¬ α * (⟪a, x⟫ + b) < ⟪a, x⟫ + b := by linarith
    simp only [hnot1, hnot2, hnot3, hnot4, ↓reduceIte, Set.sub_singleton, sub_zero, Set.image_id',
      Set.singleton_add_singleton, add_zero] at hsup ⊢
    exact hsup
  · have hnot1 : ¬ 0 < (1 - α) * (⟪a, x⟫ + b) := by linarith
    have hlt : ⟪a, x⟫ + b < α * (⟪a, x⟫ + b) := by linarith
    simpa only [hnot1, hneg, hlt, ↓reduceIte] using hsup

/-- At a kink point `⟪a, x⟫ + b = 0` with `a ≠ 0`, `affineLeakyRelu α a b` is inf-stationary if
and only if `α ≤ 0`. -/
theorem isInfStationaryAt_affineLeakyRelu_iff_of_inner_add_eq_zero {α : ℝ} {a x : E} {b : ℝ}
    (ha : a ≠ 0) (hx : ⟪a, x⟫ + b = 0) :
    IsInfStationaryAt Set.univ (affineLeakyRelu α a b) x ↔ α ≤ 0 := by
  have hq := hasQuasidifferentialAt_affineLeakyRelu α a b x
  have hprod : (1 - α) * (⟪a, x⟫ + b) = 0 := by rw [hx, mul_zero]
  simp only [hprod, lt_irrefl, ↓reduceIte] at hq
  rw [hq.isInfStationaryAt_iff]
  simp only [Set.neg_singleton, neg_zero, Set.singleton_subset_iff]
  constructor
  · intro h0
    rw [convexHull_pair] at h0
    rcases h0 with ⟨s, t, hs, ht, hst, hcomb⟩
    have hcoeff : (s * α + t) • a = 0 := by
      calc (s * α + t) • a = s • (α • a) + t • a := by rw [add_smul, mul_smul]
        _ = 0 := hcomb
    have hsum0 : s * α + t = 0 := (smul_eq_zero.1 hcoeff).resolve_right ha
    by_contra hpos
    push Not at hpos
    rcases eq_or_lt_of_le hs with rfl | hspos
    · linarith
    · have hsa : 0 < s * α := mul_pos hspos hpos
      linarith
  · intro hα
    by_cases hα0 : α = 0
    · subst hα0; rw [zero_smul]; exact subset_convexHull ℝ _ (by simp)
    · have hαlt : α < 0 := lt_of_le_of_ne hα hα0
      have h1α : 0 < 1 - α := by linarith
      have hnegα : 0 < -α := neg_pos.2 hαlt
      rw [convexHull_pair]
      refine ⟨1 / (1 - α), -α / (1 - α), by positivity, by positivity, ?_, ?_⟩
      · field_simp [h1α.ne']; ring
      · rw [smul_smul, ← add_smul]
        have hnum : 1 / (1 - α) * α + -α / (1 - α) = 0 := by
          field_simp [h1α.ne']; ring
        rw [hnum, zero_smul]

/-- In the strictly increasing regime `0 < α` with `a ≠ 0`, `affineLeakyRelu α a b` has no
inf-stationary points anywhere on `E`. -/
theorem not_isInfStationaryAt_affineLeakyRelu_of_pos {α : ℝ} (hα : 0 < α) {a : E} (ha : a ≠ 0)
    (b : ℝ) (x : E) :
    ¬IsInfStationaryAt Set.univ (affineLeakyRelu α a b) x := by
  by_cases hx : ⟪a, x⟫ + b = 0
  · rw [isInfStationaryAt_affineLeakyRelu_iff_of_inner_add_eq_zero ha hx]; linarith
  · have hq := hasQuasidifferentialAt_affineLeakyRelu α a b x
    rw [hq.isInfStationaryAt_iff]
    simp only [Set.neg_singleton, neg_zero, Set.singleton_subset_iff]
    split_ifs with h1 h2
    · exact fun h0 ↦ ha (Set.mem_singleton_iff.1 h0).symm
    · intro h0
      rcases smul_eq_zero.1 (Set.mem_singleton_iff.1 h0).symm with hα0 | ha0
      · exact hα.ne' hα0
      · exact ha ha0
    · have hprod0 : (1 - α) * (⟪a, x⟫ + b) = 0 := by linarith
      have hα1 : α = 1 := by
        rcases mul_eq_zero.1 hprod0 with h1α | hx0
        · linarith
        · exact absurd hx0 hx
      rw [hα1, one_smul, Set.pair_eq_singleton, convexHull_singleton]
      exact fun h0 ↦ ha (Set.mem_singleton_iff.1 h0).symm

end AffineLeakyReluHilbert

end AffineLeakyRelu

end Optimization
