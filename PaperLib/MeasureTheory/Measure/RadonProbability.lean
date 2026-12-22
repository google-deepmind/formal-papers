module

public import PaperLib.Analysis.ErgodicDualityPrinciple.MeasureDuality
public import PaperLib.MeasureTheory.Group.CompactConvolution.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Weak-* Topology, Compactness, Uniformity, and Pushforwards on `RegularProbabilityMeasure`

This module equips `MeasureTheory.RegularProbabilityMeasure X` (from
`PaperLib.MeasureTheory.Group.CompactConvolution.Basic`) with its canonical weak-* uniform and
topological structures as a scoped API in `MeasureTheory.RegularProbabilityMeasure`, establishes the
closed embedding into `WeakDual ℝ C(X, ℝ)` via the Riesz–Markov–Kakutani theorem, derives
compactness, Hausdorffness, and path-connectedness, characterizes the weak-* uniformity basis
$\eta_{(\mathfrak{f}, \varepsilon)}$, and develops pushforwards, Dirac embeddings, restricted
conditional measures, and Arzelà–Ascoli uniform equicontinuity transfer.

## Main declarations

- `MeasureTheory.RegularProbabilityMeasure.instUniformSpace`: scoped weak-* uniform structure on
  `RegularProbabilityMeasure X` induced by evaluation on `C(X, ℝ)`.
- `MeasureTheory.RegularProbabilityMeasure.toWeakDual`,
  `MeasureTheory.RegularProbabilityMeasure.range_toWeakDual`,
  `MeasureTheory.RegularProbabilityMeasure.isClosedEmbedding_toWeakDual`: closed embedding into
  `WeakDual ℝ C(X, ℝ)` onto positive normalized states for compact Hausdorff Borel spaces.
- `MeasureTheory.RegularProbabilityMeasure.instT2Space`,
  `MeasureTheory.RegularProbabilityMeasure.instCompactSpace`,
  `MeasureTheory.RegularProbabilityMeasure.instPreconnectedSpace`,
  `MeasureTheory.RegularProbabilityMeasure.instPathConnectedSpace`,
  `MeasureTheory.RegularProbabilityMeasure.instConnectedSpace`: scoped topological properties
  (Hausdorffness, compactness via Banach–Alaoglu, and path-connectedness via convexity).
- `MeasureTheory.RegularProbabilityMeasure.weakStarEntourage`,
  `MeasureTheory.RegularProbabilityMeasure.hasBasis_uniformity_weakStarEntourage`: weak-* entourage
  basis $\eta_{(\mathfrak{f}, \varepsilon)}$ indexed by finite sets `s : Finset C(X, ℝ)` and
  `ε > 0`.
- `MeasureTheory.RegularProbabilityMeasure.map`,
  `MeasureTheory.RegularProbabilityMeasure.continuous_map`,
  `MeasureTheory.RegularProbabilityMeasure.uniformContinuous_map`,
  `MeasureTheory.RegularProbabilityMeasure.uniformEquicontinuous_map`: Borel pushforwards of
  regular probability measures and uniform equicontinuity transfer via Arzelà–Ascoli.
- `MeasureTheory.RegularProbabilityMeasure.continuous_dirac`,
  `MeasureTheory.RegularProbabilityMeasure.isClosedEmbedding_dirac`,
  `MeasureTheory.RegularProbabilityMeasure.isUniformEmbedding_dirac`: Dirac closed/uniform
  embedding.
- `MeasureTheory.RegularProbabilityMeasure.restrictDiv`,
  `MeasureTheory.RegularProbabilityMeasure.integral_restrictDiv`: conditioning a regular
  probability measure on a positive-measure Borel subset.

## References

* María Isabel Cortez, Till Hauser, *Induced dynamics and quasifactors for minimal
  equicontinuous actions on Stone spaces*, arXiv:2602.11034 (2026) (source licensed under CC BY
  4.0).
-/

open BoundedContinuousFunction Filter MeasureTheory Set TopologicalSpace Topology UniformSpace
open scoped ENNReal NNReal Topology Uniformity

namespace MeasureTheory.RegularProbabilityMeasure

/-! ### Part 1: Weak-* Uniform Structure and Entourage Basis -/

section WeakStarUniform

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Canonical weak-* uniform structure on `RegularProbabilityMeasure X` induced by the evaluation
map `μ ↦ (f ↦ ∫ x, f x ∂μ.toMeasure)` into `C(X, ℝ) → ℝ` (scoped to prevent orphan global
instances). -/
public noncomputable scoped instance instUniformSpace :
    UniformSpace (RegularProbabilityMeasure X) :=
  UniformSpace.comap
    (fun (μ : RegularProbabilityMeasure X) (f : C(X, ℝ)) ↦ ∫ x, f x ∂μ.toMeasure)
    inferInstance

attribute [local instance] instUniformSpace

/-- The weak-* uniform entourage `η_{(s, ε)}` associated to a finite family `s : Finset C(X, ℝ)`
and tolerance `ε : ℝ`: pairs `(μ, ν)` satisfying `|∫ f dμ - ∫ f dν| ≤ ε` for all `f ∈ s`. -/
public noncomputable def weakStarEntourage (s : Finset C(X, ℝ)) (ε : ℝ) :
    Set (RegularProbabilityMeasure X × RegularProbabilityMeasure X) :=
  {p | ∀ f ∈ s, |∫ x, f x ∂p.1.toMeasure - ∫ x, f x ∂p.2.toMeasure| ≤ ε}

/-- Definitional unfolding of `RegularProbabilityMeasure.weakStarEntourage`. -/
public lemma weakStarEntourage_def (s : Finset C(X, ℝ)) (ε : ℝ) :
    weakStarEntourage s ε =
      {p : RegularProbabilityMeasure X × RegularProbabilityMeasure X |
        ∀ f ∈ s, |∫ x, f x ∂p.1.toMeasure - ∫ x, f x ∂p.2.toMeasure| ≤ ε} := by rfl

/-- Membership criterion for `RegularProbabilityMeasure.weakStarEntourage`. -/
public lemma mem_weakStarEntourage_iff {s : Finset C(X, ℝ)} {ε : ℝ}
    {μ ν : RegularProbabilityMeasure X} :
    (μ, ν) ∈ weakStarEntourage s ε ↔
      ∀ f ∈ s, |∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure| ≤ ε :=
  Iff.rfl

/-- **Weak-* uniformity basis theorem**: the sets `weakStarEntourage s ε` for `s : Finset C(X, ℝ)`
and `0 < ε` form a filter basis for `𝓤 (RegularProbabilityMeasure X)`. -/
public theorem hasBasis_uniformity_weakStarEntourage :
    (𝓤 (RegularProbabilityMeasure X)).HasBasis
      (fun p : Finset C(X, ℝ) × ℝ ↦ 0 < p.2)
      (fun p ↦ weakStarEntourage p.1 p.2) where
  mem_iff' E := by
    classical
    let eval : RegularProbabilityMeasure X → C(X, ℝ) → ℝ :=
      fun μ f ↦ ∫ x, f x ∂μ.toMeasure
    have hU : 𝓤 (RegularProbabilityMeasure X) =
        ⨅ f : C(X, ℝ), Filter.comap
          (fun p : RegularProbabilityMeasure X × RegularProbabilityMeasure X ↦
            (eval p.1 f, eval p.2 f))
          (𝓤 ℝ) := by
      change Filter.comap (Prod.map eval eval) (𝓤 (C(X, ℝ) → ℝ)) = _
      rw [Pi.uniformity, Filter.comap_iInf]
      refine iInf_congr fun f ↦ ?_
      rw [Filter.comap_comap]
      rfl
    rw [hU]
    constructor
    · intro hE
      obtain ⟨I, hIfin, V, hV, hEeq⟩ := Filter.mem_iInf.mp hE
      have hδ : ∀ f : I, ∃ δ : ℝ, 0 < δ ∧
          (fun p : RegularProbabilityMeasure X × RegularProbabilityMeasure X ↦
            (eval p.1 f.val, eval p.2 f.val)) ⁻¹' {ab : ℝ × ℝ | dist ab.1 ab.2 < δ} ⊆ V f := by
        intro f
        obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.mp (hV f)
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_uniformity_dist.mp hW
        exact ⟨δ, hδ_pos, fun p hp ↦ hWV (hδ_sub hp)⟩
      choose δ hδ_pos hδ_sub using hδ
      let s : Finset C(X, ℝ) := hIfin.toFinset
      rcases s.eq_empty_or_nonempty with hs_emp | hs_ne
      · refine ⟨(∅, 1), zero_lt_one, fun p _ ↦ ?_⟩
        rw [hEeq]
        refine Set.mem_iInter.mpr fun f ↦ ?_
        have hmem : f.val ∈ s := hIfin.mem_toFinset.mpr f.property
        rw [hs_emp] at hmem
        simp at hmem
      · let ε : ℝ := s.attach.inf' (Finset.attach_nonempty_iff.mpr hs_ne)
          fun f ↦ δ ⟨f.val, hIfin.mem_toFinset.mp f.property⟩ / 2
        have hε_pos : 0 < ε := by
          rw [Finset.lt_inf'_iff]
          intro f _
          exact half_pos (hδ_pos _)
        refine ⟨(s, ε), hε_pos, fun p hp ↦ ?_⟩
        rw [hEeq]
        refine Set.mem_iInter.mpr fun f ↦ ?_
        apply hδ_sub f
        rw [Set.mem_preimage, Set.mem_ofPred_eq, Real.dist_eq]
        have hf_s : f.val ∈ s := hIfin.mem_toFinset.mpr f.property
        have hp' : |eval p.1 f.val - eval p.2 f.val| ≤ ε := hp f.val hf_s
        have hle : ε ≤ δ f / 2 := by
          have hinf := Finset.inf'_le
            (fun g : {x // x ∈ s} ↦ δ ⟨g.val, hIfin.mem_toFinset.mp g.property⟩ / 2)
            (Finset.mem_attach s ⟨f.val, hf_s⟩)
          simpa using hinf
        have hlt : δ f / 2 < δ f := half_lt_self (hδ_pos f)
        exact (hp'.trans hle).trans_lt hlt
    · rintro ⟨⟨s, ε⟩, hε, hE⟩
      let V : ↥(s : Set C(X, ℝ)) →
          Set (RegularProbabilityMeasure X × RegularProbabilityMeasure X) :=
        fun f ↦ (fun p ↦ (eval p.1 f.val, eval p.2 f.val)) ⁻¹' {ab : ℝ × ℝ | dist ab.1 ab.2 ≤ ε}
      have hmem : weakStarEntourage s ε ∈
          ⨅ f : C(X, ℝ), Filter.comap
            (fun p : RegularProbabilityMeasure X × RegularProbabilityMeasure X ↦
              (eval p.1 f, eval p.2 f))
            (𝓤 ℝ) := by
        refine Filter.mem_iInf.mpr ⟨(s : Set C(X, ℝ)), s.finite_toSet, V, ?_, ?_⟩
        · intro f
          exact Filter.preimage_mem_comap (Metric.uniformity_basis_dist_le.mem_of_mem hε)
        · ext p
          simp [V, weakStarEntourage, eval, Real.dist_eq]
      exact Filter.mem_of_superset hmem hE

/-- Every evaluation map `μ ↦ ∫ x, f x ∂μ.toMeasure` is continuous under the scoped weak-*
topology. -/
public theorem continuous_integral_eval (f : C(X, ℝ)) :
    Continuous (fun μ : RegularProbabilityMeasure X ↦ ∫ x, f x ∂μ.toMeasure) := by
  have huc : UniformContinuous
      (fun (μ : RegularProbabilityMeasure X) (g : C(X, ℝ)) ↦ ∫ x, g x ∂μ.toMeasure) :=
    uniformContinuous_comap
  exact (continuous_apply f).comp huc.continuous

/-- Convergence in the scoped weak-* topology on `RegularProbabilityMeasure X` is equivalent to
pointwise convergence of integrals against all `f : C(X, ℝ)`. -/
public theorem tendsto_iff_forall_integral_tendsto {α : Type*} {l : Filter α}
    {u : α → RegularProbabilityMeasure X} {μ : RegularProbabilityMeasure X} :
    Tendsto u l (𝓝 μ) ↔
      ∀ f : C(X, ℝ),
        Tendsto (fun i ↦ ∫ x, f x ∂(u i).toMeasure) l (𝓝 (∫ x, f x ∂μ.toMeasure)) := by
  let eval : RegularProbabilityMeasure X → C(X, ℝ) → ℝ :=
    fun ν f ↦ ∫ x, f x ∂ν.toMeasure
  change Tendsto u l (@nhds _ (@UniformSpace.toTopologicalSpace _ instUniformSpace) μ) ↔ _
  have htop : @UniformSpace.toTopologicalSpace (RegularProbabilityMeasure X) instUniformSpace =
      TopologicalSpace.induced eval Pi.topologicalSpace := rfl
  rw [htop, nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  rfl

end WeakStarUniform

/-! ### Part 2: Embedding into `WeakDual`, Compactness, Hausdorffness, and Connectedness -/

section WeakDualEmbedding

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]

/-- Embedding of `RegularProbabilityMeasure X` into `WeakDual ℝ C(X, ℝ)` via integration of
continuous real-valued functions. -/
public noncomputable def toWeakDual [OpensMeasurableSpace X]
    (μ : RegularProbabilityMeasure X) : WeakDual ℝ C(X, ℝ) :=
  have := μ.isProbabilityMeasure
  WeakDual.toStrongDual.symm
    (LinearMap.mkContinuous
      { toFun := fun f : C(X, ℝ) ↦ ∫ x, f x ∂μ.toMeasure
        map_add' := fun f g ↦ integral_add
          (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        map_smul' := fun c f ↦ integral_smul c f }
      1
      fun f ↦ by
        rw [one_mul]
        calc ‖∫ x, f x ∂μ.toMeasure‖
            ≤ ∫ x, ‖f x‖ ∂μ.toMeasure := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : X, ‖f‖ ∂μ.toMeasure :=
              integral_mono
                (f.continuous.norm.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                (integrable_const _)
                (fun x ↦ f.norm_coe_le_norm x)
          _ = ‖f‖ := by simp)

/-- Evaluation of `RegularProbabilityMeasure.toWeakDual μ` on `f : C(X, ℝ)`. -/
@[simp, grind =]
public theorem toWeakDual_apply [OpensMeasurableSpace X]
    (μ : RegularProbabilityMeasure X) (f : C(X, ℝ)) :
    μ.toWeakDual f = ∫ x, f x ∂μ.toMeasure := by rfl

section CompactT2Borel

variable [T2Space X] [BorelSpace X]

attribute [local instance] instUniformSpace

/-- The canonical map `RegularProbabilityMeasure.toWeakDual` is injective on compact Hausdorff
Borel spaces. -/
public theorem toWeakDual_injective : Function.Injective (toWeakDual (X := X)) := by
  intro μ ν h
  refine ext_of_integral_eq fun f ↦ ?_
  simpa only [toWeakDual_apply] using congrFun (congrArg DFunLike.coe h) f

/-- Characterization of the range of `toWeakDual` in `WeakDual ℝ C(X, ℝ)` as all positive linear
functionals mapping `1` to `1` (Riesz–Markov–Kakutani). -/
public theorem range_toWeakDual :
    Set.range (toWeakDual (X := X)) =
      {φ : WeakDual ℝ C(X, ℝ) | φ 1 = 1 ∧ ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ φ f} := by
  ext φ
  constructor
  · rintro ⟨μ, rfl⟩
    refine ⟨?_, fun f hf ↦ ?_⟩
    · simp [toWeakDual_apply]
    · simp only [toWeakDual_apply]
      exact integral_nonneg fun x ↦ hf x
  · rintro ⟨hφ1, hφpos⟩
    obtain ⟨μ, hprob, hreg, hμ⟩ :=
      LinearMap.exists_isProbabilityMeasure_integral_eq_div
        (WeakDual.toStrongDual φ).toLinearMap (by simp [hφ1]) hφpos
    refine ⟨⟨μ, hprob, hreg⟩, ?_⟩
    refine DFunLike.ext _ _ fun f ↦ ?_
    simpa [toWeakDual_apply, hφ1] using hμ f

/-- The image of `RegularProbabilityMeasure X` in `WeakDual ℝ C(X, ℝ)` is closed. -/
public theorem isClosed_range_toWeakDual :
    IsClosed (Set.range (toWeakDual (X := X))) := by
  rw [range_toWeakDual]
  have h1 : IsClosed {φ : WeakDual ℝ C(X, ℝ) | φ 1 = 1} :=
    isClosed_singleton.preimage (WeakDual.continuous_eval continuous_id (1 : C(X, ℝ)))
  have h2 : IsClosed {φ : WeakDual ℝ C(X, ℝ) | ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ φ f} := by
    have heq : {φ : WeakDual ℝ C(X, ℝ) | ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ φ f} =
        ⋂ (f : {f : C(X, ℝ) // 0 ≤ f}), {φ : WeakDual ℝ C(X, ℝ) | 0 ≤ φ f.val} := by
      ext φ
      simp
    rw [heq]
    exact isClosed_iInter fun f ↦
      isClosed_Ici.preimage (WeakDual.continuous_eval continuous_id f.val)
  exact h1.inter h2

omit [T2Space X] in
/-- Every element of `Set.range (toWeakDual (X := X))` lies in the weak-* unit closed ball of
`StrongDual ℝ C(X, ℝ)`. -/
private theorem range_toWeakDual_subset_closedBall :
    Set.range (toWeakDual (X := X)) ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ C(X, ℝ)) 1 := by
  rintro _ ⟨μ, rfl⟩
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, WeakDual.toStrongDual_apply, toWeakDual_apply, Real.norm_eq_abs]
  calc |∫ x, f x ∂μ.toMeasure|
      ≤ ∫ x, |f x| ∂μ.toMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ _ : X, ‖f‖ ∂μ.toMeasure :=
        integral_mono
          (f.continuous.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _) (fun x ↦ f.norm_coe_le_norm x)
    _ = ‖f‖ := by simp

/-- The image of `RegularProbabilityMeasure X` in `WeakDual ℝ C(X, ℝ)` is compact by
Banach–Alaoglu. -/
public theorem isCompact_range_toWeakDual :
    IsCompact (Set.range (toWeakDual (X := X))) :=
  (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(X, ℝ)) 1).of_isClosed_subset
    isClosed_range_toWeakDual range_toWeakDual_subset_closedBall

/-- The embedding `RegularProbabilityMeasure.toWeakDual` is a closed topological embedding into
`WeakDual ℝ C(X, ℝ)`. -/
public theorem isClosedEmbedding_toWeakDual :
    Topology.IsClosedEmbedding (toWeakDual (X := X)) := by
  have hcont : Continuous (toWeakDual (X := X)) :=
    WeakDual.continuous_of_continuous_eval fun f ↦ by
      simpa only [toWeakDual_apply] using continuous_integral_eval f
  have hind : Topology.IsInducing (toWeakDual (X := X)) := by
    rw [Topology.isInducing_iff_nhds]
    intro μ
    refine le_antisymm (Filter.tendsto_iff_comap.mp hcont.continuousAt) ?_
    intro s hs
    rw [Filter.mem_comap]
    have ht : Tendsto (fun ν : RegularProbabilityMeasure X ↦ ν)
        (Filter.comap (toWeakDual (X := X)) (𝓝 (toWeakDual μ))) (𝓝 μ) := by
      rw [tendsto_iff_forall_integral_tendsto]
      intro f
      have hev := (WeakDual.continuous_eval continuous_id f).tendsto (toWeakDual μ)
      have hfn : (fun ν : RegularProbabilityMeasure X ↦ ∫ x, f x ∂ν.toMeasure) =
          (fun φ : WeakDual ℝ C(X, ℝ) ↦ φ f) ∘ toWeakDual :=
        funext fun ν ↦ (toWeakDual_apply ν f).symm
      rw [hfn, ← toWeakDual_apply μ f]
      exact hev.comp tendsto_comap
    exact ht hs
  exact ⟨⟨hind, toWeakDual_injective⟩, isClosed_range_toWeakDual⟩

/-- Scoped Hausdorff instance on `RegularProbabilityMeasure X` for compact Hausdorff Borel spaces
`X`. -/
public scoped instance instT2Space : T2Space (RegularProbabilityMeasure X) :=
  isClosedEmbedding_toWeakDual.isEmbedding.t2Space

/-- Scoped compactness instance on `RegularProbabilityMeasure X` for compact Hausdorff Borel
spaces `X` (Banach–Alaoglu + Riesz–Markov–Kakutani). -/
public scoped instance instCompactSpace : CompactSpace (RegularProbabilityMeasure X) where
  isCompact_univ := by
    rw [isClosedEmbedding_toWeakDual.isEmbedding.isCompact_iff, Set.image_univ]
    exact isCompact_range_toWeakDual

/-- Convexity of the image of `RegularProbabilityMeasure X` inside `WeakDual ℝ C(X, ℝ)`. -/
public theorem convex_range_toWeakDual :
    Convex ℝ (Set.range (toWeakDual (X := X))) := by
  rw [range_toWeakDual]
  intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab
  refine ⟨?_, fun f hf ↦ ?_⟩
  · change a * φ₁ 1 + b * φ₂ 1 = 1
    rw [hφ₁.1, hφ₂.1]
    linarith
  · change 0 ≤ a * φ₁ f + b * φ₂ f
    exact add_nonneg (mul_nonneg ha (hφ₁.2 f hf)) (mul_nonneg hb (hφ₂.2 f hf))

/-- Scoped preconnectedness of `RegularProbabilityMeasure X` for compact Hausdorff Borel spaces
`X`. -/
public scoped instance instPreconnectedSpace :
    PreconnectedSpace (RegularProbabilityMeasure X) where
  isPreconnected_univ := by
    rw [← isClosedEmbedding_toWeakDual.isInducing.isPreconnected_image (s := Set.univ),
      Set.image_univ]
    exact convex_range_toWeakDual.isPreconnected

/-- Scoped path-connectedness of `RegularProbabilityMeasure X` for nonempty compact Hausdorff
Borel spaces `X`. -/
public scoped instance instPathConnectedSpace [Nonempty X] :
    PathConnectedSpace (RegularProbabilityMeasure X) := by
  let x₀ : X := Classical.arbitrary X
  have hne : (Set.range (toWeakDual (X := X))).Nonempty := ⟨toWeakDual (dirac x₀), ⟨dirac x₀, rfl⟩⟩
  have hpc : IsPathConnected (Set.range (toWeakDual (X := X))) :=
    convex_range_toWeakDual.isPathConnected hne
  let e : RegularProbabilityMeasure X ≃ₜ Set.range (toWeakDual (X := X)) :=
    isClosedEmbedding_toWeakDual.isEmbedding.toHomeomorph
  have : PathConnectedSpace (Set.range (toWeakDual (X := X))) :=
    isPathConnected_iff_pathConnectedSpace.mp hpc
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

/-- Scoped connectedness of `RegularProbabilityMeasure X` for nonempty compact Hausdorff Borel
spaces `X`. -/
public scoped instance instConnectedSpace [Nonempty X] :
    ConnectedSpace (RegularProbabilityMeasure X) :=
  PathConnectedSpace.connectedSpace

end CompactT2Borel

end WeakDualEmbedding

/-! ### Part 3: Pushforwards, Equicontinuity Transfer, Dirac Embedding, and Conditioning -/

section MapAndDirac

attribute [local instance] instUniformSpace

/-- Pushforward of a regular Borel probability measure along a continuous map `f : X → Y`
into a Hausdorff Borel space `Y`. -/
public noncomputable def map {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (f : X → Y) (hf : Continuous f) (μ : RegularProbabilityMeasure X) :
    RegularProbabilityMeasure Y where
  toMeasure := Measure.map f μ.toMeasure
  isProbabilityMeasure := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr
    μ.isProbabilityMeasure
  regular := by
    have : IsProbabilityMeasure (Measure.map f μ.toMeasure) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr μ.isProbabilityMeasure
    have : IsFiniteMeasure (Measure.map f μ.toMeasure) := inferInstance
    have : (Measure.map f μ.toMeasure).InnerRegularCompactLTTop :=
      Measure.InnerRegularCompactLTTop.map_of_continuous hf
    exact inferInstance

/-- Underlying measure of `RegularProbabilityMeasure.map`. -/
@[simp, grind =]
public theorem toMeasure_map {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (f : X → Y) (hf : Continuous f) (μ : RegularProbabilityMeasure X) :
    (μ.map f hf).toMeasure = Measure.map f μ.toMeasure := by rfl

/-- Integration of continuous functions against a pushforward regular probability measure. -/
public theorem integral_map {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (f : X → Y) (hf : Continuous f) (μ : RegularProbabilityMeasure X) (g : C(Y, ℝ)) :
    ∫ y, g y ∂(μ.map f hf).toMeasure = ∫ x, g (f x) ∂μ.toMeasure :=
  MeasureTheory.integral_map hf.aemeasurable g.continuous.aestronglyMeasurable

/-- Functoriality of `RegularProbabilityMeasure.map` on the identity map. -/
@[simp]
public theorem map_id {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] (μ : RegularProbabilityMeasure X) :
    μ.map id continuous_id = μ := by
  ext s hs
  simp

/-- Functoriality of `RegularProbabilityMeasure.map` under composition. -/
public theorem map_comp {X Y Z : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
    (f : X → Y) (hf : Continuous f) (g : Y → Z) (hg : Continuous g)
    (μ : RegularProbabilityMeasure X) :
    μ.map (g ∘ f) (hg.comp hf) = (μ.map f hf).map g hg := by
  ext s hs
  rw [toMeasure_map, toMeasure_map, toMeasure_map, Measure.map_map hg.measurable hf.measurable]

/-- Pushforward along a continuous map `f : X → Y` is uniformly continuous in the weak-*
uniformities. -/
public theorem uniformContinuous_map {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (f : X → Y) (hf : Continuous f) :
    UniformContinuous (fun μ : RegularProbabilityMeasure X ↦ μ.map f hf) := by
  rw [hasBasis_uniformity_weakStarEntourage.uniformContinuous_iff
    hasBasis_uniformity_weakStarEntourage]
  rintro ⟨s, ε⟩ hε
  classical
  let sf : Finset C(X, ℝ) := s.image (fun g : C(Y, ℝ) ↦ g.comp ⟨f, hf⟩)
  refine ⟨(sf, ε), hε, fun μ ν hμν g hg ↦ ?_⟩
  rw [integral_map f hf μ g, integral_map f hf ν g]
  exact hμν (g.comp ⟨f, hf⟩) (Finset.mem_image_of_mem _ hg)

/-- Pushforward along a continuous map `f : X → Y` is continuous in the weak-* topologies. -/
public theorem continuous_map {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (f : X → Y) (hf : Continuous f) :
    Continuous (fun μ : RegularProbabilityMeasure X ↦ μ.map f hf) :=
  (uniformContinuous_map f hf).continuous

/-- **Weak-* uniform equicontinuity transfer**: if `X` is compact Hausdorff and `F : ι → X → X`
is an equicontinuous family of self-maps, then the induced pushforward family
`i ↦ (μ ↦ μ.map (F i) (hf i))` is uniformly equicontinuous on `RegularProbabilityMeasure X`
(proved via Arzelà–Ascoli). -/
public theorem uniformEquicontinuous_map {X ι : Type*}
    [UniformSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {F : ι → X → X} (hf : ∀ i : ι, Continuous (F i)) (heq : Equicontinuous F) :
    UniformEquicontinuous
      (fun i : ι ↦ fun μ : RegularProbabilityMeasure X ↦ μ.map (F i) (hf i)) := by
  classical
  rw [hasBasis_uniformity_weakStarEntourage.uniformEquicontinuous_iff
    hasBasis_uniformity_weakStarEntourage]
  rintro ⟨s, ε⟩ hε
  rcases s.eq_empty_or_nonempty with rfl | _
  · refine ⟨(∅, 1), zero_lt_one, fun μ ν _ i g hg ↦ by simp at hg⟩
  · have hstep : ∀ g : C(X, ℝ), ∃ sg : Finset C(X, ℝ),
        ∀ (μ ν : RegularProbabilityMeasure X),
          (∀ h ∈ sg, |∫ x, h x ∂μ.toMeasure - ∫ x, h x ∂ν.toMeasure| ≤ ε / 3) →
          ∀ i : ι, |∫ x, g (F i x) ∂μ.toMeasure - ∫ x, g (F i x) ∂ν.toMeasure| ≤ ε := by
      intro g
      let Fb : ι → X →ᵇ ℝ := fun i ↦ BoundedContinuousFunction.mkOfCompact (g.comp ⟨F i, hf i⟩)
      let A : Set (X →ᵇ ℝ) := Set.range Fb
      have hg_uc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
      have hA_cpt : IsCompact (closure A) := by
        refine BoundedContinuousFunction.arzela_ascoli
          (Set.Icc (-‖g‖) ‖g‖) isCompact_Icc A ?_ ?_
        · rintro _ x ⟨i, rfl⟩
          exact ⟨ContinuousMap.neg_norm_le_apply g (F i x),
            ContinuousMap.apply_le_norm g (F i x)⟩
        · intro x₀
          rw [Metric.equicontinuousAt_iff_right]
          intro δ hδ
          let W : Set (X × X) := (Prod.map g g) ⁻¹' {p : ℝ × ℝ | dist p.1 p.2 < δ}
          have hW : W ∈ 𝓤 X := hg_uc (Metric.dist_mem_uniformity hδ)
          obtain ⟨V, hV, hVW⟩ := equicontinuousAt_iff_pair.mp (heq x₀) W hW
          refine Filter.mem_of_superset hV fun y hy f ↦ ?_
          obtain ⟨i, hi⟩ := f.property
          rw [← hi]
          exact hVW x₀ (mem_of_mem_nhds hV) y hy i
      have hA_tb : TotallyBounded A := hA_cpt.totallyBounded.subset subset_closure
      obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hA_tb (ε / 3) (by positivity)
      let tf : Finset (X →ᵇ ℝ) := ht_fin.toFinset
      let sg : Finset C(X, ℝ) := tf.image BoundedContinuousFunction.toContinuousMap
      refine ⟨sg, fun μ ν hμν i ↦ ?_⟩
      obtain ⟨f, hft, hdist⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_range_self i))
      have hf_lt : dist (Fb i) f < ε / 3 := by
        simpa [Metric.mem_ball, dist_comm] using hdist
      let h : C(X, ℝ) := f.toContinuousMap
      have hh_mem : h ∈ sg := Finset.mem_image_of_mem _ (ht_fin.mem_toFinset.mpr hft)
      have hint_le : ∀ ρ : RegularProbabilityMeasure X,
          |∫ x, Fb i x ∂ρ.toMeasure - ∫ x, h x ∂ρ.toMeasure| ≤ ε / 3 := fun ρ ↦ by
        have := ρ.isProbabilityMeasure
        have h1 : Integrable (Fb i) ρ.toMeasure :=
          (Fb i).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
        have h2 : Integrable h ρ.toMeasure :=
          h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
        calc |∫ x, Fb i x ∂ρ.toMeasure - ∫ x, h x ∂ρ.toMeasure|
            = |∫ x, (Fb i x - h x) ∂ρ.toMeasure| := by rw [integral_sub h1 h2]
          _ ≤ ∫ x, |Fb i x - h x| ∂ρ.toMeasure := abs_integral_le_integral_abs
          _ ≤ ∫ _ : X, (ε / 3) ∂ρ.toMeasure := by
              refine integral_mono (h1.sub h2).abs (integrable_const _) fun x ↦ ?_
              have hx : |Fb i x - h x| = dist (Fb i x) (f x) := Real.dist_eq _ _
              rw [hx]
              exact (BoundedContinuousFunction.dist_coe_le_dist x).trans hf_lt.le
          _ = ε / 3 := by simp
      have hμ := hint_le μ
      have hν := hint_le ν
      have hmid := hμν h hh_mem
      have htri1 := abs_sub_le (∫ x, Fb i x ∂μ.toMeasure) (∫ x, h x ∂μ.toMeasure)
        (∫ x, Fb i x ∂ν.toMeasure)
      have htri2 := abs_sub_le (∫ x, h x ∂μ.toMeasure) (∫ x, h x ∂ν.toMeasure)
        (∫ x, Fb i x ∂ν.toMeasure)
      rw [abs_sub_comm (∫ x, h x ∂ν.toMeasure) (∫ x, Fb i x ∂ν.toMeasure)] at htri2
      dsimp only [Fb, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_comp,
        ContinuousMap.coe_mk, Function.comp_apply] at hμ hν htri1 htri2
      linarith
    choose sg hsg using hstep
    refine ⟨(s.biUnion sg, ε / 3), by positivity, fun μ ν hμν i g hg ↦ ?_⟩
    rw [integral_map (F i) (hf i) μ g, integral_map (F i) (hf i) ν g]
    exact hsg g μ ν (fun h hh ↦ hμν h (Finset.mem_biUnion.mpr ⟨g, hg, hh⟩)) i

/-- Continuity of `RegularProbabilityMeasure.dirac : X → RegularProbabilityMeasure X` under the
scoped weak-* topology. -/
public theorem continuous_dirac {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] :
    Continuous (dirac : X → RegularProbabilityMeasure X) := by
  rw [isClosedEmbedding_toWeakDual.isEmbedding.continuous_iff]
  refine WeakDual.continuous_of_continuous_eval fun f ↦ ?_
  simpa [toWeakDual_apply, toMeasure_dirac', integral_dirac] using f.continuous

/-- The Dirac embedding `x ↦ δ_x` is a closed topological embedding
`X → RegularProbabilityMeasure X` for compact Hausdorff Borel spaces `X`. -/
public theorem isClosedEmbedding_dirac {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] :
    Topology.IsClosedEmbedding (dirac : X → RegularProbabilityMeasure X) :=
  continuous_dirac.isClosedEmbedding dirac_injective

/-- The Dirac embedding `x ↦ δ_x` is a uniform embedding when `X` is a compact Hausdorff Borel
uniform space. -/
public theorem isUniformEmbedding_dirac {X : Type*}
    [UniformSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] :
    IsUniformEmbedding (dirac : X → RegularProbabilityMeasure X) := by
  let e : X ≃ₜ Set.range (dirac : X → RegularProbabilityMeasure X) :=
    isClosedEmbedding_dirac.isEmbedding.toHomeomorph
  have : CompactSpace (Set.range (dirac : X → RegularProbabilityMeasure X)) :=
    isCompact_iff_compactSpace.mp (isCompact_range continuous_dirac)
  have he : IsUniformEmbedding e :=
    e.toEquiv.isUniformEmbedding
      (CompactSpace.uniformContinuous_of_continuous e.continuous)
      (CompactSpace.uniformContinuous_of_continuous e.symm.continuous)
  exact isUniformEmbedding_subtypeVal.comp he

end MapAndDirac

/-! ### Part 4: Conditioning on Positive-Measure Borel Sets -/

section RestrictDiv

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- Conditioned regular Borel probability measure `μ(· ∩ A) / μ(A)` on a set `A` with nonzero
measure. -/
public noncomputable def restrictDiv (μ : RegularProbabilityMeasure X) (A : Set X)
    (hA : μ.toMeasure A ≠ 0) : RegularProbabilityMeasure X where
  toMeasure := (μ.toMeasure A)⁻¹ • μ.toMeasure.restrict A
  isProbabilityMeasure := ⟨by
    have hμA_top : μ.toMeasure A ≠ ⊤ := measure_ne_top μ.toMeasure A
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hA hμA_top]⟩
  regular := by
    have : IsFiniteMeasure ((μ.toMeasure A)⁻¹ • μ.toMeasure.restrict A) :=
      ⟨by
        have hμA_top : μ.toMeasure A ≠ ⊤ := measure_ne_top μ.toMeasure A
        rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
          ENNReal.inv_mul_cancel hA hμA_top]
        exact ENNReal.one_lt_top⟩
    have : μ.toMeasure.InnerRegularCompactLTTop := inferInstance
    have : (μ.toMeasure.restrict A).InnerRegularCompactLTTop :=
      Measure.InnerRegularCompactLTTop.restrict A
    have : ((μ.toMeasure A)⁻¹ • μ.toMeasure.restrict A).InnerRegularCompactLTTop :=
      Measure.InnerRegularCompactLTTop.smul (μ.toMeasure A)⁻¹
    exact inferInstance

/-- Underlying measure of `RegularProbabilityMeasure.restrictDiv`. -/
@[simp, grind =]
public theorem toMeasure_restrictDiv (μ : RegularProbabilityMeasure X) (A : Set X)
    (hA : μ.toMeasure A ≠ 0) :
    (μ.restrictDiv A hA).toMeasure = (μ.toMeasure A)⁻¹ • μ.toMeasure.restrict A := by rfl

/-- Evaluation formula for `RegularProbabilityMeasure.restrictDiv` on a measurable set `A`. -/
public theorem restrictDiv_apply (μ : RegularProbabilityMeasure X) {A : Set X}
    (hAm : MeasurableSet A) (hA : μ.toMeasure A ≠ 0) (B : Set X) :
    (μ.restrictDiv A hA).toMeasure B = μ.toMeasure (B ∩ A) / μ.toMeasure A := by
  rw [toMeasure_restrictDiv, smul_apply, Measure.restrict_apply' hAm, smul_eq_mul,
    div_eq_mul_inv, mul_comm]

/-- Integral formula for `RegularProbabilityMeasure.restrictDiv`. -/
public theorem integral_restrictDiv (μ : RegularProbabilityMeasure X) {A : Set X}
    (hA : μ.toMeasure A ≠ 0) (f : X → ℝ) :
    ∫ x, f x ∂(μ.restrictDiv A hA).toMeasure =
      (μ.toMeasure.real A)⁻¹ * ∫ x in A, f x ∂μ.toMeasure := by
  rw [toMeasure_restrictDiv, integral_smul_measure, ENNReal.toReal_inv,
    ← measureReal_def, smul_eq_mul]

/-- Equivariance of conditioning under a measure-preserving homeomorphism `e : X ≃ₜ X`. -/
public theorem map_restrictDiv_homeomorph (μ : RegularProbabilityMeasure X) (e : X ≃ₜ X)
    (hpres : MeasurePreserving e μ.toMeasure μ.toMeasure) {A : Set X}
    (hAm : MeasurableSet A) (hA : μ.toMeasure A ≠ 0)
    (heA : μ.toMeasure (e '' A) ≠ 0) :
    (μ.restrictDiv A hA).map e e.continuous =
      μ.restrictDiv (e '' A) heA := by
  ext s hs
  rw [toMeasure_map, Measure.map_apply e.continuous.measurable hs,
    restrictDiv_apply μ hAm hA,
    restrictDiv_apply μ (e.measurableEmbedding.measurableSet_image.mpr hAm) heA]
  have h1 : μ.toMeasure (e ⁻¹' s ∩ A) = μ.toMeasure (s ∩ e '' A) := by
    have hpre : e ⁻¹' (s ∩ e '' A) = e ⁻¹' s ∩ A := by
      rw [Set.preimage_inter, e.injective.preimage_image]
    rw [← hpre]
    exact hpres.measure_preimage (hs.inter
      (e.measurableEmbedding.measurableSet_image.mpr hAm)).nullMeasurableSet
  have h2 : μ.toMeasure A = μ.toMeasure (e '' A) := by
    have hpre : e ⁻¹' (e '' A) = A := e.injective.preimage_image A
    nth_rw 1 [← hpre]
    exact hpres.measure_preimage
      (e.measurableEmbedding.measurableSet_image.mpr hAm).nullMeasurableSet
  rw [h1, h2]

end RestrictDiv

end MeasureTheory.RegularProbabilityMeasure
