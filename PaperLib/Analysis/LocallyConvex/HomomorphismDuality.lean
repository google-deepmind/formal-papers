/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import PaperLib.Analysis.LocallyConvex.Nuclear

import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.LocallyConvex.Separation

/-!
# Quotient Permanence and Homomorphism–Transpose Duality for Fréchet Spaces

This module develops quotient seminorms, permanence of Fréchet and nuclear locally convex spaces
under quotients, and the Hahn–Banach / Dieudonné–Schwartz duality characterizing injective
topological homomorphisms between Fréchet spaces via surjectivity of the dual transpose:

1. **Quotient seminorms, Fréchet quotients, and nuclear quotients**:
   `Seminorm.quotient` (defined by $q(\pi(x)) = \inf_{y \in N} p(x + y)$), its universal property
   and open-ball image formula, `WithSeminorms.quotient`, `PolynormableSpace.quotient`,
   `IsFrechetSpace.quotient` for closed submodules, Hilbert-space orthogonal-projection isometry
   for quotient local completions (`Seminorm.IsHilbert.quotient`), and `IsNuclearSpace.quotient`.
2. **Closed-range Fréchet injections and complete topological embeddings**:
   `LinearMap.IsInjectiveTopologicalHomomorphism.isClosed_range_of_completeSpace` and
   `ContinuousLinearMap.isInjectiveTopologicalHomomorphism_of_isClosed_range` (via De Wilde's open
   mapping theorem).
3. **Hahn–Banach transpose surjectivity and the Dieudonné–Schwartz converse**:
   `LinearMap.IsInjectiveTopologicalHomomorphism.surjective_precomp` (over polynormable targets),
   `ContinuousLinearMap.isInjectiveTopologicalHomomorphism_of_surjective_precomp` (via Baire
   category and Banach–Alaoglu compactness), and the full Fréchet equivalence
   `ContinuousLinearMap.isInjectiveTopologicalHomomorphism_iff_surjective_precomp`.
4. **Non-vacuity and sharpness witnesses**:
   first-coordinate inclusion into `EuclideanSpace ℝ (Fin 2)` and a nontrivial nuclear Fréchet
   quotient of `EuclideanSpace ℝ (Fin 2)`, together with the injective dense-range diagonal
   operator $x \mapsto (x_n / (n + 1))_{n \in \mathbb{N}}$ on $\ell^2(\mathbb{N}; \mathbb{R})$
   failing closed range, topological homomorphism, and transpose surjectivity.

## Main declarations

- `Seminorm.quotient`, `Seminorm.quotient_def`, `Seminorm.quotient_mkQ_eq_sInf`,
  `Seminorm.quotient_mkQ_le`, `Seminorm.quotient_comp_mkQ_le`, `Seminorm.quotient_le_iff`,
  `Seminorm.exists_mkQ_eq_lt_of_quotient_lt`, `Seminorm.exists_add_mem_lt_of_quotient_lt`,
  `Seminorm.quotient_mono`, `Seminorm.quotient_smul`, `Seminorm.quotient_ball_zero`,
  `Seminorm.continuous_quotient`, `Seminorm.IsHilbert.quotient`
- `WithSeminorms.quotient`, `WithSeminorms.quotient_finsetSup`, `PolynormableSpace.quotient`,
  `IsFrechetSpace.quotient`, `IsNuclearSpace.quotient`
- `LinearMap.IsInjectiveTopologicalHomomorphism.isClosed_range_of_completeSpace`,
  `ContinuousLinearMap.isInjectiveTopologicalHomomorphism_of_isClosed_range`,
  `ContinuousLinearMap.isInjectiveTopologicalHomomorphism_iff_injective_and_isClosed_range`
- `LinearMap.IsInjectiveTopologicalHomomorphism.surjective_precomp`,
  `LinearMap.IsInjectiveTopologicalHomomorphism.surjective_precomp_of_locallyConvex`,
  `LinearMap.IsInjectiveTopologicalHomomorphism.surjective_precompCLM`,
  `ContinuousLinearMap.isInjectiveTopologicalHomomorphism_of_surjective_precomp`,
  `ContinuousLinearMap.isClosed_range_of_surjective_precomp`,
  `ContinuousLinearMap.isInjectiveTopologicalHomomorphism_iff_surjective_precomp`,
  `ContinuousLinearMap.isInjectiveTopologicalHomomorphism_iff_surjective_precompCLM`,
  `ContinuousLinearMap.surjective_precomp_iff_injective_and_isClosed_range`
- `euclideanSpace_firstCoord_homomorphism_witness`,
  `euclideanSpace_quotient_nuclearFrechet_witness`, `lpTwoDiagWeight`,
  `lpTwoDiagWeight_sharpness_witness`
-/

@[expose] public section

open Filter Function Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise

/-! ### Quotient seminorms -/

section QuotientSeminorm

namespace Seminorm

section QuotientBasic

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

private lemma bddBelow_image_mkQ_preimage (p : Seminorm 𝕜 E) (N : Submodule 𝕜 E) (q : E ⧸ N) :
    BddBelow (p '' (N.mkQ ⁻¹' {q})) :=
  ⟨0, by rintro _ ⟨x, -, rfl⟩; exact apply_nonneg p x⟩

private lemma nonempty_image_mkQ_preimage (p : Seminorm 𝕜 E) (N : Submodule 𝕜 E) (q : E ⧸ N) :
    (p '' (N.mkQ ⁻¹' {q})).Nonempty := by
  obtain ⟨x, rfl⟩ := N.mkQ_surjective q
  exact ⟨p x, x, rfl, rfl⟩

/-- The **quotient seminorm** of `p : Seminorm 𝕜 E` on the quotient module `E ⧸ N`, defined on a
coset `q = N.mkQ x` by `sInf { p (x + y) | y ∈ N }`. -/
noncomputable def quotient (p : Seminorm 𝕜 E) (N : Submodule 𝕜 E) : Seminorm 𝕜 (E ⧸ N) where
  toFun q := sInf (p '' (N.mkQ ⁻¹' {q}))
  map_zero' := by
    refine le_antisymm ?_ (le_csInf (nonempty_image_mkQ_preimage p N 0) fun r hr ↦ ?_)
    · exact (csInf_le (bddBelow_image_mkQ_preimage p N 0) ⟨0, by simp, rfl⟩).trans_eq (map_zero p)
    · rcases hr with ⟨x, -, rfl⟩; exact apply_nonneg p x
  add_le' q₁ q₂ := by
    have hstep : ∀ x₁ : E, N.mkQ x₁ = q₁ →
        sInf (p '' (N.mkQ ⁻¹' {q₁ + q₂})) - sInf (p '' (N.mkQ ⁻¹' {q₂})) ≤ p x₁ := fun x₁ hx₁ ↦ by
      have h₂ : sInf (p '' (N.mkQ ⁻¹' {q₁ + q₂})) - p x₁ ≤ sInf (p '' (N.mkQ ⁻¹' {q₂})) := by
        refine le_csInf (nonempty_image_mkQ_preimage p N q₂) ?_
        rintro _ ⟨x₂, hx₂, rfl⟩
        have hmem : p (x₁ + x₂) ∈ p '' (N.mkQ ⁻¹' {q₁ + q₂}) :=
          ⟨x₁ + x₂, show N.mkQ (x₁ + x₂) = q₁ + q₂ by
            rw [map_add, hx₁, mem_singleton_iff.mp hx₂], rfl⟩
        linarith [csInf_le (bddBelow_image_mkQ_preimage p N (q₁ + q₂)) hmem, map_add_le_add p x₁ x₂]
      linarith
    have h₁ : sInf (p '' (N.mkQ ⁻¹' {q₁ + q₂})) - sInf (p '' (N.mkQ ⁻¹' {q₂})) ≤
        sInf (p '' (N.mkQ ⁻¹' {q₁})) :=
      le_csInf (nonempty_image_mkQ_preimage p N q₁) fun _ ⟨x₁, hx₁, h⟩ ↦
        h ▸ hstep x₁ (mem_singleton_iff.mp hx₁)
    linarith
  neg' q := by
    have hset : p '' (N.mkQ ⁻¹' {-q}) = p '' (N.mkQ ⁻¹' {q}) := by
      ext r
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨-x, ?_, map_neg_eq_map p x⟩
        simp only [mem_preimage, mem_singleton_iff, map_neg] at hx ⊢
        rw [hx, neg_neg]
      · rintro ⟨x, hx, rfl⟩
        refine ⟨-x, ?_, map_neg_eq_map p x⟩
        simp only [mem_preimage, mem_singleton_iff, map_neg] at hx ⊢
        rw [hx]
    rw [hset]
  smul' c q := by
    by_cases hc : c = 0
    · subst hc
      simp only [zero_smul, norm_zero, zero_mul]
      refine le_antisymm ?_ (le_csInf (nonempty_image_mkQ_preimage p N 0) fun r hr ↦ ?_)
      · exact (csInf_le (bddBelow_image_mkQ_preimage p N 0) ⟨0, by simp, rfl⟩).trans_eq
          (map_zero p)
      · rcases hr with ⟨x, -, rfl⟩; exact apply_nonneg p x
    · have hset : p '' (N.mkQ ⁻¹' {c • q}) = (‖c‖ * ·) '' (p '' (N.mkQ ⁻¹' {q})) := by
        ext r
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨p (c⁻¹ • x), ⟨c⁻¹ • x, ?_, rfl⟩, ?_⟩
          · simp only [mem_preimage, mem_singleton_iff] at hx ⊢
            rw [map_smul, hx, inv_smul_smul₀ hc]
          · dsimp only
            rw [map_smul_eq_mul, norm_inv, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc),
              one_mul]
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          refine ⟨c • x, ?_, map_smul_eq_mul p c x⟩
          simp only [mem_preimage, mem_singleton_iff] at hx ⊢
          rw [map_smul, hx]
      rw [hset]
      exact Real.sInf_smul_of_nonneg (norm_nonneg c) (p '' (N.mkQ ⁻¹' {q}))

/-- Definitional formula for `Seminorm.quotient` as the infimum of `p` over a coset. -/
theorem quotient_def (p : Seminorm 𝕜 E) (N : Submodule 𝕜 E) (q : E ⧸ N) :
    p.quotient N q = sInf (p '' (N.mkQ ⁻¹' {q})) := rfl

/-- Characterization of `p.quotient N (N.mkQ x)` as `sInf { r | ∃ y ∈ N, p (x + y) = r }`. -/
theorem quotient_mkQ_eq_sInf (p : Seminorm 𝕜 E) (N : Submodule 𝕜 E) (x : E) :
    p.quotient N (N.mkQ x) = sInf { r : ℝ | ∃ y ∈ N, p (x + y) = r } := by
  rw [quotient_def]
  congr 1
  ext r
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h0 : N.mkQ (z - x) = 0 := by rw [map_sub, mem_singleton_iff.mp hz, sub_self]
    exact ⟨z - x, (Submodule.Quotient.mk_eq_zero N).mp h0, by rw [add_sub_cancel]⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨x + y, ?_, rfl⟩
    simp [mem_preimage, mem_singleton_iff, (Submodule.Quotient.mk_eq_zero N).mpr hy]

/-- The quotient seminorm is dominated by `p` on representatives. -/
theorem quotient_mkQ_le (p : Seminorm 𝕜 E) (N : Submodule 𝕜 E) (x : E) :
    p.quotient N (N.mkQ x) ≤ p x :=
  csInf_le (bddBelow_image_mkQ_preimage p N (N.mkQ x)) ⟨x, rfl, rfl⟩

/-- Pullback domination `(p.quotient N).comp N.mkQ ≤ p`. -/
theorem quotient_comp_mkQ_le (p : Seminorm 𝕜 E) (N : Submodule 𝕜 E) :
    (p.quotient N).comp N.mkQ ≤ p :=
  fun x ↦ p.quotient_mkQ_le N x

/-- Universal property of the quotient seminorm: a seminorm on `E ⧸ N` is bounded by
`p.quotient N` if and only if its pullback along `N.mkQ` is bounded by `p`. -/
theorem quotient_le_iff (p : Seminorm 𝕜 E) (N : Submodule 𝕜 E) (q : Seminorm 𝕜 (E ⧸ N)) :
    q ≤ p.quotient N ↔ q.comp N.mkQ ≤ p := by
  refine ⟨fun h x ↦ (h (N.mkQ x)).trans (p.quotient_mkQ_le N x), fun h y ↦ ?_⟩
  rw [quotient_def]
  refine le_csInf (nonempty_image_mkQ_preimage p N y) ?_
  rintro _ ⟨x, hx, rfl⟩
  simpa [mem_singleton_iff.mp hx] using h x

/-- Strict upper bound extraction on a coset for `p.quotient N`. -/
theorem exists_mkQ_eq_lt_of_quotient_lt {p : Seminorm 𝕜 E} {N : Submodule 𝕜 E} {q : E ⧸ N} {r : ℝ}
    (h : p.quotient N q < r) : ∃ x : E, N.mkQ x = q ∧ p x < r := by
  rw [quotient_def] at h
  obtain ⟨_, ⟨x, hx, rfl⟩, hxr⟩ := exists_lt_of_csInf_lt (nonempty_image_mkQ_preimage p N q) h
  exact ⟨x, mem_singleton_iff.mp hx, hxr⟩

/-- Strict upper bound extraction by translating a representative `x` by an element of `N`. -/
theorem exists_add_mem_lt_of_quotient_lt {p : Seminorm 𝕜 E} {N : Submodule 𝕜 E} {x : E} {r : ℝ}
    (h : p.quotient N (N.mkQ x) < r) : ∃ y ∈ N, p (x + y) < r := by
  obtain ⟨z, hz, hzr⟩ := exists_mkQ_eq_lt_of_quotient_lt h
  have h0 : N.mkQ (z - x) = 0 := by rw [map_sub, hz, sub_self]
  exact ⟨z - x, (Submodule.Quotient.mk_eq_zero N).mp h0, by rwa [add_sub_cancel]⟩

/-- Monotonicity of `Seminorm.quotient` in the seminorm argument. -/
theorem quotient_mono {p₁ p₂ : Seminorm 𝕜 E} (N : Submodule 𝕜 E) (h : p₁ ≤ p₂) :
    p₁.quotient N ≤ p₂.quotient N :=
  (p₂.quotient_le_iff N (p₁.quotient N)).mpr ((p₁.quotient_comp_mkQ_le N).trans h)

/-- Positive scalar homogeneity of `Seminorm.quotient`. -/
@[simp, grind =]
theorem quotient_smul (c : ℝ≥0) (p : Seminorm 𝕜 E) (N : Submodule 𝕜 E) :
    (c • p).quotient N = c • (p.quotient N) := by
  ext q
  have hset : (c • p) '' (N.mkQ ⁻¹' {q}) = ((c : ℝ) * ·) '' (p '' (N.mkQ ⁻¹' {q})) := by
    ext r
    simp only [mem_image, smul_apply, NNReal.smul_def, smul_eq_mul]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨p x, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩
  rw [quotient_def, smul_apply, NNReal.smul_def, smul_eq_mul, quotient_def, hset]
  exact Real.sInf_smul_of_nonneg c.coe_nonneg _

/-- Open `0`-balls of the quotient seminorm are exactly the images of open `0`-balls under
`N.mkQ`. -/
@[simp, grind =]
theorem quotient_ball_zero (p : Seminorm 𝕜 E) (N : Submodule 𝕜 E) (r : ℝ) :
    (p.quotient N).ball 0 r = N.mkQ '' (p.ball 0 r) := by
  ext q
  simp only [mem_ball_zero, mem_image]
  exact ⟨fun h ↦ let ⟨x, hx, hxr⟩ := exists_mkQ_eq_lt_of_quotient_lt h; ⟨x, hxr, hx⟩,
    fun ⟨x, hxr, hx⟩ ↦ hx ▸ (p.quotient_mkQ_le N x).trans_lt hxr⟩

/-- Every continuous seminorm induces a continuous quotient seminorm on `E ⧸ N`. -/
@[fun_prop]
theorem continuous_quotient [TopologicalSpace E] [IsTopologicalAddGroup E]
    {p : Seminorm 𝕜 E} (hp : Continuous p) (N : Submodule 𝕜 E) :
    Continuous (p.quotient N) :=
  N.isQuotientMap_mkQ.continuous_iff.mpr
    (Seminorm.continuous_of_le hp (p.quotient_comp_mkQ_le N))

end QuotientBasic

end Seminorm

end QuotientSeminorm

/-! ### `WithSeminorms`, `PolynormableSpace`, Fréchet, and nuclear quotient permanence -/

section QuotientPermanence

section WithSeminormsQuotient

variable {𝕜 E ι : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- If a nonempty directed seminorm family `f` generates the topology of `E`, then the quotient
seminorm family `i ↦ (f i).quotient N` generates the quotient topology on `E ⧸ N`. -/
theorem WithSeminorms.quotient [Nonempty ι] {f : SeminormFamily 𝕜 E ι}
    (hf : WithSeminorms f) (hdir : Directed (· ≤ ·) f) (N : Submodule 𝕜 E) :
    WithSeminorms (fun i ↦ (f i).quotient N) := by
  have := hf.toPolynormableSpace
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm (le_iInf fun i ↦ ?_) fun U hU ↦ ?_
  · rw [← Filter.tendsto_iff_comap]
    exact (Seminorm.continuous_quotient (hf.continuous_seminorm i) N).tendsto' 0 0 (map_zero _)
  · have hpre : N.mkQ ⁻¹' U ∈ 𝓝 (0 : E) :=
      N.continuous_mkQ.continuousAt.preimage_mem_nhds (by simpa using hU)
    obtain ⟨⟨s, r⟩, hr, hsr⟩ := hf.hasBasis_zero_ball.mem_iff.mp hpre
    obtain ⟨i, hi⟩ := hdir.finset_le s
    have hball_sub : ((f i).quotient N).ball 0 r ⊆ U := by
      rw [Seminorm.quotient_ball_zero]
      rintro _ ⟨x, hx, rfl⟩
      apply hsr
      rw [Seminorm.mem_ball_zero] at hx ⊢
      exact Seminorm.finset_sup_apply_lt hr fun j hj ↦ (hi j hj x).trans_lt hx
    refine Filter.mem_of_superset
      (Filter.mem_iInf_of_mem i
        ⟨Metric.ball 0 r, Metric.ball_mem_nhds 0 hr,
          (((f i).quotient N).ball_zero_eq_preimage_ball (r := r)).symm.subset⟩) hball_sub

/-- For any generating seminorm family `f` on `E` (not necessarily directed), the quotient
seminorms of finite suprema `s ↦ (s.sup f).quotient N` generate the quotient topology on
`E ⧸ N`. -/
theorem WithSeminorms.quotient_finsetSup {f : SeminormFamily 𝕜 E ι}
    (hf : WithSeminorms f) (N : Submodule 𝕜 E) :
    WithSeminorms (fun s : Finset ι ↦ (s.sup f).quotient N) := by
  have hsup : WithSeminorms (fun s : Finset ι ↦ s.sup f) :=
    hf.congr (fun s ↦ ⟨s, 1, by simp⟩) fun i ↦ ⟨{({i} : Finset ι)}, 1, by simp⟩
  have hdir : Directed (· ≤ ·) (fun s : Finset ι ↦ s.sup f) := by
    classical
    intro s₁ s₂
    exact ⟨s₁ ∪ s₂, Finset.sup_mono Finset.subset_union_left,
      Finset.sup_mono Finset.subset_union_right⟩
  exact hsup.quotient hdir N

/-- Every quotient of a polynormable space over a normed field is polynormable. -/
theorem PolynormableSpace.quotient [PolynormableSpace 𝕜 E] (N : Submodule 𝕜 E) :
    PolynormableSpace 𝕜 (E ⧸ N) :=
  ((PolynormableSpace.withSeminorms 𝕜 E).quotient_finsetSup N).toPolynormableSpace

end WithSeminormsQuotient

section FrechetQuotient

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E]

/-- **Fréchet quotient permanence**: the quotient `E ⧸ N` of a Fréchet space `E` by a closed
submodule `N`, equipped with its canonical topological-group uniformity
`IsTopologicalAddGroup.rightUniformSpace (E ⧸ N)`, is a Fréchet space. -/
theorem IsFrechetSpace.quotient [h : IsFrechetSpace 𝕜 E] (N : Submodule 𝕜 E)
    (hN : IsClosed (N : Set E)) :
    let _ : IsUniformAddGroup E := h.isUniformAddGroup
    @IsFrechetSpace 𝕜 (E ⧸ N) _ _ _ (IsTopologicalAddGroup.rightUniformSpace (E ⧸ N)) := by
  have := h.isUniformAddGroup
  have := h.firstCountableTopology
  have := h.t2Space
  have := h.completeSpace
  obtain ⟨p, hp_mono, hp⟩ := h.exists_monotone_nat
  have hpQ : WithSeminorms (fun n : ℕ ↦ (p n).quotient N) :=
    hp.quotient hp_mono.directed_le N
  let _ : UniformSpace (E ⧸ N) := IsTopologicalAddGroup.rightUniformSpace (E ⧸ N)
  have _ : IsUniformAddGroup (E ⧸ N) := isUniformAddGroup_of_addCommGroup
  have _ : T3Space (E ⧸ N) := Submodule.t3_quotient_of_isClosed N
  have _ : CompleteSpace (E ⧸ N) := QuotientAddGroup.completeSpace_right E N.toAddSubgroup
  exact IsFrechetSpace.of_withSeminorms hpQ

end FrechetQuotient

section NuclearQuotient

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

private noncomputable abbrev closedImage (p : Seminorm 𝕜 E) (N : Submodule 𝕜 E) :
    Submodule 𝕜 p.LocalCompletion :=
  (N.map p.toLocalCompletion).topologicalClosure

private lemma hasOrthogonalProjection_closedImage {p : Seminorm 𝕜 E} (hp : p.IsHilbert)
    (N : Submodule 𝕜 E) :
    let _ : InnerProductSpace 𝕜 p.LocalCompletion := Seminorm.LocalCompletion.innerProductSpace hp
    (closedImage p N).HasOrthogonalProjection := by
  let _ : InnerProductSpace 𝕜 p.LocalCompletion := Seminorm.LocalCompletion.innerProductSpace hp
  have _ : CompleteSpace (closedImage p N) :=
    (N.map p.toLocalCompletion).isClosed_topologicalClosure.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace (closedImage p N)

private lemma quotient_norm_eq_starProjection_orthogonal
    {p : Seminorm 𝕜 E} (hp : p.IsHilbert) (N : Submodule 𝕜 E) (x : E) :
    let _ : InnerProductSpace 𝕜 p.LocalCompletion := Seminorm.LocalCompletion.innerProductSpace hp
    have _ : (closedImage p N).HasOrthogonalProjection := hasOrthogonalProjection_closedImage hp N
    p.quotient N (N.mkQ x) =
      ‖(closedImage p N)ᗮ.orthogonalProjectionOnto (p.toLocalCompletion x)‖ := by
  dsimp only
  let _ : InnerProductSpace 𝕜 p.LocalCompletion := Seminorm.LocalCompletion.innerProductSpace hp
  let M := closedImage p N
  have _ : M.HasOrthogonalProjection := hasOrthogonalProjection_closedImage hp N
  have hnorm : ‖Mᗮ.orthogonalProjectionOnto (p.toLocalCompletion x)‖ =
      Metric.infDist (p.toLocalCompletion x) (p.toLocalCompletion '' (N : Set E)) := by
    have hcoe : ‖Mᗮ.orthogonalProjectionOnto (p.toLocalCompletion x)‖ =
        dist (p.toLocalCompletion x) (M.starProjection (p.toLocalCompletion x)) := by
      rw [Submodule.orthogonalProjectionOnto_orthogonal]
      change ‖p.toLocalCompletion x - M.starProjection (p.toLocalCompletion x)‖ = _
      rw [dist_eq_norm]
    rw [hcoe, M.dist_starProjection_eq_infDist]
    have hM_set : (M : Set p.LocalCompletion) = closure (p.toLocalCompletion '' (N : Set E)) := rfl
    rw [hM_set, Metric.infDist_closure]
  rw [hnorm, Metric.infDist_eq_iInf, p.quotient_mkQ_eq_sInf]
  have hnonempty : ({ r : ℝ | ∃ y ∈ N, p (x + y) = r }).Nonempty := ⟨p (x + 0), 0, N.zero_mem, rfl⟩
  have hbdd : BddBelow { r : ℝ | ∃ y ∈ N, p (x + y) = r } :=
    ⟨0, by rintro _ ⟨y, -, rfl⟩; exact apply_nonneg p _⟩
  have hbdd' : BddBelow (Set.range fun y : (p.toLocalCompletion '' (N : Set E)) ↦
      dist (p.toLocalCompletion x) (y : p.LocalCompletion)) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact dist_nonneg⟩
  have : Nonempty (p.toLocalCompletion '' (N : Set E)) := ⟨⟨0, 0, N.zero_mem, map_zero _⟩⟩
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun ⟨w, y, hyN, hw⟩ ↦ ?_
    have hdist : dist (p.toLocalCompletion x) w = p (x + (-y)) := by
      rw [← hw, dist_eq_norm, ← map_sub, Seminorm.norm_toLocalCompletion, sub_eq_add_neg]
    rw [hdist]
    exact csInf_le hbdd ⟨-y, N.neg_mem hyN, rfl⟩
  · refine le_csInf hnonempty ?_
    rintro _ ⟨y, hyN, rfl⟩
    have hle := ciInf_le hbdd' ⟨p.toLocalCompletion (-y), ⟨-y, N.neg_mem hyN, rfl⟩⟩
    have hdist : dist (p.toLocalCompletion x) (p.toLocalCompletion (-y)) = p (x + y) := by
      rw [dist_eq_norm, ← map_sub, sub_neg_eq_add, Seminorm.norm_toLocalCompletion]
    rwa [hdist] at hle

/-- Canonical linear isometry equivalence between `(p.quotient N).LocalCompletion` and the
orthogonal complement `(closedImage p N)ᗮ` in `p.LocalCompletion` for a Hilbert seminorm `p`. -/
private lemma exists_hilbertQuotientLocalCompletionEquiv {p : Seminorm 𝕜 E} (hp : p.IsHilbert)
    (N : Submodule 𝕜 E) :
    let _ : InnerProductSpace 𝕜 p.LocalCompletion := Seminorm.LocalCompletion.innerProductSpace hp
    have _ : (closedImage p N).HasOrthogonalProjection := hasOrthogonalProjection_closedImage hp N
    ∃ e : (p.quotient N).LocalCompletion ≃ₗᵢ[𝕜] (closedImage p N)ᗮ,
      ∀ x : E, e ((p.quotient N).toLocalCompletion (N.mkQ x)) =
        (closedImage p N)ᗮ.orthogonalProjectionOnto (p.toLocalCompletion x) := by
  dsimp only
  let _ : InnerProductSpace 𝕜 p.LocalCompletion := Seminorm.LocalCompletion.innerProductSpace hp
  let M := closedImage p N
  have _ : M.HasOrthogonalProjection := hasOrthogonalProjection_closedImage hp N
  have _ : CompleteSpace Mᗮ := M.isClosed_orthogonal.completeSpace_coe
  have hker : N ≤ LinearMap.ker (Mᗮ.orthogonalProjectionOnto.toLinearMap.comp
      p.toLocalCompletion) := fun y hy ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    have hyM : p.toLocalCompletion y ∈ M :=
      (N.map p.toLocalCompletion).le_topologicalClosure (Submodule.mem_map_of_mem hy)
    ext
    rw [Submodule.orthogonalProjectionOnto_orthogonal]
    simp [Submodule.starProjection_eq_self_iff.mpr hyM]
  let f : (E ⧸ N) →ₗ[𝕜] Mᗮ :=
    N.liftQ (Mᗮ.orthogonalProjectionOnto.toLinearMap.comp p.toLocalCompletion) hker
  have hf_norm : ∀ q : E ⧸ N, ‖f q‖ = p.quotient N q := fun q ↦ by
    obtain ⟨x, rfl⟩ := N.mkQ_surjective q
    exact (quotient_norm_eq_starProjection_orthogonal hp N x).symm
  let g : (p.quotient N).LocalCompletion →L[𝕜] Mᗮ :=
    (p.quotient N).localCompletionLift f 1 fun q ↦ by rw [one_mul, hf_norm q]
  let ι : (p.quotient N).LocalCompletion →ₗᵢ[𝕜] Mᗮ :=
    { toLinearMap := g.toLinearMap
      norm_map' := fun z ↦ by
        induction z using (p.quotient N).localCompletionInduction with
        | hclosed => exact isClosed_eq (continuous_norm.comp g.continuous) continuous_norm
        | ih q =>
          change ‖g ((p.quotient N).toLocalCompletion q)‖ = ‖(p.quotient N).toLocalCompletion q‖
          rw [Seminorm.localCompletionLift_apply_toLocalCompletion, Seminorm.norm_toLocalCompletion,
            hf_norm q] }
  have hsurj : Function.Surjective ι := by
    have hclosed : IsClosed (Set.range ι) := ι.isometry.isClosedEmbedding.isClosed_range
    have hdense : DenseRange ι := by
      have hproj_surj : Function.Surjective Mᗮ.orthogonalProjectionOnto := fun v ↦
        ⟨(v : p.LocalCompletion), Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v⟩
      refine (hproj_surj.denseRange.comp p.denseRange_toLocalCompletion
        Mᗮ.orthogonalProjectionOnto.continuous).mono ?_
      rintro _ ⟨x, rfl⟩
      refine ⟨(p.quotient N).toLocalCompletion (N.mkQ x), ?_⟩
      change g ((p.quotient N).toLocalCompletion (N.mkQ x)) = _
      rw [Seminorm.localCompletionLift_apply_toLocalCompletion]; rfl
    intro v
    have hmem : v ∈ Set.range ι := by rw [← hclosed.closure_eq, hdense.closure_eq]; trivial
    exact hmem
  refine ⟨LinearIsometryEquiv.ofSurjective ι hsurj, fun x ↦ ?_⟩
  change g ((p.quotient N).toLocalCompletion (N.mkQ x)) = _
  rw [Seminorm.localCompletionLift_apply_toLocalCompletion]
  rfl

/-- Every quotient of a Hilbert seminorm is again a Hilbert seminorm. -/
theorem Seminorm.IsHilbert.quotient {p : Seminorm 𝕜 E} (hp : p.IsHilbert) (N : Submodule 𝕜 E) :
    (p.quotient N).IsHilbert := by
  let _ : InnerProductSpace 𝕜 p.LocalCompletion := Seminorm.LocalCompletion.innerProductSpace hp
  have _ : (closedImage p N).HasOrthogonalProjection := hasOrthogonalProjection_closedImage hp N
  obtain ⟨e, -⟩ := exists_hilbertQuotientLocalCompletionEquiv hp N
  intro q₁ q₂
  have hnorm : ∀ q : E ⧸ N, p.quotient N q = ‖e ((p.quotient N).toLocalCompletion q)‖ := fun q ↦ by
    rw [e.norm_map, Seminorm.norm_toLocalCompletion]
  rw [hnorm (q₁ + q₂), hnorm (q₁ - q₂), hnorm q₁, hnorm q₂, map_add, map_add, map_sub, map_sub]
  exact parallelogram_law_with_norm_mul 𝕜
    (e ((p.quotient N).toLocalCompletion q₁)) (e ((p.quotient N).toLocalCompletion q₂))

/-- **Nuclear quotient permanence**: every quotient `E ⧸ N` of a nuclear topological vector space
`E` over `[RCLike 𝕜]` is nuclear. -/
theorem IsNuclearSpace.quotient [TopologicalSpace E] [IsTopologicalAddGroup E]
    [h : IsNuclearSpace 𝕜 E] (N : Submodule 𝕜 E) :
    IsNuclearSpace 𝕜 (E ⧸ N) := by
  refine ⟨fun r hr ↦ ?_⟩
  let rE : Seminorm 𝕜 E := r.comp N.mkQ
  have hrE : Continuous rE := hr.comp N.continuous_mkQ
  obtain ⟨p, hp_cont, hp_hilb, hrE_le_p⟩ := h.exists_isHilbert_between hrE
  obtain ⟨q₀, hq₀_cont, hp_le_q₀, hnuc₀⟩ := h.exists_le_mem_nuclearOperators p hp_cont
  obtain ⟨q, hq_cont, hq_hilb, hq₀_le_q⟩ := h.exists_isHilbert_between hq₀_cont
  have hpq : p ≤ q := hp_le_q₀.trans hq₀_le_q
  have hnuc : Seminorm.localLinkingOfLe hpq ∈
      TauCeti.nuclearOperators 𝕜 q.LocalCompletion p.LocalCompletion := by
    rw [← Seminorm.localLinkingOfLe_comp hp_le_q₀ hq₀_le_q]
    exact TauCeti.comp_right_mem_nuclearOperators hnuc₀ _
  have hr_le_pQ : r ≤ p.quotient N := (p.quotient_le_iff N r).mpr hrE_le_p
  have hpQ_le_qQ : p.quotient N ≤ q.quotient N := Seminorm.quotient_mono N hpq
  refine ⟨q.quotient N, Seminorm.continuous_quotient hq_cont N, hr_le_pQ.trans hpQ_le_qQ, ?_⟩
  let _ : InnerProductSpace 𝕜 p.LocalCompletion :=
    Seminorm.LocalCompletion.innerProductSpace hp_hilb
  let _ : InnerProductSpace 𝕜 q.LocalCompletion :=
    Seminorm.LocalCompletion.innerProductSpace hq_hilb
  let Mp : Submodule 𝕜 p.LocalCompletion := (N.map p.toLocalCompletion).topologicalClosure
  let Mq : Submodule 𝕜 q.LocalCompletion := (N.map q.toLocalCompletion).topologicalClosure
  have _ : CompleteSpace Mp :=
    (N.map p.toLocalCompletion).isClosed_topologicalClosure.completeSpace_coe
  have _ : CompleteSpace Mq :=
    (N.map q.toLocalCompletion).isClosed_topologicalClosure.completeSpace_coe
  have _ : Mp.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Mp
  have _ : Mq.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Mq
  obtain ⟨ep, hep_apply⟩ := exists_hilbertQuotientLocalCompletionEquiv hp_hilb N
  obtain ⟨eqQ, heqQ_apply'⟩ := exists_hilbertQuotientLocalCompletionEquiv hq_hilb N
  let J : q.LocalCompletion →L[𝕜] p.LocalCompletion := Seminorm.localLinkingOfLe hpq
  have hJ_maps : ∀ w ∈ Mq, J w ∈ Mp := by
    have hpre : (J ⁻¹' (Mp : Set p.LocalCompletion)) ⊇ (N.map q.toLocalCompletion : Set _) := by
      rintro _ ⟨y, hyN, rfl⟩
      change J (q.toLocalCompletion y) ∈ Mp
      rw [Seminorm.localLinkingOfLe_apply_toLocalCompletion]
      exact (N.map p.toLocalCompletion).le_topologicalClosure (Submodule.mem_map_of_mem hyN)
    exact closure_minimal hpre
      ((N.map p.toLocalCompletion).isClosed_topologicalClosure.preimage J.continuous)
  have hfac_Q : Seminorm.localLinkingOfLe hpQ_le_qQ =
      (ep.symm.toLinearIsometry.toContinuousLinearMap.comp Mpᗮ.orthogonalProjectionOnto).comp
        (J.comp (Mqᗮ.subtypeL.comp eqQ.toLinearIsometry.toContinuousLinearMap)) := by
    ext z
    induction z using (q.quotient N).localCompletionInduction with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u =>
      obtain ⟨x, rfl⟩ := N.mkQ_surjective u
      have heqQ_apply : (eqQ ((q.quotient N).toLocalCompletion (N.mkQ x)) : q.LocalCompletion) =
          q.toLocalCompletion x - Mq.starProjection (q.toLocalCompletion x) := by
        rw [heqQ_apply' x, Submodule.orthogonalProjectionOnto_orthogonal]
      have hJ_proj_mem : J (Mq.starProjection (q.toLocalCompletion x)) ∈ Mp :=
        hJ_maps _ (Submodule.coe_mem (Mq.orthogonalProjectionOnto (q.toLocalCompletion x)))
      have hMp_proj : Mpᗮ.orthogonalProjectionOnto
          (J (q.toLocalCompletion x - Mq.starProjection (q.toLocalCompletion x))) =
          Mpᗮ.orthogonalProjectionOnto (p.toLocalCompletion x) := by
        rw [map_sub, Seminorm.localLinkingOfLe_apply_toLocalCompletion, map_sub]
        have hzero : Mpᗮ.orthogonalProjectionOnto
            (J (Mq.starProjection (q.toLocalCompletion x))) = 0 := by
          ext
          rw [Submodule.orthogonalProjectionOnto_orthogonal]
          simp [Submodule.starProjection_eq_self_iff.mpr hJ_proj_mem]
        rw [hzero, sub_zero]
      simp only [Seminorm.localLinkingOfLe_apply_toLocalCompletion, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        Submodule.coe_subtypeL, Submodule.coe_subtype]
      rw [heqQ_apply, hMp_proj, ← hep_apply x, LinearIsometryEquiv.symm_apply_apply]
  have hnuc_Q : Seminorm.localLinkingOfLe hpQ_le_qQ ∈
      TauCeti.nuclearOperators 𝕜 (q.quotient N).LocalCompletion (p.quotient N).LocalCompletion := by
    rw [hfac_Q]
    exact TauCeti.comp_left_mem_nuclearOperators _ (TauCeti.comp_right_mem_nuclearOperators hnuc _)
  rw [← Seminorm.localLinkingOfLe_comp hr_le_pQ hpQ_le_qQ]
  exact TauCeti.comp_left_mem_nuclearOperators _ hnuc_Q

end NuclearQuotient

end QuotientPermanence

/-! ### Closed-range Fréchet injections and complete embeddings -/

section ClosedRangeFrechet

/-- Every injective topological homomorphism from a complete uniform additive group into a
Hausdorff topological additive group has closed range. -/
theorem LinearMap.IsInjectiveTopologicalHomomorphism.isClosed_range_of_completeSpace
    {𝕜 E F : Type*} [SeminormedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [T2Space F]
    {A : E →ₗ[𝕜] F} (hA : A.IsInjectiveTopologicalHomomorphism) :
    IsClosed (Set.range A) := by
  let _ : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  have _ : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  have hu : IsUniformInducing A :=
    AddMonoidHom.isUniformInducing_of_isInducing (f := A.toAddMonoidHom) hA.isEmbedding.isInducing
  exact hu.isComplete_range.isClosed

/-- **Closed-range Fréchet injections are topological embeddings**: an injective continuous linear
map with closed range between Fréchet spaces over `[RCLike 𝕜]` is an injective topological
homomorphism (via De Wilde's open mapping theorem onto its closed range). -/
theorem ContinuousLinearMap.isInjectiveTopologicalHomomorphism_of_isClosed_range
    {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hE : IsFrechetSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [hF : IsFrechetSpace 𝕜 F]
    (u : E →L[𝕜] F) (hu_inj : Function.Injective u) (hu_closed : IsClosed (Set.range u)) :
    LinearMap.IsInjectiveTopologicalHomomorphism u.toLinearMap := by
  have := hE.isUniformAddGroup; have := hE.firstCountableTopology
  have := hE.t2Space; have := hE.completeSpace
  have := hF.isUniformAddGroup; have := hF.firstCountableTopology
  have := hF.t2Space; have := hF.completeSpace
  have : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have : ContinuousSMul 𝕜 F := (PolynormableSpace.withSeminorms 𝕜 F).continuousSMul
  let _ : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  let _ : Module ℝ F := Module.restrictScalars ℝ 𝕜 F
  have _ : IsScalarTower ℝ 𝕜 F := IsScalarTower.restrictScalars ℝ 𝕜 F
  have _ : LocallyConvexSpace ℝ E := hE.locallyConvexSpace
  have _ : WebbedSpace 𝕜 E := WebbedSpace.of_complete_firstCountable_polynormable
  let R : Submodule 𝕜 F := LinearMap.range u.toLinearMap
  have hR_frechet : IsFrechetSpace 𝕜 R := hF.submodule_of_isClosed hu_closed
  have := hR_frechet.isUniformAddGroup; have := hR_frechet.firstCountableTopology
  have := hR_frechet.t2Space; have _ : BaireSpace R := hR_frechet.baireSpace
  let uR : E →L[𝕜] R := u.codRestrict R fun x ↦ LinearMap.mem_range_self u.toLinearMap x
  have huR_surj : Function.Surjective uR := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  have huR_inj : Function.Injective uR := fun x₁ x₂ h ↦ hu_inj (congr_arg Subtype.val h)
  have huR_open : IsOpenMap uR := uR.isOpenMap_of_webbedSpace huR_surj
  have huR_emb : Topology.IsEmbedding uR :=
    ⟨⟨TopologicalSpace.ext_iff.mpr fun s ↦
      ⟨fun hs ↦ ⟨uR '' s, huR_open s hs, Set.preimage_image_eq s huR_inj⟩,
       fun ⟨t, ht, hts⟩ ↦ hts ▸ ht.preimage uR.continuous⟩⟩, huR_inj⟩
  have hu_emb : Topology.IsEmbedding u := by
    have hcomp : (u : E → F) = Subtype.val ∘ uR := rfl
    rw [hcomp]
    exact Topology.IsEmbedding.subtypeVal.comp huR_emb
  exact ⟨u.continuous, hu_emb⟩

/-- Between Fréchet spaces over `[RCLike 𝕜]`, a continuous linear map is an injective topological
homomorphism if and only if it is injective with closed range. -/
theorem ContinuousLinearMap.isInjectiveTopologicalHomomorphism_iff_injective_and_isClosed_range
    {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hE : IsFrechetSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [hF : IsFrechetSpace 𝕜 F]
    (u : E →L[𝕜] F) :
    LinearMap.IsInjectiveTopologicalHomomorphism u.toLinearMap ↔
      Function.Injective u ∧ IsClosed (Set.range u) := by
  have := hE.isUniformAddGroup; have := hE.completeSpace
  have := hF.isUniformAddGroup; have := hF.t2Space
  exact ⟨fun hu ↦ ⟨hu.injective, hu.isClosed_range_of_completeSpace⟩,
    fun ⟨hinj, hclosed⟩ ↦ u.isInjectiveTopologicalHomomorphism_of_isClosed_range hinj hclosed⟩

end ClosedRangeFrechet

/-! ### Hahn–Banach transpose surjectivity and the Dieudonné–Schwartz converse -/

section HomomorphismTransposeDuality

/-- **Hahn–Banach transpose surjectivity**: if `u : E →L[𝕜] F` is an injective topological
homomorphism into a polynormable space `F` over `[RCLike 𝕜]`, then the dual transpose
`ψ ↦ ψ.comp u` (equivalently `u.precomp 𝕜`) is surjective. -/
theorem LinearMap.IsInjectiveTopologicalHomomorphism.surjective_precomp
    {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
    {u : E →L[𝕜] F} (hu : LinearMap.IsInjectiveTopologicalHomomorphism u.toLinearMap) :
    Function.Surjective (fun ψ : F →L[𝕜] 𝕜 ↦ ψ.comp u) := by
  intro φ
  let R : Submodule 𝕜 F := LinearMap.range u.toLinearMap
  let uR : E ≃ₗ[𝕜] R := LinearEquiv.ofInjective u.toLinearMap hu.injective
  have huR_cont : Continuous uR :=
    u.continuous.subtype_mk fun x ↦ LinearMap.mem_range_self u.toLinearMap x
  have huR_emb : Topology.IsEmbedding uR := by
    have hcomp : (u : E → F) = Subtype.val ∘ uR := rfl
    exact Topology.IsEmbedding.of_comp huR_cont continuous_subtypeVal (hcomp ▸ hu.isEmbedding)
  have huR_symm_cont : Continuous uR.symm := by
    have hsymm : (uR.symm : R → E) = (huR_emb.toHomeomorphOfSurjective uR.surjective).symm := by
      funext y
      apply huR_emb.injective
      change uR (uR.symm y) = (huR_emb.toHomeomorphOfSurjective uR.surjective)
        ((huR_emb.toHomeomorphOfSurjective uR.surjective).symm y)
      rw [uR.apply_symm_apply, Homeomorph.apply_symm_apply]
    rw [hsymm]
    exact (huR_emb.toHomeomorphOfSurjective uR.surjective).symm.continuous
  let φR : StrongDual 𝕜 R := φ.comp ⟨uR.symm.toLinearMap, huR_symm_cont⟩
  obtain ⟨ψ, hψ⟩ := StrongDual.exists_extension R φR
  refine ⟨ψ, ?_⟩
  ext x
  have hux : u x = (uR x : F) := rfl
  rw [ContinuousLinearMap.comp_apply, hux, hψ (uR x)]
  change φ (uR.symm (uR x)) = φ x
  rw [uR.symm_apply_apply]

/-- Locally convex variant of `LinearMap.IsInjectiveTopologicalHomomorphism.surjective_precomp`
for `[LocallyConvexSpace ℝ F]`. -/
theorem LinearMap.IsInjectiveTopologicalHomomorphism.surjective_precomp_of_locallyConvex
    {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [LocallyConvexSpace ℝ F]
    {u : E →L[𝕜] F} (hu : LinearMap.IsInjectiveTopologicalHomomorphism u.toLinearMap) :
    Function.Surjective (fun ψ : F →L[𝕜] 𝕜 ↦ ψ.comp u) := by
  have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  let _ : LocallyConvexSpace 𝕜 F := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
  let _ : PolynormableSpace 𝕜 F := LocallyConvexSpace.toPolynormableSpace
  exact hu.surjective_precomp

/-- Baire + Banach–Alaoglu seminorm domination step for the Dieudonné–Schwartz theorem. -/
private lemma exists_seminorm_dom_of_surjective_precomp
    {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul 𝕜 F]
    {p : Seminorm 𝕜 E} (hp : Continuous p) {q : ℕ → Seminorm 𝕜 F}
    (hq_mono : Monotone q) (hq : WithSeminorms q)
    (u : E →L[𝕜] F) (hsurj : Function.Surjective (fun ψ : F →L[𝕜] 𝕜 ↦ ψ.comp u)) :
    ∃ (m : ℕ) (C : ℝ≥0), p ≤ C • (q m).comp u.toLinearMap := by
  let B := StrongDual 𝕜 p.LocalCompletion
  let A : ℕ → Set B := fun m ↦
    { φ : B | ∃ ψ : F →L[𝕜] 𝕜,
      (∀ y : F, ‖ψ y‖ ≤ ((m : ℝ) + 1) * q m y) ∧
      ∀ x : E, ψ (u x) = φ (p.toLocalCompletion x) }
  have hcov : (⋃ m : ℕ, A m) = Set.univ := by
    refine Set.eq_univ_of_forall fun φ ↦ ?_
    let φE : E →L[𝕜] 𝕜 :=
      ⟨φ.toLinearMap.comp p.toLocalCompletion,
        φ.continuous.comp (p.continuous_toLocalCompletion hp)⟩
    obtain ⟨ψ, hψ⟩ := hsurj φE
    obtain ⟨s, C, -, hψ_le⟩ := Seminorm.bound_of_continuous hq ψ.toSeminorm ψ.continuous.norm
    obtain ⟨n, hn⟩ := hq_mono.directed_le.finset_le s
    let m : ℕ := max n ⌈(C : ℝ)⌉₊
    refine Set.mem_iUnion.mpr ⟨m, ψ, fun y ↦ ?_, fun x ↦ congr_arg (fun f : E →L[𝕜] 𝕜 ↦ f x) hψ⟩
    have hCy : ‖ψ y‖ ≤ (C : ℝ) * q n y :=
      (hψ_le y).trans (mul_le_mul_of_nonneg_left
        (Finset.sup_le (fun j hj ↦ hn j hj) y) C.coe_nonneg)
    have hCm : (C : ℝ) ≤ (m : ℝ) + 1 := by
      have h1 : (⌈(C : ℝ)⌉₊ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right n ⌈(C : ℝ)⌉₊)
      linarith [Nat.le_ceil (C : ℝ)]
    exact hCy.trans (mul_le_mul hCm (hq_mono (le_max_left n ⌈(C : ℝ)⌉₊) y)
      (apply_nonneg _ _) (by positivity))
  have hclosed : ∀ m : ℕ, IsClosed (A m) := fun m ↦ by
    rw [← isSeqClosed_iff_isClosed]
    intro φs φ hφs hlim
    let R : ℝ := (m : ℝ) + 1
    have hR_pos : 0 < R := by positivity
    let V : Set F := (q m).closedBall 0 R⁻¹
    have hV_nhds : V ∈ 𝓝 (0 : F) :=
      Filter.mem_of_superset ((q m).ball_mem_nhds (hq.continuous_seminorm m) (inv_pos.mpr hR_pos))
        (Seminorm.ball_subset_closedBall _ _ _)
    have hK_cpt : IsCompact (WeakDual.polar 𝕜 V) := WeakDual.isCompact_polar_of_mem_nhds hV_nhds
    choose ψs hψs_le hψs_eq using hφs
    let ψw : ℕ → WeakDual 𝕜 F := fun n ↦ StrongDual.toWeakDual (ψs n)
    have hψw_mem : ∀ n : ℕ, ψw n ∈ WeakDual.polar 𝕜 V := fun n y hy ↦ by
      rw [Seminorm.mem_closedBall_zero] at hy
      calc ‖ψw n y‖ ≤ R * q m y := hψs_le n y
        _ ≤ R * R⁻¹ := mul_le_mul_of_nonneg_left hy hR_pos.le
        _ = 1 := mul_inv_cancel₀ hR_pos.ne'
    obtain ⟨ψ, hψ_mem, hψ_cl⟩ :=
      hK_cpt.exists_mapClusterPt (f := atTop) (u := ψw)
        (tendsto_principal.mpr (Filter.Eventually.of_forall hψw_mem))
    refine ⟨ψ.toStrongDual, fun y ↦ ?_, fun x ↦ ?_⟩
    · have hle := Seminorm.le_inv_smul_of_le_one_of_le (p₀ := q m) (q := ψ.toStrongDual.toSeminorm)
        (r := R⁻¹) (inv_pos.mpr hR_pos) fun z hz ↦
          hψ_mem z (by simpa [V, Seminorm.mem_closedBall_zero] using hz)
      have hy := hle y
      change ‖ψ.toStrongDual y‖ ≤ ((R⁻¹)⁻¹.toNNReal : ℝ) * q m y at hy
      rwa [inv_inv, Real.coe_toNNReal _ hR_pos.le] at hy
    · have hcl_eval : MapClusterPt (ψ (u x)) atTop (fun n ↦ ψw n (u x)) :=
        hψ_cl.map (WeakDual.continuous_eval continuous_id (u x)).continuousAt tendsto_map
      have hlim_eval : Tendsto (fun n ↦ ψw n (u x)) atTop (𝓝 (φ (p.toLocalCompletion x))) := by
        have heq : (fun n ↦ ψw n (u x)) = fun n ↦ φs n (p.toLocalCompletion x) :=
          funext fun n ↦ hψs_eq n x
        rw [heq]
        exact ((ContinuousLinearMap.apply 𝕜 𝕜 (p.toLocalCompletion x)).continuous.tendsto φ).comp
          hlim
      have hne : NeBot (𝓝 (ψ (u x)) ⊓ 𝓝 (φ (p.toLocalCompletion x))) := by
        rw [MapClusterPt, ClusterPt] at hcl_eval
        exact neBot_of_le (le_inf inf_le_left (inf_le_right.trans hlim_eval))
      exact eq_of_nhds_neBot hne
  obtain ⟨m, φ₀, hφ₀⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcov
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hφ₀)
  let r' : ℝ := r / 2
  have hr'_pos : 0 < r' := half_pos hr_pos
  have hball_sub : Metric.closedBall (0 : B) r' ⊆ A m := by
    intro φ hφ
    rw [Metric.mem_closedBall, dist_zero_right] at hφ
    obtain ⟨ψ₁, hψ₁_le, hψ₁_eq⟩ := hr_sub (show φ₀ + φ ∈ Metric.ball φ₀ r by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hφ.trans_lt (half_lt_self hr_pos))
    obtain ⟨ψ₂, hψ₂_le, hψ₂_eq⟩ := hr_sub (show φ₀ - φ ∈ Metric.ball φ₀ r by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hφ.trans_lt (half_lt_self hr_pos))
    refine ⟨((2⁻¹ : ℝ) : 𝕜) • (ψ₁ - ψ₂), fun y ↦ ?_, fun x ↦ ?_⟩
    · simp only [smul_apply, sub_apply, norm_smul,
        RCLike.norm_ofReal, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹)]
      linarith [norm_sub_le (ψ₁ y) (ψ₂ y), hψ₁_le y, hψ₂_le y]
    · simp only [smul_apply, sub_apply, hψ₁_eq x, hψ₂_eq x, add_apply]
      rw [show φ₀ (p.toLocalCompletion x) + φ (p.toLocalCompletion x) -
          (φ₀ (p.toLocalCompletion x) - φ (p.toLocalCompletion x)) =
          ((2 : ℝ) : 𝕜) • φ (p.toLocalCompletion x) by rw [RCLike.ofReal_ofNat, two_smul]; ring]
      rw [smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ two_ne_zero, RCLike.ofReal_one, one_smul]
  refine ⟨m, (((m : ℝ) + 1) / r').toNNReal, fun x ↦ ?_⟩
  change p x ≤ ((((m : ℝ) + 1) / r').toNNReal : ℝ) * q m (u x)
  rw [Real.coe_toNNReal _ (by positivity)]
  obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector'' 𝕜 (p.toLocalCompletion x)
  have hφ_mem : ((r' : 𝕜) • g : B) ∈ Metric.closedBall (0 : B) r' := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, RCLike.norm_ofReal, abs_of_pos hr'_pos]
    exact mul_le_of_le_one_right hr'_pos.le hg_norm
  obtain ⟨ψ, hψ_le, hψ_eq⟩ := hball_sub hφ_mem
  have hval : ‖ψ (u x)‖ = r' * p x := by
    rw [hψ_eq x]
    change ‖(r' : 𝕜) • g (p.toLocalCompletion x)‖ = r' * p x
    rw [hg_val, Seminorm.norm_toLocalCompletion, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
      RCLike.norm_ofReal, abs_of_pos hr'_pos, abs_of_nonneg (apply_nonneg p x)]
  rw [div_mul_eq_mul_div, le_div_iff₀' hr'_pos]
  exact hval ▸ hψ_le (u x)

/-- **Dieudonné–Schwartz theorem for Fréchet spaces**: if `u : E →L[𝕜] F` is a continuous linear
map between Fréchet spaces over `[RCLike 𝕜]` whose dual transpose `ψ ↦ ψ.comp u` is surjective,
then `u` is an injective topological homomorphism. -/
theorem ContinuousLinearMap.isInjectiveTopologicalHomomorphism_of_surjective_precomp
    {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hE : IsFrechetSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [hF : IsFrechetSpace 𝕜 F]
    (u : E →L[𝕜] F) (hsurj : Function.Surjective (fun ψ : F →L[𝕜] 𝕜 ↦ ψ.comp u)) :
    LinearMap.IsInjectiveTopologicalHomomorphism u.toLinearMap := by
  have := hE.isUniformAddGroup; have := hE.t2Space; have := hF.isUniformAddGroup
  have : ContinuousSMul 𝕜 F := (PolynormableSpace.withSeminorms 𝕜 F).continuousSMul
  obtain ⟨p, -, hp⟩ := hE.exists_monotone_nat
  obtain ⟨q, hq_mono, hq⟩ := hF.exists_monotone_nat
  have hcomp_ws : WithSeminorms (SeminormFamily.comp q u.toLinearMap) := by
    refine hp.congr ?_ ?_
    · intro m
      obtain ⟨s, C, -, hle⟩ :=
        Seminorm.bound_of_continuous hp ((q m).comp u.toLinearMap)
          ((hq.continuous_seminorm m).comp u.continuous)
      exact ⟨s, C, hle⟩
    · intro k
      obtain ⟨m, C, hle⟩ :=
        exists_seminorm_dom_of_surjective_precomp (hp.continuous_seminorm k) hq_mono hq u hsurj
      exact ⟨{m}, C, by simpa [SeminormFamily.comp_apply] using hle⟩
  have hind : Topology.IsInducing u :=
    (LinearMap.isInducing_iff_withSeminorms_comp hq u.toLinearMap).mpr hcomp_ws
  have hinj : Function.Injective u := by
    intro x₁ x₂ hux
    apply sub_eq_zero.mp
    by_contra hne
    have hnhds : ({0}ᶜ : Set E) ∈ 𝓝 (x₁ - x₂) := isOpen_compl_singleton.mem_nhds hne
    rw [hind.nhds_eq_comap, show u (x₁ - x₂) = u 0 by simp [hux]] at hnhds
    rcases Filter.mem_comap.mp hnhds with ⟨U, hU, hsub⟩
    exact hsub (show u 0 ∈ U from mem_of_mem_nhds hU) rfl
  exact ⟨u.continuous, ⟨hind, hinj⟩⟩

/-- If `u : E →L[𝕜] F` between Fréchet spaces over `[RCLike 𝕜]` has surjective dual transpose,
then `u` has closed range. -/
theorem ContinuousLinearMap.isClosed_range_of_surjective_precomp
    {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hE : IsFrechetSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [hF : IsFrechetSpace 𝕜 F]
    (u : E →L[𝕜] F) (hsurj : Function.Surjective (fun ψ : F →L[𝕜] 𝕜 ↦ ψ.comp u)) :
    IsClosed (Set.range u) := by
  have := hE.isUniformAddGroup; have := hE.completeSpace
  have := hF.isUniformAddGroup; have := hF.t2Space
  exact (u.isInjectiveTopologicalHomomorphism_of_surjective_precomp
    hsurj).isClosed_range_of_completeSpace

/-- **Full Fréchet homomorphism–transpose duality**: a continuous linear map `u : E →L[𝕜] F`
between Fréchet spaces over `[RCLike 𝕜]` is an injective topological homomorphism if and only if
its dual transpose `ψ ↦ ψ.comp u` (equivalently `u.precomp 𝕜`) is surjective. -/
theorem ContinuousLinearMap.isInjectiveTopologicalHomomorphism_iff_surjective_precomp
    {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsFrechetSpace 𝕜 F]
    (u : E →L[𝕜] F) :
    LinearMap.IsInjectiveTopologicalHomomorphism u.toLinearMap ↔
      Function.Surjective (fun ψ : F →L[𝕜] 𝕜 ↦ ψ.comp u) :=
  ⟨fun hu ↦ hu.surjective_precomp, u.isInjectiveTopologicalHomomorphism_of_surjective_precomp⟩

/-- Between Fréchet spaces over `[RCLike 𝕜]`, the dual transpose `ψ ↦ ψ.comp u` is surjective if
and only if `u` is injective with closed range. -/
theorem ContinuousLinearMap.surjective_precomp_iff_injective_and_isClosed_range
    {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsFrechetSpace 𝕜 F]
    (u : E →L[𝕜] F) :
    Function.Surjective (fun ψ : F →L[𝕜] 𝕜 ↦ ψ.comp u) ↔
      Function.Injective u ∧ IsClosed (Set.range u) :=
  u.isInjectiveTopologicalHomomorphism_iff_surjective_precomp.symm.trans
    u.isInjectiveTopologicalHomomorphism_iff_injective_and_isClosed_range

/-- `ContinuousLinearMap.precomp` form of `surjective_precomp`: for an injective topological
homomorphism `u : E →L[𝕜] F` into a polynormable space over `[RCLike 𝕜]`, the continuous dual
transpose `u.precomp 𝕜 : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E` is surjective. -/
theorem LinearMap.IsInjectiveTopologicalHomomorphism.surjective_precompCLM
    {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
    {u : E →L[𝕜] F} (hu : LinearMap.IsInjectiveTopologicalHomomorphism u.toLinearMap) :
    Function.Surjective (u.precomp 𝕜 : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) :=
  hu.surjective_precomp

/-- `ContinuousLinearMap.precomp` form of full Fréchet homomorphism–transpose duality: between
Fréchet spaces over `[RCLike 𝕜]`, `u` is an injective topological homomorphism if and only if
`u.precomp 𝕜 : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E` is surjective. -/
theorem ContinuousLinearMap.isInjectiveTopologicalHomomorphism_iff_surjective_precompCLM
    {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsFrechetSpace 𝕜 F]
    (u : E →L[𝕜] F) :
    LinearMap.IsInjectiveTopologicalHomomorphism u.toLinearMap ↔
      Function.Surjective (u.precomp 𝕜 : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) :=
  u.isInjectiveTopologicalHomomorphism_iff_surjective_precomp

end HomomorphismTransposeDuality

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the first-coordinate inclusion
`t ↦ EuclideanSpace.single 0 t` is an injective continuous linear map with closed range, an
injective topological homomorphism, and has surjective dual transpose. -/
theorem euclideanSpace_firstCoord_homomorphism_witness :
    let u : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single 0 1)).toContinuousLinearMap
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      Function.Injective u ∧
      IsClosed (Set.range u) ∧
      LinearMap.IsInjectiveTopologicalHomomorphism u.toLinearMap ∧
      Function.Surjective (fun ψ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ ψ.comp u) := by
  let u : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single 0 1)).toContinuousLinearMap
  have _ : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
  have _ : IsFrechetSpace ℝ (EuclideanSpace ℝ (Fin 2)) := IsFrechetSpace.of_normed
  have hinj : Function.Injective u := fun s t hst ↦ by
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hst
    simpa [u] using h0
  have hclosed : IsClosed (Set.range u) :=
    Submodule.isClosed_of_finiteDimensional (LinearMap.range u.toLinearMap)
  have hhom : LinearMap.IsInjectiveTopologicalHomomorphism u.toLinearMap :=
    u.isInjectiveTopologicalHomomorphism_of_isClosed_range hinj hclosed
  exact ⟨inferInstance, hinj, hclosed, hhom, hhom.surjective_precomp⟩

/-- Positive nontrivial witness for quotient permanence: the quotient of `EuclideanSpace ℝ (Fin 2)`
by the closed span of `e₀` is nontrivial, Fréchet, and nuclear. -/
theorem euclideanSpace_quotient_nuclearFrechet_witness :
    let N : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
    Nontrivial (EuclideanSpace ℝ (Fin 2) ⧸ N) ∧
      @IsFrechetSpace ℝ (EuclideanSpace ℝ (Fin 2) ⧸ N) _ _ _
        (IsTopologicalAddGroup.rightUniformSpace (EuclideanSpace ℝ (Fin 2) ⧸ N)) ∧
      IsNuclearSpace ℝ (EuclideanSpace ℝ (Fin 2) ⧸ N) := by
  let N : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
  have _ : IsFrechetSpace ℝ (EuclideanSpace ℝ (Fin 2)) := IsFrechetSpace.of_normed
  have _ : IsNuclearSpace ℝ (EuclideanSpace ℝ (Fin 2)) := IsNuclearSpace.of_finiteDimensional
  have hN_closed : IsClosed (N : Set (EuclideanSpace ℝ (Fin 2))) :=
    Submodule.isClosed_of_finiteDimensional N
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2) ⧸ N) := by
    refine ⟨⟨0, N.mkQ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)), fun h ↦ ?_⟩⟩
    have hmem : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ N :=
      (Submodule.Quotient.mk_eq_zero N).mp h.symm
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hc
    simp at h1
  exact ⟨hnt, IsFrechetSpace.quotient N hN_closed, IsNuclearSpace.quotient N⟩

/-- Weighted diagonal operator $x \mapsto ((n + 1)^{-1} x_n)_{n \in \mathbb{N}}$ on
$\ell^2(\mathbb{N}; \mathbb{R})$, used as a sharpness counterexample for closed-range and
transpose-surjectivity hypotheses. -/
noncomputable def lpTwoDiagWeight :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  let toLin : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    { toFun := fun x ↦
        ⟨fun n ↦ ((n : ℝ) + 1)⁻¹ * x n, (lp.memℓp x).mono' fun n ↦ by
          have hinv : |((n : ℝ) + 1)⁻¹| ≤ 1 := by
            rw [abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
            exact inv_le_one_of_one_le₀ (by linarith)
          simp only [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) hinv⟩
      map_add' := fun x y ↦ by
        ext n
        change ((n : ℝ) + 1)⁻¹ * (x n + y n) = ((n : ℝ) + 1)⁻¹ * x n + ((n : ℝ) + 1)⁻¹ * y n
        ring
      map_smul' := fun c x ↦ by
        ext n
        change ((n : ℝ) + 1)⁻¹ * (c * x n) = c * (((n : ℝ) + 1)⁻¹ * x n)
        ring }
  toLin.mkContinuous 1 fun x ↦ by
    rw [one_mul]
    have h0 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h0, lp.norm_eq_tsum_rpow h0]
    have hterm : ∀ m : ℕ, ‖toLin x m‖ ^ (2 : ENNReal).toReal ≤ ‖x m‖ ^ (2 : ENNReal).toReal := by
      intro m
      have hinv : |((m : ℝ) + 1)⁻¹| ≤ 1 := by
        rw [abs_of_pos (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹)]
        exact inv_le_one_of_one_le₀ (by linarith)
      gcongr
      change |((m : ℝ) + 1)⁻¹ * x m| ≤ |x m|
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hinv
    refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity)
      (Summable.tsum_le_tsum hterm
        (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm ((lp.memℓp x).summable h0))
        ((lp.memℓp x).summable h0)) (by positivity)

@[simp, grind =]
theorem lpTwoDiagWeight_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    lpTwoDiagWeight x n = ((n : ℝ) + 1)⁻¹ * x n := rfl

/-- Sharpness counterexample on $\ell^2(\mathbb{N}; \mathbb{R})$: `lpTwoDiagWeight` is an
injective continuous linear operator with dense non-closed range on the Fréchet space
`lp (fun _ : ℕ ↦ ℝ) 2` which fails to be a topological homomorphism and fails transpose
surjectivity. -/
theorem lpTwoDiagWeight_sharpness_witness :
    Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      Function.Injective lpTwoDiagWeight ∧
      DenseRange lpTwoDiagWeight ∧
      ¬ LinearMap.IsInjectiveTopologicalHomomorphism lpTwoDiagWeight.toLinearMap ∧
      ¬ IsClosed (Set.range lpTwoDiagWeight) ∧
      ¬ Function.Surjective (fun ψ : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ ↦ ψ.comp lpTwoDiagWeight) := by
  have _ : IsFrechetSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := IsFrechetSpace.of_normed
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := by
    refine ⟨⟨0, lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1, fun h ↦ ?_⟩⟩
    have h0 := congr_arg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0) h
    simp [lp.single_apply] at h0
  have hinj : Function.Injective lpTwoDiagWeight := fun x y hxy ↦ by
    ext n
    have hn : ((n : ℝ) + 1)⁻¹ * x n = ((n : ℝ) + 1)⁻¹ * y n :=
      congr_arg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z n) hxy
    exact mul_left_cancel₀ (inv_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0)) hn
  have hdense : DenseRange lpTwoDiagWeight := by
    intro x
    have hlim := (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x).tendsto_sum_nat
    refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun N ↦ ?_)
    refine ⟨∑ k ∈ Finset.range N, ((k : ℝ) + 1) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (x k), ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext m
    by_cases hm : m = k
    · subst hm
      simp [lp.single_apply, mul_inv_cancel_left₀ (by positivity : (m : ℝ) + 1 ≠ 0)]
    · simp [lp.single_apply, Pi.single_eq_of_ne hm]
  have hnot_hom : ¬ LinearMap.IsInjectiveTopologicalHomomorphism lpTwoDiagWeight.toLinearMap := by
    intro hhom
    have hnhds : Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ∈ 𝓝 (0 : lp (fun _ : ℕ ↦ ℝ) 2) :=
      Metric.ball_mem_nhds 0 one_pos
    rw [hhom.isEmbedding.isInducing.nhds_eq_comap, map_zero] at hnhds
    obtain ⟨U, hU, hsub⟩ := Filter.mem_comap.mp hnhds
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
    let e : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 n (1 : ℝ)
    have hTe : lpTwoDiagWeight e = ((n : ℝ) + 1)⁻¹ • e := by
      ext m
      by_cases hm : m = n
      · subst hm; simp [e, lp.single_apply]
      · simp [e, lp.single_apply, Pi.single_eq_of_ne hm]
    have hnorm_e : ‖e‖ = 1 := by simp [e, lp.norm_single]
    have hnorm_Te : ‖lpTwoDiagWeight e‖ < ε := by
      rw [hTe, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹),
        hnorm_e, mul_one]
      exact (inv_lt_comm₀ (by positivity) hε_pos).mpr (hn.trans (lt_add_one _))
    have he_ball : e ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 :=
      hsub (hε_sub (by simpa [Metric.mem_ball, dist_zero_right] using hnorm_Te))
    rw [Metric.mem_ball, dist_zero_right, hnorm_e] at he_ball
    exact lt_irrefl 1 he_ball
  have hnot_closed : ¬ IsClosed (Set.range lpTwoDiagWeight) := fun hc ↦
    hnot_hom (lpTwoDiagWeight.isInjectiveTopologicalHomomorphism_of_isClosed_range hinj hc)
  have hnot_surj : ¬ Function.Surjective
      (fun ψ : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ ↦ ψ.comp lpTwoDiagWeight) := fun hs ↦
    hnot_hom (lpTwoDiagWeight.isInjectiveTopologicalHomomorphism_of_surjective_precomp hs)
  exact ⟨hnt, hinj, hdense, hnot_hom, hnot_closed, hnot_surj⟩

end Witnesses
