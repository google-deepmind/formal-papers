module

public import PaperLib.Topology.Grassmannian.GapMetric
public import TauCeti.Topology.Grassmannian.Infinite.Basic
public import TauCeti.Topology.Grassmannian.Infinite.Classification
public import TauCeti.Topology.Grassmannian.Infinite.ClassifyingCoordinates
public import TauCeti.Topology.Grassmannian.Infinite.Projectivization
public import TauCeti.Topology.Grassmannian.Infinite.Representable
public import TauCeti.Topology.Grassmannian.Infinite.Stabilization
public import TauCeti.Topology.Grassmannian.Infinite.Tautological

/-!
# Conjugation Involutions, Complexification, and Real Fixed-Point Loci of Grassmannians

Coordinatewise field involutions on finite and infinite Grassmannians, scalar extension from real
to complex Grassmannians, compatibility with coordinate graphs, ambient inclusions, stage
embeddings, orthogonal complements, and the Kato projection-gap metric, and homeomorphisms
identifying the real Grassmannians with the complex-conjugation fixed-point loci together with
their sharp nontriviality dichotomies.

## Main declarations

- `TauCeti.finiteFullRankFrame.starFrame`: coordinatewise `star` involution on ordered full-rank
  frames over any `[Field 𝕜] [StarRing 𝕜]`.
- `TauCeti.finiteGrassmannian.conjMap`, `TauCeti.finiteGrassmannian.conjHomeomorph`: coordinatewise
  conjugation involution and involutive homeomorphism on `TauCeti.finiteGrassmannian 𝕜 r N`, with
  `conjMap_graph`, `orthogonal_conjMap`, and `gapDist_conjMap`.
- `TauCeti.infiniteGrassmannian.conjMap`, `TauCeti.infiniteGrassmannian.conjHomeomorph`:
  coordinatewise conjugation involution and involutive homeomorphism on
  `TauCeti.infiniteGrassmannian 𝕜 k`, intertwining `TauCeti.finiteGrassmannian.toInfinite`.
- `TauCeti.finiteFullRankFrame.toComplex`, `TauCeti.finiteGrassmannian.toComplex`: scalar extension
  from real to complex frames and finite Grassmannians, proved to be a gap-isometric closed
  topological embedding compatible with `graph`, `ambientInclusion`, `ambientStabilization`, and
  `orthogonal`.
- `TauCeti.finiteGrassmannian.range_toComplex_eq_fixedPoints_conjHomeomorph`,
  `TauCeti.finiteGrassmannian.realHomeomorphFixedPointsConj`,
  `TauCeti.finiteGrassmannian.fixedPoints_conjHomeomorph_complex_eq_univ_iff`: identification of
  `TauCeti.finiteGrassmannian ℝ r N` with `Function.fixedPoints (conjHomeomorph ℂ r N)` and sharp
  triviality dichotomy `N < r ∨ r = 0 ∨ r = N`.
- `TauCeti.infiniteGrassmannian.toComplex`,
  `TauCeti.infiniteGrassmannian.isClosedEmbedding_toComplex`,
  `TauCeti.infiniteGrassmannian.range_toComplex_eq_fixedPoints_conjHomeomorph`,
  `TauCeti.infiniteGrassmannian.realHomeomorphFixedPointsConj`,
  `TauCeti.infiniteGrassmannian.fixedPoints_conjHomeomorph_complex_eq_univ_iff`: closed real-locus
  embedding, fixed-point homeomorphism, and `k = 0` dichotomy on infinite Grassmannians.
-/

public section

open Matrix Module Set Topology
open scoped InnerProductSpace
namespace TauCeti

/-! ### 1. Conjugation on finite frames and scalar extension on real frames -/

namespace finiteFullRankFrame

section StarFrame
variable {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜] {r N : ℕ}
/-- Coordinatewise `star` involution on ordered full-rank `r`-frames in `Fin N → 𝕜` over any field
with an involutive ring automorphism `star`. -/
def starFrame (f : finiteFullRankFrame 𝕜 r N) : finiteFullRankFrame 𝕜 r N :=
  ⟨fun i j ↦ star (f.val i j), by
    let e : (Fin N → 𝕜) ≃ₗ⋆[𝕜] (Fin N → 𝕜) := starLinearEquiv 𝕜
    convert f.property.map_of_surjective_injectiveₛ (starRingEnd 𝕜) e.toAddMonoidHom
      star_involutive.surjective e.injective e.map_smulₛₗ using 1
    rfl⟩

/-- Matrix entries of `starFrame f` are the `star` conjugates of the entries of `f`. -/
@[simp, grind =] theorem coe_starFrame (f : finiteFullRankFrame 𝕜 r N) :
    ((starFrame f : finiteFullRankFrame 𝕜 r N) : Fin r → Fin N → 𝕜) =
      fun i j ↦ star (f.val i j) := by rfl

/-- Applying `starFrame` twice returns the original frame. -/
@[simp, grind =] theorem starFrame_starFrame (f : finiteFullRankFrame 𝕜 r N) :
    f.starFrame.starFrame = f :=
  Subtype.ext <| funext fun i ↦ funext fun j ↦ star_star (f.val i j)

/-- When `star` on `𝕜` is the identity, `starFrame` is the identity. -/
@[simp] theorem starFrame_eq_self_of_trivialStar [TrivialStar 𝕜] (f : finiteFullRankFrame 𝕜 r N) :
    f.starFrame = f :=
  Subtype.ext <| funext fun i ↦ funext fun j ↦ star_trivial (f.val i j)

/-- Continuity of `starFrame` over any topological field with continuous `star`. -/
@[fun_prop] theorem continuous_starFrame [TopologicalSpace 𝕜] [ContinuousStar 𝕜] :
    Continuous (starFrame : finiteFullRankFrame 𝕜 r N → finiteFullRankFrame 𝕜 r N) :=
  continuous_induced_rng.2 <| continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_star.comp
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal))

end StarFrame

section ToComplex
variable {r N : ℕ}
private theorem linearIndependent_complex_of_real {f : Fin r → Fin N → ℝ}
    (hf : LinearIndependent ℝ f) : LinearIndependent ℂ (fun i j ↦ (f i j : ℂ)) := by
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro c hc i
  have hre : ∑ k, (c k).re • f k = 0 := funext fun j ↦ by
    simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re (congrFun hc j)
  have him : ∑ k, (c k).im • f k = 0 := funext fun j ↦ by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im (congrFun hc j)
  exact Complex.ext (hf (fun k ↦ (c k).re) hre i) (hf (fun k ↦ (c k).im) him i)

/-- Real-to-complex frame inclusion sending a real full-rank `r`-frame in `Fin N → ℝ` to the same
vectors viewed in `Fin N → ℂ`. -/
def toComplex (f : finiteFullRankFrame ℝ r N) : finiteFullRankFrame ℂ r N :=
  ⟨fun i j ↦ (f.val i j : ℂ), linearIndependent_complex_of_real f.property⟩

/-- Matrix entries of `toComplex f` are the real entries of `f` coerced to `ℂ`. -/
@[simp, grind =] theorem coe_toComplex (f : finiteFullRankFrame ℝ r N) :
    ((toComplex f : finiteFullRankFrame ℂ r N) : Fin r → Fin N → ℂ) =
      fun i j ↦ (f.val i j : ℂ) := by rfl

/-- Complex conjugation fixes frames obtained by `toComplex`. -/
@[simp, grind =] theorem starFrame_toComplex (f : finiteFullRankFrame ℝ r N) :
    (toComplex f).starFrame = toComplex f :=
  Subtype.ext <| funext fun i ↦ funext fun j ↦ Complex.conj_ofReal (f.val i j)

/-- Continuity of `finiteFullRankFrame.toComplex`. -/
@[fun_prop] theorem continuous_toComplex :
    Continuous (toComplex : finiteFullRankFrame ℝ r N → finiteFullRankFrame ℂ r N) :=
  continuous_induced_rng.2 <| continuous_pi fun i ↦ continuous_pi fun j ↦
    Complex.continuous_ofReal.comp
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal))

end ToComplex

end finiteFullRankFrame

/-! ### 2. Conjugation symmetries on finite Grassmannians -/

namespace finiteGrassmannian

section ConjMap
variable {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜] {r q N : ℕ}
/-- Coordinatewise conjugation involution $\tau_{r, N} : \mathrm{Gr}_r(\mathbb{K}^N) \to
\mathrm{Gr}_r(\mathbb{K}^N)$ sending an $r$-plane $V$ to $\overline{V} = \{v \mid \overline{v} \in
V\}$. -/
noncomputable def conjMap (V : finiteGrassmannian 𝕜 r N) : finiteGrassmannian 𝕜 r N :=
  ⟨V.val.map (starLinearEquiv 𝕜 : (Fin N → 𝕜) ≃ₗ⋆[𝕜] (Fin N → 𝕜)).toLinearMap, by
    let e := Submodule.equivMapOfInjective
      (starLinearEquiv 𝕜 : (Fin N → 𝕜) ≃ₗ⋆[𝕜] (Fin N → 𝕜)).toLinearMap
      (starLinearEquiv 𝕜).injective V.val
    have hrank := rank_eq_of_equiv_equiv (starRingEnd 𝕜) e.toAddEquiv
      star_involutive.bijective e.map_smulₛₗ
    exact (congrArg Cardinal.toNat hrank).symm.trans V.property⟩

/-- Coordinatewise membership criterion for `conjMap`: `v ∈ (conjMap V).1 ↔ star v ∈ V.1`. -/
@[simp, grind =] theorem mem_conjMap_iff (V : finiteGrassmannian 𝕜 r N) (v : Fin N → 𝕜) :
    v ∈ (conjMap V).val ↔ star v ∈ V.val :=
  Submodule.mem_map_equiv V.val (e := (starLinearEquiv 𝕜 : (Fin N → 𝕜) ≃ₗ⋆[𝕜] (Fin N → 𝕜)))

/-- Conjugation commutes with `frameSpan` and `finiteFullRankFrame.starFrame`. -/
@[simp, grind =] theorem conjMap_frameSpan (f : finiteFullRankFrame 𝕜 r N) :
    conjMap (frameSpan f) = frameSpan f.starFrame := by
  apply Subtype.ext
  change (frameSpan f).val.map (starLinearEquiv 𝕜 : (Fin N → 𝕜) ≃ₗ⋆[𝕜] (Fin N → 𝕜)).toLinearMap =
    (frameSpan f.starFrame).val
  rw [coe_frameSpan, coe_frameSpan,
    ← Submodule.span_image_linearEquiv (starLinearEquiv 𝕜 : (Fin N → 𝕜) ≃ₗ⋆[𝕜] (Fin N → 𝕜)),
    ← Set.range_comp]
  rfl

/-- `conjMap` is an involution: `conjMap (conjMap V) = V`. -/
@[simp, grind =] theorem conjMap_conjMap (V : finiteGrassmannian 𝕜 r N) :
    conjMap (conjMap V) = V := by apply Subtype.ext; ext v; simp

/-- `Function.Involutive` form of `conjMap_conjMap`. -/
theorem conjMap_involutive :
    Function.Involutive (conjMap : finiteGrassmannian 𝕜 r N → finiteGrassmannian 𝕜 r N) :=
  conjMap_conjMap

/-- `conjMap` is bijective on `finiteGrassmannian 𝕜 r N`. -/
theorem conjMap_bijective :
    Function.Bijective (conjMap : finiteGrassmannian 𝕜 r N → finiteGrassmannian 𝕜 r N) :=
  conjMap_involutive.bijective

/-- `conjMap` is injective on `finiteGrassmannian 𝕜 r N`. -/
theorem conjMap_injective :
    Function.Injective (conjMap : finiteGrassmannian 𝕜 r N → finiteGrassmannian 𝕜 r N) :=
  conjMap_involutive.injective

/-- Injectivity equivalence `conjMap V = conjMap W ↔ V = W`. -/
@[simp] theorem conjMap_inj {V W : finiteGrassmannian 𝕜 r N} :
    conjMap V = conjMap W ↔ V = W := conjMap_injective.eq_iff

/-- When the involution on `𝕜` is trivial, `conjMap` is the identity. -/
@[simp] theorem conjMap_eq_self_of_trivialStar [TrivialStar 𝕜] (V : finiteGrassmannian 𝕜 r N) :
    conjMap V = V := by apply Subtype.ext; ext v; simp

/-- Compatibility of `conjMap` with coordinate graphs: `conjMap (graph A) = graph (A.map star)`. -/
@[simp, grind =] theorem conjMap_graph (A : Matrix (Fin r) (Fin q) 𝕜) :
    conjMap (graph A) = graph (A.map star) := by
  apply Subtype.ext; ext v
  rw [mem_conjMap_iff, mem_graph_iff, mem_graph_iff]
  constructor <;> intro hv <;> ext k <;>
    simpa [vecMul, dotProduct, star_sum, star_mul'] using congrArg star (congrFun hv k)

/-- Compatibility of `conjMap` with `ambientInclusion`. -/
@[simp, grind =] theorem conjMap_ambientInclusion {M : ℕ} (h : N ≤ M)
    (V : finiteGrassmannian 𝕜 r N) :
    conjMap (ambientInclusion h V) = ambientInclusion h (conjMap V) := by
  apply Subtype.ext; ext v
  simp only [mem_conjMap_iff, mem_ambientInclusion, Pi.star_apply, star_eq_zero]; rfl

/-- Compatibility of `conjMap` with one-step `ambientStabilization`. -/
@[simp, grind =] theorem conjMap_ambientStabilization (V : finiteGrassmannian 𝕜 r N) :
    conjMap (ambientStabilization V) = ambientStabilization (conjMap V) := by
  rw [← ambientInclusion_succ, ← ambientInclusion_succ, conjMap_ambientInclusion]

/-- Continuity of `conjMap` over any topological field with continuous `star`. -/
@[fun_prop] theorem continuous_conjMap [TopologicalSpace 𝕜] [ContinuousStar 𝕜] :
    Continuous (conjMap : finiteGrassmannian 𝕜 r N → finiteGrassmannian 𝕜 r N) :=
  isQuotientMap_frameSpan.continuous_iff.2 <|
    (continuous_frameSpan.comp finiteFullRankFrame.continuous_starFrame).congr
      fun f ↦ (conjMap_frameSpan f).symm
end ConjMap

section ConjHomeomorph
variable (𝕜 : Type*) [Field 𝕜] [StarRing 𝕜] [TopologicalSpace 𝕜] [ContinuousStar 𝕜] (r N : ℕ)
/-- Involutive conjugation homeomorphism $\tau_{r, N} : \mathrm{Gr}_r(\mathbb{K}^N) \simeq_t
\mathrm{Gr}_r(\mathbb{K}^N)$ over any topological field with continuous `star`. -/
noncomputable def conjHomeomorph :
    finiteGrassmannian 𝕜 r N ≃ₜ finiteGrassmannian 𝕜 r N where
  toFun := conjMap
  invFun := conjMap
  left_inv := conjMap_conjMap
  right_inv := conjMap_conjMap
  continuous_toFun := continuous_conjMap
  continuous_invFun := continuous_conjMap
variable {𝕜 r N}
/-- Evaluation of `conjHomeomorph 𝕜 r N` is `conjMap`. -/
@[simp, grind =] theorem conjHomeomorph_apply (V : finiteGrassmannian 𝕜 r N) :
    conjHomeomorph 𝕜 r N V = conjMap V := by rfl

/-- `conjHomeomorph 𝕜 r N` is self-inverse. -/
@[simp, grind =] theorem conjHomeomorph_symm :
    (conjHomeomorph 𝕜 r N).symm = conjHomeomorph 𝕜 r N := by rfl

/-- When `star` on `𝕜` is trivial, `conjHomeomorph 𝕜 r N` is the identity homeomorphism. -/
@[simp] theorem conjHomeomorph_eq_refl_of_trivialStar [TrivialStar 𝕜] :
    conjHomeomorph 𝕜 r N = Homeomorph.refl (finiteGrassmannian 𝕜 r N) := by
  ext1 V; exact conjMap_eq_self_of_trivialStar V

end ConjHomeomorph

section ConjRCLike
variable {𝕜 : Type*} [RCLike 𝕜] {r N : ℕ}
private noncomputable def euclideanConjRLIE :
    EuclideanSpace 𝕜 (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace 𝕜 (Fin N) where
  toFun x := WithLp.toLp 2 (star x.ofLp)
  invFun x := WithLp.toLp 2 (star x.ofLp)
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp [Algebra.smul_def]
  left_inv x := by ext j; simp
  right_inv x := by ext j; simp
  norm_map' x := by simp [EuclideanSpace.norm_eq]

private theorem euclideanConjRLIE_involutive (x : EuclideanSpace 𝕜 (Fin N)) :
    euclideanConjRLIE (euclideanConjRLIE x) = x := by ext j; simp [euclideanConjRLIE]

private theorem inner_euclideanConjRLIE (x y : EuclideanSpace 𝕜 (Fin N)) :
    ⟪euclideanConjRLIE x, euclideanConjRLIE y⟫_𝕜 = star ⟪x, y⟫_𝕜 := by
  simp [euclideanConjRLIE, PiLp.inner_apply, mul_comm]

private theorem mem_toEuclidean_conjMap_iff (V : finiteGrassmannian 𝕜 r N)
    (x : EuclideanSpace 𝕜 (Fin N)) :
    x ∈ (conjMap V).toEuclidean ↔ euclideanConjRLIE x ∈ V.toEuclidean := by
  rw [mem_toEuclidean, mem_conjMap_iff, mem_toEuclidean]; rfl

/-- Over `ℝ` or `ℂ`, conjugation commutes with taking orthogonal complements:
`(conjMap V).orthogonal = conjMap V.orthogonal`. -/
@[simp, grind =] theorem orthogonal_conjMap (V : finiteGrassmannian 𝕜 r N) :
    (conjMap V).orthogonal = conjMap V.orthogonal := by
  apply toEuclidean_injective; ext y
  rw [toEuclidean_orthogonal, Submodule.mem_orthogonal, mem_toEuclidean_conjMap_iff,
    toEuclidean_orthogonal, Submodule.mem_orthogonal]
  constructor
  · intro hy u hu
    have hu_mem : euclideanConjRLIE u ∈ (conjMap V).toEuclidean := by
      rw [mem_toEuclidean_conjMap_iff, euclideanConjRLIE_involutive]; exact hu
    have h1 := inner_euclideanConjRLIE u (euclideanConjRLIE y)
    rw [euclideanConjRLIE_involutive, hy (euclideanConjRLIE u) hu_mem] at h1
    exact star_eq_zero.1 h1.symm
  · intro hy x hx
    rw [mem_toEuclidean_conjMap_iff] at hx
    have h1 := inner_euclideanConjRLIE (euclideanConjRLIE x) (euclideanConjRLIE y)
    rw [euclideanConjRLIE_involutive, euclideanConjRLIE_involutive,
      hy (euclideanConjRLIE x) hx, star_zero] at h1
    exact h1

private theorem starProjectionMap_conjMap_apply (V : finiteGrassmannian 𝕜 r N)
    (x : EuclideanSpace 𝕜 (Fin N)) :
    starProjectionMap (conjMap V) (euclideanConjRLIE x) =
      euclideanConjRLIE (starProjectionMap V x) := by
  rw [starProjectionMap_def, starProjectionMap_def]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rw [mem_toEuclidean_conjMap_iff, euclideanConjRLIE_involutive]
    exact Submodule.starProjection_apply_mem V.toEuclidean x
  · rw [mem_toEuclidean_conjMap_iff] at hw
    have horth := V.toEuclidean.sub_starProjection_mem_orthogonal x
    have h0 : ⟪x - V.toEuclidean.starProjection x, euclideanConjRLIE w⟫_𝕜 = 0 := by
      rw [← inner_conj_symm, (Submodule.mem_orthogonal V.toEuclidean _).1 horth _ hw, map_zero]
    rw [← map_sub, ← euclideanConjRLIE_involutive w, inner_euclideanConjRLIE, h0, star_zero]

/-- Over `ℝ` or `ℂ`, coordinatewise conjugation preserves the Kato projection-gap distance. -/
@[simp, grind =] theorem gapDist_conjMap (V W : finiteGrassmannian 𝕜 r N) :
    gapDist (conjMap V) (conjMap W) = gapDist V W := by
  rw [gapDist_eq_norm_sub, gapDist_eq_norm_sub]
  set P := starProjectionMap V - starProjectionMap W
  set Q := starProjectionMap (conjMap V) - starProjectionMap (conjMap W)
  have hQP (x : EuclideanSpace 𝕜 (Fin N)) :
      Q (euclideanConjRLIE x) = euclideanConjRLIE (P x) := by
    simp only [P, Q, sub_apply, map_sub, starProjectionMap_conjMap_apply]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound Q (norm_nonneg P) fun y ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound P (norm_nonneg Q) fun x ↦ ?_)
  · conv_lhs => rw [← euclideanConjRLIE_involutive y]
    rw [hQP, euclideanConjRLIE.norm_map]
    simpa only [euclideanConjRLIE.norm_map] using P.le_opNorm (euclideanConjRLIE y)
  · rw [← euclideanConjRLIE.norm_map (P x), ← hQP]
    simpa only [euclideanConjRLIE.norm_map] using Q.le_opNorm (euclideanConjRLIE x)

end ConjRCLike

end finiteGrassmannian

/-! ### 3. Conjugation on infinite Grassmannians -/

namespace infiniteGrassmannian

open finiteGrassmannian
section ConjMap
variable {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜] {k n : ℕ}
private theorem map_finsuppStar_toInfinite (V : finiteGrassmannian 𝕜 k n) :
    (toInfinite V).val.map
      (Finsupp.mapRange.linearEquiv (starLinearEquiv 𝕜 : 𝕜 ≃ₗ⋆[𝕜] 𝕜)).toLinearMap =
      (toInfinite (finiteGrassmannian.conjMap V)).val := by
  ext w
  rw [Submodule.mem_map_equiv (e := Finsupp.mapRange.linearEquiv (starLinearEquiv 𝕜 : 𝕜 ≃ₗ⋆[𝕜] 𝕜)),
    mem_toInfinite, mem_toInfinite]
  simp [finiteGrassmannian.mem_conjMap_iff, Pi.star_def]

/-- Coordinatewise conjugation involution $\tau_{k, \infty} : \mathrm{Gr}_k(\mathbb{K}^\infty) \to
\mathrm{Gr}_k(\mathbb{K}^\infty)$ on the infinite Grassmannian. -/
noncomputable def conjMap (W : infiniteGrassmannian 𝕜 k) : infiniteGrassmannian 𝕜 k :=
  ⟨W.val.map (Finsupp.mapRange.linearEquiv (starLinearEquiv 𝕜 : 𝕜 ≃ₗ⋆[𝕜] 𝕜)).toLinearMap, by
    obtain ⟨n, V, rfl⟩ := exists_toInfinite_eq W
    rw [map_finsuppStar_toInfinite V]; exact (toInfinite (finiteGrassmannian.conjMap V)).property⟩

/-- Coordinatewise membership criterion for `infiniteGrassmannian.conjMap`. -/
@[simp, grind =] theorem mem_conjMap_iff (W : infiniteGrassmannian 𝕜 k) (w : ℕ →₀ 𝕜) :
    w ∈ (conjMap W).val ↔ w.mapRange star (star_zero 𝕜) ∈ W.val := by
  change w ∈ W.val.map
      (Finsupp.mapRange.linearEquiv (starLinearEquiv 𝕜 : 𝕜 ≃ₗ⋆[𝕜] 𝕜)).toLinearMap ↔ _
  rw [Submodule.mem_map_equiv (e := Finsupp.mapRange.linearEquiv (starLinearEquiv 𝕜 : 𝕜 ≃ₗ⋆[𝕜] 𝕜))]
  rfl

/-- `infiniteGrassmannian.conjMap` is an involution. -/
@[simp, grind =] theorem conjMap_conjMap (W : infiniteGrassmannian 𝕜 k) :
    conjMap (conjMap W) = W := by
  apply Subtype.ext; ext w; rw [mem_conjMap_iff, mem_conjMap_iff]
  have h : (w.mapRange star (star_zero 𝕜)).mapRange star (star_zero 𝕜) = w := by ext m; simp
  rw [h]

/-- `Function.Involutive` form of `infiniteGrassmannian.conjMap_conjMap`. -/
theorem conjMap_involutive :
    Function.Involutive (conjMap : infiniteGrassmannian 𝕜 k → infiniteGrassmannian 𝕜 k) :=
  conjMap_conjMap

/-- Finite-stage inclusion `toInfinite` is equivariant with respect to `conjMap`. -/
@[simp, grind =] theorem toInfinite_conjMap (V : finiteGrassmannian 𝕜 k n) :
    toInfinite (finiteGrassmannian.conjMap V) = conjMap (toInfinite V) := by
  apply Subtype.ext; ext w
  simp only [mem_toInfinite, finiteGrassmannian.mem_conjMap_iff, mem_conjMap_iff,
    Finsupp.mapRange_apply, Pi.star_def, star_eq_zero]

/-- Conjugation fixes `infiniteGrassmannian.basepoint`. -/
@[simp, grind =] theorem conjMap_basepoint : conjMap (basepoint 𝕜 k) = basepoint 𝕜 k := by
  apply Subtype.ext; ext w
  simp only [mem_conjMap_iff, coe_basepoint, Finsupp.mem_supported,
    Finsupp.support_mapRange_of_injective (star_zero 𝕜) w star_injective]

/-- When `star` on `𝕜` is the identity, `infiniteGrassmannian.conjMap` is the identity. -/
@[simp] theorem conjMap_eq_self_of_trivialStar [TrivialStar 𝕜] (W : infiniteGrassmannian 𝕜 k) :
    conjMap W = W := by
  apply Subtype.ext; ext w
  have h : w.mapRange star (star_zero 𝕜) = w := by ext m; simp
  rw [mem_conjMap_iff, h]

/-- Continuity of `infiniteGrassmannian.conjMap` in the final stage topology. -/
@[fun_prop] theorem continuous_conjMap [TopologicalSpace 𝕜] [ContinuousStar 𝕜] :
    Continuous (conjMap : infiniteGrassmannian 𝕜 k → infiniteGrassmannian 𝕜 k) :=
  continuous_iff.2 fun n ↦ by
    have hcomp : (conjMap : infiniteGrassmannian 𝕜 k → _) ∘
        (toInfinite : finiteGrassmannian 𝕜 k n → _) = toInfinite ∘ finiteGrassmannian.conjMap :=
      funext fun V ↦ (toInfinite_conjMap V).symm
    rw [hcomp]; exact continuous_toInfinite.comp finiteGrassmannian.continuous_conjMap
end ConjMap

section ConjHomeomorph
variable (𝕜 : Type*) [Field 𝕜] [StarRing 𝕜] [TopologicalSpace 𝕜] [ContinuousStar 𝕜] (k : ℕ)
/-- Involutive conjugation homeomorphism $\tau_{k, \infty} : \mathrm{Gr}_k(\mathbb{K}^\infty)
\simeq_t \mathrm{Gr}_k(\mathbb{K}^\infty)$ on the infinite Grassmannian. -/
noncomputable def conjHomeomorph :
    infiniteGrassmannian 𝕜 k ≃ₜ infiniteGrassmannian 𝕜 k where
  toFun := conjMap
  invFun := conjMap
  left_inv := conjMap_conjMap
  right_inv := conjMap_conjMap
  continuous_toFun := continuous_conjMap
  continuous_invFun := continuous_conjMap
variable {𝕜 k}
/-- Evaluation of `infiniteGrassmannian.conjHomeomorph 𝕜 k` is `conjMap`. -/
@[simp, grind =] theorem conjHomeomorph_apply (W : infiniteGrassmannian 𝕜 k) :
    conjHomeomorph 𝕜 k W = conjMap W := by rfl

/-- `infiniteGrassmannian.conjHomeomorph 𝕜 k` is self-inverse. -/
@[simp, grind =] theorem conjHomeomorph_symm :
    (conjHomeomorph 𝕜 k).symm = conjHomeomorph 𝕜 k := by rfl

/-- When `star` on `𝕜` is trivial, `infiniteGrassmannian.conjHomeomorph 𝕜 k` is the identity. -/
@[simp] theorem conjHomeomorph_eq_refl_of_trivialStar [TrivialStar 𝕜] :
    conjHomeomorph 𝕜 k = Homeomorph.refl (infiniteGrassmannian 𝕜 k) := by
  ext1 W; exact conjMap_eq_self_of_trivialStar W

end ConjHomeomorph

end infiniteGrassmannian

/-! ### 4. Real-to-complex isometric closed embedding and fixed-point locus (finite) -/

namespace finiteGrassmannian

section ToComplex
variable {r q N M : ℕ}
private def complexSubspaceOfReal (U : Submodule ℝ (Fin N → ℝ)) : Submodule ℂ (Fin N → ℂ) where
  carrier := {z | (fun j ↦ (z j).re) ∈ U ∧ (fun j ↦ (z j).im) ∈ U}
  zero_mem' := ⟨U.zero_mem, U.zero_mem⟩
  add_mem' {z w} hz hw := ⟨U.add_mem hz.1 hw.1, U.add_mem hz.2 hw.2⟩
  smul_mem' c {z} hz := by
    have hre : (fun j ↦ ((c • z) j).re) = c.re • (fun j ↦ (z j).re) - c.im • (fun j ↦ (z j).im) :=
      funext fun j ↦ by simp [Complex.mul_re]
    have him : (fun j ↦ ((c • z) j).im) = c.re • (fun j ↦ (z j).im) + c.im • (fun j ↦ (z j).re) :=
      funext fun j ↦ by simp [Complex.mul_im]
    exact ⟨hre ▸ U.sub_mem (U.smul_mem c.re hz.1) (U.smul_mem c.im hz.2),
      him ▸ U.add_mem (U.smul_mem c.re hz.2) (U.smul_mem c.im hz.1)⟩

private theorem span_toComplex_eq_complexSubspaceOfReal (f : finiteFullRankFrame ℝ r N) :
    Submodule.span ℂ (Set.range f.toComplex.val) = complexSubspaceOfReal (frameSpan f).val := by
  ext z; rw [Submodule.mem_span_range_iff_exists_fun]
  change (∃ c : Fin r → ℂ, ∑ i, c i • f.toComplex.val i = z) ↔
    (fun j ↦ (z j).re) ∈ (frameSpan f).val ∧ (fun j ↦ (z j).im) ∈ (frameSpan f).val
  rw [coe_frameSpan, Submodule.mem_span_range_iff_exists_fun,
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨fun i ↦ (c i).re, funext fun j ↦ by simp [Complex.mul_re]⟩,
      ⟨fun i ↦ (c i).im, funext fun j ↦ by simp [Complex.mul_im]⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨fun i ↦ ⟨a i, b i⟩, funext fun j ↦ Complex.ext ?_ ?_⟩
    · simpa [Complex.mul_re] using congrFun ha j
    · simpa [Complex.mul_im] using congrFun hb j

/-- Real-to-complex Grassmannian map $\iota_{\mathbb{R}, \mathbb{C}} : \mathrm{Gr}_r(\mathbb{R}^N)
\to \mathrm{Gr}_r(\mathbb{C}^N)$ sending a real $r$-plane $V \subseteq \mathbb{R}^N$ to its
complexification $V_{\mathbb{C}} = \{z \in \mathbb{C}^N \mid \mathrm{Re}(z) \in V \text{ and }
\mathrm{Im}(z) \in V\}$. -/
noncomputable def toComplex (V : finiteGrassmannian ℝ r N) : finiteGrassmannian ℂ r N :=
  ⟨complexSubspaceOfReal V.val, by
    obtain ⟨f, rfl⟩ := frameSpan_surjective V
    rw [← span_toComplex_eq_complexSubspaceOfReal f, ← coe_frameSpan]
    exact (frameSpan f.toComplex).property⟩

/-- Real-imaginary coordinate characterization of membership in `toComplex V`. -/
@[simp, grind =] theorem mem_toComplex_iff (V : finiteGrassmannian ℝ r N) (z : Fin N → ℂ) :
    z ∈ (toComplex V).val ↔ (fun j ↦ (z j).re) ∈ V.val ∧ (fun j ↦ (z j).im) ∈ V.val := Iff.rfl

/-- Complexification commutes with `frameSpan` and `finiteFullRankFrame.toComplex`. -/
@[simp, grind =] theorem toComplex_frameSpan (f : finiteFullRankFrame ℝ r N) :
    toComplex (frameSpan f) = frameSpan f.toComplex := by
  apply Subtype.ext
  change complexSubspaceOfReal (frameSpan f).val = (frameSpan f.toComplex).val
  rw [coe_frameSpan f.toComplex, span_toComplex_eq_complexSubspaceOfReal f]

/-- Real vectors `x : Fin N → ℝ` cast to `Fin N → ℂ` lie in `toComplex V` iff `x ∈ V`. -/
theorem ofReal_mem_toComplex_iff (V : finiteGrassmannian ℝ r N) (x : Fin N → ℝ) :
    (fun j ↦ (x j : ℂ)) ∈ (toComplex V).val ↔ x ∈ V.val := by
  rw [mem_toComplex_iff]; simp [show (fun _ : Fin N ↦ (0 : ℝ)) = 0 from rfl, V.val.zero_mem]

/-- `toComplex` is injective on `finiteGrassmannian ℝ r N`. -/
theorem toComplex_injective :
    Function.Injective (toComplex : finiteGrassmannian ℝ r N → finiteGrassmannian ℂ r N) := by
  intro V W h; apply Subtype.ext; ext x
  rw [← ofReal_mem_toComplex_iff V x, ← ofReal_mem_toComplex_iff W x, h]

/-- Injectivity equivalence `toComplex V = toComplex W ↔ V = W`. -/
@[simp] theorem toComplex_inj {V W : finiteGrassmannian ℝ r N} :
    toComplex V = toComplex W ↔ V = W := toComplex_injective.eq_iff

/-- Continuity of `finiteGrassmannian.toComplex`. -/
@[fun_prop] theorem continuous_toComplex :
    Continuous (toComplex : finiteGrassmannian ℝ r N → finiteGrassmannian ℂ r N) :=
  isQuotientMap_frameSpan.continuous_iff.2 <|
    (continuous_frameSpan.comp finiteFullRankFrame.continuous_toComplex).congr
      fun f ↦ (toComplex_frameSpan f).symm

/-- `finiteGrassmannian.toComplex` is a closed topological embedding from the compact space
`finiteGrassmannian ℝ r N` into the Hausdorff space `finiteGrassmannian ℂ r N`. -/
theorem isClosedEmbedding_toComplex :
    IsClosedEmbedding (toComplex : finiteGrassmannian ℝ r N → finiteGrassmannian ℂ r N) :=
  continuous_toComplex.isClosedEmbedding toComplex_injective

/-- Compatibility of `toComplex` with coordinate graphs:
`toComplex (graph A) = graph (A.map Complex.ofReal)`. -/
@[simp, grind =] theorem toComplex_graph (A : Matrix (Fin r) (Fin q) ℝ) :
    toComplex (graph A) = graph (A.map Complex.ofReal) := by
  apply Subtype.ext; ext z
  rw [mem_toComplex_iff, mem_graph_iff, mem_graph_iff, mem_graph_iff]
  constructor
  · rintro ⟨hre, him⟩; ext k; apply Complex.ext
    · simpa [vecMul, dotProduct, Complex.mul_re] using congrFun hre k
    · simpa [vecMul, dotProduct, Complex.mul_im] using congrFun him k
  · intro hz; refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩
    · simpa [vecMul, dotProduct, Complex.mul_re] using congrArg Complex.re (congrFun hz k)
    · simpa [vecMul, dotProduct, Complex.mul_im] using congrArg Complex.im (congrFun hz k)

/-- Compatibility of `toComplex` with `ambientInclusion`. -/
@[simp, grind =] theorem toComplex_ambientInclusion (h : N ≤ M) (V : finiteGrassmannian ℝ r N) :
    toComplex (ambientInclusion h V) = ambientInclusion h (toComplex V) := by
  apply Subtype.ext; ext z
  simp only [mem_toComplex_iff, mem_ambientInclusion, Function.comp_def]
  exact ⟨fun ⟨⟨hre, hzre⟩, ⟨him, hzim⟩⟩ ↦
      ⟨⟨hre, him⟩, fun i hi ↦ Complex.ext (hzre i hi) (hzim i hi)⟩,
    fun ⟨⟨hre, him⟩, hz⟩ ↦
      ⟨⟨hre, fun i hi ↦ by simp [hz i hi]⟩, ⟨him, fun i hi ↦ by simp [hz i hi]⟩⟩⟩

/-- Compatibility of `toComplex` with one-step `ambientStabilization`. -/
@[simp, grind =] theorem toComplex_ambientStabilization (V : finiteGrassmannian ℝ r N) :
    toComplex (ambientStabilization V) = ambientStabilization (toComplex V) := by
  rw [← ambientInclusion_succ, ← ambientInclusion_succ, toComplex_ambientInclusion]

/-- Complex conjugation fixes every complexified real subspace. -/
@[simp, grind =] theorem conjMap_toComplex (V : finiteGrassmannian ℝ r N) :
    conjMap (toComplex V) = toComplex V := by
  obtain ⟨f, rfl⟩ := frameSpan_surjective V
  rw [toComplex_frameSpan, conjMap_frameSpan, finiteFullRankFrame.starFrame_toComplex]

private def reLp (z : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun j ↦ (z.ofLp j).re

private def imLp (z : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun j ↦ (z.ofLp j).im

private def mkComplexLp (x y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun j ↦ (⟨x.ofLp j, y.ofLp j⟩ : ℂ)

private theorem norm_sq_complexLp (z : EuclideanSpace ℂ (Fin N)) :
    ‖z‖ ^ 2 = ‖reLp z‖ ^ 2 + ‖imLp z‖ ^ 2 := by
  simp only [reLp, imLp, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private theorem norm_sq_mkComplexLp (x y : EuclideanSpace ℝ (Fin N)) :
    ‖mkComplexLp x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hx : reLp (mkComplexLp x y) = x := by ext j; rfl
  have hy : imLp (mkComplexLp x y) = y := by ext j; rfl
  rw [norm_sq_complexLp, hx, hy]

private theorem norm_mkComplexLp_zero (x : EuclideanSpace ℝ (Fin N)) :
    ‖mkComplexLp x 0‖ = ‖x‖ := by
  have hsq := norm_sq_mkComplexLp x 0
  rw [norm_zero, zero_pow two_ne_zero, add_zero] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private theorem inner_mkComplexLp_real (u x y : EuclideanSpace ℝ (Fin N)) :
    ⟪mkComplexLp u 0, mkComplexLp x y⟫_ℂ = (⟪u, x⟫_ℝ : ℂ) + (⟪u, y⟫_ℝ : ℂ) * Complex.I := by
  simp only [mkComplexLp, PiLp.inner_apply, RCLike.inner_apply]; push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im, mul_comm]

private theorem starProjectionMap_toComplex_apply (V : finiteGrassmannian ℝ r N)
    (z : EuclideanSpace ℂ (Fin N)) :
    starProjectionMap (toComplex V) z =
      mkComplexLp (starProjectionMap V (reLp z)) (starProjectionMap V (imLp z)) := by
  rw [starProjectionMap_def, starProjectionMap_def]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rw [mem_toEuclidean, mem_toComplex_iff]
    exact ⟨mem_toEuclidean.1 (Submodule.starProjection_apply_mem V.toEuclidean (reLp z)),
      mem_toEuclidean.1 (Submodule.starProjection_apply_mem V.toEuclidean (imLp z))⟩
  · rw [mem_toEuclidean, mem_toComplex_iff] at hw
    have horth (u v : EuclideanSpace ℝ (Fin N)) (hv : v.ofLp ∈ V.val) :
        ⟪u - V.toEuclidean.starProjection u, v⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal V.toEuclidean _).1
        (V.toEuclidean.sub_starProjection_mem_orthogonal u) v (mem_toEuclidean.2 hv)
    set dx := reLp z - V.toEuclidean.starProjection (reLp z)
    set dy := imLp z - V.toEuclidean.starProjection (imLp z)
    have hsub : z - mkComplexLp (V.toEuclidean.starProjection (reLp z))
        (V.toEuclidean.starProjection (imLp z)) =
        mkComplexLp dx 0 + Complex.I • mkComplexLp dy 0 := by
      ext j; apply Complex.ext <;> simp [mkComplexLp, dx, dy, reLp, imLp]
    have hw_eq : w = mkComplexLp (reLp w) (imLp w) := by ext j; apply Complex.ext <;> rfl
    rw [hsub, hw_eq, inner_add_left, inner_smul_left, inner_mkComplexLp_real,
      inner_mkComplexLp_real, horth (reLp z) (reLp w) hw.1, horth (reLp z) (imLp w) hw.2,
      horth (imLp z) (reLp w) hw.1, horth (imLp z) (imLp w) hw.2]
    simp

/-- Complexification commutes with orthogonal complements:
`(toComplex V).orthogonal = toComplex V.orthogonal`. -/
@[simp, grind =] theorem orthogonal_toComplex (V : finiteGrassmannian ℝ r N) :
    (toComplex V).orthogonal = toComplex V.orthogonal := by
  apply starProjectionMap_injective
  rw [starProjectionMap_orthogonal]
  refine ContinuousLinearMap.ext fun z ↦ ?_
  rw [sub_apply, one_apply_eq_self, starProjectionMap_toComplex_apply,
    starProjectionMap_toComplex_apply, starProjectionMap_orthogonal]
  simp only [sub_apply, one_apply_eq_self]
  ext j; apply Complex.ext <;> simp [mkComplexLp, reLp, imLp]

/-- `finiteGrassmannian.toComplex` preserves the Kato projection-gap metric:
`gapDist (toComplex V) (toComplex W) = gapDist V W`. -/
@[simp, grind =] theorem gapDist_toComplex (V W : finiteGrassmannian ℝ r N) :
    gapDist (toComplex V) (toComplex W) = gapDist V W := by
  rw [gapDist_eq_norm_sub, gapDist_eq_norm_sub]
  set T := starProjectionMap V - starProjectionMap W
  set Tc := starProjectionMap (toComplex V) - starProjectionMap (toComplex W)
  have hTc (z : EuclideanSpace ℂ (Fin N)) :
      Tc z = mkComplexLp (T (reLp z)) (T (imLp z)) := by
    ext j; apply Complex.ext <;> simp [Tc, T, starProjectionMap_toComplex_apply, mkComplexLp]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound Tc (norm_nonneg T) fun z ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound T (norm_nonneg Tc) fun x ↦ ?_)
  · have hsq : ‖Tc z‖ ^ 2 ≤ (‖T‖ * ‖z‖) ^ 2 := by
      rw [hTc, norm_sq_mkComplexLp, mul_pow, norm_sq_complexLp, mul_add]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (reLp z)) 2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (imLp z)) 2
      linarith [mul_pow ‖T‖ ‖reLp z‖ 2, mul_pow ‖T‖ ‖imLp z‖ 2]
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (norm_nonneg T) (norm_nonneg z)) <| by
      simpa only [sq] using hsq
  · have hnorm_Tx : ‖Tc (mkComplexLp x 0)‖ = ‖T x‖ := by
      rw [hTc, show reLp (mkComplexLp x 0) = x by ext j; rfl,
        show imLp (mkComplexLp x 0) = 0 by ext j; rfl, map_zero, norm_mkComplexLp_zero]
    rw [← hnorm_Tx, ← norm_mkComplexLp_zero x]; exact Tc.le_opNorm (mkComplexLp x 0)

/-! ### 5. Fixed-point locus of complex conjugation on finite Grassmannians -/
private noncomputable def realSliceSubmodule (U : Submodule ℂ (Fin N → ℂ)) :
    Submodule ℝ (Fin N → ℝ) :=
  (U.restrictScalars ℝ).comap (Complex.ofRealLI.toLinearMap.compLeft (Fin N))

private theorem complexSubspaceOfReal_realSlice_of_conjMap_eq
    {U : finiteGrassmannian ℂ r N} (hU : conjMap U = U) :
    complexSubspaceOfReal (realSliceSubmodule U.val) = U.val := by
  ext z
  change ((fun j ↦ ((z j).re : ℂ)) ∈ U.val ∧ (fun j ↦ ((z j).im : ℂ)) ∈ U.val) ↔ z ∈ U.val
  constructor
  · rintro ⟨hre, him⟩
    have hz : z = (fun j ↦ ((z j).re : ℂ)) + Complex.I • (fun j ↦ ((z j).im : ℂ)) :=
      funext fun j ↦ by apply Complex.ext <;> simp
    rw [hz]; exact U.val.add_mem hre (U.val.smul_mem Complex.I him)
  · intro hz
    have hzb : star z ∈ U.val := by
      have hm : star z ∈ (conjMap U).val := by rw [mem_conjMap_iff, star_star]; exact hz
      rwa [hU] at hm
    have hre_eq : (fun j ↦ ((z j).re : ℂ)) = ((2 : ℂ)⁻¹) • (z + star z) :=
      funext fun j ↦ Complex.ext (by simp [Complex.conj_re]; ring) (by simp [Complex.conj_im])
    have him_eq : (fun j ↦ ((z j).im : ℂ)) = ((-Complex.I / 2 : ℂ)) • (z - star z) :=
      funext fun j ↦ Complex.ext
        (by simp [div_eq_mul_inv, Complex.conj_re, Complex.conj_im]; ring)
        (by simp [div_eq_mul_inv, Complex.conj_re, Complex.conj_im])
    exact ⟨hre_eq ▸ U.val.smul_mem _ (U.val.add_mem hz hzb),
      him_eq ▸ U.val.smul_mem _ (U.val.sub_mem hz hzb)⟩

/-- The image of `toComplex` on `finiteGrassmannian ℝ r N` is precisely the fixed-point locus of
`conjHomeomorph ℂ r N`. -/
theorem range_toComplex_eq_fixedPoints_conjHomeomorph :
    Set.range (toComplex (r := r) (N := N)) = Function.fixedPoints (conjHomeomorph ℂ r N) := by
  ext U; simp only [Set.mem_range, Function.mem_fixedPoints]
  change (∃ V : finiteGrassmannian ℝ r N, toComplex V = U) ↔ conjHomeomorph ℂ r N U = U
  rw [conjHomeomorph_apply]; refine ⟨fun ⟨V, hV⟩ ↦ hV ▸ conjMap_toComplex V, fun hU ↦ ?_⟩
  let Wsub := realSliceSubmodule U.val
  have hceq := complexSubspaceOfReal_realSlice_of_conjMap_eq hU
  let W0 : finiteGrassmannian ℝ (Module.finrank ℝ Wsub) N := ⟨Wsub, rfl⟩
  have hW0_coe : (toComplex W0).val = U.val := hceq
  have hd : Module.finrank ℝ Wsub = r := by
    have h1 := (toComplex W0).property; rw [hW0_coe, U.property] at h1; exact h1.symm
  exact ⟨⟨Wsub, hd⟩, Subtype.ext hceq⟩

/-- Complexification of `V` lies in `Function.fixedPoints (conjHomeomorph ℂ r N)`. -/
theorem toComplex_mem_fixedPoints_conjHomeomorph (V : finiteGrassmannian ℝ r N) :
    toComplex V ∈ Function.fixedPoints (conjHomeomorph ℂ r N) := by
  rw [← range_toComplex_eq_fixedPoints_conjHomeomorph]; exact mem_range_self V

/-- Canonical homeomorphism between `finiteGrassmannian ℝ r N` and
`Function.fixedPoints (conjHomeomorph ℂ r N)`. -/
noncomputable def realHomeomorphFixedPointsConj (r N : ℕ) :
    finiteGrassmannian ℝ r N ≃ₜ Function.fixedPoints (conjHomeomorph ℂ r N) :=
  isClosedEmbedding_toComplex.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_toComplex_eq_fixedPoints_conjHomeomorph)

/-- Definitional formula for `realHomeomorphFixedPointsConj r N`. -/
theorem realHomeomorphFixedPointsConj_def (r N : ℕ) :
    realHomeomorphFixedPointsConj r N =
      isClosedEmbedding_toComplex.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr range_toComplex_eq_fixedPoints_conjHomeomorph) := by rfl

/-- The underlying complex plane of `realHomeomorphFixedPointsConj r N V` is `toComplex V`. -/
@[simp, grind =] theorem coe_realHomeomorphFixedPointsConj_apply (V : finiteGrassmannian ℝ r N) :
    (realHomeomorphFixedPointsConj r N V : finiteGrassmannian ℂ r N) = toComplex V := by rfl

/-- The inverse of `realHomeomorphFixedPointsConj r N` recovers `V` from `toComplex V`. -/
@[simp, grind =] theorem realHomeomorphFixedPointsConj_symm_toComplex
    (V : finiteGrassmannian ℝ r N) :
    (realHomeomorphFixedPointsConj r N).symm
      ⟨toComplex V, toComplex_mem_fixedPoints_conjHomeomorph V⟩ = V :=
  (realHomeomorphFixedPointsConj r N).injective <| Subtype.ext <| by simp

/-- Explicit imaginary coordinate-graph plane in `finiteGrassmannian ℂ (r + 1) (r + 1 + (q + 1))`
that is not fixed by complex conjugation. -/
theorem graph_single_I_notMem_fixedPoints_conjHomeomorph :
    graph (Matrix.single (0 : Fin (r + 1)) (0 : Fin (q + 1)) Complex.I) ∉
      Function.fixedPoints (conjHomeomorph ℂ (r + 1) (r + 1 + (q + 1))) := by
  rw [Function.mem_fixedPoints]
  change conjHomeomorph ℂ (r + 1) (r + 1 + (q + 1))
      (graph (Matrix.single (0 : Fin (r + 1)) (0 : Fin (q + 1)) Complex.I)) ≠ _
  rw [conjHomeomorph_apply, conjMap_graph]; intro h
  have h00 := congrFun (congrFun (graph_injective h) 0) 0
  simp only [Matrix.map_apply, Matrix.single_apply_same, RCLike.star_def, Complex.conj_I] at h00
  have him := congrArg Complex.im h00
  norm_num at him

/-- Concrete witness on `finiteGrassmannian ℂ 1 2`: the complex line `graph (single 0 0 I)` is not
fixed by `conjHomeomorph ℂ 1 2`. -/
theorem graph_single_I_one_two_notMem_fixedPoints_conjHomeomorph :
    graph (Matrix.single (0 : Fin 1) (0 : Fin 1) Complex.I) ∉
      Function.fixedPoints (conjHomeomorph ℂ 1 2) :=
  graph_single_I_notMem_fixedPoints_conjHomeomorph (r := 0) (q := 0)

/-- Sharp fixed-point locus dichotomy on finite complex Grassmannians:
`Function.fixedPoints (conjHomeomorph ℂ r N) = Set.univ` holds if and only if `N < r`, `r = 0`, or
`r = N`. -/
theorem fixedPoints_conjHomeomorph_complex_eq_univ_iff (r N : ℕ) :
    Function.fixedPoints (conjHomeomorph ℂ r N) = Set.univ ↔ N < r ∨ r = 0 ∨ r = N := by
  rw [← subsingleton_iff (𝕜 := ℂ) (r := r) (N := N)]
  refine ⟨fun huniv ↦ ?_, fun hsub ↦ eq_univ_of_forall fun U ↦ Subsingleton.elim _ _⟩
  by_contra hnot
  rw [not_subsingleton_iff_nontrivial, nontrivial_iff] at hnot
  obtain ⟨hr, hN⟩ := hnot
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨q', rfl⟩ : ∃ q', N = (r' + 1) + (q' + 1) := ⟨N - (r' + 1) - 1, by omega⟩
  exact graph_single_I_notMem_fixedPoints_conjHomeomorph (huniv.symm ▸ mem_univ _)

end ToComplex

end finiteGrassmannian

/-! ### 6. Real-to-complex closed embedding and fixed-point locus (infinite) -/

namespace infiniteGrassmannian

open finiteGrassmannian
section ToComplex
variable {k n : ℕ}
private def finsuppComplexOfReal (U : Submodule ℝ (ℕ →₀ ℝ)) : Submodule ℂ (ℕ →₀ ℂ) where
  carrier := {z | z.mapRange Complex.re Complex.zero_re ∈ U ∧
    z.mapRange Complex.im Complex.zero_im ∈ U}
  zero_mem' := by simp [U.zero_mem]
  add_mem' {z w} hz hw := by
    have hre : (z + w).mapRange Complex.re Complex.zero_re =
        z.mapRange Complex.re Complex.zero_re + w.mapRange Complex.re Complex.zero_re := by
      ext m; simp
    have him : (z + w).mapRange Complex.im Complex.zero_im =
        z.mapRange Complex.im Complex.zero_im + w.mapRange Complex.im Complex.zero_im := by
      ext m; simp
    exact ⟨hre ▸ U.add_mem hz.1 hw.1, him ▸ U.add_mem hz.2 hw.2⟩
  smul_mem' c {z} hz := by
    have hre : (c • z).mapRange Complex.re Complex.zero_re =
        c.re • z.mapRange Complex.re Complex.zero_re -
          c.im • z.mapRange Complex.im Complex.zero_im := by ext m; simp [Complex.mul_re]
    have him : (c • z).mapRange Complex.im Complex.zero_im =
        c.re • z.mapRange Complex.im Complex.zero_im +
          c.im • z.mapRange Complex.re Complex.zero_re := by ext m; simp [Complex.mul_im]
    exact ⟨hre ▸ U.sub_mem (U.smul_mem c.re hz.1) (U.smul_mem c.im hz.2),
      him ▸ U.add_mem (U.smul_mem c.re hz.2) (U.smul_mem c.im hz.1)⟩

private theorem finsuppComplexOfReal_toInfinite (V : finiteGrassmannian ℝ k n) :
    finsuppComplexOfReal (toInfinite V).val =
        (toInfinite (finiteGrassmannian.toComplex V)).val := by
  ext z
  change (z.mapRange Complex.re Complex.zero_re ∈ (toInfinite V).val ∧
    z.mapRange Complex.im Complex.zero_im ∈ (toInfinite V).val) ↔
    z ∈ (toInfinite (finiteGrassmannian.toComplex V)).val
  simp only [mem_toInfinite, finiteGrassmannian.mem_toComplex_iff, Finsupp.mapRange_apply]
  exact ⟨fun ⟨⟨hre, hzre⟩, ⟨him, hzim⟩⟩ ↦
      ⟨⟨hre, him⟩, fun i hi ↦ Complex.ext (hzre i hi) (hzim i hi)⟩,
    fun ⟨⟨hre, him⟩, hz⟩ ↦
      ⟨⟨hre, fun i hi ↦ by simp [hz i hi]⟩, ⟨him, fun i hi ↦ by simp [hz i hi]⟩⟩⟩

/-- Real-to-complex infinite Grassmannian map $\iota_{\mathbb{R}, \mathbb{C}}^\infty :
\mathrm{Gr}_k(\mathbb{R}^\infty) \to \mathrm{Gr}_k(\mathbb{C}^\infty)$. -/
noncomputable def toComplex (W : infiniteGrassmannian ℝ k) : infiniteGrassmannian ℂ k :=
  ⟨finsuppComplexOfReal W.val, by
    obtain ⟨n, V, rfl⟩ := exists_toInfinite_eq W
    rw [finsuppComplexOfReal_toInfinite V]; exact (toInfinite
        (finiteGrassmannian.toComplex V)).property⟩

/-- Real-imaginary coordinate characterization of membership in `infiniteGrassmannian.toComplex W`.
-/
@[simp, grind =] theorem mem_toComplex_iff (W : infiniteGrassmannian ℝ k) (z : ℕ →₀ ℂ) :
    z ∈ (toComplex W).val ↔ z.mapRange Complex.re Complex.zero_re ∈ W.val ∧
      z.mapRange Complex.im Complex.zero_im ∈ W.val := Iff.rfl

/-- Compatibility of `infiniteGrassmannian.toComplex` with finite-stage inclusions `toInfinite`. -/
@[simp, grind =] theorem toComplex_toInfinite (V : finiteGrassmannian ℝ k n) :
    toComplex (toInfinite V) = toInfinite (finiteGrassmannian.toComplex V) :=
  Subtype.ext (finsuppComplexOfReal_toInfinite V)

/-- `infiniteGrassmannian.toComplex` sends the real `basepoint` to the complex `basepoint`. -/
@[simp, grind =] theorem toComplex_basepoint :
    toComplex (basepoint ℝ k) = basepoint ℂ k := by
  let topR : finiteGrassmannian ℝ k k := ⟨⊤, (finrank_top ℝ _).trans (Module.finrank_fin_fun ℝ)⟩
  let topC : finiteGrassmannian ℂ k k := ⟨⊤, (finrank_top ℂ _).trans (Module.finrank_fin_fun ℂ)⟩
  have hbR : basepoint ℝ k = toInfinite topR := Subtype.ext <| by
    rw [coe_basepoint, coe_toInfinite, Submodule.map_top, Finsupp.range_coordinateInclusion]
  have hbC : basepoint ℂ k = toInfinite topC := Subtype.ext <| by
    rw [coe_basepoint, coe_toInfinite, Submodule.map_top, Finsupp.range_coordinateInclusion]
  rw [hbR, hbC, toComplex_toInfinite]; congr 1; apply Subtype.ext; rw [coe_eq_top, coe_eq_top]

/-- Complex conjugation fixes `infiniteGrassmannian.toComplex W`. -/
@[simp, grind =] theorem conjMap_toComplex (W : infiniteGrassmannian ℝ k) :
    conjMap (toComplex W) = toComplex W := by
  obtain ⟨n, V, rfl⟩ := exists_toInfinite_eq W
  rw [toComplex_toInfinite, ← toInfinite_conjMap, finiteGrassmannian.conjMap_toComplex]

/-- `infiniteGrassmannian.toComplex` is injective. -/
theorem toComplex_injective :
    Function.Injective (toComplex : infiniteGrassmannian ℝ k → infiniteGrassmannian ℂ k) := by
  intro W₁ W₂ h
  obtain ⟨n₁, V₁, rfl⟩ := exists_toInfinite_eq W₁
  obtain ⟨n₂, V₂, rfl⟩ := exists_toInfinite_eq W₂
  rw [← toInfinite_ambientInclusion (le_max_left n₁ n₂) V₁,
    ← toInfinite_ambientInclusion (le_max_right n₁ n₂) V₂] at h ⊢
  rw [toComplex_toInfinite, toComplex_toInfinite, toInfinite_inj,
    finiteGrassmannian.toComplex_inj] at h
  rw [h]

/-- Injectivity equivalence `toComplex W₁ = toComplex W₂ ↔ W₁ = W₂` on infinite Grassmannians. -/
@[simp] theorem toComplex_inj {W₁ W₂ : infiniteGrassmannian ℝ k} :
    toComplex W₁ = toComplex W₂ ↔ W₁ = W₂ := toComplex_injective.eq_iff

/-- Continuity of `infiniteGrassmannian.toComplex` in the final stage topology. -/
@[fun_prop] theorem continuous_toComplex :
    Continuous (toComplex : infiniteGrassmannian ℝ k → infiniteGrassmannian ℂ k) :=
  continuous_iff.2 fun n ↦ by
    have hcomp : (toComplex : infiniteGrassmannian ℝ k → _) ∘
        (toInfinite : finiteGrassmannian ℝ k n → _) = toInfinite ∘ finiteGrassmannian.toComplex :=
      funext toComplex_toInfinite
    rw [hcomp]; exact continuous_toInfinite.comp finiteGrassmannian.continuous_toComplex

/-- Stagewise preimage formula for images under `infiniteGrassmannian.toComplex`:
`(toInfinite (𝕜 := ℂ)) ⁻¹' (toComplex '' C) = finiteGrassmannian.toComplex '' (toInfinite ⁻¹' C)`.
-/
theorem preimage_toInfinite_image_toComplex (C : Set (infiniteGrassmannian ℝ k)) :
    (toInfinite (𝕜 := ℂ) (k := k) (n := n)) ⁻¹' (toComplex '' C) =
      finiteGrassmannian.toComplex '' ((toInfinite (𝕜 := ℝ) (k := k) (n := n)) ⁻¹' C) := by
  ext U; simp only [Set.mem_preimage, Set.mem_image]; constructor
  · rintro ⟨W, hWC, hWU⟩
    have hconj : finiteGrassmannian.conjMap U = U :=
      toInfinite_injective ((toInfinite_conjMap U).trans (hWU ▸ conjMap_toComplex W))
    have hmem : U ∈ Set.range (finiteGrassmannian.toComplex (r := k) (N := n)) := by
      rw [finiteGrassmannian.range_toComplex_eq_fixedPoints_conjHomeomorph]
      change finiteGrassmannian.conjHomeomorph ℂ k n U = U
      rwa [finiteGrassmannian.conjHomeomorph_apply]
    obtain ⟨V, rfl⟩ := hmem
    exact ⟨V, toComplex_injective (hWU.trans (toComplex_toInfinite V).symm) ▸ hWC, rfl⟩
  · rintro ⟨V, hVC, rfl⟩; exact ⟨toInfinite V, hVC, toComplex_toInfinite V⟩

/-- `infiniteGrassmannian.toComplex` is a closed topological embedding. -/
theorem isClosedEmbedding_toComplex :
    IsClosedEmbedding (toComplex : infiniteGrassmannian ℝ k → infiniteGrassmannian ℂ k) :=
  .of_continuous_injective_isClosedMap continuous_toComplex toComplex_injective fun C hC ↦
    isClosed_iff.2 fun n ↦ by
      rw [preimage_toInfinite_image_toComplex]
      exact finiteGrassmannian.isClosedEmbedding_toComplex.isClosedMap _ (isClosed_iff.1 hC n)

/-- The image of `infiniteGrassmannian.toComplex` equals the fixed-point locus of
`infiniteGrassmannian.conjHomeomorph ℂ k`. -/
theorem range_toComplex_eq_fixedPoints_conjHomeomorph :
    Set.range (toComplex (k := k)) = Function.fixedPoints (conjHomeomorph ℂ k) := by
  ext U; simp only [Set.mem_range, Function.mem_fixedPoints]
  change (∃ W : infiniteGrassmannian ℝ k, toComplex W = U) ↔ conjHomeomorph ℂ k U = U
  rw [conjHomeomorph_apply]; refine ⟨fun ⟨W, hW⟩ ↦ hW ▸ conjMap_toComplex W, fun hU ↦ ?_⟩
  obtain ⟨n, V, rfl⟩ := exists_toInfinite_eq U
  have hmem : V ∈ Set.range (finiteGrassmannian.toComplex (r := k) (N := n)) := by
    rw [finiteGrassmannian.range_toComplex_eq_fixedPoints_conjHomeomorph]
    change finiteGrassmannian.conjHomeomorph ℂ k n V = V
    rw [finiteGrassmannian.conjHomeomorph_apply]
    exact toInfinite_injective ((toInfinite_conjMap V).trans hU)
  obtain ⟨V₀, rfl⟩ := hmem
  exact ⟨toInfinite V₀, toComplex_toInfinite V₀⟩

/-- Complexification of `W` lies in `Function.fixedPoints (conjHomeomorph ℂ k)`. -/
theorem toComplex_mem_fixedPoints_conjHomeomorph (W : infiniteGrassmannian ℝ k) :
    toComplex W ∈ Function.fixedPoints (conjHomeomorph ℂ k) := by
  rw [← range_toComplex_eq_fixedPoints_conjHomeomorph]; exact mem_range_self W

/-- Canonical homeomorphism between `infiniteGrassmannian ℝ k` and
`Function.fixedPoints (conjHomeomorph ℂ k)`. -/
noncomputable def realHomeomorphFixedPointsConj (k : ℕ) :
    infiniteGrassmannian ℝ k ≃ₜ Function.fixedPoints (conjHomeomorph ℂ k) :=
  isClosedEmbedding_toComplex.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_toComplex_eq_fixedPoints_conjHomeomorph)

/-- Definitional formula for `infiniteGrassmannian.realHomeomorphFixedPointsConj k`. -/
theorem realHomeomorphFixedPointsConj_def (k : ℕ) :
    realHomeomorphFixedPointsConj k =
      isClosedEmbedding_toComplex.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr range_toComplex_eq_fixedPoints_conjHomeomorph) := by rfl

/-- The underlying complex plane of `realHomeomorphFixedPointsConj k W` is `toComplex W`. -/
@[simp, grind =] theorem coe_realHomeomorphFixedPointsConj_apply (W : infiniteGrassmannian ℝ k) :
    (realHomeomorphFixedPointsConj k W : infiniteGrassmannian ℂ k) = toComplex W := by rfl

/-- The inverse of `realHomeomorphFixedPointsConj k` recovers `W` from `toComplex W`. -/
@[simp, grind =] theorem realHomeomorphFixedPointsConj_symm_toComplex
    (W : infiniteGrassmannian ℝ k) :
    (realHomeomorphFixedPointsConj k).symm
      ⟨toComplex W, toComplex_mem_fixedPoints_conjHomeomorph W⟩ = W :=
  (realHomeomorphFixedPointsConj k).injective <| Subtype.ext <| by simp

/-- Explicit witness in `infiniteGrassmannian ℂ (k + 1)` not fixed by `conjHomeomorph ℂ (k + 1)`. -/
theorem toInfinite_graph_single_I_notMem_fixedPoints_conjHomeomorph :
    toInfinite (graph (Matrix.single (0 : Fin (k + 1)) (0 : Fin 1) Complex.I)) ∉
      Function.fixedPoints (conjHomeomorph ℂ (k + 1)) := by
  rw [Function.mem_fixedPoints]
  change conjHomeomorph ℂ (k + 1)
      (toInfinite (graph (Matrix.single (0 : Fin (k + 1)) (0 : Fin 1) Complex.I))) ≠ _
  rw [conjHomeomorph_apply, ← toInfinite_conjMap, ne_eq, toInfinite_inj]
  exact finiteGrassmannian.graph_single_I_notMem_fixedPoints_conjHomeomorph (r := k) (q := 0)

/-- Sharp fixed-point locus dichotomy on infinite complex Grassmannians:
`Function.fixedPoints (conjHomeomorph ℂ k) = Set.univ ↔ k = 0`. -/
theorem fixedPoints_conjHomeomorph_complex_eq_univ_iff (k : ℕ) :
    Function.fixedPoints (conjHomeomorph ℂ k) = Set.univ ↔ k = 0 := by
  cases k with
  | zero => exact ⟨fun _ ↦ rfl, fun _ ↦ eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _⟩
  | succ k' =>
    refine ⟨fun huniv ↦ False.elim ?_, fun h ↦ absurd h (Nat.succ_ne_zero k')⟩
    exact toInfinite_graph_single_I_notMem_fixedPoints_conjHomeomorph (huniv.symm ▸ mem_univ _)

end ToComplex

end infiniteGrassmannian

end TauCeti
