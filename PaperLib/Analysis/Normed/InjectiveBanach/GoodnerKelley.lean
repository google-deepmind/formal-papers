module

public import PaperLib.Analysis.Normed.InjectiveBanach.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ExtremallyDisconnected

import PaperLib.Topology.Compactification.GleasonCover.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# The Goodner–Kelley–Hasumi Characterization of `1`-Injective Banach Spaces

This module establishes the **Goodner–Kelley–Hasumi theorem** over real or complex scalars
(`[RCLike 𝕜]`): a Banach space `X` is `1`-injective
(`PaperLib.NormedSpace.IsLambdaInjective 𝕜 1 X`) if and only if `X` is linearly isometrically
isomorphic to `C(K, 𝕜)` for some compact Hausdorff extremally disconnected (Stonean) space `K`.
As a structural consequence, every infinite-dimensional `1`-injective Banach space over `𝕜`
contains a linear isometric copy of `ℓ_∞(ℕ, 𝕜)`.

The proof proceeds in four parts:

1. **Sufficiency
   (`PaperLib.NormedSpace.isLambdaInjective_one_continuousMap`)**:
   For a compact Hausdorff extremally disconnected space `K : Type v`, equipping a copy
   `DiscreteCopy K : Type v` with the discrete topology yields a continuous surjection from
   `StoneCech (DiscreteCopy K)` onto `K`. By Gleason's projectivity theorem
   (`CompactT2.ExtremallyDisconnected.projective`), this surjection admits a continuous section
   `s : K → StoneCech (DiscreteCopy K)`. Extending bounded scalar functions across
   `StoneCech (DiscreteCopy K)` and pulling back along `s` constructs a norm-`≤ 1` continuous
   linear retraction from `ℓ_∞(DiscreteCopy K, 𝕜)` onto `C(K, 𝕜)`.
2. **Necessity**:
  `PaperLib.NormedSpace.exists_extremallyDisconnected_linearIsometryEquiv_of_isLambdaInjective_one`
   Following Cohen's envelope method combined with the Gleason cover, Zorn's lemma produces a
   minimal closed norming subset `K₀` of the weak-$*$ closed unit ball of `StrongDual 𝕜 X`. Pulling
   evaluation back along `TopologicalSpace.gleasonCoverMap K₀` embeds `X` linearly and isometrically
   into `C(Ω, 𝕜)` on the Stonean Gleason cover `Ω = TopologicalSpace.GleasonCover K₀`. A norm-`≤ 1`
   projection `Q` of `C(Ω, 𝕜)` onto the image of `X` preserves functions supported on clopen subsets
   by minimality of `K₀` and irreducibility of `gleasonCoverMap`, hence commutes with clopen
   indicators, equals multiplication by `Q 1` by clopen step-function density, and satisfies
   `Q 1 = 1`, proving surjectivity of the embedding.
3. **Equivalence
   (`PaperLib.NormedSpace.isLambdaInjective_one_iff_exists_extremallyDisconnected_continuousMap`)**:
   Combines both directions via cross-universe linear isometric invariance of
   `PaperLib.NormedSpace.IsLambdaInjective`.
4. **Isometric `ℓ_∞(ℕ, 𝕜)` copy
   (`PaperLib.NormedSpace.exists_linearIsometry_lp_infty_of_isLambdaInjective_one`)**:
   An infinite compact Hausdorff extremally disconnected space `K` admits a sequence of pairwise
   disjoint nonempty clopen subsets `C n` (closures of pairwise disjoint nonempty open sets), giving
   a linear isometric embedding of `c₀(ℕ, 𝕜)` into `C(K, 𝕜)` whose norm-`≤ 1` extension to
   `ℓ_∞(ℕ, 𝕜)` preserves all coordinates at sample points `d n ∈ C n` and is therefore an isometry.

## Main declarations

- `PaperLib.NormedSpace.isLambdaInjective_one_continuousMap`: `C(K, 𝕜)` is `1`-injective for every
  compact Hausdorff extremally disconnected space `K` and scalar field `[RCLike 𝕜]`.
- `PaperLib.NormedSpace.exists_extremallyDisconnected_linearIsometryEquiv_of_isLambdaInjective_one`
  (forward direction): every `1`-injective Banach space `X` over `[RCLike 𝕜]` is linearly
  isometrically isomorphic to `C(K, 𝕜)` for a compact Hausdorff extremally disconnected space
  `K : Type (max u v)`.
- `PaperLib.NormedSpace.isLambdaInjective_one_iff_exists_extremallyDisconnected_continuousMap`:
  full Goodner–Kelley–Hasumi `iff` characterization of `1`-injective Banach spaces.
- `PaperLib.NormedSpace.exists_linearIsometry_lp_infty_of_isLambdaInjective_one`: every
  infinite-dimensional `1`-injective Banach space over `[RCLike 𝕜]` admits a linear isometric
  embedding from `lp (fun _ : ℕ ↦ 𝕜) ∞`.

## References

* Tomasz Kania, Grzegorz Lewicki, *A forgotten theorem of Pe{\l}czy\'nski:
  $(\lambda+)$-injective spaces need not be $\lambda$-injective -- the case $\lambda\in (1,2]$*,
  arXiv:2201.07837 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal ZeroAtInfty

universe u v

namespace PaperLib

namespace NormedSpace

/-! ### 1. Sufficiency: `1`-injectivity of `C(K, 𝕜)` on Stonean spaces -/

section ReverseGoodnerKelley

/-- Same-universe wrapper equipping a type `α : Type v` with the discrete topology. -/
private structure DiscreteCopy (α : Type v) : Type v where
  ofVal ::
  val : α

private instance instTopologicalSpaceDiscreteCopy (α : Type v) :
    TopologicalSpace (DiscreteCopy α) := ⊥

private instance instDiscreteTopologyDiscreteCopy (α : Type v) :
    DiscreteTopology (DiscreteCopy α) := ⟨rfl⟩

/-- Canonical linear isometric evaluation embedding of `C(K, 𝕜)` into
`lp (fun _ : DiscreteCopy K ↦ 𝕜) ∞`. -/
private noncomputable def toLpDiscreteCopy (𝕜 : Type u) [RCLike 𝕜]
    (K : Type v) [TopologicalSpace K] [CompactSpace K] :
    C(K, 𝕜) →ₗᵢ[𝕜] lp (fun _ : DiscreteCopy K ↦ 𝕜) ∞ where
  toFun f := ⟨fun d ↦ f d.val, memℓp_infty ⟨‖f‖, by
    rintro _ ⟨d, rfl⟩; exact ContinuousMap.norm_coe_le_norm f d.val⟩⟩
  map_add' _ _ := lp.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := lp.ext (funext fun _ ↦ rfl)
  norm_map' f := by
    let u : lp (fun _ : DiscreteCopy K ↦ 𝕜) ∞ := ⟨fun d ↦ f d.val, memℓp_infty ⟨‖f‖, by
      rintro _ ⟨d, rfl⟩; exact ContinuousMap.norm_coe_le_norm f d.val⟩⟩
    change ‖u‖ = ‖f‖
    exact le_antisymm
      (lp.norm_le_of_forall_le (norm_nonneg f) fun d ↦ ContinuousMap.norm_coe_le_norm f d.val)
      ((ContinuousMap.norm_le f (norm_nonneg u)).2 fun x ↦
        lp.norm_apply_le_norm ENNReal.top_ne_zero u ⟨x⟩)

section StoneCechLpExt

variable {𝕜 : Type u} [RCLike 𝕜] {α : Type v}

private noncomputable def lpClosedBallMap (b : lp (fun _ : DiscreteCopy α ↦ 𝕜) ∞) :
    C(StoneCech (DiscreteCopy α), closedBall (0 : 𝕜) ‖b‖) :=
  have : CompactSpace (closedBall (0 : 𝕜) ‖b‖) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : 𝕜) ‖b‖)
  let b₀ : DiscreteCopy α → closedBall (0 : 𝕜) ‖b‖ := fun d ↦
    ⟨b d, mem_closedBall_zero_iff.mpr (lp.norm_apply_le_norm ENNReal.top_ne_zero b d)⟩
  ⟨stoneCechExtend (continuous_of_discreteTopology (f := b₀)),
    continuous_stoneCechExtend (continuous_of_discreteTopology (f := b₀))⟩

/-- Stone–Čech extension of a bounded scalar family `b : lp (fun _ : DiscreteCopy α ↦ 𝕜) ∞` to
`C(StoneCech (DiscreteCopy α), 𝕜)` via compactness of closed balls in `𝕜`. -/
private noncomputable def lpStoneCechExt (b : lp (fun _ : DiscreteCopy α ↦ 𝕜) ∞) :
    C(StoneCech (DiscreteCopy α), 𝕜) :=
  ⟨Subtype.val ∘ lpClosedBallMap b, continuous_subtypeVal.comp (lpClosedBallMap b).continuous⟩

private lemma lpStoneCechExt_unit (b : lp (fun _ : DiscreteCopy α ↦ 𝕜) ∞) (d : DiscreteCopy α) :
    lpStoneCechExt b (stoneCechUnit d) = b d := by
  have : CompactSpace (closedBall (0 : 𝕜) ‖b‖) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : 𝕜) ‖b‖)
  let b₀ : DiscreteCopy α → closedBall (0 : 𝕜) ‖b‖ := fun d ↦
    ⟨b d, mem_closedBall_zero_iff.mpr (lp.norm_apply_le_norm ENNReal.top_ne_zero b d)⟩
  exact congrArg Subtype.val
    (congrFun (stoneCechExtend_extends (continuous_of_discreteTopology (f := b₀))) d)

private lemma norm_lpStoneCechExt_apply_le (b : lp (fun _ : DiscreteCopy α ↦ 𝕜) ∞)
    (z : StoneCech (DiscreteCopy α)) :
    ‖lpStoneCechExt b z‖ ≤ ‖b‖ :=
  mem_closedBall_zero_iff.mp (lpClosedBallMap b z).property

private lemma lpStoneCechExt_eq_of_unit (b : lp (fun _ : DiscreteCopy α ↦ 𝕜) ∞)
    (F : C(StoneCech (DiscreteCopy α), 𝕜)) (hF : ∀ d : DiscreteCopy α, F (stoneCechUnit d) = b d) :
    lpStoneCechExt b = F := by
  ext z
  exact congrFun (denseRange_stoneCechUnit.equalizer (lpStoneCechExt b).continuous F.continuous
    (funext fun d ↦ (lpStoneCechExt_unit b d).trans (hF d).symm)) z

private lemma lpStoneCechExt_add (b₁ b₂ : lp (fun _ : DiscreteCopy α ↦ 𝕜) ∞) :
    lpStoneCechExt (b₁ + b₂) = lpStoneCechExt b₁ + lpStoneCechExt b₂ :=
  lpStoneCechExt_eq_of_unit (b₁ + b₂) (lpStoneCechExt b₁ + lpStoneCechExt b₂) fun d ↦ by
    change lpStoneCechExt b₁ (stoneCechUnit d) + lpStoneCechExt b₂ (stoneCechUnit d) = b₁ d + b₂ d
    rw [lpStoneCechExt_unit, lpStoneCechExt_unit]

private lemma lpStoneCechExt_smul (c : 𝕜) (b : lp (fun _ : DiscreteCopy α ↦ 𝕜) ∞) :
    lpStoneCechExt (c • b) = c • lpStoneCechExt b :=
  lpStoneCechExt_eq_of_unit (c • b) (c • lpStoneCechExt b) fun d ↦ by
    change c • lpStoneCechExt b (stoneCechUnit d) = c • b d
    rw [lpStoneCechExt_unit]

end StoneCechLpExt

/-- **Reverse direction of the Goodner–Kelley–Hasumi theorem.** For every scalar field `𝕜` with
`[RCLike 𝕜]` and every compact Hausdorff extremally disconnected topological space `K`, the
Banach space `C(K, 𝕜)` is `1`-injective (`PaperLib.NormedSpace.IsLambdaInjective 𝕜 1 C(K, 𝕜)`).
-/
theorem isLambdaInjective_one_continuousMap (𝕜 : Type u) [RCLike 𝕜]
    (K : Type v) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [ExtremallyDisconnected K] :
    IsLambdaInjective 𝕜 1 C(K, 𝕜) := by
  have hg₀ : Continuous (DiscreteCopy.val : DiscreteCopy K → K) := continuous_of_discreteTopology
  let q : StoneCech (DiscreteCopy K) → K := stoneCechExtend hg₀
  have hq_cont : Continuous q := continuous_stoneCechExtend hg₀
  have hq_unit : ∀ d : DiscreteCopy K, q (stoneCechUnit d) = d.val :=
    congrFun (stoneCechExtend_extends hg₀)
  obtain ⟨s, hs_cont, hqs⟩ := CompactT2.ExtremallyDisconnected.projective continuous_id hq_cont
    (fun x ↦ ⟨stoneCechUnit ⟨x⟩, hq_unit ⟨x⟩⟩)
  let sMap : C(K, StoneCech (DiscreteCopy K)) := ⟨s, hs_cont⟩
  let qMap : C(StoneCech (DiscreteCopy K), K) := ⟨q, hq_cont⟩
  let R_lin : lp (fun _ : DiscreteCopy K ↦ 𝕜) ∞ →ₗ[𝕜] C(K, 𝕜) :=
    { toFun := fun b ↦ (lpStoneCechExt b).comp sMap
      map_add' := fun b₁ b₂ ↦ by
        ext x
        change lpStoneCechExt (b₁ + b₂) (s x) = lpStoneCechExt b₁ (s x) + lpStoneCechExt b₂ (s x)
        rw [lpStoneCechExt_add]; rfl
      map_smul' := fun c b ↦ by
        ext x
        change lpStoneCechExt (c • b) (s x) = c • lpStoneCechExt b (s x)
        rw [lpStoneCechExt_smul]; rfl }
  have hR_bound : ∀ b : lp (fun _ : DiscreteCopy K ↦ 𝕜) ∞, ‖R_lin b‖ ≤ 1 * ‖b‖ := fun b ↦ by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg b)).2 fun x ↦ norm_lpStoneCechExt_apply_le b (s x)
  let R : lp (fun _ : DiscreteCopy K ↦ 𝕜) ∞ →L[𝕜] C(K, 𝕜) := R_lin.mkContinuous 1 hR_bound
  have hR_ret : ∀ f : C(K, 𝕜), R (toLpDiscreteCopy 𝕜 K f) = f := fun f ↦ by
    have hext : lpStoneCechExt (toLpDiscreteCopy 𝕜 K f) = f.comp qMap :=
      lpStoneCechExt_eq_of_unit _ (f.comp qMap) fun d ↦ congrArg f (hq_unit d)
    ext x
    change lpStoneCechExt (toLpDiscreteCopy 𝕜 K f) (s x) = f x
    rw [hext]
    exact congrArg f (congrFun hqs x)
  have h := isLambdaInjective_of_retraction le_rfl
    (isLambdaInjective_lp_infty 𝕜 (DiscreteCopy K)) (toLpDiscreteCopy 𝕜 K) R hR_ret
    (LinearMap.mkContinuous_norm_le _ zero_le_one _)
  rwa [one_mul] at h

end ReverseGoodnerKelley

/-! ### 2. Clopen indicators, phase alignment, and Stone-spectrum step approximation -/

section ClopenHelpers

section Normalization

variable {𝕜 : Type u} [RCLike 𝕜]

private lemma norm_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {x : E} (hx : x ≠ 0) : ‖(‖x‖⁻¹ : 𝕜) • x‖ = 1 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

private lemma smul_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {x : E} (hx : x ≠ 0) : (‖x‖ : 𝕜) • ((‖x‖⁻¹ : 𝕜) • x) = x := by
  have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul, mul_inv_cancel₀ hne,
    RCLike.ofReal_one, one_smul]

/-- Unit-norm conjugate phase `conj w / ‖w‖` aligning a nonzero scalar `w : 𝕜` with `(‖w‖ : 𝕜)`. -/
private noncomputable def conjPhase (w : 𝕜) : 𝕜 := conj w / (‖w‖ : 𝕜)

private lemma norm_conjPhase {w : 𝕜} (hw : w ≠ 0) : ‖conjPhase w‖ = 1 := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [conjPhase, norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_pos hpos, div_self hpos.ne']

private lemma conjPhase_mul_self {w : 𝕜} (hw : w ≠ 0) : conjPhase w * w = (‖w‖ : 𝕜) := by
  have hw0 : (‖w‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  calc conjPhase w * w = (conj w * w) / (‖w‖ : 𝕜) := div_mul_eq_mul_div (conj w) (‖w‖ : 𝕜) w
    _ = (‖w‖ : 𝕜) ^ 2 / (‖w‖ : 𝕜) := by rw [RCLike.conj_mul]
    _ = (‖w‖ : 𝕜) := by rw [sq, mul_div_cancel_right₀ _ hw0]

end Normalization

/-- Continuous `{0, 1}`-valued indicator function of a clopen set `C`. -/
private noncomputable def clopenInd {α : Type*} [TopologicalSpace α]
    (𝕜 : Type*) [Semiring 𝕜] [TopologicalSpace 𝕜] (C : Set α) (hC : IsClopen C) : C(α, 𝕜) where
  toFun := by classical exact fun x ↦ if x ∈ C then 1 else 0
  continuous_toFun := by
    classical
    refine continuous_def.mpr fun U _ ↦ ?_
    by_cases h1 : (1 : 𝕜) ∈ U <;> by_cases h0 : (0 : 𝕜) ∈ U
    · have heq : (fun x ↦ if x ∈ C then (1 : 𝕜) else 0) ⁻¹' U = univ := by
        ext x; by_cases hx : x ∈ C <;> simp [hx, h1, h0]
      rw [heq]; exact isOpen_univ
    · have heq : (fun x ↦ if x ∈ C then (1 : 𝕜) else 0) ⁻¹' U = C := by
        ext x; by_cases hx : x ∈ C <;> simp [hx, h1, h0]
      rw [heq]; exact hC.isOpen
    · have heq : (fun x ↦ if x ∈ C then (1 : 𝕜) else 0) ⁻¹' U = Cᶜ := by
        ext x; by_cases hx : x ∈ C <;> simp [hx, h1, h0]
      rw [heq]; exact hC.compl.isOpen
    · have heq : (fun x ↦ if x ∈ C then (1 : 𝕜) else 0) ⁻¹' U = ∅ := by
        ext x; by_cases hx : x ∈ C <;> simp [hx, h1, h0]
      rw [heq]; exact isOpen_empty

private lemma clopenInd_of_mem {α : Type*} [TopologicalSpace α] {𝕜 : Type*} [Semiring 𝕜]
    [TopologicalSpace 𝕜] {C : Set α} (hC : IsClopen C) {x : α} (hx : x ∈ C) :
    clopenInd 𝕜 C hC x = 1 := by
  classical change (if x ∈ C then (1 : 𝕜) else 0) = 1; simp [hx]

private lemma clopenInd_of_notMem {α : Type*} [TopologicalSpace α] {𝕜 : Type*} [Semiring 𝕜]
    [TopologicalSpace 𝕜] {C : Set α} (hC : IsClopen C) {x : α} (hx : x ∉ C) :
    clopenInd 𝕜 C hC x = 0 := by
  classical change (if x ∈ C then (1 : 𝕜) else 0) = 0; simp [hx]

private lemma clopenInd_add_compl {α : Type*} [TopologicalSpace α] (𝕜 : Type*) [Semiring 𝕜]
    [TopologicalSpace 𝕜] [ContinuousAdd 𝕜] (C : Set α) (hC : IsClopen C) :
    clopenInd 𝕜 C hC + clopenInd 𝕜 Cᶜ hC.compl = 1 := by
  ext x
  change clopenInd 𝕜 C hC x + clopenInd 𝕜 Cᶜ hC.compl x = 1
  by_cases hx : x ∈ C
  · rw [clopenInd_of_mem hC hx, clopenInd_of_notMem hC.compl (not_notMem.mpr hx), add_zero]
  · rw [clopenInd_of_notMem hC hx, clopenInd_of_mem hC.compl hx, zero_add]

/-- Every continuous scalar function on `StoneSpectrum B` can be uniformly approximated within any
`ε > 0` by a finite linear combination of basic clopen indicators. -/
private lemma exists_clopen_step_approx_stoneSpectrum {𝕜 : Type u} [RCLike 𝕜]
    {B : Type*} [BooleanAlgebra B] (f : C(StoneSpectrum B, 𝕜)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → 𝕜) (d : Fin n → B),
      ‖f - ∑ k : Fin n, c k • clopenInd 𝕜 (StoneSpectrum.basicSet (d k))
        (StoneSpectrum.isClopen_basicSet (d k))‖ ≤ ε := by
  classical
  have hcover : ∀ ω : StoneSpectrum B, ∃ a : B, ω ∈ StoneSpectrum.basicSet a ∧
      StoneSpectrum.basicSet a ⊆ {ω' | ‖f ω' - f ω‖ < ε} := fun ω ↦ by
    obtain ⟨_, ⟨a, rfl⟩, hωa, hasub⟩ :=
      StoneSpectrum.isTopologicalBasis_range_basicSet.exists_subset_of_mem_open
        (by simp [hε] : ω ∈ {ω' : StoneSpectrum B | ‖f ω' - f ω‖ < ε})
        (isOpen_lt (f.continuous.sub continuous_const).norm continuous_const)
    exact ⟨a, hωa, hasub⟩
  choose a ha_mem ha_sub using hcover
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun ω : StoneSpectrum B ↦ StoneSpectrum.basicSet (a ω))
    (fun ω ↦ StoneSpectrum.isOpen_basicSet (a ω)) (fun ω _ ↦ mem_iUnion.mpr ⟨ω, ha_mem ω⟩)
  let e : Fin t.card ≃ t := t.equivFin.symm
  let b : Fin t.card → B := fun k ↦ a (e k).val
  let c : Fin t.card → 𝕜 := fun k ↦ f (e k).val
  let d : Fin t.card → B := fun k ↦ b k \ (Finset.univ.filter (· < k)).sup b
  let g : C(StoneSpectrum B, 𝕜) := ∑ k : Fin t.card,
    c k • clopenInd 𝕜 (StoneSpectrum.basicSet (d k)) (StoneSpectrum.isClopen_basicSet (d k))
  refine ⟨t.card, c, d, (ContinuousMap.norm_le (f - g) hε.le).2 fun ω' ↦ ?_⟩
  obtain ⟨ω₀, hω₀_mem, hω₀⟩ := mem_iUnion₂.mp (ht (mem_univ ω'))
  let k₁ : Fin t.card := e.symm ⟨ω₀, hω₀_mem⟩
  have hk₁ : ω' ∈ StoneSpectrum.basicSet (b k₁) := by
    change ω' ∈ StoneSpectrum.basicSet (a (e (e.symm ⟨ω₀, hω₀_mem⟩)).val)
    rwa [Equiv.apply_symm_apply]
  let S : Finset (Fin t.card) := Finset.univ.filter fun k ↦ ω' ∈ StoneSpectrum.basicSet (b k)
  have hSne : S.Nonempty := ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, hk₁⟩⟩
  let k₀ : Fin t.card := S.min' hSne
  have hk₀_mem : ω' ∈ StoneSpectrum.basicSet (b k₀) := (Finset.mem_filter.mp (S.min'_mem hSne)).2
  have hk₀_d : ω' ∈ StoneSpectrum.basicSet (d k₀) := by
    rw [StoneSpectrum.basicSet_sdiff, StoneSpectrum.basicSet_finsetSup]
    refine ⟨hk₀_mem, fun hlt ↦ ?_⟩
    obtain ⟨j, hj_flt, hj_mem⟩ := mem_iUnion₂.mp hlt
    exact not_lt_of_ge (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_mem⟩))
      (Finset.mem_filter.mp hj_flt).2
  have hne_d : ∀ k : Fin t.card, k ≠ k₀ → ω' ∉ StoneSpectrum.basicSet (d k) := fun k hk hmem ↦ by
    rw [StoneSpectrum.basicSet_sdiff, StoneSpectrum.basicSet_finsetSup] at hmem
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · exact not_lt_of_ge (S.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmem.1⟩)) hlt
    · exact hmem.2 (mem_iUnion₂.mpr
        ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hgt⟩, hk₀_mem⟩)
  have hg_val : g ω' = c k₀ := by
    simp only [g, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single k₀]
    · rw [clopenInd_of_mem _ hk₀_d, mul_one]
    · intro k _ hk; rw [clopenInd_of_notMem _ (hne_d k hk), mul_zero]
    · intro habs; exact False.elim (habs (Finset.mem_univ k₀))
  change ‖f ω' - g ω'‖ ≤ ε
  rw [hg_val]
  exact (ha_sub (e k₀).val hk₀_mem).le

end ClopenHelpers

/-! ### 3. Necessity and equivalence: Cohen–Gleason envelope argument -/

section ForwardGoodnerKelley

section EnvelopeHelpers

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

variable (𝕜 X) in
/-- Weak-$*$ closed unit ball of `StrongDual 𝕜 X` inside `WeakDual 𝕜 X`. -/
private noncomputable abbrev dualUnitBall : Set (WeakDual 𝕜 X) :=
  WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 X) 1

private instance instCompactSpaceDualUnitBall : CompactSpace (dualUnitBall 𝕜 X) :=
  isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 X) 1)

private lemma norm_dualUnitBall_eval_le (f : dualUnitBall 𝕜 X) (x : X) : ‖f.val x‖ ≤ ‖x‖ := by
  have hf : ‖WeakDual.toStrongDual f.val‖ ≤ 1 := mem_closedBall_zero_iff.mp f.property
  calc ‖f.val x‖ = ‖(WeakDual.toStrongDual f.val) x‖ := rfl
    _ ≤ ‖WeakDual.toStrongDual f.val‖ * ‖x‖ := (WeakDual.toStrongDual f.val).le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg x)
    _ = ‖x‖ := one_mul ‖x‖

private lemma bddAbove_image_norm_eval (K : Set (dualUnitBall 𝕜 X)) (x : X) :
    BddAbove ((fun f : dualUnitBall 𝕜 X ↦ ‖f.val x‖) '' K) :=
  ⟨‖x‖, by rintro _ ⟨f, -, rfl⟩; exact norm_dualUnitBall_eval_le f x⟩

variable (𝕜 X) in
/-- Closed norming subsets `K ⊆ dualUnitBall 𝕜 X` satisfying `‖x‖ ≤ sup_{f ∈ K} ‖f x‖`. -/
private def normingClosedSets : Set (Set (dualUnitBall 𝕜 X)) :=
  {K | IsClosed K ∧ ∀ x : X, ‖x‖ ≤ sSup ((fun f : dualUnitBall 𝕜 X ↦ ‖f.val x‖) '' K)}

private lemma univ_mem_normingClosedSets : univ ∈ normingClosedSets 𝕜 X := by
  refine ⟨isClosed_univ, fun x ↦ ?_⟩
  obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector'' 𝕜 x
  let f₀ : dualUnitBall 𝕜 X := ⟨StrongDual.toWeakDual g, mem_closedBall_zero_iff.mpr hg_norm⟩
  have hval : ‖f₀.val x‖ = ‖x‖ := by
    change ‖g x‖ = ‖x‖
    rw [hgx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)]
  rw [← hval]
  exact le_csSup (bddAbove_image_norm_eval univ x) ⟨f₀, mem_univ f₀, rfl⟩

section NontrivialEnvelope

variable [Nontrivial X]

private lemma nonempty_of_mem_normingClosedSets {K : Set (dualUnitBall 𝕜 X)}
    (hK : K ∈ normingClosedSets 𝕜 X) : K.Nonempty := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hle := hK.2 x
  rw [hemp, image_empty, Real.sSup_empty] at hle
  exact not_lt_of_ge hle (norm_pos_iff.mpr hx)

/-- Existence of a minimal closed norming subset `K₀ ⊆ dualUnitBall 𝕜 X` via Zorn's lemma and
Cantor's intersection theorem. -/
private lemma exists_minimal_normingClosedSet :
    ∃ K₀ : Set (dualUnitBall 𝕜 X), Minimal (· ∈ normingClosedSets 𝕜 X) K₀ := by
  refine zorn_superset (normingClosedSets 𝕜 X) fun C hC_sub hC_chain ↦ ?_
  by_cases hC_ne : C.Nonempty
  · have : Nonempty C := hC_ne.to_subtype
    refine ⟨⋂ c : C, c.val, ⟨isClosed_iInter fun c ↦ (hC_sub c.property).1, fun x ↦ ?_⟩,
      fun K hK _ hf ↦ mem_iInter.mp hf ⟨K, hK⟩⟩
    have hcont : Continuous (fun f : dualUnitBall 𝕜 X ↦ ‖f.val x‖) :=
      (WeakDual.continuous_eval continuous_subtypeVal x).norm
    let F : C → Set (dualUnitBall 𝕜 X) := fun c ↦ c.val ∩ {f | ‖x‖ ≤ ‖f.val x‖}
    have hF_closed : ∀ c : C, IsClosed (F c) := fun c ↦
      (hC_sub c.property).1.inter (isClosed_le continuous_const hcont)
    have hF_dir : Directed (· ≥ ·) F := fun c₁ c₂ ↦ by
      rcases hC_chain.total c₁.property c₂.property with h | h
      · exact ⟨c₁, le_rfl, inter_subset_inter_left _ h⟩
      · exact ⟨c₂, inter_subset_inter_left _ h, le_rfl⟩
    have hF_ne : ∀ c : C, (F c).Nonempty := fun c ↦ by
      have hc_ne : c.val.Nonempty := nonempty_of_mem_normingClosedSets (hC_sub c.property)
      obtain ⟨f₀, hf₀_mem, hf₀_max⟩ :=
        (hC_sub c.property).1.isCompact.exists_isMaxOn hc_ne hcont.continuousOn
      have hsup_le : sSup ((fun f : dualUnitBall 𝕜 X ↦ ‖f.val x‖) '' c.val) ≤ ‖f₀.val x‖ := by
        refine csSup_le (hc_ne.image _) ?_
        rintro _ ⟨f, hf, rfl⟩; exact hf₀_max hf
      exact ⟨f₀, hf₀_mem, (hC_sub c.property).2 x |>.trans hsup_le⟩
    obtain ⟨f_star, hf_star⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      F hF_dir hF_ne (fun c ↦ (hF_closed c).isCompact) hF_closed
    obtain ⟨c₀⟩ := ‹Nonempty C›
    exact ((mem_iInter.mp hf_star c₀).2).trans (le_csSup (bddAbove_image_norm_eval _ x)
      ⟨f_star, mem_iInter.mpr fun c ↦ (mem_iInter.mp hf_star c).1, rfl⟩)
  · rw [not_nonempty_iff_eq_empty] at hC_ne
    exact ⟨univ, univ_mem_normingClosedSets, by simp [hC_ne]⟩

/-- Linear isometric embedding `X →ₗᵢ[𝕜] C(GleasonCover K₀, 𝕜)` obtained by pulling weak-$*$
evaluation back along `TopologicalSpace.gleasonCoverMap K₀`. -/
private noncomputable def gleasonEvalIsometry {K₀ : Set (dualUnitBall 𝕜 X)}
    (hK₀ : K₀ ∈ normingClosedSets 𝕜 X) :
    X →ₗᵢ[𝕜] C(TopologicalSpace.GleasonCover K₀, 𝕜) :=
  have : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀.1.isCompact
  let π : TopologicalSpace.GleasonCover K₀ → K₀ := TopologicalSpace.gleasonCoverMap K₀
  have hπ_cont : Continuous π := TopologicalSpace.continuous_gleasonCoverMap
  have hK₀_ne : K₀.Nonempty := nonempty_of_mem_normingClosedSets hK₀
  { toFun := fun x ↦
      ⟨fun ω ↦ (π ω).val.val x,
        WeakDual.continuous_eval
          (continuous_subtypeVal.comp (continuous_subtypeVal.comp hπ_cont)) x⟩
    map_add' := fun x y ↦ ContinuousMap.ext fun ω ↦ map_add (π ω).val.val x y
    map_smul' := fun c x ↦ ContinuousMap.ext fun ω ↦ map_smul (π ω).val.val c x
    norm_map' := fun x ↦ by
      let φ : C(TopologicalSpace.GleasonCover K₀, 𝕜) :=
        ⟨fun ω ↦ (π ω).val.val x,
          WeakDual.continuous_eval
            (continuous_subtypeVal.comp (continuous_subtypeVal.comp hπ_cont)) x⟩
      change ‖φ‖ = ‖x‖
      refine le_antisymm
        ((ContinuousMap.norm_le φ (norm_nonneg x)).2 fun ω ↦ norm_dualUnitBall_eval_le
            (π ω).val x) ?_
      refine (hK₀.2 x).trans (csSup_le (hK₀_ne.image _) ?_)
      rintro _ ⟨f, hfK₀, rfl⟩
      obtain ⟨ω, hω⟩ := (TopologicalSpace.surjective_gleasonCoverMap (X := K₀)) ⟨f, hfK₀⟩
      have heval : ‖f.val x‖ = ‖φ ω‖ := by
        change ‖f.val x‖ = ‖(TopologicalSpace.gleasonCoverMap K₀ ω).val.val x‖; rw [hω]
      change ‖f.val x‖ ≤ ‖φ‖
      rw [heval]
      exact ContinuousMap.norm_coe_le_norm φ ω }

/-- Minimality of `GleasonCover K₀`: on any proper closed subset `F ⊂ GleasonCover K₀`, there exist
`x₀ : X` of norm `1` and `c ∈ [0, 1)` bounding `‖gleasonEvalIsometry hK₀ x₀ ω‖` on `F`. -/
private lemma exists_norm_eq_one_lt_one_of_isClosed_ne_univ
    {K₀ : Set (dualUnitBall 𝕜 X)} (hK₀_min : Minimal (· ∈ normingClosedSets 𝕜 X) K₀)
    {F : Set (TopologicalSpace.GleasonCover K₀)} (hF : IsClosed F) (hF_ne : F ≠ univ) :
    ∃ (x₀ : X) (c : ℝ), ‖x₀‖ = 1 ∧ 0 ≤ c ∧ c < 1 ∧
      ∀ ω ∈ F, ‖gleasonEvalIsometry hK₀_min.prop x₀ ω‖ ≤ c := by
  have : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀_min.prop.1.isCompact
  let Ψ := gleasonEvalIsometry hK₀_min.prop
  let π := TopologicalSpace.gleasonCoverMap K₀
  by_cases hF_emp : F = ∅
  · obtain ⟨y, hy⟩ := exists_ne (0 : X)
    exact ⟨(‖y‖⁻¹ : 𝕜) • y, 0, norm_inv_norm_smul hy, le_rfl, zero_lt_one, by simp [hF_emp]⟩
  · have hF_nonempty : F.Nonempty := ne_empty_iff_nonempty.mp hF_emp
    by_contra hnot
    push Not at hnot
    have hnorm_on_F : ∀ x : X, ∃ ω ∈ F, ‖x‖ ≤ ‖Ψ x ω‖ := fun x ↦ by
      by_cases hx : x = 0
      · obtain ⟨ω₀, hω₀⟩ := hF_nonempty; exact ⟨ω₀, hω₀, by simp [hx]⟩
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        let x₀ : X := (‖x‖⁻¹ : 𝕜) • x
        obtain ⟨ω_m, hω_m, hmax⟩ :=
          hF.isCompact.exists_isMaxOn hF_nonempty (Ψ x₀).continuous.norm.continuousOn
        by_cases hlt : ‖Ψ x₀ ω_m‖ < 1
        · obtain ⟨ω', hω'F, hgt⟩ :=
            hnot x₀ ‖Ψ x₀ ω_m‖ (norm_inv_norm_smul hx) (norm_nonneg _) hlt
          exact False.elim (not_lt_of_ge (hmax hω'F) hgt)
        · refine ⟨ω_m, hω_m, ?_⟩
          have hscale : ‖Ψ x ω_m‖ = ‖x‖ * ‖Ψ x₀ ω_m‖ := by
            conv_lhs => rw [← smul_inv_norm_smul (𝕜 := 𝕜) hx, map_smul]
            rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, RCLike.norm_ofReal,
              abs_of_pos hx_pos]
          rw [hscale]
          exact le_mul_of_one_le_right hx_pos.le (not_lt.mp hlt)
    let K₁ : Set (dualUnitBall 𝕜 X) := Subtype.val '' (π '' F)
    have hK₁_closed : IsClosed K₁ :=
      ((hF.isCompact.image TopologicalSpace.continuous_gleasonCoverMap).image
        continuous_subtypeVal).isClosed
    have hK₁_mem : K₁ ∈ normingClosedSets 𝕜 X := by
      refine ⟨hK₁_closed, fun x ↦ ?_⟩
      obtain ⟨ω, hωF, hle⟩ := hnorm_on_F x
      exact hle.trans (le_csSup (bddAbove_image_norm_eval K₁ x)
        ⟨(π ω).val, ⟨π ω, ⟨ω, hωF, rfl⟩, rfl⟩, rfl⟩)
    have hK₁_eq : K₁ = K₀ := hK₀_min.eq_of_subset hK₁_mem (Subtype.coe_image_subset K₀ (π '' F))
    have hπF_univ : π '' F = univ :=
      Subtype.val_injective.image_injective (hK₁_eq.trans (Subtype.coe_image_univ K₀).symm)
    exact hF_ne
      (TopologicalSpace.isIrreducibleMap_gleasonCoverMap.eq_univ_of_isClosed_of_image_eq_univ
        hF hπF_univ)

/-- **Key support preservation lemma.** A contractive projection `Q` on `C(GleasonCover K₀, 𝕜)`
fixing the range of `gleasonEvalIsometry` preserves vanishing outside any clopen set `C`. -/
private lemma clopen_support_projection
    {K₀ : Set (dualUnitBall 𝕜 X)} (hK₀_min : Minimal (· ∈ normingClosedSets 𝕜 X) K₀)
    (Q : C(TopologicalSpace.GleasonCover K₀, 𝕜) →L[𝕜] C(TopologicalSpace.GleasonCover K₀, 𝕜))
    (hQ_norm : ‖Q‖ ≤ 1)
    (hQ_fix : ∀ x : X,
      Q (gleasonEvalIsometry hK₀_min.prop x) = gleasonEvalIsometry hK₀_min.prop x)
    {C : Set (TopologicalSpace.GleasonCover K₀)} (hC : IsClopen C)
    (g : C(TopologicalSpace.GleasonCover K₀, 𝕜)) (hg_supp : ∀ ω ∉ C, g ω = 0)
    (ω₀ : TopologicalSpace.GleasonCover K₀) (hω₀ : ω₀ ∉ C) :
    Q g ω₀ = 0 := by
  have : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀_min.prop.1.isCompact
  let Ω := TopologicalSpace.GleasonCover K₀
  let Ψ := gleasonEvalIsometry hK₀_min.prop
  have : Nonempty K₀ := (nonempty_of_mem_normingClosedSets hK₀_min.prop).to_subtype
  have : Nonempty Ω :=
    ⟨(TopologicalSpace.surjective_gleasonCoverMap (Classical.arbitrary K₀)).choose⟩
  suffices h_unit : ∀ g₀ : C(Ω, 𝕜), ‖g₀‖ ≤ 1 → (∀ ω ∉ C, g₀ ω = 0) → ∀ ω ∉ C, Q g₀ ω = 0 by
    by_cases hg0 : g = 0
    · simp [hg0]
    · let g₀ : C(Ω, 𝕜) := (‖g‖⁻¹ : 𝕜) • g
      have hval := h_unit g₀ (norm_inv_norm_smul hg0).le
        (fun ω hω ↦ by simp [g₀, hg_supp ω hω]) ω₀ hω₀
      rw [← smul_inv_norm_smul (𝕜 := 𝕜) hg0, map_smul, FunLike.coe_smul, Pi.smul_apply,
        hval, smul_zero]
  intro g₀ hg₀_norm hg₀_supp ω₁ hω₁
  by_contra hne0
  let δ : ℝ := ‖Q g₀ ω₁‖
  have hδ : 0 < δ := norm_pos_iff.mpr hne0
  obtain ⟨_, ⟨V, rfl⟩, hω₁_V, hV_sub⟩ :=
    StoneSpectrum.isTopologicalBasis_range_basicSet.exists_subset_of_mem_open
      (⟨hω₁, half_lt_self hδ⟩ : ω₁ ∈ Cᶜ ∩ {ω | δ / 2 < ‖Q g₀ ω‖})
      (hC.compl.isOpen.inter (isOpen_lt continuous_const (Q g₀).continuous.norm))
  let W : Set Ω := StoneSpectrum.basicSet V
  have hW_clopen : IsClopen W := StoneSpectrum.isClopen_basicSet V
  obtain ⟨x₀, c, hx₀_norm, _, hc_lt, hx₀_bound⟩ := exists_norm_eq_one_lt_one_of_isClosed_ne_univ
    hK₀_min hW_clopen.compl.isClosed (compl_ne_univ.mpr ⟨ω₁, hω₁_V⟩)
  obtain ⟨ω_star, -, hω_star_max⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty (Ψ x₀).continuous.norm.continuousOn
  have hΨ_norm : ‖Ψ x₀‖ = 1 := (Ψ.norm_map x₀).trans hx₀_norm
  have hΨ_star : ‖Ψ x₀ ω_star‖ = 1 := by
    refine le_antisymm ((ContinuousMap.norm_coe_le_norm (Ψ x₀) ω_star).trans_eq hΨ_norm) ?_
    rw [← hΨ_norm]
    exact (ContinuousMap.norm_le (Ψ x₀) (norm_nonneg (Ψ x₀ ω_star))).2 fun ω ↦
      hω_star_max (mem_univ ω)
  have hω_star_W : ω_star ∈ W := by
    by_contra hnotW
    exact not_lt_of_ge (hx₀_bound ω_star hnotW) (hΨ_star.symm ▸ hc_lt)
  have hQ_star_ge : δ / 2 ≤ ‖Q g₀ ω_star‖ := (hV_sub hω_star_W).2.le
  have hQ_star_ne : Q g₀ ω_star ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt ((half_pos hδ).trans_le hQ_star_ge))
  let a : 𝕜 := Ψ x₀ ω_star
  let b : 𝕜 := Q g₀ ω_star
  let ζ : 𝕜 := a * conjPhase b
  have hζ_norm : ‖ζ‖ = 1 := by rw [norm_mul, hΨ_star, norm_conjPhase hQ_star_ne, one_mul]
  let r : ℝ := 1 - c
  have hr_pos : 0 < r := sub_pos.mpr hc_lt
  let h : C(Ω, 𝕜) := Ψ x₀ + ((r : 𝕜) * ζ) • g₀
  have hh_norm : ‖h‖ ≤ 1 := by
    refine (ContinuousMap.norm_le h zero_le_one).2 fun ω ↦ ?_
    change ‖Ψ x₀ ω + ((r : 𝕜) * ζ) * g₀ ω‖ ≤ 1
    by_cases hωC : ω ∈ C
    · calc ‖Ψ x₀ ω + ((r : 𝕜) * ζ) * g₀ ω‖
          ≤ ‖Ψ x₀ ω‖ + ‖((r : 𝕜) * ζ) * g₀ ω‖ := norm_add_le _ _
        _ ≤ c + r := by
            refine add_le_add (hx₀_bound ω fun hωW ↦ (hV_sub hωW).1 hωC) ?_
            rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hr_pos, hζ_norm, mul_one]
            exact mul_le_of_le_one_right hr_pos.le
              ((ContinuousMap.norm_coe_le_norm g₀ ω).trans hg₀_norm)
        _ = 1 := by simp [r]
    · rw [hg₀_supp ω hωC, mul_zero, add_zero]
      exact (ContinuousMap.norm_coe_le_norm (Ψ x₀) ω).trans_eq hΨ_norm
  have hQh_le : ‖Q h ω_star‖ ≤ 1 :=
    (ContinuousMap.norm_coe_le_norm (Q h) ω_star).trans
      ((Q.le_opNorm h).trans ((mul_le_mul hQ_norm hh_norm (norm_nonneg h) zero_le_one).trans_eq
        (one_mul 1)))
  have hQh_eval : Q h ω_star = ((1 + r * ‖b‖ : ℝ) : 𝕜) * a := by
    have hQh_map : Q h = Ψ x₀ + ((r : 𝕜) * ζ) • Q g₀ := by rw [map_add, hQ_fix x₀, map_smul]
    have hζb : ζ * b = (‖b‖ : 𝕜) * a := by
      calc ζ * b = a * (conjPhase b * b) := mul_assoc a (conjPhase b) b
        _ = (‖b‖ : 𝕜) * a := by rw [conjPhase_mul_self hQ_star_ne, mul_comm]
    change (Q h) ω_star = ((1 + r * ‖b‖ : ℝ) : 𝕜) * a
    rw [hQh_map]
    change a + ((r : 𝕜) * ζ) * b = ((1 + r * ‖b‖ : ℝ) : 𝕜) * a
    rw [mul_assoc (r : 𝕜) ζ b, hζb, RCLike.ofReal_add, RCLike.ofReal_one, RCLike.ofReal_mul]
    ring
  have hpos_sum : 0 ≤ 1 + r * ‖b‖ := add_nonneg zero_le_one (mul_nonneg hr_pos.le (norm_nonneg b))
  have hQh_gt : 1 < ‖Q h ω_star‖ := by
    rw [hQh_eval, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hpos_sum, hΨ_star, mul_one]
    linarith [mul_pos hr_pos (half_pos hδ), mul_le_mul_of_nonneg_left hQ_star_ge hr_pos.le]
  exact not_lt_of_ge hQh_le hQh_gt

end NontrivialEnvelope

/-- Any operator `Q : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜)` preserving vanishing outside clopen sets commutes with
multiplication by clopen indicators and therefore satisfies `Q f = f * Q 1` on `StoneSpectrum B`. -/
private lemma eq_mul_map_one_of_clopen_support {B : Type*} [BooleanAlgebra B]
    (Q : C(StoneSpectrum B, 𝕜) →L[𝕜] C(StoneSpectrum B, 𝕜))
    (hsupp : ∀ {C : Set (StoneSpectrum B)}, IsClopen C →
      ∀ g : C(StoneSpectrum B, 𝕜), (∀ ω ∉ C, g ω = 0) → ∀ ω ∉ C, Q g ω = 0)
    (f : C(StoneSpectrum B, 𝕜)) :
    Q f = f * Q 1 := by
  have hclopen_one : ∀ {C : Set (StoneSpectrum B)} (hC : IsClopen C),
      Q (clopenInd 𝕜 C hC) = clopenInd 𝕜 C hC * Q 1 := fun {C} hC ↦ by
    have hQ1 : Q 1 = Q (clopenInd 𝕜 C hC) + Q (clopenInd 𝕜 Cᶜ hC.compl) := by
      rw [← clopenInd_add_compl 𝕜 C hC, map_add]
    have hvan₁ : ∀ ω ∉ C, Q (clopenInd 𝕜 C hC) ω = 0 :=
      hsupp hC (clopenInd 𝕜 C hC) fun ω hω ↦ clopenInd_of_notMem hC hω
    have hvan₂ : ∀ ω ∈ C, Q (clopenInd 𝕜 Cᶜ hC.compl) ω = 0 := fun ω hω ↦
      hsupp hC.compl (clopenInd 𝕜 Cᶜ hC.compl)
        (fun ω' hω' ↦ clopenInd_of_notMem hC.compl hω') ω (not_notMem.mpr hω)
    ext ω
    change Q (clopenInd 𝕜 C hC) ω = clopenInd 𝕜 C hC ω * Q 1 ω
    by_cases hω : ω ∈ C
    · rw [clopenInd_of_mem hC hω, one_mul, hQ1]
      change Q (clopenInd 𝕜 C hC) ω = Q (clopenInd 𝕜 C hC) ω + Q (clopenInd 𝕜 Cᶜ hC.compl) ω
      rw [hvan₂ ω hω, add_zero]
    · rw [clopenInd_of_notMem hC hω, zero_mul, hvan₁ ω hω]
  suffices hzero : ‖Q f - f * Q 1‖ ≤ 0 from sub_eq_zero.mp (norm_le_zero_iff.mp hzero)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let M : ℝ := ‖Q‖ + ‖Q 1‖ + 1
  have hM_pos : 0 < M := by linarith [norm_nonneg Q, norm_nonneg (Q 1)]
  obtain ⟨n, c, d, happrox⟩ := exists_clopen_step_approx_stoneSpectrum f (div_pos hε hM_pos)
  let g : C(StoneSpectrum B, 𝕜) := ∑ k : Fin n,
    c k • clopenInd 𝕜 (StoneSpectrum.basicSet (d k)) (StoneSpectrum.isClopen_basicSet (d k))
  have hQg : Q g = g * Q 1 := by
    simp only [g, map_sum, map_smul, hclopen_one, Finset.sum_mul, smul_mul_assoc]
  have hdiff : Q f - f * Q 1 = Q (f - g) - (f - g) * Q 1 := by rw [map_sub, hQg, sub_mul]; abel
  calc ‖Q f - f * Q 1‖ = ‖Q (f - g) - (f - g) * Q 1‖ := by rw [hdiff]
    _ ≤ ‖Q (f - g)‖ + ‖(f - g) * Q 1‖ := norm_sub_le _ _
    _ ≤ ‖Q‖ * ‖f - g‖ + ‖f - g‖ * ‖Q 1‖ :=
        add_le_add (Q.le_opNorm (f - g)) (norm_mul_le (f - g) (Q 1))
    _ = (‖Q‖ + ‖Q 1‖) * ‖f - g‖ := by ring
    _ ≤ M * (ε / M) :=
        mul_le_mul (by linarith : ‖Q‖ + ‖Q 1‖ ≤ M) happrox (norm_nonneg _) hM_pos.le
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

end EnvelopeHelpers

/-- **Forward direction of the Goodner–Kelley–Hasumi theorem.** Every `1`-injective Banach space
`X` (`PaperLib.NormedSpace.IsLambdaInjective 𝕜 1 X`) over `[RCLike 𝕜]` is linearly isometrically
isomorphic to `C(K, 𝕜)` for some compact Hausdorff extremally disconnected topological space
`K : Type (max u v)`. -/
theorem exists_extremallyDisconnected_linearIsometryEquiv_of_isLambdaInjective_one
    {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (hX : IsLambdaInjective 𝕜 1 X) :
    ∃ (K : Type (max u v)) (_ : TopologicalSpace K) (_ : CompactSpace K)
      (_ : T2Space K) (_ : ExtremallyDisconnected K),
      Nonempty (X ≃ₗᵢ[𝕜] C(K, 𝕜)) := by
  by_cases hnt : Nontrivial X
  · obtain ⟨K₀, hK₀_min⟩ := exists_minimal_normingClosedSet (𝕜 := 𝕜) (X := X)
    have : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀_min.prop.1.isCompact
    let Ω : Type (max u v) := TopologicalSpace.GleasonCover K₀
    let Ψ : X →ₗᵢ[𝕜] C(Ω, 𝕜) := gleasonEvalIsometry hK₀_min.prop
    obtain ⟨P, hP_ret, hP_norm⟩ :=
      hX.exists_extension_of_linearIsometry Ψ (ContinuousLinearMap.id 𝕜 X)
    have hP_le_one : ‖P‖ ≤ 1 :=
      hP_norm.trans ((mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le zero_le_one).trans_eq
        (one_mul 1))
    let Q : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜) := Ψ.toContinuousLinearMap.comp P
    have hQ_norm : ‖Q‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le Ψ.toContinuousLinearMap P).trans
        ((mul_le_mul Ψ.norm_toContinuousLinearMap_le hP_le_one (norm_nonneg P)
          zero_le_one).trans_eq (one_mul 1))
    have hQ_fix : ∀ x : X, Q (Ψ x) = Ψ x := fun x ↦ by
      change Ψ (P (Ψ x)) = Ψ x; rw [hP_ret x]; rfl
    have hQ_mul : ∀ f : C(Ω, 𝕜), Q f = f * Q 1 :=
      eq_mul_map_one_of_clopen_support Q
        (fun hC g hg ↦ clopen_support_projection hK₀_min Q hQ_norm hQ_fix hC g hg)
    have hQ_one : Q 1 = 1 := by
      by_contra hne1
      let F : Set Ω := {ω | Q 1 ω = 1}
      have hF_closed : IsClosed F := isClosed_eq (Q 1).continuous continuous_const
      have hF_ne : F ≠ univ := fun huniv ↦ hne1 <| ContinuousMap.ext fun ω ↦ by
        have hω : ω ∈ F := huniv.symm ▸ mem_univ ω
        exact hω
      obtain ⟨x₀, c, hx₀_norm, hc_nonneg, hc_lt, hx₀_bound⟩ :=
        exists_norm_eq_one_lt_one_of_isClosed_ne_univ hK₀_min hF_closed hF_ne
      have hΨ_le_c : ‖Ψ x₀‖ ≤ c := by
        refine (ContinuousMap.norm_le (Ψ x₀) hc_nonneg).2 fun ω ↦ ?_
        by_cases hω : ω ∈ F
        · exact hx₀_bound ω hω
        · have heq : Ψ x₀ ω = Ψ x₀ ω * Q 1 ω := by
            have h1 := hQ_fix x₀; rw [hQ_mul (Ψ x₀)] at h1
            exact (ContinuousMap.congr_fun h1 ω).symm
          have hsub : Ψ x₀ ω * (1 - Q 1 ω) = 0 := by rw [mul_sub, mul_one, ← heq, sub_self]
          rw [(mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr (Ne.symm hω)), norm_zero]
          exact hc_nonneg
      rw [Ψ.norm_map, hx₀_norm] at hΨ_le_c
      exact not_lt_of_ge hΨ_le_c hc_lt
    exact ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨LinearIsometryEquiv.ofSurjective Ψ fun f ↦
        ⟨P f, show Q f = f by rw [hQ_mul f, hQ_one, mul_one]⟩⟩⟩
  · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnt
    let K : Type (max u v) := PEmpty.{max u v + 1}
    have hed : ExtremallyDisconnected K := ⟨fun _ _ ↦ isOpen_discrete _⟩
    let e : X ≃ₗᵢ[𝕜] C(K, 𝕜) :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ ContinuousMap.ext fun z ↦ z.elim
        map_add' := fun _ _ ↦ (add_zero 0).symm
        map_smul' := fun c _ ↦ (smul_zero c).symm
        norm_map' := fun x ↦ by
          change ‖(0 : C(K, 𝕜))‖ = ‖x‖; rw [Subsingleton.elim x 0, norm_zero, norm_zero] }
    exact ⟨K, inferInstance, inferInstance, inferInstance, hed, ⟨e⟩⟩

/-- **The Goodner–Kelley–Hasumi theorem.** A Banach space `X : Type v` over `[RCLike 𝕜]` is
`1`-injective (`PaperLib.NormedSpace.IsLambdaInjective 𝕜 1 X`) if and only if there exists a
compact Hausdorff extremally disconnected space `K : Type (max u v)` such that `X` is linearly
isometrically isomorphic to `C(K, 𝕜)`. -/
theorem isLambdaInjective_one_iff_exists_extremallyDisconnected_continuousMap
    {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] :
    IsLambdaInjective 𝕜 1 X ↔
      ∃ (K : Type (max u v)) (_ : TopologicalSpace K) (_ : CompactSpace K)
        (_ : T2Space K) (_ : ExtremallyDisconnected K),
        Nonempty (X ≃ₗᵢ[𝕜] C(K, 𝕜)) :=
  ⟨exists_extremallyDisconnected_linearIsometryEquiv_of_isLambdaInjective_one,
    fun ⟨K, _, _, _, _, ⟨e⟩⟩ ↦
      (PaperLib.LinearIsometryEquiv.isLambdaInjective_iff_rclike e).2
        (isLambdaInjective_one_continuousMap 𝕜 K)⟩

end ForwardGoodnerKelley

/-! ### 4. Isometric copies of `ℓ_∞(ℕ, 𝕜)` in infinite-dimensional `1`-injective spaces -/

section LpInftyEmbedding

private lemma infinite_of_not_finiteDimensional_continuousMap {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hinf : ¬ FiniteDimensional 𝕜 X)
    {K : Type*} [TopologicalSpace K] [CompactSpace K] (e : X ≃ₗᵢ[𝕜] C(K, 𝕜)) :
    Infinite K := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have : Fintype K := Fintype.ofFinite K
  let φ : X →ₗ[𝕜] (K → 𝕜) :=
    { toFun := fun x k ↦ e x k
      map_add' := fun x y ↦ funext fun k ↦ by simp
      map_smul' := fun c x ↦ funext fun k ↦ by simp }
  exact hinf (FiniteDimensional.of_injective φ
    fun x y hxy ↦ e.injective (ContinuousMap.ext (congrFun hxy)))

/-- Every infinite open set in a Hausdorff space splits into a nonempty open subset and a disjoint
infinite open subset. -/
private lemma split_infinite_isOpen {K : Type*} [TopologicalSpace K] [T2Space K]
    {S : Set K} (hS_open : IsOpen S) (hS_inf : S.Infinite) :
    ∃ V W : Set K, IsOpen V ∧ V.Nonempty ∧ IsOpen W ∧ W.Infinite ∧
      V ⊆ S ∧ W ⊆ S ∧ Disjoint V W := by
  by_cases hiso : ∃ x ∈ S, IsOpen ({x} : Set K)
  · obtain ⟨x, hxS, hxOpen⟩ := hiso
    have hW_open : IsOpen (S \ {x}) := by
      rw [Set.sdiff_eq]; exact hS_open.inter isClosed_singleton.isOpen_compl
    exact ⟨{x}, S \ {x}, hxOpen, singleton_nonempty x, hW_open, hS_inf.sdiff (finite_singleton x),
      singleton_subset_iff.mpr hxS, sdiff_subset, disjoint_sdiff_self_right⟩
  · obtain ⟨x, hxS, y, hyS, hxy⟩ := hS_inf.nontrivial
    obtain ⟨O₁, O₂, hO₁, hO₂, hxO₁, hyO₂, hdisj⟩ := t2_separation hxy
    let W : Set K := S ∩ O₂
    have hW_open : IsOpen W := hS_open.inter hO₂
    have hyW : y ∈ W := ⟨hyS, hyO₂⟩
    have hW_inf : W.Infinite := fun hW_fin ↦ by
      have hy_eq : ({y} : Set K) = W ∩ (W \ {y})ᶜ := by
        ext z
        simp only [mem_singleton_iff, mem_inter_iff, mem_compl_iff, Set.mem_sdiff, not_and, not_not]
        exact ⟨fun h ↦ ⟨h ▸ hyW, fun _ ↦ h⟩, fun ⟨hzW, hz⟩ ↦ hz hzW⟩
      exact hiso ⟨y, hyS, hy_eq ▸ hW_open.inter (hW_fin.subset sdiff_subset).isClosed.isOpen_compl⟩
    exact ⟨S ∩ O₁, W, hS_open.inter hO₁, ⟨x, hxS, hxO₁⟩, hW_open, hW_inf,
      inter_subset_left, inter_subset_left, hdisj.mono inter_subset_right inter_subset_right⟩

/-- Every infinite Hausdorff topological space contains a sequence of pairwise disjoint nonempty
open subsets. -/
private lemma exists_disjoint_nonempty_isOpen_seq {K : Type*} [TopologicalSpace K] [T2Space K]
    [Infinite K] :
    ∃ U : ℕ → Set K, (∀ n, IsOpen (U n)) ∧ (∀ n, (U n).Nonempty) ∧ Pairwise (Disjoint on U) := by
  let R : ℕ → {S : Set K // IsOpen S ∧ S.Infinite} :=
    Nat.rec ⟨univ, isOpen_univ, infinite_univ⟩ fun _ S ↦
      let h := split_infinite_isOpen S.property.1 S.property.2
      ⟨h.choose_spec.choose, h.choose_spec.choose_spec.2.2.1, h.choose_spec.choose_spec.2.2.2.1⟩
  let U : ℕ → Set K := fun n ↦ (split_infinite_isOpen (R n).property.1 (R n).property.2).choose
  have hR_step : ∀ n : ℕ, IsOpen (U n) ∧ (U n).Nonempty ∧
      U n ⊆ (R n).val ∧ (R (n + 1)).val ⊆ (R n).val ∧ Disjoint (U n) (R (n + 1)).val := fun n ↦ by
    have hspec := (split_infinite_isOpen (R n).property.1 (R n).property.2).choose_spec.choose_spec
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2⟩
  have hR_anti : Antitone (fun n ↦ (R n).val) := antitone_nat_of_succ_le fun n ↦ (hR_step n).2.2.2.1
  have hdisj_lt : ∀ {m n : ℕ}, m < n → Disjoint (U m) (U n) := fun hmn ↦
    (hR_step _).2.2.2.2.mono_right ((hR_step _).2.2.1.trans (hR_anti (Nat.succ_le_of_lt hmn)))
  refine ⟨U, fun n ↦ (hR_step n).1, fun n ↦ (hR_step n).2.1, fun m n hmn ↦ ?_⟩
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact hdisj_lt hlt
  · exact False.elim (hmn rfl)
  · exact (hdisj_lt hgt).symm

/-- Every infinite extremally disconnected Hausdorff space contains a sequence of pairwise disjoint
nonempty clopen subsets. -/
private lemma exists_disjoint_nonempty_isClopen_seq {K : Type*} [TopologicalSpace K] [T2Space K]
    [ExtremallyDisconnected K] [Infinite K] :
    ∃ C : ℕ → Set K, (∀ n, IsClopen (C n)) ∧ (∀ n, (C n).Nonempty) ∧ Pairwise (Disjoint on C) := by
  obtain ⟨U, hU_open, hU_ne, hU_disj⟩ := exists_disjoint_nonempty_isOpen_seq (K := K)
  exact ⟨fun n ↦ closure (U n),
    fun n ↦ ⟨isClosed_closure, ExtremallyDisconnected.open_closure (U n) (hU_open n)⟩,
    fun n ↦ (hU_ne n).closure, fun _ _ hmn ↦
      ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen (hU_disj hmn)
        (hU_open _) (hU_open _)⟩

section ClopenSeries

variable {𝕜 : Type u} [RCLike 𝕜] {K : Type*} [TopologicalSpace K] [CompactSpace K]

private lemma norm_sum_smul_clopenInd_le {C : ℕ → Set K} (hC : ∀ n, IsClopen (C n))
    (hdisj : Pairwise (Disjoint on C)) (t : Finset ℕ) (b : ℕ → 𝕜) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ n ∈ t, ‖b n‖ ≤ M) :
    ‖∑ n ∈ t, b n • clopenInd 𝕜 (C n) (hC n)‖ ≤ M := by
  refine (ContinuousMap.norm_le _ hM).2 fun x ↦ ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  by_cases hx : ∃ n ∈ t, x ∈ C n
  · obtain ⟨n₀, hn₀_t, hx_n₀⟩ := hx
    rw [Finset.sum_eq_single n₀]
    · rw [clopenInd_of_mem (hC n₀) hx_n₀, mul_one]; exact hb n₀ hn₀_t
    · intro n _ hnn₀
      rw [clopenInd_of_notMem (hC n) (disjoint_left.mp (hdisj hnn₀.symm) hx_n₀), mul_zero]
    · intro habs; exact False.elim (habs hn₀_t)
  · push Not at hx
    rw [Finset.sum_eq_zero fun n hn ↦ by rw [clopenInd_of_notMem (hC n) (hx n hn), mul_zero],
      norm_zero]
    exact hM

private lemma summable_smul_clopenInd {C : ℕ → Set K} (hC : ∀ n, IsClopen (C n))
    (hdisj : Pairwise (Disjoint on C)) (a : C₀(ℕ, 𝕜)) :
    Summable fun n : ℕ ↦ a n • clopenInd 𝕜 (C n) (hC n) := by
  refine summable_iff_vanishing_norm.mpr fun ε hε ↦ ?_
  have hfin : {n : ℕ | ¬ ‖a n‖ < ε / 2}.Finite :=
    eventually_cofinite.mp
      (NormedAddGroup.tendsto_nhds_zero.mp a.tendsto_cofinite (ε / 2) (half_pos hε))
  refine ⟨hfin.toFinset, fun t ht ↦
    (norm_sum_smul_clopenInd_le hC hdisj t a (half_pos hε).le fun n hn ↦ ?_).trans_lt
      (half_lt_self hε)⟩
  have hnot : n ∉ hfin.toFinset := Finset.disjoint_left.mp ht hn
  rw [Set.Finite.mem_toFinset, mem_ofPred_eq, not_not] at hnot
  exact hnot.le

private lemma tsum_smul_clopenInd_eval {C : ℕ → Set K} (hC : ∀ n, IsClopen (C n))
    (hdisj : Pairwise (Disjoint on C)) {d : ℕ → K} (hd : ∀ n, d n ∈ C n) (a : C₀(ℕ, 𝕜)) (m : ℕ) :
    (∑' n : ℕ, a n • clopenInd 𝕜 (C n) (hC n)) (d m) = a m := by
  have hsum := ((summable_smul_clopenInd hC hdisj a).hasSum.mapL
    (ContinuousMap.evalCLM 𝕜 (d m))).tsum_eq
  change ContinuousMap.evalCLM 𝕜 (d m) (∑' n : ℕ, a n • clopenInd 𝕜 (C n) (hC n)) = a m
  rw [← hsum, tsum_eq_single m]
  · change a m * clopenInd 𝕜 (C m) (hC m) (d m) = a m
    rw [clopenInd_of_mem (hC m) (hd m), mul_one]
  · intro n hnm
    change a n * clopenInd 𝕜 (C n) (hC n) (d m) = 0
    rw [clopenInd_of_notMem (hC n) (disjoint_left.mp (hdisj hnm.symm) (hd m)), mul_zero]

/-- Linear isometric embedding `C₀(ℕ, 𝕜) →ₗᵢ[𝕜] C(K, 𝕜)` sending `a` to
`∑' n, a n • clopenInd 𝕜 (C n) (hC n)` along pairwise disjoint nonempty clopen sets `C n`. -/
private noncomputable def c0ClopenIsometry {C : ℕ → Set K} (hC : ∀ n, IsClopen (C n))
    (hdisj : Pairwise (Disjoint on C)) {d : ℕ → K} (hd : ∀ n, d n ∈ C n) :
    C₀(ℕ, 𝕜) →ₗᵢ[𝕜] C(K, 𝕜) where
  toFun a := ∑' n : ℕ, a n • clopenInd 𝕜 (C n) (hC n)
  map_add' a b := by
    simp only [FunLike.coe_add, Pi.add_apply, add_smul]
    exact (summable_smul_clopenInd hC hdisj a).tsum_add (summable_smul_clopenInd hC hdisj b)
  map_smul' c a := by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
    exact (summable_smul_clopenInd hC hdisj a).tsum_const_smul c
  norm_map' a := by
    let F : C(K, 𝕜) := ∑' n : ℕ, a n • clopenInd 𝕜 (C n) (hC n)
    change ‖F‖ = ‖a‖
    refine le_antisymm
      (isClosed_Iic.mem_of_tendsto (summable_smul_clopenInd hC hdisj a).hasSum.norm
        (Eventually.of_forall fun t ↦ norm_sum_smul_clopenInd_le hC hdisj t a (norm_nonneg a)
          fun n _ ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm a n)) ?_
    refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg F)).2 fun m ↦ ?_
    rw [← tsum_smul_clopenInd_eval hC hdisj hd a m]
    exact ContinuousMap.norm_coe_le_norm F (d m)

private lemma lp_extension_eval_eq_zero_of_apply_eq_zero
    (T_ext : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] C(K, 𝕜)) (hT_norm : ‖T_ext‖ ≤ 1)
    {d : ℕ → K} (hT_single : ∀ (m : ℕ) (c : 𝕜), T_ext (lp.single ∞ m c) (d m) = c)
    {z : lp (fun _ : ℕ ↦ 𝕜) ∞} {m : ℕ} (hzm : z m = 0) :
    T_ext z (d m) = 0 := by
  by_contra hw_ne
  have hz_ne : z ≠ 0 := fun h0 ↦ hw_ne (by simp [h0])
  let z₁ : lp (fun _ : ℕ ↦ 𝕜) ∞ := (‖z‖⁻¹ : 𝕜) • z
  have hz₁_norm : ‖z₁‖ = 1 := norm_inv_norm_smul hz_ne
  have hz₁_m : z₁ m = 0 := by change (‖z‖⁻¹ : 𝕜) * z m = 0; rw [hzm, mul_zero]
  let w₁ : 𝕜 := T_ext z₁ (d m)
  have hw₁_ne : w₁ ≠ 0 := by
    have hw₁_eq : w₁ = (‖z‖⁻¹ : 𝕜) * T_ext z (d m) := by simp [w₁, z₁]
    rw [hw₁_eq]
    exact mul_ne_zero (inv_ne_zero (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne))) hw_ne
  let u : lp (fun _ : ℕ ↦ 𝕜) ∞ := lp.single ∞ m 1 + conjPhase w₁ • z₁
  have hu_norm : ‖u‖ ≤ 1 := by
    refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
    change ‖(lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ m 1) n + conjPhase w₁ * z₁ n‖ ≤ 1
    rw [lp.single_apply]
    by_cases hnm : n = m
    · subst hnm; simp [hz₁_m]
    · rw [Pi.single_eq_of_ne hnm, zero_add, norm_mul, norm_conjPhase hw₁_ne, one_mul]
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero z₁ n).trans_eq hz₁_norm
  have hTu_le : ‖T_ext u (d m)‖ ≤ 1 :=
    (ContinuousMap.norm_coe_le_norm (T_ext u) (d m)).trans
      ((T_ext.le_opNorm u).trans ((mul_le_mul hT_norm hu_norm (norm_nonneg u) zero_le_one).trans_eq
        (one_mul 1)))
  have hTu_eval : T_ext u (d m) = ((1 + ‖w₁‖ : ℝ) : 𝕜) := by
    change (T_ext (lp.single ∞ m 1 + conjPhase w₁ • z₁)) (d m) = ((1 + ‖w₁‖ : ℝ) : 𝕜)
    rw [map_add, map_smul, add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, hT_single m 1, conjPhase_mul_self hw₁_ne, RCLike.ofReal_add, RCLike.ofReal_one]
  have hw₁_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr hw₁_ne
  have hTu_gt : 1 < ‖T_ext u (d m)‖ := by
    rw [hTu_eval, RCLike.norm_ofReal, abs_of_pos (by linarith : 0 < 1 + ‖w₁‖)]
    linarith
  exact not_lt_of_ge hTu_le hTu_gt

end ClopenSeries

/-- **Isometric copy of `ℓ_∞(ℕ, 𝕜)` in infinite-dimensional `1`-injective Banach spaces.** Every
infinite-dimensional `1`-injective Banach space `X`
(`PaperLib.NormedSpace.IsLambdaInjective 𝕜 1 X`) over `[RCLike 𝕜]` admits a linear isometric
embedding `lp (fun _ : ℕ ↦ 𝕜) ∞ →ₗᵢ[𝕜] X`. -/
theorem exists_linearIsometry_lp_infty_of_isLambdaInjective_one
    {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (hinf : ¬ FiniteDimensional 𝕜 X) (hX : IsLambdaInjective 𝕜 1 X) :
    Nonempty (lp (fun _ : ℕ ↦ 𝕜) ∞ →ₗᵢ[𝕜] X) := by
  obtain ⟨K, _, _, _, _, ⟨e⟩⟩ :=
    exists_extremallyDisconnected_linearIsometryEquiv_of_isLambdaInjective_one hX
  have : Infinite K := infinite_of_not_finiteDimensional_continuousMap hinf e
  obtain ⟨C, hC_clopen, hC_ne, hC_disj⟩ := exists_disjoint_nonempty_isClopen_seq (K := K)
  choose d hd using hC_ne
  let T₀ : C₀(ℕ, 𝕜) →ₗᵢ[𝕜] C(K, 𝕜) := c0ClopenIsometry hC_clopen hC_disj hd
  obtain ⟨T_ext, hT_ext, hT_norm_raw⟩ :=
    (isLambdaInjective_one_continuousMap 𝕜 K).exists_extension_of_linearIsometry
      (ZeroAtInftyContinuousMap.toLpInfty 𝕜) T₀.toContinuousLinearMap
  have hT_norm : ‖T_ext‖ ≤ 1 :=
    hT_norm_raw.trans ((mul_le_mul_of_nonneg_left T₀.norm_toContinuousLinearMap_le
      zero_le_one).trans_eq (one_mul 1))
  have hT_single : ∀ (m : ℕ) (c : 𝕜), T_ext (lp.single ∞ m c) (d m) = c := fun m c ↦ by
    have hsingle_eq :
        ZeroAtInftyContinuousMap.toLpInfty 𝕜 (ZeroAtInftyContinuousMap.single m c) =
          lp.single ∞ m c :=
      lp.ext (funext fun n ↦ by
        rw [ZeroAtInftyContinuousMap.toLpInfty_apply, ZeroAtInftyContinuousMap.coe_single,
          lp.single_apply])
    rw [← hsingle_eq, hT_ext (ZeroAtInftyContinuousMap.single m c)]
    exact (tsum_smul_clopenInd_eval hC_clopen hC_disj hd
      (ZeroAtInftyContinuousMap.single m c) m).trans
      (ZeroAtInftyContinuousMap.single_eq_same m c)
  have hT_eval : ∀ (b : lp (fun _ : ℕ ↦ 𝕜) ∞) (m : ℕ), T_ext b (d m) = b m := fun b m ↦ by
    let z : lp (fun _ : ℕ ↦ 𝕜) ∞ := b - lp.single ∞ m (b m)
    have hzm : z m = 0 := by
      change b m - (lp.single (E := fun _ : ℕ ↦ 𝕜) ∞ m (b m)) m = 0
      rw [lp.single_apply_self, sub_self]
    have hb_eq : b = lp.single ∞ m (b m) + z := by simp [z]
    conv_lhs => rw [hb_eq]
    rw [map_add, add_apply, hT_single m (b m),
      lp_extension_eval_eq_zero_of_apply_eq_zero T_ext hT_norm hT_single hzm, add_zero]
  let J : lp (fun _ : ℕ ↦ 𝕜) ∞ →ₗᵢ[𝕜] C(K, 𝕜) :=
    { T_ext.toLinearMap with
      norm_map' := fun b ↦ by
        change ‖T_ext b‖ = ‖b‖
        refine le_antisymm
          ((T_ext.le_opNorm b).trans
            ((mul_le_mul_of_nonneg_right hT_norm (norm_nonneg b)).trans_eq (one_mul ‖b‖))) ?_
        refine lp.norm_le_of_forall_le (norm_nonneg (T_ext b)) fun m ↦ ?_
        rw [← hT_eval b m]
        exact ContinuousMap.norm_coe_le_norm (T_ext b) (d m) }
  exact ⟨e.symm.toLinearIsometry.comp J⟩

end LpInftyEmbedding

end NormedSpace

end PaperLib

end
