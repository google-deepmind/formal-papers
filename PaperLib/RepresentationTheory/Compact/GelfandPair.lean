module

public import PaperLib.GroupTheory.Subgroup.Simple
public import PaperLib.RepresentationTheory.Compact.BochnerGodement.Duality
public import PaperLib.RepresentationTheory.Compact.BochnerGodement.Pontryagin
public import PaperLib.RepresentationTheory.Compact.BochnerGodement.Synthesis
public import TauCeti.RepresentationTheory.Compact.Invariants

/-!
# Compact Gelfand Pairs, Bi-Invariant Algebras, and Multiplicity-Free Criterion

Bi-invariant continuous functions, bi-invariant subgroup projection, restricted subgroup invariant
projectors, bi-invariant Fourier compression and `bochnerTerm` bi-invariance, Gelfand's
multiplicity-free criterion, and diagonal/non-abelian compact Gelfand pair witnesses.

## Main declarations

* `TauCeti.IsBiInvariant`, `TauCeti.biInvariantSubmodule`, `TauCeti.biInvariantStarSubalgebra`,
  `TauCeti.biInvariantAverage`, `TauCeti.biInvariantAverage_eq_self_iff`.
* `ContRepresentation.subgroupProjector`, `ContRepresentation.isSelfAdjoint_subgroupProjector`,
  `ContRepresentation.subgroupProjector_eq_starProjection`,
  `TauCeti.IrrepModel.fourierOp_eq_subgroupProjector_comp_of_isBiInvariant`,
  `TauCeti.isBiInvariant_bochnerTerm`, `TauCeti.eq_smul_of_compressed_finrank_le_one`.
* `TauCeti.IsCompactGelfandPair`, `TauCeti.IsIrrepSkeleton.isCompactGelfandPair_iff`,
  `TauCeti.isCompactGelfandPair_iff_forall_finrank_invariants_le_one`.
* `Subgroup.isClosed_diagonal`, `TauCeti.isCompactGelfandPair_diagonal`,
  `TauCeti.not_isCompactGelfandPair_bot_of_not_comm`,
  `TauCeti.isCompactGelfandPair_permFinThree_diagonal`,
  `TauCeti.not_isCompactGelfandPair_permFinThree_bot`.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TauCeti

/-! ### Bi-invariant functions and bi-invariant subgroup projection -/

section IsBiInvariant
variable {G E : Type*} [Group G] (K : Subgroup G)
/-- A function `f : G → E` is *`K`-bi-invariant* if `f (k₁ * g * k₂) = f g` for all `g : G` and
`k₁, k₂ : K`. -/
def IsBiInvariant (f : G → E) : Prop :=
  ∀ (g : G) (k₁ k₂ : K), f ((k₁ : G) * g * (k₂ : G)) = f g

/-- Characterization of `TauCeti.IsBiInvariant`. -/
@[simp, grind =] theorem isBiInvariant_iff {f : G → E} :
    IsBiInvariant K f ↔ ∀ (g : G) (k₁ k₂ : K), f ((k₁ : G) * g * (k₂ : G)) = f g := (Iff.rfl)

/-- Constant maps on a group are `K`-bi-invariant. -/
theorem isBiInvariant_const (v : E) : IsBiInvariant K (fun _ : G ↦ v) := fun _ _ _ ↦ rfl

/-- Every function on `G` is `⊥`-bi-invariant. -/
theorem isBiInvariant_bot (f : G → E) : IsBiInvariant (⊥ : Subgroup G) f := by
  intro g ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩; rw [Subgroup.mem_bot] at hk₁ hk₂; simp [hk₁, hk₂]

/-- Evaluation of a `K`-bi-invariant function on a double-coset translate. -/
theorem IsBiInvariant.apply {K : Subgroup G} {f : G → E} (hf : IsBiInvariant K f)
    (g : G) (k₁ k₂ : K) : f ((k₁ : G) * g * (k₂ : G)) = f g := hf g k₁ k₂

/-- Left `K`-invariance of a `K`-bi-invariant function. -/
theorem IsBiInvariant.mul_left {K : Subgroup G} {f : G → E} (hf : IsBiInvariant K f)
    (g : G) (k : K) : f ((k : G) * g) = f g := by simpa using hf g k 1

/-- Right `K`-invariance of a `K`-bi-invariant function. -/
theorem IsBiInvariant.mul_right {K : Subgroup G} {f : G → E} (hf : IsBiInvariant K f)
    (g : G) (k : K) : f (g * (k : G)) = f g := by simpa using hf g 1 k

/-- Precomposing a `K`-bi-invariant function with group inversion preserves `IsBiInvariant K`. -/
theorem IsBiInvariant.comp_inv {K : Subgroup G} {f : G → E} (hf : IsBiInvariant K f) :
    IsBiInvariant K (fun g ↦ f g⁻¹) := fun g k₁ k₂ ↦ by
  change f ((k₁ : G) * g * (k₂ : G))⁻¹ = f g⁻¹
  rw [show ((k₁ : G) * g * (k₂ : G))⁻¹ = ((k₂⁻¹ : K) : G) * g⁻¹ * ((k₁⁻¹ : K) : G) by
    simp [mul_assoc]]
  exact hf g⁻¹ k₂⁻¹ k₁⁻¹

/-- Postcomposing a `K`-bi-invariant function with any map preserves `IsBiInvariant K`. -/
theorem IsBiInvariant.comp {F : Type*} {K : Subgroup G} {f : G → E} (hf : IsBiInvariant K f)
    (φ : E → F) : IsBiInvariant K (φ ∘ f) := fun g k₁ k₂ ↦ congrArg φ (hf g k₁ k₂)

/-- The zero function on a group is `K`-bi-invariant. -/
theorem IsBiInvariant.zero [Zero E] : IsBiInvariant K (0 : G → E) := fun _ _ _ ↦ rfl

/-- Pointwise sum of two `K`-bi-invariant functions is `K`-bi-invariant. -/
theorem IsBiInvariant.add [Add E] {K : Subgroup G} {f₁ f₂ : G → E}
    (hf₁ : IsBiInvariant K f₁) (hf₂ : IsBiInvariant K f₂) : IsBiInvariant K (f₁ + f₂) :=
  fun g k₁ k₂ ↦ congrArg₂ (· + ·) (hf₁ g k₁ k₂) (hf₂ g k₁ k₂)

/-- Pointwise negation of a `K`-bi-invariant function is `K`-bi-invariant. -/
theorem IsBiInvariant.neg [Neg E] {K : Subgroup G} {f : G → E} (hf : IsBiInvariant K f) :
    IsBiInvariant K (-f) := fun g k₁ k₂ ↦ congrArg Neg.neg (hf g k₁ k₂)

/-- Pointwise difference of two `K`-bi-invariant functions is `K`-bi-invariant. -/
theorem IsBiInvariant.sub [Sub E] {K : Subgroup G} {f₁ f₂ : G → E}
    (hf₁ : IsBiInvariant K f₁) (hf₂ : IsBiInvariant K f₂) : IsBiInvariant K (f₁ - f₂) :=
  fun g k₁ k₂ ↦ congrArg₂ (· - ·) (hf₁ g k₁ k₂) (hf₂ g k₁ k₂)

/-- Pointwise scalar multiple of a `K`-bi-invariant function is `K`-bi-invariant. -/
theorem IsBiInvariant.smul {R : Type*} [SMul R E] {K : Subgroup G} {f : G → E} (c : R)
    (hf : IsBiInvariant K f) : IsBiInvariant K (c • f) :=
  fun g k₁ k₂ ↦ congrArg (c • ·) (hf g k₁ k₂)

/-- Pointwise product of two `K`-bi-invariant functions is `K`-bi-invariant. -/
theorem IsBiInvariant.mul [Mul E] {K : Subgroup G} {f₁ f₂ : G → E}
    (hf₁ : IsBiInvariant K f₁) (hf₂ : IsBiInvariant K f₂) : IsBiInvariant K (f₁ * f₂) :=
  fun g k₁ k₂ ↦ congrArg₂ (· * ·) (hf₁ g k₁ k₂) (hf₂ g k₁ k₂)

/-- Pointwise `⋆`-involution of a `K`-bi-invariant function is `K`-bi-invariant. -/
theorem IsBiInvariant.star [Star E] {K : Subgroup G} {f : G → E} (hf : IsBiInvariant K f) :
    IsBiInvariant K (star f) := fun g k₁ k₂ ↦ congrArg Star.star (hf g k₁ k₂)
end IsBiInvariant

section BiInvariantSubstructures
variable (𝕜 : Type*) {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) (E : Type*)
/-- The `𝕜`-submodule `C(K \ G / K, E) ⊆ C(G, E)` of continuous `K`-bi-invariant functions. -/
def biInvariantSubmodule [Semiring 𝕜] [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E] : Submodule 𝕜 C(G, E) where
  carrier := {f | IsBiInvariant K f}
  zero_mem' := IsBiInvariant.zero K
  add_mem' hf₁ hf₂ := hf₁.add hf₂
  smul_mem' c _ hf := hf.smul c

variable {𝕜 K E} in
/-- Membership characterization for `TauCeti.biInvariantSubmodule`. -/
@[simp, grind =] theorem mem_biInvariantSubmodule_iff [Semiring 𝕜] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E] {f : C(G, E)} :
    f ∈ biInvariantSubmodule 𝕜 K E ↔ IsBiInvariant K f := (Iff.rfl)

/-- Continuous `K`-bi-invariant functions into a commutative topological `⋆`-algebra `A` form a
pointwise `⋆`-subalgebra of `C(G, A)`. -/
def biInvariantStarSubalgebra [CommSemiring 𝕜] [StarRing 𝕜]
    {A : Type*} [CommSemiring A] [StarRing A] [TopologicalSpace A] [IsTopologicalSemiring A]
    [ContinuousStar A] [Algebra 𝕜 A] [StarModule 𝕜 A] : StarSubalgebra 𝕜 C(G, A) where
  carrier := {f | IsBiInvariant K f}
  mul_mem' hf₁ hf₂ := hf₁.mul hf₂
  one_mem' _ _ _ := rfl
  add_mem' hf₁ hf₂ := hf₁.add hf₂
  zero_mem' := IsBiInvariant.zero K
  algebraMap_mem' _ _ _ _ := rfl
  star_mem' hf := hf.star

variable {𝕜 K} in
/-- Membership characterization for `TauCeti.biInvariantStarSubalgebra`. -/
@[simp, grind =] theorem mem_biInvariantStarSubalgebra_iff [CommSemiring 𝕜] [StarRing 𝕜]
    {A : Type*} [CommSemiring A] [StarRing A] [TopologicalSpace A]
    [IsTopologicalSemiring A] [ContinuousStar A] [Algebra 𝕜 A] [StarModule 𝕜 A] {f : C(G, A)} :
    f ∈ biInvariantStarSubalgebra 𝕜 K (A := A) ↔ IsBiInvariant K f := (Iff.rfl)

/-- `biInvariantSubmodule 𝕜 K E` is closed in `C(G, E)` whenever `E` is `T2`. -/
theorem isClosed_biInvariantSubmodule [Semiring 𝕜] [TopologicalSpace E] [T2Space E]
    [AddCommMonoid E] [ContinuousAdd E] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E] :
    IsClosed (biInvariantSubmodule 𝕜 K E : Set C(G, E)) := by
  rw [show (biInvariantSubmodule 𝕜 K E : Set C(G, E)) =
      ⋂ (g : G) (k₁ : K) (k₂ : K), {f : C(G, E) | f ((k₁ : G) * g * (k₂ : G)) = f g} by
        ext f; simp [IsBiInvariant]]
  exact isClosed_iInter fun g ↦ isClosed_iInter fun k₁ ↦ isClosed_iInter fun k₂ ↦
    isClosed_eq (continuous_eval_const _) (continuous_eval_const g)
end BiInvariantSubstructures

section BiInvariantConvAndAverage
/-- Every closed subgroup of a compact space is compact in the subspace topology. -/
theorem compactSpace_of_isClosed_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {K : Subgroup G} (hK : IsClosed (K : Set G)) : CompactSpace K :=
  isCompact_iff_compactSpace.mp hK.isCompact

/-- Continuous `K`-bi-invariant functions are closed under `TauCeti.convInvolution`. -/
theorem IsBiInvariant.convInvolution {𝕜 G : Type*} [Star 𝕜] [TopologicalSpace 𝕜] [ContinuousStar 𝕜]
    [Group G] [TopologicalSpace G] [ContinuousInv G] {K : Subgroup G} {f : C(G, 𝕜)}
    (hf : IsBiInvariant K f) : IsBiInvariant K (TauCeti.convInvolution f) := fun g k₁ k₂ ↦ by
  rw [convInvolution_apply, convInvolution_apply]; exact congrArg Star.star (hf.comp_inv g k₁ k₂)

/-- Continuous `K`-bi-invariant functions are closed under `TauCeti.continuousConv`. -/
theorem IsBiInvariant.continuousConv {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {K : Subgroup G} {f₁ f₂ : C(G, 𝕜)}
    (hf₁ : IsBiInvariant K f₁) (hf₂ : IsBiInvariant K f₂) :
    IsBiInvariant K (TauCeti.continuousConv f₁ f₂) := fun x k₁ k₂ ↦ by
  rw [continuousConv_apply_eq_integral_inv_mul, continuousConv_apply_eq_integral_inv_mul,
    ← integral_mul_left_eq_self
      (fun z ↦ f₁ z * f₂ (z⁻¹ * ((k₁ : G) * x * (k₂ : G)))) (k₁ : G)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [show ((k₁ : G) * w)⁻¹ * ((k₁ : G) * x * (k₂ : G)) = (w⁻¹ * x) * (k₂ : G) by group,
    hf₁.mul_left w k₁, hf₂.mul_right (w⁻¹ * x) k₂]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
private noncomputable def leftSubgroupCurry (K : Subgroup G) (f : C(G, ℂ)) : C(G, C(K, ℂ)) :=
  ContinuousMap.curry ⟨fun p : G × K ↦ f ((p.2 : G) * p.1),
    f.continuous.comp ((continuous_subtypeVal.comp continuous_snd).mul continuous_fst)⟩

private noncomputable def rightSubgroupCurry (K : Subgroup G) (f : C(G, ℂ)) : C(G, C(K, ℂ)) :=
  ContinuousMap.curry ⟨fun p : G × K ↦ f (p.1 * (p.2 : G)),
    f.continuous.comp (continuous_fst.mul (continuous_subtypeVal.comp continuous_snd))⟩

private noncomputable def leftSubgroupCurryCLM (K : Subgroup G) [CompactSpace K] :
    C(G, ℂ) →L[ℂ] C(G, C(K, ℂ)) :=
  LinearMap.mkContinuous
    { toFun := leftSubgroupCurry K, map_add' := fun _ _ ↦ by ext; rfl,
      map_smul' := fun _ _ ↦ by ext; rfl } 1 fun f ↦ by
      rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun _ ↦
        (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun _ ↦ f.norm_coe_le_norm _

private noncomputable def rightSubgroupCurryCLM (K : Subgroup G) [CompactSpace K] :
    C(G, ℂ) →L[ℂ] C(G, C(K, ℂ)) :=
  LinearMap.mkContinuous
    { toFun := rightSubgroupCurry K, map_add' := fun _ _ ↦ by ext; rfl,
      map_smul' := fun _ _ ↦ by ext; rfl } 1 fun f ↦ by
      rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun _ ↦
        (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun _ ↦ f.norm_coe_le_norm _

private noncomputable def leftSubgroupAverage (K : Subgroup G) [CompactSpace K] :
    C(G, ℂ) →L[ℂ] C(G, ℂ) :=
  ((haarAverage K (𝕜 := ℂ) (V := ℂ)).compLeftContinuous ℂ G).comp (leftSubgroupCurryCLM K)

private noncomputable def rightSubgroupAverage (K : Subgroup G) [CompactSpace K] :
    C(G, ℂ) →L[ℂ] C(G, ℂ) :=
  ((haarAverage K (𝕜 := ℂ) (V := ℂ)).compLeftContinuous ℂ G).comp (rightSubgroupCurryCLM K)

private lemma leftSubgroupAverage_apply (K : Subgroup G) [CompactSpace K] (f : C(G, ℂ)) (g : G) :
    leftSubgroupAverage K f g = haarAverage K (𝕜 := ℂ) (leftSubgroupCurry K f g) := (rfl)

private lemma rightSubgroupAverage_apply (K : Subgroup G) [CompactSpace K] (f : C(G, ℂ)) (g : G) :
    rightSubgroupAverage K f g = haarAverage K (𝕜 := ℂ) (rightSubgroupCurry K f g) := (rfl)

/-- The *bi-invariant subgroup projection* `biInvariantAverage K : C(G, ℂ) →L[ℂ] C(G, ℂ)`,
sending `f` to `g ↦ ∫ k₁ : K, ∫ k₂ : K, f (k₁ * g * k₂) ∂haarProb K ∂haarProb K`. -/
noncomputable def biInvariantAverage (K : Subgroup G) [CompactSpace K] :
    C(G, ℂ) →L[ℂ] C(G, ℂ) :=
  (leftSubgroupAverage K).comp (rightSubgroupAverage K)

/-- Pointwise Bochner integral formula for `TauCeti.biInvariantAverage`. -/
@[simp, grind =] theorem biInvariantAverage_apply (K : Subgroup G) [CompactSpace K]
    (f : C(G, ℂ)) (g : G) : biInvariantAverage K f g =
      ∫ k₁ : K, (∫ k₂ : K, f ((k₁ : G) * g * (k₂ : G)) ∂haarProb K) ∂haarProb K := by
  change leftSubgroupAverage K (rightSubgroupAverage K f) g = _
  rw [leftSubgroupAverage_apply, haarAverage_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k₁ ↦ ?_)
  change rightSubgroupAverage K f ((k₁ : G) * g) = _
  rw [rightSubgroupAverage_apply, haarAverage_apply]; rfl

/-- `biInvariantAverage K` is contractive in the uniform norm on `C(G, ℂ)`. -/
theorem norm_biInvariantAverage_apply_le (K : Subgroup G) [CompactSpace K] (f : C(G, ℂ)) :
    ‖biInvariantAverage K f‖ ≤ ‖f‖ := by
  have h_right : ‖rightSubgroupAverage K f‖ ≤ ‖f‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun g ↦ by
      rw [rightSubgroupAverage_apply]
      exact (norm_haarAverage_apply_le K (rightSubgroupCurry K f g)).trans
        ((ContinuousMap.norm_le _ (norm_nonneg f)).2 fun _ ↦ f.norm_coe_le_norm _)
  refine (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun g ↦ ?_
  change ‖leftSubgroupAverage K (rightSubgroupAverage K f) g‖ ≤ ‖f‖
  rw [leftSubgroupAverage_apply]
  exact (norm_haarAverage_apply_le K (leftSubgroupCurry K (rightSubgroupAverage K f) g)).trans
    ((ContinuousMap.norm_le _ (norm_nonneg f)).2 fun _ ↦
      ((rightSubgroupAverage K f).norm_coe_le_norm _).trans h_right)

/-- The operator norm of `biInvariantAverage K` is at most `1`. -/
theorem norm_biInvariantAverage_le_one (K : Subgroup G) [CompactSpace K] :
    ‖biInvariantAverage K‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_biInvariantAverage_apply_le K f

/-- Bi-invariant subgroup averaging fixes constant continuous functions. -/
@[simp] theorem biInvariantAverage_const (K : Subgroup G) [CompactSpace K] (c : ℂ) :
    biInvariantAverage K (ContinuousMap.const G c) = ContinuousMap.const G c := by
  ext g; simp [biInvariantAverage_apply]

/-- `biInvariantAverage K` has operator norm `1`. -/
@[simp] theorem norm_biInvariantAverage_eq_one (K : Subgroup G) [CompactSpace K] :
    ‖biInvariantAverage K‖ = 1 := by
  refine le_antisymm (norm_biInvariantAverage_le_one K) ?_
  have hnorm : ‖ContinuousMap.const G (1 : ℂ)‖ = 1 := by
    rw [← (ContinuousMap.linearIsometryBoundedOfCompact G ℂ ℂ).norm_map]; simp
  have hratio := (biInvariantAverage K).ratio_le_opNorm (ContinuousMap.const G (1 : ℂ))
  rwa [biInvariantAverage_const, hnorm, div_one] at hratio

/-- For every `f : C(G, ℂ)`, `biInvariantAverage K f` is `K`-bi-invariant. -/
theorem isBiInvariant_biInvariantAverage (K : Subgroup G) [CompactSpace K] (f : C(G, ℂ)) :
    IsBiInvariant K (biInvariantAverage K f) := fun g u₁ u₂ ↦ by
  change leftSubgroupAverage K (rightSubgroupAverage K f) ((u₁ : G) * g * (u₂ : G)) =
    leftSubgroupAverage K (rightSubgroupAverage K f) g
  rw [leftSubgroupAverage_apply, leftSubgroupAverage_apply]
  have h_right (x : G) : rightSubgroupAverage K f (x * (u₂ : G)) = rightSubgroupAverage K f x := by
    rw [rightSubgroupAverage_apply, rightSubgroupAverage_apply,
      show rightSubgroupCurry K f (x * (u₂ : G)) =
        (rightSubgroupCurry K f x).comp (ContinuousMap.mulLeft u₂) by
          ext k₂; simp [rightSubgroupCurry, mul_assoc],
      haarAverage_comp_mulLeft]
  have hlc : leftSubgroupCurry K (rightSubgroupAverage K f) ((u₁ : G) * g * (u₂ : G)) =
      (leftSubgroupCurry K (rightSubgroupAverage K f) g).comp (ContinuousMap.mulRight u₁) := by
    ext k₁
    change rightSubgroupAverage K f ((k₁ : G) * ((u₁ : G) * g * (u₂ : G))) =
      rightSubgroupAverage K f ((((k₁ * u₁ : K) : G) * g))
    rw [show (k₁ : G) * ((u₁ : G) * g * (u₂ : G)) = (((k₁ * u₁ : K) : G) * g) * (u₂ : G) by
      simp [mul_assoc], h_right]
  rw [hlc, haarAverage_comp_mulRight]

/-- The image of any continuous function under `biInvariantAverage K` lies in
`biInvariantSubmodule ℂ K ℂ`. -/
theorem biInvariantAverage_mem_biInvariantSubmodule (K : Subgroup G) [CompactSpace K]
    (f : C(G, ℂ)) : biInvariantAverage K f ∈ biInvariantSubmodule ℂ K ℂ :=
  isBiInvariant_biInvariantAverage K f

/-- Every continuous `K`-bi-invariant function is fixed by `biInvariantAverage K`. -/
theorem IsBiInvariant.biInvariantAverage_eq {K : Subgroup G} [CompactSpace K] {f : C(G, ℂ)}
    (hf : IsBiInvariant K f) : biInvariantAverage K f = f := by
  ext g; simp [biInvariantAverage_apply, hf g]

/-- Fixed-point characterization: `biInvariantAverage K f = f` holds iff `IsBiInvariant K f`. -/
@[simp] theorem biInvariantAverage_eq_self_iff {K : Subgroup G} [CompactSpace K] {f : C(G, ℂ)} :
    biInvariantAverage K f = f ↔ IsBiInvariant K f :=
  ⟨fun h ↦ h ▸ isBiInvariant_biInvariantAverage K f, fun hf ↦ hf.biInvariantAverage_eq⟩

/-- Idempotence of `TauCeti.biInvariantAverage` on continuous functions. -/
@[simp] theorem biInvariantAverage_biInvariantAverage (K : Subgroup G) [CompactSpace K]
    (f : C(G, ℂ)) : biInvariantAverage K (biInvariantAverage K f) = biInvariantAverage K f :=
  (isBiInvariant_biInvariantAverage K f).biInvariantAverage_eq

/-- Operator idempotence `biInvariantAverage K ∘L biInvariantAverage K = biInvariantAverage K`. -/
@[simp] theorem biInvariantAverage_comp_self (K : Subgroup G) [CompactSpace K] :
    (biInvariantAverage K).comp (biInvariantAverage K) = biInvariantAverage K :=
  ContinuousLinearMap.ext (biInvariantAverage_biInvariantAverage K)

/-- `biInvariantAverage K` is a `ℂ`-linear projection onto `biInvariantSubmodule ℂ K ℂ`. -/
theorem isProj_biInvariantSubmodule_biInvariantAverage (K : Subgroup G) [CompactSpace K] :
    LinearMap.IsProj (biInvariantSubmodule ℂ K ℂ) (biInvariantAverage K).toLinearMap :=
  ⟨biInvariantAverage_mem_biInvariantSubmodule K, fun _ hf ↦ IsBiInvariant.biInvariantAverage_eq hf⟩
end BiInvariantConvAndAverage

end TauCeti

/-! ### Restricted subgroup invariant projector and Fourier compression -/

namespace ContRepresentation

open TauCeti

section SubgroupProjector
variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup V]
/-- The *restricted subgroup invariant projector* `subgroupProjector K π hπ : V →L[ℂ] V`,
sending `v` to `∫ k : K, π (k : G) v ∂haarProb K`. -/
noncomputable def subgroupProjector (K : Subgroup G) [CompactSpace K]
    [NormedSpace ℂ V] [NormedSpace ℝ V] [SMulCommClass ℝ ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) : V →L[ℂ] V :=
  haarAverageMap (π.restrict K.subtype) (hπ.comp continuous_subtypeVal)

/-- Definitional unfolding of `ContRepresentation.subgroupProjector`. -/
theorem subgroupProjector_def (K : Subgroup G) [CompactSpace K]
    [NormedSpace ℂ V] [NormedSpace ℝ V] [SMulCommClass ℝ ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) :
    subgroupProjector K π hπ =
      haarAverageMap (π.restrict K.subtype) (hπ.comp continuous_subtypeVal) := by
  rw [subgroupProjector]

/-- Pointwise Bochner integral formula for `ContRepresentation.subgroupProjector`. -/
theorem subgroupProjector_apply (K : Subgroup G) [CompactSpace K]
    [NormedSpace ℂ V] [NormedSpace ℝ V] [SMulCommClass ℝ ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) (v : V) :
    subgroupProjector K π hπ v = ∫ k : K, π (k : G) v ∂haarProb K :=
  haarAverageMap_apply (π.restrict K.subtype) (hπ.comp continuous_subtypeVal) v

/-- Right absorption of `π k` by `subgroupProjector K π hπ` for `k : K`. -/
@[simp] theorem subgroupProjector_comp (K : Subgroup G) [CompactSpace K]
    [NormedSpace ℂ V] [NormedSpace ℝ V] [SMulCommClass ℝ ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) (k : K) :
    (subgroupProjector K π hπ).comp (π (k : G)) = subgroupProjector K π hπ :=
  haarAverageMap_comp (π.restrict K.subtype) (hπ.comp continuous_subtypeVal) k

/-- Left absorption of `π k` by `subgroupProjector K π hπ` for `k : K`. -/
@[simp] theorem comp_subgroupProjector (K : Subgroup G) [CompactSpace K]
    [NormedSpace ℂ V] [NormedSpace ℝ V] [SMulCommClass ℝ ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) (k : K) :
    (π (k : G)).comp (subgroupProjector K π hπ) = subgroupProjector K π hπ :=
  comp_haarAverageMap (π.restrict K.subtype) (hπ.comp continuous_subtypeVal) k

/-- Operator idempotence of `ContRepresentation.subgroupProjector`. -/
@[simp] theorem subgroupProjector_comp_self (K : Subgroup G) [CompactSpace K]
    [NormedSpace ℂ V] [NormedSpace ℝ V] [SMulCommClass ℝ ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) :
    (subgroupProjector K π hπ).comp (subgroupProjector K π hπ) = subgroupProjector K π hπ :=
  haarAverageMap_comp_self (π.restrict K.subtype) (hπ.comp continuous_subtypeVal)

/-- Every vector in the image of `subgroupProjector K π hπ` is `K`-invariant. -/
theorem subgroupProjector_mem_invariants (K : Subgroup G) [CompactSpace K]
    [NormedSpace ℂ V] [NormedSpace ℝ V] [SMulCommClass ℝ ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) (v : V) :
    subgroupProjector K π hπ v ∈ (π.restrict K.subtype).invariants :=
  haarAverageMap_invariant (π.restrict K.subtype) (hπ.comp continuous_subtypeVal) v

/-- Every `K`-invariant vector is fixed by `subgroupProjector K π hπ`. -/
@[simp] theorem subgroupProjector_eq_self_of_mem (K : Subgroup G) [CompactSpace K]
    [NormedSpace ℂ V] [NormedSpace ℝ V] [SMulCommClass ℝ ℂ V] [CompleteSpace V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) {v : V}
    (hv : v ∈ (π.restrict K.subtype).invariants) :
    subgroupProjector K π hπ v = v :=
  haarAverageMap_id (π.restrict K.subtype) (hπ.comp continuous_subtypeVal) hv

/-- `subgroupProjector K π hπ` is a linear projection onto `(π.restrict K.subtype).invariants`. -/
theorem isProj_subgroupProjector (K : Subgroup G) [CompactSpace K]
    [NormedSpace ℂ V] [NormedSpace ℝ V] [SMulCommClass ℝ ℂ V] [CompleteSpace V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) :
    LinearMap.IsProj (π.restrict K.subtype).invariants (subgroupProjector K π hπ).toLinearMap :=
  isProj_haarAverageMap (π.restrict K.subtype) (hπ.comp continuous_subtypeVal)

/-- The range of `subgroupProjector K π hπ` equals `(π.restrict K.subtype).invariants`. -/
@[simp] theorem range_subgroupProjector (K : Subgroup G) [CompactSpace K]
    [NormedSpace ℂ V] [NormedSpace ℝ V] [SMulCommClass ℝ ℂ V] [CompleteSpace V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) :
    LinearMap.range (subgroupProjector K π hπ).toLinearMap =
      (π.restrict K.subtype).invariants :=
  range_haarAverageMap (π.restrict K.subtype) (hπ.comp continuous_subtypeVal)

/-- For a unitary continuous representation `π`, `subgroupProjector K π hπ` is self-adjoint. -/
theorem isSelfAdjoint_subgroupProjector (K : Subgroup G) [CompactSpace K]
    [InnerProductSpace ℂ V] [NormedSpace ℝ V] [SMulCommClass ℝ ℂ V] [CompleteSpace V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) (hu : π.IsUnitary) :
    IsSelfAdjoint (subgroupProjector K π hπ) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, subgroupProjector_apply, subgroupProjector_apply]
  let φx : C(K, V) := ⟨fun k ↦ π (k : G) x,
    (ContinuousLinearMap.apply ℂ V x).continuous.comp (hπ.comp continuous_subtypeVal)⟩
  let φy : C(K, V) := ⟨fun k ↦ π (k : G) y,
    (ContinuousLinearMap.apply ℂ V y).continuous.comp (hπ.comp continuous_subtypeVal)⟩
  change ⟪∫ k : K, φx k ∂haarProb K, y⟫_ℂ = ⟪x, ∫ k : K, φy k ∂haarProb K⟫_ℂ
  have h_in1 : ⟪∫ k : K, φx k ∂haarProb K, y⟫_ℂ = ∫ k : K, ⟪φx k, y⟫_ℂ ∂haarProb K := by
    rw [← inner_conj_symm, ← integral_inner (integrable_continuousMap K φx) y, ← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun k ↦ inner_conj_symm _ _)
  have h_in2 : ⟪x, ∫ k : K, φy k ∂haarProb K⟫_ℂ = ∫ k : K, ⟪x, φy k⟫_ℂ ∂haarProb K :=
    (integral_inner (integrable_continuousMap K φy) x).symm
  rw [h_in1, h_in2, ← integral_inv_eq_self (fun k : K ↦ ⟪φx k, y⟫_ℂ) (haarProb K)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  change ⟪π ((k⁻¹ : K) : G) x, y⟫_ℂ = ⟪x, π (k : G) y⟫_ℂ
  rw [Subgroup.coe_inv, hu.inner_map_left, inv_inv]

/-- For a unitary continuous representation `π`, `subgroupProjector K π hπ` coincides with the
orthogonal projection `(π.restrict K.subtype).invariants.starProjection`. -/
theorem subgroupProjector_eq_starProjection (K : Subgroup G) [CompactSpace K]
    [InnerProductSpace ℂ V] [NormedSpace ℝ V] [SMulCommClass ℝ ℂ V] [CompleteSpace V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) (hu : π.IsUnitary)
    [(π.restrict K.subtype).invariants.HasOrthogonalProjection] :
    subgroupProjector K π hπ = (π.restrict K.subtype).invariants.starProjection := by
  ext v; symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (subgroupProjector_mem_invariants K π hπ v) fun w hw ↦ ?_
  rw [inner_sub_left]
  have hsa : (subgroupProjector K π hπ).adjoint = subgroupProjector K π hπ := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (isSelfAdjoint_subgroupProjector K π hπ hu).star_eq
  rw [← ContinuousLinearMap.adjoint_inner_right, hsa,
    subgroupProjector_eq_self_of_mem K π hπ hw, sub_self]
end SubgroupProjector

end ContRepresentation

namespace TauCeti

section BiInvariantFourier
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Left absorption of `m.rep k` by `m.fourierOp f` for `K`-bi-invariant `f : C(G, ℂ)`. -/
theorem IrrepModel.rep_comp_fourierOp_of_isBiInvariant {K : Subgroup G} (m : IrrepModel ℂ G)
    {f : C(G, ℂ)} (hf : IsBiInvariant K f) (k : K) :
    (m.rep (k : G)).comp (m.fourierOp f) = m.fourierOp f := by
  rw [m.fourierOp_def, ← ContinuousLinearMap.mul_def,
    ← integral_const_mul_of_integrable (m.integrable_smul_adjoint (integrable_continuousMap G f)),
    ← integral_mul_right_eq_self (fun x ↦ m.rep (k : G) * (f x • (m.rep x).adjoint)) (k : G)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_smul, hf.mul_right y k]
  congr 1
  rw [m.isUnitary.adjoint_eq_inv, m.isUnitary.adjoint_eq_inv, mul_inv_rev,
    ← ContinuousLinearMap.mul_def, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Right absorption of `m.rep k` by `m.fourierOp f` for `K`-bi-invariant `f : C(G, ℂ)`. -/
theorem IrrepModel.fourierOp_comp_rep_of_isBiInvariant {K : Subgroup G} (m : IrrepModel ℂ G)
    {f : C(G, ℂ)} (hf : IsBiInvariant K f) (k : K) :
    (m.fourierOp f).comp (m.rep (k : G)) = m.fourierOp f := by
  rw [m.fourierOp_def, ← ContinuousLinearMap.mul_def,
    ← integral_mul_const_of_integrable (m.integrable_smul_adjoint (integrable_continuousMap G f)),
    ← integral_mul_left_eq_self (fun x ↦ (f x • (m.rep x).adjoint) * m.rep (k : G)) (k : G)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp, hf.mul_left y k]
  congr 1
  rw [m.isUnitary.adjoint_eq_inv, m.isUnitary.adjoint_eq_inv, mul_inv_rev,
    ← ContinuousLinearMap.mul_def, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]

/-- Left absorption of `subgroupProjector K` by `m.fourierOp f` for `K`-bi-invariant `f`. -/
theorem IrrepModel.subgroupProjector_comp_fourierOp_of_isBiInvariant
    (K : Subgroup G) [CompactSpace K] (m : IrrepModel ℂ G) {f : C(G, ℂ)} (hf : IsBiInvariant K f) :
    (ContRepresentation.subgroupProjector K m.rep m.continuous_rep).comp (m.fourierOp f) =
      m.fourierOp f := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContRepresentation.subgroupProjector_apply]
  have hconst (k : K) : m.rep (k : G) (m.fourierOp f v) = m.fourierOp f v :=
    DFunLike.congr_fun (m.rep_comp_fourierOp_of_isBiInvariant hf k) v
  simp [hconst]

/-- Right absorption of `subgroupProjector K` by `m.fourierOp f` for `K`-bi-invariant `f`. -/
theorem IrrepModel.fourierOp_comp_subgroupProjector_of_isBiInvariant
    (K : Subgroup G) [CompactSpace K] (m : IrrepModel ℂ G) {f : C(G, ℂ)} (hf : IsBiInvariant K f) :
    (m.fourierOp f).comp (ContRepresentation.subgroupProjector K m.rep m.continuous_rep) =
      m.fourierOp f := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContRepresentation.subgroupProjector_apply]
  let φ : C(K, EuclideanSpace ℂ (Fin m.dim)) := ⟨fun k ↦ m.rep (k : G) v,
    (ContinuousLinearMap.apply ℂ _ v).continuous.comp
      (m.continuous_rep.comp continuous_subtypeVal)⟩
  change m.fourierOp f (∫ k : K, φ k ∂haarProb K) = m.fourierOp f v
  rw [← (m.fourierOp f).integral_comp_comm (integrable_continuousMap K φ)]
  have hconst (k : K) : m.fourierOp f (φ k) = m.fourierOp f v :=
    DFunLike.congr_fun (m.fourierOp_comp_rep_of_isBiInvariant hf k) v
  simp [hconst]

/-- **Bi-invariant Fourier compression:** for `f : C(G, ℂ)` with `IsBiInvariant K f` and
`m : IrrepModel ℂ G`, `m.fourierOp f = P_K ∘L m.fourierOp f ∘L P_K`. -/
theorem IrrepModel.fourierOp_eq_subgroupProjector_comp_of_isBiInvariant
    (K : Subgroup G) [CompactSpace K] (m : IrrepModel ℂ G) {f : C(G, ℂ)} (hf : IsBiInvariant K f) :
    m.fourierOp f =
      (ContRepresentation.subgroupProjector K m.rep m.continuous_rep).comp
        ((m.fourierOp f).comp (ContRepresentation.subgroupProjector K m.rep m.continuous_rep)) := by
  rw [m.fourierOp_comp_subgroupProjector_of_isBiInvariant K hf,
    m.subgroupProjector_comp_fourierOp_of_isBiInvariant K hf]

omit [CompactSpace G] in
/-- If `T = P_K ∘L T ∘L P_K`, then `bochnerTerm m T` is `K`-bi-invariant. -/
theorem isBiInvariant_bochnerTerm (K : Subgroup G) [CompactSpace K] (m : IrrepModel ℂ G)
    {T : EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)}
    (hT : T = (ContRepresentation.subgroupProjector K m.rep m.continuous_rep).comp
      (T.comp (ContRepresentation.subgroupProjector K m.rep m.continuous_rep))) :
    IsBiInvariant K (bochnerTerm m T) := fun x k₁ k₂ ↦ by
  rw [bochnerTerm_apply, bochnerTerm_apply]; congr 1
  have hmul : m.rep ((k₁ : G) * x * (k₂ : G)) ∘L T =
      (m.rep (k₁ : G)).comp ((m.rep x).comp ((m.rep (k₂ : G)).comp T)) := by
    simp [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  have hk₂ : (m.rep (k₂ : G)).comp T = T := by
    conv_lhs => rw [hT]
    rw [← ContinuousLinearMap.comp_assoc, ContRepresentation.comp_subgroupProjector, ← hT]
  have hk₁ : T.comp (m.rep (k₁ : G)) = T := by
    conv_lhs => rw [hT]
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      ContRepresentation.subgroupProjector_comp, ← hT]
  rw [hmul, hk₂]
  have htr := LinearMap.trace_comp_comm' (R := ℂ) (m.rep (k₁ : G)).toLinearMap
    (m.rep x ∘L T).toLinearMap
  change LinearMap.trace ℂ _ ((m.rep (k₁ : G)).toLinearMap.comp (m.rep x ∘L T).toLinearMap) = _
  rw [← htr]
  change LinearMap.trace ℂ _ ((m.rep x ∘L T) ∘L m.rep (k₁ : G)).toLinearMap = _
  rw [ContinuousLinearMap.comp_assoc, hk₁]
end BiInvariantFourier

/-! ### Compact Gelfand pairs and Gelfand's multiplicity-free criterion -/

section CompressedOperator
/-- If `P : V →L[𝕜] V` is a continuous linear projection onto a finite-dimensional subspace
`S ≤ V` of dimension at most `1`, then every compressed operator `T = P ∘L T ∘L P` is a scalar
multiple of `P`. -/
theorem eq_smul_of_compressed_finrank_le_one {𝕜 V : Type*} [NormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] {S : Submodule 𝕜 V} [FiniteDimensional 𝕜 S]
    (P : V →L[𝕜] V) (hP_mem : ∀ v, P v ∈ S) (hP_id : ∀ v ∈ S, P v = v)
    (hle : Module.finrank 𝕜 S ≤ 1) {T : V →L[𝕜] V} (hT : T = P.comp (T.comp P)) :
    ∃ c : 𝕜, T = c • P := by
  rcases Nat.eq_zero_or_pos (Module.finrank 𝕜 S) with h0 | hpos
  · refine ⟨0, ?_⟩
    rw [zero_smul]
    have hS0 : S = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hPz (v : V) : P v = 0 := by have hm := hP_mem v; rwa [hS0, Submodule.mem_bot] at hm
    refine ContinuousLinearMap.ext fun v ↦ ?_; rw [hT]; simp [hPz]
  · have h1 : Module.finrank 𝕜 S = 1 := by omega
    obtain ⟨u, _, hspan⟩ := finrank_eq_one_iff'.mp h1
    obtain ⟨c, hc⟩ := hspan ⟨T (u : V), by rw [hT]; exact hP_mem _⟩
    have hc' : T (u : V) = c • (u : V) := (congrArg Subtype.val hc).symm
    refine ⟨c, ContinuousLinearMap.ext fun v ↦ ?_⟩
    obtain ⟨a, ha⟩ := hspan ⟨P v, hP_mem v⟩
    have ha' : P v = a • (u : V) := (congrArg Subtype.val ha).symm
    calc T v = P (T (P v)) := by conv_lhs => rw [hT]; simp
      _ = P (T (a • (u : V))) := by rw [ha']
      _ = P (a • (c • (u : V))) := by rw [map_smul, hc']
      _ = (c * a) • (u : V) := by rw [smul_smul, mul_comm, map_smul, hP_id _ u.property]
      _ = c • P v := by rw [ha', smul_smul]

private lemma compressed_clm_comm_iff_finrank_le_one {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {S : Submodule ℂ V} [FiniteDimensional ℂ S]
    (P : V →L[ℂ] V) (hP_mem : ∀ v, P v ∈ S) (hP_id : ∀ v ∈ S, P v = v)
    (hP_idem : P.comp P = P) :
    (∀ A B : V →L[ℂ] V, A = P.comp (A.comp P) → B = P.comp (B.comp P) → A.comp B = B.comp A) ↔
      Module.finrank ℂ S ≤ 1 := by
  constructor
  · intro hcomm; by_contra hgt; push Not at hgt
    set b := stdOrthonormalBasis ℂ S
    have h0 : 0 < Module.finrank ℂ S := by omega
    have h1 : 1 < Module.finrank ℂ S := by omega
    let u₀ : V := (b ⟨0, h0⟩ : S); let u₁ : V := (b ⟨1, h1⟩ : S)
    have hu₀_mem : u₀ ∈ S := (b ⟨0, h0⟩).property; have hu₁_mem : u₁ ∈ S := (b ⟨1, h1⟩).property
    have hu₀_norm : ⟪u₀, u₀⟫_ℂ = 1 := by
      change ⟪(b ⟨0, h0⟩ : S), (b ⟨0, h0⟩ : S)⟫_ℂ = 1; simp [b.orthonormal.1]
    have horth : ⟪u₀, u₁⟫_ℂ = 0 := by
      change ⟪(b ⟨0, h0⟩ : S), (b ⟨1, h1⟩ : S)⟫_ℂ = 0; exact b.orthonormal.2 (by simp)
    have hu₁_ne : u₁ ≠ 0 := fun hzero ↦ zero_ne_one <| by
      have hn : ‖u₁‖ = 1 := by
        change ‖((b ⟨1, h1⟩ : S) : V)‖ = 1; rw [Submodule.norm_coe]; exact b.orthonormal.1 _
      rwa [hzero, norm_zero] at hn
    let A : V →L[ℂ] V := P.comp (((innerSL ℂ u₀).smulRight u₀).comp P)
    let B : V →L[ℂ] V := P.comp (((innerSL ℂ u₀).smulRight u₁).comp P)
    have hPA : A = P.comp (A.comp P) := by
      dsimp only [A]
      calc P.comp (((innerSL ℂ u₀).smulRight u₀).comp P)
          = (P.comp P).comp ((((innerSL ℂ u₀).smulRight u₀).comp P).comp P) := by
              rw [ContinuousLinearMap.comp_assoc (((innerSL ℂ u₀).smulRight u₀)) P P, hP_idem]
        _ = P.comp ((P.comp (((innerSL ℂ u₀).smulRight u₀).comp P)).comp P) := by
              simp [ContinuousLinearMap.comp_assoc]
    have hPB : B = P.comp (B.comp P) := by
      dsimp only [B]
      calc P.comp (((innerSL ℂ u₀).smulRight u₁).comp P)
          = (P.comp P).comp ((((innerSL ℂ u₀).smulRight u₁).comp P).comp P) := by
              rw [ContinuousLinearMap.comp_assoc (((innerSL ℂ u₀).smulRight u₁)) P P, hP_idem]
        _ = P.comp ((P.comp (((innerSL ℂ u₀).smulRight u₁).comp P)).comp P) := by
              simp [ContinuousLinearMap.comp_assoc]
    have hAB : A (B u₀) = B (A u₀) := DFunLike.congr_fun (hcomm A B hPA hPB) u₀
    have hAu₀ : A u₀ = u₀ := by
      dsimp only [A, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply]
      rw [hP_id u₀ hu₀_mem, hu₀_norm, one_smul, hP_id u₀ hu₀_mem]
    have hBu₀ : B u₀ = u₁ := by
      dsimp only [B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply]
      rw [hP_id u₀ hu₀_mem, hu₀_norm, one_smul, hP_id u₁ hu₁_mem]
    have hAu₁ : A u₁ = 0 := by
      dsimp only [A, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply]
      rw [hP_id u₁ hu₁_mem, horth, zero_smul, map_zero]
    rw [hBu₀, hAu₁, hAu₀, hBu₀] at hAB; exact hu₁_ne hAB.symm
  · intro hle A B hA hB
    obtain ⟨a, rfl⟩ := eq_smul_of_compressed_finrank_le_one P hP_mem hP_id hle hA
    obtain ⟨b, rfl⟩ := eq_smul_of_compressed_finrank_le_one P hP_mem hP_id hle hB
    simp [ContinuousLinearMap.smul_comp, smul_smul, mul_comm]
end CompressedOperator

/-- A pair `(G, K)` of a compact topological group `G` and a subgroup `K ≤ G` is a
*compact Gelfand pair* if continuous convolution is commutative on continuous `K`-bi-invariant
functions. -/
def IsCompactGelfandPair (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (K : Subgroup G) : Prop :=
  ∀ f₁ f₂ : C(G, ℂ), IsBiInvariant K f₁ → IsBiInvariant K f₂ →
    continuousConv f₁ f₂ = continuousConv f₂ f₁

section CompactGelfandPair
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
/-- Characterization of `TauCeti.IsCompactGelfandPair`. -/
@[simp, grind =] theorem isCompactGelfandPair_iff {K : Subgroup G} :
    IsCompactGelfandPair G K ↔
      ∀ f₁ f₂ : C(G, ℂ), IsBiInvariant K f₁ → IsBiInvariant K f₂ →
        continuousConv f₁ f₂ = continuousConv f₂ f₁ := (Iff.rfl)

/-- Commutativity of `continuousConv` on `K`-bi-invariant functions for a compact Gelfand pair. -/
theorem IsCompactGelfandPair.continuousConv_comm {K : Subgroup G}
    (hgelf : IsCompactGelfandPair G K) {f₁ f₂ : C(G, ℂ)}
    (hf₁ : IsBiInvariant K f₁) (hf₂ : IsBiInvariant K f₂) :
    continuousConv f₁ f₂ = continuousConv f₂ f₁ := hgelf f₁ f₂ hf₁ hf₂

/-- Continuous Fourier injectivity over an irreducible skeleton. -/
theorem IsIrrepSkeleton.eq_of_fourierOp_eq_continuousMap {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) {f₁ f₂ : C(G, ℂ)}
    (hf : ∀ i : ι, (models i).fourierOp f₁ = (models i).fourierOp f₂) : f₁ = f₂ := by
  have hlp : ContinuousMap.toLp 2 (haarProb G) ℂ f₁ = ContinuousMap.toLp 2 (haarProb G) ℂ f₂ :=
    eq_of_fourierOp_eq_l2 h fun i ↦ by
      rw [(models i).fourierOp_congr_ae
          (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) f₁),
        (models i).fourierOp_congr_ae
          (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haarProb G) f₂),
        hf i]
  exact ContinuousMap.toLp_injective (E := ℂ) (𝕜 := ℂ) (p := 2) (haarProb G) hlp

/-- **Gelfand's multiplicity-free criterion (skeleton form):** `(G, K)` is a compact Gelfand pair
iff `dim_ℂ V_i^K ≤ 1` for every `i : ι` in an irreducible skeleton `models`. -/
theorem IsIrrepSkeleton.isCompactGelfandPair_iff {ι : Type*} {models : ι → IrrepModel ℂ G}
    (h : IsIrrepSkeleton models) (K : Subgroup G) [CompactSpace K] :
    IsCompactGelfandPair G K ↔
      ∀ i : ι, Module.finrank ℂ (((models i).rep.restrict K.subtype).invariants) ≤ 1 := by
  constructor
  · intro hgelf i
    set P := ContRepresentation.subgroupProjector K (models i).rep (models i).continuous_rep
    refine (compressed_clm_comm_iff_finrank_le_one P
      (ContRepresentation.subgroupProjector_mem_invariants K _ _)
      (fun v hv ↦ ContRepresentation.subgroupProjector_eq_self_of_mem K _ _ hv)
      (ContRepresentation.subgroupProjector_comp_self K _ _)).mp fun A B hA hB ↦ ?_
    have hcomm := hgelf (bochnerTerm (models i) B) (bochnerTerm (models i) A)
      (isBiInvariant_bochnerTerm K (models i) hB)
      (isBiInvariant_bochnerTerm K (models i) hA)
    have hf : (models i).fourierOp
        (continuousConv (bochnerTerm (models i) B) (bochnerTerm (models i) A)) =
        (models i).fourierOp
          (continuousConv (bochnerTerm (models i) A) (bochnerTerm (models i) B)) :=
      congrArg (fun F : C(G, ℂ) ↦ (models i).fourierOp F) hcomm
    rwa [(models i).fourierOp_continuousConv, (models i).fourierOp_continuousConv,
      fourierOp_bochnerTerm_self h i A, fourierOp_bochnerTerm_self h i B] at hf
  · intro hmult f₁ f₂ hf₁ hf₂
    refine h.eq_of_fourierOp_eq_continuousMap fun i ↦ ?_
    set P := ContRepresentation.subgroupProjector K (models i).rep (models i).continuous_rep
    rw [(models i).fourierOp_continuousConv, (models i).fourierOp_continuousConv]
    exact (compressed_clm_comm_iff_finrank_le_one P
      (ContRepresentation.subgroupProjector_mem_invariants K _ _)
      (fun v hv ↦ ContRepresentation.subgroupProjector_eq_self_of_mem K _ _ hv)
      (ContRepresentation.subgroupProjector_comp_self K _ _)).mpr (hmult i) _ _
      ((models i).fourierOp_eq_subgroupProjector_comp_of_isBiInvariant K hf₂)
      ((models i).fourierOp_eq_subgroupProjector_comp_of_isBiInvariant K hf₁)

/-- Closed-subgroup convenience specialization of `IsIrrepSkeleton.isCompactGelfandPair_iff`. -/
theorem IsIrrepSkeleton.isCompactGelfandPair_iff_of_isClosed {ι : Type*}
    {models : ι → IrrepModel ℂ G} (h : IsIrrepSkeleton models) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) :
    IsCompactGelfandPair G K ↔
      ∀ i : ι, Module.finrank ℂ (((models i).rep.restrict K.subtype).invariants) ≤ 1 := by
  have : CompactSpace K := compactSpace_of_isClosed_subgroup hK
  exact h.isCompactGelfandPair_iff K

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private noncomputable def invariantsLinearEquivOfCongr {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (K : Subgroup G) (π : ContRepresentation ℂ G V) (e : V ≃L[ℂ] W) :
    ((π.restrict K.subtype).invariants) ≃ₗ[ℂ]
      (((ContinuousLinearEquiv.congr e π).restrict K.subtype).invariants) where
  toFun v := ⟨e v, fun k ↦ by
    change (ContinuousLinearEquiv.congr e π) (k : G) (e v) = e v
    rw [ContinuousLinearEquiv.congr_apply, e.symm_apply_apply]; exact congrArg e (v.property k)⟩
  invFun w := ⟨e.symm w, fun k ↦ by
    have hk : (ContinuousLinearEquiv.congr e π) (k : G) w = w := w.property k
    rw [ContinuousLinearEquiv.congr_apply] at hk; exact e.injective (by simpa using hk)⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v)
  right_inv w := Subtype.ext (e.apply_symm_apply w)
  map_add' u v := Subtype.ext (map_add e (u : V) (v : V))
  map_smul' c v := Subtype.ext (map_smul e c (v : V))

/-- **Gelfand's multiplicity-free criterion (skeleton-free form):** `(G, K)` is a compact Gelfand
pair iff `dim_ℂ V^K ≤ 1` for every finite-dimensional irreducible continuous unitary representation
`(π, V)` of `G`. -/
theorem isCompactGelfandPair_iff_forall_finrank_invariants_le_one (K : Subgroup G)
    [CompactSpace K] :
    IsCompactGelfandPair G K ↔
      ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
        (π : ContRepresentation ℂ G V),
        Continuous π → π.IsUnitary → π.toRepresentation.IsIrreducible →
          Module.finrank ℂ ((π.restrict K.subtype).invariants) ≤ 1 := by
  rw [(isIrrepSkeleton_model (𝕜 := ℂ) (G := G)).isCompactGelfandPair_iff K]
  constructor
  · intro hskel V _ _ _ π hπ hu hirr
    set e := (stdOrthonormalBasis ℂ V).repr
    obtain ⟨i, e', hi⟩ := (isIrrepSkeleton_model (𝕜 := ℂ) (G := G)).exists_congr_eq _
      (ContinuousLinearEquiv.congr e.toContinuousLinearEquiv π)
      (ContinuousLinearEquiv.continuous_congr _ hπ) (hu.congr e)
      (ContinuousLinearEquiv.isIrreducible_congr _ hirr)
    have heq : Module.finrank ℂ ((π.restrict K.subtype).invariants) =
        Module.finrank ℂ (((IrrepClass.model i).rep.restrict K.subtype).invariants) := by
      rw [← hi]
      exact (invariantsLinearEquivOfCongr K π e.toContinuousLinearEquiv).finrank_eq.trans
        (invariantsLinearEquivOfCongr K _ e'.toContinuousLinearEquiv).finrank_eq
    exact heq ▸ hskel i
  · intro hall i
    exact hall (EuclideanSpace ℂ (Fin (IrrepClass.model i).dim)) (IrrepClass.model i).rep
      (IrrepClass.model i).continuous_rep (IrrepClass.model i).isUnitary
      (IrrepClass.model i).isIrreducible

/-- Closed-subgroup convenience specialization of
`isCompactGelfandPair_iff_forall_finrank_invariants_le_one`. -/
theorem isCompactGelfandPair_iff_forall_finrank_invariants_le_one_of_isClosed {K : Subgroup G}
    (hK : IsClosed (K : Set G)) :
    IsCompactGelfandPair G K ↔
      ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
        (π : ContRepresentation ℂ G V),
        Continuous π → π.IsUnitary → π.toRepresentation.IsIrreducible →
          Module.finrank ℂ ((π.restrict K.subtype).invariants) ≤ 1 := by
  have : CompactSpace K := compactSpace_of_isClosed_subgroup hK
  exact isCompactGelfandPair_iff_forall_finrank_invariants_le_one K
end CompactGelfandPair
end TauCeti

/-! ### Diagonal Gelfand pair and non-abelian trivial-subgroup negative witnesses -/

namespace Subgroup

/-- For any Hausdorff group `H`, the diagonal subgroup `Subgroup.diagonal H ≤ H × H` is closed. -/
theorem isClosed_diagonal (H : Type*) [Group H] [TopologicalSpace H] [T2Space H] :
    IsClosed (Subgroup.diagonal H : Set (H × H)) := by
  have heq : (Subgroup.diagonal H : Set (H × H)) = Set.diagonal H := by
    ext ⟨a, b⟩; simp
  rw [heq]
  exact _root_.isClosed_diagonal

end Subgroup

namespace TauCeti

section GelfandPairWitnesses

/-- **Positive `[Nontrivial]` Gelfand pair family:** for any compact topological group `H` (with
any Borel product measurable space on `H × H`), `(H × H, Subgroup.diagonal H)` is a compact Gelfand
pair. -/
theorem isCompactGelfandPair_diagonal (H : Type*) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H]
    [MeasurableSpace (H × H)] [BorelSpace (H × H)] :
    IsCompactGelfandPair (H × H) (Subgroup.diagonal H) := by
  let mH : MeasurableSpace H := borel H
  have bH : @BorelSpace H _ mH := ⟨rfl⟩
  let φ : C(H × H, H) := ⟨fun p ↦ p.1 * p.2⁻¹, continuous_fst.mul continuous_snd.inv⟩
  have hmeas : @Measurable (H × H) H _ mH φ := by
    let _ := mH; exact φ.continuous.measurable
  have hmul_meas (h : H) : Measurable (fun p : H × H ↦ ((h, 1) : H × H) * p) :=
    (continuous_const.mul continuous_id).measurable
  let ν : @Measure H mH := @Measure.map (H × H) H _ mH φ (haarProb (H × H))
  have hν_eq : ν = @haarProb H _ _ _ _ mH bH := by
    let _ := mH
    have hν_left : ν.IsMulLeftInvariant := ⟨fun h ↦ by
      dsimp only [ν]
      rw [Measure.map_map (measurable_const_mul h) hmeas]
      have hcomp : (fun x : H ↦ h * x) ∘ φ = φ ∘ (fun p : H × H ↦ ((h, 1) : H × H) * p) := by
        ext ⟨a, b⟩; simp [φ, mul_assoc]
      rw [hcomp, ← Measure.map_map hmeas (hmul_meas h),
        map_mul_left_eq_self (haarProb (H × H)) ((h, 1) : H × H)]⟩
    refine Measure.isMulLeftInvariant_eq_of_measure_univ_eq ν (haarProb H) ?_
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ, measure_univ]
  intro F₁ F₂ hF₁ hF₂
  let _ := mH
  let s₁ : C(H, ℂ) :=
    ⟨fun g ↦ F₁ (g, 1), F₁.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let s₂ : C(H, ℂ) :=
    ⟨fun g ↦ F₂ (g, 1), F₂.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hs₁_eq (p : H × H) : F₁ p = s₁ (φ p) := by
    simpa [s₁, φ, mul_assoc] using hF₁ (p.1 * p.2⁻¹, 1) ⟨(1, 1), rfl⟩ ⟨(p.2, p.2), rfl⟩
  have hs₂_eq (p : H × H) : F₂ p = s₂ (φ p) := by
    simpa [s₂, φ, mul_assoc] using hF₂ (p.1 * p.2⁻¹, 1) ⟨(1, 1), rfl⟩ ⟨(p.2, p.2), rfl⟩
  have hs₁_cl : IsClassFunction s₁ := isClassFunction_iff.mpr fun g u ↦ by
    simpa [s₁, mul_assoc] using hF₁ (g, 1) ⟨(u, u), rfl⟩ ⟨(u⁻¹, u⁻¹), rfl⟩
  have hs₂_cl : IsClassFunction s₂ := isClassFunction_iff.mpr fun g u ↦ by
    simpa [s₂, mul_assoc] using hF₂ (g, 1) ⟨(u, u), rfl⟩ ⟨(u⁻¹, u⁻¹), rfl⟩
  have hconv (A B : C(H × H, ℂ)) (a b : C(H, ℂ)) (hb : IsClassFunction b)
      (hA : ∀ p, A p = a (φ p)) (hB : ∀ p, B p = b (φ p)) (x : H × H) :
      continuousConv A B x = continuousConv a b (φ x) := by
    rw [continuousConv_apply_eq_integral_inv_mul, continuousConv_apply_eq_integral_inv_mul]
    let ψ : C(H, ℂ) := ⟨fun z ↦ a z * b (z⁻¹ * φ x),
      a.continuous.mul (b.continuous.comp (continuous_inv.mul continuous_const))⟩
    have hψ : ∫ z, a z * b (z⁻¹ * φ x) ∂haarProb H = ∫ p, ψ (φ p) ∂haarProb (H × H) := by
      change ∫ z, ψ z ∂haarProb H = _
      rw [← hν_eq, integral_map hmeas.aemeasurable ψ.continuous.aestronglyMeasurable]
    rw [hψ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [ψ, ContinuousMap.coe_mk]
    rw [hA p, hB (p⁻¹ * x)]
    congr 1
    have hconj : φ (p⁻¹ * x) = p.2⁻¹ * ((φ p)⁻¹ * φ x) * p.2⁻¹⁻¹ := by
      change (p.1⁻¹ * x.1) * (p.2⁻¹ * x.2)⁻¹ = p.2⁻¹ * ((p.1 * p.2⁻¹)⁻¹ * (x.1 * x.2⁻¹)) * p.2⁻¹⁻¹
      group
    rw [hconj]
    exact isClassFunction_iff.mp hb ((φ p)⁻¹ * φ x) p.2⁻¹
  ext x
  rw [hconv F₁ F₂ s₁ s₂ hs₂_cl hs₁_eq hs₂_eq x, hconv F₂ F₁ s₂ s₁ hs₁_cl hs₂_eq hs₁_eq x,
    hs₁_cl.continuousConv_comm]

/-- For any non-abelian compact Hausdorff group `H`, `(H, ⊥)` is NOT a compact Gelfand pair. -/
theorem not_isCompactGelfandPair_bot_of_not_comm {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    (hnc : ∃ a b : H, a * b ≠ b * a) :
    ¬ IsCompactGelfandPair H ⊥ := by
  intro hgelf
  obtain ⟨a, b, hab⟩ := hnc
  exact hab (mul_comm_iff_continuousConv_comm.mpr (fun f₁ f₂ ↦
    hgelf.continuousConv_comm (isBiInvariant_bot f₁) (isBiInvariant_bot f₂)) a b)

/-- Discrete topology on `Equiv.Perm (Fin 3)` for compact-group Gelfand pair witnesses. -/
local instance instTopologicalSpacePermFinThreeGelfand :
    TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥

/-- `DiscreteTopology` instance for the discrete topology on `Equiv.Perm (Fin 3)`. -/
local instance instDiscreteTopologyPermFinThreeGelfand :
    DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩

/-- Borel measurable space on `Equiv.Perm (Fin 3)` for compact-group Gelfand pair witnesses. -/
local instance instMeasurableSpacePermFinThreeGelfand :
    MeasurableSpace (Equiv.Perm (Fin 3)) := borel (Equiv.Perm (Fin 3))

/-- `BorelSpace` instance for the Borel measurable space on `Equiv.Perm (Fin 3)`. -/
local instance instBorelSpacePermFinThreeGelfand :
    BorelSpace (Equiv.Perm (Fin 3)) := ⟨rfl⟩

/-- Borel measurable space on `Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)`. -/
local instance instMeasurableSpaceProdPermFinThreeGelfand :
    MeasurableSpace (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) :=
  borel (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3))

/-- `BorelSpace` instance for `Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)`. -/
local instance instBorelSpaceProdPermFinThreeGelfand :
    BorelSpace (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) := ⟨rfl⟩

/-- **Concrete `[Nontrivial]` non-abelian positive witness:** `(S_3 × S_3, Δ(S_3))` is a compact
Gelfand pair. -/
theorem isCompactGelfandPair_permFinThree_diagonal :
    IsCompactGelfandPair (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3))
      (Subgroup.diagonal (Equiv.Perm (Fin 3))) :=
  isCompactGelfandPair_diagonal (Equiv.Perm (Fin 3))

/-- **Concrete `[Nontrivial]` negative witness:** on `S_3 = Equiv.Perm (Fin 3)`, `(S_3, ⊥)` is NOT
a compact Gelfand pair. -/
theorem not_isCompactGelfandPair_permFinThree_bot :
    ¬ IsCompactGelfandPair (Equiv.Perm (Fin 3)) ⊥ := fun hgelf ↦
  continuousConv_permDirac_swap01_swap12_ne
    (hgelf.continuousConv_comm (isBiInvariant_bot _) (isBiInvariant_bot _))

end GelfandPairWitnesses

end TauCeti
