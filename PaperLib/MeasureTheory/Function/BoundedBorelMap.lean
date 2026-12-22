module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Bounded Borel Maps into Real Normed Spaces

Bounded measurable maps from a measurable space `X` into a second-countable real normed Borel space
`E` form a real normed space under pointwise operations and the uniform supremum norm. They are
realized as the real submodule `MeasureTheory.boundedBorelSubmodule X E` of `ℓ^∞(X, E)` (that is,
`lp (fun _ : X ↦ E) ∞`) cut out by measurability. Since pointwise sequential limits of measurable
maps into a metrizable Borel space are measurable, this submodule is closed
(`MeasureTheory.isClosed_boundedBorelSubmodule`), so `MeasureTheory.BoundedBorelMap X E` is a Banach
space whenever `E` is complete.

Equality is pointwise with no almost-everywhere quotient: on an empty domain every map has norm
zero, whereas on a nonempty domain with nontrivial codomain the space is nontrivial and constant
maps satisfy `‖const c‖ = ‖c‖`. Norm convergence is uniform convergence, every bounded Borel map
is Bochner integrable against any finite measure, pointwise evaluation (`evalCLM`) and measurable
pullback (`compL`) are contractive continuous `ℝ`-linear maps, `X →ᵇ E` and `C₀(X, E)` embed
linearly and isometrically whenever open sets of `X` are measurable, and postcomposition with a
`K`-Lipschitz map `φ : E → F` is `K`-Lipschitz (`postcompLipschitz`).

## Main declarations

- `MeasureTheory.boundedBorelSubmodule`, `MeasureTheory.mem_boundedBorelSubmodule`,
  `MeasureTheory.isClosed_boundedBorelSubmodule`, `MeasureTheory.BoundedBorelMap`: closed real
  submodule of measurable maps in `ℓ^∞(X, E)`, with `CompleteSpace`, `FunLike`, and `Nontrivial`
  instances.
- `MeasureTheory.BoundedBorelMap.norm_eq_iSup_norm`,
  `MeasureTheory.BoundedBorelMap.norm_coe_le_norm`, `MeasureTheory.BoundedBorelMap.norm_le`,
  `MeasureTheory.BoundedBorelMap.norm_eq_zero_of_empty`,
  `MeasureTheory.BoundedBorelMap.tendsto_iff_tendstoUniformly`,
  `MeasureTheory.BoundedBorelMap.exists_bound`, `MeasureTheory.BoundedBorelMap.integrable`:
  supremum-norm calculus, uniform convergence, and finite-measure integrability.
- `MeasureTheory.BoundedBorelMap.ofFunction`, `MeasureTheory.BoundedBorelMap.const`,
  `MeasureTheory.BoundedBorelMap.evalCLM`, `MeasureTheory.BoundedBorelMap.compL`,
  `MeasureTheory.BoundedBorelMap.ofBoundedContinuousFunction`,
  `MeasureTheory.BoundedBorelMap.ofZeroAtInftyContinuousMap`,
  `MeasureTheory.BoundedBorelMap.postcompLipschitz`: constructors, evaluation, measurable pullback,
  isometric continuous embeddings, and Lipschitz postcomposition.

## References

* Ryszard Kukulski, Hanna Wojewódka-Ściążko, *The e-property of asymptotically stable Markov
  semigroups*, arXiv:2211.16424 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction ENNReal NNReal ZeroAtInfty

namespace MeasureTheory

variable (X E : Type*) [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The real vector subspace of `ℓ^∞(X, E)` consisting of measurable bounded maps. -/
def boundedBorelSubmodule : Submodule ℝ (lp (fun _ : X ↦ E) ∞) where
  carrier := {f | Measurable (f : X → E)}
  zero_mem' := measurable_const
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

/-- An element of `ℓ^∞(X, E)` belongs to `boundedBorelSubmodule X E` if and only if it is
measurable. -/
@[simp] theorem mem_boundedBorelSubmodule (f : lp (fun _ : X ↦ E) ∞) :
    f ∈ boundedBorelSubmodule X E ↔ Measurable (f : X → E) :=
  Iff.rfl

/-- Uniform limits of measurable maps into a normed Borel space are measurable, so
`boundedBorelSubmodule X E` is closed in `ℓ^∞(X, E)`. -/
theorem isClosed_boundedBorelSubmodule :
    IsClosed (boundedBorelSubmodule X E : Set (lp (fun _ : X ↦ E) ∞)) :=
  IsSeqClosed.isClosed fun _ _ hF hFf ↦
    measurable_of_tendsto_metrizable hF ((lp.uniformContinuous_coe.continuous.tendsto _).comp hFf)

/-- Bounded measurable maps from `X` into `E`, endowed with pointwise real vector space operations
and the supremum norm of `ℓ^∞(X, E)`. -/
abbrev BoundedBorelMap : Type _ := ↥(boundedBorelSubmodule X E)

namespace BoundedBorelMap

/-- Bounded Borel maps into a Banach space form a Banach space, as a closed subspace of
`ℓ^∞(X, E)`. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (BoundedBorelMap X E) :=
  (isClosed_boundedBorelSubmodule X E).completeSpace_coe

variable {X E}

/-- Coercion of bounded Borel maps to functions `X → E`. -/
instance instFunLike : FunLike (BoundedBorelMap X E) X E where
  coe f := (f : lp (fun _ : X ↦ E) ∞)
  coe_injective _ _ h := Subtype.ext (lp.ext h)

@[simp] theorem coe_val (f : BoundedBorelMap X E) : ⇑(f : lp (fun _ : X ↦ E) ∞) = ⇑f := rfl

/-- Coercion to `X → E` determines a bounded Borel map uniquely. -/
theorem coe_injective : Function.Injective (DFunLike.coe : BoundedBorelMap X E → X → E) :=
  DFunLike.coe_injective

@[simp] theorem coe_zero : ⇑(0 : BoundedBorelMap X E) = 0 := rfl

@[simp] theorem coe_add (f g : BoundedBorelMap X E) : ⇑(f + g) = ⇑f + ⇑g := rfl

@[simp] theorem coe_neg (f : BoundedBorelMap X E) : ⇑(-f) = -⇑f := rfl

@[simp] theorem coe_sub (f g : BoundedBorelMap X E) : ⇑(f - g) = ⇑f - ⇑g := rfl

@[simp] theorem coe_smul (c : ℝ) (f : BoundedBorelMap X E) : ⇑(c • f) = c • ⇑f := rfl

/-- Two bounded Borel maps are equal if and only if they agree pointwise. -/
@[ext] theorem ext {f g : BoundedBorelMap X E} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

/-- Evaluation of a bounded Borel map is measurable. -/
@[fun_prop] theorem measurable (f : BoundedBorelMap X E) : Measurable f :=
  f.property

@[simp] theorem zero_apply (x : X) : (0 : BoundedBorelMap X E) x = 0 := rfl

@[simp] theorem add_apply (f g : BoundedBorelMap X E) (x : X) : (f + g) x = f x + g x := rfl

@[simp] theorem neg_apply (f : BoundedBorelMap X E) (x : X) : (-f) x = -f x := rfl

@[simp] theorem sub_apply (f g : BoundedBorelMap X E) (x : X) : (f - g) x = f x - g x := rfl

@[simp] theorem smul_apply (c : ℝ) (f : BoundedBorelMap X E) (x : X) :
    (c • f) x = c • f x := rfl

@[simp, grind =] theorem finset_sum_apply {ι : Type*} (I : Finset ι)
    (f : ι → BoundedBorelMap X E) (x : X) :
    (∑ i ∈ I, f i) x = ∑ i ∈ I, f i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- The norm of a bounded Borel map is the supremum of the pointwise norms of its values. -/
theorem norm_eq_iSup_norm (f : BoundedBorelMap X E) : ‖f‖ = ⨆ x, ‖f x‖ :=
  lp.norm_eq_ciSup (f : lp (fun _ : X ↦ E) ∞)

/-- Every value of a bounded Borel map is bounded in norm by the supremum norm. -/
theorem norm_coe_le_norm (f : BoundedBorelMap X E) (x : X) : ‖f x‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero (f : lp (fun _ : X ↦ E) ∞) x

/-- A nonnegative constant bounds `‖f‖` if and only if it bounds `‖f x‖` for every `x`. -/
theorem norm_le {f : BoundedBorelMap X E} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x, ‖f x‖ ≤ C :=
  ⟨fun h x ↦ (norm_coe_le_norm f x).trans h, lp.norm_le_of_forall_le hC⟩

/-- On an empty domain every bounded Borel map has norm zero. -/
theorem norm_eq_zero_of_empty [IsEmpty X] (f : BoundedBorelMap X E) : ‖f‖ = 0 := by
  simp [Subsingleton.elim f 0]

/-- Convergence in the supremum norm on `BoundedBorelMap X E` coincides with uniform convergence
of the underlying functions. -/
theorem tendsto_iff_tendstoUniformly {ι : Type*} {F : ι → BoundedBorelMap X E}
    {f : BoundedBorelMap X E} {l : Filter ι} :
    Tendsto F l (𝓝 f) ↔ TendstoUniformly (fun i ↦ ⇑(F i)) f l := by
  refine ⟨fun h ↦ Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_,
    fun h ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  · filter_upwards [Metric.tendsto_nhds.1 h ε hε] with i hi x
    rw [dist_comm, dist_eq_norm] at hi
    simpa [dist_eq_norm] using (norm_coe_le_norm (f - F i) x).trans_lt hi
  · filter_upwards [Metric.tendstoUniformly_iff.1 h (ε / 2) (half_pos hε)] with i hi
    rw [dist_comm, dist_eq_norm]
    refine ((norm_le (half_pos hε).le).2 fun x ↦ ?_).trans_lt (half_lt_self hε)
    simpa [dist_eq_norm] using (hi x).le

/-- Every bounded Borel map admits a nonnegative uniform pointwise bound, including on an empty
domain. -/
theorem exists_bound (f : BoundedBorelMap X E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M :=
  ⟨‖f‖, norm_nonneg f, norm_coe_le_norm f⟩

/-- Every bounded Borel map is Bochner integrable with respect to any finite measure. -/
theorem integrable (f : BoundedBorelMap X E) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ :=
  .of_bound f.measurable.aestronglyMeasurable ‖f‖ (.of_forall (norm_coe_le_norm f))

/-- Bundle a measurable map `f : X → E` together with a nonnegative uniform norm bound. -/
def ofFunction (f : X → E) (hf : Measurable f)
    (hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M) : BoundedBorelMap X E :=
  ⟨⟨f, memℓp_infty <| hbound.elim fun M hM ↦ ⟨M, Set.forall_mem_range.2 hM.2⟩⟩, hf⟩

@[simp] theorem ofFunction_apply (f : X → E) (hf : Measurable f) (hbound) (x : X) :
    ofFunction f hf hbound x = f x := by rfl

/-- The constant bounded Borel map taking value `c : E` at every point of `X`. -/
def const (c : E) : BoundedBorelMap X E :=
  ofFunction (fun _ ↦ c) measurable_const ⟨‖c‖, norm_nonneg c, fun _ ↦ le_rfl⟩

@[simp] theorem const_apply (c : E) (x : X) : (const c : BoundedBorelMap X E) x = c := by rfl

/-- The supremum norm of a constant bounded Borel map is at most the norm of its value. -/
theorem norm_const_le (c : E) : ‖(const c : BoundedBorelMap X E)‖ ≤ ‖c‖ :=
  (norm_le (norm_nonneg c)).2 fun _ ↦ le_rfl

/-- On a nonempty domain, the supremum norm of a constant bounded Borel map equals the norm of its
value. -/
theorem norm_const [Nonempty X] (c : E) : ‖(const c : BoundedBorelMap X E)‖ = ‖c‖ :=
  le_antisymm (norm_const_le c) <| ‹Nonempty X›.elim fun x ↦ norm_coe_le_norm (const c) x

/-- Bounded Borel maps form a nontrivial space whenever the domain is nonempty and the codomain is
nontrivial. -/
instance instNontrivial [Nonempty X] [Nontrivial E] : Nontrivial (BoundedBorelMap X E) := by
  obtain ⟨c, hc⟩ := exists_ne (0 : E)
  refine ⟨⟨const c, 0, fun h ↦ ?_⟩⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  exact hc (DFunLike.congr_fun h x)

/-- Pointwise evaluation at `x : X` as a continuous `ℝ`-linear map. -/
def evalCLM (x : X) : BoundedBorelMap X E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by
      change ‖f x‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact norm_coe_le_norm f x

@[simp] theorem evalCLM_apply (x : X) (f : BoundedBorelMap X E) : evalCLM x f = f x := by rfl

/-- Pointwise evaluation has operator norm at most `1`. -/
theorem norm_evalCLM_le (x : X) : ‖(evalCLM x : BoundedBorelMap X E →L[ℝ] E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

section Pullback

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

/-- Pullback of bounded Borel maps along a measurable map `g : X → Y`, as a contractive continuous
`ℝ`-linear map. -/
def compL (g : X → Y) (hg : Measurable g) :
    BoundedBorelMap Y E →L[ℝ] BoundedBorelMap X E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ofFunction (f ∘ g) (f.measurable.comp hg) <| by
        obtain ⟨M, hM, hfM⟩ := f.exists_bound
        exact ⟨M, hM, fun x ↦ hfM (g x)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by
      rw [one_mul]
      exact (norm_le (norm_nonneg f)).2 fun x ↦ norm_coe_le_norm f (g x)

@[simp] theorem compL_apply (g : X → Y) (hg : Measurable g)
    (f : BoundedBorelMap Y E) (x : X) : compL g hg f x = f (g x) := by rfl

/-- Pullback along a measurable map has operator norm at most `1`. -/
theorem norm_compL_le (g : X → Y) (hg : Measurable g) :
    ‖(compL g hg : BoundedBorelMap Y E →L[ℝ] BoundedBorelMap X E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp] theorem compL_id :
    (compL (X := X) (E := E) id measurable_id) =
      ContinuousLinearMap.id ℝ (BoundedBorelMap X E) := by
  ext f x
  rfl

/-- Pullback along a composite of measurable maps is the composition of pullbacks. -/
theorem compL_comp (g : X → Y) (hg : Measurable g) (h : Y → Z) (hh : Measurable h) :
    (compL (E := E) (h ∘ g) (hh.comp hg)) = (compL g hg).comp (compL h hh) := by
  ext f x
  rfl

end Pullback

section ContinuousEmbeddings

variable [TopologicalSpace X] [OpensMeasurableSpace X]

/-- Isometric continuous `ℝ`-linear embedding of bounded continuous functions `X →ᵇ E` into
`BoundedBorelMap X E` when open sets of `X` are measurable. -/
def ofBoundedContinuousFunction : (X →ᵇ E) →L[ℝ] BoundedBorelMap X E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ofFunction f f.continuous.measurable ⟨‖f‖, norm_nonneg f, f.norm_coe_le_norm⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by
      rw [one_mul]
      exact (norm_le (norm_nonneg f)).2 f.norm_coe_le_norm

@[simp] theorem ofBoundedContinuousFunction_apply (f : X →ᵇ E) (x : X) :
    ofBoundedContinuousFunction f x = f x := by rfl

/-- Embedding a bounded continuous function into `BoundedBorelMap X E` preserves its supremum
norm. -/
theorem norm_ofBoundedContinuousFunction (f : X →ᵇ E) :
    ‖ofBoundedContinuousFunction f‖ = ‖f‖ := by
  rw [norm_eq_iSup_norm, BoundedContinuousFunction.norm_eq_iSup_norm]
  rfl

/-- The inclusion `ofBoundedContinuousFunction` is an isometry. -/
theorem isometry_ofBoundedContinuousFunction :
    Isometry (ofBoundedContinuousFunction (X := X) (E := E)) :=
  AddMonoidHomClass.isometry_of_norm _ norm_ofBoundedContinuousFunction

/-- Isometric continuous `ℝ`-linear embedding of continuous functions vanishing at infinity
`C₀(X, E)` into `BoundedBorelMap X E` when open sets of `X` are measurable. -/
def ofZeroAtInftyContinuousMap : C₀(X, E) →L[ℝ] BoundedBorelMap X E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ofBoundedContinuousFunction f.toBCF
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
    1 fun f ↦ by
      change ‖ofBoundedContinuousFunction f.toBCF‖ ≤ 1 * ‖f‖
      rw [one_mul, norm_ofBoundedContinuousFunction, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]

@[simp] theorem ofZeroAtInftyContinuousMap_apply (f : C₀(X, E)) (x : X) :
    ofZeroAtInftyContinuousMap f x = f x := by rfl

/-- Embedding a continuous function vanishing at infinity into `BoundedBorelMap X E` preserves its
supremum norm. -/
theorem norm_ofZeroAtInftyContinuousMap (f : C₀(X, E)) :
    ‖ofZeroAtInftyContinuousMap f‖ = ‖f‖ := by
  change ‖ofBoundedContinuousFunction f.toBCF‖ = ‖f‖
  rw [norm_ofBoundedContinuousFunction, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]

/-- The inclusion `ofZeroAtInftyContinuousMap` is an isometry. -/
theorem isometry_ofZeroAtInftyContinuousMap :
    Isometry (ofZeroAtInftyContinuousMap (X := X) (E := E)) :=
  AddMonoidHomClass.isometry_of_norm _ norm_ofZeroAtInftyContinuousMap

end ContinuousEmbeddings

section Postcomp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [BorelSpace F] [SecondCountableTopology F]

/-- Postcomposition of a bounded Borel map with a globally `K`-Lipschitz map `φ : E → F`. -/
def postcompLipschitz {K : ℝ≥0} (φ : E → F) (hφ : LipschitzWith K φ)
    (f : BoundedBorelMap X E) : BoundedBorelMap X F :=
  ofFunction (φ ∘ f) (hφ.continuous.measurable.comp f.measurable)
    ⟨(K : ℝ) * ‖f‖ + ‖φ 0‖, by positivity, fun x ↦ by
      have hlip : dist (φ (f x)) (φ 0) ≤ K * dist (f x) 0 := hφ.dist_le_mul (f x) 0
      rw [dist_eq_norm, dist_zero_right] at hlip
      calc ‖φ (f x)‖ = ‖(φ (f x) - φ 0) + φ 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖φ (f x) - φ 0‖ + ‖φ 0‖ := norm_add_le _ _
        _ ≤ (K : ℝ) * ‖f x‖ + ‖φ 0‖ := add_le_add_left hlip _
        _ ≤ (K : ℝ) * ‖f‖ + ‖φ 0‖ := by
          gcongr
          exact norm_coe_le_norm f x⟩

@[simp] theorem postcompLipschitz_apply {K : ℝ≥0} (φ : E → F) (hφ : LipschitzWith K φ)
    (f : BoundedBorelMap X E) (x : X) :
    postcompLipschitz φ hφ f x = φ (f x) := by rfl

/-- Postcomposition with a `K`-Lipschitz map is `K`-Lipschitz on bounded Borel maps. -/
theorem lipschitzWith_postcompLipschitz {K : ℝ≥0} (φ : E → F) (hφ : LipschitzWith K φ) :
    LipschitzWith K (postcompLipschitz (X := X) φ hφ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  rw [dist_eq_norm, dist_eq_norm]
  refine (norm_le (by positivity)).2 fun x ↦ ?_
  calc ‖φ (f x) - φ (g x)‖ = dist (φ (f x)) (φ (g x)) := (dist_eq_norm _ _).symm
    _ ≤ K * dist (f x) (g x) := hφ.dist_le_mul (f x) (g x)
    _ = K * ‖(f - g) x‖ := by rw [dist_eq_norm, sub_apply]
    _ ≤ K * ‖f - g‖ := by
      gcongr
      exact norm_coe_le_norm (f - g) x

end Postcomp

section Order

instance instPartialOrder [PartialOrder E] : PartialOrder (BoundedBorelMap X E) :=
  PartialOrder.lift (⇑) coe_injective

theorem le_iff [PartialOrder E] {f g : BoundedBorelMap X E} : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl

theorem nonneg_iff [PartialOrder E] {f : BoundedBorelMap X E} : 0 ≤ f ↔ ∀ x, 0 ≤ f x := Iff.rfl

instance instIsOrderedAddMonoid [PartialOrder E] [IsOrderedAddMonoid E] :
    IsOrderedAddMonoid (BoundedBorelMap X E) where
  add_le_add_left _ _ h c x := add_le_add_left (h x) (c x)

instance instIsOrderedModule [PartialOrder E] [IsOrderedModule ℝ E] :
    IsOrderedModule ℝ (BoundedBorelMap X E) where
  smul_le_smul_of_nonneg_left _ hc _ _ h x := smul_le_smul_of_nonneg_left (h x) hc
  smul_le_smul_of_nonneg_right _ hf _ _ hc x := smul_le_smul_of_nonneg_right hc (hf x)

end Order

section RealAlgebra

variable {X : Type*} [MeasurableSpace X]

theorem abs_apply_le_norm (f : BoundedBorelMap X ℝ) (x : X) : |f x| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs] using norm_coe_le_norm f x

theorem norm_eq_sSup (f : BoundedBorelMap X ℝ) : ‖f‖ = sSup (Set.range fun x ↦ |f x|) :=
  (norm_eq_iSup_norm f).trans (by simp [Real.norm_eq_abs]; rfl)

instance instOne : One (BoundedBorelMap X ℝ) := ⟨const 1⟩

instance instMul : Mul (BoundedBorelMap X ℝ) where
  mul f g := ofFunction (f * g) (f.measurable.mul g.measurable)
    ⟨‖f‖ * ‖g‖, by positivity, fun x ↦ by
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_apply_le_norm f x) (abs_apply_le_norm g x)
        (abs_nonneg _) (norm_nonneg f)⟩

instance instPowNat : Pow (BoundedBorelMap X ℝ) ℕ where
  pow f n := ofFunction (fun x ↦ f x ^ n) (f.measurable.pow_const n)
    ⟨‖f‖ ^ n, by positivity, fun x ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_norm f x) n⟩

instance instNatCast : NatCast (BoundedBorelMap X ℝ) := ⟨fun n ↦ const n⟩

instance instIntCast : IntCast (BoundedBorelMap X ℝ) := ⟨fun z ↦ const z⟩

@[simp, grind =] theorem one_apply (x : X) : (1 : BoundedBorelMap X ℝ) x = 1 :=
  const_apply 1 x

@[simp] theorem coe_one : ⇑(1 : BoundedBorelMap X ℝ) = 1 :=
  funext one_apply

@[simp, grind =] theorem mul_apply (f g : BoundedBorelMap X ℝ) (x : X) :
    (f * g) x = f x * g x :=
  ofFunction_apply _ _ _ x

@[simp] theorem coe_mul (f g : BoundedBorelMap X ℝ) : ⇑(f * g) = ⇑f * ⇑g :=
  funext (mul_apply f g)

@[simp, grind =] theorem pow_apply (f : BoundedBorelMap X ℝ) (n : ℕ) (x : X) :
    (f ^ n) x = f x ^ n :=
  ofFunction_apply _ _ _ x

instance instCommRing : CommRing (BoundedBorelMap X ℝ) where
  __ := (inferInstance : AddCommGroup (BoundedBorelMap X ℝ))
  npow n f := f ^ n
  left_distrib _ _ _ := ext fun _ ↦ by simp [left_distrib]
  right_distrib _ _ _ := ext fun _ ↦ by simp [right_distrib]
  zero_mul _ := ext fun _ ↦ by simp
  mul_zero _ := ext fun _ ↦ by simp
  mul_assoc _ _ _ := ext fun _ ↦ by simp [mul_assoc]
  one_mul _ := ext fun _ ↦ by simp
  mul_one _ := ext fun _ ↦ by simp
  npow_zero _ := ext fun _ ↦ by simp
  npow_succ _ _ := ext fun _ ↦ by simp [pow_succ]
  natCast_zero := ext fun x ↦ by
    rw [zero_apply]; change const ((0 : ℕ) : ℝ) x = 0; simp
  natCast_succ n := ext fun x ↦ by
    rw [add_apply, one_apply]; change const ((n + 1 : ℕ) : ℝ) x = const (n : ℝ) x + 1; simp
  intCast_ofNat n := ext fun x ↦ by
    change const ((Int.ofNat n : ℤ) : ℝ) x = const (n : ℝ) x; simp
  intCast_negSucc n := ext fun x ↦ by
    rw [neg_apply]; change const ((Int.negSucc n : ℤ) : ℝ) x = -const ((n + 1 : ℕ) : ℝ) x
    simp [Int.negSucc_eq]
  mul_comm _ _ := ext fun _ ↦ by simp [mul_comm]

instance instAlgebra : Algebra ℝ (BoundedBorelMap X ℝ) where
  algebraMap :=
    { toFun := const
      map_one' := rfl
      map_mul' _ _ := ext fun _ ↦ by simp
      map_zero' := ext fun _ ↦ by simp
      map_add' _ _ := ext fun _ ↦ by simp }
  commutes' _ _ := ext fun _ ↦ by simp [mul_comm]
  smul_def' _ _ := ext fun _ ↦ by simp

@[simp, grind =] theorem algebraMap_apply (c : ℝ) (x : X) :
    algebraMap ℝ (BoundedBorelMap X ℝ) c x = c :=
  const_apply c x

theorem algebraMap_eq_const (c : ℝ) :
    algebraMap ℝ (BoundedBorelMap X ℝ) c = const c := by
  ext x; simp

theorem const_eq_smul_one (c : ℝ) : (const c : BoundedBorelMap X ℝ) = c • 1 := by
  ext x; simp

end RealAlgebra

end BoundedBorelMap

end MeasureTheory
