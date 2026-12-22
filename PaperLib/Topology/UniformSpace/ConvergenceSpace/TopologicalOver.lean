module

public import PaperLib.CategoryTheory.RegularCategory.ConcreteCategory.FinitelyWellComplete
public import PaperLib.Topology.UniformSpace.ConvergenceSpace.CartesianClosed

import Mathlib.Topology.Algebra.Ring.Real

/-!
# Topological Category Structure and Finite Well-Completeness of Convergence Spaces

This module formulates initial maps of convergence spaces, verifies that neighborhood convergence
commutes with binary products of topological spaces, shows that topological inducing and embedding
maps coincide with initial maps and strong monomorphisms along
`PaperLib.CategoryTheory.ConvCat.fromTopCat`, establishes that `TopCat` is topological over the
category of types in universe $u$ and finitely well-complete, instantiates the full
topological-category package (initial lifts, fiber smallness, small limits and colimits, limit and
colimit preservation, strong monomorphisms, strong subobject order isomorphisms, and finite
well-completeness) on `PaperLib.CategoryTheory.ConvCat`, and exhibits the identity-carrier morphism
from discrete $\mathbb{R}$ to Euclidean $\mathbb{R}$ as a monomorphism and epimorphism in
`PaperLib.CategoryTheory.ConvCat` that is neither a strong monomorphism nor an isomorphism.

## Main definitions

- `PaperLib.ConvergenceSpace.IsInitialMap`: initial maps of convergence spaces.
- `PaperLib.TopCat.fiberToSet`, `PaperLib.TopCat.instTopologicalOverForget`,
  `PaperLib.TopCat.instFinitelyWellComplete`: fiber smallness, topological category structure over
  `Type u`, and finite well-completeness of `TopCat`.
- `PaperLib.CategoryTheory.ConvCat.fiberToSet`,
  `PaperLib.CategoryTheory.ConvCat.instTopologicalOverForgetFunctor`,
  `PaperLib.CategoryTheory.ConvCat.strongSubobjectOrderIso`,
  `PaperLib.CategoryTheory.ConvCat.instHasLimitsOfSizeUniv`,
  `PaperLib.CategoryTheory.ConvCat.instHasColimits`,
  `PaperLib.CategoryTheory.ConvCat.instFinitelyWellComplete`: topological category structure, small
  completeness and cocompleteness, strong subobject lattice isomorphism, and finite
  well-completeness of `PaperLib.CategoryTheory.ConvCat`.
- `PaperLib.CategoryTheory.ConvCat.discreteToEuclideanRealHom`: identity-carrier morphism from
  discrete $\mathbb{R}$ to Euclidean $\mathbb{R}$.

## Main results

- `PaperLib.ConvergenceSpace.ofTopologicalSpace_prod_eq`,
  `PaperLib.ConvergenceSpace.isInitialMap_iff_eq_induced`,
  `PaperLib.ConvergenceSpace.isInitialMap_ofTopologicalSpace_iff_isInducing`,
  `PaperLib.TopCat.strongMono_iff_isEmbedding`: product compatibility of neighborhood convergence,
  initial convergence maps, and strong monomorphisms in `TopCat`.
- `PaperLib.CategoryTheory.ConvCat.strongMono_iff_isInitialMap_and_injective`,
  `PaperLib.CategoryTheory.ConvCat.strongMono_fromTopCat_map_iff`,
  `PaperLib.CategoryTheory.ConvCat.hasLimitsOfSize_of_hasLimitsOfSize_type`,
  `PaperLib.CategoryTheory.ConvCat.hasColimitsOfSize_of_hasColimitsOfSize_type`,
  `PaperLib.CategoryTheory.ConvCat.hasWidePullbacksOfStrongMono`: characterization of strong
  monomorphisms, limit/colimit lifting, and wide pullbacks of strong monomorphisms in
  `PaperLib.CategoryTheory.ConvCat`.
- `PaperLib.CategoryTheory.ConvCat.mono_discreteToEuclideanRealHom`,
  `PaperLib.CategoryTheory.ConvCat.epi_discreteToEuclideanRealHom`,
  `PaperLib.CategoryTheory.ConvCat.not_strongMono_discreteToEuclideanRealHom`,
  `PaperLib.CategoryTheory.ConvCat.not_isIso_discreteToEuclideanRealHom`: bimorphism in
  `PaperLib.CategoryTheory.ConvCat` on $\mathbb{R}$ that fails to be a strong monomorphism or
  isomorphism.

## References

- R. Beattie and H.-P. Butzmann, *Convergence Structures and Applications to Functional Analysis*,
  Springer, 2002, doi:10.1007/978-94-015-9942-9.
- N. Bourbaki, *General Topology*, Springer, 1989 (original 1966),
  doi:10.1007/978-3-642-61703-4.
- L. D. Nel, *Initially structured categories and Cartesian closedness*, Canad. J. Math. **27**
  (1975), 1361–1377, doi:10.4153/cjm-1975-139-9.
- O. Wyler, *Convenient categories for topology*, Gen. Topology Appl. **3** (1973), 225–242,
  doi:10.1016/0016-660x(72)90014-1.
* Lingyuan Ye, *Unification of Modal Logic via Topological Categories*, arXiv:2203.06596 (2022)
  (source licensed under CC BY 4.0).
-/

public section

section InitialMaps

/- Universe variables `w`, `v`, `u` allow unbundled maps across independent universes. -/
universe w v u

namespace PaperLib.ConvergenceSpace

/-- For any topological spaces $T_1$ and $T_2$, the neighborhood convergence structure
(`PaperLib.ConvergenceSpace.ofTopologicalSpace`) on the product topological space $T_1 \times T_2$
equals the product convergence structure (`PaperLib.ConvergenceSpace.instConvergenceSpaceProd`) of
the neighborhood convergence structures on $T_1$ and $T_2$. -/
lemma ofTopologicalSpace_prod_eq (T₁ : Type u) (T₂ : Type v)
    [TopologicalSpace T₁] [TopologicalSpace T₂] :
    ofTopologicalSpace (T₁ × T₂) =
      @instConvergenceSpaceProd T₁ T₂ (ofTopologicalSpace T₁) (ofTopologicalSpace T₂) := by
  ext 𝔵 p
  rw [converges_ofTopologicalSpace_iff, @converges_prod_iff T₁ T₂
    (ofTopologicalSpace T₁) (ofTopologicalSpace T₂), converges_ofTopologicalSpace_iff,
    converges_ofTopologicalSpace_iff, nhds_prod_eq, Filter.le_prod]
  rfl

/-- Any continuous map $f : T_1 \times T_2 \to T_3$ (`Continuous`) between topological spaces
satisfies `PaperLib.ConvergenceSpace.IsContinuous` from the product
(`PaperLib.ConvergenceSpace.instConvergenceSpaceProd`) of the neighborhood convergence structures
on $T_1$ and $T_2$ to the neighborhood convergence structure
(`PaperLib.ConvergenceSpace.ofTopologicalSpace`) on $T_3$. -/
lemma isContinuous_prod_ofTopologicalSpace {T₁ : Type u} {T₂ : Type v} {T₃ : Type w}
    [TopologicalSpace T₁] [TopologicalSpace T₂] [TopologicalSpace T₃]
    {f : T₁ × T₂ → T₃} (hf : Continuous f) :
    @IsContinuous (T₁ × T₂) T₃
      (@instConvergenceSpaceProd T₁ T₂ (ofTopologicalSpace T₁) (ofTopologicalSpace T₂))
      (ofTopologicalSpace T₃) f := by
  rw [← ofTopologicalSpace_prod_eq T₁ T₂, isContinuous_ofTopologicalSpace_iff]
  exact hf

/-- For any topological spaces $T_1$ and $T_2$, the identity map on $T_1 \times T_2$ satisfies
`PaperLib.ConvergenceSpace.IsContinuous` from the product
(`PaperLib.ConvergenceSpace.instConvergenceSpaceProd`) of their neighborhood convergence structures
to the neighborhood convergence structure (`PaperLib.ConvergenceSpace.ofTopologicalSpace`) on
$T_1 \times T_2$. -/
lemma isContinuous_id_ofTopologicalSpace_prod (T₁ : Type u) (T₂ : Type v)
    [TopologicalSpace T₁] [TopologicalSpace T₂] :
    @IsContinuous (T₁ × T₂) (T₁ × T₂)
      (@instConvergenceSpaceProd T₁ T₂ (ofTopologicalSpace T₁) (ofTopologicalSpace T₂))
      (ofTopologicalSpace (T₁ × T₂)) id :=
  isContinuous_prod_ofTopologicalSpace continuous_id

/-- A map $m : A \to X$ between convergence spaces $A$ and $X$ is an *initial map*
(`PaperLib.ConvergenceSpace.IsInitialMap`) if a filter $\mathfrak{x}$ on $A$ converges to
$a \in A$ if and only if its pushforward (`Filter.map`) along $m$ converges to $m(a)$ in $X$. -/
@[expose] def IsInitialMap {A : Type u} {X : Type v} [ConvergenceSpace A] [ConvergenceSpace X]
    (m : A → X) : Prop :=
  ∀ (𝔵 : Filter A) (a : A), Converges (Filter.map m 𝔵) (m a) ↔ Converges 𝔵 a

/-- Unfolding characterization of `PaperLib.ConvergenceSpace.IsInitialMap`. -/
@[grind =]
lemma isInitialMap_iff {A : Type u} {X : Type v} [ConvergenceSpace A] [ConvergenceSpace X]
    (m : A → X) :
    IsInitialMap m ↔
      ∀ (𝔵 : Filter A) (a : A), Converges (Filter.map m 𝔵) (m a) ↔ Converges 𝔵 a :=
  Iff.rfl

/-- Every initial map $m : A \to X$ (`PaperLib.ConvergenceSpace.IsInitialMap`) between convergence
spaces satisfies `PaperLib.ConvergenceSpace.IsContinuous`. -/
lemma IsInitialMap.isContinuous {A : Type u} {X : Type v} [ConvergenceSpace A] [ConvergenceSpace X]
    {m : A → X} (hm : IsInitialMap m) : IsContinuous m :=
  (isContinuous_iff m).mpr fun 𝔵 a h𝔵 ↦ (hm 𝔵 a).2 h𝔵

/-- If $m : A \to X$ is an initial map (`PaperLib.ConvergenceSpace.IsInitialMap`) between
convergence spaces, then a map $u : Z \to A$ from any convergence space $Z$ satisfies
`PaperLib.ConvergenceSpace.IsContinuous` if and only if $m \circ u : Z \to X$ is continuous. -/
lemma IsInitialMap.isContinuous_iff {A : Type u} {X : Type v} [ConvergenceSpace A]
    [ConvergenceSpace X] {m : A → X} (hm : IsInitialMap m) {Z : Type w} [ConvergenceSpace Z]
    (u : Z → A) :
    IsContinuous u ↔ IsContinuous (m ∘ u) := by
  rw [PaperLib.ConvergenceSpace.isContinuous_iff, PaperLib.ConvergenceSpace.isContinuous_iff]
  constructor
  · intro hu 𝔷 z h𝔷
    rw [Function.comp_apply, ← Filter.map_map]
    exact (hm (Filter.map u 𝔷) (u z)).2 (hu 𝔷 z h𝔷)
  · intro hmu 𝔷 z h𝔷
    refine (hm (Filter.map u 𝔷) (u z)).1 ?_
    rw [Filter.map_map]
    exact hmu 𝔷 z h𝔷

/-- A map $m : A \to X$ between convergence spaces satisfies
`PaperLib.ConvergenceSpace.IsInitialMap` if and only if the convergence structure on $A$ coincides
with `PaperLib.ConvergenceSpace.induced` along the singleton family $\{m\}$ indexed by `PUnit`. -/
lemma isInitialMap_iff_eq_induced {A : Type u} {X : Type v} [ConvergenceSpace A]
    [ConvergenceSpace X] (m : A → X) :
    IsInitialMap m ↔ ‹ConvergenceSpace A› = induced (fun _ : PUnit.{1} ↦ m) := by
  refine ⟨fun hm ↦ ext fun 𝔵 a ↦ ?_, fun heq 𝔵 a ↦ ?_⟩
  · rw [converges_induced_iff]
    exact (hm 𝔵 a).symm.trans ⟨fun h _ ↦ h, fun h ↦ h PUnit.unit⟩
  · refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
    · rw [heq, converges_induced_iff]
      intro _
      exact hc
    · rw [heq, converges_induced_iff] at hc
      exact hc PUnit.unit

/-- A function $m : A \to X$ between topological spaces satisfies
`PaperLib.ConvergenceSpace.IsInitialMap` for their neighborhood convergence structures
(`PaperLib.ConvergenceSpace.ofTopologicalSpace`) if and only if $m$ is topologically inducing
(`Topology.IsInducing`). -/
lemma isInitialMap_ofTopologicalSpace_iff_isInducing {A : Type u} {X : Type v}
    [TopologicalSpace A] [TopologicalSpace X] (m : A → X) :
    @IsInitialMap A X (ofTopologicalSpace A) (ofTopologicalSpace X) m ↔
      Topology.IsInducing m := by
  rw [@isInitialMap_iff A X (ofTopologicalSpace A) (ofTopologicalSpace X),
    Topology.isInducing_iff_nhds]
  simp only [converges_ofTopologicalSpace_iff]
  refine ⟨fun h a ↦ le_antisymm ?_ ?_, fun h 𝔵 a ↦ ?_⟩
  · exact Filter.map_le_iff_le_comap.mp ((h (nhds a) a).2 le_rfl)
  · exact (h (Filter.comap m (nhds (m a))) a).1 (Filter.map_le_iff_le_comap.mpr le_rfl)
  · rw [h a, Filter.map_le_iff_le_comap]

/-- The identity map on any convergence space satisfies
`PaperLib.ConvergenceSpace.IsInitialMap`. -/
lemma isInitialMap_id (X : Type u) [ConvergenceSpace X] : IsInitialMap (id : X → X) :=
  fun _ _ ↦ by simp

/-- The composite of two initial maps (`PaperLib.ConvergenceSpace.IsInitialMap`) of convergence
spaces is an initial map. -/
lemma IsInitialMap.comp {A : Type u} {X : Type v} {Y : Type w} [ConvergenceSpace A]
    [ConvergenceSpace X] [ConvergenceSpace Y] {n : X → Y} {m : A → X}
    (hn : IsInitialMap n) (hm : IsInitialMap m) : IsInitialMap (n ∘ m) := by
  intro 𝔵 a
  rw [Function.comp_apply, ← Filter.map_map, hn, hm]

/-- Left-cancellation for `PaperLib.ConvergenceSpace.IsInitialMap`: if $m : A \to X$ and
$n : X \to Y$ satisfy `PaperLib.ConvergenceSpace.IsContinuous` and $n \circ m$ satisfies
`PaperLib.ConvergenceSpace.IsInitialMap`, then $m$ satisfies
`PaperLib.ConvergenceSpace.IsInitialMap`. -/
lemma IsInitialMap.of_comp {A : Type u} {X : Type v} {Y : Type w} [ConvergenceSpace A]
    [ConvergenceSpace X] [ConvergenceSpace Y] {n : X → Y} {m : A → X}
    (hnm : IsInitialMap (n ∘ m)) (hn : IsContinuous n) (hm : IsContinuous m) :
    IsInitialMap m := by
  intro 𝔵 a
  refine ⟨fun hma ↦ (hnm 𝔵 a).1 ?_,
    fun ha ↦ (PaperLib.ConvergenceSpace.isContinuous_iff m).mp hm 𝔵 a ha⟩
  rw [Function.comp_apply, ← Filter.map_map]
  exact (PaperLib.ConvergenceSpace.isContinuous_iff n).mp hn (Filter.map m 𝔵) (m a) hma

/-- Positive non-vacuity witness for `ConvergenceSpace.IsInitialMap`: the non-shift affine map
$x \mapsto 2x + 1$ on $\mathbb{R}$ equipped with `ConvergenceSpace.ofTopologicalSpace` is an
initial map. -/
lemma isInitialMap_affine_real :
    @IsInitialMap ℝ ℝ (ofTopologicalSpace ℝ) (ofTopologicalSpace ℝ)
      (fun x : ℝ ↦ 2 * x + 1) := by
  rw [isInitialMap_ofTopologicalSpace_iff_isInducing]
  let e : ℝ ≃ₜ ℝ :=
    { toFun := fun x : ℝ ↦ 2 * x + 1
      invFun := fun y : ℝ ↦ (y - 1) / 2
      left_inv := fun _ ↦ by ring
      right_inv := fun _ ↦ by ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact e.isInducing

/-- Non-tautology witness for `ConvergenceSpace.IsInitialMap`: the constant map $x \mapsto 0$ on
$\mathbb{R}$ equipped with `ConvergenceSpace.ofTopologicalSpace` is not an initial map. -/
lemma not_isInitialMap_const_real :
    ¬ @IsInitialMap ℝ ℝ (ofTopologicalSpace ℝ) (ofTopologicalSpace ℝ)
      (fun _ : ℝ ↦ (0 : ℝ)) := by
  intro hm
  have hconv₀ : @Converges ℝ (ofTopologicalSpace ℝ)
      (Filter.map (fun _ : ℝ ↦ (0 : ℝ)) (pure (1 : ℝ))) 0 := by
    rw [Filter.map_pure]
    exact @converges_pure ℝ (ofTopologicalSpace ℝ) 0
  exact not_converges_pure_one_zero_real ((hm (pure 1) 0).1 hconv₀)

end PaperLib.ConvergenceSpace

end InitialMaps

section TopCatTopologicalOver

open CategoryTheory PaperLib.CategoryTheory

/- Universe variables `w`, `u` allow structured sources indexed by `Type w` on carriers in
`Type u`. -/
universe w u

namespace PaperLib.TopCat

/-- Given any structured source $f_i : X \to Y_i$ ($i \in \iota$) for `CategoryTheory.forget` on
objects $Y_i$ of `TopCat`, equipping $X$ with the infimum over $i \in \iota$ of the induced
topologies (`TopologicalSpace.induced`) along $f_i$ yields an initial lift
(`PaperLib.CategoryTheory.IsInitialLift`) with respect to `CategoryTheory.forget`. -/
lemma isInitialLift_iInf_induced {ι : Type w} {X : Type u} {Y : ι → _root_.TopCat.{u}}
    (f : ∀ i : ι, X → Y i) :
    IsInitialLift (forget _root_.TopCat.{u}) f
      (@_root_.TopCat.of X (⨅ i : ι, TopologicalSpace.induced (f i) (Y i).str)) rfl
      (fun i : ι ↦ @_root_.TopCat.ofHom X (Y i)
        (⨅ j : ι, TopologicalSpace.induced (f j) (Y j).str) (Y i).str
        (@ContinuousMap.mk X (Y i)
          (⨅ j : ι, TopologicalSpace.induced (f j) (Y j).str) (Y i).str (f i)
          (@continuous_iInf_dom X (Y i) (f i) ι
            (fun j : ι ↦ TopologicalSpace.induced (f j) (Y j).str) (Y i).str i
            continuous_induced_dom))) := by
  rw [isInitialLift_iff]
  let tX : TopologicalSpace X := ⨅ j : ι, TopologicalSpace.induced (f j) (Y j).str
  refine ⟨fun _ _ ↦ rfl, fun Z g ↦ ⟨fun ⟨g₀, hg₀⟩ i ↦ ⟨g₀ ≫
    @_root_.TopCat.ofHom X (Y i) tX (Y i).str
      (@ContinuousMap.mk X (Y i) tX (Y i).str (f i)
        (@continuous_iInf_dom X (Y i) (f i) ι
          (fun j : ι ↦ TopologicalSpace.induced (f j) (Y j).str) (Y i).str i
          continuous_induced_dom)),
    fun z ↦ by rw [Functor.map_comp, types_comp_apply, hg₀ z]⟩, fun hh ↦ ?_⟩⟩
  let g' : Z → X := g
  have hcont : @Continuous Z X Z.str tX g' := by
    refine (@continuous_iInf_rng Z X g' ι Z.str
      (fun j : ι ↦ TopologicalSpace.induced (f j) (Y j).str)).2 fun i ↦ ?_
    rw [continuous_induced_rng]
    obtain ⟨h, hhz⟩ := hh i
    have heq : f i ∘ g' = h := funext fun z ↦ (hhz z).symm
    exact heq.symm ▸ h.hom.continuous
  exact ⟨@_root_.TopCat.ofHom Z X Z.str tX (@ContinuousMap.mk Z X Z.str tX g' hcont), fun _ ↦ rfl⟩

/-- Map sending an object $(A, h_A)$ in the fiber of `CategoryTheory.forget` on `TopCat` over a
type $X$ in universe $u$ to its family of open sets. -/
@[expose] def fiberToSet (X : Type u)
    (a : { A : _root_.TopCat.{u} // (forget _root_.TopCat.{u}).obj A = X }) : Set (Set X) :=
  { s : Set X | (a.property ▸ a.val.str : TopologicalSpace X).IsOpen s }

/-- Unfolding equation for `PaperLib.TopCat.fiberToSet`. -/
lemma fiberToSet_def (X : Type u)
    (a : { A : _root_.TopCat.{u} // (forget _root_.TopCat.{u}).obj A = X }) :
    fiberToSet X a = { s : Set X | (a.property ▸ a.val.str : TopologicalSpace X).IsOpen s } :=
  rfl

/-- Membership characterization for `PaperLib.TopCat.fiberToSet`. -/
@[simp, grind =]
lemma mem_fiberToSet (X : Type u)
    (a : { A : _root_.TopCat.{u} // (forget _root_.TopCat.{u}).obj A = X })
    (s : Set X) : s ∈ fiberToSet X a ↔ (a.property ▸ a.val.str : TopologicalSpace X).IsOpen s :=
  Iff.rfl

/-- For every type $X$ in universe $u$, the fiber map `PaperLib.TopCat.fiberToSet` on $X$ satisfies
`Function.Injective`. -/
lemma fiberToSet_injective (X : Type u) : Function.Injective (PaperLib.TopCat.fiberToSet X) := by
  rintro ⟨⟨A₁⟩, h₁⟩ ⟨⟨A₂⟩, h₂⟩ heq
  have hA₁ : A₁ = X := h₁
  have hA₂ : A₂ = X := h₂
  subst hA₁ hA₂
  exact Subtype.ext (congrArg (@_root_.TopCat.of A₂)
    (TopologicalSpace.ext_iff.2 fun s ↦ Set.ext_iff.mp heq s))

/- Global `Prop`-valued instances on `TopCat.{u}` and `forget TopCat.{u}` register fiber
smallness, `TopologicalOver`, and `FinitelyWellComplete` without introducing diamonds. -/

/-- For every type $X$ in universe $u$, the fiber of `CategoryTheory.forget` on `TopCat` over $X$
is $u$-small (`Small`). -/
scoped instance instSmallFiberForget (X : Type u) :
    Small.{u} { A : _root_.TopCat.{u} // (forget _root_.TopCat.{u}).obj A = X } :=
  small_of_injective (fiberToSet_injective X)

/-- The category `TopCat` of topological spaces is topological
(`PaperLib.CategoryTheory.TopologicalOver`) over the category of types in universe $u$ via
`CategoryTheory.forget`. -/
instance instTopologicalOverForget : TopologicalOver (forget _root_.TopCat.{u}) where
  toFaithful := inferInstance
  exists_initialLift _ _ _ f := ⟨_, rfl, _, isInitialLift_iInf_induced f⟩
  small_fiber := instSmallFiberForget

/-- The category `TopCat` of topological spaces is finitely well-complete
(`PaperLib.CategoryTheory.FinitelyWellComplete`). -/
instance instFinitelyWellComplete : FinitelyWellComplete _root_.TopCat.{u} :=
  TopologicalOver.finitelyWellComplete (forget _root_.TopCat.{u})

/-- A morphism $m : A \to B_0$ in `TopCat` satisfies `PaperLib.CategoryTheory.IsInitialMorphism`
with respect to `CategoryTheory.forget` if and only if its underlying map is topologically inducing
(`Topology.IsInducing`). -/
lemma isInitialMorphism_forget_iff_isInducing {A B₀ : _root_.TopCat.{u}} (m : A ⟶ B₀) :
    IsInitialMorphism (forget _root_.TopCat.{u}) m ↔ Topology.IsInducing m := by
  rw [Topology.isInducing_iff]
  constructor
  · intro hm
    refine le_antisymm (continuous_iff_le_induced.mp m.hom.continuous) ?_
    let Z : _root_.TopCat.{u} := @_root_.TopCat.of A (TopologicalSpace.induced m B₀.str)
    let hZ : Z ⟶ B₀ := @_root_.TopCat.ofHom A B₀ (TopologicalSpace.induced m B₀.str) B₀.str
      (@ContinuousMap.mk A B₀ (TopologicalSpace.induced m B₀.str) B₀.str m
        continuous_induced_dom)
    obtain ⟨g₀, hg₀⟩ := hm.exists_lift (Z := Z) id hZ (fun _ ↦ rfl)
    have hg₀_eq : (g₀ : Z → A) = id := funext hg₀
    have hcont : @Continuous A A (TopologicalSpace.induced m B₀.str) A.str (g₀ : Z → A) :=
      g₀.hom.continuous
    rw [hg₀_eq] at hcont
    exact continuous_id_iff_le.mp hcont
  · intro hstr
    rw [isInitialMorphism_iff]
    intro Z g
    refine ⟨fun ⟨g₀, hg₀⟩ ↦ ⟨g₀ ≫ m, fun z ↦ by
      rw [Functor.map_comp, types_comp_apply, hg₀ z]⟩, fun ⟨h, hh⟩ ↦ ?_⟩
    let g' : Z → A := g
    have hcomp : (m : A → B₀) ∘ g' = h := funext fun z ↦ (hh z).symm
    have hcont : Continuous g' := by
      rw [continuous_iff_le_induced, hstr, ← continuous_iff_le_induced,
        continuous_induced_rng, hcomp]
      exact h.hom.continuous
    exact ⟨_root_.TopCat.ofHom ⟨g', hcont⟩, fun _ ↦ rfl⟩

/-- A morphism $m : A \to B_0$ in `TopCat` is a strong monomorphism (`CategoryTheory.StrongMono`)
if and only if its underlying map is a topological embedding (`Topology.IsEmbedding`). -/
theorem strongMono_iff_isEmbedding {A B₀ : _root_.TopCat.{u}} (m : A ⟶ B₀) :
    StrongMono m ↔ Topology.IsEmbedding m := by
  rw [TopologicalOver.strongMono_iff_isInitialInjection (forget _root_.TopCat.{u}) m,
    isInitialInjection_iff, isInitialMorphism_forget_iff_isInducing, Topology.isEmbedding_iff]
  rfl

end PaperLib.TopCat

end TopCatTopologicalOver

section ConvCatTopologicalOver

/- Universe parameters `w`, `w'` index structured sources and diagram categories, while `u` is the
carrier universe for `ConvCat.{u}`. -/
universe w w' u

open CategoryTheory Limits

namespace PaperLib.CategoryTheory

namespace ConvCat

/-- Compatibility of `CategoryTheory.ConvCat.fromTopCat` with the concrete forgetful functors:
composing `CategoryTheory.ConvCat.fromTopCat` with `CategoryTheory.ConvCat.forgetFunctor` recovers
`CategoryTheory.forget` on `TopCat`. -/
@[simp, defeq, grind =]
lemma fromTopCat_comp_forgetFunctor : fromTopCat.{u} ⋙ forgetFunctor.{u} = forget TopCat.{u} :=
  rfl

/-- Given any structured source $f_i : X \to Y_i$ ($i \in \iota$) for
`CategoryTheory.ConvCat.forgetFunctor` on objects $Y_i$ of `CategoryTheory.ConvCat`, equipping $X$
with `ConvergenceSpace.induced` yields an initial lift (`CategoryTheory.IsInitialLift`) with
respect to `CategoryTheory.ConvCat.forgetFunctor`. -/
lemma isInitialLift_induced {ι : Type w} {X : Type u} {Y : ι → ConvCat.{u}}
    (f : ∀ i : ι, X → Y i) :
    IsInitialLift forgetFunctor.{u} f
      (@ConvCat.of X (ConvergenceSpace.induced (W := fun i : ι ↦ Y i) f)) rfl
      (fun i : ι ↦ @ConvergenceSpace.ContinuousMap.mk X (Y i)
        (ConvergenceSpace.induced (W := fun j : ι ↦ Y j) f) (Y i).str (f i)
        (ConvergenceSpace.isContinuous_induced_apply (W := fun j : ι ↦ Y j) f i)) := by
  refine (isInitialLift_iff forgetFunctor.{u} f _ _ _).mpr
    ⟨fun _ _ ↦ rfl, fun Z g ↦ ⟨fun ⟨g₀, hg₀⟩ i ↦ ⟨g₀ ≫
    @ConvergenceSpace.ContinuousMap.mk X (Y i)
      (ConvergenceSpace.induced (W := fun j : ι ↦ Y j) f) (Y i).str (f i)
      (ConvergenceSpace.isContinuous_induced_apply (W := fun j : ι ↦ Y j) f i),
    fun z ↦ by rw [Functor.map_comp, types_comp_apply, hg₀ z]⟩, fun hh ↦ ?_⟩⟩
  let g' : Z → X := g
  have hcont : @ConvergenceSpace.IsContinuous Z X Z.str
      (ConvergenceSpace.induced (W := fun i : ι ↦ Y i) f) g' := by
    refine (@ConvergenceSpace.isContinuous_induced_iff Z Z.str X ι (fun i : ι ↦ Y i)
      (fun i : ι ↦ (Y i).str) f g').mpr fun i ↦ ?_
    obtain ⟨h, hhz⟩ := hh i
    have heq : f i ∘ g' = h.toFun := funext fun z ↦ (hhz z).symm
    exact heq.symm ▸ h.isContinuous_toFun
  exact ⟨@ConvergenceSpace.ContinuousMap.mk Z X Z.str
    (ConvergenceSpace.induced (W := fun i : ι ↦ Y i) f) g' hcont, fun _ ↦ rfl⟩

/-- Map sending an object $(A, h_A)$ in the fiber of `CategoryTheory.ConvCat.forgetFunctor` over a
type $X$ in universe $u$ to its underlying convergence relation on filter-point pairs on $X$. -/
@[expose] def fiberToSet (X : Type u) (a : { A : ConvCat.{u} // forgetFunctor.{u}.obj A = X }) :
    Set (Filter X × X) :=
  (a.property ▸ a.val.str : ConvergenceSpace X).converges

/-- Unfolding equation for `CategoryTheory.ConvCat.fiberToSet`. -/
lemma fiberToSet_def (X : Type u) (a : { A : ConvCat.{u} // forgetFunctor.{u}.obj A = X }) :
    fiberToSet X a = (a.property ▸ a.val.str : ConvergenceSpace X).converges :=
  rfl

/-- Membership characterization for `CategoryTheory.ConvCat.fiberToSet`. -/
@[simp, grind =]
lemma mem_fiberToSet (X : Type u) (a : { A : ConvCat.{u} // forgetFunctor.{u}.obj A = X })
    (x : Filter X × X) :
    x ∈ fiberToSet X a ↔ x ∈ (a.property ▸ a.val.str : ConvergenceSpace X).converges :=
  Iff.rfl

/-- For every type $X$ in universe $u$, the fiber map `CategoryTheory.ConvCat.fiberToSet` on $X$
satisfies `Function.Injective`. -/
lemma fiberToSet_injective (X : Type u) : Function.Injective (ConvCat.fiberToSet X) := by
  rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩ heq
  cases A₁ with | @mk C₁ str₁ =>
  cases A₂ with | @mk C₂ str₂ =>
  have hC₁ : C₁ = X := h₁
  have hC₂ : C₂ = X := h₂
  subst hC₁ hC₂
  have hrel :
      @ConvergenceSpace.converges C₂ str₁ = @ConvergenceSpace.converges C₂ str₂ := heq
  exact Subtype.ext (congrArg (@ConvCat.of C₂)
    (ConvergenceSpace.ext fun 𝔵 x ↦
      (@ConvergenceSpace.converges_iff C₂ str₁ 𝔵 x).trans
        ((Set.ext_iff.mp hrel (𝔵, x)).trans
          (@ConvergenceSpace.converges_iff C₂ str₂ 𝔵 x).symm)))

/- Global `Prop`-valued instances on `ConvCat.{u}` and `ConvCat.forgetFunctor.{u}` synthesize
`TopologicalOver`, `HasLimits`, `HasColimits`, `PreservesLimits`, `PreservesColimits`, and
`FinitelyWellComplete` directly via type-class inference without diamonds. -/

/-- For every type $X$ in universe $u$, the fiber of `CategoryTheory.ConvCat.forgetFunctor` over
$X$ is $u$-small (`Small`). -/
instance instSmallFiberForgetFunctor (X : Type u) :
    Small.{u} { A : ConvCat.{u} // forgetFunctor.{u}.obj A = X } :=
  small_of_injective (fiberToSet_injective X)

/-- The category `CategoryTheory.ConvCat` of convergence spaces is topological
(`CategoryTheory.TopologicalOver`) over the category of types in universe $u$ via
`CategoryTheory.ConvCat.forgetFunctor`. -/
instance instTopologicalOverForgetFunctor : TopologicalOver forgetFunctor.{u} where
  toFaithful := inferInstance
  exists_initialLift _ _ _ f := ⟨_, rfl, _, isInitialLift_induced f⟩
  small_fiber := instSmallFiberForgetFunctor

/-- A morphism $m : A \to B_0$ in `CategoryTheory.ConvCat` satisfies
`CategoryTheory.IsInitialMorphism` with respect to `CategoryTheory.ConvCat.forgetFunctor` if and
only if its underlying map satisfies `ConvergenceSpace.IsInitialMap`. -/
lemma isInitialMorphism_forgetFunctor_iff_isInitialMap {A B₀ : ConvCat.{u}} (m : A ⟶ B₀) :
    IsInitialMorphism forgetFunctor.{u} m ↔ ConvergenceSpace.IsInitialMap m.toFun := by
  constructor
  · intro hm 𝔵 a
    refine ⟨fun hconv ↦ ?_,
      fun hconv ↦
        (ConvergenceSpace.isContinuous_iff m.toFun).mp m.isContinuous_toFun 𝔵 a hconv⟩
    let gMap : PUnit.{1} → A → B₀ := fun _ ↦ m.toFun
    let Z : ConvCat.{u} := @ConvCat.of A (ConvergenceSpace.induced gMap)
    have hZ_cont : @ConvergenceSpace.IsContinuous A B₀ (ConvergenceSpace.induced gMap) B₀.str
        m.toFun := ConvergenceSpace.isContinuous_induced_apply gMap PUnit.unit
    let hZ : Z ⟶ B₀ := @ConvergenceSpace.ContinuousMap.mk A B₀
      (ConvergenceSpace.induced gMap) B₀.str m.toFun hZ_cont
    obtain ⟨g₀, hg₀⟩ := hm.exists_lift (Z := Z) id hZ (fun _ ↦ rfl)
    have hg₀_eq : ⇑g₀ = id := funext hg₀
    have ha := (@ConvergenceSpace.isContinuous_iff Z A Z.str A.str g₀.toFun).mp
      g₀.isContinuous_toFun 𝔵 a
      ((ConvergenceSpace.converges_induced_iff gMap 𝔵 a).mpr fun _ ↦ hconv)
    simpa [hg₀_eq] using ha
  · intro hm
    rw [isInitialMorphism_iff]
    intro Z g
    refine ⟨fun ⟨g₀, hg₀⟩ ↦ ⟨g₀ ≫ m, fun z ↦ by
      rw [Functor.map_comp, types_comp_apply, hg₀ z]⟩, fun ⟨h, hh⟩ ↦ ?_⟩
    let g' : Z → A := g
    have hcomp : m.toFun ∘ g' = h.toFun := funext fun z ↦ (hh z).symm
    have hg_cont : ConvergenceSpace.IsContinuous g' := (hm.isContinuous_iff g').mpr
      (hcomp.symm ▸ h.isContinuous_toFun)
    exact ⟨⟨g', hg_cont⟩, fun _ ↦ rfl⟩

/-- A morphism $m : A \to B_0$ in `CategoryTheory.ConvCat` satisfies
`CategoryTheory.IsInitialInjection` with respect to `CategoryTheory.ConvCat.forgetFunctor` if and
only if its underlying map satisfies `ConvergenceSpace.IsInitialMap` and `Function.Injective`. -/
lemma isInitialInjection_iff_isInitialMap_and_injective {A B₀ : ConvCat.{u}}
    (m : A ⟶ B₀) :
    IsInitialInjection forgetFunctor.{u} m ↔
      ConvergenceSpace.IsInitialMap m.toFun ∧ Function.Injective m.toFun := by
  rw [isInitialInjection_iff, isInitialMorphism_forgetFunctor_iff_isInitialMap]
  rfl

/-- A morphism $m : A \to B_0$ in `CategoryTheory.ConvCat` is a monomorphism
(`CategoryTheory.Mono`) if and only if its underlying map satisfies `Function.Injective`. -/
lemma mono_iff_injective {A B₀ : ConvCat.{u}} (m : A ⟶ B₀) :
    Mono m ↔ Function.Injective m.toFun :=
  TopologicalOver.mono_iff_injective_map forgetFunctor.{u} m

/-- A morphism $e : X \to Y$ in `CategoryTheory.ConvCat` is an epimorphism (`CategoryTheory.Epi`)
if and only if its underlying map satisfies `Function.Surjective`. -/
lemma epi_iff_surjective_toFun {X Y : ConvCat.{u}} (e : X ⟶ Y) :
    Epi e ↔ Function.Surjective e.toFun :=
  TopologicalOver.epi_iff_surjective_map forgetFunctor.{u} e

/-- A morphism $m : A \to B_0$ in `CategoryTheory.ConvCat` is a strong monomorphism
(`CategoryTheory.StrongMono`) if and only if $m$ satisfies `CategoryTheory.IsInitialInjection`
with respect to `CategoryTheory.ConvCat.forgetFunctor`. -/
theorem strongMono_iff_isInitialInjection {A B₀ : ConvCat.{u}} (m : A ⟶ B₀) :
    StrongMono m ↔ IsInitialInjection forgetFunctor.{u} m :=
  TopologicalOver.strongMono_iff_isInitialInjection forgetFunctor.{u} m

/-- A morphism $m : A \to B_0$ in `CategoryTheory.ConvCat` is a strong monomorphism
(`CategoryTheory.StrongMono`) if and only if its underlying map satisfies
`ConvergenceSpace.IsInitialMap` and `Function.Injective`. -/
theorem strongMono_iff_isInitialMap_and_injective {A B₀ : ConvCat.{u}} (m : A ⟶ B₀) :
    StrongMono m ↔ ConvergenceSpace.IsInitialMap m.toFun ∧ Function.Injective m.toFun := by
  rw [strongMono_iff_isInitialInjection, isInitialInjection_iff_isInitialMap_and_injective]

/-- The full embedding `CategoryTheory.ConvCat.fromTopCat` both preserves and reflects strong
monomorphisms (`CategoryTheory.StrongMono`): for any morphism $m : A \to B_0$ in `TopCat`, its
image under `CategoryTheory.ConvCat.fromTopCat` is a strong monomorphism in
`CategoryTheory.ConvCat` if and only if $m$ is a strong monomorphism in `TopCat` (equivalently, a
topological embedding via `Topology.IsEmbedding`). -/
theorem strongMono_fromTopCat_map_iff {A B₀ : _root_.TopCat.{u}} (m : A ⟶ B₀) :
    StrongMono (fromTopCat.{u}.map m) ↔ StrongMono m := by
  rw [strongMono_iff_isInitialMap_and_injective, PaperLib.TopCat.strongMono_iff_isEmbedding,
    Topology.isEmbedding_iff]
  exact and_congr_left' (@ConvergenceSpace.isInitialMap_ofTopologicalSpace_iff_isInducing
    A B₀ A.str B₀.str m)

/-- Order isomorphism between `PaperLib.CategoryTheory.StrongSubobject` on an object $X$ of
`PaperLib.CategoryTheory.ConvCat` and the lattice of subsets of $X$. -/
@[expose]
noncomputable def strongSubobjectOrderIso (X : ConvCat.{u}) : StrongSubobject X ≃o Set X :=
  TopologicalOver.strongSubobjectOrderIso forgetFunctor.{u} X

/-- Unfolding equation for `CategoryTheory.ConvCat.strongSubobjectOrderIso`. -/
lemma strongSubobjectOrderIso_def (X : ConvCat.{u}) :
    strongSubobjectOrderIso X = TopologicalOver.strongSubobjectOrderIso forgetFunctor.{u} X :=
  rfl

/-- Evaluating `CategoryTheory.ConvCat.strongSubobjectOrderIso` on a strong subobject $S$ of $X$
in `CategoryTheory.ConvCat` yields the range (`Set.range`) of the underlying arrow of $S$. -/
@[simp, grind =]
lemma strongSubobjectOrderIso_apply (X : ConvCat.{u}) (S : StrongSubobject X) :
    strongSubobjectOrderIso X S = Set.range ⇑S.val.arrow :=
  (TopologicalOver.strongSubobjectOrderIso_apply forgetFunctor.{u} X S).trans
    (TopologicalOver.strongSubobjectToSet_apply forgetFunctor.{u} X S)

/-- For any object $X$ of `CategoryTheory.ConvCat` and subset $s \subseteq X$, the range
(`Set.range`) of the underlying arrow of the inverse of
`CategoryTheory.ConvCat.strongSubobjectOrderIso` at $s$ equals $s$. -/
@[simp, grind =]
lemma range_strongSubobjectOrderIso_symm_apply (X : ConvCat.{u}) (s : Set X) :
    Set.range ⇑((strongSubobjectOrderIso X).symm s).val.arrow = s :=
  TopologicalOver.range_map_strongSubobjectOrderIso_symm_apply forgetFunctor.{u} X s

/-- Applying the inverse of `CategoryTheory.ConvCat.strongSubobjectOrderIso` on $X$ to the range
(`Set.range`) of the underlying arrow of a strong subobject $S$ recovers $S$. -/
@[simp, grind =]
lemma strongSubobjectOrderIso_symm_range_arrow (X : ConvCat.{u}) (S : StrongSubobject X) :
    (strongSubobjectOrderIso X).symm (Set.range ⇑S.val.arrow) = S :=
  TopologicalOver.strongSubobjectOrderIso_symm_range_map_arrow forgetFunctor.{u} X S

/-- For every object $X$ of `CategoryTheory.ConvCat`, the type of strong subobjects
(`CategoryTheory.StrongSubobject`) of $X$ is $u$-small (`Small`). -/
instance instSmallStrongSubobject (X : ConvCat.{u}) :
    Small.{u} (StrongSubobject X) :=
  TopologicalOver.small_strongSubobject forgetFunctor.{u} X

/-- The category `CategoryTheory.ConvCat` has the limit (`CategoryTheory.Limits.HasLimit`) of any
diagram $F$ whose underlying diagram in the category of types in universe $u$ has a limit. -/
instance instHasLimit {J : Type w} [Category.{w'} J] (F : J ⥤ ConvCat.{u})
    [HasLimit (F ⋙ forgetFunctor.{u})] : HasLimit F :=
  TopologicalOver.hasLimit_of_hasLimit_comp forgetFunctor.{u} F

/-- The functor `CategoryTheory.ConvCat.forgetFunctor` preserves limits
(`CategoryTheory.Limits.PreservesLimit`) of diagrams that have limits in the category of types in
universe $u$. -/
instance instPreservesLimitForgetFunctor {J : Type w} [Category.{w'} J] (F : J ⥤ ConvCat.{u})
    [HasLimit (F ⋙ forgetFunctor.{u})] : PreservesLimit F forgetFunctor.{u} :=
  TopologicalOver.preservesLimit_of_hasLimit_comp forgetFunctor.{u} F

/-- The category `CategoryTheory.ConvCat` has all limits (`CategoryTheory.Limits.HasLimitsOfShape`)
of shape $J$ whenever the category of types in universe $u$ has limits of shape $J$. -/
lemma hasLimitsOfShape_of_hasLimitsOfShape_type (J : Type w) [Category.{w'} J]
    [HasLimitsOfShape J (Type u)] : HasLimitsOfShape J ConvCat.{u} :=
  TopologicalOver.hasLimitsOfShape forgetFunctor.{u} J

/-- The functor `CategoryTheory.ConvCat.forgetFunctor` preserves all limits
(`CategoryTheory.Limits.PreservesLimitsOfShape`) of shape $J$ present in the category of types in
universe $u$. -/
instance instPreservesLimitsOfShapeForgetFunctor (J : Type w) [Category.{w'} J]
    [HasLimitsOfShape J (Type u)] : PreservesLimitsOfShape J forgetFunctor.{u} :=
  TopologicalOver.preservesLimitsOfShape forgetFunctor.{u} J

/-- The category `CategoryTheory.ConvCat` has all limits (`CategoryTheory.Limits.HasLimitsOfSize`)
at universe size $(w, w')$ present in the category of types in universe $u$. -/
lemma hasLimitsOfSize_of_hasLimitsOfSize_type [HasLimitsOfSize.{w, w'} (Type u)] :
    HasLimitsOfSize.{w, w'} ConvCat.{u} :=
  TopologicalOver.hasLimitsOfSize forgetFunctor.{u}

/-- The functor `CategoryTheory.ConvCat.forgetFunctor` preserves all limits
(`CategoryTheory.Limits.PreservesLimitsOfSize`) at universe size $(w, w')$ present in the category
of types in universe $u$. -/
instance instPreservesLimitsOfSizeForgetFunctor [HasLimitsOfSize.{w, w'} (Type u)] :
    PreservesLimitsOfSize.{w, w'} forgetFunctor.{u} :=
  TopologicalOver.preservesLimitsOfSize forgetFunctor.{u}

/-- The category `CategoryTheory.ConvCat` is small-complete (`CategoryTheory.Limits.HasLimits`). -/
instance instHasLimitsOfSizeUniv : HasLimits ConvCat.{u} :=
  TopologicalOver.hasLimits forgetFunctor.{u}

/-- The functor `CategoryTheory.ConvCat.forgetFunctor` preserves all small limits
(`CategoryTheory.Limits.PreservesLimits`). -/
instance instPreservesLimitsForgetFunctor : PreservesLimits forgetFunctor.{u} :=
  TopologicalOver.preservesLimits forgetFunctor.{u}

/-- The category `CategoryTheory.ConvCat` has all limits (`CategoryTheory.Limits.HasLimitsOfSize`)
at universe size $(0, 0)$. -/
instance instHasLimitsOfSizeZero : HasLimitsOfSize.{0, 0} ConvCat.{u} :=
  TopologicalOver.hasLimitsOfSize.{0, 0} forgetFunctor.{u}

/-- The functor `CategoryTheory.ConvCat.forgetFunctor` preserves all limits
(`CategoryTheory.Limits.PreservesLimitsOfSize`) at universe size $(0, 0)$. -/
instance instPreservesLimitsOfSizeZeroForgetFunctor :
    PreservesLimitsOfSize.{0, 0} forgetFunctor.{u} :=
  TopologicalOver.preservesLimitsOfSize.{0, 0} forgetFunctor.{u}

/-- The category `CategoryTheory.ConvCat` has all finite limits
(`CategoryTheory.Limits.HasFiniteLimits`). -/
instance instHasFiniteLimits : HasFiniteLimits ConvCat.{u} :=
  TopologicalOver.hasFiniteLimits forgetFunctor.{u}

/-- The functor `CategoryTheory.ConvCat.forgetFunctor` preserves all finite limits
(`CategoryTheory.Limits.PreservesFiniteLimits`). -/
instance instPreservesFiniteLimitsForgetFunctor : PreservesFiniteLimits forgetFunctor.{u} :=
  TopologicalOver.preservesFiniteLimits forgetFunctor.{u}

/-- The category `CategoryTheory.ConvCat` has the colimit (`CategoryTheory.Limits.HasColimit`) of
any diagram $F$ whose underlying diagram in the category of types in universe $u$ has a colimit. -/
instance instHasColimit {J : Type w} [Category.{w'} J] (F : J ⥤ ConvCat.{u})
    [HasColimit (F ⋙ forgetFunctor.{u})] : HasColimit F :=
  TopologicalOver.hasColimit_of_hasColimit_comp forgetFunctor.{u} F

/-- The functor `CategoryTheory.ConvCat.forgetFunctor` preserves colimits
(`CategoryTheory.Limits.PreservesColimit`) of diagrams that have colimits in the category of types
in universe $u$. -/
instance instPreservesColimitForgetFunctor {J : Type w} [Category.{w'} J] (F : J ⥤ ConvCat.{u})
    [HasColimit (F ⋙ forgetFunctor.{u})] : PreservesColimit F forgetFunctor.{u} :=
  TopologicalOver.preservesColimit_of_hasColimit_comp forgetFunctor.{u} F

/-- The category `CategoryTheory.ConvCat` has all colimits
(`CategoryTheory.Limits.HasColimitsOfShape`) of shape $J$ whenever the category of types in
universe $u$ has colimits of shape $J$. -/
lemma hasColimitsOfShape_of_hasColimitsOfShape_type (J : Type w) [Category.{w'} J]
    [HasColimitsOfShape J (Type u)] : HasColimitsOfShape J ConvCat.{u} :=
  TopologicalOver.hasColimitsOfShape forgetFunctor.{u} J

/-- The functor `CategoryTheory.ConvCat.forgetFunctor` preserves all colimits
(`CategoryTheory.Limits.PreservesColimitsOfShape`) of shape $J$ present in the category of types in
universe $u$. -/
instance instPreservesColimitsOfShapeForgetFunctor (J : Type w) [Category.{w'} J]
    [HasColimitsOfShape J (Type u)] : PreservesColimitsOfShape J forgetFunctor.{u} :=
  TopologicalOver.preservesColimitsOfShape forgetFunctor.{u} J

/-- The category `CategoryTheory.ConvCat` has all colimits
(`CategoryTheory.Limits.HasColimitsOfSize`) at universe size $(w, w')$ present in the category of
types in universe $u$. -/
lemma hasColimitsOfSize_of_hasColimitsOfSize_type [HasColimitsOfSize.{w, w'} (Type u)] :
    HasColimitsOfSize.{w, w'} ConvCat.{u} :=
  TopologicalOver.hasColimitsOfSize forgetFunctor.{u}

/-- The functor `CategoryTheory.ConvCat.forgetFunctor` preserves all colimits
(`CategoryTheory.Limits.PreservesColimitsOfSize`) at universe size $(w, w')$ present in the
category of types in universe $u$. -/
instance instPreservesColimitsOfSizeForgetFunctor [HasColimitsOfSize.{w, w'} (Type u)] :
    PreservesColimitsOfSize.{w, w'} forgetFunctor.{u} :=
  TopologicalOver.preservesColimitsOfSize forgetFunctor.{u}

/-- The category `CategoryTheory.ConvCat` is small-cocomplete
(`CategoryTheory.Limits.HasColimits`). -/
instance instHasColimits : HasColimits ConvCat.{u} :=
  TopologicalOver.hasColimits forgetFunctor.{u}

/-- The functor `CategoryTheory.ConvCat.forgetFunctor` preserves all small colimits
(`CategoryTheory.Limits.PreservesColimits`). -/
instance instPreservesColimitsForgetFunctor : PreservesColimits forgetFunctor.{u} :=
  TopologicalOver.preservesColimits forgetFunctor.{u}

/-- The category `CategoryTheory.ConvCat` has all colimits
(`CategoryTheory.Limits.HasColimitsOfSize`) at universe size $(0, 0)$. -/
instance instHasColimitsOfSizeZero : HasColimitsOfSize.{0, 0} ConvCat.{u} :=
  TopologicalOver.hasColimitsOfSize.{0, 0} forgetFunctor.{u}

/-- The functor `CategoryTheory.ConvCat.forgetFunctor` preserves all colimits
(`CategoryTheory.Limits.PreservesColimitsOfSize`) at universe size $(0, 0)$. -/
instance instPreservesColimitsOfSizeZeroForgetFunctor :
    PreservesColimitsOfSize.{0, 0} forgetFunctor.{u} :=
  TopologicalOver.preservesColimitsOfSize.{0, 0} forgetFunctor.{u}

/-- The category `CategoryTheory.ConvCat` has all finite colimits
(`CategoryTheory.Limits.HasFiniteColimits`). -/
instance instHasFiniteColimits : HasFiniteColimits ConvCat.{u} :=
  TopologicalOver.hasFiniteColimits forgetFunctor.{u}

/-- The functor `CategoryTheory.ConvCat.forgetFunctor` preserves all finite colimits
(`CategoryTheory.Limits.PreservesFiniteColimits`). -/
instance instPreservesFiniteColimitsForgetFunctor : PreservesFiniteColimits forgetFunctor.{u} :=
  TopologicalOver.preservesFiniteColimits forgetFunctor.{u}

/-- The category `CategoryTheory.ConvCat` has wide pullbacks (intersections) of arbitrary families
of strong monomorphisms (`CategoryTheory.HasWidePullbacksOfStrongMono`). -/
lemma hasWidePullbacksOfStrongMono : HasWidePullbacksOfStrongMono ConvCat.{u} :=
  TopologicalOver.hasWidePullbacksOfStrongMono forgetFunctor.{u}

/-- The category `CategoryTheory.ConvCat` is finitely well-complete
(`CategoryTheory.FinitelyWellComplete`). -/
instance instFinitelyWellComplete : FinitelyWellComplete ConvCat.{u} :=
  TopologicalOver.finitelyWellComplete forgetFunctor.{u}

end ConvCat

end PaperLib.CategoryTheory

end ConvCatTopologicalOver

section DiscreteToEuclideanReal

open CategoryTheory

namespace PaperLib.CategoryTheory.ConvCat

/-- The identity-carrier morphism in `PaperLib.CategoryTheory.ConvCat` from $\mathbb{R}$ equipped
with the discrete topology $\bot$ (via `PaperLib.ConvergenceSpace.ofTopologicalSpace`) to
$\mathbb{R}$ equipped with its standard Euclidean topology (via
`PaperLib.ConvergenceSpace.ofTopologicalSpace`). -/
@[expose] def discreteToEuclideanRealHom :
    @ConvCat.of ℝ (@ConvergenceSpace.ofTopologicalSpace ℝ ⊥) ⟶
      @ConvCat.of ℝ (ConvergenceSpace.ofTopologicalSpace ℝ) :=
  @ConvergenceSpace.ContinuousMap.mk ℝ ℝ
    (@ConvergenceSpace.ofTopologicalSpace ℝ ⊥) (ConvergenceSpace.ofTopologicalSpace ℝ) id
    ((@ConvergenceSpace.isContinuous_ofTopologicalSpace_iff ℝ ℝ ⊥ _ id).mpr continuous_bot)

/-- Unfolding equation for `PaperLib.CategoryTheory.ConvCat.discreteToEuclideanRealHom`. -/
lemma discreteToEuclideanRealHom_def :
    discreteToEuclideanRealHom =
      @ConvergenceSpace.ContinuousMap.mk ℝ ℝ
        (@ConvergenceSpace.ofTopologicalSpace ℝ ⊥) (ConvergenceSpace.ofTopologicalSpace ℝ) id
        ((@ConvergenceSpace.isContinuous_ofTopologicalSpace_iff ℝ ℝ ⊥ _ id).mpr
          continuous_bot) :=
  rfl

/-- Pointwise evaluation of `PaperLib.CategoryTheory.ConvCat.discreteToEuclideanRealHom`. -/
@[simp, grind =]
lemma discreteToEuclideanRealHom_apply (x : ℝ) :
    discreteToEuclideanRealHom x = x :=
  rfl

/-- The identity-carrier morphism `PaperLib.CategoryTheory.ConvCat.discreteToEuclideanRealHom` from
discrete $\mathbb{R}$ to Euclidean $\mathbb{R}$ is a monomorphism (`CategoryTheory.Mono`) in
`PaperLib.CategoryTheory.ConvCat`. -/
theorem mono_discreteToEuclideanRealHom : Mono discreteToEuclideanRealHom := by
  rw [mono_iff_injective, discreteToEuclideanRealHom_def]
  exact Function.injective_id

/-- The identity-carrier morphism `PaperLib.CategoryTheory.ConvCat.discreteToEuclideanRealHom` from
discrete $\mathbb{R}$ to Euclidean $\mathbb{R}$ is an epimorphism (`CategoryTheory.Epi`) in
`PaperLib.CategoryTheory.ConvCat`. -/
theorem epi_discreteToEuclideanRealHom : Epi discreteToEuclideanRealHom := by
  rw [epi_iff_surjective_toFun, discreteToEuclideanRealHom_def]
  exact Function.surjective_id

/-- The identity-carrier morphism `PaperLib.CategoryTheory.ConvCat.discreteToEuclideanRealHom` from
discrete $\mathbb{R}$ to Euclidean $\mathbb{R}$ is not a strong monomorphism
(`CategoryTheory.StrongMono`) in `PaperLib.CategoryTheory.ConvCat`. -/
theorem not_strongMono_discreteToEuclideanRealHom :
    ¬ StrongMono discreteToEuclideanRealHom := by
  intro hs
  have hinit := (strongMono_iff_isInitialMap_and_injective discreteToEuclideanRealHom).mp hs |>.1
  rw [discreteToEuclideanRealHom_def] at hinit
  have hconv : @ConvergenceSpace.Converges ℝ (ConvergenceSpace.ofTopologicalSpace ℝ)
      (Filter.map id (nhds (0 : ℝ))) (id 0) := by
    simpa only [Filter.map_id, id_eq] using ConvergenceSpace.converges_nhds_zero_real
  have hdisc : @ConvergenceSpace.Converges ℝ (@ConvergenceSpace.ofTopologicalSpace ℝ ⊥)
      (nhds (0 : ℝ)) 0 :=
    (hinit (nhds (0 : ℝ)) 0).mp hconv
  have hle : nhds (0 : ℝ) ≤ @nhds ℝ ⊥ 0 :=
    (@ConvergenceSpace.converges_ofTopologicalSpace_iff ℝ ⊥ (nhds (0 : ℝ)) 0).mp hdisc
  have hmem : {(0 : ℝ)} ∈ @nhds ℝ ⊥ 0 :=
    (@isOpen_iff_mem_nhds ℝ ⊥ {(0 : ℝ)}).mp trivial 0 rfl
  obtain ⟨t, ht, hopen, h0⟩ := mem_nhds_iff.mp (hle hmem)
  have heq : t = {(0 : ℝ)} := Set.Subset.antisymm ht (Set.singleton_subset_iff.mpr h0)
  exact not_isOpen_singleton (0 : ℝ) (heq ▸ hopen)

/-- The identity-carrier morphism `PaperLib.CategoryTheory.ConvCat.discreteToEuclideanRealHom` from
discrete $\mathbb{R}$ to Euclidean $\mathbb{R}$ is not an isomorphism (`CategoryTheory.IsIso`) in
`PaperLib.CategoryTheory.ConvCat`. -/
theorem not_isIso_discreteToEuclideanRealHom :
    ¬ IsIso discreteToEuclideanRealHom :=
  fun _ ↦ not_strongMono_discreteToEuclideanRealHom inferInstance

end PaperLib.CategoryTheory.ConvCat

end DiscreteToEuclideanReal
