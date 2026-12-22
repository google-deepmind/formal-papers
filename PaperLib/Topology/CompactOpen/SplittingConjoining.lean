module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Separation.CompletelyRegular

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Splitting and Conjoining Function-Space Topologies

This module develops Arens--Dugundji's theory of splitting (proper) and conjoining (admissible,
jointly continuous) topologies on the space `C(X, Y)` of continuous maps between topological
spaces `X` and `Y`, compares the compact-open topology `ContinuousMap.compactOpen` with the
pointwise topology `PaperLib.ContinuousMap.pointwiseTopology`, establishes the Arens--Dugundji
comparison and uniqueness theorem, and proves the Fox--Arens irrational-endpoint clopen-indicator
obstruction showing that `C(ℚ, ℝ)` admits no topology that is simultaneously splitting and
conjoining.

Recall that in Mathlib's complete lattice `TopologicalSpace α`, `τ₁ ≤ τ₂` means `IsOpen[τ₂] ≤
IsOpen[τ₁]` (`τ₁` refines / is finer than `τ₂`), `⊥` is the discrete topology, and `⊤` is the
indiscrete topology.

## Main declarations

* `PaperLib.ContinuousMap.pointwiseTopology`: the topology of pointwise convergence on `C(X, Y)`,
  induced from `Pi.topologicalSpace` on `X → Y`.
* `PaperLib.ContinuousMap.compactOpen_le_pointwiseTopology`,
  `PaperLib.ContinuousMap.compactOpen_eq_pointwiseTopology_of_forall_isCompact_finite`,
  `PaperLib.ContinuousMap.compactOpen_eq_pointwiseTopology_real_iff`: comparison between the
  compact-open and pointwise topologies, and the Tychonoff characterization of equality via
  finiteness of compact subsets.
* `PaperLib.ContinuousMap.ConvergesContinuously`, `PaperLib.ContinuousMap.splittingTopology`:
  continuous convergence of filters on `C(X, Y)` and the finest splitting topology `τ_split` on
  `C(X, Y)`.
* `PaperLib.ContinuousMap.IsSplittingTopology`, `PaperLib.ContinuousMap.IsConjoiningTopology`:
  splitting and conjoining function-space topologies on `C(X, Y)`, together with filter,
  neighborhood, currying, and lattice closure characterizations, and
  `PaperLib.ContinuousMap.isConjoiningTopology_pointwiseTopology_real_iff`.
* `PaperLib.ContinuousMap.IsConjoiningTopology.le_of_isSplittingTopology`,
  `PaperLib.ContinuousMap.eq_of_isSplittingTopology_of_isConjoiningTopology`,
  `PaperLib.ContinuousMap.IsConjoiningTopology.le_compactOpen`,
  `PaperLib.ContinuousMap.isConjoiningTopology_compactOpen`,
  `PaperLib.ContinuousMap.compactOpen_eq_splittingTopology`: Arens--Dugundji comparison,
  uniqueness, minimality of `compactOpen` among conjoining topologies, and agreement with
  `splittingTopology` for locally compact pairs.
* `PaperLib.ContinuousMap.not_isConjoiningTopology_pointwiseTopology_real_real`,
  `PaperLib.ContinuousMap.not_isSplittingTopology_bot_real_real`,
  `PaperLib.ContinuousMap.not_exists_isSplittingTopology_and_isConjoiningTopology_rat_real`,
  `PaperLib.ContinuousMap.not_isConjoiningTopology_compactOpen_rat_real`: separation witnesses on
  `C(ℝ, ℝ)` and the Fox--Arens obstruction on `C(ℚ, ℝ)`.
-/

public section

open Filter Set TopologicalSpace Topology
open scoped OnePoint

universe u v w

namespace PaperLib.ContinuousMap

/-! ### 1. The Pointwise Topology and Comparison with the Compact-Open Topology -/

section Pointwise

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The topology of pointwise convergence on `C(X, Y)`, induced from the product topology
`Pi.topologicalSpace` on `X → Y` along coercion `(⇑) : C(X, Y) → (X → Y)`. -/
@[expose, instance_reducible]
def pointwiseTopology : TopologicalSpace C(X, Y) :=
  TopologicalSpace.induced (DFunLike.coe : C(X, Y) → X → Y) Pi.topologicalSpace

theorem pointwiseTopology_def :
    (pointwiseTopology : TopologicalSpace C(X, Y)) =
      TopologicalSpace.induced (DFunLike.coe : C(X, Y) → X → Y) Pi.topologicalSpace :=
  rfl

/-- Evaluation subbasic sets `{f : C(X, Y) | f x ∈ U}` for `U` open in `Y` are open in the
pointwise topology. -/
theorem isOpen_pointwiseTopology_of_eval {x : X} {U : Set Y} (hU : IsOpen U) :
    IsOpen[pointwiseTopology] {f : C(X, Y) | f x ∈ U} :=
  isOpen_induced (hU.preimage (continuous_apply x))

/-- Neighborhood filter formula for `PaperLib.ContinuousMap.pointwiseTopology`. -/
theorem nhds_pointwiseTopology (f : C(X, Y)) :
    @nhds C(X, Y) pointwiseTopology f =
      Filter.comap (DFunLike.coe : C(X, Y) → X → Y) (Filter.pi fun x ↦ 𝓝 (f x)) := by
  rw [pointwiseTopology_def, nhds_induced, nhds_pi]

/-- Filter convergence in `PaperLib.ContinuousMap.pointwiseTopology` is pointwise convergence at
every `x : X`. -/
theorem tendsto_pointwiseTopology_iff {α : Type*} {l : Filter α} {F : α → C(X, Y)}
    {f : C(X, Y)} :
    Tendsto F l (@nhds C(X, Y) pointwiseTopology f) ↔
      ∀ x : X, Tendsto (fun a ↦ F a x) l (𝓝 (f x)) := by
  rw [nhds_pointwiseTopology, tendsto_comap_iff, Filter.tendsto_pi]
  rfl

/-- Continuity into `(C(X, Y), pointwiseTopology)` is equivalent to continuity of every point
evaluation `t ↦ g t x`. -/
theorem continuous_pointwiseTopology_iff {T : Type*} [TopologicalSpace T] {g : T → C(X, Y)} :
    @Continuous T C(X, Y) _ pointwiseTopology g ↔ ∀ x : X, Continuous fun t ↦ g t x := by
  rw [pointwiseTopology_def, continuous_induced_rng, continuous_pi_iff]
  rfl

/-- The compact-open topology on `C(X, Y)` refines (is finer than) the pointwise topology. -/
theorem compactOpen_le_pointwiseTopology :
    (_root_.ContinuousMap.compactOpen : TopologicalSpace C(X, Y)) ≤ pointwiseTopology :=
  (continuous_pi fun x ↦ continuous_eval_const x).le_induced

/-- If every compact subset of `X` is finite, then the compact-open topology and the pointwise
topology on `C(X, Y)` coincide. -/
theorem compactOpen_eq_pointwiseTopology_of_forall_isCompact_finite
    (hX : ∀ K : Set X, IsCompact K → K.Finite) :
    (_root_.ContinuousMap.compactOpen : TopologicalSpace C(X, Y)) = pointwiseTopology := by
  refine le_antisymm compactOpen_le_pointwiseTopology ?_
  rw [_root_.ContinuousMap.compactOpen_eq]
  refine le_generateFrom <| forall_mem_image2.2 fun K hK U hU ↦ ?_
  have hEq : {f : C(X, Y) | MapsTo f K U} = ⋂ x ∈ K, {f : C(X, Y) | f x ∈ U} := by
    ext f
    simp [MapsTo]
  rw [hEq]
  let : TopologicalSpace C(X, Y) := pointwiseTopology
  exact (hX K hK).isOpen_biInter fun x _ ↦ isOpen_pointwiseTopology_of_eval hU

end Pointwise

section PointwiseTychonoff

variable {X : Type*} [TopologicalSpace X] [T35Space X]

/-- In a Tychonoff space `X`, given a finite subset `F ⊆ X` and `x₀ ∉ F`, there exists a
continuous real-valued map vanishing on `F` and taking the value `1` at `x₀`. -/
private lemma exists_continuousMap_eq_zero_on_finite_eq_one {F : Set X} (hF : F.Finite) {x₀ : X}
    (hx₀ : x₀ ∉ F) :
    ∃ g : C(X, ℝ), (∀ y ∈ F, g y = 0) ∧ g x₀ = 1 := by
  obtain ⟨φ, hφ_cont, hφx₀, hφF⟩ :=
    CompletelyRegularSpace.completely_regular x₀ F hF.isClosed hx₀
  refine ⟨⟨fun x ↦ 1 - (φ x : ℝ), continuous_const.sub hφ_cont.subtypeVal⟩, fun y hy ↦ ?_, ?_⟩
  · have hy1 : φ y = 1 := hφF hy
    simp [hy1]
  · simp [hφx₀]

/-- On a Tychonoff (`T₃.₅`) space `X`, the compact-open and pointwise topologies on `C(X, ℝ)`
coincide if and only if every compact subset of `X` is finite. -/
theorem compactOpen_eq_pointwiseTopology_real_iff :
    (_root_.ContinuousMap.compactOpen : TopologicalSpace C(X, ℝ)) = pointwiseTopology ↔
      ∀ K : Set X, IsCompact K → K.Finite := by
  refine ⟨fun heq K hK ↦ ?_, compactOpen_eq_pointwiseTopology_of_forall_isCompact_finite⟩
  let f₀ : C(X, ℝ) := _root_.ContinuousMap.const X 0
  let W : Set C(X, ℝ) := {g : C(X, ℝ) | MapsTo g K (Iio (1 : ℝ))}
  have hW_open : IsOpen[pointwiseTopology] W := by
    rw [← heq]
    exact _root_.ContinuousMap.isOpen_setOfPred_mapsTo hK isOpen_Iio
  have hf₀W : f₀ ∈ W := fun _ _ ↦ zero_lt_one
  have hW_nhds : W ∈ @nhds C(X, ℝ) pointwiseTopology f₀ :=
    @IsOpen.mem_nhds C(X, ℝ) pointwiseTopology f₀ W hW_open hf₀W
  rw [nhds_pointwiseTopology, mem_comap] at hW_nhds
  obtain ⟨P, hP, hPW⟩ := hW_nhds
  obtain ⟨F, hF, t, ht, hFP⟩ := Filter.mem_pi.mp hP
  refine hF.subset fun x₀ hx₀K ↦ ?_
  by_contra hx₀F
  obtain ⟨g, hgF, hgx₀⟩ := exists_continuousMap_eq_zero_on_finite_eq_one hF hx₀F
  have hg_mem : (g : X → ℝ) ∈ F.pi t := fun y hy ↦ by
    rw [hgF y hy]
    exact mem_of_mem_nhds (ht y)
  have hgx₀_lt : g x₀ < 1 := hPW (hFP hg_mem) hx₀K
  linarith

end PointwiseTychonoff

/-! ### 2. Continuous Convergence and the Finest Splitting Topology -/

section ConvergesContinuously

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A filter `ℱ` on `C(X, Y)` converges continuously to `f : C(X, Y)` if for every `x : X`, the
evaluation map `(g, y) ↦ g y` sends `ℱ ×ˢ 𝓝 x` into `𝓝 (f x)`. -/
@[expose]
def ConvergesContinuously (ℱ : Filter C(X, Y)) (f : C(X, Y)) : Prop :=
  ∀ x : X, Filter.Tendsto (fun p : C(X, Y) × X ↦ p.1 p.2) (ℱ ×ˢ 𝓝 x) (𝓝 (f x))

theorem convergesContinuously_def (ℱ : Filter C(X, Y)) (f : C(X, Y)) :
    ConvergesContinuously ℱ f =
      ∀ x : X, Filter.Tendsto (fun p : C(X, Y) × X ↦ p.1 p.2) (ℱ ×ˢ 𝓝 x) (𝓝 (f x)) :=
  rfl

@[grind =]
theorem convergesContinuously_iff {ℱ : Filter C(X, Y)} {f : C(X, Y)} :
    ConvergesContinuously ℱ f ↔
      ∀ x : X, Filter.Tendsto (fun p : C(X, Y) × X ↦ p.1 p.2) (ℱ ×ˢ 𝓝 x) (𝓝 (f x)) :=
  Iff.rfl

@[simp]
theorem convergesContinuously_bot (f : C(X, Y)) :
    ConvergesContinuously (⊥ : Filter C(X, Y)) f := fun x ↦ by
  rw [Filter.bot_prod]
  exact tendsto_bot

@[simp]
theorem convergesContinuously_pure (f : C(X, Y)) :
    ConvergesContinuously (pure f) f := fun x ↦ by
  rw [Filter.pure_prod, tendsto_map'_iff]
  exact f.continuous.tendsto x

/-- Continuous convergence is antitonic (upward-closed for coarser filters) in the filter
argument. -/
theorem ConvergesContinuously.mono_left {ℱ₁ ℱ₂ : Filter C(X, Y)} {f : C(X, Y)} (h : ℱ₁ ≤ ℱ₂)
    (h₂ : ConvergesContinuously ℱ₂ f) :
    ConvergesContinuously ℱ₁ f := fun x ↦
  (h₂ x).mono_left (Filter.prod_mono_left (𝓝 x) h)

/-- Binary suprema of filters converging continuously to `f` converge continuously to `f`. -/
theorem ConvergesContinuously.sup {ℱ₁ ℱ₂ : Filter C(X, Y)} {f : C(X, Y)}
    (h₁ : ConvergesContinuously ℱ₁ f) (h₂ : ConvergesContinuously ℱ₂ f) :
    ConvergesContinuously (ℱ₁ ⊔ ℱ₂) f := fun x ↦ by
  rw [Filter.sup_prod]
  exact tendsto_sup.mpr ⟨h₁ x, h₂ x⟩

/-- For any topological space `T` and map `g : T → C(X, Y)`, continuity of the uncurried map
`(t, x) ↦ g t x` is equivalent to continuous convergence of `Filter.map g (𝓝 t)` to `g t` at
every `t : T`. -/
theorem continuous_uncurry_iff_convergesContinuously {T : Type*} [TopologicalSpace T]
    {g : T → C(X, Y)} :
    Continuous (Function.uncurry fun t x ↦ g t x) ↔
      ∀ t : T, ConvergesContinuously (Filter.map g (𝓝 t)) (g t) := by
  rw [continuous_iff_continuousAt, Prod.forall]
  refine forall_congr' fun t ↦ forall_congr' fun x ↦ ?_
  rw [ContinuousAt, nhds_prod_eq, Filter.prod_map_left, tendsto_map'_iff]
  rfl

/-- The finest splitting topology `τ_split` on `C(X, Y)`, whose open sets are the subsets
`W ⊆ C(X, Y)` belonging to every filter that converges continuously to an element of `W`. -/
@[expose, instance_reducible]
def splittingTopology : TopologicalSpace C(X, Y) where
  IsOpen W := ∀ f ∈ W, ∀ ⦃ℱ : Filter C(X, Y)⦄, ConvergesContinuously ℱ f → W ∈ ℱ
  isOpen_univ _ _ _ _ := univ_mem
  isOpen_inter _ _ h₁ h₂ f hf _ hℱ := inter_mem (h₁ f hf.1 hℱ) (h₂ f hf.2 hℱ)
  isOpen_sUnion := by
    rintro _ hS f ⟨W, hWS, hfW⟩ _ hℱ
    exact mem_of_superset (hS W hWS f hfW hℱ) (subset_sUnion_of_mem hWS)

theorem isOpen_splittingTopology_iff {W : Set C(X, Y)} :
    IsOpen[splittingTopology] W ↔
      ∀ f ∈ W, ∀ ⦃ℱ : Filter C(X, Y)⦄, ConvergesContinuously ℱ f → W ∈ ℱ := by
  rfl

end ConvergesContinuously

/-! ### 3. Splitting and Conjoining Topologies -/

section SplittingConjoining

/-- A topology `τ` on `C(X, Y)` is *splitting* (or *proper*) if for every topological space `T`
and map `g : T → C(X, Y)` with continuous uncurried map `T × X → Y`, `g` is continuous into
`(C(X, Y), τ)`. Quantifying `T` over `Type (max u v)` avoids unbound universe parameters while
remaining equivalent to full universe polymorphism via
`PaperLib.ContinuousMap.IsSplittingTopology.continuous_of_continuous_uncurry`. -/
@[expose]
def IsSplittingTopology {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (τ : TopologicalSpace C(X, Y)) : Prop :=
  ∀ ⦃T : Type (max u v)⦄ [tT : TopologicalSpace T] (g : T → C(X, Y)),
    Continuous (Function.uncurry fun t x ↦ g t x) → @Continuous T C(X, Y) tT τ g

theorem isSplittingTopology_def {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (τ : TopologicalSpace C(X, Y)) :
    IsSplittingTopology τ =
      ∀ ⦃T : Type (max u v)⦄ [tT : TopologicalSpace T] (g : T → C(X, Y)),
        Continuous (Function.uncurry fun t x ↦ g t x) → @Continuous T C(X, Y) tT τ g :=
  rfl

/-- Filter characterization of splitting topologies: `τ` is splitting if and only if every filter
`ℱ` converging continuously to `f` is finer than the `τ`-neighborhood filter of `f`. -/
theorem isSplittingTopology_iff_convergesContinuously {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {τ : TopologicalSpace C(X, Y)} :
    IsSplittingTopology τ ↔
      ∀ ⦃f : C(X, Y)⦄ ⦃ℱ : Filter C(X, Y)⦄,
        ConvergesContinuously ℱ f → ℱ ≤ @nhds C(X, Y) τ f := by
  refine ⟨fun hτ f₀ ℱ hℱ ↦ ?_, fun h T tT g hg ↦ ?_⟩
  · let σ : TopologicalSpace C(X, Y) := nhdsAdjoint f₀ ℱ
    have h_uncurry : @Continuous (C(X, Y) × X) Y (@instTopologicalSpaceProd C(X, Y) X σ _) _
        (Function.uncurry fun t x ↦ id t x) := by
      rw [@continuous_uncurry_iff_convergesContinuously X Y _ _ C(X, Y) σ id]
      intro h
      rw [Filter.map_id]
      dsimp only [id]
      rcases eq_or_ne h f₀ with rfl | hh
      · rw [nhds_nhdsAdjoint_same]
        exact (convergesContinuously_pure h).sup hℱ
      · rw [nhds_nhdsAdjoint_of_ne ℱ hh]
        exact convergesContinuously_pure h
    have hid : @Continuous C(X, Y) C(X, Y) σ τ id := @hτ C(X, Y) σ id h_uncurry
    exact (gc_nhds f₀ ℱ τ).mp ((@continuous_id_iff_le C(X, Y) σ τ).mp hid)
  · rw [@continuous_iff_continuousAt T C(X, Y) tT τ]
    intro t
    exact h ((@continuous_uncurry_iff_convergesContinuously X Y _ _ T tT g).mp hg t)

/-- Order characterization of splitting topologies: `τ` is splitting if and only if
`splittingTopology` refines `τ` (`splittingTopology ≤ τ`). -/
theorem isSplittingTopology_iff_splittingTopology_le {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {τ : TopologicalSpace C(X, Y)} :
    IsSplittingTopology τ ↔ splittingTopology ≤ τ := by
  rw [isSplittingTopology_iff_convergesContinuously, TopologicalSpace.le_def]
  refine ⟨fun h W hW f hfW ℱ hℱ ↦ h hℱ (@IsOpen.mem_nhds C(X, Y) τ f W hW hfW),
    fun h f ℱ hℱ s hs ↦ ?_⟩
  obtain ⟨W, hWs, hWopen, hfW⟩ := (@mem_nhds_iff C(X, Y) τ f s).mp hs
  exact mem_of_superset (isOpen_splittingTopology_iff.mp (h W hWopen) f hfW hℱ) hWs

/-- Universe-polymorphic currying property of splitting topologies for parameter spaces `T` in an
arbitrary universe `w`. -/
theorem IsSplittingTopology.continuous_of_continuous_uncurry {X : Type u} {Y : Type v}
    {T : Type w} [TopologicalSpace X] [TopologicalSpace Y] [tT : TopologicalSpace T]
    {τ : TopologicalSpace C(X, Y)} (hτ : IsSplittingTopology τ) (g : T → C(X, Y))
    (hg : Continuous (Function.uncurry fun t x ↦ g t x)) :
    @Continuous T C(X, Y) tT τ g := by
  rw [@continuous_iff_continuousAt T C(X, Y) tT τ]
  intro t
  exact isSplittingTopology_iff_convergesContinuously.mp hτ
    (continuous_uncurry_iff_convergesContinuously.mp hg t)

/-- `PaperLib.ContinuousMap.splittingTopology` is itself a splitting topology on `C(X, Y)`. -/
@[simp]
theorem isSplittingTopology_splittingTopology {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] :
    IsSplittingTopology (splittingTopology : TopologicalSpace C(X, Y)) :=
  isSplittingTopology_iff_splittingTopology_le.mpr le_rfl

/-- The indiscrete topology `⊤` on `C(X, Y)` is splitting. -/
@[simp]
theorem isSplittingTopology_top {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    IsSplittingTopology (⊤ : TopologicalSpace C(X, Y)) :=
  isSplittingTopology_iff_splittingTopology_le.mpr le_top

/-- Any topology coarser than a splitting topology (`τ₁ ≤ τ₂`) is splitting. -/
theorem IsSplittingTopology.mono {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {τ₁ τ₂ : TopologicalSpace C(X, Y)} (h : τ₁ ≤ τ₂) (h₁ : IsSplittingTopology τ₁) :
    IsSplittingTopology τ₂ :=
  isSplittingTopology_iff_splittingTopology_le.mpr
    ((isSplittingTopology_iff_splittingTopology_le.mp h₁).trans h)

/-- The supremum (`sSup`, intersection of open-set collections) of a nonempty family of splitting
topologies is splitting. -/
theorem isSplittingTopology_sSup {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set (TopologicalSpace C(X, Y))} (hS : S.Nonempty)
    (h : ∀ τ ∈ S, IsSplittingTopology τ) :
    IsSplittingTopology (sSup S) := by
  obtain ⟨τ₀, hτ₀⟩ := hS
  exact (h τ₀ hτ₀).mono (le_sSup hτ₀)

/-- The indexed supremum (`iSup`, intersection of open-set collections) of a nonempty indexed
family of splitting topologies is splitting. -/
theorem isSplittingTopology_iSup {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Sort*} [Nonempty ι] {τ : ι → TopologicalSpace C(X, Y)}
    (h : ∀ i, IsSplittingTopology (τ i)) :
    IsSplittingTopology (⨆ i, τ i) :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  (h i₀).mono (le_iSup τ i₀)

/-- Arbitrary infima (`sInf`, topologies generated by unions of open-set collections) of splitting
topologies are splitting, since `splittingTopology` is a lower bound of all splitting topologies. -/
theorem isSplittingTopology_sInf {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set (TopologicalSpace C(X, Y))} (h : ∀ τ ∈ S, IsSplittingTopology τ) :
    IsSplittingTopology (sInf S) :=
  isSplittingTopology_iff_splittingTopology_le.mpr <|
    le_sInf fun τ hτ ↦ isSplittingTopology_iff_splittingTopology_le.mp (h τ hτ)

/-- Arbitrary indexed infima (`iInf`) of splitting topologies are splitting. -/
theorem isSplittingTopology_iInf {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Sort*} {τ : ι → TopologicalSpace C(X, Y)} (h : ∀ i, IsSplittingTopology (τ i)) :
    IsSplittingTopology (⨅ i, τ i) :=
  isSplittingTopology_iff_splittingTopology_le.mpr <|
    le_iInf fun i ↦ isSplittingTopology_iff_splittingTopology_le.mp (h i)

/-- The compact-open topology on `C(X, Y)` is unconditionally splitting. -/
@[simp]
theorem isSplittingTopology_compactOpen {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    IsSplittingTopology (_root_.ContinuousMap.compactOpen : TopologicalSpace C(X, Y)) :=
  fun _ _ g hg ↦ _root_.ContinuousMap.continuous_of_continuous_uncurry g hg

/-- The pointwise topology on `C(X, Y)` is unconditionally splitting. -/
@[simp]
theorem isSplittingTopology_pointwiseTopology {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] :
    IsSplittingTopology (pointwiseTopology : TopologicalSpace C(X, Y)) :=
  isSplittingTopology_compactOpen.mono compactOpen_le_pointwiseTopology

/-- A topology `τ` on `C(X, Y)` is *conjoining* (or *admissible*, or *jointly continuous*) if the
evaluation map `(f, x) ↦ f x` is continuous on `(C(X, Y), τ) × X`. -/
@[expose]
def IsConjoiningTopology {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (τ : TopologicalSpace C(X, Y)) : Prop :=
  @Continuous (C(X, Y) × X) Y (@instTopologicalSpaceProd C(X, Y) X τ _) _ fun p ↦ p.1 p.2

theorem isConjoiningTopology_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (τ : TopologicalSpace C(X, Y)) :
    IsConjoiningTopology τ =
      @Continuous (C(X, Y) × X) Y (@instTopologicalSpaceProd C(X, Y) X τ _) _ fun p ↦ p.1 p.2 :=
  rfl

@[grind =]
theorem isConjoiningTopology_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {τ : TopologicalSpace C(X, Y)} :
    IsConjoiningTopology τ ↔
      @Continuous (C(X, Y) × X) Y (@instTopologicalSpaceProd C(X, Y) X τ _) _ fun p ↦ p.1 p.2 :=
  Iff.rfl

/-- Filter characterization of conjoining topologies: `τ` is conjoining if and only if for every
`f : C(X, Y)`, its `τ`-neighborhood filter `@nhds C(X, Y) τ f` converges continuously to `f`. -/
theorem isConjoiningTopology_iff_convergesContinuously_nhds {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {τ : TopologicalSpace C(X, Y)} :
    IsConjoiningTopology τ ↔ ∀ f : C(X, Y), ConvergesContinuously (@nhds C(X, Y) τ f) f := by
  simpa only [IsConjoiningTopology, Function.uncurry_def, Filter.map_id, id_eq] using
    (@continuous_uncurry_iff_convergesContinuously X Y _ _ C(X, Y) τ id)

/-- Universe-polymorphic uncurrying property of conjoining topologies for parameter spaces `T` in
any universe `w`. -/
theorem IsConjoiningTopology.continuous_uncurry {X : Type u} {Y : Type v} {T : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [tT : TopologicalSpace T]
    {τ : TopologicalSpace C(X, Y)} (hτ : IsConjoiningTopology τ) {g : T → C(X, Y)}
    (hg : @Continuous T C(X, Y) tT τ g) :
    Continuous (Function.uncurry fun t x ↦ g t x) := by
  let : TopologicalSpace C(X, Y) := τ
  have hg' : Continuous g := hg
  have hτ' : Continuous (fun p : C(X, Y) × X ↦ p.1 p.2) := hτ
  exact hτ'.comp (hg'.prodMap continuous_id)

/-- Universal uncurrying characterization of conjoining topologies. -/
theorem isConjoiningTopology_iff_continuous_uncurry {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {τ : TopologicalSpace C(X, Y)} :
    IsConjoiningTopology τ ↔
      ∀ ⦃T : Type (max u v)⦄ [tT : TopologicalSpace T] (g : T → C(X, Y)),
        @Continuous T C(X, Y) tT τ g → Continuous (Function.uncurry fun t x ↦ g t x) :=
  ⟨fun hτ _ _ _ hg ↦ hτ.continuous_uncurry hg,
    fun h ↦ @h C(X, Y) τ id (@continuous_id C(X, Y) τ)⟩

/-- The discrete topology `⊥` on `C(X, Y)` is unconditionally conjoining. -/
@[simp]
theorem isConjoiningTopology_bot {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    IsConjoiningTopology (⊥ : TopologicalSpace C(X, Y)) := by
  rw [isConjoiningTopology_iff_convergesContinuously_nhds]
  intro f
  have hnhds : @nhds C(X, Y) ⊥ f = pure f :=
    congrFun (@nhds_discrete C(X, Y) ⊥ (discreteTopology_bot _)) f
  rw [hnhds]
  exact convergesContinuously_pure f

/-- Any topology finer than a conjoining topology (`τ₁ ≤ τ₂`) is conjoining. -/
theorem IsConjoiningTopology.mono {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {τ₁ τ₂ : TopologicalSpace C(X, Y)} (h : τ₁ ≤ τ₂) (h₂ : IsConjoiningTopology τ₂) :
    IsConjoiningTopology τ₁ := by
  rw [isConjoiningTopology_iff_convergesContinuously_nhds] at h₂ ⊢
  exact fun f ↦ (h₂ f).mono_left (nhds_mono h)

/-- On a Tychonoff (`T₃.₅`) space `X`, the pointwise topology on `C(X, ℝ)` is conjoining if and
only if `X` carries the discrete topology. -/
theorem isConjoiningTopology_pointwiseTopology_real_iff {X : Type*} [TopologicalSpace X]
    [T35Space X] :
    IsConjoiningTopology (pointwiseTopology : TopologicalSpace C(X, ℝ)) ↔ DiscreteTopology X := by
  refine ⟨fun hconj ↦ ?_, fun hdisc ↦ ?_⟩
  · rw [discreteTopology_iff_isOpen_singleton]
    intro x₀
    let f₀ : C(X, ℝ) := _root_.ContinuousMap.const X 0
    have hev : Filter.Tendsto (fun p : C(X, ℝ) × X ↦ p.1 p.2)
        (@nhds C(X, ℝ) pointwiseTopology f₀ ×ˢ 𝓝 x₀) (𝓝 (0 : ℝ)) :=
      isConjoiningTopology_iff_convergesContinuously_nhds.mp hconj f₀ x₀
    have hmem : (fun p : C(X, ℝ) × X ↦ p.1 p.2) ⁻¹' Iio (1 : ℝ) ∈
        @nhds C(X, ℝ) pointwiseTopology f₀ ×ˢ 𝓝 x₀ :=
      hev (Iio_mem_nhds zero_lt_one)
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hmem
    obtain ⟨V, hVB, hVopen, hx₀V⟩ := mem_nhds_iff.mp hB
    rw [nhds_pointwiseTopology, mem_comap] at hA
    obtain ⟨P, hP, hPA⟩ := hA
    obtain ⟨F, hF, t, ht, hFP⟩ := Filter.mem_pi.mp hP
    have hVF : V ⊆ F := fun x hxV ↦ by
      by_contra hxF
      obtain ⟨g, hgF, hgx⟩ := exists_continuousMap_eq_zero_on_finite_eq_one hF hxF
      have hgP : (g : X → ℝ) ∈ F.pi t := fun y hy ↦ by
        rw [hgF y hy]
        exact mem_of_mem_nhds (ht y)
      have hgx_lt : g x < 1 := by
        simpa [mem_preimage, mem_Iio] using hAB (mk_mem_prod (hPA (hFP hgP)) (hVB hxV))
      linarith
    have hEq : ({x₀} : Set X) = V ∩ (F \ {x₀})ᶜ := by
      ext y
      simp only [mem_singleton_iff, mem_inter_iff, mem_compl_iff, Set.mem_sdiff, not_and, not_not]
      exact ⟨fun hy ↦ ⟨hy.symm ▸ hx₀V, fun _ ↦ hy⟩, fun ⟨hyV, hyF⟩ ↦ hyF (hVF hyV)⟩
    rw [hEq]
    exact hVopen.inter hF.sdiff.isClosed.isOpen_compl
  · rw [isConjoiningTopology_iff_convergesContinuously_nhds]
    intro f x₀
    have hnx : 𝓝 x₀ = pure x₀ := congrFun (nhds_discrete X) x₀
    rw [hnx, Filter.prod_pure, tendsto_map'_iff]
    have hopen : ∀ U, IsOpen U → f x₀ ∈ U →
        {g : C(X, ℝ) | g x₀ ∈ U} ∈ @nhds C(X, ℝ) pointwiseTopology f := fun U hU hfx₀ ↦
      @IsOpen.mem_nhds C(X, ℝ) pointwiseTopology f _ (isOpen_pointwiseTopology_of_eval hU) hfx₀
    exact (nhds_basis_opens (f x₀)).tendsto_right_iff.mpr fun U ⟨hfx₀, hU⟩ ↦ hopen U hU hfx₀

end SplittingConjoining

/-! ### 4. Arens--Dugundji Comparison and Uniqueness Theorem -/

section ArensDugundji

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Arens--Dugundji comparison**: every conjoining topology `τ₂` on `C(X, Y)` refines (is finer
than) every splitting topology `τ₁` on `C(X, Y)` (`τ₂ ≤ τ₁`). -/
theorem IsConjoiningTopology.le_of_isSplittingTopology {τ₁ τ₂ : TopologicalSpace C(X, Y)}
    (h₂ : IsConjoiningTopology τ₂) (h₁ : IsSplittingTopology τ₁) :
    τ₂ ≤ τ₁ :=
  (@continuous_id_iff_le C(X, Y) τ₂ τ₁).mp (h₁.continuous_of_continuous_uncurry id h₂)

/-- **Arens--Dugundji uniqueness**: `C(X, Y)` admits at most one topology that is simultaneously
splitting and conjoining. -/
theorem eq_of_isSplittingTopology_of_isConjoiningTopology {τ₁ τ₂ : TopologicalSpace C(X, Y)}
    (hs₁ : IsSplittingTopology τ₁) (hc₁ : IsConjoiningTopology τ₁)
    (hs₂ : IsSplittingTopology τ₂) (hc₂ : IsConjoiningTopology τ₂) :
    τ₁ = τ₂ :=
  le_antisymm (hc₁.le_of_isSplittingTopology hs₂) (hc₂.le_of_isSplittingTopology hs₁)

/-- Any topology `τ` on `C(X, Y)` that is both splitting and conjoining equals
`PaperLib.ContinuousMap.splittingTopology`. -/
theorem eq_splittingTopology_of_isSplittingTopology_of_isConjoiningTopology
    {τ : TopologicalSpace C(X, Y)} (hs : IsSplittingTopology τ) (hc : IsConjoiningTopology τ) :
    τ = splittingTopology :=
  le_antisymm (hc.le_of_isSplittingTopology isSplittingTopology_splittingTopology)
    (isSplittingTopology_iff_splittingTopology_le.mp hs)

/-- Any topology `τ` that is both splitting and conjoining is the coarsest conjoining topology on
`C(X, Y)` (`IsGreatest` in Mathlib's refinement order `≤`). -/
theorem isGreatest_conjoining_of_isSplittingTopology_of_isConjoiningTopology
    {τ : TopologicalSpace C(X, Y)} (hs : IsSplittingTopology τ) (hc : IsConjoiningTopology τ) :
    IsGreatest {σ : TopologicalSpace C(X, Y) | IsConjoiningTopology σ} τ :=
  ⟨hc, fun _ hσ ↦ hσ.le_of_isSplittingTopology hs⟩

/-- Any topology `τ` that is both splitting and conjoining is the finest splitting topology on
`C(X, Y)` (`IsLeast` in Mathlib's refinement order `≤`). -/
theorem isLeast_splitting_of_isSplittingTopology_of_isConjoiningTopology
    {τ : TopologicalSpace C(X, Y)} (hs : IsSplittingTopology τ) (hc : IsConjoiningTopology τ) :
    IsLeast {σ : TopologicalSpace C(X, Y) | IsSplittingTopology σ} τ :=
  ⟨hs, fun _ hσ ↦ hc.le_of_isSplittingTopology hσ⟩

/-- Every conjoining topology on `C(X, Y)` refines the compact-open topology. -/
theorem IsConjoiningTopology.le_compactOpen {τ : TopologicalSpace C(X, Y)}
    (h : IsConjoiningTopology τ) :
    τ ≤ _root_.ContinuousMap.compactOpen :=
  h.le_of_isSplittingTopology isSplittingTopology_compactOpen

/-- The compact-open topology on `C(X, Y)` is conjoining if and only if it is the unique topology
on `C(X, Y)` that is simultaneously splitting and conjoining. -/
theorem isConjoiningTopology_compactOpen_iff_unique :
    IsConjoiningTopology (_root_.ContinuousMap.compactOpen : TopologicalSpace C(X, Y)) ↔
      IsSplittingTopology (_root_.ContinuousMap.compactOpen : TopologicalSpace C(X, Y)) ∧
        IsConjoiningTopology (_root_.ContinuousMap.compactOpen : TopologicalSpace C(X, Y)) ∧
        ∀ τ : TopologicalSpace C(X, Y),
          IsSplittingTopology τ → IsConjoiningTopology τ → τ = _root_.ContinuousMap.compactOpen :=
  ⟨fun hc ↦ ⟨isSplittingTopology_compactOpen, hc, fun _ hs' hc' ↦
      eq_of_isSplittingTopology_of_isConjoiningTopology hs' hc'
        isSplittingTopology_compactOpen hc⟩,
    fun h ↦ h.2.1⟩

/-- For any locally compact pair `(X, Y)` (in particular whenever `X` is locally compact), the
compact-open topology on `C(X, Y)` is conjoining. -/
theorem isConjoiningTopology_compactOpen [LocallyCompactPair X Y] :
    IsConjoiningTopology (_root_.ContinuousMap.compactOpen : TopologicalSpace C(X, Y)) :=
  continuous_eval

/-- For any locally compact pair `(X, Y)`, the compact-open topology coincides with the finest
splitting topology `PaperLib.ContinuousMap.splittingTopology`. -/
theorem compactOpen_eq_splittingTopology [LocallyCompactPair X Y] :
    (_root_.ContinuousMap.compactOpen : TopologicalSpace C(X, Y)) = splittingTopology :=
  eq_splittingTopology_of_isSplittingTopology_of_isConjoiningTopology
    isSplittingTopology_compactOpen isConjoiningTopology_compactOpen

end ArensDugundji

/-! ### 5. Separation on `C(ℝ, ℝ)` and the Fox--Arens Obstruction on `C(ℚ, ℝ)` -/

section SeparationAndObstruction

/-- On `C(ℝ, ℝ)`, `compactOpen` is splitting. -/
theorem isSplittingTopology_compactOpen_real_real :
    IsSplittingTopology (_root_.ContinuousMap.compactOpen : TopologicalSpace C(ℝ, ℝ)) :=
  isSplittingTopology_compactOpen

/-- On `C(ℝ, ℝ)`, `compactOpen` is conjoining. -/
theorem isConjoiningTopology_compactOpen_real_real :
    IsConjoiningTopology (_root_.ContinuousMap.compactOpen : TopologicalSpace C(ℝ, ℝ)) :=
  isConjoiningTopology_compactOpen

/-- On `C(ℝ, ℝ)`, the pointwise topology is not conjoining. -/
theorem not_isConjoiningTopology_pointwiseTopology_real_real :
    ¬ IsConjoiningTopology (pointwiseTopology : TopologicalSpace C(ℝ, ℝ)) := by
  rw [isConjoiningTopology_pointwiseTopology_real_iff]
  intro hdisc
  exact Icc_infinite (zero_lt_one : (0 : ℝ) < 1) isCompact_Icc.finite_of_discrete

/-- On `C(ℝ, ℝ)`, the pointwise topology is strictly coarser than the compact-open topology. -/
theorem pointwiseTopology_ne_compactOpen_real_real :
    (pointwiseTopology : TopologicalSpace C(ℝ, ℝ)) ≠ _root_.ContinuousMap.compactOpen := by
  intro heq
  exact Icc_infinite (zero_lt_one : (0 : ℝ) < 1)
    ((compactOpen_eq_pointwiseTopology_real_iff.mp heq.symm) _ isCompact_Icc)

/-- On `C(ℝ, ℝ)`, the discrete topology `⊥` is not splitting. -/
theorem not_isSplittingTopology_bot_real_real :
    ¬ IsSplittingTopology (⊥ : TopologicalSpace C(ℝ, ℝ)) := by
  intro hsplit
  let g : ℝ → C(ℝ, ℝ) := fun t ↦ ⟨fun x ↦ t + x, continuous_const.add continuous_id⟩
  have hg_uncurry : Continuous (Function.uncurry fun t x ↦ g t x) := continuous_add
  have hg_cont : @Continuous ℝ C(ℝ, ℝ) _ ⊥ g :=
    hsplit.continuous_of_continuous_uncurry g hg_uncurry
  have hpre : IsOpen (g ⁻¹' {g 0}) :=
    @Continuous.isOpen_preimage ℝ C(ℝ, ℝ) _ ⊥ g hg_cont {g 0} trivial
  have hpre_eq : g ⁻¹' {g 0} = {(0 : ℝ)} := by
    ext t
    simp only [mem_preimage, mem_singleton_iff]
    refine ⟨fun ht ↦ ?_, fun ht ↦ ht ▸ rfl⟩
    have h0 : g t 0 = g 0 0 := DFunLike.congr_fun ht 0
    simpa [g] using h0
  rw [hpre_eq, Metric.isOpen_iff] at hpre
  obtain ⟨ε, hε, hball⟩ := hpre 0 (mem_singleton 0)
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hzero : ε / 2 = 0 := mem_singleton_iff.mp (hball hmem)
  linarith

/-- The lattice `TopologicalSpace C(ℝ, ℝ)` is nontrivial, witnessed by the distinct pointwise and
compact-open topologies. -/
scoped instance instNontrivialTopologicalSpaceContinuousMapReal :
    Nontrivial (TopologicalSpace C(ℝ, ℝ)) :=
  ⟨⟨pointwiseTopology, _root_.ContinuousMap.compactOpen,
    pointwiseTopology_ne_compactOpen_real_real⟩⟩

/-- Non-vacuity and non-tautology witness on `[Nontrivial (TopologicalSpace C(ℝ, ℝ))]` for
`PaperLib.ContinuousMap.IsSplittingTopology`. -/
theorem exists_isSplittingTopology_and_not_isSplittingTopology_real :
    (∃ τ : TopologicalSpace C(ℝ, ℝ), IsSplittingTopology τ) ∧
      ∃ τ : TopologicalSpace C(ℝ, ℝ), ¬ IsSplittingTopology τ :=
  ⟨⟨_root_.ContinuousMap.compactOpen, isSplittingTopology_compactOpen⟩,
    ⟨⊥, not_isSplittingTopology_bot_real_real⟩⟩

/-- Non-vacuity and non-tautology witness on `[Nontrivial (TopologicalSpace C(ℝ, ℝ))]` for
`PaperLib.ContinuousMap.IsConjoiningTopology`. -/
theorem exists_isConjoiningTopology_and_not_isConjoiningTopology_real :
    (∃ τ : TopologicalSpace C(ℝ, ℝ), IsConjoiningTopology τ) ∧
      ∃ τ : TopologicalSpace C(ℝ, ℝ), ¬ IsConjoiningTopology τ :=
  ⟨⟨_root_.ContinuousMap.compactOpen, isConjoiningTopology_compactOpen⟩,
    ⟨pointwiseTopology, not_isConjoiningTopology_pointwiseTopology_real_real⟩⟩

/-- **Fox--Arens rational obstruction**: there exists no topology on `C(ℚ, ℝ)` that is
simultaneously splitting and conjoining. -/
theorem not_exists_isSplittingTopology_and_isConjoiningTopology_rat_real :
    ¬ ∃ τ : TopologicalSpace C(ℚ, ℝ), IsSplittingTopology τ ∧ IsConjoiningTopology τ := by
  rintro ⟨τ, hsplit, hconj⟩
  let f₀ : C(ℚ, ℝ) := _root_.ContinuousMap.const ℚ 0
  have hev : Filter.Tendsto (fun p : C(ℚ, ℝ) × ℚ ↦ p.1 p.2)
      (@nhds C(ℚ, ℝ) τ f₀ ×ˢ 𝓝 (0 : ℚ)) (𝓝 (0 : ℝ)) :=
    isConjoiningTopology_iff_convergesContinuously_nhds.mp hconj f₀ 0
  obtain ⟨W, hW, U, hU, hWU⟩ :=
    Filter.mem_prod_iff.mp (hev (Iio_mem_nhds zero_lt_one))
  obtain ⟨δ, hδ, hballU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨k, hk⟩ := exists_nat_gt (√2 / δ)
  let m : ℕ := k + 2
  have hm_ne : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  let b : ℝ := √2 / m
  have hb_pos : 0 < b := div_pos hsqrt2_pos hm_pos
  have hb_lt_δ : b < δ := by
    have hkm : (k : ℝ) < m := by exact_mod_cast (by omega : k < m)
    have h1 : √2 / δ < m := hk.trans hkm
    have h2 : √2 < m * δ := (div_lt_iff₀ hδ).mp h1
    exact (div_lt_iff₀ hm_pos).mpr (by linarith)
  have hb_irr : Irrational b := irrational_sqrt_two.div_natCast hm_ne
  let r : ℕ → ℚ := fun n ↦ ((n : ℚ) + 1) / ((n : ℚ) + 2)
  let a : ℕ → ℝ := fun n ↦ (r n : ℝ) * b
  have ha_irr : ∀ n : ℕ, Irrational (a n) := fun n ↦ by
    have hr_pos : (0 : ℚ) < r n := by positivity
    exact hb_irr.ratCast_mul hr_pos.ne'
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by
    have hr_pos : (0 : ℝ) < (r n : ℝ) := by exact_mod_cast (by positivity : (0 : ℚ) < r n)
    exact mul_pos hr_pos hb_pos
  have hb_sub_a : ∀ n : ℕ, b - a n = b / ((n : ℝ) + 2) := fun n ↦ by
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    dsimp [a, r]
    push_cast
    field_simp [hn2]
    ring
  have ha_lt_b : ∀ n : ℕ, a n < b := fun n ↦ by
    have hdiff : 0 < b - a n := by
      rw [hb_sub_a n]
      positivity
    linarith
  let A : ℕ → Set ℚ := fun n ↦ {q : ℚ | a n < (q : ℝ) ∧ (q : ℝ) < b}
  have hA_clopen : ∀ n : ℕ, IsClopen (A n) := fun n ↦ by
    have hopen : IsOpen (A n) := isOpen_Ioo.preimage Rat.continuous_coe_real
    have hEq : A n = ((↑) : ℚ → ℝ) ⁻¹' Icc (a n) b := by
      ext q
      simp only [A, mem_ofPred_eq, mem_preimage, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩,
        fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 ((ha_irr n).ne_rat q),
          lt_of_le_of_ne h2 (hb_irr.ne_rat q).symm⟩⟩
    exact ⟨hEq ▸ isClosed_Icc.preimage Rat.continuous_coe_real, hopen⟩
  let fn : ℕ → C(ℚ, ℝ) := fun n ↦
    ⟨(A n).indicator 1, (hA_clopen n).continuous_indicator continuous_const⟩
  let g : OnePoint ℕ → C(ℚ, ℝ) := fun t ↦ OnePoint.elim t f₀ fn
  have hg_uncurry : Continuous (Function.uncurry fun t q ↦ g t q) := by
    rw [continuous_iff_continuousAt, Prod.forall, OnePoint.forall]
    refine ⟨fun q₀ ↦ ?_, fun n q₀ ↦ ?_⟩
    · rw [ContinuousAt, nhds_prod_eq]
      have hq₀_ne : (q₀ : ℝ) - b ≠ 0 := sub_ne_zero.mpr (hb_irr.ne_rat q₀).symm
      let η : ℝ := |(q₀ : ℝ) - b| / 2
      have hη_pos : 0 < η := half_pos (abs_pos.mpr hq₀_ne)
      obtain ⟨N, hN⟩ := exists_nat_gt (b / η)
      let K : Set ℕ := Finset.range N
      have hK_fin : K.Finite := Finset.finite_toSet (Finset.range N)
      have hS_nhds : ((↑) : ℕ → OnePoint ℕ) '' Kᶜ ∪ {∞} ∈ 𝓝 (∞ : OnePoint ℕ) :=
        OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨isClosed_discrete K, hK_fin.isCompact⟩
      have hV_nhds : Metric.ball q₀ η ∈ 𝓝 q₀ := Metric.ball_mem_nhds q₀ hη_pos
      have hev_zero : (0 : OnePoint ℕ × ℚ → ℝ) =ᶠ[𝓝 (∞ : OnePoint ℕ) ×ˢ 𝓝 q₀]
          Function.uncurry (fun t q ↦ g t q) := by
        filter_upwards [Filter.prod_mem_prod hS_nhds hV_nhds] with ⟨t, q⟩ ⟨ht, hq⟩
        change 0 = g t q
        rcases ht with ⟨n, hnK, rfl⟩ | hinfty
        · have hNn : N ≤ n := by simpa [K] using hnK
          have hba_lt : b - a n < η := by
            rw [hb_sub_a n]
            have hN_lt : b / η < (n : ℝ) + 2 :=
              hN.trans (by exact_mod_cast (by omega : N < n + 2))
            have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
            have hmul : b < η * ((n : ℝ) + 2) := by
              have h1 := (div_lt_iff₀ hη_pos).mp hN_lt
              linarith
            exact (div_lt_iff₀ hn2_pos).mpr hmul
          have hq_dist : |(q : ℝ) - (q₀ : ℝ)| < η := by
            simpa [Metric.mem_ball, Rat.dist_eq] using hq
          have hq_notMem : q ∉ A n := by
            rintro ⟨hq1, hq2⟩
            have hqb : |(q : ℝ) - b| < η := by
              rw [abs_of_neg (sub_neg.mpr hq2), neg_sub]
              linarith
            have htri : |(q₀ : ℝ) - b| ≤ |(q₀ : ℝ) - (q : ℝ)| + |(q : ℝ) - b| :=
              abs_sub_le (q₀ : ℝ) (q : ℝ) b
            rw [abs_sub_comm (q₀ : ℝ) (q : ℝ)] at htri
            have h2η : |(q₀ : ℝ) - b| = 2 * η := by ring
            linarith
          exact (indicator_of_notMem hq_notMem 1).symm
        · have ht_eq : t = ∞ := mem_singleton_iff.mp hinfty
          subst ht_eq
          rfl
      exact tendsto_const_nhds.congr' hev_zero
    · rw [ContinuousAt, nhds_prod_eq, OnePoint.nhds_coe_eq,
        congrFun (nhds_discrete ℕ) n, Filter.map_pure, Filter.pure_prod, tendsto_map'_iff]
      exact (fn n).continuous.tendsto q₀
  have hg_cont : @Continuous (OnePoint ℕ) C(ℚ, ℝ) _ τ g :=
    hsplit.continuous_of_continuous_uncurry g hg_uncurry
  have hpre_nhds : g ⁻¹' W ∈ 𝓝 (∞ : OnePoint ℕ) :=
    (@Continuous.tendsto (OnePoint ℕ) C(ℚ, ℝ) _ τ g hg_cont ∞) hW
  obtain ⟨K, ⟨_, hK_comp⟩, hK_sub⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hpre_nhds
  obtain ⟨M, hM⟩ := hK_comp.finite_of_discrete.bddAbove
  let n₀ : ℕ := M + 1
  have hn₀_notMem : n₀ ∉ K := fun hn₀ ↦ by
    have hle : M + 1 ≤ M := hM hn₀
    omega
  have hfn₀_W : fn n₀ ∈ W := hK_sub (Or.inl ⟨n₀, hn₀_notMem, rfl⟩)
  obtain ⟨q, hq_a, hq_b⟩ := exists_rat_btwn (ha_lt_b n₀)
  have hq_pos : 0 < (q : ℝ) := (ha_pos n₀).trans hq_a
  have hq_U : q ∈ U := hballU <| by
    rw [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero, abs_of_pos hq_pos]
    exact hq_b.trans hb_lt_δ
  have hval_lt : fn n₀ q < 1 := by
    simpa [mem_preimage, mem_Iio] using hWU (mk_mem_prod hfn₀_W hq_U)
  have hq_mem : q ∈ A n₀ := ⟨hq_a, hq_b⟩
  have hval_eq : fn n₀ q = 1 := indicator_of_mem hq_mem 1
  linarith

/-- **Fox--Arens theorem on `C(ℚ, ℝ)`**: the compact-open topology on `C(ℚ, ℝ)` is not
conjoining (joint evaluation `C(ℚ, ℝ) × ℚ → ℝ` is discontinuous). -/
theorem not_isConjoiningTopology_compactOpen_rat_real :
    ¬ IsConjoiningTopology (_root_.ContinuousMap.compactOpen : TopologicalSpace C(ℚ, ℝ)) := fun h ↦
  not_exists_isSplittingTopology_and_isConjoiningTopology_rat_real
    ⟨_root_.ContinuousMap.compactOpen, isSplittingTopology_compactOpen, h⟩

end SeparationAndObstruction

end PaperLib.ContinuousMap
