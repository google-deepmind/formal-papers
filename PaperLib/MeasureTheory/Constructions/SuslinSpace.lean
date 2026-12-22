module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.MeasureTheory.Constructions.Polish.Analytic

/-!
# Suslin Topological Spaces

This module defines Suslin topological spaces as a universe-polymorphic `Prop`-valued typeclass
`MeasureTheory.IsSuslinSpace` (Hausdorff topological spaces whose underlying set is analytic, i.e.,
empty or a continuous image of a Polish space / Baire space $\mathbb{N}^{\mathbb{N}}$) and develops
their stability theory, Banach–Alaoglu weak-$*$ dual Suslinness for separable real seminormed
spaces, the hereditarily Lindelöf property, continuum cardinality bounds, and `[Nontrivial]`
positive and negative separation witnesses.

## Main declarations

- `MeasureTheory.IsSuslinSpace`, `MeasureTheory.isSuslinSpace_iff`,
  `MeasureTheory.isSuslinSpace_iff_exists_polishSpace`,
  `MeasureTheory.isSuslinSpace_iff_exists_polishSpace_surjective`,
  `MeasureTheory.isSuslinSpace_iff_exists_nat_nat_continuous_surjective`,
  `MeasureTheory.isSuslinSpace_iff_of_nonempty`,
  `MeasureTheory.IsSuslinSpace.exists_nat_nat_continuous_surjective`: definition and equivalent
  Polish and Baire-space continuous-surjection characterizations of Suslin spaces.
- `MeasureTheory.IsSuslinSpace.of_isEmpty`, `MeasureTheory.IsSuslinSpace.of_polishSpace`,
  `MeasureTheory.IsSuslinSpace.of_continuous_surjective`, `Homeomorph.isSuslinSpace`,
  `Homeomorph.isSuslinSpace_iff`, `MeasureTheory.AnalyticSet.isSuslinSpace`,
  `MeasureTheory.analyticSet_iff_isSuslinSpace`, `IsClosed.isSuslinSpace`, `IsOpen.isSuslinSpace`,
  `MeasurableSet.isSuslinSpace`, `MeasureTheory.IsSuslinSpace.of_isClosedEmbedding`: stability under
  empty and Polish spaces, Hausdorff continuous surjections, homeomorphisms, analytic/Borel/closed/
  open subspaces, and closed embeddings.
- `MeasureTheory.IsSuslinSpace.prod`, `MeasureTheory.IsSuslinSpace.pi`,
  `MeasureTheory.IsSuslinSpace.sum`, `MeasureTheory.IsSuslinSpace.sigma`,
  `MeasureTheory.IsSuslinSpace.of_countable_iUnion_eq_univ`: stability under finite and countable
  products, finite and countable disjoint unions, and countable Suslin subspace covers.
- `MeasureTheory.IsSuslinSpace.weakDual`: the weak-$*$ dual `WeakDual ℝ E` of any separable real
  seminormed space `E` is a Suslin space.
- `MeasureTheory.IsSuslinSpace.toHereditarilyLindelofSpace`,
  `MeasureTheory.IsSuslinSpace.isLindelof`, `MeasureTheory.IsSuslinSpace.mk_le_continuum`: every
  Suslin space is hereditarily Lindelöf and has cardinality at most continuum $\mathfrak{c}$.
- `MeasureTheory.isSuslinSpace_real`, `MeasureTheory.isSuslinSpace_baire`,
  `MeasureTheory.not_isSuslinSpace_cantor_baire`,
  `MeasureTheory.not_isSuslinSpace_cantor_set_nat`: `[Nontrivial]` positive and negative witnesses.
-/

@[expose] public section

namespace MeasureTheory

open Set Function Topology TopologicalSpace Cardinal

section Defs

/-- A topological space $X$ is a *Suslin space* if $X$ is Hausdorff and the underlying set
`Set.univ : Set X` is an analytic subset of $X$ (equivalently, $X$ is Hausdorff and either
$X = \emptyset$ or $X$ is a continuous image of a Polish space / Baire space
$\mathbb{N}^{\mathbb{N}}$). -/
class IsSuslinSpace (X : Type*) [TopologicalSpace X] : Prop extends T2Space X where
  /-- The full underlying set of a Suslin space is analytic. -/
  analyticSet_univ : AnalyticSet (Set.univ : Set X)

/-- Equivalence characterization of `MeasureTheory.IsSuslinSpace`. -/
@[simp, grind =]
theorem isSuslinSpace_iff {X : Type*} [TopologicalSpace X] :
    IsSuslinSpace X ↔ T2Space X ∧ AnalyticSet (Set.univ : Set X) :=
  ⟨fun h ↦ ⟨h.toT2Space, h.analyticSet_univ⟩, fun ⟨hT2, hA⟩ ↦ @IsSuslinSpace.mk X _ hT2 hA⟩

/-- A topological space $X$ is Suslin if and only if $X$ is Hausdorff and admits a continuous
surjection from a Polish space in `Type` (taking `Empty` when $X$ is empty). -/
theorem isSuslinSpace_iff_exists_polishSpace {X : Type*} [TopologicalSpace X] :
    IsSuslinSpace X ↔ T2Space X ∧
      ∃ (P : Type) (tP : TopologicalSpace P) (_ : @PolishSpace P tP) (f : P → X),
        @Continuous P X tP _ f ∧ Surjective f := by
  rw [isSuslinSpace_iff, analyticSet_iff_exists_polishSpace_range]
  refine and_congr_right fun _ ↦ exists_congr fun P ↦ exists_congr fun tP ↦
    exists_congr fun _ ↦ exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  exact range_eq_univ

/-- A topological space $X$ is Suslin if and only if $X$ is Hausdorff and either $X$ is empty or
there exists a Polish space in `Type` with a continuous surjection onto $X$. -/
theorem isSuslinSpace_iff_exists_polishSpace_surjective {X : Type*} [TopologicalSpace X] :
    IsSuslinSpace X ↔ T2Space X ∧
      (IsEmpty X ∨ ∃ (P : Type) (tP : TopologicalSpace P) (_ : @PolishSpace P tP) (f : P → X),
        @Continuous P X tP _ f ∧ Surjective f) := by
  rw [isSuslinSpace_iff_exists_polishSpace]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ Or.inr h, ?_⟩
  rintro (hEmpty | h)
  · refine ⟨Empty, inferInstance, inferInstance, Empty.elim, continuous_bot, fun x ↦ ?_⟩
    exact isEmptyElim x
  · exact h

/-- A topological space $X$ is Suslin if and only if $X$ is Hausdorff and either $X$ is empty or
there exists a continuous surjection $f : \mathbb{N}^{\mathbb{N}} \to X$ from Baire space. -/
theorem isSuslinSpace_iff_exists_nat_nat_continuous_surjective {X : Type*} [TopologicalSpace X] :
    IsSuslinSpace X ↔ T2Space X ∧
      (IsEmpty X ∨ ∃ f : (ℕ → ℕ) → X, Continuous f ∧ Surjective f) := by
  rw [isSuslinSpace_iff_exists_polishSpace]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨P, tP, hPol, f, hf, hsurj⟩
    let _ : TopologicalSpace P := tP
    rcases isEmpty_or_nonempty P with hP | hP
    · exact Or.inl ⟨fun x ↦ hP.false (hsurj x).choose⟩
    · obtain ⟨g, hg, hgsurj⟩ := PolishSpace.exists_nat_nat_continuous_surjective P
      exact Or.inr ⟨f ∘ g, hf.comp hg, hsurj.comp hgsurj⟩
  · rintro (hEmpty | ⟨f, hf, hsurj⟩)
    · exact ⟨Empty, inferInstance, inferInstance, Empty.elim, continuous_bot,
        fun x ↦ isEmptyElim x⟩
    · exact ⟨ℕ → ℕ, inferInstance, inferInstance, f, hf, hsurj⟩

/-- A nonempty topological space $X$ is Suslin if and only if $X$ is Hausdorff and admits a
continuous surjection from Baire space $\mathbb{N}^{\mathbb{N}}$. -/
theorem isSuslinSpace_iff_of_nonempty {X : Type*} [TopologicalSpace X] [Nonempty X] :
    IsSuslinSpace X ↔ T2Space X ∧ ∃ f : (ℕ → ℕ) → X, Continuous f ∧ Surjective f := by
  rw [isSuslinSpace_iff_exists_nat_nat_continuous_surjective]
  simp

/-- Every nonempty Suslin space admits a continuous surjection from Baire space
$\mathbb{N}^{\mathbb{N}}$. -/
theorem IsSuslinSpace.exists_nat_nat_continuous_surjective (X : Type*) [TopologicalSpace X]
    [hX : IsSuslinSpace X] [Nonempty X] :
    ∃ f : (ℕ → ℕ) → X, Continuous f ∧ Surjective f :=
  (isSuslinSpace_iff_of_nonempty.mp hX).2

end Defs

section Stability

namespace IsSuslinSpace

/-- Every empty topological space is a Suslin space. -/
instance (priority := 100) of_isEmpty (X : Type*) [TopologicalSpace X] [IsEmpty X] :
    IsSuslinSpace X where
  t2 x := isEmptyElim x
  analyticSet_univ := by
    rw [univ_eq_empty_iff.mpr ‹IsEmpty X›]
    exact analyticSet_empty

/-- Every Polish space (in any universe) is a Suslin space. -/
instance (priority := 100) of_polishSpace (X : Type*) [TopologicalSpace X]
    [PolishSpace X] : IsSuslinSpace X where
  analyticSet_univ := isClosed_univ.analyticSet

end IsSuslinSpace

/-- Continuous surjections from a Suslin space onto a Hausdorff space preserve Suslinness. -/
theorem IsSuslinSpace.of_continuous_surjective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [IsSuslinSpace X] [T2Space Y] {f : X → Y}
    (hf : Continuous f) (hsurj : Surjective f) :
    IsSuslinSpace Y where
  analyticSet_univ := by
    rw [← hsurj.range_eq, ← image_univ]
    exact (IsSuslinSpace.analyticSet_univ (X := X)).image_of_continuous hf

/-- Homeomorphic images of Suslin spaces are Suslin spaces. -/
theorem _root_.Homeomorph.isSuslinSpace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [IsSuslinSpace X] (e : X ≃ₜ Y) :
    IsSuslinSpace Y := by
  have : T2Space Y := e.symm.isEmbedding.t2Space
  exact IsSuslinSpace.of_continuous_surjective e.continuous e.surjective

/-- Suslinness is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isSuslinSpace_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    IsSuslinSpace X ↔ IsSuslinSpace Y :=
  ⟨fun _ ↦ e.isSuslinSpace, fun _ ↦ e.symm.isSuslinSpace⟩

/-- Every analytic subset $S$ of a Hausdorff topological space $X$ is a Suslin space in the
subspace topology. -/
theorem AnalyticSet.isSuslinSpace {X : Type*} [TopologicalSpace X] [T2Space X] {S : Set X}
    (hS : AnalyticSet S) :
    IsSuslinSpace S where
  analyticSet_univ := by
    obtain ⟨P, tP, hPol, f, hf, hrange⟩ := analyticSet_iff_exists_polishSpace_range.mp hS
    let _ : TopologicalSpace P := tP
    let g : P → S := fun p ↦ ⟨f p, hrange ▸ mem_range_self p⟩
    have hg_cont : Continuous g := hf.subtype_mk fun p ↦ hrange ▸ mem_range_self p
    have hg_range : range g = Set.univ := by
      ext ⟨x, hx⟩
      simp only [mem_range, mem_univ, iff_true]
      obtain ⟨p, rfl⟩ := hrange ▸ hx
      exact ⟨p, rfl⟩
    rw [← hg_range]
    exact analyticSet_range_of_polishSpace hg_cont

/-- If a subset $S \subseteq X$ of a topological space is a Suslin space in the subspace topology,
then $S$ is an analytic subset of $X$. -/
theorem IsSuslinSpace.analyticSet {X : Type*} [TopologicalSpace X] (S : Set X) [IsSuslinSpace S] :
    AnalyticSet S := by
  have h := (IsSuslinSpace.analyticSet_univ (X := S)).image_of_continuous continuous_subtypeVal
  simpa using h

/-- In a Hausdorff topological space $X$, a subset $S \subseteq X$ is analytic if and only if $S$
is a Suslin space in the subspace topology. -/
theorem analyticSet_iff_isSuslinSpace {X : Type*} [TopologicalSpace X] [T2Space X] {S : Set X} :
    AnalyticSet S ↔ IsSuslinSpace S :=
  ⟨AnalyticSet.isSuslinSpace, fun _ ↦ IsSuslinSpace.analyticSet S⟩

/-- Every Borel measurable subset $S$ of a Suslin space $X$ is a Suslin space in the subspace
topology. -/
theorem _root_.MeasurableSet.isSuslinSpace {X : Type*} [TopologicalSpace X] [IsSuslinSpace X]
    [MeasurableSpace X] [BorelSpace X] {S : Set X} (hS : MeasurableSet S) :
    IsSuslinSpace S := by
  have hA : AnalyticSet S := by
    simpa using (IsSuslinSpace.analyticSet_univ (X := X)).inter_measurableSet hS
  exact hA.isSuslinSpace

/-- Every closed subset $S$ of a Suslin space $X$ is a Suslin space in the subspace topology. -/
theorem _root_.IsClosed.isSuslinSpace {X : Type*} [TopologicalSpace X] [IsSuslinSpace X]
    {S : Set X} (hS : IsClosed S) :
    IsSuslinSpace S := by
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  exact hS.measurableSet.isSuslinSpace

namespace IsSuslinSpace

/-- Typeclass instance equipping any closed subset `[Fact (IsClosed S)]` of a Suslin space with
its `IsSuslinSpace` structure. -/
instance of_isClosed {X : Type*} [TopologicalSpace X] [IsSuslinSpace X] {S : Set X}
    [Fact (IsClosed S)] :
    IsSuslinSpace S :=
  (Fact.out (p := IsClosed S)).isSuslinSpace

end IsSuslinSpace

/-- Every open subset $S$ of a Suslin space $X$ is a Suslin space in the subspace topology. -/
theorem _root_.IsOpen.isSuslinSpace {X : Type*} [TopologicalSpace X] [IsSuslinSpace X]
    {S : Set X} (hS : IsOpen S) :
    IsSuslinSpace S := by
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  exact hS.measurableSet.isSuslinSpace

namespace IsSuslinSpace

/-- Typeclass instance equipping any open subset `[Fact (IsOpen S)]` of a Suslin space with its
`IsSuslinSpace` structure. -/
instance of_isOpen {X : Type*} [TopologicalSpace X] [IsSuslinSpace X] {S : Set X}
    [Fact (IsOpen S)] :
    IsSuslinSpace S :=
  (Fact.out (p := IsOpen S)).isSuslinSpace

end IsSuslinSpace

/-- Any topological space admitting a closed topological embedding into a Suslin space is itself a
Suslin space. -/
theorem IsSuslinSpace.of_isClosedEmbedding {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    [IsSuslinSpace Y] {h : Z → Y} (hh : IsClosedEmbedding h) :
    IsSuslinSpace Z := by
  have : IsSuslinSpace (range h) := hh.isClosed_range.isSuslinSpace
  exact hh.toHomeomorph.symm.isSuslinSpace

namespace IsSuslinSpace

/-- The binary product $X \times Y$ of two Suslin spaces is a Suslin space. -/
instance prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [IsSuslinSpace X] [IsSuslinSpace Y] :
    IsSuslinSpace (X × Y) where
  analyticSet_univ := by
    rw [← univ_prod_univ]
    exact (IsSuslinSpace.analyticSet_univ (X := X)).prod (IsSuslinSpace.analyticSet_univ (X := Y))

/-- A countable product $\prod_{i \in \iota} X_i$ of Suslin spaces is a Suslin space. -/
instance pi {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, IsSuslinSpace (X i)] :
    IsSuslinSpace (∀ i, X i) := by
  by_cases hne : ∀ i, Nonempty (X i)
  · choose f hf_cont hf_surj using
      fun i ↦ @IsSuslinSpace.exists_nat_nat_continuous_surjective (X i) _ _ (hne i)
    let F : (ι → ℕ → ℕ) → (∀ i, X i) := fun α i ↦ f i (α i)
    have hF_cont : Continuous F :=
      continuous_pi fun i ↦ (hf_cont i).comp (continuous_apply i)
    have hF_surj : Surjective F := fun x ↦ by
      choose α hα using fun i ↦ hf_surj i (x i)
      exact ⟨α, funext hα⟩
    refine ⟨?_⟩
    rw [← hF_surj.range_eq]
    exact analyticSet_range_of_polishSpace hF_cont
  · push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    have : IsEmpty (∀ i, X i) := ⟨fun x ↦ hi₀.false (x i₀)⟩
    infer_instance

end IsSuslinSpace

/-- Any Hausdorff topological space covered by countably many Suslin subspaces is a Suslin space. -/
theorem IsSuslinSpace.of_countable_iUnion_eq_univ {X : Type*} [TopologicalSpace X] [T2Space X]
    {ι : Type*} [Countable ι] {S : ι → Set X} (hS : ∀ i, IsSuslinSpace (S i))
    (hcov : (⋃ i, S i) = Set.univ) :
    IsSuslinSpace X where
  analyticSet_univ := by
    rw [← hcov]
    exact AnalyticSet.iUnion fun i ↦ @IsSuslinSpace.analyticSet X _ (S i) (hS i)

namespace IsSuslinSpace

/-- The disjoint union $X \oplus Y$ of two Suslin spaces is a Suslin space. -/
instance sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [IsSuslinSpace X] [IsSuslinSpace Y] :
    IsSuslinSpace (X ⊕ Y) where
  analyticSet_univ := by
    rw [← range_inl_union_range_inr, ← image_univ, ← image_univ]
    exact ((IsSuslinSpace.analyticSet_univ (X := X)).image_of_continuous continuous_inl).union
      ((IsSuslinSpace.analyticSet_univ (X := Y)).image_of_continuous continuous_inr)

/-- A countable disjoint union $\bigsqcup_{i \in \iota} X_i$ of Suslin spaces is a Suslin space. -/
instance sigma {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, IsSuslinSpace (X i)] :
    IsSuslinSpace (Σ i, X i) where
  analyticSet_univ := by
    rw [Sigma.univ]
    refine AnalyticSet.iUnion fun i ↦ ?_
    rw [← image_univ]
    exact (IsSuslinSpace.analyticSet_univ (X := X i)).image_of_continuous continuous_sigmaMk

/-- For every separable real seminormed space $E$, its topological dual `WeakDual ℝ E` equipped
with the weak-$*$ topology $\sigma(E^*, E)$ is a Suslin space. -/
instance weakDual (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeparableSpace E] :
    IsSuslinSpace (WeakDual ℝ E) := by
  let x : ℕ → E := denseSeq E
  have hx : DenseRange x := denseRange_denseSeq E
  let Φ : WeakDual ℝ E → (ℕ → ℝ) := fun φ k ↦ φ (x k)
  have hΦ_cont : Continuous Φ :=
    continuous_pi fun k ↦ WeakDual.continuous_eval continuous_id (x k)
  have hΦ_inj : Injective Φ := by
    intro φ ψ hφψ
    refine DFunLike.ext'_iff.mpr ?_
    exact (map_continuous φ).ext_on hx (map_continuous ψ)
      (eqOn_range.mpr (funext fun k ↦ congrFun hφψ k))
  let B : ℕ → Set (WeakDual ℝ E) :=
    fun m ↦ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) m
  have hB_suslin : ∀ m : ℕ, IsSuslinSpace (B m) := fun m ↦ by
    have : CompactSpace (B m) :=
      isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall 0 m)
    have hemb : IsClosedEmbedding (fun φ : B m ↦ Φ φ) :=
      (hΦ_cont.comp continuous_subtypeVal).isClosedEmbedding
        (hΦ_inj.comp Subtype.val_injective)
    exact IsSuslinSpace.of_isClosedEmbedding hemb
  have hcov : (⋃ m : ℕ, B m) = Set.univ := by
    ext φ
    simp only [B, mem_iUnion, mem_preimage, Metric.mem_closedBall, dist_zero_right, mem_univ,
      iff_true]
    exact ⟨⌈‖WeakDual.toStrongDual φ‖⌉₊, Nat.le_ceil _⟩
  exact IsSuslinSpace.of_countable_iUnion_eq_univ hB_suslin hcov

end IsSuslinSpace

/-- Every subset $S$ of a Suslin space $X$ is Lindelöf. -/
theorem IsSuslinSpace.isLindelof {X : Type*} [TopologicalSpace X] [IsSuslinSpace X] (S : Set X) :
    IsLindelof S := by
  rcases isEmpty_or_nonempty X with _ | _
  · rw [eq_empty_of_isEmpty S]
    exact isLindelof_empty
  · obtain ⟨f, hf_cont, hf_surj⟩ := IsSuslinSpace.exists_nat_nat_continuous_surjective X
    rw [← hf_surj.image_preimage S]
    exact (HereditarilyLindelofSpace.isLindelof (f ⁻¹' S)).image hf_cont

namespace IsSuslinSpace

/-- Every Suslin space is hereditarily Lindelöf. -/
instance (priority := 100) toHereditarilyLindelofSpace (X : Type*)
    [TopologicalSpace X] [IsSuslinSpace X] :
    HereditarilyLindelofSpace X where
  isHereditarilyLindelof_univ S _ := IsSuslinSpace.isLindelof S

end IsSuslinSpace

end Stability

section Witnesses

/-- Every Suslin space $X$ (in any universe) has cardinality at most continuum $\mathfrak{c}$. -/
theorem IsSuslinSpace.mk_le_continuum (X : Type*) [TopologicalSpace X] [IsSuslinSpace X] :
    #X ≤ 𝔠 := by
  simpa using (IsSuslinSpace.analyticSet_univ (X := X)).mk_le_continuum

/-- The nontrivial Euclidean line $\mathbb{R}$ is a Suslin space. -/
theorem isSuslinSpace_real : Nontrivial ℝ ∧ IsSuslinSpace ℝ :=
  ⟨inferInstance, inferInstance⟩

/-- Baire space $\mathbb{N}^{\mathbb{N}}$ is a nontrivial Suslin space. -/
theorem isSuslinSpace_baire : Nontrivial (ℕ → ℕ) ∧ IsSuslinSpace (ℕ → ℕ) :=
  ⟨inferInstance, inferInstance⟩

/-- The compact Hausdorff Cantor cube $\{0, 1\}^{\mathbb{N}^{\mathbb{N}}}$ is a nontrivial
topological space that is not a Suslin space. -/
theorem not_isSuslinSpace_cantor_baire :
    Nontrivial ((ℕ → ℕ) → Bool) ∧ CompactSpace ((ℕ → ℕ) → Bool) ∧
      T2Space ((ℕ → ℕ) → Bool) ∧ ¬ IsSuslinSpace ((ℕ → ℕ) → Bool) := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun h ↦ ?_⟩
  have hle : #((ℕ → ℕ) → Bool) ≤ 𝔠 := @IsSuslinSpace.mk_le_continuum _ _ h
  have hbaire : #(ℕ → ℕ) = 𝔠 := by simp [Cardinal.aleph0_power_aleph0]
  have hgt : 𝔠 < #((ℕ → ℕ) → Bool) := by
    rw [← hbaire]
    simpa [Cardinal.mk_bool] using Cardinal.cantor #(ℕ → ℕ)
  exact not_le_of_gt hgt hle

/-- The compact Hausdorff Cantor cube $\{0, 1\}^{\mathcal{P}(\mathbb{N})}$ is a nontrivial
topological space that is not a Suslin space. -/
theorem not_isSuslinSpace_cantor_set_nat :
    Nontrivial (Set ℕ → Bool) ∧ CompactSpace (Set ℕ → Bool) ∧
      T2Space (Set ℕ → Bool) ∧ ¬ IsSuslinSpace (Set ℕ → Bool) := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun h ↦ ?_⟩
  have hle : #(Set ℕ → Bool) ≤ 𝔠 := @IsSuslinSpace.mk_le_continuum _ _ h
  have hset : #(Set ℕ) = 𝔠 := by simp
  have hgt : 𝔠 < #(Set ℕ → Bool) := by
    rw [← hset]
    simpa [Cardinal.mk_bool] using Cardinal.cantor #(Set ℕ)
  exact not_le_of_gt hgt hle

end Witnesses

end MeasureTheory
