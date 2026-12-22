module

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import PaperLib.Topology.Baire.BaireClassOne
public import PaperLib.Topology.Metrizable.HilbertCube
public import Mathlib.Data.Set.BoolIndicator

import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Clopen
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# $F_\sigma$-Measurable Maps, the Lebesgue–Hausdorff–Banach Theorem, and Baire's Grand Theorem

This module develops the descriptive set-theoretic theory of Baire-class-1 ($F_\sigma$-measurable)
maps (`Descriptive.IsBaireOne`), $F_\sigma$-separation (`Descriptive.AreFσSeparated`), the
Lebesgue–Hausdorff–Banach characterization of Baire-class-1 maps into $\mathbb{R}$ and separable
metrizable spaces, the countable oscillation-preserving subset lemma, and Baire's Grand Theorem
characterizing Baire-class-1 maps on Polish spaces by points of continuity on nonempty compact
subsets:

1. **$F_\sigma$-measurable maps and $F_\sigma$-separation**: `Descriptive.IsBaireOne`
   (open sets have $\boldsymbol{\Sigma}^0_2$ preimages), basic closure under continuous maps,
   composition, domain restriction, embeddings, homeomorphisms, and closed surjections, the
   Boolean-indicator characterization (`Descriptive.isBaireOne_boolIndicator_iff`), and
   `Descriptive.AreFσSeparated` with its subspace characterization and witness extraction from
   failure of `IsBaireOne`.
2. **Lebesgue–Hausdorff–Banach Theorem**: equivalence between `Descriptive.IsBaireOne` and
   sequential pointwise limits of continuous maps (`_root_.IsBaireClassOne`) for maps into
   $\mathbb{R}$ and $\mathbb{N} \to \mathbb{R}$ from any pseudometrizable space, together with the
   separable metrizable codomain characterization via embedding into $\mathbb{N} \to \mathbb{R}$.
3. **Countable oscillation-preserving subset lemma and Baire's Grand Theorem**: relative
   oscillation bridges to `domRestrict`, closure-intersection oscillation lower bounds, extraction
   of a countable subset preserving an oscillation lower bound, generic continuity of
   `IsBaireOne` maps on compact Hausdorff/regular subsets, and the full equivalence
   `Descriptive.baireGrandTheorem` on Polish domains.
4. **Domain-authentic witnesses**: nontrivial positive, negative, and separation witnesses on
   $\mathbb{R}$ (including the `{0}`-indicator separation between `Descriptive.IsBaireOne` and
   `_root_.IsBaireClassOne` for `Bool`-valued maps).

## Main declarations

- `Descriptive.IsBaireOne`, `Descriptive.isBaireOne_def`, `Descriptive.isBaireOne_iff`,
  `Descriptive.isBaireOne_iff_exists_isClosed_iUnion`, `Descriptive.isBaireOne_of_isEmpty`,
  `Descriptive.isBaireOne_const`, `IsOpen.isBoldfaceSigma0_two`, `Continuous.isBaireOne`,
  `Descriptive.IsBaireOne.comp_continuous`, `Continuous.comp_isBaireOne`,
  `Descriptive.IsBaireOne.domRestrict`, `Topology.IsEmbedding.isBaireOne_comp_iff`,
  `Homeomorph.isBaireOne_comp_iff`, `Homeomorph.comp_isBaireOne_iff`,
  `IsClosedMap.isBoldfaceSigma0_two_image`,
  `Descriptive.isBaireOne_of_isBaireOne_comp_of_isClosedMap_surjective`,
  `Descriptive.not_isBaireOne_comp_of_isClosedMap_surjective`,
  `Descriptive.isBaireOne_boolIndicator_iff`.
- `Descriptive.AreFσSeparated`, `Descriptive.areFσSeparated_def`, `Descriptive.areFσSeparated_iff`,
  `Descriptive.areFσSeparated_iff_isBoldfaceSigma0_two_subtype_union`,
  `Descriptive.not_isBaireOne_boolIndicator_subtype_union_of_not_areFσSeparated`,
  `Descriptive.exists_isOpen_and_isClosed_iUnion_and_not_areFσSeparated_of_not_isBaireOne`.
- `Descriptive.isBaireOne_of_isBaireClassOne`, `Descriptive.isBaireClassOne_of_tendstoUniformly`,
  `Descriptive.isBaireOne_iff_isBaireClassOne_real`,
  `Descriptive.isBaireOne_iff_isBaireClassOne_nat_to_real`,
  `Descriptive.exists_isEmbedding_nat_to_real`,
  `Descriptive.isBaireOne_iff_exists_isEmbedding_nat_to_real_isBaireClassOne`.
- `Descriptive.oscillation_domRestrict_eq_oscillationWithin`,
  `Descriptive.oscillationWithin_eq_zero_iff_continuousAt_domRestrict`,
  `Descriptive.le_oscillationWithin_closure_inter_of_isOpen`,
  `Descriptive.exists_countable_le_oscillationWithin_univ`,
  `Descriptive.exists_countable_subset_le_oscillationWithin_of_isCompact`.
- `Descriptive.IsBaireOne.exists_continuousAt_domRestrict_of_isCompact`,
  `Descriptive.isBaireOne_of_forall_isCompact_exists_continuousAt_domRestrict`,
  `Descriptive.baireGrandTheorem`.
- `Descriptive.exists_nontrivial_isBaireOne`, `Descriptive.not_isBaireOne_indicator_rat_range`,
  `Descriptive.exists_not_isBaireOne_real`,
  `Descriptive.isBaireOne_and_not_isBaireClassOne_boolIndicator_singleton_zero`.
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace Topology
open scoped ENNReal

namespace Descriptive

open PaperLib.Descriptive

/-! ### $F_\sigma$-measurable (Baire-class-1) maps and $F_\sigma$-separation -/

section BaireOneDefs

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map `f : X → Y` between topological spaces is **Baire class 1** (`Descriptive.IsBaireOne f`),
i.e., $F_\sigma$-measurable, if the preimage of every open subset `V ⊆ Y` belongs to
$\boldsymbol{\Sigma}^0_2(X)$. -/
def IsBaireOne (f : X → Y) : Prop :=
  ∀ V : Set Y, IsOpen V → IsBoldfaceSigma0 2 (f ⁻¹' V)

/-- Definitional unfolding of `Descriptive.IsBaireOne`. -/
lemma isBaireOne_def (f : X → Y) :
    IsBaireOne f = ∀ V : Set Y, IsOpen V → IsBoldfaceSigma0 2 (f ⁻¹' V) :=
  rfl

@[grind =]
lemma isBaireOne_iff {f : X → Y} :
    IsBaireOne f ↔ ∀ V : Set Y, IsOpen V → IsBoldfaceSigma0 2 (f ⁻¹' V) :=
  Iff.rfl

/-- Characterization of `Descriptive.IsBaireOne` via countable unions of closed sets. -/
theorem isBaireOne_iff_exists_isClosed_iUnion {f : X → Y} :
    IsBaireOne f ↔
      ∀ V : Set Y, IsOpen V → ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ f ⁻¹' V = ⋃ n, F n := by
  simp only [isBaireOne_iff, isBoldfaceSigma0_two_iff_exists_isClosed]

/-- Any map out of an empty topological space is Baire class 1. -/
theorem isBaireOne_of_isEmpty [IsEmpty X] (f : X → Y) : IsBaireOne f :=
  fun V _ ↦ (Set.eq_empty_of_isEmpty (f ⁻¹' V)).symm ▸ IsBoldfaceSigma0.empty

/-- Every constant map is Baire class 1. -/
@[simp]
theorem isBaireOne_const (y : Y) : IsBaireOne (fun _ : X ↦ y) := fun V _ ↦ by
  by_cases hy : y ∈ V
  · simp [Set.preimage_const_of_mem hy]
  · simp [Set.preimage_const_of_notMem hy]

/-- In a perfectly normal (in particular, pseudometrizable) space, every open set belongs to
$\boldsymbol{\Sigma}^0_2$. -/
theorem _root_.IsOpen.isBoldfaceSigma0_two [PerfectlyNormalSpace X] {U : Set X} (hU : IsOpen U) :
    IsBoldfaceSigma0 2 U := by
  rw [← isBoldfacePi0_compl_iff, isBoldfacePi0_two_iff_isGδ]
  exact hU.isClosed_compl.isGδ

/-- Every continuous map out of a perfectly normal (in particular, pseudometrizable) space is
Baire class 1. -/
theorem _root_.Continuous.isBaireOne [PerfectlyNormalSpace X] {f : X → Y} (hf : Continuous f) :
    IsBaireOne f :=
  fun _ hV ↦ (hV.preimage hf).isBoldfaceSigma0_two

/-- Precomposing a Baire-class-1 map with a continuous map yields a Baire-class-1 map. -/
theorem IsBaireOne.comp_continuous {f : Y → Z} {g : X → Y} (hf : IsBaireOne f)
    (hg : Continuous g) : IsBaireOne (f ∘ g) :=
  fun V hV ↦ (Set.preimage_comp (f := g) (g := f)).symm ▸ (hf V hV).preimage hg

/-- Postcomposing a Baire-class-1 map with a continuous map yields a Baire-class-1 map. -/
theorem _root_.Continuous.comp_isBaireOne {g : Y → Z} {f : X → Y} (hg : Continuous g)
    (hf : IsBaireOne f) : IsBaireOne (g ∘ f) :=
  fun V hV ↦ (Set.preimage_comp (f := f) (g := g)).symm ▸ hf (g ⁻¹' V) (hV.preimage hg)

/-- Restricting the domain of a Baire-class-1 map to any subspace yields a Baire-class-1 map. -/
theorem IsBaireOne.domRestrict {f : X → Y} (hf : IsBaireOne f) (s : Set X) :
    IsBaireOne (s.domRestrict f) :=
  hf.comp_continuous continuous_subtypeVal

/-- Postcomposition with a topological embedding preserves and reflects `Descriptive.IsBaireOne`.
-/
theorem _root_.Topology.IsEmbedding.isBaireOne_comp_iff {e : Y → Z} (he : IsEmbedding e)
    {f : X → Y} : IsBaireOne (e ∘ f) ↔ IsBaireOne f := by
  refine ⟨fun hef V hV ↦ ?_, fun hf ↦ he.continuous.comp_isBaireOne hf⟩
  obtain ⟨W, hWo, rfl⟩ := he.isOpen_iff.mp hV
  simpa only [Set.preimage_comp] using hef W hWo

/-- Postcomposition with a homeomorphism preserves and reflects `Descriptive.IsBaireOne`. -/
@[simp, grind =]
theorem _root_.Homeomorph.isBaireOne_comp_iff (e : Y ≃ₜ Z) {f : X → Y} :
    IsBaireOne (e ∘ f) ↔ IsBaireOne f :=
  e.isEmbedding.isBaireOne_comp_iff

/-- Precomposition with a homeomorphism preserves and reflects `Descriptive.IsBaireOne`. -/
@[simp, grind =]
theorem _root_.Homeomorph.comp_isBaireOne_iff (e : X ≃ₜ Y) {f : Y → Z} :
    IsBaireOne (f ∘ e) ↔ IsBaireOne f :=
  ⟨fun hfe ↦ by simpa [Function.comp_assoc] using hfe.comp_continuous e.symm.continuous,
    fun hf ↦ hf.comp_continuous e.continuous⟩

/-- Closed maps send $\boldsymbol{\Sigma}^0_2$ sets to $\boldsymbol{\Sigma}^0_2$ sets. -/
theorem _root_.IsClosedMap.isBoldfaceSigma0_two_image {g : X → Y} (hg : IsClosedMap g)
    {A : Set X} (hA : IsBoldfaceSigma0 2 A) : IsBoldfaceSigma0 2 (g '' A) := by
  obtain ⟨F, hFc, rfl⟩ := isBoldfaceSigma0_two_iff_exists_isClosed.mp hA
  exact isBoldfaceSigma0_two_iff_exists_isClosed.mpr
    ⟨fun n ↦ g '' F n, fun n ↦ hg (F n) (hFc n), Set.image_iUnion⟩

/-- Descent of `Descriptive.IsBaireOne` along a closed surjection: if `g : X → Y` is a closed
surjection and `f ∘ g` is Baire class 1, then `f` is Baire class 1. -/
theorem isBaireOne_of_isBaireOne_comp_of_isClosedMap_surjective {g : X → Y} {f : Y → Z}
    (hg : IsClosedMap g) (hgs : Surjective g) (hfg : IsBaireOne (f ∘ g)) :
    IsBaireOne f := fun V hV ↦ by
  rw [← Set.image_preimage_eq (f ⁻¹' V) hgs, ← Set.preimage_comp]
  exact hg.isBoldfaceSigma0_two_image (hfg V hV)

/-- Contrapositive descent along a closed surjection: if `f` is not Baire class 1 and `g` is a
closed surjection, then `f ∘ g` is not Baire class 1. -/
theorem not_isBaireOne_comp_of_isClosedMap_surjective {g : X → Y} {f : Y → Z}
    (hg : IsClosedMap g) (hgs : Surjective g) (hf : ¬ IsBaireOne f) :
    ¬ IsBaireOne (f ∘ g) :=
  fun hfg ↦ hf (isBaireOne_of_isBaireOne_comp_of_isClosedMap_surjective hg hgs hfg)

/-- The Boolean indicator `A.boolIndicator : X → Bool` of a subset `A ⊆ X` is Baire class 1 if and
only if `A` belongs to $\boldsymbol{\Delta}^0_2(X)$. -/
theorem isBaireOne_boolIndicator_iff {A : Set X} :
    IsBaireOne A.boolIndicator ↔ IsBoldfaceDelta0 2 A := by
  refine ⟨fun h ↦ isBoldfaceDelta0_iff.mpr ⟨?_, isBoldfacePi0_iff.mpr ?_⟩, fun h V _ ↦ ?_⟩
  · simpa [Set.preimage_boolIndicator_true] using h {true} (isOpen_discrete _)
  · simpa [Set.preimage_boolIndicator_false] using h {false} (isOpen_discrete _)
  · rcases Set.preimage_boolIndicator A V with hV | hV | hV | hV <;> rw [hV]
    · exact IsBoldfaceSigma0.univ
    · exact h.isBoldfaceSigma0
    · exact h.isBoldfacePi0
    · exact IsBoldfaceSigma0.empty

/-- Two subsets `A, B ⊆ X` are **$F_\sigma$-separated** (`Descriptive.AreFσSeparated A B`) if
there exists a $\boldsymbol{\Sigma}^0_2$ set `S ⊆ X` containing `A` and disjoint from `B`. -/
def AreFσSeparated (A B : Set X) : Prop :=
  ∃ S : Set X, IsBoldfaceSigma0 2 S ∧ A ⊆ S ∧ Disjoint B S

/-- Definitional unfolding of `Descriptive.AreFσSeparated`. -/
lemma areFσSeparated_def (A B : Set X) :
    AreFσSeparated A B = ∃ S : Set X, IsBoldfaceSigma0 2 S ∧ A ⊆ S ∧ Disjoint B S :=
  rfl

@[simp, grind =]
lemma areFσSeparated_iff {A B : Set X} :
    AreFσSeparated A B ↔ ∃ S : Set X, IsBoldfaceSigma0 2 S ∧ A ⊆ S ∧ Disjoint B S :=
  Iff.rfl

/-- Disjoint subsets `A, B ⊆ X` are $F_\sigma$-separated in `X` if and only if the subspace copy
`{x : (A ∪ B : Set X) | (x : X) ∈ A}` belongs to $\boldsymbol{\Sigma}^0_2(A \cup B)$. -/
theorem areFσSeparated_iff_isBoldfaceSigma0_two_subtype_union {A B : Set X} (hAB : Disjoint A B) :
    AreFσSeparated A B ↔ IsBoldfaceSigma0 2 {x : (A ∪ B : Set X) | (x : X) ∈ A} := by
  constructor
  · rintro ⟨S, hS, hAS, hBS⟩
    have heq : {x : (A ∪ B : Set X) | (x : X) ∈ A} = ((↑) : (A ∪ B : Set X) → X) ⁻¹' S := by
      ext ⟨x, hx⟩
      exact ⟨fun hxA ↦ hAS hxA, fun hxS ↦ hx.elim id fun hxB ↦ (disjoint_left.mp hBS hxB hxS).elim⟩
    exact heq.symm ▸ hS.preimage continuous_subtypeVal
  · intro hsub
    obtain ⟨F, hFc, hFeq⟩ := isBoldfaceSigma0_two_iff_exists_isClosed.mp hsub
    choose K hKc hKF using fun n ↦ isClosed_induced_iff.mp (hFc n)
    refine ⟨⋃ n, K n, isBoldfaceSigma0_two_iff_exists_isClosed.mpr ⟨K, hKc, rfl⟩,
      fun x hxA ↦ ?_, disjoint_left.mpr fun x hxB hxK ↦ ?_⟩
    · obtain ⟨n, hxn⟩ := mem_iUnion.mp (hFeq.subset (show (⟨x, Or.inl hxA⟩ : (A ∪ B : Set X)) ∈
          {y : (A ∪ B : Set X) | (y : X) ∈ A} from hxA))
      exact mem_iUnion.mpr ⟨n, (hKF n).symm.subset hxn⟩
    · obtain ⟨n, hxn⟩ := mem_iUnion.mp hxK
      have hxF : (⟨x, Or.inr hxB⟩ : (A ∪ B : Set X)) ∈ ⋃ m, F m :=
        mem_iUnion.mpr ⟨n, (hKF n).symm ▸ hxn⟩
      exact disjoint_left.mp hAB (hFeq.symm.subset hxF) hxB

/-- If disjoint sets `A, B ⊆ X` are not $F_\sigma$-separated, then the Boolean indicator of `A`
restricted to `A ∪ B` is not Baire class 1. -/
theorem not_isBaireOne_boolIndicator_subtype_union_of_not_areFσSeparated {A B : Set X}
    (hAB : Disjoint A B) (hnot : ¬ AreFσSeparated A B) :
    ¬ IsBaireOne ({x : (A ∪ B : Set X) | (x : X) ∈ A}).boolIndicator := fun hB1 ↦
  hnot ((areFσSeparated_iff_isBoldfaceSigma0_two_subtype_union hAB).mpr
    (isBaireOne_boolIndicator_iff.mp hB1).isBoldfaceSigma0)

/-- If `f : X → Y` into a perfectly normal (in particular, pseudometrizable) space `Y` is not Baire
class 1, then there exist an open set `V ⊆ Y`, closed sets `F : ℕ → Set Y` with `V = ⋃ n, F n`,
and an index `n : ℕ` such that `f ⁻¹' F n` and `f ⁻¹' Vᶜ` are not $F_\sigma$-separated. -/
theorem exists_isOpen_and_isClosed_iUnion_and_not_areFσSeparated_of_not_isBaireOne
    [PerfectlyNormalSpace Y] {f : X → Y} (hf : ¬ IsBaireOne f) :
    ∃ (V : Set Y) (F : ℕ → Set Y),
      IsOpen V ∧ (∀ n, IsClosed (F n)) ∧ V = ⋃ n, F n ∧
        ∃ n, ¬ AreFσSeparated (f ⁻¹' F n) (f ⁻¹' Vᶜ) := by
  rw [isBaireOne_iff] at hf; push Not at hf
  obtain ⟨V, hVo, hVnot⟩ := hf
  obtain ⟨F, hFc, hFV⟩ := isBoldfaceSigma0_two_iff_exists_isClosed.mp hVo.isBoldfaceSigma0_two
  refine ⟨V, F, hVo, hFc, hFV, ?_⟩
  by_contra hsep; push Not at hsep
  choose S hS hFS hVS using hsep
  have heq : f ⁻¹' V = ⋃ n, S n := by
    ext x; simp only [mem_preimage, mem_iUnion]
    refine ⟨fun hxV ↦ ?_, fun ⟨n, hxn⟩ ↦ by_contra fun hxnotV ↦ disjoint_left.mp (hVS n) hxnotV hxn⟩
    obtain ⟨n, hxn⟩ := mem_iUnion.mp (hFV ▸ hxV)
    exact ⟨n, hFS n hxn⟩
  exact hVnot (heq ▸ IsBoldfaceSigma0.iUnion_nat hS)

end BaireOneDefs

/-! ### Lebesgue–Hausdorff–Banach Theorem -/

section LebesgueHausdorffBanach

/-- Every sequential pointwise limit of continuous maps (`_root_.IsBaireClassOne`) into a
pseudometrizable space is $F_\sigma$-measurable (`Descriptive.IsBaireOne`). -/
theorem isBaireOne_of_isBaireClassOne {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PseudoMetrizableSpace Y] {f : X → Y} (hf : _root_.IsBaireClassOne f) :
    IsBaireOne f :=
  isBaireOne_iff_exists_isClosed_iUnion.mpr fun _ hV ↦ hf.exists_isClosed_iUnion_eq_preimage hV

/-- A uniform limit of `_root_.IsBaireClassOne` real-valued maps is `_root_.IsBaireClassOne`. -/
theorem isBaireClassOne_of_tendstoUniformly {X : Type*} [TopologicalSpace X]
    {g : ℕ → X → ℝ} {f : X → ℝ} (hg : ∀ n, _root_.IsBaireClassOne (g n))
    (hunif : TendstoUniformly g f atTop) : _root_.IsBaireClassOne f := by
  have hex (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ x : X, |f x - g n x| < ((2 : ℝ)⁻¹) ^ (k + 1) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformly_iff.mp hunif (((2 : ℝ)⁻¹) ^ (k + 1)) (by positivity))
    exact ⟨N, fun n hn x ↦ by simpa [Real.dist_eq] using hN n hn x⟩
  choose N hN using hex
  let m : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
  have hm_bound (k : ℕ) (x : X) : |f x - g (m k) x| < ((2 : ℝ)⁻¹) ^ (k + 1) :=
    hN k (m k) (by cases k with | zero => exact le_rfl | succ _ => exact le_max_right _ _) x
  have hdiff_bound (k : ℕ) (x : X) : |g (m (k + 1)) x - g (m k) x| ≤ ((2 : ℝ)⁻¹) ^ k := by
    have htri : |g (m (k + 1)) x - g (m k) x| ≤
        |f x - g (m k) x| + |f x - g (m (k + 1)) x| := by
      have hsub : g (m (k + 1)) x - g (m k) x = (f x - g (m k) x) - (f x - g (m (k + 1)) x) := by
        ring
      exact hsub ▸ abs_sub _ _
    have hpow1 : ((2 : ℝ)⁻¹) ^ (k + 1) = ((2 : ℝ)⁻¹) ^ k * (2 : ℝ)⁻¹ := pow_succ _ k
    have hpow2 : ((2 : ℝ)⁻¹) ^ (k + 2) = ((2 : ℝ)⁻¹) ^ k * (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by
      rw [pow_succ, pow_succ]
    have hpos : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ k := by positivity
    linarith [hm_bound k x, hm_bound (k + 1) x]
  obtain ⟨u₀, hu₀c, hu₀t⟩ := isBaireClassOne_iff.mp (hg (m 0))
  choose v hvc hvt using fun k ↦ isBaireClassOne_iff.mp ((hg (m (k + 1))).sub (hg (m k)))
  let clamp (k : ℕ) (t : ℝ) : ℝ := max (-(((2 : ℝ)⁻¹) ^ k)) (min (((2 : ℝ)⁻¹) ^ k) t)
  have hclamp_cont (k : ℕ) : Continuous (clamp k) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_abs (k : ℕ) (t : ℝ) : |clamp k t| ≤ ((2 : ℝ)⁻¹) ^ k :=
    abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self (by positivity)) (min_le_left _ _)⟩
  have hclamp_eq (k : ℕ) {t : ℝ} (ht : |t| ≤ ((2 : ℝ)⁻¹) ^ k) : clamp k t = t := by
    rw [abs_le] at ht; simp only [clamp, min_eq_right ht.2, max_eq_right ht.1]
  let h : ℕ → X → ℝ := fun n x ↦ u₀ n x + ∑ k ∈ Finset.range n, clamp k (v k n x)
  rw [isBaireClassOne_iff]
  refine ⟨h, fun n ↦ (hu₀c n).add ?_, fun x ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · induction Finset.range n using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]; exact ((hclamp_cont k).comp (hvc k n)).add ih
  · obtain ⟨K, hK⟩ :=
      exists_pow_lt_of_lt_one (by positivity : 0 < ε / 6) (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hK_half : ((2 : ℝ)⁻¹) ^ (K + 1) < ε / 6 :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ K)).trans_lt hK
    have hu₀_ev : ∀ᶠ n in atTop, |u₀ n x - g (m 0) x| < ε / 6 := by
      filter_upwards
        [eventually_atTop.mpr (Metric.tendsto_atTop.mp (hu₀t x) (ε / 6) (by positivity))]
        with n hn; rwa [Real.dist_eq] at hn
    have hsum_tend : Tendsto (fun n ↦ ∑ k ∈ Finset.range K, clamp k (v k n x)) atTop
        (𝓝 (∑ k ∈ Finset.range K, (g (m (k + 1)) x - g (m k) x))) := by
      induction Finset.range K using Finset.induction_on with
      | empty => simp
      | insert k s hk ih =>
        simp_rw [Finset.sum_insert hk]
        have hlim := ((hclamp_cont k).tendsto _).comp (hvt k x)
        rw [hclamp_eq k (hdiff_bound k x)] at hlim
        exact hlim.add ih
    have hsum_ev : ∀ᶠ n in atTop,
        |(∑ k ∈ Finset.range K, clamp k (v k n x)) -
          ∑ k ∈ Finset.range K, (g (m (k + 1)) x - g (m k) x)| < ε / 6 := by
      filter_upwards
        [eventually_atTop.mpr (Metric.tendsto_atTop.mp hsum_tend (ε / 6) (by positivity))]
        with n hn; rwa [Real.dist_eq] at hn
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((hu₀_ev.and hsum_ev).and (eventually_ge_atTop K))
    refine ⟨M, fun n hn ↦ ?_⟩
    obtain ⟨⟨hu0, hsum⟩, hKn⟩ := hM n hn
    have htele : g (m 0) x + ∑ k ∈ Finset.range K, (g (m (k + 1)) x - g (m k) x) = g (m K) x := by
      rw [Finset.sum_range_sub (fun k ↦ g (m k) x) K]; ring
    have hsplit : ∑ k ∈ Finset.range n, clamp k (v k n x) =
        (∑ k ∈ Finset.range K, clamp k (v k n x)) +
          ∑ k ∈ Finset.Ico K n, clamp k (v k n x) :=
      (Finset.sum_range_add_sum_Ico _ hKn).symm
    have hgeom : ∀ d, K ≤ d → ∑ k ∈ Finset.Ico K d, ((2 : ℝ)⁻¹) ^ k =
        2 * ((2 : ℝ)⁻¹) ^ K - 2 * ((2 : ℝ)⁻¹) ^ d := by
      intro d hd
      induction d, hd using Nat.le_induction with
      | base => simp
      | succ d hd ih => rw [Finset.sum_Ico_succ_top hd, ih, pow_succ]; ring
    have htail : |∑ k ∈ Finset.Ico K n, clamp k (v k n x)| ≤ 2 * ((2 : ℝ)⁻¹) ^ K :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ hclamp_abs k (v k n x)).trans
          (hgeom n hKn ▸ sub_le_self _ (by positivity)))
    set a₁ := u₀ n x - g (m 0) x
    set a₂ := (∑ k ∈ Finset.range K, clamp k (v k n x)) -
      ∑ k ∈ Finset.range K, (g (m (k + 1)) x - g (m k) x)
    set a₃ := ∑ k ∈ Finset.Ico K n, clamp k (v k n x)
    set a₄ := f x - g (m K) x
    have hdist_eq : h n x - f x = a₁ + a₂ + a₃ - a₄ := by
      dsimp only [h, a₁, a₂, a₃, a₄]; rw [hsplit]; linarith [htele]
    rw [Real.dist_eq, hdist_eq]
    have htri1 := abs_sub (a₁ + a₂ + a₃) a₄
    have htri2 := abs_add_le (a₁ + a₂) a₃
    have htri3 := abs_add_le a₁ a₂
    linarith [hm_bound K x]

private lemma eventually_one_le_mul_infDist {X : Type*} [PseudoMetricSpace X]
    {F : Set X} (hFc : IsClosed F) (hne : F.Nonempty) {x : X} (hx : x ∉ F) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ ((m : ℝ) + 1) * infDist x F := by
  have hpos : 0 < infDist x F := (hFc.notMem_iff_infDist_pos hne).mp hx
  obtain ⟨M, hM⟩ := exists_nat_gt (infDist x F)⁻¹
  filter_upwards [eventually_ge_atTop M] with m hm
  have h1 : (infDist x F)⁻¹ ≤ (m : ℝ) + 1 :=
    hM.le.trans (by exact_mod_cast hm.trans (Nat.le_succ m))
  calc (1 : ℝ) = (infDist x F)⁻¹ * infDist x F := (inv_mul_cancel₀ hpos.ne').symm
    _ ≤ ((m : ℝ) + 1) * infDist x F := mul_le_mul_of_nonneg_right h1 hpos.le

private lemma isBaireClassOne_piecewise_closed_cover {X : Type*} [PseudoMetricSpace X]
    {C : ℕ → Set X} (hCc : ∀ n, IsClosed (C n)) (hcov : ⋃ n, C n = univ) (c : ℕ → ℝ) :
    ∃ g : X → ℝ, _root_.IsBaireClassOne g ∧ ∀ x, ∃ n, x ∈ C n ∧ g x = c n := by
  classical
  let E : ℕ → Set X := fun n ↦ ⋃ j ∈ Finset.range n, C j
  have hEc (n : ℕ) : IsClosed (E n) := isClosed_biUnion_finset fun j _ ↦ hCc j
  let a : ℕ → ℕ → X → ℝ := fun n m x ↦
    if (C n).Nonempty then max 0 (1 - ((m : ℝ) + 1) * infDist x (C n)) else 0
  let b : ℕ → ℕ → X → ℝ := fun n m x ↦
    if (E n).Nonempty then min 1 (((m : ℝ) + 1) * infDist x (E n)) else 1
  have hac (n m : ℕ) : Continuous (a n m) := by
    dsimp only [a]; split_ifs
    · exact continuous_const.max (continuous_const.sub
        (continuous_const.mul (continuous_infDist_pt (C n))))
    · exact continuous_const
  have hbc (n m : ℕ) : Continuous (b n m) := by
    dsimp only [b]; split_ifs
    · exact continuous_const.min (continuous_const.mul (continuous_infDist_pt (E n)))
    · exact continuous_const
  let h : ℕ → X → ℝ := fun m x ↦ ∑ n ∈ Finset.range (m + 1), c n * a n m x * b n m x
  have hhc (m : ℕ) : Continuous (h m) := by
    dsimp only [h]
    induction Finset.range (m + 1) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert n s hn ih =>
      simp_rw [Finset.sum_insert hn]
      exact ((continuous_const.mul (hac n m)).mul (hbc n m)).add ih
  have hex (x : X) : ∃ n, x ∈ C n := mem_iUnion.mp (hcov.ge (mem_univ x))
  let idx (x : X) : ℕ := Nat.find (hex x)
  refine ⟨fun x ↦ c (idx x), isBaireClassOne_iff.mpr ⟨h, hhc, fun x ↦ ?_⟩,
    fun x ↦ ⟨idx x, Nat.find_spec (hex x), rfl⟩⟩
  let N := idx x
  have hxCN : x ∈ C N := Nat.find_spec (hex x)
  have hxNotLt (j : ℕ) (hj : j < N) : x ∉ C j := Nat.find_min (hex x) hj
  have hxNotEN : x ∉ E N := fun hxE ↦ by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxE
    exact hxNotLt j (Finset.mem_range.mp hj) hxj
  have ha_lt_ev : ∀ᶠ m in atTop, ∀ n ∈ Finset.range N, a n m x = 0 := by
    rw [eventually_all_finset]
    intro n hn
    by_cases hne : (C n).Nonempty
    · filter_upwards [eventually_one_le_mul_infDist (hCc n) hne
        (hxNotLt n (Finset.mem_range.mp hn))] with m hm
      simp only [a, hne, ↓reduceIte, max_eq_left_iff]; linarith
    · exact Eventually.of_forall fun m ↦ by simp [a, hne]
  have hbN_ev : ∀ᶠ m in atTop, b N m x = 1 := by
    by_cases hne : (E N).Nonempty
    · filter_upwards [eventually_one_le_mul_infDist (hEc N) hne hxNotEN] with m hm
      simp only [b, hne, ↓reduceIte, min_eq_left hm]
    · exact Eventually.of_forall fun m ↦ by simp [b, hne]
  have hconst_ev : ∀ᶠ m in atTop, h m x = c N := by
    filter_upwards [ha_lt_ev, hbN_ev, eventually_ge_atTop N] with m ha_lt hbN hmN
    dsimp only [h]
    rw [Finset.sum_eq_single N]
    · have hCN_ne : (C N).Nonempty := ⟨x, hxCN⟩
      have haN : a N m x = 1 := by simp [a, hCN_ne, infDist_zero_of_mem hxCN]
      rw [haN, hbN, mul_one, mul_one]
    · intro n _ hnN
      rcases lt_or_gt_of_ne hnN with hlt | hgt
      · rw [ha_lt n (Finset.mem_range.mpr hlt), mul_zero, zero_mul]
      · have hxEn : x ∈ E n := mem_iUnion₂.mpr ⟨N, Finset.mem_range.mpr hgt, hxCN⟩
        have hEn_ne : (E n).Nonempty := ⟨x, hxEn⟩
        have hbn : b n m x = 0 := by simp [b, hEn_ne, infDist_zero_of_mem hxEn]
        rw [hbn, mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmN)) hnot
  exact tendsto_const_nhds.congr' (hconst_ev.mono fun _ hm ↦ hm.symm)

/-- **Lebesgue–Hausdorff–Banach Theorem (real-valued form)**: on any pseudometrizable space `X`,
a real-valued map `f : X → ℝ` is $F_\sigma$-measurable (`Descriptive.IsBaireOne`) if and only if
it is a sequential pointwise limit of continuous maps (`_root_.IsBaireClassOne`). -/
theorem isBaireOne_iff_isBaireClassOne_real {X : Type*} [TopologicalSpace X]
    [PseudoMetrizableSpace X] {f : X → ℝ} :
    IsBaireOne f ↔ _root_.IsBaireClassOne f := by
  refine ⟨fun hf ↦ ?_, isBaireOne_of_isBaireClassOne⟩
  let _ : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric X
  have happrox (k : ℕ) : ∃ g : X → ℝ, _root_.IsBaireClassOne g ∧
      ∀ x : X, |f x - g x| ≤ ((k : ℝ) + 1)⁻¹ := by
    set ε : ℝ := ((k : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    let V : ℤ → Set ℝ := fun z ↦ Ioo ((z : ℝ) * (ε / 2) - ε / 2) ((z : ℝ) * (ε / 2) + ε / 2)
    choose F hFc hFV using fun z ↦ isBaireOne_iff_exists_isClosed_iUnion.mp hf (V z) isOpen_Ioo
    let e' : ℕ ≃ ℤ × ℕ := Nat.pairEquiv.symm.trans
      (Equiv.prodCongr (Denumerable.eqv ℤ).symm (Equiv.refl ℕ))
    let C : ℕ → Set X := fun n ↦ F (e' n).1 (e' n).2
    let c : ℕ → ℝ := fun n ↦ ((e' n).1 : ℝ) * (ε / 2)
    have hcov : ⋃ n, C n = univ := eq_univ_of_forall fun x ↦ by
      let z : ℤ := ⌊f x / (ε / 2)⌋
      have hε2 : 0 < ε / 2 := half_pos hε
      have hlo : (z : ℝ) * (ε / 2) ≤ f x := (le_div_iff₀ hε2).mp (Int.floor_le (f x / (ε / 2)))
      have hhi : f x < ((z : ℝ) + 1) * (ε / 2) :=
        (div_lt_iff₀ hε2).mp (Int.lt_floor_add_one (f x / (ε / 2)))
      have hxz : x ∈ f ⁻¹' V z := ⟨by linarith, by linarith⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp (hFV z ▸ hxz)
      exact mem_iUnion.mpr ⟨e'.symm (z, j), by simpa [C] using hxj⟩
    obtain ⟨g, hgb1, hgx⟩ := isBaireClassOne_piecewise_closed_cover (fun n ↦ hFc _ _) hcov c
    refine ⟨g, hgb1, fun x ↦ ?_⟩
    obtain ⟨n, hxn, hgn⟩ := hgx x
    have hfxV : f x ∈ V (e' n).1 := by
      change x ∈ f ⁻¹' V (e' n).1; rw [hFV]; exact mem_iUnion.mpr ⟨(e' n).2, hxn⟩
    rw [hgn]
    have h1 : |f x - c n| < ε / 2 := abs_lt.mpr
      ⟨by dsimp only [c]; linarith [hfxV.1], by dsimp only [c]; linarith [hfxV.2]⟩
    linarith
  choose g hgb1 hgdist using happrox
  refine isBaireClassOne_of_tendstoUniformly hgb1 (Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine eventually_atTop.mpr ⟨K, fun n hn x ↦ ?_⟩
  rw [Real.dist_eq]
  have hmono : ((n : ℝ) + 1)⁻¹ ≤ ((K : ℝ) + 1)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  have hK' : ((K : ℝ) + 1)⁻¹ < ε := by simpa [one_div] using hK
  exact (hgdist n x).trans_lt (hmono.trans_lt hK')

/-- **Lebesgue–Hausdorff–Banach Theorem (`ℕ → ℝ` form)**: on any pseudometrizable space `X`,
a map `f : X → (ℕ → ℝ)` is $F_\sigma$-measurable (`Descriptive.IsBaireOne`) if and only if
it is a sequential pointwise limit of continuous maps (`_root_.IsBaireClassOne`). -/
theorem isBaireOne_iff_isBaireClassOne_nat_to_real {X : Type*} [TopologicalSpace X]
    [PseudoMetrizableSpace X] {f : X → ℕ → ℝ} :
    IsBaireOne f ↔ _root_.IsBaireClassOne f := by
  refine ⟨fun hf ↦ ?_, isBaireOne_of_isBaireClassOne⟩
  exact _root_.IsBaireClassOne.pi fun n ↦
    isBaireOne_iff_isBaireClassOne_real.mp ((continuous_apply n).comp_isBaireOne hf)

/-- Every separable metrizable space embeds topologically into `ℕ → ℝ`. -/
theorem exists_isEmbedding_nat_to_real (Y : Type*) [TopologicalSpace Y]
    [SeparableSpace Y] [MetrizableSpace Y] :
    ∃ e : Y → ℕ → ℝ, IsEmbedding e := by
  obtain ⟨j, hj⟩ := TopologicalSpace.exists_isEmbedding_hilbertCube Y
  have hval : IsEmbedding (fun z : TopologicalSpace.HilbertCube ↦ fun n ↦ (z n : ℝ)) :=
    IsEmbedding.piMap fun _ ↦ IsEmbedding.subtypeVal
  exact ⟨(fun z n ↦ (z n : ℝ)) ∘ j, hval.comp hj⟩

/-- **Lebesgue–Hausdorff–Banach Theorem (separable metrizable codomain form)**: for a
pseudometrizable domain `X` and a separable metrizable codomain `Y`, a map `f : X → Y` is
$F_\sigma$-measurable (`Descriptive.IsBaireOne`) if and only if there exists a topological
embedding `e : Y → (ℕ → ℝ)` such that `e ∘ f` is a pointwise limit of continuous maps into
`ℕ → ℝ`. -/
theorem isBaireOne_iff_exists_isEmbedding_nat_to_real_isBaireClassOne
    {X Y : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
    [TopologicalSpace Y] [SeparableSpace Y] [MetrizableSpace Y] {f : X → Y} :
    IsBaireOne f ↔ ∃ e : Y → ℕ → ℝ, IsEmbedding e ∧ _root_.IsBaireClassOne (e ∘ f) := by
  refine ⟨fun hf ↦ ?_,
    fun ⟨e, he, hef⟩ ↦ he.isBaireOne_comp_iff.mp (isBaireOne_of_isBaireClassOne hef)⟩
  obtain ⟨e, he⟩ := exists_isEmbedding_nat_to_real Y
  exact ⟨e, he, isBaireOne_iff_isBaireClassOne_nat_to_real.mp (he.isBaireOne_comp_iff.mpr hf)⟩

end LebesgueHausdorffBanach

/-! ### Countable oscillation-preserving subset lemma and Baire's Grand Theorem -/

section OscillationAndBaireGrand

section OscillationLemmas

variable {X Y : Type*} [TopologicalSpace X] [PseudoEMetricSpace Y]

/-- The oscillation of the domain restriction `K.domRestrict f` at `x : K` equals
`oscillationWithin f K (x : X)`. -/
theorem oscillation_domRestrict_eq_oscillationWithin (f : X → Y) (K : Set X) (x : K) :
    oscillation (K.domRestrict f) x = oscillationWithin f K (x : X) := by
  simp only [oscillation, oscillationWithin, ← map_nhds_subtypeVal, Filter.map_map]; rfl

/-- For `x ∈ K`, `oscillationWithin f K x = 0` holds if and only if the domain restriction
`K.domRestrict f` is continuous at `⟨x, hx⟩`. -/
theorem oscillationWithin_eq_zero_iff_continuousAt_domRestrict (f : X → Y) {K : Set X} {x : X}
    (hx : x ∈ K) : oscillationWithin f K x = 0 ↔ ContinuousAt (K.domRestrict f) ⟨x, hx⟩ := by
  rw [OscillationWithin.eq_zero_iff_continuousWithinAt f hx,
    continuousWithinAt_iff_continuousAt_domRestrict f hx]

/-- If `U` is open and `c ≤ oscillationWithin f K x` for all `x ∈ K ∩ U`, then
`c ≤ oscillationWithin f (closure (K ∩ U)) x` for all `x ∈ closure (K ∩ U)`. -/
theorem le_oscillationWithin_closure_inter_of_isOpen {f : X → Y} {K U : Set X} (hU : IsOpen U)
    {c : ℝ≥0∞} (hc : ∀ x ∈ K ∩ U, c ≤ oscillationWithin f K x) :
    ∀ x ∈ closure (K ∩ U), c ≤ oscillationWithin f (closure (K ∩ U)) x := by
  intro x hx
  simp only [oscillationWithin, Filter.mem_map, le_iInf_iff]
  intro S hS
  obtain ⟨W, hWo, hxW, hWS⟩ := mem_nhdsWithin.mp hS
  obtain ⟨z, hzW, hzKU⟩ := mem_closure_iff.mp hx W hWo hxW
  have hWU_mem : f ⁻¹' S ∈ 𝓝[K] z := mem_nhdsWithin.mpr
    ⟨W ∩ U, hWo.inter hU, ⟨hzW, hzKU.2⟩,
      fun w ⟨⟨hwW, hwU⟩, hwK⟩ ↦ hWS ⟨hwW, subset_closure ⟨hwK, hwU⟩⟩⟩
  exact (hc z hzKU).trans (biInf_le (fun T : Set Y ↦ ediam T) hWU_mem)

end OscillationLemmas

/-- **Countable oscillation-preserving subset lemma (ambient form)**: if `f : X → Y` from a
separable pseudometric space `X` into a pseudometric space `Y` satisfies
`c ≤ oscillationWithin f univ x` for every `x : X`, then there exists a countable subset `Q ⊆ X`
such that `c ≤ oscillationWithin f Q x` for every `x : X`. -/
theorem exists_countable_le_oscillationWithin_univ {X Y : Type*}
    [PseudoMetricSpace X] [SeparableSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {c : ℝ≥0∞} (hc : ∀ x : X, c ≤ oscillationWithin f univ x) :
    ∃ Q : Set X, Q.Countable ∧ ∀ x : X, c ≤ oscillationWithin f Q x := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨∅, countable_empty, fun x ↦ hX.elim x⟩
  have _ : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  obtain ⟨B, hBc, -, hBbasis⟩ := TopologicalSpace.exists_countable_basis X
  have hpair (U : B) (k : ℕ) :
      ∃ p : X × X,
        ((U.val.Nonempty → p.1 ∈ U.val ∧ p.2 ∈ U.val) ∧
          (∀ x ∈ U.val, ∀ y ∈ U.val,
            edist (f x) (f y) ≤ edist (f p.1) (f p.2) + ((k : ℝ≥0∞) + 1)⁻¹ ∨
              (k : ℝ≥0∞) ≤ edist (f p.1) (f p.2))) := by
    by_cases hne : U.val.Nonempty
    · by_cases hd : ediam (f '' U.val) = ⊤
      · have hnotle : ¬ ediam (f '' U.val) ≤ (k : ℝ≥0∞) :=
          not_le_of_gt (hd ▸ ENNReal.natCast_lt_top k)
        rw [Metric.ediam_image_le_iff] at hnotle; push Not at hnotle
        obtain ⟨a, ha, b, hb, hab⟩ := hnotle
        exact ⟨(a, b), fun _ ↦ ⟨ha, hb⟩, fun _ _ _ _ ↦ Or.inr hab.le⟩
      · by_cases hd0 : ediam (f '' U.val) = 0
        · obtain ⟨u₀, hu₀⟩ := hne
          refine ⟨(u₀, u₀), fun _ ↦ ⟨hu₀, hu₀⟩, fun x hx y hy ↦ Or.inl ?_⟩
          exact (hd0 ▸ Metric.edist_le_ediam_of_mem (mem_image_of_mem f hx)
            (mem_image_of_mem f hy)).trans zero_le
        · have hnotle : ¬ ediam (f '' U.val) ≤ ediam (f '' U.val) - ((k : ℝ≥0∞) + 1)⁻¹ :=
            not_le_of_gt (ENNReal.sub_lt_self hd hd0 (ENNReal.inv_ne_zero.mpr (by simp)))
          rw [Metric.ediam_image_le_iff] at hnotle; push Not at hnotle
          obtain ⟨a, ha, b, hb, hab⟩ := hnotle
          refine ⟨(a, b), fun _ ↦ ⟨ha, hb⟩, fun x hx y hy ↦ Or.inl ?_⟩
          exact (Metric.edist_le_ediam_of_mem (mem_image_of_mem f hx)
            (mem_image_of_mem f hy)).trans (tsub_le_iff_right.mp hab.le)
    · exact ⟨(x₀, x₀), fun h ↦ absurd h hne, fun x hx ↦ absurd ⟨x, hx⟩ hne⟩
  choose p hp_mem hp_sup using hpair
  let Q : Set X := ⋃ U : B, ⋃ k : ℕ, ({(p U k).1, (p U k).2} : Set X)
  have hQc : Q.Countable := by
    have _ : Countable B := hBc.to_subtype
    exact countable_iUnion fun _ ↦ countable_iUnion fun _ ↦
      (Set.toFinite ({(p _ _).1, (p _ _).2} : Set X)).countable
  refine ⟨Q, hQc, fun x ↦ ?_⟩
  simp only [oscillationWithin, Filter.mem_map, le_iInf_iff]
  intro S hS
  obtain ⟨W, hWo, hxW, hWS⟩ := mem_nhdsWithin.mp hS
  obtain ⟨U₀, hU₀B, hxU₀, hU₀W⟩ := hBbasis.exists_subset_of_mem_open hxW hWo
  have hcx : c ≤ ediam (f '' U₀) := by
    have hU₀_mem : f ⁻¹' (f '' U₀) ∈ 𝓝[(univ : Set X)] x := by
      rw [nhdsWithin_univ]
      exact Filter.mem_of_superset ((hBbasis.isOpen hU₀B).mem_nhds hxU₀)
        (subset_preimage_image f U₀)
    exact (hc x).trans (biInf_le (fun T : Set Y ↦ ediam T) hU₀_mem)
  refine hcx.trans (Metric.ediam_image_le_iff.mpr fun a ha b hb ↦ ?_)
  have hbound (k : ℕ) :
      edist (f a) (f b) ≤ ediam S + ((k : ℝ≥0∞) + 1)⁻¹ ∨ (k : ℝ≥0∞) ≤ ediam S := by
    have hpm := hp_mem ⟨U₀, hU₀B⟩ k ⟨x, hxU₀⟩
    have hpd : edist (f (p ⟨U₀, hU₀B⟩ k).1) (f (p ⟨U₀, hU₀B⟩ k).2) ≤ ediam S :=
      Metric.edist_le_ediam_of_mem
        (hWS ⟨hU₀W hpm.1, mem_iUnion.mpr ⟨⟨U₀, hU₀B⟩, mem_iUnion.mpr ⟨k, mem_insert _ _⟩⟩⟩)
        (hWS ⟨hU₀W hpm.2, mem_iUnion.mpr ⟨⟨U₀, hU₀B⟩, mem_iUnion.mpr ⟨k, mem_insert_of_mem _ rfl⟩⟩⟩)
    rcases hp_sup ⟨U₀, hU₀B⟩ k a ha b hb with h1 | h2
    · exact Or.inl (h1.trans (add_le_add_left hpd _))
    · exact Or.inr (h2.trans hpd)
  by_cases htop : ediam S = ⊤
  · exact htop ▸ le_top
  · obtain ⟨K, hK⟩ := exists_nat_gt ((ediam S).toReal + 1)
    have hKpos : (0 : ℝ) < (K : ℝ) := by
      have : (0 : ℝ) ≤ (ediam S).toReal := ENNReal.toReal_nonneg; linarith
    have hK' : ediam S < (K : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal htop]
      simpa using (ENNReal.ofReal_lt_ofReal_iff hKpos).mpr (by linarith)
    have hall (k : ℕ) (hk : K ≤ k) : edist (f a) (f b) ≤ ediam S + ((k : ℝ≥0∞) + 1)⁻¹ :=
      (hbound k).resolve_right fun h2 ↦ not_lt_of_ge h2 (hK'.trans_le (by exact_mod_cast hk))
    have hlim : Tendsto (fun k : ℕ ↦ ediam S + ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (ediam S)) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa only [add_zero] using tendsto_const_nhds.add hinv
    exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨K, hall⟩)

/-- **Countable oscillation-preserving subset lemma (compact-subset form)**: for a map `f : X → Y`
from a pseudometric space `X` into a pseudometric space `Y` and a compact subset `K ⊆ X` with
`c ≤ oscillationWithin f K x` for all `x ∈ K`, there exists a countable subset `Q ⊆ K` such that
`c ≤ oscillationWithin f Q x` for all `x ∈ K`. -/
theorem exists_countable_subset_le_oscillationWithin_of_isCompact {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {K : Set X} (hK : IsCompact K) {c : ℝ≥0∞}
    (hc : ∀ x ∈ K, c ≤ oscillationWithin f K x) :
    ∃ Q : Set X, Q ⊆ K ∧ Q.Countable ∧ ∀ x ∈ K, c ≤ oscillationWithin f Q x := by
  have _ : SeparableSpace K := hK.isSeparable.separableSpace
  have hKosc (x : K) : c ≤ oscillationWithin (K.domRestrict f) univ x := by
    rw [oscillationWithin_univ_eq_oscillation, oscillation_domRestrict_eq_oscillationWithin]
    exact hc x.val x.property
  obtain ⟨Q₀, hQ₀c, hQ₀osc⟩ := exists_countable_le_oscillationWithin_univ hKosc
  refine ⟨((↑) : K → X) '' Q₀, Subtype.coe_image_subset K Q₀, hQ₀c.image _, fun x hx ↦ ?_⟩
  have heq : oscillationWithin (K.domRestrict f) Q₀ ⟨x, hx⟩ =
      oscillationWithin f (((↑) : K → X) '' Q₀) x := by
    simp only [oscillationWithin, ← IsEmbedding.subtypeVal.map_nhdsWithin_eq Q₀ ⟨x, hx⟩,
      Filter.map_map]; rfl
  exact heq ▸ hQ₀osc ⟨x, hx⟩

/-- **Baire's Grand Theorem (forward direction)**: if `f : X → Y` is Baire class 1 from a regular
(or Hausdorff, i.e., `R1Space`) space `X` into a separable pseudometrizable space `Y`, then for
every nonempty compact subset `K ⊆ X`, the restriction `K.domRestrict f` has a point of continuity
(in fact, a dense set of continuity points in `K`). -/
theorem IsBaireOne.exists_continuousAt_domRestrict_of_isCompact {X Y : Type*}
    [TopologicalSpace X] [R1Space X] [TopologicalSpace Y] [SeparableSpace Y]
    [PseudoMetrizableSpace Y] {f : X → Y} (hf : IsBaireOne f)
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ x : K, ContinuousAt (K.domRestrict f) x := by
  let _ : PseudoMetricSpace Y := pseudoMetrizableSpacePseudoMetric Y
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have _ : Nonempty K := hKne.to_subtype
  have _ : BaireSpace K := BaireSpace.of_t2Space_locallyCompactSpace
  rcases isEmpty_or_nonempty Y with hY | _
  · exact hY.elim (f hKne.some)
  obtain ⟨d, hd⟩ := exists_dense_seq Y
  let g : K → Y := K.domRestrict f
  have hcov (k : ℕ) : ∃ F : ℕ → Set K, (∀ n, IsClosed (F n)) ∧ (⋃ n, F n = univ) ∧
      ∀ n, ∀ x ∈ F n, ∀ y ∈ F n, dist (g x) (g y) < ((k : ℝ) + 1)⁻¹ := by
    choose A hAc hAeq using fun m ↦
      isBaireOne_iff_exists_isClosed_iUnion.mp (hf.domRestrict K)
        (ball (d m) (((k : ℝ) + 1)⁻¹ / 2)) isOpen_ball
    refine ⟨fun p ↦ A (Nat.unpair p).1 (Nat.unpair p).2, fun p ↦ hAc _ _,
      eq_univ_of_forall fun x ↦ ?_, fun p x hx y hy ↦ ?_⟩
    · obtain ⟨m, hm⟩ := hd.mem_nhds
        (ball_mem_nhds (g x) (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ / 2))
      have hxm : x ∈ g ⁻¹' ball (d m) (((k : ℝ) + 1)⁻¹ / 2) := by
        rw [mem_preimage, mem_ball, dist_comm]; exact mem_ball.mp hm
      obtain ⟨j, hxj⟩ := mem_iUnion.mp (hAeq m ▸ hxm)
      exact mem_iUnion.mpr ⟨Nat.pair m j, by simpa [Nat.unpair_pair] using hxj⟩
    · have hxball : x ∈ g ⁻¹' ball (d (Nat.unpair p).1) (((k : ℝ) + 1)⁻¹ / 2) :=
        hAeq (Nat.unpair p).1 ▸ mem_iUnion.mpr ⟨(Nat.unpair p).2, hx⟩
      have hyball : y ∈ g ⁻¹' ball (d (Nat.unpair p).1) (((k : ℝ) + 1)⁻¹ / 2) :=
        hAeq (Nat.unpair p).1 ▸ mem_iUnion.mpr ⟨(Nat.unpair p).2, hy⟩
      linarith [dist_triangle_right (g x) (g y) (d (Nat.unpair p).1),
        mem_ball.mp hxball, mem_ball.mp hyball]
  choose F hFc hFcov hFdiam using hcov
  have hres : (⋂ k, ⋃ n, interior (F k n)) ∈ residual K :=
    countable_iInter_mem.mpr fun k ↦ by
      have hmem : (⋂ n, (frontier (F k n))ᶜ) ∈ residual K :=
        countable_iInter_mem.mpr fun n ↦
          residual_of_dense_open isClosed_frontier.isOpen_compl <| by
            rw [dense_iff_closure_eq, closure_compl, interior_frontier (hFc k n), compl_empty]
      refine mem_of_superset hmem fun x hx ↦ ?_
      obtain ⟨n, hn⟩ := mem_iUnion.mp ((hFcov k).ge (mem_univ x))
      exact mem_iUnion.mpr ⟨n, self_sdiff_frontier (F k n) ▸ ⟨hn, mem_iInter.mp hx n⟩⟩
  obtain ⟨x, hx⟩ := (dense_of_mem_residual hres).nonempty
  refine ⟨x, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hkε : ((k : ℝ) + 1)⁻¹ < ε := by simpa [one_div] using hk
  obtain ⟨n, hxn⟩ := mem_iUnion.mp (mem_iInter.mp hx k)
  filter_upwards [isOpen_interior.mem_nhds hxn] with y hy
  exact (hFdiam k n y (interior_subset hy) x (interior_subset hxn)).trans hkε

private lemma exists_isCompact_dense_two_sets {X : Type*} [MetricSpace X] [CompleteSpace X]
    {H A B : Set X} (hHc : IsClosed H) (hHne : H.Nonempty)
    (hAd : ∀ U : Set X, IsOpen U → (H ∩ U).Nonempty → (A ∩ H ∩ U).Nonempty)
    (hBd : ∀ U : Set X, IsOpen U → (H ∩ U).Nonempty → (B ∩ H ∩ U).Nonempty) :
    ∃ K : Set X, IsCompact K ∧ K.Nonempty ∧ K ⊆ H ∧
      Dense ((↑) ⁻¹' A : Set K) ∧ Dense ((↑) ⁻¹' B : Set K) := by
  classical
  have ha (x : X) (hx : x ∈ H) (n : ℕ) : ∃ y, y ∈ A ∩ H ∩ ball x (((2 : ℝ)⁻¹) ^ n) :=
    hAd _ isOpen_ball ⟨x, hx, mem_ball_self (by positivity)⟩
  have hb (x : X) (hx : x ∈ H) (n : ℕ) : ∃ y, y ∈ B ∩ H ∩ ball x (((2 : ℝ)⁻¹) ^ n) :=
    hBd _ isOpen_ball ⟨x, hx, mem_ball_self (by positivity)⟩
  let stepA (n : ℕ) (x : X) : X := if hx : x ∈ H then (ha x hx n).choose else x
  let stepB (n : ℕ) (x : X) : X := if hx : x ∈ H then (hb x hx n).choose else x
  have hstepA_spec {n : ℕ} {x : X} (hx : x ∈ H) :
      stepA n x ∈ A ∧ stepA n x ∈ H ∧ dist (stepA n x) x < ((2 : ℝ)⁻¹) ^ n := by
    have h := (ha x hx n).choose_spec
    rw [show stepA n x = (ha x hx n).choose by simp [stepA, hx]]
    exact ⟨h.1.1, h.1.2, mem_ball.mp h.2⟩
  have hstepB_spec {n : ℕ} {x : X} (hx : x ∈ H) :
      stepB n x ∈ B ∧ stepB n x ∈ H ∧ dist (stepB n x) x < ((2 : ℝ)⁻¹) ^ n := by
    have h := (hb x hx n).choose_spec
    rw [show stepB n x = (hb x hx n).choose by simp [stepB, hx]]
    exact ⟨h.1.1, h.1.2, mem_ball.mp h.2⟩
  let x₀ : X := hHne.some
  let S : ℕ → Finset X := Nat.rec {x₀} fun n prev ↦
    prev ∪ prev.image (stepA n) ∪ prev.image (stepB n)
  have hS_mono : ∀ n, S n ⊆ S (n + 1) := fun n x hx ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hS_le : ∀ {a b}, a ≤ b → S a ⊆ S b := fun {a b} hab ↦ by
    induction b, hab using Nat.le_induction with
    | base => exact Subset.rfl
    | succ d _ ih => exact ih.trans (hS_mono d)
  have hS_sub_H : ∀ n, ∀ x ∈ S n, x ∈ H := by
    intro n; induction n with
    | zero => intro x hx; exact Finset.mem_singleton.mp hx ▸ hHne.some_mem
    | succ n ih =>
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases Finset.mem_union.mp hx1 with hxprev | hxA
        · exact ih x hxprev
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hxA; exact (hstepA_spec (ih z hz)).2.1
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx2; exact (hstepB_spec (ih z hz)).2.1
  have hS_dist (N : ℕ) : ∀ m, ∀ y ∈ S (N + m),
      ∃ z ∈ S N, dist y z ≤ 2 * ((2 : ℝ)⁻¹) ^ N - 2 * ((2 : ℝ)⁻¹) ^ (N + m) := by
    intro m; induction m with
    | zero => intro y hy; exact ⟨y, hy, by simp⟩
    | succ m ih =>
      have heq : 2 * ((2 : ℝ)⁻¹) ^ (N + (m + 1)) = ((2 : ℝ)⁻¹) ^ (N + m) := by
        rw [← Nat.add_assoc, pow_succ]; ring
      intro y hy
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · rcases Finset.mem_union.mp hy1 with hyprev | hyA
        · obtain ⟨z, hz, hdz⟩ := ih y hyprev
          have hpow : ((2 : ℝ)⁻¹) ^ (N + (m + 1)) ≤ ((2 : ℝ)⁻¹) ^ (N + m) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ _)
          exact ⟨z, hz, by linarith⟩
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hyA
          obtain ⟨z, hz, hdz⟩ := ih w hw
          have hstep := (hstepA_spec (n := N + m) (hS_sub_H (N + m) w hw)).2.2
          exact ⟨z, hz, by linarith [dist_triangle (stepA (N + m) w) w z]⟩
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy2
        obtain ⟨z, hz, hdz⟩ := ih w hw
        have hstep := (hstepB_spec (n := N + m) (hS_sub_H (N + m) w hw)).2.2
        exact ⟨z, hz, by linarith [dist_triangle (stepB (N + m) w) w z]⟩
  let D : Set X := ⋃ n : ℕ, {x : X | x ∈ S n}
  have hD_tb : TotallyBounded D := Metric.totallyBounded_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨{x : X | x ∈ S N}, (S N).finite_toSet, fun y hy ↦ ?_⟩
    obtain ⟨k, hyk⟩ := mem_iUnion.mp hy
    by_cases hk : k ≤ N
    · exact mem_iUnion₂.mpr ⟨y, hS_le hk hyk, mem_ball_self hε⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hk)
      obtain ⟨z, hz, hdz⟩ := hS_dist N m y hyk
      have hpos : (0 : ℝ) ≤ 2 * ((2 : ℝ)⁻¹) ^ (N + m) := by positivity
      exact mem_iUnion₂.mpr ⟨z, hz, mem_ball.mpr (by linarith)⟩
  let K : Set X := closure D
  have hdense_step {E : Set X} {step : ℕ → X → X}
      (hstep : ∀ {m y}, y ∈ S m →
        step m y ∈ E ∧ step m y ∈ S (m + 1) ∧ dist (step m y) y < ((2 : ℝ)⁻¹) ^ m) :
      Dense ((↑) ⁻¹' E : Set K) := by
    rw [Subtype.dense_iff, Subtype.image_preimage_coe, inter_comm]
    refine closure_minimal (fun y hy ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_) isClosed_closure
    obtain ⟨n₀, hyn₀⟩ := mem_iUnion.mp hy
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    obtain ⟨hE, hmem, hdist⟩ := hstep (hS_le (le_max_left n₀ N) hyn₀)
    have hpow : ((2 : ℝ)⁻¹) ^ max n₀ N ≤ ((2 : ℝ)⁻¹) ^ N :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_right n₀ N)
    exact ⟨step (max n₀ N) y, ⟨hE, subset_closure (mem_iUnion.mpr ⟨max n₀ N + 1, hmem⟩)⟩,
      by rw [dist_comm]; exact (lt_of_lt_of_le hdist hpow).trans hN⟩
  refine ⟨K,
    isCompact_iff_totallyBounded_isComplete.mpr ⟨hD_tb.closure, isClosed_closure.isComplete⟩,
    ⟨x₀, subset_closure (mem_iUnion.mpr ⟨0, Finset.mem_singleton_self x₀⟩)⟩,
    closure_minimal (iUnion_subset fun n x hx ↦ hS_sub_H n x hx) hHc,
    hdense_step (step := stepA) fun {m y} hym ↦ ?_,
    hdense_step (step := stepB) fun {m y} hym ↦ ?_⟩
  · have hsp := hstepA_spec (n := m) (hS_sub_H m y hym)
    refine ⟨hsp.1, ?_, hsp.2.2⟩
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hym))
  · have hsp := hstepB_spec (n := m) (hS_sub_H m y hym)
    exact ⟨hsp.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hym), hsp.2.2⟩

/-- **Baire's Grand Theorem (converse direction)**: if `X` is a Polish space, `Y` is a
pseudometrizable (more generally, perfectly normal) space, and every nonempty compact subset
`K ⊆ X` contains a point of continuity of `K.domRestrict f`, then `f : X → Y` is Baire class 1. -/
theorem isBaireOne_of_forall_isCompact_exists_continuousAt_domRestrict {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PerfectlyNormalSpace Y]
    {f : X → Y}
    (hcont : ∀ K : Set X, IsCompact K → K.Nonempty → ∃ x : K, ContinuousAt (K.domRestrict f) x) :
    IsBaireOne f := by
  classical
  by_contra hf
  obtain ⟨V, F, hVo, hFc, hFV, n₀, hnotsep⟩ :=
    exists_isOpen_and_isClosed_iUnion_and_not_areFσSeparated_of_not_isBaireOne hf
  let A : Set X := f ⁻¹' F n₀
  let B : Set X := f ⁻¹' Vᶜ
  obtain ⟨ℬ, hℬc, -, hℬbasis⟩ := TopologicalSpace.exists_countable_basis X
  let 𝒲 : Set (Set X) := {W ∈ ℬ | AreFσSeparated (A ∩ W) (B ∩ W)}
  let U : Set X := ⋃ W ∈ 𝒲, W
  have hUo : IsOpen U := isOpen_biUnion fun W hW ↦ hℬbasis.isOpen hW.1
  have hU_sep : AreFσSeparated (A ∩ U) (B ∩ U) := by
    choose S hS hAS hBS using fun W : 𝒲 ↦ W.property.2
    have _ : Countable 𝒲 := (hℬc.mono (sep_subset _ _)).to_subtype
    refine ⟨⋃ W : 𝒲, (S W ∩ W.val),
      IsBoldfaceSigma0.iUnion fun W ↦ (hS W).inter
          (hℬbasis.isOpen W.property.1).isBoldfaceSigma0_two,
      fun x ⟨hxA, hxU⟩ ↦ ?_, disjoint_left.mpr fun x ⟨hxB, _⟩ hxT ↦ ?_⟩
    · obtain ⟨W, hW, hxW⟩ := mem_iUnion₂.mp hxU
      exact mem_iUnion.mpr ⟨⟨W, hW⟩, hAS ⟨W, hW⟩ ⟨hxA, hxW⟩, hxW⟩
    · obtain ⟨W, hxSW, hxW⟩ := mem_iUnion.mp hxT
      exact disjoint_left.mp (hBS W) ⟨hxB, hxW⟩ hxSW
  let H : Set X := Uᶜ
  have hHc : IsClosed H := hUo.isClosed_compl
  have hHne : H.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    rw [hemp, inter_univ, inter_univ] at hU_sep
    exact hnotsep hU_sep
  have hnotsep_open (W : Set X) (hWo : IsOpen W) (hHW : (H ∩ W).Nonempty) :
      ¬ AreFσSeparated (A ∩ H ∩ W) (B ∩ H ∩ W) := fun hsepW ↦ by
    obtain ⟨x, hxH, hxW⟩ := hHW
    obtain ⟨W₀, hW₀ℬ, hxW₀, hW₀W⟩ := hℬbasis.exists_subset_of_mem_open hxW hWo
    obtain ⟨S₁, hS₁, hAS₁, hBS₁⟩ := hU_sep
    obtain ⟨S₂, hS₂, hAS₂, hBS₂⟩ := hsepW
    have hW₀_sep : AreFσSeparated (A ∩ W₀) (B ∩ W₀) :=
      ⟨(S₁ ∩ U) ∪ (S₂ ∩ H), (hS₁.inter hUo.isBoldfaceSigma0_two).union
        (hS₂.inter (isBoldfacePi0_one_iff.mpr hHc).isBoldfaceSigma0_succ),
        fun y ⟨hyA, hyW₀⟩ ↦ if hyU : y ∈ U then Or.inl ⟨hAS₁ ⟨hyA, hyU⟩, hyU⟩
          else Or.inr ⟨hAS₂ ⟨⟨hyA, hyU⟩, hW₀W hyW₀⟩, hyU⟩,
        disjoint_left.mpr fun y ⟨hyB, hyW₀⟩ hyS ↦ hyS.elim
          (fun ⟨hyS₁, hyU⟩ ↦ disjoint_left.mp hBS₁ ⟨hyB, hyU⟩ hyS₁)
          (fun ⟨hyS₂, hyH⟩ ↦ disjoint_left.mp hBS₂ ⟨⟨hyB, hyH⟩, hW₀W hyW₀⟩ hyS₂)⟩
    exact hxH (mem_iUnion₂.mpr ⟨W₀, ⟨hW₀ℬ, hW₀_sep⟩, hxW₀⟩)
  have hAd (W : Set X) (hWo : IsOpen W) (hHW : (H ∩ W).Nonempty) : (A ∩ H ∩ W).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    exact hnotsep_open W hWo hHW ⟨∅, IsBoldfaceSigma0.empty, hemp.subset, disjoint_empty _⟩
  have hBd (W : Set X) (hWo : IsOpen W) (hHW : (H ∩ W).Nonempty) : (B ∩ H ∩ W).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    exact hnotsep_open W hWo hHW ⟨univ, IsBoldfaceSigma0.univ, subset_univ _,
      hemp ▸ empty_disjoint _⟩
  let _ : UpgradedIsCompletelyMetrizableSpace X := upgradeIsCompletelyMetrizable X
  obtain ⟨K, hKc, hKne, -, hAdK, hBdK⟩ := exists_isCompact_dense_two_sets hHc hHne hAd hBd
  obtain ⟨x, hxcont⟩ := hcont K hKc hKne
  by_cases hfx : f x.val ∈ V
  · obtain ⟨y, hyB, hyV⟩ := hBdK.inter_nhds_nonempty (hxcont.preimage_mem_nhds (hVo.mem_nhds hfx))
    exact hyB hyV
  · have hfxF : f x.val ∈ (F n₀)ᶜ := fun hmem ↦ hfx (hFV.symm ▸ mem_iUnion.mpr ⟨n₀, hmem⟩)
    obtain ⟨y, hyA, hyFc⟩ :=
      hAdK.inter_nhds_nonempty (hxcont.preimage_mem_nhds ((hFc n₀).isOpen_compl.mem_nhds hfxF))
    exact hyFc hyA

/-- **Baire's Grand Theorem**: for a map `f : X → Y` from a Polish space `X` into a separable
pseudometrizable space `Y`, `f` is Baire class 1 (`Descriptive.IsBaireOne`) if and only if for
every nonempty compact subset `K ⊆ X`, the restriction `K.domRestrict f` has a point of continuity.
-/
theorem baireGrandTheorem {X Y : Type*} [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Y] [SeparableSpace Y] [PseudoMetrizableSpace Y] {f : X → Y} :
    IsBaireOne f ↔
      ∀ K : Set X, IsCompact K → K.Nonempty → ∃ x : K, ContinuousAt (K.domRestrict f) x :=
  ⟨fun hf _ hK hKne ↦ hf.exists_continuousAt_domRestrict_of_isCompact hK hKne,
    isBaireOne_of_forall_isCompact_exists_continuousAt_domRestrict⟩

end OscillationAndBaireGrand

/-! ### Domain-authentic nontrivial witnesses and separations -/

section Witnesses

/-- Nontrivial positive witness on `ℝ`: the `{0}`-indicator `Set.indicator {(0 : ℝ)} 1 : ℝ → ℝ`
is Baire class 1 (`Descriptive.IsBaireOne`) and not continuous. -/
theorem exists_nontrivial_isBaireOne :
    ∃ f : ℝ → ℝ, IsBaireOne f ∧ ¬ Continuous f :=
  ⟨Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ),
    isBaireOne_of_isBaireClassOne isBaireClassOne_indicator_singleton_zero,
    not_continuous_indicator_singleton_zero⟩

/-- Negative witness on `ℝ`: Dirichlet's rational indicator
`Set.indicator (Set.range ((↑) : ℚ → ℝ)) 1 : ℝ → ℝ` is not Baire class 1. -/
theorem not_isBaireOne_indicator_rat_range :
    ¬ IsBaireOne (Set.indicator (Set.range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ)) :=
  fun hf ↦ not_isBaireClassOne_indicator_rat_range (isBaireOne_iff_isBaireClassOne_real.mp hf)

/-- Nontrivial negative witness on `ℝ`: there exists a Borel measurable map `ℝ → ℝ` that is not
Baire class 1 (`Descriptive.IsBaireOne`). -/
theorem exists_not_isBaireOne_real :
    ∃ f : ℝ → ℝ, Measurable f ∧ ¬ IsBaireOne f :=
  ⟨Set.indicator (Set.range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ),
    measurable_indicator_rat_range, not_isBaireOne_indicator_rat_range⟩

/-- Strict separation between `Descriptive.IsBaireOne` ($F_\sigma$-measurability) and
`_root_.IsBaireClassOne` (pointwise limits of continuous maps) for discrete codomains: the Boolean
indicator `({(0 : ℝ)} : Set ℝ).boolIndicator : ℝ → Bool` is `Descriptive.IsBaireOne` because `{0}`
is $\boldsymbol{\Delta}^0_2$, yet is not `_root_.IsBaireClassOne` because every continuous map
`ℝ → Bool` is constant by connectedness of `ℝ`. -/
theorem isBaireOne_and_not_isBaireClassOne_boolIndicator_singleton_zero :
    IsBaireOne ({(0 : ℝ)} : Set ℝ).boolIndicator ∧
      ¬ _root_.IsBaireClassOne ({(0 : ℝ)} : Set ℝ).boolIndicator := by
  refine ⟨isBaireOne_boolIndicator_iff.mpr
    (isBoldfacePi0_one_iff.mpr isClosed_singleton).isBoldfaceDelta0_succ, fun hb1 ↦ ?_⟩
  obtain ⟨g, hgc, hgt⟩ := isBaireClassOne_iff.mp hb1
  have hconst (n : ℕ) (x : ℝ) : g n x = g n 0 := by
    rcases isClopen_iff.mp ((isClopen_discrete {g n 0}).preimage (hgc n)) with hemp | huniv
    · exact ((hemp ▸ (rfl : (0 : ℝ) ∈ g n ⁻¹' {g n 0})) : (0 : ℝ) ∈ (∅ : Set ℝ)).elim
    · exact mem_singleton_iff.mp (huniv.ge (mem_univ x))
  have h0 : Tendsto (fun n ↦ g n 0) atTop (𝓝 true) := by
    have h := hgt 0; rwa [(({(0 : ℝ)} : Set ℝ).mem_iff_boolIndicator 0).mp rfl] at h
  have h1 : Tendsto (fun n ↦ g n 0) atTop (𝓝 false) := by
    have h := hgt 1
    rw [(({(0 : ℝ)} : Set ℝ).notMem_iff_boolIndicator 1).mp one_ne_zero] at h
    simpa only [hconst] using h
  exact (by decide : true ≠ false) (tendsto_nhds_unique h0 h1)

end Witnesses

end Descriptive
