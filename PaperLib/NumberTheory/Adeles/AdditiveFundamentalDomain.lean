module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_2_1.InfiniteDomain
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_2_1.ProperAction
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FundamentalDomain

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.NumberTheory.Cyclotomic.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Fundamental domain of the additive translation action on the adele ring

Let $K$ be a number field with ring of integers $\mathcal{O}_K$ and adele ring
$\mathbb{A}_K = K_\infty \times \mathbb{A}_K^f$. Since the diagonal image of $K$ is discrete
and cocompact in $\mathbb{A}_K$, the quotient $\mathbb{A}_K / K$ is a compact Hausdorff abelian
group.

Fixing any $\mathbb{Z}$-basis $b = (a_i)_{i \in \iota}$ of $\mathcal{O}_K$ (with
$|\iota| = [K : \mathbb{Q}]$), the half-open fundamental parallelepiped
$D_{K,\infty}(b) \subset K_\infty$ and the compact open subring of integral finite adeles
$\widehat{\mathcal{O}}_K \subset \mathbb{A}_K^f$ define the basis-parametrized adelic
fundamental domain
$$D_K(b) := D_{K,\infty}(b) \times \widehat{\mathcal{O}}_K \subset \mathbb{A}_K.$$

This module establishes:
1. Topological properties of $D_K(b)$: relative compactness, explicit closure and interior
   characterizations, non-empty interior, and Borel measurability.
2. Exact additive tiling and disjointness: every $a \in \mathbb{A}_K$ has a unique
   $\xi \in K$ with $a - \xi \in D_K(b)$, so $\mathbb{A}_K = K + D_K(b)$, the translates
   $\xi + D_K(b)$ ($\xi \in K$) are pairwise disjoint (in particular $(\xi + D_K(b)) \cap D_K(b)
   = \emptyset$ for every $\xi \in K^\times$), and the quotient map restricts to a continuous
   bijection $D_K(b) \to \mathbb{A}_K / K$.
3. Local finiteness: for every compact subset $S \subset \mathbb{A}_K$, only finitely many
   $\xi \in K$ satisfy $(\xi + \overline{D_K(b)}) \cap S \neq \emptyset$. In particular,
   $\mathbb{A}_K$ is a countable disjoint union of pre-compact translates of $D_K(b)$.
4. Haar-measure properties: $D_K(b)$ and $\overline{D_K(b)}$ are
   `MeasureTheory.IsAddFundamentalDomain`s for the principal subgroup $K \subset \mathbb{A}_K$
   with positive finite Haar measure, zero-measure frontier, and basis-independent covolume.
5. Bridges to upstream `TauCeti.GlobalNumberFields.adeleFundamentalDomain` (for Mathlib's
   `NumberField.RingOfIntegers.basis K`) and `TauCeti.GlobalNumberFields.ratFundamentalDomain`
   (for $K = \mathbb{Q}$ with basis $\{1\}$), carrying over the additional topological, tiling,
   disjointness, local-finiteness, and Haar-measure corollaries.

## Main declarations

- `NumberField.AdeleRing.fundamentalDomainOfBasis`:
  the basis-parametrized adelic fundamental domain
  $D_K(b) = D_{K,\infty}(b) \times \widehat{\mathcal{O}}_K$.
- `NumberField.AdeleRing.closure_fundamentalDomainOfBasis`,
  `NumberField.AdeleRing.isCompact_closure_fundamentalDomainOfBasis`,
  `NumberField.AdeleRing.interior_fundamentalDomainOfBasis`,
  `NumberField.AdeleRing.nonempty_interior_fundamentalDomainOfBasis`,
  `NumberField.AdeleRing.measurableSet_fundamentalDomainOfBasis`:
  closure, relative compactness, interior, and measurability of $D_K(b)$.
- `NumberField.AdeleRing.existsUnique_sub_algebraMap_mem_fundamentalDomainOfBasis`,
  `NumberField.AdeleRing.existsUnique_decomp_fundamentalDomainOfBasis`,
  `NumberField.AdeleRing.principalSubgroup_add_fundamentalDomainOfBasis`,
  `NumberField.AdeleRing.iUnion_translate_fundamentalDomainOfBasis`,
  `NumberField.AdeleRing.disjoint_translate_fundamentalDomainOfBasis_of_ne_zero`,
  `NumberField.AdeleRing.translate_inter_fundamentalDomainOfBasis_eq_empty`,
  `NumberField.AdeleRing.pairwise_disjoint_translate_fundamentalDomainOfBasis`,
  `NumberField.AdeleRing.quotientEquivFundamentalDomainOfBasis`,
  `NumberField.AdeleRing.surjOn_quotientMk_closure_fundamentalDomainOfBasis`:
  exact tiling $\mathbb{A}_K = K + D_K(b)$, disjointness for $\xi \neq 0$, and quotient
  identifications.
- `NumberField.AdeleRing.finite_translate_closure_fundamentalDomainOfBasis_inter_nonempty`,
  `NumberField.AdeleRing.finite_vadd_closure_fundamentalDomainOfBasis_inter_nonempty`,
  `NumberField.AdeleRing.exists_countable_precompact_disjoint_cover_of_basis`:
  local finiteness of $\overline{D_K(b)}$-translates against compact sets and countable disjoint
  pre-compact covers.
- `NumberField.AdeleRing.isAddFundamentalDomain_fundamentalDomainOfBasis`,
  `NumberField.AdeleRing.measure_fundamentalDomainOfBasis_pos`,
  `NumberField.AdeleRing.measure_fundamentalDomainOfBasis_lt_top`,
  `NumberField.AdeleRing.measure_frontier_fundamentalDomainOfBasis`,
  `NumberField.AdeleRing.fundamentalDomainOfBasis_ae_eq_closure`,
  `NumberField.AdeleRing.isAddFundamentalDomain_closure_fundamentalDomainOfBasis`,
  `NumberField.AdeleRing.measure_fundamentalDomainOfBasis_eq`:
  Haar-measure and `IsAddFundamentalDomain` API.
- `NumberField.AdeleRing.fundamentalDomainOfBasis_ringOfIntegers_basis`,
  `NumberField.AdeleRing.nonempty_interior_adeleFundamentalDomain`,
  `NumberField.AdeleRing.principalSubgroup_add_adeleFundamentalDomain`,
  `NumberField.AdeleRing.iUnion_translate_adeleFundamentalDomain`,
  `NumberField.AdeleRing.disjoint_translate_adeleFundamentalDomain_of_ne_zero`,
  `NumberField.AdeleRing.translate_inter_adeleFundamentalDomain_eq_empty`,
  `NumberField.AdeleRing.pairwise_disjoint_translate_adeleFundamentalDomain`,
  `NumberField.AdeleRing.finite_translate_closure_adeleFundamentalDomain_inter_nonempty`,
  `NumberField.AdeleRing.adeleFundamentalDomain_ae_eq_closure`:
  bridge and corollaries for `TauCeti.GlobalNumberFields.adeleFundamentalDomain`.
- `NumberField.AdeleRing.ratIntegralBasis`,
  `NumberField.AdeleRing.fundamentalDomainOfBasis_ratIntegralBasis`,
  `NumberField.AdeleRing.ratFundamentalDomain_eq_prod`,
  `NumberField.AdeleRing.principalSubgroup_add_ratFundamentalDomain`,
  `NumberField.AdeleRing.pairwise_disjoint_translate_ratFundamentalDomain`,
  `NumberField.AdeleRing.isCompact_closure_ratFundamentalDomain`,
  `NumberField.AdeleRing.finite_translate_closure_ratFundamentalDomain_inter_nonempty`,
  `NumberField.AdeleRing.exists_countable_precompact_disjoint_cover_rat`,
  `NumberField.AdeleRing.isAddFundamentalDomain_ratFundamentalDomain`:
  explicit specialization to $K = \mathbb{Q}$ and bridge to
  `TauCeti.GlobalNumberFields.ratFundamentalDomain`.
-/

public section

open IsDedekindDomain MeasureTheory NumberField
open scoped NumberField.AdeleRing Pointwise

namespace NumberField.AdeleRing

section BasisDomain

variable (K : Type*) [Field K] [NumberField K]

/-- The adelic fundamental domain $D_K(b) := D_{K,\infty}(b) \times \widehat{\mathcal{O}}_K$
inside $\mathbb{A}_K = K_\infty \times \mathbb{A}_K^f$ associated to a $\mathbb{Z}$-basis `b`
of $\mathcal{O}_K$. -/
noncomputable def fundamentalDomainOfBasis {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K)) :
    Set 𝔸[K] :=
  InfiniteAdeleRing.fundamentalDomainOfBasis K b ×ˢ
    (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K])

/-- Definitional unfolding of `NumberField.AdeleRing.fundamentalDomainOfBasis`. -/
theorem fundamentalDomainOfBasis_def {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K)) :
    fundamentalDomainOfBasis K b =
      InfiniteAdeleRing.fundamentalDomainOfBasis K b ×ˢ
        (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K]) := by
  rw [fundamentalDomainOfBasis]

@[simp]
theorem mem_fundamentalDomainOfBasis_iff {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K))
    (a : 𝔸[K]) :
    a ∈ fundamentalDomainOfBasis K b ↔
      a.1 ∈ InfiniteAdeleRing.fundamentalDomainOfBasis K b ∧
        a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K := by
  rw [fundamentalDomainOfBasis_def]
  exact Set.mem_prod

/-- Zero belongs to every adelic fundamental domain $D_K(b)$. -/
theorem zero_mem_fundamentalDomainOfBasis {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K)) :
    (0 : 𝔸[K]) ∈ fundamentalDomainOfBasis K b :=
  (mem_fundamentalDomainOfBasis_iff K b 0).mpr
    ⟨InfiniteAdeleRing.zero_mem_fundamentalDomainOfBasis K b, zero_mem _⟩

/-- Every adelic fundamental domain $D_K(b)$ is non-empty. -/
theorem nonempty_fundamentalDomainOfBasis {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K)) :
    (fundamentalDomainOfBasis K b).Nonempty :=
  ⟨0, zero_mem_fundamentalDomainOfBasis K b⟩

/-- The closure of $D_K(b)$ in $\mathbb{A}_K$ is the product of the closed archimedean
parallelepiped with the integral finite adeles $\widehat{\mathcal{O}}_K$. -/
theorem closure_fundamentalDomainOfBasis {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K)) :
    closure (fundamentalDomainOfBasis K b) =
      closure (InfiniteAdeleRing.fundamentalDomainOfBasis K b) ×ˢ
        (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K]) := by
  rw [fundamentalDomainOfBasis_def]
  change closure (InfiniteAdeleRing.fundamentalDomainOfBasis K b ×ˢ
    (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K])) = _
  rw [closure_prod_eq, (FiniteAdeleRing.isClosed_integralAdeles (𝓞 K) K).closure_eq]

/-- Coordinate characterization of membership in the closure $\overline{D_K(b)}$. -/
theorem mem_closure_fundamentalDomainOfBasis_iff {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K))
    (a : 𝔸[K]) :
    a ∈ closure (fundamentalDomainOfBasis K b) ↔
      (∀ i, (mixedEmbedding.mixedSpaceBasis K b).repr
        (InfiniteAdeleRing.ringEquiv_mixedSpace K a.1) i ∈ Set.Icc (0 : ℝ) 1) ∧
      a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K := by
  rw [closure_fundamentalDomainOfBasis, Set.mem_prod,
    InfiniteAdeleRing.mem_closure_fundamentalDomainOfBasis_iff]
  rfl

/-- The adelic fundamental domain $D_K(b)$ is relatively compact in $\mathbb{A}_K$. -/
theorem isCompact_closure_fundamentalDomainOfBasis {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K)) :
    IsCompact (closure (fundamentalDomainOfBasis K b)) := by
  rw [closure_fundamentalDomainOfBasis]
  exact (InfiniteAdeleRing.isCompact_closure_fundamentalDomainOfBasis K b).prod
    FiniteAdeleRing.isCompact_integralAdeles

/-- The interior of $D_K(b)$ in $\mathbb{A}_K$ is the product of the open archimedean cube with
the open subring $\widehat{\mathcal{O}}_K$. -/
theorem interior_fundamentalDomainOfBasis {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K)) :
    interior (fundamentalDomainOfBasis K b) =
      interior (InfiniteAdeleRing.fundamentalDomainOfBasis K b) ×ˢ
        (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K]) := by
  rw [fundamentalDomainOfBasis_def]
  change interior (InfiniteAdeleRing.fundamentalDomainOfBasis K b ×ˢ
    (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K])) = _
  rw [interior_prod_eq, (FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).interior_eq]

/-- The adelic fundamental domain $D_K(b)$ has non-empty interior in $\mathbb{A}_K$. -/
theorem nonempty_interior_fundamentalDomainOfBasis {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K)) :
    (interior (fundamentalDomainOfBasis K b)).Nonempty := by
  rw [interior_fundamentalDomainOfBasis]
  exact (InfiniteAdeleRing.nonempty_interior_fundamentalDomainOfBasis K b).prod ⟨0, zero_mem _⟩

/-- The adelic fundamental domain $D_K(b)$ is Borel measurable in $\mathbb{A}_K$. -/
theorem measurableSet_fundamentalDomainOfBasis {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K)) :
    MeasurableSet (fundamentalDomainOfBasis K b) := by
  have : Finite ι := mixedEmbedding.finite_of_ringOfIntegers_basis K b
  let B := mixedEmbedding.mixedSpaceBasis K b
  let eL : mixedEmbedding.mixedSpace K ≃L[ℝ] (ι → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv B.equivFun
  let h : InfiniteAdeleRing K ≃ₜ (ι → ℝ) :=
    (InfiniteAdeleRing.homeomorphMixedSpace K).trans eL.toHomeomorph
  have hcoord : ∀ (x : InfiniteAdeleRing K) (i : ι),
      h x i = B.repr (InfiniteAdeleRing.ringEquiv_mixedSpace K x) i := fun x i ↦ by
    simp [h, eL, B]
  have heq : fundamentalDomainOfBasis K b =
      (⋂ i : ι, (fun a : 𝔸[K] ↦ h a.1 i) ⁻¹' (Set.Ici (0 : ℝ) ∩ Set.Iio 1)) ∩
        ((fun a : 𝔸[K] ↦ a.2) ⁻¹' (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K])) := by
    ext a
    simp only [mem_fundamentalDomainOfBasis_iff,
      InfiniteAdeleRing.mem_fundamentalDomainOfBasis_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_Ici, Set.mem_Iio, Set.mem_Ico, SetLike.mem_coe, hcoord, B]
  rw [heq]
  have hsnd : Continuous (fun a : 𝔸[K] ↦ a.2) := continuous_snd
  refine (MeasurableSet.iInter fun i ↦ ?_).inter
    ((FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).preimage hsnd).measurableSet
  have hcont : Continuous (fun a : 𝔸[K] ↦ h a.1 i) :=
    (continuous_apply i).comp (h.continuous.comp continuous_fst)
  rw [Set.preimage_inter]
  exact (isClosed_Ici.preimage hcont).measurableSet.inter
    (isOpen_Iio.preimage hcont).measurableSet

/-! ### Exact additive tiling and disjointness -/

/-- **Unique $K$-translate into $D_K(b)$**: every adele $a \in \mathbb{A}_K$ has a unique
element $\xi \in K$ such that $a - \xi \in D_K(b)$. -/
theorem existsUnique_sub_algebraMap_mem_fundamentalDomainOfBasis {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) (a : 𝔸[K]) :
    ∃! ξ : K, a - algebraMap K 𝔸[K] ξ ∈ fundamentalDomainOfBasis K b := by
  let a' : K∞ × 𝔸ᶠ[K] := a
  obtain ⟨x, hx⟩ :=
    FiniteAdeleRing.exists_forall_sub_algebraMap_mem_adicCompletionIntegers a'.2
  obtain ⟨y, hy, -⟩ := InfiniteAdeleRing.existsUnique_sub_algebraMap_mem_fundamentalDomainOfBasis
    K b (a'.1 - algebraMap K K∞ x)
  have hξ0 : a - algebraMap K 𝔸[K] (x + algebraMap (𝓞 K) K y) ∈
      fundamentalDomainOfBasis K b := by
    rw [mem_fundamentalDomainOfBasis_iff]
    refine ⟨?_, ?_⟩
    · change a'.1 - algebraMap K K∞ (x + algebraMap (𝓞 K) K y) ∈
        InfiniteAdeleRing.fundamentalDomainOfBasis K b
      simpa only [map_add, sub_add_eq_sub_sub] using hy
    · change a'.2 - algebraMap K 𝔸ᶠ[K] (x + algebraMap (𝓞 K) K y) ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K
      exact FiniteAdeleRing.sub_algebraMap_add_algebraMap_mem_integralAdeles
        (FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ by
          rw [FiniteAdeleRing.sub_apply, FiniteAdeleRing.algebraMap_apply]
          exact hx v) y
  refine ⟨x + algebraMap (𝓞 K) K y, hξ0, ?_⟩
  intro ξ hξ
  set ξ₀ : K := x + algebraMap (𝓞 K) K y
  rw [mem_fundamentalDomainOfBasis_iff] at hξ hξ0
  have hdiff_fin : algebraMap K 𝔸ᶠ[K] (ξ - ξ₀) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K := by
    have hsub := sub_mem hξ0.2 hξ.2
    change (a'.2 - algebraMap K 𝔸ᶠ[K] ξ₀) - (a'.2 - algebraMap K 𝔸ᶠ[K] ξ) ∈
      FiniteAdeleRing.integralAdeles (𝓞 K) K at hsub
    convert hsub using 1
    rw [map_sub]
    abel
  obtain ⟨z, hz⟩ := (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff (R := 𝓞 K) (ξ - ξ₀)).mp
    hdiff_fin
  have huniq_inf := InfiniteAdeleRing.existsUnique_sub_algebraMap_mem_fundamentalDomainOfBasis
    K b (a'.1 - algebraMap K K∞ ξ₀)
  have h1 : (a'.1 - algebraMap K K∞ ξ₀) - algebraMap K K∞ (algebraMap (𝓞 K) K z) ∈
      InfiniteAdeleRing.fundamentalDomainOfBasis K b := by
    rw [hz, map_sub]
    convert hξ.1 using 1
    change (a'.1 - algebraMap K K∞ ξ₀) - (algebraMap K K∞ ξ - algebraMap K K∞ ξ₀) =
      a'.1 - algebraMap K K∞ ξ
    abel
  have h0 : (a'.1 - algebraMap K K∞ ξ₀) - algebraMap K K∞ (algebraMap (𝓞 K) K 0) ∈
      InfiniteAdeleRing.fundamentalDomainOfBasis K b := by
    rw [map_zero, map_zero, sub_zero]
    exact hξ0.1
  have hz0 : z = 0 := huniq_inf.unique h1 h0
  have hsub0 : ξ - ξ₀ = 0 := by rw [← hz, hz0, map_zero]
  exact sub_eq_zero.mp hsub0

/-- Additive-shift form of `existsUnique_sub_algebraMap_mem_fundamentalDomainOfBasis`. -/
theorem existsUnique_add_algebraMap_mem_fundamentalDomainOfBasis {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) (a : 𝔸[K]) :
    ∃! ξ : K, algebraMap K 𝔸[K] ξ + a ∈ fundamentalDomainOfBasis K b := by
  obtain ⟨ξ, hξ, huniq⟩ := existsUnique_sub_algebraMap_mem_fundamentalDomainOfBasis K b a
  refine ⟨-ξ, ?_, fun η hη ↦ ?_⟩
  · simpa [map_neg, neg_add_eq_sub] using hξ
  · have hneg : -η = ξ := huniq (-η) (by simpa [map_neg, sub_neg_eq_add, add_comm] using hη)
    rw [← neg_neg η, hneg]

/-- Unique decomposition of any adele $a \in \mathbb{A}_K$ as $a = \xi + d$ with $\xi \in K$
and $d \in D_K(b)$. -/
theorem existsUnique_decomp_fundamentalDomainOfBasis {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) (a : 𝔸[K]) :
    ∃! p : K × 𝔸[K], p.2 ∈ fundamentalDomainOfBasis K b ∧
      algebraMap K 𝔸[K] p.1 + p.2 = a := by
  obtain ⟨ξ, hξ, huniq⟩ := existsUnique_sub_algebraMap_mem_fundamentalDomainOfBasis K b a
  refine ⟨(ξ, a - algebraMap K 𝔸[K] ξ), ⟨hξ, add_sub_cancel _ _⟩, ?_⟩
  rintro ⟨η, d⟩ ⟨hd, hsum⟩
  have hd_eq : d = a - algebraMap K 𝔸[K] η := eq_sub_of_add_eq' hsum
  have hη : η = ξ := huniq η (by dsimp only; rw [← hd_eq]; exact hd)
  exact Prod.ext hη (by rw [hd_eq, hη])

/-- **Covering identity $\mathbb{A}_K = K + D_K(b)$** as a pointwise Minkowski sum of sets in
$\mathbb{A}_K$. -/
theorem principalSubgroup_add_fundamentalDomainOfBasis {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) :
    (AdeleRing.principalSubgroup (𝓞 K) K : Set 𝔸[K]) + fundamentalDomainOfBasis K b =
      Set.univ := by
  refine Set.eq_univ_of_forall fun a ↦ ?_
  obtain ⟨ξ, hξ, -⟩ := existsUnique_sub_algebraMap_mem_fundamentalDomainOfBasis K b a
  exact ⟨algebraMap K 𝔸[K] ξ, ⟨ξ, rfl⟩, a - algebraMap K 𝔸[K] ξ, hξ, add_sub_cancel _ _⟩

/-- **Covering union $\mathbb{A}_K = \bigcup_{\xi \in K} (\xi + D_K(b))$**. -/
theorem iUnion_translate_fundamentalDomainOfBasis {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) :
    (⋃ ξ : K, (fun d : 𝔸[K] ↦ algebraMap K 𝔸[K] ξ + d) '' fundamentalDomainOfBasis K b) =
      Set.univ := by
  refine Set.eq_univ_of_forall fun a ↦ ?_
  obtain ⟨ξ, hξ, -⟩ := existsUnique_sub_algebraMap_mem_fundamentalDomainOfBasis K b a
  exact Set.mem_iUnion.mpr ⟨ξ, a - algebraMap K 𝔸[K] ξ, hξ, add_sub_cancel _ _⟩

/-- Right-translate union form $\mathbb{A}_K = \bigcup_{\xi \in K} (D_K(b) + \xi)$. -/
theorem iUnion_add_translate_fundamentalDomainOfBasis {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) :
    (⋃ ξ : K, (fun d : 𝔸[K] ↦ d + algebraMap K 𝔸[K] ξ) '' fundamentalDomainOfBasis K b) =
      Set.univ := by
  simpa only [add_comm] using iUnion_translate_fundamentalDomainOfBasis K b

/-- **Disjointness for nonzero shifts**: for every $\xi \in K^\times$, the translate
$\xi + D_K(b)$ is disjoint from $D_K(b)$. -/
theorem disjoint_translate_fundamentalDomainOfBasis_of_ne_zero {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) {ξ : K} (hξ : ξ ≠ 0) :
    Disjoint
      ((fun d : 𝔸[K] ↦ algebraMap K 𝔸[K] ξ + d) '' fundamentalDomainOfBasis K b)
      (fundamentalDomainOfBasis K b) := by
  rw [Set.disjoint_left]
  rintro _ ⟨d, hd, rfl⟩ hd'
  have huniq := existsUnique_add_algebraMap_mem_fundamentalDomainOfBasis K b d
  have h0 : algebraMap K 𝔸[K] 0 + d ∈ fundamentalDomainOfBasis K b := by simpa using hd
  exact hξ (huniq.unique hd' h0)

/-- Intersection form $(\xi + D_K(b)) \cap D_K(b) = \emptyset$ for every $\xi \neq 0$ in $K$. -/
theorem translate_inter_fundamentalDomainOfBasis_eq_empty {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) {ξ : K} (hξ : ξ ≠ 0) :
    ((fun d : 𝔸[K] ↦ algebraMap K 𝔸[K] ξ + d) '' fundamentalDomainOfBasis K b) ∩
      fundamentalDomainOfBasis K b = ∅ :=
  (disjoint_translate_fundamentalDomainOfBasis_of_ne_zero K b hξ).inter_eq

/-- The additive $K$-translates of $D_K(b)$ are pairwise disjoint. -/
theorem pairwise_disjoint_translate_fundamentalDomainOfBasis {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) :
    Pairwise (Function.onFun Disjoint fun ξ : K ↦
      (fun d : 𝔸[K] ↦ algebraMap K 𝔸[K] ξ + d) '' fundamentalDomainOfBasis K b) := by
  intro ξ₁ ξ₂ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro a ⟨d₁, hd₁, rfl⟩ ⟨d₂, hd₂, hEq⟩
  dsimp only at hEq
  have h1 : (algebraMap K 𝔸[K] ξ₁ + d₁) - algebraMap K 𝔸[K] ξ₁ ∈
      fundamentalDomainOfBasis K b := by simpa using hd₁
  have h2 : (algebraMap K 𝔸[K] ξ₁ + d₁) - algebraMap K 𝔸[K] ξ₂ ∈
      fundamentalDomainOfBasis K b := by
    rw [← hEq]
    simpa using hd₂
  exact hne ((existsUnique_sub_algebraMap_mem_fundamentalDomainOfBasis K b
    (algebraMap K 𝔸[K] ξ₁ + d₁)).unique h1 h2)

/-- Canonical bijection between the compact Hausdorff quotient $\mathbb{A}_K / K$ and
$D_K(b)$. -/
noncomputable def quotientEquivFundamentalDomainOfBasis {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) :
    (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) ≃ fundamentalDomainOfBasis K b :=
  quotientEquivOfExistsUnique (existsUnique_sub_algebraMap_mem_fundamentalDomainOfBasis K b)

/-- The canonical bijection $D_K(b) \to \mathbb{A}_K / K$ is continuous. -/
theorem continuous_quotientEquivFundamentalDomainOfBasis_symm {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) :
    Continuous (quotientEquivFundamentalDomainOfBasis K b).symm :=
  continuous_quotientEquivOfExistsUnique_symm
    (existsUnique_sub_algebraMap_mem_fundamentalDomainOfBasis K b)

/-- The quotient map $\mathbb{A}_K \to \mathbb{A}_K / K$ maps the compact closure
$\overline{D_K(b)}$ surjectively onto $\mathbb{A}_K / K$. -/
theorem surjOn_quotientMk_closure_fundamentalDomainOfBasis {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) :
    Set.SurjOn (QuotientAddGroup.mk : 𝔸[K] → 𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K)
      (closure (fundamentalDomainOfBasis K b)) Set.univ :=
  surjOn_quotientMk_of_cover fun a ↦
    let ⟨ξ, hξ, _⟩ := existsUnique_sub_algebraMap_mem_fundamentalDomainOfBasis K b a
    ⟨ξ, subset_closure hξ⟩

/-! ### Local finiteness and countable pre-compact covers -/

/-- **Local finiteness of $\overline{D_K(b)}$**: for any compact subset $S \subset \mathbb{A}_K$,
there are only finitely many $\xi \in K$ such that $(\xi + \overline{D_K(b)}) \cap S \neq
\emptyset$. -/
theorem finite_translate_closure_fundamentalDomainOfBasis_inter_nonempty {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) {S : Set 𝔸[K]} (hS : IsCompact S) :
    {ξ : K | (((fun d : 𝔸[K] ↦ algebraMap K 𝔸[K] ξ + d) ''
      closure (fundamentalDomainOfBasis K b)) ∩ S).Nonempty}.Finite :=
  finite_translate_inter_nonempty_of_isCompact
    (isCompact_closure_fundamentalDomainOfBasis K b) hS

/-- Pointwise-`vadd` form of local finiteness for $\overline{D_K(b)}$. -/
theorem finite_vadd_closure_fundamentalDomainOfBasis_inter_nonempty {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) {S : Set 𝔸[K]} (hS : IsCompact S) :
    {ξ : K | ((algebraMap K 𝔸[K] ξ +ᵥ
      closure (fundamentalDomainOfBasis K b)) ∩ S).Nonempty}.Finite :=
  finite_vadd_inter_nonempty_of_isCompact
    (isCompact_closure_fundamentalDomainOfBasis K b) hS

/-- Local finiteness for the half-open fundamental domain $D_K(b)$ itself against any compact
subset $S \subset \mathbb{A}_K$. -/
theorem finite_translate_fundamentalDomainOfBasis_inter_nonempty {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) {S : Set 𝔸[K]} (hS : IsCompact S) :
    {ξ : K | (((fun d : 𝔸[K] ↦ algebraMap K 𝔸[K] ξ + d) ''
      fundamentalDomainOfBasis K b) ∩ S).Nonempty}.Finite :=
  (finite_translate_closure_fundamentalDomainOfBasis_inter_nonempty K b hS).subset fun _ hξ ↦
    hξ.mono (Set.inter_subset_inter_left S (Set.image_mono subset_closure))

/-- Every $K$-translate of $D_K(b)$ is relatively compact in $\mathbb{A}_K$. -/
theorem isCompact_closure_translate_fundamentalDomainOfBasis {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) (ξ : K) :
    IsCompact (closure ((fun d : 𝔸[K] ↦ algebraMap K 𝔸[K] ξ + d) ''
      fundamentalDomainOfBasis K b)) :=
  isCompact_closure_translate_of_isCompact_closure
    (isCompact_closure_fundamentalDomainOfBasis K b) ξ

/-- The adele ring $\mathbb{A}_K$ is a countable disjoint union of relatively compact subsets
given by the $K$-translates of $D_K(b)$. -/
theorem exists_countable_precompact_disjoint_cover_of_basis {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) :
    ∃ S : ℕ → Set 𝔸[K],
      (∀ n, IsCompact (closure (S n))) ∧
      Pairwise (Function.onFun Disjoint S) ∧
      ⋃ n, S n = Set.univ :=
  exists_countable_precompact_disjoint_cover
    (isCompact_closure_fundamentalDomainOfBasis K b)
    (iUnion_translate_fundamentalDomainOfBasis K b)
    (pairwise_disjoint_translate_fundamentalDomainOfBasis K b)

/-! ### Haar measure and `MeasureTheory.IsAddFundamentalDomain` -/

/-- The adelic fundamental domain $D_K(b)$ is a `MeasureTheory.IsAddFundamentalDomain` for the
additive translation action of $K \subset \mathbb{A}_K$ with respect to any measure on
$\mathbb{A}_K$. -/
theorem isAddFundamentalDomain_fundamentalDomainOfBasis {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) (μ : Measure 𝔸[K]) :
    IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 K) K)
      (fundamentalDomainOfBasis K b) μ :=
  isAddFundamentalDomain_of_existsUnique (measurableSet_fundamentalDomainOfBasis K b)
    (existsUnique_sub_algebraMap_mem_fundamentalDomainOfBasis K b) μ

/-- Every additive Haar measure on $\mathbb{A}_K$ assigns strictly positive measure to $D_K(b)$. -/
theorem measure_fundamentalDomainOfBasis_pos {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K))
    (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure] :
    0 < μ (fundamentalDomainOfBasis K b) := by
  have hopen : IsOpen (interior (fundamentalDomainOfBasis K b)) := isOpen_interior
  have hpos : 0 < μ (interior (fundamentalDomainOfBasis K b)) :=
    hopen.measure_pos μ (nonempty_interior_fundamentalDomainOfBasis K b)
  exact hpos.trans_le (measure_mono interior_subset)

/-- Every additive Haar measure on $\mathbb{A}_K$ assigns finite measure to $D_K(b)$. -/
theorem measure_fundamentalDomainOfBasis_lt_top {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K))
    (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure] :
    μ (fundamentalDomainOfBasis K b) < ⊤ :=
  (measure_mono subset_closure).trans_lt
    (isCompact_closure_fundamentalDomainOfBasis K b).measure_lt_top

private lemma measure_closure_face_eq_zero {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K))
    (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure] (i : ι) (c : ℝ) :
    μ ({a : 𝔸[K] | a ∈ closure (fundamentalDomainOfBasis K b) ∧
      (mixedEmbedding.mixedSpaceBasis K b).repr
        (InfiniteAdeleRing.ringEquiv_mixedSpace K a.1) i = c}) = 0 := by
  classical
  have : Finite ι := mixedEmbedding.finite_of_ringOfIntegers_basis K b
  let B := mixedEmbedding.mixedSpaceBasis K b
  let eL : mixedEmbedding.mixedSpace K ≃L[ℝ] (ι → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv B.equivFun
  let h : InfiniteAdeleRing K ≃ₜ (ι → ℝ) :=
    (InfiniteAdeleRing.homeomorphMixedSpace K).trans eL.toHomeomorph
  have hcoord : ∀ (x : InfiniteAdeleRing K) (j : ι),
      h x j = B.repr (InfiniteAdeleRing.ringEquiv_mixedSpace K x) j := fun x j ↦ by
    simp [h, eL, B]
  let F : Set 𝔸[K] := {a : 𝔸[K] | a ∈ closure (fundamentalDomainOfBasis K b) ∧
    B.repr (InfiniteAdeleRing.ringEquiv_mixedSpace K a.1) i = c}
  change μ F = 0
  have hF_closed : IsClosed F := by
    have hF_eq : F = closure (fundamentalDomainOfBasis K b) ∩
        ((fun a : 𝔸[K] ↦ h a.1 i) ⁻¹' {c}) := by
      ext a
      simp [F, hcoord]
    rw [hF_eq]
    exact isClosed_closure.inter
      (isClosed_singleton.preimage ((continuous_apply i).comp (h.continuous.comp continuous_fst)))
  let t : ℕ → 𝔸[K] := fun n ↦
    ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm ((((n : ℝ) + 2)⁻¹) • B i), 0)
  have ht_coord (n : ℕ) (j : ι) :
      B.repr (InfiniteAdeleRing.ringEquiv_mixedSpace K (t n).1) j =
        if j = i then ((n : ℝ) + 2)⁻¹ else 0 := by
    change B.repr (InfiniteAdeleRing.ringEquiv_mixedSpace K
      ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm ((((n : ℝ) + 2)⁻¹) • B i))) j = _
    rw [RingEquiv.apply_symm_apply, map_smul, B.repr_self, smul_apply,
      Finsupp.single_apply]
    split_ifs <;> simp
  let S : ℕ → Set 𝔸[K] := fun n ↦ (fun a : 𝔸[K] ↦ t n + a) '' F
  have hS_pre (n : ℕ) : S n = (fun a : 𝔸[K] ↦ -t n + a) ⁻¹' F := by
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro ha
      exact ⟨-t n + a, ha, add_neg_cancel_left (t n) a⟩
  have hS_meas (n : ℕ) : MeasurableSet (S n) := by
    rw [hS_pre n]
    exact (hF_closed.preimage (continuous_const.add continuous_id)).measurableSet
  have hS_measure (n : ℕ) : μ (S n) = μ F := by
    rw [hS_pre n]
    exact MeasureTheory.measure_preimage_add μ (-t n) F
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hval := congrArg (fun a : 𝔸[K] ↦
      B.repr (InfiniteAdeleRing.ringEquiv_mixedSpace K a.1) i) hxy
    have hadd (k : ℕ) (z : 𝔸[K]) :
        B.repr (InfiniteAdeleRing.ringEquiv_mixedSpace K (t k + z).1) i =
          ((k : ℝ) + 2)⁻¹ + B.repr (InfiniteAdeleRing.ringEquiv_mixedSpace K z.1) i := by
      change B.repr (InfiniteAdeleRing.ringEquiv_mixedSpace K ((t k).1 + z.1)) i = _
      rw [map_add, map_add, add_apply, ht_coord k i, ite_eq_left rfl]
    rw [hadd n y, hadd m x, hx.2, hy.2, add_left_inj, inv_inj, add_left_inj, Nat.cast_inj] at hval
    exact hmn hval.symm
  let C : Set 𝔸[K] := (h.symm '' Set.pi Set.univ (fun _ : ι ↦ Set.Icc (0 : ℝ) 2)) ×ˢ
    (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K])
  have hC_compact : IsCompact C :=
    ((isCompact_univ_pi fun _ : ι ↦ isCompact_Icc).image h.symm.continuous).prod
      FiniteAdeleRing.isCompact_integralAdeles
  have hsub : (⋃ n : ℕ, S n) ⊆ C := by
    rintro _ ⟨_, ⟨n, rfl⟩, x, hx, rfl⟩
    have hxcl := (mem_closure_fundamentalDomainOfBasis_iff K b x).mp hx.1
    refine Set.mem_prod.mpr ⟨?_, ?_⟩
    · refine ⟨h (t n + x).1, ?_, h.symm_apply_apply _⟩
      intro j _
      rw [hcoord]
      change B.repr (InfiniteAdeleRing.ringEquiv_mixedSpace K ((t n).1 + x.1)) j ∈ Set.Icc 0 2
      rw [map_add, map_add, add_apply, ht_coord n j]
      have hxj := hxcl.1 j
      have hpos : (0 : ℝ) ≤ ((n : ℝ) + 2)⁻¹ := by positivity
      have hle1 : ((n : ℝ) + 2)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]
        linarith
      split_ifs
      · exact ⟨by linarith [hxj.1], by linarith [hxj.2]⟩
      · exact ⟨by linarith [hxj.1], by linarith [hxj.2]⟩
    · change (0 : 𝔸ᶠ[K]) + x.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K
      simpa using hxcl.2
  by_contra hF0
  have hsum : ∑' n : ℕ, μ (S n) ≤ μ C := by
    rw [← MeasureTheory.measure_iUnion hS_disj hS_meas]
    exact measure_mono hsub
  simp_rw [hS_measure] at hsum
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hF0] at hsum
  exact (not_le_of_gt hC_compact.measure_lt_top) hsum

/-- The topological frontier of $D_K(b)$ has Haar measure zero. -/
theorem measure_frontier_fundamentalDomainOfBasis {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K))
    (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure] :
    μ (frontier (fundamentalDomainOfBasis K b)) = 0 := by
  have : Finite ι := mixedEmbedding.finite_of_ringOfIntegers_basis K b
  let B := mixedEmbedding.mixedSpaceBasis K b
  have hsub : frontier (fundamentalDomainOfBasis K b) ⊆
      ⋃ i : ι,
        ({a : 𝔸[K] | a ∈ closure (fundamentalDomainOfBasis K b) ∧
            B.repr (InfiniteAdeleRing.ringEquiv_mixedSpace K a.1) i = 0} ∪
         {a : 𝔸[K] | a ∈ closure (fundamentalDomainOfBasis K b) ∧
            B.repr (InfiniteAdeleRing.ringEquiv_mixedSpace K a.1) i = 1}) := by
    intro a ha
    have hcl := (mem_closure_fundamentalDomainOfBasis_iff K b a).mp ha.1
    have hnot : a.1 ∉ interior (InfiniteAdeleRing.fundamentalDomainOfBasis K b) := by
      intro hint
      exact ha.2 (by
        rw [interior_fundamentalDomainOfBasis]
        exact Set.mem_prod.mpr ⟨hint, hcl.2⟩)
    rw [InfiniteAdeleRing.interior_fundamentalDomainOfBasis, Set.mem_ofPred_eq] at hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    have hIcc := hcl.1 i
    have hbd : B.repr (InfiniteAdeleRing.ringEquiv_mixedSpace K a.1) i = 0 ∨
        B.repr (InfiniteAdeleRing.ringEquiv_mixedSpace K a.1) i = 1 := by
      rcases eq_or_lt_of_le hIcc.1 with h0 | h0
      · exact Or.inl h0.symm
      · rcases eq_or_lt_of_le hIcc.2 with h1 | h1
        · exact Or.inr h1
        · exact False.elim (hi ⟨h0, h1⟩)
    exact Set.mem_iUnion.mpr ⟨i, hbd.elim (fun h0 ↦ Or.inl ⟨ha.1, h0⟩)
      (fun h1 ↦ Or.inr ⟨ha.1, h1⟩)⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  exact measure_union_null (measure_closure_face_eq_zero K b μ i 0)
    (measure_closure_face_eq_zero K b μ i 1)

/-- With respect to any additive Haar measure on $\mathbb{A}_K$, the half-open fundamental domain
$D_K(b)$ and its compact closure $\overline{D_K(b)}$ agree almost everywhere. -/
theorem fundamentalDomainOfBasis_ae_eq_closure {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K))
    (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure] :
    fundamentalDomainOfBasis K b =ᵐ[μ] closure (fundamentalDomainOfBasis K b) := by
  rw [MeasureTheory.ae_eq_set]
  refine ⟨measure_mono_null (Set.sdiff_eq_empty.mpr subset_closure).subset measure_empty, ?_⟩
  have hsub : closure (fundamentalDomainOfBasis K b) \ fundamentalDomainOfBasis K b ⊆
      frontier (fundamentalDomainOfBasis K b) :=
    Set.sdiff_subset_sdiff_right interior_subset
  exact measure_mono_null hsub (measure_frontier_fundamentalDomainOfBasis K b μ)

/-- The compact closure $\overline{D_K(b)}$ has the same Haar measure as $D_K(b)$. -/
theorem measure_closure_fundamentalDomainOfBasis {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K))
    (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure] :
    μ (closure (fundamentalDomainOfBasis K b)) = μ (fundamentalDomainOfBasis K b) :=
  (measure_congr (fundamentalDomainOfBasis_ae_eq_closure K b μ)).symm

/-- The compact closure $\overline{D_K(b)}$ is also a `MeasureTheory.IsAddFundamentalDomain` for
$K \subset \mathbb{A}_K$ with respect to any additive Haar measure on $\mathbb{A}_K$. -/
theorem isAddFundamentalDomain_closure_fundamentalDomainOfBasis {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure] :
    IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 K) K)
      (closure (fundamentalDomainOfBasis K b)) μ := by
  have hbase := isAddFundamentalDomain_fundamentalDomainOfBasis K b μ
  have hae := fundamentalDomainOfBasis_ae_eq_closure K b μ
  refine ⟨isClosed_closure.nullMeasurableSet, ?_, ?_⟩
  · exact hbase.ae_covers.mono fun a ⟨g, hg⟩ ↦ ⟨g, subset_closure hg⟩
  · intro g₁ g₂ hne
    have hshift (g : AdeleRing.principalSubgroup (𝓞 K) K) :
        g +ᵥ closure (fundamentalDomainOfBasis K b) =ᵐ[μ]
          g +ᵥ fundamentalDomainOfBasis K b := by
      have hpre (s : Set 𝔸[K]) :
          g +ᵥ s = (fun a : 𝔸[K] ↦ -(g : 𝔸[K]) + a) ⁻¹' s := by
        ext a
        rw [Set.mem_vadd_set_iff_neg_vadd_mem]
        rfl
      rw [hpre, hpre]
      exact (MeasureTheory.measurePreserving_add_left μ
        (-(g : 𝔸[K]))).quasiMeasurePreserving.preimage_ae_eq hae.symm
    exact (hbase.aedisjoint hne).congr (hshift g₁) (hshift g₂)

/-- The Haar measure of $D_K(b)$ is independent of the choice of $\mathbb{Z}$-basis `b` of
$\mathcal{O}_K$. -/
theorem measure_fundamentalDomainOfBasis_eq {ι₁ ι₂ : Type*}
    (b₁ : Module.Basis ι₁ ℤ (𝓞 K)) (b₂ : Module.Basis ι₂ ℤ (𝓞 K))
    (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure] :
    μ (fundamentalDomainOfBasis K b₁) = μ (fundamentalDomainOfBasis K b₂) := by
  have : Countable (AdeleRing.principalSubgroup (𝓞 K) K) := countable_principalSubgroup K
  have h1 := isAddFundamentalDomain_fundamentalDomainOfBasis K b₁ μ
  have h2 := isAddFundamentalDomain_fundamentalDomainOfBasis K b₂ μ
  exact h1.measure_eq h2

/-! ### Bridge to `TauCeti.GlobalNumberFields.adeleFundamentalDomain` -/

/-- For Mathlib's canonical integral basis `NumberField.RingOfIntegers.basis K`,
`fundamentalDomainOfBasis K (RingOfIntegers.basis K)` coincides identically with
`TauCeti.GlobalNumberFields.adeleFundamentalDomain K`. -/
theorem fundamentalDomainOfBasis_ringOfIntegers_basis :
    fundamentalDomainOfBasis K (RingOfIntegers.basis K) =
      TauCeti.GlobalNumberFields.adeleFundamentalDomain K := by
  ext a
  rw [mem_fundamentalDomainOfBasis_iff, InfiniteAdeleRing.mem_fundamentalDomainOfBasis_iff,
    TauCeti.GlobalNumberFields.mem_adeleFundamentalDomain_iff,
    TauCeti.GlobalNumberFields.mem_infiniteAdeleFundamentalDomain_iff,
    mixedEmbedding.mixedSpaceBasis_ringOfIntegers_basis]
  rfl

/-- The canonical adelic fundamental domain `TauCeti.GlobalNumberFields.adeleFundamentalDomain K`
has non-empty interior. -/
theorem nonempty_interior_adeleFundamentalDomain :
    (interior (TauCeti.GlobalNumberFields.adeleFundamentalDomain K)).Nonempty := by
  rw [← fundamentalDomainOfBasis_ringOfIntegers_basis]
  exact nonempty_interior_fundamentalDomainOfBasis K (RingOfIntegers.basis K)

/-- Covering identity $\mathbb{A}_K = K + D_K$ for
`TauCeti.GlobalNumberFields.adeleFundamentalDomain K`. -/
theorem principalSubgroup_add_adeleFundamentalDomain :
    (AdeleRing.principalSubgroup (𝓞 K) K : Set 𝔸[K]) +
      TauCeti.GlobalNumberFields.adeleFundamentalDomain K = Set.univ := by
  rw [← fundamentalDomainOfBasis_ringOfIntegers_basis]
  exact principalSubgroup_add_fundamentalDomainOfBasis K (RingOfIntegers.basis K)

/-- Union identity $\mathbb{A}_K = \bigcup_{\xi \in K} (\xi + D_K)$ for
`TauCeti.GlobalNumberFields.adeleFundamentalDomain K`. -/
theorem iUnion_translate_adeleFundamentalDomain :
    (⋃ ξ : K, (fun d : 𝔸[K] ↦ algebraMap K 𝔸[K] ξ + d) ''
      TauCeti.GlobalNumberFields.adeleFundamentalDomain K) = Set.univ := by
  rw [← fundamentalDomainOfBasis_ringOfIntegers_basis]
  exact iUnion_translate_fundamentalDomainOfBasis K (RingOfIntegers.basis K)

/-- Disjointness $(\xi + D_K) \cap D_K = \emptyset$ for every $\xi \neq 0$ in $K$. -/
theorem disjoint_translate_adeleFundamentalDomain_of_ne_zero {ξ : K} (hξ : ξ ≠ 0) :
    Disjoint
      ((fun d : 𝔸[K] ↦ algebraMap K 𝔸[K] ξ + d) ''
        TauCeti.GlobalNumberFields.adeleFundamentalDomain K)
      (TauCeti.GlobalNumberFields.adeleFundamentalDomain K) := by
  rw [← fundamentalDomainOfBasis_ringOfIntegers_basis]
  exact disjoint_translate_fundamentalDomainOfBasis_of_ne_zero K (RingOfIntegers.basis K) hξ

/-- Empty-intersection form $(\xi + D_K) \cap D_K = \emptyset$ for $\xi \neq 0$ in $K$. -/
theorem translate_inter_adeleFundamentalDomain_eq_empty {ξ : K} (hξ : ξ ≠ 0) :
    ((fun d : 𝔸[K] ↦ algebraMap K 𝔸[K] ξ + d) ''
      TauCeti.GlobalNumberFields.adeleFundamentalDomain K) ∩
      TauCeti.GlobalNumberFields.adeleFundamentalDomain K = ∅ := by
  rw [← fundamentalDomainOfBasis_ringOfIntegers_basis]
  exact translate_inter_fundamentalDomainOfBasis_eq_empty K (RingOfIntegers.basis K) hξ

/-- Pairwise disjointness of all $K$-translates of
`TauCeti.GlobalNumberFields.adeleFundamentalDomain K`. -/
theorem pairwise_disjoint_translate_adeleFundamentalDomain :
    Pairwise (Function.onFun Disjoint fun ξ : K ↦
      (fun d : 𝔸[K] ↦ algebraMap K 𝔸[K] ξ + d) ''
        TauCeti.GlobalNumberFields.adeleFundamentalDomain K) := by
  rw [← fundamentalDomainOfBasis_ringOfIntegers_basis]
  exact pairwise_disjoint_translate_fundamentalDomainOfBasis K (RingOfIntegers.basis K)

/-- Local finiteness of $\overline{D_K}$-translates against any compact subset $S \subset
\mathbb{A}_K$. -/
theorem finite_translate_closure_adeleFundamentalDomain_inter_nonempty {S : Set 𝔸[K]}
    (hS : IsCompact S) :
    {ξ : K | (((fun d : 𝔸[K] ↦ algebraMap K 𝔸[K] ξ + d) ''
      closure (TauCeti.GlobalNumberFields.adeleFundamentalDomain K)) ∩ S).Nonempty}.Finite := by
  rw [← fundamentalDomainOfBasis_ringOfIntegers_basis]
  exact finite_translate_closure_fundamentalDomainOfBasis_inter_nonempty K
    (RingOfIntegers.basis K) hS

/-- The canonical adelic fundamental domain `TauCeti.GlobalNumberFields.adeleFundamentalDomain K`
agrees almost everywhere with its compact closure for any additive Haar measure. -/
theorem adeleFundamentalDomain_ae_eq_closure (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure] :
    TauCeti.GlobalNumberFields.adeleFundamentalDomain K =ᵐ[μ]
      closure (TauCeti.GlobalNumberFields.adeleFundamentalDomain K) := by
  rw [← fundamentalDomainOfBasis_ringOfIntegers_basis]
  exact fundamentalDomainOfBasis_ae_eq_closure K (RingOfIntegers.basis K) μ

end BasisDomain

/-! ### Explicit specialization to $K = \mathbb{Q}$ -/

section RatExample

/-- The standard unit $\mathbb{Z}$-basis $\{1\}$ of $\mathcal{O}_{\mathbb{Q}} \cong \mathbb{Z}$. -/
noncomputable def ratIntegralBasis : Module.Basis Unit ℤ (𝓞 ℚ) :=
  (Module.Basis.singleton Unit ℤ).map Rat.ringOfIntegersEquiv.symm.toIntLinearEquiv

@[simp]
theorem ratIntegralBasis_apply (u : Unit) : ratIntegralBasis u = 1 := by
  rw [ratIntegralBasis]
  simp

/-- For $K = \mathbb{Q}$ with the standard unit $\mathbb{Z}$-basis $\{1\}$ of
$\mathcal{O}_{\mathbb{Q}}$, `fundamentalDomainOfBasis ℚ ratIntegralBasis` coincides identically
with `TauCeti.GlobalNumberFields.ratFundamentalDomain`. -/
theorem fundamentalDomainOfBasis_ratIntegralBasis :
    fundamentalDomainOfBasis ℚ ratIntegralBasis =
      TauCeti.GlobalNumberFields.ratFundamentalDomain := by
  ext a
  rw [mem_fundamentalDomainOfBasis_iff, InfiniteAdeleRing.mem_fundamentalDomainOfBasis_iff,
    TauCeti.GlobalNumberFields.mem_ratFundamentalDomain_iff,
    FiniteAdeleRing.mem_integralAdeles]
  refine and_congr ?_ Iff.rfl
  let B := mixedEmbedding.mixedSpaceBasis ℚ ratIntegralBasis
  have hB : B () = (1 : mixedEmbedding.mixedSpace ℚ) := by
    rw [mixedEmbedding.mixedSpaceBasis_apply, ratIntegralBasis_apply, map_one, map_one]
  have hcoord : B.repr (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ a.1) () =
      AdeleRing.ratRealComponent a := by
    have hsum := B.sum_repr (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ a.1)
    rw [Finset.univ_unique, Finset.sum_singleton, hB] at hsum
    have h1 := congrArg (fun p : mixedEmbedding.mixedSpace ℚ ↦
      p.1 ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩) hsum
    simpa [AdeleRing.ratRealComponent_apply] using h1
  constructor
  · intro h
    rw [← hcoord]
    exact h ()
  · intro h i
    rcases i with ⟨⟩
    rw [hcoord]
    exact h

/-- Product-set identification $D_{\mathbb{Q}} = [0, 1) \times \widehat{\mathbb{Z}}$ under the
canonical homeomorphism $\mathbb{A}_{\mathbb{Q}, \infty} \simeq_t \mathbb{R}$. -/
theorem ratFundamentalDomain_eq_prod :
    TauCeti.GlobalNumberFields.ratFundamentalDomain =
      (InfiniteAdeleRing.ratRealHomeomorph ⁻¹' Set.Ico (0 : ℝ) 1) ×ˢ
        (FiniteAdeleRing.integralAdeles (𝓞 ℚ) ℚ : Set 𝔸ᶠ[ℚ]) := by
  ext a
  rw [TauCeti.GlobalNumberFields.mem_ratFundamentalDomain_iff, Set.mem_prod, Set.mem_preimage,
    InfiniteAdeleRing.ratRealHomeomorph_fst_eq_ratRealComponent,
    SetLike.mem_coe, FiniteAdeleRing.mem_integralAdeles]

/-- Covering identity
$\mathbb{A}_{\mathbb{Q}} = \mathbb{Q} + ([0, 1) \times \widehat{\mathbb{Z}})$. -/
theorem principalSubgroup_add_ratFundamentalDomain :
    (AdeleRing.principalSubgroup (𝓞 ℚ) ℚ : Set 𝔸[ℚ]) +
      TauCeti.GlobalNumberFields.ratFundamentalDomain = Set.univ := by
  rw [← fundamentalDomainOfBasis_ratIntegralBasis]
  exact principalSubgroup_add_fundamentalDomainOfBasis ℚ ratIntegralBasis

/-- The rational translates $q + ([0, 1) \times \widehat{\mathbb{Z}})$ ($q \in \mathbb{Q}$) are
pairwise disjoint. -/
theorem pairwise_disjoint_translate_ratFundamentalDomain :
    Pairwise (Function.onFun Disjoint fun q : ℚ ↦
      (fun d : 𝔸[ℚ] ↦ algebraMap ℚ 𝔸[ℚ] q + d) ''
        TauCeti.GlobalNumberFields.ratFundamentalDomain) := by
  rw [← fundamentalDomainOfBasis_ratIntegralBasis]
  exact pairwise_disjoint_translate_fundamentalDomainOfBasis ℚ ratIntegralBasis

/-- For every nonzero $q \in \mathbb{Q}$, the translate $q + D_{\mathbb{Q}}$ is disjoint from
$D_{\mathbb{Q}}$. -/
theorem disjoint_translate_ratFundamentalDomain_of_ne_zero {q : ℚ} (hq : q ≠ 0) :
    Disjoint
      ((fun d : 𝔸[ℚ] ↦ algebraMap ℚ 𝔸[ℚ] q + d) ''
        TauCeti.GlobalNumberFields.ratFundamentalDomain)
      TauCeti.GlobalNumberFields.ratFundamentalDomain := by
  rw [← fundamentalDomainOfBasis_ratIntegralBasis]
  exact disjoint_translate_fundamentalDomainOfBasis_of_ne_zero ℚ ratIntegralBasis hq

/-- The rational adelic fundamental domain $[0, 1) \times \widehat{\mathbb{Z}}$ is relatively
compact in $\mathbb{A}_{\mathbb{Q}}$. -/
theorem isCompact_closure_ratFundamentalDomain :
    IsCompact (closure TauCeti.GlobalNumberFields.ratFundamentalDomain) := by
  rw [← fundamentalDomainOfBasis_ratIntegralBasis]
  exact isCompact_closure_fundamentalDomainOfBasis ℚ ratIntegralBasis

/-- The rational adelic fundamental domain $[0, 1) \times \widehat{\mathbb{Z}}$ has non-empty
interior in $\mathbb{A}_{\mathbb{Q}}$. -/
theorem nonempty_interior_ratFundamentalDomain :
    (interior TauCeti.GlobalNumberFields.ratFundamentalDomain).Nonempty := by
  rw [← fundamentalDomainOfBasis_ratIntegralBasis]
  exact nonempty_interior_fundamentalDomainOfBasis ℚ ratIntegralBasis

/-- Local finiteness for the closure of $[0, 1) \times \widehat{\mathbb{Z}}$ against any compact
subset $S \subset \mathbb{A}_{\mathbb{Q}}$. -/
theorem finite_translate_closure_ratFundamentalDomain_inter_nonempty {S : Set 𝔸[ℚ]}
    (hS : IsCompact S) :
    {q : ℚ | (((fun d : 𝔸[ℚ] ↦ algebraMap ℚ 𝔸[ℚ] q + d) ''
      closure TauCeti.GlobalNumberFields.ratFundamentalDomain) ∩ S).Nonempty}.Finite := by
  rw [← fundamentalDomainOfBasis_ratIntegralBasis]
  exact finite_translate_closure_fundamentalDomainOfBasis_inter_nonempty ℚ ratIntegralBasis hS

/-- The rational adele ring $\mathbb{A}_{\mathbb{Q}}$ is a countable disjoint union of
relatively compact subsets. -/
theorem exists_countable_precompact_disjoint_cover_rat :
    ∃ S : ℕ → Set 𝔸[ℚ],
      (∀ n, IsCompact (closure (S n))) ∧
      Pairwise (Function.onFun Disjoint S) ∧
      ⋃ n, S n = Set.univ :=
  exists_countable_precompact_disjoint_cover_of_basis ℚ ratIntegralBasis

/-- The rational adelic fundamental domain $[0, 1) \times \widehat{\mathbb{Z}}$ is a
`MeasureTheory.IsAddFundamentalDomain` for $\mathbb{Q} \subset \mathbb{A}_{\mathbb{Q}}$. -/
theorem isAddFundamentalDomain_ratFundamentalDomain (μ : Measure 𝔸[ℚ]) :
    IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 ℚ) ℚ)
      TauCeti.GlobalNumberFields.ratFundamentalDomain μ := by
  rw [← fundamentalDomainOfBasis_ratIntegralBasis]
  exact isAddFundamentalDomain_fundamentalDomainOfBasis ℚ ratIntegralBasis μ

end RatExample

end NumberField.AdeleRing

/-! ### Non-vacuity check on a degree-2 imaginary quadratic number field -/

private theorem nonvacuity_cyclotomic_four :
    IsCompact (closure
      (TauCeti.GlobalNumberFields.adeleFundamentalDomain (CyclotomicField 4 ℚ))) ∧
    (interior
      (TauCeti.GlobalNumberFields.adeleFundamentalDomain (CyclotomicField 4 ℚ))).Nonempty ∧
    ((NumberField.AdeleRing.principalSubgroup (𝓞 (CyclotomicField 4 ℚ))
        (CyclotomicField 4 ℚ) : Set 𝔸[CyclotomicField 4 ℚ]) +
      TauCeti.GlobalNumberFields.adeleFundamentalDomain (CyclotomicField 4 ℚ) = Set.univ) :=
  ⟨TauCeti.GlobalNumberFields.isCompact_closure_adeleFundamentalDomain (CyclotomicField 4 ℚ),
   NumberField.AdeleRing.nonempty_interior_adeleFundamentalDomain (CyclotomicField 4 ℚ),
   NumberField.AdeleRing.principalSubgroup_add_adeleFundamentalDomain (CyclotomicField 4 ℚ)⟩
