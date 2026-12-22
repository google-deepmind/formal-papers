module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.RatFundamentalDomain

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Archimedean fundamental parallelepipeds for number fields

For a number field $K$, fixing any $\mathbb{Z}$-basis $b = (a_i)_{i \in \iota}$ of the ring of
integers $\mathcal{O}_K$ yields an $\mathbb{R}$-basis of the Minkowski mixed space
$\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}$, and hence via the canonical topological ring
isomorphism $K_\infty \simeq \mathbb{R}^{r_1} \times \mathbb{C}^{r_2}$ a half-open fundamental
parallelepiped $D_{K,\infty}(b) \subset K_\infty$ for the additive translation action of
$\mathcal{O}_K$.

This file establishes the basis-transport, topological (closure, compactness, interior,
measurability), and exact $\mathcal{O}_K$-tiling properties of $D_{K,\infty}(b)$, together with
the canonical specialization to `NumberField.RingOfIntegers.basis K` and the explicit topological
ring isomorphism $\mathbb{A}_{\mathbb{Q}, \infty} \simeq \mathbb{R}$.

## Main declarations

- `NumberField.mixedEmbedding.ringOfIntegersEquivIntegerLattice`: the $\mathbb{Z}$-linear
  equivalence between $\mathcal{O}_K$ and `NumberField.mixedEmbedding.integerLattice K`.
- `NumberField.mixedEmbedding.mixedSpaceBasis`: the $\mathbb{R}$-basis of the Minkowski mixed
  space induced by any $\mathbb{Z}$-basis of $\mathcal{O}_K$, together with
  `NumberField.mixedEmbedding.span_int_mixedSpaceBasis`,
  `NumberField.mixedEmbedding.mixedSpaceBasis_ringOfIntegers_basis`,
  `NumberField.mixedEmbedding.finite_of_ringOfIntegers_basis`, and
  `NumberField.mixedEmbedding.card_eq_finrank_of_ringOfIntegers_basis`.
- `NumberField.InfiniteAdeleRing.fundamentalDomainOfBasis` and
  `NumberField.InfiniteAdeleRing.fundamentalDomain`: the half-open archimedean fundamental
  parallelepiped $D_{K,\infty}(b) \subset K_\infty$ and its canonical specialization.
- `NumberField.InfiniteAdeleRing.mem_fundamentalDomainOfBasis_iff`,
  `NumberField.InfiniteAdeleRing.mem_fundamentalDomainOfBasis_iff_exists_sum`,
  `NumberField.InfiniteAdeleRing.mem_closure_fundamentalDomainOfBasis_iff`,
  `NumberField.InfiniteAdeleRing.closure_fundamentalDomainOfBasis`,
  `NumberField.InfiniteAdeleRing.isCompact_closure_fundamentalDomainOfBasis`,
  `NumberField.InfiniteAdeleRing.interior_fundamentalDomainOfBasis`,
  `NumberField.InfiniteAdeleRing.nonempty_interior_fundamentalDomainOfBasis`,
  `NumberField.InfiniteAdeleRing.measurableSet_fundamentalDomainOfBasis`:
  membership, closure, relative compactness, interior, and measurability of $D_{K,\infty}(b)$.
- `NumberField.InfiniteAdeleRing.existsUnique_sub_algebraMap_mem_fundamentalDomainOfBasis`,
  `NumberField.InfiniteAdeleRing.existsUnique_add_algebraMap_mem_fundamentalDomainOfBasis`,
  `NumberField.InfiniteAdeleRing.disjoint_translate_fundamentalDomainOfBasis_of_ne_zero`:
  exact tiling and disjointness of $\mathcal{O}_K$-translates in $K_\infty$.
- `NumberField.InfiniteAdeleRing.ratRealRingEquiv` and
  `NumberField.InfiniteAdeleRing.ratRealHomeomorph`: the canonical ring isomorphism and
  homeomorphism $\mathbb{A}_{\mathbb{Q}, \infty} \simeq \mathbb{R}$.
-/

public section

open NumberField
open scoped NumberField.AdeleRing

namespace NumberField.mixedEmbedding

variable (K : Type*) [Field K] [NumberField K]

/-- The canonical $\mathbb{Z}$-linear equivalence between the ring of integers $\mathcal{O}_K$
and its image `NumberField.mixedEmbedding.integerLattice K` in the Minkowski mixed space. -/
noncomputable def ringOfIntegersEquivIntegerLattice :
    𝓞 K ≃ₗ[ℤ] mixedEmbedding.integerLattice K :=
  LinearEquiv.ofInjective
    (((mixedEmbedding K).comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap)
    ((mixedEmbedding K).injective.comp (IsFractionRing.injective (𝓞 K) K))

@[simp]
theorem ringOfIntegersEquivIntegerLattice_apply_coe (a : 𝓞 K) :
    (ringOfIntegersEquivIntegerLattice K a : mixedEmbedding.mixedSpace K) =
      mixedEmbedding K (algebraMap (𝓞 K) K a) := by
  rw [ringOfIntegersEquivIntegerLattice]
  rfl

@[simp]
theorem ringOfIntegersEquivIntegerLattice_symm_apply_coe (x : mixedEmbedding.integerLattice K) :
    mixedEmbedding K (algebraMap (𝓞 K) K ((ringOfIntegersEquivIntegerLattice K).symm x)) =
      (x : mixedEmbedding.mixedSpace K) := by
  have h := (ringOfIntegersEquivIntegerLattice K).apply_symm_apply x
  exact congrArg Subtype.val h

/-- The $\mathbb{R}$-basis of the Minkowski mixed space `mixedSpace K` induced by an arbitrary
$\mathbb{Z}$-basis `b` of $\mathcal{O}_K$. -/
noncomputable def mixedSpaceBasis {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K)) :
    Module.Basis ι ℝ (mixedEmbedding.mixedSpace K) := by
  classical
  exact (b.map (ringOfIntegersEquivIntegerLattice K)).ofZLatticeBasis ℝ
    (mixedEmbedding.integerLattice K)

@[simp]
theorem mixedSpaceBasis_apply {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K)) (i : ι) :
    mixedSpaceBasis K b i = mixedEmbedding K (algebraMap (𝓞 K) K (b i)) := by
  classical
  rw [mixedSpaceBasis]
  simp

/-- The $\mathbb{Z}$-span of `mixedSpaceBasis K b` equals the integer lattice in the Minkowski
mixed space. -/
theorem span_int_mixedSpaceBasis {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K)) :
    Submodule.span ℤ (Set.range (mixedSpaceBasis K b)) = mixedEmbedding.integerLattice K := by
  classical
  rw [mixedSpaceBasis]
  exact (b.map (ringOfIntegersEquivIntegerLattice K)).ofZLatticeBasis_span ℝ

/-- For Mathlib's canonical integral basis `NumberField.RingOfIntegers.basis K`, the induced
basis `mixedSpaceBasis` coincides with `NumberField.mixedEmbedding.latticeBasis K`. -/
theorem mixedSpaceBasis_ringOfIntegers_basis :
    mixedSpaceBasis K (RingOfIntegers.basis K) = mixedEmbedding.latticeBasis K :=
  DFunLike.coe_injective <| funext fun i ↦ by
    rw [mixedSpaceBasis_apply, mixedEmbedding.latticeBasis_apply, integralBasis_apply]

/-- The index type of any $\mathbb{Z}$-basis of $\mathcal{O}_K$ is finite. -/
theorem finite_of_ringOfIntegers_basis {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K)) :
    Finite ι :=
  Finite.of_equiv _ ((RingOfIntegers.basis K).indexEquiv b)

/-- Every $\mathbb{Z}$-basis of $\mathcal{O}_K$ has cardinality equal to the degree
$[K : \mathbb{Q}]$. -/
theorem card_eq_finrank_of_ringOfIntegers_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℤ (𝓞 K)) :
    Fintype.card ι = Module.finrank ℚ K := by
  rw [← RingOfIntegers.rank K, Module.finrank_eq_card_basis b]

end NumberField.mixedEmbedding

namespace NumberField.InfiniteAdeleRing

section BasisDomain

variable (K : Type*) [Field K] [NumberField K]

/-- The half-open archimedean fundamental parallelepiped $D_{K,\infty}(b) \subset K_\infty$
associated to a $\mathbb{Z}$-basis `b` of $\mathcal{O}_K$. -/
noncomputable def fundamentalDomainOfBasis {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K)) :
    Set (InfiniteAdeleRing K) :=
  {x | ∀ i, (mixedEmbedding.mixedSpaceBasis K b).repr
    (InfiniteAdeleRing.ringEquiv_mixedSpace K x) i ∈ Set.Ico (0 : ℝ) 1}

/-- Definitional unfolding of `NumberField.InfiniteAdeleRing.fundamentalDomainOfBasis`. -/
theorem fundamentalDomainOfBasis_def {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K)) :
    fundamentalDomainOfBasis K b =
      {x | ∀ i, (mixedEmbedding.mixedSpaceBasis K b).repr
        (InfiniteAdeleRing.ringEquiv_mixedSpace K x) i ∈ Set.Ico (0 : ℝ) 1} := by
  rw [fundamentalDomainOfBasis]

@[simp]
theorem mem_fundamentalDomainOfBasis_iff {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K))
    (x : InfiniteAdeleRing K) :
    x ∈ fundamentalDomainOfBasis K b ↔
      ∀ i, (mixedEmbedding.mixedSpaceBasis K b).repr
        (InfiniteAdeleRing.ringEquiv_mixedSpace K x) i ∈ Set.Ico (0 : ℝ) 1 := by
  rw [fundamentalDomainOfBasis_def]
  rfl

/-- Coordinate-expansion characterization of $D_{K,\infty}(b)$: an infinite adele lies in
$D_{K,\infty}(b)$ if and only if its mixed-space image is a real linear combination of the basis
elements with coefficients in $[0, 1)$. -/
theorem mem_fundamentalDomainOfBasis_iff_exists_sum {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℤ (𝓞 K)) (x : InfiniteAdeleRing K) :
    x ∈ fundamentalDomainOfBasis K b ↔
      ∃ t : ι → ℝ, (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧
        InfiniteAdeleRing.ringEquiv_mixedSpace K x =
          ∑ i, t i • mixedEmbedding K (algebraMap (𝓞 K) K (b i)) := by
  let B := mixedEmbedding.mixedSpaceBasis K b
  rw [mem_fundamentalDomainOfBasis_iff]
  refine ⟨fun hx ↦ ⟨fun i ↦ B.repr (ringEquiv_mixedSpace K x) i, hx, ?_⟩, ?_⟩
  · conv_lhs => rw [← B.sum_repr (ringEquiv_mixedSpace K x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mixedEmbedding.mixedSpaceBasis_apply]
  · rintro ⟨t, ht, hx⟩ i
    have hrepr : B.repr (ringEquiv_mixedSpace K x) i = t i := by
      rw [hx]
      have hsum : ∑ j, t j • mixedEmbedding K (algebraMap (𝓞 K) K (b j)) =
          ∑ j, t j • B j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mixedEmbedding.mixedSpaceBasis_apply]
      rw [hsum, map_sum, sum_apply]
      classical
      simp [B.repr_self, Finsupp.single_apply]
    rw [hrepr]
    exact ht i

/-- Zero belongs to every archimedean fundamental parallelepiped $D_{K,\infty}(b)$. -/
theorem zero_mem_fundamentalDomainOfBasis {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K)) :
    (0 : InfiniteAdeleRing K) ∈ fundamentalDomainOfBasis K b := by
  rw [mem_fundamentalDomainOfBasis_iff]
  intro i
  rw [map_zero, map_zero]
  simp

private lemma homeomorph_equivFun_mixedSpaceBasis {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) :
    ∃ h : InfiniteAdeleRing K ≃ₜ (ι → ℝ),
      ∀ x i, h x i = (mixedEmbedding.mixedSpaceBasis K b).repr
        (InfiniteAdeleRing.ringEquiv_mixedSpace K x) i := by
  have : Finite ι := mixedEmbedding.finite_of_ringOfIntegers_basis K b
  let B := mixedEmbedding.mixedSpaceBasis K b
  let eL : mixedEmbedding.mixedSpace K ≃L[ℝ] (ι → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv B.equivFun
  let h : InfiniteAdeleRing K ≃ₜ (ι → ℝ) :=
    (InfiniteAdeleRing.homeomorphMixedSpace K).trans eL.toHomeomorph
  refine ⟨h, fun x i ↦ ?_⟩
  simp [h, eL, B]

/-- The closure of $D_{K,\infty}(b)$ in $K_\infty$ consists of those infinite adeles whose
basis coordinates all lie in the closed unit interval $[0, 1]$. -/
theorem mem_closure_fundamentalDomainOfBasis_iff {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K))
    (x : InfiniteAdeleRing K) :
    x ∈ closure (fundamentalDomainOfBasis K b) ↔
      ∀ i, (mixedEmbedding.mixedSpaceBasis K b).repr
        (InfiniteAdeleRing.ringEquiv_mixedSpace K x) i ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h, hh⟩ := homeomorph_equivFun_mixedSpaceBasis K b
  have hpre : fundamentalDomainOfBasis K b =
      h ⁻¹' Set.pi Set.univ (fun _ : ι ↦ Set.Ico (0 : ℝ) 1) := by
    ext y
    simp only [mem_fundamentalDomainOfBasis_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, hh]
  rw [hpre, ← h.preimage_closure, closure_pi_set]
  simp only [closure_Ico zero_ne_one, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
    forall_true_left, hh]

/-- The closure of $D_{K,\infty}(b)$ in $K_\infty$ is the preimage of the closed Minkowski
parallelepiped of `mixedSpaceBasis K b`. -/
theorem closure_fundamentalDomainOfBasis {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ (𝓞 K)) :
    closure (fundamentalDomainOfBasis K b) =
      InfiniteAdeleRing.ringEquiv_mixedSpace K ⁻¹'
        parallelepiped ℝ (mixedEmbedding.mixedSpaceBasis K b) := by
  ext x
  rw [mem_closure_fundamentalDomainOfBasis_iff, Set.mem_preimage, parallelepiped_basis_eq]
  rfl

/-- The archimedean fundamental parallelepiped $D_{K,\infty}(b)$ is relatively compact in
$K_\infty$. -/
theorem isCompact_closure_fundamentalDomainOfBasis {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K)) :
    IsCompact (closure (fundamentalDomainOfBasis K b)) := by
  obtain ⟨h, hh⟩ := homeomorph_equivFun_mixedSpaceBasis K b
  have hcl : closure (fundamentalDomainOfBasis K b) =
      h.symm '' Set.pi Set.univ (fun _ : ι ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    rw [mem_closure_fundamentalDomainOfBasis_iff]
    constructor
    · intro hx
      refine ⟨h x, ?_, h.symm_apply_apply x⟩
      intro i _
      rw [hh]
      exact hx i
    · rintro ⟨y, hy, rfl⟩ i
      rw [← hh, h.apply_symm_apply]
      exact hy i (Set.mem_univ i)
  rw [hcl]
  exact (isCompact_univ_pi fun _ : ι ↦ isCompact_Icc).image h.symm.continuous

/-- The interior of $D_{K,\infty}(b)$ in $K_\infty$ consists of those infinite adeles whose
basis coordinates all lie in the open unit interval $(0, 1)$. -/
theorem interior_fundamentalDomainOfBasis {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K)) :
    interior (fundamentalDomainOfBasis K b) =
      {x | ∀ i, (mixedEmbedding.mixedSpaceBasis K b).repr
        (InfiniteAdeleRing.ringEquiv_mixedSpace K x) i ∈ Set.Ioo (0 : ℝ) 1} := by
  have : Finite ι := mixedEmbedding.finite_of_ringOfIntegers_basis K b
  obtain ⟨h, hh⟩ := homeomorph_equivFun_mixedSpaceBasis K b
  have hpre : fundamentalDomainOfBasis K b =
      h ⁻¹' Set.pi Set.univ (fun _ : ι ↦ Set.Ico (0 : ℝ) 1) := by
    ext y
    simp only [mem_fundamentalDomainOfBasis_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, hh]
  rw [hpre, ← h.preimage_interior, interior_pi_set Set.finite_univ]
  ext x
  simp only [interior_Ico, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_ofPred_eq, hh]

/-- The archimedean fundamental parallelepiped $D_{K,\infty}(b)$ has non-empty interior. -/
theorem nonempty_interior_fundamentalDomainOfBasis {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K)) :
    (interior (fundamentalDomainOfBasis K b)).Nonempty := by
  obtain ⟨h, hh⟩ := homeomorph_equivFun_mixedSpaceBasis K b
  refine ⟨h.symm (fun _ ↦ (1 / 2 : ℝ)), ?_⟩
  rw [interior_fundamentalDomainOfBasis]
  intro i
  rw [← hh, h.apply_symm_apply]
  exact ⟨by norm_num, by norm_num⟩

/-- The archimedean fundamental parallelepiped $D_{K,\infty}(b)$ is Borel measurable. -/
theorem measurableSet_fundamentalDomainOfBasis {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K))
    [MeasurableSpace (InfiniteAdeleRing K)] [OpensMeasurableSpace (InfiniteAdeleRing K)] :
    MeasurableSet (fundamentalDomainOfBasis K b) := by
  have : Finite ι := mixedEmbedding.finite_of_ringOfIntegers_basis K b
  obtain ⟨h, hh⟩ := homeomorph_equivFun_mixedSpaceBasis K b
  have heq : fundamentalDomainOfBasis K b =
      ⋂ i : ι, (fun x : InfiniteAdeleRing K ↦ h x i) ⁻¹' (Set.Ici (0 : ℝ) ∩ Set.Iio 1) := by
    ext x
    simp only [mem_fundamentalDomainOfBasis_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio, Set.mem_Ico, hh]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ ?_
  have hcont : Continuous (fun x : InfiniteAdeleRing K ↦ h x i) :=
    (continuous_apply i).comp h.continuous
  rw [Set.preimage_inter]
  exact (isClosed_Ici.preimage hcont).measurableSet.inter
    (isOpen_Iio.preimage hcont).measurableSet

/-- Every infinite adele has a unique $\mathcal{O}_K$-translate by subtraction into
$D_{K,\infty}(b)$. -/
theorem existsUnique_sub_algebraMap_mem_fundamentalDomainOfBasis {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) (x : InfiniteAdeleRing K) :
    ∃! y : 𝓞 K, x - algebraMap K (InfiniteAdeleRing K) (algebraMap (𝓞 K) K y) ∈
      fundamentalDomainOfBasis K b := by
  classical
  have : Finite ι := mixedEmbedding.finite_of_ringOfIntegers_basis K b
  let B := mixedEmbedding.mixedSpaceBasis K b
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  obtain ⟨v, hv, huniq⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain B (e x)
  have hspan : Submodule.span ℤ (Set.range B) = mixedEmbedding.integerLattice K :=
    mixedEmbedding.span_int_mixedSpaceBasis K b
  let vL : mixedEmbedding.integerLattice K := ⟨v.val, hspan ▸ v.property⟩
  let y : 𝓞 K := -((mixedEmbedding.ringOfIntegersEquivIntegerLattice K).symm vL)
  have hmem (z : 𝓞 K) :
      x - algebraMap K (InfiniteAdeleRing K) (algebraMap (𝓞 K) K z) ∈
        fundamentalDomainOfBasis K b ↔
      (⟨-(mixedEmbedding.ringOfIntegersEquivIntegerLattice K z : mixedEmbedding.mixedSpace K),
        hspan.symm ▸ neg_mem (mixedEmbedding.ringOfIntegersEquivIntegerLattice K z).property⟩ :
        Submodule.span ℤ (Set.range B)) +ᵥ e x ∈ ZSpan.fundamentalDomain B := by
    rw [mem_fundamentalDomainOfBasis_iff, ZSpan.mem_fundamentalDomain, map_sub,
      ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
    change (∀ i, B.repr (e x - mixedEmbedding K (algebraMap (𝓞 K) K z)) i ∈ Set.Ico (0 : ℝ) 1) ↔
      (∀ i, B.repr (-(mixedEmbedding K (algebraMap (𝓞 K) K z)) + e x) i ∈ Set.Ico (0 : ℝ) 1)
    rw [neg_add_eq_sub]
  refine ⟨y, ?_, fun z hz ↦ ?_⟩
  · dsimp only
    rw [hmem]
    convert hv using 1
    apply congrArg (· +ᵥ e x)
    apply Subtype.ext
    simp [y, vL]
  · have hzeq := huniq _ ((hmem z).mp hz)
    have hval : -(mixedEmbedding K (algebraMap (𝓞 K) K z)) = (vL : mixedEmbedding.mixedSpace K) :=
      congrArg Subtype.val hzeq
    apply (mixedEmbedding.ringOfIntegersEquivIntegerLattice K).injective
    apply Subtype.ext
    rw [mixedEmbedding.ringOfIntegersEquivIntegerLattice_apply_coe]
    have hyval : (mixedEmbedding.ringOfIntegersEquivIntegerLattice K y :
        mixedEmbedding.mixedSpace K) = -(vL : mixedEmbedding.mixedSpace K) := by
      simp [y]
    rw [hyval, ← hval, neg_neg]

/-- Every infinite adele has a unique additive $\mathcal{O}_K$-translate into
$D_{K,\infty}(b)$. -/
theorem existsUnique_add_algebraMap_mem_fundamentalDomainOfBasis {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) (x : InfiniteAdeleRing K) :
    ∃! y : 𝓞 K, algebraMap K (InfiniteAdeleRing K) (algebraMap (𝓞 K) K y) + x ∈
      fundamentalDomainOfBasis K b := by
  obtain ⟨y, hy, huniq⟩ := existsUnique_sub_algebraMap_mem_fundamentalDomainOfBasis K b x
  refine ⟨-y, ?_, fun z hz ↦ ?_⟩
  · simpa [map_neg, neg_add_eq_sub] using hy
  · have hneg : -z = y := huniq (-z) (by simpa [map_neg, sub_neg_eq_add, add_comm] using hz)
    rw [← neg_neg z, hneg]

/-- For every nonzero algebraic integer $y \in \mathcal{O}_K$, the translate
$y + D_{K,\infty}(b)$ is disjoint from $D_{K,\infty}(b)$. -/
theorem disjoint_translate_fundamentalDomainOfBasis_of_ne_zero {ι : Type*}
    (b : Module.Basis ι ℤ (𝓞 K)) {y : 𝓞 K} (hy : y ≠ 0) :
    Disjoint
      ((fun x : InfiniteAdeleRing K ↦
          algebraMap K (InfiniteAdeleRing K) (algebraMap (𝓞 K) K y) + x) ''
        fundamentalDomainOfBasis K b)
      (fundamentalDomainOfBasis K b) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hx'
  have huniq := existsUnique_add_algebraMap_mem_fundamentalDomainOfBasis K b x
  have h0 : algebraMap K (InfiniteAdeleRing K) (algebraMap (𝓞 K) K (0 : 𝓞 K)) + x ∈
      fundamentalDomainOfBasis K b := by
    simpa using hx
  exact hy (huniq.unique hx' h0)

/-- The canonical archimedean fundamental parallelepiped $D_{K,\infty} \subset K_\infty$
associated to Mathlib's integral basis `NumberField.RingOfIntegers.basis K`. -/
noncomputable def fundamentalDomain : Set (InfiniteAdeleRing K) :=
  fundamentalDomainOfBasis K (RingOfIntegers.basis K)

/-- Definitional unfolding of `NumberField.InfiniteAdeleRing.fundamentalDomain`. -/
theorem fundamentalDomain_def :
    fundamentalDomain K = fundamentalDomainOfBasis K (RingOfIntegers.basis K) := by
  rw [fundamentalDomain]

/-- Membership in the canonical archimedean fundamental parallelepiped in terms of
`NumberField.mixedEmbedding.latticeBasis K`. -/
@[simp]
theorem mem_fundamentalDomain_iff (x : InfiniteAdeleRing K) :
    x ∈ fundamentalDomain K ↔
      ∀ i, (mixedEmbedding.latticeBasis K).repr
        (InfiniteAdeleRing.ringEquiv_mixedSpace K x) i ∈ Set.Ico (0 : ℝ) 1 := by
  rw [fundamentalDomain_def, mem_fundamentalDomainOfBasis_iff,
    mixedEmbedding.mixedSpaceBasis_ringOfIntegers_basis]

end BasisDomain

section RatEquiv

/-- The canonical ring isomorphism $\mathbb{A}_{\mathbb{Q}, \infty} \simeq+* \mathbb{R}$ given by
evaluation at the unique infinite place of $\mathbb{Q}$. -/
noncomputable def ratRealRingEquiv : InfiniteAdeleRing ℚ ≃+* ℝ :=
  (RingEquiv.piUnique (fun w : InfinitePlace ℚ ↦ w.Completion)).trans
    (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace)

/-- The canonical homeomorphism $\mathbb{A}_{\mathbb{Q}, \infty} \simeq_t \mathbb{R}$ given by
evaluation at the unique infinite place of $\mathbb{Q}$. -/
noncomputable def ratRealHomeomorph : InfiniteAdeleRing ℚ ≃ₜ ℝ :=
  (Homeomorph.piUnique (fun w : InfinitePlace ℚ ↦ w.Completion)).trans
    (InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace).toHomeomorph

@[simp]
theorem ratRealRingEquiv_apply (x : InfiniteAdeleRing ℚ) :
    ratRealRingEquiv x =
      InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
        (x Rat.infinitePlace) := by
  rw [ratRealRingEquiv]
  rfl

@[simp]
theorem ratRealHomeomorph_apply (x : InfiniteAdeleRing ℚ) :
    ratRealHomeomorph x =
      InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
        (x Rat.infinitePlace) := by
  rw [ratRealHomeomorph]
  rfl

/-- On rational adeles, `ratRealHomeomorph` of the archimedean component agrees with
`NumberField.AdeleRing.ratRealComponent`. -/
theorem ratRealHomeomorph_fst_eq_ratRealComponent (a : 𝔸[ℚ]) :
    ratRealHomeomorph a.1 = NumberField.AdeleRing.ratRealComponent a := by
  rw [ratRealHomeomorph_apply, AdeleRing.ratRealComponent_apply]

end RatEquiv

end NumberField.InfiniteAdeleRing
