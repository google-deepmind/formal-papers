module

public import PaperLib.Topology.Cardinal.Tightness

import PaperLib.SetTheory.BanachBiorthogonalConsistency.DeltaSystem
import Mathlib.Analysis.Real.Cardinality

/-!
# The Suslin Property of Arbitrary Cartesian Products

This module establishes the countable-cellular-family characterization of the Suslin property
`TopologicalSpace.HasSuslinProperty` ($c(X) \le \aleph_0$), deduces the Suslin property for
separable topological spaces, and proves the **Marczewski–Kunen Product Cellularity Criterion**
(Kunen, *Set Theory*, Theorem II.1.9) and **Marczewski's Product Suslin Theorem** via Shanin's
indexed uncountable $\Delta$-system lemma (`Finset.exists_uncountable_pairwise_inter_eq`):

1. **Separability and cellular families**: a space satisfies `TopologicalSpace.HasSuslinProperty` if
   and only if every cellular family in $X$ is countable, and every separable space satisfies
   `TopologicalSpace.HasSuslinProperty`.
2. **Marczewski–Kunen finite-subproduct reduction**: an arbitrary Tychonoff product
   $\prod_{i \in \iota} Z_i$ satisfies `TopologicalSpace.HasSuslinProperty` whenever every finite
   subproduct $\prod_{i \in s} Z_i$ ($s \subseteq \iota$ finite) does; when every factor $Z_i$ is
   nonempty, the converse holds for both individual factors and finite subproducts.
3. **Marczewski's arbitrary-product theorem**: any Tychonoff product $\prod_{i \in \iota} Z_i$ of
   separable topological spaces satisfies `TopologicalSpace.HasSuslinProperty`.
4. **Sharpness and nontriviality witnesses**: every real power $I \to \mathbb{R}$ satisfies
   `TopologicalSpace.HasSuslinProperty`, including $\mathbb{R} \to \mathbb{R}$ (which fails first
   and second countability) and $\mathcal{P}(\mathcal{P}(\mathbb{N})) \to \mathbb{R}$ (which fails
   separability under standard Lean axioms); conversely, discrete spaces satisfy
   `TopologicalSpace.HasSuslinProperty` if
   and only if they are countable, so any product of nonempty spaces containing an uncountable
   discrete factor (such as $\mathcal{P}(\mathbb{N})$ with the discrete topology $\bot$) fails
   `TopologicalSpace.HasSuslinProperty`.

## Main declarations

- `TopologicalSpace.hasSuslinProperty_iff_forall_isCellularFamily_countable`,
  `TopologicalSpace.HasSuslinProperty.countable_of_isCellularFamily`,
  `TopologicalSpace.HasSuslinProperty.of_separableSpace`: countable-cellular characterization of
  $c(X) \le \aleph_0$ and separability sufficiency.
- `TopologicalSpace.HasSuslinProperty.pi_of_forall_finset`,
  `TopologicalSpace.HasSuslinProperty.of_pi`,
  `TopologicalSpace.hasSuslinProperty_pi_iff_forall_finset`: the Marczewski–Kunen product
  cellularity criterion reducing arbitrary Tychonoff products to finite subproducts.
- `TopologicalSpace.HasSuslinProperty.pi_of_separableSpace`: Marczewski's theorem that arbitrary
  products of separable spaces satisfy the Suslin property.
- `TopologicalSpace.hasSuslinProperty_iff_countable_of_discreteTopology`,
  `TopologicalSpace.not_hasSuslinProperty_of_discreteTopology_of_not_countable`,
  `TopologicalSpace.not_hasSuslinProperty_pi_of_discreteTopology_of_not_countable`: discrete-space
  characterization and uncountable-discrete-factor refutation on products.
- `TopologicalSpace.hasSuslinProperty_pi_real`,
  `TopologicalSpace.hasSuslinProperty_real_pi_real`,
  `TopologicalSpace.not_firstCountableTopology_real_pi_real`,
  `TopologicalSpace.not_secondCountableTopology_real_pi_real`,
  `TopologicalSpace.hasSuslinProperty_set_set_nat_pi_real`,
  `TopologicalSpace.not_separableSpace_set_set_nat_pi_real`,
  `TopologicalSpace.not_hasSuslinProperty_bot_set_nat`,
  `TopologicalSpace.not_hasSuslinProperty_nat_pi_bot_set_nat`: positive and negative sharpness
  witnesses on $\mathbb{R}^{\mathbb{R}}$, $\mathbb{R}^{\mathcal{P}(\mathcal{P}(\mathbb{N}))}$, and
  discrete $\mathcal{P}(\mathbb{N})$ powers.

## References

* Serhii Bardyla, Branislav Novotný, Jaroslav Šupina, *Local and global properties of spaces of
  minimal usco maps*, arXiv:2408.07409 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TopologicalSpace

universe u v

section SeparableAndCellular

open Set Cardinal

/-- A topological space $X$ satisfies `TopologicalSpace.HasSuslinProperty` ($c(X) \le \aleph_0$) if
and only if every cellular family in $X$ is countable. -/
theorem hasSuslinProperty_iff_forall_isCellularFamily_countable (X : Type u)
    [TopologicalSpace X] :
    HasSuslinProperty X ↔ ∀ ⦃C : Set (Set X)⦄, IsCellularFamily C → C.Countable := by
  rw [hasSuslinProperty_iff, cellularity_def]
  refine ⟨fun h C hC ↦ Cardinal.le_aleph0_iff_set_countable.mp
      ((le_csSup (bddAbove_cellularity_set X) ⟨C, hC, rfl⟩).trans h),
    fun h ↦ csSup_le (nonempty_cellularity_set X) ?_⟩
  rintro _ ⟨C, hC, rfl⟩
  exact Cardinal.le_aleph0_iff_set_countable.mpr (h hC)

/-- In a topological space satisfying `TopologicalSpace.HasSuslinProperty`, every cellular family is
countable. -/
theorem HasSuslinProperty.countable_of_isCellularFamily {X : Type u} [TopologicalSpace X]
    (hX : HasSuslinProperty X) {C : Set (Set X)} (hC : IsCellularFamily C) : C.Countable :=
  (hasSuslinProperty_iff_forall_isCellularFamily_countable X).mp hX hC

/-- Every separable topological space satisfies `TopologicalSpace.HasSuslinProperty`
($c(X) \le \aleph_0$). -/
theorem HasSuslinProperty.of_separableSpace (X : Type u) [TopologicalSpace X] [SeparableSpace X] :
    HasSuslinProperty X := by
  obtain ⟨D, hDcnt, hDdense⟩ := exists_countable_dense X
  exact HasSuslinProperty.of_topologicalDensity_le_aleph0 <|
    (topologicalDensity_le_card_of_dense hDdense).trans
      (Cardinal.le_aleph0_iff_set_countable.mpr hDcnt)

end SeparableAndCellular

section ProductSuslin

open Set

/-- **Marczewski–Kunen Product Cellularity Criterion (Sufficiency)**: for an arbitrary indexed
family $(Z_i)_{i \in \iota}$ of topological spaces with arbitrary index and factor universes, if
every finite subproduct $\prod_{i \in s} Z_i$ ($s \subseteq \iota$ finite) satisfies
`TopologicalSpace.HasSuslinProperty`, then the full Tychonoff product $\prod_{i \in \iota} Z_i$
satisfies `TopologicalSpace.HasSuslinProperty`. -/
theorem HasSuslinProperty.pi_of_forall_finset {ι : Type u} {Z : ι → Type v}
    [∀ i, TopologicalSpace (Z i)] (hfin : ∀ s : Finset ι, HasSuslinProperty (∀ i : s, Z i)) :
    HasSuslinProperty (∀ i, Z i) := by
  rw [hasSuslinProperty_iff_forall_isCellularFamily_countable]
  intro 𝒞 h𝒞
  by_contra h𝒞_unc
  classical
  have hex : ∀ W : 𝒞, ∃ (x : ∀ i, Z i) (F : Finset ι) (U : ∀ i, Set (Z i)),
      (∀ i ∈ F, IsOpen (U i) ∧ x i ∈ U i) ∧ (F : Set ι).pi U ⊆ W.val := fun W ↦ by
    obtain ⟨x, hx⟩ := h𝒞.nonempty W.property
    obtain ⟨F, U, hFU, hsub⟩ := isOpen_pi_iff.mp (h𝒞.isOpen W.property) x hx
    exact ⟨x, F, U, hFU, hsub⟩
  choose x F U hFU hsub using hex
  have huniv_unc : ¬ (univ : Set 𝒞).Countable :=
    fun hcnt ↦ h𝒞_unc (countable_coe_iff.mp (countable_univ_iff.mp hcnt))
  obtain ⟨R, S, -, hS_unc, hS_pw⟩ := Finset.exists_uncountable_pairwise_inter_eq huniv_unc F
  have hS_nt : S.Nontrivial := by
    by_contra hnot
    exact hS_unc (Set.not_nontrivial_iff.mp hnot).countable
  have hR_sub : ∀ W ∈ S, R ⊆ F W := fun W hW ↦ by
    obtain ⟨W₁, hW₁, W₂, hW₂, h₁₂⟩ := hS_nt
    by_cases hWW₁ : W = W₁
    · exact (hS_pw hW hW₂ (hWW₁ ▸ h₁₂)) ▸ Finset.inter_subset_left
    · exact (hS_pw hW hW₁ hWW₁) ▸ Finset.inter_subset_left
  let cyl : 𝒞 → Set (∀ i : R, Z i) := fun W ↦ univ.pi fun i : R ↦ U W i.val
  have hcyl_open : ∀ W ∈ S, IsOpen (cyl W) := fun W hW ↦
    isOpen_set_pi finite_univ fun i _ ↦ (hFU W i.val (hR_sub W hW i.property)).1
  have hcyl_ne : ∀ W ∈ S, (cyl W).Nonempty := fun W hW ↦
    ⟨fun i : R ↦ x W i.val, fun i _ ↦ (hFU W i.val (hR_sub W hW i.property)).2⟩
  have hcyl_disj : S.Pairwise fun W₁ W₂ ↦ Disjoint (cyl W₁) (cyl W₂) :=
    fun W₁ hW₁ W₂ hW₂ hW₁₂ ↦ disjoint_left.mpr fun g hg₁ hg₂ ↦ by
      let z : ∀ i, Z i := fun i ↦
        if hiR : i ∈ R then g ⟨i, hiR⟩
        else if i ∈ F W₁ then x W₁ i
        else x W₂ i
      have hz₁ : z ∈ W₁.val := hsub W₁ fun i hi₁ ↦ by
        have hi₁' : i ∈ F W₁ := hi₁
        dsimp only [z]
        split_ifs with hiR
        · exact hg₁ ⟨i, hiR⟩ trivial
        · exact (hFU W₁ i hi₁').2
      have hz₂ : z ∈ W₂.val := hsub W₂ fun i hi₂ ↦ by
        have hi₂' : i ∈ F W₂ := hi₂
        dsimp only [z]
        split_ifs with hiR hi₁
        · exact hg₂ ⟨i, hiR⟩ trivial
        · exact False.elim (hiR ((hS_pw hW₁ hW₂ hW₁₂) ▸ Finset.mem_inter.mpr ⟨hi₁, hi₂'⟩))
        · exact (hFU W₂ i hi₂').2
      exact disjoint_left.mp
        (h𝒞.pairwiseDisjoint W₁.property W₂.property fun hEq ↦ hW₁₂ (Subtype.ext hEq)) hz₁ hz₂
  have hcyl_inj : InjOn cyl S := fun W₁ hW₁ W₂ hW₂ heq ↦ by
    by_contra hne
    obtain ⟨g, hg⟩ := hcyl_ne W₁ hW₁
    exact disjoint_left.mp (hcyl_disj hW₁ hW₂ hne) hg (heq ▸ hg)
  have hcell_R : IsCellularFamily (cyl '' S) := by
    refine isCellularFamily_iff.mpr ⟨?_, ?_⟩
    · rintro _ ⟨W, hW, rfl⟩
      exact ⟨hcyl_open W hW, hcyl_ne W hW⟩
    · rintro _ ⟨W₁, hW₁, rfl⟩ _ ⟨W₂, hW₂, rfl⟩ hne
      exact hcyl_disj hW₁ hW₂ fun hEq ↦ hne (congr_arg cyl hEq)
  exact hS_unc (countable_of_injective_of_countable_image hcyl_inj
    ((hfin R).countable_of_isCellularFamily hcell_R))

/-- If a Tychonoff product $\prod_{i \in \iota} Z_i$ of nonempty topological spaces with arbitrary
index and factor universes satisfies `TopologicalSpace.HasSuslinProperty`, then every factor
$Z_{i_0}$ satisfies `TopologicalSpace.HasSuslinProperty`. -/
theorem HasSuslinProperty.of_pi {ι : Type u} {Z : ι → Type v} [∀ i, TopologicalSpace (Z i)]
    [∀ i, Nonempty (Z i)] (h : HasSuslinProperty (∀ i, Z i)) (i₀ : ι) :
    HasSuslinProperty (Z i₀) := by
  rw [hasSuslinProperty_iff_forall_isCellularFamily_countable]
  intro C hC
  classical
  have hf_surj : Function.Surjective (fun z : ∀ i, Z i ↦ z i₀) := fun y ↦
    ⟨Function.update (fun i ↦ Classical.choice inferInstance) i₀ y, Function.update_self i₀ y _⟩
  exact countable_of_injective_of_countable_image hf_surj.preimage_injective.injOn
    (h.countable_of_isCellularFamily
      (isCellularFamily_preimage_of_continuous_surjective (continuous_apply i₀) hf_surj hC))

/-- **Marczewski–Kunen Product Cellularity Criterion**: for an arbitrary family
$(Z_i)_{i \in \iota}$ of nonempty topological spaces with arbitrary index and factor universes, the
full Tychonoff product $\prod_{i \in \iota} Z_i$ satisfies `TopologicalSpace.HasSuslinProperty` if
and only if every finite subproduct $\prod_{i \in s} Z_i$ ($s \subseteq \iota$ finite) satisfies
`TopologicalSpace.HasSuslinProperty`. -/
theorem hasSuslinProperty_pi_iff_forall_finset {ι : Type u} {Z : ι → Type v}
    [∀ i, TopologicalSpace (Z i)] [∀ i, Nonempty (Z i)] :
    HasSuslinProperty (∀ i, Z i) ↔ ∀ s : Finset ι, HasSuslinProperty (∀ i : s, Z i) := by
  refine ⟨fun h s ↦ ?_, HasSuslinProperty.pi_of_forall_finset⟩
  classical
  refine h.of_continuous_surjective
    (continuous_pi fun i : s ↦ continuous_apply i.val) fun g ↦ ?_
  refine ⟨fun i ↦ if hi : i ∈ s then g ⟨i, hi⟩ else Classical.choice inferInstance, ?_⟩
  ext ⟨i, hi⟩
  exact dite_eq_left hi

/-- **Marczewski's Product Suslin Theorem**: for every index type $\iota$ and every family
$(Z_i)_{i \in \iota}$ of separable topological spaces with arbitrary index and factor universes,
the Tychonoff product $\prod_{i \in \iota} Z_i$ satisfies
`TopologicalSpace.HasSuslinProperty`. -/
theorem HasSuslinProperty.pi_of_separableSpace {ι : Type u} (Z : ι → Type v)
    [∀ i, TopologicalSpace (Z i)] [∀ i, SeparableSpace (Z i)] :
    HasSuslinProperty (∀ i, Z i) :=
  HasSuslinProperty.pi_of_forall_finset fun s ↦ HasSuslinProperty.of_separableSpace (∀ i : s, Z i)

end ProductSuslin

section DiscreteAndSharpness

open Set Filter Topology

/-- A discrete topological space satisfies `TopologicalSpace.HasSuslinProperty` if and only if its
underlying type is countable. -/
theorem hasSuslinProperty_iff_countable_of_discreteTopology (X : Type u) [TopologicalSpace X]
    [DiscreteTopology X] : HasSuslinProperty X ↔ Countable X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ HasSuslinProperty.of_separableSpace X⟩
  let 𝒞 : Set (Set X) := range fun x : X ↦ ({x} : Set X)
  have hcell : IsCellularFamily 𝒞 := by
    refine isCellularFamily_iff.mpr ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨isOpen_discrete {x}, singleton_nonempty x⟩
    · rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hne
      exact disjoint_singleton.mpr fun hEq ↦ hne (congr_arg _ hEq)
  have hcnt : ((fun x : X ↦ ({x} : Set X)) '' univ).Countable := by
    rw [image_univ]
    exact h.countable_of_isCellularFamily hcell
  exact countable_univ_iff.mp <|
    countable_of_injective_of_countable_image singleton_injective.injOn hcnt

/-- Every uncountable discrete topological space fails `TopologicalSpace.HasSuslinProperty`. -/
theorem not_hasSuslinProperty_of_discreteTopology_of_not_countable {X : Type u}
    [TopologicalSpace X] [DiscreteTopology X] (hncnt : ¬ Countable X) :
    ¬ HasSuslinProperty X :=
  mt (hasSuslinProperty_iff_countable_of_discreteTopology X).mp hncnt

/-- Any Tychonoff product $\prod_{i \in \iota} Z_i$ of nonempty topological spaces with arbitrary
index and factor universes containing an uncountable discrete factor $Z_{i_0}$ fails
`TopologicalSpace.HasSuslinProperty`. -/
theorem not_hasSuslinProperty_pi_of_discreteTopology_of_not_countable {ι : Type u}
    {Z : ι → Type v} [∀ i, TopologicalSpace (Z i)] [∀ i, Nonempty (Z i)] (i₀ : ι)
    [DiscreteTopology (Z i₀)] (hncnt : ¬ Countable (Z i₀)) :
    ¬ HasSuslinProperty (∀ i, Z i) :=
  fun h ↦ not_hasSuslinProperty_of_discreteTopology_of_not_countable hncnt (h.of_pi i₀)

/-- Every Tychonoff real power $I \to \mathbb{R}$ satisfies `TopologicalSpace.HasSuslinProperty`. -/
theorem hasSuslinProperty_pi_real (I : Type*) : HasSuslinProperty (I → ℝ) :=
  HasSuslinProperty.pi_of_separableSpace fun _ : I ↦ ℝ

/-- Non-vacuity witness: the uncountable real power $\mathbb{R} \to \mathbb{R}$ satisfies
`TopologicalSpace.HasSuslinProperty`. -/
theorem hasSuslinProperty_real_pi_real : HasSuslinProperty (ℝ → ℝ) :=
  hasSuslinProperty_pi_real ℝ

/-- Nontriviality witness: the uncountable real power $\mathbb{R} \to \mathbb{R}$ is not
first-countable (`FirstCountableTopology`). -/
theorem not_firstCountableTopology_real_pi_real : ¬ FirstCountableTopology (ℝ → ℝ) := by
  intro hfc
  obtain ⟨B, -, hB⟩ := (𝓝 (0 : ℝ → ℝ)).exists_antitone_seq
  have hex : ∀ n : ℕ, ∃ (F : Finset ℝ) (u : ℝ → Set ℝ),
      (∀ x ∈ F, (0 : ℝ) ∈ u x) ∧ (F : Set ℝ).pi u ⊆ B n := fun n ↦ by
    obtain ⟨V, hVB, hVo, h0V⟩ := mem_nhds_iff.mp (hB.mpr ⟨n, Subset.rfl⟩)
    obtain ⟨F, u, hFu, hsub⟩ := isOpen_pi_iff.mp hVo 0 h0V
    exact ⟨F, u, fun x hx ↦ (hFu x hx).2, hsub.trans hVB⟩
  choose F u h0u hsub using hex
  let C : Set ℝ := ⋃ n : ℕ, (F n : Set ℝ)
  have hC_cnt : C.Countable := countable_iUnion fun n ↦ (F n).finite_toSet.countable
  have hdiff_ne : (univ \ C).Nonempty := by
    by_contra hemp
    have huniv : (univ : Set ℝ) ⊆ C := sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hemp)
    exact Cardinal.not_countable_real (hC_cnt.mono huniv)
  obtain ⟨r₀, -, hr₀C⟩ := hdiff_ne
  let W : Set (ℝ → ℝ) := (fun g : ℝ → ℝ ↦ g r₀) ⁻¹' Ioo (-1 : ℝ) 1
  have hWo : IsOpen W := isOpen_Ioo.preimage (continuous_apply r₀)
  have h0W : (0 : ℝ → ℝ) ∈ W := by simp only [W, mem_preimage, Pi.zero_apply, mem_Ioo]; norm_num
  obtain ⟨n, hBnW⟩ := hB.mp (hWo.mem_nhds h0W)
  classical
  let g : ℝ → ℝ := fun r ↦ if r = r₀ then 2 else 0
  have hgB : g ∈ B n := hsub n fun r hr ↦ by
    have hne : r ≠ r₀ := fun hEq ↦ hr₀C (mem_iUnion.mpr ⟨n, hEq ▸ hr⟩)
    simpa only [g, ite_eq_right hne] using h0u n r hr
  have hgW : g r₀ ∈ Ioo (-1 : ℝ) 1 := hBnW hgB
  simp only [g, ↓reduceIte, mem_Ioo] at hgW
  linarith [hgW.2]

/-- Nontriviality witness: the uncountable real power $\mathbb{R} \to \mathbb{R}$ is not
second-countable (`SecondCountableTopology`). -/
theorem not_secondCountableTopology_real_pi_real : ¬ SecondCountableTopology (ℝ → ℝ) :=
  fun _ ↦ not_firstCountableTopology_real_pi_real inferInstance

/-- Non-vacuity witness beyond separable spaces: the Tychonoff real power
$\mathcal{P}(\mathcal{P}(\mathbb{N})) \to \mathbb{R}$ satisfies
`TopologicalSpace.HasSuslinProperty`. -/
theorem hasSuslinProperty_set_set_nat_pi_real : HasSuslinProperty (Set (Set ℕ) → ℝ) :=
  hasSuslinProperty_pi_real (Set (Set ℕ))

/-- Sharpness witness separating `TopologicalSpace.HasSuslinProperty` from `SeparableSpace` under
  standard Lean axioms:
the Tychonoff power $\mathcal{P}(\mathcal{P}(\mathbb{N})) \to \mathbb{R}$ is not separable. -/
theorem not_separableSpace_set_set_nat_pi_real : ¬ SeparableSpace (Set (Set ℕ) → ℝ) := by
  intro hsep
  obtain ⟨D, hDcnt, hDdense⟩ := exists_countable_dense (Set (Set ℕ) → ℝ)
  have hDne : D.Nonempty :=
    (hDdense.inter_open_nonempty univ isOpen_univ univ_nonempty).mono inter_subset_right
  obtain ⟨e, rfl⟩ := hDcnt.exists_eq_range hDne
  let φ : Set (Set ℕ) → Set ℕ := fun S ↦ {n : ℕ | 0 < e n S}
  have hφ_inj : Function.Injective φ := fun S₁ S₂ hEq ↦ by
    by_contra hne
    classical
    let W : Set (Set (Set ℕ) → ℝ) :=
      (fun g : Set (Set ℕ) → ℝ ↦ g S₁) ⁻¹' Ioo 0 1 ∩
        (fun g : Set (Set ℕ) → ℝ ↦ g S₂) ⁻¹' Ioo (-1) 0
    have hWo : IsOpen W :=
      (isOpen_Ioo.preimage (continuous_apply S₁)).inter (isOpen_Ioo.preimage (continuous_apply S₂))
    have hWne : W.Nonempty := by
      refine ⟨fun S ↦ if S = S₁ then (1 / 2 : ℝ) else -1 / 2, ?_⟩
      simp only [W, mem_inter_iff, mem_preimage, ↓reduceIte, ite_eq_right (Ne.symm hne), mem_Ioo]
      norm_num
    obtain ⟨-, ⟨hW₁, hW₂⟩, n, rfl⟩ := hDdense.inter_open_nonempty W hWo hWne
    have hn₁ : n ∈ φ S₁ := hW₁.1
    have hn₂ : n ∈ φ S₂ := hEq ▸ hn₁
    have hn₂' : 0 < e n S₂ := hn₂
    linarith [hW₂.2]
  exact Function.cantor_injective φ hφ_inj

/-- Sharpness witness: $\mathcal{P}(\mathbb{N})$ equipped with the discrete topology $\bot$ fails
`TopologicalSpace.HasSuslinProperty`. -/
theorem not_hasSuslinProperty_bot_set_nat : ¬ @HasSuslinProperty (Set ℕ) ⊥ := by
  let : TopologicalSpace (Set ℕ) := ⊥
  have : DiscreteTopology (Set ℕ) := ⟨rfl⟩
  refine not_hasSuslinProperty_of_discreteTopology_of_not_countable fun hcnt ↦ ?_
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

/-- Sharpness witness on products: the countable power $\mathbb{N} \to \mathcal{P}(\mathbb{N})$ of
discrete factors $(\mathcal{P}(\mathbb{N}), \bot)$ fails `TopologicalSpace.HasSuslinProperty`. -/
theorem not_hasSuslinProperty_nat_pi_bot_set_nat :
    ¬ @HasSuslinProperty (ℕ → Set ℕ) (@Pi.topologicalSpace ℕ (fun _ ↦ Set ℕ) (fun _ ↦ ⊥)) := by
  let : TopologicalSpace (Set ℕ) := ⊥
  have : DiscreteTopology (Set ℕ) := ⟨rfl⟩
  refine not_hasSuslinProperty_pi_of_discreteTopology_of_not_countable (Z := fun _ : ℕ ↦ Set ℕ) 0
    fun hcnt ↦ ?_
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

end DiscreteAndSharpness

end TopologicalSpace
