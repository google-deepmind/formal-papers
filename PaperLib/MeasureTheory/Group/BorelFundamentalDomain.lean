module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.MeasureTheory.Group.TypeTags

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Bases

/-!
# Borel Strict Fundamental Domains and Measurable Right-Coset Sections

This module formalizes Mackey's construction (Mackey, 1952, Lemma 1.1) of a strict Borel
transversal, measurable right-coset section, measurable coset coordinate map, quotient measure, and
measure-preserving Fubini product decomposition for any discrete subgroup `Γ` of a second-countable
topological group `G`:

1. **Strict Borel transversal (`MeasureTheory.borelFundamentalDomain`)**:
   covering `G` by right translates of a neighborhood separating `Γ` from `1` along a countable
   dense sequence and removing left `Γ`-translates of earlier pieces yields a Borel set meeting
   every right coset `Γ x` in a unique element (`IsFundamentalDomain` for every measure on `G`).
2. **Right-coset section and coordinate (`MeasureTheory.RightCosetQuotient`,
   `MeasureTheory.borelRightCosetSection`, `MeasureTheory.borelRightCosetCoord`)**:
   `borelRightCosetSection Γ : Γ \ G → G` is a Borel measurable section into
   `borelFundamentalDomain Γ`, and `borelRightCosetCoord Γ : G → Γ` is Borel measurable with
   `x = (borelRightCosetCoord Γ x : G) * borelRightCosetSection Γ (rightCosetMk Γ x)`.
3. **Quotient measure and Fubini decomposition (`MeasureTheory.rightCosetMeasure`,
   `MeasureTheory.borelRightCosetMeasurableEquiv`)**:
   for `σ`-finite left `Γ`-invariant `μ`, `rightCosetMeasure Γ μ` is `σ`-finite and
   `borelRightCosetMeasurableEquiv Γ : G ≃ᵐ Γ × RightCosetQuotient Γ` is measure-preserving onto
   `Measure.count.prod (rightCosetMeasure Γ μ)`, disintegrating Lebesgue and Bochner integrals.
4. **Evaluation and Vitali sharpness witnesses**:
   unit covolume on `ℤ ≤ Multiplicative ℝ`
   (`MeasureTheory.rightCosetMeasure_zpowers_multiplicativeReal_univ`) and Vitali non-existence of
   any fundamental domain for countable non-discrete `ℚ ≤ Multiplicative ℝ`
   (`MeasureTheory.not_hasFundamentalDomain_ratSubgroup_multiplicativeReal`).

## Main declarations

* `MeasureTheory.borelFundamentalDomain`, `MeasureTheory.measurableSet_borelFundamentalDomain`,
  `MeasureTheory.existsUnique_mul_mem_borelFundamentalDomain`,
  `MeasureTheory.existsUnique_smul_mem_borelFundamentalDomain`,
  `MeasureTheory.iUnion_smul_borelFundamentalDomain`,
  `MeasureTheory.pairwiseDisjoint_smul_borelFundamentalDomain`,
  `MeasureTheory.isFundamentalDomain_borelFundamentalDomain`,
  `MeasureTheory.hasFundamentalDomain_discreteSubgroup`.
* `MeasureTheory.RightCosetQuotient`, `MeasureTheory.rightCosetMk`,
  `MeasureTheory.borelRightCosetCoord`, `MeasureTheory.borelRightCosetSection`,
  `MeasureTheory.measurable_borelRightCosetCoord`,
  `MeasureTheory.measurable_borelRightCosetSection`,
  `MeasureTheory.borelRightCosetCoord_mul_borelRightCosetSection`.
* `MeasureTheory.rightCosetMeasure`, `MeasureTheory.instSigmaFiniteRightCosetMeasure`,
  `MeasureTheory.borelRightCosetMeasurableEquiv`,
  `MeasureTheory.measurePreserving_borelRightCosetMeasurableEquiv`,
  `MeasureTheory.measurePreserving_borelRightCosetMeasurableEquiv_symm`,
  `MeasureTheory.lintegral_eq_tsum_rightCosetMeasure`,
  `MeasureTheory.integral_eq_tsum_rightCosetMeasure`.
* `MeasureTheory.rightCosetMeasure_zpowers_multiplicativeReal_univ`,
  `MeasureTheory.not_hasFundamentalDomain_ratSubgroup_multiplicativeReal`.

## References

* Sudipta Sarkar, Niraj K. Shukla, *A characterization of MG Dual frames using infimum cosine
  angle*, arXiv:2301.07448 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Pointwise Topology

namespace MeasureTheory

/-! ### Section 1: Mackey's Strict Borel Transversal -/

section Transversal

variable {G : Type*} [Group G] [TopologicalSpace G]

private lemma countable_of_discrete_subgroup [SecondCountableTopology G]
    (Γ : Subgroup G) [DiscreteTopology Γ] : Countable Γ := by
  refine Function.Surjective.countable (f := denseSeq Γ) fun γ ↦ ?_
  have hmem : γ ∈ closure (range (denseSeq Γ)) := (denseRange_denseSeq (α := Γ)) γ
  rwa [(isClosed_discrete (range (denseSeq Γ))).closure_eq] at hmem

private lemma exists_separating_open_nhds [IsTopologicalGroup G]
    (Γ : Subgroup G) [DiscreteTopology Γ] :
    ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
      ∀ ⦃u v : G⦄, u ∈ U → v ∈ U → ∀ γ : Γ, (γ : G) = u * v⁻¹ → γ = 1 := by
  obtain ⟨V, hVopen, hVpre⟩ := isOpen_induced_iff.mp (isOpen_discrete ({(1 : Γ)} : Set Γ))
  have h1V : (1 : G) ∈ V := by change (1 : Γ) ∈ Subtype.val ⁻¹' V; simp [hVpre]
  obtain ⟨U₁, U₂, hU₁, hU₂, h1U₁, h1U₂, hsub⟩ := isOpen_prod_iff.mp
    (hVopen.preimage (continuous_fst.mul continuous_snd.inv)) 1 1 (by simp [h1V])
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨h1U₁, h1U₂⟩, fun u v hu hv γ hγ ↦ ?_⟩
  have hmemV : (γ : G) ∈ V := hγ ▸ @hsub (u, v) ⟨hu.1, hv.2⟩
  have hmemPre : γ ∈ Subtype.val ⁻¹' V := hmemV
  simpa [hVpre] using hmemPre

private def separatingNhds [IsTopologicalGroup G] (Γ : Subgroup G) [DiscreteTopology Γ] : Set G :=
  Classical.choose (exists_separating_open_nhds Γ)

private lemma isOpen_separatingNhds [IsTopologicalGroup G]
    (Γ : Subgroup G) [DiscreteTopology Γ] : IsOpen (separatingNhds Γ) :=
  (Classical.choose_spec (exists_separating_open_nhds Γ)).1

private lemma one_mem_separatingNhds [IsTopologicalGroup G]
    (Γ : Subgroup G) [DiscreteTopology Γ] : (1 : G) ∈ separatingNhds Γ :=
  (Classical.choose_spec (exists_separating_open_nhds Γ)).2.1

private lemma eq_one_of_mem_separatingNhds [IsTopologicalGroup G]
    (Γ : Subgroup G) [DiscreteTopology Γ] {u v : G}
    (hu : u ∈ separatingNhds Γ) (hv : v ∈ separatingNhds Γ) {γ : Γ}
    (hγ : (γ : G) = u * v⁻¹) : γ = 1 :=
  (Classical.choose_spec (exists_separating_open_nhds Γ)).2.2 hu hv γ hγ

private def rightTranslateCover [IsTopologicalGroup G] [SecondCountableTopology G]
    (Γ : Subgroup G) [DiscreteTopology Γ] (n : ℕ) : Set G :=
  (fun x : G ↦ x * (denseSeq G n)⁻¹) ⁻¹' separatingNhds Γ

private lemma isOpen_rightTranslateCover [IsTopologicalGroup G] [SecondCountableTopology G]
    (Γ : Subgroup G) [DiscreteTopology Γ] (n : ℕ) : IsOpen (rightTranslateCover Γ n) :=
  (isOpen_separatingNhds Γ).preimage (continuous_mul_const _)

private lemma exists_mem_rightTranslateCover [IsTopologicalGroup G] [SecondCountableTopology G]
    (Γ : Subgroup G) [DiscreteTopology Γ] (x : G) :
    ∃ n : ℕ, x ∈ rightTranslateCover Γ n :=
  (denseRange_denseSeq (α := G)).exists_mem_open
    ((isOpen_separatingNhds Γ).preimage (continuous_const.mul continuous_inv))
    ⟨x, by simp [one_mem_separatingNhds Γ]⟩

private lemma eq_one_of_mul_mem_rightTranslateCover [IsTopologicalGroup G]
    [SecondCountableTopology G] (Γ : Subgroup G) [DiscreteTopology Γ] {n : ℕ} {x : G} {γ : Γ}
    (hx : x ∈ rightTranslateCover Γ n) (hγx : (γ : G) * x ∈ rightTranslateCover Γ n) : γ = 1 :=
  eq_one_of_mem_separatingNhds Γ hγx hx (by simp [mul_assoc])

private def disjointifiedPiece [IsTopologicalGroup G] [SecondCountableTopology G]
    (Γ : Subgroup G) [DiscreteTopology Γ] (n : ℕ) : Set G :=
  rightTranslateCover Γ n \
    ⋃ k < n, ⋃ γ : Γ, (fun x : G ↦ (γ⁻¹ : G) * x) ⁻¹' rightTranslateCover Γ k

private lemma measurableSet_disjointifiedPiece [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ] (n : ℕ) :
    MeasurableSet (disjointifiedPiece Γ n) :=
  (isOpen_rightTranslateCover Γ n).measurableSet.diff
    (isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ : Γ ↦
      (isOpen_rightTranslateCover Γ k).preimage (continuous_const_mul _)).measurableSet

/-- Mackey's strict Borel fundamental domain for the left-multiplication action of a discrete
subgroup `Γ` on a second-countable topological group `G`. -/
def borelFundamentalDomain [IsTopologicalGroup G] [SecondCountableTopology G]
    (Γ : Subgroup G) [DiscreteTopology Γ] : Set G :=
  ⋃ n : ℕ, disjointifiedPiece Γ n

/-- `borelFundamentalDomain Γ` is a Borel measurable subset of `G`. -/
theorem measurableSet_borelFundamentalDomain [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ] :
    MeasurableSet (borelFundamentalDomain Γ) :=
  MeasurableSet.iUnion (measurableSet_disjointifiedPiece Γ)

/-- Every right coset `Γ x` meets `borelFundamentalDomain Γ` in a unique left translate
`(γ : G) * x`. -/
theorem existsUnique_mul_mem_borelFundamentalDomain [IsTopologicalGroup G]
    [SecondCountableTopology G] (Γ : Subgroup G) [DiscreteTopology Γ] (x : G) :
    ∃! γ : Γ, (γ : G) * x ∈ borelFundamentalDomain Γ := by
  classical
  have hex : ∃ n : ℕ, ∃ γ : Γ, (γ : G) * x ∈ rightTranslateCover Γ n := by
    obtain ⟨n, hn⟩ := exists_mem_rightTranslateCover Γ x
    exact ⟨n, 1, by simpa using hn⟩
  let n₀ := Nat.find hex
  obtain ⟨γ₀, hγ₀⟩ := Nat.find_spec hex
  have hmem₀ : (γ₀ : G) * x ∈ borelFundamentalDomain Γ := by
    refine mem_iUnion.mpr ⟨n₀, hγ₀, ?_⟩
    simp only [mem_iUnion, mem_preimage, not_exists]
    exact fun k hk δ hδ ↦ Nat.find_min hex hk ⟨δ⁻¹ * γ₀, by simpa [mul_assoc] using hδ⟩
  refine ⟨γ₀, hmem₀, fun γ₁ hγ₁ ↦ ?_⟩
  obtain ⟨n₁, hn₁, hnot₁⟩ := mem_iUnion.mp hγ₁
  obtain ⟨n₂, hn₂, hnot₂⟩ := mem_iUnion.mp hmem₀
  have hle₁₂ : ¬ n₁ < n₂ := fun hlt ↦ hnot₂ <| by
    simp only [mem_iUnion, mem_preimage]
    exact ⟨n₁, hlt, γ₀ * γ₁⁻¹, by simpa [mul_assoc] using hn₁⟩
  have hle₂₁ : ¬ n₂ < n₁ := fun hlt ↦ hnot₁ <| by
    simp only [mem_iUnion, mem_preimage]
    exact ⟨n₂, hlt, γ₁ * γ₀⁻¹, by simpa [mul_assoc] using hn₂⟩
  have hn_eq : n₁ = n₂ := le_antisymm (not_lt.mp hle₂₁) (not_lt.mp hle₁₂)
  subst hn_eq
  exact mul_inv_eq_one.mp <| eq_one_of_mul_mem_rightTranslateCover Γ hn₂
    (by simpa [mul_assoc] using hn₁)

/-- Scalar-action form of `existsUnique_mul_mem_borelFundamentalDomain`. -/
theorem existsUnique_smul_mem_borelFundamentalDomain [IsTopologicalGroup G]
    [SecondCountableTopology G] (Γ : Subgroup G) [DiscreteTopology Γ] (x : G) :
    ∃! γ : Γ, γ • x ∈ borelFundamentalDomain Γ :=
  existsUnique_mul_mem_borelFundamentalDomain Γ x

/-- Left `Γ`-translates of `borelFundamentalDomain Γ` cover all of `G`. -/
theorem iUnion_smul_borelFundamentalDomain [IsTopologicalGroup G] [SecondCountableTopology G]
    (Γ : Subgroup G) [DiscreteTopology Γ] :
    (⋃ γ : Γ, γ • borelFundamentalDomain Γ) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨γ, hγ, -⟩ := existsUnique_smul_mem_borelFundamentalDomain Γ x
  exact ⟨γ⁻¹, (mem_smul_set_iff_inv_smul_mem).mpr (by simpa using hγ)⟩

/-- Distinct left `Γ`-translates of `borelFundamentalDomain Γ` are pairwise disjoint. -/
theorem pairwiseDisjoint_smul_borelFundamentalDomain [IsTopologicalGroup G]
    [SecondCountableTopology G] (Γ : Subgroup G) [DiscreteTopology Γ] :
    Pairwise (Disjoint on fun γ : Γ ↦ γ • borelFundamentalDomain Γ) := by
  intro γ₁ γ₂ hne
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hxy⟩
  apply hne
  dsimp only at hxy
  have h₁ : (1 : Γ) • y₁ ∈ borelFundamentalDomain Γ := by simpa using hy₁
  have h₂ : (γ₂⁻¹ * γ₁) • y₁ ∈ borelFundamentalDomain Γ := by
    simpa [mul_smul] using (by rwa [← hxy, inv_smul_smul] : γ₂⁻¹ • (γ₁ • y₁) ∈ _)
  exact (inv_mul_eq_one.mp ((existsUnique_smul_mem_borelFundamentalDomain Γ y₁).unique h₂ h₁)).symm

/-- `borelFundamentalDomain Γ` is a `MeasureTheory.IsFundamentalDomain` for every measure on `G`. -/
theorem isFundamentalDomain_borelFundamentalDomain [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G) :
    IsFundamentalDomain Γ (borelFundamentalDomain Γ) μ :=
  IsFundamentalDomain.mk' (measurableSet_borelFundamentalDomain Γ).nullMeasurableSet
    (existsUnique_smul_mem_borelFundamentalDomain Γ)

/-- Every discrete subgroup `Γ` of a second-countable Borel topological group `G` admits a
measurable fundamental domain for any measure `μ` on `G`. -/
theorem hasFundamentalDomain_discreteSubgroup [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G) :
    HasFundamentalDomain Γ G μ :=
  (isFundamentalDomain_borelFundamentalDomain Γ μ).hasFundamentalDomain μ

end Transversal

/-! ### Section 2: Right-Coset Orbit Space, Borel Section, and Coset Coordinate -/

section RightCosetSection

variable {G : Type*} [Group G]

/-- The orbit space `Γ \ G` of right cosets `Γ x` for a subgroup `Γ` acting on `G` by left
multiplication. -/
abbrev RightCosetQuotient (Γ : Subgroup G) : Type _ :=
  Quotient (MulAction.orbitRel Γ G)

/-- Canonical projection `G → Γ \ G` onto the right-coset orbit space. -/
def rightCosetMk (Γ : Subgroup G) (x : G) : RightCosetQuotient Γ :=
  Quotient.mk (MulAction.orbitRel Γ G) x

/-- Definitional unfolding of `MeasureTheory.rightCosetMk`. -/
theorem rightCosetMk_def (Γ : Subgroup G) (x : G) :
    rightCosetMk Γ x = Quotient.mk (MulAction.orbitRel Γ G) x := by rfl

@[simp, grind =]
theorem rightCosetMk_smul (Γ : Subgroup G) (γ : Γ) (x : G) :
    rightCosetMk Γ (γ • x) = rightCosetMk Γ x :=
  Quotient.sound ⟨γ, rfl⟩

@[simp, grind =]
theorem rightCosetMk_mul_left (Γ : Subgroup G) (γ : Γ) (x : G) :
    rightCosetMk Γ ((γ : G) * x) = rightCosetMk Γ x :=
  rightCosetMk_smul Γ γ x

/-- Two elements of `G` project to the same right coset iff they differ by left `Γ`-translation. -/
theorem rightCosetMk_eq_iff (Γ : Subgroup G) {x y : G} :
    rightCosetMk Γ x = rightCosetMk Γ y ↔ ∃ γ : Γ, (γ : G) * y = x := by
  rw [rightCosetMk_def, rightCosetMk_def, Quotient.eq]
  simp [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Subgroup.smul_def]

/-- Surjectivity of `rightCosetMk Γ : G → RightCosetQuotient Γ`. -/
theorem rightCosetMk_surjective (Γ : Subgroup G) : Function.Surjective (rightCosetMk Γ) :=
  Quotient.mk_surjective

/-- Measurability of `rightCosetMk Γ : G → RightCosetQuotient Γ`. -/
theorem measurable_rightCosetMk [MeasurableSpace G] (Γ : Subgroup G) :
    Measurable (rightCosetMk Γ) :=
  measurable_quotient_mk' (s := MulAction.orbitRel Γ G)

variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]

/-- The Borel measurable coset coordinate `G → Γ` associated to `borelFundamentalDomain Γ`,
characterized by `((borelRightCosetCoord Γ x)⁻¹ : G) * x ∈ borelFundamentalDomain Γ`. -/
def borelRightCosetCoord (Γ : Subgroup G) [DiscreteTopology Γ] (x : G) : Γ :=
  (Classical.choose (existsUnique_mul_mem_borelFundamentalDomain Γ x))⁻¹

/-- Multiplying `x` on the left by `(borelRightCosetCoord Γ x)⁻¹` lands in
`borelFundamentalDomain Γ`. -/
theorem inv_borelRightCosetCoord_mul_mem (Γ : Subgroup G) [DiscreteTopology Γ] (x : G) :
    ((borelRightCosetCoord Γ x)⁻¹ : G) * x ∈ borelFundamentalDomain Γ := by
  simpa [borelRightCosetCoord] using
    (Classical.choose_spec (existsUnique_mul_mem_borelFundamentalDomain Γ x)).1

/-- Characterization of `borelRightCosetCoord Γ x = γ` by membership in
`borelFundamentalDomain Γ`. -/
theorem borelRightCosetCoord_eq_iff (Γ : Subgroup G) [DiscreteTopology Γ] {x : G} {γ : Γ} :
    borelRightCosetCoord Γ x = γ ↔ (γ⁻¹ : G) * x ∈ borelFundamentalDomain Γ := by
  refine ⟨fun h ↦ h ▸ inv_borelRightCosetCoord_mul_mem Γ x, fun hmem ↦ ?_⟩
  have huniq := (Classical.choose_spec (existsUnique_mul_mem_borelFundamentalDomain Γ x)).2 γ⁻¹
    (by simpa using hmem)
  rw [borelRightCosetCoord, ← huniq, inv_inv]

@[simp, grind =]
theorem borelRightCosetCoord_mul_left (Γ : Subgroup G) [DiscreteTopology Γ] (γ : Γ) (x : G) :
    borelRightCosetCoord Γ ((γ : G) * x) = γ * borelRightCosetCoord Γ x := by
  rw [borelRightCosetCoord_eq_iff]
  simpa [mul_assoc] using inv_borelRightCosetCoord_mul_mem Γ x

@[simp, grind =]
theorem borelRightCosetCoord_smul (Γ : Subgroup G) [DiscreteTopology Γ] (γ : Γ) (x : G) :
    borelRightCosetCoord Γ (γ • x) = γ * borelRightCosetCoord Γ x :=
  borelRightCosetCoord_mul_left Γ γ x

@[simp, grind =]
theorem borelRightCosetCoord_eq_one_iff (Γ : Subgroup G) [DiscreteTopology Γ] {x : G} :
    borelRightCosetCoord Γ x = 1 ↔ x ∈ borelFundamentalDomain Γ := by
  simpa using borelRightCosetCoord_eq_iff Γ (x := x) (γ := 1)

/-- Mackey's Borel measurable right-coset section `Ξ : Γ \ G → G`, mapping each right coset `Γ x`
to its unique representative in `borelFundamentalDomain Γ`. -/
def borelRightCosetSection (Γ : Subgroup G) [DiscreteTopology Γ] : RightCosetQuotient Γ → G :=
  Quotient.lift (fun x : G ↦ ((borelRightCosetCoord Γ x)⁻¹ : G) * x) fun x y hxy ↦ by
    obtain ⟨γ, rfl⟩ : ∃ γ : Γ, γ • y = x := by
      simpa [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] using hxy
    simp [Subgroup.smul_def, mul_assoc]

/-- Evaluation of `borelRightCosetSection Γ` on `rightCosetMk Γ x`. -/
theorem borelRightCosetSection_rightCosetMk (Γ : Subgroup G) [DiscreteTopology Γ] (x : G) :
    borelRightCosetSection Γ (rightCosetMk Γ x) = ((borelRightCosetCoord Γ x)⁻¹ : G) * x := by
  rfl

/-- Every value of `borelRightCosetSection Γ` belongs to `borelFundamentalDomain Γ`. -/
theorem borelRightCosetSection_mem (Γ : Subgroup G) [DiscreteTopology Γ]
    (q : RightCosetQuotient Γ) : borelRightCosetSection Γ q ∈ borelFundamentalDomain Γ := by
  obtain ⟨x, rfl⟩ := rightCosetMk_surjective Γ q
  exact inv_borelRightCosetCoord_mul_mem Γ x

@[simp, grind =]
theorem rightCosetMk_borelRightCosetSection (Γ : Subgroup G) [DiscreteTopology Γ]
    (q : RightCosetQuotient Γ) : rightCosetMk Γ (borelRightCosetSection Γ q) = q := by
  obtain ⟨x, rfl⟩ := rightCosetMk_surjective Γ q
  rw [borelRightCosetSection_rightCosetMk, ← Subgroup.coe_inv, rightCosetMk_mul_left]

/-- Elements of `borelFundamentalDomain Γ` are fixed by
`borelRightCosetSection Γ ∘ rightCosetMk Γ`. -/
theorem borelRightCosetSection_eq_of_mem (Γ : Subgroup G) [DiscreteTopology Γ] {x : G}
    (hx : x ∈ borelFundamentalDomain Γ) :
    borelRightCosetSection Γ (rightCosetMk Γ x) = x := by
  simp [borelRightCosetSection_rightCosetMk, (borelRightCosetCoord_eq_one_iff Γ).mpr hx]

@[simp, grind =]
theorem borelRightCosetCoord_borelRightCosetSection (Γ : Subgroup G) [DiscreteTopology Γ]
    (q : RightCosetQuotient Γ) :
    borelRightCosetCoord Γ (borelRightCosetSection Γ q) = 1 :=
  (borelRightCosetCoord_eq_one_iff Γ).mpr (borelRightCosetSection_mem Γ q)

/-- Canonical factorization
`x = (borelRightCosetCoord Γ x : G) * borelRightCosetSection Γ (Γ x)`. -/
@[simp, grind =]
theorem borelRightCosetCoord_mul_borelRightCosetSection (Γ : Subgroup G) [DiscreteTopology Γ]
    (x : G) :
    (borelRightCosetCoord Γ x : G) * borelRightCosetSection Γ (rightCosetMk Γ x) = x := by
  simp [borelRightCosetSection_rightCosetMk, ← mul_assoc]

/-- Left-multiplying a Borel coset representative by `γ : Γ` recovers coordinate `γ`. -/
theorem borelRightCosetCoord_mul_section_eq (Γ : Subgroup G) [DiscreteTopology Γ]
    (γ : Γ) (q : RightCosetQuotient Γ) :
    borelRightCosetCoord Γ ((γ : G) * borelRightCosetSection Γ q) = γ := by
  rw [borelRightCosetCoord_mul_left, borelRightCosetCoord_borelRightCosetSection, mul_one]

/-- Borel measurability of `borelRightCosetCoord Γ : G → Γ`. -/
theorem measurable_borelRightCosetCoord [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] : Measurable (borelRightCosetCoord Γ) := by
  have _ : Countable Γ := countable_of_discrete_subgroup Γ
  intro t _
  have hdecomp : borelRightCosetCoord Γ ⁻¹' t =
      ⋃ γ : Γ, ⋃ (_ : γ ∈ t), borelRightCosetCoord Γ ⁻¹' {γ} := by ext x; simp
  rw [hdecomp]
  refine MeasurableSet.iUnion fun γ ↦ MeasurableSet.iUnion fun _ ↦ ?_
  have hpre : borelRightCosetCoord Γ ⁻¹' {γ} =
      (fun x : G ↦ (γ⁻¹ : G) * x) ⁻¹' borelFundamentalDomain Γ := by
    ext x; simp [borelRightCosetCoord_eq_iff]
  rw [hpre]
  exact (measurableSet_borelFundamentalDomain Γ).preimage (continuous_const_mul _).measurable

/-- Borel measurability of `borelRightCosetSection Γ : RightCosetQuotient Γ → G`. -/
theorem measurable_borelRightCosetSection [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] : Measurable (borelRightCosetSection Γ) := by
  intro t ht
  rw [measurableSet_quotient]
  have hinv_coe : Measurable (fun γ : Γ ↦ (γ⁻¹ : G)) :=
    (continuous_of_discreteTopology (f := fun γ : Γ ↦ (γ⁻¹ : G))).measurable
  exact ((hinv_coe.comp (measurable_borelRightCosetCoord Γ)).mul measurable_id) ht

end RightCosetSection

/-! ### Section 3: Quotient Measure and Fubini Coset Decomposition -/

section QuotientMeasure

private lemma discreteMeasurableSpace_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ] :
    DiscreteMeasurableSpace Γ :=
  ⟨fun s ↦ (isOpen_discrete s).measurableSet⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G]

/-- The induced quotient measure on `Γ \ G`, defined as the pushforward along `rightCosetMk Γ` of
`μ` restricted to `borelFundamentalDomain Γ`. -/
def rightCosetMeasure (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G) :
    Measure (RightCosetQuotient Γ) :=
  (μ.restrict (borelFundamentalDomain Γ)).map (rightCosetMk Γ)

/-- Definitional unfolding of `MeasureTheory.rightCosetMeasure`. -/
theorem rightCosetMeasure_def (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G) :
    rightCosetMeasure Γ μ = (μ.restrict (borelFundamentalDomain Γ)).map (rightCosetMk Γ) := by
  rfl

/-- Evaluation of `rightCosetMeasure Γ μ` on a measurable subset of `RightCosetQuotient Γ`. -/
theorem rightCosetMeasure_apply (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G)
    {U : Set (RightCosetQuotient Γ)} (hU : MeasurableSet U) :
    rightCosetMeasure Γ μ U = μ (rightCosetMk Γ ⁻¹' U ∩ borelFundamentalDomain Γ) :=
  measure_map_restrict_apply μ (borelFundamentalDomain Γ) hU

variable [BorelSpace G]

/-- `rightCosetMeasure Γ μ` satisfies `QuotientMeasureEqMeasurePreimage` with respect to `μ`. -/
theorem quotientMeasureEqMeasurePreimage_rightCosetMeasure (Γ : Subgroup G) [DiscreteTopology Γ]
    (μ : Measure G) [SMulInvariantMeasure Γ G μ] :
    QuotientMeasureEqMeasurePreimage μ (rightCosetMeasure Γ μ) := by
  have _ : Countable Γ := countable_of_discrete_subgroup Γ
  have _ : MeasurableConstSMul Γ G := ⟨fun γ ↦ (continuous_const_mul (γ : G)).measurable⟩
  exact (isFundamentalDomain_borelFundamentalDomain Γ μ).quotientMeasureEqMeasurePreimage rfl

/-- When `μ` is `σ`-finite and left `Γ`-invariant, `rightCosetMeasure Γ μ` is `σ`-finite. -/
instance instSigmaFiniteRightCosetMeasure (Γ : Subgroup G) [DiscreteTopology Γ]
    (μ : Measure G) [SigmaFinite μ] [SMulInvariantMeasure Γ G μ] :
    SigmaFinite (rightCosetMeasure Γ μ) := by
  have _ : Countable Γ := countable_of_discrete_subgroup Γ
  have _ : MeasurableConstSMul Γ G := ⟨fun γ ↦ (continuous_const_mul (γ : G)).measurable⟩
  have _ : HasFundamentalDomain Γ G μ := hasFundamentalDomain_discreteSubgroup Γ μ
  have _ : QuotientMeasureEqMeasurePreimage μ (rightCosetMeasure Γ μ) :=
    quotientMeasureEqMeasurePreimage_rightCosetMeasure Γ μ
  exact QuotientMeasureEqMeasurePreimage.sigmaFiniteQuotient (ν := μ) (rightCosetMeasure Γ μ)

/-- Measurable isomorphism `G ≃ᵐ Γ × (Γ \ G)` sending `x` to
`(borelRightCosetCoord Γ x, rightCosetMk Γ x)` with inverse `(γ, q) ↦ (γ : G) * Ξ(q)`. -/
def borelRightCosetMeasurableEquiv (Γ : Subgroup G) [DiscreteTopology Γ] :
    G ≃ᵐ Γ × RightCosetQuotient Γ where
  toFun x := (borelRightCosetCoord Γ x, rightCosetMk Γ x)
  invFun p := (p.1 : G) * borelRightCosetSection Γ p.2
  left_inv x := borelRightCosetCoord_mul_borelRightCosetSection Γ x
  right_inv p := Prod.ext (borelRightCosetCoord_mul_section_eq Γ p.1 p.2) (by simp)
  measurable_toFun := (measurable_borelRightCosetCoord Γ).prodMk (measurable_rightCosetMk Γ)
  measurable_invFun :=
    ((continuous_of_discreteTopology (f := (Subtype.val : Γ → G))).measurable.comp
      measurable_fst).mul ((measurable_borelRightCosetSection Γ).comp measurable_snd)

@[simp, grind =]
theorem borelRightCosetMeasurableEquiv_apply (Γ : Subgroup G) [DiscreteTopology Γ] (x : G) :
    borelRightCosetMeasurableEquiv Γ x = (borelRightCosetCoord Γ x, rightCosetMk Γ x) := by
  rfl

@[simp, grind =]
theorem borelRightCosetMeasurableEquiv_symm_apply (Γ : Subgroup G) [DiscreteTopology Γ]
    (p : Γ × RightCosetQuotient Γ) :
    (borelRightCosetMeasurableEquiv Γ).symm p = (p.1 : G) * borelRightCosetSection Γ p.2 := by
  rfl

/-- Left `Γ`-equivariance of `borelRightCosetMeasurableEquiv Γ` in the first factor. -/
theorem borelRightCosetMeasurableEquiv_mul_left (Γ : Subgroup G) [DiscreteTopology Γ]
    (γ : Γ) (x : G) :
    borelRightCosetMeasurableEquiv Γ ((γ : G) * x) =
      (γ * (borelRightCosetMeasurableEquiv Γ x).1, (borelRightCosetMeasurableEquiv Γ x).2) := by
  simp

/-- `borelRightCosetMeasurableEquiv Γ` pushes any `σ`-finite left `Γ`-invariant measure `μ` forward
to `Measure.count.prod (rightCosetMeasure Γ μ)`. -/
theorem measurePreserving_borelRightCosetMeasurableEquiv (Γ : Subgroup G) [DiscreteTopology Γ]
    (μ : Measure G) [SigmaFinite μ] [SMulInvariantMeasure Γ G μ] :
    MeasurePreserving (borelRightCosetMeasurableEquiv Γ) μ
      (Measure.count.prod (rightCosetMeasure Γ μ)) := by
  have _ : Countable Γ := countable_of_discrete_subgroup Γ
  have _ : DiscreteMeasurableSpace Γ := discreteMeasurableSpace_subgroup Γ
  refine ⟨(borelRightCosetMeasurableEquiv Γ).measurable,
    (Measure.prod_eq fun A U hA hU ↦ ?_).symm⟩
  rw [Measure.map_apply (borelRightCosetMeasurableEquiv Γ).measurable (hA.prod hU)]
  have hpre_union : borelRightCosetMeasurableEquiv Γ ⁻¹' (A ×ˢ U) =
      ⋃ γ : Γ, borelRightCosetMeasurableEquiv Γ ⁻¹' (({γ} ∩ A) ×ˢ U) := by
    ext x
    simp only [mem_preimage, mem_prod, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun ⟨hxA, hxU⟩ ↦ ⟨_, ⟨rfl, hxA⟩, hxU⟩, fun ⟨_, ⟨_, hγA⟩, hxU⟩ ↦ ⟨hγA, hxU⟩⟩
  have hdisj : Pairwise (Disjoint on fun γ : Γ ↦
      borelRightCosetMeasurableEquiv Γ ⁻¹' (({γ} ∩ A) ×ˢ U)) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.1.1.symm.trans hx₂.1.1)
  rw [hpre_union, measure_iUnion hdisj fun _ ↦
    ((MeasurableSet.of_discrete.inter hA).prod hU).preimage
      (borelRightCosetMeasurableEquiv Γ).measurable]
  have hterm : ∀ γ : Γ,
      μ (borelRightCosetMeasurableEquiv Γ ⁻¹' (({γ} ∩ A) ×ˢ U)) =
        Measure.count ({γ} ∩ A) * rightCosetMeasure Γ μ U := by
    intro γ
    by_cases hγ : γ ∈ A
    · rw [inter_eq_left.mpr (singleton_subset_iff.mpr hγ), Measure.count_singleton, one_mul,
        rightCosetMeasure_apply Γ μ hU]
      have hset : borelRightCosetMeasurableEquiv Γ ⁻¹' ({γ} ×ˢ U) =
          (γ⁻¹ • ·) ⁻¹' (rightCosetMk Γ ⁻¹' U ∩ borelFundamentalDomain Γ) := by
        ext x
        have hmk : rightCosetMk Γ ((γ : G)⁻¹ * x) = rightCosetMk Γ x := by
          rw [← Subgroup.coe_inv, rightCosetMk_mul_left]
        simp [borelRightCosetCoord_eq_iff, Subgroup.smul_def, hmk, and_comm]
      rw [hset, measure_preimage_smul]
    · have hinter : ({γ} ∩ A : Set Γ) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun δ hδ ↦ hγ (hδ.1 ▸ hδ.2)
      simp [hinter]
  simp_rw [hterm, ENNReal.tsum_mul_right]
  congr 1
  have hdisjA : Pairwise (Disjoint on fun γ : Γ ↦ ({γ} ∩ A : Set Γ)) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  conv_rhs => rw [(by ext γ; simp : A = ⋃ γ : Γ, ({γ} ∩ A))]
  exact (measure_iUnion hdisjA fun _ ↦ MeasurableSet.of_discrete).symm

/-- Inverse measure-preserving theorem for `(borelRightCosetMeasurableEquiv Γ).symm`. -/
theorem measurePreserving_borelRightCosetMeasurableEquiv_symm (Γ : Subgroup G) [DiscreteTopology Γ]
    (μ : Measure G) [SigmaFinite μ] [SMulInvariantMeasure Γ G μ] :
    MeasurePreserving (borelRightCosetMeasurableEquiv Γ).symm
      (Measure.count.prod (rightCosetMeasure Γ μ)) μ :=
  (measurePreserving_borelRightCosetMeasurableEquiv Γ μ).symm (borelRightCosetMeasurableEquiv Γ)

/-- Lebesgue integral coset disintegration formula for `G` over `Γ` and `Γ \ G`. -/
theorem lintegral_eq_tsum_rightCosetMeasure (Γ : Subgroup G) [DiscreteTopology Γ]
    (μ : Measure G) [SigmaFinite μ] [SMulInvariantMeasure Γ G μ]
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ =
      ∑' γ : Γ, ∫⁻ q, f ((γ : G) * borelRightCosetSection Γ q) ∂rightCosetMeasure Γ μ := by
  have _ : Countable Γ := countable_of_discrete_subgroup Γ
  have _ : DiscreteMeasurableSpace Γ := discreteMeasurableSpace_subgroup Γ
  have hmp := measurePreserving_borelRightCosetMeasurableEquiv_symm Γ μ
  rw [← hmp.lintegral_comp hf,
    lintegral_prod (fun p ↦ f ((borelRightCosetMeasurableEquiv Γ).symm p))
      (hf.comp hmp.measurable).aemeasurable,
    lintegral_count]
  rfl

/-- Bochner integral coset disintegration formula for an integrable function on `G`. -/
theorem integral_eq_tsum_rightCosetMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G) [SigmaFinite μ]
    [SMulInvariantMeasure Γ G μ] {f : G → E} (hf : Integrable f μ) :
    ∫ x, f x ∂μ =
      ∑' γ : Γ, ∫ q, f ((γ : G) * borelRightCosetSection Γ q) ∂rightCosetMeasure Γ μ := by
  have _ : Countable Γ := countable_of_discrete_subgroup Γ
  have _ : DiscreteMeasurableSpace Γ := discreteMeasurableSpace_subgroup Γ
  have hmp := measurePreserving_borelRightCosetMeasurableEquiv_symm Γ μ
  have hint : Integrable (fun p ↦ f ((borelRightCosetMeasurableEquiv Γ).symm p))
      (Measure.count.prod (rightCosetMeasure Γ μ)) :=
    hmp.integrable_comp_of_integrable hf
  rw [← hmp.integral_comp' f,
    integral_prod (fun p ↦ f ((borelRightCosetMeasurableEquiv Γ).symm p)) hint,
    integral_countable hint.integral_prod_left]
  simp

end QuotientMeasure

/-! ### Section 4: Concrete Evaluation and Vitali Sharpness Witnesses -/

section Witnesses

private lemma discreteTopology_zpowers_multiplicativeReal :
    DiscreteTopology (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))) := by
  rw [discreteTopology_iff_isOpen_singleton_one, isOpen_induced_iff]
  refine ⟨Multiplicative.toAdd ⁻¹' Ioo (-1 : ℝ) 1,
    isOpen_Ioo.preimage Homeomorph.ofAdd.symm.continuous, ?_⟩
  ext ⟨g, hg⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  simp only [mem_preimage, mem_Ioo, mem_singleton_iff, Subtype.ext_iff, Subgroup.coe_one,
    ← ofAdd_zsmul, zsmul_eq_mul, mul_one, toAdd_ofAdd, ofAdd_eq_one, Int.cast_eq_zero]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hk ↦ by simp [hk]⟩
  have hk1 : (-1 : ℤ) < k := by exact_mod_cast h1
  have hk2 : k < 1 := by exact_mod_cast h2
  omega

/-- For the discrete lattice subgroup `ℤ ≅ Subgroup.zpowers (ofAdd 1)` inside `Multiplicative ℝ`
equipped with Lebesgue Haar measure, `rightCosetMeasure` assigns total mass `1` to `ℤ \ ℝ`. -/
theorem rightCosetMeasure_zpowers_multiplicativeReal_univ :
    ∃ (_ : DiscreteTopology (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ)))),
      rightCosetMeasure (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ)))
        ((volume : Measure ℝ) : Measure (Multiplicative ℝ)) univ = 1 := by
  let Γ := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))
  let hdisc : DiscreteTopology Γ := discreteTopology_zpowers_multiplicativeReal
  set μ : Measure (Multiplicative ℝ) := ((volume : Measure ℝ) : Measure (Multiplicative ℝ))
  refine ⟨hdisc, ?_⟩
  have _ : Countable Γ := countable_of_discrete_subgroup Γ
  have _ : MeasurableConstSMul Γ (Multiplicative ℝ) :=
    ⟨fun γ ↦ (continuous_const_mul (γ : Multiplicative ℝ)).measurable⟩
  have _ : SMulInvariantMeasure Γ (Multiplicative ℝ) μ :=
    ⟨fun γ s _ ↦ measure_preimage_mul μ (γ : Multiplicative ℝ) s⟩
  let I : Set (Multiplicative ℝ) := Multiplicative.toAdd ⁻¹' Ico (0 : ℝ) 1
  have hI_meas : MeasurableSet I :=
    measurableSet_Ico.preimage Homeomorph.ofAdd.symm.continuous.measurable
  have hI_fund : IsFundamentalDomain Γ I μ := by
    refine IsFundamentalDomain.mk' hI_meas.nullMeasurableSet fun x ↦ ?_
    refine ⟨⟨Multiplicative.ofAdd (-(⌊Multiplicative.toAdd x⌋ : ℝ)),
      -⌊Multiplicative.toAdd x⌋, by simp [← ofAdd_zsmul]⟩, ?_, ?_⟩
    · change -(⌊Multiplicative.toAdd x⌋ : ℝ) + Multiplicative.toAdd x ∈ Ico (0 : ℝ) 1
      exact ⟨by linarith [Int.floor_le (Multiplicative.toAdd x)],
        by linarith [Int.lt_floor_add_one (Multiplicative.toAdd x)]⟩
    · rintro ⟨_, ⟨k, rfl⟩⟩ hk
      ext
      simp only [← ofAdd_zsmul, zsmul_eq_mul, mul_one] at hk ⊢
      change (k : ℝ) + Multiplicative.toAdd x ∈ Ico (0 : ℝ) 1 at hk
      have h1 : (-k : ℝ) ≤ Multiplicative.toAdd x := by linarith [hk.1]
      have h2 : Multiplicative.toAdd x < (-k : ℝ) + 1 := by linarith [hk.2]
      have heq : ⌊Multiplicative.toAdd x⌋ = -k :=
        Int.floor_eq_iff.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      simp [show k = -⌊Multiplicative.toAdd x⌋ by omega]
  rw [rightCosetMeasure_apply Γ μ MeasurableSet.univ, preimage_univ, univ_inter,
    (isFundamentalDomain_borelFundamentalDomain Γ μ).measure_eq hI_fund]
  change volume (Ico (0 : ℝ) 1) = 1
  simp [Real.volume_Ico]

private def ratSubgroupMultiplicativeReal : Subgroup (Multiplicative ℝ) where
  carrier := {x | ∃ q : ℚ, Multiplicative.ofAdd (q : ℝ) = x}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by rintro _ _ ⟨q₁, rfl⟩ ⟨q₂, rfl⟩; exact ⟨q₁ + q₂, by simp [ofAdd_add]⟩
  inv_mem' := by rintro _ ⟨q, rfl⟩; exact ⟨-q, by simp [ofAdd_neg]⟩

/-- Vitali sharpness of `[DiscreteTopology Γ]`: the countable subgroup `ℚ` inside
`Multiplicative ℝ` is non-discrete and admits no measurable fundamental domain for Haar measure. -/
theorem not_hasFundamentalDomain_ratSubgroup_multiplicativeReal :
    ∃ Γ : Subgroup (Multiplicative ℝ),
      Countable Γ ∧ ¬ DiscreteTopology Γ ∧
        ¬ HasFundamentalDomain Γ (Multiplicative ℝ)
            ((volume : Measure ℝ) : Measure (Multiplicative ℝ)) := by
  let Γ := ratSubgroupMultiplicativeReal
  set μ : Measure (Multiplicative ℝ) := ((volume : Measure ℝ) : Measure (Multiplicative ℝ))
  have hcount : Countable Γ := Function.Surjective.countable
    (f := fun q : ℚ ↦ (⟨Multiplicative.ofAdd (q : ℝ), ⟨q, rfl⟩⟩ : Γ)) fun ⟨_, q, rfl⟩ ↦ ⟨q, rfl⟩
  refine ⟨Γ, hcount, ?_, ?_⟩
  · intro hdisc
    obtain ⟨U, hUopen, hUpre⟩ := isOpen_induced_iff.mp (isOpen_discrete ({(1 : Γ)} : Set Γ))
    have h0U : (0 : ℝ) ∈ Multiplicative.ofAdd ⁻¹' U := by
      change (1 : Γ) ∈ Subtype.val ⁻¹' U; simp [hUpre]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
      (hUopen.preimage Homeomorph.ofAdd.continuous) 0 h0U
    obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
    have hqmem : (⟨Multiplicative.ofAdd (q : ℝ), ⟨q, rfl⟩⟩ : Γ) ∈ Subtype.val ⁻¹' U := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by exact_mod_cast hq0)]
      exact_mod_cast hqε
    rw [hUpre, mem_singleton_iff, Subtype.ext_iff] at hqmem
    linarith [ofAdd_eq_one.mp hqmem, show (0 : ℝ) < q by exact_mod_cast hq0]
  · rintro ⟨S, hS⟩
    have _ : MeasurableConstSMul Γ (Multiplicative ℝ) :=
      ⟨fun γ ↦ (continuous_const_mul (γ : Multiplicative ℝ)).measurable⟩
    have _ : SMulInvariantMeasure Γ (Multiplicative ℝ) μ :=
      ⟨fun γ s _ ↦ measure_preimage_mul μ (γ : Multiplicative ℝ) s⟩
    by_cases hS0 : μ S = 0
    · have huniv : μ univ = 0 := by
        rw [hS.measure_eq_tsum univ]
        simp [show μ S = 0 from hS0]
      have h1 : μ (Multiplicative.toAdd ⁻¹' Ico (0 : ℝ) 1) = 1 := by
        change volume (Ico (0 : ℝ) 1) = 1; simp [Real.volume_Ico]
      exact one_ne_zero (h1.symm.trans (measure_mono_null (subset_univ _) huniv))
    · have hcov : S = ⋃ N : ℕ, S ∩ (Multiplicative.toAdd ⁻¹' Ioo (-(N : ℝ) - 1) (N + 1)) := by
        ext x; simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_Ioo]
        refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
        obtain ⟨N, hN⟩ := exists_nat_gt |Multiplicative.toAdd x|
        exact ⟨N, hx, by linarith [(abs_lt.mp hN).1], by linarith [(abs_lt.mp hN).2]⟩
      have hne0 : ∃ N : ℕ, μ (S ∩ (Multiplicative.toAdd ⁻¹' Ioo (-(N : ℝ) - 1) (N + 1))) ≠ 0 := by
        by_contra! hall; exact hS0 (hcov ▸ measure_iUnion_null hall)
      obtain ⟨N, hTN⟩ := hne0
      set T : Set (Multiplicative ℝ) := S ∩ (Multiplicative.toAdd ⁻¹' Ioo (-(N : ℝ) - 1) (N + 1))
      have hT_null : NullMeasurableSet T μ := hS.nullMeasurableSet.inter
        ((isOpen_Ioo.preimage Homeomorph.ofAdd.symm.continuous).measurableSet.nullMeasurableSet)
      let qElem : ℕ → Γ := fun n ↦
        ⟨Multiplicative.ofAdd (((n + 2 : ℕ) : ℝ)⁻¹), ⟨((n + 2 : ℕ) : ℚ)⁻¹, by push_cast; rfl⟩⟩
      have hq_inj : Function.Injective qElem := fun m n hmn ↦ by
        have heq : (((m + 2 : ℕ) : ℝ)⁻¹) = (((n + 2 : ℕ) : ℝ)⁻¹) :=
          congrArg Multiplicative.toAdd (Subtype.ext_iff.mp hmn)
        exact Nat.add_right_cancel (Nat.cast_injective (R := ℝ) (inv_inj.mp heq))
      set Bound : Set (Multiplicative ℝ) := Multiplicative.toAdd ⁻¹' Ioo (-(N : ℝ) - 1) (N + 2)
      have hBound_fin : μ Bound < ∞ := by
        change volume (Ioo (-(N : ℝ) - 1) (N + 2)) < ∞; simp [Real.volume_Ioo]
      have hsub_Bound : ∀ n : ℕ, qElem n • T ⊆ Bound := by
        rintro n _ ⟨y, ⟨-, hyB⟩, rfl⟩
        change (((n + 2 : ℕ) : ℝ)⁻¹) + Multiplicative.toAdd y ∈ Ioo (-(N : ℝ) - 1) (N + 2)
        change Multiplicative.toAdd y ∈ Ioo (-(N : ℝ) - 1) (N + 1) at hyB
        have hinv_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)⁻¹ := by positivity
        have hinv_le : (((n + 2 : ℕ) : ℝ)⁻¹) ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 _)
        exact ⟨by linarith [hyB.1], by linarith [hyB.2]⟩
      have hT_meas : ∀ n : ℕ, μ (qElem n • T) = μ T := fun n ↦ by
        have hpre : qElem n • T = ((qElem n)⁻¹ • ·) ⁻¹' T := by
          ext x; simp [mem_smul_set_iff_inv_smul_mem]
        rw [hpre, measure_preimage_smul]
      have haedisj : Pairwise (AEDisjoint μ on fun n : ℕ ↦ qElem n • T) := fun m n hmn ↦
        (hS.aedisjoint (hq_inj.ne hmn)).mono (smul_set_mono inter_subset_left)
          (smul_set_mono inter_subset_left)
      have hT_smul_null : ∀ n : ℕ, NullMeasurableSet (qElem n • T) μ := fun n ↦ by
        have hpre : qElem n • T = (fun x ↦ ((qElem n)⁻¹ : Multiplicative ℝ) * x) ⁻¹' T := by
          ext x; simp [mem_smul_set_iff_inv_smul_mem, Subgroup.smul_def]
        rw [hpre]
        exact hT_null.preimage (measurePreserving_mul_left μ _).quasiMeasurePreserving
      have hfin_bound : ∀ K : ℕ, (K : ℝ≥0∞) * μ T ≤ μ Bound := fun K ↦ by
        calc (K : ℝ≥0∞) * μ T = ∑ n ∈ Finset.range K, μ (qElem n • T) := by simp [hT_meas]
          _ = μ (⋃ n ∈ Finset.range K, qElem n • T) :=
            (measure_biUnion_finset₀ (fun m _ n _ hmn ↦ haedisj hmn) fun n _ ↦ hT_smul_null n).symm
          _ ≤ μ Bound := measure_mono (iUnion₂_subset fun n _ ↦ hsub_Bound n)
      have hT_top : μ T ≠ ∞ := (lt_of_le_of_lt (by simpa using hfin_bound 1) hBound_fin).ne
      have hT_real_pos : 0 < (μ T).toReal := ENNReal.toReal_pos hTN hT_top
      obtain ⟨K, hK⟩ := exists_nat_gt ((μ Bound).toReal / (μ T).toReal)
      have hle_real : (K : ℝ) * (μ T).toReal ≤ (μ Bound).toReal := by
        have h := ENNReal.toReal_mono hBound_fin.ne (hfin_bound K)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
      linarith [(div_lt_iff₀ hT_real_pos).mp hK]

end Witnesses

end MeasureTheory
