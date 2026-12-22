/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Topology.Algebra.ProperAction.Basic
import PaperLib.MeasureTheory.Group.SteinhausWeil
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Closed Stabilizers, Standard Borel Coset Spaces, and Essentially Transitive Orbits

Let `G` be a locally compact, second-countable, Hausdorff topological group equipped with its Borel
`σ`-algebra, acting on a standard Borel space `Y`. This module develops four foundational results
of descriptive and measurable group action theory under standard Lean axioms:

1. **Varadarajan–Miller closed stabilizer theorem**: if the orbit map `g ↦ g • y` is measurable,
   then the stabilizer `MulAction.stabilizer G y` is a closed subgroup of `G`. The proof passes to
   the closure `K` of the stabilizer, embeds `Y` measurably into `ℝ`, applies the asymmetric
   Steinhaus–Weil theorem (`MeasureTheory.nonempty_interior_inv_mul_of_nullMeasurableSet_haar_pos`)
   to establish a `0`-`1` dichotomy for sublevel sets invariant under the dense stabilizer, and uses
   a Dedekind cut together with left-invariance of Haar measure on `K` to conclude `K ≤ stabilizer`.
2. **Standard Borel coset spaces**: for every closed subgroup `H ≤ G`, the quotient `σ`-algebra
   `Quotient.instMeasurableSpace` on `G ⧸ H` coincides with the Borel `σ`-algebra of the quotient
   topology (`BorelSpace (G ⧸ H)`), proved via the existence of a global Borel cross-section for
   open quotient maps (`IsOpenQuotientMap.exists_measurable_rightInverse`), and makes
   `G ⧸ H` a standard Borel space (`StandardBorelSpace (G ⧸ H)`).
3. **Lusin–Souslin orbit embedding and invariant measure lifting**: Mathlib's canonical equivariant
   injection `MulAction.ofQuotientStabilizer G y : G ⧸ MulAction.stabilizer G y → Y` is a
   measurable embedding whenever `g ↦ g • y` is measurable; consequently every orbit
   `MulAction.orbit G y` is Borel measurable, and any `G`-invariant probability measure `μ` on `Y`
   supported on `MulAction.orbit G y` is the pushforward of a `G`-invariant probability measure on
   the homogeneous space `G ⧸ MulAction.stabilizer G y`.
4. **Essential transitivity**: a measure `μ` on a measurable `G`-space `Y` is essentially
   transitive (`PaperLib.MeasureTheory.IsEssentiallyTransitive G μ`) if some orbit
   `MulAction.orbit G y` is measurable and `μ`-conull. We supply automatic measurability under the
   Varadarajan–Miller hypotheses, the homogeneous-space lifting characterization, and concrete
   positive and negative examples on nontrivial standard Borel spaces.

## Main definitions

- `PaperLib.MeasureTheory.IsEssentiallyTransitive`: predicate asserting that some orbit
  `MulAction.orbit G y` is measurable and `μ`-conull.

## Main results

- `PaperLib.MeasureTheory.isClosed_stabilizer_of_measurable_smul`,
  `PaperLib.MeasureTheory.isClosed_stabilizer_of_measurableSMul₂`:
  Varadarajan–Miller closed stabilizer theorem for measurable orbit maps and jointly measurable
  actions.
- `PaperLib.MeasureTheory.borelSpace_quotientGroup_of_isClosed`,
  `PaperLib.MeasureTheory.standardBorelSpace_quotientGroup_of_isClosed`:
  Borel and standard Borel structure of `G ⧸ H` for any closed subgroup `H ≤ G`.
- `PaperLib.MeasureTheory.range_ofQuotientStabilizer`,
  `PaperLib.MeasureTheory.measurable_ofQuotientStabilizer`,
  `PaperLib.MeasureTheory.measurableEmbedding_ofQuotientStabilizer`,
  `PaperLib.MeasureTheory.measurableSet_orbit_of_measurable_smul`,
  `PaperLib.MeasureTheory.measurableSet_orbit_of_measurableSMul₂`,
  `PaperLib.MeasureTheory.exists_smulInvariant_probMeasure_quotient_of_orbit_conull`:
  range and measurability of `MulAction.ofQuotientStabilizer`, Lusin–Souslin measurable embedding,
  Borel measurability of orbits, and lifting of invariant probability measures supported on an
  orbit.
- `PaperLib.MeasureTheory.isEssentiallyTransitive_iff`,
  `PaperLib.MeasureTheory.isEssentiallyTransitive_of_orbit_compl_null`,
  `PaperLib.MeasureTheory.isEssentiallyTransitive_of_isPretransitive`,
  `PaperLib.MeasureTheory.exists_smulInvariant_probMeasure_quotient_of_essentiallyTransitive`:
  characterization, criteria, and homogeneous lifting theorem for essential transitivity.
- `PaperLib.MeasureTheory.isEssentiallyTransitive_multiplicative_real_volume`,
  `PaperLib.MeasureTheory.not_isEssentiallyTransitive_multiplicative_real_prod_twoPoint`,
  `PaperLib.MeasureTheory.not_isEssentiallyTransitive_multiplicative_real_prod_volume`:
  positive and negative examples on nontrivial standard Borel spaces.

## References

- V. S. Varadarajan, "Groups of Automorphisms of Borel Spaces", *Trans. Amer. Math. Soc.* **109**
  (1963), 191–220, `doi:10.1090/s0002-9947-1963-0159923-5`.
- D. E. Miller, "On the Measurability of Orbits in Borel Actions", *Proc. Amer. Math. Soc.* **63**
  (1977), 165–170, `doi:10.1090/s0002-9939-1977-0440519-8`.
- R. J. Zimmer, *Ergodic Theory and Semisimple Groups*, Birkhäuser, Basel, 1984,
  `doi:10.1007/978-1-4684-9488-4`.
- A. S. Kechris, *Classical Descriptive Set Theory*, Springer-Verlag, New York, 1995,
  `doi:10.1007/978-1-4612-4190-4`, ISBN `0-387-94374-9`.
- H. Becker and A. S. Kechris, *The Descriptive Set Theory of Polish Group Actions*, Cambridge
  University Press, Cambridge, 1996, `doi:10.1017/cbo9780511735264`.
* Florent Ygouf, *Isoperiodic dynamics in rank 1 affine invariant orbifolds*, arXiv:2101.01436
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace PaperLib.MeasureTheory

/-! ### Varadarajan–Miller Closed Stabilizer Theorem -/

section ClosedStabilizer

private lemma dense_subgroupOf_topologicalClosure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) :
    Dense ((H.subgroupOf H.topologicalClosure : Subgroup H.topologicalClosure) :
      Set H.topologicalClosure) := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨k, hkU⟩
  obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU
  have hk_cl : (k : G) ∈ closure (H : Set G) := k.property
  obtain ⟨h, hhV, hhH⟩ := mem_closure_iff.mp hk_cl V hV_open hkU
  exact ⟨⟨h, H.le_topologicalClosure hhH⟩, hhV, hhH⟩

private lemma exists_compl_eq_zero_of_sublevel_dichotomy {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (hμ_univ : μ Set.univ ≠ 0) (φ : α → ℝ)
    (hdich : ∀ r : ℝ, μ {x : α | φ x ≤ r} = 0 ∨ μ {x : α | φ x ≤ r}ᶜ = 0) :
    ∃ c : ℝ, μ {x : α | φ x = c}ᶜ = 0 := by
  let A : ℝ → Set α := fun r ↦ {x : α | φ x ≤ r}
  let S : Set ℝ := {q : ℝ | ∃ q₀ : ℚ, (q₀ : ℝ) = q ∧ μ (A q₀)ᶜ = 0}
  have hS_ne : S.Nonempty := by
    have hcov : (⋃ n : ℕ, A (n : ℚ)) = Set.univ := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge (φ x)
      exact ⟨n, by simpa only [A, mem_ofPred_eq, Rat.cast_natCast] using hn⟩
    have hnot_all : ¬ ∀ n : ℕ, μ (A (n : ℚ)) = 0 := by
      intro hall
      exact hμ_univ (hcov ▸ measure_iUnion_null hall)
    push Not at hnot_all
    obtain ⟨n, hn⟩ := hnot_all
    exact ⟨((n : ℚ) : ℝ), n, rfl, (hdich (n : ℚ)).resolve_left hn⟩
  have hS_bdd : BddBelow S := by
    have hcov : (⋃ n : ℕ, (A (-(n : ℚ)))ᶜ) = Set.univ := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (-φ x)
      refine ⟨n, ?_⟩
      simp only [A, mem_compl_iff, mem_ofPred_eq, Rat.cast_natCast]
      linarith
    have hnot_all : ¬ ∀ n : ℕ, μ (A (-(n : ℚ)))ᶜ = 0 := by
      intro hall
      exact hμ_univ (hcov ▸ measure_iUnion_null hall)
    push Not at hnot_all
    obtain ⟨n₀, hn₀⟩ := hnot_all
    have hnull : μ (A (-(n₀ : ℚ))) = 0 := (hdich (-(n₀ : ℚ))).resolve_right hn₀
    refine ⟨(-(n₀ : ℚ) : ℝ), ?_⟩
    rintro q ⟨q₀, rfl, hq₀_compl⟩
    by_contra hlt
    push Not at hlt
    have hq₀_null : μ (A q₀) = 0 :=
      measure_mono_null (fun x hx ↦ le_trans hx hlt.le) hnull
    have huniv0 : μ Set.univ = 0 := by
      rw [← union_compl_self (A q₀)]
      exact measure_union_null hq₀_null hq₀_compl
    exact hμ_univ huniv0
  let c : ℝ := sInf S
  have hgt_null : ∀ q₀ : ℚ, c < (q₀ : ℝ) → μ (A q₀)ᶜ = 0 := by
    intro q₀ hlt
    obtain ⟨r, ⟨r₀, rfl, hr₀⟩, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact measure_mono_null
      (compl_subset_compl.mpr fun x hx ↦ le_trans hx hr_lt.le) hr₀
  have hlt_null : ∀ q₀ : ℚ, (q₀ : ℝ) < c → μ (A q₀) = 0 := by
    intro q₀ hlt
    have hnot_mem : (q₀ : ℝ) ∉ S := fun hmem ↦ not_le_of_gt hlt (csInf_le hS_bdd hmem)
    exact (hdich q₀).resolve_right fun h0 ↦ hnot_mem ⟨q₀, rfl, h0⟩
  refine ⟨c, ?_⟩
  have hsub : {x : α | φ x = c}ᶜ ⊆ (⋃ q₀ : {q : ℚ // (q : ℝ) < c}, A q₀.val) ∪
      (⋃ q₀ : {q : ℚ // c < (q : ℝ)}, (A q₀.val)ᶜ) := by
    intro x hx
    have hne : φ x ≠ c := hx
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      obtain ⟨q₀, hφq, hqc⟩ := exists_rat_btwn hlt
      exact mem_iUnion.mpr ⟨⟨q₀, hqc⟩, hφq.le⟩
    · right
      obtain ⟨q₀, hcq, hqφ⟩ := exists_rat_btwn hgt
      exact mem_iUnion.mpr ⟨⟨q₀, hcq⟩, not_le_of_gt hqφ⟩
  have hunion_null :
      μ ((⋃ q₀ : {q : ℚ // (q : ℝ) < c}, A q₀.val) ∪
        (⋃ q₀ : {q : ℚ // c < (q : ℝ)}, (A q₀.val)ᶜ)) = 0 :=
    measure_union_null
      (measure_iUnion_null fun q₀ ↦ hlt_null q₀.val q₀.property)
      (measure_iUnion_null fun q₀ ↦ hgt_null q₀.val q₀.property)
  exact measure_mono_null hsub hunion_null

/-- **Varadarajan–Miller closed stabilizer theorem**: let `G` be a locally compact,
second-countable topological group equipped with its Borel `σ`-algebra, acting on a standard Borel
space `Y`. If `y ∈ Y` has measurable orbit map `g ↦ g • y`, then the stabilizer
`MulAction.stabilizer G y` is a closed subgroup of `G`. -/
theorem isClosed_stabilizer_of_measurable_smul
    {G Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MulAction G Y]
    {y : Y} (hy : Measurable fun g : G ↦ g • y) :
    IsClosed (MulAction.stabilizer G y : Set G) := by
  set H : Subgroup G := MulAction.stabilizer G y
  set K : Subgroup G := H.topologicalClosure
  have hK_closed : IsClosed (K : Set G) := H.isClosed_topologicalClosure
  have : LocallyCompactSpace K := hK_closed.locallyCompactSpace
  have : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (K : Set G))
  let μK : Measure K := Measure.haar
  have hμK_univ : μK Set.univ ≠ 0 :=
    isOpen_univ.measure_ne_zero μK Set.univ_nonempty
  set HK : Subgroup K := H.subgroupOf K
  have hHK_dense : Dense (HK : Set K) := dense_subgroupOf_topologicalClosure H
  let φ : K → ℝ := fun k ↦ embeddingReal Y ((k : G) • y)
  have hφ_meas : Measurable φ :=
    (measurable_embeddingReal Y).comp (hy.comp measurable_subtypeVal)
  have hφ_right : ∀ (k : K) {h : K}, h ∈ HK → φ (k * h) = φ k := by
    intro k h hh
    have hh_act : (h : G) • y = y := hh
    change embeddingReal Y (((k : G) * (h : G)) • y) = embeddingReal Y ((k : G) • y)
    rw [mul_smul, hh_act]
  -- Step 1: Zero-one dichotomy for every sublevel set `{k | φ k ≤ r}`.
  have hzero_one : ∀ r : ℝ, μK {k : K | φ k ≤ r} = 0 ∨ μK {k : K | φ k ≤ r}ᶜ = 0 := by
    intro r
    set A : Set K := {k : K | φ k ≤ r}
    have hA_meas : MeasurableSet A := measurableSet_le hφ_meas measurable_const
    by_contra h
    push Not at h
    rcases h with ⟨hA_ne, hAc_ne⟩
    have hint : (interior (A⁻¹ * Aᶜ)).Nonempty :=
      nonempty_interior_inv_mul_of_nullMeasurableSet_haar_pos μK
        hA_meas.nullMeasurableSet hA_meas.compl.nullMeasurableSet
        (pos_iff_ne_zero.mpr hA_ne) (pos_iff_ne_zero.mpr hAc_ne)
    obtain ⟨h, hh_int, hh_HK⟩ :=
      hHK_dense.inter_open_nonempty _ isOpen_interior hint
    rcases interior_subset hh_int with ⟨a', ha', b, hb, hab⟩
    have ha : a'⁻¹ ∈ A := ha'
    have hba : a'⁻¹ * h = b := by rw [← hab, inv_mul_cancel_left]
    have hb_in : b ∈ A := by
      rw [← hba]
      change φ (a'⁻¹ * h) ≤ r
      rw [hφ_right a'⁻¹ hh_HK]
      exact ha
    exact hb hb_in
  -- Step 2: `φ` is `μK`-almost everywhere constant.
  obtain ⟨c, hEc_null⟩ := exists_compl_eq_zero_of_sublevel_dichotomy μK hμK_univ φ hzero_one
  set E : Set K := {k : K | φ k = c}
  -- Step 3: Left-invariance of `μK` upgrades `μK`-a.e. constancy to `K ≤ H`.
  have hE_ne : E.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, compl_empty] at hEc_null
    exact hμK_univ hEc_null
  obtain ⟨k₀, hk₀E⟩ := hE_ne
  set y₀ : Y := (k₀ : G) • y
  have hE_eq : ∀ k ∈ E, (k : G) • y = y₀ := by
    intro k hk
    apply (measurableEmbedding_embeddingReal Y).injective
    change φ k = φ k₀
    rw [hk, hk₀E]
  have hK_fix_y₀ : ∀ k : K, (k : G) • y₀ = y₀ := by
    intro k
    have hshift_null : μK ((k * ·) ⁻¹' Eᶜ) = 0 := by
      rw [measure_preimage_mul μK k Eᶜ, hEc_null]
    have hinter_compl : (E ∩ (k * ·) ⁻¹' E)ᶜ = Eᶜ ∪ (k * ·) ⁻¹' Eᶜ := by
      ext u
      simp only [mem_compl_iff, mem_inter_iff, mem_preimage, mem_union, not_and_or]
    have hinter_ne : (E ∩ (k * ·) ⁻¹' E).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have huniv : Eᶜ ∪ (k * ·) ⁻¹' Eᶜ = Set.univ := by
        rw [← hinter_compl, hempty, compl_empty]
      exact hμK_univ (huniv ▸ measure_union_null hEc_null hshift_null)
    obtain ⟨u, huE, hkuE⟩ := hinter_ne
    calc
      (k : G) • y₀ = (k : G) • ((u : G) • y) := by rw [hE_eq u huE]
      _ = ((k * u : K) : G) • y := by rw [← mul_smul]; rfl
      _ = y₀ := hE_eq (k * u) hkuE
  have hy₀_eq : y₀ = y := by
    have h := hK_fix_y₀ k₀⁻¹
    calc
      y₀ = (k₀⁻¹ : G) • y₀ := h.symm
      _ = (k₀⁻¹ : G) • ((k₀ : G) • y) := rfl
      _ = y := by rw [← mul_smul]; simp only [inv_mul_cancel, one_smul]
  have hK_le : (K : Set G) ⊆ (H : Set G) := by
    intro g hg
    have := hK_fix_y₀ ⟨g, hg⟩
    rwa [hy₀_eq] at this
  exact closure_subset_iff_isClosed.mp hK_le

/-- Convenience corollary of `PaperLib.MeasureTheory.isClosed_stabilizer_of_measurable_smul` for
jointly measurable group actions (`MeasurableSMul₂ G Y`). -/
theorem isClosed_stabilizer_of_measurableSMul₂
    {G Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MulAction G Y] [MeasurableSMul₂ G Y]
    (y : Y) :
    IsClosed (MulAction.stabilizer G y : Set G) :=
  isClosed_stabilizer_of_measurable_smul
    (measurable_smul.comp (measurable_id.prodMk measurable_const))

end ClosedStabilizer

/-! ### Standard Borel Structure of Homogeneous Coset Spaces -/

section StandardBorelQuotient

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- For a closed subgroup `H` of a locally compact, second-countable, Hausdorff Borel topological
group `G`, the canonical quotient `σ`-algebra `Quotient.instMeasurableSpace` on `G ⧸ H` coincides
with the Borel `σ`-algebra of the quotient topology. -/
theorem borelSpace_quotientGroup_of_isClosed (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    BorelSpace (G ⧸ H) := by
  have : T1Space (G ⧸ H) := QuotientGroup.t1Space_iff.mpr hH
  have : PolishSpace G := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  refine ⟨le_antisymm ?_ ?_⟩
  · -- `Quotient.instMeasurableSpace ≤ borel (G ⧸ H)` via a global Borel cross-section.
    let mB : MeasurableSpace (G ⧸ H) := borel (G ⧸ H)
    have : @BorelSpace (G ⧸ H) _ mB := ⟨rfl⟩
    have : @OpensMeasurableSpace (G ⧸ H) _ mB := @BorelSpace.opensMeasurable _ _ mB _
    have hq : IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ H) :=
      ⟨QuotientGroup.mk_surjective, QuotientGroup.continuous_mk, QuotientGroup.isOpenMap_coe⟩
    obtain ⟨c, hc_meas, hc_right⟩ :=
      @IsOpenQuotientMap.exists_measurable_rightInverse (G ⧸ H) G _ _ _ _ _ _ mB _
        QuotientGroup.mk hq
    intro s hs
    have hs_pre : MeasurableSet (QuotientGroup.mk ⁻¹' s) := measurableSet_quotient.mp hs
    have hpre_eq : c ⁻¹' (QuotientGroup.mk ⁻¹' s) = s := by
      ext x
      simp only [mem_preimage, hc_right x]
    rw [← hpre_eq]
    exact hc_meas hs_pre
  · -- `borel (G ⧸ H) ≤ Quotient.instMeasurableSpace` by continuity of `QuotientGroup.mk`.
    refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    exact measurableSet_quotient.mpr (hU.preimage QuotientGroup.continuous_mk).measurableSet

/-- For a closed subgroup `H` of a locally compact, second-countable, Hausdorff Borel topological
group `G`, the homogeneous coset space `G ⧸ H` equipped with its canonical quotient `σ`-algebra is
a standard Borel space. -/
theorem standardBorelSpace_quotientGroup_of_isClosed (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    StandardBorelSpace (G ⧸ H) := by
  have : IsClosed (H : Set G) := hH
  have : T2Space (G ⧸ H) := QuotientGroup.instT2Space
  have : PolishSpace (G ⧸ H) :=
    TauCeti.polishSpace_of_weaklyLocallyCompactSpace (G ⧸ H)
  have : BorelSpace (G ⧸ H) := borelSpace_quotientGroup_of_isClosed H hH
  exact standardBorel_of_polish

end StandardBorelQuotient

/-! ### Orbit Embedding and Homogeneous Measure Lifting -/

section OrbitEmbedding

/-- The range of `MulAction.ofQuotientStabilizer G y` is the orbit `MulAction.orbit G y`. -/
lemma range_ofQuotientStabilizer (G : Type*) [Group G] {Y : Type*} [MulAction G Y] (y : Y) :
    Set.range (MulAction.ofQuotientStabilizer G y) = MulAction.orbit G y := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact MulAction.ofQuotientStabilizer_mem_orbit G y q
  · rintro ⟨g, rfl⟩
    exact ⟨QuotientGroup.mk g, rfl⟩

/-- When `g ↦ g • y` is measurable, `MulAction.ofQuotientStabilizer G y` is measurable with respect
to the canonical quotient `σ`-algebra on `G ⧸ MulAction.stabilizer G y`. -/
lemma measurable_ofQuotientStabilizer {G Y : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSpace Y] [MulAction G Y] {y : Y} (hy : Measurable fun g : G ↦ g • y) :
    Measurable (MulAction.ofQuotientStabilizer G y) := fun _ hs ↦
  measurableSet_quotient.mpr (hy hs)

section LusinSouslinOrbit

variable {G Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace Y] [StandardBorelSpace Y] [MulAction G Y]

/-- **Lusin–Souslin orbit embedding**: for a measurable orbit map `g ↦ g • y` of a locally compact,
second-countable, Hausdorff Borel topological group `G` into a standard Borel space `Y`, the
canonical equivariant map `MulAction.ofQuotientStabilizer G y : G ⧸ MulAction.stabilizer G y → Y`
is a measurable embedding. -/
theorem measurableEmbedding_ofQuotientStabilizer {y : Y} (hy : Measurable fun g : G ↦ g • y) :
    MeasurableEmbedding (MulAction.ofQuotientStabilizer G y) := by
  have hclosed : IsClosed (MulAction.stabilizer G y : Set G) :=
    isClosed_stabilizer_of_measurable_smul hy
  have : StandardBorelSpace (G ⧸ MulAction.stabilizer G y) :=
    standardBorelSpace_quotientGroup_of_isClosed (MulAction.stabilizer G y) hclosed
  exact (measurable_ofQuotientStabilizer hy).measurableEmbedding
    (MulAction.injective_ofQuotientStabilizer G y)

/-- **Borel measurability of orbits**: for a measurable orbit map `g ↦ g • y` of a locally compact,
second-countable, Hausdorff Borel topological group `G` into a standard Borel space `Y`, the orbit
`MulAction.orbit G y` is a Borel measurable subset of `Y`. -/
theorem measurableSet_orbit_of_measurable_smul {y : Y} (hy : Measurable fun g : G ↦ g • y) :
    MeasurableSet (MulAction.orbit G y) := by
  rw [← range_ofQuotientStabilizer G y]
  exact (measurableEmbedding_ofQuotientStabilizer hy).measurableSet_range

/-- For a jointly measurable action of a locally compact, second-countable, Hausdorff Borel
topological group `G` on a standard Borel space `Y`, every orbit `MulAction.orbit G y` is
measurable. -/
theorem measurableSet_orbit_of_measurableSMul₂ [MeasurableSMul₂ G Y] (y : Y) :
    MeasurableSet (MulAction.orbit G y) :=
  measurableSet_orbit_of_measurable_smul
    (measurable_smul.comp (measurable_id.prodMk measurable_const))

/-- **Homogeneous-space lifting of orbit-supported invariant probability measures**: if a
`G`-invariant probability measure `μ` on a standard Borel space `Y` assigns full mass to the orbit
of a point `y` with measurable orbit map `g ↦ g • y`, then `μ` is the pushforward along
`MulAction.ofQuotientStabilizer G y` of a `G`-invariant probability measure `μ₀` on
`G ⧸ MulAction.stabilizer G y`. -/
theorem exists_smulInvariant_probMeasure_quotient_of_orbit_conull
    {y : Y} (hy : Measurable fun g : G ↦ g • y)
    (μ : Measure Y) [IsProbabilityMeasure μ] [SMulInvariantMeasure G Y μ]
    (hμ : μ (MulAction.orbit G y)ᶜ = 0) :
    ∃ μ₀ : Measure (G ⧸ MulAction.stabilizer G y),
      IsProbabilityMeasure μ₀ ∧
      SMulInvariantMeasure G (G ⧸ MulAction.stabilizer G y) μ₀ ∧
      Measure.map (MulAction.ofQuotientStabilizer G y) μ₀ = μ := by
  let ι : G ⧸ MulAction.stabilizer G y → Y := MulAction.ofQuotientStabilizer G y
  have hι : MeasurableEmbedding ι := measurableEmbedding_ofQuotientStabilizer hy
  let μ₀ : Measure (G ⧸ MulAction.stabilizer G y) := Measure.comap ι μ
  have hmap : Measure.map ι μ₀ = μ := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hι.measurable hs,
      hι.comap_apply μ (ι ⁻¹' s), Set.image_preimage_eq_inter_range]
    have hrange_eq : Set.range ι = MulAction.orbit G y := range_ofQuotientStabilizer G y
    have hcompl_null : μ (Set.range ι)ᶜ = 0 := hrange_eq ▸ hμ
    have hdiff_null : μ (s ∩ (Set.range ι)ᶜ) = 0 :=
      measure_mono_null inter_subset_right hcompl_null
    have hsplit : μ s = μ (s ∩ Set.range ι) + μ (s ∩ (Set.range ι)ᶜ) := by
      have hdisj : Disjoint (s ∩ Set.range ι) (s ∩ (Set.range ι)ᶜ) :=
        disjoint_compl_right.mono inter_subset_right inter_subset_right
      rw [← measure_union hdisj (hs.inter hι.measurableSet_range.compl),
        ← inter_union_distrib_left, union_compl_self, inter_univ]
    rw [hsplit, hdiff_null, add_zero]
  have hprob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    calc
      μ₀ Set.univ = μ₀ (ι ⁻¹' Set.univ) := rfl
      _ = (Measure.map ι μ₀) Set.univ := (Measure.map_apply hι.measurable MeasurableSet.univ).symm
      _ = μ Set.univ := by rw [hmap]
      _ = 1 := measure_univ
  have hinv : SMulInvariantMeasure G (G ⧸ MulAction.stabilizer G y) μ₀ := by
    refine ⟨fun g s hs ↦ ?_⟩
    rw [hι.comap_apply μ ((g • ·) ⁻¹' s), hι.comap_apply μ s]
    have himage_eq : ι '' ((g • ·) ⁻¹' s) = (g • ·) ⁻¹' (ι '' s) := by
      ext z
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨g • q, hq, MulAction.ofQuotientStabilizer_smul G y g q⟩
      · rintro ⟨q', hq', hgz⟩
        refine ⟨g⁻¹ • q', ?_, ?_⟩
        · simpa only [mem_preimage, smul_inv_smul] using hq'
        · calc
            ι (g⁻¹ • q') = g⁻¹ • ι q' := MulAction.ofQuotientStabilizer_smul G y g⁻¹ q'
            _ = g⁻¹ • (g • z) := by rw [hgz]
            _ = z := inv_smul_smul g z
    rw [himage_eq]
    exact SMulInvariantMeasure.measure_preimage_smul g (hι.measurableSet_image.mpr hs)
  exact ⟨μ₀, hprob, hinv, hmap⟩

end LusinSouslinOrbit

end OrbitEmbedding

/-! ### Essential Transitivity -/

section EssentialTransitivity

/-- A measure `μ` on a measurable `G`-space `Y` is *essentially transitive* if there exists a point
`y ∈ Y` whose orbit `MulAction.orbit G y` is measurable and `μ`-conull
(`μ (MulAction.orbit G y)ᶜ = 0`). -/
@[expose]
def IsEssentiallyTransitive (G : Type*) {Y : Type*} [Group G] [MulAction G Y]
    [MeasurableSpace Y] (μ : Measure Y) : Prop :=
  ∃ y : Y, MeasurableSet (MulAction.orbit G y) ∧ μ (MulAction.orbit G y)ᶜ = 0

/-- Equivalence characterization of `PaperLib.MeasureTheory.IsEssentiallyTransitive`. -/
lemma isEssentiallyTransitive_iff {G Y : Type*} [Group G] [MulAction G Y]
    [MeasurableSpace Y] {μ : Measure Y} :
    IsEssentiallyTransitive G μ ↔
      ∃ y : Y, MeasurableSet (MulAction.orbit G y) ∧ μ (MulAction.orbit G y)ᶜ = 0 :=
  Iff.rfl

/-- For a locally compact, second-countable, Hausdorff Borel topological group `G` acting on a
standard Borel space `Y`, any measure `μ` whose complement of `MulAction.orbit G y` is null (for a
point `y` with measurable orbit map `g ↦ g • y`) is essentially transitive: measurability of the
orbit holds automatically. -/
theorem isEssentiallyTransitive_of_orbit_compl_null
    {G Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MulAction G Y]
    {y : Y} (hy : Measurable fun g : G ↦ g • y)
    {μ : Measure Y} (hμ : μ (MulAction.orbit G y)ᶜ = 0) :
    IsEssentiallyTransitive G μ :=
  ⟨y, measurableSet_orbit_of_measurable_smul hy, hμ⟩

/-- Every measure on a nonempty space carrying a pretransitive group action is essentially
transitive. -/
theorem isEssentiallyTransitive_of_isPretransitive
    (G : Type*) {Y : Type*} [Group G] [MulAction G Y] [MulAction.IsPretransitive G Y]
    [Nonempty Y] [MeasurableSpace Y] (μ : Measure Y) :
    IsEssentiallyTransitive G μ := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  have horb : MulAction.orbit G y = Set.univ := MulAction.orbit_eq_univ G y
  exact ⟨y, horb ▸ MeasurableSet.univ, by simp [horb]⟩

/-- Every essentially transitive `G`-invariant probability measure for a jointly measurable action
of a locally compact, second-countable, Hausdorff Borel topological group `G` on a standard Borel
space `Y` is the equivariant pushforward of a `G`-invariant probability measure on a homogeneous
space `G ⧸ MulAction.stabilizer G y`. -/
theorem exists_smulInvariant_probMeasure_quotient_of_essentiallyTransitive
    {G Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MulAction G Y] [MeasurableSMul₂ G Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] [SMulInvariantMeasure G Y μ]
    (hμ : IsEssentiallyTransitive G μ) :
    ∃ (y : Y) (μ₀ : Measure (G ⧸ MulAction.stabilizer G y)),
      IsProbabilityMeasure μ₀ ∧
      SMulInvariantMeasure G (G ⧸ MulAction.stabilizer G y) μ₀ ∧
      Measure.map (MulAction.ofQuotientStabilizer G y) μ₀ = μ := by
  obtain ⟨y, _, hy_null⟩ := hμ
  have hy : Measurable fun g : G ↦ g • y :=
    measurable_smul.comp (measurable_id.prodMk measurable_const)
  obtain ⟨μ₀, hprob, hinv, hmap⟩ :=
    exists_smulInvariant_probMeasure_quotient_of_orbit_conull hy μ hy_null
  exact ⟨y, μ₀, hprob, hinv, hmap⟩

end EssentialTransitivity

/-! ### Positive and Negative Examples on Nontrivial Spaces -/

section Examples

/-- Positive example on the nontrivial standard Borel space `ℝ`: Lebesgue measure `volume` is
essentially transitive under the translation action of `Multiplicative ℝ`. -/
theorem isEssentiallyTransitive_multiplicative_real_volume :
    Nontrivial ℝ ∧ IsEssentiallyTransitive (Multiplicative ℝ) (volume : Measure ℝ) :=
  ⟨inferInstance, isEssentiallyTransitive_of_isPretransitive (Multiplicative ℝ) volume⟩

/-- Negative example on the nontrivial standard Borel space `ℝ × ℝ`: the two-point uniform
probability measure supported on `(0, 0)` and `(0, 1)` is not essentially transitive under the
diagonal translation action of `Multiplicative ℝ`. -/
theorem not_isEssentiallyTransitive_multiplicative_real_prod_twoPoint :
    Nontrivial (ℝ × ℝ) ∧
      IsProbabilityMeasure
        ((1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (1 : ℝ))) ∧
      ¬ IsEssentiallyTransitive (Multiplicative ℝ)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (1 : ℝ))) := by
  let ν : Measure (ℝ × ℝ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((0 : ℝ), (1 : ℝ))
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1
  refine ⟨inferInstance, hprob, ?_⟩
  rw [isEssentiallyTransitive_iff]
  rintro ⟨⟨a, b⟩, hm, hnull⟩
  have hnot_both : ¬ (((0 : ℝ), (0 : ℝ)) ∈ MulAction.orbit (Multiplicative ℝ) (a, b) ∧
      ((0 : ℝ), (1 : ℝ)) ∈ MulAction.orbit (Multiplicative ℝ) (a, b)) := by
    rintro ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩
    have h1 : (Multiplicative.toAdd g₁ + a, Multiplicative.toAdd g₁ + b) = (0, 0) := hg₁
    have h2 : (Multiplicative.toAdd g₂ + a, Multiplicative.toAdd g₂ + b) = (0, 1) := hg₂
    have h1a : Multiplicative.toAdd g₁ + a = 0 := congrArg Prod.fst h1
    have h1b : Multiplicative.toAdd g₁ + b = 0 := congrArg Prod.snd h1
    have h2a : Multiplicative.toAdd g₂ + a = 0 := congrArg Prod.fst h2
    have h2b : Multiplicative.toAdd g₂ + b = 1 := congrArg Prod.snd h2
    linarith
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
  by_cases h00 : ((0 : ℝ), (0 : ℝ)) ∈ MulAction.orbit (Multiplicative ℝ) (a, b)
  · have h01 : ((0 : ℝ), (1 : ℝ)) ∈ (MulAction.orbit (Multiplicative ℝ) (a, b))ᶜ :=
      fun hmem ↦ hnot_both ⟨h00, hmem⟩
    have hle : (1 / 2 : ℝ≥0∞) ≤ ν (MulAction.orbit (Multiplicative ℝ) (a, b))ᶜ := by
      calc
        (1 / 2 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) * Measure.dirac ((0 : ℝ), (1 : ℝ))
            (MulAction.orbit (Multiplicative ℝ) (a, b))ᶜ := by
          rw [Measure.dirac_apply' _ hm.compl, indicator_of_mem h01, Pi.one_apply, mul_one]
        _ ≤ ν (MulAction.orbit (Multiplicative ℝ) (a, b))ᶜ := le_add_self
    rw [hnull, nonpos_iff_eq_zero] at hle
    exact hhalf_ne hle
  · have h00' : ((0 : ℝ), (0 : ℝ)) ∈ (MulAction.orbit (Multiplicative ℝ) (a, b))ᶜ := h00
    have hle : (1 / 2 : ℝ≥0∞) ≤ ν (MulAction.orbit (Multiplicative ℝ) (a, b))ᶜ := by
      calc
        (1 / 2 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) * Measure.dirac ((0 : ℝ), (0 : ℝ))
            (MulAction.orbit (Multiplicative ℝ) (a, b))ᶜ := by
          rw [Measure.dirac_apply' _ hm.compl, indicator_of_mem h00', Pi.one_apply, mul_one]
        _ ≤ ν (MulAction.orbit (Multiplicative ℝ) (a, b))ᶜ := le_self_add
    rw [hnull, nonpos_iff_eq_zero] at hle
    exact hhalf_ne hle

/-- Negative example with a `G`-invariant measure on the nontrivial standard Borel space `ℝ × ℝ`:
two-dimensional Lebesgue measure `volume` is not essentially transitive under the diagonal
translation action of `Multiplicative ℝ`. -/
theorem not_isEssentiallyTransitive_multiplicative_real_prod_volume :
    Nontrivial (ℝ × ℝ) ∧
      ¬ IsEssentiallyTransitive (Multiplicative ℝ) (volume : Measure (ℝ × ℝ)) := by
  refine ⟨inferInstance, ?_⟩
  rw [isEssentiallyTransitive_iff]
  rintro ⟨⟨a, b⟩, hm, hnull⟩
  have horb_eq : MulAction.orbit (Multiplicative ℝ) (a, b) =
      {p : ℝ × ℝ | p.2 = p.1 + (b - a)} := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨g, hg⟩
      have hx : Multiplicative.toAdd g + a = x := congrArg Prod.fst hg
      have hy : Multiplicative.toAdd g + b = y := congrArg Prod.snd hg
      change y = x + (b - a)
      linarith
    · intro hxy
      have hxy' : y = x + (b - a) := hxy
      refine ⟨Multiplicative.ofAdd (x - a), ?_⟩
      change (x - a + a, x - a + b) = (x, y)
      ext
      · ring
      · change x - a + b = y
        linarith
  have horb_null : (volume : Measure (ℝ × ℝ)) (MulAction.orbit (Multiplicative ℝ) (a, b)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hm]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hm)).mpr ?_
    refine Eventually.of_forall fun x ↦ ?_
    have hsec : Prod.mk x ⁻¹' MulAction.orbit (Multiplicative ℝ) (a, b) = {x + (b - a)} := by
      ext y
      simp only [mem_preimage, horb_eq, mem_ofPred_eq, mem_singleton_iff]
    dsimp only
    rw [hsec, Real.volume_singleton]
    rfl
  have huniv0 : (volume : Measure (ℝ × ℝ)) Set.univ = 0 := by
    rw [← union_compl_self (MulAction.orbit (Multiplicative ℝ) (a, b))]
    exact measure_union_null horb_null hnull
  have huniv_top : (volume : Measure (ℝ × ℝ)) Set.univ = ∞ := by
    rw [Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod, Real.volume_univ]
    exact ENNReal.top_mul_top
  rw [huniv_top] at huniv0
  exact ENNReal.top_ne_zero huniv0

end Examples

end PaperLib.MeasureTheory
