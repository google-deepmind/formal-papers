module

public import PaperLib.Combinatorics.BohrRank.CompactConvolution

import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Finite-Index Endomorphisms, Compact Bogolyubov, and Triple Sumsets

This module builds on `PaperLib.Combinatorics.BohrRank.Basic` and
`PaperLib.Combinatorics.BohrRank.CompactConvolution` to prove four results on compact abelian
groups: (1) topological, Haar-measure, composition, and dual-fiber bounds for finite-index
continuous homomorphisms; (2) the compact Bogolyubov theorem for `[0, 1]`-valued functions and
measurable sets; (3) the compact Bohr-set image theorem under finite-index continuous homomorphisms;
and (4) the compact triple sumset Bohr theorem.

## Main declarations

- `TopologicalAddGroup.isClosed_range_of_continuous`,
  `TopologicalAddGroup.isOpen_range_of_finiteIndex`, `TopologicalAddGroup.isOpenMap_of_finiteIndex`,
  `TopologicalAddGroup.addHaarProb_range_eq_inv_index`,
  `TopologicalAddGroup.map_addHaarProb_eq_index_smul_restrict`,
  `TopologicalAddGroup.quasiMeasurePreserving_of_finiteIndex`,
  `TopologicalAddGroup.ae_comp_of_finiteIndex`, `TopologicalAddGroup.lintegral_comp_le_index_mul`,
  `TopologicalAddGroup.integral_comp_eq_index_mul_setIntegral`,
  `TopologicalAddGroup.integral_comp_le_index_mul`:
  topological and Haar-measure transport along finite-index continuous homomorphisms.
- `TopologicalAddGroup.finiteIndex_comp`, `TopologicalAddGroup.index_comp_le_mul`,
  `TopologicalAddGroup.finite_fiber_compChar_of_finiteIndex`,
  `TopologicalAddGroup.ncard_fiber_compChar_le_index`,
  `TopologicalAddGroup.summable_compChar_of_finiteIndex`,
  `TopologicalAddGroup.tsum_compChar_le_index_mul`:
  composition index submultiplicativity and dual pullback fiber and series bounds.
- `TopologicalAddGroup.containsBohrSetOfRank_fourfold_haarRealConv`,
  `TopologicalAddGroup.containsBohrSetOfRank_fourfold_diff`: compact Bogolyubov theorem.
- `TopologicalAddGroup.bohrImageRankBound`, `TopologicalAddGroup.bohrImageRankBound_def`,
  `TopologicalAddGroup.containsBohrSetOfRank_image_of_finiteIndex`,
  `TopologicalAddGroup.ContainsBohrSetOfRank.image_of_finiteIndex`:
  quantitative Bohr-set image theorem under finite-index continuous homomorphisms.
- `TopologicalAddGroup.exists_containsBohrSetOfRank_haarRealConv_threefold`,
  `TopologicalAddGroup.exists_containsBohrSetOfRank_haarRealConv_threefold_of_sum_eq_one`:
  compact triple sumset Bohr theorem.
- `TopologicalAddGroup.addHaarProb_range_zeroEnd_zmodTwo`,
  `TopologicalAddGroup.ncard_fiber_compChar_zeroEnd_zmodTwo`,
  `TopologicalAddGroup.containsBohrSetOfRank_fourfold_diff_singleton_one_zmodTwo`,
  `TopologicalAddGroup.not_containsBohrSetOfRank_singleton_one_zmodTwo`,
  `TopologicalAddGroup.exists_containsBohrSetOfRank_haarRealConv_threefold_zmodTwo`:
  concrete positive and negative witnesses on `ZMod 2`.

## References

* John T. Griesmer, Anh N. Le, Thái Hoàng Lê, *Bohr sets in sumsets II: countable abelian
  groups*, arXiv:2207.04150 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Pointwise Topology

namespace TopologicalAddGroup

/-! ### 1. Finite-index continuous homomorphisms, Haar transport, and dual fibers -/

section FiniteIndexTopology

variable {K L : Type*} [AddCommGroup K] [TopologicalSpace K] [CompactSpace K]
  [AddCommGroup L] [TopologicalSpace L] [T2Space L]

/-- The range of a continuous homomorphism from a compact group to a Hausdorff group is closed. -/
theorem isClosed_range_of_continuous (φ : K →ₜ+ L) :
    IsClosed (φ.toAddMonoidHom.range : Set L) := by
  rw [show (φ.toAddMonoidHom.range : Set L) = φ '' univ by ext y; simp]
  exact (isCompact_univ.image φ.continuous).isClosed

/-- A finite-index range of a continuous homomorphism from a compact group to a Hausdorff
topological additive group is open. -/
theorem isOpen_range_of_finiteIndex [IsTopologicalAddGroup L] (φ : K →ₜ+ L)
    [φ.toAddMonoidHom.range.FiniteIndex] : IsOpen (φ.toAddMonoidHom.range : Set L) :=
  φ.toAddMonoidHom.range.isOpen_of_isClosed_of_finiteIndex (isClosed_range_of_continuous φ)

/-- A continuous homomorphism with finite-index range from a compact topological additive group to a
Hausdorff topological additive group is an open map. -/
theorem isOpenMap_of_finiteIndex [IsTopologicalAddGroup K] [IsTopologicalAddGroup L]
    (φ : K →ₜ+ L) [φ.toAddMonoidHom.range.FiniteIndex] : IsOpenMap φ := by
  let e := QuotientAddGroup.quotientKerEquivRange φ.toAddMonoidHom
  let hhomeo : K ⧸ φ.toAddMonoidHom.ker ≃ₜ φ.toAddMonoidHom.range :=
    (continuous_quot_lift _ (φ.continuous.subtype_mk fun x ↦ ⟨x, rfl⟩)).homeoOfEquivCompactToT2
      (f := e.toEquiv)
  rw [show (φ : K → L) = (Subtype.val : φ.toAddMonoidHom.range → L) ∘ hhomeo ∘
      (QuotientAddGroup.mk : K → K ⧸ φ.toAddMonoidHom.ker) from rfl]
  exact ((isOpen_range_of_finiteIndex φ).isOpenMap_subtypeVal.comp hhomeo.isOpenMap).comp
    QuotientAddGroup.isOpenMap_coe

end FiniteIndexTopology

section FiniteIndexHaarRange

variable {K L : Type*} [AddCommGroup K] [TopologicalSpace K] [CompactSpace K]
  [AddCommGroup L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [CompactSpace L] [T2Space L] [MeasurableSpace L] [BorelSpace L]

omit [T2Space L] in
private lemma addHaarProb_subgroup_eq_inv_index (H : AddSubgroup L) [H.FiniteIndex]
    (hH : MeasurableSet (H : Set L)) : addHaarProb L (H : Set L) = (H.index : ℝ≥0∞)⁻¹ := by
  classical
  let _ : Fintype (L ⧸ H) := H.fintypeQuotientOfFiniteIndex
  let coset : L ⧸ H → Set L := fun q ↦ (-(Quotient.out q) + ·) ⁻¹' (H : Set L)
  have hmk : ∀ {q : L ⧸ H} {x : L}, x ∈ coset q → QuotientAddGroup.mk (s := H) x = q := by
    intro q x hx; have h1 : -((-Quotient.out q) + x) ∈ H := H.neg_mem hx
    rw [show -((-Quotient.out q) + x) = -x + Quotient.out q by abel] at h1
    exact (QuotientAddGroup.eq.mpr h1).trans (Quotient.out_eq q)
  have hdisj : Pairwise (Function.onFun Disjoint coset) := fun _ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    exact fun _ hx₁ hx₂ ↦ hne ((hmk hx₁).symm.trans (hmk hx₂))
  have hunion : (⋃ q : L ⧸ H, coset q) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨QuotientAddGroup.mk x, QuotientAddGroup.eq.mp (Quotient.out_eq _)⟩
  have hsum : (H.index : ℝ≥0∞) * addHaarProb L (H : Set L) = 1 := calc
    (H.index : ℝ≥0∞) * addHaarProb L (H : Set L) = ∑ _q : L ⧸ H, addHaarProb L (H : Set L) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, H.index_eq_card,
        Nat.card_eq_fintype_card]
    _ = ∑' q : L ⧸ H, addHaarProb L (coset q) := by
        rw [tsum_fintype]
        exact Finset.sum_congr rfl fun q _ ↦
          (measure_preimage_add (addHaarProb L) (-Quotient.out q) (H : Set L)).symm
    _ = 1 := by
        rw [← measure_iUnion hdisj fun _ ↦ hH.preimage (continuous_const_add _).measurable,
          hunion, measure_univ]
  rw [← one_mul (addHaarProb L (H : Set L)),
    ← ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr H.index_ne_zero) (ENNReal.natCast_ne_top _),
    mul_assoc, hsum, mul_one]

/-- The normalized Haar probability of a finite-index continuous range equals `(H.index)⁻¹`. -/
theorem addHaarProb_range_eq_inv_index (φ : K →ₜ+ L) [φ.toAddMonoidHom.range.FiniteIndex] :
    addHaarProb L (φ.toAddMonoidHom.range : Set L) =
      (φ.toAddMonoidHom.range.index : ℝ≥0∞)⁻¹ :=
  addHaarProb_subgroup_eq_inv_index φ.toAddMonoidHom.range
    (isClosed_range_of_continuous φ).measurableSet

end FiniteIndexHaarRange

section FiniteIndexHaar

variable {K L : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [AddCommGroup L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [CompactSpace L] [T2Space L] [MeasurableSpace L] [BorelSpace L]

/-- Exact pushforward formula: `Measure.map φ (addHaarProb K) = φ.range.index • μ_L.restrict H`. -/
theorem map_addHaarProb_eq_index_smul_restrict (φ : K →ₜ+ L)
    [φ.toAddMonoidHom.range.FiniteIndex] :
    Measure.map φ (addHaarProb K) =
      (φ.toAddMonoidHom.range.index : ℝ≥0∞) •
        (addHaarProb L).restrict (φ.toAddMonoidHom.range : Set L) := by
  let H : AddSubgroup L := φ.toAddMonoidHom.range
  have hHclosed := isClosed_range_of_continuous φ; have hHmeas := hHclosed.measurableSet
  have _ : CompactSpace H := isCompact_iff_compactSpace.mp hHclosed.isCompact
  let φ_range : K →ₜ+ H :=
    { toAddMonoidHom := φ.toAddMonoidHom.rangeRestrict
      continuous_toFun := φ.continuous.subtype_mk fun x ↦ ⟨x, rfl⟩ }
  let μH : Measure H := Measure.comap ((↑) : H → L) ((H.index : ℝ≥0∞) • addHaarProb L)
  have hcomap : ∀ t : Set H, μH t = ((H.index : ℝ≥0∞) • addHaarProb L) (((↑) : H → L) '' t) :=
    fun t ↦ (MeasurableEmbedding.subtypeVal hHmeas).comap_apply _ t
  have _ : IsProbabilityMeasure μH := ⟨by
    rw [hcomap, Set.image_univ, Subtype.range_coe, smul_apply, smul_eq_mul,
      addHaarProb_range_eq_inv_index φ,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr H.index_ne_zero) (ENNReal.natCast_ne_top _)]⟩
  have hμH_eq : μH = addHaarProb H := eq_addHaarProb_of_map_add_left H μH fun a ↦ by
    ext s hs
    rw [Measure.map_apply (continuous_const_add a).measurable hs, hcomap, hcomap,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    congr 1
    rw [show ((↑) : H → L) '' ((a + ·) ⁻¹' s) = ((a : L) + ·) ⁻¹' (((↑) : H → L) '' s) by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨a + x, hx, rfl⟩
      · rintro ⟨z, hz, hzy⟩
        have hyH : y ∈ H := by
            rw [eq_sub_of_add_eq' hzy.symm]; exact H.sub_mem z.property a.property
        exact ⟨⟨y, hyH⟩, by simpa [show a + ⟨y, hyH⟩ = z from Subtype.ext hzy.symm] using hz, rfl⟩,
      measure_preimage_add]
  calc Measure.map φ (addHaarProb K)
      = Measure.map ((↑) : H → L) (Measure.map φ_range (addHaarProb K)) :=
        (Measure.map_map measurable_subtypeVal (map_continuous φ_range).measurable).symm
    _ = ((H.index : ℝ≥0∞) • addHaarProb L).restrict (H : Set L) := by
        rw [map_addHaarProb_eq φ_range φ.toAddMonoidHom.rangeRestrict_surjective, ← hμH_eq]
        exact map_comap_subtypeVal hHmeas _
    _ = (H.index : ℝ≥0∞) • (addHaarProb L).restrict (H : Set L) := Measure.restrict_smul _ _ _

/-- Any finite-index continuous homomorphism is quasi-measure-preserving for `addHaarProb`. -/
theorem quasiMeasurePreserving_of_finiteIndex (φ : K →ₜ+ L)
    [φ.toAddMonoidHom.range.FiniteIndex] :
    QuasiMeasurePreserving φ (addHaarProb K) (addHaarProb L) :=
  ⟨φ.continuous.aemeasurable, by
    rw [map_addHaarProb_eq_index_smul_restrict φ]
    exact (Measure.restrict_le_self.absolutelyContinuous).smul_left _⟩

/-- Almost-everywhere equality pulls back along any finite-index continuous homomorphism. -/
theorem ae_comp_of_finiteIndex (φ : K →ₜ+ L) [φ.toAddMonoidHom.range.FiniteIndex]
    {α : Type*} {p q : L → α} (hpq : p =ᵐ[addHaarProb L] q) :
    (p ∘ φ) =ᵐ[addHaarProb K] (q ∘ φ) := (quasiMeasurePreserving_of_finiteIndex φ).ae_eq_comp hpq

/-- Lebesgue-integral index bound for composition with a finite-index continuous homomorphism. -/
theorem lintegral_comp_le_index_mul (φ : K →ₜ+ L) [φ.toAddMonoidHom.range.FiniteIndex]
    {f : L → ℝ≥0∞} (hf : AEMeasurable f (addHaarProb L)) :
    (∫⁻ x, f (φ x) ∂(addHaarProb K)) ≤
      (φ.toAddMonoidHom.range.index : ℝ≥0∞) * ∫⁻ y, f y ∂(addHaarProb L) := by
  have hf_map := hf.mono_ac (quasiMeasurePreserving_of_finiteIndex φ).absolutelyContinuous
  rw [← lintegral_map' hf_map φ.continuous.measurable.aemeasurable,
    map_addHaarProb_eq_index_smul_restrict φ, lintegral_smul_measure, smul_eq_mul]
  exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _

/-- Exact Bochner-integral pullback identity along a finite-index continuous homomorphism. -/
theorem integral_comp_eq_index_mul_setIntegral (φ : K →ₜ+ L)
    [φ.toAddMonoidHom.range.FiniteIndex] {f : L → ℝ}
    (hf : AEStronglyMeasurable f (addHaarProb L)) :
    (∫ x, f (φ x) ∂(addHaarProb K)) =
      (φ.toAddMonoidHom.range.index : ℝ) *
        ∫ y in (φ.toAddMonoidHom.range : Set L), f y ∂(addHaarProb L) := by
  have hf_map := hf.mono_ac (quasiMeasurePreserving_of_finiteIndex φ).absolutelyContinuous
  have hmap := integral_map (φ := (φ : K → L)) φ.continuous.measurable.aemeasurable hf_map
  rw [← hmap, map_addHaarProb_eq_index_smul_restrict φ, integral_smul_measure,
    ENNReal.toReal_natCast, smul_eq_mul]

/-- Bochner-integral index inequality for nonnegative integrable functions composed with `φ`. -/
theorem integral_comp_le_index_mul (φ : K →ₜ+ L) [φ.toAddMonoidHom.range.FiniteIndex]
    {f : L → ℝ} (hf_nonneg : 0 ≤ᵐ[addHaarProb L] f) (hf_int : Integrable f (addHaarProb L)) :
    (∫ x, f (φ x) ∂(addHaarProb K)) ≤
      (φ.toAddMonoidHom.range.index : ℝ) * ∫ y, f y ∂(addHaarProb L) := by
  rw [integral_comp_eq_index_mul_setIntegral φ hf_int.aestronglyMeasurable]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hf_int hf_nonneg) (Nat.cast_nonneg _)

end FiniteIndexHaar

section FiniteIndexCompAndDual

private lemma finite_and_card_monoidHom_quotient_le {L : Type*} [AddCommGroup L]
    (H : AddSubgroup L) [H.FiniteIndex] :
    Finite (Multiplicative (L ⧸ H) →* ℂ) ∧ Nat.card (Multiplicative (L ⧸ H) →* ℂ) ≤ H.index := by
  let _ : Fintype (L ⧸ H) := H.fintypeQuotientOfFiniteIndex
  let _ : Fintype (Multiplicative (L ⧸ H)) := Fintype.ofEquiv (L ⧸ H) Multiplicative.ofAdd
  have hli := linearIndependent_monoidHom (Multiplicative (L ⧸ H)) ℂ
  have hfin : Finite (Multiplicative (L ⧸ H) →* ℂ) := hli.finite
  let _ : Fintype (Multiplicative (L ⧸ H) →* ℂ) := Fintype.ofFinite _
  refine ⟨hfin, ?_⟩
  rw [Nat.card_eq_fintype_card, H.index_eq_card, Nat.card_eq_fintype_card,
    ← Fintype.card_congr (Multiplicative.toAdd : Multiplicative (L ⧸ H) ≃ L ⧸ H),
    ← Module.finrank_pi (R := ℂ) (ι := Multiplicative (L ⧸ H))]
  exact hli.fintype_card_le_finrank

variable {K L M : Type*} [AddCommGroup K] [TopologicalSpace K]
  [AddCommGroup L] [TopologicalSpace L] [AddCommGroup M] [TopologicalSpace M]

/-- Composition of two continuous homomorphisms with finite-index ranges has finite-index range. -/
theorem finiteIndex_comp (φ₁ : L →ₜ+ M) (φ₂ : K →ₜ+ L)
    [φ₁.toAddMonoidHom.range.FiniteIndex] [φ₂.toAddMonoidHom.range.FiniteIndex] :
    (φ₁.comp φ₂).toAddMonoidHom.range.FiniteIndex := by
  have hsup : (φ₂.toAddMonoidHom.range ⊔ φ₁.toAddMonoidHom.ker).FiniteIndex :=
    AddSubgroup.finiteIndex_of_le le_sup_left
  refine ⟨?_⟩
  rw [show (φ₁.comp φ₂).toAddMonoidHom.range = φ₂.toAddMonoidHom.range.map φ₁.toAddMonoidHom by
    ext z; simp [AddSubgroup.mem_map], AddSubgroup.index_map]
  exact mul_ne_zero hsup.index_ne_zero φ₁.toAddMonoidHom.range.index_ne_zero

/-- The range index of a composition of finite-index continuous homomorphisms is at most the
product of the two range indices. -/
theorem index_comp_le_mul (φ₁ : L →ₜ+ M) (φ₂ : K →ₜ+ L)
    [φ₂.toAddMonoidHom.range.FiniteIndex] :
    (φ₁.comp φ₂).toAddMonoidHom.range.index ≤
      φ₁.toAddMonoidHom.range.index * φ₂.toAddMonoidHom.range.index := by
  rw [show (φ₁.comp φ₂).toAddMonoidHom.range = φ₂.toAddMonoidHom.range.map φ₁.toAddMonoidHom by
    ext z; simp [AddSubgroup.mem_map], AddSubgroup.index_map, mul_comm]
  exact Nat.mul_le_mul_left _ (AddSubgroup.index_antitone le_sup_left)

private lemma fiber_compChar_injects_into_quotient_hom (φ : K →ₜ+ L)
    (ψ : PontryaginDual (Multiplicative K)) (χ₀ : PontryaginDual (Multiplicative L))
    (hχ₀ : compChar φ.toAddMonoidHom φ.continuous χ₀ = ψ) :
    ∃ ι : {χ : PontryaginDual (Multiplicative L) |
        compChar φ.toAddMonoidHom φ.continuous χ = ψ} →
      (Multiplicative (L ⧸ φ.toAddMonoidHom.range) →* ℂ), Function.Injective ι := by
  let H : AddSubgroup L := φ.toAddMonoidHom.range
  let toAddHom : PontryaginDual (Multiplicative L) → (L →+ Additive Circle) := fun η ↦
    { toFun := fun y ↦ Additive.ofMul (η (Multiplicative.ofAdd y))
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [ofAdd_add, map_mul] }
  let coeCircle : Circle →* ℂ :=
    { toFun := fun z ↦ (z : ℂ), map_one' := Circle.coe_one, map_mul' := Circle.coe_mul }
  let liftChar : ∀ χ : PontryaginDual (Multiplicative L),
      compChar φ.toAddMonoidHom φ.continuous χ = ψ → (Multiplicative (L ⧸ H) →* ℂ) := fun χ hχ ↦
    coeCircle.comp (QuotientAddGroup.lift H (toAddHom (χ * χ₀⁻¹)) (by
      rintro _ ⟨x, rfl⟩
      change Additive.ofMul (χ (Multiplicative.ofAdd (φ.toAddMonoidHom x)) *
        (χ₀ (Multiplicative.ofAdd (φ.toAddMonoidHom x)))⁻¹) = Additive.ofMul 1
      rw [← compChar_apply φ.toAddMonoidHom φ.continuous χ x,
        ← compChar_apply φ.toAddMonoidHom φ.continuous χ₀ x, hχ, hχ₀,
        mul_inv_cancel])).toMultiplicative
  refine ⟨fun ⟨χ, hχ⟩ ↦ liftChar χ hχ, fun ⟨χ₁, hχ₁⟩ ⟨χ₂, hχ₂⟩ heq ↦ ?_⟩
  dsimp only at heq; apply Subtype.ext; apply PontryaginDual.ext; intro g
  have hval : (((χ₁ * χ₀⁻¹) g : Circle) : ℂ) = (((χ₂ * χ₀⁻¹) g : Circle) : ℂ) :=
    congrArg (fun f : Multiplicative (L ⧸ H) →* ℂ ↦
      f (Multiplicative.ofAdd (QuotientAddGroup.mk (s := H) (Multiplicative.toAdd g)))) heq
  exact mul_right_cancel (show χ₁ g * (χ₀ g)⁻¹ = χ₂ g * (χ₀ g)⁻¹ from Subtype.ext hval)

/-- Every fiber of character pullback `compChar` along a finite-index homomorphism is finite. -/
theorem finite_fiber_compChar_of_finiteIndex (φ : K →ₜ+ L)
    [φ.toAddMonoidHom.range.FiniteIndex] (ψ : PontryaginDual (Multiplicative K)) :
    {χ : PontryaginDual (Multiplicative L) |
      compChar φ.toAddMonoidHom φ.continuous χ = ψ}.Finite := by
  by_cases hne : {χ | compChar φ.toAddMonoidHom φ.continuous χ = ψ}.Nonempty
  · rcases hne with ⟨χ₀, hχ₀⟩
    obtain ⟨ι, hι⟩ := fiber_compChar_injects_into_quotient_hom φ ψ χ₀ hχ₀
    have _ := (finite_and_card_monoidHom_quotient_le φ.toAddMonoidHom.range).1
    exact Set.finite_coe_iff.mp (Finite.of_injective ι hι)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

/-- Every fiber of character pullback `compChar` along a finite-index homomorphism has cardinality
at most the range index. -/
theorem ncard_fiber_compChar_le_index (φ : K →ₜ+ L)
    [φ.toAddMonoidHom.range.FiniteIndex] (ψ : PontryaginDual (Multiplicative K)) :
    {χ : PontryaginDual (Multiplicative L) |
      compChar φ.toAddMonoidHom φ.continuous χ = ψ}.ncard ≤ φ.toAddMonoidHom.range.index := by
  by_cases hne : {χ | compChar φ.toAddMonoidHom φ.continuous χ = ψ}.Nonempty
  · rcases hne with ⟨χ₀, hχ₀⟩
    obtain ⟨ι, hι⟩ := fiber_compChar_injects_into_quotient_hom φ ψ χ₀ hχ₀
    obtain ⟨hfin, hcard⟩ := finite_and_card_monoidHom_quotient_le φ.toAddMonoidHom.range
    have _ := hfin; rw [← Nat.card_coe_set_eq]
    exact (Nat.card_le_card_of_injective ι hι).trans hcard
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; exact Nat.zero_le _

private lemma sum_compChar_le_index_mul_tsum (φ : K →ₜ+ L)
    [φ.toAddMonoidHom.range.FiniteIndex] {a : PontryaginDual (Multiplicative K) → ℝ}
    (ha_nonneg : ∀ ψ, 0 ≤ a ψ) (ha_sum : Summable a)
    (s : Finset (PontryaginDual (Multiplicative L))) :
    (∑ χ ∈ s, a (compChar φ.toAddMonoidHom φ.continuous χ)) ≤
      (φ.toAddMonoidHom.range.index : ℝ) * ∑' ψ, a ψ := by
  classical
  let f := compChar φ.toAddMonoidHom φ.continuous
  calc ∑ χ ∈ s, a (f χ)
      = ∑ ψ ∈ s.image f, ((s.filter fun χ ↦ f χ = ψ).card : ℝ) * a ψ := by
        rw [← Finset.sum_fiberwise_of_maps_to (fun _ hx ↦ Finset.mem_image_of_mem f hx)]
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        rw [Finset.sum_congr rfl fun _ hχ ↦ by rw [(Finset.mem_filter.mp hχ).2],
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ (φ.toAddMonoidHom.range.index : ℝ) * ∑ ψ ∈ s.image f, a ψ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ψ _ ↦ mul_le_mul_of_nonneg_right ?_ (ha_nonneg ψ)
        have hsub : ((s.filter fun χ ↦ f χ = ψ : Finset _) : Set _) ⊆ {χ | f χ = ψ} :=
          fun _ hχ ↦ (Finset.mem_filter.mp hχ).2
        have hle : (s.filter fun χ ↦ f χ = ψ).card ≤ φ.toAddMonoidHom.range.index := by
          rw [← Set.ncard_coe_finset]
          exact (Set.ncard_le_ncard hsub
            (finite_fiber_compChar_of_finiteIndex φ ψ)).trans (ncard_fiber_compChar_le_index φ ψ)
        exact_mod_cast hle
    _ ≤ (φ.toAddMonoidHom.range.index : ℝ) * ∑' ψ, a ψ :=
        mul_le_mul_of_nonneg_left (ha_sum.sum_le_tsum _ fun _ _ ↦ ha_nonneg _) (Nat.cast_nonneg _)

/-- Summability of a nonnegative real family pulled back along `compChar`. -/
theorem summable_compChar_of_finiteIndex (φ : K →ₜ+ L)
    [φ.toAddMonoidHom.range.FiniteIndex] {a : PontryaginDual (Multiplicative K) → ℝ}
    (ha_nonneg : ∀ ψ, 0 ≤ a ψ) (ha_sum : Summable a) :
    Summable fun χ : PontryaginDual (Multiplicative L) ↦
      a (compChar φ.toAddMonoidHom φ.continuous χ) :=
  summable_of_sum_le (fun _ ↦ ha_nonneg _) (sum_compChar_le_index_mul_tsum φ ha_nonneg ha_sum)

/-- Pulling back a nonnegative summable real family on the dual group along a finite-index
homomorphism increases its `tsum` by at most the range index. -/
theorem tsum_compChar_le_index_mul (φ : K →ₜ+ L)
    [φ.toAddMonoidHom.range.FiniteIndex] {a : PontryaginDual (Multiplicative K) → ℝ}
    (ha_nonneg : ∀ ψ, 0 ≤ a ψ) (ha_sum : Summable a) :
    (∑' χ : PontryaginDual (Multiplicative L), a (compChar φ.toAddMonoidHom φ.continuous χ)) ≤
      (φ.toAddMonoidHom.range.index : ℝ) * ∑' ψ, a ψ :=
  Real.tsum_le_of_sum_le (fun _ ↦ ha_nonneg _) (sum_compChar_le_index_mul_tsum φ ha_nonneg ha_sum)

end FiniteIndexCompAndDual

/-! ### 2. Compact Bogolyubov theorem -/

section CompactBogolyubov

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

private lemma haarFourierCoeff_ofReal_one (f : K → ℝ) :
    haarFourierCoeff (fun x ↦ (f x : ℂ)) (1 : PontryaginDual (Multiplicative K)) =
      ((∫ x, f x ∂(addHaarProb K) : ℝ) : ℂ) := by
  rw [haarFourierCoeff_def]
  simp only [PontryaginDual.one_apply, Circle.coe_one, star_one, mul_one]; exact integral_ofReal

private lemma norm_haarFourierCoeff_le_one_of_Icc {f : K → ℝ}
    (hf : MemLp (fun x ↦ (f x : ℂ)) 2 (addHaarProb K))
    (hf_Icc : ∀ᵐ x ∂(addHaarProb K), f x ∈ Set.Icc (0 : ℝ) 1)
    (γ : PontryaginDual (Multiplicative K)) : ‖haarFourierCoeff (fun x ↦ (f x : ℂ)) γ‖ ≤ 1 :=
  (norm_haarFourierCoeff_le_integral_norm _ γ).trans <|
    (integral_mono_ae (hf.integrable one_le_two).norm (integrable_const 1) (hf_Icc.mono fun _ hy ↦
      by simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy.1]; exact hy.2)).trans
      (by simp)

private lemma circle_re_eq_one_sub_half_norm_sq (z : Circle) :
    ((z : ℂ)).re = 1 - ‖(z : ℂ) - 1‖ ^ 2 / 2 := by
  have hz_sq : ((z : ℂ)).re ^ 2 + ((z : ℂ)).im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, Circle.norm_coe, one_pow]
  have hdiff_sq : ‖(z : ℂ) - 1‖ ^ 2 = (((z : ℂ)).re - 1) ^ 2 + ((z : ℂ)).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  linarith

/-- **Compact Bogolyubov theorem (functional form)**: for measurable `f : K → [0, 1]` with
`∫ f ≥ δ > 0`, `Function.support ((f ∗ f(-·)) ∗ (f ∗ f(-·)))` contains a
Bohr-`(⌊2 / δ ^ 2⌋₊, √2)` set. -/
theorem containsBohrSetOfRank_fourfold_haarRealConv {f : K → ℝ}
    (hf_meas : AEStronglyMeasurable f (addHaarProb K))
    (hf_Icc : ∀ᵐ x ∂(addHaarProb K), f x ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) (hmean : δ ≤ ∫ x, f x ∂(addHaarProb K)) :
    ContainsBohrSetOfRank ⌊2 / δ ^ 2⌋₊ (Real.sqrt 2)
      (Function.support
        (haarRealConv (haarRealConv f (fun x ↦ f (-x))) (haarRealConv f (fun x ↦ f (-x))))) := by
  classical
  set α : ℝ := ∫ x, f x ∂(addHaarProb K)
  have hα_pos : 0 < α := lt_of_lt_of_le hδ hmean
  have hf_memLp := memLp_of_bounded hf_Icc hf_meas 2; have hf_int := hf_memLp.integrable one_le_two
  have hα_le_one : α ≤ 1 :=
    (integral_mono_ae hf_int (integrable_const 1) (hf_Icc.mono fun _ hx ↦ hx.2)).trans (by simp)
  let fC : K → ℂ := fun x ↦ (f x : ℂ); let g : K → ℝ := fun x ↦ f (-x)
  let gC : K → ℂ := fun x ↦ (g x : ℂ)
  have hfC_memLp : MemLp fC 2 (addHaarProb K) := Complex.ofRealCLM.comp_memLp' hf_memLp
  have hgC_memLp : MemLp gC 2 (addHaarProb K) := Complex.ofRealCLM.comp_memLp'
    (hf_memLp.comp_measurePreserving (Measure.measurePreserving_neg (addHaarProb K)))
  have hL2_le_α : (∫ x, ‖fC x‖ ^ 2 ∂(addHaarProb K)) ≤ α :=
    integral_mono_ae (hfC_memLp.integrable_norm_pow (by norm_num)) hf_int <|
      hf_Icc.mono fun _ hx ↦ by
        simp only [fC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
        nlinarith [hx.1, hx.2]
  set θ : ℝ := α * Real.sqrt (α / 2)
  have hθ_pos : 0 < θ := mul_pos hα_pos (Real.sqrt_pos.mpr (half_pos hα_pos))
  have hθ_sq : θ ^ 2 = α ^ 3 / 2 := by rw [mul_pow, Real.sq_sqrt (half_pos hα_pos).le]; ring
  let Λ := largeSpectrumFinset fC hfC_memLp θ hθ_pos
  have hΛ_card : Λ.card ≤ ⌊2 / δ ^ 2⌋₊ := by
    have h1 := (mul_card_largeSpectrumFinset_le_integral_norm_sq hfC_memLp hθ_pos).trans hL2_le_α
    rw [hθ_sq] at h1
    exact Nat.le_floor <| (show (Λ.card : ℝ) ≤ 2 / α ^ 2 by
      rw [le_div_iff₀ (sq_pos_of_pos hα_pos)]; nlinarith [hα_pos]).trans
      (div_le_div_of_nonneg_left zero_le_two (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hmean 2))
  have h1_mem_Λ : (1 : PontryaginDual (Multiplicative K)) ∈ Λ := by
    rw [mem_largeSpectrumFinset, haarFourierCoeff_ofReal_one, Complex.norm_real,
      Real.norm_eq_abs, show (∫ x, f x ∂(addHaarProb K)) = α from rfl, abs_of_pos hα_pos]
    nlinarith [hα_pos, (Real.sqrt_le_one).mpr (show α / 2 ≤ 1 by linarith)]
  let hC : K → ℂ := haarConv fC gC
  have hhC_memLp := memLp_haarConv hfC_memLp hgC_memLp
  have hcoeff_hC : ∀ γ,
      haarFourierCoeff hC γ = ((‖haarFourierCoeff fC γ‖ ^ 2 : ℝ) : ℂ) := fun γ ↦ by
    have hstar : haarFourierCoeff (fun x ↦ star (fC x)) γ⁻¹ = haarFourierCoeff fC γ⁻¹ :=
      haarFourierCoeff_congr_ae (Eventually.of_forall fun _ ↦ by simp [fC]) γ⁻¹
    rw [haarFourierCoeff_haarConv hfC_memLp hgC_memLp,
      show haarFourierCoeff gC γ = star (haarFourierCoeff fC γ) by
        rw [haarFourierCoeff_neg fC γ, ← hstar, haarFourierCoeff_star, inv_inv],
      RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  refine ⟨Real.sqrt_pos.mpr two_pos, Λ, hΛ_card, fun x hx ↦ ?_⟩
  rw [Function.mem_support]
  have hP_sum : HasSum (fun γ : PontryaginDual (Multiplicative K) ↦
      ‖haarFourierCoeff fC γ‖ ^ 4 * (γ (Multiplicative.ofAdd x) : ℂ).re)
      (haarRealConv (haarRealConv f g) (haarRealConv f g) x) := by
    have hre := Complex.hasSum_re (hasSum_haarConv hhC_memLp hhC_memLp x)
    rwa [show (fun γ ↦ (haarFourierCoeff hC γ * haarFourierCoeff hC γ *
          (γ (Multiplicative.ofAdd x) : ℂ)).re) =
        fun γ ↦ ‖haarFourierCoeff fC γ‖ ^ 4 * (γ (Multiplicative.ofAdd x) : ℂ).re by
          ext γ; rw [hcoeff_hC γ, ← Complex.ofReal_mul, ← pow_add, show 2 + 2 = 4 from rfl,
            Complex.re_ofReal_mul],
      show (haarConv hC hC x).re = haarRealConv (haarRealConv f g) (haarRealConv f g) x by
        rw [show haarConv hC hC x = (haarRealConv (haarRealConv f g) (haarRealConv f g) x : ℂ) by
          rw [ofReal_haarRealConv]; congr 1 <;> ext y <;> exact (ofReal_haarRealConv f g y).symm,
          Complex.ofReal_re]] at hre
  have h4_sum : Summable fun γ : PontryaginDual (Multiplicative K) ↦ ‖haarFourierCoeff fC γ‖ ^ 4 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun γ ↦ by
      have hsq : ‖haarFourierCoeff fC γ‖ ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _)
          (norm_haarFourierCoeff_le_one_of_Icc hfC_memLp hf_Icc γ) 2
      nlinarith [sq_nonneg ‖haarFourierCoeff fC γ‖]) (summable_norm_haarFourierCoeff_sq hfC_memLp)
  let a : PontryaginDual (Multiplicative K) → ℝ :=
    fun γ ↦ ‖haarFourierCoeff fC γ‖ ^ 4 * (γ (Multiplicative.ofAdd x) : ℂ).re
  have hsplit : (∑' γ, a γ) =
      (∑ γ ∈ Λ, a γ) + ∑' γ : ↑(Λ : Set (PontryaginDual (Multiplicative K)))ᶜ, a γ.val :=
    (hP_sum.summable.sum_add_tsum_compl (s := Λ)).symm
  have hmain_ge : α ^ 4 ≤ ∑ γ ∈ Λ, a γ := by
    have h1_val : a 1 = α ^ 4 := by
      simp only [a, fC, haarFourierCoeff_ofReal_one, Complex.norm_real, Real.norm_eq_abs,
        PontryaginDual.one_apply, Circle.coe_one, Complex.one_re, mul_one]
      rw [show (∫ x, f x ∂(addHaarProb K)) = α from rfl, abs_of_pos hα_pos]
    rw [← h1_val]
    refine Finset.single_le_sum (fun γ hγ ↦ mul_nonneg (by positivity) ?_) h1_mem_Λ
    have hsq_lt : ‖(γ (Multiplicative.ofAdd x) : ℂ) - 1‖ ^ 2 < 2 :=
      (pow_lt_pow_left₀ ((mem_bohrSet.mp hx) γ hγ) (norm_nonneg _) two_ne_zero).trans_eq
        (Real.sq_sqrt zero_le_two)
    rw [circle_re_eq_one_sub_half_norm_sq]; linarith
  have htail_ge : -(α ^ 4 / 2) ≤
      ∑' γ : ↑(Λ : Set (PontryaginDual (Multiplicative K)))ᶜ, a γ.val := by
    have h1 : (∑' γ : ↑(Λ : Set (PontryaginDual (Multiplicative K)))ᶜ,
          -(‖haarFourierCoeff fC γ.val‖ ^ 4)) ≤
        ∑' γ : ↑(Λ : Set (PontryaginDual (Multiplicative K)))ᶜ, a γ.val :=
      (h4_sum.subtype _).neg.tsum_le_tsum (fun γ ↦ by
        have hre_ge : -1 ≤ (γ.val (Multiplicative.ofAdd x) : ℂ).re :=
          (abs_le.mp (by simpa [Circle.norm_coe] using
            Complex.abs_re_le_norm (γ.val (Multiplicative.ofAdd x) : ℂ))).1
        nlinarith [pow_nonneg (norm_nonneg (haarFourierCoeff fC γ.val)) 4])
        (hP_sum.summable.subtype _)
    have hsub_le : (∑' γ : ↑(Λ : Set (PontryaginDual (Multiplicative K)))ᶜ,
          ‖haarFourierCoeff fC γ.val‖ ^ 2) ≤ ∑' γ, ‖haarFourierCoeff fC γ‖ ^ 2 := by
      have hsp := (summable_norm_haarFourierCoeff_sq hfC_memLp).sum_add_tsum_compl (s := Λ)
      linarith [Finset.sum_nonneg (s := Λ) fun γ _ ↦ sq_nonneg ‖haarFourierCoeff fC γ‖]
    have h2 : (∑' γ : ↑(Λ : Set (PontryaginDual (Multiplicative K)))ᶜ,
          ‖haarFourierCoeff fC γ.val‖ ^ 4) ≤ α ^ 4 / 2 := calc
      (∑' γ : ↑(Λ : Set (PontryaginDual (Multiplicative K)))ᶜ, ‖haarFourierCoeff fC γ.val‖ ^ 4)
          ≤ ∑' γ : ↑(Λ : Set (PontryaginDual (Multiplicative K)))ᶜ,
              θ ^ 2 * ‖haarFourierCoeff fC γ.val‖ ^ 2 :=
            (h4_sum.subtype _).tsum_le_tsum (fun γ ↦ by
              have hsq := pow_le_pow_left₀ (norm_nonneg _)
                (not_le.mp ((mem_largeSpectrumFinset hfC_memLp hθ_pos).not.mp γ.property)).le 2
              nlinarith [sq_nonneg ‖haarFourierCoeff fC γ.val‖])
              (((summable_norm_haarFourierCoeff_sq hfC_memLp).subtype _).mul_left (θ ^ 2))
      _ = θ ^ 2 * ∑' γ : ↑(Λ : Set (PontryaginDual (Multiplicative K)))ᶜ,
            ‖haarFourierCoeff fC γ.val‖ ^ 2 := tsum_mul_left
      _ ≤ θ ^ 2 * ∫ y, ‖fC y‖ ^ 2 ∂(addHaarProb K) := by
          rw [← tsum_norm_haarFourierCoeff_sq hfC_memLp]
          exact mul_le_mul_of_nonneg_left hsub_le (sq_nonneg _)
      _ ≤ θ ^ 2 * α := mul_le_mul_of_nonneg_left hL2_le_α (sq_nonneg _)
      _ = α ^ 4 / 2 := by rw [hθ_sq]; ring
    rw [tsum_neg] at h1; linarith
  exact ne_of_gt (by rw [← hP_sum.tsum_eq, hsplit]; linarith [pow_pos hα_pos 4])

/-- **Compact Bogolyubov theorem (set form)**: for measurable `A ⊆ K` with Haar probability at
least `δ > 0`, `A - A + A - A` contains a Bohr-`(⌊2 / δ ^ 2⌋₊, √2)` set. -/
theorem containsBohrSetOfRank_fourfold_diff {A : Set K} (hA : MeasurableSet A)
    {δ : ℝ} (hδ : 0 < δ) (hA_meas : δ ≤ (addHaarProb K).real A) :
    ContainsBohrSetOfRank ⌊2 / δ ^ 2⌋₊ (Real.sqrt 2) (A - A + A - A) := by
  let f : K → ℝ := A.indicator (1 : K → ℝ)
  have hf_Icc : ∀ᵐ x ∂(addHaarProb K), f x ∈ Set.Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A <;> simp [f, hx]
  have hf_mean : δ ≤ ∫ x, f x ∂(addHaarProb K) := by
    rw [show ∫ x, f x ∂(addHaarProb K) = (addHaarProb K).real A from integral_indicator_one hA]
    exact hA_meas
  refine (containsBohrSetOfRank_fourfold_haarRealConv
    (aestronglyMeasurable_const.indicator hA) hf_Icc hδ hf_mean).mono
    le_rfl (Real.sqrt_pos.mpr two_pos) le_rfl fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  have hf_zero : ∀ y ∉ A, f y = 0 := fun _ hy ↦ Set.indicator_of_notMem hy _
  have hneg_zero : ∀ y ∉ -A, f (-y) = 0 := fun _ hy ↦
    Set.indicator_of_notMem (by simpa [Set.mem_neg] using hy) _
  have hdiff_zero : ∀ u ∉ A - A, haarRealConv f (fun y ↦ f (-y)) u = 0 := fun _ hu ↦ by
    by_contra hne
    exact hu (by
      simpa [← sub_eq_add_neg] using mem_add_of_haarRealConv_ne_zero hf_zero hneg_zero hne)
  simpa only [sub_eq_add_neg, add_assoc] using
    mem_add_of_haarRealConv_ne_zero hdiff_zero hdiff_zero hx

end CompactBogolyubov

/-! ### 3. Compact Bohr-set image theorem -/

section CompactBohrImage

/-- Explicit rank bound `⌊2 * (m * bohrCoverBound k (η / 4)) ^ 2⌋₊` for the Bohr set inside the
image of a Bohr-`(k, η)` set under a continuous homomorphism of range index at most `m`. -/
def bohrImageRankBound (k : ℕ) (η : ℝ) (m : ℕ) : ℕ :=
  ⌊2 * ((m : ℝ) * (bohrCoverBound k (η / 4) : ℝ)) ^ 2⌋₊

/-- Definitional unfolding of `TopologicalAddGroup.bohrImageRankBound`. -/
theorem bohrImageRankBound_def (k : ℕ) (η : ℝ) (m : ℕ) :
    bohrImageRankBound k η m = ⌊2 * ((m : ℝ) * (bohrCoverBound k (η / 4) : ℝ)) ^ 2⌋₊ := by
  rw [bohrImageRankBound]

variable {K L : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [CompactSpace K] [AddCommGroup L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [CompactSpace L] [T2Space L] [MeasurableSpace L] [BorelSpace L]

/-- **Compact Bohr-set image theorem**: the image of a Bohr-`(k, η)` set under a continuous
homomorphism `φ : K →ₜ+ L` of range index `≤ m` contains a
Bohr-`(bohrImageRankBound k η m, √2)` set. -/
theorem containsBohrSetOfRank_image_of_finiteIndex (φ : K →ₜ+ L)
    [φ.toAddMonoidHom.range.FiniteIndex] {k m : ℕ} {η : ℝ} {B : Set K}
    (hm : φ.toAddMonoidHom.range.index ≤ m) (hB : IsBohrSetOfRank k η B) :
    ContainsBohrSetOfRank (bohrImageRankBound k η m) (Real.sqrt 2) (φ '' B) := by
  rcases hB with ⟨hη, Λ, hcard, rfl⟩; let A : Set K := bohrSet Λ (η / 4)
  obtain ⟨F, hF_card, hF_cover⟩ :=
    exists_finset_translates_cover_bohrSet Λ hcard (div_pos hη (by norm_num : (0 : ℝ) < 4))
  have hφA_open := isOpenMap_of_finiteIndex φ A (isOpen_bohrSet Λ (η / 4))
  have hrange_sub : (φ.toAddMonoidHom.range : Set L) ⊆
      ⋃ t ∈ F, (fun y : L ↦ -(φ t) + y) ⁻¹' (φ '' A) := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ ⋃ t ∈ F, (fun z : K ↦ t + z) '' A := hF_cover ▸ Set.mem_univ x
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage] at hx ⊢
    rcases hx with ⟨t, ht, a, ha, rfl⟩
    exact ⟨t, ht, a, ha, by change φ a = -φ t + φ (t + a); rw [map_add, neg_add_cancel_left]⟩
  have hmeas_le : addHaarProb L (φ.toAddMonoidHom.range : Set L) ≤
      (F.card : ℝ≥0∞) * addHaarProb L (φ '' A) := by
    refine (measure_mono hrange_sub).trans ((measure_biUnion_finset_le F _).trans_eq ?_)
    rw [Finset.sum_congr rfl fun _ _ ↦ measure_preimage_add _ _ _, Finset.sum_const, nsmul_eq_mul]
  have hF_pos : 0 < F.card := by
    have h0 : (0 : K) ∈ ⋃ t ∈ F, (fun z : K ↦ t + z) '' A := hF_cover ▸ Set.mem_univ 0
    simp only [Set.mem_iUnion] at h0; rcases h0 with ⟨t, ht, _⟩; exact Finset.card_pos.mpr ⟨t, ht⟩
  have hM_pos : (0 : ℝ) < (bohrCoverBound k (η / 4) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hF_pos hF_card)
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le φ.toAddMonoidHom.range.index_pos hm)
  have hreal_le : (φ.toAddMonoidHom.range.index : ℝ)⁻¹ ≤
      (F.card : ℝ) * (addHaarProb L).real (φ '' A) := by
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (measure_ne_top _ _)) hmeas_le
    rwa [addHaarProb_range_eq_inv_index φ, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_mul, ENNReal.toReal_natCast] at htoReal
  set δ : ℝ := 1 / ((m : ℝ) * (bohrCoverBound k (η / 4) : ℝ))
  have hδ_le : δ ≤ (addHaarProb L).real (φ '' A) := by
    rw [show δ = (m : ℝ)⁻¹ / (bohrCoverBound k (η / 4) : ℝ) by
      simp only [δ]; field_simp [hm_pos.ne', hM_pos.ne']]
    exact (div_le_iff₀' hM_pos).mpr <|
      ((inv_anti₀ (Nat.cast_pos.mpr φ.toAddMonoidHom.range.index_pos) (Nat.cast_le.mpr hm)).trans
        hreal_le).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hF_card) measureReal_nonneg)
  have hfour := containsBohrSetOfRank_fourfold_diff hφA_open.measurableSet
    (one_div_pos.mpr (mul_pos hm_pos hM_pos)) hδ_le
  rw [show ⌊2 / δ ^ 2⌋₊ = bohrImageRankBound k η m by
    rw [bohrImageRankBound_def]; congr 1; simp only [δ]; field_simp [hm_pos.ne', hM_pos.ne']]
    at hfour
  refine hfour.mono le_rfl (Real.sqrt_pos.mpr two_pos) le_rfl ?_
  rintro _ ⟨_, ⟨_, ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, rfl⟩, _, ⟨a₃, ha₃, rfl⟩, rfl⟩,
      _, ⟨a₄, ha₄, rfl⟩, rfl⟩
  exact ⟨a₁ - a₂ + a₃ - a₄, bohrSet_fourfold_subset Λ η
    (Set.sub_mem_sub (Set.add_mem_add (Set.sub_mem_sub ha₁ ha₂) ha₃) ha₄),
    by simp [map_add, map_sub]⟩

/-- Corollary of `containsBohrSetOfRank_image_of_finiteIndex` for sets containing a Bohr set. -/
theorem ContainsBohrSetOfRank.image_of_finiteIndex {k m : ℕ} {η : ℝ} {S : Set K}
    (hS : ContainsBohrSetOfRank k η S) (φ : K →ₜ+ L) [φ.toAddMonoidHom.range.FiniteIndex]
    (hm : φ.toAddMonoidHom.range.index ≤ m) :
    ContainsBohrSetOfRank (bohrImageRankBound k η m) (Real.sqrt 2) (φ '' S) :=
  let ⟨_, hB, hBS⟩ := containsBohrSetOfRank_iff_exists_subset.mp hS
  (containsBohrSetOfRank_image_of_finiteIndex φ hm hB).mono le_rfl
    (Real.sqrt_pos.mpr two_pos) le_rfl (Set.image_mono hBS)

end CompactBohrImage

/-! ### 4. Compact triple sumset Bohr theorem -/

section CompactTripleSumset

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

private lemma integral_haarRealConv_eq_mul {f g : K → ℝ}
    (hf : MemLp f 2 (addHaarProb K)) (hg : MemLp g 2 (addHaarProb K)) :
    (∫ x, haarRealConv f g x ∂(addHaarProb K)) =
      (∫ x, f x ∂(addHaarProb K)) * (∫ x, g x ∂(addHaarProb K)) := by
  have h1 := haarFourierCoeff_haarConv
    (show MemLp (fun y ↦ (f y : ℂ)) 2 (addHaarProb K) from Complex.ofRealCLM.comp_memLp' hf)
    (show MemLp (fun y ↦ (g y : ℂ)) 2 (addHaarProb K) from Complex.ofRealCLM.comp_memLp' hg) 1
  rw [show haarConv (fun y ↦ (f y : ℂ)) (fun y ↦ (g y : ℂ)) = fun x ↦ (haarRealConv f g x : ℂ)
    from funext fun x ↦ (ofReal_haarRealConv f g x).symm,
    haarFourierCoeff_ofReal_one, haarFourierCoeff_ofReal_one, haarFourierCoeff_ofReal_one,
    ← Complex.ofReal_mul] at h1
  exact Complex.ofReal_injective h1

private lemma integrable_and_integral_finset_sum_real {ι : Type*} (s : Finset ι)
    (F : ι → K → ℝ) (hF : ∀ i ∈ s, Integrable (F i) (addHaarProb K)) :
    Integrable (fun x ↦ ∑ i ∈ s, F i x) (addHaarProb K) ∧
      (∫ x, (∑ i ∈ s, F i x) ∂(addHaarProb K)) = ∑ i ∈ s, ∫ x, F i x ∂(addHaarProb K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hFa := hF a (Finset.mem_insert_self a s)
    obtain ⟨hFs_int, hFs_eq⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    exact ⟨by simp only [Finset.sum_insert ha]; exact hFa.add hFs_int,
      by simp only [Finset.sum_insert ha]; rw [integral_add hFa hFs_int, hFs_eq]⟩

private lemma tsum_norm_haarFourierCoeff_mul_le_one {f g : K → ℝ}
    (hf_meas : AEStronglyMeasurable f (addHaarProb K))
    (hf_Icc : ∀ᵐ x ∂(addHaarProb K), f x ∈ Set.Icc (0 : ℝ) 1)
    (hg_meas : AEStronglyMeasurable g (addHaarProb K))
    (hg_Icc : ∀ᵐ x ∂(addHaarProb K), g x ∈ Set.Icc (0 : ℝ) 1) :
    (∑' γ : PontryaginDual (Multiplicative K),
        ‖haarFourierCoeff (fun x ↦ (f x : ℂ)) γ‖ *
          ‖haarFourierCoeff (fun x ↦ (g x : ℂ)) γ‖) ≤ 1 := by
  let fC : K → ℂ := fun x ↦ (f x : ℂ); let gC : K → ℂ := fun x ↦ (g x : ℂ)
  have hfC : MemLp fC 2 (addHaarProb K) :=
    Complex.ofRealCLM.comp_memLp' (memLp_of_bounded hf_Icc hf_meas 2)
  have hgC : MemLp gC 2 (addHaarProb K) :=
    Complex.ofRealCLM.comp_memLp' (memLp_of_bounded hg_Icc hg_meas 2)
  have hL2 : ∀ {u : K → ℝ} (huC : MemLp (fun x ↦ (u x : ℂ)) 2 (addHaarProb K)),
      (∀ᵐ x ∂(addHaarProb K), u x ∈ Set.Icc (0 : ℝ) 1) →
      (∫ x, ‖(u x : ℂ)‖ ^ 2 ∂(addHaarProb K)) ≤ 1 := fun huC huIcc ↦
    (integral_mono_ae (huC.integrable_norm_pow (by norm_num)) (integrable_const 1)
      (huIcc.mono fun _ hx ↦ by
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
        nlinarith [hx.1, hx.2])).trans (by simp)
  calc ∑' γ : PontryaginDual (Multiplicative K), ‖haarFourierCoeff fC γ‖ * ‖haarFourierCoeff gC γ‖
      ≤ ∑' γ, (‖haarFourierCoeff fC γ‖ ^ 2 + ‖haarFourierCoeff gC γ‖ ^ 2) / 2 :=
        (summable_norm_haarFourierCoeff_mul hfC hgC).tsum_le_tsum
          (fun γ ↦ by linarith [two_mul_le_add_sq ‖haarFourierCoeff fC γ‖ ‖haarFourierCoeff gC γ‖])
          (((summable_norm_haarFourierCoeff_sq hfC).add
            (summable_norm_haarFourierCoeff_sq hgC)).div_const 2)
    _ = ((∫ x, ‖fC x‖ ^ 2 ∂(addHaarProb K)) + (∫ x, ‖gC x‖ ^ 2 ∂(addHaarProb K))) / 2 := by
        rw [tsum_div_const, (summable_norm_haarFourierCoeff_sq hfC).tsum_add
          (summable_norm_haarFourierCoeff_sq hgC),
          tsum_norm_haarFourierCoeff_sq hfC, tsum_norm_haarFourierCoeff_sq hgC]
    _ ≤ 1 := by linarith [hL2 hfC hf_Icc, hL2 hgC hg_Icc]

/-- **Compact triple sumset Bohr theorem**: given `[0, 1]`-valued `f, g` with means `≥ δ₁, δ₂ > 0`
and `h : Fin r → K → [0, 1]` with `∑ i, h i ≥ 1` a.e., some `i : Fin r` has
`Function.support ((f ∗ g) ∗ h i)` containing a
Bohr-`(⌊16 * r ^ 2 / (δ₁ * δ₂) ^ 2⌋₊, δ₁ * δ₂ / (2 * r))` set. -/
theorem exists_containsBohrSetOfRank_haarRealConv_threefold {r : ℕ} (hr : 0 < r)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) {f g : K → ℝ}
    (hf_meas : AEStronglyMeasurable f (addHaarProb K))
    (hf_Icc : ∀ᵐ x ∂(addHaarProb K), f x ∈ Set.Icc (0 : ℝ) 1)
    (hf_mean : δ₁ ≤ ∫ x, f x ∂(addHaarProb K))
    (hg_meas : AEStronglyMeasurable g (addHaarProb K))
    (hg_Icc : ∀ᵐ x ∂(addHaarProb K), g x ∈ Set.Icc (0 : ℝ) 1)
    (hg_mean : δ₂ ≤ ∫ x, g x ∂(addHaarProb K)) {h : Fin r → K → ℝ}
    (hh_meas : ∀ i, AEStronglyMeasurable (h i) (addHaarProb K))
    (hh_Icc : ∀ i, ∀ᵐ x ∂(addHaarProb K), h i x ∈ Set.Icc (0 : ℝ) 1)
    (hh_sum : ∀ᵐ x ∂(addHaarProb K), (1 : ℝ) ≤ ∑ i, h i x) :
    ∃ i : Fin r, ContainsBohrSetOfRank
      ⌊16 * (r : ℝ) ^ 2 / (δ₁ * δ₂) ^ 2⌋₊ (δ₁ * δ₂ / (2 * (r : ℝ)))
      (Function.support (haarRealConv (haarRealConv f g) (h i))) := by
  have hf_memLp := memLp_of_bounded hf_Icc hf_meas 2
  have hg_memLp := memLp_of_bounded hg_Icc hg_meas 2
  have hfg_memLp := memLp_haarRealConv hf_memLp hg_memLp
  have hfg_int := hfg_memLp.integrable one_le_two
  have hfg_nonneg := haarRealConv_nonneg (hf_Icc.mono fun _ hx ↦ hx.1) (hg_Icc.mono fun _ hx ↦ hx.1)
  have hterm_int : ∀ i : Fin r,
      Integrable (fun y ↦ haarRealConv f g y * h i (0 - y)) (addHaarProb K) := fun i ↦
    hfg_int.norm.mono' (hfg_memLp.aestronglyMeasurable.mul
      ((memLp_of_bounded (hh_Icc i) (hh_meas i) 2).comp_measurePreserving
        (measurePreserving_sub_left_addHaarProb K 0)).aestronglyMeasurable) <|
      ((measurePreserving_sub_left_addHaarProb K 0).quasiMeasurePreserving.ae
        (p := fun z ↦ h i z ∈ Set.Icc (0 : ℝ) 1) (hh_Icc i)).mono fun y hy ↦ by
        rw [norm_mul, Real.norm_eq_abs (h i (0 - y)), abs_of_nonneg hy.1]
        exact mul_le_of_le_one_right (norm_nonneg _) hy.2
  have hsum_zero_ge : δ₁ * δ₂ ≤ ∑ i : Fin r, haarRealConv (haarRealConv f g) (h i) 0 := by
    have hsum_neg := (measurePreserving_sub_left_addHaarProb K 0).quasiMeasurePreserving.ae
      (p := fun z ↦ (1 : ℝ) ≤ ∑ i : Fin r, h i z) hh_sum
    obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_finset_sum_real Finset.univ
      (fun i y ↦ haarRealConv f g y * h i (0 - y)) (fun i _ ↦ hterm_int i)
    calc δ₁ * δ₂
        ≤ ∫ y, haarRealConv f g y ∂(addHaarProb K) := by
          rw [integral_haarRealConv_eq_mul hf_memLp hg_memLp]
          exact mul_le_mul hf_mean hg_mean hδ₂.le (hδ₁.le.trans hf_mean)
      _ ≤ ∫ y, ∑ i : Fin r, haarRealConv f g y * h i (0 - y) ∂(addHaarProb K) :=
          integral_mono_ae hfg_int hsum_int <| hsum_neg.mono fun y hy ↦ by
            dsimp only; rw [← Finset.mul_sum]; exact le_mul_of_one_le_right (hfg_nonneg y) hy
      _ = ∑ i : Fin r, haarRealConv (haarRealConv f g) (h i) 0 :=
          hsum_eq.trans (Finset.sum_congr rfl fun _ _ ↦ (haarRealConv_def _ _ _).symm)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  set ε : ℝ := δ₁ * δ₂ / (r : ℝ); have hε_pos : 0 < ε := div_pos (mul_pos hδ₁ hδ₂) hr_pos
  have hexists_i : ∃ i : Fin r, ε ≤ haarRealConv (haarRealConv f g) (h i) 0 := by
    by_contra hc; push Not at hc
    have hlt := Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩) fun i _ ↦ hc i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hr_pos.ne'] at hlt; linarith
  rcases hexists_i with ⟨i, hi_zero⟩; refine ⟨i, ?_⟩
  let fC : K → ℂ := fun x ↦ (f x : ℂ); let gC : K → ℂ := fun x ↦ (g x : ℂ)
  let hC : K → ℂ := fun x ↦ (h i x : ℂ)
  have hfC : MemLp fC 2 (addHaarProb K) := Complex.ofRealCLM.comp_memLp' hf_memLp
  have hgC : MemLp gC 2 (addHaarProb K) := Complex.ofRealCLM.comp_memLp' hg_memLp
  have hhC : MemLp hC 2 (addHaarProb K) :=
    Complex.ofRealCLM.comp_memLp' (memLp_of_bounded (hh_Icc i) (hh_meas i) 2)
  have hθ_pos : 0 < ε / 4 := div_pos hε_pos (by norm_num)
  let Λ := largeSpectrumFinset hC hhC (ε / 4) hθ_pos
  have hΛ_card : Λ.card ≤ ⌊16 * (r : ℝ) ^ 2 / (δ₁ * δ₂) ^ 2⌋₊ := by
    have hcard := card_largeSpectrumFinset_le_natFloor hhC hθ_pos <| (hh_Icc i).mono fun _ hx ↦ by
      simp only [hC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2
    rwa [show 1 / (ε / 4) ^ 2 = 16 * (r : ℝ) ^ 2 / (δ₁ * δ₂) ^ 2 by
      simp only [ε]; field_simp [hr_pos.ne', hδ₁.ne', hδ₂.ne']; norm_num] at hcard
  have hη_eq : ε / 2 = δ₁ * δ₂ / (2 * (r : ℝ)) := by simp only [ε]; field_simp [hr_pos.ne']
  refine ⟨by rw [← hη_eq]; exact half_pos hε_pos, Λ, hΛ_card, fun x hx ↦ ?_⟩
  rw [Function.mem_support]
  have hsum_at : ∀ z : K, HasSum (fun γ : PontryaginDual (Multiplicative K) ↦
      haarFourierCoeff fC γ * haarFourierCoeff gC γ * haarFourierCoeff hC γ *
        (γ (Multiplicative.ofAdd z) : ℂ))
      (haarRealConv (haarRealConv f g) (h i) z : ℂ) := fun z ↦ by
    have hs := hasSum_haarConv (memLp_haarConv hfC hgC) hhC z
    rwa [show (fun γ ↦ haarFourierCoeff (haarConv fC gC) γ * haarFourierCoeff hC γ *
          (γ (Multiplicative.ofAdd z) : ℂ)) = fun γ ↦ haarFourierCoeff fC γ *
            haarFourierCoeff gC γ * haarFourierCoeff hC γ * (γ (Multiplicative.ofAdd z) : ℂ) by
          ext γ; rw [haarFourierCoeff_haarConv hfC hgC],
      show haarConv (haarConv fC gC) hC z = (haarRealConv (haarRealConv f g) (h i) z : ℂ) by
        rw [ofReal_haarRealConv]; congr 1; ext y; exact (ofReal_haarRealConv f g y).symm] at hs
  have hsum_diff : HasSum (fun γ : PontryaginDual (Multiplicative K) ↦
      haarFourierCoeff fC γ * haarFourierCoeff gC γ * haarFourierCoeff hC γ *
        ((γ (Multiplicative.ofAdd x) : ℂ) - 1))
      (((haarRealConv (haarRealConv f g) (h i) x : ℝ) : ℂ) -
        ((haarRealConv (haarRealConv f g) (h i) 0 : ℝ) : ℂ)) :=
    ((hsum_at x).sub (hsum_at 0)).congr_fun fun _ ↦ by
      simp only [ofAdd_zero, map_one, Circle.coe_one, mul_one]; ring
  have hpt_le : ∀ γ : PontryaginDual (Multiplicative K),
      ‖haarFourierCoeff fC γ * haarFourierCoeff gC γ * haarFourierCoeff hC γ *
        ((γ (Multiplicative.ofAdd x) : ℂ) - 1)‖ ≤
      (ε / 2) * (‖haarFourierCoeff fC γ‖ * ‖haarFourierCoeff gC γ‖) := fun γ ↦ by
    rw [norm_mul, norm_mul, norm_mul]
    have hprod_le : ‖haarFourierCoeff hC γ‖ * ‖(γ (Multiplicative.ofAdd x) : ℂ) - 1‖ ≤ ε / 2 := by
      by_cases hγ : γ ∈ Λ
      · exact (mul_le_mul (norm_haarFourierCoeff_le_one_of_Icc hhC (hh_Icc i) γ)
          (hη_eq ▸ (mem_bohrSet.mp hx) γ hγ).le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · have hlt := not_le.mp ((mem_largeSpectrumFinset hhC hθ_pos).not.mp hγ)
        have hcirc : ‖(γ (Multiplicative.ofAdd x) : ℂ) - 1‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by rw [Circle.norm_coe, norm_one]; norm_num)
        exact (mul_le_mul hlt.le hcirc (norm_nonneg _) hθ_pos.le).trans_eq (by ring)
    nlinarith [mul_nonneg (norm_nonneg (haarFourierCoeff fC γ))
      (norm_nonneg (haarFourierCoeff gC γ))]
  have hdom_sum := (summable_norm_haarFourierCoeff_mul hfC hgC).mul_left (ε / 2)
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt_le hdom_sum
  have hdiff_le : |haarRealConv (haarRealConv f g) (h i) x -
      haarRealConv (haarRealConv f g) (h i) 0| ≤ ε / 2 := calc
    |haarRealConv (haarRealConv f g) (h i) x - haarRealConv (haarRealConv f g) (h i) 0|
        = ‖∑' γ, haarFourierCoeff fC γ * haarFourierCoeff gC γ * haarFourierCoeff hC γ *
            ((γ (Multiplicative.ofAdd x) : ℂ) - 1)‖ := by
          rw [hsum_diff.tsum_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑' γ, (ε / 2) * (‖haarFourierCoeff fC γ‖ * ‖haarFourierCoeff gC γ‖) :=
        (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hpt_le hdom_sum)
    _ ≤ ε / 2 := by
        rw [tsum_mul_left]
        exact (mul_le_mul_of_nonneg_left
          (tsum_norm_haarFourierCoeff_mul_le_one hf_meas hf_Icc hg_meas hg_Icc)
          (half_pos hε_pos).le).trans_eq (mul_one _)
  exact ne_of_gt (by linarith [(abs_le.mp hdiff_le).1])

/-- Partition-of-unity specialization of `exists_containsBohrSetOfRank_haarRealConv_threefold`
where `∑ i, h i = 1` almost everywhere. -/
theorem exists_containsBohrSetOfRank_haarRealConv_threefold_of_sum_eq_one {r : ℕ} (hr : 0 < r)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) {f g : K → ℝ}
    (hf_meas : AEStronglyMeasurable f (addHaarProb K))
    (hf_Icc : ∀ᵐ x ∂(addHaarProb K), f x ∈ Set.Icc (0 : ℝ) 1)
    (hf_mean : δ₁ ≤ ∫ x, f x ∂(addHaarProb K))
    (hg_meas : AEStronglyMeasurable g (addHaarProb K))
    (hg_Icc : ∀ᵐ x ∂(addHaarProb K), g x ∈ Set.Icc (0 : ℝ) 1)
    (hg_mean : δ₂ ≤ ∫ x, g x ∂(addHaarProb K)) {h : Fin r → K → ℝ}
    (hh_meas : ∀ i, AEStronglyMeasurable (h i) (addHaarProb K))
    (hh_Icc : ∀ i, ∀ᵐ x ∂(addHaarProb K), h i x ∈ Set.Icc (0 : ℝ) 1)
    (hh_sum : ∀ᵐ x ∂(addHaarProb K), (∑ i, h i x) = 1) :
    ∃ i : Fin r, ContainsBohrSetOfRank
      ⌊16 * (r : ℝ) ^ 2 / (δ₁ * δ₂) ^ 2⌋₊ (δ₁ * δ₂ / (2 * (r : ℝ)))
      (Function.support (haarRealConv (haarRealConv f g) (h i))) :=
  exists_containsBohrSetOfRank_haarRealConv_threefold hr hδ₁ hδ₂
    hf_meas hf_Icc hf_mean hg_meas hg_Icc hg_mean hh_meas hh_Icc (hh_sum.mono fun _ hx ↦ hx.ge)

end CompactTripleSumset

/-! ### 5. Concrete `[Nontrivial]` witnesses on `ZMod 2` -/
section ZModTwoWitnesses

private lemma zeroEnd_range_index_zmodTwo :
    (0 : ZMod 2 →ₜ+ ZMod 2).toAddMonoidHom.range.index = 2 := by
  rw [show (0 : ZMod 2 →ₜ+ ZMod 2).toAddMonoidHom.range = ⊥ by ext x; simp,
    AddSubgroup.index_bot, Nat.card_zmod]

/-- Concrete `[Nontrivial]` witness: `0 : ZMod 2 →ₜ+ ZMod 2` has range Haar probability `2⁻¹`. -/
theorem addHaarProb_range_zeroEnd_zmodTwo :
    addHaarProb (ZMod 2) ((0 : ZMod 2 →ₜ+ ZMod 2).toAddMonoidHom.range : Set (ZMod 2)) =
      (2 : ℝ≥0∞)⁻¹ := by
  rw [addHaarProb_range_eq_inv_index (0 : ZMod 2 →ₜ+ ZMod 2), zeroEnd_range_index_zmodTwo]; norm_num

/-- Concrete `[Nontrivial]` sharpness witness: the dual pullback fiber of `0 : ZMod 2 →ₜ+ ZMod 2`
at `1` has cardinality `2`, matching the range index. -/
theorem ncard_fiber_compChar_zeroEnd_zmodTwo :
    {χ : PontryaginDual (Multiplicative (ZMod 2)) |
      compChar (0 : ZMod 2 →ₜ+ ZMod 2).toAddMonoidHom
        (0 : ZMod 2 →ₜ+ ZMod 2).continuous χ = 1}.ncard = 2 := by
  have hle :=
    (ncard_fiber_compChar_le_index (0 : ZMod 2 →ₜ+ ZMod 2) 1).trans_eq zeroEnd_range_index_zmodTwo
  let χ : PontryaginDual (Multiplicative (ZMod 2)) :=
    { toFun := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else -1
      map_one' := rfl
      map_mul' := fun a b ↦ by
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Multiplicative.toAdd a) with ha | ha <;>
          rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Multiplicative.toAdd b) with hb | hb <;>
          exact Subtype.ext (by
            simp [toAdd_mul, ha, hb, (by decide : (1 : ZMod 2) + 1 = 0),
              (by decide : (1 : ZMod 2) ≠ 0)])
      continuous_toFun := continuous_of_discreteTopology }
  have hne : χ ≠ 1 := fun heq ↦ by
    have h1 := congrArg (fun γ : PontryaginDual (Multiplicative (ZMod 2)) ↦
      (γ (Multiplicative.ofAdd (1 : ZMod 2)) : ℂ)) heq
    change ((if (1 : ZMod 2) = 0 then (1 : Circle) else -1) : ℂ) = 1 at h1
    simp [(by decide : (1 : ZMod 2) ≠ 0)] at h1; norm_num at h1
  have hsub : ({1, χ} : Set (PontryaginDual (Multiplicative (ZMod 2)))) ⊆
      {γ | compChar (0 : ZMod 2 →ₜ+ ZMod 2).toAddMonoidHom
        (0 : ZMod 2 →ₜ+ ZMod 2).continuous γ = 1} := fun γ _ ↦
    PontryaginDual.ext fun g ↦ by
      change γ (Multiplicative.ofAdd ((0 : ZMod 2 →ₜ+ ZMod 2) (Multiplicative.toAdd g))) = 1
      rw [show (0 : ZMod 2 →ₜ+ ZMod 2) (Multiplicative.toAdd g) = 0 from rfl, ofAdd_zero, map_one]
  have hge := Set.ncard_le_ncard hsub
    (finite_fiber_compChar_of_finiteIndex (0 : ZMod 2 →ₜ+ ZMod 2) 1)
  rw [Set.ncard_pair hne.symm] at hge; exact le_antisymm hle hge

/-- Concrete `[Nontrivial]` positive witness for compact Bogolyubov on `ZMod 2`. -/
theorem containsBohrSetOfRank_fourfold_diff_singleton_one_zmodTwo :
    ContainsBohrSetOfRank ⌊2 / (1 / 2 : ℝ) ^ 2⌋₊ (Real.sqrt 2)
      (({(1 : ZMod 2)} : Set (ZMod 2)) - {(1 : ZMod 2)} + {(1 : ZMod 2)} - {(1 : ZMod 2)}) :=
  containsBohrSetOfRank_fourfold_diff (MeasurableSet.singleton _) (by norm_num)
    (by simp [Measure.real, addHaarProb_singleton_zmodTwo])

/-- Concrete `[Nontrivial]` negative witness on `ZMod 2`: `{1}` contains no Bohr-`(k, η)` set. -/
theorem not_containsBohrSetOfRank_singleton_one_zmodTwo (k : ℕ) (η : ℝ) :
    ¬ ContainsBohrSetOfRank k η ({(1 : ZMod 2)} : Set (ZMod 2)) := fun h ↦
  (by decide : (0 : ZMod 2) ≠ 1) (Set.mem_singleton_iff.mp (ContainsBohrSet.zero_mem ⟨k, η, h⟩))

/-- Concrete `[Nontrivial]` witness for the compact triple sumset Bohr theorem on `ZMod 2`. -/
theorem exists_containsBohrSetOfRank_haarRealConv_threefold_zmodTwo :
    ∃ i : Fin 2, ContainsBohrSetOfRank
      ⌊16 * (2 : ℝ) ^ 2 / ((1 / 2 : ℝ) * (1 / 2 : ℝ)) ^ 2⌋₊
      ((1 / 2 : ℝ) * (1 / 2 : ℝ) / (2 * (2 : ℝ)))
      (Function.support
        (haarRealConv
          (haarRealConv (Set.indicator {(1 : ZMod 2)} (1 : ZMod 2 → ℝ))
            (Set.indicator {(1 : ZMod 2)} (1 : ZMod 2 → ℝ)))
          (fun x ↦ Set.indicator ({(i.val : ZMod 2)} : Set (ZMod 2)) (1 : ZMod 2 → ℝ) x))) := by
  have hIcc : ∀ a : ZMod 2, ∀ᵐ x ∂(addHaarProb (ZMod 2)),
      Set.indicator ({a} : Set (ZMod 2)) (1 : ZMod 2 → ℝ) x ∈ Set.Icc (0 : ℝ) 1 := fun a ↦
    Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ ({a} : Set (ZMod 2))
      · rw [Set.indicator_of_mem hx]; exact ⟨zero_le_one, le_rfl⟩
      · rw [Set.indicator_of_notMem hx]; exact ⟨le_rfl, zero_le_one⟩
  have hmean : (1 / 2 : ℝ) ≤
      ∫ x, Set.indicator {(1 : ZMod 2)} (1 : ZMod 2 → ℝ) x ∂(addHaarProb (ZMod 2)) := by
    rw [integral_indicator_one (MeasurableSet.singleton _)]
    simp [Measure.real, addHaarProb_singleton_zmodTwo]
  have hsum : ∀ᵐ x ∂(addHaarProb (ZMod 2)),
      (∑ i : Fin 2, Set.indicator ({(i.val : ZMod 2)} : Set (ZMod 2)) (1 : ZMod 2 → ℝ) x) = 1 :=
    Eventually.of_forall fun x ↦ by
      rw [Fin.sum_univ_two]
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl
      · rw [Set.indicator_of_mem (by simp : (0 : ZMod 2) ∈ {((0 : Fin 2).val : ZMod 2)}),
          Set.indicator_of_notMem (by decide :
              (0 : ZMod 2) ∉ {((1 : Fin 2).val : ZMod 2)})]; norm_num
      · rw [Set.indicator_of_notMem (by decide : (1 : ZMod 2) ∉ {((0 : Fin 2).val : ZMod 2)}),
          Set.indicator_of_mem (by simp : (1 : ZMod 2) ∈ {((1 : Fin 2).val : ZMod 2)})]; norm_num
  have hind_m : ∀ a : ZMod 2, AEStronglyMeasurable
      (Set.indicator ({a} : Set (ZMod 2)) (1 : ZMod 2 → ℝ)) (addHaarProb (ZMod 2)) :=
    fun _ ↦ aestronglyMeasurable_const.indicator (MeasurableSet.singleton _)
  exact exists_containsBohrSetOfRank_haarRealConv_threefold_of_sum_eq_one (by norm_num : 0 < 2)
    (by norm_num) (by norm_num) (hind_m 1) (hIcc 1) hmean (hind_m 1) (hIcc 1) hmean
    (fun i ↦ hind_m (i.val : ZMod 2)) (fun i ↦ hIcc (i.val : ZMod 2)) hsum

end ZModTwoWitnesses
end TopologicalAddGroup
end
