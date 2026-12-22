module

public import PaperLib.InformationTheory.LocallyRepairableCode.DualCheckLocality
public import PaperLib.LinearAlgebra.Projectivization.Spread
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Floor.Semifield

import PaperLib.InformationTheory.LocallyRepairableCode.CoordLocality
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Coordinate Repair Groups, Disjoint Repair Parity-Check Matrices, and Spread Counting

This module factors `InformationTheory.HasCoordinateRepairGroups` and
`InformationTheory.HasDisjointLocalRepairGroups` onto `TauCeti.HasLocality` and
`TauCeti.HasDisjointRepairGroups`, characterizes codes with disjoint repair groups via
block-structured parity-check matrices up to monomial equivalence, proves the
Guruswami--Xing--Yuan parameter identity and Xing--Yuan non-existence criterion, and provides
finite-field spread cardinality specializations in `Fin m → F`.

## Main declarations

* `InformationTheory.HasCoordinateRepairGroups`,
  `InformationTheory.hasCoordinateRepairGroups_iff`,
  `InformationTheory.hasCoordinateRepairGroups_iff_hasBoundedLocality`,
  `InformationTheory.hasCoordinateRepairGroups_iff_hasLocality`: coordinate repair groups factored
  onto `TauCeti.HasLocality` with explicit nonzero-coefficient recovery characterization.
* `InformationTheory.HasDisjointLocalRepairGroups`,
  `InformationTheory.hasDisjointLocalRepairGroups_iff`,
  `InformationTheory.hasDisjointLocalRepairGroups_iff_hasDisjointRepairGroups`,
  `InformationTheory.isMonomialEquivalent_hasDisjointRepairGroups_iff`: partition into
  size-`(r + 1)` repair groups factored onto `TauCeti.HasDisjointRepairGroups` and
  monomial-equivalence invariance.
* `InformationTheory.disjointRepairParityMatrix`, `InformationTheory.disjointRepairParityMatrixFin`,
  `InformationTheory.hasDisjointRepairGroups_iff_monomialEquiv_disjointRepairMatrix`,
  `InformationTheory.hasDisjointRepairGroups_iff_monomialEquiv_disjointRepairMatrixFin`:
  canonical block parity-check matrix form for codes with disjoint repair groups.
* `InformationTheory.guruswami_xing_yuan_parameter_eq_iff`,
  `InformationTheory.not_isOptimalLRC_of_dvd_sub_two_sub`: parameter identity for divisible-length
  LRCs and non-existence of Singleton-optimal LRCs when `(r + 1) ∣ (d - 2 - r)`.
* `InformationTheory.exists_isSpread_fin_ncard_eq`, `InformationTheory.exists_two_spread_fin_four`:
  spread cardinality formulas on `Fin m → F` and `Fin 4 → F`.

## References

* Yuan Gao, Siman Yang, *Some results on locally repairable codes with minimum distance $7$ and
  locality $2$*, arXiv:2207.02994 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix
open TauCeti
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)

namespace InformationTheory

/-! ### 1. Coordinate Repair Groups and Disjoint Repair-Group Partitions -/

section CoordinateRepairGroups

variable {F ι : Type*} [Field F]

/-- A linear code `C : LinearCode F ι` has **coordinate repair groups of locality `r`** if it
satisfies `TauCeti.HasLocality (C : Set (ι → F)) r` (equivalently, every coordinate `i : ι` is
linearly recovered on `C` with nonzero coefficients from a subset `R` avoiding `i` of size at
most `r`). -/
@[expose]
def HasCoordinateRepairGroups (C : LinearCode F ι) (r : ℕ) : Prop :=
  HasLocality (C : Set (ι → F)) r

/-- Logical characterization of `HasCoordinateRepairGroups` via nonzero recovery coefficients. -/
@[grind =]
theorem hasCoordinateRepairGroups_iff {C : LinearCode F ι} {r : ℕ} :
    HasCoordinateRepairGroups C r ↔
      ∀ i : ι, ∃ R : Finset ι, i ∉ R ∧ R.card ≤ r ∧
        ∃ coeff : ι → F, (∀ j ∈ R, coeff j ≠ 0) ∧
          ∀ c ∈ C, c i = ∑ j ∈ R, coeff j * c j := by
  classical
  change HasLocality (C : Set (ι → F)) r ↔ _
  rw [LinearCode.hasLocality_iff_forall_eq_zero]
  refine forall_congr' fun i ↦ ⟨?_, ?_⟩
  · rintro ⟨I, hiI, hcard, hzero⟩
    let res : C →ₗ[F] (I → F) :=
      { toFun := fun x j ↦ x.val j.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let V : Submodule F (I → F) := LinearMap.range res
    have hwell : ∀ {x y : C}, res x = res y → x.val i = y.val i := fun {x y} hxy ↦ by
      have hz : (x - y).val i = 0 :=
        hzero (x - y).val (C.sub_mem x.property y.property) fun j hj ↦
          sub_eq_zero.mpr (congrFun hxy ⟨j, hj⟩)
      exact sub_eq_zero.mp hz
    let f : V →ₗ[F] F :=
      { toFun := fun v ↦ (Classical.choose v.property).val i
        map_add' := fun v₁ v₂ ↦ hwell <|
          (Classical.choose_spec (v₁ + v₂).property).trans <|
            ((congrArg₂ (· + ·) (Classical.choose_spec v₁.property)
              (Classical.choose_spec v₂.property)).symm).trans (map_add res _ _).symm
        map_smul' := fun a v ↦ hwell <|
          (Classical.choose_spec (a • v).property).trans <|
            (congrArg (a • ·) (Classical.choose_spec v.property)).symm.trans
              (map_smul res a _).symm }
    obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
    let g : (I → F) →ₗ[F] F := f.comp (V.projectionOnto W hVW)
    have hg_res : ∀ x : C, g (res x) = x.val i := fun x ↦ by
      have hmem : res x ∈ V := ⟨x, rfl⟩
      have hproj : V.projectionOnto W hVW (res x) = ⟨res x, hmem⟩ :=
        Submodule.projectionOnto_apply_left hVW ⟨res x, hmem⟩
      change f (V.projectionOnto W hVW (res x)) = x.val i
      rw [hproj]
      exact hwell (Classical.choose_spec hmem)
    let coeff : ι → F := fun j ↦ if h : j ∈ I then g (Pi.single ⟨j, h⟩ 1) else 0
    let R : Finset ι := I.filter fun j ↦ coeff j ≠ 0
    refine ⟨R, fun hmem ↦ hiI (Finset.mem_filter.mp hmem).1,
      (Finset.card_filter_le _ _).trans hcard, coeff,
      fun j hj ↦ (Finset.mem_filter.mp hj).2, fun c hc ↦ ?_⟩
    have hdecomp : res ⟨c, hc⟩ = ∑ j : I, c j.val • Pi.single j (1 : F) := by
      ext k
      simp [res, Pi.single_apply]
    have hsumI : c i = ∑ j : I, c j.val * g (Pi.single j 1) := by
      calc
        c i = g (res ⟨c, hc⟩) := (hg_res ⟨c, hc⟩).symm
        _ = ∑ j : I, c j.val * g (Pi.single j 1) := by
          rw [hdecomp, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, smul_eq_mul]
    rw [hsumI]
    have hsumI' : (∑ j : I, c j.val * g (Pi.single j 1)) = ∑ j ∈ I, coeff j * c j := by
      rw [← Finset.sum_coe_sort I (fun j ↦ coeff j * c j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcoeff_j : coeff j.val = g (Pi.single j 1) := by
        dsimp only [coeff]; split_ifs with hneg
        · rfl
        · exact absurd j.property hneg
      rw [hcoeff_j, mul_comm]
    rw [hsumI']
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hjI hjR ↦ ?_).symm
    have hj0 : coeff j = 0 := by
      by_contra hne
      exact hjR (Finset.mem_filter.mpr ⟨hjI, hne⟩)
    rw [hj0, zero_mul]
  · rintro ⟨R, hiR, hcard, coeff, _, heq⟩
    refine ⟨R, hiR, hcard, fun x hx hx0 ↦ ?_⟩
    rw [heq x hx]
    exact Finset.sum_eq_zero fun j hj ↦ by rw [hx0 j hj, mul_zero]

/-- Equality characterization of `InformationTheory.HasCoordinateRepairGroups`. -/
theorem hasCoordinateRepairGroups_def (C : LinearCode F ι) (r : ℕ) :
    HasCoordinateRepairGroups C r =
      ∀ i : ι, ∃ R : Finset ι, i ∉ R ∧ R.card ≤ r ∧
        ∃ coeff : ι → F, (∀ j ∈ R, coeff j ≠ 0) ∧
          ∀ c ∈ C, c i = ∑ j ∈ R, coeff j * c j :=
  iff_iff_eq.mp hasCoordinateRepairGroups_iff

/-- `HasCoordinateRepairGroups C r` is equivalent to `HasLocality (C : Set (ι → F)) r`. -/
theorem hasCoordinateRepairGroups_iff_hasLocality
    (C : LinearCode F ι) (r : ℕ) :
    HasCoordinateRepairGroups C r ↔ HasLocality (C : Set (ι → F)) r :=
  Iff.rfl

/-- `HasCoordinateRepairGroups C r` is equivalent to `HasBoundedLocality C r`. -/
theorem hasCoordinateRepairGroups_iff_hasBoundedLocality
    (C : LinearCode F ι) (r : ℕ) :
    HasCoordinateRepairGroups C r ↔ HasBoundedLocality C r :=
  (C.hasBoundedLocality_iff_hasLocality r).symm

/-- A linear code `C : LinearCode F ι` has **disjoint local repair groups** of locality `r` if
`ι` is finite and `C` satisfies `TauCeti.HasDisjointRepairGroups C r` (equivalently, `ι` partitions
into pairwise disjoint subsets of cardinality `r + 1`, each a local repair group of `C`). -/
@[expose]
noncomputable def HasDisjointLocalRepairGroups (C : LinearCode F ι)
    (r : ℕ) : Prop :=
  let _ := Classical.decEq F
  ∃ _ : Fintype ι, HasDisjointRepairGroups C r

/-- Logical characterization of `HasDisjointLocalRepairGroups` via coordinate-subset partitions. -/
@[grind =]
theorem hasDisjointLocalRepairGroups_iff [DecidableEq ι] {C : LinearCode F ι} {r : ℕ} :
    HasDisjointLocalRepairGroups C r ↔
      ∃ G : Finset (Finset ι),
        (∀ g ∈ G, g.card = r + 1 ∧ ∃ i ∈ g, ∃ coeff : ι → F,
          (∀ j ∈ g.erase i, coeff j ≠ 0) ∧ ∀ c ∈ C, c i = ∑ j ∈ g.erase i, coeff j * c j) ∧
        (G : Set (Finset ι)).PairwiseDisjoint id ∧
        ∀ x : ι, ∃ g ∈ G, x ∈ g := by
  classical
  constructor
  · rintro ⟨instFin, S, hS, hdisj, hcov⟩
    refine ⟨S.image wordSupport, ?_, ?_, ?_⟩
    · intro g hg
      rcases Finset.mem_image.mp hg with ⟨h, hhS, rfl⟩
      obtain ⟨hdual, hwt⟩ := hS h hhS
      have hcard : (wordSupport h).card = r + 1 := by rwa [card_wordSupport]
      have hne : (wordSupport h).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hne
      have hwi : h i ≠ 0 := mem_wordSupport.mp hi
      refine ⟨hcard, i, hi, fun j ↦ -h j * (h i)⁻¹, fun j hj ↦ ?_, fun c hc ↦ ?_⟩
      · have hwj : h j ≠ 0 := mem_wordSupport.mp (Finset.erase_subset i _ hj)
        exact mul_ne_zero (neg_ne_zero.mpr hwj) (inv_ne_zero hwi)
      · have hdot : c ⬝ᵥ h = 0 := (Submodule.mem_euclideanDual.mp hdual) c hc
        have hsplit : ∑ u : ι, c u * h u = c i * h i + ∑ u ∈ Finset.univ.erase i, c u * h u :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
        have hrest : ∑ u ∈ Finset.univ.erase i, c u * h u =
            ∑ j ∈ (wordSupport h).erase i, c j * h j := by
          refine (Finset.sum_subset (Finset.erase_subset_erase i (Finset.subset_univ _))
            fun u hu huR ↦ ?_).symm
          have hui : u ≠ i := (Finset.mem_erase.mp hu).1
          have huw : h u = 0 := by
            by_contra hne0
            exact huR (Finset.mem_erase.mpr ⟨hui, mem_wordSupport.mpr hne0⟩)
          rw [huw, mul_zero]
        change ∑ u : ι, c u * h u = 0 at hdot
        have hsum_eq : ∑ u : ι, c u * h u =
            c i * h i + ∑ j ∈ (wordSupport h).erase i, c j * h j := by
          rw [hsplit, hrest]
        rw [hsum_eq] at hdot
        have hci : c i * h i = -(∑ j ∈ (wordSupport h).erase i, c j * h j) :=
          eq_neg_of_add_eq_zero_left hdot
        calc
          c i = (c i * h i) * (h i)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hwi, mul_one]
          _ = (-(∑ j ∈ (wordSupport h).erase i, c j * h j)) * (h i)⁻¹ := by rw [hci]
          _ = ∑ j ∈ (wordSupport h).erase i, (-h j * (h i)⁻¹) * c j := by
            rw [← Finset.sum_neg_distrib, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
    · intro g₁ hg₁ g₂ hg₂ hne
      rcases Finset.mem_image.mp hg₁ with ⟨h₁, hh₁, rfl⟩
      rcases Finset.mem_image.mp hg₂ with ⟨h₂, hh₂, rfl⟩
      have hh12 : h₁ ≠ h₂ := fun heq ↦ hne (congrArg wordSupport heq)
      exact hdisj hh₁ hh₂ hh12
    · intro x
      obtain ⟨h, hhS, hx⟩ := hcov x
      exact ⟨wordSupport h, Finset.mem_image_of_mem wordSupport hhS, mem_wordSupport.mpr hx⟩
  · rintro ⟨G, hG, hdisj, hcov⟩
    have hfin : Finite ι := by
      have huniv : (Set.univ : Set ι) = ↑(G.biUnion id) := by
        ext x
        simp only [Set.mem_univ, Finset.mem_coe, Finset.mem_biUnion, id_eq, true_iff]
        exact hcov x
      exact Set.finite_univ_iff.mp (huniv ▸ Finset.finite_toSet _)
    let instFin : Fintype ι := Fintype.ofFinite ι
    have hcheck : ∀ g : Finset ι, ∃ h : ι → F, g ∈ G →
        h ∈ Submodule.euclideanDual C ∧ wordSupport h = g := by
      intro g
      by_cases hg : g ∈ G
      · obtain ⟨_, i, hig, coeff, hcoeff, heq⟩ := hG g hg
        let h : ι → F := fun j ↦ if j = i then 1 else if j ∈ g.erase i then -coeff j else 0
        refine ⟨h, fun _ ↦ ⟨?_, ?_⟩⟩
        · rw [Submodule.mem_euclideanDual]
          intro c hc
          have hsum : ∑ u : ι, c u * h u =
              c i * h i + ∑ u ∈ Finset.univ.erase i, c u * h u :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
          have hrest : ∑ u ∈ Finset.univ.erase i, c u * h u =
              ∑ j ∈ g.erase i, -(coeff j * c j) := by
            have hsub : g.erase i ⊆ Finset.univ.erase i :=
              Finset.erase_subset_erase i (Finset.subset_univ _)
            rw [← Finset.sum_subset hsub]
            · refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hji : j ≠ i := (Finset.mem_erase.mp hj).1
              simp only [h, hji, ↓reduceIte, hj, mul_neg, mul_comm]
            · intro u hu hu_not
              have hui : u ≠ i := (Finset.mem_erase.mp hu).1
              simp only [h, hui, ↓reduceIte, hu_not, mul_zero]
          change ∑ u : ι, c u * h u = 0
          rw [hsum, hrest, Finset.sum_neg_distrib]
          simp only [h, ↓reduceIte, mul_one]
          rw [heq c hc, add_neg_cancel]
        · ext j
          rw [mem_wordSupport]
          by_cases hji : j = i
          · subst hji
            simp [h, hig]
          · by_cases hjg : j ∈ g
            · have hj_er : j ∈ g.erase i := Finset.mem_erase.mpr ⟨hji, hjg⟩
              simp [h, hji, hjg, hcoeff j hj_er]
            · simp [h, hji, hjg]
      · exact ⟨0, fun h ↦ absurd h hg⟩
    choose h hh using hcheck
    refine ⟨instFin, G.image h, ?_, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨g, hg, rfl⟩
      rcases hh g hg with ⟨hdual, hsupp⟩
      refine ⟨hdual, ?_⟩
      rw [← card_wordSupport, hsupp, (hG g hg).1]
    · intro w₁ hw₁ w₂ hw₂ hne
      rcases Finset.mem_image.mp hw₁ with ⟨g₁, hg₁, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨g₂, hg₂, rfl⟩
      have hg12 : g₁ ≠ g₂ := fun heq ↦ hne (congrArg h heq)
      dsimp only [Function.onFun]
      rw [(hh g₁ hg₁).2, (hh g₂ hg₂).2]
      exact hdisj hg₁ hg₂ hg12
    · intro x
      obtain ⟨g, hg, hxg⟩ := hcov x
      refine ⟨h g, Finset.mem_image_of_mem h hg, ?_⟩
      rw [← mem_wordSupport, (hh g hg).2]
      exact hxg

/-- Equality characterization of `InformationTheory.HasDisjointLocalRepairGroups`. -/
theorem hasDisjointLocalRepairGroups_def [DecidableEq ι] (C : LinearCode F ι) (r : ℕ) :
    HasDisjointLocalRepairGroups C r =
      ∃ G : Finset (Finset ι),
        (∀ g ∈ G, g.card = r + 1 ∧ ∃ i ∈ g, ∃ coeff : ι → F,
          (∀ j ∈ g.erase i, coeff j ≠ 0) ∧ ∀ c ∈ C, c i = ∑ j ∈ g.erase i, coeff j * c j) ∧
        (G : Set (Finset ι)).PairwiseDisjoint id ∧
        ∀ x : ι, ∃ g ∈ G, x ∈ g :=
  iff_iff_eq.mp hasDisjointLocalRepairGroups_iff

/-- `HasDisjointLocalRepairGroups C r` is equivalent to `TauCeti.HasDisjointRepairGroups C r`. -/
theorem hasDisjointLocalRepairGroups_iff_hasDisjointRepairGroups [Fintype ι]
    [DecidableEq F] (C : LinearCode F ι) (r : ℕ) :
    HasDisjointLocalRepairGroups C r ↔ HasDisjointRepairGroups C r := by
  constructor
  · rintro ⟨instFin, h⟩
    convert h
  · intro h
    exact ⟨‹Fintype ι›, by convert h⟩

private lemma hasDisjointRepairGroups_of_monomialEquiv {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq F] {A : LinearCode F α} {B : LinearCode F β}
    {r : ℕ} (u : α → Fˣ) (e : α ≃ β) (hmap : A.map (monomialEquiv u e).toLinearMap = B)
    (hA : HasDisjointRepairGroups A r) :
    HasDisjointRepairGroups B r := by
  classical
  obtain ⟨S, hS, hdisj, hcov⟩ := hA
  let φ : (α → F) ≃ₗ[F] (β → F) := monomialEquiv (fun i ↦ (u i)⁻¹) e
  have hsupp_φ : ∀ w : α → F, wordSupport (φ w) = (wordSupport w).map e.toEmbedding := by
    intro w
    ext j
    simp only [mem_wordSupport, Finset.mem_map, Equiv.toEmbedding_apply, φ, monomialEquiv_apply]
    constructor
    · intro hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      by_contra h0
      simp [h0] at hj
    · rintro ⟨i, hi, rfl⟩
      rw [e.symm_apply_apply]
      exact mul_ne_zero (Units.ne_zero _) hi
  refine ⟨S.image φ, ?_, ?_, ?_⟩
  · intro w' hw'
    rcases Finset.mem_image.mp hw' with ⟨w, hwS, rfl⟩
    obtain ⟨hwA, hwt⟩ := hS w hwS
    refine ⟨?_, ?_⟩
    · rw [Submodule.mem_euclideanDual]
      intro y hy
      rw [← hmap, Submodule.mem_map] at hy
      rcases hy with ⟨x, hxA, rfl⟩
      have hdot : (monomialEquiv u e x) ⬝ᵥ (φ w) = x ⬝ᵥ w := by
        simp only [dotProduct, φ]
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [monomialEquiv_apply, e.symm_apply_apply]
        rw [← mul_assoc, mul_right_comm (u i : F) (x i), ← Units.val_mul, mul_inv_cancel,
          Units.val_one, one_mul]
      change (monomialEquiv u e x) ⬝ᵥ (φ w) = 0
      rw [hdot]
      exact (Submodule.mem_euclideanDual.mp hwA) x hxA
    · rw [← card_wordSupport, hsupp_φ, Finset.card_map, card_wordSupport, hwt]
  · intro w₁' hw₁' w₂' hw₂' hne
    rcases Finset.mem_image.mp hw₁' with ⟨w₁, hw₁, rfl⟩
    rcases Finset.mem_image.mp hw₂' with ⟨w₂, hw₂, rfl⟩
    have hw12 : w₁ ≠ w₂ := fun heq ↦ hne (congrArg φ heq)
    dsimp only [Function.onFun]
    rw [hsupp_φ w₁, hsupp_φ w₂, Finset.disjoint_left]
    rintro j hj₁ hj₂
    rcases Finset.mem_map.mp hj₁ with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_map.mp hj₂ with ⟨i₂, hi₂, hEq⟩
    have hi12 : i₂ = i₁ := e.injective hEq
    subst hi12
    exact Finset.disjoint_left.mp (hdisj hw₁ hw₂ hw12) hi₁ hi₂
  · intro j
    obtain ⟨w, hwS, hwj⟩ := hcov (e.symm j)
    refine ⟨φ w, Finset.mem_image_of_mem φ hwS, ?_⟩
    rw [← mem_wordSupport, hsupp_φ]
    exact Finset.mem_map.mpr ⟨e.symm j, mem_wordSupport.mpr hwj, e.apply_symm_apply j⟩

/-- Monomial equivalence preserves `HasDisjointRepairGroups`. -/
theorem isMonomialEquivalent_hasDisjointRepairGroups_iff {κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq F] {C : LinearCode F ι} {D : LinearCode F κ} (h : IsMonomialEquivalent C D)
    (r : ℕ) :
    HasDisjointRepairGroups C r ↔ HasDisjointRepairGroups D r := by
  have hsymm : IsMonomialEquivalent D C := h.symm
  rw [isMonomialEquivalent_iff] at h hsymm
  constructor
  · obtain ⟨u, e, he⟩ := h
    exact hasDisjointRepairGroups_of_monomialEquiv u e he
  · obtain ⟨u, e, he⟩ := hsymm
    exact hasDisjointRepairGroups_of_monomialEquiv u e he

end CoordinateRepairGroups

/-! ### 2. Block Parity-Check Matrix Characterization -/

section BlockParityCheckMatrix

variable {F : Type*} [Field F]

/-- Canonical `(L + u) × (L * (r + 1))` parity-check matrix (indexed by `(Fin L ⊕ Fin u)` and
`(Fin L × Fin (r + 1))`) associated with a block array `B : Fin L → Fin r → (Fin u → F)`:
the top `L` rows are `I_L ⊗ (1, ..., 1)` and the bottom `u` rows have columns `B t 0, ...,
B t (r - 1), 0` in block `t`. -/
@[expose] def disjointRepairParityMatrix (L r u : ℕ) (B : Fin L → Fin r → (Fin u → F)) :
    Matrix (Fin L ⊕ Fin u) (Fin L × Fin (r + 1)) F :=
  Matrix.of fun row col ↦
    match row with
    | Sum.inl t' => if t' = col.1 then 1 else 0
    | Sum.inr s =>
      if h : (col.2 : ℕ) < r then B col.1 ⟨col.2, h⟩ s else 0

/-- Definitional entry formula for `disjointRepairParityMatrix`. -/
theorem disjointRepairParityMatrix_def (L r u : ℕ) (B : Fin L → Fin r → (Fin u → F)) :
    disjointRepairParityMatrix L r u B =
      Matrix.of fun row col ↦
        match row with
        | Sum.inl t' => if t' = col.1 then 1 else 0
        | Sum.inr s =>
          if h : (col.2 : ℕ) < r then B col.1 ⟨col.2, h⟩ s else 0 := by
  rfl

/-- Top-block entry of `disjointRepairParityMatrix`. -/
@[simp]
theorem disjointRepairParityMatrix_inl (L r u : ℕ) (B : Fin L → Fin r → (Fin u → F))
    (t' t : Fin L) (a : Fin (r + 1)) :
    disjointRepairParityMatrix L r u B (Sum.inl t') (t, a) = if t' = t then 1 else 0 := by
  rfl

/-- Bottom-block entry of `disjointRepairParityMatrix` on the first `r` columns of a block. -/
@[simp]
theorem disjointRepairParityMatrix_inr_castSucc (L r u : ℕ) (B : Fin L → Fin r → (Fin u → F))
    (s : Fin u) (t : Fin L) (a : Fin r) :
    disjointRepairParityMatrix L r u B (Sum.inr s) (t, Fin.castSucc a) = B t a s := by
  simp [disjointRepairParityMatrix_def, a.isLt]

/-- Bottom-block entry of `disjointRepairParityMatrix` on the last column of a block. -/
@[simp]
theorem disjointRepairParityMatrix_inr_last (L r u : ℕ) (B : Fin L → Fin r → (Fin u → F))
    (s : Fin u) (t : Fin L) :
    disjointRepairParityMatrix L r u B (Sum.inr s) (t, Fin.last r) = 0 := by
  simp [disjointRepairParityMatrix_def]

/-- `Fin (L + u) × Fin (L * (r + 1))` reindexing of `disjointRepairParityMatrix`. -/
@[expose] def disjointRepairParityMatrixFin (L r u : ℕ) (B : Fin L → Fin r → (Fin u → F)) :
    Matrix (Fin (L + u)) (Fin (L * (r + 1))) F :=
  (disjointRepairParityMatrix L r u B).submatrix finSumFinEquiv.symm finProdFinEquiv.symm

/-- Definitional entry formula for `disjointRepairParityMatrixFin`. -/
theorem disjointRepairParityMatrixFin_def (L r u : ℕ) (B : Fin L → Fin r → (Fin u → F)) :
    disjointRepairParityMatrixFin L r u B =
      (disjointRepairParityMatrix L r u B).submatrix
        finSumFinEquiv.symm finProdFinEquiv.symm := by
  rfl

/-- Entry evaluation of `disjointRepairParityMatrixFin`. -/
@[simp]
theorem disjointRepairParityMatrixFin_apply (L r u : ℕ) (B : Fin L → Fin r → (Fin u → F))
    (i : Fin (L + u)) (j : Fin (L * (r + 1))) :
    disjointRepairParityMatrixFin L r u B i j =
      disjointRepairParityMatrix L r u B (finSumFinEquiv.symm i) (finProdFinEquiv.symm j) := by
  rfl

/-- The code checked by `disjointRepairParityMatrix L r u B` always has disjoint repair groups of
locality `r`. -/
theorem hasDisjointRepairGroups_checkedBy_disjointRepairParityMatrix [DecidableEq F]
    (L r u : ℕ) (B : Fin L → Fin r → (Fin u → F)) :
    HasDisjointRepairGroups (disjointRepairParityMatrix L r u B).checkedBy r := by
  classical
  let P := disjointRepairParityMatrix L r u B
  let rowVec : Fin L → (Fin L × Fin (r + 1) → F) := fun t ↦ P.row (Sum.inl t)
  have hsupp : ∀ t : Fin L, wordSupport (rowVec t) =
      (Finset.univ : Finset (Fin (r + 1))).map
        ⟨fun a ↦ (t, a), fun a b h ↦ (Prod.ext_iff.mp h).2⟩ := by
    intro t
    ext ⟨t', a⟩
    simp only [mem_wordSupport, Finset.mem_map, Finset.mem_univ, true_and, rowVec, P,
      Matrix.row_apply, disjointRepairParityMatrix_inl]
    constructor
    · intro hne
      by_cases htt' : t = t'
      · exact ⟨a, Prod.ext htt' rfl⟩
      · simp [htt'] at hne
    · rintro ⟨b, hpair⟩
      have htt' : t = t' := (Prod.ext_iff.mp hpair).1
      subst htt'
      simp
  refine ⟨Finset.univ.image rowVec, ?_, ?_, ?_⟩
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨t, _, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]
      exact Matrix.row_mem_generatedBy P (Sum.inl t)
    · rw [← card_wordSupport, hsupp t, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · intro w₁ hw₁ w₂ hw₂ hne
    rcases Finset.mem_image.mp hw₁ with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨t₂, _, rfl⟩
    have ht12 : t₁ ≠ t₂ := fun heq ↦ hne (congrArg rowVec heq)
    dsimp only [Function.onFun]
    rw [hsupp t₁, hsupp t₂, Finset.disjoint_left]
    rintro ⟨t', a⟩ hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨_, _, h1⟩
    rcases Finset.mem_map.mp hx₂ with ⟨_, _, h2⟩
    exact ht12 ((Prod.ext_iff.mp h1).1.trans (Prod.ext_iff.mp h2).1.symm)
  · rintro ⟨t, a⟩
    exact ⟨rowVec t, Finset.mem_image_of_mem rowVec (Finset.mem_univ t), by simp [rowVec, P]⟩

private lemma checkedBy_submatrix_row_equiv {ι ρ ρ' : Type*} [Fintype ι]
    (H : Matrix ρ ι F) (e : ρ' ≃ ρ) :
    (H.submatrix e id).checkedBy = H.checkedBy := by
  ext x
  simp only [Matrix.mem_checkedBy_iff, funext_iff, Matrix.mulVec_apply, Pi.zero_apply]
  have hrow : ∀ i : ρ', (H.submatrix e id).row i = H.row (e i) := fun _ ↦ rfl
  simp only [hrow]
  exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h (e i)⟩

/-- The code checked by `disjointRepairParityMatrixFin L r u B` is permutation equivalent (and
monomially equivalent) to `(disjointRepairParityMatrix L r u B).checkedBy`. -/
theorem isPermutationEquivalent_checkedBy_disjointRepairParityMatrixFin (L r u : ℕ)
    (B : Fin L → Fin r → (Fin u → F)) :
    IsPermutationEquivalent
      (disjointRepairParityMatrix L r u B).checkedBy
      (disjointRepairParityMatrixFin L r u B).checkedBy := by
  rw [isPermutationEquivalent_iff]
  refine ⟨finProdFinEquiv, ?_⟩
  rw [disjointRepairParityMatrixFin_def,
    ← checkedBy_submatrix_row_equiv (disjointRepairParityMatrix L r u B) finSumFinEquiv.symm]
  have hsub : ((disjointRepairParityMatrix L r u B).submatrix finSumFinEquiv.symm id).submatrix
      id finProdFinEquiv.symm =
      (disjointRepairParityMatrix L r u B).submatrix finSumFinEquiv.symm finProdFinEquiv.symm := by
    ext i j
    rfl
  rw [← hsub, Matrix.checkedBy_submatrix_equiv]

/-- The code checked by `disjointRepairParityMatrixFin L r u B` always has disjoint repair groups of
locality `r`. -/
theorem hasDisjointRepairGroups_checkedBy_disjointRepairParityMatrixFin [DecidableEq F]
    (L r u : ℕ) (B : Fin L → Fin r → (Fin u → F)) :
    HasDisjointRepairGroups (disjointRepairParityMatrixFin L r u B).checkedBy r :=
  (isMonomialEquivalent_hasDisjointRepairGroups_iff
    (isPermutationEquivalent_checkedBy_disjointRepairParityMatrixFin L r u B).isMonomialEquivalent
    r).mp
    (hasDisjointRepairGroups_checkedBy_disjointRepairParityMatrix L r u B)

/-- **Block parity-check matrix equivalence for disjoint repair groups**: a linear code
`C : LinearCode F ι` has disjoint repair groups of locality `r` if and only if there exist
`L, u : ℕ` with `Fintype.card ι = L * (r + 1)`, `Module.finrank F C + u = L * r`, and
`B : Fin L → Fin r → (Fin u → F)` such that `disjointRepairParityMatrix L r u B` has linearly
independent rows and `C` is monomially equivalent to
`(disjointRepairParityMatrix L r u B).checkedBy`. -/
theorem hasDisjointRepairGroups_iff_monomialEquiv_disjointRepairMatrix
    {ι : Type*} [Fintype ι] [DecidableEq F] (C : LinearCode F ι) (r : ℕ) :
    HasDisjointRepairGroups C r ↔
      ∃ (L u : ℕ) (B : Fin L → Fin r → (Fin u → F)),
        Fintype.card ι = L * (r + 1) ∧
        Module.finrank F C + u = L * r ∧
        LinearIndependent F (disjointRepairParityMatrix L r u B).row ∧
        IsMonomialEquivalent C (disjointRepairParityMatrix L r u B).checkedBy := by
  classical
  constructor
  · intro hC
    obtain ⟨S, hS, hdisj, hcov⟩ := hC
    let L : ℕ := S.card
    let eS : Fin L ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    have hcard_fiber : ∀ t : Fin L, (wordSupport (eS t).val).card = r + 1 := fun t ↦ by
      rw [card_wordSupport]
      exact (hS (eS t).val (eS t).property).2
    let eBlk : ∀ t : Fin L, Fin (r + 1) ≃ wordSupport (eS t).val := fun t ↦
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_fiber t])).symm
    have huniq : ∀ i : ι, ∃! t : Fin L, i ∈ wordSupport (eS t).val := by
      intro i
      obtain ⟨w, hwS, hwi⟩ := hcov i
      refine ⟨eS.symm ⟨w, hwS⟩, by simpa [mem_wordSupport] using hwi, fun t ht ↦ ?_⟩
      by_contra hne
      have hw_ne : (eS t).val ≠ w := fun heq ↦
        hne (eS.injective (Subtype.ext
          (heq.trans (congrArg Subtype.val (eS.apply_symm_apply ⟨w, hwS⟩)).symm)))
      exact Finset.disjoint_left.mp (hdisj (eS t).property hwS hw_ne) ht (mem_wordSupport.mpr hwi)
    let blockOf : ι → Fin L := fun i ↦ Classical.choose (huniq i).exists
    have hmem_block : ∀ i : ι, i ∈ wordSupport (eS (blockOf i)).val := fun i ↦
      Classical.choose_spec (huniq i).exists
    have hblock_eq : ∀ {i : ι} {t : Fin L}, i ∈ wordSupport (eS t).val → blockOf i = t :=
      fun {i t} ht ↦ (huniq i).unique (hmem_block i) ht
    let e : ι ≃ Fin L × Fin (r + 1) :=
      { toFun := fun i ↦ (blockOf i, (eBlk (blockOf i)).symm ⟨i, hmem_block i⟩)
        invFun := fun p ↦ (eBlk p.1 p.2).val
        left_inv := fun i ↦ by simp
        right_inv := fun ⟨t, a⟩ ↦ by
          have hmem : (eBlk t a).val ∈ wordSupport (eS t).val := (eBlk t a).property
          have hbt : blockOf (eBlk t a).val = t := hblock_eq hmem
          have h1 : ∀ (t' : Fin L), t' = t →
              ∀ (hmem' : (eBlk t a).val ∈ wordSupport (eS t').val),
              (eBlk t').symm ⟨(eBlk t a).val, hmem'⟩ = a := by
            rintro _ rfl hmem'
            simp
          exact Prod.ext hbt (h1 (blockOf (eBlk t a).val) hbt (hmem_block (eBlk t a).val)) }
    have hcard_ι : Fintype.card ι = L * (r + 1) := by
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hw_ne : ∀ i : ι, (eS (blockOf i)).val i ≠ 0 := fun i ↦
      mem_wordSupport.mp (hmem_block i)
    let wUnit : ι → Fˣ := fun i ↦ Units.mk0 ((eS (blockOf i)).val i) (hw_ne i)
    let C' : LinearCode F (Fin L × Fin (r + 1)) := C.map (monomialEquiv wUnit e).toLinearMap
    have hequiv : IsMonomialEquivalent C C' := (isMonomialEquivalent_iff).mpr ⟨wUnit, e, rfl⟩
    let oneBlk : Fin L → (Fin L × Fin (r + 1) → F) :=
      fun t p ↦ if t = p.1 then 1 else 0
    have honeBlk_dual : ∀ t : Fin L, oneBlk t ∈ Submodule.euclideanDual C' := by
      intro t
      rw [Submodule.mem_euclideanDual]
      rintro y ⟨x, hxC, rfl⟩
      have hdot : x ⬝ᵥ (eS t).val = 0 :=
        (Submodule.mem_euclideanDual.mp (hS (eS t).val (eS t).property).1) x hxC
      have hsum_y : (monomialEquiv wUnit e x) ⬝ᵥ oneBlk t =
          ∑ a : Fin (r + 1), (monomialEquiv wUnit e x) (t, a) := by
        simp only [dotProduct, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single t]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [oneBlk]
        · intro t' _ ht'
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          simp [oneBlk, ht'.symm]
        · intro ht
          exact absurd (Finset.mem_univ t) ht
      have hsum_x : x ⬝ᵥ (eS t).val =
          ∑ a : Fin (r + 1), (monomialEquiv wUnit e x) (t, a) := by
        have hsub : wordSupport (eS t).val ⊆ Finset.univ := Finset.subset_univ _
        have hdot' : x ⬝ᵥ (eS t).val = ∑ i ∈ wordSupport (eS t).val, x i * (eS t).val i := by
          refine (Finset.sum_subset hsub fun i _ hi ↦ ?_).symm
          have hi0 : (eS t).val i = 0 := by
            by_contra hne0
            exact hi (mem_wordSupport.mpr hne0)
          rw [hi0, mul_zero]
        rw [hdot', ← Finset.sum_coe_sort (wordSupport (eS t).val)]
        refine (Fintype.sum_equiv (eBlk t)
          (fun a ↦ (monomialEquiv wUnit e x) (t, a))
          (fun z ↦ x z.val * (eS t).val z.val) fun a ↦ ?_).symm
        have he_eq : e.symm (t, a) = (eBlk t a).val := rfl
        have hb_eq : blockOf (eBlk t a).val = t := hblock_eq (eBlk t a).property
        simp only [monomialEquiv_apply, he_eq, wUnit, Units.val_mk0]
        rw [hb_eq]
        ring
      change (monomialEquiv wUnit e x) ⬝ᵥ oneBlk t = 0
      rw [hsum_y, ← hsum_x, hdot]
    let Vloc : Submodule F (Fin L × Fin (r + 1) → F) := Submodule.span F (Set.range oneBlk)
    have hVloc_le : Vloc ≤ Submodule.euclideanDual C' :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr honeBlk_dual)
    have honeBlk_li : LinearIndependent F oneBlk := by
      rw [Fintype.linearIndependent_iff]
      intro c hc t
      have h0 := congrFun hc (t, 0)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, oneBlk, Pi.zero_apply] at h0
      rw [Finset.sum_eq_single t] at h0
      · simpa using h0
      · intro t' _ ht'
        simp [ht']
      · intro ht
        exact absurd (Finset.mem_univ t) ht
    have hVloc_dim : Module.finrank F Vloc = L := by
      rw [finrank_span_eq_card honeBlk_li, Fintype.card_fin]
    have hC'_dim : Module.finrank F C' = Module.finrank F C := hequiv.finrank_eq.symm
    have hdual_dim : Module.finrank F (Submodule.euclideanDual C') =
        L * (r + 1) - Module.finrank F C := by
      have hsum := Submodule.finrank_add_finrank_euclideanDual C'
      have hcard_prod : Fintype.card (Fin L × Fin (r + 1)) = L * (r + 1) := by simp
      omega
    have hL_le : L ≤ Module.finrank F (Submodule.euclideanDual C') := by
      have hmono := Submodule.finrank_mono hVloc_le
      omega
    let u : ℕ := L * r - Module.finrank F C
    have hC_add_u : Module.finrank F C + u = L * r := by
      have hmul : L * (r + 1) = L * r + L := by ring
      have hC_le : Module.finrank F C ≤ L * (r + 1) := by
        simpa [hC'_dim, Fintype.card_prod, Fintype.card_fin] using Submodule.finrank_le C'
      omega
    let VlocSub : Submodule F (Submodule.euclideanDual C') :=
      Vloc.comap (Submodule.euclideanDual C').subtype
    obtain ⟨Usub, hcompl⟩ := Submodule.exists_isCompl VlocSub
    let U : Submodule F (Fin L × Fin (r + 1) → F) :=
      Usub.map (Submodule.euclideanDual C').subtype
    have hU_le : U ≤ Submodule.euclideanDual C' := Submodule.map_subtype_le _ _
    have hVloc_U_sup : Vloc ⊔ U = Submodule.euclideanDual C' := by
      have h1 : VlocSub.map (Submodule.euclideanDual C').subtype = Vloc :=
        Submodule.map_comap_eq_of_le (by simpa [Submodule.range_subtype] using hVloc_le)
      have h2 := congrArg (Submodule.map (Submodule.euclideanDual C').subtype) hcompl.sup_eq_top
      rw [Submodule.map_sup, h1, Submodule.map_top, Submodule.range_subtype] at h2
      exact h2
    have hVloc_U_inf : Vloc ⊓ U = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hxV, y, hyU, rfl⟩
      have hyV : y ∈ VlocSub := hxV
      have hy0 : y = 0 := Submodule.disjoint_def.mp hcompl.disjoint y hyV hyU
      simp [hy0]
    have hU_dim : Module.finrank F U = u := by
      have hsi := Submodule.finrank_sup_add_finrank_inf_eq Vloc U
      rw [hVloc_U_sup, hVloc_U_inf, finrank_bot, add_zero, hVloc_dim, hdual_dim] at hsi
      have hmul : L * (r + 1) = L * r + L := by ring
      omega
    let bU : Module.Basis (Fin u) F U := Module.finBasisOfFinrankEq F U hU_dim
    let tailVec : Fin u → (Fin L × Fin (r + 1) → F) := fun s ↦
      (bU s : Fin L × Fin (r + 1) → F) -
        ∑ t : Fin L, (bU s : Fin L × Fin (r + 1) → F) (t, Fin.last r) • oneBlk t
    have htail_dual : ∀ s : Fin u, tailVec s ∈ Submodule.euclideanDual C' := fun s ↦
      (Submodule.euclideanDual C').sub_mem (hU_le (bU s).property)
        ((Submodule.euclideanDual C').sum_mem fun t _ ↦
          (Submodule.euclideanDual C').smul_mem _ (honeBlk_dual t))
    have htail_last : ∀ (s : Fin u) (t : Fin L), tailVec s (t, Fin.last r) = 0 := by
      intro s t
      simp only [tailVec, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, oneBlk]
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ ht'
        simp [ht']
      · intro ht
        exact absurd (Finset.mem_univ t) ht
    let B : Fin L → Fin r → (Fin u → F) := fun t a s ↦ tailVec s (t, Fin.castSucc a)
    let P := disjointRepairParityMatrix L r u B
    have hP_inl : ∀ t : Fin L, P.row (Sum.inl t) = oneBlk t := fun t ↦ by
      ext ⟨t', a⟩
      simp [P, oneBlk]
    have hP_inr : ∀ s : Fin u, P.row (Sum.inr s) = tailVec s := fun s ↦ by
      ext ⟨t, a⟩
      rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
      · simp [P, B]
      · simp [P, htail_last s t]
    have hP_gen : P.generatedBy = Submodule.euclideanDual C' := by
      rw [Matrix.generatedBy_eq_span_rows]
      refine le_antisymm (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨t | s, rfl⟩
        · rw [hP_inl t]
          exact honeBlk_dual t
        · rw [hP_inr s]
          exact htail_dual s
      · rw [← hVloc_U_sup, sup_le_iff]
        refine ⟨Submodule.span_le.mpr ?_, ?_⟩
        · rintro _ ⟨t, rfl⟩
          rw [← hP_inl t]
          exact Submodule.subset_span (Set.mem_range_self (Sum.inl t))
        · intro x hxU
          have hx_span : x ∈ Submodule.span F
              (Set.range fun s : Fin u ↦ (bU s : Fin L × Fin (r + 1) → F)) := by
            have h1 : U = Submodule.span F
                (Set.range fun s : Fin u ↦ (bU s : Fin L × Fin (r + 1) → F)) := by
              have hsp := bU.span_eq
              have hmap := congrArg (Submodule.map U.subtype) hsp
              have himg : (U.subtype '' Set.range fun s : Fin u ↦ bU s) =
                  Set.range fun s : Fin u ↦ (bU s : Fin L × Fin (r + 1) → F) := by
                ext y
                simp
              rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, himg] at hmap
              exact hmap.symm
            rwa [← h1]
          refine Submodule.span_induction ?_ (Submodule.zero_mem _)
            (fun a b _ _ ha hb ↦ Submodule.add_mem _ ha hb)
            (fun c a _ ha ↦ Submodule.smul_mem _ c ha) hx_span
          rintro _ ⟨s, rfl⟩
          dsimp only
          have heq_b : (bU s : Fin L × Fin (r + 1) → F) =
              tailVec s +
                ∑ t : Fin L, (bU s : Fin L × Fin (r + 1) → F) (t, Fin.last r) • oneBlk t := by
            simp [tailVec]
          rw [heq_b]
          refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ ?_)
          · rw [← hP_inr s]
            exact Submodule.subset_span (Set.mem_range_self (Sum.inr s))
          · rw [← hP_inl t]
            exact Submodule.subset_span (Set.mem_range_self (Sum.inl t))
    have hP_checked : P.checkedBy = C' := by
      rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, hP_gen,
        Submodule.euclideanDual_euclideanDual]
    have hP_li : LinearIndependent F P.row := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum0 : (∑ t : Fin L, c (Sum.inl t) • oneBlk t) +
          ∑ s : Fin u, c (Sum.inr s) • tailVec s = 0 := by
        simpa [Fintype.sum_sum_type, hP_inl, hP_inr] using hc
      let vU : Fin L × Fin (r + 1) → F :=
        ∑ s : Fin u, c (Sum.inr s) • (bU s : Fin L × Fin (r + 1) → F)
      let vLoc : Fin L × Fin (r + 1) → F :=
        (∑ t : Fin L, c (Sum.inl t) • oneBlk t) -
          ∑ s : Fin u, c (Sum.inr s) •
            ∑ t : Fin L, (bU s : Fin L × Fin (r + 1) → F) (t, Fin.last r) • oneBlk t
      have hvU_mem : vU ∈ U :=
        U.sum_mem fun s _ ↦ U.smul_mem _ (bU s).property
      have hvLoc_mem : vLoc ∈ Vloc := by
        refine Vloc.sub_mem (Vloc.sum_mem fun t _ ↦ Vloc.smul_mem _ ?_)
          (Vloc.sum_mem fun s _ ↦ Vloc.smul_mem _ (Vloc.sum_mem fun t _ ↦ Vloc.smul_mem _ ?_))
        · exact Submodule.subset_span (Set.mem_range_self t)
        · exact Submodule.subset_span (Set.mem_range_self t)
      have hv_eq : vU = -vLoc := by
        have hexp : vLoc + vU = 0 := by
          calc
            vLoc + vU = (∑ t : Fin L, c (Sum.inl t) • oneBlk t) +
                ∑ s : Fin u, c (Sum.inr s) •
                  ((bU s : Fin L × Fin (r + 1) → F) -
                    ∑ t : Fin L, (bU s : Fin L × Fin (r + 1) → F) (t, Fin.last r) • oneBlk t) := by
              simp only [vLoc, vU, smul_sub, Finset.sum_sub_distrib]
              abel
            _ = (∑ t : Fin L, c (Sum.inl t) • oneBlk t) +
                ∑ s : Fin u, c (Sum.inr s) • tailVec s := rfl
            _ = 0 := hsum0
        exact eq_neg_of_add_eq_zero_right hexp
      have hvU_zero : vU = 0 := by
        have hvU_loc : vU ∈ Vloc := hv_eq ▸ Vloc.neg_mem hvLoc_mem
        exact Submodule.disjoint_def.mp (disjoint_iff.mpr hVloc_U_inf) vU hvU_loc hvU_mem
      have hc_inr : ∀ s : Fin u, c (Sum.inr s) = 0 := by
        have hvU_sub : (∑ s : Fin u, c (Sum.inr s) • bU s : U) = 0 := by
          ext p
          simpa [vU] using congrFun hvU_zero p
        exact Fintype.linearIndependent_iff.mp bU.linearIndependent _ hvU_sub
      have hc_inl : ∀ t : Fin L, c (Sum.inl t) = 0 := by
        have hloc0 : ∑ t : Fin L, c (Sum.inl t) • oneBlk t = 0 := by
          simpa [hc_inr] using hsum0
        exact Fintype.linearIndependent_iff.mp honeBlk_li _ hloc0
      rintro (t | s)
      · exact hc_inl t
      · exact hc_inr s
    exact ⟨L, u, B, hcard_ι, hC_add_u, hP_li, hequiv.trans (by rw [hP_checked])⟩
  · rintro ⟨L, u, B, hcard_ι, hC_add_u, _, hequiv⟩
    exact (isMonomialEquivalent_hasDisjointRepairGroups_iff hequiv r).mpr
      (hasDisjointRepairGroups_checkedBy_disjointRepairParityMatrix L r u B)

/-- `Fin`-indexed block parity-check matrix equivalence for disjoint repair groups. -/
theorem hasDisjointRepairGroups_iff_monomialEquiv_disjointRepairMatrixFin
    {ι : Type*} [Fintype ι] [DecidableEq F] (C : LinearCode F ι) (r : ℕ) :
    HasDisjointRepairGroups C r ↔
      ∃ (L u : ℕ) (B : Fin L → Fin r → (Fin u → F)),
        Fintype.card ι = L * (r + 1) ∧
        Module.finrank F C + u = L * r ∧
        LinearIndependent F (disjointRepairParityMatrixFin L r u B).row ∧
        IsMonomialEquivalent C (disjointRepairParityMatrixFin L r u B).checkedBy := by
  rw [hasDisjointRepairGroups_iff_monomialEquiv_disjointRepairMatrix]
  refine exists₂_congr fun L u ↦ exists_congr fun B ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hli_iff : LinearIndependent F (disjointRepairParityMatrix L r u B).row ↔
      LinearIndependent F (disjointRepairParityMatrixFin L r u B).row := by
    have hrow : (disjointRepairParityMatrixFin L r u B).row =
        fun i ↦ ((disjointRepairParityMatrix L r u B).row (finSumFinEquiv.symm i)) ∘
          finProdFinEquiv.symm := rfl
    rw [hrow]
    let eCol : (Fin L × Fin (r + 1) → F) ≃ₗ[F] (Fin (L * (r + 1)) → F) :=
      LinearEquiv.funCongrLeft F F finProdFinEquiv.symm
    have hcomp : (fun i : Fin (L + u) ↦
        ((disjointRepairParityMatrix L r u B).row (finSumFinEquiv.symm i)) ∘
          finProdFinEquiv.symm) =
        ⇑eCol.toLinearMap ∘
          ((disjointRepairParityMatrix L r u B).row ∘ finSumFinEquiv.symm) := rfl
    rw [hcomp,
      eCol.toLinearMap.linearIndependent_iff_of_injOn (Set.injOn_of_injective eCol.injective),
      linearIndependent_equiv finSumFinEquiv.symm]
  refine and_congr hli_iff ⟨fun h ↦ h.trans ?_, fun h ↦ h.trans ?_⟩
  · exact (isPermutationEquivalent_checkedBy_disjointRepairParityMatrixFin L r u B)
      |>.isMonomialEquivalent
  · exact (isPermutationEquivalent_checkedBy_disjointRepairParityMatrixFin L r u B)
      |>.isMonomialEquivalent.symm

end BlockParityCheckMatrix

/-! ### 3. Guruswami–Xing–Yuan Parameter Identity and Xing–Yuan Non-Existence -/

section ParameterIdentities

private lemma ceil_rat_div_int_eq {k r : ℕ} (hr : 1 ≤ r) :
    (⌈(k : ℚ) / (r : ℚ)⌉ : ℤ) = ((k + r - 1) / r : ℕ) := by
  have hnn : (0 : ℚ) ≤ (k : ℚ) / (r : ℚ) := by positivity
  have hcast : ((⌈(k : ℚ) / (r : ℚ)⌉₊ : ℕ) : ℤ) = ⌈(k : ℚ) / (r : ℚ)⌉ :=
    Int.natCast_ceil_eq_ceil hnn
  rw [← hcast, ceil_rat_div_eq k hr]

private lemma floor_rat_div_nat_eq (a b : ℕ) :
    ⌊(a : ℚ) / (b : ℚ)⌋ = (a / b : ℕ) := by
  have hnn : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ) := by positivity
  have hcast : ((⌊(a : ℚ) / (b : ℚ)⌋₊ : ℕ) : ℤ) = ⌊(a : ℚ) / (b : ℚ)⌋ :=
    Int.natCast_floor_eq_floor hnn
  rw [← hcast, Nat.floor_div_eq_div]

/-- **Guruswami–Xing–Yuan parameter identity**: for positive integers `n, k, d, r ≥ 1` with
`(r + 1) ∣ n`, attaining the LRC Singleton bound `n - k - ⌈k / r⌉ + 2 = d` implies
`n - k - n / (r + 1) = d - 2 - ⌊(d - 2) / (r + 1)⌋`, and conversely this equality together with
`¬ ((r + 1 : ℤ) ∣ (d : ℤ) - 2 - r)` implies `n - k - ⌈k / r⌉ + 2 = d`. -/
theorem guruswami_xing_yuan_parameter_eq_iff {n k d r : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hd : 1 ≤ d) (hr : 1 ≤ r) (hdvd : r + 1 ∣ n) :
    ((n : ℤ) - k - ⌈(k : ℚ) / (r : ℚ)⌉ + 2 = d →
      (n : ℤ) - k - (n / (r + 1) : ℕ) = (d : ℤ) - 2 - ⌊((d : ℤ) - 2 : ℚ) / (r + 1 : ℚ)⌋) ∧
    ((n : ℤ) - k - (n / (r + 1) : ℕ) = (d : ℤ) - 2 - ⌊((d : ℤ) - 2 : ℚ) / (r + 1 : ℚ)⌋ →
      ¬ ((r + 1 : ℤ) ∣ ((d : ℤ) - 2 - r)) →
      (n : ℤ) - k - ⌈(k : ℚ) / (r : ℚ)⌉ + 2 = d) := by
  rcases hdvd with ⟨L, rfl⟩
  have hL : 1 ≤ L := by
    by_contra hL0
    have : L = 0 := by omega
    subst this
    omega
  have hn_div : (r + 1) * L / (r + 1) = L := Nat.mul_div_right L (by omega)
  have hn_cast : (((r + 1) * L : ℕ) : ℤ) = (L : ℤ) * (r + 1) := by push_cast; ring
  have hdiv_k := Nat.div_add_mod (k - 1) r
  have hmod_k : (k - 1) % r < r := Nat.mod_lt _ (by omega)
  let a : ℕ := (k - 1) / r
  let b : ℕ := (k - 1) % r + 1
  have hb1 : 1 ≤ b := by omega
  have hbr : b ≤ r := by omega
  have hk_eq : k = r * a + b := by
    dsimp only [a, b]
    omega
  have hka : (k : ℤ) = (a : ℤ) * r + b := by
    have hnat : k = a * r + b := by rw [hk_eq, mul_comm]
    exact_mod_cast hnat
  have hceil_eq : (⌈(k : ℚ) / (r : ℚ)⌉ : ℤ) = (a + 1 : ℕ) := by
    rw [ceil_rat_div_int_eq hr]
    have hdiv1 : (k + r - 1) / r = a + 1 := by
      have heq : k + r - 1 = r * (a + 1) + (b - 1) := by
        rw [hk_eq]
        ring_nf
        omega
      rw [heq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
    rw [hdiv1]
  constructor
  · intro heq
    have hd_ge2 : 2 ≤ d := by
      rw [hceil_eq, hn_cast] at heq
      have h3 : ((L : ℤ) - a) * (r + 1) + (1 - b) = d := by
        have h1 : (L : ℤ) * (r + 1) - (a * r + b) - ((a + 1 : ℕ) : ℤ) + 2 =
            ((L : ℤ) - a) * (r + 1) + (1 - b) := by
          push_cast
          ring
        linarith
      by_cases hLa : (L : ℤ) - a ≤ 0
      · have hmul : ((L : ℤ) - a) * (r + 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hLa (by positivity)
        omega
      · have hLa1 : 1 ≤ (L : ℤ) - a := by omega
        have hmul : (r + 1 : ℤ) ≤ ((L : ℤ) - a) * (r + 1) := by nlinarith
        omega
    have hd_cast : ((d : ℤ) - 2 : ℚ) = ((d - 2 : ℕ) : ℚ) := by
      have : (d : ℤ) - 2 = ((d - 2 : ℕ) : ℤ) := by omega
      exact_mod_cast this
    have hr_cast : ((r : ℚ) + 1) = ((r + 1 : ℕ) : ℚ) := by push_cast; rfl
    rw [hd_cast, hr_cast, floor_rat_div_nat_eq, hn_div, hn_cast]
    have hdiv_d := Nat.div_add_mod (d - 2) (r + 1)
    have hmod_d : (d - 2) % (r + 1) < r + 1 := Nat.mod_lt _ (by omega)
    let t : ℕ := (d - 2) / (r + 1)
    let s : ℕ := (d - 2) % (r + 1)
    rw [hceil_eq, hn_cast] at heq
    have hd_eq_Z : (d : ℤ) = t * (r + 1) + s + 2 := by
      have hd_nat : d = t * (r + 1) + s + 2 := by
        dsimp only [t, s]
        rw [mul_comm]
        omega
      exact_mod_cast hd_nat
    have hmain : ((L : ℤ) - a) * (r + 1) + (1 - b) = t * (r + 1) + s + 2 := by
      have h1 : ((a + 1 : ℕ) : ℤ) = (a : ℤ) + 1 := by push_cast; rfl
      linarith
    have hdiff : ((L : ℤ) - a - t) * (r + 1) = (s : ℤ) + b + 1 := by linarith
    have hs_pos : 1 ≤ (s : ℤ) + b + 1 := by omega
    have hs_lt : (s : ℤ) + b + 1 ≤ 2 * (r + 1) := by omega
    have hLat : (L : ℤ) - a - t = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle0 : (L : ℤ) - a - t ≤ 0 := by omega
        have hmul : ((L : ℤ) - a - t) * (r + 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle0 (by positivity)
        omega
      · have hge2 : 2 ≤ (L : ℤ) - a - t := by omega
        have hmul : 2 * (r + 1 : ℤ) ≤ ((L : ℤ) - a - t) * (r + 1) := by nlinarith
        omega
    rw [hLat, one_mul] at hdiff
    linarith
  · intro heq hndvd
    have hd_ge2 : 2 ≤ d := by
      by_contra hlt2
      have hd1 : d = 1 := by omega
      subst hd1
      exact hndvd ⟨-1, by ring⟩
    have hd_cast : ((d : ℤ) - 2 : ℚ) = ((d - 2 : ℕ) : ℚ) := by
      have : (d : ℤ) - 2 = ((d - 2 : ℕ) : ℤ) := by omega
      exact_mod_cast this
    have hr_cast : ((r : ℚ) + 1) = ((r + 1 : ℕ) : ℚ) := by push_cast; rfl
    rw [hd_cast, hr_cast, floor_rat_div_nat_eq, hn_div, hn_cast] at heq
    have hdiv_d := Nat.div_add_mod (d - 2) (r + 1)
    have hmod_d : (d - 2) % (r + 1) < r + 1 := Nat.mod_lt _ (by omega)
    let t : ℕ := (d - 2) / (r + 1)
    let s : ℕ := (d - 2) % (r + 1)
    have hs_ne_r : s ≠ r := by
      intro hsr
      refine hndvd ⟨t, ?_⟩
      have hd_nat : d = (r + 1) * t + r + 2 := by
        dsimp only [t, s] at hsr ⊢
        omega
      have hd_Z : (d : ℤ) = (r + 1 : ℤ) * t + r + 2 := by exact_mod_cast hd_nat
      linarith
    have hs_le : s ≤ r - 1 := by
      dsimp only [s] at hs_ne_r ⊢
      omega
    have hk_val : (k : ℤ) = ((L : ℤ) - t - 1) * r + (r - s) := by
      have hd_nat : d = (r + 1) * t + s + 2 := by
        dsimp only [t, s]
        omega
      have hd_Z : (d : ℤ) = (r + 1 : ℤ) * t + s + 2 := by exact_mod_cast hd_nat
      have ht_eq : ((d - 2) / (r + 1) : ℕ) = t := rfl
      rw [ht_eq] at heq
      linarith
    have hLt_ge : 1 ≤ L - t := by
      by_contra hlt1
      have hle0 : (L : ℤ) - t ≤ 0 := by omega
      have hmul : ((L : ℤ) - t - 1) * (r : ℤ) ≤ -(r : ℤ) := by nlinarith
      omega
    have htL : t ≤ L := by omega
    have hk_nat : k = r * (L - t - 1) + (r - s) := by
      zify [htL, hLt_ge, (by omega : s ≤ r)]
      linarith
    have hceil_k : (⌈(k : ℚ) / (r : ℚ)⌉ : ℤ) = ((L - t : ℕ) : ℤ) := by
      rw [ceil_rat_div_int_eq hr]
      have hdiv1 : (k + r - 1) / r = L - t := by
        have h1 : k + r - 1 = r * (L - t) + (r - 1 - s) := by
          rw [hk_nat]
          have hLt1 : r * (L - t - 1) + r = r * (L - t) := by
            calc
              r * (L - t - 1) + r = r * (L - t - 1 + 1) := by ring
              _ = r * (L - t) := by rw [Nat.sub_add_cancel hLt_ge]
          omega
        rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      rw [hdiv1]
    rw [hceil_k, hn_cast]
    have hLt_Z : ((L - t : ℕ) : ℤ) = (L : ℤ) - t := by zify [htL]
    rw [hLt_Z]
    linarith

/-- **Xing–Yuan integer impossibility**: for positive integers `n, k, d, r ≥ 1` with
`(r + 1) ∣ n` and `(r + 1 : ℤ) ∣ ((d : ℤ) - 2 - r)`, the LRC Singleton equality
`n - k - ⌈k / r⌉ + 2 = d` cannot hold. -/
theorem not_lrc_singleton_equality_of_dvd_sub_two_sub {n k d r : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hdvd_n : r + 1 ∣ n) (hdvd_d : (r + 1 : ℤ) ∣ ((d : ℤ) - 2 - r)) :
    (n : ℤ) - k - ⌈(k : ℚ) / (r : ℚ)⌉ + 2 ≠ d := by
  intro heq
  have h1 := (guruswami_xing_yuan_parameter_eq_iff hn hk hd hr hdvd_n).1 heq
  rcases hdvd_n with ⟨L, rfl⟩
  have hL1 : 1 ≤ L := by
    by_contra hL0
    have : L = 0 := by omega
    subst this
    omega
  have hn_div : (r + 1) * L / (r + 1) = L := Nat.mul_div_right L (by omega)
  have hn_cast : (((r + 1) * L : ℕ) : ℤ) = (L : ℤ) * (r + 1) := by push_cast; ring
  rcases hdvd_d with ⟨t, ht⟩
  have ht_nonneg : 0 ≤ t := by
    by_contra hlt
    have ht1 : t ≤ -1 := by omega
    have hmul : (r + 1 : ℤ) * t ≤ -(r + 1 : ℤ) := by nlinarith
    have hd1 : d = 1 := by omega
    subst hd1
    have h1' : (L : ℤ) * (r + 1) - k - L =
        (1 : ℤ) - 2 - ⌊((1 : ℤ) - 2 : ℚ) / (r + 1 : ℚ)⌋ := by
      simpa [hn_div, hn_cast] using h1
    have hfl : ⌊((1 : ℤ) - 2 : ℚ) / (r + 1 : ℚ)⌋ = -1 := by
      rw [Int.floor_eq_iff]
      have hrQ : (0 : ℚ) < (r : ℚ) + 1 := by positivity
      exact ⟨(le_div_iff₀ hrQ).mpr (by norm_num),
        (div_lt_iff₀ hrQ).mpr (by norm_num)⟩
    rw [hfl] at h1'
    have hk_nat : k = r * L := by
      have hk_Z : (k : ℤ) = ((r * L : ℕ) : ℤ) := by push_cast; linarith
      exact Int.ofNat.inj hk_Z
    have hceil_k : (⌈(k : ℚ) / (r : ℚ)⌉ : ℤ) = L := by
      rw [ceil_rat_div_int_eq hr, hk_nat]
      have hdiv_k : (r * L + r - 1) / r = L := by
        have h1_eq : r * L + r - 1 = r * L + (r - 1) := by omega
        rw [h1_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      rw [hdiv_k]
    rw [hceil_k, hn_cast] at heq
    have hka : (k : ℤ) = (L : ℤ) * r := by
      have hk_nat' : k = L * r := by rw [hk_nat, mul_comm]
      exact_mod_cast hk_nat'
    have hlin : (L : ℤ) * (r + 1) - (L : ℤ) * r - L + 2 = 2 := by ring
    omega
  lift t to ℕ using ht_nonneg
  have hd_eq : d = (r + 1) * t + r + 2 := by
    have hd_Z : (d : ℤ) = (((r + 1) * t + r + 2 : ℕ) : ℤ) := by push_cast; linarith
    exact Int.ofNat.inj hd_Z
  have hd_cast : ((d : ℤ) - 2 : ℚ) = ((d - 2 : ℕ) : ℚ) := by
    have : (d : ℤ) - 2 = ((d - 2 : ℕ) : ℤ) := by omega
    exact_mod_cast this
  have hr_cast : ((r : ℚ) + 1) = ((r + 1 : ℕ) : ℚ) := by push_cast; rfl
  rw [hd_cast, hr_cast, floor_rat_div_nat_eq, hn_div, hn_cast] at h1
  have hfl : (d - 2) / (r + 1) = t := by
    have h1_eq : d - 2 = (r + 1) * t + r := by omega
    rw [h1_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  rw [hfl] at h1
  have hk_Z : (k : ℤ) = ((L : ℤ) - t - 1) * r := by
    have hd_Z : (d : ℤ) = (r + 1 : ℤ) * t + r + 2 := by exact_mod_cast hd_eq
    linarith
  have hLt_pos : 1 ≤ L - t - 1 := by
    by_contra hle
    have hle0 : (L : ℤ) - t - 1 ≤ 0 := by omega
    have hmul : ((L : ℤ) - t - 1) * (r : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle0 (by positivity)
    omega
  have htL : t + 1 ≤ L := by omega
  have hLt_Z : ((L - t - 1 : ℕ) : ℤ) = (L : ℤ) - t - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp
  have hk_nat : k = r * (L - t - 1) := by
    have hk_Z2 : (k : ℤ) = ((r * (L - t - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, hLt_Z]
      linarith
    exact Int.ofNat.inj hk_Z2
  have hceil_k : (⌈(k : ℚ) / (r : ℚ)⌉ : ℤ) = ((L - t - 1 : ℕ) : ℤ) := by
    rw [ceil_rat_div_int_eq hr, hk_nat]
    have hdiv_k : (r * (L - t - 1) + r - 1) / r = L - t - 1 := by
      have h1_eq : r * (L - t - 1) + r - 1 = r * (L - t - 1) + (r - 1) := by omega
      rw [h1_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    rw [hdiv_k]
  rw [hceil_k, hn_cast, hLt_Z] at heq
  have hd_Z : (d : ℤ) = (r + 1 : ℤ) * t + r + 2 := by exact_mod_cast hd_eq
  linarith

/-- **Xing–Yuan non-existence theorem for optimal LRCs**: if `(r + 1) ∣ Fintype.card ι` and
`(r + 1 : ℤ) ∣ (((C : Set (ι → F)).hammingMinDist : ℤ) - 2 - r)`, then `C` cannot be a
Singleton-optimal LRC of locality `r`. -/
theorem not_isOptimalLRC_of_dvd_sub_two_sub {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {r : ℕ} (hdvd_n : r + 1 ∣ Fintype.card ι)
    (hdvd_d : (r + 1 : ℤ) ∣ (((C : Set (ι → F)).hammingMinDist : ℤ) - 2 - r)) :
    ¬ IsOptimalLRC C r := by
  intro hopt
  rcases (isOptimalLRC_iff_int_eq).mp hopt with ⟨hC, hr1, _, heq⟩
  have hntC : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hk1 : 1 ≤ Module.finrank F C := Module.finrank_pos
  have hnt : (C : Set (ι → F)).Nontrivial := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    exact ⟨0, C.zero_mem, x, hx, hx0.symm⟩
  have hd1 : 1 ≤ (C : Set (ι → F)).hammingMinDist := Set.hammingMinDist_pos_iff.mpr hnt
  have hn1 : 1 ≤ Fintype.card ι := by
    by_contra hn0
    have hc0 : Fintype.card ι = 0 := by omega
    have hsub : Subsingleton (ι → F) := ⟨fun f g ↦ funext fun i ↦
      absurd (Fintype.card_pos_iff.mpr ⟨i⟩) (by omega)⟩
    have : Subsingleton C := inferInstance
    exact hC Submodule.eq_bot_of_subsingleton
  exact not_lrc_singleton_equality_of_dvd_sub_two_sub hn1 hk1 hd1 hr1 hdvd_n hdvd_d heq.symm

end ParameterIdentities

/-! ### 4. Finite-Field Spread Cardinality on `Fin m → F` -/

section FiniteSpreadCardinality

/-- **Bu's spread existence and cardinality formula**: over any finite field `F` of cardinality `q`,
if `1 ≤ t` and `t ∣ m`, there exists a `(t - 1)`-spread `S` of `Fin m → F` (a family of
pairwise disjoint `t`-dimensional subspaces partitioning nonzero vectors) of cardinality
`(q ^ m - 1) / (q ^ t - 1)`. -/
theorem exists_isSpread_fin_ncard_eq (F : Type*) [Field F] [Fintype F] {t m : ℕ}
    (ht : 1 ≤ t) (hdvd : t ∣ m) :
    ∃ S : Set (Submodule F (Fin m → F)),
      Projectivization.IsSpread t S ∧
        S.ncard = (Fintype.card F ^ m - 1) / (Fintype.card F ^ t - 1) := by
  have hdvd' : t ∣ Module.finrank F (Fin m → F) := by
    simpa [Module.finrank_pi_fintype, Module.finrank_self] using hdvd
  obtain ⟨S, hS⟩ := Projectivization.exists_isSpread_of_dvd (F := F) (V := Fin m → F) ht hdvd'
  have hmul := (Projectivization.isSpread_iff_ncard_mul_eq (F := F) (V := Fin m → F) hS.1).mp hS
  rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at hmul
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hqt : 0 < Fintype.card F ^ t - 1 := by
    have : 1 < Fintype.card F ^ t := one_lt_pow₀ hq (by omega)
    omega
  refine ⟨S, hS, ?_⟩
  rw [← hmul, Nat.mul_div_cancel _ hqt]

/-- **Existence of a `2`-spread of `Fin 4 → F` of cardinality `q ^ 2 + 1`**: over any finite
field `F` of cardinality `q`, there exists a family of `q ^ 2 + 1` pairwise disjoint `2`-dimensional
subspaces of `Fin 4 → F` covering every nonzero vector. -/
theorem exists_two_spread_fin_four (F : Type*) [Field F] [Fintype F] :
    ∃ S : Set (Submodule F (Fin 4 → F)),
      Projectivization.IsSpread 2 S ∧ S.ncard = Fintype.card F ^ 2 + 1 := by
  obtain ⟨S, hS, hcard⟩ := exists_isSpread_fin_ncard_eq F (t := 2) (m := 4) (by omega) (by decide)
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hq2 : 0 < Fintype.card F ^ 2 - 1 := by
    have : 1 < Fintype.card F ^ 2 := one_lt_pow₀ hq (by omega)
    omega
  have hdiv : (Fintype.card F ^ 4 - 1) / (Fintype.card F ^ 2 - 1) = Fintype.card F ^ 2 + 1 := by
    have hprod : (Fintype.card F ^ 2 + 1) * (Fintype.card F ^ 2 - 1) = Fintype.card F ^ 4 - 1 := by
      zify [Nat.one_le_pow 2 (Fintype.card F) (by omega),
        Nat.one_le_pow 4 (Fintype.card F) (by omega)]
      ring
    rw [← hprod, Nat.mul_div_cancel _ hq2]
  exact ⟨S, hS, hcard.trans hdiv⟩

end FiniteSpreadCardinality

/-! ### 5. Non-Vacuity Witness -/

/-- Non-vacuity witness on `Fin 6 → ZMod 2`: the `[6, 3, 2]_2` block-parity code constructed from
`disjointRepairParityMatrixFin 2 2 1` has disjoint repair groups of locality `2`, dimension `3`,
and does not attain the Singleton-optimal equality at distance `3` (matching Xing–Yuan's
criterion since `3 ∣ (3 - 2 - 2)`). -/
example :
    ∃ B : Fin 2 → Fin 2 → (Fin 1 → ZMod 2),
      HasDisjointRepairGroups (disjointRepairParityMatrixFin 2 2 1 B).checkedBy 2 ∧
      HasCoordinateRepairGroups (disjointRepairParityMatrixFin 2 2 1 B).checkedBy 2 ∧
      ¬ IsOptimalLRC (disjointRepairParityMatrixFin 2 2 1 B).checkedBy 2 := by
  let B : Fin 2 → Fin 2 → (Fin 1 → ZMod 2) := fun t a _ ↦ if t = 0 ∧ a = 0 then 1 else 0
  let H := disjointRepairParityMatrixFin 2 2 1 B
  have hdisj : HasDisjointRepairGroups H.checkedBy 2 :=
    hasDisjointRepairGroups_checkedBy_disjointRepairParityMatrixFin 2 2 1 B
  refine ⟨B, hdisj,
    (hasCoordinateRepairGroups_iff_hasBoundedLocality H.checkedBy 2).mpr
      hdisj.isLocallyRepairable.hasBoundedLocality,
    fun hopt ↦ ?_⟩
  have hdim_le : Module.finrank (ZMod 2) H.checkedBy ≤ 3 := by
    have hrk := Matrix.finrank_checkedBy H
    have hrank_ge : 3 ≤ H.rank := by
      have hsub : LinearIndependent (ZMod 2) H.row := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 := congrFun hc (finProdFinEquiv (0, 2))
        have h1 := congrFun hc (finProdFinEquiv (1, 2))
        have h2 := congrFun hc (finProdFinEquiv (0, 0))
        simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
          Pi.zero_apply] at h0 h1 h2
        rw [Fin.sum_univ_three] at h0 h1 h2
        change c 0 * H 0 (finProdFinEquiv (0, 2)) + c 1 * H 1 (finProdFinEquiv (0, 2)) +
          c 2 * H 2 (finProdFinEquiv (0, 2)) = 0 at h0
        change c 0 * H 0 (finProdFinEquiv (1, 2)) + c 1 * H 1 (finProdFinEquiv (1, 2)) +
          c 2 * H 2 (finProdFinEquiv (1, 2)) = 0 at h1
        change c 0 * H 0 (finProdFinEquiv (0, 0)) + c 1 * H 1 (finProdFinEquiv (0, 0)) +
          c 2 * H 2 (finProdFinEquiv (0, 0)) = 0 at h2
        have hm00 : H 0 (finProdFinEquiv (0, 2)) = 1 := by decide
        have hm10 : H 1 (finProdFinEquiv (0, 2)) = 0 := by decide
        have hm20 : H 2 (finProdFinEquiv (0, 2)) = 0 := by decide
        have hm01 : H 0 (finProdFinEquiv (1, 2)) = 0 := by decide
        have hm11 : H 1 (finProdFinEquiv (1, 2)) = 1 := by decide
        have hm21 : H 2 (finProdFinEquiv (1, 2)) = 0 := by decide
        have hm02 : H 0 (finProdFinEquiv (0, 0)) = 1 := by decide
        have hm12 : H 1 (finProdFinEquiv (0, 0)) = 0 := by decide
        have hm22 : H 2 (finProdFinEquiv (0, 0)) = 1 := by decide
        rw [hm00, hm10, hm20] at h0
        rw [hm01, hm11, hm21] at h1
        rw [hm02, hm12, hm22] at h2
        have hc0 : c 0 = 0 := by simpa using h0
        have hc1 : c 1 = 0 := by simpa using h1
        have hc2 : c 2 = 0 := by simpa [hc0] using h2
        intro i
        fin_cases i
        · exact hc0
        · exact hc1
        · exact hc2
      rw [← Matrix.finrank_span_range_row, finrank_span_eq_card hsub]
      simp
    simp only [Fintype.card_fin] at hrk
    omega
  let w : Fin 6 → ZMod 2 := fun j ↦ if j = 3 ∨ j = 4 then 1 else 0
  have hwC : w ∈ H.checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    ext i
    fin_cases i <;> decide
  have hw0 : w ≠ 0 := by
    intro h
    have h3 : w 3 = 0 := congrFun h 3
    simp [w] at h3
  have hwt_le : hammingNorm w ≤ 2 := by
    have hsub : wordSupport w ⊆ ({3, 4} : Finset (Fin 6)) := by
      intro j hj
      have hj0 : w j ≠ 0 := mem_wordSupport.mp hj
      by_cases h3 : j = 3
      · simp [h3]
      · by_cases h4 : j = 4
        · simp [h4]
        · simp [w, h3, h4] at hj0
    rw [← card_wordSupport]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hd_le : (H.checkedBy : Set (Fin 6 → ZMod 2)).hammingMinDist ≤ 2 :=
    (Set.hammingMinDist_le_hammingNorm H.checkedBy.zero_mem hwC hw0).trans hwt_le
  rcases (isOptimalLRC_def H.checkedBy 2).mp hopt with ⟨_, _, _, heq⟩
  simp only [Fintype.card_fin] at hd_le heq
  have hceil : ⌈(Module.finrank (ZMod 2) H.checkedBy : ℚ) / ((2 : ℕ) : ℚ)⌉₊ =
      (Module.finrank (ZMod 2) H.checkedBy + 1) / 2 :=
    ceil_rat_div_eq _ (by decide)
  rw [hceil] at heq
  omega

end InformationTheory
