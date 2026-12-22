module

public import PaperLib.MeasureTheory.Constructions.SuslinSpace
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Regular

import Mathlib.Analysis.Real.Cardinality
import TauCeti.MeasureTheory.MeasurableSpace.Analytic
import TauCeti.Topology.Instances.NatNat

/-!
# Borel Products, Radon Measures, Souslin Images, and Characteristic Uniqueness on Suslin Spaces

This module develops foundational Borel, Radon, universal-measurability, and Fourier-uniqueness
infrastructure on Suslin topological spaces (`MeasureTheory.IsSuslinSpace`):

1. **Borel product coincidence**: on binary and countable products of Suslin spaces (and more
   generally whenever the product topology is hereditarily Lindelöf), every open set is a
   countable union of open coordinate rectangles or finite-cylinder rectangles, so the product
   Borel $\sigma$-algebra coincides with the product $\sigma$-algebra.
2. **Coarser Hausdorff Borel coincidence**: if a Suslin topology is refined over a Hausdorff
   topology, both topologies induce the same Borel $\sigma$-algebra (via Suslin's separation
   theorem $\boldsymbol{\Delta}^1_1 = \mathbf{Borel}$); in particular, every continuous injection
   from a Suslin space into a Hausdorff space induces a Borel-comap identity.
3. **Radon property and continuous pushforwards**: every finite Borel measure on a Suslin space is
   inner regular with respect to compact sets, regular, and outer regular; continuous pushforwards
   preserve inner regularity (from any `OpensMeasurableSpace` into any `BorelSpace`) and
   regularity (for finite measures into Hausdorff Borel spaces).
4. **Souslin image measurability and pushforward measurability**: analytic sets in Hausdorff
   spaces are null-measurable with respect to every locally finite measure (via Lindelöf open
   exhaustion to a $\sigma$-finite restriction); Borel images of Suslin spaces under continuous maps
   into Hausdorff spaces are null-measurable for both $s$-finite and locally finite measures; and
   any function whose composition with a continuous map from a Suslin Borel space is null-measurable
   is null-measurable (and a.e.-measurable into countably generated targets) under the pushforward.
5. **Characteristic function uniqueness on Suslin Hausdorff real TVSs**: two finite Borel
   measures on a Suslin Hausdorff real topological vector space whose dual-exponential integrals
   (or `charFunDual` in the normed setting) agree on a point-separating linear subspace of
   `StrongDual ℝ X` (or on all of `StrongDual ℝ X` under `[SeparatingDual ℝ X]`) must coincide.
6. **Positive and negative witnesses**: concrete witnesses on $\mathbb{R}$, $\mathbb{R} \times
   \mathbb{R}$, and $\mathbb{N} \to \mathbb{R}$, together with sharp counterexamples (Nedoma's
   pathology on discrete $\{0, 1\}^{\mathbb{N}^{\mathbb{N}}}$, non-null-measurability for
   non-Suslin counting pushforwards, and non-uniqueness for non-separating dual subspaces).

## Main declarations

- `MeasureTheory.borel_prod_eq_of_hereditarilyLindelofSpace`,
  `MeasureTheory.borel_prod_eq_of_isSuslinSpace`, `BorelSpace.prod_of_isSuslinSpace`,
  `OpensMeasurableSpace.prod_of_isSuslinSpace`,
  `MeasureTheory.borel_pi_eq_of_hereditarilyLindelofSpace`,
  `MeasureTheory.borel_pi_eq_of_isSuslinSpace`, `BorelSpace.pi_of_isSuslinSpace`,
  `OpensMeasurableSpace.pi_of_isSuslinSpace`: binary and countable Borel product coincidences.
- `MeasureTheory.borel_eq_of_le_t2_of_isSuslinSpace`,
  `MeasureTheory.borel_eq_comap_of_continuous_injective_of_isSuslinSpace`: coarser Hausdorff
  Borel coincidence and continuous-injection Borel-comap theorem.
- `MeasureTheory.IsSuslinSpace.innerRegular_of_isFiniteMeasure`,
  `MeasureTheory.IsSuslinSpace.regular_of_isFiniteMeasure`,
  `MeasureTheory.IsSuslinSpace.outerRegular_of_isFiniteMeasure`,
  `MeasureTheory.Measure.innerRegular_map_of_continuous`,
  `MeasureTheory.Measure.regular_map_of_continuous`,
  `MeasureTheory.Measure.outerRegular_map_of_continuous`: Radon regularity on Suslin spaces and
  preservation under continuous pushforwards.
- `MeasureTheory.AnalyticSet.isLindelof`,
  `MeasureTheory.AnalyticSet.nullMeasurableSet_of_isLocallyFiniteMeasure`,
  `MeasurableSet.analyticSet_image_of_continuous_of_isSuslinSpace`,
  `MeasurableSet.nullMeasurableSet_image_of_continuous_of_isSuslinSpace`,
  `MeasurableSet.nullMeasurableSet_image_of_continuous_locallyFinite`,
  `MeasureTheory.NullMeasurable.of_comp_continuous_of_isSuslinSpace`,
  `MeasureTheory.AEMeasurable.of_comp_continuous_of_isSuslinSpace`: Souslin image universal
  measurability and pushforward measurability.
- `MeasureTheory.Measure.ext_of_integral_exp_dual_separating_of_isSuslinSpace`,
  `MeasureTheory.Measure.ext_of_integral_exp_dual_of_isSuslinSpace`,
  `MeasureTheory.Measure.ext_of_charFunDual_separating_of_isSuslinSpace`,
  `MeasureTheory.Measure.ext_of_charFunDual_of_isSuslinSpace`: characteristic function uniqueness
  on Suslin Hausdorff real topological vector spaces and Suslin normed spaces.
- `MeasureTheory.borel_prod_eq_real`, `MeasureTheory.borel_prod_ne_discrete_cantor_baire`,
  `MeasureTheory.nullMeasurable_of_comp_real_witness`,
  `MeasureTheory.exists_not_nullMeasurable_of_comp_discrete_real`,
  `MeasureTheory.exists_measure_eq_of_charFunDual_real`,
  `MeasureTheory.exists_measure_eq_of_integral_exp_dual_pi_real`,
  `MeasureTheory.exists_ne_measure_eq_charFunDual_nonseparating_prod_real`: positive and
  negative witnesses.

## References

* Jobst Ziebell, *$\theta$-splitting Densities and Reflection Positivity*, arXiv:2308.01051
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function Filter Topology TopologicalSpace
open scoped ENNReal BoundedContinuousFunction

namespace MeasureTheory

section BorelProducts

private lemma prod_borel_le_borel_prod (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    @Prod.instMeasurableSpace X Y (borel X) (borel Y) ≤ borel (X × Y) := by
  refine sup_le ?_ ?_
  · exact MeasurableSpace.comap_le_iff_le_map.mpr continuous_fst.borel_measurable
  · exact MeasurableSpace.comap_le_iff_le_map.mpr continuous_snd.borel_measurable

private lemma pi_borel_le_borel_pi (ι : Type*) (X : ι → Type*)
    [∀ i, TopologicalSpace (X i)] :
    @MeasurableSpace.pi ι X (fun i ↦ borel (X i)) ≤ borel (∀ i, X i) :=
  iSup_le fun i ↦
    MeasurableSpace.comap_le_iff_le_map.mpr (continuous_apply i).borel_measurable

/-- If the product topology on $X \times Y$ is hereditarily Lindelöf, then the Borel
$\sigma$-algebra $\mathcal{B}(X \times Y)$ coincides with the product $\sigma$-algebra
$\mathcal{B}(X) \otimes \mathcal{B}(Y)$. -/
theorem borel_prod_eq_of_hereditarilyLindelofSpace (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] [HereditarilyLindelofSpace (X × Y)] :
    borel (X × Y) = @Prod.instMeasurableSpace X Y (borel X) (borel Y) := by
  refine le_antisymm ?_ (prod_borel_le_borel_prod X Y)
  let mProd : MeasurableSpace (X × Y) := @Prod.instMeasurableSpace X Y (borel X) (borel Y)
  refine MeasurableSpace.generateFrom_le fun W hW ↦ ?_
  have hex : ∀ p : W, ∃ R : Set X × Set Y,
      IsOpen R.1 ∧ IsOpen R.2 ∧ p.val ∈ R.1 ×ˢ R.2 ∧ R.1 ×ˢ R.2 ⊆ W := by
    rintro ⟨⟨x, y⟩, hp⟩
    obtain ⟨U, V, hU, hV, hx, hy, hsub⟩ := isOpen_prod_iff.mp hW x y hp
    exact ⟨(U, V), hU, hV, ⟨hx, hy⟩, hsub⟩
  choose R hR₁ hR₂ hRmem hRsub using hex
  have hcov : W ⊆ ⋃ p : W, (R p).1 ×ˢ (R p).2 := fun q hq ↦
    mem_iUnion.mpr ⟨⟨q, hq⟩, hRmem ⟨q, hq⟩⟩
  obtain ⟨t, ht_count, ht_cov⟩ :=
    (HereditarilyLindelofSpace.isLindelof W).elim_countable_subcover
      (fun p : W ↦ (R p).1 ×ˢ (R p).2) (fun p ↦ (hR₁ p).prod (hR₂ p)) hcov
  have hW_eq : W = ⋃ p ∈ t, (R p).1 ×ˢ (R p).2 :=
    Subset.antisymm ht_cov (iUnion₂_subset fun p _ ↦ hRsub p)
  rw [hW_eq]
  refine @MeasurableSet.biUnion _ _ mProd _ _ ht_count fun p _ ↦ ?_
  have hU_meas : @MeasurableSet X (borel X) (R p).1 :=
    MeasurableSpace.measurableSet_generateFrom (hR₁ p)
  have hV_meas : @MeasurableSet Y (borel Y) (R p).2 :=
    MeasurableSpace.measurableSet_generateFrom (hR₂ p)
  exact @MeasurableSet.prod X Y (borel X) (borel Y) _ _ hU_meas hV_meas

/-- For any two Suslin topological spaces $X$ and $Y$, the Borel $\sigma$-algebra
$\mathcal{B}(X \times Y)$ coincides with the product $\sigma$-algebra
$\mathcal{B}(X) \otimes \mathcal{B}(Y)$. -/
theorem borel_prod_eq_of_isSuslinSpace (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [IsSuslinSpace X] [IsSuslinSpace Y] :
    borel (X × Y) = @Prod.instMeasurableSpace X Y (borel X) (borel Y) :=
  borel_prod_eq_of_hereditarilyLindelofSpace X Y

/-- If an arbitrary product $\prod_{i \in \iota} X_i$ is hereditarily Lindelöf in the product
topology, then its Borel $\sigma$-algebra coincides with the product $\sigma$-algebra
$\bigotimes_{i \in \iota} \mathcal{B}(X_i)$. -/
theorem borel_pi_eq_of_hereditarilyLindelofSpace (ι : Type*) (X : ι → Type*)
    [∀ i, TopologicalSpace (X i)] [HereditarilyLindelofSpace (∀ i, X i)] :
    borel (∀ i, X i) = @MeasurableSpace.pi ι X (fun i ↦ borel (X i)) := by
  refine le_antisymm ?_ (pi_borel_le_borel_pi ι X)
  let mPi : MeasurableSpace (∀ i, X i) := @MeasurableSpace.pi ι X (fun i ↦ borel (X i))
  refine MeasurableSpace.generateFrom_le fun W hW ↦ ?_
  have hex : ∀ x : W, ∃ D : Σ I : Finset ι, (∀ i, Set (X i)),
      (∀ i ∈ D.1, IsOpen (D.2 i)) ∧ x.val ∈ Set.pi (D.1 : Set ι) D.2 ∧
        Set.pi (D.1 : Set ι) D.2 ⊆ W := by
    rintro ⟨x, hx⟩
    have hmem : W ∈ 𝓝 x := hW.mem_nhds hx
    rw [nhds_pi, Filter.mem_pi'] at hmem
    obtain ⟨I, t, ht_nhds, ht_sub⟩ := hmem
    refine ⟨⟨I, fun i ↦ interior (t i)⟩, fun i _ ↦ isOpen_interior, fun i _ ↦ ?_,
      (Set.pi_mono fun i _ ↦ interior_subset).trans ht_sub⟩
    exact mem_interior_iff_mem_nhds.mpr (ht_nhds i)
  choose D hD_open hD_mem hD_sub using hex
  have hR_open : ∀ x : W, IsOpen (Set.pi ((D x).1 : Set ι) (D x).2) := fun x ↦
    isOpen_set_pi (D x).1.finite_toSet fun i hi ↦ hD_open x i hi
  have hcov : W ⊆ ⋃ x : W, Set.pi ((D x).1 : Set ι) (D x).2 := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hD_mem ⟨x, hx⟩⟩
  obtain ⟨t, ht_count, ht_cov⟩ :=
    (HereditarilyLindelofSpace.isLindelof W).elim_countable_subcover
      (fun x : W ↦ Set.pi ((D x).1 : Set ι) (D x).2) hR_open hcov
  have hW_eq : W = ⋃ x ∈ t, Set.pi ((D x).1 : Set ι) (D x).2 :=
    Subset.antisymm ht_cov (iUnion₂_subset fun x _ ↦ hD_sub x)
  rw [hW_eq]
  refine @MeasurableSet.biUnion _ _ mPi _ _ ht_count fun x _ ↦ ?_
  refine @MeasurableSet.pi ι X (fun i ↦ borel (X i)) _ _ ((D x).1.countable_toSet) fun i hi ↦ ?_
  exact MeasurableSpace.measurableSet_generateFrom (hD_open x i hi)

/-- For any countable family $(X_i)_{i \in \iota}$ of Suslin spaces, the Borel $\sigma$-algebra
$\mathcal{B}(\prod_{i \in \iota} X_i)$ coincides with the product $\sigma$-algebra
$\bigotimes_{i \in \iota} \mathcal{B}(X_i)$. -/
theorem borel_pi_eq_of_isSuslinSpace (ι : Type*) [Countable ι] (X : ι → Type*)
    [∀ i, TopologicalSpace (X i)] [∀ i, IsSuslinSpace (X i)] :
    borel (∀ i, X i) = @MeasurableSpace.pi ι X (fun i ↦ borel (X i)) :=
  borel_pi_eq_of_hereditarilyLindelofSpace ι X

end BorelProducts

end MeasureTheory

section BorelProductSpaces

open MeasureTheory

namespace BorelSpace

/-- The product of two Suslin Borel spaces is a Borel space. -/
theorem prod_of_isSuslinSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [IsSuslinSpace X] [IsSuslinSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] :
    BorelSpace (X × Y) := by
  refine ⟨?_⟩
  have hX : (‹MeasurableSpace X›) = borel X := BorelSpace.measurable_eq
  have hY : (‹MeasurableSpace Y›) = borel Y := BorelSpace.measurable_eq
  have hprod : (Prod.instMeasurableSpace : MeasurableSpace (X × Y)) =
      @Prod.instMeasurableSpace X Y (borel X) (borel Y) := by
    rw [hX, hY]
  exact hprod.trans (borel_prod_eq_of_isSuslinSpace X Y).symm

/-- Any countable product of Suslin Borel spaces is a Borel space. -/
theorem pi_of_isSuslinSpace {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, IsSuslinSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] :
    BorelSpace (∀ i, X i) := by
  refine ⟨?_⟩
  have hpi : (MeasurableSpace.pi : MeasurableSpace (∀ i, X i)) =
      @MeasurableSpace.pi ι X (fun i ↦ borel (X i)) := by
    refine iSup_congr fun i ↦ ?_
    rw [@BorelSpace.measurable_eq (X i) _ _ _]
  exact hpi.trans (borel_pi_eq_of_isSuslinSpace ι X).symm

end BorelSpace

namespace OpensMeasurableSpace

/-- The product of two Suslin spaces with measurable open sets has measurable open sets. -/
theorem prod_of_isSuslinSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [IsSuslinSpace X] [IsSuslinSpace Y] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace Y] :
    OpensMeasurableSpace (X × Y) := by
  refine ⟨(borel_prod_eq_of_isSuslinSpace X Y).le.trans ?_⟩
  exact sup_le_sup (MeasurableSpace.comap_mono OpensMeasurableSpace.borel_le)
    (MeasurableSpace.comap_mono OpensMeasurableSpace.borel_le)

/-- Any countable product of Suslin spaces with measurable open sets has measurable open sets. -/
theorem pi_of_isSuslinSpace {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, IsSuslinSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, OpensMeasurableSpace (X i)] :
    OpensMeasurableSpace (∀ i, X i) := by
  refine ⟨(borel_pi_eq_of_isSuslinSpace ι X).le.trans ?_⟩
  exact iSup_mono fun i ↦ MeasurableSpace.comap_mono OpensMeasurableSpace.borel_le

end OpensMeasurableSpace

end BorelProductSpaces

namespace MeasureTheory

section CoarserHausdorffBorel

/-- **Coarser Hausdorff Borel coincidence on Suslin spaces**: if $t_{\mathrm{fine}} \le
t_{\mathrm{coarse}}$ on $X$, $(X, t_{\mathrm{fine}})$ is a Suslin space, and
$(X, t_{\mathrm{coarse}})$ is Hausdorff, then both topologies generate the same Borel
$\sigma$-algebra. -/
theorem borel_eq_of_le_t2_of_isSuslinSpace {X : Type*}
    {t_fine t_coarse : TopologicalSpace X} (hle : t_fine ≤ t_coarse)
    (hS : @IsSuslinSpace X t_fine) (hT2 : @T2Space X t_coarse) :
    @borel X t_fine = @borel X t_coarse := by
  refine le_antisymm ?_ (borel_anti hle)
  refine MeasurableSpace.generateFrom_le fun U (hU : @IsOpen X t_fine U) ↦ ?_
  have hU_suslin : @IsSuslinSpace U (@instTopologicalSpaceSubtype X _ t_fine) :=
    @IsOpen.isSuslinSpace X t_fine hS U hU
  have hUc_suslin : @IsSuslinSpace (Uᶜ : Set X) (@instTopologicalSpaceSubtype X _ t_fine) :=
    @IsClosed.isSuslinSpace X t_fine hS Uᶜ (@IsOpen.isClosed_compl X t_fine U hU)
  have hU_ana_fine : @AnalyticSet X t_fine U :=
    @IsSuslinSpace.analyticSet X t_fine U hU_suslin
  have hUc_ana_fine : @AnalyticSet X t_fine Uᶜ :=
    @IsSuslinSpace.analyticSet X t_fine Uᶜ hUc_suslin
  have hid : @Continuous X X t_fine t_coarse id := continuous_id_of_le hle
  have hU_ana : @AnalyticSet X t_coarse U := by
    have h := @AnalyticSet.image_of_continuous X t_fine X t_coarse U hU_ana_fine id hid
    rwa [Set.image_id] at h
  have hUc_ana : @AnalyticSet X t_coarse Uᶜ := by
    have h := @AnalyticSet.image_of_continuous X t_fine X t_coarse Uᶜ hUc_ana_fine id hid
    rwa [Set.image_id] at h
  exact @AnalyticSet.measurableSet_of_compl X t_coarse hT2 (@borel X t_coarse)
    (@OpensMeasurableSpace.mk X t_coarse (@borel X t_coarse) le_rfl) U hU_ana hUc_ana

/-- Every continuous injection $f : X \to Y$ from a Suslin space $X$ into a Hausdorff space $Y$
pulls back the Borel $\sigma$-algebra $\mathcal{B}(Y)$ onto the full Borel $\sigma$-algebra
$\mathcal{B}(X)$. -/
theorem borel_eq_comap_of_continuous_injective_of_isSuslinSpace {X Y : Type*}
    [tX : TopologicalSpace X] [tY : TopologicalSpace Y] [hS : IsSuslinSpace X] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (hinj : Injective f) :
    borel X = (borel Y).comap f := by
  let t_coarse : TopologicalSpace X := tY.induced f
  have hle : tX ≤ t_coarse := continuous_iff_le_induced.mp hf
  have hT2 : @T2Space X t_coarse :=
    ⟨fun {x y} hxy ↦ by
      obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation (hinj.ne hxy)
      exact ⟨f ⁻¹' u, f ⁻¹' v, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, hxu, hyv, huv.preimage f⟩⟩
  exact (borel_eq_of_le_t2_of_isSuslinSpace hle hS hT2).trans (@borel_comap X Y f tY)

end CoarserHausdorffBorel

section SuslinRadonMeasures

namespace IsSuslinSpace

/-- **Radon inner regularity on Suslin spaces**: every finite Borel measure on a Suslin space $X$
is inner regular with respect to compact sets. -/
instance (priority := 50) innerRegular_of_isFiniteMeasure {X : Type*} [TopologicalSpace X]
    [IsSuslinSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    μ.InnerRegular := by
  refine ⟨fun B hB r hr ↦ ?_⟩
  have hB_ne : B.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty, measure_empty] at hr
    exact not_lt_zero hr
  have : IsSuslinSpace B := hB.isSuslinSpace
  have : Nonempty B := hB_ne.to_subtype
  obtain ⟨g₀, hg₀_cont, hg₀_surj⟩ := IsSuslinSpace.exists_nat_nat_continuous_surjective B
  let g : (ℕ → ℕ) → X := fun α ↦ (g₀ α : X)
  have hg_cont : Continuous g := continuous_subtypeVal.comp hg₀_cont
  have hg_range : range g = B := by
    ext x
    simp only [g, mem_range]
    exact ⟨fun ⟨α, hα⟩ ↦ hα ▸ (g₀ α).property,
      fun hx ↦ let ⟨α, hα⟩ := hg₀_surj ⟨x, hx⟩; ⟨α, congrArg Subtype.val hα⟩⟩
  obtain ⟨c, hrc, hcB⟩ := exists_between hr
  rw [← hg_range] at hcB
  have hstep : ∀ (n : ℕ) (S : Set (ℕ → ℕ)), c < μ (g '' S) →
      ∃ m : ℕ, c < μ (g '' (S ∩ {α : ℕ → ℕ | α n ≤ m})) := by
    intro n S hS
    have hmono : Monotone fun m : ℕ ↦ g '' (S ∩ {α : ℕ → ℕ | α n ≤ m}) := fun m₁ m₂ hm ↦
      image_mono (inter_subset_inter_right S fun _ hα ↦ hα.trans hm)
    have hunion : (⋃ m : ℕ, g '' (S ∩ {α : ℕ → ℕ | α n ≤ m})) = g '' S := by
      rw [← image_iUnion, ← inter_iUnion,
        iUnion_eq_univ_iff.mpr fun α ↦ ⟨α n, show α n ≤ α n from le_rfl⟩, inter_univ]
    rw [← hunion, hmono.measure_iUnion, lt_iSup_iff] at hS
    exact hS
  classical
  let nextBound : ℕ → Set (ℕ → ℕ) → ℕ := fun n T ↦
    if h : c < μ (g '' T) then (hstep n T h).choose else 0
  let S : ℕ → Set (ℕ → ℕ) :=
    fun r ↦ Nat.rec Set.univ (fun k Sk ↦ Sk ∩ {α : ℕ → ℕ | α k ≤ nextBound k Sk}) r
  let M : ℕ → ℕ := fun r ↦ nextBound r (S r)
  have hS_succ : ∀ r, S (r + 1) = S r ∩ {α : ℕ → ℕ | α r ≤ M r} := fun _ ↦ rfl
  have hS_eq : ∀ r, S r = {α : ℕ → ℕ | ∀ i < r, α i ≤ M i} := by
    intro r
    induction r with
    | zero => simp [S]
    | succ r ih =>
      ext α
      simp only [hS_succ, ih, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨h₁, h₂⟩ i hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h₁ i) (· ▸ h₂),
        fun h ↦ ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h r (Nat.lt_succ_self r)⟩⟩
  have hS_lt : ∀ r, c < μ (g '' S r) := by
    intro r
    induction r with
    | zero => simpa [S, image_univ] using hcB
    | succ r ih =>
      rw [hS_succ]
      have hd : nextBound r (S r) = (hstep r (S r) ih).choose :=
        dite_eq_left_of_eq_true (eq_true ih)
      simpa [M, hd] using (hstep r (S r) ih).choose_spec
  let K₀ : Set (ℕ → ℕ) := Set.Iic M
  have hK₀_eq : K₀ = Set.univ.pi (fun i ↦ Set.Iic (M i)) := by
    ext α
    simp [K₀, Pi.le_def]
  have hK₀_compact : IsCompact K₀ := by
    rw [hK₀_eq]
    exact isCompact_univ_pi fun i ↦ (finite_Iic (M i)).isCompact
  let K : Set X := g '' K₀
  have hK_compact : IsCompact K := hK₀_compact.image hg_cont
  have hK_sub : K ⊆ B := (image_subset_range g K₀).trans_eq hg_range
  have hK_eq_iInter : K = ⋂ r : ℕ, closure (g '' S r) := by
    refine Subset.antisymm (subset_iInter fun r ↦ ?_) ?_
    · rintro _ ⟨α, hαK₀, rfl⟩
      exact subset_closure ⟨α, (hS_eq r).symm ▸ fun i _ ↦ hαK₀ i, rfl⟩
    · have hsub := TauCeti.iInter_closure_image_subset_image_Iic hg_cont M
      simpa only [← hS_eq, K, K₀] using hsub
  have hanti : Antitone fun r : ℕ ↦ closure (g '' S r) :=
    antitone_nat_of_succ_le fun r ↦
      closure_mono (image_mono (by rw [hS_succ]; exact inter_subset_left))
  have hmeas : ∀ r : ℕ, NullMeasurableSet (closure (g '' S r)) μ := fun _ ↦
    isClosed_closure.nullMeasurableSet
  have hc_le : c ≤ μ K := by
    rw [hK_eq_iInter, hanti.measure_iInter hmeas ⟨0, measure_ne_top μ _⟩]
    exact le_iInf fun r ↦ (hS_lt r).le.trans (measure_mono subset_closure)
  exact ⟨K, hK_sub, hK_compact, hrc.trans_le hc_le⟩

/-- Every finite Borel measure on a Suslin space is regular. -/
instance (priority := 50) regular_of_isFiniteMeasure {X : Type*} [TopologicalSpace X]
    [IsSuslinSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    μ.Regular := by
  have : μ.InnerRegular := innerRegular_of_isFiniteMeasure μ
  infer_instance

/-- Every finite Borel measure on a Suslin space is outer regular. -/
theorem outerRegular_of_isFiniteMeasure {X : Type*} [TopologicalSpace X] [IsSuslinSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    μ.OuterRegular := by
  have : μ.Regular := regular_of_isFiniteMeasure μ
  infer_instance

end IsSuslinSpace

namespace Measure

/-- Pushforward of an inner regular measure along a continuous map from a space with measurable
open sets to a Borel space is inner regular. -/
theorem innerRegular_map_of_continuous {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [h : μ.InnerRegular] {f : X → Y} (hf : Continuous f) :
    (μ.map f).InnerRegular :=
  ⟨InnerRegularWRT.map h.innerRegular hf.aemeasurable (fun _ hs ↦ hf.measurable hs)
    (fun _ hK ↦ hK.image hf) (fun _ hs ↦ hs)⟩

/-- Pushforward of a finite inner regular measure along a continuous map from a space with
measurable open sets into a Hausdorff Borel space is regular. -/
theorem regular_map_of_continuous {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegular] {f : X → Y} (hf : Continuous f) :
    (μ.map f).Regular := by
  have : (μ.map f).InnerRegular := innerRegular_map_of_continuous μ hf
  infer_instance

/-- Pushforward of a finite inner regular measure along a continuous map from a space with
measurable open sets into a Hausdorff Borel space is outer regular. -/
theorem outerRegular_map_of_continuous {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegular] {f : X → Y} (hf : Continuous f) :
    (μ.map f).OuterRegular := by
  have : (μ.map f).Regular := regular_map_of_continuous μ hf
  infer_instance

end Measure

end SuslinRadonMeasures

section SouslinImageAndPushforward

/-- Every analytic subset of a topological space is Lindelöf. -/
theorem AnalyticSet.isLindelof {X : Type*} [TopologicalSpace X] {S : Set X} (hS : AnalyticSet S) :
    IsLindelof S := by
  obtain ⟨P, tP, hPol, f, hf_cont, rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp hS
  let _ : TopologicalSpace P := tP
  exact @isLindelof_range P X tP _ _ f hf_cont

/-- Every analytic subset of a Hausdorff space with measurable open sets is null-measurable with
respect to every locally finite measure. -/
theorem AnalyticSet.nullMeasurableSet_of_isLocallyFiniteMeasure {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {S : Set Y} (hS : AnalyticSet S)
    (μ : Measure Y) [IsLocallyFiniteMeasure μ] :
    NullMeasurableSet S μ := by
  have hcov_pt : ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ μ U < ∞ := fun y ↦ by
    obtain ⟨U, hyU, hUo, hU_lt⟩ := μ.exists_isOpen_measure_lt_top y
    exact ⟨U, hUo, hyU, hU_lt⟩
  choose U hU_open hyU hU_lt using hcov_pt
  obtain ⟨t, ht_count, ht_cov⟩ := hS.isLindelof.elim_countable_subcover U hU_open
    fun y _ ↦ mem_iUnion.mpr ⟨y, hyU y⟩
  let V : Set Y := ⋃ y ∈ t, U y
  have hV_open : IsOpen V := isOpen_biUnion fun y _ ↦ hU_open y
  have hV_meas : MeasurableSet V := hV_open.measurableSet
  have hSV : S ⊆ V := ht_cov
  have hSigma : SigmaFinite (μ.restrict V) := by
    rcases eq_empty_or_nonempty t with rfl | ht_ne
    · have hV_empty : V = ∅ := by simp [V]
      rw [hV_empty, Measure.restrict_empty]
      infer_instance
    · obtain ⟨e, he_range⟩ := ht_count.exists_eq_range ht_ne
      have hV_eq : V = ⋃ n : ℕ, U (e n) := by
        dsimp only [V]
        rw [he_range, biUnion_range]
      let spanSet : ℕ → Set Y := fun n ↦ Nat.casesOn n Vᶜ fun k ↦ U (e k)
      refine ⟨⟨⟨spanSet, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
      · cases n with
        | zero => simp [spanSet, Measure.restrict_apply' hV_meas]
        | succ k =>
          rw [Measure.restrict_apply' hV_meas]
          exact (measure_mono inter_subset_left).trans_lt (hU_lt (e k))
      · refine eq_univ_of_forall fun y ↦ ?_
        by_cases hyV : y ∈ V
        · obtain ⟨k, hk⟩ := mem_iUnion.mp (hV_eq ▸ hyV)
          exact mem_iUnion.mpr ⟨k + 1, hk⟩
        · exact mem_iUnion.mpr ⟨0, hyV⟩
  have hNull_res : NullMeasurableSet S (μ.restrict V) := hS.nullMeasurableSet (μ.restrict V)
  obtain ⟨T, hT_meas, hT_ae⟩ := hNull_res
  have hST_sub : S \ (T ∩ V) = (S \ T) ∩ V := by
    ext y
    constructor
    · rintro ⟨hyS, hyTV⟩
      exact ⟨⟨hyS, fun hyT ↦ hyTV ⟨hyT, hSV hyS⟩⟩, hSV hyS⟩
    · rintro ⟨⟨hyS, hyT⟩, _⟩
      exact ⟨hyS, fun h ↦ hyT h.1⟩
  have hTS_sub : (T ∩ V) \ S = (T \ S) ∩ V := by
    ext y
    exact ⟨fun ⟨⟨hyT, hyV⟩, hyS⟩ ↦ ⟨⟨hyT, hyS⟩, hyV⟩, fun ⟨⟨hyT, hyS⟩, hyV⟩ ↦ ⟨⟨hyT, hyV⟩, hyS⟩⟩
  have h_ae_eq : S =ᵐ[μ] (T ∩ V) := by
    rw [ae_eq_set]
    constructor
    · rw [hST_sub, ← Measure.restrict_apply' hV_meas]
      exact (ae_eq_set.mp hT_ae).1
    · rw [hTS_sub, ← Measure.restrict_apply' hV_meas]
      exact (ae_eq_set.mp hT_ae).2
  exact ⟨T ∩ V, hT_meas.inter hV_meas, h_ae_eq⟩

end SouslinImageAndPushforward

end MeasureTheory

section SouslinImageMeasurableSet

open MeasureTheory

namespace MeasurableSet

/-- The continuous image of any Borel measurable subset of a Suslin space is analytic. -/
theorem analyticSet_image_of_continuous_of_isSuslinSpace {X Y : Type*}
    [TopologicalSpace X] [IsSuslinSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) {B : Set X} (hB : MeasurableSet B) :
    AnalyticSet (f '' B) :=
  (@IsSuslinSpace.analyticSet X _ B hB.isSuslinSpace).image_of_continuous hf

/-- The continuous image of any Borel measurable subset of a Suslin space into a Hausdorff space
with measurable open sets is null-measurable with respect to every $s$-finite measure. -/
theorem nullMeasurableSet_image_of_continuous_of_isSuslinSpace {X Y : Type*}
    [TopologicalSpace X] [IsSuslinSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {f : X → Y}
    (hf : Continuous f) {B : Set X} (hB : MeasurableSet B) (μ : Measure Y) [SFinite μ] :
    NullMeasurableSet (f '' B) μ :=
  (hB.analyticSet_image_of_continuous_of_isSuslinSpace hf).nullMeasurableSet μ

/-- The continuous image of any Borel measurable subset of a Suslin space into a Hausdorff space
with measurable open sets is null-measurable with respect to every locally finite measure. -/
theorem nullMeasurableSet_image_of_continuous_locallyFinite {X Y : Type*}
    [TopologicalSpace X] [IsSuslinSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {f : X → Y}
    (hf : Continuous f) {B : Set X} (hB : MeasurableSet B) (μ : Measure Y)
    [IsLocallyFiniteMeasure μ] :
    NullMeasurableSet (f '' B) μ :=
  (hB.analyticSet_image_of_continuous_of_isSuslinSpace hf)
    |>.nullMeasurableSet_of_isLocallyFiniteMeasure μ

end MeasurableSet

end SouslinImageMeasurableSet

namespace MeasureTheory

section SouslinPushforward

/-- **Pushforward null-measurability along continuous maps from Suslin spaces**: let $p : X \to Y$
be continuous from a Suslin Borel space $X$ to a Hausdorff space $Y$ with measurable open sets,
and let $\mu$ be an $s$-finite measure on $X$. For any function $f : Y \to Z$ into a measurable
space $(Z, \Sigma_Z)$, if $f \circ p$ is $\mu$-null measurable, then $f$ is $(p_*\mu)$-null
measurable. -/
theorem NullMeasurable.of_comp_continuous_of_isSuslinSpace {X Y Z : Type*} [TopologicalSpace X]
    [IsSuslinSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X} [SFinite μ]
    {p : X → Y} (hp : Continuous p) {f : Y → Z} (hf : NullMeasurable (f ∘ p) μ) :
    NullMeasurable f (μ.map p) := by
  by_cases hp_ae : AEMeasurable p μ
  · intro S hS
    let A : Set Y := f ⁻¹' S
    obtain ⟨B₁, hB₁_sub, hB₁_meas, hB₁_ae⟩ :=
      (hf hS).exists_measurable_subset_ae_eq
    obtain ⟨B₂, hB₂_sub, hB₂_meas, hB₂_ae⟩ :=
      (hf hS.compl).exists_measurable_subset_ae_eq
    have hpB₁_sub : p '' B₁ ⊆ A := image_subset_iff.mpr hB₁_sub
    have hpB₂_sub : p '' B₂ ⊆ Aᶜ := image_subset_iff.mpr hB₂_sub
    have hN₁ : NullMeasurableSet (p '' B₁) (μ.map p) :=
      hB₁_meas.nullMeasurableSet_image_of_continuous_of_isSuslinSpace hp (μ.map p)
    have hN₂ : NullMeasurableSet (p '' B₂) (μ.map p) :=
      hB₂_meas.nullMeasurableSet_image_of_continuous_of_isSuslinSpace hp (μ.map p)
    let W : Set Y := (p '' B₁ ∪ p '' B₂)ᶜ
    have hW_null : NullMeasurableSet W (μ.map p) := (hN₁.union hN₂).compl
    obtain ⟨M, hM_sub, hM_meas, hM_ae⟩ := hW_null.exists_measurable_subset_ae_eq
    have hpM_sub : p ⁻¹' M ⊆ (B₁ ∪ B₂)ᶜ := by
      intro x hxM hxB
      have hpxM : p x ∈ M := hxM
      have hpxW : p x ∈ W := hM_sub hpxM
      rcases hxB with hxB₁ | hxB₂
      · exact hpxW (Or.inl ⟨x, hxB₁, rfl⟩)
      · exact hpxW (Or.inr ⟨x, hxB₂, rfl⟩)
    have hcompl_sub : (B₁ ∪ B₂)ᶜ ⊆ ((p ⁻¹' A) \ B₁) ∪ ((p ⁻¹' Aᶜ) \ B₂) := by
      intro x hx
      by_cases hxA : x ∈ p ⁻¹' A
      · exact Or.inl ⟨hxA, fun hx₁ ↦ hx (Or.inl hx₁)⟩
      · exact Or.inr ⟨hxA, fun hx₂ ↦ hx (Or.inr hx₂)⟩
    have hB₁_null : μ ((p ⁻¹' A) \ B₁) = 0 := (ae_eq_set.mp hB₁_ae).2
    have hB₂_null : μ ((p ⁻¹' Aᶜ) \ B₂) = 0 := (ae_eq_set.mp hB₂_ae).2
    have hB_compl_null : μ (B₁ ∪ B₂)ᶜ = 0 :=
      measure_mono_null hcompl_sub (measure_union_null hB₁_null hB₂_null)
    have hM_zero : (μ.map p) M = 0 := by
      rw [Measure.map_apply_of_aemeasurable hp_ae hM_meas]
      exact measure_mono_null hpM_sub hB_compl_null
    have hW_zero : (μ.map p) W = 0 := (measure_congr hM_ae).symm.trans hM_zero
    have hAW : A \ (p '' B₁) ⊆ W := by
      rintro y ⟨hyA, hy₁⟩ (hy₁' | hy₂')
      · exact hy₁ hy₁'
      · exact hpB₂_sub hy₂' hyA
    have hdiff_zero : (μ.map p) (A \ (p '' B₁)) = 0 := measure_mono_null hAW hW_zero
    have hA_eq : A = (p '' B₁) ∪ (A \ (p '' B₁)) :=
      (union_sdiff_self.trans (union_eq_self_of_subset_left hpB₁_sub)).symm
    change NullMeasurableSet A (μ.map p)
    rw [hA_eq]
    exact hN₁.union_null hdiff_zero
  · rcases eq_or_ne μ 0 with rfl | hμ_ne
    · rw [Measure.map_zero]
      intro S _
      exact NullMeasurableSet.of_null rfl
    · have : Nonempty Y := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        exact hp_ae (Measurable.aemeasurable fun s _ ↦ by simp [eq_empty_of_isEmpty s])
      rw [Measure.map_of_not_aemeasurable_of_ne_zero hp_ae hμ_ne]
      intro S _
      let y₀ : Y := Classical.ofNonempty
      have hy₀_compl : Measure.dirac y₀ {y₀}ᶜ = 0 := by
        rw [Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]
        simp
      by_cases hy : y₀ ∈ f ⁻¹' S
      · refine NullMeasurableSet.of_compl (NullMeasurableSet.of_null ?_)
        have hsub : (f ⁻¹' S)ᶜ ⊆ {y₀}ᶜ := fun y hy_compl hyeq ↦
          hy_compl (Set.mem_singleton_iff.mp hyeq ▸ hy)
        exact measure_mono_null hsub hy₀_compl
      · refine NullMeasurableSet.of_null ?_
        have hsub : f ⁻¹' S ⊆ {y₀}ᶜ := fun y hy_mem hyeq ↦
          hy (Set.mem_singleton_iff.mp hyeq ▸ hy_mem)
        exact measure_mono_null hsub hy₀_compl

/-- Almost-everywhere measurability version of
`MeasureTheory.NullMeasurable.of_comp_continuous_of_isSuslinSpace` when the target measurable
space is countably generated (for example $\mathbb{R}$, $\overline{\mathbb{R}}$, or any
second-countable Borel space). -/
theorem AEMeasurable.of_comp_continuous_of_isSuslinSpace {X Y Z : Type*} [TopologicalSpace X]
    [IsSuslinSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {μ : Measure X} [SFinite μ] {p : X → Y}
    (hp : Continuous p) {f : Y → Z} (hf : NullMeasurable (f ∘ p) μ) :
    AEMeasurable f (μ.map p) :=
  (NullMeasurable.of_comp_continuous_of_isSuslinSpace hp hf).aemeasurable

end SouslinPushforward

section CharFunUniqueness

/-- **Characteristic function uniqueness on Suslin Hausdorff real TVSs** (separating dual
subspace form): if $X$ is a Suslin Hausdorff real topological vector space equipped with its
Borel $\sigma$-algebra, $F \le \mathrm{StrongDual}(\mathbb{R}, X)$ separates points of $X$, and
two finite Borel measures $\mu, \nu$ on $X$ have the same dual-exponential integrals on $F$, then
$\mu = \nu$. -/
theorem Measure.ext_of_integral_exp_dual_separating_of_isSuslinSpace {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsSuslinSpace X]
    [MeasurableSpace X] [BorelSpace X] (F : Submodule ℝ (StrongDual ℝ X))
    (hsep : ∀ x y : X, (∀ φ ∈ F, φ x = φ y) → x = y)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hchar : ∀ φ ∈ F,
      ∫ x : X, Complex.exp ((φ x : ℂ) * Complex.I) ∂μ =
        ∫ x : X, Complex.exp ((φ x : ℂ) * Complex.I) ∂ν) :
    μ = ν := by
  let U : F → Set (X × X) := fun φ ↦
    {p : X × X | (φ : StrongDual ℝ X) p.1 ≠ (φ : StrongDual ℝ X) p.2}
  have hU_open : ∀ φ : F, IsOpen (U φ) := fun φ ↦
    isOpen_ne_fun ((φ : StrongDual ℝ X).continuous.comp continuous_fst)
      ((φ : StrongDual ℝ X).continuous.comp continuous_snd)
  have hcov : (diagonal X)ᶜ ⊆ ⋃ φ : F, U φ := by
    intro ⟨x, y⟩ hxy
    have hne : x ≠ y := hxy
    by_contra hnot
    simp only [mem_iUnion, U, mem_ofPred_eq, not_exists, not_not] at hnot
    exact hne (hsep x y fun φ hφ ↦ hnot ⟨φ, hφ⟩)
  obtain ⟨T, hT_count, hT_cov⟩ :=
    (HereditarilyLindelofSpace.isLindelof (diagonal X)ᶜ).elim_countable_subcover U hU_open hcov
  have hex_seq : ∃ φ : ℕ → F, ∀ x y : X,
      (∀ n : ℕ, (φ n : StrongDual ℝ X) x = (φ n : StrongDual ℝ X) y) → x = y := by
    rcases eq_empty_or_nonempty T with rfl | hT_ne
    · refine ⟨fun _ ↦ 0, fun x y _ ↦ ?_⟩
      by_contra hne
      have hmem : (x, y) ∈ (diagonal X)ᶜ := hne
      simpa using hT_cov hmem
    · obtain ⟨φ, hφ_range⟩ := hT_count.exists_eq_range hT_ne
      refine ⟨φ, fun x y hxy ↦ ?_⟩
      by_contra hne
      have hmem : (x, y) ∈ ⋃ ψ ∈ T, U ψ := hT_cov hne
      rw [hφ_range] at hmem
      simp only [mem_iUnion, mem_range, exists_prop, exists_exists_eq_and] at hmem
      obtain ⟨n, hn⟩ := hmem
      exact hn (hxy n)
  obtain ⟨φ, hφ_sep⟩ := hex_seq
  let Ψ : X → (ℕ → ℝ) := fun x n ↦ (φ n : StrongDual ℝ X) x
  have hΨ_cont : Continuous Ψ :=
    continuous_pi fun n ↦ (φ n : StrongDual ℝ X).continuous
  have hΨ_inj : Injective Ψ := fun x y hxy ↦ hφ_sep x y (congrFun hxy)
  have hmap_eq : μ.map Ψ = ν.map Ψ := by
    let W := ℕ →₀ ℝ
    let tW : TopologicalSpace W := ⊥
    have hdisc : @DiscreteTopology W tW := ⟨rfl⟩
    let L : (ℕ → ℝ) →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦
          { toFun := fun c ↦ c.sum fun n r ↦ r * z n
            map_add' := fun c₁ c₂ ↦ Finsupp.sum_add_index' (by simp) (by intros; ring)
            map_smul' := fun a c ↦ by
              simp only [RingHom.id_apply, smul_eq_mul]
              rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
              simp [Finsupp.sum, smul_eq_mul, mul_assoc, Finset.mul_sum] }
        map_add' := fun z₁ z₂ ↦ LinearMap.ext fun c ↦ by
          simp [Finsupp.sum, mul_add, Finset.sum_add_distrib]
        map_smul' := fun a z ↦ LinearMap.ext fun c ↦ by
          simp [Finsupp.sum, Finset.mul_sum, mul_left_comm] }
    have hL_cont : @Continuous ((ℕ → ℝ) × W) ℝ (@instTopologicalSpaceProd (ℕ → ℝ) W _ tW) _
        (fun p ↦ L p.1 p.2) := by
      refine (@continuous_prod_of_discrete_right (ℕ → ℝ) W ℝ _ tW _ hdisc _).mpr ?_
      intro c
      change Continuous fun z : ℕ → ℝ ↦ ∑ n ∈ c.support, c n * z n
      fun_prop
    have hL_sep : ∀ z ≠ (0 : ℕ → ℝ), L z ≠ 0 := by
      intro z hz
      obtain ⟨n, hn⟩ := Function.ne_iff.mp hz
      rw [Pi.zero_apply] at hn
      refine DFunLike.ne_iff.mpr ⟨Finsupp.single n 1, ?_⟩
      simpa [L] using hn
    let A := @BoundedContinuousFunction.charPoly (ℕ → ℝ) W _ _ _ _ _ tW
      Real.probChar L Real.continuous_probChar hL_cont
    have hA_sep : (A.map (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)).SeparatesPoints :=
      @BoundedContinuousFunction.separatesPoints_charPoly (ℕ → ℝ) W _ _ _ _ _ tW
        Real.probChar L Real.continuous_probChar Real.probChar_ne_one hL_cont hL_sep
    have hchar_c : ∀ c : W,
        ∫ z : ℕ → ℝ, (@BoundedContinuousFunction.char (ℕ → ℝ) W _ _ _ _ _ tW
          Real.probChar L Real.continuous_probChar hL_cont c) z ∂(μ.map Ψ) =
        ∫ z : ℕ → ℝ, (@BoundedContinuousFunction.char (ℕ → ℝ) W _ _ _ _ _ tW
          Real.probChar L Real.continuous_probChar hL_cont c) z ∂(ν.map Ψ) := by
      intro c
      let ψ : StrongDual ℝ X := ∑ n ∈ c.support, c n • (φ n : StrongDual ℝ X)
      have hψ_mem : ψ ∈ F := F.sum_mem fun n _ ↦ F.smul_mem (c n) (φ n).property
      have hL_eval : ∀ x : X, L (Ψ x) c = ψ x := fun x ↦ by
        simp [L, ψ, Ψ, Finsupp.sum]
      have hcont_c : Continuous fun z : ℕ → ℝ ↦ (Real.probChar (L z c) : ℂ) :=
        ((@BoundedContinuousFunction.char (ℕ → ℝ) W _ _ _ _ _ tW
          Real.probChar L Real.continuous_probChar hL_cont c).continuous)
      simp_rw [@BoundedContinuousFunction.char_apply (ℕ → ℝ) W _ _ _ _ _ tW
          Real.probChar L Real.continuous_probChar hL_cont]
      rw [integral_map hΨ_cont.aemeasurable hcont_c.aestronglyMeasurable,
        integral_map hΨ_cont.aemeasurable hcont_c.aestronglyMeasurable]
      simp_rw [hL_eval, Real.probChar_apply]
      exact hchar ψ hψ_mem
    refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (E := ℕ → ℝ) (A := A) hA_sep ?_
    intro g hg
    obtain ⟨w, hw⟩ :=
      (@BoundedContinuousFunction.mem_charPoly (ℕ → ℝ) W _ _ _ _ _ tW
        Real.probChar L Real.continuous_probChar hL_cont g).mp hg
    rw [hw]
    have hsum (P : Measure (ℕ → ℝ)) [IsFiniteMeasure P] :
        ∫ v : ℕ → ℝ, w.coeff.sum (fun a z ↦ z * (Real.probChar (L v a) : ℂ)) ∂P =
          w.coeff.sum (fun a z ↦ ∫ v : ℕ → ℝ, z * (Real.probChar (L v a) : ℂ) ∂P) :=
      integral_finsetSum _ fun a _ ↦
        ((@BoundedContinuousFunction.char (ℕ → ℝ) W _ _ _ _ _ tW
          Real.probChar L Real.continuous_probChar hL_cont a).integrable P).const_mul _
    rw [hsum (μ.map Ψ), hsum (ν.map Ψ)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [MeasureTheory.integral_const_mul, mul_eq_mul_left_iff]
    exact Or.inl (hchar_c c)
  have hborel_comap : (‹MeasurableSpace X›) =
      (inferInstance : MeasurableSpace (ℕ → ℝ)).comap Ψ := by
    rw [BorelSpace.measurable_eq (α := X), BorelSpace.measurable_eq (α := ℕ → ℝ)]
    exact borel_eq_comap_of_continuous_injective_of_isSuslinSpace hΨ_cont hΨ_inj
  ext B hB
  have hB' : @MeasurableSet X ((inferInstance : MeasurableSpace (ℕ → ℝ)).comap Ψ) B :=
    hborel_comap ▸ hB
  obtain ⟨E, hE_meas, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB'
  rw [← Measure.map_apply hΨ_cont.measurable hE_meas,
    ← Measure.map_apply hΨ_cont.measurable hE_meas, hmap_eq]

/-- **Characteristic function uniqueness on Suslin Hausdorff real TVSs** (full dual form): if
$X$ is a Suslin Hausdorff real topological vector space with separating dual `[SeparatingDual ℝ X]`
and Borel $\sigma$-algebra, and two finite Borel measures $\mu, \nu$ on $X$ have equal
dual-exponential integrals for all $\varphi \in \mathrm{StrongDual}(\mathbb{R}, X)$, then
$\mu = \nu$. -/
theorem Measure.ext_of_integral_exp_dual_of_isSuslinSpace {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsSuslinSpace X]
    [MeasurableSpace X] [BorelSpace X] [SeparatingDual ℝ X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hchar : ∀ φ : StrongDual ℝ X,
      ∫ x : X, Complex.exp ((φ x : ℂ) * Complex.I) ∂μ =
        ∫ x : X, Complex.exp ((φ x : ℂ) * Complex.I) ∂ν) :
    μ = ν :=
  Measure.ext_of_integral_exp_dual_separating_of_isSuslinSpace (⊤ : Submodule ℝ (StrongDual ℝ X))
    (fun _ _ hxy ↦ SeparatingDual.eq_iff_forall_dual_eq.mpr fun φ ↦ hxy φ trivial)
    fun φ _ ↦ hchar φ

/-- **Characteristic function uniqueness on Suslin normed spaces** (separating dual subspace
form): if $X$ is a Suslin real normed space with Borel $\sigma$-algebra, $F \le
\mathrm{StrongDual}(\mathbb{R}, X)$ separates points of $X$, and two finite Borel measures
$\mu, \nu$ satisfy `charFunDual μ φ = charFunDual ν φ` for all $\varphi \in F$, then
$\mu = \nu$. -/
theorem Measure.ext_of_charFunDual_separating_of_isSuslinSpace {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [IsSuslinSpace X]
    [MeasurableSpace X] [BorelSpace X] (F : Submodule ℝ (StrongDual ℝ X))
    (hsep : ∀ x y : X, (∀ φ ∈ F, φ x = φ y) → x = y)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hchar : ∀ φ ∈ F, charFunDual μ φ = charFunDual ν φ) :
    μ = ν := by
  simp_rw [charFunDual_apply] at hchar
  exact Measure.ext_of_integral_exp_dual_separating_of_isSuslinSpace F hsep hchar

/-- **Characteristic function uniqueness on Suslin normed spaces** (full dual form): if $X$ is a
Suslin real normed space with Borel $\sigma$-algebra and two finite Borel measures $\mu, \nu$
satisfy `charFunDual μ φ = charFunDual ν φ` for all
$\varphi \in \mathrm{StrongDual}(\mathbb{R}, X)$, then $\mu = \nu$. -/
theorem Measure.ext_of_charFunDual_of_isSuslinSpace {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [IsSuslinSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hchar : ∀ φ : StrongDual ℝ X, charFunDual μ φ = charFunDual ν φ) :
    μ = ν := by
  simp_rw [charFunDual_apply] at hchar
  exact Measure.ext_of_integral_exp_dual_of_isSuslinSpace hchar

end CharFunUniqueness

section Witnesses

/-- Positive witness for Borel product coincidence on the nontrivial space $\mathbb{R} \times
\mathbb{R}$. -/
theorem borel_prod_eq_real :
    Nontrivial (ℝ × ℝ) ∧
      borel (ℝ × ℝ) = @Prod.instMeasurableSpace ℝ ℝ (borel ℝ) (borel ℝ) :=
  ⟨inferInstance, borel_prod_eq_of_isSuslinSpace ℝ ℝ⟩

/-- Negative witness (Nedoma's pathology): on the nontrivial discrete Hausdorff space
$X = \{0, 1\}^{\mathbb{N}^{\mathbb{N}}}$ (which has cardinality $> \mathfrak{c}$ and is not
Suslin), the product Borel $\sigma$-algebra is strictly finer than the product of the Borel
$\sigma$-algebras. -/
theorem borel_prod_ne_discrete_cantor_baire :
    Nontrivial ((ℕ → ℕ) → Bool) ∧
      @borel (((ℕ → ℕ) → Bool) × ((ℕ → ℕ) → Bool))
          (@instTopologicalSpaceProd _ _ ⊥ ⊥) ≠
        @Prod.instMeasurableSpace ((ℕ → ℕ) → Bool) ((ℕ → ℕ) → Bool)
          (@borel ((ℕ → ℕ) → Bool) ⊥) (@borel ((ℕ → ℕ) → Bool) ⊥) := by
  let X := (ℕ → ℕ) → Bool
  refine ⟨inferInstance, fun heq ↦ ?_⟩
  let tX : TopologicalSpace X := ⊥
  have hdiscX : @DiscreteTopology X tX := ⟨rfl⟩
  have hdiscProd : @DiscreteTopology (X × X) (@instTopologicalSpaceProd X X tX tX) :=
    @instDiscreteTopologyProd X X tX tX hdiscX hdiscX
  have hdiag_mem : @MeasurableSet (X × X)
      (@borel (X × X) (@instTopologicalSpaceProd X X tX tX)) (diagonal X) := by
    rw [@borel_eq_top_of_discrete (X × X) (@instTopologicalSpaceProd X X tX tX) hdiscProd]
    trivial
  rw [heq] at hdiag_mem
  let M : MeasurableSpace (X × X) :=
    { MeasurableSet' := fun S ↦ ∃ A : ℕ → Set X,
        ∀ x x' : X, (∀ n : ℕ, x ∈ A n ↔ x' ∈ A n) → ∀ y : X, (x, y) ∈ S ↔ (x', y) ∈ S
      measurableSet_empty := ⟨fun _ ↦ ∅, fun _ _ _ _ ↦ Iff.rfl⟩
      measurableSet_compl := fun S ⟨A, hA⟩ ↦
        ⟨A, fun x x' hxx' y ↦ not_congr (hA x x' hxx' y)⟩
      measurableSet_iUnion := fun S hS ↦ by
        choose A hA using hS
        refine ⟨fun m ↦ A (Nat.unpair m).1 (Nat.unpair m).2, fun x x' hxx' y ↦ ?_⟩
        simp only [mem_iUnion]
        exact exists_congr fun k ↦
          hA k x x' (fun n ↦ by simpa [Nat.unpair_pair] using hxx' (Nat.pair k n)) y }
  have hprod_le : @Prod.instMeasurableSpace X X (@borel X tX) (@borel X tX) ≤ M := by
    refine sup_le ?_ ?_
    · refine MeasurableSpace.comap_le_iff_le_map.mpr fun B _ ↦ ?_
      exact ⟨fun _ ↦ B, fun x x' hxx' _ ↦ hxx' 0⟩
    · refine MeasurableSpace.comap_le_iff_le_map.mpr fun B _ ↦ ?_
      exact ⟨fun _ ↦ ∅, fun _ _ _ _ ↦ Iff.rfl⟩
  obtain ⟨A, hA⟩ := hprod_le (diagonal X) hdiag_mem
  let enc : X → Set ℕ := fun x ↦ {n : ℕ | x ∈ A n}
  have henc_inj : Injective enc := fun x x' hxx' ↦ by
    have hiff : ∀ n : ℕ, x ∈ A n ↔ x' ∈ A n := fun n ↦ by
      simpa [enc] using Set.ext_iff.mp hxx' n
    exact ((hA x x' hiff x).mp (rfl : (x, x) ∈ diagonal X)).symm
  have hle : Cardinal.mk X ≤ Cardinal.mk (Set ℕ) := Cardinal.mk_le_of_injective henc_inj
  have hbaire : Cardinal.mk (ℕ → ℕ) = Cardinal.continuum := by
    simp [Cardinal.aleph0_power_aleph0]
  have hset : Cardinal.mk (Set ℕ) = Cardinal.continuum := by simp
  have hgt : Cardinal.mk (Set ℕ) < Cardinal.mk X := by
    rw [hset, ← hbaire]
    simpa [X, Cardinal.mk_bool] using Cardinal.cantor (Cardinal.mk (ℕ → ℕ))
  exact not_le_of_gt hgt hle

/-- Positive witness for pushforward null-measurability on $\mathbb{R}$: pushing forward
Lebesgue measure restricted to $[0, 1]$ along $p(x) = x^2$ preserves null-measurability of the
half-line indicator $\mathbf{1}_{(-\infty, 1/2]}$. -/
theorem nullMeasurable_of_comp_real_witness :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let p : ℝ → ℝ := fun x ↦ x ^ 2
    let f : ℝ → ℝ := Set.indicator (Set.Iic (1 / 2 : ℝ)) (fun _ ↦ 1)
    Nontrivial ℝ ∧ μ.map p ≠ 0 ∧ NullMeasurable f (μ.map p) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let p : ℝ → ℝ := fun x ↦ x ^ 2
  let f : ℝ → ℝ := Set.indicator (Set.Iic (1 / 2 : ℝ)) (fun _ ↦ 1)
  have hp : Continuous p := continuous_pow 2
  have hcomp : Measurable (f ∘ p) :=
    (measurable_const.indicator measurableSet_Iic).comp hp.measurable
  have hne : μ.map p ≠ 0 := by
    intro hzero
    have huniv : (μ.map p) Set.univ = 0 := by simp [hzero]
    rw [Measure.map_apply hp.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc] at huniv
    norm_num at huniv
  exact ⟨inferInstance, hne,
    NullMeasurable.of_comp_continuous_of_isSuslinSpace hp hcomp.nullMeasurable⟩

/-- Negative witness for pushforward null-measurability when both Suslinness and $s$-finiteness are
dropped: equipping $\mathbb{R}$ with the discrete topology and counting measure makes every set
measurable before pushforward along $\mathrm{id} : (\mathbb{R}, \bot) \to (\mathbb{R},
\mathcal{B}(\mathbb{R}))$, yet non-Borel subsets fail to be null-measurable for the pushforward. -/
theorem exists_not_nullMeasurable_of_comp_discrete_real :
    ∃ (S : Set ℝ),
      let μ : @Measure ℝ ⊤ := @Measure.count ℝ ⊤
      let f : ℝ → ℝ := S.indicator (1 : ℝ → ℝ)
      @Measurable ℝ ℝ ⊤ (borel ℝ) (f ∘ id) ∧
        ¬ @NullMeasurable ℝ ℝ (borel ℝ) (borel ℝ) f
          (@Measure.map ℝ ℝ ⊤ (borel ℝ) id μ) := by
  have hnot_all : ∃ S : Set ℝ, ¬ @MeasurableSet ℝ (borel ℝ) S := by
    by_contra hall
    push Not at hall
    let enc : Set ℝ → {S : Set ℝ // @MeasurableSet ℝ (borel ℝ) S} := fun S ↦ ⟨S, hall S⟩
    have henc_inj : Injective enc := fun S₁ S₂ h ↦ congrArg Subtype.val h
    have hd_dense : DenseRange (denseSeq (ℕ → ℕ)) := denseRange_denseSeq (ℕ → ℕ)
    have hC_le : Cardinal.mk C(ℕ → ℕ, ℝ) ≤ Cardinal.continuum := by
      have hinj : Injective (fun g : C(ℕ → ℕ, ℝ) ↦ fun k : ℕ ↦ g (denseSeq (ℕ → ℕ) k)) :=
        fun g₁ g₂ hg ↦
          DFunLike.ext'_iff.mpr (g₁.continuous.ext_on hd_dense g₂.continuous (eqOn_range.mpr hg))
      calc
        Cardinal.mk C(ℕ → ℕ, ℝ) ≤ Cardinal.mk (ℕ → ℝ) := Cardinal.mk_le_of_injective hinj
        _ = Cardinal.continuum ^ Cardinal.aleph0 := by simp [Cardinal.mk_real]
        _ = Cardinal.continuum := Cardinal.continuum_power_aleph0
    have hparam : ∀ S : {S : Set ℝ // @MeasurableSet ℝ (borel ℝ) S},
        ∃ o : Option C(ℕ → ℕ, ℝ), Option.elim o ∅ (fun g ↦ range g) = S.val := by
      intro ⟨S, hS⟩
      obtain ⟨P, tP, hPol, g, hg_cont, hrange⟩ :=
        analyticSet_iff_exists_polishSpace_range.mp hS.analyticSet
      let _ : TopologicalSpace P := tP
      rcases isEmpty_or_nonempty P with _ | _
      · exact ⟨none, by simp [← hrange, range_eq_empty g]⟩
      · obtain ⟨h, hh_cont, hh_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective P
        refine ⟨some ⟨g ∘ h, hg_cont.comp hh_cont⟩, ?_⟩
        simpa using (hh_surj.range_comp g).trans hrange
    choose encB hencB using hparam
    have hencB_inj : Injective encB := fun S₁ S₂ h ↦
      Subtype.ext ((hencB S₁).symm.trans (h ▸ hencB S₂))
    have hborel_le : Cardinal.mk {S : Set ℝ // @MeasurableSet ℝ (borel ℝ) S} ≤
        Cardinal.continuum := by
      calc
        Cardinal.mk {S : Set ℝ // @MeasurableSet ℝ (borel ℝ) S}
          ≤ Cardinal.mk (Option C(ℕ → ℕ, ℝ)) := Cardinal.mk_le_of_injective hencB_inj
        _ = Cardinal.mk C(ℕ → ℕ, ℝ) + 1 := by simp
        _ ≤ Cardinal.continuum + 1 := by gcongr
        _ = Cardinal.continuum := Cardinal.add_one_eq Cardinal.aleph0_le_continuum
    have hset_le : Cardinal.mk (Set ℝ) ≤ Cardinal.continuum :=
      (Cardinal.mk_le_of_injective henc_inj).trans hborel_le
    have hgt : Cardinal.continuum < Cardinal.mk (Set ℝ) := by
      simpa [Cardinal.mk_real] using Cardinal.cantor Cardinal.continuum
    exact not_le_of_gt hgt hset_le
  obtain ⟨S, hS_not⟩ := hnot_all
  refine ⟨S, fun _ _ ↦ trivial, fun hnull ↦ hS_not ?_⟩
  let μ : @Measure ℝ ⊤ := @Measure.count ℝ ⊤
  let ν : Measure ℝ := @Measure.map ℝ ℝ ⊤ (borel ℝ) id μ
  have hS_null : NullMeasurableSet S ν := by
    have h1 : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton 1
    have hpre : S.indicator (1 : ℝ → ℝ) ⁻¹' {1} = S := by
      ext x
      by_cases hx : x ∈ S <;> simp [hx]
    simpa [hpre] using hnull h1
  obtain ⟨B, hB_meas, hB_ae⟩ := hS_null
  have hnull_empty : ∀ E : Set ℝ, ν E = 0 → E = ∅ := by
    intro E hE
    by_contra hne
    obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.mp hne
    have htm_zero : ν (toMeasurable ν E) = 0 := by rwa [measure_toMeasurable]
    have htm_meas : @MeasurableSet ℝ (borel ℝ) (toMeasurable ν E) :=
      measurableSet_toMeasurable ν E
    change (@Measure.map ℝ ℝ ⊤ (borel ℝ) id μ) (toMeasurable ν E) = 0 at htm_zero
    rw [Measure.map_apply (mα := ⊤) (mβ := borel ℝ) (fun _ _ ↦ trivial) htm_meas,
      preimage_id] at htm_zero
    have henc : ((toMeasurable ν E).encard : ℝ≥0∞) = 0 := by
      rwa [← @Measure.count_apply ℝ ⊤ (toMeasurable ν E) trivial]
    have htm_empty : toMeasurable ν E = ∅ := Set.encard_eq_zero.mp (by simpa using henc)
    have hmem : x ∈ toMeasurable ν E := subset_toMeasurable ν E hx
    rw [htm_empty] at hmem
    exact hmem
  have h1 : S \ B = ∅ := hnull_empty (S \ B) (ae_eq_set.mp hB_ae).1
  have h2 : B \ S = ∅ := hnull_empty (B \ S) (ae_eq_set.mp hB_ae).2
  have hSB : S = B := Subset.antisymm (sdiff_eq_empty.mp h1) (sdiff_eq_empty.mp h2)
  rwa [hSB]

/-- Positive witness for characteristic function uniqueness on $\mathbb{R}$ via `charFunDual`. -/
theorem exists_measure_eq_of_charFunDual_real :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ ν : Measure ℝ, IsFiniteMeasure ν →
        (∀ φ : StrongDual ℝ ℝ, charFunDual ν φ = charFunDual μ φ) → ν = μ :=
  ⟨Measure.dirac 1, inferInstance, fun _ _ h ↦ Measure.ext_of_charFunDual_of_isSuslinSpace h⟩

/-- Positive witness on the non-normed Suslin Fréchet space $\mathbb{N} \to \mathbb{R}$:
a probability measure is uniquely determined among all finite Borel measures by its
dual-exponential characteristic integrals. -/
theorem exists_measure_eq_of_integral_exp_dual_pi_real :
    ∃ μ : Measure (ℕ → ℝ), IsProbabilityMeasure μ ∧
      ∀ ν : Measure (ℕ → ℝ), IsFiniteMeasure ν →
        (∀ φ : StrongDual ℝ (ℕ → ℝ),
          ∫ x : ℕ → ℝ, Complex.exp ((φ x : ℂ) * Complex.I) ∂ν =
            ∫ x : ℕ → ℝ, Complex.exp ((φ x : ℂ) * Complex.I) ∂μ) →
        ν = μ := by
  have : SeparatingDual ℝ (ℕ → ℝ) := ⟨fun x hx ↦ by
    obtain ⟨n, hn⟩ := Function.ne_iff.mp hx
    exact ⟨ContinuousLinearMap.proj n, hn⟩⟩
  exact ⟨Measure.dirac 0, inferInstance,
    fun _ _ h ↦ Measure.ext_of_integral_exp_dual_of_isSuslinSpace h⟩

/-- Negative witness for characteristic function uniqueness when point separation fails: on
$\mathbb{R} \times \mathbb{R}$, two distinct Dirac measures agree on `charFunDual` along the
non-separating first-coordinate dual submodule. -/
theorem exists_ne_measure_eq_charFunDual_nonseparating_prod_real :
    let F : Submodule ℝ (StrongDual ℝ (ℝ × ℝ)) :=
      Submodule.span ℝ {ContinuousLinearMap.fst ℝ ℝ ℝ}
    let μ : Measure (ℝ × ℝ) := Measure.dirac (0, 0)
    let ν : Measure (ℝ × ℝ) := Measure.dirac (0, 1)
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      ∀ φ ∈ F, charFunDual μ φ = charFunDual ν φ := by
  let F : Submodule ℝ (StrongDual ℝ (ℝ × ℝ)) :=
    Submodule.span ℝ {ContinuousLinearMap.fst ℝ ℝ ℝ}
  let μ : Measure (ℝ × ℝ) := Measure.dirac (0, 0)
  let ν : Measure (ℝ × ℝ) := Measure.dirac (0, 1)
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · intro heq
    have hpt := congrArg (fun m : Measure (ℝ × ℝ) ↦ m {(0, 0)}) heq
    simp only [Measure.dirac_apply' _ (measurableSet_singleton _), mem_singleton_iff,
      Prod.mk.injEq, and_false, indicator_of_mem, Pi.one_apply,
      not_false_eq_true, indicator_of_notMem, one_ne_zero] at hpt
  · intro φ hφ
    rw [Submodule.mem_span_singleton] at hφ
    obtain ⟨c, rfl⟩ := hφ
    simp only [charFunDual_dirac, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_fst']

end Witnesses

end MeasureTheory
