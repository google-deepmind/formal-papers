/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.EssentialValues

import Mathlib.Topology.Metrizable.Urysohn

/-!
# Schmidt's Essential-Values Criterion for Skew-Product Ergodicity

This module establishes Klaus Schmidt's characterization of ergodicity for additive skew products
over ergodic measure-preserving base automorphisms in terms of two-sided and positive-time
essential values, together with integer, real, and finite-group specializations and concrete
ergodic/non-ergodic witnesses. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

1. **Essential-value translation invariance of skew-invariant sets**: Every measurable (or
   null-measurable) set `E ⊆ X × G` that is `(μ.prod ν)`-almost invariant under `skewProduct e φ`
   is `(μ.prod ν)`-almost invariant under fiber translation `(x, g) ↦ (x, g + a)` for every
   `a ∈ essentialValues e.toEquiv φ μ`.
2. **Schmidt's essential-values ergodicity criterion**: Over an ergodic `μ`-preserving base
   automorphism `e : X ≃ᵐ X` on an `s`-finite space and a second-countable locally compact
   Hausdorff abelian group `(G, ν)` with additive Haar measure, `skewProduct (e : X → X) φ` is
   ergodic for `μ.prod ν` if and only if `essentialValues e.toEquiv φ μ = Set.univ`. The forward
   direction requires only an `s`-finite right-invariant open-positive measure `ν` on a topological
   abelian group.
3. **Positive-time, integer, and real specializations**: Sufficiency of
   `posEssentialValues (e : X → X) φ μ = Set.univ`, equivalence for conservative skew products over
   atomless `σ`-finite countably separated base spaces, generator criteria for `ℤ`-valued cocycles
   with `Measure.count`, and specialization to `ℝ`-valued cocycles with `volume`.
4. **Non-vacuity and separation witnesses**: Over `(Bool, uniformBoolMeasure, Bool.not)`,
   `boolHalfModTwoObs : Bool → Fin 2` induces an ergodic skew product whereas the constant cocycle
   `1 : ℤ` yields a measure-preserving non-ergodic skew product.

## Main results

* `MeasureTheory.ae_preimage_add_right_of_mem_essentialValues`,
  `MeasureTheory.NullMeasurableSet.ae_preimage_add_right_of_mem_essentialValues`:
  essential-value fiber translation invariance of skew-invariant sets.
* `MeasureTheory.essentialValues_eq_univ_of_ergodic_skewProduct`,
  `MeasureTheory.ergodic_skewProduct_of_essentialValues_eq_univ`,
  `MeasureTheory.ergodic_skewProduct_iff_essentialValues_eq_univ`:
  Schmidt's essential-values criterion for ergodicity of additive skew products.
* `MeasureTheory.ergodic_skewProduct_of_posEssentialValues_eq_univ`,
  `MeasureTheory.ergodic_skewProduct_iff_posEssentialValues_eq_univ_of_conservative`:
  positive-time essential-value criteria for skew-product ergodicity.
* `MeasureTheory.ergodic_skewProduct_int_iff_essentialValues_eq_univ`,
  `MeasureTheory.ergodic_skewProduct_int_of_mem_essentialValues`,
  `MeasureTheory.ergodic_skewProduct_int_of_mem_posEssentialValues`,
  `MeasureTheory.ergodic_skewProduct_real_iff_essentialValues_eq_univ`:
  integer and real cocycle specializations, including the `±1` generator criteria on `ℤ`.
* `MeasureTheory.ergodic_skewProduct_bool_finTwo`,
  `MeasureTheory.not_ergodic_skewProduct_bool_const_one_int`,
  `MeasureTheory.exists_skewProduct_ergodicity_witnesses`:
  concrete ergodic and measure-preserving non-ergodic skew-product witnesses over `Bool`.

## References

* K. Schmidt, *Lectures on Cocycles of Ergodic Transformation Groups*, Macmillan Lectures in
  Mathematics, Vol. 1, Macmillan Co. of India, Delhi, 1977.
* J. Aaronson, *An Introduction to Infinite Ergodic Theory*, Mathematical Surveys and Monographs,
  Vol. 50, American Mathematical Society, Providence, RI, 1997, §8.2. doi:10.1090/surv/050.
* G. Atkinson, *Recurrence of co-cycles and random walks*, J. London Math. Soc. (2) 13 (1976),
  486–488. doi:10.1112/jlms/s2-13.3.486.
* Przemysław Berk, Frank Trujillo, *On the ergodicity of infinite antisymmetric extensions of
  symmetric IETs*, arXiv:2304.01868 (2023) (source licensed under CC BY 4.0).

## Tags

ergodic theory, skew product, cocycle, essential values, Schmidt criterion, Haar measure
-/

public section

open Filter Function Set TopologicalSpace
open scoped ENNReal Pointwise symmDiff Topology

namespace MeasureTheory

/-! ### 1. Essential-Value Translation Invariance of Skew-Invariant Sets -/

section FiberInvariance

private lemma measurable_zpow_equiv {Y : Type*} [MeasurableSpace Y] (F : Y ≃ᵐ Y) (k : ℤ) :
    Measurable ⇑(F.toEquiv ^ k) := by
  cases k with
  | ofNat m =>
    have hpow : ⇑(F.toEquiv ^ Int.ofNat m) = (F : Y → Y)^[m] := by
      rw [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow]; rfl
    rw [hpow]
    exact F.measurable.iterate m
  | negSucc m =>
    have hpow : ⇑(F.toEquiv ^ Int.negSucc m) = (F.symm : Y → Y)^[m + 1] := by
      rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; rfl
    rw [hpow]
    exact F.symm.measurable.iterate (m + 1)

private lemma exists_strict_zpow_invariant_ae_eq {Y : Type*} [MeasurableSpace Y] {m : Measure Y}
    {F : Y ≃ᵐ Y} (hF : MeasurePreserving F m m) {E : Set Y} (hEm : MeasurableSet E)
    (hE_inv : (F : Y → Y) ⁻¹' E =ᵐ[m] E) :
    ∃ E₀ : Set Y, MeasurableSet E₀ ∧ E₀ =ᵐ[m] E ∧
      ∀ n : ℤ, ⇑(F.toEquiv ^ n) ⁻¹' E₀ = E₀ := by
  let E₀ : Set Y := ⋂ n : ℤ, ⇑(F.toEquiv ^ n) ⁻¹' E
  have hE₀m : MeasurableSet E₀ :=
    MeasurableSet.iInter fun n ↦ measurable_zpow_equiv F n hEm
  have hsymm_inv : (F.symm : Y → Y) ⁻¹' E =ᵐ[m] E := by
    have h1 : (F.symm : Y → Y) ⁻¹' ((F : Y → Y) ⁻¹' E) =ᵐ[m] (F.symm : Y → Y) ⁻¹' E :=
      (hF.symm F).quasiMeasurePreserving.preimage_ae_eq hE_inv
    have h2 : (F.symm : Y → Y) ⁻¹' ((F : Y → Y) ⁻¹' E) = E := by
      ext y; simp
    rw [h2] at h1
    exact h1.symm
  have hz_ae : ∀ n : ℤ, (⇑(F.toEquiv ^ n) ⁻¹' E : Set Y) =ᵐ[m] E := by
    intro n
    cases n with
    | ofNat k =>
      have hpow : ⇑(F.toEquiv ^ Int.ofNat k) = (F : Y → Y)^[k] := by
        rw [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow]; rfl
      rw [hpow]
      exact hF.quasiMeasurePreserving.preimage_iterate_ae_eq k hE_inv
    | negSucc k =>
      have hpow : ⇑(F.toEquiv ^ Int.negSucc k) = (F.symm : Y → Y)^[k + 1] := by
        rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; rfl
      rw [hpow]
      exact (hF.symm F).quasiMeasurePreserving.preimage_iterate_ae_eq (k + 1) hsymm_inv
  have hE₀_ae : E₀ =ᵐ[m] E := by
    filter_upwards [ae_all_iff.mpr hz_ae] with y hy
    exact ⟨fun hmem ↦ (hy 0).mp (mem_iInter.mp hmem 0),
      fun hyE ↦ mem_iInter.mpr fun n ↦ (hy n).mpr hyE⟩
  refine ⟨E₀, hE₀m, hE₀_ae, fun k ↦ ?_⟩
  ext y
  simp only [E₀, mem_preimage, mem_iInter, ← Equiv.Perm.mul_apply, ← zpow_add]
  exact ⟨fun h n ↦ by simpa only [sub_add_cancel] using h (n - k), fun h n ↦ h (n + k)⟩

private noncomputable def smoothedSlice {X G : Type*} [MeasurableSpace G] (ν : Measure G)
    [AddGroup G] (W : Set G) (E₀ : Set (X × G)) (x : X) (g : G) : ℝ :=
  ν.real (((· + (-g)) ⁻¹' W) ∩ Prod.mk x ⁻¹' E₀)

private lemma measurable_smoothedSlice {X G : Type*} [MeasurableSpace X] [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] {ν : Measure G} [SFinite ν]
    {W : Set G} (hWm : MeasurableSet W) {E₀ : Set (X × G)} (hE₀m : MeasurableSet E₀) (g : G) :
    Measurable fun x : X ↦ smoothedSlice ν W E₀ x g := by
  have hset : ∀ x : X, ((· + (-g)) ⁻¹' W) ∩ Prod.mk x ⁻¹' E₀ =
      Prod.mk x ⁻¹' ((univ ×ˢ ((· + (-g)) ⁻¹' W)) ∩ E₀) := by
    intro x; ext z; simp
  have hprod_m : MeasurableSet ((univ ×ˢ ((· + (-g)) ⁻¹' W)) ∩ E₀) :=
    (MeasurableSet.univ.prod ((measurable_id.add_const (-g)) hWm)).inter hE₀m
  have hfun : (fun x : X ↦ smoothedSlice ν W E₀ x g) =
      fun x : X ↦ (ν (Prod.mk x ⁻¹' ((univ ×ˢ ((· + (-g)) ⁻¹' W)) ∩ E₀))).toReal :=
    funext fun x ↦ by simp only [smoothedSlice, Measure.real, hset x]
  rw [hfun]
  exact (measurable_measure_prodMk_left hprod_m).ennreal_toReal

private lemma smoothedSlice_skew_invariant {X G : Type*} [MeasurableSpace X] [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] {ν : Measure G}
    [ν.IsAddRightInvariant] {e : X ≃ᵐ X} {φ : X → G} (hφ : Measurable φ) (W : Set G)
    {E₀ : Set (X × G)}
    (hE₀_inv : ∀ n : ℤ, ⇑((skewProductMeasurableEquiv e hφ).toEquiv ^ n) ⁻¹' E₀ = E₀)
    (n : ℤ) (x : X) (g : G) :
    smoothedSlice ν W E₀ ((e.toEquiv ^ n) x) (g + birkhoffSumInt e.toEquiv φ n x) =
      smoothedSlice ν W E₀ x g := by
  let s : G := birkhoffSumInt e.toEquiv φ n x
  have hpre : (· + s) ⁻¹' (((· + (-(g + s))) ⁻¹' W) ∩ Prod.mk ((e.toEquiv ^ n) x) ⁻¹' E₀) =
      ((· + (-g)) ⁻¹' W) ∩ Prod.mk x ⁻¹' E₀ := by
    ext z
    have hadd : z + s + -(g + s) = z + -g := by abel
    have hskew : (((e.toEquiv ^ n) x, z + s) ∈ E₀) ↔ (x, z) ∈ E₀ := by
      have hp : ((e.toEquiv ^ n) x, z + s) =
          ((skewProductMeasurableEquiv e hφ).toEquiv ^ n) (x, z) := by
        rw [skewProductMeasurableEquiv_toEquiv, skewProductEquiv_zpow_apply]
      rw [hp, ← mem_preimage, hE₀_inv n]
    simp only [mem_preimage, mem_inter_iff, hadd, hskew]
  simp only [smoothedSlice, Measure.real, ← hpre, measure_preimage_add_right]
  rfl

private lemma exists_nhds_zero_smoothedSlice_uniform {X G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [ν.IsAddHaarMeasure] {W : Set G} (hWm : MeasurableSet W) (hWfin : ν W ≠ ∞)
    (E₀ : Set (X × G)) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 (0 : G), (∀ v ∈ V, -v ∈ V) ∧
      ∀ (x : X) (g d : G), d ∈ V →
        |smoothedSlice ν W E₀ x (g + d) - smoothedSlice ν W E₀ x g| < ε := by
  have hη_pos : 0 < ε / 4 := by positivity
  let η : ℝ≥0∞ := ENNReal.ofReal (ε / 4)
  have hη_ne : η ≠ 0 := (ENNReal.ofReal_pos.mpr hη_pos).ne'
  obtain ⟨K, hKW, hKco, hKcl, hWK_lt⟩ := hWm.exists_isCompact_isClosed_sdiff_lt hWfin hη_ne
  obtain ⟨U, hKU, hUo, hUK_add⟩ := hKco.exists_isOpen_lt_add (μ := ν) hη_ne
  have hUK_lt : ν (U \ K) < η :=
    measure_sdiff_lt_of_lt_add hKcl.nullMeasurableSet hKU hKco.measure_lt_top.ne hUK_add
  let F : Set G := -K + Uᶜ
  have hFcl : IsClosed F := hUo.isClosed_compl.add_left_of_isCompact hKco.neg
  have h0_notMem : (0 : G) ∉ F := by
    rintro ⟨a, haK, b, hbU, hab⟩
    have hba : b = -a := eq_neg_of_add_eq_zero_right hab
    exact hbU (hKU (hba ▸ Set.mem_neg.mp haK))
  let V : Set G := Fᶜ ∩ (-Fᶜ)
  have hVo : IsOpen V := hFcl.isOpen_compl.inter hFcl.isOpen_compl.neg
  have h0V : (0 : G) ∈ V := ⟨h0_notMem, by simpa using h0_notMem⟩
  have hV_symm : ∀ v ∈ V, -v ∈ V := fun v ⟨hv1, hv2⟩ ↦
    ⟨Set.mem_neg.mp hv2, by simpa using hv1⟩
  have hstep : ∀ (x : X) (g d : G), d ∈ V →
      smoothedSlice ν W E₀ x (g + d) - smoothedSlice ν W E₀ x g < ε := by
    intro x g d hdV
    let A₁ : Set G := ((· + (-(g + d))) ⁻¹' W) ∩ Prod.mk x ⁻¹' E₀
    let A₂ : Set G := ((· + (-g)) ⁻¹' W) ∩ Prod.mk x ⁻¹' E₀
    have hA₂_fin : ν A₂ ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_left)
      rwa [measure_preimage_add_right]
    have hcovA : A₁ ⊆ A₂ ∪ (((· + (-(g + d))) ⁻¹' W) \ ((· + (-g)) ⁻¹' W)) := by
      rintro z ⟨hz1, hzE⟩
      by_cases hz2 : z ∈ (· + (-g)) ⁻¹' W
      · exact Or.inl ⟨hz2, hzE⟩
      · exact Or.inr ⟨hz1, hz2⟩
    have htrans_diff : (· + g) ⁻¹' (((· + (-(g + d))) ⁻¹' W) \ ((· + (-g)) ⁻¹' W)) =
        ((· + (-d)) ⁻¹' W) \ W := by
      ext z
      have h1 : z + g + -(g + d) = z + -d := by abel
      have h2 : z + g + -g = z := by abel
      simp only [mem_preimage, Set.mem_sdiff, h1, h2]
    have hKU_shift : (· + (-d)) ⁻¹' K ⊆ U := by
      intro z hzK
      by_contra hzU
      have hmemF : d ∈ F := by
        refine ⟨-(z + -d), Set.neg_mem_neg.mpr hzK, z, hzU, ?_⟩
        abel_nf
      exact hdV.1 hmemF
    have hdiff_sub : ((· + (-d)) ⁻¹' W) \ W ⊆ (U \ K) ∪ ((· + (-d)) ⁻¹' (W \ K)) := by
      rintro z ⟨hzW1, hzW2⟩
      by_cases hzK : z + -d ∈ K
      · exact Or.inl ⟨hKU_shift hzK, fun hzK0 ↦ hzW2 (hKW hzK0)⟩
      · exact Or.inr ⟨hzW1, hzK⟩
    have hmeas_diff_lt : ν (((· + (-d)) ⁻¹' W) \ W) < ENNReal.ofReal (ε / 2) := by
      calc ν (((· + (-d)) ⁻¹' W) \ W)
          ≤ ν ((U \ K) ∪ ((· + (-d)) ⁻¹' (W \ K))) := measure_mono hdiff_sub
        _ ≤ ν (U \ K) + ν ((· + (-d)) ⁻¹' (W \ K)) := measure_union_le _ _
        _ = ν (U \ K) + ν (W \ K) := by rw [measure_preimage_add_right]
        _ < η + η := ENNReal.add_lt_add hUK_lt hWK_lt
        _ = ENNReal.ofReal (ε / 2) := by
            rw [← ENNReal.ofReal_add hη_pos.le hη_pos.le]
            ring_nf
    have hshift_eq : ν (((· + (-(g + d))) ⁻¹' W) \ ((· + (-g)) ⁻¹' W)) =
        ν (((· + (-d)) ⁻¹' W) \ W) := by
      rw [← htrans_diff, measure_preimage_add_right]
    have hreal_diff_lt :
        ν.real (((· + (-(g + d))) ⁻¹' W) \ ((· + (-g)) ⁻¹' W)) < ε / 2 := by
      have hfin_diff : ν (((· + (-(g + d))) ⁻¹' W) \ ((· + (-g)) ⁻¹' W)) ≠ ∞ := by
        rw [hshift_eq]
        exact (hmeas_diff_lt.trans_le le_top).ne
      have hlt_enn : ENNReal.ofReal (ν.real (((· + (-(g + d))) ⁻¹' W) \ ((· + (-g)) ⁻¹' W))) <
          ENNReal.ofReal (ε / 2) := by
        rwa [ofReal_measureReal hfin_diff, hshift_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt_enn
    have hcov_fin : ν (A₂ ∪ (((· + (-(g + d))) ⁻¹' W) \ ((· + (-g)) ⁻¹' W))) ≠ ∞ := by
      refine (measure_union_lt_top hA₂_fin.lt_top ?_).ne
      rw [hshift_eq]
      exact hmeas_diff_lt.trans_le le_top
    have hle1 : smoothedSlice ν W E₀ x (g + d) ≤
        smoothedSlice ν W E₀ x g +
          ν.real (((· + (-(g + d))) ⁻¹' W) \ ((· + (-g)) ⁻¹' W)) :=
      (measureReal_mono hcovA hcov_fin).trans (measureReal_union_le _ _)
    linarith
  refine ⟨V, hVo.mem_nhds h0V, hV_symm, fun x g d hdV ↦ abs_lt.mpr ⟨?_, hstep x g d hdV⟩⟩
  have hrev := hstep x (g + d) (-d) (hV_symm d hdV)
  rw [add_neg_cancel_right] at hrev
  linarith

private lemma null_separation_strip_of_mem_essentialValues {X G : Type*} [MeasurableSpace X]
    {μ : Measure X} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G] {ν : Measure G}
    {e : X ≃ᵐ X} {φ : X → G} {W : Set G} {E₀ : Set (X × G)}
    {b : G} (hb : b ∈ essentialValues e.toEquiv φ μ)
    {V : Set G} (hbV : (· + (-b)) ⁻¹' V ∈ 𝓝 b) (hVsymm : ∀ v ∈ V, -v ∈ V)
    {δ : ℝ} (q : ℚ)
    (hVunif : ∀ (x : X) (g d : G), d ∈ V →
      |smoothedSlice ν W E₀ x (g + d) - smoothedSlice ν W E₀ x g| < 2 * δ)
    {f₁ f g : X → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hskew_eq : ∀ (n : ℤ) (x : X),
      smoothedSlice ν W E₀ ((e.toEquiv ^ n) x) (birkhoffSumInt e.toEquiv φ n x) = f₁ x)
    (hcontra : ∀ x y : X,
      |smoothedSlice ν W E₀ y b - f₁ x| < 2 * δ →
        (f x < (q : ℝ) - δ ∧ (q : ℝ) + δ < g x) →
        (f y < (q : ℝ) - δ ∧ (q : ℝ) + δ < g y) → False) :
    μ {x : X | f x < (q : ℝ) - δ ∧ (q : ℝ) + δ < g x} = 0 := by
  let A : Set X := {x : X | f x < (q : ℝ) - δ ∧ (q : ℝ) + δ < g x}
  have hAm : MeasurableSet A :=
    (measurableSet_lt hfm measurable_const).inter (measurableSet_lt measurable_const hgm)
  by_contra hA_ne
  obtain ⟨n, hn_pos⟩ := hb A hAm (pos_iff_ne_zero.mpr hA_ne) _ hbV
  obtain ⟨x, hxA, hnxA, hsV⟩ := nonempty_of_measure_ne_zero hn_pos.ne'
  let s : G := birkhoffSumInt e.toEquiv φ n x
  have hdV : b - s ∈ V := by
    have hneg : s + -b ∈ V := hsV
    simpa only [neg_add_rev, neg_neg, sub_eq_add_neg, add_comm] using hVsymm _ hneg
  have hunif := hVunif ((e.toEquiv ^ n) x) s (b - s) hdV
  rw [add_sub_cancel, hskew_eq n x] at hunif
  exact hcontra x ((e.toEquiv ^ n) x) hunif hxA hnxA

private lemma ae_smoothedSlice_eq_of_mem_essentialValues {X G : Type*} [MeasurableSpace X]
    {μ : Measure X} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {ν : Measure G} [ν.IsAddHaarMeasure]
    {e : X ≃ᵐ X} {φ : X → G} (hφ : Measurable φ)
    {W : Set G} (hWm : MeasurableSet W) (hWfin : ν W ≠ ∞)
    {E₀ : Set (X × G)} (hE₀m : MeasurableSet E₀)
    (hE₀_inv : ∀ n : ℤ, ⇑((skewProductMeasurableEquiv e hφ).toEquiv ^ n) ⁻¹' E₀ = E₀)
    {b : G} (hb : b ∈ essentialValues e.toEquiv φ μ) :
    ∀ᵐ x ∂μ, smoothedSlice ν W E₀ x b = smoothedSlice ν W E₀ x 0 := by
  let f₁ : X → ℝ := fun x ↦ smoothedSlice ν W E₀ x 0
  let f₂ : X → ℝ := fun x ↦ smoothedSlice ν W E₀ x b
  have hf₁m : Measurable f₁ := measurable_smoothedSlice (ν := ν) hWm hE₀m 0
  have hf₂m : Measurable f₂ := measurable_smoothedSlice (ν := ν) hWm hE₀m b
  have hsep_null : ∀ (q : ℚ) (m : ℕ),
      μ {x : X | f₁ x < (q : ℝ) - 1 / (m + 1 : ℝ) ∧ (q : ℝ) + 1 / (m + 1 : ℝ) < f₂ x} = 0 ∧
        μ {x : X | f₂ x < (q : ℝ) - 1 / (m + 1 : ℝ) ∧ (q : ℝ) + 1 / (m + 1 : ℝ) < f₁ x} = 0 := by
    intro q m
    let δ : ℝ := 1 / (m + 1 : ℝ)
    obtain ⟨V, hV0, hVsymm, hVunif⟩ :=
      exists_nhds_zero_smoothedSlice_uniform (X := X) (ν := ν) hWm hWfin E₀ (ε := 2 * δ)
        (by positivity)
    have hbV : (· + (-b)) ⁻¹' V ∈ 𝓝 b :=
      (continuous_id.add continuous_const |>.continuousAt).preimage_mem_nhds (by simpa using hV0)
    have hinv₀ : ∀ (n : ℤ) (x : X),
        smoothedSlice ν W E₀ ((e.toEquiv ^ n) x) (birkhoffSumInt e.toEquiv φ n x) = f₁ x := by
      intro n x
      simpa only [zero_add] using smoothedSlice_skew_invariant (ν := ν) hφ W hE₀_inv n x 0
    refine ⟨?_, ?_⟩
    · exact null_separation_strip_of_mem_essentialValues hb hbV hVsymm q hVunif
        hf₁m hf₂m hinv₀ fun x y habs hx hy ↦
          by linarith [(abs_lt.mp habs).2, show f₁ x < (q : ℝ) - δ from hx.1,
            show (q : ℝ) + δ < smoothedSlice ν W E₀ y b from hy.2]
    · exact null_separation_strip_of_mem_essentialValues hb hbV hVsymm q hVunif
        hf₂m hf₁m hinv₀ fun x y habs hx hy ↦
          by linarith [(abs_lt.mp habs).1, show (q : ℝ) + δ < f₁ x from hx.2,
            show smoothedSlice ν W E₀ y b < (q : ℝ) - δ from hy.1]
  rw [ae_iff]
  have hcov : {x : X | f₂ x ≠ f₁ x} ⊆
      ⋃ p : ℚ × ℕ,
        ({x : X | f₁ x < (p.1 : ℝ) - 1 / (p.2 + 1 : ℝ) ∧
            (p.1 : ℝ) + 1 / (p.2 + 1 : ℝ) < f₂ x} ∪
          {x : X | f₂ x < (p.1 : ℝ) - 1 / (p.2 + 1 : ℝ) ∧
            (p.1 : ℝ) + 1 / (p.2 + 1 : ℝ) < f₁ x}) := by
    intro x hne
    have hsep : ∀ u v : ℝ, u < v →
        ∃ (q : ℚ) (m : ℕ), u < (q : ℝ) - 1 / (m + 1 : ℝ) ∧ (q : ℝ) + 1 / (m + 1 : ℝ) < v := by
      intro u v huv
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by linarith : 0 < (v - u) / 3)
      obtain ⟨q, hq1, hq2⟩ :=
        exists_rat_btwn (by linarith : u + 1 / (m + 1 : ℝ) < v - 1 / (m + 1 : ℝ))
      exact ⟨q, m, by linarith, by linarith⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨q, m, h1, h2⟩ := hsep (f₂ x) (f₁ x) hlt
      exact mem_iUnion.mpr ⟨(q, m), Or.inr ⟨h1, h2⟩⟩
    · obtain ⟨q, m, h1, h2⟩ := hsep (f₁ x) (f₂ x) hgt
      exact mem_iUnion.mpr ⟨(q, m), Or.inl ⟨h1, h2⟩⟩
  refine measure_mono_null hcov (measure_iUnion_null fun ⟨q, m⟩ ↦ ?_)
  exact measure_union_null (hsep_null q m).1 (hsep_null q m).2

private lemma measure_inter_sdiff_eq_zero_of_restrict_eq {G : Type*} [MeasurableSpace G]
    {ν : Measure G} {B S₁ S₂ : Set G} (hS₂m : MeasurableSet S₂)
    (hres : ν.restrict (B ∩ S₁) = ν.restrict (B ∩ S₂)) :
    ν (B ∩ (S₁ \ S₂)) = 0 := by
  have heval := congrArg (fun m : Measure G ↦ m S₂ᶜ) hres
  rw [Measure.restrict_apply hS₂m.compl, Measure.restrict_apply hS₂m.compl] at heval
  have h0 : S₂ᶜ ∩ (B ∩ S₂) = ∅ := by ext z; simp; tauto
  have h1 : S₂ᶜ ∩ (B ∩ S₁) = B ∩ (S₁ \ S₂) := by ext z; simp [Set.mem_sdiff]; tauto
  rwa [h0, measure_empty, h1] at heval

/-- **Essential-Value Fiber Translation Invariance.** Let `(X, μ)` be an `s`-finite measure space,
`e : X ≃ᵐ X` a `μ`-preserving automorphism, `G` a second-countable locally compact Hausdorff
abelian topological group with Borel $\sigma$-algebra and additive Haar measure `ν`, and `φ : X → G`
a measurable cocycle. If `E ⊆ X × G` is measurable and `(μ.prod ν)`-almost invariant under
`skewProduct (e : X → X) φ`, then for every `a ∈ essentialValues e.toEquiv φ μ`,
`(fun p : X × G ↦ (p.1, p.2 + a)) ⁻¹' E =ᵐ[μ.prod ν] E`. -/
theorem ae_preimage_add_right_of_mem_essentialValues {X G : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {e : X ≃ᵐ X} (he : MeasurePreserving e μ μ)
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [ν.IsAddHaarMeasure] {φ : X → G} (hφ : Measurable φ)
    {E : Set (X × G)} (hEm : MeasurableSet E)
    (hE_inv : (skewProduct (e : X → X) φ) ⁻¹' E =ᵐ[μ.prod ν] E)
    {a : G} (ha : a ∈ essentialValues e.toEquiv φ μ) :
    ((fun p : X × G ↦ (p.1, p.2 + a)) ⁻¹' E : Set (X × G)) =ᵐ[μ.prod ν] E := by
  -- Step 1: Replace `E` by a strictly `ℤ`-orbit-invariant measurable representative `E₀`.
  let F := skewProductMeasurableEquiv e hφ
  have hF_mp : MeasurePreserving F (μ.prod ν) (μ.prod ν) :=
    he.skewProductMeasurableEquiv_prod hφ
  obtain ⟨E₀, hE₀m, hE₀_ae, hE₀_inv⟩ := exists_strict_zpow_invariant_ae_eq hF_mp hEm hE_inv
  let T_a : X × G ≃ᵐ X × G :=
    MeasurableEquiv.refl X |>.prodCongr (MeasurableEquiv.addRight a)
  have hTa_mp : MeasurePreserving T_a (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).prod (measurePreserving_add_right ν a)
  have hTa_congr : ((T_a : X × G → X × G) ⁻¹' E₀ : Set (X × G)) =ᵐ[μ.prod ν]
      (T_a : X × G → X × G) ⁻¹' E :=
    hTa_mp.quasiMeasurePreserving.preimage_ae_eq hE₀_ae
  suffices hE₀_shift : ((T_a : X × G → X × G) ⁻¹' E₀ : Set (X × G)) =ᵐ[μ.prod ν] E₀ from
    hTa_congr.symm.trans (hE₀_shift.trans hE₀_ae)
  -- Step 2: Build a countable `π`-system generating the Borel `σ`-algebra of `G` and test
  -- smoothed slices across a `σ`-finite exhaustion `(B k)`.
  let gen : ℕ → Set G := MeasurableSpace.natGeneratingSequence G
  let W_pi : Finset ℕ → Set G := fun I ↦ ⋂ i ∈ I, gen i
  have hW_pi_m : ∀ I : Finset ℕ, MeasurableSet (W_pi I) := fun I ↦
    Finset.measurableSet_biInter I fun i _ ↦ MeasurableSpace.measurableSet_natGeneratingSequence i
  let C : Set (Set G) := Set.range W_pi
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨I₁, rfl⟩ _ ⟨I₂, rfl⟩ _
    refine ⟨I₁ ∪ I₂, ?_⟩
    ext z
    simp only [W_pi, mem_iInter, Finset.mem_union, mem_inter_iff]
    exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), fun i hi ↦ h i (Or.inr hi)⟩,
      fun ⟨h1, h2⟩ i hi ↦ hi.elim (h1 i) (h2 i)⟩
  have hC_gen : (‹MeasurableSpace G› : MeasurableSpace G) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ ⟨I, hI⟩ ↦ hI ▸ hW_pi_m I)
    rw [← MeasurableSpace.generateFrom_natGeneratingSequence G]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨{n}, by simp [W_pi, gen]⟩
  let B : ℕ → Set G := spanningSets ν
  have hB_m : ∀ k : ℕ, MeasurableSet (B k) := measurableSet_spanningSets ν
  have hB_fin : ∀ k : ℕ, ν (B k) ≠ ∞ := fun k ↦ (measure_spanningSets_lt_top ν k).ne
  have hae_grid : ∀ᵐ x ∂μ, ∀ p : ℕ × Finset ℕ,
      ν ((B p.1 ∩ W_pi p.2) ∩ Prod.mk x ⁻¹' ((T_a : X × G → X × G) ⁻¹' E₀)) =
        ν ((B p.1 ∩ W_pi p.2) ∩ Prod.mk x ⁻¹' E₀) := by
    rw [ae_all_iff]
    rintro ⟨k, I⟩
    let W := B k ∩ W_pi I
    have hWm : MeasurableSet W := (hB_m k).inter (hW_pi_m I)
    have hWfin : ν W ≠ ∞ := ne_top_of_le_ne_top (hB_fin k) (measure_mono inter_subset_left)
    filter_upwards [ae_smoothedSlice_eq_of_mem_essentialValues hφ hWm hWfin hE₀m hE₀_inv ha]
      with x hx
    have hpre_eq : (· + a) ⁻¹' (((· + (-a)) ⁻¹' W) ∩ Prod.mk x ⁻¹' E₀) =
        W ∩ Prod.mk x ⁻¹' ((T_a : X × G → X × G) ⁻¹' E₀) := by
      ext z
      simp only [mem_preimage, mem_inter_iff, add_neg_cancel_right]
      rfl
    have h1_fin : ν (W ∩ Prod.mk x ⁻¹' ((T_a : X × G → X × G) ⁻¹' E₀)) ≠ ∞ :=
      ne_top_of_le_ne_top hWfin (measure_mono inter_subset_left)
    have h0_fin : ν (W ∩ Prod.mk x ⁻¹' E₀) ≠ ∞ :=
      ne_top_of_le_ne_top hWfin (measure_mono inter_subset_left)
    have hreal_eq : ν.real (W ∩ Prod.mk x ⁻¹' ((T_a : X × G → X × G) ⁻¹' E₀)) =
        ν.real (W ∩ Prod.mk x ⁻¹' E₀) := by
      have hleft : ν.real (W ∩ Prod.mk x ⁻¹' ((T_a : X × G → X × G) ⁻¹' E₀)) =
          smoothedSlice ν W E₀ x a := by
        simp only [smoothedSlice, Measure.real, ← hpre_eq, measure_preimage_add_right]
      have hright : ν.real (W ∩ Prod.mk x ⁻¹' E₀) = smoothedSlice ν W E₀ x 0 := by
        simp [smoothedSlice]
      rw [hleft, hright, hx]
    exact (measureReal_eq_measureReal_iff h1_fin h0_fin).mp hreal_eq
  -- Step 3: Deduce by `π`-`λ` uniqueness on each slice that `(T_a ⁻¹' E₀)_x Δ E_{0,x}` is null,
  -- then integrate over `x` via Tonelli (`Measure.prod_apply`).
  have hae_slice : ∀ᵐ x ∂μ,
      ν (symmDiff (Prod.mk x ⁻¹' ((T_a : X × G → X × G) ⁻¹' E₀)) (Prod.mk x ⁻¹' E₀)) = 0 := by
    filter_upwards [hae_grid] with x hx
    let S₁ : Set G := Prod.mk x ⁻¹' ((T_a : X × G → X × G) ⁻¹' E₀)
    let S₀ : Set G := Prod.mk x ⁻¹' E₀
    have hS₁m : MeasurableSet S₁ := (T_a.measurable hE₀m).preimage measurable_prodMk_left
    have hS₀m : MeasurableSet S₀ := hE₀m.preimage measurable_prodMk_left
    have hk_eq : ∀ k : ℕ, ν.restrict (B k ∩ S₁) = ν.restrict (B k ∩ S₀) := by
      intro k
      have hfin1 : IsFiniteMeasure (ν.restrict (B k ∩ S₁)) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top ν k)⟩
      refine ext_of_generate_finite C hC_gen hC_pi (fun s hs ↦ ?_) ?_
      · rcases hs with ⟨I, rfl⟩
        rw [Measure.restrict_apply (hW_pi_m I), Measure.restrict_apply (hW_pi_m I)]
        simpa only [S₁, S₀, inter_assoc, inter_left_comm (W_pi I) (B k)] using hx (k, I)
      · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
        have huniv : W_pi ∅ = univ := by simp [W_pi]
        simpa only [S₁, S₀, huniv, inter_univ] using hx (k, ∅)
    have hcov : symmDiff S₁ S₀ ⊆ ⋃ k : ℕ, B k ∩ symmDiff S₁ S₀ := by
      intro z hz
      obtain ⟨k, hk⟩ := mem_iUnion.mp (iUnion_spanningSets ν ▸ mem_univ z)
      exact mem_iUnion.mpr ⟨k, hk, hz⟩
    refine measure_mono_null hcov (measure_iUnion_null fun k ↦ ?_)
    have hdiff1 : ν (B k ∩ (S₁ \ S₀)) = 0 :=
      measure_inter_sdiff_eq_zero_of_restrict_eq hS₀m (hk_eq k)
    have hdiff2 : ν (B k ∩ (S₀ \ S₁)) = 0 :=
      measure_inter_sdiff_eq_zero_of_restrict_eq hS₁m (hk_eq k).symm
    have hunion : B k ∩ symmDiff S₁ S₀ = (B k ∩ (S₁ \ S₀)) ∪ (B k ∩ (S₀ \ S₁)) := by
      ext z; simp [Set.mem_symmDiff, Set.mem_sdiff]; tauto
    rw [hunion]
    exact measure_union_null hdiff1 hdiff2
  rw [ae_eq_set]
  have hmeas_symm : MeasurableSet (symmDiff ((T_a : X × G → X × G) ⁻¹' E₀) E₀) :=
    (T_a.measurable hE₀m).symmDiff hE₀m
  have hprod_zero : (μ.prod ν) (symmDiff ((T_a : X × G → X × G) ⁻¹' E₀) E₀) = 0 := by
    rw [Measure.prod_apply hmeas_symm]
    exact (lintegral_congr_ae hae_slice).trans lintegral_zero
  exact ⟨measure_mono_null subset_union_left hprod_zero,
    measure_mono_null subset_union_right hprod_zero⟩

/-- Null-measurable version of `ae_preimage_add_right_of_mem_essentialValues`. -/
theorem NullMeasurableSet.ae_preimage_add_right_of_mem_essentialValues {X G : Type*}
    [MeasurableSpace X] {μ : Measure X} [SFinite μ] {e : X ≃ᵐ X} (he : MeasurePreserving e μ μ)
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [ν.IsAddHaarMeasure] {φ : X → G} (hφ : Measurable φ)
    {E : Set (X × G)} (hEm : NullMeasurableSet E (μ.prod ν))
    (hE_inv : (skewProduct (e : X → X) φ) ⁻¹' E =ᵐ[μ.prod ν] E)
    {a : G} (ha : a ∈ essentialValues e.toEquiv φ μ) :
    ((fun p : X × G ↦ (p.1, p.2 + a)) ⁻¹' E : Set (X × G)) =ᵐ[μ.prod ν] E := by
  rcases hEm with ⟨E', hE'm, hEE'⟩
  have hskew_mp : MeasurePreserving (skewProduct (e : X → X) φ) (μ.prod ν) (μ.prod ν) :=
    he.skewProduct_prod_addHaar hφ
  have hE'_inv : (skewProduct (e : X → X) φ) ⁻¹' E' =ᵐ[μ.prod ν] E' :=
    (hskew_mp.quasiMeasurePreserving.preimage_ae_eq hEE').symm.trans (hE_inv.trans hEE')
  have hTa_mp : MeasurePreserving (fun p : X × G ↦ (p.1, p.2 + a)) (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).prod (measurePreserving_add_right ν a)
  exact (hTa_mp.quasiMeasurePreserving.preimage_ae_eq hEE').trans
    ((MeasureTheory.ae_preimage_add_right_of_mem_essentialValues he hφ hE'm hE'_inv ha).trans
      hEE'.symm)

end FiberInvariance

/-! ### 2. Schmidt's Essential-Values Ergodicity Criterion -/

section SchmidtCriterion

/-- **Forward Direction of Schmidt's Criterion.** If `skewProduct (e : X → X) φ` is ergodic with
respect to `μ.prod ν` for an `s`-finite open-positive measure `ν` on a topological abelian group
`G`, then `essentialValues e.toEquiv φ μ = Set.univ`. -/
theorem essentialValues_eq_univ_of_ergodic_skewProduct {X G : Type*} [MeasurableSpace X]
    {μ : Measure X} {e : X ≃ᵐ X}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {ν : Measure G} [SFinite ν] [ν.IsOpenPosMeasure]
    {φ : X → G} (hφ : Measurable φ)
    (herg : Ergodic (skewProduct (e : X → X) φ) (μ.prod ν)) :
    essentialValues e.toEquiv φ μ = Set.univ := by
  let F := skewProductMeasurableEquiv e hφ
  ext a
  simp only [mem_univ, iff_true, mem_essentialValues_iff]
  intro A hAm hApos U hU
  -- Step 1: Isolate open neighborhoods `V ∋ 0` and `V_a = V + a` with `a + (V - V) ⊆ U`.
  have hcont : ContinuousAt (fun q : G × G ↦ a + (q.1 - q.2)) (0, 0) :=
    (continuous_const.add (continuous_fst.sub continuous_snd)).continuousAt
  have hprod_nhds : (fun q : G × G ↦ a + (q.1 - q.2)) ⁻¹' U ∈ 𝓝 ((0 : G), (0 : G)) :=
    hcont.preimage_mem_nhds (by simpa using hU)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hprod_nhds
  rcases hprod_nhds with ⟨W₁, hW₁, W₂, hW₂, hWsub⟩
  let V : Set G := interior (W₁ ∩ W₂)
  have hVo : IsOpen V := isOpen_interior
  have h0V : (0 : G) ∈ V := mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hW₁ hW₂)
  have hV_pos : 0 < ν V := hVo.measure_pos ν ⟨0, h0V⟩
  let V_a : Set G := (· + (-a)) ⁻¹' V
  have hVa_o : IsOpen V_a := hVo.preimage (continuous_id.add continuous_const)
  have ha_Va : a ∈ V_a := by simpa [V_a] using h0V
  have hVa_pos : 0 < ν V_a := hVa_o.measure_pos ν ⟨a, ha_Va⟩
  -- Step 2: Form the skew-invariant orbit `O` of `S₂ = A × V_a`; ergodicity gives `S₁ ∩ O > 0`.
  let S₁ : Set (X × G) := A ×ˢ V
  let S₂ : Set (X × G) := A ×ˢ V_a
  have hS₂m : MeasurableSet S₂ := hAm.prod hVa_o.measurableSet
  have hS₁_pos : 0 < (μ.prod ν) S₁ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hApos.ne' hV_pos.ne'
  have hS₂_pos : 0 < (μ.prod ν) S₂ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hApos.ne' hVa_pos.ne'
  let O : Set (X × G) := ⋃ n : ℤ, ⇑(F.toEquiv ^ n) ⁻¹' S₂
  have hOm : MeasurableSet O :=
    MeasurableSet.iUnion fun n ↦ measurable_zpow_equiv F n hS₂m
  have hO_pos : 0 < (μ.prod ν) O :=
    hS₂_pos.trans_le (measure_mono fun p hp ↦ mem_iUnion.mpr ⟨0, by simpa using hp⟩)
  have hO_inv : (skewProduct (e : X → X) φ) ⁻¹' O = O := by
    ext p
    change F.toEquiv p ∈ O ↔ p ∈ O
    simp only [O, mem_iUnion, mem_preimage, ← Equiv.Perm.mul_apply, ← zpow_add_one]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, hn⟩, fun ⟨n, hn⟩ ↦ ⟨n - 1, by simpa [sub_add_cancel] using hn⟩⟩
  have hO_inv_ae : ((skewProduct (e : X → X) φ) ⁻¹' O : Set (X × G)) =ᵐ[μ.prod ν] O := by
    rw [hO_inv]
  rcases herg.measure_self_or_compl_eq_zero hOm.nullMeasurableSet hO_inv_ae with hO0 | hOc0
  · exact False.elim (hO_pos.ne' hO0)
  · have hS₁O_pos : 0 < (μ.prod ν) (S₁ ∩ O) := by
      have hcov : S₁ ⊆ (S₁ ∩ O) ∪ Oᶜ := fun p hp ↦ by
        by_cases hpO : p ∈ O
        · exact Or.inl ⟨hp, hpO⟩
        · exact Or.inr hpO
      have hle : (μ.prod ν) S₁ ≤ (μ.prod ν) (S₁ ∩ O) + (μ.prod ν) Oᶜ :=
        (measure_mono hcov).trans (measure_union_le _ _)
      rw [hOc0, add_zero] at hle
      exact hS₁_pos.trans_le hle
    -- Step 3: Pick `n : ℤ` with `(μ.prod ν) (S₁ ∩ F⁻ⁿ S₂) > 0` and project to the base return set.
    have hne : ∃ n : ℤ, (μ.prod ν) (S₁ ∩ ⇑(F.toEquiv ^ n) ⁻¹' S₂) ≠ 0 := by
      by_contra hall0
      push Not at hall0
      have hiU : S₁ ∩ O = ⋃ n : ℤ, (S₁ ∩ ⇑(F.toEquiv ^ n) ⁻¹' S₂) := inter_iUnion S₁ _
      rw [hiU] at hS₁O_pos
      exact hS₁O_pos.ne' (measure_iUnion_null hall0)
    obtain ⟨n, hn_ne⟩ := hne
    let R : Set X := {x ∈ A | (e.toEquiv ^ n) x ∈ A ∧ birkhoffSumInt e.toEquiv φ n x ∈ U}
    have hsub : S₁ ∩ ⇑(F.toEquiv ^ n) ⁻¹' S₂ ⊆ R ×ˢ V := by
      rintro ⟨x, g⟩ ⟨⟨hxA, hgV⟩, hmem2⟩
      have hpow : (F.toEquiv ^ n) (x, g) =
          ((e.toEquiv ^ n) x, g + birkhoffSumInt e.toEquiv φ n x) := by
        rw [skewProductMeasurableEquiv_toEquiv, skewProductEquiv_zpow_apply]
      rw [mem_preimage, hpow] at hmem2
      obtain ⟨hnxA, hgVa⟩ := hmem2
      have hv1 : g + birkhoffSumInt e.toEquiv φ n x + -a ∈ V := hgVa
      have hsum_mem : birkhoffSumInt e.toEquiv φ n x ∈ U := by
        have hmem_prod : (g + birkhoffSumInt e.toEquiv φ n x + -a, g) ∈ W₁ ×ˢ W₂ :=
          Set.mk_mem_prod (interior_subset hv1).1 (interior_subset hgV).2
        have halg : a + ((g + birkhoffSumInt e.toEquiv φ n x + -a) - g) =
            birkhoffSumInt e.toEquiv φ n x := by abel
        simpa only [mem_preimage, halg] using hWsub hmem_prod
      exact ⟨⟨hxA, hnxA, hsum_mem⟩, hgV⟩
    have hprod_pos : 0 < (μ.prod ν) (R ×ˢ V) :=
      (pos_iff_ne_zero.mpr hn_ne).trans_le (measure_mono hsub)
    rw [Measure.prod_prod] at hprod_pos
    exact ⟨n, pos_iff_ne_zero.mpr (left_ne_zero_of_mul hprod_pos.ne')⟩

/-- **Converse Direction of Schmidt's Criterion.** Over an ergodic `μ`-preserving automorphism
`e : X ≃ᵐ X` on an `s`-finite space and an LCA Haar fiber `(G, ν)`, if
`essentialValues e.toEquiv φ μ = Set.univ`, then `skewProduct (e : X → X) φ` is ergodic with
respect to `μ.prod ν`. -/
theorem ergodic_skewProduct_of_essentialValues_eq_univ {X G : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {e : X ≃ᵐ X} (he_erg : Ergodic e μ)
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [ν.IsAddHaarMeasure] {φ : X → G} (hφ : Measurable φ)
    (hess : essentialValues e.toEquiv φ μ = Set.univ) :
    Ergodic (skewProduct (e : X → X) φ) (μ.prod ν) := by
  have hmp : MeasurePreserving (skewProduct (e : X → X) φ) (μ.prod ν) (μ.prod ν) :=
    he_erg.toMeasurePreserving.skewProduct_prod_addHaar hφ
  refine Ergodic.of_preimage_eq hmp fun E hEm hE_strict ↦ ?_
  have hE_inv : ((skewProduct (e : X → X) φ) ⁻¹' E : Set (X × G)) =ᵐ[μ.prod ν] E := by
    rw [hE_strict]
  -- Step 1: By essential-value fullness, `T_a ⁻¹' E =ᵐ E`; form the product difference set `D`.
  have hshift : ∀ a : G,
      (μ.prod ν) (symmDiff ((fun p : X × G ↦ (p.1, p.2 + a)) ⁻¹' E) E) = 0 := by
    intro a
    have ha : a ∈ essentialValues e.toEquiv φ μ := by rw [hess]; exact mem_univ a
    have hae := ae_preimage_add_right_of_mem_essentialValues he_erg.toMeasurePreserving hφ hEm
      hE_inv ha
    exact (ae_eq_set.mp hae).1 |> fun h1 ↦
      measure_union_null h1 (ae_eq_set.mp hae).2
  let D : Set ((X × G) × G) :=
    symmDiff ((fun q : (X × G) × G ↦ (q.1.1, q.1.2 + q.2)) ⁻¹' E) (Prod.fst ⁻¹' E)
  have hDm : MeasurableSet D :=
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add measurable_snd) hEm).symmDiff
        (measurable_fst hEm)
  have hD_null : ((μ.prod ν).prod ν) D = 0 := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hDm, Measure.prod_apply
      (measurable_swap hDm)]
    have hslice : ∀ a : G, (μ.prod ν) (Prod.mk a ⁻¹' (Prod.swap ⁻¹' D)) = 0 := by
      intro a
      have hset : Prod.mk a ⁻¹' (Prod.swap ⁻¹' D) =
          symmDiff ((fun p : X × G ↦ (p.1, p.2 + a)) ⁻¹' E) E := rfl
      rw [hset, hshift a]
    simp [hslice]
  -- Step 2: Fubini/Tonelli on `D` implies almost every fiber `E_x` is `ν`-null or `ν`-conull.
  have hν_univ_pos : 0 < ν (univ : Set G) := isOpen_univ.measure_pos ν ⟨0, mem_univ 0⟩
  have hp_ae : ∀ᵐ p : X × G ∂(μ.prod ν), ν (Prod.mk p ⁻¹' D) = 0 := by
    rw [Measure.prod_apply hDm] at hD_null
    exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left hDm)).mp hD_null
  have hx_ae : ∀ᵐ x : X ∂μ, ν (Prod.mk x ⁻¹' E) = 0 ∨ ν (Prod.mk x ⁻¹' Eᶜ) = 0 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (measurable_measure_prodMk_left hDm)
      measurable_const)] at hp_ae
    filter_upwards [hp_ae] with x hx
    obtain ⟨g, hg⟩ := hx.exists
    by_cases hmem : (x, g) ∈ E
    · refine Or.inr ?_
      have hset : Prod.mk (x, g) ⁻¹' D = (· + g) ⁻¹' (Prod.mk x ⁻¹' Eᶜ) := by
        ext a
        simp [D, Set.mem_symmDiff, hmem, add_comm g a]
      rw [hset, measure_preimage_add_right] at hg
      exact hg
    · refine Or.inl ?_
      have hset : Prod.mk (x, g) ⁻¹' D = (· + g) ⁻¹' (Prod.mk x ⁻¹' E) := by
        ext a
        simp [D, Set.mem_symmDiff, hmem, add_comm g a]
      rw [hset, measure_preimage_add_right] at hg
      exact hg
  -- Step 3: Approximate `E` a.e. by the cylinder `B × univ` and conclude from ergodicity of `e`.
  let B : Set X := {x : X | 0 < ν (Prod.mk x ⁻¹' E)}
  have hBm : MeasurableSet B :=
    measurableSet_lt measurable_const (measurable_measure_prodMk_left hEm)
  have hEB_ae : E =ᵐ[μ.prod ν] B ×ˢ (univ : Set G) := by
    rw [ae_eq_set]
    have h1 : (μ.prod ν) (E \ (B ×ˢ univ)) = 0 := by
      rw [Measure.prod_apply (hEm.diff (hBm.prod .univ))]
      have h0 : ∀ᵐ x ∂μ, ν (Prod.mk x ⁻¹' (E \ (B ×ˢ univ))) = 0 := by
        refine Eventually.of_forall fun x ↦ ?_
        by_cases hxB : x ∈ B
        · have hempty : Prod.mk x ⁻¹' (E \ (B ×ˢ univ)) = ∅ := by
            ext g; simp [hxB]
          rw [hempty, measure_empty]
        · have hsub : Prod.mk x ⁻¹' (E \ (B ×ˢ univ)) ⊆ Prod.mk x ⁻¹' E :=
            preimage_mono sdiff_subset
          exact measure_mono_null hsub (nonpos_iff_eq_zero.mp (not_lt.mp hxB))
      exact (lintegral_congr_ae h0).trans lintegral_zero
    have h2 : (μ.prod ν) ((B ×ˢ univ) \ E) = 0 := by
      rw [Measure.prod_apply ((hBm.prod .univ).diff hEm)]
      have h0 : ∀ᵐ x ∂μ, ν (Prod.mk x ⁻¹' ((B ×ˢ univ) \ E)) = 0 := by
        filter_upwards [hx_ae] with x hx
        by_cases hxB : x ∈ B
        · rcases hx with hE0 | hEc0
          · have hxB' : 0 < ν (Prod.mk x ⁻¹' E) := hxB
            exact False.elim (hxB'.ne' hE0)
          · have hsub : Prod.mk x ⁻¹' ((B ×ˢ univ) \ E) ⊆ Prod.mk x ⁻¹' Eᶜ := by
              intro g hg; exact hg.2
            exact measure_mono_null hsub hEc0
        · have hempty : Prod.mk x ⁻¹' ((B ×ˢ univ) \ E) = ∅ := by
            ext g; simp [hxB]
          rw [hempty, measure_empty]
      exact (lintegral_congr_ae h0).trans lintegral_zero
    exact ⟨h1, h2⟩
  have hB_inv : ((e : X → X) ⁻¹' B : Set X) =ᵐ[μ] B := by
    have hpre_prod : (skewProduct (e : X → X) φ) ⁻¹' (B ×ˢ (univ : Set G)) =
        ((e : X → X) ⁻¹' B) ×ˢ (univ : Set G) := by
      ext ⟨x, g⟩; simp
    have hprod_inv : (((e : X → X) ⁻¹' B) ×ˢ (univ : Set G) : Set (X × G)) =ᵐ[μ.prod ν]
        B ×ˢ (univ : Set G) := by
      rw [← hpre_prod]
      exact (hmp.quasiMeasurePreserving.preimage_ae_eq hEB_ae).symm.trans
        (hE_inv.trans hEB_ae)
    have hsymm_prod : (μ.prod ν) ((symmDiff ((e : X → X) ⁻¹' B) B) ×ˢ (univ : Set G)) = 0 := by
      have hset : (symmDiff ((e : X → X) ⁻¹' B) B) ×ˢ (univ : Set G) =
          symmDiff (((e : X → X) ⁻¹' B) ×ˢ univ) (B ×ˢ univ) := by
        ext ⟨x, g⟩; simp [Set.mem_symmDiff]
      rw [hset]
      exact measure_union_null (ae_eq_set.mp hprod_inv).1 (ae_eq_set.mp hprod_inv).2
    rw [Measure.prod_prod] at hsymm_prod
    have hsymm_B : μ (symmDiff ((e : X → X) ⁻¹' B) B) = 0 :=
      (mul_eq_zero.mp hsymm_prod).resolve_right hν_univ_pos.ne'
    exact ae_eq_set.mpr ⟨measure_mono_null subset_union_left hsymm_B,
      measure_mono_null subset_union_right hsymm_B⟩
  rw [eventuallyEmptyOrUniv_iff']
  rcases he_erg.measure_self_or_compl_eq_zero hBm.nullMeasurableSet hB_inv with hB0 | hBc0
  · refine Or.inl (hEB_ae.trans (ae_eq_empty.mpr ?_))
    rw [Measure.prod_prod, hB0, zero_mul]
  · refine Or.inr (hEB_ae.trans (ae_eq_univ.mpr ?_))
    have hcompl : (B ×ˢ (univ : Set G))ᶜ = Bᶜ ×ˢ (univ : Set G) := by ext ⟨x, g⟩; simp
    rw [hcompl, Measure.prod_prod, hBc0, zero_mul]

/-- **Schmidt's Essential-Values Ergodicity Criterion.** Let `(X, μ)` be an `s`-finite measure
space, `e : X ≃ᵐ X` an ergodic `μ`-preserving measurable automorphism, `G` a second-countable
locally compact Hausdorff abelian topological group with Borel $\sigma$-algebra and additive Haar
measure `ν`, and `φ : X → G` a measurable cocycle. Then `skewProduct (e : X → X) φ` is ergodic
with respect to `μ.prod ν` if and only if `essentialValues e.toEquiv φ μ = Set.univ`. -/
theorem ergodic_skewProduct_iff_essentialValues_eq_univ {X G : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {e : X ≃ᵐ X} (he_erg : Ergodic e μ)
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [ν.IsAddHaarMeasure] {φ : X → G} (hφ : Measurable φ) :
    Ergodic (skewProduct (e : X → X) φ) (μ.prod ν) ↔
      essentialValues e.toEquiv φ μ = Set.univ :=
  ⟨essentialValues_eq_univ_of_ergodic_skewProduct hφ,
    ergodic_skewProduct_of_essentialValues_eq_univ he_erg hφ⟩

end SchmidtCriterion

/-! ### 3. Positive-Time, Integer, and Real Specializations -/

section Specializations

/-- Sufficient condition for skew-product ergodicity via positive-time essential values: if
`posEssentialValues (e : X → X) φ μ = Set.univ`, then `skewProduct (e : X → X) φ` is ergodic with
respect to `μ.prod ν`. -/
theorem ergodic_skewProduct_of_posEssentialValues_eq_univ {X G : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {e : X ≃ᵐ X} (he_erg : Ergodic e μ)
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [ν.IsAddHaarMeasure] {φ : X → G} (hφ : Measurable φ)
    (hpos : posEssentialValues (e : X → X) φ μ = Set.univ) :
    Ergodic (skewProduct (e : X → X) φ) (μ.prod ν) := by
  refine ergodic_skewProduct_of_essentialValues_eq_univ he_erg hφ ?_
  refine Subset.antisymm (subset_univ _) ?_
  rw [← hpos]
  exact posEssentialValues_subset_essentialValues e.toEquiv φ μ

/-- When `(X, μ)` is an atomless $\sigma$-finite countably separated space and `skewProduct e φ`
is conservative with respect to `μ.prod ν`, ergodicity of `skewProduct (e : X → X) φ` is
equivalent to `posEssentialValues (e : X → X) φ μ = Set.univ`. -/
theorem ergodic_skewProduct_iff_posEssentialValues_eq_univ_of_conservative {X G : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] {μ : Measure X} [SigmaFinite μ]
    [IsAtomless μ] {e : X ≃ᵐ X} (he_erg : Ergodic e μ)
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [ν.IsAddHaarMeasure] {φ : X → G} (hφ : Measurable φ)
    (hcons : Conservative (skewProduct (e : X → X) φ) (μ.prod ν)) :
    Ergodic (skewProduct (e : X → X) φ) (μ.prod ν) ↔
      posEssentialValues (e : X → X) φ μ = Set.univ := by
  rw [ergodic_skewProduct_iff_essentialValues_eq_univ he_erg hφ,
    posEssentialValues_eq_essentialValues_of_conservative he_erg hφ hcons]

/-- Specialization of Schmidt's ergodicity criterion to integer-valued cocycles `φ : X → ℤ` and
counting measure `Measure.count` on `ℤ`. -/
theorem ergodic_skewProduct_int_iff_essentialValues_eq_univ {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {e : X ≃ᵐ X} (he_erg : Ergodic e μ)
    {φ : X → ℤ} (hφ : Measurable φ) :
    Ergodic (skewProduct (e : X → X) φ) (μ.prod Measure.count) ↔
      essentialValues e.toEquiv φ μ = Set.univ := by
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure ℤ) := ⟨fun K hK ↦ by
    rw [Measure.count_apply_finite _ hK.finite_of_discrete]
    exact ENNReal.natCast_lt_top _⟩
  have : (Measure.count : Measure ℤ).IsAddHaarMeasure := ⟨⟩
  exact ergodic_skewProduct_iff_essentialValues_eq_univ he_erg hφ

/-- Generator criterion for `ℤ`-valued cocycles: if `1` or `-1` belongs to
`essentialValues e.toEquiv φ μ`, then `skewProduct (e : X → X) φ` is ergodic with respect to
`μ.prod Measure.count`. -/
theorem ergodic_skewProduct_int_of_mem_essentialValues {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {e : X ≃ᵐ X} (he_erg : Ergodic e μ)
    {φ : X → ℤ} (hφ : Measurable φ)
    (hgen : (1 : ℤ) ∈ essentialValues e.toEquiv φ μ ∨ (-1 : ℤ) ∈ essentialValues e.toEquiv φ μ) :
    Ergodic (skewProduct (e : X → X) φ) (μ.prod Measure.count) := by
  rw [ergodic_skewProduct_int_iff_essentialValues_eq_univ he_erg hφ]
  let H : AddSubgroup ℤ := essentialValuesSubgroup he_erg.toMeasurePreserving hφ
  have h1 : (1 : ℤ) ∈ H := by
    rcases hgen with h1 | hm1
    · exact h1
    · simpa using H.neg_mem hm1
  ext k
  simp only [mem_univ, iff_true]
  change k ∈ H
  have hk : k • (1 : ℤ) ∈ H := H.zsmul_mem h1 k
  rwa [smul_eq_mul, mul_one] at hk

/-- Positive-time generator criterion for `ℤ`-valued cocycles: if `1` or `-1` belongs to
`posEssentialValues (e : X → X) φ μ`, then `skewProduct (e : X → X) φ` is ergodic with respect to
`μ.prod Measure.count`. -/
theorem ergodic_skewProduct_int_of_mem_posEssentialValues {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {e : X ≃ᵐ X} (he_erg : Ergodic e μ)
    {φ : X → ℤ} (hφ : Measurable φ)
    (hgen : (1 : ℤ) ∈ posEssentialValues (e : X → X) φ μ ∨
      (-1 : ℤ) ∈ posEssentialValues (e : X → X) φ μ) :
    Ergodic (skewProduct (e : X → X) φ) (μ.prod Measure.count) := by
  refine ergodic_skewProduct_int_of_mem_essentialValues he_erg hφ ?_
  rcases hgen with h1 | hm1
  · exact Or.inl (posEssentialValues_subset_essentialValues e.toEquiv φ μ h1)
  · exact Or.inr (posEssentialValues_subset_essentialValues e.toEquiv φ μ hm1)

/-- Specialization of Schmidt's ergodicity criterion to real-valued cocycles `φ : X → ℝ` and
Lebesgue measure `volume` on `ℝ`. -/
theorem ergodic_skewProduct_real_iff_essentialValues_eq_univ {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {e : X ≃ᵐ X} (he_erg : Ergodic e μ)
    {φ : X → ℝ} (hφ : Measurable φ) :
    Ergodic (skewProduct (e : X → X) φ) (μ.prod volume) ↔
      essentialValues e.toEquiv φ μ = Set.univ :=
  ergodic_skewProduct_iff_essentialValues_eq_univ he_erg hφ

end Specializations

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

private def boolNotMeasurableEquiv : Bool ≃ᵐ Bool where
  toEquiv := Equiv.swap false true
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

private lemma coe_boolNotMeasurableEquiv : (boolNotMeasurableEquiv : Bool → Bool) = Bool.not := by
  ext b; cases b <;> rfl

/-- Positive ergodicity witness: on `(Bool, uniformBoolMeasure, Bool.not)`, the indicator cocycle
`boolHalfModTwoObs : Bool → Fin 2` induces an ergodic skew product on `Bool × Fin 2` with respect
to `uniformBoolMeasure.prod Measure.count`. -/
theorem ergodic_skewProduct_bool_finTwo :
    Ergodic (skewProduct Bool.not boolHalfModTwoObs)
      (uniformBoolMeasure.prod (Measure.count : Measure (Fin 2))) := by
  have : (Measure.count : Measure (Fin 2)).IsAddHaarMeasure := ⟨⟩
  have herg_base : Ergodic boolNotMeasurableEquiv uniformBoolMeasure := by
    rw [coe_boolNotMeasurableEquiv]
    exact ergodic_not_uniformBoolMeasure
  have herg := ergodic_skewProduct_of_posEssentialValues_eq_univ (ν := Measure.count) herg_base
    (measurable_of_countable boolHalfModTwoObs)
    (by rw [coe_boolNotMeasurableEquiv]; exact posEssentialValues_bool_finTwo_eq_univ)
  rwa [coe_boolNotMeasurableEquiv] at herg

/-- Negative ergodicity witness: on `(Bool, uniformBoolMeasure, Bool.not)`, the constant cocycle
`fun _ ↦ (1 : ℤ)` preserves `uniformBoolMeasure.prod Measure.count` but is not ergodic because its
essential-values subgroup is `2ℤ ≠ ℤ`. -/
theorem not_ergodic_skewProduct_bool_const_one_int :
    ¬ Ergodic (skewProduct Bool.not (fun _ ↦ (1 : ℤ)))
      (uniformBoolMeasure.prod Measure.count) := by
  have herg_base : Ergodic boolNotMeasurableEquiv uniformBoolMeasure := by
    rw [coe_boolNotMeasurableEquiv]
    exact ergodic_not_uniformBoolMeasure
  rw [← coe_boolNotMeasurableEquiv,
    ergodic_skewProduct_int_iff_essentialValues_eq_univ herg_base measurable_const]
  intro huniv
  have h1 : (1 : ℤ) ∈ essentialValues boolNotMeasurableEquiv.toEquiv
      (fun _ ↦ (1 : ℤ)) uniformBoolMeasure := by
    rw [huniv]
    exact mem_univ 1
  change (1 : ℤ) ∈ essentialValues (Equiv.swap false true) (fun _ ↦ (1 : ℤ)) uniformBoolMeasure
    at h1
  rw [essentialValues_bool_const_one_int, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff] at h1
  rcases h1 with ⟨q, hq⟩
  rw [zsmul_eq_mul] at hq
  omega

/-- Combined separation witness for Schmidt's ergodicity criterion over the ergodic base
`(Bool, uniformBoolMeasure, Bool.not)`: `boolHalfModTwoObs` into `Fin 2` yields an ergodic skew
product, whereas the constant cocycle `1 : ℤ` yields a measure-preserving non-ergodic skew
product. -/
theorem exists_skewProduct_ergodicity_witnesses :
    Ergodic (skewProduct Bool.not boolHalfModTwoObs)
      (uniformBoolMeasure.prod (Measure.count : Measure (Fin 2))) ∧
    MeasurePreserving (skewProduct Bool.not (fun _ ↦ (1 : ℤ)))
      (uniformBoolMeasure.prod Measure.count) (uniformBoolMeasure.prod Measure.count) ∧
    ¬ Ergodic (skewProduct Bool.not (fun _ ↦ (1 : ℤ)))
      (uniformBoolMeasure.prod Measure.count) :=
  ⟨ergodic_skewProduct_bool_finTwo,
    measurePreserving_not_uniformBoolMeasure.skewProduct_prod_count measurable_const,
    not_ergodic_skewProduct_bool_const_one_int⟩

end Witnesses

end MeasureTheory
