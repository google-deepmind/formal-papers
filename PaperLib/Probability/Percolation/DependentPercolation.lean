/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.ContactProcessPhaseTransition.OrientedContour
public import TauCeti.Probability.Independence.DisjointBlocks

import TauCeti.Probability.Independence.InfinitePi

/-!
# Disjoint-Block Factorization and Finite-Range Dependent Oriented Percolation

This module develops two general percolation tools above `BernoulliProduct` and `OrientedContour`,
all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Disjoint-block product factorization (`Measure.infinitePi` and `iIndepFun`)**: finite
   intersections of events measurable with respect to disjoint coordinate blocks
   (`TauCeti.Probability.blockSigma`) factor into products of individual event probabilities under
   any mutually independent family `iIndepFun` and in particular under `Measure.infinitePi`.
2. **Modular coloring and finite-range $K$-dependent oriented percolation on $\mathbb{N}^2$**:
   a finite subset $S \subseteq \mathbb{N}^2$ contains a congruence class modulo $K \ge 1$ of
   cardinality at least $|S| / K^2$, whose distinct sites are separated in $\ell^\infty$ distance by
   at least $K$. Combining this coloring with the directed dual-contour extraction of
   `OrientedContour` (`ProbabilityTheory.anchorDualContours`,
   `ProbabilityTheory.contourClosedSites`) gives explicit Peierls survival lower bounds for
   arbitrary finite-range $K$-dependent site processes on $\mathbb{N}^2$ without invoking
   Liggett–Schonmann–Stacey domination.

## Main definitions

- `ProbabilityTheory.gridModClass`: congruence class of sites in `S : Finset (ℕ × ℕ)` with fixed
  remainder pair modulo `K`.

## Main results

- `ProbabilityTheory.iIndepFun.measure_biInter_eq_prod`,
  `ProbabilityTheory.iIndepFun.measureReal_biInter_eq_prod`: finite-product probability
  factorization over events measurable with respect to pairwise disjoint coordinate blocks.
- `ProbabilityTheory.infinitePi_measure_biInter_eq_prod`,
  `ProbabilityTheory.infinitePi_measureReal_biInter_eq_prod`,
  `ProbabilityTheory.infinitePi_measureReal_biInter_compl_eq_prod`: disjoint-block product
  factorization under `Measure.infinitePi`.
- `ProbabilityTheory.exists_le_mul_card_gridModClass`, `ProbabilityTheory.lInf_ge_of_eq_mod`,
  `ProbabilityTheory.lInf_ge_of_mem_gridModClass`: $\mathbb{N}^2$ congruence-class pigeonhole
  extraction and $\ell^\infty$ separation.
- `ProbabilityTheory.one_sub_measureReal_preimage_orientedInfEvent_le`,
  `ProbabilityTheory.one_sub_measureReal_preimage_orientedInfEvent_le_closed`,
  `ProbabilityTheory.one_sub_measureReal_preimage_orientedInfEvent_le_of_infinitePi`: Peierls
  survival bounds for finite-range $K$-dependent oriented percolation and disjoint-block product
  factors.
- `ProbabilityTheory.exists_dependentOrientedPercolation_witness`,
  `ProbabilityTheory.exists_dependentOrientedPercolation_extinction_witness`: concrete
  supercritical survival and subcritical extinction examples.

## References

- G. Grimmett, *Percolation*, 2nd edition, Springer, 1999,
  doi:10.1007/978-3-662-03981-6.
- B. Bollobás and O. Riordan, *Percolation*, Cambridge University Press, 2006,
  doi:10.1017/cbo9781139167383.
- T. E. Harris, *A lower bound for the critical probability in a certain percolation process*,
  Math. Proc. Cambridge Philos. Soc. **56** (1960), 13–20,
  doi:10.1017/s0305004100034241.
- T. M. Liggett, R. H. Schonmann, and A. M. Stacey, *Domination by product measures*,
  Ann. Probab. **25** (1997), 71–95, doi:10.1214/aop/1024404279.
* Janko Gravner, Alexander Holroyd, Sangchul Lee, David Sivakoff, *Polluted Modified Bootstrap
  Percolation*, arXiv:2503.15746 (2025) (source licensed under CC BY 4.0).

## Tags

percolation, dependent percolation, Peierls argument, oriented percolation, product measure
-/

public section

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal

/-! ### Disjoint-block factorization under `iIndepFun` and `Measure.infinitePi` -/

section BlockIndependence

/-- Finite intersection of events measurable with respect to pairwise disjoint blocks of a
mutually independent family `Z` factors as the product of their probabilities. -/
theorem iIndepFun.measure_biInter_eq_prod {Ω ι κ : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [∀ i, MeasurableSpace (β i)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ∀ i, Ω → β i} (hZ : iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i))
    {F : κ → Set ι} {E : κ → Set Ω} {S : Finset κ}
    (hdisj : (S : Set κ).Pairwise (Function.onFun Disjoint F))
    (hE : ∀ k ∈ S, MeasurableSet[TauCeti.Probability.blockSigma Z (F k)] (E k)) :
    μ (⋂ k ∈ S, E k) = ∏ k ∈ S, μ (E k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs_disj : (s : Set κ).Pairwise (Function.onFun Disjoint F) :=
      hdisj.mono (Finset.subset_insert a s)
    have hs_meas : ∀ k ∈ s, MeasurableSet[TauCeti.Probability.blockSigma Z (F k)] (E k) :=
      fun k hk ↦ hE k (Finset.mem_insert_of_mem hk)
    have ha_meas : MeasurableSet[TauCeti.Probability.blockSigma Z (F a)] (E a) :=
      hE a (Finset.mem_insert_self a s)
    let U : Set ι := ⋃ k ∈ s, F k
    have hU_meas : MeasurableSet[TauCeti.Probability.blockSigma Z U] (⋂ k ∈ s, E k) := by
      refine Finset.measurableSet_biInter s fun k hk ↦ ?_
      exact (TauCeti.Probability.blockSigma_mono
        (Set.subset_biUnion_of_mem (u := F) hk)) _ (hs_meas k hk)
    have haU : Disjoint (F a) U := by
      rw [Set.disjoint_iUnion₂_right]
      intro k hk
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hk))
        (fun hka ↦ ha (hka ▸ hk))
    have hindep :=
      (TauCeti.Probability.indep_blockSigma_of_disjoint hZ hZ_meas haU).indepSet_of_measurableSet
        ha_meas hU_meas
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, hindep.measure_inter_eq_mul,
      ih hs_disj hs_meas]

/-- Real-valued probability factorization for events measurable with respect to pairwise disjoint
blocks of a mutually independent family `Z`. -/
theorem iIndepFun.measureReal_biInter_eq_prod {Ω ι κ : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [∀ i, MeasurableSpace (β i)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ∀ i, Ω → β i} (hZ : iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i))
    {F : κ → Set ι} {E : κ → Set Ω} {S : Finset κ}
    (hdisj : (S : Set κ).Pairwise (Function.onFun Disjoint F))
    (hE : ∀ k ∈ S, MeasurableSet[TauCeti.Probability.blockSigma Z (F k)] (E k)) :
    μ.real (⋂ k ∈ S, E k) = ∏ k ∈ S, μ.real (E k) := by
  simp only [measureReal_def, hZ.measure_biInter_eq_prod hZ_meas hdisj hE, ENNReal.toReal_prod]

/-- Under `Measure.infinitePi P`, finite intersections of events measurable with respect to pairwise
disjoint coordinate blocks factor into the product of their probabilities. -/
theorem infinitePi_measure_biInter_eq_prod {ι κ : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {F : κ → Set ι} {E : κ → Set (∀ i, α i)} {S : Finset κ}
    (hdisj : (S : Set κ).Pairwise (Function.onFun Disjoint F))
    (hE : ∀ k ∈ S,
      MeasurableSet[TauCeti.Probability.blockSigma (fun i (ω : ∀ j, α j) ↦ ω i) (F k)] (E k)) :
    Measure.infinitePi P (⋂ k ∈ S, E k) = ∏ k ∈ S, Measure.infinitePi P (E k) :=
  (TauCeti.Probability.iIndepFun_eval_infinitePi P).measure_biInter_eq_prod
    (fun i ↦ measurable_pi_apply i) hdisj hE

/-- Real-valued disjoint-block factorization under `Measure.infinitePi P`. -/
theorem infinitePi_measureReal_biInter_eq_prod {ι κ : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {F : κ → Set ι} {E : κ → Set (∀ i, α i)} {S : Finset κ}
    (hdisj : (S : Set κ).Pairwise (Function.onFun Disjoint F))
    (hE : ∀ k ∈ S,
      MeasurableSet[TauCeti.Probability.blockSigma (fun i (ω : ∀ j, α j) ↦ ω i) (F k)] (E k)) :
    (Measure.infinitePi P).real (⋂ k ∈ S, E k) = ∏ k ∈ S, (Measure.infinitePi P).real (E k) :=
  (TauCeti.Probability.iIndepFun_eval_infinitePi P).measureReal_biInter_eq_prod
    (fun i ↦ measurable_pi_apply i) hdisj hE

/-- Complement real-valued disjoint-block factorization under `Measure.infinitePi P`:
$\mathbb{P}(\bigcap_{k \in S} E_k^c) = \prod_{k \in S} (1 - \mathbb{P}(E_k))$. -/
theorem infinitePi_measureReal_biInter_compl_eq_prod {ι κ : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (P : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)]
    {F : κ → Set ι} {E : κ → Set (∀ i, α i)} {S : Finset κ}
    (hdisj : (S : Set κ).Pairwise (Function.onFun Disjoint F))
    (hE : ∀ k ∈ S,
      MeasurableSet[TauCeti.Probability.blockSigma (fun i (ω : ∀ j, α j) ↦ ω i) (F k)] (E k)) :
    (Measure.infinitePi P).real (⋂ k ∈ S, (E k)ᶜ) =
      ∏ k ∈ S, (1 - (Measure.infinitePi P).real (E k)) := by
  rw [infinitePi_measureReal_biInter_eq_prod P hdisj (fun k hk ↦ (hE k hk).compl)]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk_amb : MeasurableSet (E k) :=
    TauCeti.Probability.blockSigma_le (F k) (fun i _ ↦ measurable_pi_apply i) _ (hE k hk)
  exact probReal_compl_eq_one_sub hk_amb

end BlockIndependence

/-! ### Congruence coloring and $\ell^\infty$ separation on $\mathbb{N}^2$ -/

section ModColoring

/-- Congruence class of sites in `S : Finset (ℕ × ℕ)` having remainder `c : ℕ × ℕ` modulo `K`. -/
@[expose] def gridModClass (K : ℕ) (c : ℕ × ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  S.filter fun z ↦ (z.1 % K, z.2 % K) = c

/-- Definitional expansion of `gridModClass`. -/
theorem gridModClass_def (K : ℕ) (c : ℕ × ℕ) (S : Finset (ℕ × ℕ)) :
    gridModClass K c S = S.filter fun z ↦ (z.1 % K, z.2 % K) = c := rfl

/-- Membership characterization for `gridModClass`. -/
@[simp, grind =]
theorem mem_gridModClass_iff {K : ℕ} {c : ℕ × ℕ} {S : Finset (ℕ × ℕ)} {z : ℕ × ℕ} :
    z ∈ gridModClass K c S ↔ z ∈ S ∧ (z.1 % K, z.2 % K) = c :=
  Finset.mem_filter

/-- Every `gridModClass K c S` is a subset of `S`. -/
theorem gridModClass_subset (K : ℕ) (c : ℕ × ℕ) (S : Finset (ℕ × ℕ)) :
    gridModClass K c S ⊆ S :=
  Finset.filter_subset _ _

/-- **2D modular pigeonhole principle**: for any `1 ≤ K` and finite `S : Finset (ℕ × ℕ)`, some
remainder pair `c ∈ Finset.range K ×ˢ Finset.range K` captures at least `|S| / K²` sites. -/
theorem exists_le_mul_card_gridModClass {K : ℕ} (hK : 1 ≤ K) (S : Finset (ℕ × ℕ)) :
    ∃ c ∈ Finset.range K ×ˢ Finset.range K, S.card ≤ K ^ 2 * (gridModClass K c S).card := by
  classical
  let colors : Finset (ℕ × ℕ) := Finset.range K ×ˢ Finset.range K
  have hcol_ne : colors.Nonempty :=
    ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hK, Finset.mem_range.mpr hK⟩⟩
  have hpart : S = colors.biUnion fun c ↦ gridModClass K c S := by
    ext z
    simp only [Finset.mem_biUnion, mem_gridModClass_iff, colors, Finset.mem_product,
      Finset.mem_range]
    exact ⟨fun hz ↦ ⟨(z.1 % K, z.2 % K), ⟨Nat.mod_lt _ hK, Nat.mod_lt _ hK⟩, hz, rfl⟩,
      fun ⟨_, _, hz, _⟩ ↦ hz⟩
  have hcard : S.card = ∑ c ∈ colors, (gridModClass K c S).card := by
    conv_lhs => rw [hpart]
    exact Finset.card_biUnion fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
      hne ((mem_gridModClass_iff.mp hz₁).2.symm.trans (mem_gridModClass_iff.mp hz₂).2)
  have hle : ∑ _c ∈ colors, S.card ≤
      ∑ c ∈ colors, colors.card * (gridModClass K c S).card := by
    simp [Finset.sum_const, ← Finset.mul_sum, ← hcard]
  obtain ⟨c, hc, hmax⟩ := Finset.exists_le_of_sum_le hcol_ne hle
  refine ⟨c, hc, hmax.trans_eq ?_⟩
  simp [colors, sq]

/-- Two distinct sites in the same modulo-`K` congruence class are separated by at least `K` in
$\ell^\infty$ distance. -/
theorem lInf_ge_of_eq_mod {K : ℕ} {z w : ℕ × ℕ} (hzw : z ≠ w)
    (hmod : (z.1 % K, z.2 % K) = (w.1 % K, w.2 % K)) :
    K ≤ max ((z.1 : ℤ) - w.1).natAbs ((z.2 : ℤ) - w.2).natAbs := by
  have hm := Prod.mk.inj hmod
  have hcoord : ∀ a b : ℕ, a ≠ b → a % K = b % K → K ≤ ((a : ℤ) - b).natAbs := by
    intro a b hab hmodab
    have hd : (K : ℤ) ∣ ((a : ℤ) - b) := Int.ModEq.dvd (by exact_mod_cast hmodab.symm)
    have hnat : K ∣ ((a : ℤ) - b).natAbs := Int.natCast_dvd.mp hd
    exact Nat.le_of_dvd (by omega) hnat
  by_cases h1 : z.1 = w.1
  · have h2 : z.2 ≠ w.2 := fun h2 ↦ hzw (Prod.ext h1 h2)
    exact (hcoord z.2 w.2 h2 hm.2).trans (le_max_right _ _)
  · exact (hcoord z.1 w.1 h1 hm.1).trans (le_max_left _ _)

/-- Distinct elements of `gridModClass K c S` are separated by $\ell^\infty$ distance $\ge K$. -/
theorem lInf_ge_of_mem_gridModClass {K : ℕ} {c : ℕ × ℕ} {S : Finset (ℕ × ℕ)} {z w : ℕ × ℕ}
    (hz : z ∈ gridModClass K c S) (hw : w ∈ gridModClass K c S) (hzw : z ≠ w) :
    K ≤ max ((z.1 : ℤ) - w.1).natAbs ((z.2 : ℤ) - w.2).natAbs :=
  lInf_ge_of_eq_mod hzw ((mem_gridModClass_iff.mp hz).2.trans (mem_gridModClass_iff.mp hw).2.symm)

end ModColoring

/-! ### Peierls survival bounds for finite-range dependent oriented percolation -/

section DependentOrientedPercolation

private lemma mem_unitChain_dist_le :
    ∀ (l : List (ℤ × ℤ)) {u z : ℤ × ℤ}, l.head? = some u →
      List.IsChain (fun a b : ℤ × ℤ ↦ (b.1 - a.1).natAbs + (b.2 - a.2).natAbs = 1) l →
      z ∈ l → (z.1 - u.1).natAbs + (z.2 - u.2).natAbs ≤ l.length
  | [], _, _, hhd, _, _ => by simp at hhd
  | a :: xs, u, z, hhd, hc, hz => by
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    rcases List.mem_cons.mp hz with rfl | hmem
    · simp
    · cases xs with
      | nil => simp at hmem
      | cons b ys =>
        rw [List.isChain_cons_cons] at hc
        have ih := mem_unitChain_dist_le (b :: ys) rfl hc.2 hmem
        simp only [List.length_cons] at ih ⊢
        omega

private lemma finite_anchorDualContours_aux (k : ℕ) : (anchorDualContours k).Finite := by
  classical
  let R : ℕ := 2 * k + 2
  let box : Finset (ℤ × ℤ) :=
    Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hsub : anchorDualContours k ⊆
      Set.range (fun f : Fin (2 * k + 1) → box ↦ List.ofFn fun i ↦ (f i).val) := by
    intro c hc
    obtain ⟨hlen, hhd, _, _, _, hchain, _⟩ := mem_anchorDualContours_iff.mp hc
    have hmem_box : ∀ z ∈ c, z ∈ box := fun z hz ↦ by
      have hdist := mem_unitChain_dist_le c hhd hchain hz
      rw [hlen] at hdist
      simp only [box, Finset.mem_product, Finset.mem_Icc]
      omega
    refine ⟨fun i ↦ ⟨c[i.cast hlen.symm], hmem_box _ (List.getElem_mem _)⟩, ?_⟩
    refine List.ext_getElem (by simp [hlen]) fun j hj₁ hj₂ ↦ ?_
    rw [List.getElem_ofFn]
    rfl
  exact (Set.finite_range _).subset hsub

private lemma summable_dependentPeierlsSeries {ε₀ : ℝ} (hε0 : 0 ≤ ε₀) (hε1 : ε₀ < 1 / 16) :
    Summable (fun m : ℕ ↦ (16 * ε₀) ^ (m + 2)) :=
  (summable_nat_add_iff 2).mpr
    (summable_geometric_of_lt_one (mul_nonneg (by norm_num) hε0) (by linarith))

private lemma measure_contourClosedSites_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (X : Ω → ℕ × ℕ → Bool) {K : ℕ} (hK : 1 ≤ K) {ε₀ : ℝ}
    (hε0 : 0 ≤ ε₀) (hε1 : ε₀ ≤ 1)
    (hbound : ∀ c ∈ Finset.range K ×ˢ Finset.range K, ∀ T : Finset (ℕ × ℕ),
      (∀ z ∈ T, (z.1 % K, z.2 % K) = c) →
        μ.real {ω | ∀ z ∈ T, X ω z = false} ≤ ε₀ ^ (2 * K ^ 2 * T.card))
    {m : ℕ} {c : List (ℤ × ℤ)} (hc : c ∈ anchorDualContours (m + 2)) :
    μ {ω | ∀ z ∈ contourClosedSites c, X ω z = false} ≤ ENNReal.ofReal (ε₀ ^ (m + 2)) := by
  obtain ⟨col, hcol, hcard_col⟩ := exists_le_mul_card_gridModClass hK (contourClosedSites c)
  let T := gridModClass K col (contourClosedSites c)
  have hsub : {ω | ∀ z ∈ contourClosedSites c, X ω z = false} ⊆
      {ω | ∀ z ∈ T, X ω z = false} :=
    fun ω hω z hz ↦ hω z (gridModClass_subset K col (contourClosedSites c) hz)
  have hmono : μ.real {ω | ∀ z ∈ contourClosedSites c, X ω z = false} ≤
      μ.real {ω | ∀ z ∈ T, X ω z = false} :=
    measureReal_mono hsub (measure_ne_top μ _)
  have hmod : μ.real {ω | ∀ z ∈ T, X ω z = false} ≤ ε₀ ^ (2 * K ^ 2 * T.card) :=
    hbound col hcol T fun z hz ↦ (mem_gridModClass_iff.mp hz).2
  have hexp : m + 2 ≤ 2 * K ^ 2 * T.card := calc
    m + 2 ≤ 2 * (contourClosedSites c).card := le_two_mul_card_contourClosedSites hc
    _ ≤ 2 * (K ^ 2 * T.card) := Nat.mul_le_mul_left 2 hcard_col
    _ = 2 * K ^ 2 * T.card := by ring
  have hpow : ε₀ ^ (2 * K ^ 2 * T.card) ≤ ε₀ ^ (m + 2) := pow_le_pow_of_le_one hε0 hε1 hexp
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal (hmono.trans (hmod.trans hpow))

private lemma measure_rowContourUnion_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (X : Ω → ℕ × ℕ → Bool) {K : ℕ} (hK : 1 ≤ K) {ε₀ : ℝ}
    (hε0 : 0 ≤ ε₀) (hε1 : ε₀ ≤ 1)
    (hbound : ∀ c ∈ Finset.range K ×ˢ Finset.range K, ∀ T : Finset (ℕ × ℕ),
      (∀ z ∈ T, (z.1 % K, z.2 % K) = c) →
        μ.real {ω | ∀ z ∈ T, X ω z = false} ≤ ε₀ ^ (2 * K ^ 2 * T.card))
    (m : ℕ) :
    μ (⋃ c ∈ anchorDualContours (m + 2), {ω | ∀ z ∈ contourClosedSites c, X ω z = false}) ≤
      ENNReal.ofReal ((1 / 4 : ℝ) * (16 * ε₀) ^ (m + 2)) := by
  classical
  let F := (finite_anchorDualContours_aux (m + 2)).toFinset
  have hEq : (⋃ c ∈ anchorDualContours (m + 2),
      {ω | ∀ z ∈ contourClosedSites c, X ω z = false}) =
      ⋃ c ∈ F, {ω | ∀ z ∈ contourClosedSites c, X ω z = false} := by
    simp [F]
  rw [hEq]
  refine (measure_biUnion_finset_le F _).trans
    ((Finset.sum_le_sum fun c hcF ↦ measure_contourClosedSites_le X hK hε0 hε1 hbound
      ((Set.Finite.mem_toFinset _).mp hcF)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hcard : F.card ≤ 4 ^ (2 * (m + 2) - 1) :=
    Set.ncard_coe_finset F ▸ (Set.Finite.coe_toFinset _).symm ▸ ncard_anchorDualContours_le _
  refine ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (pow_nonneg hε0 _)).trans_eq ?_)
  push_cast
  rw [show (4 : ℝ) ^ (2 * (m + 2) - 1) = (1 / 4 : ℝ) * (16 : ℝ) ^ (m + 2) by
    rw [show 2 * (m + 2) - 1 = 2 * m + 3 by omega, show (16 : ℝ) = 4 ^ 2 by norm_num,
      ← pow_mul, show 2 * (m + 2) = 2 * m + 3 + 1 by omega, pow_succ']
    ring, mul_pow]
  ring

/-- **Dependent oriented Peierls series bound**: if every monochrome finite set $T$ modulo $K \ge 1$
has probability at most $\varepsilon_0^{2 K^2 |T|}$ of being entirely closed under $X$, with
$0 \le \varepsilon_0 < 1/16$, then
$$
  1 - \mathbb{P}(X \in \mathcal{S}_\infty^{\mathrm{op}})
  \le \varepsilon_0^{2 K^2} + \frac{1}{4} \sum_{m=0}^{\infty} (16 \varepsilon_0)^{m + 2}.
$$ -/
theorem one_sub_measureReal_preimage_orientedInfEvent_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Ω → ℕ × ℕ → Bool) (hX : Measurable X)
    {K : ℕ} (hK : 1 ≤ K) {ε₀ : ℝ} (hε0 : 0 ≤ ε₀) (hε1 : ε₀ < 1 / 16)
    (hbound : ∀ c ∈ Finset.range K ×ˢ Finset.range K, ∀ T : Finset (ℕ × ℕ),
      (∀ z ∈ T, (z.1 % K, z.2 % K) = c) →
        μ.real {ω | ∀ z ∈ T, X ω z = false} ≤ ε₀ ^ (2 * K ^ 2 * T.card)) :
    1 - μ.real (X ⁻¹' orientedInfEvent) ≤
      ε₀ ^ (2 * K ^ 2) + (1 / 4 : ℝ) * ∑' m : ℕ, (16 * ε₀) ^ (m + 2) := by
  classical
  have hεle : ε₀ ≤ 1 := by linarith
  let rowEv (m : ℕ) : Set Ω :=
    ⋃ c ∈ anchorDualContours (m + 2), {ω | ∀ z ∈ contourClosedSites c, X ω z = false}
  -- Step 1: Cover non-percolating configurations by closed origin or a closed anchor contour.
  have hcov : (X ⁻¹' orientedInfEvent)ᶜ ⊆ {ω | X ω (0, 0) = false} ∪ ⋃ m : ℕ, rowEv m := by
    intro ω hω
    cases h0 : X ω (0, 0) with
    | false => exact .inl h0
    | true =>
      have hfin : (orientedWetCluster (X ω)).Finite :=
        Set.not_infinite.mp (by simpa [mem_orientedInfEvent_iff] using hω)
      obtain ⟨k, c, hk2, hc, hcl⟩ :=
        exists_anchorDualContour_closed_of_finite_orientedWetCluster h0 hfin
      exact .inr (Set.mem_iUnion.mpr ⟨k - 2, Set.mem_iUnion₂.mpr
        ⟨c, by rwa [show k - 2 + 2 = k by omega], hcl⟩⟩)
  -- Step 2: Bound the closed-origin event via `T = {(0, 0)}` and each contour level via
  -- `measure_rowContourUnion_le`.
  have h0_mem : (0, 0) ∈ Finset.range K ×ˢ Finset.range K :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hK, Finset.mem_range.mpr hK⟩
  have h0_le : μ.real {ω | X ω (0, 0) = false} ≤ ε₀ ^ (2 * K ^ 2) := by
    have hb := hbound (0, 0) h0_mem {(0, 0)} (by intro z hz; rw [Finset.mem_singleton.mp hz]; rfl)
    simpa using hb
  have h0_meas : μ {ω | X ω (0, 0) = false} ≤ ENNReal.ofReal (ε₀ ^ (2 * K ^ 2)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal h0_le
  -- Step 3: Combine the union bound over levels with `ENNReal.ofReal` series additivity.
  have hnn : ∀ m : ℕ, 0 ≤ (1 / 4 : ℝ) * (16 * ε₀) ^ (m + 2) := fun _ ↦
    mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg (by norm_num) hε0) _)
  have htsum_nn : 0 ≤ (1 / 4 : ℝ) * ∑' m : ℕ, (16 * ε₀) ^ (m + 2) :=
    mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ pow_nonneg (mul_nonneg (by norm_num) hε0) _)
  have hεK_nn : 0 ≤ ε₀ ^ (2 * K ^ 2) := pow_nonneg hε0 _
  have hμ_le : μ (X ⁻¹' orientedInfEvent)ᶜ ≤
      ENNReal.ofReal (ε₀ ^ (2 * K ^ 2) + (1 / 4 : ℝ) * ∑' m : ℕ, (16 * ε₀) ^ (m + 2)) :=
    ((measure_mono hcov).trans (measure_union_le _ _)).trans <| by
      rw [ENNReal.ofReal_add hεK_nn htsum_nn, ← tsum_mul_left,
        ENNReal.ofReal_tsum_of_nonneg hnn ((summable_dependentPeierlsSeries hε0 hε1).mul_left _)]
      exact add_le_add h0_meas ((measure_iUnion_le rowEv).trans
        (tsum_le_tsum fun m ↦ measure_rowContourUnion_le X hK hε0 hεle hbound m))
  rw [← probReal_compl_eq_one_sub (measurableSet_orientedInfEvent.preimage hX), measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_le).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg hεK_nn htsum_nn))

/-- Closed-form dependent oriented Peierls survival bound, evaluating the geometric tail series:
$$
  1 - \mathbb{P}(X \in \mathcal{S}_\infty^{\mathrm{op}})
  \le \varepsilon_0^{2 K^2} + \frac{64 \varepsilon_0^2}{1 - 16 \varepsilon_0}.
$$ -/
theorem one_sub_measureReal_preimage_orientedInfEvent_le_closed {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Ω → ℕ × ℕ → Bool) (hX : Measurable X)
    {K : ℕ} (hK : 1 ≤ K) {ε₀ : ℝ} (hε0 : 0 ≤ ε₀) (hε1 : ε₀ < 1 / 16)
    (hbound : ∀ c ∈ Finset.range K ×ˢ Finset.range K, ∀ T : Finset (ℕ × ℕ),
      (∀ z ∈ T, (z.1 % K, z.2 % K) = c) →
        μ.real {ω | ∀ z ∈ T, X ω z = false} ≤ ε₀ ^ (2 * K ^ 2 * T.card)) :
    1 - μ.real (X ⁻¹' orientedInfEvent) ≤
      ε₀ ^ (2 * K ^ 2) + 64 * ε₀ ^ 2 / (1 - 16 * ε₀) := by
  have hmain := one_sub_measureReal_preimage_orientedInfEvent_le X hX hK hε0 hε1 hbound
  have hr0 : 0 ≤ 16 * ε₀ := mul_nonneg (by norm_num) hε0
  have hr1 : 16 * ε₀ < 1 := by linarith
  have hgeom : ∑' m : ℕ, (16 * ε₀) ^ (m + 2) = (16 * ε₀) ^ 2 / (1 - 16 * ε₀) := by
    calc ∑' m : ℕ, (16 * ε₀) ^ (m + 2)
      _ = ∑' m : ℕ, (16 * ε₀) ^ 2 * (16 * ε₀) ^ m := by
          congr 1 with m; rw [pow_add, mul_comm]
      _ = (16 * ε₀) ^ 2 * ∑' m : ℕ, (16 * ε₀) ^ m := tsum_mul_left
      _ = (16 * ε₀) ^ 2 * (1 - 16 * ε₀)⁻¹ := by rw [tsum_geometric_of_lt_one hr0 hr1]
      _ = (16 * ε₀) ^ 2 / (1 - 16 * ε₀) := (div_eq_mul_inv _ _).symm
  refine hmain.trans_eq ?_
  rw [hgeom]
  ring

/-- **Block-factor $K$-dependent oriented percolation Peierls bound**: under an infinite product
probability law `Measure.infinitePi P`, if `X ω z` depends measurably only on coordinates in a
footprint `F z` such that distinct sites in the same congruence class modulo $K \ge 1$ have disjoint
footprints, and $\mathbb{P}(X(\cdot, z) = \mathrm{false}) \le \varepsilon_0^{2 K^2}$ with
$0 \le \varepsilon_0 < 1/16$, then
$$
  1 - \mathbb{P}(X \in \mathcal{S}_\infty^{\mathrm{op}})
  \le \varepsilon_0^{2 K^2} + \frac{64 \varepsilon_0^2}{1 - 16 \varepsilon_0}.
$$ -/
theorem one_sub_measureReal_preimage_orientedInfEvent_le_of_infinitePi {ι : Type*}
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (P : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (P i)] (X : (∀ i, α i) → ℕ × ℕ → Bool) (F : ℕ × ℕ → Set ι)
    {K : ℕ} (hK : 1 ≤ K) {ε₀ : ℝ} (hε0 : 0 ≤ ε₀) (hε1 : ε₀ < 1 / 16)
    (hX_meas : ∀ z : ℕ × ℕ,
      Measurable[TauCeti.Probability.blockSigma (fun i (ω : ∀ j, α j) ↦ ω i) (F z)]
        fun ω ↦ X ω z)
    (hF_disj : ∀ z w : ℕ × ℕ, z ≠ w → (z.1 % K, z.2 % K) = (w.1 % K, w.2 % K) →
      Disjoint (F z) (F w))
    (hprob : ∀ z : ℕ × ℕ, (Measure.infinitePi P).real {ω | X ω z = false} ≤ ε₀ ^ (2 * K ^ 2)) :
    1 - (Measure.infinitePi P).real (X ⁻¹' orientedInfEvent) ≤
      ε₀ ^ (2 * K ^ 2) + 64 * ε₀ ^ 2 / (1 - 16 * ε₀) := by
  have hX : Measurable X := Measurable.of_eval fun z ↦
    (hX_meas z).mono (TauCeti.Probability.blockSigma_le (F z) fun i _ ↦ measurable_pi_apply i)
      le_rfl
  refine one_sub_measureReal_preimage_orientedInfEvent_le_closed X hX hK hε0 hε1
    fun c _ T hT ↦ ?_
  have hdisj : (T : Set (ℕ × ℕ)).Pairwise (Function.onFun Disjoint F) :=
    fun z hz w hw hzw ↦ hF_disj z w hzw ((hT z hz).trans (hT w hw).symm)
  have hE : ∀ z ∈ T,
      MeasurableSet[TauCeti.Probability.blockSigma (fun i (ω : ∀ j, α j) ↦ ω i) (F z)]
        {ω | X ω z = false} :=
    fun z _ ↦ (measurableSet_singleton false).preimage (hX_meas z)
  rw [show {ω : ∀ i, α i | ∀ z ∈ T, X ω z = false} = ⋂ z ∈ T, {ω | X ω z = false} by ext; simp,
    infinitePi_measureReal_biInter_eq_prod P hdisj hE]
  have hpow : ∏ z ∈ T, (Measure.infinitePi P).real {ω | X ω z = false} ≤
      (ε₀ ^ (2 * K ^ 2)) ^ T.card :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun z _ ↦ hprob z).trans_eq
      (Finset.prod_const _)
  exact hpow.trans_eq (by rw [← pow_mul])

/-- Non-vacuity supercritical witness (`K = 1` recovers high-density independent oriented
percolation with closed-form survival at least `895 / 1024`). -/
theorem exists_dependentOrientedPercolation_witness :
    ∃ (p : unitInterval), (p : ℝ) < 1 ∧
      (895 : ℝ) / 1024 ≤ (orientedQuadMeasure p).real orientedInfEvent := by
  let p : unitInterval := ⟨1023 / 1024, by constructor <;> norm_num⟩
  refine ⟨p, by norm_num [p], ?_⟩
  have hε0 : (0 : ℝ) ≤ 1 / 32 := by norm_num
  have hε1 : (1 : ℝ) / 32 < 1 / 16 := by norm_num
  have hbound := one_sub_measureReal_preimage_orientedInfEvent_le_of_infinitePi
    (ι := ℕ × ℕ) (fun _ ↦ bernoulliMeasure true false p) (fun ω z ↦ ω z) (fun z ↦ {z})
    (K := 1) le_rfl hε0 hε1
    (fun z ↦ TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun i (ω : ℕ × ℕ → Bool) ↦ ω i) (Set.mem_singleton z))
    (fun z w hzw _ ↦ Set.disjoint_singleton.mpr hzw)
    (fun z ↦ by
      have h : (bernoulliHomMeasure (ℕ × ℕ) p).real {ω | ω z = false} = 1 - (p : ℝ) :=
        bernoulliProdMeasure_real_eval_false (fun _ ↦ p) z
      rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def] at h
      rw [h]
      norm_num [p])
  have hpre : ((fun (ω : ℕ × ℕ → Bool) z ↦ ω z) ⁻¹' orientedInfEvent) = orientedInfEvent := rfl
  rw [hpre] at hbound
  change 1 - (bernoulliHomMeasure (ℕ × ℕ) p).real orientedInfEvent ≤ _ at hbound
  rw [← orientedQuadMeasure_def] at hbound
  norm_num at hbound
  linarith

/-- Sharpness witness (`p = 0`): all-false configurations trivially give oriented survival `0`. -/
theorem exists_dependentOrientedPercolation_extinction_witness :
    (orientedQuadMeasure 0).real orientedInfEvent = 0 := by
  simp [← orientedTheta_def]

end DependentOrientedPercolation

end ProbabilityTheory
