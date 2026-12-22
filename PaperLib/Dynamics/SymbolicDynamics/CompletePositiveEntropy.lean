/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.SymbolicDynamics.AmenableEntropy
public import PaperLib.Dynamics.SymbolicDynamics.SubshiftAut
public import PaperLib.Dynamics.TopologicalEntropy.GroupAction

import PaperLib.Dynamics.TopologicalEntropy.AmenableFoelner
import TauCeti.GroupTheory.Amenable.Abelian

/-!
# Topologically Complete Positive Entropy (TCPE)

Defines topologically complete positive entropy (`MulSubshift.HasTCPE`) for group subshifts across
arbitrary compact Hausdorff topological `G`-factors via `Dynamics.actionCoverEntropy`, proves
measurable-space and universe invariance (`MulSubshift.hasTCPE_iff_measurableSpace`,
`MulSubshift.hasTCPE_imp_univ`, `MulSubshift.hasTCPE_iff_univ`) as well as topological-conjugacy
invariance (`MulSubshiftEquiv.hasTCPE_iff`), establishes TCPE for nontrivial full shifts over
countable amenable groups (`MulSubshift.hasTCPE_top`), proves failure of TCPE for subshifts
factoring onto `constBoolSubshift G` over infinite groups and for the empty subshift `⊥`, and
bridges topological TCPE to symbolic factor entropy (`MulSubshift.actionCoverEntropy_le_topEntropy`,
`MulSubshift.HasTCPE.pos_topEntropy_of_isFactorMap`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `SymbolicDynamics.FullShift.HasPositiveCoverEntropy`: strictly positive open-cover topological
  entropy along counting-measure Følner sequences of nonempty finite subsets.
* `SymbolicDynamics.FullShift.MulSubshift.HasTCPE`: topologically complete positive entropy over
  compact Hausdorff topological `G`-factors for the left shift action
  `g • x = X.restrictShift g⁻¹ x`.

## Main results

* `SymbolicDynamics.FullShift.hasPositiveCoverEntropy_def`, `hasPositiveCoverEntropy_iff`,
  `MulSubshift.hasTCPE_def`, `MulSubshift.hasTCPE_iff`: definitional and equivalence
  characterizations of positive open-cover entropy and TCPE.
* `SymbolicDynamics.FullShift.actionCoverEntropy_count_finset_congr`,
  `hasPositiveCoverEntropy_iff_measurableSpace`, `HasPositiveCoverEntropy.congr_homeomorph`,
  `MulSubshift.hasTCPE_iff_measurableSpace`, `MulSubshift.hasTCPE_imp_univ`,
  `MulSubshift.hasTCPE_iff_univ`, `MulSubshiftEquiv.hasTCPE_iff`: independence of the discrete
  measurable structure and factor universe, and invariance under equivariant homeomorphisms and
  topological conjugacy.
* `SymbolicDynamics.FullShift.MulSubshift.hasTCPE_top`: nontrivial full shifts over countable
  groups admitting Følner sets have TCPE.
* `SymbolicDynamics.FullShift.actionCoverEntropy_le_zero_of_finite_of_infinite`,
  `MulSubshift.not_hasTCPE_of_isFactorMap_constBool`, `MulSubshift.not_hasTCPE_bot`: vanishing of
  open-cover entropy on finite spaces over infinite groups and failure of TCPE for factors onto
  `constBoolSubshift` and for `⊥`.
* `SymbolicDynamics.FullShift.MulSubshift.actionCoverEntropy_le_topEntropy`,
  `MulSubshift.HasTCPE.pos_topEntropy_of_isFactorMap`: upper bound of open-cover entropy by
  symbolic topological entropy and strict positivity of symbolic factor entropy under TCPE.
* `SymbolicDynamics.FullShift.witness_hasTCPE_top_bool_mulIntProdInt`,
  `SymbolicDynamics.FullShift.witness_not_hasTCPE_constBoolSubshift_mulIntProdInt`,
  `SymbolicDynamics.FullShift.witness_not_hasTCPE_bot_bool_mulIntProdInt`: concrete positive,
  negative, and empty witnesses over `Multiplicative (ℤ × ℤ)`.

## References

* F. Blanchard, *Fully positive topological entropy and topological mixing*, Symbolic dynamics
  and its applications (New Haven, CT, 1991), Contemp. Math. **135**, Amer. Math. Soc.,
  Providence, RI, 1992, 95–105, `doi:10.1090/conm/135/1185082`.
* F. Blanchard, *A disjointness theorem involving topological entropy*, Bull. Soc. Math. France
  **121** (1993), no. 4, 465–478, `doi:10.24033/bsmf.2216`.
* D. Kerr and H. Li, *Ergodic Theory: Independence and Dichotomies*, Springer Monographs in
  Mathematics, Springer, 2016, `doi:10.1007/978-3-319-49847-8`.
* T. Downarowicz, *Entropy in Dynamical Systems*, Cambridge University Press, 2011,
  `doi:10.1017/cbo9780511976155`.
* Nicanor Carrasco-Vargas, *On a Rice theorem for dynamical properties of SFTs on groups*,
  arXiv:2401.10347 (2025) (source licensed under CC BY 4.0).

## Tags

symbolic dynamics, subshift, complete positive entropy, TCPE, open-cover entropy,
amenable group, Følner sequence
-/

public section

noncomputable section

open Filter MeasureTheory Set Function
open scoped BigOperators Pointwise symmDiff Topology

universe u v w

namespace SymbolicDynamics.FullShift

/-! ### 1. Definition, measurable-space independence, and universe invariance -/

section DefinitionAndInvariance

/-- A topological `G`-space `Y` has **strictly positive open-cover topological entropy** along
counting-measure Følner sequences if `G` admits a counting-measure Følner sequence of nonempty
finite subsets and `Dynamics.actionCoverEntropy` of `Set.univ` is strictly positive along every
such sequence. -/
@[expose] def HasPositiveCoverEntropy (G : Type v) (Y : Type w) [Group G] [TopologicalSpace Y]
    [SMul G Y] : Prop :=
  let _ : MeasurableSpace G := ⊤
  (∃ F : ℕ → Finset G, (∀ n, (F n).Nonempty) ∧
      IsFoelner G (Measure.count : Measure G) atTop (fun n ↦ (F n : Set G))) ∧
    ∀ F : ℕ → Finset G, (∀ n, (F n).Nonempty) →
      IsFoelner G (Measure.count : Measure G) atTop (fun n ↦ (F n : Set G)) →
        0 < Dynamics.actionCoverEntropy (Measure.count : Measure G)
          (fun n ↦ (F n : Set G)) (Set.univ : Set Y)

/-- Definitional expansion of `HasPositiveCoverEntropy`. -/
theorem hasPositiveCoverEntropy_def (G : Type v) (Y : Type w) [Group G] [TopologicalSpace Y]
    [SMul G Y] :
    HasPositiveCoverEntropy G Y =
      (let _ : MeasurableSpace G := ⊤
      (∃ F : ℕ → Finset G, (∀ n, (F n).Nonempty) ∧
          IsFoelner G (Measure.count : Measure G) atTop (fun n ↦ (F n : Set G))) ∧
        ∀ F : ℕ → Finset G, (∀ n, (F n).Nonempty) →
          IsFoelner G (Measure.count : Measure G) atTop (fun n ↦ (F n : Set G)) →
            0 < Dynamics.actionCoverEntropy (Measure.count : Measure G)
              (fun n ↦ (F n : Set G)) (Set.univ : Set Y)) := by
  rfl

/-- Equivalence characterization of `HasPositiveCoverEntropy`. -/
theorem hasPositiveCoverEntropy_iff {G : Type v} {Y : Type w} [Group G] [TopologicalSpace Y]
    [SMul G Y] :
    HasPositiveCoverEntropy G Y ↔
      let _ : MeasurableSpace G := ⊤
      (∃ F : ℕ → Finset G, (∀ n, (F n).Nonempty) ∧
          IsFoelner G (Measure.count : Measure G) atTop (fun n ↦ (F n : Set G))) ∧
        ∀ F : ℕ → Finset G, (∀ n, (F n).Nonempty) →
          IsFoelner G (Measure.count : Measure G) atTop (fun n ↦ (F n : Set G)) →
            0 < Dynamics.actionCoverEntropy (Measure.count : Measure G)
              (fun n ↦ (F n : Set G)) (Set.univ : Set Y) := by
  rfl

/-- A subshift `X : MulSubshift A G` over a group `G` has **topologically complete positive
entropy (TCPE)** if every compact Hausdorff topological `G`-factor `Y` of `X` (for the left shift
action `g • x = X.restrictShift g⁻¹ x`) is either a singleton or has strictly positive open-cover
topological entropy along counting-measure Følner sequences (`HasPositiveCoverEntropy G Y`). -/
@[expose] def MulSubshift.HasTCPE {A : Type u} {G : Type v} [TopologicalSpace A] [Group G]
    (X : MulSubshift A G) : Prop :=
  ∀ (Y : Type max u v) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MulAction G Y] [ContinuousConstSMul G Y] (Φ : X → Y),
    Continuous Φ → Surjective Φ → (∀ (g : G) (x : X), Φ (X.restrictShift g⁻¹ x) = g • Φ x) →
      (Nonempty Y ∧ Subsingleton Y) ∨ HasPositiveCoverEntropy G Y

/-- Definitional expansion of `MulSubshift.HasTCPE`. -/
theorem MulSubshift.hasTCPE_def {A : Type u} {G : Type v} [TopologicalSpace A] [Group G]
    (X : MulSubshift A G) :
    X.HasTCPE =
      (∀ (Y : Type max u v) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
        [MulAction G Y] [ContinuousConstSMul G Y] (Φ : X → Y),
        Continuous Φ → Surjective Φ →
        (∀ (g : G) (x : X), Φ (X.restrictShift g⁻¹ x) = g • Φ x) →
          (Nonempty Y ∧ Subsingleton Y) ∨ HasPositiveCoverEntropy G Y) := by
  rfl

@[simp, grind =]
theorem MulSubshift.hasTCPE_iff {A : Type u} {G : Type v} [TopologicalSpace A] [Group G]
    {X : MulSubshift A G} :
    X.HasTCPE ↔
      ∀ (Y : Type max u v) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
        [MulAction G Y] [ContinuousConstSMul G Y] (Φ : X → Y),
        Continuous Φ → Surjective Φ →
        (∀ (g : G) (x : X), Φ (X.restrictShift g⁻¹ x) = g • Φ x) →
          (Nonempty Y ∧ Subsingleton Y) ∨ HasPositiveCoverEntropy G Y := by
  rfl

private lemma count_finset_ne_zero {G : Type*} [MeasurableSpace G] [MeasurableSingletonClass G]
    {F : Finset G} (hF : F.Nonempty) :
    (Measure.count : Measure G) (F : Set G) ≠ 0 := by
  rw [Measure.count_apply_finset]
  exact Nat.cast_ne_zero.mpr hF.card_pos.ne'

private lemma count_finset_ne_top {G : Type*} [MeasurableSpace G] [MeasurableSingletonClass G]
    (F : Finset G) :
    (Measure.count : Measure G) (F : Set G) ≠ ⊤ := by
  rw [Measure.count_apply_finset]
  exact ENNReal.natCast_ne_top _

private lemma foelner_ite_count_finset {G : Type*} [MeasurableSpace G] [MeasurableSingletonClass G]
    {F : Finset G} (hF : F.Nonempty) (a : ENNReal) :
    (if (Measure.count : Measure G) (F : Set G) = 0 ∨
        (Measure.count : Measure G) (F : Set G) = ⊤ then (⊥ : EReal)
     else ENNReal.log a / (((Measure.count : Measure G) (F : Set G)).toReal : EReal)) =
      ENNReal.log a / ((F.card : ℝ) : EReal) := by
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h
      (not_or.mpr ⟨count_finset_ne_zero hF, count_finset_ne_top F⟩),
    Measure.count_apply_finset F, ENNReal.toReal_natCast]

private lemma isFoelner_count_finset_iff_aux {G : Type*} [Group G] [DecidableEq G]
    (m : MeasurableSpace G) [@MeasurableSingletonClass G m] {F : ℕ → Finset G} :
    @IsFoelner G G m (@Measure.count G m) _ _ _ atTop (fun n ↦ (F n : Set G)) ↔
      (∀ᶠ n in atTop, (F n).Nonempty) ∧ ∀ g : G, Tendsto
        (fun n ↦ ((((g • F n) ∆ F n).card : ENNReal) / ((F n).card : ENNReal))) atTop (𝓝 0) := by
  let _ : MeasurableSpace G := m
  have hcnt : ∀ (s : Finset G), @Measure.count G m (s : Set G) = (s.card : ENNReal) :=
    fun s ↦ @Measure.count_apply_finset G m _ s
  have hsd : ∀ (g : G) (n : ℕ),
      @Measure.count G m ((g • (F n : Set G)) ∆ (F n : Set G)) =
        (((g • F n) ∆ F n).card : ENNReal) := fun g n ↦ by
    rw [← Finset.coe_smul_finset, ← Finset.coe_symmDiff, hcnt]
  refine ⟨fun h ↦ ⟨h.eventually_meas_ne_zero.mono fun n hn ↦ ?_, fun g ↦ ?_⟩,
    fun ⟨hne, h⟩ ↦ ⟨Eventually.of_forall fun n ↦ (F n).measurableSet,
      hne.mono fun n hn ↦ ?_, Eventually.of_forall fun n ↦ ?_, fun g ↦ ?_⟩⟩
  · rw [hcnt] at hn
    exact Finset.card_pos.mp (Nat.pos_of_ne_zero (by simpa using hn))
  · have ht := h.tendsto_meas_smul_symmDiff g
    simpa only [hsd, hcnt] using ht
  · rw [hcnt]
    simpa using hn.card_pos.ne'
  · rw [hcnt]
    exact ENNReal.natCast_ne_top _
  · simpa only [hsd, hcnt] using h g

/-- Open-cover topological entropy along a sequence of finite sets with respect to counting
measure is independent of any `[MeasurableSpace G]` satisfying `[MeasurableSingletonClass G]`. -/
theorem actionCoverEntropy_count_finset_congr {G Y : Type*}
    (m₁ m₂ : MeasurableSpace G) [@MeasurableSingletonClass G m₁] [@MeasurableSingletonClass G m₂]
    [TopologicalSpace Y] [SMul G Y] (F : ℕ → Finset G) (S : Set Y) :
    @Dynamics.actionCoverEntropy G Y m₁ _ _ (@Measure.count G m₁) (fun n ↦ (F n : Set G)) S =
      @Dynamics.actionCoverEntropy G Y m₂ _ _ (@Measure.count G m₂)
        (fun n ↦ (F n : Set G)) S := by
  simp only [Dynamics.actionCoverEntropy_def, Dynamics.actionCoverEntropyOf_def,
    Dynamics.foelnerExpGrowthSup_def]
  have hcnt : ∀ n, @Measure.count G m₁ (F n : Set G) = @Measure.count G m₂ (F n : Set G) :=
    fun n ↦ by
      rw [@Measure.count_apply_finset G m₁ _ (F n), @Measure.count_apply_finset G m₂ _ (F n)]
  simp_rw [hcnt]

/-- Equivalence of `HasPositiveCoverEntropy` with any `[MeasurableSpace G]` satisfying
`[MeasurableSingletonClass G]`. -/
theorem hasPositiveCoverEntropy_iff_measurableSpace {G : Type v} {Y : Type w} [Group G]
    (m : MeasurableSpace G) [@MeasurableSingletonClass G m] [TopologicalSpace Y] [SMul G Y] :
    HasPositiveCoverEntropy G Y ↔
      (∃ F : ℕ → Finset G, (∀ n, (F n).Nonempty) ∧
          @IsFoelner G G m (@Measure.count G m) _ _ _ atTop (fun n ↦ (F n : Set G))) ∧
        ∀ F : ℕ → Finset G, (∀ n, (F n).Nonempty) →
          @IsFoelner G G m (@Measure.count G m) _ _ _ atTop (fun n ↦ (F n : Set G)) →
            0 < @Dynamics.actionCoverEntropy G Y m _ _ (@Measure.count G m)
              (fun n ↦ (F n : Set G)) (Set.univ : Set Y) := by
  classical
  rw [hasPositiveCoverEntropy_iff]
  have _ : @MeasurableSingletonClass G ⊤ := @MeasurableSingletonClass.mk G ⊤ fun _ ↦ trivial
  have hfoel : ∀ (F : ℕ → Finset G),
      @IsFoelner G G ⊤ (@Measure.count G ⊤) _ _ _ atTop (fun n ↦ (F n : Set G)) ↔
        @IsFoelner G G m (@Measure.count G m) _ _ _ atTop (fun n ↦ (F n : Set G)) := fun F ↦
    (isFoelner_count_finset_iff_aux ⊤).trans (isFoelner_count_finset_iff_aux m).symm
  refine and_congr (exists_congr fun F ↦ and_congr_right fun _ ↦ hfoel F) ?_
  exact forall_congr' fun F ↦ forall_congr' fun _ ↦ imp_congr (hfoel F)
    (by rw [actionCoverEntropy_count_finset_congr ⊤ m])

/-- Invariance of `HasPositiveCoverEntropy` under equivariant homeomorphisms. -/
theorem HasPositiveCoverEntropy.congr_homeomorph {G : Type v} {Y : Type w} {Y' : Type*}
    [Group G] [TopologicalSpace Y] [TopologicalSpace Y'] [MulAction G Y] [MulAction G Y']
    (e : Y ≃ₜ Y') (he : ∀ (g : G) (y : Y), e (g • y) = g • e y) :
    HasPositiveCoverEntropy G Y ↔ HasPositiveCoverEntropy G Y' := by
  rw [hasPositiveCoverEntropy_iff, hasPositiveCoverEntropy_iff]
  refine and_congr Iff.rfl (forall₂_congr fun F _ ↦ imp_congr_right fun _ ↦ ?_)
  let _ : MeasurableSpace G := ⊤
  rw [Dynamics.actionCoverEntropy_univ_homeomorph Measure.count (fun n ↦ (F n : Set G)) e he]

/-- Equivalence of `MulSubshift.HasTCPE` with any `[MeasurableSpace G]` satisfying
`[MeasurableSingletonClass G]`. -/
theorem MulSubshift.hasTCPE_iff_measurableSpace {A : Type u} {G : Type v}
    [TopologicalSpace A] [Group G] (m : MeasurableSpace G) [@MeasurableSingletonClass G m]
    {X : MulSubshift A G} :
    X.HasTCPE ↔
      ∀ (Y : Type max u v) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
        [MulAction G Y] [ContinuousConstSMul G Y] (Φ : X → Y),
        Continuous Φ → Surjective Φ →
        (∀ (g : G) (x : X), Φ (X.restrictShift g⁻¹ x) = g • Φ x) →
          (Nonempty Y ∧ Subsingleton Y) ∨
            ((∃ F : ℕ → Finset G, (∀ n, (F n).Nonempty) ∧
                @IsFoelner G G m (@Measure.count G m) _ _ _ atTop (fun n ↦ (F n : Set G))) ∧
              ∀ F : ℕ → Finset G, (∀ n, (F n).Nonempty) →
                @IsFoelner G G m (@Measure.count G m) _ _ _ atTop (fun n ↦ (F n : Set G)) →
                  0 < @Dynamics.actionCoverEntropy G Y m _ _ (@Measure.count G m)
                    (fun n ↦ (F n : Set G)) (Set.univ : Set Y)) := by
  rw [MulSubshift.hasTCPE_iff]
  refine forall_congr' fun Y ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
      forall_congr' fun Φ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
        forall_congr' fun _ ↦ or_congr_right (hasPositiveCoverEntropy_iff_measurableSpace m)

/-- `MulSubshift.HasTCPE` descends to compact Hausdorff topological `G`-factors in any
universe `w`. -/
theorem MulSubshift.hasTCPE_imp_univ {A : Type u} {G : Type v} [TopologicalSpace A] [Group G]
    {X : MulSubshift A G} (hX : X.HasTCPE) :
    ∀ (Y : Type w) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
      [MulAction G Y] [ContinuousConstSMul G Y] (Φ : X → Y),
      Continuous Φ → Surjective Φ →
      (∀ (g : G) (x : X), Φ (X.restrictShift g⁻¹ x) = g • Φ x) →
        (Nonempty Y ∧ Subsingleton Y) ∨ HasPositiveCoverEntropy G Y := by
  intro Y _ _ _ _ _ Φ hcont hsurj hequiv
  -- Step: transport topology and `G`-action onto `Quotient (Setoid.ker Φ) : Type max u v`.
  let Y' : Type max u v := Quotient (Setoid.ker Φ)
  let q : X → Y' := Quotient.mk (Setoid.ker Φ)
  let e₀ : Y' → Y := Quotient.lift Φ fun _ _ h ↦ h
  have he₀_bij : Bijective e₀ :=
    ⟨fun a b h ↦ by
      obtain ⟨x₁, rfl⟩ := Quotient.exists_rep a
      obtain ⟨x₂, rfl⟩ := Quotient.exists_rep b
      exact Quotient.sound h,
    fun y ↦ let ⟨x, hx⟩ := hsurj y; ⟨q x, hx⟩⟩
  let e : Y' ≃ Y := Equiv.ofBijective e₀ he₀_bij
  have heq : ∀ x : X, e (q x) = Φ x := fun _ ↦ rfl
  let _ : TopologicalSpace Y' := TopologicalSpace.induced e inferInstance
  let hHomeo : Y' ≃ₜ Y :=
    { toEquiv := e
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr (by simpa using continuous_id) }
  have _ : CompactSpace Y' := hHomeo.symm.compactSpace
  have _ : T2Space Y' := hHomeo.symm.t2Space
  let _ : MulAction G Y' :=
    { smul := fun g y' ↦ e.symm (g • e y')
      one_smul := fun y' ↦ by change e.symm ((1 : G) • e y') = y'; simp
      mul_smul := fun g₁ g₂ y' ↦ by
        change e.symm ((g₁ * g₂) • e y') = e.symm (g₁ • e (e.symm (g₂ • e y')))
        simp [mul_smul] }
  have _ : ContinuousConstSMul G Y' :=
    ⟨fun g ↦ continuous_induced_rng.mpr <| by
      change Continuous fun y' : Y' ↦ e (e.symm (g • e y'))
      simp_rw [e.apply_symm_apply]
      exact (continuous_const_smul g (T := Y)).comp (continuous_induced_dom : Continuous e)⟩
  have hq_cont : Continuous q := continuous_induced_rng.mpr <| by
    simpa [Function.comp_def, heq] using hcont
  have hq_equiv : ∀ (g : G) (x : X), q (X.restrictShift g⁻¹ x) = g • q x := fun g x ↦ by
    apply e.injective
    change e (q (X.restrictShift g⁻¹ x)) = e (e.symm (g • e (q x)))
    rw [e.apply_symm_apply, heq, heq, hequiv g x]
  have hconj : ∀ (g : G) (y' : Y'), hHomeo (g • y') = g • hHomeo y' := fun g y' ↦ by
    change e (e.symm (g • e y')) = g • e y'
    exact e.apply_symm_apply _
  -- Step: apply `hX` at `Type max u v` and pull back along `hHomeo : Y' ≃ₜ Y`.
  rcases hX Y' q hq_cont Quotient.mk_surjective hq_equiv with ⟨hne, hsub⟩ | hpos
  · exact .inl ⟨⟨e hne.some⟩, e.symm.injective.subsingleton⟩
  · exact .inr ((HasPositiveCoverEntropy.congr_homeomorph hHomeo hconj).mp hpos)

/-- Universe invariance of `MulSubshift.HasTCPE` across compact Hausdorff topological
`G`-factors in `Type max u v w`. -/
theorem MulSubshift.hasTCPE_iff_univ {A : Type u} {G : Type v} [TopologicalSpace A] [Group G]
    {X : MulSubshift A G} :
    X.HasTCPE ↔
      ∀ (Y : Type max u v w) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
        [MulAction G Y] [ContinuousConstSMul G Y] (Φ : X → Y),
        Continuous Φ → Surjective Φ →
        (∀ (g : G) (x : X), Φ (X.restrictShift g⁻¹ x) = g • Φ x) →
          (Nonempty Y ∧ Subsingleton Y) ∨ HasPositiveCoverEntropy G Y := by
  constructor
  · intro hX
    exact MulSubshift.hasTCPE_imp_univ.{u, v, max u v w} hX
  · intro hX Y _ _ _ _ _ Φ hcont hsurj hequiv
    let Y' : Type max u v w := ULift.{w} Y
    let hHomeo : Y' ≃ₜ Y := Homeomorph.ulift
    have _ : CompactSpace Y' := hHomeo.symm.compactSpace
    have _ : T2Space Y' := hHomeo.symm.t2Space
    let _ : MulAction G Y' :=
      { smul := fun g y' ↦ ⟨g • y'.down⟩
        one_smul := fun ⟨y⟩ ↦ by change ULift.up ((1 : G) • y) = _; simp
        mul_smul := fun g₁ g₂ ⟨y⟩ ↦ by
          change ULift.up ((g₁ * g₂) • y) = ULift.up (g₁ • (g₂ • y))
          rw [mul_smul] }
    have _ : ContinuousConstSMul G Y' :=
      ⟨fun g ↦ continuous_induced_rng.mpr <|
        (continuous_const_smul g (T := Y)).comp continuous_induced_dom⟩
    let Φ' : X → Y' := fun x ↦ ⟨Φ x⟩
    have hΦ'_cont : Continuous Φ' := continuous_induced_rng.mpr hcont
    have hΦ'_surj : Surjective Φ' :=
      fun ⟨y⟩ ↦ let ⟨x, hx⟩ := hsurj y; ⟨x, congrArg ULift.up hx⟩
    have hΦ'_equiv : ∀ (g : G) (x : X), Φ' (X.restrictShift g⁻¹ x) = g • Φ' x :=
      fun g x ↦ congrArg ULift.up (hequiv g x)
    have hconj : ∀ (g : G) (y' : Y'), hHomeo (g • y') = g • hHomeo y' := fun _ _ ↦ rfl
    rcases hX Y' Φ' hΦ'_cont hΦ'_surj hΦ'_equiv with ⟨hne, hsub⟩ | hpos
    · exact .inl ⟨⟨hne.some.down⟩, Equiv.ulift.symm.injective.subsingleton⟩
    · exact .inr ((HasPositiveCoverEntropy.congr_homeomorph hHomeo hconj).mp hpos)

/-- Topological conjugacies preserve `MulSubshift.HasTCPE`. -/
theorem MulSubshiftEquiv.hasTCPE_iff {A : Type u} {B : Type w} {G : Type v}
    [TopologicalSpace A] [TopologicalSpace B] [Group G]
    {X : MulSubshift A G} {X' : MulSubshift B G} (e : MulSubshiftEquiv X X') :
    X.HasTCPE ↔ X'.HasTCPE := by
  constructor
  · intro hX Y _ _ _ _ _ Φ hcont hsurj hequiv
    exact MulSubshift.hasTCPE_imp_univ hX Y (Φ ∘ e) (hcont.comp e.continuous)
      (hsurj.comp e.surjective) fun g x ↦ by
        change Φ (e (X.restrictShift g⁻¹ x)) = g • Φ (e x)
        rw [e.map_restrictShift, hequiv]
  · intro hX' Y _ _ _ _ _ Φ hcont hsurj hequiv
    exact MulSubshift.hasTCPE_imp_univ hX' Y (Φ ∘ e.symm) (hcont.comp e.symm.continuous)
      (hsurj.comp e.symm.surjective) fun g x' ↦ by
        change Φ (e.symm (X'.restrictShift g⁻¹ x')) = g • Φ (e.symm x')
        rw [e.symm.map_restrictShift, hequiv]

end DefinitionAndInvariance

/-! ### 2. Full-shift TCPE over countable amenable groups -/

section FullShiftTCPE

private lemma exists_greedy_inv_pack {G : Type*} [Group G] [DecidableEq G]
    (F U : Finset G) (hFne : F.Nonempty) (hUne : U.Nonempty) :
    ∃ T : Finset G, T ⊆ F ∧ T.Nonempty ∧
      ((T : Set G).Pairwise fun t₁ t₂ ↦ Disjoint (U.image (t₁⁻¹ * ·)) (U.image (t₂⁻¹ * ·))) ∧
      F.card ≤ T.card * (U.card * U.card) := by
  let valid : Finset (Finset G) := F.powerset.filter fun T ↦
    (T : Set G).Pairwise fun t₁ t₂ ↦ Disjoint (U.image (t₁⁻¹ * ·)) (U.image (t₂⁻¹ * ·))
  have hne : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨T, hTv, hTmax⟩ := Finset.exists_max_image valid Finset.card hne
  have hTmem := Finset.mem_filter.mp hTv
  have hTF : T ⊆ F := Finset.mem_powerset.mp hTmem.1
  have hTdisj := hTmem.2
  have hcov : F ⊆ T.biUnion fun t ↦ U.biUnion fun u₂ ↦ U.image fun u₁ ↦ u₁ * u₂⁻¹ * t := by
    intro g hgF
    have hhit : ∃ t ∈ T, ¬ Disjoint (U.image (g⁻¹ * ·)) (U.image (t⁻¹ * ·)) := by
      by_contra hno
      push Not at hno
      have hgT : g ∉ T := fun hgT ↦ by
        obtain ⟨u, hu⟩ := hUne
        exact Finset.disjoint_left.mp (hno g hgT) (Finset.mem_image_of_mem _ hu)
          (Finset.mem_image_of_mem _ hu)
      have hins : insert g T ∈ valid := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset_iff.mpr ⟨hgF, hTF⟩), ?_⟩
        rw [Finset.coe_insert, Set.pairwise_insert]
        exact ⟨hTdisj, fun t ht _ ↦ ⟨hno t ht, (hno t ht).symm⟩⟩
      have hcard := hTmax (insert g T) hins
      rw [Finset.card_insert_of_notMem hgT] at hcard
      omega
    obtain ⟨t, htT, hndisj⟩ := hhit
    rw [Finset.not_disjoint_iff] at hndisj
    rcases hndisj with ⟨y, hy₁, hy₂⟩
    rcases Finset.mem_image.mp hy₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨u₂, hu₂, h2⟩
    refine Finset.mem_biUnion.mpr ⟨t, htT, Finset.mem_biUnion.mpr ⟨u₂, hu₂,
      Finset.mem_image.mpr ⟨u₁, hu₁, ?_⟩⟩⟩
    have hinv : u₂⁻¹ * t = u₁⁻¹ * g := by
      have := congrArg Inv.inv h2
      simpa [mul_inv_rev] using this
    rw [mul_assoc, hinv, mul_inv_cancel_left]
  have hcard_le : F.card ≤ T.card * (U.card * U.card) := by
    refine (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ t ∈ T, (U.biUnion fun u₂ ↦ U.image fun u₁ ↦ u₁ * u₂⁻¹ * t).card
        ≤ ∑ _t ∈ T, (U.card * U.card) := Finset.sum_le_sum fun t _ ↦ by
            refine Finset.card_biUnion_le.trans ?_
            calc ∑ u₂ ∈ U, (U.image fun u₁ ↦ u₁ * u₂⁻¹ * t).card
                ≤ ∑ _u₂ ∈ U, U.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
              _ = U.card * U.card := by simp
      _ = T.card * (U.card * U.card) := by simp
  have hTne : T.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    simp only [Finset.card_empty, zero_mul] at hcard_le
    exact Nat.not_lt.mpr hcard_le hFne.card_pos
  exact ⟨T, hTF, hTne, hTdisj, hcard_le⟩

private lemma isIndependenceSet_of_disjoint_cylinders {A G Y : Type*}
    [TopologicalSpace A] [Group G] [DecidableEq G] [MulAction G Y]
    {Φ : (⊤ : MulSubshift A G) → Y}
    (hequiv : ∀ (g : G) (x : (⊤ : MulSubshift A G)),
      Φ ((⊤ : MulSubshift A G).restrictShift g⁻¹ x) = g • Φ x)
    {A₀ A₁ : Set Y} {x₀ x₁ : (⊤ : MulSubshift A G)} (a₀ : A) {T U : Finset G}
    (hTdisj : (T : Set G).Pairwise fun t₁ t₂ ↦
      Disjoint (U.image (t₁⁻¹ * ·)) (U.image (t₂⁻¹ * ·)))
    (hx₀_cyl : ∀ x : (⊤ : MulSubshift A G), (∀ u ∈ U, x.val u = x₀.val u) → Φ x ∈ A₀)
    (hx₁_cyl : ∀ x : (⊤ : MulSubshift A G), (∀ u ∈ U, x.val u = x₁.val u) → Φ x ∈ A₁) :
    Dynamics.IsIndependenceSet A₀ A₁ (T : Set G) := by
  classical
  intro I _ hIT s
  let pat (t : T) : G → A :=
    if ht : t.val ∈ I then (if s ⟨t.val, ht⟩ then x₁.val else x₀.val) else x₀.val
  let x : G → A := fun g ↦
    if h : ∃ t : T, ∃ u : U, t.val⁻¹ * u.val = g then pat h.choose h.choose_spec.choose.val
    else a₀
  have hx_at : ∀ (t : T) (u : U), x (t.val⁻¹ * u.val) = pat t u.val := fun t u ↦ by
    have hex : ∃ t' : T, ∃ u' : U, t'.val⁻¹ * u'.val = t.val⁻¹ * u.val := ⟨t, u, rfl⟩
    dsimp only [x]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    set t' := hex.choose
    set u' := hex.choose_spec.choose
    have heq_mul : t'.val⁻¹ * u'.val = t.val⁻¹ * u.val := hex.choose_spec.choose_spec
    have htt' : t' = t := by
      by_contra hne
      exact Finset.disjoint_left.mp (hTdisj t'.property t.property (Subtype.coe_ne_coe.mpr hne))
        (Finset.mem_image_of_mem _ u'.property) (heq_mul ▸ Finset.mem_image_of_mem _ u.property)
    have huu' : u' = u := Subtype.ext (mul_left_cancel (htt' ▸ heq_mul))
    have ht_rw : hex.choose = t := htt'
    rw [ht_rw, huu']
  refine ⟨Φ ⟨x, trivial⟩, fun g ↦ ?_⟩
  let t : T := ⟨g.val, hIT g.property⟩
  rw [← hequiv g.val ⟨x, trivial⟩]
  have hcoord : ∀ u ∈ U, ((⊤ : MulSubshift A G).restrictShift g.val⁻¹ ⟨x, trivial⟩).val u =
      if s g then x₁.val u else x₀.val u := fun u hu ↦ by
    change x (g.val⁻¹ * u) = _
    rw [hx_at t ⟨u, hu⟩]
    simp only [pat, t, g.property, ↓reduceDIte]
    cases s g <;> rfl
  cases hsg : s g
  · exact hx₀_cyl _ fun u hu ↦ by simpa [hsg] using hcoord u hu
  · exact hx₁_cyl _ fun u hu ↦ by simpa [hsg] using hcoord u hu

/-- Over a countable group admitting Følner sets, any full shift on a nonempty topological
alphabet has TCPE. -/
theorem MulSubshift.hasTCPE_top {A : Type u} {G : Type v} [Group G] [Countable G]
    (hG : TauCeti.HasFoelnerSets G) [TopologicalSpace A] [Nonempty A] :
    (⊤ : MulSubshift A G).HasTCPE := by
  classical
  intro Y _ _ _ _ _ Φ hcont hsurj hequiv
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hYne : Nonempty Y := ⟨Φ ⟨fun _ ↦ a₀, trivial⟩⟩
  by_cases hsub : Subsingleton Y
  · exact .inl ⟨hYne, hsub⟩
  · right
    -- Step 1: separate two distinct points `y₀, y₁` by closed sets `A₀, A₁` and cover `{A₀ᶜ, A₁ᶜ}`.
    rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨y₀, y₁, hyne⟩ := exists_pair_ne Y
    obtain ⟨V₀, V₁, hV₀, hV₁, hy₀V, hy₁V, hVdisj⟩ := t2_separation hyne
    obtain ⟨W₀, hW₀_open, hy₀W_sub, hW₀_cl⟩ :=
      isCompact_singleton.exists_isOpen_closure_subset (by simpa using hV₀.mem_nhds hy₀V)
    have hy₀W : y₀ ∈ W₀ := hy₀W_sub rfl
    obtain ⟨W₁, hW₁_open, hy₁W_sub, hW₁_cl⟩ :=
      isCompact_singleton.exists_isOpen_closure_subset (by simpa using hV₁.mem_nhds hy₁V)
    have hy₁W : y₁ ∈ W₁ := hy₁W_sub rfl
    let A₀ : Set Y := closure W₀
    let A₁ : Set Y := closure W₁
    have hA_disj : Disjoint A₀ A₁ := disjoint_of_subset hW₀_cl hW₁_cl hVdisj
    let 𝒰 : Set (Set Y) := {A₀ᶜ, A₁ᶜ}
    have h𝒰 : Dynamics.IsOpenCover (Set.univ : Set Y) 𝒰 := by
      refine ⟨?_, fun y _ ↦ ?_⟩
      · rintro E (rfl | rfl) <;> exact isClosed_closure.isOpen_compl
      · by_cases hy0 : y ∈ A₀
        · exact Set.mem_sUnion.mpr ⟨A₁ᶜ, Or.inr rfl, Set.disjoint_left.mp hA_disj hy0⟩
        · exact Set.mem_sUnion.mpr ⟨A₀ᶜ, Or.inl rfl, hy0⟩
    -- Step 2: lift `y₀, y₁` to `(⊤ : MulSubshift A G)` and find a common finite window `U`.
    obtain ⟨x₀, hx₀⟩ := hsurj y₀
    obtain ⟨x₁, hx₁⟩ := hsurj y₁
    obtain ⟨O₀, hO₀_open, hO₀_eq⟩ := isOpen_induced_iff.mp (hW₀_open.preimage hcont)
    obtain ⟨O₁, hO₁_open, hO₁_eq⟩ := isOpen_induced_iff.mp (hW₁_open.preimage hcont)
    have hx₀O : x₀.val ∈ O₀ := by
      have : x₀ ∈ Φ ⁻¹' W₀ := by simp [hx₀, hy₀W]
      simpa [← hO₀_eq] using this
    have hx₁O : x₁.val ∈ O₁ := by
      have : x₁ ∈ Φ ⁻¹' W₁ := by simp [hx₁, hy₁W]
      simpa [← hO₁_eq] using this
    obtain ⟨U₀, V₀', hV₀', hpi₀⟩ := isOpen_pi_iff.mp hO₀_open x₀.val hx₀O
    obtain ⟨U₁, V₁', hV₁', hpi₁⟩ := isOpen_pi_iff.mp hO₁_open x₁.val hx₁O
    let U : Finset G := insert 1 (U₀ ∪ U₁)
    have hUne : U.Nonempty := Finset.insert_nonempty 1 (U₀ ∪ U₁)
    have hx₀_cyl : ∀ x : (⊤ : MulSubshift A G), (∀ u ∈ U, x.val u = x₀.val u) → Φ x ∈ A₀ :=
      fun x hx ↦ subset_closure <| by
        change x ∈ Φ ⁻¹' W₀
        rw [← hO₀_eq]
        exact hpi₀ fun u hu ↦ by
          rw [hx u (Finset.mem_insert_of_mem (Finset.mem_union_left _ hu))]
          exact (hV₀' u hu).2
    have hx₁_cyl : ∀ x : (⊤ : MulSubshift A G), (∀ u ∈ U, x.val u = x₁.val u) → Φ x ∈ A₁ :=
      fun x hx ↦ subset_closure <| by
        change x ∈ Φ ⁻¹' W₁
        rw [← hO₁_eq]
        exact hpi₁ fun u hu ↦ by
          rw [hx u (Finset.mem_insert_of_mem (Finset.mem_union_right _ hu))]
          exact (hV₁' u hu).2
    -- Step 3: pack disjoint `U`-translates inside each `F n` for the cover-entropy lower bound.
    let _ : MeasurableSpace G := ⊤
    have _ : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
    rw [hasPositiveCoverEntropy_iff]
    refine ⟨TauCeti.HasFoelnerSets.exists_isFoelner_seq hG, fun F hFne _ ↦ ?_⟩
    have hc_pos : 0 < Real.log 2 / ((U.card : ℝ) * U.card) := by
      have hUpos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hUne.card_pos
      exact div_pos (Real.log_pos one_lt_two) (mul_pos hUpos hUpos)
    refine (EReal.coe_pos.mpr hc_pos).trans_le (le_trans ?_
      (le_iSup₂ (f := fun (V : Set (Set Y)) (_ : Dynamics.IsOpenCover Set.univ V) ↦
        Dynamics.actionCoverEntropyOf (Measure.count : Measure G)
          (fun n ↦ (F n : Set G)) Set.univ V) 𝒰 h𝒰))
    rw [Dynamics.actionCoverEntropyOf_def, Dynamics.foelnerExpGrowthSup_def]
    refine le_limsup_of_frequently_le (Eventually.of_forall fun n ↦ ?_).frequently
    obtain ⟨T, hTF, hTne, hTdisj, hTcov⟩ := exists_greedy_inv_pack (F n) U (hFne n) hUne
    have hInd : Dynamics.IsIndependenceSet A₀ A₁ (T : Set G) :=
      isIndependenceSet_of_disjoint_cylinders hequiv a₀ hTdisj hx₀_cyl hx₁_cyl
    have hpow : ((2 ^ T.card : ℕ) : ℕ∞) ≤
        Dynamics.subcoverMincard (Set.univ : Set Y)
          (Dynamics.actionDynSetCover (F n : Set G) 𝒰) :=
      (Dynamics.two_pow_card_le_subcoverMincard_of_isIndependenceSet hTne hInd).trans
        (Dynamics.subcoverMincard_actionDynSetCover_mono Set.univ hTF 𝒰)
    have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hFne n).card_pos
    rw [foelner_ite_count_finset (hFne n)]
    have hlog2 : ENNReal.log ((2 ^ T.card : ℕ) : ENNReal) =
        (((T.card : ℝ) * Real.log 2 : ℝ) : EReal) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ENNReal.log_pow]
      have hl2 : ENNReal.log (2 : ENNReal) = (Real.log 2 : EReal) := by
        simpa using ENNReal.log_of_nnreal (x := (2 : NNReal)) two_ne_zero
      rw [hl2, EReal.coe_mul, EReal.coe_natCast]
    have hlog_le : (((T.card : ℝ) * Real.log 2 : ℝ) : EReal) ≤
        ENNReal.log (Dynamics.subcoverMincard (Set.univ : Set Y)
          (Dynamics.actionDynSetCover (F n : Set G) 𝒰)).toENNReal :=
      hlog2 ▸ ENNReal.log_monotone (by simpa using ENat.toENNReal_mono hpow)
    have hdiv_le : ((Real.log 2 / ((U.card : ℝ) * U.card) : ℝ) : EReal) ≤
        (((T.card : ℝ) * Real.log 2 / ((F n).card : ℝ) : ℝ) : EReal) := by
      refine EReal.coe_le_coe_iff.mpr ?_
      have hUpos : (0 : ℝ) < (U.card : ℝ) * U.card := by
        have : (0 : ℝ) < U.card := Nat.cast_pos.mpr hUne.card_pos; positivity
      have hTcov_r : ((F n).card : ℝ) ≤ (T.card : ℝ) * ((U.card : ℝ) * U.card) := by
        exact_mod_cast hTcov
      rw [div_le_div_iff₀ hUpos hFn_pos]
      nlinarith [Real.log_pos one_lt_two]
    exact hdiv_le.trans <| by
      rw [EReal.coe_div]
      exact EReal.monotone_div_right_of_nonneg (EReal.coe_nonneg.mpr hFn_pos.le) hlog_le

end FullShiftTCPE

/-! ### 3. Failure of TCPE -/

section FailureOfTCPE

private lemma isRightFoelnerSeq_inv_of_isFoelner {G : Type*} [Group G] [DecidableEq G]
    [MeasurableSpace G] {F : ℕ → Finset G}
    (hFne : ∀ n, (F n).Nonempty)
    (hFoel : IsFoelner G (Measure.count : Measure G) atTop (fun n ↦ (F n : Set G))) :
    IsRightFoelnerSeq (fun n ↦ (F n)⁻¹) := by
  rw [isRightFoelnerSeq_iff_finset]
  refine ⟨fun n ↦ (hFne n).inv, fun g ↦ ?_⟩
  have hcard : ∀ n,
      ((((F n)⁻¹.image (· * g)) ∆ (F n)⁻¹).card : ℝ) / (((F n)⁻¹).card : ℝ) =
        ((((g⁻¹ • F n) ∆ F n).card : ℝ) / ((F n).card : ℝ)) := fun n ↦ by
    have himg : (F n)⁻¹.image (· * g) = (g⁻¹ • F n)⁻¹ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_inv, Finset.mem_smul_finset, smul_eq_mul]
      exact ⟨fun ⟨_, ⟨y, hy, hyx⟩, hxy⟩ ↦ ⟨g⁻¹ * y, ⟨y, hy, rfl⟩, by simp [← hxy, ← hyx]⟩,
        fun ⟨_, ⟨y, hy, hyx⟩, hxy⟩ ↦ ⟨y⁻¹, ⟨y, hy, rfl⟩, by simp [← hxy, ← hyx]⟩⟩
    have hsd : ((F n)⁻¹.image (· * g)) ∆ (F n)⁻¹ = ((g⁻¹ • F n) ∆ F n)⁻¹ := by
      rw [himg]
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_inv']
    rw [hsd, Finset.card_inv, Finset.card_inv]
  simp_rw [hcard]
  exact hFoel.tendsto_card_smul_symmDiff_div_card g⁻¹

private lemma actionCoverEntropy_le_zero_of_isEmpty {G Y : Type*}
    [MeasurableSpace G] [MeasurableSingletonClass G]
    {F : ℕ → Finset G} (hFne : ∀ n, (F n).Nonempty)
    [TopologicalSpace Y] [SMul G Y] (hY : IsEmpty Y) :
    Dynamics.actionCoverEntropy (Measure.count : Measure G) (fun n ↦ (F n : Set G))
      (Set.univ : Set Y) ≤ 0 := by
  rw [Dynamics.actionCoverEntropy_def]
  refine iSup₂_le fun 𝒰 _ ↦ ?_
  rw [Dynamics.actionCoverEntropyOf_def, Dynamics.foelnerExpGrowthSup_def]
  have hev : (fun n : ℕ ↦
      if (Measure.count : Measure G) (F n : Set G) = 0 ∨
          (Measure.count : Measure G) (F n : Set G) = ⊤ then (⊥ : EReal)
      else ENNReal.log (Dynamics.subcoverMincard (Set.univ : Set Y)
        (Dynamics.actionDynSetCover (F n : Set G) 𝒰)).toENNReal /
          (((Measure.count : Measure G) (F n : Set G)).toReal : EReal)) = fun _ ↦ ⊥ :=
    funext fun n ↦ by
      have hpos_card : (0 : EReal) < (((F n).card : ℝ) : EReal) :=
        EReal.coe_pos.mpr (Nat.cast_pos.mpr (hFne n).card_pos)
      rw [foelner_ite_count_finset (hFne n), Set.univ_eq_empty_iff.mpr hY,
        Dynamics.subcoverMincard_empty, ENat.toENNReal_zero, ENNReal.log_zero,
        EReal.bot_div_of_pos_ne_top hpos_card (EReal.coe_ne_top _)]
  rw [hev, limsup_const]
  exact bot_le

/-- Over an infinite group `G`, any finite topological `G`-space has nonpositive open-cover
topological entropy along every Følner sequence of finite nonempty subsets. -/
theorem actionCoverEntropy_le_zero_of_finite_of_infinite {G Y : Type*}
    [Group G] [Infinite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {F : ℕ → Finset G} (hFne : ∀ n, (F n).Nonempty)
    (hFoel : IsFoelner G (Measure.count : Measure G) atTop (fun n ↦ (F n : Set G)))
    [TopologicalSpace Y] [Finite Y] [MulAction G Y] :
    Dynamics.actionCoverEntropy (Measure.count : Measure G) (fun n ↦ (F n : Set G))
      (Set.univ : Set Y) ≤ 0 := by
  classical
  rcases isEmpty_or_nonempty Y with hY | _
  · exact actionCoverEntropy_le_zero_of_isEmpty hFne hY
  · have hR := isRightFoelnerSeq_inv_of_isFoelner hFne hFoel
    have hcard_top : Tendsto (fun n ↦ (F n).card) atTop atTop := by
      simpa [Finset.card_inv] using hR.tendsto_card_atTop_of_infinite
    rw [Dynamics.actionCoverEntropy_def]
    refine iSup₂_le fun 𝒰 h𝒰 ↦ ?_
    let _ : Fintype Y := Fintype.ofFinite Y
    choose A hA𝒰 hyA using fun y : Y ↦ Set.mem_sUnion.mp (h𝒰.2 (Set.mem_univ y))
    have hsub_le : ∀ n : ℕ, Dynamics.subcoverMincard (Set.univ : Set Y)
        (Dynamics.actionDynSetCover (F n : Set G) 𝒰) ≤ (Fintype.card Y : ℕ∞) := fun n ↦ by
      let B (y : Y) : Set Y :=
        ⋂ g : (F n : Set G), (fun z : Y ↦ (g : G) • z) ⁻¹' A ((g : G) • y)
      refine (Dynamics.subcoverMincard_le_card (G := Finset.univ.image B) ?_ ?_).trans
        (WithTop.coe_le_coe.mpr Finset.card_image_le)
      · intro E hE
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hE) with ⟨y, _, rfl⟩
        exact (Dynamics.mem_actionDynSetCover_of_nonempty
          (show (F n : Set G).Nonempty from hFne n)).mpr ⟨_, fun g ↦ hA𝒰 _, rfl⟩
      · intro y _
        exact Set.mem_iUnion₂.mpr ⟨B y, Finset.mem_image_of_mem B (Finset.mem_univ y),
          Set.mem_iInter.mpr fun g ↦ hyA ((g : G) • y)⟩
    have htend : Tendsto (fun n : ℕ ↦
        ((Real.log (Fintype.card Y) / ((F n).card : ℝ) : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) :=
      (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp <|
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hcard_top)
    rw [Dynamics.actionCoverEntropyOf_def, Dynamics.foelnerExpGrowthSup_def]
    refine (limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)).trans htend.limsup_eq.le
    rw [foelner_ite_count_finset (hFne n)]
    have hlog_card : ENNReal.log (Fintype.card Y : ENNReal) =
        (Real.log (Fintype.card Y) : EReal) := by
      rw [ENNReal.log_pos_real (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
        (ENNReal.natCast_ne_top _), ENNReal.toReal_natCast]
    rw [EReal.coe_div, ← hlog_card]
    exact EReal.monotone_div_right_of_nonneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg _))
      (ENNReal.log_monotone (by simpa using ENat.toENNReal_mono (hsub_le n)))

@[instance_reducible]
private def leftShiftMulAction {B G : Type*} [TopologicalSpace B] [Group G]
    (Y : MulSubshift B G) : MulAction G Y where
  smul g y := Y.restrictShift g⁻¹ y
  one_smul y := by
    change Y.restrictShift 1⁻¹ y = y
    simp
  mul_smul g₁ g₂ y := by
    change Y.restrictShift (g₁ * g₂)⁻¹ y = Y.restrictShift g₁⁻¹ (Y.restrictShift g₂⁻¹ y)
    rw [mul_inv_rev, MulSubshift.restrictShift_mul]

private lemma leftShiftContinuousConstSMul {B G : Type*} [TopologicalSpace B] [Group G]
    (Y : MulSubshift B G) : @ContinuousConstSMul G Y _ (leftShiftMulAction Y).toSMul :=
  @ContinuousConstSMul.mk G Y _ (leftShiftMulAction Y).toSMul fun g ↦
    Y.continuous_restrictShift g⁻¹

/-- Any subshift factoring onto `constBoolSubshift G` over an infinite group `G` fails
`MulSubshift.HasTCPE`. -/
theorem MulSubshift.not_hasTCPE_of_isFactorMap_constBool {B G : Type*} [TopologicalSpace B]
    [Group G] [Infinite G] {Z : MulSubshift B G} {Φ : Z → constBoolSubshift G}
    (hΦ : Z.IsFactorMap (constBoolSubshift G) Φ) :
    ¬ Z.HasTCPE := by
  intro hZ
  let _ : MulAction G (constBoolSubshift G) := leftShiftMulAction (constBoolSubshift G)
  have _ : ContinuousConstSMul G (constBoolSubshift G) :=
    leftShiftContinuousConstSMul (constBoolSubshift G)
  rcases MulSubshift.hasTCPE_imp_univ hZ (constBoolSubshift G) Φ hΦ.1.1 hΦ.2
      (fun g z ↦ hΦ.1.2 g⁻¹ z) with
      ⟨_, hsub⟩ | hpos
  · let c₀ : constBoolSubshift G := ⟨fun _ ↦ false, fun _ _ ↦ rfl⟩
    let c₁ : constBoolSubshift G := ⟨fun _ ↦ true, fun _ _ ↦ rfl⟩
    exact Bool.false_ne_true (congrFun (congrArg Subtype.val (hsub.elim c₀ c₁)) 1)
  · obtain ⟨⟨F, hFne, hFoel⟩, hent⟩ := hasPositiveCoverEntropy_iff.mp hpos
    have hfin_set : ((constBoolSubshift G : MulSubshift Bool G) : Set (G → Bool)).Finite := by
      have hsub : (constBoolSubshift G : Set (G → Bool)) ⊆ {fun _ ↦ false, fun _ ↦ true} :=
        fun y hy ↦ by
          cases hy1 : y 1 with
          | false => exact .inl (funext fun g ↦ (hy g 1).trans hy1)
          | true => exact .inr (funext fun g ↦ (hy g 1).trans hy1)
      exact (Set.Finite.insert _ (Set.finite_singleton _)).subset hsub
    have _ : Finite (constBoolSubshift G) := hfin_set.to_subtype
    let _ : MeasurableSpace G := ⊤
    have _ : MeasurableSingletonClass G := @MeasurableSingletonClass.mk G ⊤ fun _ ↦ trivial
    have hpos' := hent F hFne hFoel
    have hle := actionCoverEntropy_le_zero_of_finite_of_infinite (Y := constBoolSubshift G)
      hFne hFoel
    exact absurd hpos' (not_lt_of_ge hle)

/-- The empty subshift `⊥ : MulSubshift A G` over any group `G` fails `MulSubshift.HasTCPE`. -/
theorem MulSubshift.not_hasTCPE_bot {A G : Type*} [TopologicalSpace A] [Group G] :
    ¬ (⊥ : MulSubshift A G).HasTCPE := by
  intro hbot
  let _ : MulAction G Empty :=
    { smul := fun _ y ↦ Empty.elim y
      one_smul := fun y ↦ Empty.elim y
      mul_smul := fun _ _ y ↦ Empty.elim y }
  have _ : ContinuousConstSMul G Empty := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  let Φ : (⊥ : MulSubshift A G) → Empty := fun x ↦ False.elim x.property
  have hcont : Continuous Φ := continuous_iff_continuousAt.mpr fun x ↦ False.elim x.property
  have hsurj : Surjective Φ := fun y ↦ Empty.elim y
  have hequiv : ∀ (g : G) (x : (⊥ : MulSubshift A G)),
      Φ ((⊥ : MulSubshift A G).restrictShift g⁻¹ x) = g • Φ x := fun _ x ↦ False.elim x.property
  rcases MulSubshift.hasTCPE_imp_univ hbot Empty Φ hcont hsurj hequiv with
      ⟨hne, _⟩ | hpos
  · exact hne.elim Empty.elim
  · obtain ⟨⟨F, hFne, hFoel⟩, hent⟩ := hasPositiveCoverEntropy_iff.mp hpos
    let _ : MeasurableSpace G := ⊤
    have _ : MeasurableSingletonClass G := @MeasurableSingletonClass.mk G ⊤ fun _ ↦ trivial
    have hpos' := hent F hFne hFoel
    have hle := actionCoverEntropy_le_zero_of_isEmpty (Y := Empty) hFne inferInstance
    exact absurd hpos' (not_lt_of_ge hle)

end FailureOfTCPE

/-! ### 4. Bridge to symbolic topological entropy -/

section SymbolicBridge

private lemma subcoverMincard_le_card_admissibleBlocks_mul {B G : Type*}
    [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Group G] [DecidableEq G]
    {Y : MulSubshift B G} [MulAction G Y]
    (hact : ∀ (g : G) (y : Y), g • y = Y.restrictShift g⁻¹ y)
    {𝒰 : Set (Set Y)} (h𝒰 : Dynamics.IsOpenCover (Set.univ : Set Y) 𝒰) [CompactSpace Y] :
    ∃ E : Finset G, ∀ {F : Finset G}, F.Nonempty →
      Dynamics.subcoverMincard (Set.univ : Set Y) (Dynamics.actionDynSetCover (F : Set G) 𝒰) ≤
        (Nat.card (admissibleBlocks (Y : Set (G → B)) (F⁻¹ * E)) : ℕ∞) := by
  classical
  have hcyl_of : ∀ y : Y, ∃ A ∈ 𝒰, ∃ E : Finset G,
      {z : Y | ∀ g ∈ E, z.val g = y.val g} ⊆ A := fun y ↦ by
    obtain ⟨A, hA𝒰, hyA⟩ := Set.mem_sUnion.mp (h𝒰.2 (Set.mem_univ y))
    obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp (h𝒰.1 A hA𝒰)
    have hyO : y.val ∈ O := by simpa [← hO_eq] using hyA
    obtain ⟨E, V, hV, hpi⟩ := isOpen_pi_iff.mp hO_open y.val hyO
    refine ⟨A, hA𝒰, E, fun z hz ↦ ?_⟩
    rw [← hO_eq]
    exact hpi fun g hg ↦ by
      rw [hz g hg]
      exact (hV g hg).2
  choose A_of hA_of E_of hE_sub using hcyl_of
  let C (y : Y) : Set Y := {z : Y | ∀ g ∈ E_of y, z.val g = y.val g}
  have hC_open : ∀ y : Y, IsOpen (C y) := fun y ↦ by
    have heq : C y = ⋂ g ∈ E_of y, (fun z : Y ↦ z.val g) ⁻¹' {y.val g} := by
      ext z
      simp [C]
    rw [heq]
    exact (E_of y).finite_toSet.isOpen_biInter fun g _ ↦
      (isOpen_discrete _).preimage ((continuous_apply g).comp continuous_subtypeVal)
  have hC_cov : Set.univ ⊆ ⋃ y : Y, C y := fun y _ ↦ Set.mem_iUnion.mpr ⟨y, fun _ _ ↦ rfl⟩
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover C hC_open hC_cov
  let E : Finset G := s.biUnion E_of
  refine ⟨E, fun {F} hFne ↦ ?_⟩
  let K : Finset G := F⁻¹ * E
  let Adm := admissibleBlocks (Y : Set (G → B)) K
  let _ : Fintype Adm := Fintype.ofFinite Adm
  choose y_of hy_of using fun w : Adm ↦ mem_admissibleBlocks_iff.mp w.property
  let ySub (w : Adm) : Y := ⟨y_of w, (hy_of w).1⟩
  have hc_ex : ∀ z : Y, ∃ c ∈ s, z ∈ C c := fun z ↦ by
    obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ z))
    exact ⟨c, hc, hzc⟩
  choose c_of hc_mem hc_in using hc_ex
  let D (w : Adm) : Set Y :=
    ⋂ g : (F : Set G), (fun z : Y ↦ (g : G) • z) ⁻¹' A_of (c_of ((g : G) • ySub w))
  refine (Dynamics.subcoverMincard_le_card (G := Finset.univ.image D) ?_ ?_).trans
    ((WithTop.coe_le_coe.mpr Finset.card_image_le).trans (by
      rw [Finset.card_univ, Nat.card_eq_fintype_card]
      exact le_of_eq (congrArg Nat.cast (Fintype.card_congr (Equiv.refl _)))))
  · intro S hS
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hS) with ⟨w, _, rfl⟩
    exact (Dynamics.mem_actionDynSetCover_of_nonempty
      (show (F : Set G).Nonempty from hFne)).mpr ⟨_, fun g ↦ hA_of _, rfl⟩
  · intro z _
    let w : Adm := ⟨fun k ↦ z.val k.val, mem_admissibleBlocks_iff.mpr ⟨z.val, z.property, rfl⟩⟩
    refine Set.mem_iUnion₂.mpr ⟨D w, Finset.mem_image_of_mem D (Finset.mem_univ w),
      Set.mem_iInter.mpr fun g ↦ ?_⟩
    apply hE_sub (c_of ((g : G) • ySub w))
    intro e he
    have heE : e ∈ E := Finset.mem_biUnion.mpr ⟨_, hc_mem _, he⟩
    have hmemK : g.val⁻¹ * e ∈ K :=
      Finset.mul_mem_mul (Finset.mem_inv.mpr ⟨g.val, g.property, rfl⟩) heE
    have hz_eq : z.val (g.val⁻¹ * e) = (ySub w).val (g.val⁻¹ * e) :=
      (congrFun (hy_of w).2 ⟨g.val⁻¹ * e, hmemK⟩).symm
    have hgz : (g.val • z).val e = (g.val • ySub w).val e := by
      rw [hact g.val z, hact g.val (ySub w)]
      exact hz_eq
    rw [hgz]
    exact hc_in (g.val • ySub w) e he

private lemma card_admissibleBlocks_mul_le {B G : Type*} [TopologicalSpace B] [Finite B]
    [Group G] [DecidableEq G] (Y : MulSubshift B G) (K E : Finset G) :
    Nat.card (admissibleBlocks (Y : Set (G → B)) (K * E)) ≤
      Nat.card (admissibleBlocks (Y : Set (G → B)) K) *
        (Nat.card B) ^ ((K * E) \ K).card := by
  classical
  let _ : Fintype (admissibleBlocks (Y : Set (G → B)) (K * E)) := Fintype.ofFinite _
  let _ : Fintype (admissibleBlocks (Y : Set (G → B)) K) := Fintype.ofFinite _
  let _ : Fintype B := Fintype.ofFinite B
  choose x_of hx_of using fun w : admissibleBlocks (Y : Set (G → B)) (K * E) ↦ w.property
  let split : admissibleBlocks (Y : Set (G → B)) (K * E) →
      admissibleBlocks (Y : Set (G → B)) K × (↥((K * E) \ K) → B) :=
    fun w ↦ (⟨fun g ↦ x_of w g.val, ⟨x_of w, (hx_of w).1, rfl⟩⟩, fun d ↦ x_of w d.val)
  have hsplit_inj : Injective split := fun w₁ w₂ heq ↦ by
    apply Subtype.ext
    funext z
    have hF := congrFun (congrArg (fun p ↦ Subtype.val p.1) heq)
    have hD := congrFun (congrArg Prod.snd heq)
    rw [← congrFun (hx_of w₁).2 z, ← congrFun (hx_of w₂).2 z]
    by_cases hzK : z.val ∈ K
    · exact hF ⟨z.val, hzK⟩
    · exact hD ⟨z.val, Finset.mem_sdiff.mpr ⟨z.property, hzK⟩⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine (Fintype.card_le_of_injective split hsplit_inj).trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe]

private lemma card_mul_sdiff_le_sum_symmDiff {G : Type*} [Group G] [DecidableEq G]
    (K E : Finset G) :
    ((K * E) \ K).card ≤ ∑ e ∈ E, ((K.image (· * e)) ∆ K).card := by
  have hsub : (K * E) \ K ⊆ E.biUnion fun e ↦ (K.image (· * e)) ∆ K := by
    intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨hzK, hznK⟩
    rcases Finset.mem_mul.mp hzK with ⟨g, hg, e, he, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_symmDiff.mpr
      (.inl ⟨Finset.mem_image_of_mem _ hg, hznK⟩)⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

private lemma tendsto_sum_rightFoelner_symmDiff_mul_log {G : Type*} [Group G] [DecidableEq G]
    {K : ℕ → Finset G} (hR : IsRightFoelnerSeq K) (E : Finset G) (c : ℝ) :
    Tendsto (fun n ↦ (∑ e ∈ E, (((K n).image (· * e)) ∆ K n).card : ℝ) / ((K n).card : ℝ) * c)
      atTop (𝓝 0) := by
  have hterm : ∀ e : G, Tendsto (fun n ↦
      ((((K n).image (· * e)) ∆ K n).card : ℝ) / ((K n).card : ℝ)) atTop (𝓝 0) :=
    (isRightFoelnerSeq_iff_finset.mp hR).2
  have hsum : Tendsto (fun n ↦
      ∑ e ∈ E, ((((K n).image (· * e)) ∆ K n).card : ℝ) / ((K n).card : ℝ)) atTop (𝓝 0) := by
    induction E using Finset.induction_on with
    | empty => simp
    | @insert e s hes ih =>
      simpa only [Finset.sum_insert hes, add_zero] using (hterm e).add ih
  have hsum' : Tendsto (fun n ↦
      (∑ e ∈ E, ((((K n).image (· * e)) ∆ K n).card : ℝ)) / ((K n).card : ℝ) * c)
      atTop (𝓝 0) := by
    simpa [Finset.sum_div] using hsum.mul_const c
  exact hsum'

/-- On any finite-alphabet subshift `Y : MulSubshift B G` equipped with the left shift action
`g • y = Y.restrictShift g⁻¹ y`, the open-cover topological entropy along any Følner sequence
`F` is bounded above by the symbolic topological entropy `Y.topEntropy`. -/
theorem MulSubshift.actionCoverEntropy_le_topEntropy {B G : Type*}
    [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Group G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    {Y : MulSubshift B G} [MulAction G Y]
    (hact : ∀ (g : G) (y : Y), g • y = Y.restrictShift g⁻¹ y)
    {F : ℕ → Finset G} (hFne : ∀ n, (F n).Nonempty)
    (hFoel : IsFoelner G (Measure.count : Measure G) atTop (fun n ↦ (F n : Set G))) :
    Dynamics.actionCoverEntropy (Measure.count : Measure G) (fun n ↦ (F n : Set G))
      (Set.univ : Set Y) ≤ (Y.topEntropy : EReal) := by
  classical
  rcases isEmpty_or_nonempty Y with hY | hYne
  · exact (actionCoverEntropy_le_zero_of_isEmpty hFne hY).trans
      (EReal.coe_nonneg.mpr Y.topEntropy_nonneg)
  · obtain ⟨y₀⟩ := hYne
    have _ : Nonempty B := ⟨y₀.val 1⟩
    have hYne_set : (Y : Set (G → B)).Nonempty := ⟨y₀.val, y₀.property⟩
    have hR := isRightFoelnerSeq_inv_of_isFoelner hFne hFoel
    rw [Dynamics.actionCoverEntropy_def]
    refine iSup₂_le fun 𝒰 h𝒰 ↦ ?_
    -- Step 1: extract a uniform finite cylinder window `E` for `𝒰` via compactness of `Y`.
    obtain ⟨E, hsub_le⟩ := subcoverMincard_le_card_admissibleBlocks_mul hact h𝒰
    -- Step 2: bound normalized log subcover size at each `n` by the `E`-boundary term.
    have hbound : ∀ n : ℕ,
        (if (Measure.count : Measure G) (F n : Set G) = 0 ∨
            (Measure.count : Measure G) (F n : Set G) = ⊤ then (⊥ : EReal)
          else ENNReal.log (Dynamics.subcoverMincard (Set.univ : Set Y)
            (Dynamics.actionDynSetCover (F n : Set G) 𝒰)).toENNReal /
              (((Measure.count : Measure G) (F n : Set G)).toReal : EReal)) ≤
        ((Real.log (Nat.card (admissibleBlocks (Y : Set (G → B)) (F n)⁻¹)) /
            (((F n)⁻¹).card : ℝ) +
          (∑ e ∈ E, ((((F n)⁻¹.image (· * e)) ∆ (F n)⁻¹).card : ℝ)) /
            (((F n)⁻¹).card : ℝ) * Real.log (Nat.card B) : ℝ) : EReal) := fun n ↦ by
      rw [foelner_ite_count_finset (hFne n)]
      have _ : Nonempty (admissibleBlocks (Y : Set (G → B)) ((F n)⁻¹ * E)) :=
        (admissibleBlocks_nonempty_iff.mpr hYne_set).to_subtype
      have _ : Nonempty (admissibleBlocks (Y : Set (G → B)) (F n)⁻¹) :=
        (admissibleBlocks_nonempty_iff.mpr hYne_set).to_subtype
      have hpos_K : (0 : ℝ) < Nat.card (admissibleBlocks (Y : Set (G → B)) ((F n)⁻¹ * E)) :=
        Nat.cast_pos.mpr Nat.card_pos
      have hpos_F : (0 : ℝ) < Nat.card (admissibleBlocks (Y : Set (G → B)) (F n)⁻¹) :=
        Nat.cast_pos.mpr Nat.card_pos
      have hBnz : (Nat.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      have hlog_K : Real.log (Nat.card (admissibleBlocks (Y : Set (G → B)) ((F n)⁻¹ * E))) ≤
          Real.log (Nat.card (admissibleBlocks (Y : Set (G → B)) (F n)⁻¹)) +
            ((((F n)⁻¹ * E) \ (F n)⁻¹).card : ℝ) * Real.log (Nat.card B) := by
        have hle := Real.log_le_log hpos_K
          (Nat.cast_le.mpr (card_admissibleBlocks_mul_le Y (F n)⁻¹ E))
        push_cast at hle
        rwa [Real.log_mul hpos_F.ne' (pow_ne_zero _ hBnz), Real.log_pow] at hle
      have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hFne n).card_pos
      have hsdiff_r : ((((F n)⁻¹ * E) \ (F n)⁻¹).card : ℝ) ≤
          ∑ e ∈ E, ((((F n)⁻¹.image (· * e)) ∆ (F n)⁻¹).card : ℝ) := by
        exact_mod_cast card_mul_sdiff_le_sum_symmDiff (F n)⁻¹ E
      have hreal_div :
          Real.log (Nat.card (admissibleBlocks (Y : Set (G → B)) ((F n)⁻¹ * E))) /
            ((F n).card : ℝ) ≤
          Real.log (Nat.card (admissibleBlocks (Y : Set (G → B)) (F n)⁻¹)) /
              (((F n)⁻¹).card : ℝ) +
            (∑ e ∈ E, ((((F n)⁻¹.image (· * e)) ∆ (F n)⁻¹).card : ℝ)) /
              (((F n)⁻¹).card : ℝ) * Real.log (Nat.card B) := by
        rw [Finset.card_inv]
        have hdiv := div_le_div_of_nonneg_right hlog_K hFn_pos.le
        rw [add_div] at hdiv
        refine hdiv.trans (add_le_add le_rfl ?_)
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsdiff_r hFn_pos.le)
          (Real.log_natCast_nonneg _)
      have hlog_adm :
          ENNReal.log (Nat.card (admissibleBlocks (Y : Set (G → B)) ((F n)⁻¹ * E)) : ENNReal) =
            (Real.log (Nat.card (admissibleBlocks (Y : Set (G → B)) ((F n)⁻¹ * E))) : EReal) := by
        rw [ENNReal.log_pos_real (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
          (ENNReal.natCast_ne_top _), ENNReal.toReal_natCast]
      have hstep₁ :
          ENNReal.log (Dynamics.subcoverMincard (Set.univ : Set Y)
            (Dynamics.actionDynSetCover (F n : Set G) 𝒰)).toENNReal / (((F n).card : ℝ) : EReal) ≤
          ((Real.log (Nat.card (admissibleBlocks (Y : Set (G → B)) ((F n)⁻¹ * E))) /
              ((F n).card : ℝ) : ℝ) : EReal) := by
        rw [EReal.coe_div, ← hlog_adm]
        exact EReal.monotone_div_right_of_nonneg (EReal.coe_nonneg.mpr hFn_pos.le)
          (ENNReal.log_monotone (by simpa using ENat.toENNReal_mono (hsub_le (hFne n))))
      exact hstep₁.trans (EReal.coe_le_coe_iff.mpr hreal_div)
    -- Step 3: take `limsup` along `F`, using right-Følner decay of the boundary term.
    have hF_foel := tendsto_sum_rightFoelner_symmDiff_mul_log hR E (Real.log (Nat.card B))
    have htend : Tendsto (fun n ↦
        ((Real.log (Nat.card (admissibleBlocks (Y : Set (G → B)) (F n)⁻¹)) /
            (((F n)⁻¹).card : ℝ) +
          (∑ e ∈ E, ((((F n)⁻¹.image (· * e)) ∆ (F n)⁻¹).card : ℝ)) /
            (((F n)⁻¹).card : ℝ) * Real.log (Nat.card B) : ℝ) : EReal))
        atTop (𝓝 (Y.topEntropy : EReal)) := by
      have hsum_top : Tendsto (fun n ↦
          Real.log (Nat.card (admissibleBlocks (Y : Set (G → B)) (F n)⁻¹)) /
            (((F n)⁻¹).card : ℝ) +
          (∑ e ∈ E, ((((F n)⁻¹.image (· * e)) ∆ (F n)⁻¹).card : ℝ)) /
            (((F n)⁻¹).card : ℝ) * Real.log (Nat.card B))
          atTop (𝓝 Y.topEntropy) := by
        simpa only [add_zero] using (Y.tendsto_topEntropy_of_isRightFoelnerSeq hR).add hF_foel
      exact ((EReal.continuous_coe_iff.mpr continuous_id).tendsto Y.topEntropy).comp hsum_top
    rw [Dynamics.actionCoverEntropyOf_def, Dynamics.foelnerExpGrowthSup_def]
    exact (limsup_le_limsup (Eventually.of_forall hbound)).trans htend.limsup_eq.le

/-- Any subshift with `MulSubshift.HasTCPE` satisfies the symbolic TCPE condition: every
finite-alphabet symbolic factor `Y` is either a singleton or has strictly positive topological
entropy `0 < Y.topEntropy`. -/
theorem MulSubshift.HasTCPE.pos_topEntropy_of_isFactorMap {A B G : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Group G]
    {X : MulSubshift A G} (hX : X.HasTCPE) {Y : MulSubshift B G} {Φ : X → Y}
    (hΦ : X.IsFactorMap Y Φ) :
    (Nonempty Y ∧ Subsingleton Y) ∨ 0 < Y.topEntropy := by
  let _ : MulAction G Y := leftShiftMulAction Y
  have _ : ContinuousConstSMul G Y := leftShiftContinuousConstSMul Y
  rcases MulSubshift.hasTCPE_imp_univ hX Y Φ hΦ.1.1 hΦ.2 (fun g x ↦ hΦ.1.2 g⁻¹ x) with
      ⟨hne, hsub⟩ | hpos
  · exact .inl ⟨hne, hsub⟩
  · obtain ⟨⟨F, hFne, hFoel⟩, hent⟩ := hasPositiveCoverEntropy_iff.mp hpos
    let _ : MeasurableSpace G := ⊤
    have _ : MeasurableSingletonClass G := @MeasurableSingletonClass.mk G ⊤ fun _ ↦ trivial
    exact .inr (EReal.coe_pos.mp ((hent F hFne hFoel).trans_le
      (Y.actionCoverEntropy_le_topEntropy (fun _ _ ↦ rfl) hFne hFoel)))

end SymbolicBridge

/-! ### 5. Witnesses -/

section Witnesses

/-- Concrete positive witness: the full binary shift on `Multiplicative (ℤ × ℤ)` has TCPE. -/
theorem witness_hasTCPE_top_bool_mulIntProdInt :
    (⊤ : MulSubshift Bool (Multiplicative (ℤ × ℤ))).HasTCPE := by
  have _ : Countable (Multiplicative (ℤ × ℤ)) := Multiplicative.toAdd.injective.countable
  exact MulSubshift.hasTCPE_top (TauCeti.HasFoelnerSets.of_commGroup _)

/-- Concrete negative witness: the two-point constant subshift on `Multiplicative (ℤ × ℤ)`
fails TCPE. -/
theorem witness_not_hasTCPE_constBoolSubshift_mulIntProdInt :
    ¬ (constBoolSubshift (Multiplicative (ℤ × ℤ))).HasTCPE :=
  MulSubshift.not_hasTCPE_of_isFactorMap_constBool (MulSubshift.isFactorMap_id _)

/-- Concrete empty witness: `⊥` fails TCPE because `⊥` is neither a singleton nor of positive
entropy. -/
theorem witness_not_hasTCPE_bot_bool_mulIntProdInt :
    ¬ (⊥ : MulSubshift Bool (Multiplicative (ℤ × ℤ))).HasTCPE :=
  MulSubshift.not_hasTCPE_bot

end Witnesses

end SymbolicDynamics.FullShift
