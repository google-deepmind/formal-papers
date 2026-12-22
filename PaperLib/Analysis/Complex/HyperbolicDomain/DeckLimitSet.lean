/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HyperbolicDomain.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.Regular.Basic
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Group

import PaperLib.Analysis.GromovHyperbolicDomains.HyperbolicModels
import Mathlib.Data.Nat.Nth
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle

/-!
# Deck Transformations and Limit Sets of Hyperbolic Covering Maps

This module develops the deck transformation theory and boundary limit set for holomorphic
universal covering maps `p : Metric.ball (0 : ℂ) 1 → Ω`:

1. **Regularity and isometric deck action**: every holomorphic covering map onto a hyperbolic
   domain `Ω` has regular deck action (`Complex.isRegular_restrict_of_isHyperbolicDomain`), acts
   holomorphically (`Complex.differentiableOn_deck_smul`), embeds into `TauCeti.unitDiscAut`
   (`Complex.deckToUnitDiscAut`), preserves `TauCeti.hyperbolicDist`
   (`Complex.hyperbolicDist_deck_smul_eq`), and computes `Complex.domainHyperbolicDist` over
   `deck p₀` (`Complex.domainHyperbolicDist_eq_iInf_deck`).
2. **Deck limit set and basepoint independence**: `Complex.deckLimitSet p₀ z` is the boundary
   accumulation set of the deck orbit of `z`, is empty when `deck p₀` is finite
   (`Complex.deckLimitSet_id`), and is basepoint-independent (`Complex.deckLimitSet_eq`).
3. **Ordinary-point separation and covering-distance comparison**: outside `deckLimitSet`, deck
   orbits stay uniformly separated from `τ ∈ sphere (0 : ℂ) 1`
   (`Complex.exists_ball_disjoint_deck_orbit_of_notMem_deckLimitSet`) and any sequence tending to
   `τ` satisfies a bounded hyperbolic comparison
   (`Complex.abs_domainHyperbolicDist_sub_hyperbolicDist_le_of_notMem_deckLimitSet`).
4. **Topological obstruction at ordinary points**: if `deck p₀ ≠ ⊥`, no injective self-map of
   `ball (0 : ℂ) 1` semiconjugating `p` to a map `F` can send all orbits to an ordinary boundary
   point `τ ∉ deckLimitSet p₀ z₀` (`Complex.no_homeomorph_lift_tendsto_notMem_deckLimitSet`).

## Main declarations

* `Complex.isRegular_restrict_of_isHyperbolicDomain`, `Complex.differentiableOn_deck_smul`,
  `Complex.deckToUnitDiscAut`, `Complex.hyperbolicDist_deck_smul_eq`,
  `Complex.domainHyperbolicDist_eq_iInf_deck`,
  `Complex.exists_deck_hyperbolicDist_eq_domainHyperbolicDist`.
* `Complex.deckLimitSet`, `Complex.deckLimitSet_def`, `Complex.mem_deckLimitSet_iff`,
  `Complex.deckLimitSet_eq_empty_of_finite`, `Complex.deckLimitSet_id`, `Complex.deckLimitSet_eq`.
* `Complex.exists_ball_disjoint_deck_orbit_of_notMem_deckLimitSet`,
  `Complex.abs_domainHyperbolicDist_sub_hyperbolicDist_le_of_notMem_deckLimitSet`,
  `Complex.no_homeomorph_lift_tendsto_notMem_deckLimitSet`.

## References

* Rahim Kargar, *Characterizations of extremal hyperbolic rates via Herglotz measures and
  Koenigs linearization*, arXiv:2608.18781 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ComplexConjugate ENNReal

namespace Complex

/-! ### Section 1: Regularity and Isometric Deck Action -/

section DeckAction

private def ballEquivUnitDisc : ball (0 : ℂ) 1 ≃ Complex.UnitDisc where
  toFun z := Complex.UnitDisc.mk z.val (mem_ball_zero_iff.mp z.property)
  invFun z := ⟨z.val, mem_ball_zero_iff.mpr z.norm_lt_one⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Complex.UnitDisc.coe_injective rfl

private lemma isCoveringMap_congr_target {E B₁ B₂ : Set ℂ} {p : ℂ → ℂ} (hB : B₁ = B₂)
    {hm₁ : MapsTo p E B₁} (hc₁ : IsCoveringMap (hm₁.restrict p E B₁))
    {hm₂ : MapsTo p E B₂} : IsCoveringMap (hm₂.restrict p E B₂) := by
  subst hB; exact hc₁

private lemma exists_deck_smul_eq_of_eq {Ω : Set ℂ} {p : ℂ → ℂ}
    {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω} (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) {e e' : ball (0 : ℂ) 1}
    (heq : p e.val = p e'.val) : ∃ γ : deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω), γ • e = e' := by
  have : PreconnectedSpace (ball (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) 1).isPreconnected
  obtain ⟨φ, hφ_diff, hφ_maps, hφe, hpφ⟩ := exists_holomorphic_lift_ball_of_isCoveringMap
    isOpen_ball hp_diff hmaps Subset.rfl hmaps hp_diff hp_cov e.property e'.property heq
  obtain ⟨ψ, hψ_diff, hψ_maps, hψe', hpψ⟩ := exists_holomorphic_lift_ball_of_isCoveringMap
    isOpen_ball hp_diff hmaps Subset.rfl hmaps hp_diff hp_cov e'.property e.property heq.symm
  let φ₀ : C(ball (0 : ℂ) 1, ball (0 : ℂ) 1) := ⟨fun z ↦ ⟨φ z.val, hφ_maps z.property⟩,
    Continuous.subtype_mk
      (hφ_diff.continuousOn.comp_continuous continuous_subtypeVal (·.property)) _⟩
  let ψ₀ : C(ball (0 : ℂ) 1, ball (0 : ℂ) 1) := ⟨fun z ↦ ⟨ψ z.val, hψ_maps z.property⟩,
    Continuous.subtype_mk
      (hψ_diff.continuousOn.comp_continuous continuous_subtypeVal (·.property)) _⟩
  let γ₀ : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1 :=
    { toFun := φ₀, invFun := ψ₀,
      left_inv := congrFun (hp_cov.eq_of_comp_eq (ψ₀.continuous.comp φ₀.continuous)
        continuous_id (by ext z; exact (hpψ _ (hφ_maps z.property)).trans (hpφ z.val z.property)) e
        (Subtype.ext <| by simp [φ₀, ψ₀, hφe, hψe'])),
      right_inv := congrFun (hp_cov.eq_of_comp_eq (φ₀.continuous.comp ψ₀.continuous)
        continuous_id (by ext z; exact (hpφ _ (hψ_maps z.property)).trans (hpψ z.val z.property)) e'
        (Subtype.ext <| by simp [φ₀, ψ₀, hψe', hφe])),
      continuous_toFun := φ₀.continuous, continuous_invFun := ψ₀.continuous }
  exact ⟨⟨γ₀, deck.mem_iff.mpr (by ext z; exact hpφ z.val z.property)⟩, Subtype.ext hφe⟩

/-- Every holomorphic covering map `p : ball (0 : ℂ) 1 → Ω` onto a hyperbolic domain has regular
deck action. -/
theorem isRegular_restrict_of_isHyperbolicDomain {Ω : Set ℂ} (hΩ : IsHyperbolicDomain Ω) {p : ℂ → ℂ}
    {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω} (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) :
    TauCeti.Deck.IsRegular (hmaps.restrict p (ball (0 : ℂ) 1) Ω) := by
  rw [TauCeti.Deck.isRegular_iff_exists_apply_eq]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun {e e'} heq ↦
    exists_deck_smul_eq_of_eq hp_diff hp_cov (congrArg Subtype.val heq)⟩
  obtain ⟨u, hu, hpu⟩ := surjective_of_isCoveringMap_ball hΩ.isConnected hp_cov y hy
  exact ⟨⟨u, hu⟩, Subtype.ext hpu⟩

/-- Every deck transformation of a holomorphic covering map `p : ball (0 : ℂ) 1 → Ω` acts
holomorphically on `ball (0 : ℂ) 1`. -/
theorem differentiableOn_deck_smul {Ω : Set ℂ} {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    (γ : deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) :
    DifferentiableOn ℂ (Function.extend (Subtype.val : ball (0 : ℂ) 1 → ℂ)
      (fun z ↦ ((γ • z : ball (0 : ℂ) 1) : ℂ)) (fun _ ↦ 0)) (ball (0 : ℂ) 1) := by
  have : PreconnectedSpace (ball (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) 1).isPreconnected
  let e₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self one_pos⟩
  obtain ⟨φ, hφ_diff, hφ_maps, hφ0, hpφ⟩ := exists_holomorphic_lift_ball_of_isCoveringMap
    isOpen_ball hp_diff hmaps Subset.rfl hmaps hp_diff hp_cov e₀.property (γ • e₀).property
    (congrArg Subtype.val (deck.proj_smul γ e₀)).symm
  let φ₀ : ball (0 : ℂ) 1 → ball (0 : ℂ) 1 := fun z ↦ ⟨φ z.val, hφ_maps z.property⟩
  have hφ₀_cont : Continuous φ₀ := Continuous.subtype_mk
    (hφ_diff.continuousOn.comp_continuous continuous_subtypeVal (·.property)) _
  have hcomp : hmaps.restrict p (ball (0 : ℂ) 1) Ω ∘ φ₀ =
      hmaps.restrict p (ball (0 : ℂ) 1) Ω ∘ γ.val := by
    ext z; exact (hpφ z.val z.property).trans (congrArg Subtype.val (deck.proj_smul γ z)).symm
  have hφ₀_eq : φ₀ = γ.val :=
    hp_cov.eq_of_comp_eq hφ₀_cont γ.val.continuous hcomp e₀ (Subtype.ext hφ0)
  refine hφ_diff.congr fun z hz ↦ ?_
  rw [Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩]
  exact (congrArg Subtype.val (congrFun hφ₀_eq ⟨z, hz⟩)).symm

private lemma exists_unitDiscStandardAutomorphism_deck_aux {Ω : Set ℂ} {p : ℂ → ℂ}
    {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω} (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    (γ : deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) :
    ∃ (u : Circle) (a : Complex.UnitDisc),
      (a : ℂ) = ((γ⁻¹ • (⟨0, mem_ball_self one_pos⟩ : ball (0 : ℂ) 1) : ball (0 : ℂ) 1) : ℂ) ∧
      (ballEquivUnitDisc.symm.trans γ.val.toEquiv).trans ballEquivUnitDisc =
        TauCeti.unitDiscStandardAutomorphismEquiv u a := by
  let f : ℂ → ℂ := Function.extend (Subtype.val : ball (0 : ℂ) 1 → ℂ)
    (fun w ↦ ((γ • w : ball (0 : ℂ) 1) : ℂ)) (fun _ ↦ 0)
  let g : ℂ → ℂ := Function.extend (Subtype.val : ball (0 : ℂ) 1 → ℂ)
    (fun w ↦ ((γ⁻¹ • w : ball (0 : ℂ) 1) : ℂ)) (fun _ ↦ 0)
  have hf_at {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
      f z = ((γ • (⟨z, hz⟩ : ball (0 : ℂ) 1) : ball (0 : ℂ) 1) : ℂ) :=
    Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩
  have hg_at {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
      g z = ((γ⁻¹ • (⟨z, hz⟩ : ball (0 : ℂ) 1) : ball (0 : ℂ) 1) : ℂ) :=
    Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩
  obtain ⟨u, a, ha, hua⟩ := TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
    (f := f) (g := g) (differentiableOn_deck_smul hp_diff hp_cov γ)
    (differentiableOn_deck_smul hp_diff hp_cov γ⁻¹)
    (fun z hz ↦ by rw [hf_at hz]; exact (γ • (⟨z, hz⟩ : ball (0 : ℂ) 1)).property)
    (fun z hz ↦ by rw [hg_at hz]; exact (γ⁻¹ • (⟨z, hz⟩ : ball (0 : ℂ) 1)).property)
    (fun z hz ↦ by
      rw [hf_at hz, hg_at (γ • (⟨z, hz⟩ : ball (0 : ℂ) 1)).property]
      exact congrArg Subtype.val (inv_smul_smul γ (⟨z, hz⟩ : ball (0 : ℂ) 1)))
    (fun z hz ↦ by
      rw [hg_at hz, hf_at (γ⁻¹ • (⟨z, hz⟩ : ball (0 : ℂ) 1)).property]
      exact congrArg Subtype.val (smul_inv_smul γ (⟨z, hz⟩ : ball (0 : ℂ) 1)))
  exact ⟨u, a, ha.trans (hg_at (mem_ball_self one_pos)), Equiv.ext fun z ↦
    Complex.UnitDisc.coe_injective ((hf_at (mem_ball_zero_iff.mpr z.norm_lt_one)).symm.trans
      (hua z))⟩

/-- Canonical group homomorphism embedding `deck p₀` into `TauCeti.unitDiscAut`. -/
noncomputable def deckToUnitDiscAut {Ω : Set ℂ} {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) :
    deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω) →* TauCeti.unitDiscAut where
  toFun γ := ⟨(ballEquivUnitDisc.symm.trans γ.val.toEquiv).trans ballEquivUnitDisc, by
    obtain ⟨u, a, -, he⟩ := exists_unitDiscStandardAutomorphism_deck_aux hp_diff hp_cov γ
    rw [he]; exact TauCeti.unitDiscStandardAutomorphismEquiv_mem_unitDiscAut u a⟩
  map_one' := Subtype.ext (Equiv.ext fun _ ↦ Complex.UnitDisc.coe_injective rfl)
  map_mul' _ _ := Subtype.ext (Equiv.ext fun _ ↦ Complex.UnitDisc.coe_injective rfl)

/-- Evaluation formula for `Complex.deckToUnitDiscAut` on underlying complex points. -/
@[simp, grind =]
theorem deckToUnitDiscAut_apply {Ω : Set ℂ} {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    (γ : deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) (z : Complex.UnitDisc) :
    (((deckToUnitDiscAut hp_diff hp_cov γ : Equiv.Perm Complex.UnitDisc) z) : ℂ) =
      ((γ • (⟨z.val, mem_ball_zero_iff.mpr z.norm_lt_one⟩ : ball (0 : ℂ) 1) :
        ball (0 : ℂ) 1) : ℂ) := by
  rfl

/-- `Complex.deckToUnitDiscAut` is injective. -/
theorem deckToUnitDiscAut_injective {Ω : Set ℂ} {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) :
    Function.Injective (deckToUnitDiscAut hp_diff hp_cov) := fun _ _ h ↦
  Subtype.ext (Homeomorph.ext fun z ↦ Subtype.ext <| congrArg (fun e : TauCeti.unitDiscAut ↦
    ((e : Equiv.Perm Complex.UnitDisc) (ballEquivUnitDisc z) : ℂ)) h)

/-- Every deck transformation of a holomorphic covering `p : ball (0 : ℂ) 1 → Ω` acts as a
standard unit-disc automorphism `z ↦ u * (z - a) / (1 - conj a * z)` with `a = γ⁻¹ • 0`. -/
theorem exists_unitDiscStandardAutomorphism_deck_smul {Ω : Set ℂ} {p : ℂ → ℂ}
    {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω} (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    (γ : deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) :
    ∃ (u : Circle) (a : Complex.UnitDisc),
      (a : ℂ) = ((γ⁻¹ • (⟨0, mem_ball_self one_pos⟩ : ball (0 : ℂ) 1) : ball (0 : ℂ) 1) : ℂ) ∧
      ∀ z : ball (0 : ℂ) 1, ((γ • z : ball (0 : ℂ) 1) : ℂ) =
        (u : ℂ) * ((z.val - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z.val)) := by
  obtain ⟨u, a, ha, he⟩ := exists_unitDiscStandardAutomorphism_deck_aux hp_diff hp_cov γ
  refine ⟨u, a, ha, fun z ↦ ?_⟩
  have hz := congrArg (fun f : Equiv.Perm Complex.UnitDisc ↦ (f (ballEquivUnitDisc z) : ℂ)) he
  rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at hz; exact hz

/-- Every deck transformation of a holomorphic covering `p : ball (0 : ℂ) 1 → Ω` preserves
`TauCeti.hyperbolicDist`. -/
theorem hyperbolicDist_deck_smul_eq {Ω : Set ℂ} {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    (γ : deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) (u v : ball (0 : ℂ) 1) :
    TauCeti.hyperbolicDist ((γ • u : ball (0 : ℂ) 1) : ℂ) ((γ • v : ball (0 : ℂ) 1) : ℂ) =
      TauCeti.hyperbolicDist u.val v.val := by
  obtain ⟨c, a, -, he⟩ := exists_unitDiscStandardAutomorphism_deck_aux hp_diff hp_cov γ
  have hpt (w : ball (0 : ℂ) 1) : ((γ • w : ball (0 : ℂ) 1) : ℂ) =
      (TauCeti.unitDiscStandardAutomorphismEquiv c a (ballEquivUnitDisc w) : ℂ) :=
    congrArg (fun f : Equiv.Perm Complex.UnitDisc ↦ (f (ballEquivUnitDisc w) : ℂ)) he
  rw [hpt u, hpt v, TauCeti.hyperbolicDist_unitDiscStandardAutomorphismEquiv]; rfl

private lemma exists_hyperbolicDist_eq_domainHyperbolicDist_ball {Ω : Set ℂ}
    (hΩ : IsHyperbolicDomain Ω) {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) (z w : ball (0 : ℂ) 1) :
    domainHyperbolicDist Ω (p z.val) (p w.val) =
      ⨅ (v : {v : ℂ // v ∈ ball (0 : ℂ) 1 ∧ p v = p w.val}),
        ENNReal.ofReal (2 * TauCeti.hyperbolicDist z.val v.val) ∧
    ∃ v ∈ ball (0 : ℂ) 1, p v = p w.val ∧ domainHyperbolicDist Ω (p z.val) (p w.val) =
      ENNReal.ofReal (2 * TauCeti.hyperbolicDist z.val v) := by
  have hcc : connectedComponentIn Ω (p z.val) = Ω :=
    hΩ.isConnected.isPreconnected.connectedComponentIn (hmaps z.property)
  have hC : IsHyperbolicDomain (connectedComponentIn Ω (p z.val)) := by rw [hcc]; exact hΩ
  have hmaps' : MapsTo p (ball (0 : ℂ) 1) (connectedComponentIn Ω (p z.val)) :=
    fun _ hx ↦ by rw [hcc]; exact hmaps hx
  have hw' : p w.val ∈ connectedComponentIn Ω (p z.val) := by rw [hcc]; exact hmaps w.property
  have hcov' := isCoveringMap_congr_target hcc.symm hp_cov (hm₂ := hmaps')
  exact ⟨domainHyperbolicDist_eq_iInf_right_of_isCoveringMap hC hw' hp_diff hcov' z.property rfl,
    exists_hyperbolicDist_eq_domainHyperbolicDist hC hw' hp_diff hcov' z.property rfl⟩

/-- On a hyperbolic domain `Ω` with holomorphic covering `p : ball (0 : ℂ) 1 → Ω`,
`Complex.domainHyperbolicDist` is the infimum of `2 * TauCeti.hyperbolicDist z (γ • w)` over
deck transformations `γ : deck p₀`. -/
theorem domainHyperbolicDist_eq_iInf_deck {Ω : Set ℂ} (hΩ : IsHyperbolicDomain Ω) {p : ℂ → ℂ}
    {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω} (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) (z w : ball (0 : ℂ) 1) :
    domainHyperbolicDist Ω (p z.val) (p w.val) = ⨅ γ : deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω),
      ENNReal.ofReal (2 * TauCeti.hyperbolicDist z.val ((γ • w : ball (0 : ℂ) 1) : ℂ)) := by
  rw [(exists_hyperbolicDist_eq_domainHyperbolicDist_ball hΩ hp_diff hp_cov z w).1]
  refine le_antisymm (le_iInf fun γ ↦ iInf_le
    (fun v : {v : ℂ // v ∈ ball (0 : ℂ) 1 ∧ p v = p w.val} ↦
      ENNReal.ofReal (2 * TauCeti.hyperbolicDist z.val v.val))
    ⟨((γ • w : ball (0 : ℂ) 1) : ℂ), (γ • w).property, congrArg Subtype.val (deck.proj_smul γ w)⟩)
    (le_iInf fun v ↦ ?_)
  obtain ⟨γ, hγ⟩ := (isRegular_restrict_of_isHyperbolicDomain hΩ hp_diff hp_cov).exists_apply_eq
    (Subtype.ext v.property.2.symm : hmaps.restrict p (ball (0 : ℂ) 1) Ω w =
      hmaps.restrict p (ball (0 : ℂ) 1) Ω ⟨v.val, v.property.1⟩)
  rw [← (congrArg Subtype.val hγ : ((γ • w : ball (0 : ℂ) 1) : ℂ) = v.val)]
  exact iInf_le (fun γ : deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω) ↦
    ENNReal.ofReal (2 * TauCeti.hyperbolicDist z.val ((γ • w : ball (0 : ℂ) 1) : ℂ))) γ

/-- Attainment over `deck p₀` for `Complex.domainHyperbolicDist`. -/
theorem exists_deck_hyperbolicDist_eq_domainHyperbolicDist {Ω : Set ℂ} (hΩ : IsHyperbolicDomain Ω)
    {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) (z w : ball (0 : ℂ) 1) :
    ∃ γ : deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω), domainHyperbolicDist Ω (p z.val) (p w.val) =
      ENNReal.ofReal (2 * TauCeti.hyperbolicDist z.val ((γ • w : ball (0 : ℂ) 1) : ℂ)) := by
  obtain ⟨v, hv, hpv, hdist⟩ :=
    (exists_hyperbolicDist_eq_domainHyperbolicDist_ball hΩ hp_diff hp_cov z w).2
  obtain ⟨γ, hγ⟩ := (isRegular_restrict_of_isHyperbolicDomain hΩ hp_diff hp_cov).exists_apply_eq
    (Subtype.ext hpv.symm : hmaps.restrict p (ball (0 : ℂ) 1) Ω w =
      hmaps.restrict p (ball (0 : ℂ) 1) Ω ⟨v, hv⟩)
  exact ⟨γ, by rw [deck.smul_eq_apply, show (γ.val w).val = v from congrArg Subtype.val hγ, hdist]⟩

end DeckAction

/-! ### Section 2: Deck Limit Set and Basepoint Independence -/

section DeckLimitSet

/-- The **deck limit set** `Complex.deckLimitSet p₀ z` of a map `p₀ : ball (0 : ℂ) 1 → X` at
basepoint `z : ball (0 : ℂ) 1`: the intersection of `Metric.sphere (0 : ℂ) 1` with the closure
in `ℂ` of the `deck p₀`-orbit of `z`. -/
@[expose] noncomputable def deckLimitSet {X : Type*} (p₀ : ball (0 : ℂ) 1 → X)
    (z : ball (0 : ℂ) 1) : Set ℂ :=
  sphere (0 : ℂ) 1 ∩ closure ((fun γ : deck p₀ ↦ ((γ • z : ball (0 : ℂ) 1) : ℂ)) '' Set.univ)

/-- Definitional characterization of `Complex.deckLimitSet`. -/
theorem deckLimitSet_def {X : Type*} (p₀ : ball (0 : ℂ) 1 → X) (z : ball (0 : ℂ) 1) :
    deckLimitSet p₀ z = sphere (0 : ℂ) 1 ∩
      closure ((fun γ : deck p₀ ↦ ((γ • z : ball (0 : ℂ) 1) : ℂ)) '' Set.univ) := rfl

/-- Membership characterization for `Complex.deckLimitSet`. -/
@[simp, grind =]
theorem mem_deckLimitSet_iff {X : Type*} {p₀ : ball (0 : ℂ) 1 → X} {z : ball (0 : ℂ) 1} {τ : ℂ} :
    τ ∈ deckLimitSet p₀ z ↔ τ ∈ sphere (0 : ℂ) 1 ∧
      τ ∈ closure ((fun γ : deck p₀ ↦ ((γ • z : ball (0 : ℂ) 1) : ℂ)) '' Set.univ) := Iff.rfl

/-- Any map `p₀ : ball (0 : ℂ) 1 → X` with finite deck group has empty deck limit set. -/
theorem deckLimitSet_eq_empty_of_finite {X : Type*} (p₀ : ball (0 : ℂ) 1 → X) [Finite (deck p₀)]
    (z : ball (0 : ℂ) 1) : deckLimitSet p₀ z = ∅ := by
  ext τ; simp only [mem_deckLimitSet_iff, mem_empty_iff_false, iff_false, not_and]; intro hτ
  rw [(Set.finite_univ.image _).isClosed.closure_eq]; rintro ⟨γ, -, rfl⟩
  linarith [mem_ball_zero_iff.mp (γ • z).property, mem_sphere_zero_iff_norm.mp hτ]

/-- Concrete witness: the deck limit set of the identity map on `Metric.ball (0 : ℂ) 1` is `∅`. -/
@[simp]
theorem deckLimitSet_id (z : ball (0 : ℂ) 1) :
    deckLimitSet (id : ball (0 : ℂ) 1 → ball (0 : ℂ) 1) z = ∅ := by
  have : Subsingleton (deck (id : ball (0 : ℂ) 1 → ball (0 : ℂ) 1)) :=
    ⟨fun γ₁ γ₂ ↦ Subtype.ext <| Homeomorph.ext fun w ↦
      (congrFun (deck.comp_eq γ₁) w).trans (congrFun (deck.comp_eq γ₂) w).symm⟩
  exact deckLimitSet_eq_empty_of_finite id z

private lemma deckLimitSet_subset {Ω : Set ℂ} {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) (z₁ z₂ : ball (0 : ℂ) 1) :
    deckLimitSet (hmaps.restrict p (ball (0 : ℂ) 1) Ω) z₁ ⊆
      deckLimitSet (hmaps.restrict p (ball (0 : ℂ) 1) Ω) z₂ := by
  intro τ hτ; rw [mem_deckLimitSet_iff] at hτ ⊢
  refine ⟨hτ.1, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  let S : ℝ := Real.sinh (TauCeti.hyperbolicDist z₁.val z₂.val)
  have hS_nn : 0 ≤ S := Real.sinh_nonneg_iff.mpr (TauCeti.hyperbolicDist_nonneg z₁.val z₂.val)
  let δ : ℝ := min (ε / 2) ((ε / 2) ^ 2 / (2 * (S + 1) ^ 2))
  obtain ⟨w, ⟨γ, -, rfl⟩, hw_dist⟩ :=
    Metric.mem_closure_iff.mp hτ.2 δ (lt_min (by positivity) (by positivity))
  refine ⟨((γ • z₂ : ball (0 : ℂ) 1) : ℂ), ⟨γ, mem_univ γ, rfl⟩, ?_⟩
  let u : ℂ := ((γ • z₁ : ball (0 : ℂ) 1) : ℂ)
  let v : ℂ := ((γ • z₂ : ball (0 : ℂ) 1) : ℂ)
  have hden_pos : 0 < Real.sqrt ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos
      (by nlinarith [mem_ball_zero_iff.mp (γ • z₁).property, norm_nonneg u])
      (by nlinarith [mem_ball_zero_iff.mp (γ • z₂).property, norm_nonneg v]))
  have hsinh : dist u v = S * Real.sqrt ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)) := by
    have hs := congrArg Real.sinh (by rw [← hyperbolicDist_deck_smul_eq hp_diff hp_cov γ z₁ z₂,
      Metric.hyperbolicDist_eq_arsinh (mem_ball_zero_iff.mp (γ • z₁).property)
        (mem_ball_zero_iff.mp (γ • z₂).property)] : TauCeti.hyperbolicDist z₁.val z₂.val = _)
    rw [Real.sinh_arsinh, eq_div_iff hden_pos.ne'] at hs; exact hs.symm
  have huτ : ‖u - τ‖ < δ := by
    change dist τ u < δ at hw_dist; rwa [Complex.dist_eq, norm_sub_rev] at hw_dist
  have h1u : 1 - ‖u‖ ^ 2 ≤ 2 * ‖u - τ‖ := by
    have hdiff : 1 - ‖u‖ ≤ ‖u - τ‖ := by
      simpa [mem_sphere_zero_iff_norm.mp hτ.1, norm_sub_rev] using norm_sub_norm_le τ u
    nlinarith [norm_nonneg u, mem_ball_zero_iff.mp (γ • z₁).property]
  have h1u_nn : 0 ≤ 1 - ‖u‖ ^ 2 := by
    nlinarith [mem_ball_zero_iff.mp (γ • z₁).property, norm_nonneg u]
  have h1v : 1 - ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  have hrad : Real.sqrt ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)) ≤ Real.sqrt (2 * δ) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left h1v h1u_nn])
  have hS_bd : S * Real.sqrt (2 * δ) < ε / 2 := by
    have h2δ : 2 * δ ≤ (ε / 2) ^ 2 / (S + 1) ^ 2 := by
      have hmin : δ ≤ (ε / 2) ^ 2 / (2 * (S + 1) ^ 2) := min_le_right _ _
      calc 2 * δ ≤ 2 * ((ε / 2) ^ 2 / (2 * (S + 1) ^ 2)) := by linarith
        _ = (ε / 2) ^ 2 / (S + 1) ^ 2 := by field_simp
    have hsqrt : Real.sqrt (2 * δ) ≤ (ε / 2) / (S + 1) := (Real.sqrt_le_sqrt h2δ).trans_eq <| by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    have hmul : (S + 1) * Real.sqrt (2 * δ) ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left hsqrt (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
    linarith [Real.sqrt_pos.mpr (by positivity : 0 < 2 * δ)]
  have hduv : dist u v < ε / 2 := hsinh ▸ (mul_le_mul_of_nonneg_left hrad hS_nn).trans_lt hS_bd
  have hτu : dist τ u < δ := by simpa [u] using hw_dist
  linarith [dist_triangle τ u v, show δ ≤ ε / 2 from min_le_left _ _]

/-- **Basepoint independence of the deck limit set**: for a holomorphic covering
`p : ball (0 : ℂ) 1 → Ω`, `Complex.deckLimitSet p₀ z` is independent of `z : ball (0 : ℂ) 1`. -/
theorem deckLimitSet_eq {Ω : Set ℂ} {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) (z₁ z₂ : ball (0 : ℂ) 1) :
    deckLimitSet (hmaps.restrict p (ball (0 : ℂ) 1) Ω) z₁ =
      deckLimitSet (hmaps.restrict p (ball (0 : ℂ) 1) Ω) z₂ :=
  le_antisymm (deckLimitSet_subset hp_diff hp_cov z₁ z₂)
    (deckLimitSet_subset hp_diff hp_cov z₂ z₁)

end DeckLimitSet

/-! ### Section 3: Ordinary-Point Separation and Covering-Distance Comparison -/

section OrdinaryPoints

/-- Every ordinary boundary point `τ ∈ sphere (0 : ℂ) 1 \ deckLimitSet p₀ z₀` has a Euclidean
neighborhood disjoint from the `deck p₀`-orbit of any basepoint `w : ball (0 : ℂ) 1`. -/
theorem exists_ball_disjoint_deck_orbit_of_notMem_deckLimitSet {Ω : Set ℂ} {p : ℂ → ℂ}
    {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω} (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) {z₀ : ball (0 : ℂ) 1} {τ : ℂ}
    (hτ_sphere : τ ∈ sphere (0 : ℂ) 1)
    (hτ_notMem : τ ∉ deckLimitSet (hmaps.restrict p (ball (0 : ℂ) 1) Ω) z₀) (w : ball (0 : ℂ) 1) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ γ : deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω),
      r ≤ ‖((γ • w : ball (0 : ℂ) 1) : ℂ) - τ‖ := by
  rw [deckLimitSet_eq hp_diff hp_cov z₀ w, mem_deckLimitSet_iff, not_and] at hτ_notMem
  have hnot_cl := hτ_notMem hτ_sphere
  rw [Metric.mem_closure_iff] at hnot_cl; push Not at hnot_cl
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hnot_cl
  refine ⟨min (δ / 2) (1 / 2), ⟨lt_min (by positivity) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩, fun γ ↦ ?_⟩
  have hle := hδ_le ((γ • w : ball (0 : ℂ) 1) : ℂ) ⟨γ, mem_univ γ, rfl⟩
  rw [Complex.dist_eq, norm_sub_rev] at hle; exact le_trans (min_le_left _ _) (by linarith)

/-- **Covering-distance comparison at ordinary boundary points**: if `τ ∈ sphere (0 : ℂ) 1` lies
outside `deckLimitSet p₀ z₀`, `w : ball (0 : ℂ) 1`, and `(z n : ℂ) → τ`, then
`|(domainHyperbolicDist Ω (p (z n).1) (p w.1)).toReal - 2 * TauCeti.hyperbolicDist (z n).1 w.1|`
is eventually bounded (with no Stolz hypothesis). -/
theorem abs_domainHyperbolicDist_sub_hyperbolicDist_le_of_notMem_deckLimitSet
    {Ω : Set ℂ} (hΩ : IsHyperbolicDomain Ω) {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) {z₀ : ball (0 : ℂ) 1} {τ : ℂ}
    (hτ_sphere : τ ∈ sphere (0 : ℂ) 1)
    (hτ_notMem : τ ∉ deckLimitSet (hmaps.restrict p (ball (0 : ℂ) 1) Ω) z₀)
    (w : ball (0 : ℂ) 1) {z : ℕ → ball (0 : ℂ) 1} (hz : Tendsto (fun n ↦ (z n : ℂ)) atTop (𝓝 τ)) :
    ∃ C > 0, ∀ᶠ n in atTop, |(domainHyperbolicDist Ω (p (z n).val) (p w.val)).toReal -
      2 * TauCeti.hyperbolicDist (z n).val w.val| ≤ C := by
  obtain ⟨r, ⟨hr_pos, hr_lt⟩, hr_sep⟩ :=
    exists_ball_disjoint_deck_orbit_of_notMem_deckLimitSet hp_diff hp_cov hτ_sphere hτ_notMem w
  have hw_norm : ‖w.val‖ < 1 := mem_ball_zero_iff.mp w.property
  let C : ℝ := Real.log (4 * (1 + ‖w.val‖) / (1 - ‖w.val‖)) - 2 * Real.log r
  refine ⟨C, by
    have h4 : 1 < 4 * (1 + ‖w.val‖) / (1 - ‖w.val‖) := by
      rw [one_lt_div (by linarith)]; linarith [norm_nonneg w.val]
    linarith [Real.log_pos h4, Real.log_neg hr_pos hr_lt], ?_⟩
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr
    hz)).eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < r / 2))] with n hn
  let ρ : ℝ := (domainHyperbolicDist Ω (p (z n).val) (p w.val)).toReal
  have hz_norm : ‖(z n : ℂ)‖ < 1 := mem_ball_zero_iff.mp (z n).property
  have hρ_le : ρ ≤ 2 * TauCeti.hyperbolicDist (z n).val w.val := by
    have hle : domainHyperbolicDist Ω (p (z n).val) (p w.val) ≤
        ENNReal.ofReal (2 * TauCeti.hyperbolicDist (z n).val w.val) := by
      rw [domainHyperbolicDist_eq_iInf_deck hΩ hp_diff hp_cov (z n) w]
      simpa using iInf_le (fun γ : deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω) ↦
        ENNReal.ofReal (2 * TauCeti.hyperbolicDist (z n).val ((γ • w : ball (0 : ℂ) 1) : ℂ))) 1
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity [TauCeti.hyperbolicDist_nonneg (z n).val w.val]))
  obtain ⟨γₙ, hγₙ_eq⟩ :=
    exists_deck_hyperbolicDist_eq_domainHyperbolicDist hΩ hp_diff hp_cov (z n) w
  let wₙ : ball (0 : ℂ) 1 := γₙ • w
  have hρ_eq : ρ = 2 * TauCeti.hyperbolicDist (z n).val wₙ.val := by
    change (domainHyperbolicDist Ω (p (z n).val) (p w.val)).toReal = _
    rw [hγₙ_eq,
      ENNReal.toReal_ofReal (by positivity [TauCeti.hyperbolicDist_nonneg (z n).val wₙ.val])]
  have hz_def_pos : 0 < 1 - ‖(z n : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z n : ℂ)]
  have hw_def_pos : 0 < 1 - ‖wₙ.val‖ ^ 2 := by
    nlinarith [norm_nonneg wₙ.val, mem_ball_zero_iff.mp wₙ.property]
  have hsinh_ge : r / Real.sqrt (1 - ‖(z n : ℂ)‖ ^ 2) ≤ 2 * Real.sinh (ρ / 2) := by
    have hzw_sep : r / 2 ≤ ‖(z n : ℂ) - wₙ.val‖ := by
      have htri := norm_sub_le_norm_sub_add_norm_sub wₙ.val (z n : ℂ) τ
      have hsep := hr_sep γₙ; rw [norm_sub_rev wₙ.val (z n : ℂ)] at htri; linarith
    have hsinh_div : (r / 2) / Real.sqrt (1 - ‖(z n : ℂ)‖ ^ 2) ≤ Real.sinh (ρ / 2) := by
      rw [hρ_eq, mul_div_cancel_left₀ _ two_ne_zero,
        TauCeti.sinh_hyperbolicDist hz_norm (mem_ball_zero_iff.mp wₙ.property)]
      exact (div_le_div_of_nonneg_right hzw_sep (Real.sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left (norm_nonneg _) (Real.sqrt_pos.mpr (mul_pos hz_def_pos
          hw_def_pos)) (Real.sqrt_le_sqrt (mul_le_of_le_one_right hz_def_pos.le
            (by nlinarith [norm_nonneg wₙ.val]))))
    calc r / Real.sqrt (1 - ‖(z n : ℂ)‖ ^ 2)
        = 2 * ((r / 2) / Real.sqrt (1 - ‖(z n : ℂ)‖ ^ 2)) := by ring
      _ ≤ 2 * Real.sinh (ρ / 2) := mul_le_mul_of_nonneg_left hsinh_div zero_le_two
  have hρ_ge : Real.log (1 / (1 - ‖(z n : ℂ)‖ ^ 2)) + 2 * Real.log r ≤ ρ := by
    have hexp_ge : r / Real.sqrt (1 - ‖(z n : ℂ)‖ ^ 2) ≤ Real.exp (ρ / 2) :=
      hsinh_ge.trans (by rw [Real.sinh_eq]; linarith [Real.exp_pos (-(ρ / 2))])
    have hlog := Real.log_le_log (div_pos hr_pos (Real.sqrt_pos.mpr hz_def_pos)) hexp_ge
    rw [Real.log_exp, Real.log_div hr_pos.ne' (Real.sqrt_pos.mpr hz_def_pos).ne',
      Real.log_sqrt hz_def_pos.le] at hlog
    rw [one_div, Real.log_inv]; linarith
  have h2dist_le : 2 * TauCeti.hyperbolicDist (z n).val w.val ≤
      Real.log (1 / (1 - ‖(z n : ℂ)‖ ^ 2)) + Real.log (4 * (1 + ‖w.val‖) / (1 - ‖w.val‖)) := by
    have htri := TauCeti.hyperbolicDist_triangle (z n).property w.property (mem_ball_self one_pos)
    have hz0 : 2 * TauCeti.hyperbolicDist (z n).val 0 ≤
        Real.log (1 / (1 - ‖(z n : ℂ)‖ ^ 2)) + Real.log 4 := by
      rw [TauCeti.hyperbolicDist_zero_right_eq_half_log hz_norm,
        show 2 * (1 / 2 * Real.log ((1 + ‖(z n : ℂ)‖) / (1 - ‖(z n : ℂ)‖))) =
          Real.log ((1 + ‖(z n : ℂ)‖) / (1 - ‖(z n : ℂ)‖)) by ring]
      exact (Real.log_le_log (div_pos (by linarith [norm_nonneg (z n : ℂ)]) (by linarith))
        (by rw [mul_one_div, div_le_div_iff₀ (sub_pos.mpr hz_norm) hz_def_pos]; nlinarith
          [norm_nonneg (z n : ℂ)] : _ ≤ 4 * (1 / (1 - ‖(z n : ℂ)‖ ^ 2)))).trans_eq
        (by rw [Real.log_mul (by norm_num) (one_div_ne_zero hz_def_pos.ne'), add_comm])
    have hw0 : 2 * TauCeti.hyperbolicDist 0 w.val = Real.log ((1 + ‖w.val‖) / (1 - ‖w.val‖)) := by
      rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right_eq_half_log hw_norm]; ring
    linarith [show Real.log 4 + Real.log ((1 + ‖w.val‖) / (1 - ‖w.val‖)) =
        Real.log (4 * (1 + ‖w.val‖) / (1 - ‖w.val‖)) by
      rw [← Real.log_mul (by norm_num)
        (div_pos (by linarith [norm_nonneg w.val]) (by linarith)).ne']
      congr 1; ring]
  rw [abs_of_nonpos (sub_nonpos.mpr hρ_le)]; linarith

end OrdinaryPoints

/-! ### Section 4: Topological Obstruction for Homeomorphic Lifts at Ordinary Points -/

section TopologicalObstruction

private lemma finite_deck_orbit_closedBall {Ω : Set ℂ} {p : ℂ → ℂ}
    {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) (z₀ : ball (0 : ℂ) 1) {s : ℝ}
    (hs : s < 1) : {γ : deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω) |
      ((γ • z₀ : ball (0 : ℂ) 1) : ℂ) ∈ closedBall (0 : ℂ) s}.Finite := by
  have : PreconnectedSpace (ball (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) 1).isPreconnected
  let p₀ := hmaps.restrict p (ball (0 : ℂ) 1) Ω
  let F : deck p₀ → ℂ := fun γ ↦ ((γ • z₀ : ball (0 : ℂ) 1) : ℂ)
  have hF_inj : Function.Injective F := fun γ₁ γ₂ h ↦
    TauCeti.Deck.eq_of_smul_eq_smul hp_cov γ₁ γ₂ (Subtype.ext h)
  have hloc (w : ℂ) : ∃ U : Set ℂ,
      (w ∈ closedBall (0 : ℂ) s → IsOpen U ∧ w ∈ U) ∧ (U ∩ Set.range F).Subsingleton := by
    by_cases hw : w ∈ closedBall (0 : ℂ) s
    · obtain ⟨V, hVo, hwV, hVinj⟩ :=
        hp_cov.isLocalHomeomorph.isLocallyInjective ⟨w, closedBall_subset_ball hs hw⟩
      refine ⟨Subtype.val '' V, fun _ ↦ ⟨isOpen_ball.isOpenMap_subtypeVal V hVo,
        ⟨⟨w, closedBall_subset_ball hs hw⟩, hwV, rfl⟩⟩, ?_⟩
      rintro _ ⟨⟨a, haV, rfl⟩, ⟨γ₁, hγ₁⟩⟩ _ ⟨⟨b, hbV, rfl⟩, ⟨γ₂, hγ₂⟩⟩
      exact congrArg Subtype.val (hVinj haV hbV (Subtype.ext <| by
        rw [show a = γ₁ • z₀ from Subtype.ext hγ₁.symm, show b = γ₂ • z₀ from Subtype.ext hγ₂.symm]
        exact (congrArg Subtype.val (deck.proj_smul γ₁ z₀)).trans
          (congrArg Subtype.val (deck.proj_smul γ₂ z₀)).symm))
    · exact ⟨∅, fun h ↦ absurd h hw, by simp⟩
  choose U hUo hUsub using hloc
  obtain ⟨t, -, ht⟩ := (isCompact_closedBall (0 : ℂ) s).elim_nhds_subcover U
    fun w hw ↦ (hUo w hw).1.mem_nhds (hUo w hw).2
  have hrange_fin : (closedBall (0 : ℂ) s ∩ Set.range F).Finite :=
    (t.finite_toSet.biUnion fun w _ ↦ (hUsub w).finite).subset fun x ⟨hxK, hxF⟩ ↦ by
      obtain ⟨w, hwt, hxw⟩ := mem_iUnion₂.mp (ht hxK); exact mem_biUnion hwt ⟨hxw, hxF⟩
  exact (hrange_fin.preimage hF_inj.injOn).subset fun γ hγ ↦ ⟨hγ, ⟨γ, rfl⟩⟩

private lemma tendsto_norm_one_of_injective_deck {Ω : Set ℂ} {p : ℂ → ℂ}
    {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) (z₀ : ball (0 : ℂ) 1)
    {γ : ℕ → deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω)} (hγ_inj : Function.Injective γ) :
    Tendsto (fun k ↦ ‖((γ k • z₀ : ball (0 : ℂ) 1) : ℂ)‖) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hfin_k : {k : ℕ | ‖((γ k • z₀ : ball (0 : ℂ) 1) : ℂ)‖ ≤ 1 - ε / 2}.Finite :=
    ((finite_deck_orbit_closedBall hp_cov z₀ (s := 1 - ε / 2) (by linarith)).preimage
      hγ_inj.injOn).subset fun k hk ↦ by simpa [mem_closedBall_zero_iff] using hk
  obtain ⟨N, hN⟩ := hfin_k.bddAbove
  refine eventually_atTop.mpr ⟨N + 1, fun k hk ↦ ?_⟩
  have hgt : 1 - ε / 2 < ‖((γ k • z₀ : ball (0 : ℂ) 1) : ℂ)‖ :=
    not_le.mp fun hle ↦ absurd (hN hle) (not_le.mpr (by omega))
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [mem_ball_zero_iff.mp (γ k • z₀).property]

private lemma continuousAt_unitDiscMobius (u : Circle) (a : Complex.UnitDisc) {τ : ℂ}
    (hτ : ‖τ‖ = 1) :
    ContinuousAt (fun z ↦ (u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z))) τ :=
  ContinuousAt.mul continuousAt_const <| ContinuousAt.div (continuousAt_id.sub continuousAt_const)
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
    (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hτ.le a.norm_lt_one)

private lemma cayleyInv_mem_ball {w : ℂ} (hw : 0 < w.re) : (w - 1) / (w + 1) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_div, div_lt_one]
  · rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im]; linarith
  · rw [norm_pos_iff]; exact fun h ↦ by have hre := congrArg Complex.re h; simp at hre; linarith

private lemma circle_eq_of_unitDiscMobius_fixed {u : Circle} {a : Complex.UnitDisc} {τ : ℂ}
    (hτ_norm : ‖τ‖ = 1)
    (hfix : (u : ℂ) * ((τ - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * τ)) = τ) :
    let a' : ℂ := τ⁻¹ * (a : ℂ)
    1 - a' ≠ 0 ∧ (u : ℂ) = (1 - starRingEnd ℂ a') / (1 - a') := by
  intro a'
  have hτ_ne : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ_norm]; exact one_ne_zero)
  have ha'_norm : ‖a'‖ < 1 := by simpa [a', norm_mul, norm_inv, hτ_norm] using a.norm_lt_one
  have h1a'_ne : 1 - a' ≠ 0 := fun h ↦ by
    have : a' = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at ha'_norm; exact lt_irrefl 1 ha'_norm
  have hfix' : (u : ℂ) * (τ - (a : ℂ)) = τ * (1 - starRingEnd ℂ (a : ℂ) * τ) :=
    (div_eq_iff (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hτ_norm.le
      a.norm_lt_one)).mp (by simpa [mul_div_assoc'] using hfix)
  refine ⟨h1a'_ne, (eq_div_iff h1a'_ne).mpr ?_⟩
  have h1 : (u : ℂ) * (1 - a') = τ⁻¹ * ((u : ℂ) * (τ - (a : ℂ))) := by
    simp only [a']; field_simp [hτ_ne]
  have h2 : 1 - starRingEnd ℂ a' = τ⁻¹ * (τ * (1 - starRingEnd ℂ (a : ℂ) * τ)) := by
    have hconj : starRingEnd ℂ a' = τ * starRingEnd ℂ (a : ℂ) := by
      simp [a', map_mul, Complex.inv_eq_conj hτ_norm]
    rw [hconj, ← mul_assoc, inv_mul_cancel₀ hτ_ne, one_mul]; ring
  rw [h1, h2, hfix']

private lemma tendsto_rhp_affine_norm_atTop {lambda_ b : ℝ} (hlam : 1 ≤ lambda_)
    (hb : lambda_ = 1 → b ≠ 0) :
    let T : ℂ → ℂ := fun w ↦ (lambda_ : ℂ) * w + Complex.I * (b : ℂ)
    Tendsto (fun k ↦ ‖T^[k] 1‖) atTop atTop ∧ ∀ k : ℕ, 0 < (T^[k] 1).re := by
  intro T
  have hre (k : ℕ) : (T^[k] 1).re = lambda_ ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; simp [T, ih, pow_succ']
  refine ⟨?_, fun k ↦ (hre k) ▸ pow_pos (by linarith) k⟩
  rcases eq_or_lt_of_le hlam with rfl | hgt
  · have hval (k : ℕ) : T^[k] 1 = 1 + Complex.I * ((k : ℝ) * b : ℂ) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]; simp only [T, Complex.ofReal_one, one_mul,
          Nat.cast_add, Nat.cast_one, Complex.ofReal_add]; ring
    refine tendsto_atTop_mono (fun k ↦ ?_)
      (Tendsto.atTop_mul_const (abs_pos.mpr (hb rfl)) tendsto_natCast_atTop_atTop)
    rw [hval k]; exact (by simp [abs_mul, Nat.abs_cast] :
      |(1 + Complex.I * ((k : ℝ) * b : ℂ)).im| = (k : ℝ) * |b|) ▸ Complex.abs_im_le_norm _
  · exact tendsto_atTop_mono (fun k ↦ (hre k) ▸ Complex.re_le_norm _)
      (tendsto_pow_atTop_atTop_of_one_lt hgt)

private lemma rhp_affine_conj_eq {a' : ℂ} (ha' : ‖a'‖ < 1) {w : ℂ} (hw : 0 < w.re) :
    let u_c : ℂ := (1 - starRingEnd ℂ a') / (1 - a')
    let defect : ℝ := 1 - ‖a'‖ ^ 2
    let T : ℂ → ℂ := fun ζ ↦
      ((‖1 - a'‖ ^ 2 / defect : ℝ) : ℂ) * ζ + Complex.I * ((-(2 * a'.im) / defect : ℝ) : ℂ)
    let Cinv : ℂ → ℂ := fun ζ ↦ (ζ - 1) / (ζ + 1)
    u_c * ((Cinv w - a') / (1 - starRingEnd ℂ a' * Cinv w)) = Cinv (T w) := by
  intro u_c defect T Cinv
  have h1a'_ne : 1 - a' ≠ 0 := fun h ↦ by
    have : a' = 1 := (sub_eq_zero.mp h).symm; rw [this, norm_one] at ha'; exact lt_irrefl 1 ha'
  have hdefect_pos : 0 < defect := by dsimp only [defect]; nlinarith [norm_nonneg a']
  have hw1 : w + 1 ≠ 0 := fun h ↦ by have hre := congrArg Complex.re h; simp at hre; linarith
  have hTw1 : T w + 1 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    have hlam_pos := div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h1a'_ne)) hdefect_pos
    simp only [T, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.I_re, Complex.I_im, mul_zero, sub_self, add_zero,
      Complex.one_re, Complex.zero_re] at hre; nlinarith
  have hdenM := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_ball_zero_iff.mp (cayleyInv_mem_ball hw)).le ha'
  have hnormSq_1a' : ((‖1 - a'‖ ^ 2 : ℝ) : ℂ) = (1 - a') * (1 - starRingEnd ℂ a') := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sub, map_one]; ring
  have hdefect_c : (defect : ℂ) = 1 - a' * starRingEnd ℂ a' := by
    simp only [defect, Complex.ofReal_sub, Complex.ofReal_one, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self]; ring
  have hb_c : Complex.I * ((-(2 * a'.im) / defect : ℝ) : ℂ) =
      (starRingEnd ℂ a' - a') / (defect : ℂ) := by
    have h2im : (2 * a'.im : ℂ) * Complex.I = a' - starRingEnd ℂ a' := by
      apply Complex.ext <;> simp [two_mul]
    rw [show Complex.I * ((-(2 * a'.im) / defect : ℝ) : ℂ) =
        -((2 * a'.im : ℂ) * Complex.I) / (defect : ℂ) by
      simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring, h2im]; ring
  have hdef_c0 : (defect : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdefect_pos.ne'
  have hL : u_c * ((Cinv w - a') / (1 - starRingEnd ℂ a' * Cinv w)) =
      ((1 - starRingEnd ℂ a') * ((w - 1) - a' * (w + 1))) /
        ((1 - a') * ((w + 1) - starRingEnd ℂ a' * (w - 1))) := by
    rw [show Cinv w - a' = ((w - 1) - a' * (w + 1)) / (w + 1) by
        dsimp only [Cinv]; rw [div_sub' hw1]; ring,
      show 1 - starRingEnd ℂ a' * Cinv w = ((w + 1) - starRingEnd ℂ a' * (w - 1)) / (w + 1) by
        dsimp only [Cinv]; rw [mul_div_assoc', one_sub_div hw1], div_div_div_cancel_right₀ hw1]
    dsimp only [u_c]; rw [div_mul_div_comm]
  have hT_c : T w = (((1 - a') * (1 - starRingEnd ℂ a')) * w +
      (starRingEnd ℂ a' - a')) / (defect : ℂ) := by
    dsimp only [T]; rw [Complex.ofReal_div, hnormSq_1a', hb_c, div_mul_eq_mul_div, ← add_div]
  have hR : Cinv (T w) =
      (((1 - a') * (1 - starRingEnd ℂ a')) * w + (starRingEnd ℂ a' - a') - (defect : ℂ)) /
      (((1 - a') * (1 - starRingEnd ℂ a')) * w + (starRingEnd ℂ a' - a') + (defect : ℂ)) := by
    dsimp only [Cinv]
    rw [hT_c, div_sub_one hdef_c0, div_add_one hdef_c0, div_div_div_cancel_right₀ hdef_c0]
  have hden_M' : (w + 1) - starRingEnd ℂ a' * (w - 1) ≠ 0 := fun h0 ↦
    hdenM (by rw [mul_div_assoc', one_sub_div hw1, h0, zero_div])
  rw [hL, hR, div_eq_div_iff (mul_ne_zero h1a'_ne hden_M')
    (fun h0 ↦ hTw1 (by rw [hT_c, div_add_one hdef_c0, h0, zero_div])), hdefect_c]; ring

private lemma tendsto_cayley_inv_atTop {τ : ℂ} {f : ℕ → ℂ}
    (hf : Tendsto (fun k ↦ ‖f k‖) atTop atTop) :
    Tendsto (fun k ↦ τ * ((f k - 1) / (f k + 1))) atTop (𝓝 τ) := by
  have hnorm : Tendsto (fun k ↦ ‖f k + 1‖) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) (hf.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    have htri := norm_sub_le (f k + 1) 1
    rw [show (f k + 1) - 1 = f k by ring, (norm_one : ‖(1 : ℂ)‖ = 1)] at htri; linarith
  have hdiv : Tendsto (fun k ↦ (2 : ℂ) / (f k + 1)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simp_rw [norm_div, Complex.norm_ofNat]; exact tendsto_const_nhds.div_atTop hnorm)
  have hev : ∀ᶠ k in atTop, (f k - 1) / (f k + 1) = 1 - 2 / (f k + 1) := by
    filter_upwards [hnorm.eventually_gt_atTop 0] with k hk
    have hf1 : f k + 1 ≠ 0 := norm_ne_zero_iff.mp hk.ne'; field_simp [hf1]; ring
  have hsub : Tendsto (fun k ↦ 1 - (2 : ℂ) / (f k + 1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℂ))).sub hdiv; rwa [sub_zero] at h
  have hmul := (tendsto_const_nhds (x := τ)).mul (Tendsto.congr' (EventuallyEq.symm hev) hsub)
  rwa [mul_one] at hmul

private lemma mem_deckLimitSet_of_fixed_boundary_ge_one {Ω : Set ℂ} {p : ℂ → ℂ}
    {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω} {δ : deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω)}
    (hδ : δ ≠ 1) {τ : ℂ} (hτ_sphere : τ ∈ sphere (0 : ℂ) 1) {u : Circle} {a : Complex.UnitDisc}
    (hδ_eq : ∀ z : ball (0 : ℂ) 1, ((δ • z : ball (0 : ℂ) 1) : ℂ) =
      (u : ℂ) * ((z.val - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z.val)))
    (hfix : (u : ℂ) * ((τ - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * τ)) = τ)
    (hlam_ge : 1 ≤ ‖1 - τ⁻¹ * (a : ℂ)‖ ^ 2 / (1 - ‖τ⁻¹ * (a : ℂ)‖ ^ 2)) :
    τ ∈ deckLimitSet (hmaps.restrict p (ball (0 : ℂ) 1) Ω) ⟨0, mem_ball_self one_pos⟩ := by
  have hτ_norm : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hτ_sphere
  have hτ_ne : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ_norm]; exact one_ne_zero)
  let a' : ℂ := τ⁻¹ * (a : ℂ)
  have ha'_norm : ‖a'‖ < 1 := by simpa [a', norm_mul, norm_inv, hτ_norm] using a.norm_lt_one
  have ha'_conj : starRingEnd ℂ a' = τ * starRingEnd ℂ (a : ℂ) := by
    simp [a', map_mul, Complex.inv_eq_conj hτ_norm]
  obtain ⟨h1a'_ne, hu_eq⟩ := circle_eq_of_unitDiscMobius_fixed hτ_norm hfix
  have ha'_ne0 : a' ≠ 0 := fun ha'0 ↦ by
    have ha0 : (a : ℂ) = 0 := (mul_inv_cancel_left₀ hτ_ne _).symm.trans
      (by change τ * a' = 0; rw [ha'0, mul_zero])
    have hu1 : (u : ℂ) = 1 := by
      have hfix0 := hfix; rw [ha0, map_zero, zero_mul, sub_zero, sub_zero, div_one] at hfix0
      exact mul_right_cancel₀ hτ_ne (hfix0.trans (one_mul τ).symm)
    refine hδ (Subtype.ext (Homeomorph.ext fun z ↦ Subtype.ext ?_))
    change ((δ • z : ball (0 : ℂ) 1) : ℂ) = z.val; rw [hδ_eq z, ha0, hu1]; simp
  let defect : ℝ := 1 - ‖a'‖ ^ 2
  have hdefect_pos : 0 < defect := by dsimp only [defect]; nlinarith [norm_nonneg a']
  let lambda_ : ℝ := ‖1 - a'‖ ^ 2 / defect
  have hlam_pos := div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h1a'_ne)) hdefect_pos
  let b : ℝ := -(2 * a'.im) / defect
  let T : ℂ → ℂ := fun w ↦ (lambda_ : ℂ) * w + Complex.I * (b : ℂ)
  let Cinv : ℂ → ℂ := fun w ↦ (w - 1) / (w + 1)
  have hnot_triv : lambda_ = 1 → b ≠ 0 := fun hlam1 hb0 ↦ by
    have him0 : a'.im = 0 := by
      simp only [b, div_eq_zero_iff, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
        hdefect_pos.ne', or_false] at hb0; exact hb0
    have ha'_real : a' = (a'.re : ℂ) := Complex.ext rfl (by simp [him0])
    dsimp only [lambda_] at hlam1; rw [div_eq_one_iff_eq hdefect_pos.ne'] at hlam1
    have h1 : ‖1 - a'‖ ^ 2 = (1 - a'.re) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [him0]; ring
    have h2 : defect = 1 - a'.re ^ 2 := by
      simp [defect, show ‖a'‖ ^ 2 = a'.re ^ 2 by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [him0]; ring]
    rcases mul_eq_zero.mp (by linarith : a'.re * (a'.re - 1) = 0) with h | h
    · exact ha'_ne0 (by rw [ha'_real, h, Complex.ofReal_zero])
    · linarith [show ‖a'‖ = 1 by rw [ha'_real, sub_eq_zero.mp h, Complex.ofReal_one, norm_one]]
  let e₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self one_pos⟩
  have hiter_fwd (k : ℕ) : 0 < (T^[k] 1).re ∧
      (((δ ^ k : deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) • e₀ : ball (0 : ℂ) 1) : ℂ) =
        τ * Cinv (T^[k] 1) := by
    induction k with
    | zero => simp [e₀, Cinv]
    | succ k ih =>
      refine ⟨by
        rw [Function.iterate_succ_apply']
        simp only [T, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.I_re, Complex.I_im, mul_zero, sub_self, add_zero]
        exact mul_pos hlam_pos ih.1, ?_⟩
      have hCinv_mem : Cinv (T^[k] 1) ∈ ball (0 : ℂ) 1 := cayleyInv_mem_ball ih.1
      have hmem_rot : τ * Cinv (T^[k] 1) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, hτ_norm, one_mul]; exact mem_ball_zero_iff.mp hCinv_mem
      rw [pow_succ', mul_smul, Function.iterate_succ_apply',
        show (δ ^ k • e₀ : ball (0 : ℂ) 1) = ⟨τ * Cinv (T^[k] 1), hmem_rot⟩ from Subtype.ext ih.2,
        hδ_eq]
      have hden1 := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.mp hmem_rot).le a.norm_lt_one
      have hden2 := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.mp hCinv_mem).le ha'_norm
      rw [show (u : ℂ) * ((τ * Cinv (T^[k] 1) - (a : ℂ)) /
          (1 - starRingEnd ℂ (a : ℂ) * (τ * Cinv (T^[k] 1)))) =
          τ * ((u : ℂ) * ((Cinv (T^[k] 1) - a') / (1 - starRingEnd ℂ a' * Cinv (T^[k] 1)))) by
        simp only [a', ha'_conj]; field_simp [hτ_ne, hden1, hden2], hu_eq,
        rhp_affine_conj_eq ha'_norm ih.1]
  obtain ⟨hnorm, -⟩ := tendsto_rhp_affine_norm_atTop hlam_ge hnot_triv
  exact ⟨hτ_sphere, mem_closure_of_tendsto ((tendsto_cayley_inv_atTop (τ := τ) hnorm).congr
    fun k ↦ (hiter_fwd k).2.symm) (Eventually.of_forall fun k ↦ ⟨δ ^ k, mem_univ _, rfl⟩)⟩

private lemma mem_deckLimitSet_of_fixed_boundary_deck {Ω : Set ℂ} {p : ℂ → ℂ}
    {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω} (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    {δ : deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω)} (hδ : δ ≠ 1) {τ : ℂ}
    (hτ_sphere : τ ∈ sphere (0 : ℂ) 1) {u : Circle} {a : Complex.UnitDisc}
    (hδ_eq : ∀ z : ball (0 : ℂ) 1, ((δ • z : ball (0 : ℂ) 1) : ℂ) =
      (u : ℂ) * ((z.val - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z.val)))
    (hfix : (u : ℂ) * ((τ - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * τ)) = τ) :
    τ ∈ deckLimitSet (hmaps.restrict p (ball (0 : ℂ) 1) Ω) ⟨0, mem_ball_self one_pos⟩ := by
  have hτ_norm : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hτ_sphere
  let a' : ℂ := τ⁻¹ * (a : ℂ)
  have ha'_norm : ‖a'‖ < 1 := by simpa [a', norm_mul, norm_inv, hτ_norm] using a.norm_lt_one
  have hdefect_pos : 0 < 1 - ‖a'‖ ^ 2 := by nlinarith [norm_nonneg a']
  rcases le_or_gt 1 (‖1 - a'‖ ^ 2 / (1 - ‖a'‖ ^ 2)) with hge1 | hlt1
  · exact mem_deckLimitSet_of_fixed_boundary_ge_one hδ hτ_sphere hδ_eq hfix hge1
  · obtain ⟨u₁, a₁, ha₁, hδ₁_eq⟩ :=
      exists_unitDiscStandardAutomorphism_deck_smul hp_diff hp_cov δ⁻¹
    let M : ℂ → ℂ := fun z ↦ (u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z))
    let M₁ : ℂ → ℂ := fun z ↦ (u₁ : ℂ) * ((z - (a₁ : ℂ)) / (1 - starRingEnd ℂ (a₁ : ℂ) * z))
    let seq : ℕ → ℂ := fun k ↦ ((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ) * τ
    have hseq_mem (k : ℕ) : seq k ∈ ball (0 : ℂ) 1 := by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk_lt : (1 : ℝ) / ((k : ℝ) + 2) < 1 := (div_lt_one hk_pos).mpr (by linarith)
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        hτ_norm, mul_one]; linarith [div_pos one_pos hk_pos]
    have hseq_lim : Tendsto seq atTop (𝓝 τ) := by
      have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hreal : Tendsto (fun k : ℕ ↦ ((1 - 1 / ((k : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 1).comp
          (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv)
      simpa [seq] using hreal.mul (tendsto_const_nhds (x := τ))
    have hfix₁ : M₁ τ = τ := by
      have hM₁M_eq (k : ℕ) : (M₁ ∘ M) (seq k) = seq k := by
        let zk : ball (0 : ℂ) 1 := ⟨seq k, hseq_mem k⟩
        change M₁ (M zk.val) = zk.val; dsimp only [M, M₁]
        rw [← hδ_eq zk, ← hδ₁_eq (δ • zk)]; exact congrArg Subtype.val (inv_smul_smul δ zk)
      have hM₁_cont : ContinuousAt M₁ (M τ) := by
        rw [show M τ = τ from hfix]; exact continuousAt_unitDiscMobius u₁ a₁ hτ_norm
      have h1 := (hM₁_cont.comp (continuousAt_unitDiscMobius u a hτ_norm)).tendsto.comp hseq_lim
      simpa [M, hfix] using tendsto_nhds_unique h1 (hseq_lim.congr fun k ↦ (hM₁M_eq k).symm)
    have ha₁'_eq : τ⁻¹ * (a₁ : ℂ) = -(u : ℂ) * a' := by
      have h0 := hδ_eq ⟨0, mem_ball_self one_pos⟩
      simp only [zero_sub, mul_zero, sub_zero, div_one] at h0
      simp only [a']; rw [ha₁, inv_inv, h0]; ring
    obtain ⟨h1a'_ne, hu_eq⟩ := circle_eq_of_unitDiscMobius_fixed hτ_norm hfix
    change 1 - a' ≠ 0 at h1a'_ne; change (u : ℂ) = (1 - starRingEnd ℂ a') / (1 - a') at hu_eq
    have h1a₁'_eq : 1 - τ⁻¹ * (a₁ : ℂ) = ((1 - ‖a'‖ ^ 2 : ℝ) : ℂ) / (1 - a') := by
      have hdefect_c : ((1 - ‖a'‖ ^ 2 : ℝ) : ℂ) = 1 - a' * starRingEnd ℂ a' := by
        simp only [Complex.ofReal_sub, Complex.ofReal_one, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_conj_mul_self]; ring
      rw [ha₁'_eq, hu_eq, hdefect_c]; field_simp [h1a'_ne]; ring
    have ha₁'_norm : ‖τ⁻¹ * (a₁ : ℂ)‖ = ‖a'‖ := by
      rw [ha₁'_eq, norm_mul, norm_neg, Circle.norm_coe, one_mul]
    have hlam₁_eq : ‖1 - τ⁻¹ * (a₁ : ℂ)‖ ^ 2 / (1 - ‖τ⁻¹ * (a₁ : ℂ)‖ ^ 2) =
        (‖1 - a'‖ ^ 2 / (1 - ‖a'‖ ^ 2))⁻¹ := by
      rw [ha₁'_norm, show ‖1 - τ⁻¹ * (a₁ : ℂ)‖ = (1 - ‖a'‖ ^ 2) / ‖1 - a'‖ by
        rw [h1a₁'_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hdefect_pos.le],
        div_pow, inv_div]
      field_simp [hdefect_pos.ne', (norm_ne_zero_iff.mpr h1a'_ne)]
    exact mem_deckLimitSet_of_fixed_boundary_ge_one (inv_ne_one.mpr hδ) hτ_sphere hδ₁_eq hfix₁
      (hlam₁_eq.symm ▸ (one_le_inv₀ (div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h1a'_ne))
        hdefect_pos)).mpr hlt1.le)

private lemma not_infinite_range_deck_smul_eq {Ω : Set ℂ} {p : ℂ → ℂ}
    {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω} (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω)) {τ : ℂ}
    (hτ_sphere : τ ∈ sphere (0 : ℂ) 1) {x y : ℕ → ball (0 : ℂ) 1}
    {γ_seq : ℕ → deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω)}
    (hγ_smul : ∀ n : ℕ, γ_seq n • x n = y n) (hx_lim : Tendsto (fun n ↦ (x n : ℂ)) atTop (𝓝 τ))
    (hy_lim : Tendsto (fun n ↦ (y n : ℂ)) atTop (𝓝 τ)) (hinf : ¬ (Set.range γ_seq).Finite) :
    τ ∈ deckLimitSet (hmaps.restrict p (ball (0 : ℂ) 1) Ω) ⟨0, mem_ball_self one_pos⟩ := by
  by_contra hτ_notMem
  let e₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self one_pos⟩
  obtain ⟨r, ⟨hr_pos, -⟩, hr_sep⟩ :=
    exists_ball_disjoint_deck_orbit_of_notMem_deckLimitSet hp_diff hp_cov hτ_sphere hτ_notMem e₀
  let S : Set ℕ := {n : ℕ | ∀ m < n, γ_seq m ≠ γ_seq n}
  have hS_range : γ_seq '' S = Set.range γ_seq := by
    ext δ; refine ⟨fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩, fun ⟨n, hn⟩ ↦ ?_⟩
    classical
    have hex : ∃ m : ℕ, γ_seq m = δ := ⟨n, hn⟩
    exact ⟨Nat.find hex, fun k hkm hkeq ↦ Nat.find_min hex hkm (hkeq.trans (Nat.find_spec hex)),
      Nat.find_spec hex⟩
  have hS_inf : S.Infinite := fun hS_fin ↦ hinf (hS_range ▸ hS_fin.image γ_seq)
  let φ : ℕ → ℕ := Nat.nth (· ∈ S)
  have hφ_strict : StrictMono φ := Nat.nth_strictMono hS_inf
  have hφ_inj : Function.Injective (fun k ↦ γ_seq (φ k)) := fun k₁ k₂ heq ↦ by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd heq ((Nat.nth_mem_of_infinite hS_inf k₂) (φ k₁) (hφ_strict hlt))
    · rfl
    · exact absurd heq.symm ((Nat.nth_mem_of_infinite hS_inf k₁) (φ k₂) (hφ_strict hgt))
  have hnorm_lim := tendsto_norm_one_of_injective_deck hp_cov e₀ hφ_inj
  have hx_sub := hx_lim.comp hφ_strict.tendsto_atTop
  have hy_sub := hy_lim.comp hφ_strict.tendsto_atTop
  have hdiff_tend : Tendsto (fun k ↦
      ‖(y (φ k) : ℂ) - ((γ_seq (φ k) • e₀ : ball (0 : ℂ) 1) : ℂ)‖) atTop (𝓝 0) := by
    have ha_norm_lim : Tendsto (fun k ↦
        1 - ‖(((γ_seq (φ k))⁻¹ • e₀ : ball (0 : ℂ) 1) : ℂ)‖ ^ 2) atTop (𝓝 0) := by
      have h_eq (k : ℕ) : ‖(((γ_seq (φ k))⁻¹ • e₀ : ball (0 : ℂ) 1) : ℂ)‖ =
          ‖((γ_seq (φ k) • e₀ : ball (0 : ℂ) 1) : ℂ)‖ := by
        obtain ⟨u_k, a_k, ha_k, hform_k⟩ :=
          exists_unitDiscStandardAutomorphism_deck_smul hp_diff hp_cov (γ_seq (φ k))
        have h0 := hform_k e₀; simp only [e₀, zero_sub, mul_zero, sub_zero, div_one] at h0
        rw [← ha_k, h0, norm_mul, Circle.norm_coe, one_mul, norm_neg]
      simp_rw [h_eq]; rw [show (0 : ℝ) = 1 - 1 ^ 2 by norm_num]
      exact tendsto_const_nhds.sub (hnorm_lim.pow 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((zero_div (r / 2)) ▸ ha_norm_lim.div_const (r / 2))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr
      hx_sub)).eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < r / 2))] with k hk
    obtain ⟨u_k, a_k, ha_k, hform_k⟩ :=
      exists_unitDiscStandardAutomorphism_deck_smul hp_diff hp_cov (γ_seq (φ k))
    have hyk : (y (φ k) : ℂ) = ((γ_seq (φ k) • x (φ k) : ball (0 : ℂ) 1) : ℂ) :=
      (congrArg Subtype.val (hγ_smul (φ k))).symm
    have hγ0 : ((γ_seq (φ k) • e₀ : ball (0 : ℂ) 1) : ℂ) = -(u_k : ℂ) * (a_k : ℂ) := by
      have h0 := hform_k e₀; simp only [e₀, zero_sub, mul_zero, sub_zero, div_one] at h0
      rw [h0]; ring
    have hden_xk := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp (x (φ k)).property).le a_k.norm_lt_one
    have hdiff_id : (y (φ k) : ℂ) - ((γ_seq (φ k) • e₀ : ball (0 : ℂ) 1) : ℂ) =
        (u_k : ℂ) * ((1 - ‖(a_k : ℂ)‖ ^ 2 : ℝ) * (x (φ k) : ℂ)) /
          (1 - starRingEnd ℂ (a_k : ℂ) * (x (φ k) : ℂ)) := by
      have hconj_a : starRingEnd ℂ (a_k : ℂ) * (a_k : ℂ) = (‖(a_k : ℂ)‖ ^ 2 : ℝ) := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      have hadd : ((x (φ k) : ℂ) - (a_k : ℂ)) /
          (1 - starRingEnd ℂ (a_k : ℂ) * (x (φ k) : ℂ)) + (a_k : ℂ) =
          ((1 - ‖(a_k : ℂ)‖ ^ 2 : ℝ) * (x (φ k) : ℂ)) /
            (1 - starRingEnd ℂ (a_k : ℂ) * (x (φ k) : ℂ)) := by
        rw [eq_div_iff hden_xk, add_mul, div_mul_cancel₀ _ hden_xk, Complex.ofReal_sub,
          Complex.ofReal_one, ← hconj_a]; ring
      rw [hyk, hform_k (x (φ k)), hγ0, show (u_k : ℂ) * (((x (φ k) : ℂ) - (a_k : ℂ)) /
          (1 - starRingEnd ℂ (a_k : ℂ) * (x (φ k) : ℂ))) - -(u_k : ℂ) * (a_k : ℂ) =
          (u_k : ℂ) * (((x (φ k) : ℂ) - (a_k : ℂ)) /
            (1 - starRingEnd ℂ (a_k : ℂ) * (x (φ k) : ℂ)) + (a_k : ℂ)) by ring, hadd,
          mul_div_assoc']
    have hτ_norm : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hτ_sphere
    have hden_ge : r / 2 ≤ ‖1 - starRingEnd ℂ (a_k : ℂ) * (x (φ k) : ℂ)‖ := by
      have hden_τ : ‖1 - starRingEnd ℂ (a_k : ℂ) * τ‖ = ‖τ - (a_k : ℂ)‖ := by
        have hconj_τ : starRingEnd ℂ τ * τ = 1 := by rw [Complex.conj_mul', hτ_norm]; norm_num
        rw [show 1 - starRingEnd ℂ (a_k : ℂ) * τ = starRingEnd ℂ (τ - (a_k : ℂ)) * τ by
          rw [map_sub, sub_mul, hconj_τ], norm_mul, Complex.norm_conj, hτ_norm, mul_one]
      have h1 : ‖1 - starRingEnd ℂ (a_k : ℂ) * τ‖ ≤ ‖1 - starRingEnd ℂ (a_k : ℂ) * (x (φ k) : ℂ)‖ +
          ‖starRingEnd ℂ (a_k : ℂ) * ((x (φ k) : ℂ) - τ)‖ := by
        rw [show (1 - starRingEnd ℂ (a_k : ℂ) * τ) = (1 - starRingEnd ℂ (a_k : ℂ) * (x (φ k) : ℂ)) +
          starRingEnd ℂ (a_k : ℂ) * ((x (φ k) : ℂ) - τ) by ring]; exact norm_add_le _ _
      have h2 : ‖starRingEnd ℂ (a_k : ℂ) * ((x (φ k) : ℂ) - τ)‖ ≤ r / 2 := by
        rw [norm_mul, Complex.norm_conj]
        exact (mul_le_of_le_one_left (norm_nonneg _) a_k.norm_lt_one.le).trans hk
      have ha_sep : r ≤ ‖(a_k : ℂ) - τ‖ := ha_k ▸ hr_sep (γ_seq (φ k))⁻¹
      rw [hden_τ, norm_sub_rev] at h1; linarith
    rw [hdiff_id, norm_div, ← ha_k]
    refine div_le_div₀ (by nlinarith [norm_nonneg (a_k : ℂ), a_k.norm_lt_one]) ?_
      (by positivity) hden_ge
    rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith [norm_nonneg (a_k : ℂ), a_k.norm_lt_one])]
    exact mul_le_of_le_one_right (by nlinarith [norm_nonneg (a_k : ℂ), a_k.norm_lt_one])
      (mem_ball_zero_iff.mp (x (φ k)).property).le
  have hγ0_lim : Tendsto (fun k ↦ ((γ_seq (φ k) • e₀ : ball (0 : ℂ) 1) : ℂ) - τ) atTop (𝓝 0) := by
    have hsum := (tendsto_zero_iff_norm_tendsto_zero.mpr (hdiff_tend.congr fun _ ↦
      norm_sub_rev _ _)).add (tendsto_sub_nhds_zero_iff.mpr hy_sub)
    rw [add_zero] at hsum; exact hsum.congr fun k ↦ by dsimp only [Function.comp_apply]; ring
  obtain ⟨k, hk⟩ := ((tendsto_zero_iff_norm_tendsto_zero.mp hγ0_lim).eventually
    (gt_mem_nhds hr_pos)).exists
  exact absurd (hr_sep (γ_seq (φ k))) (not_le.mpr hk)

/-- **Topological obstruction at ordinary points**: if `p : ball (0 : ℂ) 1 → Ω` is a holomorphic
covering map with nontrivial deck group (`∃ γ : deck p₀, γ ≠ 1`), then no injective self-map
`Ftilde` of `ball (0 : ℂ) 1` semiconjugating `p` to a map `F` can send every forward orbit in
`ball (0 : ℂ) 1` to an ordinary boundary point `τ ∈ sphere (0 : ℂ) 1 \ deckLimitSet p₀ z₀`. -/
theorem no_homeomorph_lift_tendsto_notMem_deckLimitSet
    {Ω : Set ℂ} {p : ℂ → ℂ} {hmaps : MapsTo p (ball (0 : ℂ) 1) Ω}
    (hp_diff : DifferentiableOn ℂ p (ball (0 : ℂ) 1))
    (hp_cov : IsCoveringMap (hmaps.restrict p (ball (0 : ℂ) 1) Ω))
    (hdeck : ∃ γ : deck (hmaps.restrict p (ball (0 : ℂ) 1) Ω), γ ≠ 1) {Ftilde F : ℂ → ℂ}
    (hFtilde_inj : InjOn Ftilde (ball (0 : ℂ) 1))
    (hFtilde_maps : MapsTo Ftilde (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hsemiconj : ∀ z ∈ ball (0 : ℂ) 1, p (Ftilde z) = F (p z)) {τ : ℂ}
    (hτ_sphere : τ ∈ sphere (0 : ℂ) 1)
    (htend : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ Ftilde^[n] z) atTop (𝓝 τ))
    (z₀ : ball (0 : ℂ) 1) : τ ∈ deckLimitSet (hmaps.restrict p (ball (0 : ℂ) 1) Ω) z₀ := by
  have : PreconnectedSpace (ball (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) 1).isPreconnected
  let p₀ := hmaps.restrict p (ball (0 : ℂ) 1) Ω
  let e₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self one_pos⟩
  rw [deckLimitSet_eq hp_diff hp_cov z₀ e₀]
  obtain ⟨γ₀, hγ₀_ne⟩ := hdeck
  have hγ₀_smul_ne : ((γ₀ • e₀ : ball (0 : ℂ) 1) : ℂ) ≠ 0 := fun h0 ↦
    hγ₀_ne (TauCeti.Deck.eq_of_smul_eq_smul hp_cov γ₀ 1 (Subtype.ext h0))
  have hiter (n : ℕ) : (∀ z ∈ ball (0 : ℂ) 1, Ftilde^[n] z ∈ ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, p (Ftilde^[n] z) = F^[n] (p z)) ∧
        InjOn (Ftilde^[n]) (ball (0 : ℂ) 1) := by
    induction n with
    | zero => exact ⟨fun _ hz ↦ hz, fun _ _ ↦ rfl, injOn_id _⟩
    | succ n ih =>
      refine ⟨fun z hz ↦ (Function.iterate_succ_apply' Ftilde n z).symm ▸
        hFtilde_maps (ih.1 z hz), fun z hz ↦ ?_, fun u hu v hv heq ↦ ?_⟩
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          hsemiconj _ (ih.1 z hz), ih.2.1 z hz]
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
        exact ih.2.2 hu hv (hFtilde_inj (ih.1 u hu) (ih.1 v hv) heq)
  let x : ℕ → ball (0 : ℂ) 1 := fun n ↦ ⟨Ftilde^[n] 0, (hiter n).1 0 e₀.property⟩
  let y : ℕ → ball (0 : ℂ) 1 :=
    fun n ↦ ⟨Ftilde^[n] ((γ₀ • e₀ : ball (0 : ℂ) 1) : ℂ), (hiter n).1 _ (γ₀ • e₀).property⟩
  have hγ_exists (n : ℕ) : ∃ γ : deck p₀, γ ≠ 1 ∧ γ • x n = y n := by
    have hpγ : p ((γ₀ • e₀ : ball (0 : ℂ) 1) : ℂ) = p 0 :=
      congrArg Subtype.val (deck.proj_smul γ₀ e₀)
    have hpxy : p (x n).val = p (y n).val := by
      dsimp only [x, y]; rw [(hiter n).2.1 0 e₀.property, (hiter n).2.1 _ (γ₀ • e₀).property, hpγ]
    obtain ⟨γ, hγ⟩ := exists_deck_smul_eq_of_eq hp_diff hp_cov hpxy
    refine ⟨γ, fun h1 ↦ ?_, hγ⟩; rw [h1, one_smul] at hγ
    exact hγ₀_smul_ne ((hiter n).2.2 e₀.property (γ₀ • e₀).property (congrArg Subtype.val hγ)).symm
  choose γ_seq hγ_ne hγ_smul using hγ_exists
  by_cases hfin : (Set.range γ_seq).Finite
  · have : Finite (Set.range γ_seq) := hfin.to_subtype
    obtain ⟨⟨δ, n₀, rfl⟩, hinf⟩ :=
      Finite.exists_infinite_fiber (fun n ↦ (⟨γ_seq n, n, rfl⟩ : Set.range γ_seq))
    have hS_inf : (γ_seq ⁻¹' {γ_seq n₀}).Infinite := fun hfin_s ↦ @_root_.not_finite _ hinf
      (hfin_s.subset (fun _ hn ↦ congrArg Subtype.val hn :
        (fun n ↦ (⟨γ_seq n, n, rfl⟩ : Set.range γ_seq)) ⁻¹' {⟨γ_seq n₀, n₀, rfl⟩} ⊆ _)).to_subtype
    let φ : ℕ → ℕ := Nat.nth (· ∈ γ_seq ⁻¹' {γ_seq n₀})
    obtain ⟨u, a, -, hδ_eq⟩ :=
      exists_unitDiscStandardAutomorphism_deck_smul hp_diff hp_cov (γ_seq n₀)
    let M : ℂ → ℂ := fun z ↦ (u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z))
    have hMx_lim : Tendsto (fun k ↦ M (x (φ k) : ℂ)) atTop (𝓝 (M τ)) :=
      (continuousAt_unitDiscMobius u a (mem_sphere_zero_iff_norm.mp hτ_sphere)).tendsto.comp
        ((htend 0 e₀.property).comp (Nat.nth_strictMono hS_inf).tendsto_atTop)
    have hMx_eq : (fun k ↦ M (x (φ k) : ℂ)) = (fun k ↦ (y (φ k) : ℂ)) := by
      ext k; have hk := congrArg Subtype.val (hγ_smul (φ k))
      have hφ_mem : γ_seq (φ k) = γ_seq n₀ := Nat.nth_mem_of_infinite hS_inf k
      rw [hφ_mem, hδ_eq (x (φ k))] at hk; exact hk
    rw [hMx_eq] at hMx_lim
    exact mem_deckLimitSet_of_fixed_boundary_deck hp_diff hp_cov (hγ_ne n₀) hτ_sphere hδ_eq
      (tendsto_nhds_unique hMx_lim ((htend _ (γ₀ • e₀).property).comp
        (Nat.nth_strictMono hS_inf).tendsto_atTop))
  · exact not_infinite_range_deck_smul_eq hp_diff hp_cov hτ_sphere hγ_smul (htend 0 e₀.property)
      (htend _ (γ₀ • e₀).property) hfin

end TopologicalObstruction

end Complex
