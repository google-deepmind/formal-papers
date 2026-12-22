/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachLattice.Operators.RegularOperators
public import PaperLib.Analysis.Normed.BanachLattice.BandProjection
public import PaperLib.Analysis.Normed.BanachLattice.DisjointSequence
public import PaperLib.Analysis.Normed.BanachLattice.OrderedDual
public import TauCeti.Analysis.Normed.Module.TensorProduct.Completion

/-!
# Dedekind Completeness of Ordered Duals, Regular-Operator Duality, and Freudenthal Approximation

This module establishes three results in Banach-lattice duality and spectral approximation:

1. Dedekind completeness (`OrderedDual.Dedekind.instConditionallyCompleteLattice`) of
   `OrderedDual Z` for any normed Riesz space `Z`.
2. Isometric equivalence `BanachLattice.dualEquivRegularOp` identifying
   `StrongDual ℝ (TauCeti.CompletedProjectiveTensor ℝ X Y)` with `RegularOp X (OrderedDual Y)`
   when `X` is a real Banach lattice and `Y` carries an abstract `L`-norm (`HasALNorm Y`), where
   every bounded linear operator `X →L[ℝ] OrderedDual Y` is regular with `‖T‖_r = ‖T‖_op`.
3. Freudenthal spectral cuts for `principalBandProj` and simultaneous disjoint approximation
   (`BanachLattice.exists_fin_disjoint_approx_of_nonneg`) under order-continuous norm.

## Main declarations

- `OrderedDual.exists_isLUB_of_bddAbove`, `OrderedDual.exists_isGLB_of_bddBelow`,
  `OrderedDual.Dedekind.instConditionallyCompleteLattice`
- `BanachLattice.dualToOperatorCLM`, `BanachLattice.dualToOperatorCLM_apply`,
  `BanachLattice.dualToOperatorCLM_apply_apply`, `BanachLattice.isRegularOp_of_hasALNorm`,
  `BanachLattice.norm_regularOp_eq_opNorm_of_hasALNorm`, `BanachLattice.dualEquivRegularOp`,
  `BanachLattice.dualEquivRegularOp_apply_apply_apply`,
  `BanachLattice.dualEquivRegularOp_symm_apply`, `BanachLattice.dualEquivRegularOp_nonneg_iff`
- `BanachLattice.isComponent_principalBandProj`,
  `BanachLattice.isComponent_principalBandProj_posPart`,
  `BanachLattice.smul_principalBandProj_le_of_le_posPart`,
  `BanachLattice.principalBandProj_le_smul_of_le_sub_posPart`,
  `BanachLattice.exists_fin_disjoint_approx_of_nonneg`

## References

* Stefano Ciaci, *Locally almost square Banach lattices*, arXiv:2210.13306 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open PaperLib (RegularOp)

/-! ### 1. Dedekind Completeness of `OrderedDual Z` -/

namespace OrderedDual

section DedekindCompleteness

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Lattice Z]
  [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]

/-- Every nonempty bounded-above subset of `OrderedDual Z` admits a least upper bound. -/
theorem exists_isLUB_of_bddAbove {S : Set (OrderedDual Z)}
    (hne : S.Nonempty) (hbdd : BddAbove S) :
    ∃ u : OrderedDual Z, IsLUB S u := by
  classical
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨b, hb⟩ := hbdd
  let S_up : Set (OrderedDual Z) :=
    {u : OrderedDual Z | ∃ (t : Finset (OrderedDual Z)) (ht : t.Nonempty),
      (↑t : Set (OrderedDual Z)) ⊆ S ∧ u = t.sup' ht id}
  let T : Set (OrderedDual Z) := {w : OrderedDual Z | ∃ u ∈ S_up, a₀ ≤ u ∧ w = u - a₀}
  have ha₀_up : a₀ ∈ S_up :=
    ⟨{a₀}, Finset.singleton_nonempty a₀, by simp [ha₀], (Finset.sup'_singleton id).symm⟩
  have hT_ne : (ofOrderedDual '' T).Nonempty :=
    ⟨ofOrderedDual 0, 0, ⟨a₀, ha₀_up, le_rfl, (sub_self a₀).symm⟩, rfl⟩
  have hT_nonneg : ∀ φ ∈ ofOrderedDual '' T, ∀ ⦃x : Z⦄, 0 ≤ x → 0 ≤ φ x := by
    rintro _ ⟨w, ⟨u, _, ha₀u, rfl⟩, rfl⟩ x hx
    exact nonneg_iff.mp (sub_nonneg.mpr ha₀u) x hx
  have hT_dir : ∀ φ ∈ ofOrderedDual '' T, ∀ ψ ∈ ofOrderedDual '' T,
      ∃ χ ∈ ofOrderedDual '' T,
        (∀ ⦃x : Z⦄, 0 ≤ x → φ x ≤ χ x) ∧ ∀ ⦃x : Z⦄, 0 ≤ x → ψ x ≤ χ x := by
    rintro _ ⟨w₁, ⟨u₁, ⟨t₁, ht₁, h1S, rfl⟩, ha₀u₁, rfl⟩, rfl⟩
      _ ⟨w₂, ⟨u₂, ⟨t₂, ht₂, h2S, rfl⟩, _, rfl⟩, rfl⟩
    let t := t₁ ∪ t₂
    have ht : t.Nonempty := ht₁.mono Finset.subset_union_left
    have hu₁ : t₁.sup' ht₁ id ≤ t.sup' ht id :=
      Finset.sup'_mono id Finset.subset_union_left ht₁
    have hu₂ : t₂.sup' ht₂ id ≤ t.sup' ht id :=
      Finset.sup'_mono id Finset.subset_union_right ht₂
    refine ⟨ofOrderedDual (t.sup' ht id - a₀),
      ⟨t.sup' ht id - a₀, ⟨t.sup' ht id, ⟨t, ht, by simp [t, h1S, h2S], rfl⟩,
        ha₀u₁.trans hu₁, rfl⟩, rfl⟩,
      fun x hx ↦ le_iff.mp (sub_le_sub_right hu₁ a₀) x hx,
      fun x hx ↦ le_iff.mp (sub_le_sub_right hu₂ a₀) x hx⟩
  have hT_bdd : Bornology.IsBounded (ofOrderedDual '' T) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨‖b - a₀‖, ?_⟩
    rintro _ ⟨w, ⟨u, ⟨t, ht, htS, rfl⟩, ha₀u, rfl⟩, rfl⟩
    have hub : t.sup' ht id ≤ b := Finset.sup'_le ht id fun s hs ↦ hb (htS hs)
    rw [norm_ofOrderedDual]
    exact norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr ha₀u) (sub_le_sub_right hub a₀)
  obtain ⟨ψ, _, hψ_ub, hψ_lub⟩ :=
    StrongDual.exists_isLUB_of_directedOn_norm_bdd hT_ne hT_nonneg hT_dir hT_bdd
  let v₀ : OrderedDual Z := toOrderedDual ψ
  refine ⟨a₀ + v₀, fun s hs ↦ ?_, fun c hc ↦ ?_⟩
  · let t : Finset (OrderedDual Z) := {s, a₀}
    have ht : t.Nonempty := ⟨s, Finset.mem_insert_self s {a₀}⟩
    have htS : (↑t : Set (OrderedDual Z)) ⊆ S := by
      intro x hx
      simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    have hu_up : t.sup' ht id ∈ S_up := ⟨t, ht, htS, rfl⟩
    have hw_le : t.sup' ht id - a₀ ≤ v₀ := fun x hx ↦ hψ_ub (ofOrderedDual (t.sup' ht id - a₀))
      ⟨t.sup' ht id - a₀, ⟨t.sup' ht id, hu_up,
        Finset.le_sup' id (Finset.mem_insert_of_mem (Finset.mem_singleton_self a₀)), rfl⟩, rfl⟩ hx
    exact (Finset.le_sup' id (Finset.mem_insert_self s {a₀})).trans (sub_le_iff_le_add'.mp hw_le)
  · have hv₀_le : v₀ ≤ c - a₀ := fun x hx ↦ by
      refine hψ_lub (ofOrderedDual (c - a₀)) ?_ hx
      rintro _ ⟨w, ⟨u, ⟨t, ht, htS, rfl⟩, _, rfl⟩, rfl⟩ y hy
      exact le_iff.mp (sub_le_sub_right (Finset.sup'_le ht id fun s hs ↦ hc (htS hs)) a₀) y hy
    exact add_le_of_le_sub_left hv₀_le

/-- Every nonempty bounded-below subset of `OrderedDual Z` admits a greatest lower bound. -/
theorem exists_isGLB_of_bddBelow {S : Set (OrderedDual Z)}
    (hne : S.Nonempty) (hbdd : BddBelow S) :
    ∃ l : OrderedDual Z, IsGLB S l := by
  obtain ⟨b, hb⟩ := hbdd
  obtain ⟨u, hu⟩ := exists_isLUB_of_bddAbove (hne.image Neg.neg)
    ⟨-b, by rintro _ ⟨s, hs, rfl⟩; exact neg_le_neg (hb hs)⟩
  refine ⟨-u, fun s hs ↦ neg_le.mp (hu.1 ⟨s, hs, rfl⟩), fun l hl ↦ le_neg.mpr ?_⟩
  exact hu.2 (by rintro _ ⟨s, hs, rfl⟩; exact neg_le_neg (hl hs))

end DedekindCompleteness

namespace Dedekind

/-- Scoped Dedekind-complete lattice (`ConditionallyCompleteLattice`) instance on `OrderedDual Z`
for any normed Riesz space `Z`. Open `scoped OrderedDual.Dedekind` to use it. -/
noncomputable scoped instance instConditionallyCompleteLattice {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Lattice Z] [IsOrderedAddMonoid Z]
    [PosSMulMono ℝ Z] [HasSolidNorm Z] :
    ConditionallyCompleteLattice (OrderedDual Z) where
  toLattice := OrderedDual.instLattice
  sSup S := @dite _ (S.Nonempty ∧ BddAbove S) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_isLUB_of_bddAbove h.1 h.2)) (fun _ ↦ 0)
  sInf S := -(@dite _ ((Neg.neg '' S).Nonempty ∧ BddAbove (Neg.neg '' S))
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_isLUB_of_bddAbove h.1 h.2)) (fun _ ↦ 0))
  isLUB_sSup_of_isLUB S a ha := by
    split_ifs with h
    · exact Classical.choose_spec (exists_isLUB_of_bddAbove h.1 h.2)
    · have hS : S = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hne ↦ h ⟨hne, a, ha.1⟩
      subst hS
      have hbot : ∀ x : OrderedDual Z, a ≤ x := fun x ↦ ha.2 (by simp)
      have ha0 : a = 0 :=
        le_antisymm (hbot 0) (by simpa using sub_le_sub_right (hbot (a + a)) a)
      rwa [← ha0]
  isGLB_sInf_of_isGLB S a ha := by
    split_ifs with h
    · have hlub := Classical.choose_spec (exists_isLUB_of_bddAbove h.1 h.2)
      refine ⟨fun s hs ↦ neg_le.mp (hlub.1 ⟨s, hs, rfl⟩), fun l hl ↦ le_neg.mpr ?_⟩
      exact hlub.2 (by rintro _ ⟨s, hs, rfl⟩; exact neg_le_neg (hl hs))
    · have hS : S = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hne ↦
        h ⟨hne.image Neg.neg, -a, by rintro _ ⟨s, hs, rfl⟩; exact neg_le_neg (ha.1 hs)⟩
      subst hS
      have htop : ∀ x : OrderedDual Z, x ≤ a := fun x ↦ ha.2 (by simp)
      have ha0 : a = 0 :=
        le_antisymm (by simpa using sub_le_sub_right (htop (a + a)) a) (htop 0)
      simpa [ha0] using ha
  exists_isLUB_of_nonempty_bddAbove _ hne hbdd := exists_isLUB_of_bddAbove hne hbdd
  exists_isGLB_of_nonempty_bddBelow _ hne hbdd := exists_isGLB_of_bddBelow hne hbdd

end Dedekind

end OrderedDual

/-! ### 2. Isometric Identification of `(X ⊗̂π Y)*` with `RegularOp X (OrderedDual Y)` -/

namespace BanachLattice

section DualToOperator

private lemma opNorm_comp_ofOrderedDual_eq {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] StrongDual ℝ Y) :
    ‖OrderedDual.toOrderedDual.toLinearIsometry.toContinuousLinearMap.comp B‖ = ‖B‖ := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ by
      change ‖OrderedDual.toOrderedDual (B x)‖ ≤ ‖B‖ * ‖x‖
      rw [OrderedDual.norm_toOrderedDual]; exact B.le_opNorm x)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      have hx : ‖B x‖ =
          ‖(OrderedDual.toOrderedDual.toLinearIsometry.toContinuousLinearMap.comp B) x‖ := by
        change ‖B x‖ = ‖OrderedDual.toOrderedDual (B x)‖; rw [OrderedDual.norm_toOrderedDual]
      exact hx ▸ ContinuousLinearMap.le_opNorm _ x)

/-- Canonical linear isometry embedding
`StrongDual ℝ (TauCeti.CompletedProjectiveTensor ℝ X Y) →ₗᵢ[ℝ] (X →L[ℝ] OrderedDual Y)`
sending `φ` to `x ↦ (y ↦ φ (x ⊗ₜ y))`. -/
noncomputable def dualToOperatorCLM {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] :
    StrongDual ℝ (TauCeti.CompletedProjectiveTensor ℝ X Y) →ₗᵢ[ℝ] (X →L[ℝ] OrderedDual Y) where
  toFun φ :=
    OrderedDual.toOrderedDual.toLinearIsometry.toContinuousLinearMap.comp
      ((TauCeti.CompletedProjectiveTensor.liftIsometry ℝ X Y ℝ).symm φ)
  map_add' _ _ := by ext x; simp [map_add]
  map_smul' _ _ := by ext x; simp [map_smul]
  norm_map' φ := (opNorm_comp_ofOrderedDual_eq _).trans
    ((TauCeti.CompletedProjectiveTensor.liftIsometry ℝ X Y ℝ).symm.norm_map φ)

/-- Operator-level evaluation of `BanachLattice.dualToOperatorCLM`. -/
theorem dualToOperatorCLM_apply {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (φ : StrongDual ℝ (TauCeti.CompletedProjectiveTensor ℝ X Y)) (x : X) :
    OrderedDual.ofOrderedDual (dualToOperatorCLM φ x) =
      (TauCeti.CompletedProjectiveTensor.liftIsometry ℝ X Y ℝ).symm φ x := by
  unfold dualToOperatorCLM
  rfl

/-- Bilinear evaluation of `BanachLattice.dualToOperatorCLM` on pure tensors. -/
@[simp, grind =]
theorem dualToOperatorCLM_apply_apply {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (φ : StrongDual ℝ (TauCeti.CompletedProjectiveTensor ℝ X Y)) (x : X) (y : Y) :
    OrderedDual.ofOrderedDual (dualToOperatorCLM φ x) y =
      φ (⟨x ⊗ₜ y⟩ : TauCeti.ProjectiveTensor ℝ X Y) := by
  rw [dualToOperatorCLM_apply]
  exact TauCeti.CompletedProjectiveTensor.liftIsometry_symm_apply_apply φ x y

end DualToOperator

section ALDualRegularity

open scoped OrderedDual.Dedekind

private lemma abs_le_norm_smul_alNormFunctional {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y] [IsOrderedAddMonoid Y]
    [PosSMulMono ℝ Y] [HasSolidNorm Y] [HasALNorm Y] (φ : OrderedDual Y) :
    |φ| ≤ ‖φ‖ • OrderedDual.toOrderedDual (NormedSpace.alNormFunctional (E := Y)) := by
  intro y hy
  rw [map_smul, FunLike.coe_smul, Pi.smul_apply,
    OrderedDual.ofOrderedDual_toOrderedDual, NormedSpace.alNormFunctional_apply_of_nonneg hy,
    smul_eq_mul]
  exact OrderedDual.abs_apply_le_norm_mul φ hy

/-- When `Y` carries an abstract `L`-norm (`HasALNorm Y`), every continuous linear operator
`T : X →L[ℝ] OrderedDual Y` out of a real Banach lattice `X` is regular. -/
theorem isRegularOp_of_hasALNorm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [HasALNorm Y]
    (T : X →L[ℝ] OrderedDual Y) :
    PaperLib.ContinuousLinearMap.IsRegularOp T := by
  rw [PaperLib.ContinuousLinearMap.isRegularOp_iff_isOrderBounded,
    PaperLib.LinearMap.isOrderBounded_iff]
  intro a b _
  let e : OrderedDual Y := OrderedDual.toOrderedDual (NormedSpace.alNormFunctional (E := Y))
  have he0 : 0 ≤ e := fun _ hy ↦ NormedSpace.alNormFunctional_nonneg_of_nonneg hy
  let C : ℝ := ‖T‖ * (‖a‖ + ‖b - a‖)
  have hbound : ∀ z ∈ Set.Icc a b, ‖T z‖ ≤ C := fun z hz ↦ by
    have hza : ‖z - a‖ ≤ ‖b - a‖ :=
      norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr hz.1) (sub_le_sub_right hz.2 a)
    have hz_norm : ‖z‖ ≤ ‖a‖ + ‖b - a‖ :=
      (add_sub_cancel a z ▸ norm_add_le a (z - a)).trans (add_le_add_right hza ‖a‖)
    exact (T.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz_norm (norm_nonneg T))
  refine ⟨⟨-(C • e), ?_⟩, ⟨C • e, ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (neg_le_neg (smul_le_smul_of_nonneg_right (hbound z hz) he0)).trans
      (neg_le.mp ((neg_le_abs (T z)).trans (abs_le_norm_smul_alNormFunctional (T z))))
  · rintro _ ⟨z, hz, rfl⟩
    exact ((le_abs_self (T z)).trans (abs_le_norm_smul_alNormFunctional (T z))).trans
      (smul_le_smul_of_nonneg_right (hbound z hz) he0)

end ALDualRegularity

section DualRegularEquiv

open scoped OrderedDual.Dedekind

/-- When `Y` carries an abstract `L`-norm (`HasALNorm Y`), the regular norm on
`RegularOp X (OrderedDual Y)` coincides with the operator norm. -/
theorem norm_regularOp_eq_opNorm_of_hasALNorm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [HasALNorm Y]
    (T : RegularOp X (OrderedDual Y)) :
    ‖T‖ = ‖T.toContinuousLinearMap‖ := by
  refine le_antisymm ?_ (RegularOp.norm_toContinuousLinearMap_le T)
  rw [RegularOp.norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T.toContinuousLinearMap) fun x ↦ ?_
  let e : OrderedDual Y := OrderedDual.toOrderedDual (NormedSpace.alNormFunctional (E := Y))
  have he0 : 0 ≤ e := fun _ hy ↦ NormedSpace.alNormFunctional_nonneg_of_nonneg hy
  have he_norm : ‖e‖ ≤ 1 := by
    change ‖OrderedDual.toOrderedDual (NormedSpace.alNormFunctional (E := Y))‖ ≤ 1
    rw [OrderedDual.norm_toOrderedDual]
    exact NormedSpace.norm_alNormFunctional_le_one
  have hpos_bound : ∀ ⦃u : X⦄, 0 ≤ u → ‖|T| u‖ ≤ ‖T.toContinuousLinearMap‖ * ‖u‖ :=
    fun u hu ↦ by
      have hsup_le : |T| u ≤ (‖T.toContinuousLinearMap‖ * ‖u‖) • e := by
        rw [RegularOp.abs_apply_of_nonneg T hu]
        refine csSup_le ⟨|T 0|, 0, by simpa using hu, rfl⟩ ?_
        rintro _ ⟨y, hyu, rfl⟩
        have hy_norm : ‖y‖ ≤ ‖u‖ := HasSolidNorm.solid (hyu.trans_eq (abs_of_nonneg hu).symm)
        have hTy_norm : ‖T y‖ ≤ ‖T.toContinuousLinearMap‖ * ‖u‖ :=
          (T.toContinuousLinearMap.le_opNorm y).trans
            (mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _))
        exact (abs_le_norm_smul_alNormFunctional (T y)).trans
          (smul_le_smul_of_nonneg_right hTy_norm he0)
      calc ‖|T| u‖ ≤ ‖(‖T.toContinuousLinearMap‖ * ‖u‖) • e‖ :=
            norm_le_norm_of_nonneg_of_le (abs_nonneg T hu) hsup_le
        _ = (‖T.toContinuousLinearMap‖ * ‖u‖) * ‖e‖ := by
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg u))]
        _ ≤ (‖T.toContinuousLinearMap‖ * ‖u‖) * 1 :=
            mul_le_mul_of_nonneg_left he_norm (mul_nonneg (norm_nonneg _) (norm_nonneg u))
        _ = ‖T.toContinuousLinearMap‖ * ‖u‖ := mul_one _
  have habs_le : |(|T| x)| ≤ |T| |x| := by
    have hmono : Monotone (|T| : RegularOp X (OrderedDual Y)) :=
      RegularOp.monotone_of_nonneg (abs_nonneg T)
    exact sup_le (hmono (le_abs_self x))
      ((map_neg (|T| : RegularOp X (OrderedDual Y)) x).symm ▸ hmono (neg_le_abs x))
  have hnorm_x : ‖(|T| : RegularOp X (OrderedDual Y)).toContinuousLinearMap x‖ ≤ ‖|T| |x|‖ := by
    change ‖|T| x‖ ≤ ‖|T| |x|‖
    exact HasSolidNorm.solid (habs_le.trans_eq (abs_of_nonneg (abs_nonneg T (abs_nonneg x))).symm)
  exact hnorm_x.trans ((hpos_bound (abs_nonneg x)).trans_eq (by rw [norm_abs_eq_norm]))

/-- **Isometric dual-to-regular-operator equivalence**: when `X` is a real Banach lattice and `Y`
is a normed Riesz space with an abstract `L`-norm (`HasALNorm Y`), the strong dual of the
completed projective tensor product `TauCeti.CompletedProjectiveTensor ℝ X Y` is linearly
isometrically isomorphic to `RegularOp X (OrderedDual Y)`. -/
noncomputable def dualEquivRegularOp (X Y : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [HasALNorm Y] :
    StrongDual ℝ (TauCeti.CompletedProjectiveTensor ℝ X Y) ≃ₗᵢ[ℝ]
      RegularOp X (OrderedDual Y) where
  toFun φ := ⟨dualToOperatorCLM φ, isRegularOp_of_hasALNorm (dualToOperatorCLM φ)⟩
  invFun T := TauCeti.CompletedProjectiveTensor.liftIsometry ℝ X Y ℝ
    (OrderedDual.ofOrderedDual.toLinearIsometry.toContinuousLinearMap.comp T.toContinuousLinearMap)
  map_add' φ ψ := RegularOp.ext fun x ↦ by
    change dualToOperatorCLM (φ + ψ) x = dualToOperatorCLM φ x + dualToOperatorCLM ψ x
    rw [map_add, add_apply]
  map_smul' c φ := RegularOp.ext fun x ↦ by
    change dualToOperatorCLM (c • φ) x = c • dualToOperatorCLM φ x
    rw [map_smul, smul_apply]
  left_inv φ := by
    refine TauCeti.CompletedProjectiveTensor.continuousLinearMap_ext fun x y ↦ ?_
    rw [TauCeti.CompletedProjectiveTensor.liftIsometry_coe,
      TauCeti.ProjectiveTensor.liftIsometry_apply_tmul]
    exact dualToOperatorCLM_apply_apply φ x y
  right_inv T := RegularOp.ext fun x ↦ OrderedDual.ext fun y ↦ by
    change OrderedDual.ofOrderedDual (dualToOperatorCLM _ x) y = OrderedDual.ofOrderedDual (T x) y
    rw [dualToOperatorCLM_apply_apply]
    simp [RegularOp.toContinuousLinearMap_apply]
  norm_map' φ := by
    change ‖(⟨dualToOperatorCLM φ, isRegularOp_of_hasALNorm (dualToOperatorCLM φ)⟩ :
      RegularOp X (OrderedDual Y))‖ = ‖φ‖
    rw [norm_regularOp_eq_opNorm_of_hasALNorm]
    exact dualToOperatorCLM.norm_map φ

/-- Bilinear evaluation of `BanachLattice.dualEquivRegularOp` on pure tensors. -/
@[simp, grind =]
theorem dualEquivRegularOp_apply_apply_apply {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [HasALNorm Y]
    (φ : StrongDual ℝ (TauCeti.CompletedProjectiveTensor ℝ X Y)) (x : X) (y : Y) :
    OrderedDual.ofOrderedDual (dualEquivRegularOp X Y φ x) y =
      φ (⟨x ⊗ₜ y⟩ : TauCeti.ProjectiveTensor ℝ X Y) := by
  exact dualToOperatorCLM_apply_apply φ x y

/-- Evaluation of the inverse of `BanachLattice.dualEquivRegularOp` on pure tensors. -/
@[simp, grind =]
theorem dualEquivRegularOp_symm_apply {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [HasALNorm Y]
    (T : RegularOp X (OrderedDual Y)) (x : X) (y : Y) :
    (dualEquivRegularOp X Y).symm T (⟨x ⊗ₜ y⟩ : TauCeti.ProjectiveTensor ℝ X Y) =
      OrderedDual.ofOrderedDual (T x) y := by
  change TauCeti.CompletedProjectiveTensor.liftIsometry ℝ X Y ℝ
    (OrderedDual.ofOrderedDual.toLinearIsometry.toContinuousLinearMap.comp
      T.toContinuousLinearMap) (⟨x ⊗ₜ y⟩ : TauCeti.ProjectiveTensor ℝ X Y) = _
  simp [RegularOp.toContinuousLinearMap_apply]

/-- A functional `φ` corresponds under `dualEquivRegularOp` to a positive regular operator iff it
is nonnegative on all pure tensors `x ⊗ₜ y` with `0 ≤ x` and `0 ≤ y`. -/
theorem dualEquivRegularOp_nonneg_iff {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [HasALNorm Y]
    (φ : StrongDual ℝ (TauCeti.CompletedProjectiveTensor ℝ X Y)) :
    0 ≤ dualEquivRegularOp X Y φ ↔
      ∀ x : X, 0 ≤ x → ∀ y : Y, 0 ≤ y → 0 ≤ φ (⟨x ⊗ₜ y⟩ : TauCeti.ProjectiveTensor ℝ X Y) := by
  rw [RegularOp.nonneg_iff]
  refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · rw [← dualEquivRegularOp_apply_apply_apply φ x y]
    exact OrderedDual.nonneg_iff.mp (h hx) y hy
  · change 0 ≤ OrderedDual.ofOrderedDual (dualEquivRegularOp X Y φ x) y
    rw [dualEquivRegularOp_apply_apply_apply]
    exact h x hx y hy

end DualRegularEquiv

/-! ### 3. Freudenthal Simultaneous Disjoint Component Approximation -/

section SpectralComponents

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [HasOrderContinuousNorm E]

private lemma sub_principalBandProj_inf_eq_zero {e b : E} (he : 0 ≤ e) (hb : 0 ≤ b) :
    (b - principalBandProj he b) ⊓ e = 0 := by
  let c : E := principalBandProj he b
  have hcb : c ≤ b := principalBandProj_le he hb
  let p : ℕ → E := fun n ↦ b ⊓ n • e
  have hp_mono : Monotone p := fun _ _ hmn ↦ inf_le_inf_left b (nsmul_le_nsmul_left he hmn)
  have hp_lim : Tendsto p atTop (𝓝 c) := tendsto_principalBandProj_of_nonneg he hb
  have hp_le : ∀ n : ℕ, p n ≤ c := fun n ↦ (isLUB_of_tendsto_atTop hp_mono hp_lim).1 ⟨n, rfl⟩
  let w : E := (b - c) ⊓ e
  have hstep : ∀ n : ℕ, p n + w ≤ p (n + 1) := fun n ↦ le_inf
    ((add_le_add (hp_le n) inf_le_left).trans_eq (add_sub_cancel c b))
    ((add_le_add inf_le_right inf_le_right).trans_eq (succ_nsmul e n).symm)
  have hlim_step : c + w ≤ c := le_of_tendsto_of_tendsto (hp_lim.add tendsto_const_nhds)
    (hp_lim.comp (tendsto_add_atTop_nat 1)) (Eventually.of_forall hstep)
  have hw_le0 : w ≤ 0 := by
    have := sub_le_sub_right hlim_step c; rwa [add_sub_cancel_left, sub_self] at this
  exact le_antisymm hw_le0 (le_inf (sub_nonneg.mpr hcb) he)

/-- Applying `principalBandProj he` to `b ≥ 0` yields a component of `b`. -/
theorem isComponent_principalBandProj {e b : E} (he : 0 ≤ e) (hb : 0 ≤ b) :
    IsComponent b (principalBandProj he b) := by
  let c : E := principalBandProj he b
  have hcb : c ≤ b := principalBandProj_le he hb
  have hdisj_pn : ∀ n : ℕ, (b - c) ⊓ (b ⊓ n • e) = 0 := fun n ↦ le_antisymm
    ((inf_le_inf_left (b - c) inf_le_right).trans_eq
      (inf_nsmul_eq_zero (sub_nonneg.mpr hcb) he (sub_principalBandProj_inf_eq_zero he hb) n))
    (le_inf (sub_nonneg.mpr hcb) (le_inf hb (nsmul_nonneg he n)))
  have hinf_eq : c ⊓ (b - c) = 0 := by
    rw [inf_comm]
    exact tendsto_nhds_unique
      (tendsto_const_nhds.inf_nhds (tendsto_principalBandProj_of_nonneg he hb))
      (tendsto_const_nhds.congr fun n ↦ (hdisj_pn n).symm)
  exact ⟨principalBandProj_nonneg he hb, hcb, hinf_eq⟩

/-- Spectral cut component `principalBandProj (posPart_nonneg (a - t • b)) b` of `b` for
`0 ≤ a ≤ b`. -/
theorem isComponent_principalBandProj_posPart {a b : E} (ha : 0 ≤ a) (hab : a ≤ b) (t : ℝ) :
    IsComponent b (principalBandProj (posPart_nonneg (a - t • b)) b) :=
  isComponent_principalBandProj (posPart_nonneg (a - t • b)) (ha.trans hab)

private lemma principalBandProj_eq_self_of_le {u x : E} (hu : 0 ≤ u) (hx : 0 ≤ x)
    (hxu : x ≤ u) : principalBandProj hu x = x := by
  refine tendsto_nhds_unique (tendsto_principalBandProj_of_nonneg hu hx) ?_
  refine tendsto_const_nhds.congr' <| Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  exact (inf_eq_left.mpr (hxu.trans (by simpa using nsmul_le_nsmul_left hu hn))).symm

/-- Lower spectral bound on the upper component `c = P_{(a - t • b)⁺}(b)`: for any `0 ≤ x ≤ c`,
`t • P_x(b) ≤ P_x(a)`. -/
theorem smul_principalBandProj_le_of_le_posPart {a b x : E} (hb : 0 ≤ b) (hx : 0 ≤ x) (t : ℝ)
    (hxc : x ≤ principalBandProj (posPart_nonneg (a - t • b)) b) :
    t • principalBandProj hx b ≤ principalBandProj hx a := by
  let u : E := (a - t • b)⁺
  let v : E := (a - t • b)⁻
  have hu : 0 ≤ u := posPart_nonneg _
  have hv : 0 ≤ v := negPart_nonneg _
  have hdisj_pn : ∀ n : ℕ, v ⊓ (b ⊓ n • u) = 0 := fun n ↦ le_antisymm
    ((inf_le_inf_left v inf_le_right).trans_eq
      (inf_nsmul_eq_zero hv hu (inf_comm u v ▸ posPart_inf_negPart_eq_zero _) n))
    (le_inf hv (le_inf hb (nsmul_nonneg hu n)))
  have hv_c : v ⊓ principalBandProj hu b = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.inf_nhds (tendsto_principalBandProj_of_nonneg hu hb))
    (tendsto_const_nhds.congr fun n ↦ (hdisj_pn n).symm)
  have hPxv : principalBandProj hx v = 0 := principalBandProj_eq_zero_of_inf_eq_zero hx hv
    (le_antisymm ((inf_le_inf_left v hxc).trans hv_c.le) (le_inf hv hx))
  have hsub : principalBandProj hx a - t • principalBandProj hx b = principalBandProj hx u := by
    rw [← map_smul, ← map_sub, ← posPart_sub_negPart (a - t • b), map_sub, hPxv, sub_zero]
  exact sub_nonneg.mp (hsub ▸ principalBandProj_nonneg hx hu)

/-- Upper spectral bound on the lower complement `b - c` (where `c = P_{(a - t • b)⁺}(b)`):
for any `0 ≤ x ≤ b - c`, `P_x(a) ≤ t • P_x(b)`. -/
theorem principalBandProj_le_smul_of_le_sub_posPart {a b x : E} (hb : 0 ≤ b) (hx : 0 ≤ x)
    (t : ℝ) (hxc : x ≤ b - principalBandProj (posPart_nonneg (a - t • b)) b) :
    principalBandProj hx a ≤ t • principalBandProj hx b := by
  let u : E := (a - t • b)⁺
  let v : E := (a - t • b)⁻
  have hu : 0 ≤ u := posPart_nonneg _
  have hv : 0 ≤ v := negPart_nonneg _
  have hPxu : principalBandProj hx u = 0 := principalBandProj_eq_zero_of_inf_eq_zero hx hu
    (inf_comm x u ▸ le_antisymm
      ((inf_le_inf_right u hxc).trans (sub_principalBandProj_inf_eq_zero hu hb).le)
      (le_inf hx hu))
  have hsub : t • principalBandProj hx b - principalBandProj hx a = principalBandProj hx v := by
    rw [← map_smul, ← neg_sub, ← map_sub, ← posPart_sub_negPart (a - t • b), map_sub, neg_sub,
      hPxu, sub_zero]
  exact sub_nonneg.mp (hsub ▸ principalBandProj_nonneg hx hv)

end SpectralComponents

section PartitionHelpers

private lemma inf_sum_eq_zero {ι E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {s : Finset ι} {a : E} {w : ι → E} (ha : 0 ≤ a)
    (hw0 : ∀ j ∈ s, 0 ≤ w j) (hdisj : ∀ j ∈ s, a ⊓ w j = 0) :
    a ⊓ (∑ j ∈ s, w j) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inf_eq_right.mpr ha]
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs]
    have hs0 : ∀ k ∈ s, 0 ≤ w k := fun k hk ↦ hw0 k (Finset.mem_insert_of_mem hk)
    refine le_antisymm ?_
      (le_inf ha (add_nonneg (hw0 j (Finset.mem_insert_self j s)) (Finset.sum_nonneg hs0)))
    calc a ⊓ (w j + ∑ k ∈ s, w k)
        ≤ a ⊓ w j + a ⊓ (∑ k ∈ s, w k) := inf_add_le_add_inf ha
          (hw0 j (Finset.mem_insert_self j s)) (Finset.sum_nonneg hs0)
      _ = 0 := by rw [hdisj j (Finset.mem_insert_self j s),
          ih hs0 (fun k hk ↦ hdisj k (Finset.mem_insert_of_mem hk)), add_zero]

private lemma sum_le_of_pairwise_disjoint_le {ι E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {s : Finset ι} {w : ι → E} {u : E} (hu : 0 ≤ u)
    (hw0 : ∀ j ∈ s, 0 ≤ w j) (hwu : ∀ j ∈ s, w j ≤ u)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → w i ⊓ w j = 0) :
    ∑ j ∈ s, w j ≤ u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hu
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs]
    have hj_mem : j ∈ insert j s := Finset.mem_insert_self j s
    have hs_mem : ∀ k ∈ s, k ∈ insert j s := fun k hk ↦ Finset.mem_insert_of_mem hk
    have hs0 : ∀ k ∈ s, 0 ≤ w k := fun k hk ↦ hw0 k (hs_mem k hk)
    have hinf_sum : w j ⊓ ∑ k ∈ s, w k = 0 :=
      inf_sum_eq_zero (hw0 j hj_mem) hs0 fun k hk ↦
        hdisj j hj_mem k (hs_mem k hk) (fun hjk ↦ hjs (hjk ▸ hk))
    have hsum_eq : w j + ∑ k ∈ s, w k = w j ⊔ ∑ k ∈ s, w k := by
      rw [← inf_add_sup (w j) (∑ k ∈ s, w k), hinf_sum, zero_add]
    rw [hsum_eq]
    exact sup_le (hwu j hj_mem) (ih hs0 (fun k hk ↦ hwu k (hs_mem k hk))
      (fun i hi k hk hik ↦ hdisj i (hs_mem i hi) k (hs_mem k hk) hik))

private lemma inf_sum_le_sum_inf {ι E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {s : Finset ι} {u : E} {v : ι → E} (hu : 0 ≤ u)
    (hv0 : ∀ j ∈ s, 0 ≤ v j) :
    u ⊓ ∑ j ∈ s, v j ≤ ∑ j ∈ s, (u ⊓ v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inf_eq_right.mpr hu]
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
    have hs0 : ∀ k ∈ s, 0 ≤ v k := fun k hk ↦ hv0 k (Finset.mem_insert_of_mem hk)
    exact (inf_add_le_add_inf hu (hv0 j (Finset.mem_insert_self j s))
      (Finset.sum_nonneg hs0)).trans (add_le_add_right (ih hs0) _)

private lemma eq_sum_inf_of_sum_eq_of_pairwise_disjoint {ι E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {s : Finset ι} {v : ι → E} {b u : E}
    (hv0 : ∀ j ∈ s, 0 ≤ v j) (hv_disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ⊓ v j = 0)
    (hv_sum : ∑ j ∈ s, v j = b) (hu0 : 0 ≤ u) (hub : u ≤ b) :
    u = ∑ j ∈ s, (u ⊓ v j) := by
  refine le_antisymm ?_
    (sum_le_of_pairwise_disjoint_le hu0 (fun j hj ↦ le_inf hu0 (hv0 j hj))
      (fun _ _ ↦ inf_le_left) fun i hi j hj hij ↦ ?_)
  · calc u = u ⊓ b := (inf_eq_left.mpr hub).symm
      _ = u ⊓ ∑ j ∈ s, v j := by rw [hv_sum]
      _ ≤ ∑ j ∈ s, (u ⊓ v j) := inf_sum_le_sum_inf hu0 hv0
  · exact le_antisymm ((inf_le_inf inf_le_right inf_le_right).trans_eq (hv_disj i hi j hj hij))
      (le_inf (le_inf hu0 (hv0 i hi)) (le_inf hu0 (hv0 j hj)))

private lemma sum_piFin_inf'_eq {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {n : ℕ} {b : E} :
    ∀ (m : ℕ) (p : Fin (m + 1) → Fin n → E),
      (∀ s k, 0 ≤ p s k) → (∀ s k, p s k ≤ b) →
      (∀ s, ∑ k : Fin n, p s k = b) → (∀ s j k, j ≠ k → p s j ⊓ p s k = 0) →
      ∑ f : Fin (m + 1) → Fin n,
        Finset.univ.inf' Finset.univ_nonempty (fun s ↦ p s (f s)) = b := by
  intro m
  induction m with
  | zero =>
    intro p _ _ hsum _
    let e0 : Fin n ≃ (Fin 1 → Fin n) :=
      { toFun := fun k _ ↦ k, invFun := fun f ↦ f 0,
        left_inv := fun _ ↦ rfl, right_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl }
    rw [← Fintype.sum_equiv e0 (fun k ↦ p 0 k) _ fun k ↦ by
      simp [e0, Finset.univ_unique]]
    exact hsum 0
  | succ m ih =>
    intro p hp0 hpb hsum hdisj
    let eEquiv : (Fin n × (Fin (m + 1) → Fin n)) ≃ (Fin (m + 2) → Fin n) :=
      { toFun := fun kf ↦ Fin.cons kf.1 kf.2, invFun := fun f ↦ (f 0, Fin.tail f),
        left_inv := fun ⟨k, f⟩ ↦ by simp [Fin.cons_zero, Fin.tail_cons],
        right_inv := fun f ↦ Fin.cons_self_tail f }
    let rest : (Fin (m + 1) → Fin n) → E := fun f ↦
      Finset.univ.inf' Finset.univ_nonempty (fun s : Fin (m + 1) ↦ p s.succ (f s))
    have heval : ∀ kf : Fin n × (Fin (m + 1) → Fin n),
        Finset.univ.inf' Finset.univ_nonempty (fun s ↦ p s (eEquiv kf s)) =
          p 0 kf.1 ⊓ rest kf.2 := fun ⟨k, f⟩ ↦ by
      refine le_antisymm
        (le_inf (Finset.inf'_le _ (Finset.mem_univ 0))
          (Finset.le_inf' _ _ fun j _ ↦ Finset.inf'_le _ (Finset.mem_univ j.succ)))
        (Finset.le_inf' _ _ fun s _ ↦ Fin.cases inf_le_left
          (fun j ↦ inf_le_right.trans (Finset.inf'_le _ (Finset.mem_univ j))) s)
    rw [← Fintype.sum_equiv eEquiv (fun kf ↦ p 0 kf.1 ⊓ rest kf.2) _ (fun kf ↦ (heval kf).symm),
      Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ f : Fin (m + 1) → Fin n, ∑ k : Fin n, (p 0 k ⊓ rest f) = rest f := fun f ↦ by
      have hrest0 : 0 ≤ rest f := Finset.le_inf' _ _ fun s _ ↦ hp0 s.succ (f s)
      have hrest_b : rest f ≤ b :=
        (Finset.inf'_le (fun s : Fin (m + 1) ↦ p s.succ (f s)) (Finset.mem_univ 0)).trans
          (hpb 1 (f 0))
      calc ∑ k : Fin n, (p 0 k ⊓ rest f)
          = ∑ k : Fin n, (rest f ⊓ p 0 k) := Finset.sum_congr rfl fun _ _ ↦ inf_comm _ _
        _ = rest f := (eq_sum_inf_of_sum_eq_of_pairwise_disjoint (fun k _ ↦ hp0 0 k)
            (fun i _ j _ hij ↦ hdisj 0 i j hij) (hsum 0) hrest0 hrest_b).symm
    simp_rw [hinner]
    exact ih (fun s ↦ p s.succ) (fun s k ↦ hp0 s.succ k) (fun s k ↦ hpb s.succ k)
      (fun s ↦ hsum s.succ) (fun s j k ↦ hdisj s.succ j k)

end PartitionHelpers

section SimultaneousApproximation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [HasOrderContinuousNorm E]

/-- **Freudenthal simultaneous disjoint component approximation**: given finitely many positive
vectors `d : Fin r → E` in a normed Riesz space with order-continuous norm and `ε > 0`, there
exist a single pairwise disjoint family `e : Fin M → E` of positive elements and nonnegative
coefficients `α : Fin r → Fin M → ℝ` such that `‖d s - ∑ i, α s i • e i‖ < ε` for every
`s : Fin r`. -/
theorem exists_fin_disjoint_approx_of_nonneg {r : ℕ} (d : Fin r → E) (hd : ∀ s, 0 ≤ d s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (e : Fin M → E) (α : Fin r → Fin M → ℝ),
      (∀ i, 0 ≤ e i) ∧ (∀ i j, i ≠ j → e i ⊓ e j = 0) ∧ (∀ s i, 0 ≤ α s i) ∧
      ∀ s : Fin r, ‖d s - ∑ i : Fin M, α s i • e i‖ < ε := by
  classical
  cases r with
  | zero =>
    exact ⟨0, Fin.elim0, fun s ↦ s.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun s ↦ s.elim0, fun s ↦ s.elim0⟩
  | succ m =>
    let b : E := ∑ s : Fin (m + 1), d s
    have hb : 0 ≤ b := Finset.sum_nonneg fun s _ ↦ hd s
    by_cases hb0 : b = 0
    · refine ⟨0, Fin.elim0, fun _ ↦ Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun _ i ↦ i.elim0, fun s ↦ ?_⟩
      have hds0 : d s = 0 := le_antisymm
        ((Finset.single_le_sum (fun t _ ↦ hd t) (Finset.mem_univ s)).trans_eq hb0) (hd s)
      simpa [hds0] using hε
    · obtain ⟨n, hn_gt⟩ := exists_nat_gt (‖b‖ / ε)
      have hn : 0 < n := Nat.pos_of_ne_zero fun hnq ↦ by
        rw [hnq, Nat.cast_zero] at hn_gt
        linarith [div_pos (norm_pos_iff.mpr hb0) hε]
      have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hbound_eps : (1 / (n : ℝ)) * ‖b‖ < ε := by
        rw [one_div, inv_mul_eq_div, div_lt_iff₀ hn_real]
        calc ‖b‖ = (‖b‖ / ε) * ε := (div_mul_cancel₀ ‖b‖ hε.ne').symm
          _ < (n : ℝ) * ε := mul_lt_mul_of_pos_right hn_gt hε
          _ = ε * (n : ℝ) := mul_comm _ _
      choose q hq_comp hq_sum hq_le_c hq_le_bc hP_sum using fun s : Fin (m + 1) ↦
        exists_slice_partition hb hn fun k ↦ isComponent_principalBandProj_posPart (hd s)
          (Finset.single_le_sum (fun t _ ↦ hd t) (Finset.mem_univ s)) ((k : ℝ) / (n : ℝ))
      let p : Fin (m + 1) → Fin n → E := fun s k ↦ q s k.val
      have hp_comp : ∀ s k, IsComponent b (p s k) := fun s k ↦ hq_comp s k.val
      have hp0 : ∀ s k, 0 ≤ p s k := fun s k ↦ (hp_comp s k).1
      have hpb : ∀ s k, p s k ≤ b := fun s k ↦ (hp_comp s k).2.1
      have hp_sum : ∀ s, ∑ k : Fin n, p s k = b := fun s ↦ by
        rw [Fin.sum_univ_eq_sum_range (f := fun k ↦ q s k)]
        exact hq_sum s
      have hp_disj : ∀ s j k, j ≠ k → p s j ⊓ p s k = 0 := fun s j k hjk ↦ by
        have hsum_le : p s j + p s k ≤ b := by
          calc p s j + p s k = ∑ l ∈ ({j, k} : Finset (Fin n)), p s l := (Finset.sum_pair hjk).symm
            _ ≤ ∑ l : Fin n, p s l :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ ↦ hp0 s l
            _ = b := hp_sum s
        exact le_antisymm ((inf_le_inf_left (p s j) (le_sub_iff_add_le'.mpr hsum_le)).trans_eq
          (hp_comp s j).2.2) (le_inf (hp0 s j) (hp0 s k))
      let eTup : (Fin (m + 1) → Fin n) → E := fun f ↦
        Finset.univ.inf' Finset.univ_nonempty (fun s ↦ p s (f s))
      have heTup0 : ∀ f, 0 ≤ eTup f := fun f ↦ Finset.le_inf' _ _ fun s _ ↦ hp0 s (f s)
      have heTup_le : ∀ f s, eTup f ≤ p s (f s) := fun f s ↦
        Finset.inf'_le (fun s ↦ p s (f s)) (Finset.mem_univ s)
      have heTup_disj : ∀ f g, f ≠ g → eTup f ⊓ eTup g = 0 := fun f g hfg ↦ by
        obtain ⟨s, hs⟩ : ∃ s, f s ≠ g s := by
          by_contra hall; push Not at hall; exact hfg (funext hall)
        exact le_antisymm ((inf_le_inf (heTup_le f s) (heTup_le g s)).trans_eq
          (hp_disj s (f s) (g s) hs)) (le_inf (heTup0 f) (heTup0 g))
      have heTup_sum : ∑ f : Fin (m + 1) → Fin n, eTup f = b :=
        sum_piFin_inf'_eq m p hp0 hpb hp_sum hp_disj
      have hp_eq_fiber : ∀ s (k : Fin n),
          p s k = ∑ f ∈ Finset.univ.filter (fun f : Fin (m + 1) → Fin n ↦ f s = k),
            eTup f := fun s k ↦ by
        have heq := eq_sum_inf_of_sum_eq_of_pairwise_disjoint (s := Finset.univ) (v := eTup)
          (u := p s k) (fun f _ ↦ heTup0 f) (fun f _ g _ ↦ heTup_disj f g) heTup_sum
          (hp0 s k) (hpb s k)
        have hterm : ∀ f : Fin (m + 1) → Fin n,
            p s k ⊓ eTup f = if f s = k then eTup f else 0 := fun f ↦ by
          split_ifs with hfs
          · exact hfs ▸ inf_eq_right.mpr (heTup_le f s)
          · exact le_antisymm ((inf_le_inf_left _ (heTup_le f s)).trans_eq
              (hp_disj s k (f s) (Ne.symm hfs))) (le_inf (hp0 s k) (heTup0 f))
        rw [heq]
        simp_rw [hterm]
        exact (Finset.sum_filter (fun f ↦ f s = k) eTup).symm
      let equiv := Fintype.equivFin (Fin (m + 1) → Fin n)
      let M : ℕ := Fintype.card (Fin (m + 1) → Fin n)
      let e : Fin M → E := fun i ↦ eTup (equiv.symm i)
      let α : Fin (m + 1) → Fin M → ℝ := fun s i ↦ ((equiv.symm i s : ℕ) : ℝ) / (n : ℝ)
      refine ⟨M, e, α, fun i ↦ heTup0 (equiv.symm i),
        fun i j hij ↦ heTup_disj _ _ (equiv.symm.injective.ne hij), fun s i ↦ by positivity,
        fun s ↦ ?_⟩
      let x_s : E := ∑ k : Fin n, (((k : ℕ) : ℝ) / (n : ℝ)) • p s k
      have hx_eq : x_s = ∑ i : Fin M, α s i • e i := by
        have hswap : x_s = ∑ f : Fin (m + 1) → Fin n, (((f s : ℕ) : ℝ) / (n : ℝ)) • eTup f := by
          calc x_s = ∑ k : Fin n, ∑ f ∈ Finset.univ.filter (fun f : Fin (m + 1) → Fin n ↦ f s = k),
                  (((f s : ℕ) : ℝ) / (n : ℝ)) • eTup f :=
                Finset.sum_congr rfl fun k _ ↦ by
                  rw [hp_eq_fiber s k, Finset.smul_sum]
                  exact Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
            _ = ∑ f : Fin (m + 1) → Fin n, (((f s : ℕ) : ℝ) / (n : ℝ)) • eTup f :=
                Finset.sum_fiberwise_of_maps_to (fun f _ ↦ Finset.mem_univ (f s)) _
        rw [hswap]
        exact (Fintype.sum_equiv equiv.symm (fun i ↦ α s i • e i) _ fun _ ↦ rfl).symm
      have hds_le_b : d s ≤ b := Finset.single_le_sum (fun t _ ↦ hd t) (Finset.mem_univ s)
      have hds_proj : d s = ∑ k : Fin n, principalBandProj (hp0 s k) (d s) := by
        have hP := hP_sum s (fun k ↦ (hq_comp s k).1)
        conv_lhs =>
          rw [← principalBandProj_eq_self_of_le hb (hd s) hds_le_b, hP, sum_apply,
            ← Fin.sum_univ_eq_sum_range (f := fun k ↦ principalBandProj (hq_comp s k).1 (d s))]
      have hlower : ∀ k : Fin n,
          (((k : ℕ) : ℝ) / (n : ℝ)) • p s k ≤ principalBandProj (hp0 s k) (d s) := fun k ↦ by
        rcases eq_or_ne (k : ℕ) 0 with hk0 | hk0
        · simp [hk0, principalBandProj_nonneg (hp0 s k) (hd s)]
        · have h1 := smul_principalBandProj_le_of_le_posPart hb (hp0 s k)
            (((k : ℕ) : ℝ) / (n : ℝ)) (hq_le_c s k.val k.isLt hk0)
          rwa [principalBandProj_apply_of_isComponent (hp_comp s k)] at h1
      have hupper : ∀ k : Fin n, principalBandProj (hp0 s k) (d s) ≤
          ((((k : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ)) • p s k := fun k ↦ by
        by_cases hk1 : (k : ℕ) + 1 < n
        · have h1 := principalBandProj_le_smul_of_le_sub_posPart hb (hp0 s k)
            ((((k : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ)) (hq_le_bc s k.val hk1)
          rwa [principalBandProj_apply_of_isComponent (hp_comp s k)] at h1
        · have hkeq : (k : ℕ) + 1 = n := by omega
          rw [hkeq, div_self hn_real.ne', one_smul]
          have hmono : Monotone (principalBandProj (hp0 s k)) := fun u v huv ↦ sub_nonneg.mp
            (by rw [← map_sub]; exact principalBandProj_nonneg (hp0 s k) (sub_nonneg.mpr huv))
          exact (hmono hds_le_b).trans_eq (principalBandProj_apply_of_isComponent (hp_comp s k))
      have hx_le_ds : x_s ≤ d s := hds_proj ▸ Finset.sum_le_sum fun k _ ↦ hlower k
      have hds_le_x : d s ≤ x_s + (1 / (n : ℝ)) • b := by
        have hsum_add : x_s + (1 / (n : ℝ)) • b =
            ∑ k : Fin n, ((((k : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ)) • p s k := by
          rw [← hp_sum s, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← add_smul]; congr 1; push_cast; ring
        rw [hds_proj, hsum_add]
        exact Finset.sum_le_sum fun k _ ↦ hupper k
      rw [← hx_eq]
      calc ‖d s - x_s‖ ≤ ‖(1 / (n : ℝ)) • b‖ :=
            norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr hx_le_ds) (sub_le_iff_le_add'.mpr hds_le_x)
        _ = (1 / (n : ℝ)) * ‖b‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ < ε := hbound_eps

end SimultaneousApproximation

end BanachLattice

end
