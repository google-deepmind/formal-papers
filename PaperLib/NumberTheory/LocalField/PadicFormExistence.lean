/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LocalField.PadicVolumeMeasure

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.Separation.Hausdorff

/-!
# Polydisc Decomposition and Existence of Top-Forms and Volume Measures

Let $K$ be a nonarchimedean local field with valuation ring $\mathcal{O}_K$ and finite residue
field $\kappa_K$ of cardinality $q = \lvert \kappa_K \rvert$. Building on the pullback volume
measures and local change-of-variables results in
`PaperLib.NumberTheory.LocalField.PadicVolumeMeasure`, this module proves Serre's 1965
polydisc decomposition and existence theorems for compact Hausdorff $p$-adic analytic $n$-manifolds
over $K$ under standard Lean axioms:

1. **Compact chart-ball partitions**:
   Every compact Hausdorff $p$-adic analytic $n$-manifold admits a finite pairwise disjoint clopen
   cover by chart balls (`PaperLib.LocalField.exists_chartBall_partition_of_compact`).
2. **Polydisc decomposition (`PaperLib.LocalField.AnalyticManifoldIso.exists_disjointPolydisc`)**:
   Every nonempty compact Hausdorff $p$-adic analytic $n$-manifold $X$ over $K$ is $p$-adic
   analytically isomorphic to $r \cdot \mathcal{O}_K^n = \mathrm{DisjointPolydisc}\ K\ r\ n$
   for some $r \ge 1$ (`PaperLib.LocalField.isoDisjointPolydiscOfPartition`).
3. **Existence of nowhere vanishing top-forms and volume measures**:
   Every compact Hausdorff $p$-adic analytic $n$-manifold $X$ (including the empty manifold)
   admits a nowhere vanishing analytic $n$-form
   (`PaperLib.LocalField.exists_nowhereVanishingAnalyticForm`), and every such form $\omega$ admits
   a glued Borel volume measure (`PaperLib.LocalField.exists_analyticVolumeMeasure`).

## Main definitions

* `PaperLib.LocalField.isoDisjointPolydiscOfPartition`: analytic isomorphism onto
  `DisjointPolydisc` induced by a finite chart-ball partition.

## Main results

* `PaperLib.LocalField.exists_chartBall_partition_of_compact`: finite disjoint clopen chart-ball
  partition of a compact Hausdorff $p$-adic analytic manifold.
* `PaperLib.LocalField.isoDisjointPolydiscOfPartition_fst_of_mem`,
  `PaperLib.LocalField.isoDisjointPolydiscOfPartition_symm_mem`,
  `PaperLib.LocalField.isoDisjointPolydiscOfPartition_image_chartBall`: specification lemmas for
  `isoDisjointPolydiscOfPartition`.
* `PaperLib.LocalField.AnalyticManifoldIso.exists_disjointPolydisc`: every nonempty compact
  Hausdorff $p$-adic analytic $n$-manifold is isomorphic to `DisjointPolydisc K r n` for some
  `r ≥ 1`.
* `PaperLib.LocalField.exists_nowhereVanishingAnalyticForm`: existence of nowhere vanishing
  analytic $n$-forms on compact Hausdorff $p$-adic analytic $n$-manifolds.
* `PaperLib.LocalField.exists_partition_abs_const_on_disjointPolydisc`: finite partition of each
  polydisc component on which the form coefficient has constant normalized absolute value.
* `PaperLib.LocalField.exists_analyticVolumeMeasure`: existence of an associated
  `AnalyticVolumeMeasure`.

## References

* [S. Bosch, U. Güntzer, and R. Remmert, *Non-Archimedean Analysis: A Systematic Approach to Rigid
  Analytic Geometry*][bosch-guntzer-remmert] (1984), Grundlehren der mathematischen Wissenschaften
  261, Ch. 5, ISBN 3-540-12546-9.
* [J. W. S. Cassels, *Local Fields*][cassels1986local] (1986), London Mathematical Society Student
  Texts, Ch. 2–3, doi:10.1017/cbo9781139171885.
* Patrick Erik Bradley, Ángel Morán Ledezma, *Hearing the Serre invariant of a compact $p$-adic
  analytic manifold*, arXiv:2511.20631 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel OpenPartialHomeomorph
open scoped ENNReal Manifold NNReal Pointwise WithZero

namespace PaperLib.LocalField

open UnitaryDoubling

universe u v w

/-! ### 1. Compact Chart-Ball Partitions Without Measurability -/

section ChartBallPartition

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Every compact Hausdorff manifold `X` charted over `Fin n → K` admits a finite partition into
pairwise disjoint images `(e k).symm '' coordBall K n (a k) (m k)` of coordinate balls inside
atlas charts `e k`. -/
theorem exists_chartBall_partition_of_compact (n : ℕ) (X : Type v)
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace (Fin n → K) X] :
    ∃ (N : ℕ) (e : Fin N → OpenPartialHomeomorph X (Fin n → K))
      (a : Fin N → Fin n → K) (m : Fin N → ℤ),
      (∀ k : Fin N, e k ∈ atlas (Fin n → K) X) ∧
      (∀ k : Fin N, coordBall K n (a k) (m k) ⊆ (e k).target) ∧
      Pairwise (Function.onFun Disjoint fun k : Fin N ↦ (e k).symm '' coordBall K n (a k) (m k)) ∧
      (⋃ k : Fin N, (e k).symm '' coordBall K n (a k) (m k)) = Set.univ := by
  classical
  have hpt : ∀ x : X,
      ∃ m : ℤ, coordBall K n (chartAt (Fin n → K) x x) m ⊆ (chartAt (Fin n → K) x).target := by
    intro x
    let e := chartAt (Fin n → K) x
    obtain ⟨m, _, hm⟩ :=
      exists_coordBall_subset_of_isOpen K e.open_target (e.map_source (mem_chart_source _ x)) 0
    exact ⟨m, hm⟩
  choose mx hmx_sub using hpt
  let V : X → Set X := fun x ↦
    (chartAt (Fin n → K) x).symm '' coordBall K n (chartAt (Fin n → K) x x) (mx x)
  have hV_open : ∀ x : X, IsOpen (V x) := fun x ↦ by
    let e := chartAt (Fin n → K) x
    have heq : V x = e.source ∩ e ⁻¹' coordBall K n (e x) (mx x) := by
      ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨z, hz, rfl⟩
        have hzt : z ∈ e.target := hmx_sub x hz
        refine ⟨e.map_target hzt, ?_⟩
        rw [mem_preimage, e.right_inv hzt]
        exact hz
      · rintro ⟨hy1, hy2⟩
        exact ⟨e y, hy2, e.left_inv hy1⟩
    rw [heq]
    exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source
      (isClopen_coordBall K n (e x) (mx x)).isOpen
  have hV_clopen : ∀ x : X, IsClopen (V x) := fun x ↦ by
    refine ⟨IsCompact.isClosed ?_, hV_open x⟩
    let e := chartAt (Fin n → K) x
    exact (isCompact_coordBall K n (e x) (mx x)).image_of_continuousOn
      (e.continuousOn_invFun.mono (hmx_sub x))
  have hcover : Set.univ ⊆ ⋃ x : X, V x := fun y _ ↦ mem_iUnion.mpr ⟨y, by
    refine ⟨chartAt (Fin n → K) y y, (mem_coordBall_iff K).mpr fun _ ↦ by simp, ?_⟩
    exact (chartAt (Fin n → K) y).left_inv (mem_chart_source _ y)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hV_open hcover
  let M := s.card
  let xs : Fin M → X := fun i ↦ (s.equivFin.symm i).val
  have hxs_union : (⋃ i : Fin M, V (xs i)) = Set.univ := by
    refine eq_univ_iff_forall.mpr fun y ↦ ?_
    have hy : y ∈ ⋃ x ∈ s, V x := hs (mem_univ y)
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp hy
    refine mem_iUnion.mpr ⟨s.equivFin ⟨x, hx⟩, ?_⟩
    simpa [xs] using hxy
  let D : Fin M → Set X := fun i ↦ V (xs i) \ ⋃ j : Fin M, ⋃ (_ : j.val < i.val), V (xs j)
  have hD_disj : Pairwise (Function.onFun Disjoint D) := fun i j hij ↦ by
    rw [Function.onFun, disjoint_left]
    intro y hyi hyj
    rcases lt_trichotomy i.val j.val with hlt | heq | hlt
    · exact hyj.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hlt, hyi.1⟩⟩)
    · exact absurd (Fin.ext heq) hij
    · exact hyi.2 (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hlt, hyj.1⟩⟩)
  have hD_union : (⋃ i : Fin M, D i) = Set.univ := by
    refine eq_univ_iff_forall.mpr fun y ↦ ?_
    have hy : ∃ i : Fin M, y ∈ V (xs i) := mem_iUnion.mp (hxs_union.symm ▸ mem_univ y)
    let S := Finset.univ.filter (fun i : Fin M ↦ y ∈ V (xs i))
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hy
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i₀, hi₀, hi₀min⟩ := S.exists_min_image Fin.val hSne
    refine mem_iUnion.mpr ⟨i₀, (Finset.mem_filter.mp hi₀).2, ?_⟩
    intro hy_prev
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hy_prev
    have hj_le := hi₀min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyj⟩)
    omega
  have hD_clopen : ∀ i : Fin M, IsClopen (D i) := fun i ↦ by
    have hU := isClopen_iUnion_of_finite fun j : Fin M ↦
      isClopen_iUnion_of_finite fun _ : j.val < i.val ↦ hV_clopen (xs j)
    exact ⟨(hV_clopen (xs i)).1.sdiff hU.2, (hV_clopen (xs i)).2.sdiff hU.1⟩
  have hD_sub : ∀ i : Fin M, D i ⊆ (chartAt (Fin n → K) (xs i)).source := fun i y hy ↦ by
    obtain ⟨z, hz, rfl⟩ := hy.1
    exact (chartAt (Fin n → K) (xs i)).map_target (hmx_sub (xs i) hz)
  have hU_part : ∀ i : Fin M, ∃ S : Finset ((Fin n → K) × ℤ),
      (∀ p ∈ S, mx (xs i) ≤ p.2) ∧
      (S : Set ((Fin n → K) × ℤ)).PairwiseDisjoint (fun p ↦ coordBall K n p.1 p.2) ∧
      chartAt (Fin n → K) (xs i) '' D i = ⋃ p ∈ S, coordBall K n p.1 p.2 := fun i ↦ by
    let e := chartAt (Fin n → K) (xs i)
    have hUc : IsCompact (e '' D i) :=
      ((hD_clopen i).isClosed.isCompact).image_of_continuousOn
        (e.continuousOn_toFun.mono (hD_sub i))
    have hUo : IsOpen (e '' D i) := by
      have heq : e '' D i = e.target ∩ e.symm ⁻¹' D i := by
        ext z
        refine ⟨?_, ?_⟩
        · rintro ⟨y, hy, rfl⟩
          refine ⟨e.map_source (hD_sub i hy), ?_⟩
          rw [mem_preimage, e.left_inv (hD_sub i hy)]
          exact hy
        · rintro ⟨hz1, hz2⟩
          exact ⟨e.symm z, hz2, e.right_inv hz1⟩
      rw [heq]
      exact e.continuousOn_invFun.isOpen_inter_preimage e.open_target (hD_clopen i).isOpen
    exact exists_finset_coordBall_partition_of_isCompact_isOpen K hUc hUo (mx (xs i))
  choose Si _ hSi_disj hSi_union using hU_part
  let idxType := Σ i : Fin M, Si i
  let N := Fintype.card idxType
  let eqv : Fin N ≃ idxType := (Fintype.equivFin idxType).symm
  let e : Fin N → OpenPartialHomeomorph X (Fin n → K) := fun k ↦
    chartAt (Fin n → K) (xs (eqv k).1)
  let a : Fin N → Fin n → K := fun k ↦ (eqv k).2.val.1
  let m : Fin N → ℤ := fun k ↦ (eqv k).2.val.2
  have hk_ball_sub : ∀ k : Fin N,
      coordBall K n (a k) (m k) ⊆
        coordBall K n (chartAt (Fin n → K) (xs (eqv k).1) (xs (eqv k).1))
          (mx (xs (eqv k).1)) := by
    intro k
    let i := (eqv k).1
    let p := (eqv k).2
    have hp_sub : coordBall K n p.val.1 p.val.2 ⊆ chartAt (Fin n → K) (xs i) '' D i := by
      rw [hSi_union i]
      exact subset_biUnion_of_mem (u := fun q : (Fin n → K) × ℤ ↦ coordBall K n q.1 q.2)
        (Finset.mem_coe.mpr p.property)
    intro z hz
    obtain ⟨y, hyD, hyz⟩ := hp_sub hz
    obtain ⟨w, hw, hwy⟩ := hyD.1
    have hw_eq : w = z := by
      have := congrArg (chartAt (Fin n → K) (xs i)) hwy
      rwa [(chartAt (Fin n → K) (xs i)).right_inv (hmx_sub (xs i) hw), hyz] at this
    rwa [← hw_eq]
  have hk_tgt : ∀ k : Fin N, coordBall K n (a k) (m k) ⊆ (e k).target := fun k z hz ↦
    hmx_sub (xs (eqv k).1) (hk_ball_sub k hz)
  have hk_disj :
      Pairwise (Function.onFun Disjoint
        fun k : Fin N ↦ (e k).symm '' coordBall K n (a k) (m k)) := by
    intro k₁ k₂ hk
    have hne : eqv k₁ ≠ eqv k₂ := eqv.injective.ne hk
    by_cases hi : (eqv k₁).1 = (eqv k₂).1
    · let i := (eqv k₁).1
      have hp_ne : (eqv k₁).2.val ≠ (eqv k₂).2.val := fun hp ↦ hne <| by
        rcases h₁ : eqv k₁ with ⟨i₁, p₁⟩
        rcases h₂ : eqv k₂ with ⟨i₂, p₂⟩
        rw [h₁, h₂] at hi hp
        dsimp only at hi hp
        subst hi
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hp))
      have hmem₂ : (eqv k₂).2.val ∈ Si i := by
        rw [show i = (eqv k₂).1 from hi]
        exact (eqv k₂).2.property
      have hdisj_b := hSi_disj i (Finset.mem_coe.mpr (eqv k₁).2.property)
        (Finset.mem_coe.mpr hmem₂) hp_ne
      rw [Function.onFun, disjoint_left]
      rintro y ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heqz⟩
      have hz_eq : z₁ = z₂ := by
        have := congrArg (e k₁) heqz
        have h1 : (e k₁) ((e k₁).symm z₁) = z₁ := (e k₁).right_inv (hk_tgt k₁ hz₁)
        have h2 : (e k₁) ((e k₂).symm z₂) = z₂ := by
          change (chartAt (Fin n → K) (xs (eqv k₁).1))
            ((chartAt (Fin n → K) (xs (eqv k₂).1)).symm z₂) = z₂
          rw [← hi]
          exact (e k₁).right_inv (by
            change z₂ ∈ (chartAt (Fin n → K) (xs (eqv k₁).1)).target
            rw [hi]
            exact hk_tgt k₂ hz₂)
        exact (h2.symm.trans (this.trans h1)).symm
      subst hz_eq
      exact hdisj_b.notMem_of_mem_left hz₁ hz₂
    · have hsub₁ : (e k₁).symm '' coordBall K n (a k₁) (m k₁) ⊆ D (eqv k₁).1 := by
        rintro y ⟨z, hz, rfl⟩
        have hz_im : z ∈ chartAt (Fin n → K) (xs (eqv k₁).1) '' D (eqv k₁).1 := by
          rw [hSi_union (eqv k₁).1]
          exact subset_biUnion_of_mem (u := fun q : (Fin n → K) × ℤ ↦ coordBall K n q.1 q.2)
            (Finset.mem_coe.mpr (eqv k₁).2.property) hz
        obtain ⟨y', hy'D, hy'z⟩ := hz_im
        rwa [← hy'z, (chartAt (Fin n → K) (xs (eqv k₁).1)).left_inv (hD_sub (eqv k₁).1 hy'D)]
      have hsub₂ : (e k₂).symm '' coordBall K n (a k₂) (m k₂) ⊆ D (eqv k₂).1 := by
        rintro y ⟨z, hz, rfl⟩
        have hz_im : z ∈ chartAt (Fin n → K) (xs (eqv k₂).1) '' D (eqv k₂).1 := by
          rw [hSi_union (eqv k₂).1]
          exact subset_biUnion_of_mem (u := fun q : (Fin n → K) × ℤ ↦ coordBall K n q.1 q.2)
            (Finset.mem_coe.mpr (eqv k₂).2.property) hz
        obtain ⟨y', hy'D, hy'z⟩ := hz_im
        rwa [← hy'z, (chartAt (Fin n → K) (xs (eqv k₂).1)).left_inv (hD_sub (eqv k₂).1 hy'D)]
      exact (hD_disj hi).mono hsub₁ hsub₂
  have hk_union : (⋃ k : Fin N, (e k).symm '' coordBall K n (a k) (m k)) = Set.univ := by
    refine eq_univ_iff_forall.mpr fun y ↦ ?_
    have hy : y ∈ ⋃ i : Fin M, D i := hD_union ▸ mem_univ y
    obtain ⟨i, hyD⟩ := mem_iUnion.mp hy
    have heyi : chartAt (Fin n → K) (xs i) y ∈
        ⋃ p ∈ Si i, coordBall K n p.1 p.2 := by
      rw [← hSi_union i]
      exact ⟨y, hyD, rfl⟩
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp heyi
    let k : Fin N := eqv.symm ⟨i, ⟨p, hp⟩⟩
    have hk_eq : eqv k = ⟨i, ⟨p, hp⟩⟩ := eqv.apply_symm_apply _
    refine mem_iUnion.mpr ⟨k, chartAt (Fin n → K) (xs i) y, ?_, ?_⟩
    · dsimp only [a, m]
      rw [hk_eq]
      exact hzp
    · simp only [k, e, Equiv.apply_symm_apply]
      exact (chartAt (Fin n → K) (xs i)).left_inv (hD_sub i hyD)
  exact ⟨N, e, a, m, fun k ↦ chart_mem_atlas _ _, hk_tgt, hk_disj, hk_union⟩

end ChartBallPartition

/-! ### 2. Disjoint Polydisc Decomposition and Existence of Top-Forms and Measures -/

section ClassificationAndExistence

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Given a finite pairwise disjoint partition of `X` into `N` chart-ball images inside
atlas charts `e`, construct a $p$-adic analytic isomorphism `X ≃ DisjointPolydisc K N n`
by rescaling each coordinate ball `coordBall K n (a k) (m k)` onto `coordBall K n 0 0`. -/
noncomputable def isoDisjointPolydiscOfPartition {n : ℕ} {X : Type v}
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)]
    {N : ℕ} (e : Fin N → OpenPartialHomeomorph X (Fin n → K))
    (a : Fin N → Fin n → K) (m : Fin N → ℤ)
    (he_atlas : ∀ k : Fin N, e k ∈ atlas (Fin n → K) X)
    (hk_tgt : ∀ k : Fin N, coordBall K n (a k) (m k) ⊆ (e k).target)
    (hk_disj :
      Pairwise (Function.onFun Disjoint fun k : Fin N ↦ (e k).symm '' coordBall K n (a k) (m k)))
    (hk_union : (⋃ k : Fin N, (e k).symm '' coordBall K n (a k) (m k)) = Set.univ) :
    AnalyticManifoldIso K n X (DisjointPolydisc K N n) := by
  classical
  let ϖ : Kˣ := Classical.choose (TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1))
  have hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1 :=
    Classical.choose_spec (TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1))
  let scaleFwd : Fin N → (Fin n → K) → (Fin n → K) := fun k z j ↦
    ((ϖ ^ (-m k) : Kˣ) : K) * (z j - a k j)
  let scaleInv : Fin N → (Fin n → K) → (Fin n → K) := fun k w j ↦
    a k j + ((ϖ ^ (m k) : Kˣ) : K) * w j
  have hmul_pow : ∀ (k : Fin N),
      ((ϖ ^ (m k) : Kˣ) : K) * ((ϖ ^ (-m k) : Kˣ) : K) = 1 := fun k ↦ by
    rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  have hmul_pow' : ∀ (k : Fin N),
      ((ϖ ^ (-m k) : Kˣ) : K) * ((ϖ ^ (m k) : Kˣ) : K) = 1 := fun k ↦ by
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  have hscale_left : ∀ k z, scaleInv k (scaleFwd k z) = z := fun k z ↦ by
    ext j
    dsimp only [scaleInv, scaleFwd]
    rw [← mul_assoc, hmul_pow, one_mul, add_sub_cancel]
  have hscale_right : ∀ k w, scaleFwd k (scaleInv k w) = w := fun k w ↦ by
    ext j
    dsimp only [scaleFwd, scaleInv]
    rw [add_sub_cancel_left, ← mul_assoc, hmul_pow', one_mul]
  have hfwd_mem : ∀ k {z}, z ∈ coordBall K n (a k) (m k) → ∀ j, scaleFwd k z j ∈ 𝒪[K] := by
    intro k z hz j
    have hmem := hz j
    rw [valBall_eq_smul_integer ((TauCeti.isUniformizer_def ϖ).mpr hϖ) (m k), mem_smul_set] at hmem
    obtain ⟨y, hy, hy_eq⟩ := hmem
    rw [smul_eq_mul, ← Units.val_zpow_eq_zpow_val] at hy_eq
    dsimp only [scaleFwd]
    rw [← hy_eq, ← mul_assoc, hmul_pow', one_mul]
    exact hy
  have hinv_mem : ∀ k {w}, w ∈ coordBall K n 0 0 → scaleInv k w ∈ coordBall K n (a k) (m k) := by
    intro k w hw j
    rw [coordBall_zero_zero, Set.mem_ofPred_eq] at hw
    rw [valBall_eq_smul_integer ((TauCeti.isUniformizer_def ϖ).mpr hϖ) (m k), mem_smul_set]
    refine ⟨w j, hw j, ?_⟩
    dsimp only [scaleInv]
    rw [smul_eq_mul, add_sub_cancel_left, Units.val_zpow_eq_zpow_val]
  let U : Fin N → Set X := fun k ↦ (e k).symm '' coordBall K n (a k) (m k)
  have hx_mem : ∀ x : X, ∃ k : Fin N, x ∈ U k := fun x ↦
    mem_iUnion.mp (hk_union ▸ mem_univ x)
  let idx : X → Fin N := fun x ↦ Classical.choose (hx_mem x)
  have hidx_mem : ∀ x : X, x ∈ U (idx x) := fun x ↦ Classical.choose_spec (hx_mem x)
  have hidx_eq : ∀ {x : X} {k : Fin N}, x ∈ U k → idx x = k := by
    intro x k hxk
    by_contra hne
    exact (hk_disj hne).notMem_of_mem_left (hidx_mem x) hxk
  have hx_src : ∀ {x : X} {k : Fin N}, x ∈ U k → x ∈ (e k).source := by
    rintro x k ⟨z, hz, rfl⟩
    exact (e k).map_target (hk_tgt k hz)
  have hx_ball : ∀ {x : X} {k : Fin N}, x ∈ U k → e k x ∈ coordBall K n (a k) (m k) := by
    rintro x k ⟨z, hz, rfl⟩
    rwa [(e k).right_inv (hk_tgt k hz)]
  let toFun : X → DisjointPolydisc K N n := fun x ↦
    (idx x, fun j ↦ ⟨scaleFwd (idx x) (e (idx x) x) j,
      hfwd_mem (idx x) (hx_ball (hidx_mem x)) j⟩)
  let invFun : DisjointPolydisc K N n → X := fun p ↦
    (e p.1).symm (scaleInv p.1 (fun j ↦ (p.2 j : K)))
  have hleft : Function.LeftInverse invFun toFun := fun x ↦ by
    dsimp only [invFun, toFun]
    have hinv_eq : (fun j ↦ ((scaleFwd (idx x) (e (idx x) x) j : K))) =
        scaleFwd (idx x) (e (idx x) x) := rfl
    rw [hinv_eq, hscale_left]
    exact (e (idx x)).left_inv (hx_src (hidx_mem x))
  have hright : Function.RightInverse invFun toFun := fun p ↦ by
    have hp_w : (fun j ↦ (p.2 j : K)) ∈ coordBall K n 0 0 := by
      rw [coordBall_zero_zero, Set.mem_ofPred_eq]
      exact fun j ↦ (p.2 j).property
    have hp_b : scaleInv p.1 (fun j ↦ (p.2 j : K)) ∈ coordBall K n (a p.1) (m p.1) :=
      hinv_mem p.1 hp_w
    have hp_U : invFun p ∈ U p.1 := ⟨scaleInv p.1 (fun j ↦ (p.2 j : K)), hp_b, rfl⟩
    have hidx_p : idx (invFun p) = p.1 := hidx_eq hp_U
    have he_p : e p.1 (invFun p) = scaleInv p.1 (fun j ↦ (p.2 j : K)) :=
      (e p.1).right_inv (hk_tgt p.1 hp_b)
    apply Prod.ext hidx_p
    ext j
    change scaleFwd (idx (invFun p)) (e (idx (invFun p)) (invFun p)) j = (p.2 j : K)
    rw [hidx_p, he_p, hscale_right]
  let eqv : X ≃ DisjointPolydisc K N n :=
    { toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright }
  have hcont_inv : Continuous invFun := by
    rw [continuous_iff_continuousAt]
    intro p
    let W : Set (DisjointPolydisc K N n) := {q | q.1 = p.1}
    have hW_open : IsOpen W := (isOpen_discrete {p.1}).preimage continuous_fst
    have hev : invFun =ᶠ[𝓝 p] fun q ↦ (e p.1).symm (scaleInv p.1 (fun j ↦ (q.2 j : K))) := by
      filter_upwards [hW_open.mem_nhds rfl] with q hq
      have hq' : q.1 = p.1 := hq
      dsimp only [invFun]
      rw [hq']
    refine ContinuousAt.congr ?_ hev.symm
    have hscale_cont : Continuous fun q : DisjointPolydisc K N n ↦
        scaleInv p.1 (fun j ↦ (q.2 j : K)) := by
      refine continuous_pi fun j ↦ continuous_const.add (continuous_const.mul ?_)
      exact continuous_subtypeVal.comp ((continuous_apply j).comp continuous_snd)
    have hp_tgt : scaleInv p.1 (fun j ↦ (p.2 j : K)) ∈ (e p.1).target := by
      refine hk_tgt p.1 (hinv_mem p.1 ?_)
      rw [coordBall_zero_zero, Set.mem_ofPred_eq]
      exact fun j ↦ (p.2 j).property
    exact ContinuousAt.comp
      (f := fun q : DisjointPolydisc K N n ↦ scaleInv p.1 (fun j ↦ (q.2 j : K)))
      ((e p.1).continuousOn_invFun.continuousAt ((e p.1).open_target.mem_nhds hp_tgt))
      hscale_cont.continuousAt
  have hcont_to : Continuous toFun :=
    (hcont_inv.homeoOfEquivCompactToT2 (f := eqv.symm)).symm.continuous
  have hU_open : ∀ k : Fin N, IsOpen (U k) := fun k ↦ by
    have heq : U k = (e k).source ∩ e k ⁻¹' coordBall K n (a k) (m k) := by
      ext x
      refine ⟨?_, ?_⟩
      · rintro ⟨z, hz, rfl⟩
        have hzt : z ∈ (e k).target := hk_tgt k hz
        refine ⟨(e k).map_target hzt, ?_⟩
        rw [mem_preimage, (e k).right_inv hzt]
        exact hz
      · rintro ⟨hx1, hx2⟩
        exact ⟨e k x, hx2, (e k).left_inv hx1⟩
    rw [heq]
    exact (e k).continuousOn_toFun.isOpen_inter_preimage (e k).open_source
      (isClopen_coordBall K n (a k) (m k)).isOpen
  let hHomeo : X ≃ₜ DisjointPolydisc K N n :=
    { toEquiv := eqv
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }
  refine AnalyticManifoldIso.ofHomeomorph hHomeo
    (fun c₁ hc₁ c₂ hc₂ ↦ ?_) (fun c₂ hc₂ c₁ hc₁ ↦ ?_)
  · rcases hc₂ with ⟨i, rfl⟩
    let V := c₁.target ∩ c₁.symm ⁻¹' U i
    have hV_open : IsOpen V :=
      c₁.continuousOn_invFun.isOpen_inter_preimage c₁.open_target (hU_open i)
    dsimp only [isPadicAnalyticOn_def]
    let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
    intro z hz
    have hzi_idx : idx (c₁.symm z) = i := by
      have hmem : toFun (c₁.symm z) ∈ (disjointPolydiscChart K N n i).source := hz.2
      rwa [disjointPolydiscChart_source] at hmem
    have hzi_U : c₁.symm z ∈ U i := hzi_idx ▸ hidx_mem (c₁.symm z)
    have hV_nhds : V ∈ @nhds (Fin n → K)
        (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ K) _ _).toUniformSpace.toTopologicalSpace z :=
      congrFun (congrArg (@nhds (Fin n → K)) (pi_normedTopologicalSpace_eq K n)) z ▸
        hV_open.mem_nhds ⟨hz.1, hzi_U⟩
    have htrans_ana : AnalyticAt K (scaleFwd i ∘ (c₁.symm ≫ₕ e i)) z := by
      have hcompat := ((mem_analyticGroupoid_iff K).mp
        (HasGroupoid.compatible hc₁ (he_atlas i))).1
      rw [isPadicAnalyticOn_iff] at hcompat
      have hz_trans : z ∈ (c₁.symm ≫ₕ e i).source := ⟨hz.1, hx_src hzi_U⟩
      have haff := isPadicAnalyticOn_affine K n
        (fun j ↦ -(((ϖ ^ (-m i) : Kˣ) : K) * a i j)) ((ϖ ^ (-m i) : Kˣ) : K)
      rw [isPadicAnalyticOn_iff] at haff
      have hfwd_eq : scaleFwd i = fun w j ↦
          -(((ϖ ^ (-m i) : Kˣ) : K) * a i j) + ((ϖ ^ (-m i) : Kˣ) : K) * w j := by
        ext w j
        dsimp only [scaleFwd]
        ring
      rw [hfwd_eq]
      exact (haff ((c₁.symm ≫ₕ e i) z) (mem_univ _)).comp (hcompat z hz_trans)
    refine htrans_ana.congr ?_
    filter_upwards [hV_nhds] with w hw
    have hwi_idx : idx (c₁.symm w) = i := hidx_eq hw.2
    ext j
    change scaleFwd i ((e i) (c₁.symm w)) j =
      disjointPolydiscChart K N n i (toFun (c₁.symm w)) j
    rw [disjointPolydiscChart_apply]
    change scaleFwd i ((e i) (c₁.symm w)) j =
      scaleFwd (idx (c₁.symm w)) (e (idx (c₁.symm w)) (c₁.symm w)) j
    rw [hwi_idx]
  · rcases hc₂ with ⟨i, rfl⟩
    let dom := (disjointPolydiscChart K N n i).target ∩
      (disjointPolydiscChart K N n i).symm ⁻¹' (hHomeo.symm ⁻¹' c₁.source)
    have hdom_open : IsOpen dom :=
      (disjointPolydiscChart K N n i).continuousOn_invFun.isOpen_inter_preimage
        (disjointPolydiscChart K N n i).open_target
        (hcont_inv.isOpen_preimage _ c₁.open_source)
    dsimp only [isPadicAnalyticOn_def]
    let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
    intro w hw
    have hdom_nhds : dom ∈ @nhds (Fin n → K)
        (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ K) _ _).toUniformSpace.toTopologicalSpace w :=
      congrFun (congrArg (@nhds (Fin n → K)) (pi_normedTopologicalSpace_eq K n)) w ▸
        hdom_open.mem_nhds hw
    have hinv_eq : ∀ u ∈ dom,
        (c₁ ∘ hHomeo.symm ∘ (disjointPolydiscChart K N n i).symm) u =
          ((e i).symm ≫ₕ c₁) (scaleInv i u) := fun u hu ↦ by
      have hu_ball : u ∈ coordBall K n 0 0 := (disjointPolydiscChart_target K N n i) ▸ hu.1
      have hcoord : (fun j : Fin n ↦
          (((disjointPolydiscChart K N n i).symm u).2 j : K)) = u :=
        funext fun j ↦ disjointPolydiscChart_symm_snd_of_mem K N n i hu_ball j
      change c₁ (invFun ((disjointPolydiscChart K N n i).symm u)) = c₁ ((e i).symm (scaleInv i u))
      dsimp only [invFun]
      rw [disjointPolydiscChart_symm_fst, hcoord]
    have hw_ball : w ∈ coordBall K n 0 0 := (disjointPolydiscChart_target K N n i) ▸ hw.1
    have hw_src : scaleInv i w ∈ ((e i).symm ≫ₕ c₁).source := by
      refine ⟨hk_tgt i (hinv_mem i hw_ball), ?_⟩
      have hcoord : (fun j : Fin n ↦
          (((disjointPolydiscChart K N n i).symm w).2 j : K)) = w :=
        funext fun j ↦ disjointPolydiscChart_symm_snd_of_mem K N n i hw_ball j
      have hmem : invFun ((disjointPolydiscChart K N n i).symm w) ∈ c₁.source := hw.2
      dsimp only [invFun] at hmem
      rwa [disjointPolydiscChart_symm_fst, hcoord] at hmem
    have hcompat := ((mem_analyticGroupoid_iff K).mp
      (HasGroupoid.compatible (he_atlas i) hc₁)).1
    rw [isPadicAnalyticOn_iff] at hcompat
    have haff := isPadicAnalyticOn_affine K n (a i) ((ϖ ^ (m i) : Kˣ) : K)
    rw [isPadicAnalyticOn_iff] at haff
    have hcomp : AnalyticAt K (((e i).symm ≫ₕ c₁) ∘ scaleInv i) w :=
      (hcompat (scaleInv i w) hw_src).comp (haff w (mem_univ _))
    refine hcomp.congr ?_
    filter_upwards [hdom_nhds] with u hu
    exact (hinv_eq u hu).symm

/-- Every point `p` of `DisjointPolydisc K N n` is mapped by the inverse of
`isoDisjointPolydiscOfPartition` into the `p.1`-th chart ball
`(e p.1).symm '' coordBall K n (a p.1) (m p.1)`. -/
theorem isoDisjointPolydiscOfPartition_symm_mem {n : ℕ} {X : Type v}
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)]
    {N : ℕ} (e : Fin N → OpenPartialHomeomorph X (Fin n → K))
    (a : Fin N → Fin n → K) (m : Fin N → ℤ)
    (he_atlas : ∀ k : Fin N, e k ∈ atlas (Fin n → K) X)
    (hk_tgt : ∀ k : Fin N, coordBall K n (a k) (m k) ⊆ (e k).target)
    (hk_disj :
      Pairwise (Function.onFun Disjoint fun k : Fin N ↦ (e k).symm '' coordBall K n (a k) (m k)))
    (hk_union : (⋃ k : Fin N, (e k).symm '' coordBall K n (a k) (m k)) = Set.univ)
    (p : DisjointPolydisc K N n) :
    (isoDisjointPolydiscOfPartition K e a m he_atlas hk_tgt hk_disj hk_union).toHomeomorph.symm p ∈
      (e p.1).symm '' coordBall K n (a p.1) (m p.1) := by
  unfold isoDisjointPolydiscOfPartition
  rw [AnalyticManifoldIso.ofHomeomorph_toHomeomorph]
  refine ⟨_, fun j ↦ ?_, rfl⟩
  have hϖ : TauCeti.normalizedValuation K
      (Classical.choose (TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1))) = .ofAdd 1 :=
    Classical.choose_spec (TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1))
  rw [valBall_eq_smul_integer ((TauCeti.isUniformizer_def _).mpr hϖ) (m p.1), mem_smul_set]
  refine ⟨(p.2 j : K), (p.2 j).property, ?_⟩
  change _ = a p.1 j + _ * (p.2 j : K) - a p.1 j
  rw [smul_eq_mul, add_sub_cancel_left, Units.val_zpow_eq_zpow_val]

/-- If `x` lies in the `k`-th chart ball `(e k).symm '' coordBall K n (a k) (m k)`, then
`isoDisjointPolydiscOfPartition` sends `x` into the `k`-th polydisc component. -/
theorem isoDisjointPolydiscOfPartition_fst_of_mem {n : ℕ} {X : Type v}
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)]
    {N : ℕ} (e : Fin N → OpenPartialHomeomorph X (Fin n → K))
    (a : Fin N → Fin n → K) (m : Fin N → ℤ)
    (he_atlas : ∀ k : Fin N, e k ∈ atlas (Fin n → K) X)
    (hk_tgt : ∀ k : Fin N, coordBall K n (a k) (m k) ⊆ (e k).target)
    (hk_disj :
      Pairwise (Function.onFun Disjoint fun k : Fin N ↦ (e k).symm '' coordBall K n (a k) (m k)))
    (hk_union : (⋃ k : Fin N, (e k).symm '' coordBall K n (a k) (m k)) = Set.univ)
    {k : Fin N} {x : X} (hx : x ∈ (e k).symm '' coordBall K n (a k) (m k)) :
    ((isoDisjointPolydiscOfPartition K e a m he_atlas hk_tgt hk_disj hk_union).toHomeomorph x).1 =
      k := by
  let f := isoDisjointPolydiscOfPartition K e a m he_atlas hk_tgt hk_disj hk_union
  have hmem : x ∈ (e (f.toHomeomorph x).1).symm ''
      coordBall K n (a (f.toHomeomorph x).1) (m (f.toHomeomorph x).1) := by
    have h := isoDisjointPolydiscOfPartition_symm_mem K e a m he_atlas hk_tgt hk_disj hk_union
      (f.toHomeomorph x)
    rwa [f.toHomeomorph.symm_apply_apply] at h
  by_contra hne
  exact (hk_disj hne).notMem_of_mem_left hmem hx

/-- `isoDisjointPolydiscOfPartition` maps the `k`-th chart ball
`(e k).symm '' coordBall K n (a k) (m k)` bijectively onto the `k`-th polydisc component
`(disjointPolydiscChart K N n k).source`. -/
theorem isoDisjointPolydiscOfPartition_image_chartBall {n : ℕ} {X : Type v}
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin n → K) X]
    [HasGroupoid X (analyticGroupoid K n)]
    {N : ℕ} (e : Fin N → OpenPartialHomeomorph X (Fin n → K))
    (a : Fin N → Fin n → K) (m : Fin N → ℤ)
    (he_atlas : ∀ k : Fin N, e k ∈ atlas (Fin n → K) X)
    (hk_tgt : ∀ k : Fin N, coordBall K n (a k) (m k) ⊆ (e k).target)
    (hk_disj :
      Pairwise (Function.onFun Disjoint fun k : Fin N ↦ (e k).symm '' coordBall K n (a k) (m k)))
    (hk_union : (⋃ k : Fin N, (e k).symm '' coordBall K n (a k) (m k)) = Set.univ)
    (k : Fin N) :
    (isoDisjointPolydiscOfPartition K e a m he_atlas hk_tgt hk_disj hk_union).toHomeomorph ''
        ((e k).symm '' coordBall K n (a k) (m k)) =
      (disjointPolydiscChart K N n k).source := by
  let f := isoDisjointPolydiscOfPartition K e a m he_atlas hk_tgt hk_disj hk_union
  ext p
  rw [disjointPolydiscChart_source, mem_image]
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact isoDisjointPolydiscOfPartition_fst_of_mem K e a m he_atlas hk_tgt hk_disj hk_union hx
  · refine ⟨f.toHomeomorph.symm p, ?_, f.toHomeomorph.apply_symm_apply p⟩
    have h := isoDisjointPolydiscOfPartition_symm_mem K e a m he_atlas hk_tgt hk_disj hk_union p
    have hp' : p.1 = k := hp
    rwa [hp'] at h

/-- **Serre's 1965 classification (existence):** Every nonempty compact Hausdorff $p$-adic analytic
$n$-manifold `X` over `K` is $p$-adic analytically isomorphic to `DisjointPolydisc K r n` for some
`r ≥ 1`. -/
theorem AnalyticManifoldIso.exists_disjointPolydisc (n : ℕ) (X : Type v)
    [Nonempty X] [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)] :
    ∃ r : ℕ, 1 ≤ r ∧ Nonempty (AnalyticManifoldIso K n X (DisjointPolydisc K r n)) := by
  obtain ⟨N, e, a, m, he_atlas, hk_tgt, hk_disj, hk_union⟩ :=
    exists_chartBall_partition_of_compact K n X
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨k₀, _⟩ := mem_iUnion.mp (hk_union ▸ mem_univ x₀)
  exact ⟨N, Nat.succ_le_of_lt (Fin.pos k₀),
    ⟨isoDisjointPolydiscOfPartition K e a m he_atlas hk_tgt hk_disj hk_union⟩⟩

private theorem pullbackTopForm_symm_coeff {n : ℕ} {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → K) X] [ChartedSpace (Fin n → K) Y]
    [HasGroupoid X (analyticGroupoid K n)] [HasGroupoid Y (analyticGroupoid K n)]
    (f : AnalyticManifoldIso K n X Y) (g : AnalyticManifoldIso K n Y X)
    (hg : g.toEquiv = f.toEquiv.symm)
    (ω : NowhereVanishingAnalyticForm K n X)
    {e : OpenPartialHomeomorph X (Fin n → K)} (he : e ∈ atlas (Fin n → K) X)
    {z : Fin n → K} (hz : z ∈ e.target) :
    (pullbackTopForm f (pullbackTopForm g ω)).coeff e z = ω.coeff e z := by
  rw [pullbackTopForm_coeff]
  dsimp only
  let y : Y := f.toEquiv (e.symm z)
  let c := chartAt (Fin n → K) y
  have hc_atlas : c ∈ atlas (Fin n → K) Y := chart_mem_atlas (Fin n → K) y
  have hy_src : y ∈ c.source := mem_chart_source (Fin n → K) y
  rw [pullbackTopForm_coeff]
  dsimp only
  have hc_inv : c.symm (c y) = y := c.left_inv hy_src
  have hfy : g.toEquiv (c.symm (c y)) = e.symm z := by
    rw [hg, hc_inv]
    exact f.toEquiv.symm_apply_apply (e.symm z)
  let x' : X := e.symm z
  let e' := chartAt (Fin n → K) x'
  have he'_atlas : e' ∈ atlas (Fin n → K) X := chart_mem_atlas (Fin n → K) x'
  have hx'_src : x' ∈ e'.source := mem_chart_source (Fin n → K) x'
  let φ₁ : (Fin n → K) → (Fin n → K) := c ∘ f.toEquiv ∘ e.symm
  let φ₂ : (Fin n → K) → (Fin n → K) := e' ∘ g.toEquiv ∘ c.symm
  let ψ : (Fin n → K) → (Fin n → K) := e.symm ≫ₕ e'
  let V := (e.target ∩ e.symm ⁻¹' (f.toEquiv ⁻¹' c.source)) ∩ (e.target ∩ e.symm ⁻¹' e'.source)
  have hV_open : IsOpen V :=
    (e.continuousOn_invFun.isOpen_inter_preimage e.open_target
      (f.continuous_toFun.isOpen_preimage _ c.open_source)).inter
      (e.continuousOn_invFun.isOpen_inter_preimage e.open_target e'.open_source)
  have hV_nhds : V ∈ 𝓝 z := hV_open.mem_nhds ⟨⟨hz, hy_src⟩, ⟨hz, hx'_src⟩⟩
  have hev : ψ =ᶠ[𝓝 z] φ₂ ∘ φ₁ := by
    filter_upwards [hV_nhds] with w hw
    have hw_c : f.toEquiv (e.symm w) ∈ c.source := hw.1.2
    simp only [ψ, φ₂, φ₁, Function.comp_apply, trans_apply, c.left_inv hw_c, hg]
    exact congrArg e' (f.toEquiv.symm_apply_apply (e.symm w)).symm
  have hφ₁_ana :
      let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
      AnalyticAt K φ₁ z := by
    have hf_ana := AnalyticManifoldIso.analyticOn_chart f e he c hc_atlas
    rw [isPadicAnalyticOn_iff] at hf_ana
    exact hf_ana z ⟨hz, hy_src⟩
  have hφ₂_ana :
      let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
      AnalyticAt K φ₂ (φ₁ z) := by
    have hf_ana := AnalyticManifoldIso.analyticOn_chart g c hc_atlas e' he'_atlas
    rw [isPadicAnalyticOn_iff] at hf_ana
    refine hf_ana (c y) ⟨c.map_source hy_src, ?_⟩
    change g.toEquiv (c.symm (c y)) ∈ e'.source
    rw [hfy]
    exact hx'_src
  have hdet_comp := jacobianDet_comp_of_eventuallyEq hφ₂_ana hφ₁_ana hev
  have hz_ψ : z ∈ (e.symm ≫ₕ e').source := ⟨hz, hx'_src⟩
  have hcoc := ω.cocycle e he e' he'_atlas z hz_ψ
  have hcy_eq : (e.symm ≫ₕ e') z = e' x' := rfl
  rw [hfy, mul_assoc]
  let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  change ω.coeff e' (e' x') *
      ((fderiv K φ₂ (φ₁ z)).toMatrix'.det * (fderiv K φ₁ z).toMatrix'.det) =
    ω.coeff e z
  rw [← hdet_comp, ← hcy_eq, ← hcoc]

/-- **Serre's 1965 theorem (existence of top-forms):** Every compact Hausdorff $p$-adic analytic
$n$-manifold `X` over `K` admits a nowhere vanishing analytic differential $n$-form. -/
theorem exists_nowhereVanishingAnalyticForm (n : ℕ) (X : Type v)
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)] :
    Nonempty (NowhereVanishingAnalyticForm K n X) := by
  rcases isEmpty_or_nonempty X with hemp | hne
  · refine ⟨⟨fun _ _ ↦ 1, fun _ _ ↦ ?_, fun _ _ _ _ ↦ one_ne_zero, fun e₁ _ _ _ z _hz ↦ ?_⟩⟩
    · let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
      exact analyticOnNhd_const
    · exact (IsEmpty.false (e₁.symm z)).elim
  · obtain ⟨r, _, ⟨f⟩⟩ := AnalyticManifoldIso.exists_disjointPolydisc K n X
    exact ⟨pullbackTopForm f (disjointPolydiscTopForm K r n)⟩

/-- Given a nowhere vanishing analytic $n$-form `ω` on `DisjointPolydisc K r n` and component `i`,
there is a finite pairwise disjoint partition of `coordBall K n 0 0` into coordinate balls on
each of which the normalized absolute value of `ω`'s coefficient in chart `i` is constant of the
form `(Nat.card 𝓀[K]) ^ (-c)`. -/
theorem exists_partition_abs_const_on_disjointPolydisc (r n : ℕ)
    (ω : NowhereVanishingAnalyticForm K n (DisjointPolydisc K r n)) (i : Fin r) :
    ∃ S : Finset ((Fin n → K) × ℤ),
      (S : Set ((Fin n → K) × ℤ)).PairwiseDisjoint (fun p ↦ coordBall K n p.1 p.2) ∧
      (⋃ p ∈ S, coordBall K n p.1 p.2) = coordBall K n 0 0 ∧
      ∀ p ∈ S, ∃ c : ℤ, ∀ z ∈ coordBall K n p.1 p.2,
        TauCeti.normalizedAbsoluteValue K (ω.coeff (disjointPolydiscChart K r n i) z) =
          (Nat.card 𝓀[K] : ℚ≥0) ^ (-c) := by
  classical
  let e := disjointPolydiscChart K r n i
  have he : e ∈ atlas (Fin n → K) (DisjointPolydisc K r n) := ⟨i, rfl⟩
  have hpt : ∀ z : coordBall K n 0 0, ∃ m : ℤ, 0 ≤ m ∧
      ∀ w ∈ coordBall K n z.val m,
        TauCeti.normalizedAbsoluteValue K (ω.coeff e w) =
          TauCeti.normalizedAbsoluteValue K (ω.coeff e z.val) := fun z ↦ by
    have hz_tgt : z.val ∈ e.target := by
      dsimp only [e]
      rw [disjointPolydiscChart_target]
      exact z.property
    obtain ⟨m₀, hm₀⟩ := analyticAt_abs_const_on_coordBall K
      (ω.analyticOn_coeff e he z.val hz_tgt) (ω.coeff_ne_zero e he z.val hz_tgt)
    refine ⟨max m₀ 0, le_max_right _ _, fun w hw ↦ hm₀ w fun j ↦ ?_⟩
    exact valBall_antitone (le_max_left m₀ 0) (hw j)
  choose mz hmz_ge hmz_const using hpt
  have hcov : coordBall K n 0 0 ⊆ ⋃ z : coordBall K n 0 0, coordBall K n z.val (mz z) := fun w hw ↦
    mem_iUnion.mpr ⟨⟨w, hw⟩, (mem_coordBall_iff K).mpr fun _ ↦ by simp⟩
  obtain ⟨t, ht⟩ := (isCompact_coordBall K n 0 0).elim_finite_subcover
    (fun z : coordBall K n 0 0 ↦ coordBall K n z.val (mz z))
    (fun z ↦ (isClopen_coordBall K n z.val (mz z)).isOpen) hcov
  let M : ℤ := (t.sup fun z ↦ (mz z).toNat : ℕ)
  have hM_ge : ∀ z ∈ t, mz z ≤ M := fun z hz ↦ by
    have hle : (mz z).toNat ≤ t.sup fun z ↦ (mz z).toNat :=
      Finset.le_sup (f := fun z ↦ (mz z).toNat) hz
    have h0 := hmz_ge z
    dsimp only [M]
    omega
  obtain ⟨S, hS_ge, hS_disj, hS_union⟩ := exists_finset_coordBall_partition_of_isCompact_isOpen K
    (isCompact_coordBall K n 0 0) (isClopen_coordBall K n 0 0).isOpen M
  refine ⟨S, hS_disj, hS_union.symm, fun p hpS ↦ ?_⟩
  have hp1_in : p.1 ∈ coordBall K n 0 0 := by
    rw [hS_union]
    exact mem_biUnion hpS ((mem_coordBall_iff K).mpr fun _ ↦ by simp)
  obtain ⟨z, hzt, hpz⟩ := mem_iUnion₂.mp (ht hp1_in)
  have hp_sub : coordBall K n p.1 p.2 ⊆ coordBall K n z.val (mz z) := by
    intro w hw
    rw [coordBall_eq_of_mem K hpz]
    intro j
    exact valBall_antitone ((hM_ge z hzt).trans (hS_ge p hpS)) (hw j)
  have hz_tgt : z.val ∈ e.target := by
    dsimp only [e]
    rw [disjointPolydiscChart_target]
    exact z.property
  let u : Kˣ := Units.mk0 (ω.coeff e z.val) (ω.coeff_ne_zero e he z.val hz_tgt)
  refine ⟨(TauCeti.normalizedValuation K u).toAdd, fun w hw ↦ ?_⟩
  rw [hmz_const z w (hp_sub hw)]
  exact TauCeti.normalizedAbsoluteValue_coe u

private theorem exists_analyticVolumeMeasure_disjointPolydisc [MeasurableSpace K] [BorelSpace K]
    (r n : ℕ) [MeasurableSpace (DisjointPolydisc K r n)] [BorelSpace (DisjointPolydisc K r n)]
    (ω : NowhereVanishingAnalyticForm K n (DisjointPolydisc K r n)) :
    Nonempty (AnalyticVolumeMeasure K ω) := by
  classical
  let ρ : Fin r → (Fin n → K) → ℝ≥0∞ := fun i z ↦
    ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K (ω.coeff (disjointPolydiscChart K r n i) z))
  let μi : Fin r → Measure (DisjointPolydisc K r n) := fun i ↦
    Measure.map (disjointPolydiscChart K r n i).symm
      (((haarProd K n).withDensity (ρ i)).restrict (coordBall K n 0 0))
  let μ : Measure (DisjointPolydisc K r n) := Measure.sum μi
  have hmeas_ball : MeasurableSet (coordBall K n (0 : Fin n → K) 0) :=
    (isClopen_coordBall K n 0 0).isOpen.measurableSet
  have hfin_i : ∀ i : Fin r, μi i Set.univ < ∞ := fun i ↦ by
    obtain ⟨S, hS_disj, hS_union, hS_const⟩ :=
      exists_partition_abs_const_on_disjointPolydisc K r n ω i
    dsimp only [μi]
    rw [Measure.map_apply (continuous_disjointPolydiscChart_symm K r n i).measurable
        MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, withDensity_apply _ hmeas_ball, ← hS_union,
      lintegral_biUnion_finset hS_disj
        (fun p _ ↦ (isClopen_coordBall K n p.1 p.2).isOpen.measurableSet) (ρ i)]
    refine ENNReal.sum_lt_top.mpr fun p hp ↦ ?_
    obtain ⟨c, hc⟩ := hS_const p hp
    have heq : EqOn (ρ i) (fun _ ↦ (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-c)) (coordBall K n p.1 p.2) := by
      intro z hz
      dsimp only [ρ]
      rw [hc z hz, ennreal_ofReal_nnrat_zpow_residueCard]
    rw [setLIntegral_congr_fun (isClopen_coordBall K n p.1 p.2).isOpen.measurableSet heq,
      setLIntegral_const, haarProd_coordBall]
    have hq0 : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hqtop : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    exact ENNReal.mul_lt_top (ENNReal.zpow_ne_top hq0 hqtop _).lt_top
      (ENNReal.pow_ne_top (ENNReal.zpow_ne_top hq0 hqtop _)).lt_top
  have huniv_lt : μ Set.univ < ∞ := by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦ hfin_i i
  refine ⟨{
    measure := μ
    isFiniteMeasure := ⟨huniv_lt⟩
    measure_eq_chart_integral := fun e he A hA hAsub ↦ ?_ }⟩
  rcases he with ⟨i₀, rfl⟩
  rw [Measure.sum_apply _ hA, tsum_eq_single i₀]
  · have hmeas_symm : Measurable (disjointPolydiscChart K r n i₀).symm :=
      (continuous_disjointPolydiscChart_symm K r n i₀).measurable
    dsimp only [μi]
    rw [Measure.map_apply hmeas_symm hA, Measure.restrict_apply (hmeas_symm hA),
      withDensity_apply _ ((hmeas_symm hA).inter hmeas_ball)]
    have himg : (disjointPolydiscChart K r n i₀).symm ⁻¹' A ∩ coordBall K n 0 0 =
        disjointPolydiscChart K r n i₀ '' A := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨hzA, hzB⟩
        exact ⟨(disjointPolydiscChart K r n i₀).symm z, hzA,
          (disjointPolydiscChart K r n i₀).right_inv
            ((disjointPolydiscChart_target K r n i₀).symm ▸ hzB)⟩
      · rintro ⟨p, hpA, rfl⟩
        exact ⟨by rwa [(disjointPolydiscChart K r n i₀).left_inv (hAsub hpA)],
          (disjointPolydiscChart_target K r n i₀) ▸
            (disjointPolydiscChart K r n i₀).map_source (hAsub hpA)⟩
    rw [himg]
  · intro i hi
    have hmeas_symm : Measurable (disjointPolydiscChart K r n i).symm :=
      (continuous_disjointPolydiscChart_symm K r n i).measurable
    dsimp only [μi]
    rw [Measure.map_apply hmeas_symm hA, Measure.restrict_apply (hmeas_symm hA)]
    have hemp : (disjointPolydiscChart K r n i).symm ⁻¹' A ∩ coordBall K n 0 0 = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
      intro hzA _
      have hp1 : ((disjointPolydiscChart K r n i).symm z).1 = i₀ := by
        have hmem := hAsub hzA
        rwa [disjointPolydiscChart_source] at hmem
      exact hi ((disjointPolydiscChart_symm_fst K r n i z).symm.trans hp1)
    rw [hemp, measure_empty]

/-- **Serre's 1965 theorem (existence of volume measures):** Every nowhere vanishing analytic
differential $n$-form `ω` on a compact Hausdorff $p$-adic analytic $n$-manifold `X` over `K`
admits an associated finite Borel `AnalyticVolumeMeasure`. -/
theorem exists_analyticVolumeMeasure [MeasurableSpace K] [BorelSpace K]
    {n : ℕ} {X : Type v} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (Fin n → K) X] [HasGroupoid X (analyticGroupoid K n)]
    (ω : NowhereVanishingAnalyticForm K n X) :
    Nonempty (AnalyticVolumeMeasure K ω) := by
  rcases isEmpty_or_nonempty X with hemp | hne
  · refine ⟨⟨0, inferInstance, fun e _ A _ _ ↦ ?_⟩⟩
    rw [Set.eq_empty_of_isEmpty A]
    simp
  · obtain ⟨r, _, ⟨f⟩⟩ := AnalyticManifoldIso.exists_disjointPolydisc K n X
    let fSymm := f.symm
    let _ : MeasurableSpace (DisjointPolydisc K r n) := borel (DisjointPolydisc K r n)
    have _ : BorelSpace (DisjointPolydisc K r n) := ⟨rfl⟩
    obtain ⟨μY⟩ := exists_analyticVolumeMeasure_disjointPolydisc K r n (pullbackTopForm fSymm ω)
    let μX := μY.pullback K f
    refine ⟨⟨μX.measure, μX.isFiniteMeasure, fun e he A hA hAsub ↦ ?_⟩⟩
    rw [μX.measure_eq_chart_integral e he A hA hAsub]
    refine setLIntegral_congr_fun ?_ fun z hz ↦ ?_
    · have himg : e '' A = e.target ∩ e.symm ⁻¹' A := by
        ext z
        refine ⟨?_, fun ⟨hz1, hz2⟩ ↦ ⟨e.symm z, hz2, e.right_inv hz1⟩⟩
        rintro ⟨a, ha, rfl⟩
        exact ⟨e.map_source (hAsub ha), by rwa [mem_preimage, e.left_inv (hAsub ha)]⟩
      rw [himg]
      have hcont : Continuous (e.target.domRestrict e.symm) :=
        continuousOn_iff_continuous_domRestrict.mp e.continuousOn_invFun
      have heq : (Subtype.val : e.target → Fin n → K) '' ((e.target.domRestrict e.symm) ⁻¹' A) =
          e.target ∩ e.symm ⁻¹' A := by
        ext z
        refine ⟨?_, fun ⟨hz1, hz2⟩ ↦ ⟨⟨z, hz1⟩, hz2, rfl⟩⟩
        rintro ⟨⟨w, hw⟩, hmem, h⟩
        dsimp only at hmem h
        subst h
        exact ⟨hw, hmem⟩
      rw [← heq]
      exact (MeasurableEmbedding.subtypeVal e.open_target.measurableSet).measurableSet_image.mpr
        (hcont.measurable hA)
    · rcases hz with ⟨x, _, rfl⟩
      rw [pullbackTopForm_symm_coeff K f fSymm rfl ω he (e.map_source (hAsub ‹_›))]

end ClassificationAndExistence

end PaperLib.LocalField
