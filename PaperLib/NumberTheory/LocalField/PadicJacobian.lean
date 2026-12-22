/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LocalField.PadicManifold
public import TauCeti.MeasureTheory.Group.LocalFieldScaling

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Ultra.Basic
import TauCeti.NumberTheory.LocalField.Topology

/-!
# $p$-Adic Change of Variables on $K^n$

Let $K$ be a nonarchimedean local field with valuation ring $\mathcal{O}_K$ and finite residue
field $\kappa_K$ of cardinality $q = \lvert \kappa_K \rvert$. This module develops the local
ultrametric geometry and linear/analytic change-of-variables theory on $K^n = \mathrm{Fin}\, n \to
K$ under standard Lean axioms:

1. **Ultrametric trichotomy and compact-open partitions (`Fin n → K`)**:
   `PaperLib.LocalField.coordBall_eq_of_mem`, `PaperLib.LocalField.coordBall_trichotomy`,
   `PaperLib.LocalField.exists_coordBall_subset_of_isOpen`, and
   `PaperLib.LocalField.exists_finset_coordBall_partition_of_isCompact_isOpen` establish that any
   two coordinate balls are either nested or disjoint and every compact open subset of $K^n$
   admits a finite partition into pairwise disjoint coordinate balls.
2. **Borel $\sigma$-algebra generation**: `PaperLib.LocalField.isPiSystem_coordBall` and
   `PaperLib.LocalField.borel_eq_generateFrom_coordBall` show that coordinate balls form a
   $\pi$-system generating the Borel $\sigma$-algebra of $K^n$.
3. **Linear and local analytic Jacobian scaling**:
   `PaperLib.LocalField.haarProd_image_linearEquiv` proves the linear scaling formula
   $\mu_{K^n}(L(S)) = \lvert \det L \rvert_K \, \mu_{K^n}(S)$,
   `PaperLib.LocalField.analyticAt_abs_const_on_coordBall` proves local constancy of
   $\lvert g \rvert_K$ near nonvanishing analytic points, and
   `PaperLib.LocalField.analyticAt_smallBall_image` uses the Banach contraction principle to show
   that a locally analytic map with invertible Jacobian maps small balls injectively onto
   affine-linear images of balls, scaling $\mu_{K^n}$ by $\lvert \det D f(a) \rvert_K$.

## Main results

* `PaperLib.LocalField.coordBall_eq_of_mem`, `PaperLib.LocalField.coordBall_trichotomy`,
  `PaperLib.LocalField.exists_coordBall_subset_of_isOpen`,
  `PaperLib.LocalField.exists_finset_coordBall_partition_of_isCompact_isOpen`: ultrametric
  recentering, nesting/disjointness trichotomy, open shrinking, and compact-open finite ball
  partitions.
* `PaperLib.LocalField.isPiSystem_coordBall`, `PaperLib.LocalField.borel_eq_generateFrom_coordBall`:
  Borel $\sigma$-algebra generation by coordinate balls.
* `PaperLib.LocalField.isAddHaarMeasure_haarProd`,
  `PaperLib.LocalField.instIsAddHaarMeasureHaarProd`,
  `PaperLib.LocalField.haarProd_image_linearEquiv`: additive Haar property of `haarProd` and
  linear Jacobian scaling.
* `PaperLib.LocalField.analyticAt_abs_const_on_coordBall`,
  `PaperLib.LocalField.analyticAt_smallBall_image`: local constancy of ultrametric absolute values
  and local analytic change of variables on small balls.

## References

* [S. Bosch, U. Güntzer, and R. Remmert, *Non-Archimedean Analysis: A Systematic Approach to Rigid
  Analytic Geometry*][bosch-guntzer-remmert] (1984), Grundlehren der mathematischen Wissenschaften
  261, Ch. 2, §2.2; Ch. 5, ISBN 3-540-12546-9.
* [J. W. S. Cassels, *Local Fields*][cassels1986local] (1986), London Mathematical Society Student
  Texts, Ch. 2–3, doi:10.1017/cbo9781139171885.
* Patrick Erik Bradley, Ángel Morán Ledezma, *Hearing the Serre invariant of a compact $p$-adic
  analytic manifold*, arXiv:2511.20631 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise WithZero

namespace PaperLib.LocalField

open UnitaryDoubling

universe u

/-! ### 1. Ultrametric Trichotomy and Compact-Open Ball Partitions -/

section UltrametricBalls

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Any point inside a coordinate ball is a center of the same coordinate ball. -/
theorem coordBall_eq_of_mem {n : ℕ} {a y : Fin n → K} {m : ℤ}
    (hy : y ∈ coordBall K n a m) :
    coordBall K n a m = coordBall K n y m := by
  ext x
  simp only [mem_coordBall_iff] at hy ⊢
  refine ⟨fun hx i ↦ ?_, fun hx i ↦ ?_⟩
  · have h : x i - y i = (x i - a i) + -(y i - a i) := by ring
    rw [h]
    exact add_mem_valBall (hx i) (neg_mem_valBall (hy i))
  · have h : x i - a i = (x i - y i) + (y i - a i) := by ring
    rw [h]
    exact add_mem_valBall (hx i) (hy i)

/-- Ultrametric trichotomy for coordinate balls in `Fin n → K`: any two coordinate balls are
either nested (ordered by depth) or disjoint. -/
theorem coordBall_trichotomy {n : ℕ} (a₁ a₂ : Fin n → K) (m₁ m₂ : ℤ) :
    (m₁ ≤ m₂ ∧ coordBall K n a₂ m₂ ⊆ coordBall K n a₁ m₁) ∨
    (m₂ ≤ m₁ ∧ coordBall K n a₁ m₁ ⊆ coordBall K n a₂ m₂) ∨
    Disjoint (coordBall K n a₁ m₁) (coordBall K n a₂ m₂) := by
  by_cases hdisj : Disjoint (coordBall K n a₁ m₁) (coordBall K n a₂ m₂)
  · exact Or.inr (Or.inr hdisj)
  · rw [Set.not_disjoint_iff] at hdisj
    obtain ⟨x, hx₁, hx₂⟩ := hdisj
    rcases le_total m₁ m₂ with hm | hm
    · refine Or.inl ⟨hm, fun y hy ↦ ?_⟩
      rw [coordBall_eq_of_mem K hx₁]
      rw [coordBall_eq_of_mem K hx₂] at hy
      intro i
      exact valBall_antitone hm (hy i)
    · refine Or.inr (Or.inl ⟨hm, fun y hy ↦ ?_⟩)
      rw [coordBall_eq_of_mem K hx₂]
      rw [coordBall_eq_of_mem K hx₁] at hy
      intro i
      exact valBall_antitone hm (hy i)

private theorem coordBall_eq_closedBall_pure {n : ℕ} (a : Fin n → K) (m : ℤ) :
    let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
    coordBall K n a m =
      @Metric.closedBall (Fin n → K)
        (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ K) _ _).toPseudoMetricSpace
        a ((Nat.card 𝓀[K] : ℝ) ^ (-m)) := by
  let instNorm : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  have hr : 0 ≤ (Nat.card 𝓀[K] : ℝ) ^ (-m) := by positivity
  ext x
  rw [mem_coordBall_iff]
  change (∀ i : Fin n, x i - a i ∈ valBall K m) ↔
    @dist (Fin n → K)
      (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ K) _ _).toPseudoMetricSpace.toDist
      x a ≤ (Nat.card 𝓀[K] : ℝ) ^ (-m)
  let instPi : NormedAddCommGroup (Fin n → K) :=
    @Pi.normedAddCommGroup (Fin n) (fun _ ↦ K) _ _
  rw [@dist_eq_norm (Fin n → K) instPi.toSeminormedAddCommGroup x a,
    @pi_norm_le_iff_of_nonneg (Fin n) (fun _ ↦ K) _ _ (x - a) _ hr]
  refine forall_congr' fun i ↦ ?_
  rw [mem_valBall_iff_normalizedAbsoluteValue_le]
  have hnorm : @norm K instNorm.toNorm (x i - a i) =
      (TauCeti.normalizedAbsoluteValue K (x i - a i) : ℝ) :=
    TauCeti.normalizedNormedField_norm_def (x i - a i)
  rw [Pi.sub_apply, hnorm]
  have hcast : (((Nat.card 𝓀[K] : ℚ≥0) ^ (-m) : ℚ≥0) : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ (-m) := by
    push_cast
    rfl
  rw [← hcast]
  exact (NNRat.cast_le (K := ℝ)).symm

/-- Any open subset `U ⊆ (Fin n → K)` containing `x` contains a coordinate ball
`coordBall K n x m` of valuation depth `m ≥ m₀`. -/
theorem exists_coordBall_subset_of_isOpen {n : ℕ} {U : Set (Fin n → K)}
    (hUo : IsOpen U) {x : Fin n → K} (hx : x ∈ U) (m₀ : ℤ) :
    ∃ m : ℤ, m₀ ≤ m ∧ coordBall K n x m ⊆ U := by
  let instNorm : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  have hU_norm : @IsOpen (Fin n → K)
      (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ K) _ _).toUniformSpace.toTopologicalSpace U := by
    rw [pi_normedTopologicalSpace_eq K n]
    exact hUo
  obtain ⟨ε, hε, hball⟩ := @Metric.isOpen_iff (Fin n → K)
    (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ K) _ _).toPseudoMetricSpace _ |>.mp hU_norm x hx
  have hq_pos : (0 : ℝ) < Nat.card 𝓀[K] := Nat.cast_pos.mpr Nat.card_pos
  have hq_lt : (Nat.card 𝓀[K] : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K]))
  have htarget : 0 < ε / (Nat.card 𝓀[K] : ℝ) ^ (-m₀) := div_pos hε (by positivity)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one htarget hq_lt
  refine ⟨m₀ + k, by omega, fun y hy ↦ hball ?_⟩
  rw [coordBall_eq_closedBall_pure K x (m₀ + k)] at hy
  refine lt_of_le_of_lt ((@Metric.mem_closedBall (Fin n → K)
    (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ K) _ _).toPseudoMetricSpace _ _ _).mp hy) ?_
  have hmul : (Nat.card 𝓀[K] : ℝ) ^ (-(m₀ + (k : ℤ))) =
      (Nat.card 𝓀[K] : ℝ) ^ (-m₀) * ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ k := by
    rw [neg_add, zpow_add₀ hq_pos.ne', zpow_neg (Nat.card 𝓀[K] : ℝ) (k : ℤ),
      zpow_natCast, inv_pow]
  rw [hmul]
  exact (lt_div_iff₀' (by positivity)).mp hk

private theorem exists_pairwiseDisjoint_sub_of_finset {n : ℕ}
    (S : Finset ((Fin n → K) × ℤ)) :
    ∃ T : Finset ((Fin n → K) × ℤ),
      T ⊆ S ∧
      (T : Set ((Fin n → K) × ℤ)).PairwiseDisjoint (fun p ↦ coordBall K n p.1 p.2) ∧
      (⋃ p ∈ T, coordBall K n p.1 p.2) = ⋃ p ∈ S, coordBall K n p.1 p.2 := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨∅, Subset.rfl, by simp, by simp⟩
    · obtain ⟨p₀, hp₀S, hp₀min⟩ := S.exists_min_image Prod.snd hS
      let S' := S.filter (fun q ↦
        Disjoint (coordBall K n p₀.1 p₀.2) (coordBall K n q.1 q.2))
      have hp₀_not : p₀ ∉ S' := by
        simp only [S', Finset.mem_filter, not_and]
        intro _ hdisj
        have hp₀_mem : p₀.1 ∈ coordBall K n p₀.1 p₀.2 :=
          (mem_coordBall_iff K).mpr fun _ ↦ by simp
        exact hdisj.notMem_of_mem_left hp₀_mem hp₀_mem
      have hssub : S' ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦
          hp₀_not (heq ▸ hp₀S)⟩
      have hcard' : S'.card < k := hcard ▸ Finset.card_lt_card hssub
      obtain ⟨T', hT'sub, hT'disj, hT'union⟩ := ih S'.card hcard' S' rfl
      refine ⟨insert p₀ T', Finset.insert_subset hp₀S (hT'sub.trans (Finset.filter_subset _ _)),
        ?_, ?_⟩
      · rw [Finset.coe_insert]
        refine hT'disj.insert fun q hq _ ↦ ?_
        exact (Finset.mem_filter.mp (hT'sub (Finset.mem_coe.mp hq))).2
      · apply le_antisymm
        · refine iUnion₂_subset fun q hq ↦ ?_
          have hqS : q ∈ S := Finset.insert_subset hp₀S
            (hT'sub.trans (Finset.filter_subset _ _)) hq
          exact subset_biUnion_of_mem (u := fun p ↦ coordBall K n p.1 p.2) (Finset.mem_coe.mpr hqS)
        · refine iUnion₂_subset fun q hqS ↦ ?_
          have hm : p₀.2 ≤ q.2 := hp₀min q hqS
          rcases coordBall_trichotomy K p₀.1 q.1 p₀.2 q.2 with
            ⟨_, hsub⟩ | ⟨hm', hsub⟩ | hdisj
          · exact hsub.trans (subset_biUnion_of_mem (u := fun p ↦ coordBall K n p.1 p.2)
              (Finset.mem_coe.mpr (Finset.mem_insert_self p₀ T')))
          · have hqm : q.2 = p₀.2 := le_antisymm hm' hm
            have hp₀q : p₀.1 ∈ coordBall K n q.1 q.2 :=
              hsub ((mem_coordBall_iff K).mpr fun _ ↦ by simp)
            have heq : coordBall K n q.1 q.2 = coordBall K n p₀.1 p₀.2 := by
              rw [coordBall_eq_of_mem K hp₀q, hqm]
            rw [heq]
            exact subset_biUnion_of_mem (u := fun p ↦ coordBall K n p.1 p.2)
              (Finset.mem_coe.mpr (Finset.mem_insert_self p₀ T'))
          · have hqS' : q ∈ S' := Finset.mem_filter.mpr ⟨hqS, hdisj⟩
            calc coordBall K n q.1 q.2
                ⊆ ⋃ r ∈ S', coordBall K n r.1 r.2 :=
                  subset_biUnion_of_mem (u := fun p ↦ coordBall K n p.1 p.2)
                    (Finset.mem_coe.mpr hqS')
              _ = ⋃ r ∈ T', coordBall K n r.1 r.2 := hT'union.symm
              _ ⊆ ⋃ p ∈ insert p₀ T', coordBall K n p.1 p.2 :=
                  iUnion₂_subset fun r hr ↦ subset_biUnion_of_mem
                    (u := fun p ↦ coordBall K n p.1 p.2)
                    (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hr))

/-- Every compact open subset `U` of `Fin n → K` is a finite pairwise disjoint union of
coordinate balls of valuation depth at least `m₀`. -/
theorem exists_finset_coordBall_partition_of_isCompact_isOpen {n : ℕ} {U : Set (Fin n → K)}
    (hUc : IsCompact U) (hUo : IsOpen U) (m₀ : ℤ) :
    ∃ S : Finset ((Fin n → K) × ℤ),
      (∀ p ∈ S, m₀ ≤ p.2) ∧
      (S : Set ((Fin n → K) × ℤ)).PairwiseDisjoint (fun p ↦ coordBall K n p.1 p.2) ∧
      U = ⋃ p ∈ S, coordBall K n p.1 p.2 := by
  classical
  have hcover : ∀ x : U, ∃ m : ℤ, m₀ ≤ m ∧ coordBall K n x.val m ⊆ U := fun x ↦
    exists_coordBall_subset_of_isOpen K hUo x.property m₀
  choose m hm_ge hm_sub using hcover
  have hU_sub : U ⊆ ⋃ x : U, coordBall K n x.val (m x) := fun y hy ↦
    mem_iUnion.mpr ⟨⟨y, hy⟩, (mem_coordBall_iff K).mpr fun _ ↦ by simp⟩
  obtain ⟨t, ht⟩ := hUc.elim_finite_subcover (fun x : U ↦ coordBall K n x.val (m x))
    (fun x ↦ (isClopen_coordBall K n x.val (m x)).isOpen) hU_sub
  let S₀ : Finset ((Fin n → K) × ℤ) := t.image (fun x : U ↦ (x.val, m x))
  obtain ⟨T, hTsub, hTdisj, hTunion⟩ := exists_pairwiseDisjoint_sub_of_finset K S₀
  refine ⟨T, fun p hp ↦ ?_, hTdisj, ?_⟩
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hTsub hp)
    exact hm_ge x
  · apply le_antisymm
    · refine ht.trans ?_
      rw [hTunion]
      refine iUnion₂_subset fun x hx ↦ ?_
      exact subset_biUnion_of_mem (u := fun p ↦ coordBall K n p.1 p.2)
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun x : U ↦ (x.val, m x)) hx))
    · refine iUnion₂_subset fun p hp ↦ ?_
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hTsub hp)
      exact hm_sub x

end UltrametricBalls

/-! ### 2. Pi-System and Borel Generation by Coordinate Balls -/

section BorelGeneration

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Coordinate balls in `Fin n → K` form a `π`-system. -/
theorem isPiSystem_coordBall (n : ℕ) :
    IsPiSystem {s : Set (Fin n → K) | ∃ (a : Fin n → K) (m : ℤ), s = coordBall K n a m} := by
  rintro s ⟨a₁, m₁, rfl⟩ t ⟨a₂, m₂, rfl⟩ hne
  rcases coordBall_trichotomy K a₁ a₂ m₁ m₂ with ⟨_, hsub⟩ | ⟨_, hsub⟩ | hdisj
  · rw [inter_eq_right.mpr hsub]
    exact ⟨a₂, m₂, rfl⟩
  · rw [inter_eq_left.mpr hsub]
    exact ⟨a₁, m₁, rfl⟩
  · exact False.elim (hne.not_disjoint hdisj)

/-- The Borel `σ`-algebra on `Fin n → K` is generated by the family of coordinate balls. -/
theorem borel_eq_generateFrom_coordBall (n : ℕ) :
    borel (Fin n → K) = MeasurableSpace.generateFrom
      {s : Set (Fin n → K) | ∃ (a : Fin n → K) (m : ℤ), s = coordBall K n a m} := by
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le fun U (hUo : IsOpen U) ↦ ?_
    have hball : ∀ x : U, ∃ m : ℤ, coordBall K n x.val m ⊆ U := fun x ↦ by
      obtain ⟨m, _, hm⟩ := exists_coordBall_subset_of_isOpen K hUo x.property 0
      exact ⟨m, hm⟩
    choose m hm using hball
    have hU : U = ⋃ x : U, coordBall K n x.val (m x) := by
      refine le_antisymm ?_ (iUnion_subset fun x ↦ hm x)
      intro y hy
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, (mem_coordBall_iff K).mpr fun _ ↦ by simp⟩
    obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun x : U ↦ coordBall K n x.val (m x))
      (fun x ↦ (isClopen_coordBall K n x.val (m x)).isOpen)
    rw [hU, ← hTU]
    refine MeasurableSet.biUnion hTc fun x _ ↦ ?_
    exact MeasurableSpace.measurableSet_generateFrom ⟨x.val, m x, rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro s ⟨a, m, rfl⟩
    exact @MeasurableSpace.measurableSet_generateFrom _ {t : Set (Fin n → K) | IsOpen t} _
      (isClopen_coordBall K n a m).isOpen

end BorelGeneration

/-! ### 3. Haar Property and Linear Jacobian Scaling on `Fin n → K` -/

section LinearScaling

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private theorem ennreal_ofReal_normalizedAbsoluteValue_irreducible_pow
    {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) (k : ℕ) :
    ENNReal.ofReal ((TauCeti.normalizedAbsoluteValue K ((ϖ : K) ^ k) : ℚ≥0) : ℝ) =
      1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ k := by
  have h1 : TauCeti.normalizedAbsoluteValue K ((ϖ : K) ^ k) =
      ((Nat.card 𝓀[K] : ℚ≥0) ^ k)⁻¹ := by
    rw [map_pow, TauCeti.normalizedAbsoluteValue_irreducible hϖ, inv_pow]
  rw [h1]
  have hcast : (((((Nat.card 𝓀[K] : ℚ≥0) ^ k)⁻¹ : ℚ≥0) : ℝ≥0) : ℝ) =
      ((((Nat.card 𝓀[K] : ℝ≥0) ^ k)⁻¹ : ℝ≥0) : ℝ) := by
    push_cast
    rfl
  change ENNReal.ofReal (((((Nat.card 𝓀[K] : ℚ≥0) ^ k)⁻¹ : ℚ≥0) : ℝ≥0) : ℝ) = _
  rw [hcast, ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_inv (pow_ne_zero k (Nat.cast_ne_zero.mpr Nat.card_pos.ne')),
    ENNReal.coe_pow, ENNReal.coe_natCast, one_div]

private theorem ennreal_ofReal_normalizedAbsoluteValue_associated
    {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) {a : 𝒪[K]} {r : ℕ} (ha : Associated a (ϖ ^ r)) :
    ENNReal.ofReal ((TauCeti.normalizedAbsoluteValue K (a : K) : ℚ≥0) : ℝ) =
      1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ r := by
  rcases ha with ⟨u, hu⟩
  have hu1 : TauCeti.normalizedAbsoluteValue K ((u : 𝒪[K]) : K) = 1 :=
    TauCeti.normalizedAbsoluteValue_coe_unit u
  have hmul : (a : K) * ((u : 𝒪[K]) : K) = (ϖ : K) ^ r := by
    simpa [Units.smul_def, Algebra.smul_def] using congrArg (fun x : 𝒪[K] ↦ (x : K)) hu
  have h_abs : TauCeti.normalizedAbsoluteValue K (a : K) =
      TauCeti.normalizedAbsoluteValue K ((ϖ : K) ^ r) := by
    have h := congrArg (TauCeti.normalizedAbsoluteValue K) hmul
    rwa [map_mul, hu1, mul_one] at h
  rw [h_abs]
  exact ennreal_ofReal_normalizedAbsoluteValue_irreducible_pow K hϖ r

variable [MeasurableSpace K] [BorelSpace K]

/-- The normalized product Haar measure `haarProd K n` is an additive Haar measure on
`Fin n → K`. -/
theorem isAddHaarMeasure_haarProd (n : ℕ) : Measure.IsAddHaarMeasure (haarProd K n) := by
  have _ : (haarProd K n).IsAddLeftInvariant := ⟨fun a ↦ by
    rw [haarProd_def]
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply (continuous_const_add a).measurable (MeasurableSet.univ_pi hs)]
    have hpre : (a + ·) ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (fun i ↦ (a i + ·) ⁻¹' s i) := by
      ext x
      simp
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Measure.map_apply (continuous_const_add (a i)).measurable (hs i),
      map_add_left_eq_self]⟩
  have _ : CompactSpace 𝒪[K] :=
    isCompact_iff_compactSpace.mp (IsNonarchimedeanLocalField.isCompact_closedBall K 1)
  have hbox : coordBall K n 0 0 = TauCeti.integerBox K (Fin n) := by
    ext x
    simp [TauCeti.mem_integerBox]
  have hcomp : IsCompact (coordBall K n 0 0) := by
    rw [hbox]
    exact TauCeti.isCompact_integerBox
  have hint : (interior (coordBall K n 0 0)).Nonempty := by
    rw [(isClopen_coordBall K n 0 0).isOpen.interior_eq]
    exact ⟨0, (mem_coordBall_iff K).mpr fun _ ↦ by simp⟩
  have h0 : haarProd K n (coordBall K n 0 0) ≠ 0 := by
    rw [haarProd_coordBall_zero_zero]
    exact one_ne_zero
  have htop : haarProd K n (coordBall K n 0 0) ≠ ∞ := by
    rw [haarProd_coordBall_zero_zero]
    exact ENNReal.one_ne_top
  exact Measure.isAddHaarMeasure_of_isCompact_nonempty_interior (haarProd K n)
    (coordBall K n 0 0) hcomp hint h0 htop

/-- Scoped `IsAddHaarMeasure` instance for `haarProd K n`. -/
scoped instance instIsAddHaarMeasureHaarProd (n : ℕ) :
    Measure.IsAddHaarMeasure (haarProd K n) :=
  isAddHaarMeasure_haarProd K n

private theorem addHaar_image_mulVec_aux {K ι : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (ι → K)] [BorelSpace (ι → K)]
    (μ : Measure (ι → K)) [μ.IsAddHaarMeasure]
    {A : Matrix ι ι 𝒪[K]} {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) {k : ℕ}
    (hk : Associated A.det (ϖ ^ k)) (s : Set (ι → K)) :
    μ ((A.map (algebraMap 𝒪[K] K)).mulVec '' s) = 1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ k * μ s := by
  let B : Matrix ι ι K := A.map (algebraMap 𝒪[K] K)
  have hA_ne : A.det ≠ 0 := by
    obtain ⟨u, hu⟩ := hk
    intro h0
    exact pow_ne_zero k hϖ.ne_zero (by rw [← hu, h0, zero_mul])
  have hB_det : B.det ≠ 0 := by
    have hdet : B.det = (A.det : K) := by
      dsimp only [B]
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Algebra.algebraMap_ofSubsemiring_apply]
    rw [hdet]
    exact fun h ↦ hA_ne (Subtype.ext h)
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_det
  let e : (ι → K) ≃ₜ+ (ι → K) :=
    { toFun := B.mulVec
      invFun := B⁻¹.mulVec
      left_inv x := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      right_inv x := by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
      map_add' x y := Matrix.mulVec_add B x y
      continuous_toFun := continuous_const.matrix_mulVec continuous_id
      continuous_invFun := continuous_const.matrix_mulVec continuous_id }
  let ν : Measure (ι → K) := μ.map e.symm
  have hν_apply (t : Set (ι → K)) : ν t = μ (B.mulVec '' t) := by
    change μ.map e.symm.toHomeomorph.toMeasurableEquiv t = _
    rw [MeasurableEquiv.map_apply]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Homeomorph.toMeasurableEquiv_coe]
    exact ⟨fun h ↦ ⟨e.symm x, h, e.apply_symm_apply x⟩,
      by rintro ⟨y, hy, rfl⟩; exact (e.symm_apply_apply y).symm ▸ hy⟩
  have _ : ν.IsAddLeftInvariant :=
    MeasureTheory.isAddLeftInvariant_map e.symm.toAddEquiv.toAddHom e.symm.continuous.measurable
      e.symm.surjective
  have _ : IsFiniteMeasureOnCompacts ν := ⟨fun C hC ↦ by
    rw [hν_apply]; exact (hC.image e.continuous).measure_lt_top⟩
  have hsmul := Measure.isAddLeftInvariant_eq_smul ν μ
  have hbox0 : μ (TauCeti.integerBox K ι) ≠ 0 :=
    TauCeti.isOpen_integerBox.measure_ne_zero μ
      ⟨0, TauCeti.mem_integerBox.mpr fun _ ↦ zero_mem _⟩
  have hbox_top : μ (TauCeti.integerBox K ι) ≠ ∞ :=
    TauCeti.isCompact_integerBox.measure_lt_top.ne
  have hbox := congrArg (fun m : Measure (ι → K) ↦ m (TauCeti.integerBox K ι)) hsmul
  rw [hν_apply, Measure.measure_image_mulVec_integerBox μ hϖ hk,
    _root_.smul_apply, ENNReal.smul_def, smul_eq_mul] at hbox
  have hc : (Measure.addHaarScalarFactor ν μ : ℝ≥0∞) = 1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ k :=
    (ENNReal.mul_left_inj hbox0 hbox_top).mp hbox.symm
  have hs := congrArg (fun m : Measure (ι → K) ↦ m s) hsmul
  rw [hν_apply, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul, hc] at hs
  exact hs

/-- **Linear change-of-variables scaling on `Fin n → K`**: any $K$-linear automorphism `L` scales
the normalized product Haar measure `haarProd K n` by `|det L|_K`. -/
theorem haarProd_image_linearEquiv {n : ℕ}
    (L : (Fin n → K) ≃ₗ[K] (Fin n → K)) (s : Set (Fin n → K)) :
    haarProd K n (L '' s) =
      ENNReal.ofReal
        (TauCeti.normalizedAbsoluteValue K
          (L : (Fin n → K) →ₗ[K] (Fin n → K)).toMatrix'.det) *
      haarProd K n s := by
  have _ : Measure.IsAddHaarMeasure (haarProd K n) := isAddHaarMeasure_haarProd K n
  let M : Matrix (Fin n) (Fin n) K := (L : (Fin n → K) →ₗ[K] (Fin n → K)).toMatrix'
  have hM_mulVec : ∀ x : Fin n → K, L x = M.mulVec x := fun x ↦
    (LinearMap.toMatrix'_mulVec (L : (Fin n → K) →ₗ[K] (Fin n → K)) x).symm
  have himg_M : L '' s = M.mulVec '' s := by
    ext y
    simp [hM_mulVec]
  have hM_det : M.det ≠ 0 := by
    let M' : Matrix (Fin n) (Fin n) K :=
      (L.symm : (Fin n → K) →ₗ[K] (Fin n → K)).toMatrix'
    have hprod : M * M' = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      convert LinearMap.toMatrix'_id
      ext x
      simp
    have hdet1 := congrArg Matrix.det hprod
    rw [Matrix.det_mul, Matrix.det_one] at hdet1
    exact left_ne_zero_of_mul_eq_one hdet1
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hϖ_ne : (ϖ : K) ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
  obtain ⟨k, hk⟩ := TauCeti.exists_mem_scaledIntegerBox hϖ
    (fun p : Fin n × Fin n ↦ M p.1 p.2)
  let A : Matrix (Fin n) (Fin n) 𝒪[K] := Matrix.of fun i j ↦
    ⟨(ϖ : K) ^ k * M i j, TauCeti.mem_scaledIntegerBox.mp hk (i, j)⟩
  let D : Matrix (Fin n) (Fin n) 𝒪[K] := Matrix.diagonal fun _ ↦ ϖ ^ k
  have hDM : D.map (algebraMap 𝒪[K] K) * M = A.map (algebraMap 𝒪[K] K) := by
    ext i j
    simp [D, A, Matrix.mul_apply, Matrix.diagonal_apply,
      Algebra.algebraMap_ofSubsemiring_apply, apply_ite]
  have hD_det : Associated D.det (ϖ ^ (n * k)) := by
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm]
  have hA_det_ne : A.det ≠ 0 := by
    intro h0
    have hmap : (A.map (algebraMap 𝒪[K] K)).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    rw [← hDM, Matrix.det_mul, Matrix.diagonal_map (map_zero _), Matrix.det_diagonal,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_eq_zero] at hmap
    rcases hmap with h1 | h2
    · exact pow_ne_zero n (pow_ne_zero k hϖ_ne) (by simpa using h1)
    · exact hM_det h2
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.associated_pow_irreducible hA_det_ne hϖ
  have hD_scale := addHaar_image_mulVec_aux (haarProd K n) hϖ hD_det (M.mulVec '' s)
  have hA_scale := addHaar_image_mulVec_aux (haarProd K n) hϖ hr s
  have himg_comp : (D.map (algebraMap 𝒪[K] K)).mulVec '' (M.mulVec '' s) =
      (A.map (algebraMap 𝒪[K] K)).mulVec '' s := by
    rw [← Set.image_comp]
    congr 1
    ext x i
    simp [Matrix.mulVec_mulVec, hDM]
  rw [himg_comp, hA_scale] at hD_scale
  have hdet_eq : ((ϖ : K) ^ (n * k)) * M.det = (A.det : K) := by
    have h := congrArg Matrix.det hDM
    rw [Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_diagonal,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm k n] at h
    simpa [Algebra.algebraMap_ofSubsemiring_apply, SubmonoidClass.coe_pow] using h
  have hc_eq : (1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (n * k)) *
      ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K M.det) =
      1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ r := by
    rw [← ennreal_ofReal_normalizedAbsoluteValue_irreducible_pow K hϖ (n * k),
      ← ENNReal.ofReal_mul (by positivity), ← NNRat.cast_mul, ← map_mul, hdet_eq]
    exact ennreal_ofReal_normalizedAbsoluteValue_associated K hϖ hr
  have hq0 : (Nat.card 𝓀[K] : ℝ≥0∞) ^ (n * k) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hc0 : (1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (n * k)) ≠ 0 := by
    rw [one_div, ENNReal.inv_ne_zero]
    exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have hctop : (1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (n * k)) ≠ ∞ := by
    rw [one_div, ENNReal.inv_ne_top]
    exact hq0
  have h_eq : (1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (n * k)) * haarProd K n (M.mulVec '' s) =
      (1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (n * k)) *
        (ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K M.det) * haarProd K n s) := by
    calc (1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (n * k)) * haarProd K n (M.mulVec '' s)
        = (1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ r) * haarProd K n s := hD_scale.symm
      _ = ((1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (n * k)) *
            ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K M.det)) * haarProd K n s := by
          rw [hc_eq]
      _ = (1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (n * k)) *
            (ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K M.det) * haarProd K n s) := by
          rw [mul_assoc]
  rw [himg_M]
  exact (ENNReal.mul_right_inj hc0 hctop).mp h_eq

end LinearScaling

/-! ### 4. Local Analytic Constancy and Small-Ball Change of Variables -/

section PureNormed

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [IsUltrametricDist 𝕜]

omit [CompleteSpace 𝕜] in
private theorem analyticAt_norm_const_pure {n : ℕ} {g : (Fin n → 𝕜) → 𝕜} {z₀ : Fin n → 𝕜}
    (hg : AnalyticAt 𝕜 g z₀) (hg0 : g z₀ ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Metric.ball z₀ ε, ‖g z‖ = ‖g z₀‖ := by
  have hcont : ContinuousAt g z₀ := hg.continuousAt
  have hnorm_pos : 0 < ‖g z₀‖ := norm_pos_iff.mpr hg0
  have hev : ∀ᶠ z in 𝓝 z₀, ‖g z - g z₀‖ < ‖g z₀‖ := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      hcont.eventually (Metric.ball_mem_nhds (g z₀) hnorm_pos)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  refine ⟨ε, hε, fun z hz ↦ ?_⟩
  have hlt : ‖g z - g z₀‖ < ‖g z₀‖ := hball hz
  have hsplit : g z = (g z - g z₀) + g z₀ := by ring
  rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le]

omit [CompleteSpace 𝕜] [IsUltrametricDist 𝕜] in
private noncomputable def continuousLinearEquivOfDetNeZeroPure {n : ℕ}
    (L : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜))
    (hdet : (L : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)).toMatrix'.det ≠ 0) :
    (Fin n → 𝕜) ≃L[𝕜] (Fin n → 𝕜) := by
  let M : Matrix (Fin n) (Fin n) 𝕜 := (L : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)).toMatrix'
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let L_inv : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜) :=
    { toLinearMap := M⁻¹.mulVecLin
      cont := continuous_const.matrix_mulVec continuous_id }
  refine ContinuousLinearEquiv.ofContinuousLinearMap L L_inv
    (ContinuousLinearMap.ext fun x ↦ ?_) (ContinuousLinearMap.ext fun x ↦ ?_)
  · change (L : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)) (M⁻¹.mulVec x) = x
    rw [← LinearMap.toMatrix'_mulVec (L : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)) (M⁻¹.mulVec x),
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  · change M⁻¹.mulVec ((L : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)) x) = x
    rw [← LinearMap.toMatrix'_mulVec (L : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)) x,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

omit [CompleteSpace 𝕜] [IsUltrametricDist 𝕜] in
private theorem closedBall_image_linear_of_approximates_abs {E : Type u}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (hultra : ∀ x y : E, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (f : E → E) (e : E ≃L[𝕜] E) {U : Set E}
    (happ : ApproximatesLinearOn f (e : E →L[𝕜] E) U
      ((2 * ‖(e.symm : E →L[𝕜] E)‖₊)⁻¹))
    (hne : 0 < ‖(e.symm : E →L[𝕜] E)‖₊)
    {a : E} {R : ℝ} (hR : 0 < R) (hsub : Metric.closedBall a R ⊆ U) :
    f '' Metric.closedBall a R =
      f a +ᵥ ((e : E →L[𝕜] E) '' Metric.closedBall 0 R) := by
  set N : ℝ≥0 := ‖(e.symm : E →L[𝕜] E)‖₊
  set c : ℝ≥0 := (2 * N)⁻¹
  have hNc : (N : ℝ) * (c : ℝ) = 1 / 2 := by
    simp only [c, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_ofNat]
    field_simp
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    have hx_ball : ‖x - a‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hxU : x ∈ U := hsub hx
    have haU : a ∈ U := hsub (Metric.mem_closedBall_self hR.le)
    let h : E := e.symm (f x - f a)
    have hdiff : h - (x - a) = e.symm (f x - f a - e (x - a)) := by
      simp [h, map_sub]
    have hbound : ‖h - (x - a)‖ ≤ R := by
      calc ‖h - (x - a)‖
          = ‖e.symm (f x - f a - e (x - a))‖ := by rw [hdiff]
        _ ≤ (N : ℝ) * ‖f x - f a - e (x - a)‖ := (e.symm : E →L[𝕜] E).le_opNorm _
        _ ≤ (N : ℝ) * ((c : ℝ) * ‖x - a‖) := by
            gcongr
            exact happ x hxU a haU
        _ = (1 / 2 : ℝ) * ‖x - a‖ := by rw [← mul_assoc, hNc]
        _ ≤ 1 * R := by gcongr; norm_num
        _ = R := one_mul R
    have hh : ‖h‖ ≤ R := by
      have hsplit : h = (x - a) + (h - (x - a)) := by abel
      rw [hsplit]
      exact (hultra (x - a) (h - (x - a))).trans (max_le hx_ball hbound)
    refine ⟨e h, ⟨h, ?_, rfl⟩, ?_⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using hh
    · simp [h, vadd_eq_add]
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    have hh_norm : ‖h‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
    let y₀ : E := f a +ᵥ e h
    let g : E → E := fun x ↦ x + e.symm (y₀ - f x)
    let s : Set E := Metric.closedBall a R
    have hsc : IsComplete s := Metric.isClosed_closedBall.isComplete
    have hsf : MapsTo g s s := fun x hx ↦ by
      have hxU : x ∈ U := hsub hx
      have haU : a ∈ U := hsub (Metric.mem_closedBall_self hR.le)
      have hx_norm : ‖x - a‖ ≤ R := by simpa [s, Metric.mem_closedBall, dist_eq_norm] using hx
      have hdiff : g x - a = h - e.symm (f x - f a - e (x - a)) := by
        simp only [g, y₀, vadd_eq_add, map_sub, map_add, ContinuousLinearEquiv.symm_apply_apply]
        abel
      have hbound : ‖-(e.symm (f x - f a - e (x - a)))‖ ≤ R := by
        rw [norm_neg]
        calc ‖e.symm (f x - f a - e (x - a))‖
            ≤ (N : ℝ) * ‖f x - f a - e (x - a)‖ := (e.symm : E →L[𝕜] E).le_opNorm _
          _ ≤ (N : ℝ) * ((c : ℝ) * ‖x - a‖) := by
              gcongr
              exact happ x hxU a haU
          _ = (1 / 2 : ℝ) * ‖x - a‖ := by rw [← mul_assoc, hNc]
          _ ≤ 1 * R := by gcongr; norm_num
          _ = R := one_mul R
      have hga : ‖g x - a‖ ≤ R := by
        rw [hdiff, sub_eq_add_neg]
        exact (hultra h _).trans (max_le hh_norm hbound)
      simpa [s, Metric.mem_closedBall, dist_eq_norm] using hga
    have hlip : LipschitzWith (1 / 2 : ℝ≥0) (hsf.restrict g s s) := by
      refine lipschitzWith_iff_dist_le_mul.mpr fun x₁ x₂ ↦ ?_
      have hx₁U : x₁.val ∈ U := hsub x₁.property
      have hx₂U : x₂.val ∈ U := hsub x₂.property
      have hdiff : g x₁.val - g x₂.val = -e.symm (f x₁.val - f x₂.val - e (x₁.val - x₂.val)) := by
        simp only [g, map_sub, ContinuousLinearEquiv.symm_apply_apply]
        abel
      change dist (g x₁.val) (g x₂.val) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x₁.val x₂.val
      rw [dist_eq_norm, dist_eq_norm, hdiff, norm_neg]
      calc ‖e.symm (f x₁.val - f x₂.val - e (x₁.val - x₂.val))‖
          ≤ (N : ℝ) * ‖f x₁.val - f x₂.val - e (x₁.val - x₂.val)‖ :=
              (e.symm : E →L[𝕜] E).le_opNorm _
        _ ≤ (N : ℝ) * ((c : ℝ) * ‖x₁.val - x₂.val‖) := by
            gcongr
            exact happ x₁.val hx₁U x₂.val hx₂U
        _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖x₁.val - x₂.val‖ := by
            rw [← mul_assoc, hNc]
            norm_num
    have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hsf.restrict g s s) := ⟨by norm_num, hlip⟩
    obtain ⟨x, hx, hfix, _⟩ := hcontr.exists_fixedPoint' hsc hsf
      (Metric.mem_closedBall_self hR.le) (edist_ne_top a (g a))
    have hfx : f x = y₀ := by
      have h0 : e.symm (y₀ - f x) = 0 := by
        have hfix' : x + e.symm (y₀ - f x) = x := hfix
        simpa using congrArg (fun z ↦ z - x) hfix'
      exact (sub_eq_zero.mp (e.symm.injective (by simpa using h0))).symm
    exact ⟨x, hx, hfx⟩

omit [CompleteSpace 𝕜] in
private theorem pi_norm_add_le_max_pure {n : ℕ} (x y : Fin n → 𝕜) :
    @norm (Fin n → 𝕜) (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _ _).toNorm (x + y) ≤
      max (@norm (Fin n → 𝕜) (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _ _).toNorm x)
        (@norm (Fin n → 𝕜) (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _ _).toNorm y) := by
  let instPi : NormedAddCommGroup (Fin n → 𝕜) :=
    @Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _ _
  have hr : 0 ≤ max (@norm (Fin n → 𝕜) instPi.toNorm x)
      (@norm (Fin n → 𝕜) instPi.toNorm y) :=
    le_max_of_le_left (@norm_nonneg (Fin n →
      𝕜) instPi.toSeminormedAddCommGroup.toSeminormedAddGroup x)
  rw [@pi_norm_le_iff_of_nonneg (Fin n) (fun _ ↦ 𝕜) _ _ _ _ hr]
  intro i
  exact (IsUltrametricDist.norm_add_le_max (x i) (y i)).trans
    (max_le_max
      (@norm_le_pi_norm (Fin n) (fun _ ↦ 𝕜) _ _ x i)
      (@norm_le_pi_norm (Fin n) (fun _ ↦ 𝕜) _ _ y i))

private theorem analyticAt_smallBall_pure {n : ℕ}
    (hn : 0 < n) {f : (Fin n → 𝕜) → (Fin n → 𝕜)} {z₀ : Fin n → 𝕜}
    (hf : AnalyticAt 𝕜 f z₀)
    (hdet : (fderiv 𝕜 f z₀ : (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)).toMatrix'.det ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧
      InjOn f
        (@Metric.ball (Fin n → 𝕜)
          (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _).toPseudoMetricSpace z₀ ε) ∧
      (∀ (a : Fin n → 𝕜) (R : ℝ), 0 < R →
        @Metric.closedBall (Fin n → 𝕜)
            (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _).toPseudoMetricSpace a R ⊆
          @Metric.ball (Fin n → 𝕜)
            (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _).toPseudoMetricSpace z₀ ε →
        f '' @Metric.closedBall (Fin n → 𝕜)
            (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _).toPseudoMetricSpace a R =
          f a +ᵥ (fderiv 𝕜 f z₀ ''
            @Metric.closedBall (Fin n → 𝕜)
              (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _).toPseudoMetricSpace 0 R)) := by
  let e : (Fin n → 𝕜) ≃L[𝕜] (Fin n → 𝕜) :=
    continuousLinearEquivOfDetNeZeroPure (fderiv 𝕜 f z₀) hdet
  have he_coe : (e : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) = fderiv 𝕜 f z₀ := by
    ext x
    rfl
  have hnot : ¬ Subsingleton (Fin n → 𝕜) := fun hsub ↦
    one_ne_zero (congrFun (@Subsingleton.elim _ hsub (Pi.single ⟨0, hn⟩ 1) 0) ⟨0, hn⟩)
  have hN_pos : 0 < ‖(e.symm : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜))‖₊ :=
    e.subsingleton_or_nnNorm_symm_pos.resolve_left hnot
  set N : ℝ≥0 := ‖(e.symm : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜))‖₊
  set c : ℝ≥0 := (2 * N)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (mul_pos two_pos hN_pos)
  have hstrict : HasStrictFDerivAt f (e : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) z₀ := by
    rw [he_coe]
    exact hf.hasStrictFDerivAt
  obtain ⟨U, hU_nhds, happ⟩ := hstrict.approximates_deriv_on_nhds (Or.inr hc_pos)
  obtain ⟨ε, hε, hU_ball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have happ₀ : ApproximatesLinearOn f (e : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜))
      (Metric.ball z₀ ε) c :=
    happ.mono_set (fun z hz ↦ hU_ball hz)
  have hc_lt : c < N⁻¹ := by
    simp only [c]
    rw [inv_lt_inv₀ (mul_pos two_pos hN_pos) hN_pos]
    exact lt_mul_of_one_lt_left hN_pos one_lt_two
  refine ⟨ε, hε, happ₀.injOn (Or.inr hc_lt), fun a R hR hsub ↦ ?_⟩
  have h1 := @closedBall_image_linear_of_approximates_abs 𝕜 _ (Fin n → 𝕜)
    _ _ _
    pi_norm_add_le_max_pure f e _ happ₀ hN_pos a R hR hsub
  simpa only [he_coe] using h1

end PureNormed

section LocalAnalytic

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private theorem analyticAt_smallBall_transport
    {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [IsUltrametricDist 𝕜]
    {n : ℕ} (τPi : TopologicalSpace (Fin n → 𝕜))
    (hτPi : (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _ _).toUniformSpace.toTopologicalSpace =
      τPi)
    (hn : 0 < n) {f : (Fin n → 𝕜) → (Fin n → 𝕜)} {z₀ : Fin n → 𝕜}
    (hf : AnalyticAt 𝕜 f z₀)
    (hdet :
      (@fderiv 𝕜 _ (Fin n → 𝕜) _ _ τPi (Fin n → 𝕜) _ _ τPi f z₀ :
        (Fin n → 𝕜) →ₗ[𝕜] (Fin n → 𝕜)).toMatrix'.det ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧
      InjOn f
        (@Metric.ball (Fin n → 𝕜)
          (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _ _).toPseudoMetricSpace z₀ ε) ∧
      (∀ (a : Fin n → 𝕜) (R : ℝ), 0 < R →
        @Metric.closedBall (Fin n → 𝕜)
            (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _ _).toPseudoMetricSpace a R ⊆
          @Metric.ball (Fin n → 𝕜)
            (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _ _).toPseudoMetricSpace z₀ ε →
        f '' @Metric.closedBall (Fin n → 𝕜)
            (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _ _).toPseudoMetricSpace a R =
          f a +ᵥ
            (@fderiv 𝕜 _ (Fin n → 𝕜) _ _ τPi (Fin n → 𝕜) _ _ τPi f z₀ ''
              @Metric.closedBall (Fin n → 𝕜)
                (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ 𝕜) _ _).toPseudoMetricSpace 0 R)) := by
  cases hτPi
  exact analyticAt_smallBall_pure hn hf hdet

/-- A locally analytic `K`-valued function on `Fin n → K` that does not vanish at `z₀` has
constant normalized absolute value on a small coordinate ball around `z₀`. -/
theorem analyticAt_abs_const_on_coordBall {n : ℕ} {g : (Fin n → K) → K} {z₀ : Fin n → K}
    (hg : let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
          AnalyticAt K g z₀)
    (hg0 : g z₀ ≠ 0) :
    ∃ m₀ : ℤ, ∀ z ∈ coordBall K n z₀ m₀,
      TauCeti.normalizedAbsoluteValue K (g z) = TauCeti.normalizedAbsoluteValue K (g z₀) := by
  let instNorm : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  have hultra : IsUltrametricDist K := TauCeti.normalizedNormedField_isUltrametricDist K
  obtain ⟨ε, hε, hball⟩ := @analyticAt_norm_const_pure K instNorm hultra n g z₀ hg hg0
  have hopen : IsOpen
      (@Metric.ball (Fin n → K)
        (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ K) _ _).toPseudoMetricSpace z₀ ε) := by
    rw [← pi_normedTopologicalSpace_eq K n]
    exact @Metric.isOpen_ball (Fin n → K)
      (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ K) _ _).toPseudoMetricSpace z₀ ε
  obtain ⟨m₀, _, hm₀⟩ := exists_coordBall_subset_of_isOpen K hopen
    (@Metric.mem_ball_self (Fin n → K)
      (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ K) _ _).toPseudoMetricSpace z₀ ε hε) 0
  refine ⟨m₀, fun z hz ↦ ?_⟩
  have heq_norm := hball z (hm₀ hz)
  rw [TauCeti.normalizedNormedField_norm_def, TauCeti.normalizedNormedField_norm_def] at heq_norm
  exact NNRat.cast_inj.mp heq_norm

private theorem haarProd_image_fderiv_eq [MeasurableSpace K] [BorelSpace K] {n : ℕ}
    (L : (Fin n → K) →ₗ[K] (Fin n → K))
    (hdet : L.toMatrix'.det ≠ 0) (s : Set (Fin n → K)) :
    haarProd K n (L '' s) =
      ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K L.toMatrix'.det) *
        haarProd K n s := by
  let M : Matrix (Fin n) (Fin n) K := L.toMatrix'
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let eLin : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofLinearMap L M⁻¹.mulVecLin
      (LinearMap.ext fun x ↦ by
        change L (M⁻¹.mulVec x) = x
        rw [← LinearMap.toMatrix'_mulVec L (M⁻¹.mulVec x),
          Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec])
      (LinearMap.ext fun x ↦ by
        change M⁻¹.mulVec (L x) = x
        rw [← LinearMap.toMatrix'_mulVec L x,
          Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec])
  have heLin_coe : (eLin : (Fin n → K) →ₗ[K] (Fin n → K)) = L := rfl
  have heLin_img : (eLin : (Fin n → K) → (Fin n → K)) '' s = L '' s := rfl
  rw [← heLin_img, haarProd_image_linearEquiv K eLin s, heLin_coe]

/-- **Local analytic change of variables on small coordinate balls**: if
`f : (Fin n → K) → (Fin n → K)` is analytic at `z₀` with invertible Jacobian
`(fderiv K f z₀).toMatrix'.det ≠ 0`, then on a sufficiently small coordinate ball around `z₀`, `f`
is injective, maps subballs onto affine images under `fderiv K f z₀`, and scales `haarProd K n` by
`|det D f(a)|_K`. -/
theorem analyticAt_smallBall_image [MeasurableSpace K] [BorelSpace K] {n : ℕ}
    {f : (Fin n → K) → (Fin n → K)} {z₀ : Fin n → K}
    (hf : let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
          AnalyticAt K f z₀)
    (hdet : let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
            (fderiv K f z₀ : (Fin n → K) →ₗ[K] (Fin n → K)).toMatrix'.det ≠ 0) :
    ∃ m₀ : ℤ,
      InjOn f (coordBall K n z₀ m₀) ∧
      ∀ a ∈ coordBall K n z₀ m₀, ∀ m ≥ m₀,
        (let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
         f '' coordBall K n a m = f a +ᵥ (fderiv K f z₀ '' coordBall K n 0 m)) ∧
        (let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
         haarProd K n (f '' coordBall K n a m) =
           ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K
             (fderiv K f a : (Fin n → K) →ₗ[K] (Fin n → K)).toMatrix'.det) *
           haarProd K n (coordBall K n a m)) := by
  let instNorm : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  have hcomp : CompleteSpace K := TauCeti.normalizedNormedField_completeSpace K
  have hultra : IsUltrametricDist K := TauCeti.normalizedNormedField_isUltrametricDist K
  have _ : Measure.IsAddHaarMeasure (haarProd K n) := isAddHaarMeasure_haarProd K n
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, fun x _ y _ _ ↦ Subsingleton.elim x y, fun a _ m _ ↦ ⟨?_, ?_⟩⟩
    · ext y
      refine ⟨fun _ ↦ ⟨0, ?_, ?_⟩, fun _ ↦ ⟨a, (mem_coordBall_iff K).mpr fun i ↦ i.elim0, ?_⟩⟩
      · exact ⟨0, (mem_coordBall_iff K).mpr fun i ↦ i.elim0, map_zero _⟩
      · exact Subsingleton.elim _ y
      · exact Subsingleton.elim (f a) y
    · have h1 : coordBall K 0 a m = Set.univ := by
        ext x
        simp [(mem_coordBall_iff K)]
      have h2 : f '' coordBall K 0 a m = Set.univ := by
        ext y
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨a, h1 ▸ trivial, Subsingleton.elim (f a) y⟩⟩
      dsimp only
      rw [h2, h1, Matrix.det_isEmpty, map_one]
      simp
  · obtain ⟨ε, hε, hinj, himg_ball⟩ :=
      @analyticAt_smallBall_transport K instNorm hcomp hultra n _
        (pi_normedTopologicalSpace_eq K n) (Nat.pos_of_ne_zero hn) f z₀ hf hdet
    have hopen_ball : IsOpen
        (@Metric.ball (Fin n → K)
          (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ K) _ _).toPseudoMetricSpace z₀ ε) := by
      rw [← pi_normedTopologicalSpace_eq K n]
      exact @Metric.isOpen_ball (Fin n → K)
        (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ K) _ _).toPseudoMetricSpace z₀ ε
    obtain ⟨m₁, _, hm₁⟩ := exists_coordBall_subset_of_isOpen K hopen_ball
      (@Metric.mem_ball_self (Fin n → K)
        (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ K) _ _).toPseudoMetricSpace z₀ ε hε) 0
    obtain ⟨m_det, hm_det⟩ := analyticAt_abs_const_on_coordBall K (analyticAt_jacobianDet hf) hdet
    let m₀ := max m₁ m_det
    have hm₀_sub₁ : coordBall K n z₀ m₀ ⊆ coordBall K n z₀ m₁ := fun x hx i ↦
      valBall_antitone (le_max_left m₁ m_det) (hx i)
    have hm₀_sub_det : coordBall K n z₀ m₀ ⊆ coordBall K n z₀ m_det := fun x hx i ↦
      valBall_antitone (le_max_right m₁ m_det) (hx i)
    refine ⟨m₀, hinj.mono (hm₀_sub₁.trans hm₁), fun a ha m hm ↦ ?_⟩
    have hsub_a : coordBall K n a m ⊆
        @Metric.ball (Fin n → K)
          (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ K) _ _).toPseudoMetricSpace z₀ ε := by
      intro x hx
      refine hm₁ (hm₀_sub₁ ?_)
      rw [coordBall_eq_of_mem K ha]
      intro i
      exact valBall_antitone hm (hx i)
    have hq_pos : (0 : ℝ) < Nat.card 𝓀[K] := Nat.cast_pos.mpr Nat.card_pos
    have hR_pos : 0 < (Nat.card 𝓀[K] : ℝ) ^ (-m) := zpow_pos hq_pos (-m)
    have hsub_closed :
        @Metric.closedBall (Fin n → K)
            (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ K) _ _).toPseudoMetricSpace
            a ((Nat.card 𝓀[K] : ℝ) ^ (-m)) ⊆
          @Metric.ball (Fin n → K)
            (@Pi.normedAddCommGroup (Fin n) (fun _ ↦ K) _ _).toPseudoMetricSpace z₀ ε := by
      simpa only [← coordBall_eq_closedBall_pure K a m] using hsub_a
    have himg : f '' coordBall K n a m =
        f a +ᵥ (fderiv K f z₀ '' coordBall K n 0 m) := by
      rw [coordBall_eq_closedBall_pure K a m, coordBall_eq_closedBall_pure K 0 m]
      exact himg_ball a ((Nat.card 𝓀[K] : ℝ) ^ (-m)) hR_pos hsub_closed
    refine ⟨himg, ?_⟩
    have hdet_eq :
        TauCeti.normalizedAbsoluteValue K (fderiv K f a).toMatrix'.det =
        TauCeti.normalizedAbsoluteValue K (fderiv K f z₀).toMatrix'.det :=
      hm_det a (hm₀_sub_det ha)
    rw [himg, measure_vadd]
    have hlin := haarProd_image_fderiv_eq K
      (fderiv K f z₀ : (Fin n → K) →ₗ[K] (Fin n → K)) hdet (coordBall K n 0 m)
    have himg_coe : ((fderiv K f z₀ : (Fin n → K) →ₗ[K] (Fin n → K)) :
        (Fin n → K) → (Fin n → K)) '' coordBall K n 0 m =
        fderiv K f z₀ '' coordBall K n 0 m := rfl
    rw [← himg_coe, hlin, ← hdet_eq, haarProd_coordBall, haarProd_coordBall]

end LocalAnalytic

end PaperLib.LocalField
