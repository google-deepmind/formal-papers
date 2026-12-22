/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GeometricRigidity

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Dyadic Tree Telescoping and Finite Connected Open-Cover Patching for Geometric Rigidity

This module isolates the reusable analytic and combinatorial patching machinery underlying global
$L^2$ geometric rigidity on bounded connected Lipschitz domains, entirely under standard Lean
axioms:

* restriction of vector-valued $W^{1,2}$ regularity to open subsets;
* pairwise rotation comparison across overlapping subsets;
* finite connected open-cover patching to a global quantitative geometric rigidity bound;
* horizontal dyadic multi-index ancestor maps, fiber cardinality bounds, and weighted $L^2$
  telescoping along dyadic Whitney trees in arbitrary seminormed additive commutative groups.

## Main declarations

* `PaperLib.GeometricRigidity.MemVectorW12.mono`: restriction of `MemVectorW12` to open subsets.
* `PaperLib.GeometricRigidity.pair_rotation_bound`: overlap comparison for two approximating
  matrices.
* `PaperLib.GeometricRigidity.exists_hasGeometricRigidityBound_of_finite_open_cover`: finite
  connected open-cover patching to `HasGeometricRigidityBound U C`.
* `PaperLib.GeometricRigidity.dyadicAnc`, `PaperLib.GeometricRigidity.dyadicAnc_apply_val`,
  `PaperLib.GeometricRigidity.dyadicAnc_refl`, `PaperLib.GeometricRigidity.dyadicAnc_succ_left`,
  `PaperLib.GeometricRigidity.card_dyadicAnc_fiber_le`: horizontal dyadic ancestor map and fiber
  bounds.
* `PaperLib.GeometricRigidity.dyadic_tree_weighted_sum_bound`: weighted squared-norm telescoping
  bound along a dyadic tree with volume weights $2^{-nk}$.
-/

public section

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology

open GeometricRigidity

namespace PaperLib.GeometricRigidity

/-! ### 1. Restriction of $W^{1,2}$ Regularity and Auxiliary Estimates -/

/-- Restricting a vector-valued $W^{1,2}$ map `(v, Dv)` from an open set `U` to an open subset
`V ≤ U` preserves `MemVectorW12`. -/
theorem MemVectorW12.mono {n : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dv : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (h : MemVectorW12 U v Dv) (hVU : V ≤ U) : MemVectorW12 V v Dv :=
  memVectorW12_iff.mpr ⟨h.hasWeakFDerivOn.mono hVU,
    h.memLp_value.mono_measure (Measure.restrict_mono hVU le_rfl),
    h.memLp_fderivMatrix.mono_measure (Measure.restrict_mono hVU le_rfl)⟩

private theorem norm_sub_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (A B C : E) :
    ‖A - B‖ ^ 2 ≤ 2 * ‖C - A‖ ^ 2 + 2 * ‖C - B‖ ^ 2 := by
  have htri : ‖A - B‖ ≤ ‖C - A‖ + ‖C - B‖ := by
    calc ‖A - B‖ = ‖(C - B) - (C - A)‖ := by rw [sub_sub_sub_cancel_left]
      _ ≤ ‖C - B‖ + ‖C - A‖ := norm_sub_le _ _
      _ = ‖C - A‖ + ‖C - B‖ := add_comm _ _
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖C - A‖ - ‖C - B‖)]

private theorem volume_real_pos_of_open {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : IsOpen s) (hne : s.Nonempty) (hbdd : IsBounded s) : 0 < volume.real s :=
  ENNReal.toReal_pos (hs.measure_pos volume hne).ne' hbdd.measure_lt_top.ne

private theorem setIntegral_mono_subset {n : ℕ} {s t : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IntegrableOn f t volume) (hf0 : ∀ x, 0 ≤ f x) (hst : s ⊆ t) :
    ∫ x in s, f x ≤ ∫ x in t, f x :=
  setIntegral_mono_set hf (Eventually.of_forall hf0)
    (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hst, measure_empty]))

private theorem integrable_add_fun {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ := hf.add hg

private theorem integrable_finset_sum_aux {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact integrable_add_fun (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_aux {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ x, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h2 : ∀ i ∈ t, Integrable (f i) volume := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t)) (integrable_finset_sum_aux t h2), ih h2]

private theorem setIntegral_biUnion_le_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {S : Set (EuclideanSpace ℝ (Fin n))} {V : ι → Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IntegrableOn f S volume) (hf0 : ∀ x, 0 ≤ f x)
    (hVm : ∀ i ∈ s, MeasurableSet (V i)) (hVsub : ∀ i ∈ s, V i ⊆ S) :
    ∫ x in ⋃ i ∈ s, V i, f x ≤ ∑ i ∈ s, ∫ x in V i, f x := by
  have hUm : MeasurableSet (⋃ i ∈ s, V i) := Finset.measurableSet_biUnion s hVm
  have hintV : ∀ i ∈ s, Integrable ((V i).indicator f) volume := fun i hi ↦
    (hf.mono_set (hVsub i hi)).integrable_indicator (hVm i hi)
  calc ∫ x in ⋃ i ∈ s, V i, f x
      = ∫ x, (⋃ i ∈ s, V i).indicator f x := (integral_indicator hUm).symm
    _ ≤ ∫ x, ∑ i ∈ s, (V i).indicator f x := by
        refine integral_mono ((hf.mono_set (iUnion₂_subset hVsub)).integrable_indicator hUm)
          (integrable_finset_sum_aux s hintV) fun x ↦ ?_
        by_cases hx : x ∈ ⋃ i ∈ s, V i
        · rw [Set.indicator_of_mem hx]
          rcases mem_iUnion₂.mp hx with ⟨i₀, hi₀, hxi₀⟩
          exact (Set.indicator_of_mem hxi₀ f).symm.trans_le
            (Finset.single_le_sum (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ hf0 _) x) hi₀)
        · rw [Set.indicator_of_notMem hx]
          exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ hf0 _) x
    _ = ∑ i ∈ s, ∫ x, (V i).indicator f x := integral_finset_sum_aux s hintV
    _ = ∑ i ∈ s, ∫ x in V i, f x := Finset.sum_congr rfl fun i hi ↦ integral_indicator (hVm i hi)

/-- Overlap comparison for two approximating matrices: on any common subset `W ⊆ V₁ ∩ V₂` inside a
bounded open set `U`, `volume.real W * ‖R₁ - R₂‖ ^ 2` is bounded by twice the sum of the squared
$L^2$ deviations of `fderivMatrix (Dv x)` from `R₁` on `V₁` and from `R₂` on `V₂`. -/
theorem pair_rotation_bound {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dv : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hv : MemVectorW12 U v Dv) (hbdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    {V₁ V₂ W : Set (EuclideanSpace ℝ (Fin n))}
    (hV₁ : V₁ ⊆ U) (hV₂ : V₂ ⊆ U) (hW₁ : W ⊆ V₁) (hW₂ : W ⊆ V₂)
    (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ) :
    volume.real W * ‖R₁ - R₂‖ ^ 2 ≤
      2 * (∫ x in V₁, ‖fderivMatrix (Dv x) - R₁‖ ^ 2) +
        2 * (∫ x in V₂, ‖fderivMatrix (Dv x) - R₂‖ ^ 2) := by
  have hWsub : W ⊆ U := hW₁.trans hV₁
  have hWfin : volume W ≠ ⊤ := (hbdd.subset hWsub).measure_lt_top.ne
  have h1 := (hv.integrableOn_norm_sub_sq hbdd R₁).mono_set hWsub
  have h2 := (hv.integrableOn_norm_sub_sq hbdd R₂).mono_set hWsub
  calc volume.real W * ‖R₁ - R₂‖ ^ 2
      = ∫ _x in W, ‖R₁ - R₂‖ ^ 2 := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in W, (2 * ‖fderivMatrix (Dv x) - R₁‖ ^ 2 + 2 * ‖fderivMatrix (Dv x) - R₂‖ ^ 2) :=
        setIntegral_mono (integrableOn_const (C := ‖R₁ - R₂‖ ^ 2) (hs := hWfin))
          (integrable_add_fun (h1.const_mul 2) (h2.const_mul 2))
          fun x ↦ norm_sub_sq_le_two_mul R₁ R₂ (fderivMatrix (Dv x))
    _ = 2 * (∫ x in W, ‖fderivMatrix (Dv x) - R₁‖ ^ 2) +
          2 * (∫ x in W, ‖fderivMatrix (Dv x) - R₂‖ ^ 2) := by
        rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ 2 * (∫ x in V₁, ‖fderivMatrix (Dv x) - R₁‖ ^ 2) +
          2 * (∫ x in V₂, ‖fderivMatrix (Dv x) - R₂‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (setIntegral_mono_subset
          ((hv.integrableOn_norm_sub_sq hbdd R₁).mono_set hV₁) (fun _ ↦ sq_nonneg _) hW₁)
          zero_le_two) (mul_le_mul_of_nonneg_left (setIntegral_mono_subset
          ((hv.integrableOn_norm_sub_sq hbdd R₂).mono_set hV₂) (fun _ ↦ sq_nonneg _) hW₂)
          zero_le_two)

private theorem geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    ∑ d ∈ Finset.range M, q ^ d ≤ (1 - q)⁻¹ := by
  rw [geom_sum_eq hq1.ne]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [show (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) by
    field_simp [h1q.ne', sub_ne_zero.mpr hq1.ne]; ring,
    div_le_iff₀ h1q, inv_mul_cancel₀ h1q.ne']
  linarith [pow_nonneg hq0 M]

private theorem weighted_cauchy_schwarz_pow {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (k : ℕ)
    (a : ℕ → ℝ) :
    (∑ ℓ ∈ Finset.range (k + 1), a ℓ) ^ 2 ≤
      (1 - w)⁻¹ * ∑ ℓ ∈ Finset.range (k + 1), w⁻¹ ^ (k - ℓ) * (a ℓ) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k + 1))
    (fun ℓ ↦ √(w ^ (k - ℓ))) (fun ℓ ↦ a ℓ / √(w ^ (k - ℓ)))
  have hL : ∑ ℓ ∈ Finset.range (k + 1), √(w ^ (k - ℓ)) * (a ℓ / √(w ^ (k - ℓ))) =
      ∑ ℓ ∈ Finset.range (k + 1), a ℓ :=
    Finset.sum_congr rfl fun ℓ _ ↦ mul_div_cancel₀ _ (Real.sqrt_pos.mpr (pow_pos hw0 _)).ne'
  have hR1 : ∑ ℓ ∈ Finset.range (k + 1), (√(w ^ (k - ℓ))) ^ 2 ≤ (1 - w)⁻¹ := by
    rw [Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [Real.sq_sqrt (pow_nonneg hw0.le _), show k - ℓ = k + 1 - 1 - ℓ by omega],
      Finset.sum_range_reflect (fun d ↦ w ^ d) (k + 1)]
    exact geom_sum_le_inv_one_sub hw0.le hw1 (k + 1)
  have hR2 : ∑ ℓ ∈ Finset.range (k + 1), (a ℓ / √(w ^ (k - ℓ))) ^ 2 =
      ∑ ℓ ∈ Finset.range (k + 1), w⁻¹ ^ (k - ℓ) * (a ℓ) ^ 2 :=
    Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [div_pow, Real.sq_sqrt (pow_nonneg hw0.le _), div_eq_mul_inv, inv_pow, mul_comm]
  rw [hL, hR2] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hR1
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr hw0.le) _) (sq_nonneg _)))

/-! ### 2. Finite Connected Open-Cover Patching -/

/-- **Finite connected open-cover patching for $L^2$ geometric rigidity**: if a connected bounded
open set `U ⊂ ℝⁿ` is covered by finitely many nonempty open subsets `V i ⊆ U`, each admitting a
uniform $L^2$ geometric rigidity estimate controlled by the global $\mathrm{SO}(n)$-distance energy
on `U`, then `U` satisfies a global quantitative geometric rigidity bound
`HasGeometricRigidityBound U C` for some `C > 0`. -/
theorem exists_hasGeometricRigidityBound_of_finite_open_cover {n m : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    (hconn : IsConnected (U : Set (EuclideanSpace ℝ (Fin n))))
    (hbdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    {V : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hVopen : ∀ i, IsOpen (V i)) (hVne : ∀ i, (V i).Nonempty)
    (hVsub : ∀ i, V i ⊆ (U : Set (EuclideanSpace ℝ (Fin n))))
    (hUcov : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ i, V i)
    {C_loc : Fin m → ℝ} (hC_loc : ∀ i, 0 < C_loc i)
    (hloc : ∀ (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (Dv : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))),
      MemVectorW12 U v Dv → ∀ i : Fin m,
        ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
          ∫ x in V i, ‖fderivMatrix (Dv x) - R‖ ^ 2 ≤
            C_loc i * ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
              (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2) :
    ∃ C : ℝ, 0 < C ∧ HasGeometricRigidityBound U C := by
  have hm : 0 < m := by
    rcases hconn.nonempty with ⟨x₀, hx₀⟩
    rcases mem_iUnion.mp (hUcov hx₀) with ⟨i₀, _⟩; exact Fin.pos i₀
  let i₀ : Fin m := ⟨0, hm⟩
  let Adj : Fin m → Fin m → Prop := fun i j ↦ (V i ∩ V j).Nonempty
  have hreach : ∀ j : Fin m, Relation.ReflTransGen Adj i₀ j := by
    let S : Set (Fin m) := {j | Relation.ReflTransGen Adj i₀ j}
    let A : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i ∈ S, V i
    let B : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i ∈ Sᶜ, V i
    have hUAB : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ A ∪ B := fun x hx ↦ by
      rcases mem_iUnion.mp (hUcov hx) with ⟨i, hxi⟩
      by_cases hi : i ∈ S
      · exact Or.inl (mem_biUnion hi hxi)
      · exact Or.inr (mem_biUnion hi hxi)
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x hxA hxB ↦ by
      rcases mem_iUnion₂.mp hxA with ⟨i, hiS, hxi⟩
      rcases mem_iUnion₂.mp hxB with ⟨j, hjS, hxj⟩
      exact hjS (Relation.ReflTransGen.tail hiS ⟨x, hxi, hxj⟩)
    have hUAne : ((U : Set (EuclideanSpace ℝ (Fin n))) ∩ A).Nonempty := by
      rcases hVne i₀ with ⟨x, hx⟩
      exact ⟨x, hVsub i₀ hx, mem_biUnion Relation.ReflTransGen.refl hx⟩
    have hUBempty : ¬ ((U : Set (EuclideanSpace ℝ (Fin n))) ∩ B).Nonempty := fun hUBne ↦ by
      rcases hconn.isPreconnected A B (isOpen_biUnion fun i _ ↦ hVopen i)
        (isOpen_biUnion fun i _ ↦ hVopen i) hUAB hUAne hUBne with ⟨x, _, hxA, hxB⟩
      exact Set.disjoint_left.mp hdisj hxA hxB
    intro j; by_contra hj; rcases hVne j with ⟨x, hx⟩
    exact hUBempty ⟨x, hVsub j hx, mem_biUnion hj hx⟩
  let stepConst : Fin m → Fin m → ℝ := fun i j ↦
    √(2 * (C_loc i + C_loc j) / volume.real (V i ∩ V j))
  have hpath_const : ∀ j : Fin m, ∃ K : ℝ, 0 ≤ K ∧
      ∀ (E : ℝ) (R : Fin m → Matrix (Fin n) (Fin n) ℝ), 0 ≤ E →
        (∀ a b, Adj a b → ‖R a - R b‖ ≤ stepConst a b * √E) → ‖R i₀ - R j‖ ≤ K * √E := by
    intro j; induction hreach j with
    | refl => exact ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩
    | @tail b c _ hab ih =>
      rcases ih with ⟨K₁, hK₁, hbound⟩
      refine ⟨K₁ + stepConst b c, add_nonneg hK₁ (Real.sqrt_nonneg _), fun E R hE hedge ↦ ?_⟩
      calc ‖R i₀ - R c‖ = ‖(R i₀ - R b) + (R b - R c)‖ := by abel_nf
        _ ≤ ‖R i₀ - R b‖ + ‖R b - R c‖ := norm_add_le _ _
        _ ≤ K₁ * √E + stepConst b c * √E := add_le_add (hbound E R hE hedge) (hedge b c hab)
        _ = (K₁ + stepConst b c) * √E := by ring
  choose K hK_nonneg hK_bound using hpath_const
  let Csq : ℝ := ∑ i : Fin m, (2 * C_loc i + 2 * volume.real (V i) * (K i) ^ 2)
  have hCsq_pos : 0 < Csq :=
    lt_of_lt_of_le (add_pos_of_pos_of_nonneg (by linarith [hC_loc i₀])
      (mul_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg) (sq_nonneg _)))
      (Finset.single_le_sum (fun i _ ↦ add_nonneg (by linarith [hC_loc i])
        (mul_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg) (sq_nonneg _)))
        (Finset.mem_univ i₀))
  refine ⟨√Csq, Real.sqrt_pos.mpr hCsq_pos,
    hasGeometricRigidityBound_iff.mpr ⟨hbdd, Real.sqrt_nonneg _, fun v Dv hv ↦ ?_⟩⟩
  set E : ℝ := ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
    (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2
  have hE_nonneg : 0 ≤ E := integral_nonneg fun _ ↦ sq_nonneg _
  choose R hR_mem hR_bound using hloc v Dv hv
  have hedge : ∀ a b : Fin m, Adj a b → ‖R a - R b‖ ≤ stepConst a b * √E := by
    intro a b hab
    have hvol := volume_real_pos_of_open ((hVopen a).inter (hVopen b)) hab
      (hbdd.subset (inter_subset_left.trans (hVsub a)))
    have hpair := pair_rotation_bound hv hbdd (hVsub a) (hVsub b)
      inter_subset_left inter_subset_right (R a) (R b)
    have hsq : ‖R a - R b‖ ^ 2 ≤ (2 * (C_loc a + C_loc b) / volume.real (V a ∩ V b)) * E := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hvol, mul_comm (‖R a - R b‖ ^ 2)]
      have ha := hR_bound a; have hb := hR_bound b; linarith
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq
      (Real.sqrt_mul (div_nonneg (by linarith [hC_loc a, hC_loc b]) hvol.le) E)
  refine ⟨R i₀, hR_mem i₀, ?_⟩
  rw [Real.sq_sqrt hCsq_pos.le]
  have hUeq : (U : Set (EuclideanSpace ℝ (Fin n))) = ⋃ i ∈ (Finset.univ : Finset (Fin m)), V i :=
    Subset.antisymm (fun x hx ↦ by
      rcases mem_iUnion.mp (hUcov hx) with ⟨i, hxi⟩; exact mem_biUnion (Finset.mem_univ i) hxi)
      (iUnion₂_subset fun i _ ↦ hVsub i)
  have hU_le : ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))), ‖fderivMatrix (Dv x) - R i₀‖ ^ 2 ≤
      ∑ i : Fin m, ∫ x in V i, ‖fderivMatrix (Dv x) - R i₀‖ ^ 2 := by
    conv_lhs => rw [hUeq]
    exact setIntegral_biUnion_le_sum Finset.univ (hv.integrableOn_norm_sub_sq hbdd (R i₀))
      (fun _ ↦ sq_nonneg _) (fun i _ ↦ (hVopen i).measurableSet) (fun i _ ↦ hVsub i)
  refine hU_le.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hVi_fin : volume (V i) ≠ ⊤ := (hbdd.subset (hVsub i)).measure_lt_top.ne
  have hint_i := (hv.integrableOn_norm_sub_sq hbdd (R i)).mono_set (hVsub i)
  have hKi : ‖R i - R i₀‖ ^ 2 ≤ (K i) ^ 2 * E := by
    have h1 : ‖R i - R i₀‖ ≤ K i * √E := by rw [norm_sub_rev]; exact hK_bound i E R hE_nonneg hedge
    simpa [mul_pow, Real.sq_sqrt hE_nonneg] using pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc ∫ x in V i, ‖fderivMatrix (Dv x) - R i₀‖ ^ 2
      ≤ ∫ x in V i, (2 * ‖fderivMatrix (Dv x) - R i‖ ^ 2 + 2 * ‖R i - R i₀‖ ^ 2) :=
        setIntegral_mono ((hv.integrableOn_norm_sub_sq hbdd (R i₀)).mono_set (hVsub i))
          (integrable_add_fun (hint_i.const_mul 2)
            (integrableOn_const (C := 2 * ‖R i - R i₀‖ ^ 2) (hs := hVi_fin))) fun x ↦ by
            have := norm_sub_sq_le_two_mul (fderivMatrix (Dv x)) (R i₀) (R i)
            rwa [norm_sub_rev (R i) (fderivMatrix (Dv x))] at this
    _ = 2 * (∫ x in V i, ‖fderivMatrix (Dv x) - R i‖ ^ 2) +
          2 * volume.real (V i) * ‖R i - R i₀‖ ^ 2 := by
        rw [integral_add (hint_i.const_mul 2)
          (integrableOn_const (C := 2 * ‖R i - R i₀‖ ^ 2) (hs := hVi_fin)),
          integral_const_mul, setIntegral_const, smul_eq_mul]; ring
    _ ≤ (2 * C_loc i + 2 * volume.real (V i) * (K i) ^ 2) * E := by
        have hRi := hR_bound i; have : 0 ≤ volume.real (V i) := ENNReal.toReal_nonneg; nlinarith

/-! ### 3. Horizontal Dyadic Multi-Index Ancestors and Weighted Tree Telescoping -/

/-- The level-`ℓ` ancestor of a level-`k` horizontal dyadic multi-index `α` (`ℓ ≤ k`), obtained
by coordinatewise integer division by `2 ^ (k - ℓ)`. -/
def dyadicAnc {n m₀ k ℓ : ℕ} (hℓ : ℓ ≤ k) (α : Fin (n - 1) → Fin (m₀ * 2 ^ k)) :
    Fin (n - 1) → Fin (m₀ * 2 ^ ℓ) :=
  fun a ↦ ⟨(α a : ℕ) / 2 ^ (k - ℓ), by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc (α a : ℕ) < m₀ * 2 ^ k := (α a).isLt
      _ = m₀ * 2 ^ ℓ * 2 ^ (k - ℓ) := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hℓ]⟩

/-- The `a`-th coordinate value of `dyadicAnc hℓ α` is `(α a : ℕ) / 2 ^ (k - ℓ)`. -/
@[simp]
theorem dyadicAnc_apply_val {n m₀ k ℓ : ℕ} (hℓ : ℓ ≤ k)
    (α : Fin (n - 1) → Fin (m₀ * 2 ^ k)) (a : Fin (n - 1)) :
    (dyadicAnc hℓ α a : ℕ) = (α a : ℕ) / 2 ^ (k - ℓ) := by rfl

/-- Taking the level-`k` ancestor of a level-`k` dyadic multi-index is the identity. -/
@[simp]
theorem dyadicAnc_refl {n m₀ k : ℕ} (α : Fin (n - 1) → Fin (m₀ * 2 ^ k)) :
    dyadicAnc le_rfl α = α := by
  funext a; ext; rw [dyadicAnc_apply_val, Nat.sub_self, pow_zero, Nat.div_one]

/-- The level-`ℓ` ancestor of a level-`(k + 1)` dyadic multi-index factors through its immediate
level-`k` parent. -/
theorem dyadicAnc_succ_left {n m₀ k ℓ : ℕ} (hℓ : ℓ ≤ k)
    (α : Fin (n - 1) → Fin (m₀ * 2 ^ (k + 1))) :
    dyadicAnc (Nat.le_succ_of_le hℓ) α = dyadicAnc hℓ (dyadicAnc (Nat.le_succ k) α) := by
  funext a; ext
  simp only [dyadicAnc_apply_val, Nat.div_div_eq_div_mul]
  rw [← pow_add]; congr 2; omega

/-- Every level-`ℓ` dyadic multi-index `β` has at most `(2 ^ (n - 1)) ^ (k - ℓ)` descendants at
level `k ≥ ℓ`. -/
theorem card_dyadicAnc_fiber_le {n m₀ k ℓ : ℕ} (hℓ : ℓ ≤ k)
    (β : Fin (n - 1) → Fin (m₀ * 2 ^ ℓ)) :
    (Finset.univ.filter fun α : Fin (n - 1) → Fin (m₀ * 2 ^ k) ↦ dyadicAnc hℓ α = β).card ≤
      (2 ^ (n - 1)) ^ (k - ℓ) := by
  let ψ : (Fin (n - 1) → Fin (m₀ * 2 ^ k)) → (Fin (n - 1) → Fin (2 ^ (k - ℓ))) :=
    fun α a ↦ ⟨(α a : ℕ) % 2 ^ (k - ℓ), Nat.mod_lt _ (by positivity)⟩
  have hinj : Set.InjOn ψ
      (Finset.univ.filter fun α : Fin (n - 1) → Fin (m₀ * 2 ^ k) ↦ dyadicAnc hℓ α = β) := by
    intro α₁ h₁ α₂ h₂ hψ; funext a; ext
    have hdiv : (α₁ a : ℕ) / 2 ^ (k - ℓ) = (α₂ a : ℕ) / 2 ^ (k - ℓ) := by
      have h1 := congrArg (fun f ↦ (f a).val) (Finset.mem_filter.mp h₁).2
      have h2 := congrArg (fun f ↦ (f a).val) (Finset.mem_filter.mp h₂).2
      simpa only [dyadicAnc_apply_val] using h1.trans h2.symm
    have hmod : (α₁ a : ℕ) % 2 ^ (k - ℓ) = (α₂ a : ℕ) % 2 ^ (k - ℓ) := by
      simpa [ψ] using congrArg (fun f ↦ (f a).val) hψ
    rw [← Nat.div_add_mod (α₁ a : ℕ) (2 ^ (k - ℓ)), ← Nat.div_add_mod (α₂ a : ℕ) (2 ^ (k - ℓ)),
      hdiv, hmod]
  calc (Finset.univ.filter fun α : Fin (n - 1) → Fin (m₀ * 2 ^ k) ↦ dyadicAnc hℓ α = β).card
      ≤ (Finset.univ : Finset (Fin (n - 1) → Fin (2 ^ (k - ℓ)))).card :=
        Finset.card_le_card_of_injOn ψ (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = (2 ^ (k - ℓ)) ^ (n - 1) := by simp
    _ = (2 ^ (n - 1)) ^ (k - ℓ) := by rw [← pow_mul, mul_comm, pow_mul]

/-- **Weighted $L^2$ telescoping along a dyadic Whitney tree**: given node values `R k α j` in a
seminormed additive commutative group `M` indexed by dyadic scale `k`, horizontal cell `α`, and
vertical layer `j : Fin m₀`, together with nonnegative node energies `Enode k α j` controlling
vertical-neighbor and parent-child squared jumps weighted by `vol0 * (2 ^ n)⁻¹ ^ k`, the total
volume-weighted squared deviation from the level-`0` ancestor root `R 0 (dyadicAnc _ α) (m₀ - 1)`
across scales `0, …, N` is bounded by an explicit constant times the sum of node energies. -/
theorem dyadic_tree_weighted_sum_bound {n m₀ : ℕ} (hn : 2 ≤ n) (hm₀ : 1 ≤ m₀)
    {M : Type*} [SeminormedAddCommGroup M]
    (R : (k : ℕ) → (Fin (n - 1) → Fin (m₀ * 2 ^ k)) → Fin m₀ → M)
    (Enode : (k : ℕ) → (Fin (n - 1) → Fin (m₀ * 2 ^ k)) → Fin m₀ → ℝ)
    (hEnode_nonneg : ∀ k α j, 0 ≤ Enode k α j) {vol0 : ℝ} (hvol0 : 0 ≤ vol0)
    (hvert_pair : ∀ k (α : Fin (n - 1) → Fin (m₀ * 2 ^ k)) (j : Fin (m₀ - 1)),
      vol0 * ((2 : ℝ) ^ n)⁻¹ ^ k *
        ‖R k α ⟨j.val, by omega⟩ - R k α ⟨j.val + 1, by omega⟩‖ ^ 2 ≤
        (2 : ℝ) ^ (n + 1) * (Enode k α ⟨j.val, by omega⟩ + Enode k α ⟨j.val + 1, by omega⟩))
    (hinter_pair : ∀ k (α : Fin (n - 1) → Fin (m₀ * 2 ^ (k + 1))),
      vol0 * ((2 : ℝ) ^ n)⁻¹ ^ (k + 1) *
        ‖R (k + 1) α ⟨m₀ - 1, by omega⟩ -
          R k (dyadicAnc (Nat.le_succ k) α) ⟨0, by omega⟩‖ ^ 2 ≤
        (2 : ℝ) ^ (n + 1) * (Enode (k + 1) α ⟨m₀ - 1, by omega⟩ +
          Enode k (dyadicAnc (Nat.le_succ k) α) ⟨0, by omega⟩))
    (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), ∑ α : Fin (n - 1) → Fin (m₀ * 2 ^ k), ∑ j : Fin m₀,
      vol0 * ((2 : ℝ) ^ n)⁻¹ ^ k *
        ‖R k α j - R 0 (dyadicAnc (Nat.zero_le k) α) ⟨m₀ - 1, by omega⟩‖ ^ 2) ≤
      12 * (m₀ : ℝ) ^ 2 *
        ((2 : ℝ) ^ (n + 2) + (2 : ℝ) ^ (n + 1) + (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n - 1)) *
        ∑ k ∈ Finset.range (N + 1),
          ∑ α : Fin (n - 1) → Fin (m₀ * 2 ^ k), ∑ j : Fin m₀, Enode k α j := by
  have hm₀_pos : 0 < m₀ := by omega
  have hm₀_cast_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀_pos
  let volBand : ℕ → ℝ := fun k ↦ vol0 * ((2 : ℝ) ^ n)⁻¹ ^ k
  let jTop : Fin m₀ := ⟨m₀ - 1, by omega⟩
  let jBot : Fin m₀ := ⟨0, hm₀_pos⟩
  let bandJump : (ℓ : ℕ) → (Fin (n - 1) → Fin (m₀ * 2 ^ ℓ)) → ℝ := fun ℓ β ↦
    ∑ j : Fin (m₀ - 1), ‖R ℓ β ⟨j.val, by omega⟩ - R ℓ β ⟨j.val + 1, by omega⟩‖
  let interJump : (ℓ : ℕ) → (Fin (n - 1) → Fin (m₀ * 2 ^ ℓ)) → ℝ := fun ℓ β ↦
    match ℓ, β with
    | 0, _ => 0
    | ℓ' + 1, β => ‖R (ℓ' + 1) β jTop - R ℓ' (dyadicAnc (Nat.le_succ ℓ') β) jBot‖
  let S : (ℓ : ℕ) → (Fin (n - 1) → Fin (m₀ * 2 ^ ℓ)) → ℝ := fun ℓ β ↦
    bandJump ℓ β + interJump ℓ β
  set E_sum : ℝ := ∑ k ∈ Finset.range (N + 1),
    ∑ α : Fin (n - 1) → Fin (m₀ * 2 ^ k), ∑ j : Fin m₀, Enode k α j
  have hvert_tele : ∀ k (α : Fin (n - 1) → Fin (m₀ * 2 ^ k)) (j : Fin m₀),
      ‖R k α j - R k α jTop‖ ≤ bandJump k α := by
    intro k α j
    have hgen : ∀ (d : ℕ) (j : Fin m₀), m₀ - 1 - j.val = d →
        ‖R k α j - R k α jTop‖ ≤
          ∑ i ∈ (Finset.univ : Finset (Fin (m₀ - 1))).filter (fun i ↦ j.val ≤ i.val),
            ‖R k α ⟨i.val, by omega⟩ - R k α ⟨i.val + 1, by omega⟩‖ := by
      intro d; induction d with
      | zero =>
        intro j hd; have hj : j = jTop := by ext; dsimp [jTop]; omega
        rw [hj, sub_self, norm_zero]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      | succ d ih =>
        intro j hd
        let j' : Fin m₀ := ⟨j.val + 1, by omega⟩
        let i₀ : Fin (m₀ - 1) := ⟨j.val, by omega⟩
        have hsplit : (Finset.univ.filter fun i : Fin (m₀ - 1) ↦ j.val ≤ i.val) =
            insert i₀ (Finset.univ.filter fun i : Fin (m₀ - 1) ↦ j'.val ≤ i.val) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, i₀, j']; omega
        rw [hsplit, Finset.sum_insert (by simp [i₀, j'])]
        have hstep := ih j' (by dsimp [j']; omega)
        have htri : ‖R k α j - R k α jTop‖ ≤ ‖R k α j - R k α j'‖ + ‖R k α j' - R k α jTop‖ := by
          rw [show R k α j - R k α jTop = (R k α j - R k α j') + (R k α j' - R k α jTop) by
            abel_nf]; exact norm_add_le _ _
        linarith
    exact (hgen (m₀ - 1 - j.val) j rfl).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _)
  have htree_tele : ∀ k (α : Fin (n - 1) → Fin (m₀ * 2 ^ k)) (j : Fin m₀),
      ‖R k α j - R 0 (dyadicAnc (Nat.zero_le k) α) jTop‖ ≤
        ∑ ℓ ∈ Finset.range (k + 1), if hℓ : ℓ ≤ k then S ℓ (dyadicAnc hℓ α) else 0 := by
    intro k; induction k with
    | zero =>
      intro α j; rw [Finset.sum_range_one, dite_eq_left le_rfl, dyadicAnc_refl]
      dsimp only [S, interJump]; linarith [hvert_tele 0 α j]
    | succ k ih =>
      intro α j; let α' := dyadicAnc (Nat.le_succ k) α
      rw [dyadicAnc_succ_left (Nat.zero_le k) α, Finset.sum_range_succ, dite_eq_left le_rfl,
        dyadicAnc_refl]
      have hsum_eq : (∑ ℓ ∈ Finset.range (k + 1),
            if hℓ : ℓ ≤ k + 1 then S ℓ (dyadicAnc hℓ α) else 0) =
          ∑ ℓ ∈ Finset.range (k + 1), if hℓ : ℓ ≤ k then S ℓ (dyadicAnc hℓ α') else 0 :=
        Finset.sum_congr rfl fun ℓ hℓm ↦ by
          have hℓk : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓm)
          rw [dite_eq_left (Nat.le_succ_of_le hℓk), dite_eq_left hℓk, dyadicAnc_succ_left hℓk α]
      rw [hsum_eq]
      have htri : ‖R (k + 1) α j - R 0 (dyadicAnc (Nat.zero_le k) α') jTop‖ ≤
          ‖R (k + 1) α j - R (k + 1) α jTop‖ + ‖R (k + 1) α jTop - R k α' jBot‖ +
            ‖R k α' jBot - R 0 (dyadicAnc (Nat.zero_le k) α') jTop‖ := by
        calc ‖R (k + 1) α j - R 0 (dyadicAnc (Nat.zero_le k) α') jTop‖
            = ‖(R (k + 1) α j - R (k + 1) α jTop) + (R (k + 1) α jTop - R k α' jBot) +
                (R k α' jBot - R 0 (dyadicAnc (Nat.zero_le k) α') jTop)‖ := by abel_nf
          _ ≤ ‖(R (k + 1) α j - R (k + 1) α jTop) + (R (k + 1) α jTop - R k α' jBot)‖ +
                ‖R k α' jBot - R 0 (dyadicAnc (Nat.zero_le k) α') jTop‖ := norm_add_le _ _
          _ ≤ _ := add_le_add_left (norm_add_le _ _) _
      have hv := hvert_tele (k + 1) α j; have hi := ih α' jBot
      dsimp only [S, interJump]; linarith
  have hS_sq_le : ∀ ℓ (β : Fin (n - 1) → Fin (m₀ * 2 ^ ℓ)),
      (S ℓ β) ^ 2 ≤ (m₀ : ℝ) *
        ((∑ j : Fin (m₀ - 1),
          ‖R ℓ β ⟨j.val, by omega⟩ - R ℓ β ⟨j.val + 1, by omega⟩‖ ^ 2) + (interJump ℓ β) ^ 2) := by
    intro ℓ β
    rcases Nat.eq_or_lt_of_le hm₀ with rfl | h2m₀
    · simp [S, bandJump]
    · have hm1_pos : (0 : ℝ) < ((m₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m₀ - 1)
      have hcs1 : (bandJump ℓ β) ^ 2 ≤ ((m₀ - 1 : ℕ) : ℝ) *
          ∑ j : Fin (m₀ - 1), ‖R ℓ β ⟨j.val, by omega⟩ - R ℓ β ⟨j.val + 1, by omega⟩‖ ^ 2 := by
        simpa [bandJump] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m₀ - 1)))
          (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖R ℓ β ⟨j.val, by omega⟩ - R ℓ β ⟨j.val + 1, by omega⟩‖)
      have hm_sub : ((m₀ - 1 : ℕ) : ℝ) + 1 = (m₀ : ℝ) := by
        rw [Nat.cast_sub hm₀, Nat.cast_one]; ring
      have hcs2 : (S ℓ β) ^ 2 ≤ (m₀ : ℝ) *
          ((bandJump ℓ β) ^ 2 / ((m₀ - 1 : ℕ) : ℝ) + (interJump ℓ β) ^ 2) := by
        have hid : (m₀ : ℝ) * ((bandJump ℓ β) ^ 2 / ((m₀ - 1 : ℕ) : ℝ) + (interJump ℓ β) ^ 2) -
            (bandJump ℓ β + interJump ℓ β) ^ 2 =
            (bandJump ℓ β - ((m₀ - 1 : ℕ) : ℝ) * interJump ℓ β) ^ 2 / ((m₀ - 1 : ℕ) : ℝ) := by
          rw [← hm_sub]; field_simp [hm1_pos.ne']; ring
        have : 0 ≤ (bandJump ℓ β - ((m₀ - 1 : ℕ) : ℝ) * interJump ℓ β) ^ 2 /
            ((m₀ - 1 : ℕ) : ℝ) := div_nonneg (sq_nonneg _) hm1_pos.le
        dsimp only [S]; linarith
      have hdiv : (bandJump ℓ β) ^ 2 / ((m₀ - 1 : ℕ) : ℝ) ≤
          ∑ j : Fin (m₀ - 1), ‖R ℓ β ⟨j.val, by omega⟩ - R ℓ β ⟨j.val + 1, by omega⟩‖ ^ 2 :=
        (div_le_iff₀ hm1_pos).mpr (by linarith)
      nlinarith
  have hsum_volS : (∑ ℓ ∈ Finset.range (N + 1),
        ∑ β : Fin (n - 1) → Fin (m₀ * 2 ^ ℓ), volBand ℓ * (S ℓ β) ^ 2) ≤
      (m₀ : ℝ) * ((2 : ℝ) ^ (n + 2) + (2 : ℝ) ^ (n + 1) +
        (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n - 1)) * E_sum := by
    have hvert_band : ∀ ℓ (β : Fin (n - 1) → Fin (m₀ * 2 ^ ℓ)),
        volBand ℓ * (∑ j : Fin (m₀ - 1),
          ‖R ℓ β ⟨j.val, by omega⟩ - R ℓ β ⟨j.val + 1, by omega⟩‖ ^ 2) ≤
          (2 : ℝ) ^ (n + 2) * ∑ j : Fin m₀, Enode ℓ β j := by
      intro ℓ β; rw [Finset.mul_sum]
      have h1 : (∑ j : Fin (m₀ - 1), volBand ℓ *
            ‖R ℓ β ⟨j.val, by omega⟩ - R ℓ β ⟨j.val + 1, by omega⟩‖ ^ 2) ≤
          (2 : ℝ) ^ (n + 1) *
            ((∑ j : Fin (m₀ - 1), Enode ℓ β ⟨j.val, by omega⟩) +
              (∑ j : Fin (m₀ - 1), Enode ℓ β ⟨j.val + 1, by omega⟩)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ by
          have := hvert_pair ℓ β j; dsimp only [volBand]; linarith
      have hf1_le : (∑ j : Fin (m₀ - 1), Enode ℓ β ⟨j.val, by omega⟩) ≤
          ∑ j : Fin m₀, Enode ℓ β j := by
        let f1 : Fin (m₀ - 1) → Fin m₀ := fun j ↦ ⟨j.val, by omega⟩
        have hf1 : Function.Injective f1 := fun _ _ h ↦ by
          ext; simpa [f1] using congrArg Fin.val h
        calc ∑ j : Fin (m₀ - 1), Enode ℓ β (f1 j)
            = ∑ j ∈ Finset.univ.image f1, Enode ℓ β j :=
              (Finset.sum_image fun _ _ _ _ h ↦ hf1 h).symm
          _ ≤ ∑ j : Fin m₀, Enode ℓ β j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun j _ _ ↦ hEnode_nonneg ℓ β j
      have hf2_le : (∑ j : Fin (m₀ - 1), Enode ℓ β ⟨j.val + 1, by omega⟩) ≤
          ∑ j : Fin m₀, Enode ℓ β j := by
        let f2 : Fin (m₀ - 1) → Fin m₀ := fun j ↦ ⟨j.val + 1, by omega⟩
        have hf2 : Function.Injective f2 := fun _ _ h ↦ by
          ext; have := congrArg Fin.val h; dsimp [f2] at this; omega
        calc ∑ j : Fin (m₀ - 1), Enode ℓ β (f2 j)
            = ∑ j ∈ Finset.univ.image f2, Enode ℓ β j :=
              (Finset.sum_image fun _ _ _ _ h ↦ hf2 h).symm
          _ ≤ ∑ j : Fin m₀, Enode ℓ β j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun j _ _ ↦ hEnode_nonneg ℓ β j
      have h2 := mul_le_mul_of_nonneg_left (add_le_add hf1_le hf2_le)
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1))
      have h2pow : (2 : ℝ) ^ (n + 2) * ∑ j : Fin m₀, Enode ℓ β j =
          (2 : ℝ) ^ (n + 1) * ((∑ j : Fin m₀, Enode ℓ β j) +
            (∑ j : Fin m₀, Enode ℓ β j)) := by rw [pow_succ]; ring
      linarith
    have hinter_all : (∑ ℓ ∈ Finset.range (N + 1),
          ∑ β : Fin (n - 1) → Fin (m₀ * 2 ^ ℓ), volBand ℓ * (interJump ℓ β) ^ 2) ≤
        ((2 : ℝ) ^ (n + 1) + (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n - 1)) * E_sum := by
      rw [Finset.sum_range_succ']
      have h0 : (∑ β : Fin (n - 1) → Fin (m₀ * 2 ^ 0),
          volBand 0 * (interJump 0 β) ^ 2) = 0 := by simp [interJump]
      rw [h0, add_zero]
      have hstep : ∀ ℓ',
          (∑ β : Fin (n - 1) → Fin (m₀ * 2 ^ (ℓ' + 1)),
            volBand (ℓ' + 1) * (interJump (ℓ' + 1) β) ^ 2) ≤
          (2 : ℝ) ^ (n + 1) * (∑ β, ∑ j : Fin m₀, Enode (ℓ' + 1) β j) +
          (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n - 1) *
            (∑ β' : Fin (n - 1) → Fin (m₀ * 2 ^ ℓ'), ∑ j : Fin m₀, Enode ℓ' β' j) := by
        intro ℓ'
        have h1 : (∑ β : Fin (n - 1) → Fin (m₀ * 2 ^ (ℓ' + 1)),
              volBand (ℓ' + 1) * (interJump (ℓ' + 1) β) ^ 2) ≤
            (2 : ℝ) ^ (n + 1) * ((∑ β, Enode (ℓ' + 1) β jTop) +
              (∑ β, Enode ℓ' (dyadicAnc (Nat.le_succ ℓ') β) jBot)) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun β _ ↦ by
            have := hinter_pair ℓ' β; dsimp only [volBand, interJump, jTop, jBot]; linarith
        have htop : (∑ β : Fin (n - 1) → Fin (m₀ * 2 ^ (ℓ' + 1)), Enode (ℓ' + 1) β jTop) ≤
            ∑ β, ∑ j : Fin m₀, Enode (ℓ' + 1) β j :=
          Finset.sum_le_sum fun β _ ↦
            Finset.single_le_sum (fun j _ ↦ hEnode_nonneg _ _ j) (Finset.mem_univ jTop)
        have hbot : (∑ β : Fin (n - 1) → Fin (m₀ * 2 ^ (ℓ' + 1)),
              Enode ℓ' (dyadicAnc (Nat.le_succ ℓ') β) jBot) ≤
            (2 : ℝ) ^ (n - 1) *
              ∑ β' : Fin (n - 1) → Fin (m₀ * 2 ^ ℓ'), ∑ j : Fin m₀, Enode ℓ' β' j := by
          rw [← Finset.sum_fiberwise_of_maps_to
            (g := dyadicAnc (Nat.le_succ ℓ')) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
            Finset.mul_sum]
          refine Finset.sum_le_sum fun β' _ ↦ ?_
          rw [Finset.sum_congr rfl fun β hβ ↦ by rw [(Finset.mem_filter.mp hβ).2],
            Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.univ.filter
              (fun β ↦ dyadicAnc (Nat.le_succ ℓ') β = β')).card : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
            have h := card_dyadicAnc_fiber_le (Nat.le_succ ℓ') β'
            rw [show ℓ' + 1 - ℓ' = 1 by omega, pow_one] at h; exact_mod_cast h
          exact (mul_le_mul_of_nonneg_right hcard (hEnode_nonneg _ _ _)).trans
            (mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun j _ ↦ hEnode_nonneg _ _ j) (Finset.mem_univ jBot))
              (by positivity))
        have : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by positivity
        nlinarith
      have hle1 : (∑ ℓ' ∈ Finset.range N, ∑ β, ∑ j : Fin m₀, Enode (ℓ' + 1) β j) ≤ E_sum := by
        dsimp only [E_sum]; rw [Finset.sum_range_succ']
        have hnn : 0 ≤ ∑ β : Fin (n - 1) → Fin (m₀ * 2 ^ 0), ∑ j : Fin m₀, Enode 0 β j :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hEnode_nonneg _ _ _
        linarith
      have hle2 : (∑ ℓ' ∈ Finset.range N, ∑ β', ∑ j : Fin m₀, Enode ℓ' β' j) ≤ E_sum := by
        dsimp only [E_sum]; rw [Finset.sum_range_succ]
        have hnn : 0 ≤ ∑ β : Fin (n - 1) → Fin (m₀ * 2 ^ N), ∑ j : Fin m₀, Enode N β j :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hEnode_nonneg _ _ _
        linarith
      have hsum_step : (∑ ℓ' ∈ Finset.range N,
            ∑ β, volBand (ℓ' + 1) * (interJump (ℓ' + 1) β) ^ 2) ≤
          (2 : ℝ) ^ (n + 1) * (∑ ℓ' ∈ Finset.range N, ∑ β, ∑ j, Enode (ℓ' + 1) β j) +
          (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n - 1) *
            (∑ ℓ' ∈ Finset.range N, ∑ β', ∑ j, Enode ℓ' β' j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun ℓ' _ ↦ hstep ℓ'
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by positivity
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n - 1) := by positivity
      nlinarith
    have hsplit_S : (∑ ℓ ∈ Finset.range (N + 1), ∑ β, volBand ℓ * (S ℓ β) ^ 2) ≤
        (m₀ : ℝ) * ((∑ ℓ ∈ Finset.range (N + 1), ∑ β, volBand ℓ *
            ∑ j : Fin (m₀ - 1), ‖R ℓ β ⟨j.val, by omega⟩ - R ℓ β ⟨j.val + 1, by omega⟩‖ ^ 2) +
            (∑ ℓ ∈ Finset.range (N + 1), ∑ β, volBand ℓ * (interJump ℓ β) ^ 2)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun β _ ↦ ?_
      have h1 := mul_le_mul_of_nonneg_left (hS_sq_le ℓ β) (by positivity : 0 ≤ volBand ℓ)
      linarith
    have hvert_tot : (∑ ℓ ∈ Finset.range (N + 1), ∑ β, volBand ℓ *
          ∑ j : Fin (m₀ - 1), ‖R ℓ β ⟨j.val, by omega⟩ - R ℓ β ⟨j.val + 1, by omega⟩‖ ^ 2) ≤
        (2 : ℝ) ^ (n + 2) * E_sum := by
      calc _ ≤ ∑ ℓ ∈ Finset.range (N + 1), ∑ β, (2 : ℝ) ^ (n + 2) * ∑ j, Enode ℓ β j :=
            Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun β _ ↦ hvert_band ℓ β
        _ = (2 : ℝ) ^ (n + 2) * E_sum := by simp_rw [← Finset.mul_sum]; rfl
    nlinarith
  have hinner : ∀ k ∈ Finset.range (N + 1),
      (∑ α : Fin (n - 1) → Fin (m₀ * 2 ^ k), ∑ _j : Fin m₀,
        volBand k * (4 * ∑ ℓ ∈ Finset.range (k + 1),
          (4 / 3 : ℝ) ^ (k - ℓ) * (if hℓ : ℓ ≤ k then S ℓ (dyadicAnc hℓ α) else 0) ^ 2)) ≤
      4 * (m₀ : ℝ) * ∑ ℓ ∈ Finset.range (N + 1),
        if ℓ ≤ k then (2 / 3 : ℝ) ^ (k - ℓ) *
          ∑ β : Fin (n - 1) → Fin (m₀ * 2 ^ ℓ), volBand ℓ * (S ℓ β) ^ 2 else 0 := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsum_j : (∑ α : Fin (n - 1) → Fin (m₀ * 2 ^ k), ∑ _j : Fin m₀,
          volBand k * (4 * ∑ ℓ ∈ Finset.range (k + 1),
            (4 / 3 : ℝ) ^ (k - ℓ) * (if hℓ : ℓ ≤ k then S ℓ (dyadicAnc hℓ α) else 0) ^ 2)) =
        4 * (m₀ : ℝ) * ∑ ℓ ∈ Finset.range (k + 1), ∑ α : Fin (n - 1) → Fin (m₀ * 2 ^ k),
          volBand k * (4 / 3 : ℝ) ^ (k - ℓ) *
            (if hℓ : ℓ ≤ k then S ℓ (dyadicAnc hℓ α) else 0) ^ 2 := by
      calc _ = ∑ α : Fin (n - 1) → Fin (m₀ * 2 ^ k), ∑ ℓ ∈ Finset.range (k + 1),
            (4 * (m₀ : ℝ)) * (volBand k * (4 / 3 : ℝ) ^ (k - ℓ) *
              (if hℓ : ℓ ≤ k then S ℓ (dyadicAnc hℓ α) else 0) ^ 2) := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
        _ = ∑ ℓ ∈ Finset.range (k + 1), ∑ α : Fin (n - 1) → Fin (m₀ * 2 ^ k),
            (4 * (m₀ : ℝ)) * (volBand k * (4 / 3 : ℝ) ^ (k - ℓ) *
              (if hℓ : ℓ ≤ k then S ℓ (dyadicAnc hℓ α) else 0) ^ 2) := Finset.sum_comm
        _ = _ := by simp_rw [← Finset.mul_sum]
    rw [hsum_j]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_filter, show (Finset.range (N + 1)).filter (fun ℓ ↦ ℓ ≤ k) =
      Finset.range (k + 1) by ext ℓ; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    refine Finset.sum_le_sum fun ℓ hℓm ↦ ?_
    have hℓk : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓm)
    simp only [dite_eq_left hℓk]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := dyadicAnc hℓk) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_le_sum fun β _ ↦ ?_
    rw [Finset.sum_congr rfl fun α hα ↦ by rw [(Finset.mem_filter.mp hα).2],
      Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter (fun α ↦ dyadicAnc hℓk α = β)).card : ℝ) ≤
        ((2 : ℝ) ^ (n - 1)) ^ (k - ℓ) := by exact_mod_cast card_dyadicAnc_fiber_le hℓk β
    have hvb_rel : volBand k = volBand ℓ * ((2 : ℝ) ^ n)⁻¹ ^ (k - ℓ) := by
      dsimp only [volBand]; rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hℓk]
    have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hfac : ((2 : ℝ) ^ (n - 1)) ^ (k - ℓ) *
        (((2 : ℝ) ^ n)⁻¹ ^ (k - ℓ) * (4 / 3 : ℝ) ^ (k - ℓ)) = (2 / 3 : ℝ) ^ (k - ℓ) := by
      rw [← mul_pow, ← mul_pow]; congr 1; rw [h2pow]; field_simp; ring
    calc ((Finset.univ.filter (fun α ↦ dyadicAnc hℓk α = β)).card : ℝ) *
          (volBand k * (4 / 3 : ℝ) ^ (k - ℓ) * (S ℓ β) ^ 2)
        ≤ ((2 : ℝ) ^ (n - 1)) ^ (k - ℓ) *
          (volBand k * (4 / 3 : ℝ) ^ (k - ℓ) * (S ℓ β) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (((2 : ℝ) ^ (n - 1)) ^ (k - ℓ) *
            (((2 : ℝ) ^ n)⁻¹ ^ (k - ℓ) * (4 / 3 : ℝ) ^ (k - ℓ))) *
            (volBand ℓ * (S ℓ β) ^ 2) := by rw [hvb_rel]; ring
      _ = (2 / 3 : ℝ) ^ (k - ℓ) * (volBand ℓ * (S ℓ β) ^ 2) := by rw [hfac]
  calc ∑ k ∈ Finset.range (N + 1), ∑ α : Fin (n - 1) → Fin (m₀ * 2 ^ k), ∑ j : Fin m₀,
        volBand k * ‖R k α j - R 0 (dyadicAnc (Nat.zero_le k) α) jTop‖ ^ 2
      ≤ ∑ k ∈ Finset.range (N + 1), ∑ α : Fin (n - 1) → Fin (m₀ * 2 ^ k), ∑ _j : Fin m₀,
          volBand k * (4 * ∑ ℓ ∈ Finset.range (k + 1),
            (4 / 3 : ℝ) ^ (k - ℓ) * (if hℓ : ℓ ≤ k then S ℓ (dyadicAnc hℓ α) else 0) ^ 2) := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (htree_tele k α j) 2
        have h2 := weighted_cauchy_schwarz_pow (w := (3 / 4 : ℝ)) (by norm_num) (by norm_num) k
          (fun ℓ ↦ if hℓ : ℓ ≤ k then S ℓ (dyadicAnc hℓ α) else 0)
        rw [show (1 - (3 / 4 : ℝ))⁻¹ = 4 by norm_num,
          show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num] at h2
        exact h1.trans h2
    _ ≤ 4 * (m₀ : ℝ) * ∑ ℓ ∈ Finset.range (N + 1),
          (∑ k ∈ Finset.range (N + 1), if ℓ ≤ k then (2 / 3 : ℝ) ^ (k - ℓ) else 0) *
            (∑ β : Fin (n - 1) → Fin (m₀ * 2 ^ ℓ), volBand ℓ * (S ℓ β) ^ 2) := by
        refine (Finset.sum_le_sum hinner).trans_eq ?_
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    _ ≤ 4 * (m₀ : ℝ) * ∑ ℓ ∈ Finset.range (N + 1),
          3 * (∑ β : Fin (n - 1) → Fin (m₀ * 2 ^ ℓ), volBand ℓ * (S ℓ β) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦
          mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ by positivity)) (by positivity)
        rw [← Finset.sum_filter]
        have hbij : (∑ k ∈ (Finset.range (N + 1)).filter (fun k ↦ ℓ ≤ k), (2 / 3 : ℝ) ^ (k - ℓ)) =
            ∑ d ∈ Finset.range (N + 1 - ℓ), (2 / 3 : ℝ) ^ d :=
          Finset.sum_nbij (fun k ↦ k - ℓ)
            (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega)
            (fun k₁ hk₁ k₂ hk₂ h ↦ by
              dsimp only at h
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂; omega)
            (fun d hd ↦ ⟨d + ℓ,
              by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hd ⊢; omega,
              Nat.add_sub_cancel d ℓ⟩)
            (fun _ _ ↦ rfl)
        rw [hbij]
        have := geom_sum_le_inv_one_sub (q := (2 / 3 : ℝ)) (by norm_num) (by norm_num) (N + 1 - ℓ)
        norm_num at this; exact this
    _ = 12 * (m₀ : ℝ) * ∑ ℓ ∈ Finset.range (N + 1),
          ∑ β : Fin (n - 1) → Fin (m₀ * 2 ^ ℓ), volBand ℓ * (S ℓ β) ^ 2 := by
        rw [← Finset.mul_sum]; ring
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hsum_volS (by positivity : 0 ≤ 12 * (m₀ : ℝ)); linarith

end PaperLib.GeometricRigidity
