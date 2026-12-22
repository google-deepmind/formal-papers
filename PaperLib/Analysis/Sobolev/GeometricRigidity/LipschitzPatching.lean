/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GeometricRigidity
public import PaperLib.Analysis.Sobolev.GeometricRigidity.BallKorn

import PaperLib.Analysis.Sobolev.GeometricRigidity.DyadicTreePatching
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Global $L^2$ Geometric Rigidity on Bounded Connected Lipschitz Domains

This module upgrades scale-invariant interior-ball $L^2$ geometric rigidity to global quantitative
geometric rigidity `GeometricRigidity.HasGeometricRigidityBound U C` on any connected, bounded
open Lipschitz domain $U \subset \mathbb{R}^n$ ($n \ge 2$), following the dyadic Whitney-ball
covering and connected overlap patching argument of Friesecke--James--M\"{u}ller, entirely under
standard Lean axioms.

## Main declarations

* `PaperLib.GeometricRigidity.exists_hasGeometricRigidityBound_of_interior_ball_rigidity`:
  global $L^2$ geometric rigidity on any connected bounded Lipschitz domain from scale-invariant
  interior-ball rigidity.
-/

public section

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology

open GeometricRigidity

namespace PaperLib.GeometricRigidity

/-! ### 1. Auxiliary Measure and Elementary Estimates -/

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

private theorem volume_real_ball_eq {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) =
      r ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simp only [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.ofReal_one, one_pow, one_mul]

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

private theorem geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    ∑ d ∈ Finset.range M, q ^ d ≤ (1 - q)⁻¹ := by
  rw [geom_sum_eq hq1.ne]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [show (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) by
    field_simp [h1q.ne', sub_ne_zero.mpr hq1.ne]; ring,
    div_le_iff₀ h1q, inv_mul_cancel₀ h1q.ne']
  linarith [pow_nonneg hq0 M]

/-! ### 2. Dyadic Whitney-Ball Tree inside a Single Lipschitz Epigraph Chart -/

private structure ChartParams (n : ℕ) where
  hn : 2 ≤ n
  θ : ℝ
  hθ0 : 0 < θ
  hθ1 : θ < 1
  e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))
  γ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ
  K : ℝ≥0
  h : ℝ
  r : ℝ
  hh : 0 < h
  hr : 0 < r
  hγ : LipschitzWith K γ
  hγ0 : γ 0 = 0

noncomputable section ChartTree

private def ChartParams.L {n : ℕ} (P : ChartParams n) : ℝ := max (P.K : ℝ) 1

private def ChartParams.cr {n : ℕ} (P : ChartParams n) : ℝ := 2 * (P.L + 1) * √(n : ℝ)

private def ChartParams.ρfac {n : ℕ} (P : ChartParams n) : ℝ := P.θ⁻¹ * P.cr

private def ChartParams.m₀ {n : ℕ} (P : ChartParams n) : ℕ :=
  Nat.ceil (16 * (P.L + 1) * P.ρfac) + 2

private def ChartParams.H₀ {n : ℕ} (P : ChartParams n) : ℝ :=
  min (P.h / (2 * (P.L * √(n : ℝ) + 2 + P.ρfac / (P.m₀ : ℝ))))
    (P.r / (2 * (√(n : ℝ) + 1 + P.ρfac / (P.m₀ : ℝ))))

private def ChartParams.d {n : ℕ} (P : ChartParams n) (k : ℕ) : ℝ :=
  P.H₀ * (2⁻¹ : ℝ) ^ k / (P.m₀ : ℝ)

private def ChartParams.rin {n : ℕ} (P : ChartParams n) (k : ℕ) : ℝ := P.cr * P.d k

private def ChartParams.rout {n : ℕ} (P : ChartParams n) (k : ℕ) : ℝ := P.ρfac * P.d k

private def ChartParams.yCenter {n : ℕ} (P : ChartParams n) (k : ℕ)
    (α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k)) : EuclideanSpace ℝ (Fin (n - 1)) :=
  WithLp.toLp 2 fun a ↦ -P.H₀ / 2 + ((α a : ℝ) + 1 / 2) * P.d k

private def ChartParams.tCenter {n : ℕ} (P : ChartParams n) (k : ℕ) (j : Fin P.m₀) : ℝ :=
  P.H₀ * (2⁻¹ : ℝ) ^ (k + 1) + ((j : ℝ) + 1 / 2) * (P.d k / 2)

private def ChartParams.zCenter {n : ℕ} (P : ChartParams n) (k : ℕ)
    (α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k)) (j : Fin P.m₀) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) :=
  WithLp.toLp 2 (P.γ (P.yCenter k α) + P.tCenter k j, P.yCenter k α)

private def ChartParams.cCenter {n : ℕ} (P : ChartParams n) (k : ℕ)
    (α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k)) (j : Fin P.m₀) : EuclideanSpace ℝ (Fin n) :=
  P.e.symm (P.zCenter k α j)

private def ChartParams.Bin {n : ℕ} (P : ChartParams n) (k : ℕ)
    (α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k)) (j : Fin P.m₀) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.ball (P.cCenter k α j) (P.rin k)

private def ChartParams.Bout {n : ℕ} (P : ChartParams n) (k : ℕ)
    (α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k)) (j : Fin P.m₀) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.ball (P.cCenter k α j) (P.rout k)

private def ChartParams.nbhdZ {n : ℕ} (P : ChartParams n) :
    Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :=
  {z | (∀ a : Fin (n - 1), |z.snd a| < P.H₀ / 2) ∧ |z.fst - P.γ z.snd| < P.H₀}

private def ChartParams.epiZ {n : ℕ} (P : ChartParams n) :
    Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) :=
  {z ∈ P.nbhdZ | P.γ z.snd < z.fst}

private theorem ChartParams.one_le_L {n : ℕ} (P : ChartParams n) : 1 ≤ P.L := le_max_right _ _

private theorem ChartParams.L_pos {n : ℕ} (P : ChartParams n) : 0 < P.L :=
  zero_lt_one.trans_le P.one_le_L

private theorem ChartParams.sqrt_n_ge_one {n : ℕ} (P : ChartParams n) : (1 : ℝ) ≤ √(n : ℝ) := by
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by have := P.hn; exact_mod_cast (by omega : 1 ≤ n))

private theorem ChartParams.cr_pos {n : ℕ} (P : ChartParams n) : 0 < P.cr := by
  unfold ChartParams.cr; have := P.L_pos; have := P.sqrt_n_ge_one; positivity

private theorem ChartParams.ρfac_pos {n : ℕ} (P : ChartParams n) : 0 < P.ρfac :=
  mul_pos (inv_pos.mpr P.hθ0) P.cr_pos

private theorem ChartParams.two_le_m₀ {n : ℕ} (P : ChartParams n) : 2 ≤ P.m₀ := Nat.le_add_left 2 _

private theorem ChartParams.m₀_pos {n : ℕ} (P : ChartParams n) : 0 < P.m₀ := by
  have := P.two_le_m₀; omega

private theorem ChartParams.m₀_cast_pos {n : ℕ} (P : ChartParams n) : (0 : ℝ) < (P.m₀ : ℝ) :=
  Nat.cast_pos.mpr P.m₀_pos

private theorem ChartParams.m₀_bound {n : ℕ} (P : ChartParams n) :
    (P.L + 1) * P.ρfac / (P.m₀ : ℝ) < 1 / 16 := by
  rw [div_lt_iff₀ P.m₀_cast_pos]
  have : 16 * (P.L + 1) * P.ρfac < (P.m₀ : ℝ) := by
    unfold ChartParams.m₀; push_cast; linarith [Nat.le_ceil (16 * (P.L + 1) * P.ρfac)]
  linarith

private theorem ChartParams.H₀_pos {n : ℕ} (P : ChartParams n) : 0 < P.H₀ := by
  unfold ChartParams.H₀
  have := P.L_pos; have := P.sqrt_n_ge_one; have := P.ρfac_pos; have := P.m₀_cast_pos
  exact lt_min (div_pos P.hh (by positivity)) (div_pos P.hr (by positivity))

private theorem ChartParams.H₀_mul_lt_h {n : ℕ} (P : ChartParams n) :
    (P.L * √(n : ℝ) + 2 + P.ρfac / (P.m₀ : ℝ)) * P.H₀ < P.h := by
  have := P.L_pos; have := P.sqrt_n_ge_one; have := P.ρfac_pos; have := P.m₀_cast_pos
  have hden : 0 < P.L * √(n : ℝ) + 2 + P.ρfac / (P.m₀ : ℝ) := by positivity
  have h1 : (P.L * √(n : ℝ) + 2 + P.ρfac / (P.m₀ : ℝ)) * P.H₀ ≤ P.h / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hden.le).trans_eq (by field_simp [hden.ne'])
  linarith [P.hh]

private theorem ChartParams.H₀_mul_lt_r {n : ℕ} (P : ChartParams n) :
    (√(n : ℝ) + 1 + P.ρfac / (P.m₀ : ℝ)) * P.H₀ < P.r := by
  have := P.sqrt_n_ge_one; have := P.ρfac_pos; have := P.m₀_cast_pos
  have hden : 0 < √(n : ℝ) + 1 + P.ρfac / (P.m₀ : ℝ) := by positivity
  have h1 : (√(n : ℝ) + 1 + P.ρfac / (P.m₀ : ℝ)) * P.H₀ ≤ P.r / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hden.le).trans_eq (by field_simp [hden.ne'])
  linarith [P.hr]

private theorem ChartParams.d_pos {n : ℕ} (P : ChartParams n) (k : ℕ) : 0 < P.d k := by
  unfold ChartParams.d; have := P.H₀_pos; have := P.m₀_cast_pos; positivity

private theorem ChartParams.d_succ {n : ℕ} (P : ChartParams n) (k : ℕ) :
    P.d (k + 1) = P.d k / 2 := by unfold ChartParams.d; rw [pow_succ]; ring

private theorem ChartParams.rin_pos {n : ℕ} (P : ChartParams n) (k : ℕ) : 0 < P.rin k :=
  mul_pos P.cr_pos (P.d_pos k)

private theorem ChartParams.rout_pos {n : ℕ} (P : ChartParams n) (k : ℕ) : 0 < P.rout k :=
  mul_pos P.ρfac_pos (P.d_pos k)

private theorem ChartParams.θ_mul_rout {n : ℕ} (P : ChartParams n) (k : ℕ) :
    P.θ * P.rout k = P.rin k := by
  unfold ChartParams.rout ChartParams.rin ChartParams.ρfac
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ P.hθ0.ne', one_mul]

private theorem ChartParams.rin_lt_rout {n : ℕ} (P : ChartParams n) (k : ℕ) :
    P.rin k < P.rout k := by
  have h1 : P.cr < P.ρfac := by
    unfold ChartParams.ρfac; have := (one_lt_inv₀ P.hθ0).mpr P.hθ1; nlinarith [P.cr_pos]
  exact mul_lt_mul_of_pos_right h1 (P.d_pos k)

private theorem ChartParams.abs_γ_sub_le {n : ℕ} (P : ChartParams n)
    (y₁ y₂ : EuclideanSpace ℝ (Fin (n - 1))) : |P.γ y₁ - P.γ y₂| ≤ P.L * ‖y₁ - y₂‖ := by
  have h := P.hγ.dist_le_mul y₁ y₂; rw [Real.dist_eq, dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

private theorem norm_euclidean_le_sqrt_mul {n : ℕ} (y : EuclideanSpace ℝ (Fin (n - 1)))
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ a : Fin (n - 1), |y a| ≤ δ) : ‖y‖ ≤ √(n : ℝ) * δ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ a : Fin (n - 1), ‖y a‖ ^ 2
      ≤ ∑ _a : Fin (n - 1), δ ^ 2 := Finset.sum_le_sum fun a _ ↦ by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h a) 2
    _ = ((n - 1 : ℕ) : ℝ) * δ ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ ≤ (n : ℝ) * δ ^ 2 := by gcongr; exact_mod_cast Nat.sub_le n 1

private theorem norm_withLpProd_le {E : Type*} [SeminormedAddCommGroup E]
    (z : WithLp 2 (ℝ × E)) : ‖z‖ ≤ |z.fst| + ‖z.snd‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (abs_nonneg _) (norm_nonneg _))).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
  nlinarith [abs_nonneg z.fst, norm_nonneg z.snd]

private theorem abs_fst_le_norm_withLpProd {E : Type*} [SeminormedAddCommGroup E]
    (z : WithLp 2 (ℝ × E)) : |z.fst| ≤ ‖z‖ :=
  (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]; linarith [sq_nonneg ‖z.snd‖])

private theorem norm_snd_le_norm_withLpProd {E : Type*} [SeminormedAddCommGroup E]
    (z : WithLp 2 (ℝ × E)) : ‖z.snd‖ ≤ ‖z‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖z.fst‖])

private theorem ChartParams.norm_yCenter_le {n : ℕ} (P : ChartParams n) (k : ℕ)
    (α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k)) : ‖P.yCenter k α‖ ≤ √(n : ℝ) * P.H₀ := by
  have habs : ∀ a : Fin (n - 1), |P.yCenter k α a| ≤ P.H₀ / 2 := fun a ↦ by
    change |-P.H₀ / 2 + ((α a : ℝ) + 1 / 2) * P.d k| ≤ P.H₀ / 2
    have hd := P.d_pos k; have hα0 : (0 : ℝ) ≤ (α a : ℝ) := Nat.cast_nonneg _
    have hα1 : (α a : ℝ) + 1 ≤ (P.m₀ : ℝ) * (2 : ℝ) ^ k := by exact_mod_cast (α a).isLt
    have hmul : ((P.m₀ : ℝ) * (2 : ℝ) ^ k) * P.d k = P.H₀ := by
      unfold ChartParams.d; have hm := P.m₀_cast_pos.ne'
      have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
      rw [inv_pow]; field_simp [hm, h2]
    rw [abs_le]; constructor <;> nlinarith
  exact (norm_euclidean_le_sqrt_mul _ (by linarith [P.H₀_pos]) habs).trans
    (by nlinarith [P.sqrt_n_ge_one, P.H₀_pos])

private theorem ChartParams.tCenter_bounds {n : ℕ} (P : ChartParams n) (k : ℕ) (j : Fin P.m₀) :
    P.H₀ * (2⁻¹ : ℝ) ^ (k + 1) < P.tCenter k j ∧ P.tCenter k j < P.H₀ * (2⁻¹ : ℝ) ^ k := by
  unfold ChartParams.tCenter
  have hd := P.d_pos k; have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hj1 : (j : ℝ) + 1 ≤ (P.m₀ : ℝ) := by exact_mod_cast j.isLt
  have hmd : (P.m₀ : ℝ) * (P.d k / 2) = P.H₀ * (2⁻¹ : ℝ) ^ (k + 1) := by
    unfold ChartParams.d; have hm := P.m₀_cast_pos.ne'; rw [pow_succ]; field_simp [hm]
  have hhalf : P.H₀ * (2⁻¹ : ℝ) ^ (k + 1) + P.H₀ * (2⁻¹ : ℝ) ^ (k + 1) =
      P.H₀ * (2⁻¹ : ℝ) ^ k := by rw [pow_succ]; ring
  constructor <;> nlinarith

private theorem ChartParams.nbhdZ_subset_normalCylinder {n : ℕ} (P : ChartParams n) :
    P.nbhdZ ⊆ normalCylinder P.h P.r := by
  intro z ⟨hy, ht⟩; rw [mem_normalCylinder]
  have hy_norm := norm_euclidean_le_sqrt_mul z.snd (by linarith [P.H₀_pos]) fun a ↦ (hy a).le
  have hγz : |P.γ z.snd| ≤ P.L * ‖z.snd‖ := by simpa [P.hγ0] using P.abs_γ_sub_le z.snd 0
  have hLγ : P.L * ‖z.snd‖ ≤ P.L * √(n : ℝ) * (P.H₀ / 2) := by
    have := mul_le_mul_of_nonneg_left hy_norm P.L_pos.le; linarith
  have hLpos : 0 ≤ P.L * √(n : ℝ) * P.H₀ := by
    have := P.L_pos; have := P.sqrt_n_ge_one; have := P.H₀_pos; positivity
  have hρH : 0 ≤ (P.ρfac / (P.m₀ : ℝ)) * P.H₀ := by
    have := P.ρfac_pos; have := P.m₀_cast_pos; have := P.H₀_pos; positivity
  have h1 : |z.fst| < P.h := by
    have htri : |z.fst| ≤ |z.fst - P.γ z.snd| + |P.γ z.snd| := by
      simpa [sub_add_cancel] using abs_add_le (z.fst - P.γ z.snd) (P.γ z.snd)
    linarith [P.H₀_mul_lt_h, P.H₀_pos]
  exact ⟨(abs_lt.mp h1).1, (abs_lt.mp h1).2,
    by nlinarith [P.H₀_mul_lt_r, P.sqrt_n_ge_one, P.H₀_pos]⟩

private theorem ChartParams.isOpen_nbhdZ {n : ℕ} (P : ChartParams n) : IsOpen P.nbhdZ := by
  change IsOpen ({z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) |
      ∀ a : Fin (n - 1), |z.snd a| < P.H₀ / 2} ∩
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) | |z.fst - P.γ z.snd| < P.H₀})
  refine IsOpen.inter ?_ ?_
  · rw [show {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) |
        ∀ a : Fin (n - 1), |z.snd a| < P.H₀ / 2} =
        ⋂ a : Fin (n - 1), {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) |
          |z.snd a| < P.H₀ / 2} by ext z; simp]
    exact isOpen_iInter_of_finite fun a ↦ isOpen_lt
      (((PiLp.continuous_apply 2 (fun _ : Fin (n - 1) ↦ ℝ) a).comp
        (WithLp.continuous_snd 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))))).abs) continuous_const
  · exact isOpen_lt (((WithLp.continuous_fst 2 ℝ (EuclideanSpace ℝ (Fin (n - 1)))).sub
      (P.hγ.continuous.comp (WithLp.continuous_snd 2 ℝ (EuclideanSpace ℝ (Fin (n - 1)))))).abs)
      continuous_const

private theorem ChartParams.zero_mem_nbhdZ {n : ℕ} (P : ChartParams n) :
    (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))) ∈ P.nbhdZ :=
  ⟨fun _ ↦ by change |(0 : ℝ)| < P.H₀ / 2; rw [abs_zero]; linarith [P.H₀_pos],
    by change |(0 : ℝ) - P.γ 0| < P.H₀; rw [P.hγ0, sub_self, abs_zero]; exact P.H₀_pos⟩

private theorem ChartParams.isOpen_epiZ {n : ℕ} (P : ChartParams n) : IsOpen P.epiZ :=
  P.isOpen_nbhdZ.inter (isOpen_lt
    (P.hγ.continuous.comp (WithLp.continuous_snd 2 ℝ (EuclideanSpace ℝ (Fin (n - 1)))))
    (WithLp.continuous_fst 2 ℝ (EuclideanSpace ℝ (Fin (n - 1)))))

private theorem ChartParams.nonempty_epiZ {n : ℕ} (P : ChartParams n) : P.epiZ.Nonempty :=
  ⟨WithLp.toLp 2 (P.H₀ / 2, 0),
    ⟨fun _ ↦ by change |(0 : ℝ)| < P.H₀ / 2; rw [abs_zero]; linarith [P.H₀_pos],
      by change |P.H₀ / 2 - P.γ 0| < P.H₀
         rw [P.hγ0, sub_zero, abs_of_pos (half_pos P.H₀_pos)]; linarith [P.H₀_pos]⟩,
    by change P.γ 0 < P.H₀ / 2; rw [P.hγ0]; exact half_pos P.H₀_pos⟩

private theorem ChartParams.epi_eq_nbhd_inter {n : ℕ} (P : ChartParams n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hc : U.IsLipschitzChart P.e P.γ P.K P.h P.r) :
    P.e.symm '' P.epiZ = (P.e.symm '' P.nbhdZ) ∩ U := by
  ext x; constructor
  · rintro ⟨z, ⟨hzN, hγz⟩, rfl⟩
    refine ⟨⟨z, hzN, rfl⟩, ?_⟩
    have hzC : P.e (P.e.symm z) ∈ normalCylinder P.h P.r := by
      rw [P.e.apply_symm_apply]; exact P.nbhdZ_subset_normalCylinder hzN
    rw [hc.mem_iff hzC, P.e.apply_symm_apply]; exact hγz
  · rintro ⟨⟨z, hzN, rfl⟩, hxU⟩
    have hzC : P.e (P.e.symm z) ∈ normalCylinder P.h P.r := by
      rw [P.e.apply_symm_apply]; exact P.nbhdZ_subset_normalCylinder hzN
    have := (hc.mem_iff hzC).mp hxU; rw [P.e.apply_symm_apply] at this
    exact ⟨z, ⟨hzN, this⟩, rfl⟩

private theorem ChartParams.mem_Bout_props {n : ℕ} (P : ChartParams n) {k : ℕ}
    {α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k)} {j : Fin P.m₀} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ P.Bout k α j) :
    P.e x ∈ normalCylinder P.h P.r ∧
      (3 / 8 : ℝ) * P.H₀ * (2⁻¹ : ℝ) ^ k < (P.e x).fst - P.γ (P.e x).snd ∧
      (P.e x).fst - P.γ (P.e x).snd < (5 / 4 : ℝ) * P.H₀ * (2⁻¹ : ℝ) ^ k := by
  set z := P.e x
  have hH0 := P.H₀_pos; have hρ := P.ρfac_pos; have hm := P.m₀_cast_pos
  have hdist : ‖z - P.zCenter k α j‖ < P.rout k := by
    have h1 : dist x (P.cCenter k α j) < P.rout k := hx
    rwa [← P.e.isometry.dist_eq, ChartParams.cCenter, P.e.apply_symm_apply, dist_eq_norm] at h1
  have h2pow_le : (2⁻¹ : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hrout_le : P.rout k ≤ (P.ρfac / (P.m₀ : ℝ)) * P.H₀ := by
    unfold ChartParams.rout ChartParams.d
    rw [show P.ρfac * (P.H₀ * (2⁻¹ : ℝ) ^ k / (P.m₀ : ℝ)) =
      (P.ρfac / (P.m₀ : ℝ)) * P.H₀ * (2⁻¹ : ℝ) ^ k by ring]
    exact mul_le_of_le_one_right (by positivity) h2pow_le
  have hfst_diff : |z.fst - (P.γ (P.yCenter k α) + P.tCenter k j)| < P.rout k :=
    (abs_fst_le_norm_withLpProd (z - P.zCenter k α j)).trans_lt hdist
  have hsnd_diff : ‖z.snd - P.yCenter k α‖ < P.rout k :=
    (norm_snd_le_norm_withLpProd (z - P.zCenter k α j)).trans_lt hdist
  have ht := P.tCenter_bounds k j
  have hcyl : z ∈ normalCylinder P.h P.r := by
    rw [mem_normalCylinder]
    have hy : ‖z.snd‖ < P.r := by
      have htri : ‖z.snd‖ ≤ ‖P.yCenter k α‖ + ‖z.snd - P.yCenter k α‖ := by
        simpa [add_sub_cancel] using norm_add_le (P.yCenter k α) (z.snd - P.yCenter k α)
      nlinarith [P.norm_yCenter_le k α, P.H₀_mul_lt_r]
    have hzfst : |z.fst| < P.h := by
      have htri : |z.fst| ≤ |P.γ (P.yCenter k α)| + |P.tCenter k j| +
          |z.fst - (P.γ (P.yCenter k α) + P.tCenter k j)| := by
        have h1 : |z.fst| ≤ |z.fst - (P.γ (P.yCenter k α) + P.tCenter k j)| +
            |P.γ (P.yCenter k α) + P.tCenter k j| := by
          simpa [sub_add_cancel] using abs_add_le (z.fst - (P.γ (P.yCenter k α) + P.tCenter k j))
            (P.γ (P.yCenter k α) + P.tCenter k j)
        linarith [abs_add_le (P.γ (P.yCenter k α)) (P.tCenter k j)]
      have ht_abs : |P.tCenter k j| ≤ P.H₀ :=
        (abs_of_pos (lt_trans (by positivity) ht.1)).trans_le
          (ht.2.le.trans (mul_le_of_le_one_right hH0.le h2pow_le))
      have hγ_le : |P.γ (P.yCenter k α)| ≤ P.L * √(n : ℝ) * P.H₀ := by
        have h1 : |P.γ (P.yCenter k α)| ≤ P.L * ‖P.yCenter k α‖ := by
          simpa [P.hγ0] using P.abs_γ_sub_le (P.yCenter k α) 0
        exact h1.trans (by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (P.norm_yCenter_le k α) P.L_pos.le)
      nlinarith [P.H₀_mul_lt_h]
    exact ⟨(abs_lt.mp hzfst).1, (abs_lt.mp hzfst).2, hy⟩
  have hLrout : (P.L + 1) * P.rout k < (1 / 16 : ℝ) * P.H₀ * (2⁻¹ : ℝ) ^ k := by
    rw [show (P.L + 1) * P.rout k =
      ((P.L + 1) * P.ρfac / (P.m₀ : ℝ)) * (P.H₀ * (2⁻¹ : ℝ) ^ k) by
        unfold ChartParams.rout ChartParams.d; ring, mul_assoc]
    exact mul_lt_mul_of_pos_right P.m₀_bound (mul_pos hH0 (by positivity))
  have hdev : |(z.fst - P.γ z.snd) - P.tCenter k j| < (P.L + 1) * P.rout k := by
    rw [show (z.fst - P.γ z.snd) - P.tCenter k j =
      (z.fst - (P.γ (P.yCenter k α) + P.tCenter k j)) - (P.γ z.snd - P.γ (P.yCenter k α)) by ring]
    have hL := P.L_pos
    have h2 : P.L * ‖z.snd - P.yCenter k α‖ < P.L * P.rout k := mul_lt_mul_of_pos_left hsnd_diff hL
    linarith [abs_sub (z.fst - (P.γ (P.yCenter k α) + P.tCenter k j))
      (P.γ z.snd - P.γ (P.yCenter k α)), P.abs_γ_sub_le z.snd (P.yCenter k α)]
  have hhalf : P.H₀ * (2⁻¹ : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * P.H₀ * (2⁻¹ : ℝ) ^ k := by
    rw [pow_succ]; ring
  have hdev' := abs_lt.mp (hdev.trans hLrout)
  have hpos : 0 < P.H₀ * (2⁻¹ : ℝ) ^ k := mul_pos hH0 (by positivity)
  exact ⟨hcyl, by linarith [ht.1, hdev'.1], by linarith [ht.2, hdev'.2]⟩

private theorem ChartParams.Bout_subset {n : ℕ} (P : ChartParams n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hc : U.IsLipschitzChart P.e P.γ P.K P.h P.r)
    (k : ℕ) (α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k)) (j : Fin P.m₀) : P.Bout k α j ⊆ U := by
  intro x hx; rcases P.mem_Bout_props hx with ⟨hcyl, hlo, _⟩; rw [hc.mem_iff hcyl]
  have : 0 < (3 / 8 : ℝ) * P.H₀ * (2⁻¹ : ℝ) ^ k :=
    mul_pos (mul_pos (by norm_num) P.H₀_pos) (by positivity)
  linarith

private theorem ChartParams.epi_subset_iUnion_Bin {n : ℕ} (P : ChartParams n) :
    P.e.symm '' P.epiZ ⊆ ⋃ (k : ℕ), ⋃ (α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k)),
      ⋃ (j : Fin P.m₀), P.Bin k α j := by
  rintro x ⟨z, ⟨⟨hy, ht_abs⟩, hγz⟩, rfl⟩
  set δ : ℝ := z.fst - P.γ z.snd
  have hδ0 : 0 < δ := sub_pos.mpr hγz
  have hδH : δ < P.H₀ := (abs_lt.mp ht_abs).2
  have hex_m : ∃ m : ℕ, P.H₀ * (2⁻¹ : ℝ) ^ m < δ := by
    have htend : Tendsto (fun m : ℕ ↦ P.H₀ * (2⁻¹ : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul P.H₀
    exact (htend.eventually (Iio_mem_nhds hδ0)).exists
  classical
  let m_min : ℕ := Nat.find hex_m
  have hm_spec : P.H₀ * (2⁻¹ : ℝ) ^ m_min < δ := Nat.find_spec hex_m
  have hm_ne : m_min ≠ 0 := fun h0 ↦ by rw [h0, pow_zero, mul_one] at hm_spec; linarith
  let k : ℕ := m_min - 1
  have hδ_lo : P.H₀ * (2⁻¹ : ℝ) ^ (k + 1) < δ := by
    rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne)]
  have hδ_hi : δ ≤ P.H₀ * (2⁻¹ : ℝ) ^ k := not_lt.mp (Nat.find_min hex_m (by omega))
  have hdk := P.d_pos k
  have hH_div : P.H₀ / P.d k = (P.m₀ : ℝ) * (2 : ℝ) ^ k := by
    unfold ChartParams.d; have hm := P.m₀_cast_pos.ne'; have hH := P.H₀_pos.ne'
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [inv_pow]; field_simp [hm, hH, h2]
  let α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k) := fun a ↦
    ⟨Nat.floor ((z.snd a + P.H₀ / 2) / P.d k), (Nat.floor_lt
      (div_nonneg (by linarith [(abs_lt.mp (hy a)).1]) hdk.le)).mpr (by
        push_cast; rw [← hH_div]
        exact div_lt_div_of_pos_right (by linarith [(abs_lt.mp (hy a)).2]) hdk)⟩
  have hy_norm : ‖z.snd - P.yCenter k α‖ ≤ √(n : ℝ) * (P.d k / 2) := by
    refine norm_euclidean_le_sqrt_mul (z.snd - P.yCenter k α) (by linarith) fun a ↦ ?_
    set u : ℝ := (z.snd a + P.H₀ / 2) / P.d k
    have hu0 : 0 ≤ u := div_nonneg (by linarith [(abs_lt.mp (hy a)).1]) hdk.le
    have hu_eq : z.snd a + P.H₀ / 2 = u * P.d k := (div_mul_cancel₀ _ hdk.ne').symm
    change |z.snd a - (-P.H₀ / 2 + ((Nat.floor u : ℝ) + 1 / 2) * P.d k)| ≤ P.d k / 2
    rw [abs_le]; constructor <;> nlinarith [Nat.floor_le hu0, Nat.lt_floor_add_one u]
  set u_t : ℝ := (δ - P.H₀ * (2⁻¹ : ℝ) ^ (k + 1)) / (P.d k / 2)
  have hmd : (P.m₀ : ℝ) * (P.d k / 2) = P.H₀ * (2⁻¹ : ℝ) ^ (k + 1) := by
    unfold ChartParams.d; have hm := P.m₀_cast_pos.ne'; rw [pow_succ]; field_simp [hm]
  have hut0 : 0 ≤ u_t := div_nonneg (by linarith) (by linarith)
  have hut_le : u_t ≤ (P.m₀ : ℝ) := by
    rw [div_le_iff₀ (half_pos hdk), hmd]
    have : P.H₀ * (2⁻¹ : ℝ) ^ k = 2 * (P.H₀ * (2⁻¹ : ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
    linarith
  let j : Fin P.m₀ := ⟨min (Nat.floor u_t) (P.m₀ - 1),
    lt_of_le_of_lt (min_le_right _ _) (by have := P.m₀_pos; omega)⟩
  have hδ_diff : |δ - P.tCenter k j| ≤ P.d k / 4 := by
    unfold ChartParams.tCenter
    have hu_eq : δ - P.H₀ * (2⁻¹ : ℝ) ^ (k + 1) = u_t * (P.d k / 2) :=
      (div_mul_cancel₀ _ (half_pos hdk).ne').symm
    have hj_est : |u_t - ((j : ℝ) + 1 / 2)| ≤ 1 / 2 := by
      by_cases hlt : Nat.floor u_t ≤ P.m₀ - 1
      · have hj_eq : (j : ℕ) = Nat.floor u_t := min_eq_left hlt
        rw [hj_eq, abs_le]; constructor <;> linarith [Nat.floor_le hut0, Nat.lt_floor_add_one u_t]
      · have hge : P.m₀ ≤ Nat.floor u_t := by omega
        have hj_eq : (j : ℕ) = P.m₀ - 1 := min_eq_right (by omega)
        have hu_eq_m : u_t = (P.m₀ : ℝ) :=
          le_antisymm hut_le (le_trans (by exact_mod_cast hge) (Nat.floor_le hut0))
        have hj_cast : (j : ℝ) = (P.m₀ : ℝ) - 1 := by
          rw [hj_eq, Nat.cast_sub (by have := P.m₀_pos; omega), Nat.cast_one]
        rw [hu_eq_m, hj_cast, abs_le]; constructor <;> linarith
    rw [show δ - (P.H₀ * (2⁻¹ : ℝ) ^ (k + 1) + ((j : ℝ) + 1 / 2) * (P.d k / 2)) =
      (u_t - ((j : ℝ) + 1 / 2)) * (P.d k / 2) by linarith,
      abs_mul, abs_of_pos (half_pos hdk)]
    nlinarith
  refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨α, mem_iUnion.mpr ⟨j, ?_⟩⟩⟩
  change dist (P.e.symm z) (P.e.symm (P.zCenter k α j)) < P.rin k
  rw [P.e.symm.isometry.dist_eq, dist_eq_norm]
  have hfst : |z.fst - (P.zCenter k α j).fst| ≤ P.L * √(n : ℝ) * (P.d k / 2) + P.d k / 4 := by
    rw [show z.fst - (P.zCenter k α j).fst =
      (P.γ z.snd - P.γ (P.yCenter k α)) + (δ - P.tCenter k j) by
        change z.fst - (P.γ (P.yCenter k α) + P.tCenter k j) = _; ring]
    have := P.L_pos
    calc |(P.γ z.snd - P.γ (P.yCenter k α)) + (δ - P.tCenter k j)|
        ≤ P.L * ‖z.snd - P.yCenter k α‖ + P.d k / 4 :=
          (abs_add_le _ _).trans (add_le_add (P.abs_γ_sub_le _ _) hδ_diff)
      _ ≤ P.L * √(n : ℝ) * (P.d k / 2) + P.d k / 4 := by nlinarith
  have hLS : (2 : ℝ) ≤ (P.L + 1) * √(n : ℝ) := by nlinarith [P.one_le_L, P.sqrt_n_ge_one]
  calc ‖z - P.zCenter k α j‖
      ≤ |(z - P.zCenter k α j).fst| + ‖(z - P.zCenter k α j).snd‖ := norm_withLpProd_le _
    _ ≤ (P.L * √(n : ℝ) * (P.d k / 2) + P.d k / 4) + √(n : ℝ) * (P.d k / 2) :=
        add_le_add hfst hy_norm
    _ < P.rin k := by unfold ChartParams.rin ChartParams.cr; nlinarith

private def ChartParams.Nov {n : ℕ} (P : ChartParams n) : ℕ :=
  2 * P.m₀ * (2 * (Nat.ceil (2 * P.ρfac) + 1) + 1) ^ (n - 1)

private theorem ChartParams.outer_overlap_bound {n : ℕ} (P : ChartParams n)
    (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ k ∈ Finset.range (N + 1),
      ∑ α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k),
        ∑ j : Fin P.m₀, (P.Bout k α j).indicator (fun _ ↦ (1 : ℝ)) x) ≤ (P.Nov : ℝ) := by
  classical
  let S_k : Finset ℕ := (Finset.range (N + 1)).filter fun k ↦
    ∃ (α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k)) (j : Fin P.m₀), x ∈ P.Bout k α j
  have hSk_card : S_k.card ≤ 2 := by
    by_cases hne : S_k.Nonempty
    · let k₀ := S_k.min' hne
      have hsub : S_k ⊆ {k₀, k₀ + 1} := fun k hk ↦ by
        have hle : k₀ ≤ k := Finset.min'_le S_k k hk
        have hlt : k ≤ k₀ + 1 := by
          by_contra hgt
          rcases (Finset.mem_filter.mp (Finset.min'_mem S_k hne)).2 with ⟨α₀, j₀, hx₀⟩
          rcases (Finset.mem_filter.mp hk).2 with ⟨α, j, hx⟩
          rcases P.mem_Bout_props hx₀ with ⟨_, hlo₀, _⟩
          rcases P.mem_Bout_props hx with ⟨_, _, hhi⟩
          have hpow : (2⁻¹ : ℝ) ^ k ≤ (1 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k₀ :=
            (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : k₀ + 2 ≤ k)).trans_eq
              (by rw [pow_add]; ring)
          have hHpow : P.H₀ * (2⁻¹ : ℝ) ^ k ≤ (1 / 4 : ℝ) * (P.H₀ * (2⁻¹ : ℝ) ^ k₀) := by
            have := mul_le_mul_of_nonneg_left hpow P.H₀_pos.le; linarith
          have hpos : 0 < P.H₀ * (2⁻¹ : ℝ) ^ k₀ := mul_pos P.H₀_pos (by positivity)
          linarith
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  let Mα : ℕ := Nat.ceil (2 * P.ρfac) + 1
  have hMα : 2 * P.ρfac < (Mα : ℝ) := by unfold Mα; push_cast; linarith [Nat.le_ceil (2 * P.ρfac)]
  have hband_bound : ∀ k : ℕ,
      (∑ α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k),
        ∑ j : Fin P.m₀, (P.Bout k α j).indicator (fun _ ↦ (1 : ℝ)) x) ≤
        ((P.m₀ * (2 * Mα + 1) ^ (n - 1) : ℕ) : ℝ) := by
    intro k
    let Sα : Finset (Fin (n - 1) → Fin (P.m₀ * 2 ^ k)) :=
      Finset.univ.filter fun α ↦ ∃ j : Fin P.m₀, x ∈ P.Bout k α j
    have hSα_card : Sα.card ≤ (2 * Mα + 1) ^ (n - 1) := by
      by_cases hne : Sα.Nonempty
      · rcases hne with ⟨α₀, hα₀⟩; rcases (Finset.mem_filter.mp hα₀).2 with ⟨j₀, hx₀⟩
        have hdiff : ∀ α ∈ Sα, ∀ a : Fin (n - 1), |(α a : ℝ) - (α₀ a : ℝ)| < (Mα : ℝ) := by
          intro α hα a; rcases (Finset.mem_filter.mp hα).2 with ⟨j, hx⟩
          have hd : ∀ (β : Fin (n - 1) → Fin (P.m₀ * 2 ^ k)) (i : Fin P.m₀),
              x ∈ P.Bout k β i → |(P.e x).snd a - P.yCenter k β a| < P.rout k := fun β i hxi ↦ by
            have h1 : dist x (P.cCenter k β i) < P.rout k := hxi
            rw [← P.e.isometry.dist_eq, ChartParams.cCenter, P.e.apply_symm_apply, dist_eq_norm]
              at h1
            have h2 := (PiLp.norm_apply_le ((P.e x).snd - P.yCenter k β) a).trans_lt
              ((norm_snd_le_norm_withLpProd _).trans_lt h1)
            rwa [Real.norm_eq_abs, PiLp.sub_apply] at h2
          have hy_dist : |P.yCenter k α a - P.yCenter k α₀ a| < 2 * P.rout k := by
            have h1 := hd α j hx; rw [abs_sub_comm] at h1; have h2 := hd α₀ j₀ hx₀
            have htri : |P.yCenter k α a - P.yCenter k α₀ a| ≤
                |P.yCenter k α a - (P.e x).snd a| + |(P.e x).snd a - P.yCenter k α₀ a| := by
              simpa [sub_add_sub_cancel] using
                abs_add_le (P.yCenter k α a - (P.e x).snd a) ((P.e x).snd a - P.yCenter k α₀ a)
            linarith
          have heq : P.yCenter k α a - P.yCenter k α₀ a = ((α a : ℝ) - (α₀ a : ℝ)) * P.d k := by
            change (-P.H₀ / 2 + ((α a : ℝ) + 1 / 2) * P.d k) -
              (-P.H₀ / 2 + ((α₀ a : ℝ) + 1 / 2) * P.d k) = _; ring
          rw [heq, abs_mul, abs_of_pos (P.d_pos k)] at hy_dist
          unfold ChartParams.rout at hy_dist; have hdk := P.d_pos k
          exact (by nlinarith : |(α a : ℝ) - (α₀ a : ℝ)| < 2 * P.ρfac).trans hMα
        let φ : (Fin (n - 1) → Fin (P.m₀ * 2 ^ k)) → (Fin (n - 1) → Fin (2 * Mα + 1)) :=
          fun α a ↦ if h : (α a : ℕ) + Mα - (α₀ a : ℕ) < 2 * Mα + 1 then
            ⟨(α a : ℕ) + Mα - (α₀ a : ℕ), h⟩ else ⟨0, Nat.succ_pos _⟩
        have hinj : Set.InjOn φ Sα := fun α₁ hα₁ α₂ hα₂ hφ ↦ by
          funext a; have h1 := abs_lt.mp (hdiff α₁ hα₁ a); have h2 := abs_lt.mp (hdiff α₂ hα₂ a)
          have hle₁ : (α₀ a : ℕ) ≤ (α₁ a : ℕ) + Mα := by
            have : ((α₀ a : ℕ) : ℝ) < ((α₁ a : ℕ) + Mα : ℕ) := by push_cast; linarith
            exact_mod_cast this.le
          have hlt₁ : (α₁ a : ℕ) + Mα - (α₀ a : ℕ) < 2 * Mα + 1 := by
            have : ((α₁ a : ℕ) : ℝ) < ((α₀ a : ℕ) + Mα : ℕ) := by push_cast; linarith
            have : (α₁ a : ℕ) < (α₀ a : ℕ) + Mα := by exact_mod_cast this
            omega
          have hle₂ : (α₀ a : ℕ) ≤ (α₂ a : ℕ) + Mα := by
            have : ((α₀ a : ℕ) : ℝ) < ((α₂ a : ℕ) + Mα : ℕ) := by push_cast; linarith
            exact_mod_cast this.le
          have hlt₂ : (α₂ a : ℕ) + Mα - (α₀ a : ℕ) < 2 * Mα + 1 := by
            have : ((α₂ a : ℕ) : ℝ) < ((α₀ a : ℕ) + Mα : ℕ) := by push_cast; linarith
            have : (α₂ a : ℕ) < (α₀ a : ℕ) + Mα := by exact_mod_cast this
            omega
          have hval := congrArg (fun f ↦ (f a).val) hφ
          simp only [φ, dite_eq_left hlt₁, dite_eq_left hlt₂] at hval; ext; omega
        exact (Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq
          (by simp)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    rw [(Finset.sum_subset (Finset.subset_univ Sα) fun α _ hα ↦ Finset.sum_eq_zero fun j _ ↦
      Set.indicator_of_notMem (fun hx ↦ hα (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hx⟩⟩))
        _).symm]
    calc ∑ α ∈ Sα, ∑ j : Fin P.m₀, (P.Bout k α j).indicator (fun _ ↦ (1 : ℝ)) x
        ≤ ∑ _α ∈ Sα, (P.m₀ : ℝ) := Finset.sum_le_sum fun α _ ↦
          (Finset.sum_le_sum fun j _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x).trans_eq
            (by simp)
      _ = (Sα.card : ℝ) * (P.m₀ : ℝ) := by simp
      _ ≤ ((2 * Mα + 1) ^ (n - 1) : ℕ) * (P.m₀ : ℝ) := by gcongr
      _ = ((P.m₀ * (2 * Mα + 1) ^ (n - 1) : ℕ) : ℝ) := by push_cast; ring
  rw [(Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦
    Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun j _ ↦
      Set.indicator_of_notMem (fun hx ↦ hnot (show k ∈ S_k from
        Finset.mem_filter.mpr ⟨hk, α, j, hx⟩)) _).symm]
  calc ∑ k ∈ S_k, ∑ α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k),
          ∑ j : Fin P.m₀, (P.Bout k α j).indicator (fun _ ↦ (1 : ℝ)) x
      ≤ ∑ _k ∈ S_k, ((P.m₀ * (2 * Mα + 1) ^ (n - 1) : ℕ) : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ hband_bound k
    _ = (S_k.card : ℝ) * ((P.m₀ * (2 * Mα + 1) ^ (n - 1) : ℕ) : ℝ) := by simp
    _ ≤ (2 : ℝ) * ((P.m₀ * (2 * Mα + 1) ^ (n - 1) : ℕ) : ℝ) := by gcongr; exact_mod_cast hSk_card
    _ = (P.Nov : ℝ) := by unfold ChartParams.Nov Mα; push_cast; ring

private theorem ChartParams.sum_integral_Bout_le {n : ℕ} (P : ChartParams n)
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    (hc : (U : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzChart P.e P.γ P.K P.h P.r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IntegrableOn f U volume) (hf0 : ∀ x, 0 ≤ f x)
    (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), ∑ α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k),
      ∑ j : Fin P.m₀, ∫ x in P.Bout k α j, f x) ≤
      (P.Nov : ℝ) * ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))), f x := by
  have hint : ∀ k (α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k)) (j : Fin P.m₀),
      Integrable ((P.Bout k α j).indicator f) volume := fun k α j ↦
    (hf.mono_set (P.Bout_subset hc k α j)).integrable_indicator Metric.isOpen_ball.measurableSet
  have hsum_int : (∑ k ∈ Finset.range (N + 1), ∑ α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k),
        ∑ j : Fin P.m₀, ∫ x in P.Bout k α j, f x) =
      ∫ x, ∑ k ∈ Finset.range (N + 1), ∑ α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k),
        ∑ j : Fin P.m₀, (P.Bout k α j).indicator f x := by
    rw [integral_finset_sum_aux _ fun k _ ↦ integrable_finset_sum_aux _ fun α _ ↦
      integrable_finset_sum_aux _ fun j _ ↦ hint k α j]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finset_sum_aux _ fun α _ ↦ integrable_finset_sum_aux _ fun j _ ↦ hint k α j]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_finset_sum_aux _ fun j _ ↦ hint k α j]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_indicator Metric.isOpen_ball.measurableSet).symm
  rw [hsum_int, ← integral_indicator U.isOpen.measurableSet, ← integral_const_mul]
  refine integral_mono
    (integrable_finset_sum_aux _ fun k _ ↦ integrable_finset_sum_aux _ fun α _ ↦
      integrable_finset_sum_aux _ fun j _ ↦ hint k α j)
    ((hf.integrable_indicator U.isOpen.measurableSet).const_mul _) fun x ↦ ?_
  by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ (Fin n)))
  · rw [Set.indicator_of_mem hxU]
    have hrew : (∑ k ∈ Finset.range (N + 1), ∑ α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k),
          ∑ j : Fin P.m₀, (P.Bout k α j).indicator f x) =
        (∑ k ∈ Finset.range (N + 1), ∑ α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k),
          ∑ j : Fin P.m₀, (P.Bout k α j).indicator (fun _ ↦ (1 : ℝ)) x) * f x := by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦
        Finset.sum_congr rfl fun j _ ↦ by
          by_cases hx : x ∈ P.Bout k α j
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul]
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
    rw [hrew]; exact mul_le_mul_of_nonneg_right (P.outer_overlap_bound N x) (hf0 x)
  · rw [Set.indicator_of_notMem hxU, mul_zero]
    exact le_of_eq (Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun α _ ↦
      Finset.sum_eq_zero fun j _ ↦
        Set.indicator_of_notMem (fun hx ↦ hxU (P.Bout_subset hc k α j hx)) f)

private theorem ChartParams.dist_vert_le {n : ℕ} (P : ChartParams n) (k : ℕ)
    (α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k)) (j : Fin (P.m₀ - 1)) :
    dist (P.cCenter k α ⟨j.val, by have := P.m₀_pos; omega⟩)
      (P.cCenter k α ⟨j.val + 1, by have := P.m₀_pos; omega⟩) ≤ P.rin k / 2 := by
  unfold ChartParams.cCenter; rw [P.e.symm.isometry.dist_eq, dist_eq_norm]
  have h1 : ‖P.zCenter k α ⟨j.val, by have := P.m₀_pos; omega⟩ -
      P.zCenter k α ⟨j.val + 1, by have := P.m₀_pos; omega⟩‖ ≤ P.d k / 2 := by
    refine (norm_withLpProd_le _).trans ?_
    have hsnd : (P.zCenter k α ⟨j.val, by have := P.m₀_pos; omega⟩ -
        P.zCenter k α ⟨j.val + 1, by have := P.m₀_pos; omega⟩).snd = 0 := sub_self _
    have hfst : |(P.zCenter k α ⟨j.val, by have := P.m₀_pos; omega⟩ -
        P.zCenter k α ⟨j.val + 1, by have := P.m₀_pos; omega⟩).fst| = P.d k / 2 := by
      change |(P.γ (P.yCenter k α) + P.tCenter k ⟨j.val, _⟩) -
        (P.γ (P.yCenter k α) + P.tCenter k ⟨j.val + 1, _⟩)| = P.d k / 2
      unfold ChartParams.tCenter; push_cast
      rw [show P.γ (P.yCenter k α) +
          (P.H₀ * (2⁻¹ : ℝ) ^ (k + 1) + ((j.val : ℝ) + 1 / 2) * (P.d k / 2)) -
        (P.γ (P.yCenter k α) +
          (P.H₀ * (2⁻¹ : ℝ) ^ (k + 1) + ((j.val : ℝ) + 1 + 1 / 2) * (P.d k / 2))) =
        -(P.d k / 2) by ring, abs_neg, abs_of_pos (half_pos (P.d_pos k))]
    rw [hsnd, norm_zero, add_zero, hfst]
  have hLS : (2 : ℝ) ≤ (P.L + 1) * √(n : ℝ) := by nlinarith [P.one_le_L, P.sqrt_n_ge_one]
  refine h1.trans ?_; unfold ChartParams.rin ChartParams.cr; nlinarith [P.d_pos k]

private theorem ChartParams.dist_inter_le {n : ℕ} (P : ChartParams n) (k : ℕ)
    (α : Fin (n - 1) → Fin (P.m₀ * 2 ^ (k + 1))) :
    dist (P.cCenter (k + 1) α ⟨P.m₀ - 1, by have := P.m₀_pos; omega⟩)
      (P.cCenter k (dyadicAnc (Nat.le_succ k) α) ⟨0, P.m₀_pos⟩) ≤ P.rin (k + 1) / 2 := by
  unfold ChartParams.cCenter; rw [P.e.symm.isometry.dist_eq, dist_eq_norm]
  set α' := dyadicAnc (Nat.le_succ k) α
  have hdk1 := P.d_succ k
  have hy_norm : ‖P.yCenter (k + 1) α - P.yCenter k α'‖ ≤ √(n : ℝ) * (P.d (k + 1) / 2) := by
    refine norm_euclidean_le_sqrt_mul _ (by linarith [P.d_pos (k + 1)]) fun a ↦ ?_
    rw [PiLp.sub_apply]
    have hq : (α' a : ℕ) = (α a : ℕ) / 2 := by simp [α']
    change |(-P.H₀ / 2 + ((α a : ℝ) + 1 / 2) * P.d (k + 1)) -
      (-P.H₀ / 2 + ((α' a : ℝ) + 1 / 2) * P.d k)| ≤ P.d (k + 1) / 2
    have hcast : ((α a : ℕ) : ℝ) = 2 * ((α' a : ℕ) : ℝ) + (((α a : ℕ) % 2 : ℕ) : ℝ) := by
      rw [hq]; exact_mod_cast (Nat.div_add_mod (α a : ℕ) 2).symm
    rw [hdk1] at *
    rcases Nat.mod_two_eq_zero_or_one (α a : ℕ) with h0 | h1
    · rw [h0, Nat.cast_zero, add_zero] at hcast
      rw [show (-P.H₀ / 2 + ((α a : ℝ) + 1 / 2) * (P.d k / 2)) -
        (-P.H₀ / 2 + ((α' a : ℝ) + 1 / 2) * P.d k) = -(P.d k / 4) by rw [hcast]; ring,
        abs_neg, abs_of_pos (by linarith [P.d_pos k])]; linarith
    · rw [h1, Nat.cast_one] at hcast
      rw [show (-P.H₀ / 2 + ((α a : ℝ) + 1 / 2) * (P.d k / 2)) -
        (-P.H₀ / 2 + ((α' a : ℝ) + 1 / 2) * P.d k) = P.d k / 4 by rw [hcast]; ring,
        abs_of_pos (by linarith [P.d_pos k])]; linarith
  have ht_diff : |P.tCenter (k + 1) ⟨P.m₀ - 1, by have := P.m₀_pos; omega⟩ -
      P.tCenter k ⟨0, P.m₀_pos⟩| ≤ (3 / 4 : ℝ) * P.d (k + 1) := by
    unfold ChartParams.tCenter
    have hm_cast : ((P.m₀ - 1 : ℕ) : ℝ) = (P.m₀ : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := P.m₀_pos; omega), Nat.cast_one]
    have hmd1 : (P.m₀ : ℝ) * (P.d (k + 1) / 2) = P.H₀ * (2⁻¹ : ℝ) ^ (k + 2) := by
      unfold ChartParams.d; have hm := P.m₀_cast_pos.ne'
      rw [pow_succ, pow_succ]; field_simp [hm]; rw [pow_succ]; ring
    have hpow : P.H₀ * (2⁻¹ : ℝ) ^ (k + 2) + P.H₀ * (2⁻¹ : ℝ) ^ (k + 2) =
        P.H₀ * (2⁻¹ : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    rw [show (P.H₀ * (2⁻¹ : ℝ) ^ (k + 1 + 1) + (((P.m₀ - 1 : ℕ) : ℝ) + 1 / 2) *
          (P.d (k + 1) / 2)) -
        (P.H₀ * (2⁻¹ : ℝ) ^ (k + 1) + ((0 : ℕ) + 1 / 2) * (P.d k / 2)) =
        -((3 / 4 : ℝ) * P.d (k + 1)) by rw [hm_cast, Nat.cast_zero] at *; linarith,
      abs_neg, abs_of_pos (by linarith [P.d_pos (k + 1)])]
  have hfst : |(P.zCenter (k + 1) α ⟨P.m₀ - 1, by have := P.m₀_pos; omega⟩ -
      P.zCenter k α' ⟨0, P.m₀_pos⟩).fst| ≤
      P.L * √(n : ℝ) * (P.d (k + 1) / 2) + (3 / 4 : ℝ) * P.d (k + 1) := by
    rw [show (P.zCenter (k + 1) α ⟨P.m₀ - 1, by have := P.m₀_pos; omega⟩ -
        P.zCenter k α' ⟨0, P.m₀_pos⟩).fst =
      (P.γ (P.yCenter (k + 1) α) - P.γ (P.yCenter k α')) +
        (P.tCenter (k + 1) ⟨P.m₀ - 1, by have := P.m₀_pos; omega⟩ - P.tCenter k ⟨0, P.m₀_pos⟩) by
          change (P.γ (P.yCenter (k + 1) α) + P.tCenter (k + 1) _) -
            (P.γ (P.yCenter k α') + P.tCenter k _) = _; ring]
    have := P.L_pos
    calc |(P.γ (P.yCenter (k + 1) α) - P.γ (P.yCenter k α')) + _|
        ≤ P.L * ‖P.yCenter (k + 1) α - P.yCenter k α'‖ + (3 / 4 : ℝ) * P.d (k + 1) :=
          (abs_add_le _ _).trans (add_le_add (P.abs_γ_sub_le _ _) ht_diff)
      _ ≤ P.L * √(n : ℝ) * (P.d (k + 1) / 2) + (3 / 4 : ℝ) * P.d (k + 1) := by nlinarith
  have hLS : (2 : ℝ) ≤ (P.L + 1) * √(n : ℝ) := by nlinarith [P.one_le_L, P.sqrt_n_ge_one]
  calc ‖P.zCenter (k + 1) α ⟨P.m₀ - 1, by have := P.m₀_pos; omega⟩ -
          P.zCenter k α' ⟨0, P.m₀_pos⟩‖
      ≤ |(P.zCenter (k + 1) α _ - P.zCenter k α' _).fst| +
          ‖(P.zCenter (k + 1) α _ - P.zCenter k α' _).snd‖ := norm_withLpProd_le _
    _ ≤ P.rin (k + 1) / 2 := by
        have hsnd : ‖(P.zCenter (k + 1) α ⟨P.m₀ - 1, by have := P.m₀_pos; omega⟩ -
            P.zCenter k α' ⟨0, P.m₀_pos⟩).snd‖ = ‖P.yCenter (k + 1) α - P.yCenter k α'‖ := rfl
        rw [hsnd]; unfold ChartParams.rin ChartParams.cr; nlinarith [P.d_pos (k + 1)]

private theorem ChartParams.dist_horiz_zero_le {n : ℕ} (P : ChartParams n)
    {α₁ α₂ : Fin (n - 1) → Fin (P.m₀ * 2 ^ 0)} (a₀ : Fin (n - 1))
    (hother : ∀ a ≠ a₀, α₁ a = α₂ a) (hstep : (α₁ a₀ : ℕ) = (α₂ a₀ : ℕ) + 1) :
    dist (P.cCenter 0 α₁ ⟨P.m₀ - 1, by have := P.m₀_pos; omega⟩)
      (P.cCenter 0 α₂ ⟨P.m₀ - 1, by have := P.m₀_pos; omega⟩) ≤ P.rin 0 / 2 := by
  unfold ChartParams.cCenter; rw [P.e.symm.isometry.dist_eq, dist_eq_norm]
  have hy_norm : ‖P.yCenter 0 α₁ - P.yCenter 0 α₂‖ = P.d 0 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (P.d_pos 0).le).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single a₀]
    · change ‖(-P.H₀ / 2 + ((α₁ a₀ : ℝ) + 1 / 2) * P.d 0) -
        (-P.H₀ / 2 + ((α₂ a₀ : ℝ) + 1 / 2) * P.d 0)‖ ^ 2 = (P.d 0) ^ 2
      have hcast : (α₁ a₀ : ℝ) = (α₂ a₀ : ℝ) + 1 := by exact_mod_cast hstep
      rw [hcast, Real.norm_eq_abs, show (-P.H₀ / 2 + ((α₂ a₀ : ℝ) + 1 + 1 / 2) * P.d 0) -
        (-P.H₀ / 2 + ((α₂ a₀ : ℝ) + 1 / 2) * P.d 0) = P.d 0 by ring, abs_of_pos (P.d_pos 0)]
    · intro a _ hne
      change ‖(-P.H₀ / 2 + ((α₁ a : ℝ) + 1 / 2) * P.d 0) -
        (-P.H₀ / 2 + ((α₂ a : ℝ) + 1 / 2) * P.d 0)‖ ^ 2 = 0
      rw [hother a hne, sub_self, norm_zero, zero_pow two_ne_zero]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  have hfst : |(P.zCenter 0 α₁ ⟨P.m₀ - 1, by have := P.m₀_pos; omega⟩ -
      P.zCenter 0 α₂ ⟨P.m₀ - 1, by have := P.m₀_pos; omega⟩).fst| ≤ P.L * P.d 0 := by
    rw [show (P.zCenter 0 α₁ ⟨P.m₀ - 1, by have := P.m₀_pos; omega⟩ -
        P.zCenter 0 α₂ ⟨P.m₀ - 1, by have := P.m₀_pos; omega⟩).fst =
      P.γ (P.yCenter 0 α₁) - P.γ (P.yCenter 0 α₂) by
        change (P.γ (P.yCenter 0 α₁) + P.tCenter 0 _) -
          (P.γ (P.yCenter 0 α₂) + P.tCenter 0 _) = _; ring]
    simpa [hy_norm] using P.abs_γ_sub_le (P.yCenter 0 α₁) (P.yCenter 0 α₂)
  have hLS : P.L + 1 ≤ (P.L + 1) * √(n : ℝ) := by nlinarith [P.L_pos, P.sqrt_n_ge_one]
  calc ‖P.zCenter 0 α₁ ⟨P.m₀ - 1, by have := P.m₀_pos; omega⟩ -
          P.zCenter 0 α₂ ⟨P.m₀ - 1, by have := P.m₀_pos; omega⟩‖
      ≤ |(P.zCenter 0 α₁ _ - P.zCenter 0 α₂ _).fst| +
          ‖(P.zCenter 0 α₁ _ - P.zCenter 0 α₂ _).snd‖ := norm_withLpProd_le _
    _ ≤ P.rin 0 / 2 := by
        have hsnd : ‖(P.zCenter 0 α₁ ⟨P.m₀ - 1, by have := P.m₀_pos; omega⟩ -
            P.zCenter 0 α₂ ⟨P.m₀ - 1, by have := P.m₀_pos; omega⟩).snd‖ = P.d 0 := hy_norm
        unfold ChartParams.rin ChartParams.cr; nlinarith [P.d_pos 0]

private theorem half_ball_subset_inter {n : ℕ} {c₁ c₂ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) (hdist : dist c₁ c₂ ≤ r₁ / 2) :
    Metric.ball c₁ (r₁ / 2) ⊆ Metric.ball c₁ r₁ ∩ Metric.ball c₂ r₂ := fun x hx ↦
  ⟨by change dist x c₁ < r₁
      linarith [show dist x c₁ < r₁ / 2 from hx, dist_nonneg (x := x) (y := c₁)],
   by change dist x c₂ < r₂
      calc dist x c₂ ≤ dist x c₁ + dist c₁ c₂ := dist_triangle x c₁ c₂
        _ < r₁ / 2 + r₁ / 2 := add_lt_add_of_lt_of_le hx hdist
        _ ≤ r₂ := by linarith⟩

private theorem ChartParams.band_zero_root_bound {n : ℕ} (P : ChartParams n)
    {M : Type*} [SeminormedAddCommGroup M]
    (f : (Fin (n - 1) → Fin (P.m₀ * 2 ^ 0)) → M) {c : ℝ} (hc0 : 0 ≤ c)
    (hstep : ∀ (α₁ α₂ : Fin (n - 1) → Fin (P.m₀ * 2 ^ 0)) (a₀ : Fin (n - 1)),
      (∀ a ≠ a₀, α₁ a = α₂ a) → (α₁ a₀ : ℕ) = (α₂ a₀ : ℕ) + 1 → ‖f α₁ - f α₂‖ ≤ c)
    (α : Fin (n - 1) → Fin (P.m₀ * 2 ^ 0)) :
    ‖f α - f (fun _ ↦ ⟨0, by simpa using P.m₀_pos⟩)‖ ≤ ((n - 1 : ℕ) * P.m₀ : ℝ) * c := by
  let αZero : Fin (n - 1) → Fin (P.m₀ * 2 ^ 0) := fun _ ↦ ⟨0, by simpa using P.m₀_pos⟩
  let wt : (Fin (n - 1) → Fin (P.m₀ * 2 ^ 0)) → ℕ := fun β ↦ ∑ a : Fin (n - 1), (β a : ℕ)
  have hind : ∀ (s : ℕ) (β : Fin (n - 1) → Fin (P.m₀ * 2 ^ 0)), wt β = s →
      ‖f β - f αZero‖ ≤ (s : ℝ) * c := by
    intro s; induction s with
    | zero =>
      intro β hwt
      have hβ : β = αZero := by
        funext a; ext; exact (Finset.sum_eq_zero_iff.mp hwt) a (Finset.mem_univ a)
      rw [hβ, sub_self, norm_zero, Nat.cast_zero, zero_mul]
    | succ s ih =>
      intro β hwt
      have hex : ∃ a₀ : Fin (n - 1), 0 < (β a₀ : ℕ) := by
        by_contra hall; push Not at hall
        have : wt β = 0 := Finset.sum_eq_zero fun a _ ↦ Nat.eq_zero_of_le_zero (hall a); omega
      rcases hex with ⟨a₀, ha₀⟩
      let β' : Fin (n - 1) → Fin (P.m₀ * 2 ^ 0) :=
        Function.update β a₀ ⟨(β a₀ : ℕ) - 1, lt_trans (Nat.sub_lt ha₀ zero_lt_one) (β a₀).isLt⟩
      have hother : ∀ a ≠ a₀, β a = β' a := fun a hne ↦ (Function.update_of_ne hne _ β).symm
      have hst : (β a₀ : ℕ) = (β' a₀ : ℕ) + 1 := by simp only [β', Function.update_self]; omega
      have hwt' : wt β' = s := by
        have hsum := Finset.add_sum_erase Finset.univ (fun a ↦ (β a : ℕ)) (Finset.mem_univ a₀)
        have hsum' := Finset.add_sum_erase Finset.univ (fun a ↦ (β' a : ℕ)) (Finset.mem_univ a₀)
        have herase : ∑ a ∈ Finset.univ.erase a₀, (β' a : ℕ) =
            ∑ a ∈ Finset.univ.erase a₀, (β a : ℕ) :=
          Finset.sum_congr rfl fun a ha ↦ by rw [← hother a (Finset.ne_of_mem_erase ha)]
        dsimp only [wt] at hwt ⊢; omega
      calc ‖f β - f αZero‖ = ‖(f β - f β') + (f β' - f αZero)‖ := by abel_nf
        _ ≤ ‖f β - f β'‖ + ‖f β' - f αZero‖ := norm_add_le _ _
        _ ≤ c + (s : ℝ) * c := add_le_add (hstep β β' a₀ hother hst) (ih β' hwt')
        _ = ((s + 1 : ℕ) : ℝ) * c := by push_cast; ring
  have hwt_le : (wt α : ℝ) ≤ ((n - 1 : ℕ) * P.m₀ : ℝ) := by
    have h1 : wt α ≤ (n - 1) * P.m₀ :=
      (Finset.sum_le_sum fun a _ ↦ by
        have := (α a).isLt; simp only [pow_zero, mul_one] at this; exact this.le).trans_eq (by simp)
    exact_mod_cast h1
  exact (hind (wt α) α rfl).trans (mul_le_mul_of_nonneg_right hwt_le hc0)

private theorem ChartParams.exists_chart_rigidity_bound {n : ℕ} (P : ChartParams n)
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    (hbdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    (hc : (U : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzChart P.e P.γ P.K P.h P.r)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hball : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      ∀ (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (Dv : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))),
        MemVectorW12 (ballOpens x₀ r) v Dv →
        ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
          ∫ x in Metric.ball x₀ (P.θ * r), ‖fderivMatrix (Dv x) - R‖ ^ 2 ≤
            C₀ * ∫ x in Metric.ball x₀ r, (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2) :
    ∃ C_chart : ℝ, 0 < C_chart ∧
      ∀ (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (Dv : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))),
        MemVectorW12 U v Dv →
          ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
            ∫ x in P.e.symm '' P.epiZ, ‖fderivMatrix (Dv x) - R‖ ^ 2 ≤
              C_chart * ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
                (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2 := by
  have hn0 : 0 < n := by have := P.hn; omega
  let vol0 : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * (P.rin 0) ^ n
  have hvol0_pos : 0 < vol0 := mul_pos (volume_real_pos_of_open Metric.isOpen_ball
    (Metric.nonempty_ball.mpr zero_lt_one) Metric.isBounded_ball) (pow_pos (P.rin_pos 0) n)
  let volBand : ℕ → ℝ := fun k ↦ vol0 * ((2 : ℝ) ^ n)⁻¹ ^ k
  have hvolBand_eq : ∀ k (α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k)) (j : Fin P.m₀),
      volume.real (P.Bin k α j) = volBand k := by
    intro k α j
    change volume.real (Metric.ball (P.cCenter k α j) (P.rin k)) = _
    rw [volume_real_ball_eq hn0 _ (P.rin_pos k).le]
    have hrin_k : P.rin k = P.rin 0 * (2⁻¹ : ℝ) ^ k := by
      unfold ChartParams.rin ChartParams.d; simp [pow_zero]; ring
    rw [hrin_k, mul_pow, inv_pow, inv_pow, ← pow_mul, mul_comm k n, pow_mul, ← inv_pow]
    dsimp only [volBand, vol0]; ring
  have hvolBand_half : ∀ k (α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k)) (j : Fin P.m₀),
      volume.real (Metric.ball (P.cCenter k α j) (P.rin k / 2)) = volBand k / (2 : ℝ) ^ n := by
    intro k α j
    rw [volume_real_ball_eq hn0 _ (half_pos (P.rin_pos k)).le, div_pow, ← hvolBand_eq k α j]
    change (P.rin k) ^ n / (2 : ℝ) ^ n * volume.real (Metric.ball 0 1) =
      volume.real (Metric.ball (P.cCenter k α j) (P.rin k)) / (2 : ℝ) ^ n
    rw [volume_real_ball_eq hn0 _ (P.rin_pos k).le]; ring
  let C_root_sq : ℝ := ((n - 1 : ℕ) * P.m₀ : ℝ) ^ 2 * ((2 : ℝ) ^ (n + 2) * C₀ / vol0)
  let C_tree : ℝ := 12 * (P.m₀ : ℝ) ^ 2 *
    ((2 : ℝ) ^ (n + 2) + (2 : ℝ) ^ (n + 1) + (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n - 1)) *
    C₀ * (P.Nov : ℝ)
  let C_chart : ℝ := 2 * C₀ * (P.Nov : ℝ) + 4 * C_tree +
    8 * ((P.m₀ : ℝ) ^ n * vol0) * C_root_sq + 1
  have hC_chart_pos : 0 < C_chart := by
    dsimp only [C_chart, C_tree, C_root_sq]; have := P.m₀_cast_pos; positivity
  refine ⟨C_chart, hC_chart_pos, fun v Dv hv ↦ ?_⟩
  set E_tot : ℝ := ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
    (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2
  have hE_tot_nonneg : 0 ≤ E_tot := integral_nonneg fun _ ↦ sq_nonneg _
  have hball_node : ∀ (k : ℕ) (α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k)) (j : Fin P.m₀),
      ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
        ∫ x in P.Bin k α j, ‖fderivMatrix (Dv x) - R‖ ^ 2 ≤
          C₀ * ∫ x in P.Bout k α j, (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2 := by
    intro k α j
    have hsub : ballOpens (P.cCenter k α j) (P.rout k) ≤ U :=
      fun _ hx ↦ P.Bout_subset hc k α j (mem_ballOpens.mp hx)
    simpa [ChartParams.Bin, ChartParams.Bout, P.θ_mul_rout k] using
      hball (P.cCenter k α j) (P.rout_pos k) v Dv (MemVectorW12.mono hv hsub)
  choose R hR_mem hR_bound using hball_node
  let Enode : (k : ℕ) → (Fin (n - 1) → Fin (P.m₀ * 2 ^ k)) → Fin P.m₀ → ℝ :=
    fun k α j ↦ ∫ x in P.Bin k α j, ‖fderivMatrix (Dv x) - R k α j‖ ^ 2
  have hEnode_nonneg : ∀ k α j, 0 ≤ Enode k α j := fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  let jTop : Fin P.m₀ := ⟨P.m₀ - 1, by have := P.m₀_pos; omega⟩
  let αZero : Fin (n - 1) → Fin (P.m₀ * 2 ^ 0) := fun _ ↦ ⟨0, by simpa using P.m₀_pos⟩
  let R_root : Matrix (Fin n) (Fin n) ℝ := R 0 αZero jTop
  have hBin_sub : ∀ k α j, P.Bin k α j ⊆ U := fun k α j ↦
    (Metric.ball_subset_ball (P.rin_lt_rout k).le).trans (P.Bout_subset hc k α j)
  have hpair_half : ∀ {k₁ k₂ : ℕ} {α₁ : Fin (n - 1) → Fin (P.m₀ * 2 ^ k₁)}
      {α₂ : Fin (n - 1) → Fin (P.m₀ * 2 ^ k₂)} {j₁ j₂ : Fin P.m₀},
      P.rin k₁ ≤ P.rin k₂ →
      dist (P.cCenter k₁ α₁ j₁) (P.cCenter k₂ α₂ j₂) ≤ P.rin k₁ / 2 →
      volBand k₁ * ‖R k₁ α₁ j₁ - R k₂ α₂ j₂‖ ^ 2 ≤
        (2 : ℝ) ^ (n + 1) * (Enode k₁ α₁ j₁ + Enode k₂ α₂ j₂) := by
    intro k₁ k₂ α₁ α₂ j₁ j₂ hrin hdist
    have hsub := half_ball_subset_inter hrin hdist
    have hp := pair_rotation_bound hv hbdd (hBin_sub k₁ α₁ j₁) (hBin_sub k₂ α₂ j₂)
      (hsub.trans inter_subset_left) (hsub.trans inter_subset_right) (R k₁ α₁ j₁) (R k₂ α₂ j₂)
    rw [hvolBand_half k₁ α₁ j₁, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
      at hp
    calc volBand k₁ * ‖R k₁ α₁ j₁ - R k₂ α₂ j₂‖ ^ 2
        ≤ (2 * Enode k₁ α₁ j₁ + 2 * Enode k₂ α₂ j₂) * (2 : ℝ) ^ n := hp
      _ = (2 : ℝ) ^ (n + 1) * (Enode k₁ α₁ j₁ + Enode k₂ α₂ j₂) := by rw [pow_succ]; ring
  have hroot_diff : ∀ α : Fin (n - 1) → Fin (P.m₀ * 2 ^ 0),
      ‖R 0 α jTop - R_root‖ ^ 2 ≤ C_root_sq * E_tot := by
    intro α
    have hlin := P.band_zero_root_bound (fun β ↦ R 0 β jTop)
      (c := √((2 : ℝ) ^ (n + 2) * C₀ / vol0) * √E_tot) (by positivity)
      (fun α₁ α₂ a₀ hother hst ↦ by
        have hp := hpair_half (k₁ := 0) (k₂ := 0) (α₁ := α₁) (α₂ := α₂) (j₁ := jTop) (j₂ := jTop)
          le_rfl (P.dist_horiz_zero_le a₀ hother hst)
        have hv0 : volBand 0 = vol0 := by simp [volBand]
        rw [hv0] at hp
        have hEn : ∀ β, Enode 0 β jTop ≤ C₀ * E_tot := fun β ↦
          (hR_bound 0 β jTop).trans (mul_le_mul_of_nonneg_left
            (setIntegral_mono_subset (hv.integrableOn_distSpecialOrthogonal_sq hbdd)
              (fun _ ↦ sq_nonneg _) (P.Bout_subset hc 0 β jTop)) hC₀.le)
        have hsq : ‖R 0 α₁ jTop - R 0 α₂ jTop‖ ^ 2 ≤ ((2 : ℝ) ^ (n + 2) * C₀ / vol0) * E_tot := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hvol0_pos, mul_comm (‖_‖ ^ 2)]
          calc vol0 * ‖R 0 α₁ jTop - R 0 α₂ jTop‖ ^ 2
              ≤ (2 : ℝ) ^ (n + 1) * (C₀ * E_tot + C₀ * E_tot) :=
                hp.trans (mul_le_mul_of_nonneg_left (add_le_add (hEn α₁) (hEn α₂)) (by positivity))
            _ = (2 : ℝ) ^ (n + 2) * C₀ * E_tot := by rw [pow_succ]; ring
        exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_mul (by positivity) E_tot)) α
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlin 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hE_tot_nonneg] at hsq
    exact hsq.trans_eq (by dsimp only [C_root_sq]; ring)
  have htrunc : ∀ N : ℕ,
      (∑ k ∈ Finset.range (N + 1), ∑ α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k),
        ∑ j : Fin P.m₀, ∫ x in P.Bin k α j, ‖fderivMatrix (Dv x) - R_root‖ ^ 2) ≤
        C_chart * E_tot := by
    intro N
    set E_sum : ℝ := ∑ k ∈ Finset.range (N + 1), ∑ α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k),
      ∑ j : Fin P.m₀, Enode k α j
    have hE_sum_le : E_sum ≤ C₀ * (P.Nov : ℝ) * E_tot := by
      calc E_sum
          ≤ C₀ * ∑ k ∈ Finset.range (N + 1), ∑ α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k),
              ∑ j : Fin P.m₀, ∫ x in P.Bout k α j,
                (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2 := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun α _ ↦
              Finset.sum_le_sum fun j _ ↦ hR_bound k α j
        _ ≤ C₀ * ((P.Nov : ℝ) * E_tot) :=
            mul_le_mul_of_nonneg_left
              (P.sum_integral_Bout_le hc (hv.integrableOn_distSpecialOrthogonal_sq hbdd)
                (fun _ ↦ sq_nonneg _) N) hC₀.le
        _ = C₀ * (P.Nov : ℝ) * E_tot := by ring
    have htree_sum : (∑ k ∈ Finset.range (N + 1), ∑ α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k),
          ∑ j : Fin P.m₀, volBand k * ‖R k α j - R 0 (dyadicAnc (Nat.zero_le k) α) jTop‖ ^ 2) ≤
        C_tree * E_tot := by
      have h1 := dyadic_tree_weighted_sum_bound P.hn P.m₀_pos R Enode hEnode_nonneg hvol0_pos.le
        (fun k α j ↦ hpair_half le_rfl (P.dist_vert_le k α j))
        (fun k α ↦ hpair_half
          (by unfold ChartParams.rin; rw [P.d_succ]; nlinarith [P.cr_pos, P.d_pos k])
          (P.dist_inter_le k α)) N
      have : 0 ≤ 12 * (P.m₀ : ℝ) ^ 2 *
          ((2 : ℝ) ^ (n + 2) + (2 : ℝ) ^ (n + 1) + (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n - 1)) := by
        positivity
      dsimp only [C_tree]; nlinarith
    have hvol_sum : (∑ k ∈ Finset.range (N + 1),
          ∑ _α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k), ∑ _j : Fin P.m₀, volBand k) ≤
        2 * ((P.m₀ : ℝ) ^ n * vol0) := by
      have hband : ∀ k : ℕ,
          (∑ _α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k), ∑ _j : Fin P.m₀, volBand k) =
            ((P.m₀ : ℝ) ^ n * vol0) * (2⁻¹ : ℝ) ^ k := by
        intro k
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
        dsimp only [volBand]; rw [mul_pow, ← pow_mul, mul_comm k (n - 1), pow_mul]
        have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by have := P.hn; omega)]
        have h2k : ((2 : ℝ) ^ (n - 1)) ^ k * ((2 : ℝ) ^ n)⁻¹ ^ k = (2⁻¹ : ℝ) ^ k := by
          rw [← mul_pow]; congr 1; rw [h2pow]; field_simp
        have hm_pow : (P.m₀ : ℝ) ^ (n - 1) * (P.m₀ : ℝ) = (P.m₀ : ℝ) ^ n := by
          rw [← pow_succ, Nat.sub_add_cancel (by have := P.hn; omega)]
        calc (P.m₀ : ℝ) ^ (n - 1) * ((2 : ℝ) ^ (n - 1)) ^ k *
              ((P.m₀ : ℝ) * (vol0 * ((2 : ℝ) ^ n)⁻¹ ^ k))
            = ((P.m₀ : ℝ) ^ (n - 1) * (P.m₀ : ℝ) * vol0) *
                (((2 : ℝ) ^ (n - 1)) ^ k * ((2 : ℝ) ^ n)⁻¹ ^ k) := by ring
          _ = ((P.m₀ : ℝ) ^ n * vol0) * (2⁻¹ : ℝ) ^ k := by rw [hm_pow, h2k]
      simp_rw [hband, ← Finset.mul_sum]
      have hgeom := geom_sum_le_inv_one_sub (q := (2⁻¹ : ℝ)) (by positivity) (by norm_num) (N + 1)
      norm_num at hgeom
      nlinarith [mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ (P.m₀ : ℝ) ^ n * vol0)]
    have hball_split : ∀ k (α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k)) (j : Fin P.m₀),
        ∫ x in P.Bin k α j, ‖fderivMatrix (Dv x) - R_root‖ ^ 2 ≤
          2 * Enode k α j +
            4 * (volBand k * ‖R k α j - R 0 (dyadicAnc (Nat.zero_le k) α) jTop‖ ^ 2) +
            4 * (volBand k * (C_root_sq * E_tot)) := by
      intro k α j
      have hBsub := hBin_sub k α j
      have hfin : volume (P.Bin k α j) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
      have hint_node := (hv.integrableOn_norm_sub_sq hbdd (R k α j)).mono_set hBsub
      have hR_split : ‖R k α j - R_root‖ ^ 2 ≤
          2 * ‖R k α j - R 0 (dyadicAnc (Nat.zero_le k) α) jTop‖ ^ 2 +
            2 * (C_root_sq * E_tot) := by
        have h1 := norm_sub_sq_le_two_mul (R k α j) R_root
          (R 0 (dyadicAnc (Nat.zero_le k) α) jTop)
        rw [norm_sub_rev (R 0 _ _) (R k α j)] at h1
        linarith [hroot_diff (dyadicAnc (Nat.zero_le k) α)]
      have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦
          2 * ‖R k α j - R_root‖ ^ 2) (P.Bin k α j) volume :=
        integrableOn_const (C := 2 * ‖R k α j - R_root‖ ^ 2) (hs := hfin)
      calc ∫ x in P.Bin k α j, ‖fderivMatrix (Dv x) - R_root‖ ^ 2
          ≤ ∫ x in P.Bin k α j, (2 * ‖fderivMatrix (Dv x) - R k α j‖ ^ 2 +
              2 * ‖R k α j - R_root‖ ^ 2) :=
            setIntegral_mono ((hv.integrableOn_norm_sub_sq hbdd R_root).mono_set hBsub)
              (integrable_add_fun (hint_node.const_mul 2) hconst_int) fun x ↦ by
                have := norm_sub_sq_le_two_mul (fderivMatrix (Dv x)) R_root (R k α j)
                rwa [norm_sub_rev (R k α j) (fderivMatrix (Dv x))] at this
        _ = 2 * Enode k α j + 2 * volBand k * ‖R k α j - R_root‖ ^ 2 := by
            rw [integral_add (hint_node.const_mul 2) hconst_int, integral_const_mul,
              setIntegral_const, smul_eq_mul, hvolBand_eq]; ring
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left hR_split (by positivity : 0 ≤ 2 * volBand k)
            linarith
    calc ∑ k ∈ Finset.range (N + 1), ∑ α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k), ∑ j : Fin P.m₀,
          ∫ x in P.Bin k α j, ‖fderivMatrix (Dv x) - R_root‖ ^ 2
        ≤ 2 * E_sum +
            4 * (∑ k ∈ Finset.range (N + 1), ∑ α, ∑ j,
              volBand k * ‖R k α j - R 0 (dyadicAnc (Nat.zero_le k) α) jTop‖ ^ 2) +
            4 * ((∑ k ∈ Finset.range (N + 1), ∑ _α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k),
              ∑ _j : Fin P.m₀, volBand k) * (C_root_sq * E_tot)) := by
          have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (N + 1)) ↦
            Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) ↦
              Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hball_split k α j
          simp_rw [Finset.sum_add_distrib] at h1
          have h2 : (∑ k ∈ Finset.range (N + 1), ∑ α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k),
              ∑ j : Fin P.m₀, 2 * Enode k α j) = 2 * E_sum := by
            simp_rw [← Finset.mul_sum]; rfl
          have h3 : (∑ k ∈ Finset.range (N + 1), ∑ α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k),
              ∑ j : Fin P.m₀,
                4 * (volBand k * ‖R k α j - R 0 (dyadicAnc (Nat.zero_le k) α) jTop‖ ^ 2)) =
              4 * ∑ k ∈ Finset.range (N + 1), ∑ α, ∑ j,
                volBand k * ‖R k α j - R 0 (dyadicAnc (Nat.zero_le k) α) jTop‖ ^ 2 := by
            simp_rw [← Finset.mul_sum]
          have h4 : (∑ k ∈ Finset.range (N + 1), ∑ _α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k),
              ∑ _j : Fin P.m₀, 4 * (volBand k * (C_root_sq * E_tot))) =
              4 * ((∑ k ∈ Finset.range (N + 1), ∑ _α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k),
                ∑ _j : Fin P.m₀, volBand k) * (C_root_sq * E_tot)) := by
            rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
          linarith
      _ ≤ C_chart * E_tot := by
          have hCR : 0 ≤ C_root_sq * E_tot := by dsimp only [C_root_sq]; positivity
          dsimp only [C_chart]; nlinarith
  refine ⟨R_root, hR_mem 0 αZero jTop, ?_⟩
  let W_seq : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun N ↦
    ⋃ k ∈ Finset.range (N + 1),
      ⋃ α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k), ⋃ j : Fin P.m₀, P.Bin k α j
  have hW_meas : ∀ N, MeasurableSet (W_seq N) := fun N ↦
    Finset.measurableSet_biUnion _ fun _ _ ↦
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet
  have hW_mono : Monotone W_seq := fun _ _ hle _ hx ↦ by
    rcases mem_iUnion₂.mp hx with ⟨k, hk, hrest⟩
    exact mem_iUnion₂.mpr ⟨k, Finset.range_mono (Nat.succ_le_succ hle) hk, hrest⟩
  have hW_sub : (⋃ N, W_seq N) ⊆ U := iUnion_subset fun _ ↦ iUnion₂_subset fun k _ ↦
    iUnion_subset fun α ↦ iUnion_subset fun j ↦ hBin_sub k α j
  have hW_int : ∀ N, ∫ x in W_seq N, ‖fderivMatrix (Dv x) - R_root‖ ^ 2 ≤ C_chart * E_tot := by
    intro N; have hf := hv.integrableOn_norm_sub_sq hbdd R_root
    refine (setIntegral_biUnion_le_sum (Finset.range (N + 1)) hf (fun _ ↦ sq_nonneg _)
      (fun _ _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
        Metric.isOpen_ball.measurableSet)
      (fun k _ ↦ iUnion_subset fun α ↦ iUnion_subset fun j ↦ hBin_sub k α j)).trans
      ((Finset.sum_le_sum fun k _ ↦ ?_).trans (htrunc N))
    change ∫ x in ⋃ α, ⋃ j, P.Bin k α j, ‖fderivMatrix (Dv x) - R_root‖ ^ 2 ≤ _
    rw [show (⋃ α : Fin (n - 1) → Fin (P.m₀ * 2 ^ k), ⋃ j : Fin P.m₀, P.Bin k α j) =
      ⋃ α ∈ (Finset.univ : Finset (Fin (n - 1) → Fin (P.m₀ * 2 ^ k))),
        ⋃ j : Fin P.m₀, P.Bin k α j by simp]
    refine (setIntegral_biUnion_le_sum Finset.univ hf (fun _ ↦ sq_nonneg _)
      (fun _ _ ↦ MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet)
      (fun α _ ↦ iUnion_subset fun j ↦ hBin_sub k α j)).trans (Finset.sum_le_sum fun α _ ↦ ?_)
    change ∫ x in ⋃ j, P.Bin k α j, ‖fderivMatrix (Dv x) - R_root‖ ^ 2 ≤ _
    rw [show (⋃ j : Fin P.m₀, P.Bin k α j) =
      ⋃ j ∈ (Finset.univ : Finset (Fin P.m₀)), P.Bin k α j by simp]
    exact setIntegral_biUnion_le_sum Finset.univ hf (fun _ ↦ sq_nonneg _)
      (fun _ _ ↦ Metric.isOpen_ball.measurableSet) (fun j _ ↦ hBin_sub k α j)
  have hlim := le_of_tendsto (tendsto_setIntegral_of_monotone hW_meas hW_mono
    ((hv.integrableOn_norm_sub_sq hbdd R_root).mono_set hW_sub)) (Eventually.of_forall hW_int)
  have hepi_sub : P.e.symm '' P.epiZ ⊆ ⋃ N, W_seq N := fun x hx ↦ by
    rcases mem_iUnion.mp (P.epi_subset_iUnion_Bin hx) with ⟨k, hk⟩
    exact mem_iUnion.mpr ⟨k, mem_iUnion₂.mpr ⟨k, Finset.self_mem_range_succ k, hk⟩⟩
  exact (setIntegral_mono_subset ((hv.integrableOn_norm_sub_sq hbdd R_root).mono_set hW_sub)
    (fun _ ↦ sq_nonneg _) hepi_sub).trans hlim

end ChartTree

/-! ### 3. Global Geometric Rigidity on Bounded Connected Lipschitz Domains -/

/-- **Global $L^2$ geometric rigidity on bounded connected Lipschitz domains**: any scale-invariant
interior-ball $L^2$ geometric rigidity estimate on $\mathbb{R}^n$ ($n \ge 2$) upgrades to a global
quantitative geometric rigidity bound `HasGeometricRigidityBound U C` on every connected, bounded
open Lipschitz domain $U \subset \mathbb{R}^n$. -/
theorem exists_hasGeometricRigidityBound_of_interior_ball_rigidity
    {n : ℕ} (hn : 2 ≤ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hball : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      ∀ (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (Dv : EuclideanSpace ℝ (Fin n) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))),
        MemVectorW12 (ballOpens x₀ r) v Dv →
        ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
          ∫ x in Metric.ball x₀ (θ * r), ‖fderivMatrix (Dv x) - R‖ ^ 2 ≤
            C₀ * ∫ x in Metric.ball x₀ r,
              (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2)
    (U : Opens (EuclideanSpace ℝ (Fin n)))
    (hconn : IsConnected (U : Set (EuclideanSpace ℝ (Fin n))))
    (hbdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    (hlip : (U : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (n - 1)))) :
    ∃ C : ℝ, 0 < C ∧ HasGeometricRigidityBound U C := by
  classical
  have hbdry : ∀ x ∈ frontier (U : Set (EuclideanSpace ℝ (Fin n))),
      ∃ (N W : Set (EuclideanSpace ℝ (Fin n))) (C_x : ℝ),
        IsOpen N ∧ x ∈ N ∧ IsOpen W ∧ W.Nonempty ∧ W = N ∩ U ∧ 0 < C_x ∧
        ∀ (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          (Dv : EuclideanSpace ℝ (Fin n) →
            (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))),
          MemVectorW12 U v Dv →
            ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
              ∫ y in W, ‖fderivMatrix (Dv y) - R‖ ^ 2 ≤
                C_x * ∫ y in (U : Set (EuclideanSpace ℝ (Fin n))),
                  (fderivMatrix (Dv y)).distSpecialOrthogonal ^ 2 := by
    intro x hx
    rcases (Set.isLipschitzDomain_iff_exists_mem_normalCylinder.mp hlip) x hx with
      ⟨e, γ, K, h, r, hc, hex⟩
    rcases hc.exists_isLipschitzChart_eq_zero hex with ⟨e', γ', h', r', hc', he'x⟩
    let P : ChartParams n :=
      ⟨hn, θ, hθ0, hθ1, e', γ', K, h', r', hc'.height_pos, hc'.radius_pos,
        hc'.lipschitzWith, hc'.apply_zero_of_mem_frontier hx he'x⟩
    rcases P.exists_chart_rigidity_bound hbdd hc' hC₀ hball with ⟨C_x, hCx_pos, hCx⟩
    exact ⟨P.e.symm '' P.nbhdZ, P.e.symm '' P.epiZ, C_x,
      P.e.symm.toHomeomorph.isOpenMap _ P.isOpen_nbhdZ,
      ⟨0, P.zero_mem_nbhdZ, by rw [← he'x, e'.symm_apply_apply]⟩,
      P.e.symm.toHomeomorph.isOpenMap _ P.isOpen_epiZ, P.nonempty_epiZ.image _,
      P.epi_eq_nbhd_inter hc', hCx_pos, hCx⟩
  choose N W C_b hNopen hNx hWopen hWne hWeq hCb_pos hCb using hbdry
  let N' : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun x ↦ if hx : x ∈ frontier (U : Set (EuclideanSpace ℝ (Fin n))) then N x hx else ∅
  have hfront_compact : IsCompact (frontier (U : Set (EuclideanSpace ℝ (Fin n)))) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  rcases hfront_compact.elim_finite_subcover_image (c := N')
      (fun x hx ↦ by simp only [N', dite_eq_left hx]; exact hNopen x hx)
      (fun x hx ↦ mem_biUnion hx (by simp only [N', dite_eq_left hx]; exact hNx x hx)) with
    ⟨s_b, hsb_sub, hsb_fin, hsb_cov⟩
  let t_b : Finset (EuclideanSpace ℝ (Fin n)) := hsb_fin.toFinset
  have htb_sub : ∀ x ∈ t_b, x ∈ frontier (U : Set (EuclideanSpace ℝ (Fin n))) :=
    fun x hx ↦ hsb_sub (hsb_fin.mem_toFinset.mp hx)
  let K_int : Set (EuclideanSpace ℝ (Fin n)) :=
    closure (U : Set (EuclideanSpace ℝ (Fin n))) \ ⋃ x ∈ t_b, N' x
  have hKint_open_union : IsOpen (⋃ x ∈ t_b, N' x) := isOpen_biUnion fun x hx ↦ by
    have hxf := htb_sub x hx; simp only [N', dite_eq_left hxf]; exact hNopen x hxf
  have hKint_compact : IsCompact K_int :=
    hbdd.isCompact_closure.of_isClosed_subset
      (isClosed_closure.inter hKint_open_union.isClosed_compl) Set.sdiff_subset
  have hKint_sub : K_int ⊆ U := fun y ⟨hycl, hynot⟩ ↦ by
    by_contra hyU
    have hyfr : y ∈ frontier (U : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [frontier, U.isOpen.interior_eq]; exact ⟨hycl, hyU⟩
    rcases mem_iUnion₂.mp (hsb_cov hyfr) with ⟨b, hb, hyb⟩
    exact hynot (mem_biUnion (hsb_fin.mem_toFinset.mpr hb) hyb)
  have hint_ball : ∀ y ∈ K_int, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball y ρ ⊆ U := fun y hy ↦
    Metric.isOpen_iff.mp U.isOpen y (hKint_sub hy)
  choose ρ_int hρ_pos hρ_sub using hint_ball
  let B' : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun y ↦ if hy : y ∈ K_int then Metric.ball y (θ * ρ_int y hy) else ∅
  rcases hKint_compact.elim_finite_subcover_image (c := B')
      (fun y hy ↦ by simp only [B', dite_eq_left hy]; exact Metric.isOpen_ball)
      (fun y hy ↦ mem_biUnion hy (by
        simp only [B',
          dite_eq_left hy]; exact Metric.mem_ball_self (mul_pos hθ0 (hρ_pos y hy)))) with
    ⟨s_i, hsi_sub, hsi_fin, hsi_cov⟩
  let t_i : Finset (EuclideanSpace ℝ (Fin n)) := hsi_fin.toFinset
  have hti_sub : ∀ y ∈ t_i, y ∈ K_int := fun y hy ↦ hsi_sub (hsi_fin.mem_toFinset.mp hy)
  let e_b : Fin t_b.card ≃ {x // x ∈ t_b} := (Fintype.equivFinOfCardEq (Fintype.card_coe t_b)).symm
  let e_i : Fin t_i.card ≃ {y // y ∈ t_i} := (Fintype.equivFinOfCardEq (Fintype.card_coe t_i)).symm
  let V : Fin (t_b.card + t_i.card) → Set (EuclideanSpace ℝ (Fin n)) :=
    Fin.addCases (fun idx ↦ W (e_b idx).val (htb_sub _ (e_b idx).property))
      (fun idx ↦ Metric.ball (e_i idx).val (θ * ρ_int (e_i idx).val (hti_sub _ (e_i idx).property)))
  let C_loc : Fin (t_b.card + t_i.card) → ℝ :=
    Fin.addCases (fun idx ↦ C_b (e_b idx).val (htb_sub _ (e_b idx).property)) (fun _ ↦ C₀)
  refine exists_hasGeometricRigidityBound_of_finite_open_cover hconn hbdd (V := V) (C_loc := C_loc)
    (fun i ↦ Fin.addCases (motive := fun i ↦ IsOpen (V i))
      (fun idx ↦ by simp only [V, Fin.addCases_left]; exact hWopen _ _)
      (fun idx ↦ by simp only [V, Fin.addCases_right]; exact Metric.isOpen_ball) i)
    (fun i ↦ Fin.addCases (motive := fun i ↦ (V i).Nonempty)
      (fun idx ↦ by simp only [V, Fin.addCases_left]; exact hWne _ _)
      (fun idx ↦ by
        simp only [V, Fin.addCases_right]
        exact Metric.nonempty_ball.mpr (mul_pos hθ0 (hρ_pos _ _))) i)
    (fun i ↦ Fin.addCases (motive := fun i ↦ V i ⊆ U)
      (fun idx ↦ by simp only [V, Fin.addCases_left]; rw [hWeq _ _]; exact inter_subset_right)
      (fun idx ↦ by
        simp only [V, Fin.addCases_right]
        exact (Metric.ball_subset_ball
          (mul_le_of_le_one_left (hρ_pos _ _).le hθ1.le)).trans (hρ_sub _ _)) i)
    (fun x hx ↦ ?_)
    (fun i ↦ Fin.addCases (motive := fun i ↦ 0 < C_loc i)
      (fun idx ↦ by simp only [C_loc, Fin.addCases_left]; exact hCb_pos _ _)
      (fun idx ↦ by simp only [C_loc, Fin.addCases_right]; exact hC₀) i)
    (fun v Dv hv i ↦ Fin.addCases
      (motive := fun i ↦ ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
        ∫ x in V i, ‖fderivMatrix (Dv x) - R‖ ^ 2 ≤
          C_loc i * ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
            (fderivMatrix (Dv x)).distSpecialOrthogonal ^ 2)
      (fun idx ↦ by simp only [V, C_loc, Fin.addCases_left]; exact hCb _ _ v Dv hv)
      (fun idx ↦ by
        simp only [V, C_loc, Fin.addCases_right]
        have hsub : ballOpens (e_i idx).val (ρ_int (e_i idx).val (hti_sub _
            (e_i idx).property)) ≤ U :=
          fun _ hx ↦ hρ_sub _ _ (mem_ballOpens.mp hx)
        rcases hball (e_i idx).val (hρ_pos _ _) v Dv (MemVectorW12.mono hv hsub) with ⟨R, hR, hbd⟩
        exact ⟨R, hR, hbd.trans (mul_le_mul_of_nonneg_left
          (setIntegral_mono_subset (hv.integrableOn_distSpecialOrthogonal_sq hbdd)
            (fun _ ↦ sq_nonneg _) (hρ_sub _ _)) hC₀.le)⟩) i)
  by_cases hN : ∃ b ∈ t_b, x ∈ N' b
  · rcases hN with ⟨b, hb, hxb⟩
    let idx := e_b.symm ⟨b, hb⟩
    refine mem_iUnion.mpr ⟨Fin.castAdd t_i.card idx, ?_⟩
    simp only [V, Fin.addCases_left, idx, Equiv.apply_symm_apply]
    have hbf := htb_sub b hb; rw [hWeq b hbf]; simp only [N', dite_eq_left hbf] at hxb
    exact ⟨hxb, hx⟩
  · have hxK : x ∈ K_int := ⟨subset_closure hx, by simpa using hN⟩
    rcases mem_iUnion₂.mp (hsi_cov hxK) with ⟨y, hy, hxy⟩
    have hyK : y ∈ K_int := hsi_sub hy; simp only [B', dite_eq_left hyK] at hxy
    let idx := e_i.symm ⟨y, hsi_fin.mem_toFinset.mpr hy⟩
    refine mem_iUnion.mpr ⟨Fin.natAdd t_b.card idx, ?_⟩
    simpa only [V, Fin.addCases_right, idx, Equiv.apply_symm_apply] using hxy

end PaperLib.GeometricRigidity
