/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.BorsukGenus
public import PaperLib.Analysis.ODE.BoundedLipschitzFlow
public import PaperLib.Analysis.Variational.Ekeland
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.CalculusOfVariations.SymmetricMountainPass
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Bartolo--Benci--Fortunato Finite-Genus Symmetric Multiplicity Theorem

This module proves the Bartolo--Benci--Fortunato finite-genus symmetric multiplicity theorem for
even $C^1$ functionals on real Banach spaces completely in Lean under standard Lean axioms.

The proof combines:
- Krasnoselskii genus stability, subadditivity, and frontier dimension lower bounds from
  `PaperLib.Analysis.CalculusOfVariations.BorsukGenus`,
- genus intersection with closed finite-codimensional complements from
  `PaperLib.Analysis.CalculusOfVariations.SymmetricMountainPass`,
- locally Lipschitz partitions of unity and global bounded-Lipschitz Banach ODE flows from
  `PaperLib.Analysis.ODE.BoundedLipschitzFlow`,
- Palais--Smale critical-set compactness and levelwise minimax deformation via the descent flow of
  a locally Lipschitz bounded odd pseudogradient vector field.

## Main declarations

- `PaperLib.CalculusOfVariations.krasnoselskiiGenus_le_one_of_finite`: every finite subset of a
  real normed space avoiding `0` has Krasnoselskii genus at most `1`.
- `PaperLib.CalculusOfVariations.exists_distinct_non_opposite_of_infinite`: every infinite subset
  of an additive group yields arbitrarily many pairwise distinct and non-opposite points.
- `PaperLib.CalculusOfVariations.exists_locallyLipschitz_bounded_odd_pseudogradient`: existence of
  a locally Lipschitz, norm-bounded (`≤ 1`), odd pseudogradient vector field on a real normed
  space.
- `PaperLib.CalculusOfVariations.oddBoundedFlowHomeomorph`: global odd homeomorphism flow generated
  by a locally Lipschitz, uniformly bounded odd vector field on a real Banach space.
- `PaperLib.CalculusOfVariations.descentOddHomeo`, `PaperLib.CalculusOfVariations.IsBBFAdmissible`,
  `PaperLib.CalculusOfVariations.bbfMinimaxLevel`: bounded-displacement descent odd homeomorphisms,
  admissible minimax sets, and Bartolo--Benci--Fortunato minimax levels.
- `PaperLib.CalculusOfVariations.bartoloBenciFortunato_multiplicity`: full
  Bartolo--Benci--Fortunato finite-genus symmetric multiplicity theorem assuming levelwise
  Palais--Smale compactness on `[β, γ]`.
- `PaperLib.CalculusOfVariations.bartoloBenciFortunato_multiplicity_of_isPalaisSmale`:
  specialization under global `TauCeti.IsPalaisSmale I`.
- `PaperLib.CalculusOfVariations.bartoloBenciFortunato_multiplicity_of_sphere_barrier`: full-sphere
  barrier specialization (`X₁ = ⊥`, `X₂ = ⊤`).

## References

* P. Bartolo, V. Benci, and D. Fortunato, *Abstract critical point theorems and applications to
  some nonlinear problems with "strong" resonance at infinity*, Nonlinear Analysis **7** (1983),
  981--1012.
* M. Struwe, *Variational Methods*, Springer, 1996.
* T. Bartsch, *Topological Methods for Variational Problems with Symmetries*, Lecture Notes in
  Mathematics **1560**, Springer, 1993.
* Elves Alves de Barros e Silva, Sergio H. Monari Soares, *Semilinear elliptic problems in
  $\mathbb{R}^N$: the interplay between the potential and the nonlinear term*, arXiv:2212.13300
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Module Set TauCeti Topology
open scoped NNReal

namespace PaperLib.CalculusOfVariations

open PaperLib.Analysis.CalculusOfVariations

/-! ### Symmetry, Palais--Smale compactness, and finite-set genus bounds -/

section GenusAndPalaisSmaleHelpers

private lemma fderiv_even_neg_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {I : X → ℝ} (hI_diff : Differentiable ℝ I) (hI_even : ∀ x, I (-x) = I x) (u v : X) :
    fderiv ℝ I (-u) (-v) = fderiv ℝ I u v := by
  have hcomp :
      HasFDerivAt (fun x ↦ I (-x)) ((fderiv ℝ I (-u)).comp (-ContinuousLinearMap.id ℝ X)) u :=
    (hI_diff (-u)).hasFDerivAt.comp u (hasFDerivAt_id u).neg
  rw [show (fun x ↦ I (-x)) = I from funext hI_even] at hcomp
  simpa using (DFunLike.congr_fun hcomp.fderiv v).symm

private lemma isSymmetric_image_odd {X Y : Type*} [Neg X] [Neg Y] {A : Set X}
    (hA : IsSymmetric A) {f : X → Y} (hf : ∀ x, f (-x) = -f x) : IsSymmetric (f '' A) := by
  rw [isSymmetric_iff] at hA ⊢
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨-x, hA x hx, hf x⟩

private lemma isSymmetric_criticalSet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {I : X → ℝ} (hI : ContDiff ℝ 1 I) (hI_even : ∀ u, I (-u) = I u) (c : ℝ) :
    IsSymmetric {u : X | I u = c ∧ fderiv ℝ I u = 0} := by
  rw [isSymmetric_iff]
  intro u ⟨hIu, hdfu⟩
  refine ⟨by rw [hI_even u]; exact hIu, ?_⟩
  ext v
  have h1 := fderiv_even_neg_apply (hI.differentiable one_ne_zero) hI_even u (-v)
  simpa only [neg_neg, hdfu, zero_apply] using h1

private theorem isCompact_criticalSet_of_isPalaisSmaleAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {I : X → ℝ} (hI : ContDiff ℝ 1 I) {c : ℝ} (hps : IsPalaisSmaleAt I c) :
    IsCompact {u : X | I u = c ∧ fderiv ℝ I u = 0} := by
  rw [isCompact_iff_isSeqCompact]
  intro u hu
  have hps_seq : IsPalaisSmaleSeqAt I c u := isPalaisSmaleSeqAt_iff.mpr
    ⟨by rw [show (I ∘ u) = fun _ ↦ c from funext fun n ↦ (hu n).1]; exact tendsto_const_nhds,
      by rw [show (fun n ↦ ‖fderiv ℝ I (u n)‖) = fun _ ↦ 0 from
        funext fun n ↦ by simp [(hu n).2]]; exact tendsto_const_nhds⟩
  obtain ⟨x₀, σ, hσ, hlim⟩ := (isPalaisSmaleAt_iff.mp hps) u hps_seq
  have hIx₀ : I x₀ = c := tendsto_nhds_unique ((hI.continuous.tendsto x₀).comp hlim)
    (hps_seq.tendsto_apply.comp hσ.tendsto_atTop)
  have hdfx₀ : fderiv ℝ I x₀ = 0 :=
    tendsto_nhds_unique (((hI.continuous_fderiv one_ne_zero).tendsto x₀).comp hlim)
      (hps_seq.tendsto_fderiv.comp hσ.tendsto_atTop)
  exact ⟨x₀, ⟨hIx₀, hdfx₀⟩, σ, hσ, hlim⟩

private theorem exists_gradient_lower_bound_away_from_criticalSet {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {I : X → ℝ} (hI : ContDiff ℝ 1 I) {c : ℝ}
    (hps : IsPalaisSmaleAt I c) {d₀ : ℝ} (hd₀ : 0 < d₀) :
    ∃ δ₁ > 0, ∃ μ > 0, ∀ x : X,
      x ∉ thickening d₀ {u : X | I u = c ∧ fderiv ℝ I u = 0} →
      |I x - c| ≤ δ₁ → μ ≤ ‖fderiv ℝ I x‖ := by
  let K : Set X := {u : X | I u = c ∧ fderiv ℝ I u = 0}
  by_contra! hno
  choose u hu_out hu_val hu_df using fun n : ℕ ↦
    hno (((n : ℝ) + 1)⁻¹) (inv_pos.mpr (by positivity)) (((n : ℝ) + 1)⁻¹)
      (inv_pos.mpr (by positivity))
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hps_seq : IsPalaisSmaleSeqAt I c u := isPalaisSmaleSeqAt_iff.mpr
    ⟨tendsto_iff_dist_tendsto_zero.mpr <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ ↦ dist_nonneg)
          (fun n ↦ by simpa only [Function.comp_def, Real.dist_eq] using hu_val n),
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
        (fun _ ↦ norm_nonneg _) (fun n ↦ (hu_df n).le)⟩
  obtain ⟨x₀, σ, hσ, hlim⟩ := (isPalaisSmaleAt_iff.mp hps) u hps_seq
  have hx₀K : x₀ ∈ K :=
    ⟨tendsto_nhds_unique ((hI.continuous.tendsto x₀).comp hlim)
        (hps_seq.tendsto_apply.comp hσ.tendsto_atTop),
      tendsto_nhds_unique (((hI.continuous_fderiv one_ne_zero).tendsto x₀).comp hlim)
        (hps_seq.tendsto_fderiv.comp hσ.tendsto_atTop)⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim d₀ hd₀
  exact hu_out (σ N) (mem_thickening_iff.mpr ⟨x₀, hx₀K, hN N le_rfl⟩)

private theorem exists_continuousLinearMap_ne_zero_on_finset {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (s : Finset X) (hs : ∀ x ∈ s, x ≠ 0) :
    ∃ L : X →L[ℝ] ℝ, ∀ x ∈ s, L x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ hx ↦ absurd hx (Finset.notMem_empty _)⟩
  | @insert a s _ ih =>
    have ha0 : a ≠ 0 := hs a (Finset.mem_insert_self a s)
    obtain ⟨L, hL⟩ := ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
    by_cases hLa : L a = 0
    · obtain ⟨M, -, hMa⟩ := exists_dual_vector ℝ a (norm_ne_zero_iff.mpr ha0)
      have hMa_ne : M a ≠ 0 := by rw [hMa]; exact norm_ne_zero_iff.mpr ha0
      let bad : Set ℝ := {0} ∪ ⋃ x ∈ s, {t : ℝ | L x + t * M x = 0}
      have hbad_fin : bad.Finite := by
        refine (Set.finite_singleton 0).union (s.finite_toSet.biUnion fun x hx ↦ ?_)
        by_cases hMx : M x = 0
        · have hemp : {t : ℝ | L x + t * M x = 0} = ∅ := by
            ext t; simp [hMx, hL x hx]
          rw [hemp]; exact Set.finite_empty
        · have hsub : {t : ℝ | L x + t * M x = 0} ⊆ {-L x / M x} := fun t ht ↦ by
            rw [Set.mem_singleton_iff]
            have h0 : L x + t * M x = 0 := ht
            exact eq_div_of_mul_eq hMx (by linarith)
          exact (Set.finite_singleton _).subset hsub
      obtain ⟨t, ht_bad⟩ := Set.infinite_univ.exists_notMem_finite hbad_fin
      refine ⟨L + t • M, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · simp only [add_apply, smul_apply, smul_eq_mul, hLa, zero_add]
        exact mul_ne_zero (fun ht0 ↦ ht_bad.2 (Or.inl ht0)) hMa_ne
      · intro h0
        exact ht_bad.2 (Or.inr (Set.mem_biUnion hxs h0))
    · exact ⟨L, fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact hLa
        · exact hL x hxs⟩

/-- Every finite subset of a real normed space avoiding `0` has Krasnoselskii genus at most `1`. -/
theorem krasnoselskiiGenus_le_one_of_finite {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {F : Set X} (hF_fin : F.Finite) (h0 : (0 : X) ∉ F) :
    krasnoselskiiGenus F ≤ 1 := by
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_ne_zero_on_finset hF_fin.toFinset
    fun x hx h0x ↦ h0 (h0x ▸ hF_fin.mem_toFinset.mp hx)
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, krasnoselskiiGenus_le_natCast_iff,
    hasOddNonzeroMap_iff]
  refine ⟨fun x _ ↦ L x, (continuous_pi fun _ ↦ L.continuous).continuousOn,
    fun x _ ↦ funext fun _ ↦ map_neg L x, fun x hx hfx ↦ ?_⟩
  exact hL x (hF_fin.mem_toFinset.mpr hx) (congrFun hfx 0)

/-- Every infinite subset `K` of an additive group contains `n` points `u : Fin n → X` in `K`
that are pairwise distinct and non-opposite (`u i ≠ u j ∧ u i ≠ -u j` for `i ≠ j`). -/
theorem exists_distinct_non_opposite_of_infinite {X : Type*} [AddCommGroup X]
    {K : Set X} (hK_inf : K.Infinite) (n : ℕ) :
    ∃ u : Fin n → X, (∀ i, u i ∈ K) ∧ (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -u j) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨u, huK, hudist⟩ := ih
    let S : Set X := range u ∪ range (fun i ↦ -u i)
    have hS_fin : S.Finite := (finite_range u).union (finite_range _)
    obtain ⟨w, hwK, hwS⟩ := (hK_inf.sdiff hS_fin).nonempty
    refine ⟨Fin.snoc u w, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · by_cases hi : i = Fin.last n
      · subst hi; simpa only [Fin.snoc_last] using hwK
      · have hlt : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h ↦ hi (Fin.ext h))
        have heq : i = Fin.castSucc ⟨i.val, hlt⟩ := Fin.ext rfl
        rw [heq, Fin.snoc_castSucc]; exact huK ⟨i.val, hlt⟩
    · by_cases hi : i = Fin.last n <;> by_cases hj : j = Fin.last n
      · exact (hij (hi.trans hj.symm)).elim
      · subst hi
        have hlt : j.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h ↦ hj (Fin.ext h))
        have heqj : j = Fin.castSucc ⟨j.val, hlt⟩ := Fin.ext rfl
        rw [heqj, Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨fun h ↦ hwS (Or.inl ⟨⟨j.val, hlt⟩, h.symm⟩),
          fun h ↦ hwS (Or.inr ⟨⟨j.val, hlt⟩, h.symm⟩)⟩
      · subst hj
        have hlt : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h ↦ hi (Fin.ext h))
        have heqi : i = Fin.castSucc ⟨i.val, hlt⟩ := Fin.ext rfl
        rw [heqi, Fin.snoc_castSucc, Fin.snoc_last]
        exact ⟨fun h ↦ hwS (Or.inl ⟨⟨i.val, hlt⟩, h⟩),
          fun h ↦ hwS (Or.inr ⟨⟨i.val, hlt⟩, by dsimp only; rw [h, neg_neg]⟩)⟩
      · have hlti : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h ↦ hi (Fin.ext h))
        have hltj : j.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h ↦ hj (Fin.ext h))
        have heqi : i = Fin.castSucc ⟨i.val, hlti⟩ := Fin.ext rfl
        have heqj : j = Fin.castSucc ⟨j.val, hltj⟩ := Fin.ext rfl
        rw [heqi, heqj, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hudist ⟨i.val, hlti⟩ ⟨j.val, hltj⟩ fun hab ↦
          hij (heqi.trans ((congrArg Fin.castSucc hab).trans heqj.symm))

end GenusAndPalaisSmaleHelpers

/-! ### Locally Lipschitz bounded odd pseudogradient -/

section OddPseudogradient

private lemma exists_norm_le_one_and_gt {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {L : X →L[ℝ] ℝ} {a : ℝ} (ha : 0 < a) (hL : a < ‖L‖) :
    ∃ v : X, ‖v‖ ≤ 1 ∧ a < L v := by
  by_contra! h
  refine hL.not_ge (L.opNorm_le_of_unit_norm ha.le fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [h (-x) (by simpa only [norm_neg] using hx.le), map_neg L x], h x hx.le⟩

private theorem exists_locallyLipschitz_bounded_pseudogradient {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {I : X → ℝ} (hI : ContDiff ℝ 1 I) {K : Set X} {c d₀ δ₁ μ : ℝ}
    (hδ₁ : 0 < δ₁) (hμ : 0 < μ)
    (hgrad : ∀ x : X, x ∉ thickening d₀ K → |I x - c| ≤ δ₁ → μ ≤ ‖fderiv ℝ I x‖) :
    ∃ V₀ : X → X,
      (∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L V₀ (ball x r)) ∧
      (∀ x, ‖V₀ x‖ ≤ 1) ∧
      (∀ x, 0 ≤ fderiv ℝ I x (V₀ x)) ∧
      (∀ x, |I x - c| ≤ δ₁ / 2 → x ∉ thickening d₀ K → μ / 2 ≤ fderiv ℝ I x (V₀ x)) := by
  classical
  let G : Set X := {x : X | μ / 2 < ‖fderiv ℝ I x‖}
  have hloc (x : X) : ∃ (r : ℝ) (v : X), 0 < r ∧ ‖v‖ ≤ 1 ∧
      (x ∈ G → ∀ y ∈ ball x r, μ / 2 < fderiv ℝ I y v) := by
    by_cases hx : x ∈ G
    · obtain ⟨v, hv_norm, hv_gt⟩ := exists_norm_le_one_and_gt (half_pos hμ) hx
      have hopen : IsOpen {y : X | μ / 2 < fderiv ℝ I y v} :=
        isOpen_lt continuous_const
          ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hI.continuous_fderiv one_ne_zero))
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen x hv_gt
      exact ⟨r, v, hr_pos, hv_norm, fun _ y hy ↦ hr_sub hy⟩
    · exact ⟨1, 0, zero_lt_one, by simp, fun h ↦ (hx h).elim⟩
  choose r v hr_pos hv_norm hball using hloc
  let U : Option X → Set X
    | none => {y : X | δ₁ / 2 < |I y - c|} ∪ thickening d₀ K
    | some x => if x ∈ G then ball x (r x) else ∅
  let dir : Option X → X
    | none => 0
    | some x => if x ∈ G then v x else 0
  have hdir_norm (i : Option X) : ‖dir i‖ ≤ 1 := by
    cases i with
    | none => simp [dir]
    | some x => dsimp only [dir]; split_ifs; exacts [hv_norm x, by simp]
  have hU_open : ∀ i : Option X, IsOpen (U i) := by
    intro i; cases i with
    | none =>
      exact (isOpen_lt continuous_const ((hI.continuous.sub continuous_const).abs)).union
        isOpen_thickening
    | some x => dsimp only [U]; split_ifs; exacts [isOpen_ball, isOpen_empty]
  have hU_cover : ⋃ i : Option X, U i = univ := by
    ext y; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hy : y ∈ U none
    · exact ⟨none, hy⟩
    · have hband : |I y - c| ≤ δ₁ := by
        have hnot : ¬ δ₁ / 2 < |I y - c| := fun h ↦ hy (Or.inl h)
        linarith
      have hout : y ∉ thickening d₀ K := fun h ↦ hy (Or.inr h)
      have hyG : y ∈ G := lt_of_lt_of_le (half_lt_self hμ) (hgrad y hout hband)
      exact ⟨some y, by simp [U, hyG, hr_pos y]⟩
  obtain ⟨χ, hχ_nonneg, hχ_lf, hχ_sub, hχ_sum, hχ_lip⟩ :=
    Metric.exists_locallyLipschitz_partitionOfUnity hU_open hU_cover
  let V₀ : X → X := fun y ↦ ∑ᶠ i : Option X, χ i y • dir i
  have hfin_ball (x : X) : ∃ ρ > 0, ∃ s : Finset (Option X), s.Nonempty ∧
      ∀ y ∈ ball x ρ, Function.support (fun i ↦ χ i y) ⊆ (s : Set (Option X)) := by
    obtain ⟨W₀, hW₀_nhds, hW₀_fin⟩ := hχ_lf x
    obtain ⟨ρ, hρ_pos, hball_W₀⟩ := Metric.mem_nhds_iff.mp hW₀_nhds
    let s : Finset (Option X) := hW₀_fin.toFinset
    have hsup : ∀ y ∈ ball x ρ, Function.support (fun i ↦ χ i y) ⊆ (s : Set (Option X)) := by
      intro y hy i hi; rw [Finset.mem_coe, Finite.mem_toFinset]; exact ⟨y, hi, hball_W₀ hy⟩
    have hs_ne : s.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hx_sub := hsup x (mem_ball_self hρ_pos); rw [hempty] at hx_sub
      have hsum0 : ∑ᶠ i, χ i x = 0 := by
        rw [finsum_eq_sum_of_support_subset _ hx_sub, Finset.sum_empty]
      linarith [hχ_sum x]
    exact ⟨ρ, hρ_pos, s, hs_ne, hsup⟩
  have hV₀_sum_eq {x : X} {s : Finset (Option X)}
      (hs : Function.support (fun i ↦ χ i x) ⊆ (s : Set (Option X))) :
      V₀ x = ∑ i ∈ s, χ i x • dir i :=
    finsum_eq_sum_of_support_subset _ fun i hi ↦ hs (left_ne_zero_of_smul hi)
  refine ⟨V₀, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨ρ, hρ_pos, s, hs_ne, hsup⟩ := hfin_ball x
    choose ri hri Li hLi using fun i : Option X ↦ hχ_lip i x
    let r₀ : ℝ := min ρ (s.inf' hs_ne ri)
    have hr₀_pos : 0 < r₀ := lt_min hρ_pos ((Finset.lt_inf'_iff hs_ne).mpr fun i _ ↦ hri i)
    refine ⟨r₀, hr₀_pos, ∑ i ∈ s, Li i, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
    rw [dist_eq_norm, hV₀_sum_eq (hsup y (ball_subset_ball (min_le_left _ _) hy)),
      hV₀_sum_eq (hsup z (ball_subset_ball (min_le_left _ _) hz)), ← Finset.sum_sub_distrib]
    calc ‖∑ i ∈ s, (χ i y • dir i - χ i z • dir i)‖
      _ ≤ ∑ i ∈ s, ‖χ i y • dir i - χ i z • dir i‖ := norm_sum_le s _
      _ = ∑ i ∈ s, |χ i y - χ i z| * ‖dir i‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i ∈ s, (Li i : ℝ) * dist y z * 1 := Finset.sum_le_sum fun i hi ↦ by
          have hlip_i : |χ i y - χ i z| ≤ (Li i : ℝ) * dist y z := by
            simpa only [Real.dist_eq] using (hLi i).dist_le_mul y
              (ball_subset_ball ((min_le_right _ _).trans (Finset.inf'_le ri hi)) hy) z
              (ball_subset_ball ((min_le_right _ _).trans (Finset.inf'_le ri hi)) hz)
          exact mul_le_mul hlip_i (hdir_norm i) (norm_nonneg _) (by positivity)
      _ = ((∑ i ∈ s, Li i : ℝ≥0) : ℝ) * dist y z := by
          simp only [mul_one, ← Finset.sum_mul, NNReal.coe_sum]
  · intro y
    obtain ⟨ρ, hρ_pos, s, _, hsup⟩ := hfin_ball y
    have hsy := hsup y (mem_ball_self hρ_pos)
    rw [hV₀_sum_eq hsy]
    calc ‖∑ i ∈ s, χ i y • dir i‖
      _ ≤ ∑ i ∈ s, ‖χ i y • dir i‖ := norm_sum_le s _
      _ = ∑ i ∈ s, χ i y * ‖dir i‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_nonneg i y)]
      _ ≤ ∑ i ∈ s, χ i y * 1 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hdir_norm i) (hχ_nonneg i y)
      _ = 1 := by simp [← finsum_eq_sum_of_support_subset _ hsy, hχ_sum y]
  · intro y
    obtain ⟨ρ, hρ_pos, s, _, hsup⟩ := hfin_ball y
    rw [hV₀_sum_eq (hsup y (mem_ball_self hρ_pos)), map_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    by_cases hi : χ i y = 0
    · simp [hi]
    · have hyU : y ∈ U i := hχ_sub i hi
      cases i with
      | none => simp [dir]
      | some x =>
        dsimp only [U] at hyU
        split_ifs at hyU with hxG
        · simp only [dir, hxG, ↓reduceIte]
          exact mul_nonneg (hχ_nonneg (some x) y) ((half_pos hμ).le.trans (hball x hxG y hyU).le)
        · exact (notMem_empty y hyU).elim
  · intro y hy_band hy_out
    obtain ⟨ρ, hρ_pos, s, _, hsup⟩ := hfin_ball y
    have hsy := hsup y (mem_ball_self hρ_pos)
    have hnone0 : χ none y = 0 := by
      by_contra hne
      rcases hχ_sub none hne with hlt | hth
      · exact hy_band.not_gt hlt
      · exact hy_out hth
    rw [hV₀_sum_eq hsy, map_sum]
    have hsum_le : ∑ i ∈ s, χ i y * (μ / 2) ≤ ∑ i ∈ s, fderiv ℝ I y (χ i y • dir i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      by_cases hi : χ i y = 0
      · simp [hi]
      · have hine : i ≠ none := fun heq ↦ hi (heq ▸ hnone0)
        obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.mp hine
        have hyU : y ∈ U (some x) := hχ_sub (some x) hi
        dsimp only [U] at hyU
        split_ifs at hyU with hxG
        · simp only [dir, hxG, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (hball x hxG y hyU).le (hχ_nonneg (some x) y)
        · exact (notMem_empty y hyU).elim
    calc μ / 2
      _ = (∑ i ∈ s, χ i y) * (μ / 2) := by
          rw [← finsum_eq_sum_of_support_subset _ hsy, hχ_sum y, one_mul]
      _ = ∑ i ∈ s, χ i y * (μ / 2) := Finset.sum_mul _ _ _
      _ ≤ ∑ i ∈ s, fderiv ℝ I y (χ i y • dir i) := hsum_le

/-- **Locally Lipschitz bounded odd pseudogradient on a real normed space.**
Given an even $C^1$ functional `I : X → ℝ`, a symmetric set `K ⊆ X`, and positive parameters
`d₀, δ₁, μ` with `μ ≤ ‖fderiv ℝ I x‖` on `{x | |I x - c| ≤ δ₁} \ thickening d₀ K`, there exists
an odd, globally `≤ 1`-bounded vector field `V : X → X` that is Lipschitz on an open ball around
every point, satisfies `0 ≤ fderiv ℝ I x (V x)` everywhere, and satisfies
`μ / 2 ≤ fderiv ℝ I x (V x)` whenever `|I x - c| ≤ δ₁ / 2` and `x ∉ thickening d₀ K`. -/
theorem exists_locallyLipschitz_bounded_odd_pseudogradient {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {I : X → ℝ} (hI : ContDiff ℝ 1 I) (hI_even : ∀ x, I (-x) = I x)
    {K : Set X} (hK_symm : IsSymmetric K) {c d₀ δ₁ μ : ℝ} (hδ₁ : 0 < δ₁) (hμ : 0 < μ)
    (hgrad : ∀ x : X, x ∉ thickening d₀ K → |I x - c| ≤ δ₁ → μ ≤ ‖fderiv ℝ I x‖) :
    ∃ V : X → X,
      (∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L V (ball x r)) ∧
      (∀ x, ‖V x‖ ≤ 1) ∧
      (∀ x, V (-x) = -V x) ∧
      (∀ x, 0 ≤ fderiv ℝ I x (V x)) ∧
      (∀ x, |I x - c| ≤ δ₁ / 2 → x ∉ thickening d₀ K → μ / 2 ≤ fderiv ℝ I x (V x)) := by
  obtain ⟨V₀, hV₀_lip, hV₀_bdd, hV₀_nonneg, hV₀_steep⟩ :=
    exists_locallyLipschitz_bounded_pseudogradient hI hδ₁ hμ hgrad
  let V : X → X := fun x ↦ (2⁻¹ : ℝ) • (V₀ x - V₀ (-x))
  have hV_deriv (x : X) :
      fderiv ℝ I x (V x) = (2⁻¹ : ℝ) * (fderiv ℝ I x (V₀ x) + fderiv ℝ I (-x) (V₀ (-x))) := by
    have hneg : fderiv ℝ I x (-V₀ (-x)) = fderiv ℝ I (-x) (V₀ (-x)) := by
      simpa using (fderiv_even_neg_apply (hI.differentiable one_ne_zero) hI_even x (-V₀ (-x))).symm
    dsimp only [V]
    rw [map_smul, sub_eq_add_neg, map_add, hneg, smul_eq_mul]
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨r₁, hr₁_pos, L₁, hL₁⟩ := hV₀_lip x
    obtain ⟨r₂, hr₂_pos, L₂, hL₂⟩ := hV₀_lip (-x)
    let r₀ : ℝ := min r₁ r₂
    let L : ℝ≥0 := (2⁻¹ : ℝ≥0) * (L₁ + L₂)
    refine ⟨r₀, lt_min hr₁_pos hr₂_pos, L, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
    have hy₁ : y ∈ ball x r₁ := ball_subset_ball (min_le_left _ _) hy
    have hz₁ : z ∈ ball x r₁ := ball_subset_ball (min_le_left _ _) hz
    have hy₂ : -y ∈ ball (-x) r₂ := by
      simpa only [mem_ball, dist_neg_neg] using ball_subset_ball (min_le_right _ _) hy
    have hz₂ : -z ∈ ball (-x) r₂ := by
      simpa only [mem_ball, dist_neg_neg] using ball_subset_ball (min_le_right _ _) hz
    have hsub : V y - V z = (2⁻¹ : ℝ) • ((V₀ y - V₀ z) - (V₀ (-y) - V₀ (-z))) := by
      dsimp only [V]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
    have h1 : ‖V₀ y - V₀ z‖ ≤ (L₁ : ℝ) * dist y z := by
      simpa only [dist_eq_norm] using hL₁.dist_le_mul y hy₁ z hz₁
    have h2 : ‖V₀ (-y) - V₀ (-z)‖ ≤ (L₂ : ℝ) * dist y z :=
      calc ‖V₀ (-y) - V₀ (-z)‖ = dist (V₀ (-y)) (V₀ (-z)) := (dist_eq_norm _ _).symm
        _ ≤ (L₂ : ℝ) * dist (-y) (-z) := hL₂.dist_le_mul (-y) hy₂ (-z) hz₂
        _ = (L₂ : ℝ) * dist y z := by rw [dist_neg_neg]
    have htri := (norm_sub_le (V₀ y - V₀ z) (V₀ (-y) - V₀ (-z))).trans (add_le_add h1 h2)
    have hL_coe : (L : ℝ) = (2⁻¹ : ℝ) * ((L₁ : ℝ) + (L₂ : ℝ)) := by norm_num [L]
    rw [hL_coe]; nlinarith
  · intro x
    dsimp only [V]
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
    linarith [norm_sub_le (V₀ x) (V₀ (-x)), hV₀_bdd x, hV₀_bdd (-x)]
  · intro x; dsimp only [V]; simp only [neg_neg, ← smul_neg, neg_sub]
  · intro x; rw [hV_deriv x]; linarith [hV₀_nonneg x, hV₀_nonneg (-x)]
  · intro x hx_band hx_out
    have hnx_band : |I (-x) - c| ≤ δ₁ / 2 := by rw [hI_even x]; exact hx_band
    have hnx_out : -x ∉ thickening d₀ K := fun hmem ↦ by
      have : x ∈ thickening d₀ K := by simpa using hK_symm.thickening d₀ (-x) hmem
      exact hx_out this
    rw [hV_deriv x]; linarith [hV₀_steep x hx_band hx_out, hV₀_steep (-x) hnx_band hnx_out]

end OddPseudogradient

/-! ### Global odd homeomorphism flow and quantitative energy crossing -/

section OddFlow

/-- The global homeomorphism `X ≃ₜ X` at time `t : ℝ` induced by a locally Lipschitz, uniformly
bounded vector field `v : X → X` on a real Banach space `X`. -/
noncomputable def oddBoundedFlowHomeomorph {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (v : X → X)
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M) (t : ℝ) : X ≃ₜ X where
  toFun x := ODE.boundedLipschitzFlow v hv_lip hv_bdd x t
  invFun x := ODE.boundedLipschitzFlow v hv_lip hv_bdd x (-t)
  left_inv x := by
    dsimp only
    rw [← ODE.boundedLipschitzFlow_add, add_neg_cancel, ODE.boundedLipschitzFlow_zero]
  right_inv x := by
    dsimp only
    rw [← ODE.boundedLipschitzFlow_add, neg_add_cancel, ODE.boundedLipschitzFlow_zero]
  continuous_toFun :=
    (ODE.continuous_boundedLipschitzFlow v hv_lip hv_bdd).comp
      (continuous_id.prodMk continuous_const)
  continuous_invFun :=
    (ODE.continuous_boundedLipschitzFlow v hv_lip hv_bdd).comp
      (continuous_id.prodMk continuous_const)

/-- Definitional equality for `PaperLib.CalculusOfVariations.oddBoundedFlowHomeomorph`. -/
theorem oddBoundedFlowHomeomorph_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (v : X → X)
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M) (t : ℝ) :
    (oddBoundedFlowHomeomorph v hv_lip hv_bdd t : X → X) =
      fun x ↦ ODE.boundedLipschitzFlow v hv_lip hv_bdd x t := by rfl

/-- Pointwise evaluation of `PaperLib.CalculusOfVariations.oddBoundedFlowHomeomorph`. -/
@[simp, grind =] theorem oddBoundedFlowHomeomorph_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (v : X → X)
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M) (t : ℝ) (x : X) :
    oddBoundedFlowHomeomorph v hv_lip hv_bdd t x =
      ODE.boundedLipschitzFlow v hv_lip hv_bdd x t := by
  rfl

/-- Pointwise evaluation of the inverse of
`PaperLib.CalculusOfVariations.oddBoundedFlowHomeomorph`. -/
@[simp, grind =] theorem oddBoundedFlowHomeomorph_symm_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (v : X → X)
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M) (t : ℝ) (x : X) :
    (oddBoundedFlowHomeomorph v hv_lip hv_bdd t).symm x =
      ODE.boundedLipschitzFlow v hv_lip hv_bdd x (-t) := by rfl

/-- When the generating vector field `v` is odd,
`PaperLib.CalculusOfVariations.oddBoundedFlowHomeomorph` commutes with negation. -/
theorem oddBoundedFlowHomeomorph_neg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (v : X → X)
    (hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (ball x r))
    (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M) (hv_odd : ∀ x, v (-x) = -v x) (t : ℝ) (x : X) :
    oddBoundedFlowHomeomorph v hv_lip hv_bdd t (-x) =
      -oddBoundedFlowHomeomorph v hv_lip hv_bdd t x := by
  let γ : ℝ → X := fun s ↦ -ODE.boundedLipschitzFlow v hv_lip hv_bdd (-x) s
  have hγ : ∀ s : ℝ, HasDerivAt γ (v (γ s)) s := fun s ↦ by
    have hd := (ODE.hasDerivAt_boundedLipschitzFlow v hv_lip hv_bdd (-x) s).neg
    have hveq : -v (ODE.boundedLipschitzFlow v hv_lip hv_bdd (-x) s) = v (γ s) := by
      dsimp only [γ]; rw [hv_odd]
    rwa [hveq] at hd
  have heq := ODE.eq_boundedLipschitzFlow v hv_lip hv_bdd hγ
  have h0 : γ 0 = x := by simp [γ]
  have ht := congrFun heq t
  rw [h0] at ht
  dsimp only [γ] at ht
  rw [oddBoundedFlowHomeomorph_apply, oddBoundedFlowHomeomorph_apply, ← ht, neg_neg]

private theorem exists_descent_flow_crossing {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {I : X → ℝ} (hI : ContDiff ℝ 1 I)
    (hI_even : ∀ x, I (-x) = I x) {K : Set X} (hK_symm : IsSymmetric K)
    {c d₀ δ₁ μ : ℝ} (hd₀ : 0 < d₀) (hδ₁ : 0 < δ₁) (hμ : 0 < μ)
    (hgrad : ∀ x : X, x ∉ thickening d₀ K → |I x - c| ≤ δ₁ → μ ≤ ‖fderiv ℝ I x‖) :
    ∃ (η : X ≃ₜ X) (ε : ℝ), 0 < ε ∧
      (∀ x, η (-x) = -η x) ∧
      (∀ x, ‖η x - x‖ ≤ d₀ / 2) ∧
      (∀ x, I (η x) ≤ I x) ∧
      (∀ x, η x ∉ thickening (2 * d₀) K → I x ≤ c + ε → I (η x) ≤ c - ε) := by
  obtain ⟨V, hV_lip, hV_bdd, hV_odd, hV_nonneg, hV_steep⟩ :=
    exists_locallyLipschitz_bounded_odd_pseudogradient hI hI_even hK_symm hδ₁ hμ hgrad
  let v : X → X := fun x ↦ -V x
  have hv_lip : ∀ x, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (ball x r) := fun x ↦ by
    obtain ⟨r, hr, L, hL⟩ := hV_lip x
    exact ⟨r, hr, L, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
      simpa only [v, dist_neg_neg] using hL.dist_le_mul a ha b hb⟩
  have hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M :=
    ⟨1, zero_le_one, fun x ↦ by simpa only [v, norm_neg] using hV_bdd x⟩
  have hv_odd : ∀ x, v (-x) = -v x := fun x ↦ by simp only [v, hV_odd x, neg_neg]
  let T : ℝ := d₀ / 2
  have hT_pos : 0 < T := half_pos hd₀
  let ε : ℝ := min (δ₁ / 2) (μ * d₀ / 8)
  have hε_pos : 0 < ε := lt_min (half_pos hδ₁) (by positivity)
  have hε_δ₁ : ε ≤ δ₁ / 2 := min_le_left _ _
  have hε_μd : ε ≤ μ * d₀ / 8 := min_le_right _ _
  let η : X ≃ₜ X := oddBoundedFlowHomeomorph v hv_lip hv_bdd T
  have hI_diff : Differentiable ℝ I := hI.differentiable one_ne_zero
  have hIv_nonpos (y : X) : fderiv ℝ I y (v y) ≤ 0 := by
    dsimp only [v]; rw [map_neg]; linarith [hV_nonneg y]
  refine ⟨η, ε, hε_pos, oddBoundedFlowHomeomorph_neg v hv_lip hv_bdd hv_odd T, fun x ↦ ?_,
    fun x ↦ ?_, fun x hx_out hx_le ↦ ?_⟩
  · have hnorm := ODE.norm_boundedLipschitzFlow_sub_le v hv_lip hv_bdd
      (fun y ↦ by simpa only [v, norm_neg] using hV_bdd y) x 0 T
    rw [ODE.boundedLipschitzFlow_zero, sub_zero, abs_of_pos hT_pos, one_mul] at hnorm
    simpa only [η, oddBoundedFlowHomeomorph_apply] using hnorm
  · simpa only [η, oddBoundedFlowHomeomorph_apply, ODE.boundedLipschitzFlow_zero] using
      ODE.boundedLipschitzFlow_le_of_deriv_nonpos v hv_lip hv_bdd hI_diff hIv_nonpos x hT_pos.le
  · by_contra! hgt
    let φ : ℝ → X := fun t ↦ ODE.boundedLipschitzFlow v hv_lip hv_bdd x t
    let g : ℝ → ℝ := fun t ↦ I (φ t)
    have hg_deriv (t : ℝ) : HasDerivAt g (-(fderiv ℝ I (φ t) (V (φ t)))) t := by
      have hc := (hI_diff (φ t)).hasFDerivAt.comp_hasDerivAt t
        (ODE.hasDerivAt_boundedLipschitzFlow v hv_lip hv_bdd x t)
      simpa only [g, Function.comp_def, v, map_neg] using hc
    have hφ_out (t : ℝ) (ht : t ∈ Icc 0 T) : φ t ∉ thickening d₀ K := by
      intro hmem
      obtain ⟨z, hzK, hdist_z⟩ := mem_thickening_iff.mp hmem
      have hdist_T : dist (φ T) (φ t) ≤ T := by
        have h1 := ODE.norm_boundedLipschitzFlow_sub_le v hv_lip hv_bdd
          (fun y ↦ by simpa only [v, norm_neg] using hV_bdd y) x t T
        rw [one_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h1
        rw [dist_eq_norm]; exact h1.trans (by linarith [ht.1])
      have hdist_tri : dist (η x) z < 2 * d₀ := by
        change dist (φ T) z < 2 * d₀
        calc dist (φ T) z ≤ dist (φ T) (φ t) + dist (φ t) z := dist_triangle _ _ _
          _ < T + d₀ := add_lt_add_of_le_of_lt hdist_T hdist_z
          _ < 2 * d₀ := by dsimp only [T]; linarith
      exact hx_out (mem_thickening_iff.mpr ⟨z, hzK, hdist_tri⟩)
    have hg_steep (t : ℝ) (ht : t ∈ Icc 0 T) : -(fderiv ℝ I (φ t) (V (φ t))) ≤ -(μ / 2) := by
      have hmono₁ := ODE.boundedLipschitzFlow_le_of_deriv_nonpos v hv_lip hv_bdd hI_diff hIv_nonpos
        x ht.1
      have hmono₂ := ODE.boundedLipschitzFlow_le_of_deriv_nonpos v hv_lip hv_bdd hI_diff hIv_nonpos
        x ht.2
      rw [ODE.boundedLipschitzFlow_zero] at hmono₁
      have hgt' : c - ε < g t := hgt.trans_le hmono₂
      have hle' : g t ≤ c + ε := hmono₁.trans hx_le
      have hband : |I (φ t) - c| ≤ δ₁ / 2 :=
        abs_le.mpr ⟨by linarith [hgt', hε_δ₁], by linarith [hle', hε_δ₁]⟩
      linarith [hV_steep (φ t) hband (hφ_out t ht)]
    obtain ⟨τ, hτ, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun t ↦ -(fderiv ℝ I (φ t) (V (φ t)))) hT_pos
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
    have hstep := hg_steep τ (Ioo_subset_Icc_self hτ)
    have hg0 : g 0 = I x := by simp only [g, φ, ODE.boundedLipschitzFlow_zero]
    have hgT : g T = I (η x) := rfl
    rw [sub_zero, eq_div_iff hT_pos.ne'] at hslope
    have hmul : -(fderiv ℝ I (φ τ) (V (φ τ))) * T ≤ -(μ / 2) * T :=
      mul_le_mul_of_nonneg_right hstep hT_pos.le
    dsimp only [T] at hslope hmul
    linarith

end OddFlow

/-! ### Minimax family, intersection theorem, and multiplicity theorems -/

section BBFMinimax

/-- The set of odd homeomorphisms `h : X ≃ₜ X` with uniformly bounded displacement
`∃ M, ∀ x, ‖h x - x‖ ≤ M` that do not increase the functional `I` (`∀ x, I (h x) ≤ I x`). -/
def descentOddHomeo {X : Type*} [NormedAddCommGroup X] (I : X → ℝ) :
    Set (X ≃ₜ X) :=
  {h | (∀ x, h (-x) = -h x) ∧ (∃ M : ℝ, ∀ x, ‖h x - x‖ ≤ M) ∧ ∀ x, I (h x) ≤ I x}

/-- Definitional equality for `PaperLib.CalculusOfVariations.descentOddHomeo`. -/
theorem descentOddHomeo_def {X : Type*} [NormedAddCommGroup X] (I : X → ℝ) :
    descentOddHomeo I =
      {h : X ≃ₜ X |
        (∀ x, h (-x) = -h x) ∧ (∃ M : ℝ, ∀ x, ‖h x - x‖ ≤ M) ∧ ∀ x, I (h x) ≤ I x} := by rfl

/-- Membership characterization for `PaperLib.CalculusOfVariations.descentOddHomeo`. -/
@[grind =] theorem mem_descentOddHomeo_iff {X : Type*} [NormedAddCommGroup X]
    {I : X → ℝ} {h : X ≃ₜ X} :
    h ∈ descentOddHomeo I ↔
      (∀ x, h (-x) = -h x) ∧ (∃ M : ℝ, ∀ x, ‖h x - x‖ ≤ M) ∧ ∀ x, I (h x) ≤ I x := by rfl

private theorem refl_mem_descentOddHomeo {X : Type*} [NormedAddCommGroup X]
    (I : X → ℝ) : Homeomorph.refl X ∈ descentOddHomeo I :=
  ⟨fun _ ↦ rfl, ⟨0, fun _ ↦ by simp⟩, fun _ ↦ le_rfl⟩

private theorem trans_mem_descentOddHomeo {X : Type*} [NormedAddCommGroup X]
    {I : X → ℝ} {h₁ h₂ : X ≃ₜ X} (hh₁ : h₁ ∈ descentOddHomeo I) (hh₂ : h₂ ∈ descentOddHomeo I) :
    h₁.trans h₂ ∈ descentOddHomeo I := by
  rcases mem_descentOddHomeo_iff.mp hh₁ with ⟨h₁_odd, ⟨M₁, hM₁⟩, h₁_desc⟩
  rcases mem_descentOddHomeo_iff.mp hh₂ with ⟨h₂_odd, ⟨M₂, hM₂⟩, h₂_desc⟩
  refine mem_descentOddHomeo_iff.mpr ⟨fun x ↦ ?_, ⟨M₁ + M₂, fun x ↦ ?_⟩, fun x ↦ ?_⟩
  · simp only [Homeomorph.trans_apply, h₁_odd x, h₂_odd (h₁ x)]
  · simp only [Homeomorph.trans_apply]
    have hsub : h₂ (h₁ x) - x = (h₂ (h₁ x) - h₁ x) + (h₁ x - x) := by abel
    rw [hsub]
    exact (norm_add_le _ _).trans (by linarith [hM₂ (h₁ x), hM₁ x])
  · exact (h₂_desc (h₁ x)).trans (h₁_desc x)

/-- The Bartolo--Benci--Fortunato admissible minimax family at level index `j`: sets of the form
`(h '' (W : Set X)) \ Y` where `h ∈ PaperLib.CalculusOfVariations.descentOddHomeo I` and `Y ⊆ X`
is open, symmetric, avoids `0` in its closure, and has
`krasnoselskiiGenus (closure Y) ≤ Module.finrank ℝ W - j`. -/
def IsBBFAdmissible {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (I : X → ℝ) (W : Submodule ℝ X) (j : ℕ) (A : Set X) : Prop :=
  ∃ (h : X ≃ₜ X) (Y : Set X),
    h ∈ descentOddHomeo I ∧ IsOpen Y ∧ IsSymmetric Y ∧ (0 : X) ∉ closure Y ∧
      krasnoselskiiGenus (closure Y) ≤ ((Module.finrank ℝ W - j : ℕ) : ℕ∞) ∧
      A = (h '' (W : Set X)) \ Y

/-- Definitional equality for `PaperLib.CalculusOfVariations.IsBBFAdmissible`. -/
theorem isBBFAdmissible_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (I : X → ℝ) (W : Submodule ℝ X) (j : ℕ) (A : Set X) :
    IsBBFAdmissible I W j A =
      (∃ (h : X ≃ₜ X) (Y : Set X),
        h ∈ descentOddHomeo I ∧ IsOpen Y ∧ IsSymmetric Y ∧ (0 : X) ∉ closure Y ∧
          krasnoselskiiGenus (closure Y) ≤ ((Module.finrank ℝ W - j : ℕ) : ℕ∞) ∧
          A = (h '' (W : Set X)) \ Y) := by rfl

/-- Characterization of `PaperLib.CalculusOfVariations.IsBBFAdmissible`. -/
@[grind =] theorem isBBFAdmissible_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {I : X → ℝ} {W : Submodule ℝ X} {j : ℕ} {A : Set X} :
    IsBBFAdmissible I W j A ↔
      ∃ (h : X ≃ₜ X) (Y : Set X),
        h ∈ descentOddHomeo I ∧ IsOpen Y ∧ IsSymmetric Y ∧ (0 : X) ∉ closure Y ∧
          krasnoselskiiGenus (closure Y) ≤ ((Module.finrank ℝ W - j : ℕ) : ℕ∞) ∧
          A = (h '' (W : Set X)) \ Y := by rfl

private theorem isBBFAdmissible_mono {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {I : X → ℝ} {W : Submodule ℝ X} {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) {A : Set X}
    (hA : IsBBFAdmissible I W j₂ A) : IsBBFAdmissible I W j₁ A := by
  obtain ⟨h, Y, hh, hY_open, hY_symm, h0Y, hY_gen, rfl⟩ := isBBFAdmissible_iff.mp hA
  refine isBBFAdmissible_iff.mpr ⟨h, Y, hh, hY_open, hY_symm, h0Y, ?_, rfl⟩
  exact hY_gen.trans (Nat.cast_le.mpr (Nat.sub_le_sub_left hj (Module.finrank ℝ W)))

private theorem coe_isBBFAdmissible {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (I : X → ℝ) (W : Submodule ℝ X) (j : ℕ) : IsBBFAdmissible I W j (W : Set X) :=
  isBBFAdmissible_iff.mpr ⟨Homeomorph.refl X, ∅, refl_mem_descentOddHomeo I, isOpen_empty,
    isSymmetric_empty, by simp, by simp, by simp⟩

/-- The `j`-th Bartolo--Benci--Fortunato minimax value `c_j = inf_{A ∈ Γ_j} sup_{x ∈ A} I(x)`. -/
noncomputable def bbfMinimaxLevel {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (I : X → ℝ) (W : Submodule ℝ X) (j : ℕ) : ℝ :=
  sInf {t : ℝ | ∃ A : Set X, IsBBFAdmissible I W j A ∧ t = sSup (I '' A)}

/-- Definitional equality for `PaperLib.CalculusOfVariations.bbfMinimaxLevel`. -/
theorem bbfMinimaxLevel_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (I : X → ℝ) (W : Submodule ℝ X) (j : ℕ) :
    bbfMinimaxLevel I W j =
      sInf {t : ℝ | ∃ A : Set X, IsBBFAdmissible I W j A ∧ t = sSup (I '' A)} := by rfl

private theorem exists_mem_inter_sphere_of_isBBFAdmissible {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {X₁ X₂ : Submodule ℝ X} [FiniteDimensional ℝ X₁] (hcompl : IsCompl X₁ X₂)
    (hX₂_closed : IsClosed (X₂ : Set X)) {W : Submodule ℝ X} [FiniteDimensional ℝ W]
    {I : X → ℝ} {ρ : ℝ} (hρ_pos : 0 < ρ) {j : ℕ} (hj_gt : Module.finrank ℝ X₁ < j)
    (hj_le : j ≤ Module.finrank ℝ W) {A : Set X} (hA : IsBBFAdmissible I W j A) :
    ∃ y ∈ A, y ∈ X₂ ∧ ‖y‖ = ρ := by
  obtain ⟨h, Y, hh, hY_open, hY_symm, _, hY_gen, rfl⟩ := isBBFAdmissible_iff.mp hA
  rcases mem_descentOddHomeo_iff.mp hh with ⟨h_odd, ⟨M, hM⟩, _⟩
  let U : Set W := {w : W | ‖h (w : X)‖ < ρ}
  have hU_open : IsOpen U :=
    isOpen_lt (h.continuous.comp continuous_subtypeVal).norm continuous_const
  have hU_symm : IsSymmetric U := by
    rw [isSymmetric_iff]
    intro w hw
    change ‖h (-w : X)‖ < ρ
    rw [h_odd (w : X), norm_neg]
    exact hw
  have h0_h : h 0 = 0 := by
    have heq : h 0 = -h 0 := by simpa only [neg_zero] using h_odd 0
    exact (smul_eq_zero.mp (calc (2 : ℝ) • h 0 = h 0 + h 0 := two_smul ℝ (h 0)
      _ = -h 0 + h 0 := by nth_rw 1 [heq]
      _ = 0 := neg_add_cancel (h 0))).resolve_left two_ne_zero
  have h0U : (0 : W) ∈ U := by
    change ‖h (0 : X)‖ < ρ; rw [h0_h, norm_zero]; exact hρ_pos
  have hU_bdd : Bornology.IsBounded U := by
    refine (isBounded_ball (x := (0 : W)) (r := M + ρ)).subset fun w hw ↦ ?_
    rw [mem_ball_zero_iff]
    calc ‖(w : X)‖ = ‖(w : X) - h (w : X) + h (w : X)‖ := by abel_nf
      _ ≤ ‖(w : X) - h (w : X)‖ + ‖h (w : X)‖ := norm_add_le _ _
      _ = ‖h (w : X) - (w : X)‖ + ‖h (w : X)‖ := by rw [norm_sub_rev]
      _ < M + ρ := add_lt_add_of_le_of_lt (hM (w : X)) hw
  have hfr_norm : ∀ w ∈ frontier U, ‖h (w : X)‖ = ρ := by
    intro w hw
    have hw_notU : w ∉ U := by simpa only [hU_open.interior_eq] using hw.2
    have hge : ρ ≤ ‖h (w : X)‖ := by by_contra hlt; exact hw_notU (not_le.mp hlt)
    have hle : ‖h (w : X)‖ ≤ ρ := by
      have hsub : U ⊆ {v : W | ‖h (v : X)‖ ≤ ρ} := fun v (hv : ‖h (v : X)‖ < ρ) ↦ hv.le
      have hcl : IsClosed {v : W | ‖h (v : X)‖ ≤ ρ} :=
        isClosed_le (h.continuous.comp continuous_subtypeVal).norm continuous_const
      exact hcl.closure_subset_iff.mpr hsub hw.1
    exact le_antisymm hle hge
  let F : Set X := (Subtype.val : W → X) '' frontier U
  have : ProperSpace W := FiniteDimensional.proper ℝ W
  have hfr_comp : IsCompact (frontier U) :=
    hU_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hhF_comp : IsCompact (h '' F) := (hfr_comp.image continuous_subtypeVal).image h.continuous
  have hhF_symm : IsSymmetric (h '' F) :=
    isSymmetric_image_odd (isSymmetric_image_odd (f := (Subtype.val : W → X))
      hU_symm.frontier fun _ ↦ rfl) h_odd
  have hgen_F : (Module.finrank ℝ W : ℕ∞) ≤ krasnoselskiiGenus (h '' F) :=
    calc (Module.finrank ℝ W : ℕ∞) ≤ krasnoselskiiGenus (frontier U) :=
        finrank_le_krasnoselskiiGenus_frontier hU_open hU_bdd hU_symm h0U
      _ ≤ krasnoselskiiGenus F :=
        krasnoselskiiGenus_le_image continuous_subtypeVal.continuousOn fun _ _ ↦ rfl
      _ ≤ krasnoselskiiGenus (h '' F) :=
        krasnoselskiiGenus_le_image h.continuous.continuousOn fun x _ ↦ h_odd x
  have hgen_split : krasnoselskiiGenus (h '' F) ≤
      krasnoselskiiGenus ((h '' F) \ Y) + krasnoselskiiGenus (closure Y) := by
    have hsub : h '' F ⊆ ((h '' F) \ Y) ∪ closure Y := fun y hy ↦
      (em (y ∈ Y)).elim (fun hY ↦ Or.inr (subset_closure hY)) fun hY ↦ Or.inl ⟨hy, hY⟩
    exact (krasnoselskiiGenus_mono hsub).trans
      (krasnoselskiiGenus_union_le (hhF_comp.isClosed.sdiff hY_open) isClosed_closure
        (hhF_symm.sdiff hY_symm) hY_symm.closure)
  have hgen_diff : (j : ℕ∞) ≤ krasnoselskiiGenus ((h '' F) \ Y) := by
    by_contra hlt
    have hlt' := not_le.mp hlt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hlt'.trans (ENat.natCast_lt_top j)).ne
    rw [← hk, Nat.cast_lt] at hlt'
    have hsum_le : (Module.finrank ℝ W : ℕ∞) ≤
        ((k + (Module.finrank ℝ W - j) : ℕ) : ℕ∞) :=
      calc (Module.finrank ℝ W : ℕ∞) ≤ krasnoselskiiGenus (h '' F) := hgen_F
        _ ≤ krasnoselskiiGenus ((h '' F) \ Y) + krasnoselskiiGenus (closure Y) := hgen_split
        _ ≤ (k : ℕ∞) + ((Module.finrank ℝ W - j : ℕ) : ℕ∞) := by
            rw [hk]; exact add_le_add_right hY_gen _
        _ = ((k + (Module.finrank ℝ W - j) : ℕ) : ℕ∞) := (Nat.cast_add _ _).symm
    have hnat : Module.finrank ℝ W ≤ k + (Module.finrank ℝ W - j) := Nat.cast_le.mp hsum_le
    omega
  obtain ⟨y, ⟨⟨_, ⟨w, hw, rfl⟩, rfl⟩, hyY⟩, hyX₂⟩ :=
    exists_mem_of_finrank_lt_krasnoselskiiGenus hcompl hX₂_closed
      ((Nat.cast_lt.mpr hj_gt).trans_le hgen_diff)
  exact ⟨h (w : X), ⟨⟨(w : X), w.property, rfl⟩, hyY⟩, hyX₂, hfr_norm w hw⟩

private theorem sSup_le_gamma_of_isBBFAdmissible {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {I : X → ℝ} {W : Submodule ℝ X} {γ : ℝ} (hγ_pos : 0 < γ)
    (hI₂ : ∀ u ∈ W, I u ≤ γ) {j : ℕ} {A : Set X} (hA : IsBBFAdmissible I W j A) :
    BddAbove (I '' A) ∧ sSup (I '' A) ≤ γ := by
  obtain ⟨h, Y, hh, _, _, _, _, rfl⟩ := isBBFAdmissible_iff.mp hA
  have hh_desc := (mem_descentOddHomeo_iff.mp hh).2.2
  have hupper : ∀ t ∈ I '' ((h '' (W : Set X)) \ Y), t ≤ γ := by
    rintro _ ⟨_, ⟨⟨w, hwW, rfl⟩, _⟩, rfl⟩
    exact (hh_desc w).trans (hI₂ w hwW)
  refine ⟨⟨γ, hupper⟩, ?_⟩
  rcases ((h '' (W : Set X)) \ Y).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, image_empty, Real.sSup_empty]; exact hγ_pos.le
  · exact csSup_le (hne.image I) hupper

private theorem bbfMinimaxLevel_bounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {X₁ X₂ : Submodule ℝ X} [FiniteDimensional ℝ X₁] (hcompl : IsCompl X₁ X₂)
    (hX₂_closed : IsClosed (X₂ : Set X)) {W : Submodule ℝ X} [FiniteDimensional ℝ W]
    {I : X → ℝ} {β ρ γ : ℝ} (hρ_pos : 0 < ρ) (hI₁ : ∀ u ∈ X₂, ‖u‖ = ρ → β ≤ I u)
    (hγ_pos : 0 < γ) (hI₂ : ∀ u ∈ W, I u ≤ γ) {j : ℕ} (hj_gt : Module.finrank ℝ X₁ < j)
    (hj_le : j ≤ Module.finrank ℝ W) :
    BddBelow {t : ℝ | ∃ A : Set X, IsBBFAdmissible I W j A ∧ t = sSup (I '' A)} ∧
      β ≤ bbfMinimaxLevel I W j ∧ bbfMinimaxLevel I W j ≤ γ := by
  have hle : ∀ t ∈ {t : ℝ | ∃ A : Set X, IsBBFAdmissible I W j A ∧ t = sSup (I '' A)},
      β ≤ t := by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨y, hyA, hyX₂, hynorm⟩ :=
      exists_mem_inter_sphere_of_isBBFAdmissible hcompl hX₂_closed hρ_pos hj_gt hj_le hA
    exact (hI₁ y hyX₂ hynorm).trans
      (le_csSup (sSup_le_gamma_of_isBBFAdmissible hγ_pos hI₂ hA).1 (mem_image_of_mem I hyA))
  let A₀ : Set X := (W : Set X)
  have hA₀ : IsBBFAdmissible I W j A₀ := coe_isBBFAdmissible I W j
  have hne : {t : ℝ | ∃ A : Set X, IsBBFAdmissible I W j A ∧ t = sSup (I '' A)}.Nonempty :=
    ⟨sSup (I '' A₀), A₀, hA₀, rfl⟩
  refine ⟨⟨β, hle⟩, le_csInf hne hle, ?_⟩
  exact (csInf_le ⟨β, hle⟩ ⟨A₀, hA₀, rfl⟩).trans
    (sSup_le_gamma_of_isBBFAdmissible hγ_pos hI₂ hA₀).2

private theorem bbfMinimaxLevel_mono {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {X₁ X₂ : Submodule ℝ X} [FiniteDimensional ℝ X₁] (hcompl : IsCompl X₁ X₂)
    (hX₂_closed : IsClosed (X₂ : Set X)) {W : Submodule ℝ X} [FiniteDimensional ℝ W]
    {I : X → ℝ} {β ρ γ : ℝ} (hρ_pos : 0 < ρ) (hI₁ : ∀ u ∈ X₂, ‖u‖ = ρ → β ≤ I u)
    (hγ_pos : 0 < γ) (hI₂ : ∀ u ∈ W, I u ≤ γ) {j₁ j₂ : ℕ}
    (hj₁ : Module.finrank ℝ X₁ < j₁) (hjj : j₁ ≤ j₂) (hj₂ : j₂ ≤ Module.finrank ℝ W) :
    bbfMinimaxLevel I W j₁ ≤ bbfMinimaxLevel I W j₂ := by
  obtain ⟨hbdd, _, _⟩ :=
    bbfMinimaxLevel_bounds hcompl hX₂_closed hρ_pos hI₁ hγ_pos hI₂ hj₁ (hjj.trans hj₂)
  have hA₂ : IsBBFAdmissible I W j₂ (W : Set X) := coe_isBBFAdmissible I W j₂
  refine csInf_le_csInf hbdd ⟨sSup (I '' (W : Set X)), (W : Set X), hA₂, rfl⟩ ?_
  rintro t ⟨A, hA, rfl⟩
  exact ⟨A, isBBFAdmissible_mono hjj hA, rfl⟩

private theorem not_bbfMinimaxLevel_eq_of_genus {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X]
    {X₁ X₂ : Submodule ℝ X} [FiniteDimensional ℝ X₁] (hcompl : IsCompl X₁ X₂)
    (hX₂_closed : IsClosed (X₂ : Set X)) {W : Submodule ℝ X} [FiniteDimensional ℝ W]
    {I : X → ℝ} (hI : ContDiff ℝ 1 I) (hI_even : ∀ u, I (-u) = I u) (hI_zero : I 0 = 0)
    {β ρ γ : ℝ} (hβ_pos : 0 < β) (hρ_pos : 0 < ρ) (hI₁ : ∀ u ∈ X₂, ‖u‖ = ρ → β ≤ I u)
    (hγ_pos : 0 < γ) (hI₂ : ∀ u ∈ W, I u ≤ γ) {c : ℝ} (hc_ge : β ≤ c) (hps : IsPalaisSmaleAt I c)
    {r j : ℕ} (hr : krasnoselskiiGenus {u : X | I u = c ∧ fderiv ℝ I u = 0} = (r : ℕ∞))
    (hj_gt : Module.finrank ℝ X₁ < j) (hjr_le : j + r ≤ Module.finrank ℝ W) :
    ¬ (bbfMinimaxLevel I W j = c ∧ bbfMinimaxLevel I W (j + r) = c) := by
  rintro ⟨hcj, hcjr⟩
  let Kc : Set X := {u : X | I u = c ∧ fderiv ℝ I u = 0}
  have hc_pos : 0 < c := hβ_pos.trans_le hc_ge
  have hKc_comp : IsCompact Kc := isCompact_criticalSet_of_isPalaisSmaleAt hI hps
  have hKc_symm : IsSymmetric Kc := isSymmetric_criticalSet hI hI_even c
  have h0_not_Kc : (0 : X) ∉ Kc := fun h ↦ hc_pos.ne (hI_zero.symm.trans h.1)
  obtain ⟨dN, hdN_pos, hN_open, hN_symm, h0_not_clN, hN_gen⟩ :=
    exists_isOpen_superset_krasnoselskiiGenus_eq hKc_comp hKc_symm h0_not_Kc
  let d₀ : ℝ := dN / 2
  have hd₀_pos : 0 < d₀ := half_pos hdN_pos
  have h2d₀ : 2 * d₀ = dN := by ring
  let N : Set X := thickening (2 * d₀) Kc
  have hN_eq : N = thickening dN Kc := by simp only [N, h2d₀]
  obtain ⟨δ₁, hδ₁_pos, μ, hμ_pos, hgrad⟩ :=
    exists_gradient_lower_bound_away_from_criticalSet hI hps hd₀_pos
  obtain ⟨η, ε, hε_pos, hη_odd, hη_disp, hη_desc, hη_cross⟩ :=
    exists_descent_flow_crossing hI hI_even hKc_symm hd₀_pos hδ₁_pos hμ_pos hgrad
  have hη_mem : η ∈ descentOddHomeo I :=
    mem_descentOddHomeo_iff.mpr ⟨hη_odd, ⟨d₀ / 2, hη_disp⟩, hη_desc⟩
  have hne_jr :
      {t : ℝ | ∃ A : Set X, IsBBFAdmissible I W (j + r) A ∧ t = sSup (I '' A)}.Nonempty :=
    ⟨sSup (I '' (W : Set X)), (W : Set X), coe_isBBFAdmissible I W (j + r), rfl⟩
  obtain ⟨_, ⟨A₀, hA₀, rfl⟩, hA₀_lt⟩ := exists_lt_of_csInf_lt hne_jr
    (by rw [← bbfMinimaxLevel_def, hcjr]; exact lt_add_of_pos_right c hε_pos)
  obtain ⟨h₀, Y₀, hh₀, hY₀_open, hY₀_symm, h0_not_clY₀, hY₀_gen, rfl⟩ :=
    isBBFAdmissible_iff.mp hA₀
  let h₁ : X ≃ₜ X := h₀.trans η
  let Y₁ : Set X := (η '' Y₀) ∪ N
  let A₁ : Set X := (h₁ '' (W : Set X)) \ Y₁
  have hY₁_open : IsOpen Y₁ := (η.isOpenMap Y₀ hY₀_open).union (hN_eq ▸ hN_open)
  have hY₁_symm : IsSymmetric Y₁ :=
    (isSymmetric_image_odd hY₀_symm hη_odd).union (hN_eq ▸ hN_symm)
  have hcl_img : closure (η '' Y₀) = η '' closure Y₀ := (η.image_closure Y₀).symm
  have h0_not_clY₁ : (0 : X) ∉ closure Y₁ := by
    rw [closure_union, hcl_img]
    rintro (⟨y, hy, hy0⟩ | h0N)
    · have hη0 : η 0 = 0 := by
        have heq : η 0 = -η 0 := by simpa only [neg_zero] using hη_odd 0
        exact (smul_eq_zero.mp (calc (2 : ℝ) • η 0 = η 0 + η 0 := two_smul ℝ (η 0)
          _ = -η 0 + η 0 := by nth_rw 1 [heq]
          _ = 0 := neg_add_cancel (η 0))).resolve_left two_ne_zero
      exact h0_not_clY₀ (η.injective (hy0.trans hη0.symm) ▸ hy)
    · exact (hN_eq ▸ h0_not_clN) h0N
  have hcl_img_gen : krasnoselskiiGenus (closure (η '' Y₀)) ≤
      ((Module.finrank ℝ W - (j + r) : ℕ) : ℕ∞) := by
    rw [hcl_img]
    have himg : η.symm '' (η '' closure Y₀) = closure Y₀ := by
      ext x; constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩; simpa [← hxy] using hy
      · exact fun hx ↦ ⟨η x, mem_image_of_mem η hx, η.symm_apply_apply x⟩
    have hsymm_odd : ∀ y, η.symm (-y) = -η.symm y := fun y ↦
      η.injective (by simp only [Homeomorph.apply_symm_apply, hη_odd])
    calc krasnoselskiiGenus (η '' closure Y₀)
      _ ≤ krasnoselskiiGenus (η.symm '' (η '' closure Y₀)) :=
        krasnoselskiiGenus_le_image η.symm.continuous.continuousOn fun x _ ↦ hsymm_odd x
      _ = krasnoselskiiGenus (closure Y₀) := by rw [himg]
      _ ≤ ((Module.finrank ℝ W - (j + r) : ℕ) : ℕ∞) := hY₀_gen
  have hY₁_gen : krasnoselskiiGenus (closure Y₁) ≤ ((Module.finrank ℝ W - j : ℕ) : ℕ∞) := by
    rw [closure_union]
    calc krasnoselskiiGenus (closure (η '' Y₀) ∪ closure N)
      _ ≤ krasnoselskiiGenus (closure (η '' Y₀)) + krasnoselskiiGenus (closure N) :=
        krasnoselskiiGenus_union_le isClosed_closure isClosed_closure
          (isSymmetric_image_odd hY₀_symm hη_odd).closure (hN_eq ▸ hN_symm).closure
      _ ≤ ((Module.finrank ℝ W - (j + r) : ℕ) : ℕ∞) + (r : ℕ∞) :=
        add_le_add hcl_img_gen (by rw [hN_eq, hN_gen, hr])
      _ = (((Module.finrank ℝ W - (j + r)) + r : ℕ) : ℕ∞) := (Nat.cast_add _ _).symm
      _ = ((Module.finrank ℝ W - j : ℕ) : ℕ∞) := by congr 1; omega
  have hA₁ : IsBBFAdmissible I W j A₁ := isBBFAdmissible_iff.mpr
    ⟨h₁, Y₁, trans_mem_descentOddHomeo hh₀ hη_mem, hY₁_open, hY₁_symm, h0_not_clY₁, hY₁_gen, rfl⟩
  have hA₀_bdd := (sSup_le_gamma_of_isBBFAdmissible hγ_pos hI₂ hA₀).1
  have hA₁_le : ∀ y ∈ A₁, I y ≤ c - ε := by
    rintro _ ⟨⟨w, hwW, rfl⟩, hyY₁⟩
    have hyY₁' : h₁ (w : X) ∉ Y₁ := hyY₁
    have hnw : h₀ w ∉ Y₀ := fun hmem ↦ hyY₁' (Or.inl ⟨h₀ w, hmem, rfl⟩)
    have hyn : η (h₀ w) ∉ N := fun hmem ↦ hyY₁' (Or.inr hmem)
    have hxw_mem : h₀ w ∈ (h₀ '' (W : Set X)) \ Y₀ := ⟨⟨w, hwW, rfl⟩, hnw⟩
    have hxw_le : I (h₀ w) ≤ c + ε :=
      (le_csSup hA₀_bdd (mem_image_of_mem I hxw_mem)).trans hA₀_lt.le
    exact hη_cross (h₀ w) hyn hxw_le
  obtain ⟨y₁, hy₁_mem, _, _⟩ :=
    exists_mem_inter_sphere_of_isBBFAdmissible hcompl hX₂_closed hρ_pos hj_gt
      (le_trans (Nat.le_add_right j r) hjr_le) hA₁
  have hsup₁_le : sSup (I '' A₁) ≤ c - ε :=
    csSup_le ⟨I y₁, mem_image_of_mem I hy₁_mem⟩ fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hA₁_le y hy
  have hbj_le : bbfMinimaxLevel I W j ≤ sSup (I '' A₁) :=
    csInf_le (bbfMinimaxLevel_bounds hcompl hX₂_closed hρ_pos hI₁ hγ_pos hI₂ hj_gt
      (le_trans (Nat.le_add_right j r) hjr_le)).1 ⟨A₁, hA₁, rfl⟩
  linarith

/-- **Bartolo--Benci--Fortunato Finite-Genus Symmetric Multiplicity Theorem.**
Let `X` be a real Banach space with splitting `X = X₁ ⊕ X₂` where `FiniteDimensional ℝ X₁` and
`IsClosed (X₂ : Set X)`, and let `I : X → ℝ` be an even $C^1$ functional with `I 0 = 0`. Suppose:
- `(I₁)` there exist `β > 0` and `ρ > 0` such that `β ≤ I u` for all `u ∈ X₂` with `‖u‖ = ρ`;
- `(I₂)` there exist a finite-dimensional subspace `W` and `γ > 0` such that `I u ≤ γ` for all
  `u ∈ W`;
- `Module.finrank ℝ X₁ < Module.finrank ℝ W`;
- `I` satisfies `TauCeti.IsPalaisSmaleAt I c` at every level `c ∈ Set.Icc β γ`.

Then `I` possesses `l = Module.finrank ℝ W - Module.finrank ℝ X₁` pairs of nontrivial critical
points `± u i` with `u i ≠ 0`, `fderiv ℝ I (u i) = 0`, `β ≤ I (u i) ≤ γ`, and
`u i ≠ u j ∧ u i ≠ -u j` for all `i ≠ j`. -/
theorem bartoloBenciFortunato_multiplicity
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {X₁ X₂ : Submodule ℝ X} [FiniteDimensional ℝ X₁] (hcompl : IsCompl X₁ X₂)
    (hX₂_closed : IsClosed (X₂ : Set X))
    {I : X → ℝ} (hI : ContDiff ℝ 1 I) (hI_even : ∀ u, I (-u) = I u) (hI_zero : I 0 = 0)
    {β ρ : ℝ} (hβ_pos : 0 < β) (hρ_pos : 0 < ρ) (hI₁ : ∀ u ∈ X₂, ‖u‖ = ρ → β ≤ I u)
    {W : Submodule ℝ X} [FiniteDimensional ℝ W] {γ : ℝ} (hγ_pos : 0 < γ)
    (hI₂ : ∀ u ∈ W, I u ≤ γ) (hdim : Module.finrank ℝ X₁ < Module.finrank ℝ W)
    (hps : ∀ c ∈ Set.Icc β γ, IsPalaisSmaleAt I c) :
    ∃ u : Fin (Module.finrank ℝ W - Module.finrank ℝ X₁) → X,
      (∀ i, u i ≠ 0) ∧
      (∀ i, fderiv ℝ I (u i) = 0) ∧
      (∀ i, β ≤ I (u i) ∧ I (u i) ≤ γ) ∧
      (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -u j) := by
  let k₁ : ℕ := Module.finrank ℝ X₁
  let m : ℕ := Module.finrank ℝ W
  let l : ℕ := m - k₁
  let c : ℕ → ℝ := bbfMinimaxLevel I W
  have hc_bounds (j : ℕ) (hj_gt : k₁ < j) (hj_le : j ≤ m) : β ≤ c j ∧ c j ≤ γ :=
    (bbfMinimaxLevel_bounds hcompl hX₂_closed hρ_pos hI₁ hγ_pos hI₂ hj_gt hj_le).2
  have hc_mono {j₁ j₂ : ℕ} (hj₁ : k₁ < j₁) (hjj : j₁ ≤ j₂) (hj₂ : j₂ ≤ m) : c j₁ ≤ c j₂ :=
    bbfMinimaxLevel_mono hcompl hX₂_closed hρ_pos hI₁ hγ_pos hI₂ hj₁ hjj hj₂
  have hc_genus_pos (j : ℕ) (hj_gt : k₁ < j) (hj_le : j ≤ m) :
      {u : X | I u = c j ∧ fderiv ℝ I u = 0}.Nonempty := by
    by_contra! hemp
    have hgen0 : krasnoselskiiGenus {u : X | I u = c j ∧ fderiv ℝ I u = 0} = ((0 : ℕ) : ℕ∞) := by
      rw [hemp, krasnoselskiiGenus_empty]; rfl
    exact not_bbfMinimaxLevel_eq_of_genus hcompl hX₂_closed hI hI_even hI_zero hβ_pos hρ_pos hI₁
      hγ_pos hI₂ (hc_bounds j hj_gt hj_le).1 (hps (c j) (hc_bounds j hj_gt hj_le)) hgen0
      hj_gt (by omega) ⟨rfl, rfl⟩
  by_cases hstrict : ∀ i₁ i₂ : Fin l, i₁ < i₂ → c (k₁ + 1 + i₁.val) < c (k₁ + 1 + i₂.val)
  · have hex (i : Fin l) : ∃ u : X, I u = c (k₁ + 1 + i.val) ∧ fderiv ℝ I u = 0 :=
      hc_genus_pos (k₁ + 1 + i.val) (by omega) (by omega)
    choose u hu_val hu_crit using hex
    refine ⟨u, fun i h0 ↦ ?_, hu_crit, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hge := (hc_bounds (k₁ + 1 + i.val) (by omega) (by omega)).1
      linarith [hu_val i, h0 ▸ hI_zero]
    · rw [hu_val i]; exact hc_bounds (k₁ + 1 + i.val) (by omega) (by omega)
    · have hne_val : I (u i) ≠ I (u j) := by
        rw [hu_val i, hu_val j]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact (hstrict i j hlt).ne
        · exact (hstrict j i hgt).ne'
      exact ⟨fun h ↦ hne_val (congrArg I h), fun h ↦ hne_val (by rw [h, hI_even])⟩
  · push Not at hstrict
    obtain ⟨i₁, i₂, hi₁₂, hle⟩ := hstrict
    let j : ℕ := k₁ + 1 + i₁.val
    have hj_gt : k₁ < j := by omega
    have hj1_le : j + 1 ≤ m := by omega
    have hcj_eq : c j = c (j + 1) := le_antisymm (hc_mono hj_gt (Nat.le_succ j) hj1_le)
      ((hc_mono (by omega : k₁ < j + 1) (by omega : j + 1 ≤ k₁ + 1 + i₂.val) (by omega)).trans hle)
    let c₀ : ℝ := c j
    have hc₀_mem : c₀ ∈ Icc β γ := hc_bounds j hj_gt (by omega)
    have hps₀ : IsPalaisSmaleAt I c₀ := hps c₀ hc₀_mem
    let K : Set X := {u : X | I u = c₀ ∧ fderiv ℝ I u = 0}
    have hK_comp : IsCompact K := isCompact_criticalSet_of_isPalaisSmaleAt hI hps₀
    have h0_not_K : (0 : X) ∉ K := fun h ↦
      (hβ_pos.trans_le hc₀_mem.1).ne (hI_zero.symm.trans h.1)
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp
      (krasnoselskiiGenus_lt_top_of_isCompact hK_comp h0_not_K).ne
    have hr_ne0 : r ≠ 0 := by
      intro hr0; subst hr0
      exact not_bbfMinimaxLevel_eq_of_genus hcompl hX₂_closed hI hI_even hI_zero hβ_pos hρ_pos
        hI₁ hγ_pos hI₂ hc₀_mem.1 hps₀ hr.symm hj_gt (by omega) ⟨rfl, rfl⟩
    have hr_ne1 : r ≠ 1 := by
      intro hr1; subst hr1
      exact not_bbfMinimaxLevel_eq_of_genus hcompl hX₂_closed hI hI_even hI_zero hβ_pos hρ_pos
        hI₁ hγ_pos hI₂ hc₀_mem.1 hps₀ hr.symm hj_gt hj1_le ⟨rfl, hcj_eq.symm⟩
    have hK_inf : K.Infinite := by
      intro hK_fin
      have hle1 : (r : ℕ∞) ≤ 1 := hr ▸ krasnoselskiiGenus_le_one_of_finite hK_fin h0_not_K
      have hnat : r ≤ 1 := Nat.cast_le.mp hle1
      omega
    obtain ⟨u, huK, hudist⟩ := exists_distinct_non_opposite_of_infinite hK_inf l
    exact ⟨u, fun i h0 ↦ h0_not_K (h0 ▸ huK i), fun i ↦ (huK i).2,
      fun i ↦ (huK i).1 ▸ hc₀_mem, hudist⟩

/-- Specialization of `PaperLib.CalculusOfVariations.bartoloBenciFortunato_multiplicity` under
the global Palais--Smale condition `TauCeti.IsPalaisSmale I`. -/
theorem bartoloBenciFortunato_multiplicity_of_isPalaisSmale
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {X₁ X₂ : Submodule ℝ X} [FiniteDimensional ℝ X₁] (hcompl : IsCompl X₁ X₂)
    (hX₂_closed : IsClosed (X₂ : Set X))
    {I : X → ℝ} (hI : ContDiff ℝ 1 I) (hI_even : ∀ u, I (-u) = I u) (hI_zero : I 0 = 0)
    {β ρ : ℝ} (hβ_pos : 0 < β) (hρ_pos : 0 < ρ) (hI₁ : ∀ u ∈ X₂, ‖u‖ = ρ → β ≤ I u)
    {W : Submodule ℝ X} [FiniteDimensional ℝ W] {γ : ℝ} (hγ_pos : 0 < γ)
    (hI₂ : ∀ u ∈ W, I u ≤ γ) (hdim : Module.finrank ℝ X₁ < Module.finrank ℝ W)
    (hps : IsPalaisSmale I) :
    ∃ u : Fin (Module.finrank ℝ W - Module.finrank ℝ X₁) → X,
      (∀ i, u i ≠ 0) ∧
      (∀ i, fderiv ℝ I (u i) = 0) ∧
      (∀ i, β ≤ I (u i) ∧ I (u i) ≤ γ) ∧
      (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -u j) :=
  bartoloBenciFortunato_multiplicity hcompl hX₂_closed hI hI_even hI_zero hβ_pos hρ_pos hI₁
    hγ_pos hI₂ hdim fun c _ ↦ hps.isPalaisSmaleAt c

/-- Full-sphere barrier specialization (`X₁ = ⊥`, `X₂ = ⊤`) of
`PaperLib.CalculusOfVariations.bartoloBenciFortunato_multiplicity`. -/
theorem bartoloBenciFortunato_multiplicity_of_sphere_barrier
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {I : X → ℝ} (hI : ContDiff ℝ 1 I) (hI_even : ∀ u, I (-u) = I u) (hI_zero : I 0 = 0)
    {β ρ : ℝ} (hβ_pos : 0 < β) (hρ_pos : 0 < ρ) (hI₁ : ∀ u : X, ‖u‖ = ρ → β ≤ I u)
    {W : Submodule ℝ X} [FiniteDimensional ℝ W] {γ : ℝ} (hγ_pos : 0 < γ)
    (hI₂ : ∀ u ∈ W, I u ≤ γ) (hps : ∀ c ∈ Set.Icc β γ, IsPalaisSmaleAt I c) :
    ∃ u : Fin (Module.finrank ℝ W) → X,
      (∀ i, u i ≠ 0) ∧
      (∀ i, fderiv ℝ I (u i) = 0) ∧
      (∀ i, β ≤ I (u i) ∧ I (u i) ≤ γ) ∧
      (∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -u j) := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ W) with h0 | hpos
  · rw [h0]; exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  · have hdim : Module.finrank ℝ (⊥ : Submodule ℝ X) < Module.finrank ℝ W := by
      rwa [finrank_bot ℝ X]
    have hres := bartoloBenciFortunato_multiplicity (X₁ := ⊥) (X₂ := ⊤) isCompl_bot_top
      isClosed_univ hI hI_even hI_zero hβ_pos hρ_pos (fun u _ hu ↦ hI₁ u hu) hγ_pos hI₂ hdim hps
    rwa [finrank_bot ℝ X, Nat.sub_zero] at hres

end BBFMinimax

/-! ### Domain-authentic non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` -/

section Witness

/-- Joint non-vacuity witness for
`PaperLib.CalculusOfVariations.bartoloBenciFortunato_multiplicity`: on `EuclideanSpace ℝ (Fin 3)`,
with `X₁ = ℝ · e₀` (dimension `1`), `X₂ = X₁ᗮ` (dimension `2`), and `W = ⊤` (dimension `3`), the
even smooth functional `I(x) = ‖x‖ ^ 2 - (1 / 4) * ‖x‖ ^ 4` satisfies all hypotheses jointly with
`β = 3 / 4`, `ρ = 1`, `γ = 1` and global `TauCeti.IsPalaisSmale I`. -/
private theorem exists_bartoloBenciFortunato_witness :
    let X := EuclideanSpace ℝ (Fin 3)
    let e₀ : X := EuclideanSpace.single 0 1
    let X₁ : Submodule ℝ X := Submodule.span ℝ {e₀}
    let X₂ : Submodule ℝ X := X₁ᗮ
    let W : Submodule ℝ X := ⊤
    let I : X → ℝ := fun x ↦ ‖x‖ ^ 2 - (1 / 4 : ℝ) * ‖x‖ ^ 4
    FiniteDimensional ℝ X₁ ∧ IsCompl X₁ X₂ ∧ IsClosed (X₂ : Set X) ∧
      ContDiff ℝ 1 I ∧ (∀ u, I (-u) = I u) ∧ I 0 = 0 ∧
      0 < (3 / 4 : ℝ) ∧ 0 < (1 : ℝ) ∧ (∀ u ∈ X₂, ‖u‖ = 1 → (3 / 4 : ℝ) ≤ I u) ∧
      FiniteDimensional ℝ W ∧ 0 < (1 : ℝ) ∧ (∀ u ∈ W, I u ≤ 1) ∧
      Module.finrank ℝ X₁ < Module.finrank ℝ W ∧ IsPalaisSmale I := by
  intro X e₀ X₁ X₂ W I
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    simpa [e₀] using congrArg (fun x : X ↦ x 0) h
  refine ⟨inferInstance, X₁.isCompl_orthogonal, X₁.isClosed_orthogonal, ?_, ?_, ?_,
    by norm_num, zero_lt_one, ?_, inferInstance, zero_lt_one, ?_, ?_, ?_⟩
  · have hsq : ContDiff ℝ 1 (fun u : X ↦ ‖u‖ ^ 2) := by
      have heq : (fun u : X ↦ ‖u‖ ^ 2) = fun u : X ↦ @inner ℝ X _ u u :=
        funext fun u ↦ (real_inner_self_eq_norm_sq u).symm
      rw [heq]; exact (contDiff_id.inner ℝ contDiff_id).of_le le_top
    have hquad : ContDiff ℝ 1 (fun u : X ↦ ‖u‖ ^ 4) := by
      have heq : (fun u : X ↦ ‖u‖ ^ 4) = fun u : X ↦ (‖u‖ ^ 2) ^ 2 := funext fun u ↦ by ring
      rw [heq]; exact hsq.pow 2
    exact hsq.sub (contDiff_const.mul hquad)
  · intro u; simp [I]
  · simp [I]
  · intro u _ hu; dsimp only [I]; rw [hu]; norm_num
  · intro u _; dsimp only [I]; nlinarith [sq_nonneg (‖u‖ ^ 2 - 2)]
  · have h1 : Module.finrank ℝ X₁ = 1 := finrank_span_singleton he₀_ne
    have h3 : Module.finrank ℝ W = 3 := by
      dsimp only [W]; rw [finrank_top, finrank_euclideanSpace_fin]
    omega
  · simp only [isPalaisSmale_iff, isPalaisSmaleAt_iff]
    intro c u hu
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu.tendsto_apply 1 zero_lt_one
    let B : ℝ := 8 + 4 * |c - 1|
    let R₀ : ℝ := max B ((Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun k ↦ ‖u k‖ ^ 2)
    have hnorm_sq_le (n : ℕ) : ‖u n‖ ^ 2 ≤ R₀ := by
      rcases lt_or_ge n (N + 1) with hn | hn
      · exact (Finset.le_sup' (fun k ↦ ‖u k‖ ^ 2) (Finset.mem_range.mpr hn)).trans
          (le_max_right _ _)
      · have hn_ge : N ≤ n := by omega
        have hdist := hN n hn_ge
        rw [Function.comp_apply, Real.dist_eq, abs_lt] at hdist
        refine le_trans ?_ (le_max_left _ _)
        by_contra! hgt
        have hge8 : (8 : ℝ) ≤ ‖u n‖ ^ 2 := by linarith [abs_nonneg (c - 1)]
        have h1 : B * 1 ≤ ‖u n‖ ^ 2 * ((1 / 4 : ℝ) * ‖u n‖ ^ 2 - 1) :=
          mul_le_mul hgt.le (by linarith) zero_le_one (sq_nonneg _)
        have h2 : ‖u n‖ ^ 2 * ((1 / 4 : ℝ) * ‖u n‖ ^ 2 - 1) = -I (u n) := by
          dsimp only [I]; ring
        dsimp only [B] at h1
        linarith [abs_nonneg (c - 1), neg_le_abs (c - 1)]
    have hmem (n : ℕ) : u n ∈ closedBall (0 : X) (R₀ + 1) := by
      rw [mem_closedBall_zero_iff]
      nlinarith [sq_nonneg (‖u n‖ - 1), hnorm_sq_le n]
    obtain ⟨x₀, _, σ, hσ, hlim⟩ := (isCompact_closedBall (0 : X) (R₀ + 1)).isSeqCompact hmem
    exact ⟨x₀, σ, hσ, hlim⟩

end Witness

end PaperLib.CalculusOfVariations
