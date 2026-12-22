/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SchurConcave
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import PaperLib.Analysis.Convex.SchurConvex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Basic

/-!
# Strict Schur Convexity and the Differential Schur–Ostrowski Criteria

Migrates the Fréchet-differential two-coordinate Robin Hood monotonicity lemmas and the global
Schur–Ostrowski strict Schur convexity criterion onto the canonical `TauCeti.IsSchurConvexOn`
and `TauCeti.IsStrictSchurConvexOn` predicates from `PaperLib.Analysis.Convex.SchurConcave`
(Marshall–Olkin–Arnold, §3.A), while preserving thin `Majorization.*` compatibility aliases.

## Main declarations

* `TauCeti.robinHood_lt_of_fderiv_gt`, `TauCeti.robinHood_gt_of_fderiv_lt`
* `TauCeti.isStrictSchurConvexOn_of_symmetric_of_fderiv`
* `TauCeti.isStrictSchurConvexOn_sum_sq`: non-vacuity witness (`x ↦ ∑ i, (x i)^2`)
* Compatibility aliases in `namespace Majorization`: `Majorization.IsSchurConvexOn`,
  `Majorization.IsStrictSchurConvexOn`, `Majorization.robinHood_lt_of_fderiv_gt`,
  `Majorization.robinHood_gt_of_fderiv_lt`,
  `Majorization.isStrictSchurConvexOn_of_symmetric_of_fderiv`,
  `Majorization.isStrictSchurConvexOn_sum_sq`

## References

* Aurelien Gribinski, *On majorization for polynomials sharing a common interlacer*,
  arXiv:2212.13935 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

/-! ### 1. Differential strict Schur–Ostrowski criteria on `TauCeti.*` -/

namespace TauCeti

variable {n : ℕ}

/-- **Two-coordinate Robin Hood strict decrease:** if `∂_i φ > ∂_j φ` along the Robin Hood path
from `x` to `robinHood x i j ε` (`0 < ε`), then `φ (robinHood x i j ε) < φ x`. -/
theorem robinHood_lt_of_fderiv_gt {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {i j : Fin n} {ε : ℝ}
    (hε : 0 < ε)
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) ε, DifferentiableAt ℝ φ (robinHood x i j t))
    (hgt : ∀ t ∈ Set.Icc (0 : ℝ) ε,
      fderiv ℝ φ (robinHood x i j t) (Pi.single (M := fun _ ↦ ℝ) j 1) <
        fderiv ℝ φ (robinHood x i j t) (Pi.single (M := fun _ ↦ ℝ) i 1)) :
    φ (robinHood x i j ε) < φ x := by
  have hanti : StrictAntiOn (fun t : ℝ ↦ φ (robinHood x i j t)) (Set.Icc 0 ε) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 ε)
      (fun t ht ↦ (hasDerivAt_comp_robinHood (hdiff t ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht' : t ∈ Set.Icc (0 : ℝ) ε := Set.Ioo_subset_Icc_self ht
        rw [(hasDerivAt_comp_robinHood (hdiff t ht')).deriv]
        exact sub_neg.mpr (hgt t ht'))
  have h0 := hanti ⟨le_rfl, hε.le⟩ ⟨hε.le, le_rfl⟩ hε
  dsimp only at h0
  rwa [robinHood_zero] at h0

/-- **Two-coordinate Robin Hood strict increase:** if `∂_i φ < ∂_j φ` along the Robin Hood path
from `x` to `robinHood x i j ε` (`0 < ε`), then `φ x < φ (robinHood x i j ε)`. -/
theorem robinHood_gt_of_fderiv_lt {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {i j : Fin n} {ε : ℝ}
    (hε : 0 < ε)
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) ε, DifferentiableAt ℝ φ (robinHood x i j t))
    (hlt : ∀ t ∈ Set.Icc (0 : ℝ) ε,
      fderiv ℝ φ (robinHood x i j t) (Pi.single (M := fun _ ↦ ℝ) i 1) <
        fderiv ℝ φ (robinHood x i j t) (Pi.single (M := fun _ ↦ ℝ) j 1)) :
    φ x < φ (robinHood x i j ε) := by
  have hmono : StrictMonoOn (fun t : ℝ ↦ φ (robinHood x i j t)) (Set.Icc 0 ε) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 ε)
      (fun t ht ↦ (hasDerivAt_comp_robinHood (hdiff t ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht' : t ∈ Set.Icc (0 : ℝ) ε := Set.Ioo_subset_Icc_self ht
        rw [(hasDerivAt_comp_robinHood (hdiff t ht')).deriv]
        exact sub_pos.mpr (hlt t ht'))
  have h0 := hmono ⟨le_rfl, hε.le⟩ ⟨hε.le, le_rfl⟩ hε
  dsimp only at h0
  rwa [robinHood_zero] at h0

private lemma robinHood_mem_pi_univ {U : Set ℝ} (hU : Convex ℝ U) {u : Fin n → ℝ}
    (hu : ∀ k, u k ∈ U) {i j : Fin n} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ u i - u j)
    (k : Fin n) :
    robinHood u i j t k ∈ U := by
  have hS : Convex ℝ {x : Fin n → ℝ | ∀ r, x r ∈ U} :=
    fun _ hu' _ hv' _ _ ha hb hab r ↦ hU (hu' r) (hv' r) ha hb hab
  exact hS.robinHood_mem hu
    (isSymmetricSet_iff.mp (isSymmetricSet_pi U) hu (Equiv.swap i j)) ht0 ht1 k

private lemma antitoneRobinHoodStep_strict_lt {U : Set ℝ} (hU : Convex ℝ U)
    {φ : (Fin n → ℝ) → ℝ}
    (hdiff : ∀ x, (∀ k, x k ∈ U) → DifferentiableAt ℝ φ x)
    (hostro : ∀ x, (∀ k, x k ∈ U) → ∀ i j : Fin n, x i ≠ x j →
      0 < (x i - x j) *
        (fderiv ℝ φ x (Pi.single (M := fun _ ↦ ℝ) i 1) -
          fderiv ℝ φ x (Pi.single (M := fun _ ↦ ℝ) j 1)))
    {u v : Fin n → ℝ} (hu : ∀ k, u k ∈ U) (hstep : IsAntitoneRobinHoodStep u v)
    (hne : u ≠ v) : φ v < φ u := by
  rcases isAntitoneRobinHoodStep_iff.mp hstep with ⟨_, hv, i, j, δ, hij, hδ0, hδ1, rfl⟩
  have hδpos : 0 < δ := lt_of_le_of_ne hδ0 fun h0 ↦ hne (by rw [← h0, robinHood_zero])
  have hne_ij : i ≠ j := hij.ne
  have hv_ij : u j + δ ≤ u i - δ := by
    have h := hv hij.le
    rwa [robinHood_apply_left u hne_ij, robinHood_apply_right u hne_ij] at h
  have hcont : ContinuousOn (fun t : ℝ ↦ φ (robinHood u i j t)) (Set.Icc 0 δ) :=
    fun t ht ↦ (hasDerivAt_comp_robinHood
      (hdiff _ (robinHood_mem_pi_univ hU hu ht.1 (ht.2.trans hδ1)))).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (fun t : ℝ ↦ φ (robinHood u i j t)) (Set.Ico 0 δ) :=
    strictAntiOn_of_deriv_neg (convex_Ico 0 δ) (hcont.mono Set.Ico_subset_Icc_self)
      fun t ht ↦ by
        rw [interior_Ico] at ht
        have ht_icc : t ∈ Set.Icc (0 : ℝ) δ := ⟨ht.1.le, ht.2.le⟩
        have ht_le : t ≤ u i - u j := ht_icc.2.trans hδ1
        rw [(hasDerivAt_comp_robinHood
          (hdiff _ (robinHood_mem_pi_univ hU hu ht_icc.1 ht_le))).deriv]
        have hgap : 0 < robinHood u i j t i - robinHood u i j t j := by
          rw [robinHood_apply_left u hne_ij, robinHood_apply_right u hne_ij]
          linarith [ht.2, hv_ij]
        have ho := hostro _ (robinHood_mem_pi_univ hU hu ht_icc.1 ht_le) i j
          (sub_ne_zero.mp hgap.ne')
        have hsub : 0 < fderiv ℝ φ (robinHood u i j t) (Pi.single (M := fun _ ↦ ℝ) i 1) -
            fderiv ℝ φ (robinHood u i j t) (Pi.single (M := fun _ ↦ ℝ) j 1) :=
          pos_of_mul_pos_right ho hgap.le
        linarith
  have hmid : φ (robinHood u i j (δ / 2)) < φ u := by
    have hlt := hanti ⟨le_rfl, hδpos⟩ ⟨(half_pos hδpos).le, half_lt_self hδpos⟩ (half_pos hδpos)
    dsimp only at hlt
    rwa [robinHood_zero] at hlt
  have hle2 : φ (robinHood u i j δ) ≤ φ (robinHood u i j (δ / 2)) := by
    have hseq : Filter.Tendsto (fun k : ℕ ↦ δ - (δ / 2) / (k + 1 : ℝ))
        Filter.atTop (nhds δ) := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ (δ / 2) / (k + 1 : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h1
    have hmem : ∀ k : ℕ, δ - (δ / 2) / (k + 1 : ℝ) ∈ Set.Icc (0 : ℝ) δ := fun k ↦ by
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv_le : (δ / 2) / (k + 1 : ℝ) ≤ δ / 2 := div_le_self (by linarith) hk1
      have hdiv_pos : 0 < (δ / 2) / (k + 1 : ℝ) := div_pos (half_pos hδpos) (by linarith)
      exact ⟨by linarith, by linarith⟩
    have hlim : Filter.Tendsto (fun k : ℕ ↦ φ (robinHood u i j (δ - (δ / 2) / (k + 1 : ℝ))))
        Filter.atTop (nhds (φ (robinHood u i j δ))) :=
      (hcont δ ⟨hδ0, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
          (Filter.Eventually.of_forall hmem))
    refine le_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ ?_)
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv_le : (δ / 2) / (k + 1 : ℝ) ≤ δ / 2 := div_le_self (by linarith) hk1
    have hdiv_pos : 0 < (δ / 2) / (k + 1 : ℝ) := div_pos (half_pos hδpos) (by linarith)
    rcases eq_or_lt_of_le hdiv_le with heq | hlt
    · have hpt : δ - (δ / 2) / (k + 1 : ℝ) = δ / 2 := by linarith
      rw [hpt]
    · exact (hanti ⟨(half_pos hδpos).le, half_lt_self hδpos⟩
        ⟨by linarith, by linarith⟩ (by linarith)).le
  linarith

/-- **Global Schur–Ostrowski criterion for strict Schur convexity** (Marshall–Olkin–Arnold,
Theorem 3.A.4): if `U ⊆ ℝ` is convex and `φ : (Fin n → ℝ) → ℝ` is symmetric under coordinate
permutations, differentiable on `{x | ∀ k, x k ∈ U}`, and satisfies
`0 < (x i - x j) * (∂_i φ(x) - ∂_j φ(x))` whenever `x i ≠ x j`, then `φ` is strictly Schur convex
on `{x | ∀ k, x k ∈ U}`. -/
theorem isStrictSchurConvexOn_of_symmetric_of_fderiv {U : Set ℝ} (hU : Convex ℝ U)
    {φ : (Fin n → ℝ) → ℝ}
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), φ (x ∘ σ) = φ x)
    (hdiff : ∀ x : Fin n → ℝ, (∀ k, x k ∈ U) → DifferentiableAt ℝ φ x)
    (hostro : ∀ x : Fin n → ℝ, (∀ k, x k ∈ U) → ∀ i j : Fin n, x i ≠ x j →
      0 < (x i - x j) *
        (fderiv ℝ φ x (Pi.single (M := fun _ ↦ ℝ) i 1) -
          fderiv ℝ φ x (Pi.single (M := fun _ ↦ ℝ) j 1))) :
    IsStrictSchurConvexOn {x : Fin n → ℝ | ∀ k, x k ∈ U} φ := by
  have hstrict : ∀ ⦃x y : Fin n → ℝ⦄, (∀ k, x k ∈ U) → (∀ k, y k ∈ U) → MajorizedBy x y →
      ¬ (∃ σ : Equiv.Perm (Fin n), x = y ∘ σ) → φ x < φ y := by
    intro x y hx hy hmaj hnotperm
    let xd := decSort x
    let yd := decSort y
    have hxd_mem : ∀ k, xd k ∈ U := fun k ↦ by
      dsimp only [xd]; rw [decSort_eq_comp_sortDesc]; exact hx _
    have hyd_mem : ∀ k, yd k ∈ U := fun k ↦ by
      dsimp only [yd]; rw [decSort_eq_comp_sortDesc]; exact hy _
    have hφx : φ xd = φ x := by dsimp only [xd]; rw [decSort_eq_comp_sortDesc, hsym]
    have hφy : φ yd = φ y := by dsimp only [yd]; rw [decSort_eq_comp_sortDesc, hsym]
    have hmaj_d : MajorizedBy xd yd := by
      dsimp only [xd, yd]
      rw [decSort_eq_comp_sortDesc, decSort_eq_comp_sortDesc]
      exact (hmaj.comp_perm_left (Tuple.sortDesc x)).comp_perm_right (Tuple.sortDesc y)
    have hne_d : xd ≠ yd := fun heq ↦
      hnotperm (decSort_eq_iff_exists_perm.mp heq)
    obtain ⟨m, u, _, _, hu0, hulast, _, hustep⟩ :=
      exists_antitone_robinHood_chain_of_majorizedBy
        (decSort_antitone x) (decSort_antitone y) hmaj_d
    have hu_mem : ∀ r : Fin (m + 1), ∀ k, u r k ∈ U := by
      intro r
      induction r using Fin.inductionOn with
      | zero => simpa [hu0] using hyd_mem
      | succ r ih =>
        rcases isAntitoneRobinHoodStep_iff.mp (hustep r) with ⟨_, _, i, j, δ, _, hδ0, hδ1, heq⟩
        rw [heq]; exact robinHood_mem_pi_univ hU ih hδ0 hδ1
    have hchain : ∀ r : Fin (m + 1), φ (u r) ≤ φ (u 0) := by
      intro r
      induction r using Fin.inductionOn with
      | zero => exact le_rfl
      | succ r ih =>
        by_cases heq : u r.castSucc = u r.succ
        · rw [← heq]; exact ih
        · exact (antitoneRobinHoodStep_strict_lt hU hdiff hostro (hu_mem r.castSucc)
            (hustep r) heq).le.trans ih
    have hex_ne : ∃ r : Fin m, u r.castSucc ≠ u r.succ := by
      by_contra! hall
      have hconst : ∀ r : Fin (m + 1), u r = u 0 := fun r ↦ by
        induction r using Fin.inductionOn with
        | zero => rfl
        | succ r ih => rw [← hall r, ih]
      exact hne_d (hulast.symm.trans ((hconst (Fin.last m)).trans hu0))
    obtain ⟨r₀, hr₀⟩ := hex_ne
    have htail : ∀ k : ℕ, (hk : r₀.val + 1 + k ≤ m) →
        φ (u ⟨r₀.val + 1 + k, Nat.lt_succ_of_le hk⟩) ≤ φ (u r₀.succ) := by
      intro k
      induction k with
      | zero => intro _; exact le_rfl
      | succ k ih =>
        intro hk
        set idx : Fin m := ⟨r₀.val + 1 + k, by omega⟩
        have hstep_le : φ (u idx.succ) ≤ φ (u idx.castSucc) := by
          by_cases heq : u idx.castSucc = u idx.succ
          · rw [← heq]
          · exact (antitoneRobinHoodStep_strict_lt hU hdiff hostro (hu_mem idx.castSucc)
              (hustep idx) heq).le
        exact hstep_le.trans (ih (by omega))
    have hlast_le := htail (m - (r₀.val + 1)) (by omega)
    have hlast_idx : (⟨r₀.val + 1 + (m - (r₀.val + 1)),
        Nat.lt_succ_of_le (by omega)⟩ : Fin (m + 1)) = Fin.last m := by
      ext; simp
    rw [hlast_idx, hulast, hφx] at hlast_le
    have hlt_step := antitoneRobinHoodStep_strict_lt hU hdiff hostro (hu_mem r₀.castSucc)
      (hustep r₀) hr₀
    have hhead_le := hchain r₀.castSucc
    rw [hu0, hφy] at hhead_le
    linarith
  refine isStrictSchurConvexOn_iff.mpr ⟨isSchurConvexOn_iff.mpr fun x hx y hy hmaj ↦ ?_, hstrict⟩
  by_cases hperm : ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ
  · rcases hperm with ⟨σ, rfl⟩; exact (hsym σ y).le
  · exact (hstrict hx hy hmaj hperm).le

private lemma hasFDerivAt_proj_sq (x : Fin n → ℝ) (i : Fin n) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ (y i) ^ 2)
      ((2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x := by
  have hp : HasFDerivAt (fun y : Fin n → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
  have hmul : HasFDerivAt (fun y : Fin n → ℝ ↦ y i * y i)
      (x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i +
        x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
    hp.mul hp
  convert hmul using 1
  · ext y; ring
  · ext v; simp; ring

/-- Non-vacuity witness: the sum of squares `x ↦ ∑ i, (x i) ^ 2` is strictly Schur convex on
`Set.univ`. -/
theorem isStrictSchurConvexOn_sum_sq :
    IsStrictSchurConvexOn Set.univ (fun x : Fin n → ℝ ↦ ∑ i, (x i) ^ 2) := by
  have hmain := isStrictSchurConvexOn_of_symmetric_of_fderiv
    (φ := fun x : Fin n → ℝ ↦ ∑ i, (x i) ^ 2) convex_univ
    (fun σ x ↦ Equiv.sum_comp σ fun i : Fin n ↦ (x i) ^ 2)
    (fun x _ ↦ DifferentiableAt.fun_sum fun i _ ↦ (hasFDerivAt_proj_sq x i).differentiableAt)
    fun x _ i j hne ↦ ?_
  · simpa using hmain
  have hderiv : ∀ k : Fin n,
      fderiv ℝ (fun y : Fin n → ℝ ↦ ∑ m, (y m) ^ 2) x (Pi.single (M := fun _ ↦ ℝ) k 1) =
        2 * x k := by
    intro k
    let hfn := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
    have hf : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ m, (y m) ^ 2)
        (∑ m : Fin n, (2 * x m) • hfn m) x :=
      HasFDerivAt.fun_sum fun m _ ↦ hasFDerivAt_proj_sq x m
    rw [hf.fderiv, sum_apply, Finset.sum_eq_single k]
    · simp [Pi.single_eq_same, hfn]
    · intro m _ hmk; simp [Pi.single_eq_of_ne hmk, hfn]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hderiv i, hderiv j]
  have hsq : 0 < (x i - x j) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  nlinarith

end TauCeti

/-! ### 2. Compatibility aliases in `namespace Majorization` -/

namespace Majorization

variable {n : ℕ}

/-- Compatibility alias for `TauCeti.IsSchurConvexOn`. -/
abbrev IsSchurConvexOn (D : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) : Prop :=
  TauCeti.IsSchurConvexOn D φ

theorem isSchurConvexOn_def (D : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) :
    IsSchurConvexOn D φ ↔
      ∀ ⦃x y : Fin n → ℝ⦄, x ∈ D → y ∈ D → TauCeti.MajorizedBy x y → φ x ≤ φ y := by
  change TauCeti.IsSchurConvexOn D φ ↔ _
  rw [TauCeti.isSchurConvexOn_def]
  exact ⟨fun h _ _ hx hy hxy ↦ h hx hy hxy, fun h _ hx _ hy hxy ↦ h hx hy hxy⟩

@[grind =]
theorem isSchurConvexOn_iff (D : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) :
    IsSchurConvexOn D φ ↔
      ∀ ⦃x y : Fin n → ℝ⦄, x ∈ D → y ∈ D → TauCeti.MajorizedBy x y → φ x ≤ φ y :=
  isSchurConvexOn_def D φ

/-- Compatibility alias for `TauCeti.IsStrictSchurConvexOn`. -/
abbrev IsStrictSchurConvexOn (D : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) : Prop :=
  TauCeti.IsStrictSchurConvexOn D φ

theorem isStrictSchurConvexOn_def (D : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) :
    IsStrictSchurConvexOn D φ ↔
      IsSchurConvexOn D φ ∧
        ∀ ⦃x y : Fin n → ℝ⦄, x ∈ D → y ∈ D → TauCeti.MajorizedBy x y →
          ¬ (∃ σ : Equiv.Perm (Fin n), x = y ∘ σ) → φ x < φ y :=
  TauCeti.isStrictSchurConvexOn_def

@[grind =]
theorem isStrictSchurConvexOn_iff (D : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) :
    IsStrictSchurConvexOn D φ ↔
      IsSchurConvexOn D φ ∧
        ∀ ⦃x y : Fin n → ℝ⦄, x ∈ D → y ∈ D → TauCeti.MajorizedBy x y →
          ¬ (∃ σ : Equiv.Perm (Fin n), x = y ∘ σ) → φ x < φ y :=
  TauCeti.isStrictSchurConvexOn_iff

theorem IsStrictSchurConvexOn.isSchurConvexOn {D : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    (h : IsStrictSchurConvexOn D φ) : IsSchurConvexOn D φ :=
  TauCeti.IsStrictSchurConvexOn.isSchurConvexOn h

/-- Compatibility wrapper for `TauCeti.robinHood_lt_of_fderiv_gt`. -/
theorem robinHood_lt_of_fderiv_gt {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {i j : Fin n} {ε : ℝ}
    (hε : 0 < ε)
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) ε, DifferentiableAt ℝ φ (TauCeti.robinHood x i j t))
    (hgt : ∀ t ∈ Set.Icc (0 : ℝ) ε,
      fderiv ℝ φ (TauCeti.robinHood x i j t) (Pi.single (M := fun _ ↦ ℝ) j 1) <
        fderiv ℝ φ (TauCeti.robinHood x i j t) (Pi.single (M := fun _ ↦ ℝ) i 1)) :
    φ (TauCeti.robinHood x i j ε) < φ x :=
  TauCeti.robinHood_lt_of_fderiv_gt hε hdiff hgt

/-- Compatibility wrapper for `TauCeti.robinHood_gt_of_fderiv_lt`. -/
theorem robinHood_gt_of_fderiv_lt {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {i j : Fin n} {ε : ℝ}
    (hε : 0 < ε)
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) ε, DifferentiableAt ℝ φ (TauCeti.robinHood x i j t))
    (hlt : ∀ t ∈ Set.Icc (0 : ℝ) ε,
      fderiv ℝ φ (TauCeti.robinHood x i j t) (Pi.single (M := fun _ ↦ ℝ) i 1) <
        fderiv ℝ φ (TauCeti.robinHood x i j t) (Pi.single (M := fun _ ↦ ℝ) j 1)) :
    φ x < φ (TauCeti.robinHood x i j ε) :=
  TauCeti.robinHood_gt_of_fderiv_lt hε hdiff hlt

/-- Compatibility wrapper for `TauCeti.isStrictSchurConvexOn_of_symmetric_of_fderiv`. -/
theorem isStrictSchurConvexOn_of_symmetric_of_fderiv {U : Set ℝ} (hU : Convex ℝ U)
    {φ : (Fin n → ℝ) → ℝ}
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), φ (x ∘ σ) = φ x)
    (hdiff : ∀ x : Fin n → ℝ, (∀ k, x k ∈ U) → DifferentiableAt ℝ φ x)
    (hostro : ∀ x : Fin n → ℝ, (∀ k, x k ∈ U) → ∀ i j : Fin n, x i ≠ x j →
      0 < (x i - x j) *
        (fderiv ℝ φ x (Pi.single (M := fun _ ↦ ℝ) i 1) -
          fderiv ℝ φ x (Pi.single (M := fun _ ↦ ℝ) j 1))) :
    IsStrictSchurConvexOn {x : Fin n → ℝ | ∀ k, x k ∈ U} φ :=
  TauCeti.isStrictSchurConvexOn_of_symmetric_of_fderiv hU hsym hdiff hostro

/-- Compatibility wrapper for `TauCeti.isStrictSchurConvexOn_sum_sq`. -/
theorem isStrictSchurConvexOn_sum_sq :
    IsStrictSchurConvexOn Set.univ (fun x : Fin n → ℝ ↦ ∑ i, (x i) ^ 2) :=
  TauCeti.isStrictSchurConvexOn_sum_sq

end Majorization
