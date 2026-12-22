/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Dynamics.Flow.Variational
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Dacorogna–Moser Volume-Preserving Diffeomorphisms and Smooth Divergence Solvers

This module proves the compactly supported smooth divergence lemma on connected open subsets of
$\mathbb{R}^n$ and the smooth Dacorogna–Moser prescribed-Jacobian diffeomorphism theorem via
Moser's time-dependent flow method.

## Main declarations

* `exists_contDiff_hasCompactSupport_divergence_eq_box`,
  `exists_contDiff_hasCompactSupport_divergence_eq`: smooth compactly supported divergence solvers
  on open coordinate boxes (by dimension induction) and on arbitrary connected open subsets of
  `EuclideanSpace ℝ (Fin n)` (via connected box coverings and walk-based mass transfer).
* `exists_diffeomorph_det_fderiv_eq`: the Dacorogna–Moser theorem for smooth positive densities
  equal to `1` outside a compact subset of a bounded connected open domain, constructed directly via
  Moser's flow and Liouville–Jacobi determinant differentiation.

## References

* Paweł Goldstein, Zofia Grochulska, Piotr Hajłasz, *Constructing diffeomorphisms and
  homeomorphisms with prescribed derivative*, arXiv:2312.13078 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Manifold NNReal

section DivergenceBox

private def splitZeroEquiv (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ (x 0, WithLp.toLp 2 (fun j : Fin k ↦ x j.succ))
      invFun := fun p ↦ WithLp.toLp 2 (Fin.cons p.1 (fun j : Fin k ↦ p.2 j))
      map_add' := fun _ _ ↦ by ext <;> rfl
      map_smul' := fun _ _ ↦ by ext <;> rfl
      left_inv := fun x ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun _ ↦ by ext <;> rfl }

private theorem measurePreserving_splitZeroEquiv (k : ℕ) :
    MeasurePreserving (splitZeroEquiv k) volume volume := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (k + 1))
  have h2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)).symm
  have hcomp : ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin k → ℝ))) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0) ∘
      (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm = ⇑(splitZeroEquiv k) := by
    ext x <;> rfl
  rw [← hcomp]; exact h3.comp (h2.comp h1)

private theorem splitZeroEquiv_apply_add_smul_single_zero (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) (t : ℝ) :
    splitZeroEquiv k (x + t • EuclideanSpace.single 0 1) =
      (x 0 + t, (splitZeroEquiv k x).2) := by
  apply Prod.ext
  · simp [splitZeroEquiv]
  · ext j; simp [splitZeroEquiv]

private theorem splitZeroEquiv_apply_add_smul_single_succ (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) (j : Fin k) (t : ℝ) :
    splitZeroEquiv k (x + t • EuclideanSpace.single j.succ 1) =
      (x 0, (splitZeroEquiv k x).2 + t • EuclideanSpace.single j 1) := by
  apply Prod.ext
  · simp [splitZeroEquiv, PiLp.single_apply]
  · ext i; simp [splitZeroEquiv, PiLp.single_apply, Fin.succ_inj]

private theorem exists_contDiff_unit_integral_Ioo {a b : ℝ} (hab : a < b) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Ioo a b ∧ (∀ t, 0 ≤ η t) ∧ ∫ t, η t = 1 := by
  let ρ : ContDiffBump ((a + b) / 2) :=
    { rIn := (b - a) / 6, rOut := (b - a) / 3, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  refine ⟨ρ.normed volume, ρ.contDiff_normed, ρ.hasCompactSupport_normed, fun t ht ↦ ?_,
    ρ.nonneg_normed, ρ.integral_normed⟩
  rw [ρ.tsupport_normed_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
  exact ⟨by dsimp only [ρ] at ht; linarith, by dsimp only [ρ] at ht; linarith⟩

private theorem intervalIntegral_eq_linear_unit_integral (F : ℝ → ℝ) (a t : ℝ) :
    ∫ s in a..t, F s = (t - a) * ∫ τ in (0 : ℝ)..1, F (a + τ * (t - a)) := by
  by_cases hta : t = a
  · subst hta; simp
  · have h := intervalIntegral.integral_comp_mul_add F (a := 0) (b := 1) (sub_ne_zero.mpr hta) a
    have hmul : (t - a) • ∫ τ in (0 : ℝ)..1, F ((t - a) * τ + a) =
        (t - a) * ∫ τ in (0 : ℝ)..1, F (a + τ * (t - a)) := by
      simpa only [smul_eq_mul] using
        congrArg ((t - a) * ·) (intervalIntegral.integral_congr fun τ _ ↦ by ring_nf)
    rw [← hmul, h]
    simpa [smul_eq_mul] using (mul_inv_cancel_left₀ (sub_ne_zero.mpr hta) _).symm

private theorem hasDerivAt_coord_apply_single {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : Differentiable ℝ v) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ v (x + t • EuclideanSpace.single i 1) i)
      (fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single i 1)) 0 := by
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
  have h1 : HasFDerivAt (fun y ↦ v y i) (proj.comp (fderiv ℝ v x)) x :=
    proj.hasFDerivAt.comp x (hv x).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  simpa only [Function.comp_def, h1.fderiv, ContinuousLinearMap.comp_apply] using
    h1.comp_hasDerivAt_of_eq 0 h2 (by simp)

/-- **Smooth compactly supported divergence solver on open boxes.** If `g` is smooth and
compactly supported inside an open box `∏ i, (a i, b i)` in `EuclideanSpace ℝ (Fin n)` with
`∫ x, g x = 0`, then there exists a smooth vector field `v` compactly supported inside the same
box whose divergence equals `g`. -/
theorem exists_contDiff_hasCompactSupport_divergence_eq_box :
    ∀ {n : ℕ} (a b : Fin n → ℝ), (∀ i, a i < b i) →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g → HasCompactSupport g →
        tsupport g ⊆ {x | ∀ i, x i ∈ Ioo (a i) (b i)} → (∫ x, g x = 0) →
        ∃ v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
          tsupport v ⊆ {x | ∀ i, x i ∈ Ioo (a i) (b i)} ∧
          ∀ x, (∑ i : Fin n, fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single i 1)) = g x
  | 0, a, b, _, g, _, _, _, hgi => by
    have hg0 : g 0 = 0 := by
      have hconst : g = fun _ ↦ g 0 := funext fun x ↦ congrArg g (Subsingleton.elim x 0)
      rw [hconst, ← setIntegral_univ, setIntegral_const, Measure.real_def,
        TauCeti.volume_eq_one_of_subsingleton Set.univ_nonempty] at hgi
      simpa using hgi
    exact ⟨0, contDiff_const, HasCompactSupport.zero, by simp, fun x ↦ by
      simp [show g x = 0 by rw [Subsingleton.elim x 0, hg0]]⟩
  | k + 1, a, b, hab, g, hg, hgc, hgs, hgi => by
    let e := splitZeroEquiv k
    let a₀ := a 0; let b₀ := b 0
    let a' : Fin k → ℝ := fun j ↦ a j.succ; let b' : Fin k → ℝ := fun j ↦ b j.succ
    let G : ℝ × EuclideanSpace ℝ (Fin k) → ℝ := fun p ↦ g (e.symm p)
    have hG : ContDiff ℝ ∞ G := hg.comp e.symm.contDiff
    have hGc : HasCompactSupport G := hgc.comp_homeomorph e.symm.toHomeomorph
    have hGs : tsupport G ⊆ Ioo a₀ b₀ ×ˢ {x' | ∀ j, x' j ∈ Ioo (a' j) (b' j)} := by
      have himg : tsupport G ⊆ e '' tsupport g := closure_minimal
        (fun ⟨t, x'⟩ hp ↦ ⟨e.symm (t, x'), subset_tsupport g hp, by simp [e]⟩)
        (hgc.isCompact.image e.continuous).isClosed
      intro p hp; rcases himg hp with ⟨x, hx, rfl⟩
      exact ⟨(hgs hx) 0, fun j ↦ (hgs hx) j.succ⟩
    let h : EuclideanSpace ℝ (Fin k) → ℝ := fun x' ↦ ∫ t in a₀..b₀, G (t, x')
    have hh_smooth : ContDiff ℝ ∞ h := by
      simpa [h] using (hG.comp (contDiff_snd.prodMk contDiff_fst)).parametric_intervalIntegral
        (a := a₀) (b := b₀) (n := (⊤ : ℕ∞))
    have hh_tsupp : tsupport h ⊆ Prod.snd '' tsupport G := closure_minimal (fun x' hx' ↦
      by_contra fun hnot ↦ hx' (by
        dsimp only [h]; rw [intervalIntegral.integral_congr fun t _ ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hnot ⟨(t, x'), hm, rfl⟩,
          intervalIntegral.integral_zero])) (hGc.isCompact.image continuous_snd).isClosed
    have hh_cpt : HasCompactSupport h :=
      (hGc.isCompact.image continuous_snd).of_isClosed_subset isClosed_closure hh_tsupp
    have hh_int : ∫ x', h x' = 0 := by
      have heq (x' : EuclideanSpace ℝ (Fin k)) : h x' = ∫ t : ℝ, G (t, x') := by
        dsimp only [h]; rw [intervalIntegral.integral_of_le (hab 0).le]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ ht ⟨(hGs hm).1.1, (hGs hm).1.2.le⟩
      simp_rw [heq]
      change ∫ x', ∫ t, G (t, x') = 0
      rw [← integral_prod_symm G (hG.continuous.integrable_of_hasCompactSupport hGc)]
      change ∫ p : ℝ × EuclideanSpace ℝ (Fin k), G p = 0
      rw [← (measurePreserving_splitZeroEquiv k).integral_comp e.toHomeomorph.measurableEmbedding G]
      simpa [G, e] using hgi
    obtain ⟨v', hv'_smooth, hv'_cpt, hv'_box, hv'_div⟩ :=
      exists_contDiff_hasCompactSupport_divergence_eq_box a' b' (fun j ↦ hab j.succ) hh_smooth
        hh_cpt (hh_tsupp.trans (image_subset_iff.mpr fun _ hp ↦ (hGs hp).2)) hh_int
    obtain ⟨η, hη_smooth, hη_cpt, hη_box, _, hη_int⟩ := exists_contDiff_unit_integral_Ioo (hab 0)
    let F : ℝ × EuclideanSpace ℝ (Fin k) → ℝ := fun p ↦ G p - h p.2 * η p.1
    have hF_smooth : ContDiff ℝ ∞ F :=
      hG.sub ((hh_smooth.comp contDiff_snd).mul (hη_smooth.comp contDiff_fst))
    let u₀ : ℝ → EuclideanSpace ℝ (Fin k) → ℝ := fun t x' ↦ ∫ s in a₀..t, F (s, x')
    have hu₀_smooth : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦ u₀ p.1 p.2) := by
      rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦ u₀ p.1 p.2) = fun p ↦
        (p.1 - a₀) * ∫ τ in (0 : ℝ)..1, F (a₀ + τ * (p.1 - a₀), p.2) from
        funext fun p ↦ intervalIntegral_eq_linear_unit_integral (fun s ↦ F (s, p.2)) a₀ p.1]
      exact (contDiff_fst.sub contDiff_const).mul ((hF_smooth.comp ((contDiff_const.add
        (contDiff_snd.mul ((contDiff_fst.comp contDiff_fst).sub contDiff_const))).prodMk
        (contDiff_snd.comp contDiff_fst))).parametric_intervalIntegral
        (a := 0) (b := 1) (n := (⊤ : ℕ∞)))
    let Kt : Set ℝ := (Prod.fst '' tsupport G) ∪ tsupport η
    let Kx : Set (EuclideanSpace ℝ (Fin k)) := Prod.snd '' tsupport G
    have hKt_cpt : IsCompact Kt := (hGc.isCompact.image continuous_fst).union hη_cpt.isCompact
    have hKx_cpt : IsCompact Kx := hGc.isCompact.image continuous_snd
    have hKt_sub : Kt ⊆ Ioo a₀ b₀ :=
      fun t ht ↦ ht.elim (fun ⟨_, hp, hpt⟩ ↦ hpt ▸ (hGs hp).1) (hη_box ·)
    have hKx_sub : Kx ⊆ {x' | ∀ j, x' j ∈ Ioo (a' j) (b' j)} :=
      fun _ ⟨_, hp, hpx⟩ ↦ hpx ▸ (hGs hp).2
    obtain ⟨a₁, b₁, ha₁, hb₁, _, hKt_Icc⟩ :
        ∃ a₁ b₁ : ℝ, a₀ < a₁ ∧ b₁ < b₀ ∧ a₁ ≤ b₁ ∧ Kt ⊆ Icc a₁ b₁ := by
      rcases Kt.eq_empty_or_nonempty with hKt_empty | hKt_ne
      · exact ⟨(a₀ + b₀) / 2, (a₀ + b₀) / 2, by linarith [hab 0], by linarith [hab 0],
          le_rfl, by simp [hKt_empty]⟩
      · exact ⟨sInf Kt, sSup Kt, (hKt_sub (hKt_cpt.isClosed.csInf_mem hKt_ne hKt_cpt.bddBelow)).1,
          (hKt_sub (hKt_cpt.isClosed.csSup_mem hKt_ne hKt_cpt.bddAbove)).2,
          (csInf_le hKt_cpt.bddBelow hKt_ne.some_mem).trans
            (le_csSup hKt_cpt.bddAbove hKt_ne.some_mem),
          fun _ ht ↦ ⟨csInf_le hKt_cpt.bddBelow ht, le_csSup hKt_cpt.bddAbove ht⟩⟩
    have hF_zero_Kt {s : ℝ} {x' : EuclideanSpace ℝ (Fin k)} (hs : s ∉ Kt) : F (s, x') = 0 := by
      simp [F, image_eq_zero_of_notMem_tsupport fun hm ↦ hs (Or.inl ⟨(s, x'), hm, rfl⟩),
        image_eq_zero_of_notMem_tsupport fun hm ↦ hs (Or.inr hm)]
    have hF_int_ab (x' : EuclideanSpace ℝ (Fin k)) : ∫ s in a₀..b₀, F (s, x') = 0 := by
      have hη_eq : ∫ s in a₀..b₀, η s = 1 := by
        rw [intervalIntegral.integral_of_le (hab 0).le,
          setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a₀ b₀) fun s hs ↦
            image_eq_zero_of_notMem_tsupport fun hm ↦ hs ⟨(hη_box hm).1, (hη_box hm).2.le⟩, hη_int]
      have hG_i : IntervalIntegrable (fun s ↦ G (s, x')) volume a₀ b₀ :=
        (hG.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a₀ b₀
      have hη_i : IntervalIntegrable (fun s ↦ h x' * η s) volume a₀ b₀ :=
        (continuous_const.mul hη_smooth.continuous).intervalIntegrable a₀ b₀
      change ∫ s in a₀..b₀, G (s, x') - h x' * η s = 0
      rw [intervalIntegral.integral_sub (f := fun s ↦ G (s, x'))
        (g := fun s ↦ h x' * η s) hG_i hη_i,
        intervalIntegral.integral_const_mul, hη_eq, mul_one, sub_self]
    have hu₀_supp :
        support (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦ u₀ p.1 p.2) ⊆ Icc a₁ b₁ ×ˢ Kx := by
      intro ⟨t, x'⟩ ht; by_contra hnot; apply ht
      rcases not_and_or.1 hnot with ht_not | hx'_not
      · rcases lt_or_ge t a₁ with hlt | hle
        · dsimp only [u₀]
          rw [intervalIntegral.integral_congr fun s hs ↦ hF_zero_Kt fun hm ↦ ?_,
            intervalIntegral.integral_zero]
          have hs_le : s ≤ max a₀ t := by
            rw [mem_uIcc] at hs
            exact hs.elim (·.2.trans (le_max_right _ _)) (·.2.trans (le_max_left _ _))
          linarith [(hKt_Icc hm).1, max_lt ha₁ hlt]
        · have hgt : b₁ < t := by by_contra hle'; exact ht_not ⟨hle, not_lt.1 hle'⟩
          dsimp only [u₀]
          have hFc : Continuous (fun s ↦ F (s, x')) :=
            hF_smooth.continuous.comp (continuous_id.prodMk continuous_const)
          rw [← intervalIntegral.integral_add_adjacent_intervals (f := fun s ↦ F (s, x'))
            (hFc.intervalIntegrable a₀ b₀) (hFc.intervalIntegrable b₀ t),
            hF_int_ab, zero_add, intervalIntegral.integral_congr fun s hs ↦ hF_zero_Kt fun hm ↦ ?_,
            intervalIntegral.integral_zero]
          have hs_gt : min b₀ t ≤ s := by
            rw [mem_uIcc] at hs
            exact hs.elim ((min_le_left _ _).trans ·.1) ((min_le_right _ _).trans ·.1)
          linarith [(hKt_Icc hm).2, lt_min hb₁ hgt]
      · have hF0 (s : ℝ) : F (s, x') = 0 := by
          simp [F, image_eq_zero_of_notMem_tsupport fun hm ↦ hx'_not ⟨(s, x'), hm, rfl⟩,
            image_eq_zero_of_notMem_tsupport fun hm ↦ hx'_not (hh_tsupp hm)]
        dsimp only [u₀]
        rw [intervalIntegral.integral_congr fun s _ ↦ hF0 s, intervalIntegral.integral_zero]
    let v : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) := fun x ↦
      e.symm (u₀ (x 0) (e x).2, η (x 0) • v' (e x).2)
    have hv_smooth : ContDiff ℝ ∞ v :=
      e.symm.contDiff.comp ((hu₀_smooth.comp ((contDiff_fst.comp e.contDiff).prodMk
        (contDiff_snd.comp e.contDiff))).prodMk ((hη_smooth.comp
          (contDiff_fst.comp e.contDiff)).smul (hv'_smooth.comp (contDiff_snd.comp e.contDiff))))
    let Kbox : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
      e.symm '' ((Icc a₁ b₁ ∪ tsupport η) ×ˢ (Kx ∪ tsupport v'))
    have hKbox_cpt : IsCompact Kbox :=
      ((isCompact_Icc.union hη_cpt.isCompact).prod (hKx_cpt.union hv'_cpt.isCompact)).image
        e.symm.continuous
    have hv_tsupp : tsupport v ⊆ Kbox := by
      refine closure_minimal (fun x hx ↦ ⟨e x, ⟨?_, ?_⟩, e.symm_apply_apply x⟩) hKbox_cpt.isClosed
      · by_contra hnot
        have hu0 : u₀ (x 0) (e x).2 = 0 := by_contra fun hne ↦ hnot (Or.inl (hu₀_supp hne).1)
        have hη0 : η (x 0) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (Or.inr hm)
        exact hx (by simp only [v, hu0, hη0, zero_smul]; exact map_zero e.symm)
      · by_contra hnot
        have hu0 : u₀ (x 0) (e x).2 = 0 := by_contra fun hne ↦ hnot (Or.inl (hu₀_supp hne).2)
        have hv'0 : v' (e x).2 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (Or.inr hm)
        exact hx (by simp only [v, hu0, hv'0, smul_zero]; exact map_zero e.symm)
    have hv_box : tsupport v ⊆ {x | ∀ i, x i ∈ Ioo (a i) (b i)} := fun x hx i ↦ by
      rcases hv_tsupp hx with ⟨p, ⟨ht, hx'⟩, rfl⟩
      exact Fin.cases (ht.elim (fun h ↦ ⟨ha₁.trans_le h.1, h.2.trans_lt hb₁⟩) (hη_box ·))
        (fun j ↦ hx'.elim (hKx_sub · j) (hv'_box · j)) i
    refine ⟨v, hv_smooth, hKbox_cpt.of_isClosed_subset isClosed_closure hv_tsupp,
      hv_box, fun x ↦ ?_⟩
    have hv_diff : Differentiable ℝ v := hv_smooth.differentiable (by simp)
    have hdiv0 : fderiv ℝ (fun y ↦ v y 0) x (EuclideanSpace.single 0 1) =
        g x - h (e x).2 * η (x 0) := by
      refine (hasDerivAt_coord_apply_single hv_diff x 0).unique ?_
      rw [show (fun t : ℝ ↦ v (x + t • EuclideanSpace.single 0 1) 0) = fun t ↦ u₀ (x 0 + t) (e x).2
        from funext fun t ↦ by
          have hs := splitZeroEquiv_apply_add_smul_single_zero k x t
          change ((e.symm _)) 0 = _
          rw [show (x + t • EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) 0 = x 0 + t by simp,
            show (e (x + t • EuclideanSpace.single (0 : Fin (k + 1)) 1)).2 = (e x).2 by
              simpa [e] using congrArg Prod.snd hs]; rfl]
      have hFc : Continuous fun s : ℝ ↦ F (s, (e x).2) :=
        hF_smooth.continuous.comp (continuous_id.prodMk continuous_const)
      have hftc : HasDerivAt (fun s ↦ ∫ r in a₀..s, F (r, (e x).2)) (F (x 0, (e x).2)) (x 0) :=
        intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable _ _)
          (hFc.stronglyMeasurableAtFilter _ _) hFc.continuousAt
      have hgx : g (e.symm (x 0, (e x).2)) = g x := congrArg g (e.symm_apply_apply x)
      simpa [u₀, F, G, hgx, Function.comp_def] using
        hftc.comp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_add (x 0)) (add_zero _).symm
    have hdiv_succ (j : Fin k) :
        fderiv ℝ (fun y ↦ v y j.succ) x (EuclideanSpace.single j.succ 1) =
          η (x 0) * fderiv ℝ (fun y' ↦ v' y' j) (e x).2 (EuclideanSpace.single j 1) := by
      refine (hasDerivAt_coord_apply_single hv_diff x j.succ).unique ?_
      rw [show (fun t : ℝ ↦ v (x + t • EuclideanSpace.single j.succ 1) j.succ) =
          fun t ↦ η (x 0) * v' ((e x).2 + t • EuclideanSpace.single j 1) j from funext fun t ↦ by
            have hs := splitZeroEquiv_apply_add_smul_single_succ k x j t
            change ((e.symm _)) j.succ = _
            rw [show (x + t • EuclideanSpace.single j.succ (1 : ℝ)) 0 = x 0 by simp,
              show (e (x + t • EuclideanSpace.single j.succ 1)).2 =
                (e x).2 + t • EuclideanSpace.single j 1 by
                simpa [e] using congrArg Prod.snd hs]; rfl]
      exact (hasDerivAt_coord_apply_single (hv'_smooth.differentiable (by simp))
        (e x).2 j).const_mul (η (x 0))
    rw [Fin.sum_univ_succ, hdiv0]
    simp_rw [hdiv_succ, ← Finset.mul_sum, hv'_div (e x).2]
    ring

end DivergenceBox

section DivergenceDomain

private abbrev openBox {n : ℕ} (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Ioo (a i) (b i)}

private def boxOverlapGraph {n M : ℕ} (U : Fin M → Set (EuclideanSpace ℝ (Fin n))) :
    SimpleGraph (Fin M) where
  Adj j k := j ≠ k ∧ (U j ∩ U k).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem isOpen_openBox {n : ℕ} (a b : Fin n → ℝ) : IsOpen (openBox a b) := by
  rw [show openBox a b = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Ioo (a i) (b i)
    by ext x; simp [openBox]]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

private theorem hasCompactSupport_finset_sum {X Y ι : Type*} [TopologicalSpace X]
    [AddCommMonoid Y] (s : Finset ι) {f : ι → X → Y} (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact HasCompactSupport.zero
  | @insert i s his ih =>
    rw [show (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x from
      funext fun x ↦ Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem tsupport_finset_sum_subset {X Y ι : Type*} [TopologicalSpace X]
    [AddCommMonoid Y] (s : Finset ι) (f : ι → X → Y) :
    tsupport (fun x ↦ ∑ i ∈ s, f i x) ⊆ ⋃ i ∈ s, tsupport (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [show (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x from
      funext fun x ↦ Finset.sum_insert his]
    exact (tsupport_add _ _).trans (union_subset
      (subset_biUnion_of_mem (u := fun k ↦ tsupport (f k)) (Finset.mem_insert_self i s))
      (ih.trans (iUnion₂_mono' fun j hj ↦ ⟨j, Finset.mem_insert_of_mem hj, Subset.rfl⟩)))

private theorem exists_openBox_subset_of_isOpen {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧ x ∈ openBox a b ∧ openBox a b ⊆ Ω := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  let δ : ℝ := r / ((n : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  refine ⟨fun i ↦ x i - δ, fun i ↦ x i + δ, fun _ ↦ by linarith,
    fun _ ↦ ⟨by linarith, by linarith⟩, fun y hy ↦ hball ?_⟩
  rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  refine (Real.sqrt_lt' hr).2 ?_
  have hterm (i : Fin n) : ‖(y - x) i‖ ^ 2 ≤ δ ^ 2 := by
    have habs : |y i - x i| ≤ δ := abs_le.mpr ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
    simpa [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using
      sq_le_sq' (by linarith [abs_nonneg (y i - x i)]) habs
  have hsum : ∑ i : Fin n, ‖(y - x) i‖ ^ 2 ≤ (n : ℝ) * δ ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp)
  have hlt : (n : ℝ) * δ ^ 2 < ((n : ℝ) + 1) ^ 2 * δ ^ 2 :=
    mul_lt_mul_of_pos_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (sq_pos_of_pos hδ)
  have hr2 : ((n : ℝ) + 1) ^ 2 * δ ^ 2 = r ^ 2 := by dsimp only [δ]; field_simp
  linarith

private theorem exists_contDiff_unit_integral_subset_isOpen {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ U ∧ (∀ x, 0 ≤ ψ x) ∧ ∫ x, ψ x = 1 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  let ρ : ContDiffBump x₀ :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  refine ⟨ρ.normed volume, ρ.contDiff_normed, ρ.hasCompactSupport_normed, fun y hy ↦ ?_,
    ρ.nonneg_normed, ρ.integral_normed⟩
  rw [ρ.tsupport_normed_eq] at hy
  exact hball ((mem_closedBall.1 hy).trans_lt (by dsimp only [ρ]; linarith))

private theorem induWalk_reachable_of_support {V : Type*} (G : SimpleGraph V) (S : Set V)
    {u v : V} (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ S) {q : V} (hq : q ∈ p.support) :
    (G.induce S).Reachable ⟨u, hp u p.start_mem_support⟩ ⟨q, hp q hq⟩ := by
  induction p with
  | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq; subst hq; rfl
  | @cons u w v hadj q' ih =>
    rcases List.mem_cons.1 (by simpa using hq) with rfl | hq'
    · exact SimpleGraph.Reachable.refl _
    · have hp' : ∀ z ∈ q'.support, z ∈ S := fun z hz ↦ hp z (List.mem_cons_of_mem u hz)
      have hadj' : (G.induce S).Adj ⟨u, hp u List.mem_cons_self⟩
          ⟨w, hp w (List.mem_cons_of_mem u q'.start_mem_support)⟩ := SimpleGraph.induce_adj.2 hadj
      exact SimpleGraph.Reachable.trans ⟨SimpleGraph.Walk.cons hadj' .nil⟩ (ih hp' hq')

private theorem exists_connected_openBox_cover {n : ℕ}
    {Ω K : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hKne : K.Nonempty) :
    ∃ (M : ℕ) (_ : 0 < M) (a b : Fin M → Fin n → ℝ),
      (∀ j i, a j i < b j i) ∧ (∀ j, openBox (a j) (b j) ⊆ Ω) ∧
      (K ⊆ ⋃ j, openBox (a j) (b j)) ∧
      (boxOverlapGraph (fun j ↦ openBox (a j) (b j))).Connected := by
  let BoxData := {p : (Fin n → ℝ) × (Fin n → ℝ) // (∀ i, p.1 i < p.2 i) ∧ openBox p.1 p.2 ⊆ Ω}
  let G : SimpleGraph BoxData :=
    { Adj := fun p q ↦ p ≠ q ∧ (openBox p.val.1 p.val.2 ∩ openBox q.val.1 q.val.2).Nonempty
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, inter_comm _ _ ▸ h.2⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  obtain ⟨x₀, hx₀K⟩ := hKne
  obtain ⟨a₀, b₀, hab₀, hx₀B, hB₀Ω⟩ := exists_openBox_subset_of_isOpen hΩ (hKΩ hx₀K)
  let p₀ : BoxData := ⟨(a₀, b₀), hab₀, hB₀Ω⟩
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ p : {p : BoxData // G.Reachable p₀ p}, openBox p.val.val.1 p.val.val.2
  have hU_open : IsOpen U := isOpen_iUnion fun _ ↦ isOpen_openBox _ _
  have hx₀U : x₀ ∈ U := mem_iUnion.2 ⟨⟨p₀, SimpleGraph.Reachable.refl p₀⟩, hx₀B⟩
  have hdiff_open : IsOpen (Ω \ U) := by
    rw [isOpen_iff_forall_mem_open]; intro y ⟨hyΩ, hyU⟩
    obtain ⟨ay, by_, hay, hyB, hByΩ⟩ := exists_openBox_subset_of_isOpen hΩ hyΩ
    let q : BoxData := ⟨(ay, by_), hay, hByΩ⟩
    refine ⟨openBox ay by_, fun z hzB ↦ ⟨hByΩ hzB, fun hzU ↦ ?_⟩, isOpen_openBox _ _, hyB⟩
    rcases mem_iUnion.1 hzU with ⟨⟨p, hp⟩, hzp⟩
    have hreach_q : G.Reachable p₀ q := by
      by_cases hpq : p = q
      · subst hpq; exact hp
      · exact hp.trans ⟨SimpleGraph.Walk.cons ⟨hpq, ⟨z, hzp, hzB⟩⟩ .nil⟩
    exact hyU (mem_iUnion.2 ⟨⟨q, hreach_q⟩, hyB⟩)
  have hΩU : Ω ⊆ U := fun y hyΩ ↦ by_contra fun hyU ↦ by
    obtain ⟨_, _, hz⟩ := hΩc U (Ω \ U) hU_open hdiff_open
      (fun z _ ↦ by by_cases hzU : z ∈ U <;> tauto) ⟨x₀, hKΩ hx₀K, hx₀U⟩ ⟨y, hyΩ, hyΩ, hyU⟩
    exact hz.2.2 hz.1
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun p : {p : BoxData // G.Reachable p₀ p} ↦ openBox p.val.val.1 p.val.val.2)
    (fun p ↦ isOpen_openBox p.val.val.1 p.val.val.2) (hKΩ.trans hΩU)
  classical
  let w : ∀ p : {p : BoxData // G.Reachable p₀ p}, G.Walk p₀ p.val := fun p ↦ p.property.some
  let V : Finset BoxData := insert p₀ (s.biUnion fun p ↦ (w p).support.toFinset)
  have hp₀V : p₀ ∈ V := Finset.mem_insert_self _ _
  have hM : 0 < V.card := Finset.card_pos.mpr ⟨p₀, hp₀V⟩
  let e : V ≃ Fin V.card := Fintype.equivFinOfCardEq (Fintype.card_coe V)
  let a : Fin V.card → Fin n → ℝ := fun j ↦ (e.symm j).val.val.1
  let b : Fin V.card → Fin n → ℝ := fun j ↦ (e.symm j).val.val.2
  refine ⟨V.card, hM, a, b, fun j i ↦ (e.symm j).val.property.1 i, fun j ↦
      (e.symm j).val.property.2, ?_, ?_⟩
  · intro x hx; rcases mem_iUnion₂.1 (hs hx) with ⟨p, hps, hxp⟩
    have hpV : p.val ∈ V := Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨p, hps, List.mem_toFinset.2 (w p).end_mem_support⟩)
    exact mem_iUnion.2 ⟨e ⟨p.val, hpV⟩, by simpa [a, b] using hxp⟩
  · have hreachV (q : V) : (G.induce (V : Set BoxData)).Reachable ⟨p₀, hp₀V⟩ q := by
      rcases Finset.mem_insert.1 q.property with hqp | hqs
      · rw [show q = ⟨p₀, hp₀V⟩ from Subtype.ext hqp]
      · rcases Finset.mem_biUnion.1 hqs with ⟨p, hps, hqsupp⟩
        exact induWalk_reachable_of_support G (V : Set BoxData) (w p)
          (fun z hz ↦ Finset.mem_insert_of_mem
            (Finset.mem_biUnion.2 ⟨p, hps, List.mem_toFinset.2 hz⟩)) (List.mem_toFinset.1 hqsupp)
    have hmap : ∀ {u v : V}, (G.induce (V : Set BoxData)).Adj u v →
        (boxOverlapGraph (fun j ↦ openBox (a j) (b j))).Adj (e u) (e v) := fun huv ↦
      ⟨fun heq ↦ huv.1 (congrArg Subtype.val (e.injective heq)), by simpa [a, b] using huv.2⟩
    have : Nonempty (Fin V.card) := ⟨⟨0, hM⟩⟩
    let φ : G.induce (V : Set BoxData) →g boxOverlapGraph (fun j ↦ openBox (a j) (b j)) :=
      ⟨e, fun {_ _} h ↦ hmap h⟩
    exact ⟨fun j k ↦ by
      have hj := ((hreachV (e.symm j)).map φ).symm
      have hk := (hreachV (e.symm k)).map φ
      change (boxOverlapGraph fun j ↦ openBox (a j) (b j)).Reachable (e (e.symm j)) (e ⟨p₀, hp₀V⟩)
        at hj
      change (boxOverlapGraph fun j ↦ openBox (a j) (b j)).Reachable (e ⟨p₀, hp₀V⟩) (e (e.symm k))
        at hk
      rw [e.apply_symm_apply] at hj hk
      exact hj.trans hk⟩

private def walkTransfer {n M : ℕ} {G : SimpleGraph (Fin M)}
    (ψ : Fin M → Fin M → EuclideanSpace ℝ (Fin n) → ℝ) :
    ∀ {u v : Fin M}, G.Walk u v → Fin M → EuclideanSpace ℝ (Fin n) → ℝ
  | _, _, .nil => fun _ _ ↦ 0
  | u, _, .cons (v := w) _ q => fun j x ↦
      (if j = u then -ψ u w x else 0) + (if j = w then ψ u w x else 0) + walkTransfer ψ q j x

private theorem contDiff_walkTransfer {n M : ℕ} {G : SimpleGraph (Fin M)}
    {ψ : Fin M → Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ∀ u v, ContDiff ℝ ∞ (ψ u v)) {u v : Fin M} (p : G.Walk u v) (j : Fin M) :
    ContDiff ℝ ∞ (walkTransfer ψ p j) := by
  induction p with
  | nil => exact contDiff_const
  | cons _ _ ih =>
    exact ((ContDiff.add (by split_ifs <;> [exact (hψ _ _).neg; exact contDiff_const])
      (by split_ifs <;> [exact hψ _ _; exact contDiff_const])).add ih)

private theorem hasCompactSupport_walkTransfer {n M : ℕ} {G : SimpleGraph (Fin M)}
    {ψ : Fin M → Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ∀ u v, HasCompactSupport (ψ u v)) {u v : Fin M} (p : G.Walk u v) (j : Fin M) :
    HasCompactSupport (walkTransfer ψ p j) := by
  induction p with
  | nil => exact HasCompactSupport.zero
  | cons _ _ ih =>
    exact ((HasCompactSupport.add
      (by split_ifs <;> [exact (hψ _ _).neg; exact HasCompactSupport.zero])
      (by split_ifs <;> [exact hψ _ _; exact HasCompactSupport.zero])).add ih)

private theorem tsupport_walkTransfer_subset {n M : ℕ} {G : SimpleGraph (Fin M)}
    {U : Fin M → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : Fin M → Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ∀ u v, G.Adj u v → tsupport (ψ u v) ⊆ U u ∩ U v)
    {u v : Fin M} (p : G.Walk u v) (j : Fin M) :
    tsupport (walkTransfer ψ p j) ⊆ U j := by
  induction p with
  | nil => simp [walkTransfer]
  | @cons u w v h q ih =>
    have h1 : tsupport (fun x ↦ if j = u then -ψ u w x else 0) ⊆ U j := by
      split_ifs with hju
      · subst hju; exact (tsupport_neg (ψ j w)).subset.trans ((hψ j w h).trans inter_subset_left)
      · simp
    have h2 : tsupport (fun x ↦ if j = w then ψ u w x else 0) ⊆ U j := by
      split_ifs with hjw
      · subst hjw; exact (hψ u j h).trans inter_subset_right
      · simp
    exact (tsupport_add _ _).trans (union_subset ((tsupport_add _ _).trans (union_subset h1 h2)) ih)

private theorem sum_walkTransfer_eq_zero {n M : ℕ} {G : SimpleGraph (Fin M)}
    (ψ : Fin M → Fin M → EuclideanSpace ℝ (Fin n) → ℝ)
    {u v : Fin M} (p : G.Walk u v) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin M, walkTransfer ψ p j x = 0 := by
  induction p with
  | nil => simp [walkTransfer]
  | cons _ q ih =>
    simp only [walkTransfer, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    linarith [ih]

private theorem integral_walkTransfer {n M : ℕ} {G : SimpleGraph (Fin M)}
    {ψ : Fin M → Fin M → EuclideanSpace ℝ (Fin n) → ℝ}
    (hψc : ∀ u v, ContDiff ℝ ∞ (ψ u v)) (hψk : ∀ u v, HasCompactSupport (ψ u v))
    (hψi : ∀ u v, G.Adj u v → ∫ x, ψ u v x = 1)
    {u v : Fin M} (p : G.Walk u v) (j : Fin M) :
    ∫ x, walkTransfer ψ p j x = (if j = v then (1 : ℝ) else 0) - (if j = u then 1 else 0) := by
  induction p with
  | nil => simp [walkTransfer]
  | @cons u w v h q ih =>
    let f₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if j = u then -ψ u w x else 0
    let f₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if j = w then ψ u w x else 0
    have hint1 : Integrable f₁ := by
      dsimp only [f₁]; split_ifs
      · exact ((hψc u w).continuous.integrable_of_hasCompactSupport (hψk u w)).neg
      · exact integrable_zero _ _ _
    have hint2 : Integrable f₂ := by
      dsimp only [f₂]; split_ifs
      · exact (hψc u w).continuous.integrable_of_hasCompactSupport (hψk u w)
      · exact integrable_zero _ _ _
    have hintq : Integrable (walkTransfer ψ q j) :=
      ((contDiff_walkTransfer hψc q j).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_walkTransfer hψk q j)
    change ∫ x, (f₁ x + f₂ x) + walkTransfer ψ q j x = _
    rw [integral_add (f := fun x ↦ f₁ x + f₂ x) (hint1.add hint2) hintq,
      integral_add hint1 hint2, ih]
    have hi1 : ∫ x, f₁ x = if j = u then -1 else 0 := by
      dsimp only [f₁]; split_ifs
      · simp [integral_neg, hψi u w h]
      · simp
    have hi2 : ∫ x, f₂ x = if j = w then 1 else 0 := by
      dsimp only [f₂]; split_ifs
      · exact hψi u w h
      · simp
    rw [hi1, hi2]; split_ifs <;> ring

/-- **Compactly supported smooth divergence lemma on connected open domains.** Let
`Ω ⊆ EuclideanSpace ℝ (Fin n)` be open and preconnected, and let `g : EuclideanSpace ℝ (Fin n) → ℝ`
be smooth and compactly supported inside `Ω` with `∫ x in Ω, g x = 0`. Then there exists a
smooth vector field `v` compactly supported inside `Ω` whose divergence equals `g` everywhere. -/
theorem exists_contDiff_hasCompactSupport_divergence_eq {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ Ω) (hgi : ∫ x in Ω, g x = 0) :
    ∃ v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ Ω ∧
      ∀ x, (∑ i : Fin n, fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single i 1)) = g x := by
  rcases (tsupport g).eq_empty_or_nonempty with hte | htne
  · exact ⟨0, contDiff_const, HasCompactSupport.zero, by simp, fun x ↦ by
      simp [image_eq_zero_of_notMem_tsupport (by rw [hte]; exact notMem_empty x)]⟩
  obtain ⟨M, hM, a, b, hab, hBΩ, hcov, hconn⟩ :=
    exists_connected_openBox_cover hΩ hΩc hgc.isCompact hgs htne
  let U : Fin M → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦ openBox (a j) (b j)
  let G : SimpleGraph (Fin M) := boxOverlapGraph U
  obtain ⟨ρ, hρsub⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    (isClosed_tsupport g) U (fun j ↦ isOpen_openBox (a j) (b j)) hcov
  have hρ_smooth (j : Fin M) : ContDiff ℝ ∞ (fun x ↦ ρ j x) :=
    contMDiff_iff_contDiff.1 (ρ j).contMDiff
  have hg_sum (x : EuclideanSpace ℝ (Fin n)) : ∑ j : Fin M, ρ j x * g x = g x := by
    by_cases hx : x ∈ tsupport g
    · have h1 := ρ.sum_eq_one hx; rw [finsum_eq_sum_of_fintype] at h1
      rw [← Finset.sum_mul, h1, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hg_int : ∫ x, g x = 0 := by
    rwa [← setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hgs hmem)]
  let c : Fin M → ℝ := fun j ↦ ∫ x, ρ j x * g x
  have hc_sum : ∑ j : Fin M, c j = 0 := by
    dsimp only [c]
    rw [← integral_finsetSum (f := fun j x ↦ ρ j x * g x) Finset.univ fun j _ ↦
      ((hρ_smooth j).continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left]
    simp_rw [hg_sum, hg_int]
  classical
  let hψ_ex (j k : Fin M) (h : G.Adj j k) := exists_contDiff_unit_integral_subset_isOpen
    ((isOpen_openBox (a j) (b j)).inter (isOpen_openBox (a k) (b k))) h.2
  let ψ : Fin M → Fin M → EuclideanSpace ℝ (Fin n) → ℝ := fun j k ↦
    if h : G.Adj j k then (hψ_ex j k h).choose else 0
  have hψ_smooth (j k : Fin M) : ContDiff ℝ ∞ (ψ j k) := by
    dsimp only [ψ]; split_ifs with h
    · exact (hψ_ex j k h).choose_spec.1
    · exact contDiff_const
  have hψ_cpt (j k : Fin M) : HasCompactSupport (ψ j k) := by
    dsimp only [ψ]; split_ifs with h
    · exact (hψ_ex j k h).choose_spec.2.1
    · exact HasCompactSupport.zero
  have hψ_supp (j k : Fin M) (h : G.Adj j k) : tsupport (ψ j k) ⊆ U j ∩ U k := by
    dsimp only [ψ]; simp only [h, ↓reduceDIte]; exact (hψ_ex j k h).choose_spec.2.2.1
  have hψ_int (j k : Fin M) (h : G.Adj j k) : ∫ x, ψ j k x = 1 := by
    dsimp only [ψ]; simp only [h, ↓reduceDIte]; exact (hψ_ex j k h).choose_spec.2.2.2.2
  let u₀ : Fin M := ⟨0, hM⟩
  let p : ∀ k : Fin M, G.Walk k u₀ := fun k ↦ (hconn.preconnected k u₀).some
  let g' : Fin M → EuclideanSpace ℝ (Fin n) → ℝ := fun j x ↦
    ρ j x * g x + ∑ k : Fin M, c k • walkTransfer ψ (p k) j x
  have hg'_smooth (j : Fin M) : ContDiff ℝ ∞ (g' j) :=
    ((hρ_smooth j).mul hg).add (ContDiff.sum fun k _ ↦
      (contDiff_walkTransfer hψ_smooth (p k) j).const_smul (c k))
  have hg'_cpt (j : Fin M) : HasCompactSupport (g' j) :=
    hgc.mul_left.add (hasCompactSupport_finset_sum Finset.univ fun k _ ↦
      (hasCompactSupport_walkTransfer hψ_cpt (p k) j).smul_left (f := fun _ ↦ c k))
  have hg'_supp (j : Fin M) : tsupport (g' j) ⊆ U j :=
    (tsupport_add _ _).trans (union_subset
      (fun _ hx ↦ hρsub j (tsupport_mul_subset_left (f := fun x ↦ ρ j x) (g := g) hx))
      ((tsupport_finset_sum_subset Finset.univ _).trans (iUnion₂_subset fun k _ _ hx ↦
        tsupport_walkTransfer_subset hψ_supp (p k) j
          (tsupport_smul_subset_right (fun _ ↦ c k) _ hx))))
  have hg'_int (j : Fin M) : ∫ x, g' j x = 0 := by
    have hint0 : Integrable (fun x ↦ ρ j x * g x) :=
      ((hρ_smooth j).continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
    have hintw (k : Fin M) : Integrable (fun x ↦ c k • walkTransfer ψ (p k) j x) :=
      ((contDiff_walkTransfer hψ_smooth (p k) j).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_walkTransfer hψ_cpt (p k) j)).smul (c k)
    change ∫ x, ρ j x * g x + ∑ k : Fin M, c k • walkTransfer ψ (p k) j x = 0
    rw [integral_add hint0 (integrable_finsetSum _ fun k _ ↦ hintw k),
      integral_finsetSum _ fun k _ ↦ hintw k]
    simp_rw [integral_smul, smul_eq_mul, integral_walkTransfer hψ_smooth hψ_cpt hψ_int (p _) j]
    change c j + ∑ k : Fin M, c k *
      ((if j = u₀ then (1 : ℝ) else 0) - (if j = k then 1 else 0)) = 0
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc_sum, zero_mul, zero_sub]
    have hsum_k : ∑ k : Fin M, c k * (if j = k then (1 : ℝ) else 0) = c j := by
      simp [Finset.sum_ite_eq]
    rw [hsum_k]; ring
  choose v hv_smooth hv_cpt hv_box hv_div using fun j : Fin M ↦
    exists_contDiff_hasCompactSupport_divergence_eq_box (a j) (b j) (hab j)
      (hg'_smooth j) (hg'_cpt j) (hg'_supp j) (hg'_int j)
  refine ⟨fun x ↦ ∑ j : Fin M, v j x, ContDiff.sum fun j _ ↦ hv_smooth j,
    hasCompactSupport_finset_sum Finset.univ fun j _ ↦ hv_cpt j,
    (tsupport_finset_sum_subset Finset.univ _).trans
      (iUnion₂_subset fun j _ ↦ (hv_box j).trans (hBΩ j)), fun x ↦ ?_⟩
  have hsum_apply (i : Fin n) :
      fderiv ℝ (fun y ↦ (∑ j : Fin M, v j y) i) x (EuclideanSpace.single i 1) =
        ∑ j : Fin M, fderiv ℝ (fun y ↦ v j y i) x (EuclideanSpace.single i 1) := by
    let pᵢ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
    have hcoord : HasFDerivAt (fun y ↦ ∑ j : Fin M, pᵢ (v j y))
        (∑ j : Fin M, fderiv ℝ (fun y ↦ pᵢ (v j y)) x) x :=
      HasFDerivAt.fun_sum fun j _ ↦ (pᵢ.differentiableAt.comp x
        ((hv_smooth j).differentiable (by simp) x)).hasFDerivAt
    rw [show (fun y ↦ (∑ j : Fin M, v j y) i) = fun y ↦ ∑ j : Fin M, pᵢ (v j y) from
      funext fun y ↦ by simp [pᵢ], hcoord.fderiv, FunLike.coe_sum, Finset.sum_apply]
    rfl
  simp_rw [hsum_apply]
  rw [Finset.sum_comm]
  simp_rw [hv_div]
  calc ∑ j : Fin M, g' j x
      = (∑ j : Fin M, ρ j x * g x) +
          ∑ k : Fin M, c k * ∑ j : Fin M, walkTransfer ψ (p k) j x := by
          simp only [g', Finset.sum_add_distrib]
          rw [Finset.sum_comm]; simp_rw [smul_eq_mul, Finset.mul_sum]
    _ = g x := by
        simp_rw [sum_walkTransfer_eq_zero, mul_zero, Finset.sum_const_zero, add_zero, hg_sum]

end DivergenceDomain

section DacorognaMoserSmooth

open scoped Matrix.Norms.Operator

private abbrev euclBasis (n : ℕ) : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

private def clmToMatrix (n : ℕ)
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (euclBasis n) (euclBasis n) T.toLinearMap

private theorem norm_clmToMatrix_le {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ‖clmToMatrix n T‖ ≤ (n : ℝ) * ‖T‖ := by
  have hle (i j : Fin n) : ‖clmToMatrix n T i j‖₊ ≤ ‖T‖₊ := by
    have hentry : clmToMatrix n T i j = T (EuclideanSpace.single j 1) i := by
      simp [clmToMatrix, LinearMap.toMatrix_apply, euclBasis, EuclideanSpace.basisFun_apply]
    rw [hentry]
    calc ‖T (EuclideanSpace.single j 1) i‖₊
        ≤ ‖T (EuclideanSpace.single j 1)‖₊ := PiLp.nnNorm_apply_le _ i
      _ ≤ ‖T‖₊ * ‖EuclideanSpace.single j (1 : ℝ)‖₊ := T.le_opNNNorm _
      _ ≤ ‖T‖₊ * 1 := by gcongr; rw [EuclideanSpace.single, PiLp.nnNorm_single, nnNorm_one]
      _ = ‖T‖₊ := mul_one _
  have hnn : ‖clmToMatrix n T‖₊ ≤ (n : ℝ≥0) * ‖T‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact Finset.sup_le fun i _ ↦ (Finset.sum_le_sum fun j _ ↦ hle i j).trans_eq (by simp)
  exact_mod_cast hnn

private theorem hasDerivAt_det_clm_of_mul_left {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {X : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hX : HasDerivAt X (A.comp (X t)) t) :
    HasDerivAt (fun s ↦ (clmToMatrix n (X s)).det)
      ((clmToMatrix n A).trace * (clmToMatrix n (X t)).det) t := by
  rw [hasDerivAt_iff_tendsto] at hX
  have hbound : Tendsto (fun x' ↦ ((n : ℝ) + 1) *
      (‖x' - t‖⁻¹ * ‖X x' - X t - (x' - t) • A.comp (X t)‖)) (𝓝 t) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hX
  have htend : Tendsto (fun x' ↦ ‖x' - t‖⁻¹ * ‖clmToMatrix n (X x') - clmToMatrix n (X t) -
      (x' - t) • (clmToMatrix n A * clmToMatrix n (X t))‖) (𝓝 t) (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun x' ↦ ?_) hbound
    have hmat : clmToMatrix n (X x' - X t - (x' - t) • A.comp (X t)) =
        clmToMatrix n (X x') - clmToMatrix n (X t) -
          (x' - t) • (clmToMatrix n A * clmToMatrix n (X t)) := by
      simp only [clmToMatrix, ContinuousLinearMap.toLinearMap_sub,
        ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_comp,
        map_sub, map_smul, LinearMap.toMatrix_comp (euclBasis n) (euclBasis n)]
    rw [← hmat]
    calc ‖x' - t‖⁻¹ * ‖clmToMatrix n (X x' - X t - (x' - t) • A.comp (X t))‖
        ≤ ‖x' - t‖⁻¹ * ((n : ℝ) * ‖X x' - X t - (x' - t) • A.comp (X t)‖) := by
          gcongr; exact norm_clmToMatrix_le _
      _ ≤ ‖x' - t‖⁻¹ * (((n : ℝ) + 1) * ‖X x' - X t - (x' - t) • A.comp (X t)‖) := by
          gcongr; linarith
      _ = ((n : ℝ) + 1) * (‖x' - t‖⁻¹ * ‖X x' - X t - (x' - t) • A.comp (X t)‖) := by ring
  exact Matrix.hasDerivAt_det_of_mul_left (A := fun _ ↦ clmToMatrix n A)
    (hasDerivAt_iff_tendsto.2 htend)

private theorem clmToMatrix_trace_fderiv {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hv : Differentiable ℝ v)
    (x : EuclideanSpace ℝ (Fin n)) :
    (clmToMatrix n (fderiv ℝ v x)).trace =
      ∑ i : Fin n, fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single i 1) := by
  rw [clmToMatrix, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : euclBasis n i = EuclideanSpace.single i 1 := by
    simp [euclBasis, EuclideanSpace.basisFun_apply]
  let p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
  have hproj : HasFDerivAt (fun y ↦ p (v y)) (p.comp (fderiv ℝ v x)) x :=
    p.hasFDerivAt.comp x (hv x).hasFDerivAt
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hbi]
  change (fderiv ℝ v x (EuclideanSpace.single i 1)) i =
    fderiv ℝ (fun y ↦ p (v y)) x (EuclideanSpace.single i 1)
  rw [hproj.fderiv]; rfl

private theorem div_smul_eq {n : ℕ} {c : EuclideanSpace ℝ (Fin n) → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hc : Differentiable ℝ c) (hv : Differentiable ℝ v) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, fderiv ℝ (fun y ↦ (c y • v y) i) x (EuclideanSpace.single i 1)) =
      c x * (∑ i : Fin n, fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single i 1)) +
        fderiv ℝ c x (v x) := by
  have hterm (i : Fin n) :
      fderiv ℝ (fun y ↦ (c y • v y) i) x (EuclideanSpace.single i 1) =
        c x * fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single i 1) +
          v x i * fderiv ℝ c x (EuclideanSpace.single i 1) := by
    have hvi : DifferentiableAt ℝ (fun y ↦ v y i) x :=
      (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i :
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).differentiableAt.comp x (hv x)
    have hmul : HasFDerivAt (fun y ↦ c y * v y i)
        (c x • fderiv ℝ (fun y ↦ v y i) x + v x i • fderiv ℝ c x) x :=
      (hc x).hasFDerivAt.mul hvi.hasFDerivAt
    have heq : (fun y ↦ (c y • v y) i) = fun y ↦ c y * v y i := funext fun y ↦ by simp
    rw [heq, hmul.fderiv]; simp [smul_eq_mul]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  have hv_repr : ∑ i : Fin n, v x i • EuclideanSpace.single i (1 : ℝ) = v x := by
    simpa [euclBasis, EuclideanSpace.basisFun_apply] using (euclBasis n).sum_repr (v x)
  calc ∑ i : Fin n, v x i * fderiv ℝ c x (EuclideanSpace.single i 1)
      = ∑ i : Fin n, fderiv ℝ c x (v x i • EuclideanSpace.single i 1) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    _ = fderiv ℝ c x (∑ i : Fin n, v x i • EuclideanSpace.single i 1) := by rw [← map_sum]
    _ = fderiv ℝ c x (v x) := by rw [hv_repr]

private theorem exists_bounds_of_contDiff_eq_one_outside_compact {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) (hf_pos : ∀ x, 0 < f x)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hf_one : ∀ x ∉ K, f x = 1) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ 1 ∧ 1 ≤ M ∧ ∀ x, m ≤ f x ∧ f x ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, 1, zero_lt_one, le_rfl, le_rfl, fun x ↦ by
      rw [hf_one x (notMem_empty x)]; exact ⟨le_rfl, le_rfl⟩⟩
  · obtain ⟨x₁, _, hx₁⟩ := hK.exists_isMinOn hKne hf.continuousOn
    obtain ⟨x₂, _, hx₂⟩ := hK.exists_isMaxOn hKne hf.continuousOn
    refine ⟨min 1 (f x₁), max 1 (f x₂), lt_min zero_lt_one (hf_pos x₁), min_le_left _ _,
      le_max_left _ _, fun x ↦ ?_⟩
    by_cases hx : x ∈ K
    · exact ⟨(min_le_right _ _).trans (hx₁ hx), (hx₂ hx).trans (le_max_right _ _)⟩
    · rw [hf_one x hx]; exact ⟨min_le_left _ _, le_max_left _ _⟩

private theorem contDiff_moser_density_pos {m M : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (h1M : 1 ≤ M)
    {t f : ℝ} (ht : t ∈ Ioo (-(m / (2 * (M + 1)))) (1 + m / (2 * (M + 1))))
    (hfm : m ≤ f) (hfM : f ≤ M) : min ((1 : ℝ) / 2) (m / 2) ≤ (1 - t) + t * f := by
  let δ : ℝ := m / (2 * (M + 1))
  change t ∈ Ioo (-δ) (1 + δ) at ht
  have hδM : δ * M ≤ 1 / 2 :=
    (show δ * M = (m / 2) * (M / (M + 1)) by dsimp only [δ]; field_simp).symm ▸
      (mul_le_mul (by linarith) ((div_le_one (by linarith)).2 (by linarith))
        (by positivity) (by positivity)).trans_eq (mul_one _)
  have hδm : δ ≤ m / 2 :=
    (show δ = (m / 2) / (M + 1) by dsimp only [δ]; field_simp).symm ▸
      (div_le_div_of_nonneg_left (by positivity) zero_lt_one (by linarith)).trans_eq (div_one _)
  have hmin1 : min ((1 : ℝ) / 2) (m / 2) ≤ 1 / 2 := min_le_left _ _
  have hmin2 : min ((1 : ℝ) / 2) (m / 2) ≤ m / 2 := min_le_right _ _
  rcases le_total t 0 with ht0 | ht0
  · have h1 : (1 - t) + t * f ≥ 1 + t * M := by nlinarith
    have h2 : -(δ * M) ≤ t * M := by
      simpa [neg_mul] using mul_le_mul_of_nonneg_right ht.1.le (by linarith)
    linarith
  · rcases le_total t 1 with ht1 | ht1
    · have h1 : (1 - t) + t * f ≥ (1 - t) + t * m := by nlinarith
      have h2 : 0 ≤ (1 - t) * (1 - m) := mul_nonneg (by linarith) (by linarith)
      linarith
    · have h1 : (1 - t) + t * f ≥ (1 - t) + t * m := by nlinarith
      have h2 : (t - 1) * (1 - m) ≤ δ * 1 :=
        mul_le_mul (by linarith [ht.2]) (by linarith) (by linarith) (by positivity)
      linarith

private theorem moser_flow_det_identity {n : ℕ}
    {ftilde : EuclideanSpace ℝ (Fin n) → ℝ} (hft_smooth : ContDiff ℝ ∞ ftilde)
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hv_smooth : ContDiff ℝ ∞ v)
    (hv_div : ∀ x, (∑ i : Fin n, fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single i 1)) =
      ftilde x - 1)
    {w : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Cw : ℝ≥0}
    (hSusp_lip : LipschitzWith Cw (TauCeti.timeDependentSuspension w))
    (hw_smooth1 : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ w p.1 p.2))
    (hu_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, (1 - t) + t * ftilde z ≠ 0)
    (hw_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, w t z = -((1 - t) + t * ftilde z)⁻¹ • v z)
    (y : EuclideanSpace ℝ (Fin n)) :
    LinearMap.det (fderiv ℝ (TauCeti.timeDependentFlow w hSusp_lip 1 0) y :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = ftilde y := by
  let u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t z ↦ (1 - t) + t * ftilde z
  let x : EuclideanSpace ℝ (Fin n) := TauCeti.timeDependentFlow w hSusp_lip 1 0 y
  have hxy : TauCeti.timeDependentFlow w hSusp_lip 0 1 x = y :=
    TauCeti.leftInverse_timeDependentFlow w hSusp_lip 1 0 y
  let z : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ TauCeti.timeDependentFlow w hSusp_lip 0 t x
  let X : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦
    clmToMatrix n (fderiv ℝ (TauCeti.timeDependentFlow w hSusp_lip 0 t) x)
  have hderiv_prod : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ u s (z s) * (X s).det) 0 t := by
    intro t ht; rw [uIcc_of_le zero_le_one] at ht
    have hut : u t (z t) ≠ 0 := hu_pos t ht (z t)
    have hz : HasDerivAt z (w t (z t)) t := TauCeti.hasDerivAt_timeDependentFlow w hSusp_lip 0 t x
    have hdet := hasDerivAt_det_clm_of_mul_left
      (TauCeti.hasDerivAt_fderiv_timeDependentFlow hSusp_lip hw_smooth1 0 t x)
    have hwt_diff : Differentiable ℝ (w t) :=
      (hw_smooth1.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
    have hft_diff : Differentiable ℝ ftilde := hft_smooth.differentiable (by simp)
    have hut_diff : Differentiable ℝ (u t) :=
      ((contDiff_const.sub contDiff_const).add
        (contDiff_const.mul hft_smooth)).differentiable (by simp)
    let c : EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ -(u t p)⁻¹
    have hc_fderiv : HasFDerivAt c (((u t (z t)) ^ 2)⁻¹ • fderiv ℝ (u t) (z t)) (z t) :=
      ((hasDerivAt_inv hut).comp_hasFDerivAt (z t)
        (hut_diff (z t)).hasFDerivAt).neg.congr_fderiv (by ext q; simp [smul_eq_mul])
    have hw_div : (clmToMatrix n (fderiv ℝ (w t) (z t))).trace =
        -(u t (z t))⁻¹ * (ftilde (z t) - 1) +
          ((u t (z t)) ^ 2)⁻¹ * fderiv ℝ (u t) (z t) (v (z t)) := by
      have hc_diff : Differentiable ℝ c := fun p ↦ ((hut_diff p).inv (hu_pos t ht p)).neg
      have hdiv := div_smul_eq hc_diff (hv_smooth.differentiable (by simp)) (z t)
      rw [clmToMatrix_trace_fderiv hwt_diff (z t), show w t = fun p ↦ c p • v p from
        funext (hw_eq t ht), hdiv, hv_div (z t), hc_fderiv.fderiv]
      simp [c, smul_eq_mul]
    have hft_z : HasDerivAt (fun s ↦ ftilde (z s)) (fderiv ℝ ftilde (z t) (w t (z t))) t :=
      (hft_diff (z t)).hasFDerivAt.comp_hasDerivAt t hz
    have hu_z : HasDerivAt (fun s ↦ u s (z s))
        ((ftilde (z t) - 1) - (u t (z t))⁻¹ * fderiv ℝ (u t) (z t) (v (z t))) t := by
      have h1 : HasDerivAt (fun s ↦ (1 - s) + s * ftilde (z s))
          (-1 + (1 * ftilde (z t) + t * fderiv ℝ ftilde (z t) (w t (z t)))) t :=
        ((hasDerivAt_id t).const_sub 1).add ((hasDerivAt_id t).mul hft_z)
      have hut_fderiv : fderiv ℝ (u t) (z t) = t • fderiv ℝ ftilde (z t) :=
        (((hft_diff (z t)).hasFDerivAt.const_mul t).const_add (1 - t)).fderiv
      refine h1.congr_deriv ?_
      rw [hut_fderiv, hw_eq t ht (z t), FunLike.coe_smul, Pi.smul_apply, map_smul,
        smul_eq_mul, smul_eq_mul]; ring
    refine (hu_z.mul hdet).congr_deriv ?_
    rw [hw_div]; field_simp [hut]; ring
  have hconst := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hconst
  have hX0 : (X 0).det = 1 := by
    have hself : TauCeti.timeDependentFlow w hSusp_lip 0 0 = id :=
      funext (TauCeti.timeDependentFlow_self w hSusp_lip 0)
    have hfd0 : fderiv ℝ (TauCeti.timeDependentFlow w hSusp_lip 0 0) x =
        ContinuousLinearMap.id ℝ _ := by rw [hself, fderiv_id]
    have hdet0 : LinearMap.det (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1 := LinearMap.det_id
    rwa [← LinearMap.det_toMatrix (euclBasis n), ← hfd0] at hdet0
  have h1eq0 : ftilde y * (X 1).det = 1 := by
    have hu0 : u 0 (z 0) = 1 := by simp [u]
    have hu1 : u 1 (z 1) = ftilde y := by simp [u, z, hxy]
    rw [hu0, hX0, hu1, mul_one] at hconst; linarith
  have hcomp_id : (fderiv ℝ (TauCeti.timeDependentFlow w hSusp_lip 1 0) y).comp
      (fderiv ℝ (TauCeti.timeDependentFlow w hSusp_lip 0 1) x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    have hcomp : TauCeti.timeDependentFlow w hSusp_lip 1 0 ∘
        TauCeti.timeDependentFlow w hSusp_lip 0 1 = id :=
      funext (TauCeti.rightInverse_timeDependentFlow w hSusp_lip 1 0)
    have hfd := fderiv_comp x (by rw [hxy]; exact
      TauCeti.differentiable_timeDependentFlow hSusp_lip hw_smooth1 1 0 y)
      (TauCeti.differentiable_timeDependentFlow hSusp_lip hw_smooth1 0 1 x)
    rw [hcomp, hxy, fderiv_id] at hfd; exact hfd.symm
  have hdet_mul : LinearMap.det (fderiv ℝ (TauCeti.timeDependentFlow w hSusp_lip 1 0) y :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) * (X 1).det = 1 := by
    change LinearMap.det (fderiv ℝ (TauCeti.timeDependentFlow w hSusp_lip 1 0) y).toLinearMap *
      (LinearMap.toMatrix (euclBasis n) (euclBasis n)
        (fderiv ℝ (TauCeti.timeDependentFlow w hSusp_lip 0 1) x).toLinearMap).det = 1
    rw [← LinearMap.det_toMatrix (euclBasis n), ← Matrix.det_mul, ← LinearMap.toMatrix_comp,
      ← ContinuousLinearMap.toLinearMap_comp, hcomp_id, LinearMap.det_toMatrix]
    exact LinearMap.det_id
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hdet_mul) (hdet_mul.trans h1eq0.symm)

/-- **Dacorogna–Moser Theorem.** Let `Ω ⊆ EuclideanSpace ℝ (Fin n)` be open, bounded, and
preconnected, and let `f : EuclideanSpace ℝ (Fin n) → ℝ` be smooth and strictly positive on `Ω`,
equal to `1` outside a compact subset `K₀ ⊆ Ω`, with `∫ x in Ω, f x = volume.real Ω`. Then there
exists a compact set `K ⊆ Ω` and a `C^∞`-diffeomorphism `Ψ` of `EuclideanSpace ℝ (Fin n)` fixing
all points outside `K` (hence `Ψ '' Ω = Ω`) such that
`LinearMap.det (fderiv ℝ Ψ x : E →ₗ[ℝ] E) = f x` for all `x ∈ Ω`. -/
theorem exists_diffeomorph_det_fderiv_eq {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : IsPreconnected Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_smooth : ContDiffOn ℝ ∞ f Ω)
    (hf_pos : ∀ x ∈ Ω, 0 < f x)
    (hf_one : ∃ K₀ ⊆ Ω, IsCompact K₀ ∧ ∀ x ∈ Ω \ K₀, f x = 1)
    (hf_int : ∫ x in Ω, f x = volume.real Ω) :
    ∃ K ⊆ Ω, IsCompact K ∧
      ∃ Ψ : EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n),
        (∀ x ∉ K, Ψ x = x) ∧ Ψ '' Ω = Ω ∧
        ∀ x ∈ Ω, LinearMap.det (fderiv ℝ Ψ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = f x := by
  classical
  obtain ⟨K₀, hK₀Ω, hK₀_cpt, hf_K₀⟩ := hf_one
  let ftilde : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if x ∈ Ω then f x else 1
  have hft_K₀ : ∀ x ∉ K₀, ftilde x = 1 := fun x hx ↦ by
    dsimp only [ftilde]; split_ifs with hxΩ
    · exact hf_K₀ x ⟨hxΩ, hx⟩
    · rfl
  have hft_pos : ∀ x, 0 < ftilde x := fun x ↦ by
    dsimp only [ftilde]; split_ifs with hxΩ
    · exact hf_pos x hxΩ
    · exact zero_lt_one
  have hft_smooth : ContDiff ℝ ∞ ftilde := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hxΩ : x ∈ Ω
    · exact (hf_smooth.contDiffAt (hΩ.mem_nhds hxΩ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hΩ.mem_nhds hxΩ) fun y hy ↦ by simp [ftilde, hy])
    · exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hK₀_cpt.isClosed.isOpen_compl.mem_nhds
          fun h ↦ hxΩ (hK₀Ω h)) fun y hy ↦ hft_K₀ y hy)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ftilde x - 1
  have hg_smooth : ContDiff ℝ ∞ g := hft_smooth.sub contDiff_const
  have hg_supp : support g ⊆ K₀ :=
    fun x hx ↦ by_contra fun hxK₀ ↦ hx (sub_eq_zero.2 (hft_K₀ x hxK₀))
  have hg_cpt : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hK₀_cpt hg_supp
  have hg_tsupp : tsupport g ⊆ Ω := (closure_minimal hg_supp hK₀_cpt.isClosed).trans hK₀Ω
  have hg_int : ∫ x in Ω, g x = 0 := by
    have h1_intOn : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) Ω :=
      integrableOn_const (hs := hΩb.measure_lt_top.ne)
    have hf_intOn : IntegrableOn f Ω :=
      ((hg_smooth.continuous.integrable_of_hasCompactSupport hg_cpt).integrableOn.add
        h1_intOn).congr_fun (fun x hx ↦ by simp [g, ftilde, hx]) hΩ.measurableSet
    rw [setIntegral_congr_fun (g := fun x ↦ f x - 1) hΩ.measurableSet
        fun x hx ↦ by simp [g, ftilde, hx],
      integral_sub hf_intOn h1_intOn, hf_int, setIntegral_const, smul_eq_mul, mul_one, sub_self]
  obtain ⟨v, hv_smooth, hv_cpt, hv_tsupp, hv_div⟩ :=
    exists_contDiff_hasCompactSupport_divergence_eq hΩ hΩc hg_smooth hg_cpt hg_tsupp hg_int
  obtain ⟨m, M, hm, hm1, h1M, hft_bnds⟩ :=
    exists_bounds_of_contDiff_eq_one_outside_compact hft_smooth.continuous hft_pos hK₀_cpt hft_K₀
  let δ : ℝ := m / (2 * (M + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨ψ, hψ_smooth, _, hψ_one, hψ_cpt, hψ_tsupp⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_contDiff_cutoff
      (isOpen_Ioo (a := -δ) (b := 1 + δ)) (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  let u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t y ↦ (1 - t) + t * ftilde y
  let w : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun t y ↦ -(ψ t / u t y) • v y
  have hu_smooth : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u p.1 p.2) :=
    (contDiff_const.sub contDiff_fst).add (contDiff_fst.mul (hft_smooth.comp contDiff_snd))
  have hu_pos (t : ℝ) (ht : t ∈ Ioo (-δ) (1 + δ)) (y : EuclideanSpace ℝ (Fin n)) : 0 < u t y :=
    (lt_min (by norm_num) (by linarith)).trans_le
      (contDiff_moser_density_pos hm hm1 h1M ht (hft_bnds y).1 (hft_bnds y).2)
  have hw_smooth : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ w p.1 p.2) := by
    rw [contDiff_iff_contDiffAt]; intro ⟨t, y⟩
    by_cases ht : t ∈ Ioo (-δ) (1 + δ)
    · exact (((hψ_smooth.comp contDiff_fst).contDiffAt (x := (t, y))).div
        (hu_smooth.contDiffAt (x := (t, y))) (hu_pos t ht y).ne').neg.smul
        ((hv_smooth.comp contDiff_snd).contDiffAt (x := (t, y)))
    · have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ w p.1 p.2) =ᶠ[𝓝 (t, y)] 0 := by
        filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 fun hm ↦
          ht (hψ_tsupp hm)).prod_nhds Filter.univ_mem] with p hp
        simp [w, hp.1]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hw_supp : support (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ w p.1 p.2) ⊆
      tsupport ψ ×ˢ tsupport v := fun ⟨t, y⟩ hne ↦
    ⟨by_contra fun hnt ↦ hne (by simp [w, image_eq_zero_of_notMem_tsupport hnt]),
     by_contra fun hny ↦ hne (by simp [w, image_eq_zero_of_notMem_tsupport hny])⟩
  obtain ⟨Cw, hCw⟩ := hw_smooth.lipschitzWith_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (hψ_cpt.isCompact.prod hv_cpt.isCompact) hw_supp)
    (by simp)
  have hSusp_lip : LipschitzWith Cw (TauCeti.timeDependentSuspension w) :=
    fun ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ ↦ by
      simpa [TauCeti.timeDependentSuspension_apply, Prod.edist_eq] using hCw (t₁, x₁) (t₂, x₂)
  let φ := TauCeti.timeDependentFlow w hSusp_lip
  have hφ_smooth (s t : ℝ) : ContDiff ℝ ∞ (φ s t) :=
    TauCeti.contDiff_timeDependentFlow_apply hSusp_lip hw_smooth s t
  let Ψ : EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n) :=
    { toFun := φ 1 0, invFun := φ 0 1
      left_inv := TauCeti.leftInverse_timeDependentFlow w hSusp_lip 1 0
      right_inv := TauCeti.rightInverse_timeDependentFlow w hSusp_lip 1 0
      contMDiff_toFun := contMDiff_iff_contDiff.2 (hφ_smooth 1 0)
      contMDiff_invFun := contMDiff_iff_contDiff.2 (hφ_smooth 0 1) }
  have hfix : ∀ s t x, x ∉ tsupport v → φ s t x = x := fun s t x hx ↦
    (TauCeti.eq_timeDependentFlow w hSusp_lip (y := fun _ ↦ x) (fun r ↦ by
      simpa [w, image_eq_zero_of_notMem_tsupport hx] using hasDerivAt_const r x) s t).symm
  refine ⟨tsupport v, hv_tsupp, hv_cpt.isCompact, Ψ, fun x hx ↦ hfix 1 0 x hx, ?_, fun y hyΩ ↦ ?_⟩
  · ext y; refine ⟨?_, fun hy ↦ ⟨Ψ.symm y, ?_, Ψ.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      by_cases hxt : x ∈ tsupport v
      · by_cases hyt : Ψ x ∈ tsupport v
        · exact hv_tsupp hyt
        · have heq := hfix 0 1 (Ψ x) hyt
          change Ψ.symm (Ψ x) = Ψ x at heq
          rw [Ψ.symm_apply_apply x] at heq; exact absurd (heq ▸ hxt) hyt
      · change φ 1 0 x ∈ Ω; rw [hfix 1 0 x hxt]; exact hx
    · by_cases hyt : y ∈ tsupport v
      · by_cases hxt : Ψ.symm y ∈ tsupport v
        · exact hv_tsupp hxt
        · have heq := hfix 1 0 (Ψ.symm y) hxt
          change Ψ (Ψ.symm y) = Ψ.symm y at heq
          rw [Ψ.apply_symm_apply y] at heq; exact absurd (heq ▸ hyt) hxt
      · rw [show Ψ.symm y = y from hfix 0 1 y hyt]; exact hy
  · have hdet := moser_flow_det_identity hft_smooth hv_smooth (fun x ↦ by simpa [g] using hv_div x)
      hSusp_lip (hw_smooth.of_le (by simp))
      (fun t ht z ↦ (hu_pos t ⟨by linarith [ht.1], by linarith [ht.2]⟩ z).ne')
      (fun t ht z ↦ by
        have hψt : ψ t = 1 := interior_subset (hψ_one ht)
        simp [w, u, hψt, div_eq_mul_inv]) y
    change LinearMap.det (fderiv ℝ (φ 1 0) y : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = f y
    simpa [ftilde, hyΩ] using hdet

end DacorognaMoserSmooth

