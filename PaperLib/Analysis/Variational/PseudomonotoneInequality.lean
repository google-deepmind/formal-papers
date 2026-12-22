/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoscoConvergence

import PaperLib.Topology.FixedPoint.FanGlicksberg
import PaperLib.Topology.FixedPoint.KyFanEquilibrium
import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Sequential Pseudomonotone Operators and Mosco-Perturbed Variational Inequalities

This module develops set-level Mosco convergence (`Variational.SetTendstoMosco`), the extended-real
set norm (`Variational.ennrealSetSupNorm`), the sequential Kakutani–Fan–Glicksberg fixed-point
theorem in reflexive normed spaces via Eberlein–Šmulian compactness, affine minorization and
automatic norm continuity of convex lower semicontinuous functionals on Banach spaces, Brézis
pseudomonotone dual operators, and Minty equivalence, unique solvability, and Mosco perturbation
strong stability for elliptic variational inequalities of the first kind in Lean with standard
axioms.

## Main declarations

* `Variational.SetTendstoMosco`, `Variational.setTendstoMosco_def`,
  `Variational.setTendstoMosco_iff`, `Variational.SetTendstoMosco.mem_of_tendsto_toWeakSpace`,
  `Variational.SetTendstoMosco.exists_tendsto`, `Variational.SetTendstoMosco.comp_strictMono`,
  `Variational.setTendstoMosco_const`,
  `Variational.setTendstoMosco_iff_tendstoMosco_erealIndicator`, `Variational.ennrealSetSupNorm`,
  `Variational.ennrealSetSupNorm_def`, `Variational.ennrealSetSupNorm_empty`,
  `Variational.ennrealSetSupNorm_le_iff`, `Variational.ennrealSetSupNorm_lt_top_iff_isBounded`.
* `Variational.tendsto_toWeakSpace_prod_iff`, `Variational.isWeakSeqClosed_prod_iff`,
  `Variational.exists_fixedPt_of_isWeakSeqClosed_graph`.
* `Variational.exists_affine_minorant_of_convexOn_univ`,
  `Variational.exists_linear_lower_bound_of_convexOn_univ`,
  `Variational.continuous_of_convexOn_univ_of_lowerSemicontinuous`.
* `Variational.IsBoundedDualOp`, `Variational.IsMonotoneDualOp`,
  `Variational.IsStronglyMonotoneDualOp`, `Variational.IsCoerciveDualOp`,
  `Variational.IsHemicontinuousDualOp`, `Variational.IsPseudomonotoneDualOp`,
  `Variational.IsStronglyMonotoneDualOp.isMonotoneDualOp`,
  `Variational.IsStronglyMonotoneDualOp.isCoerciveDualOp`,
  `Variational.IsPseudomonotoneDualOp.isBoundedDualOp`,
  `Variational.IsPseudomonotoneDualOp.isHemicontinuousDualOp`,
  `Variational.IsPseudomonotoneDualOp.zero_le_liminf_apply_sub`,
  `Variational.IsMonotoneDualOp.isPseudomonotoneDualOp`, `Variational.IsPseudomonotoneDualOp.add`.
* `Variational.IsFirstKindVISol`, `Variational.IsMintyFirstKindVISol`,
  `Variational.IsFirstKindVISol.isMintyFirstKindVISol`,
  `Variational.IsMintyFirstKindVISol.isFirstKindVISol`,
  `Variational.IsFirstKindVISol.mul_norm_sub_sq_le`, `Variational.IsFirstKindVISol.norm_le`,
  `Variational.IsFirstKindVISol.eq_of_isStronglyMonotoneDualOp`,
  `Variational.existsUnique_isFirstKindVISol`,
  `Variational.tendsto_of_isFirstKindVISol_of_setTendstoMosco`,
  `Variational.existsUnique_and_tendsto_isFirstKindVISol_of_setTendstoMosco`,
  `Variational.exists_lp_two_mosco_pseudomonotone_vi_witness`,
  `Variational.not_existsUnique_and_not_exists_isFirstKindVISol_lp_two_zero`.

## References

* S. Migorski, JC. Yao, SD. Zeng, *A class of elliptic quasi-variational-hemivariational
  inequalities with applications*, arXiv:2309.04609 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter Function Metric Set Topology TauCeti
open scoped ENNReal NNReal InnerProductSpace

namespace Variational

/-! ### Set-level Mosco convergence and extended-real set norm -/

section SetMosco

variable {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A sequence of subsets `S : ℕ → Set Y` *Mosco-converges* to `S₀ : Set Y` if subsequential weak
limits from `S (φ k)` lie in `S₀` and every `z₀ ∈ S₀` admits a strong recovery sequence in `S`. -/
def SetTendstoMosco (S : ℕ → Set Y) (S₀ : Set Y) : Prop :=
  (∀ ⦃φ : ℕ → ℕ⦄, StrictMono φ → ∀ ⦃z : ℕ → Y⦄ ⦃z₀ : Y⦄, (∀ k, z k ∈ S (φ k)) →
    Tendsto (fun k ↦ toWeakSpace ℝ Y (z k)) atTop (𝓝 (toWeakSpace ℝ Y z₀)) → z₀ ∈ S₀) ∧
  ∀ z₀ ∈ S₀, ∃ z : ℕ → Y, (∀ n, z n ∈ S n) ∧ Tendsto z atTop (𝓝 z₀)

theorem setTendstoMosco_def (S : ℕ → Set Y) (S₀ : Set Y) :
    SetTendstoMosco S S₀ ↔
      (∀ ⦃φ : ℕ → ℕ⦄, StrictMono φ → ∀ ⦃z : ℕ → Y⦄ ⦃z₀ : Y⦄, (∀ k, z k ∈ S (φ k)) →
        Tendsto (fun k ↦ toWeakSpace ℝ Y (z k)) atTop (𝓝 (toWeakSpace ℝ Y z₀)) → z₀ ∈ S₀) ∧
      ∀ z₀ ∈ S₀, ∃ z : ℕ → Y, (∀ n, z n ∈ S n) ∧ Tendsto z atTop (𝓝 z₀) := Iff.rfl

@[simp, grind =]
theorem setTendstoMosco_iff {S : ℕ → Set Y} {S₀ : Set Y} :
    SetTendstoMosco S S₀ ↔
      (∀ ⦃φ : ℕ → ℕ⦄, StrictMono φ → ∀ ⦃z : ℕ → Y⦄ ⦃z₀ : Y⦄, (∀ k, z k ∈ S (φ k)) →
        Tendsto (fun k ↦ toWeakSpace ℝ Y (z k)) atTop (𝓝 (toWeakSpace ℝ Y z₀)) → z₀ ∈ S₀) ∧
      ∀ z₀ ∈ S₀, ∃ z : ℕ → Y, (∀ n, z n ∈ S n) ∧ Tendsto z atTop (𝓝 z₀) := Iff.rfl

theorem SetTendstoMosco.mem_of_tendsto_toWeakSpace {S : ℕ → Set Y} {S₀ : Set Y}
    (h : SetTendstoMosco S S₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) {z : ℕ → Y} {z₀ : Y}
    (hz : ∀ k, z k ∈ S (φ k))
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ Y (z k)) atTop (𝓝 (toWeakSpace ℝ Y z₀))) : z₀ ∈ S₀ :=
  h.1 hφ hz hlim

theorem SetTendstoMosco.exists_tendsto {S : ℕ → Set Y} {S₀ : Set Y}
    (h : SetTendstoMosco S S₀) {z₀ : Y} (hz₀ : z₀ ∈ S₀) :
    ∃ z : ℕ → Y, (∀ n, z n ∈ S n) ∧ Tendsto z atTop (𝓝 z₀) := h.2 z₀ hz₀

theorem SetTendstoMosco.comp_strictMono {S : ℕ → Set Y} {S₀ : Set Y}
    (h : SetTendstoMosco S S₀) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    SetTendstoMosco (fun k ↦ S (ψ k)) S₀ :=
  ⟨fun _ hφ _ _ hz hlim ↦ h.mem_of_tendsto_toWeakSpace (hψ.comp hφ) hz hlim,
    fun _ hz₀ ↦ let ⟨z, hz, hlim⟩ := h.exists_tendsto hz₀
      ⟨fun k ↦ z (ψ k), fun k ↦ hz (ψ k), hlim.comp hψ.tendsto_atTop⟩⟩

/-- Every norm-closed convex subset `S` satisfies constant set-level Mosco convergence. -/
theorem setTendstoMosco_const {S : Set Y} (hclosed : IsClosed S) (hconv : Convex ℝ S) :
    SetTendstoMosco (fun _ : ℕ ↦ S) S :=
  ⟨fun _ _ _ _ hz hlim ↦
      isSeqClosed_toWeakSpace_image_iff.1 (hconv.isClosed_toWeakSpace_image ℝ hclosed).isSeqClosed
        hz hlim,
    fun z₀ hz₀ ↦ ⟨fun _ ↦ z₀, fun _ ↦ hz₀, tendsto_const_nhds⟩⟩

/-- When each `S n` is nonempty, `SetTendstoMosco S S₀` is equivalent to functional Mosco
convergence of the extended-real indicator functionals `x ↦ if x ∈ S n then (0 : EReal) else ⊤`. -/
theorem setTendstoMosco_iff_tendstoMosco_erealIndicator {S : ℕ → Set Y} {S₀ : Set Y}
    [∀ n, DecidablePred (· ∈ S n)] [DecidablePred (· ∈ S₀)] (hne : ∀ n, (S n).Nonempty) :
    SetTendstoMosco S S₀ ↔
      TendstoMosco (fun n x ↦ if x ∈ S n then (0 : EReal) else ⊤)
        (fun x ↦ if x ∈ S₀ then (0 : EReal) else ⊤) := by
  rw [setTendstoMosco_iff, tendstoMosco_iff]
  refine ⟨fun ⟨hm1, hm2⟩ ↦ ⟨fun x u hu ↦ ?_, fun x ↦ ?_⟩,
    fun ⟨hliminf, hrec⟩ ↦ ⟨fun φ hφ z z₀ hz hlim ↦ ?_, fun z₀ hz₀ ↦ ?_⟩⟩
  · by_cases hx : x ∈ S₀
    · simp only [hx, ↓reduceIte]
      exact (liminf_const (0 : EReal)).symm.trans_le
        (liminf_le_liminf (Eventually.of_forall fun n ↦ by split_ifs <;> simp))
    · simp only [hx, ↓reduceIte]
      have hev : ∀ᶠ n in atTop, u n ∉ S n := by
        by_contra hnot
        obtain ⟨φ, hφ, hmem⟩ := extraction_of_frequently_atTop
          ((Filter.not_eventually.1 hnot).mono fun _ h ↦ not_not.1 h)
        exact hx (hm1 hφ hmem (hu.comp hφ.tendsto_atTop))
      have htop : (fun n ↦ if u n ∈ S n then (0 : EReal) else ⊤) =ᶠ[atTop] fun _ ↦ (⊤ : EReal) :=
        hev.mono fun n hn ↦ by simp [hn]
      rw [Filter.liminf_congr htop, liminf_const]
  · by_cases hx : x ∈ S₀
    · obtain ⟨u, huS, hu_lim⟩ := hm2 x hx
      exact ⟨u, hu_lim, by simp only [hx, huS _, ↓reduceIte, limsup_const, le_rfl]⟩
    · exact ⟨fun _ ↦ x, tendsto_const_nhds, by simp [hx]⟩
  · have hM0 : TendstoMosco (fun n x ↦ if x ∈ S n then (0 : EReal) else ⊤)
        (fun x ↦ if x ∈ S₀ then (0 : EReal) else ⊤) := tendstoMosco_iff.2 ⟨hliminf, hrec⟩
    have hMφ := hM0.comp hφ.tendsto_atTop
    have hle := hMφ.le_liminf hlim
    simp only [hz _, ↓reduceIte, liminf_const] at hle
    by_contra hz₀; simp only [hz₀, ↓reduceIte] at hle; exact not_lt_of_ge hle EReal.zero_lt_top
  · obtain ⟨u, hu_lim, hle⟩ := hrec z₀
    simp only [hz₀, ↓reduceIte] at hle
    have hev : ∀ᶠ n in atTop, u n ∈ S n :=
      (eventually_lt_of_limsup_lt (hle.trans_lt zero_lt_one)).mono fun n hn ↦ by
        by_contra hnot; simp only [hnot, ↓reduceIte] at hn; exact not_le_of_gt hn le_top
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    classical
    let w : ℕ → Y := fun n ↦ if n < N then (hne n).some else u n
    have hwS (n : ℕ) : w n ∈ S n := by
      dsimp only [w]; split_ifs with hn
      · exact (hne n).some_mem
      · exact hN n (le_of_not_gt hn)
    have hw_eq : w =ᶠ[atTop] u := by
      filter_upwards [eventually_ge_atTop N] with n hn
      dsimp only [w]; simp [not_lt_of_ge hn]
    exact ⟨w, hwS, hu_lim.congr' hw_eq.symm⟩

end SetMosco

section SetSupNorm

variable {Y : Type*} [SeminormedAddCommGroup Y]

/-- Extended-real supremum norm `‖D‖_{Y, ∞} := sup_{z ∈ D} ‖z‖ ∈ ℝ≥0∞` (`0` on `∅`). -/
def ennrealSetSupNorm (D : Set Y) : ℝ≥0∞ := sSup ((fun z : Y ↦ (‖z‖₊ : ℝ≥0∞)) '' D)

theorem ennrealSetSupNorm_def (D : Set Y) :
    ennrealSetSupNorm D = sSup ((fun z : Y ↦ (‖z‖₊ : ℝ≥0∞)) '' D) := by rfl

@[simp] theorem ennrealSetSupNorm_empty : ennrealSetSupNorm (∅ : Set Y) = 0 := by
  simp [ennrealSetSupNorm_def]

@[simp, grind =] theorem ennrealSetSupNorm_le_iff {D : Set Y} {r : ℝ≥0∞} :
    ennrealSetSupNorm D ≤ r ↔ ∀ z ∈ D, (‖z‖₊ : ℝ≥0∞) ≤ r := by
  simp [ennrealSetSupNorm_def, sSup_le_iff]

theorem ennrealSetSupNorm_lt_top_iff_isBounded {D : Set Y} :
    ennrealSetSupNorm D < ⊤ ↔ IsBounded D := by
  refine ⟨fun hlt ↦ ?_, fun hbdd ↦ ?_⟩
  · generalize hr : ennrealSetSupNorm D = r at hlt
    lift r to ℝ≥0 using hlt.ne
    refine isBounded_iff_forall_norm_le.2 ⟨r, fun z hz ↦ ?_⟩
    exact_mod_cast ENNReal.coe_le_coe.1 ((ennrealSetSupNorm_le_iff.1 hr.le) z hz)
  · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hbdd
    let c : ℝ≥0 := ⟨max R 0, le_max_right R 0⟩
    refine lt_of_le_of_lt ((ennrealSetSupNorm_le_iff (r := (c : ℝ≥0∞))).2 fun z hz ↦ ?_)
      ENNReal.coe_lt_top
    exact ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 ((hR z hz).trans (le_max_left R 0)))

end SetSupNorm

/-! ### Sequential Kakutani–Fan–Glicksberg fixed-point theorem in reflexive spaces -/

section SequentialKakutani

theorem tendsto_toWeakSpace_prod_iff {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : Type*} {l : Filter α} {p : α → X × Y} {p₀ : X × Y} :
    Tendsto (fun i ↦ toWeakSpace ℝ (X × Y) (p i)) l (𝓝 (toWeakSpace ℝ (X × Y) p₀)) ↔
      Tendsto (fun i ↦ toWeakSpace ℝ X (p i).1) l (𝓝 (toWeakSpace ℝ X p₀.1)) ∧
        Tendsto (fun i ↦ toWeakSpace ℝ Y (p i).2) l (𝓝 (toWeakSpace ℝ Y p₀.2)) := by
  simp only [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  refine ⟨fun h ↦ ⟨fun f ↦ h (f.comp (.fst ℝ X Y)), fun g ↦ h (g.comp (.snd ℝ X Y))⟩,
    fun ⟨h₁, h₂⟩ F ↦ ?_⟩
  have hdecomp (q : X × Y) : F q = (F.comp (.inl ℝ X Y)) q.1 + (F.comp (.inr ℝ X Y)) q.2 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add]; simp
  simpa only [← hdecomp] using (h₁ (F.comp (.inl ℝ X Y))).add (h₂ (F.comp (.inr ℝ X Y)))

theorem isWeakSeqClosed_prod_iff {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set (X × Y)} :
    IsSeqClosed (toWeakSpace ℝ (X × Y) '' G) ↔
      ∀ ⦃u : ℕ → X⦄ ⦃v : ℕ → Y⦄ ⦃x : X⦄ ⦃y : Y⦄, (∀ n, (u n, v n) ∈ G) →
        Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
        Tendsto (fun n ↦ toWeakSpace ℝ Y (v n)) atTop (𝓝 (toWeakSpace ℝ Y y)) → (x, y) ∈ G := by
  rw [isSeqClosed_toWeakSpace_image_iff]
  exact ⟨fun hG _ _ _ _ huv hu hv ↦ hG huv (tendsto_toWeakSpace_prod_iff.2 ⟨hu, hv⟩),
    fun hG _ _ hp hlim ↦ hG hp (tendsto_toWeakSpace_prod_iff.1 hlim).1
      (tendsto_toWeakSpace_prod_iff.1 hlim).2⟩

/-- **Sequential Kakutani–Fan–Glicksberg fixed-point theorem in reflexive spaces.** -/
theorem exists_fixedPt_of_isWeakSeqClosed_graph
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {D : Set Y} (hD_ne : D.Nonempty) (hD_bdd : IsBounded D)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {Λ : Y → Set Y} (hΛ_ne : ∀ x ∈ D, (Λ x).Nonempty)
    (hΛ_closed : ∀ x ∈ D, IsClosed (Λ x)) (hΛ_conv : ∀ x ∈ D, Convex ℝ (Λ x))
    (hΛ_sub : ∀ x ∈ D, Λ x ⊆ D)
    (hG : IsSeqClosed (toWeakSpace ℝ (Y × Y) '' {p : Y × Y | p.1 ∈ D ∧ p.2 ∈ Λ p.1})) :
    ∃ x ∈ D, x ∈ Λ x := by
  let X := WeakSpace ℝ Y
  let ιLin : X →ₗ[ℝ] (StrongDual ℝ Y → ℝ) :=
    { toFun := fun w f ↦ f ((toWeakSpace ℝ Y).symm w)
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  have hι_cont : Continuous ιLin :=
    continuous_pi fun f ↦ LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ Y) f
  have hι_inj : Injective ιLin := fun w₁ w₂ h ↦ (toWeakSpace ℝ Y).symm.injective <|
    (NormedSpace.inclusionInDoubleDualLi ℝ).injective <|
      ContinuousLinearMap.ext fun f ↦ congrFun h f
  have : T2Space X := T2Space.of_injective_continuous hι_inj hι_cont
  let K : Set X := toWeakSpace ℝ Y '' D
  let Φ : X → Set X := fun w ↦ toWeakSpace ℝ Y '' Λ ((toWeakSpace ℝ Y).symm w)
  have hK_cpt : IsCompact K :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hY hD_closed hD_conv hD_bdd
  have hK_conv : Convex ℝ (ιLin '' K) :=
    (hD_conv.linear_image (toWeakSpace ℝ Y).toLinearMap).linear_image ιLin
  have hΦ_ne : ∀ w ∈ K, (Φ w).Nonempty := by
    rintro _ ⟨x, hxD, rfl⟩; simpa [Φ] using (hΛ_ne x hxD).image (toWeakSpace ℝ Y)
  have hΦ_sub : ∀ w ∈ K, Φ w ⊆ K := by
    rintro _ ⟨x, hxD, rfl⟩; simpa [Φ, K] using image_mono (hΛ_sub x hxD)
  have hΦ_conv : ∀ w ∈ K, Convex ℝ (ιLin '' Φ w) := by
    rintro _ ⟨x, hxD, rfl⟩; simpa [Φ] using
      ((hΛ_conv x hxD).linear_image (toWeakSpace ℝ Y).toLinearMap).linear_image ιLin
  have hΦ_closed : ∀ w ∈ K, IsClosed (Φ w) := by
    rintro _ ⟨x, hxD, rfl⟩; simpa [Φ] using
      (TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hY
        (hΛ_closed x hxD) (hΛ_conv x hxD) (hD_bdd.subset (hΛ_sub x hxD))).isClosed
  let G : Set (Y × Y) := {p : Y × Y | p.1 ∈ D ∧ p.2 ∈ Λ p.1}
  have hYY : Surjective (NormedSpace.inclusionInDoubleDual ℝ (Y × Y)) := fun Φ ↦ by
    obtain ⟨x, hx⟩ := hY <| Φ.comp
      ((ContinuousLinearMap.compL ℝ (Y × Y) Y ℝ).flip (ContinuousLinearMap.fst ℝ Y Y))
    obtain ⟨y, hy⟩ := hY <| Φ.comp
      ((ContinuousLinearMap.compL ℝ (Y × Y) Y ℝ).flip (ContinuousLinearMap.snd ℝ Y Y))
    refine ⟨(x, y), ContinuousLinearMap.ext fun f ↦ ?_⟩
    have hf : f = (f.comp (.inl ℝ Y Y)).comp (.fst ℝ Y Y) +
        (f.comp (.inr ℝ Y Y)).comp (.snd ℝ Y Y) :=
      ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [← map_add]
    have h1 := congrArg (fun Ψ ↦ Ψ (f.comp (.inl ℝ Y Y))) hx
    have h2 := congrArg (fun Ψ ↦ Ψ (f.comp (.inr ℝ Y Y))) hy
    simp only [NormedSpace.dual_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply] at h1 h2
    rw [NormedSpace.dual_def, hf, map_add, ← h1, ← h2]
    simp [← map_add]
  have hDD_seq : IsSeqCompact (toWeakSpace ℝ (Y × Y) '' (D ×ˢ D)) :=
    (TauCeti.isCompact_toWeakSpace_iff_isSeqCompact (𝕜 := ℝ)).1
      (TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hYY
        (hD_closed.prod hD_closed) (hD_conv.prod hD_conv) (hD_bdd.prod hD_bdd))
  have hG_seq : IsSeqCompact (toWeakSpace ℝ (Y × Y) '' G) := fun w hw ↦ by
    have hwDD : ∀ n, w n ∈ toWeakSpace ℝ (Y × Y) '' (D ×ˢ D) := fun n ↦ by
      rcases hw n with ⟨q, hqG, hqeq⟩
      exact hqeq ▸ mem_image_of_mem _ ⟨hqG.1, hΛ_sub q.1 hqG.1 hqG.2⟩
    obtain ⟨w₀, -, φ, hφ, hlim⟩ := hDD_seq hwDD
    let p : ℕ → Y × Y := fun k ↦ (toWeakSpace ℝ (Y × Y)).symm (w (φ k))
    have hpG : ∀ k, p k ∈ G := fun k ↦ by
      rcases hw (φ k) with ⟨q, hqG, hqeq⟩
      simpa only [p, ← hqeq, LinearEquiv.symm_apply_apply] using hqG
    let p₀ : Y × Y := (toWeakSpace ℝ (Y × Y)).symm w₀
    have hp_lim : Tendsto (fun k ↦ toWeakSpace ℝ (Y × Y) (p k)) atTop
        (𝓝 (toWeakSpace ℝ (Y × Y) p₀)) := by
      simp only [p, p₀, LinearEquiv.apply_symm_apply]; exact hlim
    have hp₀G : p₀ ∈ G := isSeqClosed_toWeakSpace_image_iff.1 hG hpG hp_lim
    have hw₀_eq : toWeakSpace ℝ (Y × Y) p₀ = w₀ := (toWeakSpace ℝ (Y × Y)).apply_symm_apply w₀
    exact ⟨w₀, hw₀_eq ▸ mem_image_of_mem _ hp₀G, φ, hφ, hlim⟩
  have hG_cpt : IsCompact (toWeakSpace ℝ (Y × Y) '' G) :=
    (TauCeti.isCompact_toWeakSpace_iff_isSeqCompact (𝕜 := ℝ)).2 hG_seq
  let pairWeak : WeakSpace ℝ (Y × Y) → X × X :=
    fun w ↦ (WeakSpace.map (.fst ℝ Y Y) w, WeakSpace.map (.snd ℝ Y Y) w)
  have hpair_cont : Continuous pairWeak :=
    (WeakSpace.map (.fst ℝ Y Y)).continuous.prodMk (WeakSpace.map (.snd ℝ Y Y)).continuous
  have himg_eq : pairWeak '' (toWeakSpace ℝ (Y × Y) '' G) = correspondenceGraphOn K Φ := by
    ext ⟨w₁, w₂⟩; rw [mem_correspondenceGraphOn_iff]; constructor
    · rintro ⟨_, ⟨⟨x, y⟩, ⟨hxD, hyΛ⟩, rfl⟩, hpair⟩
      have hpair' : (toWeakSpace ℝ Y x, toWeakSpace ℝ Y y) = (w₁, w₂) := hpair
      injection hpair' with hw₁ hw₂
      refine ⟨hw₁ ▸ mem_image_of_mem _ hxD, hw₂ ▸ mem_image_of_mem _ (hΛ_sub x hxD hyΛ), ?_⟩
      rw [← hw₁, ← hw₂]
      simpa only [Φ, LinearEquiv.symm_apply_apply] using mem_image_of_mem (toWeakSpace ℝ Y) hyΛ
    · rintro ⟨⟨x, hxD, rfl⟩, -, hyΦ⟩
      simp only [Φ, LinearEquiv.symm_apply_apply] at hyΦ
      rcases hyΦ with ⟨y, hyΛ, rfl⟩
      exact ⟨toWeakSpace ℝ (Y × Y) (x, y), mem_image_of_mem _ ⟨hxD, hyΛ⟩, rfl⟩
  have hcg : HasClosedGraphOn K Φ := by
    rw [hasClosedGraphOn_iff, correspondenceSubspaceGraph_eq_preimage, ← himg_eq]
    exact (hG_cpt.image hpair_cont).isClosed.preimage
      (continuous_subtypeVal.prodMap continuous_subtypeVal)
  obtain ⟨wStar, hwStar⟩ :=
    exists_isKakutaniFixedPtOn_of_upperHemicontinuousOn_of_continuousOn_injOn
      (hD_ne.image _) hK_cpt hι_cont.continuousOn hι_inj.injOn hK_conv
      (hcg.upperHemicontinuousOn hK_cpt hΦ_sub) hΦ_closed hΦ_ne hΦ_sub hΦ_conv
  obtain ⟨⟨x, hxD, rfl⟩, hxΦ⟩ := isKakutaniFixedPtOn_iff.1 hwStar
  simp only [Φ, LinearEquiv.symm_apply_apply, (toWeakSpace ℝ Y).injective.mem_set_image] at hxΦ
  exact ⟨x, hxD, hxΦ⟩

end SequentialKakutani

/-! ### Convex lower semicontinuous real functionals on Banach spaces -/

section ConvexBanachContinuity

/-- Every convex norm-lower-semicontinuous functional `φ : Y → ℝ` admits an affine minorant. -/
theorem exists_affine_minorant_of_convexOn_univ
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {φ : Y → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hlsc : LowerSemicontinuous φ) :
    ∃ (ℓ : StrongDual ℝ Y) (c : ℝ), ∀ y : Y, ℓ y + c ≤ φ y := by
  obtain ⟨ℓ, c, hle, -⟩ := hconv.exists_affine_le_of_lt (𝕜 := ℝ) (mem_univ (0 : Y))
    (by linarith : φ 0 - 1 < φ 0) isClosed_univ (hlsc.lowerSemicontinuousOn univ)
  exact ⟨ℓ, c, fun y ↦ by simpa using hle ⟨y, mem_univ y⟩⟩

/-- Every convex norm-lower-semicontinuous functional `φ : Y → ℝ` satisfies
`-c₁ * ‖y‖ - c₂ ≤ φ y` for some `0 ≤ c₁` and `c₂ : ℝ`. -/
theorem exists_linear_lower_bound_of_convexOn_univ
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {φ : Y → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hlsc : LowerSemicontinuous φ) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ ∀ y : Y, -c₁ * ‖y‖ - c₂ ≤ φ y := by
  obtain ⟨ℓ, c, hℓc⟩ := exists_affine_minorant_of_convexOn_univ hconv hlsc
  refine ⟨‖ℓ‖, -c, norm_nonneg ℓ, fun y ↦ ?_⟩
  have habs : |ℓ y| ≤ ‖ℓ‖ * ‖y‖ := by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm y
  linarith [hℓc y, neg_abs_le (ℓ y)]

/-- **Automatic continuity on Banach spaces.** Every finite convex norm-lower-semicontinuous
functional `φ : Y → ℝ` on a real Banach space `Y` is norm-continuous. -/
theorem continuous_of_convexOn_univ_of_lowerSemicontinuous
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {φ : Y → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hlsc : LowerSemicontinuous φ) : Continuous φ := by
  have hcover : (⋃ k : ℕ, {y : Y | φ y ≤ (k : ℝ)}) = Set.univ :=
    eq_univ_of_forall fun y ↦ mem_iUnion.2 (exists_nat_ge (φ y))
  obtain ⟨k, x₀, hx₀⟩ :=
    nonempty_interior_of_iUnion_of_closed (fun k : ℕ ↦ hlsc.isClosed_preimage (k : ℝ)) hcover
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx₀)
  rw [continuous_iff_continuousAt]; intro x
  set δ : ℝ := r / 2 with hδ_def
  have hδ : 0 < δ := half_pos hr
  let w : Y := (2 : ℝ) • x - x₀
  let M : ℝ := max ((1 / 2 : ℝ) * φ w + (1 / 2 : ℝ) * (k : ℝ)) (φ x)
  have hM_ge : 0 ≤ M - φ x := sub_nonneg.2 (le_max_right _ _)
  have hloc_bdd : ∀ z : Y, ‖z - x‖ < δ → φ z ≤ M := fun z hz ↦ by
    let z' : Y := (2 : ℝ) • z - w
    have hz'_le : φ z' ≤ (k : ℝ) := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, show z' - x₀ = (2 : ℝ) • (z - x) by dsimp [z', w]; module,
        norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith [hδ_def]
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hcv := hconv.2 (mem_univ w) (mem_univ z') hhalf hhalf (by norm_num)
    rw [smul_eq_mul, smul_eq_mul, show (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • z' = z by
      dsimp [z']; module] at hcv
    exact (hcv.trans (by linarith)).trans (le_max_left _ _)
  set η : ℝ := δ / 2 with hη_def
  have hη : 0 < η := half_pos hδ
  have hlip : ∀ y : Y, ‖y - x‖ < η → |φ y - φ x| ≤ ((M - φ x) / η) * ‖y - x‖ := fun y hy ↦ by
    by_cases hyx : y = x
    · simp [hyx]
    · have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
      set t : ℝ := ‖y - x‖ / η
      have ht_pos : 0 < t := div_pos hnorm_pos hη
      have ht_lt : t < 1 := (div_lt_one hη).2 hy
      have ht_ne : t ≠ 0 := ht_pos.ne'
      have ht_norm : t⁻¹ * ‖y - x‖ = η := by dsimp [t]; field_simp [hnorm_pos.ne', hη.ne']
      let z₁ : Y := x + t⁻¹ • (y - x)
      have hz₁_le : φ z₁ ≤ M := hloc_bdd z₁ <| by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht_pos.le), ht_norm]
        linarith [hη_def]
      have hupper : φ y - φ x ≤ t * (M - φ x) := by
        have hcv := hconv.2 (mem_univ x) (mem_univ z₁) (sub_nonneg.2 ht_lt.le) ht_pos.le
          (sub_add_cancel 1 t)
        have hy_comb : (1 - t) • x + t • z₁ = y := by
          dsimp [z₁]; rw [smul_add, smul_smul, mul_inv_cancel₀ ht_ne, one_smul]; module
        rw [smul_eq_mul, smul_eq_mul, hy_comb] at hcv; nlinarith
      let z₂ : Y := x - t⁻¹ • (y - x)
      have hz₂_le : φ z₂ ≤ M := hloc_bdd z₂ <| by
        rw [sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 ht_pos.le), ht_norm]; linarith [hη_def]
      have h1t_pos : 0 < 1 + t := by linarith
      let a : ℝ := 1 / (1 + t); let b : ℝ := t / (1 + t)
      have hab : a + b = 1 := by dsimp [a, b]; field_simp [h1t_pos.ne']
      have hx_comb : a • y + b • z₂ = x := by
        have hbt : b * t⁻¹ = a := by dsimp [a, b]; field_simp [ht_ne, h1t_pos.ne']
        calc a • y + b • z₂ = a • (x + (y - x)) + b • (x - t⁻¹ • (y - x)) := by rw [add_sub_cancel]
          _ = (a + b) • x + (a - b * t⁻¹) • (y - x) := by module
          _ = x := by rw [hab, hbt, sub_self, one_smul, zero_smul, add_zero]
      have hlower : φ x - φ y ≤ t * (M - φ x) := by
        have hcv := hconv.2 (mem_univ y) (mem_univ z₂) (div_nonneg zero_le_one h1t_pos.le)
          (div_nonneg ht_pos.le h1t_pos.le) hab
        rw [smul_eq_mul, smul_eq_mul, hx_comb] at hcv
        have hmul := mul_le_mul_of_nonneg_left hcv h1t_pos.le
        rw [show (1 + t) * (a * φ y + b * φ z₂) = φ y + t * φ z₂ by
          dsimp [a, b]; field_simp [h1t_pos.ne']] at hmul
        nlinarith
      exact (abs_sub_le_iff.2 ⟨hupper, hlower⟩).trans_eq (by dsimp [t]; ring)
  rw [Metric.continuousAt_iff]; intro ε hε
  let L : ℝ := (M - φ x) / η + 1
  have hL_pos : 0 < L := add_pos_of_nonneg_of_pos (div_nonneg hM_ge hη.le) zero_lt_one
  refine ⟨min η (ε / L), lt_min hη (div_pos hε hL_pos), fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy; rw [Real.dist_eq]
  have hle1 : |φ y - φ x| ≤ L * ‖y - x‖ :=
    (hlip y (hy.trans_le (min_le_left _ _))).trans (by dsimp [L]; nlinarith [norm_nonneg (y - x)])
  exact lt_of_le_of_lt hle1 ((lt_div_iff₀' hL_pos).1 (hy.trans_le (min_le_right _ _)))

end ConvexBanachContinuity

/-! ### Brézis nonlinear dual operators (`Y → StrongDual ℝ Y`) -/

section DualOperators

private lemma ereal_liminf_add_zero {u v : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    liminf (fun n ↦ ((u n + v n : ℝ) : EReal)) atTop = liminf (fun n ↦ (v n : EReal)) atTop := by
  have huE : Tendsto (fun n ↦ (u n : EReal)) atTop (𝓝 0) := by simpa using EReal.tendsto_coe.2 hu
  have hcast : (fun n ↦ ((u n + v n : ℝ) : EReal)) =
      (fun n ↦ (u n : EReal)) + fun n ↦ (v n : EReal) := by ext n; simp [EReal.coe_add]
  rw [hcast]
  refine le_antisymm ?_ ?_
  · exact (EReal.liminf_add_le (.inl (by rw [huE.limsup_eq]; simp))
      (.inl (by rw [huE.limsup_eq]; simp))).trans_eq (by rw [huE.limsup_eq, zero_add])
  · exact (by rw [huE.liminf_eq, zero_add] : liminf (fun n ↦ (v n : EReal)) atTop =
      liminf (fun n ↦ (u n : EReal)) atTop + _).trans_le EReal.le_liminf_add

private lemma ereal_limsup_add_zero {u v : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    limsup (fun n ↦ ((u n + v n : ℝ) : EReal)) atTop = limsup (fun n ↦ (v n : EReal)) atTop := by
  have huE : Tendsto (fun n ↦ (u n : EReal)) atTop (𝓝 0) := by simpa using EReal.tendsto_coe.2 hu
  have hcast : (fun n ↦ ((u n + v n : ℝ) : EReal)) =
      (fun n ↦ (u n : EReal)) + fun n ↦ (v n : EReal) := by ext n; simp [EReal.coe_add]
  rw [hcast]
  refine le_antisymm ?_ ?_
  · exact (EReal.limsup_add_le (.inl (by rw [huE.limsup_eq]; simp))
      (.inl (by rw [huE.limsup_eq]; simp))).trans_eq (by rw [huE.limsup_eq, zero_add])
  · calc limsup (fun n ↦ (v n : EReal)) atTop
        = limsup (fun n ↦ (v n : EReal)) atTop + liminf (fun n ↦ (u n : EReal)) atTop := by
          rw [huE.liminf_eq, add_zero]
      _ ≤ limsup ((fun n ↦ (v n : EReal)) + fun n ↦ (u n : EReal)) atTop := EReal.le_limsup_add
      _ = limsup ((fun n ↦ (u n : EReal)) + fun n ↦ (v n : EReal)) atTop := by rw [add_comm]

private lemma ereal_limsup_const_sub (c : ℝ) (v : ℕ → ℝ) :
    limsup (fun n ↦ ((c - v n : ℝ) : EReal)) atTop =
      (c : EReal) - liminf (fun n ↦ (v n : EReal)) atTop := by
  have hcast : (fun n ↦ ((c - v n : ℝ) : EReal)) =
      (fun _ ↦ (c : EReal)) + -fun n ↦ (v n : EReal) := by
    ext n; simp [sub_eq_add_neg, EReal.coe_add]
  rw [hcast]
  refine le_antisymm ?_ ?_
  · exact (EReal.limsup_add_le (.inl (by rw [limsup_const]; exact EReal.coe_ne_bot c))
      (.inl (by rw [limsup_const]; exact EReal.coe_ne_top c))).trans_eq
      (by rw [limsup_const, EReal.limsup_neg, sub_eq_add_neg])
  · calc (c : EReal) - liminf (fun n ↦ (v n : EReal)) atTop
        = limsup (-fun n ↦ (v n : EReal)) atTop + liminf (fun _ : ℕ ↦ (c : EReal)) atTop := by
          rw [liminf_const, EReal.limsup_neg, sub_eq_add_neg, add_comm]
      _ ≤ limsup ((-fun n ↦ (v n : EReal)) + fun _ ↦ (c : EReal)) atTop := EReal.le_limsup_add
      _ = limsup ((fun _ ↦ (c : EReal)) + -fun n ↦ (v n : EReal)) atTop := by rw [add_comm]

private lemma tendsto_inv_add_two : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
  have hshift : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_add tendsto_const_nhds
  refine (tendsto_inv_atTop_zero.comp hshift).congr fun k ↦ ?_
  simp only [Function.comp_def]; push_cast; ring

variable {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `A : Y → StrongDual ℝ Y` maps norm-bounded subsets of `Y` to norm-bounded subsets of `Y*`. -/
def IsBoundedDualOp (A : Y → StrongDual ℝ Y) : Prop :=
  ∀ ⦃S : Set Y⦄, IsBounded S → IsBounded (A '' S)

theorem isBoundedDualOp_def (A : Y → StrongDual ℝ Y) :
    IsBoundedDualOp A ↔ ∀ ⦃S : Set Y⦄, IsBounded S → IsBounded (A '' S) := Iff.rfl

@[simp, grind =] theorem isBoundedDualOp_iff {A : Y → StrongDual ℝ Y} :
    IsBoundedDualOp A ↔ ∀ ⦃S : Set Y⦄, IsBounded S → IsBounded (A '' S) := Iff.rfl

/-- `A : Y → StrongDual ℝ Y` is monotone if `0 ≤ (A u - A v) (u - v)` for all `u, v`. -/
def IsMonotoneDualOp (A : Y → StrongDual ℝ Y) : Prop := ∀ u v : Y, 0 ≤ (A u - A v) (u - v)

theorem isMonotoneDualOp_def (A : Y → StrongDual ℝ Y) :
    IsMonotoneDualOp A ↔ ∀ u v : Y, 0 ≤ (A u - A v) (u - v) := Iff.rfl

@[simp, grind =] theorem isMonotoneDualOp_iff {A : Y → StrongDual ℝ Y} :
    IsMonotoneDualOp A ↔ ∀ u v : Y, 0 ≤ (A u - A v) (u - v) := Iff.rfl

/-- `A : Y → StrongDual ℝ Y` is `m`-strongly monotone if `m * ‖u - v‖ ^ 2 ≤ (A u - A v) (u - v)`. -/
def IsStronglyMonotoneDualOp (m : ℝ) (A : Y → StrongDual ℝ Y) : Prop :=
  ∀ u v : Y, m * ‖u - v‖ ^ 2 ≤ (A u - A v) (u - v)

theorem isStronglyMonotoneDualOp_def (m : ℝ) (A : Y → StrongDual ℝ Y) :
    IsStronglyMonotoneDualOp m A ↔ ∀ u v : Y, m * ‖u - v‖ ^ 2 ≤ (A u - A v) (u - v) := Iff.rfl

@[simp, grind =] theorem isStronglyMonotoneDualOp_iff {m : ℝ} {A : Y → StrongDual ℝ Y} :
    IsStronglyMonotoneDualOp m A ↔ ∀ u v : Y, m * ‖u - v‖ ^ 2 ≤ (A u - A v) (u - v) := Iff.rfl

/-- `A : Y → StrongDual ℝ Y` is coercive if `α ‖v‖ * ‖v‖ ≤ (A v) v` with `α(s) → +∞`. -/
def IsCoerciveDualOp (A : Y → StrongDual ℝ Y) : Prop :=
  ∃ α : ℝ → ℝ, Tendsto α atTop atTop ∧ ∀ v : Y, α ‖v‖ * ‖v‖ ≤ (A v) v

theorem isCoerciveDualOp_def (A : Y → StrongDual ℝ Y) :
    IsCoerciveDualOp A ↔ ∃ α : ℝ → ℝ, Tendsto α atTop atTop ∧ ∀ v : Y, α ‖v‖ * ‖v‖ ≤ (A v) v :=
  Iff.rfl

@[simp, grind =] theorem isCoerciveDualOp_iff {A : Y → StrongDual ℝ Y} :
    IsCoerciveDualOp A ↔ ∃ α : ℝ → ℝ, Tendsto α atTop atTop ∧ ∀ v : Y, α ‖v‖ * ‖v‖ ≤ (A v) v :=
  Iff.rfl

/-- `A : Y → StrongDual ℝ Y` is hemicontinuous if `t ↦ (A (u + t • v)) w` is continuous on `ℝ`. -/
def IsHemicontinuousDualOp (A : Y → StrongDual ℝ Y) : Prop :=
  ∀ u v w : Y, Continuous (fun t : ℝ ↦ (A (u + t • v)) w)

theorem isHemicontinuousDualOp_def (A : Y → StrongDual ℝ Y) :
    IsHemicontinuousDualOp A ↔ ∀ u v w : Y, Continuous (fun t : ℝ ↦ (A (u + t • v)) w) := Iff.rfl

@[simp, grind =] theorem isHemicontinuousDualOp_iff {A : Y → StrongDual ℝ Y} :
    IsHemicontinuousDualOp A ↔ ∀ u v w : Y, Continuous (fun t : ℝ ↦ (A (u + t • v)) w) := Iff.rfl

/-- Brézis sequential pseudomonotonicity of `A : Y → StrongDual ℝ Y`. -/
def IsPseudomonotoneDualOp (A : Y → StrongDual ℝ Y) : Prop :=
  IsBoundedDualOp A ∧
    ∀ ⦃u : ℕ → Y⦄ ⦃u₀ : Y⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ Y (u n)) atTop (𝓝 (toWeakSpace ℝ Y u₀)) →
      limsup (fun n ↦ (((A (u n)) (u n - u₀) : ℝ) : EReal)) atTop ≤ 0 →
      ∀ y : Y, (((A u₀) (u₀ - y) : ℝ) : EReal) ≤
        liminf (fun n ↦ (((A (u n)) (u n - y) : ℝ) : EReal)) atTop

theorem isPseudomonotoneDualOp_def (A : Y → StrongDual ℝ Y) :
    IsPseudomonotoneDualOp A ↔
      IsBoundedDualOp A ∧
        ∀ ⦃u : ℕ → Y⦄ ⦃u₀ : Y⦄,
          Tendsto (fun n ↦ toWeakSpace ℝ Y (u n)) atTop (𝓝 (toWeakSpace ℝ Y u₀)) →
          limsup (fun n ↦ (((A (u n)) (u n - u₀) : ℝ) : EReal)) atTop ≤ 0 →
          ∀ y : Y, (((A u₀) (u₀ - y) : ℝ) : EReal) ≤
            liminf (fun n ↦ (((A (u n)) (u n - y) : ℝ) : EReal)) atTop := Iff.rfl

@[simp, grind =] theorem isPseudomonotoneDualOp_iff {A : Y → StrongDual ℝ Y} :
    IsPseudomonotoneDualOp A ↔
      IsBoundedDualOp A ∧
        ∀ ⦃u : ℕ → Y⦄ ⦃u₀ : Y⦄,
          Tendsto (fun n ↦ toWeakSpace ℝ Y (u n)) atTop (𝓝 (toWeakSpace ℝ Y u₀)) →
          limsup (fun n ↦ (((A (u n)) (u n - u₀) : ℝ) : EReal)) atTop ≤ 0 →
          ∀ y : Y, (((A u₀) (u₀ - y) : ℝ) : EReal) ≤
            liminf (fun n ↦ (((A (u n)) (u n - y) : ℝ) : EReal)) atTop := Iff.rfl

theorem IsStronglyMonotoneDualOp.isMonotoneDualOp {m : ℝ} {A : Y → StrongDual ℝ Y}
    (h : IsStronglyMonotoneDualOp m A) (hm : 0 ≤ m) : IsMonotoneDualOp A :=
  fun u v ↦ (mul_nonneg hm (sq_nonneg ‖u - v‖)).trans (h u v)

theorem IsStronglyMonotoneDualOp.isCoerciveDualOp {m : ℝ} {A : Y → StrongDual ℝ Y}
    (h : IsStronglyMonotoneDualOp m A) (hm : 0 < m) : IsCoerciveDualOp A := by
  refine ⟨fun s ↦ m * s - ‖A 0‖,
    tendsto_atTop_add_const_right atTop (-‖A 0‖) (tendsto_id.const_mul_atTop hm), fun v ↦ ?_⟩
  have hsm := h v 0; simp only [sub_zero, sub_apply] at hsm
  have habs : |(A 0) v| ≤ ‖A 0‖ * ‖v‖ := by simpa only [Real.norm_eq_abs] using (A 0).le_opNorm v
  nlinarith [neg_abs_le ((A 0) v)]

theorem IsPseudomonotoneDualOp.isBoundedDualOp {A : Y → StrongDual ℝ Y}
    (h : IsPseudomonotoneDualOp A) : IsBoundedDualOp A := h.1

private lemma isBounded_range_comp_of_isBoundedDualOp {A : Y → StrongDual ℝ Y}
    (hA : IsBoundedDualOp A) {u : ℕ → Y} (hu : IsBounded (range u)) :
    IsBounded (range fun n ↦ A (u n)) :=
  (hA hu).subset (by rintro _ ⟨n, rfl⟩; exact mem_image_of_mem A (mem_range_self n))

private lemma tendsto_zero_apply_of_isBounded_of_tendsto_zero {f : ℕ → StrongDual ℝ Y}
    (hf : IsBounded (range f)) {w : ℕ → Y} (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n ↦ (f n) (w n)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hf
  set B := max M 0
  refine squeeze_zero_norm (fun n ↦ (f n).le_opNorm (w n) |>.trans
    (mul_le_mul_of_nonneg_right ((hM (f n) (mem_range_self n)).trans (le_max_left M 0))
      (norm_nonneg _))) ?_
  simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hw).const_mul B

/-- **Pseudomonotonicity implies hemicontinuity.** -/
theorem IsPseudomonotoneDualOp.isHemicontinuousDualOp {A : Y → StrongDual ℝ Y}
    (hA : IsPseudomonotoneDualOp A) : IsHemicontinuousDualOp A := by
  intro u v w; rw [continuous_iff_seqContinuous]; intro t t₀ ht
  let x : ℕ → Y := fun n ↦ u + t n • v
  let x₀ : Y := u + t₀ • v
  have hx_norm : Tendsto x atTop (𝓝 x₀) := tendsto_const_nhds.add (ht.smul_const v)
  have hx_weak : Tendsto (fun n ↦ toWeakSpace ℝ Y (x n)) atTop (𝓝 (toWeakSpace ℝ Y x₀)) :=
    ((toWeakSpaceCLM ℝ Y).continuous.tendsto x₀).comp hx_norm
  have hpair0 : Tendsto (fun n ↦ (A (x n)) (x n - x₀)) atTop (𝓝 0) :=
    tendsto_zero_apply_of_isBounded_of_tendsto_zero
      (isBounded_range_comp_of_isBoundedDualOp hA.isBoundedDualOp hx_norm.cauchySeq.isBounded_range)
      (by simpa [sub_self] using hx_norm.sub_const x₀)
  have hls0 : limsup (fun n ↦ (((A (x n)) (x n - x₀) : ℝ) : EReal)) atTop ≤ 0 := by
    have hE : Tendsto (fun n ↦ (((A (x n)) (x n - x₀) : ℝ) : EReal)) atTop (𝓝 0) := by
      simpa using EReal.tendsto_coe.2 hpair0
    exact hE.limsup_eq.le
  have h_pos := hA.2 hx_weak hls0 (x₀ - w)
  have h_neg := hA.2 hx_weak hls0 (x₀ + w)
  have heq₁ (n : ℕ) : (A (x n)) (x n - (x₀ - w)) = (A (x n)) (x n - x₀) + (A (x n)) w := by
    rw [← map_add]; congr 1; abel
  have heq₂ (n : ℕ) : (A (x n)) (x n - (x₀ + w)) = (A (x n)) (x n - x₀) + -(A (x n)) w := by
    rw [← map_neg, ← map_add]; congr 1; abel
  simp only [sub_sub_cancel, heq₁, ereal_liminf_add_zero hpair0] at h_pos
  have h_neg' : (-(((A x₀) w : ℝ) : EReal)) ≤
      liminf (fun n ↦ ((-((A (x n)) w) : ℝ) : EReal)) atTop := by
    simpa only [show x₀ - (x₀ + w) = -w by abel, map_neg, EReal.coe_neg, heq₂,
      ereal_liminf_add_zero hpair0] using h_neg
  have h_sup : limsup (fun n ↦ (((A (x n)) w : ℝ) : EReal)) atTop ≤ (((A x₀) w : ℝ) : EReal) := by
    have hneg_fn : (fun n ↦ ((-((A (x n)) w) : ℝ) : EReal)) =
        -fun n ↦ (((A (x n)) w : ℝ) : EReal) := by ext n; simp
    rwa [hneg_fn, EReal.liminf_neg, EReal.neg_le_neg_iff] at h_neg'
  exact EReal.tendsto_coe.1 (tendsto_of_le_liminf_of_limsup_le h_pos h_sup)

/-- Every pseudomonotone `A` satisfies `0 ≤ liminf ⟪A u_n, u_n - u₀⟫` whenever `u_n ⇀ u₀`. -/
theorem IsPseudomonotoneDualOp.zero_le_liminf_apply_sub {A : Y → StrongDual ℝ Y}
    (hA : IsPseudomonotoneDualOp A) {u : ℕ → Y} {u₀ : Y}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ Y (u n)) atTop (𝓝 (toWeakSpace ℝ Y u₀))) :
    0 ≤ liminf (fun n ↦ (((A (u n)) (u n - u₀) : ℝ) : EReal)) atTop := by
  by_contra! hlt
  obtain ⟨c, hlc, hc0⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨φ, hφ, hφc⟩ := extraction_of_frequently_atTop
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hlc)
  have hls : limsup (fun k ↦ (((A (u (φ k))) (u (φ k) - u₀) : ℝ) : EReal)) atTop ≤ 0 :=
    ((limsup_le_limsup (Eventually.of_forall fun k ↦ (hφc k).le)).trans_eq
      (limsup_const (c : EReal))).trans hc0.le
  have h0 := hA.2 (hu.comp hφ.tendsto_atTop) hls u₀
  simp only [sub_self, map_zero, EReal.coe_zero] at h0
  have hle_c : liminf (fun k ↦ (((A (u (φ k))) (u (φ k) - u₀) : ℝ) : EReal)) atTop ≤ c :=
    (liminf_le_liminf (Eventually.of_forall fun k ↦ (hφc k).le)).trans_eq (liminf_const _)
  exact not_lt_of_ge (h0.trans hle_c) hc0

/-- **Monotone + hemicontinuous + bounded `⇒` pseudomonotone.** -/
theorem IsMonotoneDualOp.isPseudomonotoneDualOp {A : Y → StrongDual ℝ Y}
    (hmono : IsMonotoneDualOp A) (hhemi : IsHemicontinuousDualOp A) (hbdd : IsBoundedDualOp A) :
    IsPseudomonotoneDualOp A := by
  refine ⟨hbdd, fun u u₀ hu hls y ↦ ?_⟩
  have hstep : ∀ t : ℝ, 0 < t → t < 1 →
      (((A (u₀ + t • (y - u₀))) (u₀ - y) : ℝ) : EReal) ≤
        liminf (fun n ↦ (((A (u n)) (u n - y) : ℝ) : EReal)) atTop := fun t ht0 ht1 ↦ by
    let wt : Y := u₀ + t • (y - u₀)
    have hineq (n : ℕ) :
        (A wt) (u n - wt) - (1 - t) * (A (u n)) (u n - u₀) ≤ t * (A (u n)) (u n - y) := by
      have hm := hmono (u n) wt
      simp only [sub_apply, sub_nonneg] at hm
      have hlin : u n - wt = (1 - t) • (u n - u₀) + t • (u n - y) := by dsimp [wt]; module
      have hexp : (A (u n)) (u n - wt) =
          (1 - t) * (A (u n)) (u n - u₀) + t * (A (u n)) (u n - y) := by
        rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linarith
    have hAwt_lim : Tendsto (fun n ↦ (A wt) (u n - wt) - t * (A wt) (u₀ - y)) atTop (𝓝 0) := by
      have hw_eval := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hu (A wt)
      have h1 : Tendsto (fun n ↦ (A wt) (u n) - (A wt) wt) atTop (𝓝 ((A wt) (u₀ - wt))) := by
        simpa only [map_sub] using hw_eval.sub_const ((A wt) wt)
      rw [show u₀ - wt = t • (u₀ - y) by dsimp [wt]; module, map_smul, smul_eq_mul] at h1
      simpa [map_sub, sub_self] using h1.sub_const (t * (A wt) (u₀ - y))
    suffices ∀ ε : ℝ, 0 < ε → (((t * (A wt) (u₀ - y) - ε : ℝ) : EReal)) ≤
        (t : EReal) * liminf (fun n ↦ (((A (u n)) (u n - y) : ℝ) : EReal)) atTop by
      have hlim_le : (((t * (A wt) (u₀ - y) : ℝ) : EReal)) ≤
          (t : EReal) * liminf (fun n ↦ (((A (u n)) (u n - y) : ℝ) : EReal)) atTop := by
        by_contra! hgt
        obtain ⟨c, hrc, hclt⟩ := EReal.lt_iff_exists_real_btwn.1 hgt
        have hle := this _ (sub_pos.2 (EReal.coe_lt_coe_iff.1 hclt))
        rw [sub_sub_cancel] at hle; exact not_lt_of_ge hle hrc
      have hmul_inv := mul_le_mul_of_nonneg_left hlim_le (EReal.coe_nonneg.2 (inv_nonneg.2 ht0.le))
      rw [← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul] at hmul_inv
      rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ht0.ne', EReal.coe_one, one_mul] at
        hmul_inv
    intro ε hε
    have hev_a := eventually_lt_of_limsup_lt (hls.trans_lt (EReal.coe_lt_coe_iff.2 (half_pos hε)))
    have hev_w := hAwt_lim.eventually (Ioi_mem_nhds (neg_lt_zero.2 (half_pos hε)))
    have hev_all : ∀ᶠ n in atTop, ((t * (A wt) (u₀ - y) - ε : ℝ) : EReal) ≤
        (t : EReal) * (((A (u n)) (u n - y) : ℝ) : EReal) :=
      (hev_a.and hev_w).mono fun n ⟨ha, hw⟩ ↦ by
        rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
        have ha' : (A (u n)) (u n - u₀) < ε / 2 := EReal.coe_lt_coe_iff.1 ha
        have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1.le
        linarith [hineq n, show (1 - t) * (A (u n)) (u n - u₀) ≤ ε / 2 by nlinarith]
    rw [← EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ht0.le)
      (EReal.coe_ne_top t)]
    exact (liminf_const _).symm.trans_le (liminf_le_liminf hev_all)
  have heval_lim : Tendsto
      (fun k : ℕ ↦ (((A (u₀ + ((k : ℝ) + 2)⁻¹ • (y - u₀))) (u₀ - y) : ℝ) : EReal))
      atTop (𝓝 (((A u₀) (u₀ - y) : ℝ) : EReal)) :=
    EReal.tendsto_coe.2 (by simpa only [Function.comp_def, zero_smul, add_zero] using
      ((hhemi u₀ (y - u₀) (u₀ - y)).tendsto 0).comp tendsto_inv_add_two)
  exact isClosed_Iic.mem_of_tendsto heval_lim (Eventually.of_forall fun k ↦
    hstep _ (inv_pos.2 (by positivity))
      (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])))

/-- **Sum of pseudomonotone operators.** -/
theorem IsPseudomonotoneDualOp.add {A B : Y → StrongDual ℝ Y}
    (hA : IsPseudomonotoneDualOp A) (hB : IsPseudomonotoneDualOp B) :
    IsPseudomonotoneDualOp (A + B) := by
  refine ⟨fun S hS ↦ ((hA.isBoundedDualOp hS).add (hB.isBoundedDualOp hS)).subset ?_,
    fun u u₀ hu hls y ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact Set.add_mem_add (mem_image_of_mem A hx) (mem_image_of_mem B hx)
  · let a : ℕ → EReal := fun n ↦ (((A (u n)) (u n - u₀) : ℝ) : EReal)
    let b : ℕ → EReal := fun n ↦ (((B (u n)) (u n - u₀) : ℝ) : EReal)
    have hab_eq : (fun n ↦ ((((A + B) (u n)) (u n - u₀) : ℝ) : EReal)) = a + b := by
      ext n; simp [a, b, EReal.coe_add]
    have ha_sup : limsup a atTop ≤ 0 :=
      (add_zero _).symm.trans_le ((add_le_add le_rfl (hB.zero_le_liminf_apply_sub hu)).trans
        (EReal.le_limsup_add.trans (hab_eq ▸ hls)))
    have hb_sup : limsup b atTop ≤ 0 :=
      (add_zero _).symm.trans_le ((add_le_add le_rfl (hA.zero_le_liminf_apply_sub hu)).trans
        (EReal.le_limsup_add.trans ((add_comm b a).symm ▸ hab_eq ▸ hls)))
    have hsum_y : (fun n ↦ ((((A + B) (u n)) (u n - y) : ℝ) : EReal)) =
        (fun n ↦ (((A (u n)) (u n - y) : ℝ) : EReal)) +
          fun n ↦ (((B (u n)) (u n - y) : ℝ) : EReal) := by ext n; simp [EReal.coe_add]
    rw [hsum_y, show ((((A + B) u₀) (u₀ - y) : ℝ) : EReal) =
        (((A u₀) (u₀ - y) : ℝ) : EReal) + (((B u₀) (u₀ - y) : ℝ) : EReal) by simp [EReal.coe_add]]
    exact (add_le_add (hA.2 hu ha_sup y) (hB.2 hu hb_sup y)).trans EReal.le_liminf_add

end DualOperators

/-! ### First-kind variational inequalities: Minty's lemma, solvability, and Mosco stability -/

section FirstKindVI

section DefsAndMinty

variable {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `IsFirstKindVISol E A φ g u`: `u ∈ E` and `∀ z ∈ E, g (z - u) ≤ (A u) (z - u) + φ z - φ u`. -/
def IsFirstKindVISol (E : Set Y) (A : Y → StrongDual ℝ Y) (φ : Y → ℝ) (g : StrongDual ℝ Y)
    (u : Y) : Prop :=
  u ∈ E ∧ ∀ z ∈ E, g (z - u) ≤ (A u) (z - u) + φ z - φ u

theorem isFirstKindVISol_def (E : Set Y) (A : Y → StrongDual ℝ Y) (φ : Y → ℝ)
    (g : StrongDual ℝ Y) (u : Y) :
    IsFirstKindVISol E A φ g u ↔ u ∈ E ∧ ∀ z ∈ E, g (z - u) ≤ (A u) (z - u) + φ z - φ u := Iff.rfl

@[simp, grind =] theorem isFirstKindVISol_iff {E : Set Y} {A : Y → StrongDual ℝ Y} {φ : Y → ℝ}
    {g : StrongDual ℝ Y} {u : Y} :
    IsFirstKindVISol E A φ g u ↔ u ∈ E ∧ ∀ z ∈ E, g (z - u) ≤ (A u) (z - u) + φ z - φ u := Iff.rfl

/-- `IsMintyFirstKindVISol E A φ g u` means `u ∈ E` and
`∀ z ∈ E, g (z - u) ≤ (A z) (z - u) + φ z - φ u`. -/
def IsMintyFirstKindVISol (E : Set Y) (A : Y → StrongDual ℝ Y) (φ : Y → ℝ) (g : StrongDual ℝ Y)
    (u : Y) : Prop :=
  u ∈ E ∧ ∀ z ∈ E, g (z - u) ≤ (A z) (z - u) + φ z - φ u

theorem isMintyFirstKindVISol_def (E : Set Y) (A : Y → StrongDual ℝ Y) (φ : Y → ℝ)
    (g : StrongDual ℝ Y) (u : Y) :
    IsMintyFirstKindVISol E A φ g u ↔ u ∈ E ∧ ∀ z ∈ E, g (z - u) ≤ (A z) (z - u) + φ z - φ u :=
  Iff.rfl

@[simp, grind =] theorem isMintyFirstKindVISol_iff {E : Set Y} {A : Y → StrongDual ℝ Y} {φ : Y → ℝ}
    {g : StrongDual ℝ Y} {u : Y} :
    IsMintyFirstKindVISol E A φ g u ↔ u ∈ E ∧ ∀ z ∈ E, g (z - u) ≤ (A z) (z - u) + φ z - φ u :=
  Iff.rfl

/-- **Minty's lemma (forward direction).** -/
theorem IsFirstKindVISol.isMintyFirstKindVISol {E : Set Y} {A : Y → StrongDual ℝ Y}
    {φ : Y → ℝ} {g : StrongDual ℝ Y} {u : Y}
    (hu : IsFirstKindVISol E A φ g u) (hmono : IsMonotoneDualOp A) :
    IsMintyFirstKindVISol E A φ g u := by
  refine ⟨hu.1, fun z hz ↦ ?_⟩
  have hm := hmono z u; simp only [sub_apply, sub_nonneg] at hm; linarith [hu.2 z hz]

/-- **Minty's lemma (converse direction).** -/
theorem IsMintyFirstKindVISol.isFirstKindVISol {E : Set Y} {A : Y → StrongDual ℝ Y}
    {φ : Y → ℝ} {g : StrongDual ℝ Y} {u : Y}
    (hu : IsMintyFirstKindVISol E A φ g u) (hE : Convex ℝ E)
    (hhemi : IsHemicontinuousDualOp A) (hφ : ConvexOn ℝ Set.univ φ) :
    IsFirstKindVISol E A φ g u := by
  refine ⟨hu.1, fun z hz ↦ ?_⟩
  have hstep : ∀ t : ℝ, 0 < t → t < 1 →
      g (z - u) ≤ (A (u + t • (z - u))) (z - u) + φ z - φ u := fun t ht0 ht1 ↦ by
    let wt : Y := (1 - t) • u + t • z
    have hwt_eq : wt = u + t • (z - u) := by dsimp [wt]; module
    have hminty := hu.2 wt (hE hu.1 hz (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t))
    rw [show wt - u = t • (z - u) by rw [hwt_eq, add_sub_cancel_left], map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, hwt_eq] at hminty
    have hcv := hφ.2 (mem_univ u) (mem_univ z) (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hcv
    rw [show (1 - t) • u + t • z = u + t • (z - u) from hwt_eq] at hcv
    exact le_of_mul_le_mul_left (by linarith : t * g (z - u) ≤ _) ht0
  have hcont : Tendsto (fun k : ℕ ↦ (A (u + ((k : ℝ) + 2)⁻¹ • (z - u))) (z - u) + φ z - φ u)
      atTop (𝓝 ((A u) (z - u) + φ z - φ u)) := by
    have hA_lim : Tendsto (fun k : ℕ ↦ (A (u + ((k : ℝ) + 2)⁻¹ • (z - u))) (z - u))
        atTop (𝓝 ((A u) (z - u))) := by
      simpa only [Function.comp_def, zero_smul, add_zero] using
        ((hhemi u (z - u) (z - u)).tendsto 0).comp tendsto_inv_add_two
    exact (hA_lim.add_const (φ z)).sub_const (φ u)
  exact isClosed_Ici.mem_of_tendsto hcont (Eventually.of_forall fun k ↦
    hstep _ (inv_pos.2 (by positivity))
      (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])))

/-- **Quadratic a priori estimate** for `IsFirstKindVISol E A φ g u` relative to `z₀ ∈ E`. -/
theorem IsFirstKindVISol.mul_norm_sub_sq_le {E : Set Y} {A : Y → StrongDual ℝ Y}
    {φ : Y → ℝ} {g : StrongDual ℝ Y} {u : Y} (hu : IsFirstKindVISol E A φ g u)
    {m : ℝ} (hsm : IsStronglyMonotoneDualOp m A) {z₀ : Y} (hz₀ : z₀ ∈ E)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hminor : ∀ y : Y, -c₁ * ‖y‖ - c₂ ≤ φ y) :
    m * ‖u - z₀‖ ^ 2 ≤ (‖g - A z₀‖ + c₁) * ‖u - z₀‖ + (φ z₀ + c₁ * ‖z₀‖ + c₂) := by
  have hvi := hu.2 z₀ hz₀
  rw [show z₀ - u = -(u - z₀) from (neg_sub u z₀).symm, map_neg, map_neg] at hvi
  have hsm0 := hsm u z₀; simp only [sub_apply] at hsm0
  have hdual : (g - A z₀) (u - z₀) ≤ ‖g - A z₀‖ * ‖u - z₀‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (g - A z₀).le_opNorm (u - z₀))
  have hnorm_u : ‖u‖ ≤ ‖u - z₀‖ + ‖z₀‖ := by simpa [sub_add_cancel] using norm_add_le (u - z₀) z₀
  have hsub_apply : (g - A z₀) (u - z₀) = g (u - z₀) - (A z₀) (u - z₀) := rfl
  linarith [hminor u, mul_le_mul_of_nonneg_left hnorm_u hc₁]

/-- **Explicit a priori norm bound** for solutions of `IsFirstKindVISol E A φ g u` (`0 < m`). -/
theorem IsFirstKindVISol.norm_le {E : Set Y} {A : Y → StrongDual ℝ Y}
    {φ : Y → ℝ} {g : StrongDual ℝ Y} {u : Y} (hu : IsFirstKindVISol E A φ g u)
    {m : ℝ} (hsm : IsStronglyMonotoneDualOp m A) (hm : 0 < m) {z₀ : Y} (hz₀ : z₀ ∈ E)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hminor : ∀ y : Y, -c₁ * ‖y‖ - c₂ ≤ φ y) :
    ‖u‖ ≤ ‖z₀‖ + max 1 (((‖g - A z₀‖ + c₁) / m) + max 0 ((φ z₀ + c₁ * ‖z₀‖ + c₂) / m)) := by
  have hsq := hu.mul_norm_sub_sq_le hsm hz₀ hc₁ hminor
  set x : ℝ := ‖u - z₀‖
  set δ₁ : ℝ := (‖g - A z₀‖ + c₁) / m
  set δ₂ : ℝ := max 0 ((φ z₀ + c₁ * ‖z₀‖ + c₂) / m)
  have hδ₁ : 0 ≤ δ₁ := div_nonneg (add_nonneg (norm_nonneg _) hc₁) hm.le
  have hδ₂ : 0 ≤ δ₂ := le_max_left _ _
  have hx_sq : x ^ 2 ≤ δ₁ * x + δ₂ := by
    have hdiv : x ^ 2 ≤ ((‖g - A z₀‖ + c₁) * x + (φ z₀ + c₁ * ‖z₀‖ + c₂)) / m :=
      (le_div_iff₀ hm).2 (by linarith)
    rw [add_div, mul_div_right_comm] at hdiv
    exact hdiv.trans (add_le_add le_rfl (le_max_right _ _))
  have hx_le : x ≤ max 1 (δ₁ + δ₂) := by
    rcases le_or_gt x 1 with hx1 | hx1
    · exact hx1.trans (le_max_left _ _)
    · exact (le_of_mul_le_mul_right (by nlinarith : x * x ≤ (δ₁ + δ₂) * x)
        (by linarith)).trans (le_max_right _ _)
  have htri : ‖u‖ ≤ ‖z₀‖ + x := by
    rw [add_comm]
    simpa [sub_add_cancel] using norm_add_le (u - z₀) z₀
  exact htri.trans (add_le_add le_rfl hx_le)

end DefsAndMinty

section ReflexiveSolvabilityAndMosco

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Uniqueness** of first-kind variational inequality solutions under `0 < m`. -/
theorem IsFirstKindVISol.eq_of_isStronglyMonotoneDualOp {E : Set Y} {A : Y → StrongDual ℝ Y}
    {φ : Y → ℝ} {g : StrongDual ℝ Y} {u₁ u₂ : Y}
    (hu₁ : IsFirstKindVISol E A φ g u₁) (hu₂ : IsFirstKindVISol E A φ g u₂)
    {m : ℝ} (hsm : IsStronglyMonotoneDualOp m A) (hm : 0 < m) : u₁ = u₂ := by
  have h₁ := hu₁.2 u₂ hu₂.1
  rw [show u₂ - u₁ = -(u₁ - u₂) from (neg_sub u₁ u₂).symm, map_neg, map_neg] at h₁
  have hsm12 := hsm u₁ u₂; simp only [sub_apply] at hsm12
  have hsq_le : m * ‖u₁ - u₂‖ ^ 2 ≤ 0 := by linarith [hu₂.2 u₁ hu₁.1]
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
    (le_antisymm (nonpos_of_mul_nonpos_right hsq_le hm) (sq_nonneg _))))

/-- **Unique solvability of first-kind elliptic variational inequalities** in reflexive spaces. -/
theorem existsUnique_isFirstKindVISol
    (hY : Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {E : Set Y} (hE_ne : E.Nonempty) (hE_closed : IsClosed E) (hE_conv : Convex ℝ E)
    {A : Y → StrongDual ℝ Y} (hA : IsPseudomonotoneDualOp A)
    {m : ℝ} (hsm : IsStronglyMonotoneDualOp m A) (hm : 0 < m)
    {φ : Y → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_lsc : LowerSemicontinuous φ)
    (g : StrongDual ℝ Y) :
    ∃! u : Y, IsFirstKindVISol E A φ g u := by
  obtain ⟨z₀, hz₀⟩ := hE_ne
  obtain ⟨c₁, c₂, hc₁, hminor⟩ := exists_linear_lower_bound_of_convexOn_univ hφ_conv hφ_lsc
  set B : ℝ := ‖z₀‖ + max 1 (((‖g - A z₀‖ + c₁) / m) + max 0 ((φ z₀ + c₁ * ‖z₀‖ + c₂) / m))
  let R : ℝ := B + 1
  have hz₀_ER : z₀ ∈ E ∩ closedBall (0 : Y) R := ⟨hz₀, mem_closedBall_zero_iff.2
    ((le_add_of_nonneg_right (zero_le_one.trans (le_max_left _ _))).trans (by linarith))⟩
  let ER : Set Y := E ∩ closedBall (0 : Y) R
  have hER_conv : Convex ℝ ER := hE_conv.inter (convex_closedBall 0 R)
  let K : Set (WeakSpace ℝ Y) := toWeakSpace ℝ Y '' ER
  have hK_cpt : IsCompact K := TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hY
    (hE_closed.inter isClosed_closedBall) hER_conv (isBounded_closedBall.subset inter_subset_right)
  let F : WeakSpace ℝ Y → Set (WeakSpace ℝ Y) := fun wz ↦
    {wu | let z := (toWeakSpace ℝ Y).symm wz; let u := (toWeakSpace ℝ Y).symm wu
      g (z - u) ≤ (A z) (z - u) + φ z - φ u}
  have hmono : IsMonotoneDualOp A := hsm.isMonotoneDualOp hm.le
  have hF_kkm : IsKKMMapOn K F := by
    rw [isKKMMapOn_iff_finset]; intro S _ hSne wu hwu_hull
    by_contra hnot; simp only [mem_iUnion, not_exists] at hnot
    rw [Finset.convexHull_eq] at hwu_hull; obtain ⟨w, hw0, hw1, hcenter⟩ := hwu_hull
    let u : Y := (toWeakSpace ℝ Y).symm wu
    have hu_sum : ∑ wz ∈ S, w wz • (toWeakSpace ℝ Y).symm wz = u := by
      simpa only [Finset.centerMass_eq_of_sum_1 _ _ hw1, map_sum, map_smul, id_eq, u] using
        congrArg (toWeakSpace ℝ Y).symm hcenter
    let val : WeakSpace ℝ Y → ℝ := fun wz ↦
      (A u - g) ((toWeakSpace ℝ Y).symm wz - u) + φ ((toWeakSpace ℝ Y).symm wz) - φ u
    have hterm_lt : ∀ wz ∈ S, val wz < 0 := fun wz hwz ↦ by
      have hn : wu ∉ F wz := hnot wz hwz; simp only [F, mem_ofPred_eq, not_le] at hn
      have hm0 := hmono ((toWeakSpace ℝ Y).symm wz) u
      simp only [val, sub_apply, sub_nonneg] at hm0 ⊢; linarith
    have hsup_lt : S.sup' hSne val < 0 := (Finset.sup'_lt_iff hSne).2 hterm_lt
    have hsum_le : ∑ wz ∈ S, w wz * val wz ≤ S.sup' hSne val := by
      calc ∑ wz ∈ S, w wz * val wz ≤ ∑ wz ∈ S, w wz * S.sup' hSne val :=
            Finset.sum_le_sum fun wz hwz ↦
              mul_le_mul_of_nonneg_left (Finset.le_sup' val hwz) (hw0 wz hwz)
        _ = (∑ wz ∈ S, w wz) * S.sup' hSne val := (Finset.sum_mul _ _ _).symm
        _ = S.sup' hSne val := by rw [hw1, one_mul]
    have hlin_zero : ∑ wz ∈ S, w wz * ((A u - g) ((toWeakSpace ℝ Y).symm wz - u)) = 0 := by
      have h1 : ∑ wz ∈ S, w wz • ((toWeakSpace ℝ Y).symm wz - u) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, hu_sum, ← Finset.sum_smul, hw1, one_smul,
          sub_self]
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg (A u - g) h1
    have hφ_jensen : φ u ≤ ∑ wz ∈ S, w wz * φ ((toWeakSpace ℝ Y).symm wz) := by
      rw [← hu_sum]; exact ConvexOn.map_sum_le hφ_conv hw0 hw1 fun _ _ ↦ mem_univ _
    have hexp : ∑ wz ∈ S, w wz * val wz =
        (∑ wz ∈ S, w wz * ((A u - g) ((toWeakSpace ℝ Y).symm wz - u))) +
          (∑ wz ∈ S, w wz * φ ((toWeakSpace ℝ Y).symm wz)) - (∑ wz ∈ S, w wz) * φ u := by
      simp only [val, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul]
    rw [hexp, hlin_zero, hw1, zero_add, one_mul] at hsum_le; linarith
  have hF_closed : ∀ wz ∈ K, IsClosed (((↑) : K → WeakSpace ℝ Y) ⁻¹' F wz) := fun wz _ ↦ by
    let z : Y := (toWeakSpace ℝ Y).symm wz
    let ℓ : StrongDual ℝ Y := A z - g
    let ψ : Y → EReal := fun y ↦ ((φ y + ℓ y : ℝ) : EReal)
    have hψ_conv : Convex ℝ {p : Y × ℝ | ψ p.1 ≤ p.2} := by
      rintro ⟨x₁, r₁⟩ hp₁ ⟨x₂, r₂⟩ hp₂ a b ha hb hab
      simp only [ψ, mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, map_add, map_smul,
        EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
      have hcv := hφ_conv.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
      simp only [smul_eq_mul] at hcv; nlinarith
    have hψ_lsc : LowerSemicontinuous ψ :=
      continuous_coe_real_ereal.comp_lowerSemicontinuous
        (hφ_lsc.add ℓ.continuous.lowerSemicontinuous) EReal.coe_strictMono.monotone
    have hψ_wlsc := (lowerSemicontinuous_iff_weakSpace_of_convex_epigraph hψ_conv).1 hψ_lsc
    have hFz_eq : F wz =
        {wu : WeakSpace ℝ Y | ψ ((toWeakSpace ℝ Y).symm wu) ≤ ((φ z + ℓ z : ℝ) : EReal)} := by
      ext wu; simp only [F, ψ, ℓ, mem_ofPred_eq, EReal.coe_le_coe_iff, sub_apply, map_sub]
      constructor <;> intro h <;> linarith
    rw [hFz_eq]
    exact (hψ_wlsc.isClosed_preimage ((φ z + ℓ z : ℝ) : EReal)).preimage continuous_subtypeVal
  obtain ⟨wuR, ⟨uR, huR_ER, rfl⟩, hwuR_all⟩ :=
    hF_kkm.exists_mem_forall_mem_of_isCompact Subset.rfl ⟨_, mem_image_of_mem _ hz₀_ER⟩ hK_cpt
      (hER_conv.linear_image (toWeakSpace ℝ Y).toLinearMap) hF_closed
  have hminty_ER : IsMintyFirstKindVISol ER A φ g uR :=
    ⟨huR_ER, fun z hz ↦ by
      simpa only [F, mem_ofPred_eq, LinearEquiv.symm_apply_apply] using
        hwuR_all (toWeakSpace ℝ Y z) (mem_image_of_mem _ hz)⟩
  have hsol_ER : IsFirstKindVISol ER A φ g uR :=
    hminty_ER.isFirstKindVISol hER_conv hA.isHemicontinuousDualOp hφ_conv
  have huR_lt_R : ‖uR‖ < R := by
    have := hsol_ER.norm_le hsm hm hz₀_ER hc₁ hminor; dsimp [R]; linarith
  have hsol_E : IsFirstKindVISol E A φ g uR := by
    refine ⟨huR_ER.1, fun z hz ↦ ?_⟩
    have hgap : 0 < R - ‖uR‖ := sub_pos.2 huR_lt_R
    have hden : 0 < R - ‖uR‖ + ‖z - uR‖ + 1 := by linarith [norm_nonneg (z - uR)]
    let t : ℝ := (R - ‖uR‖) / (R - ‖uR‖ + ‖z - uR‖ + 1)
    have ht0 : 0 < t := div_pos hgap hden
    have ht1 : t < 1 := (div_lt_one hden).2 (by linarith [norm_nonneg (z - uR)])
    let w : Y := (1 - t) • uR + t • z
    have hw_eq : w = uR + t • (z - uR) := by dsimp [w]; module
    have hw_ER : w ∈ ER := by
      refine ⟨hE_conv huR_ER.1 hz (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t),
        mem_closedBall_zero_iff.2 ?_⟩
      have htri : ‖w‖ ≤ ‖uR‖ + t * ‖z - uR‖ := by
        rw [hw_eq]; exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg ht0.le])
      have htle : t * ‖z - uR‖ ≤ R - ‖uR‖ := by
        dsimp [t]; rw [div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith [norm_nonneg (z - uR)]
      linarith
    have hvi := hsol_ER.2 w hw_ER
    rw [show w - uR = t • (z - uR) by rw [hw_eq, add_sub_cancel_left], map_smul, map_smul,
      smul_eq_mul, smul_eq_mul] at hvi
    have hcv := hφ_conv.2 (mem_univ uR) (mem_univ z) (sub_nonneg.2 ht1.le) ht0.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hcv
    exact le_of_mul_le_mul_left (by linarith : t * g (z - uR) ≤ _) ht0
  exact ⟨uR, hsol_E, fun v hv ↦ hv.eq_of_isStronglyMonotoneDualOp hsol_E hsm hm⟩

/-- **Mosco perturbation strong convergence** for first-kind variational inequalities. -/
theorem tendsto_of_isFirstKindVISol_of_setTendstoMosco
    (hY : Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {E : ℕ → Set Y} {E₀ : Set Y} (hMosco : SetTendstoMosco E E₀)
    {A : Y → StrongDual ℝ Y} (hA : IsPseudomonotoneDualOp A)
    {m : ℝ} (hsm : IsStronglyMonotoneDualOp m A) (hm : 0 < m)
    {φ : Y → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_lsc : LowerSemicontinuous φ)
    {g : ℕ → StrongDual ℝ Y} {g₀ : StrongDual ℝ Y} (hg : Tendsto g atTop (𝓝 g₀))
    {u : ℕ → Y} (hu : ∀ n, IsFirstKindVISol (E n) A φ (g n) (u n))
    {u₀ : Y} (hu₀ : IsFirstKindVISol E₀ A φ g₀ u₀) :
    Tendsto u atTop (𝓝 u₀) := by
  have : CompleteSpace Y := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hY
  have hφ_cont : Continuous φ := continuous_of_convexOn_univ_of_lowerSemicontinuous hφ_conv hφ_lsc
  have hφ_wlsc : SeqLowerSemicontinuous (fun w : WeakSpace ℝ Y ↦ φ ((toWeakSpace ℝ Y).symm w)) :=
    (hφ_conv.quasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm (𝕜 := ℝ)
      hφ_lsc).seqLowerSemicontinuous
  obtain ⟨c₁, c₂, hc₁, hminor⟩ := exists_linear_lower_bound_of_convexOn_univ hφ_conv hφ_lsc
  obtain ⟨w₀, hw₀_mem, hw₀_lim⟩ := hMosco.exists_tendsto hu₀.1
  have hw₀_bdd : IsBounded (range w₀) := hw₀_lim.cauchySeq.isBounded_range
  obtain ⟨Mw, hMw⟩ := isBounded_iff_forall_norm_le.1 hw₀_bdd
  obtain ⟨MAw, hMAw⟩ := isBounded_iff_forall_norm_le.1
    (isBounded_range_comp_of_isBoundedDualOp hA.isBoundedDualOp hw₀_bdd)
  obtain ⟨Mg, hMg⟩ := isBounded_iff_forall_norm_le.1 hg.cauchySeq.isBounded_range
  obtain ⟨Mφ, hMφ⟩ := isBounded_iff_forall_norm_le.1
    ((hφ_cont.tendsto u₀).comp hw₀_lim).cauchySeq.isBounded_range
  have hu_bdd : IsBounded (range u) := by
    set Cw := max Mw 0; set CgA := max Mg 0 + max MAw 0; set Cφ := max Mφ 0
    refine isBounded_iff_forall_norm_le.2
      ⟨Cw + max 1 (((CgA + c₁) / m) + max 0 ((Cφ + c₁ * Cw + c₂) / m)), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hn_le := (hu n).norm_le hsm hm (hw₀_mem n) hc₁ hminor
    have hw_n : ‖w₀ n‖ ≤ Cw := (hMw (w₀ n) (mem_range_self n)).trans (le_max_left _ _)
    have hgA_n : ‖g n - A (w₀ n)‖ ≤ CgA := (norm_sub_le _ _).trans (add_le_add
      ((hMg (g n) (mem_range_self n)).trans (le_max_left _ _))
      ((hMAw (A (w₀ n)) (mem_range_self n)).trans (le_max_left _ _)))
    have hnormφ : ‖φ (w₀ n)‖ ≤ Mφ := hMφ (φ (w₀ n)) (mem_range_self n)
    have hφ_n : φ (w₀ n) ≤ Cφ :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hnormφ).trans (le_max_left _ _))
    have hdiv₁ : (‖g n - A (w₀ n)‖ + c₁) / m ≤ (CgA + c₁) / m :=
      div_le_div_of_nonneg_right (by linarith) hm.le
    have hdiv₂ : (φ (w₀ n) + c₁ * ‖w₀ n‖ + c₂) / m ≤ (Cφ + c₁ * Cw + c₂) / m :=
      div_le_div_of_nonneg_right (by nlinarith [norm_nonneg (w₀ n)]) hm.le
    exact hn_le.trans (add_le_add hw_n (max_le_max le_rfl
      (add_le_add hdiv₁ (max_le_max le_rfl hdiv₂))))
  have hAu_bdd := isBounded_range_comp_of_isBoundedDualOp hA.isBoundedDualOp hu_bdd
  have hdual_pair_zero : ∀ {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {d : ℕ → Y}
      (hd_weak : Tendsto (fun j ↦ toWeakSpace ℝ Y (d j)) atTop (𝓝 (toWeakSpace ℝ Y 0))),
      Tendsto (fun j ↦ (g (ψ j)) (d j)) atTop (𝓝 0) := fun {ψ} hψ {d} hd_weak ↦ by
    obtain ⟨Md, hMd⟩ := isBounded_iff_forall_norm_le.1 hd_weak.isBounded_range_of_toWeakSpace
    set Bd := max Md 0
    have hsub0 : Tendsto (fun j ↦ (g (ψ j) - g₀) (d j)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun j ↦ (g (ψ j) - g₀).le_opNorm (d j) |>.trans
        (mul_le_mul_of_nonneg_left ((hMd (d j) (mem_range_self j)).trans (le_max_left Md 0))
          (norm_nonneg _))) ?_
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (hg.comp hψ.tendsto_atTop)).mul_const Bd
    have hg0 : Tendsto (fun j ↦ g₀ (d j)) atTop (𝓝 0) := by
      simpa only [map_zero] using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hd_weak g₀
    simpa only [sub_apply, sub_add_cancel, add_zero] using hsub0.add hg0
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨σ₁, _, hns_mono⟩ := strictMono_subseq_of_tendsto_atTop hns
  let ρ : ℕ → ℕ := ns ∘ σ₁
  obtain ⟨Mu, hMu⟩ := isBounded_iff_forall_norm_le.1 hu_bdd
  have hball_seq : IsSeqCompact (toWeakSpace ℝ Y '' closedBall (0 : Y) Mu) :=
    (TauCeti.isCompact_toWeakSpace_iff_isSeqCompact (𝕜 := ℝ)).1
      (TauCeti.isCompact_toWeakSpace_closedBall hY 0 Mu)
  obtain ⟨wv₀, -, τ, hτ, hv_weak0⟩ := hball_seq fun k ↦
    mem_image_of_mem _ (mem_closedBall_zero_iff.2 (hMu _ (mem_range_self (ρ k))))
  let v₀ : Y := (toWeakSpace ℝ Y).symm wv₀
  let ψ : ℕ → ℕ := ρ ∘ τ
  have hψ : StrictMono ψ := hns_mono.comp hτ
  have hv_weak : Tendsto (fun j ↦ toWeakSpace ℝ Y (u (ψ j))) atTop (𝓝 (toWeakSpace ℝ Y v₀)) := by
    simpa only [Function.comp_def, ψ, v₀, LinearEquiv.apply_symm_apply] using hv_weak0
  have hv₀_E₀ : v₀ ∈ E₀ := hMosco.mem_of_tendsto_toWeakSpace hψ (fun j ↦ (hu (ψ j)).1) hv_weak
  let v : ℕ → Y := fun j ↦ u (ψ j)
  have hAv_bdd : IsBounded (range fun j ↦ A (v j)) :=
    hAu_bdd.subset (by rintro _ ⟨j, rfl⟩; exact mem_range_self _)
  have hφ_inf : ((φ v₀ : ℝ) : EReal) ≤ liminf (fun j ↦ ((φ (v j) : ℝ) : EReal)) atTop := by
    simpa only [LinearEquiv.symm_apply_apply] using
      seqLowerSemicontinuous_real_iff_le_liminf_ereal.1 hφ_wlsc (toWeakSpace ℝ Y v₀) hv_weak
  obtain ⟨η, hη_E, hη_lim⟩ := hMosco.exists_tendsto hv₀_E₀
  have hηψ_lim : Tendsto (fun j ↦ η (ψ j)) atTop (𝓝 v₀) := hη_lim.comp hψ.tendsto_atTop
  have hls_v₀ : limsup (fun j ↦ (((A (v j)) (v j - v₀) : ℝ) : EReal)) atTop ≤ 0 := by
    have hvi_η (j : ℕ) : (A (v j)) (v j - v₀) ≤
        ((A (v j)) (η (ψ j) - v₀) + (g (ψ j)) (v j - η (ψ j)) + (φ (η (ψ j)) - φ v₀)) +
          (φ v₀ - φ (v j)) := by
      have h := (hu (ψ j)).2 (η (ψ j)) (hη_E (ψ j))
      rw [show η (ψ j) - v j = -(v j - η (ψ j)) from (neg_sub _ _).symm, map_neg, map_neg] at h
      have hsplit : (A (v j)) (v j - v₀) =
          (A (v j)) (v j - η (ψ j)) + (A (v j)) (η (ψ j) - v₀) := by rw [← map_add]; congr 1; abel
      linarith
    have hA_η0 : Tendsto (fun j ↦ (A (v j)) (η (ψ j) - v₀)) atTop (𝓝 0) :=
      tendsto_zero_apply_of_isBounded_of_tendsto_zero hAv_bdd
        (by simpa [sub_self] using hηψ_lim.sub_const v₀)
    have hg_η0 : Tendsto (fun j ↦ (g (ψ j)) (v j - η (ψ j))) atTop (𝓝 0) :=
      hdual_pair_zero hψ (by
        have hη_w : Tendsto (fun j ↦ toWeakSpace ℝ Y (η (ψ j))) atTop (𝓝 (toWeakSpace ℝ Y v₀)) :=
          ((toWeakSpaceCLM ℝ Y).continuous.tendsto v₀).comp hηψ_lim
        simpa only [v, map_sub, map_zero, sub_self] using hv_weak.sub hη_w)
    have hφ_η0 : Tendsto (fun j ↦ φ (η (ψ j)) - φ v₀) atTop (𝓝 0) := by
      simpa [sub_self] using ((hφ_cont.tendsto v₀).comp hηψ_lim).sub_const (φ v₀)
    have herr0 : Tendsto
        (fun j ↦ (A (v j)) (η (ψ j) - v₀) + (g (ψ j)) (v j - η (ψ j)) + (φ (η (ψ j)) - φ v₀))
        atTop (𝓝 0) := by simpa using (hA_η0.add hg_η0).add hφ_η0
    exact (limsup_le_limsup (Eventually.of_forall fun j ↦ EReal.coe_le_coe_iff.2 (hvi_η j))).trans
      ((ereal_limsup_add_zero herr0).trans_le
        ((ereal_limsup_const_sub (φ v₀) (fun j ↦ φ (v j))).trans_le (EReal.sub_nonpos.2 hφ_inf)))
  have hv₀_sol : IsFirstKindVISol E₀ A φ g₀ v₀ := by
    refine ⟨hv₀_E₀, fun z hz ↦ ?_⟩
    obtain ⟨zn, hzn_E, hzn_lim⟩ := hMosco.exists_tendsto hz
    have hznψ_lim : Tendsto (fun j ↦ zn (ψ j)) atTop (𝓝 z) := hzn_lim.comp hψ.tendsto_atTop
    have hA_z_err : Tendsto (fun j ↦ (A (v j)) (zn (ψ j) - z)) atTop (𝓝 0) :=
      tendsto_zero_apply_of_isBounded_of_tendsto_zero hAv_bdd
        (by simpa [sub_self] using hznψ_lim.sub_const z)
    have hv_sub_zn_weak : Tendsto (fun j ↦ toWeakSpace ℝ Y ((v j - zn (ψ j)) - (v₀ - z)))
        atTop (𝓝 (toWeakSpace ℝ Y 0)) := by
      have hzn_w : Tendsto (fun j ↦ toWeakSpace ℝ Y (zn (ψ j))) atTop (𝓝 (toWeakSpace ℝ Y z)) :=
        ((toWeakSpaceCLM ℝ Y).continuous.tendsto z).comp hznψ_lim
      simpa only [v, map_sub, map_zero, sub_self] using
        (hv_weak.sub hzn_w).sub_const (toWeakSpace ℝ Y v₀ - toWeakSpace ℝ Y z)
    have hg_z_err : Tendsto (fun j ↦ (g (ψ j)) (v j - zn (ψ j)) - g₀ (v₀ - z)) atTop (𝓝 0) := by
      have hg_diff : Tendsto (fun j ↦ (g (ψ j) - g₀) (v₀ - z)) atTop (𝓝 0) :=
        squeeze_zero_norm (fun j ↦ (g (ψ j) - g₀).le_opNorm (v₀ - z))
          (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1
            (hg.comp hψ.tendsto_atTop)).mul_const ‖v₀ - z‖)
      have hadd0 : Tendsto
          (fun j ↦ (g (ψ j)) ((v j - zn (ψ j)) - (v₀ - z)) + (g (ψ j) - g₀) (v₀ - z))
          atTop (𝓝 0) := by
        simpa using (hdual_pair_zero hψ hv_sub_zn_weak).add hg_diff
      refine hadd0.congr fun j ↦ ?_
      have hsub_eval : (g (ψ j) - g₀) (v₀ - z) = (g (ψ j)) (v₀ - z) - g₀ (v₀ - z) := rfl
      rw [hsub_eval, map_sub]; ring
    have hφ_z_err : Tendsto (fun j ↦ φ (zn (ψ j)) - φ z) atTop (𝓝 0) := by
      simpa [sub_self] using ((hφ_cont.tendsto z).comp hznψ_lim).sub_const (φ z)
    have hvi_zn (j : ℕ) : (A (v j)) (v j - z) ≤
        ((A (v j)) (zn (ψ j) - z) + ((g (ψ j)) (v j - zn (ψ j)) - g₀ (v₀ - z)) +
          (φ (zn (ψ j)) - φ z)) + ((g₀ (v₀ - z) + φ z) - φ (v j)) := by
      have h := (hu (ψ j)).2 (zn (ψ j)) (hzn_E (ψ j))
      rw [show zn (ψ j) - v j = -(v j - zn (ψ j)) from (neg_sub _ _).symm, map_neg, map_neg] at h
      have hsplit : (A (v j)) (v j - z) =
          (A (v j)) (v j - zn (ψ j)) + (A (v j)) (zn (ψ j) - z) := by rw [← map_add]; congr 1; abel
      linarith
    have herr_z : Tendsto (fun j ↦ (A (v j)) (zn (ψ j) - z) +
        ((g (ψ j)) (v j - zn (ψ j)) - g₀ (v₀ - z)) + (φ (zn (ψ j)) - φ z)) atTop (𝓝 0) := by
      simpa using (hA_z_err.add hg_z_err).add hφ_z_err
    have hchain : (((A v₀) (v₀ - z) : ℝ) : EReal) ≤ ((g₀ (v₀ - z) + φ z - φ v₀ : ℝ) : EReal) := by
      have hle_ls : liminf (fun j ↦ (((A (v j)) (v j - z) : ℝ) : EReal)) atTop ≤
          limsup (fun j ↦ (((A (v j)) (v j - z) : ℝ) : EReal)) atTop := liminf_le_limsup
      exact (hA.2 hv_weak hls_v₀ z).trans <| hle_ls.trans <|
        (limsup_le_limsup (Eventually.of_forall fun j ↦ EReal.coe_le_coe_iff.2 (hvi_zn j))).trans <|
          (ereal_limsup_add_zero herr_z).trans_le <|
            (ereal_limsup_const_sub (g₀ (v₀ - z) + φ z) (fun j ↦ φ (v j))).trans_le <| by
              rw [EReal.coe_sub, sub_eq_add_neg, sub_eq_add_neg]
              exact add_le_add le_rfl (EReal.neg_le_neg_iff.2 hφ_inf)
    have hreal := EReal.coe_le_coe_iff.1 hchain
    rw [show z - v₀ = -(v₀ - z) from (neg_sub v₀ z).symm, map_neg, map_neg]; linarith
  have hv₀_eq : v₀ = u₀ := hv₀_sol.eq_of_isStronglyMonotoneDualOp hu₀ hsm hm
  have hv_weak_u₀ : Tendsto (fun j ↦ toWeakSpace ℝ Y (v j)) atTop (𝓝 (toWeakSpace ℝ Y u₀)) :=
    hv₀_eq ▸ hv_weak
  have hls_u₀ : limsup (fun j ↦ (((A (v j)) (v j - u₀) : ℝ) : EReal)) atTop ≤ 0 :=
    hv₀_eq ▸ hls_v₀
  have hAu₀_lim : Tendsto (fun j ↦ -(A u₀) (v j - u₀)) atTop (𝓝 0) := by
    have heval := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hv_weak_u₀ (A u₀)
    simpa [map_sub, sub_self] using (heval.sub_const ((A u₀) u₀)).neg
  have hsq_ls : limsup (fun j ↦ ((m * ‖v j - u₀‖ ^ 2 : ℝ) : EReal)) atTop ≤ 0 := by
    have hineq (j : ℕ) : m * ‖v j - u₀‖ ^ 2 ≤ -(A u₀) (v j - u₀) + (A (v j)) (v j - u₀) := by
      have h := hsm (v j) u₀; simp only [sub_apply] at h; linarith
    exact (limsup_le_limsup (Eventually.of_forall fun j ↦ EReal.coe_le_coe_iff.2 (hineq j))).trans
      ((ereal_limsup_add_zero hAu₀_lim).trans_le hls_u₀)
  have hsq_lim : Tendsto (fun j ↦ m * ‖v j - u₀‖ ^ 2) atTop (𝓝 0) :=
    EReal.tendsto_coe.1 (tendsto_of_le_liminf_of_limsup_le
      ((liminf_const (0 : EReal)).symm.trans_le
        (liminf_le_liminf (Eventually.of_forall fun _ ↦ EReal.coe_nonneg.2 (by positivity))))
      hsq_ls)
  have hnorm_sq_lim : Tendsto (fun j ↦ ‖v j - u₀‖ ^ 2) atTop (𝓝 0) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul, mul_zero] using
      hsq_lim.const_mul m⁻¹
  have hnorm_lim : Tendsto (fun j ↦ ‖v j - u₀‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_lim
  exact ⟨σ₁ ∘ τ, tendsto_iff_norm_sub_tendsto_zero.2 hnorm_lim⟩

/-- **Combined unique solvability and Mosco perturbation stability.** -/
theorem existsUnique_and_tendsto_isFirstKindVISol_of_setTendstoMosco
    (hY : Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {E : ℕ → Set Y} (hE_ne : ∀ n, (E n).Nonempty) (hE_closed : ∀ n, IsClosed (E n))
    (hE_conv : ∀ n, Convex ℝ (E n))
    {E₀ : Set Y} (hE₀_ne : E₀.Nonempty) (hE₀_closed : IsClosed E₀) (hE₀_conv : Convex ℝ E₀)
    (hMosco : SetTendstoMosco E E₀)
    {A : Y → StrongDual ℝ Y} (hA : IsPseudomonotoneDualOp A)
    {m : ℝ} (hsm : IsStronglyMonotoneDualOp m A) (hm : 0 < m)
    {φ : Y → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_lsc : LowerSemicontinuous φ)
    {g : ℕ → StrongDual ℝ Y} {g₀ : StrongDual ℝ Y} (hg : Tendsto g atTop (𝓝 g₀)) :
    (∀ n, ∃! u, IsFirstKindVISol (E n) A φ (g n) u) ∧
      ∃! u₀, IsFirstKindVISol E₀ A φ g₀ u₀ ∧
        ∀ u : ℕ → Y, (∀ n, IsFirstKindVISol (E n) A φ (g n) (u n)) → Tendsto u atTop (𝓝 u₀) := by
  have hex_n (n : ℕ) :=
    existsUnique_isFirstKindVISol hY (hE_ne n) (hE_closed n) (hE_conv n) hA hsm hm hφ_conv hφ_lsc
      (g n)
  obtain ⟨u₀, hu₀, hu₀_uniq⟩ :=
    existsUnique_isFirstKindVISol hY hE₀_ne hE₀_closed hE₀_conv hA hsm hm hφ_conv hφ_lsc g₀
  exact ⟨hex_n, u₀, ⟨hu₀, fun u hu ↦
    tendsto_of_isFirstKindVISol_of_setTendstoMosco hY hMosco hA hsm hm hφ_conv hφ_lsc hg hu hu₀⟩,
    fun v ⟨hv, _⟩ ↦ hu₀_uniq v hv⟩

end ReflexiveSolvabilityAndMosco

end FirstKindVI

/-! ### Infinite-dimensional `ℓ²(ℕ)` witness and sharpness of `0 < m` -/

section Witnesses

/-- **Nontrivial infinite-dimensional witness on `ℓ²(ℕ)`** with shifting closed balls `E n ≠ E₀`. -/
theorem exists_lp_two_mosco_pseudomonotone_vi_witness :
    ∃ (E : ℕ → Set (lp (fun _ : ℕ ↦ ℝ) 2)) (E₀ : Set (lp (fun _ : ℕ ↦ ℝ) 2))
      (A : lp (fun _ : ℕ ↦ ℝ) 2 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (φ : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ)
      (g : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (g₀ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) (u₀ : lp (fun _ : ℕ ↦ ℝ) 2),
      u₀ ≠ 0 ∧ (∀ n, E n ≠ E₀) ∧ SetTendstoMosco E E₀ ∧
        IsPseudomonotoneDualOp A ∧ IsStronglyMonotoneDualOp 1 A ∧
        ConvexOn ℝ Set.univ φ ∧ LowerSemicontinuous φ ∧ Tendsto g atTop (𝓝 g₀) ∧
        (∀ n, IsFirstKindVISol (E n) A φ (g n) (u n)) ∧
        IsFirstKindVISol E₀ A φ g₀ u₀ ∧ Tendsto u atTop (𝓝 u₀) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  have hH_refl : Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  let e₀ : H := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1; rw [lp.norm_single two_pos, norm_one]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
  let c : ℕ → H := fun n ↦ ((n : ℝ) + 1)⁻¹ • e₀
  have hc_lim : Tendsto c atTop (𝓝 0) := by
    simpa only [c, one_div, zero_smul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const e₀
  let E : ℕ → Set H := fun n ↦ closedBall (c n) 1
  let E₀ : Set H := closedBall 0 1
  have hE_ne_E₀ (n : ℕ) : E n ≠ E₀ := fun hEq ↦ by
    have hmem0 : -e₀ ∈ E₀ := by simp [E₀, he₀_norm]
    rw [← hEq, mem_closedBall, dist_eq_norm,
      show -e₀ - c n = -((1 + ((n : ℝ) + 1)⁻¹) • e₀) by dsimp [c]; module,
      norm_neg, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)] at hmem0
    linarith [inv_pos.2 (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hMosco : SetTendstoMosco E E₀ := by
    refine ⟨fun φs hφs z z₀ hz hlim ↦ ?_, fun z₀ hz₀ ↦ ⟨fun n ↦ z₀ + c n, fun n ↦ ?_, ?_⟩⟩
    · have hcφ_weak :=
        ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp (hc_lim.comp hφs.tendsto_atTop)
      have hdiff_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (z k - c (φs k))) atTop
          (𝓝 (toWeakSpace ℝ H z₀)) := by
        simpa only [Function.comp_def, toWeakSpaceCLM_apply, map_sub, map_zero,
          sub_zero] using hlim.sub hcφ_weak
      have hdiff_mem (k : ℕ) : z k - c (φs k) ∈ E₀ := by
        simpa only [E, E₀, mem_closedBall, dist_eq_norm, sub_zero] using hz k
      exact isSeqClosed_toWeakSpace_image_iff.1
        ((convex_closedBall (0 : H) 1).isClosed_toWeakSpace_image ℝ isClosed_closedBall).isSeqClosed
        hdiff_mem hdiff_weak
    · simpa only [E, E₀, mem_closedBall, dist_eq_norm, add_sub_cancel_right, sub_zero] using hz₀
    · simpa only [add_zero] using tendsto_const_nhds.add hc_lim
  let A : H → StrongDual ℝ H := fun u ↦ InnerProductSpace.toDual ℝ H u
  have hsm : IsStronglyMonotoneDualOp 1 A := fun u v ↦ by
    simp only [A, ← map_sub, InnerProductSpace.toDual_apply_apply,
      real_inner_self_eq_norm_sq, one_mul, le_rfl]
  have hbdd : IsBoundedDualOp A := fun _ hS ↦
    (InnerProductSpace.toDual ℝ H).lipschitzWith.isBounded_image hS
  have hhemi : IsHemicontinuousDualOp A := fun u v w ↦
    (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
      ((InnerProductSpace.toDual ℝ H).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const)))
  have hA : IsPseudomonotoneDualOp A :=
    (hsm.isMonotoneDualOp zero_le_one).isPseudomonotoneDualOp hhemi hbdd
  let φ : H → ℝ := fun u ↦ ‖u‖
  let g : ℕ → StrongDual ℝ H := fun n ↦ InnerProductSpace.toDual ℝ H ((2 : ℝ) • e₀ + c n)
  let g₀ : StrongDual ℝ H := InnerProductSpace.toDual ℝ H ((2 : ℝ) • e₀)
  have hg_lim : Tendsto g atTop (𝓝 g₀) :=
    ((InnerProductSpace.toDual ℝ H).continuous.tendsto ((2 : ℝ) • e₀)).comp
      (by simpa only [add_zero] using tendsto_const_nhds.add hc_lim)
  have hu₀_sol : IsFirstKindVISol E₀ A φ g₀ e₀ := by
    refine ⟨mem_closedBall_zero_iff.2 he₀_norm.le, fun z _ ↦ ?_⟩
    simp only [A, g₀, φ, InnerProductSpace.toDual_apply_apply, he₀_norm]
    have h2 : inner ℝ ((2 : ℝ) • e₀) (z - e₀) = 2 * inner ℝ e₀ (z - e₀) :=
      real_inner_smul_left _ _ _
    have hexp : inner ℝ e₀ (z - e₀) = inner ℝ e₀ z - 1 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, he₀_norm, one_pow]
    have hcs : inner ℝ e₀ z ≤ ‖z‖ := (le_abs_self _).trans
      ((abs_real_inner_le_norm e₀ z).trans_eq (by rw [he₀_norm, one_mul]))
    linarith
  obtain ⟨hex_n, -⟩ := existsUnique_and_tendsto_isFirstKindVISol_of_setTendstoMosco hH_refl
    (fun n ↦ ⟨c n, mem_closedBall_self zero_le_one⟩) (fun _ ↦ isClosed_closedBall)
    (fun n ↦ convex_closedBall (c n) 1) ⟨0, mem_closedBall_self zero_le_one⟩ isClosed_closedBall
    (convex_closedBall 0 1) hMosco hA hsm zero_lt_one convexOn_univ_norm
    continuous_norm.lowerSemicontinuous hg_lim
  choose u hu_sol _ using hex_n
  exact ⟨E, E₀, A, φ, g, g₀, u, e₀, he₀_ne, hE_ne_E₀, hMosco, hA, hsm, convexOn_univ_norm,
    continuous_norm.lowerSemicontinuous, hg_lim, hu_sol, hu₀_sol,
    tendsto_of_isFirstKindVISol_of_setTendstoMosco hH_refl hMosco hA hsm zero_lt_one
      convexOn_univ_norm continuous_norm.lowerSemicontinuous hg_lim hu_sol hu₀_sol⟩

/-- **Sharpness of `0 < m` in `existsUnique_isFirstKindVISol`** (both uniqueness and existence fail
at `m = 0` on `ℓ²(ℕ)`). -/
theorem not_existsUnique_and_not_exists_isFirstKindVISol_lp_two_zero :
    IsPseudomonotoneDualOp (0 : lp (fun _ : ℕ ↦ ℝ) 2 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      IsStronglyMonotoneDualOp 0
        (0 : lp (fun _ : ℕ ↦ ℝ) 2 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      ¬ (∃! u : lp (fun _ : ℕ ↦ ℝ) 2, IsFirstKindVISol Set.univ 0 0 0 u) ∧
      ∃ g : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
        ¬ ∃ u : lp (fun _ : ℕ ↦ ℝ) 2, IsFirstKindVISol Set.univ 0 0 g u := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1; rw [lp.norm_single two_pos, norm_one]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
  have hsm0 : IsStronglyMonotoneDualOp 0
      (0 : lp (fun _ : ℕ ↦ ℝ) 2 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := fun _ _ ↦ by simp
  have hA : IsPseudomonotoneDualOp
      (0 : lp (fun _ : ℕ ↦ ℝ) 2 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    (hsm0.isMonotoneDualOp le_rfl).isPseudomonotoneDualOp (fun _ _ _ ↦ continuous_const)
      (fun _ _ ↦ (isBounded_singleton
        (x := (0 : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)))).subset
          (by rintro _ ⟨_, _, rfl⟩; rfl))
  refine ⟨hA, hsm0, fun ⟨u, _, hu_uniq⟩ ↦ ?_,
    InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) e₀, fun ⟨u, hu⟩ ↦ ?_⟩
  · exact he₀_ne ((hu_uniq e₀ ⟨mem_univ e₀, fun _ _ ↦ by simp⟩).trans
      (hu_uniq 0 ⟨mem_univ 0, fun _ _ ↦ by simp⟩).symm)
  · have htest := hu.2 (u + e₀) (mem_univ _)
    simp only [Pi.zero_apply, zero_apply, add_sub_cancel_left, add_zero, sub_zero,
      InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq, he₀_norm, one_pow] at htest
    linarith

end Witnesses

end Variational
