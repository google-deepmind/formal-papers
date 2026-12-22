module

public import PaperLib.Analysis.BanachLocalTheory.AsymptoticConvexity
public import PaperLib.Analysis.BanachLocalTheory.SzlenkIndex

import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Weak$^*$-Lower Semicontinuous Dual Renorming and Power-Type $\mathrm{AUC}^*$

This module develops the weak$^*$-lower semicontinuous dual renorming machinery for real Banach
spaces under standard Lean axioms:

1. Predual realization of any equivalent weak$^*$-lower semicontinuous dual norm (`N`) on
   `StrongDual ℝ X` as the dual norm of a renormed Banach space `Y` linearly homeomorphic to `X`.
2. Raja / Godefroy--Kalton--Lancien single-scale weak$^*$-lower semicontinuous equivalent dual norm
   with an explicit weak$^*$ uniform Kadec--Klee (`UKK^*`) estimate from a finite Szlenk derivation
   bound `szlenkIter ℝ ε (weakStarClosedUnitBall ℝ X) n = ∅`.
3. Dyadic convex series combination of single-scale norms yielding an equivalent weak$^*$-lower
   semicontinuous dual norm satisfying power-type `p`-`UKK^*` whenever the finite Szlenk stopping
   times grow at most exponentially (`M^(k+1)` at scale `2^(-(k+1))`).
4. Quantitative implication from power-type `p`-`UKK^*` to power-type weak$^*$ asymptotic uniform
   convexity (`AsymptoticConvexity.IsPWeakStarAUC ℝ p Y`).

## Main results

- `PaperLib.NormedSpace.exists_banachEquiv_with_dualNorm`: realizes an equivalent weak$^*$-lower
  semicontinuous dual norm as the canonical dual norm of a renormed Banach space.
- `PaperLib.NormedSpace.exists_weakStarLscNorm_ukkAt_of_szlenkIter_eq_empty`: constructs a
  single-scale weak$^*$-lower semicontinuous dual norm with an explicit `UKK^*` estimate from a
  finite Szlenk index bound.
- `PaperLib.NormedSpace.exists_weakStarLscNorm_pUKKStar_of_pow_szlenkIter_eq_empty`: combines
  single-scale norms by a dyadic series into a weak$^*$-lower semicontinuous dual norm with
  power-type `p`-`UKK^*`.
- `PaperLib.NormedSpace.isPWeakStarAUC_of_pUKKStar`: derives
  `AsymptoticConvexity.IsPWeakStarAUC ℝ p Y` from a quantitative power-type `p`-`UKK^*` estimate.

## References

- H. Knaust, E. Odell, and Th. Schlumprecht, *On asymptotic structure, the Szlenk index and UKK
  properties in Banach spaces*, Positivity 3 (1999), no. 2, 173–199.
- G. Godefroy, N. J. Kalton, and G. Lancien, *Szlenk indices and uniform homeomorphisms*,
  Trans. Amer. Math. Soc. 353 (2001), no. 10, 3895–3918.
- M. Raja, *On weak$^*$ uniformly Kadec--Klee renormings*, Bull. London Math. Soc. 42 (2010),
  221–228.
- G. Lancien, A. Procházka, and M. Raja, *Szlenk indices of convex hulls*, J. Funct. Anal. 272
  (2017), no. 2, 498–521.
-/

public section

noncomputable section

open Filter Metric Set Topology NormedSpace
open scoped Pointwise

namespace PaperLib.NormedSpace

universe u

section PredualRealization

private structure DualRenormCarrier (X : Type u) where
  val : X

private def dualRenormEquiv (X : Type u) : DualRenormCarrier X ≃ X where
  toFun := DualRenormCarrier.val
  invFun := DualRenormCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl

private lemma weakStar_hahn_banach_closed_point {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {U : Set (WeakDual ℝ X)} (hconv : Convex ℝ U) (hclosed : IsClosed U)
    {w₀ : WeakDual ℝ X} (hw₀ : w₀ ∉ U) :
    ∃ (x : X) (c : ℝ), (∀ w ∈ U, w x < c) ∧ c < w₀ x := by
  have : LocallyConvexSpace ℝ (WeakDual ℝ X) :=
    LinearMap.IsWeak.locallyConvexSpace (WeakDual.pairing ℝ X)
  obtain ⟨φ, c, hU, hw⟩ := geometric_hahn_banach_closed_point hconv hclosed hw₀
  obtain ⟨x, hx⟩ := LinearMap.IsCompatibleDual.toStrongDual_surjective (WeakDual.pairing ℝ X) φ
  refine ⟨x, c, fun w hwU ↦ ?_, ?_⟩
  · exact (congrArg (fun ψ : StrongDual ℝ (WeakDual ℝ X) ↦ ψ w) hx).symm ▸ hU w hwU
  · exact (congrArg (fun ψ : StrongDual ℝ (WeakDual ℝ X) ↦ ψ w₀) hx).symm ▸ hw

private lemma weakDual_zero_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X) :
    (0 : WeakDual ℝ X) x = 0 := by
  rw [← map_zero StrongDual.toWeakDual, StrongDual.toWeakDual_apply, zero_apply]

/-- Every equivalent weak$^*$-lower semicontinuous dual norm `N` on `StrongDual ℝ X` of a real
Banach space `X` is realized as the canonical dual operator norm on a renormed real Banach space
`Y` topologically linearly isomorphic to `X`. -/
theorem exists_banachEquiv_with_dualNorm {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (N : StrongDual ℝ X → ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hsub : ∀ f g : StrongDual ℝ X, N (f + g) ≤ N f + N g)
    (hsmul : ∀ (a : ℝ) (f : StrongDual ℝ X), N (a • f) = |a| * N f)
    (hlo : ∀ f : StrongDual ℝ X, c₁ * ‖f‖ ≤ N f)
    (hhi : ∀ f : StrongDual ℝ X, N f ≤ c₂ * ‖f‖)
    (hlsc : IsClosed {w : WeakDual ℝ X | N (WeakDual.toStrongDual w) ≤ 1}) :
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (e : X ≃L[ℝ] Y), ∀ g : StrongDual ℝ Y, ‖g‖ = N (g.comp (e : X →L[ℝ] Y)) := by
  have hN0 : N 0 = 0 := by simpa using hsmul 0 0
  have hN_nonneg : ∀ f : StrongDual ℝ X, 0 ≤ N f := fun f ↦
    (mul_nonneg hc₁.le (norm_nonneg f)).trans (hlo f)
  let S : X → Set ℝ := fun x ↦ {r : ℝ | ∃ f : StrongDual ℝ X, N f ≤ 1 ∧ r = |f x|}
  let preNorm : X → ℝ := fun x ↦ sSup (S x)
  have hS_ne : ∀ x : X, (S x).Nonempty := fun x ↦ ⟨0, 0, by rw [hN0]; exact zero_le_one, by simp⟩
  have hS_bdd : ∀ x : X, ∀ r ∈ S x, r ≤ c₁⁻¹ * ‖x‖ := by
    rintro x r ⟨f, hf, rfl⟩
    have hfn : ‖f‖ ≤ c₁⁻¹ := by
      have h1 : c₁ * ‖f‖ ≤ 1 := (hlo f).trans hf
      exact ((le_inv_mul_iff₀' hc₁).mpr (by simpa [mul_comm] using h1)).trans_eq (mul_one _)
    calc |f x| = ‖f x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
      _ ≤ c₁⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_right hfn (norm_nonneg x)
  have hS_bddAbove : ∀ x : X, BddAbove (S x) := fun x ↦ ⟨c₁⁻¹ * ‖x‖, hS_bdd x⟩
  have hpre_le : ∀ x : X, preNorm x ≤ c₁⁻¹ * ‖x‖ := fun x ↦ csSup_le (hS_ne x) (hS_bdd x)
  have hpre_nonneg : ∀ x : X, 0 ≤ preNorm x := fun x ↦
    le_csSup (hS_bddAbove x) ⟨0, by rw [hN0]; exact zero_le_one, by simp⟩
  have hpre_ge : ∀ x : X, c₂⁻¹ * ‖x‖ ≤ preNorm x := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [hpre_nonneg 0]
    · obtain ⟨f₀, hf₀_norm, hf₀_x⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
      let f : StrongDual ℝ X := c₂⁻¹ • f₀
      have hfN : N f ≤ 1 := by
        dsimp [f]; rw [hsmul, abs_of_pos (inv_pos.mpr hc₂)]
        calc c₂⁻¹ * N f₀ ≤ c₂⁻¹ * (c₂ * ‖f₀‖) :=
              mul_le_mul_of_nonneg_left (hhi f₀) (inv_nonneg.mpr hc₂.le)
          _ = 1 := by rw [hf₀_norm, mul_one, inv_mul_cancel₀ hc₂.ne']
      have hfx : |f x| = c₂⁻¹ * ‖x‖ := by
        dsimp [f]
        simp only [smul_apply, smul_eq_mul, hf₀_x, RCLike.ofReal_real_eq_id, id_eq,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hc₂.le) (norm_nonneg x))]
      exact le_csSup (hS_bddAbove x) ⟨f, hfN, hfx.symm⟩
  have hpre_zero : preNorm 0 = 0 := le_antisymm (by simpa using hpre_le 0) (hpre_nonneg 0)
  have hpre_eq_zero : ∀ x : X, preNorm x = 0 → x = 0 := fun x hx ↦
    norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right (hx ▸ hpre_ge x) (inv_pos.mpr hc₂))
      (norm_nonneg x))
  have hpre_tri : ∀ x y : X, preNorm (x + y) ≤ preNorm x + preNorm y := fun x y ↦
    csSup_le (hS_ne (x + y)) fun _ ⟨f, hf, hr⟩ ↦ by
      rw [hr, map_add]
      exact (abs_add_le _ _).trans (add_le_add (le_csSup (hS_bddAbove x) ⟨f, hf, rfl⟩)
        (le_csSup (hS_bddAbove y) ⟨f, hf, rfl⟩))
  have hpre_smul_le : ∀ (a : ℝ) (x : X), preNorm (a • x) ≤ |a| * preNorm x := fun a x ↦
    csSup_le (hS_ne (a • x)) fun _ ⟨f, hf, hr⟩ ↦ by
      rw [hr, map_smul, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (le_csSup (hS_bddAbove x) ⟨f, hf, rfl⟩) (abs_nonneg a)
  have hpre_smul : ∀ (a : ℝ) (x : X), preNorm (a • x) = |a| * preNorm x := by
    intro a x
    by_cases ha : a = 0
    · subst ha; simp [hpre_zero]
    · refine le_antisymm (hpre_smul_le a x) ?_
      have h1 := hpre_smul_le a⁻¹ (a • x)
      rw [inv_smul_smul₀ ha, abs_inv] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
      rwa [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr ha), one_mul] at h2
  let eqv := dualRenormEquiv X
  let instAdd : AddCommGroup (DualRenormCarrier X) := eqv.addCommGroup
  let eqvAdd : DualRenormCarrier X ≃+ X := ⟨eqv, fun _ _ ↦ rfl⟩
  let instMod : Module ℝ (DualRenormCarrier X) := eqvAdd.module ℝ
  let instNorm : Norm (DualRenormCarrier X) := ⟨fun y ↦ preNorm y.val⟩
  have hcore : NormedSpace.Core ℝ (DualRenormCarrier X) :=
    { norm_nonneg := fun y ↦ hpre_nonneg y.val
      norm_eq_zero_iff := fun y ↦ ⟨fun h ↦ by
          cases y with | mk v => have hv := hpre_eq_zero v h; subst hv; rfl,
        fun h ↦ by rw [h]; exact hpre_zero⟩
      norm_smul := fun a y ↦ by
        change preNorm (a • y.val) = ‖a‖ * preNorm y.val
        rw [Real.norm_eq_abs, hpre_smul]
      norm_triangle := fun y₁ y₂ ↦ hpre_tri y₁.val y₂.val }
  let instNACG : NormedAddCommGroup (DualRenormCarrier X) := NormedAddCommGroup.ofCore hcore
  let instNS : NormedSpace ℝ (DualRenormCarrier X) := NormedSpace.ofCore hcore
  let eLin : X ≃ₗ[ℝ] DualRenormCarrier X :=
    { toFun := DualRenormCarrier.mk, invFun := DualRenormCarrier.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have he_cont : Continuous eLin :=
    (eLin.toLinearMap.mkContinuous c₁⁻¹ hpre_le).continuous
  have he_symm_cont : Continuous eLin.symm :=
    (eLin.symm.toLinearMap.mkContinuous c₂ fun y ↦ by
      have h2 := mul_le_mul_of_nonneg_left (hpre_ge y.val) hc₂.le
      rwa [← mul_assoc, mul_inv_cancel₀ hc₂.ne', one_mul] at h2).continuous
  let e : X ≃L[ℝ] DualRenormCarrier X :=
    { eLin with continuous_toFun := he_cont, continuous_invFun := he_symm_cont }
  let uEqv : X ≃ᵤ DualRenormCarrier X :=
    { toEquiv := e.toEquiv,
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous,
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  have instComp : CompleteSpace (DualRenormCarrier X) := uEqv.completeSpace_iff.mp inferInstance
  refine ⟨DualRenormCarrier X, instNACG, instNS, instComp, e, fun g ↦ ?_⟩
  let f : StrongDual ℝ X := g.comp (e : X →L[ℝ] DualRenormCarrier X)
  have hle : ‖g‖ ≤ N f := by
    refine ContinuousLinearMap.opNorm_le_bound g (hN_nonneg f) fun y ↦ ?_
    by_cases hNf : N f = 0
    · have hf0 : f = 0 := norm_eq_zero.mp (le_antisymm
        (nonpos_of_mul_nonpos_right (hNf ▸ hlo f) hc₁) (norm_nonneg f))
      have hgy : g y = 0 := by
        have : g (e (e.symm y)) = f (e.symm y) := rfl
        rw [e.apply_symm_apply, hf0, zero_apply] at this; exact this
      simp [hgy, hNf]
    · have hNf_pos : 0 < N f := lt_of_le_of_ne (hN_nonneg f) (Ne.symm hNf)
      let h : StrongDual ℝ X := (N f)⁻¹ • f
      have hhN : N h ≤ 1 := by
        dsimp [h]; rw [hsmul, abs_of_pos (inv_pos.mpr hNf_pos), inv_mul_cancel₀ hNf_pos.ne']
      have hhy : |h y.val| ≤ ‖y‖ := le_csSup (hS_bddAbove y.val) ⟨h, hhN, rfl⟩
      have hgy_eq : g y = N f * h y.val := by
        have h1 : f y.val = g y := rfl
        dsimp [h]; rw [smul_apply, smul_eq_mul, h1, ← mul_assoc, mul_inv_cancel₀ hNf_pos.ne',
          one_mul]
      rw [hgy_eq, Real.norm_eq_abs, abs_mul, abs_of_pos hNf_pos]
      exact mul_le_mul_of_nonneg_left hhy hNf_pos.le
  have hge : N f ≤ ‖g‖ := by
    by_contra! hlt
    let t : ℝ := (‖g‖ + N f) / 2
    have hgt : ‖g‖ < t := by dsimp [t]; linarith
    have htlt : t < N f := by dsimp [t]; linarith
    have ht_pos : 0 < t := lt_of_le_of_lt (norm_nonneg g) hgt
    let f₀ : StrongDual ℝ X := t⁻¹ • f
    have hf₀_gt : 1 < N f₀ := by
      dsimp [f₀]; rw [hsmul, abs_of_pos (inv_pos.mpr ht_pos)]
      exact (one_lt_inv_mul₀ ht_pos).mpr htlt
    let U : Set (WeakDual ℝ X) := {w : WeakDual ℝ X | N (WeakDual.toStrongDual w) ≤ 1}
    have hU_conv : Convex ℝ U := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
      change N (WeakDual.toStrongDual (a • w₁ + b • w₂)) ≤ 1
      rw [map_add, map_smul, map_smul]
      calc N (a • WeakDual.toStrongDual w₁ + b • WeakDual.toStrongDual w₂)
          ≤ |a| * N (WeakDual.toStrongDual w₁) + |b| * N (WeakDual.toStrongDual w₂) := by
            rw [← hsmul, ← hsmul]; exact hsub _ _
        _ ≤ a * 1 + b * 1 := by
            rw [abs_of_nonneg ha, abs_of_nonneg hb]
            exact add_le_add (mul_le_mul_of_nonneg_left hw₁ ha) (mul_le_mul_of_nonneg_left hw₂ hb)
        _ = 1 := by linarith
    have hf₀_notU : StrongDual.toWeakDual (𝕜 := ℝ) (E := X) f₀ ∉ U := by
      change ¬ N (WeakDual.toStrongDual (StrongDual.toWeakDual (𝕜 := ℝ) (E := X) f₀)) ≤ 1
      rw [StrongDual.toStrongDual_toWeakDual]; exact not_le_of_gt hf₀_gt
    obtain ⟨x, c, hUc, hcf₀⟩ := weakStar_hahn_banach_closed_point hU_conv hlsc hf₀_notU
    have hc_pos : 0 < c := by
      have h0U : (0 : WeakDual ℝ X) ∈ U := by
        change N (WeakDual.toStrongDual (0 : WeakDual ℝ X)) ≤ 1
        rw [map_zero, hN0]; exact zero_le_one
      have h0c := hUc 0 h0U
      rwa [weakDual_zero_apply] at h0c
    have hx_norm_le : ‖e x‖ ≤ c := csSup_le (hS_ne x) fun _ ⟨h, hhN, hr⟩ ↦ by
      rw [hr]
      have h1 : h x < c := hUc (StrongDual.toWeakDual (𝕜 := ℝ) (E := X) h) (by
        change N (WeakDual.toStrongDual (StrongDual.toWeakDual (𝕜 := ℝ) (E := X) h)) ≤ 1
        rwa [StrongDual.toStrongDual_toWeakDual])
      have h2 : (-h) x < c := hUc (StrongDual.toWeakDual (𝕜 := ℝ) (E := X) (-h)) (by
        change N (WeakDual.toStrongDual (StrongDual.toWeakDual (𝕜 := ℝ) (E := X) (-h))) ≤ 1
        rw [StrongDual.toStrongDual_toWeakDual, (neg_one_smul ℝ h).symm, hsmul]
        simpa using hhN)
      rw [neg_apply] at h2
      change |h x| ≤ c
      exact abs_le.mpr ⟨by linarith, h1.le⟩
    have hcf₀' : c < t⁻¹ * g (e x) := by
      have hev : (StrongDual.toWeakDual (𝕜 := ℝ) (E := X) f₀) x = t⁻¹ * g (e x) := by
        change f₀ x = t⁻¹ * g (e x); dsimp [f₀, f]; simp
      rwa [hev] at hcf₀
    have hge_mul : t⁻¹ * g (e x) ≤ t⁻¹ * ‖g‖ * c := by
      have h4 : g (e x) ≤ ‖g‖ * c :=
        (le_trans (le_abs_self _) (Real.norm_eq_abs _).ge).trans
          ((g.le_opNorm (e x)).trans (mul_le_mul_of_nonneg_left hx_norm_le (norm_nonneg g)))
      calc t⁻¹ * g (e x) ≤ t⁻¹ * (‖g‖ * c) :=
            mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr ht_pos.le)
        _ = t⁻¹ * ‖g‖ * c := (mul_assoc _ _ _).symm
    have hmul := mul_lt_mul_of_pos_left (lt_of_lt_of_le hcf₀' hge_mul) ht_pos
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
    exact absurd (lt_of_mul_lt_mul_right hmul hc_pos.le) (not_lt_of_gt hgt)
  exact le_antisymm hle hge

end PredualRealization

section SingleScaleRenorming

private lemma continuous_finset_sum_aux {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isCompact_weakStarClosedUnitBall_real (X : Type u) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : IsCompact (weakStarClosedUnitBall ℝ X) := by
  have heq : weakStarClosedUnitBall ℝ X =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1 := by
    ext w; rw [mem_weakStarClosedUnitBall_iff, mem_preimage, mem_closedBall_zero_iff]
  rw [heq]; exact WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) 1

private lemma isClosed_weakStar_norm_sub_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (z : WeakDual ℝ X) {R : ℝ} (hR : 0 ≤ R) :
    IsClosed {w : WeakDual ℝ X | ‖WeakDual.toStrongDual w - WeakDual.toStrongDual z‖ ≤ R} := by
  have heq : {w : WeakDual ℝ X | ‖WeakDual.toStrongDual w - WeakDual.toStrongDual z‖ ≤ R} =
      ⋂ x : X, {w : WeakDual ℝ X | |w x - z x| ≤ R * ‖x‖} := by
    ext w; simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun hw x ↦ ?_, fun hw ↦ ContinuousLinearMap.opNorm_le_bound _ hR fun x ↦ by
      simpa [Real.norm_eq_abs] using hw x⟩
    have h1 := ((WeakDual.toStrongDual w - WeakDual.toStrongDual z).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hw (norm_nonneg x))
    simpa [Real.norm_eq_abs] using h1
  rw [heq]
  exact isClosed_iInter fun x ↦
    isClosed_le
      ((WeakDual.continuous_eval continuous_id x).sub continuous_const).abs continuous_const

private lemma convex_weakStar_norm_sub_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (z : WeakDual ℝ X) (R : ℝ) :
    Convex ℝ {w : WeakDual ℝ X | ‖WeakDual.toStrongDual w - WeakDual.toStrongDual z‖ ≤ R} := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  change ‖WeakDual.toStrongDual (a • w₁ + b • w₂) - WeakDual.toStrongDual z‖ ≤ R
  have hdecomp : WeakDual.toStrongDual (a • w₁ + b • w₂) - WeakDual.toStrongDual z =
      a • (WeakDual.toStrongDual w₁ - WeakDual.toStrongDual z) +
        b • (WeakDual.toStrongDual w₂ - WeakDual.toStrongDual z) := by
    rw [map_add, map_smul, map_smul]
    calc a • WeakDual.toStrongDual w₁ + b • WeakDual.toStrongDual w₂ - WeakDual.toStrongDual z
        = a • WeakDual.toStrongDual w₁ + b • WeakDual.toStrongDual w₂ -
            (a + b) • WeakDual.toStrongDual z := by rw [hab, one_smul]
      _ = _ := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hdecomp]
  calc ‖a • (WeakDual.toStrongDual w₁ - WeakDual.toStrongDual z) +
          b • (WeakDual.toStrongDual w₂ - WeakDual.toStrongDual z)‖
      ≤ ‖a • (WeakDual.toStrongDual w₁ - WeakDual.toStrongDual z)‖ +
          ‖b • (WeakDual.toStrongDual w₂ - WeakDual.toStrongDual z)‖ := norm_add_le _ _
    _ ≤ a * R + b * R := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg hb]
        exact add_le_add (mul_le_mul_of_nonneg_left hw₁ ha) (mul_le_mul_of_nonneg_left hw₂ hb)
    _ = R := by rw [← add_mul, hab, one_mul]

private lemma neg_mem_szlenkIter_nat {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ε : ℝ} : ∀ (k : ℕ) {w : WeakDual ℝ X},
      w ∈ szlenkIter ℝ ε (weakStarClosedUnitBall ℝ X) (k : Ordinal.{u}) →
      -w ∈ szlenkIter ℝ ε (weakStarClosedUnitBall ℝ X) (k : Ordinal.{u}) := by
  intro k
  induction k with
  | zero =>
    intro w hw; rw [Nat.cast_zero, szlenkIter_zero, mem_weakStarClosedUnitBall_iff] at hw ⊢
    rwa [map_neg, norm_neg]
  | succ k ih =>
    intro w hw
    rw [Nat.cast_add, Nat.cast_one, szlenkIter_add_one, mem_szlenkDeriv_iff] at hw ⊢
    refine ⟨ih hw.1, fun V hV ↦ ?_⟩
    obtain ⟨u, ⟨huV, huK⟩, v, ⟨hvV, hvK⟩, huv⟩ := hw.2 _ (continuous_neg.continuousAt hV)
    exact ⟨-u, ⟨huV, ih huK⟩, -v, ⟨hvV, ih hvK⟩, by rwa [map_neg, map_neg, neg_sub_neg,
      norm_sub_rev]⟩

private lemma convexHull_closure_subset_convexCombinations {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {ι : Type*} [Fintype ι] (D : ι → Set (WeakDual ℝ X))
    (hD_ne : ∀ j : ι, (D j).Nonempty) (hD_comp : ∀ j : ι, IsCompact (D j))
    (hD_conv : ∀ j : ι, Convex ℝ (D j)) :
    closure (convexHull ℝ (⋃ j : ι, D j)) ⊆
      {y : WeakDual ℝ X | ∃ (a : ι → ℝ) (u : ι → WeakDual ℝ X),
        (∀ j, 0 ≤ a j) ∧ (∑ j : ι, a j = 1) ∧ (∀ j, u j ∈ D j) ∧ y = ∑ j : ι, a j • u j} := by
  let Δ : Set (ι → ℝ) := {a : ι → ℝ | (∀ j, 0 ≤ a j) ∧ ∑ j : ι, a j = 1}
  have hΔ_sub : Δ ⊆ Set.univ.pi (fun _ : ι ↦ Set.Icc (0 : ℝ) 1) := fun a ⟨ha0, hasum⟩ j _ ↦
    ⟨ha0 j, (Finset.single_le_sum (fun i _ ↦ ha0 i) (Finset.mem_univ j)).trans_eq hasum⟩
  have hΔ_closed : IsClosed Δ := by
    have heq : Δ = (⋂ j : ι, {a : ι → ℝ | 0 ≤ a j}) ∩ {a : ι → ℝ | ∑ j : ι, a j = 1} := by
      ext a; simp [Δ]
    rw [heq]
    exact (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_eq (continuous_finset_sum_aux _ fun j _ ↦ continuous_apply j) continuous_const)
  have hP_comp : IsCompact (Δ ×ˢ Set.univ.pi D) :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub).prod
      (isCompact_univ_pi hD_comp)
  let Φ : (ι → ℝ) × (ι → WeakDual ℝ X) → WeakDual ℝ X := fun p ↦ ∑ j : ι, p.1 j • p.2 j
  have hΦ_cont : Continuous Φ := continuous_finset_sum_aux _ fun j _ ↦
    ((continuous_apply j).comp continuous_fst).smul ((continuous_apply j).comp continuous_snd)
  let S : Set (WeakDual ℝ X) := Φ '' (Δ ×ˢ Set.univ.pi D)
  have hS_eq : S = {y : WeakDual ℝ X | ∃ (a : ι → ℝ) (u : ι → WeakDual ℝ X),
      (∀ j, 0 ≤ a j) ∧ (∑ j : ι, a j = 1) ∧ (∀ j, u j ∈ D j) ∧ y = ∑ j : ι, a j • u j} := by
    ext y
    exact ⟨fun ⟨⟨a, u⟩, ⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨a, u, h1, h2, fun j ↦ h3 j trivial, h4.symm⟩,
      fun ⟨a, u, h1, h2, h3, h4⟩ ↦ ⟨⟨a, u⟩, ⟨⟨h1, h2⟩, fun j _ ↦ h3 j⟩, h4.symm⟩⟩
  rw [← hS_eq]
  have hS_conv : Convex ℝ S := by
    classical
    rintro _ ⟨⟨a₁, u₁⟩, ⟨⟨ha₁0, ha₁sum⟩, hu₁D⟩, rfl⟩ _ ⟨⟨a₂, u₂⟩, ⟨⟨ha₂0, ha₂sum⟩, hu₂D⟩, rfl⟩
      t₁ t₂ ht₁ ht₂ ht12
    let a : ι → ℝ := fun j ↦ t₁ * a₁ j + t₂ * a₂ j
    have ha0 : ∀ j, 0 ≤ a j := fun j ↦
      add_nonneg (mul_nonneg ht₁ (ha₁0 j)) (mul_nonneg ht₂ (ha₂0 j))
    have hasum : ∑ j : ι, a j = 1 := by
      dsimp [a]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha₁sum, ha₂sum]
      linarith
    let u : ι → WeakDual ℝ X := fun j ↦
      if h : a j = 0 then u₁ j else (t₁ * a₁ j / a j) • u₁ j + (t₂ * a₂ j / a j) • u₂ j
    have huD : ∀ j, u j ∈ D j := fun j ↦ by
      dsimp [u]; split_ifs with h
      · exact hu₁D j trivial
      · have haj_pos : 0 < a j := lt_of_le_of_ne (ha0 j) (Ne.symm h)
        exact hD_conv j (hu₁D j trivial) (hu₂D j trivial)
          (div_nonneg (mul_nonneg ht₁ (ha₁0 j)) haj_pos.le)
          (div_nonneg (mul_nonneg ht₂ (ha₂0 j)) haj_pos.le) (by rw [← add_div, div_self h])
    refine ⟨⟨a, u⟩, ⟨⟨ha0, hasum⟩, fun j _ ↦ huD j⟩, ?_⟩
    dsimp [Φ]; rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [u]; split_ifs with h
    · have h1 : t₁ * a₁ j = 0 :=
        le_antisymm (by linarith [mul_nonneg ht₂ (ha₂0 j), h]) (mul_nonneg ht₁ (ha₁0 j))
      have h2 : t₂ * a₂ j = 0 :=
        le_antisymm (by linarith [mul_nonneg ht₁ (ha₁0 j), h]) (mul_nonneg ht₂ (ha₂0 j))
      rw [h, zero_smul, smul_smul, smul_smul, h1, h2, zero_smul, zero_smul, add_zero]
    · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h, mul_div_cancel₀ _ h,
        smul_smul, smul_smul]
  have hU_sub : (⋃ j : ι, D j) ⊆ S := by
    classical
    intro w hw; obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hw; choose u₀ hu₀ using hD_ne
    refine ⟨⟨Pi.single j₀ 1, Function.update u₀ j₀ w⟩, ⟨⟨fun j ↦ ?_, by simp⟩, fun j _ ↦ ?_⟩, ?_⟩
    · by_cases h : j = j₀
      · subst h; simp
      · simp [h]
    · by_cases h : j = j₀
      · subst h; simpa using hj₀
      · simp [h, hu₀ j]
    · dsimp [Φ]; rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
  exact closure_minimal (convexHull_min hU_sub hS_conv) (hP_comp.image hΦ_cont).isClosed

private lemma exists_unit_vector_eval_gt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : StrongDual ℝ X} {c : ℝ} (hc : 0 ≤ c) (hlt : c < ‖f‖) :
    ∃ x : X, ‖x‖ ≤ 1 ∧ c < |f x| := by
  by_contra! hle
  have hnorm : ‖f‖ ≤ c := by
    refine ContinuousLinearMap.opNorm_le_bound f hc fun x ↦ ?_
    by_cases hx : x = 0
    · subst hx; simp
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hunit : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne']
      have h1 := hle (‖x‖⁻¹ • x) hunit
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hxpos)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hxpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul] at h2
      simpa [Real.norm_eq_abs, mul_comm] using h2
  linarith

private lemma exists_finite_eval_norming {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} (z : Fin m → WeakDual ℝ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (a : Fin N → X), (∀ j, ‖a j‖ ≤ 1) ∧
      ∀ e ∈ Submodule.span ℝ (Set.range fun i : Fin m ↦ WeakDual.toStrongDual (z i)),
        9 * ε ≤ ‖e‖ → ‖e‖ ≤ 4 → ∃ j : Fin N, (17 / 2 : ℝ) * ε < |e (a j)| := by
  let E : Submodule ℝ (StrongDual ℝ X) :=
    Submodule.span ℝ (Set.range fun i : Fin m ↦ WeakDual.toStrongDual (z i))
  have : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  let A : Set E := {e : E | 9 * ε ≤ ‖(e : StrongDual ℝ X)‖ ∧ ‖(e : StrongDual ℝ X)‖ ≤ 4}
  have hA_closed : IsClosed A :=
    (isClosed_le continuous_const continuous_subtypeVal.norm).inter
      (isClosed_le continuous_subtypeVal.norm continuous_const)
  have hA_comp : IsCompact A :=
    (isCompact_closedBall (0 : E) 4).of_isClosed_subset hA_closed fun e he ↦
      mem_closedBall_zero_iff.mpr he.2
  have hex_x : ∀ e : A, ∃ x : X, ‖x‖ ≤ 1 ∧ (17 / 2 : ℝ) * ε < |(e.val : StrongDual ℝ X) x| :=
    fun ⟨e, heA⟩ ↦ exists_unit_vector_eval_gt (by positivity) (by linarith [heA.1])
  choose a_e ha_norm ha_gt using hex_x
  let U : A → Set E := fun e ↦ {e' : E | (17 / 2 : ℝ) * ε < |(e' : StrongDual ℝ X) (a_e e)|}
  have hU_open : ∀ e : A, IsOpen (U e) := fun e ↦ by
    have hcont : Continuous (fun e' : E ↦ |(e' : StrongDual ℝ X) (a_e e)|) :=
      ((ContinuousLinearMap.apply ℝ ℝ (a_e e)).continuous.comp continuous_subtypeVal).abs
    exact isOpen_lt continuous_const hcont
  obtain ⟨t, ht⟩ := hA_comp.elim_finite_subcover U hU_open
    (fun e he ↦ mem_iUnion.mpr ⟨⟨e, he⟩, ha_gt ⟨e, he⟩⟩)
  let eqv := t.equivFin.symm
  refine ⟨t.card, fun j ↦ a_e (eqv j).val, fun j ↦ ha_norm (eqv j).val, fun e heE hlo hhi ↦ ?_⟩
  have hmemA : (⟨e, heE⟩ : E) ∈ A := ⟨hlo, hhi⟩
  obtain ⟨i, hit, hiU⟩ := mem_iUnion₂.mp (ht hmemA)
  refine ⟨eqv.symm ⟨i, hit⟩, ?_⟩
  have heq : (eqv (eqv.symm ⟨i, hit⟩)).val = i :=
    congrArg Subtype.val (eqv.apply_symm_apply ⟨i, hit⟩)
  dsimp only; rwa [heq]

private lemma gauge_le_one_iff_of_closed_balanced {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS_closed : IsClosed S) (hS_bal : Balanced ℝ S)
    (hS_abs : Absorbent ℝ S) (f : E) : gauge S f ≤ 1 ↔ f ∈ S := by
  refine ⟨fun hle ↦ ?_, fun hf ↦ gauge_le_one_of_mem hf⟩
  have hseq : ∀ k : ℕ, ((1 + 1 / ((k : ℝ) + 1))⁻¹ : ℝ) • f ∈ S := fun k ↦ by
    let t : ℝ := 1 + 1 / ((k : ℝ) + 1)
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht : 1 < t := lt_add_of_pos_right 1 (by positivity)
    obtain ⟨s, hs0, hst, u, huS, hu_eq⟩ := exists_lt_of_gauge_lt hS_abs (lt_of_le_of_lt hle ht)
    dsimp only at hu_eq
    have hratio : ‖s / t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (div_pos hs0 ht_pos), div_le_one ht_pos]; exact hst.le
    have hmem : (s / t) • u ∈ S := hS_bal (s / t) hratio ⟨u, huS, rfl⟩
    have heq : (s / t) • u = t⁻¹ • f := by
      rw [← hu_eq, smul_smul]; congr 1; field_simp [hs0.ne', ht_pos.ne']
    rwa [heq] at hmem
  have htend : Tendsto (fun k : ℕ ↦ ((1 + 1 / ((k : ℝ) + 1))⁻¹ : ℝ) • f)
      atTop (𝓝 ((1 : ℝ) • f)) := by
    refine Tendsto.smul ?_ tendsto_const_nhds
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    simpa only [inv_one] using h1.inv₀ one_ne_zero
  rw [one_smul] at htend
  exact hS_closed.mem_of_tendsto htend (Eventually.of_forall hseq)

private lemma gauge_bounds_of_unit_ball_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hp_smul : ∀ (a : ℝ) (f : E), gauge S (a • f) = |a| * gauge S f)
    (hp_le_one : ∀ f : E, gauge S f ≤ 1 ↔ f ∈ S)
    (hball_sub : Metric.closedBall (0 : E) 1 ⊆ S) (hS_norm : ∀ f ∈ S, ‖f‖ ≤ 2) (f : E) :
    (1 / 2 : ℝ) * ‖f‖ ≤ gauge S f ∧ gauge S f ≤ ‖f‖ := by
  constructor
  · by_cases hp0 : gauge S f = 0
    · rw [hp0]
      have hf0 : ‖f‖ = 0 := by
        by_contra! hne; have hpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hne)
        have hpt : gauge S ((3 / ‖f‖) • f) ≤ 1 := by
          rw [hp_smul, hp0, mul_zero]; exact zero_le_one
        have hle2 := hS_norm _ ((hp_le_one _).mp hpt)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hpos),
          div_mul_cancel₀ _ hpos.ne'] at hle2
        linarith
      rw [hf0, mul_zero]
    · have hp_pos : 0 < gauge S f := lt_of_le_of_ne (gauge_nonneg f) (Ne.symm hp0)
      have hunit : gauge S ((gauge S f)⁻¹ • f) ≤ 1 := by
        rw [hp_smul, abs_of_pos (inv_pos.mpr hp_pos), inv_mul_cancel₀ hp_pos.ne']
      have hle2 := hS_norm _ ((hp_le_one _).mp hunit)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos)] at hle2
      have hmul := mul_le_mul_of_nonneg_left hle2 hp_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul] at hmul; linarith
  · by_cases hf0 : f = 0
    · subst hf0; simp
    · have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      have hunit : gauge S (‖f‖⁻¹ • f) ≤ 1 := (hp_le_one _).mpr (hball_sub (by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']))
      rw [hp_smul, abs_of_pos (inv_pos.mpr hpos)] at hunit
      have hmul := mul_le_mul_of_nonneg_left hunit hpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] at hmul

private lemma gauge_of_weakStar_ball {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W : Set (WeakDual ℝ X)} (hW_closed : IsClosed W) (hW_conv : Convex ℝ W)
    (hW_sym : ∀ w ∈ W, -w ∈ W) (hB_sub : weakStarClosedUnitBall ℝ X ⊆ W)
    (hW_norm_le : ∀ w ∈ W, ‖WeakDual.toStrongDual w‖ ≤ 2) :
    let p : StrongDual ℝ X → ℝ := gauge (StrongDual.toWeakDual (𝕜 := ℝ) (E := X) ⁻¹' W)
    (∀ f g, p (f + g) ≤ p f + p g) ∧
    (∀ (a : ℝ) f, p (a • f) = |a| * p f) ∧
    (∀ f, p f ≤ 1 ↔ StrongDual.toWeakDual (𝕜 := ℝ) (E := X) f ∈ W) ∧
    (∀ f, (1 / 2 : ℝ) * ‖f‖ ≤ p f ∧ p f ≤ ‖f‖) ∧
    LowerSemicontinuous (fun w : WeakDual ℝ X ↦ p (WeakDual.toStrongDual w)) := by
  let W' : Set (StrongDual ℝ X) := StrongDual.toWeakDual (𝕜 := ℝ) (E := X) ⁻¹' W
  intro p
  have h0_mem_W : (0 : WeakDual ℝ X) ∈ W := hB_sub (by rw [mem_weakStarClosedUnitBall_iff]; simp)
  have hW'_conv : Convex ℝ W' :=
    hW_conv.linear_preimage (StrongDual.toWeakDual (𝕜 := ℝ) (E := X)).toLinearMap
  have hW'_closed : IsClosed W' := hW_closed.preimage NormedSpace.Dual.toWeakDual_continuous
  have hW'_bal : Balanced ℝ W' := by
    rintro a ha _ ⟨w, hw, rfl⟩
    have hw' : StrongDual.toWeakDual (𝕜 := ℝ) (E := X) w ∈ W := hw
    change StrongDual.toWeakDual (𝕜 := ℝ) (E := X) (a • w) ∈ W
    rw [map_smul]; rw [Real.norm_eq_abs] at ha
    by_cases ha0 : 0 ≤ a
    · have ha1 : a ≤ 1 := by rwa [abs_of_nonneg ha0] at ha
      simpa using hW_conv hw' h0_mem_W ha0 (sub_nonneg.mpr ha1) (add_sub_cancel a 1)
    · push Not at ha0
      have hna1 : -a ≤ 1 := by rwa [abs_of_neg ha0] at ha
      simpa [smul_neg, neg_smul] using
        hW_conv (hW_sym _ hw') h0_mem_W (by linarith) (sub_nonneg.mpr hna1) (add_sub_cancel (-a) 1)
  have hball_sub_W' : Metric.closedBall (0 : StrongDual ℝ X) 1 ⊆ W' := fun f hf ↦ by
    rw [mem_closedBall_zero_iff] at hf
    change StrongDual.toWeakDual (𝕜 := ℝ) (E := X) f ∈ W
    refine hB_sub ?_
    rw [mem_weakStarClosedUnitBall_iff, StrongDual.toStrongDual_toWeakDual]; exact hf
  have hW'_abs : Absorbent ℝ W' :=
    (absorbent_nhds_zero (closedBall_mem_nhds (0 : StrongDual ℝ X) zero_lt_one)).mono hball_sub_W'
  have hp_sub : ∀ f g, p (f + g) ≤ p f + p g := fun f g ↦ gauge_add_le hW'_conv hW'_abs f g
  have hp_smul : ∀ (a : ℝ) f, p (a • f) = |a| * p f := fun a f ↦ by
    simpa only [Real.norm_eq_abs] using gauge_smul hW'_bal a f
  have hp_le_one : ∀ f : StrongDual ℝ X,
      p f ≤ 1 ↔ StrongDual.toWeakDual (𝕜 := ℝ) (E := X) f ∈ W := fun f ↦
    gauge_le_one_iff_of_closed_balanced hW'_closed hW'_bal hW'_abs f
  have hp_bounds : ∀ f : StrongDual ℝ X, (1 / 2 : ℝ) * ‖f‖ ≤ p f ∧ p f ≤ ‖f‖ := fun f ↦
    gauge_bounds_of_unit_ball_two hp_smul hp_le_one hball_sub_W' (fun g hg ↦ by
      have h1 := hW_norm_le (StrongDual.toWeakDual (𝕜 := ℝ) (E := X) g) hg
      rwa [StrongDual.toStrongDual_toWeakDual] at h1) f
  have hp_lsc : LowerSemicontinuous (fun w : WeakDual ℝ X ↦ p (WeakDual.toStrongDual w)) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro c
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have hemp : (fun w : WeakDual ℝ X ↦ p (WeakDual.toStrongDual w)) ⁻¹' Iic c = ∅ := by
        ext w; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact hc.trans_le (gauge_nonneg _)
      rw [hemp]; exact isClosed_empty
    · have hsing : (fun w : WeakDual ℝ X ↦ p (WeakDual.toStrongDual w)) ⁻¹' Iic 0 = {0} := by
        ext w; simp only [mem_preimage, mem_Iic, mem_singleton_iff]
        refine ⟨fun hw ↦ ?_, fun hw ↦ by rw [hw]; simp [p]⟩
        have h2 : WeakDual.toStrongDual w = 0 :=
          norm_eq_zero.mp (le_antisymm (by linarith [(hp_bounds (WeakDual.toStrongDual w)).1])
            (norm_nonneg _))
        exact WeakDual.toStrongDual.injective (h2.trans (map_zero _).symm)
      rw [hsing]; exact isClosed_singleton
    · have heq : (fun w : WeakDual ℝ X ↦ p (WeakDual.toStrongDual w)) ⁻¹' Iic c =
          (fun w : WeakDual ℝ X ↦ c⁻¹ • w) ⁻¹' W := by
        ext w; simp only [mem_preimage, mem_Iic]
        have h1 : p (WeakDual.toStrongDual w) ≤ c ↔ p (c⁻¹ • WeakDual.toStrongDual w) ≤ 1 := by
          rw [hp_smul, abs_of_pos (inv_pos.mpr hc)]
          exact ⟨fun h ↦ (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)).trans_eq
              (inv_mul_cancel₀ hc.ne'),
            fun h ↦ by
              have := mul_le_mul_of_nonneg_left h hc.le
              rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, mul_one] at this⟩
        rw [h1, hp_le_one, map_smul, WeakDual.toWeakDual_toStrongDual]
      rw [heq]; exact hW_closed.preimage (continuous_id.const_smul c⁻¹)
  exact ⟨hp_sub, hp_smul, hp_le_one, hp_bounds, hp_lsc⟩

/-- Raja / Godefroy--Kalton--Lancien single-scale dual renorming: if the `n`-th weak$^*$ Szlenk
derivation of the dual unit ball at scale `ε ∈ (0, 1]` is empty (`n ≥ 1`), then there exists an
equivalent weak$^*$-lower semicontinuous dual norm `p` with `(1 / 2) * ‖f‖ ≤ p f ≤ ‖f‖` whose slices
at depth `ε / (8 * n)` have dual-norm diameter at most `17 * ε`. -/
theorem exists_weakStarLscNorm_ukkAt_of_szlenkIter_eq_empty {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {n : ℕ} (hn : 1 ≤ n)
    (hempty : szlenkIter ℝ ε (weakStarClosedUnitBall ℝ X) (n : Ordinal.{u}) = ∅) :
    ∃ p : StrongDual ℝ X → ℝ,
      (∀ f g, p (f + g) ≤ p f + p g) ∧
      (∀ (a : ℝ) f, p (a • f) = |a| * p f) ∧
      (∀ f, (1 / 2 : ℝ) * ‖f‖ ≤ p f ∧ p f ≤ ‖f‖) ∧
      LowerSemicontinuous (fun w : WeakDual ℝ X ↦ p (WeakDual.toStrongDual w)) ∧
      (∀ xStar : StrongDual ℝ X, p xStar ≤ 1 → 1 - ε / (8 * (n : ℝ)) < p xStar →
        ∃ V ∈ 𝓝 (StrongDual.toWeakDual (𝕜 := ℝ) (E := X) xStar),
          ∀ uStar : StrongDual ℝ X, StrongDual.toWeakDual (𝕜 := ℝ) (E := X) uStar ∈ V →
            p uStar ≤ 1 →
          ∀ vStar : StrongDual ℝ X, StrongDual.toWeakDual (𝕜 := ℝ) (E := X) vStar ∈ V →
            p vStar ≤ 1 →
            ‖uStar - vStar‖ ≤ 17 * ε) := by
  let B : Set (WeakDual ℝ X) := weakStarClosedUnitBall ℝ X
  have hB_comp : IsCompact B := isCompact_weakStarClosedUnitBall_real X
  let K : ℕ → Set (WeakDual ℝ X) := fun k ↦ szlenkIter ℝ ε B (k : Ordinal.{u})
  have hK_comp : ∀ k : ℕ, IsCompact (K k) := fun k ↦ isCompact_szlenkIter hB_comp _
  have hK_sub_B : ∀ k : ℕ, K k ⊆ B := fun k ↦ by
    simpa [K, B, szlenkIter_zero] using
      szlenkIter_antitone_ord (𝕜 := ℝ) (ε := ε) (K := B) (OrderBot.bot_le (k : Ordinal.{u}))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  let r : ℝ := 1 - 1 / (2 * (n : ℝ))
  have hr_ge : (1 / 2 : ℝ) ≤ r := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [r]; linarith
  have hr_pos : 0 < r := by linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith [show (0 : ℝ) < 1 / (2 * (n : ℝ)) by positivity]
  have hr_pow_ge : (1 / 2 : ℝ) ≤ r ^ n := by
    have hbern := one_add_mul_le_pow (a := -(1 / (2 * (n : ℝ)))) (by dsimp [r] at hr_ge; linarith) n
    have hmul : 1 + (n : ℝ) * -(1 / (2 * (n : ℝ))) = 1 / 2 := by field_simp [hn_pos.ne']; ring
    have hbase : 1 + -(1 / (2 * (n : ℝ))) = r := by dsimp [r]; ring
    rwa [hmul, hbase] at hbern
  have hrinv_pow_le : ∀ k : ℕ, k ≤ n → (r⁻¹ : ℝ) ^ k ≤ 2 := fun k hk ↦ by
    rw [inv_pow]
    exact (inv_le_comm₀ (pow_pos hr_pos k) (by norm_num)).mpr
      (by linarith [hr_pow_ge.trans (pow_le_pow_of_le_one hr_pos.le hr_lt.le hk)])
  let M : Set (WeakDual ℝ X) := ⋃ k : Fin n, ((r⁻¹ : ℝ) ^ k.val) • K k.val
  have hB_sub_M : B ⊆ M := fun w hw ↦
    mem_iUnion.mpr ⟨⟨0, hn⟩, by simp [K, szlenkIter_zero, hw]⟩
  have hM_comp : IsCompact M :=
    isCompact_iUnion fun k ↦ (hK_comp k.val).smul ((r⁻¹ : ℝ) ^ k.val)
  have hM_sym : ∀ w ∈ M, -w ∈ M := fun w hw ↦ by
    obtain ⟨k, v, hv, rfl⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨k, -v, neg_mem_szlenkIter_nat k.val hv, by simp⟩
  have hM_norm_le : ∀ w ∈ M, ‖WeakDual.toStrongDual w‖ ≤ 2 := fun w hw ↦ by
    obtain ⟨k, v, hv, rfl⟩ := mem_iUnion.mp hw
    rw [map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr_pos.le) _)]
    have hv1 : ‖WeakDual.toStrongDual v‖ ≤ 1 :=
      mem_weakStarClosedUnitBall_iff.mp (hK_sub_B k.val hv)
    exact (mul_le_mul_of_nonneg_left hv1 (pow_nonneg (inv_nonneg.mpr hr_pos.le) _)).trans
      (by rw [mul_one]; exact hrinv_pow_le k.val k.isLt.le)
  let W : Set (WeakDual ℝ X) := closure (convexHull ℝ M)
  have hW_closed : IsClosed W := isClosed_closure
  have hW_conv : Convex ℝ W := (convex_convexHull ℝ M).closure
  have hM_sub_W : M ⊆ W := (subset_convexHull ℝ M).trans subset_closure
  have hB_sub_W : B ⊆ W := hB_sub_M.trans hM_sub_W
  have h0_mem_W : (0 : WeakDual ℝ X) ∈ W := hB_sub_W (by rw [mem_weakStarClosedUnitBall_iff]; simp)
  have hW_norm_le : ∀ w ∈ W, ‖WeakDual.toStrongDual w‖ ≤ 2 := by
    let B₂ : Set (WeakDual ℝ X) := {w | ‖WeakDual.toStrongDual w - WeakDual.toStrongDual 0‖ ≤ 2}
    have hB₂_eq : B₂ = {w | ‖WeakDual.toStrongDual w‖ ≤ 2} := by ext w; simp [B₂]
    have hW_sub : W ⊆ B₂ := closure_minimal
      (convexHull_min (fun w hw ↦ by rw [hB₂_eq]; exact hM_norm_le w hw)
        (convex_weakStar_norm_sub_le 0 2)) (isClosed_weakStar_norm_sub_le 0 (by norm_num))
    exact fun w hw ↦ by have := hW_sub hw; rwa [hB₂_eq] at this
  have hW_comp : IsCompact W := (hB_comp.smul (2 : ℝ)).of_isClosed_subset hW_closed fun w hw ↦
    ⟨(2⁻¹ : ℝ) • w, by
      rw [mem_weakStarClosedUnitBall_iff, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]; linarith [hW_norm_le w hw],
      by dsimp only; rw [smul_smul]; norm_num⟩
  have hW_sym : ∀ w ∈ W, -w ∈ W := by
    have hsub : W ⊆ (fun w : WeakDual ℝ X ↦ -w) ⁻¹' W := closure_minimal
      (convexHull_min (fun w hw ↦ hM_sub_W (hM_sym w hw)) fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
        change -(a • w₁ + b • w₂) ∈ W; rw [neg_add, ← smul_neg, ← smul_neg]
        exact hW_conv hw₁ hw₂ ha hb hab)
      (hW_closed.preimage continuous_neg)
    exact fun w hw ↦ hsub hw
  obtain ⟨hp_sub, hp_smul, hp_le_one, hp_bounds, hp_lsc⟩ :=
    gauge_of_weakStar_ball hW_closed hW_conv hW_sym hB_sub_W hW_norm_le
  let p : StrongDual ℝ X → ℝ := gauge (StrongDual.toWeakDual (𝕜 := ℝ) (E := X) ⁻¹' W)
  refine ⟨p, hp_sub, hp_smul, hp_bounds, hp_lsc, fun xStar hxStar_le hxStar_gt ↦ ?_⟩
  let Δ : ℝ := ε / (8 * (n : ℝ))
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_eq : 4 * Δ / (1 - r) = ε := by dsimp [Δ, r]; field_simp [hn_pos.ne']; ring
  have h1mΔ_pos : 0 < 1 - Δ := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hΔ_lt : Δ ≤ 1 / 8 := div_le_div₀ zero_le_one hε1 (by norm_num) (by linarith)
    linarith
  have hxStar_W : StrongDual.toWeakDual (𝕜 := ℝ) (E := X) xStar ∈ W :=
    (hp_le_one xStar).mp hxStar_le
  have hxStar_not : StrongDual.toWeakDual (𝕜 := ℝ) (E := X) xStar ∉ (1 - Δ) • W := by
    rintro ⟨w, hwW, hweq⟩
    have hpw : p (WeakDual.toStrongDual w) ≤ 1 :=
      (hp_le_one _).mpr (by rwa [WeakDual.toWeakDual_toStrongDual])
    have hx_eq : xStar = (1 - Δ) • WeakDual.toStrongDual w := by
      have := congrArg WeakDual.toStrongDual hweq; simpa [map_smul] using this.symm
    have hpx : p xStar ≤ 1 - Δ := by
      rw [hx_eq]; dsimp only [p] at hpw ⊢; rw [hp_smul, abs_of_pos h1mΔ_pos]; nlinarith
    exact not_lt_of_ge hpx hxStar_gt
  obtain ⟨x₀, c, hcW, hcx⟩ := weakStar_hahn_banach_closed_point
    (hW_conv.smul (1 - Δ)) (hW_comp.smul (1 - Δ)).isClosed hxStar_not
  have hc_pos : 0 < c := by
    have h0c := hcW 0 ⟨0, h0_mem_W, by simp⟩; rwa [weakDual_zero_apply] at h0c
  let evalW : Set ℝ := (fun w : WeakDual ℝ X ↦ w x₀) '' W
  have hevalW_comp : IsCompact evalW := hW_comp.image (WeakDual.continuous_eval continuous_id x₀)
  let s : ℝ := sSup evalW
  have hle_s : ∀ w ∈ W, w x₀ ≤ s := fun w hw ↦ le_csSup hevalW_comp.bddAbove ⟨w, hw, rfl⟩
  have hs_le : (1 - Δ) * s ≤ c := (le_div_iff₀' h1mΔ_pos).mp (csSup_le
    ⟨0, 0, h0_mem_W, weakDual_zero_apply x₀⟩ fun _ ⟨w, hwW, hy⟩ ↦ by
      rw [← hy]; exact (le_div_iff₀' h1mΔ_pos).mpr (hcW _ ⟨w, hwW, rfl⟩).le)
  have hs_pos : 0 < s := lt_of_lt_of_le (hc_pos.trans hcx) (hle_s _ hxStar_W)
  let x : X := s⁻¹ • x₀
  have hx_le : ∀ w ∈ W, w x ≤ 1 := fun w hw ↦ by
    rw [show w x = s⁻¹ * w x₀ from map_smul w s⁻¹ x₀]
    exact (mul_le_mul_of_nonneg_left (hle_s w hw) (inv_nonneg.mpr hs_pos.le)).trans_eq
      (inv_mul_cancel₀ hs_pos.ne')
  have hx_gt : 1 - Δ < (StrongDual.toWeakDual (𝕜 := ℝ) (E := X) xStar) x := by
    rw [show (StrongDual.toWeakDual (𝕜 := ℝ) (E := X) xStar) x =
        s⁻¹ * (StrongDual.toWeakDual (𝕜 := ℝ) (E := X) xStar) x₀ from map_smul _ s⁻¹ x₀]
    have hmul := mul_lt_mul_of_pos_left (lt_of_le_of_lt hs_le hcx) (inv_pos.mpr hs_pos)
    rwa [← mul_assoc, mul_comm s⁻¹ (1 - Δ), mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one] at hmul
  let F : Set (WeakDual ℝ X) := ⋃ k : Fin n, ((r⁻¹ : ℝ) ^ k.val) • K (k.val + 1)
  let Ω : Set (WeakDual ℝ X) := {w : WeakDual ℝ X | w x < (1 + r) / 2}
  have hΩ_open : IsOpen Ω := isOpen_lt (WeakDual.continuous_eval continuous_id x) continuous_const
  have hF_sub_Ω : F ⊆ Ω := fun w hw ↦ by
    obtain ⟨k, v, hv, rfl⟩ := mem_iUnion.mp hw
    have hk1_lt : k.val + 1 < n :=
      (Nat.succ_le_of_lt k.isLt).lt_or_eq.resolve_right fun heq ↦ by
      have hv' : v ∈ K n := heq ▸ hv; dsimp [K] at hv'; rw [hempty] at hv'; exact hv'
    have hmemM : ((r⁻¹ : ℝ) ^ (k.val + 1)) • v ∈ M :=
      mem_iUnion.mpr ⟨⟨k.val + 1, hk1_lt⟩, v, hv, rfl⟩
    have hdecomp : ((r⁻¹ : ℝ) ^ k.val) • v = r • (((r⁻¹ : ℝ) ^ (k.val + 1)) • v) := by
      rw [smul_smul, pow_succ', ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
    change (((r⁻¹ : ℝ) ^ k.val) • v) x < (1 + r) / 2
    rw [hdecomp]; change r * (((r⁻¹ : ℝ) ^ (k.val + 1)) • v) x < (1 + r) / 2
    nlinarith [hx_le _ (hM_sub_W hmemM)]
  let E₀ : Set (WeakDual ℝ X) := M ∩ {w : WeakDual ℝ X | w x ≤ (1 + r) / 2}
  have hE₀_ne : E₀.Nonempty := ⟨0, hB_sub_M (by rw [mem_weakStarClosedUnitBall_iff]; simp), by
    change (0 : WeakDual ℝ X) x ≤ (1 + r) / 2; rw [weakDual_zero_apply]; linarith⟩
  have hloc : ∀ z : ↑(M \ Ω), ∃ Nz : Set (WeakDual ℝ X), IsClosed Nz ∧ Nz ∈ 𝓝 z.val ∧
      ∀ u ∈ Nz ∩ M, ‖WeakDual.toStrongDual u - WeakDual.toStrongDual z.val‖ ≤ 2 * ε := by
    rintro ⟨z, hzM, hzΩ⟩
    have hzF : z ∉ F := fun h ↦ hzΩ (hF_sub_Ω h)
    have hpiece : ∀ k : Fin n, ∃ Vk : Set (WeakDual ℝ X), IsOpen Vk ∧ z ∈ Vk ∧
        ∀ u ∈ Vk ∩ (((r⁻¹ : ℝ) ^ k.val) • K k.val),
          ‖WeakDual.toStrongDual u - WeakDual.toStrongDual z‖ ≤ 2 * ε := fun k ↦ by
      let Mk : Set (WeakDual ℝ X) := ((r⁻¹ : ℝ) ^ k.val) • K k.val
      by_cases hzMk : z ∈ Mk
      · obtain ⟨z', hz'K, hz'eq⟩ := hzMk
        have hz'_notD : z' ∉ szlenkDeriv ℝ ε (K k.val) := fun hD ↦ hzF (mem_iUnion.mpr ⟨k, z', by
          dsimp [K] at hD ⊢; rwa [Nat.cast_add, Nat.cast_one, szlenkIter_add_one], hz'eq⟩)
        rw [mem_szlenkDeriv_iff, not_and, not_forall] at hz'_notD
        obtain ⟨U', hU'⟩ := hz'_notD hz'K; push Not at hU'
        obtain ⟨U₀, hU₀_sub, hU₀_open, hz'U₀⟩ := mem_nhds_iff.mp hU'.1
        refine ⟨(fun w : WeakDual ℝ X ↦ (r ^ k.val : ℝ) • w) ⁻¹' U₀,
          hU₀_open.preimage (continuous_id.const_smul (r ^ k.val)), ?_, ?_⟩
        · change (r ^ k.val : ℝ) • z ∈ U₀
          rwa [← hz'eq, smul_smul, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, one_smul]
        · rintro u ⟨huV, u', hu'K, rfl⟩
          have hu'U₀ : u' ∈ U₀ := by
            change (r ^ k.val : ℝ) • (((r⁻¹ : ℝ) ^ k.val) • u') ∈ U₀ at huV
            rwa [smul_smul, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, one_smul] at huV
          have hdiff := hU'.2 u' ⟨hU₀_sub hu'U₀, hu'K⟩ z' ⟨hU₀_sub hz'U₀, hz'K⟩
          rw [← hz'eq, map_smul, map_smul]
          have hsub_eq : ((r⁻¹ : ℝ) ^ k.val) • WeakDual.toStrongDual u' -
              ((r⁻¹ : ℝ) ^ k.val) • WeakDual.toStrongDual z' =
              ((r⁻¹ : ℝ) ^ k.val) • (WeakDual.toStrongDual u' - WeakDual.toStrongDual z') :=
            (smul_sub _ _ _).symm
          rw [hsub_eq, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr_pos.le) _)]
          exact mul_le_mul (hrinv_pow_le k.val k.isLt.le) hdiff (norm_nonneg _) (by norm_num)
      · exact ⟨Mkᶜ, ((hK_comp k.val).smul _).isClosed.isOpen_compl, hzMk,
          fun _ ⟨h1, h2⟩ ↦ absurd h2 h1⟩
    choose Vk hVk_open hzVk hVk_diam using hpiece
    obtain ⟨Nz, hNz_nhds, hNz_closed, hNz_sub⟩ := exists_mem_nhds_isClosed_subset
      ((isOpen_iInter_of_finite hVk_open).mem_nhds (mem_iInter.mpr hzVk))
    refine ⟨Nz, hNz_closed, hNz_nhds, fun u ⟨huN, huM⟩ ↦ ?_⟩
    obtain ⟨k, huk⟩ := mem_iUnion.mp huM
    exact hVk_diam k u ⟨mem_iInter.mp (hNz_sub huN) k, huk⟩
  choose Nz hNz_closed hNz_nhds hNz_diam using hloc
  obtain ⟨t, ht⟩ := (hM_comp.inter_right hΩ_open.isClosed_compl).elim_finite_subcover
    (fun z : ↑(M \ Ω) ↦ interior (Nz z)) (fun _ ↦ isOpen_interior)
    (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_interior_iff_mem_nhds.mpr (hNz_nhds ⟨z, hz⟩)⟩)
  let m : ℕ := t.card; let eqv : Fin m ≃ t := t.equivFin.symm
  let z : Fin m → WeakDual ℝ X := fun i ↦ (eqv i).val.val
  let Ez : Fin m → Set (WeakDual ℝ X) := fun i ↦ Nz (eqv i).val ∩ M
  let C₀ : Set (WeakDual ℝ X) := closure (convexHull ℝ E₀)
  let C : Fin m → Set (WeakDual ℝ X) := fun i ↦ closure (convexHull ℝ (Ez i))
  have hC₀_sub_W : C₀ ⊆ W := closure_mono (convexHull_mono inter_subset_left)
  have hC_sub_W : ∀ i : Fin m, C i ⊆ W := fun i ↦ closure_mono (convexHull_mono inter_subset_right)
  have hC₀_eval : ∀ u ∈ C₀, u x ≤ (1 + r) / 2 := closure_minimal
    (convexHull_min inter_subset_right fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ by
      have h1 : u₁ x ≤ (1 + r) / 2 := hu₁
      have h2 : u₂ x ≤ (1 + r) / 2 := hu₂
      change a * u₁ x + b * u₂ x ≤ (1 + r) / 2; nlinarith)
    (isClosed_le (WeakDual.continuous_eval continuous_id x) continuous_const)
  have hC_diam : ∀ i : Fin m, ∀ u ∈ C i,
      ‖WeakDual.toStrongDual u - WeakDual.toStrongDual (z i)‖ ≤ 2 * ε := fun i ↦
    closure_minimal (convexHull_min (fun u hu ↦ hNz_diam (eqv i).val u hu)
      (convex_weakStar_norm_sub_le (z i) (2 * ε)))
      (isClosed_weakStar_norm_sub_le (z i) (by positivity))
  let D : Option (Fin m) → Set (WeakDual ℝ X) := fun o ↦ match o with | none => C₀ | some i => C i
  have hM_sub_D : M ⊆ ⋃ o : Option (Fin m), D o := fun w hwM ↦ by
    by_cases hwΩ : w ∈ Ω
    · have hw_le : w x ≤ (1 + r) / 2 := le_of_lt hwΩ
      exact mem_iUnion.mpr ⟨none, ((subset_convexHull ℝ E₀).trans subset_closure) ⟨hwM, hw_le⟩⟩
    · obtain ⟨j, hjt, hjint⟩ := mem_iUnion₂.mp (ht ⟨hwM, hwΩ⟩)
      let i : Fin m := eqv.symm ⟨j, hjt⟩
      have heq : (eqv i).val = j := congrArg Subtype.val (eqv.apply_symm_apply ⟨j, hjt⟩)
      exact mem_iUnion.mpr ⟨some i,
        ((subset_convexHull ℝ (Ez i)).trans subset_closure) ⟨heq ▸ interior_subset hjint, hwM⟩⟩
  have hW_decomp : ∀ y ∈ W, ∃ (a : Option (Fin m) → ℝ) (u : Option (Fin m) → WeakDual ℝ X),
      (∀ o, 0 ≤ a o) ∧ (∑ o : Option (Fin m), a o = 1) ∧ (∀ o, u o ∈ D o) ∧
      y = ∑ o : Option (Fin m), a o • u o := fun y hy ↦
    convexHull_closure_subset_convexCombinations D
      (fun o ↦ by cases o with
        | none => exact hE₀_ne.mono ((subset_convexHull ℝ E₀).trans subset_closure)
        | some i =>
          exact Set.Nonempty.mono ((subset_convexHull ℝ (Ez i)).trans subset_closure)
            ⟨z i, mem_of_mem_nhds (hNz_nhds (eqv i).val), (eqv i).val.property.1⟩)
      (fun o ↦ by cases o with
        | none => exact hW_comp.of_isClosed_subset isClosed_closure hC₀_sub_W
        | some i => exact hW_comp.of_isClosed_subset isClosed_closure (hC_sub_W i))
      (fun o ↦ by cases o with
        | none => exact (convex_convexHull ℝ E₀).closure
        | some i => exact (convex_convexHull ℝ (Ez i)).closure)
      (closure_mono (convexHull_mono hM_sub_D) hy)
  let E : Submodule ℝ (StrongDual ℝ X) :=
    Submodule.span ℝ (Set.range fun i : Fin m ↦ WeakDual.toStrongDual (z i))
  have happrox : ∀ y ∈ W, 1 - 2 * Δ < y x →
      ∃ e ∈ E, ‖WeakDual.toStrongDual y - e‖ ≤ 4 * ε ∧ ‖e‖ ≤ 2 := fun y hyW hyx ↦ by
    obtain ⟨a, u, ha0, hasum, huD, rfl⟩ := hW_decomp y hyW
    rw [Fintype.sum_option] at hasum hyx ⊢
    have hsum_le : ∑ i : Fin m, a (some i) * (u (some i)) x ≤ ∑ i : Fin m, a (some i) :=
      Finset.sum_le_sum fun i _ ↦ by
        simpa [mul_one] using mul_le_mul_of_nonneg_left (hx_le _ (hC_sub_W i (huD (some i))))
          (ha0 _)
    have hyx_le : (a none • u none + ∑ i : Fin m, a (some i) • u (some i)) x ≤
        1 - a none * ((1 - r) / 2) := by
      have hev : ∀ y : X, (a none • u none + ∑ i : Fin m, a (some i) • u (some i)) y =
          a none * (u none) y + ∑ i : Fin m, a (some i) * (u (some i)) y := fun y ↦ by
        rw [← WeakDual.coe_toStrongDual, map_add, WeakDual.toStrongDual.map_smul, map_sum,
          add_apply, smul_apply, sum_apply, smul_eq_mul, WeakDual.coe_toStrongDual]
        congr 1
      rw [hev x]
      nlinarith [mul_le_mul_of_nonneg_left (hC₀_eval _ (huD none)) (ha0 none)]
    have ha0_lt : a none < ε := by
      rw [← hΔ_eq]; exact (lt_div_iff₀ (sub_pos.mpr hr_lt)).mpr (by linarith)
    let e : StrongDual ℝ X := ∑ i : Fin m, a (some i) • WeakDual.toStrongDual (z i)
    refine ⟨e, Submodule.sum_mem E fun i _ ↦
      Submodule.smul_mem E _ (Submodule.subset_span ⟨i, rfl⟩), ?_, ?_⟩
    · have hrew : WeakDual.toStrongDual (a none • u none +
          ∑ i : Fin m, a (some i) • u (some i)) - e =
          a none • WeakDual.toStrongDual (u none) + ∑ i : Fin m, a (some i) •
            (WeakDual.toStrongDual (u (some i)) - WeakDual.toStrongDual (z i)) := by
        dsimp [e]; rw [map_add, map_smul, map_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_sub]
      rw [hrew]
      have hsum_norm : ‖∑ i : Fin m, a (some i) •
          (WeakDual.toStrongDual (u (some i)) - WeakDual.toStrongDual (z i))‖ ≤
          (∑ i : Fin m, a (some i)) * (2 * ε) :=
        (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha0 (some i))]
          exact mul_le_mul_of_nonneg_left (hC_diam i _ (huD (some i))) (ha0 _)).trans_eq
            (Finset.sum_mul _ _ _).symm
      have h0_norm : ‖a none • WeakDual.toStrongDual (u none)‖ ≤ a none * 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha0 none)]
        exact mul_le_mul_of_nonneg_left (hW_norm_le _ (hC₀_sub_W (huD none))) (ha0 none)
      have hsum_le1 : ∑ i : Fin m, a (some i) ≤ 1 := by linarith [ha0 none]
      exact (norm_add_le _ _).trans (by nlinarith)
    · calc ‖e‖ ≤ ∑ i : Fin m, ‖a (some i) • WeakDual.toStrongDual (z i)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin m, a (some i) * 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha0 (some i))]
            exact mul_le_mul_of_nonneg_left (hM_norm_le _ (eqv i).val.property.1) (ha0 _)
        _ = (∑ i : Fin m, a (some i)) * 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 := by linarith [ha0 none]
  obtain ⟨N, a, ha_norm, ha_sep⟩ := exists_finite_eval_norming z hε0
  let xW : WeakDual ℝ X := StrongDual.toWeakDual (𝕜 := ℝ) (E := X) xStar
  let V : Set (WeakDual ℝ X) := {w : WeakDual ℝ X | 1 - 2 * Δ < w x} ∩
    ⋂ j : Fin N, {w : WeakDual ℝ X | |(w - xW) (a j)| < ε / 4}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const (WeakDual.continuous_eval continuous_id x)).inter
      (isOpen_iInter_of_finite fun j ↦ isOpen_lt
        (WeakDual.continuous_eval (continuous_id.sub continuous_const) (a j)).abs
        continuous_const)
  have hxW_V : xW ∈ V := ⟨by change 1 - 2 * Δ < xW x; dsimp only [xW]; linarith [hx_gt],
    mem_iInter.mpr fun j ↦ by
      change |(xW - xW) (a j)| < ε / 4; rw [sub_self, weakDual_zero_apply, abs_zero]; positivity⟩
  refine ⟨V, hV_open.mem_nhds hxW_V, fun uStar huV hu_le vStar hvV hv_le ↦ ?_⟩
  obtain ⟨eu, heuE, heu_diff, heu_norm⟩ := happrox _ ((hp_le_one uStar).mp hu_le) huV.1
  obtain ⟨ev, hevE, hev_diff, hev_norm⟩ := happrox _ ((hp_le_one vStar).mp hv_le) hvV.1
  rw [StrongDual.toStrongDual_toWeakDual] at heu_diff hev_diff
  have he_lt : ‖eu - ev‖ < 9 * ε := by
    by_contra! hge
    obtain ⟨j, hj⟩ :=
      ha_sep (eu - ev) (E.sub_mem heuE hevE) hge ((norm_sub_le eu ev).trans (by linarith))
    have hu_j : |(uStar - xStar) (a j)| < ε / 4 := by
      have h1 := mem_iInter.mp huV.2 j
      change |(StrongDual.toWeakDual (𝕜 := ℝ) (E := X) uStar - xW) (a j)| < ε / 4 at h1
      dsimp only [xW] at h1
      rwa [← map_sub, StrongDual.toWeakDual_apply] at h1
    have hv_j : |(vStar - xStar) (a j)| < ε / 4 := by
      have h1 := mem_iInter.mp hvV.2 j
      change |(StrongDual.toWeakDual (𝕜 := ℝ) (E := X) vStar - xW) (a j)| < ε / 4 at h1
      dsimp only [xW] at h1
      rwa [← map_sub, StrongDual.toWeakDual_apply] at h1
    have huv_j : |(uStar - vStar) (a j)| < ε / 2 := by
      have h1 : (uStar - vStar) (a j) = (uStar - xStar) (a j) - (vStar - xStar) (a j) := by
        simp [sub_eq_add_neg]
      rw [h1]; exact (abs_sub _ _).trans_lt (by linarith)
    have hdu_j : |(uStar - eu) (a j)| ≤ 4 * ε := by
      have h1 := (uStar - eu).le_opNorm (a j); rw [Real.norm_eq_abs] at h1
      exact h1.trans
        ((mul_le_mul heu_diff (ha_norm j) (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
    have hdv_j : |(vStar - ev) (a j)| ≤ 4 * ε := by
      have h1 := (vStar - ev).le_opNorm (a j); rw [Real.norm_eq_abs] at h1
      exact h1.trans
        ((mul_le_mul hev_diff (ha_norm j) (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
    have htri_j : |(eu - ev) (a j)| < (17 / 2 : ℝ) * ε := by
      have h1 : (eu - ev) (a j) =
          (uStar - vStar) (a j) - (uStar - eu) (a j) + (vStar - ev) (a j) := by
        simp only [sub_apply]; ring
      rw [h1]
      linarith [abs_add_le ((uStar - vStar) (a j) - (uStar - eu) (a j)) ((vStar - ev) (a j)),
        abs_sub ((uStar - vStar) (a j)) ((uStar - eu) (a j))]
    linarith
  rw [show uStar - vStar = (uStar - eu) + (eu - ev) - (vStar - ev) by abel]
  calc ‖(uStar - eu) + (eu - ev) - (vStar - ev)‖
      ≤ ‖(uStar - eu) + (eu - ev)‖ + ‖vStar - ev‖ := norm_sub_le _ _
    _ ≤ ‖uStar - eu‖ + ‖eu - ev‖ + ‖vStar - ev‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 17 * ε := by linarith

end SingleScaleRenorming

section DyadicCombination

private lemma tsum_half_pow_succ : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
  have h1 : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k; rw [pow_succ']
  rw [h1, tsum_mul_left, tsum_geometric_two]; norm_num

private lemma summable_half_pow_succ : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
  have h1 : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k; rw [pow_succ']
  rw [h1]; exact summable_geometric_two.mul_left (1 / 2 : ℝ)

private lemma lowerSemicontinuous_const_mul {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : LowerSemicontinuous f) {c : ℝ} (hc : 0 < c) :
    LowerSemicontinuous (fun x ↦ c * f x) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage] at hf ⊢; intro y
  have heq : (fun x ↦ c * f x) ⁻¹' Iic y = f ⁻¹' Iic (y / c) := by
    ext x; simp only [mem_preimage, mem_Iic, le_div_iff₀' hc]
  rw [heq]; exact hf (y / c)

private lemma lowerSemicontinuous_finset_sum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, LowerSemicontinuous (f i)) :
    LowerSemicontinuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lowerSemicontinuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Dyadic combination of single-scale weak$^*$-lower semicontinuous norms: if the finite Szlenk
stopping times at scales `2^(-(k+1))` are bounded by `M^(k+1)` (`M ≥ 2`), then there exists an
equivalent weak$^*$-lower semicontinuous dual norm `N` satisfying power-type `p`-`UKK^*` with
explicit `p ≥ 1` and `c₀ > 0`. -/
theorem exists_weakStarLscNorm_pUKKStar_of_pow_szlenkIter_eq_empty {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {M : ℕ} (hM : 2 ≤ M)
    (hpow : ∀ k : ℕ, szlenkIter ℝ ((1 / 2 : ℝ) ^ (k + 1)) (weakStarClosedUnitBall ℝ X)
      ((M ^ (k + 1) : ℕ) : Ordinal.{u}) = ∅) :
    ∃ (N : StrongDual ℝ X → ℝ) (p c₀ : ℝ),
      1 ≤ p ∧ 0 < c₀ ∧
      (∀ f g, N (f + g) ≤ N f + N g) ∧
      (∀ (a : ℝ) f, N (a • f) = |a| * N f) ∧
      (∀ f, (1 / 2 : ℝ) * ‖f‖ ≤ N f ∧ N f ≤ ‖f‖) ∧
      IsClosed {w : WeakDual ℝ X | N (WeakDual.toStrongDual w) ≤ 1} ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ xStar : StrongDual ℝ X, N xStar ≤ 1 →
        1 - c₀ * ε ^ p < N xStar →
        ∃ V ∈ 𝓝 (StrongDual.toWeakDual (𝕜 := ℝ) (E := X) xStar),
          ∀ uStar : StrongDual ℝ X, StrongDual.toWeakDual (𝕜 := ℝ) (E := X) uStar ∈ V →
            N uStar ≤ 1 →
          ∀ vStar : StrongDual ℝ X, StrongDual.toWeakDual (𝕜 := ℝ) (E := X) vStar ∈ V →
            N vStar ≤ 1 →
            N (uStar - vStar) ≤ ε) := by
  have hsingle : ∀ k : ℕ, ∃ pk : StrongDual ℝ X → ℝ,
      (∀ f g, pk (f + g) ≤ pk f + pk g) ∧ (∀ (a : ℝ) f, pk (a • f) = |a| * pk f) ∧
      (∀ f, (1 / 2 : ℝ) * ‖f‖ ≤ pk f ∧ pk f ≤ ‖f‖) ∧
      LowerSemicontinuous (fun w : WeakDual ℝ X ↦ pk (WeakDual.toStrongDual w)) ∧
      (∀ xStar : StrongDual ℝ X, pk xStar ≤ 1 →
        1 - (1 / 2 : ℝ) ^ (k + 1) / (8 * ((M ^ (k + 1) : ℕ) : ℝ)) < pk xStar →
        ∃ V ∈ 𝓝 (StrongDual.toWeakDual (𝕜 := ℝ) (E := X) xStar),
          ∀ uStar : StrongDual ℝ X, StrongDual.toWeakDual (𝕜 := ℝ) (E := X) uStar ∈ V →
            pk uStar ≤ 1 →
          ∀ vStar : StrongDual ℝ X, StrongDual.toWeakDual (𝕜 := ℝ) (E := X) vStar ∈ V →
            pk vStar ≤ 1 → ‖uStar - vStar‖ ≤ 17 * (1 / 2 : ℝ) ^ (k + 1)) := fun k ↦
    exists_weakStarLscNorm_ukkAt_of_szlenkIter_eq_empty (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) (one_le_pow₀ (by omega)) (hpow k)
  choose pk hpk_sub hpk_smul hpk_bnd hpk_lsc hpk_ukk using hsingle
  let N : StrongDual ℝ X → ℝ := fun f ↦ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * pk k f
  have hterm_nonneg : ∀ (k : ℕ) (f : StrongDual ℝ X), 0 ≤ (1 / 2 : ℝ) ^ (k + 1) * pk k f :=
    fun k f ↦ mul_nonneg (by positivity) (by linarith [(hpk_bnd k f).1, norm_nonneg f])
  have hsumm : ∀ f : StrongDual ℝ X, Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * pk k f) :=
    fun f ↦ Summable.of_nonneg_of_le (fun k ↦ hterm_nonneg k f)
      (fun k ↦ mul_le_mul_of_nonneg_left (hpk_bnd k f).2 (by positivity))
      (summable_half_pow_succ.mul_right ‖f‖)
  have hN_sub : ∀ f g, N (f + g) ≤ N f + N g := fun f g ↦ by
    dsimp [N]; rw [← (hsumm f).tsum_add (hsumm g)]
    exact (hsumm (f + g)).tsum_le_tsum
      (fun k ↦ by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hpk_sub k f g) (by positivity))
      ((hsumm f).add (hsumm g))
  have hN_smul : ∀ (a : ℝ) f, N (a • f) = |a| * N f := fun a f ↦ by
    dsimp [N]
    rw [show (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * pk k (a • f)) =
        fun k ↦ |a| * ((1 / 2 : ℝ) ^ (k + 1) * pk k f) by ext k; rw [hpk_smul k a f]; ring,
      tsum_mul_left]
  have hN_bnd : ∀ f, (1 / 2 : ℝ) * ‖f‖ ≤ N f ∧ N f ≤ ‖f‖ := fun f ↦
    ⟨calc (1 / 2 : ℝ) * ‖f‖ = (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) * ((1 / 2 : ℝ) * ‖f‖) := by
            rw [tsum_half_pow_succ, one_mul]
      _ = ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) * ‖f‖) := tsum_mul_right.symm
      _ ≤ N f := (summable_half_pow_succ.mul_right _).tsum_le_tsum
          (fun k ↦ mul_le_mul_of_nonneg_left (hpk_bnd k f).1 (by positivity)) (hsumm f),
    calc N f ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * ‖f‖ := (hsumm f).tsum_le_tsum
          (fun k ↦ mul_le_mul_of_nonneg_left (hpk_bnd k f).2 (by positivity))
          (summable_half_pow_succ.mul_right _)
      _ = ‖f‖ := by rw [tsum_mul_right, tsum_half_pow_succ, one_mul]⟩
  have hN_closed : IsClosed {w : WeakDual ℝ X | N (WeakDual.toStrongDual w) ≤ 1} := by
    have heq : {w : WeakDual ℝ X | N (WeakDual.toStrongDual w) ≤ 1} =
        ⋂ m : ℕ, {w : WeakDual ℝ X |
          ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) * pk k (WeakDual.toStrongDual w) ≤ 1} := by
      ext w; simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun hw m ↦ ((hsumm (WeakDual.toStrongDual w)).sum_le_tsum (Finset.range m)
          fun k _ ↦ hterm_nonneg k _).trans hw,
        fun hw ↦ (hsumm (WeakDual.toStrongDual w)).tsum_le_of_sum_range_le hw⟩
    rw [heq]
    exact isClosed_iInter fun m ↦ (lowerSemicontinuous_iff_isClosed_preimage.mp
      (lowerSemicontinuous_finset_sum (Finset.range m) fun k _ ↦
        lowerSemicontinuous_const_mul (hpk_lsc k) (by positivity))) 1
  let q₀ : ℕ := M + 1; let p : ℝ := ((q₀ + 2 : ℕ) : ℝ)
  let c₀ : ℝ := 1 / (256 * (102 : ℝ) ^ (q₀ + 2))
  refine ⟨N, p, c₀, by dsimp [p]; exact_mod_cast (by omega : 1 ≤ q₀ + 2),
    by dsimp [c₀]; positivity, hN_sub, hN_smul, hN_bnd, hN_closed, ?_⟩
  intro ε hε0 hε1 xStar hxN_le hxN_gt
  rw [Real.rpow_natCast ε (q₀ + 2)] at hxN_gt
  let Δ : ℝ := c₀ * ε ^ (q₀ + 2); have hΔ_pos : 0 < Δ := by dsimp [Δ, c₀]; positivity
  have hex_k : ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) ≤ ε / 51 :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)).eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 51))).exists
  classical
  let k : ℕ := Nat.find hex_k
  have hak_le : (1 / 2 : ℝ) ^ (k + 1) ≤ ε / 51 := Nat.find_spec hex_k
  have hk_ne0 : k ≠ 0 := fun h0 ↦ by have := hak_le; rw [h0] at this; norm_num at this; linarith
  have hak_gt : ε / 102 < (1 / 2 : ℝ) ^ (k + 1) := by
    have hprev := Nat.find_min hex_k (Nat.pred_lt hk_ne0); push Not at hprev
    have hk_eq : (Nat.find hex_k).pred + 1 = k := by
      change k.pred + 1 = k
      rw [Nat.pred_eq_sub_one]
      exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk_ne0)
    rw [hk_eq] at hprev
    rw [pow_succ']; linarith
  let ak : ℝ := (1 / 2 : ℝ) ^ (k + 1); have hak_pos : 0 < ak := by dsimp [ak]; positivity
  let δk : ℝ := ak / (8 * ((M ^ (k + 1) : ℕ) : ℝ))
  have hδk_pos : 0 < δk := by
    have : (0 : ℝ) < ((M ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < M) (k + 1)
    dsimp [δk]; positivity
  have hδk_ge : (1 / 8 : ℝ) * ak ^ q₀ ≤ δk := by
    have h2M_le : 2 * (M : ℝ) ≤ (2 : ℝ) ^ q₀ := by
      exact_mod_cast (Nat.mul_le_mul_left 2 (Nat.lt_two_pow_self (n := M)).le).trans_eq
        (pow_succ' 2 M).symm
    dsimp [δk, ak]; push_cast
    have h2M_pow : (2 * (M : ℝ)) ^ (k + 1) ≤ ((2 : ℝ) ^ (k + 1)) ^ q₀ :=
      (pow_le_pow_left₀ (by positivity) h2M_le (k + 1)).trans_eq
        (by rw [← pow_mul, ← pow_mul, mul_comm])
    have hLHS : (1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1)) ^ q₀ =
        1 / (8 * ((2 : ℝ) ^ (k + 1)) ^ q₀) := by rw [one_div_pow, one_div_pow, one_div_mul_one_div]
    have hRHS : (1 / 2 : ℝ) ^ (k + 1) / (8 * (M : ℝ) ^ (k + 1)) =
        1 / (8 * (2 * (M : ℝ)) ^ (k + 1)) := by rw [one_div_pow, div_div, mul_pow]; ring
    rw [hLHS, hRHS]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hΔ_lt : Δ < (1 / 32 : ℝ) * ak * ε * δk := by
    have h1 : (1 / 256 : ℝ) * ε * (ε / 102) ^ (q₀ + 1) < (1 / 256 : ℝ) * ε * ak ^ (q₀ + 1) :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hak_gt (by positivity) (Nat.succ_ne_zero q₀))
        (by positivity)
    have h2 : Δ < (1 / 256 : ℝ) * ε * (ε / 102) ^ (q₀ + 1) := by
      dsimp [Δ, c₀]; rw [div_pow, pow_succ ε (q₀ + 1), pow_succ (102 : ℝ) (q₀ + 1)]
      have hden : 256 * (102 : ℝ) ^ (q₀ + 1) < 256 * ((102 : ℝ) ^ (q₀ + 1) * 102) := by
        have hpos : (0 : ℝ) < 256 * (102 : ℝ) ^ (q₀ + 1) := by positivity
        nlinarith
      rw [show 1 / (256 * ((102 : ℝ) ^ (q₀ + 1) * 102)) * (ε ^ (q₀ + 1) * ε) =
            (ε ^ (q₀ + 1) * ε) / (256 * ((102 : ℝ) ^ (q₀ + 1) * 102)) by ring,
          show (1 / 256 : ℝ) * ε * (ε ^ (q₀ + 1) / (102 : ℝ) ^ (q₀ + 1)) =
            (ε ^ (q₀ + 1) * ε) / (256 * (102 : ℝ) ^ (q₀ + 1)) by ring]
      exact div_lt_div_of_pos_left (by positivity) (by positivity) hden
    have h3 : (1 / 256 : ℝ) * ε * ak ^ (q₀ + 1) ≤ (1 / 32 : ℝ) * ak * ε * δk := by
      calc (1 / 256 : ℝ) * ε * ak ^ (q₀ + 1)
          = (1 / 32 : ℝ) * ak * ε * ((1 / 8 : ℝ) * ak ^ q₀) := by rw [pow_succ']; ring
        _ ≤ (1 / 32 : ℝ) * ak * ε * δk := mul_le_mul_of_nonneg_left hδk_ge (by positivity)
    exact (h2.trans h1).trans_le h3
  have hxStar_norm : ‖xStar‖ ≤ 2 := by linarith [(hN_bnd xStar).1, hxN_le]
  let R : ℝ := pk k xStar + 2 * Δ / ak
  have hR_lt3 : R < 3 := by
    have hδk_le : δk ≤ 1 := by
      dsimp [δk, ak]
      have h1 : (1 : ℝ) ≤ ((M ^ (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast one_le_pow₀ (by omega : 1 ≤ M)
      exact (div_le_one (by linarith)).mpr
        ((pow_le_one₀ (by norm_num) (by norm_num)).trans (by linarith))
    have h2Δ : 2 * Δ / ak < 1 := (div_lt_one hak_pos).mpr (by
      have : ε * δk ≤ 1 := by nlinarith
      nlinarith [hΔ_lt])
    dsimp [R]; linarith [(hpk_bnd k xStar).2]
  have hex_L : ∃ L : ℕ, k < L ∧ 2 * (1 / 2 : ℝ) ^ L < Δ / 2 := by
    have htend : Tendsto (fun L : ℕ ↦ 2 * (1 / 2 : ℝ) ^ L) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul 2
    obtain ⟨L₀, hL₀⟩ := (htend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < Δ / 2))).exists
    exact ⟨max L₀ (k + 1), by omega, (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _))
        (by norm_num)).trans_lt hL₀⟩
  obtain ⟨L, hkL, hL_tail⟩ := hex_L
  let J : Finset ℕ := (Finset.range L).erase k
  let xW : WeakDual ℝ X := StrongDual.toWeakDual (𝕜 := ℝ) (E := X) xStar
  let W₀ : Set (WeakDual ℝ X) :=
    ⋂ j ∈ J, {w : WeakDual ℝ X | pk j xStar - Δ / 2 < pk j (WeakDual.toStrongDual w)}
  have hW₀_nhds : W₀ ∈ 𝓝 xW := by
    rw [Filter.biInter_finset_mem]; intro j _
    refine hpk_lsc j xW (pk j xStar - Δ / 2) ?_
    change pk j xStar - Δ / 2 < pk j (WeakDual.toStrongDual xW)
    dsimp only [xW]; rw [StrongDual.toStrongDual_toWeakDual]; linarith
  have hW₀_bound : ∀ uStar : StrongDual ℝ X,
      StrongDual.toWeakDual (𝕜 := ℝ) (E := X) uStar ∈ W₀ → N uStar ≤ 1 → pk k uStar ≤ R := by
    intro uStar huW₀ huN
    have htail : ∑' m : ℕ, (1 / 2 : ℝ) ^ (L + m + 1) * pk (L + m) xStar ≤ 2 * (1 / 2 : ℝ) ^ L := by
      have hle : ∑' m : ℕ, (1 / 2 : ℝ) ^ (L + m + 1) * pk (L + m) xStar ≤
          ∑' m : ℕ, (2 * (1 / 2 : ℝ) ^ L) * (1 / 2 : ℝ) ^ (m + 1) :=
        ((hsumm xStar).comp_injective (add_right_injective L)).tsum_le_tsum (fun m ↦ by
          have hpk_le : pk (L + m) xStar ≤ 2 := (hpk_bnd (L + m) xStar).2.trans hxStar_norm
          rw [show (1 / 2 : ℝ) ^ (L + m + 1) = (1 / 2 : ℝ) ^ L * (1 / 2 : ℝ) ^ (m + 1) by
            rw [add_assoc, pow_add]]
          have hpos : 0 ≤ (1 / 2 : ℝ) ^ L * (1 / 2 : ℝ) ^ (m + 1) := by positivity
          nlinarith) (summable_half_pow_succ.mul_left _)
      exact hle.trans_eq (by rw [tsum_mul_left, tsum_half_pow_succ, mul_one])
    have hsplit : ∑ j ∈ Finset.range L, (1 / 2 : ℝ) ^ (j + 1) * pk j xStar +
        ∑' m : ℕ, (1 / 2 : ℝ) ^ (L + m + 1) * pk (L + m) xStar = N xStar := by
      dsimp only [N]
      have h1 := (hsumm xStar).sum_add_tsum_nat_add L
      have heq_t : (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + L + 1) * pk (m + L) xStar) =
          fun m : ℕ ↦ (1 / 2 : ℝ) ^ (L + m + 1) * pk (L + m) xStar := by
        ext m; rw [add_comm m L]
      rwa [heq_t] at h1
    have hk_in : k ∈ Finset.range L := Finset.mem_range.mpr hkL
    have hJx := Finset.add_sum_erase (Finset.range L)
      (fun j ↦ (1 / 2 : ℝ) ^ (j + 1) * pk j xStar) hk_in
    have hJu := Finset.add_sum_erase (Finset.range L)
      (fun j ↦ (1 / 2 : ℝ) ^ (j + 1) * pk j uStar) hk_in
    have hsum_u_le : ak * pk k uStar + ∑ j ∈ J, (1 / 2 : ℝ) ^ (j + 1) * pk j uStar ≤ 1 := by
      change (1 / 2 : ℝ) ^ (k + 1) * pk k uStar +
        ∑ j ∈ (Finset.range L).erase k, (1 / 2 : ℝ) ^ (j + 1) * pk j uStar ≤ 1
      rw [hJu]
      exact ((hsumm uStar).sum_le_tsum (Finset.range L) fun j _ ↦ hterm_nonneg j uStar).trans huN
    have hsum_J_le : ∑ j ∈ J, (1 / 2 : ℝ) ^ (j + 1) * pk j xStar - Δ / 2 ≤
        ∑ j ∈ J, (1 / 2 : ℝ) ^ (j + 1) * pk j uStar := by
      have h1 : ∑ j ∈ J, (1 / 2 : ℝ) ^ (j + 1) * (pk j xStar - Δ / 2) ≤
          ∑ j ∈ J, (1 / 2 : ℝ) ^ (j + 1) * pk j uStar := Finset.sum_le_sum fun j hj ↦ by
        have hlt := mem_iInter₂.mp huW₀ j hj
        rw [mem_ofPred_eq, StrongDual.toStrongDual_toWeakDual] at hlt
        exact mul_le_mul_of_nonneg_left hlt.le (by positivity)
      have h2 : ∑ j ∈ J, (1 / 2 : ℝ) ^ (j + 1) * (pk j xStar - Δ / 2) =
          ∑ j ∈ J, (1 / 2 : ℝ) ^ (j + 1) * pk j xStar -
            (∑ j ∈ J, (1 / 2 : ℝ) ^ (j + 1)) * (Δ / 2) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have h3 : ∑ j ∈ J, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 :=
        (summable_half_pow_succ.sum_le_tsum J fun _ _ ↦ by positivity).trans_eq tsum_half_pow_succ
      nlinarith
    have hdiff : ak * pk k uStar ≤ ak * pk k xStar + 2 * Δ := by
      change (1 / 2 : ℝ) ^ (k + 1) * pk k uStar ≤ (1 / 2 : ℝ) ^ (k + 1) * pk k xStar + 2 * Δ
      dsimp only [ak, J] at hsum_u_le hsum_J_le ⊢
      linarith
    have hdiv := div_le_div_of_nonneg_right hdiff hak_pos.le
    dsimp [R]; rwa [mul_div_cancel_left₀ _ hak_pos.ne', add_div,
      mul_div_cancel_left₀ _ hak_pos.ne'] at hdiv
  by_cases hR_small : R ≤ ε / 4
  · refine ⟨W₀, hW₀_nhds, fun uStar huW huN vStar hvW hvN ↦ ?_⟩
    have hu_norm : ‖uStar‖ ≤ 2 * R := by linarith [(hpk_bnd k uStar).1, hW₀_bound uStar huW huN]
    have hv_norm : ‖vStar‖ ≤ 2 * R := by linarith [(hpk_bnd k vStar).1, hW₀_bound vStar hvW hvN]
    exact ((hN_bnd _).2.trans (norm_sub_le _ _)).trans (by linarith)
  · push Not at hR_small
    have hR_pos : 0 < R := (by positivity : (0 : ℝ) < ε / 4).trans hR_small
    let yStar : StrongDual ℝ X := R⁻¹ • xStar
    have hy_le : pk k yStar ≤ 1 := by
      dsimp [yStar]; rw [hpk_smul k, abs_of_pos (inv_pos.mpr hR_pos)]
      exact (inv_mul_le_one₀ hR_pos).mpr (by
        dsimp [R]; linarith [div_pos (mul_pos zero_lt_two hΔ_pos) hak_pos])
    have hy_gt : 1 - δk < pk k yStar := by
      dsimp [yStar]; rw [hpk_smul k, abs_of_pos (inv_pos.mpr hR_pos)]
      have h2 : 2 * Δ / ak < R * δk :=
        ((div_lt_iff₀ hak_pos).mpr (by linarith [hΔ_lt])).trans
          (mul_lt_mul_of_pos_right hR_small hδk_pos)
      have h4 := mul_lt_mul_of_pos_left
        (show R * (1 - δk) < pk k xStar by dsimp [R] at h2 ⊢; linarith) (inv_pos.mpr hR_pos)
      rwa [← mul_assoc, inv_mul_cancel₀ hR_pos.ne', one_mul] at h4
    obtain ⟨V₀, hV₀_nhds, hV₀_diam⟩ := hpk_ukk k yStar hy_le hy_gt
    let V : Set (WeakDual ℝ X) := W₀ ∩ (fun w : WeakDual ℝ X ↦ R⁻¹ • w) ⁻¹' V₀
    have hV_nhds : V ∈ 𝓝 xW := Filter.inter_mem hW₀_nhds
      ((continuous_id.const_smul R⁻¹).continuousAt (by simpa [yStar, xW, map_smul] using hV₀_nhds))
    refine ⟨V, hV_nhds, fun uStar huV huN vStar hvV hvN ↦ ?_⟩
    have hu'_le : pk k (R⁻¹ • uStar) ≤ 1 := by
      rw [hpk_smul k, abs_of_pos (inv_pos.mpr hR_pos)]
      exact (inv_mul_le_one₀ hR_pos).mpr (hW₀_bound uStar huV.1 huN)
    have hv'_le : pk k (R⁻¹ • vStar) ≤ 1 := by
      rw [hpk_smul k, abs_of_pos (inv_pos.mpr hR_pos)]
      exact (inv_mul_le_one₀ hR_pos).mpr (hW₀_bound vStar hvV.1 hvN)
    have hdiam := hV₀_diam (R⁻¹ • uStar) (by simpa [map_smul] using huV.2) hu'_le
      (R⁻¹ • vStar) (by simpa [map_smul] using hvV.2) hv'_le
    have hscale : ‖uStar - vStar‖ = R * ‖R⁻¹ • uStar - R⁻¹ • vStar‖ := by
      have hsub_eq : R⁻¹ • uStar - R⁻¹ • vStar = R⁻¹ • (uStar - vStar) := (smul_sub _ _ _).symm
      rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos),
        ← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul]
    calc N (uStar - vStar) ≤ ‖uStar - vStar‖ := (hN_bnd _).2
      _ = R * ‖R⁻¹ • uStar - R⁻¹ • vStar‖ := hscale
      _ ≤ R * (17 * ak) := mul_le_mul_of_nonneg_left hdiam hR_pos.le
      _ ≤ 3 * (17 * (ε / 51)) := by nlinarith [hR_lt3, hak_le]
      _ = ε := by ring

end DyadicCombination

section QuantitativeUKKToAUC

private lemma exists_weakStarKerInterSubspace_subset_of_mem_nhds_zero_real
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set (WeakDual ℝ Y)} (hU : U ∈ 𝓝 (0 : WeakDual ℝ Y)) :
    ∃ (m : ℕ) (x : Fin m → Y),
      ∀ z ∈ AsymptoticConvexity.weakStarKerInterSubspace ℝ Y x,
        StrongDual.toWeakDual (𝕜 := ℝ) (E := Y) z ∈ U := by
  obtain ⟨W, hW, hWU⟩ := (mem_nhds_induced (fun (w : WeakDual ℝ Y) (y : Y) ↦ w y) 0 U).mp hU
  have hzero_fn : (fun y : Y ↦ (0 : WeakDual ℝ Y) y) = (0 : Y → ℝ) := by
    ext y; exact weakDual_zero_apply y
  have hW0 : W ∈ 𝓝 (0 : Y → ℝ) := hzero_fn ▸ hW
  obtain ⟨s, t, ht, hst⟩ := Filter.mem_pi'.mp (by rwa [nhds_pi] at hW0)
  let eFin : Fin s.card ≃ s := s.equivFin.symm
  let x : Fin s.card → Y := fun i ↦ (eFin i).val
  refine ⟨s.card, x, fun z hz ↦ hWU (hst fun y hy ↦ ?_)⟩
  rw [AsymptoticConvexity.mem_weakStarKerInterSubspace_iff] at hz
  have hxy : x (eFin.symm ⟨y, hy⟩) = y := congrArg Subtype.val (eFin.apply_symm_apply ⟨y, hy⟩)
  change z y ∈ t y; rw [show z y = 0 from hxy ▸ hz (eFin.symm ⟨y, hy⟩)]
  exact mem_of_mem_nhds (ht y)

/-- Quantitative implication from power-type `p`-`UKK^*` to power-type weak$^*$ asymptotic uniform
convexity (`AsymptoticConvexity.IsPWeakStarAUC ℝ p Y`). -/
theorem isPWeakStarAUC_of_pUKKStar {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p c₀ : ℝ} (hp : 1 ≤ p) (hc₀ : 0 < c₀)
    (hUKK : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ xStar ∈ Metric.closedBall (0 : StrongDual ℝ Y) 1,
      1 - c₀ * ε ^ p < ‖xStar‖ →
      ∃ V ∈ 𝓝 (StrongDual.toWeakDual (𝕜 := ℝ) (E := Y) xStar),
        ∀ uStar ∈ (StrongDual.toWeakDual (𝕜 := ℝ) (E := Y) ⁻¹' V) ∩ Metric.closedBall 0 1,
        ∀ vStar ∈ (StrongDual.toWeakDual (𝕜 := ℝ) (E := Y) ⁻¹' V) ∩ Metric.closedBall 0 1,
          ‖uStar - vStar‖ ≤ ε) :
    AsymptoticConvexity.IsPWeakStarAUC ℝ p Y := by
  rw [AsymptoticConvexity.isPWeakStarAUC_iff]
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos zero_lt_two p
  let c₁ : ℝ := min (c₀ / (2 : ℝ) ^ p) (1 / 2)
  have hc₁_pos : 0 < c₁ := lt_min (div_pos hc₀ h2p_pos) (by norm_num)
  refine ⟨hp, c₁ / 2, half_pos hc₁_pos, fun t ht ht1 xStar hxStar ↦ ?_⟩
  have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have htp_le : t ^ p ≤ 1 := Real.rpow_le_one ht.le ht1 (by linarith)
  let Δ₀ : ℝ := c₀ * (t / 2) ^ p; let Δ : ℝ := c₁ * t ^ p
  have hΔ_pos : 0 < Δ := mul_pos hc₁_pos htp_pos
  have hΔ_le_half : Δ ≤ 1 / 2 :=
    (mul_le_mul (min_le_right _ _) htp_le htp_pos.le (by norm_num)).trans_eq (mul_one _)
  have hΔ_le_Δ₀ : Δ ≤ Δ₀ := by
    dsimp [Δ, Δ₀]
    rw [Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 2), mul_div_assoc', ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) htp_pos.le
  let δ : ℝ := Δ / 2; let r : ℝ := 1 - Δ / 2
  have hr_ge : 3 / 4 ≤ r := by dsimp [r]; linarith
  have hr_pos : 0 < r := by linarith
  let wStar : StrongDual ℝ Y := r • xStar
  have hw_norm : ‖wStar‖ = r := by
    dsimp [wStar]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hxStar, mul_one]
  have hw_ball : wStar ∈ Metric.closedBall (0 : StrongDual ℝ Y) 1 := by
    rw [mem_closedBall_zero_iff, hw_norm]; dsimp [r]; linarith
  obtain ⟨V, hV, hV_diam⟩ := hUKK (t / 2) (half_pos ht) (by linarith) wStar hw_ball
    (by rw [hw_norm]; dsimp [r]; linarith)
  let wW : WeakDual ℝ Y := StrongDual.toWeakDual (𝕜 := ℝ) (E := Y) wStar
  let U : Set (WeakDual ℝ Y) := (fun u : WeakDual ℝ Y ↦ wW + u) ⁻¹' V
  have hU : U ∈ 𝓝 (0 : WeakDual ℝ Y) :=
    (continuous_const.add continuous_id).continuousAt (by simpa using hV)
  obtain ⟨m, x, hxU⟩ := exists_weakStarKerInterSubspace_subset_of_mem_nhds_zero_real hU
  let Z := AsymptoticConvexity.weakStarKerInterSubspace ℝ Y x
  refine ⟨Z, AsymptoticConvexity.weakStarKerInterSubspace_mem_weakStarCofSubspaces ℝ Y x,
    fun zStar hzStar ↦ ?_⟩
  let z₁ : StrongDual ℝ Y := (r * t) • (zStar : StrongDual ℝ Y)
  have hz₁_norm : ‖z₁‖ = r * t := by
    dsimp [z₁]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hr_pos ht), hzStar, mul_one]
  have hw_in_V : StrongDual.toWeakDual (𝕜 := ℝ) (E := Y) wStar ∈ V := mem_of_mem_nhds hV
  have hwz₁_not_ball : wStar + z₁ ∉ Metric.closedBall (0 : StrongDual ℝ Y) 1 := fun hmem ↦ by
    have hle := hV_diam (wStar + z₁)
      ⟨by simpa [U, wW, map_add] using hxU z₁ (Z.smul_mem _ zStar.property), hmem⟩
      wStar ⟨hw_in_V, hw_ball⟩
    rw [add_sub_cancel_left, hz₁_norm] at hle; nlinarith
  rw [mem_closedBall_zero_iff, not_le] at hwz₁_not_ball
  have hwz₁_eq : wStar + z₁ = r • (xStar + t • (zStar : StrongDual ℝ Y)) := by
    dsimp [wStar, z₁]; rw [smul_add, smul_smul]
  rw [hwz₁_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos] at hwz₁_not_ball
  have hprod : r * (1 + δ) < 1 := by
    have hsq : 0 < Δ ^ 2 := sq_pos_of_pos hΔ_pos; dsimp [r, δ]; nlinarith
  have hlt_mul : r * (1 + δ) < r * ‖xStar + t • (zStar : StrongDual ℝ Y)‖ :=
    hprod.trans hwz₁_not_ball
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [show c₁ / 2 * t ^ p = δ by dsimp [δ, Δ]; ring]
  nlinarith

end QuantitativeUKKToAUC

end PaperLib.NormedSpace
