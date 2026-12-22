/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.EnvelopingVNA
public import PaperLib.Analysis.VonNeumannAlgebra.JordanStarHom
public import TauCeti.Analysis.Normed.Algebra.Arens.ApproximateUnit

import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Functoriality

/-!
# Sherman–Takeda Bidual Isomorphism, Arens Regularity, and Enveloping Bitransposes

Building on `PaperLib.Analysis.CStarAlgebra.EnvelopingVNA`, this module constructs the
Sherman–Takeda isometric bidual isomorphism `CStarAlgebra.shermanTakedaEquiv`, identifies the
ultraweak topology on `envelopingVonNeumann A` with the weak-$\ast$ topology on the bidual
(`CStarAlgebra.tendsto_ultraweak_iff_tendsto_weakDual_shermanTakedaEquiv`), proves Arens
regularity of arbitrary (possibly non-unital) complex $C^*$-algebras
(`CStarAlgebra.arensMul_eq_arensMulRev`), and constructs the enveloping bitranspose
`CStarAlgebra.envelopingBitranspose` of bounded linear, multiplicative, and Jordan $\ast$-maps.

## Main declarations

* `CStarAlgebra.shermanTakedaEquiv`, `CStarAlgebra.shermanTakedaEquiv_apply`,
  `CStarAlgebra.shermanTakedaEquiv_toEnveloping`,
  `CStarAlgebra.shermanTakedaEquiv_symm_inclusionInDoubleDual`,
  `CStarAlgebra.tendsto_ultraweak_iff_tendsto_weakDual_shermanTakedaEquiv`.
* `CStarAlgebra.shermanTakedaEquiv_mul`, `CStarAlgebra.shermanTakedaEquiv_mul_rev`,
  `CStarAlgebra.arensMul_eq_arensMulRev`, `CStarAlgebra.continuous_toWeakDual_arensMul_right`.
* `CStarAlgebra.envelopingBitranspose`, `CStarAlgebra.envelopingBitranspose_def`,
  `CStarAlgebra.shermanTakedaEquiv_envelopingBitranspose`,
  `CStarAlgebra.envelopingDualExt_envelopingBitranspose`,
  `CStarAlgebra.envelopingBitranspose_toEnveloping`,
  `CStarAlgebra.norm_envelopingBitranspose`,
  `CStarAlgebra.isUltraweakContinuous_envelopingBitranspose`,
  `CStarAlgebra.eq_of_isUltraweakContinuous_of_toEnveloping_eq`,
  `CStarAlgebra.envelopingBitranspose_mul_of_map_mul`,
  `CStarAlgebra.envelopingBitranspose_mul_self_of_jordan`,
  `CStarAlgebra.envelopingBitranspose_star_of_map_star`,
  `CStarAlgebra.isJordanStarHom_envelopingBitranspose`.

## References

* Antonio M. Peralta, *A note on 2-local representations of C$^*$-algebras*, arXiv:1312.6850
  (2013) (source licensed under CC-PDDC).
-/

public section

open Filter Set Topology WeakDual
open scoped ComplexOrder CStarAlgebra InnerProductSpace MultiplierAlgebra lp

namespace CStarAlgebra

section ShermanTakedaAndArens

universe u v

attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

section ShermanTakeda

variable (A : Type u) [NonUnitalCStarAlgebra A]

private noncomputable def shermanTakedaAux (x : envelopingVonNeumann A) :
    StrongDual ℂ (StrongDual ℂ A) :=
  LinearMap.mkContinuous
    { toFun f := envelopingDualExt f x
      map_add' f₁ f₂ := by simp
      map_smul' c f := by simp }
    ‖x‖ fun f ↦ by
      calc ‖envelopingDualExt f x‖ ≤ ‖envelopingDualExt f‖ * ‖x‖ :=
            (envelopingDualExt f).le_opNorm x
        _ = ‖x‖ * ‖f‖ := by rw [norm_envelopingDualExt, mul_comm]

@[simp] private lemma shermanTakedaAux_apply (x : envelopingVonNeumann A) (f : StrongDual ℂ A) :
    shermanTakedaAux A x f = envelopingDualExt f x := rfl

private lemma norm_shermanTakedaAux (x : envelopingVonNeumann A) :
    ‖shermanTakedaAux A x‖ = ‖x‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg x) _) ?_
  let T : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A := x
  change ‖T‖ ≤ ‖shermanTakedaAux A x‖
  refine T.opNorm_le_bound (norm_nonneg _) fun ξ ↦ ?_
  let v : StrongDual ℂ A :=
    LinearMap.mkContinuous
      { toFun a := ⟪T ξ, envelopingRep A a ξ⟫_ℂ
        map_add' a b := by simp [inner_add_right]
        map_smul' c a := by simp [inner_smul_right] }
      (‖T ξ‖ * ‖ξ‖) fun a ↦ by
        calc ‖⟪T ξ, envelopingRep A a ξ⟫_ℂ‖
          _ ≤ ‖T ξ‖ * ‖envelopingRep A a ξ‖ := norm_inner_le_norm _ _
          _ ≤ ‖T ξ‖ * (‖envelopingRep A a‖ * ‖ξ‖) := by
              gcongr; exact (envelopingRep A a).le_opNorm ξ
          _ = ‖T ξ‖ * ‖ξ‖ * ‖a‖ := by rw [norm_envelopingRep]; ring
  have hv_norm : ‖v‖ ≤ ‖T ξ‖ * ‖ξ‖ := LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hv_ext : envelopingDualExt v x = ⟪T ξ, T ξ⟫_ℂ := by
    have h0 := envelopingDualExt_eq_sum_of_forall_apply_eq
      (f := v) (N := 1) (ξ := ![ξ]) (η := ![T ξ]) (fun a ↦ by simp [v]) x
    simpa [T] using h0
  have hsq : ‖T ξ‖ ^ 2 ≤ ‖shermanTakedaAux A x‖ * (‖T ξ‖ * ‖ξ‖) := by
    have hnorm_in : ‖⟪T ξ, T ξ⟫_ℂ‖ = ‖T ξ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow]
      simp
    calc ‖T ξ‖ ^ 2 = ‖shermanTakedaAux A x v‖ := by rw [shermanTakedaAux_apply, hv_ext, hnorm_in]
      _ ≤ ‖shermanTakedaAux A x‖ * ‖v‖ := (shermanTakedaAux A x).le_opNorm v
      _ ≤ ‖shermanTakedaAux A x‖ * (‖T ξ‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)
  rcases eq_or_lt_of_le (norm_nonneg (T ξ)) with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

private noncomputable def shermanTakedaLI :
    envelopingVonNeumann A →ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ A) where
  toFun := shermanTakedaAux A
  map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := ContinuousLinearMap.ext fun _ ↦ by simp
  norm_map' := norm_shermanTakedaAux A

private noncomputable def ampliationDual (ξ η : ℓ²(ℕ, EnvelopingHilbert A)) :
    StrongDual ℂ A :=
  LinearMap.mkContinuous
    { toFun a := ⟪η, lp.ampliation ℕ 2 (envelopingRep A a) ξ⟫_ℂ
      map_add' a b := by simp [map_add, inner_add_right]
      map_smul' c a := by simp [map_smul, inner_smul_right] }
    (‖η‖ * ‖ξ‖) fun a ↦ by
      calc ‖⟪η, lp.ampliation ℕ 2 (envelopingRep A a) ξ⟫_ℂ‖
        _ ≤ ‖η‖ * ‖lp.ampliation ℕ 2 (envelopingRep A a) ξ‖ := norm_inner_le_norm _ _
        _ ≤ ‖η‖ * (‖lp.ampliation ℕ 2 (envelopingRep A a)‖ * ‖ξ‖) := by
            gcongr; exact (lp.ampliation ℕ 2 (envelopingRep A a)).le_opNorm ξ
        _ ≤ ‖η‖ * (‖envelopingRep A a‖ * ‖ξ‖) := by
            gcongr; exact lp.norm_ampliation_le _
        _ = ‖η‖ * ‖ξ‖ * ‖a‖ := by rw [norm_envelopingRep]; ring

private lemma envelopingDualExt_ampliationDual (ξ η : ℓ²(ℕ, EnvelopingHilbert A))
    (x : envelopingVonNeumann A) :
    envelopingDualExt (ampliationDual A ξ η) x =
      ⟪η, lp.ampliation ℕ 2 (x : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A) ξ⟫_ℂ :=
  (eq_envelopingDualExt_of_ultraweak_continuous (ampliationDual A ξ η)
    (g := fun y : envelopingVonNeumann A ↦
      ⟪η, lp.ampliation ℕ 2 (y : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A) ξ⟫_ℂ)
    ((TauCeti.ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply ξ η).comp
      continuous_subtypeVal)
    (fun _ ↦ rfl) x).symm

private lemma continuous_toWeakDual_shermanTakedaLI :
    Continuous fun x : {T : TauCeti.ContinuousLinearMapUltraweak ℂ
        (EnvelopingHilbert A) (EnvelopingHilbert A) //
        T.toCLM ∈ envelopingVonNeumann A} ↦
      StrongDual.toWeakDual (shermanTakedaLI A ⟨x.val.toCLM, x.property⟩) :=
  WeakDual.continuous_of_continuous_eval fun f ↦ continuous_envelopingDualExt_ultraweak f

private noncomputable def shermanTakedaWeakReal :
    envelopingVonNeumann A →ₗ[ℝ] WeakDual ℂ (StrongDual ℂ A) where
  toFun x := StrongDual.toWeakDual (shermanTakedaLI A x)
  map_add' x y := by
    refine DFunLike.ext _ _ fun f ↦ ?_
    change shermanTakedaAux A (x + y) f = shermanTakedaAux A x f + shermanTakedaAux A y f
    simp
  map_smul' r x := by
    refine DFunLike.ext _ _ fun f ↦ ?_
    rw [RingHom.id_apply, WeakDual.real_smul_apply]
    change shermanTakedaAux A ((r : ℂ) • x) f = (r : ℂ) * shermanTakedaAux A x f
    simp

private lemma isCompact_shermanTakedaWeakReal_image_closedBall (R : ℝ) :
    IsCompact (shermanTakedaWeakReal A '' Metric.closedBall 0 R) := by
  let U := {T : TauCeti.ContinuousLinearMapUltraweak ℂ
      (EnvelopingHilbert A) (EnvelopingHilbert A) //
      T.toCLM ∈ envelopingVonNeumann A}
  let B_U : Set U := {T : U | ‖T.val.toCLM‖ ≤ R}
  have hBU_cpt : IsCompact B_U := by
    have hind : IsInducing (Subtype.val : U → _) := ⟨rfl⟩
    rw [hind.isCompact_iff]
    have himg : (Subtype.val : U → _) '' B_U =
        TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
          ((envelopingVonNeumann A : Set _) ∩ Metric.closedBall 0 R) := by
      ext W
      constructor
      · rintro ⟨⟨⟨T⟩, hTvna⟩, hTnorm, rfl⟩
        exact ⟨T, ⟨hTvna, by rwa [Metric.mem_closedBall, dist_zero_right]⟩, rfl⟩
      · rintro ⟨T, ⟨hTvna, hTball⟩, rfl⟩
        exact ⟨⟨_, hTvna⟩, by rwa [Metric.mem_closedBall, dist_zero_right] at hTball, rfl⟩
    rw [himg]
    exact isCompact_image_ultraweakOfCLM_envelopingVonNeumann_inter_closedBall A R
  let g_U : U → WeakDual ℂ (StrongDual ℂ A) :=
    fun T ↦ StrongDual.toWeakDual (shermanTakedaLI A ⟨T.val.toCLM, T.property⟩)
  let h_U : envelopingVonNeumann A → U :=
    fun x ↦ ⟨TauCeti.ContinuousLinearMapUltraweak.ofCLM (x : _ →L[ℂ] _), x.property⟩
  have hg_h (x : envelopingVonNeumann A) : g_U (h_U x) = shermanTakedaWeakReal A x := by
    apply DFunLike.ext; intro f
    change envelopingDualExt f ⟨(x : _ →L[ℂ] _), x.property⟩ = envelopingDualExt f x
    rfl
  have hMR_eq : shermanTakedaWeakReal A '' Metric.closedBall 0 R = g_U '' B_U := by
    ext ψ
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      exact ⟨h_U x, hx, hg_h x⟩
    · rintro ⟨⟨⟨T⟩, hTvna⟩, hT, rfl⟩
      refine ⟨⟨T, hTvna⟩, ?_, ?_⟩
      · rwa [Metric.mem_closedBall, dist_zero_right]
      · exact hg_h ⟨T, hTvna⟩
  rw [hMR_eq]
  exact hBU_cpt.image (continuous_toWeakDual_shermanTakedaLI A)

private lemma surjective_shermanTakedaLI : Function.Surjective (shermanTakedaLI A) := by
  intro Φ
  let R : ℝ := ‖Φ‖
  have hR_nn : 0 ≤ R := norm_nonneg Φ
  let M_R : Set (WeakDual ℂ (StrongDual ℂ A)) :=
    shermanTakedaWeakReal A '' Metric.closedBall 0 R
  have hMR_cpt : IsCompact M_R := isCompact_shermanTakedaWeakReal_image_closedBall A R
  have hMR_conv : Convex ℝ M_R := (convex_closedBall 0 R).linear_image (shermanTakedaWeakReal A)
  suffices hmem : StrongDual.toWeakDual Φ ∈ M_R by
    rcases hmem with ⟨x, -, hx⟩
    exact ⟨x, StrongDual.toWeakDual.injective hx⟩
  by_contra hnot
  obtain ⟨L, u, hLM, hLΦ⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hMR_conv hMR_cpt.isClosed hnot
  obtain ⟨f, hf⟩ := WeakDual.exists_forall_apply_eq_apply L
  have hu_pos : 0 < u := by
    have h0mem : (0 : WeakDual ℂ (StrongDual ℂ A)) ∈ M_R :=
      ⟨0, by simp [hR_nn], map_zero (shermanTakedaWeakReal A)⟩
    have h0lt := hLM 0 h0mem
    rw [hf 0] at h0lt
    change ((0 : ℂ)).re < u at h0lt
    simpa using h0lt
  have hu_lt : u < R * ‖f‖ := by
    have h1 : u < (Φ f).re := by simpa [hf (StrongDual.toWeakDual Φ)] using hLΦ
    exact h1.trans_le ((Complex.re_le_norm _).trans (Φ.le_opNorm f))
  have hR_pos : 0 < R := by
    by_contra hle
    have hR0 : R = 0 := le_antisymm (not_lt.mp hle) hR_nn
    rw [hR0, zero_mul] at hu_lt
    exact (hu_pos.trans hu_lt).false
  have hf_bound : ‖f‖ ≤ u / R := by
    refine f.opNorm_le_bound (div_nonneg hu_pos.le hR_pos.le) fun a ↦ ?_
    rcases eq_or_lt_of_le (norm_nonneg a) with ha0 | ha_pos
    · simp [norm_eq_zero.mp ha0.symm]
    · rcases eq_or_lt_of_le (norm_nonneg (f a)) with hfa0 | hfa_pos
      · rw [← hfa0]; positivity
      · let c : ℂ := ((R / ‖a‖ : ℝ) : ℂ) * (star (f a) / (‖f a‖ : ℂ))
        have hc_norm : ‖c‖ = R / ‖a‖ := by
          simp only [c, norm_mul, norm_div, norm_star, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg hR_pos.le ha_pos.le),
            Real.norm_of_nonneg hfa_pos.le, div_self hfa_pos.ne', mul_one]
        let b : A := c • a
        have hb_ball : toEnveloping A b ∈ Metric.closedBall 0 R := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_toEnveloping, norm_smul, hc_norm,
            div_mul_cancel₀ _ ha_pos.ne']
        have hb_lt : (f b).re < u := by
          simpa [shermanTakedaWeakReal, hf, shermanTakedaLI] using
            hLM (shermanTakedaWeakReal A (toEnveloping A b)) ⟨toEnveloping A b, hb_ball, rfl⟩
        have hfb : f b = ((R / ‖a‖ * ‖f a‖ : ℝ) : ℂ) := by
          dsimp [b, c]
          rw [map_smul, smul_eq_mul, mul_assoc, div_mul_eq_mul_div, Complex.conj_mul',
            ← Complex.ofReal_pow, sq, Complex.ofReal_mul, Complex.ofReal_mul,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hfa_pos.ne'),
            ← Complex.ofReal_mul]
        have hfb_re : R / ‖a‖ * ‖f a‖ < u := by simpa [hfb] using hb_lt
        rw [div_mul_eq_mul_div, div_lt_iff₀ ha_pos] at hfb_re
        rw [div_mul_eq_mul_div, le_div_iff₀' hR_pos]
        exact hfb_re.le
  have hcontrad : R * ‖f‖ ≤ u :=
    (mul_le_mul_of_nonneg_left hf_bound hR_pos.le).trans_eq (mul_div_cancel₀ u hR_pos.ne')
  linarith

/-- **Sherman–Takeda bidual isomorphism.** The enveloping von Neumann algebra
`envelopingVonNeumann A` of any (possibly non-unital) complex $C^*$-algebra `A` is canonically
isometrically isomorphic as a Banach space to the double dual `StrongDual ℂ (StrongDual ℂ A)`. -/
noncomputable def shermanTakedaEquiv :
    envelopingVonNeumann A ≃ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ A) :=
  LinearIsometryEquiv.ofSurjective (shermanTakedaLI A) (surjective_shermanTakedaLI A)

variable {A}

/-- Evaluation of `shermanTakedaEquiv A`: pairing `x : envelopingVonNeumann A` with
`f : StrongDual ℂ A` evaluates `envelopingDualExt f` at `x`. -/
@[simp] theorem shermanTakedaEquiv_apply (x : envelopingVonNeumann A) (f : StrongDual ℂ A) :
    shermanTakedaEquiv A x f = envelopingDualExt f x := by
  rw [shermanTakedaEquiv, LinearIsometryEquiv.coe_ofSurjective]
  rfl

/-- `shermanTakedaEquiv A` intertwines `toEnveloping A` with the canonical bidual inclusion
`NormedSpace.inclusionInDoubleDual ℂ A`. -/
@[simp] theorem shermanTakedaEquiv_toEnveloping (a : A) :
    shermanTakedaEquiv A (toEnveloping A a) = NormedSpace.inclusionInDoubleDual ℂ A a := by
  ext f; simp

/-- Inverse of `shermanTakedaEquiv A` on the canonical image of `A` in its bidual. -/
@[simp] theorem shermanTakedaEquiv_symm_inclusionInDoubleDual (a : A) :
    (shermanTakedaEquiv A).symm (NormedSpace.inclusionInDoubleDual ℂ A a) = toEnveloping A a :=
  (shermanTakedaEquiv A).symm_apply_eq.mpr (shermanTakedaEquiv_toEnveloping a).symm

private lemma continuous_toWeakDual_shermanTakedaEquiv :
    Continuous fun x : {T : TauCeti.ContinuousLinearMapUltraweak ℂ
        (EnvelopingHilbert A) (EnvelopingHilbert A) //
        T.toCLM ∈ envelopingVonNeumann A} ↦
      StrongDual.toWeakDual (shermanTakedaEquiv A ⟨x.val.toCLM, x.property⟩) := by
  simpa [shermanTakedaEquiv, LinearIsometryEquiv.coe_ofSurjective] using
    continuous_toWeakDual_shermanTakedaLI A

/-- **Sakai–Takesaki topological identification.** Under `shermanTakedaEquiv A`, ultraweak
convergence on `envelopingVonNeumann A` is equivalent to weak-$\ast$ convergence on
`WeakDual ℂ (StrongDual ℂ A)`. -/
theorem tendsto_ultraweak_iff_tendsto_weakDual_shermanTakedaEquiv {ι : Type*} {l : Filter ι}
    {x : ι → envelopingVonNeumann A} {y : envelopingVonNeumann A} :
    Tendsto (fun i ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM
        (x i : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A))
      l (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM
        (y : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A))) ↔
    Tendsto (fun i ↦ StrongDual.toWeakDual (shermanTakedaEquiv A (x i)))
      l (𝓝 (StrongDual.toWeakDual (shermanTakedaEquiv A y))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub : Tendsto (fun i ↦
        (⟨TauCeti.ContinuousLinearMapUltraweak.ofCLM (x i : _ →L[ℂ] _), (x i).property⟩ :
          {T : TauCeti.ContinuousLinearMapUltraweak ℂ
            (EnvelopingHilbert A) (EnvelopingHilbert A) //
            T.toCLM ∈ envelopingVonNeumann A}))
        l (𝓝 ⟨TauCeti.ContinuousLinearMapUltraweak.ofCLM (y : _ →L[ℂ] _), y.property⟩) :=
      tendsto_subtype_rng.mpr h
    exact ((continuous_toWeakDual_shermanTakedaEquiv (A := A)).tendsto _).comp hsub
  · rw [TauCeti.ContinuousLinearMapUltraweak.tendsto_iff_forall_inner_ampliation_apply_tendsto]
    intro ξ η
    have heval := WeakDual.tendsto_iff_forall_eval_tendsto.mp h (ampliationDual A ξ η)
    simpa [envelopingDualExt_ampliationDual] using heval

/-- `shermanTakedaEquiv A` intertwines operator multiplication on `envelopingVonNeumann A` with
the first Arens product `TauCeti.arensMul ℂ A`. -/
@[simp] theorem shermanTakedaEquiv_mul (x y : envelopingVonNeumann A) :
    shermanTakedaEquiv A (x * y) =
      TauCeti.arensMul ℂ A (shermanTakedaEquiv A x) (shermanTakedaEquiv A y) := by
  have hcont_uw : Continuous fun z : {T : TauCeti.ContinuousLinearMapUltraweak ℂ
        (EnvelopingHilbert A) (EnvelopingHilbert A) //
        T.toCLM ∈ envelopingVonNeumann A} ↦
      StrongDual.toWeakDual (shermanTakedaEquiv A ⟨z.val.toCLM, z.property⟩) :=
    continuous_toWeakDual_shermanTakedaEquiv
  have hstep1 (a : A) (z : envelopingVonNeumann A) :
      shermanTakedaEquiv A (toEnveloping A a * z) =
        TauCeti.arensMul ℂ A (shermanTakedaEquiv A (toEnveloping A a))
          (shermanTakedaEquiv A z) := by
    apply StrongDual.toWeakDual.injective
    have hc1 : Continuous fun z : {T : TauCeti.ContinuousLinearMapUltraweak ℂ
          (EnvelopingHilbert A) (EnvelopingHilbert A) //
          T.toCLM ∈ envelopingVonNeumann A} ↦
        StrongDual.toWeakDual (shermanTakedaEquiv A
            (toEnveloping A a * ⟨z.val.toCLM, z.property⟩)) := by
      have hm := (VonNeumannAlgebra.isUltraweakContinuous_iff _).mp
        ((VonNeumannAlgebra.isUltraweakContinuous_id _).const_mul (toEnveloping A a))
      exact hcont_uw.comp (hm.subtype_mk fun u ↦
          (toEnveloping A a * ⟨u.val.toCLM, u.property⟩).property)
    have hc2 : Continuous fun z : {T : TauCeti.ContinuousLinearMapUltraweak ℂ
          (EnvelopingHilbert A) (EnvelopingHilbert A) //
          T.toCLM ∈ envelopingVonNeumann A} ↦
        StrongDual.toWeakDual (TauCeti.arensMul ℂ A
          (shermanTakedaEquiv A (toEnveloping A a))
          (shermanTakedaEquiv A ⟨z.val.toCLM, z.property⟩)) := by
      rw [shermanTakedaEquiv_toEnveloping]
      exact (TauCeti.continuous_toWeakDual_arensMul_inclusionInDoubleDual_right a).comp hcont_uw
    refine eq_of_ultraweak_continuous_of_toEnveloping_eq A hc1 hc2 (fun b ↦ ?_) z
    change StrongDual.toWeakDual (shermanTakedaEquiv A (toEnveloping A a * toEnveloping A b)) =
      StrongDual.toWeakDual (TauCeti.arensMul ℂ A (shermanTakedaEquiv A (toEnveloping A a))
        (shermanTakedaEquiv A (toEnveloping A b)))
    rw [← map_mul, shermanTakedaEquiv_toEnveloping, shermanTakedaEquiv_toEnveloping,
      shermanTakedaEquiv_toEnveloping, TauCeti.arensMul_inclusionInDoubleDual]
  apply StrongDual.toWeakDual.injective
  have hc1 : Continuous fun z : {T : TauCeti.ContinuousLinearMapUltraweak ℂ
        (EnvelopingHilbert A) (EnvelopingHilbert A) //
        T.toCLM ∈ envelopingVonNeumann A} ↦
      StrongDual.toWeakDual (shermanTakedaEquiv A (⟨z.val.toCLM, z.property⟩ * y)) := by
    have hm := (VonNeumannAlgebra.isUltraweakContinuous_iff _).mp
      ((VonNeumannAlgebra.isUltraweakContinuous_id _).mul_const y)
    exact hcont_uw.comp (hm.subtype_mk fun u ↦ (⟨u.val.toCLM, u.property⟩ * y).property)
  have hc2 : Continuous fun z : {T : TauCeti.ContinuousLinearMapUltraweak ℂ
        (EnvelopingHilbert A) (EnvelopingHilbert A) //
        T.toCLM ∈ envelopingVonNeumann A} ↦
      StrongDual.toWeakDual (TauCeti.arensMul ℂ A
        (shermanTakedaEquiv A ⟨z.val.toCLM, z.property⟩) (shermanTakedaEquiv A y)) :=
    (TauCeti.continuous_toWeakDual_arensMul_left (shermanTakedaEquiv A y)).comp hcont_uw
  exact eq_of_ultraweak_continuous_of_toEnveloping_eq A hc1 hc2
    (fun a ↦ congrArg StrongDual.toWeakDual (hstep1 a y)) x

/-- `shermanTakedaEquiv A` also intertwines operator multiplication on `envelopingVonNeumann A`
with the second Arens product `TauCeti.arensMulRev ℂ A`. -/
theorem shermanTakedaEquiv_mul_rev (x y : envelopingVonNeumann A) :
    shermanTakedaEquiv A (x * y) =
      TauCeti.arensMulRev ℂ A (shermanTakedaEquiv A x) (shermanTakedaEquiv A y) := by
  have hcont_uw : Continuous fun z : {T : TauCeti.ContinuousLinearMapUltraweak ℂ
        (EnvelopingHilbert A) (EnvelopingHilbert A) //
        T.toCLM ∈ envelopingVonNeumann A} ↦
      StrongDual.toWeakDual (shermanTakedaEquiv A ⟨z.val.toCLM, z.property⟩) :=
    continuous_toWeakDual_shermanTakedaEquiv
  have hstep1 (z : envelopingVonNeumann A) (b : A) :
      shermanTakedaEquiv A (z * toEnveloping A b) =
        TauCeti.arensMulRev ℂ A (shermanTakedaEquiv A z)
          (shermanTakedaEquiv A (toEnveloping A b)) := by
    apply StrongDual.toWeakDual.injective
    have hc1 : Continuous fun z : {T : TauCeti.ContinuousLinearMapUltraweak ℂ
          (EnvelopingHilbert A) (EnvelopingHilbert A) //
          T.toCLM ∈ envelopingVonNeumann A} ↦
        StrongDual.toWeakDual (shermanTakedaEquiv A
            (⟨z.val.toCLM, z.property⟩ * toEnveloping A b)) := by
      have hm := (VonNeumannAlgebra.isUltraweakContinuous_iff _).mp
        ((VonNeumannAlgebra.isUltraweakContinuous_id _).mul_const (toEnveloping A b))
      exact hcont_uw.comp (hm.subtype_mk fun u ↦
          (⟨u.val.toCLM, u.property⟩ * toEnveloping A b).property)
    have hc2 : Continuous fun z : {T : TauCeti.ContinuousLinearMapUltraweak ℂ
          (EnvelopingHilbert A) (EnvelopingHilbert A) //
          T.toCLM ∈ envelopingVonNeumann A} ↦
        StrongDual.toWeakDual (TauCeti.arensMulRev ℂ A
          (shermanTakedaEquiv A ⟨z.val.toCLM, z.property⟩)
          (shermanTakedaEquiv A (toEnveloping A b))) := by
      rw [shermanTakedaEquiv_toEnveloping]
      exact (TauCeti.continuous_toWeakDual_arensMulRev_inclusionInDoubleDual_left b).comp hcont_uw
    refine eq_of_ultraweak_continuous_of_toEnveloping_eq A hc1 hc2 (fun a ↦ ?_) z
    change StrongDual.toWeakDual (shermanTakedaEquiv A (toEnveloping A a * toEnveloping A b)) =
      StrongDual.toWeakDual (TauCeti.arensMulRev ℂ A (shermanTakedaEquiv A (toEnveloping A a))
        (shermanTakedaEquiv A (toEnveloping A b)))
    rw [← map_mul, shermanTakedaEquiv_toEnveloping, shermanTakedaEquiv_toEnveloping,
      shermanTakedaEquiv_toEnveloping, TauCeti.arensMulRev_inclusionInDoubleDual]
  apply StrongDual.toWeakDual.injective
  have hc1 : Continuous fun z : {T : TauCeti.ContinuousLinearMapUltraweak ℂ
        (EnvelopingHilbert A) (EnvelopingHilbert A) //
        T.toCLM ∈ envelopingVonNeumann A} ↦
      StrongDual.toWeakDual (shermanTakedaEquiv A (x * ⟨z.val.toCLM, z.property⟩)) := by
    have hm := (VonNeumannAlgebra.isUltraweakContinuous_iff _).mp
      ((VonNeumannAlgebra.isUltraweakContinuous_id _).const_mul x)
    exact hcont_uw.comp (hm.subtype_mk fun u ↦ (x * ⟨u.val.toCLM, u.property⟩).property)
  have hc2 : Continuous fun z : {T : TauCeti.ContinuousLinearMapUltraweak ℂ
        (EnvelopingHilbert A) (EnvelopingHilbert A) //
        T.toCLM ∈ envelopingVonNeumann A} ↦
      StrongDual.toWeakDual (TauCeti.arensMulRev ℂ A
        (shermanTakedaEquiv A x) (shermanTakedaEquiv A ⟨z.val.toCLM, z.property⟩)) :=
    (TauCeti.continuous_toWeakDual_arensMulRev_right (shermanTakedaEquiv A x)).comp hcont_uw
  exact eq_of_ultraweak_continuous_of_toEnveloping_eq A hc1 hc2
    (fun b ↦ congrArg StrongDual.toWeakDual (hstep1 x b)) y

end ShermanTakeda

/-- **Arens regularity of complex $C^*$-algebras (Sherman–Takeda–Civin–Yood).** On the bidual of
any (possibly non-unital) complex $C^*$-algebra `A`, the two Arens products coincide:
`TauCeti.arensMul ℂ A = TauCeti.arensMulRev ℂ A`. -/
theorem arensMul_eq_arensMulRev (A : Type u) [NonUnitalCStarAlgebra A] :
    TauCeti.arensMul ℂ A = TauCeti.arensMulRev ℂ A := by
  ext F G f
  obtain ⟨x, rfl⟩ := (shermanTakedaEquiv A).surjective F
  obtain ⟨y, rfl⟩ := (shermanTakedaEquiv A).surjective G
  rw [← shermanTakedaEquiv_mul, ← shermanTakedaEquiv_mul_rev]

/-- Left multiplication for the first Arens product on the bidual of a complex $C^*$-algebra is
weak-$\ast$ continuous (complementing `TauCeti.continuous_toWeakDual_arensMul_left`). -/
theorem continuous_toWeakDual_arensMul_right {A : Type u} [NonUnitalCStarAlgebra A]
    (F : StrongDual ℂ (StrongDual ℂ A)) :
    Continuous fun G : WeakDual ℂ (StrongDual ℂ A) ↦
      StrongDual.toWeakDual (TauCeti.arensMul ℂ A F G.toStrongDual) := by
  rw [arensMul_eq_arensMulRev A]
  exact TauCeti.continuous_toWeakDual_arensMulRev_right F

section Bitranspose

variable {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- **Enveloping bitranspose** of a bounded linear map `T : A →L[ℂ] B` between complex
$C^*$-algebras, obtained by transporting the bidual transpose `T**` across the Sherman–Takeda
isomorphisms of `A` and `B`. -/
@[expose] noncomputable def envelopingBitranspose (T : A →L[ℂ] B) :
    envelopingVonNeumann A →L[ℂ] envelopingVonNeumann B :=
  (shermanTakedaEquiv B).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((ContinuousLinearMap.precomp ℂ
      (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ B →L[ℂ] StrongDual ℂ A)).comp
      (shermanTakedaEquiv A).toLinearIsometry.toContinuousLinearMap)

/-- Definitional unfolding of `CStarAlgebra.envelopingBitranspose`. -/
theorem envelopingBitranspose_def (T : A →L[ℂ] B) :
    envelopingBitranspose T =
      (shermanTakedaEquiv B).symm.toLinearIsometry.toContinuousLinearMap.comp
        ((ContinuousLinearMap.precomp ℂ
          (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ B →L[ℂ] StrongDual ℂ A)).comp
          (shermanTakedaEquiv A).toLinearIsometry.toContinuousLinearMap) := rfl

/-- `shermanTakedaEquiv` intertwines `envelopingBitranspose T` with the bidual transpose `T**`. -/
@[simp] theorem shermanTakedaEquiv_envelopingBitranspose (T : A →L[ℂ] B)
    (x : envelopingVonNeumann A) :
    shermanTakedaEquiv B (envelopingBitranspose T x) =
      ContinuousLinearMap.precomp ℂ
        (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ B →L[ℂ] StrongDual ℂ A)
        (shermanTakedaEquiv A x) :=
  (shermanTakedaEquiv B).apply_symm_apply _

/-- Pairing `envelopingBitranspose T x` with `g : StrongDual ℂ B` evaluates `envelopingDualExt`
of `g.comp T` at `x`. -/
@[simp] theorem envelopingDualExt_envelopingBitranspose (T : A →L[ℂ] B) (g : StrongDual ℂ B)
    (x : envelopingVonNeumann A) :
    envelopingDualExt g (envelopingBitranspose T x) = envelopingDualExt (g.comp T) x := by
  rw [← shermanTakedaEquiv_apply, shermanTakedaEquiv_envelopingBitranspose]
  change (shermanTakedaEquiv A x) (g.comp T) = envelopingDualExt (g.comp T) x
  exact shermanTakedaEquiv_apply x (g.comp T)

/-- `envelopingBitranspose T` extends `T` along the canonical embeddings `toEnveloping`. -/
@[simp] theorem envelopingBitranspose_toEnveloping (T : A →L[ℂ] B) (a : A) :
    envelopingBitranspose T (toEnveloping A a) = toEnveloping B (T a) := by
  apply (shermanTakedaEquiv B).injective
  rw [shermanTakedaEquiv_envelopingBitranspose, shermanTakedaEquiv_toEnveloping,
    shermanTakedaEquiv_toEnveloping]
  exact ContinuousLinearMap.precomp_precomp_inclusionInDoubleDual T a

/-- `envelopingBitranspose` preserves operator norms: `‖envelopingBitranspose T‖ = ‖T‖`. -/
@[simp] theorem norm_envelopingBitranspose (T : A →L[ℂ] B) :
    ‖envelopingBitranspose T‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
    rw [← (shermanTakedaEquiv B).norm_map, shermanTakedaEquiv_envelopingBitranspose]
    calc ‖ContinuousLinearMap.precomp ℂ
            (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ B →L[ℂ] StrongDual ℂ A)
            (shermanTakedaEquiv A x)‖
      _ ≤ ‖(ContinuousLinearMap.precomp ℂ
            (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ B →L[ℂ] StrongDual ℂ A) :
            StrongDual ℂ (StrongDual ℂ A) →L[ℂ] StrongDual ℂ (StrongDual ℂ B))‖ *
            ‖shermanTakedaEquiv A x‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖T‖ * ‖x‖ := by
          rw [ContinuousLinearMap.norm_precomp, ContinuousLinearMap.norm_precomp,
            (shermanTakedaEquiv A).norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (envelopingBitranspose T)) fun a ↦ ?_
    calc ‖T a‖ = ‖toEnveloping B (T a)‖ := (norm_toEnveloping B (T a)).symm
      _ = ‖envelopingBitranspose T (toEnveloping A a)‖ := by rw [envelopingBitranspose_toEnveloping]
      _ ≤ ‖envelopingBitranspose T‖ * ‖toEnveloping A a‖ := (envelopingBitranspose T).le_opNorm _
      _ = ‖envelopingBitranspose T‖ * ‖a‖ := by rw [norm_toEnveloping]

/-- `envelopingBitranspose T` is ultraweakly continuous between `envelopingVonNeumann A` and
`envelopingVonNeumann B`. -/
theorem isUltraweakContinuous_envelopingBitranspose (T : A →L[ℂ] B) :
    VonNeumannAlgebra.IsUltraweakContinuous (envelopingBitranspose T) := by
  rw [VonNeumannAlgebra.isUltraweakContinuous_tendsto_iff]
  intro l x a hx
  rw [tendsto_ultraweak_iff_tendsto_weakDual_shermanTakedaEquiv] at hx ⊢
  have hcont := (WeakDual.continuous_precomp
    (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ B →L[ℂ] StrongDual ℂ A)).tendsto
    (StrongDual.toWeakDual (shermanTakedaEquiv A a))
  have hcomp : Tendsto
      (fun i ↦ StrongDual.toWeakDual (shermanTakedaEquiv B (envelopingBitranspose T (x i)))) l
      (𝓝 (StrongDual.toWeakDual (ContinuousLinearMap.precomp ℂ
        (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ B →L[ℂ] StrongDual ℂ A)
        (shermanTakedaEquiv A a)))) := by
    refine (hcont.comp hx).congr' (Eventually.of_forall fun i ↦ ?_)
    change StrongDual.toWeakDual (ContinuousLinearMap.precomp ℂ
        (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ B →L[ℂ] StrongDual ℂ A)
        (shermanTakedaEquiv A (x i))) =
      StrongDual.toWeakDual (shermanTakedaEquiv B (envelopingBitranspose T (x i)))
    rw [shermanTakedaEquiv_envelopingBitranspose]
  simpa [shermanTakedaEquiv_envelopingBitranspose] using hcomp

/-- Two ultraweakly continuous maps between enveloping von Neumann algebras that agree on the
embedded $C^*$-algebra `toEnveloping A` are equal everywhere on `envelopingVonNeumann A`. -/
theorem eq_of_isUltraweakContinuous_of_toEnveloping_eq
    {f₁ f₂ : envelopingVonNeumann A → envelopingVonNeumann B}
    (hf₁ : VonNeumannAlgebra.IsUltraweakContinuous f₁)
    (hf₂ : VonNeumannAlgebra.IsUltraweakContinuous f₂)
    (heq : ∀ a : A, f₁ (toEnveloping A a) = f₂ (toEnveloping A a))
    (x : envelopingVonNeumann A) : f₁ x = f₂ x := by
  have hinj : Function.Injective fun y : envelopingVonNeumann B ↦
      TauCeti.ContinuousLinearMapUltraweak.ofCLM
        (y : EnvelopingHilbert B →L[ℂ] EnvelopingHilbert B) :=
    fun y₁ y₂ h ↦ Subtype.ext (congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM h)
  apply hinj
  exact eq_of_ultraweak_continuous_of_toEnveloping_eq A
    (g₁ := fun z : {T : TauCeti.ContinuousLinearMapUltraweak ℂ
        (EnvelopingHilbert A) (EnvelopingHilbert A) //
        T.toCLM ∈ envelopingVonNeumann A} ↦
      TauCeti.ContinuousLinearMapUltraweak.ofCLM
        ((f₁ ⟨z.val.toCLM, z.property⟩ : envelopingVonNeumann B) :
          EnvelopingHilbert B →L[ℂ] EnvelopingHilbert B))
    (g₂ := fun z : {T : TauCeti.ContinuousLinearMapUltraweak ℂ
        (EnvelopingHilbert A) (EnvelopingHilbert A) //
        T.toCLM ∈ envelopingVonNeumann A} ↦
      TauCeti.ContinuousLinearMapUltraweak.ofCLM
        ((f₂ ⟨z.val.toCLM, z.property⟩ : envelopingVonNeumann B) :
          EnvelopingHilbert B →L[ℂ] EnvelopingHilbert B))
    ((VonNeumannAlgebra.isUltraweakContinuous_iff f₁).mp hf₁)
    ((VonNeumannAlgebra.isUltraweakContinuous_iff f₂).mp hf₂)
    (fun a ↦ by
      change TauCeti.ContinuousLinearMapUltraweak.ofCLM
          ((f₁ (toEnveloping A a) : envelopingVonNeumann B) :
            EnvelopingHilbert B →L[ℂ] EnvelopingHilbert B) =
        TauCeti.ContinuousLinearMapUltraweak.ofCLM
          ((f₂ (toEnveloping A a) : envelopingVonNeumann B) :
            EnvelopingHilbert B →L[ℂ] EnvelopingHilbert B)
      rw [heq a])
    x

/-- If `T : A →L[ℂ] B` is multiplicative, then `envelopingBitranspose T` is multiplicative on
`envelopingVonNeumann A`. -/
theorem envelopingBitranspose_mul_of_map_mul (T : A →L[ℂ] B)
    (hT : ∀ a b : A, T (a * b) = T a * T b) (x y : envelopingVonNeumann A) :
    envelopingBitranspose T (x * y) = envelopingBitranspose T x * envelopingBitranspose T y := by
  apply (shermanTakedaEquiv B).injective
  rw [shermanTakedaEquiv_envelopingBitranspose, shermanTakedaEquiv_mul, shermanTakedaEquiv_mul,
    shermanTakedaEquiv_envelopingBitranspose, shermanTakedaEquiv_envelopingBitranspose]
  exact ContinuousLinearMap.precomp_precomp_arensMul T hT _ _

/-- **Jordan square preservation under bitranspose.** If `T : A →L[ℂ] B` preserves squares on `A`,
then `envelopingBitranspose T` preserves squares on `envelopingVonNeumann A`. -/
theorem envelopingBitranspose_mul_self_of_jordan (T : A →L[ℂ] B)
    (hT : ∀ a : A, T (a * a) = T a * T a) (x : envelopingVonNeumann A) :
    envelopingBitranspose T (x * x) = envelopingBitranspose T x * envelopingBitranspose T x := by
  have hanti_A (a b : A) : T (a * b + b * a) = T a * T b + T b * T a := by
    have hsum := hT (a + b)
    have h1 : (a + b) * (a + b) = a * a + b * b + (a * b + b * a) := by
      simp only [add_mul, mul_add]; abel
    have h2 : (T a + T b) * (T a + T b) = T a * T a + T b * T b + (T a * T b + T b * T a) := by
      simp only [add_mul, mul_add]; abel
    have h3 : T (a + b) = T a + T b := map_add T a b
    rw [h1, map_add, map_add, hT a, hT b, h3, h2] at hsum
    exact add_left_cancel hsum
  have hΦ_uw : VonNeumannAlgebra.IsUltraweakContinuous (envelopingBitranspose T) :=
    isUltraweakContinuous_envelopingBitranspose T
  have hstep1 (a : A) (z : envelopingVonNeumann A) :
      envelopingBitranspose T (toEnveloping A a * z + z * toEnveloping A a) =
        envelopingBitranspose T (toEnveloping A a) * envelopingBitranspose T z +
          envelopingBitranspose T z * envelopingBitranspose T (toEnveloping A a) := by
    refine eq_of_isUltraweakContinuous_of_toEnveloping_eq
      (hΦ_uw.comp (((VonNeumannAlgebra.isUltraweakContinuous_id _).const_mul
        (toEnveloping A a)).add
        ((VonNeumannAlgebra.isUltraweakContinuous_id _).mul_const (toEnveloping A a))))
      ((hΦ_uw.const_mul (envelopingBitranspose T (toEnveloping A a))).add
        (hΦ_uw.mul_const (envelopingBitranspose T (toEnveloping A a))))
      (fun b ↦ ?_) z
    change envelopingBitranspose T (toEnveloping A a * toEnveloping A b +
        toEnveloping A b * toEnveloping A a) =
      envelopingBitranspose T (toEnveloping A a) * envelopingBitranspose T (toEnveloping A b) +
        envelopingBitranspose T (toEnveloping A b) * envelopingBitranspose T (toEnveloping A a)
    rw [← map_mul, ← map_mul, ← map_add, envelopingBitranspose_toEnveloping, hanti_A a b,
      map_add, map_mul, map_mul, envelopingBitranspose_toEnveloping,
      envelopingBitranspose_toEnveloping]
  have hanti_VNA (y : envelopingVonNeumann A) :
      envelopingBitranspose T (x * y + y * x) =
        envelopingBitranspose T x * envelopingBitranspose T y +
          envelopingBitranspose T y * envelopingBitranspose T x :=
    eq_of_isUltraweakContinuous_of_toEnveloping_eq
      (hΦ_uw.comp (((VonNeumannAlgebra.isUltraweakContinuous_id _).mul_const y).add
        ((VonNeumannAlgebra.isUltraweakContinuous_id _).const_mul y)))
      ((hΦ_uw.mul_const (envelopingBitranspose T y)).add
        (hΦ_uw.const_mul (envelopingBitranspose T y)))
      (fun a ↦ hstep1 a y) x
  have hxx := hanti_VNA x
  have htwo1 : x * x + x * x = (2 : ℂ) • (x * x) := (two_smul ℂ (x * x)).symm
  have htwo2 : envelopingBitranspose T x * envelopingBitranspose T x +
      envelopingBitranspose T x * envelopingBitranspose T x =
      (2 : ℂ) • (envelopingBitranspose T x * envelopingBitranspose T x) :=
    (two_smul ℂ _).symm
  rw [htwo1, map_smul, htwo2] at hxx
  exact smul_right_injective _ two_ne_zero hxx

/-- **Star preservation under bitranspose.** If `T : A →L[ℂ] B` commutes with `star` on `A`, then
`envelopingBitranspose T` commutes with `star` on `envelopingVonNeumann A`. -/
theorem envelopingBitranspose_star_of_map_star (T : A →L[ℂ] B)
    (hT : ∀ a : A, T (star a) = star (T a)) (x : envelopingVonNeumann A) :
    envelopingBitranspose T (star x) = star (envelopingBitranspose T x) := by
  have hΦ_uw : VonNeumannAlgebra.IsUltraweakContinuous (envelopingBitranspose T) :=
    isUltraweakContinuous_envelopingBitranspose T
  refine eq_of_isUltraweakContinuous_of_toEnveloping_eq
    (hΦ_uw.comp (VonNeumannAlgebra.isUltraweakContinuous_id _).star) hΦ_uw.star (fun a ↦ ?_) x
  change envelopingBitranspose T (star (toEnveloping A a)) =
    star (envelopingBitranspose T (toEnveloping A a))
  rw [← map_star, envelopingBitranspose_toEnveloping, hT a, map_star,
    envelopingBitranspose_toEnveloping]

/-- A bounded Jordan $\ast$-homomorphism between complex $C^*$-algebras lifts via
`envelopingBitranspose` to a Jordan $\ast$-homomorphism between their enveloping von Neumann
algebras. -/
theorem isJordanStarHom_envelopingBitranspose (T : A →L[ℂ] B)
    (hT_sq : ∀ a : A, T (a * a) = T a * T a)
    (hT_star : ∀ a : A, T (star a) = star (T a)) :
    VonNeumannAlgebra.IsJordanStarHom (envelopingBitranspose T).toLinearMap :=
  ⟨envelopingBitranspose_star_of_map_star T hT_star,
    fun x _ ↦ envelopingBitranspose_mul_self_of_jordan T hT_sq x⟩

end Bitranspose

end ShermanTakedaAndArens

end CStarAlgebra
