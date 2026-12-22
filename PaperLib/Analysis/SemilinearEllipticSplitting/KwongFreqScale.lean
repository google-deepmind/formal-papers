module

public import PaperLib.Analysis.PDE.NehariMinimization

/-!
# Exact Frequency Rescaling for Autonomous Elliptic Solutions

Exact scaling bijection $S_\lambda u(x) = \lambda^{1/(p-2)} u(\sqrt{\lambda}\,x)$ transferring
weak solutions, Nehari manifold membership, autonomous actions, translations, signs, and
nonnegativity between $\lambda = 1$ and arbitrary $\lambda > 0$.

## Main declarations

* `TauCeti.kwongScaleSol`: frequency-rescaling map $S_\lambda u$.
* `TauCeti.kwong_scaleSol_autonomousAction`: exact action scaling law.
* `TauCeti.kwong_scaleSol_isMassNehariMember_iff`: invariance of Nehari membership.
* `TauCeti.kwong_scaleSol_isAutonomousLimitSol_iff`: invariance of autonomous weak solutions.
-/

public section
noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Pointwise Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section FrequencyScaling

/-- Frequency rescaling map $S_\lambda u(x) = \lambda^{1/(p-2)} u(\sqrt{\lambda}\,x)$ sending
solutions of $-\Delta u + u = |u|^{p-2} u$ to solutions of $-\Delta v + \lambda v = |v|^{p-2} v$.
-/
def kwongScaleSol {N : ℕ} (p lam : ℝ) (hlam : 0 < lam) (u : H₀¹(⊤Ω[N])) : H₀¹(⊤Ω[N]) :=
  (lam ^ (1 / (p - 2))) • W1p0.dilateUniv (N := N) (√lam) (Real.sqrt_pos.mpr hlam) u

/-- Almost-everywhere value formula for `kwongScaleSol`. -/
theorem kwong_value_scaleSol_ae {N : ℕ} {p lam : ℝ} (hlam : 0 < lam) (u : H₀¹(⊤Ω[N])) :
    (W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ lam ^ (1 / (p - 2)) * W1p.value (u : H¹(⊤Ω[N])) (√lam • x) := by
  let c : ℝ := lam ^ (1 / (p - 2))
  let v : H₀¹(⊤Ω[N]) := W1p0.dilateUniv (N := N) (√lam) (Real.sqrt_pos.mpr hlam) u
  have h1 : (W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ c * W1p.value (v : H¹(⊤Ω[N])) x := by
    have hsm : (W1p.value ((c • v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ)
        =ᵐ[volume.restrict ⊤Ω[N]] fun x ↦ c * W1p.value (v : H¹(⊤Ω[N])) x := by
      have hval : W1p.value ((c • v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) =
          c • W1p.value (v : H¹(⊤Ω[N])) := map_smul W1p.value c (v : H¹(⊤Ω[N]))
      exact hval.symm ▸ (Lp.coeFn_smul c (W1p.value (v : H¹(⊤Ω[N])))).mono fun _ hx ↦ hx
    exact hsm.filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
  have h2 := W1p0.value_dilateUniv_ae (N := N) (√lam) (Real.sqrt_pos.mpr hlam) u
  exact h1.trans (h2.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])

/-- Almost-everywhere weak-gradient formula for `kwongScaleSol`. -/
theorem kwong_gradient_scaleSol_ae {N : ℕ} {p lam : ℝ} (hlam : 0 < lam) (u : H₀¹(⊤Ω[N])) :
    (W1p.gradient (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ (lam ^ (1 / (p - 2)) * √lam) • W1p.gradient (u : H¹(⊤Ω[N])) (√lam • x) := by
  let c : ℝ := lam ^ (1 / (p - 2))
  let v : H₀¹(⊤Ω[N]) := W1p0.dilateUniv (N := N) (√lam) (Real.sqrt_pos.mpr hlam) u
  have h1 : (W1p.gradient (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ c • W1p.gradient (v : H¹(⊤Ω[N])) x := by
    have hsm : (W1p.gradient ((c • v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N])
        =ᵐ[volume.restrict ⊤Ω[N]] fun x ↦ c • W1p.gradient (v : H¹(⊤Ω[N])) x := by
      have hgrad : W1p.gradient ((c • v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) =
          c • W1p.gradient (v : H¹(⊤Ω[N])) := map_smul W1p.gradient c (v : H¹(⊤Ω[N]))
      exact hgrad.symm ▸ (Lp.coeFn_smul c (W1p.gradient (v : H¹(⊤Ω[N])))).mono fun _ hx ↦ hx
    exact hsm.filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
  have h2 := W1p0.gradient_dilateUniv_ae (N := N) (√lam) (Real.sqrt_pos.mpr hlam) u
  exact h1.trans (h2.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx, smul_smul])

private lemma ae_comp_smul {N : ℕ} {P : ℝ^[N] → Prop} {t : ℝ} (ht : 0 < t)
    (h : ∀ᵐ x : ℝ^[N], P x) : ∀ᵐ x : ℝ^[N], P (t • x) := by
  rw [ae_iff] at h ⊢
  have hset : {x : ℝ^[N] | ¬ P (t • x)} = t⁻¹ • {z : ℝ^[N] | ¬ P z} := by
    ext x; simp only [mem_smul_set, mem_ofPred_eq]
    constructor
    · intro hx; exact ⟨t • x, hx, by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]⟩
    · rintro ⟨z, hz, rfl⟩; rwa [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  rw [hset, Measure.addHaar_smul, h, mul_zero]

private lemma integral_const_mul_comp_smul {N : ℕ} (f : ℝ^[N] → ℝ) (a t : ℝ) (ht : 0 < t) :
    ∫ x : ℝ^[N], a * f (t • x) = (a * t ^ (-(N : ℝ))) * ∫ x : ℝ^[N], f x := by
  have hcomp := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℝ^[N])) f t
    (hR := ht.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hcomp
  rw [integral_const_mul, hcomp, Real.rpow_neg ht.le, Real.rpow_natCast, mul_assoc]

/-- Inverse law `kwongScaleSol p lam⁻¹ _ (kwongScaleSol p lam _ u) = u`. -/
theorem kwong_scaleSol_inv {N : ℕ} {p lam : ℝ} (hlam : 0 < lam) (u : H₀¹(⊤Ω[N])) :
    kwongScaleSol p lam⁻¹ (inv_pos.mpr hlam) (kwongScaleSol p lam hlam u) = u := by
  have ht : 0 < √lam := Real.sqrt_pos.mpr hlam
  have htinv : 0 < √lam⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr hlam)
  have hsq : √lam * √lam⁻¹ = 1 := by
    rw [Real.sqrt_inv, mul_inv_cancel₀ ht.ne']
  have hmul : lam⁻¹ ^ (1 / (p - 2)) * lam ^ (1 / (p - 2)) = 1 := by
    rw [← Real.mul_rpow (inv_pos.mpr hlam).le hlam.le, inv_mul_cancel₀ hlam.ne', Real.one_rpow]
  have h1 := kwong_value_scaleSol_ae (p := p) (inv_pos.mpr hlam) (kwongScaleSol p lam hlam u)
  have h2 := ae_comp_smul htinv (kwong_value_scaleSol_ae (p := p) hlam u)
  refine W1p0.ext_value (p := 2) (Lp.ext ?_)
  have hall : (W1p.value (kwongScaleSol p lam⁻¹ (inv_pos.mpr hlam)
        (kwongScaleSol p lam hlam u) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      W1p.value (u : H¹(⊤Ω[N])) := by
    filter_upwards [h1, h2] with x hx1 hx2
    calc W1p.value (kwongScaleSol p lam⁻¹ (inv_pos.mpr hlam)
            (kwongScaleSol p lam hlam u) : H¹(⊤Ω[N])) x
        = lam⁻¹ ^ (1 / (p - 2)) *
            W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])) (√lam⁻¹ • x) := hx1
      _ = lam⁻¹ ^ (1 / (p - 2)) *
            (lam ^ (1 / (p - 2)) * W1p.value (u : H¹(⊤Ω[N])) (√lam • (√lam⁻¹ • x))) :=
            congrArg _ hx2
      _ = (lam⁻¹ ^ (1 / (p - 2)) * lam ^ (1 / (p - 2))) *
            W1p.value (u : H¹(⊤Ω[N])) ((√lam * √lam⁻¹) • x) := by rw [mul_assoc, smul_smul]
      _ = W1p.value (u : H¹(⊤Ω[N])) x := by rw [hmul, one_mul, hsq, one_smul]
  exact hall.filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))

/-- `kwongScaleSol` commutes with negation. -/
theorem kwong_scaleSol_neg {N : ℕ} {p lam : ℝ} (hlam : 0 < lam) (u : H₀¹(⊤Ω[N])) :
    kwongScaleSol p lam hlam (-u) = -kwongScaleSol p lam hlam u := by
  simp [kwongScaleSol]

/-- `kwongScaleSol` is zero iff `u = 0`. -/
theorem kwong_scaleSol_ne_zero_iff {N : ℕ} {p lam : ℝ} (hlam : 0 < lam) (u : H₀¹(⊤Ω[N])) :
    kwongScaleSol p lam hlam u ≠ 0 ↔ u ≠ 0 := by
  constructor
  · intro h h0; apply h; subst h0; simp [kwongScaleSol]
  · intro h h0; apply h
    have := congrArg (kwongScaleSol p lam⁻¹ (inv_pos.mpr hlam)) h0
    rw [kwong_scaleSol_inv] at this
    simpa [kwongScaleSol] using this

/-- `kwongScaleSol` preserves a.e. nonnegativity. -/
theorem kwong_scaleSol_ae_nonneg_iff {N : ℕ} {p lam : ℝ} (hlam : 0 < lam) (u : H₀¹(⊤Ω[N])) :
    (∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])) x) ↔
      (∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (u : H¹(⊤Ω[N])) x) := by
  have hc : 0 < lam ^ (1 / (p - 2)) := Real.rpow_pos_of_pos hlam _
  have ht : 0 < √lam := Real.sqrt_pos.mpr hlam
  constructor
  · intro h
    have hcomp : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (u : H¹(⊤Ω[N])) (√lam • x) := by
      filter_upwards [h, kwong_value_scaleSol_ae (p := p) hlam u] with x hx hval
      rw [hval] at hx
      exact nonneg_of_mul_nonneg_right hx hc
    have h2 := ae_comp_smul (inv_pos.mpr ht) hcomp
    filter_upwards [h2] with x hx
    rwa [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at hx
  · intro h
    have hcomp := ae_comp_smul ht h
    filter_upwards [hcomp, kwong_value_scaleSol_ae (p := p) hlam u] with x hx hval
    rw [hval]; exact mul_nonneg hc.le hx

/-- Intertwining law between `kwongScaleSol` and `W1p0.translateUniv`. -/
theorem kwong_scaleSol_translateUniv {N : ℕ} {p lam : ℝ} (hlam : 0 < lam)
    (y : ℝ^[N]) (u : H₀¹(⊤Ω[N])) :
    kwongScaleSol p lam hlam (W1p0.translateUniv y u) =
      W1p0.translateUniv ((√lam)⁻¹ • y) (kwongScaleSol p lam hlam u) := by
  have ht : 0 < √lam := Real.sqrt_pos.mpr hlam
  refine W1p0.ext_value (p := 2) (Lp.ext ?_)
  have h1 := kwong_value_scaleSol_ae (p := p) hlam (W1p0.translateUniv y u)
  have h2 := ae_comp_smul ht (W1p0.value_translateUniv_ae y u)
  have h3 := W1p0.value_translateUniv_ae ((√lam)⁻¹ • y) (kwongScaleSol p lam hlam u)
  have h4 := (measurePreserving_sub_right (volume : Measure ℝ^[N]) ((√lam)⁻¹ • y)
    ).quasiMeasurePreserving.ae_eq_comp (kwong_value_scaleSol_ae (p := p) hlam u)
  have hall : (W1p.value (kwongScaleSol p lam hlam (W1p0.translateUniv y u) : H¹(⊤Ω[N])) :
      ℝ^[N] → ℝ) =ᵐ[volume]
      W1p.value (W1p0.translateUniv ((√lam)⁻¹ • y) (kwongScaleSol p lam hlam u) : H¹(⊤Ω[N])) := by
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    have harg : √lam • (x - (√lam)⁻¹ • y) = √lam • x - y := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    calc W1p.value (kwongScaleSol p lam hlam (W1p0.translateUniv y u) : H¹(⊤Ω[N])) x
        = lam ^ (1 / (p - 2)) *
            W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[N])) (√lam • x) := hx1
      _ = lam ^ (1 / (p - 2)) * W1p.value (u : H¹(⊤Ω[N])) (√lam • x - y) := congrArg _ hx2
      _ = lam ^ (1 / (p - 2)) * W1p.value (u : H¹(⊤Ω[N])) (√lam • (x - (√lam)⁻¹ • y)) := by
            rw [harg]
      _ = W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])) (x - (√lam)⁻¹ • y) := hx4.symm
      _ = W1p.value (W1p0.translateUniv ((√lam)⁻¹ • y)
            (kwongScaleSol p lam hlam u) : H¹(⊤Ω[N])) x := hx3.symm
  exact hall.filter_mono (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))

private lemma scale_norm_identities {N : ℕ} {p lam : ℝ} (hp2 : 2 < p) (hlam : 0 < lam)
    (u : H₀¹(⊤Ω[N])) :
    lam * ‖W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N]))‖ ^ 2 =
      lam ^ (p / (p - 2) - (N : ℝ) / 2) * ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2 ∧
    ‖W1p.gradient (kwongScaleSol p lam hlam u : H¹(⊤Ω[N]))‖ ^ 2 =
      lam ^ (p / (p - 2) - (N : ℝ) / 2) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 ∧
    (∫ x : ℝ^[N], |W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])) x| ^ p) =
      lam ^ (p / (p - 2) - (N : ℝ) / 2) * ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p := by
  have hp2ne : p - 2 ≠ 0 := (sub_pos.mpr hp2).ne'
  have ht : 0 < √lam := Real.sqrt_pos.mpr hlam
  let c : ℝ := lam ^ (1 / (p - 2))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hlam _
  have hv : W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])) =
      c • W1p.value (W1p0.dilateUniv (N := N) (√lam) ht u : H¹(⊤Ω[N])) :=
    map_smul W1p.value c (W1p0.dilateUniv (N := N) (√lam) ht u : H¹(⊤Ω[N]))
  have hval : ‖W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N]))‖ =
      c * ((√lam) ^ (-(N : ℝ) / 2) * ‖W1p.value (u : H¹(⊤Ω[N]))‖) :=
    (congrArg norm hv).trans <|
      (norm_smul c _).trans <|
        congrArg₂ (· * ·) (Real.norm_of_nonneg hc_pos.le)
          (W1p0.norm_value_dilateUniv (N := N) (√lam) ht u)
  have hg : W1p.gradient (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])) =
      c • W1p.gradient (W1p0.dilateUniv (N := N) (√lam) ht u : H¹(⊤Ω[N])) :=
    map_smul W1p.gradient c (W1p0.dilateUniv (N := N) (√lam) ht u : H¹(⊤Ω[N]))
  have hgrad : ‖W1p.gradient (kwongScaleSol p lam hlam u : H¹(⊤Ω[N]))‖ =
      c * ((√lam) ^ (1 - (N : ℝ) / 2) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖) :=
    (congrArg norm hg).trans <|
      (norm_smul c _).trans <|
        congrArg₂ (· * ·) (Real.norm_of_nonneg hc_pos.le)
          (W1p0.norm_gradient_dilateUniv (N := N) (√lam) ht u)
  refine ⟨?_, ?_, ?_⟩
  · have hcoef : lam * (c ^ 2 * ((√lam) ^ (-(N : ℝ) / 2)) ^ 2) =
        lam ^ (p / (p - 2) - (N : ℝ) / 2) := by
      dsimp only [c]
      calc lam * ((lam ^ (1 / (p - 2))) ^ 2 * ((√lam) ^ (-(N : ℝ) / 2)) ^ 2)
          = lam ^ (1 : ℝ) * (lam ^ (1 / (p - 2) * 2) *
              lam ^ ((1 / 2 : ℝ) * (-(N : ℝ) / 2) * 2)) := by
              rw [Real.rpow_one, ← Real.rpow_two (lam ^ _), ← Real.rpow_mul hlam.le,
                ← Real.rpow_two ((√lam) ^ _), Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le,
                ← Real.rpow_mul hlam.le]
        _ = lam ^ ((1 : ℝ) + (1 / (p - 2) * 2 + (1 / 2 : ℝ) * (-(N : ℝ) / 2) * 2)) := by
              rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]
        _ = lam ^ (p / (p - 2) - (N : ℝ) / 2) := by congr 1; field_simp [hp2ne]; ring
    calc lam * ‖W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N]))‖ ^ 2
        = lam * (c * ((√lam) ^ (-(N : ℝ) / 2) * ‖W1p.value (u : H¹(⊤Ω[N]))‖)) ^ 2 :=
            congrArg (fun r ↦ lam * r ^ 2) hval
      _ = (lam * (c ^ 2 * ((√lam) ^ (-(N : ℝ) / 2)) ^ 2)) *
            ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2 := by ring
      _ = lam ^ (p / (p - 2) - (N : ℝ) / 2) * ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2 := by rw [hcoef]
  · have hcoef : c ^ 2 * ((√lam) ^ (1 - (N : ℝ) / 2)) ^ 2 =
        lam ^ (p / (p - 2) - (N : ℝ) / 2) := by
      dsimp only [c]
      rw [← Real.rpow_two (lam ^ _), ← Real.rpow_mul hlam.le,
        ← Real.rpow_two ((√lam) ^ _), Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le,
        ← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]
      congr 1; field_simp [hp2ne]; ring
    calc ‖W1p.gradient (kwongScaleSol p lam hlam u : H¹(⊤Ω[N]))‖ ^ 2
        = (c * ((√lam) ^ (1 - (N : ℝ) / 2) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖)) ^ 2 :=
            congrArg (· ^ 2) hgrad
      _ = (c ^ 2 * ((√lam) ^ (1 - (N : ℝ) / 2)) ^ 2) *
            ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 := by ring
      _ = lam ^ (p / (p - 2) - (N : ℝ) / 2) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 := by rw [hcoef]
  · have hae := kwong_value_scaleSol_ae (p := p) hlam u
    have h1 : (∫ x : ℝ^[N], |W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])) x| ^ p) =
        c ^ p * (√lam) ^ (-(N : ℝ)) * ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ p := by
      let f : ℝ^[N] → ℝ := fun x ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ p
      have hcongr : (fun x : ℝ^[N] ↦ |W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])) x| ^ p)
          =ᵐ[volume] fun x ↦ c ^ p * f (√lam • x) :=
        hae.mono fun _ hx ↦ by
          dsimp only [f]
          rw [hx, abs_mul, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg _)]
      exact (integral_congr_ae hcongr).trans (integral_const_mul_comp_smul f (c ^ p) (√lam) ht)
    rw [h1]
    have hcoef : c ^ p * (√lam) ^ (-(N : ℝ)) = lam ^ (p / (p - 2) - (N : ℝ) / 2) := by
      dsimp only [c]
      rw [← Real.rpow_mul hlam.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le,
        ← Real.rpow_add hlam]
      congr 1; field_simp [hp2ne]; ring
    rw [hcoef]

/-- Exact action scaling formula under `kwongScaleSol`. -/
theorem kwong_scaleSol_autonomousAction {N : ℕ} {p lam : ℝ} (hp2 : 2 < p) (hlam : 0 < lam)
    (u : H₀¹(⊤Ω[N])) :
    autonomousAction ⊤Ω[N] p lam (kwongScaleSol p lam hlam u) =
      lam ^ (p / (p - 2) - (N : ℝ) / 2) * autonomousAction ⊤Ω[N] p 1 u := by
  obtain ⟨hv, hg, hp_int⟩ := scale_norm_identities hp2 hlam u
  rw [autonomousAction_def, autonomousEnergy_def, autonomousAction_def, autonomousEnergy_def]
  simp only [Opens.coe_top, setIntegral_univ, hg, hp_int]
  have hv' : (lam / 2) * ‖W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N]))‖ ^ 2 =
      lam ^ (p / (p - 2) - (N : ℝ) / 2) * ((1 / 2) * ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2) := by
    linarith [hv]
  rw [hv']; ring

/-- Exact equivalence of Nehari membership under `kwongScaleSol`. -/
theorem kwong_scaleSol_isMassNehariMember_iff {N : ℕ} {p lam : ℝ} (hp : IsEnergySubcritical N p)
    (hlam : 0 < lam) (u : H₀¹(⊤Ω[N])) :
    IsMassNehariMember ⊤Ω[N] p lam 0 (kwongScaleSol p lam hlam u) ↔
      IsMassNehariMember ⊤Ω[N] p 1 0 u := by
  obtain ⟨hN, hp2, hpstar⟩ := isEnergySubcritical_iff.mp hp
  obtain ⟨_, _, hLp⟩ := kwong_memLp_of_le_sobolevCritical hN hp2.le (fun h3 ↦ (hpstar h3).le)
  obtain ⟨hv, hg, hp_int⟩ := scale_norm_identities hp2 hlam u
  have hfac : 0 < lam ^ (p / (p - 2) - (N : ℝ) / 2) := Real.rpow_pos_of_pos hlam _
  simp only [isMassNehariMember_iff, Pi.zero_apply, zero_mul, integral_zero, add_zero, one_mul,
    Opens.coe_top, Measure.restrict_univ]
  constructor
  · rintro ⟨hne, -, -, heq⟩
    refine ⟨(kwong_scaleSol_ne_zero_iff (p := p) hlam u).mp hne, integrable_zero _ _ _,
      (hLp u).2.1, ?_⟩
    rw [hg, hv, hp_int, ← mul_add] at heq
    exact mul_left_cancel₀ hfac.ne' heq
  · rintro ⟨hne, -, -, heq⟩
    refine ⟨(kwong_scaleSol_ne_zero_iff (p := p) hlam u).mpr hne, integrable_zero _ _ _,
      (hLp (kwongScaleSol p lam hlam u)).2.1, ?_⟩
    rw [hg, hv, hp_int, ← mul_add, heq]

private lemma scaleSol_test_iff {N : ℕ} {p lam : ℝ} (hp2 : 2 < p) (hlam : 0 < lam)
    (ht : 0 < √lam) (u v : H₀¹(⊤Ω[N])) :
    (⟪W1p.gradient (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])),
        W1p.gradient (W1p0.dilateUniv (N := N) (√lam) ht v : H¹(⊤Ω[N]))⟫_ℝ +
      lam * ⟪W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])),
        W1p.value (W1p0.dilateUniv (N := N) (√lam) ht v : H¹(⊤Ω[N]))⟫_ℝ =
      ∫ x : ℝ^[N], |W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])) x| ^ (p - 2) *
        W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])) x *
        W1p.value (W1p0.dilateUniv (N := N) (√lam) ht v : H¹(⊤Ω[N])) x) ↔
    (⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (v : H¹(⊤Ω[N]))⟫_ℝ +
      ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (v : H¹(⊤Ω[N]))⟫_ℝ =
      ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) *
        W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x) := by
  let c : ℝ := lam ^ (1 / (p - 2))
  let φ : H₀¹(⊤Ω[N]) := W1p0.dilateUniv (N := N) (√lam) ht v
  have hp2ne : p - 2 ≠ 0 := (sub_pos.mpr hp2).ne'
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hlam _
  have hgu := kwong_gradient_scaleSol_ae (p := p) hlam u
  have hgv := W1p0.gradient_dilateUniv_ae (N := N) (√lam) ht v
  have hvu := kwong_value_scaleSol_ae (p := p) hlam u
  have hvv := W1p0.value_dilateUniv_ae (N := N) (√lam) ht v
  have hsq : √lam * √lam = lam := Real.mul_self_sqrt hlam.le
  have h1 : ⟪W1p.gradient (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])),
        W1p.gradient (φ : H¹(⊤Ω[N]))⟫_ℝ =
      (c * lam * (√lam) ^ (-(N : ℝ))) *
        ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (v : H¹(⊤Ω[N]))⟫_ℝ := by
    let fg : ℝ^[N] → ℝ := fun y ↦
      ⟪W1p.gradient (u : H¹(⊤Ω[N])) y, W1p.gradient (v : H¹(⊤Ω[N])) y⟫_ℝ
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    simp only [Opens.coe_top, setIntegral_univ]
    have hae : (fun x : ℝ^[N] ↦ ⟪W1p.gradient (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])) x,
          W1p.gradient (φ : H¹(⊤Ω[N])) x⟫_ℝ) =ᵐ[volume]
        fun x ↦ (c * lam) * fg (√lam • x) := by
      filter_upwards [hgu, hgv] with x h1 h2
      dsimp only [fg]
      rw [h1, h2, real_inner_smul_left, real_inner_smul_right]
      linear_combination (c * ⟪W1p.gradient (u : H¹(⊤Ω[N])) (√lam • x),
        W1p.gradient (v : H¹(⊤Ω[N])) (√lam • x)⟫_ℝ) * hsq
    exact (integral_congr_ae hae).trans (integral_const_mul_comp_smul fg (c * lam) (√lam) ht)
  have h2 : lam * ⟪W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])),
        W1p.value (φ : H¹(⊤Ω[N]))⟫_ℝ =
      (c * lam * (√lam) ^ (-(N : ℝ))) *
        ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (v : H¹(⊤Ω[N]))⟫_ℝ := by
    let fv : ℝ^[N] → ℝ := fun y ↦
      ⟪W1p.value (u : H¹(⊤Ω[N])) y, W1p.value (v : H¹(⊤Ω[N])) y⟫_ℝ
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    simp only [Opens.coe_top, setIntegral_univ]
    have hinner : ∀ {a b a' b' : ℝ}, a = c * a' → b = b' → ⟪a, b⟫_ℝ = c * ⟪a', b'⟫_ℝ := by
      intro a b a' b' ha hb
      rw [ha, hb]; change b' * (c * a') = c * (b' * a'); ring
    have hae : (fun x : ℝ^[N] ↦ ⟪W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])) x,
          W1p.value (φ : H¹(⊤Ω[N])) x⟫_ℝ) =ᵐ[volume]
        fun x ↦ c * fv (√lam • x) :=
      hvu.mp (hvv.mono fun _ h2 h1 ↦ hinner h1 h2)
    have hI := (integral_congr_ae hae).trans (integral_const_mul_comp_smul fv c (√lam) ht)
    calc lam * ∫ x : ℝ^[N], ⟪W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])) x,
            W1p.value (φ : H¹(⊤Ω[N])) x⟫_ℝ
        = lam * ((c * (√lam) ^ (-(N : ℝ))) * ∫ x : ℝ^[N], fv x) := congrArg (lam * ·) hI
      _ = (c * lam * (√lam) ^ (-(N : ℝ))) * ∫ x : ℝ^[N], fv x := by ring
  have h3 : (∫ x : ℝ^[N], |W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])) x| ^ (p - 2) *
        W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])) x *
        W1p.value (φ : H¹(⊤Ω[N])) x) =
      (c * lam * (√lam) ^ (-(N : ℝ))) *
        ∫ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) *
          W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x := by
    have hcp : c ^ (p - 2) * c = c * lam := by
      dsimp only [c]
      rw [← Real.rpow_mul hlam.le, one_div_mul_cancel hp2ne, Real.rpow_one, mul_comm]
    let fp : ℝ^[N] → ℝ := fun y ↦
      |W1p.value (u : H¹(⊤Ω[N])) y| ^ (p - 2) * W1p.value (u : H¹(⊤Ω[N])) y *
        W1p.value (v : H¹(⊤Ω[N])) y
    have hpow_alg : ∀ {a b a' b' : ℝ}, a = c * a' → b = b' →
        |a| ^ (p - 2) * a * b = (c * lam) * (|a'| ^ (p - 2) * a' * b') := by
      intro a b a' b' ha hb
      rw [ha, hb, abs_mul, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg _)]
      linear_combination (|a'| ^ (p - 2) * a' * b') * hcp
    have hae : (fun x : ℝ^[N] ↦ |W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])) x| ^ (p - 2) *
          W1p.value (kwongScaleSol p lam hlam u : H¹(⊤Ω[N])) x *
          W1p.value (φ : H¹(⊤Ω[N])) x) =ᵐ[volume]
        fun x ↦ (c * lam) * fp (√lam • x) :=
      hvu.mp (hvv.mono fun _ h2 h1 ↦ hpow_alg h1 h2)
    exact (integral_congr_ae hae).trans (integral_const_mul_comp_smul fp (c * lam) (√lam) ht)
  have hfac_ne : c * lam * (√lam) ^ (-(N : ℝ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc_pos.ne' hlam.ne') (Real.rpow_pos_of_pos ht _).ne'
  have hmul : ∀ {A B C A' B' C' k : ℝ}, k ≠ 0 → A = k * A' → B = k * B' → C = k * C' →
      (A + B = C ↔ A' + B' = C') := fun hk hA hB hC ↦ by
    rw [hA, hB, hC, ← mul_add]; exact mul_right_inj' hk
  exact hmul hfac_ne h1 h2 h3

/-- Exact equivalence of autonomous weak solutions under `kwongScaleSol`. -/
theorem kwong_scaleSol_isAutonomousLimitSol_iff {N : ℕ} {p lam : ℝ} (hp : IsEnergySubcritical N p)
    (hlam : 0 < lam) (u : H₀¹(⊤Ω[N])) :
    IsAutonomousLimitSol p lam (kwongScaleSol p lam hlam u) ↔ IsAutonomousLimitSol p 1 u := by
  obtain ⟨-, hp2, -⟩ := isEnergySubcritical_iff.mp hp
  have ht : 0 < √lam := Real.sqrt_pos.mpr hlam
  constructor
  · intro hsol
    have hsol' := isWeakSchrodingerSol_iff.mp (isAutonomousLimitSol_iff.mp hsol)
    refine isAutonomousLimitSol_iff.mpr (isWeakSchrodingerSol_iff.mpr fun v ↦ ?_)
    refine ⟨by simp, ?_, ?_⟩
    · simpa only [Opens.coe_top, Measure.restrict_univ] using
        (PaperLib.Analysis.PDE.hasDerivAt_integral_abs_rpow hp u v).1
    have htest := (hsol' (W1p0.dilateUniv (N := N) (√lam) ht v)).2.2
    simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, one_mul, Opens.coe_top,
      setIntegral_univ] at htest ⊢
    exact (scaleSol_test_iff hp2 hlam ht u v).mp htest
  · intro hsol
    have hsol' := isWeakSchrodingerSol_iff.mp (isAutonomousLimitSol_iff.mp hsol)
    refine isAutonomousLimitSol_iff.mpr (isWeakSchrodingerSol_iff.mpr fun φ ↦ ?_)
    refine ⟨by simp, ?_, ?_⟩
    · simpa only [Opens.coe_top, Measure.restrict_univ] using
        (PaperLib.Analysis.PDE.hasDerivAt_integral_abs_rpow hp
          (kwongScaleSol p lam hlam u) φ).1
    let v : H₀¹(⊤Ω[N]) := (W1p0.dilateUniv (N := N) (√lam) ht).symm φ
    have hφ : W1p0.dilateUniv (N := N) (√lam) ht v = φ :=
      (W1p0.dilateUniv (N := N) (√lam) ht).apply_symm_apply φ
    have htest := (hsol' v).2.2
    simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, one_mul, Opens.coe_top,
      setIntegral_univ] at htest ⊢
    have hres := (scaleSol_test_iff hp2 hlam ht u v).mpr htest
    rwa [hφ] at hres

end FrequencyScaling

end TauCeti

end
end
