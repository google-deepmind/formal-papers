/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundaryContinuity.CapacitaryPotential
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import PaperLib.Analysis.EllipticBoundaryContinuity.StampacchiaRegularity.OscillationUpgrade
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
import TauCeti.Analysis.PDE.Regularity.LocalBoundedness.Basic
import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Quantitative Upper Bounds for `a`-Capacitary Potentials

This module establishes the level-set energy identity, weak-$L^{n/(n-2)}$ tail bound, layer-cake
$L^1$ ball integral bound, and local $L^\infty$ upper bound for `TauCeti.PDE.capPotential` in
dimension $n \ge 3$:

1. **Level-set truncation energy identity** (`TauCeti.PDE.capPotential_energy_w1pTrunc_eq`): for
   every $t \in [0, 1]$, $a(T_t w, T_t w) = t \, a(w, w)$, where $T_t w = \min(w, t)$.
2. **Weak-$L^{n/(n-2)}$ level-set estimate** (`TauCeti.PDE.capPotential_meas_level_le`) and
   **layer-cake $L^1$ ball integral bound** (`TauCeti.PDE.capPotential_setIntegral_ball_le`).
3. **$L^\infty$ local upper bound** (`TauCeti.PDE.exists_capPotential_ae_le_mul_cap_div`): away
   from the condenser $K$, $w \le C \, \mathrm{cap}_2(K, B) / r^{n-2}$ a.e. on $B_r(x_0)$.
4. **Constant-shift energy identities** (`TauCeti.PDE.energyFormH1_sub_const_left`,
   `TauCeti.PDE.energyFormH1_const_sub_smul_left`) and **concentric ball capacity scaling**
   (`TauCeti.PDE.lsw_cap_closedBall_eq_rpow_mul`).

## References

* W. Littman, G. Stampacchia, H. F. Weinberger, *Regular points for elliptic equations with
  discontinuous coefficients*, Ann. Scuola Norm. Sup. Pisa (3) 17 (1963), 43--77.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Level-Set Truncation Energy Identity -/

section LevelSetIdentity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

omit [DecidableEq ι] in
/-- If `u ∈ capAdmissibleSet mu K B` satisfies `u ≤ 1` a.e. on `B` and `t ∈ [0, 1]`, then
`min(u, t) - t • u` lies in the range of `W1p0.extendByZeroL` from `B \ K` to `B`. -/
theorem w1pTrunc_sub_smul_mem_range_extendByZeroL
    {B : Opens (EuclideanSpace ℝ ι)} {K : Set (EuclideanSpace ℝ ι)}
    (hK : IsCompact K) {u : W1p0 mu B 2} (hu : u ∈ capAdmissibleSet mu K B)
    (hu1 : ∀ᵐ x ∂mu.restrict B, W1p.value (u : W1p mu B 2) x ≤ 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (⟨w1pTrunc ht0 (u : W1p mu B 2),
      w1pTrunc_mem_w1p0Submodule ht0 u.property⟩ : W1p0 mu B 2) - t • u ∈
      Set.range (W1p0.extendByZeroL (mu := mu) (p := 2)
        (Omega := ⟨(B : Set _) \ K, B.isOpen.sdiff hK.isClosed⟩) (Omega' := B) sdiff_subset) := by
  let U : Opens (EuclideanSpace ℝ ι) := ⟨(B : Set _) \ K, B.isOpen.sdiff hK.isClosed⟩
  have hU : U ≤ B := sdiff_subset
  let Φ : W1p0 mu B 2 → W1p0 mu B 2 := fun v ↦
    let v₁ : W1p mu B 2 := w1pTrunc zero_le_one (v : W1p mu B 2)
    ⟨w1pTrunc ht0 v₁,
      w1pTrunc_mem_w1p0Submodule ht0 (w1pTrunc_mem_w1p0Submodule zero_le_one v.property)⟩ -
      t • ⟨v₁, w1pTrunc_mem_w1p0Submodule zero_le_one v.property⟩
  have hΦ_cont : Continuous Φ := by
    have h1 : Continuous (fun v : W1p0 mu B 2 ↦
        (⟨w1pTrunc zero_le_one (v : W1p mu B 2),
          w1pTrunc_mem_w1p0Submodule zero_le_one v.property⟩ : W1p0 mu B 2)) :=
      ((continuous_w1pTrunc zero_le_one).comp continuous_subtypeVal).subtype_mk _
    have h2 : Continuous (fun v : W1p0 mu B 2 ↦
        (⟨w1pTrunc ht0 (w1pTrunc zero_le_one (v : W1p mu B 2)),
          w1pTrunc_mem_w1p0Submodule ht0
            (w1pTrunc_mem_w1p0Submodule zero_le_one v.property)⟩ : W1p0 mu B 2)) :=
      ((continuous_w1pTrunc ht0).comp
        ((continuous_w1pTrunc zero_le_one).comp continuous_subtypeVal)).subtype_mk _
    exact h2.sub (h1.const_smul t)
  have hrange_closed : IsClosed (Set.range (W1p0.extendByZeroL (mu := mu) (p := 2) hU)) := by
    have hisom : Isometry (W1p0.extendByZeroL (mu := mu) (p := 2) hU) :=
      AddMonoidHomClass.isometry_of_norm _ (W1p0.norm_extendByZeroL hU)
    exact hisom.isClosedEmbedding.isClosed_range
  have hcl : IsClosed (Φ ⁻¹' Set.range (W1p0.extendByZeroL (mu := mu) (p := 2) hU)) :=
    hrange_closed.preimage hΦ_cont
  have hmem : Φ u ∈ Set.range (W1p0.extendByZeroL (mu := mu) (p := 2) hU) := by
    rw [capAdmissibleSet_def] at hu
    refine (closure_minimal ?_ hcl) hu
    rw [capSmoothSet_def]
    rintro v ⟨φ, hv, V, hV, hKV, hφ1⟩
    change Φ v ∈ Set.range (W1p0.extendByZeroL (mu := mu) (p := 2) hU)
    let F : Set (EuclideanSpace ℝ ι) := tsupport (φ : EuclideanSpace ℝ ι → ℝ) \ V
    have hF_cpt : IsCompact F := φ.hasCompactSupport.diff hV
    have hF_sub : F ⊆ (U : Set (EuclideanSpace ℝ ι)) := fun x hx ↦
      ⟨φ.tsupport_subset hx.1, fun hxK ↦ hx.2 (hKV hxK)⟩
    have hΦv_val : ∀ᵐ x ∂mu.restrict B,
        W1p.value (Φ v : W1p mu B 2) x =
          min (min ((φ : EuclideanSpace ℝ ι → ℝ) x) 1) t -
            t * min ((φ : EuclideanSpace ℝ ι → ℝ) x) 1 := by
      let v₁ : W1p mu B 2 := w1pTrunc zero_le_one (v : W1p mu B 2)
      filter_upwards [
        W1p.value_sub_ae (w1pTrunc ht0 v₁) (t • v₁),
        value_w1pTrunc_ae ht0 v₁,
        W1p.value_smul_ae t v₁,
        value_w1pTrunc_ae zero_le_one (v : W1p mu B 2),
        hv ▸ W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := B) (p := 2) φ]
        with x hsub htr2 hsmul htr1 hφv
      change W1p.value (w1pTrunc ht0 v₁ - t • v₁) x = _
      rw [hsub, Pi.sub_apply, htr2, hsmul, Pi.smul_apply, smul_eq_mul, htr1, hφv]
    have hΦv_zero : ∀ᵐ x ∂mu.restrict B,
        x ∉ F → W1p.value (Φ v : W1p mu B 2) x = 0 := by
      filter_upwards [hΦv_val] with x hx hxF
      rw [hx]
      by_cases hxV : x ∈ V
      · have h1 : min ((φ : EuclideanSpace ℝ ι → ℝ) x) 1 = 1 := min_eq_right (hφ1 x hxV)
        rw [h1, min_eq_right ht1, mul_one, sub_self]
      · have hxT : x ∉ tsupport (φ : EuclideanSpace ℝ ι → ℝ) :=
          fun ht ↦ hxF ⟨ht, hxV⟩
        have h0 : (φ : EuclideanSpace ℝ ι → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hxT
        rw [h0, min_eq_left zero_le_one, min_eq_left ht0, mul_zero, sub_self]
    let zU : W1p mu U 2 := W1p.restrictL hU (Φ v : W1p mu B 2)
    have hzU_mem : zU ∈ w1p0Submodule mu U 2 := by
      refine W1p.mem_w1p0Submodule_of_isCompact (by norm_num) hF_cpt hF_sub ?_
      filter_upwards [W1p.value_restrictL_ae hU (Φ v : W1p mu B 2),
        ae_restrict_of_ae_restrict_of_subset hU hΦv_zero] with x hx1 hx2 hxF
      rw [hx1]
      exact hx2 hxF
    refine ⟨⟨zU, hzU_mem⟩, Subtype.ext (W1p.ext_value (Lp.ext ?_))⟩
    have h1 := W1p0.value_extendByZeroL hU ⟨zU, hzU_mem⟩
    have h2 := coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet hU
      (W1p.value zU)
    have h3 := (ae_restrict_iff' U.isOpen.measurableSet).mp (W1p.value_restrictL_ae hU
      (Φ v : W1p mu B 2))
    filter_upwards [h1 ▸ h2, ae_restrict_of_ae (s := (B : Set _)) h3, hΦv_zero]
      with x hx1 hx2 hx0
    rw [hx1]
    by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ ι))
    · rw [indicator_of_mem hxU, hx2 hxU]
    · rw [indicator_of_notMem hxU]
      exact (hx0 fun hxF ↦ hxU (hF_sub hxF)).symm
  have hΦu_eq : Φ u =
      ⟨w1pTrunc ht0 (u : W1p mu B 2), w1pTrunc_mem_w1p0Submodule ht0 u.property⟩ - t • u := by
    apply Subtype.ext
    change w1pTrunc ht0 (w1pTrunc zero_le_one (u : W1p mu B 2)) -
        t • w1pTrunc zero_le_one (u : W1p mu B 2) =
      w1pTrunc ht0 (u : W1p mu B 2) - t • (u : W1p mu B 2)
    rw [w1pTrunc_eq_self_of_ae_le zero_le_one hu1]
  rwa [hΦu_eq] at hmem

variable [Nonempty ι]

/-- **Level-set truncation energy identity** for the `a`-capacitary potential `w`: for every
`t ∈ [0, 1]`, `a(min(w, t), min(w, t)) = t * a(w, w)`. -/
theorem capPotential_energy_w1pTrunc_eq
    {B : Opens (EuclideanSpace ℝ ι)} (hB : mu B ≠ ∞)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ (B : Set _))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict B))
    (hsym : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    energyFormH1 a 0 0 (w1pTrunc ht0 (capPotential hB hK hKB hell ha hsym : W1p mu B 2))
        (w1pTrunc ht0 (capPotential hB hK hKB hell ha hsym : W1p mu B 2)) =
      t * energyFormH1 a 0 0 (capPotential hB hK hKB hell ha hsym : W1p mu B 2)
        (capPotential hB hK hKB hell ha hsym : W1p mu B 2) := by
  set w := capPotential hB hK hKB hell ha hsym
  have hcoeff := memLp_energyIntegrand_of_elliptic hell ha
  let U : Opens (EuclideanSpace ℝ ι) := ⟨(B : Set _) \ K, B.isOpen.sdiff hK.isClosed⟩
  have hU : U ≤ B := sdiff_subset
  obtain ⟨z, hz⟩ := w1pTrunc_sub_smul_mem_range_extendByZeroL hK
    (capPotential_mem hB hK hKB hell ha hsym)
    (capPotential_le_one_ae hB hK hKB hell ha hsym) ht0 ht1
  have hharm : energyFormH1 a 0 0 (w : W1p mu B 2)
      (w1pTrunc ht0 (w : W1p mu B 2) - t • (w : W1p mu B 2)) = 0 := by
    have hcoe : (W1p0.extendByZeroL hU z : W1p mu B 2) =
        w1pTrunc ht0 (w : W1p mu B 2) - t • (w : W1p mu B 2) := congrArg Subtype.val hz
    rw [← hcoe, ← energyFormH1_restrictL a 0 0 hU (w : W1p mu B 2) z]
    exact capPotential_isHarmonic_sdiff hB hK hKB hell ha hsym z
  rw [energyFormH1_sub_right hcoeff, energyFormH1_smul_right] at hharm
  have hcross : energyFormH1 a 0 0 (w : W1p mu B 2) (w1pTrunc ht0 (w : W1p mu B 2)) =
      t * energyFormH1 a 0 0 (w : W1p mu B 2) (w : W1p mu B 2) := sub_eq_zero.mp hharm
  rw [← hcross, energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [gradient_w1pTrunc_ae ht0 (w : W1p mu B 2)] with x hx
  by_cases hlt : W1p.value (w : W1p mu B 2) x < t
  · rw [hx, ite_eq_left hlt]
  · rw [hx, ite_eq_right hlt]; simp

end LevelSetIdentity

/-! ### 2. Weak-$L^{n/(n-2)}$ Tail, Layer-Cake $L^1$, and Local $L^\infty$ Upper Bounds -/

/-- Helper computing the critical Sobolev exponent identity `1/p⋆ + 1/n = 1/2` for `n ≥ 3`. -/
private lemma critical_sobolev_exp {ι : Type*} [Fintype ι] (hcard : 3 ≤ Fintype.card ι) :
    let n : ℕ := Fintype.card ι
    let pstar : ℝ≥0∞ := ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2))
    pstar ≠ ∞ ∧
      pstar⁻¹ + (finrank ℝ (EuclideanSpace ℝ ι) : ℝ≥0∞)⁻¹ =
        (2 : ℝ≥0∞)⁻¹ := by
  intro n pstar
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hcard
  have hn0 : (0 : ℝ) < n := by linarith
  have hnm2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hp_pos : 0 < 2 * (n : ℝ) / ((n : ℝ) - 2) := by positivity
  refine ⟨ENNReal.ofReal_ne_top, ?_⟩
  rw [finrank_euclideanSpace, ← ENNReal.ofReal_inv_of_pos hp_pos,
    ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_inv_of_pos hn0,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_inv_of_pos two_pos]
  congr 1
  field_simp [hn0.ne', hnm2.ne']
  ring

section UpperBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

/-- **Weak-$L^{n/(n-2)}$ level-set estimate** for the `a`-capacitary potential (`n ≥ 3`):
for every `t > 0`, `μ({x ∈ B | w(x) ≥ t}) ≤ C₁ · (a(w, w) / t)^{n/(n-2)}`. -/
theorem capPotential_meas_level_le [Nonempty ι] (hcard : 3 ≤ Fintype.card ι)
    {B : Opens (EuclideanSpace ℝ ι)} (hB : mu B ≠ ∞)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ (B : Set _))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict B))
    (hsym : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    {t : ℝ} (ht : 0 < t) :
    let n : ℕ := Fintype.card ι
    let w := capPotential hB hK hKB hell ha hsym
    let E := energyFormH1 a 0 0 (w : W1p mu B 2) (w : W1p mu B 2)
    let C₁ : ℝ := ((SNormLESNormFDerivOfEqConst ℝ mu 2 : ℝ) / Real.sqrt lam) ^
      (2 * (n : ℝ) / ((n : ℝ) - 2))
    mu.restrict (B : Set (EuclideanSpace ℝ ι)) {x | t ≤ W1p.value (w : W1p mu B 2) x} ≤
      ENNReal.ofReal (C₁ * (E / t) ^ ((n : ℝ) / ((n : ℝ) - 2))) := by
  intro n w E C₁
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hcard
  have hnm2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hE_nn : 0 ≤ E :=
    (mul_nonneg hell.pos.le (sq_nonneg _)).trans
      (hell.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (b := 0) (c := 0) (gamma := 0)
        ha aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
        (w : W1p mu B 2))
  by_cases ht1 : 1 < t
  · have hnull : mu.restrict (B : Set _) {x | t ≤ W1p.value (w : W1p mu B 2) x} = 0 :=
      measure_mono_null (fun x (hx : t ≤ _) ↦ not_le_of_gt (ht1.trans_le hx))
        (ae_iff.mp (capPotential_le_one_ae hB hK hKB hell ha hsym))
    rw [hnull]; exact zero_le
  push Not at ht1
  set pstar_r : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 2)
  have hpstar_pos : 0 < pstar_r := by positivity
  set pstar : ℝ≥0∞ := ENNReal.ofReal pstar_r
  obtain ⟨hpstar_ne_top, hexp⟩ := critical_sobolev_exp hcard
  let wt : W1p mu B 2 := w1pTrunc ht.le (w : W1p mu B 2)
  have hsob := W1p.eLpNorm_value_le_mul_enorm_gradient (mu := mu) (Omega := B) (p := 2)
    (pstar := pstar) hpstar_ne_top hexp (w1pTrunc_mem_w1p0Submodule ht.le w.property)
  have hgrad_wt : ‖W1p.gradient wt‖ ^ 2 ≤ t * E / lam := by
    have h1 := hell.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (b := 0) (c := 0)
      (gamma := 0) ha aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)
      (fun _ _ ↦ le_rfl) wt
    have h2 := capPotential_energy_w1pTrunc_eq hB hK hKB hell ha hsym ht.le ht1
    rw [le_div_iff₀ hell.pos]; linarith
  have hgrad_norm : ‖W1p.gradient wt‖ ≤ Real.sqrt (t * E) / Real.sqrt lam := by
    have h := Real.sqrt_le_sqrt hgrad_wt
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (mul_nonneg ht.le hE_nn)] at h
  have hmeas_le : mu.restrict (B : Set _) {x | t ≤ W1p.value (w : W1p mu B 2) x} ≤
      mu.restrict (B : Set _) {x | ENNReal.ofReal t ≤ ‖W1p.value wt x‖ₑ} := by
    refine measure_mono_ae ?_
    filter_upwards [value_w1pTrunc_ae ht.le (w : W1p mu B 2)] with x htr hx
    rw [htr, min_eq_right hx, Real.eNorm_eq_ofReal ht.le]
  have hmark := meas_ge_le_mul_pow_eLpNorm_eNorm (mu.restrict (B : Set _))
    (ENNReal.ofReal_pos.mpr hpstar_pos).ne' hpstar_ne_top
    (f := (W1p.value wt : EuclideanSpace ℝ ι → ℝ))
    (ENNReal.ofReal_pos.mpr ht).ne' (fun h ↦ absurd h ENNReal.ofReal_ne_top)
  rw [ENNReal.toReal_ofReal hpstar_pos.le] at hmark
  have hCS_nn : (0 : ℝ) ≤ (SNormLESNormFDerivOfEqConst ℝ mu 2 : ℝ) := NNReal.coe_nonneg _
  have hsob_bd : eLpNorm (W1p.value wt : EuclideanSpace ℝ ι → ℝ) pstar (mu.restrict B) ≤
      ENNReal.ofReal ((SNormLESNormFDerivOfEqConst ℝ mu 2 : ℝ) *
        (Real.sqrt (t * E) / Real.sqrt lam)) := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2] at hsob
    refine hsob.trans ?_
    rw [ENNReal.ofReal_mul hCS_nn, ENNReal.ofReal_coe_nnreal]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hgrad_norm
  have hpow : mu.restrict (B : Set _) {x | t ≤ W1p.value (w : W1p mu B 2) x} ≤
      ENNReal.ofReal (((SNormLESNormFDerivOfEqConst ℝ mu 2 : ℝ) *
        (Real.sqrt (t * E) / Real.sqrt lam) / t) ^ pstar_r) := by
    refine hmeas_le.trans (hmark.trans ?_)
    calc (ENNReal.ofReal t)⁻¹ ^ pstar_r *
            eLpNorm (W1p.value wt : EuclideanSpace ℝ ι → ℝ) pstar (mu.restrict B) ^ pstar_r
        ≤ (ENNReal.ofReal t)⁻¹ ^ pstar_r *
            ENNReal.ofReal ((SNormLESNormFDerivOfEqConst ℝ mu 2 : ℝ) *
              (Real.sqrt (t * E) / Real.sqrt lam)) ^ pstar_r := by
          gcongr
      _ = ((ENNReal.ofReal t)⁻¹ *
            ENNReal.ofReal ((SNormLESNormFDerivOfEqConst ℝ mu 2 : ℝ) *
              (Real.sqrt (t * E) / Real.sqrt lam))) ^ pstar_r :=
          (ENNReal.mul_rpow_of_nonneg _ _ hpstar_pos.le).symm
      _ = ENNReal.ofReal (((SNormLESNormFDerivOfEqConst ℝ mu 2 : ℝ) *
            (Real.sqrt (t * E) / Real.sqrt lam) / t) ^ pstar_r) := by
          rw [← ENNReal.ofReal_inv_of_pos ht, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hpstar_pos.le,
            mul_comm, ← div_eq_mul_inv]
  refine hpow.trans_eq (congrArg ENNReal.ofReal ?_)
  have hlam_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hell.pos
  have hrew : (SNormLESNormFDerivOfEqConst ℝ mu 2 : ℝ) *
      (Real.sqrt (t * E) / Real.sqrt lam) / t =
      ((SNormLESNormFDerivOfEqConst ℝ mu 2 : ℝ) / Real.sqrt lam) * Real.sqrt (E / t) := by
    rw [Real.sqrt_mul ht.le, Real.sqrt_div hE_nn]
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
    field_simp [hlam_pos.ne', hst, ht.ne']
    linear_combination (SNormLESNormFDerivOfEqConst ℝ mu 2 : ℝ) * Real.sqrt E * hsq
  rw [hrew, Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow (E / t),
    ← Real.rpow_mul (div_nonneg hE_nn ht.le)]
  congr 1
  dsimp only [pstar_r]
  congr 1
  ring

/-- **Layer-cake $L^1$ ball integral bound** for the `a`-capacitary potential (`n ≥ 3`):
for any ball `B_s(x₀) ⊆ B` (`s > 0`),
`∫_{B_s(x₀)} w ∂μ ≤ C_L1 · a(w, w) · s²`. -/
theorem capPotential_setIntegral_ball_le [Nonempty ι] (hcard : 3 ≤ Fintype.card ι)
    {B : Opens (EuclideanSpace ℝ ι)} (hB : mu B ≠ ∞)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ (B : Set _))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict B))
    (hsym : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    {x₀ : EuclideanSpace ℝ ι} {s : ℝ} (hs : 0 < s) (hball : ball x₀ s ⊆ (B : Set _)) :
    let n : ℕ := Fintype.card ι
    let w := capPotential hB hK hKB hell ha hsym
    let E := energyFormH1 a 0 0 (w : W1p mu B 2) (w : W1p mu B 2)
    let C₁ : ℝ := ((SNormLESNormFDerivOfEqConst ℝ mu 2 : ℝ) / Real.sqrt lam) ^
      (2 * (n : ℝ) / ((n : ℝ) - 2))
    ∫ x in ball x₀ s, W1p.value (w : W1p mu B 2) x ∂mu ≤
      (mu.real (ball (0 : EuclideanSpace ℝ ι) 1) + C₁ * ((n : ℝ) - 2) / 2) * E * s ^ 2 := by
  intro n w E C₁
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hcard
  have hnm2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hCS_nn : (0 : ℝ) ≤ (SNormLESNormFDerivOfEqConst ℝ mu 2 : ℝ) := NNReal.coe_nonneg _
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hw_nn : ∀ᵐ x ∂mu.restrict (ball x₀ s), 0 ≤ W1p.value (w : W1p mu B 2) x :=
    ae_restrict_of_ae_restrict_of_subset hball (capPotential_nonneg_ae hB hK hKB hell ha hsym)
  have _ : IsFiniteMeasure (mu.restrict (ball x₀ s)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hw_int :
      IntegrableOn (W1p.value (w : W1p mu B 2) : EuclideanSpace ℝ ι → ℝ) (ball x₀ s) mu :=
    ((Lp.memLp (W1p.value (w : W1p mu B 2))).mono_measure
      (Measure.restrict_mono hball le_rfl)).integrable one_le_two
  have hE_nn : 0 ≤ E :=
    (mul_nonneg hell.pos.le (sq_nonneg _)).trans
      (hell.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (b := 0) (c := 0) (gamma := 0)
        ha aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
        (w : W1p mu B 2))
  rcases hE_nn.eq_or_lt with hE0 | hE_pos
  · obtain ⟨c₀, hc₀, hcoerc⟩ := exists_poincare_coercive_constant (mu := mu) hB hell.pos
    have hw0 := value_eq_zero_of_energyFormH1_self_nonpos hc₀
      (fun v ↦ hcoerc (gamma := 0) hell ha aestronglyMeasurable_const
        (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) v) (show E ≤ 0 from hE0.symm.le)
    have h0 : ∫ x in ball x₀ s, W1p.value (w : W1p mu B 2) x ∂mu = 0 :=
      integral_eq_zero_of_ae (ae_restrict_of_ae_restrict_of_subset hball hw0)
    rw [h0, ← hE0]; simp
  set v₀ : ℝ := mu.real (ball (0 : EuclideanSpace ℝ ι) 1)
  have hv₀_nn : 0 ≤ v₀ := ENNReal.toReal_nonneg
  set τ : ℝ := E / s ^ (n - 2)
  have hτ_pos : 0 < τ := div_pos hE_pos (pow_pos hs _)
  have hlint : ∫⁻ x in ball x₀ s, ENNReal.ofReal (W1p.value (w : W1p mu B 2) x) ∂mu ≤
      ENNReal.ofReal ((v₀ + C₁ * ((n : ℝ) - 2) / 2) * E * s ^ 2) := by
    rw [lintegral_eq_lintegral_meas_le (mu.restrict (ball x₀ s)) hw_nn
      hw_int.aestronglyMeasurable.aemeasurable]
    have hsplit : Ioi (0 : ℝ) = Ioc 0 τ ∪ Ioi τ := (Ioc_union_Ioi_eq_Ioi hτ_pos.le).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) τ) (Ioi τ) := Ioc_disjoint_Ioi_same
    rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
    have hpart1 : ∫⁻ t in Ioc 0 τ,
        mu.restrict (ball x₀ s) {a | t ≤ W1p.value (w : W1p mu B 2) a} ≤
        ENNReal.ofReal (v₀ * E * s ^ 2) := by
      have hmeas_ball : mu (ball x₀ s) = ENNReal.ofReal (v₀ * s ^ n) := by
        rw [Measure.addHaar_ball_of_pos mu x₀ hs, finrank_euclideanSpace,
          ← ofReal_measureReal measure_ball_lt_top.ne,
          ← ENNReal.ofReal_mul (pow_nonneg hs.le _), mul_comm]
      calc ∫⁻ t in Ioc 0 τ,
              mu.restrict (ball x₀ s) {a | t ≤ W1p.value (w : W1p mu B 2) a}
          ≤ ∫⁻ _ in Ioc 0 τ, mu (ball x₀ s) := by
            refine lintegral_mono fun t ↦ ?_
            rw [Measure.restrict_apply']
            · exact measure_mono inter_subset_right
            · exact measurableSet_ball
        _ = mu (ball x₀ s) * volume (Ioc 0 τ) := by rw [setLIntegral_const]
        _ = ENNReal.ofReal (v₀ * s ^ n) * ENNReal.ofReal τ := by
            rw [hmeas_ball, Real.volume_Ioc, sub_zero]
        _ = ENNReal.ofReal (v₀ * s ^ n * τ) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ = ENNReal.ofReal (v₀ * E * s ^ 2) := by
            congr 1
            have hpow : s ^ n = s ^ (n - 2) * s ^ 2 := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            rw [hpow]
            dsimp only [τ]
            field_simp [(pow_pos hs (n - 2)).ne']
    have hpart2 : ∫⁻ t in Ioi τ,
        mu.restrict (ball x₀ s) {a | t ≤ W1p.value (w : W1p mu B 2) a} ≤
        ENNReal.ofReal (C₁ * ((n : ℝ) - 2) / 2 * E * s ^ 2) := by
      set q : ℝ := (n : ℝ) / ((n : ℝ) - 2)
      have hq_gt : 1 < q := by dsimp only [q]; rw [one_lt_div hnm2]; linarith
      have hq_neg : -q < -1 := by linarith
      have hmono : ∫⁻ t in Ioi τ,
          mu.restrict (ball x₀ s) {a | t ≤ W1p.value (w : W1p mu B 2) a} ≤
          ∫⁻ t in Ioi τ, ENNReal.ofReal (C₁ * E ^ q * t ^ (-q)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := hτ_pos.trans ht
        have h1 : mu.restrict (ball x₀ s) {a | t ≤ W1p.value (w : W1p mu B 2) a} ≤
            mu.restrict (B : Set _) {a | t ≤ W1p.value (w : W1p mu B 2) a} :=
          Measure.restrict_mono hball le_rfl _
        refine h1.trans
          ((capPotential_meas_level_le hcard hB hK hKB hell ha hsym ht_pos).trans_eq ?_)
        congr 1
        dsimp only [C₁, q, n]
        rw [Real.div_rpow hE_nn ht_pos.le, Real.rpow_neg ht_pos.le, div_eq_mul_inv]
        ring
      refine hmono.trans ?_
      have hint_rpow : IntegrableOn (fun t : ℝ ↦ t ^ (-q)) (Ioi τ) volume :=
        (integrableOn_Ioi_rpow_iff hτ_pos).mpr hq_neg
      have hint_mul : IntegrableOn (fun t : ℝ ↦ C₁ * E ^ q * t ^ (-q)) (Ioi τ) volume :=
        hint_rpow.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_mul
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg (mul_nonneg hC₁_nn (Real.rpow_nonneg hE_nn _))
            (Real.rpow_nonneg (hτ_pos.trans ht).le _)),
        integral_const_mul, integral_Ioi_rpow_of_lt hq_neg hτ_pos]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have hq1 : -q + 1 = -(2 / ((n : ℝ) - 2)) := by
        dsimp only [q]; field_simp [hnm2.ne']; ring
      rw [hq1, Real.rpow_neg hτ_pos.le]
      have hτ_rpow : (τ ^ (2 / ((n : ℝ) - 2)))⁻¹ =
          E ^ (-(2 / ((n : ℝ) - 2))) * s ^ 2 := by
        dsimp only [τ]
        rw [Real.div_rpow hE_nn (pow_nonneg hs.le _), inv_div, ← Real.rpow_natCast s (n - 2),
          ← Real.rpow_mul hs.le, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat,
          mul_div_cancel₀ _ hnm2.ne', Real.rpow_two, div_eq_mul_inv, ← Real.rpow_neg hE_nn,
          mul_comm]
      have hq_exp : q + -(2 / ((n : ℝ) - 2)) = 1 := by
        dsimp only [q]; field_simp [hnm2.ne']; ring
      have hE_mul : E ^ q * E ^ (-(2 / ((n : ℝ) - 2))) = E := by
        rw [← Real.rpow_add hE_pos, hq_exp, Real.rpow_one]
      rw [div_neg, neg_div, neg_neg, div_div_eq_mul_div,
        show C₁ * E ^ q * ((τ ^ (2 / ((n : ℝ) - 2)))⁻¹ * ((n : ℝ) - 2) / 2) =
          C₁ * ((n : ℝ) - 2) / 2 * (E ^ q * (τ ^ (2 / ((n : ℝ) - 2)))⁻¹) by ring,
        hτ_rpow]
      linear_combination C₁ * ((n : ℝ) - 2) / 2 * s ^ 2 * hE_mul
    calc _ ≤ ENNReal.ofReal (v₀ * E * s ^ 2) +
            ENNReal.ofReal (C₁ * ((n : ℝ) - 2) / 2 * E * s ^ 2) :=
            add_le_add hpart1 hpart2
      _ = ENNReal.ofReal ((v₀ + C₁ * ((n : ℝ) - 2) / 2) * E * s ^ 2) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hw_int hw_nn] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint

/-- **$L^\infty$ local upper bound** for the `a`-capacitary potential in dimension `n ≥ 3`:
there is `C_up > 0` depending only on `ι, mu, lam, Lam` such that when `ball x₀ (2 * r) ⊆ B`
is disjoint from compact `K ⊆ B`, `w ≤ C_up · cap₂(K, B) / r^{n-2}` a.e. on `ball x₀ r`. -/
theorem exists_capPotential_ae_le_mul_cap_div [Nonempty ι] (hcard : 3 ≤ Fintype.card ι)
    (lam Lam : ℝ) (hlam : 0 < lam) :
    ∃ C_up : ℝ, 0 < C_up ∧
      ∀ {B : Opens (EuclideanSpace ℝ ι)} (hB : mu B ≠ ∞)
        {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKB : K ⊆ (B : Set _))
        {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        (hell : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a lam Lam)
        (ha : AEStronglyMeasurable a (mu.restrict B))
        (hsym : ∀ x ∈ (B : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
        {x₀ : EuclideanSpace ℝ ι} {r : ℝ},
        0 < r → ball x₀ (2 * r) ⊆ (B : Set _) → Disjoint K (ball x₀ (2 * r)) →
        ∀ᵐ x ∂mu.restrict (ball x₀ r),
          W1p.value (capPotential hB hK hKB hell ha hsym : W1p mu B 2) x ≤
            C_up * (dirichletCapacity mu K B).toReal / r ^ (Fintype.card ι - 2) := by
  obtain ⟨D, hD, hloc⟩ :=
    exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow_of_local_subsolution
      (mu := mu) (lam := lam) (Lam := Lam) one_pos one_le_two
  set n : ℕ := Fintype.card ι
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hcard
  have hnm2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  set C₁ : ℝ := ((SNormLESNormFDerivOfEqConst ℝ mu 2 : ℝ) / Real.sqrt lam) ^
    (2 * (n : ℝ) / ((n : ℝ) - 2))
  have hCS_nn : (0 : ℝ) ≤ (SNormLESNormFDerivOfEqConst ℝ mu 2 : ℝ) := NNReal.coe_nonneg _
  set v₀ : ℝ := mu.real (ball (0 : EuclideanSpace ℝ ι) 1)
  have hv₀_pos : 0 < v₀ :=
    ENNReal.toReal_pos (measure_ball_pos mu 0 one_pos).ne' measure_ball_lt_top.ne
  set M_L1 : ℝ := v₀ + C₁ * ((n : ℝ) - 2) / 2
  have hM_pos : 0 < M_L1 := by positivity
  set C_up : ℝ := D * 2 ^ (2 - (n : ℝ)) * M_L1 * max Lam lam
  refine ⟨C_up, by positivity, ?_⟩
  intro B hB K hK hKB a hell ha hsym x₀ r hr hball hdisj
  set w := capPotential hB hK hKB hell ha hsym
  have hsub_sdiff : ball x₀ (2 * r) ⊆ (B : Set _) \ K := fun x hx ↦
    ⟨hball hx, fun hxK ↦ hdisj.notMem_of_mem_left hxK hx⟩
  let U_ball : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ (2 * r), isOpen_ball⟩
  let U_sdiff : Opens (EuclideanSpace ℝ ι) := ⟨(B : Set _) \ K, B.isOpen.sdiff hK.isClosed⟩
  have hsub_op : U_ball ≤ U_sdiff := hsub_sdiff
  have hsub_sol : ∀ v : W1p0 mu U_ball 2,
      (∀ᵐ x ∂mu.restrict U_ball, 0 ≤ W1p.value (v : W1p mu U_ball 2) x) →
        energyFormH1 a 0 0 (W1p.restrictL hball (w : W1p mu B 2)) (v : W1p mu U_ball 2) ≤ 0 := by
    intro v _
    have hres : W1p.restrictL hball (w : W1p mu B 2) =
        W1p.restrictL hsub_op (W1p.restrictL (sdiff_subset : U_sdiff ≤ B) (w : W1p mu B 2)) :=
      (W1p.restrictL_restrictL (sdiff_subset : U_sdiff ≤ B) hsub_op _).symm
    rw [hres, energyFormH1_restrictL]
    exact (capPotential_isHarmonic_sdiff hB hK hKB hell ha hsym
      (W1p0.extendByZeroL hsub_op v)).le
  have hbdd := hloc (u := (w : W1p mu B 2)) (k := 0) (x₀ := x₀) (R := 2 * r) hball
    (hell.mono_set hball) (ha.mono_measure (Measure.restrict_mono hball le_rfl)) hsub_sol
  rw [mul_div_cancel_left₀ r two_ne_zero] at hbdd
  have hmax : ∫ x in ball x₀ (2 * r),
      max (W1p.value (w : W1p mu B 2) x - 0) 0 ^ (1 : ℝ) ∂mu =
      ∫ x in ball x₀ (2 * r), W1p.value (w : W1p mu B 2) x ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hball
      (capPotential_nonneg_ae hB hK hKB hell ha hsym)] with x hx
    rw [sub_zero, Real.rpow_one]
    exact max_eq_left hx
  have hL1 := capPotential_setIntegral_ball_le hcard hB hK hKB hell ha hsym (by positivity) hball
  have hE_nn : 0 ≤ energyFormH1 a 0 0 (w : W1p mu B 2) (w : W1p mu B 2) :=
    (mul_nonneg hell.pos.le (sq_nonneg _)).trans
      (hell.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (b := 0) (c := 0) (gamma := 0)
        ha aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
        (w : W1p mu B 2))
  have hE_le : energyFormH1 a 0 0 (w : W1p mu B 2) (w : W1p mu B 2) ≤
      max Lam lam * (dirichletCapacity mu K B).toReal :=
    (capPotential_energy_comparable_dirichletCapacity hB hK hKB hell ha hsym).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left Lam lam) ENNReal.toReal_nonneg)
  filter_upwards [hbdd] with x hx
  rw [zero_add, hmax, div_one, inv_one, Real.rpow_one] at hx
  refine hx.trans ?_
  calc D * (2 * r) ^ (-(n : ℝ)) * ∫ y in ball x₀ (2 * r), W1p.value (w : W1p mu B 2) y ∂mu
      ≤ D * (2 * r) ^ (-(n : ℝ)) *
          (M_L1 * (max Lam lam * (dirichletCapacity mu K B).toReal) * (2 * r) ^ 2) := by
        gcongr
        exact hL1.trans (by gcongr)
    _ = C_up * (dirichletCapacity mu K B).toReal / r ^ (n - 2) := by
        have h2r : (2 * r) ^ (-(n : ℝ)) * (2 * r) ^ (2 : ℕ) =
            2 ^ (2 - (n : ℝ)) / r ^ (n - 2) := by
          rw [← Real.rpow_natCast (2 * r) 2, ← Real.rpow_add (by positivity),
            Real.mul_rpow two_pos.le hr.le,
            show -(n : ℝ) + (2 : ℕ) = 2 - (n : ℝ) by push_cast; ring,
            show (2 : ℝ) - (n : ℝ) = -((n - 2 : ℕ) : ℝ) by
              rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring,
            Real.rpow_neg hr.le, Real.rpow_natCast, div_eq_mul_inv]
        dsimp only [C_up]
        calc D * (2 * r) ^ (-(n : ℝ)) *
              (M_L1 * (max Lam lam * (dirichletCapacity mu K B).toReal) * (2 * r) ^ 2)
            = D * M_L1 * max Lam lam * (dirichletCapacity mu K B).toReal *
                ((2 * r) ^ (-(n : ℝ)) * (2 * r) ^ 2) := by ring
          _ = D * M_L1 * max Lam lam * (dirichletCapacity mu K B).toReal *
                (2 ^ (2 - (n : ℝ)) / r ^ (n - 2)) := by rw [h2r]
          _ = D * 2 ^ (2 - (n : ℝ)) * M_L1 * max Lam lam *
                (dirichletCapacity mu K B).toReal / r ^ (n - 2) := by ring

end UpperBounds

/-! ### 4. Constant-Shift Energy Identities and Concentric Ball Capacity Scaling -/

section ScalingAndConstantShift

/-- The value component of `W1p.const c` equals `c` almost everywhere on `B`. -/
theorem w1p_value_const_ae
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {B : Opens E} [IsFiniteMeasure (mu.restrict (B : Set E))] (c : ℝ) :
    ∀ᵐ x ∂mu.restrict (B : Set E), W1p.value (W1p.const c : W1p mu B 2) x = c :=
  W1p.value_const_ae c

/-- Zero-extending a nonnegative `W_0^{1,2}(U)` function to a larger open set `B ≥ U` preserves
almost-everywhere nonnegativity. -/
theorem w1p0_extendByZeroL_nonneg_ae
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {U B : Opens E} (hUB : U ≤ B) (v : W1p0 mu U 2)
    (hv : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) :
    ∀ᵐ x ∂mu.restrict B, 0 ≤ W1p.value (W1p0.extendByZeroL hUB v : W1p mu B 2) x :=
  W1p0.ae_nonneg_value_extendByZeroL hUB hv

/-- Restricting the global zero-extension of `H0 ∈ W_0^{1,2}(Omega)` to an open set `B` gives
`Omega.indicator (W1p.value H0)` almost everywhere on `B`. -/
theorem w1p_value_restrictL_extendByZeroL_ae
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    (Omega B : Opens E) (H0 : W1p0 mu Omega 2) :
    ∀ᵐ x ∂mu.restrict B,
      W1p.value (W1p.restrictL (le_top : B ≤ ⊤)
        (W1p0.extendByZeroL (le_top : Omega ≤ ⊤) H0 : W1p mu ⊤ 2)) x =
        (Omega : Set E).indicator (W1p.value (H0 : W1p mu Omega 2)) x :=
  W1p0.value_restrictL_extendByZeroL_ae (le_top : Omega ≤ ⊤) (le_top : B ≤ ⊤) H0

/-- Subtracting a constant from the left argument leaves `energyFormH1 a 0 0` unchanged. -/
theorem energyFormH1_sub_const_left
    {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {B : Opens (EuclideanSpace ℝ ι)} [IsFiniteMeasure (mu.restrict (B : Set _))]
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (u v : W1p mu B 2) (c : ℝ) :
    energyFormH1 a 0 0 (u - W1p.const c) v = energyFormH1 a 0 0 u v := by
  have hgrad : W1p.gradient (u - W1p.const c) = W1p.gradient u := by
    rw [map_sub, W1p.gradient_const, sub_zero]
  rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral, hgrad]

/-- Evaluating `energyFormH1 a 0 0` on `W1p.const c - t • u` on the left scales by `-t`. -/
theorem energyFormH1_const_sub_smul_left
    {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {B : Opens (EuclideanSpace ℝ ι)} [IsFiniteMeasure (mu.restrict (B : Set _))]
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (c t : ℝ) (u v : W1p mu B 2) :
    energyFormH1 a 0 0 (W1p.const c - t • u) v = -t * energyFormH1 a 0 0 u v := by
  have hgrad : W1p.gradient (W1p.const c - t • u) = (-t) • W1p.gradient u := by
    rw [map_sub, map_smul, W1p.gradient_const, zero_sub, neg_smul]
  rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral,
    hgrad, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul (-t) (W1p.gradient u)] with x hx
  rw [hx, Pi.smul_apply, map_smul, smul_eq_mul]

private lemma dirichletCapacity_closedBall_rescale_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure]
    (x₁ x₂ : E) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    dirichletCapacity mu (closedBall x₂ r₂) ⟨ball x₂ (2 * r₂), isOpen_ball⟩ ≤
      ENNReal.ofReal ((r₂ / r₁) ^ ((finrank ℝ E : ℝ) - 2)) *
        dirichletCapacity mu (closedBall x₁ r₁) ⟨ball x₁ (2 * r₁), isOpen_ball⟩ := by
  set c : ℝ := (r₂ / r₁) ^ ((finrank ℝ E : ℝ) - 2)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hr₂ hr₁) _
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hcT : ENNReal.ofReal c ≠ ∞ := ENNReal.ofReal_ne_top
  suffices h : dirichletCapacity mu (closedBall x₂ r₂) ⟨ball x₂ (2 * r₂), isOpen_ball⟩ /
      ENNReal.ofReal c ≤
      dirichletCapacity mu (closedBall x₁ r₁) ⟨ball x₁ (2 * r₁), isOpen_ball⟩ by
    calc dirichletCapacity mu (closedBall x₂ r₂) ⟨ball x₂ (2 * r₂), isOpen_ball⟩
        = ENNReal.ofReal c *
            (dirichletCapacity mu (closedBall x₂ r₂) ⟨ball x₂ (2 * r₂), isOpen_ball⟩ /
              ENNReal.ofReal c) := (ENNReal.mul_div_cancel hc0 hcT).symm
      _ ≤ ENNReal.ofReal c *
            dirichletCapacity mu (closedBall x₁ r₁) ⟨ball x₁ (2 * r₁), isOpen_ball⟩ := by gcongr
  conv_rhs => rw [dirichletCapacity_def]
  refine le_sInf ?_
  rintro _ ⟨φ, hφ, rfl⟩
  rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hcT), mul_comm _ (ENNReal.ofReal c)]
  set s : ℝ := r₁ / r₂
  have hs_pos : 0 < s := div_pos hr₁ hr₂
  let T : E ≃ₜ E := ((Homeomorph.subRight x₂).trans
    (Homeomorph.smul (Units.mk0 s hs_pos.ne'))).trans (Homeomorph.addLeft x₁)
  have hT_apply : ∀ y : E, T y = x₁ + s • (y - x₂) := fun _ ↦ rfl
  let g : E → ℝ := fun y ↦ (φ : E → ℝ) (x₁ + s • (y - x₂))
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    φ.contDiff.comp (contDiff_const.add (ContDiff.const_smul s (contDiff_id.sub contDiff_const)))
  have hg_cpt : HasCompactSupport g := φ.hasCompactSupport.comp_homeomorph T
  have hg_tsupp : tsupport g ⊆ ball x₂ (2 * r₂) := by
    have hsub : tsupport g = T ⁻¹' tsupport (φ : E → ℝ) :=
      tsupport_comp_eq_preimage (φ : E → ℝ) T
    rw [hsub]
    intro y hy
    have hmem : T y ∈ ball x₁ (2 * r₁) := φ.tsupport_subset hy
    rw [hT_apply, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs_pos.le] at hmem
    rw [mem_ball, dist_eq_norm]
    have h1 : r₁ / r₂ * ‖y - x₂‖ < 2 * r₁ := hmem
    rw [div_mul_eq_mul_div, div_lt_iff₀ hr₂] at h1
    nlinarith
  let ψ : 𝓓((⟨ball x₂ (2 * r₂), isOpen_ball⟩ : Opens E), ℝ) := ⟨g, hg_cd, hg_cpt, hg_tsupp⟩
  have hψ_ge : ∀ y ∈ closedBall x₂ r₂, 1 ≤ (ψ : E → ℝ) y := by
    intro y hy
    refine hφ (x₁ + s • (y - x₂)) ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs_pos.le]
    have hy' : ‖y - x₂‖ ≤ r₂ := by simpa [mem_closedBall, dist_eq_norm] using hy
    calc s * ‖y - x₂‖ ≤ s * r₂ := mul_le_mul_of_nonneg_left hy' hs_pos.le
      _ = r₁ := div_mul_cancel₀ r₁ hr₂.ne'
  refine (dirichletCapacity_le_of_testFunction ψ hψ_ge).trans ?_
  have hfderiv : ∀ y : E,
      ‖fderiv ℝ g y‖ = s * ‖fderiv ℝ (φ : E → ℝ) (x₁ + s • (y - x₂))‖ := by
    intro y
    have h1 : HasFDerivAt (fun z : E ↦ x₁ + s • (z - x₂))
        (s • ContinuousLinearMap.id ℝ E) y :=
      (((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x₂).const_smul s).const_add x₁
    have h2 : HasFDerivAt (φ : E → ℝ) (fderiv ℝ (φ : E → ℝ) (x₁ + s • (y - x₂)))
        (x₁ + s • (y - x₂)) :=
      ((φ.contDiff.of_le (by simp)).differentiable one_ne_zero _).hasFDerivAt
    have hcomp := h2.comp y h1
    change ‖fderiv ℝ ((φ : E → ℝ) ∘ fun z : E ↦ x₁ + s • (z - x₂)) y‖ = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
      norm_smul, Real.norm_of_nonneg hs_pos.le]
  have hφ_grad_cont : Continuous (fun z : E ↦ ‖fderiv ℝ (φ : E → ℝ) z‖ ^ 2) :=
    ((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).norm.pow 2
  have hφ_grad_cpt : HasCompactSupport (fun z : E ↦ ‖fderiv ℝ (φ : E → ℝ) z‖ ^ 2) :=
    (φ.hasCompactSupport.fderiv ℝ).norm.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  have hφ_int : Integrable (fun z : E ↦ ‖fderiv ℝ (φ : E → ℝ) z‖ ^ 2) mu :=
    hφ_grad_cont.integrable_of_hasCompactSupport hφ_grad_cpt
  have hg_int : Integrable (fun y : E ↦ s ^ 2 * ‖fderiv ℝ (φ : E → ℝ) (T y)‖ ^ 2) mu :=
    (continuous_const.mul (hφ_grad_cont.comp T.continuous)).integrable_of_hasCompactSupport
      ((hφ_grad_cpt.comp_homeomorph T).mul_left)
  have hscale : ∫ y, s ^ 2 * ‖fderiv ℝ (φ : E → ℝ) (T y)‖ ^ 2 ∂mu =
      c * ∫ z, ‖fderiv ℝ (φ : E → ℝ) z‖ ^ 2 ∂mu := by
    have h1 : (fun y : E ↦ ‖fderiv ℝ (φ : E → ℝ) (T y)‖ ^ 2) =
        fun y ↦ ‖fderiv ℝ (φ : E → ℝ) (x₁ + s • (y - x₂))‖ ^ 2 := rfl
    rw [integral_const_mul, h1,
      integral_sub_right_eq_self (fun y : E ↦ ‖fderiv ℝ (φ : E → ℝ) (x₁ + s • y)‖ ^ 2) x₂,
      Measure.integral_comp_smul mu (fun z : E ↦ ‖fderiv ℝ (φ : E → ℝ) (x₁ + z)‖ ^ 2) s,
      integral_add_left_eq_self (fun z : E ↦ ‖fderiv ℝ (φ : E → ℝ) z‖ ^ 2) x₁,
      smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos hs_pos _)), ← mul_assoc]
    congr 1
    dsimp only [c]
    have hs_eq : s = (r₂ / r₁)⁻¹ := by simp [s]
    rw [hs_eq, inv_pow, inv_pow, inv_inv, Real.rpow_sub (div_pos hr₂ hr₁),
      Real.rpow_natCast, Real.rpow_two]
    ring
  have hlhs : ∫⁻ y in ball x₂ (2 * r₂), ‖fderiv ℝ (ψ : E → ℝ) y‖ₑ ^ 2 ∂mu ≤
      ENNReal.ofReal (∫ y, s ^ 2 * ‖fderiv ℝ (φ : E → ℝ) (T y)‖ ^ 2 ∂mu) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall fun _ ↦ by positivity)]
    refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    refine lintegral_congr fun y ↦ ?_
    change ‖fderiv ℝ g y‖ₑ ^ 2 = _
    rw [← ofReal_norm, hfderiv y, ← ENNReal.ofReal_pow (by positivity), mul_pow]; rfl
  have hrhs : ∫⁻ z in ball x₁ (2 * r₁), ‖fderiv ℝ (φ : E → ℝ) z‖ₑ ^ 2 ∂mu =
      ENNReal.ofReal (∫ z, ‖fderiv ℝ (φ : E → ℝ) z‖ ^ 2 ∂mu) := by
    have hsupp : Function.support (fun z : E ↦ ‖fderiv ℝ (φ : E → ℝ) z‖ₑ ^ 2) ⊆
        ball x₁ (2 * r₁) := by
      intro z hz
      rw [Function.mem_support] at hz
      refine φ.tsupport_subset ?_
      by_contra hnot
      rw [fderiv_of_notMem_tsupport ℝ hnot] at hz
      simp at hz
    rw [setLIntegral_eq_of_support_subset hsupp,
      ofReal_integral_eq_lintegral_ofReal hφ_int (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun z ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine hlhs.trans_eq ?_
  change _ = ENNReal.ofReal c * ∫⁻ z in ball x₁ (2 * r₁), ‖fderiv ℝ (φ : E → ℝ) z‖ₑ ^ 2 ∂mu
  rw [hscale, ENNReal.ofReal_mul hc_pos.le, hrhs]

/-- Exact homogeneous rescaling of Dirichlet $2$-capacity for concentric balls:
`cap₂(closedBall x₀ r, ball x₀ (2 * r)) = r^{dim E - 2} * cap₂(closedBall 0 1, ball 0 2)`. -/
theorem lsw_cap_closedBall_eq_rpow_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] (x₀ : E) {r : ℝ} (hr : 0 < r) :
    dirichletCapacity mu (closedBall x₀ r) ⟨ball x₀ (2 * r), isOpen_ball⟩ =
      ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) - 2)) *
        dirichletCapacity mu (closedBall 0 1) ⟨ball 0 2, isOpen_ball⟩ := by
  refine le_antisymm ?_ ?_
  · simpa only [div_one, mul_one] using
      dirichletCapacity_closedBall_rescale_le mu 0 x₀ one_pos hr
  · have hback := dirichletCapacity_closedBall_rescale_le mu x₀ 0 hr one_pos
    have hrp_pos : 0 < r ^ ((finrank ℝ E : ℝ) - 2) := Real.rpow_pos_of_pos hr _
    have hinv : (1 / r) ^ ((finrank ℝ E : ℝ) - 2) = (r ^ ((finrank ℝ E : ℝ) - 2))⁻¹ := by
      rw [one_div, Real.inv_rpow hr.le]
    rw [mul_one, hinv] at hback
    calc ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) - 2)) *
          dirichletCapacity mu (closedBall 0 1) ⟨ball 0 2, isOpen_ball⟩
        ≤ ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) - 2)) *
            (ENNReal.ofReal ((r ^ ((finrank ℝ E : ℝ) - 2))⁻¹) *
              dirichletCapacity mu (closedBall x₀ r) ⟨ball x₀ (2 * r), isOpen_ball⟩) := by
          gcongr
      _ = dirichletCapacity mu (closedBall x₀ r) ⟨ball x₀ (2 * r), isOpen_ball⟩ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hrp_pos.le,
            mul_inv_cancel₀ hrp_pos.ne', ENNReal.ofReal_one, one_mul]

end ScalingAndConstantShift

end TauCeti.PDE

end
