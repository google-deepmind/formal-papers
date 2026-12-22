/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.WassersteinDRO.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Basic.Real.Basic

/-!
# General-Cost Optimal Transport Strong Duality and Power-Law Wasserstein Duality

Reusable finite-dimensional Lagrangian duality theory for worst-case expectation problems over
general-cost optimal transport ambiguity balls centered at `P₀ = finiteProbMeasure ξHat w`
(Blanchet and Murthy, *Quantifying distributional model risk via optimal transport models*,
Mathematics of Operations Research 44 (2019), Remark 1 and Section 2):

1. **General-cost dual objective and weak duality**: `Optimization.generalTransportDualObj`
   for any measurable nonnegative cost `c : Ξ × Ξ → ℝ`, with pointwise and inf–sup weak duality
   for all `0 ≤ ε` and arbitrary weight vectors `IsWeightVec w`.
2. **Strong duality for positive budgets (`0 < ε`)**: 2D open convex Hahn–Banach separation in
   `EuclideanSpace ℝ (Fin 2)` yields dual attainment `lam★ ≥ 0` and zero duality gap whenever
   `∀ x, c (x, x) = 0` (without triangle inequality), specialized to bounded measurable losses.
3. **Power-law `p`-Wasserstein strong duality (`0 < p < ∞`)**:
   `Optimization.wassersteinPowerDualObj` specializes `generalTransportDualObj` to
   `dist x y ^ p.toReal` and budget `ρ ^ p.toReal`, bridging to
   `ChanceConstrained.wassersteinAmbiguityBall p` for `0 < ρ` for bounded measurable losses and
   linear-growth losses on normed spaces when `1 ≤ p.toReal`.
4. **Worked examples on `ℝ` (`p = 2`)**: quadratic `W₂` dual attainment at `lam★ = 1 / 2`
   and a zero-radius (`ε = 0`) linear-loss non-attainment example with asymptotic limit `0`.

## Main declarations

- `Optimization.generalTransportDualObj`, `Optimization.generalTransportDualObj_def`,
  `Optimization.generalTransportDualObj_apply`.
- `Optimization.integral_le_generalTransportDualObj`,
  `Optimization.sSup_integral_le_sInf_generalTransportDualObj`.
- `Optimization.exists_isLeast_generalTransportDualObj_of_pos_of_bddAbove`,
  `Optimization.integrable_of_mem_transportAmbiguityBall_of_boundedOn`,
  `Optimization.bddAbove_integral_transportAmbiguityBall_of_boundedOn`,
  `Optimization.exists_isLeast_generalTransportDualObj_of_pos_of_boundedOn`,
  `Optimization.sSup_integral_transportAmbiguityBall_eq_sInf`,
  `Optimization.sInf_integral_transportAmbiguityBall_eq_sSup`.
- `Optimization.wassersteinPowerDualObj`, `Optimization.wassersteinPowerDualObj_def`,
  `Optimization.wassersteinPowerDualObj_apply`,
  `Optimization.exists_isLeast_wassersteinPowerDualObj_of_pos_of_boundedOn`,
  `Optimization.sSup_integral_wassersteinAmbiguityBall_eq_sInf_rpow_of_boundedOn`,
  `Optimization.sInf_integral_wassersteinAmbiguityBall_eq_sSup_rpow_of_boundedOn`.
- `Optimization.hasFiniteMoment_one_of_mem_wassersteinAmbiguityBall_ge_one`,
  `Optimization.integrable_of_mem_wassersteinAmbiguityBall_ge_one_of_linearGrowth`,
  `Optimization.bddAbove_sub_mul_dist_rpow_of_linearGrowth`,
  `Optimization.bddAbove_integral_wassersteinAmbiguityBall_ge_one_of_linearGrowth`,
  `Optimization.exists_isLeast_wassersteinPowerDualObj_of_pos`,
  `Optimization.sSup_integral_wassersteinAmbiguityBall_eq_sInf_rpow`,
  `Optimization.sInf_integral_wassersteinAmbiguityBall_eq_sSup_rpow`.
- `Optimization.transport_duality_quadratic_witness`,
  `Optimization.transport_duality_zero_radius_gap_witness`.

## References

* Panayotis P. Papavassilopoulos, Grani A. Hanasusanto, Yijie Wang, *A Distributionally Robust
  Optimization Approach to Quick Response Models under Demand Uncertainty*, arXiv:2508.00541
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Optimization

/-! ### 1. General-cost transport dual objective and weak duality -/

section GeneralDualObj

variable {κ Ξ : Type*} [Fintype κ]

/-- The finite-dimensional Lagrangian dual objective for worst-case expectation over a
general-cost optimal transport ambiguity ball around `finiteProbMeasure ξHat w`:
`lam * ε + ∑ i, w i * sSup ((fun ξ ↦ f ξ - lam * c (ξHat i, ξ)) '' S)`. -/
def generalTransportDualObj (c : Ξ × Ξ → ℝ) (S : Set Ξ) (ξHat : κ → Ξ) (w : κ → ℝ)
    (ε : ℝ) (f : Ξ → ℝ) (lam : ℝ) : ℝ :=
  lam * ε + ∑ i, w i * sSup ((fun ξ ↦ f ξ - lam * c (ξHat i, ξ)) '' S)

/-- Definitional unfolding of `Optimization.generalTransportDualObj`. -/
theorem generalTransportDualObj_def (c : Ξ × Ξ → ℝ) (S : Set Ξ) (ξHat : κ → Ξ) (w : κ → ℝ)
    (ε : ℝ) (f : Ξ → ℝ) (lam : ℝ) :
    generalTransportDualObj c S ξHat w ε f lam =
      lam * ε + ∑ i, w i * sSup ((fun ξ ↦ f ξ - lam * c (ξHat i, ξ)) '' S) := by
  rfl

/-- Evaluation formula for `Optimization.generalTransportDualObj`. -/
@[simp, grind =]
theorem generalTransportDualObj_apply (c : Ξ × Ξ → ℝ) (S : Set Ξ) (ξHat : κ → Ξ) (w : κ → ℝ)
    (ε : ℝ) (f : Ξ → ℝ) (lam : ℝ) :
    generalTransportDualObj c S ξHat w ε f lam =
      lam * ε + ∑ i, w i * sSup ((fun ξ ↦ f ξ - lam * c (ξHat i, ξ)) '' S) := by
  rfl

end GeneralDualObj

section WeakDuality

variable {κ Ξ : Type*} [Fintype κ] [MeasurableSpace Ξ]

private lemma finiteProbMeasure_ae_mem_nonzero_image [MeasurableSingletonClass Ξ]
    (ξHat : κ → Ξ) (w : κ → ℝ) :
    ∀ᵐ y ∂finiteProbMeasure ξHat w, ∃ i, w i ≠ 0 ∧ ξHat i = y := by
  classical
  rw [ae_iff, finiteProbMeasure_apply_of_measurableSingletonClass]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : w i = 0
  · simp [hi]
  · have hnot : ξHat i ∉ {y | ¬∃ j, w j ≠ 0 ∧ ξHat j = y} := by
      simp only [Set.mem_ofPred_eq, not_not]
      exact ⟨i, hi, rfl⟩
    rw [Set.indicator_of_notMem hnot, mul_zero]

private lemma finiteProbMeasure_mem_transportAmbiguityBall [MeasurableSingletonClass Ξ]
    {c : Ξ × Ξ → ℝ} (hc_meas : Measurable c) (hc0 : ∀ x, c (x, x) = 0) {S : Set Ξ}
    {ξHat : κ → Ξ} (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) (ε : ℝ) :
    finiteProbMeasure ξHat w ∈
      transportAmbiguityBall (fun z ↦ ENNReal.ofReal (c z)) S (finiteProbMeasure ξHat w) ε := by
  have := isProbabilityMeasure_finiteProbMeasure ξHat hw
  refine self_mem_transportAmbiguityBall hc_meas.ennreal_ofReal (fun x ↦ by simp [hc0 x]) S _
    ?_ ε
  rw [finiteProbMeasure_apply_of_measurableSingletonClass]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [Set.indicator_of_notMem, hξ i]

/-- **Pointwise weak general-cost transport duality**: for `hw : IsWeightVec w`, `0 ≤ ε`,
`0 ≤ lam`, measurable nonnegative cost `c`, and every `Q` in the `c`-transport ambiguity ball
around `finiteProbMeasure ξHat w`, if `f` is `Q`-integrable and `ξ ↦ f ξ - lam * c (ξHat i, ξ)` is
bounded above on `S` for every `i` with `w i ≠ 0`, then
`∫ ξ, f ξ ∂Q ≤ generalTransportDualObj c S ξHat w ε f lam`. -/
theorem integral_le_generalTransportDualObj [MeasurableSingletonClass Ξ] {c : Ξ × Ξ → ℝ}
    (hc_meas : Measurable c) (hc_nn : ∀ x y, 0 ≤ c (x, y)) {S : Set Ξ} {ξHat : κ → Ξ}
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε) {f : Ξ → ℝ} {Q : Measure Ξ}
    (hQ : Q ∈ transportAmbiguityBall (fun z ↦ ENNReal.ofReal (c z)) S
      (finiteProbMeasure ξHat w) ε)
    (hf : Integrable f Q) {lam : ℝ} (hlam : 0 ≤ lam)
    (hbdd : ∀ i, w i ≠ 0 → BddAbove ((fun ξ ↦ f ξ - lam * c (ξHat i, ξ)) '' S)) :
    ∫ ξ, f ξ ∂Q ≤ generalTransportDualObj c S ξHat w ε f lam := by
  have : IsProbabilityMeasure Q := hQ.1
  let P₀ : Measure Ξ := finiteProbMeasure ξHat w
  let h : Ξ → ℝ := fun y ↦ sSup ((fun ξ ↦ f ξ - lam * c (y, ξ)) '' S)
  rw [generalTransportDualObj_apply]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let δ' : ℝ := δ / (lam + 1)
  have hδ' : 0 < δ' := div_pos hδ (by linarith)
  have hlt : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) P₀ Q <
      ENNReal.ofReal (ε + δ') :=
    hQ.2.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.transportCost_lt_iff.mp hlt
  have hint_c : Integrable c π := ⟨hc_meas.aestronglyMeasurable, by
    have heq : ∫⁻ z, ‖c z‖ₑ ∂π = ∫⁻ z, ENNReal.ofReal (c z) ∂π :=
      lintegral_congr fun z ↦ by simp [Real.eNorm_eq_ofReal (hc_nn z.1 z.2)]
    rw [HasFiniteIntegral, heq]; exact hπ_lt.trans_le le_top⟩
  have hint_c_le : ∫ z, c z ∂π ≤ ε + δ' := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all π fun z ↦ hc_nn z.1 z.2)
      hc_meas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hπ_lt.le
  have hint_h : Integrable h P₀ := integrable_finiteProbMeasure ξHat w h
  have hae_ineq : ∀ᵐ z ∂π, f z.2 - lam * c z ≤ h z.1 := by
    filter_upwards [hπ.measurePreserving_fst.quasiMeasurePreserving.ae
        (finiteProbMeasure_ae_mem_nonzero_image ξHat w),
      hπ.measurePreserving_snd.quasiMeasurePreserving.ae (ae_iff.mpr hQ.2.1)] with
      z ⟨i, hi_ne, hi_eq⟩ hz2
    dsimp only [h]; rw [← Prod.eta z, ← hi_eq]
    exact le_csSup (hbdd i hi_ne) ⟨z.2, hz2, rfl⟩
  have hint_mono := integral_mono_ae
    ((hπ.integrable_comp_snd hf).sub (hint_c.const_mul lam))
    (hπ.integrable_comp_fst hint_h) hae_ineq
  simp only [Pi.sub_apply] at hint_mono
  rw [integral_sub (hπ.integrable_comp_snd hf) (hint_c.const_mul lam), integral_const_mul,
    hπ.integral_comp_snd hf.aestronglyMeasurable,
    hπ.integral_comp_fst hint_h.aestronglyMeasurable,
    show ∫ y, h y ∂P₀ = ∑ i, w i * h (ξHat i) by
      simpa [P₀, smul_eq_mul] using integral_finiteProbMeasure ξHat hw.nonneg h] at hint_mono
  have hmul_le := mul_le_mul_of_nonneg_left hint_c_le hlam
  have hlam_δ : lam * δ' ≤ δ := by
    have hle1 : lam / (lam + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc lam * δ' = (lam / (lam + 1)) * δ := by dsimp [δ']; ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hle1 hδ.le
      _ = δ := one_mul δ
  linarith [hint_mono, hmul_le, hlam_δ]

/-- **Weak general-cost transport duality (sup–inf inequality)**: when `∀ i, ξHat i ∈ S`,
`0 ≤ ε`, `c` is measurable, nonnegative, and vanishes on the diagonal, `f` is integrable
throughout the ball, and the dual feasible set is nonempty, the primal supremum never exceeds the
dual infimum. -/
theorem sSup_integral_le_sInf_generalTransportDualObj [MeasurableSingletonClass Ξ] {c : Ξ × Ξ → ℝ}
    (hc_meas : Measurable c) (hc_nn : ∀ x y, 0 ≤ c (x, y)) (hc0 : ∀ x, c (x, x) = 0)
    {S : Set Ξ} {ξHat : κ → Ξ} (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w)
    {ε : ℝ} (hε : 0 ≤ ε) {f : Ξ → ℝ}
    (hf : ∀ Q ∈ transportAmbiguityBall (fun z ↦ ENNReal.ofReal (c z)) S
      (finiteProbMeasure ξHat w) ε, Integrable f Q)
    (hneD : {lam : ℝ | 0 ≤ lam ∧
      ∀ i, w i ≠ 0 → BddAbove ((fun ξ ↦ f ξ - lam * c (ξHat i, ξ)) '' S)}.Nonempty) :
    sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        transportAmbiguityBall (fun z ↦ ENNReal.ofReal (c z)) S (finiteProbMeasure ξHat w) ε) ≤
      sInf (generalTransportDualObj c S ξHat w ε f ''
        {lam : ℝ | 0 ≤ lam ∧
          ∀ i, w i ≠ 0 → BddAbove ((fun ξ ↦ f ξ - lam * c (ξHat i, ξ)) '' S)}) := by
  refine le_csInf (hneD.image _) ?_
  rintro _ ⟨lam, ⟨hlam, hbdd⟩, rfl⟩
  refine csSup_le (Set.Nonempty.image _ ⟨_,
    finiteProbMeasure_mem_transportAmbiguityBall hc_meas hc0 hξ hw ε⟩) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact integral_le_generalTransportDualObj hc_meas hc_nn hw hε hQ (hf Q hQ) hlam hbdd

end WeakDuality

/-! ### 2. Strong general-cost transport duality (`0 < ε`) -/

section SepSet

variable {κ Ξ : Type*} [Fintype κ]

private def generalSepSet (c : Ξ × Ξ → ℝ) (S : Set Ξ) (ξHat : κ → Ξ) (w : κ → ℝ)
    (ε pStar : ℝ) (f : Ξ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∃ (m : κ → ℕ) (zPts : ∀ i, Fin (m i) → Ξ) (α : ∀ i, Fin (m i) → ℝ) (t v : ℝ),
    (∀ i, IsWeightVec (α i)) ∧ (∀ i r, zPts i r ∈ S) ∧
    (∑ i, w i * ∑ r, α i r * c (ξHat i, zPts i r) < t) ∧
    (v < ∑ i, w i * ∑ r, α i r * f (zPts i r)) ∧
    z = WithLp.toLp 2 ![t - ε, pStar - v]}

private lemma generalSepSet_nonempty {c : Ξ × Ξ → ℝ} (hc0 : ∀ x, c (x, x) = 0)
    {S : Set Ξ} {ξHat : κ → Ξ} (hξ : ∀ i, ξHat i ∈ S) (w : κ → ℝ) (ε pStar : ℝ) (f : Ξ → ℝ) :
    (generalSepSet c S ξHat w ε pStar f).Nonempty :=
  ⟨WithLp.toLp 2 ![1 - ε, pStar - (∑ i, w i * f (ξHat i) - 1)],
    fun _ ↦ 1, fun i _ ↦ ξHat i, fun _ _ ↦ 1, 1, (∑ i, w i * f (ξHat i)) - 1,
    fun _ ↦ ⟨fun _ ↦ zero_le_one, by simp⟩, fun i _ ↦ hξ i,
    by simp [hc0], by simp, rfl⟩

private lemma generalSepSet_convex (c : Ξ × Ξ → ℝ) (S : Set Ξ) (ξHat : κ → Ξ) (w : κ → ℝ)
    (ε pStar : ℝ) (f : Ξ → ℝ) :
    Convex ℝ (generalSepSet c S ξHat w ε pStar f) := by
  rintro _ ⟨m₁, z₁, α₁, t₁, v₁, hα₁, hz₁, ht₁, hv₁, rfl⟩
    _ ⟨m₂, z₂, α₂, t₂, v₂, hα₂, hz₂, ht₂, hv₂, rfl⟩ a b ha hb hab
  let m : κ → ℕ := fun i ↦ m₁ i + m₂ i
  let zPts : ∀ i, Fin (m i) → Ξ := fun i ↦ Fin.append (z₁ i) (z₂ i)
  let α : ∀ i, Fin (m i) → ℝ := fun i ↦ Fin.append (fun r ↦ a * α₁ i r) (fun r ↦ b * α₂ i r)
  have hα_w : ∀ i, IsWeightVec (α i) := fun i ↦
    ⟨Fin.addCases (fun r₁ ↦ by simp [α, mul_nonneg ha ((hα₁ i).nonneg r₁)])
        (fun r₂ ↦ by simp [α, mul_nonneg hb ((hα₂ i).nonneg r₂)]), by
      dsimp only [m, α]; rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, ← Finset.mul_sum,
        (hα₁ i).sum_eq_one, (hα₂ i).sum_eq_one, mul_one, hab]⟩
  have hsplit (F : κ → Ξ → ℝ) :
      ∑ i, w i * ∑ r, α i r * F i (zPts i r) =
        a * (∑ i, w i * ∑ r, α₁ i r * F i (z₁ i r)) +
          b * (∑ i, w i * ∑ r, α₂ i r * F i (z₂ i r)) := by
    have hterm : ∀ i, ∑ r, α i r * F i (zPts i r) =
        a * (∑ r, α₁ i r * F i (z₁ i r)) + b * (∑ r, α₂ i r * F i (z₂ i r)) := fun i ↦ by
      dsimp only [m, α, zPts]; rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, mul_assoc, ← Finset.mul_sum]
    simp_rw [hterm, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun i _ ↦ by ring_nf
  have hcomb : ∀ {x₁ y₁ x₂ y₂ : ℝ}, x₁ < y₁ → x₂ < y₂ → a * x₁ + b * x₂ < a * y₁ + b * y₂ := by
    intro x₁ y₁ x₂ y₂ h₁ h₂
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simp [h₂]
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ ha_pos)
        (mul_le_mul_of_nonneg_left h₂.le hb)
  refine ⟨m, zPts, α, a * t₁ + b * t₂, a * v₁ + b * v₂, hα_w,
    fun i r ↦ Fin.addCases (fun r₁ ↦ by simpa [zPts] using hz₁ i r₁)
      (fun r₂ ↦ by simpa [zPts] using hz₂ i r₂) r,
    by rw [hsplit fun i z ↦ c (ξHat i, z)]; exact hcomb ht₁ ht₂,
    by rw [hsplit fun _ ↦ f]; exact hcomb hv₁ hv₂, ?_⟩
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext k; fin_cases k <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, WithLp.equiv_apply, PiLp.add_apply,
      PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul]
  · calc a * (t₁ - ε) + b * (t₂ - ε) = a * t₁ + b * t₂ - (a + b) * ε := by ring
      _ = a * t₁ + b * t₂ - ε := by rw [hab, one_mul]
  · calc a * (pStar - v₁) + b * (pStar - v₂) = (a + b) * pStar - (a * v₁ + b * v₂) := by ring
      _ = pStar - (a * v₁ + b * v₂) := by rw [hab, one_mul]

private lemma generalSepSet_isOpen (c : Ξ × Ξ → ℝ) (S : Set Ξ) (ξHat : κ → Ξ) (w : κ → ℝ)
    (ε pStar : ℝ) (f : Ξ → ℝ) :
    IsOpen (generalSepSet c S ξHat w ε pStar f) := by
  rw [Metric.isOpen_iff]
  rintro z₀ ⟨m, zPts, α, t₀, v₀, hα, hz, ht₀, hv₀, rfl⟩
  let δ : ℝ := min (t₀ - ∑ i, w i * ∑ r, α i r * c (ξHat i, zPts i r))
    ((∑ i, w i * ∑ r, α i r * f (zPts i r)) - v₀)
  refine ⟨δ, lt_min (sub_pos.mpr ht₀) (sub_pos.mpr hv₀), fun z hz_ball ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz_ball
  have hcoord : ∀ k : Fin 2, |(z - WithLp.toLp 2 ![t₀ - ε, pStar - v₀]).ofLp k| < δ := fun k ↦
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (z - WithLp.toLp 2 ![t₀ - ε, pStar - v₀]) k) hz_ball
  have hsub0 : t₀ - (ε + z.ofLp 0) = -(z - WithLp.toLp 2 ![t₀ - ε, pStar - v₀]).ofLp 0 := by
    simp only [PiLp.sub_apply, Matrix.cons_val_zero]; ring
  have hsub1 : (pStar - z.ofLp 1) - v₀ = -(z - WithLp.toLp 2 ![t₀ - ε, pStar - v₀]).ofLp 1 := by
    simp only [PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  refine ⟨m, zPts, α, ε + z.ofLp 0, pStar - z.ofLp 1, hα, hz, ?_, ?_, ?_⟩
  · linarith [((le_abs_self (t₀ - (ε + z.ofLp 0))).trans_lt
      (by rw [hsub0, abs_neg]; exact hcoord 0)).trans_le (min_le_left _ _)]
  · linarith [((le_abs_self ((pStar - z.ofLp 1) - v₀)).trans_lt
      (by rw [hsub1, abs_neg]; exact hcoord 1)).trans_le (min_le_right _ _)]
  · apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective; funext k; fin_cases k <;> simp

end SepSet

section GeneralStrongDuality

variable {κ Ξ : Type*} [Fintype κ] [MeasurableSpace Ξ]

private lemma generalMixtureMeasure_mem_ball_of_fin [MeasurableSingletonClass Ξ] {c : Ξ × Ξ → ℝ}
    (hc_nn : ∀ x y, 0 ≤ c (x, y)) {S : Set Ξ} {ξHat : κ → Ξ} {w : κ → ℝ} (hw : IsWeightVec w)
    (ε : ℝ) (m : κ → ℕ) (zPts : ∀ i, Fin (m i) → Ξ) (α : ∀ i, Fin (m i) → ℝ)
    (hα : ∀ i, IsWeightVec (α i)) (hz : ∀ i r, zPts i r ∈ S)
    (ht : ∑ i, w i * ∑ r, α i r * c (ξHat i, zPts i r) ≤ ε) :
    (∑ i : κ, ENNReal.ofReal (w i) • finiteProbMeasure (zPts i) (α i)) ∈
      transportAmbiguityBall (fun z ↦ ENNReal.ofReal (c z)) S (finiteProbMeasure ξHat w) ε := by
  let Q : Measure Ξ := ∑ i : κ, ENNReal.ofReal (w i) • finiteProbMeasure (zPts i) (α i)
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    rw [show Q = Measure.sum fun i : κ ↦ ENNReal.ofReal (w i) • finiteProbMeasure (zPts i) (α i)
      by simp [Q, Measure.sum_fintype], Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp_rw [smul_apply, smul_eq_mul, fun i ↦
      (isProbabilityMeasure_finiteProbMeasure (zPts i) (hα i)).measure_univ, mul_one,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw.nonneg i), hw.sum_eq_one, ENNReal.ofReal_one]⟩
  have hQ_supp : Q Sᶜ = 0 := by
    rw [show Q = Measure.sum fun i : κ ↦ ENNReal.ofReal (w i) • finiteProbMeasure (zPts i) (α i)
      by simp [Q, Measure.sum_fintype], Measure.sum_apply_eq_zero]
    intro i
    rw [smul_apply, smul_eq_mul, finiteProbMeasure_apply_of_measurableSingletonClass,
      Finset.sum_eq_zero fun r _ ↦ by simp [Set.indicator_of_notMem, hz i r], mul_zero]
  let π_i : κ → Measure (Ξ × Ξ) := fun i ↦
    ENNReal.ofReal (w i) • discreteCouplingMeasure (fun _ : Unit ↦ ξHat i) (zPts i)
      (fun _ r ↦ α i r)
  have hπ_coup : ∀ i, TauCeti.IsCoupling (π_i i)
      (ENNReal.ofReal (w i) • Measure.dirac (ξHat i))
      (ENNReal.ofReal (w i) • finiteProbMeasure (zPts i) (α i)) := fun i ↦ by
    have hleft : finiteProbMeasure (fun _ : Unit ↦ ξHat i) (fun _ : Unit ↦ (1 : ℝ)) =
        Measure.dirac (ξHat i) := by rw [finiteProbMeasure_def]; simp
    simpa only [hleft] using (isCoupling_discreteCouplingMeasure (fun _ : Unit ↦ ξHat i) (zPts i)
      ⟨fun _ r ↦ (hα i).nonneg r, fun _ ↦ (hα i).sum_eq_one, fun r ↦ by simp⟩).smul
      (ENNReal.ofReal (w i))
  have hπ : TauCeti.IsCoupling (Measure.sum π_i) (finiteProbMeasure ξHat w) Q := by
    simpa only [Q, finiteProbMeasure_def, Measure.sum_fintype] using TauCeti.IsCoupling.sum hπ_coup
  have hlint : ∫⁻ z, ENNReal.ofReal (c z) ∂Measure.sum π_i ≤ ENNReal.ofReal ε := by
    rw [lintegral_sum_measure, tsum_fintype]
    have hterm : ∀ i : κ, ∫⁻ z, ENNReal.ofReal (c z) ∂π_i i =
        ENNReal.ofReal (w i * ∑ r, α i r * c (ξHat i, zPts i r)) := fun i ↦ by
      rw [lintegral_smul_measure, lintegral_discreteCouplingMeasure]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, smul_eq_mul]
      rw [ENNReal.ofReal_mul (hw.nonneg i), ENNReal.ofReal_sum_of_nonneg fun r _ ↦
        mul_nonneg ((hα i).nonneg r) (hc_nn _ _)]
      exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ (ENNReal.ofReal_mul ((hα i).nonneg r)).symm)
    simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hw.nonneg i)
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg ((hα i).nonneg r) (hc_nn _ _))]
    exact ENNReal.ofReal_le_ofReal ht
  exact ⟨hQ_prob, hQ_supp, (TauCeti.transportCost_le_lintegral hπ _).trans hlint⟩

private lemma exists_sep_vector_generalTransportDual [MeasurableSingletonClass Ξ] {c : Ξ × Ξ → ℝ}
    (hc_nn : ∀ x y, 0 ≤ c (x, y)) (hc0 : ∀ x, c (x, x) = 0) {S : Set Ξ} {ξHat : κ → Ξ}
    (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) (ε : ℝ) {f : Ξ → ℝ}
    (hbddP : BddAbove ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      transportAmbiguityBall (fun z ↦ ENNReal.ofReal (c z)) S (finiteProbMeasure ξHat w) ε)) :
    let pStar : ℝ := sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      transportAmbiguityBall (fun z ↦ ENNReal.ofReal (c z)) S (finiteProbMeasure ξHat w) ε)
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ (m : κ → ℕ) (zPts : ∀ i, Fin (m i) → Ξ) (α : ∀ i, Fin (m i) → ℝ),
        (∀ i, IsWeightVec (α i)) → (∀ i r, zPts i r ∈ S) →
        ∀ (t v : ℝ), ∑ i, w i * ∑ r, α i r * c (ξHat i, zPts i r) ≤ t →
        v < ∑ i, w i * ∑ r, α i r * f (zPts i r) →
        0 ≤ a * (t - ε) + b * (pStar - v) := by
  intro pStar
  have h0_not_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∉ generalSepSet c S ξHat w ε pStar f := by
    rintro ⟨m, zPts, α, t, v, hα, hz, ht, hv, heq⟩
    have ht_eq : t = ε := sub_eq_zero.mp (by simpa using congrFun (congrArg WithLp.ofLp heq.symm) 0)
    have hv_eq : v = pStar :=
      (sub_eq_zero.mp (by simpa using congrFun (congrArg WithLp.ofLp heq.symm) 1)).symm
    let Q : Measure Ξ := ∑ i : κ, ENNReal.ofReal (w i) • finiteProbMeasure (zPts i) (α i)
    have hQ_mem := generalMixtureMeasure_mem_ball_of_fin hc_nn hw ε m zPts α hα hz (ht_eq ▸ ht.le)
    have hQ_int : ∫ ξ, f ξ ∂Q = ∑ i, w i * ∑ r, α i r * f (zPts i r) := by
      rw [integral_finsetSum_measure fun i _ ↦
        (integrable_finiteProbMeasure (zPts i) (α i) f).smul_measure ENNReal.ofReal_ne_top]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hw.nonneg i),
        integral_finiteProbMeasure (zPts i) (hα i).nonneg f]; simp [smul_eq_mul]
    linarith [le_csSup hbddP ⟨Q, hQ_mem, rfl⟩, hQ_int, hv_eq, hv]
  obtain ⟨φ, hφW⟩ := geometric_hahn_banach_point_open (generalSepSet_convex c S ξHat w ε pStar f)
    (generalSepSet_isOpen c S ξHat w ε pStar f) h0_not_mem
  let a : ℝ := φ (WithLp.toLp 2 ![1, 0])
  let b : ℝ := φ (WithLp.toLp 2 ![0, 1])
  have hphi_eq : ∀ x y : ℝ, φ (WithLp.toLp 2 ![x, y]) = a * x + b * y := fun x y ↦ by
    have hvec : WithLp.toLp 2 ![x, y] =
        x • WithLp.toLp 2 ![1, 0] + y • WithLp.toLp 2 ![0, 1] := by
      apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective; funext k; fin_cases k <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0; rw [not_or, not_ne_iff, not_ne_iff] at h0
    obtain ⟨z₀, hz₀⟩ := generalSepSet_nonempty hc0 hξ w ε pStar f
    have hlt := hφW z₀ hz₀
    have hcomp : z₀ = WithLp.toLp 2 ![z₀.ofLp 0, z₀.ofLp 1] := by
      apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective; funext k; fin_cases k <;> rfl
    rw [map_zero, hcomp, hphi_eq, h0.1, h0.2, zero_mul, zero_mul, add_zero] at hlt
    exact lt_irrefl _ hlt
  refine ⟨a, b, hne, fun m zPts α hα hz t v ht hv ↦
    neg_nonpos.mp (le_of_forall_pos_le_add fun η hη ↦ ?_)⟩
  have h_pos : ∀ δ : ℝ, 0 < δ → 0 ≤ a * (t - ε) + b * (pStar - v) + |a| * δ := fun δ hδ ↦ by
    have hlt := hφW _ ⟨m, zPts, α, t + δ, v, hα, hz, ht.trans_lt (lt_add_of_pos_right t hδ),
      hv, rfl⟩
    rw [map_zero, hphi_eq] at hlt
    linarith [mul_le_mul_of_nonneg_right (le_abs_self a) hδ.le]
  rcases eq_or_ne a 0 with ha0 | ha_ne
  · have h1 := h_pos 1 zero_lt_one; rw [ha0, abs_zero] at h1; rw [ha0]; linarith
  · have hmul := h_pos (η / |a|) (div_pos hη (abs_pos.mpr ha_ne))
    have haab : |a| * (η / |a|) = η := mul_div_cancel₀ η (abs_pos.mpr ha_ne).ne'
    linarith

/-- **Strong general-cost optimal transport duality (positive budget `0 < ε`, general bounded
primal)**: for any measurable nonnegative cost `c` vanishing on the diagonal, if
`∀ i, ξHat i ∈ S`, `hw : IsWeightVec w`, `0 < ε`, `f` is integrable throughout the ball, and the
primal supremum `p★` is bounded above, then there exists `lam★ ≥ 0` attaining `p★` with zero
duality gap. -/
theorem exists_isLeast_generalTransportDualObj_of_pos_of_bddAbove [MeasurableSingletonClass Ξ]
    {c : Ξ × Ξ → ℝ} (hc_meas : Measurable c) (hc_nn : ∀ x y, 0 ≤ c (x, y)) (hc0 : ∀ x, c (x, x) = 0)
    {S : Set Ξ} {ξHat : κ → Ξ} (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w)
    {ε : ℝ} (hε : 0 < ε) {f : Ξ → ℝ}
    (hf : ∀ Q ∈ transportAmbiguityBall (fun z ↦ ENNReal.ofReal (c z)) S
      (finiteProbMeasure ξHat w) ε, Integrable f Q)
    (hbddP : BddAbove ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      transportAmbiguityBall (fun z ↦ ENNReal.ofReal (c z)) S (finiteProbMeasure ξHat w) ε)) :
    ∃ lam : ℝ,
      0 ≤ lam ∧
      (∀ i, w i ≠ 0 → BddAbove ((fun ξ ↦ f ξ - lam * c (ξHat i, ξ)) '' S)) ∧
      IsLeast (generalTransportDualObj c S ξHat w ε f ''
          {mu : ℝ | 0 ≤ mu ∧
            ∀ i, w i ≠ 0 → BddAbove ((fun ξ ↦ f ξ - mu * c (ξHat i, ξ)) '' S)})
        (generalTransportDualObj c S ξHat w ε f lam) ∧
      generalTransportDualObj c S ξHat w ε f lam =
        sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
          transportAmbiguityBall (fun z ↦ ENNReal.ofReal (c z)) S
            (finiteProbMeasure ξHat w) ε) := by
  classical
  let pStar : ℝ := sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
    transportAmbiguityBall (fun z ↦ ENNReal.ofReal (c z)) S (finiteProbMeasure ξHat w) ε)
  obtain ⟨a, b, hab_ne, hsep⟩ :=
    exists_sep_vector_generalTransportDual hc_nn hc0 hξ hw ε hbddP
  let v₀ : ℝ := ∑ i, w i * f (ξHat i)
  have ha_nonneg : 0 ≤ a := by
    by_contra ha; push Not at ha
    let t : ℝ := ε + (|b * (pStar - (v₀ - 1))| + 1) / (-a)
    have hle := hsep (fun _ ↦ 1) (fun i _ ↦ ξHat i) (fun _ _ ↦ 1)
      (fun _ ↦ ⟨fun _ ↦ zero_le_one, by simp⟩) (fun i _ ↦ hξ i) t (v₀ - 1)
      (by simpa [hc0] using add_nonneg hε.le (div_nonneg (by positivity) (neg_pos.mpr ha).le))
      (by simp [v₀])
    have hneg : a * (t - ε) = -(|b * (pStar - (v₀ - 1))| + 1) := by
      have hsub : t - ε = (|b * (pStar - (v₀ - 1))| + 1) / (-a) := by dsimp [t]; ring
      have hne : a ≠ 0 := ha.ne; rw [hsub]; field_simp
    linarith [le_abs_self (b * (pStar - (v₀ - 1)))]
  have hb_nonneg : 0 ≤ b := by
    by_contra hb; push Not at hb
    let A : ℝ := a * (0 - ε) + b * pStar
    let v : ℝ := min (v₀ - 1) (-((|A| + 1) / (-b)))
    have hle := hsep (fun _ ↦ 1) (fun i _ ↦ ξHat i) (fun _ _ ↦ 1)
      (fun _ ↦ ⟨fun _ ↦ zero_le_one, by simp⟩) (fun i _ ↦ hξ i) 0 v (by simp [hc0])
      (by simp only [Fin.sum_univ_one, one_mul]; exact (min_le_left _ _).trans_lt (sub_one_lt v₀))
    have hbv : -b * v ≤ -(|A| + 1) := by
      have hne : b ≠ 0 := hb.ne
      exact (mul_le_mul_of_nonneg_left (min_le_right (v₀ - 1) (-((|A| + 1) / (-b))))
        (neg_pos.mpr hb).le).trans_eq (by field_simp)
    change 0 ≤ a * (0 - ε) + b * (pStar - v) at hle
    have hrew : a * (0 - ε) + b * (pStar - v) = A + (-b) * v := by dsimp [A]; ring
    linarith [le_abs_self A, hrew, hbv, hle]
  have hb_pos : 0 < b := lt_of_le_of_ne hb_nonneg fun hb0 ↦ by
    have hb_eq : b = 0 := hb0.symm
    have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg
      (hab_ne.resolve_right (not_ne_iff.mpr hb_eq)).symm
    have hle := hsep (fun _ ↦ 1) (fun i _ ↦ ξHat i) (fun _ _ ↦ 1)
      (fun _ ↦ ⟨fun _ ↦ zero_le_one, by simp⟩) (fun i _ ↦ hξ i) 0 (v₀ - 1)
      (by simp [hc0]) (by simp [v₀])
    rw [hb_eq, zero_mul, add_zero, zero_sub] at hle; nlinarith
  let lam : ℝ := a / b
  have hlam : 0 ≤ lam := div_nonneg ha_nonneg hb_pos.le
  have hpointwise : ∀ y : κ → Ξ, (∀ i, y i ∈ S) →
      lam * ε + ∑ i, w i * (f (y i) - lam * c (ξHat i, y i)) ≤ pStar := fun y hy ↦ by
    let t : ℝ := ∑ i, w i * c (ξHat i, y i)
    let sumf : ℝ := ∑ i, w i * f (y i)
    have hlim : 0 ≤ lam * (t - ε) + (pStar - sumf) :=
      neg_nonpos.mp (le_of_forall_pos_le_add fun η hη ↦ by
        have h0 := hsep (fun _ ↦ 1) (fun i _ ↦ y i) (fun _ _ ↦ 1)
          (fun _ ↦ ⟨fun _ ↦ zero_le_one, by simp⟩) (fun i _ ↦ hy i) t (sumf - η)
          (by simp [t]) (by simp [sumf, hη])
        have hne : b ≠ 0 := hb_pos.ne'
        have hrew : b⁻¹ * (a * (t - ε) + b * (pStar - (sumf - η))) =
            lam * (t - ε) + (pStar - (sumf - η)) := by dsimp [lam]; field_simp
        linarith [hrew ▸ mul_nonneg (inv_nonneg.mpr hb_pos.le) h0])
    have hsum_eq : sumf - lam * t = ∑ i, w i * (f (y i) - lam * c (ξHat i, y i)) := by
      simp only [sumf, t, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
    linarith [hsum_eq]
  have hbdd_all : ∀ i, w i ≠ 0 → BddAbove ((fun ξ ↦ f ξ - lam * c (ξHat i, ξ)) '' S) := by
    intro i₀ hi₀_ne
    have hi₀_pos : 0 < w i₀ := lt_of_le_of_ne (hw.nonneg i₀) hi₀_ne.symm
    let rest : ℝ := ∑ i ∈ Finset.univ.erase i₀, w i * f (ξHat i)
    refine ⟨(pStar - lam * ε - rest) / w i₀, ?_⟩
    rintro _ ⟨ξ, hξ_mem, rfl⟩
    let y : κ → Ξ := fun i ↦ if i = i₀ then ξ else ξHat i
    have hsum : ∑ i, w i * (f (y i) - lam * c (ξHat i, y i)) =
        w i₀ * (f ξ - lam * c (ξHat i₀, ξ)) + rest := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      refine congrArg₂ (· + ·) (by simp [y]) (Finset.sum_congr rfl fun i hi ↦ ?_)
      simp [y, Finset.ne_of_mem_erase hi, hc0 (ξHat i)]
    have hp := hpointwise y fun i ↦ by dsimp [y]; split_ifs <;> [exact hξ_mem; exact hξ i]
    rw [hsum] at hp; exact (le_div_iff₀ hi₀_pos).mpr (by linarith)
  have hdual_le : generalTransportDualObj c S ξHat w ε f lam ≤ pStar := by
    rw [generalTransportDualObj_apply]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hnear : ∀ i : κ, ∃ ξ ∈ S,
        w i * (sSup ((fun ζ ↦ f ζ - lam * c (ξHat i, ζ)) '' S) - η) ≤
          w i * (f ξ - lam * c (ξHat i, ξ)) := fun i ↦ by
      by_cases hi : w i = 0
      · exact ⟨ξHat i, hξ i, by simp [hi]⟩
      · obtain ⟨_, ⟨ξ, hξ_i, rfl⟩, hlt⟩ :=
          exists_lt_of_lt_csSup (s := (fun ζ ↦ f ζ - lam * c (ξHat i, ζ)) '' S)
            ⟨_, ⟨ξHat i, hξ i, rfl⟩⟩ (sub_lt_self _ hη)
        exact ⟨ξ, hξ_i, mul_le_mul_of_nonneg_left hlt.le (hw.nonneg i)⟩
    choose y hy_mem hy_le using hnear
    have hsum_split : ∑ i, w i * (sSup ((fun ζ ↦ f ζ - lam * c (ξHat i, ζ)) '' S) - η) =
        (∑ i, w i * sSup ((fun ζ ↦ f ζ - lam * c (ξHat i, ζ)) '' S)) - η := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.sum_eq_one, one_mul]
    linarith [hsum_split, Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hy_le i,
      hpointwise y hy_mem]
  have hpStar_le_of : ∀ {mu : ℝ}, 0 ≤ mu →
      (∀ i, w i ≠ 0 → BddAbove ((fun ξ ↦ f ξ - mu * c (ξHat i, ξ)) '' S)) →
      pStar ≤ generalTransportDualObj c S ξHat w ε f mu := fun hmu hmu_bdd ↦
    csSup_le (Set.Nonempty.image _ ⟨_,
        finiteProbMeasure_mem_transportAmbiguityBall hc_meas hc0 hξ hw ε⟩)
      fun _ ⟨Q, hQ, hQeq⟩ ↦
        hQeq ▸ integral_le_generalTransportDualObj hc_meas hc_nn hw hε.le hQ (hf Q hQ) hmu hmu_bdd
  have heq : generalTransportDualObj c S ξHat w ε f lam = pStar :=
    le_antisymm hdual_le (hpStar_le_of hlam hbdd_all)
  refine ⟨lam, hlam, hbdd_all, ⟨⟨lam, ⟨hlam, hbdd_all⟩, rfl⟩, ?_⟩, heq⟩
  rintro _ ⟨mu, ⟨hmu, hmu_bdd⟩, rfl⟩; exact heq ▸ hpStar_le_of hmu hmu_bdd

end GeneralStrongDuality

section GeneralBoundedOn

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Any measurable function `f : Ξ → ℝ` bounded on `S` is integrable against every measure in a
general-cost transport ambiguity ball supported on `S`. -/
theorem integrable_of_mem_transportAmbiguityBall_of_boundedOn {c : Ξ × Ξ → ℝ≥0∞} {S : Set Ξ}
    {μ₀ : Measure Ξ} {ε : ℝ} {Q : Measure Ξ} (hQ : Q ∈ transportAmbiguityBall c S μ₀ ε)
    {f : Ξ → ℝ} (hf_meas : Measurable f) {M : ℝ} (hbound : ∀ ξ ∈ S, |f ξ| ≤ M) :
    Integrable f Q := by
  have := hQ.1
  exact (integrable_const M).mono hf_meas.aestronglyMeasurable
    ((ae_iff.mpr hQ.2.1).mono fun ξ hξ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hbound ξ hξ).trans (le_abs_self M))

/-- Upper boundedness of the primal worst-case expectation over a general-cost transport ambiguity
ball for any measurable function bounded on `S`. -/
theorem bddAbove_integral_transportAmbiguityBall_of_boundedOn {c : Ξ × Ξ → ℝ≥0∞} {S : Set Ξ}
    {μ₀ : Measure Ξ} {ε : ℝ} {f : Ξ → ℝ} (hf_meas : Measurable f) {M : ℝ}
    (hbound : ∀ ξ ∈ S, |f ξ| ≤ M) :
    BddAbove ((fun Q ↦ ∫ ξ, f ξ ∂Q) '' transportAmbiguityBall c S μ₀ ε) := by
  refine ⟨M, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩; have := hQ.1
  calc ∫ ξ, f ξ ∂Q ≤ ∫ _, M ∂Q :=
        integral_mono_ae (integrable_of_mem_transportAmbiguityBall_of_boundedOn hQ hf_meas hbound)
          (integrable_const M)
          ((ae_iff.mpr hQ.2.1).mono fun ξ hξ ↦ (le_abs_self (f ξ)).trans (hbound ξ hξ))
    _ = M := by simp

private lemma sSup_integral_neg_transportBall_eq_neg_sInf {c : Ξ × Ξ → ℝ≥0∞} {S : Set Ξ}
    {P₀ : Measure Ξ} {ε : ℝ} (f : Ξ → ℝ) :
    sSup ((fun Q ↦ ∫ ξ, -f ξ ∂Q) '' transportAmbiguityBall c S P₀ ε) =
      -sInf ((fun Q ↦ ∫ ξ, f ξ ∂Q) '' transportAmbiguityBall c S P₀ ε) := by
  have himg : (fun Q ↦ ∫ ξ, -f ξ ∂Q) '' transportAmbiguityBall c S P₀ ε =
      Neg.neg '' ((fun Q ↦ ∫ ξ, f ξ ∂Q) '' transportAmbiguityBall c S P₀ ε) := by
    ext y; simp [integral_neg, neg_eq_iff_eq_neg]
  rw [himg, Set.image_neg_eq_neg, Real.sSup_neg]

variable {κ : Type*} [Fintype κ]

/-- **Strong general-cost transport duality and dual attainment (positive budget `0 < ε`, bounded
measurable objective)**: when `∀ i, ξHat i ∈ S`, `hw : IsWeightVec w`, `0 < ε`, and `f` is
measurable and bounded on `S`, dual attainment and zero duality gap hold against
`generalTransportDualObj`. -/
theorem exists_isLeast_generalTransportDualObj_of_pos_of_boundedOn [MeasurableSingletonClass Ξ]
    {c : Ξ × Ξ → ℝ} (hc_meas : Measurable c) (hc_nn : ∀ x y, 0 ≤ c (x, y)) (hc0 : ∀ x, c (x, x) = 0)
    {S : Set Ξ} {ξHat : κ → Ξ} (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w)
    {ε : ℝ} (hε : 0 < ε) {f : Ξ → ℝ} (hf_meas : Measurable f) {M : ℝ}
    (hbound : ∀ ξ ∈ S, |f ξ| ≤ M) :
    ∃ lam : ℝ,
      0 ≤ lam ∧
      (∀ i, w i ≠ 0 → BddAbove ((fun ξ ↦ f ξ - lam * c (ξHat i, ξ)) '' S)) ∧
      IsLeast (generalTransportDualObj c S ξHat w ε f ''
          {mu : ℝ | 0 ≤ mu ∧
            ∀ i, w i ≠ 0 → BddAbove ((fun ξ ↦ f ξ - mu * c (ξHat i, ξ)) '' S)})
        (generalTransportDualObj c S ξHat w ε f lam) ∧
      generalTransportDualObj c S ξHat w ε f lam =
        sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
          transportAmbiguityBall (fun z ↦ ENNReal.ofReal (c z)) S
            (finiteProbMeasure ξHat w) ε) :=
  exists_isLeast_generalTransportDualObj_of_pos_of_bddAbove hc_meas hc_nn hc0 hξ hw hε
    (fun _ hQ ↦ integrable_of_mem_transportAmbiguityBall_of_boundedOn hQ hf_meas hbound)
    (bddAbove_integral_transportAmbiguityBall_of_boundedOn hf_meas hbound)

/-- **Strong general-cost transport duality (`sup = inf`, positive budget `0 < ε`, bounded
measurable objective)**. -/
theorem sSup_integral_transportAmbiguityBall_eq_sInf [MeasurableSingletonClass Ξ] {c : Ξ × Ξ → ℝ}
    (hc_meas : Measurable c) (hc_nn : ∀ x y, 0 ≤ c (x, y)) (hc0 : ∀ x, c (x, x) = 0) {S : Set Ξ}
    {ξHat : κ → Ξ} (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 < ε)
    {f : Ξ → ℝ} (hf_meas : Measurable f) {M : ℝ} (hbound : ∀ ξ ∈ S, |f ξ| ≤ M) :
    sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        transportAmbiguityBall (fun z ↦ ENNReal.ofReal (c z)) S (finiteProbMeasure ξHat w) ε) =
      sInf (generalTransportDualObj c S ξHat w ε f ''
        {lam : ℝ | 0 ≤ lam ∧
          ∀ i, w i ≠ 0 → BddAbove ((fun ξ ↦ f ξ - lam * c (ξHat i, ξ)) '' S)}) := by
  obtain ⟨_, _, _, hleast, heq⟩ :=
    exists_isLeast_generalTransportDualObj_of_pos_of_boundedOn hc_meas hc_nn hc0 hξ hw hε
      hf_meas hbound
  exact heq.symm.trans hleast.csInf_eq.symm

/-- **Inf–sup minimization form of strong general-cost transport duality (`0 < ε`, bounded
measurable objective)**. -/
theorem sInf_integral_transportAmbiguityBall_eq_sSup [MeasurableSingletonClass Ξ] {c : Ξ × Ξ → ℝ}
    (hc_meas : Measurable c) (hc_nn : ∀ x y, 0 ≤ c (x, y)) (hc0 : ∀ x, c (x, x) = 0) {S : Set Ξ}
    {ξHat : κ → Ξ} (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 < ε)
    {f : Ξ → ℝ} (hf_meas : Measurable f) {M : ℝ} (hbound : ∀ ξ ∈ S, |f ξ| ≤ M) :
    sInf ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        transportAmbiguityBall (fun z ↦ ENNReal.ofReal (c z)) S (finiteProbMeasure ξHat w) ε) =
      -sInf (generalTransportDualObj c S ξHat w ε (fun ξ ↦ -f ξ) ''
        {lam : ℝ | 0 ≤ lam ∧
          ∀ i, w i ≠ 0 → BddAbove ((fun ξ ↦ -f ξ - lam * c (ξHat i, ξ)) '' S)}) := by
  have hsup := sSup_integral_transportAmbiguityBall_eq_sInf hc_meas hc_nn hc0 hξ hw hε
    hf_meas.neg fun ξ hξ_mem ↦ by simpa [abs_neg] using hbound ξ hξ_mem
  simp only [Pi.neg_apply, sSup_integral_neg_transportBall_eq_neg_sInf] at hsup
  exact neg_eq_iff_eq_neg.mp hsup

end GeneralBoundedOn

/-! ### 3. Power-law `p`-Wasserstein strong duality (`0 < p < ∞`) -/

section PowerDualObj

variable {κ Ξ : Type*} [Fintype κ] [Dist Ξ]

/-- The finite-dimensional Lagrangian dual objective for worst-case expectation over a
`p`-Wasserstein ambiguity ball of radius `ρ` around `finiteProbMeasure ξHat w`:
`lam * ρ ^ p.toReal + ∑ i, w i * sSup ((fun ξ ↦ f ξ - lam * dist (ξHat i) ξ ^ p.toReal) '' S)`.
-/
def wassersteinPowerDualObj (p : ℝ≥0∞) (S : Set Ξ) (ξHat : κ → Ξ) (w : κ → ℝ) (ρ : ℝ)
    (f : Ξ → ℝ) (lam : ℝ) : ℝ :=
  generalTransportDualObj (fun z : Ξ × Ξ ↦ dist z.1 z.2 ^ p.toReal) S ξHat w (ρ ^ p.toReal) f
    lam

/-- Definitional unfolding of `Optimization.wassersteinPowerDualObj`. -/
theorem wassersteinPowerDualObj_def (p : ℝ≥0∞) (S : Set Ξ) (ξHat : κ → Ξ) (w : κ → ℝ) (ρ : ℝ)
    (f : Ξ → ℝ) (lam : ℝ) :
    wassersteinPowerDualObj p S ξHat w ρ f lam =
      generalTransportDualObj (fun z : Ξ × Ξ ↦ dist z.1 z.2 ^ p.toReal) S ξHat w (ρ ^ p.toReal)
        f lam := by
  rfl

/-- Evaluation formula for `Optimization.wassersteinPowerDualObj`. -/
@[simp, grind =]
theorem wassersteinPowerDualObj_apply (p : ℝ≥0∞) (S : Set Ξ) (ξHat : κ → Ξ) (w : κ → ℝ) (ρ : ℝ)
    (f : Ξ → ℝ) (lam : ℝ) :
    wassersteinPowerDualObj p S ξHat w ρ f lam =
      lam * ρ ^ p.toReal +
        ∑ i, w i * sSup ((fun ξ ↦ f ξ - lam * dist (ξHat i) ξ ^ p.toReal) '' S) := by
  rfl

end PowerDualObj

section PowerBoundedDuality

variable {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]

private lemma measurable_dist_rpow [SecondCountableTopology Ξ] [OpensMeasurableSpace Ξ] (q : ℝ) :
    Measurable fun z : Ξ × Ξ ↦ dist z.1 z.2 ^ q := by
  have hdist : Measurable fun z : Ξ × Ξ ↦ dist z.1 z.2 := by
    simpa only [dist_edist] using measurable_edist.ennreal_toReal
  exact hdist.pow_const q

private lemma transportAmbiguityBall_dist_rpow_eq_wassersteinAmbiguityBall
    [SecondCountableTopology Ξ] [OpensMeasurableSpace Ξ] {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (S : Set Ξ) (μ₀ : Measure Ξ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    transportAmbiguityBall (fun z : Ξ × Ξ ↦ ENNReal.ofReal (dist z.1 z.2 ^ p.toReal)) S μ₀
        (ρ ^ p.toReal) =
      ChanceConstrained.wassersteinAmbiguityBall p S μ₀ ρ := by
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hcost : (fun z : Ξ × Ξ ↦ ENNReal.ofReal (dist z.1 z.2 ^ p.toReal)) =
      fun z : Ξ × Ξ ↦ edist z.1 z.2 ^ p.toReal := by
    funext z; rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hr_pos.le, edist_dist]
  rw [hcost, transportAmbiguityBall_edist_rpow_eq_wassersteinAmbiguityBall hp0 hp S μ₀
    (Real.rpow_nonneg hρ _), ← Real.rpow_mul hρ, mul_inv_cancel₀ hr_pos.ne', Real.rpow_one]

private lemma sSup_integral_neg_wassersteinBall_eq_neg_sInf (p : ℝ≥0∞) {S : Set Ξ}
    {P₀ : Measure Ξ} {ρ : ℝ} (f : Ξ → ℝ) :
    sSup ((fun Q ↦ ∫ ξ, -f ξ ∂Q) '' ChanceConstrained.wassersteinAmbiguityBall p S P₀ ρ) =
      -sInf ((fun Q ↦ ∫ ξ, f ξ ∂Q) '' ChanceConstrained.wassersteinAmbiguityBall p S P₀ ρ) := by
  have himg : (fun Q ↦ ∫ ξ, -f ξ ∂Q) '' ChanceConstrained.wassersteinAmbiguityBall p S P₀ ρ =
      Neg.neg '' ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall p S P₀ ρ) := by
    ext y; simp [integral_neg, neg_eq_iff_eq_neg]
  rw [himg, Set.image_neg_eq_neg, Real.sSup_neg]

variable {κ : Type*} [Fintype κ]

/-- **Strong `p`-Wasserstein duality and dual attainment (`0 < p < ∞`, `0 < ρ`, bounded
measurable objective)**: on any second-countable pseudometric space with measurable singletons and
open sets measurable, boundedness of `f` on `S` yields dual attainment for
`wassersteinPowerDualObj` and zero duality gap against the `p`-Wasserstein ambiguity ball. -/
theorem exists_isLeast_wassersteinPowerDualObj_of_pos_of_boundedOn
    [SecondCountableTopology Ξ] [OpensMeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {S : Set Ξ} {ξHat : κ → Ξ} (hξ : ∀ i, ξHat i ∈ S)
    {w : κ → ℝ} (hw : IsWeightVec w) {ρ : ℝ} (hρ : 0 < ρ) {f : Ξ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hbound : ∀ ξ ∈ S, |f ξ| ≤ M) :
    ∃ lam : ℝ,
      0 ≤ lam ∧
      (∀ i, w i ≠ 0 → BddAbove ((fun ξ ↦ f ξ - lam * dist (ξHat i) ξ ^ p.toReal) '' S)) ∧
      IsLeast (wassersteinPowerDualObj p S ξHat w ρ f ''
          {mu : ℝ | 0 ≤ mu ∧
            ∀ i, w i ≠ 0 → BddAbove ((fun ξ ↦ f ξ - mu * dist (ξHat i) ξ ^ p.toReal) '' S)})
        (wassersteinPowerDualObj p S ξHat w ρ f lam) ∧
      wassersteinPowerDualObj p S ξHat w ρ f lam =
        sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
          ChanceConstrained.wassersteinAmbiguityBall p S (finiteProbMeasure ξHat w) ρ) := by
  have hres := exists_isLeast_generalTransportDualObj_of_pos_of_boundedOn
    (measurable_dist_rpow p.toReal) (fun _ _ ↦ Real.rpow_nonneg dist_nonneg _)
    (fun x ↦ by simp [Real.zero_rpow (ENNReal.toReal_pos hp0 hp).ne']) hξ hw
    (Real.rpow_pos_of_pos hρ p.toReal) hf_meas hbound
  rw [transportAmbiguityBall_dist_rpow_eq_wassersteinAmbiguityBall hp0 hp S _ hρ.le] at hres
  simpa only [wassersteinPowerDualObj_def] using hres

/-- **Strong `p`-Wasserstein duality (`sup = inf`, `0 < p < ∞`, `0 < ρ`, bounded measurable
objective)**. -/
theorem sSup_integral_wassersteinAmbiguityBall_eq_sInf_rpow_of_boundedOn
    [SecondCountableTopology Ξ] [OpensMeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {S : Set Ξ} {ξHat : κ → Ξ} (hξ : ∀ i, ξHat i ∈ S)
    {w : κ → ℝ} (hw : IsWeightVec w) {ρ : ℝ} (hρ : 0 < ρ) {f : Ξ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hbound : ∀ ξ ∈ S, |f ξ| ≤ M) :
    sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall p S (finiteProbMeasure ξHat w) ρ) =
      sInf (wassersteinPowerDualObj p S ξHat w ρ f ''
        {lam : ℝ | 0 ≤ lam ∧
          ∀ i, w i ≠ 0 → BddAbove ((fun ξ ↦ f ξ - lam * dist (ξHat i) ξ ^ p.toReal) '' S)}) := by
  obtain ⟨_, _, _, hleast, heq⟩ :=
    exists_isLeast_wassersteinPowerDualObj_of_pos_of_boundedOn hp0 hp hξ hw hρ hf_meas hbound
  exact heq.symm.trans hleast.csInf_eq.symm

/-- **Inf–sup minimization form of strong `p`-Wasserstein duality (`0 < p < ∞`, `0 < ρ`, bounded
measurable objective)**. -/
theorem sInf_integral_wassersteinAmbiguityBall_eq_sSup_rpow_of_boundedOn
    [SecondCountableTopology Ξ] [OpensMeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {S : Set Ξ} {ξHat : κ → Ξ} (hξ : ∀ i, ξHat i ∈ S)
    {w : κ → ℝ} (hw : IsWeightVec w) {ρ : ℝ} (hρ : 0 < ρ) {f : Ξ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hbound : ∀ ξ ∈ S, |f ξ| ≤ M) :
    sInf ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall p S (finiteProbMeasure ξHat w) ρ) =
      -sInf (wassersteinPowerDualObj p S ξHat w ρ (fun ξ ↦ -f ξ) ''
        {lam : ℝ | 0 ≤ lam ∧
          ∀ i, w i ≠ 0 →
            BddAbove ((fun ξ ↦ -f ξ - lam * dist (ξHat i) ξ ^ p.toReal) '' S)}) := by
  have hsup := sSup_integral_wassersteinAmbiguityBall_eq_sInf_rpow_of_boundedOn hp0 hp hξ hw hρ
    hf_meas.neg fun ξ hξ_mem ↦ by simpa [abs_neg] using hbound ξ hξ_mem
  simp only [Pi.neg_apply, sSup_integral_neg_wassersteinBall_eq_neg_sInf] at hsup
  exact neg_eq_iff_eq_neg.mp hsup

end PowerBoundedDuality

section PowerLinearGrowth

/-- Linear growth `f ξ ≤ C₁ + C₂ * ‖ξ‖` on `S` implies upper boundedness of
`ξ ↦ f ξ - lam * dist (ξHat i) ξ ^ p.toReal` on `S` for `1 ≤ p.toReal` and all `lam ≥ max C₂ 0`.
-/
theorem bddAbove_sub_mul_dist_rpow_of_linearGrowth {κ E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} (hp : 1 ≤ p.toReal) {S : Set E} {ξHat : κ → E} {f : E → ℝ} {C₁ C₂ lam : ℝ}
    (hf : ∀ ξ ∈ S, f ξ ≤ C₁ + C₂ * ‖ξ‖) (hlam0 : 0 ≤ lam) (hlamC : C₂ ≤ lam) (i : κ) :
    BddAbove ((fun ξ ↦ f ξ - lam * dist (ξHat i) ξ ^ p.toReal) '' S) := by
  refine ⟨C₁ + lam * (1 + ‖ξHat i‖), ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  have hdist_rpow : dist (ξHat i) ξ ≤ 1 + dist (ξHat i) ξ ^ p.toReal := by
    by_cases h1 : dist (ξHat i) ξ ≤ 1
    · linarith [Real.rpow_nonneg (dist_nonneg (x := ξHat i) (y := ξ)) p.toReal]
    · have hpow : dist (ξHat i) ξ ≤ dist (ξHat i) ξ ^ p.toReal := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) hp
      linarith
  have hnorm : ‖ξ‖ ≤ ‖ξ - ξHat i‖ + ‖ξHat i‖ := by
    simpa [sub_add_cancel] using norm_add_le (ξ - ξHat i) (ξHat i)
  have hnorm_dist : ‖ξ‖ ≤ 1 + dist (ξHat i) ξ ^ p.toReal + ‖ξHat i‖ := by
    rw [dist_comm, dist_eq_norm] at hdist_rpow ⊢; linarith
  have hf_le := hf ξ hξ
  have hgrowth := mul_le_mul_of_nonneg_right hlamC (norm_nonneg ξ)
  nlinarith [mul_le_mul_of_nonneg_left hnorm_dist hlam0]

variable {κ E : Type*} [Fintype κ]

/-- Every probability measure in a `p`-Wasserstein ambiguity ball (`1 ≤ p`) centered at
`finiteProbMeasure ξHat w` inherits finite first moment via
`TauCeti.wassersteinEDist_mono_exponent`. -/
theorem hasFiniteMoment_one_of_mem_wassersteinAmbiguityBall_ge_one {Ξ : Type*}
    [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {S : Set Ξ} {ξHat : κ → Ξ} {w : κ → ℝ} (hw : IsWeightVec w)
    {ρ : ℝ} {Q : Measure Ξ}
    (hQ : Q ∈ ChanceConstrained.wassersteinAmbiguityBall p S (finiteProbMeasure ξHat w) ρ) :
    TauCeti.HasFiniteMoment 1 Q := by
  have := hQ.1; have := isProbabilityMeasure_finiteProbMeasure ξHat hw
  have hne : TauCeti.wassersteinEDist 1 Q (finiteProbMeasure ξHat w) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((TauCeti.wassersteinEDist_mono_exponent hp Q _).trans hQ.2.2)
  rw [TauCeti.wassersteinEDist_comm measurable_edist] at hne
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist (hw.hasFiniteMoment_finiteProbMeasure ξHat 1)).2 hne

variable [NormedAddCommGroup E] [MeasurableSpace E]

private lemma toReal_ge_one_props {p : ℝ≥0∞} (hp : 1 ≤ p.toReal) :
    p ≠ 0 ∧ p ≠ ∞ ∧ 1 ≤ p := by
  have hp0 : p ≠ 0 := by rintro rfl; norm_num at hp
  have hp_top : p ≠ ∞ := by rintro rfl; norm_num at hp
  have hp1 : 1 ≤ p := by
    rw [← ENNReal.ofReal_toReal hp_top, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  exact ⟨hp0, hp_top, hp1⟩

/-- Every measurable function `f : E → ℝ` with linear growth on `S` is integrable against every
measure `Q ∈ ChanceConstrained.wassersteinAmbiguityBall p S (finiteProbMeasure ξHat w) ρ` when
`1 ≤ p`. -/
theorem integrable_of_mem_wassersteinAmbiguityBall_ge_one_of_linearGrowth
    [OpensMeasurableSpace E] [SecondCountableTopology E] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {S : Set E} {ξHat : κ → E} {w : κ → ℝ} (hw : IsWeightVec w) {ρ : ℝ} {Q : Measure E}
    (hQ : Q ∈ ChanceConstrained.wassersteinAmbiguityBall p S (finiteProbMeasure ξHat w) ρ)
    {f : E → ℝ} (hf_meas : Measurable f) {C₁ C₂ : ℝ}
    (hgrowth : ∀ ξ ∈ S, |f ξ| ≤ C₁ + C₂ * ‖ξ‖) :
    Integrable f Q := by
  have := hQ.1
  have hint_id : Integrable (fun ξ : E ↦ ξ) Q :=
    (hasFiniteMoment_one_of_mem_wassersteinAmbiguityBall_ge_one hp hw hQ).memLp_id.integrable
      le_rfl
  let A : ℝ := max C₁ 0; let B : ℝ := max C₂ 0
  refine ((integrable_const A).add (hint_id.norm.const_mul B)).mono hf_meas.aestronglyMeasurable
    ((ae_iff.mpr hQ.2.1).mono fun ξ hξ ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg
    (add_nonneg (le_max_right _ _) (mul_nonneg (le_max_right _ _) (norm_nonneg _)))]
  exact (hgrowth ξ hξ).trans
    (add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))

/-- Upper boundedness of the primal worst-case expectation over
`ChanceConstrained.wassersteinAmbiguityBall p S (finiteProbMeasure ξHat w) ρ` for `1 ≤ p.toReal`,
`0 ≤ ρ`, and measurable linear-growth objectives on `S`. -/
theorem bddAbove_integral_wassersteinAmbiguityBall_ge_one_of_linearGrowth
    [OpensMeasurableSpace E] [SecondCountableTopology E] {p : ℝ≥0∞}
    (hp : 1 ≤ p.toReal) {S : Set E} {ξHat : κ → E} {w : κ → ℝ} (hw : IsWeightVec w) {ρ : ℝ}
    (hρ : 0 ≤ ρ) {f : E → ℝ} (hf_meas : Measurable f) {C₁ C₂ : ℝ}
    (hgrowth : ∀ ξ ∈ S, |f ξ| ≤ C₁ + C₂ * ‖ξ‖) :
    BddAbove ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall p S (finiteProbMeasure ξHat w) ρ) := by
  obtain ⟨hp0, hp_top, hp1⟩ := toReal_ge_one_props hp
  let lam : ℝ := max C₂ 0
  refine ⟨wassersteinPowerDualObj p S ξHat w ρ f lam, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  have hQ' : Q ∈ transportAmbiguityBall (fun z : E × E ↦ ENNReal.ofReal (dist z.1 z.2 ^ p.toReal))
      S (finiteProbMeasure ξHat w) (ρ ^ p.toReal) := by
    rwa [transportAmbiguityBall_dist_rpow_eq_wassersteinAmbiguityBall hp0 hp_top S _ hρ]
  exact integral_le_generalTransportDualObj (measurable_dist_rpow p.toReal)
    (fun _ _ ↦ Real.rpow_nonneg dist_nonneg _) hw (Real.rpow_nonneg hρ _) hQ'
    (integrable_of_mem_wassersteinAmbiguityBall_ge_one_of_linearGrowth hp1 hw hQ hf_meas hgrowth)
    (le_max_right _ _) fun i _ ↦ bddAbove_sub_mul_dist_rpow_of_linearGrowth hp
      (fun ξ hξ ↦ (le_abs_self (f ξ)).trans (hgrowth ξ hξ)) (le_max_right _ _) (le_max_left _ _) i

/-- **Strong `p`-Wasserstein duality and dual attainment (`1 ≤ p.toReal`, `0 < ρ`, measurable
linear growth)**: for any measurable objective `f` with linear growth on `S`, `1 ≤ p.toReal`, and
`0 < ρ`, dual attainment and zero duality gap hold for `wassersteinPowerDualObj`. -/
theorem exists_isLeast_wassersteinPowerDualObj_of_pos
    [OpensMeasurableSpace E] [SecondCountableTopology E] {p : ℝ≥0∞} (hp : 1 ≤ p.toReal)
    {S : Set E} {ξHat : κ → E} (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w)
    {ρ : ℝ} (hρ : 0 < ρ) {f : E → ℝ} (hf_meas : Measurable f) {C₁ C₂ : ℝ}
    (hgrowth : ∀ ξ ∈ S, |f ξ| ≤ C₁ + C₂ * ‖ξ‖) :
    ∃ lam : ℝ,
      0 ≤ lam ∧
      (∀ i, w i ≠ 0 → BddAbove ((fun ξ ↦ f ξ - lam * dist (ξHat i) ξ ^ p.toReal) '' S)) ∧
      IsLeast (wassersteinPowerDualObj p S ξHat w ρ f ''
          {mu : ℝ | 0 ≤ mu ∧
            ∀ i, w i ≠ 0 → BddAbove ((fun ξ ↦ f ξ - mu * dist (ξHat i) ξ ^ p.toReal) '' S)})
        (wassersteinPowerDualObj p S ξHat w ρ f lam) ∧
      wassersteinPowerDualObj p S ξHat w ρ f lam =
        sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
          ChanceConstrained.wassersteinAmbiguityBall p S (finiteProbMeasure ξHat w) ρ) := by
  obtain ⟨hp0, hp_top, hp1⟩ := toReal_ge_one_props hp
  have hres := exists_isLeast_generalTransportDualObj_of_pos_of_bddAbove
    (measurable_dist_rpow p.toReal) (fun _ _ ↦ Real.rpow_nonneg dist_nonneg _)
    (fun x ↦ by simp [Real.zero_rpow (ENNReal.toReal_pos hp0 hp_top).ne']) hξ hw
    (Real.rpow_pos_of_pos hρ p.toReal)
    (fun Q hQ ↦ by
      rw [transportAmbiguityBall_dist_rpow_eq_wassersteinAmbiguityBall hp0 hp_top S _ hρ.le] at hQ
      exact integrable_of_mem_wassersteinAmbiguityBall_ge_one_of_linearGrowth hp1 hw hQ hf_meas
        hgrowth)
    (by
      rw [transportAmbiguityBall_dist_rpow_eq_wassersteinAmbiguityBall hp0 hp_top S _ hρ.le]
      exact bddAbove_integral_wassersteinAmbiguityBall_ge_one_of_linearGrowth hp hw hρ.le hf_meas
        hgrowth)
  rw [transportAmbiguityBall_dist_rpow_eq_wassersteinAmbiguityBall hp0 hp_top S _ hρ.le] at hres
  simpa only [wassersteinPowerDualObj_def] using hres

/-- **Strong `p`-Wasserstein duality (`sup = inf`, `1 ≤ p.toReal`, `0 < ρ`, measurable linear
growth)**. -/
theorem sSup_integral_wassersteinAmbiguityBall_eq_sInf_rpow
    [OpensMeasurableSpace E] [SecondCountableTopology E] {p : ℝ≥0∞} (hp : 1 ≤ p.toReal)
    {S : Set E} {ξHat : κ → E} (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w)
    {ρ : ℝ} (hρ : 0 < ρ) {f : E → ℝ} (hf_meas : Measurable f) {C₁ C₂ : ℝ}
    (hgrowth : ∀ ξ ∈ S, |f ξ| ≤ C₁ + C₂ * ‖ξ‖) :
    sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall p S (finiteProbMeasure ξHat w) ρ) =
      sInf (wassersteinPowerDualObj p S ξHat w ρ f ''
        {lam : ℝ | 0 ≤ lam ∧
          ∀ i, w i ≠ 0 → BddAbove ((fun ξ ↦ f ξ - lam * dist (ξHat i) ξ ^ p.toReal) '' S)}) := by
  obtain ⟨_, _, _, hleast, heq⟩ :=
    exists_isLeast_wassersteinPowerDualObj_of_pos hp hξ hw hρ hf_meas hgrowth
  exact heq.symm.trans hleast.csInf_eq.symm

/-- **Inf–sup minimization form of strong `p`-Wasserstein duality (`1 ≤ p.toReal`, `0 < ρ`,
measurable linear growth)**. -/
theorem sInf_integral_wassersteinAmbiguityBall_eq_sSup_rpow
    [OpensMeasurableSpace E] [SecondCountableTopology E] {p : ℝ≥0∞} (hp : 1 ≤ p.toReal)
    {S : Set E} {ξHat : κ → E} (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w)
    {ρ : ℝ} (hρ : 0 < ρ) {f : E → ℝ} (hf_meas : Measurable f) {C₁ C₂ : ℝ}
    (hgrowth : ∀ ξ ∈ S, |f ξ| ≤ C₁ + C₂ * ‖ξ‖) :
    sInf ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall p S (finiteProbMeasure ξHat w) ρ) =
      -sInf (wassersteinPowerDualObj p S ξHat w ρ (fun ξ ↦ -f ξ) ''
        {lam : ℝ | 0 ≤ lam ∧
          ∀ i, w i ≠ 0 →
            BddAbove ((fun ξ ↦ -f ξ - lam * dist (ξHat i) ξ ^ p.toReal) '' S)}) := by
  have hsup := sSup_integral_wassersteinAmbiguityBall_eq_sInf_rpow hp hξ hw hρ hf_meas.neg
    fun ξ hξ_mem ↦ by simpa [abs_neg] using hgrowth ξ hξ_mem
  simp only [Pi.neg_apply, sSup_integral_neg_wassersteinBall_eq_neg_sInf] at hsup
  exact neg_eq_iff_eq_neg.mp hsup

end PowerLinearGrowth

/-! ### 4. Worked examples on `ℝ` (`p = 2`) -/

section Witnesses

private lemma quad_complete_square (a : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (ξ : ℝ) :
    ξ - lam * dist a ξ ^ (2 : ℝ) =
      a + 1 / (4 * lam) - lam * (ξ - (a + 1 / (2 * lam))) ^ 2 := by
  rw [Real.dist_eq, Real.rpow_two, sq_abs]; field_simp; ring

private lemma bddAbove_linear_sub_quad_univ (a : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    BddAbove ((fun ξ : ℝ ↦ ξ - lam * dist a ξ ^ (2 : ℝ)) '' Set.univ) :=
  ⟨a + 1 / (4 * lam), by
    rintro _ ⟨ξ, _, rfl⟩
    dsimp only
    rw [quad_complete_square a hlam.ne']
    linarith [mul_nonneg hlam.le (sq_nonneg (ξ - (a + 1 / (2 * lam))))]⟩

private lemma sSup_linear_sub_quad_univ (a : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    sSup ((fun ξ : ℝ ↦ ξ - lam * dist a ξ ^ (2 : ℝ)) '' Set.univ) = a + 1 / (4 * lam) := by
  have hbdd := bddAbove_linear_sub_quad_univ a hlam
  refine le_antisymm (csSup_le ⟨_, ⟨a, Set.mem_univ a, rfl⟩⟩ ?_)
    (le_csSup_of_le hbdd ⟨a + 1 / (2 * lam), Set.mem_univ _, rfl⟩ ?_)
  · rintro _ ⟨ξ, _, rfl⟩
    dsimp only
    rw [quad_complete_square a hlam.ne']
    linarith [mul_nonneg hlam.le (sq_nonneg (ξ - (a + 1 / (2 * lam))))]
  · dsimp only; rw [quad_complete_square a hlam.ne']; simp

private lemma not_bddAbove_linear_sub_nonpos_quad_univ (a : ℝ) {lam : ℝ} (hlam : lam ≤ 0) :
    ¬ BddAbove ((fun ξ : ℝ ↦ ξ - lam * dist a ξ ^ (2 : ℝ)) '' Set.univ) := by
  rintro ⟨M, hM⟩
  have hle := hM ⟨max (|a| + 1) (M + 1), Set.mem_univ _, rfl⟩
  have hneg : 0 ≤ -lam * dist a (max (|a| + 1) (M + 1)) ^ (2 : ℝ) :=
    mul_nonneg (neg_nonneg.mpr hlam) (Real.rpow_nonneg dist_nonneg _)
  linarith [le_max_right (|a| + 1) (M + 1)]

/-- **Quadratic `W₂` strong duality witness on `ℝ`**: for `S = Set.univ`, empirical samples
`![0, 1]` with uniform weights `![1 / 2, 1 / 2]`, `p = 2`, `ρ = 1` (`ε = 1`), and `f ξ = ξ`, the
primal worst-case supremum over the `W₂` ball equals `3 / 2`, matching the
`generalTransportDualObj` minimum attained strictly at `lam★ = 1 / 2 > 0`. -/
theorem transport_duality_quadratic_witness :
    let c : ℝ × ℝ → ℝ := fun z ↦ dist z.1 z.2 ^ (2 : ℝ)
    let ξHat : Fin 2 → ℝ := ![0, 1]
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let f : ℝ → ℝ := fun ξ ↦ ξ
    sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ (finiteProbMeasure ξHat w) 1) =
        3 / 2 ∧
      IsLeast (generalTransportDualObj c Set.univ ξHat w 1 f ''
          {lam : ℝ | 0 ≤ lam ∧
            ∀ i, w i ≠ 0 → BddAbove ((fun ξ ↦ f ξ - lam * c (ξHat i, ξ)) '' Set.univ)})
        (3 / 2) ∧
      generalTransportDualObj c Set.univ ξHat w 1 f (1 / 2) = 3 / 2 := by
  intro c ξHat w f
  have hw : IsWeightVec w := ⟨fun i ↦ by
      fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, w] <;> norm_num,
    by simp [w, Fin.sum_univ_two]; norm_num⟩
  have hw_ne : ∀ i : Fin 2, w i ≠ 0 := fun i ↦ by
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, w] <;> norm_num
  have hp2 : (1 : ℝ) ≤ (2 : ℝ≥0∞).toReal := by rw [ENNReal.toReal_ofNat]; norm_num
  have hdual_eq : ∀ {lam : ℝ}, 0 < lam →
      generalTransportDualObj c Set.univ ξHat w 1 f lam = lam + 1 / (4 * lam) + 1 / 2 :=
    fun {lam} hlam ↦ by
      rw [generalTransportDualObj_apply]
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ξHat, w, c, f, mul_one]
      rw [sSup_linear_sub_quad_univ 0 hlam, sSup_linear_sub_quad_univ 1 hlam]; ring
  have hval : generalTransportDualObj c Set.univ ξHat w 1 f (1 / 2) = 3 / 2 := by
    rw [hdual_eq (by norm_num)]; norm_num
  have hbdd_half : ∀ i, w i ≠ 0 →
      BddAbove ((fun ξ ↦ f ξ - (1 / 2 : ℝ) * c (ξHat i, ξ)) '' Set.univ) := fun i _ ↦
    bddAbove_linear_sub_quad_univ (ξHat i) (by norm_num)
  have hleast : IsLeast (generalTransportDualObj c Set.univ ξHat w 1 f ''
      {lam : ℝ | 0 ≤ lam ∧
        ∀ i, w i ≠ 0 → BddAbove ((fun ξ ↦ f ξ - lam * c (ξHat i, ξ)) '' Set.univ)})
      (3 / 2) := by
    refine ⟨⟨1 / 2, ⟨by norm_num, hbdd_half⟩, hval⟩, ?_⟩
    rintro _ ⟨lam, ⟨hlam0, hlam_bdd⟩, rfl⟩
    have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 fun h0 ↦
      not_bddAbove_linear_sub_nonpos_quad_univ 0 (h0 ▸ le_rfl) (hlam_bdd 0 (hw_ne 0))
    rw [hdual_eq hlam_pos]
    have hsq : 0 ≤ (lam - 1 / 2) ^ 2 / lam := div_nonneg (sq_nonneg _) hlam_pos.le
    have hne : lam ≠ 0 := hlam_pos.ne'
    have hid : lam + 1 / (4 * lam) + 1 / 2 - 3 / 2 = (lam - 1 / 2) ^ 2 / lam := by
      field_simp; ring
    linarith
  have hpow_eq : ∀ lam : ℝ, wassersteinPowerDualObj 2 Set.univ ξHat w 1 f lam =
      generalTransportDualObj c Set.univ ξHat w 1 f lam := fun lam ↦ by
    rw [wassersteinPowerDualObj_def, ENNReal.toReal_ofNat, Real.one_rpow]
  have hmem_half : (1 / 2 : ℝ) ∈ {lam : ℝ | 0 ≤ lam ∧ ∀ i, w i ≠ 0 →
      BddAbove ((fun ξ ↦ f ξ - lam * dist (ξHat i) ξ ^ (2 : ℝ≥0∞).toReal) '' Set.univ)} :=
    ⟨by norm_num, fun i hi ↦ by rw [ENNReal.toReal_ofNat]; exact hbdd_half i hi⟩
  have hlower : ∀ y ∈ wassersteinPowerDualObj 2 Set.univ ξHat w 1 f ''
      {lam : ℝ | 0 ≤ lam ∧ ∀ i, w i ≠ 0 →
        BddAbove ((fun ξ ↦ f ξ - lam * dist (ξHat i) ξ ^ (2 : ℝ≥0∞).toReal) '' Set.univ)},
      (3 / 2 : ℝ) ≤ y := by
    rintro _ ⟨lam, ⟨hlam0, hlam_bdd⟩, rfl⟩
    rw [hpow_eq lam]
    exact hleast.2 ⟨lam, ⟨hlam0, fun i hi ↦ by
      have hi' := hlam_bdd i hi; rwa [ENNReal.toReal_ofNat] at hi'⟩, rfl⟩
  have hprimal : sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ (finiteProbMeasure ξHat w) 1) =
      3 / 2 := by
    rw [sSup_integral_wassersteinAmbiguityBall_eq_sInf_rpow (p := (2 : ℝ≥0∞)) hp2
      (S := Set.univ) (fun _ ↦ Set.mem_univ _) hw zero_lt_one (f := f) measurable_id'
      (C₁ := 0) (C₂ := 1) (fun ξ _ ↦ by dsimp [f]; simp)]
    exact le_antisymm
      ((csInf_le ⟨3 / 2, hlower⟩ ⟨1 / 2, hmem_half, rfl⟩).trans_eq (by rw [hpow_eq, hval]))
      (le_csInf ⟨_, ⟨1 / 2, hmem_half, rfl⟩⟩ hlower)
  exact ⟨hprimal, hleast, hval⟩

/-- **Zero-radius non-attainment and `lam → ∞` witness on `ℝ`**: at `ε = 0` for `p = 2`,
`c (x, y) = dist x y ^ 2`, `S = Set.univ`, `ξHat = ![0]`, `w = ![1]`, and linear objective
`f ξ = ξ`, the primal `W₂` ball collapses to `{δ₀}` with value `0`, the dual infimum is `0`,
every feasible `lam` yields strictly positive dual value `1 / (4 * lam) > 0` (non-attainment), and
`generalTransportDualObj c Set.univ ξHat w 0 f lam → 0` as `lam → ∞`. -/
theorem transport_duality_zero_radius_gap_witness :
    let c : ℝ × ℝ → ℝ := fun z ↦ dist z.1 z.2 ^ (2 : ℝ)
    let ξHat : Fin 1 → ℝ := ![0]
    let w : Fin 1 → ℝ := ![1]
    let f : ℝ → ℝ := fun ξ ↦ ξ
    let D : Set ℝ := {lam : ℝ | 0 ≤ lam ∧
      ∀ i, w i ≠ 0 → BddAbove ((fun ξ ↦ f ξ - lam * c (ξHat i, ξ)) '' Set.univ)}
    sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ (finiteProbMeasure ξHat w) 0) = 0 ∧
      sInf (generalTransportDualObj c Set.univ ξHat w 0 f '' D) = 0 ∧
      (∀ lam ∈ D, 0 < generalTransportDualObj c Set.univ ξHat w 0 f lam) ∧
      Tendsto (generalTransportDualObj c Set.univ ξHat w 0 f) atTop (𝓝 0) := by
  intro c ξHat w f D
  have hw : IsWeightVec w := ⟨fun i ↦ by fin_cases i; simp [w], by simp [w]⟩
  have hprimal : sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ (finiteProbMeasure ξHat w) 0) = 0 := by
    have := isProbabilityMeasure_finiteProbMeasure ξHat hw
    rw [ChanceConstrained.wassersteinAmbiguityBall_zero_eq_singleton 2 Set.univ _ two_ne_zero
      (by simp), Set.image_singleton, csSup_singleton,
      integral_finiteProbMeasure ξHat hw.nonneg f]
    simp [ξHat, w, f]
  have hdual_pos_eq : ∀ {lam : ℝ}, 0 < lam →
      generalTransportDualObj c Set.univ ξHat w 0 f lam = 1 / (4 * lam) := fun {lam} hlam ↦ by
    rw [generalTransportDualObj_apply]
    simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, ξHat, w, c, f, mul_zero,
      zero_add, one_mul]
    rw [sSup_linear_sub_quad_univ 0 hlam, zero_add]
  have hnonatt : ∀ lam ∈ D, 0 < generalTransportDualObj c Set.univ ξHat w 0 f lam := by
    rintro lam hlam
    have hpos : 0 < lam := lt_of_le_of_ne hlam.1 fun h0 ↦
      not_bddAbove_linear_sub_nonpos_quad_univ 0 (h0 ▸ le_rfl) (hlam.2 0 (by simp [w]))
    rw [hdual_pos_eq hpos]
    positivity
  have hD_one : (1 : ℝ) ∈ D := ⟨zero_le_one, fun i _ ↦ by
    simpa [c, ξHat, f] using bddAbove_linear_sub_quad_univ 0 zero_lt_one⟩
  have hlower : ∀ y ∈ generalTransportDualObj c Set.univ ξHat w 0 f '' D, (0 : ℝ) ≤ y := by
    rintro _ ⟨mu, hmu, rfl⟩; exact (hnonatt mu hmu).le
  have hdual_inf : sInf (generalTransportDualObj c Set.univ ξHat w 0 f '' D) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_)
      (le_csInf ⟨_, ⟨1, hD_one, rfl⟩⟩ hlower)
    let lam : ℝ := 1 / (4 * η)
    have hlam_pos : 0 < lam := by positivity
    have hlam_D : lam ∈ D := ⟨hlam_pos.le, fun i _ ↦ by
      simpa [c, ξHat, f] using bddAbove_linear_sub_quad_univ 0 hlam_pos⟩
    have hval_le : generalTransportDualObj c Set.univ ξHat w 0 f lam ≤ 0 + η := by
      rw [hdual_pos_eq hlam_pos, zero_add]
      have : η ≠ 0 := hη.ne'; exact (show 1 / (4 * lam) = η by dsimp [lam]; field_simp).le
    exact (csInf_le ⟨0, hlower⟩ ⟨lam, hlam_D, rfl⟩).trans hval_le
  have htend : Tendsto (generalTransportDualObj c Set.univ ξHat w 0 f) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 4 by norm_num))).congr'
      (eventually_gt_atTop (0 : ℝ) |>.mono fun lam hlam ↦ by
        dsimp only [Function.comp_apply, id_eq]; rw [hdual_pos_eq hlam, one_div])
  exact ⟨hprimal, hdual_inf, hnonatt, htend⟩

end Witnesses

end Optimization
