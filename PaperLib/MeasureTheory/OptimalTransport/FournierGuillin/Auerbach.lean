module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid

/-!
# Auerbach Sup-Norm Coordinates and Moment–Wasserstein Stability

This module constructs Auerbach sup-norm coordinate equivalences on finite-dimensional real normed
spaces and establishes pushforward exponential-moment and $1$-Wasserstein stability bounds for
metric reductions onto $(\mathrm{Fin}\,p \to \mathbb{R}, \lVert \cdot \rVert_\infty)$:

1. **Auerbach sup-norm linear equivalence**: on any finite-dimensional real normed space $E$ of
   dimension $p = \dim_{\mathbb{R}} E$, `exists_auerbach_supNorm_linearEquiv` constructs a linear
   equivalence $T : E \simeq_{\mathbb{R}} (\mathrm{Fin}\,p \to \mathbb{R})$ satisfying
   $\lVert T x \rVert_\infty \le \lVert x \rVert \le p \lVert T x \rVert_\infty$ for all $x \in E$,
   and `exists_auerbach_lipschitzWith_equiv` records the $1$-Lipschitz forward and $p$-Lipschitz
   inverse bounds.
2. **Pushforward exponential-moment preservation**: `integrable_exp_rpow_norm_map_of_norm_le_mul`,
   `integrable_exp_rpow_norm_map_of_norm_le`, and `integrable_exp_rpow_norm_map` prove that a
   measurable map $T : E \to F$ satisfying $\lVert T x \rVert \le C \lVert x \rVert$ with
   $0 \le C \le 1$ preserves integrability of $\exp(\lVert \cdot \rVert^a)$ ($a \ge 0$) without
   increasing the integral.
3. **Inverse-Lipschitz $1$-Wasserstein stability**:
   `wassersteinEDist_one_le_ofReal_mul_map_of_lipschitz`,
   `toReal_wassersteinEDist_one_le_mul_map_of_lipschitz`,
   `toReal_wassersteinEDist_one_empirical_le_mul_map`, and
   `toReal_wassersteinEDist_one_empirical_le_finrank_mul_map` show that if $T_{\mathrm{inv}} \circ
   T = \mathrm{id}$ with $T_{\mathrm{inv}}$ $C$-Lipschitz, then $W_1(\nu, \mu) \le C\,W_1(T_*\nu,
   T_*\mu)$, specializing to empirical measures and Auerbach coordinates.
4. **Concrete planar Euclidean witness**: `auerbach_plane_witness` instantiates Auerbach
   coordinates on $\mathbb{R}^2$ with the Euclidean norm and checks a unit basis vector.

## Main declarations

- `MeasureTheory.exists_auerbach_supNorm_linearEquiv`,
  `MeasureTheory.exists_auerbach_lipschitzWith_equiv`.
- `MeasureTheory.integrable_exp_rpow_norm_map_of_norm_le_mul`,
  `MeasureTheory.integrable_exp_rpow_norm_map_of_norm_le`,
  `MeasureTheory.integrable_exp_rpow_norm_map`.
- `MeasureTheory.wassersteinEDist_one_le_ofReal_mul_map_of_lipschitz`,
  `MeasureTheory.toReal_wassersteinEDist_one_le_mul_map_of_lipschitz`,
  `MeasureTheory.toReal_wassersteinEDist_one_empirical_le_mul_map`,
  `MeasureTheory.toReal_wassersteinEDist_one_empirical_le_finrank_mul_map`.
- `MeasureTheory.auerbach_plane_witness`.

## References

* Francesco Micheli, Anastasios Tsiamis, John Lygeros, *Data-Driven Distributionally Robust
  System Level Synthesis*, arXiv:2405.18142 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Auerbach Sup-Norm Coordinate Equivalence -/

section AuerbachSupNorm

/-- **Auerbach's theorem in sup-norm coordinates.** Every finite-dimensional real normed space $E$
of dimension $p = \dim_{\mathbb{R}} E$ admits a linear equivalence
$T : E \simeq_{\mathbb{R}} (\mathrm{Fin}\,p \to \mathbb{R})$ onto $\mathbb{R}^p$ equipped with the
supremum norm such that $\lVert T x \rVert_\infty \le \lVert x \rVert \le p \lVert T x
\rVert_\infty$ for every $x \in E$. -/
theorem exists_auerbach_supNorm_linearEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ T : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ),
      ∀ x : E, ‖T x‖ ≤ ‖x‖ ∧ ‖x‖ ≤ (Module.finrank ℝ E : ℝ) * ‖T x‖ := by
  set p : ℕ := Module.finrank ℝ E
  obtain ⟨e, he⟩ := TauCeti.exists_isMaxVolumeEllipsoid (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin p)) (F := E) finrank_euclideanSpace_fin
  rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
  · refine ⟨e.symm.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)), fun x ↦ ?_⟩
    have : Subsingleton E := Module.finrank_zero_iff.mp hp0
    simp [Subsingleton.elim x 0]
  · have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hp_pos)
    have hnorm_e : ‖(e : EuclideanSpace ℝ (Fin p) →L[ℝ] E)‖ ≤ 1 := he.norm_le_one
    have hnorm_symm : ‖(e.symm : E →L[ℝ] EuclideanSpace ℝ (Fin p))‖ ≤ Real.sqrt (p : ℝ) := by
      simpa [finrank_euclideanSpace_fin] using he.norm_symm_le_sqrt_finrank
    let c : ℝ := (Real.sqrt (p : ℝ))⁻¹
    have hc_pos : 0 < c := inv_pos.2 hsqrt_pos
    let T : E ≃ₗ[ℝ] (Fin p → ℝ) :=
      { toFun := fun x ↦ c • (e.symm x).ofLp
        invFun := fun v ↦ e (WithLp.toLp 2 (Real.sqrt (p : ℝ) • v))
        map_add' := fun x y ↦ by simp [smul_add]
        map_smul' := fun r x ↦ by
          change c • (e.symm (r • x)).ofLp = r • (c • (e.symm x).ofLp)
          rw [map_smul, WithLp.ofLp_smul, smul_comm]
        left_inv := fun x ↦ by
          change e (WithLp.toLp 2 (Real.sqrt (p : ℝ) • (c • (e.symm x).ofLp))) = x
          rw [smul_smul, mul_inv_cancel₀ hsqrt_pos.ne', one_smul, WithLp.toLp_ofLp,
            e.apply_symm_apply]
        right_inv := fun v ↦ by
          change c • (e.symm (e (WithLp.toLp 2 (Real.sqrt (p : ℝ) • v)))).ofLp = v
          rw [e.symm_apply_apply, WithLp.ofLp_toLp, smul_smul, inv_mul_cancel₀ hsqrt_pos.ne',
            one_smul] }
    refine ⟨T, fun x ↦ ⟨?_, ?_⟩⟩
    · have hpi_le : ‖(e.symm x).ofLp‖ ≤ ‖e.symm x‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ PiLp.norm_apply_le (e.symm x) i
      have hsymm_le : ‖e.symm x‖ ≤ Real.sqrt (p : ℝ) * ‖x‖ :=
        ((e.symm : E →L[ℝ] EuclideanSpace ℝ (Fin p)).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right hnorm_symm (norm_nonneg x))
      calc ‖T x‖
          = c * ‖(e.symm x).ofLp‖ := by
              change ‖c • (e.symm x).ofLp‖ = c * ‖(e.symm x).ofLp‖
              rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
        _ ≤ c * (Real.sqrt (p : ℝ) * ‖x‖) :=
              mul_le_mul_of_nonneg_left (hpi_le.trans hsymm_le) hc_pos.le
        _ = ‖x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
    · have hx_le : ‖x‖ ≤ ‖e.symm x‖ := by
        simpa using ((e : EuclideanSpace ℝ (Fin p) →L[ℝ] E).le_opNorm (e.symm x)).trans
          (mul_le_mul_of_nonneg_right hnorm_e (norm_nonneg _))
      have hl2_le : ‖e.symm x‖ ≤ Real.sqrt (p : ℝ) * ‖(e.symm x).ofLp‖ := by
        have hsq : ‖e.symm x‖ ^ 2 ≤ (Real.sqrt (p : ℝ) * ‖(e.symm x).ofLp‖) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
          calc ∑ i : Fin p, ‖(e.symm x) i‖ ^ 2
              ≤ ∑ _i : Fin p, ‖(e.symm x).ofLp‖ ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
                  (norm_le_pi_norm (e.symm x).ofLp i) 2
            _ = (p : ℝ) * ‖(e.symm x).ofLp‖ ^ 2 := by
                simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact le_of_sq_le_sq hsq (mul_nonneg hsqrt_pos.le (norm_nonneg _))
      have hT_norm : ‖T x‖ = c * ‖(e.symm x).ofLp‖ := by
        change ‖c • (e.symm x).ofLp‖ = c * ‖(e.symm x).ofLp‖
        rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
      have hpc : (p : ℝ) * c = Real.sqrt (p : ℝ) := by
        calc (p : ℝ) * c
            = Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) * (Real.sqrt (p : ℝ))⁻¹ := by
                rw [Real.mul_self_sqrt (Nat.cast_nonneg p)]
          _ = Real.sqrt (p : ℝ) := by rw [mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
      calc ‖x‖
          ≤ Real.sqrt (p : ℝ) * ‖(e.symm x).ofLp‖ := hx_le.trans hl2_le
        _ = (p : ℝ) * (c * ‖(e.symm x).ofLp‖) := by rw [← mul_assoc, hpc]
        _ = (p : ℝ) * ‖T x‖ := by rw [hT_norm]

/-- Lipschitz formulation of `exists_auerbach_supNorm_linearEquiv`: the Auerbach coordinate map
$T : E \simeq_{\mathbb{R}} (\mathrm{Fin}\,p \to \mathbb{R})$ is $1$-Lipschitz and its inverse
$T^{-1}$ is $p$-Lipschitz for $p = \dim_{\mathbb{R}} E$. -/
theorem exists_auerbach_lipschitzWith_equiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ T : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ),
      LipschitzWith 1 T ∧
        LipschitzWith (Module.finrank ℝ E : ℝ≥0) T.symm := by
  obtain ⟨T, hT⟩ := exists_auerbach_supNorm_linearEquiv (E := E)
  refine ⟨T, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    simpa using (hT (x - y)).1
  · refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have h := (hT (T.symm (u - v))).2
    rw [T.apply_symm_apply] at h
    simpa using h

end AuerbachSupNorm

/-! ### Pushforward Exponential-Moment Bounds -/

section PushforwardMoments

/-- If a measurable map $T : E \to F$ satisfies $\lVert T x \rVert \le C \lVert x \rVert$ and
$\exp((C \lVert x \rVert)^a)$ is $\mu$-integrable for $a \ge 0$, then $\exp(\lVert y \rVert^a)$ is
integrable against the pushforward $\mu_* = T_* \mu$ with integral bounded by
$\int_E \exp((C \lVert x \rVert)^a)\,d\mu(x)$. -/
theorem integrable_exp_rpow_norm_map_of_norm_le_mul
    {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {μ : Measure E} {T : E → F} (hT : Measurable T) {C a : ℝ}
    (ha : 0 ≤ a) (hnorm : ∀ x : E, ‖T x‖ ≤ C * ‖x‖)
    (hint : Integrable (fun x : E ↦ Real.exp ((C * ‖x‖) ^ a)) μ) :
    Integrable (fun y : F ↦ Real.exp (‖y‖ ^ a)) (μ.map T) ∧
      ∫ y : F, Real.exp (‖y‖ ^ a) ∂(μ.map T) ≤
        ∫ x : E, Real.exp ((C * ‖x‖) ^ a) ∂μ := by
  have hmeasF : Measurable fun y : F ↦ Real.exp (‖y‖ ^ a) := by fun_prop
  have hmeas_comp : Measurable fun x : E ↦ Real.exp (‖T x‖ ^ a) := hmeasF.comp hT
  have hpoint : ∀ x : E, Real.exp (‖T x‖ ^ a) ≤ Real.exp ((C * ‖x‖) ^ a) := fun x ↦
    Real.exp_le_exp.2 (Real.rpow_le_rpow (norm_nonneg _) (hnorm x) ha)
  have hint_comp : Integrable (fun x : E ↦ Real.exp (‖T x‖ ^ a)) μ := by
    refine hint.mono' hmeas_comp.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hpoint x
  refine ⟨(integrable_map_measure hmeasF.aestronglyMeasurable hT.aemeasurable).2 hint_comp, ?_⟩
  rw [integral_map hT.aemeasurable hmeasF.aestronglyMeasurable]
  exact integral_mono hint_comp hint hpoint

/-- Contraction pushforward of stretched exponential moments: if $T : E \to F$ is measurable with
$\lVert T x \rVert \le C \lVert x \rVert$ for $0 \le C \le 1$ and $a \ge 0$, then
$\mu$-integrability of $\exp(\lVert x \rVert^a)$ implies $(T_* \mu)$-integrability of
$\exp(\lVert y \rVert^a)$ and
$\int_F \exp(\lVert y \rVert^a)\,d(T_* \mu)(y) \le \int_E \exp(\lVert x \rVert^a)\,d\mu(x)$. -/
theorem integrable_exp_rpow_norm_map_of_norm_le
    {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {μ : Measure E} {T : E → F} (hT : Measurable T) {C a : ℝ}
    (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (ha : 0 ≤ a)
    (hnorm : ∀ x : E, ‖T x‖ ≤ C * ‖x‖)
    (hint : Integrable (fun x : E ↦ Real.exp (‖x‖ ^ a)) μ) :
    Integrable (fun y : F ↦ Real.exp (‖y‖ ^ a)) (μ.map T) ∧
      ∫ y : F, Real.exp (‖y‖ ^ a) ∂(μ.map T) ≤
        ∫ x : E, Real.exp (‖x‖ ^ a) ∂μ := by
  have hmeasC : Measurable fun x : E ↦ Real.exp ((C * ‖x‖) ^ a) := by fun_prop
  have hpointC : ∀ x : E, Real.exp ((C * ‖x‖) ^ a) ≤ Real.exp (‖x‖ ^ a) := fun x ↦
    Real.exp_le_exp.2 (Real.rpow_le_rpow (mul_nonneg hC0 (norm_nonneg x))
      (by nlinarith [norm_nonneg x]) ha)
  have hintC : Integrable (fun x : E ↦ Real.exp ((C * ‖x‖) ^ a)) μ := by
    refine hint.mono' hmeasC.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hpointC x
  obtain ⟨hintF, hleC⟩ :=
    integrable_exp_rpow_norm_map_of_norm_le_mul hT ha hnorm hintC
  exact ⟨hintF, hleC.trans (integral_mono hintC hint hpointC)⟩

/-- Unit-contraction specialization ($C = 1$) of `integrable_exp_rpow_norm_map_of_norm_le` for
maps satisfying $\lVert T x \rVert \le \lVert x \rVert$. -/
theorem integrable_exp_rpow_norm_map
    {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {μ : Measure E} {T : E → F} (hT : Measurable T) {a : ℝ} (ha : 0 ≤ a)
    (hnorm : ∀ x : E, ‖T x‖ ≤ ‖x‖)
    (hint : Integrable (fun x : E ↦ Real.exp (‖x‖ ^ a)) μ) :
    Integrable (fun y : F ↦ Real.exp (‖y‖ ^ a)) (μ.map T) ∧
      ∫ y : F, Real.exp (‖y‖ ^ a) ∂(μ.map T) ≤
        ∫ x : E, Real.exp (‖x‖ ^ a) ∂μ :=
  integrable_exp_rpow_norm_map_of_norm_le hT zero_le_one le_rfl ha
    (fun x ↦ by simpa using hnorm x) hint

end PushforwardMoments

/-! ### Inverse-Lipschitz $1$-Wasserstein Stability -/

section WassersteinStability

/-- Extended $1$-Wasserstein stability under a measurable map $T : E \to F$ admitting a
$C$-Lipschitz measurable left inverse $T_{\mathrm{inv}} : F \to E$ whenever $(T_* \nu, T_* \mu)$
admits a coupling: pushing couplings forward along $T_{\mathrm{inv}} \times T_{\mathrm{inv}}$
yields $W_1(\nu, \mu) \le C\,W_1(T_* \nu, T_* \mu)$ in $\mathbb{R}_{\ge 0} \cup \{\infty\}$. -/
theorem wassersteinEDist_one_le_ofReal_mul_map_of_lipschitz
    {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F]
    (hdE : Measurable fun z : E × E ↦ edist z.1 z.2)
    (hdF : Measurable fun w : F × F ↦ edist w.1 w.2)
    {T : E → F} (hT : Measurable T)
    {T_inv : F → E} (hT_inv : Measurable T_inv)
    {C : ℝ} (hC : 0 ≤ C) (hLip : LipschitzWith (Real.toNNReal C) T_inv)
    (hleft : ∀ x : E, T_inv (T x) = x)
    {ν μ : Measure E}
    (hcoup : ∃ π, TauCeti.IsCoupling π (ν.map T) (μ.map T)) :
    TauCeti.wassersteinEDist 1 ν μ ≤
      ENNReal.ofReal C * TauCeti.wassersteinEDist 1 (ν.map T) (μ.map T) := by
  have hC_coe : (Real.toNNReal C : ℝ≥0∞) = ENNReal.ofReal C := by
    simp [ENNReal.ofReal, Real.toNNReal]
  have hinv_map (ρ : Measure E) : (ρ.map T).map T_inv = ρ := by
    rw [Measure.map_map hT_inv hT]
    have hcomp : T_inv ∘ T = id := funext hleft
    rw [hcomp, Measure.map_id]
  have hstep : ∀ (π : Measure (F × F)),
      TauCeti.IsCoupling π (ν.map T) (μ.map T) →
        TauCeti.wassersteinEDist 1 ν μ ≤
          ENNReal.ofReal C * eLpNorm (fun w : F × F ↦ edist w.1 w.2) 1 π := by
    intro π hπ
    have hπ' : TauCeti.IsCoupling (π.map (Prod.map T_inv T_inv)) ν μ := by
      simpa only [hinv_map ν, hinv_map μ] using hπ.map hT_inv hT_inv
    refine (TauCeti.wassersteinEDist_le hπ' 1).trans ?_
    rw [eLpNorm_map_measure hdE.aestronglyMeasurable (hT_inv.prodMap hT_inv).aemeasurable,
      eLpNorm_one_eq_lintegral_eNorm
        (hdE.comp (hT_inv.prodMap hT_inv)).aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hdF.aestronglyMeasurable]
    simp only [eNorm_eq_self, Function.comp_apply]
    rw [← lintegral_const_mul _ hdF]
    refine lintegral_mono fun w ↦ ?_
    calc edist (T_inv w.1) (T_inv w.2)
        ≤ (Real.toNNReal C : ℝ≥0∞) * edist w.1 w.2 := hLip.edist_le_mul w.1 w.2
      _ = ENNReal.ofReal C * edist w.1 w.2 := by rw [hC_coe]
  by_cases hC0 : C = 0
  · obtain ⟨π, hπ⟩ := hcoup
    have h0 := hstep π hπ
    simpa [hC0] using h0
  · have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hof_ne_zero : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.2 hC_pos).ne'
    have hof_ne_top : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
    have hcancel : ENNReal.ofReal C *
        ((ENNReal.ofReal C)⁻¹ * TauCeti.wassersteinEDist 1 ν μ) =
        TauCeti.wassersteinEDist 1 ν μ := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hof_ne_zero hof_ne_top, one_mul]
    rw [← hcancel, ENNReal.mul_le_mul_iff_right hof_ne_zero hof_ne_top]
    refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
    rw [← ENNReal.mul_le_mul_iff_right hof_ne_zero hof_ne_top,
      ← mul_assoc, ENNReal.mul_inv_cancel hof_ne_zero hof_ne_top, one_mul]
    exact hstep π hπ

/-- Real-valued $1$-Wasserstein stability under a measurable map $T : E \to F$ admitting a
$C$-Lipschitz measurable left inverse $T_{\mathrm{inv}} : F \to E$ whenever the pushforward
Wasserstein distance is finite. -/
theorem toReal_wassersteinEDist_one_le_mul_map_of_lipschitz
    {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F]
    (hdE : Measurable fun z : E × E ↦ edist z.1 z.2)
    (hdF : Measurable fun w : F × F ↦ edist w.1 w.2)
    {T : E → F} (hT : Measurable T)
    {T_inv : F → E} (hT_inv : Measurable T_inv)
    {C : ℝ} (hC : 0 ≤ C) (hLip : LipschitzWith (Real.toNNReal C) T_inv)
    (hleft : ∀ x : E, T_inv (T x) = x)
    {ν μ : Measure E}
    (hfin : TauCeti.wassersteinEDist 1 (ν.map T) (μ.map T) ≠ ⊤) :
    (TauCeti.wassersteinEDist 1 ν μ).toReal ≤
      C * (TauCeti.wassersteinEDist 1 (ν.map T) (μ.map T)).toReal := by
  have hcoup : ∃ π, TauCeti.IsCoupling π (ν.map T) (μ.map T) :=
    TauCeti.exists_isCoupling_of_wassersteinEDist_ne_top hfin
  have hmul_ne_top :
      ENNReal.ofReal C * TauCeti.wassersteinEDist 1 (ν.map T) (μ.map T) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hle := ENNReal.toReal_mono hmul_ne_top
    (wassersteinEDist_one_le_ofReal_mul_map_of_lipschitz hdE hdF hT hT_inv hC hLip hleft hcoup)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hle

private lemma hasFiniteMoment_one_empiricalMeasureOfFintype
    {F : Type*} [PseudoMetricSpace F] [MeasurableSpace F]
    (hdF : Measurable fun w : F × F ↦ edist w.1 w.2)
    {κ : Type*} [Fintype κ] [Nonempty κ] (y : κ → F) :
    TauCeti.HasFiniteMoment 1
      (TauCeti.Probability.empiricalMeasureOfFintype y : Measure F) := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  have hsec : Measurable fun z : F ↦ edist (y i₀) z :=
    hdF.comp (measurable_const.prodMk measurable_id)
  have hlt : eLpNorm (fun z : F ↦ edist (y i₀) z) 1
      (TauCeti.Probability.empiricalMeasureOfFintype y : Measure F) < ⊤ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hsec.aestronglyMeasurable]
    simp only [eNorm_eq_self]
    rw [TauCeti.Probability.lintegral_empiricalMeasureOfFintype hsec]
    exact ENNReal.mul_lt_top
      (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (Fintype.card_pos (α := κ)).ne')).lt_top
      (ENNReal.sum_lt_top.2 fun i _ ↦ edist_lt_top (y i₀) (y i))
  exact TauCeti.hasFiniteMoment_def.2 ⟨y i₀, (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 hlt⟩

/-- Empirical $1$-Wasserstein stability under an injective map $T : E \to F$ with a
$C$-Lipschitz measurable left inverse $T_{\mathrm{inv}}$: for any probability measure $\mu$ on $E$
whose pushforward $T_* \mu$ has finite first moment and any nonempty finite sample
$x : \kappa \to E$,
$$W_1(\mu, \hat{\mu}_x) \le C\,W_1(T_* \mu, \widehat{(T \circ x)}).$$ -/
theorem toReal_wassersteinEDist_one_empirical_le_mul_map
    {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F]
    (hdE : Measurable fun z : E × E ↦ edist z.1 z.2)
    (hdF : Measurable fun w : F × F ↦ edist w.1 w.2)
    {T : E → F} (hT : Measurable T)
    {T_inv : F → E} (hT_inv : Measurable T_inv)
    {C : ℝ} (hC : 0 ≤ C) (hLip : LipschitzWith (Real.toNNReal C) T_inv)
    (hleft : ∀ x : E, T_inv (T x) = x)
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμT : TauCeti.HasFiniteMoment 1 (μ.map T))
    {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → E) :
    (TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)).toReal ≤
      C * (TauCeti.wassersteinEDist 1 (μ.map T)
        (TauCeti.Probability.empiricalMeasureOfFintype (T ∘ x) : Measure F)).toReal := by
  let ν : Measure E := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)
  have hmap_ν : ν.map T = (TauCeti.Probability.empiricalMeasureOfFintype (T ∘ x) : Measure F) := by
    have h := congrArg (fun p : ProbabilityMeasure F ↦ (p : Measure F))
      (TauCeti.Probability.map_empiricalMeasureOfFintype hT x)
    simpa [ν] using h
  have hfin : TauCeti.wassersteinEDist 1 (μ.map T) (ν.map T) ≠ ⊤ := by
    rw [hmap_ν]
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      hdF hμT).1 (hasFiniteMoment_one_empiricalMeasureOfFintype hdF (T ∘ x))
  have hcomm_left : TauCeti.wassersteinEDist 1 μ ν = TauCeti.wassersteinEDist 1 ν μ :=
    TauCeti.wassersteinEDist_comm hdE 1 μ ν
  have hcomm_right : TauCeti.wassersteinEDist 1 (μ.map T) (ν.map T) =
      TauCeti.wassersteinEDist 1 (ν.map T) (μ.map T) :=
    TauCeti.wassersteinEDist_comm hdF 1 (μ.map T) (ν.map T)
  have hfin_symm : TauCeti.wassersteinEDist 1 (ν.map T) (μ.map T) ≠ ⊤ := by
    rwa [← hcomm_right]
  rw [hcomm_left, ← hmap_ν, hcomm_right]
  exact toReal_wassersteinEDist_one_le_mul_map_of_lipschitz
    hdE hdF hT hT_inv hC hLip hleft hfin_symm

/-- Auerbach coordinate reduction of empirical $1$-Wasserstein distance on any finite-dimensional
real normed space $E$ of dimension $p = \dim_{\mathbb{R}} E$: there exists a linear equivalence
$T : E \simeq_{\mathbb{R}} (\mathrm{Fin}\,p \to \mathbb{R})$ such that $\lVert T x \rVert_\infty
\le \lVert x \rVert$ and $W_1(\mu, \hat{\mu}_x) \le p\,W_1(T_* \mu, \widehat{(T \circ x)})$ for
every probability measure $\mu$ of finite first moment. -/
theorem toReal_wassersteinEDist_one_empirical_le_finrank_mul_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ T : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ),
      (∀ x : E, ‖T x‖ ≤ ‖x‖) ∧
        ∀ {μ : Measure E} [IsProbabilityMeasure μ],
          TauCeti.HasFiniteMoment 1 (μ.map T) →
            ∀ {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → E),
              (TauCeti.wassersteinEDist 1 μ
                (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)).toReal ≤
                (Module.finrank ℝ E : ℝ) *
                  (TauCeti.wassersteinEDist 1 (μ.map T)
                    (TauCeti.Probability.empiricalMeasureOfFintype
                      (T ∘ x) : Measure (Fin (Module.finrank ℝ E) → ℝ))).toReal := by
  obtain ⟨T, hLipT, hLipSymm⟩ := exists_auerbach_lipschitzWith_equiv (E := E)
  have hT_meas : Measurable T := hLipT.continuous.measurable
  have hSymm_meas : Measurable T.symm := hLipSymm.continuous.measurable
  have hLipSymm' : LipschitzWith (Real.toNNReal (Module.finrank ℝ E : ℝ)) T.symm := by
    simpa [Real.toNNReal_natCast] using hLipSymm
  refine ⟨T, ?_, ?_⟩
  · intro x
    have h := hLipT.dist_le_mul x 0
    simpa using h
  · intro μ _ hμT κ _ _ x
    exact toReal_wassersteinEDist_one_empirical_le_mul_map
      measurable_edist measurable_edist hT_meas hSymm_meas
      (Nat.cast_nonneg _) hLipSymm' T.symm_apply_apply hμT x

end WassersteinStability

/-! ### Concrete Non-Vacuity Witness on $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$ -/

section Witness

/-- Joint non-vacuity witness on the Euclidean plane $\mathbb{R}^2$:
`Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2`, `exists_auerbach_supNorm_linearEquiv` produces
an Auerbach equivalence $T$ satisfying $\lVert T x \rVert_\infty \le \lVert x \rVert_2 \le
2 \lVert T x \rVert_\infty$, and at the unit vector $e_0$ we have
$\lVert e_0 \rVert_2 = 1$, $\lVert T e_0 \rVert_\infty \le 1$, and
$1 \le 2 \lVert T e_0 \rVert_\infty$. -/
theorem auerbach_plane_witness :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      ∃ T : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ]
          (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ),
        (∀ x : EuclideanSpace ℝ (Fin 2), ‖T x‖ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * ‖T x‖) ∧
          let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
          ‖x₀‖ = 1 ∧ ‖T x₀‖ ≤ 1 ∧ 1 ≤ 2 * ‖T x₀‖ := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨T, hT⟩ := exists_auerbach_supNorm_linearEquiv (E := EuclideanSpace ℝ (Fin 2))
  refine ⟨hfin, T, ?_, ?_⟩
  · intro x
    simpa [hfin] using hT x
  · intro x₀
    have hx₀ : ‖x₀‖ = 1 := by
      simp [x₀, PiLp.norm_single]
    obtain ⟨h1, h2⟩ := hT x₀
    have hfin2 : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by
      exact_mod_cast hfin
    rw [hx₀] at h1 h2
    rw [hfin2] at h2
    exact ⟨hx₀, h1, h2⟩

end Witness

end MeasureTheory
