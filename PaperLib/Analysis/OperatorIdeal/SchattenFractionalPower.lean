module

public import PaperLib.Analysis.OperatorIdeal.QuasiSchatten
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.InnerProductSpace.Modulus

import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Eigenvector
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Topology.Order.DecreasingRearrangement

/-!
# Fractional Powers of the Operator Modulus and Schatten Class Rescaling

Establishes the singular-value and Schatten-class rescaling identities for positive real powers
$|T|^\alpha$ ($\alpha > 0$) of the modulus $|T| = (T^* T)^{1/2}$ of a compact bounded linear
operator $T : E \to F$ between Hilbert spaces:

1. **Compactness invariance and descent under the modulus:** $|T|$ is compact if and only if
   $T$ is compact (`ContinuousLinearMap.isCompactOperator_modulus_iff`), and if $|T|^\alpha$ is
   compact for some $\alpha > 0$, then $T$ is compact
   (`ContinuousLinearMap.isCompactOperator_of_isCompactOperator_modulus_rpow`).
2. **Eigenvector action of fractional powers:** if $M \ge 0$ satisfies $M x = \mu x$ with
   $\mu \in \mathbb{R}$ and $\alpha > 0$, then $M^\alpha x = \mu^\alpha x$
   (`ContinuousLinearMap.modulus_rpow_apply_of_apply_eq_smul`).
3. **Singular-value power identity:** for every compact operator $T$ and $\alpha > 0$,
   $s_n(|T|^\alpha) = s_n(T)^\alpha$ for all $n \in \mathbb{N}$
   (`ContinuousLinearMap.singularValue_modulus_rpow`).
4. **Schatten rescaling equivalence:** for every compact operator $T$ and $r, t > 0$,
   $\sum_n s_n(|T|^{r/t})^t = \sum_n s_n(T)^r$ in $[0, \infty]$
   (`ContinuousLinearMap.tsum_singularValue_modulus_rpow_eq`), hence
   $T \in \mathcal{S}_r \iff |T|^{r/t} \in \mathcal{S}_t$
   (`ContinuousLinearMap.memSchatten_iff_memSchatten_modulus_rpow`),
   $\|T\|_{\mathcal{S}_r}^r = \||T|^{r/t}\|_{\mathcal{S}_t}^t$
   (`ContinuousLinearMap.schattenQuasiGauge_rpow_eq_modulus_rpow`), and the real-valued power-sum
   identity holds for $T \in \mathcal{S}_r$
   (`ContinuousLinearMap.tsum_singularValue_rpow_eq_of_memSchatten`).
5. **Non-vacuity on $\ell^2(\mathbb{N}, \mathbb{C})$:** exhibits a nonzero compact diagonal
   operator in $\mathcal{S}_1$ whose square-root modulus lies in $\mathcal{S}_2$
   (`lp.exists_ne_zero_memSchatten_modulus_rpow`).

## Main declarations

- `ContinuousLinearMap.isCompactOperator_modulus_iff`
- `ContinuousLinearMap.isCompactOperator_of_isCompactOperator_modulus_rpow`
- `ContinuousLinearMap.modulus_rpow_apply_of_apply_eq_smul`
- `ContinuousLinearMap.singularValue_modulus_rpow`
- `ContinuousLinearMap.tsum_singularValue_modulus_rpow_eq`
- `ContinuousLinearMap.memSchatten_iff_memSchatten_modulus_rpow`
- `ContinuousLinearMap.schattenQuasiGauge_rpow_eq_modulus_rpow`
- `ContinuousLinearMap.tsum_singularValue_rpow_eq_of_memSchatten`
- `lp.exists_ne_zero_memSchatten_modulus_rpow`

## References

* Shyam Swarup Mondal, *Boundedness and Nuclearity of pseudo-differential operators on
  Homogeneous Trees*, arXiv:2111.11685 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Topology
open scoped ENNReal NNReal InnerProductSpace lp

namespace ContinuousLinearMap

section CompactModulus

universe u v

variable {𝕜 : Type*} {E : Type u} {F : Type v} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The modulus $|T| = (T^* T)^{1/2}$ of a bounded linear operator between Hilbert spaces is
compact if and only if $T$ is compact. -/
private theorem isCompactOperator_modulus_iff {T : E →L[𝕜] F} :
    IsCompactOperator T.modulus ↔ IsCompactOperator T := by
  have h : T.modulus.singularValue = T.singularValue := funext T.singularValue_modulus
  rw [isCompactOperator_iff_tendsto_singularValue, isCompactOperator_iff_tendsto_singularValue, h]

end CompactModulus

section FractionalPower

universe u v

variable {𝕜 : Type*} {E : Type u} {F : Type v} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

private theorem norm_cfc_le_of_isSelfAdjoint {f : ℝ → ℝ} {M : E →L[𝕜] E} (_hM : IsSelfAdjoint M)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ t ∈ spectrum ℝ M, |f t| ≤ c) :
    ‖cfc f M‖ ≤ c := by
  by_cases hcont : ContinuousOn f (spectrum ℝ M)
  · have : IsScalarTower ℝ ℝ (E →L[𝕜] E) := inferInstance
    let := InnerProductSpace.rclikeToReal 𝕜 E
    have hrest : ‖(cfc f M).restrictScalars ℝ‖ = ‖cfc f M‖ := by
      rw [← dist_zero_right, ← restrictScalarsStarAlgHom_apply,
        show (0 : E →L[ℝ] E) = restrictScalarsStarAlgHom 𝕜 E 0 by
          rw [restrictScalarsStarAlgHom_apply]; rfl,
        (isometry_restrictScalarsStarAlgHom 𝕜 E).dist_eq, dist_zero_right]
    rw [← hrest, restrictScalars_cfc f M]
    refine norm_cfc_le hc fun t ht ↦ ?_
    rw [spectrum_restrictScalars] at ht
    simpa [Real.norm_eq_abs] using hf t ht
  · rw [cfc_apply_of_not_continuousOn M hcont, norm_zero]
    exact hc

/-- If $|T|^\alpha$ is compact for some $\alpha > 0$, then $T$ is compact. -/
theorem isCompactOperator_of_isCompactOperator_modulus_rpow {T : E →L[𝕜] F} {α : ℝ}
    (hα : 0 < α) (hTc : IsCompactOperator (T.modulus ^ α)) :
    IsCompactOperator T := by
  let B : E →L[𝕜] E := T.modulus ^ α
  have hB_nonneg : 0 ≤ B := CFC.rpow_nonneg
  have hB_sa : IsSelfAdjoint B := IsSelfAdjoint.of_nonneg hB_nonneg
  have hmod_eq : B ^ α⁻¹ = T.modulus := by
    dsimp only [B]
    rw [CFC.rpow_rpow_of_exponent_nonneg T.modulus α α⁻¹ hα.le (inv_nonneg.mpr hα.le)
      (modulus_nonneg T), mul_inv_cancel₀ hα.ne', CFC.rpow_one T.modulus (modulus_nonneg T)]
  have hspec : spectrum ℝ B ⊆ Set.Icc 0 ‖B‖ := by
    intro t ht
    refine ⟨spectrum_nonneg_of_nonneg hB_nonneg ht, ?_⟩
    let := InnerProductSpace.rclikeToReal 𝕜 E
    have hrest_norm : ‖B.restrictScalars ℝ‖ = ‖B‖ := by
      rw [← dist_zero_right, ← restrictScalarsStarAlgHom_apply,
        show (0 : E →L[ℝ] E) = restrictScalarsStarAlgHom 𝕜 E 0 by
          rw [restrictScalarsStarAlgHom_apply]; rfl,
        (isometry_restrictScalarsStarAlgHom 𝕜 E).dist_eq, dist_zero_right]
    have ht_rest : t ∈ spectrum ℝ (B.restrictScalars ℝ) := by
      rwa [spectrum_restrictScalars]
    have hbd : |t| ≤ ‖B.restrictScalars ℝ‖ := by
      simpa [Real.norm_eq_abs] using
        mem_closedBall_zero_iff.mp
          (spectrum.subset_closedBall_norm (B.restrictScalars ℝ) ht_rest)
    exact (le_abs_self t).trans (hbd.trans_eq hrest_norm)
  have hcont_f : ContinuousOn (fun t : ℝ ↦ t ^ α⁻¹) (Set.Icc 0 ‖B‖) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (inv_nonneg.mpr hα.le)
  have happrox : ∀ n : ℕ, ∃ F : E →L[𝕜] E,
      IsCompactOperator F ∧ ‖B ^ α⁻¹ - F‖ ≤ ((n : ℝ) + 1)⁻¹ := by
    intro n
    have hε : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ / 2 := by positivity
    obtain ⟨p, hp⟩ :=
      exists_polynomial_near_of_continuousOn 0 ‖B‖ (fun t : ℝ ↦ t ^ α⁻¹) hcont_f _ hε
    let q : Polynomial ℝ := p - Polynomial.C (p.eval 0)
    have hq_coeff0 : q.coeff 0 = 0 := by simp [q, Polynomial.coeff_zero_eq_eval_zero]
    have hq_mul : q = q.divX * Polynomial.X := by
      simpa [hq_coeff0] using (Polynomial.divX_mul_X_add q).symm
    let F : E →L[𝕜] E := cfc (fun t : ℝ ↦ q.eval t) B
    have hF_eq : F = (cfc (fun t : ℝ ↦ q.divX.eval t) B).comp B := by
      have heval : (fun t : ℝ ↦ q.eval t) = fun t ↦ q.divX.eval t * t := by
        ext t
        conv_lhs => rw [hq_mul, Polynomial.eval_mul, Polynomial.eval_X]
      dsimp only [F]
      rw [heval, cfc_mul (fun t : ℝ ↦ q.divX.eval t) (fun t ↦ t) B
        q.divX.continuous.continuousOn continuousOn_id, cfc_id' ℝ B]
      rfl
    have hF_compact : IsCompactOperator F := by
      rw [hF_eq]
      exact hTc.clm_comp (cfc (fun t : ℝ ↦ q.divX.eval t) B)
    have hnorm : ‖B ^ α⁻¹ - F‖ ≤ ((n : ℝ) + 1)⁻¹ := by
      rw [CFC.rpow_eq_cfc_real hB_nonneg]
      dsimp only [F]
      rw [← cfc_sub (fun t : ℝ ↦ t ^ α⁻¹) (fun t : ℝ ↦ q.eval t) B
        (hcont_f.mono hspec) q.continuous.continuousOn]
      refine norm_cfc_le_of_isSelfAdjoint hB_sa (by positivity) fun t ht ↦ ?_
      have ht_icc := hspec ht
      have hp0 := hp 0 ⟨le_rfl, norm_nonneg B⟩
      have hpt := hp t ht_icc
      rw [Real.zero_rpow (inv_ne_zero hα.ne'), sub_zero] at hp0
      have hdiff : t ^ α⁻¹ - q.eval t = (t ^ α⁻¹ - p.eval t) + p.eval 0 := by
        simp only [q, Polynomial.eval_sub, Polynomial.eval_C]; ring
      rw [hdiff]
      calc |t ^ α⁻¹ - p.eval t + p.eval 0|
          ≤ |t ^ α⁻¹ - p.eval t| + |p.eval 0| := abs_add_le _ _
        _ = |p.eval t - t ^ α⁻¹| + |p.eval 0| := by rw [abs_sub_comm]
        _ ≤ ((n : ℝ) + 1)⁻¹ / 2 + ((n : ℝ) + 1)⁻¹ / 2 := add_le_add hpt.le hp0.le
        _ = ((n : ℝ) + 1)⁻¹ := add_halves _
    exact ⟨F, hF_compact, hnorm⟩
  choose F hF_compact hF_norm using happrox
  have hF_tendsto : Tendsto F atTop (𝓝 (B ^ α⁻¹)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [norm_sub_rev, one_div] using hF_norm n
  have hmod_compact : IsCompactOperator T.modulus := by
    rw [← hmod_eq]
    exact isCompactOperator_of_tendsto hF_tendsto (Eventually.of_forall hF_compact)
  exact isCompactOperator_modulus_iff.mp hmod_compact

private theorem cfc_apply_of_apply_eq_smul_of_continuousOn {f : ℝ → ℝ} {M : E →L[𝕜] E}
    (hM : IsSelfAdjoint M) (hf : ContinuousOn f (spectrum ℝ M)) {x : E} {μ : ℝ}
    (hx : M x = (μ : 𝕜) • x) :
    cfc f M x = (f μ : 𝕜) • x := by
  have halg (r : ℝ) : algebraMap ℝ (E →L[𝕜] E) r • x = (r : 𝕜) • x := by
    rw [ContinuousLinearMap.smul_def, IsScalarTower.algebraMap_apply ℝ 𝕜 (E →L[𝕜] E),
      algebraMap_apply, RCLike.algebraMap_eq_ofReal]
  have hx' : M • x = algebraMap ℝ (E →L[𝕜] E) μ • x := by
    rw [halg]; exact hx
  refine eq_of_sub_eq_zero (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  rw [zero_add]
  by_cases hx0 : x = 0
  · simp [hx0, hε.le]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hμ_mem : μ ∈ spectrum ℝ M := by
    have hev : Module.End.HasEigenvalue (M : Module.End 𝕜 E) (μ : 𝕜) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨by
        rw [Module.End.mem_eigenspace_iff]
        exact hx, hx0⟩
    have hsp : (μ : 𝕜) ∈ spectrum 𝕜 (M : Module.End 𝕜 E) := hev.mem_spectrum
    rw [← ContinuousLinearMap.spectrum_eq, ← RCLike.algebraMap_eq_ofReal] at hsp
    exact (spectrum.algebraMap_mem_iff 𝕜 (a := M)).mp hsp
  obtain ⟨δ, hδ, hδ_bound⟩ :=
    Metric.continuousOn_iff.mp hf μ hμ_mem (ε / ‖x‖) (div_pos hε hx_pos)
  let χ : ℝ → ℝ := fun t ↦ max 0 (min 1 ((|t - μ| - δ / 2) / (δ / 2)))
  have hχ_cont : Continuous χ := by fun_prop
  have hχ_nonneg (t : ℝ) : 0 ≤ χ t := le_max_left _ _
  have hχ_le_one (t : ℝ) : χ t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hχ_zero {t : ℝ} (ht : |t - μ| ≤ δ / 2) : χ t = 0 := by
    dsimp only [χ]
    refine max_eq_left (min_le_of_right_le ?_)
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by linarith)
  have hχ_one {t : ℝ} (ht : δ ≤ |t - μ|) : χ t = 1 := by
    dsimp only [χ]
    have h1 : 1 ≤ (|t - μ| - δ / 2) / (δ / 2) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    rw [min_eq_left h1, max_eq_right zero_le_one]
  let g : ℝ → ℝ := fun t ↦ χ t * (f t - f μ)
  have hg_cont : ContinuousOn g (spectrum ℝ M) :=
    hχ_cont.continuousOn.mul (hf.sub continuousOn_const)
  have hgμ : g μ = 0 := by simp [g]
  have hquot_cont : ContinuousOn (fun t ↦ (g t - g μ) / (t - μ)) (spectrum ℝ M) := by
    have hsub : ContinuousOn (fun t ↦ (g t - g μ) / (t - μ)) (spectrum ℝ M) ↔
        ∀ t ∈ spectrum ℝ M, ContinuousWithinAt (fun s ↦ (g s - g μ) / (s - μ))
          (spectrum ℝ M) t := Iff.rfl
    rw [hsub]
    intro t ht
    by_cases htμ : |t - μ| < δ / 2
    · have hev : ∀ᶠ s in 𝓝[spectrum ℝ M] t, (g s - g μ) / (s - μ) = 0 := by
        have hopen : IsOpen {s : ℝ | |s - μ| < δ / 2} :=
          isOpen_lt (by fun_prop) continuous_const
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds htμ)] with s hs
        have hgs : g s = 0 := by simp [g, hχ_zero hs.le]
        simp [hgs, hgμ]
      exact (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq hev
        (by simp [g, hχ_zero htμ.le, hgμ])
    · have ht_ne : t ≠ μ := by
        rintro rfl
        simp at htμ
        linarith
      have hnum : ContinuousWithinAt (fun s ↦ g s - g μ) (spectrum ℝ M) t :=
        (hg_cont t ht).sub continuousWithinAt_const
      have hden : ContinuousWithinAt (fun s ↦ s - μ) (spectrum ℝ M) t :=
        continuousWithinAt_id.sub continuousWithinAt_const
      exact hnum.div hden (sub_ne_zero.mpr ht_ne)
  have hgx : cfc g M x = 0 := by
    have h := TauCeti.cfc_smul_of_smul_eq_algebraMap_smul g hx' hquot_cont hM
    simpa [hgμ] using h
  have hdiff_eq : cfc f M x - (f μ : 𝕜) • x =
      (cfc (fun t ↦ f t - f μ - g t) M) x := by
    have h1 : cfc (fun t ↦ f t - f μ) M = cfc f M - algebraMap ℝ (E →L[𝕜] E) (f μ) := by
      rw [cfc_sub f (fun _ ↦ f μ) M hf continuousOn_const, cfc_const (f μ) M]
    have h2 : cfc (fun t ↦ f t - f μ - g t) M = cfc (fun t ↦ f t - f μ) M - cfc g M :=
      cfc_sub (fun t ↦ f t - f μ) g M (hf.sub continuousOn_const) hg_cont
    rw [h2, h1, sub_apply, sub_apply, hgx, sub_zero,
      ← ContinuousLinearMap.smul_def (algebraMap ℝ (E →L[𝕜] E) (f μ)), halg]
  rw [hdiff_eq]
  refine (le_opNorm _ x).trans ((mul_le_mul_of_nonneg_right ?_ hx_pos.le).trans_eq
    (div_mul_cancel₀ ε hx_pos.ne'))
  refine norm_cfc_le_of_isSelfAdjoint hM (div_nonneg hε.le hx_pos.le) fun t ht ↦ ?_
  have hterm : f t - f μ - g t = (1 - χ t) * (f t - f μ) := by
    dsimp only [g]; ring
  rw [hterm, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ_le_one t))]
  by_cases htd : |t - μ| < δ
  · have hft := hδ_bound t ht htd
    rw [Real.dist_eq] at hft
    calc (1 - χ t) * |f t - f μ| ≤ 1 * (ε / ‖x‖) :=
          mul_le_mul (by linarith [hχ_nonneg t]) hft.le (abs_nonneg _) zero_le_one
      _ = ε / ‖x‖ := one_mul (ε / ‖x‖)
  · rw [hχ_one (not_lt.mp htd)]
    simp [div_nonneg hε.le hx_pos.le]

/-- **Eigenvector action of fractional powers of a positive operator.** If $M \ge 0$ on a Hilbert
space satisfies $M x = \mu x$ with $\mu \in \mathbb{R}$, then $M^\alpha x = \mu^\alpha x$ for
every $\alpha > 0$. -/
theorem modulus_rpow_apply_of_apply_eq_smul {M : E →L[𝕜] E} (hM : 0 ≤ M) {x : E} {μ : ℝ}
    (hx : M x = (μ : 𝕜) • x) {α : ℝ} (hα : 0 < α) :
    (M ^ α) x = ((μ ^ α : ℝ) : 𝕜) • x := by
  have hM_sa : IsSelfAdjoint M := IsSelfAdjoint.of_nonneg hM
  have hspec : spectrum ℝ M ⊆ Set.Ici (0 : ℝ) := fun t ht ↦ spectrum_nonneg_of_nonneg hM ht
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ α) (spectrum ℝ M) :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα.le).mono hspec
  rw [CFC.rpow_eq_cfc_real hM]
  exact cfc_apply_of_apply_eq_smul_of_continuousOn hM_sa hcont hx

private lemma decreasingRearrangement_comp_of_strictMonoOn {ι : Type*} {r : ι → ℝ}
    (hr₀ : ∀ i, 0 ≤ r i) (hr : BddAbove (Set.range r)) (f : ℝ → ℝ) (hf₀ : f 0 = 0)
    (hf_mono : StrictMonoOn f (Set.Ici 0)) (hf_cont : ContinuousOn f (Set.Ici 0)) (n : ℕ) :
    TauCeti.decreasingRearrangement (fun i ↦ f (r i)) n =
      f (TauCeti.decreasingRearrangement r n) := by
  have hf_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
    rw [← hf₀]
    exact hf_mono.monotoneOn le_rfl hx hx
  have hfr_bdd : BddAbove (Set.range fun i ↦ f (r i)) := by
    obtain ⟨M, hM⟩ := hr
    refine ⟨f (max M 0), ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hf_mono.monotoneOn (hr₀ i) (le_max_right M 0) ((hM ⟨i, rfl⟩).trans (le_max_left M 0))
  set d := TauCeti.decreasingRearrangement r n
  have hd : 0 ≤ d := TauCeti.decreasingRearrangement_nonneg n
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    rcases lt_or_ge y 0 with hy0 | hy0
    · exact hy0.le.trans (hf_nonneg hd)
    obtain ⟨u, hu_card, hu⟩ := (TauCeti.lt_decreasingRearrangement_iff hfr_bdd hy0 n).mp hy
    by_contra! hfd
    have hu' : ∀ i ∈ u, d < r i := by
      intro i hi
      by_contra! hri
      exact not_le.mpr (lt_trans hfd (hu i hi)) (hf_mono.monotoneOn (hr₀ i) hd hri)
    exact lt_irrefl d ((TauCeti.lt_decreasingRearrangement_iff hr hd n).mpr ⟨u, hu_card, hu'⟩)
  · rcases eq_or_lt_of_le hd with hd0 | hd_pos
    · rw [← hd0, hf₀]
      exact TauCeti.decreasingRearrangement_nonneg n
    refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    have hfd_pos : 0 < f d := by
      rw [← hf₀]
      exact hf_mono le_rfl hd hd_pos
    have hmax_lt : max 0 y < f d := max_lt hfd_pos hy
    obtain ⟨z, hz_low, hz_high⟩ := exists_between hmax_lt
    have hz₀ : 0 ≤ z := (le_max_left 0 y).trans hz_low.le
    have hyz : y ≤ z := (le_max_right 0 y).trans hz_low.le
    have hivt : z ∈ Set.Icc (f 0) (f d) := ⟨by rwa [hf₀], hz_high.le⟩
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hd (hf_cont.mono Set.Icc_subset_Ici_self) hivt
    have hcd : c < d := lt_of_le_of_ne hc.2 fun h_eq ↦ by
      rw [← hfc, h_eq] at hz_high
      exact lt_irrefl _ hz_high
    obtain ⟨u, hu_card, hu⟩ := (TauCeti.lt_decreasingRearrangement_iff hr hc.1 n).mp hcd
    have hu' : ∀ i ∈ u, z < f (r i) := by
      intro i hi
      rw [← hfc]
      exact hf_mono hc.1 (hc.1.trans (hu i hi).le) (hu i hi)
    exact hyz.trans ((TauCeti.lt_decreasingRearrangement_iff hfr_bdd hz₀ n).mpr
      ⟨u, hu_card, hu'⟩).le

/-- **Singular-value power identity.** For every compact bounded linear operator $T$ between
Hilbert spaces and every $\alpha > 0$, the singular values of $|T|^\alpha$ are the $\alpha$-th
powers of the singular values of $T$: $s_n(|T|^\alpha) = s_n(T)^\alpha$. -/
theorem singularValue_modulus_rpow {T : E →L[𝕜] F} (hTc : IsCompactOperator T) {α : ℝ}
    (hα : 0 < α) (n : ℕ) :
    ((T.modulus ^ α).singularValue n : ℝ) = (T.singularValue n : ℝ) ^ α := by
  let M : E →L[𝕜] E := T.modulus
  have hM_nonneg : 0 ≤ M := modulus_nonneg T
  have hMc : IsCompactOperator M := isCompactOperator_modulus_iff.mpr hTc
  have hMsymm : (M : E →ₗ[𝕜] E).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_modulus T)
  obtain ⟨s, b, nu, hb_coe, hev⟩ := exists_hilbertBasis_forall_hasEigenvector hMc hMsymm
  have hb_apply (i : s) : M (b i) = nu i • b i := by
    have h := (hev i).1
    rw [Module.End.mem_eigenspace_iff] at h
    simpa [hb_coe] using h
  let μ : s → ℝ := fun i ↦ ‖CFC.sqrt M (b i)‖ ^ 2
  have hμ_nonneg (i : s) : 0 ≤ μ i := sq_nonneg _
  have hnu_eq (i : s) : nu i = (μ i : 𝕜) := by
    have hsq_sa : IsSelfAdjoint (CFC.sqrt M) := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg M)
    have hMM : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM_nonneg
    calc nu i = nu i * 1 := (mul_one _).symm
      _ = nu i * ⟪b i, b i⟫_𝕜 := by rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; norm_num
      _ = ⟪b i, nu i • b i⟫_𝕜 := by rw [inner_smul_right]
      _ = ⟪b i, M (b i)⟫_𝕜 := by rw [hb_apply i]
      _ = ⟪b i, (CFC.sqrt M * CFC.sqrt M) (b i)⟫_𝕜 := by rw [hMM]
      _ = ⟪b i, CFC.sqrt M (CFC.sqrt M (b i))⟫_𝕜 := by rw [mul_apply_eq_comp]
      _ = ⟪(CFC.sqrt M).adjoint (b i), CFC.sqrt M (b i)⟫_𝕜 := by rw [adjoint_inner_left]
      _ = ⟪CFC.sqrt M (b i), CFC.sqrt M (b i)⟫_𝕜 := by rw [hsq_sa.adjoint_eq]
      _ = (μ i : 𝕜) := by
          rw [inner_self_eq_norm_sq_to_K]
          exact (RCLike.ofReal_pow _ 2).symm
  have hbM (i : s) : M (b i) = (μ i : 𝕜) • b i := by
    rw [hb_apply i, hnu_eq i]
  have hbM_rpow (i : s) : (M ^ α) (b i) = ((μ i ^ α : ℝ) : 𝕜) • b i :=
    modulus_rpow_apply_of_apply_eq_smul hM_nonneg (hbM i) hα
  have hM_orth : Pairwise fun i j ↦ ⟪M (b i), M (b j)⟫_𝕜 = 0 := by
    intro i j hij
    rw [hbM i, hbM j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero, mul_zero]
  have hM_rpow_orth : Pairwise fun i j ↦ ⟪(M ^ α) (b i), (M ^ α) (b j)⟫_𝕜 = 0 := by
    intro i j hij
    rw [hbM_rpow i, hbM_rpow j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero,
      mul_zero]
  have hnorm_M (i : s) : ‖M (b i)‖ = μ i := by
    rw [hbM i, norm_smul, b.orthonormal.1 i, mul_one, RCLike.norm_ofReal,
      abs_of_nonneg (hμ_nonneg i)]
  have hnorm_M_rpow (i : s) : ‖(M ^ α) (b i)‖ = μ i ^ α := by
    rw [hbM_rpow i, norm_smul, b.orthonormal.1 i, mul_one, RCLike.norm_ofReal,
      abs_of_nonneg (Real.rpow_nonneg (hμ_nonneg i) α)]
  have hμ_bdd : BddAbove (Set.range μ) := ⟨‖M‖, by
    rintro _ ⟨i, rfl⟩
    rw [← hnorm_M i]
    simpa [b.orthonormal.1 i] using M.le_opNorm (b i)⟩
  have hsv_M : (M.singularValue n : ℝ) = TauCeti.decreasingRearrangement μ n := by
    rw [b.singularValue_eq_decreasingRearrangement hM_orth n]
    simp only [hnorm_M]
  have hsv_M_rpow :
      ((M ^ α).singularValue n : ℝ) = TauCeti.decreasingRearrangement (fun i ↦ μ i ^ α) n := by
    rw [b.singularValue_eq_decreasingRearrangement hM_rpow_orth n]
    simp only [hnorm_M_rpow]
  have hmod_sv : (M.singularValue n : ℝ) = (T.singularValue n : ℝ) :=
    congrArg NNReal.toReal (T.singularValue_modulus n)
  rw [hsv_M_rpow, decreasingRearrangement_comp_of_strictMonoOn hμ_nonneg hμ_bdd (fun x : ℝ ↦ x ^ α)
    (Real.zero_rpow hα.ne') (fun x hx y _ hxy ↦ Real.rpow_lt_rpow hx hxy hα)
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα.le) n, ← hsv_M, hmod_sv]

/-- **Extended singular-value power-sum identity for fractional powers of the modulus.** For
every compact operator $T$ between Hilbert spaces and all $r, t > 0$,
$\sum_{n=0}^\infty s_n(|T|^{r/t})^t = \sum_{n=0}^\infty s_n(T)^r$ in $[0, \infty]$. -/
theorem tsum_singularValue_modulus_rpow_eq {T : E →L[𝕜] F} (hTc : IsCompactOperator T) {r t : ℝ}
    (hr : 0 < r) (ht : 0 < t) :
    ∑' n : ℕ, ((T.modulus ^ (r / t)).singularValue n : ℝ≥0∞) ^ t =
      ∑' n : ℕ, (T.singularValue n : ℝ≥0∞) ^ r := by
  refine tsum_congr fun n ↦ ?_
  have hsv : (T.modulus ^ (r / t)).singularValue n = T.singularValue n ^ (r / t) := by
    rw [← NNReal.coe_inj, NNReal.coe_rpow]
    exact singularValue_modulus_rpow hTc (div_pos hr ht) n
  rw [hsv, ENNReal.coe_rpow_of_nonneg _ (div_pos hr ht).le, ← ENNReal.rpow_mul,
    div_mul_cancel₀ r ht.ne']

/-- **Schatten-class rescaling characterization.** A compact operator $T$ between Hilbert spaces
belongs to the Schatten class $\mathcal{S}_r$ ($r > 0$) if and only if $|T|^{r/t}$ belongs to
$\mathcal{S}_t$ ($t > 0$). -/
theorem memSchatten_iff_memSchatten_modulus_rpow {T : E →L[𝕜] F} (hTc : IsCompactOperator T)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    T.MemSchatten r ↔ (T.modulus ^ (r / t)).MemSchatten t := by
  rw [memSchatten_iff_tsum_ne_top, memSchatten_iff_tsum_ne_top,
    tsum_singularValue_modulus_rpow_eq hTc hr ht]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨ht, h⟩, fun ⟨_, h⟩ ↦ ⟨hr, h⟩⟩

/-- **Schatten quasi-gauge power identity.** For every compact operator $T$ between Hilbert
spaces and all $r, t > 0$, $\|T\|_{\mathcal{S}_r}^r = \||T|^{r/t}\|_{\mathcal{S}_t}^t$ in
$[0, \infty]$. -/
theorem schattenQuasiGauge_rpow_eq_modulus_rpow {T : E →L[𝕜] F} (hTc : IsCompactOperator T)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    T.schattenQuasiGauge r ^ r = (T.modulus ^ (r / t)).schattenQuasiGauge t ^ t := by
  rw [schattenQuasiGauge_of_pos hr, schattenQuasiGauge_of_pos ht, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', one_div_mul_cancel ht.ne', ENNReal.rpow_one,
    ENNReal.rpow_one, tsum_singularValue_modulus_rpow_eq hTc hr ht]

/-- **Real-valued singular-value power-sum identity.** For every operator $T \in \mathcal{S}_r$
between Hilbert spaces and every $t > 0$,
$\sum_{n=0}^\infty s_n(T)^r = \sum_{n=0}^\infty s_n(|T|^{r/t})^t$ in $\mathbb{R}$. -/
theorem tsum_singularValue_rpow_eq_of_memSchatten {T : E →L[𝕜] F} {r t : ℝ}
    (hT : T.MemSchatten r) (ht : 0 < t) :
    ∑' n : ℕ, (T.singularValue n : ℝ) ^ r =
      ∑' n : ℕ, ((T.modulus ^ (r / t)).singularValue n : ℝ) ^ t := by
  refine tsum_congr fun n ↦ ?_
  rw [singularValue_modulus_rpow hT.isCompactOperator (div_pos hT.pos ht) n,
    ← Real.rpow_mul (NNReal.coe_nonneg _), div_mul_cancel₀ r ht.ne']

end FractionalPower

end ContinuousLinearMap

namespace lp

private def invSqSeq : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0) + 1) ^ (-(2 : ℝ))

private theorem antitone_invSqSeq : Antitone invSqSeq := by
  intro m n hmn
  dsimp only [invSqSeq]
  rw [← NNReal.coe_le_coe, NNReal.coe_rpow, NNReal.coe_rpow]
  push_cast
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [Real.rpow_neg hm.le, Real.rpow_neg (by positivity)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hm 2)
    (Real.rpow_le_rpow hm.le (by exact_mod_cast Nat.add_le_add_right hmn 1) zero_le_two)

/-- Non-vacuity witness on $\ell^2(\mathbb{N}, \mathbb{C})$: exhibits a nonzero compact diagonal
operator $T \in \mathcal{S}_1$ whose square-root modulus $|T|^{1/2}$ lies in $\mathcal{S}_2$
with equal Schatten power sums $\|T\|_{\mathcal{S}_1}^1 = \||T|^{1/2}\|_{\mathcal{S}_2}^2$. -/
theorem exists_ne_zero_memSchatten_modulus_rpow :
    ∃ T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ),
      T ≠ 0 ∧ T.MemSchatten 1 ∧ (T.modulus ^ (1 / 2 : ℝ)).MemSchatten 2 ∧
        T.schattenQuasiGauge 1 ^ (1 : ℝ) =
          (T.modulus ^ (1 / 2 : ℝ)).schattenQuasiGauge 2 ^ (2 : ℝ) := by
  set T := lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ antitone_invSqSeq)
  have hT_ne : T ≠ 0 := by
    intro h0
    have hsv := congrArg (fun S : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) ↦ S.singularValue 0) h0
    simp only [T, singularValue_diagonalCLM_ofAntitone, ContinuousLinearMap.zero_singularValue,
      invSqSeq, Nat.cast_zero, zero_add, NNReal.one_rpow, one_ne_zero] at hsv
  have hT1 : T.MemSchatten 1 := by
    rw [memSchatten_diagonalCLM_ofAntitone_iff]
    refine ⟨zero_lt_one, ?_⟩
    have heq : (fun n : ℕ ↦ (invSqSeq n : ℝ) ^ (1 : ℝ)) =
        fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := funext fun n ↦ by
      dsimp only [invSqSeq]
      rw [Real.rpow_one, NNReal.coe_rpow, Real.rpow_neg (by positivity)]
      push_cast
      rfl
    rw [heq, summable_nat_add_iff (f := fun k : ℕ ↦ ((k : ℝ) ^ (2 : ℝ))⁻¹) 1,
      Real.summable_nat_rpow_inv]
    norm_num
  have hmod2 : (T.modulus ^ (1 / 2 : ℝ)).MemSchatten 2 :=
    (ContinuousLinearMap.memSchatten_iff_memSchatten_modulus_rpow
      hT1.isCompactOperator zero_lt_one zero_lt_two).mp hT1
  exact ⟨T, hT_ne, hT1, hmod2,
    ContinuousLinearMap.schattenQuasiGauge_rpow_eq_modulus_rpow
      hT1.isCompactOperator zero_lt_one zero_lt_two⟩

end lp
